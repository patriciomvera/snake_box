import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2596370 : Store4 := (node (node (node (node (node (lf 57349) (lf 12684992653) (lf 123709622509721) (lf 3211553)) (node (lf 9731940485) (lf 846776247694688404) (lf 13060772241828601151522) (lf 3539285)) (node (lf 14429642887) (lf 14295867589) (lf 139104127393965) (lf 9664225296)) (node (lf 10773132750418740527108) (lf 14027448463) (lf 16846119099) (lf 131953475846196))) (node (node (lf 1089541) (lf 11745419407) (lf 14698569883) (lf 3162411)) (node (lf 11745222791) (lf 12819341499) (lf 131407277777095) (lf 3490145)) (node (lf 1794203) (lf 1035945575865442498) (lf 16040714415) (lf 15033630816)) (node (lf 6912532487) (lf 132506252353743) (lf 17249034431) (lf 2031683))) (node (node (lf 7231862348606289805445) (lf 62125695639569) (lf 123709890928845) (lf 3506487)) (node (lf 5570207763) (lf 139100906021045) (lf 15638257833) (lf 3285391)) (node (lf 12819062927) (lf 745551) (lf 8892402629997261095088) (lf 14362001443)) (node (lf 10920940888539839889416) (lf 14430150867) (lf 141304224686305) (lf 131955757547606))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 53332690051105) (lf 3424585)) (node (lf 14295441557) (lf 175926021685280) (lf 2056427) (lf 3449251)) (node (lf 15100813457) (lf 15906513101) (lf 1728691) (lf 13087604776)) (node (lf 1925293) (lf 990909030104334484) (lf 3547567) (lf 16912449643)))) (node (node (node (lf 548883) (lf 1433647) (lf 136903762026649) (lf 3309861)) (node (lf 13758505101) (lf 170427658059798) (lf 15906414757) (lf 3490135)) (node (lf 10268893321) (lf 954875284410613892) (lf 62129856897071) (lf 126453501706256)) (node (lf 11342749829) (lf 1071971074416623758) (lf 1711436586065690716) (lf 14228676692))) (node (node (lf 2483200005) (lf 16040452239) (lf 68725987057755) (lf 3326251)) (node (lf 82209907429028706310520840) (lf 12550824091) (lf 1071984270166999238) (lf 3228003)) (node (lf 12684845205) (lf 5436399685) (lf 62129722695761) (lf 16107372656)) (node (lf 127004935774343) (lf 123709085556881) (lf 140754267521214) (lf 117661971955796))) (node (node (lf 4764803079) (lf 132503030849705) (lf 15101305037) (lf 3375425)) (node (lf 7748434236364146507923) (lf 16980091061) (lf 16712081641) (lf 3408241)) (node (lf 104464343318678) (lf 1794253) (lf 1007715) (lf 15435874339)) (node (lf 11879653543) (lf 14430134419) (lf 3187075) (lf 15033262176))) (node (node (lf 2751537157) (lf 12148170899) (lf 1585320401457348640) (lf 3162443)) (node (lf 14295408773) (lf 565315) (lf 68726792233005) (lf 3375485)) (node (lf 303139) (lf 13758931085) (lf 17249018073) (lf 126455112319016)) (node (lf 4094042157) (lf 1540282755446358086) (lf 3326217) (lf 4094042157)))) (node (node (node (lf 1335429) (lf 3154436111) (lf 1117015867454570648) (lf 3309863)) (node (lf 918828891648401540) (lf 16711590041) (lf 129757540286628) (lf 3211615)) (node (lf 14563877013) (lf 6912925767) (lf 16175194343) (lf 1245219)) (node (lf 6641602578041397330052) (lf 62128917192783) (lf 1711436585126035516) (lf 15033983072))) (node (node (lf 11074084997) (lf 62125695688745) (lf 68725987057741) (lf 3391797)) (node (lf 6493974569610265067656) (lf 4094124085) (lf 1908841) (lf 3457383)) (node (lf 990879889287708812) (lf 7047094341) (lf 111225344864161882050265136) (lf 11275624488)) (node (lf 1035920284480454790) (lf 1080987069898670224) (lf 17249050873) (lf 15772319828))) (node (node (lf 10134560903) (lf 132503030833297) (lf 16980353229) (lf 3506497)) (node (lf 1243022085866012676) (lf 516155) (lf 1117024664621465768) (lf 3506545)) (node (lf 1318945) (lf 1053962173398220994) (lf 811059) (lf 16107044899)) (node (lf 15637749925) (lf 1531274456545771588) (lf 3260675) (lf 138553498501216))) (node (node (lf 92918464454791) (lf 33538661720085) (lf 141302345474265) (lf 3293515)) (node (lf 5838659591) (lf 1614019) (lf 16175177933) (lf 3473789)) (node (lf 1351843) (lf 8707854109071898083468) (lf 8389615707) (lf 138549740404776)) (node (lf 7315365933) (lf 118761685926086) (lf 3522833) (lf 7315365933)))) (node (node (node (lf 1597575) (lf 11879702695) (lf 104576584825608357357961242) (lf 3424553)) (node (lf 113809185431687) (lf 16644472984) (lf 13208364209916567371846) (lf 3375457)) (node (lf 7969714099905612644488) (lf 56630687883271) (lf 16175194287) (lf 1245251)) (node (lf 2751782919) (lf 7584096337) (lf 1153060609606779068) (lf 1925187))) (node (node (lf 13221601413) (lf 3288702993) (lf 139103322218715) (lf 3522869)) (node (lf 7674638256168252850312) (lf 8389107765) (lf 7584161833) (lf 3178861)) (node (lf 10805797015) (lf 1477237857080344584) (lf 141303419363565) (lf 1335363)) (node (lf 22542605918217) (lf 6107603027) (lf 17249018081) (lf 123159664394326))) (node (node (lf 13355835527) (lf 1080961228892078224) (lf 1576312652513886286) (lf 3227973)) (node (lf 14295408787) (lf 4228358193) (lf 1007723) (lf 3424627)) (node (lf 1319057) (lf 6241755205) (lf 2056403) (lf 16912449571)) (node (lf 10994736881380318609442) (lf 1531274456545656852) (lf 3416479) (lf 138553901154406))) (node (node (lf 92919001325701) (lf 1387141674136010772) (lf 1153045214430691488) (lf 3391829)) (node (lf 10268893319) (lf 1613893) (lf 132507057627309) (lf 10201726992)) (node (lf 1351717) (lf 7449862223) (lf 16980599003) (lf 117659824472116)) (node (lf 15906250925) (lf 118211594469526) (lf 3326229) (lf 15906250925))))) (node (node (node (node (lf 155653) (lf 15906349229) (lf 136903762043033) (lf 3244321)) (node (lf 95117487743109) (lf 4228177943) (lf 1892579) (lf 3359063)) (node (lf 10268893333) (lf 117111747289221) (lf 9298240007368015970476) (lf 116557896908816)) (node (lf 95119098552453) (lf 16040714439) (lf 2072701) (lf 16644472884))) (node (node (lf 1409359877) (lf 16040452263) (lf 1126020867820241050) (lf 3195179)) (node (lf 13892706439) (lf 12685107355) (lf 128108608413863) (lf 3514795)) (node (lf 12550627475) (lf 963883583311200390) (lf 8855513644349823500462) (lf 15436284006)) (node (lf 88859811084653856798556166) (lf 123709085573265) (lf 17248936127) (lf 2031811))) (node (node (lf 1105927) (lf 7583703057) (lf 139103322218709) (lf 3522871)) (node (lf 10134659219) (lf 16980091067) (lf 136905372803303) (lf 3309935)) (node (lf 12819030159) (lf 12175328519692063703106) (lf 9445818464107209818288) (lf 14362632278)) (node (lf 10920940892388331929608) (lf 14698586323) (lf 141303956250849) (lf 16644751446))) (node (node (lf 1122313) (lf 483379) (lf 53332689952801) (lf 3457353)) (node (lf 117108257235077) (lf 175926021586976) (lf 1941613) (lf 3187075)) (node (lf 10805780625) (lf 14027432077) (lf 137454121795762) (lf 116559507521576)) (node (lf 1053944579064430754) (lf 990910679573102740) (lf 3383707) (lf 16644964464)))) (node (node (node (lf 9518817198302440767492) (lf 3288719399) (lf 136904298930329) (lf 3326245)) (node (lf 11610988677) (lf 170428463366166) (lf 129757943185604) (lf 3539287)) (node (lf 119307280507017) (lf 1630279) (lf 62129856700463) (lf 131951059927056)) (node (lf 12148121765) (lf 1712209) (lf 1711436586065690684) (lf 14362001475))) (node (node (lf 4630683653) (lf 8781505959783715618958) (lf 68725718605909) (lf 3178801)) (node (lf 82209907429036952849072136) (lf 16845856923) (lf 1071984270166999206) (lf 3342691)) (node (lf 14832328853) (lf 7047012421) (lf 62129722695729) (lf 2031768)) (node (lf 127005338427527) (lf 132505178579089) (lf 17181917374) (lf 123159530176596))) (node (node (lf 1543626759) (lf 132503030849681) (lf 16980386013) (lf 3408193)) (node (lf 1220629) (lf 16980091053) (lf 16175145129) (lf 3441009)) (node (lf 104464343318670) (lf 1695939) (lf 1007699) (lf 15436374118)) (node (lf 11342766217) (lf 8043744303020015894674) (lf 3195139) (lf 15772418144))) (node (node (lf 2751602697) (lf 12550824083) (lf 1585320401457250336) (lf 3195211)) (node (lf 14295670933) (lf 581699) (lf 13429734148749316948012) (lf 3391869)) (node (lf 319523) (lf 15906611405) (lf 16712016089) (lf 11275165736)) (node (lf 7315267629) (lf 1540282755446358038) (lf 3178765) (lf 7315267629)))) (node (node (node (lf 1597573) (lf 7449468967) (lf 1794139) (lf 3326247)) (node (lf 1171471) (lf 16711491737) (lf 129757942939812) (lf 3244383)) (node (lf 10805780617) (lf 5839052807) (lf 132507192058063) (lf 1335448)) (node (lf 1368103) (lf 6510223437) (lf 141304224653533) (lf 15435874371))) (node (node (lf 13221568645) (lf 7583703087) (lf 68725718556749) (lf 3424565)) (node (lf 7674566190327676371080) (lf 8389107771) (lf 7584161895) (lf 3506535)) (node (lf 990895282853200020) (lf 1477237857751449668) (lf 13577312605488510795824) (lf 12080021539)) (node (lf 1035923583015338118) (lf 1080987069898653840) (lf 17249050865) (lf 131955623329876))) (node (node (lf 11208302727) (lf 132503030800529) (lf 9298167940976811344076) (lf 3522881)) (node (lf 1243039678052057092) (lf 516143) (lf 893035) (lf 3539313)) (node (lf 6509830161) (lf 1679437) (lf 679987) (lf 16107462768)) (node (lf 15637749897) (lf 12544200348022960848916) (lf 3293443) (lf 15435915366))) (node (node (lf 92919001325703) (lf 1387141674136125476) (lf 141302345441489) (lf 3342667)) (node (lf 1252047976952643590) (lf 1630403) (lf 16175177901) (lf 3506557)) (node (lf 1368227) (lf 1695823) (lf 8389615675) (lf 12080144436)) (node (lf 11879686309) (lf 118761685926038) (lf 3178773) (lf 11879686309)))) (node (node (node (lf 1335443) (lf 12819243183) (lf 14832853203) (lf 3457321)) (node (lf 11745239183) (lf 16644374680) (lf 13208364209916567371814) (lf 3408225)) (node (lf 155037179535378) (lf 127008023109831) (lf 132507191861423) (lf 1597592)) (node (lf 6912548903) (lf 6510223377) (lf 1139548160517701820) (lf 1597547))) (node (node (lf 11074183301) (lf 7583703085) (lf 15101305051) (lf 3359031)) (node (lf 7674638256168252833928) (lf 8389107757) (lf 1621357445551800360) (lf 3244397)) (node (lf 12819112087) (lf 1477237857751449608) (lf 141303419363537) (lf 1597603)) (node (lf 57727112224777) (lf 5704933395) (lf 17248952545) (lf 126458199326806))) (node (node (lf 11208417415) (lf 1466419) (lf 1576312102422495310) (lf 3342661)) (node (lf 117110136283283) (lf 4228358177) (lf 1941739) (lf 3473779)) (node (lf 1843361) (lf 7315497029) (lf 2056371) (lf 16912769148)) (node (lf 1433773) (lf 990910679573217476) (lf 3449251) (lf 16107044971))) (node (node (lf 92919001391241) (lf 12685058227) (lf 1153045214430625952) (lf 3424597)) (node (lf 14429659287) (lf 5704884293) (lf 16980484301) (lf 9663963152)) (node (lf 29140078370853) (lf 100949364644900102929432590) (lf 16980598971) (lf 123157382692916)) (node (lf 12684992677) (lf 136903762043093) (lf 3211543) (lf 12684992677))))) (node (node (node (node (lf 548869) (lf 15906218125) (lf 136904298930389) (lf 3178789)) (node (lf 112709673787525) (lf 170428463464486) (lf 15638225093) (lf 3408215)) (node (lf 119307280507029) (lf 13758931077) (lf 1957999) (lf 117657408552976)) (node (lf 11611218085) (lf 13893165199) (lf 68727732019261) (lf 138550545711156))) (node (node (lf 2483101701) (lf 12819226767) (lf 1810525) (lf 3244331)) (node (lf 13892968591) (lf 12819325107) (lf 127008828350631) (lf 3539297)) (node (lf 14698111123) (lf 1035941177349128326) (lf 1974385) (lf 1245291)) (node (lf 96218610196615) (lf 132505178595473) (lf 16846282943) (lf 16912449603))) (node (node (lf 1543577607) (lf 91882494582086001678942224) (lf 15101305045) (lf 3359035)) (node (lf 10403094675) (lf 12685058221) (lf 132506789404841) (lf 3342703)) (node (lf 855771900466610318) (lf 1695949) (lf 9445818464106941382832) (lf 15033172003)) (node (lf 10920940892388331913224) (lf 14295916691) (lf 1157563659344281824) (lf 138552827412566))) (node (node (lf 22541129293831) (lf 417811) (lf 53332555735073) (lf 3490121)) (node (lf 117110136316053) (lf 175925887369248) (lf 68727060930637) (lf 3195259)) (node (lf 15100813465) (lf 14832738501) (lf 141303956185305) (lf 117659019165736)) (node (lf 1417261) (lf 1761367) (lf 3178761) (lf 138554572243056)))) (node (node (node (lf 1106053) (lf 4228259887) (lf 1117015867454570708) (lf 3211559)) (node (lf 13758472325) (lf 12148088985) (lf 129757943185572) (lf 3391835)) (node (lf 14563877015) (lf 5839118407) (lf 13503521126143666798638) (lf 16644177936)) (node (lf 11611185285) (lf 6510223439) (lf 1711436586065559612) (lf 14362894422))) (node (node (lf 4630814725) (lf 1450033) (lf 53332555767885) (lf 3244337)) (node (lf 82209907429036952849055752) (lf 9224227824150620029082) (lf 1044962122311188646) (lf 3359079)) (node (lf 14832607387) (lf 4765294601) (lf 13577312605488510992464) (lf 16912679036)) (node (lf 783718705347707014) (lf 1080987069898670284) (lf 17181819070) (lf 126458065109076))) (node (node (lf 2617434119) (lf 97318390276241) (lf 14832804045) (lf 3440961)) (node (lf 46732801122323) (lf 1135011022429913260) (lf 16712016041) (lf 3457393)) (node (lf 104464343285902) (lf 1794255) (lf 1007667) (lf 1335403)) (node (lf 15637749927) (lf 1744981) (lf 3227907) (lf 131956428636256))) (node (node (lf 9740061023700435124228) (lf 837768498751226002) (lf 1585320401323032608) (lf 3244363)) (node (lf 1237015) (lf 680003) (lf 13429788191944845393964) (lf 3416479)) (node (lf 417827) (lf 14832738445) (lf 140754200363224) (lf 131952670539816)) (node (lf 4094009381) (lf 1540278906820018198) (lf 3211535) (lf 4094009381)))) (node (node (node (lf 1204359) (lf 4228243471) (lf 6376104027) (lf 3375401)) (node (lf 1216014783430647814) (lf 12080971928) (lf 1892455) (lf 3318163)) (node (lf 14563942553) (lf 6912794631) (lf 132507192058031) (lf 11275534376)) (node (lf 3154452519) (lf 7583965261) (lf 1153060609606910172) (lf 15436636262))) (node (node (lf 10000375941) (lf 3288703017) (lf 12839492372788973043788) (lf 3473717)) (node (lf 7674638247921714299016) (lf 68723570860085) (lf 62129454243881) (lf 3539303)) (node (lf 990895282853200012) (lf 1477224662940811272) (lf 13577312605488242360368) (lf 12080930868)) (node (lf 1384489) (lf 1728595) (lf 17249050849) (lf 16644735060))) (node (node (lf 13355786375) (lf 1080961229026328744) (lf 53332690034775) (lf 3547567)) (node (lf 10268876947) (lf 1564859) (lf 909419) (lf 3359091)) (node (lf 158336117121040) (lf 5436448837) (lf 1666398938913718322) (lf 2031651)) (node (lf 8560081976655523119240) (lf 1531274456545771540) (lf 3326211) (lf 131956831289446))) (node (node (lf 84122371432581) (lf 1387141674136125460) (lf 1153045214430691536) (lf 3440975)) (node (lf 10268893331) (lf 1728707) (lf 139104396091597) (lf 3539325)) (node (lf 1466531) (lf 6376005711) (lf 13946297033705294348346) (lf 13087703092)) (node (lf 12685025453) (lf 972895731106496662) (lf 3227925) (lf 12685025453)))) (node (node (node (lf 1597587) (lf 11879702671) (lf 16846135515) (lf 3506473)) (node (lf 13892722831) (lf 8254890043) (lf 13208337187768711561254) (lf 3440993)) (node (lf 1269907) (lf 118211393151111) (lf 16040911055) (lf 14228324436)) (node (lf 56627600613383) (lf 7583965201) (lf 1153060608667254972) (lf 16107044931))) (node (node (lf 13221666949) (lf 3288670225) (lf 14832853205) (lf 3408183)) (node (lf 1543675923) (lf 68723570810925) (lf 16175145191) (lf 3309933)) (node (lf 10403111055) (lf 1477237857751433224) (lf 9445818464107210014928) (lf 14227767331)) (node (lf 10920688686960707141640) (lf 6107619411) (lf 141304224751857) (lf 14362173526))) (node (node (lf 13355901063) (lf 434227) (lf 1843297) (lf 3375433)) (node (lf 10268876933) (lf 4228259873) (lf 1958123) (lf 3539315)) (node (lf 10805780625) (lf 14027432133) (lf 1859795) (lf 98967321215016)) (node (lf 1417379) (lf 990910679573217428) (lf 3482023) (lf 2031723))) (node (node (lf 756688309476966532) (lf 12685058213) (lf 1153045214162190496) (lf 3473749)) (node (lf 118207768879239) (lf 5704818693) (lf 16980484269) (lf 92368640737296)) (node (lf 29139809902597) (lf 14027448519) (lf 2056411) (lf 126455917625396)) (node (lf 11611185293) (lf 119311441764505) (lf 3277079) (lf 11611185293))))) (node (node (node (node (lf 155655) (lf 8707709976289488437388) (lf 123709622493337) (lf 3227941)) (node (lf 11611021453) (lf 170428463464470) (lf 15906709701) (lf 3473751)) (node (lf 10805780631) (lf 14295801989) (lf 62129856897103) (lf 123154966773776)) (node (lf 12148088997) (lf 16040714383) (lf 68726792364093) (lf 14227767363))) (node (node (lf 4630585349) (lf 16040583343) (lf 53332555817045) (lf 3309867)) (node (lf 927837190414786694) (lf 12819325083) (lf 131407143297191) (lf 3195235)) (node (lf 10805797013) (lf 1035945575395639430) (lf 62129856946257) (lf 1925272)) (node (lf 127005338443943) (lf 132506252353741) (lf 17181917422) (lf 16913031292))) (node (node (lf 2617319431) (lf 97318524493969) (lf 139103322218701) (lf 3350935)) (node (lf 12013756563) (lf 139100905971885) (lf 136904835915945) (lf 3375473)) (node (lf 87971266216078) (lf 1679555) (lf 9445818463007429755056) (lf 15033720928)) (node (lf 11342766245) (lf 14698602707) (lf 3162371) (lf 126458870415456))) (node (node (lf 2751537159) (lf 12550840499) (lf 1585320401457348688) (lf 3539273)) (node (lf 12147925125) (lf 1597507) (lf 68727060930605) (lf 3219847)) (node (lf 15100813457) (lf 15906480325) (lf 17249018089) (lf 123156577386536)) (node (lf 3288703013) (lf 52232641372183) (lf 3211529) (lf 16913465468)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 1008925627905638552) (lf 3227943)) (node (lf 13758734477) (lf 16711590057) (lf 127558517031076) (lf 3277149)) (node (lf 10805780629) (lf 6912860231) (lf 13503516619794991923246) (lf 138548129792016)) (node (lf 12148056197) (lf 7583965263) (lf 14020088513050138345532) (lf 15033172035))) (node (node (lf 10000343173) (lf 3288719401) (lf 68725987057749) (lf 3375413)) (node (lf 79724190736521) (lf 1548349) (lf 1071983720075411622) (lf 3408231)) (node (lf 846764701211852940) (lf 7047094343) (lf 13577312605488510992432) (lf 11274616867)) (node (lf 1035923583082487970) (lf 1080978823360118928) (lf 16779165886) (lf 14227955796))) (node (node (lf 9597689991) (lf 132503030833321) (lf 16980353237) (lf 3473729)) (node (lf 46732801122309) (lf 1564735) (lf 136905372803241) (lf 3482023)) (node (lf 104463940632718) (lf 1794243) (lf 811091) (lf 1925283)) (node (lf 11342749833) (lf 51132995510293) (lf 3252619) (lf 16644833376))) (node (node (lf 84122371432583) (lf 1482805) (lf 123709890961617) (lf 3260747)) (node (lf 5838659603) (lf 811075) (lf 16980517101) (lf 3441021)) (node (lf 811043) (lf 15906480269) (lf 2056315) (lf 16644374568)) (node (lf 7315234853) (lf 1540282755446259734) (lf 3490065) (lf 7315234853)))) (node (node (node (lf 1335431) (lf 7449600047) (lf 8255168603) (lf 3408169)) (node (lf 9731956871) (lf 16644473000) (lf 61029808136231) (lf 3342687)) (node (lf 14563877001) (lf 56630687948871) (lf 16175194319) (lf 12080840756)) (node (lf 56628003282983) (lf 62128917192781) (lf 1153060609606910140) (lf 876611))) (node (node (lf 11074117765) (lf 62125695672361) (lf 123709890978005) (lf 3506485)) (node (lf 7674638256168252850316) (lf 4094074925) (lf 7047274537) (lf 3342697)) (node (lf 990895282853150860) (lf 12101532530699875680264) (lf 13577312604388730732592) (lf 548899)) (node (lf 26940786663461) (lf 5839167571) (lf 17249018097) (lf 138552693194836))) (node (node (lf 11208351879) (lf 1080961229026295952) (lf 53332690001999) (lf 3178821)) (node (lf 12147925139) (lf 1564847) (lf 876643) (lf 3391859)) (node (lf 1319065) (lf 7315529805) (lf 2056419) (lf 2031779)) (node (lf 483373) (lf 1531270608053633044) (lf 3350935) (lf 16644882534))) (node (node (lf 92918464454789) (lf 1387137825643986964) (lf 1013430876934635680) (lf 3375445)) (node (lf 118207768879251) (lf 1859779) (lf 139104396091565) (lf 3383707)) (node (lf 1859747) (lf 6375989319) (lf 2072827) (lf 116560312827956)) (node (lf 11879686285) (lf 118761685827734) (lf 3293461) (lf 11879686285)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 14832853147) (lf 3522857)) (node (lf 113811198713999) (lf 94905178124558541550665754) (lf 13208364209916567142438) (lf 3473761)) (node (lf 1532059) (lf 127008023044231) (lf 16040911023) (lf 14362542166)) (node (lf 6912598055) (lf 62128917192721) (lf 17249034479) (lf 16107724912))) (node (node (lf 13221798021) (lf 7583703081) (lf 16980353243) (lf 3473719)) (node (lf 1812111379) (lf 12685107381) (lf 16712016103) (lf 3244399)) (node (lf 12819062935) (lf 745549) (lf 9445818464107210014896) (lf 14228414548)) (node (lf 10920940892388331929636) (lf 5839151123) (lf 141304224751841) (lf 15772336214))) (node (node (lf 13356032135) (lf 3959857203) (lf 53332690051153) (lf 3408201)) (node (lf 12147957909) (lf 175926021685296) (lf 1925347) (lf 3252619)) (node (lf 15100813465) (lf 14832771277) (lf 1859763) (lf 11274838056)) (node (lf 1532077) (lf 972894631594852500) (lf 3514795) (lf 2031851))) (node (node (lf 1207006484530044932) (lf 12148056213) (lf 1859683) (lf 3490133)) (node (lf 14429642899) (lf 11953868503918561476612) (lf 15906480301) (lf 98965710602256)) (node (lf 10773096719422698307588) (lf 16040730831) (lf 2056379) (lf 12080472116)) (node (lf 15906218149) (lf 136904298930391) (lf 3195163) (lf 15906218149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa22bac4d90ae9 0x115c1f447e98622 0x113c2cd47eb862e 0x1a723f7c2af0fdb) (w 0xedc1f547f18dc2 0x7ec0fe812e8fe7 0x16242a583d08feb 0x1fe637b86828fef)) (q (w 0x1bdc31d47fb8cba 0x1ffe37686ea8ffb 0x200e2c488018d36 0x169a402c229014d) (w 0x13bc2ca48078ab2 0xf406c801e9013 0xf72405c3db07ba 0x203e2ca880d8ab2))) (q (q (w 0xf52408c5770b29 0x3ec1f94813876e 0x47406b812e902b 0x3d407c801e902f) (w 0x206e3ff86c89033 0x1e14408c5b11021 0x3941ee481d8f06 0x1a0c37b8676903f)) (q (w 0x208e376864a9043 0x1662412c6e70cd5 0x1bdc34c48278aee 0x178c36a85549053) (w 0xa34148876e8dab 0x20b60af81189057 0x15b2417c2d703c5 0x1b8431948318b62)))) (q (q (q (w 0x1ac436786869067 0x20de3768678906b 0x20a434148398d36 0x1a8241dc3e91053) (w 0x20fe328883d8d46 0x208c318484188d6 0x2116370867a9087 0x20ac3ae82930f05)) (q (w 0xf4e1db83d29057 0x17fa423c5770b2d 0x1ff432445ff8dce 0x212e0ab81449093) (w 0x84610a82110509 0x166a426c157028d 0x1b1a427c42509c6 0x1672428c6ad0dee))) (q (q (w 0x1a54338485389de 0x21560ec83430c4e 0x18a60ec85d70c51 0xb8a42bc2c90b31) (w 0x55c08c4859859e 0x37c070877690b7 0x217e22783dc90bb 0x218621e844d06a1)) (q (w 0x7a431c6ed0c61 0x18da3d1c7570f46 0x9dc432c67f0d46 0x21a612e886787ae) (w 0x11b2435c6cf0cf9 0x210c172486d9072 0x21b643683d890df 0xf5a438c6a30cfd))))) (q (q (q (q (w 0x10bc396487390ca 0x21de37b86ac90eb 0x7620a2c0c50289 0x57c23e46278c4e) (w 0x1d9c14987ce90f3 0x21f6225885690f7 0x206243fc24f0a8d 0x220607d87430f1a)) (q (w 0x123a441c84905c1 0x1bba442c03d0076 0x218440548879066 0x221e443858c90c3) (w 0x7a444c84304e9 0x40c0878885028a 0xa4c0d6821f0442 0x138c246410f82e6))) (q (q (w 0x532442c179028b 0x54c38280b90212 0xc1c1ef410982a2 0x22363fe86e89117) (w 0x223e40a85590b5d 0x22461ae83610915 0xa443bb4893875a 0x221429b48958e3a)) (q (w 0x208c3754897837e 0x18c437686169047 0x1864370864c9133 0x17cc37186209137) (w 0x1bd244ec0d303b2 0x221c139489f8bc2 0x3b40a8814c910f 0x1a6c1cc828908da)))) (q (q (q (w 0x178c2ec87290c76 0x1ba437585b70b42 0x64c12e82b90b1a 0x168638b872d0ade) (w 0xe6411f84b9112d 0x109422785a09143 0x1564430880b070a 0x1c9c02f817305e6)) (q (w 0x21822d0c4a30ada 0x5cc17983230782 0x6d414a480b80be 0x54405c86f890c3) (w 0x192416f82e10486 0xae4142863b0bc6 0x16bc3968729059e 0x72412e85b10b6e))) (q (q (w 0xdf443087150396 0x1c5c2d0880b070a 0x15b439384a70326 0x1b3445045a18946) (w 0x17762ed85dd0c32 0x1232430c64d0c9e 0x8fc0df88a182f2 0x9fc1ef48a38972)) (q (w 0x14dc199814505f2 0x176c2ef86cb0cca 0x156445186190c3a 0xc2c1a285030b5e) (w 0x12e411f83990e4e 0x16c42db880b0e52 0x1c542b687270326 0xa3c0d6821f03b6)))))) (q (q (q (q (q (w 0x128c2d0805f02e6 0x19822d0c4a5094e 0x228e34e880b8dc2 0x229e23588a58676) (w 0x514321889f0b15 0x1c5c15c825d050a 0x6b414781c7028b 0x15dc167821f0e5a)) (q (w 0x5cc2d385ad0ade 0x15dc2d3489f8326 0x227e2b4889e9153 0x1732455c06b0df1) (w 0x22b600586250dbe 0x140a457c2f90915 0x22c6245848f03fe 0x1862163c2c703c5))) (q (q (w 0x22d636588b38dc2 0x119a163c2c1058d 0x200e27284311006 0x22de2ec86eb0b19) (w 0x11b445cc8010b19 0x22f618388b09177 0x168245fc25d04e5 0x129c251805f113e)) (q (w 0x54c23645a1894a 0x176405a869b0df2 0x123433c850303f2 0xe4019803f07a2) (w 0x1c9c45882f90612 0x2d638e872d085e 0x227e33c86ed0cbd 0xe6405a48c18666)))) (q (q (q (w 0xedc17985b70e52 0xe141be85b10e3a 0xbcc1f28323068a 0x168425284a300be) (w 0x230e0908422816b 0x15e4090843f0845 0xbcc1a888c5878e 0x2d438f831b0e4e)) (q (w 0xbe427d848a918f 0x1b2c30e88969193 0x198433285db0bbe 0x225e25c823f0666) (w 0x71c465c4fb0919 0x64c18588970e2a 0xa1244bc4a50946 0x232444b48cd84ba))) (q (q (w 0xe6425284a3118e 0x78a44bc5bd0e52 0x1752463c2c30596 0x9a406445d58bae) (w 0x9b42be85628baf 0xc24007850303be 0xa3c1a888b1078e 0xd9c0e3848e9193)) (q (w 0x23260b982f31192 0x16dc46481c70919 0xc6c25284a30e4e 0x6b2464c5a10e3e) (w 0x234602f88cf82e6 0x7c1af802f026d 0x22440b80b1016e 0x5440a987170df2))))) (q (q (q (q (w 0xb7c17182af0572 0x1a742ee869e805f 0x18c32f833a8bbb 0x22437580b10bb2) (w 0x54c16d86f90b1a 0xbc2ee846d02a2 0x16bc2b7857d06a2 0xc2c179823f10c2)) (q (w 0x12e41cc872d0e4e 0x20f4233402f8e52 0x87c10c802e8bbb 0x17c0c981730442) (w 0xc6c25284a70946 0x1c74396842f0e3e 0x232438a85b70b42 0xf42017c0b5112e))) (q (q (w 0x152c430c4e3115e 0x19e4375858d0b22 0x5cc01781ac915f 0x2d444b88c900be) (w 0x2d63518688805f 0x15e42b146898c82 0x232617c848e912f 0x200423648d387a2)) (q (w 0x235e374858c91ab 0x18ec38b85e30572 0x87c0d68285051e 0x152c2a985ad059e) (w 0x10bc02f819302e6 0x176c33d88d28bc7 0x169c2b7858d0dde 0xa3c0e387170572)))) (q (q (q (w 0x1c742f1842f094a 0xbc25184a70b42 0x178e10f85ac8b43 0x234e02f8173035a) (w 0x168601784a70b42 0x2366234883f05c1 0xbc45485a10e59 0x20ec234402f894e)) (q (w 0x20ee17983228b43 0xb8246dc3b707d1 0x237e13a88dd9086 0xd42470c39908d9) (w 0x151429f837d09f2 0x22e423444f985e6 0x15140fc853c91c7 0x23961fd856c83f3))) (q (q (w 0x72610c81c90359 0x162a473c57f03c5 0xae417288e99046 0x1a26344828891d7) (w 0x1992476c4e70b15 0x23be30e86658d46 0xe64478c1c30676 0x9ca479c23f0972)) (q (w 0x192c2ec86311142 0xae447582e509c6 0x16342a583d49143 0x176c2ef86ef0cfe) (w 0x2a2efc6330c6e 0xf522e6c5cf0b9a 0x1bbc2a985db0cf6 0x173e2ef858d04ea))))))) (q (q (q (q (q (q (w 0x176e27181790925 0x1fda319c36b0915 0x47c0a4467b85f2 0x23ae01f81908cff) (w 0x13aa47ac35b0b11 0xd0c33485c90d72 0x23e606583d891ef 0x187a30cc7f10c31)) (q (w 0x1784321461f8bc2 0x11b445183348c87 0x23ee0d381e28fe3 0x23f61cc84b90675) (w 0x7622f0c5e10c71 0xe6c3f84639915a 0x22b60bc88c88fe3 0x1534464c5df04e9))) (q (q (w 0x24061cc833291ff 0xd0a312c62503b1 0xafc0f1466d8cda 0x208c2c84903858a) (w 0xf442a5858c9047 0x24162ec86790dd6 0x1a7c366c6cf0d99 0x24262368537120f)) (q (w 0x242e2d885b70fc9 0x243642b855b0501 0x1232487c57d1185 0xfc184491189fe) (w 0x245636786629227 0x81a063c0c704d9 0x20409b4917810e 0x246e27e848c9233)))) (q (q (q (w 0xf4248ec2f907ad 0x171c005491f885a 0x1fe431745c78b92 0x186e367861a8b93) (w 0x974490c68907d9 0x239e27088e69247 0x1bac2c6856f0b5d 0x2496172864b0bb2)) (q (w 0x16a2493c2f907a1 0x5cc0e449298aee 0x24ae25388a88393 0x24aa496c25d0511) (w 0x154c144492b8b62 0xc1c247492f87da 0x18ec341892e9263 0x1a0e44188cc8c77))) (q (q (w 0x2da441c11d0265 0x15342c6492f810e 0x176431886eb04ea 0x18c615c86828bb3) (w 0x11aa341c0ed0511 0xf8a375c3ef1052 0x4740644933860e 0x24de16a85ae926b)) (q (w 0x2c405c80890759 0x20fc236493982c6 0x24ee0ae80b8907f 0xe449ec0750165) (w 0x1ac479493f8612 0x250e37b86149283 0x22a24a2c3c510bd 0x48409949478b62))))) (q (q (q (q (w 0x1ac49c870e9293 0x1dc411088f300c6 0xc6c14981c9035a 0x17c18581730326) (w 0xbc2db890b08ba 0x2e438749399256 0x23cc4a0837d00c6 0x6b43b882210646)) (q (w 0x5cc0c982930392 0x242c02f82f30616 0x55c4958939005e 0x87c0a6492b805e) (w 0x45408681ad0442 0x5cc495856d0526 0x24ae01784a300be 0x53246ec8dd04e5))) (q (q (w 0xa4c0d6493982ae 0x253607d814c9297 0x248a4a7c82908cd 0x2094348492381da) (w 0x238222dc45b0686 0x20449e4825885e 0xe1449f88b0927b 0x1c14191834506fa)) (q (w 0x1a6c412815102a6 0x1f0415c88af0dda 0x160c02f82f30f7e 0xb32412c42f079a) (w 0x4c40fa82a38546 0x22be2bf8936859b 0x17c49bc21f1295 0x248c0a6493f82e6)))) (q (q (q (w 0x64c1918385127e 0xedc02f82f30616 0x248e0a885b7104a 0x206449fc11d028d) (w 0xdf41c2893d003e 0x1294491802e9033 0x2062491c92b0946 0xc8c0ae881985e6)) (q (w 0xbc02f82f302e6 0x19e4430859092a3 0x1a6c35186ed0de6 0xe6433cc46d0d42) (w 0xae425284a3085e 0xe6c33c46a19256 0x129425186a10e16 0x19e649582b9085e))) (q (q (w 0x19e2350c23d05c9 0x20941db892312a2 0x1294017892b0b6e 0x206438146798946) (w 0x2284191815102a6 0xbcc3d98763047e 0x1c0e02f817304ba 0xf7437b842511ad)) (q (w 0x24e407681030c76 0x16bc2ac856f0e06 0x15a40d68221043e 0xc2c0b981930526) (w 0x129c25284a300be 0xae433c85b7005e 0x18c49d41039256 0x109408489248c77)))))) (q (q (q (q (q (w 0x156419183dd06fa 0x8fc110821f0b5e 0x7240878765035a 0x1ea43e084090526) (w 0x17c17981730206 0xbc25384a50946 0x24ac15c86790b6e 0x6b410f888e8207)) (q (w 0x17c20181730526 0x40e01784a70206 0x88410f81571299 0x17c0b98293035a) (w 0x18ec37f4109805e 0xc8c1be894111e6 0x16dc3c082f30616 0x20ac0e481ad0442))) (q (q (w 0x5cc0c982910526 0x424081802f00be 0x17c0b9894a8207 0x10242b6402f805e) (w 0x22c4489848c8213 0x43e19183450a06 0x129c08185e3005d 0x5cc49b85ac805f)) (q (w 0xb3c0a2410380be 0x15bc2bb872d0b5a 0x212414541458326 0x5142d345e385c6) (w 0x1294469828f038e 0x129c08184a70946 0x51613782948207 0x12320e3c3670919)))) (q (q (q (w 0x18ee28188b111d6 0x43a33cc37d08ed 0x43e17984030812 0x18ec1a2888f0645) (w 0x17c1798173021e 0x87c14881b50f96 0x17c0b981ad03b6 0x16c425384a50946)) (q (w 0x16e401785b7036a 0xf041ef410f8206 0x16e40878720835b 0x16e443d802f0206) (w 0x16e4390802f0206 0x1262081c02f0206 0xc8e1f6810f8a9e 0x12b2251c09b0171))) (q (q (w 0x4da252c4bf0906 0x227c19e44a7810e 0x1c0e1e383f08c77 0x20663f9882107a9) (w 0x209624f883507d9 0x1272430c1fd026d 0x1fec19c487b8a9e 0x228637086ca911f)) (q (w 0xc44409882107d9 0x1b3c3584821876e 0x1b3e21d84788d63 0x12ba356c9430d59) (w 0x23ae28288d38616 0x14dc330c8a10cc1 0x2286035839d067a 0x1662489c87b07d9))))) (q (q (q (q (w 0x47c15649238896 0x249608f8132855b 0x165a495c4e30921 0xedc3dd493789de) (w 0xc443e0493b8f5a 0x250e02a84ac9283 0x14da4a5c0e507bd 0x16a24a6c5891036)) (q (w 0xf044a549518aae 0x17562ea800a9297 0x198e331886b07a1 0x16a2435c06b0679) (w 0x198429a49538a0a 0x8fc11e870a8cc3 0x194e32a865292ab 0x2c24abc1f304a9))) (q (q (w 0x12a24acc05300ae 0xedc40c495b8906 0x16ac28c88e69033 0xb3c2d5495d8b5a) (w 0x15342b7828712bf 0x20be417895c92c3 0x16aa4b1c511115e 0x259647381e305aa)) (q (w 0x6c2402c3871009 0x5cc0d741b182e6 0x9b60ba826c835f 0xc82291c4dd0a45) (w 0xbcc192432185e6 0xf2e17a83ca864b 0x6ca184c2f10611 0xbcc19341b382e6)))) (q (q (q (w 0x140e26d8502864f 0x31a0c8c1710321 0xff44a540c78552 0x13b626984ec8553) (w 0x68a275c4d309d5 0xba417f41a382d6 0x143626a850c85ff 0x1202287c4d50a1d)) (q (w 0x5a40bf448189ae 0x6060b4818082ff 0x13e249ec1631279 0x90445044f983c2) (w 0x174e2e9800a9143 0x2a2e5c5cb0015 0x18840ec400b8ba2 0x76631181d88ba3))) (q (q (w 0xd0a14fc645053d 0x19ac1a146218cd2 0x191633783428c47 0xd0a334c6710685) (w 0x19d41bd43438ce6 0x1066346841886f7 0x1202335c6a90901 0x1a9c240466f8d56)) (q (w 0x19c636b85548903 0x1552339c6d90aa9 0x1b6c2aa46758dba 0x15d637285748aab) (w 0x106214fc6f7053d 0x1bb433844198dda 0x19ce37086728ce3 0x17c22f7c6a30bdd)))))))) (q (q (q (q (q (q (q (w 0x1b8c2e845f18caa 0x188637186208ba3 0x7622e5c6e70b95 0x1b9c31141d98dce) (w 0x120637384808c47 0x17d22bac6e70ae9 0x1b7c30345f58dbe 0x183e36f860e8c0f)) (q (w 0x19aa32ac6df0cb1 0x1b0400546598dbe 0x191636086448017 0x174a2fbc6950bed) (w 0x1a5433445d38d2a 0x182e323860a8cd3 0x17a2309c6470c25 0x191c2fc45e98c8e))) (q (q (w 0xd2e1a5801e8bf3 0x7a17ac2f5003d 0x1e6c00f42f185e2 0xb9e173801e8c8f) (w 0x7a179c2f3003d 0xd1c00f42f785ee 0xd3e1a7801e868f 0x7a335c761003d)) (q (w 0x1e9c00f468d8f12 0x1a8e3cf801e8d2b 0x7a353c78d003d 0x1c6c00f46a98f2a) (w 0x1b063c8801e8d57 0xd4200fc775003d 0x1cec1a8401d803a 0x4e00983508daf)))) (q (q (q (w 0x1b5a00cc01906a1 0x5d406343518e9e 0x191e3a68646818f 0xbda173c73905cd) (w 0x5bc33742f782ee 0x12060b784808cdf 0x19aa32cc16f0cb1 0x1cfc346466b8e62)) (q (w 0x1a563ad86948d1b 0x1a9a351c7530d45 0x1d2c35446a78e86 0x1aae38986aa8d53) (w 0x7a360c7470d81 0x12e4450401f8e6a 0x157449585908daf 0x1b661f183df084a))) (q (q (w 0x1b6e130825f0c71 0x1b7613c827502fa 0x4c00c801d0f45 0xe9c29e46df8fbe) (w 0xc443be453d89e2 0xefc18985cc8dc3 0x9ca371c3eb07de 0xe6419e46e590de)) (q (w 0x173e47f85ce8dcf 0x65e0cb819d0c71 0xd0a0cec5770b55 0x14da376c391072e) (w 0xab237bc46d109e 0x8fc17242ad84ce 0x134c26a852e8e37 0x5ac0b481be8e77))))) (q (q (q (q (w 0xf2407f80c88e7f 0x1d3e06b811d04d2 0x13b633486bd09d9 0xf4235ec265050d) (w 0x20f437b4761884e 0xb8c32786510d9a 0x1e2604b814c8eeb 0xf723c6c19b0939)) (q (w 0x16623c8c44f01d6 0x664144479586d6 0x25c04380b08f37 0x1e9e1cb846c8f3f) (w 0x1632450c4d90b11 0xba41e848ff8ae6 0x1744315494b85da 0x259e2d988a88c57))) (q (q (w 0x22824b4c5510939 0x7a42c848a189a6 0x25ae15988fe83d3 0x18b24b6c3790931) (w 0xb3c142462d8b9a 0x25c6288854492df 0x7024b9c3c107c1 0x7ac0f449758052)) (q (w 0x16bc28885c483d3 0x3ac1f049778b56 0xe9405b49798782 0xd5c3fb497b813a) (w 0x8d4313435586aa 0x643534235845e 0x1efe3df801d0026 0x228e23588a30679)))) (q (q (q (w 0xb4c171889b0385 0x2296452846c9137 0x1b7a4bec3b907a1 0x166a4bfc451087e) (w 0x27c05c49818af6 0xe940ac80b2813f 0x15ec2cb4983813a 0x169c2ab84aa930b)) (q (w 0x261e26185b70a22 0x26262d385570951 0x130c4c38511005e 0x190c35a49878b6e) (w 0x257616b895c9317 0xb824c6c2c51206 0xee43b048e991d2 0x263e36a86768ec3))) (q (q (w 0x26461e083fb07b9 0x16ba4c9c5b1108d 0xdf41d649958706 0x26662178468932f) (w 0x169a451c39b1145 0x12b226ec4dd09c2 0xa1a270c3f90aba 0xb924cdc6490ffa)) (q (w 0x208e15d84e71046 0x233a4cec2670501 0x88e25684a90446 0xf5230cc6190385) (w 0x148a41cc4691072 0x674454899f844e 0x1e563ca89929343 0x16a24d1c3c905e9)))))) (q (q (q (q (q (w 0x92c47381e305aa 0x22409b49a584a2 0x26a616b85a8934f 0x25c05849ab8a32) (w 0x15164d28544935b 0x25b24d2c5b70ad9 0x252c3c3496d861e 0x18ae3158244935f)) (q (w 0xa124d8c1b303a9 0xcca4d9c2d3033e 0x12aa4dac2eb05d2 0x162a081c4a90206) (w 0xe0c19249b78572 0x119a250c4a11373 0x3e433549bb8732 0xf2c2b149bd81ea))) (q (q (w 0x27062718492937f 0xfaa029c0531285 0x165a4a1c4691052 0x152c47149c389fa) (w 0x90c1cf890891c7 0x271e1e483f2938b 0x3d407c80750cd5 0x141c18784989393)) (q (w 0x14d4483846c9397 0x235646a8590920f 0x127a4e6c0870175 0x21ec3f449cf90a2) (w 0x13cc0c5848c90f7 0x122624483e093a3 0xbe254802f0955 0x12324e9c2d70b55)))) (q (q (q (w 0xcc424e49d58906 0x1a642c684670a92 0x1fe43ff89050d62 0xedc3f486850d0e) (w 0x122a198c311085e 0xba4ebc4bf0906 0xc8a4ecc4bf0906 0x2c2191c7f910ee)) (q (w 0x20042c849db83ea 0x200621884e511c2 0x7a615d81e905c9 0x23860b5816d0509) (w 0x9d24eec4830ac5 0xf41ee49df84ba 0x10bc4a543db87b6 0x278e2dc847893c3))) (q (q (w 0x133c3c9878d0ebd 0xccc1cc879d0986 0xbbc17482eb0962 0x11e24f2c6b1122a) (w 0x14144ec49e782be 0x27ae20589e693d3 0x16b2432c86504e9 0x8a40a649ed8a32)) (q (w 0x101c40f49ef8b5a 0x31407482e6903f 0x27c6052814c818b 0x20524f9c5110b4d) (w 0x235a4fac3c107fa 0x15dc40448d78daa 0x7400982e69013 0x1e1a4fcc3a113ef))))) (q (q (q (q (w 0xe040a649fb888a 0x7fc0c849fd88fa 0xbbc175878c93ff 0x27e61d389f89403) (w 0x5fa501c5170b59 0x15dc43e4a058c0e 0x282627d859a940f 0x78c46384fd1325)) (q (w 0x1e6439c811f13a6 0x1b52505c5770b62 0x283617782ed0ade 0x1e72507c2930ebd) (w 0x15dc4d54a118992 0x282e50587a09427 0x28562df857713a5 0x1d7a50bc3fb07e5))) (q (q (w 0x16c40ce4a19899a 0x28760c780409437 0x18c03a87f10e01 0xf8a3f8c2e905d6) (w 0x16dc45e83070c66 0x1c02319c7990ace 0x1fc603a87f102a6 0x464319813f0b55)) (q (w 0x31450587f102ae 0x15643d0840905ce 0x109449946338aba 0x102417380c50c66) (w 0x1e84204888b0f42 0x1e4a062c2e7018a 0x31438c4633894a 0x2802062c11d0f1e)))) (q (q (q (w 0x100c38c47f1896e 0x28864cd82e0943f 0x287c1fb4a238572 0x1e6439c882e944b) (w 0x289e065885a905f 0x283a514c23d05c5 0x12e45074a2b8fe2 0x28ac3c989870f3a)) (q (w 0x19dc38c87a110ee 0x282c3d2878f13c2 0x1262515c0c50f0e 0x261c2a287930a0a) (w 0xe6c3ce87010b6e 0x28ac4da838b0732 0x19f443b891513ca 0x3143c389e10cee))) (q (q (w 0x1e6439c82eb0f1e 0x282c3d287a105de 0x15163cc89f8818b 0xa9c2d549f990f2) (w 0x16e42b642ab8556 0xb7c2b7895e9457 0x1ad435786530ce2 0x15b425f87930fe2)) (q (w 0x16e44fc879d047e 0x1d7c3b9825d0572 0xbbc17682930522 0x282c3d281210816) (w 0x19c2062c7a1018a 0x130c2b649f984ba 0x28b625f856c9417 0xfca062c0c50e31))))))) (q (q (q (q (q (q (w 0x19f2517c3f100ba 0x252e217894b13ca 0x159c4f2c44908f1 0x644a5878f02be) (w 0x28bc1fb83c7063a 0x1e1c20180fd0f32 0xf04517494b8f4a 0x31438c84031296)) (q (w 0xba417589009297 0x28ce18e83f69463 0x111c00c8a358202 0x11d41c589b4946f) (w 0x28bc1e38799146e 0x28c43c785bf07fe 0x199425884c90f3a 0x12c43af8a010d66))) (q (q (w 0x252c25f8793099a 0x287c2b6494b818a 0xfec5174a378b62 0x289c13a4a398782) (w 0xae43f886b50bc2 0x1dcc3af805504ba 0x3f4148829307ee 0x28dc3d28a1f0e32)) (q (w 0x289e1498718943f 0x287e4a58a1f0189 0x28de24185110951 0x28ee1ff85c30ad9) (w 0x120c256805b1449 0x252c50f8793063e 0x16e4516494b818a 0x123c27f8190943f)))) (q (q (q (w 0xf2c00c83010916 0xa4406385630842 0x14742cf87190526 0x543cc848313b2) (w 0x1e3c4a580c5001a 0x108651684bf143e 0xcca4a5c15b08f1 0xe6425c823f0cc2)) (q (w 0x276428285110f3a 0x102c3c782930ebe 0x40a330c2e905d6 0x198438c4a258aae) (w 0x102c38c44218842 0x15b251fc78f147b 0x283c38c4a41890e 0x19dc43b87f11487))) (q (q (w 0x10944fd83cd135e 0x279c38c49fb8f1e 0x28fc3c785b913f6 0x267c2d549fb8f26) (w 0x10844fd499f8b4e 0xaac0fb882e93f7 0x25c0ae80b30172 0x18c38c87010f3a)) (q (w 0xce41c5839b0732 0x1fc435986650666 0x290c17482eb096e 0x27ec2108793018a) (w 0x1acc3328a30818b 0x16dc3ce84b51402 0x27ec0628a270ebe 0x462062c4210f26))))) (q (q (q (q (w 0xc741fc41f781c2 0xff4070885e8557 0x156451744218782 0x31606287a0905f) (w 0x5e4506862f04e5 0x13bc157848d0b2a 0x151242fc25d10a6 0xf141ee45458032)) (q (w 0x27de00c89f693f7 0x15124c2c4ef1309 0x27da2a2c3a10f32 0x3f451947998f32) (w 0x2806065811893ef 0xf5a506c2050a05 0x15f4211486590ca 0x17262e482749463))) (q (q (w 0x15b2519c37f0b59 0xaec4764a3f899a 0x290e3f8879291db 0x2916121839d0a69) (w 0x108a523c15b08f9 0x16e45234a498876 0x56c4f14a4b8f42 0x293621d87a113c7)) (q (w 0x1e4a527c3c7145d 0x70c3f88193095e 0x199c32e861f10ee 0x12e4120806b066e) (w 0xdfc1be879d0e02 0x29343cc85450746 0x292c1c582e905d6 0x1fc40c98632949b)))) (q (q (q (w 0x197430f88770386 0x90403583370cce 0xdf43ce87010972 0xbac3cc85450746) (w 0x29222a2c38b05d2 0x31452685570aba 0x3163d08a4b0a8a 0x3143af8a3f0f41)) (q (w 0x26d2062c7a10b72 0x1e4a2a2c6b30cca 0x197443b87f113ae 0xba4175806b066e) (w 0x1e8451f875f0972 0x1e741b0835d0716 0x3141d48701074e 0x28f43d085b91496))) (q (q (w 0x15143f840c58f42 0xe6425884bf0f26 0xcde50c80c50f1e 0x1c643c986610ad9) (w 0x26d432e88770fe2 0x289c3af83990972 0xcde19b80c50f1e 0x9ca2a2c23f0a69)) (q (w 0x5ec44e46338572 0x9d44f082d105a6 0x178441b82df04e6 0x26d4333865f0ca6) (w 0xa4c3af823f0972 0xa443b9825d0572 0x143cb87370e32 0xe64062878f0012)))))) (q (q (q (q (q (w 0x1e92002c0c50f1e 0x1619b80050b62 0x16dc3ce40099422 0x26004856d000a) (w 0xcde33088771485 0x10243c389e10cee 0x31600480c50f1e 0x217a19bc3370011)) (q (w 0x26bc21285950aae 0x1e9427783370cee 0x10241488773018a 0x24002879d0b6e) (w 0x283c002879d0992 0xeac04480ba800b 0x15dc16489368013 0x160028718818b))) (q (q (w 0xcde2a3837f0a7d 0x18aa330c5b31425 0x14fa315c7970e6e 0xc941f8451b8a36) (w 0x1600287a08e03 0x122a38cc3c707e5 0x157439bc48f13fe 0x1e4e1c5847a8f0f)) (q (w 0x15dc27785b30b29 0x1e660fe81908f2f 0x1a323f8c2b905c1 0x1ec400c8013003a) (w 0xab616a82ac8f63 0x92c0f188e71206 0xc7c4d1485f84a2 0x18e244ec3f707e6)))) (q (q (q (w 0x26cc14482d1017a 0x10142b64639850a 0x26be01f81909347 0x155c246848b03f6) (w 0x16f427788530b2a 0x26d625989ca90a7 0x26060f188c71301 0x272e06680cf0ba9)) (q (w 0x15dc16b85b10b55 0x27fe217890493c3 0x4c00c801d0d55 0xa840f14a0f8e4e) (w 0x16642ca82031423 0x1b6e36d82749427 0x124250cc0f910b5 0x1e6c0bf4a2789fe))) (q (q (w 0x18942e9860701e2 0x7bc2c84a3d8c4e 0x8a41c385229487 0xaf452182729493) (w 0x1cfa521c7ff10c6 0xc4411f849d0d5a 0x12fc26487490ea2 0x1ab60b7816b0962)) (q (w 0x18ce0b4816d0c65 0x257e2b7895f11c1 0x8fc37d807b0e5d 0x21bc31946fb8486) (w 0x18ca437c7330572 0x1ccc39781bd1132 0x5a40b582910526 0x1d4403186fb037b))))) (q (q (q (q (w 0x1bee2d887590b6e 0x4640a8829110dd 0xa4c397486f8ad2 0x1d6437d886f047e) (w 0x32c2db85b10ea2 0x18cc14887328df7 0x18f443185b10eb2 0x3b40b6816b0512)) (q (w 0xc4424e46fb8df6 0x22660b7816b10df 0x8fc39f4a4b8e92 0x1a2634483ea949b) (w 0x292a528c18b1235 0x14444944a4b8986 0x1cfc45a853494a7 0x22d625c8399047e))) (q (q (w 0x16b252ac3ff143d 0x29661678a578a0a 0x275252dc2910e21 0xd9c1844a5d89c6) (w 0x16bc2ac83f894bf 0x298e2ac83f294c3 0x1d52532c42f1025 0xe6c2364a5b94b6)) (q (w 0x29a61c1883a94cf 0x218c3194a6b8956 0x14b2536ca5b0e66 0x12c45254a6f8a0a) (w 0x18c0fb4a4b934a 0x8fc17281bd02a2 0x10243978a4b0ea2 0x296c39982b90526)))) (q (q (q (w 0x1abc325873d0eaa 0x18f414480ed0e22 0x5ae0b6816b14da 0x186c0dec4b91499) (w 0xa4c39786330c6a 0x1b520fbca5b0e66 0x232431786fb12be 0x5bc0b682b90c66)) (q (w 0x10bc1db8a5b0e66 0x1444081416b82d6 0x1d1420589a482df 0x5ae0fb875102d6) (w 0x5ac26686ad0e5d 0x29b431e416b8eaa 0x1e9a0b5c71102d6 0x16cc49b41f7885a))) (q (q (w 0x1cfc16c82728d5b 0x190c30f85e111c2 0x5b425b88990d6a 0x1cf652d873302d2) (w 0x16a43a885051169 0x16a647082cf14a6 0x24dc0dec1bd0ea1 0x218c30d8273055e)) (q (w 0x5b42d4863d0c7e 0x16a652d873302d2 0x15b42d4840b0e89 0x1c443aa873d0e92) (w 0x16a60b587590aee 0x1ff447082cf1435 0x13243a88a4d0c2a 0xa4c39785a90962))))))))) (q (q (q (q (q (q (q (q (w 0x5ac3ac87110eaa 0x9dc37d87108b53 0x296c399816902da 0x1d542d885a88df7) (w 0x248a0b5c16b0eb2 0x5a40b68273055e 0xf822d4ca5b0e66 0x178435a473d8ab2)) (q (w 0x226617c89d68e93 0x1c420b7c4c302dd 0x100c38844c38526 0x15b245ac16b0e82) (w 0x22d62db88b50992 0x23262db84c911c9 0x18d430d88b50379 0x6f4261872e837b))) (q (q (w 0x14da261c6fb037b 0x138c36987450732 0x15dc4c9861f0b52 0x8fc139873f055e) (w 0x5a40b682930e5e 0x296c39988b50ea2 0x1c4426184b1037a 0x5a4319875882d3)) (q (w 0x5a60de8a5b0e66 0x1c4420184c30ad9 0x5a60b5874102d2 0xc220b5c4510b29) (w 0x122c228803f807e 0x24dc2ab859d091a 0x5a60b4875482db 0x19ba0dec2ef0cb1)))) (q (q (q (w 0xbbc24044c385de 0x12061b78a0c85df 0x3122d4c3c1142d 0x15dc3ca40c58b66) (w 0x13b626984ec8c67 0x96232cc23b1045 0xec212bc25703b6 0x18ca12cc3b3068a)) (q (w 0x132442943b18b62 0xd5621983548767 0x18ce213842d0685 0x167448685590911) (w 0x3ac164844f0b32 0x18ee31d83d08913 0x215a337c5b51151 0x5b237dc579087e))) (q (q (w 0xfa0b6c5bd09de 0x18b201fc48d06ca 0x9160b482450c56 0x116224cc3110931) (w 0xfb2311c6230d22 0xf1c1fc462b8622 0x1a4613282888c5b 0x23d41e8471181de)) (q (w 0x1cbe3ff88370866 0x342399c2130a1d 0x3460b485c70be6 0xc3446d83750675) (w 0x1d0630281808e7f 0x1d161cc839b0e15 0x1fca3a8c51f0b5d 0x1d5621784671052))))) (q (q (q (q (w 0x1d6607780f101a1 0x11ea3cac44b0b35 0x14d2411c3a70892 0x1632105c20b0426) (w 0x266c16f42138576 0x8941008a109053 0x52442681310266 0xa1402680f28403)) (q (w 0x1541fb4225850e 0xe8c009405180a2 0x13f42ca48538752 0x22d62de856c90af) (w 0x65a36ec1690db9 0x5a42e3419782d2 0x2e0b4800a8b8f 0x17522e5c1690b95))) (q (q (w 0x5a42e645d582d2 0x174e0b485d28b9b 0x18a2313c1690c4d 0x5a4312462982d2) (w 0x17460b485d08c4b 0x1b8a0ecc16903b1 0x5a442a46e382d2 0x8d60b4823490ab)) (q (w 0x1b6a31cc1690c71 0x5a44e546db82d2 0x5a60b48a3c91c3 0x239639583fd0f85) (w 0x23941fd84090e3d 0x1ea4201871c91cb 0x1ca420487b291eb 0x35406e87a29247)))) (q (q (q (w 0x174c30881a292bf 0x1916322868e9337 0x23d2347c5d30c4d 0x174c30448f591ca) (w 0xe6429a49cb82fe 0x4c00c86c0941b 0xd0a360c7cb003a 0x10fc50747cb8baa)) (q (w 0xb4411a4a1188a2 0x28f617082e5142f 0xe34525c30d0665 0x8141018136949b) (w 0x5ce0b988fa94a7 0x23ee07e80510231 0x9cc13a80291395 0x296e18683e89397))) (q (q (w 0xc4418988e10985 0x29c605e80d094db 0x29ce22b84550cd9 0x29d61b5836108ed) (w 0x124253bc2fb0f95 0x64c4694a798612 0x29ee02a883a91a7 0x19b253ec4bd0955)) (q (w 0x20ec2574a7f837a 0x2a0e0cd88cc9503 0x1c02542c3090925 0x2152543ca390782) (w 0x17743684a8989ce 0x2a2e18883328bbb 0x26be24689af0915 0x78626f84db03c2)))))) (q (q (q (q (q (w 0x24e226dc0ef07d5 0x24e226fc05d00b2 0xbca02bc05b00ae 0x58c08c80dd01aa) (w 0x2a3642182de9273 0x2a3e12f8261032d 0x244a43dc31110f5 0x1892489c31901e2)) (q (w 0x25a41424a918c0e 0x2a4e321887712d3 0x21ea54ac0fb07ed 0x1b1243dc7f910ee) (w 0x142442a4a978c52 0x2a6e13882e49533 0x786149829103c1 0x1c9a54ec7f90c55))) (q (q (w 0x214424c41e183c2 0x2a7e07083de8e4f 0xb7a550c25b0509 0x159c26e4aa3855e) (w 0x16419241e183c2 0x2a960bc849089bb 0x1ae2553c42b12f9 0x65c24e46b98ba2)) (q (w 0x2aa616787f0832f 0x2aae31281990b99 0x1622556c23f05bd 0x162a557c571082a) (w 0x20ea558c573056a 0x8ec16f4ab380ba 0x7ac2964ab58576 0x10b423641eb8a6a)))) (q (q (q (w 0x2ae61bc845a956f 0x2aee1ba83770665 0x24ca55ec03307c5 0x1bc50c493381d2) (w 0x2b061698168957f 0x21ea561c5490935 0xb4442a4ac58336 0x2b2607885cc958f)) (q (w 0x1892565c2d10c49 0x6844894a05940a 0xb6c0fb88549227 0x6dc13941f785a6) (w 0x190c2f082df119a 0x2c2fe41b78ca6 0xbf41ec400b844a 0x17f60a98a28844b))) (q (q (w 0x1732514c8fb0649 0x7843ef4acd819e 0xde41ba853483c3 0x1f7e07885d486eb) (w 0x4da4bec41512f9 0x14b43ed4acf8892 0x2b4e11f81c295a3 0x14da56ac4330685)) (q (w 0x28cc1d74ad78486 0x134c26c89b695b3 0x281e2da8a0695b7 0x2b7628f82d71251) (w 0x1f2a56fc2630c4d 0x25d2570c2fd061a 0xa40e249758046 0x135c36a4ae38046))))) (q (q (q (q (w 0xadc13c4ae589b2 0x145384ae782f6 0x2ba604b806094e3 0x1892575c4bd146d) (w 0x19b2118c2370462 0x14b2576c4330856 0x85404a4497892e 0x2bbe2a68588842b)) (q (w 0x2bc617d831315c1 0x2bce0a683870b5d 0x1e6257ac35b0a6d 0x2bd41a14037806e) (w 0x3bc1f647998dda 0x120c2888a7c95eb 0xc4c033833894fb 0x2be60cd849e95ef))) (q (q (w 0x19ba57dc2af0ded 0x12f42454afd8a3e 0x1af607786bc95ff 0x14da580c4fd0321) (w 0x120c57f4b03847e 0x78e0f081e295ff 0x231a45ec1e11179 0x78448148c783c2)) (q (w 0x22c60f088b09207 0xb1a4b1c1e112c5 0x7844b242c783c2 0x4e0f0801292cb) (w 0x7200cc1e10031 0x7844c6401d83c2 0x284e0f08a12931b 0x260242fc1e110bd)))) (q (q (q (w 0x784429498183c2 0x8060f0820090a7 0xa120b9c1e102e5 0x12742868551042e) (w 0x3420f0c19b15f2 0x15d436a40d1800a 0x4c00f42ef85de 0x2c1616986268aeb)) (q (w 0x1aa2583c01d0d29 0x2c26009801d0032 0x15d2585c43b141d 0x272a2bac01d0032) (w 0x13cc2494b0d9486 0x188a587c4cb030a 0x25b62a4841712da 0x2c46009801d0cd5))) (q (q (w 0x27b2589c9ab12c9 0x2c5616389ed85ae 0x211a58bc2d703c5 0x2040204b1989fa) (w 0x2c7615c85909637 0x2c1a58fc54d04e5 0xb7a583c0130032 0x2c8613989cb03ce)) (q (w 0x2c8e15882b70c4d 0x283a58fcb1f0b19 0x147c28e8a13088e 0x15dc389866f033a) (w 0xb7429b4b258b6a 0x2ca618983ec964f 0x25924f7c2d713dd 0x27bc16389c39386))))))) (q (q (q (q (q (q (w 0x2cae2da857702be 0x24da596c2d70b59 0xb5c3a84b15962a 0x2cbe16b88c68ea3) (w 0x2cc62bb81770b5e 0x14dc29682330a1d 0x2cce1f6862b0652 0x2ca259ac9ef12c9)) (q (w 0x231c4134b2981e2 0x231c12380b0904f 0x2040988137027a 0x2ce604d80b0966f) (w 0x78a59dc5b5104d 0x78a59ec249049e 0x4cc0438b3f823e 0x5fa5a0c8c7026e))) (q (q (w 0x23041eb4b438c0a 0x2d161c185a69183 0x182425c09b1095 0x8020d2c1a50142) (w 0xb1c2cc4b47823a 0x10662b884189693 0x2d2e22589ef1675 0x2d2a5a6c08d0081)) (q (w 0xb4c4664b4f8b6a 0x14fa5a8c50f0e66 0x2d4e2628511049e 0x78a588c0191621) (w 0x68a492c8c7124a 0x1c4435e820f841e 0x2d1e07a8b4696ab 0x2d1a53bc2fd14ed)))) (q (q (q (w 0xe8423d4b578036 0x33c2e68aec96b3 0x2d6e1eb83d1019a 0x29ae2638a6b0959) (w 0x10241ac8350c55 0x52a5aec4930902 0x22c0974b5f9492 0x2d8e0c2891a96c3)) (q (w 0x2d9607a80f90f45 0x1b7a28ac5150955 0x208c1d08b678876 0x16ec5b4c47d08f2) (w 0xe8c1d486de96d7 0x78c47382ac96db 0x299e0a98a66855b 0x25b453b83570665))) (q (q (w 0x15242b8849906f2 0xd5e188858d0b22 0x12323cfc0710f3d 0x29da4b6c4ef0996) (w 0x147c0814b6f81de 0x244c2ea4b71898e 0x140a5b9c7eb0686 0x123c2468b7586ce)) (q (w 0x2de62e68a7296ef 0x18ac199845516dd 0x2ca418887e90fd6 0x194c3694b6f876e) (w 0x2df628284aa96f7 0x123c246803d14bd 0x1e7e126879e807b 0x297e3fc887716e5))))) (q (q (q (q (w 0x115c1c883170dd5 0x2dce08e814a8dd7 0x126e284819f0935 0x72544c4e51511) (w 0xb8a5bfc43b0892 0x54c37f4b7b96f6 0x82e105899a9703 0x16ba4cdc28f0e55)) (q (w 0x20ac4cd4b838a42 0xc4c447499b836a 0xc24458488f9652 0x6d44158716970b) (w 0x25744b2499b9336 0x120c260803c92bb 0x2d9a5c3c3110fae 0x120c0b74b678892))) (q (q (w 0x10e422385749713 0x2d6c02388249717 0xccc19c838f0a4e 0xae44db858d079e) (w 0x1a143ff88370622 0xedc3158687122a 0x2e364da8a768a4f 0x16ba5c7c51d1075)) (q (w 0x1e8a5c8c14d1492 0x26d45ad4b93823a 0x15240d088370d62 0x149c49086850d0e) (w 0x9741db83110c56 0x6843588b8c96b7 0x248434385490ae2 0xc44315852716b6)))) (q (q (q (w 0x149e066825d076e 0x188a5adc8631619 0x2e361f687f3061a 0x10cc215862f0ff2) (w 0x2e561db85cf04ea 0xde42f38a4500d9 0x29dc2e588db0e7e 0x21c41eb82fd15c2)) (q (w 0x1cfe3fc89150d9a 0x82a570c3b71719 0x1b34144833d008e 0x1a2c3438643122a) (w 0xf3c23b838b15c2 0x117421284330856 0x11642e686928417 0xfb43f98b29061a))) (q (q (w 0x25ac5604b8d876e 0x1ffc521828704e6 0x1a2c34286430bc2 0x235a560c25d0572) (w 0x1fcc5c68a6d082e 0x82c46bcac107da 0x3342dd87e30a4e 0x4345b28b950042)) (q (w 0x56c22e83b701da 0x9740da87a10572 0x1784590420b9336 0x137c5c74b978ca6) (w 0x64c16784ab095a 0x1a2c3218289050e 0x235c1f2842b171a 0x33c3eb84830982)))))) (q (q (q (q (q (w 0xedc5ca8527019a 0x266c3d082b904ba 0x236c11d837491af 0x17843fc86d11396) (w 0xccc333865d0cca 0xf3c1a1838f061a 0x266c12e81b511c2 0x18d439f8636971b)) (q (w 0x10ac5c682750c5e 0xae40da83b70866 0x29ba39fc99b04ba 0x120c26084a90d92) (w 0x1f5c48284e5072a 0xc341888af10686 0x1b2a537c7a10616 0x79452289cb1066))) (q (q (w 0x69404b81e30e1a 0x1d5c3d081b500c2 0x2d361828b4c834b 0x130419081a50f46) (w 0x7360e981d1039a 0x127c1678b970d69 0xc840d2819300ae 0x1cc3d081b50fae)) (q (w 0x12b42d184de834b 0x69424181a90956 0x1e40c48b4c834b 0x1b7c0e681a50f46) (w 0x8045a3811f0242 0x11641bc837316ce 0x1f8c0ad875708ba 0x178458641a58b76)))) (q (q (q (w 0x236a0e6c68b0d0a 0x32c1f28a6f034a 0x7342e788e10d2e 0x235c07880ef0e7e) (w 0x117410585bb0fc6 0x266c3d082b904ba 0xe740aa41a5836a 0x139c11d86590a6e)) (q (w 0x1bc42f086cd1396 0x6942b8858d0dea 0x173c06785cd0c06 0x235c07880ef0e7e) (w 0x6d414c85bb0fc6 0xae43d0845d04de 0x16e43f3899b04ba 0x28dc18887d6834b))) (q (q (w 0x33c56083ed0616 0xedc07685cf019a 0x132c21782b90f42 0xe6c18888a483a3) (w 0x29f438687d702a6 0x46403181cb00f6 0xf941e6840d02ae 0x82e2e780cb0f9e)) (q (w 0xae4217872b03a2 0x266c3f385c50f9e 0x54c4e241d1834a 0x223c02389208643) (w 0x1fec3f946978626 0x17343198a73149a 0x10b406680cf11c2 0x1fee3fd8332911f))))) (q (q (q (q (w 0x1c824e2c0ef0e7d 0x7440d28b0d8526 0x2d1e14981d0834b 0xd0c14484e5092d) (w 0x238431e86c90dda 0x10bc0da831916b6 0x125e4cd80cd04ba 0x18f45a6c1930511)) (q (w 0x2ca41858b5b094a 0x97415c8ac107da 0x14b42728a72971f 0x173434d86c908ce) (w 0xe645c780f116b6 0x1fcc22a8496971f 0x3341db8ac107da 0x10bc15c85cf019e))) (q (q (w 0x125e3aa84571336 0x14dc37a82dd172d 0x119c53984e5163a 0x173434d86c908da) (w 0x6d424b80f116b6 0x173c06780cd04ba 0xe644cd842f0572 0x97415c8b8e892f)) (q (w 0x125c39189d90a0a 0x33406785b70e52 0x69421782930b9e 0x6d41db82b9000a) (w 0x21520d2c1d11336 0xb4415b82db0dd6 0x190c2f0828704ea 0x18ac490868b033e)))) (q (q (q (w 0x2dba0cfc31104ba 0x19dc33e87f9122a 0x6945a3872c83a3 0x10cc2158854834b) (w 0x1ae635c84ea8dd7 0x1d561cc894f0fd1 0x149c3eb84c112b5 0x1f8c2e7837d06fe)) (q (w 0x11e45b4842516ce 0x1e840d2810d10f2 0x266c3f381650572 0x253e39580ed0f9e) (w 0x1b7a33fc2d50cfd 0x11ec0908b478742 0x59441187570402 0x145c279854296d3))) (q (q (w 0x4445b48b6708de 0x19fc0f18b6b167a 0x1d5c3e7816513de 0xdd4285837a96d3) (w 0x29bc1198211071e 0xbec2b886270cda 0x16344b585d30b9a 0x1bd406788e107a2)) (q (w 0x177c31e86c910e2 0x2d6c31b85e11066 0x3bc07889cb0e7e 0x7945b487e311ae) (w 0x6d44f7867f03c6 0xae43ab87a1034a 0x266c3f3816504ba 0x253c39587cf076e)))))))) (q (q (q (q (q (q (q (w 0x28dc53787e28423 0xc2c22a85d50982 0xfb43f98b290fae 0x173c0668ac10c56) (w 0xedc0768b650042 0x10bc4cd82b90f42 0x266c15c820a86f7 0x82e1bd842f08ba)) (q (w 0x12b4255838314f5 0x130424181190396 0x173c3eb80cb02ae 0xdec10587e3092e) (w 0x1e841f283cd081a 0x1174395899b0572 0x72e3f38211085e 0x238448a8a4b0685))) (q (q (w 0x2b8434b838b0d0e 0x10cc21583cf08f6 0x97422e83b7084a 0x1c8c1858a368417) (w 0x5a2108c62b07da 0x163c16882d303de 0x1ffc143896104e6 0x1a2c34286430bc2)) (q (w 0x9741db820b0422 0x7be06780cd0572 0x2d4c00680331361 0x2c3c0c284f30612) (w 0x27bc33f8965167a 0x8440f785c88417 0x133c1e6820b01da 0xae412e8713000a)))) (q (q (q (w 0xa4c1db899b1046 0x7be0ad81a50396 0x7bc105c2930e59 0xa4c0e541ef8396) (w 0x178437a83568423 0x272c32f86af07d2 0x1cfc0f28b5b039a 0x149c07680f1166a)) (q (w 0xae40da83b70622 0x266c00280cd04ba 0x294c27f8b0a839b 0x259428e8185091a) (w 0x1c8c2418b710206 0x32c266815b039a 0x1ca40e5845d034a 0x2ca44e241cd8e26))) (q (q (w 0x9d431787f9172a 0x1ca412e81cd0b9e 0x266c1db82b90422 0x82c0f7800508ba) (w 0x48409841cd8396 0x8462078a3e83df 0xd5e1f283cd0526 0x6960e681a50396)) (q (w 0xcea0e5c1531145 0x90c1714047808e 0x16d43e741cd82a6 0x72c386437b834a) (w 0xf420e5c06300f6 0x115c1db8a77111e 0x11a24bc0cd08aa 0xc4c3438921122a))))) (q (q (q (q (w 0x2d4452240479652 0x74403686430d9a 0x179431d86810cfa 0x29dc44784970d8a) (w 0xedc02388e10b8e 0x115c1cc825d036a 0x266c06780cd08aa 0x18c319863a892f)) (q (w 0x3c408c88e114ee 0x32c066849701da 0x115c1cc899b076e 0x1834107449788aa) (w 0x190c17782870512 0x1a0433b81d10562 0x160c0da83d710ca 0x266c12e8047034a))) (q (q (w 0x2d459941d1876e 0x18fc32084e30d9a 0x120c2608b550916 0x19a43eb860f0d86) (w 0xbec53b819f14e6 0xedc02381d105f2 0x266c12e87a1036a 0x67e22a84570732)) (q (w 0x3bc1f38a771181 0x115424b819f01e2 0xedc0ab87a108ae 0x2e320cfc72b0732) (w 0x119c16d842d084e 0x190c34c828708d6 0x1fcc023868b0ff2 0x3341cc825d076e)))) (q (q (q (w 0x270419040479336 0x72c38682f9079e 0x4640e981cf00f6 0x1e84065804701da) (w 0xb6c23541cf82ae 0x178434c828704ea 0x1fcc34587f90c86 0x2e1c46d41d184ba)) (q (w 0x19dc0bc81190ff2 0xedc1eb88690396 0xf341f2845d081a 0x9dc15b817e8397) (w 0x109c57841d384ea 0x1fe443888db07aa 0x18140e9862f0c6e 0x3bc0e582fd0b8e))) (q (q (w 0x73c0e880ed01e2 0x16cc3f18399033e 0xdec22e840d02ae 0x1e840d283b7079a) (w 0x1cac12e83e5036a 0x7dc143419f9336 0xadc15886430d36 0xf5c4328681106e)) (q (w 0x21040e641cb84ba 0x24820e7c39f02a6 0x1a3a0e8c1a10632 0x2c120fbc2d105a6) (w 0xb5c56c42ef85a2 0x165459d8b3709f6 0x112c06e847b1012 0xc665b280790aee)))))) (q (q (q (q (q (w 0x215a190c44b1675 0x57c18c437b8aee 0x57c5a543198eae 0x1cac0cf87570632) (w 0x231a18cc7cf034a 0x1d5c285c59913a6 0x2cc44b645278aee 0x17262bb8517126e)) (q (w 0x4342e484970fc5 0x55c3d08b650312 0x114421f86df0e56 0xc640cf81a50a4e) (w 0x231c58c81e2892f 0x1e622efc9ef0cfe 0x74c0e582d90c16 0x1784366828704ea))) (q (q (w 0x1a0433e87e30c86 0x840c483d50b92 0x177c0768b65092e 0x1094228843f0dbe) (w 0x115412e81570a4e 0x266c0da83b708ae 0x67c3ab87a1034a 0x146a0e5c3190e56)) (q (w 0x74e16188c7167a 0x74c4c28b3d066d 0x20620e9c4cb09de 0x74c07687e3008e) (w 0x114421f86df0bbe 0x72c0ab8527084a 0x67c3ab87a1034a 0x692023c3190e56)))) (q (q (q (w 0x1ca20cfc0470b62 0x102c23e41cb8526 0xc6650a832085b3 0xc8219bc8c70b31) (w 0x125e50a87210e26 0x2c9457e84391425 0x1c843898577033a 0x1c8228dc2930e46)) (q (w 0x149e14987130632 0x67c293845d06ad 0x26fa0cfc1a5008e 0x25920d2c0c7023a) (w 0x231c4e1435789fa 0xc22293c7130aee 0x3c40e845c9801a 0x664189892083a3))) (q (q (w 0x1a3e1cd886a8bcb 0x88a34bc06b11f9 0xba453b473f94d2 0xb1c58c89649013) (w 0xf4240cc19d05ae 0x2840f148339132 0x3c40cc868890af 0x122c580848e8333)) (q (w 0x16e02d84ac90cb 0x1f5a434c51f0955 0x5cc434488f8966 0x10fc2cc486983c6) (w 0x13de27b81e29133 0x128a451c2d503c5 0x23c36f44a38496 0x230609981370242))))) (q (q (q (q (w 0x1324241803f13ad 0x211c4d588c6807f 0x642423c4ef0aee 0x7cc24648d7801a) (w 0x97c0cb41f3935e 0x9d40cbc55104c2 0xb5616a8b16929f 0x211a0b6c4c902d9)) (q (w 0x17844ef496d8e96 0x26161db83d50d02 0x5e424e874904e5 0x1d26245849308fe) (w 0x1fe443b87eb03c1 0xf4434086770c86 0x2384362874905f2 0xedc12e819b03a2))) (q (q (w 0x132421284ef0a4a 0xc444c28005055e 0x16f4212896d096e 0x7861e6816d055e) (w 0xa542058747108d 0x13bc1d9803f03c2 0xf342de84c90ada 0xfc39a8846807f)) (q (w 0x2940a3403f8b7a 0x114421f88c71622 0xa5408a810d025a 0x13241d9816d0ada) (w 0xf342de803f0e62 0x12f44ea403f852e 0x2cc10e825483c3 0x231c4c9421d8176)))) (q (q (q (w 0xb5c12ac96509fa 0x13ec0b543b39436 0x45408685de82d7 0x1d4c25f856d0b7b) (w 0x1664157894e8bbf 0x204c1eb842505fa 0x178441b86b115ce 0x1fa434586850d0e)) (q (w 0x177c3ea84b70622 0x1f6c3ce85770e52 0x3439f4749876e 0xf5c17c8865108f) (w 0x14142a286c9106e 0xf9425f848313b2 0x253e1cc84b9076e 0x15dc2cc82af13bd))) (q (q (w 0x178441b8813084a 0x2b9a4b6c6d30d92 0x109c34584ed0bc2 0x1d543f48507085a) (w 0x13b600283b70b06 0x1d2c4c98b2f1251 0x14d4271850509da 0x8fc4a7896d0a6e)) (q (w 0x13b63a484b90732 0x190c0ce82cf1505 0x177c3ea87e90d16 0x231a2efc3b70e52) (w 0x13644fc474995ba 0xccc4708a6d0c66 0x119c1e78af7149a 0x1b2c368880b107a))))))) (q (q (q (q (q (q (w 0x276428285450d92 0xe6425c8005076e 0x1fa41e787fa89b3 0xe641db87550622) (w 0x10942ee85368ff7 0x15dc4c9859909c6 0x253c4f088c6929f 0x8fc26c87fb0e96)) (q (w 0x13b42ef84b90732 0x13b63a983b289b3 0x20dc17184611025 0x151436986c90ca6) (w 0x251c50d8505059e 0x29dc3a683568bbf 0xf444c981c500ce 0xb7c23082af04e2))) (q (q (w 0x194c30f883705c6 0xd5e2a286d30d92 0x8fc1cc84b90bbd 0xb3c11383568bbf) (w 0x144a38a1b0a0a 0xe6411f85df019a 0x115c22a84ed0972 0x16621abc3b709b2)) (q (w 0x97c42a44d98e92 0xd5c39883b289db 0x2774184878686af 0x5d625f81750022) (w 0xc8446388990d81 0x14742bb816b02ea 0x12fc24181030a3e 0x27aa0bac357079a)))) (q (q (q (w 0xbf40cb43218896 0x267c2908254832f 0x9562bb8747128e 0x5d412a8321092e) (w 0x14042ce417586ae 0x219212ac8c703c6 0x1c9c3e943218612 0xd5e26a84d70e76)) (q (w 0x5d21d9c2331645 0x16f420741758b62 0x16c439a83e5145a 0x21dc57c449788ba) (w 0x251c28285450d8e 0xe6425c877d0dc2 0x135c1e6849689af 0x1cd418c44978f02))) (q (q (w 0x5d43ae84970ef6 0x23bc373403f807e 0x209a0bac02315c6 0x141c54c43198896) (w 0x54c42082e4892f 0x16f60bd827289af 0xa5a2efc0dd1231 0x22c53c4727807e)) (q (w 0x70a0fec08f03fa 0x2a3413a474980ce 0x209e03388f28ff7 0x1792420c06f0f45) (w 0x8a454045e581e2 0x2a1a050c0a50142 0x240c156422987f6 0x22661758af0855b))))) (q (q (q (q (w 0x2a22477c15b169d 0x135424b491989a6 0x28611080a0892f 0x2d52100c1570401) (w 0xba43cc4007800e 0xba60088b368443 0x2d5a3ccc1590f3d 0x1cec11040d581aa)) (q (w 0xba60ac82e88443 0xa442d887131031 0x1a43e5403f807e 0x12dc3ea4395872a) (w 0x15ec27b473b8972 0x13de46385990b3a 0x13bc589846f10fd 0x146c25987290f2e))) (q (q (w 0x16c42b6821108ba 0xf3414987130aee 0x84601f819f07ca 0xfc10882930e49) (w 0x692108c03f099a 0xd942ca41a58242 0x15ee108872a8a37 0x147406e897f0265)) (q (w 0xb0c33f88af16ca 0x120c5b181a510d2 0x1e7e2bb81570eae 0x1e5c2d981d312fd) (w 0x12cc3f141d38eae 0xf343cf87d703a6 0x11c258857b07ca 0x15ee10887dd0e4e)))) (q (q (q (w 0x19da3cfc3831565 0x12723e5c6811526 0xe5419c487f9316 0x1e5a1cac4b90666) (w 0x1d5c58a494f884a 0x15ec3f185b30aee 0x12d40df496d8422 0x266e50387ce930b)) (q (w 0xb4c1868a970a1d 0x283458181f105a2 0xb9417187e911b6 0x1a7c32987f90d9a) (w 0xedc23586a50d32 0x26c61cc823f0972 0x205c08e80af1099 0x46403780750f46))) (q (q (w 0x54c38682c901be 0x2bec17240af82a2 0x245432986d10d3e 0x20241ca86670cca) (w 0x26c41f3845708aa 0x11741cc840d015e 0x1e843ee83cd07ca 0x3b411f84b90aee)) (q (w 0x205e39580f101de 0x1cac40b8b2b0f9d 0x15ec108875701da 0xb2442749b192da) (w 0x1b3434c8b0308ce 0xedc1f586870ff2 0x18a2427c3990972 0x8840f882d105a6)))))) (q (q (q (q (q (w 0x1b3417282e307a6 0x1a6c34f8653106e 0x88623689090d4a 0x1d443638a9d0fad) (w 0x294c27182ad0a6e 0xb2406f81570b36 0x10941e9c5770eae 0x16ba4dfc399076e)) (q (w 0x27409f80b306fe 0x1d4040897f025e 0x2d9416480df07a6 0x5440a980af0e1a) (w 0x115c22a89bf0442 0xe64206872b109e 0xedc1e683e508ba 0x12e42bb857b0fba))) (q (q (w 0x1dbc4d8896d047e 0x8442bd899b0422 0x21a4160899c815f 0x120c48d803d0443) (w 0x12c425987d7030e 0xf344b680af008e 0x15ec10887570fba 0xb060908148815f)) (q (w 0x2062427c19b11e5 0xfc14d491b8b62 0x1d5c59682ac92db 0xe7c41f81cc9337) (w 0xb5c5c141cd82a6 0x26c603a8118933b 0x16bc1848257027e 0x14742488207025e)))) (q (q (q (w 0x11442c9818b03fa 0x1d441e982ad12fe 0x12e41cc88171032 0xf341f28157081a) (w 0x8fc3ab8577076e 0x32c4b680c50fc6 0xb2401f876f015e 0x3420fec4830e4e)) (q (w 0x2484033806904ca 0xedc188881711e6 0x1f5c0cd826f015e 0x1dbc06287e303fa) (w 0x40a0fec03f0e4e 0x95e24184bf0a3a 0x1f3c39387471235 0x56c23d41fd83fa))) (q (q (w 0x190c358896887a7 0x1b7a2c9c68b0d0e 0x13ec04883d30746 0x24342ce8137031e) (w 0xc6416486fb03b6 0x57c39387570896 0xfc0fe80af0196 0xfe0fe85b512da)) (q (w 0x8820e9c21103a6 0x120c5b1857b030e 0x74c3f184b30fae 0x12c43ab80af0196) (w 0x8443ee803f008e 0x11e1ae8308807f 0x2be59e84f910d1 0x74e0eb82b11395))))) (q (q (q (q (w 0x13620ebc3c51269 0x25120fec5770b62 0xec1f1421181b2 0x8d2110c3071262) (w 0xecc17143198562 0x3a409b43b385c2 0x214c05943c58102 0x53209ec121027a)) (q (w 0x86c0f143d3813a 0x85610a80aa8437 0x24c2174c07705d1 0x4f226cc4830312) (w 0x220a09ec08102b6 0x79c172457b81b2 0x28b213cc2b704f2 0x1b145a8459d880a))) (q (q (w 0x16762df859c8df7 0xbc219bc44f066d 0xc041a88019003a 0xbb41f44351860e) (w 0xf0c46142eb85d6 0x5a2176c44f0af2 0x2a6c0e2416982f6 0x1412e81688af3)) (q (w 0x140628081e282d3 0x15e6329861f0af1 0xcdc0b9801714d5 0x120c4ec851f052a) (w 0x113c2cc82c306f6 0x34a0b9c5770b62 0xb0e00285c70be6 0xcde161802904e5)))) (q (q (q (w 0x2d021bdc3bf09b5 0xac0ba44db82b2 0x2f416141758972 0x1c841f281728b33) (w 0xfc38e872b0b3a 0x8fc12186fc82e7 0x171e03385d28b3b 0x1e6a2f9c0970165)) (q (w 0xa4161472781e2 0xcde19b89de8f37 0x158a40bc4c91349 0x121c1f148198786) (w 0x214e28b8946890f 0x2484144854f10fd 0x220e5a684ac90ff 0x712193c3270711))) (q (q (w 0x1da21c4c9551156 0x230e39d876d0966 0xb3c57c898b1505 0x27b4451490d8a0a) (w 0x92c0f148a39406 0xb8411d82ee9237 0x191421a492185ca 0xbac1bd87de886b)) (w 0x124c24184d08c8b 0xbe427181790922 0x1ac4358537038a 0x2418482)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,11438305440071300743187),(4,8892253978219376681096),(5,767548818697306953360269688836),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,810728206269186100),(23,9187550532977523703905),(27,98967322140813),(30,1044959372592316565),(31,16979255381),(35,116562259910788),(40,118761685328007),(41,1044962122310688903),(43,104464813072519),(45,8560329705973257265287),(79,62871780364736985262334088),(80,1040455773099253903),(87,348489191548201966848297795505104807600290),(90,3514711),(98,16980517045),(99,12081062043),(104,234198726703366148),(106,120957017727123),(129,1121527164670107874),(132,1153058409375506585),(135,13208364209916567248966),(158,8301732974134400450693),(162,11275534389),(180,51509734987502575367690101888523583492),(181,140754468946125),(182,1139547611097366716),(183,136905372786914),(185,1139537711398584407),(186,4169401036213244305413),(191,1315075283132653572),(192,1315079681447600132),(200,810742502202318980),(203,3991977687542609264107449937746617761033191465),(204,3468379744108309454855),(206,17181941950),(207,761166618121920597),(209,10847144907794660253702),(210,9224389968032534266011),(214,972895731307806868),(215,126455515512999),(216,126455112851590),(217,126455515504774),(219,15975159623998274682921),(222,26643054691),(227,1044959372122824868),(228,11879637126),(229,136905305170032),(230,508960090381336593),(231,508960090515554321),(232,463918595878305799),(233,762591013652772409687696097286),(235,959364587232329875),(236,1769972931565568044),(240,132506990731428),(241,102266259734690),(244,14020966716625668907040),(245,13577312605488242360365),(247,990912325283381388),(249,8707908162161353302184),(251,32038969473756369778688004),(252,9445818464106941382829),(254,1139547610426343586),(256,8117297060244500955284),(261,138555176591484),(263,10847144917140509089798),(264,139102718173331),(265,1711436586065559597),(266,45199228305374108293393178722989834246),(269,860289795288826018),(270,594274089346039146732810502280),(272,8560307184677793996933),(273,8560329705973257404550),(274,1531274456545263621),(276,1121522765482598606),(280,14610330271413866733609),(282,1819512527466668073),(288,500950148459655933251004264184225405935633),(290,18610368442077862137924355328336510980),(298,77380587498742194661343394),(299,16711999695),(300,131956429430928),(310,102266662445202),(316,11807303344999421444116),(335,124826092160020613624643610),(337,1135011022027194523),(340,968391031027835033),(341,968389382498336903),(342,99517480665250),(352,120409275236502),(353,378313914779222020),(355,1139514621721690274),(358,623988277693590468266422337676),(362,12819202210),(364,9445854485755523760281),(371,80273342496835),(372,76472675419209087589687429),(373,188022797295683),(374,16980336853),(375,222108462866476),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(383,1459212463857246212),(388,116561924366468),(396,14905446626656480796713),(400,626467785914823264191076696196),(401,124825649627337670324174870),(402,126457663250566),(403,71939572733229025648033926),(408,309516143240291881925116133414),(411,93090387433575947713003526),(417,15053020595190753755202),(419,923326993851793540),(421,932334193106534532),(423,986377388634980484),(424,119861063303365),(426,14021056788617746849869),(427,8486011239495138730032),(442,13577312602189103489072),(445,188022797295635),(452,89469365773264254690205732),(458,446469242895869996771437017549746372493318),(472,139104932700348),(473,122113314206249756928679968),(482,8117526762517664243845),(485,981902380739747986),(489,932349587208978577),(493,990910679573217413),(524,126035128804232467466305562),(528,139102651064473),(538,307041169708493863709275947074),(557,32040039506532928642973762),(576,138554573168781),(579,8744806150612281106580),(580,140754468642997),(587,279808000370424893023302664236),(588,13208364209916567371863),(589,13208377720715449483311),(592,131407277514886),(593,8892267488468502978696),(594,136904701427878),(595,8117414164280642797713),(609,27381252195),(619,3579091732649117876241),(620,1044962121438535813),(621,9335043388883439091857),(622,126457663250575),(623,109414158901383),(624,8560329699925943435414),(629,1639371844329504812),(630,2150158270771006118239079124811820),(635,9445872508950931685538),(636,633898146676441616215547707565),(640,9335119967121145446562),(641,1135039063399170220),(645,1153060609606779042),(646,1648379043718479918),(647,1648378493358686254),(650,8892375605650314879142),(653,9445872513899808006341),(657,1080995317645164718),(659,140754468323480),(670,9445818464106941522125),(674,13577312605488242360361),(682,1909593318791725106),(698,981897982156111924),(700,1072087508048020365558646218760),(701,990909028627644563),(713,12654934865555545899046),(716,378315014492176388),(718,92368641335345),(720,29319919527919614859722784),(724,136903627808918),(734,11363464594523139973161),(739,14942159959821339664388),(740,116561924366471),(741,1769950938648330244),(742,1787965337157812228),(743,4612100396326377136148),(744,1751958533056086060),(745,1823994134176776196),(746,1842008532686258180),(747,7748447747163028619411),(748,15385147558008749203476),(749,127556503052325),(750,1661881595122647120),(751,8117414157133347430533),(752,3547445),(753,279249567726436374),(754,391858250913751047),(756,3350793),(759,3514641),(760,3547409),(761,7674566190327542120583),(762,3252501),(763,3318037),(764,3350805),(766,1441205211233591313),(767,3219739),(771,3252517),(773,3350821),(775,3252519),(777,3350823),(780,13023869716791220813832),(781,3481897),(783,3547433),(784,14352044320389790793794),(785,32040076422541273222185026),(786,1783483730447679532),(787,1819512527466643500),(788,1842030525603495980),(789,1540287703248683030),(790,120410953269398),(792,562984041838854176),(793,123314344747336099095494722),(796,51509735027119074365772026651791638532),(797,31435465893740974772355080),(801,3547447),(802,15090976935049859096580),(803,80273342496875),(809,3547457),(810,3252549),(812,563012082002665504),(816,16980517039),(817,1481734860644696132),(818,3514697),(820,14942340130748496445506),(821,756685010740740136),(822,14610298737421724516418),(823,16980492513),(824,1878068121400131634),(825,1896082519909613618),(826,1945622115810689074),(828,8302025743848468701344),(829,114860497536637747409420373),(831,12550668438),(833,170434436153382),(836,3468379744108309430294),(838,954843394345042004),(839,12101532540045590077457),(840,170426852622355),(842,1134987379439861884),(843,12101573072442370629649),(848,1441184868859117585),(849,1080944183911415920),(851,963850593599782998),(852,1035908187637710950),(853,83572682702980),(854,139105000104124),(856,3481959),(860,33853944816841031409844268),(862,170430141284371),(864,1008926177124515936),(870,3481969),(871,1153045214363582624),(874,1860053722890649650),(875,508966136084504593),(876,940899719710343969995888762940),(877,51177427936563469212387987540404125700),(878,51177427936563469212387987541813526534),(879,136354073264332),(880,1035926876180766772),(881,119998505593084561080893444),(882,2213848007116409045024),(883,12101573076292473487368),(885,2535563671855448907461402672087084),(886,123314603042287727034376258),(891,500954135271504611083693451522241779335200),(893,15053939341061220057141),(896,8486475169637500305542),(897,120411020517574),(904,170430141087763),(908,120411020517526),(909,1441214007192395808),(915,1396163716596441095),(919,15385147574503101579341),(921,1648378493358686247),(923,8560307171481238175876),(925,131956831232041),(926,1130524467044843668),(927,72241878051680067519840390),(928,1747425245675167748),(930,131951059804241),(932,10920940892388331929607),(935,14429888659),(936,16779108527),(938,34155954870293305429254226),(940,3210030734989714432004),(944,1531277205727518788),(954,42041906434598488161255642210511487008),(963,8560239617486827618436),(964,855771900198133895),(966,13208337187768711561257),(968,1139529467276443829),(969,1153045214430232657),(970,1139548160517742780),(971,16980517084),(972,95119098388615),(973,378322711073669126),(975,131406002446487),(977,136349240836228),(979,12987016787981905797152),(984,981901280825409620),(991,981902380337037398),(997,12581147889260707692582),(1012,1540287703718486098),(1013,12618036870511105556559),(1014,1139548160517644476),(1015,1139548160517644349),(1016,1441220604396478496),(1017,1540282755446382614),(1018,779213455983067284),(1019,114860497212369227316109380),(1020,3383639),(1021,2287666510258040602644),(1022,3383607),(1023,3416445),(1024,4612194978516762591264),(1025,37783433377471237355864141),(1026,131401304367238),(1027,17181819091),(1028,32039855016569794759639046),(1029,3449161),(1030,1130524467246309524),(1031,77380587570808037050065044),(1032,139104932954332),(1033,1531274456680013844),(1034,118761685926041),(1035,16712081624),(1036,1126024166355148978),(1037,3121521),(1038,1062970470419103796),(1039,8302025742199402438809),(1040,3800443658184345960468),(1041,1153054010859167904),(1042,272378244514514778272773226518),(1043,4169401048307872350215),(1044,279256165601640470),(1045,10268082216),(1046,8302007694811517321352),(1047,138003206561927),(1048,139104932921560),(1049,102767882208768699033886802),(1050,1616848896913981462),(1051,3416405),(1052,29319919527918515347783700),(1053,117661570228358),(1054,3514721),(1055,1445708812874547232),(1056,9150274191577006022788),(1057,2629941),(1058,3449173),(1059,72241878051680067519840389),(1060,2629943),(1061,7010550962617083674769),(1062,84672664223886),(1063,4169428084750989729800),(1064,3023207),(1065,139104932995279),(1066,262470492037476332793191841836),(1067,837764099563708551),(1068,175934678630432),(1069,972861642219094152),(1070,84122639433780),(1071,1085467027878199441),(1072,8117414164280978440340),(1073,3416373),(1074,76473118397796776538341508),(1075,25692699239112873404039188),(1076,70126220951326327857029282),(1078,29319845709414273399390228),(1079,13208337187768711700518),(1080,3514709),(1081,1391659019605147668),(1082,1134990675491397717),(1083,3383655),(1084,1153045214162190489),(1085,15237479035876493942822),(1086,1153060609606820021),(1087,31435871731111196553953302),(1088,84122774044758),(1089,93700311349839734296166422),(1090,127558516318245),(1091,37783433282875301464260644),(1092,1445688469291941908),(1093,972894631594459269),(1094,3121463),(1095,136354877808745),(1096,127558517137613),(1097,8855482114753982767310),(1098,136903425425460),(1099,1139534965237235890),(1100,32039855025580842439712786),(1101,31433842409103159684497416),(1102,8523368657781697724548),(1103,2793801),(1104,208915598762076),(1105,1153054009650938018),(1106,31435650392705809076453384),(1107,31435650401713008331194376),(1108,17181941998),(1109,83572547723273),(1110,127558515990565),(1111,1949883),(1112,9298240004618700030148),(1113,3449129),(1114,1139547611097530584),(1115,1878069772278267964),(1116,1589839396126556220),(1117,37783433305410893599178784),(1118,76171182117836391251017861),(1119,169328817643556),(1120,74961518311344329976971412),(1121,131956831748201),(1122,16980336855),(1123,139100905914530),(1124,136905372655829),(1125,1139538264241840292),(1126,170428463489062),(1127,95668787273862),(1128,109413085282471),(1129,1071983720074371111),(1130,37782916796576829731733536),(1131,810742502202318983),(1132,3579091739246321958944),(1133,1540282755446382662),(1134,2287666510258040504352),(1135,2287666510258040471572),(1136,15089819494550180372486),(1137,37782510954696409440813088),(1138,14564368470),(1139,138000387637410),(1140,4612235516959716245536),(1141,1040455769877504071),(1142,1711436586065731629),(1143,139103321735318),(1144,31435023104310517017395208),(1145,4169401048307872350216),(1146,136903760986196),(1147,277331515939624790701357154348),(1148,1531305793096949828),(1149,7969961801733610045575),(1150,12101573072442370629640),(1151,1711436584052031547),(1152,12101573076292473503812),(1153,103915996954786),(1154,15385147558010427047996),(1155,279807698175895011507852148768),(1156,279807093712985204193264795680),(1157,141303955292272),(1158,72240364846641241030828073),(1159,14765744338),(1160,1044959372122628260),(1161,13209409045030117236743),(1162,3481929),(1163,8707709976289488437393),(1164,309519165997544756919495245870),(1165,8892168410377017901201),(1166,1531332180906229780),(1167,12544222866021097775172),(1168,14906410425567597264928),(1169,1121528263174127700),(1170,76472675441738631538278548),(1171,1531332181376016466),(1172,140754468847806),(1173,124257968619629),(1174,170427859386390),(1175,7674638263316085088398),(1176,1044959372659425413),(1177,120960776315013),(1179,1153060609606951100),(1180,534850247008244319655849689222),(1181,1035945576267300947),(1182,936832844864536709),(1183,87970997756046),(1184,1080981565830127687),(1185,29319919527919614859411478),(1187,16980582638),(1188,990912327162527892),(1189,140752589652184),(1190,309521886228293921513503588400),(1191,16980516957),(1192,140753462124734),(1193,140754267127919),(1194,131951059410985),(1195,1080961229026295973),(1196,6494006103054195196039),(1197,130857454854342),(1198,140753663000738),(1199,136349710721158),(1200,170441483182102),(1201,1153054011261550754),(1202,140749166706850),(1203,16980517102),(1205,208915598639163),(1207,170437120507942),(1208,9445818460808339390640),(1209,990910129817288852),(1210,10920940888539839766533),(1211,9298285049411402465470),(1212,990910129817288885),(1213,8892262985418631422092),(1214,1531276106215891012),(1216,9335115471767049961634),(1217,1085481319381696648),(1218,89464680079540369936924708),(1219,136905372786785),(1220,1153052362061701318),(1221,2941239),(1222,1153054008443052194),(1223,1535794549719973938),(1224,1121517267924459668),(1225,139104932954300),(1226,137452846637246),(1227,1080987069898653895),(1228,12987070831177568526368),(1229,1153057860022083756),(1230,16778911919),(1231,1153058959668330702),(1232,1153060608935772366),(1233,1153058409375604949),(1234,136905372795096),(1235,8117490733720645304465),(1236,140754267521199),(1237,140754267545775),(1238,6493974569610130817159),(1239,8707908162161353261224),(1240,65287897906426778783719557),(1241,170431214927919),(1242,1612350795918622799),(1243,1711436586065690677),(1244,131407076188294),(1245,1585329197751713884),(1246,756688860172288040),(1251,118761685434515),(1252,6198795142532256833576),(1253,6247145584145743035067464222392326),(1254,7674638263316085088392),(1255,13614192579538177277990),(1256,1085495068713197741),(1259,136905037242564),(1260,136905171460193),(1261,57128128270896396512624776),(1262,137454457340082),(1263,169328817643540),(1264,16980582575),(1265,136904298954968),(1266,1153045214162165920),(1267,1153045214430691481),(1268,136904700715105),(1270,17181843631),(1271,140749233717398),(1272,932349588215693462),(1273,140754267545831),(1274,14430150809),(1275,972895730904801415),(1276,1878068121400131637),(1277,990910679572709523),(1278,77379554463060768196919446),(1279,15385147560759206117436),(1280,7969714099905612546069),(1281,140753663287486),(1282,32038674249289998237212676),(1284,1139548159443837116),(1285,1153058409979633880),(1286,13577312605488242499632),(1287,119860593524888),(1288,139103053660312),(1291,1819512527802212393),(1292,972861642084778119),(1293,16980582590),(1294,7231938909799955103877),(1295,136904701649112),(1296,279256165601509398),(1297,4611965270744698716182),(1298,1130540411641463015),(1299,1017926228882333860),(1300,569517707998561919059522429076),(1301,136904768757976),(1302,140754200355032),(1303,118761685926023),(1304,120960977617050),(1305,140751515803838),(1306,118761685901447),(1308,136903627808903),(1309,1121528813937500375),(1310,14906410421716219404320),(1312,1153058409711075525),(1313,15385147558008279416877),(1314,1657386792662138897),(1315,140752589619408),(1316,131957436235919),(1319,120411020517511),(1320,1139538264241643693),(1321,1067474069577007252),(1322,136904701649111),(1323,17181425775),(1324,17180778559),(1325,1540282755446358095),(1326,127558852313197),(1327,4605248180502201430216288426346504338872090628),(1328,1071974922103275670),(1329,138003206561942),(1330,12544348973408069525524),(1331,193520556802065),(1332,131406002446470),(1336,234199826416320516),(1337,119687567288493311217205314),(1338,1067476821242126496),(1340,8707881132868618190980),(1341,117661570228361),(1342,16175128742),(1343,32040297801484556246286402),(1345,1396172513494868009),(1346,8707908154466382413956),(1349,12101532543345400348740),(1351,2150190453584401461496005454520324),(1352,1319612968828518444),(1354,118761685827737),(1359,972894631594852505),(1360,170436315299878),(1361,175934544527408),(1362,129757540286501),(1363,1531292598890307652),(1364,1441256892508053536),(1365,2150098843603384418182525842767876),(1366,1441214007326769193),(1367,1711436585126060123),(1368,1711436585125765173),(1370,1441220607819104301),(1371,12986944723789992796192),(1372,33551602631941034418470978),(1373,1477237858758156356),(1374,8117540287059636330629),(1375,972861642084851847),(1377,13208422760010325221414),(1378,15237479035876493942825),(1379,262470492037476332793527386156),(1380,14647106643978392584196),(1381,1783483730783223852),(1382,119989023840511190087385094),(1383,8301958174457740820620),(1384,111230030337156604477898832),(1385,10920981455571303841800),(1386,1010196854899861889354893475906),(1387,13577312604388730732561),(1389,208915598762037),(1391,1819512526996881452),(1393,10920940892388331790341),(1394,227056332455986),(1395,1387137825308483604),(1396,7305658333200229924999),(1397,16175128774),(1398,119688268305299409180672066),(1399,1711436585126035507),(1401,1126013719048093846),(1402,1540278906820018195),(1404,13208364209916567142441),(1407,132506990731460),(1409,13577312604388730732585),(1411,1135026966690889852),(1412,1035947774888738918),(1414,136904231428192),(1416,981897982156013608),(1417,1153058959734964386),(1421,7231862348606625349765),(1422,1711436585126035509),(1423,114859316620739711664037924),(1424,53175366976981385380365088319374245894),(1425,1819512527668027438),(1427,111225344855152482161516577),(1428,188022327492615),(1434,1153016073479782550),(1436,6494042131851214160008),(1439,95669055668379),(1441,1747420847360221188),(1442,140754267267271),(1443,9150670551779823460556),(1444,77380587633858429484122274),(1448,13504412838869617721397),(1452,9445818456959310487712),(1454,623994323909180582197724250245),(1455,8855513642148115513498),(1456,6936754982421592703109),(1457,1139538264241578153),(1458,136349710737540),(1459,136354543149262),(1461,1117025213840294048),(1462,1117016417277452433),(1464,1121523315976298665),(1465,104464343261326),(1466,1135039063399112876),(1467,9298240004618699767972),(1468,2150175607069896720337864199553028),(1469,202864056467488),(1470,1044962122310926447),(1471,123709890871443),(1472,810727104273874977),(1474,76171182117836391183908996),(1476,16712081639),(1477,9335065932723052249140),(1480,9224453027221933916310),(1481,136349844816004),(1483,8782446785206923015799314571214854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596370,get4 s2596370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b423efc0ef1591 0xbfa435c4d309aa 0x24d619d8333004e 0x251649a865514e5) (w 0x179c2e583bf15e9 0xf9c441496980da 0x9c4b448838616 0xc4448983330676)) (q (w 0x2c8c4904913800a 0xf0c48749698cd2 0xc8c141849e921f 0x97c0e9428390ee) (w 0x97e3ef86e283a7 0x114a4b6c30107c1 0xd7c237841f883e 0x25fe05d8137025e))) (q (q (w 0x21ae3ed839910d5 0x22d24dfc3ff1455 0x144c4ad48b58992 0x256e0ca8aaa8a27) (w 0x190c2f0816904e5 0x12e450649c184ba 0x13ae1ad84ea9387 0x9ca4e2c15308d5)) (q (w 0x12a24e9c1bf151e 0x219a468c4ab11a2 0x26824eac17d05fa 0x10e44a549a18b6a) (w 0x1ddc01f877893d7 0x4cc01a8090940f 0x15742574035826a 0x15741f8413387e2)))) (q (q (q (w 0xdf400c83249427 0x243e21e890e942b 0x12a251bc4b31515 0x20a251fc51d0636) (w 0x15dc2cd482985de 0x2bac02f8a7c9497 0xaf615e85bc80bf 0xfc22dec4290685)) (q (w 0x22fa526c2f305ea 0x26dc15c84e3154a 0xe741204a6b8ade 0x29b625f848e8483) (w 0x270a537c2b905bd 0x1cda4e7c4b5139e 0x12fc5bb47378992 0x5dc0b881dd0b06))) (q (q (w 0x2a0625f883094ef 0x251c250c4a107ed 0x5c201883101f6 0x156425085a6950f) (w 0xf942b38881102a 0x128600b80110806 0x123c24689a516e9 0x5c40ee8a870942)) (q (w 0x1cc20eec40302ee 0x10244d244a18526 0x12341b380110612 0x5dc0b884c9091e) (w 0x251c3ad41778eae 0xc4424f850514de 0x18fc3fe86b10c92 0x7c0ee87431506))))) (q (q (q (q (w 0x12d40cd87570522 0x5c008801b047e 0x21fa543c1770ea6 0xaf40be86250fbe) (w 0x1ce430a862f037e 0xb4c0cd825d0e9a 0x127a544c31105a2 0x2a2e188887714ae)) (q (w 0x246452f84311299 0x1fa4479845500d2 0x15242a787470732 0x127c24e85b90a0e) (w 0x1fe443b8a8b0e22 0x1d6c1888a890ffa 0xb3c16982d11436 0x66c25a823f150e))) (q (q (w 0x5dc3a9874d0e72 0xa4400f81dd0e86 0x4400d87130eae 0x1d5c38984a1002e) (w 0x1a342048a80893b 0x1d2c53b875b007e 0x7743a18177093a 0x4400d87130eae)) (q (w 0x15dc3564017802e 0x7762288a0882ef 0x97406680cf0015 0xe141c38a608017) (w 0x334566449d829a 0x68418a849e8943 0x1ab620187a2893f 0x2832389c37d0649)))) (q (q (q (w 0x13943fb473996f6 0x11141f1474785f6 0x1d361af84788e97 0x2a523a9c3ff07e1) (w 0x1ab41fa475b8802 0x220400b82f505e6 0xd1c1a5834f141e 0x1632356c3e5002e)) (q (w 0x974511494d8856 0x1d1e21987469413 0x1242511c3fb07bd 0x10bc2334a5f8a06) (w 0x29de043812e94c3 0xd2c1a38291141d 0xe52540c017069e 0x3c407788090cc6))) (q (q (w 0x223431c4395876e 0xae42e7858d019e 0x15c42dc8b3503ca 0x57c12e82e70c8e) (w 0x1a54540801f0336 0xd3c35687bf007e 0x198e00b83470696 0x17843ff8a6b133d)) (q (w 0x1ad4357888d8b72 0xbdc292850715f2 0x12cc188849505e2 0xfc34a8a81003e) (w 0xd2c1a786ad0f7e 0xe5235ac017068e 0x3b417386470cc6 0x283c35a80f10622)))))) (q (q (q (q (q (w 0xd2c1a386ad0f7e 0x188a331c017069e 0x1ad433184330856 0xfc34a82e70c8e) (w 0xd1c35687bf0d82 0x198e00b834f0696 0xfa4345888d0d09 0xbc417b85250cc6)) (q (w 0x1a54540801f076e 0x1b041888495007e 0xd1c1a586ad0f7e 0x19aa331c017069e) (w 0xd2c50786630526 0x198e00b834f068e 0x218235ac19114bd 0x1b06529849103f6))) (q (q (w 0x22c426683950cd5 0xb9c32382f70a4a 0x115422b831105e2 0xfc34a842f0eaa) (w 0xd2c35687bf076e 0x198c00b834f068e 0x1aa425f88b08cc7 0xbc417b85250cc6)) (q (w 0xd2c35687bf007e 0x198e00b834f068e 0x65e1eb819704e9 0x10940bc892b1639) (w 0x32c06786c113a6 0x8fc1728151032e 0x20dc3ff86b10572 0x1a1c329861f0bc2)))) (q (q (q (w 0x18ac0f2868b0d0a 0x1aa433586b50622 0x22c425884bf099a 0xb9c32382f70a4a) (w 0x2a0400f83b705e2 0x1ab43df803f0d2a 0x5c1a783470696 0x102454f41978cc6)) (q (w 0x1a3417a82f10d56 0x1d2a0cbc017032e 0x65c3d142e7880e 0x15fc05784a8832f) (w 0x144426285570afa 0x2062057c5bb13e6 0x12e43f143478afa 0xf4444f8a368697))) (q (q (w 0xbbc171434f876e 0x1bc3534235846a 0x54c350464780ea 0x218c3ff8b1e8cc7) (w 0x1a862a4858c8d1b 0x1a9e1f18a41101d 0x1aa61c9843108d9 0x24b2289c31b0a25)) (q (w 0xe0405846b58336 0x13c424546c18176 0x5e445f474b8992 0x206611f8984901f) (w 0x198a430c2b911b9 0x21fa331c39b107e 0x29ba41fc19b0622 0x8e4177488d847e))))) (q (q (q (q (w 0x227e1e08a228473 0x88a46ec38307ed 0xc6c1f8405b80b6 0x24b61bc850c9257) (w 0x4da06ac15701a9 0x462151c1310546 0x1a0e03181b90d06 0xf724c2c48314d9)) (q (w 0xc1c58d49d3887a 0xb9e07082e69447 0x642520c4830205 0x16ec4b847f58fea) (w 0x16fc221847892e3 0x602221c15f0812 0x7b44d982b31522 0x6fc5778591004a))) (q (q (w 0x190c30f87ff0386 0x8fc58186d30d92 0x26ca0f6c4b50336 0x18142e8849b0aa2) (w 0x70c0df80250302 0x1b1c321861f10ee 0x12d40cd823f0da6 0xea41d18574804b)) (q (w 0x254025828a8937 0x17bc05680a905b6 0x6fc30a861d0ffa 0x3ca025c18100fe) (w 0xa14145855110de 0xb6c10a407f8336 0x1ff443b85ef00fe 0xc00086150c3a)))) (q (q (q (w 0x1bfc035804b0386 0x17ec2f586050936 0x104c0ec85d10bda 0x151424b85070a12) (w 0x1dfc3b982b3004a 0xe2c25a819b047e 0xb7c52c85448007 0x186c30f864f0da6)) (q (w 0x9611f806b0386 0x9437f86cf0935 0x7b427284e70006 0x12d40cd877f0716) (w 0x102c16c8a2d0efa 0x57c23c842502ca 0x1e04149875d0816 0x110c50340038992))) (q (q (w 0x2072012c0030f0a 0x1e145c5857509f6 0x102c46e866e8097 0x944f5804b01f6) (w 0xe20580030f0a 0x16e4001840b1455 0x76430081548007 0x12e5518136804b)) (q (w 0x7a03fc0dd0231 0x16a00fc0fd01ee 0x276425f84830f3e 0xa4c001877b003e) (w 0x256204888b003f 0xf0402d8a69005d 0xc3bd80950aba 0x12fc00f800d0526))))))) (q (q (q (q (q (q (w 0x15d42908946803f 0x264c0b588c7087e 0x16c42bb8735103a 0x89c4b2405b8f0a) (w 0x1cd427e8a1b128e 0x16e02d87850b62 0x227408080ff1499 0x2a61ff8a2c812b)) (q (w 0x1e4a056c4c91455 0xe1426e416b884a 0x7b63ef8a728303 0xba10ac8b908cd) (w 0x98c4ad402f92a2 0x110e40b878084c7 0x8de25c82370a6d 0x32224dc11f025d))) (q (q (w 0x293c192426b84d6 0x17c41d44dd8e06 0x3ec38c457595d6 0x17b65af85ae8bd7) (w 0xdfc1be880707e1 0x15b4264899e8c3b 0x100c2f546cf945a 0xfec1e083f08bd7)) (q (w 0x146e1b3851a8e07 0x259a046c08d06e1 0xbec48f47938a2e 0x144e25e85128f3f) (w 0xf4240ec06f0be5 0xc7c1fa486f9012 0x222e0718abc87eb 0x22e607d85a90f05)))) (q (q (q (w 0xbca48fc0e11059 0x1c0c51c85a90186 0x7be21e81ee8187 0x267a05bc097016d) (w 0xc1c4b942f38afa 0x142e2bb850a8e07 0xfec1ed80c31321 0x10943c183db8782)) (q (w 0x40415549738e6a 0xd8c1b684768557 0xa9e153821a86db 0x281e24184c116c5) (w 0x293601c83690611 0x86a527c20b0ee1 0x2df210dc2a103ea 0x297e0e1852f0326))) (q (q (w 0xdc24cac9951075 0x1a8a042c303010a 0xf1c44b46a3832e 0x63c1828490912f) (w 0x1d9456987c094d3 0x289e0c58a2694d7 0x1c54394823f0a5d 0x14741a380188a5f)) (q (w 0x35c07386a2868f 0x1c7401f871e94db 0x1d8c01f87649503 0x2a261a8848a950f) (w 0x1f0a1a5c34b0edd 0x275a545c7b5007e 0x10621b7c36f06d2 0x21a220cc3b90856))))) (q (q (q (q (w 0x2902546c5570afe 0x154c5944a41897e 0x2a4608f814a951f 0x282a26cc4c109b1) (w 0x58c2ef4a0b8b6e 0x2a4e0b083d28bbf 0x95248fc407123d 0x3a4511425588a2)) (q (w 0x2a5e00b8b349447 0x1b8a0eec57703b9 0x12dc41f42eb85d6 0x20fe06789d48dc7) (w 0x2a331c1530cc5 0x6d4120400b800a 0x2c742ed868c8483 0xae43ff82f9079e))) (q (q (w 0xa8c0fd81368bb7 0x294c1514037806e 0x86446849d58902 0x27ca54cc5410956) (w 0x12aa54dc5bb0afa 0x239e2ab88e70432 0x47454ec0130d45 0x29fc3384a9f8242)) (q (w 0x10542c6467195ca 0xe4c55b44158ae2 0x290c17788d894ff 0x1d642e982b904ba) (w 0x3bc41b83d10056 0x20e44a1869b01e2 0x236621783b71332 0xa8c09b81fb0081)))) (q (q (q (w 0x278a4a1c35f06ba 0x279a551c445080a 0x3644fd49e78876 0x61c0238a9881b3) (w 0x2bfc0f08483031e 0x132451d4047897a 0x20bc192875283c3 0xd1441787008ea7)) (q (w 0x231c3f647018ab2 0x28ee07686b493f7 0x2c1a54cc1570581 0x16ac23c857d06be) (w 0x102c16789fd10f2 0x12bc3ec4aa582be 0x293c1bf837d1506 0x2aae2ab857d160e))) (q (q (w 0x2aac2d3837f0d9d 0x102c43c847906be 0x2a94466819302be 0x2aae148805a954b) (w 0x1d4a559c61d08f9 0xffc51686cf0ab2 0x4e451846cf8b72 0x18745838719078e)) (q (w 0x4e62dc83ff08ea 0x291a367c3450d9d 0x10ec58387538c3a 0x11e2518c5b907fe) (w 0x16e41ff8a310272 0x164c3f441398d9e 0xedc0cd84b70622 0x28c61b589d68d9f)))))) (q (q (q (q (q (w 0x2aac5278a3b1549 0x28041ea4a3b8b72 0x11e40e1842500c6 0x18fc0af88370c36) (w 0x28ec076823f0c7a 0x13240cd86e30fca 0x28ac12e87d90962 0x1cb42058aab145a)) (q (w 0x1edc2dc8a4f076e 0x4e609c87c51546 0x1f9a23cc55b0b4d 0x12e43f24a018272) (w 0x28043e889d90a22 0x1f6251dc7e70ee2 0x28ee3b88a3b096e 0x2e12523c2910e59))) (q (q (w 0x17241114aa5801a 0x12fc1e688db0616 0x14b2555c4830fce 0x1b341eb88e10dda) (w 0x2aac3428687106e 0x138c1b38b070826 0x2614246850505f2 0x95c25f89d90906)) (q (w 0x1f9c3d287e102f2 0x9741db81991476 0x1bb650087d10ee2 0x256c1cc81f10a61) (w 0x141414e8231037e 0x1f8426189d913f2 0x3342e687d90f4a 0x9cc13b88e1019e)))) (q (q (q (w 0x1a1c30f85e10d9a 0x1f9c3d2868b0d0a 0x9741db81991476 0x1bb450087d10ee2) (w 0x17742a241f18fb2 0xe6418686450c66 0x1fcc4ec8505107e 0x1e943f081f111b6)) (q (w 0x1dc450087d1076e 0x1f9c3ec825d1476 0x484526812e83e3 0xd4c0ab8b071162) (w 0xabc06588e10686 0x1e943f0827304ee 0x7b41f64231879a 0x1fe443888830f3e))) (q (q (w 0xedc31786370ffa 0x14c641d8222853b 0x12341b38309001a 0xa741188179130a) (w 0x120c2f2883f0e5a 0x1e943f08257097e 0x1dc41db83cd07ca 0x115422b87e704ba)) (q (w 0x1f640f88a010fa2 0x29ca0f8c5250f0a 0x20dc43d82318f3e 0xa761db86170c2a) (w 0x173414e823f037d 0x1f84371883f01de 0x1dc40cd8a3b0f4a 0x1e1412e81f103a2))))) (q (q (q (q (w 0xa761db8a010fa2 0xbbc3e582310d9d 0xc4407787df0ba6 0x28ec3d287e10dc6) (w 0x9740e887710336 0x5ec1db8a010fa2 0xa74118c77102fa 0x1e120f8c78503e2)) (q (w 0x174c18c42318462 0x9cc13b81bf019e 0x18f431f88630c36 0x66c51d87a50fc2) (w 0x1e1412e81d10ee2 0xbba14ec231076e 0x6fa18cc7e1056e 0x22fc31a861b142e))) (q (q (w 0x1f8406785d30632 0x2de443d43198f4a 0x9dc31782fd05f6 0xa74541831910ce) (w 0x66c51d87a50fc2 0x1e1412e81d10ee2 0x8c41db8a010fa2 0x8c407786e28463)) (q (w 0x8c63c2825d0ee2 0x1f9c50089870fa1 0x7c43f282310fb2 0x15f409085ec83e3) (w 0x1f9c52381f08463 0x9de1b289d683e3 0xa762db8511005d 0x1f9a18cc57d0b55)))) (q (q (q (w 0xa8a0f8c1f10416 0x275c2468a4d030a 0x1a52105c48313aa 0x207a2eec07500de) (w 0x1f9a21bc3c3086e 0xeec40445ed8522 0x18ce1ec83d50772 0x1004322c0f7138d)) (q (w 0x1e1622789788ddb 0x12620f9c1f30a7d 0x25cc3bb4499892e 0xc0c1f14867885e) (w 0xe001871690f7 0x16a441c2511235 0x219e001877b10ce 0x229248dc2930e2d))) (q (q (w 0xbd418580751702 0x1cd41f983f7138e 0x18c001877b10ce 0xe6438b80fb00a2) (w 0x201a4b9c0030ef6 0x219c48385050ace 0x12c4001877b0732 0x1e0411f80fb07e6)) (q (w 0x267a403c91b0eba 0x1bfc2b38939063a 0xfdc2ac880702a6 0x1dec39a80fb07e6) (w 0x1e0425f89730006 0x201e26487170962 0x643c383690165 0x58c006831d00b2)))))))) (q (q (q (q (q (q (q (w 0x18c1c586ff1272 0x1cd419c83330d1e 0x1e0202cc30b0eba 0x12dc25c877d130e) (w 0xf4433e891500b2 0x1dec48d875d10ce 0xfdc40387190006 0x22e43bb83f3076a)) (q (w 0xc401d885a80b3 0x16417c848f0f0e 0x201c48d83f30aba 0xdac22940598e2e) (w 0xf1c247848b006e 0xd3422940378aba 0x3ec02c4369868a 0x99437140598e2e))) (q (q (w 0x115c22a8809072a 0x1df43708755069e 0x16c21787730efe 0xc3bd8399076e) (w 0xcb453883ec86d7 0x20dc3fc83d11026 0x14144e186c90d8e 0x19c11f836b13b2)) (q (w 0x1de421783b700d2 0x16c001877b00b2 0xcb622187171056 0xe5638b82930eb9) (w 0x15442a988350f19 0x1df4370875d8dc6 0x58c08c80ed003e 0x1ac25c86ff10ba)))) (q (q (q (w 0x1ddc40b8781072a 0x1643bc8063065a 0x1b84427401f8e2e 0x1de4001877b0efa) (w 0x1c5c415801f00b2 0x29ec029822280b3 0x71445686e680a7 0x1b4c365861f1016)) (q (w 0x120c4ec85051386 0x1dec25c8059097e 0x20ac11f801f0006 0xedc1e8401f8e2e) (w 0x13cc29f4059885e 0x7e00f8442865b 0xe5634d854b116d 0x1b841b5819b104d))) (q (q (w 0x15ac00f436b8efa 0xc1b5877a8887 0x10243bb84030ef2 0x2584338436b803e) (w 0x1d6422b845504ca 0x2ca4233802b01a2 0x20f43cf881307a2 0x1b4432188370ff2)) (q (w 0x270c36986c90d8e 0xdac24a89d90a0a 0x10bc3b98399047e 0xedc001877b00b6) (w 0x100c3bc84090eee 0x95c2ba436b803e 0x13cc2ab81f28ce3 0x7ce4f789650b4e))))) (q (q (q (q (w 0x1b3c19882db0b41 0xb6e0cd83b7085e 0x3c4077883710dd 0x141457c88250d5e) (w 0xb6c22b845503e6 0x1df437084b70336 0x4341b587810ce2 0x6d43bf8735022a)) (q (w 0x10243bb842f076e 0x1dec00f84030ef2 0x15a4221805b0006 0x29fa001c82b003e) (w 0x229a00fc72f0d36 0x1c5a02dc38d061a 0x15dc2e240038006 0xb6e28289c283e7))) (q (q (w 0x2512198c0dd1361 0x624268436b88be 0x1742221c48b0922 0x139c11b445f85a6) (w 0x1b3e1698918846f 0x1b86058808705a9 0x25414b807900fd 0xd34179407f81f6)) (q (w 0x1bfe07d811885e7 0x2742001c0030f05 0x1c9a38bc483097a 0x1ec14b472f951e) (w 0xb4c56547358232 0x181c2fb80d30d7a 0x17de014817f0c12 0x23da303c43d1291)))) (q (q (q (w 0x14d2304c8550466 0x21ea3acc33311d6 0x99413144418882 0x1f140f887b684c7) (w 0x1dde21783d48ee7 0x140a3bcc5ed0e59 0x120c4c2848d0602 0x26ba3bdc191097e)) (q (w 0x140c184848d031e 0x6ac41d83451162 0x234425584a903b6 0x1740a641ab8906) (w 0x22f41838a3080bb 0x88625f84830442 0x4a254c5db1209 0x4e43e84305860a))) (q (q (w 0x1df60098b848957 0x27723bfc15b0545 0x199a2c0c5810836 0x1ac0a9868f0af2) (w 0xfd608083f48d1f 0x26423c0c2bb0c51 0xc6c1fc4783889e 0x201e27189928f0f)) (q (w 0x204e224843b0025 0x20960b7851112a1 0x1ec621f84510f61 0x209e0bc82f91309) (w 0x9d211ac6690469 0x4ba41ac25d0572 0x1cdc5c2441f883e 0xa4400147378612)))))) (q (q (q (q (q (w 0x213e14780029077 0x36e13480db0501 0x464198806f05e9 0xa8c04e89da85eb) (w 0x219e1778a2090bb 0x21be28e8a250b5d 0x135a0e5c9870395 0x97c31244d78486)) (q (w 0xb4c168823b0052 0xb84172827504e6 0x1a6432985e10ff2 0x974002846b0d4a) (w 0x8ec2fb425f8732 0x7942fb487b8c86 0x29bc16785ab151a 0x178413a827310f6))) (q (q (w 0x6d400b86530c86 0xc15c825d0e4a 0x229e26381cb051e 0xc4e078831307dd) (w 0x275424182571511 0xfbe38e85250196 0x155c29984e31511 0x21bc01785ab0a0a)) (q (w 0xbe1cc8a6f059e 0x76408d8573053d 0x23340d1860d0bfe 0xbc11d82dd0466) (w 0x18bc43187fd0c96 0x10a418983ef04ea 0x1b4c1bd8467084a 0x243c453868b0d4a)))) (q (q (q (w 0x6d424a825f02a2 0xae412e87250b06 0x72c1cc828f0006 0x182208dc71d098e) (w 0x8ec2c8896b09ca 0x237c01487de8347 0x97400288611442 0x19a4177829f8572)) (q (w 0x68c218846114e6 0x115c15c80050476 0x1c06943ef88aa 0x14ca2b9c6130bf2) (w 0x1b141a18b5109ca 0x9d413980290ae6 0x192432587fd10c6 0x1424a890f005e))) (q (q (w 0xe6415c825d036a 0xfbc369845508ae 0xc38e811b0dea 0x72c39284c7051e) (w 0x1bec299402f914e 0x1bc443d85730d9a 0x190c21884e5163a 0x178413a82730052)) (q (w 0xd0a08dc2b904ba 0x115c22a811b0ae6 0x9cc0148643000a 0xae412e85e104ea) (w 0x10a42b882148237 0x97e392825e842b 0x1aac03b89430109 0xa8c0988799023a))))) (q (q (q (q (w 0x216226808913aa 0xb3c042886f141d 0x54443d890f14de 0x46c26b86f904be) (w 0x160c26381b5092a 0x9cc38e87250a4a 0x32c13781cb0ca6 0xae412e85e104ea)) (q (w 0x108a042c1cb0732 0xf0c4ee80c7087a 0x1234544859f030e 0x138c2418a4104ae) (w 0xbe017871d098e 0x8cc1f78a5b10a9 0x14cc214854b0476 0xbc2c88ab1136e))) (q (q (w 0xe6400280850da6 0x164421889e90572 0x21434586f5005e 0xbe42787250572) (w 0x65a042c5250395 0xfd43c1821101d2 0x5cc47a871f0782 0x136404a40c78e3a)) (q (w 0x1c7400b871f11ea 0x31c527802f0526 0xa3c0da80850e52 0x16e44d1402f8526) (w 0xa4c38e802f0e42 0xa42e9402f898e 0xa4c0578728810b 0xa3400140af802e)))) (q (q (q (w 0x2be0578b0c818f 0xf208dc15b0415 0x56c1058965030a 0x5c1e685cf084a) (w 0xc15c802f0b06 0x16e42418b71098e 0x10ec224877c82e7 0x95c0b980cb0236)) (q (w 0xbc1e684c70906 0x2bc58685250b06 0xa4c54040af851e 0xbc1e680af0956) (w 0xae425485ce815f 0x115c48c411b885e 0x1a6c537846705a6 0x14ac294811b0c96))) (q (q (w 0x25ac2c8819f0ae2 0x10bc00288a10b1a 0x128453941738572 0x9cc41383d0832f) (w 0x1bd437785e1108a 0x97415c81cb02e6 0xbc1db842f098e 0x2e026800a82e7)) (q (w 0x1c7c14781730005 0xf341498a810e5a 0x142a057c0af005e 0x7f439641738b62) (w 0x109400b802f085e 0x72e1ff89e2833f 0x1094057819f0e42 0x7f652a80ae833f))))))) (q (q (q (q (q (q (w 0x974143800b0509 0x1bd4105c6430017 0xc0cf82b90b9e 0xbc05783e5051e) (w 0x82c34088328423 0x2c742c684e30a96 0x67c15c85cf0422 0x2bc1f2828f0006)) (q (w 0x152c4194211805e 0x1bd458e858d09c6 0x2812119c2b90d02 0x12341b3850303ca) (w 0x9cc0bc8483130a 0xb4414e82330bc2 0x1c8410882cf05a6 0xae42e780cf03fa))) (q (q (w 0x97426381b50b06 0x1c941478003005e 0xa9450d402f833e 0x9dc408419f912e) (w 0x21a40cf8a0f09f6 0x120c05784c704ae 0xbc3968017140e 0x3f4351402f8526)) (q (w 0x67e2028a1e815f 0x63c13f8acf1709 0x120c4eb848d149a 0x56c15684ff097e) (w 0x1cfc0068b8503fb 0xc52089bf0a3e 0x67c00b82af0572 0x149425f84830e42)))) (q (q (q (w 0x2972108c72d005e 0x22ac1c48a5f02f2 0x8fc29284bf0906 0x22cc01787150972) (w 0x8ce32786cd0c9a 0xd740e280630439 0x63c0c58a4d0612 0x138c52e89d702f2)) (q (w 0x12e411f8525097e 0x1934459802f0e2a 0x1414520421d8466 0x193c366821d0a5e) (w 0xbc38a84b90a4a 0x1df448181fc843b 0x95c2dc83190a3e 0x87416f82cf1482))) (q (q (w 0x1494241819f002e 0x56c0178715047e 0x8440178295097e 0x5bc39441fd8e42) (w 0xa2a0b7c48303fa 0x7f6002828704c6 0x67c54085bf0151 0xb62054c72102de)) (q (w 0x16b20b7c40b0e9a 0x102c50f419f8a3a 0x270406682748423 0x1c1c52286d30bc2) (w 0x1414449836f0be6 0x95c3be80530a62 0x55c24184bf0356 0x1f2412e883f0572))))) (q (q (q (q (w 0x1eac01f84ab076e 0x1d9c3e684b90f72 0x100c20488251076 0xb4c1678319145a) (w 0xbc054821105a2 0x137c02b84a48357 0x21bc241853100af 0x6ac16784030aca)) (q (w 0x52210ec02f0152 0x286407c80e1034a 0x2012029c0530a62 0x2540a6800d0662) (w 0x167c0ab805301f6 0x120c25f82571482 0x87441d805384de 0x5c01782cf0356))) (q (q (w 0x168c02941a58152 0xa440018a2d1482 0x14c41b38aa480a7 0x19c412b8985091a) (w 0x9cc0bc8483097e 0x9743d587b9007e 0x22345c487cc8357 0x1d9c0d588630c96)) (q (w 0x1eac3dc803f0956 0x161c36b41ab9076 0x6ac15c883a843b 0x1ee43d5803f0956) (w 0x5c02984030812 0x14e01781a50152 0x22720d2c25d036d 0x84402940af815e)))) (q (q (q (w 0x77c13640538152 0xa4427f88d68153 0x275c4c288b10a62 0x6ae24184bf04ae) (w 0x2be05780f71139 0x283a0dbc02f0289 0x123427f8309121e 0x147c156818b130a)) (q (w 0x5c39f800d0a3a 0x276425f8483005e 0x6de0db800300a6 0x2072108c3c313a5) (w 0x2a41a3423382ba 0x42429c877b0153 0x261424683090522 0x276425f8483005e))) (q (q (w 0x1cda084c01500a6 0x77c0c5826d068e 0x12fc2418583005e 0x8ee00a805313b2) (w 0x8ec12fc2910321 0x4262c1802f0212 0x15a11dc02f04bd 0x2a241e589dd0b4a)) (q (w 0x77c27f818b04da 0x276425f84830476 0xd241a2801500a6 0x15c0e3898480af) (w 0x6dc017873f0212 0x14c4ec84bf0906 0x120c25f89d9108e 0x40a02bc053005e)))))) (q (q (q (q (q (w 0x1c9c0fb41038e7e 0x9740028643034a 0x1234431880e8213 0x14cc17284e30c96) (w 0x2520dbc59d0732 0x15c20181c7802e 0xcc018898483bf 0x3ec0ef80dd0232)) (q (w 0xa540a880570806 0x19ec4c241f7805e 0x1ffc41b84bf14ba 0x276428289c30d92) (w 0x10bc0178715047e 0x138211dc0530e3a 0x1ab40c9831f0202 0x8ec0bc818f037e))) (q (q (w 0x1b4c30f84b9097e 0x8fc4ec85051386 0xbc38a805700a6 0x23941108094837f) (w 0xf942c18017037e 0x6fe02b874f00ae 0x7de0fb829103ee 0x100c07d83310129)) (q (w 0x54c0fb87290e16 0x15c00b805302a2 0x55c25f803683ef 0xc6c2e783050196) (w 0x2543d983f7085e 0xc15c89f5102a 0x14c2c1801708ba 0x15c07d85eb0806)))) (q (q (q (w 0x1b340db4037805e 0x9cc08c863502ba 0x26140bc803b0062 0x12fc4ec83050a0a) (w 0x20542ae83f70636 0x17ac2018053005e 0xae412e805701f6 0xa4401b81df0006)) (q (w 0x6fc394403183ee 0x1b3416d40378062 0xae438d864f13b2 0x1ca411f80370006) (w 0xbc0fb80310e2a 0x24e2018cb8900a6 0x1a5c031870f01f6 0x1b2c185880b11fa))) (q (q (w 0x8fc00685350446 0x242c05783990972 0x28b44188505149e 0x282c24184bf13b2) (w 0x5c029802f0806 0x5405440378062 0x6ac081877b0602 0xa4441887730442)) (q (w 0x12fc2418031005e 0x565c4805313b2 0xa44190851b10c9 0x1dcc00685770b62) (w 0x12fc00a84090206 0xdc018802f0906 0x99c2c08a0e802b 0xb1c5a481e30762))))) (q (q (q (q (w 0x16c428f829514a2 0x12fc4ec82570aee 0xbc00a872d0906 0x56018801700a6) (w 0xbe04d82d70295 0xbc156890314ed 0xab2018c0d7023a 0xde017812f010e)) (q (w 0x10ec029c0191539 0x14a02bc44916fe 0x2041d74053803a 0x2560068a9f0262) (w 0x2a62df87430a15 0x14a06bc8370c65 0x2182081c43f08a2 0x6ae15c88e9110a))) (q (q (w 0x3620dbcb45133d 0x3fc1f941bf888a 0x66c40c41df8792 0x886168845e83ef) (w 0x17440d080bd03a5 0x1ff44d988cd050e 0x18141108a6f0c92 0x9cc13a802902fe)) (q (w 0x29ba05ec25d0572 0x1b34325853514b2 0x14d20d0c63510c6 0x1414461858d02d6) (w 0x16e42d585ad0ade 0x68405e416b8a4a 0x1bf416a824303ca 0xe8c519876d1186)))) (q (q (q (w 0x5bc1c58b110742 0x1cc43b5875f10f2 0x59422e803f0956 0x102c00a876913ce) (w 0xbca05ec82b0b72 0xc1c0d6416f802a 0xe4422b84668343 0x2c402a8712835b)) (q (w 0x74e0c08087125e 0x88e1e2857b0cd5 0x1dba11dc41508b1 0xc1c3354257802a) (w 0x3ae075800284bf 0x28a2131c4030e29 0xae42e781570196 0x5407d83f71056))) (q (q (w 0x98c3b1842f068a 0x8a2131c7150ee2 0x8a61318345002a 0xf8a131c82b0e29) (w 0x384136c44d0602 0x176a13bc7150812 0x1a143b689ff0992 0x128453987e90eaa)) (q (w 0x1dac3af825d03a2 0xedc1a980150ed2 0x1d9421782b90b9e 0x9dc3b187710452) (w 0x74425042299056 0x23640e8819684ef 0xae42e783b704ba 0x543b4876b0ebe))))))))) (q (q (q (q (q (q (q (q (w 0x8a438a4197885e 0xa3606f80028453 0xc147c2b90b9d 0x32c3b8842f01be) (w 0x37c070876281bf 0x30e07480c281bf 0x49e0a781270299 0xfca06fc0df0e29)) (q (w 0x3ec20189c705ea 0x5440a986fd0e2a 0x5744d8414f8e62 0x534554882a8523) (w 0x299c352865302ae 0x60433582910dfa 0x2c444e38a9513ee 0x10bc00a85eb01f6))) (q (q (w 0x8a406f814f0ee2 0xa4638a87630806 0x137214ac5591339 0x3fc12f429d869a) (w 0xa4444f85a91472 0x9a4001425f81be 0xa4647185a084d3 0x1c5408e89bd0bad)) (q (w 0x9cc0f3817e854b 0x17e430580d304c2 0xa445f41e78686 0xae43b5875f03ce) (w 0x9e4276827483cf 0x79c17082e5041a 0x199c32985e105ca 0x10941f182f90666)))) (q (q (q (w 0x1da4188842f0ec6 0x10c43af8429002a 0x102438a41e78ed6 0x1db4461839903ce) (w 0x79e2178763002a 0x145c2d682cf053d 0xdcc33681e70b6e 0x1dac3af890f1622)) (q (w 0x10bc3b184310852 0x97c11482630eca 0x98a0f3c77101be 0x79e3b881e70572) (w 0x2172106c2cd0161 0x88c588888b0072 0x2afc1f182110cd6 0x1c54137840901aa))) (q (q (w 0x5440a982630dfa 0x1094217876303ce 0x79e3b880df0452 0x19ac44580390419) (w 0x3541f1822304de 0x102455f815104c6 0x37c0a986fd0e2a 0x21344e480b0841b)) (q (w 0x4b6043812d03ea 0x2c44c189571445 0x4bc08e866b00ea 0x2afc0ed8087025a) (w 0x37c204809d041a 0x54c37e81510e2a 0x1bbc4058a36825b 0xf7c2c6876d05f2))))) (q (q (q (q (w 0x15642b7824b0716 0x2674290822b127a 0x2a441e981e3137a 0x1cc415c812d05aa) (w 0x6c404e81e70ed2 0x1dc412f8765157e 0x54438a80df0812 0x20ac00a81530dfa)) (q (w 0xdf4119412d8e2a 0xb540d7808715d2 0x26f4037814d05ae 0x54400a87310cd6) (w 0x54c37e809d0e2a 0xd3c17c8a1c8363 0xe940fa876d0546 0x177c49e80b10716))) (q (q (w 0x3540d880750102 0x274096876306d2 0x1d9422e80150ed2 0x5440f380df04be) (w 0x4b638a81530dfa 0x52e0a5821b0161 0xa8418c85b70461 0x6c600a873103c6)) (q (w 0x16bc18c853b0461 0x7444d98244841b 0x83416782df0346 0x1fac4b5858d0a9a) (w 0x192c31e86850de6 0xbe402c890510e2 0x7ec0fa80410176 0xa3c06681b103ca)))) (q (q (q (w 0x52c04d89030006 0x4c4097841d055e 0x1d7c01080750102 0x543b487310ed6) (w 0xedc09084130dfa 0x80c53c41318eca 0x157c16a8087025e 0x19ac15280c90fea)) (q (w 0x51c10080970836 0x1d8c09889bd1532 0x54c37e81510e62 0x32658881210e2a) (w 0x324097c4090421 0x1dc438a812d1622 0x79c12f80df0452 0x18ac01581ec8193))) (q (q (w 0x1fe402c8a650f3e 0xedc34d8699106e 0x2c4c16280368057 0x1db40cb85b70006) (w 0x299c53f83990dfa 0xac0ab873108da 0x1d7c18885a10afa 0x48400a87690ed6)) (q (w 0x1d940978763076e 0x205a096cb110e2a 0x217c2a1412f881e 0x65c1c586fd0006) (w 0x7c015846d14ce 0xb542b78a5311b2 0x145c2db8a030b4e 0x1da4398876b0ebe)))))) (q (q (q (q (q (w 0x7e0ab83b7002a 0x23641cc802b08d9 0x543b4876b0ebe 0xda438a801f0eda) (w 0x4b43b2845d079a 0x37c12f81e70192 0xa4200fc7710452 0x1da413183110572)) (q (w 0x7a42fb402b802a 0x190c3ff85d90d1a 0x11b4352869b0ca6 0x20ac15c876b0726) (w 0x1db42db8a028263 0xa7c16782ef0cb2 0x4c422a8a730cd2 0x1d943b5875f0056))) (q (q (w 0x7c38a882b06e6 0x37c12f8229025a 0x7e06481e70ee2 0xae20380e30881) (w 0xa064c2c50005 0xa0400140df81ca 0x396073800281c7 0xa073c27f0005)) (q (w 0x99c001412d84f6 0x52e15f80028263 0xa0c3c1870005 0x63c001418b8316) (w 0x65e1378298831f 0x6420d1c26f052d 0x9f4001419184de 0x79e16480028363)))) (q (q (q (w 0xa0f6c9030005 0x1e4400141f58552 0x88e3a78002841b 0xa114c98d0005) (w 0x207c001422b90fa 0x31606280028463 0xa122c5d70005 0x1224001424b90be)) (q (w 0x986156800284bf 0xa8a133c99b0005 0x29a4001427384de 0x9ee513800284f3) (w 0x250a13ec9d10005 0x29b4001427f84de 0xa4613789d48503 0xa14bc4370005))) (q (q (w 0x17b40014047808e 0xa7e3c280028533 0x1fa150c7790005 0x9bc39a407f84de) (w 0x36e06d80028547 0xa137c26f0efd 0xc400142a58e2e 0xe01b80028063)) (q (w 0x1eb201bc3ab0175 0xa72154c7b5002a 0x234c19d42ad8802 0x37458d42bf8386) (w 0x151c1ae8492858b 0x7cc2d642c789e2 0x129c13041f38b5e 0x52c07142c983da))))) (q (q (q (q (w 0x56c5b941318262 0xb3615987808297 0xe001802f03d9 0xbe4ad87490ba5) (w 0x1e3216cc15b1045 0xb6e43b82850aa2 0x1fa0f8c03f03e1 0xfe203fc401002a)) (q (w 0x3b4477430181f6 0x1ff441d825d0512 0x1d0c0cd81c30c2a 0x5aa184c0150f76) (w 0x44c3e08a83059e 0x2b43ff87fd0da6 0x70c30b86150c3e 0x543dd840b0336))) (q (q (w 0x20ec15c876500c6 0x18c11e83090f8a 0x1d9438284b70eca 0x1eec3dc80790c8e) (w 0x20b2007c00f002a 0x44e12e828901da 0xe8c535806b0e09 0x252c43c84b11026)) (q (w 0x186c2dc8a2b015a 0x1eec0cd81130c7e 0xa4c3b2840b002a 0x117400780dd1076) (w 0x2a622580a8801f 0x22044fe80571295 0x44e0b28a83059e 0x223406685c705dd)))) (q (q (q (w 0x277c15e8a6b12ea 0x1ff4431861b0c92 0x1ea4089863d0c7e 0x66c007878b0f7a) (w 0xae412e80150f76 0x2b43e08a2b0962 0x1d9441d80a90f8a 0x1f0c2dc8aa30816)) (q (w 0x2c9a007c7c30526 0x1bd4378820b0d9a 0xa3c15c859111aa 0x8845a140a9885e) (w 0x40c4ce88c6815b 0x44e2bb85950b2e 0x5ae12181530e71 0x2e42184c2930f85))) (q (q (w 0x233414482cf01da 0x1ee44e186d30c86 0x1eec0cd8157001e 0x1f0c2bb825d002a) (w 0xc243b287c1047e 0xabc40385368643 0x1b343248aad0732 0xb3c541863f0ffa)) (q (w 0x8fc19085051252 0x1ee400a87bb0f82 0x16c41848765001e 0x86c29f43218f86) (w 0x1464463421b9252 0x24dc26484ef0436 0xc842d885770e86 0x254c561421b8f86))))))) (q (q (q (q (q (q (w 0x23342c682cf0ade 0x17843fe88770dea 0x9ca190c2b90c5e 0x224128849306ca) (w 0x1efa1a1c00909e2 0x233416783d30632 0x5e41a1811b0c7a 0x198c3828321117e)) (q (w 0x4340888117085e 0x16dc26489a511ea 0x86c3e282b902ae 0x1d940cd800f0f72) (w 0x1f0c00a87bb0612 0x18e40338a6a8643 0x1e2c3de863d0c2e 0x2b0a1a1c7650336))) (q (q (w 0x15c424b89c310a2 0x1ffc4b5858d068b 0x2a427384e50686 0x10bc1478399019e) (w 0x3c3dc878b11ea 0x66c10d87c50572 0x9743e180150f76 0x1d9419087c1047e)) (q (w 0xd6c1a240a98612 0x290c58e896b0b1a 0x1eec3c587ff13fe 0x10bc11f82b9002a) (w 0x29ac34181f68687 0xd0c1a2c63d0c2e 0x55c217828f0196 0x3c3dc821b0f8a)))) (q (q (q (w 0x1eec18487650336 0x1f0412e87c3002a 0xd121a1c0a90642 0xc243b2819b02ae) (w 0x1f043e180150f76 0x18e418a88f2868b 0x8fc0ba819b0d06 0x18c4408118868f)) (q (w 0xd1c31f861b14d6 0xaf40bc86d9060e 0x218c3ff89df117e 0xd0c3d480e1068a) (w 0x55c3c587bd0152 0x1f1415c800f0f72 0x543dd819b0436 0xc843e0825d0f86))) (q (q (w 0x1eec25b83090eca 0xc243b287c3002a 0x75a007c7c31076 0x81402040a984d2) (w 0x124a0c6c18d0922 0xfa20ebc4f30316 0xc5c3fc8877021e 0x38a087c4570a0e)) (q (w 0xe6c4e242058316 0x92c040897a8437 0x22403a827e8613 0xc5e22689a684ff) (w 0x5ca190caa30edd 0xc843b3801f089e 0x7a190c76f0e62 0xd0e398876f02e6))))) (q (q (q (q (w 0x18744cf87011621 0x7841ff82f308ea 0xd1e2dc876e868b 0xc843b180bd0edd) (w 0xd261cc8a60817b 0xcca1adc3ff09b9 0x29d21b3c2fb0726 0x7c3b7436f82b6)) (q (w 0x95c2dc83448713 0x95e3b783430ece 0x1d9c3b280bd0e29 0x95c543876f003e) (w 0xd341ad401f8642 0xd1c5594257802a 0x7c224843b1622 0x2f43b281650802))) (q (q (w 0xd9420f40bd8e2a 0x160c1c44343949a 0x68a1a2c0bd0ece 0x3ec426812b029e) (w 0x11b437e8715013a 0x4ae1cc842514ce 0x89c29688c7100d 0x286c4a388c30a0a)) (q (w 0x1a7c366876f002a 0x1e4c3b683990256 0x98c21f84511622 0x2f43b3801f0e62) (w 0xd140f887650ee2 0x5b200fc3210ec6 0x23e407140bd83ce 0x2aec10d806c8257)))) (q (q (q (w 0x12842e5866d0bce 0x10b41998049019a 0x53e1cc87610dce 0x2c220b6c56f0ce9) (w 0x189a10dc6df002a 0xb4c1688005005e 0xf940708a8a805f 0x98e06a87a2844f)) (q (w 0x1b8c2ac87510fad 0xc1c00f825d07c2 0x136c2ef82e903ce 0xf945458757089e) (w 0x89e5b280ed044e 0x7c03b80710f45 0xba6116823f0162 0x89e07d82270f85))) (q (q (w 0x342190c5711299 0xcf419980230092 0x12647086b68047 0x543f3842f0551) (w 0x14145064345892a 0xd361a18136868f 0xd6e41b87ff0fed 0x7a0a2c1b50289)) (q (w 0x3c38f4187830e 0xe261ce8ad686cb 0x1e8a1c8c98b0f19 0x2a5207bc0f701fa) (w 0x15607e885b00aa 0x3a0bbc1770531 0x1b840a6405580aa 0x8b411e870d012e)))))) (q (q (q (q (q (w 0x29fc22d84688757 0x8c25b87d68763 0x1e7c17d80c100be 0x8d43ff883706aa) (w 0x202c0f4863312d6 0x1a7432988370ffe 0x141d886a50d36 0x8e21780430fba)) (q (w 0x1d8405f82fd01a1 0x20e434d88370832 0x2fe1dc842f08d2 0x8bc16981950bc5) (w 0x84c17e86b914e2 0x18cc3b08aaf12d6 0xcfc21788370ffe 0xb5205fc0bf0ae2))) (q (q (w 0x25c0a680b904a2 0x11b4533838b0e1a 0x1f7405f80228183 0xb8a011c5250086) (w 0x1ac05540bf8756 0x24c04b870d047a 0xe3405f82cf029a 0x1a6c32985f10046)) (q (w 0x3f400b80c10d4a 0x8e415842f001e 0x2e409083a50dbd 0x92c0048003012e) (w 0x45c01181530e1a 0x10043e78017022a 0x5dc00783fd0f6a 0x2964171402380aa)))) (q (q (q (w 0x7c1a5823f141a 0x1a7c32980c70d9a 0x1f8c1cc846d0d4a 0x17cc1af8452817f) (w 0xc04382c90242 0x1c340378a9713de 0x171405f815102a6 0x3f400b8583085e)) (q (w 0x38a05fc7cf0f6a 0x21c2b0895912ae 0x267416a83f900c2 0x25c36f814d063a) (w 0x77446280c700de 0x5c0a881530e1a 0x1dd2030c57701fa 0xd2c0a6823f059e))) (q (q (w 0x3060638097003e 0x73c213842d1571 0x1b4208ac16b039a 0x141405585450bde) (w 0xb3c0a685af0126 0x7c1a5806b022a 0x1c3406382430732 0x3f43ee80050182)) (q (w 0x1842bb87e30732 0x1ed401180bf0532 0x15420087cf07fa 0x7c2007c157001e) (w 0x2734130402380b2 0x1e2202ac4a30496 0x7a02cc7a316ca 0x66c478406180e6))))) (q (q (q (q (w 0x24e201864480e7 0x2e4a055c4cd003d 0xa42cc40bf812e 0x31e1ae80408183) (w 0x1ec207ec1530e41 0x13243d1416b889e 0xbc20f4c6a302ef 0x16e40b74213802e)) (q (w 0x3f607e86f882df 0x2d62117c1630661 0x1d416242358b76 0xb1600a899e84a3) (w 0x2ba178c99903e1 0x544bb40af802e 0xcc625b8ac4863b 0xc202dc45700b5))) (q (q (w 0x540f9401b8036 0x7ce0b182f48063 0xa17ac39f09ad 0x44184400382b2) (w 0xb260ac82c88023 0x5a2089c0170225 0x974414416982fa 0xcfe11e868e8613)) (q (w 0x7a149c293003d 0x93400f434b899e 0x93e127801e849b 0x7a0c1c183003d) (w 0x130400f43558996 0xe36262801e86bb 0x7a129c253003d 0x91c00f42498492)))) (q (q (q (w 0x1ee03d801e848f 0x7a03cc079003d 0x1c400f407780ee 0x69e0d3801e80e3) (w 0x7a0d4c1a9003d 0x62400f4185830a 0xe7e427801e8313 0x6ba00fc1d5003d)) (q (w 0x6d446741af836a 0x6460da819083ab 0x134214dc1b50535 0x6d403e43ab836a) (w 0x68e0da81a280fb 0x122a0dac5250481 0x84c35184ef02ee 0x1a8a0bbc69505ee))) (q (q (w 0x123c0ff85b712ba 0x84c17b87a30916 0x6420f4c1e90d46 0x646245848f03fe) (w 0x7520bbc2b902ed 0x13240c841ff843e 0xbdc10986a30f46 0x5c60b8848e8323)) (q (w 0x84c351835503d2 0x5c20c8c19105ee 0x84c35181e90992 0x7a0b8c7a305ee) (w 0x2ea00fc24f030a 0x7a6041824d00ee 0xc201bc253006d 0x2d82109c2d70a3e)))))))) (q (q (q (q (q (q (w 0x4ec16a813f0192 0x9240f140e581ca 0x604180413b849e 0x3ec5c8814d0ab2) (w 0x10bc58e413f82ae 0x9064448920843f 0x21c42f086f3163d 0x101c39542498d02)) (q (w 0xd7425642f7880a 0xf0e03481c28763 0x13ec46581851301 0x3e407a8170878b) (w 0x3e6091826a81eb 0x2232091c8491119 0x48c541426b8c92 0x1f3441d813f059e))) (q (q (w 0x1f4400a87c7102e 0x169a091c7cf0b62 0xf2e07d82c511ba 0x1804250806502a9) (w 0xb4c16881d90c4a 0x2ab40e182bd13be 0x192430a862f0e36 0xae412e87c90f1e)) (q (w 0x121c4084065847e 0x3842558831089e 0x19a43ef830883b3 0x15c427283e18cda) (w 0xf8e15c858d0b22 0x26cc0fb82d102d1 0x1ff430d82850e22 0x66c12e862f0c6a)))) (q (q (q (w 0x1bd4350878c82d3 0xfbe31785e110ee 0x14142a8896f0b5d 0x1ff443b8af90f1a) (w 0xc1c0fa43f58336 0x120c0c4893083eb 0xe44541440f86ba 0x104e30a81c28723)) (q (w 0x5c220ac8731069 0x53408e811f10ae 0x30445f411f8292 0x106e15c8419906a) (w 0x3c420d840903b1 0x20ec12e81690dc6 0xf3420488170f9a 0xa4c00a87c70f92))) (q (q (w 0x138c576858e83b3 0x236c57c848d06f2 0x1ffc358854908fe 0x18f431f83910b26) (w 0x22fc31c82ef02f2 0x9740cd8835057a 0x2be20bcc1f10572 0x21dc4d988db125a)) (q (w 0x18bc0b487fd0ff2 0x9ac3e6439184ba 0x18e417784c90ffa 0xe4441a82bd02f2) (w 0x1f7c07786bf0ba6 0x97441f86e30bca 0xc4425b87c90f1e 0x7c400a87c70336))))) (q (q (q (q (w 0x7643d5883b076e 0x277a0bcc7cf0526 0xddc1f541d98182 0x45c059426b87da) (w 0x96159802486ef 0x14521c8c0711359 0x5c20d3c38d034e 0x4e0098019003a)) (q (w 0x151a00cc4470872 0x761aa84f3049e 0x14f21f5c3a110f1 0x7e447343ed897a) (w 0x24420fcc51112e2 0x14c28f81e3030a 0x16ac18c85ad0afe 0x4a20dc483002e))) (q (q (w 0x1e40c8441d858e 0x5e43dc406180c2 0x53e1e7814e82f3 0xb520c8c0290159) (w 0x5c1fb8b9103a6 0x20bc4dc83f083a7 0x107e2d585ad0ab2 0xe2c04080770165)) (q (w 0x2924080853502e2 0xb742d78b910a0a 0x4a211c151059e 0xb0400944378012) (w 0x32c1a642c1893a 0x29344ff83d9055e 0xd36217883705f2 0x8ae2da85770455)))) (q (q (q (w 0x2e4044809900a5 0xe8c0294099816e 0x2b1a029c0990752 0xb7c27382170a0e) (w 0x2661218389148a 0x2de126824703c5 0x85e46284f50025 0xfac0b289e50025)) (q (w 0xab62dd8401055a 0x142a1c4c09d0025 0x295c14140198032 0x13cc5424283859e) (w 0x74e53181d287b3 0x57454c83d30025 0xbe42af812a8873 0x1642095c493091a))) (q (q (w 0x2bb4190866d09ca 0x81c1b083ac887f 0x81e04380bb0d82 0x2ea1b0c1790e41) (w 0x11060ac8087049a 0xd6e27182f906b5 0x69e0d385570ea1 0x2ba200cc5b50031)) (q (w 0xc7c0d480710202 0x106e1ae841a888f 0x258c4c4813b09f1 0x2a6c1c68511115e) (w 0xc2c1fa44598b76 0xfd61f983f70ab2 0x116e2da8ab31341 0x2e4222fc5010b35)))))) (q (q (q (q (q (w 0x1c6c5568151059e 0x344538869088d3 0x15f4495801281a3 0x32410244758ab2) (w 0x8965718224840b 0x10c43d3402f805e 0x19bc46e8018890f 0x169c2ad82048033)) (q (w 0x122e09080028913 0x1b7211dc3750475 0x1d02000c00115c6 0x13ac2c842218442) (w 0xdd621787ff13fe 0x124653e805f03fd 0x23fa251c25d0579 0x15f418e42b5856a))) (q (q (w 0x124402384f10026 0x221a023c5110a26 0x1d421b44a58572 0xfb400940118022) (w 0x69615c81a487db 0x14442dd8a9b07d9 0x108c07f8b9087db 0x16b207fc151059e)) (q (w 0xd1e16782dd068e 0xdfc16a824d125d 0x267c2d585a7013a 0x1dc35144a7802e) (w 0x2c8c36d407180e2 0x60402e832480ef 0xde044803680bb 0x2e2192c1630011)))) (q (q (q (w 0x2e60ac80090712 0x4a1c4c07b04a6 0x2405c84a9874a 0x47403040b984a6) (w 0x231c22f44ab8292 0x5ce00b817288bf 0x257c26d44ad884a 0x8b417483910136)) (q (w 0x934153409b802e 0x5dc2238391027e 0x35415785df026a 0x26c3fd8177802e) (w 0xb5408f42a781aa 0xba600b8081010e 0x20dc405883d029d 0x33c325864d0ca2))) (q (q (w 0x26c0bb82a705be 0x55c07d80d505d2 0x10941f281150e1a 0x12b439587dd04ba) (w 0x117c160409b800a 0x3ec09f87510cfe 0x15dc04d82cf02ae 0x5c21284ad0e56)) (q (w 0x45614987288137 0x109404d81730fc5 0x1e4c10b88108137 0x5de0ac80b8829f) (w 0x26e21287970135 0xe2c1cd83890e19 0x1d441e286de842f 0x120c51f8577118a))))) (q (q (q (q (w 0x223c2588425002e 0x26e4a787e30136 0x26a153c2930e45 0x1084395409b895a) (w 0xc204dc09b0f6a 0xa4c38e40318a3a 0x26e256809a8713 0x1caa1e2c4b30e45)) (q (w 0x1f9c21787b513ea 0x3841ee44218136 0xf041f2872b11ca 0xd761ae848c87bb) (w 0xf6a1eec3dd0f69 0x111e21283db802e 0x1084223842f0711 0x26e04d8421149e))) (q (q (w 0x1eca210c0e10e45 0xb3c3248817155a 0x60425b814d07ea 0x55c07d8a95002a) (w 0x23d41ed82a90e3a 0xf9421782b907ba 0x5c2154c09b084a 0x68c04d43db823a)) (q (w 0x111e16b813e87bb 0x5415484ad0fb1 0x384396445f87ba 0x10940b987b71322) (w 0x1bfa258c3dd0552 0xcfc38781630bba 0x12d420180cb0126 0x12b41e7872d0fca)))) (q (q (q (w 0x125c23285448127 0x2b9c16782b105c6 0x18bc3638b9108d2 0x3ec1fa85590c92) (w 0x1cb4201881502ae 0x10b421380150f4a 0x24e25a823f0126 0x24a10cc219035d)) (q (w 0x1f92049c42502e6 0x12c4212809302e6 0x117c1ee82a90136 0xaa620188b48127) (w 0x514158c403102d 0x24e04d83dd0126 0x1c40b8803b040d 0x136c09a8391023a))) (q (w 0x93416581db02b2 0x74a01dc017010e 0x5c0ac867f016e 0x2de04987208137) (w 0x156440b81230795 0x2dc1498403102a 0xb78126 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3434717672510530833112377367758066559683469317),(1,729667811962658868),(2,67),(3,11438305440071300743187),(4,8892253978219376681096),(5,11437368682001281228821),(7,74960337481010839531733044),(8,596752991886696863799912210484),(9,14631420108),(10,2040039),(11,163),(12,9335065929974877012118),(13,87970796412980),(14,1153054009718054952),(15,8892375573760450822184),(17,1531277205459083332),(18,309517049897614463419134779408),(21,1013427027905290373),(23,462833202598513289521165412386192193036306),(24,1080990919196008638),(26,66498447197157976790220944),(27,8892253969422276952104),(29,76473413536707950306009128),(30,1044959372592316565),(31,16979255381),(35,623994626103868126539005984809),(36,13318932063474063417350),(37,96722182857220079814688816),(40,118761685328007),(41,594279228977908992485100683399),(42,72845455206987181245661236),(43,131956496638158),(44,74960411299515081279283332),(45,3837359664329499344904),(46,1035941177349095584),(47,16175128711),(48,689131016530862120),(50,68459785352193551241825369416307908646),(56,1080944184649654312),(57,31435871699585999028166664),(59,67132261031759413856219153544220033028),(60,84121834528808),(61,84122371432488),(62,684622468900487209),(63,69823768085940995202687029),(66,14942159957622517809158),(70,8707854109071898083461),(73,118204010307637),(74,594277717488728213050944028805),(76,4103772698730773068175052634789946110345969681),(77,72544035652047383955644456),(79,62871780364736985262334088),(80,1040455773099253903),(84,959349193935314996),(85,16712015912),(86,3910993494594889752580),(87,8855477605656192819332),(90,3514711),(91,1121519466946732085),(92,8892312516217432768552),(94,1139547611097366580),(95,1116977929470992516),(96,378322711207911430),(97,1121514519010754709),(98,16980516916),(99,63173937978606307440132229),(100,12684992564),(104,11437215533772675530756),(106,14765203603),(107,126034427818946618084982790),(108,120960776315027),(109,959370085729984564),(111,117108257234996),(113,846774597487591476),(114,860276599404142644),(115,11074183220),(117,14295408692),(122,10268893316),(123,1117010915356762244),(124,945858736152543379),(126,123155504037921),(127,500937187350837519118700711815621109940257),(129,139104328851662),(132,8782545827965852218809440375291908),(135,124825760307802113252712527),(137,140754468864236),(138,136905304703016),(141,15385629461313302994997),(143,7010537456216717836420),(147,104463672189070),(149,841870561897551867150017929268),(150,12685041716),(151,9187564039377218338968),(152,102815344263220),(153,8781690629361354981542),(156,138555177050236),(157,1085469776657268776),(158,8301732974134400450693),(159,1080990368836075673),(162,10200981545),(165,123707810013326),(167,1139547611097432279),(180,93393689006828953293725737),(181,139103053660244),(182,1945693034310680626),(183,136905305628891),(184,9798992004),(185,16980582620),(186,4169401036213244305413),(187,1085487366695616552),(188,123159664861280),(191,1315075283132653572),(192,15436669071),(193,95118829854760),(194,11611185192),(195,11073388584),(196,11074052136),(197,11611185204),(198,8338811121961370976389),(199,11074052148),(200,3910993494594889752597),(203,16644243509),(204,3468379744108309454855),(206,17181941950),(207,140752992198846),(208,972895731307413637),(209,16643432489),(210,1950127362289344553),(211,132506654728232),(212,127004801294376),(213,574472487149460165771909283872),(214,12987016787981905879119),(215,126455515504681),(216,12684927028),(217,126455515504774),(218,911223011752837728391110402065),(219,1153058959668330695),(222,26643054691),(223,123709555384467),(227,127008090284164),(228,11879637126),(229,136904298954967),(230,508960090381336593),(231,508960090515554321),(232,463918595878305799),(234,95668719894569),(235,1085495066699866164),(236,93090387433575946840629254),(238,16980222140),(239,14497276051),(240,136905372737751),(241,102266259734690),(243,16980090932),(244,7674624745369370665000),(245,13577312605488242360365),(246,103915527094324),(247,986405427121127564),(248,8322211925),(249,534853873785703163543575216273),(250,968391028141760564),(251,1333127619021185060),(252,633901169101671124379312455842),(254,93695662009124756369096708),(255,105014568730665),(256,8117297060244500955284),(258,97868145918004),(261,15975267724133830926357),(262,1139529467276443700),(263,10847144917140509089798),(264,120411020501140),(265,131956899315887),(266,4612122919274396909628),(267,74962293128619374752178216),(268,126455716831273),(269,119860593524838),(270,37783101245989972903010321),(271,14020088505352818696245),(272,3910993498993204699140),(273,14429610036),(274,841888691062047214720103292933),(275,1139547055435473041),(276,1153054008442896436),(277,16980385844),(279,972861642219069573),(280,8302025742199402209332),(281,936832844864520327),(282,1085491220020060320),(283,13577366650331427348521),(284,1819512527802212369),(285,63145794593113458378708585345425309744),(288,1000289707807971364137158836244),(290,7748326147773932134452),(291,97318524297256),(292,12581242458804897357860),(293,1085464827848171572),(294,97318390079528),(295,132503030833192),(296,882795697186939013),(297,132503030603816),(298,9445872489157440684194),(299,136904298946775),(300,131956429430928),(303,140754468642868),(304,95669055668276),(305,1117013664135692420),(307,1153057860022009908),(308,12013690932),(309,1540278906820091926),(310,118761551667348),(311,76170628661441293259472949),(313,76170443977821176980406325),(315,8052371654595078839085860039049237),(316,1062973770631782452),(317,1017926228882333748),(318,1085495068713132084),(319,5111684741019994138275063998226485),(320,131951395651636),(321,124831036076607193513246783),(326,10268876852),(327,563000536660877332),(328,76171182140351087295758389),(329,16711360552),(330,14161666223),(331,1013430326977044532),(332,138548733771828),(333,16644243497),(334,126458535805143),(335,1139528917520515124),(336,16912449588),(337,614083547383455043128749334581),(338,132506654711860),(339,136904633532456),(340,1139547611097391257),(341,118211594543239),(342,1085493969134739609),(344,136905372655769),(346,1711436584052023349),(350,11363757328498919055401),(351,54504352009753514187822073206347735048),(352,968386082822684822),(353,378313914779222020),(354,1153058960272392398),(355,9445818460806594298020),(356,8117351107837740326964),(358,1842040974185308206),(362,12819202210),(364,140753663434957),(365,1022632168038130917407990292518),(371,123709353918617),(372,87970997739661),(373,14648255077280829849604),(374,16980336853),(375,222108462866476),(376,12986944728738264948768),(377,140753596367067),(378,508960090515537937),(379,15101272277),(383,1459212463857246212),(384,118211594469529),(386,119860593467525),(388,122105418761066290992218134),(393,188022797295623),(395,7859236316688711581841),(396,17181663422),(398,1135044560554819774),(400,1711436583985127484),(401,124825649627337670324174870),(402,8892253978218906919048),(403,71939572733229025648033926),(406,9445818464106941120685),(408,1860043277261791273),(411,93090387433575947713003526),(417,623989487800145829798079627412),(418,1135034113918247005),(419,111230620646475562370981921),(420,12987070839973862948949),(421,136905372803112),(422,8458388794210214603648135489921109),(423,34155954847771458531885124),(424,119861063303365),(426,16175145000),(427,8486011239495138730032),(429,15385652018895737552981),(430,1062976520820391976),(432,15034138720),(434,1753174),(435,12101532540046731223110),(436,1135030266232471759),(437,446468079780826202062078250362378218160194),(438,1013428677172789389),(439,130307229155533),(442,1032552009625782555438439956524),(443,65591900280288358652035212),(445,188022797295635),(452,136903425425448),(454,132506789404712),(456,6493974569610130808872),(458,1589839394113216572),(463,16710533160),(469,1117024664621465641),(472,1040455772025438248),(473,122113314206249756928679968),(481,10920940892388331929605),(482,126454038667369),(485,77380476948901385064865945),(489,932349587208978577),(492,72846340875906891807752324),(493,10402971780),(496,144294679154193265947890660727594902978564),(497,4237311747681774469810706184014048685703135236),(501,9445818456959042052249),(502,132506655137998),(503,765084727047614655724807225385),(506,124829560837006695051616297),(519,127007888285736),(521,15200585517488947904520),(522,4612068869480254971924),(524,93091900174680231445192710),(525,9445813956657278337064),(526,77380144830934769328324772),(527,1153047962941317310),(528,126458132602982),(529,4103677438778060956620699643280647445513830433),(538,307041169708493863709275947074),(539,72845824340035836140724360),(540,918838787857105041),(543,8032775075259019681438149892390972),(544,936843839980765224),(545,74962256316238360481398917),(547,1080990368835952793),(556,1085494518890119208),(557,76473413563732299735556256),(564,792357191861842356024694505513),(570,1130530514560278732),(572,17181819059),(576,138554573168781),(579,12987070839973862809632),(580,1153052358101598260),(581,986377388769288244),(584,132506654859305),(588,487303126885849985666127102890797844348972),(589,846779545021481100),(590,968387732090126486),(591,1612349146718330887),(592,14647097636781151133702),(593,1387177408263987241),(594,4612235508163019161636),(595,77380476908363487101722664),(596,1085487370991141009),(597,57429880078931688409178152),(609,27381252195),(621,9335043388883439091857),(635,9445872508950931685538),(641,1135039063399170220),(646,1648379043718479918),(647,1648378493358686254),(657,1080995317645164718),(659,140754468323480),(682,1909593318791725106),(698,132506655047886),(700,1072087508048020365558646218760),(713,12654934865555545899046),(734,1010196854899879905402200621122),(740,116561924366471),(741,1769950938648330244),(742,1787965337157812228),(743,4612100396326377136148),(745,1823994134176776196),(746,1842008532686258180),(748,15385147558008749203476),(749,126039076547071979991506965),(751,990895282383364229),(752,3547445),(754,391858250913751047),(756,3350793),(761,7674566190327542120583),(762,3252501),(763,767554864101267353496688304149),(766,1441205211233591313),(771,986405429000274068),(773,3350821),(775,3252519),(780,13023869716791220813832),(781,3481897),(783,3547433),(784,14352044320389790793794),(785,32040076422541273222185026),(786,1783483730447679532),(788,1842030525603495980),(789,1540287703248683030),(790,120410953269398),(792,562984041838854176),(793,102762605791365006471888902),(796,51509735027119074365772026651791638532),(797,31435465893740974772355080),(801,3547447),(809,3547457),(810,3252549),(812,563012082002665504),(816,16980517039),(817,436899745416683537),(818,3514697),(820,14942340130748496445506),(822,14610298737421724516418),(825,1896082519909613618),(828,8302025743848468701344),(831,12550668438),(836,3468379744108309430294),(838,15385147558008749203492),(851,77380587629354832205881492),(852,1585335794821341216),(853,83572682702980),(856,3481959),(858,1396172512890789910),(862,170430141284371),(864,7637744768020833730696),(870,3481969),(871,309519165997544756919495286842),(874,1860053722890649650),(879,136354073264332),(881,463918593730748438),(882,2213848007116409045024),(885,2535563671855448907461402672087084),(886,123709487784083),(891,500954135271504611083693451522241779335200),(897,990910129816895621),(905,126457864577158),(908,120411020517526),(909,1441214007192395808),(915,1396163716596441095),(919,1540401502701821959),(921,1648378493358686247),(925,131956831232041),(926,1130524467044843668),(930,131951059804241),(931,14021056788619625930829),(933,1121528813534683332),(936,16779108527),(937,1153045214162247887),(938,34155954870293305429254226),(940,61151141008452736484956089432521867312),(941,123709488152729),(942,3837386685926659661846),(953,138552828133500),(955,12544348973407935283220),(963,1040449725517127830),(966,13208337187768711561257),(969,16980517071),(970,1139548160517742780),(971,16980517084),(973,378322711073669126),(975,1531277205324841037),(977,136349240836228),(997,12581147889260707692582),(1007,1787976885251268612),(1012,1540287703718486098),(1013,12618036870511105556559),(1014,1139548160517644476),(1015,1139548160517644349),(1016,1441220604396478496),(1017,1540282755446382614),(1020,3383639),(1022,3383607),(1023,3416445),(1024,4612194978516762591264),(1025,37783433377471237355864141),(1028,32039855016569794759639046),(1029,3449161),(1030,1130524467246309524),(1034,118761685926041),(1035,16712081624),(1037,3121521),(1040,3800443658184345960468),(1045,10268082216),(1047,138003206561927),(1050,169333179719700),(1051,3416405),(1053,16711360564),(1054,3514721),(1055,3136315816840482070533),(1056,9150274191577006022788),(1057,2629941),(1061,7010550962617083674769),(1062,84672664223886),(1065,139104932995279),(1066,262470492037476332793191841836),(1068,175934678630432),(1073,3416373),(1075,122105418761064641456242710),(1077,1657456611449176161),(1078,29319845709414273399390228),(1080,3514709),(1082,1134990675491397717),(1083,3383655),(1084,1153045214162190489),(1087,31435871731111196553953302),(1089,1085469776657268881),(1094,11806479219254102499369),(1095,136354877808745),(1096,127558517137613),(1098,136903425425460),(1100,32039855025580842439712786),(1101,31433842409103159684497416),(1105,1153054009650938018),(1106,31435650392705809076453384),(1108,17181941998),(1113,3449129),(1117,37783433305410893599178784),(1119,169328817643556),(1120,74961518311344329976971412),(1122,16980336855),(1123,139100905914530),(1124,136905372655829),(1130,37782916796576829731733536),(1133,1540282755446382662),(1136,15089819494550180372486),(1138,14564368470),(1139,75868876875959185482023074),(1142,1711436586065731629),(1145,4169401048307872350216),(1146,136903760986196),(1149,7969961801733610045575),(1152,12101573076292473503812),(1155,279807698175895011507852148768),(1156,279807093712985204193264795680),(1157,141303955292272),(1158,72240364846641241030828073),(1159,1794261),(1161,7261949488229923806966666618011664),(1162,3481929),(1163,8707709976289488437393),(1166,1531332180906229780),(1167,1013427024415604872),(1168,14906410425567597264928),(1169,1121528263174127700),(1170,76472675441738631538278548),(1171,1531332181376016466),(1172,140754468847806),(1176,1044959372659425413),(1177,120960776315013),(1178,99143871166979902219583558),(1181,1035945576267300947),(1183,87970997756046),(1184,1080981565830127687),(1187,16980582638),(1189,140752589652184),(1194,131951059410985),(1197,262463237744544753136515039236),(1198,140753663000738),(1199,136349710721158),(1200,170441483182102),(1202,140749166706850),(1203,16980517102),(1204,53171412006152339592386521243465400352),(1205,208915598639163),(1206,990909030104408212),(1213,8892262985418631422092),(1214,1531276106215891012),(1215,41875083675052245073449614340533616776),(1223,1535794549719973938),(1226,1126017567943016582),(1227,1080987069898653895),(1230,16778911919),(1231,1153058959668330702),(1236,140754267521199),(1237,140754267545775),(1241,170431214927919),(1242,1612350795918622799),(1245,1585329197751713884),(1253,6247145584145743035067464222392326),(1255,279807698139001511263657599014),(1264,16980582575),(1265,136904298954968),(1266,1153045214162165920),(1269,1153060607929049304),(1270,17181843631),(1271,140749233717398),(1272,932349588215693462),(1273,140754267545831),(1274,14430150809),(1277,9335178530960543432866),(1279,15385147560759206117436),(1284,562984041838805014),(1288,139103053660312),(1289,124809067028678),(1290,1035947775090065607),(1296,279256165601509398),(1297,959356890315292805),(1301,136904768757976),(1303,118761685926023),(1305,140751515803838),(1306,118761685901447),(1307,12101573075742046683204),(1308,136903627808903),(1310,14906410421716219404320),(1313,15385147558008279416877),(1314,1657386792662138897),(1316,131957436235919),(1317,139104060407996),(1318,14228693133),(1319,138555176222760),(1321,1067474069577007252),(1331,193520556802065),(1335,1441220604396478512),(1337,119687567288493311217205314),(1338,1067476821242126496),(1342,16175128742),(1344,139102583947416),(1349,139104865665236),(1352,104466155307150),(1353,1013423728363749521),(1354,118761685827737),(1355,140749032390806),(1356,120409275179158),(1359,1080977173958058118),(1360,170436315299878),(1361,16711950549),(1363,1531292598890307652),(1369,9445746394417134690464),(1370,1441220607819104301),(1373,1477237858758156356),(1375,972861642084851847),(1386,1010196854899861889354893475906),(1389,208915598762037),(1391,1819512526996881452),(1394,227056332455986),(1395,1387137825308483604),(1396,7305658333200229924999),(1397,16175128774),(1398,119688268305299409180672066),(1401,1126013719048093846),(1404,13208364209916567142441),(1409,13577312604388730732585),(1422,1711436585126035509),(1424,53175366976981385380365088319374245894),(1428,188022327492615),(1436,6494042131851214160008),(1439,95669055668379),(1443,9150670551779823460556),(1454,623994323909180582197724250245),(1458,136349710737540),(1459,136354543149262),(1461,1117025213840294048),(1462,1117016417277452433),(1483,8782446785206923015799314571214854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48e1d183a90025 0x2de05b84250395 0x1b04029808102e1 0x4a029c07102ce) (w 0x2db402980bb0112 0x4a029c07102ce 0x56c11a85bb05b2 0x4d605b81968113)) (q (w 0x1f9c41a884314dd 0xb3c06581290f2a 0x17447d882f028e 0x90c03f87130302) (w 0x1c341d38a750fc6 0x19e438c8b6d0026 0x10043ad80fb08ee 0xda02ec01702ca))) (q (q (w 0x17409a403780f6 0x24c05b87cf084a 0x24e2ab889080ff 0x2de0c087130165) (w 0x1eca094c2471671 0x1eb209ac7e5085e 0x1c720e9c7d9085e 0xaac0b841db90ea)) (q (w 0x8d601682fe840f 0x91e30d8915057d 0xaae226843d0025 0xd600b8b3f0069) (w 0x78a15fc44f0f2d 0x5c46341e3802e 0x7b600b81ec8597 0x8a217fc01712c9)))) (q (q (q (w 0x5c1254229802e 0x80600b82008497 0x952130c01704c1 0x5c27b4255802e) (w 0xe9e00b8924867f 0xb521d4c01709b5 0x5c47342d5802e 0xf7600b8882879f)) (q (w 0x7ca213c01713f5 0x5c4ae41f3802e 0xe00b8002885b 0x152164c0170591) (w 0x5c4514055802e 0x47e00b811e887b 0x4ea061c0170185 0x5c0fc413b802e))) (q (q (w 0x39600b80e483f3 0x62226c01708b1 0x5c2454019802e 0xd7c31686de802f) (w 0x2ee05880bb0302 0x4741fc81811099 0x8021fcc0fb0792 0x2ec058895f0282)) (q (w 0xba412686c10722 0xfe403081cd0e1a 0x4fc07d82cf05aa 0x1f8c395807f02ae) (w 0x7ca05dc1a30f9e 0x35a09fc3f30792 0x1a6c18a830f0af2 0x54c53388a50d4a))))) (q (q (q (q (w 0x12dc035839b047a 0x198412a86de81af 0x5063c985b3118a 0x82c52180ad0d19) (w 0x97415c86a50d36 0x2da0f9c28f019e 0x2e4174862d0722 0x299a105c67f0276)) (q (w 0x82c38681f383e6 0xfe403081410fce 0xf940ab80fb0cfe 0xff43da87dd00fe) (w 0xdd2105c1a30e56 0xa3a0bdc68d02f6 0x1843f381190196 0x19fc0ef87b50282))) (q (q (w 0x1fc0ab80fb13ea 0x68c10581418e56 0x257a05dc7cf0176 0x3ec5b38119146a) (w 0x1cac0b2840100ba 0x60449f80608417 0x59407d875b0416 0x2ee0d1872b0176)) (q (w 0xc7c0d484830761 0xb2c24d81e28303 0x6044af41a98252 0x9560ab872a8417) (w 0x93405883810205 0x78c17483a90882 0x114446041038cfe 0x40a18fc2c1093a)))) (q (q (q (w 0xb3c0e6870d00f6 0x19fc16581e3063e 0x2ec395807f0426 0x2ec10587e30f9e) (w 0x98a081c2550e56 0x1b041d6827f06be 0x257c12682e90882 0x73405686e48417)) (q (w 0x97415c81530486 0x1c3403d820a839b 0x79414780cf039a 0x1f7403f821305fe) (w 0x1f9c0c085c504aa 0x1cac1fe87b50206 0x40e05d87cf0fc6 0x71c06e80790231))) (q (q (w 0x2ec395810302ae 0x12203cc72b01f6 0xccc19a84bb008a 0xd3431e865f0516) (w 0x124c185819305f2 0x80c0fd838b14fa 0x2e44bf84410c5a 0xba421c82cf00f6)) (q (w 0x32c0f9870d006e 0x4ec0f187e7051e 0x144433f81a712ce 0x1e8403f83e502ae) (w 0xe3429284950fba 0x1ed405d80790f9e 0x1e40a0872b07fa 0x6d201bc72b01f6)))))) (q (q (q (q (q (w 0x141412340498d9a 0x54c53389070d3e 0x8fc25c839900d6 0xde0d1803680f3) (w 0x1743ad831b16cd 0x4ca02ec0bb0e56 0x147418d85af03fe 0x17401b40b98802)) (q (w 0x17636681ea806f 0x67408984fd05a9 0xb5408f40bb8b62 0x26d44d989688207) (w 0xf542a9854f0772 0x194c321883710ee 0xbec352869b0d32 0x1403f886d08da))) (q (q (w 0xdc00a87230e4a 0x3f2089c7290732 0x542bb85b1094e 0xa3c396413382a2) (w 0xdc03f81130266 0xecc24f85d28227 0x67445482cf0a0a 0x1c8c2598725000a)) (q (w 0xdc2d88729002a 0x1a9434c865310ee 0x1ca41cc807f08da 0x1a6c055811a8277) (w 0x1fc09d872d08da 0x4ee3948399006e 0x139c0a0c0ad0949 0xb7407f85370ade)))) (q (q (q (w 0x46c31e86c90016 0x1cb405580fd04ba 0x334067813b0266 0x23d425983990226) (w 0xf9439287230e52 0xdc1ff801500fe 0x3fe01b83ff0e42 0x44e2d889e10a4d)) (q (w 0x141432988591251 0x4ce23689070d4a 0x128409dc7ff087d 0x70c18a830f0c2e) (w 0x60611f82b911e6 0xc2435a8a430c79 0x172c2e985fb01e6 0x9740cd818100ce))) (q (q (w 0x8fc14780cd019e 0x1c8c47a872d0572 0x44c39480050e4a 0x1c8400a873b07ca) (w 0xdc03f83ff01fe 0x16c4055856c81e7 0x68207fc0f3006e 0x64417040e981d2)) (q (w 0x1a6c32985d90d1a 0xae432c846d0d4a 0x30c0d086aa8323 0x2da061c1df1472) (w 0x156435583f10102 0x26c03884230202 0x18f4364800b03be 0x64408d815101fa))))) (q (q (q (q (w 0xae4061871d0b9e 0x117403f83e50156 0x1c8c259872501e6 0x1cb41cc8037002a) (w 0x1c60a2872901fe 0xdc39080ab1455 0x1c60a2807101e6 0x26e0388293006d)) (q (w 0x1d6c23e89e51429 0x542df80c382be 0xf2a079c2570806 0x3fe20185770b62) (w 0x32c38480fb027d 0x1eb415c828f0cc6 0x1eda0afc7c70fb2 0xae413880670c66))) (q (q (w 0x141c23481f70386 0x192430a867709aa 0xc2c2ac83f5139e 0x1cec07d8a95102a) (w 0x1920c8c19b047e 0x1eac3e880fb07ea 0x57c0cd873b0322 0x5420180ff13ea)) (q (w 0x57e065813e80cb 0x6622d81070031 0x15bc16281651565 0x223432587ff0b1a) (w 0xb3c00c81390572 0x5403285b9083e 0x57c38540198806 0xed433b80d70eee)))) (q (q (q (w 0x27d440a83f50f66 0x1f6c3ea873b01f6 0x543e680ff0fca 0x30a00cc0190806) (w 0x1fc14e80190b72 0xdc0388403002a 0x78439040198136 0x1e4c508814e80cb)) (q (w 0x25ec18c841c80e3 0x56404382cf030a 0x18f4129800b085a 0x7cc08d86f9051e) (w 0x16dc1f280710e5a 0xd2c464871d0e4a 0xdc03f8065028a 0xdc00c82b10032))) (q (q (w 0x71411a833c8017 0x1b4c365861f1016 0xbdc13640198a6a 0x23c27f8370806f) (w 0x1c6241835c80cb 0x1c3203fc6531241 0x1f8c116824300a6 0x9740cd887e80a7)) (q (w 0x1d442ab80a0811f 0x35e188808e8137 0x1d5207fc809069d 0x41e1cc8467072a) (w 0x24627d84fd0121 0x1a6c37981ad087d 0x10bc01189ff10e2 0x17840ec81c0829f))))))) (q (q (q (q (q (q (w 0x66c19d86670c3e 0x197a0afc0f10622 0x1f7c49a817d0d1a 0x6461f38a730caa) (w 0x16606a85df00b1 0x5340a4822f017d 0x5262ad8af2817f 0xeb203ac0751081)) (q (w 0x60c36080410606 0x20e12681e90106 0x6720c1c8631395 0x89c1e941938b66) (w 0x90c1a9870d0dbe 0x1e8449082e50cd2 0x1f5a0cec1570fba 0xd6436f8a370062))) (q (q (w 0x20f4236843506a6 0x1e8432686511016 0x1f8c1cc845d0fba 0xc9a018c45708aa) (w 0x3420780a50a42 0x24436f8259074e 0x4dc0ee805914a6 0xc40ce82af0fde)) (q (w 0x115c22a815708ba 0xbb4227803f0b06 0x3842bb87c30fc6 0xc60cb800b1516) (w 0xb5416b8a53084d 0x113c2bb80e10062 0x65c00581571516 0x1a6424389688063)))) (q (q (q (w 0x288419182d30c92 0x2924188814d01da 0x1f743d087d7111e 0x65c3f1815704ba) (w 0x2c3e1845708aa 0x1b7a01fc5050572 0x243c07082ab12da 0x15642b788bb068a)) (q (w 0x16b401f831d0a3a 0x17143f18399032e 0xfe3f382b908ba 0x192c02680ef0305) (w 0x1fc43188a0903ca 0xae401f82cf05aa 0x9743d080310fce 0x6a2018c00b0f86))) (q (q (w 0x89c01d80e105d2 0x1ec0ab8a8b089e 0x20409481e28077 0x2a440a68b650106) (w 0xfe070807b02ae 0x35439e830302e1 0x292415586df063a 0x38401f8097013a)) (q (w 0xfe2e285ad121e 0x53c3428b290941 0x62412882f9069a 0xedc14780bf16ca) (w 0x1e8401f87b5081a 0x1f9c15c81570fba 0x11743e187e30076 0x82a02cc00b032e))))) (q (q (q (q (w 0x9341c880b10286 0x164041c2d5010e 0x1184386807b0076 0x55c22e803102a6) (w 0x242018c1970016 0xbbc09b85d30042 0x73c15782b70fde 0x1f743d0870d05ea)) (q (w 0xc4c1bd87e302ae 0x3842bb844f0f86 0xec0cb800b1516 0xc40cb800b08ba) (w 0x22fc04289208123 0x2443f382b9106a 0x17843fc837b0626 0x11ac35286990ca6))) (q (q (w 0x2c3e187dd0f42 0xc601887e30732 0xfc02c842f0f69 0x54c386803b0fce) (w 0x2c0cb845d0062 0xec03d81570106 0x117401881530e1a 0x122018c00b032e)) (q (w 0x1934327880b1166 0xc60d180308077 0x290c169800107c5 0x187c2f081a50ffe) (w 0xae411f86d30d92 0x644184400184ba 0x2c0c11b84e50cd2 0x115422b84610002)))) (q (q (q (w 0xae425c823f0732 0xdec0ba85d28003 0x1c9c251883505de 0x190c2f081a50ff2) (w 0x97411f86d30d8e 0x218c20c8286807f 0x192432583130ffa 0xae40d2888d0d16)) (q (w 0xafc545405984ba 0x1fc411c82e48107 0x18ac00340858572 0xa43ef80d3077e) (w 0x1fe44318835117e 0x214324864b0ffa 0x29cc33485f50c1e 0x1e22b84550572))) (q (q (w 0x190c2ec85f70d19 0x2354352869b09d2 0x21615c84310d52 0x1e6a03dc07b02ed) (w 0x22fc048c37b0626 0x1a642f087f9106a 0x1c34003846b0d4a 0x243c10b808500f6)) (q (w 0x65c3ee87a1079a 0x2c3e182b90062 0xc41aa811a800f 0x128453982f0810b) (w 0x1a1434d8b290d52 0xedc217828f010a 0x1f743d080070f6a 0x219a003c00b0f86)))))) (q (q (q (q (q (w 0x128c41a88bf0182 0x192c3fe88630e4e 0xae412e8a3d0c92 0x1f9c0d18006814b) (w 0x1e00580310106 0xa243158611041d 0x2ca407685d3050e 0x33431e86850546)) (q (w 0xa3c06780850196 0x10341db81f1085e 0x1e8403d890f0f6a 0xc422e87c3032e) (w 0x1c340a8825d0016 0x1e0d1800702a6 0xf7c240855d0885 0x103c18381890082))) (q (q (w 0x354030811916ca 0x101c0b2894b0b6a 0x38400387cf088a 0x2ca44e54031832e) (w 0x1ff43fc88630d7a 0x97453786490c96 0x106c291407b8572 0x1ec16785ad1466)) (q (w 0x8040f2812100a6 0x3541db89ef152e 0x1f0c0f887a108f6 0x59401887b50016) (w 0x20e0cb80070f9e 0x9d459480cd1641 0x1ff443180b50c92 0x974143863d0c82)))) (q (q (q (w 0x2160f882b9076e 0x28cc04a8363018d 0x2d940c48085059e 0x11ec088808301da) (w 0x1e8406a806102ca 0x2c3e180070f9e 0x20e0cb80310f6a 0x1f7c5cb86f5087d)) (q (w 0xae412e808501e2 0x79418440b183e2 0x78c07680530ba6 0x2a440a6814b03a2) (w 0x67c29083870fae 0x33c05882cf0b5a 0x10ec2e78373019a 0x974041842500ae))) (q (q (w 0x65c1db81650fc6 0x1f7400387cf0f42 0x2c3e181f10572 0x65a041c0310f6a) (w 0x3454f40b58222 0x293408f89f1011a 0x79413782d503c6 0x804090805300f6)) (q (w 0x3b433f80b50522 0xedc5458165010a 0x20c23880d508e6 0x1c3e787a1032e) (w 0x1ed400587c303e2 0x247403240538062 0x28c31b86df10e2 0x49c41a811f1532))))) (q (q (q (q (w 0x32c06e895f020a 0x7c41db819702ca 0x1c3e7800b0f86 0x1bac124892680f7) (w 0x22c0f280ad0082 0x5c40f180210312 0xae41b980a313e2 0x10616882d3059e)) (q (w 0x1960468065023d 0x10c31284a10829 0xc1413987a303ca 0x1b7c03282f9149a) (w 0x19fc54c814d0082 0xb4c06a8061076e 0xb3c03d829105a2 0x1f743d0847300a6))) (q (q (w 0x5943da87c303e2 0x1f3c0418471032e 0x2c0188a8b000e 0x1fe431182ea8083) (w 0x18bc219842b15da 0x1960f88835051e 0x18ac250813b0d09 0x7c41db825d03a2)) (q (w 0x21403887d6810b 0x1e843f1837300ca 0x7c415c87dd000e 0xc43da800b0f86) (w 0x18bc3fc826a811b 0x7c41db883500ca 0x1c60c4807080cb 0xe3c283805d0c49)))) (q (q (q (w 0x18ac04284a10d0e 0x1c43eb888f03a2 0x3b45b2802100ca 0xb4403d82910082) (w 0x97402982cf05a6 0xedc54581650fc6 0x1e84041847108e6 0xae43ee80070f9e)) (q (w 0x1ed400587c303e2 0xbba020c1970062 0x90c2998a6f09ce 0x9041f4815506f2) (w 0x174c40488990c06 0xbf403280ef0fbe 0x1b34438864b07ae 0x18dc431842b0ff2))) (q (q (w 0xa3c021862f0c6a 0x1c065895f106a 0x7c415c83b704ba 0x1f7400587c3032e) (w 0xdb406340538f42 0x840c4808d012a 0xa4408c80ed16ca 0x11dc030838b00a6)) (q (w 0x2a2c0b287e301aa 0x10400387cf032e 0x14e00580310f6a 0x50202ec4ab0231) (w 0x140c2d781e50ade 0x6243eb808d0a3a 0x1740768b65010a 0x33406780b1059e)))))))) (q (q (q (q (q (q (q (w 0x11242e783730196 0x104029842500ae 0x1ed454581f10572 0x1f0c3ee87a10062) (w 0x59400587e304ba 0xc60cb80070f9e 0xe40f78b4708ed 0x11140b284070056)) (q (w 0x182015c0e105ce 0xac5b2891f037e 0x65c00387cf080e 0x1724249402b8062) (w 0x7c0c284f30366 0x484100401f86aa 0x7c0f140398112 0x27b422681570cfe))) (q (q (w 0xc40cb85bb05b2 0x43401580070f9e 0x740f1402b832e 0x42c06a867f08de) (w 0x27b40ab802b00c2 0x1c3e781970b76 0xfac5b3401d8062 0x65c2dd801d1296)) (q (w 0x1e01880070f9e 0x230200ec2c707b1 0xc44039402b80ae 0x13c04d80a68063) (w 0xc625b80308083 0x244a003c1a3000d 0x14e3fc88771016 0x293c003844f02e5)))) (q (q (q (w 0x16c4353405d800e 0x5439184210812 0x35a030c44f000e 0x2b9c03b4065896a) (w 0x1a428482c30ba6 0xc40778169139e 0x1411f819b01e2 0x194038c3990622)) (q (w 0x18425a835700e7 0x1c1b281f1002a 0x2c1b0805d047e 0x5403287d880c3) (w 0x543ec81f100e2 0x1741b080610fc2 0x176005800706ca 0x7c402e80bb0f6d))) (q (q (w 0x176005800706ca 0x248c070890b0d4d 0x1f943d9844f0e52 0x1c1b281f100ba) (w 0x112c0b9405d8016 0x176003805d0272 0x18656d881b10d5 0x2152032c015054d)) (q (w 0x1ffc52189b3056a 0x24d4333865f0c86 0x115c22a8a730caa 0x1bba038c25d0622) (w 0x139458e86e900a6 0x14e1cc800500e2 0xc4449a807f0ccd 0x29cc32a86690572))))) (q (q (q (q (w 0xae422b84551002 0x118402940718732 0xf34002807102a6 0x19425980610966) (w 0x2c1b28361000e 0x24413a405380ba 0x19742f087f9117e 0x22fa038c25d0cce)) (q (w 0x18bc36381eb02fe 0x1884305810f0a0e 0x24d401386570cb6 0x1403889010676) (w 0xe6410a83110e4a 0xae439181070862 0x14c1e68015078a 0x174005836106ca))) (q (q (w 0x1b203bc0070812 0xcec32d80270bd2 0x1c40218901126a 0xe641e6893302e2) (w 0x109421882f501b2 0x19408383110966 0x1741b280070572 0x1dc029800b06c2)) (q (w 0x10e3928072804f 0x1c00a84090e46 0x2c1b08365079a 0x19a40524053804e) (w 0x1154000806d9002 0x1b3a000c2b9000a 0xfc02c8b0305a2 0x4c1b98001042a)))) (q (q (q (w 0x1084108839904da 0xae400283cd002a 0x2c02183648003 0xae4002806c8087) (w 0x190c393863880b3 0x16423083e30dea 0x128c41a88bf02fa 0x115412e819b02d2)) (q (w 0x8fc15c8005079a 0x664060868880b3 0xf841cb880280db 0x5f4036854b077a) (w 0x5a42518835117e 0xdcc02c825d0336 0xae4002826d0026 0x10c0708211047e))) (q (q (w 0x1741b280610002 0x14c1e6800b06c2 0x1c00a80270e76 0x9e08a80068003) (w 0xf6c0a340438002 0x1d1455f809d045e 0x9b4031801302be 0x1b8c07681570232)) (q (w 0x38415c83cd04ba 0x1f54021873b0e52 0xd8402e8365002a 0x1ca407082110016) (w 0xf3400380011246 0x455180068003 0x1f7c13b88208003 0x29cc021c3b704ba)))))) (q (q (q (q (q (w 0xd3c3aa82fb05fa 0x1a029c3b7085e 0x152424c405980ca 0x87c2c682b509ce) (w 0x1a1434387ff0d62 0xd3c17d84b30572 0xedc3aa84550732 0x14c1c4406d885e)) (q (w 0x14259839900c2 0xd8402e8001000e 0x14e02c800b06ca 0xfc35282370211) (w 0x53c17d8a730692 0xae412e85e50942 0xa3c06780cd0732 0x160c0e987ad1276))) (q (q (w 0x2c1b280050002 0x1c00a873b00c2 0x184039403f80ba 0x17400380150e76) (w 0x1660058365007e 0x3fc022804d0301 0x1fac31580cd08aa 0x10bc036828f0eaa)) (q (w 0x141cc8059076e 0x1cec030800b06ca 0xfc02e8007002a 0xfe005836100a6) (w 0x9a022c293000d 0x5ec31e4027807e 0x10c15e86390d76 0x9740e8819b07de)))) (q (q (q (w 0xa3c06782b9076e 0x543ea89410e76 0x4d43ed879d000e 0x1f3400587c10f66) (w 0xfc000805d0b06 0x2c1b24027804e 0x41c48006807f 0xe2c04c89128087)) (q (w 0x21dc48a86cd0c96 0x18d4431847b0ff2 0x1094219842b0c5e 0x1415c828f106a) (w 0x24c009404d8966 0x2bb423d8373133e 0x1b245224053884a 0x3fc1a785070bb6))) (q (q (w 0x9740e884b3073a 0x6aa02cc0cd076e 0x19642ab856f05de 0x97437c8155094e) (w 0x2c414186e880c3 0x18402c83410642 0x117400a80ab00a6 0x174c0b783110966)) (q (w 0x128430180cf019a 0xae40ad85b9009a 0xedc12e81d1000a 0x1ba456d404d8526) (w 0xedc12e804d15ca 0x9c01f804300ca 0x5b201fc00700ba 0xb3c2d384c3034a))))) (q (q (q (q (w 0xa3c519837f11c2 0x278c43c842500ae 0x102c2dc825d0bca 0x543d6893b0e46) (w 0xfc0138001000e 0x2c1b2800500ba 0xb3c0d286f48087 0x15c1b98a3307c6)) (q (w 0x278c43c8029084a 0x5a42518835117e 0x1ebc38e840b0b72 0xa6002823f0572) (w 0x1b4c37a823b0fd1 0x128c08486930d16 0x20fc0b480ef0fbe 0x8fc1888357011e))) (q (q (w 0x117415c825d076e 0xa400280150e76 0xfc00583650086 0x1c02e8001004e) (w 0x59c091847c8003 0xc41c588788053 0xa4385895500d6 0x102c08a85b902de)) (q (w 0x43ea87c10e52 0x1c00a800b004e 0x145c196843c8003 0x5ac19f402786a2) (w 0x1d2a014c8530cc2 0xa201fc01306a2 0x97419b40298b6e 0x9a026c2b90087)))) (q (q (q (w 0x6142798493121e 0xd2c4f682ff049e 0xe2400380010b6e 0x155c01f4027800e) (w 0x14e2048816807f 0x400a87230f5a 0x10c41b54059800e 0x14c0a2405d922a)) (q (w 0x14e01380070002 0x44a3890d0325 0x1741f74061800e 0x1dcc15c80430c6a) (w 0xc4425b800500c2 0x1b8c07880ef0f5e 0x14c02c825d004e 0x1dca021c00b06ca))) (q (q (w 0xcc43178029009a 0x1b8c07780f10086 0x9c02c805304ba 0x2c1b28001000e) (w 0xa62058816804f 0x14c00080070e3a 0x9e005802706c2 0xf34000812f000d)) (q (w 0x9c022800b08ba 0xa240dc82488087 0xf9c44c879f0c76 0x128422a8a7308c6) (w 0xae43258a3d0c7a 0x10bc14780cd0ba6 0x10c2f28005107e 0x9c0f883b704ba))))))) (q (q (q (q (q (q (w 0x263a022c00b06ca 0xca433680230ae2 0xc3402284670726 0x7c4217828f0942) (w 0x97402185e5000a 0x2c1b28027076e 0xd9c53940458d36 0xa3c250804511b6)) (q (w 0x179400281f1085e 0x9c1db825d0086 0x1a1432f800b06ca 0x19dc4b086d4808b) (w 0xcac233802307ce 0x7c421783b7065e 0xcd40dd82488047 0x29cc23188090f3e))) (q (q (w 0x8c46d845508ae 0x1a1434d8a3d008a 0x130c325863d0cbe 0x42db852502f6) (w 0x3342e988e10572 0xa3c25086bb107e 0x179400281f1085e 0x9c1db825d0086)) (q (w 0x543e9800b06ca 0x143457c4023800e 0xc4425b89b30fd6 0x8c31e86850d5e) (w 0x128435d86bf02f6 0x10c2f282b9051e 0x14000852504ba 0xd940f8842f076e)))) (q (q (q (w 0x124a011c0270016 0x13cc00f801d0066 0x27b417f824f030a 0xd2c2e183cd05b2) (w 0x54000802306c2 0x760058027000e 0x400380290289 0x2c0118361003a)) (q (w 0xd4438182068003 0x10c42de40078782 0x760fc89f28017 0x7200fc9eb0185) (w 0x762dd83ed0742 0x8e30383170025 0x1fb2013c06f02e1 0x20ea014c00103ce))) (q (q (w 0x441540438002 0x4dc11382e8808b 0x57406f844f03ce 0x267401a404d8002) (w 0x77402686df09fa 0xa422781e702ae 0x20ec0008577121e 0xa600082990002)) (q (w 0x15844ce820504c1 0x8342b080e2806b 0x104400080eb03ce 0x1c14f404d88ba) (w 0x36c462844f01d6 0x88c0b840078002 0x166000839e80a7 0x1a02ec0290e59))))) (q (q (q (q (w 0x79c02e8001030e 0xa6a003c00100ba 0x1e00380618052 0xf0400383fb0419) (w 0x132003c00100ba 0x61c3f380070052 0x8ac3e740078002 0x18400087e7000e)) (q (w 0x1c2d8825e800f 0x1caa003c00100ba 0x2a2014c0011056 0x63c511404d8002) (w 0xc94254405d8002 0x1340b8806f00aa 0x37c125801101ea 0x156000890f02ae))) (q (q (w 0x7b439e851f1351 0x243c01183510556 0xb3400540238002 0x1504271858b0b12) (w 0x7542b783cf0412 0x14441b9837d132a 0x2bac53e805f0922 0x12f415280050aea)) (q (w 0x3dc1f940618002 0xd9447283c103ea 0x8f401840658002 0xb6a036c39b00d6) (w 0x154386406f8ffa 0x63c498405580da 0x1343d140718002 0x17c25e807116ca)))) (q (q (q (w 0x37c02a87d70906 0x15600083e502f2 0xc5c02fc99715d1 0xba40f681af0be6) (w 0x1340b8800113de 0x1c34031805d16ca 0x37c24a806d0062 0xe640ab85830b8a)) (q (w 0x8fc00383e502f2 0x143a038c0010fc6 0x1b0c00c87331136 0x10a433686690caa) (w 0x54c03c805b0862 0x8fc25c800500d6 0x122413340198732 0x6438680230a3a))) (q (q (w 0x55c03887d70906 0x5e402a85c50fc6 0x37c0038583079a 0x6600083e50fba) (w 0x1114118880d0069 0x1b7c000840701be 0x19400c8297006e 0x6600080df008a)) (q (w 0x19b4312857111d9 0xa1c0ca8ade8047 0x6439540358516 0xde2af827c8033) (w 0x15600080eb0409 0x640748a3900a5 0xf3447a83650002 0xe7c00c40538032)))))) (q (q (q (q (q (w 0x205c00c405b8002 0x132401b805480cb 0x26aa01bc0010032 0xdc130843d007e) (w 0x400c85b7121e 0xfe41d8722806f 0x1b04059821900bd 0x2740ac801505d2)) (q (w 0x17e188875c80ab 0x18c02e805502e1 0x1ca437c88f3009a 0x9b410880430026) (w 0xc4422e819b01d6 0x1cec02f80ed00da 0x6400a805b00ca 0x62032c00100a6))) (q (q (w 0xf9403283611546 0x6400a803f00a6 0xcc434c403f8002 0x15400940659376) (w 0x2c0328a7306a6 0x3ac487804d02e2 0x141c02e87df0baa 0x23cc4e7806300d2)) (q (w 0x3bc01b8923047e 0x17c37c80ed01e2 0xc4425b819b00da 0x1014392872306c2) (w 0x1c1e6803f0812 0x5402983e5000a 0x1e000805b0032 0x1a40e0802d0671)))) (q (q (q (w 0x299a005c65d0c2a 0x66035823d0c32 0xba403a897b086d 0xf7407d8223002e) (w 0x4146813102c6 0x4c1d2809e805b 0xf740f181170012 0x3e40b1813f024a)) (q (w 0x5c400083c9048a 0x39c0d880f7001e 0x1c34016818b031e 0x1f5c0cd84b70032) (w 0x1ed41508047085e 0xa422e8007018a 0x2639587c30002 0xe0c0c683431181))) (q (q (w 0x20541808171022e 0x157c2b0800f0b4e 0x2a5c10280c90ab6 0x1c07d822302ae) (w 0x1714000828d0f86 0x2da016c72b08ba 0x1c34180878700ea 0x38c2fe808b0ac2)) (q (w 0xb040c782cf05aa 0x3c0ee81710026 0x79c462822302ae 0x43e180fb051a) (w 0x40f386f6806f 0x12143ac83aa807f 0x94409581c905f2 0x4c21286c1031e))))) (q (q (q (q (w 0x292c03a82e902e2 0x88c07d800f03ba 0x54414681e7118a 0x2c0c38684e3007e) (w 0x22cc366883d036a 0x193c32888371016 0x15dc01b864b0c9a 0x8fc25c8399005a)) (q (w 0x1ed439587c30fc6 0x400380290012 0x98416a884a8013 0x2d94134811d040a) (w 0x5c55f801102e2 0x40ab828d0496 0x1a6c3ff8060801f 0x10bc0368a670fae))) (q (q (w 0x1c3da87dd03e2 0x3c386401187ca 0x1174014840d0022 0x241f280070e56) (w 0x19c0778808801f 0x17c1a7845708aa 0x10bc1db87550062 0x461cc84b903e2)) (q (w 0xb24229834304f5 0x5c00381ed04c2 0x1e438682130002 0x55c00887d70906) (w 0x1f8c022823f051a 0x2a2c0f8842f001e 0x1c3da87dd0e56 0x400483e508ba)))) (q (q (q (w 0x123c1ad848c8013 0xa60038894801f 0x1c05e402d8002 0x20ec39440378002) (w 0x241508037007f 0x20ec00440378002 0xe7c00440478002 0x18f4550404d8002)) (q (w 0xf4000800f01c6 0x13cc48b400f800e 0x10b412582290316 0x76c25b80190df2) (w 0x1c8c0cd8583000e 0x11c2db839f0002 0x401b8009002a 0x660008009007e))) (q (q (w 0xa600080290011 0x16c40b984250265 0x16439d823f0732 0x149400480150542) (w 0x19ca01bc0010032 0x9941dd81f70986 0xb4c01782210c52 0xb8c112896b0b0a)) (q (w 0x187c41b87ff0e36 0x1a6c34e84d30ca6 0xe6423689090d4a 0x42178659047e) (w 0x5401b804d0e76 0xa400c85250012 0xa840238112805f 0x17ca01bc0010012))))))))) (q (q (q (q (q (q (w 0xba4009855d1122 0x4e0808a35145e 0xda41f882950591 0x2d740408305016e) (w 0x4c1408171031e 0x414e8223000e 0xc2c509848e8027 0x1f4479818f0066)) (q (w 0x1174009806300a2 0x6da009c0010a4a 0xb3c0078ae90aae 0x5340c580c9035e) (w 0x40404b8a9713de 0x642928009002a 0x12a007c001085e 0x192c3648369068e))) (q (q (w 0x2d74040834d060a 0x3c1408171031e 0x160c0a8845d000e 0x541798223047e) (w 0x400c85250012 0x18cc0ba80d0801f 0x185c30a88370ffa 0x23cc0e1830f062a)) (q (w 0x40cd823f085e 0x4c2b4800e8067 0x1642c18151002a 0x1174004801901fa) (w 0x28d441782c4801f 0x2dc07283f68027 0xb54043801302e2 0x3c2b58567083e)))) (q (q (q (w 0x642928009002a 0x117411180fd02a2 0xd9401980630002 0x16411f819b0022) (w 0x11c3928723078a 0x2400a802f006e 0x1ed2004c0290032 0x322007c007005a)) (q (w 0x407140118002 0x66000812c8027 0x63a014c0010315 0x40f6402d8002) (w 0xce0008260805f 0x9f201bc00104f1 0x4150403d8002 0xe0008002807f))) (q (q (w 0x6a023c0010519 0x40eb401b8002 0x13600082048097 0x7a000c001002d) (w 0x12543e785c10802 0x3c0f883650552 0x1caa00bc03f0012 0x1c84540801f83c2)) (q (w 0xfc0048007002e 0x1f0407987e2802f 0x2400b87cd0e52 0x5e00781f1007e) (w 0xfe02280590e55 0x11600480430f9d 0x11c08c822f004d 0x14624a82ac804f))))) (q (q (q (q (w 0x14e0b2804316d5 0x2d9c026851708f1 0x3b44f680390066 0x102c25b85bb00be) (w 0x1ba01cc04700a6 0xe41b240538336 0xe601f804500a2 0x2401c801f0e41)) (q (w 0x175455d8ad4803f 0x2c1f48aa707a2 0x21dc2c987cb0cca 0x16ac3c682cf0d66) (w 0xf417c855708fe 0x66c4f682ff0096 0xc442e184c9076e 0x12dc02f80ef01e2))) (q (q (w 0x1c8400f871f0e56 0x1401f80390e4a 0x2e00b800f0012 0x2c39480430fc5) (w 0x1f1c00a87ce8017 0x72007c00b0012 0x2c02187d7097a 0x54395400f801e)) (q (w 0x3e005800f0e46 0x5e20085df015d 0x3c3ea80150fc5 0x1d4c02b400b8016) (w 0x172a007c5b907fe 0x9430081950786 0x1b1c17181b502aa 0x1432486150cba)))) (q (q (q (w 0x2c11f84b90012 0xbc009401d8576 0xb440a84470ac2 0x11c0b288fb02e2) (w 0x149420084950dda 0x7e00580090f9e 0x158c1d78019002d 0x86c02b83c708ee)) (q (w 0x2bc00684750172 0xda006c1650802 0x2bc241800d06de 0x149400f87d70802) (w 0xfc00487cf0016 0xc2006c72b0f86 0x94200bc06b073a 0x5c404e802d060a))) (q (q (w 0xba403a82330166 0x1c34000801b0246 0x8fc02f80ed002e 0x60b280470972) (w 0x256c17e821d0c75 0x4c3fe825b050a 0x2ad415782b3003a 0x7c41db800505be)) (q (w 0x1f7402384b9047e 0x1ac00387b50e56 0x3c4005839d007e 0xea009c00d01de) (w 0x245402440198972 0x40a00ec4b90c36 0x3b40098029005a 0x1f3c395801902ca)))))) (q (q (q (q (w 0x4e005803f0012 0x9ac17e897d0cd1 0x4c0fe80350fe6 0x1f741db8005156a) (w 0x1d1c343863f0032 0x7433e81f10de2 0x2c3da800d007e 0x7542574013800e)) (q (w 0x2841c2804f0a3a 0x6608c814d0082 0x6f42e682650aa9 0x843118023082e) (w 0x3b407a87f304d6 0xb3c16982d10032 0x1a1c39787470026 0x7431f86f10cfa))) (q (q (w 0x7c41db80050e1a 0x43eb848302ca 0x2c1f287dd008e 0x1ed4006803f0e56) (w 0x1600487cf000e 0x9c03a813d02e1 0x1400d8003157e 0x1f3c395804702ca)) (q (w 0x52401540038012 0x284019802f009a 0xdda002c483029a 0x1c3404e83a305d2) (w 0xb5400980110056 0xc0868005059e 0x11c0b280010fae 0xf940058525007e)))) (q (q (w 0x3400487cf0e56 0x2439080430003 0x72c292800e8007 0xe00080030016) (w 0xb3c03180530825 0xba404e8a930166 0x11ec0b0819b00ae 0x5c37c81610246)) (q (w 0xc4402f80ed047e 0x5bc0218723078a 0x241b083650b72 0x5401f800b0a4a) (w 0x30002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h92 h100 h111 h114 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596370 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1110 85),Z2256,Z3470⟩,⟨(R u78 Z284 78),(R Z1339 u122 122),(R Z2511 u50 50),Z3715⟩,⟨(R u79 Z556 79),(R u114 Z1755 114),Z2799,Z3904⟩,⟨(R Z908 u50 50),(R u101 Z1988 101),(R u121 Z3150 121),Z4046⟩⟩,⟨⟨Z35,(R u85 Z1167 85),(R u101 Z2320 101),Z3517⟩,⟨(R u79 Z343 79),(R u85 Z1475 85),Z2626,Z3762⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z1812 u100 100),(R u127 Z2852 127),(R Z3931 u12 12)⟩,⟨(R u27 Z956 27),Z2045,(R u127 Z3241 127),(R Z4097 u60 60)⟩⟩,⟨⟨Z87,Z1201,Z2366,Z3578⟩,⟨(R u1 Z415 1),Z1533,(R u114 Z2677 114),Z3823⟩,⟨(R u79 Z764 79),(R u37 Z1879 37),Z2908,Z3997⟩,⟨(R Z1013 u28 28),(R u121 Z2093 121),Z3304,Z4129⟩⟩,⟨⟨Z139,(R u57 Z1245 57),Z2439,Z3654⟩,⟨(R u78 Z498 78),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3861⟩,⟨(R u79 Z812 79),(R u101 Z1934 101),(R u121 Z2944 121),Z4021⟩,⟨(R u85 Z1064 85),(R Z2168 u122 122),Z3339,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1129,Z2265,Z3495⟩,⟨(R u78 Z288 78),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u114 Z2586 114),Z3722⟩,⟨(R u92 Z599 92),(R Z1760 u100 100),Z2813,Z3911⟩,⟨(R u114 Z925 114),(R Z2009 u111 111),(R (R Z3179 u58 58) u64 64),Z4082⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1171 85),Z2332,Z3525⟩,⟨Z376,(R u85 Z1490 85),(R Z2641 u123 123),Z3769⟩,⟨(R u78 Z703 78),(R u36 Z1819 36),Z2871,(R Z3936 u12 12)⟩,⟨Z972,Z2052,(R u127 (R Z3259 u123 123) 127),Z4114⟩⟩,⟨⟨(R u1 Z92 1),Z1215,(R u78 Z2370 78),Z3614⟩,⟨Z455,(R u78 Z1545 78),(R u114 Z2684 114),Z3827⟩,⟨(R (R u79 Z773 79) u111 111),(R u101 Z1891 101),(R u57 Z2923 57),Z4003⟩,⟨(R u92 Z1020 92),(R u121 Z2106 121),Z3318,Z4135⟩⟩,⟨⟨(R u36 Z157 36),(R u121 Z1271 121),(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨(R u78 Z503 78),(R u37 (R u1 Z1666 1) 37),Z2773,Z3873⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1938 101),(R u92 Z3097 92),Z4027⟩,⟨(R u21 Z1078 21),(R (R Z2191 u44 44) u59 59),Z3359,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1141 21),(R Z2274 u100 100),Z3505⟩,⟨(R Z296 u69 69),(R u92 Z1436 92),(R (R u114 Z2592 114) u122 122),Z3752⟩,⟨(R u92 Z607 92),(R u36 Z1773 36),(R u127 Z2837 127),(R Z3920 u12 12)⟩,⟨Z930,Z2019,(R (R Z3184 u58 58) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z64 65),Z1189,Z2343,Z3564⟩,⟨Z400,(R u32 Z1501 32),Z2647,Z3789⟩,⟨(R u78 Z719 78),(R u36 Z1830 36),Z2882,Z3982⟩,⟨(R Z986 u91 91),(R Z2062 u100 100),(R u127 Z3291 127),Z4119⟩⟩,⟨⟨(R u65 Z116 65),Z1224,(R u78 Z2375 78),Z3618⟩,⟨(R (R Z480 u12 12) u14 14),(R u32 (R u27 Z1554 27) 32),(R Z2698 u100 100),Z3831⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z4009⟩,⟨(R u92 Z1030 92),(R (R Z2138 u44 44) u58 58),Z3323,Z4139⟩⟩,⟨⟨Z173,Z1305,Z2473,Z3668⟩,⟨(R u27 Z532 27),(R u101 (R u65 Z1692 65) 101),(R u114 Z2791 114),Z3877⟩,⟨(R u85 (R u65 Z862 65) 85),Z1957,(R u57 Z3111 57),Z4032⟩,⟨(R u21 Z1085 21),(R (R Z2217 u111 111) u123 123),Z3399,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1156 85),Z2299,Z3510⟩,⟨Z333,(R (R u92 (R Z1443 u91 91) 92) u96 96),(R Z2615 u59 59),Z3758⟩,⟨Z613,Z1785,(R u127 Z2841 127),(R Z3926 u12 12)⟩,⟨(R u27 Z944 27),(R u36 Z2028 36),(R Z3207 u122 122),Z4092⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1196 32),Z2358,Z3570⟩,⟨Z404,(R u32 Z1513 32),(R u36 Z2666 36),Z3810⟩,⟨(R u79 Z751 79),(R (R u36 Z1842 36) u44 44),Z2887,Z3991⟩,⟨Z992,(R u57 Z2070 57),(R u127 Z3296 127),Z4124⟩⟩,⟨⟨(R u65 Z127 65),(R Z1234 u96 96),(R (R Z2406 u15 15) u63 63),Z3635⟩,⟨(R u78 Z492 78),(R u32 Z1608 32),(R u37 (R u21 Z2720 21) 37),Z3837⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1910 37),(R u121 Z2940 121),Z4013⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2143 u44 44) u58 58),Z3331,Z4152⟩⟩,⟨⟨Z181,(R (R Z1314 u28 28) u58 58),(R Z2484 u111 111),Z3708⟩,⟨(R u79 Z543 79),Z1712,Z2795,(R Z3895 u12 12)⟩,⟨Z883,(R u37 Z1972 37),(R u121 Z3137 121),Z4040⟩,⟨(R u85 Z1106 85),(R (R Z2222 u111 111) u123 123),Z3420,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1111 85),Z2259,Z3471⟩,⟨Z285,(R u27 Z1358 27),(R u121 (R u114 Z2516 114) 121),Z3716⟩,⟨(R u92 Z594 92),Z1756,Z2803,Z3907⟩,⟨Z921,(R u101 Z1996 101),Z3158,(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1168 85),(R Z2325 u111 111),Z3519⟩,⟨(R u79 Z344 79),(R u85 Z1481 85),Z2630,Z3763⟩,⟨(R u78 Z650 78),(R Z1813 u100 100),Z2855,(R Z3933 u12 12)⟩,⟨Z959,Z2046,(R u127 Z3246 127),(R Z4098 u60 60)⟩⟩,⟨⟨Z88,(R u32 Z1202 32),Z2367,Z3579⟩,⟨(R u65 Z434 65),(R u78 Z1536 78),Z2678,Z3824⟩,⟨(R u79 Z767 79),(R u37 (R Z1888 u5 5) 37),Z2909,Z3998⟩,⟨(R Z1014 u28 28),(R u121 Z2096 121),Z3307,(R Z4130 u60 60)⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1248 27) 57),Z2444,Z3656⟩,⟨Z500,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2753,Z3866⟩,⟨(R u78 Z814 78),(R u101 Z1935 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4023⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2169 u122 122),Z3341,(R Z4162 u60 60)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1130 21),Z2268,Z3496⟩,⟨(R u78 Z290 78),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R u114 Z2588 114) u122 122),Z3724⟩,⟨Z600,Z1765,Z2816,Z3914⟩,⟨(R u114 Z927 114),Z2011,(R (R Z3180 u58 58) u64 64),Z4083⟩⟩,⟨⟨(R u1 Z44 1),Z1180,Z2335,Z3545⟩,⟨Z378,(R u85 Z1493 85),(R Z2642 u123 123),Z3774⟩,⟨(R u78 Z704 78),(R u36 Z1821 36),Z2872,(R (R Z3937 u12 12) u60 60)⟩,⟨Z981,Z2053,(R u127 (R (R Z3260 u111 111) u123 123) 127),Z4115⟩⟩,⟨⟨(R u1 Z99 1),Z1218,(R u78 Z2371 78),Z3615⟩,⟨Z459,(R u78 Z1546 78),(R u114 Z2686 114),Z3828⟩,⟨(R (R u79 Z774 79) u111 111),(R u101 Z1894 101),(R u57 Z2924 57),Z4004⟩,⟨(R u92 Z1023 92),Z2112,Z3319,Z4136⟩⟩,⟨⟨(R u36 Z160 36),(R u121 Z1280 121),(R (R Z2460 u44 44) u64 64),Z3663⟩,⟨(R u78 Z504 78),(R u37 (R u1 Z1672 1) 37),(R Z2776 u50 50),Z3874⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1939 101),(R u92 Z3098 92),Z4028⟩,⟨(R u21 Z1080 21),(R (R Z2193 u44 44) u59 59),Z3372,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1142 21),Z2276,Z3506⟩,⟨Z300,(R u92 Z1440 92),(R (R u114 Z2593 114) u122 122),Z3753⟩,⟨(R u92 Z608 92),(R u36 Z1774 36),Z2838,(R Z3921 u12 12)⟩,⟨Z936,(R u36 Z2022 36),Z3198,Z4089⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1191 32),Z2346,Z3566⟩,⟨Z401,(R u32 Z1504 32),(R u36 Z2653 36),Z3791⟩,⟨(R u78 Z720 78),(R (R u36 Z1839 36) u44 44),(R Z2883 u64 64),Z3983⟩,⟨(R Z988 u91 91),(R Z2063 u100 100),(R u127 Z3292 127),Z4120⟩⟩,⟨⟨(R u65 Z117 65),Z1227,Z2376,Z3619⟩,⟨(R (R Z481 u12 12) u14 14),(R u32 (R u27 Z1558 27) 32),(R u37 (R u21 Z2710 21) 37),Z3832⟩,⟨(R u32 Z797 32),Z1905,(R u57 Z2928 57),Z4010⟩,⟨(R u92 Z1035 92),(R Z2139 u44 44),Z3325,Z4148⟩⟩,⟨⟨Z175,(R (R Z1310 u28 28) u58 58),Z2478,Z3670⟩,⟨(R (R Z534 u12 12) u15 15),(R u101 (R u65 Z1698 65) 101),(R u114 Z2792 114),Z3878⟩,⟨(R u85 (R u65 Z868 65) 85),Z1958,(R u57 Z3112 57),Z4036⟩,⟨(R u85 Z1103 85),(R (R Z2219 u111 111) u123 123),Z3412,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1157 85),(R u101 Z2307 101),Z3512⟩,⟨(R u79 Z334 79),(R (R u92 (R Z1445 u91 91) 92) u96 96),(R Z2616 u59 59),Z3759⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1808,Z2842,(R Z3927 u12 12)⟩,⟨(R u27 Z945 27),(R u36 Z2029 36),(R Z3209 u122 122),Z4093⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1197 32),(R u78 Z2359 78),Z3572⟩,⟨Z405,(R u32 Z1515 32),(R (R Z2669 u50 50) u60 60),Z3813⟩,⟨(R u79 Z756 79),(R (R u36 Z1843 36) u44 44),Z2893,Z3992⟩,⟨Z1005,(R u57 Z2074 57),(R u127 Z3298 127),Z4126⟩⟩,⟨⟨(R u65 Z128 65),Z1235,(R (R Z2408 u15 15) u63 63),Z3641⟩,⟨Z495,(R u32 Z1609 32),(R u101 (R u85 Z2736 85) 101),Z3839⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1911 37),(R u121 Z2941 121),Z4014⟩,⟨(R u85 Z1060 85),(R Z2164 u122 122),Z3333,Z4154⟩⟩,⟨⟨Z184,(R u92 Z1315 92),(R Z2485 u111 111),Z3710⟩,⟨(R u79 Z545 79),(R u36 Z1723 36),(R u114 Z2796 114),Z3898⟩,⟨Z894,Z1983,(R u121 Z3138 121),Z4041⟩,⟨(R u85 Z1107 85),Z2252,Z3424,(R u85 Z1107 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1112 85),Z2261,Z3488⟩,⟨Z286,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u114 Z2570 114),Z3718⟩,⟨Z595,(R u114 Z1757 114),Z2806,Z3908⟩,⟨(R u114 Z922 114),(R u101 Z1997 101),Z3167,Z4048⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1169 85),Z2329,Z3521⟩,⟨(R u79 Z346 79),(R u85 Z1484 85),Z2636,Z3764⟩,⟨(R u78 Z651 78),(R Z1814 u100 100),Z2859,(R Z3934 u12 12)⟩,⟨Z968,Z2047,(R u127 Z3252 127),Z4099⟩⟩,⟨⟨(R u1 Z90 1),Z1205,(R u78 Z2368 78),Z3589⟩,⟨(R u65 Z437 65),(R u78 Z1543 78),Z2680,Z3825⟩,⟨(R u79 Z771 79),(R u101 Z1889 101),Z2910,Z3999⟩,⟨(R Z1015 u28 28),(R u121 Z2100 121),(R Z3316 u96 96),Z4131⟩⟩,⟨⟨Z147,(R u57 (R u27 Z1251 27) 57),Z2450,Z3658⟩,⟨Z501,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2767,Z3867⟩,⟨(R u78 Z816 78),(R u101 Z1936 101),Z3095,Z4024⟩,⟨Z1076,Z2170,Z3351,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1131 21),(R Z2270 u100 100),Z3500⟩,⟨(R u78 Z291 78),(R u92 Z1434 92),(R (R u114 Z2589 114) u122 122),Z3735⟩,⟨(R u92 Z601 92),(R u36 Z1770 36),(R Z2830 u63 63),(R Z3915 u60 60)⟩,⟨(R u114 Z928 114),(R u36 Z2016 36),(R (R Z3181 u58 58) u64 64),Z4084⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2340,Z3547⟩,⟨Z379,Z1496,(R Z2644 u123 123),Z3784⟩,⟨(R u78 Z707 78),(R u36 Z1822 36),(R Z2880 u64 64),(R Z3938 u12 12)⟩,⟨(R Z983 u91 91),(R Z2058 u100 100),(R u127 (R (R Z3262 u111 111) u123 123) 127),Z4117⟩⟩,⟨⟨(R u1 Z102 1),Z1220,(R u78 Z2373 78),Z3616⟩,⟨Z469,(R Z1548 u96 96),(R u114 Z2688 114),Z3829⟩,⟨(R (R u79 Z775 79) u111 111),(R u101 Z1895 101),(R u57 Z2925 57),Z4007⟩,⟨(R u92 Z1024 92),Z2117,Z3321,Z4137⟩⟩,⟨⟨(R Z162 u12 12),(R Z1282 u91 91),(R (R Z2461 u44 44) u64 64),Z3665⟩,⟨Z512,(R u37 (R u1 Z1677 1) 37),(R Z2778 u50 50),Z3875⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1940 101),(R (R Z3099 u122 122) u123 123),Z4030⟩,⟨(R u21 Z1081 21),(R (R Z2194 u44 44) u59 59),Z3384,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1143 21),(R u37 Z2278 37),Z3508⟩,⟨(R (R Z326 u5 5) u15 15),(R (R u92 (R Z1441 u91 91) 92) u96 96),Z2594,Z3756⟩,⟨(R u92 Z610 92),(R u36 Z1775 36),Z2839,(R Z3922 u12 12)⟩,⟨(R u27 Z941 27),(R u36 Z2023 36),(R Z3205 u122 122),Z4090⟩⟩,⟨⟨(R u65 Z66 65),(R u32 Z1193 32),(R Z2354 u14 14),Z3568⟩,⟨Z402,Z1507,Z2654,Z3792⟩,⟨(R u78 Z721 78),(R (R u36 Z1840 36) u44 44),(R Z2884 u64 64),Z3984⟩,⟨Z989,Z2064,(R u127 Z3293 127),(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1230 u96 96),Z2383,Z3620⟩,⟨(R u78 Z486 78),(R u127 (R u79 Z1595 79) 127),(R u37 (R u21 Z2716 21) 37),Z3833⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4011 u60 60)⟩,⟨Z1038,(R (R Z2140 u44 44) u58 58),Z3327,Z4150⟩⟩,⟨⟨Z178,(R (R Z1311 u28 28) u58 58),(R Z2482 u111 111),Z3683⟩,⟨(R u79 Z539 79),(R u101 (R u65 Z1703 65) 101),Z2793,Z3879⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1960 37),(R Z3129 u63 63),Z4037⟩,⟨(R u85 Z1104 85),(R Z2220 u123 123),Z3415,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1158 85),(R u101 Z2310 101),Z3514⟩,⟨(R u79 Z335 79),(R u21 Z1456 21),(R Z2618 u59 59),Z3760⟩,⟨(R u79 (R u78 Z645 78) 79),Z1809,(R u127 Z2849 127),(R Z3929 u12 12)⟩,⟨Z946,(R u36 Z2030 36),(R Z3210 u122 122),Z4095⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1199 32),(R u78 Z2362 78),Z3574⟩,⟨(R u1 Z408 1),Z1518,(R u114 Z2674 114),Z3816⟩,⟨(R u79 Z761 79),(R (R u36 Z1844 36) u44 44),Z2906,Z3995⟩,⟨(R Z1010 u28 28),(R u57 Z2076 57),Z3301,Z4127⟩⟩,⟨⟨(R u65 Z129 65),(R u57 (R u27 Z1239 27) 57),Z2435,Z3652⟩,⟨(R u78 Z496 78),(R u32 Z1614 32),(R u101 (R u85 Z2742 85) 101),Z3841⟩,⟨(R u79 Z808 79),(R u101 Z1932 101),(R u121 Z2942 121),Z4017⟩,⟨(R u85 Z1061 85),(R Z2166 u122 122),Z3335,(R Z4156 u60 60)⟩⟩,⟨⟨(R Z191 u100 100),(R u92 Z1325 92),(R Z2486 u111 111),Z3712⟩,⟨Z547,(R u36 Z1727 36),(R u114 Z2797 114),Z3900⟩,⟨Z897,(R u101 Z1985 101),(R u127 (R u121 Z3143 121) 127),Z4043⟩,⟨(R u85 Z1108 85),Z2253,Z3427,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1128,Z2262,Z3491⟩,⟨(R u78 Z287 78),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u114 Z2579 114),Z3721⟩,⟨(R u92 Z597 92),(R u114 Z1758 114),Z2812,Z3909⟩,⟨(R u114 Z924 114),(R u101 Z2000 101),Z3178,Z4081⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1170 85),Z2330,Z3524⟩,⟨(R Z349 u69 69),(R u85 Z1487 85),Z2639,Z3767⟩,⟨(R u78 Z698 78),(R Z1815 u100 100),Z2862,(R Z3935 u12 12)⟩,⟨Z969,Z2051,(R u127 (R (R Z3258 u111 111) u123 123) 127),Z4100⟩⟩,⟨⟨(R u1 Z91 1),Z1214,Z2369,Z3613⟩,⟨(R u65 Z449 65),Z1544,Z2682,Z3826⟩,⟨(R (R u79 Z772 79) u111 111),(R u101 Z1890 101),Z2911,Z4000⟩,⟨(R u92 Z1017 92),(R u121 Z2102 121),Z3317,Z4134⟩⟩,⟨⟨(R u36 Z151 36),(R u121 Z1268 121),(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨(R u78 Z502 78),Z1659,Z2768,Z3868⟩,⟨(R u78 Z818 78),(R u101 Z1937 101),(R u92 Z3096 92),Z4025⟩,⟨(R u21 Z1077 21),Z2188,Z3352,(R Z4165 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),(R Z2271 u100 100),Z3501⟩,⟨(R u78 Z293 78),(R u92 Z1435 92),(R (R u114 Z2591 114) u122 122),Z3746⟩,⟨(R u92 Z603 92),(R u36 Z1771 36),(R Z2832 u63 63),Z3916⟩,⟨(R u114 Z929 114),(R u36 Z2017 36),(R Z3183 u58 58),Z4085⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1187 32),Z2341,Z3563⟩,⟨Z380,Z1500,(R Z2646 u123 123),Z3786⟩,⟨(R u78 Z718 78),(R u36 Z1824 36),(R Z2881 u64 64),Z3981⟩,⟨(R Z984 u91 91),(R Z2060 u100 100),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z4118⟩⟩,⟨⟨(R u65 Z115 65),Z1221,(R u78 Z2374 78),Z3617⟩,⟨Z479,Z1553,Z2691,Z3830⟩,⟨(R (R u79 Z776 79) u111 111),(R u101 Z1898 101),(R u57 Z2926 57),Z4008⟩,⟨(R u92 Z1029 92),Z2135,Z3322,(R Z4138 u60 60)⟩⟩,⟨⟨Z172,Z1288,Z2472,Z3666⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1678 1) 37),(R u114 Z2790 114),Z3876⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1941 101),Z3105,(R Z4031 u60 60)⟩,⟨(R u21 Z1083 21),(R (R Z2195 u44 44) u59 59),Z3397,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1144 21),(R u37 Z2290 37),Z3509⟩,⟨(R u79 Z331 79),(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2613,Z3757⟩,⟨(R u92 Z611 92),Z1782,(R u127 Z2840 127),(R Z3923 u12 12)⟩,⟨Z943,Z2025,(R Z3206 u122 122),Z4091⟩⟩,⟨⟨(R u65 Z67 65),Z1195,Z2356,Z3569⟩,⟨Z403,(R u32 Z1511 32),(R u36 Z2657 36),Z3800⟩,⟨(R u78 Z723 78),(R u36 Z1841 36),(R Z2885 u64 64),Z3989⟩,⟨Z990,(R u57 Z2067 57),(R u127 Z3295 127),Z4122⟩⟩,⟨⟨(R u65 Z126 65),(R Z1233 u96 96),Z2387,Z3632⟩,⟨(R u78 Z491 78),(R u127 (R u79 Z1599 79) 127),(R u37 (R u21 Z2719 21) 37),Z3835⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1908 37),(R u121 Z2939 121),(R Z4012 u60 60)⟩,⟨(R u21 Z1046 21),(R (R Z2141 u44 44) u58 58),Z3328,(R Z4151 u60 60)⟩⟩,⟨⟨Z179,(R (R Z1312 u28 28) u58 58),(R Z2483 u111 111),Z3707⟩,⟨Z542,(R u101 (R u65 Z1704 65) 101),Z2794,Z3881⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1969 37),(R u127 (R u121 Z3132 121) 127),Z4039⟩,⟨(R u85 Z1105 85),(R (R Z2221 u111 111) u123 123),Z3418,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1166 85),(R u101 Z2311 101),Z3515⟩,⟨Z336,Z1470,(R Z2619 u59 59),Z3761⟩,⟨(R u79 (R u78 Z647 78) 79),Z1811,(R u127 Z2850 127),(R Z3930 u12 12)⟩,⟨(R u27 Z954 27),Z2031,(R u127 Z3239 127),Z4096⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1200 32),(R u78 Z2365 78),Z3577⟩,⟨(R u1 Z411 1),(R u78 Z1532 78),(R u114 Z2675 114),Z3821⟩,⟨(R u79 Z762 79),(R u37 Z1875 37),Z2907,Z3996⟩,⟨(R Z1011 u28 28),(R u57 Z2080 57),Z3302,Z4128⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1242 57),Z2437,Z3653⟩,⟨(R u78 Z497 78),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨(R u79 Z810 79),(R u101 Z1933 101),(R u121 Z2943 121),Z4020⟩,⟨(R u85 Z1062 85),(R Z2167 u122 122),Z3337,(R Z4157 u60 60)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u92 Z1328 92),Z2488,Z3713⟩,⟨(R u79 Z551 79),(R Z1737 u50 50),(R u114 Z2798 114),Z3901⟩,⟨(R Z906 u50 50),(R u101 Z1987 101),(R u127 (R u121 Z3144 121) 127),Z4044⟩,⟨(R u85 Z1109 85),Z2255,Z3443,(R u85 Z1109 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

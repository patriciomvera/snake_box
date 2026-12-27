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
private def s2594765 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 14027432077) (lf 3285391) (lf 141838207991812)) (node (lf 10182981044251920580612) (lf 1810525) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1315075283132653572) (lf 132507191861423) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1387137825643986964) (lf 3309861) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 13355901063) (lf 6510223439) (lf 3539325) (lf 13355901063)) (node (lf 188423) (lf 14832804045) (lf 188423) (lf 188423)) (node (lf 10920940892388331929636) (lf 1007715) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8389107771) (lf 3506487) (lf 8389107771) (lf 8389107771))) (node (node (lf 92919001325701) (lf 132506252353681) (lf 92919001325701) (lf 92919001325701)) (node (lf 1532059) (lf 1013430876934635680) (lf 1532059) (lf 1532059)) (node (lf 12684992677) (lf 139104060407996) (lf 12684992677) (lf 12684992677)) (node (lf 1564859) (lf 3195211) (lf 1564859) (lf 1564859))) (node (node (lf 13892968591) (lf 1531274456545656852) (lf 13892968591) (lf 13892968591)) (node (lf 104463940632718) (lf 1941613) (lf 104463940632718) (lf 104463940632718)) (node (lf 3288670225) (lf 3449251) (lf 3288670225) (lf 3288670225)) (node (lf 116561924366468) (lf 3539287) (lf 116561924366468) (lf 116561924366468)))) (node (node (node (lf 4630585349) (lf 15906480269) (lf 3457393) (lf 4630585349)) (node (lf 12147957909) (lf 53332555767885) (lf 12147957909) (lf 12147957909)) (node (lf 11342749829) (lf 62129856946257) (lf 11342749829) (lf 11342749829)) (node (lf 170427658059798) (lf 3162411) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 2751537159) (lf 7583965261) (lf 1376296) (lf 2751537159)) (node (lf 1253401) (lf 6510338139) (lf 1253401) (lf 1253401)) (node (lf 15637749897) (lf 811059) (lf 15637749897) (lf 15637749897)) (node (lf 68723570810925) (lf 3408193) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 11611021453) (lf 1080987069898653840) (lf 11611021453) (lf 11611021453)) (node (lf 846764701211852940) (lf 15839592612) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8707709976289488437388) (lf 17248952545) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 4228259873) (lf 3342667) (lf 4228259873) (lf 4228259873))) (node (node (lf 7674638256168252850316) (lf 22952001618) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 6509830161) (lf 16980517101) (lf 6509830161) (lf 6509830161)) (node (lf 132503030849705) (lf 3178773) (lf 132503030849705) (lf 132503030849705)) (node (lf 180326886834184) (lf 3342687) (lf 180326886834184) (lf 180326886834184)))) (node (node (node (lf 11074183301) (lf 7449862223) (lf 3449251) (lf 11074183301)) (node (lf 14295670933) (lf 12839492372788973043788) (lf 14295670933) (lf 14295670933)) (node (lf 2751782919) (lf 13577312605488242360368) (lf 2751782919) (lf 2751782919)) (node (lf 1474728) (lf 3375413) (lf 1474728) (lf 1474728))) (node (node (lf 2751602697) (lf 7583965201) (lf 1966192) (lf 2751602697)) (node (lf 1261025489527685128) (lf 53332690051105) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12483674284) (lf 2072701) (lf 12483674284) (lf 12483674284)) (node (lf 12685058221) (lf 3547567) (lf 12685058221) (lf 12685058221))) (node (node (lf 13758734477) (lf 745555) (lf 13758734477) (lf 13758734477)) (node (lf 990895282853150860) (lf 196819964199010) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 11879702671) (lf 3187075) (lf 11879702671) (lf 11879702671)) (node (lf 175925887369248) (lf 3424597) (lf 175925887369248) (lf 175925887369248))) (node (node (lf 84672462880915) (lf 123709622493337) (lf 84672462880915) (lf 84672462880915)) (node (lf 1843361) (lf 16980484269) (lf 1843361) (lf 1843361)) (node (lf 132503030833297) (lf 3408153) (lf 132503030833297) (lf 132503030833297)) (node (lf 1695949) (lf 3473761) (lf 1695949) (lf 1695949)))) (node (node (node (lf 2617434119) (lf 14027448463) (lf 3416479) (lf 2617434119)) (node (lf 1677910023) (lf 139103322218709) (lf 1677910023) (lf 1677910023)) (node (lf 96218610196615) (lf 9445818464107210014896) (lf 96218610196615) (lf 96218610196615)) (node (lf 12685107355) (lf 3506485) (lf 12685107355) (lf 12685107355))) (node (node (lf 92918464454791) (lf 132505178595473) (lf 92918464454791) (lf 92918464454791)) (node (lf 14563877015) (lf 1585320401323032608) (lf 14563877015) (lf 14563877015)) (node (lf 7315267629) (lf 1711436585126035516) (lf 7315267629) (lf 7315267629)) (node (lf 1135011022429913260) (lf 3424585) (lf 1135011022429913260) (lf 1135011022429913260))) (node (node (lf 11745239183) (lf 1531274456545771588) (lf 11745239183) (lf 11745239183)) (node (lf 87971266216078) (lf 7584161833) (lf 87971266216078) (lf 87971266216078)) (node (lf 1450033) (lf 3293443) (lf 1450033) (lf 1450033)) (node (lf 1459212463857246212) (lf 3359063) (lf 1459212463857246212) (lf 1459212463857246212))) (node (node (lf 46730922074117) (lf 6376104027) (lf 46730922074117) (lf 46730922074117)) (node (lf 10805780625) (lf 7584211023) (lf 10805780625) (lf 10805780625)) (node (lf 417811) (lf 3522841) (lf 417811) (lf 417811)) (node (lf 7315497029) (lf 3359079) (lf 7315497029) (lf 7315497029))))) (node (node (node (node (lf 1106053) (lf 14832738501) (lf 3375473) (lf 1106053)) (node (lf 10268876947) (lf 53332555817045) (lf 10268876947) (lf 10268876947)) (node (lf 95119098552453) (lf 16040714415) (lf 95119098552453) (lf 95119098552453)) (node (lf 103366241058964) (lf 3326245) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 7305658333200028598407) (lf 7583965263) (lf 3383707) (lf 7305658333200028598407)) (node (lf 10268893331) (lf 16980353237) (lf 10268893331) (lf 10268893331)) (node (lf 10920940892388331929608) (lf 1007699) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 4094074925) (lf 3522871) (lf 4094074925) (lf 4094074925))) (node (node (lf 92919001391241) (lf 1080987069898670284) (lf 92919001391241) (lf 92919001391241)) (node (lf 1794203) (lf 1153045214430691488) (lf 1794203) (lf 1794203)) (node (lf 12684992653) (lf 17181819070) (lf 12684992653) (lf 12684992653)) (node (lf 1564847) (lf 3244363) (lf 1564847) (lf 1564847))) (node (node (lf 79724190736521) (lf 120960776315028) (lf 79724190736521) (lf 79724190736521)) (node (lf 1318945) (lf 68727060930637) (lf 1318945) (lf 1318945)) (node (lf 7583703081) (lf 3514795) (lf 7583703081) (lf 7583703081)) (node (lf 1687751) (lf 3277149) (lf 1687751) (lf 1687751)))) (node (node (node (lf 2483200005) (lf 8707854109071898083468) (lf 3482023) (lf 2483200005)) (node (lf 14295441557) (lf 68725987057749) (lf 14295441557) (lf 14295441557)) (node (lf 12148121765) (lf 62129722499121) (lf 12148121765) (lf 12148121765)) (node (lf 170428463366166) (lf 3244331) (lf 170428463366166) (lf 170428463366166))) (node (node (lf 1677795333) (lf 62128917192781) (lf 1474612) (lf 1677795333)) (node (lf 18143619751945) (lf 6510338127) (lf 18143619751945) (lf 18143619751945)) (node (lf 8560081976655523119240) (lf 679987) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12685107381) (lf 3440961) (lf 12685107381) (lf 12685107381))) (node (node (lf 13758505101) (lf 696403) (lf 13758505101) (lf 13758505101)) (node (lf 990879889287708812) (lf 15570862244) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 3154436111) (lf 141304224686305) (lf 3154436111) (lf 3154436111)) (node (lf 175926021685296) (lf 3440975) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 7674638256168252850312) (lf 188022797254678) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1297089471455625232) (lf 16175177933) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 132503030849681) (lf 3227925) (lf 132503030849681) (lf 132503030849681)) (node (lf 180326886932488) (lf 3375457) (lf 180326886932488) (lf 180326886932488)))) (node (node (node (lf 7231862348606289805445) (lf 12322920488879407095822) (lf 3187075) (lf 7231862348606289805445)) (node (lf 1237015) (lf 15101305051) (lf 1237015) (lf 1237015)) (node (lf 335911) (lf 13577312604388730732592) (lf 335911) (lf 335911)) (node (lf 1474712) (lf 3391797) (lf 1474712) (lf 1474712))) (node (node (lf 2751668233) (lf 62128917192721) (lf 2064508) (lf 2751668233)) (node (lf 1261025489527668744) (lf 1585320401457348688) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1417261) (lf 1711436586065690716) (lf 1417261) (lf 1417261)) (node (lf 139100905971885) (lf 3227973) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 918828891648401540) (lf 679955) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10403111055) (lf 196819561496614) (lf 10403111055) (lf 10403111055)) (node (lf 16040468655) (lf 3195139) (lf 16040468655) (lf 16040468655)) (node (lf 1613893) (lf 3473749) (lf 1613893) (lf 1613893))) (node (node (lf 1220629) (lf 15034163412) (lf 1220629) (lf 1220629)) (node (lf 10805780625) (lf 15906480301) (lf 10805780625) (lf 10805780625)) (node (lf 132503030800529) (lf 3424537) (lf 132503030800529) (lf 132503030800529)) (node (lf 14631420108) (lf 3490145) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 10134610055) (lf 16040714383) (lf 3441021) (lf 10134610055)) (node (lf 1677910023) (lf 15101305045) (lf 1677910023) (lf 1677910023)) (node (lf 11678318759) (lf 9445818464107209818288) (lf 11678318759) (lf 11678318759)) (node (lf 104466222637210) (lf 3522869) (lf 104466222637210) (lf 104466222637210))) (node (node (lf 92919001325703) (lf 132506252353741) (lf 92919001325703) (lf 92919001325703)) (node (lf 14563877013) (lf 123709890961617) (lf 14563877013) (lf 14563877013)) (node (lf 4094009381) (lf 140754468831452) (lf 4094009381) (lf 4094009381)) (node (lf 1564735) (lf 3457353) (lf 1564735) (lf 1564735))) (node (node (lf 13892722831) (lf 12544200348022960848916) (lf 13892722831) (lf 13892722831)) (node (lf 104464343318678) (lf 860201) (lf 104464343318678) (lf 104464343318678)) (node (lf 7583703087) (lf 3326211) (lf 7583703087) (lf 7583703087)) (node (lf 117111747289221) (lf 3408215) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 46732801155093) (lf 8255168603) (lf 46732801155093) (lf 46732801155093)) (node (lf 15100813465) (lf 62129856700463) (lf 15100813465) (lf 15100813465)) (node (lf 1482805) (lf 3244321) (lf 1482805) (lf 1482805)) (node (lf 14027432133) (lf 3457383) (lf 14027432133) (lf 14027432133))))) (node (node (node (node (lf 9798992004) (lf 13758931085) (lf 3408241) (lf 9798992004)) (node (lf 12147925139) (lf 68725987057755) (lf 12147925139) (lf 12147925139)) (node (lf 11611218085) (lf 131957436039342) (lf 11611218085) (lf 11611218085)) (node (lf 170428463464486) (lf 3457321) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 1122313) (lf 62128917192783) (lf 1179664) (lf 1122313)) (node (lf 10268893319) (lf 16980353229) (lf 10268893319) (lf 10268893319)) (node (lf 11342749833) (lf 1007667) (lf 11342749833) (lf 11342749833)) (node (lf 8389107765) (lf 3350935) (lf 8389107765) (lf 8389107765))) (node (node (lf 9731940485) (lf 1080978823360118928) (lf 9731940485) (lf 9731940485)) (node (lf 10805797013) (lf 1153045214430625952) (lf 10805797013) (lf 10805797013)) (node (lf 15906349229) (lf 17249050865) (lf 15906349229) (lf 15906349229)) (node (lf 4228358193) (lf 3260747) (lf 4228358193) (lf 4228358193))) (node (node (lf 6493974569610265067656) (lf 118761551593620) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 2214797329) (lf 68727060930605) (lf 2214797329) (lf 2214797329)) (node (lf 7583703057) (lf 3547567) (lf 7583703057) (lf 7583703057)) (node (lf 1630342) (lf 3211615) (lf 1630342) (lf 1630342)))) (node (node (node (lf 13221568645) (lf 1695823) (lf 3506545) (lf 13221568645)) (node (lf 117110136316053) (lf 68725987057741) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148056197) (lf 13577312605488510992464) (lf 12148056197) (lf 12148056197)) (node (lf 1396149972701069334) (lf 3309867) (lf 1396149972701069334) (lf 1396149972701069334))) (node (node (lf 2751537157) (lf 7584096337) (lf 1736788) (lf 2751537157)) (node (lf 1261025489527685140) (lf 1576312652513886286) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 163831125229612) (lf 8389615707) (lf 163831125229612) (lf 163831125229612)) (node (lf 139100906021045) (lf 3506497) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11610988677) (lf 6107603027) (lf 11610988677) (lf 11610988677)) (node (lf 990895282853200020) (lf 15839297700) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4228243471) (lf 141304157569248) (lf 4228243471) (lf 4228243471)) (node (lf 175926021685280) (lf 3375445) (lf 175926021685280) (lf 175926021685280))) (node (node (lf 7674638256168252833928) (lf 22951903254) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1319065) (lf 16175177901) (lf 1319065) (lf 1319065)) (node (lf 97318390276241) (lf 3293461) (lf 97318390276241) (lf 97318390276241)) (node (lf 1477237857751433224) (lf 3408225) (lf 1477237857751433224) (lf 1477237857751433224)))) (node (node (node (lf 1105927) (lf 14027448519) (lf 3219847) (lf 1105927)) (node (lf 1677910035) (lf 14832853205) (lf 1677910035) (lf 1677910035)) (node (lf 385063) (lf 141303419347153) (lf 385063) (lf 385063)) (node (lf 1376408) (lf 3424565) (lf 1376408) (lf 1376408))) (node (node (lf 79790579942186610048679940) (lf 132506252353743) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 119307280507029) (lf 1585320401457348640) (lf 119307280507029) (lf 119307280507029)) (node (lf 3288703013) (lf 1711436586065690684) (lf 3288703013) (lf 3288703013)) (node (lf 16980091061) (lf 3375433) (lf 16980091061) (lf 16980091061))) (node (node (lf 9731956871) (lf 1744981) (lf 9731956871) (lf 9731956871)) (node (lf 12819030159) (lf 196819964198950) (lf 12819030159) (lf 12819030159)) (node (lf 12819226767) (lf 3227907) (lf 12819226767) (lf 12819226767)) (node (lf 5704884293) (lf 3490133) (lf 5704884293) (lf 5704884293))) (node (node (lf 46730922074131) (lf 14564360344) (lf 46730922074131) (lf 46730922074131)) (node (lf 15100813465) (lf 1135039063399170220) (lf 15100813465) (lf 15100813465)) (node (lf 434227) (lf 3473689) (lf 434227) (lf 434227)) (node (lf 1679437) (lf 3514795) (lf 1679437) (lf 1679437)))) (node (node (node (lf 11208351879) (lf 1071971074416623758) (lf 3473789) (lf 11208351879)) (node (lf 204823) (lf 15101305037) (lf 204823) (lf 204823)) (node (lf 11678310534) (lf 9445818464106941382832) (lf 11678310534) (lf 11678310534)) (node (lf 1548349) (lf 3359031) (lf 1548349) (lf 1548349))) (node (node (lf 84122371432581) (lf 123709085556881) (lf 84122371432581) (lf 84122371432581)) (node (lf 7969714099905612644488) (lf 141302345474265) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7315234853) (lf 140754468831420) (lf 7315234853) (lf 7315234853)) (node (lf 516155) (lf 3490121) (lf 516155) (lf 516155))) (node (node (lf 11745222791) (lf 1531274456545771540) (lf 11745222791) (lf 11745222791)) (node (lf 104464343318670) (lf 7584161833) (lf 104464343318670) (lf 104464343318670)) (node (lf 3288702993) (lf 3350935) (lf 3288702993) (lf 3288702993)) (node (lf 13758931077) (lf 3473751) (lf 13758931077) (lf 13758931077))) (node (node (lf 46732801122309) (lf 14832853147) (lf 46732801122309) (lf 46732801122309)) (node (lf 15100813457) (lf 16175194319) (lf 15100813457) (lf 15100813457)) (node (lf 1387141674136125476) (lf 3178789) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 14832771277) (lf 3506535) (lf 14832771277) (lf 14832771277))))) (node (node (node (node (lf 1089541) (lf 14832738445) (lf 3441009) (lf 1089541)) (node (lf 10268876933) (lf 68725718605909) (lf 10268876933) (lf 10268876933)) (node (lf 12148088997) (lf 1974385) (lf 12148088997) (lf 12148088997)) (node (lf 170428463464470) (lf 3506473) (lf 170428463464470) (lf 170428463464470))) (node (node (lf 1677795335) (lf 6510223437) (lf 1245208) (lf 1677795335)) (node (lf 83573018345606) (lf 9298167940976811344076) (lf 83573018345606) (lf 83573018345606)) (node (lf 15637815465) (lf 811091) (lf 15637815465) (lf 15637815465)) (node (lf 8389107757) (lf 3375425) (lf 8389107757) (lf 8389107757))) (node (node (lf 95117487743109) (lf 1080987069898670224) (lf 95117487743109) (lf 95117487743109)) (node (lf 14832328845) (lf 1153045214162190496) (lf 14832328845) (lf 14832328845)) (node (lf 15906218125) (lf 17249050849) (lf 15906218125) (lf 15906218125)) (node (lf 4228358177) (lf 3293515) (lf 4228358177) (lf 4228358177))) (node (node (lf 7674566190327676371080) (lf 120960574849172) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 6509830169) (lf 68726792233005) (lf 6509830169) (lf 6509830169)) (node (lf 97318524493969) (lf 3211529) (lf 97318524493969) (lf 97318524493969)) (node (lf 180326886932548) (lf 3318163) (lf 180326886932548) (lf 180326886932548)))) (node (node (node (lf 13221601413) (lf 6376005711) (lf 3252619) (lf 13221601413)) (node (lf 14295408773) (lf 68725718556749) (lf 14295408773) (lf 14295408773)) (node (lf 1368103) (lf 13577312605488510795824) (lf 1368103) (lf 1368103)) (node (lf 12148088985) (lf 3326251) (lf 12148088985) (lf 12148088985))) (node (node (lf 1677860873) (lf 6510223377) (lf 1835104) (lf 1677860873)) (node (lf 1261021641035644936) (lf 1843297) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1433773) (lf 8389615675) (lf 1433773) (lf 1433773)) (node (lf 16980091067) (lf 3522881) (lf 16980091067) (lf 16980091067))) (node (node (lf 13758472325) (lf 5704933395) (lf 13758472325) (lf 13758472325)) (node (lf 990895282853200012) (lf 129757942939812) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12819243183) (lf 3162371) (lf 12819243183) (lf 12819243183)) (node (lf 175926021586976) (lf 3391829) (lf 175926021586976) (lf 175926021586976))) (node (node (lf 10403111059) (lf 22952001558) (lf 10403111059) (lf 10403111059)) (node (lf 1319057) (lf 16980484301) (lf 1319057) (lf 1319057)) (node (lf 132503030833321) (lf 3375385) (lf 132503030833321) (lf 132503030833321)) (node (lf 181425459019852) (lf 3440993) (lf 181425459019852) (lf 181425459019852)))) (node (node (node (lf 2617319431) (lf 16040730831) (lf 3391869) (lf 2617319431)) (node (lf 1677910035) (lf 16980353243) (lf 1677910035) (lf 1677910035)) (node (lf 319495) (lf 141303419117745) (lf 319495) (lf 319495)) (node (lf 12819341499) (lf 3473717) (lf 12819341499) (lf 12819341499))) (node (node (lf 84122371432583) (lf 123709085573265) (lf 84122371432583) (lf 84122371432583)) (node (lf 119307280507017) (lf 1585320401457250336) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094042157) (lf 1711436586065559612) (lf 4094042157) (lf 4094042157)) (node (lf 16980091053) (lf 3408201) (lf 16980091053) (lf 16980091053))) (node (node (lf 113809185431687) (lf 51132995510293) (lf 113809185431687) (lf 113809185431687)) (node (lf 855771900466610318) (lf 925801) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 16040452239) (lf 3252619) (lf 16040452239) (lf 16040452239)) (node (lf 5704818693) (lf 3539285) (lf 5704818693) (lf 5704818693))) (node (node (lf 46732801122323) (lf 15034163352) (lf 46732801122323) (lf 46732801122323)) (node (lf 15100813457) (lf 1957999) (lf 15100813457) (lf 15100813457)) (node (lf 483379) (lf 3490073) (lf 483379) (lf 483379)) (node (lf 6241755205) (lf 3539297) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 11208417415) (lf 1712209) (lf 3506557) (lf 11208417415)) (node (lf 188435) (lf 16980386013) (lf 188435) (lf 188435)) (node (lf 1384489) (lf 9445818463007429755056) (lf 1384489) (lf 1384489)) (node (lf 4094124085) (lf 3408183) (lf 4094124085) (lf 4094124085))) (node (node (lf 92918464454789) (lf 132505178579089) (lf 92918464454789) (lf 92918464454789)) (node (lf 1269907) (lf 141302345441489) (lf 1269907) (lf 1269907)) (node (lf 7315365933) (lf 140754468700348) (lf 7315365933) (lf 7315365933)) (node (lf 516143) (lf 3539273) (lf 516143) (lf 516143))) (node (node (lf 13892706439) (lf 1531270608053633044) (lf 13892706439) (lf 13892706439)) (node (lf 104464343285902) (lf 16175145129) (lf 104464343285902) (lf 104464343285902)) (node (lf 7583703085) (lf 3416479) (lf 7583703085) (lf 7583703085)) (node (lf 14295801989) (lf 3490135) (lf 14295801989) (lf 14295801989))) (node (node (lf 10182836929063844724740) (lf 14765744282) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1351717) (lf 16175194287) (lf 1351717) (lf 1351717)) (node (lf 1387141674136125460) (lf 3227941) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 15906513101) (lf 3539303) (lf 15906513101) (lf 15906513101))))))
set_option maxRecDepth 65536 in
private def p2594765 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0221ac2ab04d1 0x10e60ce84378546 0x10ee1b9841107dd 0x87221ec24b04d5) (w 0x53c0a980df0042 0x5d403d817e8043 0x54e21183d8829f 0x108c1ce443f876a)) (q (w 0x2b40c3836f073b 0x105a220c07b02ea 0x11161f684438832 0xcea223c09d0159) (w 0x54c1b7444985d2 0xbc058826b0897 0x113e125825c889b 0x114605f80850191))) (q (q (w 0xf32229c08d04c5 0xea222ac3d90846 0x108c1f544578832 0x63e0c7842888b3) (w 0xf7222dc4110729 0xf3a22ec3fb0816 0x11641ec445f8832 0xfce1fa83f287b3)) (q (w 0xe4a22cc2b7075a 0x63c215446188ae 0x96e125825a831f 0xe9a231c347067d) (w 0x3b406b4465873a 0x5340a5818481af 0x36607680d88297 0x53614082e10681)))) (q (q (q (w 0x7bc1c683e7078d 0xd741c74467825a 0x6d419f438f825a 0x11ae07680bc88d3) (w 0xe62236c4190725 0xf52237c3d507ea 0x11bc12f447187ea 0xfe621183f888e7)) (q (w 0xb1a1c6c38d0259 0xa7c234442381ea 0x119623281cc88d3 0x105a230c46102fd) (w 0x10441dc445788ae 0x7ac1f7c3ef0773 0xe2c207835488eb 0x6cc09844778002))) (q (q (w 0x5d40be41ad835a 0xf3c20c83b68367 0x9fa20cc1e7076f 0x5d40c2427f8186) (w 0x6bc0db8130830b 0xd6e1ae835a88f3 0xe841aec3f507bd 0x111622282b888f7)) (q (w 0xae223ec24b04d1 0x11ec0c4447f845a 0xef61fa83bc8903 0x48e09181eb070e) (w 0xe1e0b182dd045a 0x9721bcc36506f1 0x106c1ea83370646 0xe541cc836106c6))))) (q (q (q (q (w 0xa2c0d2814f06c7 0xd54000439580f6 0xf4412e435586ae 0x5fc20d832b06c2) (w 0xb3a1abc363066e 0xd5a07fc2e101fe 0x30406d4361834a 0xf560ce833687a3)) (q (w 0xe8a1b0c07b06c1 0xd941cd43a386ca 0xe6e23b812c86cb 0x5fa20dc2e10665) (w 0x1ec23bc32506c6 0x4b21b0c361034a 0xf0c0f7438b8716 0x6c40d581308787))) (q (q (w 0x115e22b83388357 0x105c12c8323066d 0x10221e7c35f079e 0xc4c1f884098816) (w 0x102c1dd44838572 0x121602280d08777 0x97a243c3ab039d 0x117c1b8448983a6)) (q (w 0xd441a780008917 0xd462058384869f 0x274223844b04d9 0x120413643858496) (w 0x97424580ac8903 0x12360e982588917 0xeac1b9c41106e5 0x112c0584411815a)))) (q (q (q (w 0x1246195826c891f 0xcda0c2c4650309 0xe4c20b817f064a 0x6940c2435f86be) (w 0x9bc1ec82b6830b 0x1c605f80708727 0x37a20bc22d0725 0xf64159446581da)) (q (w 0x6660cc81b88927 0x6360c6847b04d9 0xb420dcc41103a1 0x7aa208c26d064e) (w 0x164035447b8462 0x125e02480d0892b 0x97224cc3b703d9 0x9b224dc43d08aa))) (q (q (w 0x127e16a849d88ba 0x92c227845504d9 0xfd41fe82d2889f 0x9b40c683df0652) (w 0xf7e20583fa831b 0x3320cdc0c10335 0xba419e43fb8182 0xd6e1ad800087fb)) (q (w 0x98a1d7c3b1075d 0x92c24d42998532 0x860a880208763 0x20a8c3590001) (w 0xe24096400186a6 0xd4e1e081ee825b 0x7ba1acc3c503dd 0xf240f74389878e)))))) (q (q (q (q (q (w 0x84e1e5821283df 0x4b21bbc3f506ed 0x1054000412d8826 0xd4e20a83528003) (w 0xdfa1b5c40f06d5 0x103c1d9437f881e 0xd6620083588767 0x5421b6c3e706d9)) (q (w 0xf9c1c4415187ce 0xe0e1d283828713 0xd5a1d2c3a3030d 0x2541aa435788ee) (w 0x89411581ee8783 0xae40a68312878b 0xe6e0bb839a878f 0x61a1e4c0730305))) (q (q (w 0x25604a83cb82f2 0xb4a1f3c05501bd 0x24413143f58226 0x622205c2a30803) (w 0x8ac15c41118222 0x26604c83c08457 0xcda1e0c28b0571 0x4dc19c432f865e)) (q (w 0xcbe0d0832e826f 0x1a209bc139026d 0x7b2207c05b0472 0xae20f6c2b707de) (w 0xa5c0f943ef88ea 0xe8c1ff4413854a 0x85610a8242882b 0x7b222ac28b0569)))) (q (q (q (w 0x10ec15b41ed845e 0xe740c3443b8166 0x115c0e84475874e 0x121a22bc1a705ca) (w 0x12c068437386e6 0x121e02a806488ef 0xb3a19ac1a50669 0xf64135449b85c2)) (q (w 0xbc419e42b5856a 0x5941198482867b 0x128617c82d087b3 0x1b2222c4450671) (w 0x117416944a38092 0x54c1fc841088bb 0xaa412882b487f3 0x4dc0e84251850a))) (q (q (w 0xe6a142c1a7026f 0x62c0c38095022a 0xe6e04e826c812b 0x5fa208c0e70159) (w 0xbfc1a1446f88de 0xd0c0ab80de85ff 0x114e1388452894b 0xb12253c3d50305)) (q (w 0x4340c142418482 0x12ae03080de8953 0xd021d2c3a507c1 0x11d40e644ad85de) (w 0xb22258c1a5095f 0x10fc1cd44b385d2 0x12de07882c2896b 0xbd225cc02f0161))))) (q (q (q (q (w 0x11bc12f42f5828e 0x85e10b834288df 0x12ee14e80f10581 0x12f60b282310621) (w 0x1b225fc3b90755 0xff211fc23f0096 0xc0418c44c1836a 0xc6617e831c8603)) (q (w 0xc7617483450675 0x66a261c1a50399 0x66e09881ab0382 0x12820b8c17102d6) (w 0x1f41ad44a185ae 0xa2c1e744c580ee 0x65e0cb8130898f 0x402235c0a508d5))) (q (q (w 0x5441bf80a10222 0xce2088c38d0716 0x86c182413d827a 0x4f40be415782ae) (w 0x4f6221846d0352 0x6a60dd82f70685 0x1122264c22f0571 0xa24115434b8696)) (q (w 0x82610482f48997 0x115a17ac3450981 0x7c4123445782be 0xa240f741f18492) (w 0x126412c42478506 0x9061a482408493 0x10f224cc2750585 0xab2225c0ad0896)))) (q (q (q (w 0x1fa1a9c35307ca 0x7aa03fc34f06d2 0xb121f2c47d041e 0x72a260c23b053a) (w 0x50c0cb447588ea 0x36406580cd02aa 0x21c002414381b6 0xd641f141558106)) (q (w 0x4040a88380832f 0xf8e04e844a86b3 0x79a266c35b03dd 0x51406844cf8442) (w 0x2c1ac4147828e 0xf0a1acc17d02fe 0x1332268c2ab0552 0xb9423344d383aa))) (q (q (w 0xb4619482d089ab 0x119226bc09f04d5 0x73a00ec01f003a 0x54c136401f81ce) (w 0xcb413c833288cb 0x25c04d835a84f3 0x69c0af81ca8667 0xc4409c830c89b3)) (q (w 0xc3610781e68273 0x442235c03708d5 0x2841aa4111837e 0x13760de838a89b7) (w 0x6fc0e384cb08cd 0x3600681e089bf 0xc42270c07d06a9 0x9b2107c211041e))))))) (q (q (q (q (q (q (w 0x85c12243118496 0x1396078849889c7 0x1262273c34708d1 0x3f412044e98692) (w 0x13ae02a80228483 0x13b614782870785 0xf140f781f90625 0xf160ce83c683f3)) (q (w 0xc4a1e3c09f0795 0x6fc1c643cb82c6 0x13c605581ea89df 0xbfa279c13d06b1) (w 0x70c09842ff8386 0x13de022801289eb 0x5f227cc1a50671 0x4d40e544fb864a))) (q (q (w 0xe3209ac17d06b2 0xcda27ec19f0346 0x55c06f44fb89f6 0x13fe09881c10686) (w 0x13fa252c1c30949 0x3d425281ad067a 0x129427f41ad868e 0x1406050826c89ff)) (q (w 0x192281c479067d 0x344069847902ce 0x192069c0450196 0xd1c281450580b2) (w 0x5a40b781308a07 0x124060813082d3 0x33623c80d1019a 0x97a283c37d0201)))) (q (q (q (w 0x16406b44198832 0x46402e802281af 0x142605f81428233 0x4a272c34909c9) (w 0xfec098450b809e 0x28c28443fb88f2 0x134e0eb84d28a13 0xd6e03a807906b5)) (q (w 0x13b2286c2350589 0x96403b807d06aa 0x294002450f84be 0xa4c0f940a38146) (w 0xb1c16184c1046a 0x7ca163c349014b 0xb1a288c237047a 0x3a4264451381fa))) (q (q (w 0x117622e839a8993 0xc461d0835d0621 0x145617482df0591 0xaa428bc09f09a5) (w 0x9a421a826d03ce 0x7ba21ac24b0a02 0xa1c111802706b6 0x9640f381e9051e)) (q (w 0x136408b809486b7 0x111a0c6c09d031a 0x8941c9444786e6 0xa2c24545198556) (w 0x147605f80dc8a37 0x7ca26ac2e309a9 0x123a28fc293053a 0xc32247c501004e))))) (q (q (q (q (w 0x92c1a9830d896a 0xa1c1478427096b 0x148e13f81f28a43 0x4aa290c2570a41) (w 0xc5c11d82cf001a 0xb7c24c82c1062a 0x38c1c2400d84ea 0x109c0838255001a)) (q (w 0xebc0c6400d8502 0x12d40eb839b07c2 0xa1c14784270496 0x62c087800d0862) (w 0x109c04e85210622 0x95c186400d885e 0x102410781c9015a 0x10c41f083dd06f2))) (q (q (w 0xd4c07884e90736 0x2741258255001a 0xa3c140842f084e 0x394226400d850e) (w 0x109c13a8513084a 0x92c12b835a815b 0x2bc015818c8317 0x2be04e824b0316)) (q (w 0x74c18982e10599 0x62c1f1825f0392 0x2bc07882c1043e 0xa04125825504ea) (w 0xf841bc83a3075e 0x10241dd83db08be 0x109c04e843d07ba 0xa0400684e50862)))) (q (q (q (w 0x36217810704aa 0x95413a80f1058d 0x8dc11e8522815f 0x10bc072818b884a) (w 0x9c1d18094831b 0x1e412c824907ae 0x5941b980b0812b 0x6340c581c9805e)) (q (w 0x10bc04e80f10582 0x9ec1ea418b8862 0x8a420f83530792 0x2ac12c824908e2) (w 0x4a4093806a8157 0x2ac0e982cb024f 0x394212823700b6 0x3c41068431020e))) (q (q (w 0xc2c13c40ab885e 0xebc20f8353039e 0x2541eb84710452 0xb2a04ac45704b2) (w 0x49c04a823b83a6 0x724212823700b6 0x10bc08380f10156 0xa740f9820d0862)) (q (w 0x274125818b0526 0x274057844f085e 0x95413a842f084e 0xe342478150812b) (w 0xb02055c09d08ae 0x2be21780f1031a 0x31c053803900cd 0x16c06f80dd00de)))))) (q (q (q (q (q (w 0xa4c14e81f3046e 0x2ac0728425015e 0x10c4125807500f2 0x9d421780f1058e) (w 0x6fc227842704aa 0x27404a81bb037a 0x129a037c00d084e 0x88c26a4095864a)) (q (w 0xcdc19c832d09e2 0x61c0df80ab038e 0x2b41978431012a 0x1e41d184430776) (w 0xf6c1ee807300ea 0x1bc21e83b107c2 0x41c04e824b04aa 0x36006842f084e))) (q (q (w 0x1be1e681530735 0x1bc12c848f09a5 0x92c07382b50556 0x94428d8075013a) (w 0x92c00680e70516 0x10ca006c427013a 0x73a037c42f09ce 0xf241c2409582b6)) (q (w 0x1bc0da80e7020e 0x63c00684270866 0xa7c25b400d823e 0x36006842a80df) (w 0xe8c1ef82d1030d 0x2ae13683e107ba 0x127a056c33303dd 0x88c184850f002e)))) (q (q (q (w 0xcdc12b81e703d2 0x110c22f81a5066a 0x9b41ee83bb07b6 0x128426940af8496) (w 0x49e05f8004818f 0x117c1ef84a10a1d 0xf6c1ee8321022e 0x92c13680af0902)) (q (w 0xf7c063418b82ea 0xf74190832d022e 0x9b4057818b0902 0x2be03b81750496) (w 0xe42063c46d09e5 0x92c0bf818b88ca 0xd9c25e8034831b 0x423e83e50422))) (q (q (w 0x11c412f81d709a6 0x60a983bb0812 0x61c0be832f0221 0xe8c1b28443027a) (w 0x5d40d283e107b6 0xd240578430806b 0x5d40d28093031a 0xd9409a4111801a)) (q (w 0x2bc0c6413d875e 0x5f600681a502ea 0xd6423e815f041d 0xef41b28153081a) (w 0x88c0f383bf076a 0x47c262825703de 0xe620c6c00d02ea 0x5fc1c883970002))))) (q (q (q (q (w 0x92c1478287031a 0x340ba81a5023e 0xd6422d84068003 0x4c42128133097a) (w 0x47c011811900aa 0x4660ee850a8047 0xb540dd813d07fd 0x78c011810f003a)) (q (w 0x46200ec03b023e 0x7400280410212 0x142406080c303e6 0x844106851f0286) (w 0x10c407882af055a 0xd94279401d8692 0x11f2011c3e107b6 0x13141f48073003a))) (q (q (w 0x2a4000802306ae 0x10c40be80a1013e 0x6940ba81110692 0x3aa00ec11f001a) (w 0x57c22b83130462 0xd94204835905ca 0xcb419b8421083a 0x1f41aa837b003a)) (q (w 0x28404f800106ae 0x2a41a4843102fa 0xabc0bd811f0326 0x10cc0068175034a) (w 0x8e01a826c803b 0x24c1ab807700fa 0xd614581a50496 0x1094074822f07dd)))) (q (q (q (w 0x3b405e80250086 0x1cc217825504e6 0x109c01a810f86ae 0x10bc1ca81a50516) (w 0x7600e800d0866 0x10f201ac0e907b1 0x91c26884cf087e 0x1dc03e84c506aa)) (q (w 0x146423341118512 0x5fc0de81a3038e 0x4541d18365030e 0x5d4136848107c2) (w 0x54c1dd84348233 0x119a0e4c3cd07a6 0x9a20f1c28f050e 0xd5a0f7c22d0926))) (q (q (w 0x2941408431015e 0x69400e80b90586 0x10bc006843301f6 0xf42052c4270126) (w 0x8d40f940af8382 0x13040a182c50186 0xbb418d423781f6 0x8dc28f82bb05fa)) (q (w 0x4c416381690176 0x10bc07d84a5015e 0x83c17d8212846f 0xf0c0ad814b0446) (w 0xd540ea832d071a 0x96419b832f02a2 0x1014238842100fa 0xd9422d8363073e)))))))) (q (q (q (q (q (q (q (w 0xd6400080c70732 0x10c40be809f0142 0x2bc0988133046e 0x69400e811f094a) (w 0x3421980fb02ea 0x294213842f0496 0xd5c03b80228003 0x92c04980a3000e)) (q (w 0x8e145800d034a 0xabc00681a5021d 0x421380230516 0x2a424c40018866) (w 0x9541b0828101e2 0x10cc00e842f001a 0x3400083950002 0x3a40f640018866))) (q (q (w 0x5e00b81ea803b 0x8e0748165039d 0x2960008347085d 0x94021801d0849) (w 0x134c0888258803b 0x1dc15482ab0496 0x12041dd8016818f 0x31a00bc50107ba)) (q (w 0x5d412580170392 0x922063c00d045a 0x13142698025048e 0x31c04980a1017a) (w 0x34125807300ee 0x31e15482ab045a 0x43e12581c904bd 0x92c08781d50231)))) (q (q (q (w 0x43e154822d001a 0x28404f84d30831 0xaac15480c7021e 0x109c116824b01da) (w 0xa24141818c8223 0x61c15b82b3038e 0xf840a983a307d6 0x5d4125843d002e)) (q (w 0x5e0068077045a 0x74c12b849b0069 0x494021801d084a 0x5c04980bd0252) (w 0xada00ec0ed00e6 0xfac0c3817f038e 0xf840a983a306ca 0x11f201ac175087a))) (q (q (w 0x97c1e6811982a6 0x68c08041258496 0xe42094c17f0302 0xd3c1be81290232) (w 0x28404f812503ae 0x8b4088801d006a 0xabc13983450862 0x47c0008255014a)) (q (w 0x76006842702ea 0xe8c1f684df030d 0xf5c22f81a3033e 0xd60ba825f08de) (w 0x8a088c3a50879 0x8e11980e908b2 0x7a4114802b0159 0x97c1e983bb03ce))))) (q (q (q (q (w 0x25e04b824b09a6 0x74006807b021d 0x405283450862 0x2b404d8096815b) (w 0xaac15483450862 0x7403d8001014a 0x39c2254097801a 0x25c052809d00f6)) (q (w 0x120200ec00d003a 0x6f42774097822e 0xbbc0e184e28137 0x112419d850301a6) (w 0x10414f8087058a 0x13fa052c0f50146 0xd2c231833b028a 0x7405280f5053e))) (q (q (w 0x2962178001084e 0x70c1a183030a45 0xcec19f82ef08f2 0x14540638430815b) (w 0x3b405181090172 0x31e0528001084e 0x2bc23c833d0261 0xe0c0fc40d3894a)) (q (w 0x5fc0948035038a 0xe8c1b28409030e 0x14541eb83d30862 0x31c003810904ba) (w 0xa0406980930146 0xaa40ba80ed015a 0x3408f824b0556 0x294213801d0002)))) (q (q (q (w 0x11e40b48300806b 0xb7c17483fd035e 0x10c400b83b0818f 0x7cc06980c70126) (w 0x2b414082a5052e 0x74000803501da 0x1ba00bc0a5084e 0x10bc054825504ea)) (q (w 0xf841b2814e806b 0xf8c21e8111038e 0x1be04e817500f6 0x11b41c781a3029d) (w 0xdc412381bd037e 0x104415584410916 0x274037803501ce 0x1ec00e80010496))) (q (q (w 0x782000c00d002e 0x28404b400d8006 0x7602e8130802f 0x13d201ac16b0929) (w 0xcc21d405d8382 0x11640e8403381ce 0x21c242406f81d2 0x25e01b800480f7)) (q (w 0x1422052c0ed0285 0xb426640838106 0x31c20940ad8452 0x10c2063c31d068a) (w 0x31e00080c705ae 0x105416940d38322 0x79c05681e881eb 0xbd421840ad85ba)))))) (q (q (q (q (q (w 0xb64090410f81a6 0x132c233813b0226 0x6f40df835107ee 0x111c0dc837506f2) (w 0x4460b180e70822 0x9a208cc4e7085d 0x92c15b83eb02a6 0x18c06c4121845a)) (q (w 0xf40028451017e 0x6d404480bd006e 0x18e07180e9084a 0x10341f883c503a1) (w 0xefc1de83bb075e 0xaac15484d3015a 0x8b413980630242 0x58c16e8255055e))) (q (q (w 0x109c050809f0126 0x6b421740ad813a 0x24c04e8427015a 0x366087830701a6) (w 0xcc15582a90221 0x6d40a64033845a 0x10241f583cb0566 0x92c13583dd02a6)) (q (w 0xe3a088c22d05ba 0x7e409f81bd037e 0x10240e881cf04b6 0xfb41f883af08be) (w 0x48615c848307ee 0xb8418984650805 0x92c14081b50682 0x2242544125845a)))) (q (q (q (w 0x48403180a3036a 0x44415582a9024a 0x8b41398033084e 0xb740698255055e) (w 0x10a406c810f02c6 0x2019c0d30232 0x6087803305ae 0x1202019c0c301b5)) (q (w 0x18e04e845d0652 0x1fa069c03d0179 0x1204014802d02f2 0x412580ad070e) (w 0x654054811302f6 0x64421482f50862 0x11a40c84001885e 0x31c00083470002))) (q (q (w 0xb602d80de8003 0x12e203fc2a304fd 0xda404040ad81ca 0x94c26b40c7869e) (w 0x33607780cc81b3 0x31a087c05500cd 0xbc21240c78016 0x62419380f4805f)) (q (w 0x18c19580f58902 0x4460f2821c80c7 0x44c031c09d00c5 0x4860d483f88233) (w 0x26a08cc2db0231 0x4960e881cd02be 0x136a094c1970521 0x240ec413b813e))))) (q (q (q (q (w 0x134209fc1eb03ce 0x49209fc13f0766 0xa9a0a1c38909fa 0x24130414584fa) (w 0xfdc1bc80790166 0x9fa004c3ed08be 0xb5c0f340b3852a 0x53608b80628297)) (q (w 0x53e142832f0715 0x72a0afc09b08e9 0x8f425d4169834a 0x5e615284ac82d7) (w 0x7420bec07709c1 0xcda072c16501ca 0x69c04d4181850e 0x5d42584189824a))) (q (q (w 0x1d403c8150831b 0x65e02480c880f3 0x92c12c83b70295 0x11b422184fa833f) (w 0x89c14682b88353 0x1b410c8064835b 0x3d608980f4835f 0xe4a0aec15d0135)) (q (w 0x20a0dcc2ab0442 0x664068408381da 0xa5413141998196 0x7160ef84f68383) (w 0x3220e3c0c301b9 0x9c1aa41c98182 0x13c105402b8056 0x72e01b810e809f)))) (q (q (q (w 0xb02034c05500d1 0x7820e6c201040e 0x10b2007c00f040a 0x30406e41cf8002) (w 0x1ee07c807a83ab 0x7120ecc0f70059 0xb6c07a408f811e 0x13e407f81a881eb)) (q (w 0x69422181d304ae 0x8240a3819881ff 0x78606181f2838b 0x66406881410025) (w 0x10da0a0c1fd03f6 0x3b401941e588f2 0x93412784d28067 0xf020f3c26104ba))) (q (q (w 0x5dc25741e981ce 0x12440c341a18342 0xe320f5c39d02a6 0x62404a407980f2) (w 0x9c0158151029e 0x110c20880b100ea 0xfdc1f683af06f2 0x12741fa402788fe)) (q (w 0xae07a83290656 0x1d6145824b04b1 0xe2c0ad81bf003d 0x115c00480270132) (w 0x110c19783f7075e 0x26073847f07da 0x4b200fc08701a5 0x10c0c84027837e))))))) (q (q (q (q (q (q (w 0x6fc26e4095817a 0xdfc1b68081078e 0x26600581010702 0x7ca069c0ff079d) (w 0x3c40cc40f583ba 0x5d40d2817e81ff 0x4b60a280c88203 0xddc22183ad026d)) (q (w 0x68209bc1a706e2 0x5940374145837a 0x53e050826e80df 0xd5a0adc00b02a1) (w 0x34e14581a501a6 0x3720c4c0f30395 0x65a02cc0590386 0x2fc02c819b0356))) (q (q (w 0x1240cd4085810a 0x22064c0590192 0x11412240098516 0x9a065c1e10196) (w 0xaac1594027837a 0x45c03c40dd844a 0x2442154079822a 0x226044842a8123)) (q (w 0x37a08bc1a506ad 0x782062c0e1018a 0x3860ec80db02d6 0x10aa0cbc1b10855) (w 0x60c215408d811a 0x41e083842a8307 0x10aa085c10b0855 0x5ec0c9410d821a)))) (q (q (q (w 0x6460bd81908327 0x10aa0d0c1b50855 0x102c21541a78356 0x6c6234842a8357) (w 0x10aa0dac4530855 0x66c215417182e2 0x6660bd81988337 0x7120a0c17b0281)) (q (w 0x5ec04a41c582f6 0x3fe0bd80fe812b 0x10aa042c0850855 0x100421540c98192) (w 0x72e04384f682f7 0xbac18f81fb059d 0x69c24b819a83b3 0x7b6078851c83bb))) (q (q (w 0x1660648059034d 0x1302064c2930481 0x421941f981e2 0x9e0138506840b) (w 0x103a085c10b0305 0x502103c171008a 0x11da0a0c04b007a 0x80c09642098542)) (q (w 0x22c0e7412d801e 0x83e04180048407 0x73c15181df04cd 0x12101c0a30406) (w 0x84e214803f0072 0x3420c0c32d0301 0x41c214412d825a 0x1d603a8204820f))))) (q (q (q (q (w 0xd40b884a30335 0x1405183e6806b 0xee01d84288433 0x49a089c1130245) (w 0x7ec009405580aa 0x7e07c801e8247 0x72a093c3490a19 0x115410241cb807a)) (q (w 0x1be119806e83f7 0x77202cc0ef00b1 0x5d40af41dd81de 0x5b60b6842882bf) (w 0x10a20b7c16f0851 0xb7c21441038206 0x5ce0b98428843b 0x10a20b3c1670851))) (q (q (w 0x10421440438086 0xfe01f84288083 0x10a201cc0390851 0x4242144105820a) (w 0x4ae09584288213 0x65208dc11f0235 0x47c0c84195823e 0x5bc082812a823f)) (q (w 0x5b401f806c8257 0x1184092403f808e 0xd9420f84fa8323 0x11ea110c3d708e2) (w 0x392112c425005e 0x3962128225097e 0x12113c4730201 0x37c05f80c1003a)))) (q (q (q (w 0xe4243401d81b6 0xbb40b7831e8073 0x8d421140c1843a 0xec020800482df) (w 0x10611f81f28077 0x9840ce80730259 0x117c0e9800f098e 0xd1c0d8412d8516)) (q (w 0x12c02b81f28363 0x15e288806900d6 0xc62034c05b03e5 0x41c0ec81f3046a) (w 0xce20ecc349043a 0x13b40c083c305c6 0x5240ff82428303 0x526024806d035e))) (q (q (w 0x3bc024816d00d9 0x42e0cb810a83ff 0x1620cbc28d0455 0xf402040598186) (w 0x3e411f4041840e 0x8fc034806a81f3 0x10c0b9806981de 0x81e11c81f280d7)) (q (w 0x1a60b9823f00d2 0x8a606d80bf0075 0x114024805d0039 0x1a607780688457) (w 0x87c117806b0849 0x14008814880d7 0x33c01c80bf0426 0x6dc09780ef019a)))))) (q (q (q (q (q (w 0x12008c04902da 0x3f40d78057008a 0x12c0f940cd8426 0x3f428880cd00da) (w 0x7e40f9404b8426 0x1b607881270692 0x4c2066c1670a09 0x33e06684790392)) (q (w 0x90c0a081fd041d 0x5b411581ff035e 0x102409c40fd82aa 0x4be2218180824f) (w 0x14602882f30415 0x5640b2804b0849 0x1a4017404b8862 0x2cc036402f804a))) (q (q (w 0xbc4029406d8536 0x3740c0405385de 0x131c23883ed083e 0x86203ac28b00ea) (w 0x15203dc08300f6 0x7e06f80db003e 0x90a01ec03d012d 0x40c0d7801303b6)) (q (w 0xfe0b6803f008e 0xb2023c46d06b1 0x7d421281f30406 0x4940e8838902ca) (w 0x7dc0a5402d81da 0xee41f982b90252 0x10c411683ab075a 0x44202ac2ab0552)))) (q (q (q (w 0xfec00180610606 0x51c02981f303e2 0x10e4068817900f6 0xabc02a802d033a) (w 0xcc415582a901da 0x10c403f82a30002 0x60c981cf0116 0x1740e1814703c9)) (q (w 0x73c151808b0002 0x50a000c19301da 0x6fc1d383eb032e 0x37c04984af07f2) (w 0x3b40ba82d702ae 0xaac15481930862 0xd341a182f7034a 0x11a001c433055e))) (q (q (w 0x4cc1d48019013e 0x1742618185031a 0x10cc0d280030376 0x33a000c1750002) (w 0x80c008808b0456 0x10c07681cf0546 0x11406681308007 0x75406f80a3007e)) (q (w 0x55c045804301da 0x5f2008c34d0686 0x4b403a83db0a02 0x28c08481cb03a6) (w 0x9cc1258117003e 0x6940768011085a 0xabc21880030866 0x35407e40198326))))) (q (q (q (q (w 0x1240b6803900ca 0xc00c801f80ba 0x3a415884250086 0x64c07682af0002) (w 0x54400380528003 0x68c21c809b01a2 0x10940378023033a 0x53c06c843101da)) (q (w 0x64c0e7808b0546 0x40c982af0006 0x6cc0ad81248047 0x8c21981a50202) (w 0xd940a980d9029e 0xadc1fb83eb075e 0x60008431045a 0x4400c828b0859))) (q (q (w 0x3a421280030866 0x7c0c982af0002 0x1094001804301da 0x64c157800101d2) (w 0xa8c18e4001823e 0x5740e84003839e 0x9b2008c1a50986 0x2c09d808104a6)) (q (w 0x54c23681010366 0xdac00883a70752 0xaa40d284d10712 0x2640d4400b8556) (w 0xfb417383a306be 0xa340d6844507ee 0x10c0344011834a 0x3640a780c68033)))) (q (q (q (w 0xd940a981010366 0x2c15b83f707d6 0x1ac0088019084a 0x64c05482550166) (w 0x34a005c1a50002 0x7ea008c001043a 0x14040d6817d09a2 0x45c00883db07da)) (q (w 0x2c216824b0516 0x40018433023e 0x254049826c8017 0x45c008807307b6) (w 0x9cc12582050516 0x64c00c80b3085a 0x10940718001055e 0x608f800b01d2))) (q (q (w 0x2f405181df04c9 0x9c407d80830076 0x22c000842f0536 0x14041ac400b8326) (w 0xe740a9846d078e 0x5d40b483a70752 0x85c1824011834a 0x12c00881bb0686)) (q (w 0x13fc05281330186 0xb14041824b094a 0x3ec005842d040a 0x660c98001085e) (w 0x5fc28080770269 0xe74236835d074e 0x5d40c3839f0742 0x7e10281a50496))))))))) (q (q (q (q (q (q (w 0x85c06582010245 0x28c084801f0376 0xb1405d80190126 0x10bc041803b01f6) (w 0x64c005842d0002 0x4f421081808033 0x5d400f80a10276 0x57a011c205034a)) (q (w 0x24c02581510266 0x37c0f680170262 0xd0c181821b03aa 0x1dc03e80230376) (w 0x147c1498357041a 0x10c40ba80190502 0x10bc0c9824b01f6 0x10b410281a50002))) (q (q (w 0x2ec0c940198016 0x12ac02781e0805b 0x174098800f003a 0x12c008813301fe) (w 0xb40e280a50186 0x3ec00f8093015e 0x20c15f824b039e 0x10bc0c98019057a)) (q (w 0x2c21682050002 0x11c424480508023 0xcc02f839903e6 0x2d40628101003a) (w 0x3ec039808702aa 0x10bc102824b0326 0x884246401f8002 0x4cc013801303c6)))) (q (q (q (w 0x4c40038109009a 0x83402f84ab000a 0x6f40df81bb034a 0x13c028801c800f) (w 0xe2c0be82268027 0x6640028133002a 0x4c0e9800f01ea 0xcc06f800703e6)) (q (w 0x20c01d824b015e 0x7c0e281bd037e 0x81415f80110376 0xaf40c980fb085a) (w 0x73c000842f0032 0xd4c13740078016 0xe44147828702a6 0x3e1028101022e))) (q (q (w 0x9b40be812f07b5 0x8141258175002e 0x10c4106800f0027 0x10b410281a50002) (w 0x62c080400f8016 0xe2a00cc2050496 0xf7411182f9024e 0x5c136801302fa)) (q (w 0x1c049801905ae 0x5d400881bf037a 0x8140d2824b0862 0x26a003c00b085a) (w 0x594187816905ca 0x64413480eb0422 0x4ec0a884d306f6 0x97c0eb8019013e))))) (q (q (q (q (w 0x54c20484710752 0xe5c1cc846d050e 0x40408b80150722 0x5d4000807302aa) (w 0x2a410281a50496 0x73409140118326 0x28c084800f0196 0x87c00880bd0126)) (q (w 0x10c404182c10076 0x4217819301f6 0x3e005842d000e 0x4a008c2290179) (w 0x8c0dd80110126 0x834039807700fa 0x3c140851f06ae 0x10b410281a5000e))) (q (q (w 0x10bc07d84310016 0xb3a003c1930002 0x414176811d001a 0x2bc098821d0256) (w 0xd240fc82ff01da 0x421780070326 0x2e0c980b90016 0x2bc15d80c10261)) (q (w 0x2c01d80b70106 0x64c1a482ff01da 0x2e0038001085e 0x2c25b816f0a3d) (w 0x421781930692 0xb6c0894001800e 0x608f8000800f 0x1252005c12103d5)))) (q (q (q (w 0x40c7400d82ce 0x344101822a801f 0x3cc04682a30342 0x1c01884250002) (w 0x10c4007822d02c6 0x9c414c40038006 0x40468003085e 0x40d540038866)) (q (w 0x10cc00182af04ee 0xc0d8842e8007 0x109a001c0010866 0x23a008c001031e) (w 0x81a009c001021a 0x1401b803501f2 0x5c402080a300e2 0x405980ed011a))) (q (q (w 0xc40b08006802b 0x542124017845e 0x13aa00ac42f002e 0x46c0878209042a) (w 0x4252822b034e 0x4c0518071000a 0x5c0038425004a 0x3b4198834d011a)) (q (w 0x58c001842f045a 0x4e00a80010862 0x4c000829b0369 0x84c0064013801e) (w 0x24414d808503ba 0x109a006c00101ee 0xa0409b40138026 0x6fc0d6846702f6)))))) (q (q (q (q (q (w 0xdbc1bc81eb07ee 0x2440e0802f0162 0x9440a280a904ee 0x10bc04e80e70372) (w 0x4c00184310002 0xfac0d6813e802b 0xb5c20b800b076a 0x54183834d045a)) (q (w 0xc198825501ce 0xe2178013013a 0x2440c1400b80da 0x144400640158002) (w 0x2cc00a819d01ca 0xb5c0098003020e 0x654000800b0862 0x35a001c0130152))) (q (q (w 0x2fc085819b00ba 0x11ac02080050146 0x3b4044817100b2 0x9cc00b84250002) (w 0xc21382af0022 0xaa401485168017 0x1c015819f0556 0x814145824b03de)) (q (w 0x3c0b1822d05ba 0x10b4213800b0862 0x12cc219400b8006 0xc216828b001b) (w 0x46000821d020e 0x4e221841b0591 0x5600080ef0069 0x5407780850425)))) (q (q (q (w 0x7a410f84c9084a 0x10c40088003085a 0x8ec12c40158002 0xfb422f80130646) (w 0x4410e8107002a 0x4001842d0862 0x10c4083821d001a 0x2c05481950002)) (q (w 0xc102842c801b 0xc004842c8023 0x26005800d0022 0x66a005c0010219) (w 0x4044400d8002 0x4e00080848023 0x42a00ac00103b1 0x402c40178002))) (q (q (w 0x66004842e8003 0xd2417f80170019 0x10c421380190022 0x5cc0648014802f) (w 0xf841bc80ad084a 0x10b404e824b04da 0x6400b81190006 0x1e40f340158862)) (q (w 0x61c17c817703c6 0x53410280ab09b2 0xe8c1d78063022a 0x9b41ed845f07c2) (w 0x3200bc09d0496 0x15c0f981ff0042 0x29c00d81c70a22 0x5ac00b81bb01c2))))) (q (q (w 0xeec11280130426 0xb5c13683dd01e2 0x54213809d0496 0x10b40078275085e) (w 0x1a001c0030012 0x72a003c0310462 0x1402d800b01ea 0x8ac01e818900ce)) (q (w 0x109400080130a22 0x58c0158093000e 0xc07d801105ba 0x242178427002a) (w 0x30232 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2594765 : (runProg 5 (evenMask 217) (s2594765,get4 s2594765 0) p2594765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h32 h36 h44 h58 h59 h64 h78 h79 h92 h100 h111 h114 h122 h123 h127 h188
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u35 := (R u51 (R u43 (R u36 Z1773 36) 43) 51)
  have good : Claims4 f s2594765 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u101 Z1935 101),Z3823,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z481 u14 14),Z2329,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R Z906 u17 17) u50 50),Z2842,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3495,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z2016 36),Z3879,(R u65 Z129 65)⟩,⟨(R u43 (R u27 Z532 27) 43),(R u78 Z2373 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1011 u28 28),(R u57 Z2923 57),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u32 Z1504 32),Z3578,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z181,Z2057,Z181,Z181⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z2483 u111 111),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1107 85),(R (R Z3209 u122 122) u125 125),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3663,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2143 u44 44) u58 58),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u79 Z776 79) u111 111),Z2753,(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨(R u32 Z1199 32),Z3333,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R (R Z1760 u97 97) u100 100),Z3724,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u101 Z1941 101),Z3829,(R u1 Z39 1)⟩,⟨(R u78 Z497 78),Z2340,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u114 Z925 114),Z2862,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z3517,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u36 Z151 36),(R u36 Z2023 36),(R (R Z4031 u60 60) u124 124),(R u36 Z151 36)⟩,⟨Z565,(R u43 Z2383 43),Z565,Z565⟩,⟨(R u92 Z1035 92),(R u57 Z2927 57),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1518,Z3615,Z1518,Z1518⟩⟩,⟨⟨(R u78 Z287 78),(R Z2063 u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u78 Z718 78),(R (R u114 (R Z2589 u113 113) 114) u122 122),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1128,(R u127 Z3298 127),Z1128,Z1128⟩,⟨(R u32 Z1614 32),Z3670,(R u32 Z1614 32),(R u32 Z1614 32)⟩⟩,⟨⟨Z403,(R (R (R u43 (R Z2191 u35 35) 43) u44 44) u59 59),Z403,Z403⟩,⟨(R u32 Z797 32),(R u114 Z2790 114),(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1215,Z3412,Z1215,Z1215⟩,⟨(R (R u36 (R Z1842 u35 35) 36) u44 44),Z3757,(R (R u36 (R Z1842 u35 35) 36) u44 44),(R (R u36 (R Z1842 u35 35) 36) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u37 Z1972 37),Z3861,(R u65 Z69 65)⟩,⟨(R u78 Z504 78),(R Z2354 u14 14),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u27 Z944 27),(R Z2884 u64 64),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R (R u92 (R Z1442 u91 91) 92) u96 96) u124 124),Z3563,(R (R (R u92 (R Z1442 u91 91) 92) u96 96) u124 124),(R (R (R u92 (R Z1442 u91 91) 92) u96 96) u124 124)⟩⟩,⟨⟨(R u36 Z160 36),(R u36 Z2030 36),(R (R Z4162 u60 60) u124 124),(R u36 Z160 36)⟩,⟨(R (R Z590 u28 28) u44 44),Z2439,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z3158,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u78 Z1543 78),Z3620,(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨(R u78 Z293 78),(R u57 (R u43 Z2076 43) 57),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u78 Z723 78),(R (R u51 (R Z2615 u35 35) 51) u59 59),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u85 Z1158 85),Z3318,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3710,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z2262,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u114 Z2797 114),(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1224,Z3433,Z1224,Z1224⟩,⟨(R u101 Z1889 101),Z3761,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z1988 101),Z3875,(R u1 Z102 1)⟩,⟨(R u27 Z520 27),Z2367,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z968,Z2907,Z968,Z968⟩,⟨(R u85 Z1481 85),Z3569,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨Z173,Z2047,Z173,Z173⟩,⟨(R u92 Z601 92),(R (R Z2461 u44 44) u64 64),(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u21 Z1080 21),(R (R Z3184 u58 58) u64 64),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R Z1548 u96 96),Z3654,(R Z1548 u96 96),(R Z1548 u96 96)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2138 u44 44) u58 58),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R u79 Z772 79) u111 111),(R u51 Z2654 51),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨Z1182,Z3325,Z1182,Z1182⟩,⟨(R (R Z1737 u33 33) u50 50),Z3716,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩,⟨⟨Z474,(R u37 Z2278 37),Z474,Z474⟩,⟨(R u78 Z814 78),(R u51 Z2812 51),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3439,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u37 Z1911 37),Z3784,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 Z1936 101),Z3826,(R u65 Z19 65)⟩,⟨(R u78 Z486 78),Z2330,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z921,(R u127 Z2852 127),Z921,Z921⟩,⟨(R (R Z1339 u89 89) u122 122),Z3496,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z139,(R u36 Z2017 36),Z3881,Z139⟩,⟨(R u79 Z539 79),(R u78 Z2374 78),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1014 u28 28),(R u57 Z2924 57),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u32 Z1511 32),Z3579,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z184,(R Z2058 u100 100),Z184,Z184⟩,⟨(R u79 (R u78 Z648 78) 79),(R Z2484 u111 111),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1110 85),(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3665,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩⟩,⟨⟨Z380,(R (R Z2166 u105 105) u122 122),Z380,Z380⟩,⟨Z777,Z2767,Z777,Z777⟩,⟨(R u32 Z1200 32),Z3337,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R (R (R (R Z1812 u97 97) u100 100) u107 107) u115 115),Z3746,(R (R (R (R Z1812 u97 97) u100 100) u107 107) u115 115),(R (R (R (R Z1812 u97 97) u100 100) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1957,Z3830,(R u1 Z43 1)⟩,⟨(R u78 Z498 78),Z2341,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u114 Z927 114),Z2875,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z3521,(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u36 Z156 36),Z2025,(R (R Z4047 u60 60) u124 124),(R u36 Z156 36)⟩,⟨Z576,(R u43 Z2387 43),Z576,Z576⟩,⟨Z1038,(R u57 Z2928 57),Z1038,Z1038⟩,⟨(R u78 Z1532 78),Z3616,(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨(R u78 Z288 78),(R u57 (R u43 Z2067 43) 57),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u78 Z719 78),(R (R u114 (R Z2591 u113 113) 114) u122 122),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u21 Z1141 21),Z3304,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3683,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨Z404,(R (R (R u43 Z2193 43) u44 44) u59 59),Z404,Z404⟩,⟨(R (R Z799 u14 14) u15 15),(R u114 Z2791 114),(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨Z1218,Z3415,Z1218,Z1218⟩,⟨(R (R u36 (R Z1843 u35 35) 36) u44 44),Z3758,(R (R u36 (R Z1843 u35 35) 36) u44 44),(R (R u36 (R Z1843 u35 35) 36) u44 44)⟩⟩⟩,⟨⟨⟨Z87,(R Z1983 u35 35),Z3866,Z87⟩,⟨Z512,(R u78 Z2359 78),Z512,Z512⟩,⟨(R u51 (R u27 Z945 27) 51),(R Z2885 u64 64),(R u51 (R u27 Z945 27) 51),(R u51 (R u27 Z945 27) 51)⟩,⟨(R (R (R u92 (R Z1443 u91 91) 92) u96 96) u124 124),Z3564,(R (R (R u92 (R Z1443 u91 91) 92) u96 96) u124 124),(R (R (R u92 (R Z1443 u91 91) 92) u96 96) u124 124)⟩⟩,⟨⟨(R u36 Z161 36),Z2031,(R (R Z4165 u60 60) u124 124),(R u36 Z161 36)⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1076,(R (R Z3179 u58 58) u64 64),Z1076,Z1076⟩,⟨Z1544,Z3635,Z1544,Z1544⟩⟩,⟨⟨(R Z296 u69 69),(R u57 (R u43 Z2080 43) 57),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u79 Z761 79),(R (R u51 (R Z2618 u35 35) 51) u59 59),(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R u85 Z1159 85),Z3319,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1712,Z3712,Z1712,Z1712⟩⟩,⟨⟨Z459,(R (R (R Z2270 u100 100) u107 107) u124 124),Z459,Z459⟩,⟨(R u79 Z808 79),(R u114 Z2798 114),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1227,Z3434,Z1227,Z1227⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3762,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u101 Z2000 101),Z3876,(R u65 Z125 65)⟩,⟨(R u43 Z521 43),(R u78 Z2368 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z984 u81 81) u91 91) u115 115),Z2909,(R (R (R Z984 u81 81) u91 91) u115 115),(R (R (R Z984 u81 81) u91 91) u115 115)⟩,⟨(R (R Z1496 u89 89) u125 125),Z3570,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨Z175,Z2051,Z175,Z175⟩,⟨(R u92 Z607 92),Z2472,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u21 Z1081 21),(R (R Z3205 u122 122) u125 125),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1553,Z3656,Z1553,Z1553⟩⟩,⟨⟨(R u79 Z335 79),(R Z2139 u44 44),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u79 Z773 79) u111 111),(R u51 (R u36 Z2657 36) 51),(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨(R u32 Z1191 32),Z3327,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1756,Z3718,Z1756,Z1756⟩⟩,⟨⟨Z475,(R u37 Z2290 37),Z475,Z475⟩,⟨(R u78 Z816 78),Z2816,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1288,Z3471,Z1288,Z1288⟩,⟨(R u101 Z1932 101),Z3789,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z1938 101),Z3827,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u78 Z491 78),Z2332,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u114 Z922 114),(R (R Z2855 u115 115) u117 117),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z3512,(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨Z141,Z2019,(R (R Z3915 u60 60) u124 124),Z141⟩,⟨(R u79 Z543 79),(R u78 Z2375 78),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u92 Z1029 92),(R u57 Z2925 57),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u32 Z1513 32),Z3613,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u78 Z284 78),(R Z2060 u100 100),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u78 Z698 78),(R Z2485 u111 111),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u85 Z1111 85),(R u127 Z3292 127),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u32 Z1608 32),Z3666,(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩,⟨⟨Z400,(R (R Z2167 u105 105) u122 122),Z400,Z400⟩,⟨(R u32 Z794 32),Z2768,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u32 Z1202 32),Z3339,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115),Z3752,(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115),(R (R (R (R Z1815 u97 97) u100 100) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1958,Z3831,(R u65 Z65 65)⟩,⟨Z501,Z2343,Z501,Z501⟩,⟨(R u114 Z929 114),(R Z2880 u64 64),(R u114 Z929 114),(R u114 Z929 114)⟩,⟨(R (R u27 Z1367 27) u59 59),Z3524,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨(R u36 Z157 36),(R u36 Z2028 36),(R (R Z4121 u60 60) u124 124),(R u36 Z157 36)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2406 u15 15) u63 63),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z3111 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1533,Z3618,Z1533,Z1533⟩⟩,⟨⟨(R u78 Z290 78),(R u57 Z2070 57),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u78 Z720 78),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u21 Z1143 21),(R (R Z3316 u96 96) u124 124),(R u21 Z1143 21),(R u21 Z1143 21)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3707,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩⟩,⟨⟨Z405,(R (R (R u43 (R Z2194 u35 35) 43) u44 44) u59 59),Z405,Z405⟩,⟨(R u79 (R u78 Z804 78) 79),(R u114 Z2792 114),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1220,Z3418,Z1220,Z1220⟩,⟨(R (R u36 Z1844 36) u44 44),Z3759,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩⟩⟩,⟨⟨⟨Z88,(R u101 Z1985 101),Z3868,Z88⟩,⟨(R u27 Z515 27),(R u78 Z2362 78),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u51 (R u27 Z954 27) 51),Z2899,(R u51 (R u27 Z954 27) 51),(R u51 (R u27 Z954 27) 51)⟩,⟨(R (R (R u92 (R Z1445 u91 91) 92) u96 96) u124 124),Z3566,(R (R (R u92 (R Z1445 u91 91) 92) u96 96) u124 124),(R (R (R u92 (R Z1445 u91 91) 92) u96 96) u124 124)⟩⟩,⟨⟨Z162,Z2045,Z162,Z162⟩,⟨Z595,(R (R Z2458 u44 44) u64 64),Z595,Z595⟩,⟨(R u21 Z1077 21),(R (R Z3180 u58 58) u64 64),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u78 Z1545 78),Z3652,(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R u79 Z331 79),Z2117,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u79 Z767 79),(R (R u51 (R Z2619 u35 35) 51) u59 59),(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u85 Z1169 85),Z3321,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u36 Z1723 36),Z3713,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨Z463,(R (R (R Z2273 u100 100) u107 107) u124 124),Z463,Z463⟩,⟨(R u79 Z810 79),(R Z2803 u117 117),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3436,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1905,Z3763,Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z2009 u111 111),Z3877,(R u65 Z126 65)⟩,⟨(R u43 (R u27 Z522 27) 43),(R u78 Z2370 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),Z2910,(R (R (R Z988 u81 81) u91 91) u115 115),(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨Z1500,Z3572,Z1500,Z1500⟩⟩,⟨⟨Z178,Z2052,Z178,Z178⟩,⟨Z613,Z2473,Z613,Z613⟩,⟨(R u21 Z1083 21),(R (R Z3206 u122 122) u125 125),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u32 (R u27 Z1554 27) 32),Z3658,(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2140 u44 44) u58 58),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u79 Z774 79) u111 111),(R u36 Z2666 36),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R u32 Z1196 32),Z3328,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u114 Z1757 114),Z3721,(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩,⟨⟨Z479,(R u101 Z2311 101),Z479,Z479⟩,⟨(R u78 Z818 78),(R u127 Z2840 127),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R Z1310 u28 28) u58 58),Z3488,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 Z1933 101),Z3791,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u101 Z1940 101),Z3828,Z35⟩,⟨(R u78 Z496 78),Z2335,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u114 Z924 114),Z2859,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z3514,(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u36 Z150 36),(R u36 Z2022 36),(R (R Z3937 u60 60) u124 124),(R u36 Z150 36)⟩,⟨(R (R Z562 u91 91) u107 107),Z2376,(R (R Z562 u91 91) u107 107),(R (R Z562 u91 91) u107 107)⟩,⟨(R u92 Z1033 92),(R u57 Z2926 57),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u32 Z1515 32),Z3614,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z285,(R Z2062 u100 100),Z285,Z285⟩,⟨(R u78 Z706 78),(R Z2486 u111 111),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u85 Z1112 85),(R u127 Z3293 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u32 Z1609 32),Z3668,(R u32 Z1609 32),(R u32 Z1609 32)⟩⟩,⟨⟨Z401,(R (R Z2168 u105 105) u122 122),Z401,Z401⟩,⟨(R u32 Z796 32),Z2773,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨Z1214,Z3352,Z1214,Z1214⟩,⟨(R (R u36 (R Z1839 u35 35) 36) u44 44),Z3756,(R (R u36 (R Z1839 u35 35) 36) u44 44),(R (R u36 (R Z1839 u35 35) 36) u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u37 Z1960 37),Z3854,(R u65 Z68 65)⟩,⟨(R u78 Z503 78),Z2346,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z936,(R Z2883 u64 64),Z936,Z936⟩,⟨(R u92 Z1434 92),Z3525,(R u92 Z1434 92),(R u92 Z1434 92)⟩⟩,⟨⟨(R u36 Z159 36),(R u36 Z2029 36),(R (R Z4138 u60 60) u124 124),(R u36 Z159 36)⟩,⟨(R (R Z589 u28 28) u44 44),Z2435,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R u57 Z3112 57),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u78 Z1536 78),Z3619,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R u78 Z291 78),(R u57 Z2074 57),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u78 Z721 78),(R (R u114 Z2593 114) u122 122),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u85 Z1157 85),Z3317,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3708,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),(R (R (R u43 (R Z2195 u35 35) 43) u44 44) u59 59),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u114 Z2796 114),(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,⟨Z1221,Z3432,Z1221,Z1221⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3760,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u101 Z1987 101),Z3874,(R u1 Z91 1)⟩,⟨(R u43 Z516 43),(R u78 Z2365 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u51 (R u27 Z956 27) 51),Z2905,(R u51 (R u27 Z956 27) 51),(R u51 (R u27 Z956 27) 51)⟩,⟨(R u85 Z1475 85),Z3568,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z172,Z2046,Z172,Z172⟩,⟨Z600,(R (R Z2460 u44 44) u64 64),Z600,Z600⟩,⟨(R u21 Z1078 21),(R (R Z3181 u58 58) u64 64),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u78 Z1546 78),Z3653,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨Z333,Z2135,Z333,Z333⟩,⟨(R u79 Z771 79),(R u51 (R u36 Z2653 36) 51),(R u79 Z771 79),(R u79 Z771 79)⟩,⟨(R u85 Z1171 85),Z3322,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R u36 Z1727 36),Z3715,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨Z469,(R (R (R Z2274 u100 100) u107 107) u124 124),Z469,Z469⟩,⟨(R u79 Z812 79),Z2806,(R u79 Z812 79),(R u79 Z812 79)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3437,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u37 Z1910 37),Z3764,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2011,Z3878,(R u65 Z128 65)⟩,⟨(R u43 (R u27 Z528 27) 43),(R u78 Z2371 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z989,Z2911,Z989,Z989⟩,⟨(R u32 Z1501 32),Z3574,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z179,Z2053,Z179,Z179⟩,⟨(R u79 (R u78 Z645 78) 79),Z2478,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1085 21),(R (R Z3207 u122 122) u125 125),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u32 (R u27 Z1558 27) 32),Z3660,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z2141 u44 44) u58 58),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R u79 Z775 79) u111 111),(R u114 Z2686 114),(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨(R u32 Z1197 32),Z3331,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u114 Z1758 114),Z3722,(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩,⟨⟨(R Z480 u14 14),(R (R (R Z2325 u105 105) u111 111) u125 125),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z883,(R u127 Z2841 127),Z883,Z883⟩,⟨(R (R Z1311 u28 28) u58 58),Z3491,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 Z1934 101),Z3792,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2594765 ok2594765)

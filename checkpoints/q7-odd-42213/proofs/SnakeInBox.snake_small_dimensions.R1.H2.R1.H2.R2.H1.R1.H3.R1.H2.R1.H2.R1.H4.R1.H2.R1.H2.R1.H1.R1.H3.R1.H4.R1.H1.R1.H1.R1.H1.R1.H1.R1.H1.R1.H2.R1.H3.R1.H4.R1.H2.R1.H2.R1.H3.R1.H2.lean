import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s1885739 : Store4 := (node (node (node (node (node (lf 57349) (lf 14027448465) (lf 3244363) (lf 57349)) (node (lf 999903581619568782) (lf 17114587351) (lf 126458870415456) (lf 999903581619568782)) (node (lf 3557187603) (lf 16980484301) (lf 3557187603) (lf 3557187603)) (node (lf 6778560517) (lf 1153061708313116862) (lf 6778560517) (lf 6778560517))) (node (node (lf 2751537159) (lf 14497120404) (lf 3162479) (lf 2751537159)) (node (lf 55528357437477) (lf 1153045214162190496) (lf 55528357437477) (lf 55528357437477)) (node (lf 12752191638) (lf 1153052362330144976) (lf 12752191638) (lf 12752191638)) (node (lf 7047094343) (lf 17249018049) (lf 7047094343) (lf 7047094343))) (node (node (lf 7674638256168252850316) (lf 136904298930391) (lf 1572928) (lf 7674638256168252850316)) (node (lf 128105521225897) (lf 495453140528414758) (lf 128105521225897) (lf 128105521225897)) (node (lf 35738222026805) (lf 140754200363192) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241787981) (lf 3277077) (lf 6241787981) (lf 6241787981))) (node (node (lf 2214780949) (lf 69825498701911) (lf 139649252048936) (lf 2214780949)) (node (lf 4228243495) (lf 8121032745) (lf 4228243495) (lf 4228243495)) (node (lf 1581247) (lf 68727664902204) (lf 1581247) (lf 1581247)) (node (lf 7449862223) (lf 3309867) (lf 7449862223) (lf 7449862223)))) (node (node (node (lf 2483101701) (lf 1728595) (lf 3211601) (lf 2483101701)) (node (lf 6510092321) (lf 53332690051105) (lf 136354743648356) (lf 6510092321)) (node (lf 29140480991253) (lf 1648378493358686254) (lf 29140480991253) (lf 29140480991253)) (node (lf 1630279) (lf 141304359002305) (lf 1630279) (lf 1630279))) (node (node (lf 73733) (lf 47834326425623) (lf 3309935) (lf 73733)) (node (lf 55528894341157) (lf 59930162274341) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953526453) (lf 1153051262549885104) (lf 12953526453) (lf 12953526453)) (node (lf 57179302821896) (lf 3195139) (lf 57179302821896) (lf 57179302821896))) (node (node (lf 5570207763) (lf 6376104027) (lf 1884262) (lf 5570207763)) (node (lf 127555161366664) (lf 130857454854342) (lf 127555161366664) (lf 127555161366664)) (node (lf 68723839311925) (lf 8523849851) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315628109) (lf 3293463) (lf 7315628109) (lf 7315628109))) (node (node (lf 2147663880) (lf 12913288357382577635406) (lf 139650057355316) (lf 2147663880)) (node (lf 35737416622121) (lf 15638257833) (lf 35737416622121) (lf 35737416622121)) (node (lf 35738356260897) (lf 140754468946108) (lf 35738356260897) (lf 35738356260897)) (node (lf 14966989007) (lf 3244337) (lf 14966989007) (lf 14966989007)))) (node (node (node (lf 1543577607) (lf 1761491) (lf 3277149) (lf 1543577607)) (node (lf 12953329809) (lf 53332622934048) (lf 139653412798566) (lf 12953329809)) (node (lf 29140413874196) (lf 139654017630414) (lf 29140413874196) (lf 29140413874196)) (node (lf 5839052807) (lf 141304358772929) (lf 5839052807) (lf 5839052807))) (node (node (lf 1179785) (lf 47834259308566) (lf 3219847) (lf 1179785)) (node (lf 56627600613383) (lf 486445941139210276) (lf 56627600613383) (lf 56627600613383)) (node (lf 16711688377) (lf 811091) (lf 16711688377) (lf 16711688377)) (node (lf 745551) (lf 3293443) (lf 745551) (lf 745551))) (node (node (lf 3556941829) (lf 68725987057755) (lf 98967321215016) (lf 3556941829)) (node (lf 4094042157) (lf 7047274597) (lf 4094042157) (lf 4094042157)) (node (lf 12953559221) (lf 8523833403) (lf 12953559221) (lf 12953559221)) (node (lf 15906480325) (lf 3211559) (lf 15906480325) (lf 15906480325))) (node (node (lf 87971266199692) (lf 140202833862871) (lf 126456722931776) (lf 87971266199692)) (node (lf 35737416605713) (lf 16712016041) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738154827808) (lf 69826438225983) (lf 35738154827808) (lf 35738154827808)) (node (lf 16040714383) (lf 3277117) (lf 16040714383) (lf 16040714383)))) (node (node (node (lf 2617434119) (lf 14497235140) (lf 3178861) (lf 2617434119)) (node (lf 15100813457) (lf 1013431976446263456) (lf 15100813457) (lf 15100813457)) (node (lf 12349513876) (lf 17248919785) (lf 12349513876) (lf 12349513876)) (node (lf 14362984647) (lf 17249050849) (lf 14362984647) (lf 14362984647))) (node (node (lf 13691388045) (lf 972895731106496662) (lf 125353990062096) (lf 13691388045)) (node (lf 26940786647049) (lf 15839568068) (lf 26940786647049) (lf 26940786647049)) (node (lf 1116998273120764072) (lf 2056403) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1794255) (lf 3178765) (lf 1794255) (lf 1794255))) (node (node (lf 5838659603) (lf 1826911) (lf 125355600674856) (lf 5838659603)) (node (lf 7315365933) (lf 7047274537) (lf 7315365933) (lf 7315365933)) (node (lf 1564735) (lf 2072701) (lf 1564735) (lf 1564735)) (node (lf 7449747535) (lf 3162411) (lf 7449747535) (lf 7449747535))) (node (node (lf 14966546583) (lf 17114603743) (lf 125358687682646) (lf 14966546583)) (node (lf 12953460905) (lf 68726792429613) (lf 12953460905) (lf 12953460905)) (node (lf 9445602264933327044768) (lf 69826371108926) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6510223437) (lf 3227973) (lf 6510223437) (lf 6510223437))))) (node (node (node (node (lf 155653) (lf 15101206733) (lf 3260747) (lf 155653)) (node (lf 1318945) (lf 17114587343) (lf 136354475212896) (lf 1318945)) (node (lf 1378133375302656018) (lf 1957999) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1459221259950268420) (lf 1148555359906676926) (lf 1459221259950268420) (lf 1459221259950268420))) (node (node (lf 73735) (lf 1761367) (lf 3211631) (lf 73735)) (node (lf 29139809902597) (lf 6913040483) (lf 29139809902597) (lf 29139809902597)) (node (lf 1507478) (lf 1071986469257216176) (lf 1507478) (lf 1507478)) (node (lf 5436399625) (lf 17248821441) (lf 5436399625) (lf 5436399625))) (node (node (lf 7674638256168252850312) (lf 16711950553) (lf 1753174) (lf 7674638256168252850312)) (node (lf 128105521160329) (lf 468430992672604198) (lf 128105521160329) (lf 128105521160329)) (node (lf 68723839311931) (lf 140754200232120) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315529805) (lf 3293461) (lf 7315529805) (lf 7315529805))) (node (node (lf 2214780937) (lf 69825498701903) (lf 123157382692916) (lf 2214780937)) (node (lf 7449468967) (lf 15638257893) (lf 7449468967) (lf 7449468967)) (node (lf 17114341567) (lf 68727664771132) (lf 17114341567) (lf 17114341567)) (node (lf 7449731087) (lf 3326251) (lf 7449731087) (lf 7449731087)))) (node (node (node (lf 4630585349) (lf 6107619411) (lf 3162451) (lf 4630585349)) (node (lf 1319057) (lf 53332689952801) (lf 138553766936676) (lf 1319057)) (node (lf 33538661720085) (lf 1648386740299874350) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839118407) (lf 17249067257) (lf 5839118407) (lf 5839118407))) (node (node (lf 2751602697) (lf 52232641372183) (lf 3342703) (lf 2751602697)) (node (lf 55528894275589) (lf 486445941139456068) (lf 55528894275589) (lf 55528894275589)) (node (lf 12416622761) (lf 1007715) (lf 12416622761) (lf 12416622761)) (node (lf 57179973926920) (lf 3227907) (lf 57179973926920) (lf 57179973926920))) (node (node (lf 5570224147) (lf 6241869907) (lf 2031736) (lf 5570224147)) (node (lf 483373) (lf 15973802182) (lf 483373) (lf 483373)) (node (lf 68723839311917) (lf 8389615707) (lf 68723839311917) (lf 68723839311917)) (node (lf 6241755149) (lf 3326231) (lf 6241755149) (lf 6241755149))) (node (node (lf 2147647496) (lf 123710025195735) (lf 117660629778496) (lf 2147647496)) (node (lf 26941189333009) (lf 16712016101) (lf 26941189333009) (lf 26941189333009)) (node (lf 35738289143856) (lf 139105000063164) (lf 35738289143856) (lf 35738289143856)) (node (lf 14966972615) (lf 3260721) (lf 14966972615) (lf 14966972615)))) (node (node (node (lf 2617319431) (lf 1794259) (lf 3293533) (lf 2617319431)) (node (lf 15100813457) (lf 53332622835744) (lf 139654889193596) (lf 15100813457)) (node (lf 32988905898004) (lf 17248936173) (lf 32988905898004) (lf 32988905898004)) (node (lf 6912794631) (lf 17249050873) (lf 6912794631) (lf 6912794631))) (node (node (lf 1376393) (lf 51682885550102) (lf 1179664) (lf 1376393)) (node (lf 1324083581899038726) (lf 129757943210180) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 16711622825) (lf 811059) (lf 16711622825) (lf 16711622825)) (node (lf 181425459019852) (lf 3318163) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 1243022085866012676) (lf 68725987057741) (lf 105564391079976) (lf 1243022085866012676)) (node (lf 7315267629) (lf 57731273498665) (lf 7315267629) (lf 7315267629)) (node (lf 139101174472885) (lf 17114833147) (lf 139101174472885) (lf 139101174472885)) (node (lf 13758931085) (lf 3227943) (lf 13758931085) (lf 13758931085))) (node (node (lf 103364831641740) (lf 15101321431) (lf 136352327729216) (lf 103364831641740)) (node (lf 35737416572945) (lf 1117020816129425576) (lf 35737416572945) (lf 35737416572945)) (node (lf 106115557171377) (lf 69827176546398) (lf 106115557171377) (lf 106115557171377)) (node (lf 1712209) (lf 3211583) (lf 1712209) (lf 1712209)))) (node (node (node (lf 4764917767) (lf 14497235092) (lf 3195245) (lf 4764917767)) (node (lf 15101075617) (lf 1153045214564909216) (lf 15101075617) (lf 15101075617)) (node (lf 12617949332) (lf 15906709713) (lf 12617949332) (lf 12617949332)) (node (lf 15436726471) (lf 17249050817) (lf 15436726471) (lf 15436726471))) (node (node (lf 13892722831) (lf 999917328870719638) (lf 136349106503696) (lf 13892722831)) (node (lf 468396903785332744) (lf 1892455) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 4228358203) (lf 2048210) (lf 4228358203) (lf 4228358203)) (node (lf 14631420108) (lf 3260685) (lf 14631420108) (lf 14631420108))) (node (node (lf 5838659591) (lf 53332690034775) (lf 126455112319016) (lf 5838659591)) (node (lf 3288719399) (lf 8121032805) (lf 3288719399) (lf 3288719399)) (node (lf 69823350956091) (lf 68727732019293) (lf 69823350956091) (lf 69823350956091)) (node (lf 6375989319) (lf 3195179) (lf 6375989319) (lf 6375989319))) (node (node (lf 12819062927) (lf 14967070935) (lf 126458199326806) (lf 12819062927)) (node (lf 11879653521) (lf 1639370194458083372) (lf 11879653521) (lf 11879653521)) (node (lf 9445602263833815416992) (lf 1153061709118554334) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6510223377) (lf 3342661) (lf 6510223377) (lf 6510223377))))) (node (node (node (node (lf 141838207991812) (lf 14027432081) (lf 3293515) (lf 141838207991812)) (node (lf 4362346513) (lf 1843297) (lf 139653010145376) (lf 4362346513)) (node (lf 1482805) (lf 69826438291535) (lf 1482805) (lf 1482805)) (node (lf 15369609413) (lf 141304359002361) (lf 15369609413) (lf 15369609413))) (node (node (lf 2751537159) (lf 52232641470535) (lf 3244399) (lf 2751537159)) (node (lf 55528894308389) (lf 1876069) (lf 55528894308389) (lf 55528894308389)) (node (lf 12752191638) (lf 1153052362329948336) (lf 12752191638) (lf 12752191638)) (node (lf 5436383241) (lf 3162371) (lf 5436383241) (lf 5436383241))) (node (node (lf 7674638256168252833928) (lf 136354476007638) (lf 1835104) (lf 7674638256168252833928)) (node (lf 101166882300040) (lf 15973810407) (lf 101166882300040) (lf 101166882300040)) (node (lf 68723570860085) (lf 136904768684216) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241755205) (lf 3162391) (lf 6241755205) (lf 6241755205))) (node (node (lf 2147663892) (lf 69825364451415) (lf 126455917625396) (lf 2147663892)) (node (lf 7449600047) (lf 136904835916005) (lf 7449600047) (lf 7449600047)) (node (lf 2089151) (lf 68726725247036) (lf 2089151) (lf 2089151)) (node (lf 4058707078566841466894) (lf 3178801) (lf 4058707078566841466894) (lf 4058707078566841466894)))) (node (node (node (lf 2483200005) (lf 5839151123) (lf 3178845) (lf 2483200005)) (node (lf 1581217) (lf 53332555735073) (lf 139653278580836) (lf 1581217)) (node (lf 32988906012708) (lf 17114718439) (lf 32988906012708) (lf 32988906012708)) (node (lf 6912860231) (lf 17249067233) (lf 6912860231) (lf 6912860231))) (node (node (lf 139273) (lf 51682885648454) (lf 3252619) (lf 139273)) (node (lf 10773348927599370608644) (lf 486445941139456036) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16711622837) (lf 1007699) (lf 16711622837) (lf 16711622837)) (node (lf 57179973910536) (lf 3252619) (lf 57179973910536) (lf 57179973910536))) (node (node (lf 1220629) (lf 8255152219) (lf 2064508) (lf 1220629)) (node (lf 163831125229612) (lf 1908841) (lf 163831125229612) (lf 163831125229612)) (node (lf 68723570810925) (lf 8389615675) (lf 68723570810925) (lf 68723570810925)) (node (lf 14027432133) (lf 3326245) (lf 14027432133) (lf 14027432133))) (node (node (lf 1794203) (lf 15101321435) (lf 123158187999296) (lf 1794203)) (node (lf 35737416605737) (lf 15638241449) (lf 35737416605737) (lf 35737416605737)) (node (lf 35738289143840) (lf 140754468831420) (lf 35738289143840) (lf 35738289143840)) (node (lf 16040714439) (lf 3326257) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 4764803079) (lf 14698602707) (lf 3211615) (lf 4764803079)) (node (lf 15101075617) (lf 53332488618016) (lf 15101075617) (lf 15101075617)) (node (lf 12617973941) (lf 16040960209) (lf 12617973941) (lf 12617973941)) (node (lf 56630687948871) (lf 141304224751841) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1207006484530044932) (lf 999917878962176198) (lf 98965710602256) (lf 1207006484530044932)) (node (lf 1324114368627269638) (lf 15839592677) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 106115288703145) (lf 679987) (lf 106115288703145) (lf 106115288703145)) (node (lf 1695949) (lf 3326211) (lf 1695949) (lf 1695949))) (node (node (lf 1482901) (lf 1567305453124927564) (lf 117659019165736) (lf 1482901)) (node (lf 4094009381) (lf 8121032807) (lf 4094009381) (lf 4094009381)) (node (lf 16980123837) (lf 16980599003) (lf 16980123837) (lf 16980123837)) (node (lf 5436465223) (lf 3309863) (lf 5436465223) (lf 5436465223))) (node (node (lf 14966595735) (lf 140202833862863) (lf 138551351017536) (lf 14966595735)) (node (lf 11215841098488869093392) (lf 1941613) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7121298999747529801888) (lf 69827176546366) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6510223439) (lf 3277119) (lf 6510223439) (lf 6510223439)))) (node (node (node (lf 1122313) (lf 118761350267028) (lf 3309933) (lf 1122313)) (node (lf 123708011454609) (lf 1153045214564843680) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819308695) (lf 15906709681) (lf 12819308695) (lf 12819308695)) (node (lf 15436792007) (lf 141304224555201) (lf 15436792007) (lf 15436792007))) (node (node (lf 2951623176328392572936) (lf 15101272279) (lf 1376296) (lf 2951623176328392572936)) (node (lf 468400752277372936) (lf 61029808136231) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 4228341811) (lf 2039929) (lf 4228341811) (lf 4228341811)) (node (lf 1679437) (lf 3178773) (lf 1679437) (lf 1679437))) (node (node (lf 1252047976952643590) (lf 69825498701915) (lf 136350717116456) (lf 1252047976952643590)) (node (lf 4228259887) (lf 66527500738601) (lf 4228259887) (lf 4228259887)) (node (lf 69823350956079) (lf 68726792364093) (lf 69823350956079) (lf 69823350956079)) (node (lf 7449731143) (lf 3244331) (lf 7449731143) (lf 7449731143))) (node (node (lf 14966546575) (lf 17114587355) (lf 139652339056726) (lf 14966546575)) (node (lf 12953460881) (lf 1639378441399271468) (lf 12953460881) (lf 12953460881)) (node (lf 1613893) (lf 1153061709118554302) (lf 1613893) (lf 1613893)) (node (lf 12396644407632502292496) (lf 3162443) (lf 12396644407632502292496) (lf 12396644407632502292496))))) (node (node (node (node (lf 1409359877) (lf 15101206673) (lf 3342667) (lf 1409359877)) (node (lf 6509830161) (lf 53332690051153) (lf 126459138850916) (lf 6509830161)) (node (lf 33538661834789) (lf 69826438291503) (lf 33538661834789) (lf 33538661834789)) (node (lf 15302492357) (lf 17249067261) (lf 15302492357) (lf 15302492357))) (node (node (lf 2751537157) (lf 52232641470487) (lf 3285391) (lf 2751537157)) (node (lf 55528088969221) (lf 59930162520101) (lf 55528088969221) (lf 55528088969221)) (node (lf 1556630) (lf 1153052362061512880) (lf 1556630) (lf 1556630)) (node (lf 57179973926980) (lf 3187075) (lf 57179973926980) (lf 57179973926980))) (node (node (lf 1543675923) (lf 1794139) (lf 1867876) (lf 1543675923)) (node (lf 127555698294953) (lf 15571148998) (lf 127555698294953) (lf 127555698294953)) (node (lf 35738221977645) (lf 2056315) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315497029) (lf 3277079) (lf 7315497029) (lf 7315497029))) (node (node (lf 1476558856) (lf 69825364418639) (lf 136351522422836) (lf 1476558856)) (node (lf 1450033) (lf 16712016103) (lf 1450033) (lf 1450033)) (node (lf 1581121) (lf 140754468946156) (lf 1581121) (lf 1581121)) (node (lf 14027448519) (lf 3211569) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 4630683653) (lf 1522266157846519826) (lf 3195229) (lf 4630683653)) (node (lf 1843361) (lf 53332622934096) (lf 136354877866086) (lf 1843361)) (node (lf 32988906012692) (lf 17114718415) (lf 32988906012692) (lf 32988906012692)) (node (lf 6912925767) (lf 17249067201) (lf 6912925767) (lf 6912925767))) (node (node (lf 335881) (lf 51682885648406) (lf 3187075) (lf 335881)) (node (lf 56628003282983) (lf 468429893160960036) (lf 56628003282983) (lf 56628003282983)) (node (lf 12953526441) (lf 1007667) (lf 12953526441) (lf 12953526441)) (node (lf 647245) (lf 3260675) (lf 647245) (lf 647245))) (node (node (lf 3556941843) (lf 1126021967331868826) (lf 2080894) (lf 3556941843)) (node (lf 3288703013) (lf 66527500755045) (lf 3288703013) (lf 3288703013)) (node (lf 11658900734477227950124) (lf 8523833435) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 15906513101) (lf 3162407) (lf 15906513101) (lf 15906513101))) (node (node (lf 12684845197) (lf 123710025162959) (lf 125357211287616) (lf 12684845197)) (node (lf 26941055115281) (lf 136904835899561) (lf 26941055115281) (lf 26941055115281)) (node (lf 35738289045536) (lf 69827243663423) (lf 35738289045536) (lf 35738289045536)) (node (lf 16040845519) (lf 3227955) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 1543626759) (lf 14564237461) (lf 3318163) (lf 1543626759)) (node (lf 12953329809) (lf 1153045214564909264) (lf 12953329809) (lf 12953329809)) (node (lf 103366442524820) (lf 16040960177) (lf 103366442524820) (lf 103366442524820)) (node (lf 56630687883271) (lf 141304224751809) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 13758505101) (lf 999917878962176150) (lf 117657408552976) (lf 13758505101)) (node (lf 1384489) (lf 15571132612) (lf 1384489) (lf 1384489)) (node (lf 136902151184553) (lf 67076786634802) (lf 136902151184553) (lf 136902151184553)) (node (lf 1794253) (lf 3350935) (lf 1794253) (lf 1794253))) (node (node (lf 1237015) (lf 1567320846287716428) (lf 123156577386536) (lf 1237015)) (node (lf 7315234853) (lf 66527500754985) (lf 7315234853) (lf 7315234853)) (node (lf 16980091061) (lf 17114816731) (lf 16980091061) (lf 16980091061)) (node (lf 6376005711) (lf 3326247) (lf 6376005711) (lf 6376005711))) (node (node (lf 10403111055) (lf 15101321423) (lf 139650862661696) (lf 10403111055)) (node (lf 11215908654132681342992) (lf 68726792429645) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9445602264933595480224) (lf 69827176415294) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53331750412305) (lf 3350935) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 1140924423) (lf 14094467220) (lf 3342701) (lf 1140924423)) (node (lf 29140078370853) (lf 9445746397715736690848) (lf 29140078370853) (lf 29140078370853)) (node (lf 1556664) (lf 17248919729) (lf 1556664) (lf 1556664)) (node (lf 5436399685) (lf 17249018081) (lf 5436399685) (lf 5436399685))) (node (node (lf 7674566190327676371080) (lf 16711885015) (lf 1474612) (lf 7674566190327676371080)) (node (lf 468400752277356552) (lf 495453140528414790) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 1548349) (lf 140754200363224) (lf 1548349) (lf 1548349)) (node (lf 5436448837) (lf 3195157) (lf 5436448837) (lf 5436448837))) (node (node (lf 1761431) (lf 53332690001999) (lf 138549740404776) (lf 1761431)) (node (lf 7449485359) (lf 7047258153) (lf 7449485359) (lf 7449485359)) (node (lf 1432179870104240174) (lf 68727664902236) (lf 1432179870104240174) (lf 1432179870104240174)) (node (lf 5302181903) (lf 3260715) (lf 5302181903) (lf 5302181903))) (node (node (lf 999887088542466190) (lf 14967038159) (lf 125359358771296) (lf 999887088542466190)) (node (lf 3959857203) (lf 16980484325) (lf 3959857203) (lf 3959857203)) (node (lf 6778626117) (lf 1153061709118423230) (lf 6778626117) (lf 6778626117)) (node (lf 15101206735) (lf 3195211) (lf 15101206735) (lf 15101206735))))))
set_option maxRecDepth 65536 in
private def p1885739 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdda24ac18f0459 0xcb41bb44978692 0x126e0c782328933 0xd9c10c82ff030d) (w 0x1a224ec21306aa 0x9b40dd449f805a 0xcd411744a184ee 0xd9c19c821a8947)) (q (w 0x129e1a98366894b 0xda2254c2a3057d 0x129a1c4c3530712 0x118422f845905fe) (w 0x12ae21883fe88bf 0x8b4256c32d06e5 0x12c617f836c895f 0x10121d9c3b30791))) (q (q (w 0x3340d983e1082e 0x77c0f184ae8793 0x3341db83e283bf 0xf8e108821a83c7) (w 0xf2a257c333055d 0xc041b643cb876e 0x1540ab81168967 0x12d617a836c822f)) (q (w 0x12de07c839b02f5 0x33225cc34f06ed 0x126411743e187c2 0x12f61a483628977) (w 0x8b225fc32f06c5 0x12ac21144c184c2 0x131618484c38366 0xeaa1bdc35306f5)))) (q (q (q (w 0x131e00283dd085a 0x93a264c32b0559 0x294157424f80da 0xed61db83b48997) (w 0x6cc1dc842f07f9 0x22414843b7806a 0x133611f833e8773 0x2ea267c14902e1)) (q (w 0xd241af44d185be 0xeb41d5800489a7 0xeb609883408757 0x6a226ac1610241) (w 0x10aa26bc02f05be 0x131c06644d983c6 0xf761ee80cc898f 0x6a226dc32b0555))) (q (q (w 0x10040d944dd805e 0xd5c13e824e8803 0xd5e00e806a84fb 0xa4a26fc2ff0569) (w 0xe4c1a044e18112 0x1396197837689c7 0xe961d383a50009 0x8ca1d3c16102e9)) (q (w 0x5941c144e780ae 0x13a61a9837c8707 0x394184815b09b1 0x134226cc37306ee) (w 0xbc03444d1814a 0x13b6130829089d7 0x43a277c05100d5 0x7ec14944bf897e))))) (q (q (q (q (w 0x13ce017806a89e3 0x13d6087804d043d 0x118227bc02f09a1 0x130227cc45504c2) (w 0x84411b44fb8416 0x13fe079817089fb 0x9a40d984ab0829 0x1056096834084d3)) (q (w 0xad2255c243067d 0xab2280c2b703a2 0x141608885038666 0xd02283c23f0689) (w 0x90c1a1450985d6 0xa7e139829e8687 0x8c227ec23d09f9 0xed4002450b831e))) (q (q (w 0x143617182c6876b 0xb02287c2f50649 0xbfc15c45118546 0x145615182c28a27) (w 0x63c0d44517831e 0x146e1a483748a33 0x77a28bc2d10a2d 0xec400241df84ce)) (q (w 0xea61d480048763 0x332002c3af0009 0xf6c06643af87b2 0x3361ef80cc87b3) (w 0x6ca081c3ef0205 0xffc0d943db87fa 0xfbe20181b287bf 0x6ca1fec4050365)))) (q (q (q (w 0x102c10741b3880e 0xf1621783c4841f 0x10821e7c42f079d 0x10bc1d743ff885e) (w 0xf6e21783da875f 0xefa107c42f041d 0x10c420743bf8862 0x1016218841a8807)) (q (w 0xf621d4c4310751 0x10c41ef43d98862 0xf4e21683d287bf 0x40a1fcc42d07f1) (w 0x109c1dd4103885a 0xfae21383ea8777 0x332002c4270009 0x109c1f740cd884e))) (q (q (w 0xf0e20b83c287df 0xec2203c4170825 0x105c1fe43b1882e 0xf361fb83cc87fb) (w 0xfb21ebc3f707ad 0x6dc24e43ed87ee 0x102e199811087ef 0xac2207c0a50a09)) (q (w 0x12bc0864413814a 0x3fc2634417814a 0x43c051841b8202 0x71c1e444218226) (w 0x109e15682af01a6 0xeaa216c18f08c9 0x8bc119820d0322 0x10c618682c4885f)))))) (q (q (q (q (q (w 0x131a24ec17d043d 0xdfa057c0af0162 0x97425c44af86a6 0x9ec10a824e8973) (w 0x141e3421586aa 0x17c26a400580ba 0x20c1d3424f8252 0x1356026811a874f)) (q (w 0x53e0a780cd07e1 0x86a1f8c0550235 0x58c0bb450580aa 0x147e09481748a3b) (w 0xe9a290c24f08dd 0x14c03343a78252 0x87c0e981868a47 0xd8a039c05500e6))) (q (q (w 0x37c1ba4525869a 0x37c1bc452781ba 0xc0c192452981ba 0x14b6026806a8a57) (w 0x8403480190175 0xe1c0b284ae8a5f 0xbf420283e68a63 0x34c0e1840581ee)) (q (w 0x14d612784748a67 0x14de1ed841905f9 0x1ca29cc0d30386 0x14ee041821102ae) (w 0x147229ec0d30a6d 0xc241b9451d871e 0x109c19582a30a7f 0x108c07b80cb019e)))) (q (q (q (w 0xf922a0c3df07ce 0xac22a1c0f7075e 0x14ec29a4545801e 0x34c17e45358112) (w 0xe941de80528a77 0x151e007806a874b 0x14bc02e83cb0365 0x15260ac81268797)) (q (w 0x46c09f844102da 0x1ac034804d00ae 0xd4c19d454b805e 0x40c1ee454d8422) (w 0x93c2a54103827a 0xc241ba45358a6a 0x3dc1f681b28a97 0xd7c29380d105ee))) (q (q (w 0xd2425e825d04c6 0x5840a8851e8a9f 0x154602f823a8a3f 0xbc0d581890422) (w 0xf22145c2590516 0x344293854f0286 0x97414a81d7097a 0x153e1a4835f05ee)) (q (w 0x154e02e800100a5 0xf6c1f783bd078e 0xac0358069008e 0xa540eb81050a9e) (w 0xd241af82f704ba 0xc2415183368a9f 0x155e06883648aab 0x50c292455985f2))))) (q (q (q (q (w 0x1a402385528a4b 0xf142a9c02f00d6 0x3dc1f383e5077e 0x6c26b43bf8ab2) (w 0x11c05382a9000a 0xbc03580690176 0x75c134834b06be 0xf16048851c84d3)) (q (w 0xd7a134c2690529 0x147617b81bf09b6 0x4141df80db04d1 0x9a614582950a3a) (w 0xf841e183b30aa5 0x41413480e90a4a 0x153c0fd828b0ab2 0x9a629a828b052a))) (q (q (w 0x125c294813b0a85 0x17c093428b897a 0x147c23b8165077f 0xa2c1e1c0890106) (w 0x9a41488089010e 0x9a607385350ab2 0x1442145c01b0585 0xab228fc0df01b6)) (q (w 0x4a409145358546 0x76c0f082be8aa7 0x151e013854683b7 0xdfa145c0190515) (w 0x11dc1a981650502 0xa8c155428188ea 0x2d401780ba86ff 0x151605385448ab3)))) (q (q (q (w 0x4522a9c5530881 0x154a08ac12902a6 0x2e42a9c06900ae 0x7140e482b08ab7) (w 0x32c0af83748abb 0x10a429380f70612 0xff419583f507da 0x14d415683ef0366)) (q (w 0xa242ad855d0a7a 0xeda1f6c2630492 0x1400b803d0396 0xf2a0e5c047014e) (w 0x1ac02381cb0aba 0xfb401580ef00d2 0xa24143824904c6 0x92c024820e81df))) (q (q (w 0x6bc0d882568093 0x12419b82a30612 0x49a0d7c3ff00ce 0x4f40d781b180ae) (w 0x100c1bb837302b2 0x150c1f383e506a2 0x14a406780b901ee 0x72e0698404835f)) (q (w 0xddc125c159077d 0x15740e582ad0656 0x6be2948087035e 0xdcc08181d90aa9) (w 0x11c1ff804906ee 0x1a403583e506a2 0x33c05c80f70a86 0x1562081c529020a))))))) (q (q (q (q (q (q (w 0x764184842b07ae 0x14d4156832b06e6 0x14a429981030a5e 0xac2a941038526) (w 0x9a407781af0206 0x40e0e4853c81df 0x11c002801b0355 0x2e4053806900d6)) (q (w 0x152a0d7c2870112 0xf241ef815b0846 0x157415685350656 0x98c08181af0397) (w 0x3b407482690492 0x78c20f41af81de 0x14a1e5c53b076f 0x5b40ad80cd0782))) (q (q (w 0x134023811b027e 0x2e4053806900d6 0x22407680e9020a 0x40c0ad84b8819b) (w 0xcac26c41038796 0x40e08182ad0a6a 0x56c19583cb0559 0x40c0ec837906e6)) (q (w 0x6bc14980cd0382 0x3b4074808904d2 0xd441bb40cd81de 0xe6c23b40ef82b6) (w 0xe3c2494103870e 0xa02081c10308ea 0xaaa081c103049e 0x33408141af8392)))) (q (q (q (w 0x40e151828a819b 0x5f4127c211043d 0x134002801b09ae 0x1a403580a7008e) (w 0x1606680890172 0xf4429d85350169 0x11c1da83a9083e 0x14bc01780bb00d6)) (q (w 0x22407484eb0aba 0x10641e780b48503 0xac4157853b0546 0xa0401385470176) (w 0x9a4002852f0aba 0x1606680e90112 0x83c024804b00cd 0x4ec1b082a7066e))) (q (q (w 0x125c1f28543027a 0x944043828901ee 0x12606783490a4e 0xf414381f70a7d) (w 0xeec1f5803501ee 0x40c1de83c107fe 0x11c1d28053002e 0x29c024806900d6)) (q (w 0x149c12980cf0172 0xbc0d540178692 0xdcc2a081dd006b 0x94c043828d0512) (w 0xf61a4852704a2 0x2d41ea83b300b9 0x151c024c2af0546 0x12e0358047074a))))) (q (q (q (q (w 0xd2429380bb00d2 0x7641b940cd8a5e 0xd8209dc2630526 0x332068c2f901a2) (w 0xf6c1f280f70056 0x41400b803d0276 0x344293825104a6 0xf6c1de40178692)) (q (w 0x1a4035804700a6 0x5b201ec0b9014e 0xf241ae80cd82b6 0x22409d803d0396) (w 0x9441298105002e 0x5e1a480d10a4e 0xf0a01ec2a90359 0xd8209ec01701ce))) (q (q (w 0x7d40d541cb89b6 0xe941de801b07b6 0x1a4035804700a6 0x9441298105027a) (w 0xe92029c0a70172 0x12405d40b9808e 0xe00180270a8e 0xc024c0b909e5)) (q (w 0x13ac044852f020a 0x1402980e90112 0x414024400384d2 0x3dc1e983e88093) (w 0x36c15180d3016a 0x151c05d82af0562 0x2ea024c049004e 0x12401580eb0096)))) (q (q (q (w 0xf0c29784eb020a 0x7ec0d6404981ce 0xbe426480d08097 0x14c001804881a3) (w 0xe1348005002e 0x6c02383c700b9 0x7d4034806b07de 0xbc0d681a9051a)) (q (w 0x94402a824f02fa 0x22c039400584a6 0x3cc21c821102ae 0x5c08a846e802f) (w 0x1600180050916 0x7e40d485470305 0x84411d8189005e 0x12602b84ea802f))) (q (q (w 0x11c056852f0769 0xf34034806b0a8e 0x6241fd802f0352 0x414024823b002e) (w 0x3405d40178422 0x3b404480168093 0x224148829504b2 0xe00180050a42)) (q (w 0x155a002c2fb06bd 0x9c05f401781a6 0xe1c1b44053814e 0x6405c405d86a6) (w 0x1ce05e806900d6 0x1ca045c15707e1 0xc0828053005e 0xbc26a806a80e7)))))) (q (q (q (q (q (w 0x84402a821e815b 0x3ae0ac8376817b 0xefa07bc0890881 0x1094184413d82c2) (w 0x1cc09e80f6841f 0x5c409f80ac80e7 0x1cc23780030112 0xff420e82fa8007)) (q (w 0xc0b38520815b 0xb2a001c2e100e6 0x2e2039c189061a 0x11ec15182af014e) (w 0x5f40d4801b00e6 0x13416e81050442 0x153c12e853880e7 0xcac15184d9050e))) (q (q (w 0x14c2a282af01da 0x6c0ea80b9014e 0x5f423e81a9035a 0x1ac026822100e6) (w 0xa14122802f00d2 0x11e416e846b020a 0x50c06640738006 0x3a407683e0819b)) (q (w 0x9a60ae816e81ef 0x1cc140c15107e1 0x3f40a883a680e7 0x2242358087086e) (w 0xe225800300e6 0x95a039c02f0359 0xf22143c3db081a 0x6040d4428981de)))) (q (q (q (w 0xaa615182ae854f 0x5da1a8c2f50a55 0x6a21afc0fd0122 0x9741fe43a782fa) (w 0x7d414943b384c6 0x84411f821a8777 0xe0018055077b 0x129a1dfc34906e5)) (q (w 0xc22143c38602 0x12e016804a8007 0x5c21e3c02300d1 0x147c0b743cd8296) (w 0x5fc17b82aa879f 0xfa60c681a687cb 0xafa0edc1db0525 0x76c1f5c1d903aa))) (q (q (w 0xfb6211830a83b7 0xd82078c0f102e1 0x21c27843f58292 0xffe1cc836687f7) (w 0x66a202c2ff06cd 0x8de11c823703d6 0x114a11cc2d508b5 0x5541c444298736)) (q (w 0x16402d83b48713 0x10040d9842f086f 0x77e0ef81e488a7 0xf8a0f2c17d0431) (w 0x1e403843e3847a 0x96c148407580ea 0x5c0b8407984a2 0x5541b440178296))))) (q (q (q (q (w 0x11d6103829c88d7 0x9d41c0447b8732 0xb840d44275861e 0x122e0aa836c88fb) (w 0x124e18782830701 0x86a253c02d00d5 0xb9c19f44c98486 0x135e172833e89ab)) (q (w 0x136e00e80fb0191 0x906120839f067d 0xa7219fc2030541 0xce41b344f184f2) (w 0x73e0e681cf0432 0x112290c1490219 0x2dc1794529806e 0xbfc1c383668a57))) (q (q (w 0x38c185452f86a6 0x138e17384e28617 0x2d2299c30309d1 0x4ac08c453987a6) (w 0x14fe0a4816c8a77 0xb222a0c03700e1 0x38c0594547861a 0xa4a2a5c2bf0586)) (q (w 0x462031c1ab00c6 0x154e096854f80aa 0x15560aa839b06d9 0xd8a20dc41b021d) (w 0x9641174557829a 0x156e17a82ac8ab3 0x13a2256c4ad045d 0xe2c1a044e9861a)))) (q (q (q (w 0xd2413083728abf 0xb140f681988ac3 0x4cc1a241ed858e 0x12d609f84b4868b) (w 0xa822b1c339043d 0x70412b41e983d2 0xee613083b884af 0x4ec0ea832d0981)) (q (w 0x1596044817083ab 0x12ca2b3c2e70861 0xe1c27444b382aa 0x12ce1cd84b289d3) (w 0x40a28ac2cf0a29 0x3f41e24569859e 0x26604c8540878b 0x3422a0c2cf0a69))) (q (q (w 0xbac26f40d1819e 0x14760e0851c8ad7 0x8e2265c2a30995 0x2ac088423985c2) (w 0x2c401080ba8223 0x15be1c684748adb 0xdb21a0c1330681 0xbc03341d183a2)) (q (w 0x83402c82308ae3 0xbc41a04573831e 0xbbe17780c68683 0x15d6151818f057d) (w 0x8b40d382090939 0x7a60f4829a8aef 0x8622bcc2030539 0x214078457b847a)))))))) (q (q (q (q (q (q (q (w 0xd3c132837281e3 0x15fe049807e8afb 0x160613282670791 0x70614981c10521) (w 0x10422c1c3930681 0x2ca208c25707de 0x11c14583b107aa 0xc241d58424808f)) (q (w 0x125426081dd0322 0xf741e980b2884b 0x16161da81b28167 0xf6e1ed840d04a9) (w 0x1002206c0a90219 0xc222c3c25f04b6 0xb8c162458981be 0x163605280be8b17))) (q (q (w 0x139a04ec09d0541 0x5ba273c1270312 0x8442bd458f8112 0x1646105822c8af7) (w 0x164e06a80d90559 0x2ba2cac4990929 0x2fa2cbc0ff0202 0x5640d840a38146)) (q (w 0x1636017858c8b33 0x12522cdc02f017d 0xd241b0459d84b2 0x16861d883d48b3f) (w 0x29408645a38a96 0x169e0f980348b4b 0x16a60538181055d 0x432088c0510221)))) (q (q (q (w 0xc141b945ab81fe 0x3c05c45ad84c6 0x9cc11e82988173 0x34606884c68533) (w 0x63c10582650459 0x16c61ed84bc8b5f 0x28605080ed017d 0x16ce05881970a29)) (q (w 0x7e40d681c50529 0x5fc0d782948b6b 0x5141b041af83f2 0x22429f45b7869a) (w 0x16e609781788a7f 0xf822ddc17f034d 0x16e22dec15d02b6 0x39416045b982c2))) (q (q (w 0x65c11840e181c2 0xefa118c437076a 0xb06133822d03ba 0xe022b7c2790add) (w 0xc3413c8165071a 0x13a60b284e88703 0x2d217cc2f906c1 0x2d605d80bf01b6)) (q (w 0x5da1a6c34d06c1 0x2a408945bf82aa 0x52c17c45c1828e 0x14e629c83dc85f3) (w 0x3ae1a380eb0241 0x2fa024c0070091 0x2d2006c007001a 0xd3c0d945c387a2))))) (q (q (q (q (w 0xde41bb81dd0b8b 0x151e17185468b8f 0x13c22d5c1450b55 0xe6c23644f18722) (w 0x4041da446d8732 0x162e186858a8203 0x960c880250351 0x6461c383990909)) (q (w 0x1122242c53108d1 0x1726223844f0b16 0x16e22e5c09308f5 0xc0c19345b981f2) (w 0x4600881aa8b9b 0x4322a5c28b0a95 0x51c1f045cf865e 0xc2c28a45d18282))) (q (q (w 0x7c03445158952 0x10360a3840c803f 0xc2208ac1150899 0x35c086430981ca) (w 0xdd42c4816a8ba7 0xe640ff829c8b13 0x175e293816a8bab 0x176617f82ed0569)) (q (w 0x10a24fc085093d 0x1102060c0c30182 0x5742eb4115822a 0x16c01180668baf) (w 0xede1db82fa8bb7 0x16f22eec06d00e1 0x79c14e45df8762 0x29415645e183d6)))) (q (q (q (w 0x7bc25745e38546 0x103a0f7c35306fa 0x11fa1bec113096a 0x47a257c45705ba) (w 0xc0419444b582c2 0x178e16985e28bcb 0xad229ac2d30a69 0x7dc14945e785c6)) (q (w 0x86010806883ef 0x922f4c08909e5 0xb4c26545eb82fa 0x132e049856e85a7) (w 0xf2a14cc08f0531 0xe541a143cb81a6 0x15be16885748687 0x6ea253c085094d))) (q (q (w 0xc3e1c2837b061e 0x12021bdc39309a9 0xb1a16bc45705ae 0x11221c2c4c10312) (w 0x113a2bac447059e 0x28426c44318862 0xdf6052837c8143 0xe4c25585e90889)) (q (w 0x17b6225843d05ce 0x170408980ab0835 0x17be02d822e8b83 0xa8414d81cf0941) (w 0xbfc2f341cf8106 0x11041cb83ac8537 0xd0a1cbc5ed05ce 0x4c427143438262)))))) (q (q (q (q (q (w 0x58407e85be875b 0x13cc04180870876 0x17b4239839b08ba 0xb7c1be443b872e) (w 0x1174233829b0912 0x10ec2398483073a 0x114a1cbc5ed072e 0xa40fa81a309f6)) (q (w 0x48e02b81228877 0x48a074c0e904d1 0x15c41cb833d0272 0x5840934269887a) (w 0x9a421e857100ae 0xe5e2c1844a84d3 0xb22239c22303d9 0xdcc0ac830309ce))) (q (q (w 0x9841c2832d0932 0xe162e885c08593 0x5a60ae81690b81 0x11ca244c1cd030d) (w 0x9a6134847385d2 0xaba250c12f0969 0xba416444b58016 0x62418182ca89c7)) (q (w 0x7b2273c233095a 0x61c10f44fb85d2 0xb7415645718672 0x10f4052810d0666) (w 0xd9c09f82f5088e 0x23c2bc857106d2 0x964225810d8536 0x6ea156c269009a)))) (q (q (q (w 0x74c03a4579830a 0xce42b880eb043e 0x9b40dd830106ce 0x9a4026810d04ee) (w 0x4e4156844b0536 0x138c03ac473088a 0x43609184e681d7 0x432156c08902d9)) (q (w 0x1d4075813904c2 0x10bc0ee820e80eb 0x2d2075c233095a 0xe64222410d814a) (w 0x574212407580ea 0x114c105857d0972 0x5642e3420f83ea 0x18421b81210382))) (q (q (w 0x824260822f00ae 0x13411182450436 0x486130828500a2 0x482107c261041d) (w 0x9a403a84e30272 0x4861d485c280eb 0xda210dc08f0ba9 0x55425984b10ae2)) (q (w 0xe6c134804d00ea 0x8203ac43f00ea 0x16c1e3402180b6 0x8bc072849884d3) (w 0x1112075c0eb095a 0xdee03a837b0486 0x9842da820f0525 0x2d21e3c051009e))))) (q (q (q (q (w 0xb2205ac0a505be 0x1d603a837b05ce 0x5c40b6815b01ed 0x1d4274844e86f7) (w 0x10be105822e80eb 0xbd405285030b49 0xd9e202836708fe 0xdf420b804d0939)) (q (w 0x1276026822088e7 0x662256c3890881 0x2fa0f5c2cb03d6 0x11a2165c0a505be) (w 0x84c19d44698116 0xa0c18744e38376 0xf0c1a984e30372 0x111c2f184488373))) (q (q (w 0xeb42aa82f5087a 0x159c22442838ad6 0x11cc19c8366861f 0x87c0be841286cf) (w 0xda41b6833905ea 0x1341b383ad827e 0x156c1ff436786fa 0x11cc2d283390666)) (q (w 0xdf402683ad014a 0xb841d6c4470667 0x144c0be84dc87ff 0xb7c2d44413831e) (w 0x58e0b1849288e7 0xfdc25283010375 0x86e13b821a8603 0x10f21fbc3110649)))) (q (q (q (w 0x167414b43338666 0x1324180820903fe 0x14da180c52d0486 0x16942a0817f0b26) (w 0xa8c16d80a505a6 0x594299856e894b 0x13a42244165888e 0xc14252416582ca)) (q (w 0x12542b783350416 0x18c0fc83de8993 0x152c105830507a2 0x63c24d84950ade) (w 0xb3c111846109f2 0x122c23b40638546 0x11dc13084c888ef 0x2942a082f506b2))) (q (q (w 0x1d422d406380c6 0x13a603a849089cf 0x18c281c0750891 0x4042524063820a) (w 0xd9a080c2650366 0x18c1b3c457095e 0xd7c21c406382ca 0x12640ac815507f6)) (q (w 0x121a21cc261092a 0x123421c84a580ea 0x594031847f08de 0x169c1904063820a) (w 0x15bc2a0830305ea 0xb3c23080a5031e 0x2ce20680b28643 0xc1c0818439866a))))))) (q (q (q (q (q (q (w 0x145c2b7849b092a 0x98426480ef059e 0xd6415d82f30642 0x4142744103867a) (w 0x41427342f38206 0x22401783c68643 0xbcc19082dd06fa 0xd9c03181650206)) (q (w 0x56409c81248207 0x126c24a80570932 0x9840b38105067a 0x40c23f848d094a) (w 0x18e0b2810500c6 0x10fa081c49509b1 0x18e03181058116 0x17041e581090a81))) (q (q (w 0x12b423b410982e2 0x6c424d412585fe 0xbfc14d848b08e2 0x10141a3837702b2) (w 0x10fa092c12504c2 0x494031415382a6 0xddc2cc849a824b 0x88c22f84f908b6)) (q (w 0x63c26e4165868e 0xc92190c49105e7 0xa4c0b881f301ce 0x9841b983030112) (w 0x5f411c81650642 0xa941ac829b0a26 0x10141a382ff0a5e 0x18c09284b1027e)))) (q (q (q (w 0x120416b8412824b 0x18c09284570536 0x496142842900c7 0x40a0b2c38709f1) (w 0x40e105834f028e 0x35406c819f0561 0x7540778103029e 0x12e40ae80890526)) (q (w 0x35622c820b0982 0x1642e080510849 0x40c04584508207 0x12e40ae857d01aa) (w 0x82c11784c10036 0x70414981d50822 0x118409283b90112 0x18c1c384f906b2))) (q (q (w 0xb6c22c8223050a 0x1574143401b88b2 0x18c1cd844081ab 0x9c21b4103850a) (w 0x53e01384ee824b 0x29c029853d0561 0xa4a053c4530302 0x68c050419f83aa)) (q (w 0x10dc27540a1892a 0xd6405341a38366 0x113a053c01b05ba 0x93411682dd0142) (w 0x29c270820b0522 0x40c1428063070e 0xeec08180890036 0x702050c1030112))))) (q (q (q (q (w 0x28608180a10112 0x14c035853d0a89 0x9e16e81a3004e 0xac2029c0a508d1) (w 0x35414a81c3037e 0x96c044802700a6 0xe1c050826104be 0x40c142806306b2)) (q (w 0x67a00dc01b05ba 0x3b426c402784c2 0x13cc1078495001a 0x1640448293004e) (w 0x111a029c261045e 0xc241b9401b8036 0x8240f281a88143 0x8ca053c495031e))) (q (q (w 0x12540c783310a96 0xd640fa828681ab 0x17220cfc1c10526 0x704152849500a6) (w 0x141419c836a80a7 0x934029415782ae 0x10f4148819f0416 0x592029c1030036)) (q (w 0x14c14280630446 0x8ac1d3822082cb 0xbc2798069009a 0xa1419e8223048a) (w 0x40c044805302ca 0x10440d0859080a7 0x9c14882930382 0x9140ab8074804f)))) (q (q (q (w 0xbfc19e82230472 0x6e029801b050a 0x82c1e8840304ad 0x1002029c49501aa) (w 0xcb410583d30b5a 0xfb206ac49501aa 0x15bc28b83df01c6 0x69c005818281c7)) (q (w 0xfe42c3400b8356 0xa540d381c50016 0x63c2dd80e28017 0xcc411282be8207) (w 0x45e095811682af 0x6c05b80d5089d 0x3520b2c4ad0382 0x59428140d58382))) (q (q (w 0x5640f784e282cb 0xf0c02e813f055a 0x1760b28353070e 0x67e27780ab0969) (w 0xa4c00d80b700a5 0x1aa029c3590522 0x704149843b078e 0x14c232805d0922)) (q (w 0x152a029c07502ca 0x8ac21b80090816 0x261eb806500d6 0x24028804f0461) (w 0x55c18582c28013 0x108c0048331044a 0x2a004c3df0366 0x97c130818f0206)))))) (q (q (q (q (q (w 0x240fc805304b6 0x97c130801b016e 0x964242805304b6 0x1242004c05304c2) (w 0x96413080090a62 0x6c08b807500a6 0x4bc0aa84b68013 0x22400d84410106)) (q (w 0x2e2ba80098012 0xbfc16a855508e1 0x1d2029c0090016 0x14e0298359022a) (w 0x9a02ec2d50921 0x14bc02e808904c2 0x2c029800906b2 0x2600d811700ea))) (q (q (w 0x13240c082670201 0x29429a81c70b66 0x28a005c35905a6 0xfe40fe818301e6) (w 0x6fc1ef84010812 0x99c13281a90356 0x63c122802f014e 0x118c005833d0446)) (q (w 0x115c031846d0322 0x154110400b8012 0x91401781a902fa 0x115c19e8223031e) (w 0x120416b800b0012 0xffc21f400b8012 0x104c005843d0732 0x11240458239087a)))) (q (q (q (w 0x6e049829c8017 0x1112013c21304f9 0x128400540098012 0xdc424d40538882) (w 0xf0c271405d8ade 0x172031c44f06a6 0x24e151818f0a96 0xdcc0cb832f0165)) (q (w 0x5740ad85110952 0x8b42b484388147 0x131a053c2bd0466 0xc1c206856900b2) (w 0xde407784e50976 0x18a059c4e50222 0x18e00483990436 0x128c106840d0bbd))) (q (q (w 0x71c08440f3845e 0x2a403082af0a82 0xcdc2de85d1070a 0x3cc02c82290762) (w 0xdbc05382c3032e 0x5740ad82a30146 0x28e1b8856e80c3 0x40cf805102d1)) (q (w 0x615180a300c2 0xb4253804700d1 0x89c0324047810a 0xd1c083810b066e) (w 0x4fc0a08369084e 0xa8c0b7816d0a3e 0x21423d843280c3 0x99c13280610106))))) (q (q (q (q (w 0x41cc80b304b2 0x15a42d0400186b2 0x1762b9805d0126 0x174030c029054d) (w 0x6a202ec0b7031e 0xb42538047001e 0xc1c12c85cb086a 0x10b42b785950a2e)) (q (w 0x402e808b0546 0x14c0048063016e 0x62ba84470016 0x2602d81970465) (w 0x3e0c785730b45 0x112400585d90001 0x404580748003 0x2e16d84468003))) (q (q (w 0x6e4023c0010895 0x11c141844080a7 0x22406a4047887e 0x116427c846105a2) (w 0x165202ec22308b6 0x1a402b844f0a92 0x6aa031c02f0112 0x96c1d5840103f2)) (q (w 0x144058806304be 0x63c2f48517009e 0x18e223802f05b2 0x16c1d883d50169) (w 0xbc027805101d6 0x121c24885e904c2 0x14c222805d00c6 0x48c0344053808e)))) (q (q (q (w 0xe4c22e8139005e 0x11c000808902ce 0xe4c241404780a6 0x10fc0008053008e) (w 0x11641688332808f 0xe641d640538732 0x14e023805305b2 0x116c1ca82df0665)) (q (w 0x4029848f090e 0x73c1804053808e 0x11441ca8243005e 0x11c029846708ca) (w 0x22c03a808b0002 0x14e09580c6808f 0x176108823d0469 0x93a02fc05f09f9))) (q (q (w 0x1d62798063809a 0xd12045c3a30b71 0x4221409385e2 0xe741aa846a8147) (w 0x41a1844a814f 0x7440f481ba8163 0x8f42bd81550136 0x2fa059c39d0886)) (q (w 0x29401784d101b6 0x2c405380b2816b 0x31400e8066814f 0x22407683cc8163) (w 0x52c0a185808167 0x5c29283dc817f 0x4c00a82c2818b 0xf8a009c56900d2))))))))) (q (q (q (q (q (q (q (q (w 0x21427f40d580aa 0x22e04a808a81b7 0xcea075c0f9018d 0x7241ed40ed8422) (w 0x4061f583e881e7 0xcea081c27f0375 0x9ec0814107868e 0x4260be85188207)) (q (w 0x10fa088c1e70335 0x25414f411587e2 0x10fa088c2350222 0x52408a41178a9e) (w 0x129c2194115827e 0x87c2f583a48247 0x17ba09cc209041a 0x9541d8820b04ca))) (q (q (w 0x5062038051009e 0x4420a1c5e10331 0x272088c39104e2 0xea204ec3a3040e) (w 0x3841e74157809e 0x8c00740e18546 0xbac255400f8052 0x59616c82f282bb)) (q (w 0x59e09883a10a11 0x5a6011801900d1 0x5be06c80d302e1 0x3d20c1c0910089) (w 0xec41f3805b003e 0x5b406e83e107b2 0xb842cd401f82e2 0x65e09a80ea8323)))) (q (q (q (w 0x17920d0c02d0359 0x14b41de41a3840a 0x6a20dcc02f0112 0x8c1d541bf8326) (w 0x6642a340238052 0x28605083768053 0x7d41b981dd034d 0x7d4147419984c6)) (q (w 0xe3c18841c184c6 0xcfa0e2c3230652 0x1440ab41c78746 0x8b4198854a82af) (w 0xc5414b41cf8466 0xbc23e41d58626 0x774029843c83bb 0x6240be84150896))) (q (q (w 0xadc1628313062e 0x14e17182b5058e 0x1b6036826d0afd 0x37c0f082490989) (w 0x7240b5837706ea 0x52425e834907ea 0x3740e183c881bf 0x14940b8816d06ca)) (q (w 0x7242614017802e 0xd2425e83610b12 0x7841a483630492 0xab20b5c51b092e) (w 0x153422141e1822a 0xb542e441e58002 0x6e103801a83cf 0xe3413c84750865))))) (q (q (q (q (w 0x5b42228083010a 0x794226811503c2 0x69a0f7c1590882 0xff40ec82fb0302) (w 0x76400883aa8303 0x82c10683c90302 0x107c1df8233045a 0xf840f183dd0b02)) (q (w 0x39607283be8023 0xe3c0b14181892e 0x17e139805e82c7 0x672007c02f001d) (w 0xb3c00941118222 0x3e409780c68027 0x67617a859e818f 0x282078c14b01e1))) (q (q (w 0x171421581b304ca 0xd2c12483628143 0x7f617582408297 0x75e0ec81d7077d) (w 0x1aa0ecc2cf06fd 0x602032c065024a 0x10dc291412584c2 0x5fc28e81ac8303)) (q (w 0x8162ce829c82ff 0x16c2106c2690769 0xa5205fc265017e 0x158c2354017802e) (w 0x6cc2c381f6841f 0x4a6094843e83ef 0x57a10dc281087d 0x35c089422587e6)))) (q (q (q (w 0x892113c14d0b3e 0x17441bd422587b2 0x8fc0f6422981d2 0xc4c15a422b85ca) (w 0xb94162822b09ae 0x8b619783f48457 0x836028804f0419 0x43a117c5db0b81)) (q (w 0x834032422d845a 0xe001843e80cb 0x1114173839f0955 0x8ce16f8416841b) (w 0xb9c0f6823f09a9 0x13440b48120846b 0x13c028802f05be 0x62c008412180d6))) (q (q (w 0xe84220416989b2 0x2940904235846a 0x8d2090c02f0112 0x6e621e820d0372) (w 0x11e422a81210005 0x83411582bb0372 0x141c2214121846a 0x48609082e70266)) (q (w 0x48411182e703d9 0x6e60a482328243 0x862106c25b085d 0xec2115c211047e) (w 0x174c1b040498092 0x54421f4233829a 0x25c07e852882a3 0x87619c821c846b)))))) (q (q (q (q (q (w 0x6dc04680390bb9 0x10e01980428073 0x10fa06ac0d5087d 0x52425f405580aa) (w 0x8e61288290836f 0x9060ac838b0925 0x5c41fa80cf0b9d 0x10fa067c14702de)) (q (w 0x4b421f41198232 0x46e08d843e825b 0x10fa09ac135087d 0x2f421f412b8256) (w 0x51e29d843e817b 0x10fa124c553087d 0x14c21f4197832e 0x5cc287859e80a7))) (q (q (w 0x52c0794173827e 0xec2079c4bd0b3e 0x13c11482d90ada 0x8a6017806b00a2) (w 0xfd4126c1c905f5 0x78c20f814906c6 0x8a404f80e9019a 0xf2204fc3490112)) (q (w 0x29412642298276 0x32e06585ab0b6e 0x8b2109c2130375 0x5cc0bb422d8292) (w 0xe3413a417382f2 0x5a61a48168849b 0x8a200ac0150769 0x94c12880d3019a)))) (q (q (q (w 0xfd404485d702e2 0x8a61a48149097a 0x12e2127c25d0471 0x2b41d783b301ca) (w 0xbec0e08419083a 0x56c0f140ad86ba 0xc1413381de81cb 0x1c00a415b83ae)) (q (w 0x10f2003c1ad034e 0x75c2bb401581f2 0xbc421e41a784ce 0x75e26584328383) (w 0x77e0428089088a 0x125c1838305017d 0x1fa05fc34906ea 0x49a03fc081023a))) (q (q (w 0x156403f407b80f6 0x19c037800d0272 0xb84017803f01ce 0x10f402b80330086) (w 0x4b422580550256 0xdc019803e801b 0x4ac006806d0376 0x19e03d8070801b)) (q (w 0x91c1ed818b034d 0x19c01b806d8376 0xde225843d05c2 0xdc03b809900d9) (w 0x46c21e800d05c2 0x4ac096844b00aa 0xcc037803e801b 0x3413b803b00fe))))) (q (q (q (q (w 0x46c1b1859f0392 0xd241038055022a 0x113c22684430866 0x4ac0ef808301aa) (w 0x4140448085022e 0x6ea006c089088a 0xa01bc26b04de 0x7cc0d0403f85a6)) (q (w 0xe8c04e82970866 0xbd42cf81150882 0x5f401b823d056a 0x112416a844f0a02) (w 0x932033c1fd0896 0x1742bc811103de 0x9c4108823d004e 0xb12036c1fd0896))) (q (q (w 0x137c226806703aa 0x140411e8037056a 0x19c2c5806c80cf 0x7740c4805c80cf) (w 0x10f40be8185006e 0x7f4225806705da 0xdc2448298806f 0x41cb8046806f)) (q (w 0x440c7816880bb 0x99c079401181de 0xbe42cf85d70022 0xa140458441022a) (w 0x4a2033c2db0692 0x28408f83d7021a 0xbc0ee81650316 0x9616d802502c2)))) (q (q (q (w 0x175c0b580e50141 0x59408a82f90316 0x10f4012844103ba 0x10f2012c34900ce) (w 0x24c224806782ca 0x9422581210486 0x113422381bd02fa 0xdc221818500ba)) (q (w 0x24c033830e804b 0x127c0eb405d8486 0x112c0f7812700ae 0x94227817d00ba) (w 0x17601b84430882 0x174033c09509e1 0x960e68025089e 0x10f4224818f03b9))) (q (q (w 0xbac17682e30896 0xb1c224405d82fa 0x112c0ee8189031e 0x1740be843d02ce) (w 0x17406380370886 0x940c380370886 0x1be012818680db 0x113417a81150b3d)) (q (w 0x110417584df056a 0xad203dc06f00da 0x113408a805d033a 0x112a02ec4410002) (w 0xdc221805d00f6 0x57201bc06f00da 0x9c0dd405d871a 0x17422581ef049a))))))) (q (q (q (q (q (q (w 0x1b40378037089e 0x4fc1b64025804a 0x3e4220808902e2 0xde012844501ce) (w 0x61c24481b507ed 0x11240ec82f5006e 0xeba01bc44702fa 0x14dc20c825d01de)) (q (w 0x72414a405d85fa 0x3840ed805d0386 0xdc1cd84410112 0x76415480d70546) (w 0x111c226817d0892 0x10f40128445089e 0x111c0be8449007e 0x9422284430a9a))) (q (q (w 0x105c21e4037889a 0x68c09f815305d2 0x5f41cd80fd03a2 0x12e429384c480db) (w 0x1104125858f06ea 0x6640de843300da 0x3b40c383470096 0x111c0be80370576)) (q (w 0x1114221854d089e 0xde005844d004a 0x77421e84db0351 0xb1c02581890866) (w 0x1b6012844502fa 0x2d40dc80d90a85 0x105c0c882b10b56 0x10f4001804b014a)))) (q (q (q (w 0x111c0be806d05d2 0x2c0128445006e 0x2c402b82368007 0x1be108804d042e) (w 0x1c403e80770475 0x25c061804100de 0x66c0e98211046a 0x8e2020c0fb036a)) (q (w 0xf9c1ef806f8296 0x38408a817101ea 0x10422040718112 0xbdc15480d700e2) (w 0xa8c080848906fe 0x5f40258433030e 0x9422284470892 0x7142204041887a))) (q (q (w 0x10cc07d80710082 0x1224080804b036a 0xaa406b82a3030e 0xdfc17b82f5087a) (w 0x11240be8025088a 0xc224803f088e 0x11140be80370016 0xe2218447004a)) (q (w 0x10f201bc23f0125 0x11140be8037007e 0x4842248447004a 0xe22180030896) (w 0x98409d824f0511 0x166427540378692 0xfe220808903c2 0x10cc01f80fd0305))))) (q (q (q (q (w 0xcc0e9844d0096 0x2dc0c38489008e 0xc012844502fa 0x63c27d84488067) (w 0x244022801d0352 0x1224019843d01f2 0x5f4025843303a6 0x88c0c38025088a)) (q (w 0x404071403f8006 0x32417484490546 0x6c41068069003a 0x34c06e82f7006e) (w 0x15940e5815901ce 0x1104044811503c2 0x5f4000844d007e 0xc0128445088e))) (q (q (w 0x10ca000c033087a 0x7406480fb005a 0x112c019843d05e2 0x42422440338002) (w 0xcc000844b0242 0xb4422440018006 0xb3422384310067 0x111c0908032806f)) (q (w 0xb242ba40338002 0xb3401b80330896 0x9422280030002 0x45406384408003) (w 0x1134170843d0b3e 0x415a82f509be 0x4dc0754003859a 0x4cc18f82ee8067)))) (q (q (q (w 0xb6421e80378682 0xc22581210892 0xe00082cd056a 0xc00082a503cd) (w 0x454120816c807f 0x10f401984410112 0x112c013857905b2 0xc22785c9007e)) (q (w 0x111416684df089a 0xe00082a5004a 0x417580370569 0x13340b28442804f) (w 0x110404f844f0716 0x94222817d02ce 0x11340908449054a 0x10f400082eb09be))) (q (q (w 0x1b2013c249004e 0x112c000800305c6 0x6fc1da4037804e 0x46c02780510046) (w 0x94409f81b30802 0x16b4269859f04a6 0x110201fc04d0692 0x10609f8115078a)) (q (w 0x8c146828b00d1 0x6cc2008007076a 0xd94080825304a2 0x14402083610656) (w 0x113c0258433009e 0xdc22482f5007e 0x5f401284450006 0x3dc0a3843c800f)))))) (q (q (q (q (q (w 0x5441fe84410aca 0x94c128832b0202 0x4fc1b2834d06c2 0x13417a80070236) (w 0x111400180370892 0x782003c17d004a 0x54402b84410a92 0x94222828d09d6)) (q (w 0x41c1b14023887a 0x84408d813f0046 0xd2c2ab80048047 0xed420f81b304a2) (w 0x7e4011804f00a2 0x1cc221818d0326 0xbb421e816503ba 0xdc2248007056a))) (q (q (w 0x94222817d009a 0x415280270896 0x1cc21e40058006 0x2b415a81c305da) (w 0x51422784d305ea 0xa9425f814d0082 0xc000804b0866 0x1e012844502fa)) (q (w 0xfe039828d09e5 0x74035828d0359 0x10f417680fb0192 0x12c2198007007e) (w 0x11140be80030002 0x2241ab4007804a 0xbb407d84410192 0xfc08b843d026a)))) (q (q (q (w 0xbd408a8364807f 0xbb40cb82b50882 0x110c02a80228083 0x10421e816500e6) (w 0x10cc2248007007e 0xc0be804b006e 0x1401284450002 0x62408185508007)) (q (w 0x28c21e821103ba 0x5f4001844d0bb2 0x9c2258001030a 0x111404480748003) (w 0x10f400084410af6 0x144c02384428007 0xe22680030002 0xa1a002c16f00b9))) (q (q (w 0xa54149800784ba 0x6bc00282ab034a 0x112415180e103b6 0x7407d80c905d2) (w 0x2c253806b0866 0x113c02f84450112 0x111c220800303ca 0x18c22680010a26)) (q (w 0xc22683970002 0x140518396800b 0xca001c44d0006 0x8042e6400585e2) (w 0xd1c0dd815906ea 0x554235821506be 0x28c1cd80310346 0x1422580f90192))))) (q (q (q (q (w 0x76c0038294803b 0x21c0fd83fb035e 0xec06040078546 0x5ec1aa831b0376) (w 0x12cc235848b012e 0x10cc07c839b02aa 0x741748449000e 0x111c002844b0016)) (q (w 0x29c22280010a26 0x10a002c44d0006 0x103a003c20103e2 0x8040038327059a) (w 0xd5417a804d0376 0x4142458097041e 0x111c07e84b308d6 0x10f41cd80010a26))) (q (q (w 0xac296820e800f 0x11141cd8001010e 0x1c219843d014e 0x16001844d000a) (w 0xc0028389089d 0x405e4003889a 0x1e16f80b4800b 0x175a00ec2cf0a29)) (q (w 0x6540ad40238692 0x9e16d817e804b 0x10f2009c2a30025 0xba421e402b85da) (w 0xce099843c8063 0x111201bc12f0879 0xac15b403b80be 0xd8419784f4807f)))) (q (q (q (w 0xada020c2b905ea 0x4115404385d6 0x16ac00c80d0808b 0x29427b80070596) (w 0x2bc2244007805e 0x51408582e30176 0x111c02082b7029a 0x13cc275804f000e)) (q (w 0x53c1088001005e 0x114225800305c2 0x660188430800f 0x1612023c13d0881) (w 0x170400b804f04a6 0xa8c00981db033e 0x37403780190892 0x111c0058171055a))) (q (q (w 0x5240038229007e 0xc00080470112 0x1e01d80450896 0x71c0f482130431) (w 0x2e1d180010136 0x13415082070245 0x136200bc0010442 0x16041db85c10012)) (q (w 0xe3422780230582 0xcd407f808f002e 0x44c06b835b0392 0x1340db822d021e) (w 0x2c22081490442 0x1c22180030002 0x8c11783b68013 0x10cc07f84cb089e)))))))) (q (q (q (q (q (q (w 0x43c08980d70392 0x5240db822d094e 0x2e00384430006 0x58400a803702f1) (w 0x5200bc113014a 0x4fc0bb80e70b1a 0x5e0b082db002e 0xee15b831d0571)) (q (w 0xc6c2cf8067089d 0x4fc15b82b905ea 0x5c223803b02ee 0xe8c001800102c2) (w 0x112c0058441012a 0xefa005c0090486 0x96409f859f06a2 0x132c00d835f089e))) (q (q (w 0xe8c001820701fa 0x39c16580148037 0xefc1818172808b 0x19c14e844f04b2) (w 0x6ea023c3a30006 0x11402381ff0406 0x6c2198039005a 0x26c026844702c2)) (q (w 0x814224401b8016 0xadc15c850d0636 0x50c00d821f0412 0x110c00083a30136) (w 0x6e005804d000e 0x82424a850d0891 0xc0a480010082 0x4201cc0070886)))) (q (q (q (w 0x8c2cf82f90392 0x9e42278349097a 0x96401c844705b6 0x11040a48143053a) (w 0x90c22580030036 0x4600480070886 0xb6c2db803d0b55 0x3c406d8447003e)) (q (w 0x10cc020802d010a 0x7fc10182070426 0x13c028800103e6 0x6c22081490016) (w 0x110c121844b0006 0x37a00fc009000e 0x167c0e485bd017e 0xaca011c149097a))) (q (q (w 0x34c22381910056 0x50401182f901ae 0x12f42cf82f50392 0x441c6844f0692) (w 0x11040a4808f003e 0xc000800b0036 0x24121844b050a 0x142a004c0070886)) (q (w 0x86422482090362 0x110c0008029048a 0x2e004833d000e 0x4122849d002d) (w 0x24046833d000e 0x5840b1800b088e 0x128c119400b871e 0xfcc0ab83d900b6))))) (q (q (q (q (w 0x125c092834902be 0x89c112401184c2 0x125c09285ab0022 0x1104005844f04c2) (w 0x1c2218009088a 0x16c25140118006 0x88200bc10f0836 0x4fc00b804d048a)) (q (w 0x2a4055803702ea 0x400a803f088e 0x125c0ac8125067a 0x2c2278261011a) (w 0x111400180070886 0xc640b940158012 0xadc15c803b0636 0x4400a80a5088e))) (q (q (w 0x125c1818159011a 0x2c22782610ac2 0x2422280030002 0x2e22080070886) (w 0x112c0b08131023d 0x1482005c4410016 0x53c05985170b2e 0x10c2238089014a)) (q (w 0x1c22180010023 0xc0058009088a 0x73a00ac1210892 0xa4c0fa81b307ae) (w 0x94c01f844705a2 0x157c227826109da 0x540e0818f00f2 0x111400580890002)))) (q (q (q (w 0x48422480030012 0x4401980070886 0x110c00081210892 0x24222800b000e) (w 0x32c06240118006 0x13c1d883ab01ee 0x840a7841f0842 0x7da00ac14900ca)) (q (w 0xf9c06280f504a6 0x13c0ab83ab076a 0x52403785c100a2 0x5e29f80dd0112) (w 0x5c00980190891 0x37400a803f088e 0x8a4267853f019e 0x2c04480110896))) (q (q (w 0x2422280010006 0x1102003c0070886 0x92422540098436 0x1c002400b800e) (w 0x4616d800a800b 0x4e018800503d9 0x7410582310855 0x562b9818f01c6)) (q (w 0xfbc0d983c10301 0x6ac1f580150b5e 0x15cc1f28061001e 0x11241518007031e) (w 0x110c00180110026 0x52007c00b000a 0xf94239803507d6 0x10c422482a3031e)))))) (q (q (q (w 0x1422180030022 0x4e223800f0016 0x15410e81eb0705 0x14ac1868381048a) (w 0x14003833d0002 0x113c223800f0016 0x1241f040138026 0x3a406682f90a72)) (q (w 0x16408c81290882 0x842798069009a 0x142218011000e 0x3c01780030692) (w 0x3400440118576 0x1612008c0070022 0x15cc01285af08e6 0x4422482a30b66))) (q (w 0xc009802f004e 0x3c00580050886 0x2e40344003888e 0xbc006802109e6) (w 0x14c22481650012 0x40038003007e 0x50886 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1885739 : (runProg 5 (evenMask 217) (s1885739,get4 s1885739 0) p1885739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h58 h59 h64 h76 h78 h79 h81 h91 h100 h106 h110 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u14 := (R u78 Z671 78)
  have u17 := (R u81 Z830 81)
  have u21 := Z1042
  have u85 := Z1043
  have u86 := (R u85 (R u81 Z1061 81) 85)
  have u87 := (R u85 (R u81 Z1065 81) 85)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u33 := (R u81 Z3991 81)
  have u97 := (R u81 Z3992 81)
  have u53 := (R u81 Z4007 81)
  have u117 := (R u81 Z4008 81)
  have u82 := (R u85 (R u81 (R u65 Z862 65) 81) 85)
  have u83 := (R u85 (R u81 (R u65 Z868 65) 81) 85)
  have u89 := (R u85 (R u81 (R u65 Z873 65) 81) 85)
  have u113 := (R u85 (R u81 (R u65 Z875 65) 81) 85)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1885739 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u120 Z2047 120),Z3665,(R u1 Z3 1)⟩,⟨(R u79 Z774 79),(R u79 Z2427 79),Z4134,(R u79 Z774 79)⟩,⟨(R u57 Z1245 57),(R u120 Z2793 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z1728 36),(R Z3262 u123 123),(R u36 Z1728 36),(R u36 Z1728 36)⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3818,(R u12 Z149 12)⟩,⟨Z896,(R Z2487 u110 110),Z896,Z896⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u120 Z2906 120),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨(R u36 Z1824 36),(R u120 Z3308 120),(R u36 Z1824 36),(R u36 Z1824 36)⟩⟩,⟨⟨Z403,Z2255,(R u81 Z3988 81),Z403⟩,⟨Z1033,(R (R Z2616 u59 59) u179 179),Z1033,Z1033⟩,⟨Z1501,(R (R Z3100 u122 122) u123 123),Z1501,Z1501⟩,⟨(R u37 Z1907 37),Z3417,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨(R u12 Z566 12),Z2388,Z4033,(R u12 Z566 12)⟩,⟨(R u21 Z1140 21),(R u36 Z2667 36),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u91 (R u79 Z1585 79) 91),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u91 (R u79 Z1585 79) 91),(R u91 (R u79 Z1585 79) 91)⟩,⟨(R u37 Z1972 37),Z3524,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2064,Z3690,(R u1 Z38 1)⟩,⟨(R u12 Z796 12),Z2439,Z4145,(R u12 Z796 12)⟩,⟨Z1296,(R (R Z2829 u53 53) u56 56),Z1296,Z1296⟩,⟨Z1765,Z3294,Z1765,Z1765⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z2185,Z3824,(R u36 (R u12 Z156 12) 36)⟩,⟨Z901,Z2560,Z901,Z901⟩,⟨(R u91 Z1421 91),(R u120 Z2911 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u164 164),Z3319,(R (R (R u36 Z1842 36) u44 44) u164 164),(R (R (R u36 Z1842 36) u44 44) u164 164)⟩⟩,⟨⟨(R u1 Z415 1),(R u37 Z2278 37),(R u81 Z4004 81),(R u1 Z415 1)⟩,⟨(R (R Z1038 u82 82) u83 83),(R (R Z2645 u83 83) u123 123),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1513,(R u57 Z3106 57),Z1513,Z1513⟩,⟨(R u37 Z1913 37),Z3428,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z2408 u15 15),Z4049,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z1187,(R u120 Z2680 120),Z1187,Z1187⟩,⟨Z1609,(R (R Z3207 u110 110) u122 122),Z1609,Z1609⟩,⟨(R u101 Z1986 101),Z3547,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u121 (R u106 Z2093 106) 121),Z3746,(R u1 Z90 1)⟩,⟨(R u79 Z811 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4153,(R u79 Z811 79)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2858 u87 87) u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u36 Z1774 36),Z3300,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩,⟨⟨(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3868,(R (R (R (R Z189 u66 66) u67 67) u76 76) u100 100)⟩,⟨Z946,(R (R Z2567 u58 58) u178 178),Z946,Z946⟩,⟨(R u91 Z1427 91),(R u57 Z2926 57),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z1879 37),Z3325,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u12 Z473 12),Z2332,Z4017,(R u12 Z473 12)⟩,⟨(R u21 Z1078 21),(R u36 Z2650 36),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u78 Z1538 78),(R u57 Z3118 57),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R u101 Z1937 101),Z3500,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R u78 Z719 78) u110 110),Z2414,Z4072,(R (R u78 Z719 78) u110 110)⟩,⟨Z1196,(R u120 Z2691 120),Z1196,Z1196⟩,⟨(R (R (R Z1632 u28 28) u64 64) u160 160),Z3231,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z1632 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z2000 101),Z3602,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3810,(R u1 Z102 1)⟩,⟨(R u78 Z818 78),(R Z2483 u110 110),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R (R (R Z1338 u82 82) u89 89) u122 122),(R u120 Z2896 120),(R (R (R Z1338 u82 82) u89 89) u122 122),(R (R (R Z1338 u82 82) u89 89) u122 122)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u100 100),(R u120 Z3304 120),(R (R (R Z1813 u67 67) u97 97) u100 100),(R (R (R Z1813 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R Z2220 u123 123),Z3910,(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨Z1001,(R (R (R Z2592 u82 82) u113 113) u122 122),Z1001,Z1001⟩,⟨(R Z1446 u76 76),(R u121 Z2940 121),(R Z1446 u76 76),(R Z1446 u76 76)⟩,⟨(R u101 Z1895 101),Z3372,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u12 Z516 12),Z2382,Z4026,(R u12 Z516 12)⟩,⟨(R u21 Z1085 21),(R u36 Z2657 36),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨Z1553,Z3158,Z1553,Z1553⟩,⟨(R u37 Z1961 37),Z3517,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R u79 Z763 79),(R u79 Z2418 79),Z4125,(R u79 Z763 79)⟩,⟨(R u120 Z1226 120),Z2771,(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨Z1657,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1657,Z1657⟩,⟨(R u36 Z2022 36),Z3635,(R u36 Z2022 36),(R u36 Z2022 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u120 Z2051 120),Z3666,(R u1 Z5 1)⟩,⟨Z777,(R u79 Z2428 79),Z4138,Z777⟩,⟨(R (R Z1256 u17 17) u27 27),Z2806,(R (R Z1256 u17 17) u27 27),(R (R Z1256 u17 17) u27 27)⟩,⟨(R (R Z1737 u33 33) u42 42),(R Z3263 u123 123),(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z2170,Z3820,(R u36 (R u12 Z150 12) 36)⟩,⟨Z897,(R u57 Z2490 57),Z897,Z897⟩,⟨(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R u120 Z2908 120),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123)⟩,⟨(R u36 Z1825 36),(R u120 Z3310 120),(R u36 Z1825 36),(R u36 Z1825 36)⟩⟩,⟨⟨Z404,(R u106 Z2261 106),(R u81 Z3998 81),Z404⟩,⟨Z1035,(R (R Z2618 u59 59) u179 179),Z1035,Z1035⟩,⟨Z1504,(R (R Z3101 u122 122) u123 123),Z1504,Z1504⟩,⟨(R u37 Z1908 37),Z3418,(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩,⟨⟨(R u12 Z570 12),Z2390,Z4041,(R u12 Z570 12)⟩,⟨(R u21 Z1142 21),(R u120 Z2674 120),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R u79 Z1589 79),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u37 Z1974 37),Z3525,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z2076 57),Z3697,(R u1 Z39 1)⟩,⟨(R u79 (R u78 Z805 78) 79),Z2444,Z4146,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1305,(R (R Z2830 u53 53) u56 56),Z1305,Z1305⟩,⟨(R u36 Z1770 36),(R u120 Z3295 120),(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩,⟨⟨(R u12 Z158 12),Z2188,Z3825,(R u12 Z158 12)⟩,⟨Z903,(R (R Z2562 u58 58) u178 178),Z903,Z903⟩,⟨(R u91 Z1422 91),(R u57 Z2923 57),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u164 164),Z3321,(R (R (R u36 Z1843 36) u44 44) u164 164),(R (R (R u36 Z1843 36) u44 44) u164 164)⟩⟩,⟨⟨(R u1 Z421 1),(R u37 Z2281 37),(R u81 Z4012 81),(R u1 Z421 1)⟩,⟨(R u21 Z1046 21),(R (R (R Z2646 u83 83) u113 113) u123 123),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1515,(R u57 Z3111 57),Z1515,Z1515⟩,⟨(R u37 Z1914 37),Z3430,(R u37 Z1914 37),(R u37 Z1914 37)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z2409,Z4069,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z1188,(R u120 Z2684 120),Z1188,Z1188⟩,⟨(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z3209 u110 110) u122 122),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z1628 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1995 101),Z3548,(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u121 (R u106 Z2096 106) 121),Z3747,(R u1 Z91 1)⟩,⟨(R u79 Z812 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4167,(R u79 Z812 79)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2887 120),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u36 Z1775 36),(R u120 Z3301 120),(R u36 Z1775 36),(R u36 Z1775 36)⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u81 Z3899 81),(R (R (R (R Z191 u66 66) u67 67) u76 76) u100 100)⟩,⟨(R (R Z957 u17 17) u27 27),(R (R Z2588 u113 113) u122 122),(R (R Z957 u17 17) u27 27),(R (R Z957 u17 17) u27 27)⟩,⟨(R u91 Z1429 91),(R u57 Z2927 57),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3326,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z2343,Z4019,(R (R Z484 u14 14) u42 42)⟩,⟨(R u21 Z1080 21),Z2651,(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1539,(R u121 Z3132 121),Z1539,Z1539⟩,⟨(R u101 Z1938 101),Z3501,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R (R u78 Z723 78) u110 110),(R u79 Z2415 79),Z4076,(R (R u78 Z723 78) u110 110)⟩,⟨Z1199,(R Z2697 u100 100),Z1199,Z1199⟩,⟨Z1643,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1643,Z1643⟩,⟨Z2011,Z3608,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3811,(R u1 Z103 1)⟩,⟨(R u78 Z819 78),(R Z2484 u110 110),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u120 Z2897 120),(R (R (R Z1339 u82 82) u89 89) u122 122),(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u100 100),(R u120 Z3305 120),(R (R (R Z1814 u67 67) u97 97) u100 100),(R (R (R Z1814 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R u79 Z335 79),(R Z2222 u123 123),Z3915,(R u79 Z335 79)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2594,(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u21 Z1449 21),(R (R (R u121 (R (R Z2945 u89 89) u113 113) 121) u122 122) u123 123),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3376,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨(R u12 Z521 12),Z2383,Z4027,(R u12 Z521 12)⟩,⟨(R u21 Z1130 21),(R u36 Z2661 36),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1557,Z3166,Z1557,Z1557⟩,⟨(R u37 Z1969 37),Z3519,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u79 Z764 79),(R u79 Z2421 79),Z4126,(R u79 Z764 79)⟩,⟨(R u120 Z1227 120),(R (R Z2776 u53 53) u56 56),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨Z1658,(R Z3258 u123 123),Z1658,Z1658⟩,⟨(R u36 Z2029 36),Z3641,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u120 Z2053 120),Z3668,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z794 12),Z2435,Z4140,(R u12 Z794 12)⟩,⟨Z1288,Z2823,Z1288,Z1288⟩,⟨(R u106 Z1755 106),Z3291,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨(R u36 Z151 36),Z2181,Z3821,(R u36 Z151 36)⟩,⟨Z898,Z2541,Z898,Z898⟩,⟨(R (R u91 (R Z1392 u83 83) 91) u123 123),(R u120 Z2909 120),(R (R u91 (R Z1392 u83 83) 91) u123 123),(R (R u91 (R Z1392 u83 83) 91) u123 123)⟩,⟨(R u36 Z1831 36),Z3317,(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨Z405,(R (R Z2274 u76 76) u100 100),(R u81 Z4000 81),Z405⟩,⟨(R (R Z1036 u82 82) u83 83),(R (R (R Z2642 u83 83) u113 113) u123 123),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1507,(R (R Z3102 u122 122) u123 123),Z1507,Z1507⟩,⟨(R u37 Z1910 37),Z3422,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z2394,Z4043,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1144 21),Z2675,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R Z1983 u167 167),Z3545,(R Z1983 u167 167),(R Z1983 u167 167)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z2080 57),Z3742,(R u1 Z43 1)⟩,⟨(R u79 (R u78 Z806 78) 79),Z2450,Z4147,(R u79 (R u78 Z806 78) 79)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2837 120),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u36 Z1771 36),(R u120 Z3298 120),(R u36 Z1771 36),(R u36 Z1771 36)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3854,(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z908 u17 17),(R (R Z2563 u58 58) u178 178),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u91 Z1424 91),(R u57 Z2924 57),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u164 164),Z3322,(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u36 Z1844 36) u44 44) u164 164)⟩⟩,⟨⟨Z459,(R u37 Z2284 37),(R u81 Z4014 81),Z459⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2647,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1518,(R u57 Z3112 57),Z1518,Z1518⟩,⟨(R u101 Z1932 101),Z3496,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R u79 Z2412 79),Z4070,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1193,(R u120 Z2686 120),Z1193,Z1193⟩,⟨(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z3210 u110 110) u122 122),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z1629 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1996 101),Z3551,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u121 Z2102 121),Z3752,(R u1 Z92 1)⟩,⟨(R u79 Z813 79),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u79 Z813 79),(R u79 Z813 79)⟩,⟨(R (R (R Z1336 u82 82) u89 89) u122 122),(R u120 Z2888 120),(R (R (R Z1336 u82 82) u89 89) u122 122),(R (R (R Z1336 u82 82) u89 89) u122 122)⟩,⟨Z1782,Z3302,Z1782,Z1782⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z2217 u123 123),Z3901,(R (R Z272 u5 5) u14 14)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R Z2589 u82 82) u113 113) u122 122),(R (R Z962 u17 17) u27 27),(R (R Z962 u17 17) u27 27)⟩,⟨Z1431,(R u57 Z2928 57),Z1431,Z1431⟩,⟨(R u101 Z1889 101),Z3327,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u106 (R u78 Z504 78) 106),(R (R Z2351 u14 14) u42 42),Z4024,(R u106 (R u78 Z504 78) 106)⟩,⟨(R u21 Z1081 21),(R u36 Z2655 36),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u78 Z1542 78),(R u121 Z3137 121),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R u37 Z1959 37),Z3505,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u79 Z757 79),Z2416,Z4077,(R u79 Z757 79)⟩,⟨(R Z1205 u56 56),Z2753,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1653,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1653,Z1653⟩,⟨(R u36 Z2016 36),Z3610,(R u36 Z2016 36),(R u36 Z2016 36)⟩⟩⟩,⟨⟨⟨Z141,(R (R u106 Z2167 106) u122 122),Z3816,Z141⟩,⟨Z823,(R Z2485 u110 110),Z823,Z823⟩,⟨(R u91 Z1373 91),(R u120 Z2898 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z3306,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩⟩,⟨⟨(R Z375 u136 136),(R u106 Z2250 106),(R u81 Z3982 81),(R Z375 u136 136)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2613,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u21 Z1458 21),Z3052,(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨Z1905,Z3412,Z1905,Z1905⟩⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z2385,Z4031,(R (R Z538 u15 15) u27 27)⟩,⟨(R u21 Z1131 21),Z2662,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨Z1562,Z3178,Z1562,Z1562⟩,⟨(R u37 Z1970 37),Z3521,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u79 Z765 79),(R u79 Z2424 79),Z4132,(R u79 Z765 79)⟩,⟨(R u120 Z1228 120),(R (R Z2777 u53 53) u56 56),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1712,(R Z3259 u123 123),Z1712,Z1712⟩,⟨(R Z2035 u56 56),Z3661,(R Z2035 u56 56),(R Z2035 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u120 Z2057 120),Z3670,(R u1 Z37 1)⟩,⟨(R u12 Z795 12),Z2437,Z4141,(R u12 Z795 12)⟩,⟨Z1293,Z2824,Z1293,Z1293⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R u120 Z3292 120),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩⟩,⟨⟨(R u12 Z155 12),Z2183,Z3823,(R u12 Z155 12)⟩,⟨Z899,Z2548,Z899,Z899⟩,⟨(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R u120 Z2910 120),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u164 164),Z3318,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R (R u36 Z1839 36) u44 44) u164 164)⟩⟩,⟨⟨(R u1 Z408 1),Z2276,(R u81 Z4002 81),(R u1 Z408 1)⟩,⟨(R (R Z1037 u82 82) u83 83),(R (R (R Z2644 u83 83) u113 113) u123 123),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1511,Z3105,Z1511,Z1511⟩,⟨(R u37 Z1911 37),Z3427,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z2399,Z4047,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z1182,(R u120 Z2678 120),Z1182,Z1182⟩,⟨Z1606,(R (R Z3205 u110 110) u122 122),Z1606,Z1606⟩,⟨(R u101 Z1985 101),Z3546,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z2086 u33 33) u42 42),Z3743,(R u1 Z44 1)⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4151,(R u79 (R u78 Z807 78) 79)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2840 120),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R u36 Z1773 36),(R u120 Z3299 120),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3866,(R u36 (R u12 Z161 12) 36)⟩,⟨Z943,(R (R Z2565 u58 58) u178 178),Z943,Z943⟩,⟨(R u91 Z1425 91),(R u57 Z2925 57),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u37 Z1873 37),Z3323,(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩,⟨⟨(R u12 Z462 12),(R Z2325 u110 110),(R u81 Z4016 81),(R u12 Z462 12)⟩,⟨(R u21 Z1077 21),Z2649,(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R Z1525 u14 14),(R u57 Z3117 57),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u101 Z1934 101),Z3498,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u78 Z705 78),Z2413,Z4071,(R u78 Z705 78)⟩,⟨Z1194,Z2688,Z1194,Z1194⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z3226,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u101 Z1998 101),Z3557,(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u106 Z2158 106),Z3756,(R u1 Z99 1)⟩,⟨(R u78 Z817 78),(R Z2482 u110 110),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u120 Z2889 120),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨Z1785,Z3303,Z1785,Z1785⟩⟩,⟨⟨(R u78 Z288 78),(R Z2219 u123 123),Z3908,(R u78 Z288 78)⟩,⟨Z989,(R (R (R Z2591 u82 82) u113 113) u122 122),Z989,Z989⟩,⟨Z1438,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1438,Z1438⟩,⟨(R u101 Z1891 101),Z3328,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z512,(R (R Z2354 u14 14) u42 42),Z4025,Z512⟩,⟨(R u21 Z1083 21),Z2656,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u78 Z1545 78),(R u121 Z3143 121),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u37 Z1960 37),Z3506,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨(R u79 Z761 79),(R u79 Z2417 79),Z4078,(R u79 Z761 79)⟩,⟨(R Z1206 u56 56),Z2770,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z1656,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1656,Z1656⟩,⟨Z2020,Z3613,Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3817,(R u12 Z146 12)⟩,⟨Z894,Z2486,Z894,Z894⟩,⟨(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R u120 Z2900 120),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123)⟩,⟨(R u36 Z1819 36),(R u120 Z3307 120),(R u36 Z1819 36),(R u36 Z1819 36)⟩⟩,⟨⟨Z401,(R u106 Z2252 106),(R u81 Z3984 81),Z401⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2615 u59 59) u179 179),(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨Z1500,(R (R Z3099 u122 122) u123 123),Z1500,Z1500⟩,⟨(R u37 Z1906 37),Z3413,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z2387,Z4032,(R u91 (R u79 Z557 79) 91)⟩,⟨(R u21 Z1133 21),(R u36 Z2663 36),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R (R Z1574 u15 15) u27 27),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z1574 u15 15) u27 27),(R (R Z1574 u15 15) u27 27)⟩,⟨(R u37 Z1971 37),Z3522,(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u79 Z772 79),(R u79 Z2426 79),Z4133,(R u79 Z772 79)⟩,⟨(R u57 Z1242 57),(R u120 Z2790 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z1724 36),(R Z3260 u123 123),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u120 Z2045 120),Z3663,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1885739 ok1885739)

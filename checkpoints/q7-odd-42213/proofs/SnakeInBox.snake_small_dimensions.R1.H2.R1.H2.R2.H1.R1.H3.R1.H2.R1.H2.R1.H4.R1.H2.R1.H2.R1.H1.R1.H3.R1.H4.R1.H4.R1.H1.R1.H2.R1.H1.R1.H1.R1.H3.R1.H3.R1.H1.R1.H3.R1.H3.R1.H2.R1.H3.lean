import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2506950 : Store4 := (node (node (node (node (node (lf 57349) (lf 62125695639569) (lf 14832853147) (lf 3178785)) (node (lf 9731956871) (lf 2089151) (lf 1153045214564909264) (lf 3211631)) (node (lf 101165137297544) (lf 1794253) (lf 62129856897103) (lf 15033983072)) (node (lf 127005875364007) (lf 1008921229322190992) (lf 17114783959) (lf 127005875364007))) (node (node (lf 2483101701) (lf 3959857203) (lf 123709890928845) (lf 3195179)) (node (lf 1204243) (lf 1859779) (lf 9003074085041039229092) (lf 15771762704)) (node (lf 120956615032972) (lf 14832771277) (lf 140203773452463) (lf 15772336214)) (node (lf 101716168335497) (lf 1744981) (lf 999516) (lf 101716168335497))) (node (node (lf 4764803079) (lf 34638307581975) (lf 123710025195735) (lf 3178821)) (node (lf 1220755) (lf 1026932878448541828) (lf 131407143297191) (lf 11274715176)) (node (lf 1859747) (lf 4058707078566841466894) (lf 141303419363537) (lf 17047576702)) (node (lf 1925295) (lf 52232641470487) (lf 9445881518900173848766) (lf 1925295))) (node (node (lf 2751537159) (lf 1515689) (lf 9371954918371161194702) (lf 3162451)) (node (lf 1499287) (lf 1035941177349128326) (lf 1925347) (lf 15301640244)) (node (lf 25841275035655) (lf 6510223437) (lf 2007267) (lf 25841275035655)) (node (lf 12819243183) (lf 9076798001593970114710) (lf 3350935) (lf 12819243183)))) (node (node (node (lf 1106053) (lf 97318524493969) (lf 1810525) (lf 3326241)) (node (lf 13892706439) (lf 17114325167) (lf 1594330349893869602) (lf 3252619)) (node (lf 118759605043336) (lf 1925327) (lf 69826438291535) (lf 16107724912)) (node (lf 1384489) (lf 1728595) (lf 16577650871) (lf 1384489))) (node (node (lf 4630683653) (lf 92484965266054652776169490) (lf 1008927827197329612) (lf 3326251)) (node (lf 1812127763) (lf 5167947781) (lf 9003074085041038983332) (lf 426019)) (node (lf 122058542629014) (lf 13758931085) (lf 9372026984762365821102) (lf 126458870415456)) (node (lf 128104447385737) (lf 50583239802900) (lf 69827243663423) (lf 128104447385737))) (node (node (lf 9597689991) (lf 34088551759894) (lf 140202833862871) (lf 3293509)) (node (lf 1745045) (lf 6912860231) (lf 9076843046387410583718) (lf 117659019165736)) (node (lf 29139809902597) (lf 14027448463) (lf 8892402629997261095088) (lf 29139809902597)) (node (lf 7315234853) (lf 47834259308566) (lf 17249067233) (lf 7315234853))) (node (node (lf 9740061023700435124228) (lf 1564735) (lf 53332689952801) (lf 3211615)) (node (lf 14429905047) (lf 5436399625) (lf 62129722662989) (lf 17046683700)) (node (lf 56627600613383) (lf 7584096337) (lf 2023651) (lf 56627600613383)) (node (lf 16040452263) (lf 15101272277) (lf 3227925) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 132503030849681) (lf 53332555767885) (lf 3260709)) (node (lf 26940249612297) (lf 1515697) (lf 59930162520101) (lf 92368640737296)) (node (lf 155037179789339) (lf 1679437) (lf 13503584177088541343790) (lf 125358553464916)) (node (lf 26940786647049) (lf 6107619411) (lf 1007675) (lf 26940786647049))) (node (node (lf 13221568645) (lf 3557179412) (lf 53332690001999) (lf 3326257)) (node (lf 10403094675) (lf 55531042086981) (lf 56631493189671) (lf 14228414548)) (node (lf 19328139297) (lf 6376005711) (lf 62129856946225) (lf 126459138850916)) (node (lf 8560118005452542083208) (lf 9003002018649834406084) (lf 69827176546366) (lf 8560118005452542083208))) (node (node (lf 11208351879) (lf 9076653869361651925158) (lf 17114603743) (lf 3162443)) (node (lf 47832446984211) (lf 6912794631) (lf 128108608659625) (lf 15771959336)) (node (lf 55528894275589) (lf 16040845519) (lf 1007699) (lf 55528894275589)) (node (lf 7449485359) (lf 119311441649815) (lf 3187075) (lf 7449485359))) (node (node (lf 9731907717) (lf 1432213954964701238) (lf 53332622835744) (lf 3195235)) (node (lf 12282159239) (lf 5369282568) (lf 62129722466349) (lf 123157516910646)) (node (lf 88859811084653856798556166) (lf 101553901350691461298487312) (lf 2056403) (lf 88859811084653856798556166)) (node (lf 8781505959783715618958) (lf 6241869907) (lf 3277079) (lf 8781505959783715618958)))) (node (node (node (lf 1597587) (lf 16174686353) (lf 12839366271999406669900) (lf 3227943)) (node (lf 936828446616682632) (lf 140750240546992) (lf 59380406698020) (lf 116557896908816)) (node (lf 1269909) (lf 6241755205) (lf 132507192058031) (lf 139652204838996)) (node (lf 26391030824968) (lf 14698586323) (lf 139654822969562) (lf 26391030824968))) (node (node (lf 7231862348606289805445) (lf 1499191) (lf 69825364418639) (lf 3277119)) (node (lf 46732801122323) (lf 117111747289221) (lf 56631426072614) (lf 15436374118)) (node (lf 811043) (lf 5302181903) (lf 62129789599792) (lf 15772467302)) (node (lf 483373) (lf 9003002017000365523092) (lf 9445881521099734106334) (lf 483373))) (node (node (lf 13356032135) (lf 9076653868811560468630) (lf 140202699579599) (lf 3293515)) (node (lf 1237139) (lf 127008023109831) (lf 131957033582760) (lf 1597492)) (node (lf 92370051022980) (lf 6510223439) (lf 679987) (lf 92370051022980)) (node (lf 4228243471) (lf 8191327264458147414166) (lf 3260675) (lf 4228243471))) (node (node (lf 1207006484530044932) (lf 1564855) (lf 141302345474257) (lf 3178861)) (node (lf 14563860617) (lf 745551) (lf 132507057823949) (lf 131953610063926)) (node (lf 100616656707719) (lf 132506252353741) (lf 1728691) (lf 100616656707719)) (node (lf 62125695688721) (lf 4501428942933745877018) (lf 3195163) (lf 62125695688721))))) (node (node (node (node (lf 155653) (lf 11215841098488869093392) (lf 16846151899) (lf 3211553)) (node (lf 11745239183) (lf 12819292335) (lf 1153045214430691536) (lf 3285391)) (node (lf 118757323341960) (lf 1925325) (lf 62129856897071) (lf 15302418532)) (node (lf 127005875298439) (lf 1080978823360118928) (lf 17114783927) (lf 127005875298439))) (node (node (lf 4630585349) (lf 3557187603) (lf 15101305045) (lf 3244331)) (node (lf 1543675923) (lf 1613893) (lf 8707908163813707907236) (lf 131951059927056)) (node (lf 14966513807) (lf 15906513101) (lf 131407143362735) (lf 131955757547606)) (node (lf 128104447402121) (lf 51132995624981) (lf 884828) (lf 128104447402121))) (node (node (lf 2617434119) (lf 34088551858214) (lf 140202833862875) (lf 3195205)) (node (lf 14295408787) (lf 1026937276495052932) (lf 9076870068535266394310) (lf 100066832859176)) (node (lf 1351717) (lf 14027448519) (lf 132507191877809) (lf 139654083887216)) (node (lf 15704899746) (lf 52232641372183) (lf 9408965512754617893054) (lf 15704899746))) (node (node (lf 1140924421) (lf 4228341811) (lf 1843297) (lf 3227987)) (node (lf 1761431) (lf 1035945575395639430) (lf 2056427) (lf 15435874356)) (node (lf 56628003282983) (lf 7583965261) (lf 2007251) (lf 56628003282983)) (node (lf 16040468655) (lf 123709622509781) (lf 3211529) (lf 16040468655)))) (node (node (node (lf 1204357) (lf 132503030849705) (lf 53332555817045) (lf 3178789)) (node (lf 13892968591) (lf 1564849) (lf 15504023779) (lf 3187075)) (node (lf 1269787) (lf 1794243) (lf 69826438291503) (lf 17047249022)) (node (lf 26940786663461) (lf 5839167571) (lf 2056315) (lf 26940786663461))) (node (node (lf 4630814725) (lf 12282388627) (lf 1826911) (lf 3178801)) (node (lf 3422740499) (lf 6778691653) (lf 1892455) (lf 1335348)) (node (lf 122058542629006) (lf 15906611405) (lf 9372022478413690945710) (lf 15772418144)) (node (lf 128105521160329) (lf 46734747664404) (lf 69827243532351) (lf 128105521160329))) (node (node (lf 10134560903) (lf 279253416822489110) (lf 15101321431) (lf 3342661)) (node (lf 14295408773) (lf 5302181895) (lf 9076870068535266164902) (lf 123156577386536)) (node (lf 55528894308389) (lf 14966972615) (lf 9445818464107209818288) (lf 55528894308389)) (node (lf 1433647) (lf 51682885550102) (lf 17248952545) (lf 1433647))) (node (node (lf 9731907719) (lf 69823216705591) (lf 53332555735073) (lf 3318163)) (node (lf 12282159251) (lf 5436383241) (lf 62129722662957) (lf 13087719478)) (node (lf 56628540203047) (lf 6510223377) (lf 2023635) (lf 56628540203047)) (node (lf 12819226767) (lf 123159866687700) (lf 3277077) (lf 12819226767)))) (node (node (node (lf 1335431) (lf 11879653521) (lf 6510321749) (lf 3309861)) (node (lf 2951623176328392572936) (lf 2105529) (lf 55531981545509) (lf 9664102416)) (node (lf 1269907) (lf 5436448837) (lf 13503584176538181550126) (lf 126458065109076)) (node (lf 26391030841380) (lf 5839151123) (lf 8523833435) (lf 26391030841380))) (node (node (lf 13221601413) (lf 29140413874196) (lf 69825498701911) (lf 3162419)) (node (lf 14161191059) (lf 55531042021381) (lf 61029808136231) (lf 14362632278)) (node (lf 303139) (lf 7449747535) (lf 62129722499121) (lf 15772450916)) (node (lf 8560118009301034123400) (lf 8117540287063797563540) (lf 69827176415294) (lf 8560118009301034123400))) (node (node (lf 13355835527) (lf 9076653869361651925142) (lf 140202699612375) (lf 3195211)) (node (lf 47832446984199) (lf 56630687948871) (lf 132506789404841) (lf 131952670539816)) (node (lf 88255274378863047984037892) (lf 16040714383) (lf 1007667) (lf 88255274378863047984037892)) (node (lf 4228243495) (lf 135804653068487) (lf 3195139) (lf 4228243495))) (node (node (lf 11342520453) (lf 1432213954964701230) (lf 53332488618016) (lf 3228003)) (node (lf 14429642887) (lf 5369266184) (lf 7315693645) (lf 125356540198966)) (node (lf 88859811120685952352403462) (lf 132506252353743) (lf 2056371) (lf 88859811120685952352403462)) (node (lf 1450033) (lf 8255152219) (lf 3293463) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 1080961229026295952) (lf 123709890978005) (lf 3309863)) (node (lf 936845489248256140) (lf 1614019) (lf 55531914428452) (lf 117657408552976)) (node (lf 1269901) (lf 7315497029) (lf 140203907735759) (lf 123159664394326)) (node (lf 97318121824421) (lf 14295916691) (lf 8255283293) (lf 97318121824421))) (node (node (lf 1105927) (lf 34638307680295) (lf 12913153249393756520526) (lf 3309887)) (node (lf 46732801122309) (lf 125907840311429) (lf 60480052314150) (lf 1925283)) (node (lf 1351843) (lf 7449862223) (lf 62129655382064) (lf 131956831289446)) (node (lf 483375) (lf 9003002018649834291348) (lf 9445881521099734106302) (lf 483375))) (node (node (lf 7305658333200028598407) (lf 12416639145) (lf 14967038159) (lf 3342667)) (node (lf 12282159251) (lf 118211393151111) (lf 131957033566376) (lf 14227767348)) (node (lf 125355399856260) (lf 7583965263) (lf 67076786634802) (lf 125355399856260)) (node (lf 7449600047) (lf 9076798002144061571222) (lf 3293443) (lf 7449600047))) (node (node (lf 9731940485) (lf 17114325175) (lf 1013431976714764496) (lf 3309933)) (node (lf 14564139159) (lf 181425459019852) (lf 131957302051020) (lf 139650191573046)) (node (lf 127005875314855) (lf 123709085556881) (lf 9224480056518695862450) (lf 127005875314855)) (node (lf 26941055115281) (lf 14967087323) (lf 3277083) (lf 26941055115281))))) (node (node (node (node (lf 155655) (lf 11216124826914795126800) (lf 16846119067) (lf 3244321)) (node (lf 13892722831) (lf 140200551833775) (lf 1859683) (lf 3309935)) (node (lf 118759605059732) (lf 1695939) (lf 69826572574799) (lf 15436636262)) (node (lf 6715398561535624495238) (lf 1080987069898670224) (lf 16577781975) (lf 6715398561535624495238))) (node (node (lf 1409392645) (lf 3959873587) (lf 15101305037) (lf 3260715)) (node (lf 3422724115) (lf 5704884293) (lf 9003056068993060733092) (lf 139647641436176)) (node (lf 104463940632718) (lf 14832738501) (lf 9372026984762366017710) (lf 139652339056726)) (node (lf 128104984289445) (lf 51132995510293) (lf 2089087) (lf 128104984289445))) (node (node (lf 4764917767) (lf 34088551858198) (lf 15101321435) (lf 3227973)) (node (lf 14295408787) (lf 1630279) (lf 9076870068535266394278) (lf 13087604776)) (node (lf 29140078370853) (lf 14966989007) (lf 141303419347177) (lf 29140078370853)) (node (lf 3288703013) (lf 51682885648454) (lf 141304358904033) (lf 3288703013))) (node (node (lf 2751537157) (lf 8254906427) (lf 53332690051153) (lf 3277139)) (node (lf 12282159239) (lf 5436399685) (lf 1941613) (lf 1925172)) (node (lf 30239321546759) (lf 5436448785) (lf 2007219) (lf 30239321546759)) (node (lf 12819226791) (lf 14564384981) (lf 3260685) (lf 12819226791)))) (node (node (node (lf 1335429) (lf 11879702673) (lf 6510321755) (lf 3195173)) (node (lf 927837190414786694) (lf 2105535) (lf 1876069) (lf 3219847)) (node (lf 155035032051730) (lf 1925339) (lf 69826438094895) (lf 117661971955796)) (node (lf 22542605918217) (lf 6107603027) (lf 1040507) (lf 22542605918217))) (node (node (lf 10000343173) (lf 29140480991253) (lf 53332690034775) (lf 3211569)) (node (lf 5570224147) (lf 5704818693) (lf 61029808365639) (lf 12215148598)) (node (lf 122058542596238) (lf 1695823) (lf 1974385) (lf 131956428636256)) (node (lf 6789194545579406164104) (lf 50583239688212) (lf 69826438225983) (lf 6789194545579406164104))) (node (node (lf 11208302727) (lf 100617327796375) (lf 140202833862863) (lf 3227975)) (node (lf 14295408773) (lf 6912925767) (lf 9076870067985174806694) (lf 125355600674856)) (node (lf 55528088969221) (lf 16040714439) (lf 9445818464106941382832) (lf 55528088969221)) (node (lf 3288719399) (lf 122610110881991) (lf 141304291786976) (lf 3288719399))) (node (node (lf 92918464454791) (lf 69823216672815) (lf 53332622934096) (lf 3342687)) (node (lf 14429642899) (lf 5369282628) (lf 7584194637) (lf 116560447045686)) (node (lf 56628540137479) (lf 7583965201) (lf 2023603) (lf 56628540137479)) (node (lf 16040583343) (lf 1794139) (lf 3326229) (lf 16040583343)))) (node (node (node (lf 1597575) (lf 16174686377) (lf 6510321741) (lf 3326245)) (node (lf 114908697059465) (lf 2105521) (lf 59930162274341) (lf 100065222246416)) (node (lf 1794203) (lf 6241787981) (lf 140203907735783) (lf 15772319828)) (node (lf 22542538801160) (lf 12470404365078758055954) (lf 8523833403) (lf 22542538801160))) (node (node (lf 11074183301) (lf 29140413874196) (lf 69825498701903) (lf 3211583)) (node (lf 7748434236364146507923) (lf 11953940565911115702276) (lf 60480052543558) (lf 15033720928)) (node (lf 319523) (lf 6375989319) (lf 62129789829200) (lf 131956697071716)) (node (lf 8560118009301034107016) (lf 9003002018649834406036) (lf 69826371108926) (lf 8560118009301034107016))) (node (node (lf 11208417415) (lf 9076626847213796245654) (lf 14967070935) (lf 3244363)) (node (lf 1252030384766599174) (lf 56630687883271) (lf 132506789388457) (lf 139649252048936)) (node (lf 88255274414894044026257412) (lf 8781650092566125265038) (lf 811091) (lf 88255274414894044026257412)) (node (lf 3154436111) (lf 122609976533143) (lf 3227907) (lf 3154436111))) (node (node (lf 11342585993) (lf 1432213954964668462) (lf 123710025212121) (lf 3309923)) (node (lf 14429905047) (lf 647245) (lf 7315693613) (lf 126456051843126)) (node (lf 100617059377319) (lf 123709085573265) (lf 1859795) (lf 100617059377319)) (node (lf 26941189333009) (lf 6376087635) (lf 3326231) (lf 26941189333009)))) (node (node (node (lf 1089541) (lf 1466419) (lf 15101305051) (lf 3326247)) (node (lf 936845489248256136) (lf 1630403) (lf 59380406452260) (lf 123154966773776)) (node (lf 14832328845) (lf 7315628109) (lf 140203907735727) (lf 125358687682646)) (node (lf 92919941079177) (lf 14698602707) (lf 8188166236) (lf 92919941079177))) (node (node (lf 1543577607) (lf 34638307680279) (lf 12913288357932669026382) (lf 3326271)) (node (lf 1243022085866012676) (lf 125908377182341) (lf 131407277777095) (lf 16107462768)) (node (lf 1368227) (lf 6375989263) (lf 132507192107241) (lf 139653412798566)) (node (lf 1342104577880981538) (lf 1761367) (lf 9445881521099733975230) (lf 1342104577880981538))) (node (node (lf 1122313) (lf 1515703) (lf 17114587351) (lf 3178833)) (node (lf 14429642899) (lf 127008023044231) (lf 1941739) (lf 14362001460)) (node (lf 1368103) (lf 62128917192783) (lf 2023669) (lf 1368103)) (node (lf 4058562945784431820814) (lf 9076770979996205891734) (lf 3318163) (lf 4058562945784431820814))) (node (node (lf 13758505101) (lf 1564847) (lf 1153045214564942040) (lf 3342701)) (node (lf 14563844233) (lf 1695949) (lf 1957999) (lf 14228676692)) (node (lf 127004935774343) (lf 132505178579089) (lf 16443547861) (lf 127004935774343)) (node (lf 62125695672361) (lf 14832853203) (lf 3293467) (lf 62125695672361))))) (node (node (node (node (lf 1161947396767268868) (lf 11879702697) (lf 9224371956933029675162) (lf 3293473)) (node (lf 11745222791) (lf 17114325175) (lf 6913040483) (lf 3342703)) (node (lf 118759605059720) (lf 1794255) (lf 69826572574767) (lf 1925315)) (node (lf 8486285992611741450374) (lf 1080987069898653840) (lf 16577781943) (lf 8486285992611741450374))) (node (node (lf 2483200005) (lf 3691405331) (lf 14832804045) (lf 3309867)) (node (lf 5570207763) (lf 6778626117) (lf 9003074083391570215076) (lf 11275624488)) (node (lf 122056126677134) (lf 15906480325) (lf 8855513644349823500462) (lf 125359358771296)) (node (lf 128105521160357) (lf 50583239802948) (lf 69827243663455) (lf 128105521160357))) (node (node (lf 4765048839) (lf 30239925518358) (lf 123710025162959) (lf 3260741)) (node (lf 1220741) (lf 5839118407) (lf 8781695141208057757862) (lf 116559507521576)) (node (lf 55528357437477) (lf 16040730831) (lf 9445818464107210014896) (lf 55528357437477)) (node (lf 7315267629) (lf 51682885648406) (lf 17249067249) (lf 7315267629))) (node (node (lf 2751602697) (lf 549473243359494170) (lf 53332690051105) (lf 3178845)) (node (lf 14429642887) (lf 4765294601) (lf 7584194661) (lf 16107044916)) (node (lf 56628540153895) (lf 62128917192781) (lf 2056439) (lf 56628540153895)) (node (lf 11745419407) (lf 15101272279) (lf 3178773) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 16174686383) (lf 6241869909) (lf 3227941)) (node (lf 1187857) (lf 17248542905) (lf 59930162520133) (lf 10939924496)) (node (lf 155037179535378) (lf 1053962173398220994) (lf 13503521126143398363182) (lf 123159530176596)) (node (lf 26940786663433) (lf 5704933395) (lf 1007707) (lf 26940786663433))) (node (node (lf 11074084997) (lf 3557179428) (lf 69825498701915) (lf 3260721)) (node (lf 3025491222364862709779) (lf 6778560517) (lf 61029808365607) (lf 1597603)) (node (lf 19327623184) (lf 5436465223) (lf 62129856946257) (lf 139653010145376)) (node (lf 8560118009301034123428) (lf 121510599237829) (lf 69827176546398) (lf 8560118009301034123428))) (node (node (lf 13355786375) (lf 7010591510958326464662) (lf 15101321423) (lf 3342663)) (node (lf 1237015) (lf 5839052807) (lf 132506789404901) (lf 126455112319016)) (node (lf 55528894341157) (lf 13893165199) (lf 1007715) (lf 55528894341157)) (node (lf 4228259887) (lf 135804250415303) (lf 3162371) (lf 4228259887))) (node (node (lf 11342520455) (lf 1432179320012849198) (lf 53332622934048) (lf 3162467)) (node (lf 118209782145171) (lf 4698177544) (lf 7584194605) (lf 117659958689846)) (node (lf 88858040197222780681601030) (lf 62128917192721) (lf 2056419) (lf 88858040197222780681601030)) (node (lf 16040452239) (lf 6376104027) (lf 3211543) (lf 16040452239)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 6241820749) (lf 3211559)) (node (lf 792713258540826760) (lf 17248493745) (lf 59380406698052) (lf 13087408144)) (node (lf 10403094669) (lf 7315529805) (lf 132507192058063) (lf 131955623329876)) (node (lf 26391030841352) (lf 14430150867) (lf 17114816731) (lf 26391030841352))) (node (node (lf 13221798021) (lf 3557064724) (lf 69825364451415) (lf 3244351)) (node (lf 1220629) (lf 125908377247941) (lf 60480052543526) (lf 15302156388)) (node (lf 417827) (lf 7449731143) (lf 62129789829168) (lf 139653278580836)) (node (lf 385069) (lf 9002984002601856041108) (lf 141304358985951) (lf 385069))) (node (node (lf 13355901063) (lf 9076653869361651826838) (lf 17114587355) (lf 3260747)) (node (lf 1252047976952643590) (lf 12027736550504854511622) (lf 128108541542568) (lf 12214255668)) (node (lf 125905424130181) (lf 1712209) (lf 811059) (lf 125905424130181)) (node (lf 7449468967) (lf 9076798002144061571270) (lf 3252619) (lf 7449468967))) (node (node (lf 756683911430455428) (lf 12819292335) (lf 123709890961617) (lf 3342691)) (node (lf 118209782145159) (lf 745549) (lf 13429734148748914294828) (lf 15772074038)) (node (lf 127005338443943) (lf 132505178595473) (lf 1859763) (lf 127005338443943)) (node (lf 62125695688745) (lf 8255168603) (lf 3162395) (lf 62125695688745)))) (node (node (node (lf 1409359877) (lf 3691421747) (lf 14832853205) (lf 3162411)) (node (lf 936845489248239752) (lf 1728707) (lf 9003074085041039229124) (lf 125353990062096)) (node (lf 1220749) (lf 14027432133) (lf 140203773452495) (lf 126458199326806)) (node (lf 97318121824393) (lf 14430134419) (lf 999532) (lf 97318121824393))) (node (node (lf 2617319431) (lf 30239992635415) (lf 12913288357382577635406) (lf 3350935)) (node (lf 1243039678052057092) (lf 954875284410613892) (lf 135805324288167) (lf 17046986878)) (node (lf 1466531) (lf 7449731087) (lf 132507192107217) (lf 16108052592)) (node (lf 1433763) (lf 52232641470535) (lf 9445881521099197104318) (lf 1433763))) (node (node (lf 1140924423) (lf 12416639145) (lf 17114587343) (lf 3211601)) (node (lf 1237127) (lf 963883583311200390) (lf 1958123) (lf 15033172020)) (node (lf 30239724216359) (lf 53331750412305) (lf 2056437) (lf 30239724216359)) (node (lf 11879702695) (lf 9076798002144061472918) (lf 3326211) (lf 11879702695))) (node (node (lf 112159850864772) (lf 17114325167) (lf 1153045214564942032) (lf 3162479)) (node (lf 14564139145) (lf 1679555) (lf 69826572574823) (lf 14362894422)) (node (lf 100617059360903) (lf 1080987069898670284) (lf 17114783975) (lf 100617059360903)) (node (lf 62125695672337) (lf 16846135515) (lf 3326235) (lf 62125695672337))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x95a3a2c2cd0789 0x16ca127c24f0ada 0xe2c1e342578b1a 0x16742a883a68e8f) (w 0x1d2e13f81c28e93 0x120a3a6c5510b65 0xca403f474f8b92 0x160422c83d680ff)) (q (w 0x1d4616683ca8653 0x128e25185610951 0x6f4136815f0485 0x175c305862302a6) (w 0x1c2e785d50ba2 0x15b42bb84c48953 0x1d5627f85b08ea7 0x1d5e2b585710b71))) (q (q (w 0xc3a3acc5530489 0xf1a3adc44f088a 0x158c1d9475d8ab2 0x87c12243b38776) (w 0x1d7e1c583a88777 0x1d86071858107b5 0x6a3b1c58d0b41 0xf7a3b2c0d901be)) (q (w 0x70a1ecc3d90ad6 0x121c25a43df84fa 0x1da613081068ecf 0x1b2a3b5c68d0ca5) (w 0x11f23b6c6c707d2 0x1dc6228876f8b92 0x94a3b9c287049d 0x1dde2c18775850e)))) (q (q (q (w 0x1de612e82610d85 0x16ba3bdc58904a5 0x87c119477d8b1a 0x1e0622583da8eff) (w 0xf143c1c5510b5d 0x1e1e2c685b08f0b 0x3522fcc68d0bf1 0x17bc06b47898bde)) (q (w 0x8400f877e8f17 0x7640ea82428f1b 0x7662ee85f283ab 0x19622eec2610d81) (w 0x6f417d86270cd6 0xce419f87848be7 0xcfe14082988673 0x18a60de85e10c51))) (q (q (w 0x93a3c2c58304a5 0x1e4613c878f82f2 0x4b23c9c0c10201 0x8ac12947958502) (w 0x1e662ab849a8f2f 0x1b6a3b0c45d0ec1 0x17842fa479b8192 0x1e7608980b48beb)) (q (w 0xf623cfc27904a5 0x164c2d947a18896 0x15ac2bc82548f47 0x189e31381bc8f4b) (w 0xc3a3d3c4510901 0x120c1a583fb064a 0x11443ca47a98902 0x1acc37f87648f2b))))) (q (q (q (q (w 0x162412a476581c6 0x1eae09e813f0d5a 0x16623d6c4e70b45 0x100e0e084030b6e) (w 0x25a2dbc0c70211 0x1dac3404117822e 0xbb23d7c50f05f6 0x1a242ea47b18546)) (q (w 0x1ed600386230f67 0x19523dbc4090771 0x1ece17d80070f66 0x19523dcc21f045d) (w 0x153c24c47bb8d12 0x1efe21983c48f7b 0x177a3e0c21f0485 0x155424b45df8bc2))) (q (q (w 0x52c0c945e1874e 0x1f161c583c48f87 0x126a3e3c58d0b39 0x139c37c47c98296) (w 0xda423947cb8de6 0x1f3e277859e8f9b 0xe9a3e8c3df0531 0x175400347d38556)) (q (w 0x15641d445d58bae 0xaac37045d78466 0x1f5e27285488fab 0x70a3ecc31b0b39) (w 0x70a3edc13d0302 0xda417847dd82ee 0x1ed63da81bc8fbf 0x12923f0c3690da5)))) (q (q (q (w 0xda417647e38546 0x188e31181bc8fcb 0x125a3f3c5570485 0x195417d47e98a9e) (w 0x1fae2a885a08cab 0x45420347ed874e 0x1a3f7c59708ae 0x4a22e7c5d10b9e)) (q (w 0x9ec2dd45d18226 0x1fce27181c28fe3 0x91a3fac21f048d 0xaf425247f78ab2) (w 0x1fee2ac83c88ff3 0x6523fec4e70b39 0x154c2d047ff8296 0x17de34585f69003))) (q (q (w 0xeca401c32b0761 0x33c0964805857a 0x1b2421986d4900f 0x202e062879c9013) (w 0x40204cc0710131 0x44c092480d819e 0x20461cb83da901f 0x204e067805d0201)) (q (w 0x1dae17d876b0cd1 0x1ec04c443f887e 0x20560f3808c8133 0x128240bc44b08f5) (w 0xeca193c4a5064e 0x139425048198546 0x20761cb83b69037 0x207e11985570931)))))) (q (q (q (q (q (w 0x20862a683230a8d 0xf24411c5550969 0x209e27f85ae904b 0x86a414c5210385) (w 0x129a415c29903c6 0x121c25b482d8546 0x190e3468642905f 0x17ca418c34d0a51)) (q (w 0x12e2419c5090a16 0x122c26248358aaa 0x20e60268106906f 0x20ee14c82770385) (w 0x20ec41ec20f0385 0x1b64372875a907f 0x21061b984808eb7 0x1202421c44b0901))) (q (q (w 0x120a223c373088e 0x11f2422c379084a 0x167a423c441083a 0xb14266484989ce) (w 0x412426c4fd1097 0xeca016c107005a 0xdb4179484f8812 0x214e0ef829890a3)) (q (w 0x12e242ac18104a1 0x12d242bc487059a 0x20d41e4485989fa 0x1d8a42ec2cd10b7) (w 0x9ec128485f8812 0x20d41e248618b06 0x1c4a431c2cd106b 0x1c8a432c71709fe)))) (q (q (q (w 0xb341e44867859a 0x7860f081c290d3 0x1362435c4ff0ef9 0xa8c179486d899a) (w 0xa640f185ba90df 0x177c00348718e96 0x133c2c284c88bbf 0x19c17948738916)) (q (w 0x21de1b6853a90eb 0x214e13b885304a1 0x12ea43cc18304a9 0x20c096487b859a) (w 0x21fe14281c290fb 0x2152440c4e50a95 0x13fc29b48838b0e 0x221e27e85c2910b))) (q (q (w 0xa0c12781e70259 0x222e0ef824e9113 0xbba446c4870971 0x1fcc2dd488f859a) (w 0x1cd4100869e9123 0xb3427f84ba9127 0x225e24584c2912b 0x9de13b888b0531)) (q (w 0x93a445c031076d 0x14743f9489984f2 0x19123f9c5c10b7a 0x1fca3ddc2fb0f76) (w 0x159c2e047f38e96 0xcc03f45678b7e 0x1fe02888148067 0x14aa2ccc4e30b31))))) (q (q (q (q (w 0x137c293452b89be 0x149626f85248a4f 0xb7a170c29d05c1 0xa6c15f42df853a) (w 0xb0614d82c0857f 0x612161c29b0585 0x4f40c34185827a 0xb8e14e82e2830f)) (q (w 0x13ea294c4df0a51 0x4ec0ac44fb89ba 0x56e09d815a82b3 0x20c20f0c13b03c1) (w 0x4d40b745bf89be 0x5ce09a817282df 0x8a209ac13502e1 0x4cc0a94171826e))) (q (q (w 0x556099815482a7 0x1fe2114c0f10f21 0xa6c3d445c18afa 0xce621c83388f23) (w 0x1a254c1330951 0x174c00345db8bb6 0x1e2ec80068ba7 0x6f22ecc61f0379)) (q (w 0x18940de461f8c42 0x5c63198170837b 0xbea310c65105f5 0x195c17d46258ca6) (w 0x194632c82fa8c67 0xe5217dc65b05f5 0x19941ca46538cc6 0xe5633083948caf)))) (q (q (q (w 0x122232cc6730911 0x19c4244465b8cee 0x198e33a84888cc3 0x19fa244c66f0911) (w 0x1a2c2ec46658d16 0x5c634581708bb3 0xe52310c68b0c41 0x1a2c24443958d16)) (q (w 0x1836346860c8913 0x187a2e9c68d0ba5 0x1a34312461f8d1a 0x198634686608c4b) (w 0x183a2f4c6890bd1 0x1a2430c460f8d12 0x191634486448c33 0x194a326c6890c99))) (q (q (w 0x1a2432c46538d12 0x184634186108cb3 0x1792323c6830c8d 0x1a0c31745e58d06) (w 0x1e34180068c5f 0x18ca0dec6830379 0x19ac2fe46338d06 0x181e33586068bfb)) (q (w 0x176a324c66b0c91 0x19ac32845db8cd6 0x18f631f863c8ca3 0x17fa30ac63f0c29) (w 0x18fc30e45ff8c7e 0x17b631f85ec8c3b 0x18c2304c63f0c11 0x1c1c00d46318c7e))))))) (q (q (q (q (q (q (w 0xc16182801a8c7f 0x6a14fc29f0035 0xa7400d429b8536 0xa86150801a853b) (w 0x6a17fc2ff0035 0x1b1400d430b8616 0x19be381801a8cd7 0x6a338c6fd0035)) (q (w 0x1c2400d46738e16 0x19de37f801a8ceb 0x6a33fc6eb0035 0x1c0400d46838e0a) (w 0x1a2e36c801a8d13 0xc3a00dc6970035 0x1abc18740198032 0x3e007830e8d1b))) (q (q (w 0x1a3200ac015061d 0x1aec31f430f8d76 0xa860a082a08c7f 0x196a114c25b0451) (w 0x4e4331465b8272 0x122609c84888cc7 0x1962330c1390cc1 0x1a9c33541398272)) (q (w 0x19ae35b866e8cb3 0x19ca337c6b10ce1 0x1af433a46718d7e 0x19d635986768ce7) (w 0x1a0a33bc6ad0cfd 0x1ad4344467f8d72 0x1a26355868a8d07 0x93a00dc68f0035)))) (q (q (q (w 0x52c40f468b8fb6 0x52c3cc822e8d1b 0x88c11087b48d1f 0x39406d829a8d2f) (w 0x1b162c384c88d5f 0x87c11846d982f6 0x30c06586588dd7 0x1bfe27388768dfb)) (q (w 0x1752380c2cd0dc5 0xf1c1e58393059e 0x1b9c27f86e28e07 0x1c1e15587368e0b) (w 0x8ba384c39b0535 0xa8c1dc470b8296 0x21242a9870a8f33 0xe3c1c687b28f53))) (q (q (w 0x1f6e1b482f28f67 0x1ed60b181690f69 0x1e8a106c20d0385 0xd9c17d47f9885e) (w 0x2a4087436786ba 0x20560b3882e8153 0x91240fc6630ab5 0x123c2ad4831844e)) (q (w 0x226e0878266891f 0x11ba44ec40b074d 0x64a44fc40b085e 0x6ec13a48a182e6) (w 0xa0437d427184e2 0x1564122427584f2 0x229622e85c29147 0x27a453c1670971))))) (q (q (q (q (w 0x59412348a980f6 0x22b627285349157 0x14d23dbc0b70f6d 0x139c24b48af89fe) (w 0x22ce20984729163 0x212245ac2790531 0x22e638888b78b1a 0x14e245dc58f06cd)) (q (w 0x104c3e648bd86d2 0x2306112855a917f 0x1682461c45b07b1 0x16042e148c58b22) (w 0x73c0e885b0918f 0x232e15585e09193 0x18ae10285d90c55 0x922466c6210cb9))) (q (q (w 0x90a467c1cf039a 0xac42f048d1839e 0x11425c48d389e6 0x7440e6882e91ab) (w 0x235e2438498905f 0x236619a833b0969 0x126a46ac04311a9 0x9a412148db8052)) (q (w 0x237e132827291bb 0xe52470c5150a99 0xe561d183f1014e 0x238e2c480f504b1) (w 0x125a472c54f0b5d 0x14542b348e7863a 0x23ae1cb83b891d3 0x16ba476c4f50939)))) (q (q (q (w 0x23be21a84710666 0x95a478c4f50b3d 0x12442ad48f384d6 0x1fa42cf44918b36) (w 0x23d61ac82f08fd3 0xbca47bc0370535 0x1ef447848f986d6 0xe8c2ad48f189ea)) (q (w 0x23f6013819491f7 0x3c00c80150cd5 0x24060e385a291ff 0x23da481c35908e1) (w 0x10ac1ec48f78276 0x16ca482c0cf058a 0x16542d84907886a 0x194433d84f69213))) (q (q (w 0x2436343850e9217 0x1682487c41308dd 0x60426249118b1e 0x5433a49138a32) (w 0x24563908019001e 0x1fca48bc38d074d 0x1d2c44847f38b8e 0x143a107c5c7041e)) (q (w 0xcdc25c48918d0a 0x20560b38487102a 0xb0248cc39f07c1 0xed41db8325001e) (w 0x10d421786509237 0x10d42178654923b 0x22761c6889c923f 0x14da490c45d0e31)))))) (q (q (q (q (q (w 0x139c29d49238a26 0x249e1a685c2924b 0x156a494c34306fd 0x139c2f0492b847a) (w 0x163c2ce45e18826 0x24be0b38192925b 0xa7a498c1ed0a4d 0x20c04d4933873e)) (q (w 0xa0c42a409b8422 0xa9c27984968423 0x24d60b6824690ab 0x24de199832f0969) (w 0xb8249cc45307ad 0xb7a25ec4bd069a 0xf5602b834b07aa 0x24ee2ec867909ed))) (q (q (w 0x24f600385f101a9 0x14da49fc0cf049d 0x37c32c494189ce 0x161c43c494381b2) (w 0x251627387e890f3 0x145410749478556 0x13c170420f8afe 0xf9c07187809293)) (q (w 0x252e27284a28f03 0x61a4a6c0e907b5 0x253e02c81e90982 0xf724a8c36908e1) (w 0x14ea4a9c0e90f4a 0x21c40e1495586de 0x255e215846c90e3 0xf741ed834b05c1)))) (q (q (q (w 0x256e06f810692b3 0xb2425a495d80d6 0xb34176495f8a02 0x414025810892c3) (w 0x2596067874692c7 0x33c127815d1069 0xb3412b875104d2 0x259e2098762906b)) (q (w 0x12824b4c36908d9 0x1c4080496b8916 0x1f424b7c0c712db 0xce41a04971841a) (w 0xd0628282c70673 0xa042b381e30385 0xfd41d441e38fa2 0x16342ad497387de))) (q (q (w 0x25de10f855a92eb 0x25e62b381ef0259 0x25ee2bf85150b71 0x1d861cb83e50ec1) (w 0x25f61da855d0f01 0xf724bfc19b0989 0x85419f49818b0a 0x261613081049307)) (q (w 0x159a4c3c4510acd 0xf7228dc51b08be 0x4024c4c3db0696 0xc941db498b80ea) (w 0x10841d9498d876a 0x16e449885bc931f 0x24c605b82308b73 0x1e1a4c8c2610201))))) (q (q (q (q (w 0x114423f499389fe 0x265e1cd83b4932b 0x26661a283470acd 0x14e24cdc42508f5) (w 0x1f404f499d86da 0x40a4d0c37d133f 0x104c1d349a381c6 0x269e0678246934b)) (q (w 0xf6a4d4c39d07b5 0xeda4d5c39d08aa 0xd5c23f49ad8192 0x2dc08049af8856) (w 0x26ce2bc82529363 0x254a4dac17b04a9 0x254e2c4804d009e 0x5ca408c5891021))) (q (q (w 0x1d7412349b78c32 0x3c00c866e9373 0x24ca4ddc715002a 0x16141ec83db05ba) (w 0x304063866e9267 0x26fe10381c2937b 0xf224e0c58704a1 0x15fc26149c38716)) (q (w 0x131c2c282de938b 0xfbc17d49c7898a 0x9b42f949c9863a 0xdc0ac49cb84d6) (w 0x12e40eb816e939b 0x122c36c49cf896a 0x2e405d85de93a3 0x275620987ec93a7)))) (q (q (q (w 0x167c01385df1391 0x275e11785a10462 0x9744ecc0e1049d 0x1a5c118407f80fe) (w 0x16041ce89388d2f 0x276e06f81029273 0x4124eec0c3076d 0xb9423649df87d6)) (q (w 0x24f24f0c3c505cb 0x8dc10f82230056 0x274249ec3a50462 0x72449d49d189a2) (w 0x16842cf831d0922 0x34c45581529277 0x189c31185db0c1e 0x27960e485a293c7))) (q (q (w 0x279e0f783530a4d 0x214a4f2c9e5045d 0x70c43888538ae6 0x21c62c1825d0b92) (w 0x34c12380470791 0x27ae2c7855a93d3 0x20da108c5870421 0x1e0c1e348378302)) (q (w 0x27b64a981068f07 0x11b24f7c31b05d9 0x10ac2b349f18812 0x15c41f049f389fa) (w 0x16ba4fbc5c313eb 0x4224fcc58d0866 0xd0c4e349fb80e6 0xe342ad49fd898e)))))))) (q (q (q (q (q (q (q (w 0x1aa4099822e93ff 0x13f429a4133826e 0x1aa60708100826f 0x120a40cc0b71031) (w 0x164c2ad4a01868a 0x20de2c388369407 0xafa4fdc26113f5 0xcac27d4a05806e)) (q (w 0x108c2be83b4940f 0x234e20b88d29413 0xd02478c1c511e1 0xbf41c243418872) (w 0x15a42654385870e 0xd6c1a04387898e 0x102c20882fa8683 0x132e24387c8898f))) (q (q (w 0x156a3e4c14b0f71 0x34411e85df0cb6 0xf1c12b82cf059a 0x8ca505c133078a) (w 0x59c1234a0d82a2 0x28461ab82f0941f 0x7440e787e7096d 0x284e16684b48fcf)) (q (w 0xe243cc4a15890e 0x23fa3ccc3c505da 0x15541d448ff8e66 0x286601f816e942f) (w 0x286e07380dd0ce1 0x287631286690879 0x155415384e9092d 0x16041ce83e0892f)))) (q (q (q (w 0x3441138246943f 0x105c3ec83a69443 0x173c2f380bc9447 0xcc41784a258266) (w 0x552513c2c70f8a 0x7ec1b84a29838a 0xfa408441fb83fa 0xda41b586a29457)) (q (w 0x28be29085c2945b 0x28c603780df0201 0x2122519c6ff0e7d 0x1a0a3dec4e70f7a) (w 0x20a251ac0df01b2 0x15fc266882989be 0xebc503849e946f 0x3c00c801a875f))) (q (q (w 0x11f2503c6a1002a 0x104c2364a019402 0x3440698a249473 0xde4212847e9477) (w 0x9e412d824e947b 0x7340eb8538947f 0xfd61fa86569483 0x4a409381eb0385)) (q (w 0x90c02180d683d7 0x13c1ec4657848a 0x10dc2d74a438096 0x1d642d845938b26) (w 0x10dc21c85f28eb3 0x15d41dc4a458266 0xc5423745758ac2 0x4cc4194a4788e2))))) (q (q (q (q (w 0x1ed609987b49067 0x1a2e7c1330b9d 0x4cc2e940078266 0x1ece09987b28ba7) (w 0x17522efc1330bbd 0x4cc2ed45d58266 0x189e09986268bb7 0x188a314c1330c51)) (q (w 0x4cc2ec46238266 0x187e099861e8bb3 0x1c0a0dec1330379 0x4cc2f947038266) (w 0x18ae099862a8be7 0x24f24e5c1331395 0x4cc34b493d8266 0x275e09989d68d2f))) (q (q (w 0x274a49dc1331275 0x4cc4f149d38266 0x278e1ac85f28267 0x29262ed861b0269) (w 0x6b2525c75304a9 0x176c3094a4d82ba 0x18640b74a4f82a6 0x54341416f8c46)) (q (w 0x29463958019001e 0xbb2529c5df05f5 0x215a52ac359058e 0x155c25b4a5782ce) (w 0x1f0252cc167048e 0x8ca52dc16b04da 0x13cc2f94a5d8296 0x16842d185910b1e)))) (q (q (q (w 0x29861f3848294bf 0x40a3eec13d0fb9 0x94a531c0e71486 0x15e42b580e904ba) (w 0x2046074881094cb 0x299e31086670831 0x29a649982e107b1 0x8bc1188027149d)) (q (w 0x16bc1988534949f 0xb1c1e24a6b8a0a 0x196a537c43914db 0x29c616682cf13a6) (w 0x8ba3c4c5d30f11 0x28c5124a73829e 0x10c4216865494eb 0x29e60e8850e94ef))) (q (q (w 0x29ee12781750385 0x11ea53ec87f0b85 0x294a195c32b0646 0x161c4da4a7f854a) (w 0x2a060ae884a936b 0x412541c17b0999 0x1d1c05b8a85819e 0x28142504a878ebe)) (q (w 0x138426e8303093e 0x2a2613d8740940b 0x95a545c4130751 0x9a414087410866) (w 0x2a3e02782de951b 0x1312548c0c90209 0x52c0cc4a93899e 0x137c0d2897e952b)))))) (q (q (q (q (q (w 0x16426141a589c2 0x138426f897f898a 0x8545198a06952f 0xc2418181f30426) (w 0xb7c2664a33861a 0x2a6e07482549533 0x90a54ec4af0485 0x59c0cb4a9f82ce)) (q (w 0x2a7e10f8a9e9543 0x2a8e06d80e50c7d 0xbbc16680f51229 0x129c37b82a3049e) (w 0x65c0a1815d02ce 0xc3418483030332 0x7cc03384e109ba 0x86450386d10516))) (q (q (w 0x2a96181830d0612 0x2a92497c92f0ded 0x97437b4aa58522 0x19c0cb8aa782ce) (w 0x59c12886f69553 0x2aa40cb8aab82ba 0x2a942ae856500ce 0xc0c0f98219140e)) (q (w 0x1b44145830d0612 0x170c2158968954b 0x2aa652885cd0826 0x13fc29c82e90975) (w 0x138c55485c90e82 0xc34184830309be 0x2aac38a81970e7e 0x7cc2ae85650afa)))) (q (q (q (w 0x1ccc55286d10516 0x12ac26c4aab852e 0x13740c981430942 0x2a8a556c6d109c2) (w 0x137426c84a1006e 0x1bdc12784ab09c2 0xde0ae86d102ce 0x137401b84d9093d)) (q (w 0x2aac55684ab09c2 0x1ccc552828b03e6 0x2dc4ef4037852e 0x1c843a3875f019e) (w 0x16ec2b385810856 0x138c20987630e82 0xa5e38a846309be 0x1c82555c4df130d))) (q (q (w 0x16042158475150e 0x16343a085bb0ace 0x137c27184090b42 0x26bc2d744758e2a) (w 0x1d0427f858d0a72 0xa5c39584751556 0x11d627f88bc852f 0xa2c0f98291052d)) (q (w 0xdc3998aa50e7e 0x137426c84a0852f 0x24ba4d7c57d09c2 0x137c27185bb0b06) (w 0x11fc26c83ae950f 0x14e421583570902 0x1cfc2be84e10b5e 0x11d452843af8b1a))))) (q (q (q (q (w 0x2a1c3a084ff075e 0x7cc14b89af0286 0xa2c18683090606 0x1ccc552873f0956) (w 0x17ca01bc0370da2 0x5744ec429789de 0x52c14581f30326 0xebe37286d1006e)) (q (w 0x24ba23ac0cb1455 0x7cc372814b075e 0x64a1d7c6d1006e 0x1b440f9814b154e) (w 0xde3728037075e 0xdbc39585c9130d 0x7cc26f84e70a76 0xc341848213140e))) (q (q (w 0xdc10a873f0606 0x13bc29d43af8516 0x11445288a4f06de 0x87c3a880d101a6) (w 0x10ac39086f70dca 0x16ec2b385810b06 0x62418683090606 0x7cc14a84e309be)) (q (w 0xc341848213140e 0xdc10a873f0606 0x26721d7c3af0516 0xc241098a0703e6) (w 0x1cfc27f8303061a 0xebc3a08037042a 0xebe2bf85ba806f 0x24be31484ed1219)))) (q (q (q (w 0x26762688a3311fd 0x128c24f855d0349 0x2a520d2c4e109ba 0xc0c26788ff00ce) (w 0x12824d7c30d0612 0x13143998a338aba 0x6640ae81430296 0x13740f98067032e)) (q (w 0x8543688219140e 0xc3427080370e72 0x2a1e26f83030612 0x273625089cd093d) (w 0x28ca54ac4e109ba 0xb141c384c30336 0x694151836d05da 0x1ce427084dd09be))) (q (q (w 0xc241098a07006e 0x281a0cdc303061a 0x23fc0f982130dfe 0xc34543873f0336) (w 0x1c820cdc3090606 0x94c06780e91386 0x1c54162818504ba 0x15942be84c3152e)) (q (w 0x50c39984a10aba 0x7040ae81930f86 0x137c27086d109ba 0x1bdc3e488fe834b) (w 0x13142ae8587152a 0x7cc0cd86d1034a 0xc34184830309be 0xdc39c828b09c2))))))) (q (q (q (q (q (q (w 0x69605c87148337 0x291237fc3930ab5 0x28c505824504d6 0x23ca4e1c58d0726) (w 0xc744e1813313ae 0x163410f87630b3e 0x2b409c855a9387 0x9b413584a90c46)) (q (w 0x90c0a2814900c2 0x87c0c98197048e 0x1cac1f38842815b 0x210e17887df06ae) (w 0x7cc10c89af140d 0x1ce418683090606 0x212c42149af806e 0x210e27084df0b0a))) (q (q (w 0x210c39083411385 0x57c0a481450296 0x26bc39f818d02ca 0x1ce410f822f0dd6) (w 0x91a421c19b006e 0x2dc42181971026 0x204e10f81f30dd6 0x16a41f388bd14a1)) (q (w 0x12a451080ad122a 0x33c01e826b020e 0x90c0a2814900ba 0x64c0cb87c3048e) (w 0x87c18683090606 0x1b4414a8812815b 0x16ac2ad45a98522 0x210e16287de9027)))) (q (q (q (w 0x404425c0b70dd5 0xf543ef805d1387 0x28dc2e482c514a2 0x1d042bf85bb0b86) (w 0x138c4d7873f0b52 0xc2418186bb09be 0x1ce414584e1061a 0xa44368819b006e)) (q (w 0xf544ec86f687ab 0x4021eac28b0522 0x97407085a9818e 0x18fc5518796940f) (w 0x65c02e8a068f2f 0x1e5c0f9815d0da2 0xf5425f825d0306 0xa2c0cd80370e72))) (q (q (w 0x2aa406487149467 0x4043a085bb0b92 0xc0c26f84e3015a 0xa4439f830d0612) (w 0x6144d78055009a 0x57425f8a330dee 0x7040f986d107aa 0x66c01b87390516)) (q (w 0xa2e06883c6815b 0xc340cd899d0159 0xdc39c83090606 0x2b607282de806f) (w 0x20e201bc0370dc9 0x1e241e4405580aa 0xf56211847e8337 0x138426f85871505))))) (q (q (q (q (w 0x26762a78a129073 0xbb24d7c25f13b1 0xf124ecc2c9126e 0x38c0804a338722) (w 0x2a1e232853a9507 0x1ed254bc0f5049d 0x12823dac2210446 0x44c0934aa38afa)) (q (w 0x2a9e15584ca954b 0x216a3c5c5d30f15 0x218a42dc2d501a6 0x1c8437b8aa982ce) (w 0x159c2c085830856 0x2ab626f84e30b76 0x188a557c0c10c7d 0x103c2ce4ab18c1e))) (q (q (w 0x25240814ab38b1e 0x2e43c44ab587ba 0x24fe134893e956f 0x67e026819f030d) (w 0x8ba55cc6290d0d 0x140c2f94abb8286 0x2afe2c6859e957b 0x1a82560c0370531)) (q (w 0x10cc2364ac38402 0x17ca563c369158b 0x24ca274c4eb09d2 0xb82275c0e3005a) (w 0x2b2e0968ac980a6 0x1fc2566c2ab0755 0x1fc626f84e30b06 0x11b2567c2230461)))) (q (q (q (w 0x10cc41a4ad1881a 0xab43d983a8906b 0x20cc2d74ad3854a 0x2b562c68465081a) (w 0x16ba56bc221045d 0xad256cc4350a12 0x11ea56dc5df0c96 0x245a56ec44b07c6)) (q (w 0xf1248bc2ab081e 0x2b7e1668391086e 0xdc2570c5d90cf1 0x3ac40548cd919a) (w 0x126a075c39b0456 0x11ca405c14d0566 0x2b8e1b082f30632 0x1752572c1d3032d))) (q (q (w 0x2aaa573c62302ca 0x1672555c5c90502 0x167a574c58f07de 0x2bb62f98aeb8b22) (w 0xb7a577c5070c45 0x5ec41c824f00ae 0x95c54448398612 0x14e40e385349513)) (q (w 0x1fc63f8874095e3 0x185a579c41108e5 0x13b45334af58c3e 0x167418a853495ef) (w 0xcd41764af989da 0x2bd409a4afb8662 0x225644a873895eb 0x177a57ec38b1445)))))) (q (q (q (q (q (w 0xb3439c4aff855a 0x16543aa4b0185e2 0x2c0e01883b28eab 0x136425f856504a5) (w 0xafc0ac84a3094e 0x93c27084dd0606 0x1c45618196897f 0x1b4425f8a0700ba)) (q (w 0x172c39f88490e66 0x93c0ae858d1582 0x12fe12e83e901c2 0x57425f88391129) (w 0x1cfc1de80e1049e 0x97413c8ac10b96 0x41402a8aae897f 0x12fc070824f005a))) (q (q (w 0x2aba25fc25d04f2 0x41c016810512a6 0x12fc39083e701d2 0x27a452944bf84ba) (w 0xe2c20780b914de 0x225610f83e90e2a 0x12a4331826b153d 0x2e42ad89e90bb6)) (q (w 0x52c013821f0716 0x195454f813892a7 0x282c53783ef1396 0x15f41da83890ab6) (w 0x52c39989530e2a 0x2dc204821f0b1a 0x1cc31f4953804e 0x26144b1810901b2)))) (q (q (q (w 0x22544a986d104c2 0x2dc0e4831d004e 0x1684375859f045e 0x1bdc372821f0b1a) (w 0x1ac4ed4895897e 0xe0c0388a6892a7 0x11ec53185cb0206 0x1bac20480b708fa)) (q (w 0xc2418186bb0b42 0x1c8422580e307ce 0x163425f86f7112a 0xeca25fc72b0dca) (w 0x2aac39548958846 0x1d1225fc4bf0e82 0xaac347472b8e9a 0x281e2a784b693b7))) (q (q (w 0x1ce2505c4ff104e 0x26bc41c815d10c6 0x1e5a41cc25f077a 0x1440c3858712de) (w 0x384096824f00fe 0xc240e0825d04f2 0x188c0688702935f 0x9c0a581450266)) (q (w 0x12fc21986eb045e 0x1d04136826b043e 0x26bc37b82570dca 0xc34184846308c2) (w 0x12fc3a08433077a 0x9e441c430d8da2 0xa62230c4bf0866 0xc3413080370b9a))))) (q (q (q (q (w 0x20e629684bf08c6 0x20e2555c55d0999 0x2fa41cc4bf151a 0x7241c986230bd2) (w 0x1d8c209859f1276 0x1bac11780270b1a 0x87c25f826b04da 0x118437b883904ae)) (q (w 0x1b9425f87410866 0xc43cb430d861a 0x50c2538101009a 0x8c41178733016e) (w 0x93c27084dd0f52 0x1e5c03985a888c3 0x159423086d10452 0x1cfc3bb86e5043a))) (q (q (w 0x171c12e827b01c2 0xc342d285830fe2 0x16a62158aa888c3 0x11ca3f8c40d13c5) (w 0x14e241cc41506c2 0x10b417d493b83b6 0x2a3606985d493c7 0x2b0625f8413017d)) (q (w 0x2b0423688bb0b41 0x34c2e785df0bce 0x22ee25f8a211372 0x1ce42bf88430999) (w 0x22ec0ae8167031a 0x137c375822f0292 0x1bdc10f830d09c2 0x210e25f86e508c2)))) (q (q (q (w 0xf0c25c854f13ad 0x59c42d8a21048e 0x10c42e1857f0e72 0x1cfc14088430856) (w 0x1b4410f84df09c6 0x118437b84bf0dca 0x2ab439c4843861a 0x138c14085c7075e)) (q (w 0x210c18686d109be 0x28dc1b78b009087 0x17403a8a8f0d42 0x1aec45d815d035a) (w 0xef401b84e10612 0x50c4218261061a 0x12fc118822f004e 0x1b9423086f7043e))) (q (q (w 0x1aee01b833e86df 0x1aec2e3836f0e7d 0xdbe421830d04c2 0x54a35dc16d10b5) (w 0x188c20a860f14be 0x272245dc4bf0be6 0x167c2d081530c2a 0x76c25b4a5f9092)) (q (w 0x164445d8aad83a6 0x10c40c48a5f0a9e 0x159c2e3873f085a 0x10ac2e1857f0e72) (w 0x8bc01384df09c6 0xc34140836f0462 0x1bdc10f84bf1086 0x2792560c6e508c2))))))))) (q (q (q (q (q (q (q (q (w 0x7160e481c5150e 0x1644121816b1175 0x9c0e28a5f1582 0x1cfc39c8231045e) (w 0x159c2e185c70afe 0x10ac218842d0502 0x87c421818906de 0xc3423086f70dca)) (q (w 0x71625f84df09c6 0x40c2ea83e50349 0x69605b805d00c2 0xc3626f84e31149) (w 0xdbe32b80070be1 0x8bc02180a3004e 0x87c37583bb0f82 0xf9401882be88c3))) (q (q (w 0xc0e18181050202 0x50c0a58733094e 0x1374118822f016e 0x15940e2872109c2) (w 0x97412986e5043a 0x71439080e90b12 0x203c31f46578da2 0x9b430f480f811a)) (q (w 0x1d04421c60304d6 0x1c84134830d025e 0x694550430d838a 0x9b429686230c56) (w 0x1d0439c84d904d6 0x15742c08585152a 0x1c8437286d1061a 0x15f438a41a5838a)))) (q (q (q (w 0xbcc15183a5094e 0x6941b5806708da 0x1b4425f84e109ba 0x1d041358ad4834b) (w 0x133c2a587390b8e 0xdc26e84df0a92 0x1cfa186c357097e 0x11c4523830d06d2)) (q (w 0x1ccc25f81a508de 0x50c0a4814b028a 0x87c37580e3045e 0x9a432b86f70dca) (w 0x69636881c50e42 0x1e5c03989b10461 0x93c1298179043a 0x1c8413480e90b12))) (q (q (w 0x1b940d28261038a 0x1d4037880e861b 0xc240e0810100e6 0x6b20e0c261016e) (w 0x91c31f815d00e6 0xdc06780e701ba 0x1bac11781430382 0x9a418686f7043e)) (q (w 0x69413081c50e42 0x133c39940378dca 0xbbc3ef82ab0e7e 0x161426684c5058a) (w 0x137c0ae81670e72 0x71439084bf09c2 0x70620985a0834b 0xb1426787df0e7d))))) (q (q (q (q (w 0x161426684c50e66 0x57439c814b031a 0x87c3e08a9f045e 0x1c8425f84e109be) (w 0x2a2432b430d838a 0x1b4401b830d0dee 0x31c3cb430d8dca 0x1624130824f02f2)) (q (w 0x1cc080465784f2 0x93c0bc87970e73 0x195c13c82610b12 0x195c23086f68caf) (w 0x1b9401b81c50e42 0xeec37b430d861a 0x1c8418680cf01d2 0xde3728037038a))) (q (q (w 0x2aba186c3e51521 0x138c4634461818e 0x10ac0e2872109be 0x10ac4d744df806e) (w 0x8cc05c836e89c7 0x5940d28065031a 0x87c0e282690f82 0x137c4b38740834b)) (q (w 0x1b9425f86d1034a 0x69601b84e30dee 0x16141848a6305c1 0xe5c1f283d907b6) (w 0x1c8421581a50e2a 0x1c540648037038a 0x5743e041a5834a 0x1bac37b44df84d2)))) (q (q (q (w 0x118605b84610452 0x157450281a9094d 0xb1415583e10e66 0xdac1cf82f105e6) (w 0x1d403786a10c7e 0xc0c080805d00e6 0x138426e86e508c2 0xdc21581c50e42)) (q (w 0x69413084bf0742 0xc0e18482e08353 0x1614181806f0ed1 0xe5c1f283d907b6) (w 0x1c840d281a90e2a 0x38c01b842b038a 0x175201bc1c50e42 0xcdc29c41a58176))) (q (q (w 0xcec19885388353 0xc0e0228a74838b 0xc261c58747078a 0x118600f814d0331) (w 0x177a25fc3350791 0x239c1d344dd81a6 0xfcc2ad42b18562 0x138e19b877c89c3)) (q (w 0x16c231fc38b1599 0xbec53c82b10a9e 0xac431246578d0e 0x143c13386810aae) (w 0x18a408789090b2a 0x2442087c6570bfe 0x43c50e42b1881e 0x177c48b82fa821f)))))) (q (q (q (q (q (w 0x6640e681728caf 0xcd431046a1832a 0x1b9602381948da3 0x5540cb81b702e5) (w 0x184c37bc6a11452 0x1c562e985db0c2e 0x65a390c2a505f5 0xe9a399c1951452)) (q (w 0x2bf417d47218e42 0x1cfe21b84390b1a 0x168a3a0c38b1515 0x18f413747698636) (w 0x1e5e19b81db05f6 0x195430586190ded 0x8fc399480f8c42 0x187437b423f8ab6))) (q (q (w 0x2296244865b0c16 0x22942ad83f3101d 0x8fa407c7150156 0xbec32d861307e6) (w 0x203c06885df0bb6 0xe2c16382e7059a 0x1d1c15680450632 0x294a11fc38b078a)) (q (w 0xeaa1f9c2ad058e 0x18fc1c583a9047e 0x18fe12e8772847f 0x188a3b9c6e90dae) (w 0x9743ba480f936e 0x22ee00f88fc8eeb 0x239e00f80270331 0x23f619783370a69)))) (q (q (q (w 0xe2c1e280450f11 0xa418149af8e8e 0xe2c3a383a7078a 0x2ec55b4303847e) (w 0x26de0e381989363 0x12a41f9826b0f45 0x3443bf814b028a 0x1d1c1e28045043e)) (q (w 0xe2c1d483ab0632 0xfcc5388a028f47 0x2e41c582ab054a 0xa415587149407) (w 0x1dfc0a487a2940b 0xb9c16686a08f47 0x87c0a284a89453 0x195c38a44a98296))) (q (q (w 0x5740ca82cd004e 0x974080824f00ba 0x196a38ac0b70dae 0x12b445d85df0cae) (w 0x1c54120823d0ab6 0x1df45118269066e 0x8fc051858d04ae 0xe2c1e28045019e)) (q (w 0x52411b423d8e8e 0x195c56789ae8caf 0xe2c1e280451362 0x20402d47158e8e) (w 0x23cc254822e80b7 0x87c06887a30176 0xf14022823d0e2a 0x271211ec38b0e8e))))) (q (q (q (q (w 0x1e8e26785150916 0xfca4d7c5830ee9 0xea41d58319081e 0x1d1c1c583c5008a) (w 0x288e32886629363 0x156c52fc2c7059a 0x8fc56789b094c7 0x29d62c182589363)) (q (w 0x188a543c25d0209 0x1952544c1fd03ee 0x21c254ac417081e 0xdc37987270d6e) (w 0xb341738a04955f 0x2ade0498204940b 0x114560c0a30f11 0x2b0e3a3838b078a))) (q (q (w 0xb3417d861d02e5 0x5743b94173858e 0x2b0c00f8027032a 0x1d1c06789b1047a) (w 0x198c27047158e2a 0xeac0a5831907e6 0xe2c10f877f0752 0x5243bf44e1859a)) (q (w 0x176c27047738176 0x163c39044e18ee6 0x87c538855b152a 0x177c4ed82c70716) (w 0x34c27087730baa 0xc2411f44e181a2 0x1d1c1c583c509c2 0x17244ca43098e2a)))) (q (q (q (w 0x102436f86e90e43 0x8fc1848029074e 0x8f43a383c509c2 0xbcc1ab838b0e2a) (w 0x8fc184801f0052 0x1c543a383c509c2 0xb941d3423d8716 0xeac56783f2847f)) (q (w 0x102c20884c713a6 0x11411f82c70716 0x8f41c58747078a 0x8f6209823c847f) (w 0x8f611e823f0605 0x145453a8051030d 0x16f42b385730a3a 0xf4178423f8b06))) (q (q (w 0xa9416783f285cb 0x4b41a985c28607 0xa1c11f812c8613 0x104372423f81c2) (w 0x10c01e819489c3 0x14ea270c4e10792 0x1b961b382fb0636 0x94238ac5730ee9)) (q (w 0x1cda3bac13f027a 0x1c542e14995955e 0x26c602e81968e2b 0xacc4e482230bbd) (w 0xea41d5868d0466 0xcd40cd468d8296 0x1a3415982231393 0x52c1c583ab0466))))))) (q (q (q (q (q (q (w 0x1a3606883c88567 0x66a53ac1c509ed 0x8c41c5822307e6 0xeac4b983a9082e) (w 0x7d41b8419b8716 0x584178819703ee 0x17cc16780610cbe 0xb941e441618c4a)) (q (w 0xdc619a81f58662 0x13840a2822102c2 0x105c209819b0462 0x195c1c589730752) (w 0x1e2451483c882c3 0x8b427085d30c2e 0x66e05c80bb0716 0x13842ea89c91529))) (q (q (w 0xfce05c80bb0716 0xe2c116819b074e 0xfdc2ad419b82c2 0x1e241e4830314e2) (w 0x195e1c580b90176 0x15fc24585151525 0x160c13d85bc8cbf 0x5840cd86569393)) (q (w 0xe2c1b88a1c8337 0x66c3b182b10ed2 0x195e11e8161074a 0x18433d87df09ed) (w 0x168c18d8651059e 0x51432b8431085a 0x5841d2819b09c2 0xf220cdc38b047a)))) (q (q (q (w 0x17c432bc33501aa 0xe2c4e9800705f6 0xbba003c0b90176 0x226a514c2cf00c2) (w 0x28a4003427184e2 0x66c1d383ef082e 0x5861c5823d02c2 0x138415983f30fa5)) (q (w 0x8f41c581610296 0x66e0b384ba82c3 0x17541d28afb1529 0x87c4f486eb0172) (w 0xbea159c7730716 0x29d42d143f38ed2 0x87c11781450322 0xcd419882f105ea))) (q (q (w 0xacc1d382b107e6 0x8f437589d30cfa 0x5841c5821f13d2 0x5860b0821f0e16) (w 0xf2443482e70ded 0xfce12e88608567 0x169e2d384ff103d 0x18439980430791)) (q (w 0x194430982cf0def 0xaca40fc00106e2 0xace05186130c36 0xe2c3c48a050791) (w 0x194415987898052 0xe2c01482a5103e 0x1c0427e819a8567 0x20c244dc5670dc6))))) (q (q (q (q (w 0x89c409883181a2 0xe2c3318aff1027 0xac0118194940b 0x281253aca210bbe) (w 0x159a502ca7502ce 0x12e427e855711ba 0x1d2a46ec1670336 0xdc0e1474b806e)) (q (w 0x1e4601b87908387 0x1a2a1efc03707bd 0xdc3e8468b806e 0x20ee01b883a8fa3) (w 0x21fa0f0c03703c1 0xdc007487f806e 0x83601b820c801f 0x6200ac0370029))) (q (q (w 0xdc48d4019806e 0x1fce01b87f29237 0x83a41ec0371079 0xdc41f420f806e) (w 0x25c601b8970907f 0x21c20f1c03703c5 0xdc4df4871806e 0x7ae01b81ea937f)) (q (w 0x1f7253ec03714f9 0xdc53d47dd806e 0xc5618a82ec806f 0x156a53dc8bb1449) (w 0x22ec05e48df91be 0x237c4184a939442 0x29d42ef815f014a 0x4e440f863d0052)))) (q (q (q (w 0x10cc21882fb14ee 0x8f41c582a5085a 0x10c40b082b302c2 0x1bea31ec23d085a) (w 0x18f44d248df8d52 0xac4159463d8716 0xe2c11e816106e2 0x156c17388a486e3)) (q (w 0x1e2405180a50792 0xfdc01481610716 0xdc40b0823d0566 0xb9c56084be85cf) (w 0xe2c014823d06e2 0x1af432f86b885cf 0xdc609e86b70d7e 0x188430883350ded))) (q (q (w 0x405e85e70bd6 0x25d450e46f7800a 0xf24052833514be 0x195a3c4cac1144a) (w 0x185c30d862503b2 0xc00f80270d42 0x14ea0ecc6f70f12 0x195e29a851303ee)) (q (w 0xe9c1f7841703b1 0x8f40b0838b05ce 0xb3c1e441d98c7a 0xfdc2d042e781a6) (w 0xf2419a8763143a 0x58411e838b1476 0xa41d281d90c7a 0x105c50e46f7854a)))))) (q (q (q (q (q (w 0x29e2452c3ef0f13 0x239c52285b103fa 0x156c51282250476 0x5940af86851026) (w 0x17b454986510272 0x1cfc2c68417152a 0x8f41f781610716 0xe9c31e823d114a)) (q (w 0x7661c581d90dee 0xcd419886f705d9 0x23020ecc23d03b2 0x28c05e423b8b22) (w 0xa417d85ed10d2 0xe2c20989a50ed2 0x10b421881d902c2 0x8fc4f3463d847a))) (q (q (w 0xa1c2e48567025a 0x1b7c36b86e901c2 0x17438082ee847f 0x1b5c12e80e10202) (w 0x8fc21b84390566 0x62411e842b02c2 0x18f40ec84ab016e 0x216c0b08a7a847f)) (q (w 0x8fc0ec81671442 0x8fe2e481e283b3 0x44c159c00f0d11 0x4a41bd8081022a) (w 0x19c06786930f2a 0xcd451382810792 0x10ac1c58a1d065a 0x58437486df047a)))) (q (q (q (w 0x1b7c37485c908fe 0xea44b98409082e 0x10ac0b0838b0e82 0x93a31ec1d9047a) (w 0x79c0e140f181e2 0x9e4127812d027a 0x1bde36b825d01c2 0x1cfc328881f1409)) (q (w 0x10e421b81610716 0xeac37b8417047a 0x10ac0b0838b0ebe 0x76611e863d03b2) (w 0x19da31ec5151389 0xe2c3e946f787e6 0x22823b4c1d90e83 0xfbc50e4795840a))) (q (q (w 0x4c40dd8ab69027 0x18bc302817100f2 0x17ac2f484910bca 0x2f427081970bce) (w 0x28c5608043007a 0xcd4198833d0792 0x1e627384f51026 0x17e430f863704e1)) (q (w 0x73435086170c32 0x202c45d8557090e 0x400f802708c2 0x166c27a80790006) (w 0x8f41f7838b0fd2 0x5840ec8413082e 0x65a03cc769074a 0x74c3c34171807a))))) (q (q (q (q (w 0x23240c981bb83ae 0x1a8403387950b1a 0x1fa442484f50922 0x2942ad84870b1a) (w 0x1a82052c58d000a 0x7c013880b090e 0x18c405280bd0002 0x1e439f861d0bda)) (q (w 0x5840ec823d0716 0x123a03cc769074a 0x1e456640a58b36 0x76203cc1d90716) (w 0x272c50e42718556 0x123c0a388ec891f 0x20c41e483350556 0x1e4469838b01a2))) (q (q (w 0x8f41f7841303b2 0xe2c247810e828f 0x76403c88d3047a 0x24e0988092821f) (w 0x4c6313862b0c0e 0x18bc30080930409 0x99c05485fb0bee 0xcf41e482410262)) (q (w 0x57c08783350662 0x7c01284611176 0x139c2ab8487144a 0x126c270859b09ea) (w 0xfbc2098161093a 0xeac3b48147047a 0x76403c838b04e2 0xf2436885e6804b)))) (q (q (q (w 0x940138a3b017a 0xfbc0a382710756 0x58411e838b0ed2 0x960ec807911a6) (w 0x1e62e485c70e59 0x27a2049c9bf0531 0x1af40f140bd843e 0x4c64c186e6821f)) (q (w 0x70a0a3c74b0531 0xa042e385670a3a 0x164418d829682c3 0x70c2d085a30396) (w 0x2f44f28a4e83b3 0x541594205843e 0x582138c019047b 0xcf635582b38856))) (q (q (w 0xaca0ecc2b103b1 0x17c17842b18d4e 0x274c181812f0567 0x118605c86e50c12) (w 0xe9c353843103b1 0x1b0a0ecc0250716 0x7643658871040a 0x1b0405c82b10da6)) (q (w 0xe2c35386d50752 0xf220ecc741004a 0x269418183eb150a 0xef41d08463085a) (w 0x43a158c2610716 0x1b9c05c82b100f2 0x43e05b82610856 0x171c10a8261067d)))))))) (q (q (q (q (q (q (q (w 0x1a22087c1d9021e 0x4244b180d900e6 0x2dc1d083eb020a 0x18240fc812e8563) (w 0x164418d82fb0be6 0x11842d085a31202 0xac41c583a70f9a 0x10c421687cd08d2)) (q (w 0x76413083bd08c6 0x7cc0e242b1821e 0x1b7c2e48a1d067e 0x1fb42d082a507ee) (w 0x8fc1f545e584c2 0xcd41e480cf020a 0x168c1fb831b143a 0xef41d083a70b42))) (q (q (w 0xac41c5842b04c2 0x19da11fc1d9016e 0x4c09e83f3040a 0x8fc00b813f001a) (w 0x43c15885e50172 0x7643a080250716 0xc6c4f285f2821f 0x168c0e585530b22)) (q (w 0x269437481c30b42 0x1afc1c58431085a 0x1cbc2e587d0840b 0x9843a18215040a) (w 0x7cc3e842058d7e 0x11a43748461047f 0x10c421685cd0f9a 0x14b435f826108c6)))) (q (q (q (w 0x43c0ec8205074e 0x7d42ea42b18716 0x13bc3118a1d0606 0x168c0e583f70b22) (w 0x1ba405c81c30b42 0xe9c01482b1054a 0xe2c08786bf040a 0x4f437b410f83b2)) (q (w 0x5c09f800d0026 0x43e087875e83b3 0x16f20fac287006d 0x38414387770ae6) (w 0x6432c42058b06 0x1d2c04942b1801e 0xfce46a89ce8127 0x8ba01cc07b0071))) (q (q (w 0x12c409a43f78aa6 0x17961fb85a088c3 0x28ba2f6c28912f1 0x159a2fbc57f0512) (w 0x104c3c445f989fa 0x18be087860587de 0x1b04318c5c90125 0x1b4636f86ab004a)) (q (w 0x942ee810f0826 0x1bde04180968dcb 0x1e3a3a0c25b0c61 0x31c341474b81ca) (w 0x1ce434147698182 0x70c0898119010e 0x33c1408129025a 0x98431783350792))))) (q (q (q (q (w 0x94365842b0716 0x18be08784130d6a 0xc6433689d30755 0x19b61f78a1d087a) (w 0x160c12d87750e81 0x18c43614287850e 0x1a9c43847398d5a 0x1de439c82870e83)) (q (w 0x1ce63bc8738850f 0x18bc143c025050d 0xbb4020866c8eeb 0xcc449e8afb05e6) (w 0xf2420b83ef143a 0xfbc336ca1d066a 0x105c1c580bd08c6 0x18bc08786e50eea))) (q (q (w 0x1186230855a8c5f 0x1cf2141c2830385 0x93c0ae817b0976 0xcec1e48275019e) (w 0x43c1c58605066a 0x18bc36a86fb04b6 0x2f43364605804a 0x105c1f7838b0dd2)) (q (w 0x18bc302810f0826 0xe2c4f083a6821f 0x1f02302c10f0826 0x94360462f826a) (w 0x1b9608981ea8cdb 0x181401285dd0da1 0xfe62c783f88da3 0x1cc03781130d11)))) (q (q (q (w 0x1dd6355810103d6 0x1d2c130876913bd 0x9841de83a104f6 0x1d2e4b280250d96) (w 0x1bc410f893113bd 0xe8413089650e96 0x43c01286cb077a 0x70a3a5c6d10c0a)) (q (w 0x21c22f6c4510bda 0x1f4c4ca89d10d72 0xb1c16785d5152a 0xf141c582c5059a) (w 0x941c587390e82 0x2ec05c8605021e 0x27aa302c74b0da2 0xe9c3e9830314e2))) (q (q (w 0xf141638739952a 0x181410f80bd0baa 0x2ec05c810f0716 0xa1c3a546058da2) (w 0xa1e30286d10dd6 0x1f742fb856f146d 0x5415846058386 0x1b46166873c8563)) (q (w 0x1d0a3a0c2870dd1 0x15dc36c84d3128a 0x27444da87370e0e 0x1b5416282cd0e7a) (w 0xe2c37d83c5004a 0x2ec2ea87388db3 0xb1c06880bd043e 0x33c1c586d9078a)))))) (q (q (q (q (q (w 0x98408787410e8e 0x1c1e14380250daa 0xeac1d4840f0605 0x1b6406883c50e0e) (w 0x43c3a380cf0716 0xa1c01286d504c2 0xa1e0e98134821f 0xc0a36cca211062)) (q (w 0x2c4094470781a2 0x16ac13684608163 0x198a230c245048e 0x98c052855b095a) (w 0x2962c685af15d6 0xe2c1e287970b5d 0xcdc32880a50e0e 0x103c1d583c50b5e))) (q (q (w 0x95c3af8747082e 0x98e087838b0b1a 0x3441138a630791 0x12b615682ab0bbe) (w 0x298a331c0d90dc9 0x177c373822709ce 0x1b5c00e85cb059e 0x38434487d10792)) (q (w 0x1dd43318207019e 0x1cfc57e859f0386 0x10dc215838b0b1a 0x942ee8a310d56) (w 0x43c219866d0dbe 0x8a425686d68dcb 0x31c06086890076 0x2dc39f8afd0756)))) (q (q (q (w 0xe2c21b858d0dca 0x2242256c66d021e 0x103c1d2865110a2 0x1df43b18afd03b6) (w 0x29bc2c6825704c6 0xe2c1e282cd021e 0x17403a8693095a 0x17743a380cf0202)) (q (w 0x19b633684ad004a 0x12b433680b704c5 0xeac00f82ee84c7 0xab453f44ad855a) (w 0x1b9628385b08cdb 0xbba383c0170cc5 0x1ce616783c9007a 0xe2c2c6840f14c5))) (q (q (w 0xeac20b80068e83 0x10dc131838b0e72 0x1e1c583a7021e 0x20fa39cc1c9045d) (w 0x4f40e1474b8b96 0x97c0708889147e 0x88c3a0475f8856 0x1f42181c2ab0606)) (q (w 0x19da3a0c5cb042a 0x28c4080866300e6 0x88c11a46638d5a 0x30433b803b0cda) (w 0x1f3c0a98663018e 0xf2406787410df2 0x9415682ab0606 0x10cc37886ad0856))))) (q (q (q (q (w 0x10dc21c858d15fa 0x98c087873f0c2a 0x1c1d2875f0716 0x43c3b180250ef2) (w 0x8d644481c2800f 0x8d229bc5070a6d 0x1b0c07086a70ef2 0x9400386638856)) (q (w 0x2ec2ea8a94800f 0x1ab61d583a70172 0x194431a80a504dd 0x163457e840f0c4a) (w 0x1df419b86ad03b6 0x1d8c1c583c5008a 0x98c08782570e8e 0x18d41374007800e))) (q (q (w 0x103c18140a58c3e 0x29bc2c68afd0d5a 0x114131810f0716 0xc0e3a3838b078a) (w 0x187c2ad8a730cb5 0x18740e985ab04d6 0x118412382450c2e 0x87c1c583c3059a)) (q (w 0x19b418a82fa88c3 0xf2425680d10bbe 0xe2c05e802508c2 0x10e421b8263000e) (w 0x19b2012c303021e 0xe9c08784370872 0x941d480b9017a 0xc0e13180070716)))) (q (q (q (w 0xea41818a030f89 0x2f410f8025074e 0x1c131810f0716 0x960708104800f) (w 0x131205ec7e305dd 0xa43ed410f8b7e 0x10ac4434263803e 0xe2e28c84c48607)) (q (w 0x19da1d3c31705d9 0x1bc4ad446181b2 0x16fe2ea8a76895b 0xa5a31ac8c90a6d) (w 0x364344429789da 0x107421280188e7f 0x1d1e5208a488e83 0x8f620e87410479))) (q (q (w 0x252a3afc4fd070d 0x147c16f47898546 0x4b44f385c28f1f 0x118606f84608f2b) (w 0x1e5e06f80d90ce1 0x1f3620b840f0be5 0x120a3e9cae109ed 0x45409047dd86f2)) (q (w 0x1fb630c8a768fc7 0x202e09d813d035d 0xb5616a82d314a5 0x54a3afc2c50ebd) (w 0xdac17848139562 0x12a60a484a8903f 0x216e1a5834308fd 0x1f7a443c36b10e9))))))) (q (q (q (q (q (q (w 0x7a4127489180ce 0x24e130809283d3 0x1322450c0e104ed 0x161c525410f821e) (w 0x1d7e0ae875e914b 0x25aa3ffc15d0ffd 0xa0c34548c1899e 0x24f6070810691db)) (q (w 0x2af24a2c0610fbd 0x514117495b8a02 0x25ae030819692cb 0x22c04381ef1531) (w 0x67e0ef819e92eb 0x287a0efc0c91379 0xf94408497988a6 0x118607084609023))) (q (q (w 0x29f2489c5871225 0x4ec3e849838b06 0x13ae22584ea932b 0x1f9a4bac1e712e9) (w 0x98409847e782d6 0x1600286d88263 0x13aa0b9c2cf02e5 0x57443144eb87ce)) (q (w 0x26961a184c28db3 0x26d61b1806514a5 0xa0c43ec87d0385 0xbb44da82ee937b) (w 0x26fe55c8512936b 0x4924e2c1150251 0x22c0c249cf8232 0xafe18f82be93a3)))) (q (q (q (w 0x27862b4857704a5 0x1cfa0fac25f03e9 0xdd423d425f81be 0x4fc09e82548e7f) (w 0x27a60c081c293cf 0x279e2c389e711d9 0x113c4f5c0850259 0x122c0ab85c09407)) (q (w 0xe4424b8654940b 0xb0224bc3c70e06 0x8841184a1f863e 0x13342bb89c0944b) (w 0x1d3416284fd04d2 0x161c1e383cb0f06 0x1d7e3af8782944f 0x34c12380470795))) (q (q (w 0x28be16282ee8f07 0xc3c00a80190535 0xad251dc2bd056e 0x5140994a498c82) (w 0xaca099c21f0296 0xe441e342b386da 0x2fa529c4371497 0x29c62e78a638bce)) (q (w 0x14ec29c84f115dd 0x13c632a8a8906c6 0x29ce5388027045d 0xf1a145c3930515) (w 0x29d65388ac10726 0x29ee136815f0f81 0x41a426c84d0789 0x21342da4a7d84ba))))) (q (q (q (q (w 0x32c34145b58e9a 0x1c3cd484d8186 0x22ae06988aa94ff 0x9142d983c10b4d) (w 0x176c13585951212 0x169e10f88ab0952 0x52c3478819046d 0x2436314890c9033)) (q (w 0x29ce10f8a730dd5 0x20b2542c031094d 0x17e4412482d89ca 0x283e10f8a0e8bf3) (w 0x15ea544c5550789 0x4fc0a0830f0732 0x2a56221897a9527 0x5360a682af0935))) (q (q (w 0x284a28dc2810a35 0x209254cc7450aaa 0x7cc4d84aaf93e6 0x2ac6187829e9363) (w 0x2ade1b9844f0901 0x228255cc26b0c4d 0xb343cc48a184ba 0x2b0612e833e957b)) (q (w 0x22ac0b38a2114e1 0x59c37588bb043e 0x2b361458a709587 0x2262437c36910dd) (w 0x15443a2489981c2 0x59c5054ad5904e 0x2bbe28f86ce95c3 0x1372437c05d10dd)))) (q (q (q (w 0xe4c1e444dd8516 0x16bc0ed850e95fb 0x2c062a8874d15ff 0x272a582c0c90765) (w 0xac0cc86a103fa 0x1d342ef80650fb6 0x186c17d8ad50726 0x122c26c46a18ca2)) (q (w 0x13940a184a70946 0x21d429d81990546 0x195a3a6c20100ce 0x14ec340818f0972) (w 0x194030831b0ba6 0xe4c1df87df05da 0x63e21884330aaa 0x21d63108601025d))) (q (q (w 0x1902583c0650329 0xfcc1e54b098b9e 0x2c2e3a282cd0aaa 0x125a586c0cb0d11) (w 0x98c5384497858e 0x2a360688a8c84c7 0xbc417680230569 0x2c3c3228a76961f)) (q (w 0x17545468afc9623 0xbb415782a714ee 0x1fda57ec2cd0d76 0x1a323fbc2e7007e) (w 0x1a42f185d30726 0x1aec17682f10046 0x8c24e4069859a 0xc7c24f40218042)))))) (q (q (q (q (q (w 0xe643f743238646 0x178e4518868893b 0x1a3641282410975 0x29c224bc4970795) (w 0xd3429347ef8146 0x178615585e08a4f 0xebc2b789130385 0x228e13d85c70a2a)) (q (w 0x4b2589c565135d 0x145c44b4b15869e 0x2c5e2b183d6912f 0x2b9a58cc2970b3d) (w 0x113c39f4ae782be 0x2c6e18d84f68e7f 0x24de49b83311511 0x2a261ee845b05c1))) (q (q (w 0x15ea58ec45103c5 0x1b722bdc13f0282 0x272258fc6db000e 0x1c3374b218886) (w 0x2c9600386b09647 0x21b616284fd10d9 0x26ee48a80071375 0x2c9e1a1801505c1)) (q (w 0x127258bc55d162d 0xf44171449d883e 0x13bc2738a4e85c7 0x29fe53f86dc87a3) (w 0x197a3bdc2790ef5 0x1d2a02cc7a300b2 0x2b3453a465f84ba 0x4e449583c68e97)))) (q (q (q (w 0x76c14b862307e2 0x95c41388f30a0a 0xfc6277858d0efa 0x89411d83c10489) (w 0x1b944c981390c4e 0xfbc4e586550ca2 0xc742c683f10872 0x103417d43f189de)) (q (w 0xa7414f83d69257 0x1bbc00386ec94eb 0x2ca61b6874c959b 0x229256ac43315a9) (w 0x22960c0868b03da 0x2cae2c8858f052d 0x202a596c8550be5 0xf9c240480b842a))) (q (q (w 0xbb43c486b6965f 0x4ec1b485e10a6a 0x2cc6211847a8f13 0xf12599c4230761) (w 0xc5259ac39107de 0x14cc58743158632 0x1dac21d4b3789ce 0x11f4190830e8ed7)) (q (w 0x165c5494b398902 0x129c51d82b71527 0x10242d14b3b89ca 0x2a8a59fc3b3167b) (w 0x1d42551c1410276 0x2a244084b418482 0xf941cb858901d2 0xa8c24a8b3e9023))))) (q (q (q (q (w 0x2cfe22d830e9513 0x87c05c80bb06dd 0x2d0e19a85f286df 0x16041a7835313ed) (w 0xc3c170897893ef 0x27dc09649798026 0x69605c81a493ef 0xbcc353805d1321)) (q (w 0x12ea4c8c36b110e 0x26425a2c16d05a2 0xea24c8c3ad016e 0x2d2605c8b47871e) (w 0x10bc5a289910cda 0x104c1b5846d0b5a 0x4b435f80850036 0x3400b845b13ee))) (q (q (w 0x27124c8c2690026 0x9a44c8830f08aa 0xdac4ab812c9323 0x3400b801b011a) (w 0x4ba046c1bf0026 0x117423786bf1086 0xe341fc48438856 0x11bc09786030c4a)) (q (w 0xb44172824692af 0x11a430185d302da 0x1d8c35f42e5825e 0x27c07f82990b8e) (w 0xd5c1b486730432 0x42c4ab82e508e6 0x1f4421812907b2 0x104c4f2808d011e)))) (q (q (q (w 0x9a410f84ab05c2 0x1bac05d80b905fa 0x19d43b289910622 0x2360098017001a) (w 0x4b41ec834f05c1 0x3fe00983e70896 0x9a407f808d0d69 0x4c00b86750956)) (q (w 0x1baa046c00d0eca 0x1f040b680ff86de 0x115459f408d811a 0xb841e98b148217) (w 0xe5c255801312b2 0x28ec40184a685cb 0xf6422a845b0216 0x196454f826905ca))) (q (q (w 0x4ec2be830d04c2 0x341f283970282 0x2a42085c013002e 0x19ac3e486a704c2) (w 0x5c00683e50216 0x1d94046866f0026 0x4c00680170cea 0x6c02e881e811b)) (q (w 0x3400b898b0202 0x4c0ef410b8026 0x174151888e85cb 0xfa421181030766) (w 0x984166810a85fb 0x42c56186588217 0x5c17282fd0d6a 0x42e1d08013001a)))))))))) (q (q (q (w 0xf2c2a8839313ad 0x87c35d82cd10d2 0x2c94046810b019e 0x24fc412408d811a) (w 0x93a172c4ff1326 0x19dc12e827908c2 0x4c0068017011a 0x14e2046c6ab027a)) (q (w 0x7cc10a86bd0a02 0xbf609e813b035a 0x19cc2e382190531 0x66c00d82690a02) (w 0xbf432c8067153e 0x3400b82f100ba 0x23416483590026 0x2b6217ec6ab03b2))) (w 0x142416484b50a9e 0x23417e86bf061b 0x5fb 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,712789),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(16,59380405968901),(18,118759605330068),(22,118759605059717),(25,13221625997),(27,7010591510957722452118),(28,7231862348606625349765),(42,118759605198983),(44,1148550411634647175),(45,7305658333200229924999),(52,3800421136335905292304),(60,141304357847136),(63,927845989125062799),(70,10939588686),(73,140754602500258),(76,114358941237381),(77,1085481871150817420),(82,283758665985802284),(84,155037179535383),(86,963883583311110295),(88,999903580948439187),(94,73753035317191151377235976),(117,14295687315),(120,855785096552431751),(127,3173222820734921252870),(133,64381314208643607660257333),(135,628947897750361596845895303334),(139,6493952053811352813704),(152,1153061703681703988),(153,1764713253186938012756388855562244),(154,10847144907794660253702),(155,131399223705680),(156,218259904036963),(163,1153061704688861346),(166,55531914207237),(169,10773348923201055662084),(170,10773348927599370608644),(172,11275640964),(173,15302172804),(176,140203907596450),(183,17531416839961858464342022),(184,216195324652478471),(185,27204041017110589860069415),(194,819750800968704134),(195,1035923583082487942),(199,279803768834894829692186632233),(205,495452588557656105),(207,126455716831369),(210,1787975784867209222),(212,508950743660159024),(221,8523210791),(222,220455974060076),(224,8188076117),(225,1425570),(226,62128782958640),(234,30239925592079),(236,17114095670),(239,10000318548),(240,12819243173),(241,1153061707239063714),(244,8818399452329718177942),(245,122056663580822),(250,1148518521636143254),(253,831924723608170158329017245737),(258,1153061707239063735),(262,11879596177),(263,1148550411634221218),(264,1040432681274720431),(276,12282306695),(282,999900284628254870),(285,53881573171255),(286,1013431426019328052),(287,140749837713457),(295,855785096552431766),(299,8523595838),(303,10134519860),(305,4169401056003111403526),(312,119860593524788),(314,12818825270),(315,1153022671958958230),(321,12819292322),(323,10847144917140509089798),(325,51682885427219),(331,4169455102501000265774),(333,887298196832829572),(334,896305396087570564),(335,950348591616016516),(336,124804368744580),(344,981897982156013608),(345,62127104729095),(351,116562259910788),(352,125358017388676),(353,125358554259588),(362,31133160660864922755940356),(367,117661570228358),(368,126457663250566),(369,1035947224662728838),(370,455617248938158362201187606598),(371,47834259185671),(381,224306412503116),(382,101166009344097),(383,923326993851793540),(385,9408965512751395758175),(386,932334193106534532),(388,77078245480477032680243350),(389,986377388634980484),(390,69825901371471),(391,119860593524899),(394,6241755206),(401,9003056068993060839629),(403,9003056068993060806820),(404,9408812373322977894598),(405,1067476821644869837),(412,38387453479846891496267846),(414,140203906555956),(415,140754602623152),(416,69826572378191),(435,1837530776884428881),(439,25995041347460474903633926),(440,734156016010969188),(450,131956429430928),(451,1071984270166769830),(453,74357830281905344559308966),(458,1751951388109856789),(467,59928551669828),(471,9445881521099197178046),(473,990910679573102740),(477,34088551882774),(488,34156176033039613593534470),(490,1153045214564884688),(492,999917878962077846),(495,1564834),(504,38387564227872475862196279),(505,88859848212345678522023959),(506,14757823148216879308818),(507,8254824484),(508,423388948615282714),(513,141304090321071),(543,4649007398023202455628),(547,9445818456959042117839),(570,1013427026495864965),(580,213861857525859),(583,237713202851774116047855476780),(584,4021845122763840700453),(587,4169419075903608242180),(590,17114554581),(593,1062977070777794724),(596,314454301432251563378183651334),(598,118759605215367),(606,131407277514886),(607,427889798859579414),(611,1837521980522930254),(613,463926291520200745),(622,15089860038491833032708),(623,105014568083509),(624,391858250309730311),(625,69825297244231),(628,34156176249234388490338350),(629,1040455223410622626),(632,119688342123799251673104425),(637,16108069068),(653,140754603090127),(658,1144046262788341934),(659,1080995317645107374),(660,1144046262788145326),(661,1144045712428351662),(667,572019282331172911),(691,1153061708313116862),(698,1022438075987951764),(701,1126035163149123747),(713,69826371084375),(716,17047707866),(723,21103786592985056144139077716493352964),(724,1004359347591372841),(730,609136323133165828765366542398),(731,118759604945029),(732,633902378359595187678180262094),(735,29319956398883712532529156),(736,8560320698775009263749),(743,213856219611140),(744,122058542596243),(745,216055242866692),(746,218254266122244),(747,414377898519330836),(748,213858904293420),(749,222652312633348),(750,12415565864),(751,224851335888900),(752,62129185759317),(753,463918594536169494),(754,6174449700),(756,3252501),(758,1153061707440210070),(761,3320765255823988736044),(762,3350807),(763,1148555359436914863),(764,633902377326325242645168308246),(766,3318043),(767,3350811),(770,9408879931164873531554),(771,3318049),(772,3350817),(774,3219749),(775,3252517),(776,3285285),(778,3350821),(780,3252519),(782,3350823),(783,216057927548972),(784,213861052039244),(785,217707194990636),(786,216060075294796),(787,222105241501740),(788,224854020571180),(789,4132331908230449299472),(791,727939572995847766944275300358),(792,1148541612387016866),(793,220458121805900),(794,572024230469533743),(798,9408924972660920434886),(799,140200014823574),(801,3219781),(802,3252549),(803,3285317),(804,3318085),(806,3252551),(808,222657145061452),(809,14647120165776485146642),(810,217709342736460),(811,906210194089666827543739220009),(812,756685010740740136),(813,224307217989731),(815,132506252140706),(816,216060880781411),(817,92365352517672),(818,3187055),(821,1026900988382969956),(822,3320796782121629925382),(823,954843394345042004),(824,1143994578694602878),(825,1080944183911415920),(826,963850593599782998),(827,819735405523927094),(831,1035908187637710950),(833,1008886589873487968),(836,80273342496820),(837,1040435979876753558),(838,4058747614811174461495),(839,55529901039657),(843,1955562061586669551620),(848,172882219708903692861737798104266140098566),(852,101167351890056),(854,3136315830585585475590),(855,887309742778802308),(861,56630687752199),(866,8560329705973257527462),(872,1144040757645729863),(876,91816133902423),(882,572024230469156911),(885,3691421716),(891,792729751416569992),(894,959359089606967336),(895,549493036447842323),(896,126449676247092),(897,1787980734951243780),(898,1080990362929848372),(899,1818771),(900,7859263343234412232836),(901,55528894382121),(906,77078097870495644843958422),(912,140202833838288),(917,572013783833829438),(921,88255274414892394825711620),(924,59926940893229),(927,1013430876934627473),(928,123709890871443),(930,56631157776466),(931,279805279438555332391464910852),(932,59379802611780),(933,3468379745205874638852),(934,604187283169807904525403889681),(935,1148541614803321040),(936,56631157776406),(937,1071984270166614182),(938,572019281995743291),(939,1153061708313116883),(940,572017629976780822),(941,123710025072692),(942,51682885394454),(943,574473998380395573308752715798),(944,17114521813),(945,1040476),(946,10134519894),(947,60480052568134),(948,123155302629472),(949,3542202753600629358668),(950,977373484559269928),(951,1148541614937571544),(952,140202833838296),(953,382836208453361669),(954,8191183123977277177908),(955,1148519072331612310),(956,12415582248),(957,968375087236792470),(958,8523726942),(959,30240126828564),(960,135255031472338),(961,423386197420032007),(962,9408695262688423854230),(963,8523726910),(964,70123711685183758989434950),(965,387322213545590788),(966,30240126607365),(967,9408915964910768808070),(968,9445746394416664862917),(969,101165137289352),(970,631424986976148929156377723030),(971,139648111247486),(972,604181237950323938583386914886),(973,9999908916),(974,945853788350218387),(975,1107986675685277846),(976,1013428677844189334),(977,1148550411634647238),(978,950360688727212182),(979,1153061707440652496),(980,62129185398825),(981,968375085894385718),(982,7584129116),(983,33854018585810625662386222),(984,13221101638),(985,3136320334185749331972),(986,31131795439656287464644612),(987,9002970490152766119957),(988,3691421732),(989,178676679950412),(990,7584129060),(991,572010484829143110),(992,34088551882790),(993,454892702644117542),(994,51682885673030),(995,8523710556),(996,55529028624425),(997,1080989267109191734),(998,3431477246563149266988),(999,8188207149),(1000,140749837828258),(1001,33853944789819433645621292),(1002,125350030385204),(1003,8892402627796626964589),(1004,67076383940677),(1005,62128917086216),(1006,9445818456959310561485),(1007,62128917102600),(1008,1080956276055875624),(1009,120960977109132),(1010,62128917102660),(1011,56628540219439),(1012,7248584772),(1013,753747),(1014,1328615222764298316),(1015,378315014492176388),(1016,29319882584885822614781996),(1017,1148553161084747938),(1018,30240126844950),(1019,391843405627465735),(1020,69825498669118),(1021,47833453846550),(1022,67077793423452),(1023,752156666665181192),(1024,753715),(1026,8449599696438547349637),(1027,122058542530583),(1028,9371909852130196578344),(1029,1085495065894527139),(1030,101165002981399),(1031,30829748465705265861550086),(1032,1035946126090887302),(1033,30225285519868054475153412),(1034,463926292258414633),(1035,1013430876934693072),(1036,8117540287056481525801),(1037,9003056068993060470893),(1038,9002984003701568995476),(1039,53331011706888),(1040,9445818464106941358256),(1041,60480052420678),(1042,495452589698629654),(1043,572024230469492830),(1044,140203773452450),(1045,77380107968956424661565584),(1046,9003042556540749717573),(1047,56631627227183),(1048,47832917008403),(1049,38387490413869084560539692),(1050,6789226047682825166935),(1051,8781695141208258961583),(1052,6510190624),(1053,1153022671958966434),(1054,16174686370),(1055,1153054008107524258),(1056,9445818456959444779215),(1058,1153054010859258061),(1059,1153045214363582679),(1060,8188207205),(1061,9999671349),(1062,1008923424519667808),(1063,972894630654935133),(1064,62126970511368),(1065,9445863504498040168623),(1066,6778798157),(1067,56631627538470),(1068,131398552535110),(1069,1153045214430617799),(1070,56630687612950),(1071,1810559),(1072,1148519072331612326),(1073,56631157776422),(1074,8855473099851636269140),(1075,1080981565830127687),(1076,56630687973398),(1077,69826572509278),(1078,609139043474784617235405987911),(1079,108311090176097),(1080,140202833535138),(1081,8892371100950437871782),(1082,405366852517371920),(1083,62129655119889),(1084,8523224525002509566087),(1085,60480052453414),(1086,999903581753753745),(1087,140200551833762),(1088,9445818464105330507885),(1089,8523251547150365376687),(1090,572019282331623472),(1091,53330877685777),(1092,999900284628361366),(1093,73752444949314401467441285),(1094,56631627399206),(1096,508960088904769553),(1097,8855464055267173736489),(1098,1013428677709955220),(1099,74357830281905344760897734),(1100,12349530278),(1101,5192928277476289010412361116713001),(1102,53332421550148),(1103,572010485097603104),(1104,17181368495),(1105,9408924972660920082594),(1106,8560329682882506645654),(1107,463924642386993193),(1108,936845489248206981),(1109,391843407506776071),(1110,130299712094288),(1111,572019282331623504),(1112,62129185767492),(1113,53332018855968),(1114,140749837885616),(1115,8523751525),(1116,1026937271796768852),(1117,22542538678277),(1118,62129789739056),(1119,62128917225504),(1120,9003096605238333579428),(1121,972895730905170070),(1122,753723),(1123,9408965508355497582782),(1124,69827176046639),(1125,59380406648917),(1126,33853465129440271045066768),(1127,30239858483222),(1128,247725470584791078),(1129,6778691661),(1130,56631425687559),(1131,59380540940324),(1132,56631426277455),(1133,454917440850272261),(1134,77380661294669605875671081),(1135,9371774733148876685366),(1136,77380661380308928101482672),(1137,968378385771675814),(1138,69826371149918),(1139,26391030702085),(1140,9445881516150925017278),(1141,9003002018100078477460),(1142,1040432681274589334),(1143,572024229395554336),(1144,6778396717),(1145,69825297080375),(1146,53331616120840),(1147,108312969494662),(1148,53330877489160),(1149,4501446957881608257557),(1150,62129655373895),(1151,1026940575633997924),(1152,6174416941),(1153,53332622827552),(1154,972895723387936791),(1155,572024229395554366),(1156,69826370846779),(1157,33853944789827131569438764),(1158,33854018585804027250196524),(1159,53332622876704),(1160,753755),(1161,8892375605650314944687),(1162,981902380337037398),(1163,6778740821),(1164,9076798001593164415123),(1165,604183655986736918782690312340),(1166,1824027674583752780),(1167,1783495277937418316),(1168,1004420928631717972),(1169,906210194089666827543604756526),(1170,62129185620016),(1171,77078245480477032680317118),(1172,1080987069898653895),(1173,1837521980522872908),(1174,7248511067),(1175,274855635713426033815390109740),(1176,9999654962),(1177,69823657410009289765077124),(1178,463901001544548359),(1179,463918595811434566),(1180,1148538315999994054),(1181,508950742586228783),(1182,118759605330056),(1184,62129789771824),(1185,92369111253032),(1186,508960088904769543),(1187,7584129109),(1188,126457663250569),(1189,1044961020786016365),(1190,9076798002144061571255),(1191,131404995559591),(1192,62128917299232),(1193,118757189099655),(1194,508966138030718993),(1197,34156250045217882449068076),(1198,118759605018759),(1199,62129319985231),(1200,56630687957060),(1201,118759605043335),(1202,29140413947945),(1203,8523620437),(1204,62128917299292),(1205,26391030841351),(1206,828744804741554309),(1207,101165137272965),(1208,140749837713553),(1209,52232909922324),(1210,9076838540038198648975),(1211,549493036112338997),(1212,77077507471093699555123350),(1213,9445881521099398504670),(1214,68010194893611054587854996),(1215,9076870068535266394247),(1216,8523368657784919343254),(1217,9408965508355497320610),(1218,118758598426772),(1219,1153061708313141438),(1220,9076770979996205965462),(1222,9002984002601856114836),(1223,8302007727800557535380),(1225,69826572509246),(1226,140749837828261),(1227,9003002018649833898131),(1228,1153061706366836926),(1229,1013431976446263501),(1230,67627347927127),(1231,936861434247258248),(1232,1085480221950484616),(1233,118761685418120),(1234,74357719601440902302277839),(1235,83016819294246),(1236,9076798003793396162710),(1237,1108005919353659542),(1238,1098997070630109380),(1239,140200014921878),(1240,97315973308454),(1241,9076748448252428738710),(1242,279801652587444636142385905670),(1243,490917101146767368),(1244,423386197419933718),(1245,981902380739707084),(1246,999899733463056529),(1247,38085258954455229361668140),(1248,8523251547150365376678),(1249,828744803935510581),(1250,122060489080982),(1251,71939646596776409689276550),(1252,1153061709118423223),(1253,38386715538020300621275180),(1254,9003074085041039229096),(1255,104463672189070),(1256,7637771794018120884358),(1257,1842018980395655174),(1258,6510256196),(1259,36875742730930105991970822),(1260,56631426146372),(1261,55531041890345),(1262,9002984002601856041107),(1263,8265105231902718214292),(1264,1022421581367271574),(1265,15052980065543490486348),(1266,50581092057133),(1267,127005942538390),(1268,127005875298466),(1269,999912929481638033),(1270,7969961814929762861191),(1271,59928753053766),(1272,121502545199184),(1273,1153061705090981983),(1274,9261373532570748764310),(1275,9408839394920540651670),(1276,69826371133527),(1277,118758598410373),(1278,71939646596776409890603142),(1279,549493036716564530),(1280,1153045214430691535),(1281,1013423728363749521),(1282,8560329707623531487365),(1283,67627347927078),(1284,8449622214436684710036),(1285,572019281996005414),(1286,454892702778163205),(1287,463901001746030614),(1288,14026326024),(1289,60480052543575),(1290,60480052568151),(1291,54432000286740),(1292,10846928735012546469897),(1293,1144032512986611838),(1294,4649011904371877331020),(1295,125358352932996),(1296,47832447107091),(1297,3763586205431351590988),(1298,3959857172),(1299,571983915489803958286568579094),(1300,47833319546887),(1301,1013427026495963272),(1302,131951059804241),(1303,13355221000),(1304,101166412365959),(1305,51683154124870),(1306,123155436830816),(1307,9408879933363896762530),(1308,53332622876752),(1309,1031444175731146949),(1310,1153054010859307213),(1311,100616656699542),(1312,62127776063527),(1313,999917878961578119),(1314,38386900045993434027507756),(1315,53332622811168),(1316,14315123807345938309124),(1317,51683154124822),(1318,6789194545579271716903),(1319,30225101070441715888963590),(1320,1008926177124515936),(1321,69825095983126),(1322,53332153065540),(1323,463926292795285545),(1324,495452587550908438),(1325,572013781216305199),(1326,454892702778335252),(1327,3689794720588882346055),(1328,1153045214430683344),(1329,1747442836317552644),(1330,118211661512887),(1331,3542193746401240399948),(1332,549710667369995814319500083332),(1333,572024230469533775),(1334,51682885648463),(1335,69824827506767),(1336,378313914779222020),(1337,378332608825802758),(1338,609133602681357510002217107588),(1339,1783478785128718412),(1340,13503521126143398363185),(1341,571987392802971689),(1342,118759537950856),(1343,14362517556),(1344,9076870067985173766183),(1345,118209849229448),(1346,73753182891143741054197893),(1347,118759537950868),(1348,7969952787933795229733),(1349,53332018872340),(1350,1787976884513071108),(1351,117661570228361),(1352,118761551495318),(1353,631423777976447753293267566755),(1354,77380661420846272550281435),(1355,968378385838825638),(1356,60480052510807),(1357,9076766459352336187558),(1358,4095641109555126394930),(1359,463904850171043881),(1360,463901001410486280),(1361,1062977070777933987),(1362,122055858217102),(1363,463926292661051433),(1364,463922444504588329),(1365,9039976579837755703462),(1366,56631426015279),(1367,633902376145341804362129260566),(1368,65894242622850078675615876),(1369,7248502869),(1370,609136020532996765652872249492),(1371,1153054010859258063),(1372,14905541203348301398060),(1373,11073396786),(1374,604181237950323943531659059280),(1375,1040492),(1376,140754602614960),(1378,572010485164728400),(1379,572019281593335895),(1380,126457663250575),(1381,8486502186286723874966),(1382,117661972742198),(1383,3556933651),(1384,53332622925904),(1385,3394583758416468148230),(1386,572019281996030039),(1387,3959857188),(1388,572024229798355023),(1389,30226244885681618611650564),(1390,1013430876867567824),(1391,69825901322327),(1392,4685981958111276490793),(1393,53331481591816),(1394,283753167957860360),(1395,17531453724441157293981700),(1396,7248535643),(1397,884795),(1398,3984902086773780627500),(1399,9408915951713541472296),(1400,62129789599789),(1401,436895898468458528),(1402,30829748429675369062522886),(1403,34156176226718040426446926),(1404,67077793497165),(1405,6375989316),(1406,31133566534280987074494519),(1407,906210496653181138927253831743),(1408,110621398472192531379150926),(1409,8117540287059636330629),(1410,120960776315076),(1411,22542538801157),(1412,178671847522308),(1413,10847149437785720930344),(1414,959348644045176884),(1415,11953940565911384195142),(1416,247617327813474943094565208134),(1417,140204175712406),(1418,999912930085945494),(1419,1103503968993730758),(1420,4501514510226281676846),(1421,13429734148748914237484),(1422,1153061707440390306),(1423,14363033652),(1424,9445881521098324664503),(1425,954843394345042007),(1426,14228414551),(1427,1035947775090065607),(1428,73753330465064441470066705),(1429,554004883889045550),(1430,30528992912474685042966572),(1431,1153045214564901072),(1432,1013431976446304464),(1433,9003024536647971258564),(1434,51133398310982),(1435,97927160843884165482463281),(1436,77379554490088415020302499),(1437,42374132442590650273059354039328989293),(1438,1810540),(1440,3800452665382124576807),(1441,28715308972093318854197292),(1443,50583239294995),(1444,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506950,get4 s2506950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10e433a876507b1 0x4c00680170856 0x12dc19a88e487a7 0x118628481670336) (w 0xf9c22489391671 0xa0422885f8896f 0x19bc344810b019e 0x172425b86b3000e)) (q (w 0xb2417e86b503b2 0xcb41708017001a 0x42e2558013011a 0x1df20ecc4390ef9) (w 0x76433a83e707a6 0xb8408586bf0a12 0x3400b82fd0d6a 0x23419684ab0026))) (q (q (w 0x19dc230808c8217 0x42c130865904ba 0x7660098017001a 0x8641be84f90a95) (w 0x19c33a801b12f2 0x19cc17883c50b8e 0x1404199833b0aaa 0x12e406786b709fa)) (q (w 0xb2412388150976 0x59c10f81d90ce2 0x97432c86890cee 0x234196810b04c2) (w 0x4c00680170956 0x17242248b2e811b 0x50409d83268217 0x238a0ecc4a109f6)))) (q (q (q (w 0x129a164c13d027e 0x2b5435f42fd915a 0x5c4e088610cfe 0x4f4009800d027e) (w 0x9e412e82c90d66 0xc9e16383ca8593 0x3400b82c90ced 0xabc45842c98026)) (q (w 0xf4e1e384970aaa 0x7660a0813b03b1 0x1a84179882d0cad 0x764268865900ca) (w 0x195432887030d0a 0x11b416382cf082a 0xf1c35c83910796 0x50409d852d0ea2))) (q (q (w 0x1c337857d06d2 0x1adc0098017001a 0x1bac34443d387a6 0x34c068800704c6) (w 0x4c006801707a6 0x77c1da42638592 0xda41f2846d0812 0x98c33a866f072e)) (q (w 0x15f40098017001a 0x4c00b800d0cde 0xb143d884a684c7 0xda451c826287a7) (w 0x2440c4820284c7 0x18b44e382f109b6 0x187c35c832d066e 0x13f4575895b0be6))))) (q (q (q (q (w 0x14ec29a88f103a2 0x14b420a840d09ce 0x19ac1b48141027a 0x11b4009800d002e) (w 0x80e1b4826312a2 0x18942c584150ff9 0xa042bf86810b86 0xb2457e86b90a26)) (q (w 0xcec27e8ae90856 0x14ec29a81d10406 0x98e2d284e706d2 0x98c24bc3e50ce9) (w 0x1286009800d002e 0x128435f8433092d 0x80c009800d002e 0x5c45b866a892f))) (q (q (w 0x10fa250c013001a 0xf5c16282ed054e 0x98c33a83970b02 0xcec24b84a10d7e) (w 0x19ac2738ae90a6a 0xda4009800d002e 0x10fa131c2030856 0x162c101859f09da)) (q (w 0x3433a83970af6 0x98c2be8013002e 0xcec51d82fc892f 0x15f40a0813b065a) (w 0x128620685a085fb 0xbf42c585a5092e 0x16041cb857b0b2e 0x4c00b800d0cea)))) (q (q (q (w 0xda410182630afa 0x4c58a82de85fb 0x129a24bc3bd0856 0x14d428f84e51476) (w 0x13f459d8534896f 0x125c09684cd06a6 0xda40a0813d0276 0x2a4a1a9c57d0856)) (q (w 0x12da24bc3070602 0x15f40a0813b09fa 0xe4c0c785be896f 0xbc41e4806500c2) (w 0x125c25b84cd058a 0x134432c8353019e 0x3400b808d0d72 0xda40a0813d0026))) (q (q (w 0x14b4131857d03b2 0x63e17e82030502 0x63c2bf808d0cfd 0x63e009800d002e) (w 0x9ac13682970a69 0x5c33f84ff0f0e 0x76635f8013001a 0x14a427d83d30999)) (q (w 0x15ec2cc83070602 0x19d41cb81d90b0a 0x1afc2178433086a 0x14b4131857d031e) (w 0x4ec009800d002e 0xda40df8141027a 0x24220c7c2030592 0x9b427441bf84d6)))))) (q (q (q (q (q (w 0x7662d8853504d6 0x3400b85e10cd5 0x98e0c786b10026 0xbf60c784130d61) (w 0x1f1c135826d052d 0x1afc4c9842f086a 0x5c2c285810cfe 0xbb2180c013001a)) (q (w 0xb141c780610cda 0x1344266823b0cb2 0x4e427e8297098a 0x264c2d886e50d72) (w 0x13bc27686551396 0x3400b87c70b1a 0x12340a0813d0026 0xa94276874886a7))) (q (q (w 0x1c1a9843e871f 0x1d941f04353871e 0x158c2e184bd07a7 0xa0425384bd8abe) (w 0x1e2435f82a309ca 0xcd421a8afb0a6a 0xda40a0813b0676 0x19d413182030856)) (q (w 0x340c786b1000e 0x128a274c013002e 0xa8c14084a7097a 0x2ba444e86bf09ca) (w 0xc042748353085e 0x3400b80070cea 0xda40a0813b0026 0x1ac4101842b0592)))) (q (q (q (w 0xbf617e8263031e 0x10fa1a9c18f1649 0xf4a25ec7c715d2 0x12f427284a70ac6) (w 0x50409d84130602 0xd4c33a82630856 0xb1417982a50546 0x63c35882f1066a)) (q (w 0x5c00682fd0592 0x63e10183690026 0x11f2101c40d1259 0x9744e042638836) (w 0x19dc13c813d027e 0x4fe0098017001a 0x1364166825b05c9 0xfc433b813f0cfe))) (q (q (w 0x167c35b84e51546 0x4f429688490b42 0x1c33786bf0b1a 0x4fe0098017001a) (w 0x12da164c85b05bd 0x139c35b857d092e 0xb2426684fd0a6a 0x15fc1de85c90846)) (q (w 0x63c35a808d0d72 0x4f40a0813f0026 0xd5c22883d48593 0x1ad409f85c90592) (w 0x106c187413f831e 0x4fc59242c98842 0xbf61cb8780827f 0xcac4cd82bf094d))))) (q (q (q (q (w 0x26a42b182d9061e 0x4ec3b2878107b2 0x19d42c283e70282 0xbf40098017001a) (w 0x4c33a844b0b0a 0x19aa0a0c017001a 0xbf43588141128e 0x1ad404686b90b0a)) (q (w 0x3409f8675031e 0x96209fc013002e 0x5062c480f504f2 0x13fc0ae84cd0cfd) (w 0x19dc3ac824909fa 0xa841f080cf01ea 0x63e09f829f053a 0x9661f380e30f41))) (q (q (w 0x167217ec45d07c1 0x10242d0430189da 0xd4e20b838e8657 0xef414f829d07a5) (w 0x71c4af85f2871f 0x14d40e9854f04ca 0x13fc5058539104e 0xf4e1b48a3884cb)) (q (w 0xf9c1f28a510cde 0x4fc17f830b060a 0x102c13243f18856 0x10241d8866f0822) (w 0xda409f829f0536 0x964528836908da 0xf742ae85850cfe 0xc2c182829f053a)))) (q (q (q (w 0xfc4071813f05fe 0x257c26342658856 0xda4413846d0a9e 0x13640d3810087e3) (w 0x127c25380b700ba 0xa9447f83ad05e6 0x10d448e81d9098e 0x18a41f885ab085e)) (q (w 0x14d427281c70c4e 0x9ac13684ff117a 0x19bc33b867f06d2 0x15742c4858514a2) (w 0xf641f083e707ca 0xa8429680e304ca 0xc1414f829d0536 0x69e09f82ff0616))) (q (q (w 0x19fa0ecc0830385 0x9960d385851326 0x63c0d3842b04ad 0x19c20c7c1a704ca) (w 0x1d920d3c18f08ba 0xa740d383e1077a 0x19c42c0813f053e 0x2dc427418f831e)) (q (w 0x103421885f2834f 0x11cc23881d1082a 0xfda132c5350a76 0x136a1f8c7cf029e) (w 0xfde26684c302f6 0x125e1c88ae90789 0x29441f481df0765 0x2cca25bc409081a))))))) (q (q (q (q (q (q (w 0x10b423644bd87d2 0x12f452884c786d2 0x12dc3fe88ff0afa 0x19bc14f829b0b1e) (w 0xc140c78915000e 0x12de09f830b05fe 0xf2c1578a8d0ced 0x119c1638a5507ee)) (q (w 0x99431185f30cfe 0x2bac27e81d112b6 0x19ac27385350a76 0x77c1dc855d0afa) (w 0x168420484150f9e 0xa6c150852d06d2 0x1c337829f053a 0xbfc182818f122a))) (q (q (w 0xfde25b813f0616 0xfdc52883e91609 0x63c48a80070cde 0xa6c18582ff060a) (w 0xfdc5288423027e 0x63c48a80070cde 0x4fc18582ff060a 0x15f455d84a687ef)) (q (w 0x168c27284e711fe 0x1c337829b0542 0x63c48a83f70aa6 0x4fc18582ff060a) (w 0x136e1f48894897b 0x29b225ec4bd0d11 0x74413285f308ce 0x126429a853b029e)))) (q (q (q (w 0x29443358369082a 0xecc1dc83e90afa 0x16442a8854f096e 0x102434483f70b36) (w 0x2454003866f097a 0xc2c17f8305031e 0x24c409f829b053e 0x63e1fb85530d12)) (q (w 0x1df2132c5510791 0x19d21fbc1c50a0a 0x19d225bc0db01ca 0x19d225ec07100d6) (w 0x1c2a274c06f00e6 0x1fb4145451f9002 0xb6444b4529800a 0x27c1a480968af7))) (q (q (w 0x106c2108b268b33 0x1ba22dfc47d0902 0x3a2f0c6fb0f72 0x1666213841f0b32) (w 0x17e6213841f001d 0x1f72316c31f0a95 0xa0c01b466d8842 0xa0e24586c4806f)) (q (w 0x11ba01bc25b006d 0x1ee437d425b93c6 0x1ba40a180e10d43 0x50c51f86a08d6f) (w 0x32435b8101033a 0x56438c82610dd2 0x40412e85e08d43 0x17860a186a1005e))))) (q (q (q (q (w 0x237a350c0c90e31 0xbc3dc86fb04ba 0x1ba435081430f2e 0x40a017c6a10bc2) (w 0x178602e818d134e 0x27b2189c3130569 0x107c1da46a184ba 0x136e06484da8d6f)) (q (w 0x1c2235fc44b14d1 0x258c08483b50062 0x9c2362c42309b6 0xd161fd83450642) (w 0x9c2381c2b7131d 0x261a384c37b06ea 0x20ac2dd474989fa 0x39c06e86888eb3))) (q (q (w 0x3cc0768a748f13 0xde413847979266 0x8f423e47a186e6 0x2afa11ec447147a) (w 0x217c23f47b189ca 0x12ec0ae82e488ff 0x1f761f785a085cb 0x2a823f6c34f1591)) (q (w 0x2cac2d0480180ce 0x70c0e588038b46 0x20ae4cc8480902b 0x14d2416c45d0fe5) (w 0x20f43e8484386d2 0x216e0fe853a909f 0x1a4a41dc20d1075 0x83c10c86e31002)))) (q (q (q (w 0x20b2400c6ab03e6 0x223e37485810d56 0x40244ac0070dba 0x16142bd489794fe) (w 0x227620f82708af7 0x22b607a858907c1 0x22c61f383e9163d 0xed418f857d0581)) (q (w 0xe1c38048df8766 0x1dc0d581a105e2 0x1c2413883470686 0x174008800b06ae) (w 0x40c46f83210836 0xe6c005825f020a 0x4600386db0186 0x1ac344825f1549))) (q (q (w 0x2561a2809500e2 0x6861cb83e507ad 0xb7a0d5c5891299 0x1e8202cc7a300b2) (w 0xcb440a43d7883a 0x1e0246fc37f102b 0x1c36e88e38b0a 0x9c420d83fd0db6)) (q (w 0x2aac59443fd8642 0x57424a86e10916 0x65c0cc88510a76 0x1b9c360820100ce) (w 0x7e40ff8b2c91cb 0x14ec2a7858f0b22 0xc120fcc4e70ffa 0x1c36d8011140a)))))) (q (q (q (q (q (w 0x130c0be85850dba 0x1b8424584d1070e 0xcb41ab86ab03f2 0xdd43498343068e) (w 0xd0c1ba869311ca 0xd5c23b83fd068e 0x49a008c6e70812 0x47603d811d04be)) (q (w 0x1aac08e820d012d 0xdfc1c280950692 0x461a283210022 0x171c4bd409587ae) (w 0x1aac2fb81c2812f 0x10a41ff885f0dd2 0x4761a28321012a 0x16141a283430341))) (q (q (w 0xc8408e889d023a 0x1ba42bf87f2823b 0x47436e846d0866 0xd1420483570d56) (w 0x4604a86df0022 0x7aa04ac7630dd1 0x10041a286ab01c6 0x476190837704e2)) (q (w 0x10a407183e507b1 0x4741c083070686 0x476190834508c6 0x1b7c23c84770479) (w 0xca208ec345023a 0xd1c04a81a18eae 0x11e420e8271164e 0x4419083450812)))) (q (q (q (w 0xe5c194809483d7 0xdfc49483070852 0x474190840903d6 0x7ac23b88de83d7) (w 0x1024355811d0dce 0x2054138411d8642 0xc8420486ab083e 0x47436e80070db6)) (q (w 0x7fe21186de83d7 0x1b5c0678a590bb9 0x100414c89c90252 0x9c427e854307fe) (w 0xa042e389990ace 0xc841a281eb0dce 0x7fa008c0110dc6 0x1b6c00886e9158a))) (q (q (w 0xd5c08e86dd000e 0xd0c0d040118812 0x1914587411d868e 0x7ae46a89348343) (w 0x7fe22a845b04e1 0xf8211ec5770169 0x99a126c579049a 0x7fc1ec4267844a)) (q (w 0x214138432981c6 0xab401383aa868b 0x133c2bd415582aa 0xdde57f85b28693) (w 0xd642d7833705d9 0x10416b4337886a 0x70a16bc2ed05e6 0x21c4e7437f8d56))))) (q (q (q (q (w 0x2412f8a3104fa 0x11f2004c37f04c2 0x1fca13ec4810022 0xb744c0437f8b02) (w 0xf5e4b386da8757 0x162411580ef04a9 0xffe065888a87fb 0x1a22200c0cb1605)) (q (w 0xbbc1ff82a313ba 0x290c1ed82c50aba 0xf941cb81ff0652 0x7fe071842700ba) (w 0x15741518a2f07b9 0x1e6c1cb83b50766 0x1741f283a103fe 0x172413e41ff81c6))) (q (q (w 0x86404f43298892 0xffe064810287b7 0x7fc1d0879b0205 0x9c20ffc3e501c6) (w 0x2ab42d844298842 0x11e62e5866c88ef 0xb822a1c41f0fc5 0x9e4114817b162a)) (q (w 0x165c2dc4229947e 0x15f415e88ea8af7 0x16e62e388e88b67 0x4ba214c41b0851) (w 0xf3c2e1475780ce 0x15cc12843cd879a 0x41a1e7c5830b86 0xcbc49b47e381c6)))) (q (q (q (w 0x39406d866e865f 0x26244a483dc902b 0xe441c989b487bb 0xf142aa83f290bf) (w 0xd2c49343f38796 0x1c33a42df85be 0x222e00387188697 0x63c339489d8e4a)) (q (w 0x1af609f86bc8ce7 0x1c8a15dc2bb094d 0x33c13248df800e 0x21e6072887891cb) (w 0x1b1c474c0070d91 0x24260ac84a691ff 0x249e2be8a3b093d 0xfe61c6840f07f1))) (q (q (w 0x24a606180cb0609 0x24b620d84210561 0x86157802105e5 0x11c2499c55905cd) (w 0x1fc6523846f0fe2 0xa1e1228287048d 0x162c2a788590b85 0x1f1c15483a690b3)) (q (w 0x20cc31383150bb6 0x2a7411d42a98a16 0x10dc15483c1044a 0xb3412b88310bc6) (w 0xe4415443a78d76 0x9ac2d6828b0e8a 0xe9e16686bb074e 0xccc27b82af05d9)))))))) (q (q (q (q (q (q (q (w 0x24ba2f1c6510682 0x19f431385e305ea 0x8458745e38c52 0x1f1c18a86510666) (w 0x189c32485db0bc6 0xf04154825704da 0x861c9800701a6 0xc543e3831713dd)) (q (w 0x95c0ed877c8553 0x24be0708a7c8bc7 0x146a09fc13f06e1 0x134450243718b8e) (w 0x1af640586bc8a37 0x12da171c05705c5 0x165c59044b781d2 0x1dee07a877a9017))) (q (q (w 0xffa08ec4590239 0x117c4fb43ff87d2 0x1e5e2c2879688b3 0xe3a350c0e50d41) (w 0x262455a438f8856 0x24de0c48b28926b 0x17162e285971529 0x156a49cc00f0ce5)) (q (w 0x7243dc493f9446 0x10643e34949957e 0x10663108667052e 0x1f72333ca670f8d) (w 0xd8457947dd8b1e 0x255e27388ca929b 0x265a468c8d10325 0x12b435f4959818a)))) (q (q (q (w 0x38c1f38261005a 0x1afe4b9876a895b 0x4b41aa81ed0a49 0x138a0f6c0f305b6) (w 0xc6418042db866a 0xccc198877c8603 0x74c0ed84ba8663 0xbc418982ee8667)) (q (w 0x138e22b89c48627 0x1202131c44504c5 0x101a222c47d0642 0x28da08ac115083a) (w 0x15cc2bb840785be 0x85413082988a4b 0x20fe12e883e92b7 0xa643ac88530435))) (q (q (w 0x115c2de421b84f6 0x5242ef47598b2e 0x1fde01e87f690a7 0xeb2470c5c711c1) (w 0x105c46643ad95a6 0x253c1e6495f881e 0x9f423c875a879b 0x25ce27a8abe929f)) (q (w 0x178a4bcc40d0ec5 0xa042dc497b8866 0xd601a84a69303 0xc0e23683030a71) (w 0x1b9c29d83690dcd 0x1e663cd87989317 0x1444395824101a9 0x18cc32885f10d0a))))) (q (q (q (q (w 0x1e64197836906c2 0xe4c46a8a1303ae 0xf2c43185550722 0x17c616686db0e8a) (w 0x9f2319c1cb0385 0x22dc374472b88a2 0x264620487c6931f 0x1eb4204874f131d)) (q (w 0xd5c4c586df07d2 0x14b41de8b1f0a76 0x22c440b498b89ce 0x1b6c20484130dbe) (w 0x232c4c586dd03fe 0x1b740ff86db09ce 0x139c29d83571316 0x22c4194898e902f))) (q (q (w 0x168a194c3a1163e 0x139c19486df0826 0x64447e87de8653 0x153c2c884990be6) (w 0x80c40b81fd03ee 0x21243d6841509ce 0x1dbc22187088407 0x1b7c1f4898f0e9e)) (q (w 0x1b6c3d684090406 0x205c10086930652 0x145450a86e28407 0xb1c47a432989fa) (w 0x1d3e3fd82448e13 0x2aca3d6c2b90765 0x1fee33e82fb09ee 0x1b7a40bc57d1181)))) (q (q (q (w 0x1aac47648f592ce 0x26ba47ec0e104ba 0x13042e1498b8456 0x169444a44c187c2) (w 0x10c1c980d4912b 0xbec43187450bea 0xbea06ac36108d2 0x74425d45f5865e)) (q (w 0xc5c2ce498f839a 0x1ba24cbc41508da 0x20d42f880cf1626 0x1b8c20484130ea2) (w 0x15cc1e645f191fa 0x26bc31f83e10356 0x9ec2c480e914ca 0x7fc20986da879b))) (q (q (w 0x215c0eb8a189337 0x2c3c3738203142a 0x186432285830fe6 0x10cc53b82f10dd2) (w 0x8e4355842b08ca 0x1b8c3808315000e 0x9742f849a791fa 0x266c36e89a70be3)) (q (w 0x9742e38204934f 0x1b9c21584330dd2 0xb8453288ac9353 0x3d409680850102) (w 0xda434989a90dba 0x11bc239842b06d6 0xb8613c88fd134e 0xf840288229030d)))))) (q (q (q (q (q (w 0x974532824f1112 0x3d413c812d0b12 0x252114c8fd00a3 0x35204ac22908ba) (w 0x1d143a8832f0722 0x23f4371823908da 0x35604a86dd05c2 0x21643fe83011621)) (q (w 0x26a417686e90b06 0x35421584690866 0x25436e80070e02 0xb8447e86e304f2) (w 0x266c2f886dc812b 0x256170809508ce 0x41c14c819f049d 0x9e412e83e901c2))) (q (q (w 0x1b7c2e583bd163e 0xf7206ac8fd012a 0x41c01686890166 0xf9c07486a1150e) (w 0x101408a40b384ba 0x4a423f87a1073a 0x172c13c844b01ea 0x25406a86dd0dbe)) (q (w 0x35606a86dd111e 0x25436f86ab10e1 0x1ba438282e4822b 0x7fc36e8701022a) (w 0x35437386e304ba 0x2cc36f40d591fa 0x35458f8589012a 0xf5c374409591fa)))) (q (q (q (w 0x2ce36f86db112a 0x1b6a06ac91d0ef9 0x184399411591ea 0x1b5c30785d502ca) (w 0x9ac133419f812a 0x1f7423642298b2a 0x11b2133c3690826 0x164430f42e1887e)) (q (w 0x11cc09781c10c06 0x8040fb83690826 0x1c13382e1038a 0x99e1b4841308da) (w 0x99c170c4ef10b5 0x1b9c08a835306d2 0x1b0436f86db0166 0x2c3c16685128167))) (q (q (w 0x29dc32886450d0a 0x1e62133c431085a 0x10242068aed058e 0x14d40e8826708da) (w 0x1b842be83a10a76 0x2c221cec36905c2 0x2c3c3fb80650516 0xf5e16387090862)) (q (w 0x1f6c24582a31211 0x2c3c00e80650e02 0x103432a8645033e 0xf5c370828b08da) (w 0x25436b86c106d2 0x22f40ed8248833f 0x8ec14b81f702be 0x2c3c1df8a5f0786))))) (q (q (q (q (w 0x67c2168a770c8a 0xe841ce84e507ae 0x15f404a86c10dae 0x168a0cfc3690dc2) (w 0x67e0cf841509da 0xdc414080591135 0x1b7404a86d70856 0x1e8c38042498b8e)) (q (w 0xdc402c439d858a 0x155445386e307bb 0x1b9c124839d078a 0x25436086d7033e) (w 0x1b840ff86dd0dd2 0x139431683b8833f 0x16842cf879b0812 0x15c42c585c70742))) (q (q (w 0x1d641d782710abe 0x171c05983710502 0x25436086d71002 0xca452b86e30afe) (w 0x1b740cf82030dce 0x1b5c36f80b303fe 0x67e37480950d82 0xda428282e11395)) (q (w 0x844b983d68493 0x29bc16383590796 0x265c1248aa90f5e 0x27e44bc825711e6) (w 0x163436e843312f6 0x1b7c36b819f03fe 0x2cc1d080950d82 0x2ce0ff81148043)))) (q (q (q (w 0xd0408ac297157d 0x95c4bc826b04da 0x25436b84330dce 0x9265a08862833f) (w 0x1774384805d112d 0xf2c06780210312 0x14b412487af058e 0x16344cb8979033e)) (q (w 0x1b5c12b826d13f2 0x2cc36e8433012a 0x171c4ad40b38dbe 0x14b42e38130833f) (w 0x4c601080b30dd2 0x1b9c1ae843108d9 0x17438442718dbe 0xb1c1e580cf0202))) (q (q (w 0x9c4209879b0653 0x10c401082610262 0x21a429442718dbe 0xd7654685df0726) (w 0xe7616787f705e1 0xcf6059833d0dd1 0x27c04e807d0689 0xdac349821700ea)) (q (w 0x11c401086df06ae 0x2cc374849d067a 0xcf636f84130db6 0xd721a2c5c70125) (w 0x212458743af873a 0x181438043d784ca 0x1dd406783d7058a 0x17741b489510856))))))) (q (q (q (q (q (q (w 0x624355833d0dce 0x1e6c05986e90042 0x105431086410826 0xcf613886df081a) (w 0x840c4875d050d 0x25436b86510c36 0x103420a833d08ce 0x101a143c2710dbe)) (q (w 0xe6c0898177047a 0x1dd434481c30806 0x177400480930502 0x1b6c01081890d56) (w 0xef436f84130f36 0x33c05986e90afe 0xb342ef801d050e 0x105417d8701059e))) (q (q (w 0x1b5c1458271081a 0x1b7c19e8467012a 0xbc401184dc8127 0x1b5c04983cb05da) (w 0x103420a82fb012a 0xcf4235846704e2 0x30c58640938dbe 0xf0c178805d0202)) (q (w 0xef41b48b1f08da 0x24c36f80cf0dce 0x240c485dd0262 0x1744344423d8042) (w 0xc04133428784be 0x20944b082650a06 0xa1c28d86e30e02 0x2413881f90dc2)))) (q (q (q (w 0x1c58f823d0042 0xef423682810856 0x4c437383690126 0x7e605986e90dbe) (w 0xc0c52081cf0495 0x168c2a9858b1656 0x1a4371857f0b42 0xda411e828103f2)) (q (w 0x2cc37480950dae 0x1b9c04982710dbe 0x24e01081890262 0x97c34480b10201) (w 0x104c4b486e68163 0x8436f8281033e 0x7fc36d80b30dd2 0x1b9a098c0930dba))) (q (q (w 0x1b7c3558345117e 0x1b6c05986e90042 0x7e604986dd03fe 0xa0408080c70161) (w 0x24c36e842b01c6 0x1ba400482610262 0x2462058c0210166 0xbc43c48689058a)) (q (w 0x24058805d00e6 0x2cc37485810042 0x11a404986dd0856 0x8636f813103f2) (w 0x112c36e40939162 0x172c049894e8163 0x1c05840b38042 0x24c13e80b30db6))))) (q (q (q (q (w 0x1caa058c0210b96 0x172401086e90126 0x15ea059c6e90042 0x22dc3704131860e) (w 0x8f612c802083f3 0x80c360879b1309 0x80e04980b10dce 0x80c370879b0e05)) (q (w 0xe441e380cf0126 0x1d6c47983110832 0x141428384630856 0x1b5c01080070db6) (w 0x1b9c11e86dd012a 0x4b2125c0b30162 0x1a4c4ae8081051e 0x15f400486c1126e))) (q (q (w 0x1b9c13e80070db6 0x40a004c0210162 0x280a040c0710196 0xed40828429051e) (w 0x20434480c30736 0x261403b40818042 0x2e00580c30206 0x32c4fd89370d81)) (q (w 0x204349800b0d12 0x1c36d857d0012 0x8405886e704fa 0xd544e884cc8013) (w 0xedc00884290ad6 0x32c4fd82bd0766 0x13f4004825f01be 0x1b6c2be80950496)))) (q (q (q (w 0x8411e86dd000e 0x1c36d83e90916 0x7e411e86dd0042 0x2605886e70166) (w 0x2e1d08259163d 0x103c3b140118042 0x10e427786668103 0x7fc36e8a450b26)) (q (w 0x1df400881f98db6 0x1e1c57c826b04da 0x118c04a86d70012 0x163405886e70042) (w 0x118c0fc40098166 0x163457c80118042 0x1df43c3826d04d6 0x2cc05887050dce))) (q (q (w 0x2400580950dae 0x80c49f40098042 0x106406783c1044a 0x1c21b82a90e9e) (w 0xb1401084630dba 0x141c2c684ab0012 0x1b9c04a86d70a0a 0x2e05982570162)) (q (w 0x1daa0fcc0931345 0x141401084630fba 0xef412b80b10dce 0x2416280b30552) (w 0x1f343b1400b8016 0x2cc282850709de 0x2cc55f80b10dce 0x7fc51986dc8407)))))) (q (q (q (q (q (w 0xaa410186db0832 0x24162802108c6 0x1b9c05985050a0e 0x2c2d6826b0162) (w 0x2e05980950dae 0x2c437380110ef9 0x9b404080118166 0x163457c878704d6)) (q (w 0x1b9c05980950dae 0xd2040c00b0162 0x1e040fc87970ac6 0x161421586ab0126) (w 0x1741518a6b09ca 0x122c162833105e2 0x2043b58afb0faa 0x1df40108463000e))) (q (q (w 0x9b400883a1163e 0x163457c878704d6 0x1b9c05980950dae 0x2e004800b0162) (w 0xd0c01086ab0959 0x1a3436e819b0d82 0xb1425a854f0b62 0x2c37187050012)) (q (w 0x25436b80b10166 0xd63b180b28023 0x1dac171832d1595 0xd4204840f08f6) (w 0x9a400884630552 0x1b6c01088270856 0x16c434686dd03fe 0x2416284b50a9e)))) (q (q (q (w 0x1b9c00586e30e0a 0x2cc04a86d70162 0x2e0af88d08013 0xa62008c44d1081) (w 0x1dba010c25d107a 0x1f6201ac41b0886 0x1acc0e140818632 0x25625e81008127)) (q (w 0x2c62bf85970b79 0x1d2a059c9331155 0x83437b41f98f06 0x76409241ff8386) (w 0x10ac1e942038236 0x92e21087ac847b 0x4c212fc0e70755 0x20cc486413188a6))) (q (q (w 0x95c4cb89ca84cf 0x772138c58d1292 0x754285816b0fce 0x108c23e416b84da) (w 0x776013874a83ab 0x70a13ec4090a3d 0x88c37f427784ee 0x12041fd8482850f)) (q (w 0x134025824e85c7 0xb8e171830e8097 0x1c7c180c0070e25 0x152c27c84d6860f) (w 0xb6c486430f8a9a 0xde0708036867b 0xd1621a850d0ef9 0xd5655f81c9046d))))) (q (q (q (q (w 0x95a1d5c1450329 0x13ec4e643b7814a 0x2c622180b087af 0x20621fdc0070e35) (w 0xa14441427d84fa 0x10161a883868807 0x1eb2203c42d1495 0xf2a214c00f0bf2)) (q (w 0x2fa229c0d3059e 0x1f3c576447f800a 0x90c021836e895b 0x63a26bc21f048a) (w 0x38c461418f8186 0xb40c7810489bb 0x63e1cb80e304be 0x1ef227dc3990d6d))) (q (q (w 0x140e27387e91512 0x4ae04182890255 0x24e2286c00f1561 0x1d0420e851b802a) (w 0x6428d441d884a 0xd961b282fa8a37 0x1432216c42d15a1 0x1884524450d802a)) (q (w 0xdec221851a8a3f 0x167a221c48308fa 0x108c4ac45298e72 0x110622082b08af7) (w 0x98c23c8ab70561 0x139c2768b0e88f3 0x17c607181048b2b 0x18162c086a70fe5)))) (q (q (q (w 0x1742307c219133d 0x3b6140845d01da 0x1b342e184e7026d 0xae447585b30abe) (w 0x102420986c7019a 0x7bc0e141378b02 0x4b42c086a70b86 0x1b5422e828101c6)) (q (w 0x7bc2c581c083df 0x7be36a87610d8e 0x24ea15cc3bb0011 0x124c42a455f919e) (w 0x184c10f89e502a6 0x176c2ee877f14ee 0x8c0808a71151a 0xbb417880c900ba))) (q (q (w 0x33c06980d10786 0x200a1e1c0070d8e 0xda41e182b90abe 0x7bc36484310da6) (w 0x1b54353842b02c2 0x168c28e888082c3 0x1a442e382190386 0xd5c1b4836b0da6)) (q (w 0x1b54353816108da 0x1bac0ee822e82c3 0x1b242298009043e 0x7760b0841303de) (w 0x70a15cc001075d 0x19644a1812d010e 0x1c1c15c835d003a 0x10c42328a7705f6))))))))) (q (q (q (q (q (q (q (q (w 0x103420a81dd0856 0x7bc364828102c2 0x8d2043c6d50d4e 0x4dc32c416181c2) (w 0x4b436982b100a6 0x1fcc24e88ad08b2 0x160c35380f501da 0x104c363839704f6)) (q (w 0x13942c5859e80a7 0x70c28e854b0b76 0x1b4c10c85c70d4e 0x25c209bc35706d2) (w 0x1b3a0eec6a70ef2 0x1a2c08c8565157a 0x7720f7c1250f3e 0x70c04181ef0526))) (q (q (w 0x1b0c13d85830d4e 0x102413d8583026e 0x198c07084130d8e 0xc41dc41378d86) (w 0x1342b2857900ee 0x32431f89af0202 0x102407081370ef2 0x4de20986c70d86)) (q (w 0x11743f987e100a5 0x160c35381370d92 0x11741e640538d86 0x77647481378d86) (w 0x10ac1668aef0b85 0xdac2fc846d05e2 0x25bc01886910772 0x8ac02e804d0cb2)))) (q (q (q (w 0x4042b985650af2 0x32407089af0c7e 0x1b0c13d85830ef2 0x1b1c09b86c900a6) (w 0x117c184405383ba 0x77622f89ea826f 0x14e36a808700a5 0x1072043c2390ef1)) (q (w 0x172424087711332 0x1db20f7c28108a2 0x7bc1f386c9000e 0x1b5402986cb0a5a) (w 0xe84029876c83df 0x14c36585c908f2 0x8660f786d30daa 0x1c36484490c09))) (q (q (w 0x14c36582190d8e 0x14e0f786d30daa 0x2be421c826d0831 0x164c3be8787037e) (w 0x259c02941ef8b1a 0x8d63b180528433 0x18943d786171615 0xf941cb897c8573)) (q (w 0x240a184c6fd0846 0x1564294435d8862 0x26c35381c2875f 0x32c125409b80fa) (w 0x232429c424b87d2 0xd8c17943c38a0e 0x2ac1e443cd8102 0x1754199885f127e))))) (q (q (q (q (w 0x2be44a082e905d6 0x232437283c309e2 0x1841a0858d0a0e 0x2ae1a0811500ca) (w 0x6f4546863904dd 0xf1c17482e10c46 0x10dc1e282570bc6 0x2ae03280ab0722)) (q (w 0x45608585c90239 0x4761ca80a714c5 0x12b2137c2010331 0x139c5358ab30c6a) (w 0x13fc0df43338b1a 0x156c30584890bb2 0x72c05d83a302a6 0x1bac3dc85a1116e))) (q (q (w 0x25242c6821f0386 0x241308631113a 0x1acc38686ef0312 0x10de4698332872b) (w 0xe5439185cb109d 0x1daa1cac6b304c2 0x16342d882570676 0x1841d2869688a7)) (q (w 0x1b2417882ed00ca 0xcc416d870d072a 0x9ac00489490f9a 0x114c38686ef04da) (w 0x1c34231840f082e 0xcc416d82f0881f 0x163420785a088a7 0x8ec1d185a0881f)))) (q (q (q (w 0x177c573865b0b22 0x2e44b287c902ca 0x1f0454f86eb0176 0x196c47d43a3843e) (w 0x59c2c889d30b42 0x1f241238ae702ca 0x1bac05d80b912ca 0x1c343778009043e)) (q (w 0x40205dc3950d92 0x17b20b2c2991362 0x2ec06785c90d66 0x21c205dc40f113a) (w 0x128a1cac0bb0d66 0xbc42b0815d10da 0xa8c0a184e50a72 0x21dc1b68937032e))) (q (q (w 0x804033885104de 0xbc2137c1890a5a 0xe2207c1971502 0x1e4c33a4039818e) (w 0x159443c8039096e 0x1ab201cc48b094e 0x1843d980390546 0x1c7c245840f00ba)) (q (w 0x139427e84ff0a5e 0x1ab201cc1490286 0x116603082eb0f66 0x12dc25e820d1151) (w 0x574128824f0456 0x9a41ab8459032e 0x52401c87870a72 0xfdc12e83530d66)))))) (q (q (q (q (q (w 0x14e427f880e8073 0xfc03284590786 0x163456b81930332 0x2acc29b84ac84a3) (w 0x8e41fb82510072 0x9bc34d858d0f9e 0xe61a983330e3a 0x16345598a6b0959)) (q (w 0x1df4215816088b3 0x1acc46484590a62 0x58612e858d06a6 0x1c7c26c881b1109) (w 0x15742b485870286 0x5841fb803904a2 0x8e419987cf0e3a 0x1c341a9852d0176))) (q (q (w 0x6241ca889d0b1a 0x1acc01b40398012 0xde05d80390d92 0x2ec01b865f0e45) (w 0x1acc32f40378d66 0x9ac25440398e46 0x9ec2e4882a8177 0x1544944161889a)) (q (w 0x15612e8a87049e 0x32c515832b0801 0x1acc01b8055096e 0x15612e87250b1a) (w 0xdc1f482790e36 0x13ea128c71b0b4a 0x106418889150192 0x141438d83e90742)))) (q (q (q (w 0x2bdc2d043338a0e 0xe84128833315d6 0xe42c6857d0a0a 0x26ca128c71b006e) (w 0x28ec12583b1096e 0x95c13480550a36 0x108c12883ed0fba 0xdc1f4825d0afa)) (q (w 0x1c7c2c385a50a5a 0x15638d803909fe 0x154128c8b70e39 0x19d202ac71b0072) (w 0x4b401680c30092 0x974070892f004a 0x1df4134842b07d2 0x1c6c01b80550f0e))) (q (q (w 0x12dc0fa821a804b 0x146c210824b0886 0x160c2e481611016 0x1c92024c3e904ba) (w 0xe42968049004a 0x96359871b006e 0xe64004884b0769 0x258c33a403987d2)) (q (w 0x280415e839b0526 0x15f41f483b3076a 0xfa4381851b0846 0x1bac05b852d006e) (w 0x12623180250dde 0xdc1f485030e39 0x9437786eb016e 0x24024805588c6))))) (q (q (q (q (w 0xe42be80548093 0xdc024841b0012 0xe623180250dde 0x2012024c3e90d89) (w 0x1d7c1e540558196 0x7ba0b0c5ad1372 0x272c3c341ef93f2 0x1ac4490837e83eb)) (q (w 0x1fca10dc7190e2e 0x92e35887191242 0x5140c981c7157d 0xcce0a289b68327) (w 0x112408583210edd 0xc8607183e08217 0xdfe06380c105fd 0x13da1cac9370e45))) (q (q (w 0x24743f843f7863a 0x104c01b871a8803 0x76c3e044198742 0x27ec3b2444383ae) (w 0x204a224c3eb13be 0x27942d1859109ce 0x29343fa444d8b42 0x116605080a309d2)) (q (w 0x17642c8884902a5 0x117c0a78b0e88bf 0x188430886470596 0x29cc05f85e70bd6) (w 0x1134206841508b2 0x50c01384490742 0x87c375822f1262 0x2438d83690312)))) (q (q (q (w 0x72c10382990b92 0xa040cf87230126 0x18e413940938e4a 0x72c2c88449837a) (w 0x1c6c0e181c10746 0x259435983a1006e 0xe8e04986c9043e 0x71419a81910fbd)) (q (w 0x7dc221853888b3 0x121426c89cc88bf 0x47449f855b0956 0x14b459585a1081a) (w 0x52438e870d0afa 0x13b427286c9045e 0xbb40c881a88913 0x121425382a30fb6))) (q (q (w 0x11b408e859b0ab6 0x15f4272848908b2 0x50c375871d0e1a 0x117c10f822f0292) (w 0x1f6a0d4c6c906d2 0x64420a8649056a 0x2bac29d85a30c4e 0x5241b4845f0352)) (q (w 0xa642e4871b045e 0x1b2410f89650502 0xe54106869a8353 0x1c342be852d0d66) (w 0x1c9438e83a30352 0x1b243d480930d92 0x33c0b241a98126 0x1bac0b380b70fea))))))) (q (q (q (q (q (q (w 0x171c14c820f0e3e 0x59636482810d66 0x1c940b281a90e45 0xfda049c0090126) (w 0x6e456b8aeb0296 0x6a63e4871c82cb 0x115c48a8821099e 0x1acc2dc820f0a2a)) (q (w 0xe561b882810b8e 0x13f448a8a11061d 0x11446e819b08ae 0x22ec051878b007a) (w 0xdc42e382910dd6 0x59c3fa85a50126 0x1b2400483950e3e 0x1bba0cfc281033e))) (q (q (w 0x1acc140819f0042 0x1432010c7230b8e 0x16ea0cfc39b0732 0x208c1e2429190fe) (w 0xc3e218850105a6 0x41a1b8c5cb08f1 0x16fc521812d051e 0x9642c283090fda)) (q (w 0xe5c3c0844b01c6 0x140c366428f87c6 0xdd42278b308613 0xeec1358af4872b) (w 0x33c3bc87f50f9e 0x17c1ff8a2b0012 0xa8c4b0885100ba 0xdb42c680c909b6)))) (q (q (q (w 0x172c369836d0786 0x1b24029858d1402 0x108c1ca8691051e 0xa3e2be86cc80bf) (w 0xed42be88b70d99 0x28ec18443958da6 0x24b41d983950732 0x14c1b886d300be)) (q (w 0x177a02fc3e90192 0xdf404d43098082 0xdc62d280528137 0x1b0c3bc80e104ed) (w 0x14b41a085cd04e2 0x1b2c1de88090d4e 0x92415c43958daa 0x23cc31342498f5e))) (q (q (w 0xf403187790bb6 0xf2c29487090652 0x29bc16385590726 0x2b1420683950492) (w 0x27e4064800906d6 0x16344cb825712f6 0x1b2c1de88090daa 0x33c101406380be)) (q (w 0xb1c15883cb0a86 0xae606486a7065a 0x26c15c84a10491 0x265c4bd89f90da6) (w 0x1b2c12b82690b1a 0x10341ca409b80be 0x1b54004809b158e 0x17c36583bd1012))))) (q (q (q (q (w 0x18e1b880630d22 0xa3a04dc4430b61 0x9c08e83b50922 0x2b5c2d082310812) (w 0xe5c1d08aeb0442 0x18c36483e50b1a 0x1242124c0530192 0x4761178151023a)) (q (w 0x4742ab822d0935 0x1b341d982a30742 0xe5c20483b50afa 0x18c36483e50192) (w 0x76c19b87ae823b 0x10ac3be82571066 0x47437586c30356 0x163455f88b709ea))) (q (q (w 0xa8c20684150492 0xed42be86cd0766 0x14c06483970812 0x1b241f2805f0d96) (w 0x14c2c685a100c6 0xde4220405f8012 0xf9c530847d088e 0x47647f80638b96)) (q (w 0x6ae02f886b0da6 0x6ac0edc9670d95 0x6ae029805f0d8e 0x8b62f987cd1221) (w 0x1b1a124cabf09de 0x47210cc05f0432 0x17c36381db00be 0xa4c23e411d80a6)))) (q (q (q (w 0x76e1f3844b09d6 0x23fc35383d30d96 0x17c363811d0da6 0x70a08ec1ab0d9e) (w 0x1fd20d5c6a7106e 0x6140f281e7100e 0x57400481ab0d86 0x474215897f098a)) (q (w 0x1b2a0c2c5850916 0x6ae2b1821911c6 0x11f4191854107ad 0x47421583e708f6) (w 0x61410c86cb0916 0x39c08041858356 0x1a9c4f4406b80d6 0x6ac3bc824e8357))) (q (q (w 0x6ae07a823904f2 0x6ac36182250491 0x1b9408e87870676 0x1b4c02983530b1a) (w 0x17c3638185099e 0x19844ff862483cf 0x91402181350c2e 0x1b9419d81e70486)) (q (w 0x12341a9858d0f0e 0x133c36984ab023a 0x14c02f86c7030a 0x1e0209ac1ab0d86) (w 0x188c09c89770712 0x16ac00486c31292 0x9ac136811d0b0a 0x14c0d586c3026a)))))) (q (q (q (q (q (w 0x210a0f3c4ab091a 0x8962178435052e 0x9b413581e70d96 0x6ac36181350b5a) (w 0x61426786d300a6 0x13fc1124135823a 0x71c30f41858d9e 0xd8c33485390a6a)) (q (w 0x11ea0d5c76b0876 0xef40d541e787ce 0xd5c0f341ab89fe 0x8b20f3c11d0856) (w 0x79c29c8535038e 0x1b2c27f81ab05ee 0x4d4367811d030a 0x2ba0c2c05f0d8e))) (q (q (w 0x9040048111034a 0x188c0b785d50bf6 0x71c01f85b1037a 0x155c2a785550a6a) (w 0x71425d82f1055a 0xcd457d88d906b6 0x17c363818505f2 0x4d436784ff023a)) (q (w 0x2be3aa86ce807f 0x2bc13580510d85 0x290450340518856 0x13fc1b480af8786) (w 0x13fc05741118d9e 0x44436586cf03ce 0x47409a8051007e 0xa941b082ec807f)))) (q (q (q (w 0x259c03186ca80a3 0x17c363803f0da6 0x23240e68a06807f 0x2be208843e80c7) (w 0x14a088c4730816 0x17c36388e9007e 0xee01d83ac807f 0x16241cf80ef07c1)) (q (w 0x1f0402183ba80a7 0xfc20482348087 0x4760d283ac807f 0x1b3402f89470d8d) (w 0x2114158403f807e 0x1b4c2e58847088e 0xf9c10c86cb007e 0x17c47f82190d96))) (q (q (w 0x17e0038036807f 0x269209ac261007d 0xe4c4344185868e 0x26e136809a834b) (w 0x6243a6855d04dd 0x195446681a08357 0x142421c83388343 0xaa448e41c78662)) (q (w 0xbb400f8308839b 0x252455c41e785e6 0x2bac313421984da 0x13143c784c8844b) (w 0x1a64003869a846b 0x90e04986ee8483 0x1ae20dac1b5007d 0x10ac4f84249811a))))) (q (q (q (q (w 0x1c5c43288bc84db 0x10fc237428f8e32 0x139c39342a5929a 0xab6100826f10ee) (w 0xac627f82cd05c9 0x2982037c06f007d 0x12215cc42506f2 0x6c401f40498192)) (q (w 0x22ac1c98a728363 0x2cac49142e5843e 0x1a1c0c5855b0b1a 0x188c3148a210272) (w 0x52c0a4821f0266 0x13b41f78a5e8267 0x8ec37585a10e96 0x87c455859115d6))) (q (q (w 0x7dc174819685ef 0xbdc099845f02be 0xb9410f8965059a 0x1cba099c14b0292) (w 0x1ca43d188c10f62 0x1c9c0a182c5059a 0x237439442f78296 0x2ec39785b90b8e)) (q (w 0xc4c0c687c104d2 0x10ac06885cf0c82 0x15f417b83c50792 0x1c3c0a4814b0e4e) (w 0x1532184c21f1156 0x145402c820f0686 0x16626785c70f46 0x6343e080bb0e5e)))) (q (q (q (w 0x190445383130e52 0xe4c2be85cf05ee 0x52c18487270aaa 0x1c3c45587b90292) (w 0x87c35a83bd000e 0xc2622e898085ef 0x2084470899914a1 0x16ec2cb86b5041e)) (q (w 0x171c28a857f0502 0x1bc417b80088647 0x1ad4107803f1582 0x134c184871b0b8e) (w 0x97454b43098646 0x116c22a8a508647 0x4561f381148653 0x22ba19cc33b1219))) (q (q (w 0x9c3f7434789da 0x20521bcc04306e3 0x12dc00386af09b6 0x135c02183ac872b) (w 0xe8e14e82588733 0xb0c160842115b9 0xafc29f88168587 0x161443984c50f22)) (q (w 0x19cc12483e70b96 0xa6c09e88f70542 0xeb62678248857f 0xafe14d8673057e) (w 0xafe15f8a1f0585 0xc941f485cb0905 0x922161c673063e 0xa84551853f13fa)))))))) (q (q (q (q (q (q (w 0xb0c160829b027a 0x19cc16083ad0ce6 0x19ca18fc2c30536 0xb22192c29b075a) (w 0x120c2408791080a 0x4f4192824907d2 0xc7c33985cb0536 0x19d459182c30582)) (q (w 0x98435e42bf857e 0xfa130c24909a6 0x19ac33982610d1e 0x98614d80090546) (w 0x1a0c15189d50cdd 0x1ec440b42bf857e 0x12340468249027e 0x98415f88f70ce6))) (q (q (w 0x38c17e42618536 0x112c194429b8b02 0x9362b6824c857f 0x10a2098c5810261) (w 0xdf430740cd819a 0x42e1f3810a8583 0xa42161c5c91639 0x1ec2cc42918b06)) (q (w 0x80e1ef82028593 0x18a0c7c3e5031d 0x15fc11a406383a2 0x8d62bf84c083a3) (w 0x71a17ec41312bd 0x13b459b41c785a6 0x7b604481ec85a7 0xfa103c207007d)))) (q (q (q (w 0x85401f42138426 0xc7e26a803e842b 0xfa192c4d1007d 0x85c01f432989a6) (w 0x82e105803e842f 0xfa104c209007d 0x1cc01f407580ea 0x1b6036803e80e7)) (q (w 0xfa0d1c1a3007d 0x5dc01f417582ea 0x5f60be803e82ef 0xfa0bdc17b007d) (w 0x67401f415782ae 0x5e60bc803e833b 0xfa0d7c1af007d 0x6cc01f41ad835a))) (q (q (w 0x61e0c48186807f 0x1da0acc18902b1 0x1c0f740778312 0x6ce29689368313) (w 0x19c20d5c52d0355 0x96414d8a5112ce 0xc2c17f829f053a 0x2afa0f7c66f060a)) (q (w 0xf944d6429b8666 0x7bc2be829f04c2 0x5660ac84a483df 0x1322199c215007d) (w 0x23e4528437d82f6 0xc2c17f82ab0746 0xf160f7866b060a 0x246c1d9826d162d))))) (q (q (q (q (w 0xe8c528836b03be 0xa7413083c50cde 0xc1418582ff053e 0xaac47c426d83de) (w 0xf941f3866f14a2 0xc1418582ff04da 0x9b602e81ef0cd6 0x12921d1c50b08ed)) (q (w 0x6ba1e2c31f0afa 0x4f412481350652 0x1ee400443d78276 0x5d40e143f78286) (w 0x4ec1fb867702eb 0x215c3da822e87ef 0x19dc27a88110cea 0x52c0a687c911ae))) (q (q (w 0x1baa0a6c4870956 0x51a1ffc7b906e2 0x19cc2e38215026a 0x17cc54489d8880b) (w 0x8ec33a858f07ca 0x121c42a88690ab6 0x102e0538a708477 0x2dc0a783ff0475)) (q (w 0x1bac3dc81510816 0xe84243821f03d6 0x240a6840483d7 0x288421889d68477) (w 0x229c0b38aa90a9e 0x101610f86bb059a 0xa042cf88e5049d 0x21c49383f709ca)))) (q (q (q (w 0x984339831f078a 0x1edc11b43f78542 0x162c148440b8bca 0x13942a2853d0b3e) (w 0x5642058143094e 0x15f433a82cd07ee 0x19cc11d866b1022 0xa7c25582a104c2)) (q (w 0xa4604683050616 0xee42be814d0cd5 0x324046829f04c2 0xa44338858d0656) (w 0x32459e83b8829b 0x127c09d84e5053e 0x19cc2be831f078a 0x19fa148c2a104c2))) (q (q (w 0xa84339823b0c7a 0x1024562432b853a 0x15742c283b90cea 0xe3c33a43c584c2) (w 0x130c27e89f90b5e 0xa7414f82a1078a 0x9b40da438f8b1a 0x82c33a815b026a)) (q (w 0x19cc27e852b142a 0x9b633f83050cd6 0x9b410a87b10a91 0xcac33880c9071e) (w 0xe04148866b0ce6 0xdac182846305fe 0x204433a401b8036 0x7ac33b8087106a)))))) (q (q (q (q (w 0x8ec338858d0746 0xa44335867f090e 0x56c09a81b483d7 0xca400d821700ea) (w 0x6e148867303d6 0x1a0a0adc21507ad 0x56c00d81eb89b6 0xdda00dc2610ce6)) (q (w 0x9f400d423b923a 0x562136c67507ca 0x19ac2be81ef075a 0xa84130867304da) (w 0x29c2136c6750036 0x1564111802909c2 0x52c385868f046e 0x19da11bc3a10447))) (q (q (w 0x133c33f814d080a 0xa84130857d02b2 0x7ac136801b0ce6 0x8dc136414d84c2) (w 0x2400d814d0cd6 0x1a0c12c89ba8037 0x133c4a587c6829b 0x4ec0468249027e)) (q (w 0x104c003867503de 0x6c33782610ce6 0x14fc171408d8cd6 0x172c25189c709f2) (w 0x4f412484cf0692 0x19d40f783e70276 0x19ac0468683000e 0x19bc15082610ce6)))) (q (q (q (w 0x276c337408d8036 0x23600d808d0012 0x19ac09dc2ab13a9 0x161c1be413d83de) (w 0x19bc09e834a827f 0x19cc046815b0036 0xbfc1858305029a 0x6c046815b053a)) (q (w 0x5d4127401b8ce6 0x21c07a82790f56 0x112c0ea408d8472 0xa620a6c3e30b96) (w 0x56613c8215010e 0x2920adc57d094d 0x21c199417586aa 0x16240438a9a83ab))) (q (q (w 0x26bc2b9823483d7 0x70a0f7ca650c7e 0x1fb419042358416 0x11743ca812d0ae2) (w 0x218211bc0e30b02 0x1bd2124c17b010e 0x2a1a12cc6ef0ea2 0x1cc23a42618186)) (q (w 0x98606d826084db 0x12e49e804b0035 0x2a4408480310729 0xfa412e84db0192) (w 0x63 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,712789),(4,52),(5,247725470450524196),(7,119860593524869),(8,9445881516150522314959),(10,119860593524871),(12,119860593524883),(13,9798992004),(16,140202094755926),(18,117660025880662),(22,118759605059717),(23,139649050722388),(24,123709353812130),(25,13221625997),(26,1148541614736212181),(27,123709421158486),(28,123709420347478),(29,608036532934787092),(31,8560118009300832550952),(33,34088551882759),(36,1099002018432221346),(37,7969849224939078566020),(40,53332018831430),(41,999917328065290387),(42,1031445275444158597),(44,9408924972111030304930),(45,7305658333200229924999),(47,123709421158485),(49,69825900978223),(52,3800421136335905292304),(53,968375084887711879),(54,79723788034088),(55,9195020328),(57,9195003944),(58,9731907624),(59,648593671881523241),(60,141304357847136),(63,927845989125062799),(64,8187912261),(67,12416639016),(70,14429904936),(73,963871483783462967),(74,64684320426823103726886998),(75,1148555360108077278),(76,114358941237381),(77,572024226576769071),(82,283758665985802284),(84,155037179535383),(85,4685981949312767434761),(86,963883583311110295),(87,311990209856341742286021501006),(88,9445881510652964200638),(89,47832447131655),(93,314455812589526081664652034054),(94,73753035317191151377235976),(102,981903480318443653),(106,1824027675456184396),(117,14295687315),(118,17114521747),(120,855785096552431751),(127,3173222820734921252870),(133,140202833797325),(135,628947897750361596845895303334),(136,311990209856310214339448127520),(138,140202833797327),(139,6493952053811352813704),(142,14647129172425581174790),(149,1148539962515472529),(152,9445881515601102069975),(153,2292127712169794637842396871991333),(154,1515560),(155,9408965512752537256086),(156,218259904036963),(157,6778789973),(158,64985740206965421769498709),(159,8560329705973257527336),(160,118209782366374),(163,1153061704688861346),(166,132506252402901),(169,10773348923201055662084),(170,88255274563533723457126437),(171,125905155432488),(172,140753663090728),(173,8707894651364685938852),(176,574473998380472134501881274390),(178,13429734139950069620777),(181,572013781216280623),(183,17531416839961858464342022),(184,216195324652478471),(185,27204041017110589860069415),(186,38385719323756232459010068),(187,127005338427432),(188,100616522227752),(189,127005875298344),(190,127004801294376),(194,9076843046387410673871),(195,1035923583015108649),(196,572019282465710135),(199,1040449725718265969),(201,571986292754423846),(205,495452588557656105),(206,91820295004200),(207,117112150016204),(208,2271877492634384626566694634569744),(209,128104312938536),(210,56630687481875),(211,972894630654484501),(212,8412679115214504239145),(213,1031386442443857937),(214,6789194543930004275240),(215,8560118009300832780328),(216,8560118003803140194344),(217,1099004210743418897),(218,8560118009300698333224),(221,8523210791),(222,220455974060076),(223,69826370822199),(224,8188076117),(225,1425570),(226,62128782958640),(227,69825901289551),(230,1824027674583752774),(232,77077581330138584218648710),(234,8892375579258008961064),(236,10872823951),(237,1040455223746420898),(238,1148531717184864401),(239,10000318548),(240,12819243173),(241,1153061707239063714),(243,1842016232623218706),(244,8818399452329718177942),(245,968374537145335848),(246,628946083992652248634367795335),(247,77077544396111991228784790),(250,38387453461827544915828780),(252,28412966872745219692077060),(253,831924723608170158329017245737),(255,89070173782152),(257,89070509367437),(258,1153061707239063735),(259,11879702568),(260,97318524297256),(261,132503030849576),(262,11879596177),(263,1148550411634221218),(264,1040432681274720431),(265,11879456808),(266,16174686248),(267,132503030603816),(268,1819524072674353205),(269,968390476573835348),(273,454911396757807145),(274,222108596944940),(276,69822948237338),(278,3136297815086893219884),(282,132503030743080),(283,1148549861811609790),(285,8215282099975579702837564225994828),(286,122603130593365),(287,140749837713457),(288,117661972430864),(289,963871487541887062),(292,1148544910854864936),(293,9076883569987023781972),(294,8191322751510859112615),(295,855785096552431766),(296,1026938371308396630),(299,8523595838),(300,8486466144288517832726),(301,123314012683421475182051360),(303,1040450275608510599),(304,118761551487123),(305,1153045214363582677),(306,67625804152854),(307,2576143351783574328584661903982636),(310,1013427026495840296),(311,1108011409998159889),(312,38386973864502624180953141),(314,12818825270),(315,1153022671958851734),(318,972894624278814761),(321,8560329707622524969126),(323,549493036447866899),(325,51682885427219),(327,76775645018628802216624176),(331,4169455102501000265774),(333,571986292754423816),(335,950348591616016516),(338,311990209745647764845791658016),(340,8523456582),(342,9076806952710480142353),(344,6789226047683496304727),(345,62127104729095),(348,1153054010859249869),(349,73753182891143743805882501),(351,122609976574048),(352,132504909652104),(353,140202833543330),(356,8154420244067006873733),(361,11953999126450703745073),(362,31133160660864922755940356),(363,12027736550504988786756),(365,8523472967),(367,77078245480472634096861318),(368,62127776047145),(370,3210111816827585077289),(371,47834259185671),(379,72846045205519826329968681),(381,224306412503116),(382,4132489554010965655568),(384,126458065109079),(385,5172633493306766826251792895574064),(387,126458200227942),(388,1148550411634606176),(390,69825901371471),(391,508963389251969103),(393,11953940565910712549380),(394,6241755206),(399,132506789388328),(401,118210252169382),(402,128108608659496),(403,51682885623830),(404,132506789404712),(407,56630687965263),(408,8523489359),(409,8892375579807764774952),(411,572024229395554372),(412,33854018585813373099032620),(414,314470623997072390003337052204),(415,140754602623152),(416,69826572378191),(418,69825498570799),(419,572019281995890765),(420,1085494519158989007),(425,7583998029),(426,69822545502228),(430,53332153065504),(434,1837518131426869265),(435,1837530776884428881),(439,25995041347460474903633926),(440,378322711207911430),(443,110621398517234025747955790),(444,25389729855899471699959829),(447,112710814703750),(450,131956429430928),(451,1071984270166769830),(453,74357830281905344559308966),(460,27808467073966002502295605),(462,47834124967943),(467,4685972950911551987756),(469,238715522014035976),(471,67075779764269),(473,990910679573102740),(475,4685896364976660398124),(477,34088551882774),(481,572024230469304367),(486,67077793226760),(487,77077802650515278864507046),(488,34156176033039613593534470),(489,62128917299285),(490,1153045214564884688),(492,999917878962077846),(493,1085481869137510536),(494,1148550411634647254),(495,1564834),(504,62129185398829),(505,88859848194340626935234600),(506,14757823148216879308818),(508,51683154108442),(509,123159664394325),(510,968375087236694163),(511,378332608825843718),(512,1002769818794941442904845287456),(513,9408879910273146044591),(514,3800466176180469801001),(515,53332421566486),(519,609138438938087785239549386760),(524,117653986000981),(526,131956496638158),(534,53332421566544),(539,69826572492885),(546,1153045214564909261),(547,9445818456959042117839),(548,567488191557648428),(550,279802256127927155684253409284),(553,8523472904),(559,4169324478868675223593),(560,572013782826934313),(575,5963711797206095146526713565061124),(583,237713202851774116047855476780),(587,59379735519302),(598,36876406948845091201581102),(606,963850594338021462),(607,427889798859579414),(611,508960090381574231),(613,463926291520200745),(619,3173222820734921252885),(621,15101239492),(622,118761685901510),(623,105014568083509),(625,140202430939286),(629,1040455223410622626),(637,1098998720098902164),(653,131956026753228),(655,30226466282644251840389124),(658,5172623585253866510192528606904454),(659,1080995317645107374),(660,67073766473773),(691,1153061708313116862),(698,1022438075987951764),(701,1099002018633785491),(714,11953999126450703827014),(723,21103786592985056144139077716493352964),(724,1004359347591372841),(730,609136323133165828765366542398),(731,118759604945029),(736,8560320698775009263749),(738,1148550411634614491),(743,213856219611140),(745,216055242866692),(746,218254266122244),(747,414377898519330836),(748,213858904293420),(749,222652312633348),(751,224851335888900),(752,65287454743161263509250057),(756,3252501),(760,118761685713044),(761,3320765255823988736044),(762,15053007084392475664460),(763,1148555359436914863),(766,3318043),(767,3350811),(771,3318049),(772,3350817),(774,3219749),(778,3350821),(780,3252519),(782,3350823),(783,216057927548972),(784,213861052039244),(785,217707194990636),(786,216060075294796),(787,222105241501740),(788,224854020571180),(789,4132331908230449299472),(791,727939572995847766944275300358),(793,1327151),(799,140200014823574),(801,3219781),(802,3252549),(804,3318085),(806,3252551),(808,222657145061452),(809,14647120165776485146642),(810,217709342736460),(811,906210194089666827543739220009),(813,224307217989731),(815,132506252140706),(818,3187055),(822,9445818456959042101453),(824,1143994578694602878),(833,1008886589873487968),(837,1040435979876753558),(838,4058747614811174461495),(852,101167351890056),(861,56630687752199),(863,29017724939481407440912404),(872,1144040757645729863),(876,91816133902423),(882,572024230469156911),(885,3691421716),(899,1818771),(900,53332153065480),(901,55528894382121),(906,77078097870495644843958422),(912,140202833838288),(927,1013430876934627473),(930,56631157776466),(931,279805279438555332391464910852),(932,1153061707440439407),(933,3468379745205874638852),(936,56631157776406),(937,1071984270166614182),(939,158332426133513),(942,51682885394454),(944,17114521813),(945,1040476),(946,10134519894),(947,60480052568134),(948,123155302629472),(952,140202833838296),(953,382836208453361669),(955,1148519072331612310),(956,12415582248),(957,118209849516210),(958,8523726942),(959,30240126828564),(960,135255031472338),(962,9408695262688423854230),(963,8523726910),(965,387322213545590788),(966,30240126607365),(974,945853788350218387),(978,950360688727212182),(979,1153061707440652496),(980,62129185398825),(983,33854018585810625662386222),(986,31131795439656287464644612),(988,3691421732),(989,178676679950412),(991,572010484829143110),(992,34088551882790),(993,454892702644117542),(994,51682885673030),(995,8523710556),(996,55529028624425),(997,1080989267109191734),(998,3431477246563149266988),(999,8188207149),(1000,140749837828258),(1001,33853944789819433645621292),(1003,8892402627796626964589),(1005,62128917086216),(1006,778331),(1007,62128917102600),(1009,118761685713032),(1010,62128917102660),(1013,753747),(1014,15436669071),(1016,3579091720553550413856),(1018,30240126844950),(1020,69825498669118),(1021,123314566121771383975936044),(1023,752156666665181192),(1030,101165002981399),(1031,30829748465705265861550086),(1034,954863736451006548),(1038,9002984003701568995476),(1039,53331011706888),(1040,9445818464106941358256),(1042,495452589698629654),(1043,572024230469492830),(1044,140203773452450),(1046,1148553161084690594),(1047,56631627227183),(1048,47832917008403),(1049,38387490413869084560539692),(1050,6789226047682825166935),(1052,6510190624),(1053,1153022671958851729),(1055,140753663090850),(1057,62129789829217),(1059,1153045214363582679),(1062,1008923424519667808),(1064,62126970511368),(1065,15089675365617135403014),(1066,6778798157),(1067,56631627538470),(1070,56630687612950),(1073,56631157776422),(1074,8855473099851636269140),(1075,1080981565830127687),(1076,56630687973398),(1077,69826572509278),(1079,108311090176097),(1082,405366852517371920),(1085,60480052453414),(1086,999903581753753745),(1091,53330877685777),(1092,999900284628361366),(1093,139652204838999),(1094,56631627399206),(1096,508960088904769553),(1097,8855464055267173736489),(1100,12349530278),(1102,139652339761278),(1103,572010485097603104),(1104,17181368495),(1105,9408924972660920082594),(1106,8560329682882506645654),(1109,391843407506776071),(1113,53332018855968),(1114,140749837885616),(1115,8523751525),(1116,1026937271796768852),(1118,62129789739056),(1119,62128917225504),(1122,753723),(1123,9408965508355497582782),(1124,69827176046639),(1125,59380406648917),(1129,6778691661),(1130,56631425687559),(1131,59380540940324),(1132,56631426277455),(1133,454917440850272261),(1134,77380661294669605875671081),(1135,131955757547605),(1136,9408924972660920287408),(1139,26391030702085),(1142,1040432681274589334),(1143,572024229395554336),(1144,6778396717),(1145,69825297080375),(1152,6174416941),(1154,972895723387936791),(1155,572024229395554366),(1157,33853944789827131569438764),(1158,33854018585804027250196524),(1159,53332622876704),(1161,8892375605650314944687),(1163,6778740821),(1166,1824027674583752780),(1167,1783495277937418316),(1168,1004420928631717972),(1170,62129185620016),(1173,1837521980522872908),(1175,14497013896),(1176,9999654962),(1178,74357424381469331744276628),(1182,118759605330056),(1183,302088200883787143912926838834),(1186,508960088904769543),(1187,7584129109),(1188,69822679785517),(1190,53332018831392),(1192,62128917299232),(1193,118757189099655),(1194,508966138030718993),(1195,62129185718357),(1202,29140413947945),(1203,8523620437),(1204,62128917299292),(1205,26391030841351),(1206,828744804741554309),(1207,101165137272965),(1208,140749837713553),(1209,8523653165),(1210,9076838540038198648975),(1211,549493036112338997),(1213,69825498636335),(1216,140203907670238),(1217,9408965508355497320610),(1219,1153061708313141438),(1220,9076770979996205965462),(1221,140200014692499),(1222,9002984002601856114836),(1223,56629546852399),(1224,14832099436),(1225,69826572509246),(1226,140749837828261),(1227,67076719624269),(1228,1153061706366836926),(1230,67627347927127),(1232,1085480221950484616),(1237,1108005919353659542),(1239,140200014921878),(1246,999899733463056529),(1247,38085258954455229361668140),(1249,828744803935510581),(1250,122060489080982),(1253,38386715538020300621275180),(1258,6510256196),(1259,36875742730930105991970822),(1263,8265105231902718214292),(1264,1022421581367271574),(1266,50581092057133),(1267,127005942538390),(1269,999912929481638033),(1273,1153061705090981983),(1274,9261373532570748764310),(1276,69826371133527),(1284,8449622214436684710036),(1286,454892702778163205),(1287,463901001746030614),(1289,60480052543575),(1291,54432000286740),(1293,1144032512986611838),(1294,4649011904371877331020),(1296,47832447107091),(1298,3959857172),(1299,571983915489803958286568579094),(1300,47833319546887),(1301,1013427026495963272),(1302,131951059804241),(1303,13355221000),(1306,123155436830816),(1307,9408879933363896762530),(1309,1031444175731146949),(1312,62127776063527),(1314,38386900045993434027507756),(1319,30225101070441715888963590),(1321,69825095983126),(1325,572013781216305199),(1326,454892702778335252),(1330,118211661512887),(1335,69824827506767),(1336,378313914779222020),(1337,378332608825802758),(1339,1783478785128718412),(1340,13503521126143398363185),(1341,571987392802971689),(1345,118209849229448),(1346,73753182891143741054197893),(1349,53332018872340),(1350,1787976884513071108),(1351,117661570228361),(1355,968378385838825638),(1356,60480052510807),(1359,463904850171043881),(1363,463926292661051433),(1366,56631426015279),(1367,633902376145341804362129260566),(1375,1040492),(1376,140754602614960),(1382,117661972742198),(1383,3556933651),(1386,572019281996030039),(1387,3959857188),(1388,572024229798355023),(1389,30226244885681618611650564),(1391,69825901322327),(1392,4685981958111276490793),(1393,53331481591816),(1394,283753167957860360),(1395,17531453724441157293981700),(1396,7248535643),(1397,884795),(1400,62129789599789),(1404,67077793497165),(1408,110621398472192531379150926),(1411,22542538801157),(1415,11953940565911384195142),(1416,247617327813474943094565208134),(1420,4501514510226281676846),(1421,13429734148748914237484),(1429,554004883889045550),(1434,51133398310982),(1441,28715308972093318854197292),(1443,50583239294995),(1444,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16d20adc57502b5 0x93c12a82690aee 0x161c0bd8a27019e 0x24f4037801a8523) (w 0x8c40138152853b 0x183430f822115ae 0xa8603787e282a7 0x3de0bc80f7049d)) (q (w 0x6a171c0c30035 0xeca17fc0df01b2 0x18fa182c427056e 0xcfa185c0e502f2) (w 0x4d42e38321842a 0x122c0ab85c08657 0x4d4083433f864a 0x1fb4096434b80de))) (q (q (w 0x4d4150437d87b2 0x21c11a803e8543 0xe0628487cc846b 0xff412981e5030d) (w 0x1da2077c22b01de 0x61e082810700de 0x78612781e1007d 0xb341d3868d0f0d)) (q (w 0x1bc41c7c94903cb 0x67405e43958012 0x4042be805d0346 0x5e4446884d0e4e) (w 0x3844f0824f02ba 0x1c38782cd04f2 0xc4a05ec395026a 0x93c02e815d111a)))) (q (q (q (w 0x1c13c80e10202 0x2b7c32a864504ba 0x5e60e382cd0552 0x6640b181fb0be5) (w 0x19456b819505e2 0x656310865d0292 0xaa40ca80c902f1 0x1c38782cd15be)) (q (w 0x5e600480bd038e 0x86405d8b070bb5 0x59c35d8a9f1442 0x2405e81790de2) (w 0x55e0ab81b0817b 0x1ca40b3c0e113cd 0x275a0bcc25d017a 0x1634479826b1062))) (q (q (w 0xb942ad4195843e 0xd040ca86290cb6 0x2f417b80b30e5a 0x1bc404d821f1292) (w 0x492059c58d02f2 0x15b41ef81c312ea 0x1a0c1cd8113016a 0x28d4064810100de)) (q (w 0x1ad4059833f026a 0x1ca4245848d077a 0x1c004870f017a 0x139c52283768167) (w 0x18a4343858d09e6 0x25240598727157e 0x1bc405e858d0136 0x54446d40bd82f2))))) (q (q (q (q (w 0x15541e58a8d141a 0x2f4537843905b6 0x252405987270c46 0x1bc42c6809b043e) (w 0x10c4eb40b382f2 0x23cc13584391062 0x1bc42c6821f0166 0x70a059c00902f2)) (q (w 0xfaa05ec1cb0d6a 0x49608381010192 0xa601580290efd 0x1a0428983d10a69) (w 0xb1c16780290ba6 0xdb442880a105e2 0x1cc03a86830d3a 0x12ac05e805d00de))) (q (q (w 0x1cbc10f83090e5a 0x4920a8c0090166 0x54409a83bd019e 0xfc4575844882f3) (w 0xc940ab419589ce 0x49451a81950e4e 0x2439783090e5a 0x2f40bc8245026a)) (q (w 0x2405983bd043e 0x1da4080412582a2 0x5740be87f5019e 0x2409a8151024a) (w 0x1c1b887b8824b 0x24375821f1156 0x5245384151824a 0x1c10f88ab0f72)))) (q (q (q (w 0x1ee4003813282af 0xa2c1c983c9066a 0x4940a886eb02ae 0x1cbc184872d0012) (w 0x154c58c41258166 0xf1c00482310fba 0x2894184872d017a 0x54600480b30e5e)) (q (w 0x17cc0abc9bf15f1 0x15642a8839112ca 0x1cb425580bd02a2 0x2cc3978a250612) (w 0xad451441518012 0x189c0a4864b0bb6 0x259452e82330c52 0x1d720bcca25017a))) (q (q (w 0xbd40bc8559097e 0x240038acf02a2 0xf2419a83c682a3 0x134038801a82f3) (w 0x18fc080822b0d3a 0x71407087770402 0x1cb409286f104ba 0xc9c059872f0612)) (q (w 0xbea026c151016e 0xa5c2768ad710a6 0x2bac0ab84ac82a3 0xe444b282cf02a2) (w 0x1d741e585510726 0x26fc29a4157878e 0x5cc1d5419585c2 0x6541b182e90be6)))))) (q (q (q (q (q (w 0xa5a0cacaeb15d2 0x1f7449f419d8fba 0x139c276819d0442 0x2f41df81951656) (w 0xc2439681250956 0x65600480b30e5e 0x451486450569 0x139c27681510caa)) (q (w 0x167418a84ac82a3 0x9941c9839102a2 0x1340ab81950792 0x12ac00480bd000e) (w 0x2cc39783090e5a 0xc2c0bd8524809b 0x54613d857f0492 0x60c341884d12d9))) (q (q (w 0x26bc31f869d0456 0x13438780cf055a 0x1bc412e8151000e 0x15fc184872d024a) (w 0x2cc39783bd0d6a 0x170c2158862809b 0x15cc0ae887b09fa 0x160c13d89af0c7e)) (q (w 0x13439480b30e5e 0x87c45583fe824b 0x1c06781250de2 0x217439441258012) (w 0xf3a0abc125009a 0xf2c412842b09fa 0x55c0ae8195859a 0x283c378825d04f6)))) (q (q (q (w 0x24059872f024a 0x652092c04d0e52 0x1cbc13d863f019e 0x4d402687290166) (w 0xc542ce4157824a 0x14a4247819589da 0x10ac19d856700f2 0xf2c132839109fa)) (q (w 0x91413488690d1a 0x2410f80b30e5e 0x6760268729059a 0x215433489e502a5) (w 0x163c50e843d062a 0x2f405983c10ab6 0x1ca416681250012 0xf4425641a3809a))) (q (q (w 0x1d142a88391032a 0x2405e85010346 0x13439482cd024a 0x1cb403c8320817b) (w 0x12bc05e4079826a 0x24394816d043e 0x1340ce807901a2 0x4940ae81570de2)) (q (w 0x293a05ec0b30e5e 0x1d9c25a854f0a52 0xb340ce80d1017a 0x55c378821f02da) (w 0x49402687290012 0x36c4c540bd82ba 0x1cbc296807882af 0x293a03cc1250166))))) (q (q (q (q (w 0x22340928a2105ce 0x242a787cf0aae 0x2f416684b90aaa 0x1c52092c04d0e52) (w 0x494378858304f6 0x1d14434842b019e 0x21ec25c84fd0aaa 0xb3405e80b30e5e)) (q (w 0x1cb2026c04d0e52 0xa0a026c04d00f2 0x6c203cc17b064a 0x2ab45a140b383c2) (w 0x20cc2d887670efa 0x126205ec58d090e 0x20b2092c4f5029e 0x16a446e414f8b02))) (q (q (w 0x5dc1c5416d859a 0x42c28d419d8652 0xa0405841318262 0x2c608a810b0a36) (w 0x12a085c1150261 0x9ec1f4826d02ae 0x4d414c4115810e 0x6400a801a8263)) (q (w 0x19b401a800f801e 0xdcc007401587d2 0xca410a88e11042 0x6a00cc5150b8a) (w 0x3600b800d0026 0x11f41b9841b001d 0x4e1f483d50cda 0x98412e826d0539)))) (q (q (q (w 0x113c007401787d2 0xae4007403584c6 0xd20d1c447108e 0x4e1f480130cda) (w 0xd603780730035 0x13438d406f8456 0x2e41d281e683c3 0x7ee13484d683cf)) (q (w 0x8ce13487490d19 0x11b2130c281046d 0xa2e50b835911b2 0x42a14bc32b04c1) (w 0x1e343ed410b8b92 0xd40d6429d8052 0x29c43fa80a102ba 0x1ee4375814306e2))) (q (q (w 0x24ba050c135052a 0x24a0d6c157006a 0x6b45668295826a 0xa5c1f585a5000e) (w 0x42406f81de835b 0xbc402e8135020e 0x37e166870f06d2 0x1c3406f832b0e2d)) (q (w 0xa5c1f581ad0e26 0x6b610381c281bf 0x3409a85c9028e 0x3a06fc0df028f) (w 0x2a2a0eec4e303ba 0xa6214bc4130fd6 0x5ec54b41ad835a 0x1bca14cc27b010e))))))) (q (q (q (q (q (q (w 0xae620987cb1196 0x15fc26281770385 0xb8624583251052 0xa6406f800d0572) (w 0xa6437842e781be 0x1d1a14cc0df05ce 0xc0a173c29d06d2 0x162c26b844d039e)) (q (w 0xef40e082970f72 0x104c1b4829d043e 0xdbc5a382e6852f 0xa5a173c7c10086) (w 0x15fc25582e704d2 0xa5e20983bd01be 0xa5c09d82e10e69 0xa5e14c80df001a))) (q (q (w 0x1cb44a382e10e4d 0xa5e06f800d052e 0x4fe1248577027d 0xc9400389570e39) (w 0x4fc02b81d08533 0x21c0bd827b049e 0x237a09fc2490aee 0x37c566813f0532)) (q (w 0x4fe14b83fb0826 0x42406cc0d90069 0x1c14a4109820a 0x4fe2d28297027e) (w 0x11b42c5842b012d 0xd5c27284130b3a 0xca418488e10a8e 0x4fc10a85c70a2a)))) (q (q (q (w 0x64058409781be 0x37c04b805f0b92 0x82c0bb803e8033 0x6400440978652) (w 0x1b4079805a8033 0x54202dc2dd02fa 0x1b613d817b0646 0x4a401a81190201)) (q (w 0x248414080e301da 0x3b600c81350b4a 0x1baa079c2cf0565 0x2840f141198e96) (w 0xa7409a81190856 0x1b43768369073a 0x28600c800d01be 0x5f43fa81df1019))) (q (q (w 0x284386411982ba 0x6438b870f01da 0xca400688a28033 0x6619580188143) (w 0x74402780570165 0x5ec24583250506 0xa044148986809f 0x6406f800d0b92)) (q (w 0x20c10481f08033 0x15e29081770512 0x260a00cc0190011 0x932076c28503d2) (w 0x93c3c288c70a4e 0x27d42de413f81da 0x237413480cf058a 0x5462c08a9f141e))))) (q (q (q (q (w 0x8da0bec2d11289 0x24c20e8c5a504ea 0x9744d789df043a 0x74456681df81c2) (w 0x5f414e878a83a3 0x104c5a48007141e 0x1c0e882610e3e 0x984010417d8032)) (q (w 0xfea0bec17d000e 0x42c0bec17d04c2 0x21f2085c17d00be 0x9bc34a827501c6) (w 0x1bc400685a50572 0x8f400c810b0afe 0x9ec0f7417d8de2 0xb2c17841d181d2))) (q (q (w 0x742030c35b00c2 0x42c0be81e388ba 0x7062c881c082fb 0x11243c581f702e1) (w 0x5c657387c10fea 0x25942098b490382 0x1dcc10f83bd0b4a 0x188a0bec01902fa)) (q (w 0x7a65a485d5118a 0x4b415681d90d39 0x340be828101c6 0x117400c810b0afe) (w 0x1e2c0e7896a82fb 0x2b9c3e087f50892 0x87c3b981c113ca 0x16945a481e30df2)))) (q (q (q (w 0x104c1de810b0032 0x2c20bec17d0e5a 0x2c60be810b0b92 0x87c3b9896502e1) (w 0x2d240ef86ef0382 0x2c438d85a50826 0x2c402f8019000e 0x17e00480b111be)) (q (w 0x97413d81d1027d 0x248407489af0ae6 0x1bb402f800d0b4a 0x6343fa40b180be) (w 0x103c37587b906e2 0x42e1b488bd09fa 0x1a64071828110f9 0x24842c0800d04de))) (q (q (w 0x6402f87170b4a 0x4fc3e48710827f 0x24058801900be 0x15cc07681c28163) (w 0xb52076c25d135e 0x742a88393132e 0x205420383c70796 0xb4025401d819e)) (q (w 0x1bb405881de805b 0x10b40b9404b80be 0x42a09fc3691482 0x22ac49287110916) (w 0x42e3898369043e 0x87c4558a710dd5 0x28840c587b882e3 0x1c4c2bf810b02e2)))))) (q (q (q (q (q (w 0x1c3c025829d080a 0x17c38b80b10e1a 0x27aa025c0090032 0x1144161841d01f6) (w 0x1e9c1b686990502 0x13f429c83570e42 0x342e48281130e 0x3ee02f87170096)) (q (w 0x13b429982b505e5 0x11242e78aeb0c82 0x62c0c887c11442 0x1ea437587b9004e) (w 0x2b04376821f1156 0x7cc058870d0b4a 0x3ec2e481fd03ee 0x12c02f80190e2e))) (q (q (w 0x171c41f404b8012 0x275458d85a280bf 0x340a740b18826 0x12c29680070042) (w 0x1dcc01e878a81f7 0x2b9c3fa81971692 0x87c0e08b4912ca 0x2a01ec4130ee6)) (q (w 0x19f42ec861502aa 0x1fac2a985910cf2 0x2c620985a10162 0x164424a800b0891) (w 0x16844ea85a30aa6 0x28c123410b8826 0x42c05840a3844e 0x4bc239403d807a)))) (q (q (q (w 0x181c058c2eb00ce 0x7240cc82730c76 0x6e420989d50b46 0x1f4a01ec03d036e) (w 0x42e2d0859f082e 0x1f040e08b4915cd 0x87c4b2414f8826 0x53c0e7844882ab)) (q (w 0x104c48087730382 0x62e07089bc82fb 0x3ec02585a50495 0x1b6431f418d8b06) (w 0x81200ec0fb003a 0x171c12e801d0856 0x1c34389870f0096 0x54200ec0fb031a))) (q (q (w 0x16942e380091242 0x54602580fb0032 0x12c29685a50435 0x5b4386418d81f6) (w 0x1c4c00e86ed031a 0x3ec00c804b0b8e 0x11744c0804a803b 0x164388416d803a)) (q (w 0x64004800d0f92 0x3ec0b6804b003a 0x83c56080fb0dda 0x12c2e3800d003a) (w 0x1c341668232803b 0x171c0048151153e 0x3ec00e80190096 0x6607d87130dda))))) (q (q (q (q (w 0x12c00c800d0cbd 0xa044c34019803a 0x12c00c85150b8e 0x763b08019803a) (w 0x2baa025c649161d 0x6a02cc1b91216 0x8fc14740cb8196 0x17341b484730826)) (q (w 0x271207dc00d08c6 0x254421580e307be 0x25c45164151801a 0x54438b841308e6) (w 0x118c00e81350b9a 0x9e41914151801a 0x31c338416d82f6 0xb14029418d8182))) (q (q (w 0x14e02e803505e2 0xcb41de80af0e31 0x49a057c01d07de 0x2241c2820d022e) (w 0x2a0c063813d03da 0x4d40718707006a 0x2544044c42b08c6 0x3ea08bc00d003a)) (q (w 0xc742f981bf0ef2 0x2194031884315e2 0x2bc08b828f0e26 0x744a8847307de) (w 0x2542057c369065a 0x4461b483bd0222 0x15dc1f083510999 0x3a40bd81eb0f4a)))) (q (q (q (w 0x45e16c8585010e 0x44600e81110e31 0x141c2d6861d0c5d 0xb5c02088430c9e) (w 0xc6418a8ae3063a 0x139c256404186d2 0x1042c6893f0786 0x38c10f83e10712)) (q (w 0xfbc08884130dda 0x45c4a884730856 0x2bc255858505b2 0x1061b4832d077a) (w 0x226006801d0111 0x7b404280990279 0x3400e845b0e0e 0x2242388357145a))) (q (q (w 0x11cc0f386ea8113 0x21404c829e815f 0x2bc1ab8a2d00b6 0x10ac07183e1073e) (w 0x1d0c44f894d05f6 0xb642c2832d003a 0x9c400681170df2 0x227c04481170df2)) (q (w 0x7402087170e86 0x1060a8800f065a 0x1bb202dc27901ed 0x4040b680b70dd6) (w 0x1c1c09a803501f6 0x254421588bf01c6 0x1bac37c4089803a 0x4d4541837f00b6)))))))) (q (q (q (q (q (q (q (w 0x79c3838035001a 0x10d417d842b08e6 0xc4400e8743113e 0x1f4109809e8133) (w 0x2641ab8a2d00ea 0x1040448717121e 0x8d41fe80348083 0x3a03ec32902f6)) (q (w 0x274152808507da 0x1a9403a82171342 0xd5c1b5835908ca 0x21600e83bd1166) (w 0x11bc1b5835905f9 0x1c64042808988e2 0x216020852d003a 0x26604380e90201))) (q (q (w 0xd204ec7eb0751 0x27405b8a830e0e 0x22cc232842b026a 0x2be08f8100813b) (w 0x104296809d0111 0xeec05482288113 0x26c4e585ff0be6 0x20e42c6894905f6)) (q (w 0x10d4217808d0dda 0x4d407180ae813b 0x1a6403a8217013e 0x274238835706d6) (w 0x10602080850112 0x14c04c805b0319 0xec0c64053826a 0xd4541803b816e)))) (q (q (q (w 0xe6413481290226 0xef407180530df6 0x14e00e81350856 0x7140f985cd0fa1) (w 0x118c3a1813500a6 0x342348467003a 0x50c05b85d680b7 0xc7c02e81b51506)) (q (w 0x4ec19a873705e2 0x16c10a813500a6 0x14e00e846708d2 0x16e00e83d30e85) (w 0xf6c080807b1435 0xd64352803b00ea 0x104c236835706d6 0x74029813500b6))) (q (q (w 0x14e02084130ec6 0x17419481190665 0x141417887130e2e 0xb6c4a4877d1066) (w 0x4d420a840d04e2 0x1c64235846711e6 0x2343768763003a 0x7402987190082)) (q (w 0x3d412e82768083 0x2992029c4630b9a 0xb1421583e104ea 0x19c1b5881f08da) (w 0x7437d80e90b12 0x1624077867080b7 0x2dc145803a80f7 0x1a944b7807b00d6))))) (q (q (q (q (w 0x974074873d00b6 0x23b4209801d0df6 0x10437d80e904ba 0xee4b3800d003a) (w 0x23140aa8449029d 0x1dcc3a1836908be 0xf40a7405b803a 0x16c296815502fa)) (q (w 0x1fd201ec773077a 0x1d8c01e405b808a 0xee01d80410826 0xec376801d00a5) (w 0x28940ba403d801a 0x17ca029c00d0c66 0x289402989070c66 0x103420a858d06aa))) (q (q (w 0xad419b4053801a 0x19ec0a4890b0c92 0x2bac0b28ad70e16 0x10542c681b90442) (w 0x5740a0406b881a 0x1ee4b28193043a 0x23243e1890b0b3d 0x1ec052834503a6)) (q (w 0x1c642c686ed0082 0xad2042c01d0076 0x75c16b87c311ce 0x1914326883314f2) (w 0x247c03d86850c4e 0x1e1c4838465123a 0x14c035808504ae 0x14b42c68415081a)))) (q (q (q (w 0x1c6402083bd007a 0xf601d86ed003a 0x61a029c00d00f9 0xdec007407b81c6) (w 0xac15a407d86ea 0x44c10181208057 0xf82042c00d018a 0xb8a044c1270fda)) (q (w 0x2661f382a104da 0x2761f385cb0345 0x3a04fc00d03b5 0x832054c427083e) (w 0x340e140af801a 0x3be00683de818b 0x28da07ac00d0fa1 0x3427540f7801a))) (q (q (w 0x446006883a81f7 0x12208bc00d03fd 0x340184049801a 0x47e00681ac8063) (w 0x1b2093c00d107d 0x34076406d801a 0x17e006805e81db 0xd2006c00d0315)) (q (w 0x38c08385f10186 0x14e04380528253 0x38c1cf81130111 0x2a0c3ce80348113) (w 0x4ee2b6856b01c6 0x41c08280c10069 0x133c48980c48183 0x18c0cb41078916)))))) (q (q (q (q (q (w 0x9a41be406382c6 0x50618d85f2827b 0x10bc48e8367068d 0x47e077811e829f) (w 0x122c0bd83250989 0x6043a9821082a3 0x57614980c50a32 0x15fc2fb856f12e9)) (q (w 0x165428087ba82eb 0x4820bec53b0a72 0x44c1cd83b90066 0x48645080c48067) (w 0x40203fc13700fd 0x1bc0594137806a 0x161c194817b04aa 0x30c065406f810e))) (q (q (w 0x38407581368167 0x412061c0c9010e 0xd2065c34b0166 0x67c1da418781b6) (w 0x63603e83828317 0x2c420c8c0c90211 0x53c435419988ca 0x141421a85ae833f)) (q (w 0x5462c381508347 0x47a0d6c5530f9d 0xec38c41b58b9a 0x7dc57286e4836f) (w 0x2b5c273802a8373 0x193431384ad05ae 0x10bc21984130c8a 0x2544239891f123a)))) (q (q (q (w 0xae2c683691072 0x69e51281a71189 0x6fe1668aaf0ea1 0x5e41e481330f71) (w 0xa740b882e501a2 0x5e620684c68267 0x180c32b84ed0c49 0x2c3a0e1c6010cca)) (q (w 0x190c0e182f5058e 0x23c411241c38c06 0x147c322882f05a6 0x8c32a865102fa) (w 0x1a40b7402385e2 0xb440b484ba80d3 0x95c19c878682df 0x60c078417d814a))) (q (q (w 0x344529893e81e3 0x13b40a485a70726 0x163410f8abf0f72 0xeda068c3410f52) (w 0x2ac1e681b9148a 0x1c32055c58d0f9e 0x1c920c1c70f0082 0xec39241b98042)) (q (w 0x71600c87190e5e 0x726377801d0df5 0x1c4a0cec19d0189 0x10bc0fa41d18076) (w 0x20e447783770a1e 0xbe458041d98b1a 0x1bb20edc65307ea 0x6ec0cb41df8076))))) (q (q (q (q (w 0x1cba0f1c58d1192 0x8ea0f3c71b003a 0x207c17982db054e 0x3520f5c36b0b1a) (w 0xbcc3fa84b306c2 0xa400f80d705de 0x7343be401f8006 0x29c2ad84af0962)) (q (w 0x28e10f858d0146 0x28c05f8001003d 0x296c0de86270bd6 0x2b5c1bc82448003) (w 0x200fc21f04d6 0x1bac00f861f0bde 0x28e28487fa8003 0x1efa053c4870249))) (q (q (w 0x7aa05fc58d075e 0x1a040ec812f00ce 0x29ec30f86270c06 0x1f0a06ac14b15ae) (w 0x35e2c688c90376 0x1d5a035c06b1189 0x243430f87090c06 0x10cc4fc806b0fe2)) (q (w 0x189a092c00712f6 0x6ee003897b00d6 0x16403380630be5 0x2f2031c2a90342) (w 0x6ec031814b15ae 0x2b7c0e382a90ca2 0x17d2031c2cd000e 0x1c3e98b0f092e)))) (q (q (q (w 0x2f6314864b059a 0x105417680b105e1 0x189c30380bd06c2 0x5a443140b1859a) (w 0x2b5c20a819906e2 0xb340038a25118a 0x21ec4f9886282d3 0x19ec197804a8333)) (q (w 0xc5459a81651216 0xb3400388c515d6 0x2fc03381a08097 0xaa403180a70536) (w 0xb340038adf038e 0x1684288899c80c7 0x18a417a83150d0e 0x18c166804b017a))) (q (q (w 0x1c2c15787b48097 0x12e02584cb10ae 0x29e39b801d0e39 0x2f638880790dd9) (w 0x1c620b2c0191139 0x105449541a18032 0x56a0e3c25b0377 0x2bac204814309ca)) (q (w 0x5020adc8c515ae 0x2b6426588d70ff2 0x25cc56b817d014a 0x2962c6814b01ae) (w 0x99a06bc1ad12c9 0x1df41fc812f06be 0x189c48e846f08da 0x66a0a0c5d90c02))))))) (q (q (q (q (q (q (w 0x52e5708a0f120a 0x1220bec0ad00dd 0x4d407d4049826a 0xd42db801a81f7) (w 0x4d406080dd01ce 0x4e2e5801281bb 0x39e0f08723006e 0x27439d419b81f6)) (q (w 0xbb20cdc0e70336 0x1e1a0d6c2db0662 0xaac0d689cb0f5e 0xf940c188d3122e) (w 0x16344a4809b00f6 0x1ca402986f103ce 0x66c393872d026a 0x4d4121405381ce))) (q (q (w 0x9443928019022a 0x3ec03dc05303c2 0x39c45b873081cf 0x286c08240e780a6) (w 0x4d41f3809904da 0x2644a387188133 0x7402980e7014e 0x4d40c7409980f6)) (q (w 0x1d4428869c81cf 0x38c4e140fb80ba 0x39c38782ab01f6 0x1c9c09a816d0de2) (w 0x14c03d80990e52 0xdc2be804880a7 0x2b4452404980a6 0x54403c810f0a46)))) (q (q (q (w 0x1e6043858702f6 0x372027c087009d 0x126024807b87ce 0x1614245819d0e59) (w 0x12402981e10e52 0x78400e81b480a7 0x124029852d026a 0x14e009804c8093)) (q (w 0x13402980170df1 0x1bc0c381d4802f 0x1c5c566832902f6 0x12400383bd002e) (w 0x28ac06c8104802f 0xfa409a86eb016e 0x14e00b8049009a 0x265409884df035d))) (q (q (w 0xca409a82150b96 0x1c00b80530e2e 0x64200bc049009a 0x134029c3e9026a) (w 0x5ec44c40998092 0x5c04c88b8815b 0x6c200bc049000e 0x1bc01780db006a)) (q (w 0xca4043817b0142 0x1c02981a0805f 0x5e0248017009a 0x1be245832500f1) (w 0xcfc17f81350195 0x12402683e9002e 0x13e027806e80f3 0x5f2037c2ff0195))))) (q (q (q (q (w 0x2f40278151069a 0x3d2027c48d159a 0x26609a82150b96 0x2144079802915b5) (w 0x17403a83cd0482 0x6438c858d077a 0x5841dd40a1800e 0x2dc0508101019e)) (q (w 0x26438b86eb0312 0x26c0a98617000a 0x13c2c681351292 0xc9403c80190e32) (w 0x1c1de8017091a 0x1ba002c049009a 0x14c183401784da 0x1241de804d000a))) (q (q (w 0x13606186ee800b 0x13e11783710461 0x4d404983e501b9 0x17a430c847e80a7) (w 0x87c069804e80df 0x8bc01381f880f3 0x2312049c21f0462 0x24c53b8273082a)) (q (w 0x1e41dd87f503a6 0x8c4013806f0c6e 0x9e002821f045e 0x14e25583a100a6) (w 0xbe017832b0df5 0x2a40918033026d 0x15c04581750ac2 0x7c42bf80c912ea)))) (q (q (q (w 0x1484103817704fe 0x22d202bc3bd0ef2 0x81c02b86fb0b9a 0x14231802f018a) (w 0x14c3bc83a10956 0x1b40b68724805f 0xbe029802f0392 0xe84029c4330125)) (q (w 0x15e255802f000a 0xd0c0f8828d0a99 0x5dc1c38a8f069e 0xef406280970a32) (w 0x85419480570ef2 0xbc2d28463036a 0x15c3bc84ab000a 0x145c0c287d680af))) (q (q (w 0xcc20480a90f8e 0x2d42b685650aee 0x1d43b2839b0226 0x15c0178073006a) (w 0xce06482150652 0xe840198119007d 0xce10a8329026a 0x47a01fc3e50251)) (q (w 0x118c01985cd026a 0xbc2d284ab000a 0xce05686ee805f 0xfc02b802f0ef2) (w 0x594017c02f0ef2 0x23cc19e87c480af 0x1421989f900a6 0x1b62c6809b1292)))))) (q (q (q (q (q (w 0x30408480c70ec9 0xfac09a806d00df 0xbc255800508c6 0x6d2036c52d00ae) (w 0x1423181350032 0x104036802f0956 0x1b601784ab000a 0x4d403682911599)) (q (w 0x12ac00280570866 0x1b409a8033005e 0x12ac002802f0082 0x1e40d28a72805f) (w 0x9e1d080270d76 0x5e0f083e9002d 0x1a2013c0270529 0x2444c784b911aa))) (q (q (w 0x14ec480854f04ca 0x105441c819515d6 0x1f9401182f10636 0x1be40bc8369061e) (w 0xbc37a82cd0656 0x8c0a381e08047 0x30c01383a10df6 0x8c013804c8047)) (q (w 0x185c56f86248047 0xb3428482a907e6 0x10cc02986f50efa 0xe8400b8027805e) (w 0x5e06181350046 0x252452d83a10001 0xbc00b871f0046 0x9b43b280ca8003)))) (q (q (q (w 0x4d4000871b07d2 0x600b804d002e 0x2b3200bc007004d 0x222c00b8005071e) (w 0x16017800101be 0xbc00080df1115 0xbc41a8300802f 0x5c00280870002)) (q (w 0x401783008047 0x1c5c2e58158804f 0x5c00280870562 0x8c0f08007004e) (w 0x1d8c39240058002 0x4d403740178832 0x4002803707d6 0xe5c0648a088003))) (q (q (w 0x401f8040800b 0x3740004023826a 0xce09a89c2804f 0x1df447983810ec5) (w 0x3f409d80890856 0x38c3878033006a 0x252401383e707ca 0x87c09a802f02d6)) (q (w 0x9e00083bd0092 0x8c013807b03cd 0x1bc2013c001077a 0x4013802300f6) (w 0x52c000c001011a 0x744394402389fe 0x1f1c18887d2804f 0x116c22a81bb001e))))) (q (q (q (q (w 0x9a4135837d0c52 0x55454f87c915b2 0x38c2c6800114f6 0xce443812e805f) (w 0x1a0440e81d90546 0x189c30f855d0c0e 0xbc064806b126a 0x38c0008a7b02aa)) (q (w 0x264201ac3970742 0xc442be83b10fa6 0x115415f87271476 0x9ac1be844b08b6) (w 0x55454f87c904d2 0xe5c071800114f6 0x534394403f806a 0xd62968035007e))) (q (q (w 0x28a020c02f03a1 0xafc3be870f0622 0xdf4314842b0896 0x2a7c3e4826904d6) (w 0x38c0008a7b02aa 0x12404e87288093 0xd629680350082 0x1f4c58d80331071)) (q (w 0x181c33c81bb0f8e 0x1f2431385d90c52 0x74401d830d00d6 0xce0008a7b02aa) (w 0x42a020c4610001 0x1ca45538a9f04d6 0xf9c1f280330e1e 0x14b453d858d006a)))) (q (q (q (w 0x207201ac00102aa 0x71451d857d0192 0xdf4225845b08aa 0xf940e2404d877a) (w 0x9a4053804d07ce 0x283c54f87c9019e 0xef401a804d8e7a 0x12201ac001003a)) (q (w 0x8e011802f007e 0x40c40e886f0e51 0x1cc42be80c9000a 0xdf2002c00104fa) (w 0x1ca422586eb03f6 0x1cec00281d10e26 0xd41de80e30046 0xf941f38026800b))) (q (q (w 0xcc0a788268047 0x554314858d0432 0x453d8a9f04d6 0x13fc0b7811c804f) (w 0x9c387872d0f9a 0x9ac0aa80410c46 0xf9c1f28023153e 0x401a8a7b000a)) (q (w 0x400e83bd009a 0x77c04e86f0800b 0xa8c51784dc8047 0x13ec4c6881d001e) (w 0x40c49a805d0aba 0x9e1cb80e30192 0x1be4225813d1325 0x9c0ef80230de2))))))))) (q (q (q (q (q (q (q (w 0x1437a801d0df6 0x77c378402781c6 0x1401383e707ca 0x9e16c84dc800b) (w 0x2a400d808500ed 0x2624017c103019a 0x161400080e31356 0x141cb825f0166)) (q (w 0x20415a403387ca 0x76c0978003110e 0x181c340855b03b2 0x187c0de86450272) (w 0x1ac06a86230c4e 0x87c00284ab077a 0x16340aa803b14f6 0x400e8033036e))) (q (q (w 0x187c0dd88c48007 0xac09786030c12 0xda40d187110356 0x5542c680030f52) (w 0x740db803b14f6 0xcc00284ab0002 0xd620e809e8007 0xe344e5403b804e)) (q (w 0x176c09c806112ee 0x2e413582190c46 0x1c3c04e8716807f 0x135c19d86be8083) (w 0x1a72024c2570f0e 0x13602e80670582 0x9ac02684530459 0x5541de83110092)))) (q (q (q (w 0x743978a7b0e5a 0x9c007404d8002 0x15e07185851356 0x38c00780ef1389) (w 0x1f24393400f857e 0x1cb4026800f0692 0x1401980030082 0x172c01a400f8002)) (q (w 0x112c0138057088a 0x3e002800f07ce 0x1c3c01ac3e70075 0xfc02440418a5a) (w 0x10dc3b983530dd6 0xef43978a7b0b1a 0x55400780410956 0x400280330006))) (q (q (w 0x3c2968035003a 0x5340114003800a 0x324017400f8006 0xe5c4d5802704be) (w 0x161400081df07ca 0x760718003000a 0x1bc41f3800f0075 0xe0028003003a)) (q (w 0x71411c803d0ec5 0x1dec115802d07ca 0x29943c080e904ba 0xef4001858904f2) (w 0x1c9c0a182ba800b 0x8bc15f801b09ca 0x22240bf8abf0e16 0xf940e28005018a))))) (q (q (q (q (w 0x15941158781005a 0x1dec53289e1043a 0x1624074889904f2 0xef4000800304ba) (w 0x10844cc818c8007 0x4c14087a704c6 0x2002c5c90ee2 0xc5c179400f8446)) (q (w 0x6ec3e384f71636 0x20e4200401d88a6 0x19e400e8067025e 0x189c2ec86290c0e) (w 0xaa00ec00100d6 0x18a4303819f025e 0x7c51240238c4e 0x5543e4801c803f))) (q (q (w 0x8a013c00114f6 0x68c1b4871d0356 0x163400f80270f52 0x40aa83a114f6) (w 0x10c02740238006 0x772013c21f0776 0x56c15e82b70eca 0x6cc34d80270892)) (q (w 0x3240aa83a10afa 0xc00081b90e4a 0xa041b4845f0352 0xc01187250372) (w 0x105402c40238002 0x101c2248431118a 0x55403c80270126 0x71a013c0530002)))) (q (q (q (w 0x19c097883906ba 0x173c0e78601032e 0x28843e081490bbe 0x22ac013815f0016) (w 0x2005c001043e 0xe84011800b0f92 0xe8401180010266 0x4c01c87228017)) (q (w 0x8e001800b03c2 0x114c17983650c55 0xe44014806511ce 0xa1c2ad86eb02e2) (w 0x7c31186290272 0x7942c68a7b043e 0x1f2400fc00102aa 0x9e01180010742))) (q (q (w 0xa60aa81e501a1 0x8e01180270002 0x1d0a008c0110029 0x7841f48013000a) (w 0x5600180230016 0x6a013c0c90609 0x15ec35282bd12a6 0x3242be81b309b6)) (q (w 0x141f480010e6e 0x5413e802307d2 0x2c0f083e90002 0x10340b940058006) (w 0x49405f81930b42 0x25ec2c6800100c6 0x784005c433132e 0x163400180050dde)))))) (q (q (q (q (q (w 0x4e00286f90026 0x5a42ac89650161 0x1d1400ac86303ae 0x1bbc0008a9904b2) (w 0xc1ee86f503c2 0x1be437980130df6 0x155c4b24023800a 0x5a427e80b11426)) (q (w 0x6640df856702c6 0x1bd4011842b04ea 0x1bbc00086f307ba 0x1be400986fb0b8e) (w 0x3c001800503c2 0x1400186ef0742 0x8c1f480108047 0x1be400986fb0b8e))) (q (q (w 0x21d40154011800a 0x10cc56a81a3132e 0x5e406b858d12f6 0xc3c31240138002) (w 0x105409786030386 0xda4000896912a2 0xb2402a402382f2 0x77417f80af00e2)) (q (w 0x3e408b4027804e 0x20c095812d0236 0x8c2158027018a 0x1a5400986fb04ea) (w 0x4379857d0366 0x78400886ef0742 0x443d480050006 0x1cfc0c540278002)))) (q (q (q (w 0x69c05b8409056e 0x15f41f48a25118a 0x1e9c131807c8057 0xac05586fb0b92) (w 0x1bcc2be81b30d2a 0x4401383e904fa 0x400180050dde 0x4340288140800b)) (q (w 0x7a42fe87f5008a 0x29ec5a4862715ce 0x1c9420981c10ee6 0x7840aa80190e1a) (w 0x40018005159a 0x1c02987188023 0x640f08011004f 0xdc0018005159a))) (q (q (w 0x7a008c003000a 0x22745668011000e 0x1f2400280030032 0xc0028acd0002) (w 0x2b3402180fe8023 0x7e00180050e1a 0x1784573805b0fbd 0x2e43dc81450176)) (q (w 0x7c1358231016e 0x784008821f07d6 0x64392870d0ee6 0x140018001159a) (w 0x2b3400c81e1004e 0x1401b8003000a 0x4444e80290006 0x40028019159a))))) (q (q (q (q (w 0x78c00e40058006 0xc0dc80670536 0x3ac04a40118002 0x1234008869b01c2) (w 0x3241d0800504ba 0x29438e40118006 0x140dc82390022 0x1c32008c0010006)) (q (w 0x7840108011002e 0x12f435440118006 0x14b408885cd02ae 0xc002825d0192) (w 0x11c0ad880e802f 0xa8c259871d03ae 0x224449288bd032e 0x1a6c1008067110e))) (q (q (w 0x3241b480d7002e 0x78400282390002 0x48200bc0110006 0x5c00c801d8b9a) (w 0x4600280110a5a 0x1400884630049 0x163400540118006 0x2e00880050472)) (q (w 0x19c08386d105e1 0x400286a506d6 0x5e002805f0022 0xbc443389e70e75) (w 0x28b412e80e100ce 0x1400180170d46 0xc0f0800b0002 0x1d142ac8964802f)))) (q (q (q (w 0x7e00080110096 0x7c39e84cf02b9 0x1409380c50396 0x5454c401f8016) (w 0x4400087510e8a 0x1402f801e802b 0x15cc16f80f6803f 0x1a2c201818101ca)) (q (w 0x97413d848b018a 0x7c3a1873b0b06 0x14001800b002a 0x3840764015891a) (w 0x54215800c803f 0xc0f08005002e 0x15cc03f812c801b 0x1a944d7842b0b06))) (q (q (w 0x4c13c80e10046 0x123400380050366 0x5600080110afa 0x8c215801f0039) (w 0x5404780138026 0x14246800d0a5a 0x4400181e1000e 0x171c0078736801b)) (q (w 0x440038127002b 0x1ffc44c4017800a 0x5c39a86a300ce 0x4002800b04ba) (w 0x440038014802f 0x56002825d0222 0x2c00a800f0e69 0xc0f08007002e))))))) (q (q (q (w 0x65a005c011001a 0x224403384ed027e 0x8e434f889312aa 0x4008852d000a) (w 0xc0f080010f52 0x4c3d48000801f 0x2c296800f011e 0x7840038005001a)) (q (w 0x12001c0110006 0x1c4a001c0030062 0x1c64000806302ce 0xc002825d0032) (w 0x22e2005c011000e 0x6c08089e1150a 0x8ac0a180b709ca 0x2b5c5128aeb0aca))) (q (w 0x3c42c380ab04a6 0xac438980e104f2 0x6438c825d0016 0x8e400880070006) (w 0x48001000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h76 h78 h79 h94 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u93 := (R u96 (R u94 (R u78 Z1529 78) 94) 96)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506950 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1201,(R u101 Z2311 101),Z3469⟩,⟨(R u79 Z331 79),(R u96 (R u79 Z1589 79) 96),(R Z2486 u80 80),Z3820⟩,⟨(R (R u76 Z612 76) u80 80),(R u101 Z1891 101),Z2812,Z4086⟩,⟨Z980,(R Z2059 u100 100),(R u121 Z3037 121),Z980⟩⟩,⟨⟨(R u1 Z38 1),(R u57 Z1242 57),Z2366,Z3519⟩,⟨Z406,(R u101 (R u65 Z1704 65) 101),Z2589,Z3913⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1933 101),Z2850,Z4128⟩,⟨Z1023,Z2117,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z1023⟩⟩,⟨⟨(R u1 Z92 1),Z1358,Z2409,Z3632⟩,⟨(R u78 (R u76 Z486 76) 78),(R Z1761 u100 100),Z2639,(R Z4017 u90 90)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1983 u167 167),Z2893,Z4161⟩,⟨(R u85 Z1068 85),Z2183,Z3262,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 (R u76 Z1437 76) 96),Z2429,Z3697⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1814 u100 100),(R u101 (R u85 Z2745 85) 101),(R Z4042 u90 90)⟩,⟨Z942,(R u36 Z2022 36),(R u121 Z2932 121),Z942⟩,⟨(R u85 Z1157 85),Z2222,Z3328,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1214,Z2329,Z3475⟩,⟨(R u79 Z344 79),(R u79 Z1599 79),(R (R Z2511 u33 33) u53 53),Z3854⟩,⟨(R (R u76 Z617 76) u80 80),(R u101 Z1896 101),Z2823,Z4096⟩,⟨Z989,Z2064,(R u121 Z3041 121),Z989⟩⟩,⟨⟨(R u1 Z44 1),Z1256,(R Z2376 u126 126),Z3525⟩,⟨(R u1 Z417 1),(R u36 Z1725 36),Z2593,(R Z3983 u90 90)⟩,⟨(R (R u79 Z773 79) u80 80),(R u101 Z1938 101),Z2856,Z4134⟩,⟨Z1031,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3226,Z1031⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2414,Z3639⟩,⟨(R u78 (R u76 Z498 76) 78),(R u36 Z1771 36),Z2644,Z4024⟩,⟨Z897,(R u101 Z1988 101),Z2908,Z897⟩,⟨(R u21 Z1083 21),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u96 Z3300 96),(R u21 Z1083 21)⟩⟩,⟨⟨(R Z162 u12 12),Z1553,Z2444,Z3752⟩,⟨(R u76 Z548 76),(R u36 Z1825 36),Z2765,(R Z4049 u90 90)⟩,⟨Z946,(R u36 Z2028 36),(R u121 Z2936 121),Z946⟩,⟨(R u85 Z1168 85),(R u76 Z2262 76),Z3415,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1218,Z2340,Z3493⟩,⟨Z370,(R u96 (R u94 Z1643 94) 96),Z2548,Z3900⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1905,(R Z2830 u53 53),Z4116⟩,⟨Z1001,(R u57 Z2076 57),(R u62 (R u57 Z3112 57) 62),Z1001⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2387,Z3551⟩,⟨(R u65 Z437 65),Z1729,Z2610,Z3996⟩,⟨(R (R (R (R Z800 u12 12) u14 14) u15 15) u32 32),(R u37 Z1960 37),Z2863,Z4141⟩,⟨Z1039,Z2164,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1039⟩⟩,⟨⟨(R u65 Z126 65),Z1389,(R u79 Z2418 79),Z3661⟩,⟨Z528,(R u36 Z1775 36),Z2677,Z4029⟩,⟨Z903,(R u101 Z1998 101),(R u57 Z2924 57),Z903⟩,⟨(R u21 Z1133 21),Z2205,Z3318,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1576 u15 15) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3767⟩,⟨(R u79 Z555 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2769,Z4056⟩,⟨Z959,Z2035,(R u121 Z2940 121),Z959⟩,⟨Z1180,(R u37 Z2281 37),Z3427,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1228 96),(R Z2351 u14 14),Z3501⟩,⟨(R Z401 u80 80),(R u96 (R Z1657 u80 80) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3907⟩,⟨(R u94 (R u78 Z703 78) 94),(R u37 Z1910 37),Z2839,Z4123⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u121 Z2096 121),(R (R Z3155 u93 93) u126 126),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z87,Z1341,Z2399,Z3610⟩,⟨Z469,Z1756,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4004⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1971 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4149⟩,⟨(R u21 Z1046 21),Z2168,Z3258,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1393,Z2425,Z3668⟩,⟨(R u79 (R u76 Z539 76) 79),Z1808,(R (R Z2698 u100 100) u124 124),(R Z4037 u90 90)⟩,⟨(R (R Z930 u86 86) u90 90),(R u36 Z2016 36),(R u57 Z2928 57),(R (R Z930 u86 86) u90 90)⟩,⟨(R u21 Z1143 21),Z2218,Z3323,(R u21 Z1143 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u96 (R u79 Z1585 79) 96),Z2475,Z3810⟩,⟨(R u76 Z600 76),(R u37 Z1879 37),Z2791,Z4061⟩,⟨Z970,Z2051,(R u121 Z2944 121),Z970⟩,⟨Z1192,(R Z2299 u173 173),Z3443,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1203 u32 32),(R u101 Z2316 101),Z3470⟩,⟨(R u79 Z334 79),(R u79 Z1596 79),(R Z2487 u80 80),Z3823⟩,⟨(R (R u76 Z613 76) u80 80),(R u101 Z1892 101),Z2813,Z4088⟩,⟨Z982,(R Z2060 u100 100),(R u121 Z3038 121),Z982⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R u78 Z2368 78),Z3521⟩,⟨(R u1 Z408 1),Z1712,Z2590,Z3914⟩,⟨(R u79 Z768 79),(R u101 Z1934 101),Z2851,Z4129⟩,⟨Z1025,Z2124,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z1025⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2411,Z3633⟩,⟨(R u76 Z489 76),(R Z1762 u100 100),Z2641,Z4018⟩,⟨Z883,(R u101 Z1985 101),Z2895,Z4164⟩,⟨(R (R (R u85 (R Z1075 u69 69) 85) u86 86) u93 93),Z2188,Z3263,(R (R (R u85 (R Z1075 u69 69) 85) u86 86) u93 93)⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1458 21),Z2435,Z3701⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1815 u100 100),(R u101 (R u85 Z2746 85) 101),(R Z4043 u90 90)⟩,⟨Z943,(R u36 Z2023 36),(R u121 Z2933 121),Z943⟩,⟨(R u85 Z1159 85),Z2250,Z3352,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1215,Z2330,Z3488⟩,⟨(R u79 Z346 79),(R u96 (R u94 Z1634 94) 96),(R u121 Z2516 121),Z3866⟩,⟨Z618,(R u101 Z1898 101),Z2824,Z4102⟩,⟨Z990,(R u57 Z2067 57),Z3105,Z990⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1277 121),Z2382,Z3545⟩,⟨(R u1 Z420 1),(R u36 Z1726 36),Z2594,(R Z3984 u90 90)⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1939 101),Z2858,Z4136⟩,⟨Z1035,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3227,Z1035⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1367 u59 59) u155 155),(R u79 Z2415 79),Z3641⟩,⟨(R u76 Z500 76),(R u36 Z1772 36),Z2645,Z4025⟩,⟨Z898,(R u101 Z1995 101),Z2909,Z898⟩,⟨Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u96 Z3310 96),Z1129⟩⟩,⟨⟨(R u76 Z172 76),Z1566,Z2450,Z3756⟩,⟨(R u79 Z550 79),(R u36 Z1831 36),Z2766,Z4052⟩,⟨Z954,(R u36 Z2029 36),(R u121 Z2937 121),Z954⟩,⟨(R u85 Z1169 85),(R (R Z2270 u100 100) u124 124),Z3417,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1225 96),(R u62 Z2341 62),Z3495⟩,⟨(R Z375 u136 136),(R u96 (R u94 Z1645 94) 96),Z2551,(R Z3901 u90 90)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1906 37),(R Z2832 u53 53),Z4117⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u57 Z2080 57),(R u57 Z3117 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2388,Z3553⟩,⟨(R u65 Z441 65),Z1732,Z2613,Z3998⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1961 37),Z2875,Z4143⟩,⟨Z1040,Z2165,(R (R (R Z3234 u59 59) u64 64) u191 191),Z1040⟩⟩,⟨⟨(R u65 Z127 65),Z1390,Z2420,Z3663⟩,⟨Z532,Z1782,Z2680,Z4030⟩,⟨Z906,(R u101 Z2000 101),(R u57 Z2925 57),Z906⟩,⟨(R u21 Z1140 21),Z2213,Z3319,(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1577 u15 15) u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3769⟩,⟨(R u79 Z556 79),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u62 Z2770 62),Z4057⟩,⟨Z962,Z2045,(R u121 Z2941 121),Z962⟩,⟨Z1182,(R u37 Z2284 37),Z3428,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1231 u86 86),Z2356,Z3505⟩,⟨(R Z403 u80 80),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3908⟩,⟨(R u94 (R u78 Z705 78) 94),(R u37 Z1911 37),Z2840,Z4124⟩,⟨Z1016,(R u121 Z2100 121),(R u62 Z3166 62),Z1016⟩⟩,⟨⟨Z88,Z1352,(R Z2404 u15 15),Z3611⟩,⟨Z479,Z1757,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4008⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1972 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4150⟩,⟨(R u21 Z1050 21),Z2169,Z3259,(R u21 Z1050 21)⟩⟩,⟨⟨Z139,(R u96 Z1425 96),(R u79 Z2426 79),Z3670⟩,⟨(R u76 Z541 76),Z1809,(R (R Z2699 u100 100) u124 124),(R Z4039 u90 90)⟩,⟨(R (R Z934 u86 86) u90 90),(R u36 Z2017 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z934 u86 86) u90 90)⟩,⟨(R u21 Z1144 21),Z2219,Z3325,(R u21 Z1144 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 Z1586 96),(R Z2483 u80 80),Z3816⟩,⟨(R u76 Z601 76),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2803 u86 86) u126 126),Z4064⟩,⟨Z971,Z2052,(R u121 Z2945 121),Z971⟩,⟨Z1194,(R u101 Z2304 101),Z3446,Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1206 u32 32),(R u101 Z2322 101),Z3471⟩,⟨(R u79 Z335 79),Z1597,Z2488,Z3824⟩,⟨(R (R u76 Z614 76) u80 80),(R u101 Z1894 101),Z2814,Z4090⟩,⟨Z983,(R Z2062 u100 100),(R u121 Z3039 121),Z983⟩⟩,⟨⟨(R u1 Z40 1),(R u57 Z1248 57),(R u78 Z2370 78),Z3522⟩,⟨(R u1 Z414 1),(R u36 Z1723 36),Z2591,Z3917⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1936 101),Z2854,Z4132⟩,⟨Z1028,Z2135,Z3211,Z1028⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3635⟩,⟨(R u78 Z492 78),Z1765,Z2642,Z4021⟩,⟨Z894,(R u101 Z1986 101),Z2896,Z894⟩,⟨(R u21 Z1077 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3298,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1462 21),Z2437,Z3703⟩,⟨(R u76 Z546 76),(R u36 Z1819 36),Z2753,(R Z4045 u90 90)⟩,⟨Z944,(R u36 Z2024 36),(R u121 Z2934 121),Z944⟩,⟨(R u85 Z1166 85),(R u76 Z2253 76),Z3376,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1216 96),(R u62 Z2332 62),Z3489⟩,⟨(R Z349 u69 69),(R u96 (R u94 Z1636 94) 96),Z2541,Z3868⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1901 101),Z2826,Z4114⟩,⟨Z992,(R u57 Z2070 57),(R u62 (R u57 Z3106 57) 62),Z992⟩⟩,⟨⟨(R u65 Z63 65),Z1296,Z2383,Z3546⟩,⟨(R u1 Z421 1),(R u36 Z1727 36),Z2606,Z3986⟩,⟨(R (R u79 Z775 79) u80 80),Z1958,Z2859,Z4137⟩,⟨Z1036,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3231,Z1036⟩⟩,⟨⟨(R u65 Z117 65),Z1381,Z2416,Z3645⟩,⟨(R u78 Z503 78),(R u36 Z1773 36),Z2646,Z4026⟩,⟨Z899,(R u101 Z1996 101),Z2910,Z899⟩,⟨(R u21 Z1130 21),Z2201,(R (R Z3311 u124 124) u126 126),(R u21 Z1130 21)⟩⟩,⟨⟨Z173,Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨(R u79 Z551 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u62 Z2767 62),Z4054⟩,⟨Z956,(R u36 Z2030 36),(R u121 Z2938 121),Z956⟩,⟨(R u85 Z1170 85),Z2276,Z3420,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1226 96),(R u62 Z2343 62),Z3496⟩,⟨Z386,(R u96 (R u94 Z1647 94) 96),Z2560,Z3902⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1907 37),Z2837,Z4119⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2086 u33 33),(R u57 Z3118 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2390,Z3608⟩,⟨Z455,(R Z1737 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4000⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1969 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4144⟩,⟨Z1041,Z2166,(R (R (R Z3236 u59 59) u64 64) u191 191),Z1041⟩⟩,⟨⟨(R u65 Z128 65),Z1391,(R u79 Z2421 79),Z3665⟩,⟨(R (R Z533 u12 12) u15 15),Z1785,Z2686,Z4033⟩,⟨Z908,Z2009,(R u57 Z2926 57),Z908⟩,⟨(R u21 Z1141 21),Z2214,Z3321,(R u21 Z1141 21)⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1578 u15 15) u32 32),Z2462,Z3773⟩,⟨(R u79 Z557 79),(R u37 Z1873 37),(R u62 Z2771 62),Z4058⟩,⟨Z967,Z2046,(R u121 Z2942 121),Z967⟩,⟨Z1188,(R u37 Z2287 37),Z3430,Z1188⟩⟩⟩,⟨⟨⟨Z35,Z1235,(R u78 Z2359 78),Z3506⟩,⟨(R Z404 u80 80),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3909⟩,⟨(R u78 Z706 78),(R u37 Z1913 37),Z2841,Z4125⟩,⟨Z1018,(R u121 Z2102 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1018⟩⟩,⟨⟨(R u1 Z90 1),Z1353,(R Z2406 u15 15),Z3612⟩,⟨(R (R Z480 u12 12) u14 14),Z1758,Z2626,Z4010⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1973 37),Z2886,Z4153⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2170,Z3260,(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨Z141,(R u96 (R u76 Z1426 76) 96),(R u79 Z2427 79),Z3689⟩,⟨(R u76 Z542 76),Z1811,(R u101 (R u85 Z2736 85) 101),(R Z4040 u90 90)⟩,⟨Z936,Z2019,(R u121 Z2930 121),Z936⟩,⟨(R Z1154 u151 151),Z2220,Z3326,(R Z1154 u151 151)⟩⟩,⟨⟨(R u78 Z288 78),(R u96 (R u79 Z1587 79) 96),(R Z2484 u80 80),Z3817⟩,⟨(R u76 Z606 76),(R u101 Z1889 101),Z2806,Z4082⟩,⟨Z972,Z2053,(R u121 Z2980 121),Z972⟩,⟨Z1195,(R u101 Z2307 101),Z3447,Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u96 Z1213 96),Z2325,Z3473⟩,⟨(R u79 Z343 79),(R u79 Z1598 79),(R u57 Z2490 57),Z3825⟩,⟨(R (R u76 Z616 76) u80 80),(R u101 Z1895 101),Z2815,Z4094⟩,⟨Z985,(R Z2063 u100 100),(R u121 Z3040 121),Z985⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1251 57),(R u78 Z2373 78),Z3524⟩,⟨(R u1 Z415 1),(R u36 Z1724 36),Z2592,Z3982⟩,⟨(R (R u79 Z772 79) u80 80),(R u101 Z1937 101),Z2855,Z4133⟩,⟨Z1030,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3225,Z1030⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2413,Z3637⟩,⟨(R u78 (R u76 Z496 76) 78),(R u36 Z1770 36),Z2643,Z4023⟩,⟨Z896,(R u101 Z1987 101),Z2907,Z896⟩,⟨(R u21 Z1080 21),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u96 Z3299 96),(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1470 u30 30) u157 157),Z2439,Z3742⟩,⟨(R u76 Z547 76),(R u36 Z1822 36),(R u62 Z2764 62),(R Z4046 u90 90)⟩,⟨Z945,Z2025,(R u121 Z2935 121),Z945⟩,⟨(R u85 Z1167 85),(R u76 Z2256 76),Z3412,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1217 96),(R u62 Z2335 62),Z3491⟩,⟨Z353,(R u96 Z1639 96),Z2547,Z3899⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R Z1904 u69 69) 101),(R Z2829 u53 53),Z4115⟩,⟨Z995,(R u57 Z2074 57),(R u62 (R u57 Z3111 57) 62),Z995⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2385,Z3548⟩,⟨(R Z429 u137 137),(R u36 Z1728 36),Z2607,Z3992⟩,⟨(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32),(R u37 Z1959 37),Z2862,Z4140⟩,⟨Z1037,Z2154,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1037⟩⟩,⟨⟨(R u65 Z118 65),Z1388,(R u79 Z2417 79),Z3651⟩,⟨Z512,(R u36 Z1774 36),Z2674,Z4027⟩,⟨Z901,(R u101 Z1997 101),(R u57 Z2923 57),Z901⟩,⟨(R u21 Z1131 21),Z2204,Z3317,(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 Z175 76),(R (R Z1574 u15 15) u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3765⟩,⟨Z554,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u62 Z2768 62),Z4055⟩,⟨Z957,Z2031,(R u121 Z2939 121),Z957⟩,⟨(R u85 Z1171 85),(R u37 Z2278 37),Z3424,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,(R u62 Z2346 62),Z3500⟩,⟨(R Z400 u80 80),(R u96 Z1650 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u78 Z702 78),(R u37 Z1908 37),Z2838,Z4120⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u121 Z2093 121),(R u121 Z3143 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2394,Z3609⟩,⟨Z459,Z1755,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4002⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1970 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4147⟩,⟨(R u21 Z1044 21),Z2167,Z3240,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1392,(R u79 Z2424 79),Z3666⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1791 u33 33),(R (R Z2697 u100 100) u124 124),(R Z4034 u90 90)⟩,⟨Z925,Z2011,(R u57 Z2927 57),Z925⟩,⟨(R u21 Z1142 21),Z2217,Z3322,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z190 u100 100),(R u96 Z1584 96),Z2472,Z3774⟩,⟨Z558,(R u37 Z1875 37),(R Z2776 u53 53),Z4060⟩,⟨Z969,Z2047,(R u121 Z2943 121),Z969⟩,⟨Z1189,(R u37 Z2290 37),Z3441,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1239 57),(R u78 Z2362 78),Z3517⟩,⟨(R Z405 u80 80),(R u101 (R u65 Z1703 65) 101),Z2588,Z3910⟩,⟨(R u94 (R u78 Z714 78) 94),(R u101 Z1932 101),Z2849,Z4126⟩,⟨Z1021,(R u121 Z2106 121),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z1021⟩⟩,⟨⟨(R u1 Z91 1),Z1355,(R Z2408 u15 15),Z3613⟩,⟨(R (R Z481 u12 12) u14 14),(R Z1760 u100 100),Z2629,Z4016⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1974 37),Z2888,Z4155⟩,⟨(R u85 Z1065 85),Z2181,Z3261,(R u85 Z1065 85)⟩⟩,⟨⟨(R u36 Z148 36),(R u76 Z1428 76),(R u79 Z2428 79),Z3690⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1813 u100 100),(R u101 (R u85 Z2742 85) 101),(R Z4041 u90 90)⟩,⟨Z941,Z2020,(R u121 Z2931 121),Z941⟩,⟨(R u85 Z1156 85),Z2221,Z3327,(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u96 Z1588 96),(R Z2485 u80 80),Z3818⟩,⟨(R u76 Z611 76),(R u101 Z1890 101),Z2811,Z4084⟩,⟨Z979,(R Z2058 u100 100),(R u121 Z3036 121),Z979⟩,⟨Z1198,(R u101 Z2310 101),Z3449,Z1198⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2610296 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226767) (lf 14967070875) (lf 3309887)) (node (lf 13758734477) (lf 12550824091) (lf 141302345490649) (lf 138549740404776)) (node (lf 972865490711117960) (lf 5436399685) (lf 131407076245678) (lf 972865490711117960)) (node (lf 1324114368627269638) (lf 123159329734800) (lf 141304358887647) (lf 1324114368627269638))) (node (node (lf 11074084997) (lf 1466419) (lf 15101305051) (lf 3178845)) (node (lf 1812127763) (lf 16980091061) (lf 129757943185604) (lf 139652204838996)) (node (lf 12684894357) (lf 1679437) (lf 2039929) (lf 12684894357)) (node (lf 468400752277372936) (lf 50583239802900) (lf 141304291885280) (lf 468400752277372936))) (node (node (lf 11208351879) (lf 32988905898004) (lf 69825498701915) (lf 3309933)) (node (lf 10182981059645083369476) (lf 4228259873) (lf 1071984270166999238) (lf 2031736)) (node (lf 6509830169) (lf 1695823) (lf 16980598971) (lf 6509830169)) (node (lf 1417261) (lf 47834259308566) (lf 3277077) (lf 1417261))) (node (node (lf 84122371432583) (lf 12752142502) (lf 17114603743) (lf 139647641436176)) (node (lf 117110136283269) (lf 116561924366468) (lf 200118431744044) (lf 117110136283269)) (node (lf 1315075283132653572) (lf 16040714439) (lf 141304224653501) (lf 1315075283132653572)) (node (lf 15906218125) (lf 136903762043033) (lf 3162407) (lf 15906218125)))) (node (node (node (lf 1106053) (lf 1450033) (lf 1810525) (lf 3293509)) (node (lf 11745222791) (lf 4094124085) (lf 141302345441489) (lf 123157382692916)) (node (lf 155037179535378) (lf 57179973926980) (lf 1007667) (lf 155037179535378)) (node (lf 15503532199) (lf 5704933395) (lf 140204578824383) (lf 15503532199))) (node (node (lf 13221601413) (lf 1482931) (lf 123709890928845) (lf 3293533)) (node (lf 14161240211) (lf 8523341883) (lf 129757942939812) (lf 136353804124246)) (node (lf 990895282853150860) (lf 6241755205) (lf 140754200363192) (lf 990895282853150860)) (node (lf 6789194545579406164104) (lf 119311307530437) (lf 3187075) (lf 6789194545579406164104))) (node (node (lf 1122313) (lf 846777897163571348) (lf 69825364451415) (lf 3342703)) (node (lf 12147925139) (lf 4161241120) (lf 1071983720075411622) (lf 139654620758136)) (node (lf 1319057) (lf 6375989319) (lf 2072701) (lf 1319057)) (node (lf 4094009381) (lf 122610110881991) (lf 3277079) (lf 4094009381))) (node (node (lf 92918464454789) (lf 12416524441) (lf 140202699579599) (lf 117657945423896)) (node (lf 1252013892092182534) (lf 6912925767) (lf 139104127393965) (lf 1252013892092182534)) (node (lf 12148088997) (lf 8781650092566125265038) (lf 1153060609606779068) (lf 12148088997)) (node (lf 4228259887) (lf 136904298930329) (lf 3326247) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 3288702993) (lf 53332555767885) (lf 3195211)) (node (lf 6493974569610265067656) (lf 8389107765) (lf 9445746397716005126304) (lf 138550545711156)) (node (lf 10805797013) (lf 647245) (lf 67076786634802) (lf 10805797013)) (node (lf 15503515783) (lf 14698586323) (lf 1153061709118423230) (lf 15503515783))) (node (node (lf 1105927) (lf 12550824083) (lf 15101305037) (lf 3342687)) (node (lf 46730922074131) (lf 17114325179) (lf 495453140528414758) (lf 1835104)) (node (lf 104464343318670) (lf 14832771277) (lf 8523849851) (lf 104464343318670)) (node (lf 8560118009301034107016) (lf 972894631594852500) (lf 3252619) (lf 8560118009301034107016))) (node (node (lf 2751537159) (lf 12819308723) (lf 123710025195735) (lf 3309947)) (node (lf 12147957909) (lf 5704884293) (lf 7047274537) (lf 12147957909)) (node (lf 15100813457) (lf 6375989263) (lf 68727664771132) (lf 15100813457)) (node (lf 12685025453) (lf 118761685926086) (lf 3293473) (lf 12685025453))) (node (node (lf 756688309946753158) (lf 1116994424494424216) (lf 9371954918371161194702) (lf 136349643374616)) (node (lf 13745439023113) (lf 56630687883271) (lf 69826438291503) (lf 13745439023113)) (node (lf 12148056197) (lf 53331750395921) (lf 69826438225983) (lf 12148056197)) (node (lf 7449600047) (lf 1117015867454570648) (lf 3260715) (lf 7449600047)))) (node (node (node (lf 4630683653) (lf 97318390276241) (lf 12839366271999406669900) (lf 3342667)) (node (lf 7674638256168252850312) (lf 139100906021045) (lf 15906709701) (lf 126458065109076)) (node (lf 14832328853) (lf 1695949) (lf 1859795) (lf 14832328853)) (node (lf 26940786663433) (lf 981902380739747986) (lf 141304359002337) (lf 26940786663433))) (node (node (lf 4764917767) (lf 33538661720085) (lf 16980353237) (lf 3342691)) (node (lf 46732801155093) (lf 2089151) (lf 131407277777063) (lf 1884262)) (node (lf 122058542629006) (lf 13758931085) (lf 8523833403) (lf 122058542629006)) (node (lf 1433773) (lf 52232641470535) (lf 3326211) (lf 1433773))) (node (node (lf 22541666230281) (lf 104465954128038) (lf 140202833862871) (lf 123154966773776)) (node (lf 117110136316053) (lf 14295867589) (lf 136904835915945) (lf 117110136316053)) (node (lf 1351717) (lf 14966989007) (lf 141304224768189) (lf 1351717)) (node (lf 11611185293) (lf 136903762043093) (lf 3227941) (lf 11611185293))) (node (node (lf 112709673787525) (lf 4501284810151336230938) (lf 53332622934096) (lf 123156577386536)) (node (lf 17593863929864) (lf 127007486173319) (lf 140203773452463) (lf 17593863929864)) (node (lf 56628003282983) (lf 123709085556881) (lf 69826371108926) (lf 56628003282983)) (node (lf 16040468655) (lf 8255152219) (lf 3277107) (lf 16040468655))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 14698569883) (lf 3350935)) (node (lf 9731956871) (lf 16845856923) (lf 141302345490641) (lf 139649252048936)) (node (lf 972878685320454292) (lf 4765294601) (lf 139654017433774) (lf 972878685320454292)) (node (lf 11745435815) (lf 1728595) (lf 141304358887615) (lf 11745435815))) (node (node (lf 13221568645) (lf 3959857203) (lf 139103053766869) (lf 3195229)) (node (lf 3422740499) (lf 16980091053) (lf 129757943185572) (lf 123159664394326)) (node (lf 990879889287708812) (lf 5436448837) (lf 141303956185273) (lf 990879889287708812)) (node (lf 468400752277356552) (lf 46734747664404) (lf 141304291852512) (lf 468400752277356552))) (node (node (lf 13355835527) (lf 103916265447589) (lf 53332690001999) (lf 3342701)) (node (lf 10268876947) (lf 4094042145) (lf 1071984270166999206) (lf 2064508)) (node (lf 6509830161) (lf 5436465223) (lf 17114816731) (lf 6509830161)) (node (lf 3288703013) (lf 51682885550102) (lf 3326229) (lf 3288703013))) (node (node (lf 92918464454791) (lf 12416622761) (lf 140202699612375) (lf 92369177608216)) (node (lf 7822230218758660702340) (lf 1630279) (lf 16980484301) (lf 7822230218758660702340)) (node (lf 1315079681447600132) (lf 13893165199) (lf 139104127525053) (lf 1315079681447600132)) (node (lf 8707709976289488437388) (lf 136904298930389) (lf 3211559) (lf 8707709976289488437388)))) (node (node (node (lf 1204357) (lf 3288719401) (lf 53332555817045) (lf 3342661)) (node (lf 13892706439) (lf 8389107771) (lf 141302345441441) (lf 126455917625396)) (node (lf 1269907) (lf 57179302821896) (lf 811091) (lf 1269907)) (node (lf 127004935774343) (lf 6107619411) (lf 140203773386943) (lf 127004935774343))) (node (node (lf 11074183301) (lf 12148170899) (lf 139103322218709) (lf 3342685)) (node (lf 945853788618653843) (lf 8523341871) (lf 1892455) (lf 138552827412566)) (node (lf 14966595727) (lf 7315497029) (lf 140754200232120) (lf 14966595727)) (node (lf 8560081976655523119240) (lf 117112149942421) (lf 3195139) (lf 8560081976655523119240))) (node (node (lf 13745036271623) (lf 828761849185206420) (lf 69825364418639) (lf 3252619)) (node (lf 14295408787) (lf 4161142816) (lf 1908841) (lf 139654889193596)) (node (lf 1843361) (lf 7449731143) (lf 68727731888189) (lf 1843361)) (node (lf 7315234853) (lf 122609976631495) (lf 3293463) (lf 7315234853))) (node (node (lf 92919001325701) (lf 16711622825) (lf 14967038159) (lf 123155503644696)) (node (lf 1252047976952643590) (lf 5839052807) (lf 138554371571884) (lf 1252047976952643590)) (node (lf 11342749829) (lf 1712209) (lf 1139548160517701820) (lf 11342749829)) (node (lf 7449485359) (lf 1117015867454570708) (lf 3162411) (lf 7449485359)))) (node (node (node (lf 2483101701) (lf 3288670225) (lf 68725987057749) (lf 3244363)) (node (lf 7674566190327676371080) (lf 8389107757) (lf 9445746396616225063072) (lf 139650057355316)) (node (lf 12684894363) (lf 745549) (lf 2056419) (lf 12684894363)) (node (lf 1035923583082487942) (lf 14295916691) (lf 1153061708313116862) (lf 1035923583082487942))) (node (node (lf 1543577607) (lf 1482805) (lf 16980386013) (lf 3162467)) (node (lf 46732801122323) (lf 17114325179) (lf 468430992672604198) (lf 136354475212896)) (node (lf 122056529363086) (lf 15906513101) (lf 8389615707) (lf 122056529363086)) (node (lf 385069) (lf 990909030104334484) (lf 3260675) (lf 385069))) (node (node (lf 22541666164741) (lf 12416606375) (lf 140202833862875) (lf 83572547584016)) (node (lf 14295441557) (lf 5167947781) (lf 8121032745) (lf 14295441557)) (node (lf 10805780625) (lf 7449731087) (lf 68726725247036) (lf 10805780625)) (node (lf 11879686285) (lf 122060287959238) (lf 3326241) (lf 11879686285))) (node (node (lf 756688309946753156) (lf 4228358203) (lf 1843297) (lf 138548666662936)) (node (lf 17593863946260) (lf 12027736550504854511622) (lf 1648378493358686254) (lf 17593863946260)) (node (lf 810742502202318980) (lf 6510223377) (lf 69827176546398) (lf 810742502202318980)) (node (lf 4058562945784431820814) (lf 1117015867454554264) (lf 3309867) (lf 4058562945784431820814)))) (node (node (node (lf 4630814725) (lf 97318457409704) (lf 12839492374438441861196) (lf 3178833)) (node (lf 7674638256168252833928) (lf 16980091067) (lf 15906709669) (lf 1736788)) (node (lf 12684845197) (lf 1794253) (lf 1859763) (lf 12684845197)) (node (lf 216195324652584968) (lf 1744981) (lf 141304358969569) (lf 216195324652584968))) (node (node (lf 4765048839) (lf 32988906012708) (lf 16980353229) (lf 3178861)) (node (lf 46732801122309) (lf 17114325167) (lf 128108608413863) (lf 136354877866086)) (node (lf 1318945) (lf 15906611405) (lf 13946306041455445753914) (lf 1318945)) (node (lf 1532077) (lf 52232641372183) (lf 3350935) (lf 1532077))) (node (node (lf 1677860873) (lf 12752191666) (lf 15101321431) (lf 1179664)) (node (lf 12147925125) (lf 117111747289221) (lf 16712016041) (lf 12147925125)) (node (lf 29140078370853) (lf 16040730831) (lf 139105067180253) (lf 29140078370853)) (node (lf 15906218149) (lf 119311441764505) (lf 3260709) (lf 15906218149))) (node (node (lf 11611021453) (lf 12819341499) (lf 53332622934048) (lf 126455112319016)) (node (lf 119307280490633) (lf 127008023044231) (lf 131407143362735) (lf 119307280490633)) (node (lf 56627600613383) (lf 123159329751244) (lf 141304358985967) (lf 56627600613383)) (node (lf 12819226791) (lf 6376087635) (lf 3309875) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 16040452239) (lf 16846119067) (lf 3178821)) (node (lf 11745239183) (lf 9224227824150620029082) (lf 141302345490593) (lf 116560312827956)) (node (lf 972878684850651272) (lf 5436383241) (lf 1007715) (lf 972878684850651272)) (node (lf 127005338443943) (lf 5839167571) (lf 141304358756543) (lf 127005338443943))) (node (node (lf 10000375941) (lf 3557187603) (lf 14832853205) (lf 3244381)) (node (lf 10403094675) (lf 1135011022429913260) (lf 127558517031076) (lf 126458199326806)) (node (lf 990895282853200020) (lf 6241787981) (lf 141303956054201) (lf 990895282853200020)) (node (lf 101716168335525) (lf 50583239688212) (lf 141304157634784) (lf 101716168335525))) (node (node (lf 13356032135) (lf 101716973625493) (lf 69825498701911) (lf 3211631)) (node (lf 99516071190675) (lf 34088887386144) (lf 1044962122311188646) (lf 2080894)) (node (lf 1297089471455625232) (lf 6376005711) (lf 17114816699) (lf 1297089471455625232)) (node (lf 4094042157) (lf 122610110882003) (lf 3211543) (lf 4094042157))) (node (node (lf 92919001325703) (lf 12416622745) (lf 14967070935) (lf 98966247473176)) (node (lf 47830433718291) (lf 5839118407) (lf 16980484269) (lf 47830433718291)) (node (lf 99517413531813) (lf 16040845519) (lf 1153060609606910172) (lf 99517413531813)) (node (lf 1433647) (lf 123709622493337) (lf 3227943) (lf 1433647)))) (node (node (node (lf 1204359) (lf 3288719377) (lf 68725987057755) (lf 3211591)) (node (lf 13892968591) (lf 68723570860085) (lf 8302034753247350751392) (lf 1474612)) (node (lf 1532059) (lf 57179973926920) (lf 811059) (lf 1532059)) (node (lf 15503581351) (lf 5839151123) (lf 1153061709118554334) (lf 15503581351))) (node (node (lf 13221666949) (lf 1532083) (lf 15101305045) (lf 3211615)) (node (lf 1220629) (lf 1432213954964701230) (lf 61029808365607) (lf 139652339056726)) (node (lf 14966841505) (lf 7315628109) (lf 136904768684216) (lf 14966841505)) (node (lf 8560118005452542083208) (lf 990910679573217476) (lf 3219847) (lf 8560118005452542083208))) (node (node (lf 22541666164743) (lf 846776247694688404) (lf 12913288357932669026382) (lf 3187075)) (node (lf 117110136283283) (lf 4026925088) (lf 8121032807) (lf 117110136283283)) (node (lf 10805780625) (lf 5302181903) (lf 68727664902236) (lf 10805780625)) (node (lf 7315365933) (lf 999917878962176198) (lf 3326231) (lf 7315365933))) (node (node (lf 92919001391241) (lf 16711622809) (lf 17114587351) (lf 126454038577176)) (node (lf 1253401) (lf 6912794631) (lf 1957999) (lf 1253401)) (node (lf 12148121765) (lf 6510223439) (lf 1153060608667254972) (lf 12148121765)) (node (lf 4228243495) (lf 1008925627905638552) (lf 3195179) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 11215841098488869093392) (lf 68725987057741) (lf 3260747)) (node (lf 7674638247921714299016) (lf 68723570810925) (lf 23757373539) (lf 117661971955796)) (node (lf 14832378011) (lf 745551) (lf 2056403) (lf 14832378011)) (node (lf 1384489) (lf 14698602707) (lf 1148555359906676926) (lf 1384489))) (node (node (lf 4764803079) (lf 33538661834789) (lf 139103053717709) (lf 3228003)) (node (lf 29138736029701) (lf 1564847) (lf 495453140528185382) (lf 138553498501216)) (node (lf 122058542678170) (lf 14832738501) (lf 8389615675) (lf 122058542678170)) (node (lf 483373) (lf 990910679573102740) (lf 3293443) (lf 483373))) (node (node (lf 1677795333) (lf 12819308711) (lf 15101321435) (lf 92368640737296)) (node (lf 99516071190661) (lf 5704818693) (lf 16712016103) (lf 99516071190661)) (node (lf 15100813465) (lf 4058707078566841466894) (lf 141304224768237) (lf 15100813465)) (node (lf 15906250925) (lf 122060220809414) (lf 3178789) (lf 15906250925))) (node (node (lf 9731940485) (lf 4094124083) (lf 53332690051153) (lf 139648178307096)) (node (lf 13745371906056) (lf 127008023109831) (lf 1648386740299874350) (lf 13745371906056)) (node (lf 1368103) (lf 12396644407632502292496) (lf 69827176546366) (lf 1368103)) (node (lf 11879702695) (lf 1794139) (lf 3326251) (lf 11879702695)))) (node (node (node (lf 9463472261) (lf 97318457376912) (lf 12839492372788973043788) (lf 3211601)) (node (lf 1543675923) (lf 12685058221) (lf 15637979301) (lf 136353669906516)) (node (lf 14832328845) (lf 1794255) (lf 1728691) (lf 14832328845)) (node (lf 468400752277372964) (lf 51132995510293) (lf 141304224751841) (lf 468400752277372964))) (node (node (lf 11208302727) (lf 32988906012692) (lf 1826911) (lf 3195245)) (node (lf 10182836929063844724740) (lf 4228358193) (lf 127008828350631) (lf 138553901154406)) (node (lf 2214797329) (lf 15906480269) (lf 17114833147) (lf 2214797329)) (node (lf 1532079) (lf 51682885648454) (lf 3178773) (lf 1532079))) (node (node (lf 2751602697) (lf 12349489318) (lf 140202833862863) (lf 136349106503696)) (node (lf 14295408773) (lf 13758931077) (lf 136355080093864) (lf 14295408773)) (node (lf 29139809902597) (lf 14027448463) (lf 139105067180221) (lf 29139809902597)) (node (lf 12684992653) (lf 136904298930391) (lf 3309861) (lf 12684992653))) (node (node (lf 13758505101) (lf 12685107355) (lf 53332622835744) (lf 1376296)) (node (lf 119309428072601) (lf 117661570228358) (lf 140203773255855) (lf 119309428072601)) (node (lf 1324083581899038726) (lf 114912791199888) (lf 141304358985951) (lf 1324083581899038726)) (node (lf 11745419407) (lf 8255168603) (lf 3211583) (lf 11745419407))))) (node (node (node (node (lf 141838207991812) (lf 8781505959783715618958) (lf 9224371956933029675162) (lf 3227973)) (node (lf 13892722831) (lf 1548349) (lf 141302345474265) (lf 117659824472116)) (node (lf 972878685320454280) (lf 7046995977) (lf 1007699) (lf 972878685320454280)) (node (lf 11342766215) (lf 6107603027) (lf 140204578824415) (lf 11342766215))) (node (node (lf 11074117765) (lf 1378133375302656018) (lf 16980353243) (lf 3277149)) (node (lf 14161191059) (lf 1564735) (lf 129757540286628) (lf 1753174)) (node (lf 990895282853200012) (lf 7315529805) (lf 140754200363224) (lf 990895282853200012)) (node (lf 97318121824393) (lf 121510599237843) (lf 3162371) (lf 97318121824393))) (node (node (lf 891803995215036551) (lf 846777897163571364) (lf 69825498701903) (lf 3285391)) (node (lf 117108257235091) (lf 4161241136) (lf 1071984270166769830) (lf 138555109113976)) (node (lf 1319065) (lf 7449747535) (lf 1144052860663316666) (lf 1319065)) (node (lf 7315267629) (lf 119311441748167) (lf 3227927) (lf 7315267629))) (node (node (lf 84122371432581) (lf 16711622837) (lf 17114587355) (lf 116558433779736)) (node (lf 47830433718279) (lf 6912860231) (lf 15906480301) (lf 47830433718279)) (node (lf 11611218085) (lf 16040714383) (lf 1153060609606910140) (lf 11611218085)) (node (lf 3288719399) (lf 136903762026649) (lf 3309863) (lf 3288719399)))) (node (node (node (lf 9798992004) (lf 3288703017) (lf 68725718605909) (lf 3162443)) (node (lf 927837190414786694) (lf 4094074925) (lf 9445746397716005191840) (lf 136351522422836)) (node (lf 1794203) (lf 57179973910536) (lf 679987) (lf 1794203)) (node (lf 127005338427527) (lf 14430150867) (lf 1153061709118554302) (lf 127005338427527))) (node (node (lf 13221798021) (lf 1466515) (lf 139103322218701) (lf 3318163)) (node (lf 29138736029715) (lf 1564859) (lf 495453140528414790) (lf 126458870415456)) (node (lf 14966546575) (lf 14027432133) (lf 2056315) (lf 14966546575)) (node (lf 8560118009301034123400) (lf 990910679573217428) (lf 3227907) (lf 8560118009301034123400))) (node (node (lf 1677795335) (lf 846777897163456660) (lf 12913288357382577635406) (lf 3219847)) (node (lf 10268876933) (lf 1613893) (lf 66527500754985) (lf 10268876933)) (node (lf 15100813465) (lf 7449862223) (lf 68727664902204) (lf 15100813465)) (node (lf 11879686309) (lf 122060287959250) (lf 3162395) (lf 11879686309))) (node (node (lf 756688309476966532) (lf 136901614182553) (lf 17114587343) (lf 1245208)) (node (lf 18143619768341) (lf 56630687948871) (lf 69826438291535) (lf 18143619768341)) (node (lf 11611185285) (lf 6510223437) (lf 2089087) (lf 11611185285)) (node (lf 7449468967) (lf 1117012018962530456) (lf 3244331) (lf 7449468967)))) (node (node (node (lf 2483200005) (lf 97318524493969) (lf 68725718556749) (lf 3293515)) (node (lf 7674638256168252850316) (lf 12685107381) (lf 1892579) (lf 123159530176596)) (node (lf 12684845205) (lf 181425459019852) (lf 2056371) (lf 12684845205)) (node (lf 22542605918217) (lf 14430134419) (lf 141304359002361) (lf 22542605918217))) (node (node (lf 2617434119) (lf 29140480991253) (lf 14832804045) (lf 3309923)) (node (lf 46730922074117) (lf 17114325167) (lf 131407277777095) (lf 139653010145376)) (node (lf 122058542678158) (lf 15906480325) (lf 8523833435) (lf 122058542678158)) (node (lf 163831125229612) (lf 1761367) (lf 3318163) (lf 163831125229612))) (node (node (lf 2751537157) (lf 12819259559) (lf 123710025162959) (lf 116557896908816)) (node (lf 117108257235077) (lf 1459212463857246212) (lf 15638257833) (lf 117108257235077)) (node (lf 15100813457) (lf 14027448519) (lf 141304224768221) (lf 15100813457)) (node (lf 12684992677) (lf 123709622509781) (lf 3195173) (lf 12684992677))) (node (node (lf 95117487743109) (lf 8254890043) (lf 53332690051105) (lf 98967321215016)) (node (lf 17593863946248) (lf 118211393151111) (lf 140203773452495) (lf 17593863946248)) (node (lf 25841275035655) (lf 123709085573265) (lf 69827176415294) (lf 25841275035655)) (node (lf 12819243183) (lf 6376104027) (lf 3211569) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 97318323159184) (lf 139103322218715) (lf 3293521)) (node (lf 3422724115) (lf 139100905971885) (lf 15906414757) (lf 138552693194836)) (node (lf 14832607387) (lf 14631420108) (lf 137454121795762) (lf 14832607387)) (node (lf 468396903785332744) (lf 50583239802948) (lf 141304291885304) (lf 468396903785332744))) (node (node (lf 13355786375) (lf 29140413874196) (lf 53332690034775) (lf 3244397)) (node (lf 10182981044251920580612) (lf 4228358177) (lf 131407143297191) (lf 139653412798566)) (node (lf 53328528744465) (lf 8707854109071898083468) (lf 16980599003) (lf 53328528744465)) (node (lf 12483674284) (lf 51682885648406) (lf 3227925) (lf 12483674284))) (node (node (lf 2751668233) (lf 12752191654) (lf 15101321423) (lf 138548129792016)) (node (lf 14295670933) (lf 14295801989) (lf 1941613) (lf 14295670933)) (node (lf 29140078338053) (lf 14966972615) (lf 141304224653533) (lf 29140078338053)) (node (lf 15906349229) (lf 123709622509721) (lf 3326245) (lf 15906349229))) (node (node (lf 11610988677) (lf 16845889723) (lf 53332488618016) (lf 136350717116456)) (node (lf 828750302635262088) (lf 126457663250566) (lf 139654017630382) (lf 828750302635262088)) (node (lf 1324114368224616454) (lf 123159329751184) (lf 141304358985919) (lf 1324114368224616454)) (node (lf 16040452263) (lf 16846151899) (lf 3277119) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15aa366c2e90779 0x2e407946cf8872 0x1b4e114825a8da3 0xefa36ac5310aed) (w 0x141c1cf46d7870a 0x141c2bb46d98a9a 0x1b7605c823c8db7 0xf0a36fc4690799)) (q (w 0x14c00346e185d2 0x81404746e3809a 0x1b9e28d84c28dcb 0x1ba622f8455063d) (w 0x3a375c50f077d 0xeb41d7802d0196 0x159428a83ae8ddb 0x1bc629e85648ddf))) (q (q (w 0x3a379c3850741 0x184237ac0c501aa 0x14f42b446f78c9e 0x1bee0a781008df3) (w 0x96a37ec2b904bd 0x116c1e746ff8572 0xef428385728e03 0x1c1629e85668e07)) (q (w 0x1be2383c2290dfd 0x171407447098b32 0x1c360a381308e17 0x172a387c1470265) (w 0x18bc30b45b78b6e 0x172e0db83170be6 0x3a388c18704b9 0xd4c3814713819a)))) (q (q (q (w 0x594127434d869a 0x1024143856882cb 0x6dc2dd85f486a7 0x1c560c3825e8beb) (w 0x6fa38bc2a10ad1 0x51c08047198a82 0x171e32585c68e37 0x1c7606880d30d09)) (q (w 0xc7a38fc439075d 0x1c8e2128721886e 0x1c9613282690ced 0x173607485bb0b99) (w 0xe8a393c1cf037d 0xa841244729870a 0xac615881be8e57 0x972396c5970a51))) (q (q (w 0x143c1d1472f8a3a 0x17ce2f981b68e63 0x1caa399c4330e2d 0x1c8c376472b8452) (w 0x1c4e07087128ddb 0x154239ac4df0945 0x14c42a847378812 0xcbc19984a08e73)) (q (w 0x199239ec37b0e77 0xeb239fc26d04ce 0x1d0e18f874185b2 0xa4439c47458aae) (w 0xd7c20084708e8f 0xeba200c1370262 0xf3a2abc51f0aae 0x15423a4c38f07fe))))) (q (q (q (q (w 0x1bdc322474b8522 0x1d3e279874d862e 0x1bb23a8c4450779 0x1bb602282fd071e) (w 0x1d423a9c2cf0611 0x52409b47558706 0x1d6612a85928eaf 0x194a2c6c53d0b19)) (q (w 0x192c2d7475b80ba 0x1d7e00385ef0ebb 0x183c2d4860505ad 0x76c2754605862e) (w 0x6c23b0c4a1094a 0x6c627581d503b6 0x1d8e14c829f037d 0xc5c003875d0c25))) (q (q (w 0x1d9626f854e8ebb 0x1c2d585ad0e15 0x96c13f85468b5b 0x151a385c22f0a3e) (w 0x145c2ca47678506 0x1dae148854e8ed3 0x92a3b6c2df0ec1 0xe143a8476f8452)) (q (w 0x1dce0ea84a28ee3 0x101a3bac10f080d 0x128a203c10f084e 0x150428f477789c6) (w 0x1f404942318462 0xa6c15181be8ef3 0x1dee01581e28537 0x2aa2dcc5bb0b71)))) (q (q (q (w 0x1cd42a645bb8456 0x147c297854c8e6b 0xabc0eb81be8efb 0x8a4369824b0492) (w 0x1e06064800e8eff 0x12923c1c22d0a3d 0x8b40df478582de 0x1e26298854c8f0f)) (q (w 0x147a3c5c1590949 0xfb4293478d8a7e 0x1e4616784a48f1f 0x14a23c9c4e3063d) (w 0x50423d473f8e7e 0x164c1e485268f2b 0x1e5e1ec85268793 0xf2629482550791))) (q (q (w 0x14a417e835f0eb1 0x12ec25f80450792 0x1d661af82fc8793 0x147a3ccc545037d) (w 0xef41c187678ece 0xbf418e835f0272 0xbf41b1854905c6 0x114222825504a6)) (q (w 0x1e6e36286a7097a 0x12ec3cd87970d35 0x12ec294479b8792 0x16bc003479b8f36) (w 0x56439a479d8b62 0xa4411e82410a12 0x2e425e84bb0826 0x1e7e3cd87358cde)))))) (q (q (q (q (q (w 0x1e8611f850f0741 0x151a3d1c14101f1 0x5cc18d87a58376 0x94c13382e10a3e) (w 0x137c25184a1005e 0x1e9e2a485310a9a 0xe6c3d382670d25 0x43409a47a78826)) (q (w 0xfb41e387a68f53 0xe6c25e84730a4e 0xf243cd81890f3e 0x1e6e25d85290976) (w 0x15323cfc5f50c91 0x18ec27047a78656 0xc5c30785a90f57 0x1ebe01587808f5b))) (q (q (w 0x6343d8c78704b5 0xb8418d870a8f67 0x1284251802f001e 0x91e11482468e17) (w 0x1ecc116827f0a3d 0x6fa3dac18d037e 0xf1c38547b7830a 0x1d7c0db470b8a5a)) (q (w 0x1ee602f830c8ebf 0x1c2a3ddc16d048d 0x1dba385c04504ce 0x84c0cd47bd84ce) (w 0x25433e805f0cb6 0x15140df81fd03ea 0xcbc19c851f0e16 0xb8403783970456)))) (q (q (q (w 0x5640b4816d001e 0x5d425084a3005e 0x8ac3be419b808a 0x1140b8800f072e) (w 0xdcc23f454589be 0xb8401687bc8e17 0x66c2a284a5066e 0x2e43d0419b8a92)) (q (w 0xe940ac87908a8b 0x8f22a2c0b90a8a 0xa4405c877d8a12 0x1e8620987918e96) (w 0x12f425d819b0d1a 0x66e209839b0cde 0xc2a2f7c5ef036d 0x184c18b47bf80be))) (q (q (w 0xa7414b81be8f83 0x1f1628385508f87 0x165c36147c7873e 0x9323e5c6c50f93) (w 0x1dd238bc7170a2e 0x8c23bac54308ce 0x59c00781bf072e 0x75c0b9423182d6)) (q (w 0xcd42b682430f9b 0xe6c250802f05c2 0x94c28f47cf834a 0x1f3c271831f0a7e) (w 0x12ec29383c70a52 0x3e23e7c2f5097a 0x17c34687d18172 0x504133867d0fa7))))) (q (q (q (q (w 0x12820d2c66f034a 0x9223eac00f005e 0x5bc3da47d783ae 0x156406482488fb3) (w 0x3c3e9822b0a3e 0x11433e81410fb2 0xf1c3e7866f097a 0x69625d81a50a5a)) (q (w 0x61425e80450461 0x2e411f4185834a 0x8c603d81e2834b 0x4a21e3c777063d) (w 0x99c123455980ea 0x1f4e272856a8f9f 0x1b4a3ecc53f078d 0x139425147db84ce))) (q (q (w 0x94c3ec851e8fbb 0x1f643ee87b48fb3 0x1f6617a84bd0976 0x12ec3ec8395078d) (w 0x15da1e3c2f5097a 0x6141e347d98a12 0xf1e208839e830b 0x169e2d485a7000d)) (q (w 0x6160cd81850d85 0x1f0c3e787af0491 0x14b20cdc22904ce 0x1b8c07c45a987da) (w 0xc5c30985b10b5e 0x1b2c3e585928b5f 0xb8c1de8751087a 0x1aac1c28255097e)))) (q (q (q (w 0x12ec23985a9030a 0x1bca2d4c1850736 0x1bfa2d8c4130172 0x11ea309c22904ce) (w 0x184c34646e38826 0x66e0c6819a8c27 0x1d4402286130d26 0x16c62d8838505c6)) (q (w 0x1a1c3d7c0450335 0x6142d485b10e6a 0x12ec2a245a98cde 0x110c2d74545897a) (w 0x1e2c0d28225077a 0x62434183a3059e 0x10442cb84bd0976 0x5041c285450816))) (q (q (w 0xe143a882e30172 0x43c18f454585c6 0x15162a286a68b5f 0x1142a2819b0d19) (w 0x66e33781850b52 0x1e3a2a2c53d0b1d 0x11cc1cd81850336 0xa6c2b441858976)) (q (w 0xe9e28f83a70337 0x7c427982a90f3d 0x7042d4c5730aee 0xe9c2978541037e) (w 0xbf41a086c5088a 0x12f423984ab07da 0x151412983b70a4e 0x14a4022818d04aa))))))) (q (q (q (q (q (q (w 0x3e21d3c4bf0976 0xf6435345b1816a 0x6141d3869b0e6b 0x1a6a1d3c4bb0a4e) (w 0xe3c1e74185830a 0x1cd43c7c6a70f17 0x1e0a39ac43d088a 0x147a3cfc1bf0aaa)) (q (w 0x6fc2a0822d0eaa 0x141c2d447cf831a 0x1a9c3e781c10ea2 0xb8c1ec82fd0682) (w 0x1cd425e80450956 0x4442ab4735830a 0x1d441c181370272 0xbf41af836305c6))) (q (q (w 0x14fc3a24557876e 0x1a9c1af83cb0a3e 0x12f402285570f1e 0x94c12a83a7030a) (w 0xf2e25d87350a5a 0x1f2a2abc3d90dd9 0xe9e1d385490796 0x12921e5c171001d)) (q (w 0x44c09c46ed85be 0x1d1615c85948e6b 0xbf23b2c2910ec9 0x42c092478f808a) (w 0x1f7e15382c88f9f 0x15423f0c07b012d 0x173a3f1c23d0a12 0x155c3c745cf8c9a)))) (q (q (q (w 0x11f23f2c2f50aaf 0xb7c1d947e786e6 0x8bc00781150222 0x96c20081390a3a) (w 0x1e14007411188e6 0x6fc28f83930752 0x44412b82af0a8e 0xed2088c0450a5a)) (q (w 0xb8c3aa478585be 0x95412981390ece 0xd7c3e487cb0222 0x12f425d831d06c6) (w 0xe9c355818d030a 0x6143f281850aae 0x11ec20487408223 0x147c21e8749063e))) (q (q (w 0xe3c2968253079e 0x12f425d82f507b2 0x155e3378141030a 0xd7c2be83ff08e1) (w 0x3c05281388afb 0x1d0602283af005a 0xeb239bc2910e6d 0x14b412a87370e82)) (q (w 0x6ec2bf85468e6f 0x145c28a87b504b6 0x12f439b85250aff 0x11cc2be852f0a2a) (w 0x155c3c78363063a 0x12ec1d381850222 0x147c1d487608223 0x165412a82570a5a))))) (q (q (q (q (w 0x12ec08884730b42 0x6141d384bf097a 0x147a088c35f0632 0x11ea0c2c393045e) (w 0x42c055457d888a 0xe4c11780cb0e6f 0x1ebc088868c8e83 0x4443cd86c28223)) (q (w 0x1e5c17e4111874e 0x4442ab82fc874f 0x9b42964111808a 0x12ec3a4c3e70aaf) (w 0x1f41bd47558222 0x1d9e0a980910132 0x1a4a3c7c26d0221 0x1a1c2cb83850ea2))) (q (q (w 0x1d5417186850d22 0x12ec3c7852d07c2 0x9ec36947558222 0x1ef412481d7037e) (w 0x1d5437a8229031a 0x1cfc08880450f1e 0x1cfe08880ed0976 0x9b425d83e10a59)) (q (w 0x1dc43e547558222 0x24a3c7c6ab05c6 0x1d543c7479b80ce 0x1f741cc879e8f1f) (w 0xb84017800b0946 0x1ebe1cc851e8f3f 0x6fc0b9822d0016 0x1284252855509ca)))) (q (q (q (w 0x8cc3c7879f8f3e 0xbf418e8319031a 0x62425e8755008a 0x1a7a3c7c4bb0e7e) (w 0xc6418e878f0f3e 0x8cc022875505fa 0x12f439f8189031a 0x9b425d85290976)) (q (w 0xf9c296473f8222 0x12ec136873f0eab 0x51c081473f8222 0x42c12b87ae8f1f) (w 0x15fc0a3870f0802 0x51c09b457f86c6 0xc741af857e8f3f 0x1d5429683e105fa))) (q (q (w 0x12f425d804504da 0x1cfc2a4811108e6 0xa0c140851e897b 0xa0e02480fe8503) (w 0x113c18b86f70c59 0x15fe03a879a889f 0x23a13ec27d0549 0x84c16642a583fa)) (q (w 0x1cfe209847e8def 0x12fc15c87690dfd 0x1d6425e811104da 0xf842ab44bd808a) (w 0x44425d84bd0eab 0x1d660b8824a897b 0x44425d826d0a51 0xf243624111897a)))))) (q (q (q (q (q (w 0x4d41b185ae8793 0x123225ec6e9026e 0x17c0d0476986ae 0x166c08886b08f37) (w 0x12ba1e4c3c90d8a 0x13123d7c3c10a16 0x1ef626a87b5892e 0xf423e4c4f9037d)) (q (w 0x135429447e5872e 0x1fae23085908fd3 0x140a3f6c04504b9 0x76409447ef86c2) (w 0x13bc27885ca8fe3 0x1fd628584b28fe7 0x15ca3fbc4970985 0x7c08147f98a62))) (q (q (w 0x135429647fb820e 0x1ffe0c682588ffb 0x1e2a400c10d0509 0x434092480387ae) (w 0x201e17486a6900b 0x13120fbc1f70e4d 0x16e40034727807e 0x20260ea84a68b73)) (q (w 0x972405c05d061d 0xba41e0480d8322 0x20460428136901f 0x972158c2b70561) (w 0x7ee11486d303f6 0xf3a125c7d70495 0x84c32d47d788b2 0x97c0fe81369027)))) (q (q (q (w 0xac43694815856a 0x20660e7821a902f 0xeba3bfc1fb0efd 0x12642b2481b8856) (w 0x207e2988574903b 0x1e640df82b30b21 0x1b961b386e49043 0x1c1a152c0410549)) (q (w 0x54c2bf482384ca 0x12f60a584bc8aff 0x1a1a6c44b0699 0x16ac00345b58b6a) (w 0x1e2d980068b57 0x6da2d9c5eb036d 0x17c40db45eb8bda 0x17b62fc8226836f))) (q (q (w 0xc5a113c5fb044d 0x184418b45f18c1e 0x17ee30a83168bf3 0xc5a307c617062d) (w 0x18d424a43178c32 0x185631c84948c23 0x125230bc6370929 0x194429d44958c66)) (q (w 0x178632685e08a77 0x17c22d9c64d0b65 0x193424a45f18c9a 0x175e32785d6892b) (w 0x18f230cc64f0c45 0x193c2d546238c9e 0x17ae32785ea8b57 0x16fa2fcc64f0bf1))))) (q (q (q (q (w 0x192c2ec45bf8c96 0x179632585e48bb3 0x1842303c64b0c0d 0x191c2ed46118c96) (w 0x1e32380068bb7 0x17ea0dbc647036d 0x18bc2e845fb8c8e 0x182631786088ba3)) (q (w 0x18a230fc62f0c3d 0x18bc2da46298c5e 0x183e317860e8b6b 0x17a22efc6030bbd) (w 0x180c2e145e98c06 0x174e30185d28b87 0x8fa301c7b304bd 0x88c3af462f8a1a))) (q (q (w 0x90411e815d044a 0x18d60c484c48c67 0x96a31bc1df0ad1 0xba434546398562) (w 0x191e175879c8c7b 0x192e1df83c3071a 0x1d72326c2cf0765 0x8f2327c389070e)) (q (w 0x75438c46518e62 0x16420eac56d0ad2 0x28408447198a7a 0x42628a83d08143) (w 0x14fc2328395080d 0x8ac1cb80aa880f 0x1722115c0c90216 0xe7a398c0eb000e)))) (q (q (q (w 0x110423d47b38816 0x11b438c48258816 0x20a600385c0904f 0xc7a415c33b0ad1) (w 0x3da416c46b08ca 0x14d42a8482f80be 0x7a40f585749063 0x7a40f585789067)) (q (w 0x20de114824c906b 0xc3241cc037033d 0x17c430d483b85c6 0x20f615c87188c37) (w 0x20c241fc1c50aa5 0x20a406048418516 0x210e01c84b29053 0x211602980b701f1))) (q (q (w 0x1b2a421c0371085 0x14e42bb484788da 0xe3c1d948498552 0x11f41a385729097) (w 0xaa4164484d888e 0x20a604e8828909f 0x3e2428c02f001d 0x634130485380be)) (q (w 0x20fe0e3883e90ab 0x1b5242bc5a50b21 0x6441304859887a 0x2176153857690b7) (w 0x1b6242fc5390ae9 0x13ca36cc323064e 0x14cc2a848618c92 0x213e145884e90c7)))))))) (q (q (q (q (q (q (q (w 0x2196105820f0be5 0xab2433c2ab0595 0xe3c1ea48698bfe 0x21b642485ca90d7) (w 0x15ca437c5410ad5 0x80c410487189da 0xc2a439c7190b1a 0x5dc0d04875859e)) (q (w 0x111c220860e82ef 0x111c22087c090ef 0x1ece1c387b290f3 0x1c1243dc46d0d41) (w 0x2b4395487d8b2e 0xdc61b8847e90ff 0xb32440c2e307a9 0x20ac43e48838526))) (q (q (w 0x221606d824c9057 0x1ffa443c397001d 0x20c04847ff856a 0xd6e1ad85029113) (w 0xdb4184834908f9 0x223606f824c9117 0x223e1a38343095d 0x130a108c2110599)) (q (w 0xf262b784c10792 0x23a09fc13f0fcd 0x115409a81330402 0x167429547e7863a) (w 0x10ac1da452b87d2 0x224e1ef87009123 0x1c9a44ac4df0951 0xf40824727807a)))) (q (q (q (w 0x13942b3410584ba 0x226639783d0912f 0x226e1e7835f05fd 0x2276030814d020d) (w 0x1b9628b86e50b29 0x5d43fac7f50d99 0x133436a82a704be 0x127c1d9489f85d2)) (q (w 0x145c28e856b093f 0x33c00748a18492 0x130a452c0c31147 0x1b32453c4c10222) (w 0x19c07f48a9870a 0x125c25048ab819e 0xe3c1e848ad89aa 0x22c60c887bc915f))) (q (q (w 0x22ce26a8497114d 0x16e245ac0b90741 0x192c45bc0e501ce 0xd52325c7c1062e) (w 0x10ac2b6434d869a 0x22e614e87ba86ab 0x11ea3c0c0db0f01 0xb3245dc40d087e)) (q (w 0xe8245ec293107e 0x147a1fdc3f707f6 0x14c428848bf892e 0x230e0a7848e9183) (w 0x164c462c205026d 0x1da622b8768918f 0x5ca464c4d30615 0x17640b048cb83b6))))) (q (q (q (q (w 0x233e271856a919b 0x33c094801d0201 0xf3c1af83d0803b 0x23461ec83ce87a3) (w 0x3fa380c3dd0e01 0x1c62469c14d00da 0xcd41d848d58b2e 0x84c16548d7875e)) (q (w 0x236e27684ae91b3 0xf4a46ec4d50a4d 0xe3c46848df85ee 0x23860a5848e91a3) (w 0x1bbc44884990a4d 0x238e06981008ddf 0x1c7a472c2f707a9 0x51c47148e781a6))) (q (q (w 0x23a628a83ce91c7 0x237a475c393075d 0x78427548df88ae 0x23be24b84a491db) (w 0xccc1d685150ac9 0x77c27548f1865e 0x23d61ca83ce91e7 0xf3a47bc413073d)) (q (w 0x98247cc39508ca 0x8bc12e48fb854e 0x129446584a091fb 0x55408148ff8a32) (w 0x240e15c82609203 0x7bc27a49058a3a 0x242621583ac920f 0x242e21585990de1)))) (q (q (q (w 0x2262486c18904b9 0x8f244cc03d007e 0x17940c0490f8442 0x244e0ec81729223) (w 0x187e1ba861f0bcd 0x130c48ac7ef0989 0x98c0b4876e922f 0xf3c17d88869233)) (q (w 0x1f4091488787a6 0x7e4281491b8862 0x247e1c283c0923b 0x5ca490c3e30a4d) (w 0x7bc0be4923805e 0x18d2492c4af0966 0xa6c4374927892e 0x2ec2dc486f837e))) (q (q (w 0x104c3e349298166 0xe4c06685ba9257 0x24be26686b8925b 0x6fa498c2b10a89) (w 0x15940ef893384f6 0x10e434d49358ad2 0xa542a849378172 0x24ee1f581029273)) (q (w 0x904112801b0b59 0xf4a49ec39d047a 0x139c253493f87be 0xc7c0b782dd1283) (w 0x249a4a1c5430f32 0x72c2a9492789ae 0x8141b38500928b 0xa544a2823a928f)))))) (q (q (q (q (q (w 0x1e3e136878e928b 0x24fa4a4c141105d 0x6343fb494b88b2 0x25360b882e08fef) (w 0x1f724a7c4db0a51 0xcac184495182da 0x255619b82e092a7 0x255e2ca851507a9)) (q (w 0x15ca4acc59b0a51 0x3fa4adc531088a 0x104c379495d828e 0x2586270854e92bf) (w 0xbf24b1c30108f1 0x259e261896586c2 0x18d24b4c06501fd 0x9ac296496792ce))) (q (q (w 0x253e135894e92d7 0x14aa4b6c3ed12d5 0x1674490452b84da 0x14f421c85689243) (w 0x25c61ac849292df 0x1e524b9c3250839 0x141c3a84795888a 0x20024bac84d0686)) (q (w 0x2b411f4977845a 0x25ee21d856492f3 0x25f61c783d71035 0x23b24bfc52f0b21) (w 0xcc447848ed867a 0x23c60ab891a8663 0x20aa48dc26912d1 0x144c4a1482b8a7a)))) (q (q (q (w 0x1c400480729287 0x8740dc821e80e3 0xe0418c837e80e7 0x87e2cb882a843b) (w 0x1b321bfc4170db1 0x104418b4381888a 0x145424f46d98816 0x10e42b4856d0e2e)) (q (w 0x1d6a24fc0df0542 0x1340cf471780be 0x9ac294475b82f6 0x25a619b856c9057) (w 0xf024c0c05f01e9 0x260e174838d01ca 0x12ba4c2c3ef091d 0xe0c326498785d2))) (q (q (w 0x147a4c4c3bd0612 0x208c365498b8a7a 0x6b24c6c6910ce6 0x11324c7c065030e) (w 0xe7a4c8c5f90c5a 0x2f23d3c4170f4e 0x58a4c9c5a70b7a 0x13e42ca49958386)) (q (w 0x1f263e484c8932f 0x15aa4b8c971091d 0x11641ea49998866 0x267614985509337) (w 0x24ca108c13d0421 0x48c092820103ba 0x15ca0eec1350e1e 0x4ca100c5370892))))) (q (q (q (q (w 0x88c36e493382a2 0xde41bb831e8dbb 0x26862cc883c933f 0x11ea4d1c4e50ac9) (w 0x1a6a4d2c47d064a 0x19ca4d3c66f07ce 0x17ec31349a984d2 0x130a4d6c9731357)) (q (w 0x26be24b818909ae 0x21bc28b818304b9 0x16d42ee49b18ad6 0x17940be49b382c2) (w 0x109c18f417d8bde 0xe5c1e749b58876 0x25a619a8968936f 0x4a24dcc5170ac9))) (q (q (w 0x7ea0f0c1e103be 0x188420c49bb84ca 0x5c4d949bd8be2 0xef24d9c23b047a) (w 0x21a24dfc44b05ca 0x98c1234869836e 0x270604e8992848f 0x270e221843f0f81)) (q (w 0x1e1a279c1eb09e5 0x97c12d87878306 0x1e1c31c49c584d6 0x9943ac478784be) (w 0xac42ca40d581aa 0xcec199848c938f 0x272e168875c9393 0xbf24e6c4450da9)))) (q (q (q (w 0x18443e049cf807e 0x274e17e84c893a3 0x248e25189230941 0x3fa4eac6110a21) (w 0x34407f49d7819e 0x276e1ee82fc93b3 0x261a4eec72f079d 0x9a412f49df8a0a)) (q (w 0x1b460a086d093c3 0x278e1538291058d 0x17d24f2c22904b9 0x1b324f3c289051e) (w 0x50416549e98db6 0x27b6148824093d7 0x1fd24f7c15d0345 0x103c2a647f585d2))) (q (q (w 0xae43f549f18a66 0x27d605985ac93e7 0x69e01e81a70325 0x1f5e1c783d70fad) (w 0x8ea4fbc04505fd 0x14c42a749f982b2 0x24942da85e693f7 0x27fe05c865093fb)) (q (w 0x1d4e06987530769 0x28060a787fb110d 0xbfa501c1410599 0x111444f4a058086) (w 0x281e111823a913f 0x111c504c4ef0ae5 0x116c1eb848c9417 0x16cc31d4a0d885a))))))) (q (q (q (q (q (q (w 0x28461128730941f 0x11fa30dc61b06e9 0x284e1b7830f0652 0x285629983f70a99) (w 0x285e36b80ef0de5 0x286629a828d0a9d 0x1ca250dc2630da5 0x16942c74a1d859e)) (q (w 0x17ec313841a943f 0x3da313c44b0bf7 0x17ea510c0e7009e 0x104423f4a238652) (w 0x289e0568918944b 0x28a61a283490611 0x28ae15582a90be5 0x1e9a516c2a5026d))) (q (q (w 0x56c51547a7870a 0x84c02e82c70346 0x9040ad8632945f 0x28c610982c68c67) (w 0xc5a519c59f091d 0x3743c24a358696 0x12c628284b08f0b 0x275a51bc05d0619)) (q (w 0x10541b849d780d6 0x28e6209855086e3 0xe5c51dc22f0e6d 0x28fe28e83d4947b) (w 0x50c46c4a4184c2 0x1e2e1ed878a91b3 0x290e02680e701e9 0x2702522c03b0341)))) (q (q (q (w 0xe1436b83bd0072 0x268623089a0948f 0x17ca524c3490781 0x16d40f682730392) (w 0xb2c16681a10346 0x292e07780f101ce 0x22dc2dc82f10781 0x684019891e949b)) (q (w 0x64a527c17b05e2 0x294609b804103fa 0x11840a589030572 0xef41a587f894a7) (w 0x18ac20d4a558896 0xf041de88b707f6 0xe141d083a30652 0xf040268a4494af))) (q (q (w 0x218a522c8b70b72 0x79c0c04863881e 0x17c252cc19f0346 0x106c52b86210692) (w 0xe841d1832907f6 0x22dc36c4a57870a 0xe8423b844301e6 0x13407a4a5b870a)) (q (w 0x67a52ec8b70b72 0x1341e0803b8076 0x188420d4a5f81ce 0x58c0da822694c3) (w 0x17741fc8a590a22 0x17c172864b0bc6 0x22dc2d585b50c2a 0xca41de80e701ca))))) (q (q (q (q (w 0x298e48186c4844f 0xb541134a658452 0x14d44b04a6785d2 0x17c42e5863b12c3) (w 0x8a44814a69881e 0x14d42a74a6b8d96 0xe8453383a294db 0x1b5c1c283bd0466)) (q (w 0x6840d9818094cf 0x29be52c899502c6 0x6cc0e482ad0589 0xb164ca8163036a) (w 0x178c2ee82e914dd 0x2dc07885ab0b6a 0x3941198a6714e3 0xe141de86d701ce))) (q (q (w 0xef4174822694cf 0x1ee41a28316844f 0x17c2539c3bb116e 0x106c3108a650896) (w 0x144253ac4770a92 0x12b613a885f095a 0x217e2f88a6914c1 0x173c2d980a104f1)) (q (w 0x14142a784e10c76 0x112c2578a6b0a1a 0x83c160885f069e 0x11dc1dd8a750586) (w 0x68c0cf81e702ea 0x29cc42280150036 0xe841d183fb0652 0x2992050ca67070a)))) (q (q (q (w 0x29642f185f90896 0x6c0cf81750142 0xe841948a73002a 0xe8c53383fb1486) (w 0x2582050c981070a 0xe7418542798516 0xb22160c3bb01e2 0x67c1548539095a)) (q (w 0x1134525899510ca 0x2841608a66895b 0x68c10983748583 0xc5422487b9058a) (w 0x1e741dd8a731386 0x16d42ee861d0bfa 0xb1611980e70b56 0x29bc31680ef0959))) (q (q (w 0x16ac2f185b50bba 0x11fc11980e701e2 0xb1418883130646 0x299c1c282c1073e) (w 0x3c407780b1016e 0x265452f40ef8142 0xb062ef8a450b72 0x29ba162c53b0a21)) (q (w 0x16ac2da85e30bba 0x17c17482eb062b 0xe1405b80b10782 0x28611980a101de) (w 0x3be0cf89950341 0x12b61e0830301e9 0x11dc29dc01501f1 0xe141d183a114b6)))))) (q (q (q (q (q (w 0xe1425683a28b9f 0x286050867c895b 0x21943cd81ed058d 0x144411182350be6) (w 0x2974315841b07f2 0x29640ad85b50c2e 0xc0c2d585e305d2 0xca41de80e701ca)) (q (w 0x1b5c1d183a1044e 0x103c32545fd870a 0xca41de82e50bfa 0x17f61c283a10746) (w 0x68c16182410d19 0x17f400a801b108a 0x1a322fec3850746 0x2842fe86178172))) (q (q (w 0x1fe41a585ca8bfb 0xfec53984ac8c57 0xe141d083a30652 0x1e9c18b45fd8bfa) (w 0x1e6e224844b0a62 0x17f62fe80a10c2d 0xe1405b82d50745 0x89c36b45fd8bfa)) (q (w 0x89e1c283a10746 0x29c411381411089 0xef436b80e701ca 0xb9418b4227870a) (w 0xc0c3d14961916e 0x89c05c83a31303 0x11fa113c385077a 0xe7c1918a458282)))) (q (q (q (w 0x2c416083170db2 0x110c1c285cf016e 0xb062fe8227087e 0x89c16080b90b9d) (w 0xfe451a42278bfa 0xb0651585770af2 0x1a0411082910479 0xb022fec9a10dfe)) (q (w 0xa9c3014a358b6a 0xba42bb81c10cf6 0x25842da83f90582 0x39c0728329116e) (w 0x90415f87d88583 0x3e4160801b034a 0x9c42fe86830606 0x19dc05c83a10746))) (q (q (w 0x28436b8385077a 0xb06113852101da 0x1fe436a81f10c55 0x89c16086788c57) (w 0x904148841a8583 0x17c445b86210036 0x17f4341844b062e 0xe8c1948271095a)) (q (w 0xfec33c83850742 0x89c33b80b90582 0xb0629080ed0142 0xb042e789810779) (w 0x89c33b80b90746 0x1512050c3850142 0x205a160c4f90576 0x179453744ad84ca))))) (q (q (q (q (w 0x17f62f887c10baa 0x17f24b0c5e914dd 0x17f6172830305d2 0x1caa4c0c453063d) (w 0x2582395c0d104ca 0x258624a86150baa 0x28c18182e90a22 0x292e1de80390b5a)) (q (w 0xca452583f90bf9 0xe1436b83bd0072 0x99412e45fd85aa 0x296e2db80e89497) (w 0x103c2e5828b10bd 0x188c13c85ea90bf 0xbbc52c85e304f3 0x67c0f3820f10be))) (q (q (w 0xca400a801b0346 0xb54172875c8c47 0xe842fe83a28ebb 0x28d22fec0a1070a) (w 0x24442f74a358b72 0x9de13b85109223 0x96a52ec1910989 0x68a52fc52f10ba)) (q (w 0x19ca530c011002e 0x296c4324a6584ca 0xe404e8a6114b7 0x27405088490b5a) (w 0xe141de80390bfa 0x1840234a678dae 0x16643994a718106 0x19bc1148a4a8e67)))) (q (q (q (w 0x29ce39586749497 0xef453ac0390b59 0x90253bc6d7070a 0x29ee0ad8a79851e) (w 0x9040d182bd0fb1 0x1f6600a801b047e 0x28d24fac0bb13e9 0xe8c53d83290fb2)) (q (w 0xd2c29b83168fb3 0x68a51ac5790aee 0x17d451a4a7d838e 0x17ea51ac20b057a) (w 0x15dc2bc85370696 0xba40c081a094ff 0xaac2f785e50606 0x6064248a3514fe))) (q (q (w 0x296218ac0190629 0x16b251ac30305d2 0x29da540c0390176 0x602541c0b30176) (w 0xca436b83bd0072 0x8f41c283a10746 0x103c146862a8303 0x29dc112823d0302)) (q (w 0xca41de815d02b6 0x6061c283a10746 0x18ae11f82250fb1 0x1b5c1de80390302) (w 0xe44fa83850742 0x299c36b8385077a 0x20c02341818142 0x14e413985768fb3))))))))) (q (q (q (q (q (q (q (q (w 0x28ac0f7857884e7 0x172c18188350342 0x9cc208840b0c1e 0x29dc112823d05ca) (w 0xe8c1de815d02b6 0xe8431583850742 0x1b5c1c283bd0072 0xe141de803913ea)) (q (w 0x6040508a670dae 0xa6c38486b08303 0x5742d641ef8d8a 0x296c0d145398072) (w 0x8fc1118a75002a 0xef41d180390a72 0x1ac229cc6d7070a 0x20d6362862b8b32))) (q (q (w 0xa44361840903dd 0xb942f841ef83ca 0x296e194841b0c42 0x14442f782e90c21) (w 0xa4452d83f903de 0x7be0ad83850512 0xfe617282e913a1 0xb941fc860f0589)) (q (w 0x8fc0f7823c858b 0xe841d18539044a 0x2842fe8385077a 0x103c3e041ef8302) (w 0xa345034539882e 0xba41818314940f 0xef404e8a80862b 0x7bc0508a8294cf)))) (q (q (q (w 0x84c192861e94eb 0x5c530830f14b2 0xc541cf8a470022 0x187e1c282e505d2) (w 0x187a53bc09d0b59 0xe40f7809d0142 0x29d436b8385077a 0x158e2b184a683df)) (q (w 0xb1230fc32b0aa5 0x102c49e82350512 0xc0416881a308f2 0xe141de80390606) (w 0xe8c49486d8846b 0xe411a839f14eb 0xe141de82e50dae 0x11f4161893c846b))) (q (q (w 0xe1453a80390602 0xe7a180c2e50072 0xe14180896392c6 0xb1413b823c8603) (w 0xe141fc875d044a 0x104436c89290746 0x9de17283850816 0x1b5c1de83010469)) (q (w 0x104c4b14235870a 0x2841c283bd046a 0x1a320c0c1ef0302 0x5c0cf81751496) (w 0x17f40508a470022 0x139443941818302 0x18ac0f7c53d0aca 0xc7c14d88ce846b))))) (q (q (q (q (w 0x43c1b3894709f2 0x51c09a81370b2a 0xb1629e866f0572 0x1d72180c0330619) (w 0x16522fec2d105d6 0x51c18f813706ce 0x19bc213843b0572 0x1b0c21e853d058a)) (q (w 0x18ae36280a10302 0x67a01dc0350075 0xec1e080370066 0xe8451183a28077) (w 0x8e451783748ebb 0x17f4028803b061a 0x183c2fc89290c3a 0xb440598385062e))) (q (q (w 0x74c15a821a90e7 0x21c04c8093026e 0x202c024865b06ee 0xc84192831f061e) (w 0x43c439839f0bf6 0x1ac4219815503ba 0x1d74056843d0cde 0x60422284490896)) (q (w 0x1b0c1c280a10c56 0x1b0c0f786c48133 0x18ae4d0867483a7 0x1eaa439c0271225) (w 0x9040ae8a7b0b4e 0x5da3d5c23d044a 0x183c2e5805110ca 0x18ec10585b282ef)))) (q (q (q (w 0xcc01b84e10342 0x1eac0bb83490782 0x8f428482230a9e 0x12d20bbc29114f6) (w 0x18b40bc844d0fe6 0x1f042fc85cb0c22 0xfec20b81768f57 0xf020bbc3850742)) (q (w 0x16ac2f185ad146a 0x2ec1c282370076 0x16b452449138166 0xe1401d879d0a72) (w 0xe7c4b1c0b30176 0x5dc1c282371226 0x244e19584e0846f 0xa444a28a2f8aa6))) (q (q (w 0xe7411b89290c86 0xc041e04a3582ee 0x2644523c349068a 0x218c30f83851497) (w 0x28d401d82390e72 0x2640bb8385073a 0x1eb253ac0a10302 0x110c21f85530656)) (q (w 0xec0ad823914ea 0x2640bb839d146a 0x28d61c280a10302 0x29d61a480e90781) (w 0x24a400383170b92 0x1e05980bb070a 0x172620b820b14d1 0x17241638a2b0899)))))) (q (q (q (q (q (w 0x104c30785f90c5a 0xb222e4c41707ee 0x17442ff8145055a 0x18fa316c5f3036e) (w 0x1444308c4e10c22 0x82c316853514da 0xdc0d084b50426 0xd3c22583c10066)) (q (w 0x104c1c285c90692 0x18442a74a69882e 0x29a400346118a22 0x105c4b1815b0472) (w 0x8dc51a839f07ee 0x2640c080a102ee 0xc0c5374099870a 0x28c0bbc3c1101e))) (q (q (w 0x20d40e942378b72 0x189c204843d131a 0x6041fd80990142 0xe141d083a30652) (w 0x3bc01b83c083a7 0x1774175803780a2 0x189e0008a470c1e 0x102434682c514e5)) (q (w 0x263421e83850742 0x60405081d3088a 0x92c40b41d38132 0x17742f381768497) (w 0xc541e04177813a 0xb1600c83850b5a 0xb44313860f02ee 0x19ba0bbc3850032)))) (q (q (q (w 0x1dfa18ac68d0e56 0xc54348881794ca 0x74c04c80a1015a 0xc56272817283a7) (w 0x17b241ac1cb02c5 0x176c24a851104ea 0x285443188350baa 0x74c113817707fa)) (q (w 0x291c01d80050032 0xe140ca81810132 0x1444181896084eb 0xb1404e809f0782) (w 0x65404c8227070a 0x6040bb83fd0032 0x9d40ca82270132 0xb1453b8a48858b))) (q (q (w 0x89c00c818104ea 0xda13ac385032a 0x17042f885db0692 0x1400080bd0b7a) (w 0xfe44608990800b 0x264c1e0809f0692 0x16dc53a403794ee 0x29642f185e70bf2)) (q (w 0xdc0018011002e 0x7342704037800a 0x293c2ed8994813f 0x2f44c985c10076) (w 0x6541138099070a 0x26411381768077 0x6540c0843f0886 0x203a05ec38511ee))))) (q (q (q (q (w 0x6413a803b013a 0x264201dc385073e 0xe144e083c10692 0xfdc05e82270132) (w 0x9d620b81950302 0x3a607482790b89 0x83c42f83490782 0x9d40018a610416)) (q (w 0xec1fb8417000a 0x89c04c8181070a 0x17ba01dc0bd032a 0xa2c2a5827593aa) (w 0x144e0880e84f3 0x2f429887a7006e 0xec1c280990892 0x160ca8181044e))) (q (q (w 0x2984105820f10bd 0xe140bb839f000a 0x112405e82270132 0x14c43d381810896) (w 0xb2a002c1950076 0x1740f68037828a 0x177c2e98163033a 0x258413c86150416)) (q (w 0xee2a585110526 0xc3402e8199006d 0x6dc2e885ff055a 0xec25a81790be6) (w 0xd3c1e085ad0146 0x189c4c88349068a 0x18b201bc2930516 0x51201dc20b0426)))) (q (q (q (w 0x17742e880bd80ba 0x5de0ce81a102c6 0xb340bb81ed1221 0x184429a803b058e) (w 0x6640a282cc8077 0x190c2e9830d00ba 0x12d4282854f09c2 0x51201dc03b095e)) (q (w 0xab430085d1146e 0x6cc10782c7059a 0x16b4051803b036a 0xd241a2834f0782) (w 0x26401b86271322 0x257c0c083fb044e 0xe1400283a1082e 0x83c0744037832a))) (q (q (w 0x188c0d183c10416 0x257c001801b002a 0xe8420b83a30c4e 0x60404c800507f6) (w 0xe1c28195044e 0xee14582930f55 0x72c16680bd0345 0xec2e4854f041e)) (q (w 0x174c11b851107f2 0x14c43cd85df0bd2 0x189c00180370896 0xfec1d182270132) (w 0xe8420b895f0302 0x74c0ca8385000a 0x2843314003832a 0x22d433a40058006))))))) (q (q (q (q (q (q (w 0xae43c340378d26 0x1bfc28b85908077 0x1b9409b40998572 0x246c15c86ff11a6) (w 0xc44189844c8147 0x3a62728704817b 0x199434580b11499 0x22f42f94145870a)) (q (w 0x98c00241779082 0x14244fc84a88303 0x6662a9855109be 0x6ce23985210b49) (w 0x23320dbc8431249 0x14244e1823b128a 0xa442a985510656 0xb220e9c6810cee))) (q (q (w 0xa440bb82cd03d2 0x89e0a380a282ef 0x26211bc2910aa5 0xf0204cc1b3087a) (w 0x22dc07b85b9006a 0x9e61c281410162 0x602156c5090475 0x1d2c332418184ca)) (q (w 0xc8c18b42c58ce6 0xe7c00c8a4504f2 0x1a0a1fcc6f3070a 0xc0c080991232) (w 0x19821fdc6f3015a 0x1a4c0bb88d30286 0x2b404c86750d96 0x74c221843f07f2)))) (q (q (q (w 0xe7c379801907f6 0x25fa0bbc003070a 0x19d416282b90366 0x110c21f83f9087a) (w 0xcac11b41b387f6 0x5dc36586930c1e 0x74c0d982690132 0x1bcc1cf801907f6)) (q (w 0xc1c28443087e 0x5de26b88ee8133 0x8ec4d981c3058d 0xa2414785f28367) (w 0xc125868283a7 0x60411486f3015a 0x92e37980ad1232 0xfe633580b90d11))) (q (q (w 0x12bc25484d70cd9 0x8ec1a4834f02b2 0x8dc148899109be 0xb1433285090a0a) (w 0xe141cf82cf0132 0xc321fdc0050496 0xd241a283c101e2 0xe1404c83fb1322)) (q (w 0x18c405e43fb8de6 0xb8c4938145017b 0xf0445b80bc828b 0xcac11b8665028a) (w 0xe7c00c809907f6 0x1412586f3070a 0x249c407868a817b 0x5161c282e30776))))) (q (q (q (q (w 0x22dc1fdc64309c1 0x267405c81450782 0xc4c1fe8a15058a 0xe7c00c8005017a) (w 0x2f612586f3070a 0x1a0a2c2ad0aa1 0xa4419588631496 0x3b433b8313846e)) (q (w 0xe141cf824b017a 0xcae00180990de6 0x92c21e82270d25 0xcac13486f3015a) (w 0x2f40768313017a 0x2641c286f3073e 0x26a40aa80a2817b 0xe8405680b90ce6))) (q (q (w 0x1b2c35a824b0d22 0xe1404c80bd0d02 0xe8204cc43d0006 0x2641c2818110fe) (w 0x164c4a38136817b 0xc4e15d88c68497 0x265a195c6170cdd 0xcac37943fd8576)) (q (w 0x19f413480a2889b 0x2b421e8003028e 0x1be2226c44d0de6 0x12562cc84330536) (w 0x172a113c269044d 0x2f422645b7851e 0x11cc0a3893a889b 0x42c00745bd84d2)))) (q (q (q (w 0x3fc0ee806b0b83 0x1adc0aa84331236 0x9a41d080ad0b7a 0x2f42268683006e) (w 0xe141db839b0132 0xde21e80030a42 0x91a04cc0b704f1 0x91e15080bd82d2)) (q (w 0x5da13cc1810e0d 0x1f0c0b2416982d2 0x26420b2c2b70562 0x11361fb8413082e) (w 0x1a322dec189128d 0x12c07b427984f2 0x59c40481a88097 0x97c12e82b10a36))) (q (q (w 0x3c167818700ca 0x2b406180cf0746 0x62435741a984d2 0x8842868903095e) (w 0xd241a78291047a 0x9e411983f9089a 0xdc20980030cf2 0x171649386ae889b)) (q (w 0x89c15c87151149 0x104c33c844d04d2 0x89e01b843d0006 0x9e4226c0b90cdd) (w 0x17242e7866e8b93 0x102421e82348b93 0x89c01b85c90d6a 0x26a40518680846b)))))) (q (q (q (q (q (w 0x6fa051c0ed0d02 0x49403d810d821a 0x228a2e4c29b0252 0x1bfc0518715045e) (w 0x1a044d481470572 0x16f42ca40a381da 0x51c15c86fd026e 0x19f42dec2690a7a)) (q (w 0x89c11a80030146 0x10f42de4227887a 0x72c2ea8160846b 0x142400d854f0b4e) (w 0x3944ff823d0482 0x169e00180b901ce 0xd24148891f0cde 0x11cc13c83f71322))) (q (q (w 0x16f601b8417044e 0x7ca2e7c62b0ce5 0xa3c2f085b302fe 0x88c25782c3057e) (w 0xd241a8834f0c42 0x3e411f862f0482 0x6c00085fb0836 0xe8c52b8329002a)) (q (w 0xe142de85cf0172 0x9e401b83f70006 0x19b20bfc22708e6 0xe7451441f3924e) (w 0xe8c180893c86a3 0xd141a480ed06a2 0x8f411086fe8603 0xd2418083c086a3)))) (q (q (q (w 0x11cc1fb83851322 0xdc20b822702fe 0x28a01bc2790522 0x10f400180371342) (w 0x1a0201bc22702fe 0x6fa051c0031342 0x1afa0bfc2b5055e 0xdc3624227924e)) (q (w 0xe450b85ac806f 0xe7c1de847b0032 0xe1436b86f3013a 0x22dc29d83a284f3) (w 0x19ca04cc3850132 0x91e0028665048e 0x26423e83430db1 0xef412381410133))) (q (q (w 0xe1413c84130dae 0x1e844fa4247806e 0xe141de803912be 0x27d437943018dae) (w 0x1b5c1c283bd0072 0xe141de803904ee 0xdc12383010dae 0x50404c88b48603)) (q (w 0x91c36b83bd0602 0x9da04cc037070a 0x59450d42478826 0x1c94340869101a2) (w 0x9de395867682cb 0xec180c2a30fa5 0x1c940b282770a7a 0x1614042870c82cb))))) (q (q (q (q (w 0x51c09281dd0536 0xd260f0856a84ef 0x9e4204841302c9 0x2660018099006e) (w 0xef436b8039048d 0xdc13c8099070a 0x51c056893a8133 0x91e0eb856c82cb)) (q (w 0x77213cc5170fd5 0x36c00741dd8216 0x1bf40c4863c8837 0xdc1c28707077a) (w 0x604346453b800a 0x1c94383453b8a76 0x8bc00745858006 0x3fc31e806b121a))) (q (q (w 0xe1439281a91236 0x161434481550cee 0x6a60018385077a 0x14ea2c2c5990d85) (w 0x6a601b80990352 0x171229dc2910b4d 0xe141de82e305d2 0x2640018679006e)) (q (w 0x169e07689f48133 0x8f41d182250bf9 0x169c2dec863070a 0x119c18f45a78522) (w 0x14ec4fa85bc8b9f 0x1e4a29dc0390522 0x27d222ec45d08a6 0xef42dec0390172)))) (q (q (q (w 0xdc36b83850ba3 0xa1c38445d38352 0x176e49386bc8bab 0x144d082e305d2) (w 0x1b5c1c283bd0a76 0x14ee01b81a90132 0x28c2d3c0390b4d 0xdc36b8385077a)) (q (w 0x28e0d480990a76 0x176c20485d51279 0xe417180ed05d2 0x28c1c283a30742) (w 0xdc36b83bd0b4e 0xe142e980990a76 0xba411340998352 0xef4001868305c6))) (q (q (w 0xde01b8099070a 0x6fa04cc2291219 0x6fa051c29b100a 0x3443bf41a9850a) (w 0x10cc0ee4227800a 0xb544e5453b829e 0xc39282268ba7 0x175648c8227800a)) (q (w 0x9322edc4f110bd 0x60438845dd8f86 0x12420c0c7810452 0x6042ea45e18b3e) (w 0xa0c1874181844e 0xf04019830a844f 0x5fc4f0428385d6 0x6060c0868c85d7)))))))) (q (q (q (q (q (q (q (w 0xf0649387ef135d 0x1c0a38325044d 0xe1414183a3015a 0x9a401b84490302) (w 0x11341d1400781da 0xe7c0038181070a 0x2b44ae4007870a 0xa0e0e5823a844f)) (q (w 0x13ce2ba84f3058d 0x1e00180070cf9 0x9042a781cb02c1 0x1ea40df45d58522) (w 0x14c42ea45e782fe 0xe740c080370006 0x177c22285fb05aa 0x112c2248329062e))) (q (q (w 0x13ca2eac007006e 0x70414885750bb6 0x1c540c382eb054e 0x176e41982c685d7) (w 0x17b60c08747006d 0x246c361853b001d 0x2b4113806b029e 0x17b421e82690de6)) (q (w 0xbac37942278baa 0x191449d80ad114a 0x14c43d385f9028e 0x60429083b70736) (w 0x89c134844b0892 0x288a175c037088a 0xdc222844b0892 0x14ec0b286f28a77)))) (q (q (q (w 0xe6c134822705d6 0x5960038521076e 0x9040e5801b02c1 0xe74113c2910a9e) (w 0x1c298879b0bbe 0xbae00180370302 0x8cc17588b50589 0xdc298854902ca)) (q (w 0x1a162c3850302 0x1bca003c2c50a76 0x5940c08007089a 0x5fc14d8348800f) (w 0x144c28d8261056a 0x1fbc15a88c482cb 0x19f2162c6350986 0x14e2003c003000e))) (q (q (w 0xe7c05980bb0f3a 0x176411342eb8746 0xbac298839d0a72 0xef401c87f90696) (w 0x2ec3af4227870a 0xe8449c82730166 0xe40f882270e72 0x1b5436b83bd0ff2)) (q (w 0xdc00183850a62 0xe8a113c0070302 0x6041c286d70ba2 0x89413a4273800e) (w 0x14dc49e85ad051e 0xe1453f8a5b0556 0xb5442480390652 0x2184100427585d2))))) (q (q (q (q (w 0x9d452d82ab116e 0xba416a832914fe 0xe141de8037137e 0x8060c080070dae) (w 0x9d6139822708e6 0xa3c1128161047d 0x1b6449e85ad0bbe 0xe740c080030402)) (q (w 0x26fc16a86d70072 0x1c1c283bd006e 0x3b413982270007 0x89e3f985788403) (w 0x1714205864b03e5 0xef44df82e305d2 0x9cc19482d5070a 0xdc00382750402))) (q (q (w 0x1c53386d6806f 0xdc1c283a1116a 0x27d41d140378302 0x2840c085a70006) (w 0xe141de8039000a 0xe00380370dae 0x60400189f50741 0xe141de80390142)) (q (w 0xe00380370dae 0xc22002c1c902c1 0x80c3f74007864a 0x2792050c25f006f) (w 0x32406d800f030e 0xe1440741819232 0x8062cb86f883e7 0x18d2139c1471235)))) (q (q (q (w 0x97c26c86e7006e 0x1a3201bc25d0a36 0xad449a41818302 0xbae0b387dc84eb) (w 0x60413582630d1d 0x50c38541818006 0xd2627281be864b 0x3a1cfc5990a89)) (q (w 0x2554251453980ca 0xb44aa453b894a 0xc7a2d3c4a50946 0x9322e2c4210862) (w 0xa7412645d1852e 0x17b627e85948bab 0x14743ba831f08de 0x17ee2cd85268be3))) (q (q (w 0x23822fec2e10ec1 0x13dc18f45ff8866 0x184623785ce8c03 0x1daa2edc2ab0bb5) (w 0x131a30ac2910efa 0x62401b461789da 0x188e45b83168c43 0x27fc3b582cf1129)) (q (w 0x15bc2cf46278522 0x18b627b82fc8c57 0x18c609b89470b29 0x145c15c84610296) (w 0x160c12f463d8dfe 0x1b2431e8189135e 0x240a315c0030c56 0x16541bc8517054a)))))) (q (q (q (q (q (w 0x43c4a3835d063e 0x52c09a8137091a 0x6aa31ec2b908c2 0x8b40df81670ee6) (w 0x13dc27c8261139e 0x135c0c489af0b06 0x167c31e8927092e 0x10241db839b07de)) (q (w 0x18ac13486710f22 0x18ae00186c70302 0x189a00dc01b0ca1 0x5fc4e2463d8a62) (w 0x136c31e81670c97 0x189a31ec66f0302 0x20542f381670efa 0xfa431e86750172))) (q (q (w 0x9ac4b5848b0902 0x60414884db0b36 0x174c1d146278c56 0x189e31386c28c57) (w 0x40403683250cb9 0xedc1cd83eb028e 0x1f8c05680030d66 0x1e8414884130ce2)) (q (w 0x60400186c70d66 0x104c3a3463d8c4e 0x97c2c186e68cef 0x3a340c189121a) (w 0x136434046898fda 0x1a2e0a389d68d03 0x3c19b806b0361 0x146c11784a50946)))) (q (q (q (w 0xec0b386ff131e 0x18f413584db0b42 0xedc1cd83ed0c4e 0x189c31e84db12d6) (w 0x189e50784e08363 0x1b0231ec4db12d9 0xacc3d446918006 0x1b6615a82608567)) (q (w 0x253a372c1890782 0x23820d8c6910362 0xb8c30b46f988c2 0x26c428982ea8c2f) (w 0x1e4c2b547058ad6 0x3941c2862a8e13 0x112c224875c8c57 0x18ae073862a8e17))) (q (q (w 0x1c46222883d0d91 0xacc14d80e9037d 0x10f438840e98626 0x6c42ce86b08567) (w 0x10ec17043138d22 0x1a2c15184a90e0a 0x192c26d816709ca 0x165c135839b0cea)) (q (w 0x6043688705888a 0x18ac18981b10d22 0x1c1405c843f0886 0x6040d886910626) (w 0x1ae440383bc8303 0xedc337826f0c42 0x6c43488597070a 0x15243e541818302))))) (q (q (q (q (w 0xedc1cd863c8627 0x604076859d0c43 0x1aba0c0c1b10d22 0x253c34841b18a56) (w 0xd4c11e41818302 0x18f643888a686a7 0x202a368c7e90d5d 0xd9438c470586e6)) (q (w 0x1cda388c53d0b1e 0x1c66007851b0a32 0x42c27287d50fb9 0xd9c1b2870f0bce) (w 0x1c3e24b84d509f6 0x140c17e81ff0f79 0x284458470f8e1e 0x97a050c70f0322))) (q (q (w 0x1d8c3dd470f83fe 0x20040df472582fe 0x1d1e10284008e6f 0xc5625083150949) (w 0x1fda3a5c4f90985 0x63439b41f983f2 0x1d1c262473784c2 0x8b412986e7037e)) (q (w 0x6fc3db874a8e8f 0x1d7621385688e97 0x6fa39bc17f0e6d 0x73c251475f92ee) (w 0x109c2b547739246 0x9b41f6477d8a7e 0x19b23c3c5290a4e 0x5fc42a479b8362)))) (q (q (q (w 0x144c297863c8f53 0x1eae27c89308c7b 0x20f22a2c5010a89 0x5fc30147b7887a) (w 0x5fc28d87468f77 0x4f407c47478f76 0x184441e405980b2 0xd262a083488f97)) (q (w 0x2084272829b10f9 0x1d7a3eac8d50576 0x1d7e2b584e502fe 0x248a400c4e312f5) (w 0x214a2b2c5650a26 0x202e33788058282 0x13dc40085cf01d1 0x149c459872d01fa))) (q (q (w 0x1ae2074c53d09aa 0x202c07480fd8d9a 0x1b12293c3850d8a 0xe1419580fd01d2) (w 0x1f5436240e98a4e 0x13543c34527887a 0x3a629380e88b9f 0x149e18f829b0eb9)) (q (w 0x22cc40084f709f2 0x1b3433d475d8a7a 0x1f523aec3850eba 0x3a4341875d087a) (w 0x1d761f488dc81d3 0x3a436289a10d61 0x14f4400852681d3 0x125c1e484f909ee))))))) (q (q (q (q (q (q (w 0xd242b6452789aa 0x15121a4c29b0ad2 0x1c444c045458e22 0x1f561f688dc8f0f) (w 0x173e1db839b0b9d 0x173c222838501f9 0x1abc38586cc9017 0x3a42a4880b0b9e)) (q (w 0x12f43de470b870a 0x20860c686d89017 0xa6c0bf818d1015 0x10cc40085691346) (w 0x2417083149017 0x1ef427d84e305fa 0x6e40c687f70aca 0xe6c26a84970692))) (q (q (w 0x1c2c2b2c433076e 0x139412387dc906b 0x16d40e98632848f 0xc2c07380e505aa) (w 0xba402f81e5101e 0x1ae4337834909a2 0x6c2319c433070a 0x554247843d0d9a)) (q (w 0xe14219863307d2 0x6c6385883508e6 0x18ce1db839b0fa9 0xe1435883810d71) (w 0x1f5607485cf0e17 0x1b343cd45658aca 0x10cc0aa848f087a 0xfa423980b9070a)))) (q (q (q (w 0x6c43ea85650656 0x208428b880a8363 0x159631984330692 0x15942e7c75d0b9d) (w 0x198c31581f28acb 0x19e422584490a56 0x159433d83810d9a 0x14ae07481b1070a)) (q (w 0x159605c85cf0cc5 0x10f41f484331185 0x19ec1c086cd0cf2 0x14ac05c86630aca) (w 0x3a61c280e90362 0xedc13681470141 0x19bc050c6b11166 0xe1407e86b1100a))) (q (q (w 0x1c2a07ec6b1088a 0x167407e832b0142 0x19f407483130b2e 0x3a621983488143) (w 0x1fda050c0a10d19 0x13dc3a240fd89f2 0x109c21d831f0c22 0xae431841b18a7a)) (q (w 0xe0603e833e8627 0x1ea2213c15b0475 0x125c12383490e8e 0x5fc42a886e8a57) (w 0x156606785588acb 0xe622e7c51714bd 0xa14054c0a90806 0x682142c22d0f06))))) (q (q (q (q (w 0x8144e9440380a2 0x69a044c08d0112 0x8a406a41a783ea 0x18ae134871481ab) (w 0x263a04cc2630131 0x52c506463384d2 0xee134803a8cf7 0x2802340c26b0d01)) (q (w 0x7f4044470b88b6 0x17c628b85f08113 0x37c12784391141 0xf7c385424f8542) (w 0x77606181dc8e17 0x1d7a2f8c2bb0be1 0x5b40bf47158536 0x7ec39287da8e8f))) (q (q (w 0x1ae2050c0a104ce 0xbac0df41fb89a2 0x1c9638a85130a82 0x1d7609e805b01f1) (w 0x102432581b90e49 0x1bce05084db0de6 0x982162c1890589 0x2342d7475f8a2e)) (q (w 0x138c3748137026a 0x60c15a875f1332 0xa1c219814b0e4a 0x3f40d88724811b) (w 0x1e6e37986c08363 0x5fc046890f04c1 0x132c0c4849705d6 0x179a046c6f30d22)))) (q (q (q (w 0x4d22f3c17f1022 0x2843604135821e 0xa1442a81be8143 0x17b2379c2b1092e) (w 0x4022f6c46f0576 0x13dc1e447a980ce 0x12423eac49709aa 0xddc248480b8296)) (q (w 0x188631080a0906b 0x16740c084cb1055 0xbaa310c0a10c42 0x9cc325868b0e32) (w 0x1884137879b015a 0x2840c084cb0142 0x60611686f28143 0x1b02139c4fb05f9))) (q (q (w 0x1df418f40a18142 0x19e426786ae8c43 0x198c267866c8c97 0x1bce269867c8d17) (w 0x6fa38cc32f05c1 0x139431041818302 0x3f429e829b0302 0x107c22a848e8303)) (q (w 0x28437980028c43 0x1e6e28d825a8efb 0x210e3fb82030c05 0x15e242ac0030996) (w 0x146c2768261054e 0x1d4417184c5098e 0x9a43cd44c7888a 0x217e28985688af3)))))) (q (q (q (q (q (w 0x96428d822d0e95 0xf0212cc1890562 0x9840c088718406 0x249c4d783610312) (w 0x8fc3a586928303 0x138c0c08221045a 0x131c0bb84a102b2 0xe6c1db8729059e)) (q (w 0x125c1758189070a 0x1df405080030996 0x1ac40508003125e 0x19d407e87248303) (w 0x249c4d78361136a 0x60619581808d27 0x132c42a82590781 0x132c24b82eb0006))) (q (q (w 0x1df413480a10006 0xc0c0892f04b3 0xa244d941818142 0x2343be4725836a) (w 0x1a3412c81810656 0x2360508003125e 0x1df40468a1d02d1 0x289c0508003125e)) (q (w 0x8fa046c77d011a 0x39c1df40a1844a 0x60651582c882d3 0x1b0434d89210d61) (w 0x25c4198831e84b3 0x962198c6210926 0x96626a808d100a 0x1b021dfc3770919)))) (q (q (q (w 0x966337867d04b2 0xb7c376802b0769 0x1df622285ce8c43 0x1e5423d87b70d05) (w 0x14f431b86f08f2b 0x1a0c3be89a28c6f 0x1eec3ca84090c6e 0x964290827110a6)) (q (w 0x23434d46838282 0x1c523bec4390de3 0x1ede0dc87958a2e 0x1484138860304b6) (w 0xa1c11e868c8c07 0x88428b84e50ad6 0xae42d1485584b6 0x1df43dd885510fb))) (q (q (w 0x1484138868308e6 0x1e5412e468384b2 0x4a406e800f0322 0x1e560c681be8efb) (w 0x219a341c6830cdd 0x214c33e48558416 0x1eec0dc80e890cf 0xd2243fc69701d3)) (q (w 0x6e41a44895831a 0x9c443f87bb0872 0x21f4301487f8a42 0x1df2301c5210872) (w 0x1eec0dc865b00f6 0x10ac3dd82a30e82 0x9c409d813d0c06 0x57452c46038a42))))) (q (q (q (q (w 0x21fc301869a8efb 0x964433808d0d06 0x1d406e812884b3 0x1a0e04381368c07) (w 0x219e27182d9094d 0x25b212cc2590cdd 0x2341db869d09b2 0x228626c882a90ff)) (q (w 0x6241358681006d 0xace45082b28d03 0xa9c13585770d91 0x145c0c4875f121a) (w 0x15a4159853d0a5e 0x16543ba86008567 0x180627485a30c22 0x6fc43385f10b45))) (q (q (w 0x15ac11f81590c02 0x88428d851d045a 0x62443e82610ebe 0x10e415986810566) (w 0xc7a159c25910fe 0x9822f8c423086a 0x180611e82210fbe 0x1802308c91d0355)) (q (w 0xacc14381890282 0x1cb401b42b384b2 0xacc35984d904d6 0xde34682590312) (w 0x1fba159c59d1141 0x145c26186351042 0x624300c56910be 0x21f624b82c48fbf)))) (q (q (q (w 0x259a159c2b30d81 0xacc01b487f8312 0xaac2db403784b2 0xe2c36d823d109a) (w 0x21244d2850f0a0e 0x11ea159c445098e 0x240c21e822106a6 0xacc350853d107a)) (q (w 0x23434286970282 0x62421c86008567 0xace0c482b312de 0x8f411088210535) (w 0xace34682b3050e 0xacc29081b10b45 0x98201bc259006e 0x15cc15384ed0dce))) (w 0x111426385070db6 0x363 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66527433515093),(2,1315084628981489668),(3,468425493705179204),(13,3136216737647807332357),(14,8117540273316546420869),(27,5132024103725832068527566136483860),(29,140199276650649),(37,144128933447737351),(44,22541666254865),(56,92369178460297),(57,11879645328),(68,1040455773099253903),(70,16979255381),(76,15503630505),(79,200118431744061),(80,29139474219027),(81,9335043388884110278804),(84,117661972979867),(94,12617949353),(106,12147957893),(116,1153060608331751608),(119,88255421988844984502124548),(126,140203303690415),(130,7969822200040766210183),(132,138003206561990),(134,11678351515),(136,1121523314164293729),(154,122060489080992),(159,53332622385169),(162,563000534983155748),(178,9335074939369866657940),(180,423386199231766535),(187,127006747730084),(190,2140029502325107515398),(191,1564844),(192,1819524072472936480),(194,137454121820307),(204,8560172024453847810101),(205,1153060609606779054),(210,382835108740366361),(211,126455716831369),(212,75564874335436931207626906),(216,8560329672983143260247),(217,18740564052033868079972358),(219,88859885128367218314510359),(233,222105442885678),(234,9445872497403912134830),(238,999920074293977235),(240,1067474069577007252),(247,1153061709319749852),(249,56630687997974),(251,105015844151461),(252,127558852419759),(253,15435898921),(256,1148557009912299708),(264,32988368936977),(270,15034097808),(271,1148557009912176828),(275,314467903286734918135088365612),(277,14429888659),(280,8707709976289488437393),(282,1148557004543041631),(283,68726725247029),(291,9445872504003532390573),(293,9445881510103006822560),(295,139102516609205),(300,76473081297127651217694740),(313,8818584116408188526726),(314,1153060609606779071),(315,636378258548729271795756204177),(316,1153061707440439475),(318,1135011022027194523),(320,124258908332187),(321,490925348289396781),(322,75566202618122521378521275),(333,16980091054),(338,113260906021007),(342,67623992074276),(344,17114325164),(352,1153061709319823535),(354,76775349875234927461867680),(373,1139538264241578153),(384,139104999932077),(393,1148555359369805984),(394,76473118397796776538341508),(395,224306412503116),(402,6510313489),(405,98966247743509),(408,77380587521268441148989600),(420,140754468700334),(422,38387453479846891496267846),(424,1148519064076197908),(426,9445872506202488479932),(429,139654017458350),(440,563003284902903825),(447,68725181653069),(448,8707854109071898083473),(463,1148557009174143166),(467,77380439978837199902269574),(479,68010268698602297288294545),(480,139653480300713),(483,436895898602676292),(484,9408961004756541432034),(485,99516876472454),(488,118761685926095),(508,8264952076524132671509),(509,224307687555116),(510,1148555359436914863),(512,76775054650753708889211022),(513,468400752277372935),(515,16980336855),(525,99515802730630),(531,270245118056177705),(550,83568588398613),(551,4649007398023202455628),(558,1148557009107034335),(586,140204712927406),(591,140754468642997),(598,140199880655001),(600,554003234286264358),(606,123708749963454),(633,110621398517228526578942012),(659,1153061709319971047),(661,5192925808547903022040315607040160),(668,761192459464155268),(669,1044959372592316548),(674,9445881522747927412910),(683,136904768684185),(684,8117414157133347430533),(689,9335070436322008604836),(690,9335115477817450971308),(700,124807321821337),(702,572010485164728352),(703,936832844864536709),(706,141304358772860),(710,1153061709319880926),(723,1044959372592316565),(724,4686022489958167199788),(725,216055242866692),(726,108099036648620036),(727,13826097307),(728,238708374114467845),(729,213858904293420),(730,222652312633348),(732,224851335888900),(733,945855437886095507),(734,382845004546236437),(735,3252501),(736,10402971780),(737,3350805),(738,15101305038),(739,3252503),(740,9335043388883304874129),(741,3320765255823988736044),(742,1841985443277717510),(743,138001058357342),(744,842272648067317908),(745,3320796782121629925382),(746,815249400700108948),(747,3219749),(748,3252517),(749,69827176136751),(750,815249400767217812),(751,3350821),(752,628949711434207393823413895328),(754,3252519),(755,122057334718609),(756,3350823),(757,216057927548972),(758,140204511453359),(759,217707194990636),(760,139103053717710),(761,222105241501740),(762,224854020571180),(764,216060075294796),(765,1148554809748234456),(766,9298203972522206658692),(767,1153060607929073880),(769,8117526762517664243845),(770,3320792278522472734724),(771,3252549),(772,3318085),(775,222657145061452),(776,628945781834912238386288033928),(777,17114800180),(778,68726724927508),(779,1044962118283944007),(780,3219805),(781,3542180230654153293840),(783,563000536124137532),(784,8560307184677793996933),(785,27204041026120535947534340),(787,490934144717930540),(788,3318109),(789,104464947290247),(790,9408915964910768808070),(791,54429382639636),(792,9408965503957450866848),(793,1044928033289609351),(794,1044962122311188649),(795,1153061709319733421),(796,140200082030764),(798,75869282704328803736100958),(803,1787976885586771972),(805,8486511172590022500448),(806,990909030103941189),(807,3136320334185749331972),(808,382843355748802580),(827,572025878663045173),(829,123709488275664),(832,141303956168873),(833,999912929481719953),(836,896317492863058052),(837,8486258962214796730392),(840,136346421878869),(841,76473118420299929388826648),(870,56631157776466),(871,1139548160517644476),(872,9445854485204156858464),(873,12752191669),(874,69827377741886),(875,51682885672982),(876,11946811558),(878,382838957635182617),(879,9408812373322977894598),(880,56631157776406),(881,563003286044188704),(882,139653480333481),(883,1071984270166614182),(884,15101321420),(885,51682885394454),(886,1044959372659425413),(887,633901773859697305627943149716),(888,16980279383),(889,11275280489),(890,99516071190662),(891,32988100558865),(892,1153061707440685272),(893,1013428673683030152),(894,17114267814),(895,17114267826),(896,136904298914002),(897,572017632124526662),(898,468427692124217361),(899,17114267829),(900,9335178522164786217148),(901,1040455223410622617),(902,104463940657294),(903,131404391710895),(904,1153061709319626942),(905,117110136283270),(906,139104999932078),(907,83572547723273),(908,116562259910788),(909,118757524668552),(910,84122639433780),(911,1139529467276443796),(912,121510666346702),(913,14832804046),(914,2176954518968452923398),(915,1044962122310688903),(916,47834460618772),(917,16980025497),(918,1148557009912398008),(919,14161477798),(920,387322213545590788),(921,1148557009979449525),(922,999903583565783182),(923,1126026913053556908),(924,69827377725500),(925,127558517137613),(926,1044959373397991630),(927,563003285440167968),(928,1745043),(929,8117549295912521187534),(930,140204511707358),(931,12819275941),(932,136904768659609),(933,77077581330138582339649705),(934,201766424133708),(935,4095636601008770613294),(936,572010484829143110),(937,66498890031595287384555590),(938,136904768675993),(939,122058542555278),(940,828761849185075333),(941,3837386660635610390535),(942,1677885457),(943,16845881510),(944,1135034664614461636),(945,139100905971886),(946,130300517498933),(947,67707446749695258907492488),(948,68010194893611054185111712),(949,68727664902197),(950,9298203972522273767557),(951,101167217803412),(952,572010484829167686),(953,8707908162161353302184),(954,140202498285778),(955,1139538264241840292),(956,7674768860557446594696),(957,71333560125763488272449669),(958,727940178934488086356751859717),(959,12349513876),(960,12147925126),(961,137454121795771),(962,120960776315013),(963,77380661434348274802327742),(964,69827377856604),(965,122060220833945),(966,1139534965237235890),(967,136903694426260),(968,563000536660877337),(969,139104127500494),(970,127006076666023),(971,1153058409375523029),(972,140204578291884),(973,15235268792),(974,218254266122244),(975,122058542620814),(976,563003285439946777),(977,53327991832584),(978,1144052860663316653),(979,563017029469773901),(980,7969714099905478402181),(981,9445881522747994398892),(982,490941842641748012),(983,4058752127208035762198),(984,104465954095276),(985,53332421550148),(986,127558852591782),(987,139102986330285),(988,468418346409599001),(989,15503655084),(990,136904701427878),(991,468412848717242393),(992,217709342736460),(993,12685058222),(994,68725651431484),(995,563000536661000252),(996,77077544414117043620905126),(997,140754603188428),(998,851279296895164548),(999,990895282853150867),(1000,382835107532316680),(1001,1139548159443697837),(1002,140204444541135),(1003,140202833797333),(1004,891803995416363143),(1005,16711663797),(1006,1139538264241578148),(1007,633902076238757693119887016105),(1008,7674638263316085088398),(1009,563000534983155732),(1010,118761685827731),(1011,8302021209458958532742),(1012,140754200355000),(1013,1153061709118447806),(1014,109413756452999),(1015,139654017376430),(1016,8117414164280978440340),(1017,38387490413869084560539692),(1018,468430992404308006),(1019,130857454854319),(1020,69827377872990),(1021,972878685320454277),(1022,136904701575352),(1023,127005942497455),(1024,140754468946125),(1025,123709958054101),(1026,53329065615380),(1027,14362140743),(1028,1017921279804940452),(1029,1153045214564942032),(1030,127005942497415),(1031,56630687973398),(1032,999903582626250897),(1033,9664077865),(1034,122058140147872),(1035,1135006621832806424),(1036,97318457376933),(1037,9335065929974743187604),(1038,9445872513899606802629),(1039,69827377872958),(1040,15503605935),(1041,17114243225),(1042,572010485097603104),(1043,1153061709319692478),(1044,3099287204209620992004),(1045,140754200363177),(1046,14967038156),(1047,22542136057878),(1048,68725651243067),(1049,69827176046639),(1050,77379554490089513927573649),(1051,103366241058964),(1052,3837107434709061795847),(1053,109408386940936),(1055,68725651152941),(1056,8389361723),(1057,1044962119492427948),(1058,382828510462550021),(1059,1135029716073300092),(1061,990910129817288852),(1062,572024229395554336),(1063,69827377455136),(1064,108312969494662),(1065,22542136057876),(1066,69822142816288),(1067,77078319285482020820205758),(1068,122604070346814),(1069,127006345150599),(1070,105011884277854),(1071,1153060608063275196),(1072,1837529677708247086),(1073,68725584339004),(1074,222105241526313),(1075,1139534964834541732),(1076,567488191557648428),(1077,122060220833990),(1078,38386863166017186210103340),(1079,1139540462862188716),(1080,1144045712495337641),(1081,98967322140813),(1082,108308875231240),(1083,1824027674583752780),(1084,1783495277937418316),(1085,1004420928631717972),(1086,9371990951566494736544),(1087,8560329705974331154566),(1088,122060220809287),(1089,68722698330144),(1090,846776247694688389),(1091,1040453574210543748),(1092,6493974569610130817159),(1093,468427692862636064),(1094,959370086871089316),(1095,468430992672694351),(1096,9335065929974743072916),(1097,123709488251033),(1098,1153060608331710631),(1099,1153060609606516909),(1100,972895729361166471),(1101,8486475169637500248198),(1102,972878684850626695),(1103,55615273738284145050394711),(1106,10268876934),(1107,9187550532977523703905),(1108,56631157776469),(1109,828750302635237509),(1110,136905037242564),(1111,118761685950662),(1112,136904701427847),(1115,1842020078028251140),(1116,12349513901),(1117,563003285842878496),(1118,68725651120160),(1119,137454457340082),(1124,544974042382540808),(1125,1067452079008948356),(1127,1139548159443837116),(1128,136904097587413),(1131,972894631594926228),(1132,53330475032593),(1133,1076417492459208774),(1134,140754200355032),(1135,1013428677844263047),(1136,1153045214564942040),(1137,118761551241352),(1138,999917328870793351),(1139,1139529467276443801),(1140,138003609223383),(1141,990910679572709523),(1142,16913375373),(1144,1013422626436186257),(1145,138554371571901),(1146,122060489294039),(1148,14698610903),(1149,11946737727),(1150,12349390995),(1151,8560239617486827618436),(1152,1013428675763445908),(1153,17114218662),(1154,17114488998),(1155,1648386740299874343),(1156,9335065929974743187652),(1157,1148557009039925461),(1161,200118431686700),(1162,76775608134158308070506662),(1163,9371990951566763212966),(1164,12148088980),(1168,1139547610493493461),(1169,8707908162161353261224),(1171,15503769769),(1172,1842018980395655174),(1173,563003285440069692),(1174,117110136324243),(1175,15436030057),(1177,1013431972284997774),(1178,9445872513898734149806),(1179,1139532205316579349),(1183,1013431976379072665),(1184,1017926228882333860),(1185,1148555907514613893),(1186,563000534513369133),(1188,53329065615382),(1189,1148541614467629209),(1190,954875284410507429),(1192,1139538264241643693),(1193,490949539357368390),(1195,9408911456363406213310),(1196,1148554809748234424),(1197,572025879535558743),(1199,563003285574426644),(1202,131406002446470),(1204,1153060606586691772),(1207,1153061709319676092),(1208,9445746396616225054880),(1209,12839492372788973043793),(1210,4685909891720273322016),(1212,81917173448740),(1214,1139534415213011092),(1217,56630687506451),(1218,5192910944804581875748044407046296),(1219,495453140528414807),(1220,544757998046166471821327204422),(1221,1148557008368713906),(1228,1139548160517742780),(1229,1148541614467727558),(1231,123709689569425),(1232,17114833121),(1234,53332622811168),(1235,136903760969752),(1237,191870819483724),(1238,37480131907821365780660300),(1239,15973802153),(1242,16980353230),(1243,122060287959187),(1244,1153060608667254963),(1245,12148138137),(1246,3542193746401240399948),(1249,1783478785128718412),(1251,1148555359906676908),(1252,8744770122914773704864),(1254,572025878663061566),(1255,117661570228361),(1256,459421593857802316),(1260,828761847977156744),(1261,9187491977934352736390),(1262,999917878961963174),(1263,554003234286264407),(1265,105011749494832),(1266,12349513894),(1267,224854221955118),(1268,572013783833829438),(1269,53330475089945),(1270,68723033800724),(1271,3837161484502867968005),(1272,68726725238869),(1273,140754603163873),(1275,126457663250599),(1277,69827377856572),(1278,257522661627091286292695138308),(1279,382843355748802585),(1281,53330340872217),(1282,126457663250575),(1283,68723436593188),(1284,572024229798330447),(1285,572024229798355023),(1288,3173078699497383575556),(1289,468427692728123400),(1290,68726725271643),(1292,68726724976693),(1293,12752167081),(1295,77078319285482021759746238),(1296,47830903496711),(1298,436895898468458528),(1301,222109872152620),(1302,8191282214715092369552),(1303,13429792686196140769324),(1304,34088887328785),(1305,628949711434207393823413960864),(1308,563017030140862524),(1309,14094074003),(1310,14429618323),(1311,122060220711091),(1312,999917328065347750),(1313,391835709247488007),(1318,123616465476733266517180420),(1320,8486502177488550289568),(1321,1148544363917623464),(1322,572025877991931983),(1326,1044962122311188615),(1328,468400752277233669),(1329,11946737790),(1330,1135008823070654488),(1333,1135006623040782460),(1336,891803995953307783),(1337,1144053405720756248),(1339,108099036849946628),(1340,29140078329876),(1341,29140078370836),(1342,4021858607171692167176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610296,get4 s2610296 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610296 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d40ac83610c21 0x88428d86e7047e 0x144c49a423f8312 0x8fc393887e8567) (w 0xedc11fc6e50a36 0x131e43889ae86a7 0xeca1a9c9a106a5 0x12f40988337022e)) (q (w 0x1b9c4dc8635040a 0x5fc410851b0a3a 0x6240a582a30536 0x268421587df0856) (w 0x18064d086e48b6f 0x120437483371211 0x146c28e856b058a 0x268421586010a2e))) (q (q (w 0x45c40d46018296 0xb1410284810262 0x159428d851d0dce 0x1584151829b02fe) (w 0x10ac0c4814b0c02 0xd4c34285b71342 0x18dc3d542c5811a 0xd4e2158599092a)) (q (w 0x135c01b82c504b1 0x135c11f403784b2 0xdc332856f076e 0xd4c33a423f84b2) (w 0x23401b8667047e 0xac41168260847f 0x62426b81b0858b 0x1596111823c892b)))) (q (q (q (w 0x19ac24a84d70d25 0xde01b8259047e 0xb3211fc0cb0f9d 0x96614782410386) (w 0x16de2ce83e311b9 0x66e16084390335 0x15bc160c4d710f9 0x14aa300c43d0296)) (q (w 0x131c10287df0e6a 0x10e426b89af0782 0x15bc1db843d0c02 0x14bc42e875e8783) (w 0xb8c27687028a57 0xf061e08927135e 0xc7a300c2130345 0x9c4074461185b2))) (q (q (w 0xc7a074c3c10d62 0x3a434d43c19002 0x125624a80e9811a 0x145428e87ff0e29) (w 0xedc1f884390e3e 0x12541388473015a 0x23434d80e9006e 0x115430883b481d3)) (q (w 0x21fc17c8481092b 0x125c26b89270582 0x10cc2b783b70296 0x15bc2d18037015a) (w 0x9cc26242c181d2 0x22c0c8804684e7 0x1844007807105f2 0x8fc1d9807f00f6))))) (q (q (q (q (w 0x28c28a853f0252 0x52c40a87150536 0x120422f849480e3 0x9c421980ad00e2) (w 0x3a42b785a30582 0x1c6046869b006e 0x20aa03fc18d0a55 0x1ac2051c4d90d02)) (q (w 0x1c52074c0710b6e 0x6c431e818d0872 0x3a4038844509aa 0xaa443240718de2) (w 0x1ac2074c2cd0592 0x9c2160c6c506a6 0x147412d89030312 0xd4e1f8871f0572))) (q (q (w 0x1be2160c0710581 0x1a5c1f785990866 0x2341db82c10d42 0x14f40cd42c180e2) (w 0x125603886c48337 0x2b423983b706a5 0x1a6c01b82c1092a 0x165c0cd4037811a)) (q (w 0x149a0cdc037092a 0x2340cd86a10b2e 0x172201bc03700e2 0x143c11d40718292) (w 0x8ee06980368337 0x1232160c2691201 0x13241b5861106ca 0x404024803f061e)))) (q (q (q (w 0xf941da82cf0322 0x8e011810086a7 0x1b0400786f306a5 0xed40aa82c10046) (w 0xebc1c883930a32 0x1d7a011c3e50856 0xb062b48349056a 0x1324087836508e1)) (q (w 0x224200870d026e 0xb04151829b02fe 0x10e40a3889502ca 0xdc01185a3076e) (w 0x20c04940238476 0x8ee056864c82cb 0x1d22160c5f510c1 0x8e01b802309aa))) (q (q (w 0xd4e21183910759 0xef2200c0c7001d 0xe4428f44238a16 0xf941c888e6892b) (w 0xf940aa897089b3 0x63c17c84c88a4f 0x135c3a5452b89f6 0x172628a89088b6f)) (q (w 0x18d640987170345 0x18de1f1842b0ddd 0xd4e29f881d06a5 0xd542b484990b91) (w 0x14541e043558856 0xb8224cc6111212 0x16a218ac3150632 0x14de1c585370d9a)))))) (q (q (q (q (q (w 0x1d7a2d4c05d0c01 0x15dc3fa82a702ea 0x1b340cb819a8b93 0x7d413041978fea) (w 0x18061b9865a8337 0x1b1429e88010f95 0x25d429b860e8c7b 0xb2423e89a51456)) (q (w 0xa1c22282cd041e 0x18400745378cfa 0xd642bf809300c3 0x4c4087811b08e2) (w 0x2142f3817f0e82 0x196c21c82a30692 0x4ec0a081430cde 0xedc31e856f0a6e))) (q (q (w 0x4c64b786c48237 0x14bc03f85c90d71 0x13942a081bf088a 0x11ec204856d0ad2) (w 0x1fe08d8131088a 0xafc40381970615 0xecc2bb86b9059e 0x14bc29f831f0a56)) (q (w 0x1a3400784e30a2a 0x8fc2b6856910be 0x127c2ac80d30692 0x50c337865b0872) (w 0xedc03f813b0282 0x46c09884450cfa 0x1dfa03fc6b10de6 0x26ac20e411b84ca)))) (q (q (q (w 0x14e02985b08263 0xba428581b70785 0x63c00741978d9a 0x22408587c90afe) (w 0x1c413b81b9037a 0x1b3417186b9092e 0x26b432d838b077a 0x26941b5837306da)) (q (w 0xedc2a4847b08fa 0x2260698439011a 0x196c03882bb1021 0xafe0a38373047f) (w 0xba403883fd0d71 0xca402e83090cb6 0xafc23f81311426 0x22421e8443087e))) (q (q (w 0x14f433e843901a6 0x11cc03f808d0a92 0x11cc03f85210b46 0x4c6043879e8113) (w 0xb320d3c1a704c1 0x1b3c03e82871026 0xc7c30884e3067e 0x26b41fa87150bda)) (q (w 0x19f42d1853d06da 0x1fc290808d0a92 0x11ec20489a508e6 0xed21acc47d06d6) (w 0x3dc05683bb10ea 0xedc1f8805f10a6 0x10e433784730a42 0x22604483590cfa))))) (q (q (q (q (w 0x184418f84e30701 0xdac15f846f08ce 0x3a15fc0d30872 0x9dc3b3810b00ce) (w 0x1f242f6818f03ea 0xb8c40386b9092e 0x6f404282bf1312 0x10e406980710372)) (q (w 0xedc2d1865b0a7a 0x50c239807f0a42 0x2240a0866f0112 0x10e4069823e80cf) (w 0x50c03385a3087a 0x1fc29080890276 0x2240a0866f08e6 0x18644b940678de6))) (q (q (w 0x1b340cb838b0bc6 0x34c0a980fe80ff 0x22632d826900da 0x2220c7c47d06e6) (w 0x226033818f0286 0xc34184801505ad 0x63c30389c2831f 0x8fe184832903eb)) (q (w 0x8d603382350111 0x1b1211fc23f08fd 0x2260448235088a 0x16e200bc01702c1) (w 0x19ba11ac0b5015e 0x98c12742778112 0x8fe174823e857f 0xd6628583b9095d)))) (q (q (q (w 0x654046854900fd 0x1ae423d847d00ce 0x6da03fc089006e 0xeec45b80130c5e) (w 0x6de2f480f301f2 0x6dc05a80af1499 0xd6448384b2836f 0x19140db850b0772)) (q (w 0x8fa0dbc5f9062e 0x6dc1b7807f011a 0x110c2228067032a 0x1a3413b807f087e) (w 0xafc04480370d72 0x1fe13b814100ce 0x133435f4089925e 0x18ac15884c6836f))) (q (q (w 0xbac17e8099006e 0x26bc493849706c2 0x19c03f84cb0112 0xba43df4067876e) (w 0x1b841c685ac80ff 0x84c4f740898d9a 0x1874303837505ae 0xc3419185f90f82)) (q (w 0x112c22480998616 0xe2c4478098847f 0x26611f86cd0a16 0xcc211fc0670d61) (w 0x19bc1f2842b029e 0x268404c86c484ef 0x266174808d0d1a 0xba433e805f0f72))))))) (q (q (q (q (q (q (w 0x1bcc11f827700ce 0x35c47f4277893e 0x12416781011212 0xcc61f2830d0612) (w 0x15c028843d0111 0xcc41b58099091a 0xf94174842b00ce 0x240202bc66f029e)) (q (w 0xf9402b80d904ca 0x179c31a40578cde 0x22440ec81590902 0x37c0a58129106e) (w 0x1ee416780990542 0x15c076805f00fe 0x19f4174842b00ce 0x148426e82770de6))) (q (q (w 0x1dd202bc6b9047e 0x31c29c40898722 0x53c48087fb020e 0xc2a04cc26907ca) (w 0x2d411e40d98032 0x178c2f585ab051e 0x1b340cb80e70a1e 0x27f20cbc9830dc2)) (q (w 0x1a320ecc2e91306 0xbc43d74277857e 0xb7c00742bf81ce 0x59c2728185094e) (w 0x18ac29e803b0af2 0x19c33586b70572 0x136418f406780ae 0x138c21585990a4e)))) (q (q (q (w 0x1e1c2c842f19216 0x14f4485859909c6 0x26604c86748663 0x242c27282b10661) (w 0x19e02b80670132 0xf9448087fb0801 0x26615382690c56 0x10f4246836b0ea5)) (q (w 0xf9421582e913d2 0x8fc033814f0132 0x19e266866f00ae 0x242c2cc845d03dd) (w 0x1c9204cc42b0d8a 0x26411f43318446 0x10f42f3865a8133 0x5f42b9828f0422))) (q (q (w 0xafc25a85050662 0x6e44c182e9130e 0xa3c0be41e583ca 0xc2a15fc3310366) (w 0xafc02780f50476 0xe0c28584f10966 0x203c3d785710a1e 0x8ee4c182e90dc2)) (q (w 0x65e4f482ab032d 0x1c542ba82a70ebd 0x12d40f2850502ea 0x29e20f2c2e9130e) (w 0x7640be80b502be 0xc2a0afc2e90966 0x1fcc2da82d300aa 0x14340d9828f03a6))))) (q (q (q (q (w 0x794278857102be 0x39c19881970892 0xba44c1814b0476 0x8fc0ca80990856) (w 0x15c13b806700ae 0x129a02bc6b9125e 0xbc4011406785be 0x19a011c057006e)) (q (w 0x8a4410406782e2 0x8fc15080228133 0x61442d800e82bf 0x8a40df8541055e) (w 0x5c402b84970132 0x5fc130405782da 0x20da0bec2290133 0x8fc011815f00ae))) (q (q (w 0x8e11f802301be 0x12fc02bc3610a01 0x14543af83d503fe 0x14a20afc5910b26) (w 0x65e373825f0b06 0x24d20d9c9f704bd 0x133c25741d98b32 0x8ee0a186f683cb)) (q (w 0xf4c1ea838f07e5 0x9de22f83be847f 0xabe44783450845 0xc3215fc41f11c1) (w 0x15450842d39102 0x3cc07c823d0066 0xd66022826085e3 0x13221b9c45b0921)))) (q (q (q (w 0xc7a1bac4970f2a 0x114415f438186ae 0xee622d85fe871b 0x1302044c4250111) (w 0xef21ddc4f705ea 0x220a1dfc7f90c2e 0x14f42d143f5841e 0x109a200c56d0ad6)) (q (w 0x7240ce441d852a 0x7262068316833b 0xe8401980150c9d 0x108e07980f9074a) (w 0x109e1cb822f0155 0x8cc143871d0491 0x117626a84a4887f 0x1bda238c1b91085))) (q (q (w 0x1124366449f827a 0x1d9425444af8716 0x90411e81590a12 0x8c34b44b38522) (w 0xfdc1de44c7811a 0xca400344d98716 0xca619689bc800f 0x13aa280c45b127d)) (q (w 0x138c253450b85b2 0xd8c1b389568a1b 0xd5c17f4527826e 0x14ae3e283a086af) (w 0x164c2d2853d0b29 0x14242a5823c8a6f 0x152e21683b48a73 0x1ef426185fb0fdd)))))) (q (q (q (q (q (w 0x4844b8455989aa 0xd541a986370932 0x10ac1f1859d1242 0xd4e1ad85e08243) (w 0x5a21aac8fb058d 0x10642da838b0892 0x18a405a80b9015e 0x12662cb879682d3)) (q (w 0x15b605880b70b69 0x131426081ff0a05 0x15e61ec83b08ae3 0x129c2c9c1d70fe1) (w 0x73c40445ad83c2 0xe2c50a83bc8b93 0x152e1f2854a877b 0xbd428f8405063d))) (q (q (w 0x23cc41b45e1892e 0x178e24b817100ce 0xecc28a83910e11 0x1a7412282430be2) (w 0xa022f4c08d006e 0x17a22f6c92d0726 0x6fc1ba84fb0c22 0x168a2fcc5410a7e)) (q (w 0x15ac2b384f70856 0x131424e849b0bd2 0x61400781910992 0x5b40b884970bf2) (w 0x6440be442b8486 0x12562a184948937 0x16aa15fc599057d 0x105423f449d815e)))) (q (q (q (w 0x134403f45ab86de 0x26c1ae809080ff 0xf0e22183c286bb 0xe3c017802b0af1) (w 0x15e621b83ac805f 0xf322f4c46b0c21 0xf4a1e6c4c106ca 0x26a2fcc36106ca)) (q (w 0xb322ffc0950256 0x8520e6c1cd038e 0x16d42fb80e70096 0xb240f485f30bd6) (w 0x51c0ee404b859a 0x48c13e812883bb 0x185e19182d684fb 0x12ca30cc45111e9))) (q (q (w 0x125c22e44b3859e 0x1196232861088bb 0x152a212c425075d 0xdfc23f454b81a6) (w 0x165c413437f8826 0xd8c502461d8572 0x18ae17d88ae8c53 0xec2232c46b08c9)) (q (w 0x13c3ce462f8c22 0x20c099463580aa 0x18f6303818e8c6f 0xf1a322c46b063d) (w 0xd2c18443c785a2 0xd2e223836d0ae6 0x11e22b9c1490bcd 0xc2a2f3c44706da))))) (q (q (q (q (w 0x34c37d464d85c6 0x1a0623288d08ccb 0xb2a349c2e310d5 0x185c18541c5838a) (w 0x20c04b4617861a 0x1b6e16f884a8d9f 0x140a373c21d067d 0x5b43b746e98406)) (q (w 0x12b613284ad018a 0xbae24b84d705d5 0xa6014833905c1 0xaba24ec0b50939) (w 0x1e419f42af8686 0x80c130407985b6 0xd0e0c687f705b7 0x3424b89650989))) (q (q (w 0x95412446ef872e 0x14ea124c22904f6 0x125c14286d30486 0xe5c1c985150016) (w 0x92437784c28487 0x90e24b80a70486 0x33436982450b4d 0x147c140827f0b76)) (q (w 0x90e11484970486 0x128c0ef80c90499 0x125c0c681bf02da 0x1ba2122c2430452) (w 0x29c130851f0b12 0x130c26283610452 0x932053c497048a 0x77e0b684a303be)))) (q (q (q (w 0x29c0ef8343037d 0x29e11484970486 0x130c17c83430a05 0x125c1148191098a) (w 0xa121c0a7001e 0x926364824589a6 0x1d8c0c682730fed 0x240b885a7049a)) (q (w 0x90e11484970486 0x9342758299037d 0x128c2d382dd03be 0x6440078171094a) (w 0x8a424b84c30fee 0x1d8c0d44273814e 0x14f427c82b10152 0x125c4a882431316))) (q (q (w 0x128a0d4c2730452 0xc6c2758761129a 0x125c3cc851f0732 0x90e0d480a70452) (w 0x125c0b685a703bd 0x64448a427b8452 0x29c0078273092e 0x13aa121c27b0486)) (q (w 0x5c425284a305ba 0x9ec0d484970486 0x3a0d4c2290686 0x90e00781710dda) (w 0x29c24b84c30322 0xeac25242738352 0xac428f816d03be 0xd0c13087ef0b12)))))))) (q (q (q (q (q (q (q (w 0x125c1218191098a 0x9cc0d480a70452 0x125c05382428353 0x90e02f88c883bf) (w 0x13aa139c2fb14b9 0xb7412684a30532 0x125c007802d10a2 0xb41e584a4805b)) (q (w 0x13140c6827b037e 0x9cc0ef80a70452 0x13aa016c4970352 0xc7c1ca851f0aba) (w 0x128c2d382dd049a 0x9ec0078171094a 0x9cc0ef80a70452 0x6a401682f5092e))) (q (q (w 0x17840648426805b 0x8a417d800f072e 0x138c1588546814f 0x6a618d827f09ce) (w 0xc7c0d48747094d 0xc6c05341df8a7e 0x1e640b684a6814f 0xc7c2a381a9056e)) (q (w 0x90c16781df014e 0x98428f866f04fe 0x3c47e839704ca 0x12ec1718229092e) (w 0x135c33e82f505f6 0x29e01684d50d82 0x139c28f8395063d 0x98415b82b11286)))) (q (q (q (w 0x125c12182cf094e 0xbd425d82e30452 0x1b0406a866f02e2 0xb426b867d09aa) (w 0x27ec14388848353 0x90c16784a709be 0x125c36181a90d8a 0x19bc0b882e30452)) (q (w 0x19f426a86c101aa 0x1e320d4c02d09ae 0xb7428641df872a 0x6a40ef827b863e) (w 0x8a424b80a702e2 0x5c413d40a785ea 0x9ee0b685d48353 0x9fe08784551265))) (q (q (w 0xa1634d86910d4d 0xb426a84cb014e 0x8a40b68098814f 0x12ec11486d88133) (w 0x22321d5c7c3005a 0xb425d82290132 0x151a04cc3ab014e 0xb641d9843508da)) (q (w 0x10143228405071e 0x26449685ed07aa 0x125c114838f0a3e 0x156c19d88f2814f) (w 0x1b6c0b88067049a 0xd942c386e88757 0x6441ea84c904c2 0xeae07083aa8767))))) (q (q (q (q (w 0xeac00780cd014d 0x125c1c7851f0766 0xb6a053c0990452 0x8a40df8375031a) (w 0x17b413d82db8132 0x33624b80cd0452 0x9ee2a3831d0a05 0x25021bac4350ad5)) (q (w 0xac442d43ab82da 0x64426483b38a06 0x6f418c80990452 0x125c16c83ab05b6) (w 0x3c0b885d08797 0x33411482db0796 0xf2e24b82d90756 0xb6c11481bd0765))) (q (q (w 0x38400781910992 0xc6406680990796 0x6f624b82d90756 0xece18f84950dd1) (w 0xf2e362881f0d85 0xf2e1e580230d4d 0x93c21587631119 0x29c35480990452)) (q (w 0x1b1a202c02d09aa 0xf2c3648405103e 0xa9c10183b309ee 0x132427681bd0452) (w 0x29c04c84970322 0x8a442d802d09aa 0x29c132880c814f 0xa6416d40a78452)))) (q (q (q (w 0x19c2f1824d09ca 0x29c00780e102e2 0x3341148497037a 0x8a4406841a80cf) (w 0x336406800e814f 0x29e11480a70eb2 0x13b4153881f14c5 0x8a424b84c904c2)) (q (w 0x5642ee40e18132 0x8a40ba818d033e 0x19bc26580e100be 0xb426b867d04ca) (w 0x240c204835281c3 0xe0c0c883a10992 0x208406d83d5001e 0x4ec0a086b108b6))) (q (q (w 0x17c07080ad01f2 0x125c05382650cde 0x1b0c04c84d50452 0x19f426580030d4e) (w 0xb4033869b09ae 0x12b422c83f2814f 0x32421382810a8e 0x1f9428f83d507fe)) (q (w 0xc35380a7072e 0x132c11484970d36 0x19c04c802d09aa 0x35413280cc814f) (w 0xa7416d40c98452 0x38612680cd852e 0x9943bf80c50191 0x5b428a87368193)))))) (q (q (q (q (q (w 0x334085824d0156 0x126c00740ab8452 0x2ac070817102da 0xb842e440ab8452) (w 0xd6c03d8319012e 0x1324481817d0a06 0x36c3c081910106 0x1d7409d865d1042)) (q (w 0x17c05580ad01f2 0x29c33f80c90ce2 0x135c26a8229092e 0x29e0338099005a) (w 0x1a6c055c08d0d4d 0xa7c4b483aa819b 0x120422b82db063e 0x147c1ea83f30a82))) (q (q (w 0x3340ef83970fca 0x135404c80670192 0x125c11480a7005a 0x1324374826081c3) (w 0x77c0d4800f0322 0x29c04c8067019a 0x5f607084970452 0x6f62b384870ad5)) (q (w 0x1d8c0de84e502fd 0x8a425c84fb04c2 0x115c1e983d50a2a 0x19c05380cd02fa) (w 0x682140c02d0132 0x25214bc7171026 0x195214cc08706ee 0xa6414b86630eba)))) (q (q (q (w 0x86c0568025003e 0x6f40b884e5049a 0x6340c88763001e 0x145414084c902ea) (w 0x33422b83d507a6 0x135c04c80670192 0x8a4053802d0996 0x7e0be80e1092e)) (q (w 0x3c0b887810499 0x13240c681910ec6 0x5f400f83f30bf2 0x26403380c9019a) (w 0x8a4053802d09aa 0x98200fc0e1092e 0x3c0c884c90b16 0x3340ef84690352))) (q (q (w 0x8a4053809900ce 0x9600f80e1092e 0x941e9873307e5 0x324066801f0a7a) (w 0x135404c8067014e 0x1f342b1401f805a 0x160c0f78567066a 0x96271853d0b16)) (q (w 0xe6443387cd06e9 0xbac01284c905f6 0x125c4c582610562 0x138c29e8191003e) (w 0x6f41ba83ea805b 0xfac19a81d880cf 0x19c3e68867094e 0xbac01284c309aa))))) (q (q (q (q (w 0x7c24b82b70562 0xfaa012c4e30a7a 0x219c26a84b7073e 0x26627184970946) (w 0x29e29e821f00cd 0x29c3e681d70b6d 0x125c17d80250132 0x962718191003e)) (q (w 0x159c033858107a9 0x13243e482a30a7a 0x147411680250f7a 0x138c0c88497005a) (w 0xae413c4025863e 0x10a419f84891206 0x162c138825e805b 0xb41f8838f07aa))) (q (q (w 0x21cc0c884c90f7a 0x249c00f8497094e 0x147c2c48260805b 0xcfc538821c80cf) (w 0x21cc01683e50e42 0xc7c00f8611094e 0x3c0c88497124e 0x6443de86c0805b)) (q (w 0x9c4397899a8133 0x1a9a053c3ef07e6 0x244a064c0031296 0x154c494815b0c86) (w 0x104c495852b028a 0xc4148867d0d62 0x132c06486c30d1a 0x1ef424b84c5014e)))) (q (q (q (w 0x7c0078191124e 0x9401680990d36 0x8b442d402d801e 0xb427381bf0562) (w 0x64424b84c909f2 0x1282016c00f063e 0xb140df40998c22 0x5dc07e8167014f)) (q (w 0x9c437e40c989ae 0x7c1f786110192 0x1faa066c19105f6 0x1fa4033851704a2) (w 0x166c26a83c90732 0x64424b80cd07c6 0x336007802d05f6 0x38622e88cb1159))) (q (q (w 0xfb405181718c22 0xbec00f80cd07e2 0x1b9a066c00f005a 0x73c27384370ece) (w 0xc7c00f887302e6 0x3c0168043007e 0x5de06683e50c22 0x12dc158875f143d)) (q (w 0x5dc25384a509ce 0x125c30883e707ca 0xb4012831f0322 0x1fb2012c0cd001e) (w 0x64413684d5032e 0x5f637986c082ef 0x5dc17d8025050a 0x96007802d019a))))))) (q (q (q (q (q (q (w 0x135c01d81670c65 0x3c0668025005b 0x1a3c0018686804b 0x11843cf403b8d0a) (w 0x25e438d41978572 0x64401f89030442 0xbec0bb817d0076 0x264016801f02b2)) (q (w 0xc7c01284e7092e 0xc7c27384a3001e 0x64407e80a7092e 0x120c3bc403b801e) (w 0x1c640494099890a 0x219c0a684a70052 0x1cc04c85a509c6 0x163c11681bf040e))) (q (q (w 0xac43af82610b2a 0xc7c00f849702e6 0xb40bb8043007e 0xec25b800f0322) (w 0x6e419a871480e7 0x1f3421d856a8127 0x7c24b8093094e 0xc7c03984e7005a)) (q (w 0xb600781910ebe 0x163c01681970b49 0x6440bb80430ebe 0xae4007803b096e) (w 0xee0c886fc805b 0x7c01d80e104e1 0x1ce148823a8077 0xfe433186730ca6)))) (q (q (q (w 0xe1434683a30172 0x1e8435140938d36 0x1a5434386690d56 0x165c3b980950126) (w 0x9c446e84d50bf6 0xcbc167801f092e 0xec37e8339066e 0xbec012831f0322)) (q (w 0xb40078043007e 0x24e28e85788077 0xac413884e71159 0x184404982610d12) (w 0xc7c0c8801f0076 0x96016800f004a 0x1d2a016c6110191 0xcdc11684a302ce))) (q (q (w 0x135c24b80c900ce 0x940168399135e 0x3c18f819105f6 0xcf419c88ac804b) (w 0xd3c1fb874e805b 0xb1c2bb857503d6 0x1ce4298876b065a 0x8b40fb403b8522)) (q (w 0x7a419385ca8133 0x210416682c90aa6 0xcb43a640a7917a 0x14c439c854f09e6) (w 0xd3c298855107ee 0x1652064c81f0daa 0x386297850511b6 0x1c3c4832712a5))))) (q (q (q (q (w 0x1b540f887f8832f 0x6f622d88028353 0x19920ebc453057d 0x11bc29341d987ca) (w 0x81e17a83cc83ef 0xf0a10dc4970ab1 0x2bc050421d85ca 0xb3c1ce81988143)) (q (w 0x78413e41998522 0x115440541e191da 0xa4c108421f8842 0x3400480248423) (w 0xc6424b892710fe 0x14840be892f0636 0x9461db80030996 0x125c43f80090bf9))) (q (q (w 0xedc0be892f04a2 0x132c290808d0736 0x274428842518006 0x132c1db887e84f3) (w 0x1484497849702fa 0x88437242818006 0x62c1df844904f2 0x14c43d38a550502)) (q (w 0x24bc36186c50956 0xe14290808d02fa 0x5f612880030996 0x94629983f70aa1) (w 0x4a213cc36f1449 0x23aa140c4330542 0x8c34c40cb8196 0x80c27f4285811a)))) (q (q (q (w 0xa5e17b813706d2 0xa661a383450ff1 0x7b60f681f10969 0x7c623381470269) (w 0x1bfa14fc33b1159 0x99c3bf42bf8a2e 0xb6e2cd89f2858b 0x1642172c2fd0ae1)) (q (w 0x2992175c54308ce 0xe242e942f781da 0xcbe1d283a1070e 0xbdc4ec803d13c9) (w 0xbdc37a881685ef 0x6a217bc14701da 0x50439f41a9888a 0xce61b6847c866b))) (q (q (w 0x190c18b84e113e1 0xcf626987b88677 0xca639c832913f5 0xd1e0df87990f05) (w 0xd4e1ea84bf0b29 0xc5a1b4c0cf0f51 0x29c23f4375855e 0x11e4193854c814f)) (q (w 0x11d40fa4387882a 0x436086812683eb 0x16421cfc64f0745 0x7c34643ab8a86) (w 0xefe01186f08767 0x23d21e1c28d1061 0xf412f43cb88c6 0x1a940be8698879b)))))) (q (q (q (q (q (w 0xfe60e5824087ef 0x19ca1ffc29513f6 0xc34b42f785ee 0xa1435244058d46) (w 0x106e26386a2850b 0x125c22e850b0945 0x24aa213c17309aa 0xa2436e44298522)) (q (w 0x17c0a087d08857 0x21540e980e8886b 0x11260c8825e81d3 0xf9e1f3895b0ce9) (w 0x18843b682df053d 0x1a6c14fc4d5092e 0x115e00f868d0f42 0x1a34231c7a10d35))) (q (q (w 0x2240124475803e 0x11d40c2800f1162 0x125c453857b08ae 0x23742d087d509aa) (w 0xa7c007445788e6 0x1b0a23ac497030a 0x6643e3445788ae 0x155c22b866e8333)) (q (w 0xe6c4d3445789aa 0x16843f4447988ae 0x11e41f6826d02ee 0x5de22b84731162) (w 0x1fa412d85830b41 0x125c453847304da 0x5c223cc22f09aa 0xf9c0b8c5430faa)))) (q (q (q (w 0x11e41f68669030a 0x11cc00f8177001e 0x135424b88a709da 0x5de05186c308ae) (w 0x125c0c2817104f5 0x7c21381bb0372 0x119c29283aa82e3 0x1fbc06682b90dfa)) (q (w 0x3c0c888b105f2 0xfb421381b902e2 0x7c051817701da 0x135424b88a708e6) (w 0x13ac49140cd88ae 0x161c08883d482e3 0x17f418c850300ce 0x8bc1cb83430a3e))) (q (q (w 0x3341ec8273001e 0x115c26a8497114e 0x96c292859080cf 0xac428e83c5019b) (w 0x125c07e83470f32 0x118c361411189aa 0xf841ec81778cde 0xbe600f868d08ae)) (q (w 0x19f4039c0730cb5 0x1a3422e816b0d86 0xd0e03382dd003e 0x26c04a812b0199) (w 0xac440c851d0686 0x15c40c683470f32 0x8417c82fd098a 0x22b422e84e702d6))))) (q (q (q (q (w 0xc6401682dd0e7a 0x115c23984d5092e 0x1a6a016c0670012 0x1db416786c30852) (w 0x7c346802d0ec2 0xb603384d5092e 0x19f2033c0fd068d 0x7c34680a3086a)) (q (w 0xc52066c66f0d36 0x11c43ee850302de 0x9b439680a30f76 0x125c453801f019a) (w 0x3a066c02d09aa 0x15542af81850c42 0x81c28181b91246 0xf643cb8273071e))) (q (q (w 0x125c26a801f0146 0x61601b86a68257 0x4aa103c01f005a 0x3343a482070932) (w 0xb426a8497114e 0x8bc1cb88be805b 0x135424b827310a2 0x4ae2338134819b)) (q (w 0x5cc18c800905c9 0x22b422e876103b6 0x27b209ac4d5092e 0x1b0c346869b0656) (w 0x5640ed8173005e 0x13543aa88ad08ba 0xf741c64207803e 0x1d7432c42e58b3a)))) (q (q (q (w 0x1cf405c809505f3 0x814172866b0d2e 0x1e0c0df81f90fee 0x138c18f853f072a) (w 0x21cc3468755092e 0x76c0b98021005e 0x135422e801f115a 0x147413041f985ea)) (q (w 0x7e60fc8206840b 0x44446e858107a5 0x44624b84d50982 0x1a5c32c80b900b1) (w 0x17e41ee86790cd6 0x15c41ad8367012a 0x13040c688190222 0xbc01081f9098a))) (q (q (w 0x117443981db02e6 0x7c3468497115a 0x1682010c4d50eaa 0xc7a017c1df0c32) (w 0x17fc17c405985ba 0x167433586970172 0x1dcc49181bb0a8e 0x221c1cb83370a3e)) (q (w 0x3c170806f0e32 0xbc308802900b2 0x9cc46e87fd04a6 0x8400f868d0eaa) (w 0x130417a83c90986 0x1ac2014c49709aa 0xa6014802f87ba 0x6e4084857b0fdd))))))))) (q (q (q (q (q (q (q (q (w 0x125c2518923019a 0x16646e801f09aa 0x16419b88f9063d 0x84014802f0bf2) (w 0x2a409c4021805a 0xd941b384750a3e 0x9ec458825304aa 0x6ec3f7821b0a06)) (q (w 0x16740b880298372 0x7c26a87fd092e 0xdc2d0402f91ba 0xcdc01740598d46) (w 0xbc0148922805f 0x237424b80590b3a 0x7c26a85570ffa 0xbe05c87288053))) (q (q (w 0x2374014859b0d61 0xe6403381348053 0x125c3b0829f0636 0x76c0b9800b09aa) (w 0x16622e801f115a 0x19e01b859d0d45 0x11d41cc800b0bf9 0x5c40dd85470a3e)) (q (w 0x94c17e8319063a 0x130c26083c90322 0x1ff403380590052 0x135424b855711ba) (w 0x122c09b4029803e 0x16612982570fd2 0x6ec1cc85470a3e 0xd7c17081710016)))) (q (q (q (w 0x4d418c831d06c6 0x130400f83e313b6 0x125c26a84c30322 0x5c43d288be80cf) (w 0x4d418c831d0752 0xfb426a8497074e 0x19c2d086d104a6 0x130400f80290956)) (q (w 0x125c26a84c30322 0x1be1b089da80cf 0x9ec1cc8059117d 0x5c42fe81bb0016) (w 0xc6418e836506ce 0x125c2628571031a 0x2e1f1801f09aa 0x6e4491833702e1))) (q (q (w 0x125c09a800b0fde 0x4d2005c01f09aa 0x6e44918171066e 0x16626a84970fde) (w 0x9ec34b83a90a3d 0x5c416781bb005e 0x63412983190ec2 0x1b4402c84c50ae2)) (q (w 0x19c005866b0b42 0xa426a84970956 0x92005c01f0d1a 0x3400485fd0636) (w 0x125c1e487d500de 0xeaa017c3e309aa 0xcac394405988a6 0x139c25082cf0d36))))) (q (q (q (q (w 0x166c1f185910f32 0x95402c831f08c2 0x25642cd802f098a 0x2c3ea80fd0d62) (w 0x8401484d5092e 0xb6a005c01f005a 0x4d427380fd0f32 0x27fc16788ad0ec2)) (q (w 0x1a8c14883e30d2a 0x135424b800b0cd2 0x84014801f0d1a 0x1ac2005c02d0d86) (w 0x84014800b07d2 0x234351400b805a 0x6141f487490d36 0x135401080290016))) (q (q (w 0x9f2005c02d003e 0x28c005401f8296 0x861bc84928017 0x3c431a821d0f81) (w 0x1f0c0944029815e 0xbe06f877e805b 0x166046895f0d85 0x186080836900c1)) (q (w 0x19e1c783d90759 0x104c14881990fc5 0x2561c8842480df 0x82051c7050cb5) (w 0x1d41be402182ae 0x1632054c5af0246 0x153a066c4f708d2 0x32a084c2950506)))) (q (q (q (w 0x52445540cb885a 0x4a621b80668223 0x235a09ac0dd0db5 0x11bc341417187e2) (w 0x15405a80f4830b 0x24401f83568323 0x246314807b0fc2 0x1a320ccc7230db5)) (q (w 0xb1434641bb81be 0x110c19c41df8376 0x346068868c83f3 0x1a32103c2910fc5) (w 0xa407b421b8fb6 0x9b4082402981e6 0x876206847a820b 0x422082c105001d))) (q (q (w 0x260c31a42538a1e 0xb606f802c84ab 0xb343b581c30559 0x1a3206fc28f039a) (w 0x1b4c34641c3853a 0x95e133868c839b 0x38a126c24d0d19 0x36c34640e38466)) (q (w 0x316062868c81b7 0x1a32131c2630d19 0x8a4346426584ca 0x5b60b6868c8453) (w 0x5ca133c23304e1 0xa8434641738466 0x9ee3bf868c84e3 0x1a32141c7c30d19)))))) (q (q (q (q (q (w 0x8ac346429d9046 0xa7e41b868c8457 0x1a32150c7070d19 0x22e434642ad8f02) (w 0xb6e48c868c858b 0x1a3216ec9bb0d19 0x286c34640d581aa 0xbe6539868c85cb)) (q (w 0x1a3218ac72b0d19 0x2f4346431994d6 0x93e127868c817b 0xda18dc43f0d19) (w 0x8cc13e40378466 0xc76389868c84fb 0x1a320f0c23303c1 0x279434642818502))) (q (q (w 0xbde17b868c8657 0x1a32017c02f0d19 0x8cc00f411b8236 0xb6016868c803f) (w 0x6961d1850f0349 0x1a62009c0150026 0x90200ac69d0016 0xf5200dc0bb0036)) (q (w 0xbd423483bb0a32 0x5404686a48467 0xce61f28900866f 0x1b0a1a1c2650399) (w 0x56c53e408d811a 0x13443ad85b486af 0x3e405a80af01d2 0xcb427040e980be)))) (q (q (q (w 0xa442a8876b06b7 0x213c2fa835f8c86 0x504074815b10aa 0x21342e540e98a62) (w 0x13602681a286c7 0x46a0d1c413046d 0xd6c50c411b81a2 0x99c0dd435b836a)) (q (w 0x145428b81710dfe 0x9de0ab827682e3 0x93201ac0350b71 0x213c1b1436782da) (w 0xb3420a840d038e 0x1ce43b581410bb6 0xba0e3c5310522 0xa242b2402f84ca))) (q (q (w 0x2e425989fe8513 0xf7c1e743638522 0xb3c0ac81a486d3 0x69605c84a10946) (w 0xb220afc2b902bd 0x79c25841c5838a 0x13c440f41e79066 0xe361cb83d486fb)) (q (w 0xfea1cac2c502fd 0xf1c11b81610bbe 0xa4451c8507028a 0x251205dc2070176) (w 0xa4451c80bb0a12 0xe9419184228177 0xe5e1a0831e846f 0x20d21ccc4d30805))))) (q (q (q (q (w 0x3740cc43a588be 0x1f0430d863c81bb 0x13bc225834c8333 0x26bc33e42998532) (w 0x2f605e867c869b 0xc3c18480110069 0x1b1c20980148023 0x131200ac4ab0016)) (q (w 0xf0201ac4c30c5a 0x165c29e871105d6 0xc3e267800285d7 0x6de36481b70005) (w 0xce2032c0650cf9 0x136c33e433981a6 0x6b60d6867c874f 0x64a160c34f0581))) (q (q (w 0x15cc09b81b90106 0xea615c846d069f 0x5c401681ff143d 0x199c0118171886e) (w 0x1f41d486690006 0x9840958185063e 0x19c434582b90452 0x194c30982a104c6)) (q (w 0x4ec2398143053a 0xb94528826083ff 0x4ec11484610572 0x7fe14e81ff0cd6) (w 0x1bfa1d5c22914a5 0xeae11483ab04c6 0x1f400181710d2d 0xc7c351841b0c96)))) (q (q (q (w 0x61417283a90d66 0xae4481812b0436 0x4ec11483ab0cb2 0x7fc0a0813d01da) (w 0xe540e6412b8766 0x7361a7826082e3 0x7320ffc11b0cdd 0xefc353865b08b6)) (q (w 0x13743ee41cd8d82 0x1c541d9816d0a26 0x5c412b82630372 0x216c0e642e58866) (w 0x17020e6c17f0452 0xa0414f8125004e 0x7342198271055a 0x95c131813b05ca))) (q (q (w 0x9e0ff813d02e2 0x36c2b9807b0245 0x1084087800f0fce 0xb206dc45b0456) (w 0x48e15a817f0102 0xb4097819b012d 0xc7c03e88f10246 0x6ec1148491043e)) (q (w 0x167c09d842d074a 0x5c412b812b004e 0x43c22a8636805b 0xde4054831f001e) (w 0x6ec3a083a5005a 0x95c2cf813b085a 0xb6095802702e2 0x2614099808301b5))))))) (q (q (q (q (q (q (w 0x2a612b810f08aa 0x841bc837307dd 0x95c2e280a9063e 0x15cc0e7829e8043) (w 0x47c08e8119012e 0x21c1d283770266 0x46c09d802108be 0x95c013812b0b3e)) (q (w 0x4f432d802d02e2 0x7fc0a086b103fe 0x9e16d867c8043 0xe92016c285066d) (w 0x1e9c046409782a2 0x36e00588568153 0x79a087c2910635 0x2c29b411983d6))) (q (q (w 0x47629885da8237 0xa62030c15300c1 0x22c14b412385de 0x4e05b80128117) (w 0x19f2092c26f0cf9 0x135c33e412b8432 0x546135867c825f 0x19f20b8c2170cf9)) (q (w 0x1ac33e406d80da 0x1a6034867c80d7 0x19f2031c0630cf9 0x98c33e419b84d2) (w 0x60e0c1867c839b 0x19f20c5c18b0cf9 0x59c33e41898312 0x5ae0b5867c82cf)))) (q (q (q (w 0x19f20c3c1870cf9 0x6ac33e41af835e 0x64e0ca81928357 0x13720b9c19502e5) (w 0x65413341cf832a 0xa541ab89fa832b 0x12940ed817283cf 0x49429641db8942)) (q (w 0x6020ffc3e103d7 0x29a0c0c13d0422 0x11ec23f834504a2 0x6ae0b381aa814f) (w 0x66c03588fd001d 0x8660cd825c842f 0x240c15c81f71459 0x4ac034809a843f))) (q (q (w 0x3c09b808f00ee 0xd840ca848905f6 0xda41e783d50916 0x36c3f58595068e) (w 0x146c28e822f07fa 0x1bf413083190ebe 0x1de15c856f0016 0x145c12d81950765)) (q (w 0x62415c800b06a6 0x16143f5408f80ee 0xae4047851501b6 0x165425f893e811f) (w 0x12fc08d40db81b6 0x36c28a836907aa 0x1de15c8077011e 0x23e15d84f90235))))) (q (q (q (q (w 0x185a08dc0830325 0x61c12f422b8c16 0x41c1e6800e84a3 0xdc011802c84c7) (w 0x5c11e402d876e 0x17ac1468223140e 0x30c00740178bae 0x22bc1e881b2806f)) (q (w 0x226401b41b3871e 0x88e3fd81070206 0x138c3bb816710dd 0x87e236821e84cf) (w 0x4120ffc3a703fd 0x7aa082c51d0726 0x226c45741eb874e 0x125c0b586ec84d3))) (q (q (w 0xb64094426b825e 0xe3c1344129905a 0x9be01f88ae84d3 0x229210bc189042d) (w 0xa06081810700ca 0x97c12e8099035d 0x97c0c181be8133 0x6be31c82b1045a)) (q (w 0x1bf41178187001d 0xe9c29442858dfe 0x4163c28104852f 0x1ed2146c28d0ac9) (w 0x222214cc189025e 0x2640d6429f80c6 0x6b6155837c8133 0xc7a11fc2ff047d)))) (q (q (q (w 0x7bc15dc42f083e 0x46a066c459019a 0x11b4189411b810a 0x1ec09581e283df) (w 0x59c25142db82ce 0x1ac00742e589ca 0x14f40f7406b80ca 0xbbe0a385210b4a)) (q (w 0x1bfc083822f00d5 0xbbc1f581470336 0x31413d42ef8a42 0xd841ac823e818b) (w 0xf3c3a283d30a3a 0x14f411fc46d0572 0x14842d2852107e6 0xefc35342ef85de))) (q (q (w 0x14842d282ef05ff 0x7340c3832a85df 0x1bf40c185448633 0xc6e177819b0572) (w 0x1b0c34d84130175 0x2ee14e831b0d62 0xbbc0afc46d02bd 0x101417f8176853b)) (q (w 0x2ee05d892f053a 0x2ee05d81cd0541 0x46059839d0021 0x29e1488413014d) (w 0x2ce23688e9047d 0x3ee03580fb1479 0x66c23082bf0625 0x1b0a14ec0bb02aa)))))) (q (q (q (q (q (w 0xd7a05dc0bb1342 0x72c0b0c1610bbe 0x1e4430a85390482 0xa4400d866f0172) (w 0xab200dc29d0176 0x1a6c00d80270632 0x9e1fc86148037 0x1e4a05dc5a502bd)) (q (w 0x44c38a840109fa 0x11b43a28407022a 0x281a089c1390a7a 0x456434853502c2) (w 0x4e614686270c29 0xdc409c80b50229 0x7a400b85f7042a 0x50406f8a030592))) (q (q (w 0x61418f40178522 0xb6a06fc14d03e2 0x8e41d0411589ca 0x78c199837a829b) (w 0x57e03d809b06ba 0x6240cd82170131 0x616097849704e6 0x14f40f1c9b50e29)) (q (w 0x614037c06f0ce6 0x125c09780fd0776 0x61433541e98036 0x99a0f4c01b03d2) (w 0xf2c18f8177136a 0x4bc11980fd01da 0xd1a0f8c01b092e 0x125c17282b1040a)))) (q (q (q (w 0x8160c4812f01fa 0x8140f883630d69 0x3b41f9801b025e 0x1ba0f4c1e90a42) (w 0x13dc39380990336 0x4bc07e84c3006a 0x1be3588189092e 0x1ac43d0808d0d4d)) (q (w 0x1be00d81e900de 0x19ba066c5990199 0xd8c03b41e9830a 0x6c10281e9025e) (w 0x1b0a03bc06f08b2 0xfbc33481d706c6 0x1c9c01280990336 0xd427b800d0012))) (q (q (w 0x125c09787b50986 0x5f400d81890a42 0x6a004c06f00ee 0x26a004c0090766) (w 0x1be0a4807b0256 0xbec0c580630fb1 0x62e14f88a480ef 0x1ed401a803f0131)) (q (w 0x75e0c48497025e 0x271a004c0090d35 0x7a60dc82b70e1e 0x96c2ca8057147d) (w 0x7c60bd839880af 0x85629e814703dd 0x148410a83f30165 0x15e0f480568167))))) (q (q (q (q (w 0x2ea055c0b30155 0xc3c35340b38a42 0x2ac00480b30d72 0x15e28b80568157) (w 0x4dc3af811b0549 0x52c15c81ef03ee 0x2ac00480b388b2 0x46e0fe81928157)) (q (w 0x2ae055817d0d4d 0x1d1404784f703c5 0x23e236853d0156 0x78e37e851d06a5) (w 0x23e290808f0175 0x7be337844d1009 0x147415c80db04c1 0x33422c83690a2a))) (q (q (w 0x78a06dc08f0156 0xd420f1c6ff0a2e 0x11342908291032a 0x23c06686c301b6) (w 0x1a9a055c0ab0012 0x2ae00480ab048a 0x8c2066c1c306cd 0x36e138816d09ca)) (q (w 0x23c00483b30165 0xecc35c408f8156 0x23c3538003099e 0x98a004c0090156) (w 0x10408d408f8ff6 0x26004869a8083 0x2ae2098a2f1255 0x15442a784170c4d)))) (q (q (q (w 0x11fc1b6833a8167 0x18ec05582c306fe 0x104c42085b30bea 0x2ae209883f0416) (w 0x18e0318069001d 0x6ca034c609031d 0x44a08dc3db0336 0xae41ea86310c52)) (q (w 0x241c785210a7a 0x44e23685210176 0xc7c007807d053d 0x1a4c06c40dd81ba) (w 0xe6c07b80f91052 0x1f5c08940d98012 0x4d400741138012 0x15e02b825a826b))) (q (q (w 0x148405d82050225 0x286205dc0090fae 0x9ea089c1b50f5a 0x5b618c81cd063a) (w 0x1140f481e30325 0xf5437f86fd0a2e 0x14843c581950572 0x6ce00480bb071e)) (q (w 0x3040e1c5c30c15 0x27434980010c2e 0x366429882f01b2 0x78e004878b0cdd) (w 0x241cd802101b1 0x78c05d805f09a6 0x3a05dc46d0366 0x101c36140d781ae)))))))) (q (q (q (q (q (q (q (w 0x364053869a81b3 0xf541b284c8814f 0x62410c872f0a36 0x279a06cc2f50336) (w 0x28ac16482cb0232 0x11fc00881b384b2 0x209413c83170c1e 0x2ec36286b90682)) (q (w 0x1b4037857283c7 0x78c0f4c36b0c02 0x15fc00741e3887a 0x11ac0ee808b010e) (w 0xdac30081530176 0x78c23d847d0812 0xc7c34d866f01b2 0x2ec362408b814e))) (q (q (w 0x18d400280a0814f 0x1600988790bb2 0x11f41b68305073d 0xbc4009804f000a) (w 0x113413c800581f2 0x3b41db80a70d36 0x6cc362404f8116 0x61435c408b8176)) (q (w 0x19bc23f80110116 0x2094223831710ee 0x7a419080bb0d8a 0x432008c66f087a) (w 0x1b0c0b8812b0536 0x1b403e81530136 0xdac30084090826 0x19bc008847d08f6)))) (q (q (q (w 0x12008c04f0d36 0x3b434d86c5089a 0xc8405d83b70022 0x66c07f4005809e) (w 0x5fc09580908023 0x20c1288187008e 0x66c00888a500ee 0x4ec0a1866100da)) (q (w 0x942023c0bb0cea 0x42027c19b04ea 0x66c0368111006e 0x173c09d804f0cb6) (w 0x11cc29085a30336 0x50c20480bb08ee 0x4201bc6770d86 0x8bc035800f019e))) (q (q (w 0x13e0cd825104b6 0x33c1978031001d 0x40a03bc0ad0186 0x1dc0cd801101f6) (w 0x19bc01b85e70276 0x140a08005008e 0x4ac0c58010806f 0x195c0bf806d00f6)) (q (w 0x4ec027813b0286 0x50401b80050cce 0x61c4524005800a 0x460cd80990022) (w 0x19403588a51479 0x1426581470022 0xc1c1d140118cde 0xcc00987310712))))) (q (q (q (q (w 0x140a080f301f2 0x1a6c00880b9076e 0x462358572800b 0x214235873d0afd) (w 0x91c1a4857302e6 0x5bc17081da8027 0x26d421d846b0ae6 0x5642d4865b0026)) (q (w 0x11ac098865a8027 0xb3c0bf831f0e0a 0x4c25287dd0eee 0x73c239866f080e) (w 0x148405d85a3000a 0x47c44b401388e6 0x4cc15a82b302fe 0x11ac1ea8629026e))) (q (q (w 0x19bc0a38407063e 0x4c28988010a32 0x11cc29080bb0b46 0xc7a009c005086a) (w 0x138c27284070022 0x19dc00986c28023 0x8ec32d4013814e 0x26e42b48011050e)) (q (w 0x63441082b50ebe 0xa8c2b340378692 0xf5400885730a2a 0xc9423582f50cb6) (w 0x168c01b8409136a 0x1423980bb0a42 0xdc33b86c2806f 0xf52009c0a70026)))) (q (q (q (w 0x10f415a8193008a 0x145c2e7825b04ba 0x18a452040378a2a 0x11615a813703fa) (w 0x13bc173850503c9 0x5ec0cf40479416 0x1074313404f80a2 0x4e009869a80a3)) (q (w 0x1eb430482d70695 0xd6c503864102ba 0x105429881b51432 0xc040d74065881a) (w 0x66c338406d8a7a 0x6ba036c06d02a2 0x1bf203bc2010546 0x1dc1f9823f0312))) (q (q (w 0x62448240778a7a 0xfcc236823f079e 0x3b429e807702a2 0x10241cd847300da) (w 0x2943bd80e280db 0xa6c03884e9024e 0x1f40a482b502fe 0x1b603686c480ef)) (q (w 0x1b2c15c884700ad 0x1b4363801502a2 0x89a00ac4130736 0x50414482c9051e) (w 0xe34031835c80db 0x1dc03d8091063e 0x172c106865b0292 0x824203817f0382)))))) (q (q (q (q (q (w 0x1d5c106865a80ef 0x28fc11e862903a6 0xa2403b825b0442 0x10f4223887713d6) (w 0x3b435c839b00da 0x13a41cb406d8172 0xa6c0e0856b0b96 0x145c1168183037e)) (q (w 0xaa4155825b04be 0x7fc3374077854e 0x2c203807700da 0x102c20486c102a2) (w 0x183200ac0150822 0x1a6a036c2f3093a 0x101c2f44015802a 0x1b0400a806711a2))) (q (q (w 0x4bc25140158812 0x1024340806680ef 0x216209887a80cf 0x2c0a882b900ad) (w 0x19c20986a1010a 0x54414b40578d82 0x15c2b780858b42 0x1b0c00a86c108e6)) (q (w 0x5fc3d84015802a 0xf84136822280af 0x1a6a04cc1470117 0x28a033c6c100ce) (w 0x2c04581fb02a6 0x22e05c839d0cde 0x22c40280990cdd 0x56360801500ce)))) (q (q (q (w 0x19e1d381510a59 0x57a045c2a30229 0x42c031800f0056 0x5240388127053e) (w 0x1ec09582a30372 0x5600a86b08057 0x1ee1ee859d0771 0x1cea04dc2d502c1)) (q (w 0x27dc1c089dd0a46 0x18641e985190ed2 0x1234247800b0e02 0x10240a5845b07ba) (w 0x60c02b4015802a 0x15e3cd825f05ca 0x1bc048838d00c5 0x1b02031c5730256))) (q (q (w 0x20840224015802a 0x87c2cf856b0536 0x1161e785150a3a 0x1be36184130d35) (w 0x4bc24b82730269 0x5c414d81d48123 0xac2b9846b01ba 0xae0a48439080e)) (q (w 0xf5428e804104c1 0x116c2b940418c52 0x23e42f887428143 0x4da051c38f07a2) (w 0x31c03540418082 0x3660cd870a814b 0x1a6a06ec3df11bd 0x15a071c6c107b2))))) (q (q (q (q (w 0x22c1d3817f02a2 0x19bc226875d0cb6 0x212071c6c101c6 0x21607186c107ba) (w 0x682071c7910d69 0x1a6a079c1790232 0xf7435883d903de 0x1b02042c6c1010a)) (q (w 0xf640bb80850c3a 0x187407140f98d82 0x5407c866b0d2e 0x21436083dd07b2) (w 0x38e21a869a810b 0x3e6360808500cd 0x1ae2051c0a301c5 0x1b7a071c00b01d2))) (q (q (w 0xec416786110c9a 0x1b141e58805015a 0x17c00581fb01c6 0x28c0bb838f0d86) (w 0x21436080f90cde 0x28e3c8869a810b 0x38e360812911a1 0x214358807b0d81)) (q (w 0x1ec05186c280f7 0x26433780e3002a 0x95418640158d82 0x204273833e80f7) (w 0x137c24b80768103 0x8d43d1407782b2 0x110c4e183170c6a 0x1f82042c1411176)))) (q (q (q (w 0x1542d8409983a2 0x105418b8029116e 0x504298857d1416 0x1562d580848053) (w 0xdbc18b823510a5 0x1114510847d095e 0x26a042c14103f2 0x185432882410396)) (q (w 0x1ac07f409b8522 0x28e06380d680d7 0x66c0a3874100d5 0x294083406b81a6) (w 0x66c0a78901014b 0x47405940c787ca 0x38e4f1808c81af 0x34c1f280cb00c1))) (q (q (w 0x3e615c82ea81d3 0x1c5207dc0d30f1d 0xad40b387dd0a26 0x5441d3805702fe) (w 0x1b0c046869b0872 0x15e36080150d4e 0x21600580850d71 0x15c04280f90d89)) (q (w 0x1b0435386c30d62 0x34c0824057802a 0x15c33789a711ce 0x234361869b0872) (w 0x15e00a86c10d4e 0x1b0402b81210d85 0x54353808d0d36 0xb7c3cd84a480af))))))) (q (q (q (w 0xa140a883a702d6 0x39c02a40858572 0x544042405581ca 0x50445d80290d8a) (w 0x1b0400586b900ae 0xa635880150d4e 0x1560a080551291 0x7e407b84150c45)) (q (w 0x50410e805308f6 0x15c02ac05f00aa 0xa435880150d4e 0x269c07d866e8053) (w 0xa61cd80290d82 0xa41f180670d81 0x164c0b940678d82 0x18444b885230946))) (w 0xebc28c80950f0a 0xce40f083e3085a 0x21606981550a96 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,7933054781343073214504),(3,57180846399558),(4,17114497145),(5,2040039),(8,139104127475857),(9,7933054781343543337013),(10,14429388853),(11,4649142509858099363865),(13,1148544363044741160),(14,8117540273316546420869),(15,76170628661441293259472949),(16,426017),(17,139102516093015),(18,77077544378092645520654468),(19,562982942327283732),(20,123159597482037),(21,633901772937315062093202989096),(22,9334737114967692730421),(23,14295441460),(26,77077581330138584218648710),(27,9261301471126339182633),(29,572025878998401077),(32,8486502191233921974313),(34,5213193357732779550113321601728656),(35,4686017986908496977961),(37,1764718205853457450568587189305348),(38,3837138962656105013255),(39,468430988847120391),(40,309517955854095904492445089833),(41,238713322386694149),(42,4612122915423555756057),(43,8322482229),(44,53332153114644),(48,972861642084860049),(49,69521425950598184419074088),(50,2576175536109233886121632683434025),(51,117106041856040),(52,14942331120250841038918),(53,14295441448),(54,252565762797351150817646911494),(55,138552692973661),(56,1139531663681945745),(57,648587072328081449),(59,127000908202021),(60,71334740884036637108084869),(61,119989724983437872920576025),(63,463918594938707993),(64,990906280989720749),(66,623997043734128411410860253225),(68,17114554581),(69,139099831935016),(70,8322211925),(71,7969849224937535119506),(72,8523386672183629725736),(73,972894631259308211),(75,1153045214430617745),(76,7674696810111240904846),(77,4612235504314728382484),(79,200118431744061),(80,123709487939729),(81,117108257235078),(82,65289853400915678338392104),(83,14429438073),(84,67076048461901),(85,563003285439914025),(89,37783433251350104408178732),(93,17114521721),(94,12616892456),(98,101165338615860),(99,123709353566248),(100,572025878998401084),(101,123709555384467),(102,97868145918004),(104,10268876852),(106,10268745780),(107,38388007008268791495213100),(108,1040455223410368552),(109,1139507474359001140),(110,1013428127551135879),(111,1148530067917447313),(112,77077212210552893074104390),(113,860235363288260656),(116,123709353566353),(119,88255421988844984502124548),(121,4685941425711475925000),(126,140203303690415),(132,563017027187785773),(135,6789203543979815764029),(137,4612091385279905488949),(141,8486470664937018695720),(145,572025879065714767),(146,136901614051368),(149,97318390079528),(151,15638257704),(156,4612028321139213565972),(159,53332622385169),(162,563000534983155748),(166,3394583760614954803237),(178,7674566190327542120583),(179,11611185192),(180,8214690355266556165292223898001429),(182,14294614056),(187,1135023664531251253),(190,8120885333),(191,1564844),(192,14905541237433497231377),(193,11745419304),(196,15503515688),(199,11953958580309893677126),(200,29138736037893),(202,1116994422614433833),(203,572025879132741702),(204,257520545711822126801683529744),(205,12416393256),(206,3837197513300155637798),(209,563009333559468085),(210,8707908162154976944153),(211,1035932379846680713),(212,572025878663061551),(213,8560081978854546145320),(214,69827377815599),(215,140200081981480),(216,8560329672983143260247),(219,9372063008604333727829),(221,14295408692),(222,15101255893),(225,2662677),(226,4161118240),(227,572025878662783001),(228,15053106167432971141196),(230,12415565864),(235,1148544912935288872),(236,123709353566344),(239,16711852084),(240,9298226487218318508085),(243,38388006927186405009727496),(245,136903694426152),(246,468430990793498671),(248,544992182982221831),(249,56630687997974),(250,257520848127785008541058302022),(252,53332153065504),(259,68725651185684),(264,68722496839697),(269,16711663668),(276,1466420),(277,15053011584692426702852),(283,27808430162463454560198676),(289,544974042382540825),(292,9372062951427111821353),(293,9445881510103006822560),(294,846774597487591476),(295,139102516609076),(297,563017029201076269),(298,1787985682753593353),(299,16711622708),(306,12416393268),(308,1035946675981164678),(309,127007888285736),(311,972895731307323527),(312,16980090932),(315,1013430876934627473),(316,53332018831392),(317,12349243444),(318,76170443977821176980406325),(319,123709756153998),(320,972878685320454184),(321,12685000756),(326,68723436593172),(332,15503769640),(333,16980091054),(343,468430991934496847),(349,139103322218702),(352,4095636603756207259692),(354,12349448244),(361,8191322758102626467848),(366,11745304628),(379,138546787024920),(380,1144053402029162520),(384,139104999932077),(391,544992185599828009),(394,16979796020),(395,224306412503116),(404,38388006891177951573426236),(408,265741517757497350),(410,563003285440167961),(413,15053106160834894725164),(414,544979540074897433),(417,12751937588),(419,1148542163887702188),(422,15973802024),(426,97867675435056),(429,1639378990081204277),(433,1044903838731378713),(442,123314270987379752888311884),(447,563003285440143392),(451,563017030140936269),(467,16712015912),(473,1892404),(476,1153060607929024727),(478,563009333156831302),(479,16979533911),(481,68725651234869),(483,53332018872397),(488,118761685926095),(506,68722496970784),(507,1035945576267456614),(511,572025875709927444),(515,16980336855),(533,46733204037657),(548,127006345199751),(551,4649007398023202455628),(562,122609976647877),(568,127558852477103),(591,32988100501521),(599,69825901322327),(606,123708749963454),(620,51133398310982),(640,123709488152729),(677,123709353918617),(694,1824004580007124998),(697,14899576977),(724,57177356402705),(725,68725986926624),(726,8338919220998489505940),(728,238708374114467845),(732,224851335888900),(734,382845004546236437),(735,3252501),(739,3252503),(741,3320765255823988736044),(742,1841985443277717510),(745,3320796782121629925382),(748,3252517),(751,3350821),(754,3252519),(759,217707194990636),(761,222105241501740),(762,224854020571180),(768,9664471121),(769,8117526762517664243845),(770,3320792278522472734724),(771,3252549),(775,222657145061452),(776,119861063303365),(778,68726724927508),(779,11953958580309222031364),(780,123709756735703),(783,563000536124137532),(787,490934144717930540),(789,1040450275608535175),(791,8043753310768959438996),(803,1787976885586771972),(829,123709488275664),(836,896317492863058052),(870,56631157776466),(871,7674638256168252833927),(874,69827377741886),(875,51682885672982),(877,990910129816895621),(880,56631157776406),(881,563003286044188704),(885,51682885394454),(895,17114267826),(920,387322213545590788),(924,69827377725500),(928,1745043),(936,572010484829143110),(941,3837386660635610390535),(942,1677885457),(949,68727664902197),(952,572010484829167686),(958,727940178934488086356751859717),(962,120960776315013),(964,69827377856604),(965,122060220833945),(967,136903694426260),(974,218254266122244),(982,490941842641748012),(985,53332421550148),(987,139102986330285),(989,15503655084),(992,217709342736460),(994,68725651431484),(1001,1139548159443697837),(1009,563000534983155732),(1017,38387490413869084560539692),(1027,14362140743),(1031,56630687973398),(1033,9664077865),(1039,69827377872958),(1042,572010485097603104),(1047,22542136057878),(1052,3837107434709061795847),(1053,109408386940936),(1056,8389361723),(1058,382828510462550021),(1061,990910129817288852),(1062,572024229395554336),(1063,69827377455136),(1065,22542136057876),(1066,69822142816288),(1068,122604070346814),(1069,127006345150599),(1073,68725584339004),(1074,222105241526313),(1076,567488191557648428),(1078,38386863166017186210103340),(1083,1824027674583752780),(1093,468427692862636064),(1097,123709488251033),(1102,972878684850626695),(1103,55615273738284145050394711),(1108,56631157776469),(1111,118761685950662),(1115,1842020078028251140),(1117,563003285842878496),(1127,1139548159443837116),(1132,53330475032593),(1137,118761551241352),(1138,999917328870793351),(1140,138003609223383),(1148,14698610903),(1163,9371990951566763212966),(1173,563003285440069692),(1175,15436030057),(1179,1139532205316579349),(1183,1013431976379072665),(1214,1139534415213011092),(1217,56630687506451),(1228,1139548160517742780),(1231,123709689569425),(1242,16980353230),(1243,122060287959187),(1246,3542193746401240399948),(1252,8744770122914773704864),(1254,572025878663061566),(1255,117661570228361),(1263,554003234286264407),(1269,53330475089945),(1277,69827377856572),(1284,572024229798330447),(1292,68726724976693),(1301,222109872152620),(1304,34088887328785),(1305,628949711434207393823413960864),(1309,14094074003),(1313,391835709247488007),(1322,572025877991931983),(1328,468400752277233669),(1339,108099036849946628),(1341,29140078370836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610296 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b3c0b2817f034d 0x184403e80930102 0x20c13f831f133e 0x52c24f865b04ee) (w 0x3a040c291085a 0x32c21680810f0a 0x19ba040c00b07c6 0x15240338081010a)) (q (w 0x1b04014842d00ae 0x12a40b381ae8053 0x68c16784df074e 0x201c3b886c51256) (w 0x1a9c34d800b0d72 0x1b040928291002a 0x15c2a486b102ee 0x110c45440678052))) (q (q (w 0x68c431815b0f5a 0xa441c28145078e 0x1bc360800b0d72 0x1ac400a86a70d36) (w 0x19c01480570a92 0x118415c824a80cf 0x2e4298809a80df 0x20602b80290d36)) (q (w 0x3942e9844b0d99 0x290c1c281f300fe 0x1ae43f1840f0102 0x1a6c14880b90016) (w 0x15c00a86a70052 0x52c03740578d82 0x19c02b86c50b36 0x19ba005c6c10016)))) (q (q (q (w 0x15e33783e903d6 0x23c44e881301c5 0x1e3c06180cf001e 0x5541f4866f04da) (w 0x1a6c00580570cde 0x1b0400a86a70052 0x2e404d400b80ce 0xa61548626802b)) (q (w 0x282202bc4af0651 0x22dc11540678896 0x4fc21e82d280df 0xac32d860100b6) (w 0x1a9c002838f0e82 0x2c0e386c3077e 0x1411780908057 0x1b0c3538261136a))) (q (q (w 0x245c0d8820306c2 0x125c1a68299038e 0xac265892f0312 0x1b1400585210b46) (w 0x2a015c66f0d62 0xe4036405b8026 0x212c16782431116 0x214c41780ad126e)) (q (w 0x134c1df86a700b6 0x71c361406d8016 0x504362806d0103 0xbb4398406d8056) (w 0x2bc42582cf0486 0x14c429882f015a 0x16c21c81410016 0x2c26983bf0d4e))))) (q (q (q (q (w 0xac03686c50102 0x5a015c66f0d62 0xb4361802b0ade 0x2c01580bb0d4e) (w 0xb402a86c2802f 0xac05d80170d4e 0x8c36140178016 0x2ec00486a7005b)) (q (w 0x185a029c00b0056 0x1f0430382550b62 0x13342d581f91176 0x1a9c0a082e90016) (w 0x241cd80bb00a6 0x5e00580170056 0x644407838b0c09 0x19bc00b86b08057))) (q (q (w 0x90c17188ae802f 0x1edc12e4053859e 0x4bc1b140558f76 0x10b402983b480db) (w 0xdac41d405387ae 0x116c1eb867b07a6 0x17943be879c8103 0x1f04323830a8107)) (q (w 0x1dc12040858c0a 0x4ac0d540778c2a 0x340128391068e 0xd407e84f7139e) (w 0x9ac097834d0532 0x1ba006c189092e 0x22c050402581e2 0x5c361875d0cb6)))) (q (q (q (w 0x2e44be869a80df 0x1b0c037808b815a 0x1b434d406f802e 0x1ae400b806f037a) (w 0x145425d83d480db 0xa8c3e98055034a 0x125c22d84330022 0xa4406b40118142)) (q (w 0x10ac00886c30a62 0x29ec32d80810d36 0x1b1402f84d30eba 0x1a6a008c00b0176) (w 0x4405680b900a6 0x5c290806d032a 0x1ae2008c6b90016 0xefc361829100ee))) (q (q (w 0x216c17e40538016 0x196c11080970532 0x5a451581810212 0x27ec2cf82a7065a) (w 0x15bc298803b0e72 0xa4435c84730a42 0x1a6c21683bf0d86 0x15600586a702fa)) (q (w 0x4f410883310095 0x3401a865b0062 0x1b0c1488497025e 0x62400586a7077e) (w 0x2d405780550d8a 0x5f434d86b900a6 0x2c00886a7002e 0x394041863e801b)))))) (q (q (q (q (q (w 0x185407a832d09c2 0x134c521820714f6 0x5a2018c05f0016 0x79c4fd8a2b065a) (w 0xd6148803b0e72 0xc7c00f80870131 0x3c03c860300ea 0x22415c899f0892)) (q (w 0x2b40f080350d8a 0x1d04216865b0062 0x654148849f0296 0x1a6c00684d300be) (w 0x1a9c1df817d0d86 0x11cc29086b90022 0x267a006c00b002e 0x55c22d8063080e))) (q (q (w 0x12ac045875d0cb6 0x4600680170d4e 0x123c1eb80150d35 0x1ce4204845b0296) (w 0x1b0c2cf85310522 0x1a9c05d86c50022 0x4600580170a42 0x1fcc2e581ed103d)) (q (w 0x48c257819707fe 0x2c14682e9099a 0x2d412a8084802b 0x12bc0cb80150f82) (w 0x260c17484cd0246 0xabc03d40158016 0x136420c89bd0c4a 0x3843b58551065a)))) (q (q (q (w 0x1b1414882b908c2 0x5f417486c3002a 0x5c2398011077e 0x46005800d099a) (w 0x10cc05080370601 0x22c362875d0cb6 0xefc35381950176 0x3425580170a42)) (q (w 0xaa00ac0110016 0xcf41578323004a 0x7e353880700fe 0x8840d686ff0d89) (w 0x1f8c11e832d0c4e 0xa4453d828d0c2a 0x1a6c0de801e8057 0x65401580b9016a))) (q (q (w 0x133400880150d86 0x5c0058521001a 0x1c40dc80a0801b 0x3433740118866) (w 0x1afc05d86a4801b 0x1b2c05d86aa802b 0x7e1968028802f 0xa635180bb0d6d)) (q (w 0x102013c295004d 0x1c0fa402b88b6 0xba4370880f0f8a 0xc600584cd0006) (w 0xdbc20a861f0611 0x14c41298750806b 0xc0918056806f 0xee148800b099a))))) (q (q (q (q (w 0x2c26980650785 0x134c00181a90be6 0x3cc2e540418016 0x65c0cc811300ba) (w 0x183c020800b09a6 0xc2578123032e 0x106174800b09a6 0x189c0c783bd06e9)) (q (w 0x182c174800b0006 0xabc034404b8bea 0x13641ad87ad0c82 0xc1e18a19000e) (w 0x14e174800b09a6 0x79c01b805d0331 0x12bc09181970082 0xba400584d30006))) (q (q (w 0x82c0f682c6806f 0x154427a89de8083 0x17d418880070c92 0x2c26980530096) (w 0x1a9a003c03705d2 0x23940074037814e 0xe3c30886db08ca 0x10e451d84071096)) (q (w 0x24350404b871e 0x15620a81c880a7 0xa02013c0270271 0x3202bc00d0336) (w 0x11c448b405d81b2 0x34031c19b0312 0x1a942b78497025e 0x1a60cd81d680cb)))) (q (q (q (w 0x3435280650d5a 0x17635886b900ba 0x1a424b812f00c5 0x34052810280c7) (w 0x18e031800c80cb 0xfda034c05d076e 0x3435883b7018e 0x176005805d00d2)) (q (w 0x1b5a034c06b0019 0x1dc422280590b7a 0x1a4002806280b3 0x18e00584ab00ba) (w 0xcc30b81c3017d 0x1a82019c09d0002 0x1a400d8521036e 0x1a6200dc00b00c6))) (q (q (w 0x2c031889f00b2 0x6c006819b00d2 0x16401d805c80b3 0xefc361401b8036) (w 0x6e353800b0036 0x19408d812d0f15 0x2c031800507b6 0x1600d800d0336)) (q (w 0x51c02b83df0d61 0x1600d8005001a 0x34134826f11c5 0x28c47c862e8037) (w 0xe3c1e8801b0c56 0x6e358805b001a 0x6c00683db0025 0x16a2009c6b10016))))))) (q (q (q (q (q (q (w 0x10cc32f869f029a 0xa1c148801d0812 0x6e0068155000a 0x2c05d85211465) (w 0xee22d800d07be 0x12f432f82a71461 0xec20484310e72 0x342808155000a)) (q (w 0x742b0804480af 0x6c02b84330772 0x26dc1c1800f00c2 0x6f422d8893007e) (w 0x40400585210a02 0x34009815507be 0x6c0ba8354803b 0x18433082130342))) (q (q (w 0x26dc28e8383001e 0x6f422d8893007e 0x404024801d0a02 0xf7c00580bb000a) (w 0x6e006801302aa 0x272408b89990075 0x23a418f81330862 0x140422d86190086)) (q (w 0x30c067800f01ba 0x4c1ef81550036 0x2c00284d3001a 0xe42e680548027) (w 0x894375875114aa 0xe1c15480510a1e 0x2734222873913f6 0x3407681a90a62)))) (q (q (q (w 0x1a9a00dc291000a 0x2c01680138026 0x143588073003b 0x29840198a76805b) (w 0xd40038027041e 0xc17480310082 0x4c00680ed0522 0x9f2003c00b000a)) (q (w 0x10dc16c807d0b5a 0x1b1424b82b901be 0x7400d80070d72 0x2c00980230d62) (w 0x34016815301a6 0xa9c40982c6800f 0x14740ec803d04c2 0xb7c1d7800f01d2))) (q (q (w 0x34c2a5842d0196 0xf9400e8291000a 0xc34d800d000e 0x2c269800b0026) (w 0x1618a8003800a 0x92003c00302d9 0x214c17480f70032 0x12a005c05f00fe)) (q (w 0x1a9c36180030376 0x3636086c30046 0x340018257049d 0xc9c3d6400d8d86) (w 0x19bc001802e8027 0x30400080ea8033 0x17bc04e85bf0b8e 0xfd442a884f01ee))))) (q (q (q (q (w 0xc02f802110a6 0x1c00680370736 0x2c35c40018032 0xe6c00080030042) (w 0xc00c80070766 0x77c360800709a6 0x110400940018006 0x1e426847b08fe)) (q (w 0x362a6809f0aa1 0x8a2009c0030499 0xc0b140198006 0x7600182708037) (w 0x9ea011c0030435 0xc14140258006 0xb600182c4804f 0xbe2017c00301a9))) (q (q (w 0xc07740318006 0xd600183b28067 0x99201bc00305ed 0xc12b40398006) (w 0xf600180d08077 0x732010c0030041 0xc16e403f8006 0x10e00180bc8083)) (q (w 0x36a022c0030189 0xc06640498006 0xe00183428097 0x207c14582930581) (w 0x233a028c0c90daa 0x11442bb831f0a5e 0xca02ac2bb087a 0xce2ef85b902f6)))) (q (q (q (w 0x190c18b840f0019 0x2dc0588032801b 0x344c185b88067 0x290c03f82d505a2) (w 0x3202bc53100ce 0x3602b80330152 0x1aca029c0530d39 0x2433a40298052)) (q (w 0x60c01340578ce2 0xa1c16482a704be 0x9e010803f0086 0x15ca01fc0010d35) (w 0x21b43298049087a 0xb2c0e288d90412 0x10e013802110aa 0x21940ba819d0599))) (q (q (w 0xa9c1548a2b04c2 0x11c13c860f0086 0x133c002866b104a 0xfc01380210032) (w 0x143364043806e 0xde01a80370086 0x11c13c8033062d 0x1ad4412805f10a6)) (q (w 0x133c01b803f0042 0x5640274043804e 0x2c400e87310026 0x17c42980f7015a) (w 0x642678043008f 0x9c01f8845076e 0x20e2021c0370042 0x74009873102b2)))))) (q (q (q (q (q (w 0x214c41780ad0162 0x10c35e84d300be 0xd400c8037108a 0xfc1db8021004e) (w 0x2401840138d82 0x2114023401d8002 0x5c00a84cf003a 0x8401380350032)) (q (w 0x1b041db8013007e 0x52c0bf802a8027 0x5e42980ad0096 0xa6c49f80dd00a9) (w 0x10434482a7001e 0xbc01c8003008a 0x204c0f8400f8032 0x2b405887310022))) (q (q (w 0x211402f885301ee 0x1ae4361800f0cde 0xfc1db8021006a 0x29c36080270026) (w 0x1c3c4400f8d82 0x92003c5310826 0x19ac008c039007a 0x8401f83f5000e)) (q (w 0x15b44294007804e 0x1abc269875b0027 0x1b8a00ec027006a 0x6c00e837f10ee) (w 0x17cc2ec8007108a 0xfd442788550bde 0x1e013803f0042 0xbc01c8689127d)))) (q (q (q (w 0x11415388590032 0x1c33780390006 0x1e00980268007 0x1d6c02682bd00a1) (w 0x176400d85f3000e 0x14c405988450bde 0xc42a884f07ea 0x134c0138021007e)) (q (w 0xc0c0f64003804e 0xcec3d988690066 0xd1411b844f13d6 0xcd437180ab1082) (w 0x54267841306fe 0xfc00183f5076e 0x1e0108027006a 0x6400380170051))) (q (q (w 0xedc01a801100ae 0xc00080270042 0x5fa001c6c1001e 0x1e01d8023005a) (w 0x92401340038006 0x1a9a007c00100a6 0x83c00f40038006 0x27ec16487390416)) (q (w 0x14361810f059a 0x433380530072 0x1601080270032 0xd4336830f0ce1) (w 0xc0028011004e 0x1a74267800a800b 0xd401080010d32 0x2e01380050006))))) (q (w 0x19c013805f0019 0xd435d808d0a62 0x14005800302fa 0xd40be86bb09a2) (w 0x16001800b004e 0x1400780090d81 0x380030002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h36 h44 h56 h58 h59 h64 h75 h78 h79 h91 h96 h100 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610296 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1169 85),(R u101 Z2317 101),Z3611⟩,⟨(R u78 Z293 78),(R u85 Z1490 85),Z2467,Z4032⟩,⟨(R Z613 u75 75),(R u36 Z1819 36),(R (R Z2855 u117 117) u120 120),(R Z613 u75 75)⟩,⟨(R (R Z962 u17 17) u27 27),(R (R Z2063 u100 100) u120 120),Z3245,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z64 65),Z1235,(R u78 Z2359 78),Z3742⟩,⟨(R u1 Z417 1),(R u78 Z1545 78),(R (R u114 Z2588 114) u122 122),Z4123⟩,⟨(R u78 Z709 78),Z1905,Z3052,(R u78 Z709 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3314 u96 96) u120 120),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2385,Z3816⟩,⟨(R Z484 u14 14),(R u32 Z1614 32),(R Z2641 u123 123),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u32 Z796 32),Z1958,(R u121 Z3138 121),(R u32 Z796 32)⟩,⟨Z1076,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3417,Z1076⟩⟩,⟨⟨Z172,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u79 Z2418 79),Z3917⟩,⟨Z505,(R (R Z1760 u97 97) u100 100),(R (R (R Z2776 u50 50) u53 53) u56 56),Z505⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1996 101),Z3199,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1112 85),Z2259,Z3498,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,Z2329,Z3639⟩,⟨(R u79 Z343 79),(R u32 Z1501 32),Z2478,Z4041⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u57 Z2925 57),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u91 Z971 91),(R u57 Z2074 57),Z3252,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 (R u91 Z1265 91) 121),Z2366,Z3747⟩,⟨(R u65 Z450 65),(R u32 Z1557 32),(R (R u114 Z2593 114) u122 122),Z4130⟩,⟨(R u78 Z723 78),(R u37 Z1910 37),(R (R Z3100 u122 122) u123 123),(R u78 Z723 78)⟩,⟨Z1036,Z2145,Z3318,Z1036⟩⟩,⟨⟨Z141,(R Z1337 u122 122),Z2394,Z3825⟩,⟨(R u78 Z491 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2646 u123 123),Z4166⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1969 37),Z3158,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1081 21),Z2201,Z3427,(R u21 Z1081 21)⟩⟩,⟨⟨Z179,(R u91 Z1428 91),Z2425,Z3930⟩,⟨(R (R Z533 u15 15) u27 27),(R u36 Z1773 36),Z2799,(R (R Z533 u15 15) u27 27)⟩,⟨(R u114 Z924 114),Z2009,(R Z3207 u122 122),(R u114 Z924 114)⟩,⟨(R u21 Z1131 21),Z2268,Z3506,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1196 32),Z2340,Z3663⟩,⟨Z400,(R u32 Z1513 32),Z2485,Z4048⟩,⟨(R u78 Z698 78),(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u78 Z698 78)⟩,⟨(R u91 Z982 91),(R u121 Z2096 121),(R Z3260 u123 123),(R u91 Z982 91)⟩⟩,⟨⟨Z88,(R u121 Z1280 121),(R u78 Z2370 78),Z3757⟩,⟨Z463,(R u91 Z1592 91),(R (R Z2616 u59 59) u179 179),(R (R Z4137 u56 56) u120 120)⟩,⟨(R u79 (R Z771 u75 75) 79),(R u101 Z1933 101),(R u57 Z3106 57),(R u79 (R Z771 u75 75) 79)⟩,⟨Z1041,(R Z2167 u122 122),Z3322,Z1041⟩⟩,⟨⟨(R u36 Z151 36),(R u91 Z1368 91),Z2409,Z3871⟩,⟨(R u78 Z497 78),(R u36 Z1723 36),(R u36 Z2657 36),(R u78 Z497 78)⟩,⟨(R u79 Z812 79),(R u37 Z1973 37),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z812 79)⟩,⟨(R u85 Z1104 85),(R (R Z2220 u75 75) u123 123),Z3473,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z192 u100 100),(R Z1446 u96 96),Z2429,Z3937⟩,⟨Z567,Z1785,Z2824,Z567⟩,⟨(R u114 Z929 114),Z2026,Z3231,(R u114 Z929 114)⟩,⟨(R u21 Z1144 21),(R Z2274 u100 100),Z3522,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1220,(R Z2351 u14 14),Z3670⟩,⟨Z404,Z1533,(R u114 Z2579 114),Z4117⟩,⟨(R u78 Z704 78),(R u101 Z1889 101),(R u121 Z2942 121),(R u78 Z704 78)⟩,⟨Z995,(R Z2112 u97 97),Z3293,Z995⟩⟩,⟨⟨(R u1 Z103 1),Z1305,(R u78 Z2374 78),Z3774⟩,⟨Z475,(R u91 (R u79 Z1598 79) 91),Z2627,(R (R Z4150 u56 56) u120 120)⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 Z1938 101),(R u57 Z3118 57),(R u79 (R Z776 u75 75) 79)⟩,⟨(R u85 Z1060 85),Z2181,Z3327,(R u85 Z1060 85)⟩⟩,⟨⟨Z158,(R (R u91 Z1389 91) u123 123),Z2414,Z3909⟩,⟨Z501,(R u114 Z1755 114),Z2682,Z501⟩,⟨Z883,(R u101 Z1986 101),Z3188,Z883⟩,⟨(R u85 Z1108 85),Z2252,Z3491,(R u85 Z1108 85)⟩⟩,⟨⟨Z286,(R Z1470 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4025⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1810,Z2850,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z943,Z2052,(R (R (R Z3236 u59 59) u64 64) u191 191),Z943⟩,⟨(R u85 Z1159 85),(R u37 Z2284 37),Z3559,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),(R u101 Z2320 101),Z3613⟩,⟨(R u79 Z331 79),(R u85 Z1493 85),Z2469,Z4033⟩,⟨(R Z614 u75 75),(R u36 Z1822 36),(R (R Z2856 u117 117) u120 120),(R Z614 u75 75)⟩,⟨(R u91 Z967 91),Z2064,Z3246,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2361,Z3743⟩,⟨(R u1 Z420 1),(R u78 Z1546 78),(R (R u114 Z2589 114) u122 122),Z4124⟩,⟨(R u78 Z719 78),(R u37 Z1906 37),Z3096,(R u78 Z719 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3315 u96 96) u120 120),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z127 65),Z1325,Z2387,Z3817⟩,⟨(R u78 Z486 78),(R u32 Z1620 32),(R Z2642 u123 123),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u32 Z797 32),(R u37 Z1959 37),(R u121 Z3143 121),(R u32 Z797 32)⟩,⟨(R u21 Z1077 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3420,(R u21 Z1077 21)⟩⟩,⟨⟨Z173,(R u91 Z1422 91),Z2420,Z3922⟩,⟨Z509,Z1765,(R u114 Z2796 114),Z509⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1997 101),Z3204,(R (R Z908 u17 17) u50 50)⟩,⟨Z1128,Z2261,Z3500,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1187 32),Z2330,Z3641⟩,⟨(R u79 Z344 79),(R u32 Z1504 32),Z2480,Z4043⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2926 57),(R u79 (R u78 Z645 78) 79)⟩,⟨Z972,(R u57 Z2076 57),Z3257,Z972⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1271 121),Z2367,Z3749⟩,⟨(R Z455 u75 75),(R u32 Z1562 32),Z2594,Z4131⟩,⟨(R u79 Z759 79),(R u37 Z1911 37),(R (R Z3101 u122 122) u123 123),(R u79 Z759 79)⟩,⟨Z1038,Z2152,Z3319,Z1038⟩⟩,⟨⟨Z146,(R Z1338 u122 122),Z2399,Z3854⟩,⟨(R u78 Z492 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2647,Z4167⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1970 37),Z3168,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1083 21),Z2207,Z3428,(R u21 Z1083 21)⟩⟩,⟨⟨Z181,(R u91 Z1429 91),(R u79 Z2426 79),Z3931⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z1774 36),(R (R Z2803 u117 117) u120 120),(R (R Z538 u15 15) u27 27)⟩,⟨(R u114 Z925 114),Z2011,(R Z3209 u122 122),(R u114 Z925 114)⟩,⟨(R u21 Z1133 21),(R Z2270 u100 100),Z3517,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1199 32),Z2341,Z3665⟩,⟨Z401,(R u32 Z1515 32),Z2487,Z4049⟩,⟨(R u78 Z700 78),(R u37 Z1875 37),(R u121 Z2939 121),(R u78 Z700 78)⟩,⟨(R Z985 u81 81),(R u121 Z2100 121),(R Z3262 u123 123),(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),Z1288,(R u78 Z2371 78),Z3765⟩,⟨Z469,(R u79 Z1595 79),(R (R Z2618 u59 59) u179 179),Z4138⟩,⟨(R u79 (R Z772 u75 75) 79),(R u101 Z1934 101),(R u57 Z3111 57),(R u79 (R Z772 u75 75) 79)⟩,⟨(R u21 Z1044 21),(R Z2168 u122 122),Z3323,(R u21 Z1044 21)⟩⟩,⟨⟨Z155,(R u91 Z1369 91),Z2411,Z3895⟩,⟨(R u78 Z498 78),(R u36 Z1725 36),(R u36 Z2667 36),(R u78 Z498 78)⟩,⟨(R u78 Z814 78),(R u37 Z1974 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u78 Z814 78)⟩,⟨(R u85 Z1105 85),(R (R Z2221 u75 75) u123 123),Z3475,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z193 u100 100),(R u21 Z1449 21),Z2435,Z3938⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1791 u33 33),(R (R Z2829 u53 53) u56 56),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z930 u81 81),(R u36 Z2029 36),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z930 u81 81)⟩,⟨(R Z1154 u151 151),(R Z2275 u100 100),Z3524,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1230 u96 96) u120 120),(R Z2353 u14 14),Z3689⟩,⟨Z405,(R u78 Z1536 78),(R u114 Z2580 114),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u78 Z705 78),(R u101 Z1891 101),(R u121 Z2943 121),(R u78 Z705 78)⟩,⟨(R (R Z1010 u28 28) u148 148),Z2117,Z3296,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3810⟩,⟨Z479,(R u79 Z1599 79),Z2630,Z4151⟩,⟨Z777,(R u101 Z1939 101),(R Z3129 u53 53),Z777⟩,⟨(R u85 Z1062 85),Z2188,Z3328,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z159 36),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R u79 Z2415 79),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u78 Z502 78),Z1756,(R u114 Z2688 114),(R u78 Z502 78)⟩,⟨Z894,(R u101 Z1987 101),Z3192,Z894⟩,⟨(R u85 Z1109 85),Z2253,Z3493,(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1475 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4027⟩,⟨Z606,Z1811,Z2851,Z606⟩,⟨Z946,(R (R Z2058 u100 100) u120 120),Z3239,Z946⟩,⟨(R u85 Z1166 85),(R u37 Z2287 37),Z3560,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1171 85),(R u101 Z2322 101),Z3632⟩,⟨(R u79 Z334 79),Z1496,Z2471,Z4039⟩,⟨(R Z615 u75 75),(R u36 Z1831 36),(R u57 Z2923 57),(R Z615 u75 75)⟩,⟨Z969,(R u57 Z2067 57),Z3247,Z969⟩⟩,⟨⟨(R u65 Z66 65),(R u57 Z1245 57),(R u78 Z2362 78),Z3745⟩,⟨(R u65 Z437 65),(R Z1548 u96 96),(R (R u114 Z2591 114) u122 122),Z4126⟩,⟨(R u78 Z720 78),(R u37 Z1907 37),Z3097,(R u78 Z720 78)⟩,⟨Z1017,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3316 u96 96) u120 120),Z1017⟩⟩,⟨⟨(R u65 Z130 65),Z1328,Z2388,Z3820⟩,⟨Z488,(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2644 u123 123),(R (R Z4164 u56 56) u120 120)⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 Z1960 37),(R u121 Z3144 121),(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1078 21),Z2197,Z3424,(R u21 Z1078 21)⟩⟩,⟨⟨Z175,(R u91 Z1423 91),(R u79 Z2421 79),Z3923⟩,⟨Z516,(R u36 Z1770 36),(R u114 Z2797 114),Z516⟩,⟨Z920,(R u101 Z1998 101),(R Z3205 u122 122),Z920⟩,⟨Z1129,Z2262,Z3501,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1190 32),Z2332,Z3644⟩,⟨(R u79 Z346 79),Z1507,Z2483,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2927 57),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u91 Z980 91),(R u57 Z2080 57),(R Z3258 u123 123),(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 (R u91 Z1274 91) 121),(R u78 Z2368 78),Z3752⟩,⟨Z459,(R (R Z1579 u15 15) u27 27),Z2607,Z4132⟩,⟨(R u79 Z760 79),(R u37 Z1913 37),(R (R Z3102 u122 122) u123 123),(R u79 Z760 79)⟩,⟨Z1039,(R Z2164 u122 122),Z3320,Z1039⟩⟩,⟨⟨Z149,(R Z1339 u122 122),(R Z2406 u15 15),Z3866⟩,⟨Z495,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u36 Z2655 36),Z495⟩,⟨(R u79 Z808 79),(R u37 Z1971 37),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z808 79)⟩,⟨(R u21 Z1085 21),(R Z2217 u123 123),Z3430,(R u21 Z1085 21)⟩⟩,⟨⟨Z184,(R u91 Z1430 91),(R u79 Z2427 79),Z3933⟩,⟨Z565,(R u36 Z1775 36),Z2806,Z565⟩,⟨(R u114 Z927 114),(R u36 Z2016 36),(R Z3210 u122 122),(R u114 Z927 114)⟩,⟨(R u21 Z1140 21),(R Z2271 u100 100),Z3519,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1205 u56 56),Z2343,Z3666⟩,⟨Z402,Z1518,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4114⟩,⟨(R u78 Z701 78),(R u37 Z1879 37),(R u121 Z2940 121),(R u78 Z701 78)⟩,⟨Z989,(R u121 Z2102 121),(R Z3263 u123 123),Z989⟩⟩,⟨⟨(R u1 Z92 1),Z1293,Z2372,Z3769⟩,⟨Z473,(R u91 (R u79 Z1596 79) 91),(R (R Z2619 u59 59) u179 179),Z4139⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 Z1936 101),(R u57 Z3112 57),(R u79 (R Z773 u75 75) 79)⟩,⟨(R u21 Z1046 21),(R Z2169 u122 122),Z3325,(R u21 Z1046 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u91 Z1372 91),(R u79 Z2412 79),Z3900⟩,⟨Z499,(R u36 Z1727 36),(R u114 Z2675 114),Z499⟩,⟨(R u78 Z816 78),(R Z1983 u167 167),Z3186,(R u78 Z816 78)⟩,⟨(R u85 Z1106 85),(R (R Z2222 u75 75) u123 123),Z3488,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1452 21),Z2437,Z3939⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1808,(R (R Z2830 u53 53) u56 56),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z936,(R Z2035 u56 56),(R (R (R Z3233 u59 59) u64 64) u191 191),Z936⟩,⟨(R u85 Z1156 85),Z2276,Z3525,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1233 u96 96) u120 120),(R Z2354 u14 14),Z3690⟩,⟨(R u1 Z408 1),(R u78 Z1543 78),(R u114 Z2583 114),Z4121⟩,⟨(R u78 Z706 78),(R u101 Z1895 101),(R u121 Z2944 121),(R u78 Z706 78)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2135,Z3302,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3811⟩,⟨(R Z480 u14 14),(R u32 Z1608 32),Z2636,Z4152⟩,⟨(R u32 Z794 32),(R u101 Z1941 101),(R u121 Z3132 121),(R u32 Z794 32)⟩,⟨(R u85 Z1066 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3412,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z160 36),(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2416,Z3915⟩,⟨(R u78 Z503 78),(R u114 Z1757 114),(R (R Z2698 u100 100) u120 120),(R u78 Z503 78)⟩,⟨Z897,(R u101 Z1988 101),Z3193,Z897⟩,⟨(R u85 Z1110 85),Z2255,Z3495,(R u85 Z1110 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u85 Z1481 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4030 u56 56) u120 120)⟩,⟨Z610,(R (R Z1813 u97 97) u100 100),Z2852,Z610⟩,⟨(R (R Z957 u17 17) u27 27),(R (R Z2060 u100 100) u120 120),Z3240,(R (R Z957 u17 17) u27 27)⟩,⟨(R u85 Z1167 85),(R u37 Z2290 37),Z3608,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1180,Z2325,Z3635⟩,⟨(R u79 Z335 79),Z1500,Z2473,Z4040⟩,⟨(R Z616 u75 75),(R u36 Z1834 36),(R u57 Z2924 57),(R Z616 u75 75)⟩,⟨(R u91 Z970 91),(R u57 Z2070 57),Z3251,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1256 u17 17) u27 27),(R u78 Z2365 78),Z3746⟩,⟨(R u65 Z441 65),Z1553,(R (R u114 Z2592 114) u122 122),(R (R Z4129 u56 56) u120 120)⟩,⟨(R u78 Z721 78),(R u37 Z1908 37),(R (R Z3099 u122 122) u123 123),(R u78 Z721 78)⟩,⟨Z1021,Z2144,Z3317,Z1021⟩⟩,⟨⟨(R Z139 u75 75),(R Z1336 u122 122),Z2390,Z3823⟩,⟨Z489,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2645 u123 123),Z4165⟩,⟨(R u79 (R u78 Z804 78) 79),(R u37 Z1961 37),(R Z3155 u117 117),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1080 21),Z2198,Z3425,(R u21 Z1080 21)⟩⟩,⟨⟨Z178,(R u91 Z1424 91),(R u79 Z2424 79),Z3929⟩,⟨Z521,(R u36 Z1771 36),(R u114 Z2798 114),Z521⟩,⟨(R u114 Z922 114),(R u101 Z2000 101),(R Z3206 u122 122),(R u114 Z922 114)⟩,⟨(R u21 Z1130 21),Z2265,Z3505,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1193 32),Z2335,Z3661⟩,⟨(R Z349 u69 69),(R u32 Z1511 32),Z2484,Z4047⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2928 57),(R u79 (R u78 Z648 78) 79)⟩,⟨Z981,(R u121 Z2093 121),(R Z3259 u123 123),Z981⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1277 91) 121),Z2369,Z3756⟩,⟨Z462,(R u91 (R u79 Z1591 79) 91),(R (R Z2615 u59 59) u179 179),Z4134⟩,⟨(R u79 Z765 79),(R u101 Z1932 101),Z3105,(R u79 Z765 79)⟩,⟨Z1040,(R Z2166 u122 122),Z3321,Z1040⟩⟩,⟨⟨(R u36 Z150 36),(R Z1340 u122 122),(R Z2408 u15 15),Z3868⟩,⟨(R u78 Z496 78),Z1712,Z2656,(R u78 Z496 78)⟩,⟨(R u79 Z810 79),(R u37 Z1972 37),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z810 79)⟩,⟨(R u85 Z1103 85),(R (R Z2219 u75 75) u123 123),Z3441,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z191 u100 100),Z1440,(R u79 Z2428 79),(R (R Z3936 u56 56) u120 120)⟩,⟨Z566,Z1782,Z2823,Z566⟩,⟨(R u114 Z928 114),(R u36 Z2022 36),Z3211,(R u114 Z928 114)⟩,⟨(R u21 Z1142 21),(R Z2273 u100 100),Z3521,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1214,Z2346,Z3668⟩,⟨Z403,(R u78 Z1532 78),(R u121 (R u114 Z2516 114) 121),Z4115⟩,⟨(R u78 Z703 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2941 121),(R u78 Z703 78)⟩,⟨Z992,(R u121 Z2106 121),Z3291,Z992⟩⟩,⟨⟨(R u1 Z102 1),Z1296,(R u78 Z2373 78),Z3773⟩,⟨Z474,(R u91 Z1597 91),Z2626,Z4140⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 Z1937 101),(R u57 Z3117 57),(R u79 (R Z775 u75 75) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2170,Z3326,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u36 Z157 36),(R u91 Z1378 91),Z2413,Z3907⟩,⟨Z500,(R (R Z1737 u33 33) u50 50),(R u114 Z2677 114),Z500⟩,⟨(R u78 Z818 78),(R u101 Z1985 101),Z3187,(R u78 Z818 78)⟩,⟨(R u85 Z1107 85),Z2250,Z3489,(R u85 Z1107 85)⟩⟩,⟨⟨Z285,(R u21 Z1456 21),Z2439,Z4017⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1809,Z2849,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z942,Z2046,(R (R (R Z3234 u59 59) u64 64) u191 191),Z942⟩,⟨(R u85 Z1157 85),(R u37 Z2278 37),Z3546,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1234 u96 96) u120 120),Z2358,Z3694⟩,⟨(R u1 Z414 1),Z1544,(R u114 Z2586 114),Z4122⟩,⟨(R u78 Z707 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u78 Z707 78)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3312 u96 96) u120 120),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3813⟩,⟨(R Z481 u14 14),(R u32 Z1609 32),Z2639,Z4153⟩,⟨Z795,Z1957,(R u121 Z3137 121),Z795⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3415,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u36 Z161 36),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R u79 Z2417 79),Z3916⟩,⟨(R u78 Z504 78),(R u114 Z1758 114),Z2753,(R u78 Z504 78)⟩,⟨Z900,(R u101 Z1995 101),Z3198,Z900⟩,⟨(R u85 Z1111 85),Z2256,Z3496,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u85 Z1488 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4031⟩,⟨(R Z612 u75 75),(R (R Z1814 u97 97) u100 100),(R (R Z2854 u117 117) u120 120),(R Z612 u75 75)⟩,⟨(R (R Z960 u17 17) u27 27),(R (R Z2062 u100 100) u120 120),Z3241,(R (R Z960 u17 17) u27 27)⟩,⟨(R u85 Z1168 85),(R u101 Z2316 101),Z3610,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

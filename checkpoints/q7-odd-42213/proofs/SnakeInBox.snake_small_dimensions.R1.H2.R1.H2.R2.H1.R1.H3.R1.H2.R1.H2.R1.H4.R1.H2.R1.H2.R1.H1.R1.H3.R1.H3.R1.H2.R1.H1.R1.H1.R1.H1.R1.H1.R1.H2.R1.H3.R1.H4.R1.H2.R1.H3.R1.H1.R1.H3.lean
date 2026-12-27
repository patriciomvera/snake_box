import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2563881 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564847) (lf 2056427) (lf 139650057355316)) (node (lf 10182981044251920580612) (lf 14027432133) (lf 17114816699) (lf 10182981044251920580612)) (node (lf 127005338443943) (lf 1827033) (lf 3309861) (lf 127005338443943)) (node (lf 11215841098488869093392) (lf 1827023) (lf 9664118800) (lf 11215841098488869093392))) (node (node (lf 11074117765) (lf 811075) (lf 69826572574767) (lf 15435874371)) (node (lf 14832328845) (lf 7449862223) (lf 1139548160517701820) (lf 14832328845)) (node (lf 483375) (lf 1810525) (lf 3309873) (lf 483375)) (node (lf 33538661834773) (lf 1153045214564942032) (lf 14227767320) (lf 33538661834773))) (node (node (lf 2751537157) (lf 5302181895) (lf 508966138500743216) (lf 15772319828)) (node (lf 158331889188880) (lf 62128917192781) (lf 141304359002361) (lf 158331889188880)) (node (lf 11879686309) (lf 16980353243) (lf 3227975) (lf 11879686309)) (node (lf 4228358203) (lf 468430992672604198) (lf 15033720928) (lf 4228358203))) (node (node (lf 1187857) (lf 1679555) (lf 141303956185305) (lf 138553901154406)) (node (lf 11611218085) (lf 14698586323) (lf 3260675) (lf 11611218085)) (node (lf 4228243471) (lf 12913288357932669026382) (lf 3162467) (lf 4228243471)) (node (lf 12685058221) (lf 66528037642281) (lf 15771959336) (lf 12685058221)))) (node (node (node (lf 1597573) (lf 17114325167) (lf 62129722466349) (lf 15033172022)) (node (lf 14295670933) (lf 14832738501) (lf 68726792364093) (lf 14295670933)) (node (lf 26940786663461) (lf 16711885013) (lf 3227943) (lf 26940786663461)) (node (lf 97318390276241) (lf 53332690051105) (lf 126453501706256) (lf 97318390276241))) (node (node (lf 13221798021) (lf 1859779) (lf 140203773452495) (lf 1925315)) (node (lf 120956615032972) (lf 14027448463) (lf 69827243532351) (lf 120956615032972)) (node (lf 1532077) (lf 53332555767885) (lf 3309885) (lf 1532077)) (node (lf 29140413874196) (lf 13060772241828601151522) (lf 1925144) (lf 29140413874196))) (node (node (lf 2751668233) (lf 126457663250626) (lf 811091) (lf 139652204838996)) (node (lf 417827) (lf 62128917192721) (lf 17249067257) (lf 417827)) (node (lf 11611185293) (lf 139103322218701) (lf 3244363) (lf 11611185293)) (node (lf 12819341499) (lf 1071984270166999238) (lf 1335408) (lf 12819341499))) (node (node (lf 936845489248256140) (lf 1794255) (lf 16712007896) (lf 16643981419)) (node (lf 99517413499013) (lf 46734814781461) (lf 3211529) (lf 99517413499013)) (node (lf 12819243183) (lf 140202833862875) (lf 3309933) (lf 12819243183)) (node (lf 16980091053) (lf 15638257833) (lf 139649252048936) (lf 16980091053)))) (node (node (node (lf 2483101701) (lf 17181425852) (lf 16980484269) (lf 917558)) (node (lf 1677885448) (lf 14832738445) (lf 68726725247036) (lf 1677885448)) (node (lf 468400752277372936) (lf 6376104027) (lf 3195179) (lf 468400752277372936)) (node (lf 3691421747) (lf 53332622934048) (lf 138548129792016) (lf 3691421747))) (node (node (lf 1122313) (lf 11953868503918561476612) (lf 1144045712696787118) (lf 16644595832)) (node (lf 120958896734348) (lf 16040714383) (lf 69827176415294) (lf 120958896734348)) (node (lf 1532067) (lf 12839366271999406669900) (lf 3350935) (lf 1532067)) (node (lf 103366241173652) (lf 129757943185572) (lf 17046683672) (lf 103366241173652))) (node (node (lf 9731940485) (lf 57179973926980) (lf 2056419) (lf 15033303136)) (node (lf 1466531) (lf 114912791199888) (lf 17249050849) (lf 1466531)) (node (lf 8707709976289488437388) (lf 14832804045) (lf 3162451) (lf 8707709976289488437388)) (node (lf 1548349) (lf 1908841) (lf 98967321215016) (lf 1548349))) (node (node (lf 1220629) (lf 1053962173398220994) (lf 8389615707) (lf 17046683755)) (node (lf 30239724216359) (lf 46734747664404) (lf 3178785) (lf 30239724216359)) (node (lf 16040452263) (lf 1843423) (lf 3285391) (lf 16040452263)) (node (lf 16980091053) (lf 1925227) (lf 116560312827956) (lf 16980091053)))) (node (node (node (lf 4630814725) (lf 1597507) (lf 69826572574823) (lf 14227767363)) (node (lf 1794203) (lf 6376005711) (lf 141304224522429) (lf 1794203)) (node (lf 1044931881915957412) (lf 4501428942933745877018) (lf 3326251) (lf 1044931881915957412)) (node (lf 3691405331) (lf 141302345474257) (lf 12080021528) (lf 3691405331))) (node (node (lf 2751537159) (lf 14295801989) (lf 62129722499121) (lf 17047249022)) (node (lf 12819062927) (lf 7583965263) (lf 1153061709118554302) (lf 12819062927)) (node (lf 7315267629) (lf 139103322218715) (lf 3293509) (lf 7315267629)) (node (lf 34088551858214) (lf 1892455) (lf 1335350) (lf 34088551858214))) (node (node (lf 918828891648401540) (lf 745549) (lf 1859763) (lf 15435915366)) (node (lf 29139809902597) (lf 6107603027) (lf 3187075) (lf 29139809902597)) (node (lf 7449485359) (lf 1826911) (lf 3211615) (lf 7449485359)) (node (lf 1423205656064114732) (lf 8121032807) (lf 116559507521576) (lf 1423205656064114732))) (node (node (lf 29138736029701) (lf 7315529805) (lf 17114833147) (lf 17046683760)) (node (lf 56628540203047) (lf 990910679573217428) (lf 3326241) (lf 56628540203047)) (node (lf 1450033) (lf 17114587355) (lf 9663873040) (lf 1450033)) (node (lf 1432179320012849198) (lf 1007723) (lf 15772057652) (lf 1432179320012849198))))) (node (node (node (node (lf 155655) (lf 17114325167) (lf 1941613) (lf 548918)) (node (lf 10182981059645083369476) (lf 14832771277) (lf 9372081034554964132026) (lf 10182981059645083369476)) (node (lf 95668787273890) (lf 1777863) (lf 3326245) (lf 95668787273890)) (node (lf 11879702697) (lf 2089183) (lf 13087408144) (lf 11879702697))) (node (node (lf 13221601413) (lf 1614019) (lf 69826438291535) (lf 15436636262)) (node (lf 14832607387) (lf 14027448519) (lf 1153060608667254972) (lf 14832607387)) (node (lf 10994736881380318609442) (lf 53332555817045) (lf 3326257) (lf 10994736881380318609442)) (node (lf 33538661720085) (lf 1153045214564909264) (lf 15033171992) (lf 33538661720085))) (node (node (lf 22541666230281) (lf 6912794631) (lf 1007715) (lf 14227996756)) (node (lf 158336117121040) (lf 7584096337) (lf 141304359002337) (lf 158336117121040)) (node (lf 12685025453) (lf 123709890928845) (lf 3342663) (lf 12685025453)) (node (lf 4094124083) (lf 495453140528185382) (lf 15436374118) (lf 4094124083))) (node (node (lf 26940249612297) (lf 1794253) (lf 140754200363224) (lf 139653412798566)) (node (lf 99517145063557) (lf 1794259) (lf 3293443) (lf 99517145063557)) (node (lf 7449600047) (lf 1576329145255452750) (lf 3228003) (lf 7449600047)) (node (lf 1548469) (lf 7584161833) (lf 11275206696) (lf 1548469)))) (node (node (node (lf 13020446852) (lf 12819341489) (lf 13429734148749316948012) (lf 15435874358)) (node (lf 116560313360516) (lf 15906480325) (lf 68727664902236) (lf 116560313360516)) (node (lf 22542605918217) (lf 16711950553) (lf 3309863) (lf 22542605918217)) (node (lf 11879686289) (lf 53332689952801) (lf 15771762704) (lf 11879686289))) (node (node (lf 2617319431) (lf 1613893) (lf 140203773452463) (lf 917571)) (node (lf 120958896783508) (lf 16040714439) (lf 69826438225983) (lf 120958896783508)) (node (lf 1433763) (lf 68725987057749) (lf 3326269) (lf 1433763)) (node (lf 270245118056103956) (lf 1892579) (lf 917528) (lf 270245118056103956))) (node (node (lf 79790579942186610048679940) (lf 5436399685) (lf 811059) (lf 126458870415456)) (node (lf 811043) (lf 123709085573265) (lf 17249067233) (lf 811043)) (node (lf 15906218149) (lf 15101305037) (lf 3260747) (lf 15906218149)) (node (lf 12550824091) (lf 1071984270166999206) (lf 16644333688) (lf 12550824091))) (node (node (lf 936845489248256136) (lf 1925327) (lf 140754200363224) (lf 16644923512)) (node (lf 12148056197) (lf 51132995510293) (lf 3178773) (lf 12148056197)) (node (lf 11879702671) (lf 15101321435) (lf 3342701) (lf 11879702671)) (node (lf 2072765) (lf 136904835915945) (lf 12080037940) (lf 2072765)))) (node (node (node (lf 4630585349) (lf 140750240579760) (lf 15906480301) (lf 16643981366)) (node (lf 2147688456) (lf 15906480269) (lf 141304224768237) (lf 2147688456)) (node (lf 468400752277356552) (lf 6241869907) (lf 3244331) (lf 468400752277356552)) (node (lf 3959857203) (lf 53332622835744) (lf 139647641436176) (lf 3959857203))) (node (node (lf 1140924423) (lf 14295867589) (lf 62129856946257) (lf 16912449603)) (node (lf 1269903) (lf 8781650092566125265038) (lf 69826371108926) (lf 1269903)) (node (lf 1053944579064430754) (lf 12839492374438441861196) (lf 3178821) (lf 1053944579064430754)) (node (lf 99517749035156) (lf 127558517031076) (lf 11275624488) (lf 99517749035156))) (node (node (lf 11611021453) (lf 57179302821896) (lf 2056403) (lf 136354475212896)) (node (lf 1859747) (lf 123159329751184) (lf 17249018081) (lf 1859747)) (node (lf 1433647) (lf 16980353237) (lf 3277139) (lf 1433647)) (node (lf 68723570860085) (lf 66528037642343) (lf 11274731560) (lf 68723570860085))) (node (node (lf 29138736029715) (lf 1679437) (lf 8389615675) (lf 17047576702)) (node (lf 30239321546759) (lf 50583239688212) (lf 3211553) (lf 30239321546759)) (node (lf 16040583343) (lf 140202833862863) (lf 3252619) (lf 16040583343)) (node (lf 1564735) (lf 893035) (lf 123157382692916) (lf 1564735)))) (node (node (node (lf 10000343173) (lf 565315) (lf 62129856897103) (lf 14228676692)) (node (lf 14698373275) (lf 7449747535) (lf 1153060609606910172) (lf 14698373275)) (node (lf 1044931881915941000) (lf 14967087323) (lf 3178801) (lf 1044931881915941000)) (node (lf 12550840499) (lf 141302345441489) (lf 442392) (lf 12550840499))) (node (node (lf 1140924421) (lf 954875284410613892) (lf 508967238281003088) (lf 123159530176596)) (node (lf 14966841499) (lf 62128917192783) (lf 1153061709118423230) (lf 14966841499)) (node (lf 4094009381) (lf 15101305051) (lf 3342661) (lf 4094009381)) (node (lf 4161200178) (lf 61029808136231) (lf 1335363) (lf 4161200178))) (node (node (lf 11745239183) (lf 745551) (lf 1728691) (lf 15772467302)) (node (lf 10773096719422698307588) (lf 5704933395) (lf 3195139) (lf 10773096719422698307588)) (node (lf 4228243495) (lf 69825498701915) (lf 3277151) (lf 4228243495)) (node (lf 12685107381) (lf 66527500754985) (lf 123156577386536) (lf 12685107381))) (node (node (lf 46730922074117) (lf 6241755205) (lf 16980599003) (lf 138555109113976)) (node (lf 56628540137479) (lf 972894631594852500) (lf 3178789) (lf 56628540137479)) (node (lf 62125695688745) (lf 1827035) (lf 10939924496) (lf 62125695688745)) (node (lf 1432213954964701230) (lf 1941739) (lf 12080513076) (lf 1432213954964701230))))) (node (node (node (node (lf 9518817198302440767492) (lf 2089151) (lf 68727060930637) (lf 1597494)) (node (lf 12147925125) (lf 15906513101) (lf 2072701) (lf 12147925125)) (node (lf 126455515504802) (lf 122060287918278) (lf 3162407) (lf 126455515504802)) (node (lf 11879702673) (lf 1843297) (lf 116557896908816) (lf 11879702673))) (node (node (lf 11074183301) (lf 1630403) (lf 69826438291503) (lf 1925187)) (node (lf 14832279693) (lf 14966989007) (lf 2089087) (lf 14832279693)) (node (lf 1433773) (lf 68725987057755) (lf 3178813) (lf 1433773)) (node (lf 32988906012708) (lf 1153045214430691536) (lf 15435874328) (lf 32988906012708))) (node (node (lf 1677860873) (lf 12027736546106338197510) (lf 1007699) (lf 136353669906516)) (node (lf 303139) (lf 6510223377) (lf 17249067261) (lf 303139)) (node (lf 15906250925) (lf 139103322218709) (lf 3162443) (lf 15906250925)) (node (lf 4094124059) (lf 131407277777095) (lf 1335403) (lf 4094124059))) (node (node (lf 792713258540826760) (lf 1925325) (lf 17181909224) (lf 917611)) (node (lf 12148088997) (lf 1744981) (lf 3326211) (lf 12148088997)) (node (lf 4058562945784431820814) (lf 1576329145188302926) (lf 3342691) (lf 4058562945784431820814)) (node (lf 16980091061) (lf 8121032745) (lf 136350717116456) (lf 16980091061)))) (node (node (node (lf 1089541) (lf 12752224432) (lf 13429788191944845393964) (lf 876598)) (node (lf 18143619751945) (lf 13758931085) (lf 68727664902204) (lf 18143619751945)) (node (lf 26940786663433) (lf 136904298930389) (lf 3326247) (lf 26940786663433)) (node (lf 11879653521) (lf 53332555735073) (lf 9664593936) (lf 11879653521))) (node (node (lf 4764803079) (lf 5704884293) (lf 140203773255855) (lf 1597552)) (node (lf 120958896783500) (lf 13893165199) (lf 69827176546398) (lf 120958896783500)) (node (lf 1532079) (lf 68725987057741) (lf 3211583) (lf 1532079)) (node (lf 32988905898004) (lf 15637979301) (lf 16643981336) (lf 32988905898004))) (node (node (lf 92918464454789) (lf 4765294601) (lf 679987) (lf 15033262176)) (node (lf 1351843) (lf 123709085556881) (lf 141304224751841) (lf 1351843)) (node (lf 15906349229) (lf 16980386013) (lf 3293515) (lf 15906349229)) (node (lf 16845856923) (lf 1044962122311188646) (lf 16912769148) (lf 16845856923))) (node (node (lf 936845489248239752) (lf 1794243) (lf 2056315) (lf 16912449643)) (node (lf 6641602578041397330052) (lf 50583239802948) (lf 3195157) (lf 6641602578041397330052)) (node (lf 16040468655) (lf 15101321423) (lf 3162479) (lf 16040468655)) (node (lf 12685058221) (lf 16712016041) (lf 12080144436) (lf 12685058221)))) (node (node (node (lf 2483200005) (lf 17181425840) (lf 1135037413930401964) (lf 16912449590)) (node (lf 17593863929864) (lf 1695823) (lf 141304224768221) (lf 17593863929864)) (node (lf 128104984289447) (lf 6376087635) (lf 3260715) (lf 128104984289447)) (node (lf 3557187603) (lf 53332488618016) (lf 1335320) (lf 3557187603))) (node (node (lf 22541666164743) (lf 117111747289221) (lf 62129856946225) (lf 16913031292)) (node (lf 1564827) (lf 1712209) (lf 141304358985967) (lf 1564827)) (node (lf 3288703013) (lf 12839492372788973043788) (lf 3195205) (lf 3288703013)) (node (lf 846776247694688404) (lf 129757540286628) (lf 12080930868) (lf 846776247694688404))) (node (node (lf 13758505101) (lf 57179973926920) (lf 2056371) (lf 138553498501216)) (node (lf 1351717) (lf 123159329734800) (lf 1157564759124410592) (lf 1351717)) (node (lf 3288719399) (lf 16980353229) (lf 3178845) (lf 3288719399)) (node (lf 68723570810925) (lf 7584161895) (lf 11274838056) (lf 68723570810925))) (node (node (lf 46730922074131) (lf 5436448837) (lf 8523833435) (lf 16643981424)) (node (lf 56628540153895) (lf 121510599237829) (lf 3244321) (lf 56628540153895)) (node (lf 16040452239) (lf 15101321423) (lf 3187075) (lf 16040452239)) (node (lf 69823216705591) (lf 909419) (lf 126455917625396) (lf 69823216705591)))) (node (node (node (lf 13221568645) (lf 581699) (lf 62129856897071) (lf 15033172035)) (node (lf 12684845205) (lf 6375989319) (lf 1153060609606910140) (lf 12684845205)) (node (lf 385069) (lf 14832853147) (lf 3211569) (lf 385069)) (node (lf 102266662445218) (lf 1013431976714764496) (lf 548888) (lf 102266662445218))) (node (node (lf 22541666164741) (lf 1630279) (lf 508967238281003056) (lf 126458065109076)) (node (lf 122058542629006) (lf 6510223437) (lf 1153061708313116862) (lf 122058542629006)) (node (lf 7315234853) (lf 139103053766869) (lf 3162439) (lf 7315234853)) (node (lf 3691397158) (lf 495453140528414790) (lf 1597603) (lf 3691397158))) (node (node (lf 13892722831) (lf 12175328519692063703106) (lf 137454121795762) (lf 15435956326)) (node (lf 10773132750418740527108) (lf 12470404363979179180050) (lf 3227907) (lf 10773132750418740527108)) (node (lf 3154436111) (lf 69825498701903) (lf 3318163) (lf 3154436111)) (node (lf 1548475) (lf 7047274537) (lf 126455112319016) (lf 1548475))) (node (node (lf 46732801155093) (lf 7315497029) (lf 16980598971) (lf 139654620758136)) (node (lf 88859811084653856798556166) (lf 990909030104334484) (lf 3195173) (lf 88859811084653856798556166)) (node (lf 62125695672361) (lf 17114587355) (lf 92368640737296) (lf 62125695672361)) (node (lf 1564859) (lf 1958123) (lf 136351522422836) (lf 1564859))))) (node (node (node (node (lf 1335429) (lf 17114325179) (lf 68727060930605) (lf 14227767350)) (node (lf 14295408773) (lf 14027432077) (lf 68727732019261) (lf 14295408773)) (node (lf 1384489) (lf 15101272277) (lf 3211559) (lf 1384489)) (node (lf 11879686313) (lf 53332690051153) (lf 123154966773776) (lf 11879686313))) (node (node (lf 13221666949) (lf 1728707) (lf 110621361574202983892762670) (lf 1597547)) (node (lf 103364428988556) (lf 16040730831) (lf 69827243663455) (lf 103364428988556)) (node (lf 1417379) (lf 68725718605909) (lf 3244349) (lf 1417379)) (node (lf 32988906012692) (lf 1859683) (lf 876568) (lf 32988906012692))) (node (node (lf 2751602697) (lf 15503843527) (lf 1007667) (lf 138552693194836)) (node (lf 319523) (lf 7583965201) (lf 141304358969569) (lf 319523)) (node (lf 12684992677) (lf 15101305045) (lf 3195211) (lf 12684992677)) (node (lf 8254890043) (lf 128108608413863) (lf 1925283) (lf 8254890043))) (node (node (lf 936828446616682632) (lf 1695939) (lf 17181909208) (lf 1925232)) (node (lf 11342749829) (lf 51132995625029) (lf 3350935) (lf 11342749829)) (node (lf 11879702695) (lf 15101321435) (lf 3178861) (lf 11879702695)) (node (lf 1548461) (lf 16712016103) (lf 138549740404776) (lf 1548461)))) (node (node (node (lf 1409359877) (lf 140750240579760) (lf 16980484301) (lf 1925174)) (node (lf 2147688468) (lf 15906611405) (lf 68727664771132) (lf 2147688468)) (node (lf 468396903785332744) (lf 136354476007636) (lf 3162411) (lf 468396903785332744)) (node (lf 1466419) (lf 53332622934096) (lf 136349106503696) (lf 1466419))) (node (node (lf 4765048839) (lf 5704818693) (lf 1076488969238724782) (lf 16643981379)) (node (lf 990895282450497676) (lf 16040845519) (lf 69827176546366) (lf 990895282450497676)) (node (lf 1925295) (lf 68725718556749) (lf 3277119) (lf 1925295)) (node (lf 103366241173668) (lf 129757943185604) (lf 16912449560) (lf 103366241173668))) (node (node (lf 11275411588) (lf 5436399625) (lf 67076786634802) (lf 15772418144)) (node (lf 1368227) (lf 123159329751244) (lf 17249050873) (lf 1368227)) (node (lf 15906218125) (lf 139103053717709) (lf 3342667) (lf 15906218125)) (node (lf 9224227824150620029082) (lf 1071983720075411622) (lf 17046986878) (lf 9224227824150620029082))) (node (node (lf 5570207763) (lf 1925339) (lf 8523849851) (lf 16913358972)) (node (lf 1368103) (lf 50583239802900) (lf 3277077) (lf 1368103)) (node (lf 12819226791) (lf 17114603743) (lf 3260783) (lf 12819226791)) (node (lf 16980091061) (lf 136355080093864) (lf 13087703092) (lf 16980091061)))) (node (node (node (lf 4630683653) (lf 17181409456) (lf 1957999) (lf 17046683702)) (node (lf 1532059) (lf 5436465223) (lf 141304224653533) (lf 1532059)) (node (lf 128104984289445) (lf 8255168603) (lf 3309867) (lf 128104984289445)) (node (lf 3959873587) (lf 123709890961617) (lf 11274616856) (lf 3959873587))) (node (node (lf 1677795335) (lf 13758931077) (lf 62129856716849) (lf 17046683715)) (node (lf 1826971) (lf 6510223439) (lf 1153061709118554334) (lf 1826971)) (node (lf 4094042157) (lf 123709890978005) (lf 3227973) (lf 4094042157)) (node (lf 103366241058964) (lf 129757942939812) (lf 442403) (lf 103366241058964))) (node (node (lf 13758472325) (lf 57179973910536) (lf 1859795) (lf 139653010145376)) (node (lf 29140078370853) (lf 1728595) (lf 3162371) (lf 29140078370853)) (node (lf 4228259887) (lf 9298167940976811344076) (lf 3277149) (lf 4228259887)) (node (lf 1423171021246464044) (lf 62129454243881) (lf 13087604776) (lf 1423171021246464044))) (node (node (lf 46732801122323) (lf 6241787981) (lf 8523833403) (lf 16912449648)) (node (lf 30239724199943) (lf 990910679573217476) (lf 3293473) (lf 30239724199943)) (node (lf 8781505959783715618958) (lf 17114603743) (lf 3219847) (lf 8781505959783715618958)) (node (lf 69823216672815) (lf 876643) (lf 12080472116) (lf 69823216672815)))) (node (node (node (lf 10000375941) (lf 680003) (lf 69826572574799) (lf 15033983072)) (node (lf 12684845197) (lf 7449731143) (lf 1153060609606779068) (lf 12684845197)) (node (lf 483373) (lf 9224371956933029675162) (lf 3244337) (lf 483373)) (node (lf 1482805) (lf 1153045214564942040) (lf 1597464) (lf 1482805))) (node (node (lf 1677795333) (lf 6912860231) (lf 508967238012370992) (lf 14227955796)) (node (lf 53328528744465) (lf 7583965261) (lf 1148555359906676926) (lf 53328528744465)) (node (lf 7315365933) (lf 14832853205) (lf 3211591) (lf 7315365933)) (node (lf 4161200166) (lf 495453140528414758) (lf 14228414548) (lf 4161200166))) (node (node (lf 113261375783055) (lf 1695949) (lf 2039929) (lf 136354877866086)) (node (lf 99517413531813) (lf 1745107) (lf 3252619) (lf 99517413531813)) (node (lf 7449468967) (lf 1576312652513886286) (lf 3342687) (lf 7449468967)) (node (lf 16980091067) (lf 8121098345) (lf 11275165736) (lf 16980091067))) (node (node (lf 46732801122309) (lf 7315628109) (lf 17114816731) (lf 139654889193596)) (node (lf 88859811120685952352403462) (lf 990910679573102740) (lf 3227941) (lf 88859811120685952352403462)) (node (lf 62125695639569) (lf 17114587343) (lf 98965710602256) (lf 62125695639569)) (node (lf 17114325179) (lf 1925347) (lf 138550545711156) (lf 17114325179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23a340c3530941 0x7b40db468380fa 0x6da342c08501d2 0x12c2071c08501c6) (w 0x524053468788de 0x11141764689828e 0x80c099468b8916 0x111425841ff83fe)) (q (w 0x1a3e03e81a68d1b 0xdfc18246918322 0xf0422581bc8d27 0x7dc07881b88783) (w 0x13ec28980db0246 0x135c26e84d909be 0x5d402f4695800a 0x1a5e20c84ae80bf))) (q (q (w 0x24a34cc453096d 0x111c0dd469b808a 0x1a7e0c881ba8d3b 0x180426084790935) (w 0x1952350c5fd0bfe 0x4ca351c4cf09a6 0x127a0fec1fd0402 0x19fa352c479098a)) (q (w 0x151a353c4c9099e 0x79435246a98aee 0xddc265839e8d57 0x1abe1e9843e8d5b) (w 0x19f2358c2050975 0x1a9e353867b098a 0x4ca359c4790939 0x5740dc46b5830e)))) (q (q (q (w 0x6440d4415d82c2 0xc8420184a082c3 0x145c2ae854c8d6f 0x6da35cc12304ba) (w 0x79424f40df81be 0x1af610282148d77 0x146609184e70a31 0x4ca35fc2df05f1)) (q (w 0xd4c17c46c188fa 0x172c318800a8d87 0x1b1619585ae8c63 0xc7a363c4750961) (w 0x145c09146c988f6 0x1b2e20c84b28a2f 0x192366c4030761 0x11bc24746cf80a2))) (q (q (w 0xa0414283ae8da3 0x69a36ac2cf0da7 0x8ac12846d7889a 0x1b6e0c881b88db3) (w 0x15e236ec479096d 0x15cc26e46df808e 0xecc0a584148dc3 0x52c08d46e3875e)) (q (w 0x94208dc415028a 0x1b842a4414b847a 0x12fa370c25d000a 0x3bc0de46e588aa) (w 0x1ba60c881a48dcf 0xc7a375c099063d 0xec2376c0990682 0x7c409946ef881e))))) (q (q (q (q (w 0x139c27241df83be 0x139e366848a89cb 0x1b3623784030915 0xf1e1e3830308d1) (w 0xe3a378c46f0915 0x11ec22e46f38586 0x1bde22381b88deb 0xe4a37cc0d50351)) (q (w 0xcac24546fb8586 0x1bfe16183948dfb 0x4ca380c30908c5 0xb0c12a47038902) (w 0x1c1e024870587c6 0x6440de4709847a 0x1c36203848c8e17 0x7f2387c3e30221))) (q (q (w 0x1c4610b821503ce 0x12389c2c90725 0xbba26ec4df09ba 0x1c560d484df889a) (w 0x122a38bc0bf0729 0x159c205471984fa 0x1c6e12e854509b2 0x12ba38ec1010265)) (q (w 0x25c056471f83e6 0x1c8e03e81608e43 0x1c5a392c04904a9 0x1f438a47178586) (w 0x1c9e0c881a68e2b 0x942394c6ff0bf5 0x144c091472b8586 0x1cb622581b88a27)))) (q (q (q (w 0x1cbe17784450915 0x4ca2a4c54904b9 0x123a0edc1ed03b6 0x6d2398c2ed088a) (w 0x1baa399c6bb08aa 0xec2375c47f06fa 0x1f40d444138826 0x1cde26784648e6b)) (q (w 0x1ce602480450af9 0x12c239dc4110761 0xca4176473d888e 0x136426b80048e7f) (w 0x13660e8820c89af 0xe42381c4010e05 0x14b40fc47418656 0x1d1623c84b88e87))) (q (q (w 0x2523a3c1f3037d 0xc24234474980f2 0x1d3611c83b28e97 0xf8c024817f0221) (w 0x1d4602980688e9f 0x1d4e0d38447091d 0x12fa3aac2c50725 0x72c22e4757840e)) (q (w 0x75424641cd839a 0x1aa42ac4759880e 0x1d5a354c36504ba 0xcac37f47578902) (w 0x1d7619583948eb7 0x1c3a3afc0eb0365 0xa2c1d8470f8092 0x4423b1c3b30ec3)))))) (q (q (q (q (q (w 0xb1c22047658092 0x1da602480908ecf 0x76a3b5c2df05f5 0x1db610a8211030a) (w 0x9523b7c30b08cd 0x10642564771858e 0xf9c1d583cc8ee7 0x1dde269876e8eeb)) (q (w 0xc123bcc36d0609 0x12ea3bdc2e306ce 0x19bc0ed477d86de 0xf9c232477f83ca) (w 0x7740f381328f03 0x1e0e11583b483cf 0x10c229ac5770a69 0x52405847858556))) (q (q (w 0x1e1e07a83c28293 0xe8a3c4c46f0959 0xeb417d478b86e2 0x1e3e11e83ce8f1b) (w 0x11a23c8c32105fd 0xb1c12b479387ce 0x59e0b382148f2b 0x1e5e0f081db03fa)) (q (w 0x84410b818b03f9 0x61402d81768f33 0x7840ed879703fa 0x134c3c041778f32) (w 0x73e04b81ce83c3 0x40a3cbc4030769 0x106431e479b82de 0x10643c4479d8c86)))) (q (q (q (w 0x1e861d583ce8f3f 0x95a22cc459035d 0x139400247a38456 0x1e96023825689cb) (w 0x1e9e1638419087d 0x12fa3d4c4190879 0x11b425047ab882e 0xd1417c47ad8806)) (q (w 0x1ec60b687028f5f 0x12ba3d9c3ab0791 0x7cc25d47b588de 0x1ede223846d0376) (w 0x12ea3dcc4510769 0x1eee3818133040e 0x1e6a02fc2b100bd 0x1004241479b819e))) (q (q (w 0x10be1fe842e8907 0x8ea124c2250491 0x33c081423b8446 0x41606781048207) (w 0x1052218c3fd0861 0x334076441587f6 0x6760e5819c81db 0x10320e5c3fd0f09)) (q (w 0xfcc205440d87e6 0x3fe06380fe8817 0xb7207ec0c701f9 0x86c11842dd843e) (w 0x91610e82448463 0xea2213c3f5084d 0x31406d43a987ee 0x37606280dc81b7))))) (q (q (q (q (w 0x1e9a08dc3fb0235 0x31434a478587aa 0x138e2718004818b 0x1226dc4db0009) (w 0x143c091400589c2 0x143e288812289c3 0x972091c5150245 0x151c12e45118a8a)) (q (w 0x15162a5825c8a2b 0x9722a3c54d04b9 0x154c16e425d8a9e 0xb762a882dc8a97) (w 0xea22a6c5630751 0x15841d4454f8aca 0x14162ba85048753 0x15b229ec5750a79))) (q (q (w 0x15d427045518aea 0x14462ba851089c3 0xea216ec57505b9 0x15dc27643a98aea) (w 0x13f62bb84fc89db 0x143a26dc57709b5 0x15dc28a450f8aee 0x13fe2b984fe8a2b)) (q (w 0x14da284c5730a11 0x15cc2a045378ae6 0x15362b9854c8a83 0x122a9c5710add) (w 0x15c409140058ae2 0x15162b885448247 0x14e227bc55d09ed 0x157427145398aba)))) (q (q (q (w 0x151e2ae854689c7 0x1432281c5310a05 0x14c4295450d8a62 0x13e629884f88a57) (w 0x2a291c5310a45 0x99c00545318c52 0x89e113800a84cf 0x2a111c2230015)) (q (w 0x864005455d8c4e 0x896112800a8433 0x2a114c2290015 0x9b4005426184c2) (w 0x15862eb800a84db 0x2a2b1c61b0015 0x18e400545658c6a 0x15be316800a8adb))) (q (q (w 0x2a2b8c6050015 0x167c00545738c46 0x15de30f800a8aeb 0x2a2cfc5ef0015) (w 0x16f4138400b8b06 0x2600482708b07 0x14c2138c5c70b05 0x3440ce45318b8e)) (q (w 0x15762e2855c833b 0x8a210cc5bb0431 0x32c2a7422981a6 0xea606583a88a9f) (w 0x1582065c0cb0a99 0x16fc2b1454d8b66 0x158e2e685648ac3 0x15ba2b2c5cf0ad9))))))) (q (q (q (q (q (q (w 0x16e42b8456d8b92 0x15c62e185728adf 0x15da2b9c5950ae9 0x16d42cf45758b82) (w 0x2e2bd800a8aef 0xc8422b87970921 0x18c22bdc2ff05f6 0x17d22c1c66b0012)) (q (w 0x1d9a2cfc5fb0832 0x50c3d845bd87be 0x84425d8143897a 0xe0c2e3c205042a) (w 0x17be01281ae8baf 0x181616d82d90dc1 0x1b0230dc2c304ad 0x187e251849f028a))) (q (q (w 0x4ca311c4790975 0x832313c18b030a 0xd6c363462983e6 0xaec160825c8c5b) (w 0xe5435b84408577 0x73e0cd81ce8c6b 0x18e61f983f50879 0x11ec1bd82e30dd9)) (q (w 0x19ac313858e8d2b 0x15a420646b78b96 0xb6417745698a8e 0x1b1e0cc81ba8d83) (w 0xe42370c32305d9 0xbca376c32306b6 0x81430b47678032 0x1ec610286228f4f)))) (q (q (q (w 0x13ba3dec4c50706 0x1eb42564005800a 0x14403644ef8876 0x11dc19486b88f5b) (w 0x12cc258838f083e 0x100c21d47bf8c5a 0x1f0e10282128f83 0x1923e2c4190779)) (q (w 0xb041ca47c780a6 0xfcc1fa843a8583 0x1f2e02480928f93 0x10ea3d8c4c50f61) (w 0x123433647cd8832 0x75a3e7c3f307f2 0x1f4e28887d18a4a 0x7040fd81230a5d))) (q (q (w 0x1f5e0f982128fab 0x113a3ecc3f90915 0x11cc24747db832e 0x55c0ac84ae8fbb) (w 0x87c10d82ec8fbf 0x55c0ac84b28fc3 0x1f9626286b28fc7 0x43a3f3c1fd0425)) (q (w 0x1bdc3ef47e981aa 0x6fa37bc15702aa 0x113a3f5c15702aa 0xfcc3ec47ed8386) (w 0x1fbe09b84908fb3 0xef2002c0050105 0xe0c33f47f18542 0x173c33987e68fe7))))) (q (q (q (q (w 0x1fd6024810e8fcf 0x13742ab80750669 0x1cca3fbc5490a8a 0xfd4256473383ca) (w 0x11dc25847f987f2 0x1ff616f82fc8ff7 0xd741c9829b0959 0x200601482228fff)) (q (w 0x95a401c0490129 0xd40494805858a 0x1fbe09c87ee806b 0x1dfe0f285cd0efd) (w 0x201e16f808905f9 0x12ba400c0cd1001 0x284034480988ee 0x202e238848e8143))) (q (q (w 0x160a406c2d905d9 0x12f2407c3550682 0x1440344811840a 0xd741ad85469027) (w 0xd741ad8548902b 0x1b8616c86e0902f 0xbe240cc3830c91 0x1aca40dc2df0612)) (q (w 0xa8c167481d8982 0x1db40b981da903f 0x6ba0bbc79902ee 0x18523b6c0d1019a) (w 0x78c3b648218656 0x208e04c80a68edb 0x9c2412c3810609 0x8a411280d10dea)))) (q (q (q (w 0xf240b88102904f 0x17bc0d84829879a 0x20ae0b9842e8bdf 0x2c2416c6230dba) (w 0xa9c218482f80aa 0x201602288049063 0xadc128829d0725 0x20d604481b49067)) (q (w 0x18623f8c23f0fe1 0xe0c25f48378fc2 0x20ee07d81bc9073 0xefa41ec51709c6) (w 0x11b422184bf082e 0xf1c1e5483f891e 0xaac12443c78792 0x1d52420c3c50557))) (q (q (w 0x2940334755817e 0x210e2648466814b 0x1d12422c23905f5 0x133c2334745898a) (w 0x21261158796908f 0x212e20d823f0779 0x178a426c3d90bb9 0xeac1d8484f87be)) (q (w 0xf9c1d583ae90a3 0x774313871090a7 0x21560bc843c83bb 0x215e1f383ab078d) (w 0x12b242cc07d05dd 0x13fc2a4485b883e 0x7760ee879890bb 0x12ea42fc6270419)))))) (q (q (q (q (q (w 0xc1c35f48618992 0x218e02287948d7f 0x15323b8c0450ee1 0xcb437f4865810a) (w 0xc4418a82ee90cf 0x87c03e82f090d3 0x134c1cf486b8436 0xbdc01382f890db)) (q (w 0x1f8619587e090df 0x127a400c801036d 0x200417e487183d6 0x113a400c08903c6) (w 0x105c42b48738322 0x6dc075821890eb 0x8741ef872a90ef 0x1ac431b48798436))) (q (q (w 0x21c10c46b188de 0x21f643c862a90f7 0x1f6a43fc0e5036d 0xdcc25e4881838e) (w 0x8741f2825286e7 0x7ac25148838436 0x221e43e861c910b 0x220a438c4c510e1)) (q (w 0x78c43b48838092 0x21dc042821890ef 0x11e40f4849c90ef 0x13fc06d41e98822) (w 0xbe418388869113 0x186416f835310f6 0xdbc358488790d6 0x18dc43e861d0996)))) (q (q (q (w 0x87c227846d08de 0x64444386330442 0x180c2ce88770bda 0xc841a988368c07) (w 0x8440b4861e8d63 0x18942dd86b10e22 0x180c31781eb099e 0x20de26086228d63)) (q (w 0x211205ac0b50975 0xc2416f821910f6 0x1872422c6030c5e 0x18cc42286190fc2) (w 0xf9c23146338d62 0x18bc3bb86328d63 0xf541de46038c06 0x12dc41584ba8c67))) (q (q (w 0x211603881a69057 0x83243bc0bf0e25 0x220c2ce487b83fa 0x220e20c87b490fb) (w 0xeca443c14f0829 0xd9c364488b8756 0x22361a382f88d93 0xc7a35dc4d10d75)) (q (w 0x12f218fc36908fe 0x10fa1b4c2a5054e 0x53420a488f858e 0x224e1f584689123) (w 0x1064110821d0c65 0x225612483048c67 0x876110821d0f89 0x12da3e2c34505ed))))) (q (q (q (q (w 0xf641de489786de 0x190400485609133 0x73e10381ce9137 0x1ad2103c16d0861) (w 0xc4412e46b58306 0x7dc35c489d84fe 0xa4076489f83ea 0x6ce04481b29143)) (q (w 0x175a425c3d51095 0xcac39848a38996 0x16a400485728e63 0xce417186c8914b) (w 0xf641ef865c8d93 0x5340e48132914f 0x190a0e4c49f0936 0x1242454c07d06a6))) (q (q (w 0xac421748ab827a 0x22ac0d242b182ea 0x8ac1db48ab83aa 0x22be19086d0915b) (w 0x252458c1ef035d 0x31c0de40438086 0xfb423240c78192 0x22ce13e82508193)) (q (w 0x8322a5c5450a95 0xfb423448b582f2 0x22e6145823a916f 0x119245dc3590ee5) (w 0x31c2db48bd8992 0x16de1f688bc818f 0xbf2160c3290581 0xa941d248bd88a6)))) (q (q (q (w 0x22fe1958752874b 0x126a460c537102d 0xa411d48c386aa 0xb7c18387ae918b) (w 0x231e0e882168f5f 0x232604c848308b9 0x32a465c2050419 0x8842a740cb8442)) (q (w 0x88611083a88a9f 0x1672149c293110d 0x13140f443a990d6 0x21ae1f9889c83d3) (w 0xb4a2b4c3f30ad1 0x972169c2d504be 0x213216ac3230652 0x12436f484d87ca))) (q (q (w 0x221e26186dc8dbf 0x6e244ec28b0945 0xefa466c1c10386 0x1cb60ac81570e5a) (w 0xd82224c44905dd 0xbb21b0c5150ab2 0x372467c32f0e32 0x12d422e40dd826a)) (q (w 0x234621584be896b 0x234e2c580090015 0x1b721d2c3a5073d 0xcac1c748d58982) (w 0xbcc117860491af 0x31c244840505de 0xc4c18a838e91b3 0x5540af843e8627)))))))) (q (q (q (q (q (q (q (w 0x216e222885a91b7 0x1df23e2c3070f89 0x4e42b4477d840a 0x12ba46ec43b087e) (w 0x64c347469d8d3a 0xb3416580088d1f 0x1efe06387be91bf 0x136a26bc0c709ad)) (q (w 0x31c30244db818e 0x139606384e48c0b 0x138a26ec0c709b9 0x31c28b44e3818e) (w 0x146606385188a2f 0x1382289c0c70a25 0x31c28744e1818e 0x48e06381228a1f))) (q (q (w 0x1fda35cc0c70d71 0x31c00247f7818e 0x1f5606387d4800b 0x227a41ec0c71079) (w 0x142c07e40c7818e 0x15142ab450b89c6 0x23862718516913f 0x238e06d84e30a01)) (q (w 0x15d2472c2c3087d 0x972473c64f0012 0xabc45248e989ca 0x13143a286230636) (w 0x7943f286ab051e 0x6f422583be91d7 0x100c42a48ed81ea 0x23ac0f481fe90ab)))) (q (q (q (w 0x1b6a475c5950b52 0x2272477c0f903ee 0x534058489d8512 0x33c38e48f1829e) (w 0x14442aa83308e3b 0x69c00a88e28663 0x57c36d4555834a 0xc9c06386b90f6a)) (q (w 0x23ce0ea81d3065e 0x107c25682990875 0x23de11688e891eb 0x23e61fd84010939) (w 0x9941d788c50761 0xf3a462c3ff07f6 0x3bc1e548fb81de 0x23fe1ef866691fb))) (q (q (w 0x24061c782c30ccd 0x7cc481c69f0c1d 0x52e115814a920b 0x17e410585ef0a61) (w 0x32c2a4420b920a 0x63c0f981ba8bdf 0x6e2105c20b0c1e 0x1e0a482c19101ea)) (q (w 0x44c12b878381aa 0x183a483c3ff07f6 0x1f4048490981ea 0x199c38785a89217) (w 0x17840bc89090bc2 0x23163a588c4921b 0x23e244ac2df1129 0xfbc1d8490f83d6))))) (q (q (q (q (w 0x2392488c3ff07f6 0x101c35c491382f2 0x245e07a870a922b 0x4423b7c76f0c9d) (w 0x133c47c491981ea 0xff420088389237 0x243a105c20b123b 0x7ac48d491f898a)) (q (w 0x234c0bc87849237 0x994137826b031a 0x82c339890d0cce 0x82c1f3865a8417) (w 0x196c1ff83fd078e 0x6342c548d38416 0x1c9412a85e1008a 0x2436469866b11fe))) (q (q (w 0x22b2490c7650bc1 0x124089825301aa 0xb1c2c5818d0bc2 0xfec0bc890d0cce) (w 0x234c33588ff047a 0x82c32d83ff0792 0x9ac13788a507fa 0x45449048ad84ca)) (q (w 0xffc0bc83cf01de 0xf441fe820b0cb6 0x9ac13788a5115a 0x1e0c129411584ca) (w 0x1784105c0490226 0x199c163858b031a 0x5e408a823d121a 0x22b41e883ff07f6)))) (q (q (q (w 0x994135826f114a 0x9be0248906822b 0xf441ff83fb0415 0x9c11d420b8bc2) (w 0xfec13281b7076a 0x1e3c105458b87fe 0xfec200849a8417 0x4bc3bf88f88937)) (q (w 0x22841d7412f8cde 0xb7c3e2477f8762 0x10041b784be8f07 0x100444b478f87fa) (w 0x7c05547c587fa 0x126c337401f815a 0x150e2728542912f 0x225e190832b112d))) (q (q (w 0x228623883270915 0x1ae2456c0490225 0x11bc24648d3883a 0x1c26384830491f3) (w 0x85a47fc1f31105 0x241e08a821783c6 0x17e403e88c70ea5 0x16a43208897120e)) (q (w 0x246c33781150612 0x22523b7c76f08ce 0x11bc230826b1176 0x1dbc26486730cce) (w 0x246c33783e70cb6 0x1fa42c54897918a 0x2054258458b83c6 0x74c106851703e6)))))) (q (q (q (q (q (w 0x1f4477875303a2 0x16a4024858b0bf2 0x45431283f101ea 0x101423783ed0bc2) (w 0xf4419587cd080e 0xf9c32d84c90ce6 0x193c16188970c82 0x246c337876f09a6)) (q (w 0x162e30788c50cce 0xed23b7c1c10d71 0x1cc47447e981aa 0x23160c981a4912f) (w 0x108e1ae84230959 0x231e1b883070739 0xc9c4064907868e 0x95c13d8394921b))) (q (q (w 0x1344487491b857a 0x248627b80c2921f 0x15641af49238a2e 0x66422749258a2a) (w 0x35410583b0924f 0x1c3c02480ef0226 0xffc1fd83fd0cb6 0x199c2c5866b07c2)) (q (w 0x22b2105c5a90bc2 0x82c1dc891101aa 0x199c2c5866b07c2 0x1dba105c5a90bc2) (w 0x122c2468327065e 0x1a1c256841f086a 0x24a6237862507e2 0x123443584f90185)))) (q (q (q (w 0x24a423786250da2 0xfc40e089229253 0x24b614e87249257 0x24be202832f0915) (w 0xed406a88fb021d 0x1c9412b823d0456 0xff432dc65b0092 0x19ac1f083ff07f6)) (q (w 0x23ee2d486670b16 0x243c337892b1251 0x5f40bd817f0c9e 0x24241e149298cce) (w 0x220c20c8929053a 0x243c337846f0ee6 0x162c33583e10c9e 0xc4419849098cce))) (q (q (w 0x24a631283f10da2 0x7e43fac0f50fe9 0x24a40e0850f0a5a 0x24b42f080d507e2) (w 0x10ec20289091222 0xee420c87731106 0x243c337846f11f6 0x162c33583e10c9e)) (q (w 0x82c0be817b0b52 0x123247dc6670bc2 0x10dc21c87b51256 0x5fc0bd817d11f6) (w 0x243c337846f0416 0x82e2f086670c9e 0xf842d4843304dd 0x23ee2c5866b0cce))))) (q (q (q (q (w 0x82c2d487cb0bc1 0x242602482568417 0xc84480838b04dd 0xfec20081eb0942) (w 0x19ac33383e10b52 0x56c088426f8b16 0x24460f584a09203 0xb0c20081eb0c69)) (q (w 0x19bc33383e104de 0x1efa137c58b0cd6 0x45431283f10c52 0x18a610581eb0cce) (w 0x18d628980f309b9 0x12bc30781f5037a 0x1d403d844d088a 0xfc41c482f305da))) (q (q (w 0x9fc1ca47bf8c4a 0xd7446e827d0f7e 0x10d421c862906b6 0x1894137817b02fa) (w 0x17841f085a90416 0x19bc2c5866b0cce 0x10040f5868084df 0x1904337843987f6)) (q (w 0xc84488426f84de 0x106432d4629871e 0xffc1fd83fd0876 0x19ac33383e10b52) (w 0x9bc161865b8b16 0x9be33385e10416 0x199c256843511f5 0x23ec47247bf88de)))) (q (q (q (w 0x162c335866707c2 0x1ed40fa860e91f7 0x23ec0bd84350d72 0x10143df835b06ba) (w 0x199c31283f1080e 0x4543eb8686886b 0xe14252848509aa 0x11bc21a848d03a2)) (q (w 0xe1c32d47bf8b16 0x11bc21a848b0f7e 0x82e2f0820b04de 0x9be33984cb0f89) (w 0x10d623883110915 0x178633982051239 0x81425f420b8416 0x11cc0e9848c8cb7))) (q (q (w 0x126a47dc6b90f7f 0x7ac1074345868a 0x7cc2688115041f 0x744251449b8cde) (w 0x1cf417781a70642 0x17e4320807d0d1a 0x1f1409783450ce6 0x16a41fd849b09a2)) (q (w 0x1ae2097c66f0c9e 0x101c0634345826e 0x1b44246832f064e 0x1364237862507e2) (w 0x126e33381f3022a 0xc1c298834710dd 0x107c24d864105be 0x199c327846f095a))))))) (q (q (q (q (q (q (w 0x1e3c339860f025e 0x117239ec64f03e6 0x100416f81bb031e 0x3941da478f87fe) (w 0x193c343826e8f8b 0x10ea097c73d025e 0x190239ec43f0272 0xb0c31444398872)) (q (w 0x199c09783fb0802 0x247c33946298cde 0x20e641c8672923b 0x31c386c1d10e19) (w 0xe3c192832d0426 0x1354256841f0586 0x18941f884a508de 0x18a42428385022a))) (q (q (w 0x7cc2c58667025e 0x10040f988390c1e 0x1a1c2f0412f87fa 0xcca097c629025e) (w 0x9ec199c5450aae 0x193c487866e8a8b 0x178619483948aaf 0x7ac10580e30a61)) (q (w 0x18a606381ba8a63 0x4bc1ae862507e2 0xffc1fd83b49073 0x58417980d50456) (w 0xe2429885f900fa 0x155c30785a9025e 0x14c4337490f8cde 0x4ec41c891c8a63)))) (q (q (q (w 0x1a440b0819110d2 0xb0429885f900fa 0x19bc097860f121e 0x10e433385570b52) (w 0x8ac3e244398cde 0xffc1fd8311101a 0x141a1fdc12f0416 0x1c3410643ff8a1e)) (q (w 0x18941f881f3018e 0x10e42378667022a 0x122c13b843a8a0f 0x24bc28a4531880a) (w 0x12bc20f835f0ab2 0xfec0f1820d03e6 0x4bc08a862507e2 0xfee21c846f0cce))) (q (q (w 0x8ac2abc29d04a1 0x231c17b8507056a 0x74436883210622 0x7cc255820d0a62) (w 0x11bc333812f022a 0x1e3c16f83070872 0x193c30783fb0c82 0x155a1fdc64f04de)) (q (w 0x1d9c06d45078532 0x138447a84fb0912 0x41c1f881f70936 0x10e423786670416) (w 0xffe1ff80fc8937 0x7540e9849b0375 0x16a4348872300fa 0xbe224dc1910872))))) (q (q (q (q (w 0x123c0d3832100e2 0x18416845578872 0x17e424d860e80c3 0x1840c0449b87f6) (w 0x12ac270843f0a36 0xfc4135826503ee 0x199c097820b020e 0xd1c1ce878f056a)) (q (w 0x183c0c8855703a6 0x190418382df0eb2 0x4bc1ac846f0936 0x17e432786670872) (w 0x186327826f07f6 0x45425284d5042d 0x10e40308385090a 0x196c339420b8b16))) (q (q (w 0xd641fe84010416 0x135410a420b825e 0x10e42428115094a 0x4560f983850b16) (w 0x7cc08a84bf0ce5 0x4bc1ac83fd0802 0x82c2fc890300c2 0x162c335866707be)) (q (w 0x45623b869680c3 0x4be268834d1109 0xefa105c0230161 0x10643b982178886) (w 0x138429281d884cb 0x9be0f584d484d7 0x144a1f8c163087d 0x58c1df43fb9112)))) (q (q (q (w 0xcac24743fd82b6 0x10e609f84408803 0x10fa24dc07f09b9 0x188a2abc2a10532) (w 0xa7c3c4458b8986 0x17e6193880a8b53 0x43c089815501fd 0x183e20c88dc81ff)) (q (w 0x1102312c43b0cc9 0x1aac30b4641826e 0x374088464f8c2a 0x4740fd4667821e) (w 0x138c296852903ae 0x1344107466b89b6 0x5f4206843a841f 0xa5c14f87c08cdf))) (q (q (w 0x16bc47585b0852f 0x11e443846738b32 0xa7c337843e8e1b 0xfe41fb844e8cdf) (w 0x1e3e0fa87fa87f3 0x1f160c880d70189 0x1fee23b81c10961 0x58241cc1d31189)) (q (w 0x122a438c07f01b2 0x9f42204885888e 0x15a2462c2bb04ba 0x134432b48eb84fa) (w 0x193c2f54903898a 0x1fa620187e88c9f 0x4ca0ffc06103fd 0x1840fe413380c2)))))) (q (q (q (q (q (w 0x1c46030871083fb 0x76a0efc06103bd 0x18437141db80c2 0x79e03081e68dc7) (w 0x1eea3ccc0610f31 0x18400447bb80c2 0x187e030861e8013 0x5da313c0610c4d)) (q (w 0x18442f417780c2 0x77603081dc90bf 0x1ad20e4c0610391 0x18446f46b580c2) (w 0x21ee030887a91bf 0x19b2030c0610e39 0x5ec220471d8fb2 0x1f6a213c43b084e))) (q (q (w 0x242bb47db88e6 0x1f4627087d0921f 0x15ba1b0c0c706c1 0x132c328491d8012) (w 0x24a623987d0923f 0x155a019c03304a9 0x814108492b82f2 0x1c42498c1d1125f)) (q (w 0x1c2b7493382f2 0x7f435a820c926b 0x24de004854c8d6b 0x24e62f5807d0b35) (w 0x222a49dc4470349 0x242b1488b87d2 0x168c03e85f2927b 0x24ee49d848e927f)))) (q (q (q (w 0x25062d5807d0bf5 0x2472468c20911a1 0x222a48ec56f00ae 0x16c032494381ca) (w 0x251e04b8132928b 0x77c05880ab00a6 0xc6623883189293 0x24f616582cd1279)) (q (w 0x3f24a5c41d087d 0x25c35a40fd82b6 0x1624a6c0ab0d6b 0x29c1068291031a) (w 0xa4635a81fd129a 0x139235ac22f11ed 0x12ba47bc07500f6 0x143c3a1494d8842))) (q (q (w 0x253e09d80da8e87 0x9424a8c1f31169 0x4fc3e8495384ee 0x1eaa4abc16312ab) (w 0xcac177495986b2 0x25761f5846492b7 0x1cea43ac8750be9 0x37c148473b81c2)) (q (w 0x160a06fc1e301c6 0x73a071c2cb059a 0x1aea0e7c1330e06 0xd340f781af08aa) (w 0x104409941af81ca 0xa4645c83b083df 0xecc1d880271171 0x107407c83be804f))))) (q (q (q (q (w 0x10762028914877f 0x22e608084310791 0x2572430c20510c1 0x236c2854915899e) (w 0x258601781be92bf 0x1b8a263c4c708c5 0x116401349638476 0xcec487445990fe)) (q (w 0xce41a4890e90ff 0x259601b80908673 0x1ae24b3c179087d 0x1f524b4c32f064e) (w 0x235a4b5c1bd02b6 0xfa43d9496d8586 0x25c60e8869092df 0x2a2235c3eb08d5))) (q (q (w 0x4ec3ea49738132 0x25de07d88e092eb 0x1516178854505dd 0x9aa4bcc1d10161) (w 0x25f60e0897b8276 0x215a4bfc2c504a9 0xafc19949818396 0x1f1606c87c48667)) (q (w 0x1c4410881690c3d 0x7a60f481fe82d3 0xabc31141ff8976 0x10a25cc4790972) (w 0x1f43b44043817e 0x1ad610d86b48c47 0x1d124c1c22b0c35 0x1d160f481df0856)))) (q (q (q (w 0x26162fd83e10ba1 0x1a42359c40f0d65 0x11624a7c723129e 0xd0424f445981ca) (w 0x1dfc0a083b0930f 0x53e0a780a68283 0x230a0f7c47d03dd 0xf5c3d448c3881e)) (q (w 0x262e11e88289313 0x77c24f81ef0945 0x263601c870483df 0x7ba4c7c3e311c9) (w 0x106c4694991869a 0x35e06b81a491a7 0x18123bec4cb0ef9 0xf4c3d44605843e))) (q (q (w 0x24661ed89188f53 0x73a44ac3091129 0xfcc20e41cf83b6 0x234e1fa88d2883b) (w 0x2022396c0f90e59 0x86c462499383ea 0x19ae0e0866a8437 0x236210dc6390435)) (q (w 0xa8c1e448c587e6 0xafc02088e891b3 0xf8c1ee865c8083 0x265609f843c91d3) (w 0xf8c128804104a5 0x36606c81a88083 0x17d2427c3e5109d 0xf7c308499787b2))))))))) (q (q (q (q (q (q (q (q (w 0x266e1ef85fa9333 0xe724cec1950351 0xd3c49b499f8596 0xc8437f49a1867a) (w 0x1cde1f387369347 0x187a3a2c7450d49 0x1e6230fc213030a 0xd4c2b0479983d6)) (q (w 0x21c05849a5800e 0x8cc1da49a780a2 0x4d422049a9881e 0x7ac0b449ab827a) (w 0xdf448749ad89a2 0xeac073874c86fb 0x26c60c981a6935f 0x88a4d9c3df0875))) (q (q (w 0x26d611c823304e2 0x26de05880510ac1 0x5a2002c0f30009 0xd344d6416989a2) (w 0x26e61f18908935b 0xca4ddc1910dcd 0x13ac0404033858e 0x1b6a040c59d09ae)) (q (w 0x12e226bc1f701e2 0x80c1b941e983d2 0x33406888b08407 0x12e60cb88e086e7) (w 0x1772101c42d0405 0x13ae47485e307aa 0x1f5a458c1f50a2d 0x3d413247d782f2)))) (q (q (q (w 0x238620c88ec84cb 0x1d2219ac89f0669 0x1fe4338489f807a 0xedc1d583ee8ff3) (w 0x8ac20180d5076a 0x11c3d284410226 0x3bc3a3411382fe 0xfcc1fa86248e8f)) (q (w 0x94400982308c4b 0x11441e7401384aa 0x26f600a80da8f4b 0x26fe03c807309c9) (w 0x1baa4e0c3df0cf1 0xdcc2da49c385c2 0x271609a87a886e7 0x146a10ec21d0c55))) (q (q (w 0xc741ab49c789c2 0x19941618624863b 0x2726161843a8c4b 0xc124e5c90b0c7d) (w 0xbda4e6c2df060e 0xfd444c49cf936a 0x1b5c17743f787ee 0x226603c84dc8daf)) (q (w 0xe7231ac0f10c69 0x267a1b5c36b066e 0x18d40de437586ea 0x267e0c8807300f2) (w 0x59a4e8c3770b8d 0x34c22e416782de 0x115c1e749d381a2 0x115c18249d5860a))))) (q (q (q (q (w 0xa8c12449d78766 0x9c4111878293b3 0x226e16688df1136 0x276e1ae841f0965) (w 0x270a4eec2a7059d 0x91c1e449c3867e 0x101c2aa49df8852 0x162e1b7858a93c3)) (q (w 0x1afa06bc1d501ad 0x116c18246bf8112 0x894113830493c7 0xcac403856093cb) (w 0x24a424549e78642 0xb1c08949298922 0x14642b5840c93d3 0x27b61f383b293d7))) (q (q (w 0x27be23984710839 0x46a4f8c1e70421 0x34c1e6411b803a 0xdfc1be49f3819e) (w 0x27d63e5854c86fb 0xf3a4fbc4190ae1 0x1dd24fcc0d3019e 0x1dd609580cf1302)) (q (w 0xe724c0c2df13a5 0x9ec4a949fb868e 0x260623c898092a7 0x9c2443c36f110d) (w 0x1dc24d49fd85c6 0x3ec12183c28937 0x1dc16d82ee93ff 0x280e3bb85c09403)))) (q (q (q (w 0xc12502c3ed0b65 0x1ec2503c38f06b2 0x3242d947b186b2 0xf443c38a049413) (w 0x34c06687629417 0x28361d884150ec7 0x283e06980cd0f2d 0xf3c12389fd104d)) (q (w 0x173c20c85c3104f 0x33c003841711aa 0x209a4fec35901a6 0x209e06980cf000e) (w 0x3441e384b50e01 0x27cc0e582df01a6 0xf1e09580d3078e 0x283225ac7c10769))) (q (q (w 0x283606980cd024e 0x56c3ea81f509c1 0x36c0de81bb09f6 0xb0c484861b007e) (w 0x36a508c13b07be 0x138428188cd0212 0x10ec299853b02b2 0x6450782310882)) (q (w 0x4ec508822b04f6 0xb0c2e2872702c2 0x283e49a819107be 0x1c404687a30ff9) (w 0x283c0d985b48f47 0x1bec1c783210f46 0x33406885610ae6 0x6ce1ef80070586)))))) (q (q (q (q (q (w 0x1b6611e86d90769 0x209c4fc8a0f881e 0x13bc20c84170b86 0x17340f586a50b9e) (w 0x6cc1c783210656 0xf7c16180d3019a 0x271e4e381808367 0x15c2508c76d0b69)) (q (w 0x173c3ba846d0ee6 0x1c26786a5093e 0x1244c182f69427 0x15341848a1585be) (w 0x283419583ed0ac2 0x172c0038a130b9a 0x206a509c3210366 0x17341958561108a))) (q (q (w 0x6cc2e58191000e 0x7ac1908a11126a 0xb0c1c78a1303a2 0x170c1e3823a908b) (w 0xf441ea87630766 0xf1e06980cd000e 0x6cc2e58595108a 0x133c0f5889c8367)) (q (w 0x1efc41a85b48ec7 0x122c0e8832d0d72 0x16ec06680d1091a 0x101435440d18b8a) (w 0x34241ac5c50b76 0xb0c41a848d0c82 0x11b450683d10366 0x3462e682df13a6)))) (q (q (q (w 0xa5415089b50969 0x6ea25ac0d3019a 0xfc01b86c70972 0xed4115857304ae) (w 0x123c20184070faa 0x3340688325086a 0x12942e285bb01a6 0x11fc49a84b508da)) (q (w 0xf4400382df13a6 0xb0c0d985cd141a 0x6440cc866a81a3 0xfc01b81bd037e) (w 0xed4115857304ae 0xc9421a848f0806 0x16ec06980cd000e 0xb7c4e9846d094a))) (q (q (w 0x11040ac843a8973 0x34446d84b9106a 0x6cc49a82c3096a 0x129450683d10b9a) (w 0x34616f89d308fe 0x22544e982690905 0x26ca25ac2df0262 0x1ed40fa81f7083a)) (q (w 0x15c420c84b50c62 0x173c2e685bb000e 0x105436c83ce896b 0x120c13482630862) (w 0xd7416f84b513a6 0xf4406885cf06b6 0x33c0668127141a 0xb0c098812b01a6))))) (q (q (q (q (w 0x3460d98359126a 0x27d44d287a30121 0xfa42b9854d0092 0x209c1ef81cb13e6) (w 0xb0c09587750c62 0x34c06689a905ca 0x143a098c00701a2 0x1c9c34e851d0382)) (q (w 0x2424046818106e6 0x9f437f871704ae 0x26cc396827f0812 0x17142dd86af11ba) (w 0x34424289350586 0xf540d9835d06b6 0x4c42b884190b2a 0x282a0e5c5cf000e))) (q (q (w 0x133c3808305047a 0x10640e585cb0612 0x173c16f81310ae2 0x6cc1ac8935000e) (w 0x346068898101a2 0x165426780491411 0xf3c50788268263 0x105c20c85c30397)) (q (w 0x4c431883df11ba 0x7ac35285cf06ba 0xc44194832b0b9a 0x33c06680070642) (w 0x6cc16185bb01a6 0x72a204c0d10b7e 0x72e06980cf019a 0x72c2b8841906c9)))) (q (q (q (w 0x237428a84170ab2 0x6cc16185c50b76 0x16520e5c5cd000e 0x72c11682f3011a) (w 0xf7c1618409072a 0x173a0e5c0d10b7e 0x173a241c35d0f62 0x72a25ac35b0f7a)) (q (w 0x6cc2e684b50906 0xe435a82508397 0x1f6c2a6823d05b6 0x10741e583e9079e) (w 0x25342e180cb082e 0x15240638883095e 0x1bc42378407080a 0x16ec06980cf000e))) (q (q (w 0x1a2a067c3df0b8a 0x1aa2241c22d080a 0x120c2e285bb019e 0x141c424843a819f) (w 0x34c06684b98542 0x18c41ef81b30586 0x212437045c3800e 0x72c2e180cf086a)) (q (w 0x34c06680070c62 0x16fc0d989350586 0x2812067c40901a2 0x4c42ca8a0d0092) (w 0x10d435440cf819e 0x1e5c2e285bb0de2 0x8ac06980cd0656 0x95414e8257045a))))))) (q (q (q (q (q (q (w 0xf7c06780d10b7e 0x6cc16180070c62 0x41c4a783728263 0x105c4fc83ef0b2a) (w 0xecc2a488dd09fe 0xa7409885cd096a 0x8ac116822f047a 0x18c41ef825704aa)) (q (w 0x17142dd80d3019a 0x16fc0d989350586 0x4c600380cf01a2 0x4c406887630475) (w 0xf1c4e440d1800e 0xed420789fd0806 0x34c06680d10366 0x132440840d18262))) (q (q (w 0x1f3412f85cf085e 0x4ac0938403082a 0xed2093c0070ae2 0x28341f381271306) (w 0x33c09883c701a2 0x34c06681b306b2 0x27643c540cf8586 0x33c50140d1860a)) (q (w 0x4c61a3839e824f 0x1c09383df0c61 0x6ce1a386be824f 0x72e1a1833704e1) (w 0x170426589310e4d 0x1c3b68577019e 0x15dc2ca807d126a 0x9c62df80070eda)))) (q (q (q (w 0x3421b9c0711119 0x1ab2068c4cb06de 0xc1c06882470396 0x9c41b789cd05be) (w 0x23ca068c0cf0b82 0x17142dd848911ea 0x1c093876d0aee 0x72e06885cf08de)) (q (w 0x3140de802b0121 0xbbc17982db0032 0x1c8c03e81d30396 0x6442e285bb0d22) (w 0x15dc2e7846f0eb2 0x72e00380d10eda 0x944138c23d1399 0xdc409382f70456))) (q (q (w 0xad41a382df060e 0xf1e06785c1120e 0x1c2ca81cb0ac2 0xed41a4823a8397) (w 0x209c4fb43498946 0xe8415a88310876 0xd24201840f069a 0x3342df869103a2)) (q (w 0x173c1b8812b01a6 0x1c2bb812701a2 0xf1c06785c10eda 0x17040e585cd09a2) (w 0x1232067c595019e 0x346201829312f2 0x1e00380cf0add 0x15c2067c30b0609))))) (q (q (q (q (w 0x105c20c80ef079e 0x8a42b7869d037e 0x123a069c007044a 0x101c4f786b9064e) (w 0x4ae1e886e2824f 0x6020e5c32f0905 0x1c9412a8349808a 0xd84287829d0a3a)) (q (w 0x10ec357827f0272 0xf4c20c81f703ea 0xae449243618622 0xd861888361057e) (w 0xf1e03a807b09c5 0x1124048824d0779 0x37c2bb440985e6 0x1026204807100fa))) (q (q (w 0x15842bb807d0a89 0x15744738783035e 0x99c111826d0432 0x21aa0d7c56304c2) (w 0x10be3aa871706ba 0x147421788e10301 0x10ec09c850f0a32 0x10be20c82c311ca)) (q (w 0x111423a884b035d 0xd843cf87730886 0x1584470854d0812 0x10bc4738371139a) (w 0x89410c855d0832 0x1c130826d04ce 0x6be0fb81f50ae6 0x8a41f488b90799)))) (q (q (q (w 0x12940038267044a 0x1026079866686c3 0x30c27984fd09b6 0x1f403a807b13d2) (w 0x153402480910126 0xdc44e6856106c2 0x99c112821911ce 0x117c003826104da)) (q (w 0xc3c50343618ae6 0x10be1c282e505d6 0xd6c1ae841d0915 0xd4c1c785630952) (w 0x10bc2b087a30642 0x89410c80910126 0x186c1618007044e 0x1240fb81f50ae6))) (q (q (w 0x15ba217c56f0ae6 0x18c42a6842f06c2 0xd861e883e707d2 0xf341e481710861) (w 0x894114836102e3 0xd86252800704ce 0x6be1e981af0add 0xd842b887770c62)) (q (w 0xd7409c80c6885f 0x10ec357831104fe 0x10641e987170e26 0x160a164c2c9017e) (w 0x5dc00582c90192 0x15cc10c855d0ade 0x10bc47383610ae2 0x1c136826104ce)))))) (q (q (q (q (q (w 0x15341eb88e082ef 0x15bc1b0857102ee 0x79423e885e82ef 0x117c16484d50016) (w 0x7cc25282190aba 0x239c1b085710ae6 0x9b41308267085e 0x110e2b78177000e)) (q (w 0x8a423ec4610dc5 0x1c13084cf0446 0x12d645d83048953 0x11b422185830952) (w 0x89c112822908ba 0x98413383610ae2 0x110e0bb800704da 0x1c11382250969))) (q (q (w 0x11f423783610ae2 0x88c11484cf0ac6 0x11f60bb800704c2 0xb240f2885f0015) (w 0x66c23e863109aa 0x15740bb856f0886 0x15cc0f984a50432 0x10bc47383610ae2)) (q (w 0x1c136826104ce 0xd840d785708017 0x6be1eb826482ef 0x3241f684cf0dc5) (w 0x8a40de80f50a9a 0x160c1b085710446 0x984136826702ee 0x15dc2b78191000e)))) (q (q (q (w 0x16c0f3400b8016 0x2e00580d282ef 0x2c2b280070b8d 0x132400585650706) (w 0x2182069c00b0aca 0xdbc06742658706 0x2c1c185648593 0x88c4d182fc86c3)) (q (w 0x1c41878007044e 0xd8418280d3011e 0xe140038227044a 0xc14172830e885f) (w 0x89c1128361070a 0x75a113c0d3000e 0x14ac3ed848f080e 0xc5423884350442))) (q (q (w 0x8c435485330a76 0x109c2a9855a86c3 0xd8412c840506ca 0xee414e8091002e) (w 0xfbc48487250092 0x279c06f838f0a9a 0x8642ae819f0112 0x1ef42b180d30446)) (q (w 0x1c2b082c30ade 0x1242069c00b0aca 0x22ac3ea86e90fd2 0x25d439340df8322) (w 0x37c19087a302c2 0x64434f81bd02b6 0x1b8c16180d30aee 0x15bc11385610256))))) (q (q (q (q (w 0x8a421787bd0ac6 0x1c13082230aba 0x99c452800b0aca 0x34e003826104da) (w 0x98406988a311cd 0x1594003826d04ce 0x1c43c8400b8016 0xed40a3814881a7)) (q (w 0x56449440df91e2 0x121c21d84410fde 0x51e1f186748257 0x5262ab841f0f11) (w 0x6aa10cc78d036d 0xcac33f41ab89be 0x116c10c84688447 0xaf419683948433))) (q (q (w 0x22410c81b0844f 0x19f430081e30612 0xc3423342198c92 0xd4c33f422989a6) (w 0x1e431a810e84c3 0x22ac0d481d300e6 0xf8c0c880491276 0xc8431b867104c2)) (q (w 0x17a406a86170cf2 0xf8c50a42618b62 0x19f4114865704c2 0x98633c85b10bd2) (w 0x9b603682a900c9 0x98633e830904c1 0x1d2a154c96b0d3d 0x3840fe4117822e)))) (q (q (q (w 0x185a186c5cf041a 0x45c18681d10dd2 0x45e33e826101aa 0x9864da835105ed) (w 0x45e32481170431 0x192210cc3bf0839 0x58430b430d8112 0x354038860106c3)) (q (w 0xabc182430d861a 0xa42b242af8792 0x192418682df05f6 0xd96039889885f7) (w 0xd4c1dfc4d503b9 0x1f2c2f4442f8b26 0x245c2f4444387d2 0x3ac07386170c02))) (q (q (w 0x26ec1e644698aca 0x3941f486170c02 0x198c1d582fb0606 0x2fc217447d88d2) (w 0x20a41d684430ffa 0x195c2d8845f0b9e 0x11a4331847d0756 0xc3417d83070606)) (q (w 0x2208bc649022e 0x1de217dc351067e 0x934049430d848e 0x10be01b8092875b) (w 0x18d2221c1f30d3d 0xf94456446983a6 0x121e4b581ba88fb 0xcca13ac2750461)))))))) (q (q (q (q (q (q (q (w 0xeac4f643338572 0x12d61bd89b48953 0x224226fc33f05f1 0x4d40d6453383ca) (w 0x941124545826e 0x156e141890e8aa7 0x243a2aec31b054a 0x25a2166c2cd0596)) (q (w 0x10b446a4561883e 0x77c1a0890f06fe 0x117c350881d1186 0x130423c84a50b6a) (w 0x5cc3dd442d8bfe 0x10441be883711aa 0x17fc26085b5081e 0xd04487437d885a))) (q (q (w 0x159615383a2885b 0x3262ff84cf0191 0x205a2b8c2471049 0x17fa2b9c3930582) (w 0xf743e045958e6e 0x167c06485d10bea 0xb0c2ca837d0c02 0x1c7c10840c98bf6)) (q (w 0x167c064849d08da 0x7ac2ca837d0c02 0x21b2064c5ff099e 0xc2c2ff833906e2) (w 0xe92108c0c90be6 0x13341858211069a 0x3262ff80c90be6 0xe8c43682a30ab5)))) (q (q (q (w 0x12dc34c847f019e 0xb22067c4d306de 0x20aa108c4531082 0x134c26382110aca) (w 0x33c358836f0616 0x922067c30b09a6 0xa2c08d4211855a 0x46e07383b10766)) (q (w 0x92616188d70191 0x123a156c9130425 0x79c0a9849113de 0x65c31a42c983a2) (w 0x13242da89f086fb 0xe0c25e43a58bfa 0x17f426483a502da 0x10042f843a5840a))) (q (q (w 0x2f404e80a31036 0x11b40e881e702ea 0xe0c25d84bd0426 0x17cc26485b5040a) (w 0xe942fe80c9019e 0x7d40fb87d0813b 0xe961c084b4819f 0x17c416f886f0aed)) (q (w 0x12d606483210656 0x107425bc2c30f99 0x7d42f6835b06ba 0x32423784af03ee) (w 0x12d42fd86f30bf6 0x167c04e86010bfa 0x12d604e86010772 0x12d4263c7930be9))))) (q (q (q (q (w 0x131a25ac5eb0bfa 0x17f425a85fb07ae 0x174445b85fc896b 0x4fc06744b5896a) (w 0x220c43a84ae898f 0x101c06380c908de 0x17dc2f6848b080a 0xd6c064832b08de)) (q (w 0x1102064c24906ba 0x17c2124c3e302fa 0x17ec25a83090192 0x17ac2fe809d0c02) (w 0x17cc3bb85fc813b 0x734464409d813a 0x15dc19f886e8193 0x98448741cd85be))) (q (q (w 0xb7c2b882df039a 0x8143ab885e839b 0xa74164842904c3 0xe3c48785ff09aa) (w 0xc8419f835106a6 0xc0404887a303ba 0xeb416185b50bda 0x174438380490c36)) (q (w 0x17cc2fd899b08be 0x44c2bf8599060e 0xb0c4cd845f0ba2 0x17ec0e683070be6) (w 0xfa44d785768227 0xdc26e41138226 0x131436e41cd807e 0x2582180c2a70aba)))) (q (q (q (w 0x237435a82550956 0xbbc1168075011a 0xc1416b85eb05da 0x1a042fd830f0be2) (w 0x125424b84990b32 0x117c2ae85f70bda 0xd6c1518295090a 0xe3c1ca83010c02)) (q (w 0xc062f98321056a 0x166405f87990afd 0x265a1d6c5f30b6a 0xeb224ac3d10f66) (w 0xc8415a83950602 0xa9c1c282a3092a 0xc041a685f28603 0x2f2180c283085a))) (q (q (w 0xd5a1d6c20d02ee 0xa0c16782690226 0xc3443f442d8602 0xfa40b38102892b) (w 0xa9c15189d50792 0x125422b82e3121e 0x15742168399072e 0x3bc3d041038506)) (q (w 0x8b417941678222 0x115e34c8692885b 0x220c0e887d7087d 0x115c30086d10b3e) (w 0xcec48789d9054e 0x157419082b50732 0x17d42fd899b0506 0xe6618085ff0206)))))) (q (q (q (q (q (w 0xd5c22bc2df0609 0xe64167881f04d2 0xe6618082830aba 0x1b443e684c71105) (w 0x12541308600892b 0xa5415382c90bd6 0xe641cb82d3059e 0x16d42fb85ed0bf6)) (q (w 0xa0c2ae8321056a 0x17d44cd83010bfe 0x115a081c09d0206 0xa8c1ab82618612) (w 0x243a151c28304d2 0x7fa164c37b0702 0x1ef430041ff898a 0x7a626281e88603))) (q (q (w 0x1cfa1cbc1731321 0xa7c1284399845a 0x115e1ae82b7095a 0x94412b802d0489) (w 0xd7415b838e892f 0x122c4ab87888933 0x11bc34386d10382 0x131e02687ac896b)) (q (w 0xe7a22bc4570c09 0x2721d1c3a30206 0x181417644cd9336 0x1bc2a5455b80f6) (w 0x44c2fa406f862a 0xdbc26583a2862b 0x27622f809c8a97 0x9822aec0870aed)))) (q (q (q (w 0xd4c2ff4225844a 0xd6c0ab876e8acb 0x1e7c4728883080a 0x1bc409f85fb0b3e) (w 0x17d424c85650da2 0x266c2fb85ed0226 0x17cc190809d0bfa 0xbe41a382df05f2)) (q (w 0x192089c55d05be 0x2a40c685658166 0x15c62ae857700a2 0x25ca2cac5370461) (w 0x40c2b845bb867e 0x16ec487805d00ce 0x1664022857f0062 0x171602885768b87))) (q (q (w 0x170c2cc80450afe 0x170e2cc80910aba 0x16642e187690ba1 0x172e16185fa8b87) (w 0x1442dd826d121d 0x15dc0268071031a 0x2fc34d45cd8b86 0x6fc36380048b9f)) (q (w 0x25c137885e800b 0x17400281f3017a 0x1442dd81dd121e 0x173c2bf85cd0ba2) (w 0x17b42bb85eb001a 0x12942cc82e50b6a 0xc1c2f985c300e2 0x94a002c1130612))))) (q (q (q (q (w 0x1072137c25504ea 0x1e2412a85fb053e 0xe241c683250f1e 0x11bc368848d0bd6) (w 0x7ac0f385ff02a6 0x17b404980b103a2 0x237213ac0550b6a 0x167c161888313b6)) (q (w 0x18b42fa85ed0bf6 0x1242b885d08b77 0x16642ae82750062 0x17f418385f31336) (w 0x141a881130612 0x142e7857e800b 0x44c18385f30b32 0xc1c2e585f2800b))) (q (q (w 0x79c39040318226 0x8320c2c1850c4e 0x16d40c280ad0176 0x17fc3cf83148177) (w 0x1542fd80bb03d6 0xb24018838f0642 0x141ac87550afe 0xc2418385fd0be6)) (q (w 0x1ff2002c5990226 0x16c2bb8065003a 0x15742da80b103ce 0x1804183854a8063) (w 0x61401840bb800a 0x2fc2bf85c50b6a 0xc62cc80bb0be6 0x1ff205dc47f1055)))) (q (q (q (w 0x15742bb81138472 0x5cc36e42758642 0x72623c84bb0392 0xb7c184886f0449) (w 0x1c3c02380c0844b 0x5cc21840478222 0xeac1f4873a8223 0x8c146823a82e7)) (q (w 0x1e40088160851b 0x8f40b342c98e92 0xf8c4848253086e 0x1ce404841678092) (w 0x10de005856c862b 0x1bd2003c0070b91 0x21421b455d85c6 0x15c614683b48adb))) (q (q (w 0x51e42781470bc9 0xc6616c83270631 0xcde19b8343126d 0x2a2e1c1c112a9) (w 0x6f22e2c1b701d6 0xbca07ec1bb01fa 0xd8c18c455b8ab6 0x75c0e081c51106)) (q (w 0x228420382c3038b 0x23437f81c48633 0x101c247831904aa 0xf7c12d88a108e2) (w 0xf1c29488f70abe 0x236c0c041c58bda 0x10fc1e180450fde 0xae420d82550e4a))))))) (q (q (q (q (q (q (w 0xf7c2fb81c504ba 0xf1c29088f70906 0x9e445941c58bda 0x2f212dc9530de2) (w 0x132c1014319812e 0x33606685528407 0x27aa1b1c2cb1135 0x91c157448387e6)) (q (w 0xa8e15282a2855f 0x1e1a152c3f30b85 0xf743fa43db87b6 0x1486039899c87bb) (w 0x27a2095c7c90255 0x1f42ff4553820e 0xf7c33b455f8b5e 0x172626583a08b87))) (q (q (w 0x172e25e87470795 0x2642e6c009086d 0xfe42f7844e8c83 0x250c072829087f3) (w 0x4f437442918756 0x123a2f7c1d511f2 0x1782238c4710622 0x23dc04745e1857a)) (q (w 0x1a0604980370cd7 0x1a2e0e181c10375 0x7f40f380530159 0x1ec04846938402) (w 0x21a4492403d807a 0x16a614e85a88d33 0xa6e14d82990f11 0x1a2c09f84050fa5)))) (q (q (q (w 0xf0a34dc48f0916 0x94a350c15b02c6 0x10ac38142539316 0xc2c35184668d4b) (w 0x2fc2c846a3870a 0x1b661d588288d7f 0xa7419ac3110669 0xb6416d86b48dc3)) (q (w 0x18a2371c2f305de 0x204a314c44d05b2 0x1742bb83190c4e 0x15fc1c18205121e) (w 0x2fc0818351067e 0x18042cc85b50062 0x9d43944031800a 0x256421f40318062))) (q (q (w 0x8d417f4275871e 0x1bd614283b685ff 0x2282380c28f06ad 0x1c3e2b5825d0816) (w 0x11bc37882a5091d 0x1c7e1f287248e27 0x122a390c9210a01 0x9e6196838f04f2)) (q (w 0x19403381030309 0x8b448440678b6a 0xed407383ee8e53 0xaf4394473b875e) (w 0x75c31488808e53 0x205409f80cb0a52 0x1264368838f102e 0xcac0e584950de2))))) (q (q (q (q (w 0xb0c2f585ed0bee 0x102224ac5fb0be6 0x1244848245045e 0x13c420c80c10e0e) (w 0x144446e84ff0a82 0x17ac2f685f7102e 0xb0c1c7835b0932 0x102439485988813)) (q (w 0x4f423e85988813 0x107c35c817d0492 0xe243c784ef0842 0x102419083290646) (w 0x12542ff81eb0aa6 0x17c42f585ed0bee 0xb0c04e85fd130a 0x10262f985d10bf6))) (q (q (w 0x199a23ec44d0375 0x13fc26e80f30072 0x10224ac5eb0bda 0x1254000822f048a) (w 0x129c23e83f90332 0x150446e84190956 0xe542b9835d0656 0x102437d86ed0bc2)) (q (w 0x17ac2f685f70586 0x17cc2fd89850be2 0x10604e85fd0ba2 0x5ec29484f7008d) (w 0x17dc46687d103ae 0x1a2c3e840478bd6 0x17dc238804701e2 0xcac1c783950bd6)))) (q (q (q (w 0x17dc35440f18586 0x143a204c38f0bda 0x30420084f308e6 0xcac1ca85f7008e) (w 0x1c1c12a810d0586 0x155c14e817f02f6 0xcac1c780f10812 0x101c12440478586)) (q (w 0x72c161804701e3 0x10430087bd0bfe 0x17cc2f885fb130a 0xc404e85d10bfa) (w 0x7dc38940418be6 0x2332023c5eb0656 0x10741d583e911fa 0x105c2fd859f0842))) (q (q (w 0x11bc24786f10f6a 0x18b424c80410bda 0xeba086c5eb0be6 0x167c1d583c90296) (w 0x11141cc414b882e 0x52c46e8249895e 0x18b400285f10bda 0x16ea204c5fb0586)) (q (w 0x10241f4859f0492 0x12642f880411336 0x17cc04e85fd000a 0x1572124c403021a) (w 0x3bc48781b9031e 0xf241e5840f048e 0x167c1d583e90812 0x266c16189b3082e)))))) (q (q (q (q (q (w 0x4342ff82490bf6 0x17f424c80410bd6 0x602086c5f3013a 0x8b428e861b00c6) (w 0x26cc09c84830a1e 0xe541c784ab11ca 0x41c2fb85fb0586 0x7d404e85fd0082)) (q (w 0x17cc02385eb03ee 0x142f8810d1336 0x1072023c09d0bfa 0x4e4241410d86b6) (w 0x1abc4c989b303ee 0x17d40c7c59f0b76 0xcac266832907d2 0x17ac02080470be2))) (q (q (w 0xb0c04e85fd000a 0x63a0dcc5f30bf6 0x2742fe85eb0772 0x23920c7c5fb0586) (w 0x100c241814b0272 0x7dc0fa85fb0586 0x91c48742498bd6 0x105c0a583c9081e)) (q (w 0xb0c34a82491366 0x17d41d585ff0bf6 0x52e04e85fd031e 0x26c44580cd0155) (w 0x94448781df0456 0x8f4123810100c2 0x103c20b83c90796 0x52c4ed840911ba)))) (q (q (q (w 0x63c2fa83ab02e6 0xc8c19485ed0b6a 0x17c419584cd0bfe 0x1402080470642) (w 0x6e42f985fb0586 0x131c2bb40478602 0x2fc15a857f031a 0x17fc1958741071e)) (q (w 0x17cc01885f1008e 0x17fa030c5990082 0xc42f880470eb6 0x266c095409b8be6) (w 0x17fc195848b0922 0x17f401885f1008e 0x18404d838b013a 0x251c05640618be6))) (q (q (w 0x19c02d81e702a2 0x39c26380510206 0x1842018577009a 0x16d438b857f031a) (w 0x17fc19585990082 0x17cc01885f1008e 0x10644380318bf6 0x17c2023c03f04ad)) (q (w 0x25943714061800a 0x26e356803080cf 0x123c293868b03ad 0x24403a82eb092a) (w 0x12401e80f11212 0x1eea01ec5fb0bd6 0xdbc2da83b701c2 0xc7a066c6010062))))) (q (q (q (q (w 0x243c23f82e3016a 0x10ec20180cd0502 0x172c4ef84170856 0x174408183ab07d2) (w 0xe8c18385f1007a 0x17ec300836f0f6e 0x2742fe899b0bd6 0x132c2cc82b50062)) (q (w 0x180205ac6010062 0x123a04dc1030136 0x218c04882eb1262 0xc1c2f88599008a) (w 0xdbc04d839b0f6e 0x2d44cb86010062 0x17ac04e85fd0bf6 0xb3416580ba819b))) (q (q (w 0x26c1cd80cd0afe 0x1804018836f016a 0x2d613480ba8137 0x1b8c2ad824d0389) (w 0x17f42fd85f7006e 0x14a40eb40bb813a 0x3362f68243078e 0x17ac1e080fb0389)) (q (w 0x33404e85fd0bf6 0x243c14a80bb0122 0x122c34584070696 0x72c1d08321091e) (w 0x17d404d83070be2 0x17ec4cb87b70b32 0x2d42f5809d0bfa 0x2ee300803106de)))) (q (q (q (w 0xf3c25e83e90f35 0xeac21482470b96 0xdbc04d85c8819b 0x2ea04dc0310c02) (w 0xcec487854b019a 0xc4265836f0696 0x26e04d85eb0c02 0x162c26183970081)) (q (w 0xc42da809b0bfe 0x4e44e340418c02 0x83a04dc43b087e 0x1a740f9812f10aa) (w 0x17ac02085fb0062 0x2ee04e85fd1336 0xe8415a89330881 0x1344097840306e2))) (q (q (w 0x16d42ff899b069a 0x17ec04e85fd0062 0x10cc17586f0819b 0x1240b3803d0122) (w 0x17c42fd841708de 0x1742080c041000a 0x105c066810112de 0x13d2080c4cd0b32)) (q (w 0xb1c0618075092a 0x3401e80930122 0x1664024846f070a 0x33426680310bf6) (w 0x1ec5770082 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,117110068994100),(3,163),(4,119860593524869),(5,1081457),(9,11953958580309893677126),(15,120958896783493),(19,1044959372592316565),(24,15033860148),(25,508963937195270151),(26,22542136057863),(30,98961751179305),(32,12080627764),(33,436871705521192977),(35,468418346275250181),(47,16040198287),(48,98964570013748),(51,3911124121526621904916),(55,262472003416143311759844327445),(64,3099161102320341663748),(77,2292184664061653044441381033279504),(78,16711581748),(80,8154397726069541183630),(82,8154397711225463095432),(90,1153061707776245979),(93,139100301410356),(98,172881056005563541084852520398541734068228),(99,2576128490155799620174094440783916),(100,9372081020809457844379),(101,26643054691),(102,12080611380),(103,38387305766268418042265644),(104,9298226487217513013370),(105,972894630654484501),(107,562979093835259945),(108,238718270792957957),(109,1315075283132653572),(110,1315079681783144452),(111,1017934475219542164),(113,9150598490336890331256),(118,810742502202318980),(120,563012081197359145),(126,10847144912743133675526),(127,727940178934492589958258294790),(128,1040440377654239284),(130,15436464295),(134,21104030014093391627327606410210394158),(136,139654017433791),(137,120960574455941),(138,572019281995743291),(139,139649050722388),(141,1135034664614174853),(145,1806001728584532012),(147,170159961016954809447304348015367813546030),(152,1153045214564909269),(153,102266259734690),(160,8707908162161353302184),(161,633902378396380561943999946914),(163,16644374633),(164,4686036006805034360880),(167,1067456477390913684),(174,30239925592079),(176,30240126828564),(180,1139534415548350626),(184,9371990951566763475142),(187,103914721648783),(194,990889235673391244),(206,12081062043),(213,3394583748519789887508),(215,4685981958111276490793),(217,15101239477),(228,9445881522747390787746),(229,68727060734029),(230,1787965337627672585),(231,1148517422460141730),(237,103915996954786),(238,17181196433),(239,139100905914530),(240,16711999713),(243,12685000866),(244,140204712779938),(247,1153060607593136290),(254,12819202210),(255,1148557009979424930),(257,140202833731759),(259,139654017433777),(261,990900232534524037),(263,139103321964720),(264,15436669071),(267,554003234286264358),(268,170159961016949863128051327580040140898359),(269,1010193228048634083570570797104),(270,69825968529475),(272,26106183779),(273,9372080965826292457557),(274,1121518367771631778),(275,68725986926624),(276,16711950549),(280,1459212463857246212),(285,116561924366468),(290,1468229558850871302),(297,70126220951316427688149000),(301,572025879132741702),(302,15053020595190753755202),(304,136904097571014),(306,17114808569),(307,13892862084),(309,4575269945379467411500),(310,932341889620869256),(311,11953958580309222031364),(312,123709958037575),(314,5172633476378964512527236532404272),(316,563017030140936269),(326,14228693133),(328,8560329698275535167620),(329,16913375373),(331,1067415241073745991),(333,69827377635407),(337,9298280532616964350159),(338,490926998093725742),(340,38085074302354262824730668),(341,16040902855),(342,77378263064823136546259041),(343,8560329705974465708239),(344,16040902799),(349,123314603042287727034376258),(352,508960089911697440),(356,247727118711201797),(361,15034097808),(362,123314344747336099095494722),(366,1751949738708197394),(381,121510330744965),(383,8117540287063461625989),(390,1040455223477944527),(393,53332421533776),(394,92368640614420),(396,122058542899342),(398,9298167940976408625307),(408,262472305979671137239970709570),(409,307043285808320561773151920194),(410,307041169782294350802996265026),(411,8302030245798761267240),(412,9335065932723052249140),(418,2150158270771006118243477641109550),(420,91880170278820815613141001),(432,1143983578141720596),(433,9335065931073985847380),(434,14647012061239526465542),(436,1153061706366836926),(437,1013430327178862800),(441,1013428677710069781),(442,1013430876934627473),(446,2150098842696874520912291057254404),(460,53332018872397),(466,14967021765),(468,5704802357),(470,8191210149424137453713),(479,9372081032905025142929),(480,468430990793433126),(483,14942245541958624911366),(493,4464607518426269147177),(494,463901000940683289),(504,4169432579004298559535),(507,66527634972742),(508,302088200514816231442559287346),(509,32038674249289998237212676),(510,468430992672546863),(511,262474118076930293647676858374),(512,563017030140862524),(517,1639371844329504812),(518,1639378441399271468),(521,1044959372122628260),(522,138554371571884),(526,309519165997544756919495245870),(529,572024229798355023),(531,7423673909982550660257605707481129),(534,50583239761940),(535,2147688455),(536,139654017433774),(538,68726725271643),(539,132),(540,4169432579004164341805),(545,12818243637),(548,54432000286740),(555,172883715272965398241291953656438368288772),(556,1044951674400448681),(564,170158797070203461017491916287379673071620),(565,1153058409308422313),(568,68725852823612),(574,5570543671),(577,4575283464424686731308),(579,4649056921674104324140),(587,12027745566500336549956),(588,69825498677327),(589,14647097636781151133702),(596,136904701411492),(602,4686036002956072681524),(603,4685981960860727042145),(604,68310359849246663977336911),(614,12080455732),(619,571987392802971689),(620,12752126013),(621,1769950938648330244),(622,1787965337157812228),(623,986407079945846932),(624,1751958533056086060),(625,1823994134176776196),(626,1842008532686258180),(627,8560307153885360767068),(629,15436415081),(630,3219733),(635,3318049),(636,3350817),(638,3219749),(639,3252517),(641,3350821),(642,3186983),(643,57180980633668),(644,3252519),(645,252559716987521837668862312452),(646,3350823),(647,1769972931565568044),(648,14352044320389790793794),(649,1783483730447679532),(650,14499618272979467206722),(651,1819512527466643500),(652,1842030525603495980),(656,29139474259987),(657,3350833),(661,3350845),(664,4612235519711716900941),(665,130305819648181),(666,3219781),(667,3252549),(668,3318085),(670,3187015),(672,3252551),(673,1472713363241877508),(674,29140346839060),(675,14942340130748496445506),(676,14610298737421724516418),(678,11275370536),(679,27381252195),(680,3187055),(681,1116954836974510097),(682,163426221028544491710826299398),(683,508963938873499696),(686,139103389311154),(687,1135006070466060309),(688,172884213875458018691234231915361341915180),(689,16912515196),(690,792718756300292232),(692,37480722203628425615786028),(694,1482901),(695,1081398),(696,1062973771101798541),(698,15033466976),(699,12080676916),(701,65289853454961072554352700),(705,1117012568181407864),(714,1787975236655292420),(719,1035926878865449012),(724,69827377619015),(731,17114800297),(734,544997684566949905),(737,138546787590249),(738,103366240927857),(739,140754602934434),(740,1148541614937571536),(742,14631420108),(743,6509764625),(747,17181958306),(752,53332018831392),(759,572025875844210733),(764,68725584339004),(769,67),(770,32039670540121858879045636),(775,21104009731682277039721076163185573954),(781,508963939007627272),(783,77380587498733948458254481),(785,46732801286169),(786,7181500513),(787,102266460979345),(790,69825498669118),(792,16644079736),(793,69826572509251),(794,2150098843603716459575852614696964),(796,62129588469808),(800,13826097307),(807,990861195576000564),(813,140204511707358),(819,88255421988844984502124548),(821,15089819494548771119110),(823,7383104139014942495836986222895145),(825,69277554475032),(832,1842018981268160537),(833,46732801212441),(834,12148121733),(835,69827377741886),(836,95118830026900),(837,4094124087),(838,69825297276990),(839,382838957635182617),(840,382838957366747161),(841,990896932254859409),(842,2072795),(843,572024230469492798),(844,262472306053435592238002880532),(845,20771662167917444825235713096273027124),(847,4161200181),(848,468430990793498671),(849,16711950460),(850,9408970012505484394658),(851,141295700902008),(852,38085074455495893286748226),(853,140204712886453),(855,4464621033075656753200),(856,140754200355032),(857,1153061709319610556),(858,32039855016569794759639046),(859,1116994974048518160),(860,262470492037476332793191841836),(861,1139548159779504309),(862,17181958320),(863,9297807599672186118169),(864,50583642480660),(865,1139529467276443796),(866,1134960438653132824),(867,4161200147),(868,139103322202266),(869,572019281996005438),(870,130300651741276),(871,792713258540793989),(872,69827377725500),(873,127558517137613),(874,1044959373397991630),(875,414377898989232148),(876,127558852591784),(877,34088551882790),(878,1153061709319880926),(879,9664012297),(880,307041169782294350802862006338),(881,3911124121526621863942),(882,1148548761762906291),(883,11207630898),(884,32989040255012),(885,140202498285778),(887,1139538264241840292),(888,69827377856604),(889,62128917299292),(890,1044950026273980580),(891,69822679752751),(892,90713266470932),(893,62128917299232),(894,563017030879158357),(895,62128917282848),(896,9298226489421435977940),(897,1148555905367113890),(898,508960088904769544),(899,508960088904769561),(900,67103352927869812387160089),(901,3691421734),(902,17114833116),(903,8275532637153536919841301003255852),(904,17181311138),(905,4686035995257410584622),(906,414377898519330841),(907,508960090381033489),(908,563017029805252677),(909,277331515939624790701357154348),(910,16912310364),(911,544979540074897433),(912,161084896190480),(913,382836208453320729),(914,468418346409599001),(915,32989040254996),(917,508963939007643716),(918,468430989786751023),(919,563009333223923732),(920,563003285440069692),(921,9445872497403442266260),(922,382835108740366361),(923,16980582631),(924,92368640614409),(925,9150648036531002441861),(926,508967238012370989),(929,3910993502292410744876),(930,1148557008704340130),(933,16712007893),(934,1044959372659425413),(935,508929300431577105),(936,936845491127328910),(937,563000534983155732),(938,53332622385169),(940,563017031214342189),(941,563012082338537504),(942,563003285440167968),(943,99517748904069),(944,1044959372122824868),(946,468400752277372953),(947,414377897445457925),(948,2751668244),(949,118761551593620),(952,508963937195335697),(953,572024230469492830),(955,2040033),(957,123709756735686),(958,17114808545),(959,8707908162161353261224),(960,17181909223),(962,572019281995628561),(964,69827377872990),(967,69825297080375),(969,16711999704),(970,508963937061052424),(974,1035944471051493460),(975,572025879736934494),(977,66498778860198348804268053),(978,1130534363857469606),(979,12818825270),(980,4686017992406793510960),(981,1148555358832672879),(983,139103322153108),(986,69827377872958),(988,138004548583588),(989,9445881505701738938530),(990,2089213),(991,68726724976693),(992,1067415241476603984),(993,140754602655920),(994,21103644531929143198848045331077283846),(995,792728651904958600),(996,62129588469840),(997,2751725593),(998,4685981960860727042128),(999,16912310332),(1000,3910984495093021786156),(1002,4649056922774018572332),(1003,140750105337905),(1004,8389484636),(1005,563003834994483255),(1006,68725651243067),(1007,69827176046639),(1008,68725986992195),(1009,69825296998447),(1010,140204713017532),(1011,9445876983410548113534),(1013,3691388975),(1014,549493036112388155),(1016,468430992672809039),(1017,138553431408764),(1019,168797668150216573936684183442075429158916),(1020,17046528094),(1021,69825297096763),(1022,120960574849172),(1023,572024229395554336),(1024,120960574963893),(1025,22542136057876),(1026,468427692124086289),(1027,120960574849205),(1028,69826370846779),(1029,68725651497020),(1030,50583642480708),(1031,1139547059999326328),(1033,936845489248256133),(1034,122408425186410819356295234),(1035,119688342092277903713206338),(1036,122609774608468),(1039,123159329734855),(1040,1134960438653132854),(1041,120409140920460),(1044,1044962122311188648),(1046,9445881522747927675086),(1047,990904630581035153),(1049,468427692862636064),(1052,68723436593188),(1053,56628540227591),(1054,17614360195764928077450771906454241284),(1055,5172564151737207253092909745405990),(1057,17114800344),(1059,16980582616),(1060,124255820685381),(1061,62129319985231),(1062,126455112474729),(1063,11275280489),(1064,129757943226532),(1065,136905037242564),(1067,16712057063),(1068,414377900465627161),(1069,572019281391935567),(1070,10810269458237556883522),(1071,855787295776981137),(1073,508963937061117969),(1074,99517077823528),(1075,563012082338471968),(1076,52232909922324),(1077,15053034108739421585474),(1079,990910679573217413),(1080,382836208453361669),(1081,549493036112338997),(1083,508960090515251217),(1084,66528037576771),(1085,103365905580194),(1086,8120721449),(1089,572025879736934462),(1090,68726725247027),(1092,1787953244006555652),(1093,127006747730084),(1094,1013428677710069908),(1095,508967238012108817),(1096,138554371571901),(1097,136904701575337),(1099,17614096554156082120614521895129235460),(1103,238713322386694149),(1104,68726725238869),(1107,15436030057),(1108,9335047858390890127381),(1109,563000534513369133),(1111,121504558719036),(1112,122106193731488467680346156),(1114,12752224305),(1115,16711876777),(1117,1004372544080191591),(1118,1130524467044843668),(1119,4612122914324513988628),(1120,98229908794118235862171714),(1121,140754468946125),(1122,2535581007851702181243768159764486),(1123,123709823819984),(1125,17114300592),(1126,33539064520742),(1127,563017029335531597),(1128,1148555359436914863),(1129,279808000370424893023302664236),(1132,8781695141208057848015),(1133,508963937866604583),(1134,2515298598550982996049172416266306),(1135,1013429776952729733),(1137,19948899517284195091136516),(1138,508967238012510256),(1139,1008926177124515936),(1140,15435898921),(1141,37480722203628425146023980),(1142,495453140528062505),(1143,572013781216305199),(1146,4686022496006420889679),(1147,15089819494548301324294),(1148,69827377856572),(1149,20771378196846996932004104412875571244),(1151,860257356205662311),(1152,3837206520499544596488),(1153,141304223744096),(1154,463904850171043881),(1155,15101239504),(1157,46732801155080),(1158,68725584339012),(1160,139105000063196),(1162,139104932913321),(1163,56628540252201),(1164,4464575966839121977352),(1165,468427692728123400),(1166,119860593008694),(1167,141304357847136),(1168,222657547345936),(1169,32040076255883895471611920),(1170,32040076422541273222185026),(1171,549493036112338963),(1173,797199263431647311),(1174,3837350653281953980441),(1175,17181958332),(1179,981897982156013608),(1180,98961751195669),(1182,9298172442926566744188),(1183,1008905279020638229),(1184,98963563388949),(1185,127006747828393),(1186,792729751416569992),(1188,9335043388883439091857),(1189,4169432591649823129647),(1190,572024230469156911),(1191,88254721026087579625398276),(1192,12616982577),(1193,57180846399558),(1197,563003285440184340),(1198,140754200354985),(1199,18777455063624665444250617059949461508),(1201,9298203972522206658692),(1202,1677885447),(1203,797199263834374224),(1204,2535563671855448907461402672087084),(1206,563012082338611285),(1208,851227062508625945),(1211,17614360195764928077432756408097587204),(1213,4575269945379467411493),(1214,4575269946479180365861),(1215,468427692258238472),(1219,1153060609606770876),(1220,4685981960860659482665),(1222,508960088904769543),(1223,508967237542346793),(1225,69826370822199),(1226,4169459613796068098093),(1227,1035926878462746676),(1228,8121032758),(1229,98964167532596),(1231,2150098843603716500109898662748181),(1232,9335047913926496157736),(1233,121503618965536),(1235,990909028627521669),(1237,508963937866588197),(1238,16980385954),(1240,32989308690452),(1241,544997684701659216),(1242,119861063303365),(1243,8117522258917231566932),(1244,508950742921715737),(1246,1315075283132653589),(1247,15089733919008555704326),(1248,139646433435753),(1249,17114554581),(1250,38387859393796452441759781),(1253,954821948431605768),(1255,8117549295912521187534),(1256,140754602959010),(1259,8560289168079053160612),(1260,15436751047),(1261,572019281593229374),(1262,131406673617100),(1263,1148545463832297679),(1264,20771479616315401206964439781539463174),(1265,122060287819955),(1266,122060287524996),(1277,1013431976446304464),(1279,495453140528062471),(1280,50583239565331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563881,get4 s2563881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2494081c3270e25 0x17441f48171052a 0x17b42fb83ab007a 0x11bc29884a5070a) (w 0x1e2401887b503ee 0x33402085fb099a 0x10403085eb0202 0x4060308040807b)) (q (w 0x1042f581f70205 0x244031808e8257 0x145c28e83c70302 0xf0c20380fb0a1e) (w 0x16a447a855707b6 0x4042cc812b124a 0x14c40fa81f70f12 0x17d42cf89970f6a))) (q (q (w 0x17ac2f685f7007a 0x17f42fd8031070a 0x104066846f013a 0x7343458512807b) (w 0x10cc12a85990d8e 0x24944508471080e 0xc41c285ed0bee 0x17ec2f5841f0842)) (q (w 0x142f8825b0d0e 0x1601e823d0082 0x17dc20389690969 0x10420f84210bda) (w 0x1a042cc40cd8bf6 0x13e409b85bd0186 0x23e4450825d0d72 0xe142f685f7019a)))) (q (q (q (w 0xc42fd841f0842 0x10404e85fd04b6 0x104030803d047a 0x17ac00284ab03ea) (w 0x2742fe899b0082 0x7dc0818100800b 0x1402085eb0f6a 0x1664024834880c3)) (q (w 0x954203850f0a3a 0x249414d88f50aae 0x7d40fb878900c2 0x11bc00287b50a62) (w 0xe142f585ed0bee 0x8f42fd80410062 0x15da002c4cd007a 0x8ac2e8888b01ce))) (q (q (w 0xe8415a82510e3e 0x91c19c823d06e2 0x2742fe84cd007a 0x142ff803109a2) (w 0xc0c1ce40318b32 0x1405d85fe807b 0x1602080310b3e 0xc6053809710bd)) (q (w 0x12020c1db0009 0x9ec38c406183ca 0x2ee15386e4813b 0x2512066c47f0975) (w 0x1ae2080c1e7030a 0x253438d4103813a 0x1a1c25782a10d72 0x1a3442d80c68257))))) (q (q (q (q (w 0x62c0fe8318825f 0xd0c17f414b8c4e 0x5ce0cc837c82cf 0x10da05ac3790169) (w 0x1f445f418f810e 0x4160b781048373 0x17bc3438279018d 0x1cb40b2416f88de)) (q (w 0x7dc0ae842501f2 0x5960e987dc82bb 0x6ec345815b12f5 0x1e9425f41c5837a) (w 0x6f40ad897683b7 0x1922124c1910d3e 0x6b2126c5b11216 0x9e60ea88f9027a))) (q (q (w 0x105213dc4c90861 0x12a41d882818466 0x3b4166c3e70756 0xec40a6814e85ff) (w 0xc2c304414d8d12 0xf9c148414f8f26 0xcac49c82f28523 0x18540a782910456)) (q (w 0xeac39b86070236 0x1b34429429187ce 0x257426482910c2e 0x1cdc30a86070656) (w 0x53e3c98309029e 0x10c2148c079112d 0xa4092823b04be 0x1b62014c3af0efe)))) (q (q (q (w 0x1e4c1f3823b8606 0x1cc2aa414f829e 0xa743544301834e 0xc7e1f1843a853b) (w 0xce63c084d30b45 0x1952004c2370011 0x269c00542378d46 0xdf6264895c8693)) (q (w 0x21ba143c28713b9 0x134c23542fb85f6 0xc7618e80a6872f 0x354254822b04a5) (w 0x53c08380490e46 0x19e2129c3e70756 0x94e2d8825307c6 0x97c08882070419))) (q (q (w 0xeac42b811b12c6 0x4460e883eb05ca 0x6e21cbc30b072d 0xe5c32b85b10222) (w 0x94c2f489150cfe 0x94e2b685c48223 0x44400281e30cf2 0xabc092827a8223)) (q (w 0xeac1f38857059a 0x192418482df022e 0x4463c084cf0222 0x9ee16f830905ed) (w 0xb362d083eb0e95 0x23ea17bc38313c9 0x100c42843978eb2 0x97c18181708737)))))) (q (q (q (q (q (w 0xeac08d837d12c6 0x245416682e507d6 0x1f5c220425f8f26 0x6ec0b981be859b) (w 0x75423441738c06 0xe8e0d2839d8c06 0x9821e1c4c90d61 0xbfa130c2470702)) (q (w 0xabc21842ff824a 0x1dfc014812505be 0x132421d84030736 0x165c1f182c308c6) (w 0x105c1f383ab04be 0xce619c85ab10ae 0xce41f3825f0475 0x97c0f1825284bf))) (q (q (w 0xb8426f42538b56 0x5060a2814084bf 0xe4a0a2c7610951 0x13040e442e1866a) (w 0x16c10480bc8393 0x29c02981ce8413 0x5d403443358412 0x17320bac2070862)) (q (w 0xb42103c34b0676 0x2a632080a900a2 0x51219cc4751249 0x1b720a2c3e70756) (w 0x6da1cdc42906fe 0x9c0a283b11122 0xf9c1d5843701d6 0xc240028781099e)))) (q (q (q (w 0x101c44243c98f26 0x10721e5c1bb02e6 0xd433543db883e 0xd61ae82d50c06) (w 0xfae1a083550b99 0xcf619e834f0b99 0xe8c0de434f8e8a 0xc241e143a38322)) (q (w 0xc2413082fa8787 0x224c17f426185be 0x215c15783c30862 0xb7c13083ab07ce) (w 0x1cdc1e4819f0612 0x8f4383867685f7 0x94c39b85e71052 0xbfe44983e70756))) (q (q (w 0xeac39b811b0ac5 0x50410943c387ce 0xe0c10287bb03ce 0x8ea0a0c4c90856) (w 0x8ee17f83e70786 0x139a0bac6d502e9 0xbfe088846f0df2 0x5021e1c071136d)) (q (w 0xf9c1d583c9033e 0x67c01483b08283 0xa61f383ab0792 0x1b64149824702e9) (w 0xa41f383ab0e6e 0xc7c32141758282 0x100c0ba8585058a 0x105c1c281410052))))) (q (q (q (q (w 0xbec2df810710ae 0x444366802882eb 0x502014c32b10ae 0x41c0ba8029000e) (w 0xa642b82fb0476 0x1c42b837d0281 0x64403e832b05fe 0x94c1e4823b029e)) (q (w 0x10da088c3e70756 0x1cdc08885d90236 0xa41f383ab05f6 0x258c37c81448053) (w 0x1cdc0a781910236 0x94c1e4807d05ca 0x239a088c3e70756 0xa3441482471046))) (q (q (w 0x74401384a9028a 0x53c391869101aa 0xeac1e4825305ca 0x4460f0811107ce) (w 0x78431d82610ae9 0x30c34041118222 0xa601481108237 0x1c9a088c1f71299)) (q (w 0x64430180d7133e 0x110413b88d28283 0x1ce44bf4145887a 0x13ac25b414f8afa) (w 0x120bac5dd0bc6 0x1e142f441e183c6 0x1c444e8857d02f2 0xa42ee85b303ba)))) (q (q (q (w 0x174a11dc4d30bc6 0xd6c4418253818e 0x101c202879f06ba 0x17541ea82c30f9a) (w 0x176c01485dd0bbe 0xab2130c5e30476 0x133c11d85db03d6 0xa42ee85e307aa)) (q (w 0x106425781f30bce 0x9de2f180290bba 0x100c0ba42ad84c2 0x176c26781e5093a) (w 0x120f2c0290476 0x11b422281e510b2 0x176413085e7055a 0x128a0f2c5970612))) (q (q (w 0x79419081eb0f82 0x9842f384cf0832 0x8ec2ed82c307aa 0x7962f180290bba) (w 0x15f2130c4050025 0x13242d9875503ba 0x176c2cb81e50bd2 0xd642e342ad8476)) (q (w 0x17a426485b3055a 0x14044a741e583ca 0x9942408626855b 0x1e7a132c4c90f86) (w 0x145c37e8405102a 0x9942f4846f11de 0x17742d985df0baa 0x7540e8857d0052))))))) (q (q (q (q (q (q (w 0x176c2f181b903a6 0x217a132c5d30476 0x17742d981e311fe 0x210c2f485e30052) (w 0x6c2162c1e5000a 0x78c162819b10ca 0x2fc2be8265000a 0x66e2cb823b0bb6)) (q (w 0x8ec2ed875b0bc5 0x52c050419b8336 0x79442140a1817a 0x176c05f859683cb) (w 0x23fc2ee42658476 0x7942f485e30052 0xa8c1c080a0858b 0x99449b857d00ba))) (q (q (w 0x8ec2d98351067e 0xb140cd85d9090a 0x9961d282248143 0x66c2ec80a10b66) (w 0x2840cd85d904f6 0x2844d185da8143 0x892050c5e30476 0xa42ee85b31176)) (q (w 0x79405085e908de 0x2860cd85d90bc6 0x100c24e846d04ed 0x17a4014817503d6) (w 0x133c11d85db03ca 0x2372050c0a10bce 0xb0c24c838f06b6 0x66e11c876a82eb)))) (q (q (q (w 0x17640f2c0870225 0x792112c3210656 0x1a44002423b86a2 0x8320f1c1d103c6) (w 0x24ac3544277830a 0x1c400d886900da 0x78c13b82830062 0x177c2ea823b0bb2)) (q (w 0x8941c780570b66 0x213c139854d040a 0x178c16187bd0bce 0x8ee05085e50bd2) (w 0x89411d87170af9 0x178c2a687bd0bce 0x28c42f42258bd2 0x114c182830f0ffa))) (q (q (w 0x74153881f097e 0x52c13680690036 0x17402880bd0632 0x2842d985cf0afa) (w 0x8142a6837f070a 0xaa4348401d926e 0x1cbc002844d080e 0x29c038856d12b6)) (q (w 0x78c2a6805f00a2 0x12fc2ec8321017a 0x8144e186eb0132 0x74171847f06f2) (w 0x1ef42f385df044a 0x762cb85e90bc6 0x174a02fc7eb07e1 0x1e4048401d803a))))) (q (q (q (q (w 0x259c10a4225807e 0x81425e8417109e 0x742ed83770996 0x85605085e50bd2) (w 0x81c10181e7125d 0xddc10a82b50742 0x742ed84cb0b66 0x1f4200ec5e30bd2)) (q (w 0x1f8c21f4203919a 0x204c02742078842 0x5e410889d900d6 0x106411e814f11ca) (w 0x13e00e85dd0bc6 0xed405880250a99 0x7ac49b840f00aa 0xc8419585e70d2a))) (q (q (w 0x23a108c2c3071e 0x181447b82ef0712 0x8441ad835d04ba 0x8b411780370756) (w 0xb0c12882550456 0x742ea85df029e 0x8f402782470bc6 0x984460838e8423)) (q (w 0x96c37885e30586 0x7411e85df0baa 0x7ac1a442158422 0x91c4d0823b8bc6) (w 0x13c0a782150bce 0x13e10885d9047a 0x8f40a7823b0bcd 0x13c19082110bb2)))) (q (q (q (w 0xe142d983be809f 0x7411e814f094a 0x13e02784850142 0x120a7c0870a99) (w 0x22400241b38366 0x8461c089368113 0xc941c842158636 0xa8e27980c28477)) (q (w 0xaa621087df087d 0x74c162c1930601 0x1ea2171c46f0eb2 0x2e434942fb827a) (w 0x62e0fe818b0ea2 0x1a541b184d10741 0x116217fc34d06e2 0xafc12b431987d2))) (q (q (w 0x7b4002409d813a 0x3a6074800483db 0x1218dc6850009 0x6d400241b18362) (w 0x6de0db8004836b 0x12045c19f0115 0x3940024085810a 0x3ae075800481cb)) (q (w 0x672076c19f01d9 0x1d7c002419d833e 0xd8e4038004863f 0x121bec6ab0009) (w 0x219400243a58e66 0xf2635d8004877f 0x24fa1f3c8010009 0x250c00243f1833e)))))) (q (q (q (q (q (w 0x73e0e780048813 0x1220ac19f1281 0x67c2af44318a66 0x10ce2b68004833f) (w 0x1219ac3350009 0x113439a40058632 0x11f4467431985e2 0xf7c22f8552889b)) (q (w 0x228447a839688b3 0xd442e6446388de 0x7d43e2433f867e 0x36603c80d888d3) (w 0xd12235c05d0d9d 0x10f421a81c10fbe 0x1e243da88f911ea 0x273a1a2c46f0a62))) (q (q (w 0x10221ac30705be 0x1d92020c3350412 0xcd62e9859b07ca 0x18442c08999111d) (w 0x16e40ef8213031a 0x185419a860909a2 0x7dc0ab815b02c6 0x30a0a9c1f302a6)) (q (w 0x1f1a0efc4dd09ea 0x4a6094858f0d6e 0xe3c086c2a90219 0x1b440e986f10932) (w 0xcd623782c307be 0x1b6a21ec0c71105 0xfea0afc15f02c6 0x11d624788ab08e6)))) (q (q (q (w 0x48e091852f03f5 0xf840bd815f087d 0x11fe0bd894a83f7 0x16ba248c1610c29) (w 0x53c17c44958d7e 0x53e18382df066e 0x2232133c5b304cd 0x29219bc2df060e)) (q (w 0xb2c133805d0036 0x165c038831506ea 0x29619b814f060e 0x6d20a7c02d09c9) (w 0x72074c1ed01d2 0x177c12941ed894a 0x94e192832d0baa 0x11bc3ff832d0256))) (q (q (w 0x4ae2ef83250baa 0x123c09585ef0ba5 0x2942ed846f11f2 0x6841fc412b803a) (w 0x12bc047806f084a 0x17542ef82530d0e 0x1be0ea846f0ffe 0x1bc37f840b0de1)) (q (w 0x177c28886b90ace 0x11bc3ff82e50baa 0x1be0ea80a50bb6 0x1ba0d0c35b0475) (w 0x7409581a1044e 0x178a037c0a50bb6 0x175400e832d066a 0x12ba095c0a50bb6))))) (q (q (q (q (w 0x23d435c41a182be 0xb0c15483250912 0x17542ef85e3066a 0x75423780a50bb6) (w 0x4ae00e812b109e 0x178a108c37b0421 0x1e24343816307b6 0x23e424783250712)) (q (w 0x74237806f0256 0x1be2ea80a50bb6 0x213c37d82c30f45 0x74c0c981a70bc6) (w 0x205a095c0a50bb6 0xcb403c812b1112 0x20e424781a70642 0x1bc08f81d30326))) (q (q (w 0x2942ed85d50bbe 0x1be2cb801d08de 0x178a095c351105d 0x4fc067862d0d36) (w 0x177c378848f0932 0x742e9846f0baa 0x29603780a50bb6 0x2c41b180230a99)) (q (w 0x2240f080a50642 0xd4c0f2402380de 0x8e2a680230bce 0x8e01180a10bc9) (w 0x165c24f89710ba5 0x8c2ec84d10792 0x2961e984b680df 0x176c05284031221)))) (q (q (q (w 0x17943b9846d00de 0x178c3cf85e70142 0x25a440540a5803a 0x89e34781638d72) (w 0x1fec24486c107b5 0x108420f8463044e 0x1f43c481cb04f2 0x7440b485e6844f)) (q (w 0x16cc2ef8691044e 0x8c2ec85d30baa 0xad416641698b2e 0x128c1d084b10806) (w 0x89e03784d108da 0x1bc4220813712d1 0xb1c27c811a8477 0xa94450823b04ba))) (q (q (w 0x1e240e581f7083e 0x177c11385e70d0e 0xdc43c783850baa 0x46e0e880230bb2) (w 0x12c42f3846d00dd 0x1bc2f3423b8d0e 0x89a129c46d08de 0x49c47c422780c2)) (q (w 0x107c11385e70396 0x8ec0fb8253095a 0x1e3c1b881690236 0x177c0f685e90ba6) (w 0x178c0a385970baa 0x177401480230bb2 0x214058411b814a 0x5a62a6812780a2)))))))) (q (q (q (q (q (q (q (w 0x84402a80b70159 0x8462218276816f 0x2dc4f280510ba6 0xcac2f381eb02d2) (w 0xb0c43b838f0afa 0x178c08d85db061e 0x2942ee80290b66 0x2962cb80230bb2)) (q (w 0x10ea05bc2c31365 0x35418c411b8572 0x1f41d783b10456 0x1c407583a4844f) (w 0x237c39c83151216 0x134403783a108f6 0x8c2ec80a506b2 0x144108816880df))) (q (q (w 0x176c2e7857d03c6 0x8c2ec85b300de 0x15c2037c5970ba6 0x78c04280b101a2) (w 0x165c01185d901d6 0x25941ff40d18bce 0x1f42f781f703ea 0x11bc068869f0e16)) (q (w 0x165c2a6806f0bce 0x17641d583b90bbe 0x1be2e9801d0046 0x125a068c2db124d) (w 0x90c02541698a7e 0x944046800f00c6 0x178427482f30c36 0x23742878329045a)))) (q (q (q (w 0x2dc472841d0272 0xd6c1ae80a10bca 0x17642ea85df0586 0x177420c83d50046) (w 0x10ec09c850e8097 0xd7c15f8559087e 0xf542ea85df124a 0x83c2f342118832)) (q (w 0x100c3d488a102f2 0x92c1de83a7075e 0x203411583ef07aa 0xc5c25781f30622) (w 0x8c2ec85e5014a 0x83e03785dd0832 0x4e424184d902c5 0x83c21f843b02f2))) (q (q (w 0x96418b84af03e6 0xf542ea85df0422 0x29402585db0832 0x8c2ec806f0bba) (w 0x10ec20183ae8097 0x1fc415c822b074e 0x2941f7804b0a0e 0x1bc2ee841907aa)) (q (w 0x4542ee404b8142 0x4540fa85d2822b 0xaa446d8216822b 0x10641ea82c30423) (w 0x1064108423b8bba 0xafc10789248423 0x17542ef82110532 0x8ec2ed85dd07aa))))) (q (q (q (q (w 0x29403781150096 0xaf4128404b8142 0x12c2f1406f845a 0x1f7c0aa82168097) (w 0x12e025801c814b 0x217208ac0eb0369 0x6406d82d9045a 0x1f438a82ef05e6)) (q (w 0x6fc07b87d082ab 0x220c38740f78d16 0x484466850b089a 0xf1c47b852903ae) (w 0x1b1c033807b01ee 0x177c0aa85d3019e 0x11bc247813f0baa 0x7402583210de2))) (q (q (w 0xa542cb80230bb2 0xd2c19d85e7126e 0xc72090c04b069a 0xbb20ebc28d0512) (w 0x3dc31686b508fa 0x174c03380cf00ea 0x1bc4368813f0bbe 0x55401185d90932)) (q (w 0x1b44378813f0932 0x176419085d50bbe 0x4842ed80230096 0x165a00ec01d0b2e) (w 0x26cc472813902aa 0x17542ef85dd0832 0x17a4161804b0642 0x176c2f2814703da)))) (q (q (q (w 0x19e01185d90242 0xb6c016807f0a85 0x1bc179861b092e 0x1be161822d0732) (w 0xf3c07786db0ba5 0x1bc0ba84170956 0x19c1dc83ab048e 0xb0c1c780a1028e)) (q (w 0x4842ed83210baa 0x7b42f480230bb2 0xd041aa8937052a 0x178c00e85e70096) (w 0x13c123884c80cf 0x153407581b513c6 0x1842cb830f042a 0x176c2f28067077e))) (q (q (w 0xd5449b80230242 0x742f3804b0682 0x14540b4401d8142 0x12e16183328047) (w 0x26b2027c34d0741 0x1c4d640678b7e 0x1b240ce855c80eb 0x33e15388d88143)) (q (w 0x68207bc2ff0b09 0x98c168412183ee 0x25b42d0413984d2 0x944007814e828f) (w 0xcac397414f84ae 0x242c01580fc82d3 0x253c27d85050e16 0x7dc2f788b08057)))))) (q (q (q (q (q (w 0x686410860682eb 0xaa0ebc1d70161 0x39400e402b8322 0xdf414787e481cb) (w 0x1e7447241ed80c2 0x6c2107c6490c86 0x22dc00e41b188aa 0x85e2db801c842b)) (q (w 0x8ee26984c90cad 0x2022125c3ed0039 0x54c4a642518382 0x96620287cc84a7) (w 0x98e1ea83df0cbd 0x234208ac0850229 0xdfc2e64267917a 0x4544f2426986f2))) (q (q (w 0xe3c11e835913c6 0x1400e804904aa 0xf1425f400583c2 0x1e9c3dc83b7060a) (w 0xb5c11583590c2e 0xbbc179838f066a 0x1cbc38a840301aa 0x16e4301800500fa)) (q (w 0x68430383df0586 0x188c0aa4277890a 0x1b5c224813b1096 0xa26301807d0e2a) (w 0x1524147c1cd0121 0x21a442582db045a 0xa6622482ef05e6 0x6d4152c0eb0add)))) (q (q (q (w 0x23412a823d13c6 0x78414c82a780e2 0xe541c783590512 0xf7c161860d0c06) (w 0xa9e03e82a68513 0x1b8c01b890b0009 0x185c1ac8499054e 0xe540f587bd071e)) (q (w 0x1854303860d0b72 0xb0c144860b04ee 0x9aa002c60707be 0x6b439a813f0326) (w 0x11b43dc82a901aa 0x1f4306822b0942 0x115a09fc40303d6 0x186c2228037007e))) (q (q (w 0x1fb213bc3df05e2 0x1ae4065868f038e 0x106421085450a92 0x4fc05b8441083e) (w 0x1ef430b827705ce 0xb0c306860300fa 0xc8c194832b0642 0xbc333413f87be)) (q (w 0x74024870701fe 0x8ac117840901ba 0x140c2868541092e 0x106416a85490c16) (w 0x180c05b8441083e 0xca41ef82c30c1a 0xa943dc40dd8646 0x37207fc4a10456))))) (q (q (q (q (w 0xc8430980ff0806 0x23441987f681bb 0x186c13b8037007e 0x4fc030864f01ba) (w 0xcac19483230342 0x180c18780050642 0x184c1ef83850c1a 0x1ee425040058c0e)) (q (w 0x1c414681d681bb 0x3fe39882f303a2 0x11fa09fc47903fd 0xfcc38d41c787ae) (w 0x2960ac80a483af 0x72097c21f025d 0x62400e4159830e 0x60e0c1801c830f))) (q (q (w 0x720c4c18d0039 0x13400e418d87d2 0x386070801c809b 0x72073c0e70039) (w 0x41c076401d8232 0x6cc161865481db 0x440d441078f46 0x3a208cc0790122)) (q (w 0x261a074c455010a 0x46a0d9c47b03d6 0xae4009411b8836 0x73427285490a76) (w 0x12ea009c03f006e 0x3b20ffc4bd0d4a 0xc940b740218042 0x20e44de81a681db)))) (q (q (q (w 0x13f428781d30326 0xb6016809082df 0x1d3210fc24b0e95 0x9de0c683ab01ce) (w 0x1522144c24b08c9 0x5c0b042a58236 0x74c4d842a78032 0x7b40f488e68597)) (q (w 0x8bc47141ed8b82 0xb6e1cd834e859b 0x120421581590265 0xb9e25d84bd0426) (w 0x10ac09980e10825 0x33425e84810b9a 0x3361d580070976 0x5e4035828700c9))) (q (q (w 0x1ae20b82b10d5e 0x384029818702a1 0x1844002859a830f 0x53a143c45f0c12) (w 0x10e20a7c07705d6 0x12c12b42b1826e 0xbcc178801105b2 0x180c03f82a702c2)) (q (w 0x114c15583048097 0x3fa12bc4bb097a 0x112207fc32b0456 0xaae425811b0912) (w 0x231437188a10289 0x51630189650556 0xa92176c0fb0781 0x1c9c03b849b13c2))))))) (q (q (q (q (q (q (w 0x64441d81910bf2 0xbfe3de85ae854b 0xc5645386250389 0x1c8a18bc7bd0ca9) (w 0xc560c88691062a 0x8340ac8183039d 0xc5418cc1e1040a 0xa1c00382ff062e)) (q (w 0x21a4155821885ff 0xcac30181690892 0x1dc03f82488433 0x72c15281d30432) (w 0x189430185ab028e 0x1fe0c8832b1156 0x112415b87f1071d 0x22ac03f807d02aa))) (q (q (w 0x64430186250656 0x514396896880ff 0x259415581d50dc6 0x168c1f886910596) (w 0x180c03f864d0ca2 0x516003831880ff 0x78c465407f80fe 0xcac38b85890312)) (q (w 0x1fc325865d0b4a 0x1fe45382ff050e 0x51e102838304ad 0x1c8c34881910389) (w 0x86600385d682ab 0xec3ca42498996 0x1fe124807e8077 0x60c47287030f55)))) (q (q (q (w 0x566106817902b2 0x186c008800f02c1 0x13421b400f854e 0x28c04f81010023) (w 0x27e0c4820d075a 0x12fc4ec84530609 0x134028806b00da 0x62440c8205086e)) (q (w 0xc3c2d085cf0b0a 0x129422f86430586 0x92403f863d0c76 0x1fe208818680d7) (w 0x7a405a86b30b99 0x8320c1c007098a 0x1840c141878312 0xb2c0ea83fa80c3))) (q (q (w 0xb3a0c1c72702c2 0x1b41368151050a 0x3417b42a580a6 0xb0c4af42b78056) (w 0x1aa17fc603001e 0xfac3a24315831a 0xc5e262839b000e 0x5542d7431d80d6)) (q (w 0xa1c1ef8625063a 0xc7418b8676863b 0x55c13a431d80d6 0x1ba4236869f08ea) (w 0x6440ac81d10802 0xd6400784850e3a 0xcac1ef82c312da 0x566003869f03e6))))) (q (q (q (q (w 0x105439a87670055 0xcac0c883b90b56 0xc74143806b02b2 0xc3c15b85a282b3) (w 0x1c22f828702b2 0x16aa0acc06b0772 0x19b40aa427587be 0x81406641558b5e)) (q (w 0xdbc1d580cd93be 0xc5403581590996 0xa2c21881b682b3 0x3941d883b3004e) (w 0x1ac0ac83ab031a 0x15041188496804f 0x39616185490a6e 0x9404b82a50265))) (q (q (w 0xa0c0f389b7015a 0x1b403282cf00b6 0xbdc028804d04da 0xc3c2e785850312) (w 0x18ec2d0800708be 0x50c1734027804e 0xddc102877d0d7a 0x1ac032c0070996)) (q (w 0x90c4c64027804e 0x1b631185aa80d7 0xae401c824104a9 0x50e15887d48267) (w 0x5660e984730801 0x144a120c54f0fb5 0x2804136c4dd02ca 0x714348428b8752)))) (q (q (q (w 0x16bc0cf866d0922 0x67e14381910f7a 0x57c152c17b131d 0x280431a86db0246) (w 0xcac0ac80d70fb2 0x6441d484a5033e 0x67e013828710e2 0x9c0cf86230b45)) (q (w 0x1b6124802700da 0x6fc47681f30f55 0x1b4030419f81ea 0x240c05a81ec80c3) (w 0xc3c38441ed894a 0x67c22982b78caa 0x1294339845f0c2a 0x198401383e100da))) (q (q (w 0x129403087f300c2 0x116c08a4061862e 0x1c18782b705ee 0x18540f183830b5e) (w 0x1b422f80610b5e 0xac43e84061804e 0x71c102883f119a 0xf842d280f50586)) (q (w 0x1aa208ac32b0fb2 0x5a44348405125a 0xe3c3ec860307c2 0x17e414e41698656) (w 0x17c0a181cb0e0e 0xe3c0b4807b0796 0x1f6430183e1094a 0x18414381150656)))))) (q (q (q (q (q (w 0xe0c161802700da 0x243442488a080f7 0x45425c86a8822b 0x72c18782f701d6) (w 0xf8400384a508be 0x1f643f083ab004e 0xcac036807b071e 0x73a03dc2c300c2)) (q (w 0x189c409831b00b6 0x26404b83570506 0x2142c38041024e 0x117c18782f708b2) (w 0x7842428027000e 0xe0c030807b00da 0x18610281fe80b7 0x5b421b80e9039d))) (q (q (w 0x1df410287c3097a 0x1b400384cb03c2 0x10da02dc05b06de 0x186030877d01d2) (w 0x20fc39681350405 0xf9407a891907ba 0x208c380407b8092 0x3ac0288127076a)) (q (w 0x19741d582f7010a 0x16340f080ff00f6 0x184433b832b0b9e 0xc3c1c182050f7a) (w 0x1c22f86510b56 0x16c332806d004e 0x5e40f087c2810b 0x3a62d580491232)))) (q (q (q (w 0x247c07480610cb9 0x2141c2836f0c22 0x1b4013800700b6 0x902030c60700b7) (w 0x48c07984e505ae 0x1a7c3858073060a 0x245c0fd8091047a 0xc3c16180490e0e)) (q (w 0x64406c80d708be 0x191c2d0881900c2 0x1864321863b0f7a 0x129402d80270c7e) (w 0x1c44f1831e80c3 0x1c1c048823d086e 0x206422f830f0092 0x190c31d85a100c2))) (q (q (w 0x924252805b004e 0x6f40cb8122804f 0x6640de405b837e 0x564500863480c3) (w 0xcac38e86030db6 0x64406b406d890a 0x35e2218256810b 0x16bc074c4c51059)) (q (w 0x45600381e881ff 0x1ff207fc0ff0b5e 0x8e403884750642 0x3e40a181830dd2) (w 0xb0c385869f086e 0x16942d38191001e 0x12942cd85ab0b46 0x3e607f88a7004e))))) (q (q (q (q (w 0xc1c26580d70b35 0x3e60a2802701f2 0xd24008891d0201 0x18242e785811386) (w 0x3fe0038027067e 0xcfc093c1e5086d 0x11aa0a2c027026b 0x5660c480118022)) (q (w 0x195421b85cf0b22 0x5a60a2811501f2 0x10dc2e781590b01 0x3ec27241798c12) (w 0xcb4192825d01ca 0x60c374807308ea 0x1a7c385805f0286 0x64401382e5094a))) (q (q (w 0x3e4312800f0586 0x65e14a8603114e 0x13740b288ab0a25 0x60c08980730642) (w 0x1a7c385815b01f6 0x192c21b800d010e 0x5e40c881970c9a 0x51430180f902d2)) (q (w 0x5642c640fb804e 0x3ec32884370b9e 0x1e9a07cc14501f2 0xc1c265825701ae) (w 0xc6401384a501f2 0x131416d40d7800e 0x5e407f40f9800e 0x76a07dc6110b36)))) (q (q (q (w 0x1a7c38581f301de 0x22f2077c429048e 0x3fe21b8087046a 0x3fc05888d103cd) (w 0x173421b808700ae 0x3ec077833f1386 0x3ee003802701ae 0x1c013827705ed)) (q (w 0x9c07d80d7060e 0x3fe170839481f7 0x44e16f833f07cd 0x44c0d884290cb5) (w 0x35c01381e10112 0x245c32540d781f6 0x45407440fb8c12 0x185448b866081d3))) (q (q (w 0x9b2074c0d701d2 0x2443d180730642 0x3c43e581c7044a 0x182c03582c30092) (w 0x189430186110b36 0x45648b85a48227 0x48c3d1832102c9 0x1f2c0fd869f0122)) (q (w 0x9c25282c30092 0x51606b83e5010a 0x4540a289170cb9 0xf9401386250226) (w 0x35c07480fb01ae 0x82405188bc81d3 0x14401881e711a2 0x2fc21b8581010e))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c4dc87cb0456 0x1294308859b0586 0x1c01380e901ae 0x21c11a82668063) (w 0xd2421b85cd03ce 0x44e19f80071386 0x9c01880ef0269 0x3bc089403181d2)) (q (w 0x194430484590b0e 0x35c01380e90062 0x6d405d88128063 0x2cc07586270177) (w 0x104005833f012e 0x1da4044810701d3 0x154c3e5859103c2 0xf94013845f0cee))) (q (q (w 0x1294339813f040a 0x3be018800701ae 0x3c42d384a500b5 0x35c16181c701ea) (w 0x8ac419802280b7 0xe54188832106c6 0xb0c2d388670df6 0x125c20282308047)) (q (w 0x154414a800d084e 0x173400585350a7a 0x3044e184f309e2 0x12940f080890256) (w 0x11642bc82c305ca 0x35c2cd805b0046 0x3bc2d580270c06 0x8e01880d707ca)))) (q (q (q (w 0x1e9c0f0808901d1 0x186c2c0822b06c6 0x129422f86110aa6 0x1c06b8049004e) (w 0x1f543ee812280b7 0x5c190817300be 0x8ac04480910ffa 0x1294161861b01e2)) (q (w 0x5e06b8049004e 0x2ea02fc7cb01ad 0x189c059843701d6 0x270c09580970b9a) (w 0x7840448041040a 0x5c02f80bf0b1a 0x9c011862500b6 0xc406b83e501de))) (q (q (w 0x3e40f64017800e 0x8e00b8031004e 0x5c06b87cb0b45 0xc122872480b7) (w 0x204c03d8083056a 0xd240058321001a 0x189c276853d0122 0x2cc27984f1052a)) (q (w 0x10406185cd012e 0x16c09582051386 0x193417281e10112 0x11642c385a30092) (w 0x35c30483e50ca2 0x9c01880230caa 0x4c2005c007002e 0x9c00583070996))))) (q (q (q (q (w 0x1a542d7400b8706 0x16ac16183950656 0x183c2d240178b42 0x2c2d882c30b3a) (w 0x63407389d68047 0x91c4f284970456 0x205c2a080230772 0xd64188832b0652)) (q (w 0x16c418786fb072a 0x117c16185a10b4e 0xa542ce83850016 0x5c2e685ab000e) (w 0xa5434a85cc802f 0x1d7419186a90cfe 0xb0c37f86fb0582 0x2c33c86370c92))) (q (q (w 0x173c0c040278c4a 0x2dc39e886b0a46 0x83c31e879d014a 0x1bfc43c82c30016) (w 0xc634186fb06ba 0x1cc01b82ff0e15 0xee40478093050e 0x5c01383850062)) (q (w 0x190c20a808e804f 0x5e00b80270083 0x15ac28180db06c1 0xbac21d873d081a) (w 0x1aa441982a1045e 0xcac191867104e6 0x1bec00582c3072a 0x167400b800b0c92)))) (q (q (q (w 0x6341d586ee804f 0x279402b80b1004a 0xc3c2d7802303d6 0xd641c2845f0656) (w 0xe54190835b06ba 0x9cc01386fb0586 0x16ac2d08007002e 0x2c34186488047)) (q (w 0x3407240258046 0x1a0c1ae83b913ca 0xd6418880250062 0x9cc43c86fb0dfe) (w 0xe1422f830f002e 0x10400380230c4a 0x3840a840178046 0x5844bd87268047))) (q (q (w 0x9e00585b0804b 0x762018c8b5087d 0x53c39381610276 0xbac30d40418a56) (w 0x10fc04d802500c6 0xe344ed841f03ee 0x15e1c4878f0656 0x16e0fb815f0965)) (q (w 0x31c031822d0c35 0x7dc39e843f0136 0x15c2d5405f83ea 0x166c3c7804105aa) (w 0x16741c683890656 0x12ac02f40578b4e 0xb0c1c7835b0d3e 0x166c2d584990b3a)))))) (q (q (q (q (q (w 0x5c01385a700ae 0x7cc2558030804f 0x15e1c282868063 0x1a440c8832b0389) (w 0xb34179405f8e46 0x17a031c3a91402 0x4ec03183890ff2 0x15c348872312ca)) (q (w 0x9c03e80170016 0xe3c1618642804f 0x18e01385a080bf 0x191c01281eb0785) (w 0x26c20f80ed0c7e 0x161430c863f0c86 0x192402d878f0642 0x181c1c683890016))) (q (q (w 0x7d434f405b817e 0x20e255869e80f7 0x20c21f86f70135 0xe2c321808380f6) (w 0x192405f86070c7e 0x18c02d805f0016 0x266400bc017004e 0x16e13a8016804f)) (q (w 0x1fe43c7812104d5 0xbc41c4832b088a 0x1f415382c905e6 0x1a440c887350276) (w 0x17c1ec802a80bf 0x5c005805b1382 0xf7c3214027804e 0x25b200bc017004e)))) (q (q (q (w 0x9e23782c3021a 0x97202dc25104d5 0x8406e405f89f2 0x2c4228828d01be) (w 0xa7c2b440218942 0x424382898f0882 0x9415888cd0216 0xb0c0fd872702c2)) (q (w 0x1cac14b82d480c7 0x1c4175814f0042 0xc8c190887d00c6 0x19fc0f582c30652) (w 0x15c00586790656 0x92010c0170c4a 0x22626b832b00f6 0x1042b5866f05a9))) (q (q (w 0xca419582c30e56 0x1a7c17581f5082a 0x21f431280210112 0x18a010c057002e) (w 0xe3c1798869045a 0x1f42d840418586 0x2c33c86710082 0x214091806c8083)) (q (w 0xb0c0fd804102ca 0x2c33888710cf2 0x237448b806e8083 0xd6c24c869f0956) (w 0x9a031c2c3071e 0x126403186f102ca 0x1b8c07988cc804f 0x126420a8727004a))))) (q (q (q (q (w 0x104312802709ae 0xe74385402790fa 0x21c431280270da2 0x8443e80411402) (w 0xa92010c057002e 0x25f40d440278842 0x230c1344041834e 0x15e0e484c108f2)) (q (w 0xb52031c6330c41 0x15a036c35d0d02 0xf542d24057800e 0x2160c683b080df) (w 0xc84003826504f5 0x1fe0f8807e8113 0xaca04bc5571249 0x5b416983810606))) (q (q (w 0x84c30f85cd02d6 0x7bc2518201081e 0x26e00381eb0366 0x29642384cf0642) (w 0x2414063817d1311 0x19dc19586428167 0x1984195863c8177 0x107431f80b28183)) (q (w 0x7dc0fa832b065a 0x1f402040b3920a 0xd7405986470cda 0x24140fb81af06b6) (w 0x30430181a10322 0x1b142d040418052 0x61c082801c8167 0x1a4439181d101aa)))) (q (q (q (w 0xe4c24a801d8312 0x191c014824b0586 0x2ec3cf80b30342 0x237206bc0290182) (w 0x1064323832907aa 0xe1c1ad80290182 0x75435c40dd86ba 0x26fc06fc7270596)) (q (w 0x9744778389085e 0x18fc1ae835b065a 0x68406b80dd0656 0x30405980410c06) (w 0x46a020c0290176 0xf5430486910912 0x19343cf89250c96 0x192c19783270c3a))) (q (q (w 0x18ec11b86510052 0x29404480410b46 0xc8438686788083 0x164c31387e6814b) (w 0x2ce3a7800703d6 0x185c05980f50cc5 0x15c0f78125025a 0x29400380290642)) (q (w 0x1a9c14484850d4e 0x1c342d84057890a 0x192202bc32100ae 0x90c14840a58446) (w 0x245c06040b3847e 0x22601480890342 0x22410f82170149 0x3ea02bc04100ae))))))) (q (q (q (q (q (q (w 0x15c11d82890052 0xd242c740418082 0xc840934057817e 0x10dc10587fc8113) (w 0x6411840a5831e 0x19a403683928177 0x1b633a82c30c5e 0x163c03f818910f5)) (q (w 0x16b40f5806d017e 0x10432980890c8a 0xe2401a406d800e 0x2524028808a806b) (w 0x217c106812d030a 0x4a203fc00703d6 0x2b405c808b0036 0x8040fe894900a6))) (q (q (w 0xd443b858f00fe 0x16b431786690642 0x1b4003864503d6 0x10432980890cea) (w 0xd4386867c806b 0x191201ac0410642 0xd433d832b024e 0xd619080410ca6)) (q (w 0x10da020c1dd0b1d 0x1e40d4406d84ee 0x18c2044c2310176 0xdb421a408b83ca) (w 0x63c17c40b986ce 0xc8405dc30705be 0x7e4b8801e8183 0x106421d84890d21)))) (q (q (q (w 0x35e03a867b0cea 0x64412386e70799 0x7542b0843a81bb 0x100c246811103a6) (w 0x7c04c8009076e 0x197c1d5818d01ba 0x19a419080e701ae 0x19ec33a846f0c5e)) (q (w 0x19f4060864500ea 0x30c04740d78c62 0xb1c15c825d09f2 0x18bc334838501ae) (w 0xcbc193807d0cea 0x1d433d80c10c8a 0x2437a40c18c26 0x2b206bc13905a2))) (q (q (w 0x14402680990202 0x1c07380d701c6 0xf4406e8171007a 0x19d419082630756) (w 0x16b430986310182 0xf601a8371006a 0x1cea023c22f008d 0xda41688009050a)) (q (w 0x2d43be820508a2 0x2d407186310996 0x63406640098996 0x132c1b780090756) (w 0xc8401e836f0b92 0x107c06f4009806a 0xcbc193807d0842 0x5fc04b8788807b))))) (q (q (q (q (w 0x5dc034404d87c6 0x1c0c2818b041a 0x38c04c801e80d3 0x1342c7805100d2) (w 0x19a41c28321007a 0x19ec19783270c5e 0x19d42d6863100ea 0x191430980350012)) (q (w 0xd433e83210176 0xe7a004c0350492 0x2419084d30616 0x2601a8371006a) (w 0x7e1a981eb0149 0x460c480110c61 0x2b4318801b0ac9 0x442c180550162))) (q (q (w 0xe5405f858f0312 0xb0c0f580090d2a 0x6e2d686530cea 0xe5405f80110b1d) (w 0x194c33a80090586 0x4600d880f0b5a 0x135437f80bf0081 0x4400484a50037)) (q (w 0x1c2d686530cea 0x2437f86748023 0xf600486fe806b 0x163c1c18205013d) (w 0x4433e8035017e 0x4600386530b5a 0xd628b88150721 0x1060e981d50a25)))) (q (q (q (w 0x7ac1a980570dfd 0x6c32985ad0012 0x16b432986750012 0x28c106401b800e) (w 0xcfc02e80bd0296 0x163c10283830116 0x16b400d803d017e 0x6e00386750ca6)) (q (w 0x16b432286230021 0x8b40eb40118036 0xbbc179848b05b2 0xf601782548037) (w 0x44026c3470175 0x23c390894e80a3 0x1560c8807d0232 0x15402bc0450121))) (q (q (w 0x16b4008807d070a 0x14c01140118c8a 0x14400886128047 0x191431185ac8023) (w 0x7f2008c01100a2 0x1c42f4051800e 0x15600381dc80a7 0x2792034c0071291)) (q (w 0x1c0a5408b800e 0x5fc20c898e800f 0x2660e9841c812f 0xab204fc4cf0511) (w 0x11c1c7842d102a 0x42051c07d0586 0x10f4303409f813e 0x1e7c211840706b6)))))) (q (q (q (q (q (w 0xb0c23782590f9a 0x18fc321864707aa 0x182a052c63d0c32 0x1d6c05f8589003a) (w 0x2b601486610496 0xf5433680a30c29 0x8c02840a3815a 0x100c2c08189030e)) (q (w 0x36c0d581d1129e 0xfcc20388150a02 0x28c3cf82590f9a 0xf5437f8047017e) (w 0x8e161807d015a 0xd6c203843d0b35 0x1e7c12c87cd0846 0x169403785af08de))) (q (q (w 0xb0c03180230b4e 0x8e0148309014a 0x15430884610039 0x1be01480bf0b1a) (w 0x23bc0e981d50069 0x1d7415e86110e4e 0x199420a867700de 0x8c2d5865d0c56)) (q (w 0xc240148009014a 0x1822011c09f0022 0x10201ac07d0e4e 0x18244a788ef09fe) (w 0xd432683d5008e 0x161c47f818680df 0xd40e8806f058e 0x18ec32586510caa)))) (q (q (q (w 0xc2401480230b46 0x8e04f80110616 0x2fc2c9801d0c2d 0x19e4324824b0dfe) (w 0x2401185b10cae 0x4418583090052 0x16142678054803b 0x8e32186ff017e)) (q (w 0xd6c0e381650839 0x11bc3cf87cd0846 0x190c16180230c8e 0x23a42d0863d0c32) (w 0x1542c040238052 0x188c0114035899e 0x174003406f8612 0xd6404d821307d6))) (q (q (w 0x24141c7857903e6 0x166c0f582c3012e 0x1bc01485a5099e 0x71c35c40078616) (w 0x18c161875303a6 0x11bc21182590b4e 0x1e7c3e6840706b6 0x126a02ec5a50586)) (q (w 0x96440b805d00d6 0x169400385af0f3e 0xb0c031806f0b4e 0xc24011802911d2) (w 0x2fc48b8034800f 0xa432e8049012a 0x108c0ea801a806b 0xd433b846f0372))))) (q (q (q (q (w 0x16ac32e862b082a 0xa41848023000e 0x6e311863a800f 0xc2c18480070b46) (w 0x16c43118648800f 0xc24004801d000e 0x132410c40078022 0x42003c011000e)) (q (w 0x66a00ec007042a 0x8c3244035810e 0x1c40cd84368047 0x8a02ec0490122) (w 0x13240a340238c46 0x8e02e80290046 0x8c2cd80290229 0x1c0088009003a))) (q (q (w 0x8e01a85748013 0x8a014c3430b99 0x4400480070452 0x243bb801a8047) (w 0x760118011003a 0x742d184d308cd 0x1e0088009000e 0xd6c40a82bb04b1)) (q (w 0x460ce80c88013 0x7623787430d2d 0x8e20183ab0109 0x1c9a01ac2b104d5) (w 0xd6c1ae83970132 0x23bc16183d504b2 0x98202ec79f08de 0x205c05987cd0a6e)))) (q (q (q (w 0xb0c1ea825906b6 0x1ba202ec05d0f3e 0xd4c04d406381b6 0xec40a6828080d7) (w 0x6341d580110766 0x1c416f806b0cc2 0x1ba406a8191034e 0x1be16f86c280d7)) (q (w 0x170c30d808d0dfd 0x8ac190806f0cee 0x1c416f876b05f2 0xbe41a9865480df) (w 0xb7c038800700de 0xabc19e82f880df 0x16942d7818d0756 0x1c403582df00de))) (q (q (w 0x1bea035c191034e 0x201416180830f46 0x229c32c865d0cc6 0x1c417e822b000e) (w 0x674055406f85be 0xeac1d8849308ba 0x7ac1a9806f031a 0x1c22f84d500e2)) (q (w 0x1b4325408385be 0x1692041c083010b 0x6440d3808300da 0x1ba041c6e901aa) (w 0x6440d38663115e 0xa4c44880ae80df 0xecc1d882f50466 0xb7c0c683ab0022)))))))) (q (q (q (q (q (q (w 0x21c037864a810f 0x69c03886e901aa 0xfea043c4850322 0x8c47c409783ee) (w 0xaba011c5a50b62 0x1bc04cc18d0756 0xb7c04c406f85be 0x97c4da806f0c96)) (q (w 0x6440d380710af6 0x1ba406a8023010e 0x6f2035c08300d6 0x144c0e684dd007a) (w 0x1ec161869f03ee 0x25a01ec6030322 0x1be34f800f00f6 0x1bc041c06d0cb9))) (q (q (w 0x1b4453406f8c4a 0x6440d4813b00de 0xac401e406f800e 0x189403980790586) (w 0x1c037808307be 0x100c0ab8440807b 0x6341d583b10286 0x19c408b82c30d3e)) (q (w 0x1c4e086790cc6 0x20e017826e80df 0xf6172803d00dd 0xd4402c81890425) (w 0x53405580a700a2 0xb7c00f84d50022 0x9dc0c6800708be 0x212008c0710756)))) (q (q (q (w 0xffc385403d807a 0x2dc20f849680a3 0x13ec201822b0a7a 0x35406d83b10766) (w 0x63400382c30562 0x58202cc5a50756 0x16940e880590022 0x168c2d5800f0b62)) (q (w 0x1ac01e800704ea 0x4400b80068023 0xd6416c812e807b 0x11c04582f1057e) (w 0x4ec015800d054e 0x19341ef86910e6a 0x194431d865707e2 0x441878191007a))) (q (q (w 0x1682006c00708be 0x9d42d1803d8042 0x360038011001a 0x1ec20c873d1079) (w 0xf640ae86030586 0x69c03986e9002a 0x190a008c0070322 0x17bc33b88a9024e)) (q (w 0x1cc008807b107a 0x1a4437481a7002a 0xf640ae86250c06 0xd2008c0070322) (w 0x180c02e82c300f6 0x1c0c883d902ba 0xeec12d8814806b 0x7cc36d86870f6a))))) (q (q (q (q (w 0x13542c681890426 0x25ec0478485017e 0x574301845f0a2e 0xf64312801103a2) (w 0x1a2c00381910352 0x189400882e5006a 0x20f202cc00707b2 0x16403c80730d16)) (q (w 0xf640ae86250c06 0x16600880070322 0x19dc01288a9024d 0xd402c811f0bde) (w 0x440c8815d05ca 0x5c00383d90c4a 0x10bc2aa4011800e 0xf6430183530f46))) (q (q (w 0x69c03986910c92 0xbb201ac0070322 0x10144f083250166 0xd433f87bf02ca) (w 0x3c1618603107a 0x6440d3807307b2 0x1cb44724035800e 0x16600383d902be)) (q (w 0xf6437489ab0069 0xd602c82c3000e 0xb0c01a82b1090d 0x18940c880110cf2) (w 0x2712008c00707b2 0x54039883d027a 0x1c0c886e9034e 0x57401240358c06)))) (q (q (q (w 0x10644c9819107b2 0xa64044405d800e 0x30c298848910c6 0x174237879f068a) (w 0x14dc01a8603011e 0x264c28b84f70a26 0x6441ec815d0832 0x180c2898365000e)) (q (w 0xf644ff819102ba 0x17600384191326 0x174035c1371329 0x10640ae8993006a) (w 0x4432886570c9a 0x1c00683d90322 0x26004879e8023 0x13fc007826b00c5))) (q (q (w 0x264c161873d0a26 0x145c28c80090b4e 0x106402c873d1326 0x169c2d185b10586) (w 0x341ec80110b56 0xa3a004c0070c06 0x1c43c81a7032a 0x460c0821a801b)) (q (w 0x73448d861b017e 0x276c2a3800d00e6 0x13843a1851b0c5a 0x21e428985170a32) (w 0xc4c16e400d800e 0x36c27d8221089e 0x69c00a8073006b 0x11dc0c9868f034a)))))) (q (q (q (w 0x186a00ac2c3001a 0x11bc180803711d6 0x2dc1ad835d088e 0x5421082070552) (w 0x56161800710f2 0x97404689530dfd 0x7e4122862d04aa 0x136c272852d0a7e)) (q (w 0xd4c3d140598586 0x1c00b861500c7 0x16401b809300df 0x6b422380790eb2) (w 0x107c4d58521034a 0x5408f811d0e7a 0x5600382c310f2 0x36c122853d09f5))) (w 0x1bfc07f803f12a6 0x1661618879012a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,9150539885809857118233),(3,983093),(4,1144037454345838632),(5,2089081),(6,11601929382714764399414659432929632387824324247577),(7,4169432588349610565637),(8,4549765822635878033293145799941219669518909456),(9,153825244228801788997852822837379920445449),(10,172882219891470141722534829654663986741273),(11,954829647966019624),(13,8265096160922996908057),(14,2576175538829649066669577385394220),(15,2072789),(16,7821964479988876615733),(17,76772840640591161867960344),(18,37480611379036149355233300),(19,572019281592967209),(20,1013431426824708302),(21,30830744594392693826854916),(22,39034340671495),(24,56824199503846232310808639),(25,508963937195270151),(26,166074744681965957508679571856118658514948),(29,508963937061052421),(30,7821964479988876353560),(32,14610384314609596538926),(33,436871705521192977),(35,468421095859625989),(37,307043285808356586169775333381),(38,1843413),(39,1153060607929073872),(40,2150187975286545047490791112769542),(41,104466222629009),(42,2097297),(43,1677885457),(44,6227626733911688745474186663098145611776318563941929634136070),(45,38387970060748993486766124),(46,2576145826152975321226089767206937),(47,10662695505647880470594),(48,3691298835),(49,76472416872019039495594005),(50,140203236532264),(51,139103322144852),(52,1139531663681945745),(53,508967238012215341),(54,15503892520),(55,20605143545449523933976238595732873237),(58,2072801),(61,69822948237365),(63,9335043409776039043125),(64,3099161102320341663748),(65,97926828689876104450727940),(69,14899937412),(78,4612235519711314026504),(80,1139534965639962677),(84,8117508758017712226437),(89,2150190460838805019495259122638869),(91,544997684701659233),(92,123710025203925),(98,172881056005563541084852520398541734068228),(99,2576128490155799620174094440783916),(101,26643054691),(103,1044962122311278799),(104,549493036313665555),(105,972894630654484501),(108,238718270792998917),(109,1315075283132653572),(117,11074052148),(123,1139534415010627600),(126,10847144912743133675526),(127,2515281263460686172177734709035040),(129,20771662150581448055358514477337526316),(144,572024226576769071),(151,2576145826152643252826559937437740),(153,508963937799446535),(160,309517048569435384261571321881),(164,4686036006805034360880),(169,4686031507602916499503),(170,1134975281522991157),(174,4685941425712012869679),(176,30240126828564),(177,20771337580030681127386425495774412844),(178,68725651234869),(179,8302007727800557142149),(183,118781573940566444449562664),(186,122106193817080500637327413),(193,309517048384945420577664040964),(198,15638257704),(199,1745045),(219,103365100077108),(229,68727060734029),(230,1787965337627672585),(239,29016654789597514235428868),(240,1548340),(259,4685981958661032509487),(264,4685981958661636489263),(270,69825968529475),(274,3556974597),(275,8707908162154976944153),(292,2089185),(294,1144030862040801288),(296,69826370838587),(297,38387970114800438842490927),(309,4575269945379467411500),(312,123709958037575),(314,8121032728),(316,572025875709927444),(325,2535563671553217339956758638018564),(333,69827377635407),(337,215510721765392),(339,37936842579973),(340,4686022496006152257583),(341,309519165813135866826718683156),(344,508963937866719277),(354,163426221249918931394223087622),(357,68723436593172),(369,2576175538828173128982547298197510),(381,38387859393793699971702821),(390,1040455223477944527),(408,262472305979671137239970709570),(411,15101239444),(412,314473948358581881094189711426),(420,990909028627521649),(437,1013430327178862800),(441,1013428677710069781),(465,309517048384945417828616519684),(468,5704802357),(507,66527634972742),(510,468430992672546863),(535,2147688455),(537,1220660),(539,132),(556,66528037117969),(564,21103644531930654356122563617545666566),(568,68725852823612),(579,4649056921674104324140),(586,1134986279256858657),(587,12027745566500336549956),(589,14647097636781151133702),(619,571987392802971689),(625,1823994134176776196),(635,3318049),(638,3219749),(639,3252517),(641,3350821),(643,57180980633668),(644,3252519),(645,252559716987521837668862312452),(649,1783483730447679532),(651,1819512527466643500),(664,4612235519711716900941),(668,3318085),(670,3187015),(672,3252551),(674,29140346839060),(692,37480722203628425615786028),(714,1787975236655292420),(724,69827377619015),(742,14631420108),(759,572025875844210733),(769,67),(781,508963939007627272),(785,46732801286169),(786,7181500513),(790,69825498669118),(794,2150098843603716459575852614696964),(796,62129588469808),(833,46732801212441),(835,69827377741886),(844,262472306053435592238002880532),(847,4161200181),(848,468430990793498671),(860,262470492037476332793191841836),(869,572019281996005438),(873,127558517137613),(879,9664012297),(880,307041169782294350802862006338),(884,32989040255012),(889,62128917299292),(893,62128917299232),(895,62128917282848),(899,508960088904769561),(901,3691421734),(911,544979540074897433),(915,32989040254996),(926,508967238012370989),(929,3910993502292410744876),(940,563017031214342189),(948,2751668244),(952,508963937195335697),(957,123709756735686),(964,69827377872990),(967,69825297080375),(975,572025879736934494),(983,139103322153108),(986,69827377872958),(996,62129588469840),(997,2751725593),(999,16912310332),(1007,69827176046639),(1022,120960574849172),(1025,22542136057876),(1034,122408425186410819356295234),(1073,508963937061117969),(1080,382836208453361669),(1081,549493036112338997),(1084,66528037576771),(1086,8120721449),(1089,572025879736934462),(1103,238713322386694149),(1123,123709823819984),(1152,3837206520499544596488),(1155,15101239504),(1158,68725584339012),(1163,56628540252201),(1165,468427692728123400),(1168,222657547345936),(1169,32040076255883895471611920),(1170,32040076422541273222185026),(1182,9298172442926566744188),(1190,572024230469156911),(1192,12616982577),(1202,1677885447),(1204,2535563671855448907461402672087084),(1225,69826370822199),(1228,8121032758),(1231,2150098843603716500109898662748181),(1253,954821948431605768),(1277,1013431976446304464),(1279,495453140528062471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x6601f80190c35 0x147c05f8011092d 0x140c27f80590a7a 0xd406d800309f6) (w 0x1084161801705ca 0x1c0d48019083e 0xdc01682548007 0x70c31680028023)) (q (w 0xac413584770382 0xe21082c3002a 0x15043168103092d 0x11bc0e980410e86) (w 0x21e4210841f0006 0x1c16180150562 0x13ec29e84968007 0x642b480db04fa))) (q (q (w 0xd6c1ae84470352 0x21e413582070552 0x94405b82c30562 0xaa43a14017800e) (w 0x5c00cc46f0f6a 0x54158800304a2 0x147c0c040038586 0x9fc02281cd0882)) (q (w 0x21e437f80ff1236 0xb0c158806f0586 0xc039807d000e 0x5e20f8421002a) (w 0x734316809d0d71 0x11bc0e980410e86 0x21e4210841f002e 0x1c16180150562)))) (q (q (q (w 0x125a001c00300e6 0xd7440a853d04fa 0x76410385250a52 0xb0c158887904d6) (w 0x2dc1288019000e 0xb0c00a82b10006 0x18940048611000e 0xe00380091332)) (q (w 0xe00180090c2d 0x56121803704a9 0x1cf410882c50019 0xf6416180150832) (w 0x74135400d800e 0x84439e800d04a2 0x1c1ec82c30832 0xf6410e86250c22))) (q (q (w 0x240018617000e 0x242cd80090c12 0x26018869e8007 0x3600383e50586) (w 0x9403e80630b09 0xb0c0f5800d0f1e 0x18943e580bf004e 0x1fa006c00707ca)) (q (w 0x1c403180690402 0x1bcc3c78321004a 0xb0c00681eb0012 0xf9431287cb004e) (w 0x15424a4009800e 0x1f2c22f800909aa 0x502004c0070006 0x188c2ca400d80f6))))) (q (q (q (q (w 0x11bc04e800d0082 0x186c312800f0012 0xc013804907ca 0xd4c1a44009800e) (w 0x11642c081eb002b 0x16003845f000a 0x135402a84590b01 0xc22f8009000a)) (q (w 0x1f43704005800e 0x200c37d86ff1236 0x1c1c024887d07ca 0x18c0484009800e) (w 0x5e024800707ca 0x5c00380210c91 0xb0c312867f0012 0x164a004c00707ca))) (q (q (w 0x121426a805508b2 0x1c001845f0012 0x843214005800a 0x19dc1f2801f000e) (w 0x267c0214009800e 0x3402a81d30b1a 0x121426a86110bde 0x117c00286790012)) (q (w 0xc1f2862510fa 0xd242c34005800e 0x1c328845906a6 0xc32a801b03d6) (w 0x11642c34009800a 0x36328800700aa 0x14e42718083021d 0x59424785170346)))) (q (q (q (w 0x5e003887d07ca 0x660bd89011299 0x1d6403e82cb1245 0xf94024846f0032) (w 0xa6c38f401b800e 0x5c18880b30662 0x227c401807d00e6 0x11bc003804910fa)) (q (w 0x121426a800c803b 0xc22f80050012 0xf40034005800e 0x116400a85788013) (w 0xf94004872703a2 0x362cd85af000e 0x1ba40f981d100a5 0x184096810b0376))) (q (q (w 0xe436f808100d2 0xd4c3fe822b0c36 0x24172800d00e2 0x166c00781910b5e) (w 0xc2d1800707ca 0x15e2004c0050b56 0x1542d5800708b2 0x117c004848509aa)) (q (w 0xe00280070006 0x1616580d302c9 0xe003800b0005 0xc34463836b0051) (w 0xb7c18380750cc2 0xc1c1b9808e8013 0x1b4330400d85be 0x19a007c00300ea)))))) (q (q (q (q (q (w 0xf7c033804b0056 0x5543234015800e 0x173200ac003002a 0x63405086d3019e) (w 0xdb4027401f8756 0x89c050840f0b9a 0x182c1d5818d003e 0x5430a806709a2)) (q (w 0x19b2007c00f0006 0x1d4001401580ea 0x1c7c11e877a803f 0xc1c00482b5127a) (w 0x2600384590b22 0x3c00486230c8d 0x2600f8003002a 0x10bc09082e300a1))) (q (q (w 0x27ea007c46f0eb2 0xaa43c482b506b2 0x2a200ac46f0842 0x22c0c7801f82ce) (w 0xc341a38371120e 0x259402840218cc6 0x11bc09085ef0596 0xbc0198920804b)) (q (w 0x1c2c0dd850b02ea 0x484012807900e6 0x1c0c883df08de 0xc1c1c28021004b) (w 0x9c43b8402185be 0x13dc34380c306b2 0xf7c1c285170e86 0x5bc43182a2804f)))) (q (q (q (w 0x5401380050456 0x1c1ef846f0eb2 0xc1c1c2800d0042 0x180c00680210c2e) (w 0x3c3418606800b 0x360048003000a 0x34007c3a90c31 0x360018009000a)) (q (w 0x25401f802b0c2d 0x14006864900fa 0xa2a006c0030012 0xaa400885a912d2) (w 0xf7c1638771008e 0x1f4165846f0eb2 0x1a643c44011800e 0x5bc3ef84210292))) (q (q (w 0x72c00880c309e6 0x11bc3ac83df00fa 0x3c0128607000e 0xc1c2800d000a) (w 0xae402f40158012 0xec023890d0186 0x72c30b802b054e 0xe1400680150c92)) (q (w 0x24002800f07be 0x11a2002c0070006 0x1c2c0dd83a301e6 0x64406c809100e6) (w 0x3e0268002801b 0x1c43e80110035 0xc1c286070023 0x1c43e8049001a))))) (q (q (q (q (w 0x243e5800f049a 0x2542002c0050092 0x1f3c31c87b503a2 0x121400283f50ce2) (w 0x1600383df0012 0xae415f83390d95 0xf7c108815304a6 0x3603386468013)) (q (w 0x1c2a282fb0359 0xd1c05c89fa801f 0x1c1ef873d056a 0x12ba00ac3070832) (w 0x69c22381930e86 0x2420c805d00b6 0x1852004c007070a 0xe1402e800d0f5e))) (q (q (w 0x26004807100fa 0x3c03e80f70c8d 0x1cf40358015058e 0x106400383df0012) (w 0x1c1ef821d0006 0x1d433f4009800a 0x1a82004c0030012 0x1743a18211049e)) (q (w 0x220c1ef82cb012a 0x36003846f0eb2 0x2cc14d801304a9 0x11bc298879f124a) (w 0x1f400383df0832 0x93c049400f80e6 0x74c3a182110d42 0x3402e800f08e2)))) (q (q (q (w 0x1d643cf888307be 0x36a006c00708de 0x6a427984fd044a 0xff4163844b0186) (w 0x220c02e87430422 0xf7c006846f0eb2 0x77a009c0070596 0x84435082c70486)) (q (w 0x3c23881d30e86 0x174009807900e6 0x1e7c2378759001a 0x1c1ef821d1106) (w 0x1f419b8648801b 0x754243401380e2 0x4c30b81910e4e 0xe14004800d0027))) (q (q (w 0x1d0a006c0050006 0xc4400b40158596 0x5403c8073001e 0x64298801d0022) (w 0x245c23784190eb2 0x21f41ef88830f3e 0x2400980070092 0x140018385001a)) (q (w 0x93c48389ca8013 0x243e483f7056a 0x1c1ef8003000a 0x19da002c0030492) (w 0x26002800300ea 0x19944b2812100a1 0xb2c003800b0cf2 0x19e430885ef08de))))))) (q (q (q (q (w 0x22a006c0070016 0xd1c483830d003e 0x1f4321830705be 0x19741b8800d00e2) (w 0x2600280030012 0x1c403e83370c85 0xc0048769001b 0x15c0614009800a)) (q (w 0x57428b808f09ee 0xf6433283850322 0x1d433b82790596 0x1844003800b0cf2) (w 0x240028003001a 0x2603a85ae800b 0x6440c1800101f9 0x169c39380410a12))) (q (q (w 0x242378121000a 0x142cd80050006 0x403285b08003 0x600280030b4a) (w 0x2c37480d50045 0x141c097400d800e 0x72c16c82e90d72 0x13406585a110e6)) (q (w 0x167400681d30082 0x1d6400085a704ea 0x11bc2d5859b0242 0x24003800b0b62) (w 0xa000c003000a 0x1c9a004c0050012 0x168424d86990556 0x264c4ff8513009a)))) (q (q (q (w 0xc1c2819102ba 0x11bc3ac879f0a62 0x106413a85a70b3a 0x16ac003800b0b62) (w 0x24006c59b000a 0x31a000c001000a 0x3140dd82d90266 0x10406580d1089e)) (q (w 0x167439381610596 0x135c0c8846f0eb2 0x58a007c8710396 0xe4099810f0346) (w 0x5d40fa84e30c6a 0x21c400780770d3e 0x135c02685a10396 0x169c13a859d0006))) (q (q (w 0x2c2d8846f0eb2 0x16ac00380010012 0x6002859b000a 0x2400080050019) (w 0xe21981b68003 0x1600080eb086d 0x1400081e10005 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h58 h59 h64 h75 h78 h79 h92 h96 h100 h107 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u79 (R u75 Z545 75) 79) 107)
  have u73 := (R u107 (R u79 (R u75 Z551 75) 79) 107)
  have u67 := (R u107 (R u79 (R u75 Z556 75) 79) 107)
  have u91 := (R u107 (R u79 (R u75 Z557 75) 79) 107)
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2563881 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 (R u79 Z1587 79) 96),(R u101 (R u85 Z2746 85) 101),Z4049⟩,⟨(R Z481 u14 14),(R u101 Z1932 101),(R u121 Z3144 121),(R Z481 u14 14)⟩,⟨Z969,(R u107 (R u75 Z2203 75) 107),Z3495,Z969⟩,⟨(R Z1203 u32 32),(R u107 (R u79 Z2426 79) 107),(R Z3902 u91 91),(R Z1203 u32 32)⟩⟩,⟨⟨(R u65 Z67 65),(R u37 (R u1 Z1678 1) 37),Z2815,Z4089⟩,⟨(R u78 Z706 78),(R u37 Z1972 37),(R Z3209 u122 122),(R u78 Z706 78)⟩,⟨(R u21 Z1050 21),Z2329,Z3550,(R u21 Z1050 21)⟩,⟨Z1294,(R Z2485 u80 80),(R Z3929 u76 76),Z1294⟩⟩,⟨⟨(R u36 Z157 36),(R u36 Z1772 36),(R (R Z2885 u64 64) u184 184),Z4119⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2025,Z3291,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1103 85),(R u78 Z2365 78),Z3645,(R u85 Z1103 85)⟩,⟨(R u21 Z1449 21),(R (R Z2618 u59 59) u179 179),Z4000,(R u21 Z1449 21)⟩⟩,⟨⟨Z353,(R u101 Z1890 101),Z3095,Z4152⟩,⟨(R u114 Z922 114),(R u121 Z2096 121),Z3323,(R u114 Z922 114)⟩,⟨(R u21 Z1143 21),(R Z2406 u15 15),Z3765,(R u21 Z1143 21)⟩,⟨(R u96 Z1537 96),Z2665,Z4029,(R u96 Z1537 96)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u79 Z1599 79),Z2769,(R Z4056 u91 91)⟩,⟨(R u78 Z504 78),(R u101 Z1936 101),Z3178,(R u78 Z504 78)⟩,⟨Z990,(R u107 Z2252 107),Z3501,Z990⟩,⟨Z1220,Z2439,Z3911,Z1220⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1704 65) 101),Z2849,Z4094⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1988 101),Z3227,(R (R u78 Z719 78) u80 80)⟩,⟨(R u85 Z1062 85),Z2340,Z3603,(R u85 Z1062 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2511 u50 50),(R Z3935 u76 76),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1814 u67 67) u100 100),(R u57 Z2926 57),Z4123⟩,⟨(R u21 (R u1 Z847 1) 21),Z2031,(R u96 Z3297 96),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1108 85),Z2369,Z3665,(R u85 Z1108 85)⟩,⟨(R u85 Z1475 85),(R Z2641 u123 123),(R Z4010 u120 120),(R u85 Z1475 85)⟩⟩,⟨⟨(R Z403 u80 80),(R u101 Z1895 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4156⟩,⟨Z926,Z2126,Z3352,Z926⟩,⟨(R u85 Z1157 85),Z2411,Z3816,(R u85 Z1157 85)⟩,⟨(R u96 Z1541 96),(R u114 Z2677 114),Z4033,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u114 Z2797 114),(R (R Z4061 u91 91) u120 120)⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),(R u101 Z1940 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z2278 37),Z3519,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1239 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3916,(R u57 Z1239 57)⟩⟩,⟨⟨Z141,(R Z1737 u50 50),(R Z2856 u120 120),Z4098⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z2000 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1069 85),(R Z2351 u14 14),Z3613,(R u85 Z1069 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R u114 Z2589 114) u122 122),(R Z3939 u76 76),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2939 121),(R Z4137 u120 120)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2060 u100 100) u120 120),(R u96 Z3306 96),(R u85 (R u65 Z873 65) 85)⟩,⟨Z1128,(R u78 Z2373 78),Z3697,Z1128⟩,⟨Z1500,Z2647,Z4017,Z1500⟩⟩,⟨⟨Z459,(R u101 (R Z1904 u69 69) 101),(R u57 Z3111 57),Z4160⟩,⟨Z941,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3469,Z941⟩,⟨(R u85 Z1168 85),(R u107 (R u79 Z2415 79) 107),Z3823,(R u85 Z1168 85)⟩,⟨(R u78 Z1546 78),Z2700,Z4039,(R u78 Z1546 78)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1659,Z2811,Z4081⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1960 37),Z3200,(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1037 u92 92),(R Z2299 u173 173),Z3525,(R Z1037 u92 92)⟩,⟨(R u57 Z1251 57),Z2475,(R Z3923 u76 76),(R u57 Z1251 57)⟩⟩,⟨⟨(R u36 Z151 36),(R u114 Z1758 114),Z2875,Z4102⟩,⟨(R u79 Z764 79),(R u36 Z2017 36),(R Z3259 u123 123),(R u79 Z764 79)⟩,⟨(R u21 Z1080 21),Z2358,Z3639,(R u21 Z1080 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2594,(R Z3986 u91 91),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1875 37),(R u121 Z2943 121),Z4148⟩,⟨Z897,(R u57 Z2070 57),Z3318,Z897⟩,⟨(R u21 Z1133 21),Z2382,Z3752,(R u21 Z1133 21)⟩,⟨(R (R Z1524 u14 14) u32 32),(R u36 Z2655 36),Z4023,(R (R Z1524 u14 14) u32 32)⟩⟩,⟨⟨Z473,(R u37 Z1908 37),(R u121 Z3132 121),(R Z4164 u120 120)⟩,⟨Z954,(R Z2166 u122 122),Z3475,Z954⟩,⟨Z1182,(R u107 Z2420 107),(R Z3895 u76 76),Z1182⟩,⟨(R (R Z1574 u15 15) u32 32),(R u37 (R u21 Z2720 21) 37),Z4045,(R (R Z1574 u15 15) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u96 Z1588 96),Z2753,(R Z4051 u91 91)⟩,⟨(R Z484 u14 14),(R u101 Z1933 101),Z3155,(R Z484 u14 14)⟩,⟨(R (R Z983 u67 67) u91 91),(R u107 (R u75 Z2205 75) 107),Z3496,(R (R Z983 u67 67) u91 91)⟩,⟨(R u96 Z1213 96),(R u107 (R u79 Z2427 79) 107),Z3905,(R u96 Z1213 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u101 (R u65 Z1692 65) 101),Z2823,Z4090⟩,⟨(R u78 Z707 78),(R u101 Z1985 101),(R Z3210 u122 122),(R u78 Z707 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2330,Z3551,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1305,(R Z2486 u80 80),(R Z3931 u76 76),Z1305⟩⟩,⟨⟨Z158,(R u36 Z1775 36),(R u57 Z2923 57),(R Z4120 u120 120)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u36 Z2028 36),Z3293,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1104 85),Z2366,Z3651,(R u85 Z1104 85)⟩,⟨(R u21 Z1452 21),(R (R Z2619 u59 59) u179 179),Z4004,(R u21 Z1452 21)⟩⟩,⟨⟨Z370,(R u101 Z1891 101),(R (R Z3099 u122 122) u123 123),Z4153⟩,⟨Z923,(R u121 (R u107 Z2102 107) 121),Z3325,Z923⟩,⟨(R u21 Z1144 21),(R (R Z2407 u15 15) u43 43),Z3769,(R u21 Z1144 21)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R u36 Z2666 36),(R Z4030 u120 120),(R u96 (R u78 Z1538 78) 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u96 Z1634 96),(R Z2776 u50 50),(R Z4058 u91 91)⟩,⟨(R (R Z509 u73 73) u76 76),(R u101 Z1937 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z509 u73 73) u76 76)⟩,⟨Z992,(R u107 Z2255 107),Z3505,Z992⟩,⟨(R u96 Z1222 96),Z2444,Z3913,(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z91 1),Z1712,Z2850,(R Z4095 u120 120)⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1996 101),Z3231,(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 Z1065 85),Z2341,Z3604,(R u85 Z1065 85)⟩,⟨(R (R Z1313 u58 58) u154 154),(R u121 (R u114 Z2516 114) 121),(R (R Z3936 u76 76) u120 120),(R (R Z1313 u58 58) u154 154)⟩⟩,⟨⟨Z162,(R u36 Z1819 36),(R u57 Z2927 57),Z4134⟩,⟨(R u21 (R u1 Z849 1) 21),Z2046,(R u96 Z3300 96),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1109 85),(R u78 Z2370 78),Z3666,(R u85 Z1109 85)⟩,⟨(R u85 Z1490 85),(R Z2642 u123 123),Z4012,(R u85 Z1490 85)⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1896 101),(R (R Z3103 u92 92) u123 123),Z4157⟩,⟨(R u114 Z929 114),Z2135,Z3412,(R u114 Z929 114)⟩,⟨(R u85 Z1158 85),(R u79 Z2412 79),Z3817,(R u85 Z1158 85)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z2682,(R Z4034 u91 91),(R u96 (R u78 Z1542 78) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 (R Z1656 u80 80) 96),(R u114 Z2798 114),(R Z4062 u91 91)⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),(R u101 Z1941 101),Z3186,(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z2281 37),Z3521,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3917,(R u57 Z1242 57)⟩⟩,⟨⟨(R u36 Z148 36),(R u114 Z1755 114),Z2862,Z4099⟩,⟨(R u79 (R u75 Z761 75) 79),Z2009,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 (R u75 Z761 75) 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2353 u14 14),Z3632,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R u114 Z2591 114) u122 122),Z3982,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2940 121),Z4138⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2062 u100 100) u120 120),(R u96 Z3309 96),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1129,(R u78 Z2374 78),Z3703,Z1129⟩,⟨Z1507,Z2652,(R Z4018 u91 91),Z1507⟩⟩,⟨⟨Z462,Z1905,(R u57 Z3112 57),Z4161⟩,⟨Z944,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3470,Z944⟩,⟨(R u85 Z1170 85),Z2416,Z3854,(R u85 Z1170 85)⟩,⟨Z1553,(R u37 (R u21 Z2710 21) 37),Z4041,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 (R u1 Z1666 1) 37),Z2812,Z4082⟩,⟨(R u78 Z654 78),(R u37 Z1961 37),(R Z3205 u122 122),(R u78 Z654 78)⟩,⟨(R Z1041 u92 92),(R u101 Z2304 101),Z3545,(R Z1041 u92 92)⟩,⟨(R u121 Z1268 121),Z2478,(R (R Z3924 u76 76) u91 91),(R u121 Z1268 121)⟩⟩,⟨⟨(R u36 Z154 36),(R Z1760 u100 100),(R (R Z2880 u64 64) u184 184),Z4115⟩,⟨(R u79 Z766 79),Z2019,(R Z3260 u123 123),(R u79 Z766 79)⟩,⟨(R u21 Z1081 21),(R u78 Z2359 78),Z3641,(R u21 Z1081 21)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),Z2613,Z3991,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1879 37),(R u121 Z2944 121),Z4149⟩,⟨(R Z906 u50 50),(R u57 Z2074 57),Z3319,(R Z906 u50 50)⟩,⟨(R u21 Z1140 21),Z2385,Z3754,(R u21 Z1140 21)⟩,⟨(R u96 Z1527 96),Z2656,Z4025,(R u96 Z1527 96)⟩⟩,⟨⟨Z474,(R u37 Z1910 37),(R u121 Z3137 121),Z4165⟩,⟨Z956,(R Z2167 u122 122),Z3488,Z956⟩,⟨Z1189,(R u107 (R u79 Z2421 79) 107),Z3899,Z1189⟩,⟨(R (R Z1577 u15 15) u32 32),(R u101 (R u85 Z2736 85) 101),(R Z4046 u120 120),(R (R Z1577 u15 15) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 (R u79 Z1589 79) 96),Z2767,(R Z4052 u91 91)⟩,⟨(R u78 Z502 78),(R u101 Z1934 101),Z3158,(R u78 Z502 78)⟩,⟨(R (R Z988 u67 67) u91 91),(R (R u107 Z2217 107) u123 123),Z3498,(R (R Z988 u67 67) u91 91)⟩,⟨(R u96 Z1216 96),Z2435,Z3907,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1698 65) 101),Z2824,Z4092⟩,⟨(R u78 Z715 78),(R u101 Z1986 101),Z3211,(R u78 Z715 78)⟩,⟨(R u85 Z1060 85),Z2332,Z3598,(R u85 Z1060 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2487 u80 80),(R Z3933 u76 76),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1791 u43 43),(R u57 Z2924 57),Z4121⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z2029 36),(R u96 Z3294 96),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1106 85),Z2367,Z3661,(R u85 Z1106 85)⟩,⟨(R u21 Z1455 21),Z2626,Z4007,(R u21 Z1455 21)⟩⟩,⟨⟨(R Z400 u80 80),(R u101 Z1892 101),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z4154 u120 120)⟩,⟨(R u114 Z924 114),Z2117,Z3327,(R u114 Z924 114)⟩,⟨(R Z1154 u151 151),(R (R Z2408 u15 15) u43 43),Z3774,(R Z1154 u151 151)⟩,⟨(R u96 Z1539 96),(R u36 Z2667 36),Z4031,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨Z35,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2778 u50 50),(R Z4059 u91 91)⟩,⟨Z576,(R u101 Z1938 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z576⟩,⟨Z995,Z2261,Z3506,Z995⟩,⟨(R u96 Z1225 96),Z2450,(R Z3914 u120 120),(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z1723 36),Z2852,(R Z4096 u120 120)⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1997 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R u78 Z721 78) u80 80)⟩,⟨(R u85 Z1066 85),Z2343,Z3608,(R u85 Z1066 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u114 Z2583 114),(R Z3937 u76 76),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z179,(R u36 Z1822 36),(R u57 Z2928 57),Z4135⟩,⟨(R u85 (R u65 Z862 65) 85),Z2052,Z3302,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),(R u78 Z2371 78),Z3668,(R u85 Z1111 85)⟩,⟨(R u85 Z1493 85),(R Z2644 u123 123),Z4014,(R u85 Z1493 85)⟩⟩,⟨⟨(R Z405 u80 80),(R u101 Z1898 101),Z3105,Z4158⟩,⟨Z930,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3413,Z930⟩,⟨(R u85 Z1159 85),(R u107 Z2413 107),Z3818,(R u85 Z1159 85)⟩,⟨(R u78 Z1543 78),(R u114 Z2688 114),Z4036,(R u78 Z1543 78)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2803 u120 120),(R Z4063 u91 91)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1958,Z3187,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1022,(R u37 Z2287 37),Z3522,Z1022⟩,⟨(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3921 u76 76),(R u57 Z1245 57)⟩⟩,⟨⟨Z149,Z1756,Z2863,Z4100⟩,⟨(R u79 (R u75 Z762 75) 79),Z2011,Z3239,(R u79 (R u75 Z762 75) 79)⟩,⟨(R u21 Z1077 21),(R Z2354 u14 14),Z3633,(R u21 Z1077 21)⟩,⟨(R Z1339 u122 122),(R (R u114 Z2592 114) u122 122),Z3984,(R Z1339 u122 122)⟩⟩,⟨⟨(R u78 Z288 78),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2941 121),Z4139⟩,⟨Z883,(R (R Z2063 u100 100) u120 120),(R Z3311 u120 120),Z883⟩,⟨(R u21 Z1130 21),(R u78 Z2375 78),Z3742,(R u21 Z1130 21)⟩,⟨Z1518,(R u36 Z2653 36),Z4020,Z1518⟩⟩,⟨⟨Z463,(R u37 Z1906 37),(R u57 Z3117 57),(R Z4162 u120 120)⟩,⟨Z945,Z2154,Z3471,Z945⟩,⟨(R u85 Z1171 85),(R u79 Z2417 79),Z3866,(R u85 Z1171 85)⟩,⟨Z1566,(R u37 (R u21 Z2716 21) 37),Z4043,Z1566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1672 1) 37),Z2813,Z4085⟩,⟨(R u78 Z703 78),(R u37 Z1969 37),(R Z3206 u122 122),(R u78 Z703 78)⟩,⟨(R u21 Z1044 21),(R u101 Z2311 101),Z3546,(R u21 Z1044 21)⟩,⟨(R (R Z1282 u73 73) u91 91),(R Z2483 u80 80),(R Z3926 u76 76),(R (R Z1282 u73 73) u91 91)⟩⟩,⟨⟨Z155,Z1765,(R (R Z2881 u64 64) u184 184),Z4117⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z2022 36),(R Z3262 u123 123),(R (R u79 Z774 79) u80 80)⟩,⟨(R u21 Z1083 21),Z2361,Z3642,(R u21 Z1083 21)⟩,⟨(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R (R Z2615 u59 59) u179 179),Z3992,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 (R Z1888 u5 5) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4150 u120 120)⟩,⟨(R Z908 u50 50),(R Z2086 u43 43),Z3321,(R Z908 u50 50)⟩,⟨(R u21 Z1141 21),Z2390,Z3756,(R u21 Z1141 21)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R u36 Z2657 36),Z4027,(R u96 (R u78 Z1529 78) 96)⟩⟩,⟨⟨Z475,(R u37 Z1911 37),(R u121 Z3138 121),Z4166⟩,⟨Z959,(R Z2168 u122 122),Z3489,Z959⟩,⟨Z1195,(R u79 Z2424 79),Z3900,Z1195⟩,⟨(R u96 (R u79 Z1582 79) 96),(R u101 (R u85 Z2742 85) 101),Z4047,(R u96 (R u79 Z1582 79) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u79 Z1595 79),Z2768,(R Z4054 u91 91)⟩,⟨(R u78 Z503 78),(R u101 Z1935 101),Z3167,(R u78 Z503 78)⟩,⟨Z989,(R u107 Z2250 107),Z3500,Z989⟩,⟨(R u96 Z1219 96),Z2437,Z3909,(R u96 Z1219 96)⟩⟩,⟨⟨(R u65 Z70 65),(R u101 (R u65 Z1703 65) 101),Z2832,Z4093⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1987 101),Z3225,(R (R u78 Z718 78) u80 80)⟩,⟨(R u85 Z1061 85),Z2335,Z3601,(R u85 Z1061 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2488,(R Z3934 u76 76),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z160 36),(R u107 Z1808 107),(R u57 Z2925 57),Z4122⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z2030 36),Z3296,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1107 85),(R u78 Z2368 78),Z3663,(R u85 Z1107 85)⟩,⟨(R u21 Z1456 21),Z2630,Z4008,(R u21 Z1456 21)⟩⟩,⟨⟨(R Z401 u80 80),(R u101 Z1894 101),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z4155 u120 120)⟩,⟨(R u114 Z925 114),Z2122,Z3328,(R u114 Z925 114)⟩,⟨(R u85 Z1156 85),(R u107 Z2409 107),Z3810,(R u85 Z1156 85)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R u114 Z2675 114),Z4032,(R u96 (R u78 Z1540 78) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 (R Z1654 u92 92) 96),(R u114 Z2796 114),(R Z4060 u91 91)⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),(R u101 Z1939 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2275 u76 76) u100 100),Z3517,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1235,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3915,Z1235⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z1727 36),(R Z2855 u120 120),Z4097⟩,⟨(R u78 Z722 78),(R u101 Z1998 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u78 Z722 78)⟩,⟨(R u85 Z1068 85),Z2346,Z3610,(R u85 Z1068 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R u114 Z2588 114) u122 122),(R Z3938 u76 76),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u100 100),(R u36 Z1825 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4136⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2058 u100 100) u120 120),(R u96 Z3303 96),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),Z2372,Z3670,(R u85 Z1112 85)⟩,⟨Z1496,(R Z2646 u123 123),Z4016,Z1496⟩⟩,⟨⟨(R u1 Z415 1),(R u101 Z1901 101),(R u57 Z3106 57),Z4159⟩,⟨Z936,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3417,Z936⟩,⟨(R u85 Z1166 85),(R u107 Z2414 107),Z3822,(R u85 Z1166 85)⟩,⟨(R u78 Z1545 78),(R (R Z2698 u100 100) u120 120),Z4037,(R u78 Z1545 78)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2806,(R Z4064 u91 91)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1959 37),Z3198,(R u79 (R u78 Z647 78) 79)⟩,⟨Z1028,(R u37 Z2290 37),Z3524,Z1028⟩,⟨(R u57 Z1248 57),Z2472,(R Z3922 u76 76),(R u57 Z1248 57)⟩⟩,⟨⟨(R u36 Z150 36),(R u114 Z1757 114),Z2869,Z4101⟩,⟨(R u79 (R u75 Z763 75) 79),(R u36 Z2016 36),(R Z3258 u123 123),(R u79 (R u75 Z763 75) 79)⟩,⟨(R u21 Z1078 21),Z2356,Z3635,(R u21 Z1078 21)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R u114 Z2593 114) u122 122),(R Z3985 u91 91),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2942 121),Z4140⟩,⟨Z894,Z2064,Z3317,Z894⟩,⟨(R u21 Z1131 21),Z2376,Z3746,(R u21 Z1131 21)⟩,⟨(R (R Z1521 u14 14) u32 32),Z2654,Z4021,(R (R Z1521 u14 14) u32 32)⟩⟩,⟨⟨Z469,(R u37 Z1907 37),(R u57 Z3118 57),(R Z4163 u120 120)⟩,⟨Z953,(R Z2164 u122 122),Z3473,Z953⟩,⟨Z1180,(R u79 Z2418 79),Z3868,Z1180⟩,⟨Z1571,(R u37 (R u21 Z2719 21) 37),Z4044,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u37 (R u1 Z1677 1) 37),Z2814,Z4086⟩,⟨(R u78 Z705 78),(R u37 Z1970 37),(R Z3207 u122 122),(R u78 Z705 78)⟩,⟨(R u21 Z1046 21),Z2325,Z3547,(R u21 Z1046 21)⟩,⟨Z1288,(R Z2484 u80 80),(R Z3927 u76 76),Z1288⟩⟩,⟨⟨(R u36 Z156 36),(R u36 Z1771 36),(R (R Z2884 u64 64) u184 184),Z4118⟩,⟨Z795,(R u36 Z2023 36),(R Z3263 u123 123),Z795⟩,⟨(R u21 Z1085 21),(R u78 Z2362 78),Z3644,(R u21 Z1085 21)⟩,⟨(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z3996,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u101 Z1889 101),Z3052,Z4151⟩,⟨Z920,(R u121 (R u107 Z2093 107) 121),Z3322,Z920⟩,⟨(R u21 Z1142 21),(R (R Z2404 u15 15) u43 43),Z3757,(R u21 Z1142 21)⟩,⟨(R u78 Z1536 78),(R u36 Z2664 36),Z4028,(R u78 Z1536 78)⟩⟩,⟨⟨Z479,(R u37 Z1913 37),(R u121 Z3143 121),Z4167⟩,⟨Z962,(R Z2169 u122 122),Z3491,Z962⟩,⟨Z1201,(R u107 Z2425 107),Z3901,Z1201⟩,⟨(R u96 Z1583 96),(R u101 (R u85 Z2745 85) 101),Z4048,(R u96 Z1583 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

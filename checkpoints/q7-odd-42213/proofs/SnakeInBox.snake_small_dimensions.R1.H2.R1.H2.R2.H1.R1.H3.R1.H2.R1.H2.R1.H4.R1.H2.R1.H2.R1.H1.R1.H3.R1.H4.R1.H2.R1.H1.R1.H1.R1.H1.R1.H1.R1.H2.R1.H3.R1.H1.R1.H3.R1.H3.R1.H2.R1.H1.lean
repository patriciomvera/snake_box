import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 12027736546106338197510) (lf 1044962122311188646)) (node (node (lf 9731907719) (lf 98967321215016) (lf 9731907719) (lf 9731907719)) (lf 62126769446957) (lf 6376005711) (lf 132507192058063)) (node (node (lf 3556941829) (lf 15033262176) (lf 3556941829) (lf 3556941829)) (lf 104465954128038) (lf 47834326425623) (lf 68726792364093)) (node (lf 417827) (lf 4362592315) (lf 123710025195679) (lf 3277083))) (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 15637995657) (lf 136904835899561)) (node (node (lf 87420906365063) (lf 117659824472116) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833321) (lf 14966972559) (lf 62129655382064)) (node (node (lf 14429708439) (lf 16107044971) (lf 14429708439) (lf 14429708439)) (lf 1531963) (lf 8255152219) (lf 1153060609606910140)) (node (lf 88255274414894044026257412) (lf 35738356260913) (lf 6510313552) (lf 3309867))) (node (node (node (lf 11074117765) (lf 10604077086) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 1695949) (lf 1941613)) (node (node (lf 44533509398537) (lf 15772155968) (lf 44533509398537) (lf 44533509398537)) (lf 3557187603) (lf 123709085573265) (lf 1007715)) (node (lf 119857371898002) (lf 1548349) (lf 8389369947) (lf 141304224555201)) (node (lf 56627600613383) (lf 106115288670369) (lf 106993846205060452603936802) (lf 3293509))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 7315497029) (lf 139104396091565)) (node (node (lf 1812127763) (lf 16107044931) (lf 1812127763) (lf 1812127763)) (lf 99517816152213) (lf 1761491) (lf 17181909224)) (node (lf 7010483411371519295630) (lf 8389107757) (lf 6510338139) (lf 3293443)) (node (lf 26940786663433) (lf 1728707) (lf 1062977070778040516) (lf 3293521)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (lf 385069) (lf 15503909063) (lf 136904835916005)) (node (node (lf 11342520453) (lf 117659019165736) (lf 11342520453) (lf 11342520453)) (lf 62126769446929) (lf 5302181903) (lf 1080995317913796814)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 104465551376534) (lf 47834259308566) (lf 563017030879117372)) (node (lf 1466531) (lf 4228341791) (lf 122610245099679) (lf 3227941))) (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 1044949476048404616) (lf 16175145129)) (node (node (lf 113810124972175) (lf 12080472116) (lf 113810124972175) (lf 113810124972175)) (lf 106114751733905) (lf 53331750412305) (lf 141303419363537)) (node (node (lf 1476558856) (lf 16912449643) (lf 1476558856) (lf 1476558856)) (lf 4228341811) (lf 4501428942933745877018) (lf 8255299647)) (node (lf 99517145063557) (lf 4362567728) (lf 141302345490593) (lf 3326257))) (node (node (node (lf 13221798021) (lf 138549069316126) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 1695939) (lf 68727060930637)) (node (node (lf 97316511015049) (lf 14362001475) (lf 97316511015049) (lf 97316511015049)) (lf 12148170899) (lf 14027432081) (lf 811059)) (node (lf 6241624085) (lf 4094124085) (lf 8389369933) (lf 141303419248833)) (node (lf 96218610196615) (lf 9445602264933595545776) (lf 59930162520101) (lf 3227975))) (node (node (node (lf 11208417415) (lf 15302156388) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 3984911095072614285324) (lf 130307497500845)) (node (node (lf 14161191059) (lf 16912449603) (lf 14161191059) (lf 14161191059)) (lf 846777897163571364) (lf 14430134419) (lf 140754200363192)) (node (lf 8191210140627843072142) (lf 139100906021045) (lf 53332690001951) (lf 3178761)) (node (lf 26391030841352) (lf 1679557) (lf 1062977070777794724) (lf 3211615)))) (node (node (node (node (lf 1106053) (lf 10939924496) (lf 1106053) (lf 1106053)) (lf 385059) (lf 127007486173319) (lf 16175145191)) (node (node (lf 1140957189) (lf 11275165736) (lf 1140957189) (lf 1140957189)) (lf 106114751783081) (lf 14027448519) (lf 1974385)) (node (node (lf 5838725143) (lf 131956697071716) (lf 5838725143) (lf 5838725143)) (lf 12953526441) (lf 122060220809414) (lf 141304224768221)) (node (lf 55528357437477) (lf 106115691405471) (lf 1008928926708908190) (lf 3227943))) (node (node (node (lf 2483200005) (lf 98966650126366) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 647245) (lf 893035)) (node (node (lf 113811198697607) (lf 138550545711156) (lf 113811198697607) (lf 113811198697607)) (lf 7084346957107568115856) (lf 62127843418129) (lf 141303419314353)) (node (node (lf 163848) (lf 138555109113976) (lf 163848) (lf 163848)) (lf 12685107379) (lf 14967070931) (lf 8188182590)) (node (lf 125906229436549) (lf 106115691389089) (lf 1153045214564942032) (lf 3211583))) (node (node (node (lf 2617319431) (lf 12080930868) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 1925339) (lf 68726792429613)) (node (node (lf 7674638247921714299016) (lf 15301640259) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 15101206673) (lf 2056403)) (node (lf 50581561622540) (lf 4362575925) (lf 16980353243) (lf 1157563658807279808)) (node (lf 11745419399) (lf 9445602263833815416992) (lf 55531914428452) (lf 3195211))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 14832738501) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 126458199326806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163456660) (lf 14832672917) (lf 8389615675)) (node (lf 123708011454623) (lf 139100905971885) (lf 6376087639) (lf 3195149)) (node (lf 97318121824393) (lf 1613957) (lf 60480052543526) (lf 3342691)))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 15637995717) (lf 15638257833)) (node (node (lf 112709673787525) (lf 138549740404776) (lf 112709673787525) (lf 112709673787525)) (lf 132504104607919) (lf 14966972615) (lf 62129722499121)) (node (node (lf 118208171532435) (lf 15772467302) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184565) (lf 999917328870719638) (lf 141304224653501)) (node (lf 55528894341157) (lf 12819325087) (lf 53332690051153) (lf 3162411))) (node (node (node (lf 10000343173) (lf 117658348077086) (lf 10000343173) (lf 10000343173)) (lf 11879686309) (lf 876623) (lf 1941739)) (node (node (lf 927837190414786694) (lf 123158187999296) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855301943827497287824) (lf 15101206735) (lf 8892402629997261095088)) (node (lf 6107127827) (lf 16845889723) (lf 9224371956933029675162) (lf 141304224751841)) (node (lf 8412526037914533249156) (lf 106115557171361) (lf 1153045214564843680) (lf 3350935))) (node (node (node (lf 2617434119) (lf 1597475) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 6241787981) (lf 139104396091621)) (node (node (lf 1204243) (lf 876611) (lf 1204243) (lf 1204243)) (lf 32988906012708) (lf 1728595) (lf 1728691)) (node (lf 34636696870935) (lf 8389140541) (lf 16980353229) (lf 3195139)) (node (lf 8486285992611741450374) (lf 680003) (lf 130307766132933) (lf 3342667))) (node (node (node (lf 2751537157) (lf 16107462768) (lf 2751537157) (lf 2751537157)) (lf 35737416605737) (lf 15906480269) (lf 7584210991)) (node (node (lf 3556941843) (lf 136353804124246) (lf 3556941843) (lf 3556941843)) (lf 12819308695) (lf 120960373522580) (lf 16980598971)) (node (lf 123158188531870) (lf 1135011022429913260) (lf 6376054815) (lf 3227927)) (node (lf 101716168319113) (lf 1630279) (lf 131407143526599) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (lf 8560118005452542083208) (lf 14430101703) (lf 1071984270166769830)) (node (node (lf 11342520455) (lf 105564391079976) (lf 11342520455) (lf 11342520455)) (lf 35737416572945) (lf 7449747535) (lf 132507192058031)) (node (node (lf 12147925139) (lf 15772418144) (lf 12147925139) (lf 12147925139)) (lf 104465954128022) (lf 52232641372183) (lf 68727664902236)) (node (lf 811043) (lf 35738356146207) (lf 123710025162959) (lf 3293467))) (node (node (node (lf 873787397950718084) (lf 15771762704) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 15637979273) (lf 15638241449)) (node (node (lf 96216999387271) (lf 123157382692916) (lf 96216999387271) (lf 96216999387271)) (lf 106114751766673) (lf 8781650092566125265038) (lf 132507192107241)) (node (node (lf 14429642887) (lf 16108052592) (lf 14429642887) (lf 14429642887)) (lf 4228358203) (lf 6241869851) (lf 1153060609606779068)) (node (lf 99517413531813) (lf 35738289143856) (lf 123710025212113) (lf 3326251))) (node (node (node (lf 13221601413) (lf 15771877406) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 1679555) (lf 68727060930661)) (node (node (lf 360297316978098184) (lf 131954281152576) (lf 360297316978098184) (lf 360297316978098184)) (lf 11289668610479358230546) (lf 132505178595473) (lf 1007699)) (node (lf 119859250970779) (lf 35738222026805) (lf 68725987057741) (lf 141303956250849)) (node (lf 10846892702916925472774) (lf 141300197695665) (lf 15504023779) (lf 3342661))) (node (node (node (lf 13355786375) (lf 15033172003) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 5167947789) (lf 132507057627309)) (node (node (lf 10134659219) (lf 16107724912) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 1794259) (lf 140754200363192)) (node (lf 8191075032088930599054) (lf 95509714830349899919687724) (lf 53332690034719) (lf 3318163)) (node (lf 26940786647049) (lf 1859779) (lf 1062977070778040484) (lf 3342673)))) (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (lf 368675) (lf 14430036103) (lf 15638257893)) (node (node (lf 11342585993) (lf 123156577386536) (lf 11342585993) (lf 11342585993)) (lf 91880723694654925561987088) (lf 7449862223) (lf 1080995317913796782)) (node (node (lf 2080563219) (lf 126459138850916) (lf 2080563219) (lf 2080563219)) (lf 12953526453) (lf 51682885550102) (lf 563017030879117372)) (node (lf 1859747) (lf 4228243487) (lf 122609976598687) (lf 3309861))) (node (node (node (lf 2483101701) (lf 10603487262) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 127556637982856) (lf 16712016041)) (node (node (lf 113811198713999) (lf 15772057652) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607913) (lf 62127843434513) (lf 141303419347153)) (node (node (lf 180244) (lf 16913358972) (lf 180244) (lf 180244)) (lf 4228341787) (lf 14967087323) (lf 8255168575)) (node (lf 125906229469349) (lf 106115691421873) (lf 141302345474257) (lf 3227955))) (node (node (node (lf 7231862348606289805445) (lf 11274616867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 1794255) (lf 68727060930605)) (node (node (lf 97317584773257) (lf 14362894422) (lf 97317584773257) (lf 97317584773257)) (lf 1532083) (lf 132506252353741) (lf 679987)) (node (lf 32987093827596) (lf 68723570860085) (lf 12839492374438441861196) (lf 1157563659344281824)) (node (lf 11342766215) (lf 9445602264933595545760) (lf 59930162274341) (lf 3293511))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 10403111059) (lf 16913031292) (lf 10403111059) (lf 10403111059)) (lf 846777897163571348) (lf 14698569875) (lf 2056315)) (node (lf 8191210140077751713934) (lf 106115557138605) (lf 6510338127) (lf 3211529)) (node (lf 26391030824968) (lf 15369609413) (lf 1892455) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 92368640737296) (lf 1204357) (lf 1204357)) (lf 876603) (lf 127008023044231) (lf 132506789404841)) (node (node (lf 5167521805) (lf 15771959336) (lf 5167521805) (lf 5167521805)) (lf 97318524493969) (lf 14966989007) (lf 62129856946257)) (node (node (lf 5838659591) (lf 136354743648356) (lf 5838659591) (lf 5838659591)) (lf 16711688377) (lf 122060220809366) (lf 141304224768189)) (node (lf 29139809902597) (lf 12953575599) (lf 1008928926440472734) (lf 3260711))) (node (node (node (lf 4630683653) (lf 105563719991326) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 630851) (lf 909419)) (node (node (lf 113811198828687) (lf 12885450816) (lf 113811198828687) (lf 113811198828687)) (lf 8855301943827497320616) (lf 62128917192721) (lf 141303419117745)) (node (lf 1269787) (lf 12685107355) (lf 16846151899) (lf 8188051518)) (node (lf 6641602578041397330052) (lf 106115691323553) (lf 1013431976714698912) (lf 3277119))) (node (node (node (lf 4764803079) (lf 12885426211) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 1053962173398220994) (lf 110016382146554406048989228)) (node (node (lf 7674638256168252850316) (lf 15302418532) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 33538661834789) (lf 16174948497) (lf 2056371)) (node (lf 414364152811913228) (lf 68723839311925) (lf 15101305037) (lf 1157561459784024256)) (node (lf 15503581351) (lf 1597507) (lf 486444291670442020) (lf 3244363))) (node (node (node (lf 1140924423) (lf 1335403) (lf 1140924423) (lf 1140924423)) (lf 62125695688745) (lf 15906480325) (lf 7584211047)) (node (node (lf 1220629) (lf 14362173526) (lf 1220629) (lf 1220629)) (lf 12416606375) (lf 14765670596) (lf 1007707)) (node (lf 123708011454609) (lf 864795044787683500) (lf 52232909938719) (lf 3293453)) (node (lf 128104984289447) (lf 15369543813) (lf 56631426072614) (lf 3178861)))) (node (node (node (node (lf 1335431) (lf 117657408552976) (lf 1335431) (lf 1335431)) (lf 1532077) (lf 13356277897) (lf 16175145189)) (node (node (lf 112711552868493) (lf 105565196386356) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849681) (lf 16040714439) (lf 62129789829200)) (node (node (lf 14429642899) (lf 131956831289446) (lf 14429642899) (lf 14429642899)) (lf 136901614280873) (lf 1794139) (lf 141304224522429)) (node (lf 55528894275589) (lf 12819226783) (lf 53332622934096) (lf 3195179))) (node (node (node (lf 11074084997) (lf 123155906297886) (lf 11074084997) (lf 11074084997)) (lf 12685025453) (lf 745539) (lf 1958123)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 8855301943827363070096) (lf 16174948559) (lf 9445818464107209818288)) (node (lf 10404369013426501148690) (lf 12550824091) (lf 1810525) (lf 141304224751809)) (node (lf 8412526040113556504708) (lf 141300197728441) (lf 1153045214430625952) (lf 3178821))) (node (node (node (lf 4764917767) (lf 1335363) (lf 4764917767) (lf 4764917767)) (lf 7449600047) (lf 7315529805) (lf 132507057823949)) (node (node (lf 1543675923) (lf 1925187) (lf 1543675923) (lf 1543675923)) (lf 32988906012692) (lf 6107619411) (lf 137454121795762)) (node (lf 88521357582479) (lf 4094074925) (lf 1135030266232520908) (lf 3227907)) (node (lf 1384489) (lf 811075) (lf 130307766132901) (lf 3178833))) (node (node (node (lf 2751602697) (lf 16644333688) (lf 2751602697) (lf 2751602697)) (lf 26941055115281) (lf 8707854109071898083468) (lf 7449927759)) (node (node (lf 172037) (lf 138552827412566) (lf 172037) (lf 172037)) (lf 12416508055) (lf 14765555860) (lf 16846119099)) (node (lf 1335331) (lf 1135012671898681516) (lf 6375989279) (lf 3277079)) (node (lf 128105521225897) (lf 56630687948871) (lf 127008828350631) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (lf 8560118009301034123400) (lf 15503843527) (lf 1071983720075411622)) (node (node (lf 92918464454789) (lf 11274838056) (lf 92918464454789) (lf 92918464454789)) (lf 62126769446953) (lf 6375989319) (lf 132507191861423)) (node (node (lf 12147925125) (lf 131956428636256) (lf 12147925125) (lf 12147925125)) (lf 101167016493206) (lf 51682885648454) (lf 68727664902204)) (node (lf 1351843) (lf 4362592303) (lf 123710025162911) (lf 3178789))) (node (node (node (lf 1089541) (lf 131951059927056) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 127557309087940) (lf 16712081641)) (node (node (lf 113809185431687) (lf 125356405981236) (lf 113809185431687) (lf 113809185431687)) (lf 132504104607917) (lf 1712209) (lf 141303419363565)) (node (node (lf 963857191810515078) (lf 16643981419) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094124083) (lf 6376087635) (lf 1139548160517701820)) (node (lf 95119098552453) (lf 4362584124) (lf 141302345490653) (lf 3178801))) (node (node (node (lf 11074183301) (lf 131951999451166) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 1794253) (lf 62129722662989)) (node (node (lf 360314359609671688) (lf 136352327729216) (lf 360314359609671688) (lf 360314359609671688)) (lf 1482931) (lf 15101206733) (lf 1007667)) (node (lf 119859250946194) (lf 4362575931) (lf 6510321741) (lf 141303956250817)) (node (lf 10847144907794593103878) (lf 141300197695649) (lf 8634112179769926238370) (lf 3162439))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (lf 11745419407) (lf 7315628109) (lf 139104127590605)) (node (node (lf 10403094675) (lf 16643981379) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 1728659) (lf 17181909176)) (node (lf 8191210140627843104918) (lf 106115557187765) (lf 53332690001999) (lf 3326211)) (node (lf 26391030841380) (lf 1613893) (lf 1044961022799544484) (lf 3162451)))) (node (node (node (node (lf 548883) (lf 86871082516496) (lf 548883) (lf 548883)) (lf 483373) (lf 15503777927) (lf 128108608659625)) (node (node (lf 756683911430455428) (lf 125355600674856) (lf 756683911430455428) (lf 756683911430455428)) (lf 91882494582086001678942224) (lf 7449731087) (lf 1080995317913600174)) (node (node (lf 5838659603) (lf 15301697636) (lf 5838659603) (lf 5838659603)) (lf 12416622761) (lf 118211661586583) (lf 68726725247036)) (node (lf 1351717) (lf 11732417495893935505438) (lf 1008928926708973774) (lf 3326245))) (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 127557309087880) (lf 9150666052579048063144)) (node (node (lf 96217938911367) (lf 131953475846196) (lf 96217938911367) (lf 96217938911367)) (lf 132503030800529) (lf 62128917192781) (lf 141303419347121)) (node (node (lf 1476558856) (lf 136355548954736) (lf 1476558856) (lf 1476558856)) (lf 8254906427) (lf 16846135515) (lf 7449862207)) (node (lf 125905424130181) (lf 106115691421857) (lf 141302345474209) (lf 3277107))) (node (node (node (lf 1105927) (lf 11275624488) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 1925327) (lf 62129722466349)) (node (node (lf 6493974569610265067656) (lf 15033172035) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466515) (lf 123709085556881) (lf 67076786634802)) (node (lf 50579279872012) (lf 8389107771) (lf 15101305051) (lf 1157563659344281792)) (node (lf 15503532199) (lf 9445602264933595480224) (lf 59380406698052) (lf 3342663))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 14832771277) (lf 9298240007368015970476)) (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (lf 828761849185206420) (lf 14832787653) (lf 1024123)) (node (lf 106113677910161) (lf 139101174472885) (lf 53332689936415) (lf 3227913)) (node (lf 97318121824421) (lf 13758931077) (lf 61029808136231) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 98965710602256) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 8486466157489704943750) (lf 16712016103)) (node (node (lf 9887797121270329483268) (lf 131952670539816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849705) (lf 16040730831) (lf 62129856946225)) (node (node (lf 10256777031044682629126) (lf 138553766936676) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711622825) (lf 118211594469526) (lf 139105067180253)) (node (lf 55528894308389) (lf 12953575583) (lf 1004422578034032798) (lf 3309863))) (node (node (node (lf 4630814725) (lf 10603749406) (lf 4630814725) (lf 4630814725)) (lf 7315234853) (lf 745549) (lf 876643)) (node (node (lf 783713206245908614) (lf 13087801408) (lf 783713206245908614) (lf 783713206245908614)) (lf 8855234388183685070992) (lf 12396644407632502292496) (lf 9445818464107210014928)) (node (lf 3959676955) (lf 16845873339) (lf 14967070875) (lf 7382745150)) (node (lf 8412526040113757855906) (lf 141300197744817) (lf 1153045214564941984) (lf 3309887))) (node (node (node (lf 1543626759) (lf 12886237248) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 1679437) (lf 110016824881924623630434348)) (node (node (lf 7674638256168252850312) (lf 15435874371) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 29140480991253) (lf 132506252353681) (lf 1859795)) (node (lf 50581561573388) (lf 4362575917) (lf 16980386013) (lf 3162371)) (node (lf 127005338427527) (lf 565315) (lf 59380406452260) (lf 3260747))) (node (node (node (lf 2751537159) (lf 1925283) (lf 2751537159) (lf 2751537159)) (lf 62126769446959) (lf 15906611405) (lf 62129856897103)) (node (node (lf 172051) (lf 15772336214) (lf 172051) (lf 172051)) (lf 12416606359) (lf 14765670548) (lf 1007675)) (node (lf 105563922088080) (lf 1135012671898730676) (lf 6376087583) (lf 3326221)) (node (lf 97318121808009) (lf 15369609413) (lf 60480052314150) (lf 3195245)))) (node (node (node (node (lf 1597575) (lf 123154966773776) (lf 1597575) (lf 1597575)) (lf 1925293) (lf 15638077639) (lf 132506789388457)) (node (node (lf 112159850864772) (lf 12080144436) (lf 112159850864772) (lf 112159850864772)) (lf 106114751766697) (lf 13893165199) (lf 62129789829168)) (node (node (lf 10671546503) (lf 136354877866086) (lf 10671546503) (lf 10671546503)) (lf 136902151184553) (lf 6376104027) (lf 139104127525053)) (node (lf 88253503491431971867082756) (lf 864796144299262110) (lf 6510329948) (lf 3244331))) (node (node (node (lf 13221568645) (lf 125354929586206) (lf 13221568645) (lf 13221568645)) (lf 11879686285) (lf 876635) (lf 1925347)) (node (node (lf 26939175837705) (lf 126456722931776) (lf 26939175837705) (lf 26939175837705)) (lf 1466419) (lf 14027448465) (lf 9445818464106941382832)) (node (lf 102815008776339) (lf 16845856923) (lf 68725987057755) (lf 141304224686305)) (node (lf 1368103) (lf 106115557105825) (lf 1859683) (lf 3195205))) (node (node (node (lf 4765048839) (lf 1597603) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 5436448781) (lf 132507057823917)) (node (node (lf 3422724115) (lf 1597547) (lf 3422724115) (lf 3422724115)) (lf 29140413874196) (lf 5839151123) (lf 2039929)) (node (lf 122606352326807) (lf 68723570810925) (lf 1826911) (lf 3252619)) (node (lf 26940786663461) (lf 1614019) (lf 128108474179749) (lf 3211601))) (node (node (node (lf 9740061023700435124228) (lf 16912449571) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695672361) (lf 1695823) (lf 7449927727)) (node (node (lf 434197) (lf 125359358771296) (lf 434197) (lf 434197)) (lf 12819259543) (lf 1761367) (lf 1135045110511911098)) (node (lf 303139) (lf 1564735) (lf 105784551419033653416149022) (lf 3293463)) (node (lf 6789194545579406164104) (lf 56630687883271) (lf 1071984270166999238) (lf 3211631))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 8560118009301034107016) (lf 13893165191) (lf 132506789404901)) (node (node (lf 9731907717) (lf 13087604776) (lf 9731907717) (lf 9731907717)) (lf 62125695639569) (lf 7449731143) (lf 131407143362735)) (node (node (lf 98966046916740) (lf 136354475212896) (lf 98966046916740) (lf 98966046916740)) (lf 104465954029718) (lf 51682885648406) (lf 68727664771132)) (node (lf 1368227) (lf 4362592287) (lf 123710025097375) (lf 3195173))) (node (node (node (lf 872488965) (lf 136349106503696) (lf 872488965) (lf 872488965)) (lf 1925307) (lf 114362498449544) (lf 136905372803241)) (node (node (lf 96217938927759) (lf 126455917625396) (lf 96217938927759) (lf 96217938927759)) (lf 132503030833297) (lf 62128917192783) (lf 132507192107217)) (node (node (lf 1476558856) (lf 16644923512) (lf 1476558856) (lf 1476558856)) (lf 8254890043) (lf 6376087579) (lf 1153060608667254972)) (node (lf 125905692598437) (lf 4362584112) (lf 123710025212065) (lf 3211569))) (node (node (node (lf 13221666949) (lf 136350046027806) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 1925325) (lf 62129722662957)) (node (node (lf 360314359609655304) (lf 138551351017536) (lf 360314359609655304) (lf 360314359609655304)) (lf 12550840499) (lf 16174948557) (lf 811091)) (node (lf 6241296397) (lf 68723839311931) (lf 8389402717) (lf 141303956119745)) (node (lf 11745435815) (lf 7121298999747529801888) (lf 1876069) (lf 3211591))) (node (node (node (lf 11208351879) (lf 15301640227) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 6241755149) (lf 139104127590573)) (node (node (lf 12013707411) (lf 16644595832) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 14698602707) (lf 16712007864)) (node (lf 8191210140627843104910) (lf 139101174472891) (lf 6510338135) (lf 3350935)) (node (lf 22542538801160) (lf 1459208065340948484) (lf 1062975421309026468) (lf 3342685)))) (node (node (node (node (lf 9518817198302440767492) (lf 9663963152) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876589) (lf 127008023109831) (lf 136905372803303)) (node (node (lf 1155085) (lf 126455112319016) (lf 1155085) (lf 1155085)) (lf 91882494649641645491191824) (lf 4058707078566841466894) (lf 1076488969238724782)) (node (node (lf 2080563207) (lf 15772450916) (lf 2080563207) (lf 2080563207)) (lf 16711622837) (lf 122609976533143) (lf 141304224768237)) (node (lf 29140078370853) (lf 12953575611) (lf 1008928926708973726) (lf 3211559))) (node (node (node (lf 1409392645) (lf 92369580261406) (lf 1409392645) (lf 1409392645)) (lf 4094042157) (lf 127557309071496) (lf 1925227)) (node (node (lf 113810124955783) (lf 136351522422836) (lf 113810124955783) (lf 113810124955783)) (lf 132504104607889) (lf 53331750395921) (lf 132507057660081)) (node (node (lf 180232) (lf 138554572243056) (lf 180232) (lf 180232)) (lf 12819341499) (lf 14832853147) (lf 8188182622)) (node (lf 125906229502117) (lf 106115691389105) (lf 141302345375905) (lf 3326269))) (node (node (node (lf 1543577607) (lf 12080021539) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 1794243) (lf 68726792429645)) (node (node (lf 7674566190327676371080) (lf 15033983072) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824083) (lf 16175079633) (lf 2056419)) (node (lf 50581561622548) (lf 35738221977645) (lf 139103322218715) (lf 1157563659344150720)) (node (lf 127004935774343) (lf 9445602264933327044768) (lf 59380406698020) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 876579) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 14161240211) (lf 125358687682646) (lf 14161240211) (lf 14161240211)) (lf 846776247694688404) (lf 14161584277) (lf 8389615707)) (node (lf 123705863954577) (lf 139101174472877) (lf 6510338079) (lf 3326217)) (node (lf 101716168335525) (lf 1876165) (lf 60480052543558) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 105562780467216) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 14027382981) (lf 136904835915945)) (node (node (lf 95117487743109) (lf 136350717116456) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783057) (lf 14027448463) (lf 62129856716849)) (node (node (lf 10671546515) (lf 15435915366) (lf 10671546515) (lf 10671546515)) (lf 106115288703145) (lf 122060220711062) (lf 141304224653533)) (node (lf 55528088969221) (lf 106115691307167) (lf 1843297) (lf 3326247))) (node (node (node (lf 9463472261) (lf 13087522846) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 745551) (lf 1007723)) (node (node (lf 927828394321764486) (lf 117660629778496) (lf 927828394321764486) (lf 927828394321764486)) (lf 8855301943827497320592) (lf 12396716465226540220432) (lf 9445818464107210014896)) (node (lf 6107160603) (lf 12819325083) (lf 14698569883) (lf 141304224751857)) (node (lf 8412490009117514285188) (lf 106115557171377) (lf 9445746397716005126304) (lf 3326271))) (node (node (node (lf 2617368583) (lf 548899) (lf 2617368583) (lf 2617368583)) (lf 4228243495) (lf 5436448837) (lf 110016824868412175078228012)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 8855446076609906966672) (lf 1859763)) (node (lf 1302559) (lf 68723839311917) (lf 139103322218701) (lf 3187075)) (node (lf 15503515783) (lf 581699) (lf 130307497681061) (lf 3293515))) (node (node (node (lf 1140924421) (lf 16107044899) (lf 1140924421) (lf 1140924421)) (lf 62125695688721) (lf 14832738445) (lf 7584211023)) (node (node (lf 3556941843) (lf 131955757547606) (lf 3556941843) (lf 3556941843)) (lf 12819308711) (lf 14094467220) (lf 16980599003)) (node (lf 123156108132496) (lf 1135012671898730668) (lf 6376054863) (lf 3162391)) (node (lf 128104984289445) (lf 15369543813) (lf 128108608413863) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 125353990062096) (lf 1335443) (lf 1335443)) (lf 1433763) (lf 14027382921) (lf 16712016101)) (node (node (lf 112161729912964) (lf 13087703092) (lf 112161729912964) (lf 112161729912964)) (lf 97318390276241) (lf 16040845519) (lf 62129789599792)) (node (node (lf 118208171532423) (lf 138553901154406) (lf 118208171532423) (lf 118208171532423)) (lf 1116998273120764072) (lf 6241869907) (lf 1153060609606910172)) (node (lf 88255274378863047984037892) (lf 1581121) (lf 6510329936) (lf 3260715))) (node (node (node (lf 10000375941) (lf 126454441230366) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 44531361882121) (lf 12885778496) (lf 44531361882121) (lf 44531361882121)) (lf 3959857203) (lf 132506252353743) (lf 9445818463007429755056)) (node (lf 120409073901723) (lf 9224227824150620029082) (lf 6510321755) (lf 141304224686273)) (node (lf 56628003282983) (lf 141300197728433) (lf 6913040483) (lf 3227973))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 6241755205) (lf 139104396091597)) (node (node (lf 5570207763) (lf 1925315) (lf 5570207763) (lf 5570207763)) (lf 32988905898004) (lf 12470404365078690807826) (lf 141303956185273)) (node (lf 122608365609119) (lf 8389107765) (lf 53332690034775) (lf 3260675)) (node (lf 22542605918217) (lf 1630403) (lf 130307497435301) (lf 3260753))) (node (node (node (lf 92918464454791) (lf 16912769148) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605713) (lf 5436465223) (lf 110620845065368920025317422)) (node (node (lf 3556941829) (lf 126458870415456) (lf 3556941829) (lf 3556941829)) (lf 12819161239) (lf 52232641470535) (lf 2072701)) (node (lf 319523) (lf 35738356244511) (lf 123710025195735) (lf 3326231)) (node (lf 8560118009301034123428) (lf 12027664488512300269574) (lf 1071984270166999206) (lf 3244399))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ce1fd85650a09 0x1cca49ac2c50605 0x1b0c39949378dda 0x24ee2b4850a9273) (w 0x1cc249ec6d70bfd 0x294068493f8ce6 0x114a052c453013e 0x141a4a0c5870b02)) (q (w 0x1b4427a49438d96 0x1c1a4a3c71f128b 0x100c28b49498dda 0xfc427b494b8b06) (w 0x3f416d494d820a 0x25463658351129f 0x254e16682cb0289 0x1e4a49dc1111275))) (q (q (w 0x1ce445c47939002 0x1d1c46349558e76 0x21224aac9551212 0x255e48488c702e2) (w 0xe461c883970451 0x23121cbc5bf0bdd 0x2566483884702e2 0x1ba24adc80b0fa1)) (q (w 0x734300495d8c56 0x220c45e840912bf 0x10243004961916e 0x258430c88bc92c7) (w 0x102428a49619106 0x259e376872e92cb 0x14144b4c6c30e5d 0x25b61f484f292d7)))) (q (q (q (w 0x145a4b7c6ed0e61 0xc6c4ae49718816 0x25d631286e892e7 0x13ea4bbc29d0451) (w 0xaac1e8497987d2 0x25f61be83a692f7 0x25fe29d86410e49 0x1b9a4c0c6c50e5d)) (q (w 0x196439349838c56 0x1d8e3b1877c930b 0x10fc3d087eb0fad 0x72c182477d842a) (w 0x40c16482ea930f 0x1224246896a9313 0x123615583c88913 0x1c8a4b5c37d0605))) (q (q (w 0x1d9c3d1498b86da 0x138427a47a3842a 0xe540e58306931b 0x264636485d0931f) (w 0x167a4c9c6f90451 0x201c3bc49958ace 0x265e33987348ef3 0x11ae215846b0859)) (q (w 0x8a23bfc7670efd 0x239c01149998472 0x102c28a48e790f6 0x26760e686029337) (w 0x80a4cfc1c7060d 0x1c9a4d0c185030e 0x1bcc39949a38c82 0x269e36c8304934b))))) (q (q (q (q (w 0x14e24d4c6c50e65 0x1e8410a45398dee 0x26ae24d868e8f43 0x1afa4d6c4730d69) (w 0x8a4d7c6610542 0xc1241bc82d106e 0x1c1a4d8c1870312 0x26d62a389b386be)) (q (w 0x1c1a4dbc19505bd 0x26dc44449b98a8e 0x1cec45b49bb839a 0x26f61af835111f6) (w 0x13ec271847508a5 0x9140d9804509ee 0xfbc2f085e503de 0x3f44de89bb11de))) (q (q (w 0x1b9c47a81871142 0x14b436d49bb8dc2 0x1b9c18789ba937b 0x26fe13783a89377) (w 0x27062528071085d 0x1bf24e1c6ed0e09 0x271611182210a66 0x17924e3c7110db5)) (q (w 0x1bec36d49c987de 0x27362b385049397 0xb6a4e7c30f0dcd 0x256c3fe49d18d96) (w 0x275633f89d3887e 0xe1c1d349d7870a 0x1e74403875a93b3 0x91433649db801e)))) (q (q (q (w 0x81a4eec5e10bca 0x277e336823f048a 0x13e24f0c3710451 0xda44f049e38a76) (w 0x279636085ce93c3 0xbb24f3c3410e09 0x21410349e9858a 0x27ae33285e0810b)) (q (w 0xb3e16786f90db5 0x1d924f6c1950ba1 0xb2407847658ece 0xe6412082288ecf) (w 0xb1449a82ed05d6 0x27c616586da93df 0x16724f9c087085d 0x1bac39949f58ace))) (q (q (w 0x7924fcc37d13ef 0xb2c11449fb832a 0x27fe376870293fb 0x1752500c6f70db5) (w 0x8fc35a4a03832a 0x1ad43378a058d7a 0x28261a983a8940f 0x2822505c5470b39)) (q (w 0x12cc2cf4a0d850a 0x1d743ad800e941f 0x98c12e83c88eb7 0x284637689b28ebb) (w 0x20e2509c07b025d 0x272a50ac5670ade 0x1e8c40249cb89ce 0x2866084812a942f)))))) (q (q (q (q (q (w 0xe9a50dc4610e05 0xd641d24a1d84de 0x74c4fe8302943f 0xb1417449fd830e) (w 0x288e19c86da9443 0x61c11489fd0596 0xdf43984a2583a6 0x276e4ed8214944f)) (q (w 0x852514c30f13d1 0x1b042e6479d8f3a 0x1f4e3e9843e9457 0x4c2516c3650451) (w 0x1141754a2f80e2 0x28ce12082ea9463 0x24d251ac30f1441 0x199c2f14a37861e))) (q (q (w 0x28ee1a889b69473 0x1d563ab8755001d 0x1d5e1378341078d 0x142a51ec5670e65) (w 0x5b41e34a3f8212 0x290e165833e9483 0x424522c0f30255 0x292614283a6948f)) (q (w 0x22da525c3410751 0xe0450b4a4d8626 0x1cbc399825b0cfe 0x293e07e8130942f) (w 0x13d2528c5f70dc1 0x26ea529c0f30a76 0x17ec2fb83df080a 0x1c444b684529377)))) (q (q (q (w 0x1b6c31f86db0dee 0x10144dd89cd09b2 0xf7c37382f30812 0x29442fd85f707f2) (w 0x1c4640487848bf7 0x17924ddc5f7139d 0x151c4fa4a5187ee 0x295e2a3870294ab)) (q (w 0x1c1a52cc0ff0261 0x297616d8a5b8d8a 0xc0a4dac6ed1369 0xc4c3734a5f857a) (w 0x17dc4da88c714c3 0x26dc48a4a638bf6 0x20a4269842f07de 0x24bc098807100f6))) (q (q (w 0xea2532c0fd06a2 0xd445328a67850a 0x73444c8a630bee 0x159c44445f78bf6) (w 0x139416686da94c7 0x29a60e6888294cb 0x2282384c6ed0e11 0x26d420489bb14aa)) (q (w 0x29ac2fb88b094d7 0x58a2fbc5fb1376 0x15bc505416381ca 0x26ee32187028bf7) (w 0x1b6a535c4e10a25 0x1c1219dc33d0676 0x1fa219ec64b06ba 0xea24adc43f12b6))))) (q (q (q (q (w 0xdac5164a6d8506 0x29be1208376945b 0x29c610b822106ed 0xdd61ba821b06f5) (w 0x27321bdc6790e5d 0x1ec40e4a738d8e 0x29de18786e294eb 0x29e62f284730bc5)) (q (w 0x1a7253dc3e509f5 0xec2174a7d8c82 0x2a0627084f694ff 0x5aa541c3590751) (w 0x2a161cc8117027a 0x2a1e2bc83870e65 0xb74544c6c90b9d 0x7c00d81249517))) (q (q (w 0x2a3e36385ee951b 0xa5c5164a918a12 0xba2549c3cf0796 0x8fc39086d30472) (w 0x2a5e05380d4952b 0x34254cc6730e5d 0x4dc3be4a9b89a2 0x133c3164135826a)) (q (w 0x180254ec4270856 0x440924a9f8b86 0x28c451a40138026 0x1c443cc4a31858a) (w 0x1442388c2150342 0x1452550c4e70afe 0x2a9608d8aa389d2 0x1c0a553c11b11cd)))) (q (q (q (w 0x2aae2e68aa98d82 0x2ab61b6892b1459 0x1ef2557c5bf0be1 0x2ac63ee87bd9016) (w 0xba2559c61f0dcd 0x2ad610d82c7036e 0x2ade035806d0609 0x1df255cc49b0d19)) (q (w 0x17fa55dc67b0cfa 0x18543734abd8b86 0xc0c13181d8957f 0x2aba560c6d9134e) (w 0x19cc2f84ac38ce6 0x2b1e33985ee958b 0x17ba564c6730d39 0x13142dd4acb8d82))) (q (q (w 0x1c2a567c557159b 0x1894491470b8ca2 0x22ac4a0883095a3 0xb9c2f34941913e) (w 0xf44152839095a7 0x16142dc4ad58796 0x1c2e1b0870a95af 0x181256cc6430e09)) (q (w 0x2b763388adb87f2 0x2b7e47d85791091 0x13ea570c1090609 0xcbc5374ae38a76) (w 0xf3a537c2ed05d6 0xdac516839104ba 0xf44151839095cb 0x29c1364ae78796))))))) (q (q (q (q (q (q (w 0x2b941c8829715d3 0x2b96573836b145a 0x8a2575c6d305d5 0xf441c78393054a) (w 0x74c1804aed8796 0x2bc61c7822895df 0xbc2579c3e50ba1 0x1c8257ac0390076)) (q (w 0x15e449b4af78cb2 0x266612f899895f3 0xba257dc0630c01 0x1b5c1764afd8dae) (w 0x186c26786bc95ff 0x1d963b2800e9603 0xc12581c2991459 0xe4c5164b0583ae))) (q (q (w 0xe72583c3d1079e 0x6c41764b09865e 0x2c3613383009617 0xb1449a82630609) (w 0x2c4637c8229161f 0x2c2649a8b0f1611 0xbb2589c40d0859 0xdf41834a339466)) (q (w 0xa0c4124b15837a 0x9741834b17850a 0x2c6e2df85f29633 0x2a1a58ec6eb0e49) (w 0x27bc5844b1f8dda 0x27be16282eb161e 0x6da584c0a90945 0x2c8617684f707de)))) (q (q (q (w 0x24ba591c7470dc9 0x332592c829050e 0x207a593c06100ce 0xf3a594c911050e) (w 0xc02595c1710722 0x155427a4b2d80d2 0x196c1f585e0965f 0xdbc1b382289663)) (q (w 0x85c11083789667 0x2cde2e185fc966b 0x2c661c98b19079d 0x230a59cc395060d) (w 0x247a59dc817050e 0x2c0c5764b3d86b2 0xa941e84b03960e 0x1b3c2f34b0786d6))) (q (q (w 0x90c0db4b3f8e3e 0x1bf25a0c1850082 0x18ec34746fd8c7e 0x1a2631d86888d1f) (w 0x1a2a20ac3df0829 0xf8c2e2468b8c76 0x7660c381d88b8b 0x19aa346c63b0d19)) (q (w 0x18e4336466b8c72 0x19be31c866e8cdb 0x6ca0dbc185036d 0x6140dc41b3830a) (w 0x6ee0c281ba8373 0x26aa0dac1850369 0x6144cc49ab8c76 0x2ae631d8ab89333))))) (q (q (q (q (w 0x195232bc6310cad 0x18c432946558c62 0x70e0bf81c28ca7 0xb0a0e2c17f0389) (w 0xf6426f42c38302 0xffe1eb83fe89bf 0x672200c3d70801 0xf541f3419d82fa)) (q (w 0x19fe319867e87cf 0x67a2e0c6350b81 0x5f40d0419f82fa 0x263e08e898e8343) (w 0x2c8a518c30f1461 0xc544c14b438632 0x2a561b88a94968b 0x2ad24efc63913bd))) (q (q (w 0x5b45734ab5844a 0x12262bb848895cf 0x2b9255dc6331575 0x740524ae582da) (w 0x1d863b0800e814b 0x3a3acc759001d 0x1e6410a400f8ebe 0x1e663cd82148ebf)) (q (w 0xb0a10ac79f0429 0x1eb4161479b8f56 0x1e7e3e7843e8587 0x10fa3d5c7d1087d) (w 0x1f5c21f47ad8faa 0x10fe3ec843e8f9f 0x170226fc7e509bd 0x1fbc2e047d18fe2)))) (q (q (q (w 0x1dde40487768b83 0x1fea3e2c8090f89 0x20243af47d59012 0x1e7e404879e8ebf) (w 0x170226fc80909bd 0x202c3b845c19012 0x1e1e40587868ee3 0x1d623ebc80b0fe9)) (q (w 0x202c3cc47599016 0x1eae40587aa8f33 0x1e223b6c8070ed9 0x201c3c84789900e) (w 0x1efe40387be8f23 0x1e6a3e4c8070f91 0x20043ef479b900e 0x3e400800e8fb3))) (q (q (w 0x1eb210ac8010429 0x1fac3b947ad9002 0x1e0e3f587828ee7 0x1f2a3e0c7eb0f81) (w 0x1fac3f047cb8fd6 0x1d863f587608fbf 0x1eda3e7c7eb0f9d 0x1ee43c647b78f72)) (q (w 0x1e5e3dc87968f1b 0x1eba3b7c7b90edd 0x1ee43ba47af8f72 0x1ea63dc87a88eeb) (w 0x8a3dcc8df0045 0xf8401144498892 0xf761ee802287c3 0x8a3f0c8590045)))))) (q (q (q (q (q (w 0xf4c01147e591ba 0xf7e1ef802287a7 0x8a1f1c3e30045 0x113c01144438886) (w 0x1fae4438022889f 0x8a3f7c8d30045 0x23ac01147f1916a 0x1fee47180228feb)) (q (w 0x8a400c8cb0045 0x233c011480791ae 0x202e44f80229013 0x114a011c8190045) (w 0x217422940218042 0x5e00b84529033 0x206200ec01d08a5 0x21d43dc445390ea))) (q (q (w 0x17160c585c48f73 0x1f923f0c17b0fc1 0x216c1e947e590e6 0xf8e0c583e287a7) (w 0x1f4240cc311131d 0x60c2e047d18306 0x1fae42687ea8b83 0x1fc23f7c8690fdd)) (q (w 0x21fc3fa47f190aa 0x1fee43c87fa8feb 0x201a400c8611001 0x2194404480790da) (w 0x202e428880a9013 0xc1a011c8110045 0x44052481193fa 0x216636482dc814b)))) (q (q (q (w 0xb6242ec1951515 0xf82443c1951322 0x13d427d84e507e2 0xafc4ed489f8aaa) (w 0xb6c0c988b58582 0xfbc21748cb85be 0x6da467c4cf0c36 0x234e1768a330076)) (q (w 0x5c00e802111cd 0xfcc21748d7924e 0xea246ec61b099e 0x2a2416c48df86a2) (w 0x19ac124872291c7 0x13ec23986d111d7 0x263e2aa894709ea 0xd444c8c3870749))) (q (q (w 0x8c4230877c93fb 0x2a2e2e785d10c62 0x2d1e4568673114d 0xbb25a4c289074d) (w 0x2d361628b4b8352 0x2d3e4d381cb07c1 0x11cc475c8eb0e3d 0x7342ff4b5189e6)) (q (w 0xa1c03d81ea96a7 0x2d5e0ca82d896ab 0xf2c14b82a315e1 0xe4c1e74b5987a2) (w 0x2d64599829716b7 0x2d7e29d859c96bb 0x2d5a5b0c3e509f1 0xc125b1cad90d8a))))) (q (q (q (q (w 0x1cc2593c123164e 0x1bac3028b658ce2 0x1141744b678d9e 0x2ad655a82c716d3) (w 0x65c5b5c7bb07cd 0x173c2e68b6d8f3e 0x2aa655485ce96df 0x19aa5b8c4ad0b41)) (q (w 0x8fc4c94b73848a 0x276a4c9c7270e46 0x6da4edc1bf0382 0xba41758045048a) (w 0x2dd639387230da6 0xc040c681bd03c9 0x1d4a5bbc2c51442 0x2ad41754b79873e))) (q (q (w 0xa5c1144ab5858e 0x1c406b4b7b8546 0x76c0c68b4103d6 0x2dfe4f2873096fb) (w 0x10fc39a83890f45 0x151429f84a70d2e 0x2e062b7859d0b3e 0x26925c1c4090c09)) (q (w 0x12b421f4b858ac2 0x1bcc3974b87894e 0x2e2e322869a9713 0x2e225c6c6d10a29) (w 0x2e2634b8b870ac2 0x2e1c39886f50f45 0x4c25c7cb850d2e 0x25fc3504b9181f6)))) (q (q (q (w 0x158c2ce497f8b42 0x18c4319869c8ac7 0x5fc0be81e49727 0x20f40b6881e972b) (w 0x454007877a972f 0x2dda5cdc0591733 0x1fdc32b4b778616 0x19dc21f4b9d8f9e)) (q (w 0x20f41ca8b76973f 0x2e861ca830296ef 0xb141858ba38242 0x6f450c8306974b) (w 0x6f4570812a974f 0xbac0c680f303ca 0xb141858ba99442 0x2eb62b0859c9757))) (q (q (w 0x1684350853b1345 0x2ec61858a20975f 0x2ece39084750cd5 0x6dc1228b5f0e4d) (w 0x3cc0c682ee976b 0x1c8a5dcc2c5176f 0x27dc3914bbb8df2 0x4641f149f796be)) (q (w 0x109c28a83f1023e 0x138436d85c50812 0x2eb629f8bac977b 0x47c1ee4bbf970e) (w 0x6da5e0c2c90a26 0xbbc5be8bc38472 0xfc42ce855d1782 0x76c27a84f70a76)))))))) (q (q (q (q (q (q (q (w 0x40c1ee4b7d89c2 0x3ec5cd4bc18816 0x4c409781e901ea 0x13cc1f285d49737) (w 0x1e8c29d86470322 0x15bc1c583890b3a 0xf9a5e2cbad170e 0x2f1e2e685cf032e)) (q (w 0x20fc5e4c4090a21 0x1574270856f0ce6 0x2f363608bc69797 0x1e8a5e7c0f50299) (w 0x52c1918363070a 0xd8e3ba87af012a 0x8241c683550751 0x4ac0708363041a))) (q (q (w 0x1e403a876501ea 0xd8e3db8b951736 0xd8c1c38bc51175 0x12b425984e1172a) (w 0x1ebe5c98bad170e 0x41428a840b0fe1 0x13845be81210206 0x15bc4fb4b7d90aa)) (q (w 0xe9c40b8b7d1066 0x129437f82d10f5e 0x1cca4fbcbaf0966 0x2df628986eb0aba) (w 0x23041628121177a 0x1bfc16887af074e 0x2e6c03884a509c2 0x5e45cdcb9502ae)))) (q (q (q (w 0x165c3a98baf13ee 0x1fc20bccbab0d22 0x48428949f7820a 0x40c08283d2977b) (w 0x2f46084899a978b 0x40c082812b07a6 0x63416282ef01e6 0xf541ed88d10ba2)) (q (w 0x2ea20bcc4e102f2 0xd8c5c34ba9858a 0x2ebc25684b3175a 0xb442cb875313b2) (w 0x23245c986ff0d22 0x2ea418588b7074e 0x101c213417982f2 0x2ea62ac896c86c7))) (q (q (w 0x235a5d7c10509e9 0x484289858b0b12 0x2f562b7859e97a7 0x2f4e2708ba917a5) (w 0x2b1a5ebc0f50ec1 0x843f84bd98b7e 0x23aa5edc017003a 0x1674399853b0dd6)) (q (w 0x1ebc5cd88330ade 0x22cc37f869105a2 0x1ebe45b84e11752 0x1a7c2ae8bbd1795) (w 0x165c3a987af0b3e 0xea445b84e10d22 0x5e60bc836d0682 0x1edc3d7c6f50719))))) (q (q (q (q (w 0x2ef618583c69737 0x20da5e5c30b0605 0xe545de4b27964e 0x1cd41be8bbc97bb) (w 0x2ef6137859f0d2e 0x219a5efc3890e65 0x2f860be81830b9e 0x2f7441c856f1779)) (q (w 0x2ef614288b704de 0x2d040228103164d 0xb141858a2105d6 0x167c2b78bdd101a) (w 0x2c9e143826f03b6 0x53c0a880fb0129 0xc8c195872f0b32 0x1dd43d18b8f0dea))) (q (q (w 0x1a5c34c8b8917c2 0x9cc1438b27095a 0x634510415184fa 0x24345458b278616) (w 0x21bc109843d0c6a 0x54613981510872 0xf6c4688b270ba1 0x5460a8821387aa)) (q (w 0x2e3c397832d0f45 0x10e62cf86971712 0x29ac21ec1211065 0x9cc21c855d0ade) (w 0x22fc42988b304fa 0x291c2894b27850a 0x167c29d855d09ea 0x2c9a5f1c4e10b42)))) (q (q (q (w 0x5460bc8bbd02a2 0xcac17580f3029d 0xb1418587a30646 0x16644208b89171e) (w 0x18dc397432b8ade 0x84c5f0832b0872 0x2e945f186990d2e 0xcae13e8273164e)) (q (w 0x206c0b68b811071 0x217c46488f3116e 0xa1414381510656 0x5460bc827d04e6) (w 0x5441b68b27116d 0x25c20a8c179050a 0x190c2e64179823e 0xf6c46888e90657))) (q (q (w 0x1c14494443987aa 0x2b624b8c6310c6e 0x1e8c5c34b278dda 0x1c0c2d086ef064e) (w 0x1d2c1e843278e1a 0x1b043778b6e9703 0x1a8425384ad14ae 0xe5c48f4b6f8c86)) (q (w 0x4aa5c4c3f90812 0x1574084859d14a6 0x1a5c5c485110a2a 0x294e270891517c6) (w 0xc9c5c7c6370e05 0x190c5f08547064f 0x294c13e82730872 0xc9c34c85a0977b)))))) (q (q (q (q (q (w 0x2ef443383278a8e 0x10e4139827d14a6 0x47c4cd4a5382a2 0x17cc0ef85ce9337) (w 0x247c349812f0b7e 0xfe42048b890212 0x1fd25c4c5110a26 0x40c082812b17a2)) (q (w 0x167429d84f501e6 0x24545f18b890aba 0x1e41f34b8989c2 0x2dba5dec1eb0baa) (w 0x1bc43834b6f9726 0x10ba5e8c34d0de3 0x1fbc316807107e2 0x46c0918409025e))) (q (q (w 0x138428985110212 0x2f9632589fe97c7 0x16842ae84a517c5 0x2dbc34881db0b3a) (w 0x54421c8a531712 0x294e0a88b890a8e 0x217c139827d064d 0x294c47788fb16de)) (q (w 0x13da0a8c1510872 0x190c4ff432781e6 0x2a9e0918aa694a7 0x2dbe12982550e61) (w 0x2e2612982550e69 0xbba5f1c0f30261 0x1640f34be7858a 0x1e9a5f4c075025e)))) (q (q (q (w 0x116c14786550fae 0x1fcc32a4beb8462 0x8c422d8bed8f3e 0x18c45f64bef8c62) (w 0x1e925f8c23117db 0x1f6a5f9c28f0ebe 0x2fd625b87db8f3e 0x2f1a5fbc92111c2)) (q (w 0x1f743de87ab07b6 0x8c432a4bf9896e 0xf9c3b287c297f7 0xbaa5fec3d50066) (w 0x2f1a5ffc2c50616 0x1f5c5fd8bf90c6a 0x1f5e25b87dd0f7a 0x29aa574c39b15d1))) (q (q (w 0x30060978bf98212 0x116c2ea8c0383c6 0x3002602c7d708ae 0x15742b08c0500f6) (w 0xcc0984c018902 0x16840a88c00980b 0x1dfc21f4c018b3a 0x2fa42e781150c6a)) (q (w 0x302631a85ce980f 0x302e194879b0f39 0x29aa606c67f0e61 0x46c3fa4c0f8242) (w 0x29ac4a68c118246 0x1ea421f4c1389c2 0x8bc318864f051e 0x15842b5870316de))))) (q (q (q (q (w 0x1b3260ac6ed1292 0x23641ed8bf3064a 0x2dbc11783d910ae 0xc963768949182a) (w 0x2fd45c7c631171d 0x193c2b085a10902 0x1b3260ac6ed0e06 0x341ed879d0f36)) (q (w 0x30541a383d910ae 0x1bb45b78b8f064a 0x1df2192c949045e 0x1dec08a8009069a) (w 0x22ca3bdc0db0f5a 0x4c4097877b0426 0xb44192807b0506 0x15bc2d08481171e))) (q (q (w 0x8bc1a08b6f0ac2 0x1bb4381864f1292 0x5fc0be81e68427 0x84e0a88212864b) (w 0x1bc23bdc22f0e19 0x2545e74c15868e 0x12dc3ee87710eb2 0x2aaa3b8c07900ea)) (q (w 0x12da555c64f08ae 0x84c6004ab19562 0x16c2f94bcf8b3a 0x9541288aae9803) (w 0x30662df85ce982f 0xc2c4d88aad05e1 0x121424585ee9837 0x301603c8c04983b)))) (q (q (q (w 0x6da60fc36d17fd 0x1646004c21808a 0x65c01985d080b3 0x308e22b83e69803) (w 0x30961088beb17c1 0xbba613c5bf0b99 0x231c42a88c113c2 0x288260dc2c51836)) (q (w 0x22fc614c30b06da 0x3cc60d4c2b9252 0x306e09781310212 0xa3c3d385450f55) (w 0x78c6158c1b049e 0x175260dc18d045a 0x1d6a616c45f08ca 0x1cc2617c7d301ea))) (q (q (w 0x19fc1068c31871a 0x1ea44018b6f051e 0x10fc3e786c10f66 0x30642e786350f5a) (w 0x147460d8c2d17e2 0x1cfc459420d8ad6 0x30a3d4c8e911c2 0x65c5cc8055028e)) (q (w 0x2fc4603405581b6 0xc9406d8055185a 0x83403d812f0262 0x166428e856f0ad6) (w 0x147c06f84de80ab 0x1b342df867e8187 0x1ccc3978c0b0906 0x1bd406d87d50186))))))) (q (q (q (q (q (q (w 0x2fcc09781310f4a 0x8b40f18c2b051e 0x30e5c482d1031a 0x19fc3fe87bd1845) (w 0x1b04602872f0906 0x30c60c85cf0baa 0x167c5c48beb184a 0x4c4079898c8187)) (q (w 0x154061807b01bf 0x1ea45e780558a76 0x19841c840c382a2 0xbbc3698722828f) (w 0x152147c36d041b 0x268a02acbcf02a2 0x23a445985cd06da 0x30c02a83d507b6))) (q (q (w 0x2fc202acbcf0a76 0x157460140c388ca 0xe043fe8c0c864b 0x1b0431a877d0f56) (w 0xc9461685cf1832 0x14742b580c317c2 0x9e41388bcf02a2 0x1e8c3fc432580aa)) (q (w 0x1f563188bfb0f7b 0x300e31b86330e5d 0x120c5e386c10e5d 0x1e8c3e1853f0efa) (w 0xd041d283810faa 0x78c09880f317ce 0x9e4138818d02fa 0x3016601859f08b2)))) (q (q (q (w 0x1f5406183811709 0x30643608a168187 0x30e60180c30b9e 0xe0436087d50b9d) (w 0x30c24187350e5e 0x1f041f340c388b2 0x2f842e88bfb0fee 0x301406180050306)) (q (w 0x544192859f08b2 0x15413c8271179e 0x19fc2df8bc6864b 0x1efc1c086f50e62) (w 0x1eac3e9877d0ffa 0xe0437a8732978f 0x167c60280c2980f 0x1ddc2b781148187))) (q (q (w 0x1f5409787f3180e 0x17442e681e317f6 0x341ea83db0866 0x9e419288570016) (w 0x1560a8805504e2 0x162192c4090bf9 0x190438f4bfb8b7e 0x167c241872e980b)) (q (w 0x18c46044c0d8ad6 0x306e1c083a49813 0x2f2a612ca2b0e09 0x1241ee4bcb858a) (w 0xd1c1bf83a49857 0x2f3c2a380549867 0x2f3e08187ee80ab 0x14544a684f50816))))) (q (q (q (q (w 0x13d261ac10909c2 0x30de270812b01e6 0x4c261ac53b186a 0x2ede03a8be9176e) (w 0x1fba61ac0551869 0x1384091811b129a 0x30e62ce855d14d6 0x1fba61dc56f0b39)) (q (w 0x30f600b8021003a 0x15602a8c351871 0x30323bdc2310ef5 0x15143e78655179a) (w 0x1e843dd87f30a7e 0xea41918b950ebe 0x1e5c3e14bcd874e 0x2fa460c8bbd038a))) (q (q (w 0x64411b81e5185a 0x7aa5dec3a9179a 0x13ca5e6c19700f2 0x18d42e684e107ca) (w 0x13844b24be98c62 0x30d61c283a6985b 0x17341aa87bd0ca9 0x2ef41ea83db0866)) (q (w 0x14ec2a38be9186a 0xea41d38323172a 0x14523dec05502a2 0x253427a84f31782) (w 0x2f2c5e0c85509c2 0x30e608287f497d3 0x2fa65f48109186d 0x48c08d89f71319)))) (q (q (q (w 0x2ab24fbc53b1782 0x2eac556c36d10fe 0x14ec4fb8be90726 0x1ef63de80550a8e) (w 0x7aa4fbc55d126d 0x1cca5dcc1311772 0x6146154bc186fa 0x30ae090830897d3)) (q (w 0x3cc5fccbf90255 0x16742ae898d186f 0x4242ae8516987f 0x2f6e4608bda9883) (w 0x175261fc7bd187d 0xdb45d54c43831a 0x311e36c8512988b 0x2ee4624c3411291))) (q (q (w 0xd8429387709897 0x2a0c45989490f56 0x1f745c78055172a 0x1204555807b096e) (w 0x5443de85a10b3a 0x312e3de80551896 0x2ac661184571561 0x1e742df87910389)) (q (w 0x79460485d104ae 0x1f8a626c3a7172a 0x117404a84b70eea 0x3c21984b688bb) (w 0x149c09d87810fb2 0x4ac22e814d01c2 0x31340c68be701e6 0x1d403d8ab106aa)))))) (q (q (q (q (q (w 0xe9c1a083231772 0x12045e68b950752 0x1122007c5a10b3a 0x100c28b8119023e) (w 0x15642a88bdb129a 0x215441988c709c2 0x15bc2ce855d001e 0x167461f805502a2)) (q (w 0x2eaa08fcc4b0f7a 0x304a219c9490682 0x11762ae8bab06da 0x11723bac6f50e61) (w 0x15408f859d0866 0x11c42ad411f8f7a 0x19c4513443389ee 0x1e060de830888bb))) (q (q (w 0x1c423dec02107bd 0x1e40de81e50466 0xb140908bb90612 0xc8c1c38385107a) (w 0xea41a083a706fa 0x243402a82d11176 0x2dda388c11f10ce 0x16744a4856f0682)) (q (w 0x1fdc32947d98a8e 0x201433f4ab18f9e 0x1f64622891496ef 0x15602a811f0e22) (w 0x47e1e681470d7d 0x1e820a3c3471835 0x1df2388c27104f2 0x1f661d38357070a)))) (q (q (q (w 0x1f3c0a387110752 0x1bb42a1853d181a 0x9e413880c29757 0x9c45f88bc68187) (w 0x30c28e856b04f2 0xe145de40c39756 0x2eac2a280c3074e 0x22dc47988c910be)) (q (w 0x2aac10987d88187 0x232442f8949182a 0x15842d0848111e6 0x1f6602a88ef0b3a) (w 0x2eae34181d30bfd 0x3cc3088be713c2 0x16f42df813111e2 0x17542e6818d03c6))) (q (q (w 0xa0c5f787d708ae 0x15bc3ec88fb001e 0x16742d084810ac2 0x23d40a888f70186) (w 0x23bc45b88c910c2 0x74400400f80aa 0x30e47a8021002e 0x4ac070807b0ee1)) (q (w 0x2edc079875b0262 0x232442f82c517fe 0x19443e98bcd0682 0x1c0c2b082131556) (w 0x151c2ce85a11292 0x23cc46486ed181a 0x1544778151001e 0xc2c1c983c88427))))) (q (q (q (q (w 0x1be411482990ee3 0x14ec39387230cc2 0x1cfc1b6886111ea 0xc2c1ca83c88faf) (w 0x1f6454a8c208fb3 0xdb41858c1f1852 0x16742b788391557 0x84c47d873f0fae)) (q (w 0x54447b81db001e 0x193c381400f80aa 0x40c5198b2080ab 0x14520a8c94d0592) (w 0xe92109c40b0246 0x301c3be47d7868a 0x2ede0b683cc9643 0x5b408f4bb9855e))) (q (q (w 0x47e39f82af09a6 0x2f225deca0b1261 0x19c43974bc789c2 0x2fbe1fc85169793) (w 0x10b25f8c5471261 0x235a609c6110812 0x2ed260dc4bb098e 0x2ed61878a211462)) (q (w 0x1c82610c44b0ab5 0x15145fa4c3f8df2 0xe741804c458a7e 0x312e0c3821f044a) (w 0xc3c5108a31036d 0x313e3308720989b 0x1f3a628c01d17d1 0x1f4a629c56b0ac2)))) (q (q (q (w 0x28b262ac56b0ac2 0x2b9c5728a9304d2 0x12bc2d04a9382da 0xa9414c822895cb) (w 0x6240c282e898af 0x316e62a872e98b3 0x1ef6201840b0f79 0x1fea62ec5910a21)) (q (w 0x317e4918021003a 0xf7a630c4570b99 0xc3c0074c638206 0x319e270894c98cb) (w 0x1442634c3ed085d 0x10b2635c4030b16 0x10b2636c4d3010e 0x1712637c08109a6))) (q (q (w 0xf421245c58c7a 0x112462e4c71885a 0x312c0a8844f07be 0x319c27082c50426) (w 0xe1c2b787349897 0x312a639c67318bb 0x312e63281db0b2e 0x14544d8815107bd)) (q (w 0x76c625899b0242 0x266e63384e118ca 0xbaa625c10309ed 0x312c1ef4b6996d2) (w 0x319c270840b0832 0xfb4264842698cb 0x1bb449f44c9810e 0x31de18786e498eb))))))))) (q (q (q (q (q (q (q (q (w 0x894296c52d0df9 0x138420c8c6509e6 0x1bf4112844898f3 0x2a9428885330b22) (w 0x2e9410986db18f2 0x31e663384e1058a 0x173c55781dd0d39 0x31f62b7872e98f7)) (q (w 0x31e62e2859718f1 0x31fe20581230a2d 0x31f2640c4e907c1 0x31e263ec6730dda) (w 0x1b9c30a86e50e76 0xc66007899b0632 0x1c1a4cdc39b15dd 0x190c5644c798682))) (q (q (w 0x32164e7800e9907 0x28da643c3870e69 0x292c5184c8992fa 0x322408e81171002) (w 0xa143398c5d1072 0x189430a88f711e2 0x321418c800f116e 0x322627882ee990b)) (q (w 0x1d143128a77001d 0x31ea53bc00f190a 0x23da63dc5bf0ce6 0x151c4778a7714a6) (w 0x15bc5da4a778632 0x1cec1b68aab1072 0x32140ed8a7711f6 0x1a3218cc319001e)))) (q (q (q (w 0xc344464a77892a 0x138463285109557 0x319660b83a6976b 0xffa60ecc1d0b3d) (w 0x1c41004c8580ba 0x120c23f85ee9917 0x34a60ecc1d191b 0xea2647c0d5006e)) (q (w 0x15b42cf4c9184fe 0x324e0e383008adb 0x1d3a64ac2350339 0x19c42f84c978b2e) (w 0x326e1a987049933 0x1bf264ec5690b39 0x1fcc3294c9f8672 0x328e1f781b69943))) (q (q (w 0x329631287450dd1 0x34c06a8037013d 0x329e0848306806f 0x32a62c384b90b71) (w 0x1b92655c67312cd 0x11dc04f4cad8e72 0x33c06a823d007e 0x11de24c8414807f)) (q (w 0x13ea657c73d0e3d 0x196438f4cb18aaa 0x2ccc62b8b5a9967 0x2bea65acaed06ce) (w 0x151c44c4afb80c2 0x32e62b7882e996f 0x1b9265ac73f1969 0x298c2ce4cbb8e76))))) (q (q (q (q (w 0x328e1f88ca2997b 0x6da65fc4a50851 0x17fa660c2ed1466 0x1782661c5fd0bee) (w 0x2c32662c6090b86 0x4743f54b0d84d2 0x138428a4cc7822e 0x332e1be8af89993)) (q (w 0x1faa666cca309f5 0x28da667c1050206 0x762668c2c5165a 0x1a43f54cd380d2) (w 0x3356181830101c6 0x123a66bc6770e5d 0x102421244898912 0x336627084f2891f))) (q (q (w 0x32e266dc0410199 0x5140b54cb9872a 0x15bc5d2882e99bb 0xfbc2794cdf94c6) (w 0x338e66682ec99c3 0x3396183825d03b1 0x1afa673c5550e4d 0x5cc5ae4ce9899e)) (q (w 0x33ae0918cc896bb 0x33b629e855f0b39 0x1dee1ab877b0751 0x12e42d883c50b65) (w 0x1dc45784cef8b06 0xc5c4bd4af18792 0x33c62e186da92f7 0x13d2679c6ed0d99)))) (q (q (q (w 0x4aa67ac4f3008e 0xf646794cf781fa 0x133c2d84cf387b6 0xf6c1ea85cc99f3) (w 0x33f620285fc99f7 0x33fe1ec83d71399 0x1422680c5c30649 0x27b2681c3d907ae)) (q (w 0x6ca682c3db07aa 0x177c27c4d07848a 0x342e1f784f69a13 0x17a2686c4090855) (w 0x126428a4d0f87de 0x18543704d118a26 0x13d423884f69a27 0x10ce21984f49a2b))) (q (q (w 0xe9a68bc6830d71 0x183c3704d198506 0x347630486e09a37 0x144a68fc55309f5) (w 0x19aa690c51100d6 0x1d0c3704d2388e6 0x349e03485149a4b 0x2b1e1ed83d7158d)) (q (w 0x34a6252855d0b61 0x34ae0088019020d 0x251c65885d90dc1 0x34b61f785e0928f) (w 0x2ea2697c35105b5 0x14bc27a4d3189c2 0x41c27b4d338a6e 0x34de1b787229a6b)))))) (q (q (q (q (q (w 0x16ca69cc58502f1 0xaac35f4d3b898a 0x34fe1f784fa9a7b 0x19b261fc659187d) (w 0x13946854d418496 0x35162e185e49a87 0x262a6a3c5870b65 0x34841ef4d498e82)) (q (w 0x3536368871e9a97 0x1ada6a7c2850d3d 0xfbc2124d51892a 0x100c25d861b1aa7) (w 0x355e34286b69aab 0x33626acc493084d 0x139c2894d5b87de 0x357e36a85e09abb))) (q (q (w 0x1b542f28d070bc1 0x3586267842e9a0f 0x2ae26b1c1bd0be5 0x1b8a6b2c95f161a) (w 0x1b641814d678e6e 0x35ae2aa84f29ad3 0x16426b6c1cd0609 0x9bc1d14d6f888a)) (q (w 0x90c0d94d7186fa 0x35d618682ea9ae7 0x35de18681ab13d1 0xe926bccac711c1) (w 0x21c2134d7b86a6 0x144c2098c809afb 0x9843464c818a2e 0x6ac16382e89aff)))) (q (q (q (w 0x25de14889769b03 0x10bc24d80630829 0x147421f4d83884a 0x1240d94d8588ca) (w 0x17cc12c81c29b0f 0x170c4af4d898bde 0x2c2625e8b089b17 0x363627281030ecd)) (q (w 0x720b1c0e302c5 0x1c926c7c4b9098a 0x2b4e36a86d115a6 0x317e491801718bd) (w 0x141a45ac8b505b5 0x18346c54d918222 0x25b62a9896c9b17 0x1b326c9c47f0801))) (q (q (w 0x24e42834d9589b2 0x36662bc83871b2f 0x185443b8ac310d5 0x219c0bf86e70c4a) (w 0x366e1878ab3061e 0x367617580e30fc1 0x287a6cfc3931925 0x190c2e74da186fa)) (q (w 0x2b16562886a9b47 0x5fc30d860b10ee 0x14ec4a44da58306 0x1e7c26d83fe9b4f) (w 0x21ac2f885f30cf6 0x21dc3dd86110f8a 0x1744327864307ce 0x3694366886717c2))))) (q (q (q (q (w 0x24002818102fe 0x21bc42b818302fa 0x4145a540058dda 0x1f1609189868013) (w 0x2b1242bcb691b39 0x484182486f8c32 0x60c0bf886e930f 0x12da437c62910ee)) (q (w 0x1fdc43587df183a 0x167c43b86550c22 0x2e541058183050a 0x5f40bf81e700f6) (w 0x1a445f5859e8417 0x14ec58e42118422 0x1a6434a859b0e5e 0x214c1b6821110ee))) (q (q (w 0x1ec32084610416 0x79c2e885cf0ace 0x3694433800f172a 0x5f40bf886f1096) (w 0x1443e8d9b0306 0x68c0fb8af0801f 0xdb4185887102f6 0x30a400788630e82)) (q (w 0x79a0fbc00510fa 0x203c0be817f00f6 0x21c40bd874116ba 0x21f418581f71096) (w 0x7de0078863000a 0x19044358c990d75 0x369443385cf0c22 0x13540c1817d02fe)))) (q (q (q (w 0x2e541378283101e 0x218c002887d0e7a 0x160fb8853001e 0x1443b82851729) (w 0x212a002c1f710a6 0x288a002c00510de 0x68c0d582290b8a 0xba2007c87102f6)) (q (w 0x7de18682c5065e 0xba411d8a2f040d 0x3a400781f70452 0x3cc002887102f6) (w 0xc140e68935161e 0x2da2007c30d058a 0x81c0fb82290476 0x3c3f081a90072))) (q (q (w 0xc1458789350396 0x14162887102f6 0x3e0798a19061a 0x13e20fbc1111b31) (w 0x14ec26c820b95e6 0x21f437689490d9a 0x21c40bd818113c2 0x8461a0818302fa)) (q (w 0xc1c08b811d0fc1 0x6a410881c70736 0xc3416282eb05da 0x8460078d7710ce) (w 0x84610881f71055 0x97c3f081a903fd 0x71c58783010236 0xb1418687c5000a))))))) (q (q (q (q (q (q (w 0x46c00487e090df 0x217c162830d0f8a 0x3c5a64a238422 0x28cc1144ac5861a) (w 0x1f8427480f1066e 0x21bc5118935158a 0x5ec108885f0f8a 0x3c18682c510e2)) (q (w 0x5ec51682ea8423 0x3c18682c510e2 0x214c6cf821110a6 0x3e162830d0422) (w 0x252429d8ca309f1 0x2d02108cc1f10fa 0x34435c84290bbe 0xfe443b880f09a6))) (q (q (w 0x17cc142828300e2 0x5f40bf8b9503ce 0x214a19bc84b0306 0x3c00283370422) (w 0x15e46cb42118682 0x134c217486f86fa 0xa141f2880f10ee 0x2e542e8807100f6)) (q (w 0x288e0c1817d025e 0x190c43b84cf0d71 0x9744358c190c82 0xe4c43e830103a6) (w 0x5f45118853183e 0x219c0848b0d000a 0x1f84585831910c6 0x2c3c42f81230236)))) (q (q (q (w 0x288e007884b058a 0x214a55ec1d31579 0x9bc0028b0d066e 0xbb4007884b172a) (w 0x36541084337858a 0xcdc60f887d0dda 0x85c0c082eb05da 0x2e5413782c5161a)) (q (w 0x994007884b0306 0x2ba4437882a8423 0x21aa19bcb0d0602 0x203c19b81d30422) (w 0x2e540f3826f00f6 0x424162817d02fe 0x288c587800f1096 0xcde1a089908423))) (q (q (w 0x8461088a47161d 0x219c437c6410b9d 0x1a0c2698abd0d72 0xa141418877101e) (w 0x60c0be8b9504de 0xfbc4334a2390d6 0x1ae421486411832 0x19c443b880f09a6)) (q (w 0xa14141807107f2 0x79c2f985f104de 0x60c0be817f172a 0x3c4258005158b) (w 0x288c108830b10a6 0x14108830b10a6 0x2ffa108c00f1096 0x21c45168109148a))))) (q (q (q (q (w 0x141a511c17b0422 0x13644f8496992d2 0x8a436685f90df6 0x25c3768429002e) (w 0x35c43e80430132 0x159c431816f0e7a 0x45c08e87e112d2 0x19c434081f71056)) (q (w 0x21ac26986b90d7e 0x214c1428ac510ee 0x5ec0c081091446 0x844002818310e2) (w 0x203c0388b9504de 0x5f40bf81e700f6 0x219a021c00f1096 0x10bc1f283ef0ba2))) (q (q (w 0x134c04cc18302fa 0x20ae429828510ee 0x203c0388b95000a 0x5f40bf81e700f6) (w 0x262562c00f1096 0xdf449a409989a2 0x1c92574c30b0e66 0x1bac376887d16be)) (q (w 0x264431856715d2 0x5ec0218ac5145a 0x1c4108800510e2 0x5fc0f3807b101e) (w 0x10e007884b02fa 0xfe42ef8cbf0b3d 0x1b0c5f089cd1762 0x264431856715d2)))) (q (q (q (w 0x21c40bd8a2d1446 0x203c0388211000a 0x5f40bf81e700f6 0x10c320800f1096) (w 0x2f8432c887c8087 0x200a04cc6410dda 0x303433f84b70fbe 0x167c2ce84590e5e)) (q (w 0x10c41548038ace 0x203c0388b95000a 0x5f40bf81e700f6 0x1f82021c00f1096) (w 0xe3c2748bcb0246 0x9142eb82290db6 0xc2c5168bb116d2 0x26443b828510a6))) (q (q (w 0x21c40bd86eb17c2 0x212c5ca8211058a 0x1904021885f001e 0x2f2c09188568133) (w 0x9142ebc229071e 0x28b418582c51762 0x1f860bd821110e2 0x196443e83590e09)) (q (w 0x214c142887717c2 0x2e5432080990fc2 0x10c42f800f1096 0x304c2f8886a8133) (w 0x21dc26986b90ce2 0x60c0bf8853050a 0x6bc2eb47e184de 0x1f841858a2d1762)))))) (q (q (q (q (q (w 0x14162887102f6 0x5ee108800f1096 0x218c1f284d1085d 0x5ec43383190ba2) (w 0x203c021885f0132 0x2e540f3807100f6 0x140c1817d02fe 0x4c2002c00f1096)) (q (w 0x1b64176400f80f6 0x2662708d0a8087 0x166a0bdc6d51391 0x68c0ff417f8a76) (w 0x1bb42b3872e8307 0x175e2a385a08423 0x36020a8c4e502a1 0x2f8a3f0c31706ca))) (q (q (w 0x3f416e480f80e2 0x212e1f784f89057 0x604002882b109d 0x1034300400582fa) (w 0x694103417d839e 0x213e237842e8303 0xc02429c46f0bc1 0xaa410248578596)) (q (w 0x218e18a86e690bf 0x13e2433c3411345 0x3cc53d486b8da2 0xa4e1498a9690e3) (w 0x16ea43bc4930b75 0x1b0c4e6487d899e 0x167a4d1cc0d08fe 0x2b744b44a23894a)))) (q (q (q (w 0xc0408486d70a16 0x1b8253dc567060e 0xc4c65d4ac58c4a 0x1afc24a868e95bb) (w 0xf6c3e84ae98d6e 0x17061ed85c08fa3 0x3342578c4791a81 0xc345a64af3861e)) (q (w 0x2d2e3188d849683 0x2c0a0a8c01f02a1 0x18c45ce4b038616 0x15622c8054969b) (w 0x30825aec74116b9 0x28cc6714b958882 0xae410b82ba973b 0x163c22585928573))) (q (q (w 0x225c04588268577 0x225c04188e68b1f 0x2a8e0718aa28b27 0x2a9428a89b1169d) (w 0x2f860d18c28969f 0x2f5a5f5c5bf13d9 0x34225ebc00501f6 0x1c8c393820d0da2)) (q (w 0x30860108c509827 0x79a628c19b05b9 0x1b8a64cc1c100ea 0xa9c35f4cd1862a) (w 0x171436d42a78cc2 0x1f7e3ef87f699c7 0x16ea684c4730e4d 0x4342844d4189a2))))) (q (q (q (q (w 0x189c6684d8589ba 0x1cbc3b28b9e99a3 0x1436184db09ba 0x9861308a76973f) (w 0x1c4261ec90f1879 0xd041d483a50702 0x4c40798bd705de 0xdc43934d95800a)) (q (w 0x36c5fe4d978cc2 0x366e0028131025e 0x318a6cec10d0a0d 0x369627a8c63820a) (w 0x2b626d4ca150b39 0x8a4f2c64313ca 0x208c00e80170042 0x21de43b85b49b57))) (q (q (w 0x36b61ca8311060d 0x36be28f85250b35 0x36c612882590d3d 0x2d3266bc6c319ad) (w 0x36ce34d869f0462 0x1df26bac2c51ae9 0x17442e784610c8e 0x10245504db5800a)) (q (w 0x35f61f88d7c9b6f 0x36e637985710e5d 0x36ee088857912d1 0x36f608885730a0d) (w 0x1df26dfc7cd0801 0x370600285710aee 0x4ba6e1c6d509f1 0x11642ce4dc58222)))) (q (q (q (w 0x1cdc3704dc78b3e 0x285e0028a169b93 0x2aea09ac0050269 0x144654abb800a) (w 0x276e00289da9197 0x1d52545c0051515 0x143ac4755800a 0x1d9600287648eb3)) (q (w 0x1d823adc0050eb5 0x143d04761800a 0x1e8e00287a28f43 0x1d7a3cec0050f39) (w 0x143cc475f800a 0x85600282148f33 0x2c825ccc0051731 0x143be4b21800a))) (q (q (w 0x302e0028c0a8efb 0x2fca388c0050e21 0x145fe4bf3800a 0x30be0028c2e97fb) (w 0x22d23eac0050fa9 0x18844314005800a 0x22d639b8cd08c43 0x1e82668c60b1a01)) (q (w 0x18342ff4dcb8ec2 0x180a6e6c5c3039a 0x373e616840905f6 0x374647781951111) (w 0x373e30a8dcf157d 0x2fac2e784610ca9 0x8a26e9c1950b7e 0x1b4c37c8305038e)))))))) (q (q (q (q (q (q (q (w 0x91411c86b89bab 0x1f43aa87689baf 0x67c3b0878a8ed3 0x70a6edc02b1bb3) (w 0x20226eec79d0f22 0x240c0108017003a 0x37863b2843e9bbf 0x378e274811b0a25)) (q (w 0xb72238c4711a11 0x11b42134d09832a 0xfa468a8cf50072 0x81401d81fe9bcb) (w 0x37a6369871e9bcf 0x3be07785370289 0xb6416d80311bb1 0x92411f83cc8a6f))) (q (q (w 0x1cbc240869a9bb3 0x4440954deb8cee 0x85c11083729bdb 0xac11680049bdf) (w 0x4ac09882df0226 0x37ce1868a209be3 0x37d62b2855f0fa5 0x109a6fbc2550cfd)) (q (w 0x37e61f884fb0072 0x36426fdc30d0011 0x1b244f64d918af2 0x73430249ed85ba) (w 0x18ec26786b49bfb 0x18fc3904dff8c72 0x182c6964e018c72 0x381631e86391c07)))) (q (q (q (w 0x381e41182af1245 0x210a704c10919ed 0x382e1be839515f2 0x1b6c17e89f70a25) (w 0x18fc70580c309c2 0x18f4228844d088e 0xeac700892b06fa 0x1d7c3dd42fd876a)) (q (w 0x1a740168c2304b2 0x27ec0f585d50d42 0x190c5b1835d0696 0x3a43dc4e0b832a) (w 0x18fc5b482eb0db6 0x1f242004e0d8c7a 0x65461e4e0f8fa6 0x111c15e82dd0bc6))) (q (q (w 0x18f431c8451089a 0x384e25985a09c23 0x34b2703c07b1c0d 0x186c70ac63d0c72) (w 0x38660de83009c2f 0x63470dc3ef0bcd 0x18f431c81e51c3b 0x3862710c8931c3f)) (q (w 0x8740d98e23858a 0x1f6e3ed84b49c4b 0x36e42b3857708b6 0x19cc56489690d3e) (w 0x20aa713c8db0c5e 0x6c44558e19057a 0x77c1f785e71c4a 0x20ae449863d0c72))))) (q (q (q (q (w 0x38844158e1d03d5 0xbf431e863904de 0x20ae1e18893121e 0x369a5f7cbef0be9) (w 0x1d41ff4e1d8682 0x1f240df81e90bea 0x129c2b08c550efa 0x1cbc324864b0646)) (q (w 0x2b244a482110d3e 0x18bc33986ed18ea 0x18e470d4e2191b6 0x1d6c62d4e258c7a) (w 0x70407c86c5095a 0x79416f82d90d3e 0x6cc2aa80251bbe 0xdb438f83411156))) (q (q (w 0x111c31f821d1c02 0x18e43178451089a 0x19cc0c6889311b6 0x1a7c2cc8e2098b7) (w 0x388637686730e5e 0x1a7c2ae84a50b71 0x1bb449181730e5e 0x38846ef4e299256)) (q (w 0x19cc62d892b1c52 0x1134223826f1c4a 0x88c10e82b508a2 0x224c4878e171246) (w 0x192c3be482b9056 0x385e0ec830098b7 0x3844710c0f717f9 0x208c1578e190c5a)))) (q (q (q (w 0x7ac0f2846100f6 0x2fac0ca8c990b9e 0x9bc18c88ab036a 0x171c2f582fd043a) (w 0x20ac36e88930b7e 0x38461fc8bd8836b 0x1344491862d085a 0x1c403d8823055e)) (q (w 0x20ac2e388930bd6 0x65471188aa9c33 0x3862714c1eb03d2 0x240c7148e198dba) (w 0x224c17e826f036a 0xc2c45541b59056 0x38640f581951c53 0x3866415889304de))) (q (q (w 0x2f6434f83f9197d 0xabc491862d0ce6 0x7ac038807b1046 0x22ac0ca8beb07ca) (w 0x9bc70c8ddf0632 0x114444985c70bd6 0x20ac36e8447089a 0x334c18141b5836a)) (q (w 0x31f46ef4cbf8602 0x248c39d87471256 0x1ec41182af0dca 0x6f418381211086) (w 0x9bc0ca81eb03ca 0x30c449882b05fa 0xc4c223844d08a2 0x248a63ec1b5124e)))))) (q (q (q (q (q (w 0x388c37287451586 0x386463e88aa9c33 0x249c189882b05fa 0xb1470b41b5836a) (w 0x190c703492795e6 0x20ac1378c1903d6 0x334c1804c7d9126 0x88c669c2c51796)) (q (w 0x248a703c5eb05fa 0x1ec41182af1c4e 0x4240da889304de 0x7940f581bd060e) (w 0x20ac0ca82fd04de 0x6d670388ab1126 0x31f4703ce011255 0xedc1e18893032a))) (q (q (w 0x6d4714882b036a 0x3f44c082da836b 0x1c841a08aad1156 0x24ac31c82230c7e) (w 0x377c29d8e129057 0x20ac1df87410e4a 0xaa46d586390c7e 0x19cc2238451089a)) (q (w 0x6d415589231256 0x377c259869e9057 0xaa46d5826f0e82 0x19cc2238451089a) (w 0x26060da82ab1246 0x17bc3e9805d0eb5 0x24429384ab0be2 0x1a7c36482c10126)))) (q (q (q (w 0x3f416d8155029e 0xd04556853b1156 0x88c31f87210e3e 0x24ac46d86390c5e) (w 0x36ac137882b1302 0x111c228844d0552 0xaac491892b0ce6 0x188c70a482b836a)) (q (w 0x26065648643121e 0x18f431f84e10db5 0x26044914c7d858a 0x20ac13781b50556) (w 0x20ae0b985ba836b 0x6544c0c0fd05bd 0x30f4195892a9b57 0x10bc702855507ca))) (q (q (w 0x14140f486c700e2 0x5cc2dd85b90aba 0xfe444982b509a2 0x17fc2fe81bd039a) (w 0x8741378dff1246 0x18f419288f50446 0x11440da89190c76 0x30f26ffc447089a)) (q (w 0x2f2c70288ab13f6 0xfe4449850b0212 0x17fc2fe81bd039a 0x1144226844704de) (w 0xc9447a82fd0ace 0x6d448c863b0c7a 0x38661fc86029c2f 0x11446ff8e171bbd))))) (q (q (q (q (w 0x33a6ffc447089a 0x1ec0f44e17813e 0x59c07581449c47 0x36fe3b28dbe9c53) (w 0x14ec2aa89ff1255 0x18f431d8b829c57 0x2c9a5c1c1b51232 0xc2c510892b0682)) (q (w 0x27ec0c688ab1852 0x382c4954e2d83ca 0xedc18587211156 0x9bc71681bd14f6) (w 0x6d448c86390c5e 0x28fa53dc63f05fa 0x181451fc30907f2 0x248c53d8c3c9c17))) (q (q (w 0x1864308860b1126 0x2464228844d088e 0x27ec4554a7b836a 0x224c3058c3d0632) (w 0x30c5c181bd03e6 0x1134223826f14f6 0x29ee0da891908a2 0x182c4918e2d1879)) (q (w 0x6f40f988930c22 0x1144226844704de 0x38aa5c1c1b51232 0x14140898b9f0c8a) (w 0x16ec5e6855d0a16 0x107447a8c3d0b72 0x113422384090c16 0xfe446d862f08a2)))) (q (q (q (w 0x9bc49182b502e6 0x29ec4818223043a 0x246431e8b830c0a 0x1844449863b036a) (w 0x18646ff81b51232 0x29ee0da89191bfe 0x2e0e0da86191231 0x30f40ca832705b9)) (q (w 0x2e0c449860b0832 0xaf436c82c51156 0x18f431d86050602 0x114453d82fd0786) (w 0x6d448c8447089a 0xc9e51088aa85fb 0x6343058c3d13f6 0x6f40f9889303ca))) (q (q (w 0xf0c1df826f05fa 0x114453d81b51232 0x17fc0f9c447089a 0x6d448c863b0c7a) (w 0x6340ca832685fb 0x6f47028c3d03ca 0xefc137889305fa 0x6d448c8a7b0786)) (q (w 0xbf6223844d08a2 0xc9e31d863d16a5 0x6d448c81f305fa 0x178c6c385e0836b) (w 0x18f431c821d03e7 0xefe26e86cc85fb 0xaca53dc53b0b41 0x88c10e86110c32))))))) (q (q (q (q (q (q (w 0x26fc4604b53836a 0x1cf44958359036a 0x18ec31c84d50d6a 0x6d415888c10566) (w 0x17f24dfc223043a 0x200a5c1c63b0c7a 0x27343618939070a 0x10241fc88f50ace)) (q (w 0x240c34880bb0bd6 0x87415882b3137e 0x200e11181b51182 0x26fe02380e507bd) (w 0x381a401c8031705 0x9bc1d4834106b2 0x200a5c1c1b51182 0x159c47a480396a6))) (q (q (w 0x18e431f871e973f 0x37fe1a888aa9b0f 0x33d2703c4e11ad5 0x38be2aa8e2d89c2) (w 0xc9a718c9a70a25 0x37f2401c80316a6 0x389a5a9c63d0c76 0x1cd436085ef0a06)) (q (w 0xab44918673127e 0x200c48c826f1046 0x6d450e88c0855b 0x24641378e26943b) (w 0x14ec4fa4e279006 0x6d41a888c09c67 0x6d4460826f0752 0x6d46b888c09c6b)))) (q (q (q (w 0xc3416283009ae3 0x38d44558d711c6f 0x38e608e87b89ae3 0x7d455b84ef0855) (w 0x35d45108e0d0db6 0x18f431f830d058a 0x3836018819c89df 0x22ac6b8834109dd)) (q (w 0x8dc2e744ef9c6a 0x96c3be4d718466 0x38ee09083069c6b 0x9bc39b8a091255) (w 0x6d410e82b31182 0xc3c37088ab0446 0xf72504c4ef0dce 0x10946368aa518de))) (q (q (w 0x16141ce830898db 0x88c08d8de3059a 0xfc43dc4c6f844e 0x31bc3dc89f30816) (w 0x135443a8c6d0816 0x88c10e82b30562 0x31b60da84ef1206 0x21c20a83f10851)) (q (w 0x31be401844d0022 0x243c5f58d951155 0x7ac0e0818d1c2a 0xf94216807103d2) (w 0x246413788db0c5e 0x10940da88c11006 0x113420a87b9059a 0x385a6cacc6f1006))))) (q (q (q (q (w 0x31bc6ca80810142 0x23d4543884302de 0x1cf449586ed18da 0x18ec48184d50d6a) (w 0xacc1588639088e 0x13bc4498223043a 0x276a636c1b51182 0x18bc4e68b1b09ba)) (q (w 0x4740374c6f91b6 0x1e726cac0810142 0x276c3ad8aaf0cfa 0x36541fe87b901b2) (w 0x6440cb8c6f07f2 0xfc448785bf0ba2 0xac446d862f1c2a 0x159c6038223043a))) (q (q (w 0x246444989d91086 0x230463684ef1006 0x3661f2826f036a 0x27d4272816313c5) (w 0x32406580870f72 0xac426984291b2a 0x1634111821d0566 0x210c2cb8451089a)) (q (w 0x230463684ef13b2 0x23d406c826f036a 0x24e41be8cdc8193 0x1ac4e680190142) (w 0x210c06483f9082a 0x23d42c6856713b2 0x9bc228844d044e 0x13bc111821d0562)))) (q (q (q (w 0x165c0da88c11006 0xb1418f40c998da 0x36618483070197 0x210c1d3837d0242) (w 0x13bc13780c913b2 0x3260da88c11412 0x6d446082c51bfd 0x6743c4879c88a3)) (q (w 0xacc3488ad089df 0x3240da8223043a 0x210a2c6c0c90c56 0x278e1be83871c76) (w 0x210c09080cb0611 0x28741be838713c6 0x32e0da88c10b1a 0xc1418081210739))) (q (q (w 0x7ec4f183a308a2 0x9bc11382230196 0x32e0da88c10192 0x324228c6b11705) (w 0x1ac61be8ca68b1b 0x2ec0fd82ad1c4e 0x163449182b70566 0x6d40648223043a)) (q (w 0x762064c0cb11ea 0x33aa065c06103e2 0x349a0f8c1d900da 0x114421641fb80da) (w 0xacc15884d30196 0x88c0ec806d043a 0x32e40181b50192 0x22aa156c7a31009)))))) (q (q (q (q (q (w 0xea41a083511be6 0x6d446081ed04de 0x299a064c0c90196 0x22ac44980cb86a2) (w 0x1cdc491830f062a 0x1b9c3708a611182 0x7b63b08794836b 0x2652159c4a50b41)) (q (w 0x165c3a886b9094a 0x18e431d80c90dc2 0x224a15bca61036a 0x1b6c15e831516ae) (w 0xd4c15b88f509c2 0x1b9c31f89cf1156 0x6d431e88c11256 0xc5417e42b794c2))) (q (q (w 0xadc17ec90f139e 0xc5444942b78dce 0x273c455835316c6 0x24ac3738a611182) (w 0x240c3a18923036a 0x1b9c17e86e1056e 0xade0c682de836b 0x6d217ec35f16c5)) (q (w 0x7742f8445195a2 0x190c3768a568b1b 0x28263a289231007 0x1b9250ec37d18e9) (w 0x282665d892b1412 0x28265048b231205 0x6d4504861f121d 0x6d431588929413)))) (q (q (q (w 0x2b465258e0094c3 0x22ac0ca835105b1 0xdf465f8927057a 0x29840ed82230e6a) (w 0x187c4878a091182 0x185448c84510ce6 0x249e47a8567036a 0x38c4591c55d0e69)) (q (w 0x27ec0de812113c6 0xc6462e88ab1086 0x249c33984fd121e 0x28244608a61050a) (w 0x185448c861f08a2 0x19143be4927836a 0x32b44814b838c8e 0x320c4954927924e))) (q (q (w 0x11441428919124e 0x18545308a091182 0x6d430f890f036a 0xdca504c313124f) (w 0x2824113821d0636 0x6d449386df1c02 0x249c36f8ad08637 0xc6c4498285036a)) (q (w 0x6d62288a091182 0x22aa18dc315124d 0x11444938a0d061e 0x6d44958a091182) (w 0x368a0dac31b1126 0x253a18dc5bf032a 0x145c47a43738682 0x167c084855d0ace))))) (q (q (q (q (w 0x224c411807b025e 0x1adc314841d09a6 0x18e431d86bb094a 0x248c228c9030192) (w 0x27de1be89f6924f 0x249a504c0450365 0x18e431d86bb099e 0x175a493c9230192)) (q (w 0x18ec06486b9094a 0x24ac3a489030c72 0x298649188c10e7e 0x2b462e88c950b99) (w 0x1cba636c2bf05b1 0xf9a637c56b0cf6 0x2962641c2dd01fe 0xb043ad8c9580f2))) (q (q (w 0x65446d87bf1906 0x329e29e859c9907 0x193c6418c550fa6 0x6545f58c191932) (w 0x1bb463788db0c5e 0xdf41858cd29907 0x22ac18c8567126e 0x243c44989191906)) (q (w 0x298430d86290c22 0x1d2439f89031256 0x248c11188c1124e 0x1bfc1cf8c9694c3) (w 0x325e3af87f29907 0x334e0c8827903d5 0x18a435c84cf0e9d 0xe7c06486390c76)))) (q (q (w 0x320a3a7c1b50dfe 0x1c440f44c83836a 0x236c317876113b6 0x334c5fd80db1802) (w 0x30062df812f0262 0xd4c66ec9e30749 0x7c463e88ab063e 0x349e0da839f0446)) (q (w 0x111c10e8d7d013d 0x35c06a80a1082a 0x23d40fb884302de 0x1c403d88231a4e) (w 0x32422681471802 0x223c9191126 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,828761849185247365),(7,2751627281),(9,117658348609669),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(27,62871669684270893737582734),(31,66800826099900788803485832),(33,950360688592978068),(42,563017030409265229),(44,56631425687559),(66,70124486732194071404748933),(76,15369691284),(82,4746623651983288989274405549965447),(97,981902380337037398),(100,1925297),(101,62126769479721),(108,9150449856153273024662),(111,14765711368),(119,14161494171),(143,5132046387553528776555256953954449),(154,262466865186185465618499887131),(163,8389140539),(168,101167217836179),(177,8191075032088595030158),(188,122060220391559),(189,127558718480548),(190,1044962122310951047),(191,121502545199184),(192,70124486732196270763475077),(193,70124486754715918436475046),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773348927599370608644),(217,810742502202318980),(218,2040043),(219,1026915284316102788),(220,1026919682362613892),(221,1026919682631049348),(225,1324083581899038726),(226,1324114368627269638),(236,1035923583082487942),(246,1328598175166021636),(248,1035946123473518759),(249,71335183677961894102401192),(251,5839003679),(253,118211594215559),(261,8117513229724589768740),(262,77380587498732848476881044),(264,68726859505751),(265,14430126215),(266,1806001728584532012),(304,131957436063921),(327,77380587498735597255950484),(329,62870599741582824055120008),(339,77380587593332631719485585),(342,1652879341253935148),(345,14026547292),(347,90713736257556),(348,1080969475564830864),(349,123160269340830),(353,1801471740275482642),(359,1139534964633067667),(382,563012082606710825),(396,1026920227353051177),(397,4612194981816908029993),(402,1071984270166999255),(403,129208187412649),(405,563012082607079492),(411,12684107807),(413,124258908332187),(414,563017031214342189),(433,936862535100989575),(441,12684009522),(442,138551351550132),(445,67077793366063),(456,8633945526239057166495),(459,60480052568134),(479,549493036447842323),(489,80273342496835),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(511,1468220762757849094),(512,1468229558850871302),(522,1035945575865442438),(537,1135030266031128724),(540,138553766846531),(542,968379483134885918),(543,15053020595190753755202),(545,923326993851793540),(547,581901340000728244639291449409),(548,932334193106534532),(551,986377388634980484),(552,140753663516896),(553,119860593524899),(558,16040583290),(565,127557107761288),(568,1153060606586691772),(571,1035950524204638342),(580,4058707082415199346758),(582,77380144655278989490192553),(583,1044962121573073092),(612,112713230590085),(623,1751949738842415122),(631,262460819671553603842240454660),(662,138555311235258),(667,2028404386586195586886435954900998),(668,9335052421375286984858),(689,53332488708127),(694,53331683303455),(710,4058747620857078947877),(711,1116968032187777040),(713,9150242661430939549736),(736,213861857525859),(738,15436906723),(747,8389402704),(763,1121523314164293729),(765,8389402655),(784,16711983273),(809,13429734148748914294828),(810,13429788193594314162220),(811,13429788191944442740780),(821,1080994217999302828),(822,1135039063399170220),(823,1135037413527748780),(831,13503521126143398363182),(836,131957436235982),(837,131957436235950),(838,131957436039342),(839,131407076245678),(856,101166210342935),(888,68725651243067),(894,138555311210682),(900,68726725247036),(901,563017030409355309),(904,14905446628855839596585),(935,9482711950600864505921),(938,1751936540138848260),(939,7121298997546894991409),(940,1769950938648330244),(941,1787965337157812228),(942,9445602263833815408807),(943,1751958533056086060),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(947,7748447747163028619411),(948,19948751844240868136501252),(950,3252489),(951,3350793),(952,9445602263833614090415),(953,3318029),(954,7382483003),(955,3186967),(956,3252503),(957,68725651284013),(958,262470492037476332793191841836),(959,3350807),(960,104465551245351),(961,3318043),(963,3219749),(964,3252517),(966,3350821),(968,3252519),(969,3285287),(971,3350823),(972,1769972931565568044),(973,1787960941393371154),(974,1783483730447679532),(975,14352044320389790793794),(976,1819512527466643500),(977,1842030525603495980),(980,1157493281471881280),(981,14499618272979467206722),(982,14794766178158820032578),(983,11732683208822041722910),(987,3350847),(988,129202415255684),(990,70730204196258027511496836),(991,3252549),(992,3318085),(994,968375086901174407),(996,3252551),(997,3318087),(999,14942340130748496445506),(1000,224307217989731),(1001,14610298737421724516418),(1002,307042983687456031321362907180),(1003,4362584123),(1004,9445602263833614090399),(1005,262472305868950137102397882384),(1007,2990417),(1008,1031430430090764457),(1010,80273342496875),(1013,756685010740740136),(1015,1026900988382969956),(1016,864771401797632064),(1018,1134987379439861884),(1021,1080944183911415920),(1024,963850593599782998),(1025,68727060865121),(1027,1035908187637710950),(1028,1008886589873487968),(1029,810728206269186100),(1031,1220745),(1032,8634116662475946819734),(1036,106114214781063),(1045,9445746396615688069265),(1051,711649014467035166),(1061,125908847050900),(1063,1067480668794552456),(1065,8560320698774741164228),(1067,104466155503782),(1068,54429382639636),(1070,486444288650321940),(1071,70124818809616195329859720),(1073,16712007849),(1075,1153060607592603709),(1077,138003474841748),(1079,130298906689572),(1080,14764515349),(1083,1153045214430617760),(1086,1153054010859290784),(1091,454900949786730537),(1103,1139534411655708806),(1114,139104932995241),(1125,2150098844208105591415721020260358),(1127,132506520920200),(1129,68915560935102388437680265),(1131,1117012568181407864),(1134,1085493419378278533),(1135,4362510384),(1137,486444289120182308),(1139,1116972980930379896),(1141,77380587633869427754893516),(1171,17181794416),(1177,463924093772251215),(1178,104465954152598),(1179,8389378110),(1180,6308913214),(1181,53332152991775),(1182,1071984270166614182),(1183,67077793439806),(1184,8302039248048467902494),(1185,51682885394454),(1186,16846127252),(1187,77380587629359780612243604),(1188,8389361724),(1189,123709488226454),(1190,14094344325),(1191,4026966066),(1192,5570568245),(1193,14631198875),(1194,1157562001754161216),(1195,9297884160865784561694),(1196,9150310206077084893214),(1197,12950091770787864870978),(1198,140754199969961),(1199,1044962122311188649),(1200,8338793068526037368872),(1201,1044962122311327910),(1202,127008023134358),(1203,8389509214),(1204,60479448473622),(1205,101167016362047),(1206,15101214925),(1207,8389509182),(1208,16912310332),(1209,140754199945385),(1210,140754200436920),(1211,8633945523490613698722),(1212,14765629588),(1213,77380144655277889508679840),(1214,12818325552),(1215,76473782309401008938811440),(1216,4026966052),(1217,16711614633),(1218,9445872508951536042172),(1219,968375086901149855),(1220,103366442524819),(1221,9445872513898734166197),(1222,14765711508),(1223,9445872508401713160340),(1224,4362567711),(1225,633901773306272447823716139170),(1226,6510272592),(1227,62129319952446),(1228,1053947328648847525),(1229,1040432680939151519),(1230,1071984270166769833),(1231,855785096015585430),(1232,1044936279962443912),(1233,53332153081935),(1234,6308978750),(1235,116010826121366),(1236,6308741171),(1237,131407076188334),(1238,77380144857964063808397509),(1239,77380587593332631719485609),(1240,12349366422),(1241,68727664771125),(1242,8389402677),(1243,454896551270359060),(1244,68727664812092),(1245,563017031214735452),(1246,1017935026519163058),(1247,7342691439533838475398),(1248,127556502822921),(1249,8389492796),(1250,138555311251631),(1251,9482765988852080984242),(1252,127558718603428),(1253,1017933926738911410),(1254,53332153090118),(1255,16712007861),(1256,45633759518740),(1257,13540387581146570522690),(1258,2271904730338006202848682145497134),(1259,18611443550928946813736404135912677439),(1260,4362469407),(1261,2150190453584585897409895756611588),(1262,623994323983129723818510745796),(1263,623994324093810174514053849224),(1264,9335106447525834768546),(1265,8670938089729584275519),(1266,563012082606768164),(1267,103912238432364),(1268,101167217803412),(1269,9335097462319832735940),(1270,3726548576803800514580),(1271,70729244825941959299481748),(1272,137454121795771),(1273,1044949475913769093),(1274,6510313559),(1275,14966841469),(1276,16845889630),(1277,454892702644117542),(1278,4362510367),(1279,8389492828),(1280,1139534965237235890),(1281,486444289657053225),(1282,9445818464106941382829),(1283,5192920853161189796119410466488524),(1284,810742502202318997),(1285,8389402718),(1286,563012080190791721),(1287,62128917299217),(1288,8389361717),(1289,2751643665),(1290,117658348167263),(1291,302091223419751159162976346156),(1292,1237012),(1293,563017029805252677),(1294,105011749986407),(1295,8389140542),(1296,103366442524836),(1297,14026547294),(1298,579425762190514891892708401302),(1299,12818792558),(1300,136901345706132),(1301,67627213692996),(1302,8633945525140149616802),(1303,1122324),(1304,136901815607429),(1305,828761849185280148),(1306,136901815607460),(1307,136901949825174),(1308,9335097462319832473764),(1309,454899300049428500),(1310,67076719566910),(1311,7342659923133277651031),(1312,58337681405931764137058449),(1313,1126004373065261210),(1314,1220630),(1315,1237141),(1316,62126769553449),(1317,12684107824),(1318,1121513967375269952),(1319,434184),(1320,1044961022799282309),(1321,68727060865116),(1322,8389402711),(1323,68727664902241),(1324,3556835333),(1325,68725651243059),(1326,563000534983155732),(1327,104465953898547),(1328,15771500608),(1329,963862685744357416),(1330,16779067539),(1331,62126769537065),(1332,1040437078246555688),(1333,14899929238),(1334,35738154770449),(1335,76169411045734638519992468),(1336,138551351550127),(1337,54432335847494),(1338,1008885487810977801),(1339,131957436063918),(1340,1044961022799618212),(1341,14831853648),(1342,130299712094256),(1343,1044949475913932933),(1344,14430011540),(1345,8389140528),(1346,999901932284960910),(1347,67076048298015),(1348,59380406312996),(1349,2048766033420227578026672261546020),(1350,117658684211351),(1351,60480052420678),(1352,495452589698629654),(1353,633896029395834130855070261393),(1354,9445872477612233072813),(1355,62870636662092569238446216),(1356,67077793439838),(1357,8301827546427839053960),(1358,614087781132905173920030982280),(1359,1044962122512515238),(1360,123709756727494),(1361,118210788761747),(1362,14430027923),(1363,1117010915222388856),(1364,563009333827960868),(1365,1026922432013565992),(1366,869298644079460476),(1367,60480052568102),(1368,2271899778577775274351287710793772),(1369,16711983288),(1370,8412562077158187901096),(1371,109413756452999),(1372,131957435981998),(1373,33551491928950896100589612),(1374,1071984270167023791),(1375,16711999672),(1376,69521019982594984262156422),(1377,62129320009766),(1378,17181909233),(1379,7584145475),(1380,62129655570480),(1381,67627347927110),(1382,1153045214430601376),(1383,1153060607928934560),(1384,88255311515560969450618884),(1385,626468994951359375908892221589),(1386,5192893616363044919269152202686623),(1387,9445746393866908729503),(1388,563017031214735420),(1389,1071983720075149383),(1390,16980582593),(1391,1135024764445753439),(1392,101167016493079),(1393,13154549853),(1394,53332488593425),(1395,633896029395852146902847185041),(1396,77380144848956866029813934),(1397,1130506872912519316),(1398,633898146528692006746722680992),(1399,1040435979876712623),(1400,138554573168781),(1401,136901949825159),(1402,846777897163235461),(1403,9445872513900143747260),(1404,68725315715103),(1405,1044962122310688903),(1406,1022420481855627428),(1407,1022418282630906004),(1408,9445818464106740195504),(1409,77380144839928223009882272),(1410,1040432680938946695),(1411,77380144655275690485457056),(1412,8781650092015765151889),(1413,8449437547608159715461),(1414,131403989008559),(1415,101167217893526),(1416,626473528607488225424522363030),(1417,1044962121102721159),(1418,101165136601127),(1419,1080943079768596521),(1420,9445602261634188050582),(1421,56631627399206),(1422,1139540462862303355),(1423,68725315739679),(1424,2150168177918171692144604718940204),(1425,14966177854),(1426,9298239956233342033961),(1427,68727060865084),(1428,8855464055267173736489),(1429,5192876282482411811793592086970527),(1430,855785096216764551),(1431,139103322128532),(1432,1085495068914893005),(1433,9335106449725394895010),(1434,138551150149807),(1435,1071984270167023814),(1436,869295894293635222),(1437,8855301925678172479529),(1438,1135033556780195901),(1439,77380587570812985120686244),(1440,99517144924293),(1441,136904298733749),(1442,2039977),(1443,1080990366486618164),(1444,62126769553425),(1445,15053034108739421585474),(1446,307042076661112988414421516332),(1447,7932991765587738935428),(1448,633901773896658357116427010258),(1449,129208120033449),(1450,62125158727697),(1451,454896551270432809),(1452,633896029395852146902847193233),(1453,9445602261634255282336),(1454,76473192180267822750122129),(1455,14831853662),(1456,120960373129285),(1457,4612194980714644938793),(1458,16040017982),(1459,1130530513351917630),(1460,846777897163571333),(1461,213310356627460),(1462,2150185509078721687470102641188901),(1463,8187682863),(1464,62128917282893),(1465,1080994217999302821),(1466,633901773084911518939671339176),(1467,15053047628335000698926),(1468,1157561459784024129),(1469,8633945523490613641361),(1470,1130521718064070718),(1471,495455339417157668),(1472,5111781310923520682971924176175264),(1473,2292182188181463838263381710028846),(1474,6510305342),(1475,123314603042287727034376258),(1476,6308634671),(1477,508967237811044429),(1478,138003139313814),(1479,8389484636),(1480,65541),(1481,7584178224),(1482,138553499295951),(1483,8412584580857035210768),(1484,25994340227052891329839108),(1485,15089990630237180117022),(1486,8117396154281387950228),(1487,129206978355295),(1488,869295895098941590),(1489,968380035106226335),(1490,118210453479583),(1491,104465952989204),(1492,16980263117),(1493,1085495069049110703),(1494,794715),(1495,120960373399685),(1496,106115490029732),(1497,633901773896658352168154661036),(1498,1049460773397897378),(1499,77378373754336014173986961),(1500,77380144655278989489987729),(1501,1153060607593251003),(1502,1135043453593067614),(1503,15053052129185513480258),(1504,12818792542),(1505,1026918033095172228),(1506,99515802632259),(1507,15503966423),(1508,16040018014),(1509,106115624247446),(1510,55528558764037),(1511,8412530531066719535204),(1512,8389361723),(1513,1139547059596288120),(1514,6510215199),(1515,222655533981702),(1516,62129320009798),(1517,981897982156210240),(1518,7121289988699447361695),(1519,67076518010911),(1520,1139516820744937641),(1521,1220616),(1522,68727060791341),(1523,103366241058964),(1524,108312969494662),(1525,463926291520200745),(1526,307042983687519092713074475052),(1527,8191322725117680476198),(1528,1135043453593067613),(1529,277330607695589446404865884176),(1530,277330608654923736974124138512),(1531,72539681652918763341316112),(1532,14899929108),(1533,56631627014151),(1534,342311506240749574),(1535,106115490029716),(1536,71028192386537948566593544),(1537,876638),(1538,1153060609606778989),(1539,6308765755),(1540,7181475876),(1541,32038858743756181790359570),(1542,8188076111),(1543,14899929247),(1544,1135025313731870844),(1545,77380587539282837779161236),(1546,68725651284027),(1547,56631627227183),(1548,59380540940324),(1549,1117025213370474616),(1550,56631426293839),(1551,139101174407316),(1552,8634058124478226407589),(1553,178126320082948),(1554,563009333827764284),(1555,59380540940356),(1556,139101174407332),(1557,968378385436033183),(1558,15503909014),(1559,262470492037476332790708486148),(1560,96114104160348151795269662),(1561,68723839295519),(1562,4362469423),(1563,14899929237),(1564,9297974246605583335548),(1565,6510313503),(1566,1026940575633997924),(1567,9445872508951535780027),(1568,118210788319255),(1569,90716957876292),(1570,277330608913232198850987966480),(1571,122060220555414),(1572,12684599388),(1573,115461875736723),(1574,9187505472788638302376),(1575,9445872513900143411373),(1576,454892702778163205),(1577,14942340134597927993410),(1578,14610298741271156064322),(1579,8892384591956164354210),(1580,103366442524835),(1581,20771479616327491572077834781940203566),(1582,60479649619999),(1583,1080983771162443888),(1584,486444291670548557),(1585,896315842521899142),(1586,463926291318947887),(1587,14429888645),(1588,1044949476517675141),(1589,118211594543263),(1590,32989308690468),(1591,67077122302031),(1592,127557309087877),(1593,508963389251788831),(1594,68727060881470),(1595,17181909173),(1596,103912238432348),(1597,508966138433806377),(1598,15772344501),(1599,14899929223),(1600,8523395679379461947524),(1601,1157554305239883841),(1602,1468220762757849127),(1603,60479448293407),(1604,8154348193072454975652),(1605,8560081976655523119113),(1606,56631426162767),(1607,7674638256168252850309),(1608,35738154803217),(1609,855785096216961193),(1610,3557105669),(1611,1643872141999194156),(1612,56627600588807),(1613,563017030878896181),(1614,53332488675359),(1615,138555311210687),(1616,14315177864286972772396),(1617,108313439436965),(1618,136905372475576),(1619,68725987065947),(1620,1153045213557817503),(1621,68727060881502),(1622,139104932864184),(1623,9335178533710866424028),(1624,139103322013844),(1625,9445872513900143747292),(1626,76473450475217251330179232),(1627,1134999471584419880),(1628,7121303492346201759784),(1629,139104932602040),(1630,963862685744332840),(1631,8486358059002610696360),(1632,68915560935102388437680260),(1633,9187550532977523703905),(1634,1121526065091354820),(1635,756692158707171368),(1636,14430027926),(1637,105011749773343),(1638,990886487297138836),(1639,815243901531111464),(1640,130857387729111),(1641,454899299512557576),(1642,57430765635247113562521640),(1643,62128715882575),(1644,14765711556),(1645,53198824209243672341971077),(1646,8670938089729584275516),(1647,7121258456349928054824),(1648,15369732306),(1649,1126026365982359730),(1650,69520245219348836665966726),(1651,1153060608667295932),(1652,9445818463007429894320),(1653,14430027911),(1654,68725987041367),(1655,8302025743298712838329),(1656,1126026915805282482),(1657,8389156914),(1658,14765670533),(1659,434198),(1660,1153054010859307228),(1661,7248584771),(1662,1071984270166999247),(1663,6510272579),(1664,1071984270167023831),(1665,5839020054),(1666,55529833930793),(1667,70126147096801536703266948),(1668,454892702778335252),(1669,15369650324),(1670,1044962121572974728),(1671,129757943210148),(1672,118211594543254),(1673,17181909223),(1674,14094540948),(1675,72846488539946319787458735),(1676,35738288988177),(1677,140754200436967),(1678,140754200355045),(1679,123708817047700),(1680,122060220809351),(1681,1080994217999245484),(1682,136905372795105),(1684,1153045214429700177),(1685,12080816263),(1686,129757943210210),(1687,35737685082132),(1688,16980304077),(1689,14698111124),(1690,945863685968117892),(1691,9445872513898734166189),(1692,123709487833223),(1693,1013431976714674336),(1694,77380144848956864553558185),(1695,15369732244),(1696,1153045214430232721),(1697,15369142419),(1698,1044962122512498852),(1699,8302025739450421870751),(1700,9335178524913699397813),(1701,67103316034428948330987652),(1702,1153060608667254995),(1703,508967236401635369),(1704,77380144848956864620781744),(1705,127558718456006),(1706,132506520838351),(1707,77380144848956864486310063),(1708,1004416529646256264),(1709,15369732311),(1710,122060489285782),(1711,1062977070777917636),(1712,1085495068646211720),(1713,91816133935174),(1714,594283460735034212017086283945),(1715,1139547611097530552),(1716,116011228922006),(1717,139103322128580),(1718,1040432680939102358),(1719,1008928925903593630),(1720,55531914371117),(1721,810740302977540228),(1722,103366241099924),(1723,125906229469332),(1724,16106971203),(1725,68723839320117),(1726,114362498031749),(1727,131957436039345),(1728,8449455565305607004329),(1729,8818588628804915822788),(1730,5839044627),(1731,140754468823260),(1732,10847149439983603220486),(1733,127008962560169),(1734,99516138307731),(1735,1053966022494265479),(1736,5839142943),(1737,1468229559052197894),(1739,9445872508950931742893),(1740,47833118138390),(1741,41786072432646),(1742,51682885648403),(1743,869295895099072681),(1744,12818817089),(1746,8117513257767505510534),(1747,14832083004),(1748,117658348167260),(1749,55529364168745),(1750,869287647956426902),(1751,53332421533776),(1752,62127776063527),(1753,2515298598550835422096582739853378),(1754,18777495625973433720823837405930176548),(1755,127008694296791),(1756,7382720599),(1757,7382687775),(1758,50033618206751),(1759,30830486412040401280090116),(1760,262472003526792244406432153644),(1761,124809335308436),(1762,5838725128),(1763,6510329933),(1764,139104932995304),(1765,262463237744553761983627837444),(1766,130857387729065),(1767,136905171460311),(1768,8412679160296561352741),(1769,901257829432699492432431382569),(1770,626473528607488220476518711446),(1771,8892402627796626940069),(1772,9445800424966601416864),(1773,247607956756593339174916005894),(1774,32038674249289998237229062),(1775,1008926177124515936),(1776,262470492037476332790507159556),(1777,14899929235),(1778,115462479855749),(1779,8560118009301034123397),(1780,1153060608667254963),(1781,67077793480783),(1782,5838725140),(1783,105565801316527),(1784,262469584900317699310814085140),(1785,103366241099940),(1786,119687567288493311217205314),(1787,13503521126143398363185),(1788,120960239321221),(1789,99517749076101),(1790,1071983720075411625),(1791,129204696391741),(1793,129757876101346),(1794,15772475621),(1795,139103322169540),(1796,1237045),(1797,589329282504707858800415850583),(1798,10773132750418941878293),(1799,262474119257666047147430658054),(1800,109408991109221),(1801,62128917282833),(1802,15772483813),(1804,1071984270166507591),(1805,129757741858980),(1806,14832607357),(1807,1058471809735008294),(1808,342311508388257798),(1809,26391030841361),(1810,15772459172),(1812,549711270910478344857154936974),(1813,129207717568620),(1814,14765711493),(1815,139103322169477),(1816,999917327125627030),(1817,14831853655),(1818,2251609936497372893390938420232236),(1819,104465752727718),(1820,1058433333741109380)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11360e083fd1635 0x184448784471205 0x240c26786b90c36 0x18e431d874f1906) (w 0x249c53089230192 0x300403d8c44888f 0x159c4fa8c070b3e 0x16fc60e88db0c5e)) (q (w 0x184448c861b121e 0x18e431d80c90d72 0xd4466e474f9246 0xc64455831f03e2) (w 0x186c308874f11ea 0x18e4111863b0d72 0x2984449839f0192 0x111c495873d1206))) (q (q (w 0x30ba3a7c1b51246 0x4c402b802f08ce 0x1ec06280c703d2 0x208c28e856b0506) (w 0x129426985a10b3e 0x224c46d862f0e9e 0x24ac39e890314c2 0x1aea017c923088e)) (q (w 0x18e431d802f099e 0xbc22889230192 0x14ec06f402f9246 0x18bc6178bf880af) (w 0x15ac2ae851d11b6 0x243a062c56711ea 0x117c2328e15184e 0x15c03b8073018a)))) (q (q (q (w 0x159c47a83251232 0x134c2d0859f1046 0x18ec31486b9094a 0x240c064863d0c72) (w 0x15e491892b0e7a 0xbc02b86290d6d 0x18e431d8923088e 0xe043ba402f8192)) (q (w 0x11fc66b850480af 0x18fc2aa8724818b 0x240c1d483410c72 0x31e0178893050a) (w 0xa140638a831255 0x1c7a063c02f1126 0x18e431f87410aaa 0x15dc66888f481bf))) (q (q (w 0xb9c5ce44478c76 0x22ac5ee830b058a 0x119e03d84b488a3 0x1d3e24086770d3d) (w 0xbc3218e05121d 0x18bc2a0877c9247 0xc8c22c836111b6 0x248c38187050d42)) (q (w 0x1cbc48c86790cee 0x24ac37689371532 0x249e01788c101be 0x19cc491c9231231) (w 0x3f40d04a61805e 0x119c09881eb0062 0x2d2c3d5878d0fba 0x2e7646d862f0a3a))))) (q (q (q (q (w 0x15d4600c7b10719 0x18bc622c77d0f32 0x95c70f4c8391b6 0x2e744a483231906) (w 0x243c530896f0d3e 0x24ac321864b0c92 0x249c3a788c101be 0xbc4498903018e)) (q (w 0xd341b0877c94c3 0x1a8428e867908b2 0x298438187050d3a 0x236c31789270e9e) (w 0x230406f892b0dda 0x249e0178903018e 0x38940c682d908a1 0x1df419483891086))) (q (q (w 0x18bc4a4853b0a3a 0x9f413980c911b6 0x1924143882302e6 0x1cbc4b78643121e) (w 0x24ac37689270d2a 0x240c06388c101be 0x1d82228c02f1126 0x3112530c13100f2)) (q (w 0x236c31784510646 0x1cbc324827d04e6 0x249c34a896f0dda 0x31c46080df1256) (w 0x1146449802f1206 0x17d468581e117c5 0x111c47a891909c2 0x1cbc2288577090a)))) (q (q (q (w 0x1bb43218695121e 0x240c46080df1256 0x224c0638927005e 0x1bb42a08702888f) (w 0x114646080df1256 0x1e8422885490f9d 0x236c31789370646 0x1c0c6f5827d04e6)) (q (w 0x37c49586ed0e0a 0x1146449802f1182 0x11442ae84d10b65 0x208c0b984471c56) (w 0x31c4608927050e 0x31e481802f1126 0x25fa223c25703d1 0x11942d04451895a))) (q (q (w 0xdec0c787a29047 0x1b1415f8b8705be 0x22ac1b98bad01fa 0x1c943a98341155a) (w 0x16742cf853b1b0e 0x18e431782230c7e 0xbc2cb869111b6 0x24620dac92b036a)) (q (w 0x303c4214223978e 0x159c2b788f506e7 0x31c0da837b8aba 0x2a6449141b59126) (w 0x295c1bd86ed005e 0x31e06381b50dda 0x6d6377851d0e05 0x16742cf853d170d)))))) (q (q (q (q (q (w 0x434089876486f7 0x248e03c875a9127 0x141448c83f916a5 0x1bcc26d8a99124f) (w 0xc9a4bfc0c7005e 0x295e48c83278c32 0x243a5a9c45b1592 0x1df448c86451b9a)) (q (w 0x1a7c11b86730cee 0x236c317863b0d42 0x1df231dc0c7005e 0x18ec062835516a6) (w 0x236c317897f0752 0xe041c280c7005e 0x24e433989268c77 0x18ec063802f0e6a))) (q (q (w 0x25fe2aa8d868c77 0x18ec06fc0df1181 0x295a31dc92b1206 0xbc34f8b538ce6) (w 0xc346ff4b9d818e 0x116c32b49e393c6 0x24643398ac9155e 0x2e744f181bd039a)) (q (w 0xea41aa87a30ff2 0xe14063802f0c5e 0x278e49580df0702 0x23d44f183a701bd) (w 0x18ee49589030c76 0x18fc5328e391269 0x37742f8463d8c7a 0x2a644b486c10226)))) (q (q (q (w 0xe0452b89e38ce6 0x31c0ed802f0c5e 0x24e44f1892694af 0x76c017862f180e) (w 0xa0413a8a57018e 0x249e49580df005e 0x29aa4f1c30d1269 0x210c52bc1210b0a)) (q (w 0x2d4c39a4b9d870e 0x2e740178b53818e 0x303e117877c973b 0x249c47a8b9d01bd) (w 0x37e49589030c76 0x31c1938cab1231 0x31a06fc02f01be 0x8c434d4327864e))) (q (q (w 0x70c3cb8b870d3e 0x17bc12b805d1bba 0x1b0437986f50be2 0xc9c48c8a990ce6) (w 0x31c0ed88db0c5e 0xbc5a9802f01be 0xc9e18883ce81bf 0x370422c84650d35)) (q (w 0xe141c083a90502 0xbc46d862f0e5a 0x13444f463b81be 0x3cc07f80f70eb6) (w 0x236c31788751be2 0x155431c87250682 0x37ec31e48758c7e 0x21d4455830d058a))))) (q (q (q (q (w 0xe041d482810f3a 0xbc317837d070a 0x37c2bc8843018e 0x155431c87250682) (w 0x25fc3a088c10c7e 0x1d041a088c1074a 0x18fc2aa897f0e4a 0x18e6481892b0c72)) (q (w 0x38bc6f18d210f71 0x157431c88f509c2 0x18e6481892b01be 0xdca31ecb9f01bd) (w 0x18f406f855d0ade 0x6344f243738c72 0x35dc1768341121e 0x31c18682c51aea))) (q (q (w 0xe9231cc02f06e6 0x72c183863d86fa 0x4ac3dc810906b2 0x18e46fd80f30206) (w 0xdcc063830d058a 0x2064421463f9156 0x40c09587b90222 0xb1431c8dfb01e6)) (q (w 0x22ac31f88c1018e 0xde41e3463991ea 0x116434d463f872a 0x25223dcc6490e06) (w 0xd4c1d283730c76 0x18ee31c837311ea 0x15e442181710c7d 0x87431d88c10622)))) (q (q (q (w 0x37c06380c9044e 0xdcc47a89030dfe 0x2462064c63905a2 0x4846b689e3143a) (w 0x31c017830d058a 0x31f406440c786e6 0xe243dc877c843b 0x236c317872d0716)) (q (w 0x15ec1b986ed005e 0x88a113c0df0aea 0x484421822718ea 0xbc06f855d14d6) (w 0xdcc376833d06e6 0x87445580c9005e 0x23d40638842805f 0xbc06f85670ade))) (q (q (w 0xe141c087a0818f 0xbc4da83728193 0xc9a017c0c71156 0x63c46540c7872a) (w 0x6f42fa40df85be 0x88e36085f0843b 0x1df2113c6731532 0x2efc2cf43278906)) (q (w 0x18be2a18ae486e7 0x18e612b825b0be1 0x4b231dc4a5084d 0x210e03a863f8226) (w 0x1004029805d03d1 0x1e063c081e490eb 0xea4455c3550191 0x236e3b080c89183))))))) (q (q (q (q (q (q (w 0x224c3b283fd0a11 0xb0e16186cc91eb 0x259a290c5210d99 0x15dc2828903890e) (w 0x230646083a6921f 0x2ae2481c4851205 0x1944382491984d6 0x7ac12881c4924f)) (q (w 0x434095492b83ce 0x278e1be896e92ff 0x14244f2c05d03cd 0x2dd2572c11300ea) (w 0x1cba5a9c36d0e82 0x2e7e3928b9d8dd6 0x2f741e887411075 0x2ce2622c36d0616))) (q (q (w 0x248259cc8490616 0x307c48a4c7d8d36 0x18dc64d88be9907 0x1c444604cd78c62) (w 0x349e12d838c99bb 0x361e1a7819905bd 0x2aba493c357124d 0x133c2124d9583ba)) (q (w 0x186c35f4da38c22 0x37fe14384b49be3 0x1df2700c2851725 0x265a702c3fb037e) (w 0x2c4258ac227162a 0x75c3004b11805e 0x1c8c4fc83ca9c2b 0x1bac5e0830293f3)))) (q (q (q (w 0xe4c0c382289783 0xbc1818305071e 0x8343208c429c2f 0x27fc4944c438e4e) (w 0xd3c16f4e1f8c62 0x1bd45ef4e25831e 0x389e33c873497bf 0x1cca050c0a100dd)) (q (w 0x1e72715c6f50646 0x17a271cc27d04e6 0x31b271dc6590c36 0xe0c3ce4c6d8696) (w 0x37fc34d437f86fe 0xd0415b8b3e8707 0x38f61a082b69bff 0x37fe32c8dff1309))) (q (q (w 0x22e24f2c05313c9 0x35ca71fc73d0e7e 0xc026b9c5e70082 0x7a2720c189030e) (w 0xd6c16f4e4380e2 0x30a44514e45831e 0x22b2723c9091172 0x7aa724c8a30e7a)) (q (w 0x1b3c2f04e4b846a 0x393e33381b29c9b 0x8a2728c1490749 0xbc0524229805e) (w 0xe460178390814b 0x2892408c02f1021 0xbc4ee4a25805e 0x28b60178a2c93bb))))) (q (q (q (q (w 0x2b52503c02f140d 0xbc5814ad5805e 0x266601789989607 0x2b9a576c02f15d9) (w 0xbc5954ae7805e 0x2cce0178b329657 0x27ba4f0c02f13c1 0xbc00b49ef805e)) (q (w 0x2d660178b58802f 0x2dea4c9c02f1325 0xbc00e4b7b805e 0x860178020803b) (w 0x2a4a08fc02f023d 0xbc62b4a93805e 0x32d60178cb498af 0x2d723dec02f0f79))) (q (q (w 0xbc4bb4b5d805e 0x363e0178d8e92ef 0x3752610c02f1841 0x8d40d0402f805e) (w 0x37563a48b028343 0x202a729c26f078d 0x4741834e55802e 0x396614286a09caf)) (q (w 0x96612c825712dd 0x1fd272dc6610ea5 0x363c00b8e5d8042 0x201a72fc4c50972) (w 0x398600b8021003a 0x28b2731c2ab018d 0x7472a4e65838e 0x19742f14e558042)))) (q (q (q (w 0x25da733c61d034e 0x843f54e6986ce 0xe3c4bb4e6b802e 0x2d6a736c3d10796) (w 0x39b41b38b3312ee 0x35163068d4496b7 0x397600b801d1cb9 0x39be1a1834f0f41)) (q (w 0xbb2738c1170fdd 0x1742739c189030a 0x18a46744e758b7e 0x61c54683049cef) (w 0x39e6039812e951b 0x39ee14a82a10451 0x37ca73ec11119ed 0xe641144e7f8356))) (q (q (w 0x39a406343998736 0x167c038863a818f 0x2b4037463b8262 0x90439340ad8392) (w 0x3a0637785289cd3 0x3a0e26786290d79 0x3a161a7819905b1 0x8a2735c01d1cd5)) (q (w 0xb146b64e87871e 0x3a2e0e683009d13 0x3a0a746cc1f1211 0x3a3e15586291b06) (w 0x3a460c28c2910fd 0xc1c08e81170fe1 0x35d44f081c70736 0x395a749c8551682)))))) (q (q (q (q (q (w 0x31c7364e958396 0x262a063c74102e2 0x8a2575c36d15d6 0x1fc40e380e5067e) (w 0xe640178e95060e 0x21546f98b690346 0x267a017ce93058a 0xbc1b889e10732)) (q (w 0x188c4bb82069d2f 0x3a1a74cc1ab0fc2 0x4744044e878726 0x19e43984e9b822e) (w 0x37cc0d183989d3b 0x3a861cd899e9d3f 0x3a8e4f0825f03f9 0x373274fc9e11d3d))) (q (q (w 0x3952752cd8b1572 0xe8a753c5810b0e 0xe8a754c7311bee 0x19e434e4eab96de) (w 0x187432c8e4c9d5b 0x95c5cd4e4d9966 0x379c0dd81fe9737 0x3ac60cf82dc9d5f)) (q (w 0x3ace0e187910fa5 0xf32729c37d1ca5 0x17c448b4eb598ae 0x18d431981bd039a) (w 0x47408b88e69d6f 0x3aee55c85fe9d73 0x3af626283ed084d 0xb145198e1713dd)))) (q (q (q (w 0x3b066cf8a2c9d7f 0xc02751c2e71d45 0xb147604ec39996 0x3b1630b86e69d83) (w 0x28e230bc6170dc5 0x1a0c2ff4ec7834e 0x3b2e2c388d69d93 0x2b2a766c73d1965)) (q (w 0x18742f14acb8ce6 0x28e41144ecf8cb2 0x3b4e22285949da3 0x27846c08afd1da1) (w 0x2bf6101820704ba 0x2bf22eac6470ba9 0x3ab257ec1ab1342 0x68c1144d8196de))) (q (q (w 0xb1e17582f1058e 0x316a768c3fb0a15 0x1b046da4c5b8c92 0x3b5e74888549dab) (w 0x3b6632d83eb0bd1 0x3b6e2a785571ca9 0x3ab2755c3851d55 0x124420a4edd84ea)) (q (w 0x3b42248c42b085e 0xfcc2f44ed18aee 0xf7a76fc623035a 0x4743fa4ab7956e) (w 0x28741834ee1822e 0x3b9616688e69dc7 0x215a64bcc970ca5 0xdfa1dac977076a))))) (q (q (q (q (w 0xa241d4437f8eb6 0x3ba61cd83089dcf 0x16ea752c1cd1d4a 0x131c35f4eeb8996) (w 0x185e18a86169ddb 0x7fa777c1990ef9 0x3782778c185030e 0x18126f0c3fd07f6)) (q (w 0x2ae44af4ef38dae 0x3bde34887529deb 0x23143a08567120d 0x3bee089812a9df3) (w 0x389e3d080c91c4d 0x211a77ec387132d 0x1dc4494eff9bda 0x10fc780c12b0262))) (q (q (w 0xb2c76482289e07 0x3c161cc83090dae 0xf22783c02b05bd 0xaac3308f099d0e) (w 0xff45484f0b8622 0xa046ee4f0d8226 0x61476788789e1f 0x3c465e48cc29d9f)) (q (w 0x3c4e39386411405 0x2c5278ac4050c01 0x19aa78bc5070212 0x2ecc4c94f19959e) (w 0x2dec14b82a30df2 0xd0416f4bb3879a 0x1b9618986e49e37 0x3c76180875d197d)))) (q (q (q (w 0x219e16f886710b9 0x10a278fc61f0dc1 0x129c6174f21897a 0x3c9634086029e47) (w 0xe42793c1d31e09 0x3ca639083c90cc2 0x1af2795c171105d 0x19dc76a4f2d8d02)) (q (w 0x2f7c39a87330cf2 0x178472785e49dab 0xfcc0d885e49c9f 0x3cc614883c89e5f) (w 0xfac61084bb0d7d 0x178c2f086f718ae 0x26844bb82049843 0x30fc3678c209343))) (q (q (w 0x307a610c65915ee 0x6b46a24f3381e6 0x3aec3004d4587e6 0x3cde74383009e6b) (w 0x5a40b0858112a5 0x3ce602281b892a7 0x31a610c61b1841 0x2f847434f3b8622)) (q (w 0x3cfe3608a989e7b 0x23f27a0c11301bd 0x39027a1c9051842 0x71c7574f45872a) (w 0x3cec4184eaf8622 0x3d2612780de9e8f 0x3c927a5cc3f18ad 0x3c144194f25880a)))))))) (q (q (q (q (q (q (q (w 0x3d3642a81090222 0x3cb24f5c3eb13d5 0x2d7c3914f2d8976 0x3d4633082289e9f) (w 0x1b3c37c8bab0e4e 0x8ec35b4f538e46 0xa6c54b4f558cc2 0x3d663408cfc9eaf)) (q (w 0x3d3a7adc25d0d6d 0x99c7ad4f4f8ace 0x1cbc1c08aba9eb7 0x2eac1144f5d8e66) (w 0x3c427afc6cf0df2 0x1c8a788c6cf0dd6 0x16047354b9d973a 0x3d8e2c385b09ec3))) (q (q (w 0xe644084f658972 0x1c7c36781f29ecf 0x3dae2538b4c9ed3 0x2d327b6c58118bd) (w 0x1d40974f6f88b6 0x16d45678ea69ee3 0x3dce08687609d4f 0x3a9e6548edb1d4d)) (q (w 0x23aa0f6c1ed0389 0x34627bac71f08de 0x74c7744f7786fa 0x199c7348a389dd3) (w 0x39a66dc877c9473 0xb627bcc2751cdd 0xb146fd4f7b831e 0x3a261868e889bf7)))) (q (q (q (w 0x3c9276cc61b1db1 0x117c5fe4f258c22 0x3b3e0c58ece9efb 0x1f527acc6111eb1) (w 0x136c6de47d58462 0x36fe1eb8dbe9b7b 0x3b02546c1891519 0xc5c74c4ec1862e)) (q (w 0x39b61888e6c9d33 0x283a5adc31116b5 0x31641634f7f8ade 0x383e1eb8e0e858f) (w 0xed2749cc1f1d25 0x18c462d43b58786 0x2e0e3188b8298b7 0x3c2a6f0c3d71bc1))) (q (q (w 0x39cc4f74f0b8e7e 0x2f063698bc093df 0x3a8a017c30d005d 0xf5c7024ea385c6) (w 0x31624080c49c0b 0x36d250bcc03142d 0xc347494db59812 0x3e0639c8d129d27)) (q (w 0x16c26b3c6251acd 0x27827c1c5810a9e 0x3dbc34f4f85830e 0x1c9c37c8f509f0f) (w 0x1a1435e4f518e46 0x15e477e4f898976 0x3e366c186b49f17 0x3b2a7c7c6d30611))))) (q (q (q (q (w 0x125c3464ecb8b02 0x1bc056842d0c06 0xac2037c40d039e 0x8dc34e40ad9612) (w 0x4bc03884288563 0x364c6fa85049f23 0x3e4e3ad87650f9a 0x346a7cac223127d)) (q (w 0x9d43d14f978e6e 0x27841634f998502 0x3e767c18c3c9f37 0x3e7e2a785810b69) (w 0xc0a6a3c4b91a8d 0xdf439a4fa18dae 0x180c36b86710612 0x141c1fc81090c02))) (q (q (w 0x8a27d1c567139a 0xf8a5ddc9e11776 0x3e9600e8021002e 0x36fa7d3c6cf0e45) (w 0x28ec4894fa98aee 0x3eb645788971f57 0x3eb27d7c6110dc2 0x275a7d6cfaf0e6e)) (q (w 0x275e49c872f181a 0xb72433c19510cd 0x3241d34faf8582 0x1d8471280c89f63) (w 0x1e403a8faf074e 0x389c1a183a29f67 0x3ecc0c787610192 0x25fc142807500f2)))) (q (q (q (w 0x24441d1c1310ace 0x3ece51d88d1121a 0x361c16f819b0009 0xd441d283851f6b) (w 0x22444428efb1f6f 0x364c28f85049f73 0x141a6c9c7cb0f9e 0x1f3c6c9851f0226)) (q (w 0x3ef606483a49f77 0x3ece7d98fb91119 0x1e43b088ab074d 0xa1444e88a900ea) (w 0x129c7dd48ab915a 0x25fc45581309f73 0x22b444082850752 0x23f2455cfad1f66))) (q (q (w 0x3eb651d89131f02 0x222c7d9c7390dc1 0x3ecc4514fbf912e 0x22ac7df8fad115e) (w 0x3eb630a88969157 0x3eaa7dfc615115d 0x22ac7df8fad0c2a 0x71602881c49157)) (q (w 0x33327d5c6f711d5 0x393c1228717008a 0xfbc4e486e10bc2 0x3efe30485c31f5b) (w 0x138c46b4fc19156 0x101437c89f11f87 0x21ec55e85fd0452 0x17844e4824513d6)))))) (q (q (q (q (q (w 0x27c630585c307de 0x178432c83a31259 0x24942e1860b07de 0x1146584fc591ca) (w 0x182c1f789c91c9e 0x13042d94fc78b86 0x3f147e389069f93 0x39aa7e0c8ab1f82)) (q (w 0x3eb27e2c5510ab2 0x3f0444b8fcb8c12 0x22ba7e0c8ab0b86 0x22ac2e18fc11f96) (w 0x3f0618986e29157 0x10147e5c3e917b5 0x2e1c216842f0a36 0x1e43b2859f094a))) (q (q (w 0x22cc098807100ea 0x6547d78567117e 0x2040504fcd8c2a 0x1cdc7e688c28143) (w 0x226c30a86e10e76 0x1854370873b1176 0x2b7444d4fcd9156 0x3f344aa8d129f9f)) (q (w 0x1b8a7e6c8ab0dfe 0x220c189873b0c2a 0x1b8c7df8fcc8dc7 0x1a0c35e46e39156) (w 0xabc7e6cb331f7f 0x444423811f823e 0x1294007812b104e 0x159c43d86110b3e)))) (q (q (q (w 0x2eca7e8c897125a 0x12cc413816d1e36 0x1a4443d83950b3e 0x159c77f8913032a) (w 0x10a448c80ce9dff 0xec020859f094a 0xfbc4f889c91c9e 0x1c8a48cc5c30c16)) (q (w 0x32741dc853b10d6 0x4c74388471022 0x1784122816d008a 0xfbc4e489191c9e) (w 0x170c50788270c16 0x22bc43d84fd1dfe 0x3f443488567112e 0x2e1c26d8f9290d7))) (q (q (w 0x25fc03a80790eca 0x24942cf8131095a 0x225c77c85eb11ca 0x2314435873f125a) (w 0x13ea435c6e31156 0xfdc5288919808a 0x2ccc1de8fbe93e3 0x133c43e86111ea6)) (q (w 0x350277cc7410aaa 0x1ec088882712b2 0x241c44b81310256 0x231448387410aaa) (w 0xf3414b89929dff 0x3bfa7c9c3411e37 0x1b8e45586e310d6 0x21ae1d481e305bd))))) (q (q (q (q (w 0x3d4c7ac865f08a5 0x1bdc3938fa70c22 0x159c5e048ab8e46 0xd047e9c7231fa3) (w 0x4ac0848e3310d6 0xa9c7b34fd58262 0x4ac40a810909a6 0x22b43088851001e)) (q (w 0x3f540fb88311faa 0xc0c3698f4e9fab 0xe9c095837d0212 0x3f5414283a90682) (w 0x1c8c124871e9e9f 0x3d9c4fa853b1fa2 0x37b4095882f0212 0xe7c18f8f4f109a))) (q (q (w 0x47a7a7c6e30dba 0x182c51c411f8c22 0x20cc45d8f670b86 0x4ac084811110ce) (w 0x1b7444d8855063e 0x1af43628bc89473 0x22ac1a083b705b6 0x2a5c5994bc98c22)) (q (w 0x20940b68f1b076e 0x2a5e1ca8bc910f2 0x2a5c4088fd11a6d 0x3d4a408c567072a) (w 0x203430882af1f9a 0x2046408882d108a 0x22b4418811f1029 0x167c252881110a2)))) (q (q (q (w 0x4ac03881090ace 0x2e1a08fc00f0262 0x27341ec84db0eca 0x300c2cf84a71b7e) (w 0x1e408688118ace 0x47c42181310256 0x27d429d8a390bd6 0x47e3718ded1e9e)) (q (w 0x22ac1b78f271665 0x3e4c16f48ab8c22 0x2044409802b02da 0x14ec45588950966) (w 0x16742cf804f0212 0xe544bf81310256 0x2204441882f14c6 0x17ac27e811f109a))) (q (q (w 0x2cca08fcded1e9e 0x109254bc3411e92 0x2ece5d983ef0c16 0x2ecc1b783b7006d) (w 0x2ece2ac8405097a 0x2f26456885d1221 0x34de2cb86dd1cb5 0x227444d87611f79)) (q (w 0xd0472dc2db1152 0xaf43698d370e4a 0x28f269bc22b0606 0x1c941a08e5b0d8a) (w 0xdf47e887530cc2 0x38cc7b3822b1a6e 0x1e4421811f0b2e 0x4244d8810d0262))))))) (q (q (q (q (q (q (w 0x1b8c36e831f0256 0x39bc1388fb0947b 0x34de712876110d6 0x20cc41a88311082) (w 0x4ac03c810d147a 0x28f66f688430262 0xe9416d837d14bd 0x220c095810906a2)) (q (w 0x1b7418f8a3d1102 0x268c2cf4a3d8dc6 0x1d942b3843f14bf 0x2384490853f0a8a) (w 0x1e408689f51022 0x17ac42181310256 0x349c3974e258e7e 0xb7471586c51352))) (q (q (w 0x364c01587b505be 0x167c02784a71022 0x4c4095859d1b8e 0x2204531889512fe) (w 0x1cfc71288851122 0x17ac27e8a3d073e 0x21aa08fcded023e 0x10340504a3d86a2)) (q (w 0xaf418440a183ae 0x38962438dbe9a4f 0x136c49c84871c69 0x371c283850b12d2) (w 0x349a71ac567180e 0x2ccc16d8e8703a6 0x2e7a72dc34106de 0x22e25cfc6410d26)))) (q (q (q (w 0x2f22793c555147a 0xe9c3308667050a 0xc0c182837d144a 0x1c9c36886d30c82) (w 0x21ac1a08fa70e46 0x42418f8f271472 0x3ed2435c6dd0262 0x223476e8a2586a2)) (q (w 0x19043308667112a 0x28e6448888519ce 0x9241d28de912d5 0x3d9c2aa8a390682) (w 0x21ac441882f1116 0x4244d881130222 0x34da435c6dd063e 0x1cf471f8901119a))) (q (q (w 0xfa404d847a92d7 0x21742c08bdb0c82 0x5bc45d85b31a8e 0x205c7b38fc709a2) (w 0x25ac3a98a3d1066 0x1b74793831f1362 0x444084807b00f2 0x21ac0988113021a)) (q (w 0xe947bc83a68137 0x1744446496b8192 0xb401588591f8e 0x8ac44a896b0ec2) (w 0x20bc4458f670e7a 0x26c44288911106 0x44408f813110d6 0x4244d88113021a))))) (q (q (q (q (w 0x26e37186dd063e 0x3a9c1d382851c91 0x20543b0816f0192 0x8ac098807b00f2) (w 0x226c45188311ece 0x26c44088a9113a 0x44408681131362 0x1b7418f811f0212)) (q (w 0x24aa04dc12b0dc6 0x3ea428446e38326 0x216636582c11286 0x5a2435c9b11ecd) (w 0x2eca495c5870152 0x15442ac8ddf0152 0x2d641e68f1b055e 0x532157c39510ca))) (q (q (w 0x33c0b0808f0266 0x15646ef84bd0152 0x1742047c53b0aa2 0xb7432286c907ce) (w 0x5a099c19510ba 0xf0c27180cd0152 0x114020886b1096 0x17844e489eb0cce)) (q (w 0x170c1f7860b1c9e 0x2414047813311fa 0x224c3e182af0e7e 0x1c403d8079103a) (w 0x396c466888b0262 0xe5445188650212 0x2722047c1111076 0x13d2066c5c30c16)))) (q (q (q (w 0x299467a8133820e 0x3e3a157c6f709c6 0xf34391899303a6 0x47c047809a8787) (w 0x65406688fc811f 0x1e442c82dd031a 0x28e642185eb025a 0x20ec0b68a750261)) (q (w 0x228c51c8111011e 0x23e08f809b1116 0x1c8c1e181871f1d 0x6240c38308823f) (w 0x20f208fc11f1cb6 0x339c320866710ba 0xe3c4168b330452 0x44408f83950726))) (q (q (w 0xf0e3a085550212 0x6546a08fc7103d 0x1ec03c885905ba 0x15542f583c3025a) (w 0x20c21e1c8430e82 0x21663a081111d4e 0x4b403d8d411029 0x1d042aa83c310b2)) (q (w 0x47c1ca882e8787 0x220409581090222 0x47e3a085550786 0x444417807b1019) (w 0x5cc1e1c1310256 0x26c047811f02e2 0x26e1be8d26811f 0xe9208fc3151d89)))))) (q (q (q (q (q (w 0x23141a882db0136 0x4ac08481cd023e 0x379c12281ba8137 0xd441d2480d83fe) (w 0x26e04d808e90b3 0x28e62a8855911ad 0x28f650c863d0611 0x80253ac2db057a)) (q (w 0x97c1144b599afe 0x2ece0e68a7484bf 0x23c04d811f115d 0x3c1426789ae8137) (w 0x2ea446b4bc9839a 0x2ae2693c6d10dee 0x1b4c2ff895f1dd2 0x34de0e687231f4e))) (q (q (w 0x35fe43e815d19f1 0x185a727ca770bfd 0x18646f346178e76 0xc0475c82cb12ee) (w 0x73418883951b5a 0x9140ff4ec590f6 0x1b4c1d98e870e42 0x7341888d6d060e)) (q (w 0x3c2c35f4f2796b6 0x163c42f4f0b8556 0x3c2c49684b3104e 0xc440ed8995094a) (w 0x217e30b887b039a 0xd9c0bb808b1341 0x7341888b5b10be 0x185c762890710f6)))) (q (q (q (w 0x814259858e90bf 0x1cfc1da892d132a 0x73418881db10be 0x186430b890710f6) (w 0x1b4c6b285fe8b1f 0x217e0e687231f4e 0xc046f3805f1dc9 0xeb41de89a1133e)) (q (w 0x3be442f83671666 0x2d6c2aa81cd0622 0x186430b887b0e82 0x26e047809b0b1e) (w 0x228c2c7ce331ea5 0xd4453a461790a2 0x185e0e6861710bf 0x185c42a858f1171))) (q (q (w 0x4c41378c8a8b1f 0x286478246178752 0x159c2cf84a5135e 0x7345d988511146) (w 0x22e44e88fa294eb 0x37b441849d19136 0x274453a8bb31917 0x163e0e6858f0682)) (q (w 0x34da53ac1cd10bd 0x20c44fa853b1432 0xa040644bb39bda 0xea41d28fbb1acb) (w 0x27d42cf8dc7094e 0xd04762c5eb0ace 0x227445188ad1766 0x2ece2c78a751152))))) (q (q (q (q (w 0x17fc5c3817f1f4d 0x8cc33886790f46 0x1b0c26d82dd0e5e 0x159c7d18e2b0d96) (w 0x22e445f88b313a2 0xd044e8417f9136 0x163c5d988c302fe 0x136c4eb417f839a)) (q (w 0x159c6e38fa30d86 0x29d4454889d1146 0x1d4c0e685eb0d22 0x23c04d817f0dba) (w 0x180c49e8a3e8137 0x24e4397837d0ce2 0x5fe2b38fa30d86 0x23c0e6809b1172))) (q (q (w 0x63424d8b588137 0x1b5c49e82dd12be 0x37022c7c1cd057a 0x3a742e885cf08c2) (w 0x1b1436482d31352 0x35c3678e4e93a3 0x80412282430e4a 0x17fa06bc29f039a)) (q (w 0x2241ef429f9dea 0xb342c7895f15f6 0x257a2c7c1890dae 0xa7a4ebc3e307be) (w 0xa7e0e6818b043e 0x286439e88511791 0xb2c1208228947f 0xd046f78a3d0c2e)))) (q (q (q (w 0x155442881cd1a6e 0x20540b780d68483 0x3ba41be83991692 0x22b442881cd0612) (w 0x5ac157814481af 0xe6c13589530b52 0xb3449e895f1572 0x15540e686d70596)) (q (w 0x28f41a080d684d7 0x904098807104d6 0x15540e68a3f1432 0x35e53a8c8b14ea) (w 0x3c14184845d1ea9 0xb6c15e86c51432 0x73439e8f530682 0x9ae75d8b668483))) (q (q (w 0xb7c16e82bf13a1 0x9ae367826a88bb 0x1c9411f8a2f0401 0x1211fc555039a) (w 0x1c474e812d0226 0x8ec16d82010d8a 0x66c135823f0682 0xe64115845d031a)) (q (w 0xc2477488bb06fa 0x22fc45981cd1d4a 0x1554120858f1186 0x142a11fca1910aa) (w 0x36ec2bc86711c32 0x226c11f88330222 0x26c04781cd01ae 0x1b645a88de88137))))))))) (q (q (q (q (q (q (q (q (w 0xd543d040d78da6 0x35941d4423f868a 0x18640474241874a 0x1bcc294409b8136) (w 0x12135c57109b6 0x2a32294c2df0332 0x396c79345a99e8a 0x322c30bc12b0212)) (q (w 0x31e3a08311018e 0x1c42c78ae10259 0x185c39f83b5040a 0x228a1dac311039a) (w 0x31c0e683b502fe 0x26c18885a90c32 0x1742047c08f09fa 0x1b44657409b805a))) (q (q (w 0x39ba063c65f1752 0xed64b582410412 0x186408e808300dd 0x163e165830880df) (w 0xc0230bc2bf05b5 0x19c41be86050dae 0x142c4b4893907f2 0x2b6c28249538a0e)) (q (w 0x24e639a89390ce2 0x338427d84e5020d 0xea24b5c3ef0aaa 0x27461a782df045a) (w 0x3b4a51ec3e91d95 0x1b445974a3f8882 0x238e0ca88e294eb 0x114c00e802107b9)))) (q (q (q (w 0xed21fbc3f707ea 0x7340bf4adb9f72 0x371c6018ada95c3 0x159c2ce859f0ace) (w 0x2d463098ae095b7 0x186414f806f113d 0xf5c1ec850480df 0x2d9e22d869c96b3)) (q (w 0x141a5d9cfc7131d 0x3f40474bc989b2 0x20c4079806e9917 0x2ecc44d806f83ee) (w 0x34de645808f01e6 0x32bc1248d7f1e09 0x7343098a751ea6 0x33e253ac55510a2))) (q (q (w 0x1d47124d658aba 0x37a6097850b12d2 0x21ac5e08661195d 0x22046b28de90212) (w 0x3ec69b8a75063e 0x23c07985eb01ea 0x155444d81f71062 0x5244fa4a759916)) (q (w 0x227445488ad1d8a 0x3f44330871e9a6f 0x27d4084853b10d6 0x2d4418f88811bd2) (w 0x17ac07a80fb1a6e 0x159c0fb8831011e 0x322c44d8a751146 0x34de0898f7094eb))))) (q (q (q (q (w 0xe9c1aa80c917ae 0x1bc44082850752 0x1d4c456889d1152 0x29d4645889b011e) (w 0x2f5c11580c880df 0x4240898e5110d6 0xc7c4408de913ea 0x17ac07a80fb16a2)) (q (w 0x20c444e88a9011e 0x1a44724856703ee 0x322c44d8a7500de 0x121c26d8bf480df) (w 0x142c509850712d2 0x3d1c451486b8ace 0x29d642885670af2 0x3cec418811112a5))) (q (q (w 0x29d418881cd10a2 0x228c30c8ae094eb 0x1d045d94a7594ea 0x37a4089881095c3) (w 0x220457088a30ace 0x17ac07a80fb14ea 0x22b4037808f01e6 0x2d4445148119916)) (q (w 0x3be253ac8511df2 0x22ac4184ae190a2 0x37a429d81090222 0x214407a80fb0b3a) (w 0x159c53a88810e7e 0x204457088a30bd6 0x1be0478c8b00de 0x263a408ca491101)))) (q (q (q (w 0xf7a455c7391a3a 0xfa427284e308a6 0x13d4202840d07e2 0x292630a842d085e) (w 0x180457d818707c1 0xf420d86d509ca 0x185452484f509f6 0x22ae7cb88aa8837)) (q (w 0x9041aa83451c4d 0x105c70a83e09493 0x106c1f886d509ca 0x2d7c30a84fb09ea) (w 0x22ac451856710a2 0x322c047806f01e6 0x105e12d8a7c80df 0x167c6e380531e45))) (q (q (w 0x15a449d8dbd025e 0x14ec64e441b8222 0x15442ac8e549157 0x1cb45c1869c94eb) (w 0x15c426d850695c3 0x204c050882e96a3 0x204a5d9c2850512 0x221a645c2850512)) (q (w 0x19044714d658682 0x3866659871f11fa 0x221c712c0f316c1 0x3cc27d4e2790ce) (w 0x221c43882de9c9f 0x2dde3d18b7690e3 0x342a728c2cd0611 0x19641f7861b1abe)))))) (q (q (q (q (q (w 0x396e0808c509abf 0x3a9616f82c117f9 0x3aee2a884e309e5 0x309a762ce7d107d) (w 0x3062769c64107ca 0x1b641804ee5832a 0x3be636385049deb 0x3f409580fd1e81)) (q (w 0x38967128a029e0b 0x82e26c86c70415 0x3c8e15583170791 0x3c9e18b81a305d1) (w 0x3c9a644cc890bcd 0x3c8c79483910da6 0x3ca61b682ab062e 0x3d0654a8f4b036d))) (q (q (w 0x3d0203fc07f0149 0x30a416287d916d2 0x3d061b68f290616 0x62c22984e30db5) (w 0x41c27c4f458312 0x8400b801d07c2 0x3d1e33283f708a6 0x32cc72686f707ed)) (q (w 0x23f477288fe9c9b 0x3d264518ee59116 0x386671386d11c31 0x13e47a7c3e51405) (w 0x1c9c7a9c6d10c82 0x3cc70c83410e46 0xb46cd4e1990ce 0x1fcc13581390eaa)))) (q (q (q (w 0x374c226846117da 0x233447f8f4917d6 0x23f40ca898106b6 0x32ba09cc8a31116) (w 0x2d5c36886c910de 0xd6e0ca85551c4e 0xd046738f530e45 0x155443380f306b6)) (q (w 0x374e1278f0486b7 0x24341a08f499666 0x13ca7a9c8d110d2 0x186c7b44f558da2) (w 0x1aea7b3c36f0cb2 0x15646ef86850976 0xedc5998f670aa2 0x1a447a188650cb2))) (q (q (w 0x3c121dbc8650b8e 0x228c4458901119a 0x2194599824f0682 0x39f41ca883a9ecf) (w 0xedc7b38f4b0792 0x37fa1dbc8a310ca 0x13e26ffc4f901e6 0x6da504c5e71412)) (q (w 0xb14614830b16d2 0x3cc6f64f6786da 0x3d0460f883b1ed3 0xdb47a14f7190ca) (w 0x3d0e2e388650d22 0xa0c35d84c31039 0x29145974f7984de 0xdb45b08c429f27))))) (q (q (q (q (w 0x5aa5b0c98b0da2 0x20ca0b5c0b30b0e 0x15e41fc84a30166 0x310e28385090aba) (w 0x444419839902d5 0x12fc3428c430212 0x3bc657865f17b6 0x155436884d909c6)) (q (w 0x3420b5c22110aa 0x2ccc7a840a38146 0x2cc0e3826c81a3 0x1a1473e883b0722) (w 0x138c38f865f1bbe 0x85c15584f50da2 0x310e451886501a2 0xc447438a19133d))) (q (q (w 0x3cc43280d1042e 0x1fc4044c439886 0x40c0828ddf0986 0x2bac37b81770cbe) (w 0x3ca44c5897b0e4e 0x85c621836d062e 0x1fe155886501a2 0x130e2a885591bbd)) (q (w 0x355c114497b9c9a 0x1b3c37c8ec71cf6 0x3aba575c61d0cb2 0x310e10b82ab0c52) (w 0xaac18886291de1 0xdb418b82e8995f 0x20ca6abc1850312 0x3932763cf831cfa)))) (q (q (q (w 0x3f44334aeb95d6 0x2d4a7a8c9111e53 0x3d444568fa38616 0x22b27a8c555112a) (w 0x35241a08b331ba6 0x22542aa86f70e46 0x374e43c892111c2 0xdb436786d11411)) (q (w 0x1994673871f06de 0x15546e98c5f07ee 0x2cc71481689ba7 0x21140b885870722) (w 0xd9c59988ad1cfa 0x21e4225836f06da 0x1c8c3688ce08167 0x10443024e298aaa))) (q (q (w 0x38a20eac68703aa 0x3cec42240b38166 0x104643c88ad1cfa 0x262c0d586d305d1) (w 0x16c2714c36d062e 0x38c0834fb18972 0x33847d88fc29f73 0x3c9c3358ce69f77)) (q (w 0x155447586d306da 0x3f1e26285b09f87 0x1aea7e6c6d11ad5 0x12fc7b14fd18d1e) (w 0x251e2aa8946897f 0x339c39185d91f99 0x35346b545d98aaa 0x35362aa83f71e8e))))))) (q (q (q (q (q (q (w 0x2eea7b1c45307c1 0x2bc2514fcd9b2e 0x3f561f28ad0815f 0xcc3888ae50ec1) (w 0xb7c36582bf0582 0x6546048b57110e 0x3f66168806e9faf 0x223a7edc06f11fd)) (q (w 0x1bc4854fdd80de 0x3f867428ddc9fbf 0x237a7f1cbfb0d96 0x4aa7ebc3511fae) (w 0x22ac4174fe581f6 0x220c7b38f411b2e 0x1682455c84d1102 0x9c41d34fe78a8a))) (q (q (w 0x3fae6e38e0e9fd3 0x33765d687cf19b9 0x33727f6c0fb1125 0x371c7f7c59f1346) (w 0x3fce11f83a89fe3 0x10fc5fa80770ec9 0x4c44bf8efb1feb 0x167c6e38bad01fa)) (q (w 0x16fc60e8efb8ace 0x2214348806f111e 0x22aa7fbc8811122 0x3c4a455cff705a2) (w 0x371c2ce8bfd0a76 0x3c4c5fe8d649e27 0x82c2838ae501b6 0x167429d886701e6)))) (q (q (q (w 0x36e2b381951b8e 0x10fc105cfed001d 0x2eb46b2cc1d17ea 0x1bc43588a70b7e) (w 0x371c6018cff0d22 0x2fd2789c5670b3e 0x3cc606800f175a 0x3c4c4c58b610dd6)) (q (w 0x371c2cf859d0a76 0x159c6018cff0d22 0x35925b0c8ab01b6 0x20cc77488bd0b7e) (w 0x3f3443581110212 0x167c2ce8bad0a76 0x300c67f86911b8e 0x226c16288550ace))) (q (q (w 0x36e5b088ab01b6 0x2e5c455c0fd001d 0x3d4c4358111079a 0x14ec06882990726) (w 0x1a446e3859f0b3a 0x159c4688869121a 0x20f25b0c8bb111a 0x320c7a080f31bda)) (q (w 0x2d8445288690dfe 0x4e206dc0db1176 0x1bc29d84c308fa 0x1a4437f82d11c32) (w 0x4e606d88fd1116 0x22e409c8f711145 0x307477740db81b6 0x1bc44785bf1832))))) (q (q (q (q (w 0xe941d483850faa 0x33fc37f8351175a 0x1a441688c071806 0x306209cc5671b8e) (w 0xea47da87d505aa 0x33fc7eb813885ab 0x2d861aa8c908273 0x320e4d18bf50efa)) (q (w 0x371c29d8fcd049e 0x22045d6859f0b3a 0x300c67f8691109a 0x334a6b2c567180e) (w 0x33fc7f84cd380f2 0x3bbe2b38c071806 0x4e606d81391aca 0x2eb41d4828317e9))) (q (q (w 0x167c6e389a306a2 0x2234468890d0d22 0x2eb46414d658ace 0x159c603859f1b8e) (w 0x24347e6824f1907 0x229434888d110d2 0x4e42b38b5f1aca 0x25fc530413981b6)) (q (w 0x1c447f94a6197ae 0x37a60898de89acb 0x29840038001089a 0x2a2a789cc071aca) (w 0xe941c0872d1b2a 0x2c6a6cac5bf0752 0x4c460c850303be 0x1c9c5eb86410256)))) (q (q (q (w 0x11346ca8341047e 0x3d0678985710aee 0x2eac74d86d5175d 0x3d0447f86111dd2) (w 0x93c16281f71076 0x233470c88a31f9a 0x23f444588651202 0x3cb270cc13901b6)) (q (w 0xe147f44f718c22 0x2f5c281812a9faf 0x2b27f4c44d072e 0x3c942028a0503a6) (w 0x12ec30886811e5a 0xe9c0f18a8a815b 0x3fa45eb872d0262 0x11346ca8345047e))) (q (q (w 0x15c405688ff0b7e 0x20ec7eb8f130aba 0x3864261847d03ee 0x222c48088cd073e) (w 0x2b609c80db11fa 0x37fa06dc3ef1411 0x4e665986d107de 0x167c252861b0d69)) (q (w 0x32cc375872f0ce2 0xda0f1c5670cb2 0x78a01bc0d3048e 0x78e056856716be) (w 0x91e59f82e709f1 0x78c0568f43076d 0x4e609c80ac85cf 0xede3428f790751)))))) (q (q (q (q (q (w 0x228c4f0824707ee 0x32cc36886f70272 0x222c43280ad0cb2 0xd040f182e71172) (w 0x23347eb8f048273 0x222c45183411202 0xedc4f042479172 0xd0409c84c3048e)) (q (w 0x222c43280ad0cb2 0x4e60f182e71172 0x9bc7bc84951be1 0x91e32c83510752) (w 0xe9c1be8e9b0611 0x2a1c0f2883b037a 0x6bc11486851ef2 0x228c644818d0362))) (q (q (w 0x1b4c37584c3048e 0x2bdc61f89850d9e 0x222c17388b90272 0x2b432c81e310ca) (w 0x29c0b680d2815b 0x2dec73e882f01a7 0x283c1b38b331026 0x213444a88831102)) (q (w 0x3d4c45d41398ace 0x91e1a088e303c7 0x7160f581c503c9 0x1e8c0c8827d1832) (w 0x20c2173cc0317be 0x10fc3ca82e701a6 0x93c5bd8bad0f9e 0x283c1b38b33102a)))) (q (q (q (w 0x22b4452889b10a2 0x167c4d18139048e 0x11e423784550c82 0x300c67f82490cd6) (w 0x2a647ee40d38ace 0x1bc5a34139912a 0xd0471381e2848f 0x159c3978139048e)) (q (w 0x1c7c09cc6d10dd6 0x136427c40d381a6 0x266c08482e30a0e 0xb9c41982c51dd2) (w 0x2eb42cf8b870f2e 0x159c12788bf1166 0x11cc0f1cc7b117a 0x2eec46186410cd6))) (q (q (w 0xdc444188bb10aa 0xfa40f142e786da 0x2f6c2b3859f0d26 0x1c7c37586f70e5e) (w 0x230c5dd856705ce 0xdc445d88551106 0x34e05680d306da 0x4e6220813911d5)) (q (w 0xf9443a8a730b99 0x1a5c3e981e30f92 0x371c2cf8bad0d26 0x2a642b388bf1166) (w 0x230c5dd85670e5e 0xdc445d88551106 0x23ac375813906da 0x2b4069844108fa))))) (q (q (q (q (w 0x14ec27e8cbc81a7 0x34e71980d28273 0x1bc0f1c30b16e9 0x1c8c3758a99111e) (w 0x2d7c27e8a63112a 0xb9e27e888314c6 0x3f7a1dbce2510cd 0x1bac2b389111532)) (q (w 0xedc12347958e46 0x1b4439386410f2a 0x1c8c37585670e5e 0x2b406982e703c6) (w 0x65c61142479c66 0x273436385cf0b9a 0x1f4c3df87c910ea 0x167c6e38bad0d2e))) (q (q (w 0x37ac3cacc7b0ace 0x1c8c32086eb0e5e 0x22fc45985670e4e 0x91c4618b5f1176) (w 0x2b406982e70ace 0x1a5c6dc87ce81a7 0x2252120c3a90482 0x371c4d1824119ba)) (q (w 0x301c6018cff0b3e 0x2b406983410ace 0x136c02d89cc848f 0x38d4064877d1b26) (w 0x382c0e982290456 0x2a641be8671111e 0x1bac37c87330e5e 0x1c8c7d38edd0da6)))) (q (q (q (w 0x371c29d8b9f1346 0x2134442859d0b3e 0x22545318c071122 0x2eb43e742e789fa) (w 0xb9a34bcdc71492 0x301c6018cff1fe2 0x2b406982470ace 0x91e079884a81a7)) (q (w 0x323c33281b3167d 0xb9e053816d006e 0xfbc14b8e7d105e 0x167c50784a51026) (w 0xdbc4268b330ace 0x220c1b688810272 0x21e47a44139912a 0x159c67f83411806))) (q (q (w 0x265c3d78a988f2f 0x33fc6018f048f5f 0x1efe1a0824f0ace 0x265c1138b9b1531) (w 0x3345d6886d087e 0x1e5c3df8b33030a 0x167c6e389a31cfa 0x1e5e2b38cff1806)) (q (w 0x1efe0378b471b75 0xa5c3df82e71061 0x283c29d84a5102a 0x2ccc1f7859d0b3e) (w 0x159c3cb88ad10a2 0x4e61b6836f0272 0x34a14bc6eb1809 0x3c5a09cc0ad0272)))))))) (q (q (q (q (q (q (q (w 0x22f4173ca990d86 0x1b74168806f063e 0x37b407d841a8f2f 0x74c305817e8837) (w 0x1edc20d87af117a 0x2eb44f08b87049e 0x159c2cf87971136 0x230c45f88551166)) (q (w 0x4e606980ad0272 0x2a64079808f111d 0x1c8c36886eb1096 0x159c168859d0a76) (w 0x1e5e7998dec811f 0xc2c5738a0f1025 0x23c4408797105e 0x23e2b3884d112a))) (q (q (w 0x1efe2cf89a31df5 0x21d649088e10ace 0x268c5fb80f3001d 0x167c6e38bad183e) (w 0x23c43a88ad0ace 0x23e05680d30272 0x5b40798ded107d 0x20844368f1b1096)) (q (w 0x5da43ac7230da2 0x31645bd89931336 0x1bc18589f90792 0x2a64399837d10ea) (w 0x1c8c36986eb0df2 0x23c2ce8a0f0a76 0x23e09c856701a6 0x1c8a43ac1d70601)))) (q (q (q (w 0x75400e499b9eaa 0x281662c885093f3 0x22f4338860b19f9 0x1bdc54c872f17b6) (w 0x1c8c7d386650dd6 0x159c2ce853b0e4e 0x2b409c808f1186 0x238466e408f81a6)) (q (w 0x268c6e38c071242 0x2b444a85670b3e 0x8543d940d3811e 0x167c25386968273) (w 0x34c2b38c0319fe 0xa5c564408f811e 0x1b4406d40d39532 0x2b24320871f0d9e))) (q (q (w 0xb6c077824681b7 0x17c42ae86c902ce 0x5b44c081dd044e 0x39f441d8391014e) (w 0x19cc06d8287103a 0x23f41b3806f11fe 0x2ccc1b688a31b56 0x24141a0836f10ca)) (q (w 0x29e047888b015a 0x3e408081c10ec9 0x2d340c78e4503ca 0x36e434f845b087e) (w 0xda077c6731592 0x2ac41d816d097a 0x9bc143881d1cfa 0x11f403788ff01de))))) (q (q (q (q (w 0x36ac05385590986 0x1bfc1b68b331146 0x222c4328901119a 0xd04056808f120a) (w 0x22e4533888a806f 0x2b44828341006e 0x3bc7ed4037811e 0xedc0f188a2814f)) (q (w 0x1c9c39186410da2 0x23c47e80371116 0xcc4ed8fda81f3 0xb7c32382bf0582) (w 0x23344718b57110e 0x6544fd82d11202 0x6fc6dc8db48067 0xd247ed86730b7e))) (q (q (w 0x11f446689fb0066 0x39a2019c19505a2 0x2d5c3228695057e 0x40613e827311c6) (w 0x39f407e838d08b9 0x4041a487990f62 0x654019827304fa 0xce23e8901119a)) (q (w 0x2a546f687d91075 0x3a347b3830b01e6 0x130c01988a30dfe 0x241444588fd01f2) (w 0x23c45c8037015a 0x20745db883a8067 0x9bc143857906fa 0x19cc06d8a990e62)))) (q (q (q (w 0x199c375806f11fe 0x241444587270e46 0x36e01b80ad011e 0x39f441d8395176d) (w 0x3bc1378287103a 0x130c23e806f11fe 0x233437f82d101b6 0x23c482888b1202)) (q (w 0x36e2e38037015a 0x20240ea8ac911fd 0x40c0828bbb1bbe 0x190433386650dee) (w 0x1c9c3918fa71826 0x3a1c5d340ef90ca 0x6340d780f303ca 0x1bfc7238e8d0616))) (q (q (w 0x3e645c88a310ca 0x391c18581af1e11 0x36c45180f904de 0x222c43286ff0066) (w 0xce04788b9006e 0x1a741d3872d1e25 0x233439386411dba 0xcc14280371202)) (q (w 0x23f4056888b120a 0x15c457040db811e 0xea41d38f13068a 0x36c261847d1fae) (w 0xa1448088cd11fa 0x222c05689050066 0x2b247ed40db811e 0x241401982850c82)))))) (q (q (q (q (q (w 0x2b404782d11116 0x130c23e80a681f3 0x1bfc16880f90e4e 0xa1401b8901119a) (w 0x222c05689050066 0x29e06d85c7011e 0x298400380011bd1 0x1a74564823f0e5a)) (q (w 0x19041d38fd70752 0x1e1428901119a 0x20ec1cc8e9b0f01 0x6340d781b103ee) (w 0x1c8436786d31912 0x29c45180ef000e 0xcc142803710ca 0x23c44580ad120a))) (q (q (w 0x14044b4400781b6 0xce3398bd91e2e 0x1443b486c518a1 0x25fc3398aaf1532) (w 0x3f44478a0f0262 0xb44440888500de 0x225427e8a63111a 0x165c00388830e7e)) (q (w 0x3d9c1518bdc806f 0x20bc409816d011f 0xdb444a8797141e 0x13f453180371102) (w 0x165c00388830e7e 0x70c3c987b2806f 0x36ec1fe82570f5e 0x19cc5ec8aaf132e)))) (q (q (q (w 0xe145c483a6814f 0x13f43488a631906 0x1c92056c891110a 0xe9c1a0823f082e) (w 0x9c0a540db8752 0x1f3a013c0fb0262 0xea406d834108a2 0x3be2568fe681b7)) (q (w 0x1c36e80ad0ea5 0xde01b839f0b2e 0x10fc435820b17e9 0x2eb46e3859f1346) (w 0x1ea445f80f98ace 0x1c37f86910e7e 0x75601b81018b2e 0x6545ab8ea5110d))) (q (q (w 0x78e03c889283bb 0x2eb40958131170e 0x3e4105c0fd0b3e 0x91e5ac81951812) (w 0x1df207cc92101f1 0x1a7437a827304fa 0x268c5cf87950e5e 0x16742cf8bad0a76)) (q (w 0xa5e6018b591b8e 0x166a047c36d011d 0x229a151c4ad0a8a 0xeec1b6806f0066) (w 0x2d6407c8247052e 0x4bc03a8c2e8067 0x2e42123c8930256 0xd9e123829780f2))))) (q (q (q (q (w 0x167c29f84a7170e 0xa8c01988bf0b3a 0x91a019cb5901f2 0x2e5c04788a5192a) (w 0x20f44d18b87103e 0x106c2cf8bad141e 0xa8c019890d1176 0xce2b38b5901f2)) (q (w 0x23e33a83fb072d 0x1c01b81d50065 0x301c7f740338b2e 0x91e700892083ab) (w 0xce0198eef006d 0x297a01bc56703a9 0x9e41d441d58ace 0x95c3d742a386aa))) (q (q (w 0x33521c8c227132e 0x307c18582c50362 0xe44447806f019a 0x1ecc20d882f072a) (w 0xcc52f8bad0f5a 0x13f45318891110a 0x1c441873f112a 0x13f45318dc70b2e)) (q (w 0x19fa080c101076f 0x383a1ddc72f04b6 0x105e282850700b6 0x300c1b3c367087d) (w 0x167c07c853f094e 0x36fa07ccb590b3a 0x4bc07a807511ea 0xa5c44985090256)))) (q (q (q (w 0x4042b380f88837 0x159c6e340f9876e 0x1b542f340f981f2 0x157c29f859c8203) (w 0x300c01b80ac876f 0x14c6f08dbe806f 0x24ec6e280f508fe 0x284a056c3b71bda)) (q (w 0x248421f8bf71126 0x246c05087fa88a3 0x30744568103020a 0x1b1c4a881091096) (w 0x1414285882509b2 0x2114228847f0952 0x22544908297015a 0x2d646e3859f076e))) (q (q (w 0x2d6401b859d0a76 0xce07c80331b8e 0xde1fc85031f21 0x1b7477b85670065) (w 0x3e41cf8597000e 0x1b6c170884a8067 0x170c30585fc815b 0x2cb458840f987f2)) (q (w 0x19cc6dc42e1858a 0x11761c5873488a3 0x202a254c73f1a79 0x29ec726467f804a) (w 0x12a435b84a5092a 0x196430e873f0556 0x18c43198c7c8d2b 0x1e0627f86cc8ed3))))))) (q (q (w 0x1d92149c2931665 0x30ba3c9c0ff01ee 0x371c285847f0a7e 0x3f9a3cac59f0b3a) (w 0x1f43ca8df5095e 0x3d43ad87590ed6 0x26bc75744af8052 0x1cfc155862901a2)) (w 0x6958d2a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,9445872499601592754263),(4,828761849185247365),(7,2751627281),(9,117658348609669),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,4026744837),(23,626455695254534937466092306496),(25,1139503072822435927),(27,8560226106682240589895),(31,66800826099900788803485832),(33,950360688592978068),(42,563017030409265229),(43,7382507579),(44,56631425687559),(55,139103724535895),(63,5192923329040751794974057177022551),(66,70124486732194071404748933),(71,508963389520404559),(76,15369691284),(77,454917440850173957),(80,1040418935164510343),(81,62870636662084321626095751),(82,539804728798110070748749037703),(83,34155954888307703603003432),(86,75566313352634558552907941),(87,71939277558301698171330695),(89,5192923328738704830036833307852887),(97,981902380337037398),(98,62128246104143),(99,1139543211977179341),(100,1819512527936544812),(101,62126769479721),(102,15504023716),(104,77380587593326033643094178),(105,77380587498691611555774512),(107,9445872508401713119411),(108,9150449856153273024662),(109,344407298161267922938322629406930305032240),(111,262463237818372264576912883718),(119,7584096333),(124,130857387728967),(128,1062975420302393508),(143,16711999657),(153,990907378823217284),(154,262466865186185465618499887131),(156,1436706559140151340),(163,8389140539),(168,101167217836179),(177,8191075032088595030158),(181,5132046384832670914660499727245376),(188,122060220391559),(189,127558718480548),(190,1044962122310951047),(191,1044962118283829335),(192,70124486732196270763475077),(193,70124486754715918436475046),(206,10773132750418941878276),(207,10773348923201055662084),(208,10773389486384832880644),(217,810742502202318980),(218,68726725271643),(219,1026915284316102788),(220,1026919682362613892),(221,1026919682631049348),(225,1324083581899038726),(226,10847144908894574551076),(234,6510272591),(236,1035923583082487942),(238,3726584609449915523078),(241,15089828501748629823497),(246,30830043577577798159613956),(248,1035946123473518759),(249,71335183677961894102401192),(251,5839003679),(253,118211594215559),(261,279806488991807466298143055913),(262,77380587498732848476881044),(264,68726859505751),(265,14430126215),(266,1806001728584532012),(270,91816603738182),(273,67627347927078),(275,62129319952422),(276,102266259734690),(287,1819512527936528430),(288,2292174754798092559005000313348156),(291,131948576514089),(300,8388993063),(303,860289795288826018),(304,131957436063921),(309,50583642497050),(327,77380587498735597255950484),(329,42041054585797507172893824674264391816),(331,335877),(335,1080991469421273251),(337,4362444841),(339,77380587593332631719485585),(342,1652879341253935148),(343,1139534965304418484),(344,508967235126427693),(345,14026547292),(347,90713736257556),(348,1080969475564830864),(349,123160269340830),(353,120897083408414749952999442),(355,6936804533563708219540),(359,1139534964633067667),(362,92798047644405389431682494943833235593923387061551110),(368,626473526984174746938081820807),(371,828724460756123735),(382,563012082606710825),(396,1026920227353051177),(397,4612194981816908029993),(402,1071984270166999255),(403,2251609936497483573855380341899308),(405,563012082607079492),(411,12684107807),(413,124258908332187),(414,563017031214342189),(429,77380587593328776247156777),(433,936862535100989575),(435,32039855025576994484535337),(441,15053052129185513586754),(442,138551351550132),(445,123315045795675641727402050),(447,2150098845719631791801134055735300),(449,6815169434525284726899077483470889),(456,11732638194268325281822),(459,60480052568134),(460,105014904504479),(465,2292174757820628414921214049722388),(474,1819516378978721845),(475,6510305367),(477,110621214004751794283593791),(479,549493036447842323),(481,756691608481226772),(489,80273342496835),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(507,125908712800453),(511,1468220762757849094),(512,1468229558850871302),(520,626470203729483423714208776279),(522,1035945575865442438),(523,262474119405294048980687765580),(525,15089828510547206225961),(537,1135030266031128724),(540,138553766846531),(542,968379483134885918),(543,15053020595190753755202),(545,923326993851793540),(547,283753167957860360),(548,932334193106534532),(550,463926292795170823),(551,986377388634980484),(552,62129319927895),(553,119860593524899),(558,60479448145951),(563,101553310987325458780332041),(565,127557107761288),(568,1153060606586691772),(571,1035950524204638342),(580,4058707082415199346758),(582,77380144655278989490192553),(583,1044962121573073092),(584,8560325195776425787526),(596,76473450484245892672528553),(599,2150175604651270155703734409175046),(607,9445818456959310487711),(609,1139533865859792992),(612,112713230590085),(623,1751949738842415122),(631,262460819671553603842240454660),(656,441403896880578610),(660,2150185501824502583400235148558340),(662,138555311235258),(667,2028404386586195586886435954900998),(668,9335052421375286984858),(689,53332488708127),(694,53331683303455),(710,4058747620857078947877),(711,104466155356310),(713,9150242661430939549736),(724,117660697690275),(736,213861857525859),(738,15436906723),(746,508962287793840164),(747,8389402704),(748,9445872504553489572028),(763,1121523314164293729),(765,8389402655),(779,32989308690452),(784,16711983273),(791,68725986926609),(796,56631426015279),(797,891820484869210132),(798,12818325564),(799,47830098051079),(809,13429734148748914294828),(810,13429788193594314162220),(811,13429788191944442740780),(821,1080994217999302828),(822,1135039063399170220),(823,1135037413527748780),(831,810728206268530693),(836,131957436235982),(837,131957436235950),(838,131957436039342),(839,131407076245678),(842,5132046383321402964184119207280737),(843,34156065550757746746867777),(856,101166210342935),(881,88859811116179601865359365),(882,17181909185),(888,68725651243067),(894,138555311210682),(900,68726725247036),(901,563017030409355309),(904,14905446628855839596585),(935,62128782958640),(938,1751936540138848260),(939,7121298997546894991409),(940,1769950938648330244),(941,1787965337157812228),(942,9445602263833815408807),(943,1751958533056086060),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(947,7748447747163028619411),(948,16107003984),(950,3252489),(951,3350793),(952,9445602263833614090415),(953,3318029),(954,7382483003),(955,3186967),(956,3252503),(957,68725651284013),(958,262470492037476332793191841836),(959,3350807),(960,4501446958981254275122),(961,3318043),(963,3219749),(964,3252517),(966,3350821),(968,3252519),(969,1842008535035191302),(972,1769972931565568044),(973,1787960941393371154),(974,1783483730447679532),(975,14352044320389790793794),(976,1819512527466643500),(977,1842030525603495980),(981,14499618272979467206722),(983,96113772087446120708816926),(987,3350847),(988,563017031214809165),(990,8043748802220791185540),(991,33853834095854090057170997),(992,3318085),(994,968375086901174407),(996,3252551),(997,3318087),(999,14942340130748496445506),(1000,224307217989731),(1001,14610298737421724516418),(1002,37480832969660160073408558),(1003,4362584123),(1004,9445602263833614090399),(1005,262472305868950137102397882384),(1007,2990417),(1008,1031430430090764457),(1010,80273342496875),(1013,756685010740740136),(1015,1026900988382969956),(1016,864771401797632064),(1018,1134987379439861884),(1021,1080944183911415920),(1024,963850593599782998),(1025,68727060865121),(1027,1035908187637710950),(1028,1008886589873487968),(1029,810728206269186100),(1030,586853704731351957705168593062),(1031,1220745),(1032,6641584533399606378548),(1036,106114214781063),(1041,59929893929037),(1045,9445746396615688069265),(1051,711649014467035166),(1057,47831507435527),(1061,125908847050900),(1063,1067480668794552456),(1065,8560320698774741164228),(1067,104466155503782),(1068,4362584117),(1070,486444288650321940),(1071,91263827615764),(1073,16712007849),(1075,77380587498685011130130452),(1079,130298906689572),(1080,8117022288983473070116),(1082,1040435979876712583),(1083,1153045214430617760),(1086,1153054010859290784),(1091,454900949786730537),(1097,1842020080779714564),(1103,1139534411655708806),(1109,3557105681),(1114,139104932995241),(1120,222108462882864),(1125,2150098844208105591415721020260358),(1127,132506520920200),(1129,68915560935102388437680265),(1131,1117012568181407864),(1133,262463238002884740209226858500),(1134,1085493419378278533),(1135,4362510384),(1139,1116972980930379896),(1141,77380587633869427754893516),(1153,8389255239),(1159,68725315878991),(1164,120959433744517),(1169,14647012054641986838534),(1171,563017030409134125),(1173,68009715161141307633746065),(1177,463924093772251215),(1178,104465954152598),(1179,8389378110),(1180,8523413666835372630078),(1181,53332152991775),(1182,1071984270166614182),(1183,67077793439806),(1184,8302039248048467902494),(1185,51682885394454),(1186,16846127252),(1187,9445872513349582594196),(1188,8389361724),(1189,123709488226454),(1190,14094344325),(1191,4026966066),(1193,8523224515651023069206),(1194,1157562001754161216),(1195,9297884160865784561694),(1196,9150310206077084893214),(1197,12950091770787864870978),(1198,140754199969961),(1199,1044962122311188649),(1200,8338793068526037368872),(1201,1044962122311327910),(1202,127008023134358),(1203,8389509214),(1204,60479448473622),(1205,1139536614907084932),(1206,15101214925),(1207,8389509182),(1208,16912310332),(1209,140754199945385),(1210,140754200436920),(1211,869296994543542434),(1212,14765629588),(1213,633901773564567417045451612256),(1214,12818325552),(1215,5838635027),(1217,16711614633),(1218,9445872508951536042172),(1219,968375086901149855),(1220,103366442524819),(1221,9445872513898734166197),(1222,14765711508),(1223,9445872508401713160340),(1224,4362567711),(1225,77380587498732848208527522),(1226,6510272592),(1227,62129319952446),(1228,105015844151461),(1229,1153060607593316540),(1230,1071984270166769833),(1231,855785096015585430),(1232,70124818818631641123307656),(1234,6308978750),(1235,116010826121366),(1236,6308741171),(1237,131407076188334),(1238,77380144857964063808397509),(1239,77380587593332631719485609),(1240,12349366422),(1241,68727664771125),(1242,8389402677),(1243,454896551270359060),(1244,68727664812092),(1245,563017031214735452),(1246,1017935026519163058),(1247,7342691439533838475398),(1248,127556502822921),(1249,8389492796),(1250,138555311251631),(1251,9482765988852080984242),(1252,127558718603428),(1253,1017933926738911410),(1254,53332153090118),(1255,16712007861),(1256,35737685041172),(1257,13540387581146570522690),(1258,2271904730338006202848682145497134),(1259,70126220694607953212260484),(1260,4362469407),(1261,2150190453584585897409895756611588),(1262,76171182117838041390874820),(1263,623994324093810174514053849224),(1264,1139514621721690274),(1265,12818817134),(1266,39035414544391),(1267,103912238432364),(1268,101167217803412),(1269,1139538264443338957),(1270,3726548576803800514580),(1271,864792295672823956),(1272,1044961022799741061),(1273,1044949475913769093),(1274,6510313559),(1275,14966841469),(1276,8523413695430057648263),(1277,454892702644117542),(1278,4362510367),(1279,8389492828),(1280,1139534965237235890),(1281,486444289657053225),(1282,103366442377268),(1283,633901471333153050184327495884),(1285,8389402718),(1286,563012080190791721),(1287,62128917299217),(1288,8389361717),(1289,2751643665),(1290,117658348167263),(1291,36876370028337545041420332),(1292,1237012),(1293,563017029805252677),(1294,105011749986407),(1295,8389140542),(1296,103366442524836),(1297,14026547294),(1298,262473816140708868510860869638),(1299,12818792558),(1300,136901345706132),(1301,67627213692996),(1302,869298644079460514),(1303,1122324),(1304,136901815607429),(1305,828761849185280148),(1306,136901815607460),(1307,136901949825174),(1308,1139547059999326328),(1309,454899300049428500),(1310,9150598493084864209016),(1311,122609909473438),(1312,58337681405931764137058449),(1313,1126004373065261210),(1314,1220630),(1315,1237141),(1317,12684107824),(1318,1121513967375269952),(1319,434184),(1320,1044961022799282309),(1321,68727060865116),(1322,8389402711),(1323,15101255839),(1324,3556835333),(1325,68725651243059),(1326,563000534983155732),(1327,53332622893135),(1329,963862685744357416),(1330,16779067539),(1331,62126769537065),(1332,1040437078246555688),(1333,14899929238),(1334,35738154770449),(1335,76169411045734638519992468),(1336,138551351550127),(1338,1139532215585505332),(1339,131957436063918),(1340,1044961022799618212),(1342,130299712094256),(1343,1044949475913932933),(1344,14430011540),(1345,8389140528),(1346,999901932284960910),(1348,59380406312996),(1349,2048766033420227578026672261546020),(1350,117660093538462),(1351,60480052420678),(1352,495452589698629654),(1353,77378373727310567179542673),(1355,42040750339741769509549866835949813766),(1356,67077793439838),(1357,8301827546427839053960),(1358,614087781132905173920030982280),(1359,1044962122512515238),(1360,123709756727494),(1361,118210788761747),(1362,14430027923),(1363,1117010915222388856),(1364,563009333827960868),(1365,1026922432013565992),(1366,869298644079460476),(1367,60480052568102),(1368,2271899778577775274351287710793772),(1369,16711983288),(1370,8412562077158187901096),(1371,7342632901535245418628),(1372,131957435981998),(1373,33551491928950896100589612),(1374,1071984270167023791),(1375,16711999672),(1376,69521019982594984262156422),(1377,62129320009766),(1378,17181909233),(1379,7584145475),(1380,62129655570480),(1381,67627549253702),(1382,1153045214430601376),(1383,1153060607928934560),(1384,88255311515560969450618884),(1385,626468994951359375908892221589),(1386,633898145016036472503902929055),(1387,9445746393866908729503),(1388,563017031214735420),(1389,34155917976801307974443061),(1390,16980582593),(1391,1135024764445753439),(1393,13154549853),(1394,391858250309730311),(1396,77380144848956866029813934),(1397,633901773933556344464889684130),(1398,77380144655277889709949088),(1399,1040435979876712623),(1400,138554573168781),(1401,136901949825159),(1402,846777897163235461),(1404,68725315715103),(1405,1044962122310688903),(1406,76473118411300978417803400),(1407,1022418282630906004),(1408,9445818464106740195504),(1409,9445818439364506828960),(1410,1040432680938946695),(1411,77380144655275690485457056),(1412,8781650092015765151889),(1413,8449437547608159715461),(1414,131403989008559),(1415,101167217893526),(1416,76473819184912146277613718),(1417,1044962121102721159),(1418,828744802392399966),(1419,1080943079768596521),(1420,9445602261634188050582),(1421,56631627399206),(1422,1139540462862303355),(1423,68725315739679),(1424,2150168177918171692144604718940204),(1425,14966177854),(1426,9298239956233342033961),(1427,68727060865084),(1428,8855464055267173736489),(1429,633893309312739995191319216287),(1431,139103322128532),(1432,1085495068914893005),(1433,1139516821281816738),(1434,138551150149807),(1435,1071984270167023814),(1436,76169447894176891979923486),(1437,8855301925678172479529),(1438,1135033556780195901),(1440,99517144924293),(1441,136904298733749),(1442,2039977),(1443,1080990366486618164),(1444,62126769553425),(1445,15053034108739421585474),(1446,307042076661112988414421516332),(1447,7932991765587738935428),(1448,6107619350),(1449,626466576952146184164456439976),(1450,62125158727697),(1451,454896551270432809),(1452,6308945987),(1453,9445872482559229968544),(1454,9335065917328412917905),(1455,14831853662),(1456,4362444817),(1457,4612194980714644938793),(1458,16040017982),(1459,508967236468842544),(1460,846777897163571333),(1461,213310356627460),(1462,2150185509078721687470102641188901),(1463,8187682863),(1464,62128917282893),(1465,1080994217999302821),(1466,633901773084911518939671339176),(1467,277332120402588641210264829996),(1468,1157561459784024129),(1470,1130521718064070718),(1471,495455339417157668),(1472,5111781310923520682971924176175264),(1473,279807395833728110513388732462),(1474,6510305342),(1475,123314603042287727034376258),(1476,6308634671),(1477,508967237811044429),(1478,138003139313814),(1479,8389484636),(1481,7584178224),(1482,138553499295951),(1484,25994340227052891329839108),(1486,9445872497403911585886),(1488,869295895098941590),(1489,968380035106226335),(1490,118210453479583),(1492,16980263117),(1493,1085495069049110703),(1494,794715),(1495,120960373399685),(1496,106115490029732),(1497,571979078568900771618062999582),(1498,1049460773397897378),(1500,77380144655278989489987729),(1501,77380587498728999716487330),(1502,1135043453593067614),(1503,15053052129185513480258),(1504,138001058545758),(1505,1026918033095172228),(1506,99515802632259),(1507,15503966423),(1508,116004785676310),(1509,106115624247446),(1510,55528558764037),(1511,8412530531066719535204),(1512,8389361723),(1513,1139547059596288120),(1514,6510215199),(1515,222655533981702),(1516,62129320009798),(1517,981897982156210240),(1518,7121289988699447361695),(1519,6308716575),(1520,1139516820744937641),(1521,1220616),(1522,68727060791341),(1523,103366241058964),(1524,108312969494662),(1525,463926291520200745),(1526,307042983687519092713074475052),(1527,8191322725117680476198),(1528,1135043453593067613),(1529,277330607695589446404865884176),(1530,277330608654923736974124138512),(1532,14899929108),(1533,56631627014151),(1534,342311506240749574),(1535,106115490029716),(1536,14462535618802949144606),(1537,876638),(1539,6308765755),(1540,7181475876),(1541,32038858743756181790359570),(1542,8188076111),(1543,2150158270771006118243477641109550),(1544,1135025313731870844),(1546,68725651284027),(1547,56631627227183),(1548,59380540940324),(1549,1117025213370474616),(1550,56631426293839),(1551,139101174407316),(1552,77380587593330981445533858),(1553,178126320082948),(1554,563009333827764284),(1555,59380540940356),(1556,139101174407332),(1557,968378385436033183),(1558,15503909014),(1559,262470492037476332790708486148),(1560,96114104160348151795269662),(1561,68723839295519),(1562,4362469423),(1563,14899929237),(1564,9297974246605583335548),(1565,6510313503),(1566,1026940575633997924),(1568,118210788319255),(1569,8892357570357997461673),(1570,76471679349086047502598174),(1571,122060220555414),(1572,12684599388),(1573,115461875736723),(1574,9187505472788638302376),(1575,9445872513900143411373),(1576,454892702778163205),(1577,14942340134597927993410),(1578,14610298741271156064322),(1579,1085473625552068770),(1581,309519165997544756919495245870),(1582,60479649619999),(1583,1080983771162443888),(1584,486444291670548557),(1585,896315842521899142),(1586,463926291318947887),(1587,14429888645),(1588,1044949476517675141),(1589,118211594543263),(1590,68723436593188),(1591,67077122302031),(1592,127557309087877),(1593,508963389251788831),(1594,68727060881470),(1595,17181909173),(1596,103912238432348),(1597,508966138433806377),(1599,14899929223),(1600,8523395679379461947524),(1601,33853834095850240357179438),(1602,1468220762757849127),(1603,60479448293407),(1605,756683909819277361),(1606,56631426162767),(1608,35738154803217),(1609,855785096216961193),(1610,3557105669),(1611,277331515939669825596911108140),(1612,56627600588807),(1613,563017030878896181),(1614,53332488675359),(1615,138555311210687),(1616,14315177864286972772396),(1617,108313439436965),(1618,136905372475576),(1619,68725987065947),(1620,1153045213557817503),(1621,68727060881502),(1622,139104932864184),(1623,132504104542371),(1624,139103322013844),(1626,9335137974922450845856),(1627,1134999471584419880),(1628,7121303492346201759784),(1629,139104932602040),(1630,963862685744332840),(1631,8486358059002610696360),(1632,68915560935102388437680260),(1633,9187550532977523703905),(1634,1121526065091354820),(1635,756692158707171368),(1636,14430027926),(1637,105011749773343),(1638,990886487297138836),(1639,815243901531111464),(1640,130857387729111),(1641,454899299512557573),(1643,105561505751093),(1644,14765711556),(1645,53198824209243672341971077),(1647,7121258456349928054824),(1648,15369732306),(1649,1126026365982359730),(1650,69520245219348836665966726),(1651,1153060608667295932),(1652,9445818463007429894320),(1653,14430027911),(1654,68725987041367),(1655,8302025743298712838329),(1656,1126026915805282482),(1657,8389156914),(1658,14765670533),(1659,434198),(1660,1153054010859307228),(1661,7248584771),(1663,6510272579),(1664,1071984270167023831),(1665,5839020054),(1666,55529833930793),(1667,70126147096801536703266948),(1668,454892702778335252),(1669,15369650324),(1670,1044962121572974728),(1671,129757943210148),(1672,118211594543254),(1673,17181909223),(1674,14094540948),(1675,72846488539946319787458735),(1676,35738288988177),(1677,140754200436967),(1678,140754200355045),(1679,123708817047700),(1680,122060220809351),(1681,1080994217999245484),(1682,136905372795105),(1683,1139548711078707320),(1684,1153045214429700177),(1685,12080816263),(1686,129757943210210),(1687,35737685082132),(1688,16980304077),(1689,14698111124),(1690,945863685968117892),(1691,5838807047),(1692,123709487833223),(1693,1013431976714674336),(1695,15369732244),(1696,1153045214430232721),(1697,15369142419),(1698,127008962322565),(1699,1013430876330262687),(1700,9335178524913699397813),(1701,67103316034428948330987652),(1702,77380587539285588571701428),(1703,508967236401635369),(1704,77380144848956864620781744),(1705,127558718456006),(1706,132506520838351),(1707,1139516820744904867),(1708,1004416529646256264),(1709,15369732311),(1710,122060489285782),(1711,139104396026004),(1712,1085495068646211720),(1713,91816133935174),(1714,14905446628855839572009),(1715,139104932995256),(1716,116011228922006),(1717,139103322128580),(1718,1040432680939102358),(1719,1008928925903593630),(1720,55531914371117),(1721,71335072983970160288530573),(1722,103366241099924),(1723,125906229469332),(1724,16106971203),(1725,68723839320117),(1726,114362498031749),(1727,9445818456959310094487),(1728,67077793480751),(1729,8818588628804915822788),(1730,5839044627),(1731,454899300049461268),(1732,10847149439983603220486),(1733,127008962560169),(1734,99516138307731),(1735,123709689569415),(1736,5839142943),(1739,9445872508950931742893),(1740,47833118138390),(1741,41786072432646),(1742,51682885648403),(1743,869295895099072681),(1744,12818817089),(1745,1085494518890414276),(1746,8117513257767505510534),(1747,14832083004),(1748,117658348167260),(1749,55529364168745),(1750,869287647956426902),(1751,53332421533776),(1752,62127776063527),(1753,2515298598550835422096582739853378),(1755,127008694296791),(1756,7382720599),(1757,7382687775),(1758,6107619359),(1759,3763487110841554223108),(1760,262472003526792244406432153644),(1761,124809335308436),(1762,5838725128),(1763,6510329933),(1764,139104932995304),(1765,262463237744553761983627837444),(1766,130857387729065),(1767,136905171460311),(1768,8412679160296561352741),(1769,42540427909027469967657234862061781079),(1770,8892344059559182352544),(1771,8892402627796626940069),(1772,9445800424966601416864),(1773,247607956756593339174916005894),(1774,32038674249289998237229062),(1775,1008926177124515936),(1776,262474421489161483201370275844),(1777,14899929235),(1778,115462479855749),(1779,8560118009301034123397),(1781,67077793480783),(1782,5838725140),(1783,105565801316527),(1785,103366241099940),(1786,119687567288493311217205314),(1787,13503521126143398363185),(1788,120960239321221),(1789,12148088965),(1790,1071983720075411625),(1793,129757876101346),(1794,17614360255194815450199064448174727207),(1795,139103322169540),(1796,1237045),(1798,10773132750418941878293),(1800,109408991109221),(1801,62128917282833),(1802,1044962122311188615),(1803,869295895099048086),(1805,129757741858980),(1806,14832607357),(1807,16912310364),(1808,342311508388257798),(1809,26391030841361),(1812,77380587539282838114705577),(1813,6308732987),(1814,14765711493),(1815,139103322169477),(1816,999917327125627030),(1817,14831853655),(1819,104465752727718),(1820,14610330271413866733609),(1821,1139543212245418148),(1822,103914922221588),(1823,1157564208629153856),(1824,12752191651),(1825,75319768064038),(1826,29140078370836),(1827,8264880003536931782708),(1828,9482765963555997745204),(1829,490918750682685448),(1831,14765555733),(1832,104464745939091),(1833,7121289990347640266801),(1834,981897982156111924),(1835,855785095411523719),(1836,508966136890007593),(1837,55528894382085),(1838,1135026966690889852),(1839,1135030815786934396),(1840,1035947774888738918),(1841,9445818439363701506207),(1842,7121294492298605027490),(1843,1085493419445690537),(1845,981897982156013608),(1846,9445602263832808669344),(1847,14905446628856040955950),(1848,8412431452974429012068),(1849,101167217795220),(1850,56631627382820),(1851,9445818463006959730857),(1852,1476534279),(1853,1085469776657326242),(1854,5838905375),(1855,125906699329705),(1856,4612109407376003186714),(1857,9445818464106471358633),(1858,454899300049502253),(1859,106115691282594),(1860,127005741097110),(1861,1040435979876712617),(1862,8265010639265697071200),(1863,5192893615155299808382027172421801),(1864,106115020120188),(1865,9334867745748991246400),(1866,855785095612850311),(1867,5131925054316224388109248872235072),(1868,8449478080004202184840),(1869,1008893737839919200),(1870,67077793103919),(1871,76471605562108653757284511),(1872,828758550046302358),(1873,5131922579947303091869184766943368),(1875,77380587521246447157895220),(1876,906208985126926689974234890300),(1877,67074571862063),(1878,62129655119919),(1879,574473094121388438569734209705),(1880,722987208043732522256977526788),(1881,2150158270771006118235230095859718),(1882,633898145016045481903791554720),(1883,11342766187),(1884,1116980128896811128),(1885,16980336836),(1886,1013422629388877957),(1887,828761848111349908),(1888,869298644079419554),(1889,6789203551126641369119),(1890,1035914782559625269),(1891,5192923324204863995031052595232821),(1892,8892375605650314879142),(1893,9150598493085333971064),(1894,9335178533710396661980),(1895,1139536611148849264),(1896,56630687948822),(1897,130305349181541),(1898,2292174759029812597039816574795807),(1899,99516742074432),(1900,132506520756388),(1901,9335065932723052249140),(1902,62129655259183),(1903,129757741392005),(1904,1134994527406293116),(1905,6789149499135020114023),(1906,69521647352037471857410101),(1907,62126769537041),(1908,1040429382202810518),(1909,9445818456959310471328),(1910,9445818463007429730480),(1912,1044936280432255139),(1913,1071983718196207782),(1914,116011228922022),(1916,54432134520902),(1917,33853834095850241162494005),(1918,508963389050462239),(1919,626472619477865019611879571476),(1920,1842020080779690001),(1921,262470492369526738817313308689),(1923,270245116042616837),(1925,5192923329041046888836042277068962),(1926,60480052453383),(1927,2292174748148151870276265599885318),(1928,9261387048868261929054),(1929,262473817173825622978498773033),(1930,1044962122311262374),(1932,633901773527709959895349821600),(1934,633894820470041541673427026088),(1935,17181909221),(1936,8560221604188903317640),(1937,77380144655278989490167977),(1938,132506654990502),(1939,7121289988699581685929),(1940,9445872497398072647721),(1941,8301904120267162320926),(1943,1044961022799421573),(1944,77378373754336014710988969),(1946,8855482117502895767718),(1947,7121271972651402051746),(1948,1026919682362613909),(1949,9335065917327406284959),(1950,9334921801040624165026),(1951,62129319993438),(1952,348491185024800271776238664024132317200425),(1954,137452779569315),(1955,76473302878761509205950644),(1957,633901773564567400001813487778),(1958,4888635188480831395798381272498199),(1959,887268506998317097),(1960,633901773527669425847288529008),(1963,72845455265533977341075592),(1964,132506655146191),(1965,9445818463007429484711),(1966,302088502893881115386365616172),(1967,76473819441645366543745186),(1968,68010305529033450237190184),(1969,65894242622850078675615876),(1970,1153045214430617759),(1971,9335079428127093784744),(1972,9999933471),(1973,20605326116852563957543899932555493420),(1974,72543851216126900073390192),(1975,307042076661112990063823175724),(1976,1153054011261837488),(1977,14942254549157745311748),(1978,77380587633869427754893521),(1979,105007722864657),(1981,270245118056177705),(1982,418872699906048006),(1983,62128916783121),(1984,139104932913377),(1985,9445872500154771832991),(1986,1139514621721690279),(1987,20605326119331164229889256190315462700),(1988,9445818460806728515759),(1989,508963388580700191),(1990,633898146602654646518786162884),(1991,138001461330070),(1993,139103322128406),(1994,508967237945114662),(1995,139104932995303),(1996,15089945617330784911409),(1997,76471347307691621823561876),(1998,5192923325111779720678613424791652),(1999,9445872500154771439775),(2000,124807321944214),(2001,76472970819353782246613160),(2002,124809201172684),(2004,30831113673399250221842436),(2005,77380587588826833874542796),(2006,76473745614135025456283816),(2007,29139474219027),(2008,1153045214564942031),(2009,139104932921569),(2010,2150185501824687082370019671310342),(2011,32040260759363875550429190),(2012,98966181159044),(2013,633900261964553025492872691832),(2014,1819512527936520236),(2015,77380144830941916288123055),(2016,140754200363201),(2017,5192923328738667936547036621873321),(2018,1139532215585407016),(2019,1153045214564942029),(2020,8302034753246746378385),(2021,981897981686448192),(2022,77380587593326032837787810),(2023,1139547607002513460),(2024,633898146602645627224366383278),(2025,633901772789619496370937012311),(2026,88258853303950413241057284),(2027,4362461225),(2028,139103723774005),(2032,17614319628469840621752187167046950918),(2033,144296839433652526962859185777622565314583),(2034,180229),(2036,1002764681081681619949768425513),(2037,262474119515992529470453506054),(2042,18611342099260499994968268330653261830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254a3b5c62315f9 0x3a240e687958212 0x1b1c27f85ee8f2f 0x2d6460187be8f53) (w 0x1ec46dc87aa8f5b 0x129c3d9c3910ce6 0x167c6e38e7d0f5a 0x1a523d6cb591806)) (q (w 0x167c2ce84a50a76 0x22b23dfc8510066 0x226c18887bf05ce 0x1a523d6c0330f5a) (w 0x129401988bd10da 0x1bc2ce853b0b3e 0xa4c1e346958f5a 0x39f441f839502da))) (q (q (w 0x283c41082a90116 0x167c25286951236 0x229c45e886d0622 0xa4e03780330f5a) (w 0x1a5604180890ff5 0x4ac2858053095d 0x26a257cb59025e 0x230204dca590336)) (q (w 0xedc64187cf1712 0x1eb60ea8dc716b2 0x265c3a983a101a5 0x7543d686910482) (w 0xe7c2cb86dd1806 0x14ec6e3859f16b2 0x3bea3dfc2930b3a 0x245c45381d515b6)))) (q (q (q (w 0x1bc1498b590f7e 0x1cfc79142938ace 0x20ca3dfc36d1e7a 0xc3408481111d2e) (w 0x4a240fc6ff1dae 0x8146f0807101f6 0x141c26e86290a16 0x278473d81c70253)) (q (w 0x1efc40f830d06d2 0x1c921b4c6ff1dae 0x39ec4c986f90d5a 0x1fc40e58129052a) (w 0x207c1b48d750206 0x37ec18687bf175a 0xcc14986ff1dae 0x4a62ce853b1b8e))) (q (q (w 0x16fc170886f0e49 0x40c0c689110ff6 0x2f8479e8c291cfe 0x4a4461836d183e) (w 0x37ec186859d0a76 0xa4c37f8ed70066 0x1edc6dd83908253 0x4a6094867306e6)) (q (w 0xcc149830d05cd 0x21cc45f87bf1242 0x4a614980330252 0x4a4170cc030f59) (w 0x267c7c2830686d3 0xc341a083a506fa 0xe8437580da8f5b 0x90454c89971b72))))) (q (q (q (q (w 0x14ec1b481d50ce6 0x300c2cf859d1b8e 0x188c4e440db8252 0x9061cc8e948253) (w 0x36e67f856701b5 0x4442858dbd1fd5 0x13440c883f14be 0x22f460f8103100e)) (q (w 0xa4c06d8dfb122e 0xcc18687970066 0x1eb47e940db8526 0x1d4c60184af0212) (w 0x167429d82e10d22 0x165c36e80db073e 0xcc149830d03b6 0xfbc71d40338ace))) (q (q (w 0x3f3414a8fbe81b7 0xb8600b83e08527 0x39c21b4c0fd10bd 0x2f3c7cd44af9d2a) (w 0x37ec18681c70396 0x3e840f783088f2f 0x62c09447ad8dae 0x23643af4819830a)) (q (w 0x44c0cf87850eaa 0xb7c12982bf0582 0xe9416d812b13a2 0x207e1a880fd0752) (w 0x207c410cf070261 0x215a40fc35101fa 0x1ba42bc9a1071e 0x226a42fc0cd0356)))) (q (q (q (w 0x3e4a435c8bb06b6 0x155467c855d1792 0x1bdc7c4859490df 0x23064c5829902e2) (w 0x238e5eb897f0ec1 0xe941d483810e22 0x23f40c680da8e23 0x36e019844d1932)) (q (w 0x8fa47ac761047d 0xa5c7eb871111c6 0x1c4458e3f01b6 0xcc466890111fe) (w 0x21ae39e886a81b7 0x20c24a8cf2b1105 0x21ac0b8883d06b6 0x21f4437811112a2))) (q (q (w 0xd6e06d85550e7a 0x19641f7861b1f19 0x3e0c5d48bda90d7 0x444419816b097e) (w 0x365c7b38fcd10de 0x155437f835b1dae 0x36c39e84cf10d6 0x1554063435b89fa)) (q (w 0x12fc7c18e6a818f 0x260639e81f7105e 0x7dc41f8f411079 0x3c4c61e49939fae) (w 0x300c4c984bf1f06 0x31c4c08fd716b2 0x33e42ae886b06b6 0x36c2aa873d099e)))))) (q (q (q (q (q (w 0x2cc6e940db89fa 0x1bd413e81388167 0x2a640698391037e 0x1d846b24139844e) (w 0x22545ec888c86b7 0x2d3411b83a88723 0x2b246a7845b018a 0x21ae33982851b72)) (q (w 0x16d24c9cbd7047d 0x19cc6dd855d12a2 0x155444a888d014e 0xcc44588830e82) (w 0x35347b2882e9343 0x266c1b686731b76 0x1d044d083ef1d76 0x222c2aa88951106))) (q (q (w 0x2d2425a49a18066 0x1f3c3d580c90fba 0x1a7434f86470c8a 0x351c1f48f609347) (w 0x13440b784250b66 0x36e441789a31916 0xe443398f8b07f2 0x1b74316888d011e)) (q (w 0x155444a8891110a 0x36c4d080331116 0x1c9471e88808723 0x1b543688ad30bce) (w 0x5bc6a34a0981e6 0x2b247358c8b1493 0x20bc50486410cca 0x34fc75d80f31bda)))) (q (q (q (w 0x26841c883ef19c2 0xcc44588950aaa 0xca43c0439181b6 0x38143d986f50eea) (w 0x2abc6dc86470c8a 0x19cc6dd8c7b17b2 0x2de43c0c08f0b7e 0x2334480890511fa)) (q (w 0x1b7406d80330722 0x119c0f549a1800e 0x2d343d582350fba 0x2b2434f845b018a) (w 0xb72504c6731b72 0x1cc436286c10b1a 0xd243cc87b1071a 0x233407e884301be))) (q (q (w 0x16360198dbb1202 0x5b42c68c451145 0x9f41438273103a 0x36ec41d8a0904de) (w 0x233437f88b90ce6 0x2de42e380331202 0xcc48280070dba 0x16361c880db1342)) (q (w 0x230a4d0c1731a81 0x5c47534a5f9ea2 0x226c5a38dbb1062 0x34c694869e94c3) (w 0x140c09c40d38ce6 0x31ec0f08631025a 0x36ec5ec8aaf01a6 0x3cc2aa83910ce6))))) (q (q (q (q (w 0x36c2c68a5f131e 0x2ca40b88d4083c3 0x19cc6dd8a09107a 0x784468890d1176) (w 0xe4401986ff14be 0x78606d858d0aaa 0x22fc46187811175 0x36c0f087411166)) (q (w 0x10920f0c58d0722 0x3fa23c0c42f00c6 0x3c4c1d3823f0e5a 0x91c5e687111fae) (w 0x1136488844d11c2 0x5bc2d9855d1e25 0x113458b827109a2 0x238448881f7108a))) (q (q (w 0xe440f082470aaa 0x268a138c58d01b6 0x23c56386731b72 0xa1406d82470066) (w 0x11361c881e104e2 0x9c422688d110d5 0x7861c886ff03c2 0x38140ac8459029d)) (q (w 0x141428381390dea 0x300c1138a99132e 0x1a6c25285b10aba 0x34c13e86731b72) (w 0x4e405988c28273 0x266c38f83410c82 0x338426c86d107de 0x2ce2aa8d3f01e6)))) (q (q (q (w 0x141422a83fb0f65 0x16cc6a3855d17b6 0xa1c40b84d102de 0x19cc6dd8a091066) (w 0x1d0445988bf1186 0x171c01986ff0166 0x338426c83ef1d76 0x47418440b38aaa)) (q (w 0x43447a87108273 0x53e09582971fae 0x566123884311c2 0x2ba138cac71411) (w 0x2be33884070b0e 0x91c0ac828504e1 0x171c69f80f30166 0xe442c6855503c2))) (q (q (w 0x2ce06d80330dfe 0x37b400e8f65107d 0x266c23886f7100e 0xdb46a481050206) (w 0x263c0798867114e 0x242c2aa888f0e82 0xcc05988ff01b6 0xdf4030830882b3)) (q (w 0x101c1d3811d085a 0x138c1f48d8f003a 0x2cbc658889f0db2 0x8fa0f0c8bd10da) (w 0x1c440958fd71ee6 0x20fc0f080f31086 0x22f41428bcd03ee 0x1b74316890b02b2))))))) (q (q (q (q (q (q (w 0x246c48b88d5111e 0xcc05988ff01b6 0x39847b28ec482b3 0x352438f88a70cca) (w 0x1b441f78ebb0e82 0x23fc2aa815919c2 0x246a0f0c0330166 0x78445e888f0196)) (q (w 0x2ba138c0b301b6 0xf8434e8e611b1e 0x2b4c08286410cca 0x37b441f8271114e) (w 0x3cc0f088bd050a 0x338469f8ebb09ca 0x246c2aa815907de 0x2cc47f888f10da))) (q (q (w 0x324a057c03301b6 0x266c36c8b33075a 0x2d6c0238cf50167 0xdb41f4899a808f) (w 0x1c7478540db9f86 0x130c31484bb0d7e 0x219445c82ab00fe 0x1fe0198e3f015e)) (q (w 0x15546578eaf01a1 0x3f320acc0af0556 0x26bc0ac8d571182 0x18a42678cf910fa) (w 0xcc71f80af09fa 0x20ca0acc07f0aaa 0x3b1c0888bdb1eca 0x155406384cf10de)))) (q (q (q (w 0x360a0f0c0331c7e 0xa5474186bf1da6 0x133c0f0889b1f9a 0x56442a88bb0c52) (w 0x13f471f807f0aaa 0x1d6203fc0af0066 0x70c366878f0582 0x228a0acc6390e56)) (q (w 0x36b474d8dfb19ee 0x36ec28181bd1076 0x19cc0538bd9155e 0x76c01988fd120a) (w 0x2f620f0c07f015e 0x104409580a70a06 0x36a138c1db05a2 0x9c206dc7410aaa))) (q (q (w 0x9c63a0898f01e6 0x3d947cf8acf1879 0x19cc6dd883d02e2 0x36c53082711222) (w 0x2bc0f085550e82 0x191475940db80fe 0xba0f0c69b1b62 0x20c74a811d1d46)) (q (w 0x3a4c18681030fe2 0x12946fc8cf71136 0xff40de883303c2 0x36ec6dc850307f2) (w 0x19cc0538bd9155e 0x230c45d8555011e 0x22e442a88b3117e 0x76c019807f01b6))))) (q (q (q (q (w 0xa04564402f815e 0x36e41fe8ddd1706 0x19cc5ec808f155e 0x3f8203fc3850702) (w 0xe5c39783fd0d8a 0x29e1c28381155e 0x17b42858fe30a09 0x377407f8d8681b7)) (q (w 0xe5c3d483fd02b2 0xe042df872d155e 0x40c7cd41e1870a 0x3a5474d8809133e) (w 0x9c6432830d1bf6 0x17cc1fe80fd1449 0x228c0f080a701b6 0xdf41c0838504e2))) (q (q (w 0x16fc48088cd03b6 0xe4601981f71076 0x9c4226c39b1d3d 0x2164451427190ca) (w 0x7dc41d839104e2 0x236a1c8c03311fa 0x141c4a184dd1d0a 0x306423082d48b1b)) (q (w 0x32473781990ba2 0x43428087610d9a 0x36c2f983fd0b1a 0x16fc60180a70e52) (w 0x29e04d83850702 0x1a4467c855d16b2 0x1cf437f88590b7e 0x267c5dd40db8aaa)))) (q (q (q (w 0x424416830d05ab 0xc3422982d48a03 0x25042808f650b02 0x133c67c8109135e) (w 0x15544378629018e 0x3a0a16ac37d0e7a 0x1cd41d3867104de 0x36c16a8cf90aba)) (q (w 0xe4439e855503b6 0x36e01781f7015e 0x31c2678f651f39 0x36c41e873d0aaa) (w 0xbc057839103ee 0x44c1fe850a81b7 0xe4626e8d9c85ab 0x16fc49081e1014d))) (q (q (w 0x66c27f8158814f 0x2abc6048c0307fa 0x29c339807f17b2 0x1bfc0ed88590b7e) (w 0x40c44f40a79af2 0xc346fd8e950ff6 0x241443c88ad108a 0x3a5408b87e482b3)) (q (w 0x21041868dfb060e 0x56403f88a91d6e 0x7dc0ed803306fa 0x9043fd407f9af2) (w 0x35d46f981030346 0xc346fd83a50682 0x56643c88ad108a 0x18dc4d18c171e1d)))))) (q (q (q (q (q (w 0x36e4557877507fa 0x19cc0478bd9127e 0xcc053807f02b2 0x1fe6bc81f703b6) (w 0x1fc053c1db103d 0x78606d802f015e 0x1e5c22684af060d 0x7844528aab1bf6)) (q (w 0x7dc03f8869107a 0x2bc0ed802f01b6 0x15545758ecc805f 0x1fe39e86911d9e) (w 0xa043d5864d1591 0x36e0e18ddd0f1e 0x4a20f0c7411c51 0x25ea226cce10daa))) (q (q (w 0x38fc15584a91aa2 0x12a645c861d0cb2 0x424281821d1b59 0x17a474d87ac895f) (w 0x13fe3118edf0bc2 0x190434d84a5006d 0x188c2578a9109fe 0x36ec41d839507de)) (q (w 0x22e4188867305ce 0xde01984a9120a 0xdc254c5c7014d 0x7dc138883a895f) (w 0xdc25788a304e3 0x6b422640378066 0x104446144af92d6 0x338405985b48823)))) (q (q (q (w 0xb9c2ae83ef1032 0x2ce2aa87410622 0x1fc41cc81cb0271 0x1b6427281a7035a) (w 0x21544198ce1089a 0x10443398dbb0166 0xdc03f855505a2 0x10460d5844c8167)) (q (w 0x784257444d9136 0x1554059844d03c3 0x2ce057802f006e 0x3b720fcc1f9085d) (w 0x113610482751f0e 0xba257c38501b5 0x12a605980af0952 0x35dc0818e950ff5))) (q (q (w 0x22b41be8dfb061a 0x36a0acc159108a 0x11341138c03180e 0x19cc6dc83fb0a06) (w 0x15dc1c084ae81b7 0x1b0431a8f3f127e 0x291406d85f50bde 0x19cc7868db91a7e)) (q (w 0x12a40fb8d7902b2 0x15542e381db0dfe 0x2bc017803700fe 0x3cec762402f8166) (w 0x1dc4114403790da 0x1b4c37c8f2712ee 0xdc453836d1a92 0x155443680af0e82))))) (q (q (q (q (w 0xde017803311fe 0x33dc1c281131f69 0x235442c80fd06a2 0xdc45e890b122e) (w 0x904403407f805e 0x3e6c6f981030346 0x37ec1868ea113c2 0x141a059c86d0212)) (q (w 0x13426c85091f52 0xa407a889f165e 0xa6095812f01e6 0x20fc03f88a70166) (w 0x2bc01b88bd03ee 0xcc01788ff10da 0x171c05380ae80ff 0xbc01b88bd00fe))) (q (q (w 0xdc20888a6806f 0x23fc2aa80af00fe 0x2022017c033005e 0xe54185804510ea) (w 0x22e47238e8d058a 0x3cc746403785a2 0x40c01b407f9bda 0x1fc41d88b91d1a)) (q (w 0x22e401786ff00de 0xe3c52140378066 0x29e037802e80ff 0x712057c3810fad) (w 0x2f9c3ce818d0f22 0x24041d48a4b06aa 0x345c4f040b39116 0x2b9438840db8e32)))) (q (q (q (w 0x1b0439883a10d8e 0x36c5f3818d1516 0x20743fe84d31bee 0x9bc13c82830f32) (w 0x1a4443285eb0166 0x15c42bb829700de 0x23344808fd71e26 0x1d4c30880af1116)) (q (w 0x3dca059c39f0dba 0x2cc079812b1086 0x3f5c14b80af1aca 0x222c0038901119a) (w 0xcc47e8037005e 0x2cc13880368167 0x5f201bc0a70066 0xbba059c6d50c32))) (q (q (w 0x278206dc72516e6 0x13e20acc89f13f2 0x914368866b08e2 0xdb41478d490e4e) (w 0x3e4a0bec5550e82 0x3f340e9816b1e9a 0x18446cb8ed71ece 0x29c01786ff0e7a)) (q (w 0x36a0b5c0370aaa 0xfa442a815982b2 0x1b4436c86d509c6 0x15545978cb102fa) (w 0x7167d1888282fb 0x205a120c5551f45 0x20cc08e80a1001e 0x71412087f11bda)))))))) (q (q (q (q (q (q (q (w 0x5f40798103020a 0x29c2aa802f02d6 0x114c4f040a1806e 0x138c1068bab1eb2) (w 0x31c5978ccd0daa 0x1cf42aa8d970c22 0x210c03c835a82d7 0x301c0b580f30262)) (q (w 0x26047eb83911806 0x33e426780c70aba 0x29c2aa802f0e7a 0x5620b5c0a1006e) (w 0x1b6436a84e307d2 0x15545978cb10da2 0x4e60eb813882b3 0x36c0bec2851495))) (q (q (w 0x1b641f48879109a 0x2cbc65881590da2 0x2ecc4be40db8aaa 0x75c1628cc70612) (w 0x4146678895105e 0x3cc421814e82b3 0x3cc6f68159048e 0x29c017816b01b6)) (q (w 0x1e7206dc0a1006e 0x2bc3cd814f9fae 0x278439286eb0d9a 0x17447748641046a) (w 0x42408888350b9a 0x221446882c51a06 0x236400683d507b6 0x28406d885b07b2)))) (q (q (q (w 0xb4401b8555005e 0x355c42a40a1814e 0x1cf42678292815f 0x73471b40db8c32) (w 0x61c78a8f4482b3 0x1b5405983e9113e 0x18645978cb10da2 0x20b46bf8e888167)) (q (w 0x36e2aa873d01b6 0x3a2414f81090051 0x2cc0798ded01b6 0x17ac05380a10c32) (w 0x3c82014c037005e 0xf8457d8ddf081a 0x207405684e509c6 0x241438b870f16aa))) (q (q (w 0x61401980071116 0x19644f5885f031a 0x170c30583ef0bc2 0xbc06680a70362) (w 0x103421240078052 0x3aec08183e11b1e 0x1c2aa8ccd19c2 0x217c33380a70362)) (q (w 0xfbc30581850bc2 0xbc01485c3019a 0x1cdc39f88c4800f 0xbe3af87a48053) (w 0x269476a4033851a 0x286238866a806f 0x2c2a053c1951811 0x843f240ad820a))))) (q (q (q (q (w 0x1442059c01d002e 0x35a428940db89c2 0x38c41be8b2282d7 0x18cc2f841c5860e) (w 0x33dc454420d8c6a 0x23cc20180da8483 0x9e63408b3684e3 0x902147c7470dc9)) (q (w 0x9061c388bf0616 0x2104120863312dd 0x24a453581090242 0x2ebc1af88a88483) (w 0x14ec091850d0fca 0x387c398837d02d6 0x18cc31b86310e0a 0x36c1208de31252))) (q (q (w 0x3a8c180424191e6 0x2d044f08039038e 0x1f146f187e516d2 0xa4e1628873061a) (w 0x2ce2a785570165 0x74c123873d1f99 0xdf45e58309117e 0x18cc31b88730e62)) (q (w 0x289c184429f858a 0xa7c48b820d037a 0x83616286330c6e 0x48c08d8e2f0fc9) (w 0x2cc1498891041a 0x22a407e8bf88167 0x23cc13882410166 0x836053890c8167)))) (q (q (q (w 0x300a120c3871af5 0x29aa059c0b30aba 0x15bc42081210aba 0x23cc05989011806) (w 0xa4e1898ba084e3 0x1104263868f1bad 0x27f4424429f842e 0x24243a1892e86ab)) (q (w 0x16042a685b286b7 0x11362c38fc88823 0x12a648488cf1229 0x12be64684811df1) (w 0x315a27fc7491cc5 0x2c1c56a8b2b06ca 0x133c6708f7486cb 0x1406271854f0dee))) (q (q (w 0x16c2286c007116d 0x1d92280c54f0a02 0x163621f810b021e 0x1b6a30ec311133d) (w 0xc2231ac1890316 0x15fc280463780da 0x6ea335c7410c9b 0x1c3e10281fd0bb6)) (q (w 0xb3438780830249 0x71c4cf83010026 0xdbc1d683bd1666 0x1c3e4c587230e3e) (w 0x338438ec5c5055d 0x206c45588888e53 0x1c3c0b9898b1142 0x153c3a0866b02e2)))))) (q (q (q (q (q (w 0x138c394470f8dee 0x153c4c5870f00de 0x2182387c7410dee 0x1c3c43d8729800e) (w 0x1c8a387c66b15ba 0x1bdc2a7870f0772 0x2a5c39143b98e82 0x2324430813100ea)) (q (w 0x22244c588a101fa 0x2cc3a086f70a9e 0x19ac430874116b6 0x39f442340b38772) (w 0x1b947cf88af0cd7 0x1d0405983b91316 0x2cc00386f70a9e 0x3f3c00388ae8167))) (q (q (w 0x21f41b78f188773 0x1d042aa87230e3e 0x6bc74383ca8a9f 0x1c3e614830b06da) (w 0x155438f88771e8d 0x1d04059854f0e1e 0x2b7443b8d268a9f 0x1d042a780070aaa)) (q (w 0x1c56e887a8a9f 0x1efc62180d08e1f 0x266a395c5550e82 0x30a41b68ce70bbe) (w 0x37e22efc5550e82 0x3eec4b584b90932 0x353422085550e82 0x2b7405987410bbe)))) (q (q (q (w 0x2f0447545df800e 0x41c27280e31752 0xc44395898f008e 0x3f477f85550e82) (w 0x25642bc85df0772 0x1c3c2a78597073e 0xf22023cadd000e 0xdb479e86f912ee)) (q (w 0x11c6a4830b1f46 0x1c3c3a085550bbe 0xad43ae8300808f 0x6bc74383c91e96) (w 0x30a4162836d0e82 0x1bfc748830b16ba 0xee42aa8b528773 0x6f40f343b98616))) (q (q (w 0x177e20185108a9f 0x13847178107165d 0x222479488ee8e1f 0x1c3c43047979142) (w 0x2a941ee47a5803e 0x38bc69882130f7a 0x1e5c05984e11c0e 0xee43d287410aaa)) (q (w 0x160c7d84797808e 0x36c6f18d4a8f5b 0x13847178d4d0b06 0x1ecc52788a08f67) (w 0x206a3fec7410166 0x22243fe807b1342 0x1d042aa80b30f66 0x11c1dc87a50f2e))))) (q (q (q (q (w 0x2ccc704899e8773 0x7841dc4797875a 0x38246b641e18aaa 0xdf4398867311e2) (w 0x1bac37c89770792 0x155418887230da6 0x218439588f70e82 0x1e5c02381e10772)) (q (w 0x1d045ad83111142 0x1cae02383b910c2 0x2f8479e8f311775 0x1d04430872b06da) (w 0x15541dc8311008e 0x1efc2388fc28e57 0x1d0437f8e9106da 0xeb423880208f2f))) (q (q (w 0x46c6f183030b06 0x1e945ad870f059a 0x7843958e070f2e 0xc4402380b30e82) (w 0x267c59940478772 0x1cc2059c311075a 0x160c2ef41e18446 0x378c63883e08773)) (q (w 0x12e420183b918fe 0xe2c74e44718b06 0x144436a86048bbf 0x145429885908e1f) (w 0x19dc39a45318a2e 0x46c1ee472b8ad6 0x1d4c39347978246 0x1e961ae8f7a8ea7)))) (q (q (q (w 0x34523d9c6d116f9 0x4f41bb47fd8db2 0x1164119877c9033 0x1df222cc6a103ca) (w 0x116622c827d0a92 0x4bc02880530be5 0xf84288405197f6 0x2634400485987be)) (q (w 0x1604280485f800e 0x1e8c3fc865690df 0x21de2568b8a8caf 0x315a460c6090bc9) (w 0x32fc1e788d98596 0x23ae0d281fc91b7 0x218a092c0e30249 0x1d1437248638c4e))) (q (q (w 0x24fe2ae896691eb 0xb1a27fc17109fd 0x1802163c317145a 0x218420481870316) (w 0x25ee00388a092d7 0x3bc24c0c7431a35 0x8c40f2498b8556 0x18124cfc1911832)) (q (w 0x18d24d0c18b030e 0x256c2be49a389c2 0x268620489a092b7 0x62c0c286590bcd) (w 0x26be242877c934b 0x27e62c4858b08a5 0x62c0c2861b1391 0x28962a98acc9413))))))) (q (q (q (q (q (q (w 0x289e428836d1409 0x19b40c5818514f1 0x30ac4164a438bc6 0xdf40c38189070e) (w 0x61410c8a4294bf 0xbc1454a438316 0x2f1c6138806805f 0x5400f86fd0a66)) (q (w 0x21fc32182250036 0x268424f8bc694c3 0x95c3798b829343 0x1734397899717be) (w 0x1fbc1f285bf044e 0x167429d8d5b09e6 0x216c2ae89f9106e 0x201c339847d09c2))) (q (q (w 0x6c00a801f1342 0x138469884030a22 0x7c00a80071002 0x1bdc4d149a18036) (w 0x200469889a108a6 0x7c00a88e7000e 0x32142f749a18036 0x1f0c1f349f98be2)) (q (w 0x2e1c20d886094e7 0x1b0c3778d5b094e 0x151c38184750b42 0xfbc2f386410cda) (w 0x1a4452186230fd6 0x216c0c581850432 0x544d0887f10e6 0x200c434801b003e)))) (q (q (q (w 0x201a20dc9a110fe 0x7c744830d1dc6 0x200e0c3801b002a 0x31424d0c61f1485) (w 0x2722521c19b1512 0x29e630f818b030a 0x18d427983e514c1 0x15bc2ce853b09c2)) (q (w 0x268409087ef106e 0xc4c56e89b10b52 0x6c00a801f0d22 0x22c01145a98836) (w 0x7c13782890402 0x61c0c2801b002a 0x106c142884d0c56 0x5400f87f1074e))) (q (q (w 0xe8a4d8c5a90036 0x1fac52f886101fa 0x390418783151016 0x16a43f889b106fa) (w 0x216c00d8015003e 0x25721d1c41b10e6 0x1faa18ec747063a 0x32b443f831d0636)) (q (w 0xc4c3748615100e 0x7c1d188650e8e 0x214218ec01b002a 0xe8c432831d1686) (w 0x106e2ae8caa863b 0x5400f831d0fdd 0x5c456b431d8036 0xc7653c831c8b53))))) (q (q (q (q (w 0x89410c83771409 0xb4418e830f0dd3 0x1fc41a98b2692bb 0x6c00a801f063a) (w 0x7c43f895d1016 0x21a218ec01b002a 0xc76348831d1342 0x7c00a8107131d)) (q (w 0xc7439c8a790d22 0x266a4aec3a310ca 0x2862aa8ce70142 0x263c05082e312b9) (w 0x32b410c869114f2 0xe8c432831d0e72 0x21942aa80d2863b 0xfbc05040d38746))) (q (q (w 0x7fa4aec2191c0e 0x217c17181fd0846 0x61c0c285551c0e 0x5447380071002) (w 0x21344ae801b003e 0x1a44069826f050a 0x1c40083a310ca 0x7c00d831d11ce)) (q (w 0x297c1d240d3802a 0xc7447380071002 0x108e00d801f002a 0x17641fb840f0c01) (w 0xd0470380a10c9a 0x1a44069886d0846 0x21940c581870432 0x239c00388010746)))) (q (q (q (w 0x6c00f8015063a 0x28402388548143 0x2002050c3a310ca 0xc7447380071ab6) (w 0x155400d801f002a 0x1eca069c3a310ca 0x348c3928a1914be 0x3cc2aa8e0701a6)) (q (w 0x62410c869105de 0x239c0038801030a 0x2843a087f1063a 0x7c00d83a310ca) (w 0x268c40040d3802a 0x6c00f8015000e 0x239c05080d30e26 0x5400f801b063a))) (q (q (w 0x34e2a685b48143 0x61456c8e1b10d1 0x108e38286410316 0x1bb4050887f0682) (w 0x21322ecc0a110fe 0xea408482851006 0xbbc07983590256 0x21fc2ec81850312)) (q (w 0x2ec442a40a18142 0x2860c285d90142 0x1c43f86ed0845 0x7c00a831d11ce) (w 0x113422944238036 0x202c1af84228bb3 0x239c003887f0142 0x6c00f8015063a)))))) (q (q (q (q (q (w 0x154c2a68452863b 0x1bf42a681328847 0x5400f84e10c6a 0x219402380a1044a) (w 0x6c18e88010746 0xda218ec015003e 0x28440587f1030e 0x6c00f8015063a)) (q (w 0xc7609085188143 0x1444213855d1445 0xf841ef851486d3 0x14ec38343a38142) (w 0x201c3388dfc8c6b 0xf7c1f189970e6a 0xe9c14287eb0142 0x2842ae88588e27))) (q (q (w 0xe8e09083a28e83 0x1d043898387106e 0x1d0602387f48e27 0x18042fe82670d19) (w 0x38e403a89228f67 0x27ec0f382c1057e 0x1162401c1951a12 0x26ec56c8deb0a82)) (q (w 0x11c3fa86ed0c86 0x20dc6ef83890716 0x1f944058ba50632 0x1c4c5ed84fd07a6) (w 0x1fac0de8443089e 0x1ecc30587ef039a 0xf8c05083df0892 0x168c2c844598d22)))) (q (q (q (w 0x2f1c27d8121084e 0x79c0798071185a 0x1f9422c81951006 0x1fbc1ee844f07a6) (w 0xf7c22487b30c16 0x6f434883e30142 0x164222cc1cd0fd6 0x157409089670e82)) (q (w 0x2f6c1f085110a2a 0x19c4221844f0e26 0xf7c22484590c0a 0x4ba22cc3e30142) (w 0x1d0608485a380e2 0x11c3fa893f0a21 0x1c4c5ed83e107be 0x284221844f0892))) (q (q (w 0x200e22c88070ce6 0x27e242fc6eb1531 0x25763e989238f92 0x1a7a42cc0a110b1) (w 0x1fac3cc8b8704fa 0x1ebc6d687b10f6e 0x2f6c1e987e50242 0x110c22784490e26)) (q (w 0x1bcc0ab86730142 0x6f412b832d1532 0x15742c882271532 0x113c4018ddf10b2) (w 0x201c05084430892 0xe8c2c8432d88b2 0x157449b87f51c0e 0xcb4227844907ba))))) (q (q (q (q (w 0xf841ef85110142 0x1c41b4432d8142 0xe8e28a8109025e 0x277222cc0f315c5) (w 0x134401147138c3e 0xf841ee8d348f5f 0x41a3dbc0a105a2 0x22c26b480385a2)) (q (w 0x2772045c4250856 0x16ac27948598c46 0x1a444b984250116 0x18ac1f083df07ba) (w 0x202c05084430892 0xd046f9408b8f6e 0x190c5548709031a 0x16ac42c8c3c8b57))) (q (q (w 0x1c3fa84f30a76 0xf8c348808b11ce 0xcb406183e107ba 0x2842218449089e) (w 0x109a045c7b71016 0x4c4038807b0f5e 0x113c27b80f30ab6 0xf8422183df07ba)) (q (w 0x28437f808b0fd6 0x22e05083e119c2 0x22e0458a530fdd 0xf74045853b09e5) (w 0x31da045c0a107c2 0x235c27982c5138e 0xf8c04587f5000e 0xcb406183e107ba)))) (q (q (q (w 0x2842218449089e 0x1df2045c7b71016 0x15041a683611b02 0x3482196cad90a92) (w 0x214c4ee45ab8afe 0xec21447af884a 0x1784122846f0366 0xd8438247b793ba)) (q (w 0x20aa429c7a318b6 0x1c1226ac74909aa 0x9ee1b0827b1c96 0x1bb44ff8deb0659) (w 0x18e4632432d8c86 0x296c5ab482b8b7e 0x25ce2df8c1c90b3 0x16824a3c947131d))) (q (q (w 0x103c13c498f8a86 0x1242ee81b884f3 0x17761f781b8881f 0x17724d0c1711951) (w 0x13ea2eec4f319ea 0x103e207861f1e72 0x341a48cc0491231 0x177420789a387de)) (q (w 0x342a207c9190372 0x16246ae45dd9346 0x12402284f69347 0x8a24e3c4e11363) (w 0x145a511ce170596 0x31040954a5b9ab2 0x127c28b463b8c76 0x153400b4a5f8936))))))))) (q (q (q (q (q (q (q (q (w 0x29e648c855314c3 0xea253dc5531dd5 0xb7a543c2370462 0x284a544c0fd06be) (w 0x13946254a918222 0x2a5e3d18b4a952b 0x1e9c0898e790519 0x94c3d087990ec2)) (q (w 0x3572555c3a9074a 0x170c4604acd8afe 0x2b3e036842c9183 0x187c68586d50bc9) (w 0x13144ef4ad587de 0x2b5e1f98edf085e 0x2b6e272810309e9 0xb7a570c6251b91))) (q (q (w 0x2b32571c22f045a 0x153427a8cf51f72 0x198c7764ae589ce 0x2bae30f8d5295cf) (w 0x5a57bc49309ad 0x347a3dec7bd0806 0x130472a43f587ea 0x1bcc54c44cd899a)) (q (w 0x1f1c3e487ab18aa 0x2bf614289d88f93 0x37bc184801103b1 0x266c0af815d020e) (w 0x25b41f48fc709ca 0x3d9406b82af1caa 0x1ce42aa8ea7128e 0x2e7206bc5c51162)))) (q (q (q (w 0x15740aecb5f02fa 0x159c0ae415f915a 0x22c40af8a6b1142 0x35f440a415d915a) (w 0x167c50783f9094a 0x228404585670a16 0x424090811d022e 0xfc4043849082bf)) (q (w 0xabc72a499b8022 0x10bc20383e914ea 0x266c4058081085a 0x167c50784a5102a) (w 0x1452157c8a3115a 0x29ac2c4899b8f7a 0xaba583c4e11a62 0x22842b3885f14ca))) (q (q (w 0x57c0ae86df160e 0x21442e280d71146 0x22b444d8b471162 0x124206bc8a71102) (w 0x4c408380710032 0x1c5c58385e9008a 0x342c279815f01e6 0x1b847d986d51146)) (q (w 0x35c30f83ef1f5a 0x35e4588851115a 0x2284083c121160d 0x2b8442880d700de) (w 0x276441840d79162 0x2b84456828501ae 0x35e44d88811162 0x35a0aeca7519e9))))) (q (q (q (q (w 0x2b7445840d78626 0x89e2b38226855f 0xe1c183815f1061 0x89c0de899706fa) (w 0xabc44d8abf114e 0x35c65688a30ace 0x3174418415f9162 0x57c4508851020e)) (q (w 0x226c6b388ad168e 0x32b455f88a3055e 0x35e5a288b101ae 0x35a0afc2851505) (w 0x35a157c8a71956 0x1b7e44082851506 0x5c440a8a911061 0x190c63d485f82e6))) (q (q (w 0x133414388149523 0x16d4252854d0d3e 0x2d1c655855d0b72 0x25ec45888a7115a) (w 0x15742dc44cd89fa 0x13f44bd88b112ce 0x21f2583c6b50ce2 0x2c1c32089ff0a76)) (q (w 0x220442f84cd099e 0x22bc27e897b1162 0x279c1e644cd851e 0x1904338896f06fa) (w 0x22c437686bf0d7a 0xa3c45784fd12f6 0x279e26784cd0556 0x13f44bd896f1161)))) (q (q (q (w 0x19424b80b8960f 0x15e4418816702ca 0x25dc19989670aba 0xf3c1e582910552) (w 0x369c2db40b990a2 0xf2c05c8341127e 0x2d1c583837d0622 0x13f44bd88b113ce)) (q (w 0x2e6266828f115e 0x229c456831105cd 0x19c44b341678af2 0x59c1558e830667) (w 0x2e40b888310af2 0x13f44bd88b1099a 0x1eba05cc28f115e 0x17c41fc85bd07de))) (q (q (w 0x1a7c5b781c30bea 0x2d1c37685b3094a 0x22c44538cab0aba 0x2524452853b115a) (w 0x15dc3e9879115b2 0x22746dc88a91956 0x2d1c45688a70f72 0x13f44bd88b10dda)) (q (w 0xfbc2de85e082cf 0x190c62d88a50c72 0xf1c137869d0c82 0x3c340b383410646) (w 0x15e42bb883102e2 0x36e43988cab06fa 0x229c44e81db0622 0x13f44bd88b10dda)))))) (q (q (q (q (q (w 0x2e43a48b47115a 0x38120b3c28f115e 0x17bc2f886cd0652 0x190432585e10b7a) (w 0x70c1c18ac88387 0x1ea44b786ed07de 0x32ac2bb87ab0fba 0x229c3dc88a91b72)) (q (w 0x13f44bd88b10dda 0x220454888a5113a 0x1d244568b4702ce 0x13f44bd88b10172) (w 0xa3c4578597114e 0xe2c1c488528173 0x59e376843f12b6 0x70e35a82990d1d))) (q (q (w 0x191c564822d1831 0x21615480848653 0x22b21c1c41319d5 0x2afc65288a71956) (w 0x2f6445343cb81ae 0xf2224bc3f90812 0xa1c71144cd91b2 0x70e0e186be8b6f)) (q (w 0x5aa3d4c313115d 0x20c40b5c3950242 0x22ba3d7c55d0ade 0xf2e3d487af0796) (w 0x1b9c30a8567055d 0xf2c45088af0f52 0xabc65288ac855f 0x27e2157c7a9115e)))) (q (q (q (w 0x18547e043cb8f92 0xa3c45147478e8e 0x163a157c8af055e 0x2ccc7a5458f871e) (w 0x14cc36d47a98532 0x38c07385130f5f 0x23660d6812881cf 0x395249fc53b0565)) (q (w 0x24fc45184b90a9a 0x1b54389493f88da 0x3082389cd0b07de 0x39524f3c73f1666) (w 0x19322c5c5890b16 0x22bc4bd88a31c92 0x202a326c6ff01ae 0x1cfc3d44a918232))) (q (q (w 0x25ec49f8d5a8f53 0x2c1e37f80d7115e 0x34c41f787bd0849 0x2ca6023889a9647) (w 0x2641f7880f084d 0x35c457897b0806 0x356a583cb070dfe 0x35c457897b14ea)) (q (w 0x1802583cb070dfe 0x10242e1860b04ce 0x25ea133c6890d1a 0x1bfc06b88af01b6) (w 0x22944bd84970aba 0x1bfc06b88af160e 0x229424b897a8d13 0x1bfc06b88af160e))))) (q (q (q (q (w 0x20c40908c2c9657 0x25ec3448735070e 0x2cb637f80d7115e 0xc1c6ee81db063d) (w 0x17bc19481bd00ba 0x48459688a7155e 0xe1c1c286c11062 0x1cd43978c0706fa)) (q (w 0x2c1c452897b1152 0x1bfc06b88af073e 0x186440846898d12 0x22040e6870e9023) (w 0x48441889d9050a 0x1a245a384090ce2 0x35c457897b0d22 0xc92387c55d0dfe))) (q (q (w 0x1c3c28c86d51022 0x1024338855d0e5a 0x25ec3488689168e 0xc9637f80d7115e) (w 0x1a443448c2d168d 0x1bfc06b88af12f6 0xa0414284ee8a33 0xe1c4ec8037004a)) (q (w 0x46c09188310116 0xc9460385190242 0x22a444e86890cf2 0x22bc58388a512f6) (w 0x25ea01bc6ff01ae 0x35c457832589c2 0xdc59444ef8dfe 0x21c1f88368806f)))) (q (q (q (w 0x20541098aa50116 0x22944bd84971efe 0x35c45784ef160e 0xda601b88a30dfe) (w 0xf2c045847d02b9 0x2d1c08c85bf10ee 0x2f1c28b8179114e 0x20c45958d310b16)) (q (w 0x13f4454889d06d2 0x1a4458388a512f6 0x22bc01b88a309de 0x35ba01bc6ff01ae) (w 0x3b6c2d843698882 0x22b44518e49099e 0x26fc29c4497806e 0x138469884f30f7a))) (q (q (w 0x22bc4bd840b10a2 0x25ec4c686ff01ae 0x13be37f80d7115e 0x25ec201855d14ea) (w 0x146637f80d7115e 0x13be2ce853b09dd 0x22bc4bd8403092e 0x162a29cc6ff01ae)) (q (w 0x25ec28c85391a62 0x146637f80d7115e 0x165c2c8852b0e39 0x146458384090806) (w 0x1bfc06b88af12f6 0x1c9c19b889a8a73 0x3b6c3de865f008e 0x14e44518e490c9a))))))) (q (q (q (q (q (q (w 0x100c01b88ad10a2 0x22bc4bd85191062 0x13ba19bc6ff01ae 0x100c19b84970ade) (w 0x1bfc06b88af12f6 0x2c6a19bc5191062 0x264441844ef837a 0x1c9c44d85850682)) (q (w 0x197c0238557092e 0xdc4568e490882 0x35c457897b1146 0x15543d644978dfe) (w 0x392432684971caa 0x22bc4bd88a3006e 0x2a4224bc6ff01ae 0x5e62c4851702f2))) (q (q (w 0x37e228cca2b0e65 0x16742cf853b094a 0x2a9429881231016 0x165c19b897b02ae) (w 0x1bfc06b88af092e 0x25ec270815c8a63 0x57637f80d7115e 0x5e429ccd311ca9)) (q (w 0x25ec298883102ba 0x1bfc06b88af066e 0x20c42ae831c82bb 0x125c0ae84e70ade) (w 0x35c457897b066e 0x22bc4bd85390dfe 0x25ea0aec6ff01ae 0x1bfc06b88af0a22)))) (q (q (q (w 0x37e44054179866e 0x167429d8aa50426 0xdc45684bb066e 0x5744bd81790aba) (w 0x125c37f80d7115e 0x1bfc06b88af064a 0x5763038278806f 0x16d20bcc3bb0e65)) (q (w 0x145213cc5b9127e 0x46c182431d8826 0x13841094325859a 0xeee1ac8990866f) (w 0x31fc53580e307bd 0x15745af449781b6 0x14e62a98e548a63 0x14ac29888a30b06))) (q (q (w 0x202a298c4e109ea 0x14c419b83f11bc6 0x1cc2298c4e109ee 0xd5c1c645578c72) (w 0x259c12d8e2b0efa 0x1f3c3da86ed0e66 0x181e2ae8a0a8b17 0x193645184e10a26)) (q (w 0x1934344c0371161 0x29ea326c4e112da 0x291c326470f8e92 0x30dc298464d8a62) (w 0x157450586888e3b 0x4244a5471d8e3a 0x228c2988e55148a 0x228c572864d0e3a))))) (q (q (q (q (w 0x8bc1d345318e3a 0x33d424b898c8c9b 0x153429c449789c2 0x1c76134868c8a73) (w 0x1eb61f887971859 0x16fc60b80511b95 0x2b243ab89c28f6b 0x12be23f84ae8eaf)) (q (w 0x8ee197823b04bd 0x35cc23d425f83fa 0x11ee07e88a0865f 0x5e4715825b0559) (w 0x1bb42b88db9126e 0xfe410e8c2a855b 0x48428985170db2 0x204601683e6843b))) (q (q (w 0xdfa254c4a9125d 0x1d6a1bfc10b021e 0x23a240ac10b021e 0x103470a49bf800e) (w 0x13ae27589bc9457 0xb1417582fb0ecd 0x2af413483088ecf 0x3d6401049bd83a6)) (q (w 0x17942f184730cda 0x2ae45988020948f 0x1bec30085ff0936 0x170c16284e50db6) (w 0xb945234a758442 0x29d43b380e3126a 0x1be419a86fb0672 0x86c27286db0676)))) (q (q (q (w 0xbba19cc2c50b86 0x178c124833b8206 0x170c0e98229035e 0x1d9e19c801f058a) (w 0xb942f1865d0e39 0x26f418483050452 0xce400f82c501c6 0x1d9c2ff86010936)) (q (w 0x9241774a478b86 0x8253ac1af0bc6 0x36924f5c9eb0dee 0x3b436d89eb0a5a) (w 0x291c53a8229137a 0x1d9c30085ff0936 0x170c00c801f0672 0x282443c4339858a))) (q (q (w 0x29441ee47678142 0xf7c0d889eb8bca 0x170c2ff85fd03ae 0x1fea504c7670672) (w 0x27ac0d887fb8116 0x1ac4de8ab893d7 0x170c4f581d70c02 0x28243b38339058a)) (q (w 0x17843538424937b 0x28ac79783ef07be 0x170c3b38a09137a 0x104c70a43398672) (w 0x1a9e05088788827 0x280219cc60b0671 0x6bc5d849bd89ce 0x278a4f5ce87145a)))))) (q (q (q (q (q (w 0x1c7418449e38ce2 0x2c5c59d46058c0a 0xfde1fb85e08e3b 0x28062718d2b09ed) (w 0x282655c82210df9 0x291e2a685531cd5 0x13da4ccc2cb1331 0x23401c8cc30daa)) (q (w 0x109421584d30d52 0xa0c54146a98c22 0xfa4263842e8507 0x94c22d877c94a3) (w 0x30541d483a50e1a 0x34dc3ad470d8ef6 0x11944e94a75852e 0x1bb44a487051d52))) (q (q (w 0x122c37687070a3a 0x178a4e9c96f126e 0x62c0c286590c36 0x367a050c0a110f2) (w 0x96c4b3418b8622 0x154c46b4879926e 0x26943534a7b8a9a 0x130e2aa84c2934b)) (q (w 0x18724c5c98b0d4d 0x355c79e461d8726 0x2af61b58f269523 0x3f1a495c16f1255) (w 0x355c3df4ae58aa6 0x16ae27385aa8f7f 0x27aa4a3c739128d 0x1cfc61049eb8726)))) (q (q (q (w 0x34639f80d0960f 0x2dda32bc6310cad 0x39cc75f4b178c66 0x2cae10b8eae9653) (w 0x3eba1b2c74906c9 0x1cfc7854b2d81ee 0x2b5e0448ad6965f 0x1c322c5cc030b15)) (q (w 0x25dc0c1470d971e 0x7340ac838f1d0e 0xc440ff41599316 0xd5c64841838556) (w 0x26b64d68a069663 0x214a59bc0170ff5 0x1c1a429c43f0dda 0x109259dc6ef0a3a))) (q (q (w 0x330c202868714ee 0x8b42e746878c2a 0x29de1858f36845b 0x258a59fc35f129d) (w 0x259a4b1c5c30c16 0x8a25a4c4830902 0x2d4e36b82cb1cce 0x17d25acc0071131)) (q (w 0x34a5aec25704b6 0x189469240d38b02 0x2dce18a889896bf 0x260e5b989831131) (w 0x1b925b9c0fd1161 0x2de64638b7792aa 0x165c1ad8ac5125d 0xd6c065898286b7))))) (q (q (q (q (w 0x20a25bdc59716f2 0x19c00780611536 0x1fd41218239060a 0x28c45108c4d1dc2) (w 0x76c0a883a90682 0x2bf44248285058a 0x35c1878ab306b6 0x165c5bd8b791306)) (q (w 0x234c02484268487 0x187c18782c51452 0x2dcc12148d398e2 0x260c0ed88d31537) (w 0x7aa469c24301e6 0x28a44c18b79831a 0x20a4592807b1536 0x3cc34888d309a2))) (q (q (w 0x234e1ad89830486 0xc3c1628ab31981 0x3cc0ed88d316e6 0x2afa469c9830486) (w 0x90c5b98983861e 0x19cc1cb89148487 0xfe454d830f1566 0xd6c121891f11a6)) (q (w 0x138c2a68ce08487 0x1f844bb81fe86b7 0x6023f0c3170356 0x6b410341818112) (w 0x1d7659a875c91a7 0x1eda54dc2e7123d 0x1ede2e180cd07de 0xdca556caad1761)))) (q (q (q (w 0x1d6c3b28b259bea 0x2dee162830496e7 0x215a5bec1d104d9 0x25dc4754857839a) (w 0x4c2475c38f1d0e 0x263a0f1c12b03c6 0x157c21f898f970e 0x19ba1bdc37b0aca)) (q (w 0x9aa125c24b08f2 0x1c2c3278abb026a 0x1bb44ff896710f2 0x15744a08bd108fa) (w 0x9e4387853b0a72 0x14c4450885f10fa 0x22c444e88a90e92 0x229c3148881006e))) (q (q (w 0x35c44e141358c22 0x159c43c426b8ca2 0x16fc55d855684f3 0x155e2a388b088f3) (w 0x2daa144c2891505 0x22a4196455f8f3e 0x1854247470b913a 0x1a263858688891f)) (q (w 0x226a385cb0d197d 0x22b436e82af0dbe 0x31a2157cb4516be 0x103c0bd46df8112) (w 0xec4e4417b89e6 0x3472207c6d51a0e 0x27d4450470f8ea2 0x228c06b85470a62)))))))) (q (q (q (q (q (q (w 0x2a1c4e140d7855e 0x16740378556855f 0x5c443e49418ace 0xb3433f49c98e92) (w 0x3240eb83030ec2 0x272444d80d9063e 0x22a467088a504d6 0x3661be80d7113a)) (q (w 0x184c0e6893d0611 0x44c088883101b2 0x142c26c86c70212 0x240c487837d0ce2) (w 0x22c41c8893712ce 0x11f429c857700de 0x19fe1ac89c281b3 0x226c06487cf0c9e))) (q (q (w 0x8ac452883109fe 0x2d4c6dc8dbb0e62 0x24f476486710452 0x22a442886d70596) (w 0x184c06c86ed113a 0x24f603788b1039a 0xfc4586c4d909e5 0x42408b880b0a12)) (q (w 0x1cc41be83090272 0x257c2ff83f90ce2 0x174a4afc1cd0c26 0x94381819d08be) (w 0x45c40587890c9e 0xc2409c879d1b82 0x22a41be8381070a 0x6763768927113a)))) (q (q (q (w 0x6742e9ca1f1135 0x7340ed895f0b7a 0x285c0fb8831127a 0x22b406c88a5124e) (w 0x22c437685eb1136 0x170c4af40d980de 0x226c0fb883101b2 0x24f403788b10dda)) (q (w 0x3b0c41840d9915a 0x24f406c84ff0622 0x22b403788b1039a 0x1d2442f887c81b3) (w 0x6764518881115a 0x13fe14b8d370e21 0x16f644e88a906b2 0x226c03788b11102))) (q (q (w 0x36645180d9033a 0x22042de87491135 0x10142e1899d140e 0x1bc45886111eb2) (w 0x24fc2a985390d02 0x36645188ad01b2 0x11044b68a791a0d 0x3341f7860b13ba)) (q (w 0x1a4434488a50b86 0x2824532880a833b 0x35146c5835b1456 0x16f630c85c31b9a) (w 0x16f4340c32d1149 0x228c06c8691033a 0x22a403788b11282 0x14c445040d9913a))))) (q (q (q (q (w 0x1b3206cc0d9033b 0x37047ae40dd81ba 0x2a0c1c083850462 0xe7c44e88a90ba6) (w 0x270c2a085490dda 0x36445383591292 0x14c44bd88b11142 0x16822dec0d7115e)) (q (w 0x151c1ac85d38e1a 0x202e7f28de08e1b 0x150c2cd845b0e05 0x22c42a38c9c927b) (w 0x35c45784fd12f6 0x4441c8880a81af 0x672405c5691276 0x1cfc75a40d781ae))) (q (q (w 0x155e01b8556915f 0x24f43838ced0b15 0x35c44e8b490dda 0x159c2cd80371162) (w 0x234a01bc19d0aae 0x186c45240d78112 0x226c06c80b9026a 0x67401b88a30b7a)) (q (w 0x676088850a826b 0x155e72a85391a75 0x95c34f846703d1 0x2f443818c5b16de) (w 0x1f742ab8d470a76 0x36e42bb88310f56 0x14c4450885f1b76 0x229444e88a906b6)))) (q (q (q (w 0x31d418888810d12 0x15745a386ed0f72 0x229c09a88ad1956 0x228c02388b101b2) (w 0x119e2de889b006e 0x2d1c6dc87b90abd 0x306404780350dda 0x228444e88a90656)) (q (w 0x36445385bf0a62 0x226c02388b10c86 0x228c67088a50b7a 0x155e09a88ad006e) (w 0x22a405c86230d01 0x226c02388b1113a 0x36409a88ad0b7a 0xdc45185311142))) (q (q (w 0x217c74387568173 0x229419786410cd2 0x229c42888810d12 0x16f444d80471162) (w 0x119c06c8135115a 0x131436a85311142 0x155c2718e5507d2 0x2e401b88a30a72)) (q (w 0x229c20d85b2865f 0x226c02388b101b2 0x12e409a88ad0b7a 0x119e01b88a3065e) (w 0x7a40f2802b0341 0x1df43c28b6f04ae 0x1ee43258bd10f3e 0x2d1c6dc8c7513fe)))))) (q (q (q (q (w 0x217c233853b0dda 0x11f405c88810d12 0x22b429888a1065e 0x228c02388b1026a) (w 0x229c44e88a9006e 0xde2de889b01b2 0xba05cc60b0f6d 0xbe34d869f0462)) (q (w 0xdb43d48ab518ad 0x26145ba40d98556 0x167c1178326826b 0x2e245c28bdf1b8e) (w 0xe1c1d3899118ba 0xc9e51680368343 0xda197c4cf1d1d 0x117c50d446786da))) (q (q (w 0xb1c4c48c388a63 0x14e618b887f145a 0x21fc1628abd14ed 0x72c29c4557800e) (w 0x155e0038557038e 0x1b1c33989cd0951 0x109a254c5f30bea 0x2fd22c5c35b1cbe)) (q (w 0x2eb46e38373095e 0x1ec03c88930b3e 0x24242b3812b0262 0x24a40d78ca30b16) (w 0x3cc556889911d2 0x247c030806d17fe 0xb145b487f503ae 0xc2c43f8a2d1312)))) (w 0x35f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,16979533911),(4,828761849185247365),(7,2751627281),(9,117658348609669),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,4026744837),(20,1157564208629350464),(23,2292184664060767528668248936874000),(25,277330607474187983474303238160),(27,1474612),(31,66800826099900788803485832),(33,950360688592978068),(35,16980385985),(40,56631627628551),(42,563017030409265229),(43,7382507579),(44,56631425687559),(55,139103724535895),(63,1126006022332702874),(66,70124818809616195195641989),(69,80273342496881),(71,508963389520404559),(76,15369691284),(77,55531914305541),(80,16980418723),(81,62870636662084321626095751),(82,539804728798110070748749037703),(83,58830650515497),(86,1031425481885761669),(87,1139510222869782592),(89,76471679385110996365615254),(92,76171182113334439884259496),(97,981902380337037398),(98,62128246104143),(99,139104395993293),(100,1819512527936544812),(101,62126769479721),(102,15504023716),(104,9335137989766461898914),(105,1153045214363123871),(107,8560320675682782093445),(108,76473450290564718604460194),(109,14899929286),(110,549493036112060435),(111,262463237818372264576912883718),(115,8338914727846705537171),(119,7584096333),(124,130857387728967),(128,1062975420302393508),(131,139102650646687),(143,16711999657),(146,963857191810539654),(148,125909249368228),(153,990907378823217284),(154,633901773564526864856119681192),(156,1040435979473903751),(163,8389140539),(167,14610298723676486729769),(168,101167217836179),(172,8560329687830376128681),(174,1085494519158989007),(175,68727060570153),(177,8191075032088595030158),(179,170159960956082824858320945074964460486719),(181,999917327729754271),(188,13503566162689428013134),(189,75264192591706141459120296),(190,103911432658985),(191,1044962118283829335),(192,8560118009301302583429),(193,8892375584755768672420),(197,106114818891945),(206,51682885550111),(207,10773348923201055662084),(208,3911146644471756103711),(215,5111734254995562952479857007624279),(217,810742502202318980),(218,68726725271643),(219,1026915284316102788),(220,1026919682362613892),(221,1026919682631049348),(225,633898146602654646518383493313),(226,968375086095712366),(234,6510272591),(236,1035923583082487942),(238,3726584609449915523078),(240,60480052248614),(241,1842020080779862036),(246,30830043577577798159613956),(248,1035946123473518759),(249,71335183677961894102401192),(251,5839003679),(252,8560226106688281059493),(253,118211594215559),(261,279806488991807466298143055913),(262,125351506649129),(264,68726859505751),(265,14430126215),(266,1806001728584532012),(270,8191322747111201423463),(273,67627347927078),(275,508963389251969062),(276,102266259734690),(278,486444291670286381),(285,105016045478050),(287,1819512527936528430),(288,68723839246367),(289,138555177050236),(291,131948576514089),(293,138554371768461),(300,8388993063),(303,472950223541155074972583215240),(304,131957436063921),(307,1080995317578129614),(309,68726255534125),(312,876630),(316,68725987008559),(317,4612235482323690332168),(321,68723839148049),(324,68727060570129),(327,16711950529),(329,1121502422034014358),(331,335877),(335,8892375605099149762725),(337,4362444841),(339,77380587593332631719485585),(342,2535578531065556493629093774336044),(343,68723839303725),(344,508967235126427693),(345,14026547292),(347,90713736257556),(348,1080969475564830864),(349,123160269340830),(353,120897083408414749952999442),(355,7121258459653295325332),(359,1139534964633067667),(362,56631157776391),(368,65894242622850079749456006),(371,828724460756123735),(382,563012082606710825),(396,1026920227353051177),(397,4612194981816908029993),(398,1040449725516660871),(402,118209849376915),(403,869298643609600052),(404,62129320009773),(405,563012082607079492),(406,563012082942648386),(407,633898146381262183639578845353),(409,16040042590),(411,1761415),(412,15504023733),(413,846776247694688403),(414,563017031214342189),(426,1134993975837990965),(429,15369773275),(433,936862535100989575),(434,596755108134178589692453453983),(435,32039855025576994484535337),(436,123160269267102),(441,15053052129185513586754),(442,138551351550132),(445,123315045795675641727344706),(447,262463238002884740210099412996),(449,15503908999),(456,6308945939),(459,60480052568134),(460,105014904504479),(465,968389381894733921),(474,1819516378978721845),(475,6510305367),(476,123709488251087),(477,8389140511),(479,549493036447842323),(481,756691608481226772),(485,18777576767992760172867338799126511682),(489,80273342496835),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(506,125909182554260),(507,8707908163813708087502),(511,1468220762757849094),(512,1468229558850871302),(519,70126147096801536703266953),(520,1013430326641557663),(521,1044962122311327879),(522,1035945575865442438),(523,262474119405294048980687765580),(525,122603936030823),(529,123709890871459),(537,1135030266031128724),(540,138553766846531),(542,968379483134885918),(543,15053020595190753755202),(545,923326993851793540),(547,283753167957860360),(548,932334193106534532),(550,8302025738897511932049),(551,986377388634980484),(552,62129319927895),(553,119860593524899),(556,13154099221),(558,60479448145951),(563,139101174472756),(565,127557107761288),(568,1044958823038181538),(571,1035950524204638342),(572,2474709017822294281570707713679404),(573,117659824472085),(580,4058707082415199346758),(582,77380144655278989490192553),(583,1121523315238371524),(584,8560325195776425787526),(587,122060556394658),(596,623962887852955011964107014182),(599,56630687965263),(607,9445818456959310487711),(609,139103053660256),(612,112713230590085),(614,633898145016045481903657476258),(618,1085491220019945617),(623,1751949738842415122),(629,1017935026518900883),(631,91816133959750),(639,3911101593082252460073),(640,1153060607929073883),(646,1139528366354800704),(652,486444291402006590),(656,441403896880578610),(660,2150185501824502583400235148558340),(662,138555311235258),(664,68727664648261),(667,2028404386586195586886435954900998),(668,76169447894181291301585020),(679,91811972677640),(683,7121258456901496021079),(687,32039854985043497856811012),(689,53332488708127),(694,53331683303455),(709,76170776257926177945092220),(710,262470492037476332791379714052),(711,106115422797974),(713,9150242661430939549736),(721,1122326),(724,9445746393866908999839),(725,123709756727431),(731,62125158744081),(736,213861857525859),(738,15436906723),(745,309514329667076999896671723580),(746,508962287793840164),(747,8389402704),(748,557139516642199168391499210897),(750,8560320673483221794948),(751,67077792981023),(763,1121523314164293729),(765,8389402655),(770,594281042661921448489972449430),(771,14966300769),(779,32989308690452),(782,106114617516182),(784,16711983273),(791,68725986926609),(794,121504424476732),(795,896320791397974151),(796,56631426015279),(797,968382784689938452),(798,12818325564),(799,47830098051079),(806,35738289152045),(809,13429734148748914294828),(810,13429788193594314162220),(811,37480722248663321169739820),(821,1116979577060253749),(822,1135039063399170220),(823,1135037413527748780),(831,8389492801),(835,75264487748621819339898977),(837,131957436235950),(838,131957436039342),(839,131407076245678),(842,1080956829100482672),(843,34156065550757746746867777),(851,1966243),(852,5213195835124347337695294567530593),(856,101166210342935),(879,1044949476517945477),(881,88859811116179601865359365),(882,17181909185),(884,1135012671562997812),(888,68725651243067),(894,138555311210682),(900,68726725247036),(901,8818579599613415014568),(902,4612122917074501124161),(903,76171514195261264894886080),(904,262469584900340221156704436228),(905,9298280541413594202260),(910,1080969473349263401),(916,139102583545977),(917,62128917176382),(928,1237129),(931,136904701649089),(935,62128782958640),(937,626472622134718654160500687036),(938,1751936540138848260),(940,1769950938648330244),(941,1787965337157812228),(942,77380550483645312028500135),(943,1751958533056086060),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(947,1876131),(948,16107003984),(949,9335083926778918805640),(950,3252489),(951,3350793),(952,9445602263833614090415),(953,3318029),(954,7382483003),(955,3186967),(956,3252503),(957,68725651284013),(958,262470492037476332793191841836),(959,3350807),(960,127557309071495),(961,3318043),(963,3219749),(964,3252517),(966,3350821),(968,3252519),(969,1842008535035191302),(970,8523224515654848331863),(971,968382232652865668),(972,1769972931565568044),(973,1787960941393371154),(974,1783483730447679532),(975,14352044320389790793794),(976,1819512527466643500),(977,1842030525603495980),(978,562979093835259945),(981,14499618272979467206722),(982,127008023027874),(983,1017936126030790834),(985,8855482117502896029894),(986,2150190464162982029997873553358852),(988,563017031214809165),(990,981902929958592674),(991,1139543209829376169),(992,3318085),(994,968375086901174407),(996,809646941758216480777805856834),(997,3318087),(999,14942340130748496445506),(1000,224307217989731),(1001,14610298737421724516418),(1002,37480832969660160073408558),(1003,4362584123),(1004,9445602263833614090399),(1005,262472305868950137102397882384),(1007,2990417),(1008,70126147015728496335175842),(1010,80273342496875),(1013,756685010740740136),(1015,1026900988382969956),(1016,864771401797632064),(1018,1134987379439861884),(1021,131951194325124),(1022,13758783636),(1024,963850593599782998),(1025,81923415244853),(1027,1035908187637710950),(1028,1008886589873487968),(1029,32040334685965505014628383),(1030,586853704731351957705168593062),(1031,1220745),(1032,178125984538633),(1034,1787965338030366724),(1036,76169411036720840718901395),(1039,450407795855368232),(1040,32988905766917),(1041,59929893929037),(1045,56631627358255),(1051,711649014467035166),(1057,47831507435527),(1061,125908847050900),(1063,1067480668794552456),(1065,2535581006945192283979031268245550),(1067,8560329687830376030344),(1068,4612140932571314167849),(1070,486444288650321940),(1073,16712081577),(1075,77380587498685011130130452),(1077,307043285697658108429258465321),(1079,1153060607929049247),(1080,8117022288983473070116),(1082,1040435979876712583),(1083,508967237811183693),(1084,8389378095),(1086,1153054010859290784),(1091,454900949786730537),(1097,1842020080779714564),(1103,1139534411655708806),(1109,3557105681),(1111,626470504780333200254396809376),(1114,139104932995241),(1120,1121523316177797284),(1125,2150098844208105591415721020260358),(1127,132506520920200),(1131,1117012568181407864),(1132,125909249368197),(1133,42540184495342543738156835537660690592),(1134,1085493419378278533),(1135,4362510384),(1137,1824005682270093316),(1139,1116972980930379896),(1141,477902588161206403386632634501),(1146,16712081601),(1153,8389255239),(1159,68725315878991),(1164,14765301893),(1169,14647210247115820941390),(1171,563017030409134125),(1173,8301967182756440096913),(1177,463924093772251215),(1178,104465954152598),(1179,8389378110),(1180,8523413666835372630078),(1182,563017030140936269),(1185,51682885394454),(1186,16846127252),(1187,1139547611030364308),(1188,8389361724),(1189,123709488226454),(1190,14094344325),(1191,4026966066),(1192,8301791526421677801502),(1193,8523224515651023069206),(1194,1157562001754161216),(1195,9297884160865784561694),(1196,9150310206077084893214),(1197,2150173131189928875084353894891550),(1198,2231327530823468069538875275051074),(1200,8338793068526037368872),(1201,127008962699430),(1202,127008023134358),(1203,8389509214),(1204,60479448473622),(1205,127558852304982),(1206,15101214925),(1207,8389509182),(1208,16912310332),(1209,56631627620431),(1210,140754200436920),(1211,869296994543542434),(1212,14765629588),(1214,12818325552),(1215,5838635027),(1216,136905372786913),(1217,16711999669),(1219,968375086901149855),(1220,103366442524819),(1221,1044941228771451043),(1222,14765711508),(1223,1010196855158174857030609248322),(1224,4362567711),(1225,32038969482772916761436166),(1226,6510272592),(1227,62129319952446),(1228,105015374389413),(1229,8043748805519661613206),(1231,463926289976598566),(1232,1153045213558087839),(1233,120410952949910),(1234,139103590449315),(1235,116010826121366),(1236,6308741171),(1237,131407076188334),(1238,633901471333153050184327495877),(1239,2150170653798176453410861072367660),(1240,14094213253),(1241,68727664771125),(1242,8389402677),(1243,454896551270359060),(1244,68727664812092),(1245,563017031214735452),(1246,1139534965237276850),(1247,68177841807427),(1248,127556502822921),(1249,8389492796),(1250,138555311251631),(1251,14429757573),(1252,1085491220019945631),(1253,1017933926738911410),(1255,16712007861),(1256,35737685041172),(1257,309518863655463425418335862844),(1258,2271904730338006202848682145497134),(1259,70126220694607953212260484),(1260,4362469407),(1261,2150190453584585897409895756611588),(1262,76171182117838041390874820),(1263,623994324093810174514053849224),(1264,1139514621721690274),(1265,16040583293),(1266,39035414544391),(1267,9335137994714264223906),(1268,101167217803412),(1269,1031430430359199906),(1270,3726548576803800514580),(1271,864792295672823956),(1272,1044961022799741061),(1273,1044949475913769093),(1274,6510313559),(1275,14966841469),(1276,12027772588649064611918),(1277,454892702644117542),(1278,4362510367),(1279,8389492828),(1280,120409678053511),(1281,486444289657053225),(1282,103366442377268),(1283,633901471333153050184327495884),(1285,8389402718),(1286,563012080190791721),(1287,62128917299217),(1288,8389361717),(1289,2751643665),(1290,117658348167263),(1291,36876370028337545041420332),(1292,1237012),(1294,105011749986407),(1295,8389140542),(1296,103366442524836),(1297,7121271970452378763414),(1298,140752589529248),(1299,1139516820946182196),(1300,136901345706132),(1301,127558852821127),(1302,869298644079460514),(1303,1122324),(1304,136901815607429),(1305,828761849185280148),(1306,136901815607460),(1307,136901949825174),(1308,1139547059999326328),(1309,454899300049428500),(1310,9150598493084864209016),(1311,122609909473438),(1312,58337681405931764137058449),(1313,486444288650149893),(1314,1220630),(1315,1013431426019033128),(1316,1013430876330254481),(1317,12684107824),(1318,1121513967375269952),(1319,434184),(1320,132506722082952),(1321,68727060865116),(1322,8389402711),(1323,15101255839),(1324,3556835333),(1325,7933032305682778603656),(1326,563000534983155732),(1327,131406069620886),(1328,1013431426019328133),(1329,963862685744357416),(1330,16779067539),(1331,62126769537065),(1332,1040437078246555688),(1333,14899929238),(1334,35738154770449),(1335,76169411045734638519992468),(1336,138551351550127),(1337,224305472905220),(1338,1787976885251416082),(1339,7121258461852519940258),(1340,123708883902597),(1341,1117016417478754424),(1342,130299712094256),(1343,1044949475913932933),(1344,14430011540),(1345,8389140528),(1346,999901932284960910),(1347,7315398701),(1348,8389042212),(1349,2048766033420227578026672261546020),(1350,117660093538462),(1351,60480052420678),(1352,1139516821416091817),(1353,77378373727310567179542673),(1354,13154820243),(1355,2211045118801780238390740591689772),(1356,67077793439838),(1357,76170812966726053141397591),(1358,614087781132905173920030982280),(1359,1044962122512515238),(1360,123709756727494),(1361,118210788761747),(1362,14430027923),(1363,1117010915222388856),(1364,563009333827960868),(1365,152464114416257645017047235912217982550020),(1366,869294245563105404),(1367,60480052568102),(1368,2271899778577775274351287710793772),(1369,16711983288),(1370,8412562077158187901096),(1371,7342632901535245418628),(1372,131957435981998),(1373,33551491928950896100589612),(1375,16711999672),(1376,69521019982594984262156422),(1377,62129320009766),(1378,17181909233),(1379,7584145475),(1380,62129655570480),(1381,67627549253702),(1382,123709756727446),(1383,1044949473967538311),(1384,88255311515560969450618884),(1385,626468994951359375908892221589),(1386,136904566931604),(1387,623994323909329234522948313221),(1388,563017031214735420),(1389,14765432979),(1390,16980582593),(1391,1135024764445753439),(1392,16980582641),(1393,29140346839060),(1394,140752589668557),(1395,9445818460806594298029),(1396,77380144848956866029813934),(1397,136904567292102),(1398,77380144655277889709949088),(1399,1040435979876712623),(1400,138554573168781),(1401,136901949825159),(1402,846777897163235461),(1403,8855446084306689687696),(1404,68725315715103),(1405,1044962122310688903),(1406,62126769381407),(1407,1022418282630906004),(1408,9445818464106740195504),(1409,9445818439364506828960),(1410,1040432680938946695),(1411,9335137994714264338594),(1412,8781650092015765151889),(1413,8449437547608159715461),(1414,14765555795),(1415,101167217893526),(1416,76473819184912146277613718),(1417,1044962121102721159),(1418,828744802392399966),(1419,33854018585804027250196524),(1420,9445602261634188050582),(1421,56631627399206),(1422,1139540462862303355),(1423,68725315739679),(1424,2150168177918171692144604718940204),(1425,76473118411319672397496482),(1426,1010278759882453748156994256962),(1427,68727060865084),(1428,101167217688724),(1429,70126110122239799630094505),(1430,3557064723),(1431,626470506219260305545947848866),(1432,68723839180817),(1433,1139516821281816738),(1434,138551150149807),(1435,8855419053362740609158),(1436,76169447894176891979923486),(1437,68725852823612),(1438,1135033556780195901),(1439,8389042226),(1440,99517144924293),(1441,136904298733749),(1442,2039977),(1444,8389271631),(1445,15053034108739421585474),(1446,307042076661112988414421516332),(1447,7932991765587738935428),(1448,6107619350),(1450,62125158727697),(1451,454896551270432809),(1452,756672915240050728),(1453,9445872482559229968544),(1454,56629546967087),(1455,16712081633),(1456,4362444817),(1457,4612194980714644938793),(1458,16040017982),(1459,508967236468842544),(1460,846777897163571333),(1462,2150185509078721687470102641188901),(1463,8187682863),(1464,62128917282893),(1465,2292174757820628459957757730144260),(1467,1121502418409619520),(1468,90712930852872),(1469,101167217819798),(1470,8781505959783715422343),(1471,495455339417157668),(1472,5111781310923520682971924176175264),(1473,279807395833728110513388732462),(1474,6510305342),(1475,123314603042287727034376258),(1478,138003139313814),(1479,8389484636),(1481,7584178224),(1482,138553499295951),(1484,25994340227052891329839108),(1489,968380035106226335),(1490,118210453479583),(1492,16980263117),(1493,1085495069049110703),(1494,794715),(1495,120960373399685),(1496,106115490029732),(1498,1049460773397897378),(1500,77380144655278989489987729),(1502,1135043453593067614),(1503,15053052129185513480258),(1505,1026918033095172228),(1506,99515802632259),(1507,15503966423),(1509,106115624247446),(1510,55528558764037),(1512,8389361723),(1513,1139547059596288120),(1514,6510215199),(1515,222655533981702),(1516,62129320009798),(1517,981897982156210240),(1518,7121289988699447361695),(1519,6308716575),(1521,1220616),(1522,68727060791341),(1524,108312969494662),(1525,463926291520200745),(1526,307042983687519092713074475052),(1527,8191322725117680476198),(1528,1135043453593067613),(1529,277330607695589446404865884176),(1530,277330608654923736974124138512),(1534,342311506240749574),(1535,106115490029716),(1536,14462535618802949144606),(1537,876638),(1539,6308765755),(1540,7181475876),(1541,32038858743756181790359570),(1542,8188076111),(1543,2150158270771006118243477641109550),(1544,1135025313731870844),(1546,68725651284027),(1548,59380540940324),(1549,1117025213370474616),(1550,56631426293839),(1551,139101174407316),(1553,178126320082948),(1554,563009333827764284),(1555,59380540940356),(1556,139101174407332),(1557,968378385436033183),(1558,15503909014),(1559,262470492037476332790708486148),(1560,96114104160348151795269662),(1561,68723839295519),(1562,4362469423),(1564,9297974246605583335548),(1565,6510313503),(1571,122060220555414),(1572,12684599388),(1575,9445872513900143411373),(1576,454892702778163205),(1577,14942340134597927993410),(1578,14610298741271156064322),(1579,1085473625552068770),(1581,309519165997544756919495245870),(1582,60479649619999),(1583,1080983771162443888),(1584,486444291670548557),(1585,896315842521899142),(1587,14429888645),(1589,118211594543263),(1590,68723436593188),(1591,67077122302031),(1592,127557309087877),(1593,508963389251788831),(1594,68727060881470),(1595,17181909173),(1596,103912238432348),(1597,508966138433806377),(1600,8523395679379461947524),(1603,60479448293407),(1610,3557105669),(1611,277331515939669825596911108140),(1612,56627600588807),(1613,563017030878896181),(1615,138555311210687),(1616,14315177864286972772396),(1617,108313439436965),(1619,68725987065947),(1620,1153045213557817503),(1621,68727060881502),(1622,139104932864184),(1623,132504104542371),(1624,139103322013844),(1626,9335137974922450845856),(1627,1134999471584419880),(1628,7121303492346201759784),(1629,139104932602040),(1630,963862685744332840),(1631,8486358059002610696360),(1632,68915560935102388437680260),(1633,9187550532977523703905),(1634,1121526065091354820),(1635,756692158707171368),(1636,14430027926),(1637,105011749773343),(1640,130857387729111),(1641,454899299512557573),(1643,105561505751093),(1644,14765711556),(1645,53198824209243672341971077),(1647,7121258456349928054824),(1648,15369732306),(1649,1126026365982359730),(1650,69520245219348836665966726),(1652,9445818463007429894320),(1653,14430027911),(1654,68725987041367),(1655,8302025743298712838329),(1656,1126026915805282482),(1657,8389156914),(1658,14765670533),(1659,434198),(1660,1153054010859307228),(1661,7248584771),(1663,6510272579),(1664,1071984270167023831),(1666,55529833930793),(1668,454892702778335252),(1669,15369650324),(1670,1044962121572974728),(1671,129757943210148),(1672,118211594543254),(1673,17181909223),(1674,14094540948),(1676,35738288988177),(1678,140754200355045),(1685,12080816263),(1686,129757943210210),(1687,35737685082132),(1688,16980304077),(1689,14698111124),(1691,5838807047),(1692,123709487833223),(1695,15369732244),(1696,1153045214430232721),(1697,15369142419),(1699,1013430876330262687),(1703,508967236401635369),(1706,132506520838351),(1709,15369732311),(1710,122060489285782),(1711,139104396026004),(1712,1085495068646211720),(1713,91816133935174),(1715,139104932995256),(1717,139103322128580),(1720,55531914371117),(1723,125906229469332),(1724,16106971203),(1726,114362498031749),(1729,8818588628804915822788),(1730,5839044627),(1732,10847149439983603220486),(1734,99516138307731),(1735,123709689569415),(1736,5839142943),(1739,9445872508950931742893),(1740,47833118138390),(1741,41786072432646),(1744,12818817089),(1745,1085494518890414276),(1747,14832083004),(1748,117658348167260),(1749,55529364168745),(1750,869287647956426902),(1751,53332421533776),(1752,62127776063527),(1753,2515298598550835422096582739853378),(1755,127008694296791),(1756,7382720599),(1757,7382687775),(1758,6107619359),(1759,3763487110841554223108),(1760,262472003526792244406432153644),(1761,124809335308436),(1762,5838725128),(1763,6510329933),(1767,136905171460311),(1768,8412679160296561352741),(1770,8892344059559182352544),(1771,8892402627796626940069),(1772,9445800424966601416864),(1773,247607956756593339174916005894),(1774,32038674249289998237229062),(1775,1008926177124515936),(1776,262474421489161483201370275844),(1777,14899929235),(1778,115462479855749),(1779,8560118009301034123397),(1781,67077793480783),(1782,5838725140),(1785,103366241099940),(1788,120960239321221),(1789,12148088965),(1793,129757876101346),(1795,139103322169540),(1796,1237045),(1798,10773132750418941878293),(1800,109408991109221),(1801,62128917282833),(1803,869295895099048086),(1806,14832607357),(1808,342311508388257798),(1814,14765711493),(1817,14831853655),(1821,1139543212245418148),(1824,12752191651),(1825,75319768064038),(1826,29140078370836),(1831,14765555733),(1832,104464745939091),(1833,7121289990347640266801),(1835,855785095411523719),(1836,508966136890007593),(1837,55528894382085),(1838,1135026966690889852),(1842,7121294492298605027490),(1845,981897982156013608),(1846,9445602263832808669344),(1849,101167217795220),(1850,56631627382820),(1851,9445818463006959730857),(1854,5838905375),(1855,125906699329705),(1856,4612109407376003186714),(1857,9445818464106471358633),(1859,106115691282594),(1860,127005741097110),(1861,1040435979876712617),(1868,8449478080004202184840),(1869,1008893737839919200),(1870,67077793103919),(1877,67074571862063),(1878,62129655119919),(1880,722987208043732522256977526788),(1884,1116980128896811128),(1885,16980336836),(1886,1013422629388877957),(1888,869298644079419554),(1889,6789203551126641369119),(1893,9150598493085333971064),(1896,56630687948822),(1900,132506520756388),(1904,1134994527406293116),(1906,69521647352037471857410101),(1907,62126769537041),(1913,1071983718196207782),(1914,116011228922022),(1918,508963389050462239),(1920,1842020080779690001),(1921,262470492369526738817313308689),(1926,60480052453383),(1928,9261387048868261929054),(1934,633894820470041541673427026088),(1935,17181909221),(1938,132506654990502),(1940,9445872497398072647721),(1943,1044961022799421573),(1946,8855482117502895767718),(1951,62129319993438),(1959,887268506998317097),(1963,72845455265533977341075592),(1964,132506655146191),(1965,9445818463007429484711),(1966,302088502893881115386365616172),(1967,76473819441645366543745186),(1969,65894242622850078675615876),(1970,1153045214430617759),(1972,9999933471),(1973,20605326116852563957543899932555493420),(1974,72543851216126900073390192),(1975,307042076661112990063823175724),(1976,1153054011261837488),(1979,105007722864657),(1982,418872699906048006),(1984,139104932913377),(1988,9445818460806728515759),(1989,508963388580700191),(1991,138001461330070),(1994,508967237945114662),(1995,139104932995303),(1996,15089945617330784911409),(2000,124807321944214),(2002,124809201172684),(2005,77380587588826833874542796),(2006,76473745614135025456283816),(2007,29139474219027),(2009,139104932921569),(2011,32040260759363875550429190),(2012,98966181159044),(2014,1819512527936520236),(2018,1139532215585407016),(2021,981897981686448192),(2022,77380587593326032837787810),(2024,633898146602645627224366383278),(2026,88258853303950413241057284),(2027,4362461225),(2028,139103723774005),(2034,180229),(2042,18611342099260499994968268330653261830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f740b6800f1051 0x6dc6f682391092 0x3cc5568899035e 0x28b41628b6917fe) (w 0x2ce20d7c30b10fe 0x6bc6f688491dc2 0x28b45ff8b6901e6 0x6be162830b10fe)) (q (w 0x326473a846117f9 0x30ea2cdc9151832 0x21fc53b45bd8a76 0x5b466d45f5858a) (w 0x13e471989088c97 0x1fd41fc84e50b16 0x166c2e380ad0952 0x6340f380711946))) (q (q (w 0x6f407980f505da 0x2bbc48f85f503a2 0x85c1c9830b058a 0x1fd20f3c1af1132) (w 0x20a2254c30b02a2 0x1c403d84a90c96 0x74444c818d0a9e 0x30e212ec25d04ca)) (q (w 0x97417642658206 0xc2c16281d104ca 0x9746f6884884bb 0x6bc10b85f503ce) (w 0xbb40248a80835f 0xb140918c1104ca 0x7ec13241e791f6 0x13840f383051652)))) (q (q (q (w 0xc2c16281af11f6 0x1df474e8ab0835f 0x79e49b87310916 0x7ee3be82751561) (w 0x10aa12ec2bd167d 0xc743fd42758f5a 0x13e65658a988953 0x105e2b3890f082d)) (q (w 0x13d427d84e31f95 0x21142b787328a9f 0xb145e5829306fa 0x24bc3768b43120a) (w 0x36a2149c8f515ba 0x1fec2a38123023a 0x26e22c5c103020a 0xa4c2c58bff0682))) (q (q (w 0x2d0c49789050dda 0xf42149cadd11ea 0x24121e8c36d01b2 0x1cec2c5c92f136a) (w 0x2fca2cdc28f0dca 0x65454445f595c6 0xdc47a859a8c97 0x3d3c27d42938526)) (q (w 0x24422cdc53b0e02 0x25e2334c91b072e 0x101c21246818aa6 0x1c52a892e8d13) (w 0x282c497470191ee 0x1fec5228b0a8e77 0x2f2c08481230236 0x1a9c4f582c50616))))) (q (q (q (q (w 0x1ea62b4873a8eaf 0x1d5c47b87b7800e 0x39943f04757925a 0x6a404281768fbb) (w 0x1f861858988810b 0x1cea418cdfb006d 0x1f1447b8a15000e 0x1cee01b82c50616)) (q (w 0x55c39d88310ff5 0x1cee149892d120a 0x1a9c39d8ec10fc1 0x1edc18c473b806e) (w 0xdc3ab873b112a 0x1cee4828293125a 0x19a23f0c2cd0ff5 0x14fc5fa8d5b0906))) (q (q (w 0x16746e3859f0a76 0x29ac28a855d07f2 0x13844708921185a 0x3f40bb80bb1432) (w 0x2ee39d8157120a 0x11fc029880b1b7d 0x142c1c8859f1b8e 0x120e676812f1fca)) (q (w 0x1c2b48111125e 0xa4c49680bb11ee 0x1fea05dc9051242 0x33d42c885c501ce) (w 0x29ac6888d5b131a 0x1674084853b185a 0x1384109856f0256 0x162c00388f701fa)))) (q (q (q (w 0xa4c4968157120a 0x2a444bb8b808b17 0x2f2c44a8ec1071e 0xc2c48286a70632) (w 0x39b45e18b808b23 0x2c6451682e916d2 0x1d5c2c880070e96 0x241418582c50d4e)) (q (w 0x1ea447b4591925a 0x19a6081811b183e 0x23dc0918c670ff5 0xa4c49686690f6e) (w 0x2ec2c580370b22 0x1c0205dc9050526 0x23da2c5c037174a 0x26d44978007020e))) (q (q (w 0x24b42c588450d4e 0x1c497458b908a 0x162e2c589048b23 0x162a004c2c50011) (w 0x58205dc2930176 0x32822c5c1650942 0x270c0ca875508ca 0x2a2442189491c8a)) (q (w 0x19a601b80fd06be 0x18b45168e8715dd 0x4140568b691466 0x3614334830b058a) (w 0x21c6be842f07f2 0x24bc47086a709a2 0xfc401281db008e 0x4241ca89348e03)))))) (q (q (q (q (q (w 0x37140978037108a 0xc2c01b473b949e 0x1ec527873b0eab 0x19a2380c701104a) (w 0x2cfc54482c10326 0x64e01b892f11c2 0x64a1dfc2c1077d 0x2ad40a24193808e)) (q (w 0x5a40b08a2d0b02 0x474183806703a2 0x37b4422839502e2 0x1a9c2e38cc101e6) (w 0x1fec162830b03b6 0x1b40308426828b 0x1606035842682c3 0x19a60b0830700be))) (q (q (w 0x27ac1ad83ef1b1e 0x5443fd81451222 0x64c0ed86a70616 0x13bc48841458e02) (w 0x154c1be8d5b0612 0xfe43de891b126e 0x2a944b28acd0aba 0x1a9c166811b1bc6)) (q (w 0x24420c9c4e1125e 0x319c01b892f0c96 0xd6c4b68c5e89df 0x84c0c987fb09de) (w 0x64e02384e10772 0x1fea277c30b16f5 0x23da380c1230236 0xc0a0a2c1450326)))) (q (q (q (w 0x1fec1668de313ee 0x24bc3808b4f0816 0x21120c9c311008e 0x24bc1be839515f2) (w 0x13d470e83c68e77 0x1a9c09e80e512ee 0x3db40b2413d89ca 0x25b40b8813d0b16)) (q (w 0x33dc01b413d89ca 0x5922c5cd8d02cb 0x4442c580e5058e 0x72c3fd813d108a) (w 0x24bc353861d060e 0x64c47b873b0622 0x1e2c7ea413d808e 0x1447f28bd7152a))) (q (q (w 0x16fc73e8ded006e 0x3a2c685891b1222 0x238416680ed01c6 0x64c47b873b0622) (w 0x225409e8109008e 0x16fc3c58ad08b17 0x37b448d80fb17ae 0x363c21686191cfa)) (q (w 0x13dc488854d07ca 0x22544708d0b09ea 0x1ac77a8f69009a 0x162c3fd86950396) (w 0x64c47b873b0622 0x13644a813d008e 0x211408e81170ff5 0x13644a813d009a))))) (q (q (q (q (w 0xc44084800902c9 0x11e4487877c827b 0x15042a486cb057e 0x16fc4a482db04d6) (w 0x3f41af89110dda 0x2484004803711b2 0x3e84023892f11c2 0x73448d83950622)) (q (w 0x2e8a0b2c13d1b5a 0x59447b8585188e 0x7f209ec311027a 0xc04165897714f2) (w 0x100c58d81bd11d6 0x22418886a707f2 0x64e2c180da82cb 0x2245508ebd18be))) (q (q (w 0x11e63118ad683fb 0x244448d816503f9 0x596023831108f2 0x7f6188861910ad) (w 0x2423cce7d006d 0x21140fe816511ee 0xc440268089027a 0xa4c05d8145112a)) (q (w 0x1b7c0c0866e8013 0xaac3148ce901ae 0x133c3a480470622 0xc1c3ae8a22809b) (w 0x32fa05dce871796 0x35e59a83790662 0x3af209ec4cd1e39 0x143c00b81458b46)))) (q (q (q (w 0x2ec08485830afe 0x2ee0238749002a 0x35a0b2c4750cdd 0x1aec308870b058a) (w 0x1d2402383bd19d2 0x10246384181899e 0x1a3c35e41fd8c22 0x64a198c4cf08e2)) (q (w 0x128a1bcc68f1356 0x12a251c4030b06 0x42420c8421148a 0x128c00b8acd1542) (w 0x1aec331824b048a 0xe4c05a833106f2 0x4f40b983b31d0e 0x1d242d4801115da))) (q (q (w 0x133c0fe8047002a 0xde435d4419809a 0xe4c1d58249099b 0xeae26787491d0e) (w 0x162e14c83bd11b5 0x1aec0c0821706f1 0x6063a483cf099e 0x9240b280bb19f1)) (q (w 0x60205dc0470e92 0x6063a483ab0b16 0x6c446e803913d1 0x60412480bb01ae) (w 0x7f400a8047027a 0x2ee3a4804d099e 0x315c198861b0831 0x2ec1c783930756))))))) (q (q (q (q (q (q (w 0x133c0fe80150e92 0x5c23a86ba8177 0x252c56685bb0d1e 0xbe41c983af0762) (w 0x35e26781fd0e92 0x139c56682f50db5 0x5cc05a84a3002e 0x11d410d8dd90a5a)) (q (w 0x16a4008804702ca 0x6061af89c2816b 0x163c084850f0289 0x15fc00b86630452) (w 0x1a8c05a8cf919de 0x2ec06b8749002a 0x1714026801103b2 0x133426781fd0c36))) (q (q (w 0x7f400a87490662 0x2b9453040b5899e 0x1aea0a2c7490b4e 0x133c67c855d0666) (w 0xcce32081808663 0x22ac41443318662 0x1340a283311132 0x2cd41e68173006e)) (q (w 0x1d241858047016a 0x64a05ac0bb01ae 0x154c00b40d78806 0xf042dc85bb0afe) (w 0x133c06b80bb016a 0x3f401b40b58e92 0x5161528ae68177 0x3b640c9c18d1511)))) (q (q (q (w 0x154c4e48594854b 0x1104222833195ca 0x35821bcc0b50e92 0x13ec20a80390c22) (w 0x133c00b854d1bf2 0x368a1d5c3f10022 0xf0467243af880a 0x27fc42443b18766)) (q (w 0x23ea1d9c12b0222 0x12c07983b313fe 0x1904125866f048a 0x1af435d8b010842) (w 0x5c429d80130762 0x11dc24d85b919f2 0x11c00884cf0e92 0xfc41d583af009a))) (q (q (w 0xdc1858af4809b 0x92e4a4834106be 0xebe0388dc51092 0x11c1d7824b11f5) (w 0x37e4213853b1342 0x1d241f883ab009a 0x14ac2dd404d899e 0xde4026424b8b72)) (q (w 0x2ee2026c009016a 0x20dc29d839518f2 0x2346e281731a82 0x368c213832f00e2) (w 0x8437683dd07be 0x11c229801d1cba 0xda1bcc4cf0e92 0x284441683ab9606))))) (q (q (q (q (w 0x21221d7c7491b8a 0x1c41d781af08f2 0x11c6d18427065e 0x1d2443e853b099e) (w 0x24545f58036865f 0xebe0d78899123e 0xdc1858e731ba9 0x18a430883af1422)) (q (w 0xf941f789ad09e2 0x14ec24f8499065e 0x11c43e85b91952 0x3302197c4cf0e92) (w 0x2ec1d7c30b058a 0x18a430d83c301e6 0x18402f83068177 0x112474388cf0763))) (q (q (w 0x5447398a33075e 0xf0a1d7c30b058a 0xebe1d7803701fa 0x5cc1d780f30785) (w 0xbfc07843af82e2 0x20340a183c9059a 0xb1c10d82490892 0x10b4278866f0106)) (q (w 0x126c67c83ef09da 0x3e247b8849f1b06 0xaac4c58e831cee 0x11c05d83af0622) (w 0x5c41bc84cf0e92 0x50e1bc832f02e6 0x91434781cd0305 0x3a0c73b866f042e)))) (q (q (q (w 0x1d2402382ab0c52 0x645d88132858f 0x113a099c42d011a 0x4cc20685f914ca) (w 0x19bc10c82450492 0x281c67c853309c6 0x112c1ad82c7008e 0x133c3a4854d09aa)) (q (w 0x1fc5468c568267 0x4cc67483bd0782 0x14cc4e484cf0496 0x1d242a68cf90a6a) (w 0x70c10b866e8267 0x11c50381330d1e 0xd6c22584cf0e92 0x15404984688267))) (q (q (w 0x2aec2a485310c9e 0x135405d81328127 0x2ee0a1854d1392 0x281c308809311e1) (w 0xe2413d89670ce2 0x206c444807b126e 0xb1c376855d1072 0x33e44e484d511de)) (q (w 0x112c28d854d06b6 0x23ec46484cf0e92 0x15045b64093808e 0x27fc60c8c270a92) (w 0xc1c4f186ba8267 0x109c0f5805f04de 0x206c203816100f6 0x37540a881731002)))))) (q (q (q (q (q (w 0x172c54480370616 0x23ec267874907ca 0x19044448861008e 0x1a140588b7c8287) (w 0x20041d68a2d077a 0xc2c6ea81511442 0x2fac73a8037031a 0xda058c88910c2)) (q (w 0x21f4581853b1366 0x23ec37688610e92 0x233c5034151808e 0x133c203849b011a) (w 0x3c9405888f08387 0xfbc046806111de 0x70c212842d07ca 0x2362678749008e))) (q (q (w 0x190467c853b13fd 0xaac7418e77093e 0x11c47d8749011a 0x4ca046c15102e6) (w 0x23bc47880b10286 0x18a430d86111112 0x23ec4648271011a 0x24c061847d008e)) (q (w 0x23602680090176 0x46c3cb83df0849 0xf7421240938246 0x2b343de801d0042) (w 0x1452058c4710126 0xf7c1f08a9d0e82 0x2a9456687bc8177 0x252c00e40c38236)))) (q (q (q (w 0x2ea099c1230b56 0xf74314861b0c22 0x4cc26780b10186 0x108c2bf8cf88163) (w 0x2ee27083b908a6 0x1d24149808d0162 0x25aa026c04d0012 0x13844b6408d8c22)) (q (w 0x315c3318fd08267 0x11041c78e870726 0x54637e8ce28287 0x110422281330661) (w 0x1360048749009a 0x21720e1cf571665 0xdb409a42498c82 0x4d639f830b0f7e))) (q (q (w 0xb7a125c3110919 0x9ee1ae89c3046a 0x3152163c7dd1cfd 0xd841a68abb1246) (w 0x16fc2d0894900aa 0x1bb446488f111de 0xbfe2b585610ace 0x46c41b8085078d)) (q (w 0xb143e28ba51796 0x2aec39840858616 0x1541b0834d06fa 0x20f42d08949010a) (w 0x2e946248835107e 0x32bc0ac82c705fe 0x1bb418582ab0c52 0x159c13885610ade))))) (q (q (q (q (w 0x12dc3ef865280ab 0x27fc2d0800f08b6 0xd041b08bff01e6 0x337c18c87070b8e) (w 0x16742b3856b00aa 0x1bb401b804d0012 0x216088848280ab 0x5661c4838b0ef9)) (q (w 0x6ba02ac54700a9 0x14e2163c8fb0aae 0xb1c16287c50316 0xdc02a81af0616) (w 0x6dc31a884a80ab 0x262417683411d82 0xc2c40480ed01c6 0xb144328a7700d2))) (q (q (w 0x3b442af85d081db 0x23fc2a485410b7e 0x23f45778949031a 0x2b41a08a2d05da) (w 0x3b40128b69020a 0x1bb448088cd0616 0xb144328e870212 0x46c633880881db)) (q (w 0x29dc03480ed11da 0xbaa076c865058a 0x62e162830b01c6 0x48c0348ec311d9) (w 0xc2c74d883b1012 0xdac0c58b69058a 0xdc162830b01da 0x15e453588ec80d3)))) (q (q (q (w 0xe5441d89370aba 0x24240348bcb06fa 0x15601b804d00aa 0x131c57386110285) (w 0x204224868e80d3 0x1aec15384270c22 0x26240bb8ab709a6 0x1f6427881b70cc2)) (q (w 0x4d45b48b070ee2 0x30a460f83d101b2 0x289c39f87bf06da 0xdc18582c500aa) (w 0x6e202ac04d0012 0x25c0bb40ed9362 0x50e23d812a812f 0x112418283250212))) (q (q (w 0x50a0c5c6d303b2 0x23b20a1c1090246 0x50c53582a79b52 0x1aec347849f0316) (w 0x93404b809d09a6 0xe4c1ca861101da 0xe3c62b8e8700d2 0x134c0bb40978da2)) (q (w 0x32d404b86bf01db 0x315c1c989e7072a 0x1c390853b071e 0x1cfc74386610e4e) (w 0xbe44cd82a6812f 0x1a41ca8007012e 0x1c9c29d838f18ae 0x198439086f70da2)))))))) (q (q (q (q (q (q (q (w 0x1aea034c73f1d0e 0x134034409796ca 0x1a6004805505a2 0x18a45ad80ed165d) (w 0x2439f804d00d2 0x30bc6844069872a 0x2e144d48dc712e6 0x201c2df8c990136)) (q (w 0x1c0ca856f011a 0x2194657884d10d2 0x216c43980a1105a 0xdf400f80150036) (w 0x2ccc03440ed872a 0x134004839301da 0x14ec068406980aa 0x18ea0a1c00901db))) (q (q (w 0x2a0475d80f30f7a 0x20f45f58d3107ca 0x1540a18c3b105e 0x2c1c39f80690496) (w 0x315c35d418b8012 0x1b6c24f86f90e2a 0x344420182f50a22 0x138406884c30976)) (q (w 0x3b42ce42a78e7e 0xa9c0c5883f0ade 0x92c58385c5027a 0x3b6004873f00d2) (w 0x20e209ec00711e1 0x50e0a180071876 0x50c0c5c00711d9 0x3882076c04d01da)))) (q (q (q (w 0x326460c800f08c2 0x23bc6e8881b17d6 0x50e09e80071112 0x3fc153c1150259) (w 0x1f041f388110006 0x19543f987f70eee 0x306423081dd1ae2 0x16fc0ca8beb1932)) (q (w 0xbe6627822885eb 0x3b45dc81070285 0x1cfc034824b00aa 0x502076c009160e) (w 0x14bc616810701d6 0x5060388a4e81d7 0x23bc390847b0491 0x1fc06880eb1112))) (q (q (w 0x1bc39f824b160e 0x1fe39f82f905a2 0x14ec35f82b31bbd 0x3d6462b8661028a) (w 0x1be437b8f5f01a2 0x3b4308807f0d9e 0x1cfc0348055009a 0x134c05b407f8012)) (q (w 0x1af4184815b00ca 0x74c7b886d704da 0x1963088bab0d06 0x2224477847b10b9) (w 0xbd441f40b785a2 0x34661d882f107a 0x14ec37f80eb9dca 0x3b602a804d000e))))) (q (q (q (q (w 0x1aec34280d10985 0x5b400380ed0c82 0x19402a86ff09a6 0x1cfc034824b0532) (w 0x5da068c53b0012 0x1340688143020e 0x884457806500aa 0x1a4125807f0532)) (q (w 0x3460048b070e7e 0x159c05b810701d5 0x190437f804d0b3a 0x22bc03280d10e4e) (w 0x1fc14c8b070442 0x2439f80690496 0x30742af40eb80aa 0x309c2a2853f006a))) (q (q (w 0x223c4468c190b7e 0x1fba01ac891110a 0x33d410987bd1546 0x1c8c36886f7131a) (w 0xd47948007016e 0x22bc032805501d6 0x92c03f82990442 0x197c3208b0700d2)) (q (w 0x2439f80d10e4e 0x154125804d1dca 0xa6411088af00ca 0x1904583806900fe) (w 0x2439f80d10e4e 0x4c402780de806b 0x243444680fd19ee 0x26c294406591a2)))) (q (q (q (w 0x223c2df80fd00a2 0x1946d58891110a 0x196599824f0682 0x180c3208409016d) (w 0x1a0c0e9806f0d6e 0x1cfc16880650c22 0x23ba032cb330532 0x19401a407f800e)) (q (w 0xc22032c0550012 0x7cc7ad86d71c12 0xb44032861b0cb2 0xdbc034873f00aa) (w 0x19600480351666 0x2cac6f38fb91abd 0x18a45ad80b3038e 0x2ccc14c80650622))) (q (q (w 0x1cfc02a82d1006a 0x3dc7be40358012 0x32645f58c3b0256 0x30ac4368109105a) (w 0x654430808d0612 0x32bc4268869000e 0x6240c380a110ca 0x1340048069006a)) (q (w 0x1184408403580aa 0x3002032cc191cea 0x14cc37e40698f32 0x34743528d2c8143) (w 0x2ce30485c31986 0x2de16d80f70a6d 0x2cc1cf85970e1d 0x3ae33681f281a3)))))) (q (q (q (q (q (w 0x258c13382fb14bd 0x18847d640ed9566 0x34430485c30672 0xb342748cf081a3) (w 0x18242e1841317d2 0x5163a88d128287 0x56e19c806f0b2e 0x22dc2e180ed1985)) (q (w 0x34430480b302b6 0x3461898abe8167 0xec68640b38166 0x331446082450366) (w 0x1c02076c3390c12 0x34020adc0ed07e6 0x2ae45c642498c12 0x178c0f98143042e))) (q (q (w 0x92e19c86090b86 0x268c2ae8c871075 0x9b645c8ddf1aba 0x3ac3d982171571) (w 0x92c239826d0e72 0x9243388d1d14be 0x18242e180ed02b6 0x3ae05980d10672)) (q (w 0x18242e1884f13b9 0x331412281b30076 0x23b2076c8c10672 0x3b20adc06f0e72) (w 0xce468e815b07de 0x56e121890881db 0x3ae05980eb01d9 0x50c3cb80a11901)))) (q (q (q (w 0x19742f085e30092 0x1262e186090436 0x196c16589cb1bbd 0x57402481f30452) (w 0x170c3048bab0672 0x1264c088651f2e 0x4fc37d8375067d 0x2022050c2cb0732)) (q (w 0x126424e8a8513e2 0x17f409c80a11bbe 0xe6432d86a50596 0x170c5d581f30452) (w 0x34b2050c33910ca 0x20ec68e80a10cba 0x170c02488ed163e 0x18247cb815b1172))) (q (q (w 0x369a024c98101a2 0x22e4024815b06a6 0x3440758f971302 0x18840598339006e) (w 0x28662983b48093 0x2aa442e80f30b35 0xd5c3d140b3832a 0x3ae1af8b2681a3)) (q (w 0x57c45d40ed911a 0xdc1af8b630e8e 0xdc08f804901da 0x192c45d40ed9306) (w 0x3b47c08242827f 0x50e0ca887081db 0x50e0a1853b10b1 0x22547c0864b0485))))) (q (q (q (q (w 0x3b44c18911006e 0x2bba076c11f0092 0x1c04254415d8726 0x14ac24f8c5e83e7) (w 0x10245e38dcf1bca 0x259210bc4e119ea 0x85e27082170e02 0x51210dc6d51455)) (q (w 0x85c47b824980de 0x3b44c18abf0626 0x47c1248888842f 0x92e187831301da) (w 0xc3c189824908f5 0x283403788e88493 0x2452136c0371192 0xc3c01b806f1476))) (q (q (w 0xa661878037141a 0xe9c1bf8faf1731 0xd3c13882850256 0x4c403a8079136e) (w 0x92414c8dd111de 0x3b408f804904da 0x92c1878037042e 0x85c17e88c68493)) (q (w 0x12445d8a4d00de 0xc4c125830f006e 0xda426b42498492 0xf8c09080870926) (w 0x34342478aa50a22 0x1854204821312ca 0x41c41e424b8daa 0xdc1a889b713fa)))) (q (q (q (w 0x92418786a70092 0x9b6187803701fa 0x33d41be8e510fd5 0xc742fb8fc5074a) (w 0x20bc09085151a22 0x47c136835113fa 0x924270830f006e 0x1eb4125868684db)) (q (w 0x33d42a8855917b6 0x1a9c1368c2d0e02 0xc4c12484e101da 0x92407681448493) (w 0x75c4d341458626 0xda0f9c1f30116 0xd0c5ab42498632 0xe5472b424b857e))) (q (q (w 0x5160a28abe84db 0x2a0214cc3511b55 0x26dc44380f307ca 0x242403788ed006e) (w 0x22e41a88037141a 0x2afc1878313006e 0x85c0a288fd1116 0x1be024811f01da)) (q (w 0x3b6024829911f9 0x1bc07688f51171 0x3b408f888a81db 0xc3c30786e681db) (w 0x3b603780ed006e 0x3b6076898100dd 0x47e30781d702fd 0x1aa20a2c487162d))))))) (q (q (q (q (q (q (w 0x10241c1808d0f5a 0xc5468980ed09fa 0x85e037860f0dce 0x12447d8dd11511) (w 0x260c01b8d130e6e 0x1bc30786e7062a 0x47c0374217842e 0x5fa08fc0ed042e)) (q (w 0x3b410b806f0c1e 0xcfc12682288533 0x3960728375013a 0x840728d3301e1) (w 0x12ec26986b30d56 0x34cc21940e589ca 0xf74272859701e2 0x47c18a86a907e2))) (q (q (w 0x61c37382fb05e6 0xa642fb8d130e6e 0x2f8c037860f01da 0x3c44072842d00e2) (w 0xfc41f481b907ba 0xbdc17d82f30d52 0xa640c381d30bee 0x1d1439b8049023e)) (q (w 0x1b9c18a89831a26 0x3b42b3806f0c1e 0x24c4b24049842e 0x24e164833a80df) (w 0x3054321864903f5 0x5a2072c2810e12 0x2bec58940ed82da 0x131425c8bda81e3)))) (q (q (q (w 0x12e46c782e0823f 0x5c7b14169898a 0x74e1ac88988373 0x2ebc08289190085) (w 0x7ee0e988828087 0x27a10bc359116d 0x8f606a80cf047a 0xa06010801d166d)) (q (w 0x316a0dcc01d0371 0x156414042998cee 0xbf447e42b38aa2 0xbce262828085c3) (w 0x144a17ac7390a01 0x5a217bc4e90232 0x338421782f989ca 0x3b6217dc3ef06b6))) (q (q (w 0x7e626383eb03f2 0x31bc52985430795 0xbfe33986ed0b7e 0xc2e32381991831) (w 0x133c40982891129 0x484417431589a2 0xc7619a86fc8633 0x2262197c4451f55)) (q (w 0x3c7c4464331808e 0x15bc18c8a6a866b 0x151c2ce855d14c6 0xcba19dc28f1116) (w 0x2b7444c432f8aa2 0x2da401b433b8676 0xd36348804c867f 0x222a1a7c0351131))))) (q (q (q (q (w 0x1faa1a6c34d136a 0x15208cc5170232 0x1a4419d8897069a 0x1a4419d8897069e) (w 0x10243d683a2869b 0x20ba1a7c4e1109a 0x15742b78cb9043a 0xd3c4478a990ce6)) (q (w 0x282a10ec34d112a 0x1bb410e834f94c6 0x4e40eb8ef2843b 0x3344464361881a) (w 0xdc544832d031a 0x22444428cc71796 0xdb61ca834d112a 0x33405c840514f1))) (q (q (w 0x2214196888d0672 0x1bfc1a688951122 0x2e61b6821d1116 0x14ec1958ce11119) (w 0x136436389ff0a62 0x2f7c2838c5b10a6 0x4446de86790cee 0x22444428dbb0af2)) (q (w 0xcae376834d112a 0xd6c67082f90b65 0x8e458482b485f3 0x2f745d8868b07f2) (w 0xe3401b824f16ba 0x1c1c1a0832306be 0x223417c853b148e 0x1ee43d587b1065a)))) (q (q (q (w 0x19cc2ae85770ae2 0x2e44478a9918ea 0x2214195882f12a2 0x22541cf884d1122) (w 0x87444586ed069a 0x356c196888c8173 0x222427083b9148e 0x225444888850172)) (q (w 0x2e610e888b069a 0x1714532421d8662 0x356c3f580e3185a 0x1bdc4c684e119ea) (w 0x2d644448d311cd6 0xcec44b80b91132 0x2d6444484e10426 0xad619d88970172))) (q (q (w 0x2e45ac83371111 0x1faa195c33b112e 0xad4201832b154a 0x2d6444484e119ea) (w 0xad619d88970172 0x35f4417855d0231 0x12cc4098c3b0b3a 0xd3444a85a1094a)) (q (w 0x100c29d821d1116 0x225c5ac88891f8a 0x2e444c82b50676 0x205467b40b98656) (w 0x68210ec7d30233 0xabc06441a18ade 0x2162b48084855f 0x190c44685c31c05)))))) (q (q (q (q (q (w 0x264441742b58c82 0xcc60fd89488657 0x54219bc6ff03f5 0xc240f882211db2) (w 0xb7c16d818d057a 0x12409083a506fa 0x9044178353088a 0x3cc19d88831132)) (q (w 0x273a0a8c4e11a2a 0x5460a880370c4a 0x22143a882ff0669 0xcec024888f1122) (w 0x54444a84fd0b2e 0x14ec52e41519132 0x22640a8834e83e3 0x39ac2c4832a82a3))) (q (q (w 0xcec4418a6b1a22 0x264418c424189c2 0xcec19b88830482 0xda0a8c1511132) (w 0xb2401b4241946e 0x54465b8cbc8593 0xc66518803685ff 0xcae33c8b6f0d3d)) (q (w 0xd2c15f8b27016d 0x24a205bc6ed067a 0x8d45644335800e 0xd3e07e89d0869b) (w 0xdb610082e50409 0xda0d1c1a3006d 0xbb401b42e985d2 0xdbe49a803685db)))) (q (q (q (w 0xda175c2eb006d 0xdac01b430f861e 0xbbe177803686d7 0xda178c2f1006d) (w 0xb8c01b41038206 0x416082803685c7 0xda172c2e5006d 0x6a401b4317862e)) (q (w 0xc3618680368353 0xda162c2c5006d 0x6c401b41ab8356 0xc7e168831e8363) (w 0x6ea0d9c2d10365 0xdc401b41bb85a2 0xdd6510803686e3 0xda1bcca35006d))) (q (q (w 0x28cc01b437f9452 0xe3e53780368707 0xda1d6c9e1006d 0x2c3c01b43af93de) (w 0xef657f80368767 0xda1e0cb41006d 0x307c01b43c39796 0xf3661480368797)) (q (w 0xda1e7cbb1006d 0x2ffc01b43d18fb2 0x10664a680368827 0xda222cbdd006d) (w 0x2bcc01b444b9526 0x11c65da803688d3 0xda239cbc5006d 0x363401b447995a6))))) (q (q (q (q (w 0x120e633803688f7 0xda243cd77006d 0x365c01b448d93d2 0x127e6318036891f) (w 0xda251cdf3006d 0x3a6401b44a99622 0x13367448036896f 0xda26ace7f006d)) (q (w 0x1dac01b44d79e5e 0x2be057803689b3 0xda273cfcd006d 0x31dc01b436586ca) (w 0x14061688fb889db 0xda294cadb006d 0x262401b452d952a 0x14d64f580368a5f))) (q (q (w 0x34aa29bc2d11401 0x2b401b453985a2 0xce619c8036815b 0xda2abca77006d) (w 0xb440bd456b96f6 0x103e168840e82f7 0xda2c4c9cf006d 0x24c01b42c7858e)) (q (w 0x99613280368127 0xda06cc0d9006d 0xb442ee4135826a 0x6be0d7803685a3) (w 0xda277c4ef006d 0xdb401b40438086 0x16fc33989f8806f 0x15ec2ba815886db)))) (q (q (q (w 0x24dc245895a82b3 0x20022c5c6ed0e62 0x303a2c7c11d022e 0x1a740da832316de) (w 0x259c4b789c31bd6 0x59a0dac6ed0f72 0x3cd20b3c5750af6 0x239a2cac619039a)) (q (w 0x225a2cdc0811afa 0x12e417945a394ce 0x13dc578810085e7 0x239c0d881050096) (w 0xef42f2404b8a5a 0x3461a380d08203 0x25fa1decdc71641 0x239453a44b981ea))) (q (q (w 0x366442345a78972 0x1d6a2d4c1091d72 0x24604880bd0c7e 0x52c0aa85230275) (w 0x1e7416087830122 0x2a0c59882db0f42 0xf7a048c0fd06b2 0x5a421285390072)) (q (w 0xfbc17d8d3f09ca 0xbca0a5c35b19c2 0x247a0aacdf91542 0x5541fc840917b2) (w 0x1fd448a804d016a 0x11c27082131ab6 0x32ac0b38c74816b 0x1924468883d1216))))))))) (q (q (q (q (q (q (q (q (w 0x120c20481810c86 0x134348808b02aa 0x84c52b8d5b0b2e 0x2d427e827109c2) (w 0x7c09980c2816b 0x211a05ac0b50187 0x2ec1ee41559322 0xeec3fa873d1c0e)) (q (w 0x38b441b87f10ff6 0x2d4270821314ae 0x230a05ac1330186 0xee414040bb8012) (w 0x2d42a9854d09c2 0x108c00b80b08187 0x154c0618b5f01ae 0x8b2058c0b50a9a))) (q (q (w 0x371c3e940b58462 0x23ea061c0ff0eb6 0x35e484884914ae 0x11c4198a570a19) (w 0x23b4083883a8267 0x35e06b813310ca 0x1a7434f80c51edd 0x2d640d789fb1b72)) (q (w 0x35c00388c7137e 0x3a2c36b85948267 0x116c5a68aaf123e 0x36e434e869f018a) (w 0x26fc34881330622 0x13406b8007118e 0x35c00388c71212 0xe2c129825704b6)))) (q (q (q (w 0xdf41278209070a 0x3af438e8e42818b 0x2a940eb83e10992 0x21545668bdb0a2a) (w 0x35e4a581bd1106 0x205c5ea84a51af9 0x424380843d1426 0x5a605888b88267)) (q (w 0x22e2099c8830266 0x7f425284cf17aa 0x46c21e87f10266 0xce412441338246) (w 0x154c2a68bda835f 0x2a9404189d6845b 0x186408f846b0dbe 0x15fc5ed88550812))) (q (q (w 0x86c3f8411f8b06 0x18440fe8aa500de 0x2f6c26588550812 0x1812037c5830afe) (w 0x259406b86d90daa 0x47c03784090266 0x76c4b0406f8b06 0x144428b86d50266)) (q (w 0x1bc2f584fd0812 0x196c30d85e081af 0x297447d411f87d6 0xfbc30f85e90e2e) (w 0x3cc15b83510a76 0xfbc0bd83510dc2 0xec24841338c3e 0x4cc1688ad50022))))) (q (q (q (q (w 0x4ce1f7861f0092 0x17a20bdcc0d0ef9 0x8f20fec6230356 0xd9210dc4410982) (w 0x11b42ad423d82e2 0xd7c2a38a5c856f 0xd8e25e836286cb 0x156c7d2865907ed)) (q (w 0xfde4da88fa8773 0x10aa21eca551261 0x11ae30d83ef0282 0x11b62d089c10261) (w 0xfbc6988ebb0771 0x11b2264cd550c36 0x14ec30d83ef01fa 0x132e2aa818a88db))) (q (q (w 0x2e5420a81930199 0x11b4265846b1212 0xf7c4078d428aff 0x11ac2bf88cf0ece) (w 0xe42078d0a8b07 0x160c207c3ef0112 0x15fe30d857f119e 0x156a0fac1f50365)) (q (w 0x378c152c52b054a 0x186c3b3840f07be 0x2c423584c91212 0x17a2207c46d0afe) (w 0x378c22780450666 0x103c21782b70a56 0x26405884c91212 0xfbc3b3846d0afe)))) (q (q (q (w 0x26d448343338c36 0x17a435586e11262 0xfbc01c8045085e 0x103e05880990c36) (w 0x1d9c2078de307bd 0x2c426482a4881f 0xa7c0fc81b2854b 0x7e676c861b0dce)) (q (w 0xec0fc82a51261 0x156c15b8ed9085e 0x1024264840f0a56 0x11ac30d83ef0162) (w 0x64c49841f98666 0x27d448341938666 0x375c0fa86b8853f 0x306c022849b0922))) (q (q (w 0x357c32c8a391fb2 0x186c1f781931d76 0x7e419988f908d6 0xd7c07e81f0808b) (w 0xfbc0228e3b1262 0x1cdc35a40458666 0x126c5af8b950cb2 0x1242488415083e)) (q (w 0xfbc23581f9008a 0x233c2ad40458c36 0xb4436a8083023e 0x14e429b8d0b1abe) (w 0x186c1f780450022 0x13944f88802808b 0x11427984fb0daa 0x1a22022c61b07de)))))) (q (q (q (q (q (w 0xee208fc01d0976 0xf8421284f3099e 0x1d9c1ef84430892 0xfbc022852d0c36) (w 0x47c26387808327 0x135c36a8418823f 0xfbc08f819283eb 0x47e30d804503ea)) (q (w 0x168440e800f1115 0x342c079835b094a 0x113c3c084d30a76 0x14b43b3861b03ea) (w 0x138c1f7804509e6 0x1abc01b4193823e 0x18c036819303fa 0x1d9c0fa844f0f02))) (q (q (w 0x47c2718d0b0a5a 0xde1f7861b008a 0x1c42718be31a15 0x186c08f80370856) (w 0x138c0dc403787de 0x1ac31b404589ca 0x371c7fa859e80c7 0xe445d6813103aa)) (q (w 0x20c25b406b8ace 0x20c408188e680db 0x2041b1411f890e 0x225c041811e8327) (w 0x4c40a48e12823f 0x2de404941499dce 0x239c0be88c5050a 0x52441380870102)))) (q (q (q (w 0x24b403888c5023e 0x2dca049c141006e 0x249447280ef1a6e 0x3ec07a8037125a) (w 0x40208fc0710262 0x6ac18b88e70206 0x2e4311806d0112 0x1d9c0a08093023e)) (q (w 0xd94498406d87de 0x14b40718d111472 0x3cc2708d5b07de 0x24e03688f90132) (w 0xe404982130ff5 0x1b447c809909c2 0x1d54183406d806e 0x3ddc18440938a6a))) (q (q (w 0x209c1628093118a 0x1fec040805f00c2 0x1d9c01c88030b26 0x287418440e3806e) (w 0x2b2202fc05f00c2 0x4062f380618c82 0x40401d805f0ff5 0x225c2cd8827050e)) (q (w 0x182c3118421123a 0x24c436c86d513ba 0x38c1fa8cb11a16 0xd6c179892d07de) (w 0x17e0368907006e 0xfbc02f81410a59 0x15a41e58bbc80bf 0x38e38083c280db))))) (q (q (q (q (w 0x12a080c56705cd 0xd6c1798161008e 0xfbc0498101120e 0x38c47c8339123a) (w 0x17c29a82c5015a 0x47e3b38037125a 0xbcc02385810095 0x17c01b83ef06b6)) (q (w 0x241c522806c8283 0x42475c88470282 0x2b407188f9023e 0x1d9c01b82c50a6a) (w 0x38e07a8b7280db 0x26424181030ff5 0x101c025411f806e 0xbcc213855514f6))) (q (q (w 0x17c1f7803706b6 0x10c36c8ab68097 0x12c296842719c2 0xfbc3b3835b05e6) (w 0x2ada0a0c05f006e 0x1d9c00c8011058a 0x52424f84fa8293 0x24c20a4c3ef0ece)) (q (w 0x176c3a981b99506 0xdd449688c5050a 0x7e60778b2483eb 0x188c44b817d03e9) (w 0x1b44628037125a 0x1904350417d8282 0x175c4988a4b0ea6 0x241c462892d050a)))) (q (q (q (w 0x136423789de83eb 0xa9601b83ef03fa 0x129415281f5112d 0xdc1f7817d0852) (w 0x5240a0806d00be 0xb1452582ea8283 0x24b403688c5050a 0xacc0dc4149806e)) (q (w 0x3c473882706c6 0x52407981050206 0xa140a0805f07de 0xdc496806d118a) (w 0x526109811e80db 0x7f426c847513bd 0x50403688970c46 0x1b602f803707de))) (q (q (w 0x24c43aa815f1189 0x12c71989068283 0x52627081488097 0x7e2025c04b11f2) (w 0x4ac0f1810d14ea 0x2394079830d112e 0x356c47c806d124a 0x5f601b892d0096)) (q (w 0x4344498a751649 0x4aa0dcc0ef052e 0x34dc07781b901c6 0x23e449288e5052e) (w 0xdc496804b1ab6 0x6ac09440e3912e 0xfbc0be8dc301c6 0x19940a040e38096))))))) (q (q (q (q (q (q (w 0x101c2f38897008a 0x1b541728623093e 0x338469f82fb084e 0x38c483835b05e6) (w 0xfbc3b3806d0096 0x12e02f8037125a 0x1b622085390829 0x5c41e280131581)) (q (w 0xd442d14013920e 0x16cc2d88013118a 0x11420384990ff6 0x338469f84e500da) (w 0x2c4025892d0ece 0x10bc311860b084e 0xdc483835b05e6 0x2972009c3ef00be))) (q (q (w 0x2844498404586be 0x241c009853b0aaa 0x34dc3c940138096 0x26d4025406d83c6) (w 0x4a649880e38026 0x1412036c06d06f5 0x159433a83fb151e 0x5f654489308283)) (q (w 0x29020dcc297112d 0x231418882a9072a 0x209c16f834106a2 0x4c4423802b00ee) (w 0x12c0dc80ff1cfa 0x100c2808a5a8373 0x23e404c8d5b1472 0x17c1f780250372)))) (q (q (q (w 0x1a7a04cc1290096 0x225c4138673050e 0x188c25284bd123a 0x100c21584270c16) (w 0x24b41f78d5b1472 0x17e094805f006e 0x6e62b3867312d1 0x2394449856706e5)) (q (w 0x4c04c81b9124a 0x3f6448e8037125a 0x17c47c81290096 0x3d741188a828027) (w 0x1c1c4e18465110a 0x287c5ac405f8dda 0x1c1c291805e8133 0x1bb437f81d3004e))) (q (q (w 0x249c064876116b2 0x22541c88037111a 0x221444886730e5a 0x2641fe8b590dda) (w 0x270c5438a968133 0x221444881d30e0e 0xe041c286ed0dfe 0x2d644b385770373)) (q (w 0xd5c6ee85f283a7 0x141436384db00be 0x74c396809905aa 0x2d6444883850702) (w 0xe9202fcb59143e 0x5bc2d94099855e 0x1c1c37780e483a7 0x224444181fb1506))))) (q (q (q (q (w 0xfa072c899110a 0x161c05485b3145e 0x22247b4882f02de 0xfe07984c10162) (w 0xbb454187551105 0x35410d804104de 0x10616284c1019e 0x7ec072877b1555)) (q (w 0x2f4444288911106 0x2a419384128153 0x128405585b30a76 0x130423e884d0082) (w 0x5cc0fb88828083 0x3ec07a80710082 0x1c6f68e7d1b8a 0x2c44448b59007e))) (q (q (w 0x14ec05c8330807f 0xfc417816f089a 0x2c44448b59000e 0x17c0dc8a16807f) (w 0x287c5988b590dda 0x11f405c88830512 0x204c058888916b2 0x4ec013403f807e)) (q (w 0x1e0c13f81471556 0x204c25c80990752 0x224428d841102de 0x20bc3488b59110a) (w 0x222400381fb1322 0x9e05c88830162 0x15043e78b0d121d 0xfa437687070132)))) (q (q (q (w 0x22440138e6b08aa 0xfc5238b59110a 0x2c4444800703f6 0x9e26780b91106) (w 0xad42ae8cab111d 0x1b743a689c30b62 0x225419b8a47000e 0x2d6405c803f004e)) (q (w 0x220c18a80b11112 0x2c44448b590172 0x222c52a8b58804f 0x51c0bd403f804e) (w 0xea42a1853d0462 0xd4c4a48c9b1d56 0x158465340418dda 0x2a60d0882e80bf))) (q (q (w 0x168438684811415 0x2ae2a387070dde 0x221405c888303f6 0x33e37f80271116) (w 0x226406ac84d020d 0x2a401f8889019e 0x9c44588851122 0x222a013c0b91106)) (q (w 0x2b84058889518e6 0xcec4418049111e 0x3544178027112e 0x14ec4a48898807f) (w 0xcec426849703f6 0x2a601f8027112e 0x16144178387126d 0xcec44180a90aba)))))) (q (q (q (q (q (w 0xfc0a8888b1132 0x1c1201fc027112e 0x11442bb838518b6 0x221454c80570e62) (w 0xfc444833b1106 0x12444786730dda 0x33e2054c027112e 0x2e601388970e86)) (q (w 0x22540138b5f112d 0x225c19d81fb0152 0x16c2054c6ff004e 0x155417a80b905e6) (w 0x225c05482430e72 0x1f3c1da40a9804e 0x1b0c1be89330482 0x25a454c87350212))) (q (q (w 0x19cc2ce85450a7e 0x22144488ae1112a 0xfc4448049111e 0x225c19d888305fe) (w 0xfc53180b9804e 0x2a6054888b019f 0x15747d980b91115 0x9c44b861f0152)) (q (w 0x13946fc83e08173 0x39ac29c8ba908ee 0xfc024884d1eca 0x9c44b87390152) (w 0x3bf4417403f8aaa 0xc3c19782f3007e 0x222c6568739128e 0x12444780b9019e)))) (q (q (q (w 0x9c44b833b1106 0xfe34880a90aba 0x225c01f8ae11129 0x2d7c44a403f804e) (w 0x1574024888f1956 0xbfc44588990152 0x9e0138897007e 0x185a01fc05d1bb9)) (q (w 0x8744ad405d8686 0xcac6d882228153 0x19341d240b98ce6 0x15d42bd843e819f) (w 0x1b043e389f881ab 0x3963ba87310f32 0x3d65b782510445 0x29ca07dc0f305dd))) (q (q (w 0xb4322813b8eca 0xc02016c5d10b9e 0x15dc244415184be 0x3e520bdcb490cf6) (w 0xe454041b98ce6 0x124c1f8842703c7 0x7e61898ab283eb 0x23da0fdc4d5004d)) (q (w 0x3dc68441fd94ce 0x163c15e802513b6 0x1cd41be83070602 0x6fc32287a118a6) (w 0x27ec60c8839037a 0x19cc62e824b0616 0x374414288c911e6 0x12447888ef0492))))) (q (q (q (q (w 0x22dc57088f7004e 0x2842ce402595ba 0x92050c69f095a 0x23cc05040259566) (w 0x22dc01382851192 0x2b8447b867315ba 0x2f62050c04911e2 0x7043cc87c707fe)) (q (w 0x4cc47789fb0616 0x167c1c08385094e 0x9c33982850e6a 0x4ce479804911e2) (w 0x28409985991a9d 0x19cc56e88b7004e 0x1244788ae111ee 0x23c2012c025061e))) (q (q (w 0x23dc14280491592 0x9c56e88b715c2 0x1b4467088ee8143 0x19041a8871f136e) (w 0x251c2aa80f30142 0x9c56e88b715c2 0x28601288ed0e72 0x94476873909d9)) (q (w 0x45c09240258142 0x28623482410ff6 0x49608a800300f9 0x30d2012cb450049) (w 0x10fc04c80d116de 0x1bb4317805f0f9e 0x34610380268133 0x109a099c1ab004d)))) (q (q (q (w 0x6ae287836915ee 0x1dd20e0c203004d 0x3f44f642038646 0x65427084f707ca) (w 0x86e2458b16840f 0x195a10ec0c51d39 0xe84564869f08b6 0x19cc0dc8aaf070a)) (q (w 0xd3c12980048497 0x4ac1d4804f074a 0x94607e83510262 0xe41d681c702a1) (w 0xc3416283c1067e 0x14c461341518352 0x1c04266425f8c9e 0x13f40d7802702a2))) (q (q (w 0x6f41be81b884ff 0x544380856b06de 0xdba0dcc691105a 0xe9c19f837d0e02) (w 0x9c53382850682 0xb1413f883f0372 0x9a0dcc691105a 0x8cc125427f968a)) (q (w 0xa141d3832303ca 0x4ac0d880fa8467 0x6f418481090e02 0xd041d3837d0466) (w 0x9240d7883f14ce 0x6e41868027050a 0xb1427e80b11076 0xb9a07dc6911092)))))))) (q (q (q (q (q (q (w 0x32b441f883b142a 0x1c4238049061e 0x3ee42480fb1072 0x9220d7c30f1acd) (w 0x20ea0dcc007006e 0x20e401381b90162 0x21140d78847000e 0x8a20dcc84901f6)) (q (w 0x13540d185c5059e 0xecc26683ad06ea 0x54441b811b09d2 0x20e40dc830d0f8a) (w 0x21140d78847000e 0xb14424882d01f6 0x87c1ce8e4081f7 0x6be02c812c82a3))) (q (q (w 0x17620dcc08b0099 0x29b4011816f0822 0x20b401389490a76 0x2c44008359163e) (w 0x133c1ee81b910aa 0x128a119c3e90ff6 0x51c01183770122 0x2fa41e987e502de)) (q (w 0x2c440082250432 0x20b40dc88550dfe 0x351c229402387ba 0x14ec75580230822) (w 0x8cc0fb8949105a 0x133c05888010dda 0x6e442a83590ff6 0x21ea011c3e907ba)))) (q (q (q (w 0x21fc39e8007158a 0x2c440087fb0046 0x2fac124402387ba 0xaac12888548123) (w 0xf741e987e50ff6 0x6e43148ae88373 0x309c320821f0ff6 0xf744038e750336)) (q (w 0x1d7a0dcc7ef07ca 0x2fb43f98561180e 0x116c41142198caa 0x8664158c1d0432) (w 0x1fec0dc873f10aa 0x16fc1e987e50116 0x201c6138e75046a 0x1fbc1ee887f07ca))) (q (q (w 0x2ba0dcc0231012 0x8d401381b90432 0x16fc6138e750122 0xf4c3f2808b100e) (w 0x8c40487ef07ca 0x1fec04683dd10fe 0x2343fd40af87ba 0x2cec653408d87ba)) (q (w 0xa343d387ab0373 0x86641583590752 0x18a40c38be90305 0x8620c1c3dd0ff6) (w 0x60c42a8c1d0132 0x309c11a80270c9e 0x201c2df8e750122 0x1f9404580af011a))))) (q (q (q (q (w 0x20241ee83e507a6 0x1fea046c7ef0046 0x243c156409190c6 0x8dc32786c7082e) (w 0x2fac4438a030ba2 0x1c3fa8055032a 0x1f94045829311ce 0x8c40487ef07ca)) (q (w 0x17c5904099811a 0x193c3768567181a 0x30941d2823104a6 0x1fd402fc3590752) (w 0xf941e987e5000e 0x8c404808d0fde 0x2661ee809910aa 0x18944038beb0b11))) (q (q (w 0x1fec04c887b0092 0x2663f783dd07ca 0x2be04c8183004d 0x1fd4057805f10a9) (w 0xf941e987e5000e 0x8c40487ef07ba 0x2440134023811a 0xf74011887b0132)) (q (w 0x8c3b383dc8047 0xc7c4c381508047 0x381c404824915c2 0x61c0c487fb09fa) (w 0x8c4d28027044a 0x1ca4570887a80bf 0x17e3fa805f0ff6 0x9bc1d3837d0611)))) (q (q (q (w 0x4c408480710402 0x3cc540408d8256 0x6243fd8629011a 0x21540118187030a) (w 0x22d443d408d80be 0x1fec02f808d0e52 0xa4c43d405f8fea 0x1fd402f808b006a)) (q (w 0x1c57088d680bf 0x110c22784490ff6 0xe8a046c7f500be 0x202402f83e107be) (w 0x20043fa80231c0e 0x18a4013405f811a 0x24626782f2811b 0x36204cc1210b1d))) (q (q (w 0xdc38940af944e 0x546162855681b3 0x325a0c1c76705f1 0x3a407341878c62) (w 0x3a63b38b2281cf 0x157a0c4c63313a9 0x95407a421987aa 0x87e33c829881eb)) (q (w 0x3aaa0f9c70103e5 0xfec0bd42258dda 0x1462df805082f7 0x9a059c0b30285) (w 0xa7401342318c4e 0x8d615080268467 0x9a0d2c1a5004d 0xa4401341a38346)))))) (q (q (q (q (w 0x95615480268497 0x9a143c2ab004d 0x183401342898c56 0xa6631180268523) (w 0x9a14ec613004d 0xc4401342a18c32 0xaa618b8026854b 0x9a14ac295004d)) (q (w 0x6a401340838106 0xaae18680268353 0x9a0e3c1c7004d 0x73c01341c98392) (w 0x7360e68026839f 0x9a0d3c1a7004d 0x22401341ad835a 0x7be0f780268113))) (q (q (w 0x9a0e5c1cb004d 0x81401341ff83fe 0x9e1008026840b 0x6da0ecc1db03b1) (w 0x76c0d941b783b6 0x8060ed82b88367 0xaea0edc1db0c59 0x18c40f341ab8356)) (q (w 0xab629a83c283cf 0x1fea157c53d0ac5 0x9140d942b5806e 0x8120d9c5e10bca) (w 0x7343004245850e 0x8c5f18a808573 0x8c046842b00e2 0x1fc215dc3df0ff6)))) (q (q (w 0x295402f42bd8396 0x7bc37342cf9012 0x7be3fd88e70462 0x200415a82490575) (w 0x6164048185059e 0x8c601188031501 0xad60e682a5060d 0x17a0f8c35f03e1)) (w 0x200c27d853b1422 0x9ec03442cf8046 0xb3c187897485a3 0x2f38ff6))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,16979533911),(4,16107708528),(7,2751627281),(9,16644874360),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,108311694327940),(18,139104932773974),(19,8560081975006121230376),(20,1157564208629350464),(22,279804977871300307328759308294),(23,2292184664060767528668248936874000),(25,277330607474187983474303238160),(26,139101173915760),(27,1974501),(31,32039153918680209994088487),(32,4612163453318632841269),(33,120958628175924),(34,68725651185684),(35,16980385985),(36,2040039),(37,136354810757172),(38,15101075568),(40,6913040391),(42,106110993170484),(43,7382507579),(44,56631425687559),(46,35738087759892),(47,80273342496892),(48,130299712036912),(49,109414159106183),(50,1459222910895161353),(52,32038895686787773401235486),(53,33853834095850240356810758),(54,309519165886895822622431813673),(55,8523409194579947683904),(63,1139536064412590180),(65,9195020328),(66,563008234047856671),(68,9195003944),(69,80273342496881),(70,16175145000),(71,508963389520404559),(72,15101280465),(73,8449478071757395116084),(75,77380144848943668265959486),(76,87421308928086),(77,55531914305541),(80,75264487672040830572462132),(81,62870636662084321626095751),(82,539804728798110070748749037703),(83,58830650515497),(84,17614218290707897344691027106951766020),(85,563003284164976700),(86,1031425481684066356),(87,9335137974922450968628),(88,1843415),(89,563009333827641385),(90,55531914272813),(91,37783101124387834624802822),(92,62129319837743),(93,16107044928),(97,17614238570641620622588729482119626758),(98,558512880690389039),(99,139104395993293),(100,1819512527936544812),(101,62126769479721),(102,15504023716),(103,4362584109),(104,8560118009300698333224),(105,1153045214363123871),(106,15053020597939398524959),(107,1040455223410688064),(108,1135044010664624276),(109,14899929286),(110,549493036112060435),(111,262463237818372264576912883718),(113,136354810798200),(114,272378848977420079788173148204),(115,1017933926738600083),(116,9335097462319295946960),(117,68727060865077),(118,67102504287595721525436558),(119,7584096333),(120,1044962122311270535),(122,6912614447),(124,130857387728967),(125,711636915207962654),(128,828724460756148311),(129,10000425012),(130,10000310324),(131,139102650646687),(140,1787965339506827268),(143,125908510883892),(146,5639163528149288055003540894064646),(148,138555109974136),(153,125905154768936),(154,1139543211641413684),(156,1040435979473903751),(157,2804215883863232135172),(158,1139537163924217958),(159,8412580057463782809641),(160,508963389251969103),(161,563005482785480745),(162,33854018585800178959499308),(163,8389140539),(164,15369691188),(165,8560320698225723195445),(167,14610298723676486729769),(168,869289297223893044),(170,1116979577060073532),(172,32040039443471537736613919),(173,138555176222816),(174,1040437629144154287),(175,68727060570153),(176,114362363994247),(177,8191075032088595030158),(178,1135037413527888044),(179,20771479608896829206319986093723213855),(180,118210385674304),(181,999917327729754271),(188,13503566162689428013134),(189,68726389661775),(190,1135043453592707108),(191,1044962118283829335),(192,8389492789),(193,1031448024625938592),(194,8264884519233737752628),(195,33853944789819433645621292),(196,277332120254960645426268094510),(197,1139533865389334624),(201,113812608000135),(206,51682885550111),(207,10773348923201055662084),(208,477434891244937247),(209,95118829191208),(210,95118829854760),(211,125905692565544),(212,90718635196456),(213,594278926931011600458341023880),(214,125905155432488),(215,463924639031164935),(216,125905155432500),(217,70126147164355527891656745),(218,4612194985665668923458),(219,1026915284114505769),(220,68725987041340),(221,1026915284114505781),(224,8560118003803140194344),(225,42041723942453838520268600758087327880),(226,968375086095712366),(227,11745419304),(228,96218475716648),(229,11208286248),(230,15503515688),(231,127004801294376),(233,8302034753246813479057),(234,6510272591),(236,1035923583015108649),(237,9150666052579048063017),(238,3726584609449915523078),(240,60480052248614),(241,118210654445701),(243,20771662158012111048373215666358403116),(246,30830043577577798159613956),(247,50478741052054313930522664),(248,121504423911444),(249,72544072541014889048604785),(250,1004420928296763525),(251,5839003679),(252,16711983297),(253,125906698272808),(254,8855400972984204623913),(255,8560118009300832780328),(256,1080969475564634153),(257,7382474811),(258,8560118009300832550952),(259,968355290523541545),(261,279806488991807466298143055913),(262,125351506649129),(264,68726859505751),(265,14430126215),(266,1806001728584532012),(267,963875881762865213),(268,3911115110478942609412),(269,33854018585813373099032620),(270,4575342035962545569839),(271,37783101327077308130410554),(273,67627347927078),(274,68723839303727),(275,508963389251969062),(276,102266259734690),(278,1013431426019229760),(280,968354193227153461),(281,106114751766568),(282,132503030833192),(285,105016045478050),(286,72846082535910471099473972),(287,1819512527936528430),(288,136901949571124),(289,138555177050236),(290,72846340790327503301443624),(291,131948576514089),(292,1026874047126208553),(293,106114751782952),(296,477417848747499524),(298,106114751537192),(300,8388993063),(302,12013510709),(303,563017030543646797),(304,131957436063921),(306,1134989028707237940),(307,1080995317578129614),(309,68726255534125),(310,869295894293635207),(312,876630),(314,8560329699925943402632),(316,68725987008559),(317,68723033874452),(319,2039848),(320,131956026753228),(321,68723839148049),(323,132504104607784),(324,16712015912),(327,16711950529),(328,128108608659496),(329,16711688304),(330,132503030849576),(331,335877),(332,15638241320),(334,132506789404712),(335,1117015860944011351),(336,15638257704),(337,4362444841),(338,12953526312),(339,84023517438316390830374918),(340,106115287646248),(341,12415565864),(342,1031430428412788788),(343,68725987041311),(344,508967235126427693),(345,139104328851662),(346,1040437629546577960),(347,1135030266232520913),(348,1044962122311188520),(349,7932829615108083712040),(350,7084301905715446415400),(353,120897083408414749952999442),(354,1466420),(355,9298122889581065871412),(356,12013690932),(359,80273342496821),(360,2535563663089924968436957756768276),(362,56631157776391),(368,68917036422390967108542505),(369,103916265185332),(370,101715899752500),(371,828724460756123735),(372,846777896962129972),(373,846777896961998900),(374,828760198978109492),(375,846774597487591476),(376,846777896022474804),(377,1153058403603497092),(379,122060220391571),(382,563012082606710825),(389,508963389520125997),(391,16711622708),(396,136901815214132),(397,4612194981816908029993),(398,138555311210685),(402,118209849376915),(403,869298643609600052),(404,62129320009773),(405,67077793251375),(406,563012082942648386),(407,1153060608935755995),(410,68177841971287),(412,15504023604),(414,563017031214342189),(415,846777896961876020),(422,508963385963290661),(423,4362510381),(426,1134993975837990965),(429,15369773275),(432,1071983717659172999),(435,32039855025576994484535337),(437,106115557072948),(438,12027786099448148049998),(439,104465953898548),(440,139100905906228),(441,15053052129185513586754),(442,103366442385460),(444,136901815468084),(447,136900204724276),(449,828760199582089268),(455,76169411045734638318420020),(456,6308945939),(459,60480052568134),(460,105014904504479),(469,9445818439363231744052),(470,1139514621251829812),(471,864792293592432692),(472,104465953792135),(475,6510305367),(477,8389140511),(478,2150175606767775954905851572371500),(479,549493036447866899),(485,139101174136884),(486,139101174267956),(487,106115489890356),(488,9445602263833278406708),(489,80273342496835),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(507,1135024760351801397),(511,1468220762757849094),(512,1468229558850871302),(520,1013430326641557663),(522,1035945575865442438),(525,122603936030823),(529,123709890871459),(537,1135030266031128724),(540,138553766846531),(542,1135043453593067607),(543,15053020595190753755202),(546,7121289985949594542132),(547,283753167957860360),(549,77378373727300121617637428),(551,986377388634980484),(552,62129319927895),(556,13154099221),(558,60479448145951),(563,139101174472756),(564,136901949448244),(568,1049460773397741620),(569,81922609406004),(571,1035950524204638342),(572,626468994951359375908891959348),(573,84672462872628),(577,14429495348),(582,101166076821556),(583,9445872508950931677236),(596,76473819184907197804101684),(599,56630687965263),(604,712723),(607,9445818456959310487711),(609,139103053660256),(613,1139532216121892960),(623,1751949738842415122),(627,77380587593326032367927348),(629,1017935026518900883),(630,17181909044),(631,106114013380660),(636,62129319952454),(639,3911101593082252460073),(640,83023128199221),(646,1139528366354800704),(652,486444291402006590),(656,441403896880578610),(660,14765154356),(662,13154541620),(663,103366442246196),(666,1031430430359044148),(668,10000326709),(679,990905180605284416),(693,101166211055668),(694,53331683303455),(708,16712007732),(709,2535563672762327775647406762737694),(710,262470492037476332791379714052),(712,1080932088410931287),(723,1788065399561707561),(724,9150265176679491756097),(731,62125158744081),(734,14831853599),(736,213861857525859),(738,15436906723),(745,309514329667076999896671723580),(746,508962287793840164),(747,8389402704),(751,67077792981023),(762,2271892338242268762964709234343952),(765,8389402655),(771,14966300769),(779,32989308690452),(796,56631426015279),(798,12818325564),(805,68726255165481),(809,13429734148748914294828),(811,37480722248663321169739820),(820,936856487384776839),(821,1116979577060253749),(823,1135037413527748780),(831,8389492801),(832,15101173908),(838,131957436039342),(843,34156065550757746746867777),(856,101166210342935),(881,88859811116179601865359365),(882,17181909185),(884,1135012671562997812),(888,68725651243067),(894,138555311210682),(896,131955824976004),(904,262469584900340221156704436228),(910,1080969473349263401),(917,62128917176382),(935,62128782958640),(938,12953526324),(940,1769950938648330244),(941,1787965337157812228),(944,1823994134176776196),(945,3318039),(946,1842008532686258180),(948,16107003984),(950,3252489),(951,3350793),(953,3318029),(956,3252503),(958,262470492037476332793191841836),(959,3350807),(960,127557309071495),(963,3219749),(964,3252517),(966,3350821),(968,3252519),(969,1842008535035191302),(970,8523224515654848331863),(971,968382232652865668),(972,1769972931565568044),(973,1787960941393371154),(974,1783483730447679532),(975,14352044320389790793794),(976,1819512527466643500),(977,1842030525603495980),(978,562979093835259945),(982,127008023027874),(983,1017936126030790834),(986,2150190464162982029997873553358852),(988,563017031214809165),(990,981902929958592674),(992,3318085),(996,809646941758216480777805856834),(997,3318087),(999,14942340130748496445506),(1000,224307217989731),(1001,14610298737421724516418),(1002,37480832969660160073408558),(1003,4362584123),(1005,262472305868950137102397882384),(1008,131953408917636),(1010,80273342496875),(1015,1026900988382969956),(1016,864771401797632064),(1021,131951194325124),(1022,13758783636),(1024,963850593599782998),(1025,81923415244853),(1027,1035908187637710950),(1028,1008886589873487968),(1034,1787965338030366724),(1036,76169411036720840718901395),(1039,450407795855368232),(1040,32988905766917),(1045,56631627358255),(1057,47831507435527),(1065,2535581006945192283979031268245550),(1070,486444288650321940),(1075,77380587498685011130130452),(1077,307043285697658108429258465321),(1079,1153060607929049247),(1082,1040435979876712583),(1083,508967237811183693),(1084,8389378095),(1103,1139534411655708806),(1109,3557105681),(1125,2150098844208105591415721020260358),(1135,4362510384),(1137,1824005682270093316),(1139,1116972980930379896),(1153,8389255239),(1159,68725315878991),(1171,563017030409134125),(1173,8301967182756440096913),(1179,8389378110),(1180,8523413666835372630078),(1182,563017030140936269),(1185,51682885394454),(1186,16846127252),(1187,1139547611030364308),(1188,8389361724),(1189,123709488226454),(1191,4026966066),(1193,8523224515651023069206),(1194,1157562001754161216),(1195,9297884160865784561694),(1196,9150310206077084893214),(1197,2150173131189928875084353894891550),(1198,2231327530823468069538875275051074),(1200,8338793068526037368872),(1203,8389509214),(1207,8389509182),(1208,16912310332),(1214,12818325552),(1215,5838635027),(1222,14765711508),(1223,1010196855158174857030609248322),(1224,4362567711),(1225,32038969482772916761436166),(1226,6510272592),(1227,62129319952446),(1228,105015374389413),(1231,463926289976598566),(1233,120410952949910),(1236,6308741171),(1239,2150170653798176453410861072367660),(1242,8389402677),(1245,563017031214735452),(1246,1139534965237276850),(1247,68177841807427),(1249,8389492796),(1250,138555311251631),(1251,14429757573),(1252,1085491220019945631),(1257,309518863655463425418335862844),(1260,4362469407),(1266,39035414544391),(1273,1044949475913769093),(1274,6510313559),(1276,12027772588649064611918),(1277,454892702644117542),(1278,4362510367),(1279,8389492828),(1282,103366442377268),(1285,8389402718),(1286,563012080190791721),(1287,62128917299217),(1288,8389361717),(1289,2751643665),(1290,117658348167263),(1295,8389140542),(1298,140752589529248),(1301,127558852821127),(1303,1122324),(1308,1139547059999326328),(1309,454899300049428500),(1310,9150598493084864209016),(1311,122609909473438),(1313,486444288650149893),(1314,1220630),(1316,1013430876330254481),(1319,434184),(1320,132506722082952),(1321,68727060865116),(1322,8389402711),(1323,15101255839),(1324,3556835333),(1330,16779067539),(1331,62126769537065),(1332,1040437078246555688),(1333,14899929238),(1336,138551351550127),(1338,1787976885251416082),(1341,1117016417478754424),(1342,130299712094256),(1343,1044949475913932933),(1344,14430011540),(1345,8389140528),(1347,7315398701),(1348,8389042212),(1349,2048766033420227578026672261546020),(1356,67077793439838),(1357,76170812966726053141397591),(1359,1044962122512515238),(1362,14430027923),(1363,1117010915222388856),(1369,16711983288),(1371,7342632901535245418628),(1373,33551491928950896100589612),(1377,62129320009766),(1379,7584145475),(1380,62129655570480),(1382,123709756727446),(1383,1044949473967538311),(1384,88255311515560969450618884),(1388,563017031214735420),(1390,16980582593),(1391,1135024764445753439),(1392,16980582641),(1393,29140346839060),(1397,136904567292102),(1399,1040435979876712623),(1404,68725315715103),(1406,62126769381407),(1410,1040432680938946695),(1418,828744802392399966),(1419,33854018585804027250196524),(1422,1139540462862303355),(1423,68725315739679),(1427,68727060865084),(1430,3557064723),(1433,1139516821281816738),(1437,68725852823612),(1438,1135033556780195901),(1439,8389042226),(1444,8389271631),(1445,15053034108739421585474),(1446,307042076661112988414421516332),(1448,6107619350),(1450,62125158727697),(1454,56629546967087),(1455,16712081633),(1456,4362444817),(1459,508967236468842544),(1463,8187682863),(1464,62128917282893),(1467,1121502418409619520),(1471,495455339417157668),(1473,279807395833728110513388732462),(1474,6510305342),(1475,123314603042287727034376258),(1479,8389484636),(1481,7584178224),(1484,25994340227052891329839108),(1492,16980263117),(1494,794715),(1500,77380144655278989489987729),(1503,15053052129185513480258),(1507,15503966423),(1510,55528558764037),(1512,8389361723),(1513,1139547059596288120),(1514,6510215199),(1515,222655533981702),(1519,6308716575),(1522,68727060791341),(1525,463926291520200745),(1527,8191322725117680476198),(1528,1135043453593067613),(1529,277330607695589446404865884176),(1530,277330608654923736974124138512),(1534,342311506240749574),(1537,876638),(1539,6308765755),(1540,7181475876),(1541,32038858743756181790359570),(1544,1135025313731870844),(1548,59380540940324),(1550,56631426293839),(1553,178126320082948),(1557,968378385436033183),(1558,15503909014),(1560,96114104160348151795269662),(1561,68723839295519),(1565,6510313503),(1576,454892702778163205),(1577,14942340134597927993410),(1578,14610298741271156064322),(1584,486444291670548557),(1589,118211594543263),(1590,68723436593188),(1591,67077122302031),(1592,127557309087877),(1594,68727060881470),(1597,508966138433806377),(1610,3557105669),(1612,56627600588807),(1615,138555311210687),(1620,1153045213557817503),(1621,68727060881502),(1622,139104932864184),(1626,9335137974922450845856),(1629,139104932602040),(1636,14430027926),(1637,105011749773343),(1640,130857387729111),(1641,454899299512557573),(1643,105561505751093),(1644,14765711556),(1648,15369732306),(1652,9445818463007429894320),(1653,14430027911),(1657,8389156914),(1658,14765670533),(1659,434198),(1660,1153054010859307228),(1661,7248584771),(1663,6510272579),(1666,55529833930793),(1668,454892702778335252),(1671,129757943210148),(1672,118211594543254),(1674,14094540948),(1676,35738288988177),(1687,35737685082132),(1688,16980304077),(1691,5838807047),(1692,123709487833223),(1695,15369732244),(1703,508967236401635369),(1709,15369732311),(1712,1085495068646211720),(1713,91816133935174),(1715,139104932995256),(1717,139103322128580),(1720,55531914371117),(1724,16106971203),(1726,114362498031749),(1730,5839044627),(1732,10847149439983603220486),(1736,5839142943),(1741,41786072432646),(1744,12818817089),(1745,1085494518890414276),(1747,14832083004),(1751,53332421533776),(1753,2515298598550835422096582739853378),(1755,127008694296791),(1756,7382720599),(1757,7382687775),(1758,6107619359),(1760,262472003526792244406432153644),(1763,6510329933),(1773,247607956756593339174916005894),(1774,32038674249289998237229062),(1776,262474421489161483201370275844),(1788,120960239321221),(1796,1237045),(1798,10773132750418941878293),(1800,109408991109221),(1803,869295895099048086),(1826,29140078370836),(1831,14765555733),(1833,7121289990347640266801),(1835,855785095411523719),(1836,508966136890007593),(1837,55528894382085),(1850,56631627382820),(1854,5838905375),(1856,4612109407376003186714),(1859,106115691282594),(1869,1008893737839919200),(1870,67077793103919),(1878,62129655119919),(1880,722987208043732522256977526788),(1884,1116980128896811128),(1885,16980336836),(1893,9150598493085333971064),(1904,1134994527406293116),(1907,62126769537041),(1920,1842020080779690001),(1921,262470492369526738817313308689),(1926,60480052453383),(1935,17181909221),(1938,132506654990502),(1946,8855482117502895767718),(1951,62129319993438),(1964,132506655146191),(1970,1153045214430617759),(1973,20605326116852563957543899932555493420),(1979,105007722864657),(1989,508963388580700191),(1991,138001461330070),(1996,15089945617330784911409),(2000,124807321944214),(2011,32040260759363875550429190),(2014,1819512527936520236),(2027,4362461225),(2028,139103723774005)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8841bc81d903dd 0x327c37e831d0602 0x1ba41f0844f0db6 0xb1418782f30e8a) (w 0x17c37f83e30ff6 0x7be16788e70092 0xaea019cb6f0065 0x179c12482a9140a)) (q (w 0x27fc4a486410682 0x13f41f18023030a 0x2c440482cf0a8e 0x2cec2e9418580be) (w 0x16741ac85a10902 0x1fc402f854707a6 0x6160c280b11012 0xaac15c86e907bd))) (q (q (w 0x1bfc1f1808b00aa 0xa740f782cf00be 0x86456842218ff6 0xbce01581308573) (w 0x366a17ac2cf1c1a 0x417a8e7500ca 0x1e7c3c587bb0572 0xb3c3f283d30f9e)) (q (w 0x1bb412f85bf04d6 0x17c110880702f6 0x302a15cc1851002 0x1b3433e89370722) (w 0xae426d8db90ae2 0xb3c3f286ed04d6 0x17c11088070b7e 0xb0a110c1851002)))) (q (q (q (w 0x1f3c6e084db0722 0x1bb42df817b04be 0x4c210ac2150f42 0xf7c03884231c9e) (w 0x18440118da31ac2 0x7540bc40238ff6 0x3d6401188090ace 0x1e8c4028215100e)) (q (w 0x1fc47eb8147124e 0x22c3f283d300aa 0x200416783e30ff6 0x1bb411081ef030a) (w 0x1f4a011c7ef00be 0xdc011405f94ea 0xac16e40238ff6 0x9a045c0ff025a))) (q (q (w 0x912013c1cd053a 0x6947434185854a 0x69615281c10602 0x3f41a8882104a1) (w 0x8864748929042b 0xa4c122cae1118d 0xaa41e442518176 0x8d414a82288553)) (q (w 0xae61528300846b 0x24e2161c54913fd 0xc1c182837d0dae 0xb3e0e689530212) (w 0x32ac3dc827102cd 0x59e376867318ea 0xbd60e58123060d 0x130c17cce091a21))))) (q (q (q (q (w 0x144a17dc4e119ea 0x30b447f8a990aba 0x31c401142ff89c2 0x170c133849501e2) (w 0x3c62048cd10c16 0x1b1417f82fb0e01 0x242410380f31a12 0x2422103c90505fa)) (q (w 0x2414103818b05fa 0x4ee5e6813a8317 0x14e029805b0259 0x16e241852d1011) (w 0x171416687af0f79 0x1eb428988091992 0x21941f883e90f2e 0x50a103c4e10426))) (q (q (w 0x73c301414386a6 0x102413a4267881a 0x81c02d42758542 0x15740de8bee80b7) (w 0x7163398b15038a 0x6ec11482cb0349 0x8140e082330496 0x7ba0d2c2a1039a)) (q (w 0xdfa0ddcab719d6 0x16a0f7c105138e 0x16e2708213023e 0x76201ec03d03c5) (w 0x46c192830304c6 0x266410241e3859a 0x1232119c307060a 0xa7410242638266)))) (q (q (q (w 0xd2c30b429d839a 0x1424242850685f7 0x70611981c085ff 0x7fe180823b03fd) (w 0x8ce1c2867d12dd 0xe5c4b38639135d 0x1bb42df8abb0e62 0x19440cc85ce8477)) (q (w 0xc362b382d48333 0xdac19381c702a1 0x2340e581848623 0x5c01143158106) (w 0x1ff200bc021003a 0x3a1a00ec2cd1006 0xc4415483cf0346 0x161c00b4021850e))) (q (q (w 0x153404840d381a6 0x178a18bc5b90b6a 0xdd20d3c667034e 0x48c2b5431d8346) (w 0xc7218fc2ab0396 0x10fa18ec2ab06e2 0x147c29043319f32 0xcde253856c8667)) (q (w 0x1f4a19dc1db085d 0x3dc3ad8765131e 0x3254097812b00ea 0x2dc21a1c2af066e) (w 0x16341a143638a86 0xd8c64a8337055e 0x1c1c11b8702855f 0xcde1a586f0846f)))))) (q (q (q (q (q (w 0x2aa1a1c551002d 0x6c01140ab86b2 0x34200ac01f002a 0x6e0448299035a) (w 0x4bc07b810f0185 0x71c599401f8262 0x2aec22e877c81a3 0x16602c8114835b)) (q (w 0x39e00b85c501cd 0x200c6888d311ab6 0x178a1b1c4e10a02 0xb2c18143658522) (w 0xb2e00a83990452 0x66024801903c5 0x34446ad83e901cd 0x263467a85011006))) (q (q (w 0x39e02484e119b2 0xc1c0d381c70595 0x28ec48841a79f42 0xb2e29d80e683c7) (w 0xd8a13bc2770d3d 0x26342798cf50f5a 0x14ec181c01509c2 0xb2c4838bf106c7)) (q (w 0x2aec4b342cb8162 0xec53e85e886d3 0x1a7a01dc3f3085e 0xee30f803b094a) (w 0x15742b7816b108d 0x241c15282cb0b3a 0xc1c06883c882d7 0x1e72068c015054a)))) (q (q (q (w 0x24c21a5c34b06ba 0x4845e98a6b0c0e 0x241c46289fd108e 0x7d4553416b82d6) (w 0xacc3de8d110a22 0x24c469883030aa2 0x5ac009891305fa 0x7d600a84e1125a)) (q (w 0x4241818d111471 0x35f4553437789c2 0x154451c87bd1a22 0x1ec41384d30606) (w 0x13840b58377024e 0x540fa8d3101fa 0x4c489819502fa 0xe545dc416b82d6))) (q (q (w 0x5f40b681c282fb 0x2c40b5416d802a 0x252c566801682d7 0x70e00a822882fb) (w 0xeaa0fac015064d 0x545994229802a 0xdde00a83ac864f 0x32d21bdc015113d)) (q (w 0x543de4397802a 0xe8600a8470873b 0x3a1a1d1c0150951 0x541cc43ab802a) (w 0xeb600a84e68733 0x14d21d9c0150f2d 0x540a843b5802a 0x41e00a810682a3))))) (q (q (q (q (w 0x8f21dcc0150895 0x540a5423d802a 0x24e00a80928297 0x6ea156c0150559) (w 0x5413a41bb802a 0x69600a81a484eb 0xaea11ac0150469 0x5401042bb802a)) (q (w 0xc4600a83108043 0x252200ac01503fd 0x27f442241ff86a2 0xe7424980da8783) (w 0x356c75d82b301d2 0x3a62708ba907de 0x138463582b301cd 0xf1613f816a8787))) (q (q (w 0x247c5598a531215 0x12445e8add0626 0x3a418988c687a7 0x22ea1eacab30c3e) (w 0x6aa1eec91515ba 0x124c01e83f11afa 0xe7468880db0e02 0xf0c07385510566)) (q (w 0x39e27085971752 0xadc20e852b01b5 0x36c708842681b7 0x8c467a803d07e2) (w 0xc4c10986e70032 0x165c05d80e7118e 0xf4c1ea83dd09c2 0xc4c3a8403d8176)))) (q (q (q (w 0x1bfc2cb8ab31e3e 0xb34275839c81b7 0xfc41d987fb1992 0x3cc540898d1a2a) (w 0x36c2e28213008a 0xf601e84e10092 0xf44aa86e502d1 0x7e44dd890a808b)) (q (w 0x27ca06dc049117a 0xfcc01d871d09a2 0x106c289403b8c3e 0x5f41f581b30daa) (w 0xc4c45c803b0e02 0x2ec3398ab30c3e 0x26ec14788fc8077 0x26ec45d40e78dda))) (q (q (w 0x2ec06d803b01ce 0xb2c01e80450dda 0x3a201dc3c502d6 0x165c78f87510c3e) (w 0x41c1e0403d873e 0x114544892e808b 0x32c01e8911032a 0xf601d816b078a)) (q (w 0xee1e280cb0075 0x2412022c1ff02b5 0xee01e803b0162 0xf647f8a57107d) (w 0x9441498037027d 0x5ac01d83c50d22 0x27140ec830881b7 0x200c00e8a65193e))))))) (q (q (q (q (q (q (w 0x5c2198a510072 0x4846358a6b1346 0x12401b85c515c2 0x7627086250426) (w 0x2b8400e81ff06a9 0x11200ec59704fe 0xb2c06d801d15c2 0xb9a00ec16b0076)) (q (w 0x7447c8567054a 0xee4988047120e 0x3f42a2897f00bd 0x23c01d80458a7e) (w 0x247400989071226 0x23944988fd9008e 0x231400e88f9124a 0x36e22f85cc8077))) (q (q (w 0x38e07180eb1225 0x1f8201dc92d0076 0xe4c1258aef0036 0xa842e18a2b1e6a) (w 0x2794200401b839a 0x36e23280da81cf 0x36c3e783511f79 0x23c2df830b08a2)) (q (w 0x3f6448e80131226 0x23e449288e51262 0x2c9c48940db803a 0x36c1a986ff0252) (w 0x259a01dc92d0076 0xa7a06dc6770aee 0x24c401d88c5008e 0x74a01dc01d11f2)))) (q (q (q (w 0x241c423855509a2 0x265c2ae85670af2 0x1f3c0648ee7104e 0x244c185892511ca) (w 0xd4400e88f90026 0x23e40098913011e 0x3b2c0e940e9803a 0x209c26881550253)) (q (w 0x21dc48385551dce 0xd44009891308aa 0x3f6448e867301d2 0x24b4498801d11f2) (w 0x3f6448e84510076 0x7447c892d1262 0xee281812c8027 0x4e00980e31259))) (q (q (w 0x36f449b887900d1 0x170c1b240e38ae2 0x73414885fe81d3 0xa4068413f8b86) (w 0x2240c240d1850e 0x3441938eb9038e 0x10f404688c5072a 0xe5400e88f90792)) (q (w 0x34646282a5050e 0x4c068873f0879 0x34600e88f9118a 0x5562698a2f02d9) (w 0x24c40aa88ab104d 0x24c401480fd0026 0x34446280130c96 0xa600980371226))))) (q (q (q (q (w 0x1d244e48ca914f5 0x55c014890712b2 0x23e433588c50026 0x1cf467c4029803a) (w 0x3edc48940d18aaa 0x4c49288e5006e 0xa467b811301fa 0x1d82009c01d11f2)) (q (w 0x19f439a402980ee 0x1d6c3b0879d0192 0x8120aac07300ee 0x3a020b4c42d04c2) (w 0x231209bc573026e 0xfda0b5c931008e 0x5b6009801d004a 0x159c0a080450b39))) (q (q (w 0x22fc2b3820a808b 0x24a402241859166 0x61456e88e9123e 0x4c02480bb04fe) (w 0x61613f8012808b 0x32c470892109fd 0x5b40228351030a 0x56a022c16d14aa)) (q (w 0x2acc17040cb95ba 0x22e4065827f0626 0x5b6533827e8197 0x241400980cb06a2) (w 0x219c1ee4045808a 0x1b84079861f0512 0x56c39c8555128e 0x32e02280130b2e)))) (q (q (q (w 0x32c1a8816d0025 0x13946fc88028197 0x16c429c8d6b08ee 0xcbc5f5809107ca) (w 0x1b8430f82891222 0x32c48d8555128e 0x12400e815b0e72 0x32e02280130b2e)) (q (w 0x3f430f81f10295 0x5b418d88ba82db 0x4c1478049117a 0x32c02280bb030a) (w 0x6140658a0d02db 0xe40b188028357 0x10bc06c8017093a 0x16942d6855315d6))) (q (q (w 0xfbc78f814b0122 0x21140f1861f06b6 0x23dc07e86ff163e 0x32c0b681850356) (w 0xe60228013003a 0x8a012c02511f5 0x23ba022c0890106 0x192c00e8039006e)) (q (w 0x740098025030a 0x9625f8016803b 0x232a065cd6702b5 0x192c46340d9844a) (w 0x61401b8ae11176 0x4c01c86910526 0x6141a884fe82c7 0x300c0b1c163003a)))))) (q (q (q (q (q (w 0x7600e856719fe 0x5b601b8b5f11f9 0x58a0d5cb5f1199 0x740b681ab014e) (w 0x4e00981850072 0x7621287810829 0x137a01cc22f0561 0x1e142e086cd1b5e)) (q (w 0x240410a40a7833e 0x111c74e4163919a 0x4f448f418584e6 0xbec22c8336827b) (w 0x35e06b88bc8357 0x22da0e9c8c90429 0x1d3c4ad41e3808e 0x87c034896716de))) (q (q (w 0xbec32485410b16 0x1bb407e81811422 0x2b8c1a682de8303 0x17bc01f85f083e3) (w 0x78e0f188fa83f3 0x7c6339803903e1 0x7fe3c886e30eb5 0x31d413d8b5d00d1)) (q (w 0x207c45e421385f6 0x3a440f88ba845f 0x2b643828641045e 0xb6c16f86c5031a) (w 0x86c4b7422f86be 0x7e2118c069126e 0x19cc36286c9043a 0x4f40e6817e8497)))) (q (q (q (w 0x622128c01309fa 0x24dc29e8b4904b6 0x30ec5ea893d12ce 0x270a0c4c6ed0ade) (w 0x5e212dc35d0ca2 0x8c2130c7ff18aa 0xc02144c27b05f6 0x9e447f81cd04ba)) (q (w 0x240212ec395054a 0x2332108c6330422 0x21447f429199fe 0xe2c4b7429f922e) (w 0x1c48442b18cfa 0x150406a83688567 0x1bb44e187070c9e 0xb3470b40d586be))) (q (q (w 0x16fc0cc42b78236 0x2dbc12c89fa8333 0x15641a142598dda 0xb86199859c8597) (w 0x283c1458bbf0d41 0x1e8c3d0865718a6 0xc2e07787990f4e 0x17045c38c5305c1)) (q (w 0x1e143c5878d095a 0xc407b819f014e 0x1bd415f82d905b6 0xba018c30b0692) (w 0xbcc0cf402f96ce 0x2452053c0fd05be 0x30c207bc8fd008e 0x4bc3be88150de6))))) (q (q (q (q (w 0xa2c06084ab14b2 0x1e7432b869b0d3a 0x3063cc87b10f4e 0xb661c6857d0e69) (w 0x4fc48f804711fd 0xa2c01742e181ee 0x33dc098881500ee 0x304218843505b2)) (q (w 0x1ec407e82e10ce2 0x1e643ce87ed0f4e 0x253a017c0310f46 0xafc17086710406) (w 0x69a017c031005e 0x242c41f8299072a 0x692018c2a5123e 0xc61528031027e))) (q (q (w 0x1db43bc84b30249 0x1a3423e87d31b66 0x1c408486910062 0x15bc22e4031809e) (w 0x2eb4018813080ef 0x1dc07e8cf701de 0xc60178679049e 0x4060c1150115)) (q (w 0x1e1c3bf819f0006 0x4562be87e90fda 0x42c0878ddb0261 0x3f416e811519ee) (w 0x1cd4170868d08fa 0x87406286c50de6 0xbc12786790062 0x1b32017c0130d22)))) (q (q (q (w 0xd2416d40318b92 0x314c1b9410b857e 0x3bc08587a30f42 0x15d4153410f81fa) (w 0x1b244d48b83005a 0x46288a430336 0x3843ad40018006 0x293c0398cf7029a)) (q (w 0x118c22b86a10516 0x15f428c80fd08be 0x1e8c3f6877d1706 0x1e7408c87990f4e) (w 0x4c2016c0fd0216 0x3f467b8115809e 0xc601882dc827f 0xc436482d30ba1))) (q (q (w 0xa2c04a86a102a6 0xc43504095896a 0x1d6c05e80bf0582 0x2545278073029a) (w 0x149428e852707ce 0xb421a86f30e66 0x1f8c3e1879d0002 0x1e843b187730f46)) (q (w 0x3f408587990f4e 0x26c3648c508003 0x1e7400080690232 0x4aa000c0fd0216) (w 0x78c476402d822a 0xbc33b80008063 0x3840a64095821e 0x2f467b875b0a96)))))))) (q (q (q (q (q (q (q (w 0x396c1458a4f00e6 0x1cc439a86c50e9e 0x26a039c4370862 0x56408c872f0d82) (w 0x1f9c3d3807300d2 0x10c43d187990f3a 0x25407e80010216 0x9da000c02f021e)) (q (w 0x314403e40738966 0x3a7421f86c50ede 0x1dfc092407d8e56 0x94c34f8b870ede) (w 0x2eb4098813f00fa 0x21dc039807719ee 0x1f607e80738cf2 0xc42bd8bc70079))) (q (q (w 0x318434d403d8aba 0xf405440958c8a 0x25407e802f18a2 0x1b1436086f30e6a) (w 0x19e403e821d018a 0x6009802f0002 0x144421684e90089 0xa846db809100de)) (q (w 0x170c4b0402f8812 0x22e4087807d1176 0x445e88b7005e 0xe00180c08003) (w 0x22f2000c2150001 0xf6009891f006a 0x30b2037c035116d 0x4c037807d9c12)))) (q (q (q (w 0x23ea04ac001007a 0x401e809500fa 0x9d2000c271042a 0x23242048aa5008a) (w 0xc94022403d91aa 0x2a940784095834a 0x601e80008153 0xe540448ee10569)) (q (w 0xb3c00d8adf034a 0x231c02682a50d22 0x4f415082510566 0xcd410a801309fa) (w 0x1c044c013137e 0x20fa000c0130002 0x13840838cf50b7a 0x23fc17a82b70576))) (q (q (w 0x22f402383ab054a 0x2f6115834f123e 0xae205fc0f71175 0x1f405e40c18756) (w 0x1140d240bd8002 0x304348801b059a 0x4c45b806f054a 0x83c10a40c1839a)) (q (w 0xf47ec822b0182 0x2f409e80011fb2 0x22447d40018026 0x30ea000c0bd0002) (w 0x23fc083883f06c6 0x235410a88bd008e 0x2d32044c4fd04e2 0x2e6425382c11a12))))) (q (q (q (q (w 0x19e475680770d3e 0x4fc5d68c9504e6 0x9c467b810f01de 0x2f6138821480ef) (w 0x222060c8cd0429 0xd445d408980fa 0x1e403a81ec81c3 0x9f40f581e5165a)) (q (w 0x247a078c18f0412 0x1da03ec08900fa 0x3c401880fd1192 0x4f47ec88c900de) (w 0x854000807d0026 0x4f47ec88f31192 0x82a044c01300fa 0x3de47d892911d2))) (q (q (w 0xafc4d482530be9 0x24540de8d0913f6 0x24bc308803702fe 0x159c494800f01ee) (w 0x4f400080fd11f6 0x3de044801300fa 0x1a208ac60b0295 0x342436289a9043a)) (q (w 0x16cc2ae8115122a 0x255c08589290026 0x24ac6be8ee0824b 0x4942a98017080a) (w 0x22ac41484d10822 0x39f44248957072a 0x231c159804d01e2 0x22407b88e911f6)))) (q (q (q (w 0x403e8013027a 0x24a4474821501fa 0x3dac75640018112 0x43c05c80f500e6) (w 0x3f40778bad03e2 0x1f6000827100e7 0x30ec08c85450fa5 0xd44194089975a)) (q (w 0x307404d8089020e 0xdc07085bf04e2 0x403e80130176 0x22cc563803480fb) (w 0x1f6009800100fa 0xc0c0848d110595 0x1ba044c4e119ee 0x23cc464801300e6))) (q (q (w 0x4c003807d0002 0x3f4722807680df 0x40378ac700ef 0x2fca03ec013000e) (w 0x3c68480f5057e 0x7745fe813b1ae2 0x32645968c1908c2 0x34140ca8beb0b7e)) (q (w 0x1f405d803701c2 0x1c000806f04e2 0xcd4138400f8026 0x4c00381d280df) (w 0x4c0378089001e 0x1f619a88f2801f 0xa9401a8e090389 0x22600980b11172)))))) (q (q (q (q (q (w 0x22404dc0070061 0xbe416540898026 0x1a440c588fd1ab6 0x138405888b9006a) (w 0x4c044809b0026 0x6fc06281e0806b 0x16409340898cfa 0x7e43b1872d02aa)) (q (w 0x92c07a80c90066 0xe9436286c90582 0x34bc4fe810b11be 0x9c407e8351069e) (w 0x1d3c07240338026 0xca02cc673132e 0x4007803509fa 0xb408680288067))) (q (q (w 0xd2014c12b0262 0xcc009807d042a 0x23da016c001001e 0x2c44644033806e) (w 0x4c4df88cd00fb 0x1b2403a81ae8173 0x3f41a88d2f01be 0x4c05c808900de)) (q (w 0x3c05c802d006a 0x1cc05d400f8002 0x13f449488e9006e 0xfe46b181c0805b) (w 0x24bc28a8071011a 0x33dc03981090262 0x13f449488e901fa 0xb448a85bf054a)))) (q (q (q (w 0x3c2708001118e 0xdc03b80ba805b 0xdb201ac4fd11d2 0xafc63787d50f92) (w 0x2ff407a8d090d8a 0x2cb460c84610276 0x24540ca8beb1932 0x13f4110802d006a)) (q (w 0x3c000892911d2 0x18e40f8803e805b 0x13e479f80c30dea 0x5042288a99132e) (w 0x24a447480bb044e 0xd62b38391061a 0xd434880fd00d5 0x23ec186892911d2))) (q (q (w 0x854000800f005a 0xd6007892911d2 0x159c07e820b00d5 0xb447d830d006a) (w 0x4007892911d2 0x20a42588f02805b 0xf1c13782550d3e 0x15dc12582db0682)) (q (w 0x19cc22882e703e2 0x23a4152804d072a 0x3f408589091252 0x255c0098e7d1092) (w 0x242405888fb1cfa 0x28940694035918e 0x85401a403f862e 0xea01ac92911d2))))) (q (q (q (q (w 0x88c16e85ef03be 0x1cc439a86c50d82 0x3f4722810b00d2 0x231c02686731b76) (w 0x23ec01a80891252 0x88400989090162 0x6007802d0002 0xbec168400f936a)) (q (w 0xd614c8d0e805b 0x1d6c21f834b0371 0x24f401680ff0f26 0x1040428391126e) (w 0x31bc10882790ace 0x165c376830d19fe 0x1594257859e8077 0x1ae4a1808a8083))) (q (q (w 0x2e62039c171007d 0x2cfc54482c10056 0xf40958131009e 0x1e34053403d8002) (w 0x22da027c6530ff2 0x6a03ac8ed009a 0xf200dc8ef054a 0xc0cf403d81fa)) (q (w 0x1f3416e87870efe 0x18e41ff86c90f8e 0x84c016890300a6 0x6d43218c7504f6) (w 0x20d2001cac70ce6 0x13a029c8cd14ae 0x270c2a085490476 0xbec13d835f1292)))) (q (q (q (w 0x3f4001807500a6 0xe0078001007a 0x42401a82b51215 0x1e240cf802b025a) (w 0x1bb40f387d306fa 0x10e2015c641031a 0x8ba01ac8d501d2 0x190448780350056)) (q (w 0x2c9c365818d0a92 0x2cfc54489491386 0xbec07186ff06be 0x97441d402b84f6) (w 0x3c045a540359172 0xd7c40b89491386 0x3c9411685b302de 0x22f4459883314d2))) (q (q (w 0x15dc01a84cf009a 0x2ec14488790aba 0x3c00080fd0056 0x22c758402b8006) (w 0x84c31c85030d92 0x2dc3c487930f46 0x3c3432187d3087e 0xcf46bc81b50f72)) (q (w 0x31d422886731956 0xd60bd86ed0d22 0x23f411d85491421 0xd405d88cd006e) (w 0xf613d82fb01c6 0x134459823b1175 0x22ea027c0bb006e 0xdc026804f04be))))))) (q (q (q (q (q (q (w 0x9ec17d80e3007a 0x3f401a80bb0dda 0x3c00080030056 0x16cc25287688007) (w 0x2e3c601853b0aba 0x21040b8803f0e92 0x400188bf1202 0x2a7c04a4003801e)) (q (w 0xa8420481cd054a 0xae47f88b911da 0x2c445b801b11e1 0x4015869101d6) (w 0xbc45b401b801e 0x6c015804d117a 0x56454c401b801e 0x31d43dc833d1af2))) (q (q (w 0xae37686910ce6 0x6ac0cc87a301a9 0x233401b820711fa 0xac05d82b111da) (w 0x13405888b6805f 0x6c015802f006b 0x9c4001800f0002 0x1002001c0031cfa)) (q (w 0x136c5a885050226 0x207a00dc4370ae2 0x9a017c353164e 0x23840c6813100e2) (w 0x854544826f11aa 0xe7c66b80fd1506 0x9e0008003005e 0x10ec2b882d50009)))) (q (q (q (w 0x37840058d88800b 0x66c3c780050efa 0x1e640c386c90582 0x17413d82db05be) (w 0x5ec119839f19ae 0xd4c4a489c308ca 0xc013802f01fa 0x1f405e40058002)) (q (w 0x3c0b18003000a 0xdc0fe40038006 0x2c41a9814311de 0x2ec13d8180800b) (w 0x20e40b8803f0e92 0x23cc03e859701fa 0x40018005116e 0x14ec08a400b8162))) (q (q (w 0xac50888ef11e2 0x2c4479803505fa 0x2c0008003000a 0x2e20480a8800b) (w 0x3e13889b50181 0x26d4013c64b11f9 0xbe00780bb006e 0x26d413888cd0301)) (q (w 0x3f4007827b005e 0x9e01b8026805f 0xac47e800b11fd 0x23b401380bb0316) (w 0x4c0178271001e 0x34145f58188804f 0x2fd403d801e806b 0x2ec01b803511a2))))) (q (q (q (q (w 0x325429e82190ade 0x2f545a48c3b0a86 0x23240058438803f 0x1a4401582af11aa) (w 0xbc1388027003e 0x400186ff001e 0x193c11d4005800a 0x2cc636823101c6)) (q (w 0x6540a1825904b6 0x3e1a980d88017 0xdc00fc04d1175 0x2e00582150176) (w 0xefc3b0807903fd 0x1e8c3ce8c750fa2 0x3c17d802d0f42 0x9e376833d1086))) (q (q (w 0x15dc03d87b90fb5 0x21e40c286790656 0xbec00780e3004e 0x3f4376833d1086) (w 0x165c005802785fa 0x182c53f81b28017 0x2b1c46a80cd0b86 0xfbc1ad88e10122)) (q (w 0xb668288d1006e 0x60c106400b8016 0x300c0b8853b0aba 0x2c4208cd7171e) (w 0x39c16b89c28017 0xff44218179043e 0x240c3e58761100a 0x6743d287a10f46)))) (q (q (q (w 0x13741c4838b1806 0x36f46dd806b1286 0x4446c88af90af2 0x2e376802d0016) (w 0x3e421827b001d 0x14001800b0001 0x193c11d82308017 0xbec13d825910ba)) (q (w 0xbe01b88fc805b 0xbc13c803b0511 0x3c07180bb005a 0x3f4108827b05f6) (w 0x844013400f9cfa 0x8440368291001e 0x23f2013c291001e 0x142c338829f01f2))) (q (q (w 0xabc6dd802b0316 0x1a4401381110af2 0x4c1488211001e 0xc00080050016) (w 0xe090817c8003 0x16000814911f5 0xdc49781410d2d 0x23a42b38339027a)) (q (w 0x400284fd1252 0x242405888fa800b 0x72c3584005800a 0x3cc13283a50256) (w 0xaac0fd82630682 0x21ac497400b8002 0xce409e800b006e 0x23a42e3800509fa)))))) (q (q (q (q (q (w 0x2b460840058002 0x23ec16282ad0eaa 0x2e0008005118e 0x1446384fd058d) (w 0x10aa002c0010016 0x47c14c840b0106 0xbba005c00107de 0x3e000872509e2)) (q (w 0xb1409982990029 0x4e00081fb0556 0x71c1d286b10255 0x14341a0837701e6) (w 0xf3415581fb04c6 0x400281330016 0x5600081488017 0x2b2425680390cad))) (q (q (w 0x15c6a78fd714ce 0x2852013c673050a 0x2c54033855d01da 0x206c09581090126) (w 0x3cc0818b550046 0x1d541da818d0362 0x9c28683cd0796 0x23dc2e38339027a)) (q (w 0x1c00a800b006e 0x11e2013c001000a 0xfbc69f8ce100c2 0x4f40008033050a) (w 0x9c01884cb0672 0x14003800b002a 0x16000804b0002 0x1622005c61f0b11)))) (q (q (q (w 0x1430f80158002 0x136c2a08136800b 0xb2408182ec804f 0xb605888f68057) (w 0xb0a015c0010055 0x2a1c0c3402f8c92 0x8dc03440318a92 0x72c009403397a2)) (q (w 0xaac056802b0046 0x4e0008133058a 0x26401181610125 0x20e4056852d0122) (w 0x59c3aa83ef06b6 0x57c05888f1116e 0x1f41628339000a 0x16a015c001005a))) (q (q (w 0x23dc01688e10156 0xd6002815f0002 0xf3c2f483a1116d 0x1a412b81e5031a) (w 0x1904349869912de 0x17ec4a489ff0682 0x151c5f28bd104e2 0x4c00083ef000a)) (q (w 0x14505855d0bae 0xdc00980350176 0x4058805a806b 0xe401588ec8073) (w 0xae0098037006a 0x23841ac82970e21 0x1401b82471a6e 0xd6002801302be))))) (q (q (q (q (w 0x16da01dca550009 0xee4049881d037a 0x36ec056883b1d36 0x22e43a586730eaa) (w 0xb1419c86ff11fe 0xdc05d80050026 0x4015803b006a 0x177c1c488528077)) (q (w 0xbc3768af9004e 0x22f42288366804f 0x2b43348022807b 0x14b416283b50eaa) (w 0xf201fc00107de 0xfc45f88b3005e 0x4c19c835b0122 0xd401b80bb01b6))) (q (q (w 0x401d802b000a 0x8a002c0010016 0xba2005c081010e 0x417640138002) (w 0xd600082ea8057 0xdaa01bc0010ea9 0x4178403b8002 0xfe0008102807b)) (q (w 0x412025c00105c5 0x417240538002 0x17600082c480b7 0xdc2033c00108cd) (w 0x41ba40698002 0x1b6000837880d7 0xdfa03ac0010481 0x418c40778002)))) (q (q (q (w 0x1ee00081f480f3 0xe0a03ec0010451 0x41c740858002 0x22e0008376810f) (w 0xf2a049c0010f35 0x41e740958002 0x2a600083d0814f 0x1112056c0011815)) (q (w 0x412440b38002 0x2e60008468816f 0x11ca05ec001067d 0x423d40c18002) (w 0x316000848e8187 0xdba066c0010745 0x41d640d38002 0x36600084ec81ab))) (q (q (w 0x14ba06fc0010a51 0x41d740e18002 0x39e000815081cb 0xb1a074c0010ad5) (w 0x402a40eb8002 0x2be00080ae80ab 0x13ba076c0010269 0x418740ef8002)) (q (w 0x10e000804281e3 0x282079c0010479 0x407d40a18002 0x3de00081a881eb) (w 0x68a07cc0010555 0x415440fb8002 0x3fe000831c81fb 0xc7a010c0010041))))))))) (q (q (q (q (q (q (q (q (w 0x418841038002 0x600081ee820b 0x25bc1a383570435 0x3ca083c9d3126e) (w 0x56c498410b854a 0xf5c1ed85f2821f 0x25e37580968227 0x456006809319e5)) (q (w 0x159c0ea83b70779 0x47e53881d88233 0x8a092c0450409 0x3d2093c0e1017a) (w 0x4b613881a10156 0x40c29d80c109e9 0x4b441a80b71876 0x8a060c00509c2))) (q (q (w 0x394096c03f00a6 0x48405b80f90206 0xaa060c0c1000a 0x49a015c05301ee) (w 0xc1c0e381cb0116 0x3e402e80ff0732 0x4cc05588fa8267 0xac0d088390132)) (q (w 0x30446480b701f2 0x266002827100ba 0x8c01f811b01c9 0x17407c81030056) (w 0x26401c88ec807f 0x22dc05b803e8133 0x26600280991172 0x19c143873f01f9)))) (q (q (q (w 0xf607b803c8157 0x1740818105024d 0x14c01e40c1854a 0x30404c403d8046) (w 0xf6070803c81cb 0xe400280b701c9 0x232419680548073 0x38600288f311de)) (q (w 0x129c256853f12b9 0x16fc3398bd51876 0x9b447888f71072 0xeac0e588750156) (w 0x23ec03380ff007a 0x23bc47988c901c2 0x1402e80b7054a 0x2ae04c803911da))) (q (q (w 0x23e448380b70181 0x9fc00280990156 0x17400081ba8133 0x8e40db40018dba) (w 0x23b405b80988157 0xc1a01cc0050072 0x26607c81c70736 0xedc08c8b6117e9)) (q (w 0x1044158dc70b3e 0x159c00388c7122a 0x395a020c005137e 0x4f205bc0f90396) (w 0x3e402080c1859e 0x1062b384fd00de 0x1c9404186ad0409 0x23404580d5007a))))) (q (q (q (q (w 0x20c38c803c80df 0x9a410286b90d7a 0xc1c046806f052a 0x33607c80ff019a) (w 0x71c0e5808b0079 0x14ec06640e181f2 0x3844ca89f5094a 0x1be403740cd8072)) (q (w 0x37c022406f8386 0x2340378295040a 0x23142d480cc808b 0xe407c805d0056) (w 0xe4020892d1262 0x1be52a80388083 0x2b2020c27f0082 0xccc28285ed133e))) (q (q (w 0x159c26d8b851b72 0x371c02f40cd8b7e 0x2c5c669875a80bf 0x1bcc6dc80cd04c2) (w 0x7544fa8dc700be 0x3f5c69b8391180e 0x159c48a892911d2 0xe043ce40cd800a)) (q (w 0x1f5c0a740e1870a 0xa8c07080e58546 0x38600389250b4e 0x231a066c039019a) (w 0x33407bc8c5000e 0x33603780410072 0x10a00ac6250029 0x21401a81b70e36)))) (q (q (q (w 0x364078805d00ee 0x29d40724043800a 0x10c02980a106fa 0x2384490892f0972) (w 0x10401c84fd002a 0x9144614015819a 0x5603780cd002a 0x64a020c0eb1261)) (q (w 0x49c0bb82cb09e2 0x2bc07680950152 0x24c4033873f072e 0x2402e803700aa) (w 0x16444964009802a 0xe452a800880ef 0x2452004c0150526 0x56002891300fe))) (q (q (w 0x13f449882e70181 0x3e4080407f81f2 0x254167891c812b 0x159c07c807f000e) (w 0x6a03fc0390012 0x1d6402f87c708a2 0x34dc5e6839103aa 0x300c27e801511d2)) (q (w 0x1fc0708567050a 0x1bc01c800901ee 0x17e3a880d88037 0x28203fc27f0035) (w 0x10c39a805306fa 0x159c27e86730d22 0x14c4be80a0812b 0x22f4142804300a7)))))) (q (q (q (q (q (w 0x1a4402484fd012a 0x1a4401c805f00fe 0x1e5200dc01b0012 0x1742b38b0503ae) (w 0x40448e405f806e 0x19c003812700be 0x13f402e80370082 0x1e00d80090072)) (q (w 0xc4c02485671535 0xe400383131976 0x1e037801b0012 0xacc48380f10195) (w 0x1c48280070072 0xa1434880528013 0x13f4159890704fe 0x10c00380090072))) (q (q (w 0xacc483890904fe 0x22e2004c0070072 0xacc483800916ee 0x34a004c0070072) (w 0x3a6c1ac83a506fa 0x7dc41d80f90056 0x1c45c800900ba 0x136c545401b8072)) (q (w 0x24c0cb8bcd0d9a 0x37409540438ec2 0x5ec021810d09ba 0x1e8469b88cd0b7e) (w 0x1bb44938fd70f3a 0x22e40a3890111fa 0x10e0028039000e 0x13746c282ff0801)))) (q (q (q (w 0x29d4029cd37021a 0x1e843ce87cb0086 0x249c0a3801b1fae 0x1bb448088cd11fa) (w 0xe400388b90012 0x154483401b800a 0x6c149801b000e 0x2404466832c8037)) (q (w 0x1c47e80090036 0x260588007800a 0x5200dc00511de 0x165c00d84fd02da) (w 0x6e0028911000e 0xd644a480311385 0xd64112801b028e 0x14003801f0036))) (q (q (w 0x1cf404b87208037 0x97c3be401f800e 0x2dbc2458575020e 0xe1c4ec896f126e) (w 0x6c3768927028e 0x2dbc08a879c8063 0x249c4ec8c330062 0xf2018c01b0dda)) (q (w 0x6345bf403980f6 0x1af403586410ce2 0x2644137834119d2 0x133c39e838713b2) (w 0x10e07c808d000e 0x2dc02ac12d06f5 0x3fc02188390732 0x14cc0524043800e))))) (q (q (q (q (w 0x198467c87230102 0x7c2aa80c700aa 0x346413783411036 0x1cf41c389d91322) (w 0x7e47d8007099e 0x21bc2aa80c70049 0x10c00f88390e7a 0x2400d800711f6)) (q (w 0x37c05b8022803f 0xac012c37d0a76 0x3e41ac83a51292 0x2942021c83900ba) (w 0x5c478800b0c22 0x292411d80df0822 0x14ec2a4854102de 0x85c14189491036))) (q (q (w 0x20e40a389270086 0x23cc464801b0062 0x2445b801f0dda 0xa7200bc007099e) (w 0x4bc1d3807104de 0xc041be83050212 0x7e02e80f9039a 0xb4003804d002d)) (q (w 0x1ce406c4017800e 0x4c40c68064805b 0x8fc4c9806b0f82 0xa414640318682) (w 0x1e643d087a717ae 0xe941d48381016a 0xc4014c01b002e 0x6c41580510b7e)))) (q (q (q (w 0x26fc00f813d0063 0x10e00b84fd066a 0x136c1c880930d99 0x5ec3be8dc10f3a) (w 0x20fc2df825f0466 0x20d4420801f028e 0x5c376892703ee 0x3774089405f8036)) (q (w 0x1441ac89710052 0x249c37f85bf0466 0xa600d81470dda 0x23544a4802513a5) (w 0xac0148b3d122e 0x17c37f805d003e 0x10407b401f8086 0x9627e85970136))) (q (q (w 0x15e46de8bdf0359 0x10602688328053 0xa600b80070052 0x10e1ec8d911069) (w 0x1463198dbb1081 0x97c0bd826b0051 0x14402186ed0b7e 0x512014c0170036)) (q (w 0x36ec0ce8bdf10f2 0x82021c0170af2 0x9aa010c8330e92 0x10e6c880430d8e) (w 0x5c00380290042 0x492010c01f0036 0x8d429d80df057a 0x174015832117a2))))))) (q (q (q (q (q (q (w 0x38c027405f811a 0x22fc00b800700be 0x6c2df825f04d6 0x1c01080f30dda) (w 0x474096404f803e 0x29a41808305010e 0x7c02e804f117a 0x1c01080f30dfe)) (q (w 0x1c07c801f004a 0x724022401f802e 0x1cf406280d500aa 0x11675c81328043) (w 0x165c08785550041 0x20640614021800e 0xf40968023010a 0x18f405b404f8056))) (q (q (w 0x2c7c4238eb9009e 0x1bfc02e802b06b2 0x7c07c8021073e 0x28fc67c404f802e) (w 0x23435f81650cde 0x17e0028007099e 0xc5402f803b0079 0xa1c003810b0e92)) (q (w 0x8437f804f118a 0x5c27e801f01f2 0x264c4bf87b4803f 0x33c1d38297068a) (w 0x34dc4df8335074a 0xa5c47180c88043 0x26fc19a80210546 0x5c00d8fd71a6e)))) (q (q (q (w 0x1f2c02987608043 0x8414b8711047e 0x3f5c69b89bf066a 0x2b46794021802e) (w 0xa5c4b88711001a 0x34dc37f8359143e 0x3637689271fae 0x82027c0170036)) (q (w 0x5c00d801f001a 0x860128006801b 0x1ca029c00d002e 0x193c161405f8e92) (w 0x19e02f88be80cb 0x150449b88790065 0x10c00d40338ae2 0x1c0148041002e))) (q (q (w 0x5ec03283668053 0x38a020c01b002e 0x9ac020854117a2 0x10600b801b0b7e) (w 0x10e4598367002d 0x4b41be867106c1 0x8b42a7893712ce 0x1ae003847d0aee)) (q (w 0x22f403580330085 0x19c45980650082 0x1bb400d8007009a 0x14c0148157002e) (w 0x28a006c01f001a 0x5d414d809f0016 0x35406280df0022 0x155406380550b76))))) (q (q (q (q (w 0x24c2014c4cf0e7a 0x211c0038029163e 0x284c4134029918a 0x1c3a4807d02e6) (w 0x211c088801f0052 0x342014c017001a 0x4b2019c0c71d96 0x1a041f4842700c6)) (q (w 0x17406f81290016 0xdf414188271b4e 0xcc4988359143e 0x17c462801f099e) (w 0x2d7c00680070052 0x3704167400d800e 0xd64032891b044a 0x3e40a389270062))) (q (q (w 0x6c49088e1009e 0x3400b80770dda 0xb400bc00d0176 0x9fc00b401b800e) (w 0xc0408f8126803f 0x3c402e80490172 0x90c1cf8da10053 0x7c00b80070036)) (q (w 0x1752006c00d0176 0x15c0fc40178322 0x19cc2df882b0652 0xe7c01f401b801a) (w 0x10241f6833a803f 0xbdc28b84c50046 0x3434880031a72 0x1409080070b0a)))) (q (q (q (w 0x30ac0de81e900e2 0x2bf41d380f506fa 0x174006801f050a 0x340af801e8007) (w 0x2bf400640038006 0x3c400c8000803f 0xd2000c00304fe 0x4241d28341148a)) (q (w 0x734180830506fa 0x23cc477801b11e2 0x1407c805d0002 0x3243e589f88007) (w 0x17bc34f832908fe 0xe9c47986730b7e 0xc142800111de 0x15200cc005001a))) (q (q (w 0x20e400c88f10272 0x23ec1d3837d13b2 0x1c02e800d050a 0xea200cc0030002) (w 0xa14000839f042e 0x600c800d0006 0xe0028597017d 0x1a44074802b0e01)) (q (w 0x6607c805d001a 0x247a018cac30019 0x73401880d7008e 0x78c0018019037a) (w 0x16200cc001000e 0x2c184871d06fa 0x10b46388aa50e02 0x3434880070122)))))) (q (q (q (q (q (w 0x231c4de827100ba 0x165c04481e300ba 0x17ac0ed85c50652 0xfe400686910dba) (w 0x40018031037a 0x49a005c005000e 0xdc07381230076 0xc40de800b01de)) (q (w 0x17433985bf0bde 0xc006801903c6 0x7ca001c0070002 0x1a442048aa5017a) (w 0x57403d805d001a 0x35c0238037123e 0x1c0f1805d0006 0xb40b540038002))) (q (q (w 0x1c2cb8003021e 0x232419640018002 0x3400488ef11e6 0x31ea000c0050002) (w 0x23c22880571706 0xcd44df882b0036 0x3433986dd002a 0x1c012800109fa)) (q (w 0x3d2001c6dd0002 0x4c07d839903ee 0xc041be83a50682 0x1c07c81cd004a) (w 0xc09e805d0dba 0x5a001c00109fa 0x1d943ce87c31846 0x1a7439683910eb6)))) (q (q (q (w 0x3f5c19a89bf1cb2 0x34dc5e68a670646 0x540068285074e 0xc36e800109fa) (w 0x37041c887608013 0x2432386450192 0xe9c1918bcd1a6e 0x26fc7eb828514ce)) (q (w 0x13f400a800d066a 0xe00186dd0002 0xc00086dd0041 0x25242a083308007) (w 0x36c1ac8a83005e 0x34468890d028e 0x2600280030002 0x24005c6430cfd))) (q (q (w 0x394a004c003001a 0x2e4c39882a502e2 0x1c31988bf00a2 0x400186ed001a) (w 0x564e18341065a 0x8c03d81170131 0x20f41ca80b7007a 0x22ec01580db004e)) (q (w 0x400688d1121a 0x3e402e80090006 0x33ec00a4017800a 0xc00680170c86) (w 0x2ac05940158012 0xdc02e80bd0026 0x15041b34013800a 0x5c400983411292))))) (q (q (q (q (w 0x36c0178027107a 0x24003890d1176 0xc37f80010872 0x56002800d002a) (w 0x5437f84390659 0x5e002800d0006 0x22fc604818d014d 0x545938341002e)) (q (w 0xe001800d0012 0x73c206816904cd 0x20c00686910542 0x347c5891c8013) (w 0xac022884702d6 0x165c08780f900ba 0x560008003000e 0x3e4003800900a9))) (q (q (w 0x1c2cb810f002a 0xfa400e40158006 0xcbc7b280910502 0x427e800d0d22) (w 0x5e00280070aaa 0x6633984a51a9d 0x28f43c0401b801a 0x1a440ed80550b66)) (q (w 0x3400a8afd01ea 0x165c087855502d6 0x760028003000e 0x5ac00a891d0036) (w 0x70a00dc003000e 0x93437c8f8f03a2 0x17402d804b001e 0x22c0e88308801f)))) (q (q (q (w 0x17400789450e4a 0x3e00380550aaa 0x86006828500c1 0xe6439880691639) (w 0x274010800f06fa 0x16bc100878107d2 0x44023801b02de 0x5c02a811d0ce6)) (q (w 0x5ac48e8afd01ea 0x1a4400a81db0aaa 0x165c001810f001a 0x2472007c005000e) (w 0xc0b5800d0032 0x2b3a008c015000e 0x209c7bb83070762 0x3c008801d02de))) (q (q (w 0x76c57e80f5023a 0x3400a816b0d22 0x165c001810f00aa 0x4e2007c005000e) (w 0x3c00f80f512fa 0x165c087805d00aa 0x1c001816b050a 0x32007c00d002a)) (q (w 0x3c00189130016 0x32ac007400b800a 0x41401e4011801a 0xe2004c0f90012) (w 0xe5475c80b70132 0x24740088579108e 0x400588c50012 0x3e402e802b0006)))))))) (q (q (q (q (w 0x23144ac80128013 0x2c9c423834106b2 0x1c2cb8cab0af2 0xc489800f0002) (w 0x46002800d0012 0x21d200ac3bb001d 0x57403d81271996 0x17400a88c5006e)) (q (w 0x4448e8001001e 0x1ec009400f8006 0x23144ac803702ba 0x2402e80070b2e) (w 0x3c4238011123a 0x43a004c00b0006 0xc0038597195a 0x22001c00901e2))) (q (q (w 0x29c403c400b84fe 0x2b0c41e81170046 0x2e418081bd03b2 0x17463a837d00ea) (w 0x1bfc00480f10092 0x2c0068b1f073e 0x600280030002 0x1bfc0148b3d0c79)) (q (w 0x124000839f0016 0x1a000c0030012 0x3062003c009051e 0x2c9c1a0806d031a) (w 0x1c45d86430012 0x14001800d0002 0x1240008007117a 0x12)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h100 h106 h108 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R Z1788 u36 36),(R Z2644 u123 123)⟩,⟨⟨(R u100 Z174 100),Z4017,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1197,(R u37 Z1960 37),Z2838⟩,⟨⟨(R u14 Z476 14),Z4135,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R u91 Z1389 91) u123 123),Z2185,Z3178⟩,⟨(R u21 (R u1 Z847 1) 21),(R u63 Z1557 63),Z2412,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u100 Z1854 100),Z2688⟩,⟨⟨Z331,Z4040,Z331,Z331⟩,Z1221,(R u101 Z1999 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u91 Z557 91),Z4154,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1447,(R u37 Z2284 37),(R Z3206 u122 122)⟩,⟨Z908,Z1608,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3975,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R u101 Z1889 101),Z2753⟩,⟨⟨Z372,Z4074,Z372,Z372⟩,(R u57 Z1245 57),Z2046,(R u57 Z2923 57)⟩,⟨(R (R Z666 u69 69) u78 78),Z1500,(R u14 Z2339 14),Z3306⟩,⟨Z946,Z1649,Z2511,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3998,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R u37 Z1911 37),Z2794⟩,⟨⟨(R u1 Z417 1),Z4095,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1322,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z771,(R u14 Z1520 14),(R u63 Z2385 63),Z3325⟩,⟨Z995,(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1044 21),(R u100 Z1799 100),Z2675⟩,⟨⟨(R u100 Z183 100),Z4024,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1202,(R u37 Z1971 37),(R Z2853 u127 127)⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,(R (R u91 Z1393 91) u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u63 Z1569 63),Z2421,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1867 100),(R u100 Z2692 100)⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,Z1225,Z2020,Z2893⟩,⟨⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),Z4158,(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140)⟩,(R u21 Z1458 21),(R Z2299 u173 173),(R u63 Z3226 63)⟩,⟨Z923,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2471,Z3551⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3979,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R u101 Z1894 101),Z2767⟩,⟨⟨Z385,Z4083,Z385,Z385⟩,(R u121 Z1271 121),(R u100 Z2050 100),(R u57 Z2927 57)⟩,⟨(R u14 Z690 14),(R u14 Z1506 14),(R u14 Z2349 14),Z3310⟩,⟨Z968,Z1654,Z2548,Z3645⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),(R Z1931 u166 166),Z2798⟩,⟨⟨(R u65 Z441 65),Z4099,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1336 u122 122),(R u121 Z2106 121),(R (R Z3104 u108 108) u122 122)⟩,⟨Z775,Z1533,Z2389,Z3351⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u106 (R u100 Z1749 100) 106),(R Z2593 u122 122),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3899,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1049 21),Z1810,(R u100 Z2679 100)⟩,⟨⟨(R u14 Z258 14),Z4028,(R u14 Z258 14),(R u14 Z258 14)⟩,Z1213,(R u101 Z1985 101),Z2859⟩,⟨⟨(R u12 Z519 12),Z4144,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u91 Z1425 91),(R (R Z2217 u108 108) u123 123),Z3187⟩,⟨Z896,Z1582,(R Z2432 u127 127),Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3964,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),(R u37 Z1873 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z345,Z4048,Z345,Z345⟩,Z1229,Z2027,Z2903⟩,⟨⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z4165,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,(R u85 Z1478 85),(R u101 Z2313 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z929,Z1638,(R Z2482 u108 108),Z3608⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R u101 Z1901 101),Z2771⟩,⟨⟨Z402,Z4087,Z402,Z402⟩,Z1288,(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨(R (R (R u14 Z695 14) u16 16) u142 142),(R u14 Z1512 14),(R u106 Z2361 106),(R Z3314 u127 127)⟩,⟨(R u91 Z979 91),Z1658,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,Z1187,(R u101 Z1936 101),Z2806⟩,⟨⟨Z455,Z4126,Z455,Z455⟩,(R Z1340 u122 122),(R u106 Z2161 106),(R u57 Z3112 57)⟩,⟨Z813,Z1544,(R u63 Z2394 63),Z3373⟩,⟨Z1021,(R u106 (R u100 Z1753 100) 106),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1061 85),(R u100 Z1847 100),(R u100 Z2683 100)⟩,⟨⟨Z286,Z4032,Z286,Z286⟩,Z1217,(R u101 Z1995 101),Z2875⟩,⟨⟨Z551,Z4149,Z551,Z551⟩,Z1433,(R Z2222 u123 123),Z3199⟩,⟨Z901,(R u91 Z1591 91),Z2437,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3971,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1103 85),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4070,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1233,(R u100 Z2042 100),Z2908⟩,⟨(R u14 Z625 14),(R u85 Z1488 85),Z2325,Z3302⟩,⟨Z933,Z1644,(R Z2486 u108 108),Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3990,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),(R u37 Z1907 37),Z2790⟩,⟨⟨Z406,Z4091,Z406,Z406⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2064,(R u121 Z2944 121)⟩,⟨Z736,(R u14 Z1516 14),(R u106 Z2372 106),Z3319⟩,⟨Z985,(R u37 (R u1 Z1677 1) 37),Z2579,Z3670⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4010,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1193,(R u101 Z1941 101),(R u63 Z2815 63)⟩,⟨⟨(R u14 Z465 14),Z4130,(R u14 Z465 14),(R u14 Z465 14)⟩,(R u91 Z1373 91),(R (R u106 Z2168 106) u122 122),(R u121 Z3138 121)⟩,⟨(R (R Z826 u76 76) u78 78),(R Z1551 u78 78),(R u63 Z2401 63),Z3425⟩,⟨Z1029,Z1765,Z2632,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1039,(R u100 Z1796 100),(R Z2645 u123 123)⟩,⟨⟨(R u100 Z177 100),Z4019,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1199,(R u37 Z1961 37),Z2839⟩,⟨⟨(R u106 Z495 106),Z4136,(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R u91 Z1390 91) u123 123),Z2188,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1561,Z2413,Z3447⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3913,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u100 Z1860 100),(R u100 Z2689 100)⟩,⟨⟨Z332,Z4041,Z332,Z332⟩,Z1222,Z2009,Z2886⟩,⟨⟨(R u91 Z558 91),Z4155,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u21 Z1449 21),(R u37 Z2285 37),(R Z3207 u122 122)⟩,⟨Z920,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2463,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3976,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u101 Z1890 101),Z2764⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4075,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,(R Z1256 u27 27),Z2047,(R u57 Z2924 57)⟩,⟨(R (R Z668 u69 69) u78 78),Z1501,Z2343,Z3307⟩,⟨(R Z957 u27 27),Z1650,(R u121 Z2516 121),Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3999,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R u37 Z1912 37),Z2795⟩,⟨⟨(R u65 Z434 65),Z4096,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1326,(R u121 (R u106 Z2096 106) 121),(R (R Z3100 u122 122) u123 123)⟩,⟨Z772,Z1522,Z2386,Z3326⟩,⟨Z1001,(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1045 21),(R u100 Z1800 100),(R u100 Z2676 100)⟩,⟨⟨(R u100 Z186 100),Z4025,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1203,(R u37 Z1972 37),(R Z2854 u127 127)⟩,⟨⟨(R u12 Z513 12),Z4141,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u91 Z1421 91),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u63 Z1573 63),Z2426,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3961,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R (R u100 Z1868 100) u108 108),(R u100 Z2693 100)⟩,⟨⟨Z336,Z4045,Z336,Z336⟩,Z1226,Z2021,Z2899⟩,⟨⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z4159,(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,(R u21 Z1461 21),(R u101 Z2304 101),(R u63 Z3227 63)⟩,⟨Z924,Z1634,Z2475,Z3557⟩⟩,⟨⟨⟨Z87,Z3981,Z87,Z87⟩,(R u85 Z1112 85),(R u101 Z1895 101),Z2768⟩,⟨⟨Z396,Z4084,Z396,Z396⟩,(R u121 (R u91 Z1274 91) 121),Z2051,(R u57 Z2928 57)⟩,⟨(R (R (R u14 Z692 14) u16 16) u142 142),Z1507,(R Z2350 u42 42),(R Z3311 u127 127)⟩,⟨(R u91 Z970 91),Z1655,Z2560,Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),(R u101 Z1932 101),Z2802⟩,⟨⟨(R u65 Z443 65),Z4100,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1337 u122 122),(R u121 Z2109 121),Z3105⟩,⟨Z776,Z1537,(R u63 Z2390 63),Z3352⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1750 100),Z2594,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3900,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),Z1811,Z2680⟩,⟨⟨(R u14 Z262 14),Z4029,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1214,(R u101 Z1986 101),Z2862⟩,⟨⟨(R u12 Z521 12),Z4145,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u91 Z1427 91),(R (R Z2219 u108 108) u123 123),Z3188⟩,⟨Z897,(R u91 Z1584 91),(R Z2433 u127 127),Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3966,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),(R u37 Z1874 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z346,Z4065,Z346,Z346⟩,Z1230,Z2031,Z2905⟩,⟨Z618,(R u85 Z1481 85),(R u101 Z2316 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z930,Z1640,(R Z2483 u108 108),Z3610⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3987,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),(R u101 (R Z1904 u69 69) 101),Z2776⟩,⟨⟨Z403,Z4088,Z403,Z403⟩,Z1293,(R u100 Z2056 100),(R u121 Z2941 121)⟩,⟨(R (R u14 Z696 14) u142 142),Z1513,(R u106 Z2366 106),(R Z3315 u127 127)⟩,⟨(R u91 Z980 91),Z1659,(R (R Z2566 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4007,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1189,(R u101 Z1937 101),(R u63 Z2811 63)⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,(R u91 Z1369 91),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z823,(R Z1547 u78 78),Z2395,Z3378⟩,⟨Z1022,(R u100 Z1754 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3908,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1062 85),(R u100 Z1848 100),(R u100 Z2685 100)⟩,⟨⟨Z289,Z4035,Z289,Z289⟩,Z1218,(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u91 Z554 91),Z4150,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1435,Z2276,Z3200⟩,⟨Z903,(R u91 Z1596 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3972,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1104 85),(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,Z1234,(R u100 Z2043 100),Z2909⟩,⟨(R Z644 u5 5),(R u85 Z1490 85),Z2329,Z3303⟩,⟨Z934,Z1645,(R Z2487 u108 108),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3991,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1144 21),(R u37 Z1908 37),Z2791⟩,⟨⟨(R u1 Z408 1),Z4092,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u57 Z2076 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z755,(R u14 Z1517 14),(R Z2379 u78 78),Z3321⟩,⟨Z989,(R u37 (R u1 Z1678 1) 37),Z2580,Z3689⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4012,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1194,Z1957,(R u63 Z2823 63)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4131,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,(R u91 Z1375 91),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3150 121)⟩,⟨Z830,(R Z1552 u78 78),(R u63 Z2402 63),Z3427⟩,⟨Z1033,Z1782,Z2636,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1040,(R u100 Z1797 100),(R Z2646 u123 123)⟩,⟨⟨Z179,Z4020,Z179,Z179⟩,Z1200,(R u37 Z1969 37),Z2842⟩,⟨⟨(R u106 Z505 106),Z4137,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R u91 Z1391 91) u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u63 Z1562 63),Z2415,Z3488⟩⟩,⟨⟨⟨Z35,Z3914,Z35,Z35⟩,(R u85 Z1069 85),(R (R u100 Z1865 100) u108 108),(R u100 Z2690 100)⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,Z1223,Z2011,Z2887⟩,⟨⟨(R Z560 u76 76),Z4156,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u21 Z1452 21),(R u37 Z2287 37),(R Z3209 u122 122)⟩,⟨Z921,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2464,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3977,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u101 Z1891 101),Z2765⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4076,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R u121 (R u91 Z1265 91) 121),(R u100 Z2048 100),(R u57 Z2925 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1503 14),(R u14 Z2344 14),Z3308⟩,⟨(R Z962 u27 27),Z1651,Z2537,Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1167 85),(R u37 Z1913 37),Z2796⟩,⟨⟨(R u65 Z437 65),Z4097,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1328,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z773,Z1527,Z2387,Z3327⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1712,(R Z2591 u122 122),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3897,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1046 21),(R u100 Z1801 100),Z2677⟩,⟨⟨(R Z188 u76 76),Z4026,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1205,(R u37 Z1974 37),(R Z2856 u127 127)⟩,⟨⟨(R u12 Z516 12),Z4142,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u91 Z1422 91),Z2211,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z883,(R Z1574 u27 27),(R Z2429 u127 127),Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3962,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R (R u100 Z1869 100) u108 108),Z2695⟩,⟨⟨Z343,Z4046,Z343,Z343⟩,Z1227,Z2025,Z2900⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4162,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R u21 Z1462 21),(R u101 Z2310 101),(R u63 Z3231 63)⟩,⟨Z925,Z1635,Z2477,Z3559⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z1128,(R u101 Z1896 101),Z2769⟩,⟨⟨Z400,Z4085,Z400,Z400⟩,(R u121 (R u91 Z1277 91) 121),Z2052,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R (R u14 Z693 14) u16 16) u142 142),(R u14 Z1510 14),(R u106 Z2356 106),(R Z3312 u127 127)⟩,⟨(R u91 Z971 91),Z1656,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,(R u101 Z1933 101),Z2803⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1338 u122 122),(R u106 Z2148 106),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z811,Z1539,Z2391,Z3353⟩,⟨Z1016,(R u100 Z1751 100),Z2613,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3901,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1817,(R u100 Z2681 100)⟩,⟨⟨(R Z270 u5 5),Z4030,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1215,(R u101 Z1987 101),Z2863⟩,⟨⟨(R Z538 u27 27),Z4146,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u91 Z1429 91),(R (R Z2220 u108 108) u123 123),Z3192⟩,⟨Z898,(R u91 Z1585 91),(R Z2434 u127 127),Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3967,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1083 21),(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z347 u69 69),Z4066,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1231,(R Z2033 u36 36),Z2906⟩,⟨(R u14 Z621 14),(R u85 Z1482 85),(R u101 Z2317 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z931,Z1641,(R Z2484 u108 108),Z3611⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3988,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),Z1905,Z2777⟩,⟨⟨Z404,Z4089,Z404,Z404⟩,Z1296,Z2057,(R u121 Z2942 121)⟩,⟨(R (R (R u14 Z697 14) u16 16) u142 142),(R u14 Z1514 14),(R u106 Z2367 106),Z3317⟩,⟨Z981,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3666⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4008,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1191,(R u101 Z1939 101),Z2812⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4128,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,(R u91 Z1370 91),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R Z824 u76 76) u78 78),(R Z1549 u78 78),(R u63 Z2398 63),Z3380⟩,⟨Z1027,(R u106 Z1755 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3909,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1064 85),(R u100 Z1850 100),Z2686⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z4036,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1219,(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u91 Z555 91),Z4151,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1438,(R u37 Z2278 37),Z3204⟩,⟨Z904,(R Z1603 u127 127),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3973,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1105 85),(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z365,Z4072,Z365,Z365⟩,Z1235,(R u100 Z2044 100),Z2910⟩,⟨Z656,(R u85 Z1493 85),Z2332,Z3304⟩,⟨Z936,Z1646,Z2488,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3992,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),(R u37 Z1909 37),Z2792⟩,⟨⟨(R u1 Z414 1),Z4093,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u57 Z2080 57),Z3052⟩,⟨Z757,Z1518,Z2382,Z3322⟩,⟨Z990,(R u101 (R u65 Z1692 65) 101),Z2583,Z3690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4013,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1195,Z1958,(R u63 Z2824 63)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4133,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,(R u91 Z1379 91),Z2170,(R Z3155 u127 127)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1553,Z2404,Z3428⟩,⟨Z1036,Z1785,(R Z2641 u123 123),Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1041,(R u100 Z1798 100),Z2674⟩,⟨⟨(R u100 Z180 100),Z4021,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1201,(R u37 Z1970 37),Z2851⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4138,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R (R u91 Z1392 91) u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u63 Z1563 63),Z2417,Z3489⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3915,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1073 85),(R (R u100 Z1866 100) u108 108),Z2691⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,Z1224,Z2019,Z2888⟩,⟨⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z4157,(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140)⟩,(R u21 Z1456 21),(R u37 Z2291 37),(R Z3210 u122 122)⟩,⟨Z922,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2465,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),(R u101 Z1892 101),Z2766⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4077,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,(R u121 Z1268 121),(R u100 Z2049 100),(R u57 Z2926 57)⟩,⟨(R u14 Z689 14),Z1504,(R u14 Z2345 14),Z3309⟩,⟨(R u91 Z967 91),Z1653,Z2541,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4001,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R u37 Z1914 37),Z2797⟩,⟨⟨(R u65 Z440 65),Z4098,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1331,(R u121 Z2102 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z774,Z1530,(R u63 Z2388 63),Z3328⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z1734 u36 36) u42 42),(R Z2592 u122 122),Z3749⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1048 21),Z1808,Z2678⟩,⟨⟨Z247,Z4027,Z247,Z247⟩,Z1206,(R Z1983 u167 167),(R Z2858 u127 127)⟩,⟨⟨(R u12 Z517 12),Z4143,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u91 Z1424 91),Z2214,Z3186⟩,⟨Z894,(R u91 Z1580 91),(R Z2431 u127 127),Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3963,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1078 21),(R (R u100 Z1870 100) u108 108),Z2700⟩,⟨⟨Z344,Z4047,Z344,Z344⟩,Z1228,Z2026,Z2901⟩,⟨⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z4163,(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,(R u85 Z1475 85),(R u101 Z2311 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z927,Z1637,Z2481,Z3604⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3983,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u101 Z1898 101),Z2770⟩,⟨⟨Z401,Z4086,Z401,Z401⟩,(R u121 Z1280 121),(R u100 Z2054 100),(R u121 Z2939 121)⟩,⟨(R (R (R u14 Z694 14) u16 16) u142 142),Z1511,Z2358,(R Z3313 u127 127)⟩,⟨Z972,Z1657,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,Z1182,(R u101 Z1934 101),Z2804⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1339 u122 122),(R u106 Z2152 106),(R u57 Z3111 57)⟩,⟨Z812,Z1541,(R u63 Z2392 63),Z3359⟩,⟨Z1017,(R u106 (R u100 Z1752 100) 106),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3903,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R u100 Z1845 100),Z2682⟩,⟨⟨Z285,Z4031,Z285,Z285⟩,Z1216,(R u101 Z1988 101),Z2869⟩,⟨⟨(R u91 Z550 91),Z4148,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1431,(R (R Z2221 u108 108) u123 123),Z3198⟩,⟨Z899,Z1587,Z2435,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3968,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z348 u69 69),Z4069,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1232,(R Z2034 u36 36),Z2907⟩,⟨(R u14 Z622 14),(R u85 Z1487 85),(R u101 Z2320 101),Z3301⟩,⟨Z932,Z1643,Z2485,Z3612⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3989,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1140 21),(R u37 Z1906 37),Z2778⟩,⟨⟨Z405,Z4090,Z405,Z405⟩,Z1305,Z2061,(R u121 Z2943 121)⟩,⟨Z724,Z1515,Z2369,Z3318⟩,⟨(R u91 Z982 91),(R u37 (R u1 Z1672 1) 37),Z2574,Z3668⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4009,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1192,(R u101 Z1940 101),(R u63 Z2814 63)⟩,⟨⟨(R u12 Z462 12),Z4129,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u91 Z1372 91),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3137 121)⟩,⟨(R (R Z825 u76 76) u78 78),(R Z1550 u78 78),(R u63 Z2399 63),Z3422⟩,⟨Z1028,(R u106 Z1758 106),Z2630,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3910,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1065 85),(R u100 Z1851 100),(R u100 Z2687 100)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4037,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1220,(R u101 Z1998 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z556,Z4152,Z556,Z556⟩,(R Z1446 u76 76),(R u37 Z2281 37),(R Z3205 u122 122)⟩,⟨Z906,Z1606,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3974,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z366,Z4073,Z366,Z366⟩,(R u57 Z1242 57),Z2045,Z2911⟩,⟨Z660,Z1496,(R u14 Z2333 14),Z3305⟩,⟨Z943,Z1647,(R u57 Z2490 57),Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3997,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R u37 Z1910 37),Z2793⟩,⟨⟨(R u1 Z415 1),Z4094,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2086 u42 42),Z3096⟩,⟨Z760,(R u14 Z1519 14),Z2383,Z3323⟩,⟨Z992,(R u101 (R u65 Z1698 65) 101),Z2586,Z3692⟩⟩,⟨⟨⟨Z173,Z4014,Z173,Z173⟩,Z1196,(R u37 Z1959 37),Z2829⟩,⟨⟨(R u12 Z473 12),Z4134,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u91 Z1384 91),Z2181,Z3158⟩,⟨(R u21 (R u1 Z842 1) 21),Z1556,Z2409,Z3430⟩,⟨Z1037,(R Z1787 u36 36),(R Z2642 u123 123),Z3821⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

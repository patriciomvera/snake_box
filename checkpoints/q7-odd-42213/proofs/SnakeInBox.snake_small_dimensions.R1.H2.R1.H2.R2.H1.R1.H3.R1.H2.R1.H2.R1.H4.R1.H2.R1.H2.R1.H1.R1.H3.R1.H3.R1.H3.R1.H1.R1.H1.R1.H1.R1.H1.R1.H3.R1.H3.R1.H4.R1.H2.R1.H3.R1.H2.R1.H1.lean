import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2722931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15772450916) (lf 57349) (lf 57349)) (lf 1433763) (lf 14027448465) (lf 17114833147)) (node (lf 92919001391241) (lf 417811) (lf 14967087323) (lf 3277083)) (node (lf 14295670933) (lf 1564735) (lf 55531981545509) (lf 11275468816)) (node (lf 35736342700049) (lf 118211393151111) (lf 8389501005) (lf 15302197348))) (node (node (node (lf 2483101701) (lf 17047683192) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 51132995624981) (lf 139104127525053)) (node (lf 11745239183) (lf 103366241058964) (lf 16980353237) (lf 3162411)) (node (lf 118207768879239) (lf 35738221944865) (lf 56631493189671) (lf 11275534360)) (node (lf 10773348927599370608674) (lf 12175328519692063703106) (lf 140203773452495) (lf 136351522422836))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 47834259308566) (lf 141304359002361)) (node (lf 3422724115) (lf 12819325083) (lf 17114587351) (lf 3293509)) (node (lf 972861642219094152) (lf 811075) (lf 1908841) (lf 12080021539)) (node (lf 6912598055) (lf 7315628109) (lf 1007667) (lf 14362001475))) (node (node (lf 7305658333200028598407) (lf 4362477585) (lf 14564384921) (lf 3260675)) (node (lf 10182981044251920580612) (lf 12953559227) (lf 17248788697) (lf 3293535)) (node (lf 103364428988556) (lf 125907840311429) (lf 128108541542568) (lf 876579)) (node (lf 792726454291169416) (lf 6375989319) (lf 17114800375) (lf 125358553464916)))) (node (node (node (node (lf 1106053) (lf 15435915366) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 5839167571) (lf 17114816699)) (node (lf 1207006484530044932) (lf 1482805) (lf 9224371956933029675162) (lf 3244321)) (node (lf 1677910035) (lf 12953575611) (lf 468429893160960036) (lf 13087408144)) (node (lf 303139) (lf 1035941177349128326) (lf 110016824868412175078228012) (lf 16644374648))) (node (node (lf 4630683653) (lf 12684992653) (lf 46734747664404) (lf 1139548160517701820)) (node (lf 13892968591) (lf 4161159190) (lf 2072797) (lf 3309867)) (node (lf 1253401) (lf 35738154827808) (lf 468430992672604198) (lf 13087473688)) (node (lf 125905692598437) (lf 1925325) (lf 1076488969238724782) (lf 13087801408))) (node (node (lf 4764803079) (lf 11745419407) (lf 135804250415303) (lf 141304358969537)) (node (lf 14161191059) (lf 1548349) (lf 2089183) (lf 3244363)) (node (lf 155037179535378) (lf 1859779) (lf 8121032807) (lf 548899)) (node (lf 127005338443943) (lf 15906513101) (lf 67076786634802) (lf 15435874371))) (node (node (lf 1677795335) (lf 106114751783057) (lf 136903762026649) (lf 3350935)) (node (lf 117108257235091) (lf 16980091067) (lf 122060556402896) (lf 3342691)) (node (lf 120958896734348) (lf 1026937276495052932) (lf 893035) (lf 16643981347)) (node (lf 1044931881915957384) (lf 14966989007) (lf 17114783959) (lf 136353669906516)))) (node (node (node (node (lf 1204359) (lf 17047535718) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 5839151123) (lf 68727732019261)) (node (lf 13758505101) (lf 32988906012692) (lf 1567303803656110156) (lf 3227941)) (node (lf 5838675991) (lf 17114341567) (lf 130307766132901) (lf 126453501706256)) (node (lf 1351843) (lf 57179973926980) (lf 1135037413930598572) (lf 12080144436))) (node (node (lf 10000343173) (lf 1433647) (lf 990910679573217428) (lf 141304358953199)) (node (lf 114908697059465) (lf 4094124083) (lf 1826911) (lf 3178813)) (node (lf 18143619751945) (lf 140750441922748) (lf 131407143526599) (lf 126454038577176)) (node (lf 99517413499013) (lf 1794243) (lf 7449747505) (lf 126456722931776))) (node (node (lf 10134560903) (lf 16040452239) (lf 9076798002144061571222) (lf 17249050817)) (node (lf 29138736029715) (lf 35738221977645) (lf 140202699579599) (lf 3178845)) (node (lf 1794203) (lf 6778691653) (lf 860261) (lf 14227767331)) (node (lf 1035923583082487970) (lf 13758931085) (lf 2023603) (lf 1925315))) (node (node (lf 1677860873) (lf 106114751733905) (lf 6376104027) (lf 3293453)) (node (lf 10268876933) (lf 12953559213) (lf 140752254075088) (lf 3342703)) (node (lf 14966841499) (lf 6912925767) (lf 1941739) (lf 2080803)) (node (lf 483375) (lf 16040714439) (lf 140754200477928) (lf 126458199326806)))) (node (node (node (node (lf 1597587) (lf 16913358972) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 14698602707) (lf 68727664902204)) (node (lf 918828891648401540) (lf 103366241173668) (lf 1810651) (lf 3227943)) (node (lf 10268893331) (lf 1581121) (lf 1044961022799544484) (lf 138548129792016)) (node (lf 1351717) (lf 57179973910536) (lf 7449927759) (lf 125356405981236))) (node (node (lf 13221601413) (lf 4228243495) (lf 1761367) (lf 9445881521099733975230)) (node (lf 936845489248256140) (lf 8254906427) (lf 14967070935) (lf 3277119)) (node (lf 17593863929864) (lf 1597507) (lf 8781695141208057757862) (lf 138548666662936)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 60480119504944) (lf 138551351017536))) (node (node (lf 13355835527) (lf 3288719377) (lf 14564384981) (lf 3187075)) (node (lf 46730922074117) (lf 11658630518499585720364) (lf 14967087321) (lf 3342685)) (node (lf 14832328853) (lf 55531042021381) (lf 128108608659625) (lf 15301640227)) (node (lf 97318121808009) (lf 1695823) (lf 1859795) (lf 16913031292))) (node (node (lf 92919001325703) (lf 434227) (lf 6376087635) (lf 3293461)) (node (lf 117108257235077) (lf 139100905971885) (lf 15504023779) (lf 3309947)) (node (lf 122056126677134) (lf 56630151012359) (lf 1941613) (lf 1376323)) (node (lf 1433773) (lf 1712209) (lf 2056315) (lf 138552827412566))))) (node (node (node (node (node (lf 155653) (lf 136354743648356) (lf 155653) (lf 155653)) (lf 1532079) (lf 14027432081) (lf 16980599003)) (node (lf 756688309476966532) (lf 12550840499) (lf 14832853203) (lf 3326235)) (node (lf 117110136283269) (lf 4362592315) (lf 59930162274341) (lf 98965710602256)) (node (lf 158331889188880) (lf 127007486173319) (lf 8389500973) (lf 15436415078))) (node (node (node (lf 4630585349) (lf 17047715964) (lf 4630585349) (lf 4630585349)) (lf 12684992677) (lf 51132995510293) (lf 1153060609606910172)) (node (lf 13892722831) (lf 4228276247) (lf 1810645) (lf 3195179)) (node (lf 14429642899) (lf 35738289143856) (lf 61029808136231) (lf 98966247473176)) (node (lf 10773348923200854310916) (lf 1695949) (lf 140203773452463) (lf 138550545711156))) (node (node (lf 1105927) (lf 11879702671) (lf 51682885550102) (lf 17249067261)) (node (lf 3025491222364862709779) (lf 12550824091) (lf 1827031) (lf 3342663)) (node (lf 118757524684936) (lf 1614019) (lf 7047274597) (lf 12080930868)) (node (lf 6912532487) (lf 7315496973) (lf 811091) (lf 14362894422))) (node (node (lf 1122313) (lf 11215908654132681342992) (lf 136903762043033) (lf 3293443)) (node (lf 10182981059645083369476) (lf 139101174472891) (lf 17248788689) (lf 3318163)) (node (lf 120956615032972) (lf 125908377182341) (lf 136355080093864) (lf 1925155)) (node (lf 1044931881915957412) (lf 7449731143) (lf 16712130791) (lf 126458065109076)))) (node (node (node (node (lf 1204357) (lf 15772467302) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 6107603027) (lf 16846119099)) (node (lf 9731940485) (lf 29140480991253) (lf 1810525) (lf 3326241)) (node (lf 47830433718291) (lf 140200686117051) (lf 486445941139210276) (lf 116557896908816)) (node (lf 319523) (lf 5436399685) (lf 139104127590605) (lf 16912810108))) (node (node (lf 4630814725) (lf 15906349229) (lf 50583239688212) (lf 1153060608667254972)) (node (lf 927837190414786694) (lf 3355754518) (lf 14832804045) (lf 3326251)) (node (lf 18143619768341) (lf 141300197744817) (lf 495453140528185382) (lf 116558433779736)) (node (lf 99517145063557) (lf 1695939) (lf 1144045712696787118) (lf 116561118134336))) (node (node (lf 2617434119) (lf 16040452263) (lf 122609976533143) (lf 17249067201)) (node (lf 12013756563) (lf 35738222026805) (lf 140202699612375) (lf 3260747)) (node (lf 155037179789339) (lf 1613893) (lf 860263) (lf 1597475)) (node (lf 127004935774343) (lf 14027432077) (lf 2056439) (lf 15436636262))) (node (node (lf 13745036271621) (lf 106114751766697) (lf 16711884953) (lf 3178761)) (node (lf 12147925139) (lf 106115557138605) (lf 140752388325592) (lf 3342701)) (node (lf 10403111055) (lf 1630279) (lf 909419) (lf 16644333688)) (node (lf 1044931881915941000) (lf 16040730831) (lf 16577781975) (lf 138552693194836)))) (node (node (node (node (lf 1335431) (lf 16643981419) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 14430150867) (lf 68727731888189)) (node (lf 11610988677) (lf 29140413874196) (lf 1567320846287716428) (lf 3309861)) (node (lf 5838659603) (lf 17114325179) (lf 130307497435301) (lf 9664552976)) (node (lf 1368227) (lf 43985163288584) (lf 1067481769849749676) (lf 13087703092))) (node (node (lf 11074084997) (lf 3288719399) (lf 972894631594852500) (lf 141304358887615)) (node (lf 792713258540826760) (lf 4094124059) (lf 1576312102422495310) (lf 3277117)) (node (lf 17593863946260) (lf 1153027620231151792) (lf 131407143297191) (lf 10201423896)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 7315529777) (lf 12885778496))) (node (node (lf 11208302727) (lf 8781505959783715618958) (lf 9076770979996205891734) (lf 17249018049)) (node (lf 46730922074131) (lf 68723839311925) (lf 14967038159) (lf 3244381)) (node (lf 14698111123) (lf 5704818693) (lf 8121032805) (lf 14228414548)) (node (lf 1035923583015338118) (lf 15906611405) (lf 2056419) (lf 16643981379))) (node (node (lf 9739988966106397196292) (lf 864788446912544936) (lf 6241869907) (lf 3178773)) (node (lf 12147957909) (lf 139101174472877) (lf 1859683) (lf 3252619)) (node (lf 12819030159) (lf 5839052807) (lf 1958123) (lf 2080931)) (node (lf 483363) (lf 13893165199) (lf 140754200477912) (lf 14362173526)))) (node (node (node (node (lf 873787397950718084) (lf 2080875) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 14430134419) (lf 68727664771132)) (node (lf 9731956871) (lf 103366241173652) (lf 14832853205) (lf 3260711)) (node (lf 118207768879251) (lf 35738356260913) (lf 1062975421309026468) (lf 17046831120)) (node (lf 55528894341157) (lf 647245) (lf 7449927727) (lf 126455917625396))) (node (node (lf 11074183301) (lf 7449468967) (lf 52232641372183) (lf 9445881521099197104318)) (node (lf 936845489248256136) (lf 4501284810151336230938) (lf 17114587355) (lf 3350935)) (node (lf 84122707067016) (lf 565315) (lf 9076843046387410583718) (lf 17046896664)) (node (lf 8412526040113556504708) (lf 7315529805) (lf 59380607877168) (lf 17047224384))) (node (node (lf 11208417415) (lf 35737416605713) (lf 136903762043093) (lf 3195139)) (node (lf 46732801155093) (lf 11658900736126696767532) (lf 14967054545) (lf 3211615)) (node (lf 14832328845) (lf 97926681115943859833552900) (lf 136904835915945) (lf 15302156388)) (node (lf 128104984289445) (lf 5436465223) (lf 1859763) (lf 2080835))) (node (node (lf 84122371432581) (lf 3959857203) (lf 8255168603) (lf 3277079)) (node (lf 117110136316053) (lf 16980091061) (lf 1876069) (lf 3342715)) (node (lf 122058542629014) (lf 56630687883271) (lf 8389501029) (lf 1597608)) (node (lf 1417379) (lf 663631) (lf 8389615707) (lf 17047404630))))) (node (node (node (node (node (lf 155655) (lf 138553766936676) (lf 155655) (lf 155655)) (lf 1925295) (lf 114912791199888) (lf 16980598971)) (node (lf 1155085) (lf 12148170899) (lf 14832853147) (lf 3178785)) (node (lf 7822230218758660702340) (lf 4362592303) (lf 486445941139456068) (lf 105562780467216)) (node (lf 158333969637392) (lf 127008023044231) (lf 68726792429645) (lf 1376363))) (node (node (lf 1409392645) (lf 11611185293) (lf 50583239802948) (lf 1153060609606910140)) (node (lf 11745222791) (lf 4228177943) (lf 16980353229) (lf 3244331)) (node (lf 14429642887) (lf 35738289143840) (lf 495453140528414790) (lf 105563317338136)) (node (lf 99517413531813) (lf 1679555) (lf 140203773255855) (lf 17047126068))) (node (node (lf 1543577607) (lf 16040468655) (lf 119311441748119) (lf 141304359002305)) (node (lf 10134659219) (lf 16845856923) (lf 17114587343) (lf 3162443)) (node (lf 118757524668552) (lf 1630403) (lf 66527500755045) (lf 12885426211)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 811059) (lf 15301640259))) (node (node (lf 13745036271623) (lf 106114751783081) (lf 16711885013) (lf 3318163)) (node (lf 10268876947) (lf 12685107381) (lf 17248755921) (lf 3342687)) (node (lf 120958896783508) (lf 954875284410613892) (lf 136355080077480) (lf 1335403)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 16712130775) (lf 14227955796)))) (node (node (node (node (lf 1335429) (lf 136354877866086) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 5704933395) (lf 2072701)) (node (lf 95117487743109) (lf 33538661720085) (lf 68725718605909) (lf 3178789)) (node (lf 1677910023) (lf 12953575599) (lf 130307497681061) (lf 117657408552976)) (node (lf 417827) (lf 4765294601) (lf 139104127590573) (lf 2080936))) (node (node (lf 2508919334607006007301) (lf 15906218125) (lf 119311307415701) (lf 141304358985967)) (node (lf 1187857) (lf 4161060886) (lf 16980353237) (lf 3178801)) (node (lf 13745439023113) (lf 106115624304816) (lf 131407277777095) (lf 117657945423896)) (node (lf 125906229469349) (lf 1794255) (lf 7449976913) (lf 117660629778496))) (node (node (lf 4764917767) (lf 12819226767) (lf 9076798002144061571270) (lf 17249050873)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 14967070935) (lf 3293515)) (node (lf 1269907) (lf 5704884293) (lf 8121032807) (lf 1335363)) (node (lf 127005338427527) (lf 14832738501) (lf 2023651) (lf 1925187))) (node (node (lf 1140924421) (lf 97318390276241) (lf 1117012018962530456) (lf 3211529)) (node (lf 14295408787) (lf 12953559221) (lf 140752388325584) (lf 3260783)) (node (lf 12819062935) (lf 5839118407) (lf 876643) (lf 16912449571)) (node (lf 483373) (lf 14027448463) (lf 2039929) (lf 17047388244)))) (node (node (node (node (lf 1597575) (lf 16644923512) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 14698586323) (lf 68726792364093)) (node (lf 13758472325) (lf 32988905898004) (lf 14832853205) (lf 3162407)) (node (lf 5838659591) (lf 17114325167) (lf 1062977070778040516) (lf 15771762704)) (node (lf 1466531) (lf 57179302821896) (lf 1135037413930401964) (lf 116560312827956))) (node (node (lf 13221568645) (lf 4228259887) (lf 990909030104334484) (lf 9445881521099734106334)) (node (lf 936828446616682632) (lf 8254890043) (lf 192420910940238) (lf 3309885)) (node (lf 13745371906056) (lf 140750441922736) (lf 9076870068535266394310) (lf 15771828248)) (node (lf 125906229436549) (lf 1679437) (lf 60480388137040) (lf 15772155968))) (node (node (lf 13355786375) (lf 1450033) (lf 9076798002144061472918) (lf 1157564759124410560)) (node (lf 46732801122323) (lf 68723839311917) (lf 17114587351) (lf 3277149)) (node (lf 10403094669) (lf 6778560517) (lf 991337) (lf 14362001443)) (node (lf 97318121824421) (lf 15906480269) (lf 2056403) (lf 16644595832))) (node (node (lf 84122371432583) (lf 864788446912544912) (lf 8255152219) (lf 3195157)) (node (lf 14295441557) (lf 16980123837) (lf 6913040483) (lf 3187075)) (node (lf 14966841495) (lf 6912794631) (lf 1925347) (lf 12080971828)) (node (lf 876603) (lf 16040714383) (lf 136905708339416) (lf 15772336214)))) (node (node (node (node (lf 1089541) (lf 2081003) (lf 1089541) (lf 1089541)) (lf 12685025453) (lf 14698569875) (lf 68726725247036)) (node (lf 96216999387271) (lf 99517749035156) (lf 16980353243) (lf 3309863)) (node (lf 10268893319) (lf 35738356260897) (lf 1062977070777794724) (lf 10200834072)) (node (lf 55528894275589) (lf 745549) (lf 7449731119) (lf 12080472116))) (node (node (lf 13221666949) (lf 7449600047) (lf 51682885648454) (lf 9445881518900173848766)) (node (lf 936845489248239752) (lf 12819341499) (lf 1827035) (lf 3178821)) (node (lf 972861642219094152) (lf 581699) (lf 9076870068535266164902) (lf 1376291)) (node (lf 1368103) (lf 6241755205) (lf 1007715) (lf 14227767363))) (node (node (lf 13355901063) (lf 4362477613) (lf 119311441764505) (lf 3227907)) (node (lf 46732801122309) (lf 11658900734477227950124) (lf 17248805081) (lf 3244383)) (node (lf 14832607387) (lf 125908377247941) (lf 136904835899561) (lf 15435874339)) (node (lf 128104447385737) (lf 6376005711) (lf 1728691) (lf 2080963))) (node (node (lf 92918464454789) (lf 3557187603) (lf 6376087579) (lf 3293463)) (node (lf 12147925125) (lf 16980091053) (lf 59930162520133) (lf 83572547584016)) (node (lf 122058542629006) (lf 98531217821735768159698950) (lf 7315693645) (lf 14228455508)) (node (lf 1532077) (lf 663629) (lf 8389615675) (lf 126459138850916))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17047519332) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 1728595) (lf 17114816731)) (node (lf 1207006484530069517) (lf 12550824083) (lf 14967070875) (lf 3211553)) (node (lf 1237015) (lf 1432179870104240174) (lf 486445941139456036) (lf 9664225296)) (node (lf 1335331) (lf 963883583311200390) (lf 68726792429613) (lf 1925288))) (node (node (lf 2483200005) (lf 15906218149) (lf 50583239802900) (lf 1153060609606779068)) (node (lf 13892706439) (lf 4161159206) (lf 1810637) (lf 3260715)) (node (lf 963853893275631750) (lf 35738289045536) (lf 495453140528414758) (lf 10201096216)) (node (lf 95119098552453) (lf 1794253) (lf 1144045712696983726) (lf 12885450816))) (node (node (lf 2617319431) (lf 12819226791) (lf 122610110881991) (lf 17249067257)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 1827023) (lf 3195211)) (node (lf 1269787) (lf 1728707) (lf 7047274597) (lf 12886237248)) (node (lf 96218610196615) (lf 14832771277) (lf 679987) (lf 15302418532))) (node (node (lf 1140924423) (lf 97318524493969) (lf 14564368537) (lf 3326211)) (node (lf 99516071190675) (lf 139100906021045) (lf 1153043565163249872) (lf 3309923)) (node (lf 120958896783500) (lf 1026932878448541828) (lf 1925227) (lf 1925283)) (node (lf 1044928033423917192) (lf 14027448519) (lf 17114783975) (lf 15772319828)))) (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 6107619411) (lf 68727732019293)) (node (lf 11611021453) (lf 32988906012708) (lf 68725718556749) (lf 3195173)) (node (lf 47830433718279) (lf 140200686117039) (lf 130307766132933) (lf 125353990062096)) (node (lf 811043) (lf 5436383241) (lf 130307497500845) (lf 105565196386356))) (node (node (lf 9463472261) (lf 8707709976289488437388) (lf 990910679573217476) (lf 141304358985919)) (node (lf 2951695242168969035784) (lf 4228358203) (lf 16980353229) (lf 3309873)) (node (lf 18143619768329) (lf 1153027620231151792) (lf 128108608413863) (lf 125354526933016)) (node (lf 125905424130181) (lf 1925327) (lf 7449976881) (lf 125357211287616))) (node (node (lf 4765048839) (lf 16040583343) (lf 8191327264458147414166) (lf 141304224751809)) (node (lf 1220629) (lf 68723570860085) (lf 17114587355) (lf 3342667)) (node (lf 1532059) (lf 6778626117) (lf 8121032805) (lf 1597603)) (node (lf 783718705347707014) (lf 15906480325) (lf 2023635) (lf 1597547))) (node (node (lf 1677795333) (lf 106114751766673) (lf 1794139) (lf 3178765)) (node (lf 117110136283283) (lf 139101174472885) (lf 140752388292816) (lf 3285391)) (node (lf 12819062927) (lf 6912860231) (lf 1007723) (lf 16912769148)) (node (lf 385059) (lf 14966972615) (lf 1153058410315186392) (lf 125358687682646)))) (node (node (node (node (lf 1335443) (lf 16912449643) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 14295916691) (lf 68727664902236)) (node (lf 13758734477) (lf 99517816152213) (lf 16980353243) (lf 3211559)) (node (lf 10256777027746147745798) (lf 1144019871287689390) (lf 1062977070778040484) (lf 136349106503696)) (node (lf 1859747) (lf 57179973926920) (lf 1957999) (lf 117659824472116))) (node (node (lf 11074117765) (lf 7449485359) (lf 990910679573102740) (lf 9445881521099734106302)) (node (lf 7674638247921714299016) (lf 4228341787) (lf 192420910907470) (lf 3211583)) (node (lf 17593863946248) (lf 140750441906352) (lf 9076870068535266394278) (lf 136349643374616)) (node (lf 6641602578041397330052) (lf 5436448837) (lf 60480388137008) (lf 136352327729216))) (node (node (lf 10134610055) (lf 4362477615) (lf 9076798001593970114710) (lf 3162371)) (node (lf 29138736029701) (lf 68723570810925) (lf 17114587343) (lf 3293533)) (node (lf 12684845205) (lf 55531042086981) (lf 136904835916005) (lf 14362632278)) (node (lf 128104984289447) (lf 8707854109071898083468) (lf 2056371) (lf 16912449603))) (node (node (lf 92918464454791) (lf 1466419) (lf 6241869851) (lf 3277077)) (node (lf 99516071190661) (lf 12685058221) (lf 106993846205060452603936802) (lf 3219847)) (node (lf 104463940632718) (lf 56630687948871) (lf 2056427) (lf 12886278208)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 140754200363224) (lf 136353804124246)))) (node (node (node (node (lf 1409359877) (lf 138555109113976) (lf 1409359877) (lf 1409359877)) (lf 11879686285) (lf 1744981) (lf 141304224653501)) (node (lf 113809185431687) (lf 846776247694688404) (lf 14832804045) (lf 3326247)) (node (lf 14429659287) (lf 35738356162593) (lf 1892455) (lf 10939990040)) (node (lf 10773132750418740527108) (lf 745551) (lf 13503516619794991923246) (lf 15772057652))) (node (node (lf 13221798021) (lf 11879702695) (lf 51682885648406) (lf 9408965512754617893054)) (node (lf 1543675923) (lf 12685107355) (lf 14967038159) (lf 3227973)) (node (lf 118757524684948) (lf 680003) (lf 9076870067985174806694) (lf 1376419)) (node (lf 3154436103) (lf 7315497029) (lf 1007699) (lf 14228676692))) (node (node (lf 13356032135) (lf 3288702993) (lf 16711885015) (lf 3252619)) (node (lf 10182836929063844724740) (lf 106115557187765) (lf 14832836817) (lf 3277151)) (node (lf 14832607373) (lf 117111747289221) (lf 136355080093924) (lf 15436374118)) (node (lf 128104984289417) (lf 7449747535) (lf 1126035161941164210) (lf 117661971955796))) (node (node (lf 92919001325701) (lf 483379) (lf 4501428942933745877018) (lf 3195163)) (node (lf 14295408773) (lf 9298023808194401697964) (lf 59930162520101) (lf 10939924496)) (node (lf 122058542596238) (lf 127008023109831) (lf 7315693613) (lf 14362673238)) (node (lf 1925293) (lf 663569) (lf 13946297033705294348346) (lf 15301697636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10f22ffc56f0bfd 0x12b4314482586e2 0x6c417b82a0904f 0x6ac15041b181fa) (w 0x102421f482981fa 0x185c2df84249057 0xd442a8850a905b 0xc3c105482f8af6)) (q (w 0x1741fb430b8616 0x90412284c702fe 0x20ce1e880989063 0x9e441ac0db0521) (w 0x17a4268844c906f 0x14a42e282aa9073 0x196434681a29077 0x2aa41ec0070cae))) (q (q (w 0x444099483f84a2 0x173c2ea86349083 0x211603881369087 0x10fa423c5c10551) (w 0x175421848498b8e 0x9e4154484b8c46 0x213e3008622909b 0x1142428c409084d)) (q (w 0x215608f88538bd2 0x215e08c811d0035 0x113e22785cf08a9 0x1ee222ac6ef0d35) (w 0x188a34dc64d0ca6 0xc3410548598b96 0x13d4292485b8612 0x1804322862690bb)))) (q (q (q (w 0x218607d843090bf 0x189a431c6f70d8d 0xbbc42f48658c02 0x21a6204843c90cf) (w 0x1324435c64b09d5 0x180417c862690db 0xc4431c486f8c86 0x21ce2e1843c90e3)) (q (w 0x1ddc3db855d0f5d 0x21de261845090eb 0x189243cc4090851 0x2004105487b8c02) (w 0x21f60c881a5035a 0x219243fc1cb00c1 0x1bdc33f48818c86 0x220e2e8829a8cff))) (q (q (w 0xa4a442c26b0415 0xf54314488784f2 0x17842f287fa9113 0x1996332867c9117) (w 0x19f63d280fb0fd9 0xe8435486e30d99 0x17942f9488d83ee 0x2246142829a911f)) (q (w 0xcd2449c2ef0c4d 0xb2431348958622 0x1aaa44cc48b112f 0x10c2355c1f70cd2) (w 0xc440bf489b8826 0x227e17d8626913b 0x2152450c6050415 0x3d43ca485589aa))))) (q (q (q (q (w 0x12b421848a381e6 0x229e10d820a914b 0x1f563b587d50035 0x22a614f85dd0869) (w 0x79a455c6410be1 0x113a456c1910326 0x180c24448af8986 0x22ce2e384289163)) (q (w 0x17ca354c6a903ed 0x128444048b58bc2 0x22e626484ee916f 0x227a242c48509d5) (w 0x54c24448bb8952 0x132444e4153883a 0x22762e58626883b 0x47c3ab87c310ad))) (q (q (w 0x22f617a833690af 0x51245fc57b0c39 0xf3c2ca48c181e2 0x23162f185f49187) (w 0x1972463c6010c69 0x1c35288c98de6 0x146411385949197 0x89c0f548cd8a2a)) (q (w 0x82a467c5950442 0x1b22173c2e705f2 0x23261d080071192 0xaaa468c2d30c31) (w 0x9e414748d3837a 0x235e031839291ab 0x109246cc5bd0a0d 0x127424448db86a2)))) (q (q (q (w 0x54424448dd82a2 0x23862c5851691bf 0xa9a471c5c5054d 0x15441c848e584f2) (w 0xba417e820a91cf 0x5e4160831691d3 0x19a433348eb82fe 0x146411088c28ccf)) (q (w 0x19a60d6851703d6 0x1094461c5c30a09 0x2246075889091db 0x17c2477c5c30851) (w 0xb4c30d48f18bc6 0x23d61a887ae91e7 0x23c247bc345070d 0xfbc1c348f98a5e))) (q (q (w 0x23ee304820a870f 0x110a47ec2d30651 0x160c30c48ff8222 0xcd4178885a9203) (w 0xb841984903866e 0x241e0838136920b 0x185a484c3510855 0xb4c41b490b8af6)) (q (w 0x197c32e8006921b 0x185c2df84268cbb 0xa4c2e384268cbf 0x24460a7817a921f) (w 0x185a489c3510f31 0x7241054915877e 0x24662bd8798922f 0x221a48dc14f02cd)))))) (q (q (q (q (q (w 0x232c0fb491d81b6 0x246648c86169197 0x36c48fc5c10521 0x1dd4479c8f305a6) (w 0x1a940fb49218eee 0x248e2de85048d4b 0x82a364c6c90741 0xb94105492585be)) (q (w 0x24a63da892785ee 0x1094495c5bf0c35 0x239e1a888e6925b 0x24be30384cf11bd) (w 0x20a498c58f0a2d 0x98419349338066 0x24de111829a926b 0x5a249cc0db0525))) (q (q (w 0x53c163493b8116 0x24f60388700858f 0x1a49fc58d0a2d 0xa6a32bc6590cae) (w 0x4442204659819e 0x23ee2bb88fa9283 0x18da4a1c34b0849 0xc0415646378c02)) (q (w 0x251e13c82aa928b 0xaaa4a4c64f0eed 0x171c155494b8222 0x14624a7c441129b) (w 0x171c220495186c6 0x253e088894e92a7 0x17d24aac0d70271 0x17c47b495788b6)))) (q (q (q (w 0x256e0a6816492b3 0x2576047826d0179 0x2e24afc2610651 0x170430d4961811e) (w 0xd8c21b49638522 0x259e189863e92cb 0x5924b4c4690be9 0x33c09f496b82a2)) (q (w 0x25be063817892db 0x109a4b8c063072d 0x25d609f8973819e 0x177a4bbc41308a1) (w 0xe1a161c2c50586 0x1862162c3450896 0x4ea1c3c58305ae 0x218c36d444b80c6))) (q (q (w 0xafc17f48638742 0x259e3048966857f 0x5e24bcc1070881 0xbac492497b829a) (w 0x25f62bc861c924b 0x25fe17082f10415 0x25024c0c46b0bed 0x132431a49838812)) (q (w 0x1fec4c187ec930b 0x13a24c3c45f08ca 0x261c2fa49898986 0x261e297836b0bc6) (w 0x262e28c83cf0a2d 0x11024c6c46b0be9 0x263439d498f8812 0x14be29785e3130e))))) (q (q (q (q (w 0x13a24c3c34b086d 0x191c297499187ce 0x170c292452f91f2 0x144414c48f98882) (w 0x117c44745118c4a 0x175c10d8298911f 0xe5a4c9c2210c4a 0x28405d499587fe)) (q (w 0x266623285f2932f 0x178c2ab84f90a75 0x267604781689337 0x223a4cfc5a30415) (w 0x12fc22649a18ca6 0x106425c844c9347 0xcdc10d82a0934b 0x26a62648638934f))) (q (q (w 0x10a24d5c3ff0e05 0x6e414c49ad91ea 0xa824d7c1fd0506 0xfc42d549b18332) (w 0x26d611281689367 0xa724dbc5c30a51 0x26e607b81450066 0x18924ddc5bd0a49)) (q (w 0x130c27749bd8af2 0x12e424c84ea937f 0x270e2bd86189383 0xd444e2c57b0a15) (w 0xe3e1c7850a938f 0x27260a18031027d 0x272e2f185570be9 0xcd24e6c0f30541)))) (q (q (q (w 0x26f428549cf847e 0xa8414d81990bae 0x26de4db8440937b 0x189a4e8c3710885) (w 0x11644bb49d38952 0x27561a5850892ef 0x275e01880330541 0x73a4d8c0cf1361)) (q (w 0x11024ecc24700b6 0x90445349db86e2 0x277602a853a914f 0xa6c1508283114d) (w 0x3ec21949df866e 0x278e29f856293c3 0xe624f2c5db0531 0x176c14e49e787fe))) (q (q (w 0x27ae2f5853e93d3 0x1a4f6c3c909e1 0x130422746678cce 0xb24180833093df) (w 0x27ce1b8852a93e3 0xa724fac1b50539 0x13044294937926e 0x27de2cb863e90a7)) (q (w 0x14a24fcc3ff0b75 0x27f61b889fb89ea 0x263a4ffc85b0669 0x91447d4a0186e2) (w 0x281601a84329407 0x17e415483010c71 0xc4c31c4a078b82 0x1892504c8fb0416))))))) (q (q (q (q (q (q (w 0xa6c4ef85d70ae2 0x18f24efc2ef0662 0x201231dc63b0b96 0x8940dc463d86a2) (w 0xfd441f4a0b806e 0x20ce01c8832907f 0x282a4ecc19313b1 0x64c0e84a0b8322)) (q (w 0x16a62b985a883a3 0xe222d3c5730b4d 0xd0c1b24389868a 0xd9e1a1836686cb) (w 0x73a1b4c34306d1 0x64c0e941cf8326 0x16ae2b985aa83a7 0x16522c9c5710b25))) (q (q (w 0x15c42c845958ae2 0x6e60c881b88b23 0x6ea0dbc191036d 0x17944ab41bb8322) (w 0x229e0c888a692af 0x16224d9c5731365 0x62c0e245898ad2 0xd6e19d835a838b)) (q (w 0x67a1bec33d06f9 0x15ac2cf419f8312 0x13de2b684f68b3f 0x6820d1c1890345) (w 0x1d1c49441a18312 0x27f62a389fc9253 0x233a4c9c2f91325 0x81c4d748cf8ae2)))) (q (q (q (w 0x20c61218830935f 0x1a41ec1891079 0x196c00346638cc6 0x1e33080068cb7) (w 0x7da330c6a103ed 0x1a9c0fb46a18d46 0x1a8e36283a083ef 0xe82353c6c70741)) (q (w 0x1b341d046c58d96 0xe8636783a08d8f 0x13da365c6e909ed 0x1bec2ff44f78dce) (w 0x17fe37c85fe8d9b 0x198234ac6f50d29 0x1bd435146618dea 0x19d637b86748d47))) (q (q (w 0x196a347c6f70d1d 0x1bdc350465b8dee 0x1a9e37b86a68d43 0x1a62348c6f30d21) (w 0x1bcc35f46998de6 0x1b3e37786ec8d7f 0x7da003c6ef000d 0x1bbc36241f78dde)) (q (w 0x19c637186708d8b 0x1b0233cc6e30cf1 0x1b8c36b46c18dc6 0x1b8637186e08daf) (w 0x1b1a331c6e30cc5 0x1aec34146c78dc6 0x1a7e35d869e8d07 0x6a345c6bb0d15))))) (q (q (q (q (w 0xeac00d46bb8fa2 0xd1e1a3801a8757 0x6a1a1c3430035 0x1f3c00d46e38e96) (w 0xce619c801a8dcf 0x6a1a2c3450035 0xe9400d43498692 0xec61d8801a874b)) (q (w 0x6a374c77b0035 0x1efc00d46ed8f8e 0x1bce3d4801a8ddf 0x6a37ac7d90035) (w 0x1f0c00d46f78fba 0x1bee3e5801a8df3 0x6a394c7290035 0x1c2400d474b8f26))) (q (q (w 0x6600c83b28037 0xeca384c74f0765 0x541d9400f801e 0xece3b38708802b) (w 0x1b8a35dc7670d75 0x1d9437346e3830e 0xce63a683388dcf 0x1b2a1a4c1970691)) (q (w 0x63c27b46cb831e 0x1ba639f86e889ef 0x1bba376c75b0dd9 0x1d1c37946ef8ea6) (w 0x1bd63b786f48de7 0x1be237bc7730ded 0x1d7c37d46f98eae 0x1c2638f87288df7)))) (q (q (q (w 0x6a394c7430e95 0x1574334401b8dfe 0x1bfe2bc851a8cd3 0x9ec465474b8c3a) (w 0x643ea474f84fa 0x1dee40a800f002a 0x1e4e25d84c50029 0x164c3d4c22b0c4d)) (q (w 0x10dc1e785d50f7f 0x1f0e250884b0862 0xa723e3c2790521 0x1ba23e5c1ad050a) (w 0x27e23e7c0e901f2 0x1e6a3e8c2610af6 0xdcc32e47d986e2 0x1f7621f84430822))) (q (q (w 0xa72425c351100d 0x153c4034a0d8356 0x1efe3df8622941f 0x27e2508c4170685) (w 0x87450149f98aaa 0xcc431c8a038c76 0x17a426a8311066a 0x28561a584349427)) (q (w 0xa6250bc2770551 0x82c4d782830076 0xcdc19889930482 0x282c0b449af93be) (w 0x16f430b4a198542 0x102c4644a1b8a0e 0x89c2c948c9881a 0x1894313829907a6)))))) (q (q (q (q (q (w 0xa42113c5cb0ba2 0x8844504a1d9166 0x18e2450c62b0c4e 0xbbc4d74a1f8c02) (w 0x9bc134820a935f 0x2886084865c84df 0x16da511c283058d 0x2372512c5690ad6)) (q (w 0x237630184cd0832 0xa1420d81230199 0xd22066c0eb029a 0x285c14f4a278086) (w 0x28a6067812b142f 0x424515c2810551 0x28be0678428945b 0x28c62f484d5143d))) (q (q (w 0x164a519c5e9143d 0x28de3128a3587a6 0x189a51cc5c70551 0x7dc3594a3b8c0a) (w 0x26c0bf42dd85ba 0x13541888a32947b 0x1c33b4a3f8c8a 0x3bc08183388cef)) (q (w 0x290e1e986269483 0x1bca522c1030861 0x291e00780150032 0x1bda524c08b0179) (w 0x292e40e800f002a 0x16d2526c48b084d 0x49451e4a4f8af2 0x26c04780b2947b)))) (q (q (q (w 0x294e283880694a3 0x29562b4856b0b69 0x288252bc3e50b69 0x15ec2824a21821a) (w 0xd043e287d714b3 0x186440b4a5b8676 0xb6252ec5690ade 0x7dc35c46b18d62)) (q (w 0xd9a52fc2af060e 0x5a421a83d10072 0x134c2274a618202 0x29962fe861a94c7) (w 0x299e09181250fa9 0x29a619f833b0849 0xab2535c36b072d 0x1872536c2350466))) (q (q (w 0xd5c4764a6f8422 0xb345324a718b0a 0x29ce491861694cb 0x38a53ac585076e) (w 0x13429446778cee 0x29e627a850694ef 0x141253bc04b14ed 0xf042854a7b89ea)) (q (w 0x175c3134a7d877a 0xf042824a7f853e 0x2a0e27a8a769503 0x188a542c4130869) (w 0x84430c4a878af2 0x13fc2e44a898b0e 0x248c30c44ff8c1e 0x2a2e01f83429247))))) (q (q (q (q (w 0x2a262c388d91511 0x3c00c80150dd9 0x29be1098a6e951b 0x104c547c1010869) (w 0x2a2e0c88a8a9523 0x1412523c7b5148d 0xfda549c5690ada 0xeec4164a9586fe)) (q (w 0x276422b43b7876e 0x276616a88ca8777 0x6400780150df1 0x174c31f4a978fea) (w 0x2a6e20584249533 0xe5254ec3110c75 0xf341b34a9f86aa 0xe521e6c4310866))) (q (q (w 0x645254aa18696 0x116c2184a4b903a 0x13543ed4aa38826 0x2a9e320887a954b) (w 0x189c2bc848b11d9 0xa62554c601154e 0xa72555c1950322 0xdac22b4aad8bae)) (q (w 0xbb41504aaf820e 0x2ace1768aaa9563 0x73a55ac2d50651 0x2ade29d85350496) (w 0x231c55cc24f0b51 0x290c5534a339466 0x2a9e20d83469487 0x2ca55dc09102d1)))) (q (q (q (w 0x177414f4abd8136 0x1b0c1be4a0b9416 0xd3c2c28504957f 0x2b0e53487bc9583) (w 0xd9a562c4d50c7d 0xcec1c84ac7879e 0xdbc1c84ac9867a 0xc140e082a69597)) (q (w 0x2b3e0e182aa959b 0x1aa435286631442 0xf7c1ed852495a3 0x2b561b5839095a7) (w 0xbe05d802f0171 0xca256bc3c50ef5 0x17ec30d425b84b6 0x2b6e265844c95b3))) (q (q (w 0x14da56ec217033d 0x178429a852f8a5e 0x14b41f8838895bf 0xb1602e82c495c3) (w 0x2aa571c0f30535 0x2b960bd8179049a 0x22d2573c64d0be5 0x15ec2db4ae98c8e)) (q (w 0xc2c17589a695d7 0x128421b49a78c96 0x2bbe2bd892295db 0x21da578c3510729) (w 0x147243bc461023e 0x14c4ee4af38af2 0x2bd62358ae893bb 0x2bba45ac6491169)))))))) (q (q (q (q (q (q (q (w 0xb4c45f4aef85a6 0x2be632785f295ef 0x114c22883ef0711 0x1ba257dc5e50836) (w 0xdbc2924afd80f6 0x15343c14aff8b32 0x4fc02881449603 0x2c1608f813e9607)) (q (w 0x6e614e89370371 0x24de07280f10dd1 0x1452583c4091049 0x1ba2584c55709f2) (w 0x12b442f4b0b81d6 0x44421f4b0d85ea 0x178c2ab85f0961f 0x2c4e34886c89623))) (q (q (w 0x25fa58ac0870059 0xc44198863b048a 0xd442844b179206 0x2c6e22c889a9633) (w 0x10a258ec07113cd 0x230c2144b1f86a2 0x2c2e07e8b0a9643 0x2c8e16a8a6f0651)) (q (w 0x2c962388479084d 0x2c9e0c5818d054d 0x2ca619f833d1281 0x2cae3e2854f14b5) (w 0xcec19f80db0851 0x2cbe32984ea965b 0x2cc6217803d0861 0x2a2a599c07f1181)))) (q (q (q (w 0x10d4150829b050a 0xe4e1fc83929517 0x1f0259ac4290f79 0x31c19c4b379652) (w 0x2cee13c85c89673 0x2cf631d825102fd 0x2caa59cc0f91671 0x15541c84b3f8c1a)) (q (w 0x21825a0c33b067a 0x116459b486188ce 0x2d164a087c09687 0x21c63ed85e910e1) (w 0x13a45a0c3f91681 0x2d26054817e968f 0x21525a5c1ad0541 0x10c25a6c41308ba))) (q (q (w 0x2d3e23084131672 0x26425a8c3f909d1 0x18c1c94991897e 0x47c261813d09d2) (w 0x28bc230833b067a 0x2d3c3de833b067e 0xcfc19e84408727 0x33c46b813c969f)) (q (w 0x235e19d833d10f2 0x2ce421b80350279 0x13a41fc88d70f7a 0x4ec03f877891af) (w 0x119c3de8879019e 0xcf421e84b111ae 0x2d3c083833b067e 0xce21c9c3930f82))))) (q (q (q (q (w 0x14da1c9c393029a 0x131431d48d783aa 0x6400783389673 0x2d56251839296a7) (w 0x29a25abc1ab0ef1 0x2d543de8a698916 0xcc0a243938726 0x2d66031839496ab)) (q (w 0x29a653484a30f79 0x18aa5adc5eb08a5 0x144c21a4b5d85ea 0x2d865a5877896bf) (w 0xce25b1c2ef0541 0x32c14d4b5796ae 0x2d22065c2ef16ae 0x32c5b14b49898e))) (q (q (w 0x2cac1768b608197 0x132431d40cb8196 0x33c5208b349657 0x32e19d833f0196) (w 0xce2520c6910345 0x21c25abc0c701fe 0x17e43ed864b0982 0x1f041a0833f0b92)) (q (w 0x32c3c882791652 0xa82065c3930e4e 0x6d41b18a8502ba 0x14942d8832890e3) (w 0x2b241ca87c90262 0x146430985410ab2 0xcf413b85db0b92 0x27d41a0833b067e)))) (q (q (q (w 0x1c1a5b0c779036a 0xe541fc8071016a 0x155419d833d1592 0x5a400789270152) (w 0x2d8401a803906c2 0x10a424587cd0e9a 0xce443887bd1586 0x1f0419d833f029a)) (q (w 0x21c63d387271652 0x21c406380fd0671 0xd8c22c843290e3 0x104c5ab814d0672) (w 0x21c43c88b2d0f7a 0x2cfc3938b290f82 0x32c3eb839302a2 0x21c630088ba8197))) (q (q (w 0xcf459884591689 0x104c59b4ac9867e 0x2b2619c84a11592 0xbec25488810fb5) (w 0x1c9c3de8b2d0f22 0xe4e1c987271592 0x512065c14d0196 0xc544d44ac9806a)) (q (w 0x2cde32685e10c02 0x22ea59fc0710271 0x100427748bb8c9a 0x2d5e235813e968b) (w 0x2d862f2845b08a1 0x4ea4e9c64d13a5 0x178c2f74b638102 0xe4e0a6839296cb)))))) (q (q (q (q (q (w 0x14925b3c2d30649 0x2d3c3e04b698b2e 0x11ac32985f696d7 0x2dbe32385f696db) (w 0x1de25b8c4c90fb5 0x155c5b24b738ab6 0xfe424584e896cb 0x2dde24f843696eb)) (q (w 0x1de25bcc16d0c71 0x150452d4b7b8aba 0x191c2f085f109f6 0x191c2f085f096fb) (w 0x2df43e28b7b16ff 0x32c3e983930fb6 0x113402e84508197 0x1de42ae8a5a8727))) (q (q (w 0xe0422747c58a82 0x18d25bdc12514b7 0x1f6c320860116d2 0x1f242f28341067a) (w 0x15043e28b73154a 0x104c22d83928f8b 0x17942fa47c98bca 0x1f163e28b7388be)) (q (w 0x2df647083650a31 0x1c9a5c0c5e30be5 0x10f25c1c46b1652 0x1f6a5c2c33f067a) (w 0xcfc5174b878c8e 0x13aa5c4c7bd0676 0x2e0c5c38a6916e2 0x2ae431c4b838f82)))) (q (q (q (w 0x2e1e2f08ab98c6a 0xa423e2c7c51705 0xe0422b4b83819e 0x2e3607a88a49717) (w 0x4f25c7c41308ba 0x2e4619d833f145e 0x1de25c9c85b0659 0x20c405d4b9580f2)) (q (w 0x172c2ea83929063 0x2e664f6862a972f 0x2ec04782670415 0x1c4383809b016a) (w 0x2d042aa839500c6 0x1f343a6833d0ef2 0x2e760a78b9b8676 0x2dae083812116d5))) (q (q (w 0x4f45c880f50f79 0x2e743938b6b172a 0x33c5b5813a9723 0x119c3de833b10f2) (w 0x1c9c5c884610f82 0x32c3e287d3173a 0x32c5ce8727172a 0x4ea065c7c50fa6)) (q (w 0x121c2424b6b823a 0x121e1768b4a890b 0x5ea5c8c2ed02c9 0xc9409b8301020e) (w 0x22c383818100e2 0x2a940668b9b0672 0x5940b182c905ca 0x1c1e0658b290f82))))) (q (q (q (q (w 0x1c1c06781011669 0x2cb43c8833b067e 0x1c1e5348b430f7a 0x1e42534c4c909d9) (w 0x2cb424580cf1722 0xcec19f8ac30852 0x1e9c0658b430f7a 0x41c22547078e0e)) (q (w 0x10a45a78395019e 0x1f0419d833f067a 0x1c9c23387bd08c2 0x6b414e444b8e0e) (w 0x1c9e06788788e0f 0x2d4a225c5550895 0x296a552c7cd002a 0x8b42ca4a5b8242))) (q (q (w 0x2cb627c85189653 0x2cd619d833d0729 0x1f0425c84bf1549 0x2d0427484b1087a) (w 0x13a2552c33f067a 0x58c55283cb16e2 0x2e240658ac30916 0x2dc45a340cb8896)) (q (w 0x32e06584a30896 0x112e25d86070911 0x2a961f483eb0c75 0xf2421785d50c45) (w 0x129c2744ac3878a 0x240616a89009683 0x2d0e13083ff0b71 0xe4a5a3c22b0b29)))) (q (q (q (w 0x12642444b538832 0x2e262ad85f496e3 0x32e06587c50fa5 0x14723e2c2d3051d) (w 0x47c09e4b958332 0x2e761c4844c9737 0x11425cfc1070555 0xc041914ba18832)) (q (w 0x2e961fc84ec9747 0x17ca5d3c6410be5 0x122c5434ba988d2 0x12842174a878a0a) (w 0x2eb6321884e9757 0x3ec14e4baf8942 0x2ece24586289763 0x2ed60d680e70539))) (q (q (w 0x6da5dbc4c10c69 0x15342924225844a 0x2eee09883949773 0xaaa5dec42d0a31) (w 0x643774bbf9092 0x2f063f38015001e 0x1bba511c3131445 0x2a9a5e1c0e701ee)) (q (w 0x17ac2278451070a 0xe1404d887e954f 0x129c048816290ff 0xc0c05f88ca978b) (w 0x232e1538acd0556 0x2f1e0d682830531 0x14d2442c2651109 0x17ac47b4bc98bce))))))) (q (q (q (q (q (q (w 0xe825e5c5370a72 0x17ba5e6c3c108e2 0xfc0db4bcf88ca 0x185c1de8390836f) (w 0xa725e8c58107fa 0x152c57f4bd38202 0x2f563258a1295ff 0x2f5e06a80dd0ccd)) (q (w 0x3c00a80190e11 0x3144b74bd98e6a 0x2f6e32189a892df 0xaa25eec5d50b9e) (w 0x82a5efc1111092 0x188c1158be1857a 0x199c5e64be38c4e 0x186c1488619004e))) (q (q (w 0x1d3c1484bcd851e 0x17a420c8ada8e9f 0x2f9608e813c95b7 0x7925f3c4230f8d) (w 0x69e03e81a704da 0x1a925f4c58f0a35 0x85c30e4a419482 0x9441fa85a897d7)) (q (w 0xb5c5f5828e97db 0xaac027844097d7 0x6343e24bef822a 0x10242e44bf18312) (w 0x2fc65f8874097e7 0xaaa044c3c30111 0x41c1e1c18d0316 0x25f64be851c97eb)))) (q (q (q (w 0x63c0c583710a51 0x278623489e097ef 0x2c62506c1031419 0x286a58cc18f0312) (w 0x12c421f4bf98af6 0x10245d9842497f7 0x1dc41808a309767 0x177414e4a31964e)) (q (w 0x2ffe321877097fb 0x28c415581110ea9 0xd92518c18d0316 0x1dc43f4c01801e) (w 0x300e08883c290ff 0xd4602c3cf06c9 0x30262ea8456980f 0x30361b58c0b8c7e))) (q (q (w 0x1dc4607c45f15d1 0x304e2f087709823 0x30562358ae90ee1 0x305460bc94b0e39) (w 0x30443aa818d0316 0x63c0c68bf29823 0x156c5fb875c97e7 0x2ec260ac5410e7a)) (q (w 0x1c7260cc9690ba2 0x1e43714c039806 0x1cf40a6813b00fe 0x41c18084c902f6) (w 0x62c1558b270ee2 0x1b8e60180f3031a 0x149c29485971819 0x1da40c7818b0a92))))) (q (q (q (q (w 0x14a626a85e91822 0x146428b83cf1801 0x2c643ac8559035a 0xdfc600c7510aaa) (w 0x181c228845708b2 0x1da43b185d30baa 0xd92601c5e91822 0x145c1e7820b034e)) (q (w 0x1d640d685190586 0x1d4441f85551632 0x14b4299817f02f6 0x115c22c8531070a) (w 0x1da43b1818708a2 0x106460041879822 0x1da43b185d90826 0x168c0c385a11822))) (q (q (w 0x13542f48c030c7e 0x1d5439e85290eba 0x41c59383010dc6 0x1dc40c6818b0556) (w 0x47c4e48aa6830f 0x101c0838456834f 0x114616f8bc68587 0x14a629b83f111ed)) (q (w 0xf0c0838467027d 0x10c21e1c75101ea 0x61c5f8452d8946 0x62c1e18c168a63) (w 0x19242f8418b831a 0x304c29887450ee2 0x192c31c43c3982a 0x1b141b6843d0962)))) (q (q (q (w 0x10942f386b9069a 0x184c3b883070eba 0x17e42fd8bf70e8a 0x15545f98531051e) (w 0xf0c3b48b270602 0x7cc0f78189031a 0x61c3a087610e92 0x164a0c5c18b0812)) (q (w 0xa3a0f7c3d5045a 0x1d040c4818d112e 0x1db42548bff030e 0x6342e485f90316) (w 0xa4a0c7c409031e 0x61c3a08189031a 0xf0e06d842683e7 0x23fa35cc4ad0c4d))) (q (q (w 0xb2435c46e386e2 0x1cf606789868d73 0xa3a3a4c4c909d5 0x6243b886010d72) (w 0x63c3a8818b0eda 0x63e0c681870e82 0x63a35cc267132d 0x62e0c5876d17fe)) (q (w 0x1d120c7c3e909e1 0x5123a8c76d0a62 0xdac4b8475980fe 0x25b40f9475d827a) (w 0xfc1b241f397ea 0x62c23087548ec3 0x28c438e418b83e6 0x12945cc418b8316)))))) (q (q (q (q (q (w 0x104c22c88a483e7 0x14c40c5876c8e3b 0x2c9c4f8828e8317 0x61c3a08189031a) (w 0x226a0c3c18b0e8a 0x192c3a841898946 0x61e3b881870c86 0x1b2a0c5c34109ed)) (q (w 0xf54594418d8682 0x13de2098b608683 0x2e9a298c0fb1785 0x15144fd46cb8bc2) (w 0x1d162a28a828e83 0x21fa3a8c3c71585 0x15443e84755824a 0x1da62a28a788ec7))) (q (q (w 0x290a3b6c01115f5 0x17a451947718c02 0x21fe2a78a58907f 0x2ad244bc20f1511) (w 0x1904554489b84ba 0x14e42e6853c91ff 0x14f61428bb48a73 0x29c23b8c6410ee1)) (q (w 0xee453a496d891e 0xede24783b6930f 0x18ac53f85d516bd 0x40417d84ad0c4e) (w 0x10d401f8ac693f7 0x227c53f862b0baa 0x227e256810105f6 0xa4a0f7c1ef02d1)))) (q (q (q (w 0x102446d4a31833a 0x290e32188c69467 0x260a538c1111055 0x42c2204a7586e2) (w 0x29fe1b88a798822 0x149a541c46d09d5 0x238e11b823511c6 0x13d4544c3710a49)) (q (w 0x28562038a149553 0x2a3255ac1110269 0x170c2134a8d9002 0x48408d86f69587) (w 0x1a9c36d84b495f7 0x2c663ed881b0d4f 0xd3c2bec57d0a09 0x115a594c5c3164f))) (q (q (w 0x2d862f48b5f8832 0x2e6608982810555 0x245624789150849 0x109430d802913b1) (w 0x167a4ecc187084e 0x19cc06f4ba78476 0xe5a5dac1870cae 0xdb44348bc387ba)) (q (w 0x46c073813e90d3 0x2fce233814497e3 0x18b6318862d0bbd 0x18fa318c8bf1005) (w 0x23644e148bf8b46 0x15cc4cf48d98af6 0x6a4cfc5e70a7e 0x1c5400a800f0032))))) (q (q (q (q (w 0x63e0c784ea97eb 0x2ed25fbc641118d 0x2ffe0888113022a 0x109c21583531191) (w 0x30060c386150b02 0x115a601c4a90c51 0x16e2606c5e90982 0x2eaa608c2330476)) (q (w 0xc444d44c1388b2 0x305e16a861a982b 0x2f8212dc18104b5 0x58c0b2824d0452) (w 0x45a114c17b02f2 0x93615482a70096 0x2f8602d805f089d 0x306e0288055089d))) (q (q (w 0x3a41ac27b1069 0x195a60ec4030802 0x61c0034657830e 0x196e0c3865a800f) (w 0x199a464c1871191 0x61c32e4667830e 0x198e0c386628cbb 0x1aaa354c1870d51)) (q (w 0x61c35246ab830e 0x19860c386608d4b 0x7da350c1870d41 0x61c3ee41f7830e) (w 0x22360c3888c8fbb 0x19da16ec18705b9 0x61c52f4677830e 0x28860c38a2094bf)))) (q (q (q (w 0x232a568c18715a1 0x61c3a748cb830e 0x2f360c38bcc8e9f 0x29025ebc18717ad) (w 0x3b43744187830e 0x156c2ae87fc9483 0x22341a78504983f 0x39407887d49843)) (q (w 0x198c34e81c49847 0x309e33186a8984b 0x782614c68d0345 0x17845fb4c2b8102) (w 0x30b622f8ae697ef 0x30be2f085e31021 0xe42618c6670741 0xa143844c3386da))) (q (q (w 0x1cba61ac29913ae 0x176c2bc857b0a36 0x7a401981e2986f 0x8b411581688067) (w 0x245e0c98916845b 0x30e60908c1b0279 0x30ee35186d10921 0x2a9c61ec389089d)) (q (w 0xa44013883c987f 0x2f5c0c64c41851e 0xa3a621c37106e6 0x2fc5da4c458336) (w 0xf4c1e484e8988f 0x31261a68c3087a7 0x9e4625c1110551 0x14543b08516989b))))))))) (q (q (q (q (q (q (q (q (w 0x1d862ba85710752 0x18aa35ec6610d79 0x9dc6254c4f8952 0x76c46b4c4b8532) (w 0x14d246bc5750ae6 0x1e1a628c53700be 0x3cc09d4c5383ae 0x315e47b853e98ab)) (q (w 0x4d262cc3111039 0x15cc5954c5b81b6 0x317e2c1888c98bb 0x316662c864b18b9) (w 0x209c40c4c5d903a 0x318e01e836498c3 0x15c41d482a10a36 0x2bac40c4c658aea))) (q (q (w 0xaac2e3894095d7 0x145c0db851498cf 0x31a62aa8814836f 0x1f9a635c1d50a2d) (w 0x1f1a636c107131e 0x44c21f4c6f819e 0x39c07b86ba98e3 0x31d602d81ce98e7)) (q (w 0x31de02e805911d5 0xee423883dd1861 0x10f42208391017e 0x10241a88429084a) (w 0x13b263cc7cd0ace 0x15dc3114c7b8946 0x21f428b4c7d8ae2 0x15c410482051002)))) (q (q (q (w 0x3ac35d4c7f8aea 0xc8c16482a101fa 0x15dc2f3863f0602 0x31743da82550ae6) (w 0x20743c381d50396 0x44451c894083ab 0x179c63b8bca9903 0x15cc0ea85370a72)) (q (w 0x31742ba83af040a 0xb4c601881883ab 0x15dc19182c91797 0x1ed412a857118ef) (w 0x179c31f4c8398ba 0x15cc2bb8301103a 0x754641879e990b 0x1c9c3fa41d5990a))) (q (q (w 0x13a439a84610276 0x239c1ca83f9025e 0x12a441387e706a2 0xb4c1548819020e) (w 0xb242b8857704f2 0xe1464087f48e4f 0x3ac07983450e6a 0xa841b587671052)) (q (w 0x14fc1b587270f3e 0x15042ba857311ae 0x200419381d703be 0x75419182c90ab2) (w 0x1ed464282550f0e 0x2f2c3cf472798ba 0x1c9c0ed85d10532 0x15dc0ea83230592))))) (q (q (q (q (w 0x32143c382550ae2 0x23da0eacc5d0f6a 0x104c609472788be 0x1cd407a8b6291af) (w 0x110c20487e70222 0x8140ff8275087a 0xdac258878718ba 0xe143fa81d5058a)) (q (w 0x75426a881c858b 0x7561d782c511ee 0x1d9c0ff899f1039 0x2072162c5750412) (w 0x15cc16281d71792 0x7560ea87870aea 0x4ca162c2c915c5 0xb1439a81110cb2))) (q (q (w 0x31743da82c9063a 0xaac29189408cb3 0x270c2db85c10b7e 0x18ec32188190af6) (w 0x9542b981110992 0x202a5e5c1d51016 0x275421a4c1393b6 0x47408c86ba93ab)) (q (w 0x3ec50681d90276 0x28043f34a0d9762 0xc045e58735141a 0x19640ea880b0a8a) (w 0x17a43fa85d118fe 0xa944fe4a0d903a 0x20742f487f5141a 0x28360ea880b18fe)))) (q (q (q (w 0xab42918c0315d5 0xb1439a8c810222 0x151450683230592 0x9542b8857718fe) (w 0x1fd42e881d51016 0x31743da881d0bd2 0xb241698c60941b 0x12d2575c5710aee)) (q (w 0x10fc2e4837708f6 0x70c32e84110882 0x1a9427a87cd0556 0x2f2e2b386a10db6) (w 0x2f2c08a82a51195 0xa44181819b033a 0x1f342b38323051e 0x202c13c8acd04aa))) (q (q (w 0x2f2e62e87b503aa 0x109401480d50cb9 0x10242458bef10a2 0x1a9440c87e70c52) (w 0xb4416982cb15d6 0x159c2bb8bcb0592 0x9e456687cd0ae2 0x31743da81d51016)) (q (w 0x20645d987e69797 0xa3c16482d315d6 0x145c28a81990696 0x1e7c13c8bcb1002) (w 0x20742f487f5141a 0x1ed42ba85710aee 0x2bfc3514a0d98ba 0x2ece182888c95d7)))))) (q (q (q (q (q (w 0x2b162b985771589 0x18fa5e5c301103a 0xc0440e8c618992 0x2072641c5730aee) (w 0x320c63b4c878c86 0x31743da82550ae2 0x15dc6304c77941a 0x9545d18a0d0ae6)) (q (w 0x2e8e40e8c5d0f6a 0x3202630c30118c1 0xb1432c873506e2 0x79a162c1d51016) (w 0x44439a813b052e 0xb1413b82a9020e 0x31dc3cf87f51746 0x1e455a8734852f))) (q (q (w 0x275c15086bb019e 0xa5a0ecc06303b2 0xb1414281d91906 0x28343fa8ba30592) (w 0x141a0eccc770f3e 0x141a14bc2150432 0x21fc2bd8355033e 0x159c352869105ba)) (q (w 0x15ec2db859b052e 0x13545218819059a 0x31743da82550ae6 0x754405854509ea) (w 0x2f2c19182c5903a 0x283462e87b504aa 0x76463b879f18fe 0x2f2c2f4881c83b3)))) (q (q (q (w 0x1ed412a83230cb3 0x17a45db49d798ba 0x22aa506c5730aee 0xb4c19148ab8bc2) (w 0x15dc32389849747 0x20544c2c5e10ae6 0xa720ecc81d03b2 0x4544db4bb781e6)) (q (w 0x7643c349b786f6 0x2f2e34886a483b3 0x31de2fd848d0c2d 0xb242e88c610645) (w 0xf46328c61853a 0x9542b9857706c6 0x15c428d8c5d0f6a 0x31841504c658aea))) (q (q (w 0x1ed412a85730aee 0x31941b2810118ba 0x15d42b883a90a36 0xdc45dd87c698c3) (w 0x17a428d87f50696 0x15cc2bb84c90c7e 0x75440585750ae2 0x4ec2338c6c9777)) (q (w 0xdc46378c65828a 0x2eec39a89d70fea 0xb4c19483230602 0x76c2af8c610f3e) (w 0x190c139881903be 0x95410281ff0c8e 0x7544058c5d0f6a 0x188a0efc1d90a82))))) (q (q (q (q (w 0x275e2b885770952 0x2eee2b983011655 0xa840798c4b0e69 0xc8c16482d30f3e) (w 0x31743da8bbb04aa 0x1fd40ec878703b6 0x18920ecc1df141a 0x15c42bb83230592)) (q (w 0x31743da8bbb04aa 0x7660ec881903be 0x20720efc11f089d 0x174414c41d983b2) (w 0x2f865f081d29897 0x75410284c108b2 0x75c6354c6183b2 0x27f440081d118d7))) (q (q (w 0x6f42ba8571040a 0x7460ea880b03b2 0x7642ba857118d5 0x31840e887f498d7) (w 0x1aac37841d1903a 0x31b602f838898c3 0x320e23083710fe9 0x31ae4008c6b0f0d)) (q (w 0xdc43fa84c117c1 0x31ac3a08c8317c3 0x202c0ec81bd040a 0x31fa635c81d03aa) (w 0xc8c169879f058a 0xc0440c827303ae 0x17a45068ac50c86 0x76412a81ff08da)))) (q (q (q (w 0x20740e885ed040a 0xb1662e87b518d6 0x6f41028be10e81 0x20740ea880b03b2) (w 0x7443b042c5858a 0x76462982c51002 0xb160cc828e83a3 0x22323a0cc7f0f0d)) (q (w 0x29d43f347618b36 0x1fd423584650e6a 0x754405888f0bee 0x7640eb81d1102a) (w 0x754323881c83ab 0x7463c381d1102a 0x21e20eac0db163d 0x76606d81d786a2))) (q (q (w 0x17d23a0c9c30e81 0x13d452c488f88ca 0x314e1a8850497c3 0x287262ec4f50af6) (w 0x3d421b4c6b81b6 0x26164c2881c9913 0x258a645c0f5027d 0x1641c44c8d81b6)) (q (w 0x32461808c4c991f 0x1a92649c06f1441 0xb241484c959442 0x142456e8504992f) (w 0x326613d828e95bb 0x326e06d83511439 0x3276261845909d1 0x32723a2c7450cc5))))))) (q (q (q (q (q (q (w 0x123454d4c9f8946 0x300a651c3511943 0x300e2b8857705f6 0x17a45624ca58f3e) (w 0x17ec2388616958b 0x42c0878666994f 0x17f416786188217 0x20743218bba821f)) (q (w 0x2eec5ef87349777 0x31f62508c7c9777 0xcba5ddcbbb1031 0x190c506432f85ea) (w 0x2eec654c7f5103a 0x27444054bbb9032 0x6f41b5881d133e 0x7fc0888bbf0886))) (q (q (w 0x1cd42ba82090ece 0x2efc32c87f4977f 0x20042ac87409957 0x1e1c41b89c30f3e) (w 0x33c49d47418e6a 0x170c3aa84290d76 0x185c43f87150916 0x1e1c2bd83510ec6)) (q (w 0x31fa3aac985102a 0x3343aa88010ab2 0x1d0416482d30f3e 0xd4443f47418f0e) (w 0x14dc2ac88010eab 0x17042de82a7037a 0x20542ba85730e82 0x177a3a0c787130a)))) (q (q (q (w 0x25dc08382a904ee 0x24ee2ba85770826 0xd40b1816f0165 0x146c1b28039007a) (w 0x122c400887d0e2a 0x186c4e1879f0302 0x8241028837064a 0x7442ba85710752)) (q (w 0x32b63f387350f0e 0xe24270816d13dd 0xf4004816902c2 0xebc1d483650072) (w 0x1d520b6cac5141a 0x21f428d43af89ea 0x5b41d787559002 0x32b416482d30f3e))) (q (q (w 0x202c3c385750ae2 0x130449d87e70e82 0x2b143da8985102a 0x814506864b0412) (w 0x974191416d8bd2 0x146a656c2d5158b 0x2474400879f035a 0x10a41a5802b06b2)) (q (w 0x17f45668ad101b2 0x15c42b385c10b7e 0x1cd43c387cd0aea 0x202c656816d82da) (w 0x1ed449d87e70e82 0x283426085e90c96 0x1fd45dd8a2d103a 0x2eee6558735177e))))) (q (q (q (q (w 0x31a25dfc34b10f1 0x36c6524c69930a 0x1b1436a8492994b 0x2ad41c688788dab) (w 0x44440c8ca5131e 0x321c63e4ca58e6a 0x32a440c8ca50fce 0x95c4464c879032)) (q (w 0x1240238c66994b 0x159c3534c678222 0xd2c3aa4ca98f9a 0x11c46538a9b0af6) (w 0x15d42b88209040a 0x1d566438bbb0f0e 0x245432d85c117dd 0x1f3425a8ca90db6))) (q (q (w 0x10244a083e1190e 0x1cd406c80d31776 0xadc0a54cab8eaa 0x28b414080c3056f) (w 0x8c1d086830cce 0x214455a848f18ce 0x25041f08cab10f2 0x2eec3e685670222)) (q (w 0x1fd464387550812 0x23623aac79f0e6a 0x1a8434b4cab8332 0x320418f85b8995f) (w 0x32c61ee83e107ca 0x1874659c3b90b75 0x32d62c0831d063e 0xb2418e887d142d)))) (q (q (q (w 0x11c4653861b0af6 0x1e1c10482050bf6 0x32ca102cc871776 0x211c30c86170642) (w 0x8146548581196a 0x4445dd8cb10202 0xcd2102c735190e 0x285e188887d8c96)) (q (w 0x1ed440e864b1539 0x2eec2588573040a 0x31fc2ac8c12840b 0x11e4653857b1002) (w 0x11e66438bbb0f0e 0x202c1f083e511f1 0x2a762588c851952 0x196a609ca2d0ced))) (q (q (w 0xe6c25a86db14fe 0x304c6428a9d1016 0x4dc00f8c6708f2 0x12c43e681110266) (w 0x1f9c10287351776 0x8163fa87550f3e 0x2a740e185fb1799 0x321465a80d11016)) (q (w 0x313465887c70556 0x159c16982790222 0x1fd45dd84b10f9a 0x11e61028c870e6a) (w 0x160430b83b90b69 0x2a76325863a8eab 0x1ed46268301103a 0x2eec258857308f2)))))) (q (q (q (q (q (w 0x11e610287350fea 0x1ed416982c503c1 0x6f4031863b0c96 0xaac09b8301103a) (w 0x11e413c8111189a 0x7442b987f5040a 0x2eec25887870e6a 0x1d043f34205990e)) (q (w 0x2eec25885eb1276 0x1f9a162c659190e 0x20742f4893b02da 0x32b451682c51016) (w 0x2eec25887350cb2 0xe420b6c205190e 0x192c50642c587c2 0x8140b687b5103a))) (q (q (w 0x8161ee82c482db 0x5b2162ccaf0389 0x5b64c288150aaa 0x5b223cc4091229) (w 0x306c35d465981e6 0x1cd60b681431392 0x1d0632884a916b9 0x2f9240ac0ff12c9)) (q (w 0xe441986bb00ea 0x10dc0b28169029a 0x5b40ff84a301ea 0x50c03c8c729067) (w 0x200249dc16d027e 0x1c5435d853d0ec6 0x5b403c808100fe 0x267c0de82ac8d77)))) (q (q (q (w 0x20ac40584b1190a 0x3194083836b1906 0x19643c386bb0276 0x119c3f38c031032) (w 0x15d4104876703fe 0x1c563da881d02da 0x276c3c381071275 0x132452185e71016)) (q (w 0x190c63e87e70812 0x1aec0a247678ae6 0x1d9c40c86590f0e 0x1ed440e816d0e2a) (w 0x196640e81d1142e 0x60a35dc64313ad 0xc04191832504c2 0x4a42b985770c7e))) (q (q (w 0x5a22b9c4c902da 0x2fac1b2848b0072 0x31e44008c410a36 0x15cc2f3880b1906) (w 0x3740cc865d0d12 0x2fbc14780cf01aa 0xbfc16982790f8e 0x7fc3da86bb1032)) (q (w 0x15d42b883a90412 0x19643cf881d0f9a 0x5b423387e70812 0x1d221d4c81d18b2) (w 0x16ea2b8c6430952 0x85c5f5820f16ea 0x1a942fe89c28aeb 0x1f342b385751882))))) (q (q (q (q (w 0x179c4058acd051e 0x2fbc32e86890ae6 0x9c3e6840901aa 0x9e426487c7051e) (w 0x1ed42b8881905a6 0x207432c83a90f3e 0x159c41987e68acf 0x8240ff857105fe)) (q (w 0x285c1d48659103a 0x1cd20e8c81d03a2 0x118408f88550836 0x7443fa84c102da) (w 0x22320b6cc69103a 0x45432e41d18606 0x82618186a483ff 0x149a1d4c1c3136d))) (q (q (w 0x19ea2b3c239047a 0xd92126c24d000e 0x18c5504573806a 0x15de10c85ba8aeb) (w 0x24242e1828d0a11 0x37432e465991b6 0xf941ee85b88cf7 0x3f407586ec8d77)) (q (w 0x1cd60c089348e2b 0x1a9a3b3c04d188d 0x190c50f4787994e 0x199c1bd84408f3f) (w 0xe7c24947b58216 0x1f9e2468ad88f9b 0x1fd617d84a91431 0xdb4400cca30741)))) (q (q (q (w 0x1e143bc8409087a 0x1e143bc88009017 0x25b4405843b1786 0x4b408587f50f16) (w 0x3643bc80cf09f6 0x199c400410b83ae 0x1fd43c5896d06e6 0x42c415844107c2)) (q (w 0x36406784fb0812 0x75c3c2877901a6 0xc1e35b83068217 0x194435bc4a91505) (w 0x202e2fe86189003 0x4d240cc5ff0b91 0x10a40888441071a 0x53c0bb481d8812))) (q (q (w 0x1e2c11889d882ef 0x9fc14d82fb124e 0xe8423d85c904ee 0xdcc33186670316) (w 0x1e143bc840906e2 0x5b43bb83e10e7e 0x1024220882b069a 0x215613085ba9067)) (q (w 0x33c08584231065 0x44440e80d301b2 0xe841b986669067 0x11041f087850ef2) (w 0x10041fb490988e2 0x82c2cb80a5002a 0x53c04c85b50dd2 0x5940b48151029a)))))))) (q (q (q (q (q (q (q (w 0xbec15081b50366 0x123c1dc83c10f16 0x10942458909076a 0x42c3c0873f1066) (w 0x207406980d9019e 0x11041b5882b0962 0x20ce0b684090222 0x129c484caa50809)) (q (w 0x192c05684eb09de 0x1a1c3c681850622 0xdcc23681370cb6 0x10e420f85ed071a) (w 0x34c06c87790252 0x20ac20484410962 0x207441983190222 0x5340da86e8926b))) (q (q (w 0x10c5f78277053e 0x11c45c883a10cce 0x1de449a84250916 0xf8406980d90f0a) (w 0x44441584090882 0x1e0440e80cf05da 0x2a0a085c8330216 0x122c247878b0ca2)) (q (w 0x17b40858935084a 0x4a42048439083e 0x20cc088882b0962 0xb6c0fb86b28217) (w 0xb440cd829485b7 0x20ce06d881c8d67 0x21c2085c10b0eea 0x1cec39c88718c86)))) (q (q (q (w 0xb3440549358e46 0xd4c1b68c309277 0xbbc328833692cb 0x26161fc839892db) (w 0x26de2b7856d0b91 0xf8e1ed83e30b69 0x1a8a4ebc09b00c1 0xef424986d106da)) (q (w 0xdc4363818a8927 0x124c30985c906da 0x12343644493877a 0xb3c64c4a0d891e) (w 0x1f361cd87cc942f 0xad623a82b50d99 0x185a310c6210a35 0x192c5344b5d8b82))) (q (q (w 0x10f4014876694d3 0x32c204882b084a 0x2dd602283968ecf 0x2e461a6837312c9) (w 0x2eee36a83c11965 0x146c112c0370449 0x1aec2388bba9787 0x190c32887ba9777)) (q (w 0x304e08980c29807 0x1b3262cc1130881 0x14ac0c685c90572 0x172215cc27911ca) (w 0x290a366cc4308f6 0x28aa632c5e70b46 0x7c1cc4a2b8226 0x5b44d3833098d3))))) (q (q (q (q (w 0xc2e0b6830a98e7 0x216a105c16d0415 0x5b4481485b82da 0x19a60b686689207) (w 0x249a474c16d11d1 0x5b4466492782da 0x24960b68924919b 0x229a4bfc16d12fd)) (q (w 0x5b44ff48a782da 0xb9e0b682e693ff 0x3a504c16d1411 0x5b44d7400f82da) (w 0x22860b688a0935f 0x52137c16d04dd 0x5b400c401582da 0x1e4e0b687928033))) (q (q (w 0x2c5a4d3c16d134d 0x5b45f14b1782da 0x22160b6888497c7 0x8a260ec16d1839) (w 0x5b45c9422982da 0x5b60b689169727 0x1bd248bc0cb1769 0x31f609f8c798232)) (q (w 0x31cc19a82451249 0x2c5a639c63b0c96 0x3c3944c7f8c96 0x321618286a89907) (w 0xcc2358c6610d61 0x8b42c94c8785da 0x32660b4862907aa 0x1b7a651c0190de9)))) (q (q (q (w 0x12d4182830303ee 0xbec3008c9883ef 0x6400a86fa9933 0x3cc64c4ca9801e) (w 0x42e08587209963 0x321e3258311190d 0xcd419882df1109 0x1ee216fc3110c96)) (q (w 0x12645ec4cb3990e 0x1e941e1873a996b 0x269c3258c728787 0x2142639c73f134f) (w 0x9e45f74cb7819e 0x1a9c1ee8a569973 0x32ee2bd8ca714af 0x31ca65eccb917ad))) (q (q (w 0xc2a639c40912e6 0xbae19a833705d6 0x9ac492830b0661 0x192c55982eb04ca) (w 0x121c40342eb8216 0x42c51982eb019e 0xefc62f42eb90a2 0x186c30e82310bfa)) (q (w 0x2c5a243c2c912fe 0x10241e1864b0e3e 0x320a492c2eb0962 0x330600c8cbf802a) (w 0x121e16487e7090d 0xcc419b826b0615 0x25041f084871987 0x1e8c3a1864b084a)))))) (q (q (q (q (q (w 0x42c49280db0f22 0x214420482eb0786 0x121e2588c7285d7 0x14aa033c067072d) (w 0xe2c2e4818b0382 0x9542dc85b70c22 0x198c31d83330b2e 0xb3c35483110592)) (q (w 0x32e45f586631882 0x1dd406a864b04f2 0x109c2128029090e 0x12c4204878d0f16) (w 0xa72243c0cb1466 0x269c492c1950322 0x31024d3c4b1019e 0x95435d4c7397d6))) (q (q (w 0x192c06586a7112a 0x24b430d834d08f6 0x1d0c3258cc30592 0x12c463f4cc58f46) (w 0x331e188833098ff 0x2fac6208cc98592 0x1bd432582791972 0x31fc00b800d0026)) (q (w 0x10244d38cc501aa 0x269e24380cb1466 0x2d2c4f482c90e95 0x704408474b835a) (w 0xb3c0f186a50ab2 0x239432e8c41037a 0x8340d482791972 0x32c1968b930602)))) (q (q (q (w 0xcc25c9c773100e 0x264599885b09c2 0x53c0b28161094e 0x2e4c138826b110a) (w 0x2dd42204b938ee6 0x1a9c5c8865d07ba 0x11ec2fe85830d4a 0x25fc30d861d0462)) (q (w 0x1e9406a8b930592 0xd2c014834d0e96 0x208c4038773084a 0x28cc20480cf134e) (w 0x214417584870196 0x7042cd852a85d7 0x295a243cc430316 0x121c2e4847b0c22))) (q (q (w 0x198c62082cf0d4a 0x9e465c8beb0cba 0x35401487a7069a 0x10941a5874b0f1e) (w 0x1ee43d780cf0812 0xbae51982eb0eee 0x18461cd839d0969 0x277a175c2eb10a1)) (q (w 0x107c400474b9566 0x216c442832c9003 0x3c00c86e8934f 0xc2c442833493bf) (w 0x191417a8cc68617 0x221252bc2eb0c8b 0x22f419881650582 0x1dcc06782f50952))))) (q (q (q (q (w 0x181451b48bd9806 0x264c44288a108a2 0x1146177896d04ca 0x295c3c688bd084d) (w 0x82a51bc2eb0812 0x69451a4a57862a 0x2d2c150887b0c4e 0x41c5004a358c02)) (q (w 0x291c1e4862296eb 0xc545ee8aa5125e 0x13b443288e90c02 0x1eec3a384b10952) (w 0xbae51b82eb1806 0x29b251bc4091979 0x28ac193865d022a 0x2c8c3544b93860a))) (q (q (w 0x32f646d872e98ff 0x2e4e5c98a6518fd 0x211a63fc2d30c39 0xefc23c861d063a) (w 0xa3a23cc409084a 0x32c3534cc58b82 0x11040658bfe9997 0x10940148ccb07c2)) (q (w 0x332e42884090512 0x109265ec4091979 0x33362048441071a 0xc7415482770535) (w 0x2ffc65e8ccd026e 0x186c16482a1035a 0x33c14480cb05d6 0x214420484250052)))) (q (q (q (w 0x32f6665847b0216 0x102421284fb0c79 0x165423683d29997 0xa844f4851b05ee) (w 0x32f46658805035a 0x17b421c841f0216 0xd2c42880cf0962 0x21a265ec409084a)) (q (w 0x333e09d8ccb80c6 0x33461f08bff0881 0x102421280290512 0xc141564cd390a2) (w 0x2ed4339804f0cc2 0x1aac0c64bb581be 0x172418284fd0a42 0x2ed40608a2b1732))) (q (q (w 0x329c60b8bff0882 0x334c0c6c6a708f6 0xa2406582eb14ca 0x214420484250052) (w 0x2ffc4ed44fd8252 0x27a428c8559101e 0x13f43c5863d035a 0x33c14480cb197a)) (q (w 0x102421280290696 0x1b845c944fd90a2 0x2ffc25a84790dba 0x10941ce839b0052) (w 0xd3421244798812 0x334227ec4fd0812 0x214420484250052 0x8ec1c585b89727))))))) (q (q (q (q (q (q (w 0xc84156804f13b2 0x1f9c6668137063a 0x2cb211dc6a708f6 0x5465149d98ab2) (w 0x140c6204bb5801e 0x31fc1698beb051e 0x109c06a8cb904f2 0x8ea651c409084a)) (q (w 0x2e4c06989410222 0x102421384250e46 0x334211dc2eb14ca 0x8ec094818d0812) (w 0x109401480cb1946 0x13f45328409084e 0x31fc23c418d85d6 0x109c065818d077e))) (q (q (w 0x63620482eb084a 0xa3c620820f0645 0x17240e0818a8477 0xb2c16885ff0d4a) (w 0x13ec15c82a50476 0xf841f284410c7a 0x198c32e84090d4e 0xae637282790c22)) (q (w 0xaac18285210389 0x60a1dfc43b0552 0x83c10b832913f2 0x11e613c828f1882) (w 0x17fe16582d10d51 0x13ec0c58acd08f2 0xae423d85c90c7a 0x9e432e86630d12)))) (q (q (q (w 0x36c06a8a371972 0xa4065818d0f46 0xbac27e8427084a 0x276c3cd418d8812) (w 0x13f6662861a8573 0x16845f184a517b1 0x179c5218a1f0b46 0x1a2632186010e3e)) (q (w 0x2e4e2048b910849 0xa240c6860d1269 0x328e438818c97b3 0xc1434e89db0389) (w 0x2fbc15482ab0cc6 0x6b417d829f04ee 0x328c06588070222 0x1094067802901a6))) (q (q (w 0x10245198bd9084e 0x1a76085818d05d6 0x11041df83031031 0x2ffc00280c11456) (w 0x110206fc0cb01be 0x14221dfc11506e6 0xc5450f481989ea 0x2d2c14e82e70ba2)) (q (w 0x5fa5ecc1ad124a 0x179c189863b17da 0x2cf25f7ca090416 0x16343124b3d862a) (w 0x180459e82e717de 0x21c43c64ca38c86 0x27a430f851a997b 0x2f660d68b4b17b2))))) (q (q (q (q (w 0x179c666c9db0ff9 0xc5459e89a9020e 0x190c51a82e719a3 0x2f66492860117b2) (w 0x13b409d83f912e1 0x20444ed8371020e 0x188428d85590c3e 0x6b45a589e90a32)) (q (w 0x102465e8bd9100e 0x10941a580cf0962 0x6342048a33084e 0xf2427646218d3a) (w 0x2a0a34ec6230f7e 0x107c25489718c86 0x2f6625885ed0872 0x32f63cc80db0e5d))) (q (q (w 0x10243108bd90785 0x2442c943c3831a 0x2f660b48629011e 0x22fe2f38315117d) (w 0x23a2669c11513b5 0x12a4321886519a2 0x10242588a330eb6 0x267a668c18d0c02)) (q (w 0xdac3ec84f902da 0x219422082e905fa 0x190c3a184a917fe 0x21a4130807285d3) (w 0x165c31d42fd8d76 0x16d412b859e90d3 0x2fbe59e8bee97ff 0x32c0c682e90ee9)))) (q (q (q (w 0x188421384250052 0x1a920c6ccd10812 0x121c23c82cb05a2 0xbf4353847b0b92) (w 0x28dc37286110cba 0x195c342866b04f2 0x3542048cb90cc6 0x334427d818d05d3)) (q (w 0x109c21280290196 0xf0c094840905d6 0x1e9446d82e8831b 0xa41e18129031a) (w 0x10240658427084a 0x21920c6c62105d6 0x2d2c65842e991d2 0x3cc43382fb0eee))) (q (q (w 0x32c10286a685d7 0x634211848f08e2 0x13cc57f87308787 0x6b428e851b0ab2) (w 0x32ec2da872f0af2 0xf0c214834b1282 0x1a9c1f083dd07ca 0x42c06584710812)) (q (w 0x2eea1e1c18d091e 0x1b9436787b517fe 0x321c25a87b90dbe 0x1b541dc83c10e72) (w 0x10a406c80d308e2 0x260c1f086d5077a 0x11c420483c30e72 0xf0e43880cb031a)))))) (q (q (q (q (q (w 0x37a175c2eb1965 0x1154175842918d2 0x1b6c36f86e10cea 0x12d424783b9077a) (w 0x11c424584090d4e 0xf0c09480cb031a 0x41c0798cce81bf 0xe42175c3e1131e)) (q (w 0xbac06f445586a6 0xb3419240df8786 0xf0e0cc89c485d7 0x263a23cc1ad13b1) (w 0x1a9a243c6a707c2 0xf840c68471091e 0x9845dd46119306 0x18444b887a28c43))) (q (q (w 0x17b421c841f0e46 0x1e440c6848b0962 0xbc4185466b81be 0x192c170ccc305c2) (w 0x123c23884868617 0x332c3534487831a 0x19d624381070276 0x634247879108e2)) (q (w 0x1a9c33682fc8d0b 0x121c1a981130cb6 0x3c421487290086 0x1e3c34280cf01ca) (w 0x1e4423884090616 0x123c09487430eea 0xbf606f818d0cd6 0x5ac47482670165)))) (q (q (q (w 0x121e045816302d2 0x2cf2335c0a10165 0x31943cd89db020e 0xba2342c6430812) (w 0x1e8c34282e98c86 0x63424584b105fa 0xe6206fc0df0e86 0xadc60942fd9356)) (q (w 0x10a4015865d1456 0x32e413c8a370526 0x10a215bc6830812 0x12d41de86e517ae) (w 0x1b4a341c4710d4e 0x1a0c3e686d9056e 0xade2048cb908e2 0xe641c880490d05))) (q (q (w 0xb5c6144685840a 0xd4c5f388870cae 0xf74342842306a2 0x123c23880cb0d4e) (w 0x1a9c1f084410226 0x102465c84710d9f 0x63406f80cb091e 0x13fe27f89228da7)) (q (w 0x32c0c686d3056d 0x212c1e140df81be 0xbb45a582a1100e 0x32e436743c381e6) (w 0x10243dd83c30f4a 0x634247878d08e2 0x37c3ed86110e76 0x11c407986748787))))) (q (q (q (q (w 0x1f6c308873b091e 0x1a12308c0df031a 0x1a9c3e383dd0846 0xf0c30887a505a6) (w 0x6342388409091e 0x2f621e1c0df0fb6 0xa6c15085d7035a 0x10c32d461185f6)) (q (w 0x12d40a686db0dee 0x5a40b2808b0fb6 0x20043dd86210e36 0x34c06d87a505f6) (w 0xf8440e80cf01b2 0x17b421c873b1306 0x634238848b0962 0x37c1e188230fb6))) (q (q (w 0x18a41ea80988c43 0xa842eb81a517b2 0x20a45718b4b02d2 0x19d624582fb01e6) (w 0xf0c4118621031a 0x1e92310c0df0f1a 0x1f6c1e18621056e 0x20aa06fc18d01be)) (q (w 0x1d9c213418d820e 0x17221e1c409056f 0x28c43338501056a 0xad621482930522) (w 0x11fa310c14d0451 0x2594214447f8bf6 0x1b3e13086fc8d0b 0x132438f886f17dd)))) (q (q (q (w 0xc5449346d38c86 0x11b44c284e88dbf 0x13242118c47003e 0x1234342841f0916) (w 0x17b421c83c3091e 0x20ac08a81130196 0x37c204843d14e2 0x1a241b887308787)) (q (w 0x1c8c26486d3092e 0x10f408383c30e72 0x37c538882b0812 0x102409482b68787) (w 0x1d41ff8700856f 0x2e441cc801d0dd2 0x5340318a0d0cba 0x1324114813b199e))) (q (q (w 0x122c065873f01e6 0x14f400d4689891a 0x1e4040807f0e1e 0x9c4e289e70da7) (w 0x4a40658423188e 0x41c09d8063009a 0x13406584090d0a 0x1d9e089848d091e)) (q (w 0x1d9c342c0cf0d09 0x41c06584090d12 0x44c246848f009a 0xadc4158409087a) (w 0x18404d82fc8d13 0x7c39480790396 0x283443c865d003a 0x1f640a6836d1722)))))))))) (q (q (q (w 0x122c1b580cb0452 0x13243a18775091a 0x123434481130d0a 0x10f402682b7091e) (w 0x32c204882b020e 0xade2ac851880c3 0x132446d8ca30f01 0x203a17ec73f0f16)) (q (w 0x6b41b889e9056e 0x2fba15bc34b0c7a 0x190c2648a3505f2 0x33c17e82b7124a) (w 0x41c2138425087a 0xf0c03084091056 0x1f6421e42f981be 0x6a42c6851b09f2))) (q (w 0x1024212834b1226 0x179c50487a30eea 0x10f42648b3d0fb2 0x1e8c321882b020e) (w 0x18420482f90e86 0x17cc0df0786 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(23,936845489248256133),(25,1044931881915957381),(48,5172393296366040325597500476661812),(51,468418346409402375),(68,1207024626471903236),(101,67),(102,14429888659),(111,4464589504579193462869),(133,6198790622437203173461),(135,68726724976693),(169,1126021967399051411),(182,1040433780048076967),(187,104466155225230),(195,32040223829836485148057604),(196,118761685950612),(197,222108194734179),(198,83019436843093),(199,140752254075087),(207,1315079681447600132),(208,1315106070263595045),(209,1315106069726666756),(211,8523395679932774629529),(216,12148121733),(219,71335183677961894102401192),(220,8412530547011919970436),(221,1026919682631049348),(226,1324114368627269638),(231,95668787273862),(232,2150158270771006118245676999884844),(233,126455515504774),(234,454910297111961625),(235,55531176370196),(236,454911396824915993),(239,999917878962077849),(247,1067478470777864340),(249,1153060607324954812),(251,32040039506528529723940908),(255,14647106643978392584196),(258,57180980633668),(260,14610298723676822290476),(261,102266259734690),(274,98967322140813),(275,9445872512250003554485),(276,8191345249715840270484),(278,130306893258900),(285,2028404388097684947838993942331398),(294,212945636320730506980732485636),(301,292766964148019217),(311,869296994543485073),(331,468429893160902701),(346,168796837382706830172427590960017418895366),(347,5111615405497018927952309720244293),(348,8486312969673579593750),(351,9298023808193998979227),(353,9076798001593163866135),(354,32040297616812779986280454),(355,1126004373065261234),(365,37480611406061045989883948),(366,37480611392548597437677612),(367,1148524019999645858),(368,1153061705292783778),(371,1139514621721690274),(372,1148557007965765794),(373,562985691710447648),(380,631385993952765451302133735476),(387,1765446242529656878),(389,140200685936802),(407,1153060605781328048),(412,80273342496835),(416,16913375373),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(429,11953940565911115702276),(434,116561924366468),(435,125358017388676),(436,125358554259588),(446,12027736550504854511622),(451,68727664451629),(452,126457663250566),(455,3984965149813282996233),(457,9076798002144061571207),(464,15053020595190753755202),(466,923326993851793540),(468,57181517570055),(469,932334193106534532),(471,563016480787832917),(472,986377388634980484),(473,119860593524899),(475,68725181653069),(477,609133602644441523650890629287),(479,5839142919),(481,631395363681278800685848764468),(486,8412688192243149996164),(489,130307027828941),(497,59380607868999),(526,140200685781134),(549,1148538865957093530),(551,999917878962077846),(552,9445872482560035332258),(554,468421095859994629),(572,1040457421158785193),(575,4612109407376003186714),(578,140752186966171),(579,5131994374424251488502492041379973),(585,144296340810912168600721011455683478396978),(635,1121518367436087446),(638,563000534983155748),(639,2535558722513438571090238933188645),(648,633901773896626827518304231602),(660,609136625549358436973200851078),(662,118761551708308),(663,75264709141079201391853767),(664,815235655193903188),(668,1071984270166769830),(670,1031423831812808851),(691,468430992672546863),(696,17114833112),(697,116561924366473),(698,108311090102342),(699,468418345805676589),(702,468429893161033796),(708,13429788191944442740780),(712,138554371768492),(713,130307430383788),(714,138554371571884),(719,1648378493358686254),(723,139654017630382),(724,131407076245678),(725,139654017433774),(767,14905446628856040955950),(776,9335043392732199551121),(784,8191345249715571818643),(790,9482775003198496850098),(792,9150611950002508628028),(795,9445881522749001547966),(797,1153061708313116862),(798,1135032458745126981),(802,17114833089),(811,1751936540138848260),(812,31435797966661147397955637),(813,1769950938648330244),(814,1787965337157812228),(815,563009333223923732),(816,1751958533056086060),(817,1823994134176776196),(818,3318039),(819,1842008532686258180),(820,76171514145718916993065096),(821,792729751416569992),(824,3318029),(826,1139510222869700701),(827,25389877416323669033009156),(828,3318037),(829,119989023840511190087385094),(830,1143998427991539764),(831,3219739),(833,2150170654705202909061353233096710),(837,3350817),(839,3219749),(840,3252517),(842,3186983),(844,3252519),(845,141303955292224),(846,9445872513899271274716),(847,3350823),(848,1769972931565568044),(849,14352044320389790793794),(850,1783483730447679532),(851,3911137635074283503682),(852,1819512527466643500),(853,1842030525603495980),(856,32038895677780574549164076),(857,454899300049461268),(859,77380587624852331955912856),(860,936844941103079560),(861,57180980633648),(862,1463728156904374316),(863,3252549),(864,3318085),(866,14794766178158820032578),(867,14942340130748496445506),(868,14610298737421724516418),(869,140204713124056),(870,136128733196740032453177493059399741489173),(871,684626312559992856),(873,6678482547141717557264),(874,37480611536681379444654146),(875,3318109),(879,1148522921024987298),(880,3318111),(881,56631157776409),(883,80273342496875),(884,92368775725188),(886,1026900988382969956),(887,954843394345042004),(889,864771401797632064),(890,1134987379439861884),(891,139647775719556),(892,963850593599782998),(893,1035908187637710950),(895,1031448572636463213),(899,1031423832416919700),(900,684627416702812184),(906,1026920230843105380),(910,139102651064468),(915,1121515618052923526),(916,810728206269186100),(922,35738288857105),(926,990910679572062229),(928,16980476097),(930,1002768005627685544232784904196),(932,140754602918104),(933,1153060605781254292),(935,2150098844208105591415719610859524),(936,9445872495206566863053),(938,563017031013433421),(940,972870438513442949),(942,65289336752464528128409680),(944,2251609940426824538008949281472556),(945,68726255263761),(948,544994935452770340),(950,9187514495383337353363),(952,1148557009912176828),(957,1117012568181407864),(963,37782916837110875511423042),(969,140202699489415),(975,1148557009710989502),(980,9445872513899875238061),(991,9445872513899271258316),(993,9445872501803837989012),(994,562985691106394148),(995,4026966036),(996,1121518367436087431),(997,1031423831812767891),(998,191323345494095),(999,959359089875525766),(1000,563007134804484113),(1002,1116972980930379896),(1004,1035926876180766772),(1006,14647138180723541983236),(1011,68725584339004),(1018,1139536062198382740),(1029,68726724984891),(1034,1031445275444158597),(1036,468430992873914404),(1042,56631157776466),(1043,1139548160517644476),(1044,103366241099909),(1045,51682885672982),(1046,563009333223923780),(1047,68726255427620),(1048,62871780360216891752513671),(1049,47834460495897),(1050,382838957635182617),(1051,46733271146521),(1052,9408812373322977894598),(1053,468430990793293846),(1054,30225580658762184805892100),(1055,77380661434351023514378446),(1056,47830903496724),(1057,1153061708313116883),(1058,17593863946257),(1059,8254898198),(1060,51682885394454),(1061,139653278244933),(1062,4161183766),(1063,1153061709319864540),(1064,50583374045204),(1065,1148536666665402518),(1066,486445939729899537),(1067,84122774044758),(1068,1153060609405583580),(1069,106115691282594),(1070,495453140528439366),(1071,1148557007965921468),(1072,990909030104211609),(1073,12950091770787864870978),(1074,1153061709319733436),(1076,1153061707239112815),(1077,1148539965535879361),(1078,140202498261185),(1079,1148557007965823149),(1080,17114833077),(1081,54432134520902),(1082,1049444274347475008),(1083,135254360342681),(1085,1153061709319864508),(1086,140200686108848),(1087,563016480653590596),(1088,140204712886460),(1089,135802303979668),(1090,869296994543542434),(1091,3557064724),(1092,9335178522163913654413),(1093,16712130646),(1094,262470492037476332793191841836),(1095,136905708339413),(1096,12617949331),(1097,9445872513898734166197),(1098,140754602696880),(1099,563007134804353069),(1100,1153060609605738557),(1101,68723839180832),(1102,1153060609405452476),(1103,1153060608130326709),(1104,77380587498732848208527522),(1105,84122639433780),(1106,1139529467276443796),(1107,105015844151461),(1108,66498779274588898083504276),(1109,140204713124072),(1110,127554691555464),(1111,118761685827734),(1112,9335052421375286984858),(1113,46733808001044),(1114,140204444418241),(1115,140204712829116),(1116,140754602885328),(1117,139105000169653),(1118,9372085506264390959125),(1119,1148555359436914863),(1120,118757524570245),(1121,486445941139333188),(1122,136904768807128),(1123,9445881522749001547998),(1124,262468981064678267941168398340),(1125,17614360195767043513140630773060124676),(1126,9298203974172413624516),(1127,9298226493818341236872),(1128,563017030878896181),(1129,11207589910),(1130,4026966052),(1131,139102651064516),(1132,563007134804443172),(1133,55531511914578),(1134,16980336855),(1135,1126021967399051474),(1136,9335097462319832735908),(1137,468430989384081446),(1138,4161183782),(1139,55531042111558),(1140,139100905914530),(1141,9371945894126522908814),(1142,3984965149814021595204),(1143,54431530385428),(1144,140754200363239),(1145,4612100396326712680473),(1146,1026926273861558336),(1147,117661570228358),(1148,4058752127208035762198),(1149,1148555905367113890),(1150,562985691106377760),(1151,631425893780959848112539213892),(1152,68727664549933),(1153,140750441808034),(1154,140750441922747),(1155,83015275585544),(1156,9445881498556926771344),(1157,68727664844892),(1158,562996687028002841),(1159,414377898519330836),(1160,122058542899350),(1161,1026919676791791668),(1162,563017029335531597),(1163,1918569481602930360324),(1164,8412526014272146997300),(1165,120958897053836),(1166,46732801245209),(1167,67623992074260),(1168,58035080926042198874169369),(1169,4612172464368527114300),(1170,12148039828),(1171,103915996954786),(1172,864795044452089920),(1173,68725651431484),(1174,563000536661000252),(1175,140202498285778),(1176,8560320698774472466596),(1177,756695457309204614),(1178,83571205636120),(1179,92369245610118),(1180,382835108740366361),(1181,68726725025851),(1182,92368640614409),(1183,9335097462319832473764),(1184,47834259308569),(1185,108308070047826),(1186,12818104342),(1187,3557081110),(1188,1157564209166614592),(1189,47832111562777),(1190,5570347030),(1191,47833453740057),(1192,8560320698775009263749),(1193,47833453846550),(1194,238708374114467845),(1195,136904768676053),(1196,117661570228391),(1197,120958896734355),(1198,936843841591451784),(1199,35738154696721),(1200,936845491127328910),(1201,563000534983155732),(1203,1148553160883421371),(1204,1121531562716471449),(1205,120960977436820),(1206,139101174407344),(1207,122055791108238),(1209,81919790981202),(1210,7969682573055060779090),(1211,1108007568553975958),(1212,83018967040070),(1213,122055858217102),(1214,70126147029229946415054908),(1215,106115557081250),(1216,140754200363161),(1219,563007134804615245),(1220,120960776331472),(1221,1044961022799618212),(1222,136905708339353),(1224,990910679707410631),(1225,1153060604975915181),(1226,57179302404104),(1227,936845491261546632),(1228,140754200477909),(1229,1121523316177813670),(1230,990895283725566097),(1231,631419243840446821342454792354),(1232,16711868609),(1233,9076770979996205965510),(1234,1108005919353659590),(1235,7121289991447958069410),(1236,1153061709118619838),(1238,8412580035474758303764),(1239,77380587534764394274947234),(1240,103366240018453),(1241,139654017376430),(1242,990895283725705364),(1243,7181320242),(1244,972877037260972165),(1245,554003234286264390),(1246,633901771608996330661837840452),(1247,140751985631440),(1248,140752186966231),(1249,68727664844860),(1250,563007134804508708),(1251,563007134804647972),(1252,118757524684933),(1253,136904701681880),(1254,103366241058969),(1255,1153027620231045287),(1256,56631157776406),(1257,139105000169660),(1258,544758000333760900843413717028),(1259,7305658333200229924999),(1260,1040457421158686884),(1261,56630687973398),(1262,9076843046387410083975),(1263,981897982156013702),(1264,9187437930889862357145),(1265,614092617205154558101236809894),(1266,124807187701924),(1267,57179168186376),(1268,124806717800596),(1269,8781690634858913120422),(1270,1153051811500458189),(1271,1148536666665304214),(1272,140750440882237),(1273,495453140528324646),(1274,1031423832416747653),(1275,9408965512753543889007),(1276,66527701630993),(1277,1153060608197435573),(1278,56631627538470),(1279,1153027619291496610),(1280,56630687997974),(1281,633902378396380561943999946914),(1282,7969952822021810364549),(1283,9445881518899099295766),(1284,77380661402821424854696098),(1285,68916557090809215412502669),(1286,119688268305299409180672066),(1287,139653278539881),(1288,7859263343234412232836),(1289,1153061706769375394),(1290,990909025942659141),(1291,68723436593188),(1292,8412706192895818137748),(1293,4612172464368527310884),(1294,382843355748802580),(1295,9445881522749001416894),(1296,1787965337627713540),(1297,1148555356550946997),(1298,7181500464),(1299,124804368728071),(1300,56826191981866680032894997),(1301,5838979091),(1302,4160954387),(1303,81919321194564),(1304,454892702778163205),(1305,55531511930965),(1308,5570543638),(1309,1153060607593251003),(1310,999917327528108167),(1311,140204712845505),(1312,959359089606967428),(1313,1148557009711120606),(1314,8117540287063797440645),(1315,981897982156210240),(1316,936845489248206981),(1317,139652608147660),(1318,121501739794452),(1319,130299510718544),(1320,792728651904909447),(1321,9371972869540100718628),(1322,7181500496),(1323,1148522920823586978),(1324,563007134804754500),(1325,8191327264457945718919),(1326,16912310332),(1327,3910998008641286946860),(1328,8412706206641659805877),(1329,972895730905170070),(1330,68725651284027),(1331,1117010915222388856),(1332,140202498195649),(1333,109408386940936),(1334,3288719382),(1335,68725651152941),(1336,51682885672985),(1337,4612172464368527310916),(1338,56630687997977),(1339,468430992672219143),(1340,47833453633555),(1341,486445941273698372),(1342,468429892825489444),(1343,56630687506451),(1344,3837377684776262672452),(1345,77380403040316905037136024),(1346,990910129817288852),(1347,633901773896045792791588741188),(1348,495453140528414807),(1349,66498779337639292866560134),(1350,1026940575633997924),(1351,990909030104334517),(1352,990910129817288885),(1353,58830852235332),(1354,71939609662749818444439694),(1355,981902380337037398),(1356,9408947493957323702462),(1357,50583642480708),(1358,1148548761762930878),(1359,468429891281420293),(1360,108308875231240),(1361,1121517267924459668),(1362,1153061706366836926),(1363,69823657410009289765077124),(1364,495453140528439383),(1365,12617949347),(1366,138000857333908),(1367,9076798001593969074199),(1368,106115020128404),(1369,12953493667),(1370,47830433693704),(1371,74357498236005667501834374),(1372,77380661420849021262217422),(1373,990904630581035153),(1374,792713258406576263),(1375,15053002578593220976646),(1376,563007134804754509),(1377,54432000286740),(1378,35738289143853),(1379,130307430326404),(1380,972885831676231813),(1381,468430991464718404),(1382,56629211316271),(1383,56628204453895),(1384,17614360195764927892965315670062546948),(1385,468430992672694351),(1386,109408386940996),(1387,9150566960191495512184),(1388,68725651497020),(1389,1148538315999994054),(1390,88255422209552704338296836),(1391,9408961004756541432034),(1392,131407277514886),(1394,8191282194922742087814),(1395,139104933036248),(1396,17114800344),(1397,117571947131190957394460738),(1398,1139529467276329108),(1399,4612154448318535573557),(1400,468429892288561160),(1401,1044961020786016365),(1402,17114800281),(1403,563005484933062709),(1404,1139547611432943809),(1405,1144032513120985220),(1406,6198795139783477764230),(1407,6913015887),(1408,126455112474729),(1409,118757524668551),(1410,118761685459092),(1411,56631157776469),(1412,1121526065091354820),(1413,99517077823622),(1414,140204712829121),(1415,51682885648409),(1416,140754200355045),(1417,10810269458237556883522),(1418,5435873961217981460487413197504517),(1419,1153061707239137442),(1420,1143966538194862156),(1421,120960709206164),(1422,57179168251921),(1423,55531042127892),(1424,3984965149813551693844),(1425,563000535318634528),(1426,52232909922324),(1427,57181383442509),(1428,57181383319629),(1429,140754603065534),(1430,1044962122512498852),(1431,1121518367771656385),(1432,990910679573217413),(1433,118758598451333),(1434,6979870728),(1435,140204713124015),(1436,1153061708312993982),(1437,67076786634805),(1438,1153061707238989974),(1439,17593863929873),(1440,122060287901901),(1441,60480119382033),(1442,1153043564894740625),(1443,138554371571901),(1444,113812205592726),(1445,1031427680908943508),(1446,140202162692249),(1447,5839020054),(1448,122060556402769),(1449,9076798003793396162695),(1450,972868239490187397),(1451,136899466543252),(1452,75323526398020),(1453,8523368657784919343254),(1454,68726725247027),(1455,9076798003793328914582),(1456,9408839397120100843670),(1457,761192459732680849),(1458,1153058409308528856),(1459,562985691710398496),(1460,1076417492459208774),(1461,84122572750983),(1462,136904768495769),(1463,140204444549336),(1464,1126021967331868826),(1465,16712007895),(1466,83020040822869),(1467,972894631259308180),(1468,77380661420849020724797591),(1469,999917878962151559),(1470,76473118411324070242320516),(1471,17114800360),(1472,140754200355032),(1473,81917643235378),(1474,6308945987),(1475,77380661420850670529659086),(1476,1121531562649387177),(1477,74357129229057803783684231),(1478,1139529467276443801),(1479,139102651064473),(1480,262470492369558261266127536146),(1481,262471096943157547918942552082),(1482,1062977070777794597),(1483,1130525566757953671),(1484,5838782483),(1485,972895727280881800),(1486,609136020754362200886062203014),(1487,10133848102),(1488,9076798003793396162710),(1489,562985691710398512),(1490,140752388325457),(1491,1648378493358686247),(1492,1153058410315030681),(1493,1139529467276443844),(1494,140204713017564),(1495,140204713017557),(1496,959366238378950809),(1497,2150158270771006118245676999983148),(1498,1135026966690889852),(1499,99517749035161),(1500,544996034964373574),(1502,70126147164367078200475797),(1503,108307734503444),(1504,981901280825409620),(1505,71335072983970160288530573),(1506,112710277824657),(1507,1031427681311695017),(1508,9408911461862038323398),(1509,1319612968828518444),(1510,170161456337575601869779096912309474443270),(1511,1153058410315186389),(1512,563017030610559046),(1513,117110136520868),(1514,140202162528418),(1515,15089819494550180372486),(1517,1148557009979621566),(1518,140204712812734),(1519,51682885484569),(1520,563007134938996804),(1521,77380587633858430155210914),(1522,972861642084778119),(1524,8449626711987856973988),(1525,563000534513369133),(1526,16040902799),(1527,9445881505701604638870),(1528,972895729159970963),(1529,117108257226888),(1530,981897982155816976),(1531,1148557009912447198),(1532,563007134804705316),(1533,122601385639958),(1534,116010624778388),(1536,2535571103424693533490597085741062),(1537,17249050688),(1538,130306356584580),(1539,130306356584585),(1540,9261373532570748764310),(1541,631423777755100336306609701014),(1542,1148536116573946006),(1543,17114800343),(1544,57179973738535),(1545,3210102791484442050579),(1546,1153061709118619841),(1547,563017029805154349),(1548,9187523500931043066009),(1549,999917878961578119),(1550,119860794368133),(1551,1121524411662123108),(1552,147019596890410258641206522568857549652012),(1553,1116976830227726456),(1554,30830043577577798159613956),(1555,262463237744553761983627837444),(1556,1747451633954234372),(1557,6494015113553259995281),(1558,139104933036247),(1559,16712130662),(1560,262470492037476332790507159556),(1561,468422195371696196),(1562,56826191981916165036359704),(1563,59243969834169127742054424),(1564,8191327264454321799303),(1565,32039965719555534293139522),(1566,69521425955105635424190598),(1567,549710667369995814319500083332),(1568,247607957346947703477347958790),(1569,247617931981227830882779701269),(1570,454896551270432813),(1572,2150158272886700103058918511525892),(1573,135802303979684),(1574,47832916992025),(1575,140754468831420),(1576,9076870068535266394247),(1577,486445941139456085),(1578,99516071198856),(1579,609138438938087858917432672390),(1580,47834259308563),(1581,382835107062530056),(1582,563007134938996821),(1583,2535571103424878000936832075251758),(1584,1652879341253935148),(1585,116561924366485),(1586,1148557008704356527),(1587,47830433603591),(1589,382843355748802585),(1590,126457663250599),(1591,9999712309),(1592,51682885648403),(1593,2535548816272044970647704970608646),(1594,95668787273879),(1595,68726725238869),(1596,9297848146914723266684),(1597,140752388268240),(1598,76170296318293596374597756),(1599,563009333223759925),(1600,47833453936665),(1601,65894058146388948185825332),(1602,14905446628856175214636),(1604,990910679573102745),(1605,118761551241366),(1606,4612100396326377136153),(1607,126457663250575),(1608,105009199357977),(1609,1787965337627713545),(1610,262463237744553761984097738756),(1611,103907406004244),(1612,9408979013656687059092),(1613,454910295635566617),(1614,120960709206224),(1615,14430150864),(1616,68725584339012),(1618,2150158270771006118245676664365100),(1619,68726725271643),(1620,1035947774888738918),(1621,743162664973017148),(1622,68723839320109),(1623,1328620168083259436),(1626,995408781037994008),(1627,81919790997589),(1628,47834259169287),(1630,8412526029114077519893),(1631,8043708269822869651508),(1632,981897982156111924),(1634,67623992074276),(1635,140754602696892),(1636,140754602696765),(1638,8486529149602854748182),(1641,56630687973383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722931,get4 s2722931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x190c43784c917dd 0x279a17ec73f0f16 0xadc09d871900c6 0x122c08382fd16c6) (w 0x20ac21e887101e6 0x37c1e180610812 0x2cf417442b785f2 0x41c342c4c905fb)) (q (w 0x1d0c3d186431056 0x18417c848b056e 0x124a030c0df0786 0x184c24685c90a02) (w 0xa442138429087a 0x9f45c842b7910e 0x1f9c20482910852 0xbe61688c4484fb))) (q (q (w 0xcca1e1c05103c1 0x2cf44bf814f110a 0x41c18884c902f6 0x1c7c392882b0c96) (w 0x42e08580df14e2 0xb4c3f380cb1725 0xa4416488808927 0x184e39c84270916)) (q (w 0x13fc0d1858307c5 0x124c1478423141a 0x1a3432e827905a6 0x10f402680dd0cae) (w 0x20ac08980cb0812 0x124e06f80610216 0x190c17ec4a905f9 0x1c7c08384930e72)))) (q (q (q (w 0x37c538882b0992 0xa4416986128927 0x42c53882790926 0x42e03080df0812) (w 0x2ac0b484a70029 0xccc105826f043e 0xfd44bf814f02a2 0x107459e817b0c76)) (q (w 0x1ddc32584c90622 0x17ec2e4421f8e7e 0x109446d8b911886 0x10f41b68493941a) (w 0x102413c8cb90cba 0x37406a80cb01be 0x1dbc18544ff80c2 0x319417446138c8a))) (q (q (w 0x1a2626486458952 0x184c3a387b90f62 0x41c10f843d06e2 0x102406784ff1056) (w 0x9e415b421f81be 0x32c03080df0812 0xad441e42b7843e 0x109c214802b042a)) (q (w 0x20ac08988870522 0x87c15b82791972 0x32c03080df0812 0x2e445068424843f) (w 0x37432e840906da 0xb4c3f3827d01aa 0x23a213ec04d0196 0x13e4440853b0392))))) (q (q (q (q (w 0xade2f384a90ab2 0x13fe32184c905f9 0x267a309c73f0f16 0x82c0b688bf0ba6) (w 0x2e9c18288e482db 0x25740b6459f8b3e 0x13942708229029e 0x2d0c38c8081027a)) (q (w 0x2ed20b6c4c90ede 0x1c643b3c4010806 0x13b411481511686 0x27623dac4c90ede) (w 0x10941a5863d0352 0x2cf450487b50916 0x179c264876f02da 0xdc41b6880f0b3e))) (q (q (w 0x5b6083836b0812 0x714354830311c9 0xc945a181828f6b 0x219431c82c90602) (w 0x13fc3af84c90bce 0x12a41b8836d0b3e 0x1bc40b686010c86 0x37432d868717ae)) (q (w 0x35409480cb009a 0x33c083827d0c26 0x87c4158409087a 0x42e085806101be) (w 0x20f20b6c01513bd 0xa4415a802b05a2 0x10a413c8113110e 0x13413e810b084e)))) (q (q (q (w 0x32c10f882b087a 0x18606f840900c2 0x18406f8a710e75 0x1bdc29e884a8217) (w 0x1fc03c83ff0732 0x2d8c09d871b00c6 0x1e94415810701e6 0x1843c6810b01be)) (q (w 0x37432e8492843f 0x44c65c82790fb6 0x20ac204843d06da 0x9f603080df043e) (w 0x10a4213848d1721 0x1024089843d04fa 0x18406f882b0fb6 0x8541a8883c84fb))) (q (q (w 0x221c14884290056 0x22f413c8cb90226 0x87c415827d1046 0x1e3406f84090f76) (w 0x16e210fc0610fb6 0x1d8c403427d8b36 0x1fc03c86f70a7a 0x41c5b1871b0276)) (q (w 0x42c10f80df1056 0xad606780610f1a 0x10941a584791095 0x10f43c683711022) (w 0x19d403080df0812 0xad4411878d0216 0x11e440842b580c2 0x10f41a583711096)))))) (q (q (q (q (q (w 0x1e3406f84090852 0x145215ac2b500c2 0x156427c8493949e 0x184e1a5838b1096) (w 0x19d61828257064d 0x17240c582f90f6a 0xe641fe83a108ea 0x9e45a1818300e6)) (q (w 0x20442cf8613084a 0x4a43c6837106da 0x2f5c37886630216 0x196c34b86870cda) (w 0x102421e804d01ba 0x1f6c06f821f1056 0x18415a87a501aa 0x221c0cc8518809b))) (q (q (w 0x212c408855909f2 0x134214834b06e2 0x1e3415a87a5087a 0x13620480df00c2) (w 0x28ac030c2390389 0x175c44440df9732 0xa6c30881a50132 0x26641482a102d2)) (q (w 0x42e0be805702f5 0x5960b2814f134d 0x20120c5c65108a1 0x1e45b5421f963e) (w 0x114608c8620856b 0xcc419b826b10b5 0xb8c44289fe88eb 0xbce23a82e385e6)))) (q (q (q (w 0x2aac0c5459f8ca2 0x18461a98c488317 0x199a309c3b90da9 0xca2310c0d301b2) (w 0xcec3084667841e 0x18461dc83908677 0x2cb2378c01708a1 0x85c14747b5835a)) (q (w 0x207634c86c89003 0x1ffa41ec2150345 0x11e43ff486598a6 0x15ac544880906a2) (w 0xd2c02687850ada 0x1ffc067870690cf 0x9dc4338a930852 0x1e142b6856f0b92))) (q (q (w 0x1c1e026879d0812 0x15b4204856f1675 0x25fa026c04d0e0e 0x14a429d470784ca) (w 0xae2433c55b0a53 0x15745bf42b98ab6 0x14741a0804090f3 0x22f6500880e9113)) (q (w 0x23c24aecbed02f9 0x1d8c38b49658ab6 0x20324c1c26712e3 0x7840e4898593b6) (w 0x20a403f89271306 0x46408e87d50356 0x1c5a4c1c1070ed6 0x144093498f80e2))))) (q (q (q (q (w 0x46408e87d4934f 0x277e51782a09357 0x25c60798b6312e1 0x18724ffc4990ef5) (w 0x33c0eb4a358916 0x1004201877a946f 0x5f4274815115c7 0x187418a80a10916)) (q (w 0x15ec3b582c9124e 0x6644ef4b2d8992 0x1d8c38b8b2d138e 0x107c4c1846d165b) (w 0xd4441084390812 0x23ec5114983809a 0x260c3db48fb8416 0x1343b5882105be))) (q (q (w 0xb7c4b887b69307 0x2cb24b8c04d0ed6 0x10e423683510812 0xb7c3db8971083e) (w 0x260c026876b1042 0xd44517809892e3 0x13440f82fb0812 0x280440640998916)) (q (w 0x190c264869c9307 0x264519469d8c02 0x9140f0409992e2 0x1f5431f807f0496) (w 0x208426482b5062a 0xa7449385d10bae 0x14f407982a112e3 0x288e40181ad0ed6)))) (q (q (q (w 0x9140bf89a703c1 0x22fc31f8bed0496 0x1f2c14e85d10bae 0x1f523e5c315035a) (w 0x3ac07e81570216 0x249c18a84c90f96 0x42e21c88210ed6 0x1a642d4851f0389)) (q (w 0x83444686a507b2 0xf0c0bf47cb91f6 0x18fc3e580a5048a 0xc140de88210992) (w 0xaa415583010606 0x9dc2eb87d50086 0x312c14c882901d6 0x1234511810b0542))) (q (q (w 0x6b43b580cb091e 0x25c21e1c04d1006 0x14f40d6876b01e6 0x32dc5a547cb9006) (w 0xa823e5c8030f96 0xf0c3e5810b12e6 0x13440181ad0812 0x4ec03f87d48217)) (q (w 0x14f407983c3856a 0x42c08381110e6e 0x26604c804d1006 0x2082085c07714a1) (w 0x1edc026876b05be 0x208204cc04d0132 0x207c25482fb1102 0xbec4e642df809a))))))) (q (q (q (q (q (q (w 0x20a62c6820a8f97 0x82a4b8c24102fd 0x26416f493f927e 0x2f1c4f2893e8133) (w 0x79c0f5823f05ce 0xec43b18bf485bf 0xeac1d286f50de6 0x2c0c17682850102)) (q (w 0x2494150829d028a 0x24fe23580f31666 0x17d42f1882f1179 0x4fc0a2810703ba) (w 0x20be0cc846b01e6 0x24fa45ec2b518f9 0x2b7a417c099105e 0x23ea49fc55b0b46))) (q (q (w 0x1e437b48fb924e 0x1fc03c86f4934f 0x288e08c86ec939b 0x2ccc403853d0ded) (w 0x3cc2358af51606 0x29461e785949467 0x20be4178a330131 0xa82519cc050a2d)) (q (w 0x2b9a596c0f3124e 0x27b43114b6b88d6 0x2dac41749ed8f7e 0xbec4414b918132) (w 0x28de51b8b91105e 0x28dc5b585e1100d 0xb7a51bc82f0132 0x2df216fc1ad115a)))) (q (q (q (w 0xb7c03f80790692 0x28dc2ae81ad0a7a 0x20be4178099083e 0x1cbc51bc3711281) (w 0x99c0f14b7d8ffa 0x28dc4084b918392 0x26a25c9c4090e76 0xa8414e85d70dbe)) (q (w 0xd442048a2f124a 0x249a36fcb930c8e 0x1c6c5c889df0ee6 0x208c42587bb0ec6) (w 0x156c4788b7f0ca6 0x26a236fc4090dbe 0x276c60f49df8602 0x201c3978b7f0222))) (q (q (w 0x26420486df1723 0x10245be46df905e 0x178c14e80cf03ae 0x20bc04c86df0ba2) (w 0x156c5bf88228dbf 0x4445beca01101e 0x20bc04c89c70e72 0x10245c886df0332)) (q (w 0x26f236fc82f0132 0x193421480cf05f6 0x26f604c83510812 0x1b7a4e3c5e31711) (w 0x259466649bd937a 0x1cbc20481110c9a 0x20bc04c86df137a 0x19a460385168dbf))))) (q (q (q (q (w 0x6b42ae84f90f6a 0x1ed61158a508cd3 0x146428b803d1809 0x29460318134937b) (w 0x107c33488791725 0x17444de829c9713 0x19345c44b918b9a 0x15740d68b910be2)) (q (w 0x20bc04c841f0dbe 0xa0c0d2820a8133 0x249c36fc29b0542 0x42e136810a905f) (w 0x317a5c4c14d02f9 0x4643944b938b02 0x2ccc5ab82b51777 0x1e842048a2f08d6))) (q (q (w 0x2643918913009a 0x221442d8904978f 0x129c00c490584d6 0x2dfc3d24bd98932) (w 0x1e845e381110572 0xae62048099009a 0x10925e3caf50f49 0x165c5274be78812)) (q (w 0x1e8443c87a4949f 0xae615c8099009a 0x16da543ca870849 0x18fa1efc5bb07be) (w 0xd944664bf58b4a 0x301612788e897ff 0x26a62f086011351 0x13aa422c1811089)))) (q (q (q (w 0x2e442f84c078952 0x290a60fc55d035a 0x27fa621c5a10bce 0x13143bd49ff894e) (w 0x27944de4c458976 0x2f6465f4c479696 0x314e2538c498932 0x216a62fc071072d)) (q (w 0x31a631283310b1a 0xa2c28442e385c6 0x248a145c5c90852 0xb4c63ec57b06a2) (w 0x2342651c2b9190f 0x200a48fc2d3123e 0x32c6026881f1946 0x22f2659c0690269))) (q (q (w 0x3944e648bd8eb2 0x32de235814316ae 0x32dc63cc11d18f1 0x87a65bc46b1666) (w 0x32dc39c80db0812 0x87e15c8cb11946 0xad42358b331445 0xa440678cbd16ae)) (q (w 0xae4169828904f2 0x87e658821f100a 0x18fa15ac5a111ed 0x1a9a511c17f17da) (w 0x13742284cb18d76 0x1dac09f83c309c2 0x156446981e68787 0x9e40268a01101a)))))) (q (q (q (q (q (w 0x26ac03f81af0572 0x13414880db0e6e 0x41c15c827905a6 0x36c1e1873688a3) (w 0x9e42288291019e 0xf0e02682b905a6 0xdb425a865d0db9 0x1024220882b077e)) (q (w 0x374220882b0d9a 0x9e4204829101aa 0xae427d87d305a6 0xfec6194451809a) (w 0xae45eb84230742 0xb4c247848d0522 0x207a366c2b904f2 0xf0e10f804d0786))) (q (q (w 0x145c1e7822d0b29 0x272a619c9bd0a32 0x280439d881108d6 0xb4c13c829101b6) (w 0x287265bc1070572 0x45411d4a1d8056 0x32fe16987c69977 0x3c407289a70285)) (q (w 0x1cea5abc46b16ae 0x32dc5ab8cc3906e 0x191c10f82b905a6 0xf0c32388230786) (w 0x47408c86f6843f 0x2d5e1698c9a8787 0x74a5d9c3031765 0x7ac0f381d3847e)))) (q (q (q (w 0x32de07286f2847f 0x1343db864b1041 0x46459986f29997 0x332c329846b023a) (w 0x32dc09f4b33843e 0x11ac0a1807f00f2 0x87c6658b330ca6 0x32de12a85b89667)) (q (w 0x33362ad8a010f61 0x36c20484fb1359 0x33461a08168999f 0x3356247848d1119) (w 0x10a266bc55d0be9 0xac21445018a02 0x3366330868d0346 0x138428b89bd19a1))) (q (q (w 0x272c27c82c90332 0x1ebc3d88837123a 0x107c6678a01199a 0x44415c821f0ca6) (w 0x87c66586530e4a 0x8e452f421f9666 0x3134665c2ab1667 0x336e0318142999b)) (q (w 0x31ca488c3131221 0x44c366c1150d9a 0xb4c651880308a2 0x13415c87d304f2) (w 0x1146026881f0f6e 0x1c5c4afc18112bd 0x63c25e877b0806 0x4a423684f109d6))))) (q (q (q (q (w 0x24143b5890298e7 0x179c4ae49058ed6 0x87c482845099bb 0x337460a4451809a) (w 0x2a943bd8607090a 0x18ec27584ef078e 0x17da242c3110992 0x328c40349058ab6)) (q (w 0x87c23585f70aba 0x1142651c73b08a2 0x1b345004cdd95ea 0x32c06a827905a6) (w 0x163c65a46cd8572 0x16840d48517045a 0x13e449f8adf1412 0x157426486cd0e62))) (q (q (w 0x87c0678c870e5e 0xae438f84510bc2 0x328c66e82790522 0x2f82366c2b905a6) (w 0x157443a87b111ea 0x1c9423585f70ab6 0x114410f804d0d9a 0x18f451788bc8d9b)) (q (w 0x1ce423585f70aba 0x114410f84090d9a 0x333c48682b88d9b 0x336243ac2b90d9a) (w 0x247462682ab0472 0x21d441b82cf05ae 0x36c20482790222 0x210243ac2b90d9a)))) (q (q (q (w 0x1ee441b8c4d063a 0xae436680db10ea 0x21d62ae85f08d9b 0x240a45ec2d71665) (w 0x1d7c383c4750e0e 0x2d640a14a2f92ca 0x31745174b5988d6 0x28be22886cd043e)) (q (w 0x297a019c0330375 0x178c43341bb85ae 0x297e5b6873a90cf 0x201a5f0c55d0bed) (w 0x328e2ae872f15ea 0x328c2f885e114bd 0x28bc22886cd043e 0x20dc4f882a888a3))) (q (q (w 0x87c4f8c2790222 0x114615c84510d9a 0x1b34411876f05c1 0x309a10fc451043e) (w 0x41c15442e18386 0x190c410445184f2 0x1b52366c04d043e 0x1b562148427069a)) (q (w 0xa4414982d10345 0x297e050820a945f 0x328e13682670415 0x102446d87cd0d05) (w 0x1f4c10f860d0572 0xefc5eb86d9009a 0x1343e982b90812 0x2082341c82b03ae)))))))) (q (q (q (q (q (q (q (w 0x1dac27f46d9809a 0x13410f86d9020e 0xc0c64246838d06 0x168c18a86368db3) (w 0xc5448446378bce 0x188c17484870b16 0x180425480f109da 0x12c43b589ab00fe)) (q (w 0xba2243c8031042 0xbf441042e98952 0x1cdc366876b090e 0x12c4026821f0d06) (w 0x12a4342882085fb 0x1b343b582fd031a 0x22820c6c04d043e 0x163443d42fd84ca))) (q (q (w 0x1a1609486b6890f 0x162c31582c918e5 0x1a1426384bd0ef6 0x6343668439083e) (w 0x87c25486831006 0x107c5414683809a 0x293425881290872 0xb6a342c0db0812)) (q (w 0x1a1441542db842a 0xae40c686cd0222 0x1a1610f864d031b 0x1ade08c811d0de5) (w 0x16ea366c34b13b1 0x17e454347cd8642 0x10241a884f50516 0x20ae59b82e88517)))) (q (q (q (w 0xba2484cb6b0e75 0x27b24eccb370e3e 0x172c2fb855d0952 0x242639d890908d6) (w 0x1a144848af513b1 0xa42484c21f031a 0x2efc28c48999132 0x247431381990ba6)) (q (w 0x20dc40382c90aba 0x276606d84a903b2 0x27642f08c91143d 0xae44848a710962) (w 0x87e342818d043e 0x1cbc43a85cb05c5 0x1cc438f82b90516 0xb8e392868512ca))) (q (q (w 0x172c2fb855d13d9 0x24262548b6b08d6 0x27c2171c2e30d0a 0x21d24f8c2b90d0a) (w 0x1ebc24582c9113a 0x27c41458851106e 0xae434282e301b6 0x20dc16484748517)) (q (w 0xb8c14587b10ebe 0xa2e34289650572 0x28041a8810716b1 0xbd463442e386e2) (w 0x22765b585cb0e7e 0x1e02428c89910a1 0xb8e39082e3113a 0xb8a44cc2411141))))) (q (q (q (q (w 0x178c5b542e38516 0xb8c14587830e42 0xfbc1f384ec85c7 0xa2c1718776913b) (w 0x22862e2852485c7 0x82c30282830a21 0xb8a288caab1326 0x1e02171c28b1292)) (q (w 0x10242f88557163e 0x1e0a4a4c0db0c9e 0x25264a48409146e 0x25b4198830d0a21) (w 0x1cfc2f889af05de 0xa2c4a4864f0eea 0x9e4428451185c6 0x193c17180db10a3))) (q (q (w 0x89a171c5110b96 0xbbc634864f05de 0x172c17187750e7e 0xb8e327828b0a22) (w 0xc5417384871411 0xb8c3bb4487943e 0x2c7c3ff428b8516 0x14462358af885c7)) (q (w 0x2c7c3ff88750f09 0x1ccc06d864f0812 0x33c3a545118a22 0x1ffc60f87848e97) (w 0x102420f874b163e 0x14443ce474b8c9e 0x144614587b30e96 0x224c24589731105)))) (q (q (q (w 0x102459d879d05de 0x172c327856d0ade 0xa2e14587b30a22 0x17c2288c54b0f61) (w 0x1d2e14585410c9a 0x178c3af82f30f05 0x1d2c145854b0c9e 0xa2c3a585e30a22)) (q (w 0x193e052820a8517 0xa2c026818d0f11 0x1dac17987888e97 0x200a441c6510516) (w 0x16c29d49498aa2 0x22b444281e880b7 0x220c2aa874a915b 0x220e2aa804c8e97))) (q (q (w 0x1d2e145874b1026 0xcca4b6c54d0099 0x15143c142fd85fa 0x247441e883692e7) (w 0x26be41b8798907b 0x311a4f8c5490ff9 0x152c4064a37835a 0x125c2528a46949b)) (q (w 0x1d2c44187b694e3 0x1274313428b8516 0x295e1898a568e97 0x9ca543c4a91101) (w 0x90e05e80b50486 0x188a302c6051051 0x1efa414c58b095e 0x181431547bf8792)))))) (q (q (q (q (q (w 0x20aa302c8e90c4e 0x188a313c78d0e7e 0xe2c21447bf8f7e 0x2cde12b85fe95f3) (w 0x181259dc79311ed 0x16643b04b598952 0x2efe31387888ec3 0x2a4052825118ad)) (q (w 0x9462658b60814b 0x2ca25b0c5e51859 0x192c60a4b298aa2 0xcfe19f88c897af) (w 0x20ba464c2811825 0x2aac36f482f924a 0x69e26181a68dbf 0x12125c9c5691725))) (q (q (w 0x15ac3b044858c96 0x29612480a48ec3 0x37a471c1c111c5 0x2456340df800a) (w 0x177421a85131516 0x12b414d85d70c52 0x2a2e17d81010542 0x17dc2878b3106cd)) (q (w 0x11942e7842f079e 0x26642e584a10c46 0x27ec44f450f8c9a 0x227e2a38aa88bef) (w 0x62a464c4111191 0x11840d3418b85de 0x1bc607286f0834f 0x2f8a4fdc5691801)))) (q (q (q (w 0x121a554ca1f18ca 0x27643d244878992 0xb8e171821e93b3 0x201c4d782c9150d) (w 0x13e449f82e8935f 0x21443a1854b0f36 0x19344ec8601043e 0x20aa428c1d7135e)) (q (w 0x19344ec88510eca 0x21462a8821e9057 0x10a24d7c7ff043d 0x30bc5b546cd8d9a) (w 0x87c455873b0a96 0x206a415c6271056 0x26ba415c82b1156 0x75c41585410aba))) (q (q (w 0x60459f482b8c4e 0x1ae426d817e935f 0x14dc4ee805d049e 0x72405088671336) (w 0xb8a35cc4f90bc6 0xb8e20485410aba 0x1b324cdc9650f35 0x172c45d46cd8812)) (q (w 0x20ac45dc64d0be2 0x27b2171c62705c6 0x1dea313c603092e 0x1b34526482b8b4a) (w 0x204c34182930332 0xb8c401828b04f2 0xb8c5df87a103ae 0x154415c87888d9b))))) (q (q (q (q (w 0x15ca4ecc2891026 0x13e423c82df11c2 0x6b42a0854b101a 0x276440187890d06) (w 0xa2c3668813083e 0x5440bd42df85c6 0x135c18a8bf485c7 0x155c2d08ade8ae7)) (q (w 0x1004276468389f2 0x25c64b888ea8d9b 0x32f24ecc73310a1 0x2efc3ce82b90aa2) (w 0x320a563c2df01b6 0x1e4e25d87930032 0x21145b286b90e05 0x2b1c5ac854b0f36))) (q (q (w 0x1d0c15c85410222 0x2efc21c80db0f3a 0xa2e16f864d0516 0x87c2a088ab0e75) (w 0xa2e1458bbf0e66 0x242216fc54b043d 0xa2e5df828b0c9a 0x1ae62b4856d10c9)) (q (w 0x1ffa432c8bb0515 0x87c2b58809113e 0x307c4b288650a82 0x2efc145841f0c9a) (w 0x97412b86aa8517 0x20a42628b3a9013 0x18043218645056e 0x152c401880d1042)))) (q (q (q (w 0x6343b584390aa2 0x6361458813177e 0xd92145c9730f01 0x220c0c642b7878a) (w 0x201c2a28810831b 0x22ae2a6879a90cb 0x82a417c0f3105d 0x27c245dc2e71476)) (q (w 0x154c3ad49098aa6 0x64007834892e7 0xb2c62049f1802a 0x4745dd4a3b83da) (w 0x1b0636086d8958f 0x1acc14a819d0e9d 0x2cee20084e88d67 0x2eee07684171149))) (q (q (w 0x213a5dfc03b086d 0xc9a3d4c6010f52 0x198a427c325166e 0x3fc0b44b3780de) (w 0x307405a4bf58116 0x5fa0b5c15102d6 0x2f02600c4c70146 0x16ea609c497094a)) (q (w 0xcda60ac217041e 0x82a19bc3311132 0x6bc4a848998482 0x22c0b54c1f89f2) (w 0x1ace2ff86b282d7 0x1f742078b290d91 0xf141b347dd887e 0x190c2648aa886cf))))))) (q (q (q (q (q (q (w 0x52a554c6010bce 0x52e21f847d0cfe 0x32ba23ec27b0521 0x85418e81c50f66) (w 0x1f1c157823900d2 0xaa41558ab50266 0x19fe0888279110e 0x1a263d287430d11)) (q (w 0x1a5a33fc51f0cfe 0x71420888c90296 0x1a403782af184a 0xaac55a87c70472) (w 0x4440658279189a 0x1e5458687a48297 0x19fc28f818d0296 0x2326076895a8cff))) (q (q (w 0xa524adc4011781 0x1cea333c2d10cce 0x1c8c3e382c9150e 0x641a1467f8cfe) (w 0xd8c1ae83b3002a 0x285650a8394985b 0x2cd659a812d169d 0x12b4301841511bd)) (q (w 0xbd4328833691bf 0x11945b287c2988f 0x1d2c5e04b658c9a 0x315e2568aa88e97) (w 0x309465c83731429 0x34406b80cf0262 0x9e408882ab0196 0x309250acc4d060a)))) (q (q (q (w 0xc1450a813700d2 0x1eec2aa8c4d0556 0x44406880d71042 0x313250ac0cb04f2) (w 0x179c300864313be 0x19fc28f84ad142a 0x12b43b98c4693bf 0x15c24efc9df161a)) (q (w 0x10e44ef87ed08da 0x54c00c4571831a 0x33c5b2857093bf 0x135c5fb467f8cfe) (w 0x219c39f44d78b42 0x23a43b8874a942b 0x18043a9863709ae 0x63433f87ed0c82))) (q (q (w 0x15c634484d78ae2 0x19e0c183ff00cd 0x3820c1c5710e75 0x18de06586570ce6) (w 0x19ce31b8027051d 0x315a33fc41118e1 0x6342b8872b0e3e 0x98438041838306)) (q (w 0x1a2604d80b48ae3 0x1d2e0c184671915 0x105c5768ac90ded 0x60c23380f5114a) (w 0x1d2e3a58183023a 0x19ce13c86730f8d 0x1dc63a5818d0fd9 0x2752564c86911f1))))) (q (q (q (q (w 0x177a4eac4070b86 0x65c1d98b65882a 0xc545f14bf7832a 0x2cfc3804c478c02) (w 0x31c6469853a98d3 0x1cc2187c30f1671 0x319c3314c73913e 0xaaa641c0d101ae)) (q (w 0x311c31d4c85984a 0xc0c64186a8996b 0xbe40998137060a 0x320e13c8111189a) (w 0x2eaa65ec27f184d 0x10545c64bab868e 0xd0c2174b8d88ce 0x3a43a883b3002a))) (q (q (w 0x13c431385d501f2 0x128423389ed0f86 0x333e233818e8c4f 0x30c2187c5a5061d) (w 0x276c53f8aff081e 0x62e0c587a499b3 0x224c0d685d70531 0x119c45c489385de)) (q (w 0x128430087bf19bb 0x101c5fd8a1e99bf 0xc0406784350b9e 0x287e0888c4d0f8e) (w 0x21a25fdc4a10d39 0x3204434c8f90602 0x333c3134ce18222 0xecc1a346278942)))) (q (q (q (w 0x33962a5878299c7 0x110a621c4c51885 0x162c5e04ce78962 0x339c6704ce98c46) (w 0xd2c50f4ce18222 0x20962df882499cf 0x1b62675caab0e85 0x33b6194832504ba)) (q (w 0x282e5308a0b02d1 0x7be25681ef104d 0x21762cc837710b9 0x146a4fbc9f70b6d) (w 0x6f44a24cef8bb2 0x1f761b687dc928b 0x6440c98c2b0035 0x30ae00b800d0026))) (q (q (w 0xb12089c11303fd 0x213415583050606 0x33c654587a483ff 0xe5c1c8802306b5) (w 0xefc023894c86b7 0x31662088c58929b 0x33ce1b883a90c6e 0x196a042c08502d1)) (q (w 0x3166039866d18b2 0x10ee1b5843b18e1 0xe441cb802318b1 0x8e06583710752) (w 0x22a262cc37119c1 0x1da428281990696 0x18a627a86290af2 0x14523b4c1830e61)))))) (q (q (q (q (q (w 0x1e32454c3c9078a 0x1e0c638c37119c2 0x3374390428b8516 0x1e3430087bf0516) (w 0x2e340b6428b8942 0x12845d7858b199e 0xa2c63887210f1a 0x190c3c6428b8aaa)) (q (w 0x27b2145c7830516 0x1efe25086010c86 0x27b63218c4717b9 0x1cea5eec415125d) (w 0x1944313467d8cfa 0x189c3df87ba8c4f 0x2c3439d462788ce 0x29ea313c6270e4a))) (q (q (w 0x217c2bc82c919ce 0xbf242fc4a1175e 0x217c17ec77305ea 0x217e2508c4d0602) (w 0x217a3ecc7d919c1 0x2c340c5485f8ca2 0xa2c586880710be 0x1eea0c5c9090c4e)) (q (w 0x276a0c5c18b17f6 0x2ca435346279472 0xa944e889db081e 0x198c0898ace90bf) (w 0x28e618186d90d4a 0x206c42e885f13f9 0x175416481ee90bf 0x28ac07a88a50ce6)))) (q (q (q (w 0xea4065818d10be 0x15d40a0467388ce 0xdc43138aed020e 0x217c233818d0cfa) (w 0x119c3df86730196 0x5043df88068283 0x165c639414188ce 0x1cec32184c9196a)) (q (w 0x50438f872f0942 0x15d607489a68283 0x1e920a0c9090281 0x1bc54f46738fb2) (w 0x34406b86628f7f 0xc7417c82910db2 0x269e1d48c8304f2 0x12b417d81010c51))) (q (q (w 0x269c5fd881a8c53 0x62c06581411212 0x269e3218c588317 0x18a64d386290f49) (w 0x62c314860110bd 0x62e48481410196 0x62e0c58c4d0281 0x62c314cbfb19e1)) (q (w 0xb243218a1e8317 0x217e25088071102 0xf3c42f85f70f31 0x190c440822b0b26) (w 0x62c40384a1175e 0xbf43dd41418282 0xa3c0138cf28317 0x2bb217ec2790f8e))))) (q (q (q (q (w 0x119c6678b8d185a 0xbf22c9c4a10c86 0x12840c688810592 0x1bdc03c8be485fb) (w 0x119c07a8bbb102a 0xbf625082fd0e76 0x5461683b31755 0x333c5c680e901f2)) (q (w 0x128432184670b26 0x5022c9cbaf0b16 0xbf62aa828b05fa 0x217e47c82a50a55) (w 0x1e9445281ad17f9 0x6342c984670cfa 0x269e145814105fa 0x16d2449c6511125))) (q (q (w 0x18ec2cb89fd974a 0x15e445d83150992 0x1cec5d7864310de 0x269c391871f0942) (w 0x62a17ec54d05fa 0x300c6268ce10602 0x1bc1cb418b8942 0x62a437c65b07fa)) (q (w 0x224c3dd418b86e2 0x300c1b88ce10ce6 0x50417e818b0942 0x28ea0a0c5550516) (w 0x1bc1ca418b84f6 0x1a9c43786da8517 0x103c2b583e5096a 0x250406588f90886)))) (q (q (q (w 0x29fc1b881110752 0xbf62aa82fd0ce7 0x2042437c64319bd 0x2982449c2fd17f6) (w 0x32a245dc1ef0baa 0x24bc31d84ed07d6 0x1d7c4f684c9188e 0x224c5d7858b0c86)) (q (w 0xbf440882fd0942 0x224e25e8ca885fb 0x256629a89590a6d 0x110a16ec29705b9) (w 0x21bc3a547dd8fba 0x7ba437c2fd0306 0x179c5ed41ef8baa 0x128445d49a78c02))) (q (q (w 0x21bc080886f05f6 0x60c2c9874a90df 0xbf6545886f05fa 0x67435082cb051d) (w 0xbe40e28c250d2e 0x239451582a9022a 0xb2452e459384f2 0x1164226474b8666)) (q (w 0x23443d9486f8826 0x194c2f948bb8f3a 0x28ee2038456943f 0x15ae2b6856b1771) (w 0x23422b6cb930c31 0x283431b4a618af2 0x2cea54fc0cb0cba 0xf744394b3b898e))))))))) (q (q (q (q (q (q (q (q (w 0x17c0e7487395a6 0x2c5a02fc5370a6a 0x91c4e74b178992 0x20fe321883e848f) (w 0xd444e7c54714f5 0x2eae24b84ea971b 0x2ee63d582fd0f59 0x2abe09b8aaf072d)) (q (w 0x125c2f688dd1505 0x17a45eb4a8391be 0x188c5278cb497b7 0x2eac23385550ea6) (w 0x2a0c27683f90c06 0x2a0c23387ed092e 0x2c843cc46239756 0x93c18b4a4f9226))) (q (q (w 0x6540cb85de9507 0x1e540c6879697cb 0x300e17e877c97f7 0x311e17e818d0ddd) (w 0x1dfa638c35114f5 0x15e44614c73831a 0x31ac164862b0852 0x31ce639877c9187)) (q (w 0x320e3ab818d0ea5 0x32d654b818d1781 0x17ac22685d90a7d 0x337e2ec844c99bb) (w 0xe22521c5e91485 0x5b2670c3e7002a 0x77a673c497094a 0x125c32884ef19c2)))) (q (q (q (w 0x339a678c461094a 0x77a678ccf1097e 0x33c467384bf06fe 0x7cc0b64ce788c2) (w 0x12e4328818f05ea 0x339c328846109d6 0xecc1a188d699cf 0x30745e080150032)) (q (w 0x12fc5a24cf18806 0x33ce25c8baa968b 0x194423082f503e5 0x7cc1d982f283e7) (w 0x1184673865119e6 0x13bc1f381de83e7 0x194423081f3097e 0x7ce24d8bdc83bf))) (q (q (w 0xbce2d0837f1791 0x2f262c1857b1881 0x7e09b801f0265 0xdee0e1837b129d) (w 0x2c8e5918a650d49 0x1e7a5eec6d90645 0x14d23cfc5e90982 0x339e2f184f90aae)) (q (w 0xc9a58dc1011635 0x11c6134cf394da 0xab400f813704fe 0x309e5168cf30552) (w 0x33d61a283470899 0x33de180879f0ded 0x17542f78ae10899 0xc8c18086390c76))))) (q (q (q (q (w 0x179437b84c10c8e 0x1343d645ef88be 0x12f43114cf99772 0x1aac375858899f7) (w 0x17f42fd8b928b13 0x1bae2648ac88d57 0x2232564c97f0661 0xd44674cfd9582)) (q (w 0x1704530851c919f 0xb4c14a82910332 0x1e5c17e8bfa94c3 0x33fe24c83b297f7) (w 0x320e2878b611905 0x27ae0cb819313d5 0x2ede0c88195176d 0x78c11f808104e9))) (q (q (w 0x64c0c8801303f6 0x5c2f7423f8402 0x9d61698013001a 0x17be12a82611855) (w 0x1ca43b7873f04ea 0x1bcc23186cb176e 0x9d6009800d002e 0x1dca365c55b0dd1)) (q (w 0x1574374427584ea 0x165c3238b2a9a03 0x1bba681c301113e 0x1dbc0c686411752) (w 0x15743768d031746 0x1bcc39f85ef047e 0x2edc39482750eae 0x1c7c37b85e10a3e)))) (q (q (q (w 0x1dac0068013002e 0x64c0098866847f 0x8fc3af86e9032e 0x5c38f876b04ea) (w 0x1ba211fc013001a 0x9d6009800d002e 0x79a2f7c41317c9 0x6c0c981910102)) (q (w 0x3400b85551686 0x5c00686e90026 0x17ac29b85970026 0x2ede2018b409753) (w 0x2ea60c981971751 0x1d7a67fc4a719fd 0x4c2944ba99752 0x13a2294c1970326))) (q (q (w 0x179c3b94d038946 0x1bcc5d485291a0b 0x5c009800d0ebe 0x2ea62ac86e88a53) (w 0x341e009800d002e 0xa7a684c4a3085d 0xb2416987431146 0x2e4a685c191032a)) (q (w 0xc0419182a70466 0x17042fc85fb0c7e 0x1d34532861b0c3a 0x1bdc2f38c470ede) (w 0x1d7c0068013002e 0x103c238843c9a1b 0xef61de86109a1f 0x156437688971949)))))) (q (q (q (q (q (w 0x4c00680170e7e 0x18463b2874d0a82 0x202c2bd85b306b5 0x13468583230c22) (w 0x1d341de86c90d7e 0x179c29f836b1a1e 0x64c0cb875f0dee 0x4c623876f0a82)) (q (w 0x1afe3b2800d002e 0x5fc08386a70885 0xc041ec87650e9a 0x343468783bd0d7e) (w 0x14fc1b583ef07e6 0x65c0c986f70bce 0x311c3b78d0b0ebe 0x13400680170026))) (q (q (w 0x1bcc29483d90a82 0xfbe009800d002e 0xfbc47b8d050a7d 0x1d7c0cb81930eae) (w 0x2e3c3b743ef8026 0x17be30085ee8d7f 0x343778b4d0ded 0x21da44bc013002e)) (q (w 0x146c3ad4b4d8baa 0x13a41fc82b711ce 0x2e841d983d319fe 0xdac0cb819108c2) (w 0x215c37b84d5083e 0x27ac1bf88970872 0x341f7875f0bd6 0x12ca1e9c0170026)))) (q (q (q (w 0x130452143ef90c6 0x3442b89ee8967 0x1d6a431c4610872 0x16d439f857b0ab2) (w 0x5c43186f6912f 0xeca431c013001a 0x27ae27784eb078e 0xf4c0098ae110c5)) (q (w 0x150444b48638a52 0x290e3038bf6912f 0x16dc40585fb0c21 0x341c376857b1386) (w 0x5c44b83fd07f6 0x165c2a08013001a 0x311c026876f1a16 0x15041e988630eae))) (q (q (w 0x3400b86f30a52 0x10da1e9c75f0026 0x6545d84529946a 0x64428b46118322) (w 0x15ec3b74863832e 0x3400b8013188e 0xf9408986c8912f 0x16fc2fd89db087a)) (q (w 0x225c53d861906aa 0x1d3427a889f1582 0x13468583710eca 0x4c623876f0a9a) (w 0x1652089c00d002e 0x1d6c431851906ba 0x65c0c881fb0226 0x311c2a6804d0dde))))) (q (q (q (q (w 0x44e00680170026 0x2a2421e83e50d4d 0x16f42df85fb077a 0x1d943a686190c3a) (w 0x311c3b7854d06e2 0x218e00680170026 0x122c258846709d1 0x16f42e1861b087a)) (q (w 0xd2c1c883f90a4a 0x342c43185790a36 0x1bbc3ad81970322 0x311c3b7854d009a) (w 0xdc400680170026 0x146c1a583910b5a 0x6443ad88630af2 0x1346858371032e))) (q (q (w 0xf4c623876f0a9a 0x3400b86f3047e 0x157a431c71f0026 0x1bcc089886309f6) (w 0x17b4009800d002e 0x8fc38f83d30a3e 0xd2c28185288227 0x14a65698aca8a07)) (q (w 0x2f922f7c5e90bdd 0x186c37b85f90bd2 0x1f1c06784310916 0x1bbc22e84131a16) (w 0x1afc0098017001a 0x4c00b800d0dde 0x3400b86f30df2 0x18443a146bf8026)))) (q (q (q (w 0x3400b86ef0d7e 0x24943a146118026 0x1afc07987428d7f 0x13441d946bf8e3e) (w 0x4c61e48638996 0x93244bc3a30a3e 0x93613c80d501ba 0x47c1e98461112d)) (q (w 0x804103831709aa 0x5c11f81130df2 0x225e38f8013001a 0x135451183891811) (w 0x3437c85e910ae 0x93251ac013002e 0x1bda544c8e50386 0x225c1d1851f146a))) (q (q (w 0x1c7c11f83d30226 0x225e009800d002e 0x17a41f983f51815 0xecc1c48250946b) (w 0x28d40bf4acb8026 0xc0437b88631596 0x218e009800d002e 0x18443a68a890f8d)) (q (w 0x1afc44b885710c6 0xf4c28f81130df2 0x4c0068017047e 0x23741d9423f8e3e) (w 0x2644228844e87a7 0x33dc25483d3097e 0x5c009800d08c2 0x114606a867a87a7))))))) (q (q (q (q (q (q (w 0x8fc16983d30edd 0x44c37c88970d7e 0x3400b86f30e3e 0xdd429541138026) (w 0xfcc1c4423f8386 0x1184261817f089e 0xf4e38f851f0026 0x5c422789910711)) (q (w 0x4c28f815907a6 0x2b941f9817887a7 0x1be41e984c3089e 0x5c009871f10ae) (w 0x1c7c37c8461001a 0xf4e009800d002e 0x1be41e98461027d 0x4c006871f10ae))) (q (q (w 0x9c461543d3802e 0x1c7c39f83d3015a 0x322c38f40ad8226 0x1c7a1e9c71f08ce) (w 0x1dca308c11316da 0x1c7c2348113116a 0x10440dd8bcc8cf7 0xdc44ed84430b7e)) (q (w 0xaa415583a90382 0x19ec3ea81410ede 0x1d34009800d002e 0x9e428f83190eca) (w 0x44c05683d3020e 0x265400d41418a82 0x22b41b8827100c6 0x5c2a6873f03c6)))) (q (q (q (w 0x64c0c88013001a 0x1daa0ddc113040e 0x2b40a081bb0c22 0x6ee62e86ec8283) (w 0x5c30885410aba 0x6343b78013001a 0x5043a980ad04ea 0x5043a9896d0ed6)) (q (w 0xf9c1c440ad815a 0x9d649584268283 0x1afa308cab30225 0x2bd437b40ad815a) (w 0x1c7c009800d002e 0x130456d89ea8cf7 0xc4437546bf88c2 0x1bbc1e9810710af))) (q (q (w 0x192c35f875712da 0x15341b7871f0226 0x5c006867b0faa 0x4c05683d90712) (w 0x262a056c7730a3e 0x16541e9c1970322 0x324c09c467b8a2e 0x6545e946bf8266)) (q (w 0xdb4221471f8322 0x6440fd867a90c7 0x225e680867b832e 0x146a456c2c9106d) (w 0x16d42d08579185a 0xeb41d38a42916b 0x6442cb88b49317 0x160441648b5832e))))) (q (q (q (q (w 0x128c21b49eb869a 0x25de2608976946b 0x290e2268141137d 0x14dc29d8b6f1365) (w 0x178c10081970326 0x3400b86cb08be 0x64c0cb8a150026 0x87c3a942018026)) (q (w 0x1d9460789990eae 0x1bec2a186470bc2 0x3400b873f0402 0x1d6a100c7730026) (w 0x3400b8201112e 0x25ca100cc830026 0x13aa10fc5410cf6 0x108c30e46cb892a))) (q (q (w 0xaa412b8c94912f 0x5ec1808323195a 0x11141a9829d02ae 0x1d943a681951682) (w 0x16541e484c10ea6 0xd2c28d860d03f6 0x17a45f281970322 0x17e42df84290ee6)) (q (w 0x2aac40586190b82 0x55e3a98c7d0eb6 0x1a40cac3fb067d 0xdac1ca839100de) (w 0x11162038765181a 0xaa40238b370db1 0x111408381350556 0x10342e387650e9a)))) (q (q (q (w 0x13b2222c34b0852 0x111432a84c3056e 0x55c2bc85830a36 0x64413a848b091e) (w 0x80418c860d032e 0x1d4c63e875b001a 0x55c067892482af 0x1d1c1768cea82af)) (q (w 0x2aaa0abc28902ae 0x21fa0abc1570592 0x15ec2e28b5d0846 0x1dbc17d8cea8323) (w 0x1f520abc28902ae 0x5c00682010aaa 0x128c58d42b78026 0x184415b8157088b))) (q (q (w 0x13438f86ee82af 0x55c3ab8c47043e 0x5c00682010faa 0x2441d941578026) (w 0x7cc2518c0102d2 0x1dcc18080cf0dde 0x49c62687c7106e 0x311c3b782d30872)) (q (w 0x4a400680170026 0xbfc169895f0036 0x1bcc089820703f6 0x55c3948c470ede) (w 0x5c00682010faa 0x152462c401b8026 0x4c10087d5015a 0x1dcc325800d002e)))))) (q (q (q (q (q (w 0x227447b41fb8036 0x1d6c4c588b4840f 0x1dbc2aa85b50af6 0x165c10087d5188e) (w 0x192c25182070a7e 0x7ec3af85e70872 0x5c009800d0036 0x64e0c981970ee6)) (q (w 0x64c1fc84c918f5 0x6e00d87730c96 0x64e24f84950765 0x1f5400d88830ea5) (w 0x5c00680130402 0x2c7c14689c48037 0xd4443f8c7d0b86 0x1f5415b81570e52))) (q (q (w 0x4c00b800d0402 0x1ba42ac867a832f 0x343b781970eb6 0x1f1a0cbc013002e) (w 0x55c394864b1992 0x36c0098017001a 0x28fc0cb86fb015a 0x55c394801b0df2)) (q (w 0x65e00b800d0026 0xb241698a870edd 0x1bcc08980db0f8e 0x55c3948753032e) (w 0x65e0098017001a 0x11643e380cf0a59 0x1dbc37982d30826 0x6c37c81970bde)))) (q (q (q (w 0x3400981570e52 0x17a45214157802e 0x21b20fdc64b0982 0x11640fd837f0326) (w 0x17a4260886f0826 0x3400d86f9032e 0x1dcc0ab8013002e 0x179422f844c801b)) (q (w 0x118408f88ae8037 0x1304322883e82af 0x64e00683ab0dee 0x2c7c0cbcba91519) (w 0x7ec0c8819683f7 0xd141d883490a76 0x6f400683a50756 0x36401641918b8e))) (q (q (w 0x21c0d0835300de 0x1aa4337868d0cc6 0xebc0e181c10cc2 0x9fc48a81910df6) (w 0xab415485c704f2 0x30340838847145a 0xd1419c86e70bd2 0x32b437b800d068e)) (q (w 0x116438486ef0302 0x1f540c986f508c2 0x341a283470036 0x21e2f486f6805b) (w 0xd1c1a2802d089a 0x1ba2016c4c3001a 0x18642bc851b035a 0xd242cb863f0bf2))))) (q (q (q (q (w 0x186a0c8c00d0686 0x160c355888d091a 0x16e42db83b707f6 0x2a3441b87290322) (w 0xc14181855518fa 0x6c23087d50e12 0x21bc67a86f50dde 0x21c37b84c10f3e)) (q (w 0xb4180831d063e 0xd141d883390dce 0x341a383a50756 0x33b416a86d88037) (w 0x1b9c180879f0dea 0x36409b80690cc6 0x3034083813301a6 0x1184384801b068e))) (q (q (w 0x130443786ef19ea 0xce42f4800d068a 0x2a1c16686f4805b 0x97412b82c90d4a) (w 0x19740168327064a 0x34c06c813700d2 0x1bbc23087090266 0x30344378cf5020e)) (q (w 0xd1419c86e70982 0x17a400d800d068e 0xb668088cc8037 0x27aa00dc01b0ded) (w 0xfec1f74087891e 0x364331419187fa 0x92c2d5419381a6 0x2a320cbc53b0a6a)))) (q (q (q (w 0x116421741fb8dfe 0x6c5ea8a468403 0x341d883ab074a 0x23c0b0401b8dee) (w 0xb5c0cd8cc4840f 0x122c547421f870e 0x2a3423c86e88497 0xec42a585510df6)) (q (w 0x341d283ab0686 0x1c2413b894a856f 0x23c40de89690c5a 0x178c2ad8535032e) (w 0xd1c1a2834910ce 0x6c54b82b90dde 0x341d883a50756 0xc9e15b82890dce))) (q (q (w 0xd3c088837b19b1 0x15ec27a850506aa 0xce45bf855d0dda 0x278438483270df6) (w 0x6c54b82b90dde 0x1b9c1d883a50756 0xd0c1a382b70512 0x143c37b86f5001a)) (q (w 0xa2437382b90dde 0xeac00d8a97056e 0xade00683b1074a 0x15e42bd8b091519) (w 0xade15b86e8864f 0x8b428d82231369 0xd0c1a4802c8767 0xeac00d8a97031a)))))))) (q (q (q (q (q (q (q (w 0x6ec00683b1074a 0x2a5c0c686f50a96 0xec41d283ab0036 0xa34491402d801a) (w 0x6ee1a88b1f0a16 0x102415b87290aa2 0x1bd401686fb064e 0xe9400d8a97031a)) (q (w 0x341d883430756 0x2a342ab88cc851b 0xd2401686fb051a 0x6c54b818d0686) (w 0x341d883a50756 0xa362328d08805b 0xd0c1a3802d0dde 0x31640a5402d801a))) (q (q (w 0x7ec46842b78c96 0xa542e081991386 0x1bda0fdc2d30522 0x33c0fd8a47056e) (w 0xd0c1a484a3086a 0x155402686ef068e 0x6c54b8c470dea 0x341d883a50756)) (q (w 0x7ee384802d0faa 0x1bbc1a3824b1215 0x311c37a8555009a 0xe941d5801b152e) (w 0x1bb401687d50762 0x92e006834308f2 0x8e41b6881d0389 0x211c1df89410556)))) (q (q (q (w 0x16fc2fd8ac10222 0x1bb412585c10b7a 0xce437386fb08f2 0x311c37a85550686) (w 0xe941d5801b152e 0xb43ea800d0762 0x7ec39486730dd2 0xeac00d8a970aaa)) (q (w 0x1f5400683b1074a 0x10f20e2c709005a 0x32220fdc40f194e 0x13437781c508ce) (w 0x2a5c01687d50aaa 0xec41d283ab0036 0x1bbc251800d0686 0x6c54b8555009a))) (q (q (w 0x341d883a50756 0x28d200dc02d0faa 0x12e41c9402d88ce 0x92e2df8440838b) (w 0x2eaa15bc60716c9 0x16fc46d43278c86 0x3ec14d43398c2e 0x1e403f86f8868f)) (q (w 0xe96068865a8693 0x292a1d8c6470e91 0x208a1dbc4010806 0x13d4283857b0a1e) (w 0x271c40888070a82 0x17d42e783cc887b 0x6ac0cc8101087a 0x2c9c66c443d835a))))) (q (q (q (q (w 0x123e088854709ea 0x1e943f684650879 0x2efa21ec78d1042 0xfb405944b9807e) (w 0x3e45aa43ed817a 0x50c2ba813e8a0f 0x11a41e1c5070786 0x1eea283c78d1042)) (q (w 0x1dcc16482d302ca 0x144c42c882311aa 0x6a42e78199086a 0xb4c23a87ba82cb) (w 0x12b441188d50592 0x5960cc877302ca 0x594403837b091d 0x206c14980cf01ae))) (q (q (w 0x9e461781990fb6 0x5964cc873b1116 0x1eea247c2c911a9 0x1e3428381650ca6) (w 0x17044e145139042 0x48c09286f68aeb 0xb4c32688228bdf 0x144c0b2819911aa)) (q (w 0x208421e878d0a0e 0x6b43c641658fda 0x33c0cc8886887b 0x1fb221ec43d0f4a) (w 0x1fb422c843d0312 0x16e02d8ab68313 0x10f6255849b001d 0x141e2f5837f1345)))) (q (q (q (w 0xf32111c22302d1 0x2062289c03f0826 0x144a308c81110ca 0x1844403451388b2) (w 0x18442618aa68c23 0xfc1a581990ee6 0x5940c48513085a 0xfe01f85ef0fda)) (q (w 0x122c2568bf91045 0x283c2098199085e 0x5940c48807007e 0xfe3f684590fda) (w 0x62610c82130651 0x84e034810d026d 0xcb408082650dbd 0x6943b9885b0fda))) (q (q (w 0x22f446a451385da 0xc6440d8c4d0556 0xbf441182790222 0x1fb428987a50332) (w 0x1e340b2803f0ff6 0x11c41b68b188a27 0x4044ea843f0882 0x15ec403462d8916)) (q (w 0x185446a87a5035a 0x1e3417e88230332 0x16f40d68a528cf7 0x66446a86190f4a) (w 0x201c53e862c8d57 0x1aac16987a5035a 0xbf441181990cf6 0x1e92316c78d0222)))))) (q (q (q (q (q (w 0x286c63f8807035a 0x19dc55a467b8332 0x28ac156804f071a 0x37a355c1111902) (w 0x84c331869714fe 0xc1418e86d90d42 0x182355c3550d56 0xaac1df8305195e)) (q (w 0x147c2e285c30552 0x201c40d86110a12 0x211c1b68bb2877f 0x24ac30d84410bf6) (w 0x161c2c283bf0d56 0x206c14481ad100e 0x299408881990fb6 0x1eec3c6862d0cf6))) (q (q (w 0x1fec17e88230a26 0xefe0b287ed007e 0xefa284c2790f89 0x14243d281ad141e) (w 0xbf441185130f76 0x59401f87fb0fda 0x38a01fc78d0332 0x46338ab501be)) (q (w 0x1a8433c869700c2 0xc1418182ab0db2 0x24ca000c1110552 0x119c1e140e380a2) (w 0x58c15f816882cb 0x1fb40b2878c857f 0xaa201fc03f0e76 0xfec30941659996)))) (q (q (q (w 0xf0e2668c2c877f 0x10c2016c0f50059 0x2d1a266c41701de 0x14bc67342ef85de) (w 0x30fa289c4f9185e 0x27343c5452f8986 0x11ac0a1813f01d2 0x1bd408e85858a1e)) (q (w 0x161e28780f901d2 0x161408c89cd0289 0x1616287846b0b0e 0x51421880351421) (w 0x161e251802d1606 0x161628785850f15 0x12041f483c71981 0x12061ae8b7687d3))) (q (q (w 0x184620184011981 0x33d2309c6470f49 0x18b655381250246 0x1dd233dc4c309d5) (w 0x2e92355c647120a 0x152c4cd46df8916 0x1bbe08f84568dcf 0x145c28c83cf119d)) (q (w 0x15ec4e746f3835e 0x1e843248cc68deb 0x240c13287748def 0x19243a186f712fe) (w 0x1b9c15c46498f42 0x5440be42b98f3a 0x1bde0a88cc08dcf 0x1dd2324c6490f49))))) (q (q (q (q (w 0xe2237cc5150ab2 0x197237fcadb16a6 0x4fa384c06f00d2 0x1e54074800b158e) (w 0x2e5e387a1009a 0xaac154869700c1 0x1c7e2838c4881d3 0x91c09b81810f1d)) (q (w 0x1e642ac810718ea 0x337429a844f00e2 0xfac1f3870311b6 0x104c66086110f2a) (w 0x1c7c20385d90832 0x122c2f584e309be 0x91e39183c707d2 0x1e5c02684a30f29))) (q (q (w 0x91e2aa82470e3f 0x1343cb85eb10ed 0x330424a84830f2a 0x120e1238555078e) (w 0x17f412c825f19f9 0x242c2dd85bd0bf6 0x307c1d542598af6 0x1e5c02687950016)) (q (w 0x14e429a81cb0bd6 0x9643cc84f90ab2 0xfe43a1879d0f22 0x1c0c1f383eb07b2) (w 0x137c24187750802 0x12a43d185550916 0x257431f400b848e 0x9661b7833a848f)))) (q (q (q (w 0x1e9412fc8431071 0x12646608ce107d6 0x2c1e383e909c6 0x2e2aa871f09be) (w 0x1c0c1d5c1111089 0x19243c784990c22 0x2c3d08bc70e46 0xfac1f3825e8907)) (q (w 0x2b6c35581408a73 0x1e5c29c8cc116a6 0x137c3d285e10906 0x1e841e383e909c6) (w 0x104c226400b8016 0x2fd21f4c5e508b6 0x7cc3ca44838592 0x1aae53b8ace8c93))) (q (q (w 0x20fa38fc1230e51 0x2541eb474d8982 0x1d603a8688812b 0x13aa3b2c07d1491) (w 0x10923b7c4ef0016 0x2d6a3b9c0d9067e 0x3e4502481d870a 0x20e6325876e81f3)) (q (w 0x3d409e483f8982 0x13dc062834490b3 0x20721a2c3e90f92 0x127c66043e9824a) (w 0x1c7e092871e89ef 0xe423e4c2150a15 0xd2c1b5881d96a2 0xdac092844e90cb))))))) (q (q (q (w 0x28c37b48678722 0x1dd237bc17f02f6 0x26c05c488b9946 0x9bc4bf891a913b) (w 0x317c391426984d2 0x181c55c48af86d6 0x22f61b18a84916b 0x18e45f1824f118d)) (q (w 0x236e32188cf8c02 0x116c59883451545 0x4945c543458826 0x1b2638486c888b7) (w 0x226227bc49509ed 0x112431f48f18582 0x93c2d54447888e 0xe41e88364920b))) (q (w 0x1e642bd8a4e8073 0xd442bd8b2087a3 0xe9606b83a4922b 0x21ca48dc11f0285) (w 0x87444c487387b6 0x844434899857a 0x492c95501ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150187984052327204899622249398297),(3,1805979735667294212),(5,121510062096436),(6,163),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,9798992004),(15,17593863946245),(17,3837386685927330611216),(22,14295793817),(23,936845489248256133),(25,574473093641755076055350427813),(28,14228693133),(31,17047003220),(38,66527433515093),(45,74357498236005667501834391),(47,74357719601440902301991080),(48,1324114369768120326),(51,10625792999303070023687),(58,936832844864520327),(66,120958896734221),(67,8389304397),(68,1207024626471903236),(74,8707854109071898083461),(76,6678482521300979605589),(82,9076838540038198648975),(86,10939588632),(101,67),(102,14429888659),(111,161635055099923),(113,756695457309319305),(116,1765467132377874438),(124,7969952822022145908869),(133,95119098388615),(135,68726724976693),(137,12886237208),(160,126457864577158),(165,459414994304573460),(169,1126021967399051411),(171,14430027929),(178,3910998007541037105174),(181,698140965102223493),(182,119860593524904),(187,104466155225230),(193,1139537711398584407),(195,32040223829836485148057604),(196,59927746158624),(197,30225580753349873957486598),(198,16979255381),(199,140752254075087),(200,3911137635074820415554),(201,14942245541958624911366),(202,32039670540123508146487300),(203,76775866388575340004491462),(207,1315079681447600132),(208,1315106070263595045),(209,1315106069726666756),(211,127008022741145),(216,12148121733),(219,71335183677961894102401192),(220,8412530547011919970436),(221,37782916828106975261376565),(226,9076784491345179459719),(231,95668787273862),(232,2150158270771006118245676999884844),(233,126455716831366),(234,454910297111961625),(235,55531176370196),(236,454911396824915993),(239,139102650900633),(247,9335079439124223459476),(249,17114554581),(251,32040039506528529723940908),(253,563009333156831302),(255,262474118335216239175805353990),(256,990910129817403588),(258,57180980633668),(259,846771848037433489),(260,14610298723676822290476),(261,102266259734690),(265,2147688455),(271,68726255165485),(273,990887036851486860),(274,98967322140813),(275,9445872512250003554485),(276,8191345249715840270484),(278,130306893258900),(285,2028404388097684947838993942331398),(287,60480119693319),(289,62871226944396526168932488),(291,77078245480481431733387418),(293,67625804152854),(294,212951378866001688197838577670),(296,1148538315932745878),(300,262474421489152473253202247686),(301,292766964148019217),(303,633902377916765230322947842246),(308,8117436684477937098892),(311,869296994543485073),(314,563000536660934676),(318,468430991464464431),(325,468412848717111301),(326,136903493566660),(331,468429893160902701),(346,9408915964910768808070),(347,9408947487359716991154),(348,77380439744625822036303924),(351,76170444067904166254772364),(353,9076798001593163866135),(354,32040297616812779986280454),(355,1126004373065261234),(365,37480611406061045989883941),(366,2515281265576933626857288125284398),(367,761166618054811733),(368,2150190453584585906418744278794244),(369,122060489080982),(371,1139514621721690274),(372,140204712509602),(373,562985691710447648),(375,1067465274826399925),(377,9408884439714182652111),(380,454899300049502253),(382,139102516093015),(387,1765446242529656878),(389,140200685936802),(391,1153061706232504495),(403,1148557008100352216),(407,1153060605781328048),(411,9445872497404247769250),(412,563009333827960917),(413,32039855016569794759639046),(415,32039670540121858879045636),(416,16913375373),(417,887298196832829572),(418,9187478468785342161058),(419,959370086871089305),(420,7895967656007152246870),(429,97926828761958442332684358),(434,116561924366468),(435,125358352932996),(436,125358554259588),(445,56630687506439),(446,12027736550504854511622),(451,68727664451629),(452,126457663250566),(455,3984965149813282996233),(457,9076798002144061571207),(464,15053020595190753755202),(466,14499438108649850052614),(468,57181517570055),(469,47833118089233),(471,563016480787832917),(472,140204444451032),(473,8449626720234194182292),(475,139652608172177),(477,609133602644441523650890629287),(478,57180846399558),(479,4575269962973801226306),(481,8449613206687674122437),(486,8412688192243149996164),(488,68915413108907532127469588),(489,127558718431395),(495,59380607868976),(497,59380607868999),(500,1040450275608510599),(502,932341889620869256),(503,32040039506532928642973762),(526,140200685781134),(541,609136625549358371544742027314),(542,121510330744965),(546,14430150837),(547,77078245444445487419154622),(549,1148538865957093530),(551,999917878962077846),(552,14647097636781151133702),(554,468421095859994629),(557,9076798001593970188423),(570,1153027620096778402),(572,1040457421158785193),(574,32989308690452),(575,4612109407376003186714),(576,1031443076219510932),(577,990909025741742141),(578,1148554258918416504),(579,77380661434359820076884130),(583,12684009508),(585,70126147164355526415679568),(601,140204713033943),(604,990910679572848773),(614,990910679572979859),(619,76473081297118850762317849),(635,995412629463138356),(638,563000534983155748),(639,140204712411286),(640,3726688205987186515988),(641,534854477731978009061391564837),(643,1040450275608510671),(644,68723839246372),(647,16980582613),(648,126456722956352),(649,9187550532977523728486),(660,468430992672677956),(662,118761551708308),(663,65289927286972264288927876),(664,815235655193903188),(668,77380661294731738014687439),(670,1031423831812808851),(691,468430992672546863),(693,66527634972742),(694,309521885379608565241174507566),(696,92368640942129),(697,1148555360443424943),(698,68726255222835),(699,468418345805676589),(702,468429893161033796),(706,136903493099644),(707,972894628373274772),(708,307042076882518952194490089516),(712,138554371768492),(713,2150187988283678258526013876510766),(714,138554371571884),(719,139101174309026),(723,139654017630382),(724,131407076245678),(725,139654017433774),(759,139652406370436),(763,140754468642997),(767,14905446628856040955950),(770,9445872502353861918882),(776,981899629812654132),(777,141303955750964),(784,15089819494548301324294),(785,9445872498505503678548),(787,56630687809558),(788,139103523479604),(790,74357461301979627019059332),(792,9150611950002508628028),(795,3099161102320341663748),(797,1153061708313116862),(798,1135032458745126981),(802,1148557008704356514),(804,1148538313583001652),(807,837764099563708551),(811,1751936540138848260),(812,31435797966661147397955637),(813,1769950938648330244),(814,1787965337157812228),(815,563009333223923732),(816,1751958533056086060),(817,1823994134176776196),(818,3318039),(819,292763115857379348),(820,76171514154727767595720873),(821,792729751416569992),(824,3318029),(825,57181517570073),(826,4362461216),(827,25389877416323669033009156),(828,3318037),(829,140752254075095),(830,1143996224605945880),(831,6308945939),(833,1148554809681158351),(834,9482387620504831451221),(836,936828446482432135),(837,3350817),(839,3219749),(840,3252517),(842,3186983),(844,3252519),(845,141303955292224),(846,140204712952028),(847,3350823),(848,1769972931565568044),(849,14352044320389790793794),(850,1783483730447679532),(851,3911137635074283503682),(852,1819512527466643500),(853,468430992672440327),(856,32038895677780574549164076),(857,8194355953691415560143200380420102),(859,864775251229179968),(860,125351507066965),(861,57180980633648),(862,1463728156904374316),(863,1787965338097491988),(864,1463728157374275628),(866,14794766178158820032578),(867,14942340130748496445506),(868,262470492037476332790977019913),(869,1153043565096141013),(870,1153043565163176081),(871,684626312559992856),(873,6678482547141717557264),(874,307041169597790880169370075156),(875,3318109),(876,1819512527936544812),(879,140752387285073),(880,3318111),(881,56631157776409),(883,122060489080974),(884,92368775725188),(885,633902376145346312359803142166),(886,1026900988382969956),(887,9076798001593970114713),(888,122060555886739),(889,9298203974172413337733),(890,68726389776452),(891,67102910115976888007663668),(892,71335146784473747757105204),(893,1035908187637710950),(895,631423777459952433327488295118),(899,140750441750690),(900,1787965337627672585),(906,1026920230843105380),(910,139102651064468),(911,968372886065676340),(915,1121515618052923526),(916,810728206269186100),(922,35738288857105),(926,990910679572062229),(928,16980476097),(930,1002768005627685544232784904196),(932,140754602918104),(933,9445867978961011998827),(934,1148557008637190350),(935,2150098844208105591415719610859524),(936,9445872495206566863053),(938,563017031013433421),(940,972870438513442949),(942,65289336752464528128409680),(944,33551491928950896100589612),(945,68726255263761),(946,936845490858893445),(947,1135026966891733116),(948,9334863232799689334808),(950,9187514495383337353363),(951,1153043564894519348),(952,1144053409076641879),(953,2150163224646857276106315481128966),(957,1117012568181407864),(963,37782916837110875511423042),(969,9408843893572164288564),(975,140204712845502),(980,1153061709319733421),(986,138554371514557),(991,468429891281559557),(993,9445872501803837989012),(994,562985691106394148),(995,4026966036),(996,3984965149812410785837),(997,139100368961689),(998,3984965138267337367585),(999,959359089875525766),(1000,563007134804484113),(1002,1116972980930379896),(1004,5192928277474739096609399801020441),(1006,32040260885476760617140228),(1011,68725584339004),(1018,1139536062198382740),(1024,490925348289396781),(1028,1842030526073356337),(1029,68726724984891),(1034,1031445275444158597),(1036,468430992873914404),(1038,8191345279399298121796),(1042,67626878091351),(1043,1139548160517644476),(1044,1153060609606852813),(1045,77078171661973341225738360),(1046,563009333223923780),(1047,99517480640665),(1048,62871780360216891752513671),(1049,47834460495897),(1050,382838957635182617),(1051,46733271146521),(1052,9408839395469356859444),(1053,468430990793293846),(1054,10773348945741916348420),(1055,9408812373321836822580),(1056,47830903496724),(1057,1153061708313116883),(1058,35735805804561),(1059,8254898198),(1060,51682885394454),(1061,139653278244933),(1062,4161183766),(1063,14905446628856108064800),(1064,761166617920594005),(1065,1148536666665402518),(1066,486445939729899537),(1067,633902376256026776802060451862),(1068,972894627769270408),(1069,106115691282594),(1070,468430992874070095),(1071,4058752127208035762239),(1072,990909030104211609),(1073,51682885623830),(1074,8191345279405674504296),(1075,67103352950399905621999684),(1076,5192928275054083547768540738609174),(1077,1148539965535879361),(1078,140202498261185),(1079,1108007568553976006),(1080,17114833077),(1081,468430991934496847),(1082,1153058410315161769),(1083,135254360342681),(1084,140204444524713),(1085,1153061709319864508),(1086,140200686108848),(1087,563016480653590596),(1088,140204712886460),(1089,8120885333),(1090,869296994543542434),(1091,3557064724),(1092,623991905946860888497117528197),(1093,6862999540670531772468),(1094,262470492037476332793191841836),(1095,136905708339413),(1096,12617949331),(1097,1035950523667808358),(1098,140754602696880),(1099,4612172453921019101205),(1100,105016045478050),(1101,68723839180832),(1102,936845489248239751),(1103,60480052568151),(1104,495453140528185395),(1105,84122639433780),(1106,1139529467276443796),(1107,105015844151461),(1108,1044961022799651021),(1109,1035926878462746676),(1110,103909553512473),(1111,60150701038298660214308881),(1112,9335052421375286984858),(1113,46733808001044),(1114,77380661402825826122817742),(1115,140204712829116),(1116,140754602885328),(1117,7084360440965059412075),(1118,8449599695888791535749),(1119,1148555359436914863),(1120,118757524570245),(1121,42540427859472084889041532142311645204),(1122,136904768807128),(1123,9445881522749001547998),(1124,120960574783635),(1125,17614360195767043513140630773060124676),(1126,9298203974172413624516),(1127,77380661434359819607441570),(1128,563017030878896181),(1129,11207589910),(1130,4026966052),(1131,139102651064516),(1132,563007134804443172),(1133,9408979023552426246306),(1134,16980336855),(1135,139103120875733),(1136,9335097462319832735908),(1137,57181517258799),(1138,4161183782),(1139,55531042111558),(1140,139100905914530),(1141,9371945894126522908814),(1142,3984965149814021595204),(1143,54431530385428),(1144,860284847150874779),(1145,4612100396326712680473),(1146,1026926273861558336),(1147,117661570228358),(1148,4058752127208035762198),(1149,1148517422460141730),(1150,562985691106377760),(1151,631425893780959848112539213892),(1152,68727664549933),(1153,140750441808034),(1154,139654017433791),(1155,83015275585544),(1156,126459139006569),(1157,68727664844892),(1158,562996687028002841),(1159,414377898519330836),(1160,140202632241302),(1161,1026919676791791668),(1162,563007134804647956),(1163,1918569481602930360324),(1164,8412526014272146997300),(1165,118761685459080),(1166,46732801245209),(1167,563009331411722260),(1168,58035080926042198874169369),(1169,4612172464368527114300),(1170,29139205824517),(1171,103915996954786),(1172,864795044452089920),(1173,68725651431484),(1174,563000536661000252),(1175,140202498285778),(1176,8560320698774472466596),(1177,756695457309204614),(1178,83571205636120),(1179,92369245610118),(1180,382835108740366361),(1181,68726725025851),(1182,92368640614409),(1183,9408961000907847622825),(1184,47834259308569),(1185,108308070047826),(1186,12819161110),(1187,3557081110),(1188,136354743648361),(1190,47830232276999),(1191,47833453740057),(1192,8560320698775009263749),(1193,47833453846550),(1195,136904768676053),(1196,74357719601440902302318798),(1197,8043735294171023548500),(1199,35738154639377),(1200,936845491127328910),(1201,563000534983155732),(1202,140754200354985),(1203,1148553160883421371),(1204,1121531562716471449),(1205,120960977436820),(1206,66527366406229),(1207,122055791108238),(1208,9371945894126724235406),(1210,7969682573055060779090),(1211,1148553159339843734),(1212,83018967040070),(1213,122055858217102),(1214,70126147029229946415054908),(1215,106115557081250),(1216,140754200363161),(1217,9150620954450769649686),(1218,9150620954450769625110),(1219,563007134804615245),(1220,120960776331472),(1222,136905708339353),(1223,1116971880478351369),(1224,990910679707410631),(1225,1153060604975915181),(1226,57179302404104),(1227,936845491261546632),(1228,140754200477909),(1230,990895283725566097),(1231,631419243840446821342454792354),(1232,16711868609),(1234,1108005919353659590),(1235,140204712976574),(1236,1153061709319971006),(1237,1116976830361927800),(1238,8412580035474758303764),(1239,35735805788177),(1240,103366240018453),(1243,7181320242),(1244,972877037260972165),(1245,554003234286264390),(1246,8560320698774942154901),(1247,140751985631440),(1248,140752186966231),(1249,68727664844860),(1250,563007134804508708),(1251,136904701575337),(1252,118757524684933),(1253,136904701681880),(1254,9297920205609078169724),(1256,56631157776406),(1257,139105000169660),(1259,7305658333200229924999),(1260,6235684099588365131800),(1261,56630687973398),(1262,9076843046387410083975),(1263,9224371956932157210771),(1265,614092617205154558101236809894),(1266,124807187701924),(1267,57179168186376),(1268,124806717800596),(1269,68725651447885),(1270,1148557007966068898),(1271,1148536666665304214),(1272,124809201172684),(1273,495453140528324646),(1274,1031423832416747653),(1275,631424986976067842365201383472),(1276,66527701630993),(1277,309517956186227376959327993862),(1278,9445732885810228592744),(1279,136354274590840),(1280,56630687997974),(1281,633902378396380561943999946914),(1283,9445881518899099295766),(1284,77380661402821424854696098),(1285,68916889244796382031970452),(1286,119688268305299409180672066),(1287,139653278539881),(1289,1153061706769375394),(1291,68723436593188),(1292,8412706192895818137748),(1294,3136216737647807332357),(1295,136905708208321),(1296,1787965337627713540),(1297,77078245480481431733387414),(1298,7181500464),(1299,124804368728071),(1300,56826191981866680032894997),(1301,5838979091),(1302,4160954387),(1303,88255274473445787856699396),(1304,454892702778163205),(1305,70126147164364328347664516),(1307,8560320691076750287017),(1308,144296839149656702550584550842952958754820),(1309,9076798001593164415059),(1310,999917327528108167),(1312,959359089606967428),(1314,8117540287063797440645),(1315,981897982156210240),(1318,136354877866089),(1320,75318224404500),(1322,7181500496),(1323,140200551743650),(1324,563007134804754500),(1325,8191327264457945718919),(1326,16912310332),(1327,837764099563724943),(1328,70126147029208501911461908),(1329,972895730905170070),(1330,68725651284027),(1331,1117010915222388856),(1332,140202498195649),(1333,109408386940936),(1334,3288719382),(1335,68725651152941),(1336,1139532215585603648),(1337,4612172464368527310916),(1338,56630687997977),(1340,47833453633555),(1341,486445941273698372),(1343,56630687506451),(1344,3837377684776262672452),(1345,1144045709878091962),(1347,17114833084),(1349,16980287669),(1350,1026940575633997924),(1352,990910129817288885),(1353,58830852235332),(1354,71939609662749818444439694),(1355,981902380337037398),(1356,9408947493957323702462),(1357,50583642480708),(1358,1148548761762930878),(1359,2535563671855190409825249164050436),(1360,108308875231240),(1362,1153061706366836926),(1363,69823657410009289765077124),(1364,1148557008704340130),(1366,138000857333908),(1367,4990022472863264538348699038982152),(1368,106115020128404),(1371,74357498236005667501834374),(1372,77380661420849021262217422),(1373,990904630581035153),(1374,792713258406576263),(1375,15053002578593220976646),(1376,563007134804754509),(1377,54432000286740),(1378,35738289143853),(1379,810732055700734004),(1380,1153027620231037090),(1382,56629211316271),(1384,17614360195764927892965315670062546948),(1386,109408386940996),(1387,9150566960191495512184),(1388,68725651497020),(1390,88255422209552704338296836),(1391,9408961004756541432034),(1393,1117012568382251128),(1395,139104933036248),(1396,17114800344),(1397,117571947131190957394460738),(1398,1139529467276329108),(1399,4612154448318535573557),(1400,468429892288561160),(1401,1044961020786016365),(1402,17114800281),(1403,563005484933062709),(1404,382851053739630612),(1405,1144032513120985220),(1406,6198795139783477764230),(1407,6913015887),(1408,126455112474729),(1409,118757524668551),(1410,118761685459092),(1411,56631157776469),(1412,1121526065091354820),(1413,99517077823622),(1414,140204712829121),(1415,51682885648409),(1416,140754200355045),(1417,10810269458237556883522),(1418,5435873961217981460487413197504517),(1419,140754602696866),(1422,57179168251921),(1423,55531042127892),(1425,119688268305298858082418720),(1426,52232909922324),(1428,6778675277),(1429,140754603065534),(1430,815247201072857241),(1431,1121518367771656385),(1432,990910679573217413),(1433,3910998008641286930471),(1434,468422194498838549),(1436,1153061708312993982),(1437,120960776265873),(1438,1153061707238989974),(1439,17593863929873),(1441,60480119382033),(1442,1153040266292748433),(1443,138554371571901),(1444,113812205592726),(1445,1031427680908943508),(1446,138005219827865),(1447,5839020054),(1451,4612140928723359014937),(1452,1153060608197116066),(1455,9076798003793328914582),(1456,16980582615),(1457,761192459732680849),(1459,562985691710398496),(1460,1076417492459208774),(1461,139104933036185),(1464,1126021967331868826),(1465,16712007895),(1466,83020040822869),(1468,77380661420849020724797591),(1469,999917878962151559),(1470,76171513875446857948897302),(1471,17114800360),(1472,140754200355032),(1473,81917643235378),(1474,6308945987),(1475,77380661420850670529659086),(1476,122058542571662),(1478,59380540940373),(1480,9113736533434378395812),(1481,37782953658532082238308398),(1482,1062977070777794597),(1483,1130525566757953671),(1484,5838782483),(1485,972895727280881800),(1486,609136020754362200886062203014),(1487,10133848102),(1488,9076798003793396162710),(1489,562985691710398512),(1491,1648378493358686247),(1494,140204713017564),(1495,140204713017557),(1498,1135026966690889852),(1499,122060287877265),(1500,9335016377178527531072),(1501,139102718173331),(1502,70126147164367078200475797),(1504,981901280825409620),(1505,71335072983970160288530573),(1506,112710277824657),(1508,309517955485170030217508569094),(1509,1319612968828518444),(1511,1153058410315186389),(1512,563017030610559046),(1515,140204511772865),(1516,14832746643),(1517,140204511518913),(1518,14905446628855973806124),(1519,51682885484569),(1520,1153058409174204585),(1523,50583374045252),(1524,8449626711987856973988),(1525,563000534513369133),(1526,16040902799),(1527,9445881505701604638870),(1528,972895729159970963),(1529,117108257226888),(1530,990909028627521669),(1533,1139528365549494324),(1534,116010624778388),(1535,76170886956420412948971652),(1536,113812205387921),(1537,1139503072822354004),(1538,1139542110183596194),(1539,140754468716760),(1542,1148536116573946006),(1543,17114800343),(1544,57179973738535),(1545,1139532215988371540),(1546,57179973722149),(1547,563017029805154349),(1548,9187523500931043066009),(1549,999917878961578119),(1550,119860794368133),(1552,147019596890410258641206522568857549652012),(1553,1116976830227726456),(1554,30830043577577798159613956),(1555,262463238002880236610539167766),(1556,1747451633954234372),(1558,1031444175731146949),(1560,262470492037476332790507159556),(1561,76170886956420413485908132),(1562,56826191981916165036359704),(1563,59243969834169127742054424),(1564,8191327264454321799303),(1565,32039965719555534293139522),(1568,247607957346947703477347958790),(1569,140204712976591),(1570,1148554259388268664),(1573,135802303979684),(1574,47832916992025),(1575,140754468831420),(1576,9076870068535266394247),(1577,121509860769844),(1578,99516071198856),(1579,1148557008704282786),(1580,9445881440825787473945),(1581,382835107062530056),(1582,563007134938996821),(1583,468418346409467921),(1584,1652879341253935148),(1585,116561924366485),(1586,1148557008704356527),(1588,756683904383131668),(1589,382843355748802585),(1590,126457663250599),(1591,9999712309),(1592,486445941273698389),(1593,139102583947432),(1595,68726725238869),(1596,1134991228871409788),(1597,140752388268240),(1598,563007134804647996),(1599,563009333223759925),(1600,47833453936665),(1602,252559717135122802510454112260),(1603,4612154448319676424245),(1605,118761551241366),(1606,4612100396326377136153),(1607,126457663250575),(1608,105009199357977),(1610,262463237744553761984097738756),(1611,103907406004244),(1612,9408979013656687059092),(1613,454910295635566617),(1614,120960709206224),(1615,14430150864),(1616,68725584339012),(1617,837766848812695697),(1619,68726725271643),(1620,1035947774888738918),(1621,743162664973017148),(1622,68723839320109),(1624,32040371570446452440711216),(1625,13745371906055),(1626,9335034403677772824780),(1627,97314161885264),(1628,47834259169287),(1629,16617114680374698624529915933179961362),(1630,262463237486299344951694114820),(1631,68723839246356),(1632,981897982156111924),(1633,1143997873940561973),(1634,67623992074276),(1635,140754602696892),(1636,140754602696765),(1638,2150150838898976576435571438854166),(1639,1153042465181786265),(1640,1135037412990746772),(1641,56630687973383),(1642,2535563671855448907461402672087084),(1643,1121531562515169449),(1645,118757524684809),(1647,9076820523440800456902),(1648,1035947775090065607),(1649,65894242622850078675615876),(1650,15436415081),(1652,5192923331761019356561456697557076),(1654,1819512527936520224),(1655,1062975420302393508),(1656,76472601839430265340043348),(1657,292768063793922070),(1659,9335020855490260271167),(1660,9335016377178527694912),(1661,1153060607525593172),(1665,122060287942864),(1671,51133398310982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5de137830902ed 0x4d2137cbc307ad 0xbf43de4309927a 0x8ac14f47d78fae) (w 0xd0a4a5c1b30a2e 0x6a4aac51912a2 0x146a4aac955036a 0x5e24aec1b506c2)) (q (w 0x2fa24b9c151097a 0xadc00a498b8366 0x3f400d42b78b42 0x634396499b81d6) (w 0x30b428a49a38e56 0x26d62aa87889367 0x273e3bf804d0ef9 0x27563f4818d0fed))) (q (q (w 0x11fa476c35111d9 0x5b223fc40b091a 0x144a24ac495093e 0xa1400d45138aae) (w 0x278615081b50536 0x25da502c12b0649 0x18415549778bd2 0x103458f40618552)) (q (w 0x1a3434986570326 0x236a508c06900de 0x1dcc21548db8952 0x130c2f482c28ee7) (w 0x12dc23f42c38852 0x2b3416c42b38566 0x14942e282b30d4a 0x1554026879d0b5a)))) (q (q (q (w 0x9f223fcc770b06 0x12de591827d84ae 0x4c425b82b305b1 0x160c30d847f072e) (w 0x1e741cf8c770bf6 0x1b9432e8555009a 0x1e440c986b50c42 0x98a159c0d901a6)) (q (w 0x4c45378c11096e 0xe5c2dc852b00e2 0xacc1d083fb0b32 0x18844f585550f3a) (w 0x1abc06c80d30cba 0x18fa159c7910326 0xe7e2fc85bd16d2 0x304a23fc14f02f9))) (q (q (w 0x192c18744b78942 0x144e28f8512861f 0x712193c4bb064d 0x134429c41c58832) (w 0x1abe23388588a73 0x33c2372c55315e1 0x15a42c448598802 0x18b62f5862c8b13)) (q (w 0x2fba12fc4d104bd 0x153c63e49eb801a 0x28561828cf28a9f 0x1f72505c1011415) (w 0x32c12647dd970a 0x230e06d88c2849b 0x286e39c80db0f45 0x31fc27e85791729))))) (q (q (q (q (w 0x13f6169834b0846 0x88e1128223057d 0x8961a0822d057d 0x96a2b4c5691175) (w 0x192c276425b85aa 0x18ec4a285369177 0x3c00d49458bce 0x28fe0a8814d146b)) (q (w 0x13e423c81ad1465 0x17ec238861a9467 0x1fbc0c687e09487 0x12a417d81689493) (w 0x1eac44187ac9497 0xabc1544a4f8f6e 0x11941d842b18562 0x19441974a538946))) (q (q (w 0x17a42608392865f 0x1b7e36f85ba94df 0x27240a180550a5d 0x14be08f815708c2) (w 0x13c453bc4031951 0x29f622f89c1168a 0x1fc40c6850f0fc5 0x29f6254864d14fa)) (q (w 0x2a160c682fd0fc5 0x12a427889c110b1 0x12a442c8c9c9513 0x237454287f10fc6) (w 0x1fc242cca850fe2 0x29da547c18d11ba 0x2a3c4c48a778802 0x26260c687f10952)))) (q (q (q (w 0x1fc41d1874d1021 0x1c243524a8f831a 0xfdc12785a69547 0x169e092838102fe) (w 0x6c4cd808b1495 0x22640bf4aab819a 0xc462d8169020e 0x22c01780b500c6)) (q (w 0x1bec091897a9567 0x169c555879b1566 0x12fc27686430146 0x1d7c53b8a8f1952) (w 0x262423087310952 0x1fc446e818d0fe2 0x12fc27446fb831a 0x216440649898802))) (q (q (w 0x1f8c22c8a890c9a 0x29f440648598df6 0x1f8c42c87f105fa 0x224c27546fb8df6) (w 0x193423284a9031e 0x6343f18a85101a 0x119432687510fe2 0x6343f18a85101a)) (q (w 0x12a432684f10fe2 0x1f8c542880d08ca 0x19ea3a8c7f1031a 0x2d843a8467b8952) (w 0xe8c5cb8b9c90b3 0x1d42449c5d50b96 0x204253bcc070986 0x29de53b8a7d8c86)))))) (q (q (q (q (q (w 0xf2431582c912bd 0x139437d87110952 0x1d4453b84610e62 0xfac25988109513) (w 0x2a263a88a891952 0xc341a886050ff9 0x27e412a832f163a 0x1ec43a085790aaa)) (q (w 0x12a43af84e51512 0x216440686fb0e22 0x118439884590fc6 0x13b43a888dd14ee) (w 0x1d442618a7d0952 0x58444c817c865f 0x9ca302c96f029a 0x1e2a101c1fd0406))) (q (q (w 0x8f429542739806 0x133c17146fb8472 0xda61b483d685c7 0x11843f588830ff1) (w 0x12f4365474188ce 0x1d4629c84ee8d97 0xf1e27583c709dd 0x203a277c5510d09)) (q (w 0x16144e387eb05be 0x1fe43c5881708d6 0xb7c088873885bf 0x2ba441142df8ff2) (w 0x2df43c5458588ca 0x16143fc82df0fd6 0xb7c607882285bf 0x16160a88b7085bf)))) (q (q (q (w 0x10ee2ac84f90875 0x7d40f68303184d 0x7d63a0814483db 0x1a1616f8883103d) (w 0x2ffa3a0c2d11795 0x65c55b83a30012 0x2b3451c485989f2 0x181c0a8824692df)) (q (w 0xe40d482be848f 0x13e41128b090a2e 0x13e43798a329473 0x3e42ee89b88de7) (w 0x1144a640f998f2 0x7d407c813e808b 0xb7c40f846701f6 0x5145f889cc81f3))) (q (q (w 0x3e43f586850ff2 0x1fac34287f908c2 0x103419d40f981f2 0x3cc07c41f58816) (w 0x10ac0fa842681f3 0x46c20d885283eb 0x3e43c5494d88c2 0x26e62568a9081f3)) (q (w 0xcfa4e6c54514f5 0xd442158b1f0782 0x29de3108abe8783 0x330253dc4c90edd) (w 0x269253ec1c514b6 0x2a3e6608a898712 0x30c241cc8390f1d 0x254c1544a9183f6))))) (q (q (q (q (w 0x294c15c879492a7 0xae63ba87a50c8e 0x1dba1afc35f086d 0xae43cb845f0986) (w 0x10040e28a8e8573 0x1aa2547c6110806 0x184c15c4aab8326 0x184e1808bde8573)) (q (w 0x1e3a559c709026d 0x8541c74ab5908a 0x9742bf83290b76 0x1b0c1ed837c871f) (w 0x4b431083950732 0x28442e18adc825b 0xdf609c8b1f00de 0x31dc2da83fb0d45))) (q (q (w 0x115c299863e8aff 0xb7627a82dc8a67 0x8de11982370a55 0x145428d81af0ac5) (w 0x2a8655083d68d87 0x28ea55bc3050cc1 0x28ee4738b1f06d6 0x11843ca88830f2d)) (q (w 0x2afe15c87a108ce 0xae43d084b317f5 0x1e6c45586729597 0x2b3e15c87a10f2e) (w 0xae43d088ab0fb1 0x1bc1cc47d98f36 0x2b6e0868cb295a7 0x192c4358ccf0f25)))) (q (q (q (w 0x1e5c44186488f27 0x1aba435c2b90f42 0x15ec3cc8363158e 0x9841cc89f900c6) (w 0x21ac30887030aaa 0xd2c1e287930f1e 0x1e5c4418795086e 0xae43d08bfb0f46)) (q (w 0x220c451800b07f2 0x1e4e15c87a10f2e 0x1e5a435c00b10d9 0x1e3c3c987230756) (w 0x192430843ab90d6 0x1e5c44183ab0e06 0x1e521d5c2b90f42 0x132427446499a06))) (q (q (w 0x1e5c44187950946 0xeae1d582b90f42 0x1e643ba85591289 0x281c31a890b0ba6) (w 0x13643ec85e70b42 0x44424584e109ee 0x220c3ca84670e46 0x2fec3d183ab0f2e)) (q (w 0x1e6226cc2b90f42 0x29e4000843b071e 0x1dd433b867f0502 0x4cc09b801f0426) (w 0x1e8444187910f3a 0x1a9a000c1110572 0x16ec1f1843f07fa 0x9742df85fb0496))))))) (q (q (q (q (q (q (w 0x211a1c7c9010b06 0x18620fbc5fb03ee 0xf8e1fe85810f9a 0x168415b8c2d04dd) (w 0x9dc29d853f0ab2 0xab415484f9037a 0xc743cc88c90e52 0x242c2bc82c90906)) (q (w 0x1a9c2388ca71486 0xdac1b681f707c6 0x7cc422870309b2 0x2b3c33985e70002) (w 0x119c3918111071e 0xeac44187950aaa 0x1e5c5fd87a30f4a 0x1e743c882b90f42))) (q (q (w 0xf8c2078cb083ef 0x32041258441063e 0x1e743c8811103ee 0x2b3c33985e70002) (w 0x1e5423387230aaa 0x1e8c3d283ab1106 0x1e5c15c87a117f6 0x16fc207856c83ef)) (q (w 0xc0c182831d06da 0x7dc5ef8443087e 0x2b3c33985e70002 0x1c8c08885550f22) (w 0x1e5c441879508ce 0x2fec3d187a50756 0x1e3a000c2b90f42 0x1e9426c800114d2)))) (q (q (q (w 0xe8434f80608003 0x103c31d85970eaa 0x10fc180837306da 0x1e745ef84431092) (w 0x7de0888a070f22 0x18ec2cb87550d4d 0x9be3c8879d0602 0x16ec5d3821118c1)) (q (w 0x9fc5c986190b6a 0x9bc15682a91822 0x281c1fc87910f3a 0x147c2f381f70222) (w 0x427284db0fb2 0x1e5423387230aaa 0x2fec3d183ab1106 0x1e943cb82b90f42))) (q (q (w 0x1140378c8484df 0x29e41cb8a6d0b8e 0x4441b686bb0882 0x13e41a586f8808b) (w 0x15e43818799163a 0x11c465386111216 0x7dc022826f08de 0x1f6428f85e7140e)) (q (w 0x41fc84e509b6 0x119c39185550222 0x220c3d187950756 0x1e843c8879717f6) (w 0x2822000c7a50572 0x13043a1851d0352 0x7de3d280010bd2 0x10642258b7904a1))))) (q (q (q (q (w 0xe44660836b0c0e 0x15e40fb834b078a 0xbcc2cb85a30b6a 0x2c27c8559128a) (w 0x1e942f484c10eea 0x415c87a10aaa 0x28440cf41f787f2 0x3641cc85bb0422)) (q (w 0x244c2bd854f138a 0x1e540fb879907a2 0xfe43c8876f08b2 0x42aa87a50982) (w 0x29ea0fbc2b90f42 0x1c8a137c7a5157e 0x24ba0fbc26f03ee 0x211438186110832))) (q (q (w 0x192c3c780010016 0x1c8a0fbc7a503ee 0x43a181f7034e 0x42f48a8e83ef) (w 0x6a428d42b78f4a 0x288c1e28a570eea 0x2e842ea85d91982 0x47c43b879907ce)) (q (w 0x16ec2bc857b02ae 0x20e415b870304c2 0x17a42608743157e 0x22ac1fc87a50002) (w 0xdce15c87a103ee 0x2c3d2886d1569 0xadc38183730e46 0x332430d400b83ee)))) (q (q (q (w 0x211409a84230f1e 0xdcc3918071163a 0x139450384590f2a 0x42f484c10016) (w 0x1e840fb88ab0f4a 0x100445a42b78572 0x139415b87030c22 0x17a426081f70016)) (q (w 0x22d2005c7a50002 0xe3415941f7875a 0x1e7403481f50ee6 0xb6215bc2b90f42) (w 0x64c35a86a904fa 0x1e443ce83750716 0x20ec0e182b284fb 0x1dca159c2b90f42))) (q (q (w 0x4d4159837504fa 0x129c66083d9056e 0x186c30b82b10b06 0x1e5404384ed0916) (w 0x1e6c005879d08b2 0x22ac503826f0e46 0x17a40fb82b90f42 0x9f63d280010982)) (q (w 0xade00587a51172 0x18ec42185590775 0x16841bf89450a7e 0x314c16cc4f90bd2) (w 0x281c276848b1232 0x1e9400085e90982 0x230215bc2b70016 0x129c53e872900f6)))))) (q (q (q (q (q (w 0x130455f894d09d2 0xdce3d280010bd2 0x22c03e81af0081 0xacc1b5844f0e3e) (w 0x13043ba85590f36 0x10941a584e10002 0x1c8c2458427019e 0x2c3d282b706e6)) (q (w 0x129c48988cd0a82 0x101c2ec84250696 0x222a159c48b0c1a 0x28c1f8802f12ce) (w 0x1d0c25384991982 0x1e9400085e90982 0xacc429844d0e3e 0x2c00085e90982))) (q (q (w 0x192415b84e10f4a 0xadc00084c109c2 0x2bca159c7a50016 0x2fb41e885b70ab2) (w 0x33c01e803b0b2e 0x9b465182bf12ce 0x1f43b280b504aa 0x17a426087430116)) (q (w 0x1dd42aa87a50c1a 0x32743ca82b90f42 0x33c528403b8002 0x5340478163017a) (w 0x26c05087290416 0x258452b403d8e86 0x2444651803d02fe 0xacc3ba803b0e3e)))) (q (q (q (w 0xadc32583730e46 0x1e9400084c10e86 0x2114391403d8016 0xf438184e908c2) (w 0x130400588bb0f1e 0x1e52159c7a50002 0x327c32e813301a6 0x226c03580650d4a)) (q (w 0x60409b81ed142a 0x2c00087910f3a 0x1d72005c03d0e06 0x1ca40788157023e) (w 0x129c2aa8a7d07fe 0x2c3918abf129a 0x1e9400085e90982 0xf438182b90f42))) (q (q (w 0xb6413e400b8566 0x129c24c8cc1107e 0x1304503890b0f32 0x2c3c7864b0bd2) (w 0xacc24587a50002 0x2b2c12782e88017 0x1d0c00587a30f3e 0x233a005c0010f4a)) (q (w 0x17a426087430952 0x4b201ec7a50002 0x9bc1d78723021a 0x244c01e87a307a2) (w 0x1e8421c87910f32 0x41c4bb87950572 0xf63d280010016 0x64c17586750d51))))) (q (q (q (q (w 0x4e2032c10d0256 0x1ae17586751546 0x19c40d083531629 0x1a9435486910cba) (w 0x197a096c7910f3a 0xb2411785790dbe 0x2c40f041a18646 0x51c27681bd02f2)) (q (w 0x17f415d848b054e 0xc84096827504fe 0x1ac09781a104ae 0x9b404781a900ca) (w 0x83439a87030eea 0x4341888a570f1e 0x9bc0438723145a 0xf427d88db0f46))) (q (q (w 0x13043c8879d0e86 0x41c4bb87950bd2 0xf63d280010016 0x5fc30880590155) (w 0x33042538b3d09da 0x1754303845707e2 0x130401e86390c76 0x41c3d280010bd2)) (q (w 0xec394403d8016 0x129c201809b029a 0x130437b817f02f6 0x192c00581070002) (w 0x2c63d286430f46 0x115c2c7836b1541 0x1ca4051841b13be 0x17a4260803b0172)))) (q (q (q (w 0x192c000800b020e 0x23c31786430f46 0x1d0c3d280b114ae 0x18442728ba08077) (w 0x1e9400085e90982 0x2f62096c00b020e 0x2e401d87290146 0x23c085812d0eca)) (q (w 0x4bc65180b114ae 0xf4403587751222 0x28b439a80650e06 0x13043c8879d0e86) (w 0x1e8c325878f195a 0x25dc3ca803d0c86 0x1e94000800b020e 0x1e5424589748077))) (q (q (w 0x2afc429840712ee 0x1e94000800b020e 0xfe466d8396807b 0x27bc1b5803d09d2) (w 0x130401d8723157e 0x1e94000800b020e 0x115c43b88ae8077 0x2d0c2cb863f0baa)) (q (w 0x1e3c058870307fe 0x41c2f484c10c96 0x401d83010016 0x1844055403d8f4a) (w 0x129c0bf838509da 0x14ac6608b3d0f36 0x165c22b836b07e2 0x18e431d85d50c0e)))))))) (q (q (q (q (q (q (q (w 0xec18082a5007a 0x2c08385e90982 0x1e842aa87a50002 0xfcc64740018572) (w 0x125c2528a968017 0xf625d86228077 0x2a5a032c75712fd 0x2b42035c4bb098a)) (q (w 0x181c31c40ab8212 0x2ef415040b18bce 0x220c3f0410b93ca 0xc14104412d85fa) (w 0x1a4433c80e11456 0x38601381a30d26 0x257c05782c90109 0x6040388139019e))) (q (q (w 0x131c546408584c2 0x10044184147897a 0x686376801500a2 0x51a0f6c49b12d5) (w 0x57c16342098122 0x1bb43058153050e 0x28404d8a8d0416 0x244047875b0146)) (q (w 0x82a0a9c2090116 0x5fc0a8814d0342 0x1d6c0a9817d08fe 0x8240458091011e) (w 0x54c52b880682a7 0x201a0a9c75b011e 0x28c5468bd9125e 0x8ac1b440c98192)))) (q (q (q (w 0x100c0b382bd0416 0x1d6c07680c917b2 0x284051814d02a6 0x3245ec81628193) (w 0x3260a681530146 0x57e253814702f1 0x226405c8403028d 0x3240bc815f02ce)) (q (w 0x3260a681530eb6 0x25fa0afc40117b1 0x57c05c41a1861a 0x5d4062860502c6) (w 0x54c3ad80c902e6 0x131c0be40c9829a 0x3140b18bd90146 0x316064814d02a6))) (q (q (w 0x3140bd84c9100d 0x1e02062c0c9029a 0x28c20080b500ee 0x32624c84a7151a) (w 0x1814376807d0f01 0x2d43ad81470172 0x129c54680a30802 0x54c06481530932)) (q (w 0x86401280888193 0x22604580b6804b 0xd7a05bc1cf13c5 0x1ab41314147893e) (w 0x5ce08c801a82bf 0x5d63fc86850fd5 0x6a104c4cb03ed 0x1612131c0ff01da))))) (q (q (q (q (w 0x128c275426f897a 0xac411c82da84fb 0xb82143c2ab0552 0x9e442682ab0472) (w 0x17a42658ba08567 0xae606d890e856f 0xaf63fd88830fd9 0xb1e54b88831781)) (q (w 0xb663f888830fc5 0x1fc216dc0f90e71 0x4b43f742e1950a 0xba63298b10825b) (w 0xd9428b81b5036d 0x23dc1d188cd0b2a 0x14dc29a81f9039a 0x5fa02fc4f900be))) (q (q (w 0xb2c41a430d80ba 0xdce1b0800e86d3 0x2c21c6c3f10e4d 0x3c5ff43ab8976) (w 0x1eb427787ae8777 0x232400d43d18f66 0x15ec19c43f397ea 0x16841bf825e8673)) (q (w 0x106e20184f084bf 0x1e3221dc00d034d 0x28c4b0448394a6 0x15443798806892f) (w 0x63420f881b0132 0x1cea04cc7fb0ab6 0x182252c46b1066 0x129400044bd820e)))) (q (q (q (w 0x1e344e387fb0132 0x12964e3878c8133 0xa7a04cc09908be 0x4da26cc28501de) (w 0x194c4b244ef80c6 0x72413281e289ef 0x153e2bd8a728a57 0x15b600081011561)) (q (w 0x2643f684650949 0x3c21e835e8133 0xbae18182ea86bf 0x271a21ec97f08e9) (w 0x164a23ac72b08ca 0x135431644a58466 0x45401386628b0b 0xa3c14882f90db2))) (q (q (w 0x32c47282ab1732 0x178c4c6411584f2 0x1cac305c55b0c0b 0x18444b484748c23) (w 0x1c1a23ac55b0bc6 0x5ca308c00d0ca6 0x26044ec4173823a 0x26423a855b0c8e)) (q (w 0x18be32380988c47 0x188c2ad86050e59 0x28240d489bc8c0b 0x122c26486239472) (w 0x1834089841f12c6 0x156c00082d308ea 0x191c27c893f0bc6 0x126425383ba8227)))))) (q (q (q (q (q (w 0x1a0c08980cf1472 0x191c4c0872f09f2 0x107c2ad86050132 0x44e306861108ea) (w 0x1ccc39688510e5d 0x178c089898d0cd2 0x183423a841f0ab6 0x11ac4e583d08227)) (q (w 0x156c08987251302 0x268a089c61108ea 0x107c08982df0c16 0x12c126411388ea) (w 0x44c22f89c6849b 0xaa412682a68227 0x8340c3424d84f2 0x10840dd43bb8b2a))) (q (q (w 0x15442bd854f122a 0x1086090801a87a3 0x2ce2089c1130e41 0xa5c61044758b42) (w 0x10862108aa6852f 0x181623586470be5 0x44e08980990bc6 0x1086210811b154d)) (q (w 0x2362305c11f14c5 0x140e2bd89230a06 0xc8a062c0c50035 0x7344cf46118466) (w 0x19261a8877c839b 0x5f232fc641119d 0x81a338c0a1062a 0x19c4103c8fb124e)))) (q (q (q (w 0x81a075c0eb029a 0x81e3038151117e 0x19c40b0808f11f5 0x3e0078ce28cf3) (w 0x2ff234fc9c70dd1 0x1a7c52281030972 0xb940e64103899a 0x4e009892705ee)) (q (w 0x4041e685dd0371 0x155c0818009138e 0x40e00085e30bea 0x40a0dcc0151469) (w 0x12640dc41038946 0x6e20e6c4a717b2 0x100c27440198032 0xb240678a188373))) (q (q (w 0xdf225ccc7d122a 0x192408985410196 0x271c3be85570f02 0x122c25c437d8206) (w 0x33c3fa82df0a9e 0x19243be854106fa 0x271c2ab87810206 0x30744df437d8002)) (q (w 0x130c316862f1382 0x341be81810e02 0xdf64e381130eee 0xce424585410971) (w 0x1e2c4e385570f02 0x40c3be837d18e6 0x113a081c001138e 0x22c202405b80b6))))) (q (q (q (q (w 0x58e0048a3f02c6 0x287a081c1031189 0x16a081c1030bc6 0x24140bf405b99be) (w 0xe3402e83f100b2 0x1374334885900be 0x178c5888b7f0c9a 0x117c2ab81030002)) (q (w 0x156c2f840598206 0x17e22f810280bb 0x24544e282c91361 0x42a8835118fa) (w 0x63402e877e86fb 0x178c1be82df0c9a 0x156c5bf809880bb 0x1741f8c781071b))) (q (q (w 0x1df202cc05f00b2 0x231a02cc059071a 0x202ec5a109a2 0x2a2c000405f924e) (w 0x40c2328058871b 0x3e00a800e80b3 0x230a00ac2330589 0x1f7c1a885510952)) (q (w 0x4a414484d70fde 0x164089864d08ca 0x310c01d8aa88207 0x40c3268b108077) (w 0x127425780188207 0x40e22f8102893b 0x2e02257c4d5119d 0xd0a081c64d0206)))) (q (q (q (w 0x10bc5988489018e 0x994019852a818f 0xec2019c1f90392 0x264323825f039a) (w 0xcc21e425f88be 0x1d5c144877f0ab6 0x2c4412f80590ca6 0x20dc3ef40338ca6)) (q (w 0xcc3d682d30226 0x40c12f87f900b2 0x11944e3877e8067 0x3a2019c25f0066) (w 0x4cc03480e9874a 0x44413c80cb026e 0x16408980330a3e 0xd0e23289ca84bf))) (q (q (w 0xcc02c88330f56 0xd0c3be443d8226 0x13240e686228687 0xa242f18647179e) (w 0x13e4006810300b2 0x168c1a186830aae 0xb4c41b80990a26 0x1641f882e9087a)) (q (w 0x10240dd42e98226 0x165c0e689fc8377 0x132456f85a10c8e 0xba42a8857b0132) (w 0x764447877c8687 0xcc02c81130bc6 0x154452c43f185d2 0x10f41a5828c887b))))))) (q (q (q (q (q (q (w 0xd0c27985d905d2 0x73420184ec8913 0x191c31a85a113e2 0x1c2c04c84c904de) (w 0x44c2f187ab0302 0x13dc2ec85d304be 0xd0c0ec83f10912 0x44c02c803305d2)) (q (w 0x1df4529809883b3 0xba4089805916ae 0x1df204cc1d90ab6 0xcc02c84650376) (w 0x12ec00c41bb8ab6 0x97e20d84eb031e 0x63c21b83c50031 0x1df425186cb09e2))) (q (q (w 0xc221a1c0cf01b6 0x13c40c780190806 0xfc608884a30d96 0xd0c1f881d70ef9) (w 0xcc02c86530376 0xba42a8857b0226 0x7642ad80990eee 0x1862019c10305be)) (q (w 0xa4202cc2d71002 0x1d8204cc923112e 0x40e2db85bb0772 0x262089c34b14c1) (w 0x2ada04cc57b0aea 0x11ac2f941bb8606 0x1e320ebc78d0bc2 0x5b20ebc1d70c8e)))) (q (q (q (w 0x28c11081cd07ae 0x76605a8243017a 0x1e32174c2ed0001 0xd0e329873f162e) (w 0xcc2f084bb03ed 0x15ec2c0835a83ef 0x198c349883c86b7 0xbb441b80008773)) (q (w 0x35c09a42ed8592 0x32dc19a43f180de 0xc4431d85970aaa 0x1e243c684c90c96) (w 0x25fc66343438686 0xfe427681cd061e 0x192c39f84c90686 0x70c555430f8f1a))) (q (q (w 0x48c37441c18382 0x170c28089388247 0x5021a1c0db0b8a 0x23c4b080b300aa) (w 0x2324374441b8016 0x3fc520448997ea 0x24ac1f184908973 0x12d21f1c5bf081e)) (q (w 0x110421f836d1486 0x1c2409b831d07c6 0x1b5c370869901be 0x220c1c786d90d4a) (w 0x147c0198789136a 0x1dfc08887850ef2 0x19ca09bc3050606 0x4dc1b6c78319ca))))) (q (q (q (q (w 0x2bbc0cf41378efe 0x117458243e38a16 0x1114000445d8f9e 0x4060808000888b) (w 0x2bf225dc77705a6 0x4fc0a28b030236 0x3ce0798000899b 0x132e1d684cb0dfd)) (q (w 0x2ca142c2850001 0x28fa059c17d1132 0x5ec0bf8bb70136 0x25fc24444d19802) (w 0x9a405c809b0142 0x220c3be82fd0caa 0x1e32134c73f0f12 0x1a24028817f0992))) (q (q (w 0x18cc1fb44898136 0x1dfc1eb826902da 0x15464f8465085a 0x13a4344805112e6) (w 0x8840ac817109da 0x2e439f848911e2 0x177414c42698136 0xc5e2368317181a)) (q (w 0x41418b864711d5 0x229c27484ed04d2 0x53c24481710482 0x1d4004801102b2) (w 0x14405c817700aa 0x4639f809b0d12 0x5e425384c702d9 0x1444b9801102ce)))) (q (q (q (w 0x1f92008c09b0d12 0x331203ac81705fa 0x62419488d1041e 0x190c3f6410585a2) (w 0x256a0b3c4ed02b3 0x2a1c3f641718806 0x1fb20bbc00105f6 0x56427681898992)) (q (w 0x276c3f142418952 0x41c20389ed0ee2 0x23744b988b10fbe 0x90426d817102a2) (w 0xa2425487530136 0x284059417782ee 0x22c0b188e90062 0x277c3f4801b13a6))) (q (q (w 0x5c451f860319f6 0x100c272840109b6 0x2ce0bb84a90ea6 0x62405984a902cd) (w 0x2cc0ac84ea8167 0x28da059c1890952 0xbdc00041678ab2 0x6260d2800082ef)) (q (w 0x20d2c2990001 0x6c40004241853a 0x9a614d80008363 0x207dc0fb0001) (w 0xa840004299853e 0x3f607e80008537 0x2073c0e70001 0x3dc00040ef81de)))))) (q (q (q (q (q (w 0x6ae0d5800081ef 0x2141c2830001 0x6b4000429d85ca 0x6ce0d98000835b) (w 0xbfa0dac1b50001 0xbec000429f8512 0xb9614489208543 0x217bc9290001)) (q (w 0xb9c00042fb9326 0xbfe4fa800085cf 0x218bc9e50001 0x334000448993d2) (w 0x89e1138000819b 0x227bca290001 0x2d2c00045019616 0x14ae43080008a27))) (q (q (w 0x2298c5310001 0x3064000453d8a7a 0x155e2fb80008a9f 0x22adcc350001) (w 0x21c400045759896 0x178e38a80008b03 0x223cc4790001 0x224400045f191f6)) (q (w 0x17d664c80008be7 0x22fbc6d30001 0x2e440004603965a 0x18be3e580008c47) (w 0x6da243c4870001 0xa2426b41b78512 0x18ce144877089af 0x2334c2890ed1)))) (q (q (q (w 0xa240c146839416 0x1a4e62a80008307 0xafa1a3c3470001 0xbbc00042bf8512) (w 0x88e144822285df 0x286a2b4c2890ad1 0x2574000469f8512 0x1ad64aa80008d5b)) (q (w 0x235dc98b0001 0x28cc00046d39296 0x1b7e4cd80008daf 0x892370c9e10001) (w 0x292c00042258512 0x3e607c80008513 0x2376caad0001 0x2ff400046f39372))) (q (q (w 0xb6e16d80008def 0x237cc82f0001 0x1364000410b8216 0x3ae075800089b3) (w 0x2103c2070001 0x4c00046798cf2 0x60b380008027 0x59e1ac88b31461)) (q (w 0xd6621485c71271 0x171e3f480330fc5 0xcda37fc4610995 0xbd425486510eae) (w 0x1d5c18582bc85eb 0x287414a430b8efe 0x12ac00c433781ba 0x15e4638449b8936))))) (q (q (q (q (w 0x1b6430846258c4a 0x6343f84611822a 0x26742f846518b8e 0xa7414c470380be) (w 0x122428c47158506 0x161e23385868e3f 0x19e633c867100bd 0x1c8e18089a70fd9)) (q (w 0x1a12393c531027d 0x24bc1af4685831a 0x1d1c251862d01fe 0x1eec22c84130a0e) (w 0xcc2aa87b68e53 0x1ca626187288e87 0x123420683fb0d91 0x10ac21483950722))) (q (q (w 0x239c59481948d93 0x1ecc3d789ad0f7e 0xcfc19d828a832b 0x102c20683fb07fa) (w 0xd4c1dc84788517 0x103414583910696 0x424030428b89f6 0x20f434686950cae)) (q (w 0xd2c1a9847904f2 0x1e9c3bb828b0852 0x155456d851f0f66 0x65427d80330f6e) (w 0xcc3db855515b6 0xa2e23c8776832b 0x1d1e06d834b11ea 0x1ee452380910511)))) (q (q (q (w 0x1dcc1d08a0d08de 0xe4438283fb07fa 0x188432e8747163a 0x15541bf87b30f4e) (w 0x34c06c80db019e 0xdac01987b7032a 0xa2a144c7290f56 0x1b941ca87af0696)) (q (w 0x65406d828900d2 0x15541b587290f56 0x9020cac0330f6e 0x13043a842898ba2) (w 0x114c26e84568517 0x1fec08384fe872b 0x11be3b1870c88a7 0x1fe226ec54b18b9))) (q (q (w 0x13fe16482d3189e 0x18863fb8af50ff5 0x1d1e3bf88790ff5 0xcc20ddc1bb1851) (w 0x1fec18880650c96 0x17f42bd818680cb 0x61e30d8beb0c3a 0xc44032826510f9)) (q (w 0x512032c77f0ff6 0x3cc289475181e6 0x2d8a3a9c2c90efe 0x78438681bd173e) (w 0x14f41a4825504c2 0x6b4079824104ee 0x1324122863e8eab 0xc040de81e10df2))))))))) (q (q (q (q (q (q (q (q (w 0x41c19187fb0556 0x1bb429e83490ea6 0x3cc12082770512 0x3cc09d8755035a) (w 0x9163bf853d0692 0x3cc17485130efd 0x752122c2450f5a 0x105400741d5867e)) (q (w 0x173454c400f882e 0x105e5a3829a8693 0x16b44dd450d8a1a 0x9ca289c61d0c36) (w 0x306c0a142738d0a 0x1164261811f08ba 0x31c1a5886688bb 0x31e20985cb085e))) (q (q (w 0x6406383930971 0xc2464e83f90806 0x125422c84130e7e 0x2072063c4c3019e) (w 0xdac21783098696 0x130c0638107089e 0x155424a84590826 0x1254218845d0e42)) (q (w 0x14b2063c4590826 0x340a1c9c41308b2 0x1ddc4d787010802 0x116422e8721061e) (w 0xe4c06780c7097e 0x10042638d02818f 0x279c0318bf2885f 0x117607a802d0696)))) (q (q (q (w 0x44458e873d0269 0x1dfc22e8721127a 0x128c2178701018e 0x3c218442f8aaa) (w 0x3d421bc437078a 0x24bc32a445d892a 0x100c00c800f0d96 0x10dc06789af0e02)) (q (w 0x17b43bb845d0e42 0x1dfc217849505fa 0x1952007c30f018e 0x17b468184f10992) (w 0x1dfc217849505fa 0x3e187800f018e 0x52217c2c90a05 0xc8c640827f009e))) (q (q (w 0x4dc15482ad071e 0x1de43c281110ce6 0x9cc23387210efe 0x15543bb80c70efe) (w 0x10c1624015801e 0x4443398137055a 0x23242f886e90462 0xa6c34181b50366)) (q (w 0xb3425d82d305aa 0x15543c680150592 0x1cfc3c287770946 0x9cc00784670e42) (w 0x3e18780c70efe 0x2aea00ac1b30531 0x178432f40c78956 0x3c2418788826f))))) (q (q (q (q (w 0xa3c10b85b6801f 0x12ba0d9c2d104ba 0x1cfc63986430bd2 0x224c0b64273801e) (w 0x82427385391572 0xe3e26085e908be 0x174c2b188a909d9 0xe3c26085e91572)) (q (w 0x1c0221bc51f0746 0x13b41fc8401010a 0x1184275445d8982 0x1176260845d0e42) (w 0x147c21b820902da 0x5b221bc5e90eee 0x17a423084cb1312 0x29bc0a0844c8907))) (q (q (w 0x13a42b188a90bb2 0x50626085e908c2 0x1c0427483f90109 0x9405741b98372) (w 0x31a449e83ff13f2 0x6e43bb40258e02 0xffc04240af8e42 0x223466a8ad8810b)) (q (w 0x16cc3638bdc8373 0x1e14532880b091a 0xed4007877d0ef2 0x95c1828322892b) (w 0x1e1424a81b88957 0x3c3be83b50ef2 0x295c2fc89f6892b 0x834480858304ba)))) (q (q (q (w 0x12bc2558494895f 0x1cfc2f4851f1602 0x5a400886de892b 0x125425cc2c905a6) (w 0x1c0404884c107f6 0x1e243c58777010a 0x1e3418782730c8e 0x12e625c8776892b)) (q (w 0x18c31f85d5155d 0xc0405c80bd17da 0x17a4194832504aa 0x6e42bc880a8173) (w 0xe5c1a5836f07ae 0x1c0a25dc3b50732 0x1a243a780a10a02 0x1bc0348131016a))) (q (q (w 0x12bc25584bb00c6 0x24424a84b90172 0x2bc27280850e02 0x1cfc3c281410e42) (w 0x13042f487770ef2 0x2c04007877d0f16 0x9cc21b86470f12 0x1a628f878d061e)) (q (w 0xc8c28b83010691 0x2fb412a821b0442 0x1ddc05a80bd0486 0x1474112850c815f) (w 0x24cc01a80310a32 0x17641ca40318106 0x24028805517fe 0x229c22340318062)))))) (q (q (q (q (q (w 0x149405d85970406 0x20e28f836b0016 0x20c1ca81250245 0x14742e985d909e6) (w 0xe40458341119a 0x13a42b18031015e 0x1c0409484c10bd2 0x2c04007877712be)) (q (w 0x9cc21b86470f12 0x132c0b640af8a3e 0x2bc05cc4e50802 0x17a43bb895f0e02) (w 0x2e2057c4370a3e 0x17cc37440b98bd2 0x13cc0418395024a 0x233428e85d30bb2))) (q (q (w 0x17a401c808b0682 0x2e43c4800f1602 0x20e323851f0ac6 0x86c1108c630a39) (w 0x20c05e824302d2 0x2e427485630062 0x191c00784c10bd2 0xb24094851f086e)) (q (w 0x1e2c3bb80af05a6 0x166c330403184e6 0x1e140128b430cde 0x9638081810ae2) (w 0x2bc16a82cd0062 0x1e24580878b0eee 0x147c13984370c8e 0x1014670860a8063)))) (q (q (q (w 0x118424184e90dfe 0x147c03480310e42 0x1e3426085e9061e 0x20e06d89ae80d3) (w 0xb4c06d811318d5 0x220c0eb8788815f 0x1dfa05cc00f0efa 0x3c3be8069160e)) (q (w 0x181c20c826e80d3 0xcc3c489cf0227 0x100c3804123801e 0x11740b684ed010a) (w 0x1e244e784c10246 0xc3c3bb800f0066 0x8c449d8c948247 0x18c2f88579026a))) (q (q (w 0xd4c0ec86bb07ae 0x1df427c873f0696 0x1e141878777001e 0xe9c3bc82730f16) (w 0x1ba2031c4030122 0xe542bc81250d5a 0x16fc203836b0c32 0x13e403184290d92)) (q (w 0x13042578123010e 0x273c066873f0bd6 0x1c0404884030972 0x1ddc007877d010a) (w 0xcc3c487790f0a 0x18e18782730f16 0x90c37680e302fd 0x7e445f83150142))))) (q (q (q (q (w 0x100c03180cf0e06 0x273c260873f0122 0x1ddc00780850e02 0x26d43c48721061e) (w 0x100454a40638066 0x1c0c0b680a90b4a 0x2a6260873f040e 0x4c27281550021)) (q (w 0xe1404d862d02f2 0x2a436f80fd024a 0x130427c873f00c6 0x2143808123139e) (w 0x1c841878777001e 0x243401989b50f12 0x1e2c390800f0efa 0x46187877704e6))) (q (q (w 0x1e32009c7090271 0x1a43c180638022 0x22c07e81688153 0x273c39f81a681c7) (w 0x2a400780330f12 0x1a43c18033136a 0x445a688be80d3 0x17ac03484b10f1a)) (q (w 0xfec2da40a9839e 0x14dc62880a88247 0x145a054c5eb09f2 0x108407882250446) (w 0x1e34187801108c2 0x13e403484b10e7e 0x6641ac41418c1a 0x36c28a85170696)))) (q (q (q (w 0x15e40c885b482ab 0x1e1406d8b2502aa 0x556007877d0ef2 0x7e42da8579036d) (w 0x262427485ab07f2 0x77c3bb8b430e02 0x26d40aa872108c2 0x12c40a0878b04e6)) (q (w 0xcc27c843900d2 0x1462054c0a90b2e 0x10841b581b50612 0x444da846100b6) (w 0x12c439f80a90f1a 0xcc2f584f900d2 0x269460e84e88153 0x1cfc00884610842))) (q (q (w 0x5062f580690962 0x108407b807b1735 0x1a4258873f08c2 0xdfc356840480f7) (w 0x11840ab842109d2 0x15c41ff85bb0af2 0x1cfc031807b0e02 0x150427c80690962)) (q (w 0x18e18787770152 0x1cfc04181a70e41 0xc3c3bb800f0efa 0xe1449b84cc80f7) (w 0x1c04008814108c2 0x463c6806300f6 0x3382031c0db0499 0x175422684e71126))))))) (q (q (q (q (q (q (w 0x15e42b1851480f7 0x1e34139878b0c2e 0x124a054c0110bda 0x13cc2f683dd0ac6) (w 0xd2c1f083e50a4a 0x1e0c2a68069040a 0x191c1c741418022 0xc20aac78d0022)) (q (w 0x29942a680251576 0xb24067847b182e 0xfbc2388b251486 0x1e1421c8141010e) (w 0xc3c3bb80690ef2 0x1e243c682730f16 0x1df4008878302aa 0x25345134025801e))) (q (q (w 0x3040128721122e 0x147427981b50b92 0xd2c1a985790152 0x2c9454d8c7709fa) (w 0xfbc205847108f6 0x1e240a08563010e 0x1ddc139878b02aa 0x10e4008878d061e)) (q (w 0x3c3be87790f0a 0x220c3bf401180d2 0x96007877d0022 0x1c82018c03306d9) (w 0xc63c4803103ae 0x46008877f004a 0x8241e3828b02d9 0x179422f80330c8e)))) (q (q (q (w 0xd2c0da851c804b 0x2e4c0dc8a9b05a6 0x27e42cd85790b06 0x1e1438085711686) (w 0x442458a650ef2 0x1334007877d010e 0x12a43c587830ac6 0x2534374893707b2)) (q (w 0x26d43c484bf14b6 0x12640b6828b0c8e 0x1e342308011094e 0xfda034c0b90efe) (w 0x168429f80b70492 0x1a427c837f05e6 0x17a4145864709c6 0x12fc2308a5b0f1a))) (q (q (w 0x12640b680b90efe 0x3032034c011094e 0x53c54182690bba 0x5fc1fb80cf02ba) (w 0x49405381f502f2 0x12fc1ec848b0086 0x15cc3c640a989be 0x17442eb82830416)) (q (w 0x2de37482ff0362 0x1e1406680a90a02 0x129c24c816d0e7e 0x122c254878b05ca) (w 0x220c3bf83190022 0x3c3be87890e42 0x17e42d286348153 0xb2402f861b0f1a))))) (q (q (q (q (w 0x10c0fa40b98e7e 0x1df43c280cf0a02 0x33437440c1801e 0xe0405c829b036a) (w 0x12fc27080a90892 0x1e2406088830efe 0x1a4390831905ca 0x129c24c816d07b2)) (q (w 0x3c3be84a90f16 0x2da054c0110916 0x1c84172873f019a 0x1df418c80110916) (w 0x3040548b7b001e 0x1e24441877f097e 0x129c24c816d07b2 0x122c254878b05ca))) (q (q (w 0xc6403487210022 0x1dfa054c00f0efa 0x2a4019878314ea 0x3c3be80690e42) (w 0x12fc012878c80d3 0x12640b680a900d2 0x2c4a008c011094e 0xac0d1840b069a)) (q (w 0x36c15c84270856 0xab40df86b0804b 0x2132034c10d0562 0x1dda025c8e50096) (w 0x2c7a008c011061e 0x170c1a1819f004e 0x1b92054c5050a16 0x13cc508853506d6)))) (q (q (q (w 0x18aa054c5050152 0x190c259879f180a 0x3740b340b78952 0x15ec05b878a8173) (w 0x443c0873f0af2 0x130432240c18f1a 0x1cfc1e8878b0283 0x30463887830f1a)) (q (w 0x1544007877d0c92 0x16a0aac0110f02 0x118427483f915aa 0x1a342cb857e80b7) (w 0x21c48083e30152 0x16c39085f50f16 0x15943bc87850982 0x1ddc3c685e90bda))) (q (q (w 0x16f46388783061e 0x9c06788ed0916 0x142c28285c3163e 0x3c3be86490182) (w 0x55400887810aa2 0xcc2b08b7280b7 0x4602d87890022 0x1b9202dc2190f91)) (q (w 0xc2054c39907b6 0x1dfc007877d1106 0x46132800f8022 0x1b32018caa509d9) (w 0x27443fb40c1898e 0x5765f0800e82ab 0x59e3b5859f001d 0x19645498a8103a9)))))) (q (q (q (q (q (w 0x5b61a88343033a 0x646007800d0b3d 0x620d8c1ab0535 0x26a43f641b78b16) (w 0x6341b88c810602 0x151c3008624837f 0x75e2a38624839f 0x6fc3ef81cf0ff5)) (q (w 0xcc2f6850f0ca2 0x268c1138b6a83b3 0x7662878a4903b2 0x27540efca870579) (w 0x1c2a0ecc1d90aae 0xaf44ea41f98166 0x18a40ec864d0c86 0x1a7441041d98542))) (q (q (w 0x73a101c50f0942 0x1f7c39687fb115a 0xcc328864d0c42 0x19340df41cf93aa) (w 0x268c57a87ec837f 0x19440e7818d037e 0x80c52489d50066 0x14a40b641bf83b2)) (q (w 0x1aac1a88c9b123a 0x1fea0b6c27909ea 0x27342bc81cf975e 0x80e2a9816d0fbe) (w 0x198c35985ff1409 0x1fcc065884d145a 0x22dc0688c96840b 0x81418187fb15a2)))) (q (q (q (w 0x5b43ef820306aa 0x2b343f982f90196 0x13d4355819119f2 0x1f7a101c55304f2) (w 0x8161a58351005a 0x209c23385d51149 0xf0416487df01ea 0x81e2bc87f30522)) (q (w 0x114435283030499 0x67410381cf0fbe 0x273440c85290af2 0x1aac101872d040a) (w 0xbe406584f5159a 0x154c67c81d904f2 0x6fc3f9812d0322 0x11c02786e48407))) (q (q (w 0x1d5c2298946840f 0x3094182824c8437 0x2e406a821b040e 0x6442a98cf90196) (w 0x2a5c62187fa840f 0x73e17081cf079e 0x9e400280bf03fd 0x229420a81ce800b)) (q (w 0x81c3ef846715da 0x10c205fc72d019e 0x12a423380f503de 0x7be32182bc839f) (w 0x170c282857909fe 0xb240e787df163e 0x1cb410280bf0522 0x154c67c81d904f2))))) (q (q (q (q (w 0x80c0df812d0322 0xd440f788c2817f 0x73e2a984a90fbe 0xb240e788b70ff5) (w 0x1f7c62b87fa839f 0xb8405f81cf1936 0x6fc09687570406 0xc0c15940bf83b2)) (q (w 0x44462680d105c2 0x1d4065812909ae 0x276a0e7c18d0c1a 0x32c4b782a50822) (w 0x7bc515863683df 0x198c30841ef8752 0x14391804b0b26 0x6740e781ef05c2))) (q (q (w 0x32c3e388d5022a 0x154c67c827905f2 0x183403a82fd0322 0xb240ef419d831a) (w 0x4b405f82fd033a 0x220205fc1d9037e 0xb243f68c43096e 0x2ee417e87230646)) (q (w 0x27aa096c191031a 0x190c264887b0b1a 0x189c1648107057a 0x4b41708323033b) (w 0x6440c68bb9017e 0x190c59541bf85fa 0xc0442f82bd0b2e 0xb841b881bf039f)))) (q (q (q (w 0x33a20dfc2fd025a 0x180401e8c43096e 0x33ec1f68cb4807b 0x1b5c4708039006a) (w 0xf431981ad08f2 0x13e42ac82610e16 0x6440c68bb905fa 0x9e411d403d84aa)) (q (w 0x26c29841d98196 0x17dc5b181710176 0x33ec0ec82610e16 0x189c64081071346) (w 0xf417083710752 0xc8412a82fd09f6 0x15540df831f1456 0x6345dc80bf001e))) (q (q (w 0x63417e81590322 0x4b40ac803c837f 0x73a01ec18d05fa 0x674192412d85fa) (w 0xf41708371025a 0x2ee40078555037e 0x63405f819105fa 0x4b637b8434807b)) (q (w 0x22320acc1a9001d 0x16dc2da825707f6 0x67639980cb0ec2 0xb34532842308f9) (w 0xde4450828e8353 0x1a4406e84510346 0x23540dd8724837f 0x1ccc16482f1066e)))))))) (q (q (q (q (q (q (w 0xc1464a41cf841a 0x1b4c13b82a70556 0x43432b41d9841a 0x11c03041098212) (w 0x1a54084894718b6 0x1fea023c83d0d1a 0x14ea030c7ed031a 0x31ba0efc537056a)) (q (w 0x9e402341ef85a6 0x206040800e83ff 0x17843208875017d 0x2152101c7fb001e) (w 0x6ac007420587fe 0x7ae0f5800e8357 0x3a0d8c1b1001d 0x1e400741898312))) (q (q (w 0x3a10dc143040f 0x72c00742238aba 0x6b60d6800e8397 0x902056c0ad0ebd) (w 0x6a073c0e7050a 0x69203cc9c900f2 0x4843ea42278bba 0x78400742438236)) (q (w 0x7260e4800e83c3 0x6c2000c001001d 0x175c13440f781ee 0x92666b800e8363) (w 0x1c1a126c885001d 0x194c0948033015a 0xddc66a40ad801e 0x246c3b6807884cb)))) (q (q (q (w 0x1e62318033023e 0x118c019811b0ed9 0x1e603c800e84e7 0xa3e00d8759001d) (w 0x3d408cc119023a 0x161a08ec4691916 0x79c00742a581ea 0xac625288e483cf)) (q (w 0xad62a585551019 0x10215cc6df02d1 0x220c38542bd878a 0x2042172c70d0e2e) (w 0xbc641188070dea 0x217cc709072d 0x794007400185d2 0xbfe1e08b8c83cb))) (q (q (w 0x1d2184c6850fad 0x130403540758d0a 0x7de32381f680d7 0x2172187c4d316f5) (w 0x15bc2b443598a86 0x8262f4820886db 0x17207fc0ff06bd 0xcc5c3405d8bce)) (q (w 0xdde3258b1686bf 0x121a1bcc00d0841 0x3435a438f8c86 0xcf619e8a76872b) (w 0x3aa1e0c55118f9 0x179c0ef4017802e 0x77e267824681d7 0x2a2123c5e70a65))))) (q (q (q (q (w 0x29c2d340a98aa6 0x1ee2e5807a878b 0x3a135c26b001d 0x9c4007426d84da) (w 0xf1e2ac800e84e3 0x3a133c267001d 0x1fc00741db83b6 0x1f603e800e80ff)) (q (w 0x3a03bc077001d 0x6bc00741c7838e 0x7760ee800e835f 0x3a0f1c1e3001d) (w 0x6b428c400f83d2 0xdc41f88c2483d3 0x8414943db809e 0x2ed21eec0d7026a))) (q (q (w 0xf8e20084db16be 0x2f2143c109050d 0x236046826d00fa 0xcc39880ad0f61) (w 0x1a3400181a2815b 0xb443328661022e 0xa4414985ff0596 0xa9c03182a90386)) (q (w 0x2c377400384f2 0x1354511817f0baa 0x80208bc11f0bd2 0xdac4a042018826) (w 0x25644bf85a3032e 0x10d42e7840702d2 0x1fdc1e983a3019e 0x119c39b849f0402)))) (q (q (q (w 0x13e428a858b0682 0x11942aa854106ba 0x14640d68199110e 0x65e1ae854109f2) (w 0x65c3a18509103d 0x14642c58199035a 0xd742a084f90a2a 0x155452684650aaa)) (q (w 0x263c4ca419788ca 0x29a441042938e2e 0xf4e232849f0806 0xa4a1f2cae30525) (w 0x65c1e9880d06e2 0x127c1ae82010fee 0xf4e23284670e6e 0xdc439b80910525))) (q (q (w 0x1fdc4068467032e 0x119424f835d0402 0x20341b883e507ae 0x8043fb84670e6e) (w 0x11940cb849f06ba 0x16640914201874e 0x6b4080812c8247 0x5a21f2c5fb11a2)) (q (w 0x187463f82c90202 0x204c20f81231876 0x207c3db83e50fa6 0x15e42c5834108ca) (w 0x20340cb83b50402 0xf4c24f835d08ca 0x33c2478168832f 0x162c1a08199110e)))))) (q (q (q (q (q (w 0xf1c4d981e90a32 0xe9c24f835d0746 0x146a0cbc19709f2 0x251a01bc3d5006e) (w 0x170c08889410a42 0x13e41e385168403 0xe9e103801a8747 0xf4e39c82fd0e55)) (q (w 0x285c14880270345 0x1a3c35082cf04f6 0xf561688ac484f7 0x255a1f2c7290f61) (w 0x6d402043ef8446 0x6bc4a84037806e 0x79a0dac3c709f2 0x6a0e9c1eb03a6))) (q (q (w 0x5fc0a6814f0c9e 0xac411d414f82f6 0x12c1918a2b159a 0x221a11dc30504f2) (w 0xc1a014c02b0052 0x15ec10f810f0d42 0xc1e167847c8563 0xf8622083e1087d)) (q (w 0x6a1f8cbd10d4d 0x81c03f81dd01ce 0x10561fe8c3a83bb 0x23c210c0771579) (w 0x82c0c481ea8847 0x1eba029c1c700a6 0x127446744378322 0x1762f4805d087f)))) (q (q (q (w 0x2e72220c4c1001a 0x111e2f484c114de 0x1fac39c816d1009 0x9ac1054449901e) (w 0x18ec19986090b46 0x564498444d8c72 0x182400c85a30416 0x3431c80b10c76)) (q (w 0x9c419a40b189f2 0x11d41d5801882b3 0x14e02981e28757 0x620e2c1c51511) (w 0x1fc00d41e3898a 0x198c4274453840e 0x1a442e28a2e88bb 0x22343528aff037e))) (q (q (w 0x20241d041bf8ec2 0x45c180800288c7 0x2e429482fe88f3 0x2b3400184f506a2) (w 0x15da031c06304f2 0xefc1cc40b98422 0x10ac21480210816 0x32c06e8029110e)) (q (w 0x3c0d6855e8043 0x624301400f83c2 0x32c516845c8423 0x20f4143868c85ff) (w 0x9dc0d58298850f 0x49415486df0036 0x2aa22ec0cd020e 0xaca055cacd0cce))))) (q (q (q (q (w 0xc0c36c81bb0e8a 0x14241698105064a 0x190c145874c8567 0x236c414806a8517) (w 0x34035c6010c86 0x11e223dc5e91106 0x220c27d847b102e 0x11e613c8acd0252)) (q (w 0x18a145c4610515 0x13d435581170602 0x11e435c828b100a 0x9e409488830aaa) (w 0x24bc01882c680c7 0x20a44f683150992 0x180405f84a916b2 0x3403181750c86))) (q (q (w 0x13042f488da8063 0xc452787b900c7 0x203a018c00d0bda 0xc60188117865e) (w 0x32fc163c0cf1735 0xcbe4a6846108a6 0xe641c8804900e5 0x19b449d81a90b66)) (q (w 0x95c130827b037e 0xcdc06588fd020a 0x21c16980990fce 0x16643558a9e8093) (w 0x6ec1c381b30b7a 0x2b340c380d50006 0x26413c8509197e 0xcdc1b6832f05b2)))) (q (q (w 0x4a4441855505a6 0xb1c3e340738062 0x1a3204cc45308c2 0xa40d187610afe) (w 0x10a4443848d0c2a 0x4f420380cf084e 0xebc23080cb10a6 0xb5c043894d08a6)) (q (w 0x68c4434105859e 0x1984352868d08a2 0x6c11c81c3003a 0x41c0908947109a) (w 0x26416b82cf020a 0x293c3d8894d075e 0x32c01880730f66 0x18c5550bda))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040457422232625204),(1,17614360279953314336466140217498517528),(2,32040297648341825668423699),(3,1805979735667294212),(5,15436669071),(6,163),(7,9150620985242397245492),(8,12953460911),(9,14647012049694654365714),(10,8449455560357066211380),(11,1148539960636350516),(12,14631420108),(13,9798992004),(15,17593863946245),(16,4575269969020779405317),(17,3837386685927330611216),(18,2150183033803364289939448478924825),(20,4630945797),(22,14295793817),(23,936845489248256133),(24,631418941092456043878164373557),(25,2040039),(27,567044849865560249573038923828),(28,14228693133),(29,9408979015305551691862),(30,139102583201879),(31,17047003220),(34,257522359285032501381136138265),(35,252569994295951701055233007620),(36,2535563675180659025712933746507800),(37,4161183751),(38,66527433515093),(41,70124560519167617329586228),(44,563017027187785773),(45,468429891147636781),(46,77380661434351573270192290),(47,103915527094324),(48,139654957023444),(49,140204712845474),(50,14362878038),(51,10625792999303070023687),(52,262462633429285465652918951943),(53,9408979023552895533142),(58,68177841971287),(59,9731907719),(60,16711868569),(61,633901168695797712713644966103),(62,9731907717),(63,10268778629),(64,10268844169),(65,382841706011369489),(66,120950641336337),(67,8389304397),(68,7674638247921714266245),(70,114360820310149),(74,8707854109071898083461),(76,968358042322567221),(82,9076838540038198648975),(84,4464566976134622248968),(85,1182079702824743918615197957855131896299814916),(86,136896043286552),(87,70126146709430938135601177),(88,5192928282312361408478013262774462),(89,139102449180756),(91,1148557009039843490),(92,57179973853229),(95,16980410582),(96,140752254001297),(98,1026900438627156068),(99,959379433189441681),(100,125359157813348),(101,67),(102,14429610036),(111,161635055099923),(112,2150183032292170063374123733811221),(113,990895281846394932),(115,90170222338100),(116,252559717245821283000756903942),(117,77077581330138584218648710),(119,117107988783156),(121,10268876852),(123,103364361756724),(124,138548733771828),(125,117108257234996),(126,10000310324),(127,981903480318443653),(128,14295408692),(129,2190757759855823119718147621781548),(132,1751936540608749572),(133,70126147123832480853164084),(135,68726724976693),(137,17114554583),(138,32040260853939468195242022),(139,15436054630),(140,118757524693140),(142,16711852185),(145,59380608065615),(150,8117526766915979214900),(155,9408979025201693687970),(160,1148557008704299170),(163,972894631258914949),(165,459414994304573460),(167,8191210147225114165380),(169,125354057506916),(170,9150548896857805537302),(171,14430027929),(172,140750441922705),(174,140754200338648),(175,14314961658515886014480),(177,8117508758017712226437),(178,3910998007541037105174),(179,139104865493112),(181,698140965102223493),(182,3837386693624247787545),(184,981901281026252884),(185,10268893316),(186,138552828133500),(187,12684992564),(193,1139537709519003701),(195,2535563671552295002755272318164996),(196,11611185204),(197,30225580753349873957486598),(198,16979255381),(199,140752254075087),(200,2072769),(201,14942245541958624911366),(202,8523364145387989893145),(203,1031443625975324792),(206,25257522677673257297548536906151985176),(207,1315079681447600132),(208,106115691421858),(209,1315106069726666756),(210,103366039732276),(211,127008022741145),(213,11074052148),(214,15369281588),(215,15369281669),(216,138001326964788),(218,127008962683013),(219,1139541013222342862),(220,20771337580030681127386425495774412844),(221,32040223861371028388487172),(223,649855940775853421955918397034620654952803690229845557252),(224,2150190459327278751536607739977749),(226,9076834032590415126734),(227,11745419399),(228,15503581351),(229,15503515783),(230,1810638),(231,467993626499832681727588212760),(232,2150158270771006118245676999884844),(233,1044961568394117254),(234,2150185507567564412943017328033796),(235,77380587633840832062988373),(236,21194327484267331324299440269220596939204151418884),(237,15637815461),(238,128103373414452),(239,1148553160346525886),(240,96768164659336),(241,140202699604172),(242,1044931881714614408),(243,127554490237064),(244,1044961022799544372),(245,127555161325704),(246,120410818969748),(247,81922005409845),(249,17114554581),(250,3911124121526621863942),(251,17114800347),(252,139102448680976),(253,563009333156831302),(255,30831298131830041632514052),(256,463925193283641369),(257,139104932773974),(258,59380607754257),(259,10268778631),(260,1153061707776221399),(261,102266259734690),(264,783721453791158324),(265,2147688455),(269,118757524684935),(271,68726255165485),(273,16712016101),(274,9298226487220465991733),(275,116011094540340),(276,8191345249715840270484),(278,130306893258900),(283,468430990793383983),(285,32039744250529812153016367),(287,60480119693319),(288,97867541938228),(289,9150553418602596302968),(290,1031441972680376372),(291,5172633488774476053746941877870742),(292,136905708314840),(293,67625804152854),(294,106115355779234),(296,1148538315932745878),(300,262474421489152473253202247686),(301,562985690569318417),(303,1153061707105108113),(305,14295408774),(306,170158797820731854187705256459707433205804),(307,11879702673),(308,103366039601204),(309,12953460909),(310,11879686289),(311,16779010258),(312,12953460881),(313,136903627317395),(314,563000536660934676),(317,118781573940592283442593836),(318,140752388292821),(321,12550823988),(322,12013690932),(323,1382790498649547228238912056546898869525618692),(324,135800693096500),(325,1148557008637190297),(326,136903493566660),(327,972861642084860038),(329,9150233644883956514841),(331,147019596890410258641206522568857751076910),(332,846774597487591476),(333,103365100077108),(334,12685107252),(335,9298023808194401632309),(336,16980090932),(338,14295515289),(344,37782843027599539099312174),(345,20771641868175772969861958758794674180),(346,16644882537),(347,1148538315999994006),(348,990895281510858804),(350,63173937978606307440132229),(351,76170444067899766597582901),(353,77076953992143765021843476),(354,32040297616812779986280454),(364,1035945576267456614),(365,138546787024920),(366,2515281265577007427344381845602350),(367,16913473660),(368,1139537163924217958),(369,140202430939286),(370,1117010369560313872),(371,1139514621251829812),(372,12953559092),(373,68723839295520),(374,106115556352025),(375,1067465274826399796),(376,1144052859254112324),(377,9408884439714182652111),(378,139102583791702),(379,864795043981426740),(380,119989724879845734702325778),(381,1153060604707446836),(382,139102516093015),(383,262462935660704329516802162692),(387,68723436593172),(388,68177841807427),(389,963886881442832470),(390,999908531435061383),(391,118761685901447),(395,124807187562548),(403,140204712878296),(411,46733271146501),(412,68726255485013),(413,32039855016569794759639046),(414,252565763055637102942576877574),(415,32039670540121858879045636),(416,16913375373),(417,454917993894682649),(418,9187478468785342161058),(419,959370086669557812),(420,1148548762098712766),(428,56631627538511),(429,97927603565752930164932678),(431,9445881521099935301838),(434,116561924366468),(435,125358352932996),(436,382841706414252057),(438,105561505751093),(441,1031444175261311109),(443,17114341538),(444,8523395679932774555780),(445,56630687506439),(446,68726255427636),(451,68727664451629),(452,126457663250566),(454,16980287540),(455,9408979023552895533108),(457,14430150804),(458,70126147164364874680680500),(463,631423777164660360175984369734),(464,15053020595190753755202),(465,129757876101284),(466,14499438108649850052614),(467,84122438541444),(468,57181517570055),(469,1153061707843207358),(471,563016480787832917),(472,140204444451032),(473,8449626720234194182292),(475,139652608172177),(476,247613699965951788104802156548),(477,5111754065357970177566575505481732),(478,57180846399558),(479,4575269962973801226306),(480,68726255427644),(481,8449613206687674122437),(482,76775276047720187724161159),(483,15638257893),(486,8412688192243149996164),(488,563005484463325237),(489,5608368711287790272536),(490,35738289086509),(493,1764745442952505436582666146332690),(494,238718269719232517),(495,59380607868976),(496,47834259382294),(497,41875671877318312831711405043302408316),(498,968391030758752320),(500,1040450275608510599),(502,932341889620869256),(503,136904567349461),(504,2535603289866416006226934372024386),(505,990909028627521670),(522,32039965719555534494482498),(523,9298226478422493921332),(525,1035937327514755217),(526,140200685781134),(528,96766755176583),(529,96768634265735),(535,65289853423427077526061157),(539,139103522553920),(541,15503909017),(542,68726255534148),(543,77380661434359819607326882),(544,1153061709319823575),(546,14430150708),(547,9408875424267852464334),(548,623991301447129644030468358197),(549,1148538865957093530),(550,5192928282312324474437675840405666),(551,999917878962077846),(552,14647097636781151133702),(553,10268852361),(554,468421095859994629),(557,9076798001593970188423),(558,968377284111614004),(561,262470492037476332793661702193),(567,7895855050620284878913),(570,1153061707843231934),(575,122058542899342),(576,1031443076219510932),(578,1148554258918416504),(580,124805576818740),(587,936862533759115409),(589,14832804046),(601,140204713033943),(606,1324141310420336646),(616,999917877283963025),(620,959370085729984564),(622,68726389776469),(631,75318694191126),(635,56825564333195514358210581),(638,574473393843658247406673633301),(641,65289853238766847010840636),(643,1040450275608510671),(644,68723839246372),(647,16980582613),(648,126456722956352),(649,37782769249645837886734396),(661,990909030103982132),(663,118211325739161),(668,9445881502405955821775),(679,9187523500929902125108),(685,56825564738566216843952152),(691,468430992672546863),(693,66527634972742),(694,117110941712436),(697,1148555360443424943),(698,135802303840308),(702,468429893161033796),(704,17114832948),(706,9408879927867479441540),(708,37480722248663321169739820),(712,138554371768492),(714,138554371571884),(724,131407076245678),(739,116556286443604),(753,1026902637650149428),(759,139652406370436),(760,1148513574035144756),(769,783716505988833332),(770,140204444663961),(777,105009669398553),(784,117658012811350),(785,9113736533434378256436),(787,56630687809558),(790,8523395679932774629508),(791,139099228020788),(792,9150611950002508628028),(797,1153061708313116862),(798,1135032458745126981),(813,1769950938648330244),(814,1787965337157812228),(816,1751958533056086060),(817,1823994134176776196),(820,9334737104521325355032),(821,792729751416569992),(824,1148539962515472529),(825,57181517570073),(826,4362461216),(827,25389877416323669033009156),(828,77077212084469148891095092),(829,140754468667607),(830,1143996224605945880),(831,6308945939),(834,8322211925),(836,936828446482432135),(837,3350817),(841,84122706968628),(844,3252519),(845,141303955292224),(847,9297843628468399939605),(849,14352044320389790793794),(850,1783483730447679532),(851,3911137635074283503682),(852,1819512527466643500),(855,117108257243272),(859,864775251229179968),(860,125351507066965),(862,1463728156904374316),(863,1787965338097491988),(864,1463728157374275628),(865,74962108715263623284949125),(866,14794766178158820032578),(867,14942340130748496445506),(869,140752186966229),(871,684626312559992856),(874,307041169597790880169370075156),(876,1819512527936544812),(879,10000318516),(880,1031427678694064180),(881,56631157776409),(882,544991085953859592),(883,122060489080974),(885,633902376145346312359803142166),(886,137999716352052),(888,122060555886739),(889,1139528917520515124),(891,116009483796532),(893,468430990793498671),(897,77077138351540447627845684),(900,1787965337627672585),(906,102815344263220),(910,139102651064468),(911,8560320682279046381620),(915,7969682573057879343156),(922,35738288857105),(928,88557727289282728248647726),(931,136904567341142),(932,140754602918104),(933,9445867978961011998827),(934,1148557008637190350),(936,118757524570164),(944,33551491928950896100589612),(945,68726255263761),(947,1135026966891733116),(957,1117012568181407864),(963,37782916837110875511423042),(975,140204712845502),(980,1153061709319733421),(986,138554371514557),(993,9445872501803837989012),(994,562985691106394148),(995,4026966036),(1000,563007134804484113),(1002,1116972980930379896),(1006,3911164658871674519556),(1011,68725584339004),(1034,1031445275444158597),(1042,67626878091351),(1045,77078171661973341225738360),(1046,563009333223923780),(1051,46733271146521),(1053,468430990793293846),(1054,10773348945741916348420),(1056,47830903496724),(1058,35735805804561),(1059,8254898198),(1061,139653278244933),(1062,4161183766),(1067,633902376256026776802060451862),(1069,106115691282594),(1071,4058752127208035762239),(1073,51682885623830),(1074,8191345279405674504296),(1076,5192928275054083547768540738609174),(1079,1108007568553976006),(1081,468430991934496847),(1087,563016480653590596),(1089,8120885333),(1091,3557064724),(1092,623991905946860888497117528197),(1098,140754602696880),(1101,68723839180832),(1102,936845489248239751),(1103,60480052568151),(1105,84122639433780),(1108,1044961022799651021),(1115,140204712829116),(1117,1148539965535813825),(1118,8449599695888791535749),(1119,1148555359436914863),(1120,118757524570245),(1125,17614360195767043513140630773060124676),(1127,77380661434359819607441570),(1129,11207589910),(1130,4026966052),(1131,139102651064516),(1132,563007134804443172),(1133,1148557009710989474),(1134,16980336855),(1135,139103120875733),(1137,57181517258799),(1138,4161183782),(1140,139100905914530),(1143,54431530385428),(1145,4612100396326712680473),(1146,1026926273861558336),(1148,4058752127208035762198),(1151,631425893780959848112539213892),(1152,68727664549933),(1153,140750441808034),(1155,83015275585544),(1156,126459139006569),(1158,562996687028002841),(1160,140202632241302),(1162,563007134804647956),(1166,46732801245209),(1167,563009331411722260),(1169,4612172464368527114300),(1170,29139205824517),(1174,563000536661000252),(1178,83571205636120),(1180,382835108740366361),(1181,68726725025851),(1184,47834259308569),(1185,108308070047826),(1187,3557081110),(1188,136354743648361),(1190,140202162200723),(1191,47833453740057),(1193,47833453936662),(1199,35738154639377),(1200,936845491127328910),(1201,563000534983155732),(1203,1148553160883421371),(1206,66527366406229),(1208,9371945894126724235406),(1212,83018967040070),(1213,122055858217102),(1214,70126147029229946415054908),(1215,106115557081250),(1217,9150620954450769649686),(1218,9150620954450769625110),(1219,563007134804615245),(1222,136905708339353),(1223,1116971880478351369),(1224,990910679707410631),(1227,936845491261546632),(1228,140754200477909),(1232,16711868609),(1237,1116976830361927800),(1239,35735805788177),(1243,7181320242),(1246,8560320698774942154901),(1249,68727664844860),(1254,544994935452770372),(1256,56631157776406),(1258,1139547059529613432),(1259,7305658333200229924999),(1261,56630687973398),(1262,9076843046387410083975),(1267,57179168186376),(1273,495453140528324646),(1276,66527701630993),(1277,309517956186227376959327993862),(1279,136354274590840),(1280,56630687997974),(1281,633902378396380561943999946914),(1286,119688268305299409180672066),(1287,139653278539881),(1289,1153061706769375394),(1296,1787965337627713540),(1297,77078245480481431733387414),(1298,7181500464),(1302,4160954387),(1304,454892702778163205),(1309,609133602644171254339820191764),(1310,999917327528108167),(1313,68725852823612),(1319,1117010369560707136),(1321,17114800341),(1322,7181500496),(1323,140200551743650),(1326,16912310332),(1327,837764099563724943),(1331,1117010915222388856),(1333,109408386940936),(1335,1148536666665402503),(1336,1139532215585603648),(1338,56630687997977),(1343,56630687506451),(1347,17114833084),(1352,170159130188563171226741929090170740588548),(1358,1148548761762930878),(1359,2535563671855190409825249164050436),(1362,1153061706366836926),(1369,14647012049694654382098),(1372,77380661420849021262217422),(1376,563007134804754509),(1377,54432000286740),(1380,1153027620231037090),(1382,56629211316271),(1385,468418346275250181),(1387,9150566960191495512184),(1389,1677885447),(1393,1117012568382251128),(1395,139104933036248),(1396,17114800344),(1397,117571947131190957394460738),(1399,4612154448318535573557),(1402,17114800281),(1403,563005484933062709),(1404,382851053739630612),(1405,1144032513120985220),(1407,6913015887),(1409,118757524668551),(1410,118761685459092),(1414,140204712829121),(1415,51682885648409),(1422,57179168251921),(1423,55531042127892),(1428,6778675277),(1429,140754603065534),(1431,1121518367771656385),(1432,990910679573217413),(1433,3910998008641286930471),(1434,468422194498838549),(1437,120960776265873),(1438,1153061707238989974),(1439,17593863929873),(1441,60480119382033),(1443,138554371571901),(1444,113812205592726),(1447,5839020054),(1451,4612140928723359014937),(1452,1153060608197116066),(1456,16980582615),(1459,562985691710398496),(1466,83020040822869),(1471,17114800360),(1473,81917643235378),(1476,122058542571662),(1478,59380540940373),(1489,562985691710398512),(1494,140204713017564),(1495,140204713017557),(1499,122060287877265),(1501,139102718173331),(1506,112710277824657),(1508,309517955485170030217508569094),(1512,563017030610559046),(1515,140204511772865),(1517,140204511518913),(1518,14905446628855973806124),(1519,51682885484569),(1523,50583374045252),(1526,16040902799),(1542,1148536116573946006),(1543,17114800343),(1544,57179973738535),(1546,57179973722149),(1550,119860794368133),(1553,1116976830227726456),(1554,30830043577577798159613956),(1558,1031444175731146949),(1561,76170886956420413485908132),(1563,59243969834169127742054424),(1564,8191327264454321799303),(1565,32039965719555534293139522),(1568,247607957346947703477347958790),(1569,140204712976591),(1570,1148554259388268664),(1574,47832916992025),(1579,1148557008704282786),(1580,9445881440825787473945),(1583,468418346409467921),(1586,1148557008704356527),(1590,126457663250599),(1591,9999712309),(1595,68726725238869),(1597,140752388268240),(1599,563009333223759925),(1603,4612154448319676424245),(1606,4612100396326377136153),(1608,105009199357977),(1615,14430150864),(1616,68725584339012),(1619,68726725271643),(1621,743162664973017148),(1622,68723839320109),(1628,47834259169287),(1629,16617114680374698624529915933179961362),(1630,262463237486299344951694114820),(1631,68723839246356),(1633,1143997873940561973),(1638,2150150838898976576435571438854166),(1640,1135037412990746772),(1641,56630687973383),(1642,2535563671855448907461402672087084),(1654,1819512527936520224),(1655,1062975420302393508),(1659,9335020855490260271167),(1665,122060287942864),(1671,51133398310982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12cc25483eb09d9 0x1ce26086430e9a 0xda441b87411079 0x1ac40b87390042) (w 0x416441800d09f6 0x3408288db0891 0x9e456685e90982 0x41601881170aaa)) (q (w 0xb9432184a904bd 0x11b439681750106 0xc444185ed020a 0x17142b381be8107) (w 0xc1c48f82910b06 0x2a7a082c2d30fce 0xe7c30e812306ea 0x19a0d4c3870b06))) (q (q (w 0x9ec0c5868706ea 0x2f22033c2d3037e 0x1bec0ce85c506ea 0x6a403381f10ace) (w 0x1f9c065810501aa 0x19e04385e905a6 0x62e0d18aeb0d19 0xfec12b859d0b71)) (q (w 0x68c34686a30cc2 0xda448f8295042e 0x1cc41e0808701b6 0x6a616987e70196) (w 0xebc001830100cd 0x9e44868acd0092 0x220c26082d3066e 0xf5412b81be8007)))) (q (q (q (w 0x36c1b481051746 0xc39683af010e 0xb4c19b87e70352 0x32c441808306da) (w 0x10da001c5550062 0x2dc0358579171a 0x1ec4441800d0bd2 0x17141c3818a8093)) (q (w 0x1f9c14882950b82 0x19e04380cb066e 0x2bfc09186151585 0xe2c47785268107) (w 0x40c2da8233046e 0x123430a8cd50ec2 0x19c16b8083004a 0x1ee41d78087060e))) (q (q (w 0x1ec439280db0092 0x32c00187b3149e 0xe2aa85ed0062 0x30a012c28b01f1) (w 0xd4c32e8a210502 0x7d420584770852 0x32c2c481230d8e 0x103438440318d4a)) (q (w 0xd341fe86d50732 0x2b6c018839b073a 0x20ea018c6a50196 0x64c0e08a2106ea) (w 0x1b64352803101b2 0xc618283030196 0x5fc01781250035 0x6a017c0a104ce))))) (q (q (q (q (w 0x23c136808d113a 0x77c3b3802f0be2 0x17a4260800d019a 0x62024c301005f) (w 0x113c12883e3092e 0x2e34402858f08ba 0x23c20d822f0af2 0xbc52b818902ee)) (q (w 0x1c64024832304aa 0x3449a895f0b02 0x1c62033c5e90982 0xc410c804913f2) (w 0x177414c40318636 0x106c2108c0d0dbe 0x117452b808f04da 0xc2024c00d005e))) (q (q (w 0xc6181830505ba 0xbc52b81890091 0x3401887350e32 0x24d454385550592) (w 0xbe01280670592 0xbc40b838f0d71 0x45c2aa85e9001a 0xbc2c08174805f)) (q (w 0x30e4147402f8006 0xc64a6846101e6 0x62024c4c10006 0x227405d8091013e) (w 0x100c200801880cf 0x3032033c067013f 0x288c0bf85d50016 0x1bf205bc5e90982)))) (q (q (q (w 0xc8c12a82610846 0x49405b830114ae 0x82a061c00d0dbe 0x227405d808f013a) (w 0xeb410481c509ca 0x17a4006807700ce 0xc8c38186ce813b 0x5aa05dc301062a)) (q (w 0x74206cc67900fa 0xc8c2c1823d0b32 0x41613082051686 0x130409280d90035) (w 0x10044b04117819a 0x2ec0b7826d039a 0x19e408b80b714ae 0x1bf4260800d0186))) (q (q (w 0x1cc404387e7020a 0x2ee2aa80cb0e66 0x27ea061cc770339 0x33c36f80830086) (w 0x1b1c2e18afe8247 0xd2c3548ca1084a 0xa6413b8c37159a 0xb3406186150246)) (q (w 0x21c05d82c905aa 0x1cc41d7872f035a 0x2ee2aa80cb0e66 0x1b7c061c125016d) (w 0xb0420c844a8247 0x62e03b809d00ce 0x1a041cc8353000d 0x16cc1548149025e)))))) (q (q (q (q (q (w 0x17f449d827f0576 0x67651680cb0fce 0x238c352836f05f1 0xfec38881a98196) (w 0x9540c5819d08c6 0x32b41928323145a 0x2b6c24581230602 0x1f9c06786df04ea)) (q (w 0x21c065860d14ba 0x16e20c5c55512be 0x29743b081b907f6 0x21c06587e70c1a) (w 0xe7c57c85ba8367 0x6cc48085830b7e 0xc0c1808133063e 0x148c15541bf860a))) (q (q (w 0x160c2e0839f0b6e 0xc0c18081b31202 0xfec0d441c5860a 0x71412e84630353) (w 0x2dc08381bf01a6 0x1f9c2f484c10e22 0x21c065860d14ba 0xc0c180855512be)) (q (w 0x71608b80b6837f 0x62c0068301037e 0x70c65e41bf8176 0x41c00e82ad0552) (w 0x32c06180b70036 0xeca0e8c0cd0e22 0x9d424581690072 0x5dc14c84f70bb6)))) (q (q (q (w 0x1c3c0d681d114ae 0x28b43068a5d001a 0x6742d7823e83a3 0x6a40dc419d9276) (w 0x32c3068a5d033a 0x28b41928cad010e 0x25820cec32304ae 0x295c0b7801b183a)) (q (w 0x1c540a880b7013a 0x6b40668679022e 0x95c0e8819d0ffa 0x32b4192832304aa) (w 0x257c1e0818b037e 0x155405d84c1001a 0x126460e808c82df 0x7120c5c2b90036))) (q (q (w 0x62a091c00d0246 0x9b404e41a9811e 0x48c52b83130352 0x1afa04ec00d019a) (w 0x289436c86a50326 0xc1418e831b0426 0x64c00941b98196 0x19d410986a90d4a)) (q (w 0x31dc08140138196 0x2b6c04189fb03ea 0x70415641bf8196 0x6fe06581bf0256) (w 0x6fa0e2c09d0e21 0x6e451680130642 0x1c4a009c2d5059a 0x1cd40e28013013a))))) (q (q (q (q (w 0xb3416a82c90372 0x12405d816f0aaa 0x1a22024c02f0006 0x6459d840102b6) (w 0x15c02886e702fa 0x67418084d1024e 0xb942648017176e 0x91439685ed12be)) (q (w 0x4c44183af0fde 0x1fbc122846d0e5a 0x12416c87f3075e 0x220c2aa85ed005e) (w 0xc439240138006 0xb9c543402f8982 0x343cf84b3049e 0x19840af81b28093))) (q (q (w 0xdbc069833a80a3 0x2c741cb813506ea 0x45c38283ff00e2 0x2dc06181070dbe) (w 0x1f9c3d9800d0602 0x1ec42aa80490f72 0xfec22a4057805e 0x1a04362800706de)) (q (w 0xaec1548149021a 0x1e51685fd04fe 0x1c458e8259072d 0x8c417b40bb87fe) (w 0x2ec3828051013a 0x1c5168761047e 0x1ee404387e700ae 0x1ecc3d8802f0092)))) (q (q (q (w 0x211a003c5550f4e 0x295c30c80b7020e 0x15c003820d0b06 0x1e00680490f72) (w 0x1ebc53781ad044d 0x9407b837d0036 0xb24392894d08c2 0x2e45994025800e)) (q (w 0x1c1413b83ff0556 0x1b7c08381170532 0x1ecc00680c3016e 0x1ebc0d683010592) (w 0x1c02487b9075e 0x1c12017c5550f62 0x33bc6064051813a 0xd2c63b836b0af2))) (q (q (w 0x1c458e80bb072e 0x834034805107fe 0x28b422e80b714ae 0xebc3d781ad005e) (w 0xb2401280490f72 0x1ecc52787b1000e 0x155400685ed0026 0x5dc52b40038006)) (q (w 0x262003c09d0246 0x148c1cf4013929a 0xc7c5e486190b6e 0x251c42681c30602) (w 0x2cc3f582b30256 0x9e43e380d101ae 0x4c395895f0e16 0x17a426087bd0fca))))))) (q (q (q (q (q (q (w 0x1faa009c7e30aaa 0x4e00982d300e6 0x47c29783810e4d 0x4c006846102ae) (w 0x48a012c0030f56 0xbe38580130602 0x1cac4af80070e15 0x1eac009800d004a)) (q (w 0x130401840078006 0x2dc0838844804b 0x1c2a017c301005e 0x1cac0178735013a) (w 0x4c00382c9004a 0x1f7a003c0030f56 0x19fc54f4013807a 0x41401188730d4e))) (q (q (w 0x9c0c38d0f077a 0x963e388d50476 0x4c3f582790752 0x1f7c1b887bd0fca) (w 0x1f7c2aa86730fc6 0xf43f5402f8fc6 0xbe3ef802f05a6 0x8141ad85830d81)) (q (w 0x1a9c412403187fe 0x144c2d68d0f0c32 0x1664018802307fa 0xdc43de87e510be) (w 0x6f44f940498ce6 0x8c04085b1001e 0xc8c12a82610e16 0x17b4339872b0092)))) (q (q (q (w 0xbc00987eb0fc6 0xc00387df0f56 0x7ec14b40498aaa 0xd6427a857b0b36) (w 0xa6a028c371113e 0x6b4339872b1146 0xb3416480510fc2 0xbc00987eb0092)) (q (w 0x1ef43f180070fbe 0x155400187ab0fca 0x1e10885f08007 0xcb413580110be1) (w 0xbe00682e90622 0x20dc13c80cb050d 0x345094049923a 0x182412640518c96))) (q (q (w 0x279a02bc6390666 0xc4402b406980da 0x1f400d40578592 0x1ce006837680db) (w 0x44c00c40038006 0x2761f084b48133 0x6ac0ed84210189 0xd5c2be40b382a6)) (q (w 0x123430a81028177 0x24b41a5897c8187 0x34e441830a818b 0x40e19a80111591) (w 0x2c7c215840b077d 0xdcc28c41059476 0x190c220410d856e 0x6bc08f810c822f))))) (q (q (q (q (w 0x3102091c46106f2 0x8340e7804b8096 0x147401c82bf02d2 0x33c06a8199044a) (w 0x1ce465f850905a6 0x3413c806b039a 0x13ec06588830bce 0x13040918003078e)) (q (w 0xc27c83c705e6 0x1ce4321805c8247 0x13040d3872f190e 0xc00681230aaa) (w 0xc84512802080bb 0x7fc4868837124a 0x147c2aa84fb0196 0x41c1a881048247))) (q (q (w 0x6e4010884d03fe 0x20dc10a890d06d2 0x179c28f80db110e 0x155435c84c10196) (w 0x176001805d0246 0x73429d88651111 0x41c4a381bd01e2 0x45c22981af021a)) (q (w 0x179c4a6846106f2 0xf1c17985550982 0xb0c1ee410589f2 0x36c49c81ff0056) (w 0x13ec0828725032a 0x41613c80cb0a3e 0x190c6218a71119d 0x23d43d783d10f72)))) (q (q (q (w 0x34260805d020a 0x12a02ec0030bce 0xafc106804b8376 0x122c112851d0072) (w 0xcdc5c180c501aa 0x14241698cbf0332 0x13ec1e3806b02ea 0x32c00185e7001a)) (q (w 0x293c13c88830fe6 0x5d2035c05d0bda 0x1ac3f780bf190e 0x17b402e8a4f0aaa) (w 0xd441e8405d9106 0x31608c813e80d7 0x41617983110161 0x28ea086c4f9078e))) (q (q (w 0x196c1fd8697097a 0x28c42068b29067e 0x9e431e88050852 0x840244119902e) (w 0x155456d811909f6 0x12639c869f102e 0x20da08cc06b0e5d 0xf1c08c812380ae)) (q (w 0x130406581910092 0x147c2f383190c96 0x174069843b001a 0x13e408241278006) (w 0x32c0c880490232 0xc6432584c10876 0x1304091851f0bce 0x34c00685e70c96)))))) (q (q (q (q (q (w 0x176093800300ba 0x14644de83cf082d 0x13e41e381ad0a2e 0x15e41a5882c820b) (w 0x13e40d685170a32 0x48e14181a48233 0x49e047826d0179 0x10fa08cc3c70231)) (q (w 0x7620a4c4c10c86 0x7940de82a70606 0x205c16d85950442 0x177c13b81490f72) (w 0x7401a86070832 0x32c1e783650032 0x145c28c89bd05e6 0x179c27c83c7035a))) (q (q (w 0x76006800300ba 0x72c03b812513ad 0x22fc2f84125870a 0x2d40468a5e8293) (w 0x364045807d1222 0x1d9c09286df0036 0x2c7438c8113002e 0x742aa863d05b6)) (q (w 0xc02e81410982 0x41c123401d801a 0x6f415382ab0602 0x79413b85d70bba) (w 0x8ac1b280350532 0x26f41e785950442 0xf1c0d685170a32 0x1c3a01ac00309f2)))) (q (q (q (w 0x33c2f189af024a 0x6c40c4814880fb 0x2cc29b408d8536 0x22fc38783490dda) (w 0x257c52b85a30392 0x234164817700be 0x179c1be872f00fa 0x1f41be87ae80fb)) (q (w 0x7401a81a70982 0xc00684c10282 0x3401d401d80ba 0x8b201dc8830006) (w 0x165408c848b137a 0x6b428b8519079e 0x17400184f9078e 0xdf203ec03b02ea))) (q (q (w 0x5d403e87ef00ba 0x76441801d0076 0x7600e805101a5 0xee109866319d9) (w 0x14634c80df0cb9 0x7400181170025 0x17621d80028027 0x43c2df8cb90589)) (q (w 0x15ec10f89c3022a 0xe415f407d85a6 0x894070851d041a 0x33c0cc83190fca) (w 0x9c0c3848b0fc2 0x1f94169823b197e 0x1fac3e287bd0fbe 0x1f43f083c704f2))))) (q (q (q (q (w 0x1f9428f82d30476 0x1f7c09487eb0f7a 0x2254501844c811b 0x1324059c31117ae) (w 0x2343d5864b0bce 0x4c001800d00ba 0xdcc00d405d803a 0x2f1404883d7029a)) (q (w 0xbcc0e68019044a 0x49408984f9078e 0x1b4412b8660811b 0x17ec61d849107be) (w 0x270c1a7810f18fe 0x1f84577857b043e 0x1c2c0898171011a 0xb4c65f895f019e))) (q (q (w 0x1fac3de87e50632 0x1eac32580b2811b 0x342608555011a 0x17439580030bce) (w 0x6ea046c01d0026 0x2ce13c87c500fa 0x11d4058c3c70161 0x1eac158864b0fc2)) (q (w 0x110c02c84b10166 0x309465c804f0b7e 0x35c06889470472 0x31340a581110602) (w 0x174395808d0fbe 0x147c13c80130fd6 0x1ef43f280030bce 0x99c1294013803a)))) (q (q (q (w 0x168c0e483150142 0x17c402f81a8809f 0x1c2c092804f019a 0x1fac01a87e10ec6) (w 0x4c260800d0282 0x94a01ac01d0006 0x14dc37680a503b6 0x72418a88bf0692)) (q (w 0x179c00380f30b46 0x4c001800d0992 0x10840c54059806a 0x17c402f826d011e) (w 0x1c2c02784c9002e 0x1643958111108a 0x1f7c0098003001a 0x1eaa01ac01d006a))) (q (q (w 0x4c00e8035005e 0x762c58bac8027 0x26f200ac1770029 0x1b7c370402f862e) (w 0x1dc036403585d2 0x35c0dd884c80b3 0x32fc28489c30256 0x6a02ec90105a6)) (q (w 0x3a036c4531182 0x3e1c48c6d00aa 0x17a443783e7193d 0x4c22c8413088e) (w 0x2c186838880ab 0x2d9c095884c811b 0x296325827c8143 0x4c2c281f301fd)))))))) (q (q (q (q (q (q (q (w 0x104c22c8507001a 0x251a02ac01300aa 0x135402a40b39442 0x2d6078801a80ab) (w 0x34e0bd814d08a5 0x53a06cc68b0741 0x34045808f14ae 0x37e26983c2811f)) (q (w 0x38600684c30689 0x139c29c807b06bd 0x1fb432381f70982 0x122c01980e108be) (w 0xb4c1d88cc280f7 0x48405a40e188be 0x9cc2298143028a 0x2d8416f845f01c2))) (q (q (w 0xb7a03dc48b00f6 0x98c21840b596c2 0x104c22c882114de 0x38603d848b0fd2) (w 0xfb4033808b0035 0x24400c40ff80b2 0x16457180ff017a 0x18e0068062817b)) (q (w 0x18c40f890d0e6d 0x1ee03d882101c2 0x11840ab89910a5d 0x122c03d80e1801a) (w 0x3fe2f2824880f7 0x18ea087c2670cd5 0x2c22b411597da 0x9bc0a885cb02f2)))) (q (q (q (w 0xd4c56941178832 0xdcc1e486c28253 0xc442e98aa5080a 0x4ae325820917b6) (w 0xc440958a67016d 0x434325820915c6 0x4362f4864b0982 0x43440189491229)) (q (w 0x13ac22c87e901b6 0x2084260864b1176 0x59c40f87370916 0x2684086c07b0f6e) (w 0xb7c34d867a8257 0x50603d810d08be 0x1eba0a4c45f01fd 0xd143d5814900d6))) (q (q (w 0x504261800d0916 0x1ee086807b0256 0x1ea086c07f0485 0x90c10d412b960a) (w 0x118409580f11846 0x1e603d807900f6 0x116441084c10149 0x192c02b896280f7)) (q (w 0x36c41085e90982 0x1cdc03c807b0fd2 0x343db8167103e 0x1ee006820a80af) (w 0x240a052c00d10b5 0x34474412b801a 0x17e006805e8283 0xb9a0a9c00d12fd))))) (q (q (q (q (w 0x34114415b801a 0x59e00685f082bf 0x2d620b4c00d0c05 0x3462b416f801a) (w 0x5de006862c82e3 0x6820bcc00d14ad 0x34152417b801a 0x62e006870282fb)) (q (w 0x53a09bc00d026d 0x34081414f801a 0x1e00680068207 0x14a0cac00d0899) (w 0x18c410400d801a 0x18e47987e880a7 0x15c1698c6f0861 0x18c25184590826))) (q (q (w 0x15c03c8053103e 0x29419840538e6e 0x4fc072845280af 0xc3c61140638286) (w 0x38408f89ff027a 0x114a052c05308c2 0x55c052800b12f6 0x2e029811f0986)) (q (w 0x3840ab837f13fd 0x15a005c00b00a6 0x2a029c12b04d6 0x6ec3e2405788be) (w 0x15c2f28ae6814b 0x2bdc40340e18016 0xb7c07f89a10f76 0x1e402b80e1181e)))) (q (q (q (w 0x5ec081400b8016 0x5345e2405380a6 0x15e05e877b01da 0x208440f8b0d13a9) (w 0x54a03cc00b0f6e 0x192c0ca863b0b46 0x313418080e18bce 0x12c400587f7101a)) (q (w 0x38618880e081cb 0x204c3e988631875 0x107c00587f70222 0x184c1d540ed8e6e) (w 0x39407683b50c96 0x1cdc40687b71042 0x3332072c00b0fee 0x204c16b811104f2))) (q (q (w 0x3b600587370fee 0x11cc0058b0f0fed 0x39639b80e508e2 0x1edc072846d0909) (w 0x1202072c8210016 0x258c0678631032e 0x1edc41080e1188a 0x3fe072880d00f2)) (q (w 0x1e407f8c8d0fd1 0x1e2072c73701ca 0x215a03cc0e501da 0x1cdc088854b06e2) (w 0x192c00587f700f2 0xf5a03cc7b71042 0x6ea04bc0970b1e 0x9e440987c51136)))))) (q (q (q (q (q (w 0x66c55986a481cb 0x204c3e980e50f8a 0x4cc06880d705d6 0x4445b3830504f2) (w 0xf5a072c00b0fee 0x9b415f8591085a 0x1dec048819700ae 0x258202bc09f0946)) (q (w 0xe0c1f9829f043a 0x1684051896707ee 0x1c5c04f8d0300ae 0x20342f380e50302) (w 0x207c0f984a30992 0x20340c188210632 0x2c3fb80790e6e 0x740f9882a8123))) (q (q (w 0x2cac00580bf02de 0x190c25087a902f2 0x1b6c1d28cbe81db 0xdec1698a43096a) (w 0x15c1ec815501ff 0x60438b809f09d2 0x128c08887d301ca 0x2c3fb8319103e)) (q (w 0x24407684c903e6 0x15e41080790e6e 0x95413080bd0e2d 0x1fdc48686848123) (w 0x1fa403c87370016 0x9ac03d405780ae 0x1edc039882080f3 0xd042ec86c2817b)))) (q (q (q (w 0xd8c0d780410866 0x39609e89ab036a 0x1b2c278818f15ad 0x114c4d586ae81db) (w 0x195405f8bbb102a 0x2f418c800b01da 0x15c01684a308ce 0x200c4a487d0805b)) (q (w 0x114c57180e50e2e 0x190c37884e9103e 0x119c0f987490992 0xb402b80f50946) (w 0x7bc342402d817a 0x16a42f380b081cb 0x2e8c1808b2b154a 0x2cf40af81510122))) (q (q (w 0x208426484ed0de2 0x2f400587f70d0a 0x2c602b802d0fd2 0x2a940b183cb0579) (w 0x26ac0d7884d0602 0x13b407280b1020e 0x208426486f108a6 0x1fa405e800b0fee)) (q (w 0x200a058c057005a 0xb4c05880ed8782 0x2f400587f70d0a 0x2132058c02d0fd2) (w 0x1a1416982791976 0x198c1068bdc8257 0x2e24669807b0122 0x16941fa880d08fe))))) (q (q (q (q (w 0x4ac1808b2b08ea 0x258c19c80d501ba 0x2c424581cd0932 0x1f4c41084c90812) (w 0x1fdc34282d31026 0xb43f480bd0016 0x5440488ba28163 0x213408381ef02be)) (q (w 0x132405884e10de2 0x1fdc34280571042 0xb43f480bd0016 0x2c07287f68123) (w 0x10466a894281cb 0x1ec0d78093041a 0xf640538b490036 0x10618183050602))) (q (q (w 0x24e04a8097029d 0x10c3528451197d 0xdcc15f87d5041a 0x1043bd80930072) (w 0x102448882e302fe 0xc1426486f108a6 0xc0407282250606 0x1f4c41084e50122)) (q (w 0x1fa43fb86851026 0x275405884e100ae 0x2f418c800b005a 0x28041d1880c8073) (w 0xb43f4800b0fee 0x26140d783a28083 0x89401c81071356 0x10244ea831901ca)))) (q (q (q (w 0x2c3fb80b109c2 0x15c01687e9017a 0x1a1416980ec8073 0x102048c00b0fee) (w 0x4f408389ab035e 0x1bc422980e5044a 0x208426489d50632 0x1fa4048803900ae)) (q (w 0x24e00580bd005a 0x29204ac0d30279 0x6bc0208595041a 0xc0404a81071356) (w 0x33c06a80dd0256 0x24c24584a712c6 0x132404884fb0072 0x275434282d31042))) (q (q (w 0x204c3e9802d0fd2 0x2c05e82790fee 0x9ac2ca402d80ae 0x1cb201cc1eb0a2e) (w 0xc4408a40418c42 0x15e083841d0992 0xb7a048c2030ff1 0x78a049c02d0a1e)) (q (w 0x1840fb8137003a 0x24c16f84a9017e 0x217a049c00b005a 0xdc407f8c4d0b32) (w 0xfe462f40958a96 0x191c12f84e70e0a 0x1ec428883710f76 0xcc0058b2f0f5a))))))) (q (q (q (q (q (q (w 0x25e251802d08ca 0x1eb4052c65300a5 0x1ec2053c02d0016 0x40a058c033014a) (w 0x1b8c05840bd8ca6 0x25c258802d014e 0xa345988366812f 0x194c27889990b9e)) (q (w 0x194c0ae84a308ca 0x5f439240b188ca 0x25e01680b1012e 0xb40058a530ff5) (w 0xcc1d888108163 0x34c065809481a7 0xdc422184650946 0x119425180d30222))) (q (q (w 0x24c04b802d0162 0x474529873a812f 0x31204bc02d012e 0x29401640b1819e) (w 0x2f2069c0970f56 0xcc05687b11922 0x34c053802d14ea 0x31407886b6814f)) (q (w 0x294392846b00c6 0xb2053c0a7005a 0x29c5ab87ef0e8e 0x1cb404b87df0126) (w 0x1b8a005c00b0c42 0xcc3f187bd012a 0x24c0538097005a 0x24c053890d0016)))) (q (q (q (w 0x11ac0588cbe812b 0x29c04b802d0e56 0x204204bc0950126 0xcc398846b15d2) (w 0x642e988a8815b 0x283427683d91572 0x13f45f340b18916 0x178401982230162)) (q (w 0x191c65f845103ee 0x102466980cb0992 0xce41ac8a0c8163 0x32fc22880b10e5e) (w 0x102466980cb0e76 0x11ac4bc80628163 0x26dc1b884090162 0x25c056840904f2))) (q (q (w 0x24c053800b012a 0x21a44a9400b805a 0x1a9416280b2805b 0x206c10980938196) (w 0xc9410782350606 0x256492832911aa 0x3a204bc2e1101d 0x9e40a581110426)) (q (w 0xff420786a6814f 0xe5c4a0844307f6 0x4c44a3823907b6 0x52c0888c4d01a2) (w 0xfc2056c00b0aaa 0x27441258aff081e 0x155408882011282 0x1baa058c3710016))))) (q (q (q (q (w 0x64441140b386e2 0x2e41578092817b 0x249433a809505fe 0xf9400585550426) (w 0xfe464f40b9817a 0xf9205cc0b9018b 0x4bc42640bd817a 0xd2c3e38399063a)) (q (w 0x155438e88d7019e 0x1b2c3b340d38016 0x34c32a8c9f0e32 0xc6422c800b0bda) (w 0x2e405e80c50302 0x2f60c887ba8173 0x6e43f640c59046 0x25417f82cb05a2))) (q (q (w 0x2c2aa8213124a 0x12204ac0b9018a 0x203c3f585eb0986 0x752024c00b017a) (w 0xd0c05d8c1107f6 0xb44049804711ca 0x20dc0108adb063a 0xda406d855504f2)) (q (w 0x6040fc80478016 0x24c02387ea8127 0x32c05c80950092 0xbd43d640478ff6) (w 0x11e40d80468093 0x5dc131814702c5 0x128c26183e9193e 0x104c22c88110a0e)))) (q (q (q (w 0x1bc0ff40938ff6 0x1fb406d806b0272 0x25602380930196 0x32840c283fb01b1) (w 0x7fc01480690252 0x1ac40383c7015e 0x25440887ed010e 0x11c04980cb0aaa)) (q (w 0x1fe2014c81b0016 0x9e405540478092 0x1f1c03780bd0596 0x1263ed81390266) (w 0x33c06d871d0fd9 0x1263fd804900d3 0x2b6c1dc831d1459 0x7e4010816d0f8e))) (q (q (w 0x155446e83b7193e 0x1c6c03487db0016 0x208c0c887bb0302 0xa43fd88230092) (w 0x1fb403581a28043 0x221c0848c9f0d1a 0x41c16b8117076e 0x4cc3e3871b00de)) (q (w 0x1fec2618b3f0272 0xe4c3f640498fb6 0x124034c0cf01b6 0x29aa024c51f0ff6) (w 0x116464f844f07f2 0x238c061406b8986 0x1fb404181f519aa 0x594083812f00d6)))))) (q (q (q (q (q (w 0x9e43e38adb05ae 0x2c18387db0aaa 0x1fec0248069197e 0x8640d80290042) (w 0x2c02a81710ff1 0x32fc07087ac8053 0xa4264800b00aa 0x126010800b0026)) (q (w 0xea034c4c901c1 0x16ea01dc0d101ae 0x17ec30783df082a 0x61c01d805d063e) (w 0x9e40508509060a 0xb4c06b800b0aaa 0x107c034803b8f5a 0x4c02a87c10fe6))) (q (q (w 0x4c01480490016 0x1543f880210016 0x1f1a014c00b0042 0x1543fc88b70592) (w 0x56438640498016 0x1074083813500e2 0x192c1888b2b17da 0x1eb202ec00b00aa)) (q (w 0x147c02a805d197e 0x8400580130092 0x27c63d40298052 0x1c3432184c911be) (w 0x11c5d78579040a 0x2c02a85550ff2 0x107c039803a808f 0x11c02a87c10fe6)))) (q (q (q (w 0x84014800b0026 0x208a014c14b0043 0x2c0108439007a 0x4600880788077) (w 0x15ac0888b4f0161 0x52c01ec00b06e2 0x29a023c0210076 0x206c59a8049815a)) (q (w 0x11c010800b0aaa 0xee010803b007a 0x2c18480750091 0x842aa86730042) (w 0xffc38940478016 0x1554024805d94aa 0xc043a5406b8016 0x1ac1388c4d0092))) (q (q (w 0x2c00982fd0c96 0x1ac1b6804880d7 0xec2aa8029166a 0xf4023800b0042) (w 0x5da010c021008e 0x128c22c84131662 0x1a439d40298986 0x1cea01dc0210e62)) (q (w 0x8401ec72d00aa 0x24ec1dd40478016 0xe8c28c8579079e 0x1f439784f9078e) (w 0x142411d8199004e 0x1cc439980cb197e 0x11c334873905a6 0xee010803b0e4a))))) (q (q (q (q (w 0x12618880570165 0x2c2aa851f0c96 0x1c94169802480af 0x32c13c83a900ae) (w 0xf4c1b885550e66 0x11c005803b12da 0x1fc2010c0210e76 0x1fe2012c81100aa)) (q (w 0x206a01dc82300aa 0x1fba023c7f300aa 0x6a02bc80700aa 0x30b445e80df08b6) (w 0x99c4cb40698826 0x186009806080d7 0x1eb2037c0130fd9 0x33c48f40758616))) (q (q (w 0x1e6169857b0a06 0x8203ec17d0041 0x48403640838876 0x2a036c0630236) (w 0x119c03c40878aaa 0x3d43e140798042 0x1fbc03c87f90c86 0x2c3fd801308ce)) (q (w 0x1943d640798042 0x92032c08700f2 0x196032800b0106 0x1d6005807d00e9) (w 0x165410680050095 0x23540cc80270746 0xb4c3e380cf0902 0x119c27d80cb0c1a)))) (q (q (q (w 0x6da002c2790042 0x1fe45d78c43064e 0x1fec0098467000a 0x2c3f987f100ea) (w 0x82002c0650042 0x14013c46100da 0x5f403740058042 0x12e010800b1106)) (q (w 0x1fea002c51f000a 0x1403e80030096 0x9c01040038016 0x31c00c40038006) (w 0x1284295400583da 0xc07d81ad0dee 0x1fe2005c00301f2 0x19ca010c003088a))) (q (q (w 0x27740f240278a92 0x88426c83950396 0x7a41e78595168e 0x13e41e383a30bce) (w 0x6b44118027012e 0x8421c800b0e72 0x86001838d0006 0xe32025c0030889)) (q (w 0x174403440658006 0x12b408086f30532 0x1a600184d911ba 0x1d601083ef103d) (w 0x1d400181ad00d1 0x1a600180750542 0x203415a83710059 0x56c6228c650222))))))))) (q (q (q (q (q (q (q (w 0x128445b8643003a 0x1fdc00587371042 0xc010881f00d2 0x2e001838d05be) (w 0xe42ba89dd0ab5 0xe8c0f483cf05de 0x146200ec4f9078e 0x18341e383a30f6a)) (q (w 0x8600181ad0016 0x6b4005860d0039 0xb3435e401d8006 0xc8c2cd858306b6) (w 0x9845a182050062 0x164035402d87fe 0x40425180170316 0xfe400bc0030992))) (q (q (w 0xdc401686fd0046 0x1543968733083e 0x792011c5550e76 0xe5437e81cb00ee) (w 0x165426c82050442 0x840f48579079e 0x1cc427c83c70746 0x6b430685550046)) (q (w 0x1cc2016c0030016 0x7432585550092 0x154396802d0e4a 0x760be87370e76) (w 0xb614280ef0481 0xc6001856d0f61 0x5a024c0030ad9 0x7cc3868069813e)))) (q (q (q (w 0x111425187fb010a 0x1243d6406b8006 0x6b40358003088a 0x8466840758006) (w 0x2c30684f90746 0x1de0018101035a 0x204438881f300d1 0x44442284a300ee)) (q (w 0x1a9a03bc075004e 0x92c5e8840f0b32 0x189c4ed856b10be 0x1554065837113a2) (w 0x7f4110800c80f3 0xf3c26c8595072a 0xf1c1d1802103d2 0x6b4005860d09f2))) (q (q (w 0x1e4018400d8006 0x1d40888077001a 0xc0d6801d0016 0x3422287f6801b) (w 0xc01640318006 0x1d65718016805b 0xdc441081f30526 0x203415a8031003a)) (q (w 0x13bc0f24077801a 0x136411083950396 0x840f483cf0b2a 0x1dc27c83c70746) (w 0x4440d6800b0c1a 0x1de0018031003a 0x1d641081f300e9 0x3403b81810e2e))))) (q (q (q (q (w 0x12c454e4077803a 0x55418085971042 0x20341b8895311f2 0x1e60888439056a) (w 0xf3c2ba89dd0071 0xe8c01081e9072a 0x2c30684f9078e 0x1e400181ad005a)) (q (w 0x3401880770f6e 0x404144400d803a 0xc00681ad0492 0xd745a38516803b) (w 0x2c306871f0912 0x7408581010006 0xc00681ad0446 0x6c03f81d28017))) (q (q (w 0x56c091807a801b 0x7ac0f382fb038e 0x56a00ec003040e 0x1fc07b81e70392) (w 0x39c00e801b001a 0x71c0f3401d8006 0xbe017829a8043 0xc6001829d0245)) (q (w 0xbe001800b005d 0x69201cc6850121 0xc13440778006 0x1f6001829a80f3) (w 0x67a041c0030201 0xc14140878006 0x24e00182a08123 0x122202fc00300bd)))) (q (q (q (w 0xc06640958006 0x2860018676812f 0x15d2053c0030a9d 0xc0b340ab8006) (w 0x2be0018168815b 0x18ba058c0030c45 0xc33e40b38006 0x2ee00186928173)) (q (w 0x1bb205ec003068d 0xc37b40c38006 0x31e00182da818b 0x3ea066c00301e5) (w 0xc36f40cf8006 0x34e001837c81a3 0x38a06ac00301f9 0xc0c540d78006))) (q (q (w 0x36e001828881b3 0x6c206ec0030359 0xc0d540df8006 0x38e001818881c3) (w 0x772072c00301cd 0xc07b40e78006 0x3b6001875081d3 0x1172003c003000d)) (q (w 0xc09640ef8006 0xde001803681e3 0x462079c0030209 0xc00040f58006) (w 0x3e001800e8003 0x5201ac0030069 0xc2c040158006 0x50410380208007)))))) (q (q (q (q (q (w 0x374072802f001a 0x88c058898c8043 0xba058c0dd0016 0xe8c1e3801d0c3e) (w 0x2c079401d81ba 0x3c195808c805f 0x19c04d8970801f 0x35c07780590036)) (q (w 0x12a404988dd012e 0x2752033c4c30322 0x1fa2046c1750072 0x4c3fd406f80de) (w 0x704420409b8fee 0x253c132842681e7 0x96c36c80f30326 0xc14204868506f6))) (q (q (w 0x50a079c1810606 0x47c39d87fb08c2 0x1fec00e802101ce 0x7600580130e76) (w 0x3b458180e70019 0x39400e802f019a 0x1fec06e873b08c2 0x33da006c00b0026)) (q (w 0x19c06b8301147a 0x24c25480850e36 0x22200ec0970986 0xf14051801b12e2) (w 0x45c1db84ed039a 0x17a010c0970986 0x17bc077808b021e 0x1cd438d80590042)))) (q (q (q (w 0x232a033c0970632 0x84c09481c10546 0xffc4d7884504b6 0x21618185550302) (w 0x5ac087805f02c1 0x84068801b0116 0x21438d8059147a 0x32c40880670602)) (q (w 0x8604b84c30632 0x122c1e3800b1865 0x195401084f901ea 0x37418c801d0076) (w 0x4c00687fb008e 0x115a010c00b00de 0x130c029845b001e 0xcb2007c2a9020e))) (q (q (w 0x177400783010022 0xc4055807704ee 0x1bc06e82ed006a 0x843dd800b0002) (w 0x2c00987fb001a 0x3b4086813e8003 0x1fdc39b8461019a 0x2b2007c001001b)) (q (w 0x27c0478127021e 0x5ac338401180b2 0x440938a67015a 0x25c2608059013e) (w 0x1cd438b40118226 0x241c05b40218022 0x1c5c0c080210602 0x262010c011131e))))) (q (q (q (q (w 0x145c28c82f3079e 0x37401084f9078e 0x4410800f0fee 0xd603987b6801f) (w 0x60008821001e 0x5cc1b0807f006d 0x15cc1378a230032 0x30c06d84c9062a)) (q (w 0x3340578095018a 0x20840c6802f01ba 0x2c03780011106 0x1cdc0888982801f) (w 0x3ac13b88d28033 0xd942ca8009002a 0x145c4de8519079e 0x37400c84f9078e))) (q (q (w 0x44421c8821031a 0x1bc441800f0e6e 0x1cea000c0010016 0x261118b7f0162) (w 0x1fec3f68a751021 0x88c004814916fe 0x600580010066 0x2639b80130e75)) (q (w 0x2e0ba80610119 0x33407083a70275 0x31c08f80b3012e 0x5603280c6801f) (w 0x663db82fd0f71 0x1cba017c5dd0799 0x1184036403782fa 0x21a020c5ed0082)))) (q (q (q (w 0x2fa023c6610d1a 0xdc00940538872 0xde0008803100e 0x15c01b89090ce5) (w 0xde000851f1006 0x405e80e9005d 0x1bc007800a805f 0xea004c0150012)) (q (w 0x3e004802700ca 0x2c009801d1045 0x26004800f00de 0x3e0048065103d) (w 0x190c127814103ad 0x3c037879f0966 0x208430080370fee 0x207c0298009103e))) (q (q (w 0x2bea004c0010012 0x1184076806300fe 0x5f4009809b001f 0x1ba006c00d007a) (w 0x2401b806b075e 0x843fb4015801a 0x54410800d0a3e 0x240be8022801b)) (q (w 0x1514006804d00de 0x5f40374009806e 0x17ec4c38c3a802b 0xb544808c150c3a) (w 0x762bd893b008e 0x2600680270011 0x5f40318b7500dd 0x138437840218e6e))))))) (q (q (q (q (q (q (w 0x1324003801b167a 0x41c05d807f040e 0x5f4010806f1402 0x2439b8821001a) (w 0x8e07987348043 0x1c5c500807500dd 0x340108111108a 0xa403740098012)) (q (w 0x3600488110ff6 0x26bc054833d0dc9 0x10c092871b00e2 0x204442580970036) (w 0x440387fb0012 0x1fec007803c8037 0x38406a807c801f 0x208a00dc01b0126))) (q (q (w 0x3c006801b01a6 0x1cea006c001100e 0xf8400e400f802a 0x248c11885bf0056) (w 0xb2402f89c311b2 0x19542bd80c1000a 0xbf4411881b0632 0x1bc2518083100e)) (q (w 0x283c422871b0002 0x34441800f0222 0x4a002c0010196 0x11ba006c00500ca) (w 0x343fc8007009e 0x2402b80250e5a 0x1e000800500aa 0x36002817d0025)))) (q (q (q (w 0x1bf4007c04f01b1 0x1cbc04184a30ec6 0x31c004800d0e62 0x14009800705fa) (w 0x1ac00940078002 0x1c42006c007000a 0x4c0f9884500d2 0x1d9c00b40158222)) (q (w 0x4c0f988450e32 0x1b74653809c802f 0x28402887dd0822 0x4441098841003e) (w 0xff43c3401b8af6 0xc742dd83df17be 0xf8461d401d8642 0x18741a785bf0bf6))) (q (q (w 0x6c00e89231386 0x3c02e870f0af6 0x20c2518017108a 0xbf400a85550222) (w 0x40658013083e 0x1c00680050012 0x1e251800e800b 0x207c3b180110e2d)) (q (w 0x1fdc41088030006 0x1a001c001000a 0x2440688210106 0x2fc40f87630e2e) (w 0x1440180030872 0x34c00540078002 0x171c40180030872 0x40048005000e))))) (q (q (q (q (w 0x107c01f80a68007 0x1cec0208002800b 0x2605d873a800f 0x1fb405c84690289) (w 0x41c500873b0006 0xc01988110012 0x1d8c0054009800e 0x39c38d80050fda)) (q (w 0x1c21c80090102 0x400188070e76 0x1e0018af5000b 0x126a004c50f0005) (w 0x1ec21a800b8ae6 0x1e407185dd0122 0x362f080df00fa 0x32ac061800b01e1))) (q (q (w 0xd2c00682c900be 0x1cc42a184f5087a 0x24063872f0066 0x1400385e10e56) (w 0x1cac04180010006 0x24c47f4009800e 0x1cc42a180c706a2 0x439780030066)) (q (w 0x1cc4397800909ba 0xc0198005000e 0xc403d40058002 0x1640f0826704da) (w 0x21144a7871b037a 0x12c3fd811106e2 0x20443f6803f005a 0x1e00280030066)))) (q (q (q (w 0x1f7a004c00314a6 0x150c3238c0f18b2 0x1c00487e30fc2 0x400280030066) (w 0xc05a8038800f 0x212c1784009800e 0x2e00080330c1a 0x1c3c064809f09d9)) (q (w 0x7dc3f784c90046 0x1ffc3fe8c0f0c8e 0x34c00080cb0066 0x1400380090016) (w 0xfc02440038006 0x34c00187bb00de 0x1eec40381911046 0x1cc002c0010006))) (q (q (w 0x2b041aa8a90800f 0x29fc4e6837b06e2 0x15ec2aa84f506b2 0x16c2e281648013) (w 0x2e2bd892310fe 0x1e1a006c3fb0089 0xd543ee800d069e 0x2608880090016)) (q (w 0x33c233842f005d 0x2c00487248017 0x1ebc3d980190af6 0x32c03780030f5a) (w 0x42aa800500aa 0x140018035000e 0x107c00980348003 0x600180050002)))))) (w 0x1c943d68a750f55 0x17843028c0f14a6 0xcc00187bb0f62 0x80a50002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h36 h44 h56 h58 h59 h63 h64 h78 h79 h91 h92 h100 h112 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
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
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4143,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R u112 Z2046 112),(R u121 Z3132 121)⟩,⟨Z184,(R u57 (R u27 Z1251 27) 57),(R u101 Z2304 101),Z3446⟩,⟨(R u78 Z504 78),Z1553,Z2551,(R Z3900 u20 20)⟩,⟨Z794,Z1809,(R u56 Z2767 56),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4166 u63 63),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),Z2124,Z3204⟩,⟨(R u79 Z334 79),(R (R Z1340 u92 92) u122 122),(R u112 Z2367 112),Z3517⟩,⟨Z547,Z1620,Z2610,(R Z3922 u20 20)⟩,⟨(R Z905 u20 20),(R u37 (R Z1888 u5 5) 37),Z2849,Z4047⟩⟩,⟨⟨Z87,(R u85 Z1157 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3291⟩,⟨(R u1 Z414 1),(R u85 Z1487 85),(R u112 Z2414 112),Z3639⟩,⟨(R Z615 u92 92),(R u37 (R u1 Z1678 1) 37),Z2647,Z3983⟩,⟨(R u27 Z954 27),(R u37 Z1913 37),(R u57 Z2925 57),Z4083⟩⟩,⟨⟨Z139,(R u56 Z1202 56),(R u112 Z2256 112),Z3323⟩,⟨(R Z481 u14 14),(R u78 Z1529 78),(R u112 Z2473 112),Z3755⟩,⟨(R (R u78 Z718 78) u80 80),Z1757,(R (R Z2696 u100 100) u120 120),Z4005⟩,⟨(R Z1036 u92 92),(R u37 Z1969 37),(R u121 Z3026 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),(R u57 Z2067 57),(R u121 Z3144 121)⟩,⟨(R (R Z272 u5 5) u14 14),Z1288,Z2325,Z3471⟩,⟨(R u27 Z515 27),(R u79 Z1582 79),(R (R Z2565 u58 58) u178 178),Z3905⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),Z2778,(R Z4031 u20 20)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1110 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3209 u122 122)⟩,⟨(R u79 Z346 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u112 (R u78 Z2371 78) 112),Z3524⟩,⟨Z565,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3927⟩,⟨Z922,(R u101 Z1892 101),(R Z2855 u120 120),Z4066⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1167 85),Z2204,Z3297⟩,⟨(R u65 Z441 65),Z1500,(R u112 (R u79 Z2418 79) 112),Z3665⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1704 65) 101),(R u56 Z2652 56),Z3989⟩,⟨Z969,(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4089⟩⟩,⟨⟨(R u36 Z150 36),Z1216,Z2265,Z3328⟩,⟨Z489,(R u78 Z1536 78),(R u112 (R Z2483 u80 80) 112),Z3774⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1762 u100 100),(R u37 (R u21 Z2710 21) 37),Z4011⟩,⟨(R Z1040 u92 92),(R u101 Z1986 101),(R u121 Z3037 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4153 u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u57 Z2080 57),Z3167⟩,⟨(R u78 Z288 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2351 u14 14) u48 48),Z3491⟩,⟨(R u27 Z522 27),(R u79 Z1589 79),Z2580,Z3911⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1839 36) u44 44) u164 164),(R Z2801 u120 120),Z4036⟩⟩,⟨⟨(R u65 Z63 65),Z1129,(R Z2166 u122 122),Z3242⟩,⟨Z386,(R u21 Z1452 21),Z2382,Z3598⟩,⟨Z576,(R (R Z1655 u80 80) u92 92),Z2632,Z3933⟩,⟨Z926,(R u101 Z1898 101),(R u56 Z2869 56),Z4072⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1171 85),Z2219,(R u112 Z3306 112)⟩,⟨Z462,Z1511,Z2425,Z3742⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1726 36),(R u56 (R u36 Z2659 36) 56),Z3995⟩,⟨(R Z984 u91 91),(R u101 Z1938 101),(R u121 Z2938 121),Z4094⟩⟩,⟨⟨(R u36 Z159 36),Z1225,(R u37 Z2278 37),Z3378⟩,⟨(R u78 Z496 78),(R u78 Z1540 78),(R u112 (R Z2487 u80 80) 112),Z3825⟩,⟨(R u79 Z766 79),(R u36 Z1773 36),(R u101 (R u85 Z2736 85) 101),(R Z4015 u63 63)⟩,⟨(R u21 Z1050 21),(R u101 Z1996 101),(R (R Z3100 u92 92) u122 122),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4159,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),(R u121 Z2102 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z296 u69 69),(R (R Z1336 u92 92) u122 122),(R u112 (R u78 Z2359 78) 112),Z3501⟩,⟨(R u79 Z539 79),Z1606,(R Z2591 u122 122),Z3916⟩,⟨Z883,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u56 Z2812 56),Z4042⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1140 21),Z2170,Z3260⟩,⟨(R Z403 u80 80),(R u21 Z1462 21),(R u112 Z2409 112),Z3610⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1659,Z2643,Z3938⟩,⟨Z932,(R u37 Z1907 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4077⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1192 56),(R u112 Z2250 112),Z3318⟩,⟨Z474,(R Z1521 u14 14),(R u112 Z2462 112),Z3749⟩,⟨(R u78 Z704 78),Z1732,Z2677,Z4001⟩,⟨Z1027,Z1958,(R u121 Z2942 121),Z4100⟩⟩,⟨⟨Z175,(R u57 (R u27 Z1239 27) 57),(R u37 Z2287 37),Z3418⟩,⟨Z500,Z1544,(R u121 Z2516 121),Z3871⟩,⟨(R (R u79 Z772 79) u80 80),Z1784,Z2753,(R Z4020 u20 20)⟩,⟨(R u85 Z1060 85),Z2011,Z3105,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4145,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u112 Z2052 112),(R u121 Z3137 121)⟩,⟨(R Z191 u100 100),(R u121 Z1268 121),(R u101 Z2307 101),Z3449⟩,⟨Z505,(R u27 Z1554 27),Z2560,Z3901⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),Z1810,(R u56 Z2768 56),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4167 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1107 85),Z2135,(R Z3205 u122 122)⟩,⟨(R u79 Z335 79),(R u27 Z1353 27),(R u112 (R u78 Z2368 78) 112),Z3519⟩,⟨(R u79 Z551 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2613,Z3923⟩,⟨(R Z906 u20 20),(R u101 Z1889 101),Z2850,Z4048⟩⟩,⟨⟨Z88,(R u85 Z1158 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u112 Z3293 112)⟩,⟨(R Z429 u137 137),(R u85 Z1490 85),(R u112 (R u79 Z2415 79) 112),Z3651⟩,⟨(R (R Z616 u80 80) u92 92),(R u101 (R u65 Z1692 65) 101),(R u56 Z2648 56),Z3984⟩,⟨(R u27 Z956 27),(R u37 Z1915 37),(R u57 Z2926 57),Z4084⟩⟩,⟨⟨Z141,(R Z1203 u20 20),Z2259,Z3325⟩,⟨(R Z484 u14 14),Z1530,(R u112 Z2475 112),Z3756⟩,⟨(R (R u78 Z719 78) u80 80),Z1758,(R (R Z2698 u100 100) u120 120),Z4006⟩,⟨(R Z1037 u92 92),(R u37 Z1970 37),(R u121 Z3027 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4149,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨(R u78 Z284 78),Z1296,Z2329,Z3475⟩,⟨Z516,Z1583,(R (R Z2567 u58 58) u178 178),Z3907⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),Z2796,(R Z4032 u20 20)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1111 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3210 u122 122)⟩,⟨(R Z349 u69 69),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3525⟩,⟨Z566,Z1641,(R (R Z2619 u59 59) u179 179),Z3929⟩,⟨Z923,(R u101 Z1894 101),(R Z2856 u120 120),Z4068⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),Z2214,(R u112 Z3300 112)⟩,⟨(R u65 Z449 65),Z1501,Z2420,Z3666⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1712,(R u56 (R u36 Z2653 36) 56),Z3990⟩,⟨Z972,(R u101 Z1935 101),(R u121 Z2935 121),Z4090⟩⟩,⟨⟨Z152,Z1219,(R u112 Z2268 112),Z3351⟩,⟨(R u78 Z491 78),Z1537,(R u112 (R Z2484 u80 80) 112),Z3817⟩,⟨(R u79 Z761 79),Z1765,(R u37 (R u21 Z2716 21) 37),Z4012⟩,⟨(R Z1041 u92 92),(R u101 Z1987 101),(R u121 Z3039 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u121 Z2093 121),Z3168⟩,⟨(R u78 Z290 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2353 u14 14) u48 48),Z3495⟩,⟨(R u27 Z528 27),(R u79 Z1595 79),Z2586,Z3912⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z2802 u120 120),Z4037⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1130 21),(R Z2167 u122 122),Z3246⟩,⟨(R Z400 u80 80),(R u21 Z1455 21),(R (R Z2404 u15 15) u48 48),Z3602⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1656 u80 80),Z2639,Z3934⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),(R u56 Z2875 56),Z4073⟩⟩,⟨⟨(R u65 Z117 65),Z1180,Z2220,(R u112 Z3309 112)⟩,⟨Z463,Z1513,(R u79 Z2426 79),Z3745⟩,⟨(R u78 Z651 78),(R u36 Z1727 36),(R u36 Z2661 36),Z3996⟩,⟨(R Z988 u91 91),(R u101 Z1939 101),(R u121 Z2939 121),Z4097⟩⟩,⟨⟨(R Z162 u20 20),(R Z1230 u120 120),(R u37 Z2281 37),Z3412⟩,⟨(R u78 Z497 78),Z1541,Z2488,Z3854⟩,⟨(R u79 Z767 79),(R u36 Z1774 36),(R u101 (R u85 Z2742 85) 101),(R Z4016 u63 63)⟩,⟨(R u21 Z1053 21),(R u101 Z1997 101),(R (R Z3101 u92 92) u122 122),Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4160 u63 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R u121 Z2106 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z331 79),(R (R Z1337 u92 92) u122 122),(R u78 Z2362 78),Z3503⟩,⟨Z542,Z1608,(R Z2592 u122 122),(R Z3917 u63 63)⟩,⟨Z901,(R u37 Z1873 37),(R u56 Z2813 56),Z4043⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1142 21),Z2188,Z3261⟩,⟨(R Z404 u80 80),(R Z1470 u157 157),(R u112 Z2411 112),Z3613⟩,⟨(R (R Z612 u80 80) u92 92),(R u37 (R u1 Z1666 1) 37),Z2644,(R Z3939 u63 63)⟩,⟨Z934,(R u37 Z1908 37),(R (R (R u56 Z2885 56) u64 64) u184 184),(R Z4078 u63 63)⟩⟩,⟨⟨(R u65 Z128 65),Z1196,Z2252,Z3319⟩,⟨Z475,(R Z1524 u14 14),(R u112 Z2466 112),Z3752⟩,⟨(R u78 Z706 78),Z1737,Z2682,Z4002⟩,⟨Z1028,(R u37 Z1959 37),(R u121 Z2943 121),(R Z4101 u63 63)⟩⟩,⟨⟨Z178,(R u57 Z1242 57),(R u37 Z2290 37),Z3427⟩,⟨Z501,(R u78 Z1545 78),Z2541,Z3872⟩,⟨(R (R u79 Z773 79) u80 80),Z1785,(R u56 Z2764 56),(R Z4021 u20 20)⟩,⟨(R u85 Z1061 85),(R u56 (R u36 Z2017 36) 56),(R u57 Z3111 57),(R Z4132 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4146,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1068 85),(R (R Z2060 u100 100) u120 120),(R u121 Z3138 121)⟩,⟨Z247,(R u121 Z1271 121),(R u101 Z2311 101),Z3469⟩,⟨Z509,(R u27 Z1558 27),(R (R Z2562 u58 58) u178 178),Z3903⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),Z1811,Z2770,(R Z4028 u20 20)⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1108 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3206 u122 122)⟩,⟨(R u79 Z343 79),(R u27 Z1358 27),(R u112 Z2369 112),Z3521⟩,⟨(R u79 Z556 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3925⟩,⟨Z920,(R u101 Z1890 101),Z2852,(R Z4049 u63 63)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1159 85),Z2200,Z3294⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),(R u112 Z2416 112),Z3661⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 (R u65 Z1698 65) 101),Z2649,Z3987⟩,⟨(R Z959 u20 20),(R u101 Z1932 101),(R u57 Z2927 57),Z4087⟩⟩,⟨⟨Z146,Z1213,(R u112 Z2261 112),Z3326⟩,⟨(R u78 Z486 78),(R u78 Z1532 78),(R u112 Z2478 112),Z3757⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1760 u100 100),(R (R Z2699 u100 100) u120 120),Z4007⟩,⟨Z1038,(R u37 Z1972 37),(R u121 Z3028 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4151,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R u57 Z2074 57),Z3158⟩,⟨Z285,Z1305,Z2335,Z3488⟩,⟨(R u27 Z520 27),(R u79 Z1587 79),Z2574,Z3908⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),Z2797,(R (R Z4033 u20 20) u63 63)⟩⟩,⟨⟨(R Z61 u130 130),(R u85 Z1112 85),Z2158,Z3239⟩,⟨Z353,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u78 Z2374 78),Z3545⟩,⟨Z567,(R (R Z1653 u80 80) u92 92),Z2626,Z3930⟩,⟨Z924,(R u101 Z1895 101),(R u56 Z2862 56),Z4069⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1169 85),Z2217,(R u112 Z3302 112)⟩,⟨Z455,Z1504,(R u79 Z2421 79),Z3668⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1723 36),(R u36 Z2655 36),Z3991⟩,⟨Z981,(R u101 Z1936 101),(R u121 Z2936 121),Z4092⟩⟩,⟨⟨(R u36 Z154 36),Z1220,(R Z2273 u100 100),Z3352⟩,⟨(R u78 Z492 78),(R u78 Z1538 78),(R u112 (R Z2485 u80 80) 112),Z3822⟩,⟨(R u79 Z762 79),(R u36 Z1770 36),(R u37 (R u21 Z2719 21) 37),Z4013⟩,⟨(R u21 Z1046 21),(R u101 Z1988 101),Z3052,(R Z4123 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4157,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),(R u121 Z2096 121),Z3178⟩,⟨(R u78 Z291 78),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 Z2356 112),Z3498⟩,⟨(R u27 Z532 27),(R u79 Z1599 79),(R Z2588 u122 122),Z3913⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1842 36) u44 44) u164 164),(R Z2803 u120 120),Z4039⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1131 21),(R Z2168 u122 122),Z3258⟩,⟨(R Z401 u80 80),(R u21 Z1456 21),(R (R (R Z2406 u15 15) u48 48) u63 63),Z3603⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1657 u80 80) u92 92),Z2641,Z3935⟩,⟨Z929,Z1905,(R (R (R u56 Z2880 56) u64 64) u184 184),Z4074⟩⟩,⟨⟨(R u65 Z118 65),Z1182,Z2221,(R Z3312 u120 120)⟩,⟨Z469,Z1515,(R u79 Z2427 79),Z3746⟩,⟨(R u78 Z702 78),(R u36 Z1728 36),(R u56 (R u36 Z2664 36) 56),Z3997⟩,⟨Z1016,(R u101 Z1941 101),(R u121 Z2940 121),Z4098⟩⟩,⟨⟨Z172,(R Z1232 u120 120),(R u37 Z2284 37),Z3413⟩,⟨(R u78 Z498 78),(R u78 Z1542 78),(R u57 Z2490 57),Z3866⟩,⟨(R u79 Z769 79),(R u36 Z1775 36),(R u101 (R u85 Z2745 85) 101),(R Z4017 u20 20)⟩,⟨(R u21 Z1057 21),(R u101 Z2000 101),(R (R Z3102 u92 92) u122 122),Z4128⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4161 u63 63),Z35,Z35⟩,(R u85 Z1104 85),(R u121 Z2109 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z332,(R (R Z1338 u92 92) u122 122),(R u78 Z2365 78),Z3505⟩,⟨(R u79 Z543 79),Z1609,(R Z2593 u122 122),Z3920⟩,⟨Z903,(R u37 Z1875 37),(R u56 Z2816 56),Z4044⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3262⟩,⟨(R Z405 u80 80),(R u85 Z1475 85),(R u112 (R u79 Z2412 79) 112),Z3632⟩,⟨(R Z613 u80 80),(R u37 (R u1 Z1672 1) 37),Z2645,(R Z3981 u20 20)⟩,⟨Z936,(R u37 Z1910 37),(R u57 Z2923 57),Z4081⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1197 56),Z2253,Z3321⟩,⟨Z479,(R Z1525 u14 14),(R u112 Z2467 112),Z3753⟩,⟨(R u78 Z707 78),Z1755,Z2688,Z4003⟩,⟨Z1031,(R u37 Z1960 37),(R u121 Z2944 121),(R Z4102 u63 63)⟩⟩,⟨⟨Z179,(R u57 Z1245 57),(R u37 Z2291 37),Z3428⟩,⟨(R u78 Z502 78),(R u78 Z1546 78),Z2547,Z3895⟩,⟨(R (R u79 Z774 79) u80 80),Z1791,(R u56 Z2765 56),(R Z4023 u20 20)⟩,⟨(R u85 Z1062 85),(R u56 (R u36 Z2023 36) 56),(R u57 Z3112 57),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4147 u63 63),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),Z2064,(R u121 Z3143 121)⟩,⟨(R (R Z271 u5 5) u14 14),(R u121 Z1280 121),(R u101 Z2317 101),Z3470⟩,⟨Z512,(R (R Z1577 u15 15) u63 63),(R (R Z2563 u58 58) u178 178),Z3904⟩,⟨Z830,(R Z1813 u100 100),Z2771,(R Z4029 u20 20)⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1109 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3207 u122 122)⟩,⟨(R u79 Z344 79),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u112 (R u78 Z2370 78) 112),Z3522⟩,⟨(R Z562 u91 91),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3926⟩,⟨Z921,(R u101 Z1891 101),(R Z2854 u120 120),Z4065⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1166 85),Z2201,(R u112 Z3296 112)⟩,⟨(R u65 Z437 65),Z1496,(R u112 (R u79 Z2417 79) 112),Z3663⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),(R u36 Z2650 36),Z3988⟩,⟨Z968,(R u101 Z1933 101),(R u57 Z2928 57),Z4088⟩⟩,⟨⟨(R u36 Z148 36),Z1214,(R u112 Z2262 112),Z3327⟩,⟨Z488,Z1533,(R u112 Z2482 112),Z3773⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1761 u100 100),Z2700,Z4008⟩,⟨(R Z1039 u92 92),(R u101 Z1985 101),(R u121 Z3036 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u57 Z2076 57),Z3166⟩,⟨(R u78 Z287 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2346,Z3489⟩,⟨Z521,Z1588,Z2579,Z3910⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1831 36),Z2798,Z4035⟩⟩,⟨⟨(R u65 Z62 65),Z1128,(R Z2164 u122 122),Z3241⟩,⟨(R Z379 u136 136),(R u21 Z1449 21),(R u78 Z2375 78),Z3550⟩,⟨Z570,(R Z1654 u92 92),Z2630,Z3932⟩,⟨Z925,(R u101 Z1896 101),(R u56 Z2863 56),Z4071⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1170 85),Z2218,Z3303⟩,⟨Z459,Z1507,(R u79 Z2424 79),Z3670⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1724 36),(R u56 Z2658 56),Z3992⟩,⟨(R Z983 u91 91),(R u101 Z1937 101),(R u121 Z2937 121),Z4093⟩⟩,⟨⟨(R u36 Z156 36),Z1222,Z2276,Z3372⟩,⟨Z495,Z1539,(R u112 (R Z2486 u80 80) 112),Z3823⟩,⟨(R u79 Z764 79),(R u36 Z1771 36),(R u37 (R u21 Z2720 21) 37),Z4014⟩,⟨(R u21 Z1049 21),(R u101 Z1995 101),(R Z3099 u122 122),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),(R u121 Z2100 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z293 78),Z1322,(R u112 Z2358 112),Z3500⟩,⟨(R Z534 u15 15),(R Z1601 u91 91),(R Z2589 u122 122),Z3915⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2806,Z4040⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1133 21),(R Z2169 u122 122),Z3259⟩,⟨Z402,(R u21 Z1461 21),(R (R (R Z2407 u15 15) u48 48) u63 63),Z3608⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1658 u80 80) u92 92),Z2642,Z3937⟩,⟨Z930,(R u37 Z1906 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4076⟩⟩,⟨⟨(R u65 Z125 65),(R u56 Z1191 56),Z2222,Z3317⟩,⟨Z473,Z1518,(R u79 Z2428 79),Z3747⟩,⟨(R u78 Z703 78),Z1729,Z2675,Z3998⟩,⟨Z1022,Z1957,(R u121 Z2941 121),Z4099⟩⟩,⟨⟨Z173,Z1235,(R u37 Z2285 37),Z3417⟩,⟨Z499,(R u78 Z1543 78),Z2511,Z3868⟩,⟨(R (R u79 Z771 79) u80 80),Z1782,(R u101 (R u85 Z2746 85) 101),(R Z4019 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,(R (R Z3104 u92 92) u122 122),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4165,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1105 85),Z2117,Z3199⟩,⟨Z333,(R Z1339 u122 122),(R u112 Z2366 112),Z3506⟩,⟨(R u79 Z545 79),Z1614,Z2594,Z3921⟩,⟨(R Z904 u20 20),(R u37 Z1879 37),(R Z2832 u63 63),Z4045⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3263⟩,⟨(R u1 Z408 1),(R u85 Z1481 85),(R u112 Z2413 112),Z3635⟩,⟨(R (R Z614 u80 80) u92 92),(R u37 (R u1 Z1677 1) 37),Z2646,(R Z3982 u20 20)⟩,⟨(R u27 Z953 27),(R u37 Z1911 37),(R u57 Z2924 57),Z4082⟩⟩,⟨⟨(R u65 Z130 65),(R u56 Z1198 56),(R u112 Z2255 112),Z3322⟩,⟨(R Z480 u14 14),Z1527,(R u112 Z2472 112),Z3754⟩,⟨(R u78 Z717 78),Z1756,(R (R Z2694 u100 100) u120 120),Z4004⟩,⟨Z1034,(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122),Z4114⟩⟩,⟨⟨Z181,(R u57 (R u27 Z1248 27) 57),(R Z2299 u173 173),Z3443⟩,⟨(R u78 Z503 78),Z1548,Z2548,Z3899⟩,⟨(R (R u79 Z775 79) u80 80),Z1808,(R u56 Z2766 56),(R Z4024 u20 20)⟩,⟨(R u85 Z1064 85),(R u56 (R u36 Z2030 36) 56),(R Z3129 u63 63),Z4142⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

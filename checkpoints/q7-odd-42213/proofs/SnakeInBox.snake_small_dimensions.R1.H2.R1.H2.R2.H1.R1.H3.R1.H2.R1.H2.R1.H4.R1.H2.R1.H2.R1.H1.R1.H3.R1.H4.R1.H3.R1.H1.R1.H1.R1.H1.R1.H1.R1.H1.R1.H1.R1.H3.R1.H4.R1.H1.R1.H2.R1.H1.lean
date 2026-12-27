import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2695588 : Store4 := (node (node (node (node (node (lf 57349) (lf 91277957943850287122137102) (lf 53332555767837) (lf 3457353)) (node (lf 918828892453707908) (lf 16711622825) (lf 59930162274341) (lf 3408249)) (node (lf 10268893331) (lf 117661570228358) (lf 1007715) (lf 117659019165736)) (node (lf 10773132750418941878276) (lf 5839167571) (lf 3326211) (lf 10773132750418941878276))) (node (node (lf 13221568645) (lf 3288670225) (lf 139103053766813) (lf 3359063)) (node (lf 10403094675) (lf 139100906021045) (lf 1612349146651181094) (lf 3383707)) (node (lf 88520954929301) (lf 14631420108) (lf 3080313) (lf 138552693194836)) (node (lf 1324083581899038726) (lf 12544200348022960848916) (lf 3408153) (lf 1324083581899038726))) (node (node (lf 11208302727) (lf 1466515) (lf 6510338127) (lf 3490145)) (node (lf 46731190542357) (lf 21475344432) (lf 136355080077480) (lf 85772107743256)) (node (lf 102814874558611) (lf 1695823) (lf 138555311210682) (lf 102814874558611)) (node (lf 1333091880732491784) (lf 119311441748119) (lf 3375401) (lf 1333091880732491784))) (node (node (lf 2751602697) (lf 846777897163456660) (lf 141302345490593) (lf 3506535)) (node (lf 99516339658901) (lf 125358554316997) (lf 909415) (lf 123155772080156)) (node (lf 8117414157133615890572) (lf 16040845519) (lf 7449862207) (lf 8117414157133615890572)) (node (lf 3020201997) (lf 136904298930329) (lf 3522869) (lf 3020201997)))) (node (node (node (lf 1204359) (lf 16040452263) (lf 68725718556749) (lf 3195211)) (node (lf 6493974569610265067656) (lf 136901614280857) (lf 1603340847750348836) (lf 3506553)) (node (lf 14429659287) (lf 5436399625) (lf 811059) (lf 136350717116456)) (node (lf 125905692598437) (lf 5839151123) (lf 3514795) (lf 125905692598437))) (node (node (lf 11074183301) (lf 97318524493969) (lf 139103322218701) (lf 3490135)) (node (lf 12013723795) (lf 139100905971869) (lf 127008828350631) (lf 3506559)) (node (lf 119307280507017) (lf 7315529805) (lf 141303956185273) (lf 136353804124246)) (node (lf 127005338443943) (lf 990910679573217476) (lf 3522841) (lf 127005338443943))) (node (node (lf 11208417415) (lf 169328347856916) (lf 123710025195735) (lf 3309923)) (node (lf 46731190509573) (lf 5704884293) (lf 7315693613) (lf 116558433779736)) (node (lf 1286173) (lf 6375989319) (lf 208915598884956) (lf 1286173)) (node (lf 8560118009301034123428) (lf 972895731106496662) (lf 3506473) (lf 8560118009301034123428))) (node (node (lf 92919001325703) (lf 12416508055) (lf 9445746397716005191888) (lf 3285391)) (node (lf 117110136316053) (lf 5839118407) (lf 7449927759) (lf 138548935098396)) (node (lf 123705863905425) (lf 663631) (lf 210014103650366) (lf 123705863905425)) (node (lf 15906250925) (lf 14967087323) (lf 3440961) (lf 15906250925)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 105181121531399715726983196) (lf 3342667)) (node (lf 7674638256168252850312) (lf 12685107355) (lf 1062977070778040516) (lf 3375485)) (node (lf 1253401) (lf 180325276237832) (lf 2056403) (lf 123157382692916)) (node (lf 125906229502117) (lf 14698602707) (lf 3490067) (lf 125906229502117))) (node (node (lf 1105927) (lf 1466419) (lf 139103053717661) (lf 3293533)) (node (lf 1220629) (lf 1135011022429847708) (lf 1044962122311188646) (lf 1179664)) (node (lf 6789122479188201341064) (lf 14027432133) (lf 136904768684216) (lf 136354475212896)) (node (lf 15503515783) (lf 990910679573102740) (lf 3178789) (lf 15503515783))) (node (node (lf 22541666164743) (lf 103916265447589) (lf 1843297) (lf 3424613)) (node (lf 83418980840616371454885892) (lf 6778560517) (lf 68726792429645) (lf 126454038577176)) (node (lf 103914654638235) (lf 7449731087) (lf 141304224768221) (lf 103914654638235)) (node (lf 163831125229612) (lf 136903762043093) (lf 3326251) (lf 163831125229612))) (node (node (lf 684626317392527492) (lf 104465954128022) (lf 9445746396616225063072) (lf 3457393)) (node (lf 117110136283269) (lf 6912794631) (lf 7449976913) (lf 1753174)) (node (lf 1351717) (lf 6510223437) (lf 17249009888) (lf 1351717)) (node (lf 15906349229) (lf 53332555817045) (lf 3547567) (lf 15906349229)))) (node (node (node (lf 4630814725) (lf 3288703017) (lf 139103322218715) (lf 3424597)) (node (lf 3422740499) (lf 12550824091) (lf 1062977070777794724) (lf 3473789)) (node (lf 153933305790484) (lf 181425459019852) (lf 1728691) (lf 123159530176596)) (node (lf 1026919682631049348) (lf 51132995510293) (lf 3227927) (lf 1026919682631049348))) (node (node (lf 2617434119) (lf 1482931) (lf 53332690034775) (lf 3375457)) (node (lf 46731190509587) (lf 12819316910) (lf 128108608659625) (lf 123154966773776)) (node (lf 7969822190145161576584) (lf 15906480325) (lf 1007707) (lf 138553766936676)) (node (lf 26940786647049) (lf 1540282755446358086) (lf 3211559) (lf 26940786647049))) (node (node (lf 1677795333) (lf 846777897163571364) (lf 193520556818512) (lf 3359079)) (node (lf 99516339626131) (lf 125908377247941) (lf 139104127590573) (lf 92369446043676)) (node (lf 8117288054694580748428) (lf 16040730831) (lf 1153060609606910172) (lf 8117288054694580748428)) (node (lf 12483674284) (lf 136903762043033) (lf 3391797) (lf 12483674284))) (node (node (lf 112710479126669) (lf 12416622761) (lf 15504023779) (lf 3359091)) (node (lf 47830433718291) (lf 12027736550504854511622) (lf 202317522370608) (lf 2031736)) (node (lf 55528894308389) (lf 123709085573265) (lf 3227907) (lf 55528894308389)) (node (lf 7449485359) (lf 51133398294557) (lf 3293511) (lf 7449485359))))) (node (node (node (node (lf 141838207991812) (lf 12819243183) (lf 68725987057741) (lf 3490121)) (node (lf 113261375774854) (lf 16711622809) (lf 1603340847750594628) (lf 3424633)) (node (lf 118207768879251) (lf 126457663250566) (lf 1007699) (lf 123156577386536)) (node (lf 10773348923201055662084) (lf 6107603027) (lf 3350935) (lf 10773348923201055662084))) (node (node (lf 10000375941) (lf 401449) (lf 123709890928845) (lf 3408215)) (node (lf 12013707411) (lf 139100906021021) (lf 1612345298024710182) (lf 3408255)) (node (lf 119307280507029) (lf 1679437) (lf 3080313) (lf 123159664394326)) (node (lf 1324114368224616454) (lf 1531274456545656852) (lf 3424537) (lf 1324114368224616454))) (node (node (lf 13355786375) (lf 1482805) (lf 6376087639) (lf 3514795)) (node (lf 29138736029701) (lf 21475344432) (lf 1941613) (lf 1245208)) (node (lf 120407060603027) (lf 5436465223) (lf 2072701) (lf 120407060603027)) (node (lf 101716168335497) (lf 119311441649815) (lf 3408169) (lf 101716168335497))) (node (node (lf 2751668233) (lf 12416606375) (lf 141302345474209) (lf 3539303)) (node (lf 117108525703317) (lf 116561924366468) (lf 7449927759) (lf 125354795368476)) (node (lf 88521223381137) (lf 16040714383) (lf 210014909087838) (lf 88521223381137)) (node (lf 7315234853) (lf 1008925627905638552) (lf 3350935) (lf 7315234853)))) (node (node (node (lf 9798992004) (lf 12819226767) (lf 51132995575837) (lf 3244363)) (node (lf 7674566190327676371080) (lf 136901614182553) (lf 130307766132933) (lf 3539321)) (node (lf 14429642899) (lf 5436383241) (lf 679987) (lf 138549740404776)) (node (lf 99517145063557) (lf 14430150867) (lf 3547567) (lf 99517145063557))) (node (node (lf 13221666949) (lf 97318390276241) (lf 123709890863261) (lf 3539287)) (node (lf 14161207443) (lf 139100905906333) (lf 131407143297191) (lf 3539327)) (node (lf 101715631349909) (lf 6241755205) (lf 140754200363224) (lf 138552827412566)) (node (lf 11342766215) (lf 990910679573217428) (lf 3277083) (lf 11342766215))) (node (node (lf 13355901063) (lf 1387137825643986964) (lf 123710025162959) (lf 3342691)) (node (lf 46732801187861) (lf 6778626117) (lf 8389501005) (lf 117657945423896)) (node (lf 1279038238836817932) (lf 7449731143) (lf 1711436586065690716) (lf 1279038238836817932)) (node (lf 8560081976655523119240) (lf 999917878962077846) (lf 3522857) (lf 8560081976655523119240))) (node (node (lf 84122371432581) (lf 12013854871) (lf 8302034753247350751392) (lf 3375473)) (node (lf 99516339626117) (lf 6912860231) (lf 7449927727) (lf 1376296)) (node (lf 88521156264080) (lf 6510223439) (lf 141304224751841) (lf 88521156264080)) (node (lf 12684992677) (lf 14698569883) (lf 3473729) (lf 12684992677)))) (node (node (node (lf 4630585349) (lf 3288719401) (lf 105181121531399715726917660) (lf 3359055)) (node (lf 1543675923) (lf 16845873339) (lf 1062977070778040484) (lf 3391869)) (node (lf 13745439023113) (lf 180325276221448) (lf 2056371) (lf 125356405981236)) (node (lf 125906229436549) (lf 14430134419) (lf 3227925) (lf 125906229436549))) (node (node (lf 1543577607) (lf 3959857203) (lf 139103053652125) (lf 3342685)) (node (lf 15944596496403) (lf 1564735) (lf 1071984270166769830) (lf 92368640737296)) (node (lf 7969714099905612644488) (lf 14832771277) (lf 1024123) (lf 138553498501216)) (node (lf 1035923583082487942) (lf 1761367) (lf 3227941) (lf 1035923583082487942))) (node (node (lf 1677795335) (lf 103916265447573) (lf 53332690051153) (lf 3457381)) (node (lf 86321931657363) (lf 55531042086981) (lf 68726792429613) (lf 136349643374616)) (node (lf 103914654638229) (lf 100949364644900102929432590) (lf 139105067180221) (lf 103914654638229)) (node (lf 1433773) (lf 119311441764505) (lf 3522863) (lf 1433773))) (node (node (lf 756688309476966532) (lf 101167016493206) (lf 1859683) (lf 3482023)) (node (lf 6641530511650192507012) (lf 56630687948871) (lf 7449976881) (lf 1835104)) (node (lf 29140078370853) (lf 794705) (lf 3162371) (lf 29140078370853)) (node (lf 15906218125) (lf 68725987057755) (lf 3227973) (lf 15906218125)))) (node (node (node (lf 9463472261) (lf 3288703017) (lf 123709890977949) (lf 3473749)) (node (lf 5570224147) (lf 16845856923) (lf 1892455) (lf 3506557)) (node (lf 1261021641035644936) (lf 1695949) (lf 137454121795762) (lf 125358553464916)) (node (lf 1368103) (lf 1531274456545771588) (lf 3277079) (lf 1368103))) (node (node (lf 4764917767) (lf 12550840499) (lf 6510338139) (lf 3408225)) (node (lf 46732801122323) (lf 21475344432) (lf 136904835915945) (lf 125353990062096)) (node (lf 7969822190145161560200) (lf 13758931085) (lf 1007675) (lf 136354877866086)) (node (lf 1333091880732508196) (lf 1540282755446358038) (lf 3227943) (lf 1333091880732508196))) (node (node (lf 2751537157) (lf 846777897163571348) (lf 193520556802128) (lf 3408231)) (node (lf 117108525670547) (lf 117111747289221) (lf 130307430383788) (lf 98966515908636)) (node (lf 8117414157133615939732) (lf 14966972615) (lf 1153060609606779068) (lf 8117414157133615939732)) (node (lf 1417261) (lf 136904298930389) (lf 3424565) (lf 1417261))) (node (node (lf 95118293049477) (lf 12416622745) (lf 15436906723) (lf 3391859)) (node (lf 47830433718279) (lf 127008023109831) (lf 1657385143260282928) (lf 2064508)) (node (lf 55528088969221) (lf 123709085556881) (lf 3252619) (lf 55528088969221)) (node (lf 4228243495) (lf 68725718605853) (lf 3375433) (lf 4228243495))))) (node (node (node (node (lf 1106053) (lf 16040468655) (lf 53332555702301) (lf 3539273)) (node (lf 97316510998665) (lf 101716973658265) (lf 1603340847750594596) (lf 3449251)) (node (lf 10268893319) (lf 5436399685) (lf 1007667) (lf 125355600674856)) (node (lf 10773348927599370608644) (lf 5704933395) (lf 3416479) (lf 10773348927599370608644))) (node (node (lf 11074117765) (lf 3288670225) (lf 139103322218709) (lf 3424599)) (node (lf 14161191059) (lf 103915996946589) (lf 1612349146650951718) (lf 3441023)) (node (lf 101715631349911) (lf 5436448837) (lf 3080313) (lf 125358687682646)) (node (lf 1324114368627269638) (lf 117112149942421) (lf 3473689) (lf 1324114368627269638))) (node (node (lf 11208351879) (lf 29140480991253) (lf 6376054863) (lf 3539297)) (node (lf 46730922074117) (lf 2621488) (lf 8389501029) (lf 92369177608216)) (node (lf 102265051635858) (lf 6376005711) (lf 1711436586065690716) (lf 102265051635858)) (node (lf 128104447402121) (lf 999917878962176198) (lf 3424553) (lf 128104447402121))) (node (node (lf 79790579942186610048679940) (lf 12416606359) (lf 141302345441489) (lf 3309933)) (node (lf 99516071190661) (lf 125358017388676) (lf 909391) (lf 126454307012636)) (node (lf 123705863938201) (lf 1712209) (lf 210014909087806) (lf 123705863938201)) (node (lf 11879686309) (lf 1794139) (lf 3375425) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 16040583343) (lf 68725718556701) (lf 3260747)) (node (lf 7674638247921714299016) (lf 4228341787) (lf 128108474179749) (lf 3187075)) (node (lf 14429642887) (lf 180325276237892) (lf 1666398938913718322) (lf 116560312827956)) (node (lf 125906229469349) (lf 14698586323) (lf 3383707) (lf 125906229469349))) (node (node (lf 13221798021) (lf 97318457409704) (lf 139103322218653) (lf 3178845)) (node (lf 14161240211) (lf 851282596235411612) (lf 1071984270166999238) (lf 83572547584016)) (node (lf 119307817394325) (lf 7315497029) (lf 140754200363192) (lf 125359358771296)) (node (lf 15503532199) (lf 972894631594852500) (lf 3293467) (lf 15503532199))) (node (node (lf 13356032135) (lf 1387137825643986964) (lf 123160269373646) (lf 3375461)) (node (lf 46732801122309) (lf 6778691653) (lf 8389500973) (lf 123155503644696)) (node (lf 1279072873654468628) (lf 5302181903) (lf 208915598770268) (lf 1279072873654468628)) (node (lf 8560118005452542083208) (lf 999917328870719638) (lf 3244331) (lf 8560118005452542083208))) (node (node (lf 92919001325701) (lf 12819161239) (lf 9445746397716005191840) (lf 3408241)) (node (lf 117108525670533) (lf 6912925767) (lf 131407143362735) (lf 1474612)) (node (lf 123156108116120) (lf 6510223437) (lf 17249042680) (lf 123156108116120)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 3506497) (lf 11611185293)))) (node (node (node (lf 2483200005) (lf 3288719401) (lf 105181121517887267174711324) (lf 3375445)) (node (lf 3422724115) (lf 12819325083) (lf 1044961022799544484) (lf 3416479)) (node (lf 1261021641035644936) (lf 647245) (lf 1859795) (lf 136351522422836)) (node (lf 810742502202318980) (lf 981902380739747986) (lf 3277077) (lf 810742502202318980))) (node (node (lf 2617319431) (lf 3557187603) (lf 9298167940976811344076) (lf 3211615)) (node (lf 29138736029715) (lf 516155) (lf 1071983720075411622) (lf 116557896908816)) (node (lf 7969822190145161576596) (lf 15906513101) (lf 8389615707) (lf 126459138850916)) (node (lf 1384489) (lf 52232641470535) (lf 3309861) (lf 1384489))) (node (node (lf 2751537159) (lf 101716973625493) (lf 1585320401457348688) (lf 3506533)) (node (lf 99516071190675) (lf 55531042021381) (lf 13429788191944442740780) (lf 138548666662936)) (node (lf 121508719730829) (lf 14027448519) (lf 141304224653533) (lf 121508719730829)) (node (lf 1532077) (lf 136904298930391) (lf 3309875) (lf 1532077))) (node (node (lf 86321394720901) (lf 104465954029718) (lf 6913040483) (lf 3506545)) (node (lf 7822122132367603810436) (lf 47834057990151) (lf 7315529777) (lf 1867876)) (node (lf 55528357437477) (lf 663569) (lf 3187075) (lf 55528357437477)) (node (lf 3288719399) (lf 53332555816989) (lf 3293509) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 3288702993) (lf 139103053766869) (lf 3490133)) (node (lf 82814444134824463330082835) (lf 9224227824150620029082) (lf 61029808136231) (lf 3539325)) (node (lf 153933305790472) (lf 1794253) (lf 2039929) (lf 126458065109076)) (node (lf 56628003282983) (lf 1531274456545771540) (lf 3326231) (lf 56628003282983))) (node (node (lf 4765048839) (lf 12148170899) (lf 53332690001999) (lf 3440993)) (node (lf 15944596496389) (lf 21475344432) (lf 136904835899561) (lf 126453501706256)) (node (lf 1270064576834273307) (lf 15906611405) (lf 16980599003) (lf 138553901154406)) (node (lf 1333088032240467976) (lf 1540278906820018198) (lf 3309863) (lf 1333088032240467976))) (node (node (lf 22541666230281) (lf 828761849185206420) (lf 141302345490653) (lf 3424615)) (node (lf 117110136283283) (lf 125907840311429) (lf 138554371571884) (lf 116558702215196)) (node (lf 8117414157133615939724) (lf 16040714439) (lf 1139548160517701820) (lf 8117414157133615939724)) (node (lf 3288703013) (lf 123709622493337) (lf 3473717) (lf 3288703013))) (node (node (lf 112710479093893) (lf 16711622837) (lf 1876069) (lf 3252619)) (node (lf 1252013892092182534) (lf 127007486173319) (lf 202317522141232) (lf 98967321215016)) (node (lf 55528894341157) (lf 123159329751244) (lf 3260675) (lf 55528894341157)) (node (lf 7449468967) (lf 53332555767885) (lf 3408201) (lf 7449468967))))) (node (node (node (node (lf 1204357) (lf 12819226791) (lf 68725987057693) (lf 3162443)) (node (lf 97317584773257) (lf 136901614280873) (lf 1603336999258325028) (lf 3473785)) (node (lf 118207768879239) (lf 4765294601) (lf 811091) (lf 126455112319016)) (node (lf 99517413531813) (lf 6107619411) (lf 3449251) (lf 99517413531813))) (node (node (lf 13221601413) (lf 401425) (lf 123709890928797) (lf 3473751)) (node (lf 10403111059) (lf 139100905971885) (lf 128108608413863) (lf 3473791)) (node (lf 119307817394327) (lf 6241787981) (lf 3080313) (lf 126458199326806)) (node (lf 11745435815) (lf 121510599237781) (lf 3490073) (lf 11745435815))) (node (node (lf 13355835527) (lf 169328347856932) (lf 12913153249393756520526) (lf 3228003)) (node (lf 46732801155093) (lf 1613893) (lf 7315693645) (lf 98966247473176)) (node (lf 119859250946194) (lf 7449747535) (lf 208915598884972) (lf 119859250946194)) (node (lf 6789194545579406164104) (lf 999917878962176150) (lf 3457321) (lf 6789194545579406164104))) (node (node (lf 92918464454791) (lf 12819308711) (lf 141302345441441) (lf 3342701)) (node (lf 117108257235077) (lf 1630279) (lf 909359) (lf 136349911810076)) (node (lf 123705863938193) (lf 6510223439) (lf 210014908956734) (lf 123705863938193)) (node (lf 12685025453) (lf 6376104027) (lf 3408193) (lf 12685025453)))) (node (node (node (lf 1409359877) (lf 16040452239) (lf 105180088500219139439820828) (lf 3293515)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 130307497435301) (lf 3219847)) (node (lf 963853893275631750) (lf 180324605132808) (lf 2056419) (lf 117659824472116)) (node (lf 125905424130181) (lf 14295916691) (lf 3293449) (lf 125905424130181))) (node (node (lf 7231862348606289805445) (lf 97318457409680) (lf 139103053717709) (lf 3277149)) (node (lf 7748434236364146507923) (lf 1135011022429913260) (lf 1071984270166999206) (lf 85771570872336)) (node (lf 119307817394313) (lf 7315628109) (lf 140754200232120) (lf 126458870415456)) (node (lf 15503581351) (lf 990909030104334484) (lf 3522845) (lf 15503581351))) (node (node (lf 1122313) (lf 169328347742228) (lf 122610177982670) (lf 3391845)) (node (lf 83417800140907063963435012) (lf 5704818693) (lf 7315497005) (lf 125354526933016)) (node (lf 88521223397525) (lf 7449862223) (lf 141304224768237) (lf 88521223397525)) (node (lf 8560118009301034123400) (lf 123709622509781) (lf 3309867) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 104465954128038) (lf 9445746397715736690848) (lf 3441009)) (node (lf 117110136348821) (lf 5839052807) (lf 16040706222) (lf 1736788)) (node (lf 123156108116112) (lf 663629) (lf 17249042656) (lf 123156108116112)) (node (lf 15906218149) (lf 1810525) (lf 3522881) (lf 15906218149)))) (node (node (node (lf 4630683653) (lf 401455) (lf 105181121531399715324264476) (lf 3391829)) (node (lf 1812127763) (lf 16845889723) (lf 1062975421309026468) (lf 3441021)) (node (lf 1261021641035644936) (lf 745549) (lf 1859763) (lf 117661971955796)) (node (lf 1026915284316102788) (lf 1744981) (lf 3326229) (lf 1026915284316102788))) (node (node (lf 4764803079) (lf 1378133375302656018) (lf 1826911) (lf 3318163)) (node (lf 46730922074131) (lf 516143) (lf 136904835916005) (lf 117657408552976)) (node (lf 7969822186296669536392) (lf 14832738501) (lf 8389615675) (lf 136354743648356)) (node (lf 26940786663461) (lf 52232641372183) (lf 3326245) (lf 26940786663461))) (node (node (lf 22541666164741) (lf 103915996881045) (lf 193520556818524) (lf 3539301)) (node (lf 117108257235091) (lf 11953940565911115702276) (lf 139104127590605) (lf 1277980)) (node (lf 6936696433977169445004) (lf 14966989007) (lf 141304224522429) (lf 6936696433977169445004)) (node (lf 1532079) (lf 123709622509721) (lf 3375413) (lf 1532079))) (node (node (lf 95117487743109) (lf 104465551376534) (lf 194620404039779) (lf 3539313)) (node (lf 1237015) (lf 56630687883271) (lf 202317522370640) (lf 1884262)) (node (lf 29139809902597) (lf 6510223377) (lf 3195139) (lf 29139809902597)) (node (lf 4228259887) (lf 68725718605909) (lf 3342661) (lf 4228259887)))) (node (node (node (lf 11074084997) (lf 401453) (lf 121510733455517) (lf 3539285)) (node (lf 10134659219) (lf 103916399665309) (lf 1612349146651181126) (lf 3359103)) (node (lf 153933305774088) (lf 1794255) (lf 3080313) (lf 136353669906516)) (node (lf 56627600613383) (lf 1531270608053633044) (lf 3375385) (lf 56627600613383))) (node (node (lf 10134560903) (lf 1532083) (lf 6510338135) (lf 3473761)) (node (lf 29139004497941) (lf 2621502) (lf 128108541542568) (lf 136349106503696)) (node (lf 1270064576834265106) (lf 15906480269) (lf 16980598971) (lf 138555109113976)) (node (lf 1333091880732508168) (lf 1540282755446259734) (lf 3326247) (lf 1333091880732508168))) (node (node (lf 1677860873) (lf 846776247694688404) (lf 123710025212065) (lf 3457383)) (node (lf 86321931657349) (lf 125908377182341) (lf 1957999) (lf 117658213859356)) (node (lf 8117414155484147122316) (lf 13893165199) (lf 1153060608667254972) (lf 8117414155484147122316)) (node (lf 7315267629) (lf 136903762026649) (lf 3506485) (lf 7315267629))) (node (node (lf 918828891648401540) (lf 12416524441) (lf 55531981545509) (lf 3375481)) (node (lf 1252047976952643590) (lf 127008023044231) (lf 202317387923504) (lf 116559507521576)) (node (lf 55528894275589) (lf 1728595) (lf 3293443) (lf 55528894275589)) (node (lf 7449600047) (lf 68725987057749) (lf 3424585) (lf 7449600047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18f23a0c2ed0771 0x9c23a1c5a30d0a 0x14cc2b347458472 0x1d261c083ba8e8f) (w 0x1d2e2a285030735 0x193a3a6c5030acd 0x1d46336874f8d2a 0x167c2c68621077d)) (q (w 0x31c1244753823a 0x1d5e35086208eab 0x1a5434947598bf6 0x15143aec63b0eb7) (w 0x145c257475f88ae 0x1d8e27085648ec3 0x2860a780a10289 0x5640b08291028d))) (q (q (w 0x1d963ab859e829f 0xeaa3b3c0db0015 0xe723b4c5590a22 0x394005476b8702) (w 0x1a7a3b7c0d50edb 0x1dce34887718d42 0x13dc2a2875b0cd9 0x1dde05f82488eeb)) (q (w 0x11d424f47798a16 0x1a7c350867e8ef7 0x3a41d5477d8a46 0x188435086148eff) (w 0x1e0e34a85e68f03 0x18e23c2c68f0c11 0x1e2634f87878d42 0x19e4286478b88b2)))) (q (q (q (w 0x1a142ed46798b1a 0x197c33986268f1b 0x1e4634a86168f1f 0x1e1c31047938c76) (w 0x1e5632186408f0f 0x18623cbc7830bb1 0x140c2b147998d0a 0x17923cec3b90f37)) (q (w 0x1a84348479f8d42 0x1e8e0c381d88f43 0x1e961f784c30ab9 0x1a223d3c6a10cd5) (w 0x1ea632085230b12 0xc642e786370c1d 0x6ac13947ab83a2 0x1ebe06e800a8f5b))) (q (q (w 0xd461a683510f39 0x17460e885830ba1 0x1e762ec86950d01 0x121a3d8c1ab04e9) (w 0xaa42ad47b38a12 0x1ede15982c28f6b 0xeaa2ccc67d0b31 0x9fc37e47b98862)) (q (w 0x160c2ce47bb84f6 0x1ef60f281d88b3b 0x177a3dfc6950bb1 0x1f0e30e87c18c86) (w 0x186a3e2c39f0496 0xe7c3e3c6530ce6 0x1e4c22d47c9890e 0x1f360d684b28f97))))) (q (q (q (q (w 0x1a7a3e7c2a904b5 0x1e5c162479f8f3e 0x1f2e3e583a28fa3 0x156a3e9c6430c39) (w 0x59437947d588c2 0x17a434286828faf 0xb0c3edc5210fb3 0x1f7e3c886808fbb)) (q (w 0x159a3f0c6a10cb1 0x146413947e38a72 0x1f9e29e83ec8fcb 0x7423f4c50b073d) (w 0x1e9c34f45cf8b9e 0x1e9e21687b48d3f 0xd6c1f483370641 0x147a3f5c46f08e2))) (q (q (w 0x1e7c3b147ed8fbe 0x1f3e11c87ce8fdf 0x4143f8c1010015 0x1e363c686968fe7) (w 0x1eba3fac6850d2d 0x1f4412747af81e2 0x15323e8c1790446 0x88c16247f7898a)) (q (w 0x1fee3b985468ff3 0x1ff6141827d0d8d 0x1b223ffc4510add 0x34c00548018506) (w 0x1a4a401c0df01a7 0x201615f87838f06 0xb12403c6950b85 0x1a142f44809844e)))) (q (q (q (w 0x6ec162880b8b8a 0x203e13e8530901b 0x1fe2408c50b0491 0x27c00548138bca) (w 0x205e21f8456902b 0x1a94312c6850c49 0x17fa40dc3b91033 0x207e31e881d8d0a)) (q (w 0x1ab2410c4590622 0x19f42bc482380c2 0x209e00185cd104b 0x124424a81ef09b9) (w 0x20ae15381d89053 0x19bc416c6850b89 0x130c0b884ff0376 0x20aa417c491092a))) (q (q (w 0x20c612d882b8542 0x20ce2c3863d08b1 0x182a41ac30d0bfe 0x209618c8003104a) (w 0x20de2c286930a91 0x116c41cc75d0a91 0x20f63d1825c9077 0x182a41fc2df1051)) (q (w 0x140424248418cfa 0x211611c825c9087 0x17f2423c43f0771 0x762424c6170d2a) (w 0x121a151c2a30556 0x160c2c0484b82f2 0x160e11e80ae8b03 0xe6c426c5070905)))))) (q (q (q (q (q (w 0x193e2c286170c9e 0x146a427c0d90015 0x190c3144851847e 0x214e31c84568c53) (w 0x6ea42ac0d90f9d 0x8fc0ec41bb82f2 0x216607587ce90af 0xee4310858d10a5)) (q (w 0x214e29985448b1b 0x116242dc53d0a35 0x1d7422d485d86e6 0x1522430c54510bf) (w 0x1e5c15f4805900a 0xdcc22d47978492 0x20e641c845690c7 0xb0a432c3d10a55))) (q (q (w 0x1e0c2a348678446 0x88c0df4869858a 0x180c2c485c910d7 0x18c436c3730622) (w 0x21c6266854690df 0x1724439c6430c05 0x16a62c585a890eb 0x21de11184c510d1)) (q (w 0x47243cc0630621 0xddc22c487b81ee 0x21f6166839a86ef 0x1a5a36dc0c10db5) (w 0x140c1ce487f8f32 0x162434b861d0a92 0x16262ed85df0b0e 0x15ec2bcc5790005)))) (q (q (q (w 0x161c30c839c8af7 0x152412486970a16 0x1e0442345878b12 0x185a2edc381073a) (w 0x13142a24619900e 0x1e06031811e8c3b 0x14cc1b984c510c1 0x163621f858c900f)) (q (w 0x161a430c063061d 0x3dc08c4587818e 0x220e19685449103 0x22160d7885704e1) (w 0x962443c0b10745 0xa5c28d48898472 0x6bc0ec8885047e 0x172e2c585ca9117))) (q (q (w 0x1ffa0d4c1a903b1 0xacc2b247ff8a86 0x223e1b98310911b 0x162c2f0489180c6) (w 0x178641381d08b17 0x116a413c27d1089 0x18ec4314893903e 0x225e3498585112b)) (q (w 0x14142c4c5890491 0xffc2c3c587018e 0x226e1b9830c9133 0xe720e8c5cd03a1) (w 0x22762a285cd90fe 0xc6244fc5010905 0xa7c0ec48a18c16 0xa4c41e429f854a))))) (q (q (q (q (w 0x140c2a442a58a26 0x161430b86930736 0x19c63398670907b 0x224c44748a38c7e) (w 0x207c186489386e6 0x22961b982cd08b6 0x1682453c2cd0619 0x6ea454c5d90d2a)) (q (w 0xa412d48ab8446 0x22be0f5825a915b 0x1802458c0c70495 0x22ce2d286018ce6) (w 0x47a36dc0c70db5 0x21241cf48b59166 0x22e613e8888916f 0xb9c0cd886f0dd5))) (q (q (w 0x223a437c1ad0d86 0x1d1245ac063116a 0x136424948bb84fa 0x22fe3c885a0917b) (w 0x15ce2ba85730005 0x171a2bac5e70589 0x230e2d288c18ce6 0xefa462c40108ad)) (q (w 0x162c45848c781ee 0x232615982be9163 0x17a42d1c6850b45 0x233616181191197) (w 0x2172467c381108d 0x16408f485d8c72 0xdcc41048d18186 0x23561c583c691a7)))) (q (q (q (w 0x235e0ec854f10a1 0x20c241ac3731069 0xb7c24a48318472 0xb14465811c91b3) (w 0x92428285489197 0x16162c285d90d26 0x17662d387c10491 0xefc349c78708b1)) (q (w 0x22ce459811c8f83 0xec246dc23104e1 0xdcc3e048dd85be 0x238621f870091bf) (w 0x238e1c782410a35 0x190432185ed0ff1 0xf7c3fe853091cb 0x239e4378111094e))) (q (q (w 0x20ba474c28310dd 0x88c389830d058e 0x6b42fd86fd114e 0x211c1b986210d42) (w 0x66c386870f0702 0xf6447384a905ce 0x21bc25388e90a62 0x233c1b98692905f)) (q (w 0x146c08083948d27 0x76414782930e8a 0x6bc413825b03d6 0xc7c417876f0472) (w 0x23a429883d90602 0x21bc25484a7009a 0x10042ed482f91ce 0x56c37485db8196))))))) (q (q (q (q (q (q (w 0xa6c390872b086a 0x56e228853f0526 0x1bfc38088e10d25 0x129c1ec8530886b) (w 0x226a349c86f0506 0x1724455489b8bfa 0xb3418686030c86 0x19f402a85788b93)) (q (w 0x33418c860b10da 0xe7c1f883fd0176 0x226c34a86170736 0xb1c41445798702) (w 0x66c2e487390af2 0x129c41784a905ce 0x15e60d6870b0e56 0x15e2301c06b0115))) (q (q (w 0xc041a0831b06e6 0x235a2bcc693009a 0x1c24988bd072a 0xb8617082e3005a) (w 0x8fc00383950a35 0x153c26c81d9032a 0x1b8a305c491092a 0x172244dc7250bb6)) (q (w 0x176e2ed86d906e6 0x1adc467c06110d9 0x57c1f788a48d6f 0x235e09685db028e) (w 0x1adc46b88cf0d75 0xbc0f581e5011a 0x754096812f000e 0x226c2ed86b6805f)))) (q (q (q (w 0x222c017807b00ee 0xd7c1aa8127086a 0xc6c170860b0a62 0x66c17382830af2) (w 0x1c1ca8243035e 0x6b43498301063e 0x129c254886f105e 0x1adc380402f809a)) (q (w 0x1dc44d85db025b 0x146c0ad81d900f6 0x6c011813104d6 0x51a011c2830336) (w 0x5842a8851b047e 0x134151880302ae 0x1ee2ed889a80ef 0x8c301812d00ee))) (q (q (w 0xd540038395005e 0xc6c170860b06be 0xc7c0cd82e70af2 0x21bc349804d0602) (w 0x20bc12181ad035e 0xae2011c4a70952 0xfbc2c6402f8282 0xa8c401802f02be)) (q (w 0xb9c0cd838100f6 0x17243924077809a 0x4b6173870106e6 0x13c452886d0e09) (w 0x15740b183ef0262 0x14440ea84db00fe 0x200c01780af0572 0x4b403d80770546))))) (q (q (q (q (w 0x1fcc005824104e2 0x15e4170860b0046 0xc7c18d81af0486 0x12a4349804d0602) (w 0x66c173882f035a 0x8e4378283094e 0x1c6c0dd88330b89 0x182c1b98223087e)) (q (w 0x1c8438b86ff05c2 0xc0418d831f0046 0x90c026819b0d26 0x12a441781ad035e) (w 0xa0c253852d094e 0xf7c298402390de 0x129c1418023005f 0x1a842e0402390de))) (q (q (w 0x1ee065858880ef 0x1fe14d82990a35 0x18d2011c7ff0045 0xaba096c3190f0a) (w 0x17b416241418522 0xba0adc6410c86 0xa0c298402f8506 0x14c20ddc3d902bf)) (q (w 0x7ac15842898512 0x158c34f84f88533 0x129c141852c8537 0x14b2011c02310de) (w 0x169408f42af84fa 0xb860df85c70ce6 0xc3a21ac5e90589 0x21fc1cd44a990ea)))) (q (q (q (w 0x4722a8c2cd0a9a 0x15e62e386730b4a 0xe2c1d64589837e 0x1ee206807a8b8b) (w 0x12122e3c6a10c99 0x21fc2a445c98a12 0x176e065840d0ed6 0xb82305c3d10a61)) (q (w 0xbec1f142e180c6 0x190603181be8c6b 0xef4349c507093d 0x1aee206876a8d6f) (w 0x14ba3c2c09f01e9 0x13842b147ff87aa 0x20be206839c9007 0x158c34fc69f09f9))) (q (q (w 0x21b645f81169067 0x14ba437c6850d49 0x754116488b87b6 0xae244dc2030572) (w 0x12c2452c1d303aa 0x235e25b88cf88f2 0x239e0038005021d 0x1942436c86d073d)) (q (w 0x12242a388e98fea 0xac614782b091d7 0x22b611c88ad1171 0x23b61c884490789) (w 0x23be08583930791 0x45a478c10b0015 0x1e8432c41178b52 0x11d426284a10a8e)))))) (q (q (q (q (q (w 0x10342e685488f43 0x1e3c1de45cd8a66 0x3042e648f3894a 0x8ec0cb825891eb) (w 0x1a5432d48f783aa 0x12c026827291f3 0x23f61ae84ee91f7 0x1eaa47fc1ed02c1)) (q (w 0x128a480c4e909d6 0x11e425749038a0e 0x241e342866e920b 0x4e2484c66b09f9) (w 0x13843d0490b8082 0x1d4427c47a18a66 0x243e280849e921b 0xe861d0887f0a95))) (q (q (w 0x19422a5c2d309a2 0x1f1c24146518d0a 0x21be437865c8f8f 0x197a419c5331065) (w 0x23e430b465f8ce6 0x112420d846c8c2f 0x1de03b86588837 0x12d232cc4c50a8d)) (q (w 0x23aa47cc4df05ce 0x9ca475c2cd098a 0x194a253c3c9094e 0x7409a46538ce6) (w 0x12dc29846738272 0x96c14782989223 0x241c2ff429984ba 0xacc07b82708bff)))) (q (q (q (w 0x245617384b09227 0x1a0a48bc1af04dd 0x147c2a487f58fea 0x19fa48dc5331233) (w 0x147c1df891d8eae 0x24741dd491f85da 0x1d1a490c3810a3e 0x1f7c1ce477d8efa)) (q (w 0x138438e47df8a3e 0x121c2e386209247 0x11d417682cd077a 0x188610187bc8b8f) (w 0xc4a3dec0430961 0xdd41894925858e 0x24a619a8470924f 0x9ca2c0c5810005))) (q (q (w 0x196c250492b8362 0x24be17684a4925b 0x1522498c28f0571 0x64c12e4933881a) (w 0x24de104826e926b 0x8e43a2820704e5 0xb043cf85689273 0x76249dc4e10f3f)) (q (w 0xc4249ec53f1272 0xdd427084fd0bfe 0x250623a84a0927f 0x250e3a289391261) (w 0x25161c087ed105d 0x1a0a457c8af04b9 0x88c49d4683920e 0x22de45b830e920f))))) (q (q (q (q (w 0x24ee0cd82b304e9 0x4ea4a3c4e109f1 0x17c42f7494988c6 0x9ba4a5c2c10bdf) (w 0xdd427f494d8566 0x25460f2822c929f 0x254e11c894304b5 0x1ab24aac5330a91)) (q (w 0xbb44794225844a 0xe0447a46ad89c2 0x104022808891e7 0x2400280f4808b) (w 0x255e024826e91eb 0x1384252886f0ad1 0x1a1432e495985da 0x1a1621283aa8cbb))) (q (q (w 0x23aa4adc0cb105d 0x1fec3a3495d8a66 0x257e24585588ff7 0x17ca4b0c5330ac9) (w 0x125a420c3191082 0xb3439c44978a1e 0x940f6819692c7 0x22b613e88ac92cb)) (q (w 0xd422a5c4090a95 0x101c41c4351888a 0x15fe2bf800292cf 0xa2bbc5770005) (w 0x164404e40038afa 0x8062e98200813b 0xc6211bc5d5046d 0x182418c457d8c0e)))) (q (q (q (w 0x174e30683188b23 0xc622eac60f0631 0x184c1a943198c22 0x181e323847686a7) (w 0x11da304c64b08ed 0x19ec28644778c92 0xd4e35083528a1b 0x169a286c6950a19)) (q (w 0x190c04e45a78c86 0x16be2f885ae813b 0x15f2100c5f10401 0x1a3c2bb457d8d1a) (w 0x164634785908aef 0x16ca2c9c67d0b25 0x19f42dd45b38cfa 0x17c633e85f28b77))) (q (q (w 0xa2f9c67d0c0d 0x19a42e940038cd2 0x163e31b858e8ba7 0x17d22d6c6370b59) (w 0x18dc2fc45f58c6e 0x181e31b86308bf3 0x17522bfc6370afd 0x178c2db45d58c6e)) (q (w 0x16fe2f185be8b6f 0x9d22cbc5e30b2d 0x1f6c16245e3910a 0x5e43d982468c1b) (w 0x8d411985e08c1f 0x93c12481770c23 0x22bc00f81968c27 0x1d3c307463184ba)))))))) (q (q (q (q (q (q (q (w 0x1d3c242460f8f7e 0x21dc16285010bce 0x179a31bc179098a 0x6b425846438b0a) (w 0x136c0f8855a8c8f 0xec419c85110c93 0x192e21287690756 0x922117c203045d)) (q (w 0xafa334c5210f3a 0x2a33dc5230fb2 0x253a33ec0d701ce 0x15ea346c227098a) (w 0xeec1df838905de 0x1a560c5825c8d1f 0x19242ac46a18472 0x1ece1c7800a8c93))) (q (q (w 0x1f662ee86530909 0xf2231bc2230c6d 0x82c04447db81ee 0xa412c40898406) (w 0x21de47b823b0417 0x22161c283831049 0xc4a47bc0c10745 0x225c2a6494f86e6)) (q (w 0x47c45f83a2912f 0x25a62d18434917f 0x1fa4124496b823e 0x14ba4b6c7bf0f22) (w 0x67c2f0496f87a2 0x7bc0cb45e1833a 0x144c12c825b0052 0x1f8a4b8c55f0ab6)))) (q (q (q (w 0xdc418c47e38876 0x144c2ae497386d6 0x14441e4497589b6 0x25e605e811e92ef) (w 0x1e9622d87a509fd 0x1a2c4bdc5ef0ff1 0x11624bfc52712fb 0x19da4c0c4fd0ac2)) (q (w 0x19dc4c049838b52 0xc2cd49818c8a 0x199426a498581fe 0x1e2422b46658baa) (w 0x1e261f8843b0fc6 0x115a3f1c8c10d0d 0x26261f889878876 0xb124c5c20512a1))) (q (q (w 0x56c22c498d8bde 0x1656001859482b7 0x1a2a4c3c3f5130d 0x17fc189498f931a) (w 0x264e07883aa9323 0x127a4cac0b30afd 0x13fa4cbc47509c2 0xc4c240c1c10902)) (q (w 0x19c439b806306e6 0x17a42f5882d103a 0xc4a4ccc60d058a 0x116a4cdc063059a) (w 0x18c08e437186e2 0x26661118998933b 0x1fda4cfc5330cb1 0x23c24d0c3ff0eb6))))) (q (q (q (q (w 0x7e42b249a3821a 0x8e412f49a583ee 0x1344169864e934f 0x16562ca80d089a3) (w 0x2502327c03b0945 0x193a0fcc1f903ea 0x16a4345464f8072 0x26ae292811d1353)) (q (w 0x12224d6c4750905 0x10524d7c32b065e 0x15ec31780b70166 0x156a059c8a10ba6) (w 0x159a20ac25f0a26 0x120a4d8c2b50a76 0x26a429349b38a12 0x26de23a864e936b))) (q (q (w 0xafa269c4d30a8d 0x227c2a349b9856a 0x26ee1b38310913f 0x2a4dec0930b29) (w 0x26c1ce49bf805a 0x15c0e0409b816e 0x230c0e0417b82f6 0x21cc34448c3823e)) (q (w 0x9da4e0c5270626 0x14ec2b249c38362 0x223626f888c938b 0x271e07b819b04ed) (w 0xc4a4e4c7430239 0x21ea40fc459103e 0x202c0df49cb80c6 0xe0c1cd480b8586)))) (q (q (q (w 0x168c2f482be939b 0x23a64748482939f 0xb924e8c2e70795 0x274e1d583ad066e) (w 0xae24eac00701ba 0x24e44a9894310ee 0x22b40cb48779176 0xc3a4a1c27d1112)) (q (w 0x14cc41c49d7858e 0x201620388049073 0x2766220843b0ba9 0x276e220843b1141) (w 0x27761c583d10755 0x16223edc2e70fb5 0x9bc3a2819b01ee 0x21ec13945898472))) (q (q (w 0x202c2f4819b0b46 0x9f42c482b30586 0x266403182230472 0x168e26284fe8b13) (w 0x202e08f874308b1 0x115c43dc7930739 0x82e105825a9333 0xb0a4efc7710ac9)) (q (w 0x1bda3f7c5330fde 0xe4c00549e189c2 0x2796299856293c7 0x279e077829f04b5) (w 0x116a4f4c35909dd 0x7e416147a98f52 0x27ae17383c483f3 0x127a4f6c33905c9)))))) (q (q (q (q (q (w 0x6024f7c3470686 0x3141d1418183c6 0x140c48c49f185aa 0x27ce3ca86889233) (w 0x27d6001859b01f9 0x23c048801b0101 0x20607b82748037 0x1dd24fbc0e104b5)) (q (w 0xa6a3bac4e10a66 0x14ba14dc4e10a66 0x1d6c32c49f98ad6 0x27f61c087de93f7) (w 0x27e222fc45f0fa9 0x10941d847d587c2 0x280633884fc93ff 0x26461ba89910d19))) (q (q (w 0xe8628085070741 0xc0a49fc2ed127d 0xf1c1e4844b0086 0x126626184989407) (w 0x4da3dec0410f79 0x1532502c2730082 0xeea474c4c511d2 0x11623c3c4570f0e)) (q (w 0x6ca4f9c51f13e6 0x12ae02682090956 0x1fca4f9c37313e5 0x1f941e44a0780d6) (w 0xd6c1814a098212 0xf24506c3c71417 0xbac24f4a0f8726 0x13842b44a1189c6)))) (q (q (q (w 0x13f4451845a9427 0x285e16687ca942b 0x65a50cc1070271 0x4ea50dc02d091a) (w 0x153250ec135007e 0x22bc0cb485f90be 0x240c3a04a1f84ba 0x9d43ab87e10336)) (q (w 0x147c15980f70cfe 0x1df6176877d123e 0x12ba481c0df0015 0x147a510c4ad0046) (w 0x11e42484a238cfe 0x83449b4a25896e 0x289e1c583c8926f 0x22ea514c1b111ad))) (q (q (w 0x23da4abc23912ae 0x11e451048f7859a 0x12dc2964a2b896e 0x28be2728562945b) (w 0x28c607c80fb0b01 0x28ce45083190d1e 0xba41a8c35106a5 0xd4e3b8875709ca)) (q (w 0x1f223c7c78f093d 0x24fa51ac475059a 0x1f8435b4a3780be 0x17ec18846b78eae) (w 0x28ee212855e9473 0x24d251ec7c7073d 0x4345134a3f81d6 0x290e08688769483))))) (q (q (q (q (w 0xe8a426c84d073d 0x11d42424a45859a 0x213e075884e948f 0x292620184cb112d) (w 0x146a525c91d0a45 0xac1d54a4d88f2 0x1e441cd4a4f8752 0x30420083a294a3)) (q (w 0x295621f88c494a7 0x1dfa52bc7c30491 0x1f40a7477f87ba 0x148c528868080fb) (w 0x29460658248829f 0x1e9a52cc48f075d 0xde423747a78ad6 0x29763b2811894b7))) (q (q (w 0x297e1e3835b0791 0xeb2530c3d1078d 0x121a531c3ab066e 0x22522eec5dd0ca6) (w 0x12dc29548958f22 0xf1402583c694cb 0x29a619c84da94cf 0x29ae1c583d114cd)) (q (w 0x1d46241875109ed 0x1da44ff848b0a55 0x29b607187b88ed3 0x157a537c38b07a6) (w 0xe4c05749299252 0x2be08180d5047a 0x1252538c1f309b9 0x11243f34a7388f2)))) (q (q (q (w 0x29d652b839e8fcf 0xea453bc5110ab1 0x13f253cc331066a 0x13f253dc22706ea) (w 0x1a6c2a64a7d8446 0x2a063c5856894ff 0xf1a541c0e313b9 0x6b40e64a858722)) (q (w 0x28160828a04950f 0x9da483c2b3120d 0xf7c2974a898f6e 0x916122850c9517) (w 0xea2546c04d0605 0x6b41394a8f884a 0x2a4e074825c9523 0x2a56010802b026d))) (q (q (w 0x2a5e02080431411 0x263a54cc31d0899 0x6924c7c527044e 0x7b40ca41a58b76) (w 0x2a6e13c825a83db 0x2a7613c818d1089 0xf2c1e382ff13c5 0x2a7e10284ee93c7)) (q (w 0x2a8619783e70631 0x1d7a551c3db0a55 0x6523afc3ff0a66 0x7f40d04aa5805a) (w 0x191a553c49f0946 0x3bc12e4aa988f2 0x1602555c23904fa 0x20f2556c0bb019a))))))) (q (q (q (q (q (q (w 0xe443f3483d87fe 0x184412447e78832 0x8d400c89f48c23 0x2abe1cc8249049e) (w 0x2ac608483d70795 0xb12554c4b91551 0x26d408c4ab38bd6 0x171e1c085c6936b)) (q (w 0x46255ac2cd073d 0x3c434a49cf939e 0x1eb608687ac8d2b 0x2ade13980f71369) (w 0xafa55cc2cd090d 0x26d2489c1191226 0x26a408f4abb8182 0x740e649a98a46))) (q (q (w 0xacc33d4abd8316 0x24160d78904957f 0x9723cdc79b0775 0xcb41864ac18a32) (w 0x2b0e19c82e2865b 0xc02562c4371005 0x4c2563c4af06ba 0x14c2564c10500d2)) (q (w 0xff41b84acb8502 0x1f5614187d486e3 0x27ca566c56b1545 0xd5c2384acf887e) (w 0x2b4629c850c86af 0x24a2569c2810a59 0xf3c34244298852 0x21bc40149298716)))) (q (q (q (w 0x29c619f8a7095ab 0x29824abc27d12ad 0x9e43504a618716 0xcce1998a788d43) (w 0x134253cc27f1591 0x2450744d18812 0xd4e2228352941f 0x275243bc27d10ed)) (q (w 0xda41a949d5871e 0x290e13e8a4286a7 0x2b261f883fd0631 0x2652425c4751095) (w 0x144452c4995817a 0x10c42ad855f082a 0xeba52cc0ef0552 0x157c28881ef14d2))) (q (q (w 0x3bc15487b5082a 0x18c41144158862 0x916122839e9047 0x93a56bc17f0495) (w 0x10843da47c38f86 0xce42af44218a7a 0x2b6613e852e8f6b 0x21f41cf8aad1591)) (q (w 0xe2407c83bc95b7 0x92a56fc2ed15bb 0x1d943a4424b8bba 0x123417245dd8232) (w 0xbb424f4765805a 0x682571c47515c3 0xa144fb4035806a 0x2b9607c83ba93ef))))) (q (q (q (q (w 0x2b9e03481ab0399 0xee407c82f31049 0xbb41de4ae98e92 0xb2c263848295d7) (w 0x220c1cd4aed8a0e 0x220e3ad87910812 0x1bc20c2c1dd0309 0x210c32c4aef887e)) (q (w 0xd5e1ab846c9087 0x7d60fa81fd09f9 0x2a3a517c503145d 0x77c3324af1879e) (w 0x200a579c4f709fa 0x8e454d478b8f16 0x2bd62b78a8a9537 0x2bde024804d0795))) (q (q (w 0x158a34fc69f0ad1 0x1eaa57cc5390886 0x1a7257dc443088a 0x8cc3aa4afd9296) (w 0x2bfe25e8aca8eab 0x2c0636983d30e51 0x2c041e883df0d95 0x2c0e45281989603)) (q (w 0x2c1638b83d90d91 0x2c121f4c3e90899 0x9ca582c51d1602 0x5e43804b078ec2) (w 0x2ab418c4b098e4a 0x60c2bf85b49617 0x7442dd81a0961b 0x2c461ea89f8961f)))) (q (q (q (w 0x13f2589c3730d3d 0xfc44cc4b1586e6 0xba418649998872 0x42c1e34b1786ce) (w 0xcdc3da4b198726 0x73c00f81c8866f 0x2c6e28985588f6b 0x1ea58ec0bf0db9)) (q (w 0x58203dc5db0a0a 0x24e20f9c1f303e2 0x42446a4b1f84f6 0x15f4316840e91ab) (w 0x92400a8b0c881f 0xd1427b457d848e 0x19fc3b884e50ac6 0xee2316c6870ce2))) (q (q (w 0xab2586c44505d2 0x2222590c1d303ae 0x10e44504b2384f2 0x69c42b4b25887a) (w 0x215e140827504e2 0x2c9e072827b1269 0x702594c2c91049 0x1f8c0df4b2b82f2)) (q (w 0x27c09d47e38a4a 0x14cc3b14b2d8272 0x2cc6063811a965f 0x1eaa4e8c9d10949) (w 0x5e41274b33899a 0x2cde073813a966b 0x249259cc2ed0619 0xb9c463492580c6)))))) (q (q (q (q (q (w 0x2a9424848c784ee 0x4141804aa58926 0x126024890a9677 0x293a485c38b15e1) (w 0xf1a578c4250716 0x14045704b3d8fca 0x8e41374b3f8ec6 0x8cc11a85e09683)) (q (w 0xacc07b82769687 0x1ede10887b6968b 0x15124a5c94b0ced 0x7025a3c53507ee) (w 0xacc0404b4980c6 0x2d2e4c686628103 0x96a5a6c5330a8d 0x1f845704b4f81d2))) (q (q (w 0x11643c586390a02 0x2d4621f84e106e6 0x93a5a9c4c50aa1 0x27ec32d4b5582e2) (w 0x31c4b649fb8a66 0x2d662ff8b1496af 0x2d6e26484c70f55 0x2d762a2887f10f9)) (q (w 0x21e240dc81b1005 0x27ec4cb45ff8bfe 0x141c32e8ae096bf 0x1384401881b0d4a) (w 0x5e41234b6185da 0x2d9657e865896c7 0x120a3bec43f0ef9 0xb5a5b3c4870302)))) (q (q (q (w 0x20925b4c5810bee 0xfdc4e64b6b8886 0x110c1dc49cd859a 0x26125b6c2ed070e) (w 0x8640e04b6f846a 0x2dc08d4b7182ea 0xad44e24b7381f2 0x2dde0cd826e96eb)) (q (w 0x13fa5bcc0630625 0xfcc4b94b7b8446 0x151a5bec45708b2 0x139c0e84b7f8a6e) (w 0x2e0e29988029703 0x77e27e81df09ed 0x13da5c2c32709fd 0x1d6c2658545064e))) (q (q (w 0x2e1e34386710d02 0x2e2615b82b50b9d 0x220a5c5c90f0ec5 0x8409d48838702) (w 0x93c0b98612971b 0x237607688dc971f 0x200c5c8c5010941 0x7fc2504b9389c2)) (q (w 0x39c09b4b9583f6 0xd3c1a284fc972f 0x2e6e1a589e49733 0x104a5cec4450772) (w 0x2ad2317c5d30c5e 0x273418c4b9f8702 0x25fc37549cd8b02 0x2e8e01e81bc9743))))) (q (q (q (q (w 0x6160de8185037d 0x2e961de83070235 0xe7a5d3c013023d 0x47a5d4c381174a) (w 0x31c3764307860e 0x1a2c2d487809757 0x15fc11b4bad8a4a 0x14cc4418318846f)) (q (w 0x93a5d7c443088a 0x28c44da4bb182fa 0x6de0db89409767 0x2ed6070827b0f9d) (w 0x2ede16782e91049 0x1b5a0d2c1a503a1 0x24ec5094bb9976a 0x6c4258493b9726))) (q (q (w 0xfe420588249777 0x5a43584bbd8192 0xd0c1a584f6977f 0x2f060b9824e8687) (w 0x159c1a585390631 0x139c2b44bc38ad2 0x16044e68608978b 0x2f2610d85d0978f)) (q (w 0x74223bc5d508ed 0x228210ac21b042a 0x2eda5e5c40907ee 0x2e8a5dbc2c905de) (w 0xcc0de4ba3806e 0x6f65d183bd0072 0x2e125d1cb89057d 0x7b25c2c62f065e)))) (q (q (q (w 0xf9c5c241ed804a 0x3f41de43e79732 0xc18c859b0692 0x2ec0668381155a) (w 0xbbc02a830e8007 0x2e16082800a8b37 0x6525e6c0b91779 0x24c4fa4bcf89b2)) (q (w 0x1226262848897a3 0x1f7a5e9c4e114f9 0xdcc3d447df818e 0x2f5633884f88f53) (w 0x2a9a5d5cbab0d85 0x9e45d04bd78c9e 0x29ce25c8a7297b3 0x2f6e36680c70e21))) (q (q (w 0x1b1a5eec3b315dd 0x2f7e36d86c10196 0x2f8638980c70d9d 0x1ac23ebc7d70dad) (w 0x29ca5f1c6d702c6 0x4143d84a73831a 0x2f961218baa8f63 0x2a9a591c18d1645)) (q (w 0x3345e84be788ea 0x2fae0f5855e97d3 0x1bd25f6c84f0d81 0xfc0e34bef90fa) (w 0x2fce1208a9097e3 0x1abe0b281690d5d 0x20925fac1dd0589 0x8e45484bf785aa))))))))) (q (q (q (q (q (q (q (q (w 0x2fee5188bae97f3 0x1602594c2cf1651 0x60205bc0b7018a 0x11d42438483002a) (w 0x2ad200ac6cf0da2 0x2a7437a82ef016e 0x1a043c88baf0d86 0x19fc3ab83bd1742)) (q (w 0x1b9205bc3810a3e 0x2fe40c0c73d0f9e 0x1ce43e786e297fb 0x3043e786d697ff) (w 0x30065ec86c30df6 0xe7c34585a91749 0x19fc3ab86810f22 0x1b0c60083810a3e))) (q (q (w 0x2e9c5d940b7816e 0x2e9e1958319174b 0x2ebc16685b70029 0x1a043a7897f0d9e) (w 0x3145fd40158a3e 0x2a7428f8681002a 0x2f6405b80f717f2 0x26dc5f340159742)) (q (w 0x1bd24dbc6cf0da2 0x2fec16a8bb3953a 0xe7c5d785bf136e 0x1e444bf8381002a) (w 0x147c33f87e10d02 0x3dc5fc8a9d076e 0x565d08bd9016e 0x6043bd8561057d)))) (q (q (q (w 0x1a2c2f780c117fe 0xedc28f867f0fc2 0x2e9c1cf418197b2 0x54361818113fa) (w 0x3dc5ec8a9d17f2 0x1a2c2d48381016e 0x2e8428f86810f22 0x1b0a00ac4450886)) (q (w 0xc6434585a9174a 0x111422189fd0656 0x1e441c080b1073e 0x5600a851f0d02) (w 0x20da05bc4e70ac9 0x12d20c0c5330732 0x1bdc0d6826f111a 0x8e404a850d08e6))) (q (q (w 0x1bdc3f88bf8812b 0x29e404a80cf001a 0x1d5c1de82e715d6 0x44429982850ee2) (w 0x33a006c43f0fae 0x3404980fd0002 0xe040c0839b081a 0x165c5d087910cfe)) (q (w 0x540888baf0b3a 0x2eca006c51f0d02 0x33e1cf8095859a 0x1a043c88381001a) (w 0x1bea006cba10a3e 0xcc18741819772 0x19fc3ab82ef077a 0x2f342b0c68910e6))))) (q (q (q (q (w 0x147c1c083990302 0x360068015088a 0x341cd80951741 0xe0428f86810f22) (w 0x1a043c88381019e 0x1b5a006cba10a3e 0x80c0e34095928a 0x1a43d881ab1056)) (q (w 0x1bd4005818d1646 0x39406a82850df6 0xe04058839f059a 0x25428f86810f22) (w 0x3404ac0b101c2 0x20da006c0151742 0x14cc07e85991796 0xe041dc803b0d02))) (q (q (w 0x248428f867f0eae 0x27d40648180802b 0x24c00a83b90076 0x1d5c1c08b0d1242) (w 0x34088851f0cfe 0xe043408791019e 0x2e8404a8ba10a3e 0xc640628a30812b)) (q (w 0x14cc441801507ee 0xe041cf80930736 0x248428f86810f22 0xe7c0588bfc802b) (w 0x1a043c880f717b2 0x2f645fc40c98702 0x5406440cf8da2 0xe7c1cd8093177a)))) (q (q (q (w 0x1a043c882ed0076 0xe0458683b91242 0x5628f867f0eae 0x28c411b860915a1) (w 0x3e416782cd176e 0x1a0417680cf002a 0x3dc3b889b11742 0x1d5c1c083b90076)) (q (w 0x34490851f0cfe 0xf9a006c6ed012a 0x26bc0b881c70422 0x1bdc0d68aa90dea) (w 0x2bac18982e7009e 0x2fa45d78327077a 0xe7c0658aad0006 0x1d3c3ab88730ce2))) (q (q (w 0x1a2434385610f22 0xe0428f86810cfe 0x9fc221843f001a 0x2eac1cf40038222) (w 0xe0428f86810f22 0x53c001800d0486 0x1f5c09840038702 0xaf200ac0b10196)) (q (w 0x2e2404ac56509e6 0x326299854710e2 0xe4bf80030dd5 0x93c2a381e30305) (w 0x4fc0f0814a819f 0x93c11a82330306 0x1a2c2c585af14a2 0xe64006897f0a3e)))))) (q (q (q (q (q (w 0xc642db85d30b56 0xb3c22284430656 0x1bda07ec62f059a 0xef457582e71552) (w 0xb3c16680ce827f 0x162c299800d12fe 0x147c340875b0d16 0xcac18c85b70732)) (q (w 0x3f2067c4450886 0x10fc221832b088a 0x269415e40cf819e 0x33e067800281fb) (w 0x52e07b8a4b027d 0x1bc18883750d61 0x544398bb7009e 0x147c4fe86890176))) (q (q (w 0x1e445f7814b001a 0xe04067851f0d02 0x9fc0018443087e 0x52e27384f88007) (w 0xc0678be513f9 0xe4bf86eb001a 0x2ec066803b13e9 0xe7c1dc80c7019f)) (q (w 0x1a0433f87910eae 0x341c0851f1242 0xe64183414f8006 0x16a4006803b155e) (w 0x1d5c1dc868b0b16 0x24841c0851f0cfe 0xee20a7c14f0006 0x248433f8757019e)))) (q (q (q (w 0xe743ef80030a3e 0x340a783810fda 0x36193830c8007 0x33e25d8ac70961) (w 0x12c40a7c8fd095d 0x5c44ae86f48303 0x1be43768827153a 0x78600180b10307)) (q (w 0x78e37687cf0df5 0x1b5c3ea80c10d85 0x78c37986f90df6 0x2c4001843f03c2) (w 0x5941f0813483c3 0xc1e45184fc846f 0x121a193c0030df1 0x159c39c850112c6))) (q (q (w 0x69c13782b30e8e 0x96c54e87cf053e 0x2c441381710472 0x1b0c06086d687cf) (w 0xf9c413818b0fe6 0x188c3a786290d52 0x2c44a980f70e92 0x1b5c52a86f287cf)) (q (w 0x1b8406086cc890f 0x7841f383268ac3 0x3c00b894e83c3 0x159610688fc87cf) (w 0x2a0f0c1e10dd9 0x165e23d851b0156 0xe0452a840110f5 0x16ae47380f48b3b))))) (q (q (q (q (w 0xa7c0c587f31271 0x8e407089f7104e 0xc0c181e28b6f 0x80c5f8810e8307) (w 0x8e414f81a704de 0x78e06c83b304ae 0x1f2425d84730961 0x23ec51a82cd0dee)) (q (w 0xecc08786f50356 0x95e0b882390702 0xe0437a8a350ded 0x22e459182568ba7) (w 0x7840c180d903c6 0x254a0c1c3270b6e 0x60c13981ab109e 0x62c3f941838472))) (q (q (w 0x2a742e941e3904e 0xc0212bc82702e2 0x14c4259856b0c6a 0xe5c12b84bb055e) (w 0x12ec2e942578766 0x24dc12b803f039e 0xa64147882b0c42 0x8e412d8a9d04da)) (q (w 0x60c0f1882702e2 0x165a0f1c1e1064e 0x9bc0d381ad054a 0x96c0c581e312ae) (w 0xc9c11c8a9d104e 0x27c082876c83c7 0xe5c0f1809f0b56 0x2a0f1c1830766)))) (q (q (q (w 0x21bc252425781aa 0xbb4152c4e1165e 0x165e1c085cd0dca 0x3e42d5cb29073d) (w 0x1114252865b0f22 0x256427080fb0886 0x1b5439e82ed0d5a 0x146a2cbc5970702)) (q (w 0x61c23d80a5127a 0x22b445c8b2301ea 0x254c3b785971056 0x9cc159819b0356) (w 0x78c5fc88bb1272 0xc9c11c81e1072e 0x191a0c1c6ed0306 0x9d425d87610aca))) (q (q (w 0x265a0f0c2730a2e 0x12ec29641e38c2e 0x15960c488bc88f7 0x60c14082790e29) (w 0x225443e41838006 0xd4c1748a388b2f 0x174e270890e8b6f 0x2642304c4d903b1)) (q (w 0x10042cb4617859a 0x124c19c84dc8c6b 0x78c1cf476d892a 0xcd4227846883c7) (w 0x19242ac831b063a 0x1ec617689968edf 0x19da3efc4f10619 0x1e4c40b47ed8bde))))))) (q (q (q (q (q (q (w 0x165a3f8c87d0f27 0x1d8a2cbc72f07fe 0x18aa40ccaeb1032 0xac5614117822e) (w 0x1d1a41bc4950926 0x8ec3d14747856e 0x2cca3d1c25b04c2 0x1f1c1cd487b8996)) (q (w 0xd4c2fd8b168f8f 0x2236171882890fb 0x1f1a44ac6010621 0x1e4412247c7859a) (w 0xe0457585c70c46 0x3f2122c475059a 0x5fc30880fd856e 0x187c2c5824f1762))) (q (q (w 0xe7c4b685e70d46 0xbbc05d8bc68b8f 0xef41cf84830686 0x1d5c3cc86510ce2) (w 0x5fc34886970d32 0xb344758659048a 0xe0426285510812 0xd0c17789cc848b)) (q (w 0x1d5c3e9866d077a 0x33432686550e9e 0x140451e84830176 0xb342a88409048a) (w 0x29fa122c4c50702 0x15464ad840d0fa6 0x1f5c09a80f70489 0x15441f084510306)))) (q (q (q (w 0x9160c18381098a 0xee20a5c2170295 0x184457d87ab05ea 0xbd612482330296) (w 0x1e6412280b11569 0x14cc1c086590d2e 0x3ec029811a848b 0x19565f281828aa3)) (q (w 0x2ec41fb82d505e9 0x195444e854b073e 0x162c3ab87990ce2 0x1a7434886970d32) (w 0x60c26283810cb2 0xa04122c2450a66 0x78217ac56d0df6 0x21ec2a3454b835a))) (q (q (w 0xad4222875b0cab 0x20645b08623056e 0x1bd240cc53315d6 0xb1c24c42f585ea) (w 0x12663ad8b570a8e 0x18ac311858b16aa 0xbbc412489d818e 0x169c3e98ba89173)) (q (w 0x23ae2eb85df0eae 0x11e4067c1ad019d 0x2d842218818921f 0x227409f48198da2) (w 0x12f41c080f70a66 0x2b2c1f086c30306 0x21fc2a3413f897a 0x124c16384c3073e))))) (q (q (q (q (w 0x168408d4921892a 0x46e00c801112da 0x14cc140854b1031 0x8d408d88249033) (w 0x92412782e905de 0x23ac20483f7077a 0x20640638587113a 0x14cc0c184bd0702)) (q (w 0x20662ea80c88237 0x17bc3ad88830d4e 0x1294331865b0cbe 0x11142218be90072) (w 0x1b4427082ed16c2 0xa040c180c70a96 0x232413848838a66 0x24842f38517113b))) (q (q (w 0x126629983810932 0x215c2eb82b313bd 0x5c40c484e1049e 0x1b0c2a584990dee) (w 0xa040c184bd1106 0x2b2c1f0811b0a66 0x15b417a813f097a 0x2a08dc56f0df6)) (q (w 0x193c5f4413f91f6 0x1d5c3f0839f077a 0x229c2fe85fb0f22 0xe04166837305da) (w 0x1d643a4418988ea 0x15ec5648b25162e 0xff405d80cd155a 0x41448786f685eb)))) (q (q (q (w 0x10241fb87aa8933 0x215e25e85308adb 0xbb43a085010f1d 0x138421f878f96c2) (w 0x17c113896a9107 0x23ae52e8aea9193 0x1bd2487c4bd15a5 0xc9c4878281048a)) (q (w 0xf8429742458236 0x46c12286d50516 0xa0423d4921864e 0x2b8c3ef8a3c927b) (w 0x24f439e847505da 0x185430d87e10c02 0x243c39c8963073e 0x248406382450702))) (q (q (w 0x916193811b0306 0x165c0c181890de5 0xc9c08d893d0702 0x46c193890f0dea) (w 0xf8c2974189848a 0xc9c14083b3072e 0x9140c481110236 0x21bc509411b8df6)) (q (w 0x229c1778ada8313 0x165e26b8320848b 0x762169c2d317ed 0x171a115c22b0452) (w 0x8d416985c78a0a 0xb4e1698a748fbf 0x1772437c57f1711 0xb4a490c183018e)))))) (q (q (q (q (q (w 0x87c16242d38fbe 0x1e5c3df8b890bce 0x15fc319841314a2 0xe7c1ce82d51462) (w 0x3ec07c80c70702 0x3ec169831514ae 0x150c063892101f2 0x104e1c081830236)) (q (w 0xd340d182170401 0xee457485cf1712 0x162c31285b91762 0x1aac35285770afe) (w 0x8cc2e3856305aa 0xc5427284130a0a 0x31c0da838105a6 0x248407d80f90306))) (q (q (w 0x8060638b9e8347 0x2ec456b886f0acd 0x187c30a858b0ee2 0x3ec07c80c70402) (w 0x139c3cf42018a72 0xb4e2e78b89042e 0x2ec40be84c90fb1 0x171c16a857f05a6)) (q (w 0x68c10085090466 0xe0449080f901f6 0xaea0d1c183018e 0x15ac37942019712) (w 0xb4e193811b0577 0xbbc17a431597ba 0x2fbc1b982cd114e 0x4c217ac47d0702)))) (q (q (q (w 0x58c44186f50932 0x1b5c35882f500de 0x32c05883810766 0x180431187910306) (w 0x1d5c31c83770c4e 0xa2c16983150e92 0x1bda098c6c3064e 0xe040b1c8830a96)) (q (w 0xd3614580f705eb 0x1b44209c2810a95 0x197c3548b93069a 0xe41dc86270c52) (w 0xc9c1c08be90076 0x3dc0c1831505a6 0x126437a403b8262 0xe041d98883059a))) (q (q (w 0x1b0c140838102c6 0x1e441cf82d3064e 0xe0418a87490c46 0xbd4169403b8076) (w 0xec07b83270502 0x1e441a985aa8077 0xdcc22c863b0c72 0x3e407d83811332)) (q (w 0xec06381318bba 0xee0c182d3062a 0x18ba0b1c7d50e5d 0x17ec186839b06de) (w 0xf8423742d38c2a 0xb2457983650de6 0x19ac32f87b105a6 0xe0457586b70c4e))))) (q (q (q (q (w 0x110c22284370a86 0x13840c180cb0fae 0xa2c23d816305da 0x46c193843f0076) (w 0x1ae4113893e85eb 0x5401983e100de 0xbd407b8bd1026a 0xa2c3eb847b02c6)) (q (w 0x2c401d811b064e 0x60c06680cb018e 0x1f841694015887e 0x1b4416687b105da) (w 0x54487893d0d9e 0xc9c08d85430702 0x60c06380cb0076 0x562218445087e))) (q (q (w 0x58a066c4e10f1d 0x1b42169c28b08f6 0x334169c2d3127a 0xec193811b0702) (w 0xbd600a8183018e 0x189c3c886010489 0x91616683810c46 0x21f4122834d0e91)) (q (w 0x60c4878735059a 0xec145847b002a 0xbd44418373064e 0x12ec29540158702) (w 0xecc44183e30da2 0xe0417a824588a2 0x5401d8327072e 0x23aa00ac183018e)))) (q (q (q (w 0x142412442f58702 0x1642bf85bd154e 0x162c3f08601061e 0xe7c30f86150c36) (w 0x1f5437943159652 0x1b3c16681e2869b 0xb4c176834d121e 0x24f437b41e38702)) (q (w 0xc521a6c03b064e 0xbb417a80f901f6 0x111422181e3069a 0x46c0c181b50702) (w 0x60e00a803b064e 0x243c49e81a30e69 0x334169803b064e 0xc9c08d83810306))) (q (q (w 0x11ec37b411b8076 0xc9c1cb82450516 0xe0408d88830076 0x5408d843f0262) (w 0x13dc4518458802b 0x5e416687c48077 0x1b9451686e28237 0x60e27683208263)) (q (w 0xe720d1c061124d 0x1fc20f1c3810f26 0x19c458a42458702 0x46c28487c885a7) (w 0xb9c0cd88d68237 0x5e4166811a862b 0x45e08b8aea8237 0x2624028836b0165)))))))) (q (q (q (q (q (q (q (w 0x4743c3845906e2 0x18ac2d480c50702 0x10fc3a487570c72 0x3160d8800a8167) (w 0xd362488bcf0929 0x11be3f087711725 0x157223dc2051209 0x22a4127449989b6)) (q (w 0x14ac14183e289b7 0x58c368454b8a5a 0x16ae141852e8acf 0x2ab42e587570379) (w 0x171e5f487488b7b 0x1b3a2bac60f0ae9 0x243452345dd8faa 0x18ae02e88c28c53))) (q (q (w 0xb540bd8619073d 0x1394500862682f7 0x2fa456489730776 0x10fc0638381155a) (w 0x188c0de42d587e2 0xe6416a860f0b86 0x6f60bc82230702 0x156216ac53f0c11)) (q (w 0x2a92219c4d70866 0x2f52304c5590a1e 0xca4332461989c2 0x137c51587128c4f) (w 0x197e031880a8c5f 0x152a324c3350c91 0x152e25b83b3072e 0x1aae1f0816508e1)))) (q (q (q (w 0xa8c2ad82d50abd 0x1c4e14782ac85ab 0x197a324c6490ab1 0x46c37a474986e6) (w 0x152e2a5878f8702 0xd4c3c9cbc10f55 0x220c37b479f8b16 0x152e2a587c58702)) (q (w 0x1bca313c62714f9 0xb8c1a6454b8a96 0x135c1808005069b 0x241430488d709da) (w 0x11e416a81d3035e 0xecc1cb878f096e 0x25aa16ac54b085a 0x88c2ee87d980c6))) (q (q (w 0x1254163859a8bbb 0x93c15b8171171e 0x17bc2c58601057a 0xfbc3b5861f0c36) (w 0x46c2ee8479096e 0x19023b5c2230702 0x6c418047df8336 0x1fc627784af095a)) (q (w 0xc7c1ca80070699 0x2c8415688510fe2 0x15642ad84d909ae 0x2fac45e47f188f2) (w 0x60c482480b89b2 0x202c30481d909ae 0x1dac3f8853d0a7e 0xb542ee84b708f2))))) (q (q (q (q (w 0xe0408d83b3072e 0x1f64368411b8a96 0x3ec07c8b288307 0xe0403182f5116e) (w 0x111422186c305da 0xe041118183019a 0x46e2a5811b0faa 0x171a0c1c1bd0489)) (q (w 0x163431c82ef0eae 0x10fc0638381102e 0x166c3ac8846837b 0x21f418c8aad05de) (w 0x6f41cc83fd07e2 0x91608d86f30702 0x9143ea8bab0235 0x2c5c585411b8dd6))) (q (q (w 0xe641fe83f10b36 0x2edc02a888e848b 0x115421e84391652 0x20743ca82450736) (w 0x19b433786750f22 0xb5605d83730702 0x19ac15a82b70f3d 0x88c58a869f0cee)) (q (w 0x1e3a17ac373087e 0xfc417a84df1456 0x220c37b81e307fa 0x5c446141e38702) (w 0x15ac0f186f285eb 0x17ec0b985bc83c7 0x139433283190c0a 0x13fc1fe83f1048a)))) (q (q (q (w 0xe0416a81bd14fa 0x60c1b982230a86 0x139448441838de6 0x78a0dec36906a6) (w 0x1bac08d856b0306 0x60e43a894e8237 0x28c41b78b891785 0x2dc45b9857f076e)) (q (w 0x5ec436899b10c2 0x166c111838100c6 0x46c376417b859a 0x78e0b982468237) (w 0xa7405683eb0729 0x2352056c23f10a2 0x8e4593424587a6 0xb561e78af0853b))) (q (q (w 0x2b9a1f5c27917f1 0xda42db445584fe 0x123c0f78a688a97 0x144c2ae8519075e) (w 0x3bc130843104b6 0x15ac445448f8552 0x105652c84148b1b 0x250c5f688a512ad)) (q (w 0x167436082a90f9e 0x10b44b8459b84fa 0x10fc3a4459d8552 0x18040bd45b78de6) (w 0x186c2d485cb0ee2 0xe0455a861f0c2a 0x15ac15784b70dea 0x172c320417b8b6e)))))) (q (q (q (q (q (w 0x9cc187819b0c0a 0x3dc07c80fb1652 0xbb406681170886 0x5ec111854b0dee) (w 0x18c1c0827d0472 0x5ee2cd86cc822f 0x2ed41c086350dad 0x1bd408b817b0de6)) (q (w 0x20c4091827082f7 0x137c49b8b130566 0x244411c843f1456 0x24441f182230de6) (w 0x48e0bd83b3072e 0x1ff409187c50de5 0x1b0a091c1170486 0x45e09187d5022e))) (q (q (w 0x48e1b7805b1049 0x45e08d81170dd5 0x45a0bdc05f023d 0x10643b74117802a) (w 0x45c193454b8a7a 0xc9e3c08708822f 0xc3a2cdc19b1511 0x1eaa091c30d0246)) (q (w 0x2cc36c45398a72 0x2c43e785430182 0x10fc20087868167 0x1f3c1c080b30d82) (w 0x1f3c07b85610162 0x46c058827d12a6 0x18e424340b3822e 0xecc57783bb0eae)))) (q (q (q (w 0x254c07b8bb50702 0x46c37982830162 0x2ce37c80b3022e 0x65a0c1c1830381) (w 0x209c4a988af11ce 0x2c41d9827d0472 0x1b62243c11b022e 0x121a2b0c6c50182)) (q (w 0x96a243c0b30faa 0x1e9c154851304fa 0x1adc2e081c08b6f 0x4c417684e10446) (w 0x48a098c0c100c6 0x67c2fd84431652 0x1ab435b80cd037a 0x2e417684e10446))) (q (q (w 0x3dc09886c10ace 0xabc4a98171096e 0x16dc2b0827d104e 0x15ac22880b10702) (w 0x46c059811708fa 0x1be405987d5090e 0x2e65c887628167 0x9bc0e7823f0455)) (q (w 0x5600a80b2822f 0x87c059c2170ba1 0x4c641587a28237 0x52115c0f707d5) (w 0x31c08c40158006 0x9dc1598568890f 0x12c4259851709be 0x211c1dd82e701ee))))) (q (q (q (q (w 0x158621f87570ee2 0x16de15f8b450231 0x16f60bc87bf049d 0x2ec4127817f0c21) (w 0x18c0bc88c28b8f 0x2b3438145dd8446 0x1f62304c7090dfe 0x18d637586118446)) (q (w 0x1b1c36287d10d9d 0xc5417046758c6a 0x275a34fc223116a 0x235c24a86c785ce) (w 0x16940cd81710c02 0x11e408f82e11186 0x19d41118063096e 0x88c4b483268eb3))) (q (q (w 0x141412443278eb2 0x18e42c587710ac6 0xecc47084590c8a 0x182451084df06e6) (w 0x541938709096e 0x1c42193c67508f2 0x1bf425b8acd0d3e 0x5419387150e1a)) (q (w 0x1162193c6c30cea 0xe3c3dc4307860e 0x1d0c08c467581b6 0xec23a1c4590d3f) (w 0xb7c46c87598052 0x1e0600a86ee8ed7 0x162c30681b9049d 0x47c37685230d16)))) (q (q (q (w 0xc9c291868b0b52 0x1e1e15988da8373 0x1b120dcc1b90dd5 0x6e619381b912fe) (w 0xc9e07b84130df1 0x4642d4864510c5 0x191a193c3ef064e 0x33e25d80cf0096)) (q (w 0x7243da81ef0331 0x1e3c10888cc8f1f 0x11e42ae826f0566 0x3dc067850f0a2e) (w 0xecc25d82810826 0x6e419386f9035a 0x10742178320864f 0x80e10181d8885f))) (q (q (w 0x79c28b826f051e 0xa0420981c9019e 0x5c437c81ad0976 0x6e41d98327049e) (w 0x1be44408412864f 0x6e419385df0b4e 0x9bc15989ce864f 0x78406780f70a2e)) (q (w 0xecc19387310502 0x1d0a193c1b9035a 0x78407b8373087e 0xc9c38a87110502) (w 0x24f20f0c1b9035a 0x177e37c83278ad6 0x17c1ba88950b49 0x177c0f0405f82f6))))))) (q (q (q (q (q (q (w 0x8c42db41e18372 0x87c5c445b78492 0x11e40c788d88bbf 0x12cc3b088c68e87) (w 0x1d342b182b309be 0x1d5c21f85610a06 0x12c18044b38ee2 0x17bc0d685b68ac3)) (q (w 0x147c345858b0b52 0xb120dcc1e10372 0x1bb20f0c2bf0bbe 0x2bb445041b98372) (w 0x158e1dd868f070e 0x16de3ab843f06a6 0x1b0a2efc57f03c1 0x145c13741b98372))) (q (q (w 0xb9c26f82b3096a 0xeec1df879b0e9a 0x93a3c7c7570ee2 0x19ec37c479f97ea) (w 0x1f1616c83208f4f 0x177a3e7cba10df1 0x14605a80c300a2 0x177a3ecc1ad0965)) (q (w 0x1fc605a80c301f6 0xc4c18882cb1171 0x47402985de8597 0x148c34585a90bde) (w 0x17bc05a80c30fe2 0x202e0dc85230d16 0x179c3ab874f0ac5 0xbbc3a945638bca)))) (q (q (q (w 0x202c37c475380a6 0x1d4e07d87529017 0x1bca405c80b0dd9 0x177a40bc4bb159a) (w 0x205a2b1c56305de 0x2c0a2efc4bb0fb2 0x13c1378a8711ce 0x33c08e851708f2)) (q (w 0xecc14081ad0826 0x104c07b880b0976 0x177e40585df0b3e 0x1ad40e787b7022d) (w 0x18e408e8377009e 0x3dc21f85e50b3e 0x6b420987190966 0x542ef8281064e))) (q (q (w 0x192a08bc80b0976 0xc9e2b583db14ca 0x1bca1bbc9150779 0x202c0dc80b1064e) (w 0x10fc2b187048967 0x177e11188ca8ac7 0x26742d385ed00a2 0xd2c05a80c30ac6)) (q (w 0x10fc1df87710f36 0x1e6c26f8a2b0eae 0x1463b88757087e 0x116432285ef0fe1) (w 0x146028843f06e6 0x6e4028843f10b9 0x1e0425981171016 0xe241f3859480a3))))) (q (q (q (q (w 0x1d5c3e083bb05de 0x116431e881d0c72 0x2de208bc43f06e6 0x104c4de86fd002e) (w 0x207408b80f701f6 0x10fc1b984590c7a 0x5438683270e22 0x18bc3cd41178162)) (q (w 0x1dc43ab843f0b6e 0x3ec4ca81e08697 0x18e42f7874f0696 0xdcc22c86450c76) (w 0x1c4408b80bd087e 0x2c400a870d064e 0x14602881b91016 0x116205ec0630bbd))) (q (q (w 0x18143228891076e 0xdcc11180bd131a 0x110c1c383ba817b 0x13f42678b80822f) (w 0x228410a836f09fe 0x85602886c28373 0x56e1b9822302b5 0xacc00587f31385)) (q (w 0x162c1248231057e 0x2c4291868b0bde 0xee2118c0e701ae 0x8c437c434b91f2) (w 0xd842354231842a 0x130425a83650f8a 0x13c3de80430626 0xb1c08281b10266)))) (q (q (q (w 0x1e9a1f3c3dd0762 0x9fc13784b38566 0x9a41bb44b5835a 0x4ce09d813301ee) (w 0xdde11182270d65 0x4ca2b1c1690c1a 0x2c16f80210982 0x1d5c439856307ce)) (q (w 0xec4291867f0d12 0xe3c25a838d06fe 0x158e1ee85190a2a 0x68c1f381690d7d) (w 0xacc15e85e9103a 0x1fcc00581b104ee 0x88c1ee83b1058e 0x2efc09942bd8e12))) (q (q (w 0x183c2fe86230346 0xb7c01084c10e6e 0x12d42b18709057a 0x14541c7838d058e) (w 0xeac1d8851906fe 0x2fca099c42507ba 0x1bca0d1c27f0202 0x4ce11882150266)) (q (w 0x8c63a6834b0ad1 0x8ba099c1330dd9 0xb94547422f914a 0x1dbc1998511057b) (w 0x39c09584b708e2 0x163456684250ad6 0x1bcc1a5c3df064e 0x1bbc10a83b30266)))))) (q (q (q (q (q (w 0xe341d44133802a 0x136c08f43e7883a 0x22cc18844b5817e 0x136e28883a88983) (w 0x27fc28c869505c9 0xf743bf80e9050a 0x293c15e4563884a 0x27c07942bd884a)) (q (w 0x16de1ef85aa8b2b 0xaf22efc1790969 0x144454746058a22 0x28ec2ad89ed0c5f) (w 0x1afe12980f10d2b 0x1bf611188230381 0x181235fc4250d7d 0xcce21286490666))) (q (q (w 0x19261ed84250ed1 0xf9e29e895f07cd 0x28ec2ad848b0c5d 0x29dc547448b884a) (w 0x165e21287c50b2e 0x122e1ed848b1599 0x18be1b6840508b5 0x291a109c2130585)) (q (w 0xadc109470d836e 0x251c270870c8427 0x19fc3f086810e9e 0x332386c6870ce2) (w 0x156a066cb610a06 0x8cc5b144db89b6 0x15e02b89788e23 0x1d3627182f30ef5)))) (q (q (q (w 0x22ac0fa871116b5 0x864162471196f6 0x1e6e07186d68ed3 0x2be23d3c27b12a5) (w 0x1fcc09b47b789c2 0xc3400982d68fb3 0xcc424847f18622 0x218219ac37d066a)) (q (w 0x28c42fb449185da 0x67c00c8b688bef 0x21e432081c106de 0x205e1c48ae49017) (w 0xbde07d82f70d6d 0x87c2c884cf128d 0xe40d08b0f0b72 0xbb41a986b7094a))) (q (q (w 0x1dc42708af90fc2 0x147c34182b7056a 0x1f843b88b3e8343 0x149c33f81a109c2) (w 0x1bdc0d0cba1036a 0x164656786f2899f 0x1a0e2678acf0265 0x146416d8a050015)) (q (w 0x1dfc2b189d513fe 0x1b0c21283dd050a 0xa165d086830b22 0x1a0c14280e90d85) (w 0x6a413c8b40850b 0x2a6c55f82a70542 0xa9e5d08683099e 0x1a2c2d4822b0231))))) (q (q (q (q (w 0xa1415380b10a4e 0x8ae5d08683099e 0x1ef43b082050395 0x8ec00581a903b2) (w 0x2a7434141a9847a 0x146a0e5c22b1742 0x6340d484930aa6 0x2c8c23c84b90aca)) (q (w 0x29cc3a181cb074a 0x8ac5d086830972 0x238406641a9899e 0x72e1d987030e0e) (w 0x1efc41686710e21 0x10e42f385e90bd6 0xdcc0ad82c5087a 0x1c5439b87090446))) (q (q (w 0xbc0d487310352 0x2f43684205897e 0x702115c1cb16a2 0x1bca03bc7b100ee) (w 0x113a102c2050456 0x11a428882bd0636 0x1094199854b0ede 0xc2c53e422b87ba)) (q (w 0x1d3c33581c11096 0x198c32d87e10b96 0x5e427082230f62 0x8ac2b587370e12) (w 0x1b4a115c1a90766 0x6a425f822b159a 0x1144304422b840a 0x17043f089968477)))) (q (q (q (w 0x1cdc0bc82230382 0x2a8c03182ed0352 0x8ee0d480150476 0x88c0bc806300ed) (w 0x8ec2b587370e12 0x8140d4822b097e 0x8ae25f8acc80ef 0x8140d480770e76)) (q (w 0x1dc115871480ef 0x1be203bc1a9040a 0xf7c14442058352 0x8ee5a886cc8457) (w 0xbb4031843f11a5 0x88c5a587b0850b 0x8ec142872d0513 0x12fc10281cb0456))) (q (q (w 0x10fc0ad41cb80ee 0x72c39787070457 0x8ee15a87aa8397 0xf6c2c686bf0c95) (w 0x1de0e58077040a 0x1cdc38482890e75 0x6a40e580770ad6 0x88c240894e80ef)) (q (w 0x19c430088c106e6 0x1bcc11586ea8397 0x1afc1a582148457 0x15ac1ed858d064e) (w 0x81411580770766 0x17b42cd864080ef 0x88c2d285a71182 0x92c28587c88457)))))))))) (q (q (q (q (w 0x9d2142c179059a 0x1fd42904289951a 0xb6e0788934854f 0xc9e1c583cf0789) (w 0x2cf415984370ad1 0xe4c501434b84ea 0x113e408839c874b 0x201a240c4c50ebd)) (q (w 0x131427c44cf880e 0xa440a881448a17 0x13ea0a2c55b014e 0x9a425741518fda) (w 0x158e00a86f08a97 0x158c3f381451509 0x51620c846d0a7a 0x1a141f682910141))) (q (q (w 0x1bbc20c853d071a 0x1064236853d0ab6 0x1645b740a1828a 0x26d44d486690066) (w 0x1360268276828b 0xf3c16a80f30d09 0x1d3c4d642918716 0x1ed403881ce87db)) (q (w 0x106616689ac80e3 0x296a1bdc37b0641 0x1124050446d8896 0x159603189c88143) (w 0x12121acc35906f9 0x1a943a7865d036e 0x2e0c270829b0d46 0x22120dbc4c508ea)))) (q (q (q (w 0xe8c1ce80330026 0x128a1bec119023e 0x14641e24485806e 0x174433384d48ad3) (w 0x16464fd87b089ab 0x12522cdc6370e41 0x83458345c1896e 0x18060e981af0bc6)) (q (w 0x1fba304c2ed11bd 0x27c087465d8446 0xa0425d8a868cc7 0x1154036800a8ccf) (w 0x68c13f81ad039a 0x1d5c3bc8aea88ab 0x4642d0859f0f7e 0x141c55a4669817e))) (q (q (w 0x53c46b4683850a 0xcac006414f896e 0x131427a87f0801b 0x103e197840e8d4b) (w 0x2a4a096c12d088d 0xb6426e444784f6 0x91450583c885b3 0x1afe1e9838b0212)) (w 0x1c1e4f782eb0619 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(6,180326148710470),(10,16979255381),(13,515044718053547161499015979150),(17,1121523314164293729),(23,136904768659609),(26,1324083581899038729),(29,495455339148984400),(34,6494006103054195196039),(36,7969822193993922060423),(38,896320791397974151),(40,9335092931777203462169),(43,1261030437598470149),(47,38484584857617),(56,574459795310133834047684739206),(59,1139536064345866327),(61,562997787881807901),(62,544759511306622050728527675525),(63,124258908332187),(64,101166210342935),(68,7047444454062500708488),(74,1720550987704148030),(77,12544200348019135275027),(78,129660319644891343849947155),(80,9445872500154771898583),(86,75566202618122521378521275),(87,968373436022988947),(89,224854020595756),(91,210014908694575),(92,14094924821460748320806),(94,53332152754201),(98,127004801384580),(100,1819664281682575485),(102,6912983127),(103,9187519004480455909527),(105,707149264137011332),(126,210028196741167),(139,188022595969046),(141,27448000561),(145,812115869480158154349009321990),(150,3542202753600629358668),(152,9334881263145949929620),(153,1139537711398125655),(159,896317492863058052),(160,1135011022027194523),(162,544982837468798996),(165,24696946735),(167,9187519006130528698534),(168,1445715960773869616),(173,6510329897),(175,136904768684185),(177,9335174024058354057312),(189,153933305774097),(192,1044962122310992038),(193,3578974621465345032200),(194,732948758531360015135107252228),(196,197369250168894),(208,8121016407),(209,127004935659667),(210,3763397025106856566790),(212,139102516093015),(219,563006585048907817),(220,14611478680524095438889),(221,136904768675993),(222,5839118384),(229,1914085373479559176),(232,217707194990636),(239,202317522141229),(240,3309888),(241,1387137825644060713),(246,98967322140813),(249,8744747577974843482260),(250,202315508604967),(252,13209309965288424849455),(256,222122824040492),(257,105015844151468),(258,139104865656919),(261,846777897163571333),(265,21475221545),(266,1139537711398584407),(274,684626311486185496),(277,1265609361892646937),(279,12819243152),(280,945889561695021247652740915262),(283,75263934134592488791523476),(285,3320765255824324280364),(290,122060220833945),(293,30528992813381748808515604),(299,815235655193903236),(322,3726683702385613021204),(324,8486430124843791220886),(328,626465669888815059372287918226),(332,76169374120719644240347284),(333,563009333962194992),(334,125906229338245),(335,103915996954781),(337,139100905914525),(338,563006582968270886),(339,3121273),(343,140754200363189),(344,1135012122142802076),(349,141304224751712),(350,76472970819351584565772492),(357,6652880441089724580999062288924676),(361,233653603672112),(362,1139534415213011077),(364,9298226492169678004396),(365,8449568153646822473861),(368,216195324652494868),(378,6087641739647932071944),(379,15237506057473787895815),(387,495449291633590320),(394,1121523316176773159),(396,224306412503116),(403,1013431976379195590),(406,1477240606530576454),(409,77380587534781988810170577),(410,8560320698775747829966),(411,1153060606586691772),(417,202317387915335),(421,115460385735012014806450286),(422,5132024103121443089840328007811204),(424,8377581055865370199753447348756550),(425,27716673615),(427,9445746396616225054880),(428,131406673617100),(440,193520556744781),(443,11275468849),(445,1013429776953229457),(446,841883854916015369390571855892),(464,37782916805584029322084372),(466,69521536635570073923379337),(499,633901773269419509667948331221),(500,123160269398222),(501,127005741097110),(502,1878060425154437188),(519,32946770778245046251143196),(521,136904701190294),(522,1153060607123431581),(524,1603340847884836949),(525,77379554476576516559077533),(528,1153060607526084765),(532,77380587521266241387331744),(535,139103053717710),(537,9445872513899338244253),(538,3440688),(547,959366238378950809),(551,12545173129390964776980),(554,1044962118485704857),(559,9335178524913900683425),(566,77379554463065167384281233),(567,227056064118822),(571,3763586205431351590988),(573,1044962122512343215),(576,563005485268844629),(578,13208332681416278089735),(579,1261054628464893974),(580,1603350193599184932),(581,77380587629359780612186300),(583,1139527816062607517),(584,12101528030948404568089),(587,1130533264211607716),(588,76473782489603825087250604),(595,576949881743031782161312530582),(596,163282174902280),(597,131404995559591),(601,2031807),(602,238710573406298120),(608,360326454774513672),(615,68726255525917),(616,1878069770868924493),(617,1711436586065633325),(618,37480722248663321169739820),(621,77380587498748243787415740),(645,1657393389731881008),(646,1878068121400131634),(668,4538250364688819142700),(677,8781695141208057651351),(680,1261055726097432583),(688,117661570228375),(689,16980295765),(690,194066553970710),(691,9335174024054931456024),(692,999917878962077875),(694,37782363340203724858834988),(697,213856219611140),(698,454900949316927529),(699,216055242866692),(700,163279154626568),(701,218254266122244),(702,762601289300864691053749485574),(703,222652312633348),(704,224851335888900),(705,7748447747163028619411),(706,1878069770264682516),(707,563000536660877337),(708,1026920227352682521),(709,3547445),(710,1139547610023633080),(711,3318025),(712,68726389776471),(713,3252501),(714,6641530511650326749316),(715,633901773121827541580049457358),(716,3252503),(717,9298113831801591341097),(718,633901773084934034738583503005),(721,1657393389127729200),(723,3514649),(724,3547417),(725,140754200232089),(726,3318043),(727,3547421),(729,3252517),(731,140754200207513),(733,3252519),(734,1878056573507805204),(735,3350823),(736,9187519006130528878756),(738,972895731307806868),(739,11363649242107593523206),(740,1603340847750209572),(741,3547433),(742,562996688168656916),(743,222105241501740),(744,224854020571180),(745,196820836606022),(746,222657145061452),(748,154484940881940),(749,4612235505416387600413),(750,454892702174224404),(751,3726481016211514793992),(752,31131979875570177766735876),(753,1040435979876663446),(759,3547457),(760,3252549),(761,218259904036963),(762,3318085),(763,1463717709329129476),(764,3318087),(767,1661872247662780441),(768,1044962119492427926),(769,62870046267194771252543621),(770,76473819383094722090934476),(771,3318109),(772,463924094242054166),(773,1121523864994226360),(774,991280),(775,1878056574514536489),(776,2751668244),(777,93089243672388034531328006),(779,563005484462907400),(780,233653469503536),(782,1711436586065633372),(784,105015844151461),(786,3449175),(787,7464233776523039370340580437884969),(788,4058770141607484588068),(789,1771072098453726330897),(790,207266130001999),(791,193520556679197),(792,68915560935102388437680265),(794,11274493972),(795,68726255165481),(800,1333091880732508185),(801,1445724206037114900),(803,1044962122311188649),(804,77380587629359780612186260),(805,77380587534781988810170516),(807,1612345298024325127),(808,3449189),(809,3481957),(810,114852565098896836782407726),(812,208915598884965),(814,68726389456937),(815,3579091732647842619412),(817,963853893275656326),(818,37480722248671019093557292),(819,1121523312151003272),(820,3800421121490753363990),(824,3481969),(825,7969822190145161576581),(826,1139529467276009619),(828,1860053722890649650),(829,991294),(830,117108257235078),(833,12544240880417660805140),(834,9335065929974743187604),(838,202318528946193),(839,14648255077280829849604),(841,1612349146651058246),(842,5192923325111779774727307115593860),(847,194065480204308),(848,99517144924293),(850,812186593374775202268337193009),(853,77380439947315850935247001),(854,463918595878207510),(855,1013398437112283152),(859,15237506057473788264470),(861,12544348967910376710164),(863,1035946126090641542),(867,180333263233032),(877,810733700538114069),(894,1333149062249390116),(899,13209345994085242626116),(902,1697916440059617321),(905,860291444757594268),(928,1540287703718486098),(930,104465954152598),(931,210015110283311),(932,436900843653111828),(933,114860497212369227316109380),(934,1612345298226176079),(935,3416421),(936,4058770140507771895876),(937,51682885181447),(938,1387155418434150425),(939,3383639),(940,8117540287062857785477),(941,3416445),(942,3121505),(943,563009333559541845),(944,1071984270166614182),(945,210014909030462),(946,128106796458149),(947,959353042293014660),(948,21475205161),(949,70126147164368727669645445),(950,9298203974172413362340),(952,3383679),(953,3137917),(954,563009333962178640),(955,1387137825643929625),(957,1612349146651205702),(958,6788964835605902794839),(960,16980279383),(961,3121473),(962,7822122132367738052740),(963,101165136601139),(964,53332421550142),(965,549495785898360912),(966,3121461),(967,124830114099726113311481878),(968,3416405),(969,6247205010708643507847626530037780),(970,3514721),(971,34088417640468),(972,3449173),(973,117108257234972),(974,3088693),(975,1441321209106374676),(976,68726389776422),(977,6936804533563708219540),(978,911230263721344474257608540208),(979,99516071198868),(980,8120967260),(981,3320765255823988736044),(982,968375086901174407),(983,117110136283270),(985,117112149426308),(986,8560118009301034123397),(987,210013633863767),(988,9335025395928627650708),(989,101715093651496),(991,3416373),(992,3579091736498750930966),(993,187470289600532),(994,1031444175731146949),(995,3984951637365872042066),(997,3579082728199984545812),(998,1071984270166769833),(999,2031784),(1000,55528894308372),(1001,3514709),(1002,139104932864153),(1003,88520954478620),(1004,7969822186296535220356),(1005,972895731105456151),(1006,8120680496),(1007,1333157302144147481),(1008,3383655),(1009,544961945942671368),(1010,116010826121366),(1011,1139534415481462938),(1012,1531270607113969684),(1013,77379554463061318557016224),(1014,3023169),(1015,68726389456944),(1016,99143871148965503710101574),(1017,10268893316),(1019,208915598712924),(1020,2621481),(1021,563017030879133758),(1022,136901613223960),(1023,1153058408905760952),(1024,1121512867863625752),(1025,210014909030494),(1026,563017030140674077),(1027,68726255525980),(1028,2621457),(1029,3657725123997295481038840810582460816089563144),(1030,26391030841380),(1031,136904768684213),(1033,3375145),(1034,83023128215684),(1035,1540282755445891091),(1036,115466436739913711719399500),(1037,4501469476429635403846),(1038,3449161),(1039,436900846270709768),(1040,436900846270726152),(1041,83572547723273),(1043,136901345706132),(1044,9298203974172413624516),(1045,139100905971886),(1046,3449129),(1047,12544348966810663755796),(1049,563010432869728304),(1050,53332622753860),(1051,8560320698774942154901),(1052,68725987065948),(1053,563017030140919888),(1054,1878069770600489028),(1055,76170886956420413016080517),(1056,178676679950412),(1057,14021128846213328445476),(1058,101167217803412),(1060,2793801),(1062,107606942218116409841975316),(1063,99516339626118),(1064,137454121795771),(1065,208915598770268),(1066,1139511872942481555),(1067,1121522215793655977),(1068,1139511872942481541),(1069,1139534965237235890),(1071,563009333559525456),(1073,23623114844),(1074,1153058409375523029),(1075,21475344425),(1076,68727664902192),(1077,162730472685576),(1080,208915598884909),(1081,3514697),(1083,1121521663688900758),(1085,4612176960270029504558),(1087,3121493),(1088,153941761531924),(1091,1531305793096949828),(1092,103366442524836),(1093,1153058408905744568),(1094,76170886956420412948971652),(1095,180326417088520),(1097,53332488536072),(1099,68726725288028),(1100,563003285439946777),(1101,12819243176),(1102,175934209933462),(1103,14021128846213328445508),(1104,217709342736460),(1106,1564845),(1110,136901815607429),(1111,828761849185280148),(1112,15975263202941212065817),(1114,436887649513578516),(1117,136901949825174),(1118,9335097462319832473764),(1119,3394583752915957219336),(1120,3481897),(1121,1771072098453726330888),(1122,1585320401457291293),(1124,1677885457),(1126,279249566853939220),(1127,1044962122512515238),(1128,153935184863237),(1131,1121523316177813670),(1132,8560320698775009263749),(1134,8449599696438547423365),(1136,963862685744357416),(1137,137454121820307),(1138,2891817),(1139,117657945956485),(1140,563005485335937092),(1142,1013430327178879174),(1143,118761685827731),(1144,118207634522244),(1145,562997787881611289),(1146,954848893111279751),(1147,12544240884268098887705),(1149,109413756452999),(1150,16040648878),(1151,66497856833789775383339156),(1152,4095641104608263618604),(1153,707149264137109638),(1154,1071984270167023791),(1155,105010273435689),(1157,1139534415213011140),(1160,1121523316177961144),(1161,11807177316236792111124),(1163,1040435979876712623),(1164,68727597662291),(1165,8389599324),(1166,3088727),(1167,544992186069606422),(1169,126458065182804),(1170,1477288985041903641),(1172,1139534415213011092),(1173,1040432680938946695),(1174,1873557925038669862),(1175,1612349146651090982),(1176,12819341486),(1177,1711436586065502237),(1178,8449437547608159715461),(1180,101167217893526),(1181,14094924862145833001054),(1184,1612349146651205670),(1185,9187505472788638302376),(1187,202317388111920),(1188,636369190424472543453699539080),(1189,24763678768),(1190,101167016493119),(1191,180326417072136),(1192,97318457376933),(1193,101167217688724),(1194,25502392412),(1195,136901949825159),(1198,68726255427620),(1200,210015110414398),(1202,125355601207437),(1203,563017030140936221),(1206,1878047778421514260),(1207,1153058408234655928),(1209,224306882363473),(1210,76472970796826987681177772),(1211,1130522268155822230),(1213,3547177),(1214,3088425),(1215,991273),(1216,1945608370707226672),(1217,3023129),(1218,387322213545590788),(1219,193520556793885),(1220,193520556793941),(1221,131403519164581),(1223,991249),(1225,8117540287063797440645),(1227,196819494412358),(1229,12101519022650443505689),(1230,153934379556886),(1231,25502392421),(1232,1878069770869022805),(1233,14429642884),(1234,210014908588079),(1235,103366241058964),(1237,66522131382280),(1240,25636356155),(1241,1603340847750348851),(1242,66522131382292),(1244,2621499),(1245,1477234009393643528),(1247,108312969494662),(1248,66525822746632),(1250,210014103388219),(1251,104465550336023),(1253,153941761663001),(1256,886432171481282684980134993958),(1257,8412688192243149996164),(1258,1026939476591943827),(1260,222657614962764),(1261,217709812637772),(1262,1121517267924459668),(1264,1884271),(1265,8523395679932774531204),(1266,210015110414430),(1267,7859141737249454276765),(1268,16040730798),(1269,999917878962176071),(1270,130307430326404),(1272,12544240884268098854917),(1273,8120967262),(1276,1139547610023657656),(1277,24093106277),(1282,7969822200040766210183),(1283,84122774151305),(1284,7969961822626411495577),(1286,69521204589670402033369222),(1287,1035946675980648595),(1288,196819494387791),(1290,495449291499372592),(1291,3726679202636424151060),(1292,65289927187891973176492167),(1293,1049447026616762533),(1294,7969822190145161560199),(1295,68915560935102388437680260),(1296,9187550532977523703905),(1297,3375225),(1298,1121526065091354820),(1299,972895731307823254),(1300,1121523316177813639),(1301,1121527164602982497),(1302,1153058409308528824),(1303,210013029818447),(1304,1842020078028251140),(1305,846779399948766841137961050116),(1307,463918593596399633),(1311,8449437547608159789189),(1312,972895731307823239),(1313,9187505487632045244551),(1314,1531279404817883156),(1315,1603340847884836900),(1316,8389402701),(1318,1126026915805282482),(1319,990910679573217413),(1320,1387155418031472669),(1321,12544222866020157857817),(1327,972895731106570390),(1328,1121518367436087446),(1329,972894631594926228),(1330,1153058409308528856),(1331,999917878962176135),(1333,1121518367436087431),(1334,9335025395928627650713),(1335,1139528917520195737),(1336,16913375373),(1341,24696963089),(1342,202317522141225),(1344,495449291633590334),(1345,9187469458837173674137),(1346,999919528296767638),(1349,1153058408100200601),(1350,126457663250599),(1352,1040432680939102358),(1353,7859141737249454194841),(1354,7969880750134456926341),(1355,7969961814927749488775),(1356,123160269275341),(1357,103366241099924),(1359,16040706225),(1360,1837528577726980174),(1361,1153058409375604949),(1362,71335183677961894102401192),(1363,108209708004949294739423238),(1364,127008962560169),(1365,1121513417351659677),(1368,1013431976379072665),(1369,3473456),(1370,1531279404348096532),(1371,6789203551126372425748),(1372,1603336999258464292),(1373,544982286102372374),(1374,70124486754712069675851909),(1375,1564793),(1376,950360688592978068),(1378,210021687181415),(1380,1837521980522930254),(1381,136904768684201),(1382,1139547610493493461),(1385,140754200363177),(1386,197370525311070),(1387,11363649242107861958661),(1388,140754200232117),(1390,1540278906014343187),(1391,1540287703248216083),(1392,1612349146651181143),(1397,1540287703248683030),(1399,14362091615),(1401,911161349673182041492402323532),(1402,9298280532616427274393),(1403,999917878961823879),(1405,3505273228957730586668),(1406,25568985136),(1407,136904567357609),(1408,977398225181523992),(1410,1121515609998917656),(1411,8781695141205238923414),(1412,8412679160296561352741),(1415,2140029502325107515398),(1416,1139547610023649464),(1417,495449291633442864),(1418,202317522280496),(1420,122060287959187),(1421,1153060608667254963),(1422,7822122094977765023765),(1423,99517547618454),(1424,103915929854108),(1425,125906699329705),(1426,1783478785128718412),(1429,10920927384338698674184),(1430,7969822190145161552008),(1431,210015110357054),(1432,10330559516384411435016),(1434,1387164214124421140),(1435,65289853400915678338285701),(1436,1477237308465479748),(1437,963883583310864535),(1441,31131795439656287464644612),(1443,1711436585126027349),(1444,1333091880732491801),(1446,25502392428),(1447,7859159753297432559769),(1448,6913007703),(1449,563005484933226578),(1451,1878047778421514265),(1452,180877045538864),(1453,4021845121114304888878),(1454,37783433354955438108090450),(1455,68726389776454),(1458,563017030409109552),(1459,881501563282706316697627066372),(1461,28715198300638821946015748),(1462,188023401308247),(1466,25636487227),(1467,104465954127911),(1469,202317387923497),(1470,1837662170403053662),(1471,208915598770235),(1473,210015110357086),(1474,84122774159492),(1475,1697925787183595597),(1476,27112497196),(1477,14094924821460748386366),(1478,65289263105105319632732293),(1479,11363433065476853497862),(1480,1612356293946564646),(1482,1612345298024652847),(1483,65289853400911829846261893),(1484,202316515500080),(1485,1720443783441145927),(1486,14094852772111974023247),(1487,1531279404482338836),(1488,1376377),(1489,27114602540),(1494,66523205148692),(1496,1387164214124453908),(1498,139100368904345),(1501,1044962122311188615),(1504,1387137825308483604),(1506,210013029646383),(1508,1842004136720449577),(1509,1783494178157273166),(1513,202317052379177),(1515,108209708004949294739423255),(1517,8264952076524132671509),(1519,810733705034899477),(1520,8412526029114077519893),(1521,88520953921552),(1526,6678405983748827086872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695588,get4 s2695588 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695588 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ada384c43713d5 0x1dc42708b2f0102 0x1c564a58b148e23 0x18c11181cb1565) (w 0x1a0e06386828e87 0x1d2e16484cb0e95 0x1efc3a785c915ad 0x88c461417f82fe)) (q (w 0x1dbe21383b08b93 0x2d923bcc8fd0961 0x194420c477f8a66 0x54c34a47b18d2e) (w 0x192c19980f308e2 0xe642a64695884a 0x1a561e786948f7b 0x15123e4c3f70a91))) (q (q (w 0xf642d547f58996 0x204618284828b57 0x1eaa3a5c4090e95 0x82427748259422) (w 0xeb2104c4b1095a 0x18c598483187a2 0x7ae0f588fe908f 0x212e3a7875b113d)) (q (w 0xf743b7485d859a 0x21862248a668edf 0x1f1a436c5030779 0x1f1e2a285030a02) (w 0x1efc52880cb0fd1 0x2e540fc47e98f22 0x1e0c3fc41f988ea 0x298c3b283ac8f07)))) (q (q (q (w 0xf6c324864a8ecb 0x7062bc81c08c97 0x7022bcc40308b5 0x1fe20e0c22300c6) (w 0xb43ac486f8bce 0x21d611187148eb3 0x39c00f89490eb1 0x10f41b387c090f3)) (q (w 0x196628286588f83 0x194c2c58699048e 0x91e2628a470cae 0x20c2329c38b1061) (w 0x195e1c5802d0052 0xf12125c4750495 0xf2a418c4ad06c2 0x47243ec35d06c2))) (q (q (w 0x2a8201cc0530072 0x55a2dfcaa70b7e 0x582053c09f014e 0xb5a0a0c1590282) (w 0x5e41254157864a 0x9dc0e1807282b3 0x22940048083011a 0xa44590816b03ce)) (q (w 0x1fac29f8153055a 0x10942ac855f1636 0xc6c16a89ed0d0a 0x242c15e833b0662) (w 0x2a12039c38b0792 0x11e42e0416b8892 0x92e20f83aa8387 0x4d2148c0e30edd))))) (q (q (q (q (w 0xeaa156c28307be 0x2a15ec38f01ba 0x2e32014c0290146 0x28e52783ad08c6) (w 0x1eca16bc2c70ae9 0x287409d83ab0042 0xc960b284270522 0x2c05487651525)) (q (w 0xeac2318135143a 0x286c23183b08153 0x2c4578a93143a 0x2a60548519071e) (w 0x2a443c8ac10145 0x84c4ec85ce8147 0xeb608183c88153 0x116220fc43f1071))) (q (q (w 0xd541e545598aca 0x112c1ab8469024a 0xc74215807c8abf 0x20e107808280fb) (w 0x1944241850716b9 0xc76299861d0d2e 0x140c3d582c90735 0x1e443b88763138a)) (q (w 0x87c10b863b0c72 0x11043c48a1508b6 0xe6e1b984e11502 0xf0c30088fd160d) (w 0x3dc17384c08857 0xe2c1e88a61078a 0x15643ed88208acb 0x18c1b98565086e)))) (q (q (q (w 0x3ca2b2c3d10716 0x36c2ca40f3800a 0xb54039864b0d2a 0x1ce58883d50ad6) (w 0x21a22e0c227146d 0x1a56111861d8a66 0x291a3b7c87f11ed 0x776264894703ba)) (q (w 0x1f8432888110ef5 0x1e2623a86910d2e 0x13da3d9c0590625 0x86c27f47db86e6) (w 0x1a7e34f845a8437 0x15ea041c3630105 0x1fc23f5c05900a6 0x1dc45c545f18be2))) (q (q (w 0xf32408c4e10fc2 0x127a135c51904d6 0xdfc28383c505ce 0x20e618d8a98878b) (w 0xc34189803705f1 0x21e617f83c885f3 0x220e120810b04e5 0xf1c17384371041)) (q (w 0xfb433643c78792 0xfb641c82e48793 0x2056535881514c1 0x2772079c00901e5) (w 0xe2c1e88a4f102a 0x224610684ee910b 0xf2627083c909f1 0x59400380df00f9)))))) (q (q (q (q (q (w 0xb34262884c80fb 0x1b5206fc74f0f22 0x80a27cc70b0516 0x71c0f3c28f03ce) (w 0x12ec55e88268407 0x21360c581ad04f2 0x48e1c383890245 0x162c438850503c5)) (q (w 0x78e340875b0d16 0x1c3c36580bf0dbd 0xee42838bd68e1f 0x22563f08757077e) (w 0xc5e20b83170821 0x96c1338891095d 0x160a208c239015a 0x105e11c825b04d2))) (q (q (w 0x6bc482820d04ed 0xd7414784108b07 0x8e423c84b104ee 0x2941c9838f0a22) (w 0x99c12d44118156 0x1db2133c239051e 0x2b43a282a104a2 0xe3c28881d508f2)) (q (w 0x12ba055c0ab0726 0x29405582670822 0x11e40c040a588f2 0x9543b640ab83ae) (w 0x2ac20b809f0e8a 0x1fc29f8293052e 0x11e40ea80a50a36 0x37441b407f8472)))) (q (q (q (w 0x64424981f104be 0x8e423c81af03b2 0x224413b40a580fe 0x12c41ae8239013e) (w 0x2ae23c80a5095e 0x64424981f104bd 0x160c0858300815b 0xd7405580ad03b2)) (q (w 0x1fc05284b1095e 0x1fe11c84790012 0x2960c988371269 0x29409f80c50961) (w 0x29603f823908f2 0x12c17e858309dd 0x6c425884af0157 0x1fc00584790472))) (q (q (w 0x160c415825e818b 0x3140c988e7106e 0x29413d823908f2 0x137415081d8814b) (w 0x20dc16e80ad04be 0x2c0c984950926 0x11e425789050362 0x2b2062c07f0472)) (q (w 0x8e423c8191106e 0x11e40d88778815b 0x64603f800b018a 0x125424982dd09b9) (w 0x29423c81910326 0x158425840a5815a 0x2940d784ed0b06 0x296062823908f2))))) (q (q (q (q (w 0x2c0c988d90015 0x11e425781b1018b 0x2a0c8c0a500fe 0x2ac25841f18326) (w 0x8e423c80c50362 0x2960c880a500fe 0x2ae23c807f0189 0x1372062c2ff1775)) (q (w 0xb7412f84930542 0x11e4005802b137e 0xac0f884948057 0x12c40d780ad03b2) (w 0x314055807f0472 0x1372015c479014a 0xc841c8851b0aa6 0x124c41b82dd04be))) (q (q (w 0x2b40058193092a 0x314055807f0472 0x29401582fb08f2 0x1fe1c8885a8057) (w 0x1b545f6840d0a89 0x2ae441800a814b 0x1baa056c0030de1 0x8ac08f41918446)) (q (w 0x150418f84ee8327 0xac25c8ba083e3 0xae01584b70df2 0x24aa115c86b0e01) (w 0x4344954251820a 0x97e128800a84ab 0x1b2a0c9c0630325 0x1c02133c6c9002a)))) (q (q (q (w 0x2892149c6ff002a 0x223a14bc33f0676 0x896411822516b2 0x1b14112898b0119) (w 0x17bc04a422589be 0x151c33f87710d16 0x256340875b0a66 0x1752150c23f0c41)) (q (w 0xca419642fd86a6 0x1a043ad800d10a6 0xca628f868910e6 0x2bec1dc838705f9) (w 0xe7a17ec7570b9e 0x15ac324432d8f86 0xcfe2b5848a8677 0x192a1aec39110c1))) (q (q (w 0xe4c1d644118ad6 0xf9e20e83e6875b 0x157a20bc2fb1061 0x11e40a7441d87ae) (w 0x122e17487c0829f 0x502110c2210c55 0x14320a0ca7103e6 0x14cc32a41f388ee)) (q (w 0x125600a871a88ef 0x14fe21682a902c1 0xdee236837b08e1 0x6a438e441b8836) (w 0x10b420d446d802a 0x1fac0e8454582ce 0xde4225846a8aa7 0x157e1a48b9a86f3))))))) (q (q (q (q (q (q (w 0x27922b0c32b0fe9 0x8b21a2c347068a 0x12920ebc1d503ae 0xc3a0fdc1fb03fe) (w 0x254a0abc31102ae 0x142445841ff821e 0x5e434182850c3e 0x66c1704285818e)) (q (w 0x18861808208868f 0x8e407280d5027d 0x192611c82728c57 0x192e1b988e508b5) (w 0x10e418c89730af1 0x2dfa21ccb7d087a 0x26ea21ec2b515fa 0x1b1c0e142e985d2))) (q (q (w 0x2d240cd817111ae 0x18c40e882d037e 0x10d611184350af3 0x19ba32ac7b10f8d) (w 0x28ac26f8a7d0af2 0xdc22bcc22306e6 0x267a268c4d10c76 0x149434086838eb6)) (q (w 0x1d3c3ad88428d8f 0x1de655f82748edb 0x1ec628f891d15d5 0x1c8210dc4cd0435) (w 0x6a424a47c18802 0xebe17283ae892b 0x200a3e1c8790015 0x35c00545d38ba6)))) (q (q (q (w 0x111e11c84468feb 0x1d9a12bc257143d 0x14cc3fd476781da 0x26e04d85e08ff7) (w 0x2c72153c2a71699 0x9d22f0c6ed0db6 0x1c72020c041007e 0x2a36dc7270006)) (q (w 0x7fa15ec2bd0eb2 0x101c36e4803871e 0x11b4393482387fe 0x125624a872488db) (w 0x11e40e182d90925 0x1e3412742d9896e 0x65416c48318a8e 0x5460a882c485b3))) (q (q (w 0x197a421c8490745 0x84c05487ab06ce 0x2f041b889890eaa 0x16a43df85ed0c8a) (w 0x31c08f85a10b4e 0xf7c36140a980c6 0x197e2bc870086cf 0x20fc16f833d1449)) (q (w 0xcf625b84790ed6 0x15f612480b50af9 0x11e4471833d0015 0x21262bc870a867b) (w 0x214e228856f14c9 0x15bc516436786ce 0xd9c1f1828310b7 0x104a1b3c85308a2))))) (q (q (q (q (w 0x7c447140cf819e 0xb640ea81d308f2 0x23f451444138056 0xb640e984130016) (w 0x33c1b3811107c6 0x11e451084510056 0x2a9216cc853096e 0xc6c277436789ba)) (q (w 0x2c1208583111a 0xb641e880c51346 0x214c25b84791442 0xddc30e884885b3) (w 0x83c173808d044a 0xf642778209153e 0xcd414b88531442 0x11e425b84510636))) (q (q (w 0x63c00f8a250986 0x63e16c82dd0386 0x896002831b0c41 0xb640c78479096e) (w 0x11e40418a20831f 0xd640468005096e 0x114425b84791442 0x19b41bb8b148107)) (q (w 0x20c37d86ef107a 0x124c33384dd03d2 0xb1c4df8021004e 0x137c0c78829107e) (w 0x1c25b84791442 0x33a0c7c2d9000a 0x6b457f8aa90856 0x7a625b84790502)))) (q (q (q (w 0x13ea14bc4ab0855 0xb0c2f5867106e6 0xf041bb85e30566 0x8b416cca4d0106) (w 0x124c45e84c30a9e 0x137c4df8021004e 0xf8c0628a2d1442 0xd3400384511222)) (q (w 0x12dc0c781e90056 0x254416c435988f2 0x13642a781ed003e 0xd6451281c30986) (w 0xc6c1b0834d04d6 0xa5c2588209035e 0x11444888a2d07c6 0x12dc23c8a2109be))) (q (q (w 0x9ae01581e9031e 0x20c1bb837302a1 0x7b400f89510107 0x137c51281c30986) (w 0x7a4015834d1442 0xa5e23c84b7031e 0x22f4261822d0105 0x26fc01080270926)) (q (w 0xf341a68393052e 0x6bc134831b06c2 0x288426f84b10412 0x9ac01581e9031e) (w 0x8625b8479018a 0x130c1b9819102a1 0x8447e81d3154a 0x12dc23c8a2109be)))))) (q (q (q (q (q (w 0x99a010c02b03d2 0x7a401082930af2 0x9a443e4021831e 0x20e2b186ee804f) (w 0x12dc010815f07b2 0x7a432f4021831e 0x238c3b5800a82a3 0x74c552854f0aaa)) (q (w 0x3141c5841709de 0xac0f483d110ca 0x1b2a0c8c479096e 0xac0c7821502a2) (w 0x2884010802f0322 0x860c784b708f2 0x26fc12083931499 0x54625b8479018a))) (q (q (w 0x20a40f782250329 0x12dc23c8a250386 0x31c2998830831f 0x130c34a86fa8323) (w 0x64437f4225944a 0x6ec37d82250d8a 0x195c0b884c30dda 0xac51281ef032a)) (q (w 0x2820c8c4b70386 0x1ae2050c56b07aa 0xcd4063808d00be 0x83c05086cd0e32) (w 0x21440ec847b120a 0x135c190853d0722 0x7b437681bb08f2 0x7bc0ca801f0cae)))) (q (q (q (w 0x12dc0e1802b144a 0x17e0c882fb05ce 0x1c6435c80c70441 0x6461ea87030d9a) (w 0x2340c880271221 0x254410489e906c6 0x17c25884ad035e 0x7bc0ca8657003e)) (q (w 0x28940e1817103da 0x6ec01586ed08f2 0x74c1b3401f896e 0xbec190807f11fa) (w 0x2444132826911ae 0x9e01584b708f2 0x12c411180c7068d 0xf0c38186cd0e32))) (q (q (w 0x9c2a5405f87aa 0xb7c16e805f1222 0xac37684791346 0x9e00f84b70376) (w 0x17e03f816b0add 0x113203fc2dd0641 0x2a940ea85410ad6 0x278c1c983390a36)) (q (w 0x1f1403f800b05c6 0x2994488826300be 0x9c00f802b018a 0x12dc25682fb095e) (w 0x12a4320405f88f2 0x1c0c366822300c6 0x66c173805f07aa 0x6ec23c84af095a))))) (q (q (q (q (w 0x17e00f82c7096e 0x1fe063896d0bf9 0xc3c17383470961 0x88c063806300fe) (w 0xf4438186cd0e32 0x1fe25b847907aa 0x5440e988fd12ed 0x12dc23c8493154a)) (q (w 0x74c47e408d8056 0x1bcc2b583670412 0x299443e808d0672 0xb1c013805f00fe) (w 0x12dc23c81bb003e 0x7e010802b0dda 0x146c1ca80071119 0x98c18f8027867a))) (q (q (w 0x53c27781f11452 0xd9c0e981d511fa 0x12dc48884790ad6 0x15ba02fca650056) (w 0x17a03fc723042a 0xcf4446405f8672 0x13bc0f88a290636 0xb40e981d511fa)) (q (w 0x15ac02f8493154a 0x57c532847900fe 0x151a016c02b096e 0x924261805f8a0a) (w 0x5c42c5869b0926 0xe7c196861f0fa6 0x63a046c0c70702 0x15ac39140c58056)))) (q (q (q (w 0x234377414f842a 0x1504013408d8d86 0xc6c18f836703aa 0x12b40d882630602) (w 0x53c062802d095e 0x11e40af8a651222 0x232013c02b096e 0x1bb41ed818f058e)) (q (w 0x1bcc23c84b70056 0x8400f86fb004e 0x8ac18a830e805b 0x18c5ab85c30bfa) (w 0x17a43fc408d8e02 0x1c0421a86ca818b 0x216a016c01f005a 0x9c016828307c2))) (q (q (w 0x1c8a016c021003e 0xf8401786ef002a 0x1c5c163808c829f 0x23417a81c2811b) (w 0xf6c38b80c700c6 0x1c0436587230446 0x9c016814f042a 0xac37684b7003e)) (q (w 0x33a00fc1e90042 0x9d428b86470786 0x2b2c0d6828104de 0x31c46640218976) (w 0x84436186ef01ee 0x268c42687b50dda 0x2b2c0d681bb07a2 0x191c28b8a910566)))))))) (q (q (q (q (q (q (q (w 0x12ec010820d11fa 0x1c5403f40278502 0xe9c0f28498805b 0x15bc016813104b2) (w 0x1dfa016c21107c6 0x1bec10880210566 0x1bd425d8ad30ad6 0xa040f3802d00ff)) (q (w 0x137c1598acb15a6 0x145c28788910636 0x8410688fd0c8e 0x9e01384bb003e) (w 0x7640cc828f0f45 0xfc005809f114a 0x9c3da81c9039e 0x191c28b8a91035a))) (q (q (w 0x7c010820d11fa 0x180a013c2810976 0x73c005822f004a 0x68c0938129020a) (w 0x145c548802708aa 0x23f44f483630c8e 0x6b4140820d1122 0x9e01084bb1596)) (q (w 0x73c012808b045d 0x68c0938129027e 0x2332012c1ad08aa 0x15bc10a86cb0e1e) (w 0x84401082b300fe 0x21405384bb15a6 0x2a6c0cc8667010e 0x43c11788a5013e)))) (q (q (q (w 0x840f380f711ce 0xc041aa835f004a 0x2b2c010804b0786 0x1bba016c4bb0502) (w 0xebc01fc6f512ba 0x23c42a81550df6 0x15ba00dc2810036 0x6c233816d10aa)) (q (w 0x27c452819904b6 0x724038800b02e2 0xa04012802d0f6a 0x14540108ad3035a) (w 0xc041af83550636 0x12c25d8acb0786 0x1f342578b070ec2 0x7c14081ad004e))) (q (q (w 0x21fc3e3401b8976 0x5fc2fe894e8043 0x9602c82d10186 0x179a013c9d903c1) (w 0x1f2c1fe802716ae 0x15fa016c2cd06e6 0x1e440f08ab5070a 0x18ec02980590bde)) (q (w 0xb422c881f0c8a 0x2202016c2cd06e6 0x15442e340718b52 0x21631b86ec80ff) (w 0x1a6c21e84d30ad9 0x1f4c111814b173a 0x2d4c311866d0d46 0x21e06f8b9f0a66))))) (q (q (q (q (w 0x4ec09c81071205 0xe2c3fa89d28117 0x2a540738652811b 0xf7c00f8879011a) (w 0x3a4051408d8716 0x9f456c85310d86 0x281c09d408f8036 0x171a051c283055a)) (q (w 0x28c058867d0062 0x1a340a586b302d2 0x1a7434c858b0ce2 0x1bb431b86c5133e) (w 0x23e262801b011e 0x162c32889b30491 0x267c166869d0d2e 0x185c35940a3898a))) (q (q (w 0x4ec3f9804f00d6 0x32c36c8165046e 0x1b1414180a30162 0x23c377801b0c6e) (w 0x209c0b8895c809f 0x97a035c6ed0dde 0x8e4051c0e501aa 0x19441d08482814f)) (q (w 0x2945f68697081a 0x1b2c16685331486 0x2c42628543014e 0x131404386c4814b) (w 0x2c405280a30702 0x1bb43fe823900d6 0x1bbc00d801f009e 0x1e0c4aa404f811e)))) (q (q (q (w 0x7c02786f480d7 0x2c40b88826809f 0xb343a780df0912 0x1eac0ba895c810f) (w 0x19b40a581bd087a 0x2d4c20483f7010e 0xe0426286c50446 0x1b3c36586c5010a)) (q (w 0xf6c1f083d50dde 0x13e00d801f009e 0x1baa02fc05f0491 0x31c30840858c6e) (w 0x21437a40878e36 0x222042c01b003e 0x17a441686fd02ce 0xa7c48b82b310ce))) (q (q (w 0x96c318817112ca 0x22613e8239104e 0xacc05882231199 0x24ac07b884f12ae) (w 0x8e43758089109e 0x7c04286ed04fa 0x21602781110036 0x86206802111ed)) (q (w 0xac44a14089898a 0x200a047c957114a 0x28e41387650cae 0x5c4137819b1019) (w 0x9f42a188270532 0x1842052c2230472 0x13c04280a50162 0x8601086fe814b)))))) (q (q (q (q (q (w 0x23c3d780a30015 0x841ed89d50a62 0x29438286d9098a 0x150c00d801f04fa) (w 0x86042804f0222 0x1b8a051c21700fd 0x2fc30840a58c6e 0x6c00f86eb014a)) (q (w 0x843768085009e 0x1ad42f588088043 0xf5459585451182 0x178438b822300c6) (w 0x1bb42b585dd018e 0x1bb404387d5042a 0x2160b3837a809f 0x2d5c2d0817b0d66))) (q (q (w 0x31c1ea80a1059a 0x1b6437f8293085a 0x1bb42b5804f0e0a 0x1bf430785c2809f) (w 0x5e4166842d010a 0x1bbc36083d50142 0x13c13386c50d9e 0x1f5400d801f0dda)) (q (w 0x13e01086fb0ad6 0x167436e80150dbd 0x7c027827d1622 0x8437d856b0036) (w 0x3d404f8876809f 0x8e40a488ad04b6 0x287a042c7d504fa 0x20ac49c88e70f0a)))) (q (q (q (w 0x9f411c8b11010a 0x18d2042c1490faa 0x1f42043c1490bc2 0x1b1436786ef17be) (w 0x2143768149010e 0x1f5400d801f009e 0x1ca027c0210df6 0x15ac1ed8ad90faa)) (q (w 0x88c2e18b48810b 0x1c943658b090b7a 0x2c437680850e02 0xf6c208807715b2) (w 0x1bec3ea856b009e 0x8600d801f0042 0x232027c9a30f85 0x293c02740858212))) (q (q (w 0x129a043c4310cea 0x2364d1804f0482 0x27e31b80bd0e49 0x27e04f80bd0e55) (w 0x27c10a87430e49 0x7c13e82830dda 0x18dc10a86d4813f 0x7c04f86cf0d96)) (q (w 0x27e13e86ed0506 0x17f2052c2e90595 0x176408a40bd8d06 0x29407c8235016a) (w 0x13140128373017a 0x10e2052c80707e6 0x19145bf84ff0166 0x16942d4875b0ce2))))) (q (q (q (q (w 0x122c45040b38b42 0x2f605a81130fd6 0x17bc2c580a30589 0x46451884390c8a) (w 0x2ec2012c4c5004a 0x942d080b30f7e 0x29241f980a5017a 0x14438584c5100e)) (q (w 0x1c14362870106e6 0xa0c00d801f013e 0x2772012c27d0dda 0xb5c32940518862) (w 0x15d204fc0b10dde 0x27c051c223059a 0x9f437680250446 0xa0c362801f0d9e))) (q (q (w 0x1b1436787d10036 0x1bb4141801b003e 0x1774376409f84fa 0x1c6a052c09f04fa) (w 0x1bb400f80a50152 0x1bfa052c09f04fa 0x7c0528705005a 0x27c13e86ed0036)) (q (w 0x2963a1871a805b 0xb406386ff018e 0x9f4376801b003e 0x1f4437a402d813e) (w 0x2ce13e801f0dda 0x2cc05f87430dc5 0x27c13e86ed003e 0xe2c1e880868167)))) (q (q (q (w 0x6c05986ea810f 0xb6012802d010e 0x13c06d84cf0db1 0xe2c1e889dd149e) (w 0x21c1f78896810f 0x1c2c44c84c50dfe 0x10dc3a440878e0a 0x2ce4ee88850162)) (q (w 0x27c0168565010d 0x6c13e86ed004a 0x1c2426040bd803e 0x18c1e380f70ab2) (w 0x36e2cd871a819f 0x36c44c82850e71 0x7c04380bd01b7 0x9413e86ed0036))) (q (q (w 0x33a012c02d013e 0x25ba016c38b06e6 0x6c37540878ade 0xeb40118882813f) (w 0x2c0d887e48047 0xfa452740bd809e 0x182c5308a5f011a 0x29c4a9408d8716)) (q (w 0x2f8a053c6c30212 0xb340c187e900c2 0x1bd4111886f02f2 0x8c37780bd0ce6) (w 0x27c1ec8109010a 0x7c01280a70dda 0xa8c3d240238d86 0x1b7431f81af0cee))))))) (q (q (q (q (q (q (w 0x36c28887e50b96 0x33c59585df0396 0x88c1b980630dda 0x1bb2030c08d0b12) (w 0xb438d40858b12 0x14640c9402d80c2 0x16241b98be1019e 0xdfc55a40618222)) (q (w 0x14c43c884a70162 0x1bb42fe823912a6 0x1841b982851336 0x940118021005a) (w 0x1bb2016c09f003e 0x7c030c5890152 0xf440528023013e 0x8c04f801f005a))) (q (q (w 0x3dc0bc81c0805b 0xf441c580ce811b 0x1bb41b9808d0e36 0x7c01680230b12) (w 0x7c0118061013e 0x1dc3774023813e 0x1dc378402d802a 0x18dc37d40618dde)) (q (w 0x7c00d802300c2 0x1bd2030c01f0dea 0x18600f80610146 0x238422c875d133d) (w 0x184375408d86e6 0x23438540618036 0x236380870500ee 0xa4c37f84810e15)))) (q (q (q (w 0x23638288e1011a 0x3bc06e808f0015 0x7fa047c239143e 0x23c003800501e2) (w 0xaf2002c07715ea 0x2d3c2db8af50aae 0x1b2c5808251088e 0x1411c851d0b12)) (q (w 0x5c401f4005811a 0x95c37d80e5104e 0x1bc411c8251005a 0x1e042b74007800a) (w 0x1bc400383e315b2 0x8c03086ed000a 0x8400d801f004a 0x1e262876c800b))) (q (q (w 0x1600280210de5 0x6e1c583d10751 0x19e4126847f0741 0x152434e86910b16) (w 0x217200fc40d0196 0xccc2384021898a 0x10440958023884a 0xe34125402587c2)) (q (w 0x3c43ac8ac0805b 0x59c20d403f9326 0x1de262831c80c3 0x1da046c4e51501) (w 0x1c31d4077859a 0x27e14386ec811f 0x2e0c051c773133d 0x212c3de8248814b))))) (q (q (q (q (w 0x1dea053c7bf0eb6 0x10242b689010686 0x13142a68b7f168e 0x1d6c32c80a68153) (w 0x15ac29540a7898a 0x13240be8628817b 0x1aec37d40cf843e 0x1f141d440db802a)) (q (w 0x131426587f081bf 0x10bc3e2801a81cf 0x3d610586ec81df 0x1bb207cc2ed1129) (w 0x22ec37640e181c2 0x43e11c86ec820b 0x281208cc23d0dd9 0x2b745b541278506))) (q (q (w 0x13f2094c329077e 0x15f2095c4e7134a 0x14cc4388233133e 0x2743bb813c8263) (w 0x110c1da8235016a 0x173c347857b0b5a 0xc24095813103a2 0x14c29988710252)) (q (w 0x1d6c345858b0d12 0x19c43b887570d02 0x149433f83530d0e 0x4a605f879e813b) (w 0x4f62b0836f0625 0x48c0f980990779 0xc24185857b03f6 0x4ac0dc8b870a16)))) (q (q (q (w 0x14cc27389a5016e 0x1dc43f087570d02 0x1a24439867f06a6 0x15428f86870ce2) (w 0x1a043ad847700b6 0x2de28f867f06a6 0x14345bd84c50be5 0x173c0e8857f0132)) (q (w 0x1d1c1dd83090436 0xe1c22183b9019a 0x1d5c3408533016e 0x1a1c338867f0ee2) (w 0x15602d80550a3e 0x1bb202dc1870dd9 0x974376409984b2 0x48e3a286ec816f))) (q (q (w 0x1bb2095c25b0dd9 0x3a4376414f84fa 0x54613086ec81d3 0x1bb2075c0eb0dd9) (w 0x35437640d981b2 0x37606e86ec81ab 0x1bb2072c0e50dd9 0x3c4376415584a6)) (q (w 0x57e0c586ec81e3 0x1bb20b6c2790dd9 0x634376417584f6 0x60e121819482ff) (w 0x1bb20c3c2a90dd9 0x2164376418b9112 0x63e41386ec831b 0x1bb20c8c2af0dd9)))))) (q (q (q (q (q (w 0x20ac3764193915e 0x6664a986ec832b 0x1bb20d1c9390dd9 0x1a8437641af926a) (w 0x6e64d386ec8363 0x1bb20e0c7af0dd9 0x255c37641c393ce 0x2be05786ec8397)) (q (w 0x1bb20e9ca3f0dd9 0x2aac37641d5908a 0x7a621086ec83cb 0x1bb20f6c4150dd9) (w 0xa7437641ef963e 0x7ce5da86ec83e3 0x2f7a0fdc24317b5 0x2fb437641ff8486))) (q (q (w 0x82e1f586ec8413 0x1bb2106cb230dd9 0x2154376420f891e 0x86e1218712842b) (w 0x1bb2099c2430265 0x90c2ca422195b2 0x1ce1218072844b 0x3ca115c84f0dd9)) (q (w 0xb6c37640f38486 0xae01586ec845b 0x1bb20a0c2430281 0x192437642358a7e) (w 0x8e631586ec846f 0x1bb211ec4470dd9 0x1e9c3764243901e 0xfe01f86ec8497)))) (q (q (q (w 0x93638f80050e39 0x6ca128c5ef004d 0x4e41398049038a 0x94e0d48780838b) (w 0x93612680150e4d 0x2a212bc6430ff1 0x5f428282490f1a 0x29c336865b048e)) (q (w 0x45401a84848153 0x171c0e8864f0b76 0x151c34e858b0eaa 0x131416282170152) (w 0x91c0be8475018e 0x29c32d85a10bce 0xf3c1c580de814f 0x37e1ee83248153))) (q (q (w 0x48a08ac17d048d 0x1d6c02f417d82ea 0x5437d405f8f7e 0x297c0b587c4802b) (w 0x91e1c583cf1216 0x2da12cc02b0109 0x4962b483cb024a 0x113a12dc1090495)) (q (w 0x95a12ec7bf0f22 0x271429c42578162 0xda41b787710ec6 0x1d443268217043e) (w 0x11d416684190792 0x28c597425f89c2 0x13141ff86548147 0x98e200839a84c3))))) (q (q (q (q (w 0xafc10987690475 0x12e025804c8477 0x1cea026c66509fd 0x6745c742658056) (w 0x1a74252858b033e 0x14cc2c285490cb6 0xdc2c0419d89c2 0x67e1b98a80806f)) (q (w 0x5ea01ec03d161d 0xadc5e2417b818e 0x1d4075816084cf 0x23b41ae830280eb) (w 0x7d45c840eb87aa 0xb241b6830c82c3 0xd601a831083eb 0x29ea03dc07b0029))) (q (q (w 0xc7c07542699306 0x23cc00a40eb800a 0x9e65ca882484d7 0x13842818ac50789) (w 0xcdc302427b873a 0x9f621284db0ab6 0x3a43ac87f30495 0x2b544cb424b847a)) (q (w 0x80e101826e850b 0xd14274844506a1 0x2e2143c7710eae 0x2e627087e10ee2) (w 0x1f22106c20d0dd5 0x3c01b428f8a6a 0x1ba201bc313061a 0x19da149c8230f82)))) (q (q (q (w 0x88c53e830704a2 0x88c1b9830684a3 0xb4c2d2429789c2 0x22d4170811f093a) (w 0x19da14cc22300c6 0x198c082429d92f6 0x5fc375429f8396 0x35408c80b682ff)) (q (w 0x7be08481ee8553 0x1baa156c8570dd5 0x40c507406980d2 0x37a081c3d9000a) (w 0x73437540df81c6 0xb1415a8bc8839b 0x2cba157c213057e 0x1dc45bf887104f2))) (q (q (w 0x19b4335875b0fc2 0x1dd427b840307e6 0xdcc29984c508ea 0x14393427989c2) (w 0x6540d382028563 0x43c0d880f5003a 0x173207ac15f02da 0xacc05c41b18702)) (q (w 0x48c33f82038336 0x43429186f7046e 0x83c005808304aa 0x43c37d8215031a) (w 0x6e60b881b8841f 0xa540eb804504ed 0x57406c822b028e 0x1160c3810f046a))))))))) (q (q (q (q (q (q (q (q (w 0x2eb45a480b10371 0x5b42e586eb0446 0x1be428f820f0d16 0x61c216837907aa) (w 0x2420a3c1670df6 0x10c025816d1136 0x1194107800b008e 0x5ac37c8143079a)) (q (w 0x2843f381e90722 0x1d44d1810f0892 0x1bec0c3842d02ce 0x8ac0b687ac8087) (w 0xc8403c8235008a 0x1d44d181470086 0x10b40c3810f02ce 0x85400540438df6))) (q (q (w 0x43c0b687ad01ea 0x83c58886f8808b 0xacc4e340478df6 0x1be43ee89ab0fc6) (w 0x1bac02e8047029e 0x10c3588227008a 0x1bba021c6fb021e 0x3dc4d182d51576)) (q (w 0x11c3ef8276808f 0x17bc2e582c30566 0x1bec08785230d16 0x1bac11180430dae) (w 0x12e0b6814f0df2 0x1bdc111820b0dd5 0x66c15980b90586 0x19fc02382370246)))) (q (q (q (w 0x1be4291868b0bde 0x10c36b804b1622 0x268c10540438df6 0x11e12c86eb01ea) (w 0x268c11b82030245 0x11c37b8ba101ea 0x662023c5270cfe 0x260405885a91396)) (q (w 0x88c1b9829910ea 0x12e00286f709c2 0xf4415982630ddd 0x268c36b8a0f0246) (w 0x1eb407a80450016 0x1437b804b0dd6 0x11608780470df2 0x1140b6814f0f9d))) (q (q (w 0x10e37d80430de6 0x1bdc022cb510de5 0x1be4002814f0b1a 0x10c378808304a6) (w 0x16404e40438df6 0x12e236824c808f 0x58a02cc005141d 0x176c00a405d800a)) (q (w 0x1e60ba823880eb 0x3f2041c0050df1 0x942c640918a66 0x2761798286804b) (w 0x1baa07ac4cb0d49 0x16c37540fd8516 0x48e25e86ea80b7 0x1baa0a1c4b90dd5))))) (q (q (q (q (w 0x8a437541478502 0x1be03786ea82bb 0x1baa036c06d0dd5 0x57c375406780ce) (w 0x58e13f86ea82bf 0x1baa0b5c16d0dd5 0x6b4375416d834e 0x6ae0d586ea834f)) (q (w 0x1baa04fc09f0dd5 0x71c37541ad8392 0x71e0e786ea8373 0x65a0d9c1b50365) (w 0x6d40c14197836a 0x6d60da84be8307 0x7261ec80fd0a61 0x2ae0b1806d0155))) (q (q (w 0x73e35486610ba5 0x18944168adf1015 0x2074248806305da 0xfec3ad847683af) (w 0x7a628f891b0d02 0x80e5968b850271 0x82e10180410015 0x406186130261)) (q (w 0xedc03180468263 0x1a043ad8329027a 0x2064299868910e6 0x1d6c34585ef0886) (w 0x1bec36187710d02 0x148c33f835304a6 0x28cc09887aa808f 0x151a098c53310e2)))) (q (q (q (w 0x1a2c2c581310996 0x1d6c29983530eae 0x19fc3b887470d02 0x644e041318a46) (w 0x151c061824f09e2 0x21c40e887eb0af6 0x4c408b80fb1362 0x11c4f28747102e)) (q (w 0x94c36186fb0a66 0x1a043ad868b0b16 0x148c33f87710eae 0xacc28b82308033) (w 0x1e3c07b827504e6 0x288c3b88757034e 0xad40f4840e808f 0x246c04a85470122))) (q (q (w 0x2bbc12986fb0a66 0xecc0b180470886 0x1a043ad868b0bde 0x147c33f83530ee2) (w 0x6fc17781a4808f 0x88c26582fd00aa 0x151c04881e3056a 0x94c37d8533012a)) (q (w 0x1d6c34585cb0bde 0x147c33f87710d02 0x1bdc0018019008e 0x297c14440198342) (w 0x4e2023c38b144e 0x2a5c069405580de 0x19cc0848139026a 0x14ac0da80fc812b)))))) (q (q (q (q (q (w 0x722069c0050a5e 0x3b440a40fb8246 0x4c60a38530822f 0x2a023c109008d) (w 0x49e28c838f024e 0x4f60b882110371 0x2e5a0d0c15f0479 0x283451341a580da)) (q (w 0x29e31b80a6837f 0x27420e4c2df0b89 0x24ec1a584370336 0x78e27087e10ee2) (w 0x2a320f4cb370405 0x57c0a8420386b6 0x49c3b2420f81ca 0x49e12180e9047a))) (q (q (w 0x84609f8a410015 0x8a60788657031d 0xb9c21b8189132d 0x6fa0c4ca2714c2) (w 0x81c0d941bf8716 0x904085888304e2 0x8c60f88126840f 0x9d413982a1038d)) (q (w 0x8d60b681d8838f 0xbe00281b5005d 0x233a11cc17f03a9 0x75211ec1a70286) (w 0x7320eac17f0f76 0x79c0d641c7838e 0x13ac4b0424184de 0x80c58c424d856e)))) (q (q (q (w 0x4bc055800b11de 0x19ea055c06900da 0x2a097c2490f0e 0x662034c06900da) (w 0x6e2036c10101aa 0x8da033c1ab00ce 0x4060b581ab021a 0xda086c11b0631)) (q (w 0x1ac201bc0bb0732 0x66c49740bb82ce 0x2284265854c8237 0x6e20b3cbcb051e) (w 0x1de2101c26d03ce 0x9ba124c10902c6 0x922127c1a7157e 0x19cc1054249834e))) (q (q (w 0x5f6084817c84a7 0x11a10cc2190c19 0x13a023c3d302c6 0x4240d381a51106) (w 0xdc4013404f82c6 0x1a2c2f789f30dde 0x95629386890f2a 0x9663ed832f004d)) (q (w 0x98e37780c70289 0x1b4a136c37317a5 0x1e5a13bc14702c6 0x51c37c42338466) (w 0x76c11f823484ff 0x67a11ac27104ea 0x1c520cfc44109ca 0x67c140c10d13c2))))) (q (q (q (q (w 0x139401d419f8466 0x130c5c487ab13b2 0xa8c0ec855d03b6 0x9d4289823f02da) (w 0xadc15a82b304e2 0x1914013845883b7 0x121c2d385a90bda 0x140cf81db01ee)) (q (w 0x67e37c80c706e6 0xa02046c4410119 0x17a440e80370466 0x23456485d503c2) (w 0xde1b983fd07e2 0x1b0a046c0050ded 0x1401b42338212 0xff41f883ef03b6))) (q (q (w 0x67c37c823306e6 0x9fc1fe83f107de 0x67e2708b12806f 0x20e201bc0370ddd) (w 0x51c30541db88a2 0x76c172827f8246 0x2214527801b03b7 0x289a140c3d10716)) (q (w 0x1164173864500e2 0xda038c373106a 0xde1f786f90502 0xdc37784010dad) (w 0x89407981be8503 0x3cc07d83ec81e7 0x6c1e889dd149e 0x14140838b110a)))) (q (q (q (w 0x11441f780370df2 0xf4403886c2806f 0x6c1638885086e 0x1b5c4ee80e30162) (w 0x21a0dfc3ef080e 0x2c40df807109f2 0xf444ee8437058e 0x11441f788850036)) (q (w 0x1c41ff86ee80e3 0x14b2038c0370df2 0x1bea043c1470246 0x2e2201bc03700e2) (w 0x1bba038c2b3046a 0xdc1ff86f90166 0x1e6c36140b387de 0x1be405986ef13ba))) (q (q (w 0x2ce1f783ff080e 0x13fc53e84e30cc9 0x17ac3df86711782 0x88c1b987f90bce) (w 0x19c45e0804c837f 0x88c2f385eb0f7e 0x8961558182809b 0x13433884e314f9)) (q (w 0xa0c04a404d8bd6 0x23437c409587b2 0x2c44ee86ee846b 0x1b52140c6f907de) (w 0x1c844ee80e30532 0x5642828284850f 0x29bc14c86c282b3 0xa1637783ef050e))))))) (q (q (q (q (q (q (w 0x1b5c1f28405037d 0x10dc0ac802f0f8a 0x297c00d82c7110a 0x2c0838a2705ce) (w 0xe2c52789dd01ae 0x293c07983d107de 0x141c583d113ba 0x2dd43c9410787de)) (q (w 0x1efc1b5845304ce 0x17942f3804d0ee2 0x10141fa82c50fa2 0x41c49186dd0446) (w 0x2cc01b8281050a 0x13611a86f9000a 0x94204ac1090129 0x13427083fd06e6))) (q (q (w 0x3ca01bc235006e 0xe2c1e889dd149e 0xd6c520404d800a 0x21940da83e701de) (w 0x1d9c15d83d1000a 0xaba059c88513ba 0xdd44918a7d0fda 0xf542b585450d6a)) (q (w 0x2ce00280b30e32 0x622077c0730e59 0x13840678b891346 0xf44527827f01de) (w 0x3be00286f70716 0x1c64079c1471621 0x2c4438c40ef81de 0x2cc07780fd1506)))) (q (q (q (w 0x150c18b86330c0e 0x2ce0a4803707de 0x10dc37a80a50ded 0x1bcc22584490f8a) (w 0x1bec00288850036 0xdc1f780b30dde 0x3be134817a8167 0x1bca083c1230261)) (q (w 0x3bc3584131806e 0x29f2077c4e10d86 0x5662348365053a 0x15ac1ea806101dd) (w 0x10a4112849680c3 0x1f426b84330662 0x1aac20e832101a6 0x284588806102ca))) (q (q (w 0x2c440a383d50ad6 0x141f786f70262 0x2410340618166 0xda443d4009800a) (w 0x1f6270829b1066 0xda41a485ff1731 0xad415b807d025a 0xecc36182230cba)) (q (w 0x10241fb80050dee 0x2cc01b80610df6 0x1f40b2809480fb 0x29c37a407d8262) (w 0x51c15686c3012b 0xf5400286f7014f 0x40c034808a81a7 0x1f4069816501fa))))) (q (q (q (q (w 0x18437d813107aa 0x13437740618166 0x2d0c48084a0809b 0x1f8452887550a12) (w 0x5dc2d0859f0f7e 0x18c25a811f02e6 0xc8419186d707f2 0xfbc27081590896)) (q (w 0x1bdc1ea80a10ad6 0x1bec0ff86c3000a 0x103436b407d8de6 0x3cc37d407d80fa) (w 0x1b92045c07d0de6 0x1f4045840d014e 0xfbc02686f307aa 0x1360308005006e))) (q (q (w 0x28400d87c50049 0x2004588856b083a 0x82a012c1111622 0x2214527846100b2) (w 0x16dc08482830716 0x197415983d90dde 0x11243e2873480b3 0x221400d86370896)) (q (w 0x9437d80590e3a 0x286200dc6f3000a 0x35c005846100d2 0x22144ee8a4f1516) (w 0x9607e83d90716 0x6e379801b0dde 0x251c15a82b709a9 0x19ac4338bc1166a)))) (q (q (q (w 0xa0c0f185e50bae 0x32c1ec82230212 0x80202cc0050e5e 0x1c1c5ba85d5021a) (w 0x179c2fe865b0d46 0x33c16684e112da 0x3ec396847509c2 0xfe4205840d00b2)) (q (w 0x1439786e10196 0x243eb825280b3 0x197408482830566 0xf643ea86fb081a) (w 0x17437d407d80b2 0x1403e86e5081a 0x294508812c80bb 0x1b94371847513f6))) (q (q (w 0x1bec20683f70812 0x17407e80fb1622 0x184026801b00b2 0xdc1f783b3000a) (w 0x229410d401b8df2 0x1360b48054806f 0x7dc237803d039d 0x18e43ca853b0992)) (q (w 0x1e2c01d83071502 0x2a201dc4e108b2 0x1eca02ac4490896 0x5843d54059859e) (w 0x1f843388a111202 0x140429a8537099a 0x20ec42f86390c7e 0x1761b988631492)))))) (q (q (q (q (q (w 0x7dc14680970aa5 0x534162869f023e 0x18605f82bf0252 0x166167884300b1) (w 0x6e203ec0d700d1 0x8bc17f81370052 0x9d41398a0900d2 0x58c0d3804d1106)) (q (w 0x9c51740298212 0x2bca026c39d06fa 0x13436884e11422 0x19c41ce85070706) (w 0x16a43c887e10ee2 0x18ec31c863f0bde 0x1f2c22d82c90c8a 0xf44377404d86e6))) (q (q (w 0x285c026408b8df2 0x1b0c026c373018e 0x6c0458543000a 0xf54379408b8df2) (w 0x33c0fc803c812f 0x1d54270877b1282 0x18542f7858b0fc2 0x22c04b40a18c3e)) (q (w 0x14cc41d408b8df2 0x13204bc72106e6 0x21c367404d8b0e 0x13436886d504f2) (w 0x6c2b78097000a 0x22c37c83d507a2 0x1c642c38732810f 0xf4400d80870d9a)))) (q (q (q (w 0x21e04586f907aa 0x22e00282990e39 0xbc42d489851339 0x18c43188930c8a) (w 0x1c7404580c3016a 0xf4402686c9000a 0x22e36180050766 0x19045e087550135)) (q (w 0x172c2c58791108e 0x29f433b866d0b52 0x1c6406380590446 0xf5439784e107a2) (w 0x1a4c1ce4059800a 0x16842cf87910fc2 0x16445f811f060a 0x1c643668063018e))) (q (q (w 0x22c39784e107a2 0x6c043800507aa 0x97431d40598df2 0x201c39a408790c6) (w 0xea2045c0050e7a 0x10c408b80ed03b6 0x184372838b0f72 0x16bc1b985a90bde)) (q (w 0x1443186450b16 0x26e091852a80c3 0x1c74030856f0116 0x1862288005009a) (w 0x1a7c0a380f703c5 0x1be400d88630c72 0x14436b408b86e6 0x22c05880bf0dde))))) (q (q (q (q (w 0x6c37c805900c2 0x184063808680c3 0x51c4b740618036 0x140268097010f) (w 0x6c03084510ade 0xf2026c6c30df2 0x95c0e4406196ea 0x192c026408b9346)) (q (w 0x7244d1404d8036 0x1cc37940978162 0x51c4fc40a5820e 0x2912053c0050e5e) (w 0x1cb4050871903f6 0x29c0a389f90e32 0x27e2050c0a5020e 0x6c05086cd04ee))) (q (q (w 0x28637c8059009a 0x1fdc27087890ee9 0x15bc04340a5898a 0x29e5af86f4810f) (w 0x2e0c21b832705ce 0x2a64aa86910ee2 0x1408386f7010e 0x6c02c80a10df6)) (q (w 0x1dc38e40878df2 0x25437740b38e6a 0x1bec00281070166 0x29408386ce812b) (w 0x1400d80950da2 0x1be405086fb00b2 0x1443704087810e 0x2052028c0b1017e)))) (q (q (q (w 0x1a1416a842500aa 0xc8204ac38b0de6 0x15622580550846 0x3ac02a808b14c1) (w 0x6c04a86fb0de6 0x21c37c804d00b2 0x1ccc02885c88117 0x1cbc3968179014a)) (q (w 0x1bda028c063000a 0x14405e86fb0152 0x16400d808b036a 0x1be40028087009a) (w 0x1bec04b819c80a3 0x2984193842505ce 0x1b443668055110a 0x29437d4055800a))) (q (q (w 0x3ac02a86cf00e6 0x6c02886d10d9a 0x14043804d00b2 0x31c377404d8df2) (w 0x1b0c043804d0c22 0x20e401b8974809b 0x297c47d842f114a 0x11c35f8245144e)) (q (w 0x141c58a6d0212 0xde07e83d901f6 0x1cd2028c6f9009a 0x1e443f0877104f6) (w 0x1f2c31d8639059a 0x1bbc09b80b108b6 0x3ec1ec80050212 0xdcc081806901fa)))))))) (q (q (q (q (q (q (w 0x1be4026801b00ab 0x25bc02a405180a2 0x3f400d80510ade 0x221a028c6f9009a) (w 0x4240f181370c2a 0x1ccc01b8719059a 0x144397872d014a 0x3ec1ec80050036)) (q (w 0x134081806901fa 0x19f409d40378df2 0x9422e846314d6 0x1a407e83d91116) (w 0x1abc09d40258206 0xe84346801f0162 0x23a433685090a0e 0x14cc1668021098a))) (q (q (w 0x78a00fc71d0e6a 0x7c4aa86910212 0x40c03480fb000a 0xf6407e89f90df6) (w 0x1be400d8037004a 0x78c409401f809a 0x192c39781090506 0x1bea010c00507b2)) (q (w 0x7c01087d500d6 0x6e00d86f9009a 0x13843f0811b0e21 0x111440d401f85da) (w 0x75c337402185e6 0x172012c22314fa 0x50c2574037880e 0x151a026c479034e)))) (q (q (q (w 0x1462998955081e 0x3243a5828f0ba9 0x17ac34c861b0d4e 0x1665a886e480ab) (w 0x1bda02ecb510da1 0x1bc437c800516a2 0x1bc2035c6f30036 0x163437740738036)) (q (w 0x251a045c147010f 0x88c27087b70c4e 0x54308808a812b 0x1cc37c80bf0df6) (w 0x16842c5807e812f 0x187402f869d042e 0x41c39a84c5133e 0x17e002871d07b6))) (q (q (w 0x175c15f87870eed 0x19a407b801f0bca 0x184403d814700be 0x25c03986f9017e) (w 0x142b3405f80d6 0x174a03dc6f908a2 0x132c3f0877115f6 0x1fe443485e5099a)) (q (w 0xadc15a85330446 0x2f0404a407f8cba 0x17ac3b887bf0ce2 0xd043fc85e50bce) (w 0x6d41f3847d0b2e 0xf6c2088aa30162 0x15ac03d86ef0116 0x1bc400286fb002a))))) (q (q (q (q (w 0x7a203dc6f90036 0x29a045c16900de 0x25617683db020e 0x28442a681fd10f5) (w 0x1f8434d8ae10946 0x1f4c28085350a6e 0x103406d80750c2a 0xbb404a86ef0196)) (q (w 0x6c37886f9046a 0x1fe176807e80eb 0x1be400d86f1011a 0x17c035807b00ea) (w 0x1d6135871c80bf 0x1b5a03dc1d70189 0x186402a405f80be 0xad40de844310f6))) (q (q (w 0x88c066865d056e 0x205c468857e80ab 0x17bc2d4875703c2 0x1d4c22c86450c72) (w 0x23204bc373087e 0x15da022c6f1008a 0x16e459c83890026 0x1d5c07c881d0e82)) (q (w 0x116401986390c7a 0x4e1b982ed1042 0x1c840028b510095 0x54c0114033802a) (w 0xf6c2b5809b04fa 0xd5c2cb40238822 0x10b419f83e702a6 0x2b340da83db0ad6)))) (q (q (q (w 0x1bec0118411000a 0x1bbc37c805f00d6 0x8e00d86f1002a 0x13dc07385611081) (w 0xbb427085331672 0x1a4406684450886 0x1822025c66b0bf6 0x142009c2350026)) (q (w 0x110c222801f0d22 0x1bc421f86f28137 0x4c37840a18036 0x4e050801b0de6) (w 0x17a4592881d0be1 0xbb41b987f91492 0x1bc4046815b0c6e 0x1bcc00986f90046))) (q (q (w 0xf2009c3970036 0x28c3d082b7056a 0x41c392811516be 0x1be4002801b0e4e) (w 0x2dd40ef8b0e8143 0xbdc33884a5049a 0x12c34c87e10ee2 0x110c27082ed00a2)) (q (w 0x11ac1b280cd088a 0x170406680bb086e 0x28404684510292 0xf6c02f8397084e) (w 0x12e01186f90026 0x1b42028c0fd01bd 0x12c3788051012a 0x17c37c80050036)))))) (q (q (q (q (q (w 0xec2025c0130046 0x17a4058881d124a 0x1461ba88091192 0x10dc23583650049) (w 0x14405d84e1019a 0xf6c1cb84270c6e 0x17c0118073046a 0x9637c804b0026)) (q (w 0x14a424981eb0305 0xb446e87c506ae 0xf6c21383ab0a2a 0xa4406f802f0282) (w 0x1b0c21380e302ca 0x8c2a1804b004a 0x4e02f80130df2 0x1c740a3809b0199))) (q (q (w 0x17c0a486f9000a 0x8c03584510026 0x13d401a402580e6 0x2e2415282c1042e) (w 0x340b385bb0baa 0x17ec4aa854710e2 0x51c00f85e50d22 0xbb406680210886)) (q (w 0x9404685330702 0x3637c802300e6 0x4c11a80550ddd 0x6c378800d0046) (w 0x179c2d08912801b 0x17e419582f88027 0x27cc0f080270882 0x17bc1b987a9012e)))) (q (q (q (w 0x148c34488730d16 0x9644f9401b801a 0x1a2c2f784e10f52 0x3428f86870ce2) (w 0x6e36186f30036 0x279200fc46d0e79 0x13cc2e8855f1542 0x24448d85f501ea)) (q (w 0x3242a3860d1372 0x19fc3b8868b0bde 0x14cc438868910e6 0x3428f86810eb6) (w 0x5140064021818e 0x2c449486fa8047 0x1bc400682630046 0xf4250401b8036))) (q (q (w 0x840114025893e 0x6600680190036 0x6e08985f702ad 0x91a00cc0190d85) (w 0x55a010c2d51346 0x16d42b985f500a6 0x17545d140238b62 0xbb404e832916da)) (q (w 0x19fc3ab868b0bde 0xa2013c00d0a4a 0x1bc437b801907ae 0x3412480188053) (w 0xa6014872f0de2 0x6042768b3b0c01 0x58c0d3804d047a 0x11e40a18019005b))))) (q (q (q (q (w 0xd609986fa805f 0x3415384c50de9 0x3401481a90df6 0x1d6c4cf8034807b) (w 0x3401485210d02 0xa4001803d0e36 0x1a3437a4035801a 0xb201ec6b10df6)) (q (w 0xecc01a84790286 0x4e2016c0190052 0xd600c813500fa 0x58c045898f0d79) (w 0xb437986db07ba 0x6400680290766 0xf4c1c5804e8053 0xba016c0190de2))) (q (q (w 0x168a017c02d0766 0xdcc003806f027a 0x6437d86f5007a 0x19c400c8163034e) (w 0xa429186810d0e 0x3401681a90936 0x126c0148255005e 0xa637b8007801a)) (q (w 0x640b1877d0019 0x1ac410e8026805b 0xf74006808b0c1a 0xb4379801902c6) (w 0x340d486fb0052 0xc37740278de2 0x9e3788027001a 0x5bc0ae848d00cd)))) (q (q (w 0xea407182b905ca 0x1f640e3823f1072 0x2ac0d588fb07d2 0x91451381a514be) (w 0xe2c01a86bf008e 0x1c228825507a6 0x640848163001a 0xe940344029804e)) (q (w 0x9c00c8109000e 0xb61eb86f2800f 0x58c09b80b1025d 0x3401380190212) (w 0x5f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,2040039),(3,1013428672608509992),(4,1121514517064474665),(6,983093),(9,1873598612001464340),(10,8322211925),(12,1245237),(13,6652877964302840919997965356146692),(15,1035945570361876582),(16,1139536614907371733),(17,812177223277223387516067004420),(18,886398317388842342966651879464),(19,14361731112),(20,6509994024),(21,15504023604),(22,119311441272928),(23,1387227441613152296),(25,9187442435584168829015),(27,68726389743645),(28,153934245339143),(29,3800484196079154888744),(31,8117540287062052216884),(32,104465953792135),(33,8321925145),(34,16711942358),(36,7969822193993922060423),(43,1261030437598470149),(44,1035913682712453148),(45,95118829191208),(46,1035911483689197592),(48,115456474376674167549657127),(54,101165338615860),(56,1819555414594281512),(58,8486457093108328013849),(59,68726255485013),(60,109411675840564),(61,31133529595750793450168345),(63,68726389661737),(64,101166210342935),(65,1892472),(66,1026874044844417049),(67,1139547610023395412),(68,563005484463005721),(71,194072191737892),(76,846777896962129972),(79,136901613223976),(81,68726389776446),(86,14362288213),(87,968358592548855860),(91,828760198978109492),(92,227056063856678),(106,84122639949876),(108,86321663205428),(110,117107988783156),(112,86321931657268),(114,84122639835188),(116,117108257234996),(120,117107988668468),(128,118206560108584),(130,136901949571124),(131,136904567357480),(134,405366852517576753),(135,1466420),(140,12013690932),(145,136904835899432),(146,4503229787094710572013413173723188),(147,9187451443335125827636),(149,846777896961998900),(159,896317492863058052),(163,16711622696),(165,24696946735),(167,16711622708),(168,846777896022474804),(170,103916265185332),(175,90718635196456),(181,12415565864),(182,11745419304),(186,12416393268),(190,118210251923508),(191,125905154768936),(194,732948758531360015135107252228),(195,139100905775156),(197,103366442385460),(198,1139511871331672116),(199,136900204724276),(200,140754200363060),(201,828760199582089268),(202,139100905914420),(203,1026915284114505769),(204,101165137297460),(207,463924094241849392),(208,959350842195345448),(209,101166815035444),(212,139102516093015),(213,11208286248),(214,8560118009300832780328),(215,8449437545956878884916),(216,562997787881611284),(217,1035923583015108649),(218,128108541542441),(219,563006585048907817),(221,136904768675993),(224,117107988676660),(225,7859141735599918260276),(226,4726370955357693946451665618149526),(229,136901949448244),(230,8560118003803140194344),(232,217707194990636),(233,8449437545957482864692),(234,1031408437239906344),(238,1657520382855127085),(242,1121513416210751540),(243,12819341489),(246,1153060607123234868),(247,118209245290548),(248,125904350126132),(249,139098758258740),(250,1477234009796354118),(252,1612464595372122159),(257,57733181584610906826932264),(258,139104865656919),(260,5608481308422950846488),(262,125906698272808),(263,6936804518167793008680),(264,65289927318509558187573380),(265,21475221545),(266,1139511871331786804),(268,8120541225),(272,140754200231988),(276,1121514519010517044),(277,86321663098932),(278,8449568153646620778548),(280,9187509991783575789620),(281,14429642776),(283,101166211055668),(284,1031425479670136872),(285,1441201364016922665),(288,70124671235668553455927336),(289,136904768684084),(293,990910679572750388),(295,1040432680938709032),(301,118207768854580),(303,486445391383535678),(304,563006585048932437),(306,1117018609723162676),(310,202317052518441),(329,1135023664799686749),(331,56631359160361),(332,463924090684776468),(335,9187442423491420397620),(338,563006582968270886),(340,828752501658509364),(344,136903559790678),(368,216195324652494868),(413,9335174023513430990996),(415,9335174023513430991036),(484,486445391383396400),(527,68725987049559),(559,9335178524913900683425),(584,12101528030948404568089),(586,1139536064412590180),(601,2031807),(616,563005485268770893),(618,37480722248663321169739820),(694,37782363340203724858834988),(710,1139547610023633080),(711,3318025),(712,68726389776471),(713,3252501),(716,3252503),(724,3547417),(725,140754200223897),(729,3252517),(735,59485163849067053625190722897747181574),(741,3547433),(743,222105241501740),(759,3547457),(790,207266130001999),(791,193520556679197),(808,3449189),(824,3481969),(829,991294),(854,463918595878207510),(859,15237506057473788264470),(867,8389599333),(902,1697916440059617321),(906,60479649595440),(934,1612345298226176079),(935,3416421),(936,4058770140507771895876),(939,3383639),(941,3416445),(943,563009333559541845),(951,14056873898312282120217),(952,3383679),(968,3416405),(970,3514721),(972,3449173),(974,3088693),(984,544992185599803414),(987,210013633863767),(1008,3383655),(1015,68726389456944),(1017,10268893316),(1019,208915598712924),(1021,68726725263422),(1022,136901613223960),(1023,1153058408905760952),(1026,563017030140674077),(1032,227056063922238),(1038,3449161),(1047,12544348966810663755796),(1051,8560320698774942154901),(1078,1540298698364862486),(1080,208915598884909),(1081,3514697),(1102,175934209933462),(1106,1564845),(1122,1585320401457291293),(1144,118207634522244),(1146,954848893111279751),(1155,105010273435689),(1164,68727597662291),(1165,8389599324),(1167,544992186069606422),(1174,1873557925038669862),(1176,12819341486),(1177,1711436586065502237),(1184,1612349146651205670),(1190,101167016493119),(1194,25502392412),(1203,563017030140936221),(1207,1153058408234655928),(1211,1130522268155822230),(1214,3088425),(1215,991273),(1218,387322213545590788),(1219,193520556793885),(1232,1878069770869022805),(1233,14429642884),(1237,66522131382280),(1242,66522131382292),(1244,2621499),(1260,222657614962764),(1261,217709812637772),(1272,12544240884268098854917),(1276,1139547610023657656),(1277,24093106277),(1290,495449291499372592),(1321,12544222866020157857817),(1368,1013431976379072665),(1371,6789203551126372425748),(1372,1603336999258464292),(1375,1564793),(1399,14362091615),(1403,999917878961823879),(1410,1121515609998917656),(1416,1139547610023649464),(1448,6913007703),(1453,4021845121114304888878),(1455,68726389776454),(1459,881501563282706316697627066372),(1466,25636487227),(1467,104465954127911),(1476,27112497196),(1494,66523205148692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695588 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xba01ac0290de5 0xd400385210f3a 0x64014802d001a 0x1e006897f004e) (w 0x3600380e904b5 0x3437d81a90de1 0x1c07481d48033 0xa6041873a804f)) (q (w 0xf7c118402d96a2 0x1bc4016802f800e 0xf74212824a805b 0x64003802d0de6) (w 0x6a00cc6fb001a 0x2eb4176811d002e 0x1a2c2d480630922 0x5e293868910e6))) (q (q (w 0x5ac08081c10471 0x6a400c86cb0037 0x6a00cc0070df6 0x2044da401b800e) (w 0x654058816d0cf6 0x640b5820d0472 0x664bf80070df6 0x8a4016c0090421)) (q (w 0x8ea01ac10f029e 0x285433b84050bde 0x138413684410876 0x9941b98223052e) (w 0x11442b881ed0dce 0x6c00c86fb000e 0xf40108730807b 0xd2010c6fb0032)))) (q (q (q (w 0x1c00d802107a2 0x6600c86f88043 0x90401ac1ab0381 0x5fc087820d0472) (w 0xf60038123013e 0xcec2c68155067d 0x840224047800e 0x6637d8019008e)) (q (w 0x1c08c80dd016d 0x2afc01a82748043 0xd6003816b0472 0x24641a785bf0a8d) (w 0xc435b886d0a0e 0x70448f82ed0f62 0x5ac11c80f70da2 0x1f8401380350056))) (q (q (w 0x1a0433f875b0eae 0x1c00d86f10032 0x10200cc97f0a46 0x5ac0d681cd03ce) (w 0x2ada00dc0070356 0x5fc010800b0356 0x8e4058810f045a 0x3fa010c00702d6)) (q (w 0x164c2cc80d10002 0x26e44d581d10126 0x17bc5d682190426 0x1c03185270d16) (w 0xbc401181848003 0x15c37b89850072 0x2eb408e80930002 0x1a2c2e585a900c6))))) (q (q (q (q (w 0x1c292868910e6 0x84015839708fa 0x1bda000c0070032 0xe5c23e8001002e) (w 0x1c00c80210056 0x5e01e80018df2 0x53c08783d10059 0x8b400b86f1000e)) (q (w 0x1c000814f021e 0x88c03d86f68033 0x141cb847d0d86 0x5c000802f0032) (w 0x18bc4c3823a8003 0x6600a86f0802f 0x2da010c0070131 0x1c0954023800e))) (q (q (w 0xb60038150804f 0x372017c00701a9 0x1c0724031800e 0xe600380f0806b) (w 0x61a01ec007021d 0x1c0c54041800e 0x11e0038104808b 0x632025c0070ff9)) (q (w 0x1c0c7404d800e 0x1460038190809f 0x652029c0070325 0x1c0d14055800e) (w 0x17e00381ae80af 0x70a031c0070109 0x1c0e54067800e 0x1ae00380ae80d3)))) (q (q (q (w 0x792037c00703a5 0x1c0f84073800e 0x1f600381f280f7 0x822040c0070331) (w 0x1c10a4083800e 0x22e0038220810b 0xaa046c00716cd 0x1c11b402b800e)) (q (w 0x1e600380788123 0x362049c0070485 0x1c0ba4095800e 0x266003814e812f) (w 0x3a204dc00701c1 0x1c01f409d800e 0x27e003822a807f 0x5fa050c0070249))) (q (q (w 0x1c14f40a5800e 0x10e0038042814f 0x5aa054c00702bd 0x1c02d40ab800e) (w 0x2be003812680b7 0xaa2059c00703dd 0x1c10640b5800e 0x2ee0038238816f)) (q (w 0x1b205ec007041d 0x1c080406d800e 0x30e0038228817f 0x5f2062c0070341) (w 0xf540834007800e 0x3261588728818f 0x138440880610171 0x17bc44e40618ee2)))))) (q (q (q (q (q (w 0x148c4da868b01ee 0x2ac05d80b1007a 0x1ec05a800a8197 0x9c205ac0ab014a) (w 0x1b4c066cabf0466 0x2fc05a80ab007a 0x1bc04a800a819f 0x1be05580bb007a)) (q (w 0x1bec119805700a9 0x25605b80ab0196 0x9bc4d1801d0405 0x1cfc02a816d00ae) (w 0x2dc052803d012a 0x1b9a00ec0ab0176 0x32c39d8731006e 0x1bc015801d019e))) (q (q (w 0x140c499401d817e 0xde3c8875b105e 0x9040b680550add 0xf400e812300a2) (w 0x7605580b7014a 0x1be2028c0010ddd 0x7406380cf0196 0x660288019003b)) (q (w 0x1be4028801d0159 0x1bc40d88082812b 0x14400e80bb0162 0x2dc00d80b50032) (w 0x2ac04a8123014a 0x138401b892c8107 0xacc02340378dbe 0xbb435682a501ee)))) (q (q (q (w 0x1b9201bc0370702 0x20c01b80c900ea 0x1bc0cd883708e6 0x1474091801b0482) (w 0x740288019012a 0x294015803d0002 0x2ac05d80b1016e 0x66293897d0003)) (q (w 0xf402f89a30101 0x6600c86f88037 0x1ec04b813f1561 0x11840e2401d807a) (w 0x1ec3f980b3003a 0x1bda00ec02b007a 0x2bdc21b86f3033e 0xacc0d986c307b2))) (q (q (w 0x8cc023809100ae 0x26401580010446 0xa6437b40378032 0x401580370de6) (w 0x6404c801b0162 0xacc5bb82e0806f 0x7436186f70fde 0xf543ff86fb0126)) (q (w 0x6c05880371622 0x6404c80090446 0x1bc4000802b007a 0x6e1ff841e8033) (w 0x54015807f0ded 0x600c80510002 0x8a006c00d0d85 0x20200cc0390152))))) (q (q (q (q (w 0x6400580310216 0x6601e80ab017e 0x400c80630019 0x3637886ef0de6) (w 0x2ac00ec03d0199 0xa5402d81d88047 0x2c017806b005a 0x1f4361402b817a)) (q (w 0x437a402d8df6 0x231404b86c0805f 0x148c3448795003a 0xc61ff891a803b) (w 0x22940cb402d805a 0x20402a8035008a 0x404b80070166 0xdc00b86c0806f))) (q (q (w 0x7422080310df6 0x1a242f78795005a 0x8c29182330d16 0x1bd41ff87f6802f) (w 0x148c340875b0086 0x3600680170002 0x5e042804d0015 0xaa006c00d0de5)) (q (w 0x3437c401d9262 0x2a4478400d8de2 0x2fc04f804f0102 0x1c44024023828e) (w 0x13444b3823313b2 0x51c58286cf0d82 0x18ea015c0010a66 0x259c22b86dd1342)))) (q (q (q (w 0x19444f8808c805b 0x16cc4aa86970f32 0xc6166847513b6 0xc4372876f12a9) (w 0xbc01686ef09a2 0x14cc14980050056 0x2bbc1b9803a8057 0x147401180c90e4a)) (q (w 0xac37d402d8002 0x51c4b785ab0a5e 0x342b786f1005a 0x102408683c88057) (w 0xb3417582b507ee 0x25bc38c825f00ee 0x1bec2b784c516be 0xac39687230e5e))) (q (q (w 0x40068147000a 0xb600c86f08057 0xe8c178800f00c9 0x7d42c78a530626) (w 0x13dc26a85cf0592 0x1dc440e867116ea 0x18e431e863f0f22 0x89c10b821f0c76)) (q (w 0x1b8c2008a1508b6 0x1cd427083730046 0x42a180050e36 0x1c059801c801f) (w 0x2ae4008808c803b 0x1842fd864d0626 0x16d45c48715042e 0xec26384c913b2))))))) (q (q (q (q (q (w 0x11d437782cd0ea2 0xb4007837309c2 0x1bdc006802b0de2 0x3e379800d000a) (w 0xf4401e80c30421 0xae08480808023 0x20402b88f50365 0xaa016c2330122)) (q (w 0x193455c40318136 0x244159819b0172 0x844d1806902e2 0x1bec020804d002e) (w 0x2400886c904c2 0x1b3c3688475007a 0x34002804b0062 0x3c0318001001e))) (q (q (w 0x6d40dd40178002 0x4006800f000a 0x24008802c8043 0x12c00b80050042) (w 0x3c031800d001e 0x2637886f30002 0xfa006c01b0ddd 0x14c01381970aae)) (q (w 0x22c04c803d009e 0x125439c400f8002 0x1bea008c0010e6e 0x543778009040a) (w 0x25343fd40178012 0x2ac373806702da 0x13143638967007a 0x14cc004843f005e)))) (q (q (q (w 0x25fc39b401b802e 0x1b1c01440218002 0x6c21f8021036e 0x1c7a00dc0170012) (w 0xc38d40218ebe 0x82001c0010e6e 0x6c00184c50d8e 0xe004843f002e)) (q (w 0x40028b510e69 0xf7c06280ae802f 0x6e0028b510da2 0x29a010c09d001d) (w 0x84368800f120e 0x6c002843f0766 0x3c1ef805c801f 0xc02180050df6))) (q (q (w 0x23c22c400f8012 0x164039837302e2 0x1421f801712ce 0xc004800f0a66) (w 0xecc0198002801f 0x22001c00f0012 0x1bcc001800f001a 0x28409083ca8007)) (q (w 0x3605f801c8013 0x2ac44bb845f0091 0x15401a80790016 0x2cc015806d0122) (w 0x25c00183d70212 0x1a005c6c30de2 0x1b1c369400f8966 0x1bec378800f0d9e))))) (q (q (q (q (w 0x22005c0010016 0x344528461032e 0xac0e2803500f2 0x1408480070166) (w 0x24c0458099007a 0x1e000800307aa 0x66c13782b30145 0x1b4427089fb1282)) (q (w 0x27e437d80070d9e 0x1bc41ea803d0132 0x4001800b000a 0x7745ba8024800f) (w 0x1d3c270847503f2 0x19fc3b887e10d02 0x2629086870ce2 0x1bba005c043000d))) (q (q (w 0x1fdc316814b0ada 0x26e4438802f098a 0x1a1c2f7875b0ce2 0x64290868b0d02) (w 0x1be44bf800b0a66 0x1bec2b5808a8017 0x4a006c00307aa 0x1b8c49980c10eb6)) (q (w 0x3e000803d0e36 0x3c36b80890ddd 0x3429980190046 0x6d4049400d8132) (w 0x14006800307aa 0x1bc400080070016 0x2dd45ad870c8003 0x7e4004874d0f6e)))) (q (q (w 0x19fc2f787e10ee2 0x147400885210d16 0x1e00083b309c2 0x7c01e80ab049d) (w 0x25fc00083b3000e 0x1c363802e800f 0x21c37d40078df2 0x2640008003002a)) (w 0x16440004003800e 0x1401786f70006 0xe 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h27 h28 h30 h32 h36 h44 h52 h56 h58 h59 h63 h64 h79 h91 h122 h123 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have good : Claims4 f s2695588 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1154,Z2342,Z3656⟩,⟨(R Z298 u69 69),(R u91 Z1429 91),Z2560,Z3859⟩,⟨(R u91 Z541 91),(R (R Z1813 u97 97) u100 100),(R u57 Z2923 57),Z4024⟩,⟨(R Z904 u17 17),(R u57 Z2067 57),Z3327,(R Z904 u17 17)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1199 32),Z2365,Z3716⟩,⟨(R u65 Z437 65),Z1533,(R (R Z2616 u52 52) u59 59),Z3881⟩,⟨Z592,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4122⟩,⟨(R (R Z957 u17 17) u27 27),(R Z2142 u58 58),Z3433,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 (R u91 Z1277 91) 121),(R u63 Z2390 63),Z3762⟩,⟨Z472,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R Z2699 u100 100) u120 120),Z3918⟩,⟨Z650,Z1958,(R (R Z3155 u117 117) u127 127),Z650⟩,⟨(R (R Z1015 u28 28) u52 52),Z2200,Z3508,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1340 u122 122),Z2471,Z3791⟩,⟨Z497,(R (R Z1759 u97 97) u100 100),(R u63 (R u56 Z2811 56) 63),Z3952⟩,⟨Z723,(R u101 Z1998 101),(R u63 Z3231 63),Z723⟩,⟨(R u21 Z1082 21),Z2268,Z3570,(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1168 85),Z2346,Z3663⟩,⟨Z400,Z1436,(R (R Z2567 u52 52) u58 58),Z3863⟩,⟨(R u91 Z548 91),(R u36 Z1825 36),(R u57 Z2927 57),Z4031⟩,⟨Z922,(R u57 Z2080 57),Z3337,Z922⟩⟩,⟨⟨(R u65 Z69 65),Z1214,Z2369,Z3722⟩,⟨(R u65 Z446 65),Z1545,Z2636,Z3885⟩,⟨Z600,(R u37 Z1908 37),Z3096,Z4130⟩,⟨Z969,(R Z2164 u122 122),Z3439,Z969⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2409,Z3773⟩,⟨Z477,(R u36 Z1723 36),(R u56 Z2766 56),Z3929⟩,⟨Z671,(R u37 Z1969 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z671⟩,⟨Z1037,(R Z2220 u123 123),Z3514,Z1037⟩⟩,⟨⟨Z175,(R u91 Z1375 91),Z2482,Z3823⟩,⟨Z501,(R u36 Z1770 36),(R u63 Z2823 63),Z3959⟩,⟨Z821,(R u56 (R u36 Z2017 36) 56),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z821⟩,⟨(R u85 Z1106 85),(R u101 Z2304 101),Z3616,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,Z2352,Z3670⟩,⟨Z404,(R u85 Z1481 85),(R Z2588 u122 122),Z3873⟩,⟨Z565,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2940 121),Z4041⟩,⟨Z927,(R u121 Z2102 121),Z3408,Z927⟩⟩,⟨⟨Z88,Z1235,Z2374,Z3747⟩,⟨Z459,(R Z1550 u96 96),(R Z2644 u123 123),(R (R Z3897 u15 15) u79 79)⟩,⟨Z612,(R u101 Z1932 101),(R (R Z3102 u122 122) u123 123),Z4138⟩,⟨(R u91 Z982 91),(R Z2169 u122 122),Z3488,(R u91 Z982 91)⟩⟩,⟨⟨Z149,Z1325,Z2435,Z3778⟩,⟨Z484,(R u36 Z1728 36),Z2770,Z3933⟩,⟨Z700,(R u37 Z1974 37),Z3187,Z700⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2252,Z3525,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z189 u100 100),(R (R u91 Z1390 91) u123 123),Z2487,Z3829⟩,⟨Z505,(R u36 Z1775 36),(R u56 Z2862 56),(R (R Z3971 u15 15) u79 79)⟩,⟨Z883,(R u56 Z2025 56),(R (R (R Z3315 u96 96) u120 120) u127 127),Z883⟩,⟨(R u85 Z1111 85),Z2330,Z3620,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1193 32),Z2358,Z3710⟩,⟨(R u1 Z420 1),(R u85 Z1490 85),(R Z2593 u122 122),Z3877⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2944 121),Z4115⟩,⟨(R Z934 u81 81),Z2135,Z3425,(R Z934 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 (R u91 Z1265 91) 121),Z2383,Z3758⟩,⟨Z466,(R (R (R Z1603 u79 79) u96 96) u127 127),Z2677,Z3909⟩,⟨Z616,(R u101 Z1937 101),(R u63 (R u57 Z3117 57) 63),Z4146⟩,⟨Z1001,(R (R Z2191 u44 44) u59 59),Z3500,Z1001⟩⟩,⟨⟨(R u36 Z156 36),(R Z1336 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3784⟩,⟨Z491,Z1755,Z2797,Z3943⟩,⟨Z719,(R u101 Z1987 101),(R Z3205 u122 122),Z719⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2259,Z3564,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z288,(R u91 Z1422 91),(R u121 Z2516 121),Z3833⟩,⟨Z516,(R Z1791 u33 33),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z3978 u15 15) u79 79)⟩,⟨Z898,Z2046,Z3321,Z898⟩,⟨(R u21 Z1133 21),Z2336,Z3649,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1157 85),Z2343,Z3658⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1430 91),(R (R Z2562 u52 52) u58 58),Z3860⟩,⟨Z542,(R (R Z1814 u97 97) u100 100),(R u57 Z2924 57),Z4025⟩,⟨(R Z906 u17 17),(R u57 Z2070 57),Z3328,(R Z906 u17 17)⟩⟩,⟨⟨(R u65 Z66 65),(R u56 (R u32 Z1200 32) 56),Z2366,Z3718⟩,⟨(R u65 Z440 65),Z1536,(R (R Z2618 u52 52) u59 59),Z3882⟩,⟨Z595,Z1905,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4124⟩,⟨(R (R Z960 u17 17) u27 27),(R (R Z2143 u44 44) u58 58),Z3434,(R (R Z960 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z118 65),Z1288,(R u63 Z2394 63),Z3763⟩,⟨Z473,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2753,(R (R Z3919 u15 15) u79 79)⟩,⟨Z651,(R u37 Z1959 37),Z3158,Z651⟩,⟨Z1023,Z2205,Z3509,Z1023⟩⟩,⟨⟨(R u36 Z161 36),(R u91 Z1369 91),Z2477,Z3792⟩,⟨Z498,(R (R Z1760 u97 97) u100 100),(R u56 Z2812 56),Z3953⟩,⟨Z814,(R u101 Z2000 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z814⟩,⟨(R u21 Z1083 21),(R Z2271 u100 100),Z3613,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1169 85),Z2347,Z3665⟩,⟨Z401,Z1440,Z2579,Z3864⟩,⟨(R u91 Z554 91),(R u36 Z1831 36),(R u57 Z2928 57),Z4032⟩,⟨Z923,(R u121 Z2093 121),Z3339,Z923⟩⟩,⟨⟨(R u65 Z70 65),Z1220,Z2370,Z3724⟩,⟨(R u65 Z447 65),Z1546,Z2639,Z3886⟩,⟨Z603,(R u37 Z1910 37),(R (R Z3099 u122 122) u123 123),Z4131⟩,⟨(R u91 Z970 91),(R Z2166 u122 122),Z3446,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1312 u28 28) u58 58),Z2413,Z3774⟩,⟨Z478,(R u36 Z1724 36),(R u56 Z2767 56),Z3930⟩,⟨(R (R Z692 u16 16) u30 30),(R u37 Z1970 37),(R (R Z3183 u30 30) u58 58),(R (R Z692 u16 16) u30 30)⟩,⟨Z1038,(R Z2221 u123 123),Z3515,Z1038⟩⟩,⟨⟨Z178,(R u91 Z1381 91),Z2483,Z3826⟩,⟨Z502,(R u36 Z1771 36),(R u63 Z2824 63),(R (R Z3963 u15 15) u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),(R u56 Z2019 56),Z3302,(R (R Z824 u79 79) u96 96)⟩,⟨(R u85 Z1107 85),(R u101 Z2320 101),Z3617,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1187 32),Z2353,Z3680⟩,⟨(R u1 Z408 1),(R u85 Z1482 85),(R Z2589 u122 122),Z3874⟩,⟨Z567,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2941 121),Z4042⟩,⟨Z929,(R u121 Z2106 121),Z3415,Z929⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1242 57),Z2375,Z3749⟩,⟨Z460,Z1553,(R Z2645 u123 123),Z3900⟩,⟨Z613,(R u101 Z1933 101),(R u63 (R u57 Z3106 57) 63),Z4139⟩,⟨(R Z985 u81 81),Z2170,Z3491,(R Z985 u81 81)⟩⟩,⟨⟨(R u36 Z150 36),Z1326,Z2437,Z3780⟩,⟨Z486,Z1729,Z2771,Z3937⟩,⟨Z709,Z1983,Z3193,Z709⟩,⟨(R u85 Z1060 85),Z2253,Z3543,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z191 u100 100),(R (R u91 Z1391 91) u123 123),Z2488,Z3830⟩,⟨Z506,Z1782,(R u56 Z2863 56),(R (R Z3972 u15 15) u79 79)⟩,⟨Z894,(R u56 (R u36 Z2028 36) 56),Z3317,Z894⟩,⟨(R u85 Z1112 85),Z2332,Z3635,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u56 Z1195 56),Z2359,Z3712⟩,⟨(R u1 Z421 1),(R u85 Z1493 85),Z2594,Z3878⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1889 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4116⟩,⟨Z936,(R (R Z2138 u44 44) u58 58),Z3427,Z936⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),(R u63 Z2385 63),Z3759⟩,⟨Z469,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2682,Z3910⟩,⟨Z617,(R u101 Z1938 101),(R u63 (R u57 Z3118 57) 63),Z4151⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R Z2193 u44 44) u59 59),Z3501,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1337 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3786⟩,⟨Z492,Z1756,(R (R Z2802 u117 117) u120 120),Z3944⟩,⟨Z720,(R u101 Z1995 101),(R Z3207 u122 122),Z720⟩,⟨Z1076,Z2261,Z3566,Z1076⟩⟩,⟨⟨Z290,(R u91 Z1423 91),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3835⟩,⟨Z521,Z1808,(R (R u56 Z2883 56) u64 64),(R (R Z3979 u15 15) u79 79)⟩,⟨Z899,Z2052,Z3322,Z899⟩,⟨(R u21 Z1140 21),Z2339,Z3652,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1159 85),Z2344,Z3660⟩,⟨Z391,Z1434,(R (R Z2563 u52 52) u58 58),Z3861⟩,⟨(R u91 Z546 91),(R u36 Z1819 36),(R u57 Z2925 57),Z4026⟩,⟨(R Z908 u17 17),(R u57 Z2074 57),Z3331,(R Z908 u17 17)⟩⟩,⟨⟨(R u65 Z67 65),(R u56 Z1201 56),Z2367,Z3719⟩,⟨(R u65 Z441 65),Z1543,(R (R Z2619 u52 52) u59 59),Z3883⟩,⟨Z597,(R u37 Z1906 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4125⟩,⟨(R (R Z962 u17 17) u27 27),Z2152,Z3436,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u65 Z126 65),Z1296,(R u63 Z2399 63),Z3764⟩,⟨Z474,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R u56 Z2764 56),Z3922⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1960 37),(R (R Z3179 u58 58) u64 64),(R (R Z665 u69 69) u79 79)⟩,⟨Z1025,(R Z2217 u123 123),Z3510,Z1025⟩⟩,⟨⟨Z162,(R u91 Z1370 91),Z2478,Z3816⟩,⟨Z499,(R (R Z1761 u97 97) u100 100),(R u63 (R u56 Z2814 56) 63),Z3954⟩,⟨Z816,Z2011,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z816⟩,⟨(R u85 Z1103 85),Z2276,Z3614,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1170 85),Z2348,Z3666⟩,⟨Z402,(R u21 Z1461 21),Z2583,Z3866⟩,⟨(R u91 Z558 91),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4039⟩,⟨Z924,(R u121 Z2096 121),Z3341,Z924⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1230 u96 96) u120 120),Z2371,Z3742⟩,⟨(R u65 Z450 65),(R Z1547 u96 96),(R Z2641 u123 123),Z3895⟩,⟨Z604,(R u37 Z1911 37),(R (R Z3100 u122 122) u123 123),Z4133⟩,⟨(R u91 Z971 91),(R Z2167 u122 122),Z3447,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1313 u30 30) u58 58),(R (R Z2432 u79 79) u127 127),Z3775⟩,⟨Z479,(R u36 Z1726 36),(R u56 Z2768 56),Z3931⟩,⟨(R (R Z694 u16 16) u30 30),(R u37 Z1971 37),(R (R (R Z3184 u30 30) u58 58) u64 64),(R (R Z694 u16 16) u30 30)⟩,⟨Z1039,(R Z2222 u123 123),Z3521,Z1039⟩⟩,⟨⟨Z181,(R u91 Z1384 91),Z2484,Z3827⟩,⟨Z503,(R u36 Z1773 36),Z2851,(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R Z826 u79 79) u96 96),(R u36 Z2022 36),(R (R (R Z3312 u96 96) u120 120) u127 127),(R (R Z826 u79 79) u96 96)⟩,⟨(R u85 Z1108 85),Z2325,Z3618,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1189 56),Z2354,Z3707⟩,⟨(R u1 Z414 1),(R u85 Z1487 85),(R Z2591 u122 122),Z3875⟩,⟨(R (R Z586 u16 16) u28 28),(R u37 Z1873 37),(R u121 Z2942 121),Z4047⟩,⟨(R Z930 u81 81),(R Z2112 u97 97),Z3417,(R Z930 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1245 57),Z2376,Z3752⟩,⟨Z462,(R u63 (R u32 Z1557 32) 63),(R Z2646 u123 123),Z3907⟩,⟨Z614,(R u101 Z1934 101),(R u57 Z3111 57),Z4141⟩,⟨Z989,Z2181,Z3495,Z989⟩⟩,⟨⟨(R u36 Z151 36),Z1328,(R (R Z2456 u44 44) u64 64),Z3782⟩,⟨Z488,Z1732,(R Z2778 u53 53),Z3938⟩,⟨Z717,(R u101 Z1985 101),Z3198,Z717⟩,⟨(R u85 Z1062 85),Z2255,Z3560,(R u85 Z1062 85)⟩⟩,⟨⟨Z284,(R (R u91 Z1392 91) u123 123),(R u57 Z2490 57),Z3831⟩,⟨Z507,Z1783,(R u56 Z2875 56),(R (R Z3973 u15 15) u79 79)⟩,⟨Z896,(R u56 (R u36 Z2030 36) 56),Z3318,Z896⟩,⟨(R u21 Z1130 21),Z2333,Z3639,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1196 32),Z2361,Z3713⟩,⟨Z429,Z1496,Z2613,Z3879⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1891 101),Z3052,Z4117⟩,⟨Z943,(R (R Z2140 u44 44) u58 58),Z3430,Z943⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),Z2387,Z3760⟩,⟨Z470,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2688,Z3911⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1939 101),(R u121 Z3137 121),Z4152⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2194 u44 44) u59 59),Z3505,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z158,(R Z1338 u122 122),Z2464,Z3787⟩,⟨Z495,Z1757,(R (R Z2803 u117 117) u120 120),Z3950⟩,⟨Z721,(R u101 Z1996 101),(R Z3209 u122 122),Z721⟩,⟨(R u21 Z1077 21),Z2262,Z3568,(R u21 Z1077 21)⟩⟩,⟨⟨Z291,(R u91 Z1424 91),Z2541,Z3854⟩,⟨(R (R Z533 u15 15) u27 27),Z1810,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4017⟩,⟨Z901,(R (R Z2058 u100 100) u120 120),Z3323,Z901⟩,⟨(R u21 Z1142 21),Z2340,Z3653,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),Z2345,Z3661⟩,⟨Z396,Z1435,(R (R Z2565 u52 52) u58 58),Z3862⟩,⟨Z547,(R u36 Z1822 36),(R u57 Z2926 57),Z4027⟩,⟨Z920,(R u57 Z2076 57),Z3333,Z920⟩⟩,⟨⟨(R u65 Z68 65),(R u56 (R u32 Z1202 32) 56),Z2368,Z3721⟩,⟨(R u65 Z443 65),Z1544,Z2630,Z3884⟩,⟨Z598,(R u37 Z1907 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4126⟩,⟨(R u91 Z967 91),Z2156,Z3437,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2404 u15 15),Z3769⟩,⟨Z475,Z1712,(R u56 Z2765 56),Z3923⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1961 37),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z670 u69 69) u79 79)⟩,⟨Z1036,(R Z2219 u123 123),Z3512,Z1036⟩⟩,⟨⟨Z173,(R u91 Z1372 91),Z2480,Z3817⟩,⟨Z500,Z1765,(R u63 (R u56 Z2815 56) 63),Z3958⟩,⟨Z818,(R u36 Z2016 36),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z818⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),Z3615,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1171 85),Z2351,Z3668⟩,⟨Z403,(R u85 Z1475 85),Z2586,Z3868⟩,⟨(R Z560 u79 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2939 121),Z4040⟩,⟨Z925,(R u121 Z2100 121),Z3357,Z925⟩⟩,⟨⟨Z87,(R (R Z1232 u96 96) u120 120),Z2372,Z3746⟩,⟨Z455,(R Z1548 u96 96),(R Z2642 u123 123),Z3896⟩,⟨Z609,(R u37 Z1913 37),(R (R Z3101 u122 122) u123 123),Z4134⟩,⟨(R u91 Z980 91),(R Z2168 u122 122),Z3458,(R u91 Z980 91)⟩⟩,⟨⟨Z141,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2434 u79 79) u127 127),Z3776⟩,⟨Z480,(R u36 Z1727 36),(R u56 Z2769 56),Z3932⟩,⟨Z698,(R u37 Z1972 37),Z3186,Z698⟩,⟨Z1040,Z2250,Z3524,Z1040⟩⟩,⟨⟨Z184,(R (R u91 Z1389 91) u123 123),Z2486,Z3828⟩,⟨Z504,(R u36 Z1774 36),(R (R (R Z2856 u117 117) u120 120) u127 127),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R Z827 u79 79) u96 96),(R u56 (R u36 Z2023 36) 56),(R (R (R Z3314 u96 96) u120 120) u127 127),(R (R Z827 u79 79) u96 96)⟩,⟨(R u85 Z1109 85),Z2329,Z3619,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u56 (R u32 Z1191 32) 56),Z2355,Z3708⟩,⟨(R u1 Z417 1),(R u85 Z1488 85),(R Z2592 u122 122),Z3876⟩,⟨(R (R Z587 u16 16) u44 44),(R u37 Z1875 37),(R u121 Z2943 121),Z4114⟩,⟨(R Z932 u81 81),Z2117,Z3420,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1256 u17 17) u27 27),Z2382,Z3756⟩,⟨Z463,(R u63 (R u32 Z1562 32) 63),Z2675,Z3908⟩,⟨Z615,(R u101 Z1936 101),(R u57 Z3112 57),Z4145⟩,⟨Z990,Z2188,Z3496,Z990⟩⟩,⟨⟨Z155,Z1331,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3783⟩,⟨Z489,(R Z1737 u33 33),Z2796,(R (R Z3940 u15 15) u79 79)⟩,⟨Z718,(R u101 Z1986 101),Z3200,Z718⟩,⟨(R u85 Z1066 85),Z2256,Z3563,(R u85 Z1066 85)⟩⟩,⟨⟨Z285,(R (R u91 Z1393 91) u123 123),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3832⟩,⟨Z512,Z1785,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z3974 u15 15) u79 79)⟩,⟨Z897,(R u56 Z2031 56),Z3319,Z897⟩,⟨(R u21 Z1131 21),Z2335,Z3641,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u56 (R u32 Z1197 32) 56),Z2362,Z3715⟩,⟨(R u65 Z434 65),Z1532,(R (R Z2615 u52 52) u59 59),Z3880⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1895 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4121⟩,⟨Z946,(R (R Z2141 u44 44) u58 58),Z3432,Z946⟩⟩,⟨⟨(R u65 Z116 65),(R u121 (R u91 Z1274 91) 121),(R u63 Z2388 63),Z3761⟩,⟨Z471,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R (R Z2696 u100 100) u120 120),Z3915⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1941 101),(R u121 Z3138 121),Z4165⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3506,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1339 u122 122),Z2465,Z3789⟩,⟨Z496,Z1758,Z2806,Z3951⟩,⟨Z722,(R u101 Z1997 101),(R Z3210 u122 122),Z722⟩,⟨(R u21 Z1080 21),Z2265,Z3569,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u91 Z1428 91),Z2551,Z3858⟩,⟨(R (R Z538 u15 15) u27 27),Z1811,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4023⟩,⟨Z903,Z2064,Z3325,Z903⟩,⟨(R u21 Z1144 21),Z2341,Z3654,(R u21 Z1144 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

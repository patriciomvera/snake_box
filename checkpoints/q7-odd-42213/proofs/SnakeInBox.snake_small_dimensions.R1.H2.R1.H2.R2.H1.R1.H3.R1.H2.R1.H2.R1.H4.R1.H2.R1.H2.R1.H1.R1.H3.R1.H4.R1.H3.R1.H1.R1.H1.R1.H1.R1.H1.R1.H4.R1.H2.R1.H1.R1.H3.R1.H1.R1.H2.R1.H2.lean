import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2751911 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564735) (lf 8523735143) (lf 1597603)) (node (lf 46732801122323) (lf 12175328519692063703106) (lf 1153060608667254972) (lf 117661971955796)) (node (lf 56628003282983) (lf 14765695186) (lf 3506485) (lf 56628003282983)) (node (lf 401425) (lf 59930162274341) (lf 3211631) (lf 401425))) (node (node (lf 2483200005) (lf 1597507) (lf 1657385143260479536) (lf 16912449571)) (node (lf 14429642899) (lf 7315628109) (lf 1148555359906676926) (lf 15301640288)) (node (lf 10920940888539839889416) (lf 14832853203) (lf 3178821) (lf 10920940888539839889416)) (node (lf 1387141674136125476) (lf 13208364209916567142438) (lf 3244411) (lf 1387141674136125476))) (node (node (lf 11208351879) (lf 14295801989) (lf 1728691) (lf 139649252048936)) (node (lf 1564823) (lf 16040730831) (lf 3514795) (lf 138553901154406)) (node (lf 3288702989) (lf 68725718556701) (lf 3473749) (lf 3288702989)) (node (lf 136901614280873) (lf 136904835916005) (lf 229392) (lf 136901614280873))) (node (node (lf 15944059559941) (lf 127008023109831) (lf 17114816731) (lf 14362894422)) (node (lf 55528088969221) (lf 6107619411) (lf 3309861) (lf 55528088969221)) (node (lf 7449468967) (lf 14967070935) (lf 3490145) (lf 7449468967)) (node (lf 8389107771) (lf 1925347) (lf 548892) (lf 8389107771)))) (node (node (node (lf 1335429) (lf 1040447) (lf 8523735087) (lf 14362632278)) (node (lf 46732801122309) (lf 1695939) (lf 1720444884832075838) (lf 15772319828)) (node (lf 6912598055) (lf 47834326425623) (lf 3424567) (lf 6912598055)) (node (lf 1466419) (lf 130307766132933) (lf 3375473) (lf 1466419))) (node (node (lf 13221568645) (lf 811075) (lf 1007715) (lf 98967321215016)) (node (lf 12416376969) (lf 14832738501) (lf 17249042680) (lf 2031712)) (node (lf 8560118005452542083208) (lf 1810525) (lf 3211591) (lf 8560118005452542083208)) (node (lf 846777897163571364) (lf 127008828350631) (lf 3416479) (lf 846777897163571364))) (node (node (lf 7305658333200028598407) (lf 125908377182341) (lf 17181909176) (lf 117659824472116)) (node (lf 319523) (lf 16040845519) (lf 3293453) (lf 16912449643)) (node (lf 11879686309) (lf 121510666338508) (lf 3408215) (lf 11879686309)) (node (lf 4228358203) (lf 15638257833) (lf 548880) (lf 4228358203))) (node (node (lf 11745222791) (lf 13356277897) (lf 1711436586065690716) (lf 15302418532)) (node (lf 88255274414894044026257412) (lf 14295916691) (lf 3457321) (lf 88255274414894044026257412)) (node (lf 16040452263) (lf 17114587351) (lf 3375461) (lf 16040452263)) (node (lf 4094074909) (lf 7315693645) (lf 15301640220) (lf 4094074909)))) (node (node (node (lf 1335443) (lf 17114325179) (lf 140203773452463) (lf 15302156388)) (node (lf 5838659603) (lf 1925339) (lf 141304358985967) (lf 14362083414)) (node (lf 127004935774343) (lf 122060220809414) (lf 3359035) (lf 127004935774343)) (node (lf 417811) (lf 1044961022799544484) (lf 3482023) (lf 417811))) (node (node (lf 1543577607) (lf 1859779) (lf 811059) (lf 117659019165736)) (node (lf 14698111123) (lf 5436465223) (lf 3227907) (lf 15301697636)) (node (lf 1417379) (lf 68725718605853) (lf 3195211) (lf 1417379)) (node (lf 103366442524836) (lf 1044962122311188646) (lf 3539325) (lf 103366442524836))) (node (node (lf 1188959098322862084) (lf 12027664488512300269574) (lf 8523849851) (lf 12080472116)) (node (lf 1368227) (lf 6510223437) (lf 3178773) (lf 16913465468)) (node (lf 15906218149) (lf 69825498701915) (lf 3539287) (lf 15906218149)) (node (lf 8254906427) (lf 16712016041) (lf 15435874320) (lf 8254906427))) (node (node (lf 10035389090457605734408) (lf 127557309087940) (lf 141304224653533) (lf 1925187)) (node (lf 125906229502117) (lf 8043744303020015894674) (lf 3195179) (lf 125906229502117)) (node (lf 1450033) (lf 1585320401457348688) (lf 3539301) (lf 1450033)) (node (lf 8389107741) (lf 68726792429645) (lf 16912449564) (lf 8389107741)))) (node (node (node (lf 1409359877) (lf 21475344444) (lf 1076488969238724782) (lf 1335403)) (node (lf 14429642899) (lf 7315529805) (lf 140203773386943) (lf 15772336214)) (node (lf 1384489) (lf 999917328870719638) (lf 3473729) (lf 1384489)) (node (lf 1482805) (lf 61029942616135) (lf 3252619) (lf 1482805))) (node (node (lf 4764917767) (lf 11953940561512599404548) (lf 2056403) (lf 11275165736)) (node (lf 51129237020685) (lf 5302181903) (lf 3326211) (lf 139653278580836)) (node (lf 1925295) (lf 68725987057741) (lf 3342667) (lf 1925295)) (node (lf 170427658059798) (lf 7047274597) (lf 3441023) (lf 170427658059798))) (node (node (lf 11342520455) (lf 13893165191) (lf 8523833403) (lf 139650057355316)) (node (lf 29140078370853) (lf 1728595) (lf 3490077) (lf 29140078370853)) (node (lf 3288719399) (lf 69825364451415) (lf 3375457) (lf 3288719399)) (node (lf 9224227824150620029082) (lf 876643) (lf 17046683664) (lf 9224227824150620029082))) (node (node (lf 12013756563) (lf 127557309071496) (lf 1153060609606910172) (lf 16912449603)) (node (lf 8412490009117514285188) (lf 1531274456545771540) (lf 3375413) (lf 8412490009117514285188)) (node (lf 401453) (lf 106993846205060452603936802) (lf 3457383) (lf 401453)) (node (lf 139100906021045) (lf 139104127393965) (lf 12080021539) (lf 139100906021045))))) (node (node (node (node (lf 155653) (lf 516155) (lf 7449927759) (lf 14227767331)) (node (lf 29139004465157) (lf 1695949) (lf 2089087) (lf 14227865684)) (node (lf 2751782919) (lf 14295908548) (lf 3522869) (lf 2751782919)) (node (lf 11879694508) (lf 13134568226422340206660) (lf 3244399) (lf 11879694508))) (node (node (lf 4630683653) (lf 565315) (lf 1657385143260282928) (lf 16912769148)) (node (lf 14429642887) (lf 14027432133) (lf 141304359002361) (lf 15435874400)) (node (lf 10920940892388331929608) (lf 16846135515) (lf 3227973) (lf 10920940892388331929608)) (node (lf 1387141674136125460) (lf 13208364209366475784230) (lf 3342715) (lf 1387141674136125460))) (node (node (lf 11208417415) (lf 15369543813) (lf 137454121795762) (lf 12080144436)) (node (lf 1826967) (lf 14966972615) (lf 3547567) (lf 139653412798566)) (node (lf 4094009381) (lf 105181121531399715726917660) (lf 3490133) (lf 4094009381)) (node (lf 16711622837) (lf 15638257893) (lf 286736) (lf 16711622837))) (node (node (lf 24740957921293) (lf 127008023044231) (lf 17114816699) (lf 786499)) (node (lf 55528894341157) (lf 5839151123) (lf 3375401) (lf 55528894341157)) (node (lf 7449600047) (lf 17114587355) (lf 3514795) (lf 7449600047)) (node (lf 68723570860085) (lf 2056427) (lf 14227767324) (lf 68723570860085)))) (node (node (node (lf 1597573) (lf 8523341871) (lf 69826438291535) (lf 786467)) (node (lf 10182836931262867980292) (lf 1794255) (lf 1720444884831944766) (lf 16644735060)) (node (lf 6912532487) (lf 1540282755446358086) (lf 3473719) (lf 6912532487)) (node (lf 434227) (lf 128108474179749) (lf 3408241) (lf 434227))) (node (node (lf 13221798021) (lf 1614019) (lf 1007699) (lf 11274838056)) (node (lf 12349259912) (lf 15906480325) (lf 3162371) (lf 16912449632)) (node (lf 8560118009301034107016) (lf 53332555817045) (lf 3227975) (lf 8560118009301034107016)) (node (lf 103366442524850) (lf 131407143297191) (lf 3441021) (lf 103366442524850))) (node (node (lf 1122313) (lf 1630279) (lf 16712007864) (lf 12080382004)) (node (lf 417827) (lf 16040714383) (lf 3457297) (lf 16913358972)) (node (lf 12685025453) (lf 138553297944780) (lf 3424599) (lf 12685025453)) (node (lf 4094124083) (lf 16712016101) (lf 14362001424) (lf 4094124083))) (node (node (lf 113261375774854) (lf 15637995657) (lf 1711436586065690684) (lf 15435874371)) (node (lf 99517413531813) (lf 14698602707) (lf 3506473) (lf 99517413531813)) (node (lf 16040583343) (lf 17114587343) (lf 3391845) (lf 16040583343)) (node (lf 8389107765) (lf 7315693613) (lf 15435874332) (lf 8389107765)))) (node (node (node (lf 1597587) (lf 17114325167) (lf 131407143362735) (lf 15435874339)) (node (lf 5838659591) (lf 1053962173398220994) (lf 141304358887647) (lf 125358687682646)) (node (lf 783718705347707014) (lf 122060220809366) (lf 3375425) (lf 783718705347707014)) (node (lf 12550840499) (lf 1062975421309026468) (lf 3539313) (lf 12550840499))) (node (node (lf 2617319431) (lf 1613893) (lf 679987) (lf 11275075624)) (node (lf 14698373275) (lf 6376005711) (lf 3252619) (lf 15772450916)) (node (lf 1925293) (lf 53332555767885) (lf 3244363) (lf 1925293)) (node (lf 4228177943) (lf 1071984270166769830) (lf 3359103) (lf 4228177943))) (node (node (lf 1188972292462395396) (lf 12027736546106338197510) (lf 8389615707) (lf 15772057652)) (node (lf 1466531) (lf 53331750395921) (lf 3277079) (lf 17047683198)) (node (lf 15906349229) (lf 53332690001999) (lf 3277149) (lf 15906349229)) (node (lf 94905178124558541550665754) (lf 1925227) (lf 1925136) (lf 94905178124558541550665754))) (node (node (lf 1543675923) (lf 114362498449544) (lf 141304224653501) (lf 1597547)) (node (lf 125905692565637) (lf 1744981) (lf 3244331) (lf 125905692565637)) (node (lf 3288719401) (lf 193520556818512) (lf 3359079) (lf 3288719401)) (node (lf 68723570810925) (lf 110016824868412175078228012) (lf 17046683676) (lf 68723570810925)))) (node (node (node (lf 2483101701) (lf 175926021685296) (lf 1144045712696787118) (lf 1925283)) (node (lf 1237127) (lf 6241755205) (lf 1153061709118554334) (lf 16644751446)) (node (lf 26940786663461) (lf 6376104027) (lf 3506497) (lf 26940786663461)) (node (lf 33538661834773) (lf 13208364209916567371846) (lf 3449251) (lf 33538661834773))) (node (node (lf 4765048839) (lf 14295867589) (lf 2056371) (lf 15771959336)) (node (lf 10478164998020038606868) (lf 7449862223) (lf 3350935) (lf 15435915366)) (node (lf 1925307) (lf 53332555702301) (lf 3375445) (lf 1925307)) (node (lf 170428463366166) (lf 57731273498665) (lf 3473791) (lf 170428463366166))) (node (node (lf 11342520453) (lf 15503909063) (lf 114248139091603012690067514) (lf 14227767363)) (node (lf 55528357437477) (lf 5839167571) (lf 3522845) (lf 55528357437477)) (node (lf 4228259887) (lf 69825364418639) (lf 3408225) (lf 4228259887)) (node (lf 1548349) (lf 1007723) (lf 286748) (lf 1548349))) (node (node (lf 14161240211) (lf 745549) (lf 1153060609606910140) (lf 16913031292)) (node (lf 8412526037914533249156) (lf 1531270608053633044) (lf 3391797) (lf 8412526037914533249156)) (node (lf 3288670225) (lf 15504023779) (lf 3506535) (lf 3288670225)) (node (lf 139100905971885) (lf 1067481769849749676) (lf 12080930868) (lf 139100905971885))))) (node (node (node (node (lf 9518817198302440767492) (lf 8523341883) (lf 7449927727) (lf 14228414548)) (node (lf 46731190509573) (lf 1679555) (lf 69826438225983) (lf 125358553464916)) (node (lf 6912548903) (lf 14765695172) (lf 3359031) (lf 6912548903)) (node (lf 11879694504) (lf 13134568226422340206628) (lf 3285391) (lf 11879694504))) (node (node (lf 4630814725) (lf 581699) (lf 1657385142991847472) (lf 17046683683)) (node (lf 1237129) (lf 14832771277) (lf 17249059068) (lf 876640)) (node (lf 10920940892388331913224) (lf 14698569883) (lf 3260741) (lf 10920940892388331913224)) (node (lf 1387137825643986964) (lf 131407277777095) (lf 3375485) (lf 1387137825643986964))) (node (node (lf 13355901063) (lf 117111747289221) (lf 141303956185273) (lf 13087703092)) (node (lf 999903581216882830) (lf 16040714439) (lf 3383707) (lf 2031723)) (node (lf 7315234853) (lf 139103053766869) (lf 3539285) (lf 7315234853)) (node (lf 16711622825) (lf 16712016103) (lf 11274616848) (lf 16711622825))) (node (node (lf 9887797121270329483268) (lf 8486466157489704943750) (lf 2072701) (lf 1597536)) (node (lf 55528894275589) (lf 14430150867) (lf 3408169) (lf 55528894275589)) (node (lf 11879702695) (lf 140202699579599) (lf 3539297) (lf 11879702695)) (node (lf 68723570860061) (lf 1941613) (lf 14362001436) (lf 68723570860061)))) (node (node (node (lf 1335431) (lf 8523341883) (lf 110621361574202983892762670) (lf 1335392)) (node (lf 10182981046450943836164) (lf 1925327) (lf 1720444884026638398) (lf 138552693194836)) (node (lf 96218610196615) (lf 1540282755446358038) (lf 3506487) (lf 96218610196615)) (node (lf 3557187603) (lf 1062977070778040516) (lf 3441009) (lf 3557187603))) (node (node (lf 882795696314450053) (lf 1630403) (lf 1007667) (lf 13087604776)) (node (lf 1269787) (lf 15906611405) (lf 3187075) (lf 17046683744)) (node (lf 10994736881380318609442) (lf 68725987057755) (lf 3293511) (lf 10994736881380318609442)) (node (lf 101167217918116) (lf 1071984270166999238) (lf 3473789) (lf 101167217918116))) (node (node (lf 22541129293831) (lf 56630687948871) (lf 140754200363192) (lf 125356405981236)) (node (lf 811043) (lf 1712209) (lf 3522833) (lf 17046683755)) (node (lf 15906250925) (lf 1826911) (lf 3473751) (lf 15906250925)) (node (lf 8254890043) (lf 136904835899561) (lf 786448) (lf 8254890043))) (node (node (lf 10035389090457605750796) (lf 14027366537) (lf 1711436586065559612) (lf 15436636262)) (node (lf 99517145063557) (lf 14430134419) (lf 3522857) (lf 99517145063557)) (node (lf 16040452239) (lf 1585320401457348688) (lf 3424613) (lf 16040452239)) (node (lf 4094009373) (lf 8389501005) (lf 876572) (lf 4094009373)))) (node (node (node (lf 873787397950718084) (lf 139650796044462) (lf 140203773255855) (lf 15436374118)) (node (lf 1252047976952643590) (lf 1679437) (lf 141304358887615) (lf 126458199326806)) (node (lf 1035920284480454790) (lf 118211594469526) (lf 3408193) (lf 1035920284480454790)) (node (lf 12148170899) (lf 1062977070777794724) (lf 3359091) (lf 12148170899))) (node (node (lf 4764803079) (lf 55531042086981) (lf 1666398938913718322) (lf 125355600674856)) (node (lf 119859250946194) (lf 6375989319) (lf 3260675) (lf 16644866148)) (node (lf 1433763) (lf 68725987057749) (lf 3260747) (lf 1433763)) (node (lf 170428463464486) (lf 1071983720075411622) (lf 3383707) (lf 170428463464486))) (node (node (lf 11342520455) (lf 14430101703) (lf 8389615675) (lf 16644472884)) (node (lf 1859747) (lf 6510223377) (lf 3162395) (lf 139654889193596)) (node (lf 15906218125) (lf 69825498701911) (lf 3211615) (lf 15906218125)) (node (lf 12819341499) (lf 893035) (lf 2031632) (lf 12819341499))) (node (node (lf 82814444134824463330082835) (lf 127556637982856) (lf 141304224522429) (lf 2031683)) (node (lf 125906229436549) (lf 51132995510293) (lf 3309867) (lf 125906229436549)) (node (lf 401455) (lf 193520556802128) (lf 3408231) (lf 401455)) (node (lf 68723570810909) (lf 139104127590605) (lf 11274616867) (lf 68723570810909)))) (node (node (node (lf 4630585349) (lf 21475344432) (lf 7449976881) (lf 2031651)) (node (lf 1761431) (lf 7315497029) (lf 1153061709118554302) (lf 138552827412566)) (node (lf 10920688686960707141640) (lf 8255152219) (lf 3522881) (lf 10920688686960707141640)) (node (lf 29140480991253) (lf 13208364209916567371814) (lf 3187075) (lf 29140480991253))) (node (node (lf 11208302727) (lf 15369609413) (lf 1859795) (lf 16644374568)) (node (lf 10478164998020038557708) (lf 14027448519) (lf 3416479) (lf 15772467302)) (node (lf 1053944579064430754) (lf 68725987057693) (lf 3391829) (lf 1053944579064430754)) (node (lf 1396149972701069334) (lf 7047274537) (lf 3506559) (lf 1396149972701069334))) (node (node (lf 1122437) (lf 14430036103) (lf 17114833147) (lf 14228676692)) (node (lf 29139809902597) (lf 6107603027) (lf 3178789) (lf 29139809902597)) (node (lf 7449485359) (lf 12913288357382577635406) (lf 3440993) (lf 7449485359)) (node (lf 4094124085) (lf 1941739) (lf 11274616860) (lf 4094124085))) (node (node (lf 29139004465171) (lf 647235) (lf 1153060609606779068) (lf 17046683715)) (node (lf 1368103) (lf 12544200348022960848916) (lf 3424565) (lf 1368103)) (node (lf 401449) (lf 1876069) (lf 3539303) (lf 401449)) (node (lf 103916332548268) (lf 1135037413930401964) (lf 548899) (lf 103916332548268))))) (node (node (node (node (lf 1106053) (lf 516143) (lf 8523735119) (lf 14362001443)) (node (lf 46732801187861) (lf 1794253) (lf 1720444884832075870) (lf 126458065109076)) (node (lf 56627600613383) (lf 1761367) (lf 3408183) (lf 56627600613383)) (node (lf 11879678120) (lf 13134550210374361710628) (lf 3342703) (lf 11879678120))) (node (node (lf 11074084997) (lf 680003) (lf 1657384043480219696) (lf 17046986878)) (node (lf 1515671) (lf 15906513101) (lf 17249059064) (lf 1925216)) (node (lf 8560081976655523119240) (lf 9224371956933029675162) (lf 3342661) (lf 8560081976655523119240)) (node (lf 1387141674136010772) (lf 128108608413863) (lf 3391869) (lf 1387141674136010772))) (node (node (lf 13356032135) (lf 125907840311429) (lf 17181909224) (lf 116560312827956)) (node (lf 303139) (lf 13893165199) (lf 3178761) (lf 2031851)) (node (lf 7315365933) (lf 139103053717709) (lf 3359063) (lf 7315365933)) (node (lf 136351858458792) (lf 136904835915945) (lf 12080021520) (lf 136351858458792))) (node (node (lf 13691617421) (lf 14027382981) (lf 68727731888189) (lf 15301640259)) (node (lf 88255274378863047984037892) (lf 14698586323) (lf 3424553) (lf 88255274378863047984037892)) (node (lf 12819226791) (lf 14967038159) (lf 3342691) (lf 12819226791)) (node (lf 4094074925) (lf 8389501029) (lf 786460) (lf 4094074925)))) (node (node (node (lf 1597575) (lf 8523341871) (lf 140203773452495) (lf 15301640227)) (node (lf 1237015) (lf 1794243) (lf 14093884496544365527102) (lf 139652204838996)) (node (lf 127005338443943) (lf 1540278906820018198) (lf 3522871) (lf 127005338443943)) (node (lf 483379) (lf 1062977070778040484) (lf 3457393) (lf 483379))) (node (node (lf 1006706695) (lf 1728707) (lf 811091) (lf 116559507521576)) (node (lf 1270064576834273307) (lf 1695823) (lf 3195139) (lf 126459138850916)) (node (lf 1433773) (lf 68725718605909) (lf 3342663) (lf 1433773)) (node (lf 103366241173668) (lf 1071984270166999206) (lf 3506557) (lf 103366241173668))) (node (node (lf 22541129293829) (lf 56630687883271) (lf 2056315) (lf 126455917625396)) (node (lf 1351843) (lf 6510223439) (lf 3391763) (lf 17047576702)) (node (lf 12684992677) (lf 53332690034775) (lf 3490135) (lf 12684992677)) (node (lf 4228341787) (lf 15638241449) (lf 15301640208) (lf 4228341787))) (node (node (lf 10035389090457605750792) (lf 15637979273) (lf 1711436585126035516) (lf 876611)) (node (lf 125906229469349) (lf 14698569875) (lf 3162411) (lf 125906229469349)) (node (lf 8781505959783715618958) (lf 193520556818524) (lf 3457381) (lf 8781505959783715618958)) (node (lf 8389107757) (lf 8389500973) (lf 2031644) (lf 8389107757)))) (node (node (node (lf 1089541) (lf 175926021685296) (lf 1144045712696983758) (lf 1925155)) (node (lf 1237139) (lf 5436448837) (lf 141304358756543) (lf 14362173526)) (node (lf 1035923583015338118) (lf 122060220711062) (lf 3440961) (lf 1035923583015338118)) (node (lf 837768498751226002) (lf 1892455) (lf 3391859) (lf 837768498751226002))) (node (node (lf 2617434119) (lf 55531042021381) (lf 2056419) (lf 126455112319016)) (node (lf 51129237069845) (lf 7449731143) (lf 3293443) (lf 138553766936676)) (node (lf 1532079) (lf 53332555767837) (lf 3293515) (lf 1532079)) (node (lf 170428463464470) (lf 1908841) (lf 3408255) (lf 170428463464470))) (node (node (lf 1122439) (lf 15503843527) (lf 8523833435) (lf 138550545711156)) (node (lf 1351717) (lf 14027440332) (lf 3440925) (lf 1351717)) (node (lf 1433647) (lf 69825498701903) (lf 3318163) (lf 1433647)) (node (lf 12550824091) (lf 909419) (lf 16912449552) (lf 12550824091))) (node (node (lf 14161207443) (lf 127557309087880) (lf 139104127525053) (lf 2031811)) (node (lf 6641602578041397330052) (lf 1531274456545771588) (lf 3326251) (lf 6641602578041397330052)) (node (lf 3288703017) (lf 6913040483) (lf 3424615) (lf 3288703017)) (node (lf 68723570745373) (lf 139104127590573) (lf 11275624488) (lf 68723570745373)))) (node (node (node (lf 4630618117) (lf 21475328048) (lf 1657385143260479568) (lf 2031779)) (node (lf 14429642887) (lf 5167947789) (lf 1153061709118423230) (lf 139652339056726)) (node (lf 10920940892388331929636) (lf 14967087323) (lf 3547567) (lf 10920940892388331929636)) (node (lf 33538661720085) (lf 13208337187768711561254) (lf 3219847) (lf 33538661720085))) (node (node (lf 13355786375) (lf 15369674949) (lf 1859763) (lf 138549740404776)) (node (lf 1269911) (lf 14966989007) (lf 3449251) (lf 16644882534)) (node (lf 4094042157) (lf 68725718556749) (lf 3424597) (lf 4094042157)) (node (lf 12416622761) (lf 7047258153) (lf 3539327) (lf 12416622761))) (node (node (lf 1384585) (lf 15503777927) (lf 16980599003) (lf 14362001475)) (node (lf 55528894308389) (lf 5704933395) (lf 3227941) (lf 55528894308389)) (node (lf 4228243495) (lf 140202699612375) (lf 3473761) (lf 4228243495)) (node (lf 4094124061) (lf 1958123) (lf 12080021532) (lf 4094124061))) (node (node (lf 46731190509587) (lf 745539) (lf 1139548160517701820) (lf 17047249022)) (node (lf 3154452519) (lf 120960574963908) (lf 3473717) (lf 3154452519)) (node (lf 3288670225) (lf 57731139018789) (lf 3178861) (lf 3288670225)) (node (lf 138551150198956) (lf 1957999) (lf 1335363) (lf 138551150198956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a22dc3db08b5 0x17ba36bc24d06a6 0x166c2ae46d983d2 0x1b6e16d830c8abb) (w 0x5236ec42b0915 0x15aa36fc05700ba 0x16d42a346e18b52 0x1b962da85048dc7)) (q (w 0x156c373c5a90b4d 0x1bae1b784690dd3 0x83c376c0ff0369 0x137427980e7025a) (w 0x12ac25884ad0966 0x5b4035420f800a 0x1bbe200848889bb 0x1bc6245842d036d))) (q (q (w 0x12fc26085b90a1a 0xc32379c54b0a9e 0x10e418046f58866 0x117423c46f788f2) (w 0x1bee16d82f88df3 0x16ca37ec09d0625 0x90418146ff8b6a 0x1be625186f88e03)) (q (w 0x11360e283d10899 0x11f2381c5a90a29 0x16d42ac470588ba 0x13142ca84348e0f) (w 0x6fc0e1863c8b2b 0x1c2e2cd84fc8e13 0x1532386c59f09e1 0x14f2387c5790b22)))) (q (q (q (w 0x1c4e2ad87118b52 0x151a38ac3cf0719 0x1c1e18585478e0e 0x158238bc25b0761) (w 0x1c6e28d87198ac6 0x1c7e10d871d86e6 0xc52390c70309f5 0x166c29f472384b6)) (q (w 0x2f417e84d70e4b 0x1c9e11d82fe89af 0x1c2431481c50ca9 0x1cae22e847a8e53) (w 0x122a12ec25d062d 0x16d4289472d8412 0x1cc637285128e5f 0x6d2399c21d036a))) (q (q (w 0xf9423f47358a0a 0x16d42c447378652 0x1cee1e8844a8e73 0x14da26cc4c109b1) (w 0x4b414084f50aae 0x4b425d84f68e7b 0x1cfe172830089ef 0xe1a3a0c6dd0615)) (q (w 0xda437e47438862 0x9d415182768e8b 0x1d262d484fa8e8f 0x19de30f86770029) (w 0x1d2e2a185630a01 0x1d3e17d874d834a 0x16442a047518316 0xe1c17d87538ade))))) (q (q (q (q (w 0x1cbe39785b28eab 0x150a3abc721043d 0x34409447598ac6 0xf94240475b819e) (w 0x15ce2da85728ebb 0x115c245475f8ad2 0xc9e22f83268ec3 0x1aa227ac4f50259)) (q (w 0x16ca3b1c633038a 0xaa414947398e72 0x1b741864765863e 0x1d9e19e80bc8dbb) (w 0x16aa3b4c7310431 0x166c2d5470b8e16 0x1c2e385846c8ed7 0x37c0be8757034d))) (q (q (w 0x1dbe1f3846e8edb 0x8ec13c82a50609 0xb9c17482930dbe 0xc8c25084a48dbf) (w 0x8ec149831f068a 0x8b436f83030602 0xc8e39081a2863f 0x1cca36fc17d043d)) (q (w 0x1a7c399c20902fa 0xe3c34947718946 0x11bc06b80df07ca 0x12f427d85a70342) (w 0xcd40f586df0a2a 0x1dc60c587710d3a 0x1d9618187650601 0xc4a3b9c38f0d09)))) (q (q (q (w 0x12823b2c2e50eca 0x1dd61b487450872 0x6d23bbc1c30c8d 0x144c10c47798412) (w 0x8243b481b48ef7 0x1c0e38185a68ed3 0x16a4272477d8432 0x68408f877f89f6)) (q (w 0x1e0606f817d077e 0x1e0e273859b0a2d 0x1e1625e8515043d 0x62c3c3c7570341) (w 0x34412b831e8f13 0x87a18fc3ab074e 0x8fc1c8478b8646 0x16e42a787408f1b))) (q (q (w 0x142428684bf0982 0x1d061048355036a 0xc2c2dc859b0a95 0x1d0421684330e5a) (w 0x117424d454b86aa 0x16e42cd85088e83 0x1e3e2cc84b08a13 0xff23c8c00509e6)) (q (w 0x1e4e1c6839102a2 0x139a3cac1fb0279 0x7e43ca47978b36 0x143c7853283f3) (w 0x1ba4236478f8502 0x1e660c581a08f2b 0xe123cdc5990a65 0xd54185479d8852)))))) (q (q (q (q (q (w 0x131626287348f3f 0x6aa39ac3f50719 0x10c40da47a183b6 0x1e960c581b48f47) (w 0x12e23d3c0df070d 0x10bc1c144b98976 0x12f429e856b05ee 0xbdc119838c8977)) (q (w 0x1ea62b1854e8ad7 0x37c08f47ab8a1a 0x8243d247ad877e 0xcdc04382f88f5f) (w 0x1ba637483748f63 0x1ece1b7871b0431 0x68a383c70706dd 0xb6c18547b583d6))) (q (q (w 0x1df63be846c8f6f 0x68c3dcc7210431 0x1ef612d86488f77 0xdba3cac79506dd) (w 0x1c0c23547bf8a8e 0x6e23e0c1eb043e 0xfbc23547c38f56 0x1f1e20e846a8f8b)) (q (w 0x68406b80df0ee5 0xf9428a84bd09f6 0x1dce0f587c1043e 0x1da23e0c3610625) (w 0xb541b947c98316 0x1f361f384688f97 0xbe23e7c7250b55 0x150c3e8c46d0856)))) (q (q (q (w 0x140425f84c10b56 0x12c400244fd89fa 0x14fc17c44b18966 0x68c2d58433097e) (w 0x3da259c4fd08da 0xa7423444bf8056 0xdd42ae84e6853b 0x13b626184ec89cf)) (q (w 0x140a287c4c30a1d 0x1e4409645038986 0x13f627e81a28a7f 0x13cc096455d885a) (w 0x1e46214838289e7 0x11ba299c5330501 0x10ac23647d38e06 0x12f429e85a705ee))) (q (q (w 0x163e2c8858e8fab 0xdd421387d78abe 0x1f6e1a684a08fb3 0x1f7635b84a30d71) (w 0x164a3d6c17d0f59 0x130e28e84270986 0x65a3efc14f0355 0x6240d7407980f2)) (q (w 0x1f861fb838e832f 0x1de43f1c42d0915 0x1f9e19982f68fcb 0x12ae25684ab0009) (w 0x13a2256c7850a79 0xcdc1b747858b22 0x1fae3e1830e8fd3 0x11b41b7844f0fb5))))) (q (q (q (q (w 0x12f426085a70ac2 0x130610f85150a36 0x15aa3edc23305ed 0x11b434983e50856) (w 0x169c29e876f08de 0x15ae2a585f28a7b 0x1dbe1aa87bf0f3d 0x1ec23dfc45d0939)) (q (w 0x17ca3f6c1e9095a 0xca418047ef8f62 0x1fce219830e8fe3 0x1556096870d0aa9) (w 0x1c360d1842d08d9 0x12f625e84fb0b4e 0x190226ac59d09a9 0x128227dc63106aa))) (q (q (w 0x140438645a78422 0x1c6c1ba47f58b5e 0x19642a587bc8fef 0x3f40e186570946) (w 0x111c1d3844b0496 0xcdc2f847bd874e 0x14142da84e28ff3 0x18c23fdc7ad0a0b)) (q (w 0x1fb42b547fd8a96 0x1a7c347817d05b6 0x1a022b5c24b0c82 0x92c3fe854b0ee2) (w 0x4e418f856b0752 0x11c068811302ce 0x111c22581c50946 0x3f43de825b074e)))) (q (q (q (w 0x1dc60bd85d68ad7 0xc7c34682db0fd9 0x44c31f816702fa 0x34434e844b038a) (w 0x15ac2f886cb008e 0xc8a3fec3a70f7a 0x5f4346821f010e 0x714053863f0eca)) (q (w 0x8b43fe82610896 0x17c40f4818b0d96 0x15ae1d387bd0ad6 0x111a3b2c1c50895) (w 0x13f22b5c3a70ad6 0x68227ec1f5010e 0x119425247b98f72 0xb9418947bd8ad6))) (q (q (w 0xdd416a85ca8ffb 0x14f42d4855b066a 0x169a29ec33503d6 0x146c10f446388c6) (w 0x169e1ba85610ac6 0x17023ffc17b043d 0x15843d8837505aa 0x150e16d83350a86)) (q (w 0xd3425082010f49 0x16bc236844f0e0e 0x7ac2a185630a1a 0xcd41d5824b01fa) (w 0x15ac3de853d05b6 0xc3a29ec3a70752 0xa4a0dec1bd0f56 0x1dca2a1c391047a))))))) (q (q (q (q (q (q (w 0xc7c0c5862f02fa 0x4e40b384a1089e 0x11c06881c50226 0x1ef41d583a9074e) (w 0xe9c225856b0a7a 0x35c1b185428ac3 0x5f43c087890d0a 0x4e418f862f0316)) (q (w 0x34407e81c50226 0x7ac29e83a9074e 0xb0c3de84970ad6 0x125e023822d0ac2) (w 0x13a423585910b59 0x7ac3c087ad085a 0x125c22544e987ce 0x59c3ba4497874e))) (q (q (w 0x34422581c50226 0xe9c3de8497008e 0x70c22544978756 0xc7e329831e8a7b) (w 0x13042a1c1f10bbd 0x5f418f8647066a 0x44c0b3854b0cb2 0x70c0e287290c92)) (q (w 0x11c12580d101fa 0x96c24b856b0756 0x1cb218fc3a70896 0x111a1d5c35508a2) (w 0x6ea18fc3a7063e 0x111a24bc21d0e62 0x13943d644c1874e 0x1e4c25f838e8ac3)))) (q (q (q (w 0xc7c35644bf87fa 0xa9c02e82788ad7 0x8f41c8838d01ee 0x192c27486a1097e) (w 0x1aac35380d101fa 0x13b408f44bf8232 0x4bc29e84be8ee7 0xe9c02380d10226)) (q (w 0xc7c08c84a30752 0x112a1d4c4c10ad6 0xea418f83a70ec6 0xea61a084fc874f) (w 0xe1225fc5b50ad1 0x13f60d284c18862 0x123e1cd8429091d 0x11ec21d81490351))) (q (q (w 0x10042434149829a 0x1d8e1a082f88ad7 0x109225fc4bf0b65 0x166c2dc45b38e72) (w 0xf041bd83b08e73 0x1dae3b5856c8eeb 0xc3a3c4c3cb0895 0xb1420d47ab8e1e)) (q (w 0x2006217839e8f7b 0x1632401c3c50895 0xe742bb84210b36 0x158c2bd839e8b1b) (w 0xe6a2a7c54f0862 0x153c0de45638852 0x166c2b641bd861e 0x15b63a983828a9f))))) (q (q (q (q (w 0x15da3a9c3e508f5 0x16442bc47398e72 0x20161f3846a8af3 0x112a2b7c5910add) (w 0x200418748078782 0x59c02181129003 0x202623d86ca82cf 0x6a201fc03f0761)) (q (w 0x10fc0d6480b887e 0x12e625c8004901b 0x1232407c13703fd 0x100410d88118e5e) (w 0x20561bb839c9027 0x6b240bc25f04ed 0x5f440947df8fbe 0x147628f851c9027))) (q (q (w 0x3e240cc45108d9 0x206e0d68303047e 0x15da40ec7390919 0x1e6c29145778b36) (w 0x1372291c2390502 0x3440b344dd8596 0x456068811482cf 0x99220bc3df082d)) (q (w 0xf7c20c4265845a 0xbc611782f08833 0x45a089c0d10225 0xf7c20d411781a2) (w 0xfee1ee83fa8837 0x3e21fec3dd07f9 0x33c07b40f9819e 0x3ee06780fa81ef)))) (q (q (q (w 0x1ef203cc1d700f1 0xf541f941d787be 0x8e6111823887e7 0x94a128c22504a1) (w 0xf5c2064253844a 0xde61ec8378881b 0x3a2073c0c701cd 0x7ec0a440e9818e)) (q (w 0x7ee063820e8293 0x12107c4b70009 0x12d400244af895e 0x1d62678074800b) (w 0x4b225ac4ef0259 0x14440e9412d89e2 0x12de298828083a7 0xa02267c5350501))) (q (q (w 0x14e414044ef8a6e 0xde62b383788503 0x116a21ac5970869 0x168422d44f18b46) (w 0x74e2da81d288b7 0x10d203ac5a900e9 0x164426544358b52 0x136e28f84da8997)) (q (w 0x12d2266c51f0999 0x167c25744b58b3a 0x4b62cf812c895f 0x137a25bc59f096d) (w 0x166429544df8b32 0x147e2c285248a23 0x133a002c5850009 0x155c26444cf8b0a)))))) (q (q (q (q (q (w 0x14962ab852c8993 0x13ba107c557041d 0xa2400a44ef8aae 0x8be11780148513) (w 0x52115c22b0029 0x88400a452b8ce6 0x8b611680148443 0x52118c2310029)) (q (w 0xa3c00a4285850a 0x14b63168014851f 0x52298c6690029 0x19ec00a45358cba) (w 0x14e633f80148a6f 0x522abc6610029 0x199400a45678cda 0x5632280148b0b))) (q (q (w 0xa4a009c0130525 0x2c14945918c02 0x3e00782928017 0x1e2149c61b0b21) (w 0x1864295407981a6 0x8862ff82208a57 0xde2118c0d50461 0x17dc2964379819a)) (q (w 0x14c630885308a5b 0x14da29ac6050a69 0x189c29c45378c46 0x155e30485568a73) (w 0x16122b3c6150acd 0x17ec00a45858c1a 0x13f606f84fc802b 0x10f423783e50725)))) (q (q (q (w 0x164618283030652 0x165e06f87430341 0x16660f481eb0be1 0x6b43ef802701f1) (w 0x1d2437085968b37 0x3c00986768b2f 0x14522cec6c70016 0xd0410f859f897a)) (q (w 0x6822d0c08703d2 0x16ac281854f0982 0xefc1f3846b0b62 0x54c23e44c181be) (w 0x6540d643fb87f6 0x100432745a381de 0x150e0f585428b53 0x135a1fdc3fb08f1))) (q (q (w 0x1b6a030c23700c2 0x15bc1c244d78de6 0x13040d0842909fe 0x10b41f380df077e) (w 0x116439644c18982 0x16d60ed821e88b3 0x1b9c1c2842908d1 0xb743c745ff8dc2)) (q (w 0x35c1c342dd85be 0x1b8417b842f0362 0x157425942df8e22 0x404083853e8967) (w 0x180622e849e8abb 0xddc20081050739 0x18261a887608c0b 0x183616782d10501))))) (q (q (q (q (w 0x205230cc3e9083d 0x1cdc213461b820a 0x12141b9462d86ea 0xf5c2104485884a) (w 0x31c08f464587aa 0x164c242465d8192 0x6440db44858aca 0x19961df86b48cc3)) (q (w 0x1d72334c3690c01 0x1c64316466d8652 0x19ce28c851b0b1e 0xe7a33dc3690621) (w 0x1cde1bb867f820a 0x1672393c3470e4d 0x6d23a1c36706c2 0x40c0dc475d885a))) (q (q (w 0x2c00785388ec3 0xb441ba478f8d9e 0x3341c2860e8f37 0x28c12e47bd818e) (w 0x1bc637f86f084bb 0x199c33c83e70705 0x1b2240fc2230452 0x20861ea83db08d6)) (q (w 0xc5a411c3db08d1 0x1154236482586ce 0x16320f2c1e5104f 0x20a621484050202) (w 0x28605080a30ced 0x28e113822305ed 0xe120cbc0d7032d 0xf54411482b87b2)))) (q (q (q (w 0xfc411a84ba9047 0x209e0f08826905b 0x2052417c039073d 0x20ba0acc15d02b2) (w 0x8040da415d806e 0xf6c1eb8486905f 0x20ce15083829063 0x20aa41ac25b0759)) (q (w 0x1e44235482b87aa 0x20de015822a8f23 0x2c009800f0a61 0x20ee17287229073) (w 0xc5a41bc0cf106d 0x155a41ec24b069a 0x1a64009800b001e 0x8743c181228aaf))) (q (q (w 0x6543ef881a8f07 0x204410e481b8e02 0x1bc637286f0907f 0xeec30d82b7073d) (w 0x20da420c10506ee 0x10dc1d74837801e 0x210e287857c886f 0x1df619e81f10ef9)) (q (w 0x21161ab835109dd 0xd461ab83510a65 0x1e3a423c4c509c5 0x1a3a3c7c6cf0026) (w 0x1bfc3f2484986d2 0x1c6c1b747e58dca 0x1cae251872a8e37 0xdba425c33506dd)))))))) (q (q (q (q (q (q (q (w 0x33c0d4484d867a 0x10ec0d6484f81a6 0xc6421e83b08877 0x144c37281b68633) (w 0x214e3eb837090a3 0xb943804855884e 0x1f4e3e9821e90af 0x1f4a42cc1ef07de)) (q (w 0xf9c19e87d383e2 0x217612d831690b7 0xd9e12a83670621 0x44a378c2090de1) (w 0x217e1d883ad02d2 0x218613b874705ad 0x218643082bf04ed 0x218e13b802904e1))) (q (q (w 0x1e0a432c105092d 0x1c4c17c4867820a 0x1062434c36f0e27 0x18043a0886b82d6) (w 0x1d4e0ed875290db 0x1082437c8430375 0x163c1c288150236 0x2056176822e8237)) (q (w 0x106a438c451090d 0x56410e48738582 0x21de01d825090eb 0x21e610381090369) (w 0xc4243dc10b0371 0xe9c1d7487d86be 0x3e21d3c483075a 0x10d42db487f847e)))) (q (q (q (w 0xe261c483fa9103 0xc3201fc03d007d 0x109a1fdc36f0a8e 0x15c117454785aa) (w 0x60416a87d89107 0x221e200848c910b 0x222621287d706e9 0xe2e015838b01f1)) (q (w 0x21fa3b5c76b08dd 0x20341c8487f8482 0x12ac29082389117 0x1ba6374846e911b) (w 0xc7e1d6831f075d 0xe32447c6e30619 0xc12448c3c106f6 0xdec18f487f90fe))) (q (q (w 0x1c3c1cd48938782 0xd2614183488e1f 0xe1244ac7390911 0x6d244bc3770772) (w 0x68a44cc0c90196 0x7ac260489b8316 0x28e19a80a2913b 0x1bce1aa82090de5)) (q (w 0x169410b87c70911 0x10d42ca85150b6e 0x8a4113818b03d6 0x1fa23e3c20908a2) (w 0x90418247e986aa 0x103c12b83ac913f 0x228e17287449143 0x68a452c23f0605))))) (q (q (q (q (w 0x54407b48a7810e 0x22ae11f85909153 0x19fa456c05f0155 0x6aa457c229044a) (w 0x71439d48b18386 0x22d61e2866a9167 0x1e9e11482230f4d 0x18023b9c7730ae1)) (q (w 0xf1422348b78946 0xc0415483029173 0x214642882188553 0x111a45dc17b0439) (w 0x1ce41cd48bd8796 0x8a411284010dde 0x22fe1e084468e73 0x18ac40f875f115d))) (q (q (w 0x22d41db881f87a2 0xef439c48b58796 0x82440e839a8e73 0x894251867d0802) (w 0xbac00748c18452 0x1d1c18a8317057e 0xec401e804304ee 0x18ac44e86429187)) (q (w 0x19e433381c50a7a 0x18ac1df87a6918b 0x14f40e286670c86 0x82424683ff1126) (w 0x15243d486e10b7a 0x1e7c1aa83c50896 0x23264398276918f 0x6da465c3c50a79)))) (q (q (q (w 0x127a466c18b0412 0x1de2435c49b10d6 0x23462be88cf8a1e 0x100439c83a3085a) (w 0x8240828229044a 0xedc1e5881e8747 0x152e082854a8e73 0x164240fc2090919)) (q (w 0x2314321823f03d6 0x19e439c844b0a7a 0x28c08f865b01ae 0x110423a81aa8b23) (w 0x10d239cc303060a 0x8fc18248d38316 0x235e174830091ab 0x112246cc2e91149))) (q (q (w 0x237632188db8386 0x112a3e2c1ef0f89 0x1e9c46e48df878e 0x199c45785750dc2) (w 0xf141e5862b0cd6 0x237622383b707a2 0x11ba470c17d0849 0x231c33548e383d6)) (q (w 0x112c0e2862b0746 0x231e3318227044a 0xedc1e288c10cd5 0x120c1aa84a5118e) (w 0x21fa460c8dd0cc6 0x22443c98151055a 0x22cc32d823f0f1a 0xdec33c86710146)))))) (q (q (q (q (q (w 0x128c331844b118a 0x231646e88c10cfa 0x1642463c1eb0341 0x15d427687110dce) (w 0x4141de88af0afa 0x19e4459862b02fa 0x230433e88dd0946 0x12b446245918cc6)) (q (w 0x5f429e864303d6 0x164433581c50c56 0x128c33c88b50896 0x12b6460867d11ba) (w 0x81c1ae80d90aa9 0x85c1b681a1104e 0x14542ad85030b5e 0x28c3ea85450eb2))) (q (q (w 0x5f4451865b066a 0x19bc2fe827d0c56 0x197c331827f0446 0x11942528483095a) (w 0x22cc0f5818b11ba 0x119445a853d0c86 0x28c16a85c88147 0xbb439140a38cc6)) (q (w 0x96c461885e84fb 0x15a43d3427f878a 0x23c1a683bf0de2 0xdec39183110cce) (w 0x18ac321827f087a 0x96c1e288b30a7a 0x19e4251867d0ce2 0x12b432f88dd0146)))) (q (q (q (w 0xe8c459862a86bb 0x128c33e835d0cd6 0x28e051867911ba 0x166a1aec37b04fd) (w 0x35c1ca43a380be 0x7c40c0821e895b 0x28e05186748aab 0xc4a2c8c2eb0f81)) (q (w 0x22a41c6459b85d6 0x11222d7c43d0722 0x9ac05545c98946 0xe8e1d180aa84d7) (w 0x14d22fec6f50371 0x1a24007800b0026 0xc4c13188148cb7 0x1cc29f4263862e))) (q (q (w 0x6d443c81b90406 0x3bc0c981a88ccf 0xa8418d82808cd7 0xc6e01580f68543) (w 0x19be04080890971 0x11e40a981d50279 0xbac43e415388fa 0x24c3b080e685d7)) (q (w 0x13d4279820f09be 0x137e0a2846e88f3 0x5b60b682cb0831 0x1d240f984df0341) (w 0xac412942cb8dce 0x1de4282865c89bf 0x8241aa86dc8de3 0x1bd61df83848dbb))))) (q (q (q (q (w 0x1c8e06380cb118d 0x1bc23d3c11d0be9 0x144c10e46f182fa 0x1ccc2fa47c18dca) (w 0x1cce06580c9038a 0x12123eac1810b85 0x32408e878309da 0xb5402f85f5018e)) (q (w 0x12c22583b70b86 0x47639980ab0faa 0x145c1e687970f4d 0x7c442d821f0c1e) (w 0x18842ed80c70192 0x1c8a1e6c7d50096 0x12162fc81eb0eae 0x1f5431083cd0a7a))) (q (q (w 0xf3608e86250946 0x121605581c30909 0x5f42fa81c50155 0x128c31083cd090a) (w 0x476305811d0c4a 0x18842e185550bb5 0x1ea436e86250946 0x16fc37285130a1a)) (q (w 0x32c06481b90a1e 0x23c04e86070c16 0x5f432e411d823a 0x1e52242c4ed079b) (w 0xe7a2aac33d03e2 0x10041ce45c38f56 0x1b7622081ac8bb7 0xf32399c0f10fc1)))) (q (q (q (w 0x19a23abc50b0f0a 0x236c30e47a78402 0x1eac251861c8f57 0x7041e685f48f57) (w 0x70628587850c3a 0x1de23eac37b1069 0x189406580c90382 0x15e42ed41c18f56)) (q (w 0x32c06487790a16 0x200c30e45db819a 0x18940e085db0c26 0x14f430e41c18f56) (w 0x18920e0c1c1076e 0x32c06484a30de2 0x1bc640e839c8bb7 0x15c23d5c3d10a79))) (q (q (w 0x183c1f38385090a 0x31c1e883cb0bea 0xedc0e08621019a 0xcd437d41c18a7a) (w 0x7060e0861c8df7 0x1c8a40ac2e91035 0x206e0e085f90e92 0x7ac0e286df0be9)) (q (w 0x145430e81c10bf2 0xa9c13c481b9036 0xa9c1c6481d871a 0x187440d844a906b) (w 0x183c27485f49037 0x32440d83cb07a2 0x13a630e81c10bf2 0x1e6a40dc11d088d))))))) (q (q (q (q (q (q (w 0x141c3d7479b8666 0x113c22e84350c4a 0x17e406680cb0192 0x111c30e44358382) (w 0xd341b7860a90b7 0x189423e88b70652 0x22643d781db0402 0x1d2437287190342)) (q (w 0xf3427284e309d6 0x7142fa885b076e 0x187406380cb0192 0xb6c0e085f9086a) (w 0x18721e6c4e90c42 0x187408e83cd0892 0x10d61e5881a879b 0x1212305c3d11035))) (q (q (w 0x182c2fa881b076e 0x11ec0ed8780890b 0x176c06580c90872 0x13a4310860b0bea) (w 0x12142b8838507ca 0x206c1db80c7019a 0x8cc18181c10bf2 0x31c2428571070e)) (q (w 0xedc1e68603019a 0x10d430740cd9036 0xbe2066c61d019a 0xd7430943cd8e96) (w 0x1eb432e860f077a 0x185c064811902fa 0x33430381c10bf2 0x17d2066c4ff0f0a)))) (q (q (q (w 0x17d41e880cd0eca 0x1d5c3d740cd819a 0x17e4064844d0bea 0x32608e83b70382) (w 0xf9437083cb0f79 0x19740ed872b09ca 0x3240be81a10c4a 0x31c065844d0bea)) (q (w 0xedc06681c10bf2 0x1c8c31040c7823a 0x3340e085f9018e 0x26413e40c79036) (w 0x31e063861c8133 0xa82064c22906f1 0xef430240cb87aa 0x4760088814819b))) (q (q (w 0x1820b9c1731051 0x5e442c4061810a 0x61409781868383 0x61e1dd861a830b) (w 0xa020b9c3bd02e5 0x20da114c32b0666 0x57429f427d8026 0x6840ad81c900e6)) (q (w 0x1e940dc811f034a 0x62c28784ed0a06 0x682150c0c7020a 0x140c150811f027e) (w 0x4fe082818b09da 0x5640b18847023d 0x5660c381050776 0x8c0ae8073041d))))) (q (q (q (q (w 0x1b940d283870372 0x139427187490dc2 0x37c1bb80a30316 0x57606381050776) (w 0x140c09f80190349 0xe1209fc0a30316 0x4fe09f8571083a 0x13d40ae8121023e)) (q (w 0x5641bb81050776 0x61c1eb80df0316 0xf5c09f4159818e 0xeec090811f030e) (w 0x13ca09fc377020a 0x57606383d707d6 0x2232150c0e50349 0x1b8c2fe4379818e))) (q (q (w 0x1f3c3b1441d8dca 0x10d6216843308da 0x7260e481cb0369 0x20e20e5c7a30739) (w 0x2d4062444d8d66 0x2440c881b8816b 0xcfc14e82f688f7 0x103214ec6e70e22)) (q (w 0x1344045416182c2 0x1282045c0c70956 0x1e7440244858822 0x26c04b858489d3) (w 0x176e3b588968a7f 0x22a2fac4a30e81 0x13f2045c0910126 0x7bc23645f98dc2)))) (q (q (q (w 0x6d401b809483df 0x11c18b4095836e 0x16cc24645fd8086 0x115c1ac84868b67) (w 0x180e2978252890f 0x12aa2aec0c70ab9 0x31c00244ab818e 0x12be06384ae800b)) (q (w 0x12e216ec0c705b9 0x31c25844b9818e 0x83e063820e8963 0x13da27ac0c709e9) (w 0x31c27944f7818e 0x12d606384b489e7 0x1cf2096c0c70259 0x31c3334605818e))) (q (q (w 0x182e063866e8c0f 0x1f52063c0c708f1 0xee437844798786 0x131a307c3770802) (w 0x83c27046138956 0xcac43440e781ce 0x3c2c24617869e 0x186e35380130016)) (q (w 0x69230ec4b90501 0xa94139462181be 0x68c01080e68c4b 0x4dc0fe40e78342) (w 0xd3c2994137825e 0x21c386465d86a6 0x199e37387490682 0x94a337c1e9114d)))))) (q (q (q (q (q (w 0x1e92386c5330a22 0x11443774723820a 0xfbe1f786048e7b 0x684106814702b1) (w 0x1b943a4818b0e46 0x1b841c284e30ae6 0xeec1bb80df09ca 0x1d5e3b98384841b)) (q (w 0x1a22106c20d023d 0x12e43014763866a 0xe3c18d838c8c07 0xf841ee81330637) (w 0x1d96048830c8267 0xe123b5c2070c09 0x85a0a1c143028e 0x37c10641478e42))) (q (q (w 0x14ba106c3bb020a 0x1aca3b9c2510972 0x1423cec1a101be 0x24c40040518c26) (w 0xcbc2344613849e 0x27418b446988a6 0x76c0f588088f47 0x18123dec3dd07c6)) (q (w 0x1d7c0ac47cf880a 0x7cc0f180df112e 0x1acc0f1c3e70982 0x7ce31d86530266) (w 0x194c0be820d0d65 0x7140e1863b0266 0x1af425186cf0896 0xf7c22386a7063e)))) (q (q (q (w 0xfa43ec413387c2 0x7140e181f2841b 0xf7c18f86bd0896 0x4ce09986cb07c2) (w 0x68c0db807301cd 0x2014085818b0e46 0x11440f587af0f8a 0x1b9c2df85030a1e)) (q (w 0x39e104873d0b6e 0x1a22099c1330d4d 0x153c08d41f38e7e 0x16942d585ad0ae6) (w 0xcd40f9411b86ee 0x1bfc40f41f38652 0x4cc1e8863a87c3 0x1c6e38d821e8d13))) (q (q (w 0x156c30280db0bfd 0xb3c22a845302e6 0x2154375836f05a2 0x5ce1f3867107a6) (w 0x2ac2b4808f111d 0x8cc13782d90706 0x1d8c1db83050602 0xddc1db81730652)) (q (w 0x6240da417387ce 0x144c06b81ad0dca 0x78c10e87570ca6 0xd342508201020a) (w 0x128c36583e702e6 0x5f41db83df07c6 0xf2c35983770d12 0x11241e286bd0d32))))) (q (q (q (q (w 0x15cc06641738266 0x78e1aa836f0ab2 0x11fc0ed82091025 0x12941aa81e30652) (w 0x1a6422481730d9e 0x1af434483dd07c6 0x4cc1e586b3078a 0x1f6416a85d282e7)) (q (w 0x128c36583e703e6 0x1acc344817d076e 0x5cc22481330796 0xca42da847e83c7) (w 0xf84289855906de 0x112425283dd07c6 0x1af40f186cf0802 0x4cc344817d078a))) (q (q (w 0x85403580b483e7 0x27412e831305da 0x5cc0f181f3069a 0xa44146813b0272) (w 0xfac1f4860480d7 0x1ae03586a6816b 0x68209cc1db042d 0xf043ce413b81be)) (q (w 0x1b943a487230d7a 0x62c10b85130a2a 0x194c0b9c17d0f7a 0x8040e281c30c76) (w 0xf7c1f186cf093a 0x78e099806b088a 0x5ca0f9c20910cd 0x70c31d86530412)))) (q (q (q (w 0x1ac22281e3038a 0x8dc1c3406b8266 0x40c258413381c2 0x5f4213417389e6) (w 0x85614c83f283c7 0x12c212ec60d06e5 0x81427a428d806a 0x158c37742058416)) (q (w 0xa46214839c8417 0x12c214cc4010ad6 0x42c30943738126 0x57c0b1839c870f) (w 0x25400284d282bf 0x256081820e800b 0x12c20b1c1bf1159 0x1ac36343d38112))) (q (q (w 0xf7606d84f480d7 0xec09143df89de 0x1092129c253006a 0xbda159c2bb0566) (w 0x21c21f0c2351066 0xf8e1ad830b056e 0xfce26785530685 0xbda23fc4df0615)) (q (w 0x133e1148281046a 0x11aa269c03b0241 0x88c1bc446b88aa 0xde614d83788447) (w 0x69a2aec55d0f59 0x8d43f3456383d2 0x174e02b85368b6b 0x16520f0c1e108d5))))))))) (q (q (q (q (q (q (q (q (w 0x84092446b839a 0xf642ca40198032 0xadc20f461387b6 0x79c0d342b18562) (w 0x115c140463b81b2 0xade246848b056e 0x7ea245c4090919 0xe4a0fdc18b01b2)) (q (w 0x37c0fd465387ee 0x154c28f823883f7 0x14ca1a1c29b0686 0xbea28fc33f065e) (w 0x13c21bcc2f906f2 0x1b218ec31d039a 0x7442ca406d8172 0x6cc10b41d1836a))) (q (q (w 0x134e01a84d289e3 0xc3c01b80310241 0x17429c403189a6 0x154e048830e89a7) (w 0x19821d0c1050741 0x7409046618122 0x19c623d84b9004a 0x8e21fbc3f701ed)) (q (w 0x1ac09e427b84f6 0x1a260358792827b 0x2a0fcc06b03f1 0x1ac007400b80d6) (w 0x4e0358012801f 0x9fa0a9c06b02a5 0x1ac1ae427f80d6 0x1ae035827c86bb)))) (q (q (q (w 0x74213ec18f0b29 0x63c23541d1831e 0x47c0a280e888d7 0x51604b853681d3) (w 0x5213ec45504f9 0x81c27a46998016 0x1ace00985368d4f 0x159a1eec20f07b9)) (q (w 0x1af60058013001e 0x1a66009800f0d31 0x1b1e00580130a59 0x4f2365c3770709) (w 0xf3c44546cf8426 0x10b40d046eb81de 0x2c00786b28e7b 0x7740f384f48d67))) (q (q (w 0x1cf639e846c8ebf 0x1b3a242c2130909 0x1812367c4a108c6 0x1a4024476383ce) (w 0x38c0d04049821a 0x81c3d2406983ce 0x1b1a206c40d02c2 0xcdc2f946c7801e)) (q (w 0x1c441bb83e08f27 0x115c2b543e18dc2 0x75e0eb83ae88af 0xfca3cec7d70849) (w 0xcdc38943f38536 0x1c12389c2db0fd2 0x26c33b47058946 0x104421b47bd812e))))) (q (q (q (q (w 0x10de08783c9090a 0x1f1637482d50ba9 0x7c4354834107ce 0x80c10d47d58bde) (w 0xfac1f4851d0c0a 0x6041ba87d90aca 0x7e40ab85d505aa 0x1b3a10dc61f03b6)) (q (w 0x10941ff81b101d6 0x6041ba855f0b1e 0x117410d85d505aa 0xd541a783530da6) (w 0x187c16d83fb069a 0x167210dc5ef066e 0x80c38f47d786c6 0x83c25884f50cba))) (q (q (w 0x221403083eb07d2 0x55c2ea82d50302 0xcdc30f81db03f2 0x1220abc2db0bde) (w 0x1c1c09e86770496 0x3ac0768193032a 0x12c40d881ab0cba 0xfa42ad82df046e)) (q (w 0x175416a888506ea 0x244049805f02ae 0x17bc19b821b011e 0x1b6a024c61f05b6) (w 0x1aa20abc3550de6 0x1f5436880a30092 0xe4c38887da8093 0x22141ba83e50ab6)))) (q (q (q (w 0xcdc40685d505aa 0x4f210dc0ef0bde 0xb6c10d42df8fc2 0x12602486b50d52) (w 0x7e4335880b05bd 0x86e094812b02ca 0xb7e077805f079e 0xe441c782ab07f9)) (q (w 0x12645980488cd7 0xeba379c51d0b25 0x1c4c35143af87fe 0x1d6c10d471f8bd6) (w 0xec301421b81de 0x93c08581bc8077 0x64c075813c8fab 0xe72075c1ab0362))) (q (q (w 0xfba084c4050212 0x25c00a43ef87da 0x15b62b682f68fb7 0x12602488b30ca9) (w 0x12823f0c1750439 0x1ca40244415882a 0x16f424740498232 0xc2c2a687a90af2)) (q (w 0xc2e126835b0816 0x1d42205c36b0fad 0x26c0a2448f81ca 0x9e415e8264828b) (w 0x25c29c45bd84ea 0xad401d47518136 0xb6c18786db0372 0xad604387128077)))))) (q (q (q (q (q (w 0x1d2e3d8874b0cdd 0x59408b47d78316 0xcfc1978604822f 0xcfe2038602865f) (w 0x18721b6c47f06d9 0x109223fc24f049a 0x9417d461d85aa 0x1d2438881a506f2)) (q (w 0x62c3e081b68fcf 0x81c2da86048f83 0x1c4403487c10406 0x8722dac18b0e92) (w 0xccc29147c18302 0xbec17c80030a47 0xd0a400c7110fce 0x69417d82f9004a))) (q (q (w 0x141c3a487110cde 0x960c582db036e 0x141c2c5840d083d 0x8d42b684bb06ee) (w 0x8a4306828107d2 0x8dc24743438b0e 0x60008522883f 0xb6c247c7d70bdd)) (q (w 0x12602486a90977 0x148e16a871d0f81 0x972247c48f0d51 0xb6c0f384f70c2e) (w 0xbec1f982f88adb 0x42c12787ea87e7 0x151e0c085468217 0x11fc201870f0dad)))) (q (q (q (w 0xb6c199832b0452 0x1a9e10186a68b0f 0x961ac82090049 0xb540c0879d0f95) (w 0x1e7625c80c88e1f 0x4fa3e5c0870be5 0x3740fd48058ae6 0x1f0e3e1830c83f7)) (q (w 0x7ea085c0930215 0x151429d850f08d6 0x11ae3a682f883f7 0x69406e879d03f5) (w 0x62c2a285030346 0x143c104872283f7 0xcfe01c833e8e9b 0x15c42b484ed1009))) (q (q (w 0x15c61bb80df070a 0x18023cec6e503a1 0x127622e849d0592 0x121e3cf848708fd) (w 0xd5424380910db5 0x16ec099840105b6 0x15e437083e10f52 0xb6c06685750af6)) (q (w 0x10c43aa43e186ee 0x140c2b784fc890f 0x2ba2bdc5450a82 0x140c0d340af89aa) (w 0x2be057852089ab 0xf3604483cd0541 0x148604981030f85 0xf32158c2b10e19))))) (q (q (q (q (w 0xf360448237090e 0xfde1c683f70721 0x1d6a243c0430761 0x15e409f460180be) (w 0x1d6e06f850b0f0a 0xa662b986ff0531 0x1b8417c866d09f9 0xec227ec7490e22)) (q (w 0x12e42c341d783ae 0xddc06f8755046e 0x1cd22c3c3bd05b6 0xadc3cf466d847a) (w 0x12e427c86e30dfe 0x62c16d841f034a 0xd5410484d70122 0x1b2e1dd86ca856f))) (q (q (w 0x864397c72f0fc5 0xe3a39ac2090ed2 0x15ea0a7c31b029e 0x1d5616d82f9077e) (w 0x1f8e16d835510d1 0x1b0c33e86cd0ab9 0x1cac1f286f48abb 0x11ac0ee84310aba)) (q (w 0x15bc27680df034e 0x1514281863b0a82 0xefc1e6455d85f2 0x37c235818d0aba) (w 0x11ae1f58606879b 0x15763a685bf110d 0xf342a281db09a9 0x161a1e6c0df05f2)))) (q (q (q (w 0x15a40838595031a 0xef41bb86cb0eae 0x1b0c33e86cd02fa 0xf94227845d0d5a) (w 0x37c16d848108fa 0x6360ed876c820f 0x41e16d83cd020e 0x1e7c322856b0561)) (q (w 0x162c2db80a30062 0xefc27e84e50a92 0xd54199832b02fa 0x1082158c0df05b6) (w 0xefc20084fd0b16 0x1d5415886a302fa 0x120423e83e5089e 0x15c20c6c18d05b6))) (q (q (w 0xf942bd42b1877e 0x7a42f983bf0e56 0x140c06f81a703b6 0x7a410f43cd8a8a) (w 0x14741e685e902fa 0x1ec42f443cd8a8a 0x140c2b1444f8d42 0xbe43f185450bce)) (q (w 0xca4083448185b6 0xb6c1e682f9089e 0x1204194818c820f 0x17a20c6c10701be) (w 0x41c0c686a1056a 0x42c23541079172 0x62c3ad81050ae2 0x17b41df88b90bd6))))))) (q (q (q (q (q (q (w 0x21c04480a30bd2 0x1efa083c2db020e 0x1f5c2ee418d8832 0x41e083863305b6) (w 0x113e41884bf1055 0xb6c0c58521056d 0x37c3f1833306aa 0x82429185ce856f)) (q (w 0x83c3af446b86aa 0x1984018821701fe 0x1b8c3c285150f5e 0x13e427f87490dca) (w 0x62c20f8209034a 0x5f41df80df05b6 0x107e35086630d4a 0xf361e687ef0d59))) (q (q (w 0x17842f485ed056d 0xb6c1e6841f056a 0x1e9215bc1070946 0x81c07f87ad0a0a) (w 0x145427886da879b 0x1e0427c87490dc6 0x1484107875f0342 0x62c06f817d05b6)) (q (w 0x16d42b0441f879a 0xd0c30580930206 0xb6c20f8353069e 0x5f405180810112) (w 0x1f7435686cd077e 0xc21a1c4a308ca 0x107a018c4e50a92 0x2040448355089e)))) (q (q (q (w 0x113e1df80df0146 0x107e35280a3083d 0x8d42cb8515042d 0x182c10782810ebe) (w 0x120605180810112 0x24c08187fb1199 0x5f410483cd0902 0x107c1ad8359077e)) (q (w 0x204044844f0d4a 0x107c23586a0883f 0xade08382b70686 0x8241a1c5230b89) (w 0x18cc32084fb083f 0xc1c08384a3056e 0x15b215bc8bd020f 0x14542ad821d040e))) (q (q (w 0x2bc11c444f83ba 0xbec001809100ea 0x77422787110fce 0xccc30b818b0fae) (w 0x62c3c582db10d2 0x5f4366867d0a42 0x1daa001c18b05b6 0x14542ad821d0f36)) (q (w 0xbe400082fa80eb 0x1d8a000c7111002 0x87c3cd82070406 0x428a855b043a) (w 0x62c0018353069e 0x1ab433e86cd02fa 0xdf416d82b70946 0x128c2f94001820e))))) (q (q (q (q (w 0x60008087056e 0x111a001c3630d8d 0x8e61e580af8946 0x608380010c82) (w 0x3fc24685090f5d 0xbe215bc75f0812 0x7ec20384f70452 0x12340f381dd01fe)) (q (w 0x16dc10b87af1062 0x2443f385150a0e 0x8240ab85210aba 0xdf416d817d0316) (w 0xad42ee80a306aa 0x8cc00b83f683cf 0x7ec1bd82fb06f2 0x14842ae80910d46))) (q (q (w 0xb6c0c5820909ae 0x1a94331863306fa 0x7ec1f942b58796 0x141c10b872303d2) (w 0x24404987e70a2a 0xd640c58209004a 0x1a940be82b506b6 0xb6c0f386330cc6)) (q (w 0xada012c37d08ca 0x28c0408089041e 0xd5429041e786aa 0xf64440883083f7) (w 0x66c0fd81e707b6 0xcfa0cdc35505b6 0x1e7c36d848d110e 0x85c28986e30dfe)))) (q (q (q (w 0x20404482db0336 0x8240be83550146 0x179c0128355083e 0x41c0008025010e) (w 0x4cc1ee811e8003 0x1984012c3870212 0x15cc0e886e10f2e 0x145428b86e50dc6)) (q (w 0x5f416d82170a26 0x171a083c10506ee 0xf941948109910a 0x66e22e872b08fa) (w 0x12743df81370831 0x66c0ed81070402 0x19441df88b90c9e 0x22f432641078c86))) (q (q (w 0x18a432c81070337 0x41e000864b0002 0x193c1de870f0b8d 0x7461aa88b90b52) (w 0x1bc42df8431119d 0x74432541e7891a 0x41e0008629020e 0xd5410485230b8d)) (q (w 0x41c25186590c96 0x12740c640018002 0x6360ea81fc820f 0x17ba0e8c18b0cdd) (w 0x195431e817d0fda 0x1f3a0eac00105b6 0x75435441fb8806 0x1c7410f41d58002)))))) (q (q (q (q (q (w 0xad604385ee83fb 0xbc215bc72f0f75 0x68a03dc07b064a 0xbc60c58209028e) (w 0xb7218ec4670639 0x28c0284227844e 0xb76112860280a3 0x3aa0dfc1bf05bd)) (q (w 0xd0421a40eb909e 0xc96112870c85bf 0x2d2199c3d507dd 0x89423f40b587aa) (w 0xcfe04987d4844b 0x185a0fdc3d703f5 0x37c09f42e185c2 0x46e1de811a827f))) (q (q (w 0x199a01dc0a30075 0xcdc1ba435983ea 0xde6465800086b7 0x87c03ac1ed00e9) (w 0x1c441a9851d0f3a 0xbe443485450a76 0x1ab416d833705c2 0x1ae41bb817d0be6)) (q (w 0x14f2170c1050d9a 0x190417083878796 0x92170c0a30d86 0x15cc3ce856f08f6) (w 0x150428784ed0dc6 0x41416d85450a76 0x70c2e4402586ee 0x41bc82e107b3)))) (q (q (q (w 0xd6e38c835a85c3 0x1c4c2f485ed07c1 0x13b433880ca86f3 0x163417c82fb0a1e) (w 0x100430780250afa 0xcfc352817d019a 0xddc1dd83790616 0x32e082820905b6)) (q (w 0x32c35087130bd1 0x10040f340cb8e3e 0xd5429185d083cf 0x32a185c2090d46) (w 0xb8405188cb070e 0xd541a140cb8002 0xb8406582090c66 0xb860e288de8197))) (q (q (w 0x1ae2065c8b30195 0x1e1409f433f8796 0x123c32a43798ae6 0xb721edc2db0196) (w 0x17ba1eec4070802 0x32c36986a90e26 0xd5429185d487c3 0xfbe35486d30412)) (q (w 0x21a21f9c843073d 0xcdc2f743f785b6 0x7621fbc3f7083f 0x167410881930166) (w 0x1ccc33681f9027a 0xf0c1bd84851142 0x1aa2059c45d0c3e 0x22ea108c0cb07ee))))) (q (q (q (q (w 0x1d21fbc4a10402 0x17bc10e821f0406 0x1b142a287110a3a 0xbe203ac17d0cea) (w 0x32c16d8075083e 0x1aa41088353069e 0x47a03ac0cb0c7a 0x7e40754211877a)) (q (w 0x21a41a6843701d7 0x17bc1dc83370d7e 0x1aa438481bf0d6a 0x12408c861f05b6) (w 0x32c1ed83e10d8a 0x1214075407580ea 0x3ae15b82188197 0x8a4306820d0501))) (q (q (w 0x1f6427680e8837f 0x972074c4e10aca 0xfec371832b0ab2 0x6fa106c2db061a) (w 0x6fe1068353069e 0x336082886f0199 0x17cc27582d506b5 0x2ac02581230bb2)) (q (w 0x8942e1420d811e 0xddc01282f7046a 0x9761de810505b6 0xd3c12e833f0a79) (w 0x21403f833707f6 0x4141de820d0be6 0x190436686c302fa 0x232c0e180a305b6)))) (q (q (q (w 0x7cc1cc883e841b 0x2ac2a5804b02fa 0x70c0ab808f0616 0x8241a1820906aa) (w 0x55e465820d06aa 0x7ce055804b03e5 0x17412183cb04e9 0x3342c2824b0d42)) (q (w 0x23c04d8097037a 0x4140be83bd03e6 0x18cc35686a30412 0x40e188cb02ae) (w 0x1d7a000c07505b6 0x2561e687ad012a 0x61a000c00107dd 0xf640ea40cd87fe))) (q (q (w 0x1fdc3e041578002 0x84c20a41bd85aa 0x1e6c32e41f386d6 0x13ac371871906da) (w 0x142106c2db09c6 0x47c09281b3037a 0x197438341b382fa 0x12c425c852f09be)) (q (w 0x80c10380b48427 0x1b942c981bb0842 0x1faa140c4e309da 0xa04129811f032e) (w 0xfec1a7865d0a22 0xb3c10980930206 0x65e0be888905a2 0x1c640b082bb06d9)))))))) (q (q (q (q (q (q (q (w 0x144c28d81230dc6 0x1a9c0de821d00a2 0x14bc10681b301b6 0x12c410784b90b06) (w 0x58616d817d0126 0x40c2508201092d 0x6fc1fd84b9069a 0xe5c0cb83ff02c2)) (q (w 0x40e16d817d0906 0x7b428e86a70439 0x19741b7871b0aca 0x9720b0c4b1041e) (w 0x58404983fb069e 0xb6c01282f7046a 0x5f419b807f010a 0x1c6c1a68484804b))) (q (q (w 0x1afc08181db03f2 0xcdc0be8665004a 0x1ad42f7808500fe 0x40ea845d00ea) (w 0x18f430f86750d8a 0x19b4205402582ae 0x2ce1bd80b30786 0x83c3cd82d101d1)) (q (w 0x1fc042817d02c2 0x10c42e140e9866e 0x3a4049810b049e 0x2cc35f8105077a) (w 0x18f4012837d0bde 0x6640ab86c50cea 0x403a82db03aa 0x941ec86a8804b)))) (q (q (q (w 0xe9a000c00103aa 0x961bd83c1081e 0x1bba059c7cb0cb1 0x40e08280e98522) (w 0x8aa0abc8b30001 0x168c10d824300b2 0xad432a40598dd6 0x1c220b0c15700ea)) (q (w 0x207a0cbc0010232 0x156401c86ff07ba 0xd543f4876f07f6 0x6ce19b82db0da6) (w 0xae40c0805300dd 0x13342ea84c7059e 0xe42b284ab05ba 0x4641fd836f0e0e))) (q (q (w 0xd3406540398cea 0xcdc0d9845d0072 0x1afc2f7808500fe 0x65c02c86b50772) (w 0x187c03a82db02c2 0x1b140008049076e 0x1f6a000c1570d52 0x23c46640398136)) (q (w 0x1663a485f88093 0xe340a8847110fd 0x1be11f878d088e 0x132427a40758782) (w 0xdec1e1878c810b 0xd141a3859c8197 0x77c0f684f482af 0x65e0cf821682c3))))) (q (q (q (q (w 0x67e06f80d9018d 0xba417382930459 0x95c12f82410476 0xf1413b82790602) (w 0xfc068822e8367 0x9a421e82e90762 0x6cc18083050052 0x62c0cf4029878a)) (q (w 0xd1c34c419f8146 0x134404641b3868a 0x1d92046c0a30956 0x6042e241bd85c6) (w 0xb0400741bf82fa 0x24c3b041d58546 0x1a841bd807483bf 0x1d242f381e90276))) (q (q (w 0x62c104821d0a2a 0x1ab4170863302fa 0x4ea03ac6a90c96 0x1d43414147828e) (w 0x62c09d40758002 0x5662b98158841b 0xbfa109c0830541 0x4ea10dc34505ce)) (q (w 0x94e0c582b10ea6 0x1fac0dc842f07e5 0x9a6149822e84bb 0x1a9a140c33b06e9) (w 0xa4e10f821902f2 0x87a140c2d10501 0x9e20bbc1ed02ee 0x81c3f041ed8786)))) (q (q (q (w 0x13bc0b0c29302c2 0x17c1e782788543 0x2441b942a3847e 0xade21e866c856b) (w 0x1c9a15cc2810541 0xaf4132800f056e 0x17c151821b04ea 0xad443d42b7847e)) (q (w 0x80c35384f3041e 0x53e239814e8577 0x92607a82490725 0xb7636182b10d71) (w 0x4ea171c1e90f71 0xc2e0f4821f0e42 0x2aa186c2090c81 0xf4431c432b80ba))) (q (q (w 0xcee1db864502fa 0x27418b825b0c9d 0xd4c1598649077a 0xccc3068371069a) (w 0xace32880a309ee 0x114c15982070dd9 0x11b42378827085a 0x1b94373858f0e32)) (q (w 0x144c28a85190a36 0xcf40be81c1043e 0x70c0e2862903e2 0x177c32b864b0567) (w 0x3fc0b943338386 0x2dc0e981b502e7 0x144c37280a308da 0x68406e80d90dce)))))) (q (q (q (q (q (w 0x1d240c581a300fa 0x2de0be82170a2a 0x2dc22a81730f49 0x144c37280a300fa) (w 0x68406e80d90346 0x85c28a87490316 0x1b9c41085e702fa 0x16640be82170a2a)) (q (w 0x23205bc3330d56 0x12c4299851f0662 0x2dc319408d8146 0x67c0d040b7838a) (w 0x5ce0c5850f0a06 0x1d24353851502ed 0x67c0ef81a1041e 0x80c03e80830316))) (q (q (w 0x35c45541d3840e 0x74c28387490342 0x228c34881730b62 0x21c03e80830d06) (w 0x80c103818b0146 0x5ce44e86a10d4a 0x1e2a0e9c23f1121 0x1664355817d02e6)) (q (w 0x18cc2f383330316 0x82435681c5016e 0x5f418540b7816e 0xcc6379842282e7) (w 0x1922032c08500c9 0x8ba042c6470002 0x432d433390c6 0x10f41da43438aae)))) (q (q (q (w 0x101c246435b8622 0xc841a5436d86ae 0xaa2190c3050606 0xb4430c436f8882) (w 0xe361e0839086e7 0x89c294879d0259 0x19ac308412d84a2 0x4c40578623113a)) (q (w 0xa42113c0d5019e 0x15e42df86ef077a 0x414391850b0a1e 0x89e1e582268733) (w 0x227430883c10cd5 0x354067813108ca 0x34c0e181ac8263 0xf4430040cf819e))) (q (q (w 0xed630f80d3838a 0x8241da83990a59 0x3406780150802 0xe6630f80110012) (w 0x1eb4113c2270c21 0x14e4391850b0f0a 0x187c06780150732 0x340048011020a)) (q (w 0xf662518106876b 0xf64311889d044d 0xe5c09a83b50402 0x33c00a83990a72) (w 0x3400480110c3e 0x89c06985f6844f 0xf1c30040d38c3e 0x128c0eb4227838a))))) (q (q (q (q (w 0x35406888b9078a 0x14b40988623026a 0x540698615044e 0x24008861f019e) (w 0xca42374009801a 0x361198381060a 0x62c04080890009 0x4604083d2800b)) (q (w 0x33e1ce88770735 0x34627c837909fd 0xffc069c3690be9 0x4c61e880ae81ab) (w 0x8b409ac09d0629 0x106a0ebc009045e 0x89e1d883ad02d2 0x1a221bcc3c510bd))) (q (q (w 0x227429843818796 0xb540bf84268733 0x14dc1c083988737 0x75c11582310686) (w 0x2414782850512 0x8ac11783028733 0xe6633b83990012 0x16741e8805f04e9)) (q (w 0x8b411583990a5a 0x241428289051e 0xe643d580148733 0xf141d840158cee) (w 0x8c407e81050ace 0x7ec14b81e28733 0x163c1c180db030e 0x142c37085ff0af2)))) (q (q (q (w 0x7ee1f382210a0e 0x1d5c06d80e10575 0x11ec0da817d040e 0x75c2ab82210a56) (w 0xde42b3852d0732 0xa14144828f002a 0x7ec1188009045a 0x10b4214845308aa)) (q (w 0x11941c0853107ce 0xde42b3852d0456 0xa2414780150b3a 0x8c4004822d050a) (w 0x9f418481b883f7 0x11ec10784f5031e 0xe1412780db01c2 0x15cc2a78405073e))) (q (q (w 0x16942d5811b0a1e 0x7ec1bb87cd0b62 0x14ac1cc83790ace 0x54296822d0442) (w 0x16741c0853107ce 0x155c118822b08ca 0xa3c142828903ae 0xcd430d411b8012)) (q (w 0x8ac11782ff0a6a 0x2414782850512 0xd0a08dc11b0652 0x8ac08d85370606) (w 0xa2414781d7045e 0x159a08dc009050a 0x46c1db83bd10be 0x8b411880150a5a))))))) (q (q (q (q (q (q (w 0x20d434440158012 0x122c27a411b84e2 0x57c43a41d7840a 0x2c00a41fb86ee) (w 0x88644e833e840b 0x8c623787030dbd 0xa163a486e70e79 0x111a144c09d0ff9)) (q (w 0x1bdc21c82ab0712 0x2aa147c301060a 0x1ce4015826f0ea2 0x12940e188db0a7a) (w 0x1b4c32c868f11b6 0x4141bb875684df 0x7c428c86de852f 0xac18242ab8f0a))) (q (q (w 0xe0611f85ae8613 0x41416a840d11c1 0xcc25785810bb2 0x69c08f812500fa) (w 0x1b943a487970b1e 0x144c28a85170a32 0x2c0f482af0dbe 0x5f425283470be6)) (q (w 0x11241db80170cfa 0xc2418182e70896 0x2292019c0d70056 0xdf419f81a78702) (w 0x664320803301f6 0xabe0f485f28067 0x1e62108c17d0421 0x47c2728749055e)))) (q (q (q (w 0x1904082817d077a 0xe040e986c28703 0x35c07d80f702a2 0xa9416b40fb8332) (w 0x9d42de827904ae 0xc0c1728007088a 0x34412986d483a7 0x22e419f82210d86)) (q (w 0x10e432081d3088e 0x9c01583090606 0x1b4c356803301f6 0x9c45986d2804f) (w 0xce1528278804f 0x9e347802704dd 0x3ee1d682c90621 0x74e16282c9062d))) (q (q (w 0x14e2110c48710bd 0xdec1c6426f80ae 0x1740f682648593 0x150c11841ed800e) (w 0xa0c145834a8613 0x10c03b8332867f 0x89c0e980fb0582 0x96c449837b0eea)) (q (w 0x19341df87288087 0x19541db85fb0086 0x193c1de87288087 0x112c057864b0086) (w 0x10e1db80850caa 0xe203bc895030d 0xcc44f40fb8e02 0xc7c1628699048a))))) (q (q (q (q (w 0x3ec21e82e70442 0xb84325844b0152 0x1892019c3c50072 0x8242d9403984ca) (w 0xd541dc85c705aa 0x1964325817d0802 0x1cec31440fb8b92 0x183a07dc65701f6)) (q (w 0x33424d42278412 0x874289836b0ae6 0xd1434c849d0402 0x1174251828f068e) (w 0x19641aa8226819b 0x1ca40be8105019a 0x33632b864b01f6 0x182422c80b50a8d))) (q (q (w 0x102420386ff0b1e 0x1f0441f85130a32 0x19641aa82090b8e 0xefc1e2817d015e) (w 0x33432782e10c52 0x33632b864b0c86 0xf9428e81390e55 0xddc0c3858d0afa)) (q (w 0x354082817d0772 0x196425187a70cb2 0x195c066808481ab 0x195c251819b060e) (w 0x195a07dc8a30c92 0x4c432b41398472 0x34e24c80d28263 0x35432783a50f45)))) (q (q (q (w 0x128c04284470c52 0x120c07d81390c9a 0x21406986570bea 0x19a432b813101f6) (w 0x195c25180fb010a 0x9fc21e813481a7 0x16a408140d584b6 0x15cc37f80d50c9e)) (q (w 0x1964104821d0a26 0x5f408c804301a6 0x115a021c657010a 0x14a428884b706a2) (w 0x10e1798042810b 0x10e02188b30c51 0x143c082875d00ed 0x192203bc1870afa))) (q (q (w 0x79c1a683550512 0x4143258209077a 0x191c06986590c9e 0x193207dc6290086) (w 0xffc44980cd819a 0x8243238355107e 0x5f406986590c96 0xcc41d40d38086)) (q (w 0x191c07d80d30c92 0x79a019c6290086 0x34e1de8209020a 0xb941b381b30601) (w 0x3ee02186470cae 0x192417082b70199 0x191c01983d101f6 0x72a019c6570086)))))) (q (q (q (q (q (w 0x16fc2dc850f0aee 0x21406740438912 0x33621e8302810b 0x82a067c09d0b35) (w 0x3ee20085730dfe 0xdc2081c34d0f45 0x5a41d8413185aa 0x106c12d837b0786)) (q (w 0x1744414135882e 0x61e01986548273 0x1d020cdc46110d5 0x117424f815302d6) (w 0x5ae10488ba82a7 0x6ce37086e70f21 0x88a0e5c1c50c7d 0x79e17d82f90536))) (q (q (w 0x82e31780010c61 0xb7a078c0f10ca5 0x3da111c3a9010e 0xd84067422783da) (w 0x39e3e380e6819f 0xa5a111c1f50445 0x28c00242458776 0xa141f284ac800b)) (q (w 0x1b9c11982f511c6 0x4bc407428983d6 0x104c4398270852f 0xa6e1e2831f04ae) (w 0x62c16586a70f65 0x8c045820f03d6 0x24c048871105ee 0x212c43483fb0ab6)))) (q (q (q (w 0xe42011c33505b6 0x1c5a045c3c30486 0x10a15bc37b0786 0x1dc409242cb8412) (w 0x1de2008076824b 0x195c0c5874b0be1 0x1b4435582db0a7a 0x22e217ac3b705bf)) (q (w 0x120c36882f9894a 0xf0416f43338d82 0x1adc1a8c6d105bf 0xbda1b0c63f01be) (w 0x73418e845b04f6 0x149c38880c911a6 0x22404084b1012a 0x140c0d081a50c16))) (q (q (w 0x1b242a8854909da 0x62c16d85210cf2 0x32636083610c7e 0x73633c86c90129) (w 0x14540be84f10f59 0x9ee0e687990e92 0x1d240d083cd0ebd 0x224107827b09ca)) (q (w 0x9ee0c586790d92 0x9d43c2804b0249 0x69411984ff078a 0x4960c5827b0e9e) (w 0x92c09282df0d6d 0x3243db86db037a 0x18fc16d852106c2 0x1b44360818b05ea))))) (q (q (q (w 0x77c13d803a8193 0x73427186e50dc6 0x4ec31080890102 0xd4435b80df0316) (w 0x154a01dc63f0d82 0x8dc11a84b9064a 0x62c16d860b0e9e 0x1b8c3ac8031099e)) (q (w 0xec27c85010e92 0xd3c1a886b701be 0x1b0419980c906a6 0x1aac16d86790d92) (w 0xc632b82f50c7e 0x4143ad827b0371 0x3440d2403b8316 0x4143ad847b0076))) (q (q (w 0xb6c0c5810b0c7e 0x48400e81e68077 0x1b943c2875908f6 0x69427c84ff0a02) (w 0x62c08581050e9e 0x139c08f401d85b6 0x1aac2eb877105aa 0x142064c2f50c7e)) (q (w 0x146090811f02fe 0x1b8c36b82290191 0x204305805109c6 0x1b2401d801d0112) (w 0x18fc08282f50cf2 0x195c0c580310216 0xec2db0d56 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,9408843893572164190248),(2,93694924242954495826501638),(4,163),(5,119860593524869),(6,114855811739370655255592997),(7,119860593524871),(8,14647097636781151133702),(9,119860593524883),(10,9798992004),(12,10920940892388331790341),(14,76168968220261086403403812),(17,309517049934656592896997212188),(18,1148554809681158351),(19,139649050722388),(20,1121523315573956816),(24,76168968220261087410053205),(25,136901278269492),(28,569519219118942952499522371718),(31,1044962122310688903),(33,38387896273771601955635238),(36,170434436784181),(40,732891936841059273721264521220),(44,126034501659974902867107860),(48,250091696365813772688004620293),(50,262466260059102798556430442500),(52,1387164214124494893),(53,981897982156251301),(54,673467491848248150193405566990),(55,76473745614135025456554152),(58,9372085527155850346583),(59,572013784303386665),(60,12081062043),(61,117661972979867),(66,34897343597547565584627032956023066920596131119170),(69,1040457423171911813),(70,2535563671855190644012429787316228),(74,6003855716497035136342498396487684),(76,15503909011),(80,136353871487108),(81,67),(87,140204713124072),(89,1144013269855019029),(90,32946955232168386186657838),(91,138555176722528),(99,3456759802112935745219127364654724322785640452),(101,127008962683044),(102,15235457220),(103,1794263),(105,69825901346857),(106,136904701567144),(115,69827377815605),(116,945894393560854487196821340198),(117,4685896367176086364180),(120,9335083949869669720237),(123,810742502202318980),(124,1026915284316102788),(125,15237582619218283118654),(129,14430027871),(131,9445881522747927412910),(132,6641314312476309553204),(133,463918595878305799),(137,95668787273862),(138,126455112851590),(139,126455716831366),(141,9298203974172413575364),(142,959367887847751827),(150,37726193086504432457319639589564790731776091799556),(152,1585320401457348625),(153,107598235323386772274356229),(154,1144045712361316558),(155,12685050031),(156,116009349562505),(158,102266259734690),(159,13209201878897367883817),(161,13134550210374361653293),(162,138548599619708),(163,30527664611779644701933609),(164,9445872477612233072813),(167,636377653311096785366848798888),(169,9445881522747390787746),(171,1139547059999383758),(172,124825391359385098214801449),(174,14610321265866765189166),(175,13208337187768711503919),(176,222122824515613),(177,12148088982),(179,105014636109975),(181,175930383605777),(182,16040902799),(185,454892702778335261),(187,175924880678941),(194,1450152),(195,12080611380),(198,105016045502636),(203,11806195459491289669653),(205,9445881510103007060174),(207,51509734987502575367690101888523583492),(211,8560320691625969123460),(217,126035128867289459990233148),(223,1376305),(224,8389361709),(228,170428396429350),(229,1135044007711178792),(232,169330495365149),(233,131406069620886),(234,1076480171736342663),(235,122115601665565293843791916),(240,208915598770235),(241,1657384043480219689),(242,1711436584052023325),(246,69218899316263053487014021),(247,1711436586065559597),(249,140204511453359),(252,1139514621721690274),(253,13209309965838315200559),(254,436900846270644272),(258,981897982155833478),(261,1139528367697362984),(262,1387164214594281513),(263,1823994134176776196),(264,1333122117302272036),(265,11363649242107862032389),(266,13429788191944442781740),(269,139102919499972),(272,8560329705973257404567),(273,68725181423645),(274,262474421489161483201370275844),(275,38053492330043721684457495403789877413),(277,887298196832829572),(278,896305396087570564),(279,950348591616016516),(280,563009333223718953),(284,140204713124069),(290,3984960646211441074212),(292,8707894651364685815941),(296,1468220762757849094),(297,762648444787428043440544718889),(302,31435871731111196553953302),(305,8523395679379461947524),(306,1035945575865442438),(308,65894242622850078675615876),(309,128106460807318),(311,1143994578895929470),(318,1860055372158091323),(319,1121523315976626344),(320,193520556679197),(322,15385147558008749203492),(324,1032512118910716580204273639445),(326,14647034586384019038212),(327,1153060609539670229),(328,13208422760010325221414),(329,222122824515644),(331,16912982191),(332,15237582619218283315238),(333,76775977064533432580210785),(334,15385147574503101579341),(336,96717976684280812919078941),(337,125908377272489),(340,14295908557),(341,163285865668637),(343,139646432944181),(344,486445391383273513),(345,9187311783364406968349),(346,1787976885251268612),(347,127008962699430),(348,871606505633623526136498110493),(349,421967749342211455522458737093282501902340),(356,1121523316177797284),(357,4686022494356885004326),(366,76775276074692850508800041),(368,16711999657),(369,279252317310844957),(373,140202431144134),(376,571990141582049300),(378,1134975282865430613),(380,139654890201319),(388,810716659651936297),(389,3726481021160592318493),(390,139649251532840),(396,70126220933327874010955926),(397,71335183677961894102401192),(399,9187550532977523703905),(400,138552760959172),(401,1445688469291941908),(403,9335052421375286984858),(405,12349259909),(407,2535563671855448907461402672087084),(408,1445715960773869616),(413,202326851526763),(415,16913244367),(417,9335034403677772824780),(420,121510666338511),(428,1878069769794920477),(429,8781690632659889864870),(430,1121523316177952936),(435,14430126287),(438,1720444883154100286),(439,14295867571),(441,13577299091390624178253),(444,9187519004479382159494),(451,16711983285),(453,1049447026616762533),(461,13577290084191100542993),(464,13208364209916567142441),(465,1026921882258391190),(467,9408961004756541432034),(469,1720444885033295959),(471,1044962122310926447),(486,55528894357545),(495,17614319690372888063741565640026431525),(497,115465033918169381509677135),(507,96723474534678689472651281),(510,138554371571884),(524,131407076245678),(525,139654017433774),(526,1860038328989302806),(541,138001058799780),(550,1026940575633997924),(556,210015244501051),(561,140203706269883),(564,1711436585126027349),(572,130857387729111),(573,170430141087763),(597,1751936540138848260),(600,1787965337157812228),(601,4612100396326377136148),(602,1751958533056086060),(605,1116946039740997685),(606,15385147558008749203476),(608,563005482785480745),(609,1445714860993806384),(610,227053312294950),(613,3481873),(617,1143994578895945854),(620,3514653),(621,3547421),(622,16040190086),(628,940942028867007175288410308644),(630,3547433),(631,14942340130748496445506),(633,1783483730447679532),(634,1819512527466643500),(637,9371909852130196578344),(641,3547445),(647,3547447),(654,3547457),(658,3318087),(665,14610298737421724516418),(670,16712007861),(671,10134519904),(675,1657384043480358929),(682,563017030140936221),(697,3383655),(700,3481959),(710,33249445004553216239992870),(711,3481969),(712,14698602646),(717,122060489285782),(718,136354073264332),(719,11843372695856515293204),(720,562996686222655517),(723,436899746759016496),(727,70126147096801536703266948),(734,8560325195776425787526),(737,257522661627167870579594543126),(740,140204713124024),(745,1134987379641188476),(749,37782916823603376103587876),(762,1148557009912447198),(766,122060220457095),(770,262470492037476332793191841836),(772,1720444883154198590),(777,227056332455986),(781,119860593524832),(782,13577299091390355341329),(790,7464798320405253933122178593194032),(814,119687567288493311217205314),(818,136354743525417),(822,1139538264443338957),(823,1387155418031472669),(825,794833979003523532546374238256),(829,140202162667718),(831,13208337187768711561257),(836,9298203974172413624516),(851,222108462866476),(857,1135026966690889852),(862,1035947774888738918),(867,981897982156013608),(871,9408965508355497230498),(876,16643498037),(877,1540282755446382614),(878,116010826244260),(879,21475328041),(880,3416421),(881,3383639),(882,3383607),(883,3416445),(884,4612172460519632535612),(892,1148557009912430812),(893,12544348973408069525524),(894,14899929298),(895,3383679),(896,14295908485),(898,1148557009912299708),(899,3579091739247999860806),(901,1391681012522254396),(903,495453140125728785),(904,3416405),(906,1062975421309026473),(908,3514721),(913,1396172513494868009),(914,3449173),(915,139102516822221),(916,12415565864),(917,1148557009912430780),(918,210015244730462),(920,2629943),(922,69825297088550),(923,13208337187768912887849),(927,14765711573),(928,1153061709319880926),(929,136354408882380),(930,17114521810),(931,127557107761288),(932,3416373),(940,3514709),(941,1400676115739484201),(943,1819512527668027438),(947,85838345315539249942134796),(948,69823015305254),(953,25994783133581884581265412),(954,1121523316177813670),(955,1121512867863625780),(956,170432825540646),(957,27649359932),(958,563017030140674077),(959,2531625),(960,3726512548007385571366),(961,3837202016899514548232),(962,3481897),(963,270245118056202276),(964,16711983288),(967,1144034165945630846),(969,1143983581094977621),(970,4612235510914550038588),(971,3449129),(972,169328817643556),(974,1860040527677186086),(976,101167217918013),(977,14899929286),(978,170428463489062),(980,3514711),(982,1333121018595975206),(983,170432825565222),(986,1387177408264028180),(989,279256165802983444),(990,16644235396),(992,21475344401),(993,3468379744108309430294),(994,9150148069893497126972),(996,69823015329830),(1000,114860497212360430753120276),(1001,563009333223620637),(1006,9482747975546707083364),(1007,101167217918125),(1010,1860056471401119782),(1011,69288037731723697135179020372218626054),(1016,14295908445),(1017,1540278906014556182),(1018,15790975927630359339028),(1020,1134975282328608853),(1023,175925887311889),(1025,16711999672),(1027,136904701681848),(1029,1022420481855627428),(1032,1445725306757038142),(1035,1044962121102721159),(1036,1711437685778513980),(1038,8560320698774472654984),(1041,208915598762076),(1042,118211393142934),(1046,126035128849273411609469005),(1047,170437120507942),(1053,127008023158934),(1054,118207567093831),(1055,572017632124321840),(1056,1612345298226110505),(1058,122408425186410819356295234),(1060,1004420928631717972),(1062,1585335794821480477),(1064,34088887402518),(1065,1661881595122647120),(1067,14430150789),(1070,127008492937366),(1071,8560329705973257404550),(1072,127558315720840),(1073,127557309087877),(1074,463904849701183510),(1077,9445881521098660233422),(1078,9445881522747927675086),(1084,170431214927919),(1090,486445940870971409),(1091,1720444883556876350),(1096,1121526065091354820),(1097,1121527164602982497),(1099,1603340847884836900),(1101,169328817643540),(1102,68726255165481),(1103,14765695109),(1104,1148545463832297679),(1105,17114521813),(1106,15369674962),(1110,12349415574),(1112,136901815607474),(1113,2039977),(1115,1148557009912316094),(1116,17181909223),(1118,17181909221),(1119,140754200355045),(1124,9372022477312031572104),(1125,16711999669),(1126,170432825565206),(1128,197370860421158),(1130,15369732309),(1131,14765695123),(1132,15369674899),(1133,17181909173),(1136,1657385142991847465),(1137,1711436585126035509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751911,get4 s2751911 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751911 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1b943f38513032d 0x5f435381b50a0e 0x36406f818b0d92 0xee33c80dd041e) (w 0x62c08581050122 0xbea048c63f05b6 0x9d401d82330102 0x1c443c281230096)) (q (w 0x92c283850b02fa 0xbd4048825d0372 0xb6c0c5810b020a 0x37c35b86d10796) (w 0x195c018801d0c7e 0xc643c82ba803b 0x1b0436888cb0039 0x5e406d82448077))) (q (q (w 0x12c40af84f502ba 0x11ec0dd839d041e 0x41437285730f3a 0x36c028409186ee) (w 0x83c0dd815f09ea 0x6440c7850f0af2 0x1b6c3e185510a9a 0x138c08286790d92)) (q (w 0x18fc2b4813305b6 0x14601d837705ea 0x654064c05d0ba5 0x23c068c3a30156) (w 0x7436881c301b3 0x170a028c6b700a2 0x107208fc24f0126 0x1b440e1805101b2)))) (q (q (q (w 0x1adc1bb811f003a 0xbd401d863f020a 0xe1c368405185b6 0x17c2028c051003a) (w 0x24428985590572 0xd4c33c86c9002e 0x1adc1bb811f069e 0x1440e1844b0796)) (q (w 0x18fc08286d1003a 0xb6c35582f50076 0xf2c068808f028a 0x1b4400e81c30896) (w 0x1b4200bc6d11166 0x474064401d8386 0xc8201dc0ab115a 0x904401833f0072))) (q (q (w 0x294053809b113e 0xec368809d028a 0x2740b1401d803a 0x7434680170d3a) (w 0xd41f4812c8073 0x21041cf81e30286 0x87c0fd81230266 0x13b437085730b1e)) (q (w 0x156c2ac855f0a3a 0x4140be83770aca 0xec3fc83748077 0x1b041db86ab0d92) (w 0x70c3c486b71006 0x7434680170a7a 0xe601c863f0da2 0x1aac01c82d50bad))))) (q (q (q (q (w 0x76c06b85da8073 0xee1f381ab035a 0x177a028c46505f1 0x2463258187067a) (w 0xefc04881090c95 0xe72048c18707ce 0x193204dc4050202 0x6da048c3cb0122)) (q (w 0x29637286e30fe6 0x169a03cc0790885 0x89a053c1f1067a 0x1a2408d8151054e) (w 0x18a2064c2c91122 0x24622588b30122 0x242068c2090431 0xcc32585df0566))) (q (q (w 0x1e603d80788067 0x66a03dc2070969 0xcc32a40918516 0x6403980948067) (w 0x1b9402c8797036e 0x5f428985150a2e 0x8740c58209077e 0x5f40c581470cbe)) (q (w 0x2d200cc6970412 0x144c20386ff0c12 0xfa4422821d107e 0x51c0ee875f0032) (w 0x197c34b818b079a 0x1a3200cc20902fa 0x5c3464059866e 0xd7c04840738d3a)))) (q (q (q (w 0x2561af859a8123 0x3660fa83410e15 0x40619a833d0bc5 0xc6a01ac03504a1) (w 0x87a084c41b025e 0x91c005411b8662 0x9d41208014823b 0x96c04c809f0152)) (q (w 0x218204fc3c51076 0x10f418883150152 0xca054c27f04b6 0x22742f4411f913a) (w 0x178c00085e48243 0x76c1f2872a824b 0x1b8437384e8825b 0xf4464412f87ce))) (q (q (w 0xdec3ba837902d2 0x4ce0c587b4807b 0x1ab400086fb002d 0x5c09985010eb2) (w 0x232c019869f0002 0x352059c8cb0166 0x1762059c0b305c2 0x6843a485150ffe)) (q (w 0xcc0c580df055e 0x11d4252413b8c82 0x235c09d8195035e 0x9c06586b905c2) (w 0x4ee059868f1172 0xc0208fc8cb023d 0x29c3564143868a 0x1e3c10d86d5059a)))))) (q (q (q (q (q (w 0x5444f82a50be6 0x9e413a825f04ae 0x51632085d902f6 0xcc0a3c18b02e5) (w 0x17cc18f843f035e 0x12941a2847503aa 0x9c06586b90d5a 0x5412f82770c82)) (q (w 0x22e417081450482 0x2cc34783c50276 0xc7c21e830082bb 0x9dc11d82d70582) (w 0x514120801504be 0x1a3c1e2813b05c2 0x516356815d0166 0x227c21e803f045d))) (q (q (w 0xa6a0aec3c505fe 0x57415282d7019a 0x1a3c313826d0d5a 0x33609d81450166) (w 0xf14138825f09a5 0x336066813b028a 0x514066824104dd 0x2ce059868f0276)) (q (w 0x7f2066c1cf0c09 0x84107413b8302 0x68c03486a70126 0x1e940dc847b0342) (w 0x62c051850f0a06 0x24e03c80c48043 0x12008c0110cb9 0xdfc17b4005806e)))) (q (q (q (w 0x16ac28187250342 0x7ac1f388e30b62 0x6dc00281b4828b 0x3f418c40058316) (w 0x57646687af011e 0x201a0afc2090165 0x7ac26086a1016e 0x58e25186ab0c66)) (q (w 0x58c0b4c8cb0065 0xb840af81639172 0x58e170816282bf 0x7a42f3405180a2) (w 0x5ce1e2853d0066 0x6dc01981891161 0x22420c3c08f119a 0x98c08e861b07ea))) (q (q (w 0x5740c382610b36 0x14f42238033029e 0x123208ec3c106f6 0x1d20a7c0fd075e) (w 0x1eba03ac3c10a7a 0x474019834d029e 0xf0403a86910a7a 0x1bfc37280b306f6)) (q (w 0x5cc0be82170a26 0x8340b440758c66 0x14543a480750d42 0x18cc0be8173042e) (w 0xb840b180510d56 0x322028c15f0012 0x1d61bd83c50a7a 0x2092012c025047e))))) (q (q (q (q (w 0x3409740c9813a 0x3637383e70366 0x31208ec03f102d 0x125403c822b012e) (w 0x32c25284930922 0x224c1bd80090592 0xf0429e88b900a2 0xd8c24a80c48197)) (q (w 0xeac03580b30162 0x13e444886ff047a 0x3dc04b81a102a2 0x32c12b822d01ae) (w 0x7ac08e885f09ba 0x22e429e80330316 0xdec232800905c2 0x1ae02888930782))) (q (q (w 0x217c12b824303d9 0xdec1e0806b000e 0xa4342406b85c2 0x1c641ba8329066a) (w 0x7ac16a87ff0a36 0x18d41e2853d0066 0x1ac2e7805105c2 0xdd419e85e88053)) (q (w 0x7ac3ff851d0aca 0x1441e2853d0066 0x173c1708635059a 0x104049406b8052) (w 0x8842498491092a 0x99c252877506f2 0x1d445c853d047e 0xdec1e088930582)))) (q (q (q (w 0x144170802900d6 0x16842f2402988ca 0x22e425280250d02 0xb84318846502fa) (w 0xa446580330d26 0xb8408f86308053 0x22142e240418052 0xb8419a82db028a)) (q (w 0xf9c0c5804100a2 0x1fc2020c029113a 0x1b9c1d388e3087a 0x87c08d851507fe) (w 0x7ac028818105aa 0x70c01982e10b8a 0x119445c84a5078a 0xf9c44e80410c5e))) (q (q (w 0x70c019802905c2 0x19ec25240299006 0x9fc12d88b9087a 0xa6014846505c2) (w 0xa4020c7dd1171 0x1ae170835d0906 0xb84057802500e5 0x1ac02083c10052)) (q (w 0x422012c4830052 0x1061e0837b0a7a 0x1ae359806f0685 0xb14035866d0949) (w 0x224c1ae88bf007a 0xa402882e106f6 0x1c9c226406b878a 0xc7c1d9843d04ae))))))) (q (q (q (q (q (q (w 0x20fc39a83ff01fa 0xd5434285e903d2 0x14405982090002 0xa435b817d0066) (w 0xf1429e806b0c6a 0x1a4a03ac2e1004a 0x1ac40180750152 0x1ae01282e1078a)) (q (w 0xb9c0a14075819e 0x1d434980010d0a 0x1d603580290d6e 0xa1c11f806f0d11) (w 0xd340be883e80df 0xffc0598209064e 0x11c422f80790416 0x1cc45c828b0082))) (q (q (w 0xdec1e0853d00de 0xb84012802900d6 0x10602880751126 0x22c06b82e30249) (w 0x1cc02082ef045e 0x97c019818b00de 0xb84004803d0a7a 0x9405982090052)) (q (w 0x224c1e0837b00d6 0x1d41ae805100ea 0x128c0a9402585c2 0xe1416883de807b) (w 0x116405a8429084e 0x1b842c786090e5a 0xf5c20484070dfe 0x20fc28985150a32)))) (q (q (q (w 0x8240be80a3043a 0x6600c86308083 0x144035c3bf0081 0x22e425180b3004a) (w 0x83c22c81d680df 0x1f428980370dfe 0x1da442880e501c6 0x7a417180eb0432)) (q (w 0x1bc31c85dd006f 0x2cc10482e10146 0xcc0c588b90946 0xd5401283c50a7a) (w 0x22e425180b300a2 0x1bc04f801880df 0x128c059853d0066 0x112c012805105c2))) (q (q (w 0x17c200cc8b9078a 0x18fc01c8033028e 0x9401482e10032 0xb8406a80728033) (w 0x82a014c0190052 0xa4170801901aa 0xb8c06a812480a3 0x2cc104805101be)) (q (w 0x641e282e1015e 0x5a4012818b0052 0x9600782048033 0xa612f803f04e9) (w 0x9201fc00b04d1 0x3c01f40138026 0xd141a38012801f 0x62c10487ba804b))))) (q (q (q (q (w 0xdb41b98084807f 0x13fc2b986ff0b1e 0xee41bb840109f2 0x1be082821080a3) (w 0x69a03ac20300f5 0x4e429e85bd000e 0x8fc1e580190606 0x236c019407991b2)) (q (w 0xe1b5800280f7 0xaa2042c2550191 0x39c019408b85ca 0x18dc24184a511b6) (w 0x21aa049c63f0032 0x2aa04bc7450872 0xbb404e85f70272 0x88c2ee409f8e8a))) (q (q (w 0x24c320809f0e52 0xca049c63f0c5e 0x22c049403b8076 0x1e840df821e8117) (w 0x24e019872906de 0x1714231834d0261 0x7fc1d586410832 0xe2c1828329052e)) (q (w 0x6ac0d687df0a7a 0xa0c00c872906de 0x18fc04580330c62 0x146c38c85130dfe) (w 0x50406640938126 0x2ec0ad834f06a6 0x86410f884d0ece 0x1fd428a855b09b2)))) (q (q (q (w 0x27e0f5833d097a 0x14e25584c700a5 0x1974258818b0215 0x18dc31c862b0e0e) (w 0xd3c2aa40a98032 0x20c054822508a6 0x18dc31c833d00fa 0xaa416c85dd0032)) (q (w 0x27c2ee40a9852a 0xa5431c862b0152 0x22c31f80930c62 0x18d41f388848127) (w 0x171429e8789076e 0x24c317863f066a 0x4204fc0330e52 0xb6c0c580230216))) (q (q (w 0x27c0f582230966 0x18dc14a86390c56 0x18bc31f83350032 0x4604586310126) (w 0x8e06780850d8d 0x22e16883ed0dd1 0xca008c0110045 0xcb43ca4023832a)) (q (w 0xb4c374409388a6 0xb54053409f87e2 0x17742e281bf0153 0x16c43e840b18c7e) (w 0x136c05e40b38a8a 0xca059c3410166 0x6a401940b58386 0x32e0d680328193)))))) (q (q (q (q (q (w 0xca066c1af0065 0x3b401940d58362 0x39e0c9803281c7 0xca075c0ef0065) (w 0x6640e340ed81ea 0x3d629e803281df 0xca07bc1490065 0x7e401941098fbe)) (q (w 0x47e40580328237 0x16ba092c3a30065 0x66409b412f8332 0x5060cc818c826f) (w 0xc220a2c2490065 0x3c401941498332 0xe601c803281e3 0xca00ec01d0065))) (q (q (w 0x1b74019414f8876 0x1a2c00c86868067 0x5660ac84e282a7 0x21920adc1f10461) (w 0x434a415d82fa 0x167c36f415f82a6 0xcbc416860482c7 0x5a61f386e708d2)) (q (w 0x1e8a0b9c3550531 0x59c250418786d2 0x228420783c906b6 0xc4421e8439062e) (w 0xce4045416784b6 0x63621585548117 0x214200bc001002d 0x1da0c7c18b03d2)))) (q (q (q (w 0x234414840778412 0x8240218193885a 0x10c2bc8290832b 0x8243d784010a16) (w 0x100408282ca8087 0x22cc34d4197877a 0x5ac3f285128333 0x1a540cc8631020a)) (q (w 0x2a20cdc69b0032 0x18c42e585e502f6 0x1a4a0d0c6910332 0x1da4185869f0472) (w 0x4140f4818b02f6 0x1a6c05a80190d2a 0x66431885cb0bca 0x1a520d2c1a10d3a))) (q (q (w 0x18c434d8019077a 0x1dcc33f41a78332 0x13402784310322 0x15cc0d387830ef2) (w 0x66c28983570dca 0x197c082820902d6 0x5ec34880190d2a 0x1a7c0cc86310b96)) (q (w 0x68434e81a50b92 0x11dc1fe404f8d36 0x66607780aa82d7 0x554016419b8182) (w 0x1282079c0f30726 0x4143e441558336 0x7640ed86bf0c7a 0x5bc016813d004e))))) (q (q (q (q (w 0x30405f818500ce 0xbcc08a80ef0656 0x55416382830882 0xb0c116843d01e6) (w 0xf2c1e182c504b2 0xa8c11f827304f2 0x2421c88d90272 0x5140b580cc805b)) (q (w 0x2354079802d01da 0x11041418259045a 0x2409c8273087a 0x1ba016c23f11b2) (w 0x1afc31e85ef0556 0xab400e839301ae 0xa8c21e88d5068e 0xb4173800f0796))) (q (q (w 0x4e411f82790786 0x66200ec8d90012 0xb9413280450796 0x8fc13982790786) (w 0xb400e80090272 0xd2a00ec2a311b2 0xb9c00e88d5054a 0x2e15e800a805b)) (q (w 0x9d415382bd001d 0x10f411f83cf0e2a 0x2364004813905ce 0x19b40054045803a) (w 0x2e21e8275025e 0x1c8a012c0250609 0x128428982010dca 0x10e425386d90ffe)))) (q (q (q (w 0xd54429842480cf 0x19c2ea40bf8802 0x2fa033c63d0d7e 0x1aa435f85d502fe) (w 0x9c066c04f0c7a 0xc1419480670e82 0xb9421e82f30726 0x3b6082817280cf)) (q (w 0x147407683f70da5 0x5fc21385930b12 0x18f435486bf0baa 0xafc03383e5009e) (w 0xf2c1e180250582 0x8fc016800b076e 0xb3409c82e50872 0x23641738009003a))) (q (q (w 0x1b3c369400b808a 0x9619480f1019a 0x12a424d80bf0da5 0x13c19482cd004a) (w 0x17540bf86bf0d52 0x9d41db83c30c7a 0x3c16082bd057e 0x2c46a82a500f2)) (q (w 0xb9409c801d008a 0x2421c843d05ce 0x2e45288d9047e 0x3e17482e7001d) (w 0x171200ec0b10c65 0x22dc10080258f82 0xc34012402d8c7a 0x50c009402d805a)))))))) (q (q (q (q (q (q (q (w 0x116172872706ce 0x18f402280110c65 0x17140df861c8023 0x7a410c85190b1e) (w 0x172405783b70e52 0x17d41ff88b70402 0x11631e86330162 0x221c2df851d0059)) (q (w 0x190405880190c6e 0xc34319801109f6 0x462ee863d008a 0x221c2df851d0049) (w 0x6431b8209004b 0xb631e8011069a 0xa3c00883470005 0x18f401686410946))) (q (q (w 0xc340124003803a 0x21c0f4803e8023 0xb61e580f4804b 0x18f4001862f004a) (w 0x8e405840258bba 0x18cc01286410c7a 0x18bc000801c804b 0xd2401e40018006)) (q (w 0x64251809110da 0x431885f706d2 0x7631980030162 0x6431b80110c81) (w 0x1bf422081248023 0x441a680b5013a 0x1904186805103a2 0x18d43158639003a)))) (q (q (q (w 0x18c400c8637004a 0x1774001862f0002 0x36433740018c66 0x1d6417e84330856) (w 0x431e40038fea 0x167400c86bc8003 0x41c09b847c8023 0x1bfc074401d88ba)) (q (w 0x17c2012c4010ae6 0x138a022c10100b2 0x21c0014025804a 0x14609580008007) (w 0x32a02cc0eb0001 0x2c35a40238046 0x15602a800080cf 0x5203cc1290001))) (q (q (w 0x6434a40918132 0xd7c1b280128163 0x32e1b28166817f 0x26a066c01910d5) (w 0xb5409d409b877a 0x37606e819e81b3 0x2001c1f50005 0xf4400040e9838a)) (q (w 0x3b61e7800081d7 0x2077c3c90001 0x16c000405f80be 0x38e071800080b7) (w 0x2078c10d0001 0x44400040f3821e 0x60938000820f 0x3e2086c1190225))))) (q (q (q (q (w 0x3a422540f98232 0x44602f8274821f 0x44e36280190d75 0x5208ac3230525) (w 0x4d4160811d10c6 0x96c23c83c306f6 0x3340e9849a8233 0x37208ec369013a)) (q (w 0x11ec43c806f0406 0x1b943c280dd836a 0x4140c584f909fe 0x1e2405780b6824b) (w 0x20bc25040b78796 0xe8433f83ff0862 0x49e08286e50ae6 0x1bfc443883d01f5))) (q (q (w 0x26604c811881f7 0x112a08cc0e301a9 0x94091412981d6 0x1e2012c17d077a) (w 0xac08bc051022e 0x6418380070b7a 0x1e075805f01d2 0x17c074853f0155)) (q (w 0x53c2504007800e 0x35c1ff80c30182 0x22741f382450b1a 0x1dc35685c90d56) (w 0x1c0be83b7020a 0x1a8c1e586a106ee 0xae055844b0032 0xf9c12280d70045)))) (q (q (q (w 0x1e2435586a1113a 0x30600c86a30b92 0x30435682090049 0x173400a810502f6) (w 0xac025805700ba 0x9600380190d46 0xa7404480810119 0x4cc40c83e30216)) (q (w 0x5c16d845103d6 0x4fc350800b0d06 0x1e142bc87a90b7e 0x143428787490dce) (w 0x1a943bc85070a16 0x9408280b50316 0xae00c86a3000e 0x12e01580b70d59))) (q (q (w 0x1174251812504a5 0x12c350889d0d56 0x9405a802b0d5a 0x1c00c86a30d4a) (w 0x10a012c6a9000f 0x1a42015c3bd020a 0x142003c0070e7e 0x1a42021c14d02a2)) (q (w 0xffc250404b804a 0x27404a801280af 0x60430e405d810a 0x1e402381168103) (w 0x4441218090808f 0xadc083825b01de 0x32c3a380128113 0x96c077805f05d6)))))) (q (q (q (q (q (w 0x24607380c8811b 0xc5c21c824b024d 0x23e04780958626 0x15fc47082150841) (w 0x80403a84a107fe 0x1d60be821d02ee 0xdec01484110219 0x8f423c82b70786)) (q (w 0x2de3c9868e8053 0x12060c0eb021d 0x82410c80058e62 0x212401e403f807e) (w 0x1a2a061c0090d1e 0xee403340c98e7e 0xcdc06440678d7e 0x502064c3290bde))) (q (q (w 0x128c05f801d07f2 0x6437c803d0e0a 0x304064401d8012 0x119439f8044807b) (w 0xcdc2f540bf8652 0xca439f81530032 0xac06140e78192 0xca439f868d0e7e)) (q (w 0x39c06480bf007a 0x30e01585f2817f 0xbcc19b8045003a 0x32401e8329017e) (w 0x12407d403d81ce 0x1a0a024c2090dca 0xac3564007800e 0x7406080190d46)))) (q (q (q (w 0xca42f383410d56 0x1aa401e8329000e 0xcd43434007807a 0x1644009401d8d82) (w 0x2fe004813c807b 0x4e2064c0090235 0xa7c03240098012 0x2ec05e81cf003e)) (q (w 0x5d428a84d90432 0xc1ac87f50302 0x7a436281c10b42 0x144c06840038da2) (w 0x1b4a00fc1e90092 0x1afc033801f1146 0x5b405680c4803f 0x2741b484a10176))) (q (q (w 0x140422e820109b2 0x74400187bb0da6 0x7c3458087007e 0x7a400383070316) (w 0x1d0c3d140038bde 0x96c02f80ef0e8e 0x1d240e8868a800f 0x1b7c35a85150016)) (q (w 0x1c00fc1e9028e 0x472001c5ef0006 0x562003c45d0946 0xfac3d687810392) (w 0x1ae416e875b020a 0x2411e881c807f 0x1d1402e843d05da 0xbc400282168013))))) (q (q (q (q (w 0x7a42f540058412 0x1b0c343817d000a 0x2c0608019060e 0x1bc3bf8798800b) (w 0x8f41fa839501ae 0xf2c04280cf0026 0x4c0f480c28027 0x30400288bd094a)) (q (w 0x1600183cb0012 0x62c10482e30bd5 0x6406080df0d86 0xfa004c0190d5e) (w 0x64009c18b0056 0xc00280c10012 0x227400386c08013 0x1f72003c0190d5e))) (q (q (w 0x138c36f87ad03d6 0x10e406680950a26 0x274042874506d2 0x1c08283bd0906) (w 0xc00280090182 0x16261821e8007 0x1e104818b006d 0x1d240c780690d4d)) (q (w 0x19742778515056a 0xd4c1a7818b0542 0xcf40c687068013 0x1c641408008806f) (w 0x87c3c3851b01ca 0x45201fc1e90316 0x62c00484ef0106 0x261a9834f03d2)))) (q (q (q (w 0x401880ef0d7d 0x84c07e80d700fa 0x8410c87990346 0x159428e850f0a06) (w 0x5c40bc80090502 0x1a6c3628675007e 0x7a402f818b0006 0x406c85d48003)) (q (w 0x60f4800b0d6a 0x2e4038802f00a5 0x68c1b8807d00da 0x3943a484cb0e32) (w 0x1e1c28a85190a36 0x62c0c082d5043e 0x42f7402183d2 0x400f85ee8003))) (q (q (w 0x1a9c22a877c8003 0x1a6a00fc4ef0c0a 0x434580030976 0xc02740018d52) (w 0x1440b88004805f 0x3ac02f82d107d2 0x7a41dc800901d2 0x9c00586b90026)) (q (w 0xd5436186cd0d1e 0x1600c80a3002e 0x1b0c00580070d5d 0x28c00186bb02be) (w 0x1a3a003c0010032 0x6401580130016 0x6400386c08013 0x204406840078002))))))) (q (q (q (q (q (q (w 0x1ae2015c4010412 0x1a3c2ec800b0042 0x2405181e90056 0x40028017000e) (w 0x72c0944005805e 0x372003c0eb015e 0x22f419d86af020a 0x62c00c84a3015e)) (q (w 0x1cc00586b68013 0x1b943cb858f0012 0x1b7c28985170a32 0xc0008007028e) (w 0x16017800503d2 0x2004c00b0d5d 0x89433f40218182 0xf5400c8009077a))) (q (q (w 0x26c063400987da 0x10a422980090d0e 0xa1423681e5033a 0x145437285730dce) (w 0x1f404183d50a26 0x227436f81c10b42 0x7d40be81630292 0xcf401080190146)) (q (w 0x16000802f000a 0xd54200870f0b81 0x17a41dc80070be6 0x179400b85e30016) (w 0x400c85eb0006 0xac40968780800f 0x17a400381050026 0x5c2f885e30016)))) (q (q (q (w 0x642f580030bca 0xbda003c18b0002 0x178c38882db0512 0x2c44d85150202) (w 0x48409286df0796 0x179400381eb0182 0x17b400c85eb0006 0xc02580050002)) (q (w 0xe1a780928003 0x1d1c04e80850079 0x17c055400584b6 0x2608f838e800f) (w 0x1ea009c0a50ef5 0x45a010c001094a 0x1ca2015c01500b6 0x24405f402f8002))) (q (q (w 0x1e407b80f10192 0xc6000805500a2 0x46403c80f30191 0xc400a802b00b6) (w 0x17f200ac0010046 0xac03c804710c2 0x8c04480ed00be 0x13c017800100b2)) (q (w 0x144c21684c48047 0xae0f8877d0432 0x114404c81970d7d 0xbac00840318906) (w 0x1afc065802904b6 0xda404280968023 0xc43698011072e 0xa600080390952))))) (q (q (q (q (w 0x65c08283bd0325 0x120c04c86bf0802 0x144c2c480748063 0xda404e80950bde) (w 0x1b4c008845d077a 0xdf401484650062 0x4634d86c50046 0x70410382cf003d)) (q (w 0x22011c02b014e 0x164028814b0086 0x1e40b281830002 0x164076805f00a2) (w 0x2600087290002 0xb3c01180ff003d 0x29c0e0808b0006 0x17bc00fc17d03e2))) (q (q (w 0x5c19a80090047 0x28c005868b0d8a 0x401640098022 0x2d2004c0090017) (w 0x5c02740118002 0xae00080d48053 0x3d2016c0010eed 0x408440318002)) (q (w 0xfe00080c8807b 0xea021c00100f5 0x4019403b8002 0xe600080388067) (w 0x1aa2000c00101c5 0x1a6a004c0090016 0x23c289400b8162 0x11e0be821d02ba)))) (q (q (q (w 0x12604e802f000d 0x10435f825b0205 0x1aa435a804900ee 0x1435f40498012) (w 0xedc33283b900be 0x1a6c00486b50092 0x7dc03180b2800b 0x14606080048093)) (q (w 0x14e20081050329 0x15604e826b0f45 0x14c3578041069a 0x640188011076e) (w 0x10600280510012 0x1a8c350807700a1 0x2400280190082 0x2435a4005809e))) (q (q (w 0xcc01e80f88083 0x2444f83010882 0x163c04085d4807b 0xee420088870b76) (w 0x1ef2028c20906aa 0x1afc07780150002 0x10402f80ab00a2 0xe40178483094e)) (q (w 0xd54020806b000a 0x15542f74015800a 0x54002845106aa 0x440698128802b) (w 0xd5400480190d5e 0x14e060801480a3 0x141aa806b00a1 0x1200ac053002a)))))) (q (q (q (q (q (w 0x2aa002c015004a 0x8ec00740158142 0x3e0ab8301060a 0x1ef400080330e01) (w 0x6017805f0156 0x1a2c014809d000d 0x52003c001005e 0x151c2ea401590ae)) (q (w 0x7c423785ad0b1e 0x1c1f383350bde 0x5434583b90082 0x1a6c017804100be) (w 0x93401b40158d52 0x124353402f86a6 0x7c40c8807f10a2 0x10b437381ee8067))) (q (q (w 0x4c08585490d4e 0xcc11284b1061e 0x27c2778533056a 0xc19a82db00c2) (w 0x17bc2ea802f03e2 0x10400380a30d52 0x54000868b0d8a 0xc04686be8007)) (q (w 0x1e00286d30d36 0xf9c2f781f10f89 0x40a98029066a 0x1c18380030d6a) (w 0x606086a90012 0x169430981890075 0x1a5c089882305b6 0x76c06b802a8007)))) (q (q (q (w 0xf9c370800d112e 0x36026820e800f 0xac02184750041 0x140138011007a) (w 0x4e00286d30002 0x1bc091801b0019 0x143c276816108f6 0x4082817d0a3a)) (q (w 0x18b40f9803e801b 0xb5400685650b26 0x5f435f85ef0baa 0x3c22e86c50cca) (w 0x1f02006c0090002 0xfc16a82010ce6 0xdac0f985d50942 0x1174007800d081e))) (q (q (w 0x24000866502fa 0x17bc19e815a801b 0x1ad4006803907ce 0x24000804f0096) (w 0x17a405485ce801b 0x3e004800102fa 0x56c2c5839b0b81 0x400783e7000e)) (q (w 0x17ac1f387d2800f 0xe419480070d5e 0x4425183b7007a 0x3400c80430062) (w 0x4004804b02fa 0x1e00988a30146 0xefc1de80190d5d 0x3600480010cca))))) (q (q (q (q (w 0xf9c2f1804502b5 0x1a0c01685c90d1a 0x1c345868f0d0a 0x1e00280090002) (w 0x14369400f85e6 0x162402b80808027 0x11c09385d50402 0x10e442e824b0d7e)) (q (w 0xda43a2809d030e 0x3400080130d36 0x1b1401140138d52 0x4c00b83350cea) (w 0x4e00380010d52 0x11ec091828d0e6d 0x13cc28384e50aea 0x91406d80e102d2))) (q (q (w 0x4142c684050806 0x400683e706ee 0x9f42d2400d800e 0xb6c1bb800d03c2) (w 0x1c00083e702fa 0x1cdc2928034801b 0x15cc0b081231082 0x15942ac851d09da)) (q (w 0x176402a834d0262 0x1b3408285f3016e 0x5f435c86c30776 0x1ab400880190062) (w 0x3c0028001060e 0xc2002c0130012 0xda4009801100aa 0x7c2f44005800a)))) (q (q (w 0x1ac43508693066a 0x2405180050052 0x32004c0070002 0x9419a80030146) (w 0x4c0148011009e 0xe0038009000a 0x2c00e801f0bd5 0x28c00186a30226)) (q (w 0x1401484650032 0x3c00380010026 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h27 h28 h32 h44 h56 h58 h59 h64 h74 h76 h79 h80 h100 h108 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u80 (R u79 (R u76 Z804 76) 79) 80)
  have u72 := (R u80 (R u79 (R u76 Z808 76) 79) 80)
  have u96 := (R u80 (R u79 (R u76 Z809 76) 79) 80)
  have u112 := (R u80 (R u79 (R u76 Z810 76) 79) 80)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751911 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1553,(R u56 Z2811 56),Z3992⟩,⟨Z469,(R u37 (R Z1888 u5 5) 37),(R Z3210 u122 122),Z4114⟩,⟨Z943,(R (R (R Z2166 u74 74) u108 108) u122 122),Z3569,Z943⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2560,Z3820,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R u1 Z43 1),Z1659,(R (R u56 Z2881 56) u64 64),Z4013⟩,⟨(R u79 Z551 79),(R u37 Z1913 37),(R Z3263 u123 123),(R Z4133 u112 112)⟩,⟨(R Z1013 u28 28),(R u101 Z2307 101),Z3632,(R Z1013 u28 28)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2619 u59 59),Z3869,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z126 65),(R u100 Z1753 100),(R u121 Z2944 121),Z4033⟩,⟨(R u80 (R u79 Z756 79) 80),(R u101 Z1987 101),Z3337,Z4152⟩,⟨(R u21 Z1079 21),Z2348,Z3712,(R u21 Z1079 21)⟩,⟨Z1435,Z2675,(R (R Z3896 u72 72) u78 78),Z1435⟩⟩,⟨⟨Z258,Z1808,(R u121 Z3143 121),Z4084⟩,⟨Z899,(R u57 Z2076 57),Z3495,Z899⟩,⟨(R u21 Z1142 21),(R u79 Z2421 79),Z3762,(R u21 Z1142 21)⟩,⟨(R u32 Z1504 32),(R u101 (R u85 Z2745 85) 101),(R Z3947 u78 78),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 (R u27 Z1560 27) 32),(R u56 Z2815 56),Z3998⟩,⟨Z479,(R u101 Z1894 101),(R (R Z3233 u59 59) u64 64),Z4119⟩,⟨(R u27 Z954 27),Z2185,Z3575,(R u27 Z954 27)⟩,⟨Z1235,Z2579,Z3826,Z1235⟩⟩,⟨⟨(R u65 Z65 65),(R u37 (R u1 Z1678 1) 37),(R u57 Z2923 57),Z4017⟩,⟨(R u76 Z599 76),(R u101 Z1936 101),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z4138 u60 60) u112 112)⟩,⟨Z1039,Z2329,Z3644,Z1039⟩,⟨(R Z1336 u122 122),Z2636,Z3875,(R Z1336 u122 122)⟩⟩,⟨⟨Z139,Z1758,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4040⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1998 101),Z3378,Z4158⟩,⟨(R u85 Z1103 85),(R (R Z2377 u78 78) u112 112),Z3718,(R u85 Z1103 85)⟩,⟨(R u21 Z1449 21),(R u100 Z2683 100),(R Z3904 u72 72),(R u21 Z1449 21)⟩⟩,⟨⟨(R u79 Z343 79),(R u100 Z1848 100),(R (R Z3179 u58 58) u64 64),Z4088⟩,⟨Z908,(R u121 Z2100 121),Z3512,Z908⟩,⟨(R u85 Z1168 85),(R u79 Z2427 79),Z3775,(R u85 Z1168 85)⟩,⟨(R u32 Z1512 32),(R u56 Z2765 56),(R Z3953 u78 78),(R u32 Z1512 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u79 Z1595 79),Z2850,Z4002⟩,⟨(R u27 Z528 27),(R u101 Z1901 101),Z3239,(R Z4124 u112 112)⟩,⟨Z972,(R (R Z2217 u108 108) u123 123),Z3589,Z972⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2591 u122 122),Z3830,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z90 1),(R u101 (R u65 Z1704 65) 101),(R u57 Z2927 57),Z4024⟩,⟨(R u79 Z657 79),(R u37 Z1959 37),Z3321,Z4142⟩,⟨(R u85 Z1061 85),Z2339,Z3663,(R u85 Z1061 85)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z2644 u123 123),Z3879,(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1787 u36 36),(R u57 Z3106 57),Z4044⟩,⟨(R u85 (R u65 Z868 65) 85),(R u56 Z2025 56),Z3412,(R Z4165 u60 60)⟩,⟨(R u85 Z1109 85),Z2385,Z3724,(R u85 Z1109 85)⟩,⟨(R u21 Z1462 21),(R u100 Z2693 100),(R Z3911 u72 72),(R u21 Z1462 21)⟩⟩,⟨⟨(R Z379 u16 16),(R (R u100 Z1865 100) u108 108),Z3198,Z4092⟩,⟨Z927,Z2112,Z3519,Z927⟩,⟨Z1182,(R (R Z2459 u16 16) u64 64),Z3783,Z1182⟩,⟨(R u32 Z1516 32),Z2770,(R Z3959 u78 78),(R u32 Z1516 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2855 u120 120),Z4007⟩,⟨(R u76 Z542 76),(R u37 Z1908 37),Z3257,Z4128⟩,⟨Z989,(R Z2222 u123 123),Z3617,Z989⟩,⟨Z1288,Z2600,Z3854,Z1288⟩⟩,⟨⟨(R u1 Z103 1),(R Z1735 u36 36),(R u121 Z2940 121),Z4028⟩,⟨Z689,(R u37 Z1971 37),Z3327,Z4147⟩,⟨(R u85 Z1068 85),Z2343,Z3670,(R u85 Z1068 85)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R u56 Z2648 56),Z3883,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u100 Z177 100),(R u100 Z1798 100),(R u57 Z3118 57),Z4049⟩,⟨Z894,Z2064,Z3456,Z894⟩,⟨(R u21 Z1130 21),Z2394,Z3758,(R u21 Z1130 21)⟩,⟨Z1496,(R u37 (R u21 Z2719 21) 37),(R Z3917 u72 72),Z1496⟩⟩,⟨⟨(R u65 Z449 65),(R (R u100 Z1870 100) u108 108),(R Z3205 u122 122),Z4099⟩,⟨Z932,(R (R Z2140 u44 44) u58 58),Z3563,Z932⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2511,Z3789,(R u56 (R u32 Z1197 32) 56)⟩,⟨Z1533,Z2799,Z3983,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 (R u27 Z1554 27) 32),(R u56 Z2812 56),Z3995⟩,⟨Z476,(R u101 Z1889 101),Z3211,(R Z4115 u112 112)⟩,⟨(R u27 Z944 27),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3570,(R u27 Z944 27)⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R Z2562 u58 58),Z3821,(R (R (R Z1232 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z44 1),(R u37 (R u1 Z1666 1) 37),(R (R u56 Z2883 56) u64 64),Z4014⟩,⟨(R u79 Z556 79),(R u101 Z1932 101),Z3291,(R Z4134 u112 112)⟩,⟨(R Z1014 u28 28),(R u101 Z2310 101),Z3635,(R Z1014 u28 28)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2620 u59 59),Z3872,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z128 65),(R u100 Z1754 100),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4036⟩,⟨(R u80 (R u79 Z757 79) 80),(R u101 Z1995 101),Z3339,Z4153⟩,⟨(R u21 Z1081 21),Z2353,Z3713,(R u21 Z1081 21)⟩,⟨(R u76 Z1436 76),(R u100 Z2676 100),(R Z3898 u72 72),(R u76 Z1436 76)⟩⟩,⟨⟨Z261,Z1811,(R u121 Z3144 121),(R Z4085 u112 112)⟩,⟨Z901,(R u57 Z2080 57),Z3508,Z901⟩,⟨(R u21 Z1144 21),(R u79 Z2424 79),Z3763,(R u21 Z1144 21)⟩,⟨Z1507,(R u101 (R u85 Z2746 85) 101),(R Z3950 u78 78),Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1562 32),Z2823,(R Z3999 u112 112)⟩,⟨(R Z480 u12 12),(R u101 Z1895 101),(R (R Z3234 u59 59) u64 64),(R Z4121 u60 60)⟩,⟨(R u27 Z956 27),(R (R Z2191 u44 44) u59 59),Z3577,(R u27 Z956 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2583,Z3827,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z4020⟩,⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R u101 Z1937 101),Z3317,(R Z4139 u112 112)⟩,⟨Z1041,Z2330,Z3645,Z1041⟩,⟨(R (R Z1337 u74 74) u122 122),Z2639,Z3876,(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨Z141,Z1765,(R (R (R Z3102 u108 108) u122 122) u123 123),(R Z4041 u112 112)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z2000 101),Z3395,Z4159⟩,⟨(R u85 Z1104 85),(R (R Z2379 u78 78) u112 112),Z3719,(R u85 Z1104 85)⟩,⟨(R u21 Z1452 21),(R u100 Z2687 100),(R Z3908 u72 72),(R u21 Z1452 21)⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R u100 Z1854 100),(R (R Z3180 u58 58) u64 64),Z4089⟩,⟨Z920,(R u121 Z2102 121),Z3514,Z920⟩,⟨(R u85 Z1170 85),(R u79 Z2428 79),Z3776,(R u85 Z1170 85)⟩,⟨(R u32 Z1513 32),(R u56 Z2766 56),(R Z3954 u78 78),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u79 Z1599 79),Z2851,Z4003⟩,⟨(R u27 Z532 27),(R u101 (R Z1904 u69 69) 101),Z3245,Z4125⟩,⟨(R Z983 u91 91),(R (R Z2219 u108 108) u123 123),Z3614,(R Z983 u91 91)⟩,⟨(R u121 Z1268 121),(R Z2592 u122 122),Z3832,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z91 1),Z1712,(R u57 Z2928 57),(R Z4025 u112 112)⟩,⟨(R u79 Z660 79),(R u37 Z1960 37),Z3322,Z4143⟩,⟨(R u85 Z1064 85),Z2340,Z3665,(R u85 Z1064 85)⟩,⟨(R u27 Z1358 27),(R Z2645 u123 123),Z3880,(R u27 Z1358 27)⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R Z1788 u36 36),(R u57 Z3111 57),Z4045⟩,⟨(R u85 (R u65 Z873 65) 85),Z2026,Z3427,(R Z4166 u60 60)⟩,⟨(R u85 Z1111 85),Z2387,Z3746,(R u85 Z1111 85)⟩,⟨Z1470,Z2700,(R Z3913 u72 72),Z1470⟩⟩,⟨⟨(R u1 Z408 1),(R (R u100 Z1866 100) u108 108),Z3199,Z4093⟩,⟨Z928,Z2117,Z3521,Z928⟩,⟨(R u56 Z1189 56),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3784,(R u56 Z1189 56)⟩,⟨Z1518,Z2778,(R Z3960 u78 78),Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2856 u120 120),Z4008⟩,⟨(R u79 (R u76 Z543 76) 79),(R u37 Z1910 37),(R Z3258 u123 123),(R Z4130 u60 60)⟩,⟨Z990,(R u37 Z2278 37),Z3618,Z990⟩,⟨Z1294,(R Z2615 u59 59),Z3861,Z1294⟩⟩,⟨⟨(R u1 Z104 1),(R u100 Z1749 100),(R u121 Z2941 121),Z4029⟩,⟨(R Z694 u16 16),(R u37 Z1972 37),Z3328,Z4148⟩,⟨(R u85 Z1073 85),Z2344,Z3707,(R u85 Z1073 85)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2651,Z3884,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u76 Z181 76),(R u100 Z1799 100),Z3129,Z4081⟩,⟨Z896,(R u57 Z2067 57),Z3458,Z896⟩,⟨(R u21 Z1131 21),Z2399,Z3759,(R u21 Z1131 21)⟩,⟨Z1500,(R u37 (R u21 Z2720 21) 37),(R Z3941 u78 78),Z1500⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1875 37),(R Z3206 u122 122),Z4100⟩,⟨Z933,(R (R Z2141 u44 44) u58 58),Z3564,Z933⟩,⟨(R u32 Z1199 32),(R u121 Z2516 121),Z3791,(R u32 Z1199 32)⟩,⟨Z1544,(R Z2802 u120 120),Z3984,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1557 32),(R u56 Z2813 56),Z3996⟩,⟨Z477,(R u101 Z1890 101),Z3231,Z4116⟩,⟨(R u27 Z945 27),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3572,(R u27 Z945 27)⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),(R Z2563 u58 58),Z3823,(R (R (R Z1233 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1672 1) 37),(R (R u56 Z2884 56) u64 64),Z4015⟩,⟨(R u80 (R u76 Z596 76) 80),(R u101 Z1933 101),(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z4135 u112 112)⟩,⟨(R Z1015 u28 28),(R u101 Z2320 101),Z3637,(R Z1015 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2626,Z3873,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),Z1756,Z3096,Z4037⟩,⟨(R u79 Z776 79),(R u101 Z1996 101),Z3341,(R Z4156 u60 60)⟩,⟨(R u21 Z1083 21),Z2361,Z3715,(R u21 Z1083 21)⟩,⟨(R u76 Z1440 76),(R u100 Z2681 100),(R Z3900 u72 72),(R u76 Z1440 76)⟩⟩,⟨⟨(R Z270 u5 5),Z1817,Z3158,(R Z4086 u112 112)⟩,⟨Z903,(R u121 Z2093 121),Z3509,Z903⟩,⟨(R u85 Z1156 85),Z2425,Z3764,(R u85 Z1156 85)⟩,⟨Z1510,Z2753,(R Z3951 u78 78),Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1566 27),Z2832,(R Z4000 u112 112)⟩,⟨(R Z481 u12 12),(R u101 Z1896 101),(R (R Z3236 u59 59) u64 64),Z4122⟩,⟨Z968,(R (R Z2193 u44 44) u59 59),Z3578,Z968⟩,⟨(R u57 Z1245 57),(R Z2588 u122 122),Z3828,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z87 u74 74),(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),Z4021⟩,⟨Z618,(R u101 Z1939 101),Z3318,(R Z4140 u112 112)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2332,Z3649,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z2641 u123 123),Z3877,(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨Z147,Z1782,(R (R Z3104 u108 108) u122 122),Z4042⟩,⟨(R u21 (R u1 Z849 1) 21),Z2011,Z3399,Z4160⟩,⟨(R u85 Z1106 85),Z2382,Z3721,(R u85 Z1106 85)⟩,⟨(R u21 Z1456 21),Z2688,(R (R Z3909 u72 72) u112 112),(R u21 Z1456 21)⟩⟩,⟨⟨(R Z377 u16 16),(R u100 Z1857 100),(R (R Z3181 u58 58) u64 64),Z4090⟩,⟨Z923,(R u121 Z2106 121),Z3515,Z923⟩,⟨(R u85 Z1171 85),(R (R Z2456 u44 44) u64 64),Z3778,(R u85 Z1171 85)⟩,⟨(R u32 Z1514 32),(R u56 Z2767 56),(R Z3955 u78 78),(R u32 Z1514 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1601 u91 91) u96 96),Z2852,Z4004⟩,⟨(R (R Z534 u12 12) u15 15),Z1905,Z3246,Z4126⟩,⟨(R Z986 u91 91),(R (R Z2220 u108 108) u123 123),Z3615,(R Z986 u91 91)⟩,⟨(R u121 Z1271 121),(R Z2593 u122 122),Z3833,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z92 1),Z1729,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4026⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1969 37),Z3323,(R Z4145 u60 60)⟩,⟨(R u85 Z1065 85),Z2341,Z3666,(R u85 Z1065 85)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2646 u123 123),Z3881,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u76 Z175 76),(R u100 Z1796 100),(R u57 Z3112 57),(R Z4047 u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u56 Z2031 56),Z3441,Z4167⟩,⟨(R u85 Z1112 85),Z2388,Z3752,(R u85 Z1112 85)⟩,⟨(R u85 Z1475 85),(R u37 (R u21 Z2710 21) 37),(R (R Z3915 u60 60) u72 72),(R u85 Z1475 85)⟩⟩,⟨⟨Z429,(R (R u100 Z1868 100) u108 108),Z3200,(R Z4097 u60 60)⟩,⟨Z929,Z2135,Z3524,Z929⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3786,(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1519,Z2796,Z3981,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u56 Z2863 56),(R Z4011 u60 60)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u37 Z1911 37),(R Z3259 u123 123),Z4131⟩,⟨(R Z1010 u28 28),(R u37 Z2284 37),Z3619,(R Z1010 u28 28)⟩,⟨Z1296,(R Z2616 u59 59),Z3866,Z1296⟩⟩,⟨⟨(R u65 Z117 65),(R u100 Z1750 100),(R u121 Z2942 121),(R Z4031 u60 60)⟩,⟨(R Z697 u16 16),(R u101 Z1985 101),Z3331,Z4149⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2345,Z3708,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R u27 Z1367 27) u59 59),(R u56 Z2654 56),Z3885,(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u100 Z1800 100),(R u121 Z3132 121),Z4082⟩,⟨Z897,(R u57 Z2070 57),Z3488,Z897⟩,⟨(R u21 Z1133 21),(R Z2408 u15 15),Z3760,(R u21 Z1133 21)⟩,⟨(R u32 Z1501 32),(R u101 (R u85 Z2736 85) 101),(R Z3943 u78 78),(R u32 Z1501 32)⟩⟩,⟨⟨Z465,(R u37 Z1878 37),(R Z3207 u122 122),Z4101⟩,⟨Z936,(R Z2142 u58 58),Z3566,Z936⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2541,Z3792,(R u56 (R u32 Z1200 32) 56)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z2803 u120 120),Z3989,(R (R Z1547 u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 (R u27 Z1558 27) 32),(R u56 Z2814 56),Z3997⟩,⟨Z478,(R u101 Z1891 101),(R (R Z3232 u59 59) u64 64),Z4117⟩,⟨Z946,Z2170,Z3574,Z946⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R Z2565 u58 58),Z3825,(R (R (R Z1234 u72 72) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z64 65),(R u37 (R u1 Z1677 1) 37),(R (R u56 Z2885 56) u64 64),Z4016⟩,⟨(R u80 (R u76 Z597 76) 80),(R u101 Z1934 101),(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z4136 u112 112)⟩,⟨Z1038,Z2325,Z3641,Z1038⟩,⟨(R (R Z1314 u28 28) u58 58),Z2630,Z3874,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),Z1757,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4039⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1997 101),Z3351,(R Z4157 u60 60)⟩,⟨(R u21 Z1085 21),Z2372,Z3716,(R u21 Z1085 21)⟩,⟨(R (R Z1442 u91 91) u96 96),Z2682,(R Z3901 u72 72),(R (R Z1442 u91 91) u96 96)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u78 78),(R u100 Z1845 100),Z3168,Z4087⟩,⟨Z906,(R u121 Z2096 121),Z3510,Z906⟩,⟨(R u85 Z1166 85),(R u79 Z2426 79),Z3774,(R u85 Z1166 85)⟩,⟨(R u32 Z1511 32),(R u56 Z2764 56),(R (R Z3952 u78 78) u112 112),(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u27 Z1571 27),Z2849,Z4001⟩,⟨Z512,(R u101 Z1898 101),(R Z3237 u59 59),Z4123⟩,⟨Z969,(R (R Z2194 u44 44) u59 59),Z3579,Z969⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z2589 u122 122),Z3829,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z89 1),(R u101 (R u65 Z1703 65) 101),(R u57 Z2926 57),Z4023⟩,⟨(R (R Z642 u5 5) u15 15),Z1958,Z3319,Z4141⟩,⟨(R u85 Z1060 85),Z2335,Z3651,(R u85 Z1060 85)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z2642 u123 123),Z3878,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨Z153,Z1785,Z3105,Z4043⟩,⟨(R u85 (R u65 Z862 65) 85),(R u56 Z2019 56),Z3403,Z4161⟩,⟨(R u85 Z1107 85),Z2383,Z3722,(R u85 Z1107 85)⟩,⟨(R u21 Z1461 21),(R u100 Z2689 100),(R Z3910 u72 72),(R u21 Z1461 21)⟩⟩,⟨⟨(R Z378 u16 16),(R u100 Z1860 100),(R (R Z3184 u58 58) u64 64),Z4091⟩,⟨Z924,(R u121 Z2109 121),Z3517,Z924⟩,⟨Z1180,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3780,Z1180⟩,⟨(R u32 Z1515 32),(R u56 Z2768 56),(R (R Z3958 u60 60) u78 78),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2853 u120 120),Z4006⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 Z1906 37),Z3247,Z4127⟩,⟨(R Z988 u91 91),(R (R Z2221 u108 108) u123 123),Z3616,(R Z988 u91 91)⟩,⟨(R Z1282 u91 91),Z2594,Z3835,(R Z1282 u91 91)⟩⟩,⟨⟨(R u1 Z102 1),Z1732,(R u121 Z2939 121),Z4027⟩,⟨Z678,(R u37 Z1970 37),Z3325,Z4146⟩,⟨(R u85 Z1066 85),Z2342,Z3668,(R u85 Z1066 85)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2647,Z3882,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u100 Z1797 100),(R u57 Z3117 57),Z4048⟩,⟨Z883,(R (R (R Z2061 u72 72) u112 112) u120 120),Z3454,Z883⟩,⟨Z1129,Z2390,Z3756,Z1129⟩,⟨(R u85 Z1490 85),(R u37 (R u21 Z2716 21) 37),(R Z3916 u72 72),(R u85 Z1490 85)⟩⟩,⟨⟨(R u65 Z447 65),(R (R u100 Z1869 100) u108 108),Z3204,(R Z4098 u60 60)⟩,⟨Z930,(R (R Z2138 u44 44) u58 58),Z3525,Z930⟩,⟨(R u32 Z1193 32),(R u57 Z2490 57),Z3787,(R u32 Z1193 32)⟩,⟨Z1520,Z2797,Z3982,Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u56 Z2880 56) u64 64),(R Z4012 u60 60)⟩,⟨(R u76 Z547 76),(R u37 Z1912 37),(R Z3260 u123 123),Z4132⟩,⟨(R Z1011 u28 28),(R u101 Z2304 101),Z3620,(R Z1011 u28 28)⟩,⟨Z1305,(R Z2618 u59 59),Z3868,Z1305⟩⟩,⟨⟨(R u65 Z118 65),(R u100 Z1752 100),(R u121 Z2943 121),Z4032⟩,⟨(R u80 (R u79 Z751 79) 80),(R u101 Z1986 101),Z3333,(R Z4151 u60 60)⟩,⟨(R u21 Z1078 21),Z2346,Z3710,(R u21 Z1078 21)⟩,⟨(R u76 Z1434 76),(R u56 Z2660 56),Z3886,(R u76 Z1434 76)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u100 Z1801 100),(R u121 Z3137 121),Z4083⟩,⟨Z898,(R u57 Z2074 57),Z3491,Z898⟩,⟨(R u21 Z1140 21),Z2420,Z3761,(R u21 Z1140 21)⟩,⟨(R u32 Z1503 32),(R u101 (R u85 Z2742 85) 101),(R Z3944 u78 78),(R u32 Z1503 32)⟩⟩,⟨⟨Z466,(R u37 Z1882 37),(R Z3209 u122 122),Z4102⟩,⟨(R u27 Z941 27),(R (R Z2164 u108 108) u122 122),Z3568,(R u27 Z941 27)⟩,⟨(R u56 Z1201 56),Z2557,Z3810,(R u56 Z1201 56)⟩,⟨(R (R Z1550 u78 78) u96 96),Z2806,Z3991,(R (R Z1550 u78 78) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

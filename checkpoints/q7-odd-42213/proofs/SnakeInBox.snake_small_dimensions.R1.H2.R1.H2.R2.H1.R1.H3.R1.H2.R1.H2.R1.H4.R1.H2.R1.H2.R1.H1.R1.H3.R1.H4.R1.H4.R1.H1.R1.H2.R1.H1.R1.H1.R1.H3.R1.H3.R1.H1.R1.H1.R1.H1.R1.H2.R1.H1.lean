import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966247473176) (lf 57349) (lf 57349)) (lf 163831125229612) (lf 12396644407632502292496) (lf 62129856946281)) (node (node (lf 11611021453) (lf 126459138850916) (lf 11611021453) (lf 11611021453)) (lf 132503030849705) (lf 53332555817045) (lf 17114816699)) (node (lf 14295670933) (lf 35738222026805) (lf 53332622835744) (lf 3326217)) (node (lf 55528894275589) (lf 1468229558850871302) (lf 7584161893) (lf 3293509))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 14430134419) (lf 141303419314385)) (node (lf 927837190414786694) (lf 434227) (lf 14832853205) (lf 1139548161054703836)) (node (lf 119307280490633) (lf 69823350956079) (lf 57731139264581) (lf 3293463)) (node (lf 1026919682631049348) (lf 1679437) (lf 62129722662957) (lf 3293521))) (node (node (node (lf 319495) (lf 123158187999296) (lf 319495) (lf 319495)) (lf 4058562945784431820814) (lf 1761367) (lf 2056439)) (node (lf 172051) (lf 101716973740197) (lf 53332690001999) (lf 9445881521099733975230)) (node (lf 14698111123) (lf 35738221944865) (lf 130307497435301) (lf 3309861)) (node (lf 95668787273862) (lf 15906611405) (lf 139104127590573) (lf 3309923))) (node (node (node (lf 9739988966106397196292) (lf 125358553464916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62126769446959) (lf 119311374647448) (lf 16443416757)) (node (lf 10182981044251920580612) (lf 105565532881064) (lf 17114603743) (lf 1157564759124213952)) (node (lf 14899724430) (lf 55531042021381) (lf 495453140528185382) (lf 3326257)) (node (lf 97318121824393) (lf 16040730831) (lf 13503521126143398363182) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 117657945423896) (lf 1106053) (lf 1106053)) (lf 12483674284) (lf 123709085573265) (lf 62129722499121)) (node (node (lf 13758734477) (lf 131956831289446) (lf 13758734477) (lf 13758734477)) (lf 106114751766697) (lf 68725987057749) (lf 68727732019293)) (node (lf 204807) (lf 68723839311925) (lf 141302345441489) (lf 3260685)) (node (lf 99517413531813) (lf 127007486173319) (lf 13282160193960349040680) (lf 3227975))) (node (node (node (lf 11074084997) (lf 105565196386356) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 6174711876) (lf 9445818464107209818288)) (node (lf 44533509398537) (lf 417811) (lf 15101305045) (lf 69827243663423)) (node (lf 118757524668552) (lf 12953575611) (lf 55531981545509) (lf 3244315)) (node (lf 56628003282983) (lf 6241755205) (lf 68726792429613) (lf 3277149))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 12819226791) (lf 135804250415303) (lf 2056419)) (node (lf 12013707411) (lf 9002839869819446395028) (lf 69825364418639) (lf 141304359002353)) (node (lf 14832279693) (lf 35738154827808) (lf 9003056068993060733092) (lf 3326247)) (node (lf 22542605918217) (lf 1695823) (lf 1135039063399170220) (lf 3195245))) (node (node (node (lf 92918464454791) (lf 139652204838996) (lf 92918464454791) (lf 92918464454791)) (lf 62125695672361) (lf 8255152219) (lf 2056315)) (node (lf 117108257235091) (lf 4228358203) (lf 140202699579599) (lf 3187075)) (node (lf 53330676293649) (lf 117111747289221) (lf 9076870068535266394278) (lf 3277117)) (node (lf 128105521160357) (lf 13893165199) (lf 132507192058063) (lf 83572547584016)))) (node (node (node (node (lf 1409359877) (lf 131951596797976) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 132505178579089) (lf 508967238012370992)) (node (node (lf 9731956871) (lf 139654083887216) (lf 9731956871) (lf 9731956871)) (lf 132504104607917) (lf 12839492374438441861204) (lf 68727664902204)) (node (lf 712711) (lf 11658900736126696767532) (lf 1153045214564942032) (lf 3178773)) (node (lf 125906229469349) (lf 647245) (lf 132506789388457) (lf 3195211))) (node (node (node (lf 13221601413) (lf 125356405981236) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 121510599237829) (lf 1007667)) (node (lf 2951695242168969052172) (lf 102266662445202) (lf 139103053717709) (lf 69827176546366)) (node (lf 155035032051730) (lf 17114341567) (lf 486445941139456068) (lf 3178785)) (node (lf 3154436103) (lf 6241755149) (lf 13429788191944442740780) (lf 3211615))) (node (node (node (lf 13356032135) (lf 1835104) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 1108004270019068102) (lf 1859763)) (node (lf 29138736029715) (lf 516147) (lf 123710025195735) (lf 141304358904001)) (node (lf 14765211788) (lf 1153027620231119024) (lf 61029942616103) (lf 3260715)) (node (lf 26940786647049) (lf 6375989319) (lf 62129856897103) (lf 3342701))) (node (node (node (lf 92919001325701) (lf 131955757547606) (lf 92919001325701) (lf 92919001325701)) (lf 62126769446953) (lf 549490837760466970) (lf 8523833435)) (node (lf 10268876933) (lf 8254906427) (lf 9371954918371161194702) (lf 3260675)) (node (lf 1297089473536073744) (lf 116561924366468) (lf 9076870067985174806694) (lf 3244351)) (node (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 132507191861423) (lf 116557896908816)))) (node (node (node (node (lf 2483134469) (lf 105564391079976) (lf 2483134469) (lf 2483134469)) (lf 4094009357) (lf 14430150867) (lf 132507192107185)) (node (lf 13892722831) (lf 132503030800529) (lf 123709890978005) (lf 9445872513900345131228)) (node (lf 1677893641) (lf 4362592315) (lf 6913040483) (lf 3326229)) (node (lf 125905692565637) (lf 1695949) (lf 131957033566376) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3154436111) (lf 9003002018649834406036) (lf 2056437)) (node (lf 936845489248256140) (lf 32988906012708) (lf 9298167940976811344076) (lf 141304358887647)) (node (lf 1794203) (lf 1581121) (lf 486445941139210276) (lf 3293473)) (node (lf 96218610196615) (lf 15906513101) (lf 139104396091597) (lf 3342687))) (node (node (node (lf 22541666164743) (lf 2064508) (lf 22541666164743) (lf 22541666164743)) (lf 35737416622121) (lf 119311441764505) (lf 16980549845)) (node (lf 46730922074117) (lf 106115288703145) (lf 140202833862871) (lf 141304224555201)) (node (lf 12751945870) (lf 140750441873584) (lf 61029808136231) (lf 3211569)) (node (lf 468400752277372936) (lf 6375989263) (lf 69826438291535) (lf 3285391))) (node (node (node (lf 1207006484530069517) (lf 126458870415456) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 91882494582086001678942224) (lf 16846151899) (lf 17114833147)) (node (lf 117108257235077) (lf 16845889723) (lf 53332689952801) (lf 3350935)) (node (lf 29139809902597) (lf 56630687948871) (lf 57731273498665) (lf 3178821)) (node (lf 8560118009301034107016) (lf 62128917192781) (lf 140203773255855) (lf 131951059927056))))) (node (node (node (node (node (lf 155653) (lf 105563317338136) (lf 155653) (lf 155653)) (lf 1433773) (lf 12396716465226540220432) (lf 62129856946257)) (node (node (lf 13758505101) (lf 131956697071716) (lf 13758505101) (lf 13758505101)) (lf 106114751783057) (lf 68725987057755) (lf 16846119099)) (node (lf 117110136283269) (lf 68723839311931) (lf 53332488618016) (lf 3178765)) (node (lf 10773132750418941878276) (lf 1468229559387742214) (lf 62129454227497) (lf 3342661))) (node (node (node (lf 2508919334607006007301) (lf 131952670539816) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 15906250925) (lf 14698569875) (lf 9445818464107210014928)) (node (lf 1187857) (lf 3959857203) (lf 16980353243) (lf 1153060609204256988)) (node (lf 119309428007061) (lf 8523341883) (lf 57731139264549) (lf 3326231)) (node (lf 1368103) (lf 5436448837) (lf 68727060930637) (lf 3342673))) (node (node (node (lf 581639) (lf 125357211287616) (lf 581639) (lf 581639)) (lf 11879702695) (lf 6376054855) (lf 2023651)) (node (lf 1812111379) (lf 828761849185206420) (lf 69825498701911) (lf 9445881521099197104318)) (node (lf 14698373275) (lf 35738289143856) (lf 9003074085041039229124) (lf 3211559)) (node (lf 126455515504774) (lf 14832738445) (lf 130307497500845) (lf 3342691))) (node (node (node (lf 9740061023700435124228) (lf 126458065109076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 62125695688721) (lf 123159866671256) (lf 17114783975)) (node (lf 10182981059645083369476) (lf 105565532881048) (lf 140202699612375) (lf 1157564758318907584)) (node (lf 35736342700049) (lf 1459212463857246212) (lf 131407277777095) (lf 3178813)) (node (lf 101716168335497) (lf 14027448463) (lf 13503584177088541343790) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 132505178595473) (lf 508967238281003088)) (node (node (lf 918828891648401540) (lf 138553901154406) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318390276241) (lf 68725987057741) (lf 68727731888189)) (node (lf 5838675975) (lf 68723839311917) (lf 9445746397716005191888) (lf 3326221)) (node (lf 95119098552453) (lf 127008023044231) (lf 132506789404901) (lf 3293511))) (node (node (node (lf 13221568645) (lf 1474612) (lf 13221568645) (lf 13221568645)) (lf 1062946280693858444) (lf 6174711828) (lf 9445818464106941382832)) (node (lf 1771031555610981269512) (lf 12550840499) (lf 139103322218701) (lf 69827243532351)) (node (lf 118759605084308) (lf 140200686117051) (lf 59930430971973) (lf 3277083)) (node (lf 2751782919) (lf 7315497029) (lf 13429788193594314358828) (lf 3293533))) (node (node (node (lf 13355786375) (lf 139650862661696) (lf 13355786375) (lf 13355786375)) (lf 11745419407) (lf 9076798002144061571270) (lf 2056403)) (node (lf 12013756563) (lf 1098977826827436180) (lf 12913153249393756520526) (lf 141304359002337)) (node (lf 10335977612) (lf 141300197744825) (lf 9003074083391570215076) (lf 3162411)) (node (lf 57727112241189) (lf 5436465223) (lf 1135037413527748780) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 123159664394326) (lf 92919001325703) (lf 92919001325703)) (lf 35737416605713) (lf 6241869851) (lf 8523849851)) (node (lf 12147925139) (lf 4094124083) (lf 14967038159) (lf 3195139)) (node (lf 1297071879269580816) (lf 125907840311429) (lf 8781695141208057757862) (lf 3309885)) (node (lf 128105521225897) (lf 16040845519) (lf 132507192058031) (lf 92368640737296)))) (node (node (node (node (lf 2483101701) (lf 138548666662936) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 132506252353681) (lf 508966138500743216)) (node (node (lf 96216999387271) (lf 139654889193596) (lf 96216999387271) (lf 96216999387271)) (lf 132503030833297) (lf 12839492374438441861196) (lf 68727664771132)) (node (lf 1252047977019752454) (lf 11658900734477227950124) (lf 1153045214564909264) (lf 3227925)) (node (lf 125905424130181) (lf 745549) (lf 131957033582820) (lf 3244363))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 3288719375) (lf 119311307415701) (lf 811059)) (node (lf 114908697043081) (lf 1482805) (lf 14832804045) (lf 69827176415294)) (node (lf 155037179535378) (lf 17114325179) (lf 486445941139456036) (lf 3211553)) (node (lf 6912598055) (lf 3984911095072614285324) (lf 139104396091621) (lf 3244383))) (node (node (node (lf 891803995215036551) (lf 1867876) (lf 891803995215036551) (lf 891803995215036551)) (lf 16040452239) (lf 1108007568621101254) (lf 1728691)) (node (lf 46730922074131) (lf 417831) (lf 140202833862875) (lf 141304358772929)) (node (lf 14765162636) (lf 140750441922744) (lf 57731273252903) (lf 3309867)) (node (lf 216195324652584968) (lf 7449731143) (lf 62129856897071) (lf 3162479))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 62125695639569) (lf 14967087323) (lf 8523833403)) (node (lf 12147957909) (lf 4501284810151336230938) (lf 1843297) (lf 3293443)) (node (lf 1351717) (lf 125358017388676) (lf 1908841) (lf 3277119)) (node (lf 8560081976655523119240) (lf 1712209) (lf 140203773452495) (lf 117657408552976)))) (node (node (node (node (lf 4630618117) (lf 1376296) (lf 4630618117) (lf 4630618117)) (lf 7315365933) (lf 14698586323) (lf 132507192074417)) (node (lf 113811198713999) (lf 132504104607889) (lf 139103322218715) (lf 1153060609606975724)) (node (lf 2214797321) (lf 69823350956091) (lf 194620404039779) (lf 3211543)) (node (lf 125906229436549) (lf 1794253) (lf 1941613) (lf 3211601))) (node (node (node (lf 1105927) (lf 1572928) (lf 1105927) (lf 1105927)) (lf 7449468967) (lf 9002984002601856041108) (lf 2007267)) (node (lf 936845489248256136) (lf 32988906012692) (lf 1826911) (lf 140204578824383)) (node (lf 12550627475) (lf 35738356260913) (lf 130307766132933) (lf 3326241)) (node (lf 127005338443943) (lf 14832738501) (lf 139104396091565) (lf 3162467))) (node (node (node (lf 13745036271621) (lf 2080894) (lf 13745036271621) (lf 13745036271621)) (lf 26941189333009) (lf 123709622509721) (lf 16980549813)) (node (lf 46732801155093) (lf 106115288703129) (lf 15101321431) (lf 141303419248833)) (node (lf 14899429518) (lf 1613893) (lf 495453140528414790) (lf 3244337)) (node (lf 468400752277356552) (lf 4058707078566841466894) (lf 69826438291503) (lf 3309935))) (node (node (node (lf 1207006484530044932) (lf 131956428636256) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 91882494649641645491191824) (lf 14967070875) (lf 16980599003)) (node (lf 117110136316053) (lf 12550824091) (lf 53332555735073) (lf 3178761)) (node (lf 55528894308389) (lf 56630151012359) (lf 7584161895) (lf 3195205)) (node (lf 385069) (lf 53331750395921) (lf 1080995317645164718) (lf 138548129792016))))) (node (node (node (node (node (lf 155655) (lf 1245208) (lf 155655) (lf 155655)) (lf 1532077) (lf 12396716473473078771728) (lf 62129856946225)) (node (node (lf 11610988677) (lf 138553766936676) (lf 11610988677) (lf 11610988677)) (lf 132504104607919) (lf 68725718605909) (lf 1144052860663316666)) (node (lf 204819) (lf 68723570860085) (lf 141302345490649) (lf 3195149)) (node (lf 10773348923201055662084) (lf 127008023109831) (lf 7047258153) (lf 3162439))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (lf 11611185293) (lf 1744981) (lf 9445818464107210014896)) (node (lf 26940249612297) (lf 3557187603) (lf 123709890928845) (lf 2089087)) (node (lf 119309428007049) (lf 8523341871) (lf 59930162520133) (lf 3162395)) (node (lf 3154452519) (lf 6241787981) (lf 68727060930605) (lf 3178845))) (node (node (node (lf 4765048839) (lf 126456722931776) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 6308945990) (lf 2023635)) (node (lf 221203) (lf 1098979476296319140) (lf 69825498701903) (lf 9445881518900173848766)) (node (lf 10403094669) (lf 35738289143840) (lf 9003074085041039229092) (lf 3227943)) (node (lf 1384489) (lf 15906480269) (lf 139104127393965) (lf 3228009))) (node (node (node (lf 9740061028098481635332) (lf 131955623329876) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 35737416605737) (lf 1794139) (lf 17114783959)) (node (lf 10268876947) (lf 101716906541208) (lf 14967070935) (lf 1157563658807279808)) (node (lf 53328528744465) (lf 1459221259950268420) (lf 131407143297191) (lf 3195197)) (node (lf 128104984289445) (lf 14966972615) (lf 13503584176538181550126) (lf 3309947)))) (node (node (node (node (lf 9798992004) (lf 125354526933016) (lf 9798992004) (lf 9798992004)) (lf 3288703013) (lf 132506252353741) (lf 508967238281003056)) (node (node (lf 1215997189231337478) (lf 139653412798566) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 132503030833321) (lf 68725718556749) (lf 68726792364093)) (node (lf 712729) (lf 68723570810925) (lf 1013431976714764496) (lf 3211535)) (node (lf 125905692598437) (lf 117661570228358) (lf 128108608659625) (lf 3342663))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 5704810516) (lf 9445818463007429755056)) (node (lf 2951623176328392572936) (lf 12148170899) (lf 15101305037) (lf 69826438225983)) (node (lf 118759605084296) (lf 12953575599) (lf 57731139018789) (lf 3293467)) (node (lf 6912548903) (lf 5167947789) (lf 13429734148748914294828) (lf 3342685))) (node (node (node (lf 11208351879) (lf 1736788) (lf 11208351879) (lf 11208351879)) (lf 16040452263) (lf 999917878962176198) (lf 2056371)) (node (lf 945853788618653843) (lf 1098979476296204436) (lf 12913288357932669026382) (lf 141304359002305)) (node (lf 120956615032972) (lf 141300197695665) (lf 9003074085041038983332) (lf 3195179)) (node (lf 26940786663433) (lf 6376005711) (lf 1957999) (lf 3260781))) (node (node (node (lf 84122371432581) (lf 125358687682646) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446957) (lf 8255168603) (lf 8389615707)) (node (lf 14295408787) (lf 8254890043) (lf 17114587351) (lf 3227907)) (node (lf 1297089471455625232) (lf 125908377182341) (lf 9076843046387410583718) (lf 3326269)) (node (lf 128105521160329) (lf 14966972559) (lf 140203907735759) (lf 105562780467216)))) (node (node (node (node (lf 4630585349) (lf 139648178307096) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 1080987069898670284) (lf 141303419363565)) (node (lf 113809185431687) (lf 106114751733905) (lf 12839492372788973043788) (lf 68726725247036)) (node (lf 1253401) (lf 11658900736126696718380) (lf 1153045214430691536) (lf 3277077)) (node (lf 99517413499013) (lf 745551) (lf 128108541542568) (lf 3260747))) (node (node (node (lf 13221666949) (lf 131953475846196) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 9003002018649834406084) (lf 8188084274)) (node (lf 792713258540826760) (lf 29140480991253) (lf 16980353237) (lf 69826371108926)) (node (lf 1269907) (lf 17114325167) (lf 468429893160960036) (lf 3244321)) (node (lf 6912532487) (lf 14027432133) (lf 132507057823949) (lf 3293535))) (node (node (node (lf 1122313) (lf 1884262) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 1108007568553951430) (lf 9224480056518695862450)) (node (lf 46732801122323) (lf 516135) (lf 15101321435) (lf 141304224686305)) (node (lf 12819062927) (lf 140750441922736) (lf 61029808365639) (lf 3326251)) (node (lf 468400752277372964) (lf 5302181903) (lf 69826572574799) (lf 3211631))) (node (node (node (lf 756683911430455428) (lf 139652339056726) (lf 756683911430455428) (lf 756683911430455428)) (lf 62126769446929) (lf 14832853147) (lf 8255135803)) (node (lf 14295441557) (lf 12819325107) (lf 53332690051153) (lf 3318163)) (node (lf 29140078370853) (lf 125358554259588) (lf 62129454243941) (lf 3309887)) (node (lf 8560118005452542083208) (lf 62128917192783) (lf 140203773452463) (lf 125353990062096)))) (node (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 3984766962290204639244) (lf 14295916691) (lf 132507191877809)) (node (lf 11745222791) (lf 8855234388183685070992) (lf 15101305051) (lf 1153060609606975708)) (node (lf 18143619751945) (lf 4362592303) (lf 15504023779) (lf 3227927)) (node (lf 810742502202318980) (lf 1794255) (lf 68727060930661) (lf 3244369))) (node (node (node (lf 73735) (lf 116561118134336) (lf 73735) (lf 73735)) (lf 4228243471) (lf 9003002017000365523092) (lf 2007251)) (node (lf 936845489248239752) (lf 29140413874196) (lf 53332690034775) (lf 9445881521099734106334)) (node (lf 14698373275) (lf 35738356260897) (lf 130307766132901) (lf 3178789)) (node (lf 127004935774343) (lf 15906480325) (lf 132507057627309) (lf 3195235))) (node (node (node (lf 22541666164741) (lf 117661971955796) (lf 22541666164741) (lf 22541666164741)) (lf 62125695688745) (lf 123709622493337) (lf 16443547861)) (node (lf 46732801122309) (lf 101716973658265) (lf 140202833862863) (lf 1157564759124345056)) (node (lf 14899724442) (lf 55531042086981) (lf 495453140528414758) (lf 3260721)) (node (lf 128104447402149) (lf 14027448519) (lf 13503584177088541540430) (lf 3342703))) (node (node (node (lf 9731940485) (lf 138553498501216) (lf 9731940485) (lf 9731940485)) (lf 106114751783081) (lf 9224371956933029675162) (lf 16980598971)) (node (lf 12147925125) (lf 16845856923) (lf 53332622934096) (lf 3211529)) (node (lf 55528088969221) (lf 56630687883271) (lf 62129454243881) (lf 3227973)) (node (lf 483373) (lf 62128917192721) (lf 1144046262788145326) (lf 139647641436176))))) (node (node (node (node (node (lf 141838207991812) (lf 116558433779736) (lf 141838207991812) (lf 141838207991812)) (lf 1532079) (lf 132506252353743) (lf 62129856716849)) (node (node (lf 13758472325) (lf 139653278580836) (lf 13758472325) (lf 13758472325)) (lf 132503030849681) (lf 53332555767885) (lf 2072701)) (node (lf 5838675987) (lf 35738221977645) (lf 141302345474265) (lf 3244301)) (node (lf 10773348927599370608644) (lf 118211393151111) (lf 7584161833) (lf 3211591))) (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (lf 15906218149) (lf 51132995510293) (lf 8892402629997261095088)) (node (lf 44532435656713) (lf 483379) (lf 139103322218709) (lf 69827243663455)) (node (lf 101165338624136) (lf 11732696719620923932718) (lf 59930162520101) (lf 3195163)) (node (lf 25841275035655) (lf 7315529805) (lf 68726792429645) (lf 3244381))) (node (node (node (lf 9597689991) (lf 131954281152576) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 122610110881991) (lf 2023603)) (node (lf 417811) (lf 1098979476296319124) (lf 69825364451415) (lf 9408965512754617893054)) (node (lf 14832328845) (lf 35738289045536) (lf 8707908163813707907236) (lf 3309863)) (node (lf 26940786663461) (lf 8707854109071898083468) (lf 1080994217999302828) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 138552693194836) (lf 84122371432583) (lf 84122371432583)) (lf 26941055115281) (lf 6376104027) (lf 16577781975)) (node (lf 99516071190675) (lf 105565532782744) (lf 17114587355) (lf 3162371)) (node (lf 53330676293657) (lf 125908377247941) (lf 9076870068535266394310) (lf 3244349)) (node (lf 101716168319113) (lf 16040714439) (lf 140203907735783) (lf 3342715)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 123709085556881) (lf 4169459615997977296944)) (node (node (lf 1216014783430647814) (lf 138554572243056) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106114751766673) (lf 12839366271999406669900) (lf 68727664902236)) (node (lf 712723) (lf 11658630518499585720364) (lf 1153045214564942040) (lf 3244303)) (node (lf 99517145063557) (lf 126457663250566) (lf 132506789404841) (lf 3162443))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 50583239688212) (lf 1007715)) (node (lf 2951695233922430500872) (lf 12550824083) (lf 16980386013) (lf 69827176546398)) (node (lf 972878684850651272) (lf 140200686117039) (lf 59930162274341) (lf 3326235)) (node (lf 56627600613383) (lf 7315628109) (lf 13429788193594314162220) (lf 3162463))) (node (node (node (lf 13355835527) (lf 1753174) (lf 13355835527) (lf 13355835527)) (lf 12819226767) (lf 1108007568621101266) (lf 1859795)) (node (lf 1220629) (lf 4228276263) (lf 12913288357382577635406) (lf 141304358904033)) (node (lf 14765211796) (lf 106115624272048) (lf 1892455) (lf 3244331)) (node (lf 57727649128487) (lf 7449747535) (lf 69826572574823) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 126458199326806) (lf 92918464454789) (lf 92918464454789)) (lf 35737416572945) (lf 6376087579) (lf 8389615675)) (node (lf 117110136283283) (lf 4228341811) (lf 17114587343) (lf 3252619)) (node (lf 1297089473536073752) (lf 125358554316997) (lf 9076870068535266164902) (lf 3211583)) (node (lf 6789194545579406164104) (lf 16040714383) (lf 140203907735727) (lf 1179664)))) (node (node (node (node (lf 1409392645) (lf 98967321215016) (lf 1409392645) (lf 1409392645)) (lf 7315234853) (lf 1080978823360118928) (lf 132507192107217)) (node (lf 11745239183) (lf 132504104607913) (lf 12839492374438441812044) (lf 141304224719069)) (node (lf 2214797333) (lf 1564735) (lf 1859683) (lf 3293461)) (node (lf 125906229502117) (lf 181425459019852) (lf 131957033582760) (lf 3293515))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 8117540287063797563540) (lf 2023669)) (node (lf 936828446616682632) (lf 33538661720085) (lf 16980353229) (lf 572024230268092478)) (node (lf 1532059) (lf 1144019871287689390) (lf 486444291670442020) (lf 3277089)) (node (lf 10847144907794660253702) (lf 14832771277) (lf 132507057823917) (lf 3318163))) (node (node (node (lf 22541129293831) (lf 1966192) (lf 22541129293831) (lf 22541129293831)) (lf 1450033) (lf 123709622509781) (lf 16980549861)) (node (lf 29138736029701) (lf 4161159206) (lf 123710025162959) (lf 141304224686273)) (node (lf 14966546575) (lf 1153027620231119024) (lf 61029808365607) (lf 3178801)) (node (lf 468396903785332744) (lf 7449862223) (lf 69826572574767) (lf 3244399))) (node (node (node (lf 1207006482650996740) (lf 125359358771296) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 91880723694654925561987088) (lf 14967070931) (lf 13946306041455445753914)) (node (lf 99516071190661) (lf 12819325083) (lf 53332690051105) (lf 3326211)) (node (lf 55528357437477) (lf 1630279) (lf 7047274597) (lf 3350935)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 131407143362735) (lf 126453501706256)))) (node (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 11879686309) (lf 14698602707) (lf 132507057660081)) (node (lf 13892706439) (lf 1466419) (lf 139103053766869) (lf 1153060609606910172)) (node (lf 17593863929864) (lf 8523358271) (lf 1876069) (lf 3277079)) (node (lf 1026915284316102788) (lf 14631420108) (lf 62129722662989) (lf 3260753))) (node (node (node (lf 122887) (lf 117660629778496) (lf 122887) (lf 122887)) (lf 7449600047) (lf 9003002018649834291348) (lf 2007219)) (node (lf 1204243) (lf 32988905898004) (lf 69825498701915) (lf 9445881521099734106302)) (node (lf 12550627475) (lf 35738356162593) (lf 128108474179749) (lf 3227941)) (node (lf 127005338427527) (lf 13758931085) (lf 139104127590605) (lf 3228003))) (node (node (node (lf 22541666230281) (lf 123159530176596) (lf 22541666230281) (lf 22541666230281)) (lf 35737416622097) (lf 123159866687700) (lf 16443547829)) (node (lf 10182836929063844724740) (lf 106115288604825) (lf 15101321423) (lf 1157564759124345024)) (node (lf 122058542629006) (lf 46734412128261) (lf 468430992672604198) (lf 3309873)) (node (lf 101716705222823) (lf 14966989007) (lf 13503584177088541540398) (lf 3252619))) (node (node (node (lf 95117487743109) (lf 139653010145376) (lf 95117487743109) (lf 95117487743109)) (lf 97318524493969) (lf 1810525) (lf 17114816731)) (node (lf 14295408773) (lf 1126004372998078618) (lf 53332622934048) (lf 3227913)) (node (lf 55528894341157) (lf 1468220762757849094) (lf 7047274537) (lf 3260741)) (node (lf 483375) (lf 12396716473473078771788) (lf 1974385) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22561bc84c10889 0xb0e161863f0599 0x1aca44bc0fd032a 0x8940a548998cd6) (w 0xcac19782089137 0xcbe1df808a8657 0x1a7e35186390d3d 0xa84351c0db0575)) (q (w 0x1994274844a913b 0x16402e8006913f 0x151c31d854c9143 0xc940d282d68a8f) (w 0x1cf43a781850402 0x1b9c37686e90dde 0x19442b4454d800e 0x173c35848a38c8e))) (q (q (w 0x191432586bc914b 0x16cc01a8372914f 0x19ec34c84350872 0xe7a454c41b0cb2) (w 0x10da455c4df09aa 0x10e221bc43f0c7a 0x10fe32c86990c96 0x22b632c86790d31)) (q (w 0x1a4a457c665089d 0x191422948b18cd6 0xb6c40c444d889a 0xcb4104445385ba) (w 0x14642ad48b38652 0x19e4366869c916b 0x22e607d8438916f 0x1e4245dc5ef04a9)))) (q (q (q (w 0x1f643e648bd8fc6 0x1a7245fc7a90f9b 0x196c45b48c18cf2 0x2316369850e9187) (w 0x822463c6cb1181 0x117442648c9866a 0x15ec30848cb90a2 0x214422d884e919b)) (q (w 0x234633586ae919f 0x200a469c2a10579 0x235622987ff05b2 0x1a6a46bc66b0d61) (w 0x198445c48d98cf2 0x236e0c482089173 0x21da46ec31f0d65 0x1f8c39348df8aee))) (q (q (w 0x238632382c68e4f 0x822471c71b0225 0x8e416b48e58512 0x166c3504239847a) (w 0x3ec41548e788fe 0x1a7a475c84d11d3 0x1bd439048ed8b66 0x18fc326869a8deb)) (q (w 0x23be0d182d68e43 0x114c41482df102d 0x196c32c882c91e3 0x1d4c3db8796905b) (w 0xb1a479c201072e 0x23de07788f5855a 0xd4247cc3d50889 0x196c34e48fb852e))))) (q (q (q (q (w 0xd5e198835691fb 0x1d5610086f90ea9 0x58247fc4190871 0x18cc29a49018662) (w 0x241633e82089207 0x1c72483c4ed115d 0x1be4391471d8fbe 0x242610f82088e47)) (q (w 0x1a7a485c63d0d39 0x243e25b890d8b72 0x244640885811019 0x23f2489c31f068d) (w 0x245e25a89158cf2 0x1a7a48cc1350199 0x1b5c1ac491b8b36 0x136c226491d852e))) (q (q (w 0x248633886b2923f 0x142a491c67b08f9 0x1d4c10049258956 0x249e2e786b48ea7) (w 0x56a494c4af11f9 0x173c2ad492b8272 0x1384480492d8a32 0x24be1c2884e9203)) (q (w 0x32498c31f05ad 0x24d6078893381ca 0xf9423dc47b09e1 0x1952278c16102b2) (w 0x22f43ea49378d06 0x24ee2f08939872e 0x1bb249ec6790d79 0x1c3a7893f8fbe)))) (q (q (q (w 0x152411385c89283 0x24fc3c949438a86 0xae249fc397000e 0x1f7c3c949458542) (w 0x25263178532928f 0x11f24a5c4c30889 0x15124a6c1390946 0xa8416b494f8b7e)) (q (w 0x56c17b833692a3 0x1be437b495382c2 0x10a41ad85428def 0x23d607588f48df3) (w 0x160c4aac17b03a9 0x10ac061813092af 0x2566335868e8187 0xe7a4adc31f12a1))) (q (q (w 0x18ac31283dd0b7a 0x18ac111862292bb 0x258631185cb12bf 0x258e12181df0381) (w 0xd224b2c6810411 0x169434849678612 0x25ae302869092d3 0x1a3a4b6c3fd0a01)) (q (w 0x1bb4003496f8b36 0x90c1aa49718dde 0x4dc0ae49738492 0x214c2ce885692eb) (w 0x24de20f893692ef 0x1f724bcc3090d25 0x166c313497b8eaa 0x25fe1d5868e92fb)))))) (q (q (q (q (q (w 0x8224c0c0cf085d 0xc5c35849838376 0x261612b8605069e 0x214a4c3c0db11a5) (w 0x2504100498986c2 0x262e31882ba9283 0x36c4bcc9790612 0x1d3e3a78200931b)) (q (w 0x14c24c7c63305ad 0x1e4c1cb49918c5e 0x264e09c847c8f27 0x15124cac67f09ce) (w 0x9c44ab49978b86 0x266606d82bc92af 0x8aa065c0cb0561 0xff43f742b18102))) (q (q (w 0x267603e81529337 0x1bb637786ed1141 0x1aca377c5c10a89 0x120449f48a18c62) (w 0x1ba43738006933f 0x1ba609a815c8dcf 0x19fc4d0c4e70d8d 0x26961ad84289347)) (q (w 0x1afa4d3c139073d 0xc6c4bd49a98cf2 0x1abc359823f0bc2 0x26b61b685489357) (w 0x47a4d7c59d0d1d 0x4d40a749b181ae 0x26d604080b89367 0x1c924dbc6310d25)))) (q (q (q (w 0xa4c05c47258fc2 0x26ee1b684369373 0x10524dec3330d8d 0x26fe05a80bb0106) (w 0x53a4e0c4b50871 0x33c21549c38272 0x271e20c844e938b 0xbf617e82fb0ca9)) (q (w 0x27262d2830d0d21 0x22f61cb88bd0f61 0x1a044de49cb899e 0x92e12580a0937b) (w 0x269a4e6c26f0691 0x22ac0b0815d07d2 0x27461ad8436939f 0x10ea4e9c3dd0a19))) (q (q (w 0x18cc29949d58832 0x18924ecc2bd13af 0xb124edc62b0772 0x88c34d864d043e) (w 0x277e0cb88b293bb 0x1aba4f0c0970175 0x2040a949e38b9e 0x279e2fa820893cb)) (q (w 0x11424f4c4d70895 0x87c16149eb8842 0x17c3f749ed86b2 0x27c627086c093df) (w 0x1dea4f9c5190ab9 0x27d63cd877b8fc6 0x814155819f0589 0x27de0b982c2840b))))) (q (q (q (q (w 0x23ca4fcc3e70bf9 0x156a4fdc5d90bb6 0xa4445949fd8c5e 0x144a4ffc35306b2) (w 0x136c2894a01880e 0x101c26b85129407 0x134424e850e940b 0x28262ce8690940f)) (q (w 0x282e09680270255 0x22ca506c0f30585 0x283e1a98359051e 0x1a74508c64d058d) (w 0x10a4216847f019e 0x285623f88b09427 0x271a50bc13705fd 0xa41614a1988ae))) (q (q (w 0x4dc0a74a1b804e 0x287e2bf8854943b 0x2422510c5b30d35 0x12c2b64909848a) (w 0xb3415589089447 0x10ea166c359058e 0x173c4684a2581f6 0x18ec32882c4944f)) (q (w 0x18ec32882c89453 0x198420c8a249457 0x28b61dc8514944b 0xd4a37bc6f7000d) (w 0x16144414a2f862e 0x9cc3fe4a318b0e 0x25c0b04a339122 0x28de203862a946b)))) (q (q (q (w 0x183251cc4d9115d 0x17343634a3b8b9e 0x28fe0178152947b 0x1a82520c5190abd) (w 0x29162cd8a438cd2 0x2d2523c9650d7d 0x1952524c049009a 0x9cc3f74a4b8cd2)) (q (w 0x129c21c4a4d90ae 0x294625d850e949f 0x15c2529c51d0acd 0x17bc4b24a558b9a) (w 0xe7a52bc6c50d82 0x1df252cc6bd0cfe 0xd944a3c397128e 0x29762ce85a314b7))) (q (q (w 0xd6252fc58710ad 0x19242a54a618522 0x82419986c094c7 0xb341a94a6592ca) (w 0x1b0c32086c4859b 0xbc112819e8d87 0xcbe018832e8d8b 0x32a125c04d0495)) (q (w 0x116451240cb85f6 0x289632d88c685f7 0x1bba4a7c657129d 0x19744d646ef8cae) (w 0x23e626488f8935b 0x1a509c65b1425 0x1bac00346f38de6 0x1e37880068dd7))))))) (q (q (q (q (q (q (w 0x802378c74b0401 0x1d44100474b8e9a 0x1d363c783968403 0xe5a3a8c791072d) (w 0x1e5c1cb478f8f2a 0xe5e3cc83968f23 0x146a3cac7bf0a35 0x1ef428d47978f86)) (q (w 0x1ef63e0851a8f33 0x19da28dc7bb0a35 0x1f9433b47bb8fce 0x1e163f087848cef) (w 0x1f4a3d7c7e10f5d 0x1f8437847bf8fc2 0x1d363f0874c8de3 0x1c1228dc7e10a35))) (q (q (w 0x1f8c3b247058fc6 0x1f063f187c88ecb 0x1d2a375c7e30dd5 0x1f8c3a8474b8fc6) (w 0x1e663f187988ea3 0x1c4a37fc7df0dfd 0x1f7c39f47138fbe 0x1d163ef87448e7f)) (q (w 0x1e223bec7df0ef9 0x1f7c3e247898fbe 0x1e563ef87948f87 0x1c223bfc7d90efd) (w 0x1f643ae47098fb2 0x1e7e3ec879e8ebb 0x802003c7d9000d 0x1f643c742018fb2)))) (q (q (q (w 0x1c5e3db87168f1f 0x1ce2396c7b70e59 0x1edc3c047398f6e 0x1e2e3db878a8f03) (w 0x1eaa3d0c7b70f41 0x1edc3da47ab8f6e 0x1bce3db86f28f6b 0x1cba3c8c7b70f21)) (q (w 0x1ddc3a4472f8eee 0x1c063bb87008e93 0x1db238cc7770e31 0x1ddc385476d8eee) (w 0x1cee3bb873a8e17 0x27723b0c7770ec1 0xe6c45447778cb6 0x1f160bd89d88f6f))) (q (q (w 0xae23e4c17b0a71 0x214a3e9c17b1206 0xa8c4a047d98b0a 0xaec0bc87df854a) (w 0x103431147e1857e 0xa8415d47e38b6a 0x163c2f386248fcb 0x22a613a83468fcf)) (q (w 0x223a481c58110a5 0x21924ecc8850b02 0x22224eec8610b02 0x142a533c5770b02) (w 0x1074006450b880e 0x76a535c8b914d3 0xcc41a94a6d80be 0x29b61398a6c94df))))) (q (q (q (q (w 0x10f2538c17b0571 0x18c45384a7386b6 0x17343584a759412 0x29de32486690ae2) (w 0x29e6122824f0169 0xaac019c0330589 0x9141048205840a 0xb341ac83530eee)) (q (w 0x29ee3bc83628eef 0x29f616186c502a5 0x29fe299862f0d1d 0x23ca540c3f90a05) (w 0x89c2e34a8385d2 0x19340a9869b096e 0x2a1616182c70d8a 0x1a7c34e82231209))) (q (q (w 0x2a1e4c58692920b 0x2a260d481af1281 0x1832545c6790d81 0x196c3bb4a8d8b9a) (w 0x1bc43b183128eef 0xaac10282c6951f 0xa3c1418208840b 0x76c02a80bc851f)) (q (w 0x2a460e281730d8a 0xd3a549c10512e1 0x6b42ae4a95862e 0x7540bb8752952f) (w 0x2a6619282d50646 0xe5a490c4bf1241 0xe5a54dc3f507f2 0x140430984c50b3e)))) (q (q (q (w 0x1bcc54c89211536 0x17402c81050dee 0x19c42384a9d823e 0x2a8616a81d8953f) (w 0x2a82551c0eb0019 0x3140994aa58236 0x2a9e33886ae818b 0x2aa627c86071536)) (q (w 0xb2c2e3864d0d41 0x54c36280810106 0x167c3054aab8cb6 0x12fc3568791155b) (w 0x1d4c55484fd098a 0x1142554c3230eaa 0x181c35a4aaf8c96 0x2641cf4ab189f2))) (q (q (w 0x2a9e25f8aa69567 0xe5a55ac6071536 0x131425f86ad155a 0xc8c3aa8ab50a02) (w 0x1ac43398754956b 0x2ade49086071536 0x184a55cc1ad13e5 0x285a473c50311ce)) (q (w 0xa3c33e8abb8556 0x17c5504abd86aa 0x2b06082893e957f 0x15a2561c6690d39) (w 0x71c29985170b32 0x2502562c1c50346 0x75c16b817d054e 0x17343028ac4958f)))))) (q (q (q (q (q (w 0x6b443186670bfe 0x2b1643085ff13ba 0x18cc56381d10a65 0x2b1416b8109020a) (w 0x21842ff89dd0c0a 0x1402562c26904ba 0xd22563c6110d5a 0x30c2384ac984e2)) (q (w 0x1d543958a9b0ce2 0x1ef431a40c38402 0x139420f894c88e3 0x1084066494d8cf6) (w 0x4d4566c2ad1597 0x5145244acf81d6 0x120425f8a9e9493 0x25c439487930262))) (q (q (w 0x2a8406c80d300b2 0xfe41fa8323153a 0x2b3c0064a9d958e 0x2ec0488ad180fa) (w 0x2a743fa8ad3817a 0x15456383fd07e6 0x8141474ad59542 0x2a7456a87f5069a)) (q (w 0x2b1c1fe865b038a 0x4143798a98869b 0x2a66550805d00b2 0xd364268aa50699) (w 0xe7a56ac6cd10b5 0xd3456a4095812a 0x2b5e08b842a869b 0x167c49f4ad989f6)))) (q (q (q (w 0x1f3c2d84adb82fa 0xeac2174add8f22 0x41456d8add090e 0x76410b81ab022e) (w 0x175408d868703b6 0x248456c86130c22 0x76c297842895b7 0x2b8608e842a95bf)) (q (w 0x36406981090ded 0x16437b4ae3823e 0x2b960828ae300ba 0x140424384c5072d) (w 0x2b94573ca9b0a06 0x2b6e56d892115d3 0x2b6a575c5250c69 0xbca1a6c84d069a))) (q (q (w 0x45c2164aed8266 0x1d3a577c1db0a5e 0xd3456a4af1834a 0x2a765528a9c869b) (w 0xd3443a8adb10da 0x10a21a6c6cd109a 0x2bce1b28ad58902 0x2b9454e8ae90f06)) (q (w 0x2b1c1fc8aa100ba 0x12fc27f4a9d954a 0x2a7456d4ac78902 0x2a2a54ec587109a) (w 0x2bde3328af589da 0x2a2a57ccabd0ff9 0x12ec57c8afb8cca 0x2be654d848109fe))))) (q (q (q (q (w 0x140c309847f1235 0x2be65728af895fb 0x2bba57fc021085d 0x1a7c443847f15c2) (w 0x2b64309859b11b2 0x14a431a4b018cb6 0x4640ed81d905a6 0x10a423680d906ca)) (q (w 0x2a6c24084ff0856 0x2b941fc8b038f06 0x213454e8b0115fa 0x10aa1a6c587069a) (w 0x1a8408e8a9d88fe 0x2b64309859b15de 0x59c42186790cb6 0x161c5728b02823b))) (q (q (w 0x19e408e88e707f2 0x161c426834d0cb6 0x212c5528ada823b 0x33c5424aa582ce) (w 0x2b9454d84810856 0x196c0e2811505ce 0x2bf42ff84f30dc6 0x13cc08e86e3154a)) (q (w 0xd3442685870bfe 0xd3633e869c823b 0x582542cac715cd 0x121c5404aa58122) (w 0x2aac114832e95b7 0x4043508153087a 0x1934573c65b096a 0x2bbe20c85ff038a)))) (q (q (q (w 0x4040a986c50595 0x2bbc57ec65b096a 0x4045554aef838a 0x1ab427e4aab896a) (w 0x2b9c3268afc9603 0x2aae55587f295cf 0x1b34276833115f5 0x2aae5778aaa95fb)) (q (w 0xd8a581c21f033d 0x2c16298853302fa 0x472573c41915cd 0x1e9424a411d95de) (w 0x2c1e2338aef8e9a 0xef4165803706e5 0x1a7434f843d0c9a 0x106432d84b50202))) (q (q (w 0x2a84376874e9613 0x12d435046ed863a 0x14640d6855e9617 0x47608e884e961b) (w 0x2ac2587c3c10d39 0x1aba588c4fb1552 0xe5c2ea860b148a 0x11fc243848109ee)) (q (w 0x2c441918aa90eaa 0x2aa631882d6948b 0x1754339848711e5 0x248435a86b309fa) (w 0x2c5608d81d69627 0x2c4e58984f715ad 0x97432d8b11148a 0x30a522c58704d2)))))))) (q (q (q (q (q (q (q (w 0x13ec55884f90646 0x16c42ea860a8187 0x1f442438481072e 0x182c1d584289623) (w 0x12fc26286ad0f22 0x1d543a98b1109fa 0x118c2274b118646 0x30c5888b12962f)) (q (w 0x9a412e8687148a 0x1b3454540c38b0e 0x2c462cd860a948b 0x293436683311579) (w 0x9c42ff885b1076 0x2c6e19883549633 0x30c58c4b1d8d9a 0x2c6658e88748187))) (q (q (w 0x30e42680c30239 0x17406c83610045 0x2b1c5744b1d82fa 0x11fc45b885a95d3) (w 0x2be258fc65b0a06 0x9cc42d86cd0662 0x182a57ccae9163e 0x2be441d4b1f87ae)) (q (w 0x30c426811d04e2 0x95c5748b1895f3 0x47457c8271107e 0x2a4a061c0c3109a) (w 0x75c0be8a938212 0x2c662e7860a95f3 0x9cc2ff81c51555 0x2562061c0c3023a)))) (q (q (q (w 0x974589411d8912 0x235a555cab104d2 0xc5c5558867158a 0x1a9436e825706aa) (w 0x182a555c4f30bfe 0x167455a8ab7158a 0x2aac574886710c2 0x2aae134825d0b0e)) (q (w 0x472558c4890a05 0x2124421883d0b3a 0xc3a08ec2711556 0x2ad63788aab8ec6) (w 0x2ade34a868f05da 0x2a6a574c59d0912 0x140c33682ed0eaa 0x29fa589c6950d1e))) (q (q (w 0x2b5a590c59d0912 0xba455a4ad78912 0x6541e0822a9647 0x8241cf80fd02a6) (w 0x4e409b800d15a2 0x5740488099012e 0x2162568cacf02c2 0x19b454d4b2595ae)) (q (w 0x122428186090d1e 0x2c965928ae510b2 0x7440e38af90e9d 0x1a3c53f82ed164f) (w 0x2c8c5044b298d2a 0x173456286c70cd2 0xcc459484fb0c16 0x974138858709da))))) (q (q (q (q (w 0x1994430859d04d2 0x19bc59385329647 0xf5c5414b278c5e 0x161c280860b158a) (w 0x25c2541c26904ba 0x6ac29c811f003e 0x41416b81c7039a 0x1e4c3aa82a705d2)) (q (w 0x282454183f51536 0x2c4c2458483164e 0x2184434859d1646 0x161c1598b2510ce) (w 0x30c08e826904ba 0x210c574883c823b 0x974134811d1092 0x47606182b304e2))) (q (q (w 0x19b4176874d1555 0x1a5434783f507f2 0x2c842ce81770c26 0xa9c31a4a838912) (w 0x1e443a987bd1557 0x173c2eb85d5097e 0x169456c861109fa 0x1224335868f0b46)) (q (w 0xce415985871506 0x26f41478ad0958b 0x2b4619884ed0cca 0x2ba619382010ee5) (w 0x17fc4bb4b2385d2 0x221c56885cd0c1a 0x216454187f5158a 0xce42c382b302ca)))) (q (q (q (w 0x6941538752958b 0x14bc29281d50c6a 0x17402c84290de6 0x140c54d8adf08da) (w 0x1402568c5a109fe 0x2a6c1cb861107ae 0x193454882ca964b 0x26f4363828f0c72)) (q (w 0x33c19887fb0b9a 0x12ec1f983fd0c1a 0x13fc2818ad10856 0x224c3328b250902) (w 0x2b6c0828ae5150a 0x3641b24a85910a 0x2b943c1842b0852 0x122428183f91506))) (q (q (w 0x30c1598ac5150a 0x2a1619c8587023a 0x18bc33689471609 0x2a16542884c928f) (w 0x12043618ad11519 0x2b944498b2509da 0x2b6c18b831f020a 0x22144248167068e)) (q (w 0x59c5418842951b 0xd1c11f8b129523 0x167454181770c1a 0x1bb2562c4891642) (w 0xd1c181830b020a 0x2a4456288430692 0x2c92376c2b3151a 0x8fc3aa8b130906)))))) (q (q (q (q (q (w 0x1834181830b07f2 0x59c1a483470c26 0x219c430883d0b3a 0x47454286e50dda) (w 0x161c06185ff09e6 0x1bb60188372823b 0x2a3621e8a85877e 0x2a46330810102a6)) (q (w 0x2adc23f8ad18832 0x9c412e82690b3a 0x272a589c8590566 0x2ca645886930cda) (w 0x272c3a982e90d61 0x2c4c4294b2b8f22 0xd8a589c11d0186 0x2cb60ed853900ba))) (q (q (w 0x17943aa82e91131 0x8fc1a3830e965f 0x2cb40bb8b2f03fe 0x1de43ea8b050a32) (w 0x2c943a687510eda 0x1a3c24184fb09ea 0xfd41fc89471412 0x251e2ce86130c1a)) (q (w 0x1a4a592c4eb0899 0x19943634b2d8cde 0x21644a38852965f 0xacc08e84251626) (w 0x2a4208ec5870186 0x54c36282cb0ca6 0x122442e86610202 0x9741348ab708fe)))) (q (q (q (w 0x16740e282b304e2 0x59c54146c590da 0x21cc3628947158a 0x161c159811d10da) (w 0x8d435840c38186 0x8d435a411d8462 0x1b3446c46c58462 0x100c57287a2928f)) (q (w 0x2b1c57283969507 0xb5429481d6958b 0xc5415382f30c6a 0x11bc23687690ea6) (w 0x4244e580070de6 0x2bea237c3390566 0x1b5c4a385bb0656 0x34c562846e95cb))) (q (q (w 0x17c133825b023e 0xf341b0835d1506 0x2b163a8879a88df 0x75a589c2e70585) (w 0x2c6a598c0590082 0x192c2274b338da2 0x16ec34d8b358c82 0x12ec36b8abd1166)) (q (w 0x59427e88570fde 0x1f043ac4b378cb6 0xe9c59cc27b0b5e 0x2b6459b4b3b8422) (w 0x13cc08a84631076 0x2b6642c8167084a 0x2cde3a687c70b5d 0x10a259ec211074e))))) (q (q (q (q (w 0x11be27f850308de 0x11bc41d826f1505 0x140c27f83cd06ba 0x11be0618ad90852) (w 0x8bc541c05d03ad 0x1d843c0827b06c6 0xeac2d787d10f9e 0xd523b0c2110a5e)) (q (w 0x2cfe2dd8ad99166 0xe7a573cae710c9 0x654228800d070e 0x8ac320864b096e) (w 0x16ec040869b0d3e 0xd543f884631166 0x2b3c4a686d71612 0x13cc08a865b15ce))) (q (q (w 0x2b9e0b28257038a 0x20f420c84b51521 0x2cda573c16715ce 0x2aa408e4b418422) (w 0x1aba554c231045e 0x18bc28c8b438bc2 0x2d1e3788756968b 0x7c29c4b4984f6)) (q (w 0x30c57388589697 0x2b142014ae788de 0x2d2419182d6958b 0x14e4319820d038e) (w 0x2d3656283a30a62 0x14e431981c705ad 0x2cec5a64b4f8a62 0x16ba5a6c3391552)))) (q (q (q (w 0x1bdc3c14b518422 0x2d5600f8b5386c6 0x2d5429c817d127d 0x12fc0608109166e) (w 0x1b9c38880e2966f 0x2d66364893c96af 0x14e45adc01f023d 0x424375817d00ba)) (q (w 0x1e6c3e08b51020a 0x1ec426747c18806 0xf345a64b5d8dd6 0x2cdc08f4b4d897e) (w 0x2d3402f826707f6 0xf343e04b37879a 0xc5c36b8afa969b 0xe9c5a7885710b6))) (q (q (w 0x2d3625d8b4d0746 0x28c5268ae510b5 0x12ec2818b37169a 0x2d3a572c65b09fe) (w 0x2b1459e831f0746 0x12fc1e680c31076 0x2d36137883a966f 0x2d3a5afc6c915f5)) (q (w 0xe8c1d386c1062e 0x1f0436486790cca 0x21125b0c85710b6 0x24f42e685e71572) (w 0x211c42586c90cca 0x2d3459b8b6096c7 0x12ec23780c315ca 0x2b9c28184ff079a))))))) (q (q (q (q (q (q (w 0x2b962f086b088df 0x2162573c6330abd 0x8c4b8446f88de 0x149c08d81170212) (w 0x1c1431a80790a4a 0x4143ac875b05d6 0x8e108827b1692 0x71c03cc23105ad)) (q (w 0x29fc1078631164e 0x1a4a382c6950d1e 0x8445a4866f0046 0x25c43b340238b4e) (w 0x75c349817d061e 0xb5c08d81090c62 0x7fc118822f020a 0x59438282110046))) (q (q (w 0x1c16159802382ce 0x1784593c5190c69 0x1f6c4798b2b054e 0x47410785a70f22) (w 0x19ac45884bf0d1e 0x2cae28183cd0186 0x1e8434785a70805 0x9ec5a4875f0cde)) (q (w 0x2d861078694966f 0x1e7c2014b658b52 0x2ca6594830f0ed2 0x100a5b3c35d0851) (w 0x2cb25b4c7530f42 0x2d9459b4b6b8606 0x2ca259bc503079a 0x2ca628183cd0566)))) (q (q (q (w 0x169c1d189910d1d 0x2cdc0ff8b2896db 0x1c142818b6d16ca 0x2db41e68b689653) (w 0x100a59bcb6b0a06 0x96459b49f593ea 0x2ca63828b651652 0x2cde4328b3310d1)) (q (w 0x2d9642d8b3310ad 0x1c145958b29169a 0x1c1623782570186 0x13fa594c4ed1095) (w 0xacc23787050046 0x10c2af40238186 0x8d411789f288df 0x1d6408486ea8e0b))) (q (q (w 0x179c4454b2b84f6 0x2d8e5b18848969b 0x2da602e80d9023d 0x156a5b6c5190a65) (w 0x2d3a5b7c3d107ae 0x2d445824b7196a2 0x5f437b87830fa2 0x14cc3b0853496e7)) (q (w 0xb5c084863316e6 0x1d86118822f020a 0x1bdc5aa87d116e1 0x4140e8817d023e) (w 0x2d6e02e8b5a96e3 0x5f408f80c10ded 0x1042374b7383a2 0x2dd603d80ac88df))))) (q (q (q (q (w 0x2cdc1988b091125 0x245c41e4b0986aa 0x245e58488491096 0xd8a584cb510a65) (w 0xe9c5a84b378746 0x2de6276889296ef 0x18aa5bdc31705ad 0x14642984b7d8bce)) (q (w 0x2d2e0be8b4a96ff 0x1f443738b731505 0xe4c2014a838f8e 0xebc29c4b81872a) (w 0x34c24a4b838752 0x1e4c3c789710f52 0x2ce61088b38970b 0x4245c3c1050dd5))) (q (q (w 0x5f45c4c27b0eb2 0x2d6c5604b8b841a 0x2cc45c18b410a72 0x2b41d8807a9583) (w 0x1b9c3868703011e 0x2e2c08481050dd6 0x2b0410681d102fa 0x13dc27a8467098a)) (q (w 0x46c16a81d6971b 0x2ce4299862f0d66 0x2aa40b28b8b1706 0x1f5c1e785e0971f) (w 0x18bc5ad89710d5e 0x14cc29c8b31020a 0x2aa459d8b8b16da 0x2c1421385309677)))) (q (q (q (w 0x1e0c3ee8b77168a 0xe940e38b731506 0x2b0416a8920960b 0x4240828b0503ae) (w 0x2cec02f83f7023e 0x2aa45c68b8f0a02 0x1a7a582c0230186 0x193434e4b3b967e)) (q (w 0x2d0259fc65b0596 0x33c5894b45875e 0x4540b981d1023e 0x2c4e0b38339038a) (w 0x1d4418d87d515c9 0x14cc5b6862f11e6 0x2d145898b739706 0x8c0618467098a))) (q (q (w 0x2e2e582826504b2 0x2e365a887550fa1 0x24825c7c48101c5 0x2e465c68b450636) (w 0x14cc5b6862f1355 0x2e3429949ab9722 0x1ad4357831b0c5e 0x2c4c1d289ab079e)) (q (w 0x8c0618b8b0a02 0x2c14132825902ce 0x2c1633986b29357 0x1c2c5ba4b138636) (w 0x2d0459c87d107b2 0x1c2e23383af16a2 0x2dd636486cd108d 0x2dd442586d71121)))))) (q (q (q (q (q (w 0x2b4383807a9717 0x3040848b2b12e2 0x7440be820d023e 0x119c27a89cb07b2) (w 0x1ebc2674b9189ee 0xe4424380e30e22 0x2e445c9c0c108ce 0x5f427b81d1023e)) (q (w 0x18cc2984b918566 0x2d445b882d7084e 0x3040e381091506 0x2e4411881d1023e) (w 0x7440be811f1726 0x272a5b8c4f70566 0x5c0564b9188ce 0x2d52385c70b1672))) (q (q (w 0x8443854b55884e 0x2e441ec8b550a72 0x1c2e5c1811f0182 0x1d625aac31505e5) (w 0xb5a3acc27b170e 0x4144b88771064e 0x14cc319875903fa 0x17402f81cd1672)) (q (w 0x13dc59884f50e16 0x2c22385cb711706 0xb5c08286331506 0x2e0c3858231045e) (w 0x1c2e27b8b711662 0x59413d8af90eb5 0x1d660e381d1041a 0x414084899f0ec1)))) (q (q (q (w 0x1d660be81650eb2 0x1d641c1c38307b5 0x1e343828233046a 0x2e2408481050dee) (w 0x5f427d8165041a 0xea41d78b4e87b7 0x5f45c4823107b6 0xd8a1edc165041a)) (q (w 0x1bdc3c987830902 0x2dd442c475992e2 0x6c58e885b122e 0x95c08281090eb2) (w 0x224a00dc5391706 0x2e2c44788490da2 0x12045a2801a8eb3 0x6e12b8759122e))) (q (q (w 0x1e3404685df0705 0x25c437b870f0fae 0x2db41b081050212 0x2365c18b390a72) (w 0x6c046822f1629 0x59427d83db122e 0x1d64011870b04ae 0x212a00dc0c31356)) (q (w 0xebc298408d922a 0xe5c2438b5687b7 0x1bdc0038715171e 0x177e08f81050212) (w 0x2de4385c5e70d85 0x1d8644788931116 0x2ae248bcb2916c5 0xcc43b086c30b9a))))) (q (q (q (q (w 0x245c59f889316f2 0x5cc0e8811f019e 0xc523b0c75908fe 0x2e343e882f30eda) (w 0x11ac234821116a2 0x2e0c2ef8ac11696 0xb4c16a822f023e 0x109c5a9446b83ae)) (q (w 0x25c43e58b510a72 0x47c0828b831662 0x2d4445f84948bbf 0xe542ef8b691696) (w 0x2e0c159811f08d6 0xc9c0fe8b2a88d7 0x14cc31982d70462 0x1c541877316a2))) (q (q (w 0x11ac02e805f039a 0x1d845988b83020a 0x30c01189ab0036 0x11ae28c846e8037) (w 0x215a2efc4190879 0x230442d47618d92 0x22fe276885a8ee7 0x245e33286c915e9)) (q (w 0x74408f80cf0585 0x109c08f499f82e6 0xc6416b81cd16a6 0x14e429986330ea6) (w 0x1bdc37987d116a2 0x26ae5c1826504b2 0xe5423387c10a01 0x2d443e787ab092a)))) (q (q (q (w 0x26ac5b48b5b0a72 0x267c5988b83020a 0x30c0e2811505ce 0x9bc0b383390046) (w 0x166c34c401b8036 0x267e29386348f83 0x2d2417782e90d22 0x4740b284f71132)) (q (w 0x2d0a4d5c20d0cd6 0x9ec05684f507ee 0x1efc384875d00f6 0xfc23587110e2a) (w 0x47c0608b5701c6 0x8340e8817d1356 0x19ac08e848b0912 0x14041e786ae8e13))) (q (q (w 0x83c34847bf898a 0xc8c44c49ab8b52 0x4740b284f71692 0xb545724a838cd6) (w 0x9ec02f81d7035a 0x1d343a887570faa 0xacc3848a830f7e 0x26ac08e84830916)) (q (w 0x1d3438847098cd6 0x5f408f80c101c6 0xc6c1a24a8383a2 0x2dcc479868d1583) (w 0x1c240b387bf1506 0x120c24584890566 0x1c2633589ab023a 0x1bdc3c68383072d))))))))) (q (q (q (q (q (q (q (q (w 0x8cc38281050212 0x13ec27b8b89046a 0x834241848b02ca 0x1a244cf423382fa) (w 0x26ae4c886908707 0x47c060810916ad 0x74424482b30466 0xbbc1c1423382fa)) (q (w 0x1bc418183451356 0x1dfc244848b06c6 0x30407187110e2a 0x8cc0b38259023e) (w 0xacc10681d102fa 0x3045ab40e38912 0xbbe01b800c8467 0x734319831905ad))) (q (q (w 0x1bcc08f85350ea6 0x99412c823316a6 0x1a341a24363820a 0x2d6c0eb853905aa) (w 0x59c598836300ba 0x38c244848b0566 0x38e06180230036 0x38c12b8b651075)) (q (w 0x30c011801b0e12 0x3bc006401b90a6 0x38e00e81d68047 0x2d821b1c0d30855) (w 0x179c37247098422 0x76a38ac6c10d8e 0x140202ec17d00ba 0x1402541c4671702)))) (q (q (q (w 0x12541c883a5099e 0x1ebc3cf87ab1506 0xc4c3b187690ed6 0x1ebe08286f28f3f) (w 0x2a0e185805d0ea6 0x2b960bb82d503a9 0xc7c02f8a830f3e 0xacc0848aa1063a)) (q (w 0x1e7e1a4834705d2 0xc4a541c0c70c69 0x424003876915ca 0x1743cf8489020a) (w 0xacc1a4834705d2 0x8ca3cfc01b0186 0x1740ec811f0082 0x2a86568884c8467))) (q (q (w 0x1b5c3c98ac30f7d 0x216445b885710b6 0x2b4623f8aa09587 0x23642487590119) (w 0x14041e78a990d69 0x25c40468793098a 0x2b0a046c10908fe 0x2da4082810912e2)) (q (w 0x2b0c32d88589587 0x12045b48105011a 0x1e7c5688489090e 0x23623f801b0186) (w 0x10f23cfc1671075 0x2cea561c4190202 0x215c3f786d70536 0x12243cf8ae590b2))))) (q (q (q (q (w 0x11fc046816515a2 0xacc119408d8186 0x2b4625d844c8467 0x113a57ac1730a71) (w 0x25c43ce4af98ca6 0x17c215840301a6 0xe8c2144b0980b2 0x2b461bb8ad0962b)) (q (w 0x1ec201808f0155 0x1c1c387879d034a 0xd8c0bb804112e2 0x2c245b481db03b2) (w 0x140c27f8b15079a 0x23400d80c316d2 0x1aca1b1caa10157 0x2b7c55b4b09898a))) (q (q (w 0x5dc0ec82b3034a 0x59c55bcae103b6 0x2a843cf816515ca 0x23400d80c306c6) (w 0x2cdc1d189f486c7 0x100c5c3879a93eb 0x2a645ae4aa1879a 0x18cc0e482d7020a)) (q (w 0xe4c1d385310a72 0x17c4fa80591542 0x1ac202cc05d079a 0x164119405d8ce6) (w 0x6c061850309fe 0x17b449e4059811a 0x196c2dd88d88467 0x166055805893eb)))) (q (q (q (w 0x162055c2870411 0x51c05c479f8f3e 0xe7c275840b02b6 0x102c05c4a998122) (w 0x1f41cf8aa18132 0xa6c56fca99001a 0x215c56784b30942 0x2132570c1650fde)) (q (w 0x2b7a55bc167156e 0xa6c25b84a3159e 0x2adc42b87ef10b2 0xfc255bc16515c2) (w 0x26420585e9070a 0x2adc3cf4adf89d6 0x30c046836300b2 0x1b24460401b8036))) (q (q (w 0x214a046c65b00b3 0xa441aa401b8036 0x30e368833114ae 0xd8e3c887cf0b59) (w 0x8aa3cfc7dd0bc1 0x13fa55bc0810b76 0x1f6400d4ae18912 0x2b9633686928037)) (q (w 0x2b0200dc01b109d 0x9943a94ac18606 0xc841a34b1d84b2 0x2cc6277839e9657) (w 0x2cde19183251569 0x115259cc6490d8d 0x2c4c4794b3b8832 0x2d3e33e86a09687)))))) (q (q (q (q (q (w 0x2d4e368832b14ad 0xa44142832b148d 0xa6c1aa4a478da2 0x2ae41e9855e8537) (w 0x2d5e0d685190af2 0xdca5adc78d06fd 0x2d7621c843b0776 0x1a3a5b0c67d0d35)) (q (w 0x29925b1c4290a56 0x27d457d893d04a2 0x8242dd869a93eb 0x2dc619a8a5696cb) (w 0x2dce26284bf0f21 0x2dd626284bf0f25 0x1ad25c0c467099d 0x13ac1cf4b878b9a))) (q (q (w 0x15e45864b8989ca 0x2e2e2ce8612961b 0x121c5c7c3fb0a05 0xa4414282089723) (w 0x2e5632682c89727 0x15b25cbc37708a9 0x10a25ccc4550c9e 0x19b43474b9b8912)) (q (w 0x2e7e1858348973b 0x15b42b3824d0381 0xce01982c6849b 0x24f45d0c2510bf5) (w 0x10840064ba395f6 0x25862f68960974b 0x22b25d3c08302a5 0x2e2456c5b90962)))) (q (q (q (w 0x1afa5d4c287012e 0xb1a5d5c5ef066a 0x24405a4bad8202 0x1c163828346975f) (w 0x2ec614682810411 0x14025d9c3bd06e5 0x1141bf4b6f96de 0xd943c087ce976b)) (q (w 0x7c5dcc5ad176f 0xb5a5ddc42b0436 0x1d3a5dec31d0366 0xf2c2ad4bbf9526) (w 0x2dbe5b78bc1879e 0xd225e1c06f0019 0x3642174bc584d6 0x17342ae4bc786c2))) (q (q (w 0x1a4c334862f0d8e 0x2f2e18486909793 0x2f3637887c70b59 0x2825e7c31f0689) (w 0x93e0ae815b049e 0x27b636989ed0655 0x1b64166c65b0599 0x2f4e253843697a3)) (q (w 0x325eac5b30d31 0x179c5234bd7826a 0x12c1c74a478cc6 0x288e0248a2297b3) (w 0x26a25edc5b50a8d 0x19c0064bdd8d9a 0x2f861fe861297bf 0xa725f1c3fd0a05))))) (q (q (q (q (w 0xcac1a9429d848e 0x27ca530ca6117cb 0x19ac5b14be78366 0x28ae515854896c7) (w 0x2fa6373877906c9 0xe025f5c0810179 0x17043504bed87a6 0x28ee2bd8a3a97df)) (q (w 0x15125f8c661058d 0x22c25f9c5b7032e 0x14742a24bf58912 0x3c4036812697ef) (w 0x2fee25a88b697f3 0x10d25fec0db0855 0xa3c1a74bff8832 0x300e0b98a7e9803))) (q (q (w 0x1a7a602c45711fd 0x15d42994c07894e 0x3f45514c098a32 0xc2c38483489547) (w 0x3036233842a9817 0x1952607c2f71211 0xc2453a4c118a3a 0x10d401a843894eb)) (q (w 0xb1c15682ee9827 0x1ac260ac43d0586 0xa8431a496b92d6 0x30662f786c2982f) (w 0x306e361825302c1 0x144245cc45d1171 0xc1c1a44c1d8826 0xb740c882c2983f)))) (q (q (q (w 0x198c2f386bc9843 0x30961768aaa9847 0x309e20c8459120d 0xe7a4e9c4d713a5) (w 0x13743614c29880e 0x582616c5ed1857 0x199c2284c2f87c6 0x1b3432b869c9863)) (q (w 0x30d62a0843c9867 0x17b461bc4ef0d85 0x2c2e32c8b0a9873 0x30ee2e0865711b1) (w 0x293a61ec6791251 0x16fc3504a4f8cb2 0x54c0128128987f 0x19e45d54c4181e2))) (q (q (w 0x113c1f284509757 0x311603981269887 0x311e21c83bb0875 0xd1a624c385113d) (w 0x19ac46e4c4b84de 0x313e2528436989b 0x2272628c3870899 0xfac2fe4c538612)) (q (w 0x17f62b68567037e 0xdca62ac5b30a89 0x1b0262bc5b30b72 0x31325d0c6bd1742) (w 0x5944b64c598986 0x31761c3845498b7 0x270632c80f51381 0xd3a62fc41908b2))))))) (q (q (q (q (q (q (w 0x192c4854c619166 0x318e16d82cc9217 0x5825eac65717a9 0x28b434f4c65813e) (w 0x319e2e788d6945b 0x47a634c2970c59 0x39c5664c6b80be 0x31b620e8438959b)) (q (w 0x31425b0c5b316c1 0x8a42e44c6f89ae 0x31ce28e854898e3 0x1a7263ac4d11245) (w 0x1540944c778db2 0x288632b8a2098f3 0x2fea63dc31f0685 0x19fc23e4bfb8cb2))) (q (q (w 0x192c34c4c7d89a6 0x19641da83b9086a 0x25a6185896898ff 0x1842640c41f089d) (w 0xc2415c4c8384e2 0x104404180bc990b 0x322633c8a20990f 0x1d9a645c3e10c49)) (q (w 0x1b245d54c8d8e26 0x27d2647c6651757 0x5cc2a349f58d92 0x17c62f886249923) (w 0x18aa2cac1c50b29 0x3cc0a74c938bda 0x3ec22c88fe992b 0x325e0b488a891ff)))) (q (q (q (w 0x326620f84e5089d 0x23b264dc59b0c25 0x1b2434c4c9d8daa 0x327e32b86790b66) (w 0x328625386590869 0xb22651c47f0d41 0x329632f819101ce 0xbfa119c4dd0465)) (q (w 0xc241a2413f827e 0xe64203896085ff 0xccc55d49618d9e 0xa1c55dc20912ca) (w 0xe2c5d24ca78526 0x2e96333844d089e 0x2ef418c80c11281 0xaac1624ca985ae))) (q (q (w 0x9f44724cab8322 0x6ec14081f691cb 0x32be3318566995b 0x32c61d78467072d) (w 0x32ce191832511e5 0x29ba65ac0370339 0x1b5c34f4cb78da6 0x2d3e5a782089973)) (q (w 0x32ee06a80dd0ded 0x31d624d841f18e9 0x1a4400e86f71961 0x32f615c86930576) (w 0x4aa3efc7df0575 0x109c3f24cbf88be 0x330e2e1854a9983 0x33163a981110de5))))) (q (q (q (q (w 0x17ea663c2170d29 0xae2129c25307de 0xe022fdc30d198e 0x1e243eb4cc98796) (w 0x333665184289997 0x333e32d84a711fd 0x26a2668c6530591 0x239a669c5e70cc6)) (q (w 0x335613a83fd02d2 0xdc266bc31f1149 0x192c22a4cd9877a 0x1aba66ec6c719b7) (w 0x10aa66fc66b0986 0x198c3604ce18912 0x32ae32f8caa99c7 0x1ac0934ce585b2))) (q (q (w 0xf1411485c699cf 0x33ae0b5850099d3 0x33b603187011535 0x10f2677c4b50d39) (w 0x33c4e84cf18c96 0x33ce16f835293a3 0x2782677c65919dd 0x145267ac07304fe)) (q (w 0x19c431a4cf787be 0x12561d2849499f3 0xd2267dc3f30a01 0x15dc5204cfd82ce) (w 0x33fe01b83709483 0x28b2680c5bb0d3d 0xefc1b94a2d8956 0x10dc32e8a849a07)))) (q (q (q (w 0x1952682c43902a6 0x31c2342c1390d0a 0x18245bb4c71878a 0x30ee3668c3a96ef) (w 0x23fa669c6c919a5 0x1b5c48748ff8cc2 0x2b0e3308ac29a0f 0x11aa4f9c57713e5)) (q (w 0xedc63f446b8aee 0x2d8632b8b6098ff 0x322263bc65b18ed 0x163c6564c898d92) (w 0x329616e8ca4995b 0x24b23dbc49f0f6d 0x15dc5b645758aea 0x2cf63048b3c925b))) (q (q (w 0x2eb2684c48d16cd 0x19945d14bad8cc2 0x29863688a609747 0x29da60ac6611829) (w 0x196c5b24a778c82 0x342e1368b9e96cb 0x15ba38ac6630e29 0x32922b5c56b0c86)) (q (w 0x15e455c456f855a 0x2c562468b149573 0x22024fac66513e9 0x234a652c57f0b0a) (w 0x121c1cb4d0d82f6 0x5ec29a4d0f8902 0x12bc4764d118a32 0x2cfc3258c349a27)))))) (q (q (q (q (q (w 0x40425a869d0d3e 0x10f401b8bb2986b 0x23f459f869f0c96 0x345632c84b50202) (w 0x201268bca1f1035 0x33a40a949ef93de 0x250268dc69f1a33 0x8c417480c108de)) (q (w 0x25440ea82bd0572 0xae24a0c1ad0542 0xa844a081d5041e 0x4415e4941835a) (w 0x25060eb82a11282 0x347628c81ad0af2 0x1e5c31a4d1f82f6 0x348e0c082bc9a43))) (q (q (w 0x3072692c6cb1279 0x128c47e4c1d8d9e 0x1e843e74d278cf6 0x34ae1de869e9a53) (w 0x143a67fc3bb19fd 0xbac16b446188c2 0x263c2ae42eb85d2 0x34b611a8231131f)) (q (w 0x311c01b853f06e5 0x19e43668ce28a7f 0x126c255839e99c7 0x34c6366869e9a5f) (w 0x1332699c585104d 0x8a69ac7510f62 0x107c22a40238206 0x121421441038cca)))) (q (q (q (w 0x2fa469cc3971a6f 0x25fc2144d3b8dee 0x8ec2f24d3d891a 0x1b9c38880de9a7f) (w 0x350e16e8cbe9a83 0x61a6a2c20d030d 0x240c42b4d478e7a 0x352e2fa86c69a93)) (q (w 0xb0c0c4827d18c1 0xaac10482db01f6 0xb6c1618189058e 0x28226a6c66101f6) (w 0x279c2b849499292 0xff442b49e78cc6 0x33de67b850e9a9f 0x43408781111a81))) (q (q (w 0x354e25786a09aa3 0x355633284d908a9 0x355e20684ad0a21 0x3566117823b0c21) (w 0x27c2650c4571941 0x84456e49f18662 0x1a4a6adc60b0c22 0x58c5e24d5d8616)) (q (w 0xb5c0208112978b 0x3586025844c9abf 0x14cc1d585a111e5 0x131c3574d638a6a) (w 0x1e341c04d658ce2 0xd7e1af842c9acf 0x35a626384c911e5 0xe7a351c2a30d45))))) (q (q (q (q (w 0x13fa207c40f0812 0x6da6b5c501074a 0x1ea26b6c6f30e8e 0x23ca24ac4950f1e) (w 0xe5a135cac504d6 0x1b9c37d4d6f9976 0x1d026b9c0631ae3 0x1ad26bac1850de6)) (q (w 0x128c1cf4d778992 0xc6458e4d79896e 0x326bdc3450692 0x235447d4d7d855a) (w 0x25423ffc3390ffe 0x34aa47dc1b3064a 0x5ec15e4d2b8776 0x360622d85149aff))) (q (q (w 0x15aa6c1c22902a5 0x35840944d859306 0x1d343d2848e9b0f 0x2e941c7844c9b13) (w 0xaec00e8d749b17 0x88c1aa4d8d8572 0x235c11d89509b1f 0x12342428cb311e6)) (q (w 0x182a6c8c30d060a 0x364e2ea86af079a 0x15b26cac17f0571 0x365e33381bd0716) (w 0x1e4a6ccc0c11a81 0x17826cdc4c1097a 0xee42864d9d846a 0x68c2b84d9f8782)))) (q (q (q (w 0x368e26188989b43 0x4aa6d2c04b0719 0x162c2b44da781ea 0x36ae07d812a9b53) (w 0x36b62b480510acd 0x36be3c987890701 0xb5a6d8c38b08a9 0x6b40ec4db3835a)) (q (w 0x36ce1508db29b6b 0x24fa6dbc0e50255 0x5945f14db98222 0x36f62d288f29b77) (w 0x23ca02fc05f03b1 0x198c35f4dbf88ce 0x359e37b8d669b83 0x150a6e1c03506e1))) (q (q (w 0x18d265ac545196a 0x13c4a94dc58f2a 0x372645082d69b8f 0x304a650c4191941) (w 0x372e25386590832 0x29026cac3071b29 0x740c14dcd8886 0x84c10d85329b9f)) (q (w 0xc0418387549ba3 0x544016814e9ba7 0x6b45738930805b 0x238e37588e29bab) (w 0x35c40304dd78552 0x37660b383469ae3 0x1a3a6edc73f0e9d 0xb5a6eec66d090a)))))))) (q (q (q (q (q (q (q (w 0xb12573c1ad15ce 0x37226efc6370c8e 0x2f640944de18976 0x110c6e44de388a2) (w 0x37960d6831f1baa 0x23ca6f3c97b0bc5 0x12244c64de98ba6 0x16740bd8c089bd7)) (q (w 0x37be33586909bdb 0x10b26f8c31f18cd 0x167c4794df381b6 0x282c5d24df58b42) (w 0x37e6027838e9bef 0xae26fdc0d7177d 0xa9c16b4dfd8546 0x13142ec86ae9bff))) (q (q (w 0x136c22b850c9c03 0x381623586f29c07 0x75a701c4a91c05 0x9940ed4e078ab2) (w 0xd8429a4e0982ee 0xdf45204e0b82fa 0x13241cb41af835e 0x383618d805c86fb)) (q (w 0x235a707c3cb0889 0x12343474e118c06 0x38562338d889c27 0x385e3a781ab12e1) (w 0x1a3a70cc2710685 0x1bda70dc66d08ce 0x23ca083c1070216 0x3fc6824e1d841e)))) (q (q (q (w 0x388613683429c3f 0xd6c2164e238616 0x389e0b382fe9c4b 0x1e3e3c787a90925) (w 0x1d2c3a14e298752 0x38b61d286129c57 0x168c34783a50c15 0x38c62ce860a9c5f)) (q (w 0x1d4a715ce2b036d 0x229218dc3210636 0x25c24fec5cf13fa 0x7540ec81110026) (w 0x19cc4524e33821e 0x1b64257869e9c6b 0x38e607f89ba9c6f 0xd5a71dc4a9086d))) (q (q (w 0xc40a94e3d8da6 0x39060798d429c7f 0x278c721c62f0ab9 0x1d8c1884e458b9e) (w 0x122c5c74e478de2 0x39260888970971f 0x1572725c45f0259 0x1c52726c237047e)) (q (w 0x71c15c4e4f89da 0xa841a18e5192a2 0x357c003871e9ca7 0x395610d86128e3f) (w 0x25060bd85191281 0x1152625c1691895 0x195c2a24e578096 0xc5c0d189509cb3))))) (q (q (q (q (w 0x397606e89709cb7 0x397e1eb83cd0c21 0x3662454c1631151 0x398e2228e618086) (w 0x1c64732c0c101bd 0x440be81da9ccf 0x39a601081da82fb 0x2a2a735c1110ded)) (q (w 0x2fa42144e6d8d96 0x2c542d186129cdf 0x39ce23384289ce3 0x39d63c1839706ca) (w 0x10a273bc03d03b1 0xd121edc35d07b6 0xd9469c4e79822e 0x11a431a4d398f06))) (q (q (w 0x39f61e988d09cf7 0xe7a73fc4c9088a 0xe542494e8189be 0x3a1666484449d07) (w 0x17260ec4e11839 0xc6c2648e879b3a 0x1f5c743874e9d13 0xf6c31786b09d0f)) (q (w 0x3a2e3ee83971b3a 0x1f5431983db0ea1 0x17433985e105e6 0x3a2c39787550266) (w 0x2b962428ae49d17 0x1e4a745ce8b1a69 0x35ac27f83cb0902 0x1a42746c501088a)))) (q (q (q (w 0x43c49f4e8f8b52 0x1a8458888469d23 0x196c4258679011a 0x3a56256839e9d27) (w 0x41c6874e97893a 0x118274cc42b0982 0x338a74dc6d9095e 0x19a43574ce38662)) (q (w 0x1b546894e9d8d42 0x221c43f88911a27 0x3a8633786909d3f 0xbca751c5570c69) (w 0xc7c3584ea5818a 0x39d61c98e749d4f 0x35160eb8d4503b1 0x2af411186190539))) (q (q (w 0x1b344a383550d86 0x221c44283310cb6 0x2af61d48be8928f 0x47a754c01517d1) (w 0x10ac74c84f7002a 0x4dc0ac4e99885a 0x3ab61078e469d57 0xe5a757c6d906a9)) (q (w 0x131c264866b1a7a 0x3ace0b385029d63 0x3ad6183817f057d 0x3ade23488dd1075) (w 0x124c3d2810f0dcd 0x3a3a75cc0430752 0x5dc0ea4e8f8616 0xf4c18f8d769d77)))))) (q (q (q (q (q (w 0x11141d4883b0f1e 0x31c59383809d7b 0xe5c3c986f70f12 0x10c468866b07a6) (w 0x10ac1d48eb71d7a 0x2c9e2168361088a 0x205440986cb1879 0xd0a61ec8011016)) (q (w 0x2c740ea81770626 0x6b431a82d1054e 0x1bcc6b3876b0a32 0x1114021883b021e) (w 0xd841ca8469090a 0x17d419a89a88627 0x43440249a98cc6 0x10b4714842a9d6f))) (q (q (w 0x179c270893c9d7b 0x1b2c42a88570cc6 0xc4c1b08eb89d7f 0x3ae6222842b085a) (w 0x20d2760c08d10f5 0x3cc53e4ec39906 0x13846ab8a589d8b 0x1b3c42a86630bce)) (q (w 0x38c452cc85b10ae 0xf241e583d306f2 0xea408786f7072e 0xc4c1b084450086) (w 0x10ac5938eb910a2 0xb6c7624313885a 0x2014718c82b164f 0x10ac23f810d0626)))) (q (q (q (w 0x155431a43138a3e 0xe542348d650702 0x1e143d384931d73 0xd9406387790efa) (w 0x111402183a917d2 0x3b160878be88f0b 0x203c2e689730ae1 0x204410489e30d5e)) (q (w 0x19f434f88ed0b82 0x1b6432086490cd2 0x31de222837718ee 0x540108e071b5d) (w 0x121446883d314b6 0x2e1e5c3856a9d8f 0xc7c6f28bed0d69 0x20ec5898b1d0f16))) (q (q (w 0x1e1400a802103b6 0xea476384450086 0x3b123c2c4450086 0x1ef25f6c0430752) (w 0x11a41c086350f16 0x9c475f4ec7872a 0x6b4428885b10b2 0x840ed81d71076)) (q (w 0x1e142228bed002a 0x3a861818ea097db 0x6b45f4802103ad 0x29644284ebf9d52) (w 0xf2c1e9883b1906 0x43c75f8daf0792 0xea43c28bed090a 0x1114021842b085a))))) (q (q (q (q (w 0x9cc20047858626 0x36bc1e98d7694b3 0x75c16a82d31d8e 0x3afc7548be90042) (w 0x11141d48043021e 0x1e063c0836497db 0x1b641ac47418e82 0x3b1c71e88929d8f)) (q (w 0x230c43f4ec785b6 0x95c4158ec710fa 0x3aa45f4802103b6 0xea423f8bed021e) (w 0xe025f6c4450086 0x296c3c480211c0e 0x10c46883d30f26 0x38f442d4e07888a))) (q (q (w 0x20ac4288e3d85b6 0x840ed82571d8f 0xea4703810f17d2 0x2fb424284450086) (w 0x2fb40878ea897db 0xea408688050f0a 0x1114021842b085a 0x6a447943138626)) (q (w 0x5dc0eb478586f2 0xc9419182d50ea6 0x1bcc68783d31aee 0x1114021810f0dee) (w 0xb5475d874e97db 0x35dc05283250646 0x343c1e583d30a02 0x43c6b886f712e2)))) (q (q (q (w 0xd84222804317da 0x2fb636488fc814b 0x14ca703ce931091 0xbcc16b862f038e) (w 0x2c7419f8341054e 0xd0c17686349d27 0xb5416985290ea6 0x3a4c0ec81db034a)) (q (w 0x5a46b88e090b5e 0x3147038e8d1906 0x343c39483cb07a6 0x1bdc4b886f30fa2) (w 0x10c1d4847f021e 0xd842448481088a 0x296086882b014a 0xf4c0eb82d51aed))) (q (q (w 0x3aa45f48daf0042 0x3826021810f1d7e 0x3822734c0151cd1 0x3a4e22284810752) (w 0x211c1e583d31621 0x19e46448daf0d42 0x212c32f810f1d7e 0x10c41488431092)) (q (w 0x215c04688589d77 0xf4c6418ec990b6 0x43c75f8daf0796 0x120402183a908fe) (w 0x3a4c75d882b0912 0x11141d4847f014a 0x752052c4890902 0xb543a7817704ce))))))) (q (q (q (q (q (q (w 0x35dc0b58323064a 0x1cd41e583d30a02 0x43c37b89711a1e 0xce42228043021a) (w 0x186430588349d27 0x2f741aa83cb07a6 0x43c37b83311a1e 0x34c434e859b0c6e)) (q (w 0x20dc41c86790d9a 0xd847498805164e 0x10c23f810d0a3e 0x2f760528489088a) (w 0x1cda698ce090889 0x182c0b585b10f9a 0x1d6413982690f9b 0x76c12b850106b2))) (q (q (w 0x36bc01083cb07a6 0x43c75f8ea917d2 0x10c1d4810d05b6 0xce42448481088a) (w 0x20c433c8c329c13 0x201470488371072 0x4340528bdd1a62 0x122424083a908fe)) (q (w 0x296215842d0626 0x2012189c3d31d39 0x166c57a4bdd964e 0x38a57ac69f167e) (w 0x740ed40e38022 0x25ec6ce4c338022 0x398c619827104ca 0x1ad46e483d30476)))) (q (q (q (w 0x2c4c2228de5063e 0x294086883b1a63 0x24403380529c13 0x24a636589289d27) (w 0x224474f86d515e9 0x231c7604e9f90fe 0x1fba74fc65b1d3e 0x214460ec857183a)) (q (w 0x30cc137827110b6 0x28d2754c47f1cc6 0x3aa441d4a35866a 0x3826052810d1c12) (w 0x210c09b851d13cd 0x166c5a5814f1b06 0x196c0d686a1108a 0x33c42588490cf2))) (q (q (w 0x3aee0d1844506ee 0x2fb633c8bed1021 0x1b6475fc2db06b1 0x1b6457a880c9d83) (w 0x21e257ac80b18ee 0x191c32886b514aa 0xb6c50982c70db2 0x196c16a81ad15ea)) (q (w 0x284e0d1844506ee 0x75c40982d51131 0x2c9c4ef834e94ab 0x284c52a82db0586) (w 0x7461981d704ae 0x33c0868e630022 0x3824052842708fe 0x96c3a749df8566))))) (q (q (q (q (w 0xb6c7608cbe84b7 0x111400f8e609427 0x2940868a558852 0x277e4ef82b315eb) (w 0x2c9e0ba8307057d 0x31ea63bc0850019 0x1bcc3a78b1d060e 0x34c44144e0992e2)) (q (w 0x34c64ef810d014a 0x1acc1e98671072d 0x5ec5f44ecb8d6a 0x1114021810f11a6) (w 0x3b36215842d0752 0x3b34767c17911a5 0x3b465bb81da9d9b 0x2c4c4ad81a51c11))) (q (q (w 0x37422280431076 0x34c47668d3101aa 0x277e4ef882a9a63 0x1f1415f821b0b5d) (w 0x22cc1a94e0982f6 0x3b562eb86b49da7 0x76c76bc0b11ae1 0x3b6e10782191db3)) (q (w 0xc4419186730d6d 0x359c1e983d51db6 0x1ade4b887671992 0x23c0ba8edb0571) (w 0x36cc19283230e9e 0xd941c883a31ace 0x25c43878cbb0f06 0x3b7615080d501ba)))) (q (q (q (w 0x153276fc3231609 0x1ada770c2a102ea 0xc4410781d5035a 0x3b8e2e0854a8d6f) (w 0x1d3a770c17b1dc1 0x3b9644c830d064a 0x1ada773c09100a5 0x3b94698833902de)) (q (w 0x1d9c76f8ee10572 0x32ec4b8878d0e6a 0xa840878ecd01ba 0x434222804313be) (w 0x9a43ed8d9c8d6f 0xf4c33987550f22 0x121c35a86b31d96 0x2b5436282d5035a))) (q (q (w 0x7461981d70852 0x2947318011003e 0x1ade35b8445021a 0x277e33982e90d65) (w 0xb54188820f03a9 0xf4c6b34d31863e 0x3b946988db30d6a 0x1d9c76f8ee10572)) (q (w 0x43c76680dd12e2 0x111402186b70542 0x179c28e8cae8d6f 0x10341cf4d318b16) (w 0xd92775c4071dd3 0xea424987a90efe 0x1ea63c887bc8eff 0x296c3bc83790a35)))))) (q (q (q (q (q (w 0x1dfc345863506ca 0xffc058451b8752 0x2c60ec860d00c2 0x1e4a776c3af0b61) (w 0x96a777c48d090a 0x12bc428425b84ce 0x8bc6b881d684cf 0x3bc64b8874f04b6)) (q (w 0x3a0a6fec3051bf9 0x2b413d4e838722 0x182a77ac3ff1de7 0x76252ccef514b2) (w 0x3bc40ea4ed79dae 0x1a347414a899512 0x1f2468887d31ace 0x32ec3d680dd084e))) (q (q (w 0x2b4305827a9a23 0x3bde57881d49deb 0x2af62158abd0859 0x39ba654c1ad1951) (w 0x1eea77cc3911d06 0x75277dc46905da 0x3747674efd834a 0x3b3c6868abc9d9f)) (q (w 0xc0458e8ef69dff 0x3c0615082b9060e 0x3be637b87ad1df1 0x3b5a058c07b0161) (w 0x2c4781c3b1074a 0x1bdc3d18239047e 0x1bac37e89710e0e 0x18d42aa80b09e0b)))) (q (q (q (w 0x331404782f11e06 0x1c1c37b87a31e0a 0x1bac37e89710e1e 0x2962058cd67035a) (w 0xe9477a4a5980f6 0x18d42aa8a590762 0x744662808f05e2 0x1e8c77680b11a5a)) (q (w 0x1c3c38386f70fa2 0x5bc6b381ad0eb6 0x23a058c9710e6a 0x1554305423d847a) (w 0x2b4178827b0c6a 0x3b5c69681d1198a 0x2fa41d183ab075a 0x32a40b780b10852))) (q (q (w 0x1d6c39a82a102ea 0x359c6d9823d035a 0x2c64b8870f1df2 0x74610782eb1de1) (w 0x6b405881d50572 0x2c61508ef91ace 0x8f676c81cd1de5 0xbb431a85250c16)) (q (w 0xc440ff82eb0e1f 0xf4c1ea8edb00f6 0x359c664816f06ba 0x347415c8f010852) (w 0xa84058817b1a22 0x1c1c37b878d0de6 0x25c43b3875b0e6a 0xbc418e874e8163))))) (q (q (q (q (w 0x1ef413786350686 0x5d46bd8ca902da 0x1cd41508f010612 0x19bc5788ed69ddb) (w 0xe441ea863500f6 0x1bcc6b38cc90f7a 0x25c438386f70f1a 0x10a41d5869495e3)) (q (w 0x3bce4b88eef1a76 0x19bc4a882310e9d 0x1ef45788635038e 0x5d415b8ef306f2) (w 0x3bce37989710542 0xc347788a8915e1 0x5bc77982b9060a 0x1cd437982a11dda))) (q (q (w 0x3bc476c4af192e2 0x1ec182816f07aa 0x3c042fd8d671992 0x344468e8d090572) (w 0x3bfc0588af102f6 0x1bcc3c687070e6a 0xa8476786f712e2 0x2c6088810f021a)) (q (w 0xb4416982410e9d 0xbc431a42d1854e 0x284c43e4af185ae 0x284e4058841105e) (w 0x398a688c6310d1d 0x111405880a5021a 0x20ec76388049de7 0x30cc12b810d1d52)))) (q (q (q (w 0x294779801f0852 0x2c635b84450162 0xd0a754c4271d99 0x3c040ec82b705aa) (w 0x25c474681691ae2 0x10c06080dd0de6 0xcfc7284ec7888a 0x2c7474682a30602)) (q (w 0x30406e86f312e2 0x10b476384450086 0x2bc675433f9d52 0xae44a8807b0392) (w 0x1eec77d82f103fa 0xf543de82a10c6a 0x1c1c37988950796 0x10c06089710e6a))) (q (q (w 0xbc472841c9888a 0xa8431a87bb1df6 0x343c44a81c90f7a 0x37465d86f3067e) (w 0x121c754842d0182 0x72622280430902 0x53c0ae84a31661 0x210c1aa8b93026e)) (q (w 0x13f219fc8871106 0x30406e8be90746 0x10c0e4842b0852 0x43435b80b1088a) (w 0xf2c1d18d388393 0x10a427e80dd1976 0x10c0e484890856 0x20d20e4c0b1088a)))))))))) (q (q (q (q (w 0x20e44188837193e 0x76c1388ec919d7 0x4347318011003a 0x2c4244847f0d6e) (w 0x201269cc1c9014a 0x1d646758ebb1d7e 0x740ed825703ae 0x1402675ce630022)) (q (w 0x36bc1e583d30f9a 0x6b4675826904e6 0x740ed81d7088a 0x43473180010022) (w 0x72405284870902 0x2c4244847f1a72 0x72457a47cd8d6e 0x356470441c98f9a))) (q (q (w 0x1e343e889551992 0x1bcc54487531de2 0x86c15282a30dee 0xafc243848906c2) (w 0x10ac21687c5057a 0x25c478047cd82f6 0x2bd622280430de6 0x1844675c27302d5)) (q (w 0xf4c10d85af0a02 0x343c3e487d30796 0x32ec3e88487084e 0x35457a89710e6a) (w 0x111402187cd01ba 0x35e468d45af82f6 0xe7c25189c29a73 0x20ec42c8d391a0e)))) (q (w 0x1d6468e8d670792 0x2bd4067851f0d6e 0x10c3e680dd01aa 0x434058817b088a) (w 0x6b78392 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,8412530502476195242009),(17,117110136283270),(22,14765211781),(25,1098979476296319109),(44,1148557009576927452),(46,69826370846779),(47,3837138962656239230993),(60,27491079413798),(70,1148557009375428789),(74,981896878684758151),(82,415979288739577498482359214100),(85,1085469776657350801),(88,50778721778979004037636137),(97,1148553161084747969),(98,18925436955),(101,12081062043),(113,468396903785209861),(129,1148539965468762310),(131,224855966556164),(142,69827176046639),(159,1126004372998078611),(190,3837377657284981858309),(215,463926292795170823),(228,50778721796993402547118121),(232,17281201293520245841378361838986641412),(256,220455974060076),(258,9003038031501988372648),(281,77380661434359820882550991),(284,3355828239),(286,125063971277144579623536419961971358486751246160252420125938991108),(293,113260906021007),(294,74357498236005667501834374),(295,999912377309855878),(297,131957436235919),(301,1783457341564592145),(307,16980353120),(309,2271852729299684337512623165022254),(327,106115355779217),(333,1153054008711561361),(334,8855513613009849483408),(344,1062946280693858449),(353,101167217803412),(358,9445872482560236757140),(360,14610316730377743728654),(373,4094124070),(375,108312969494662),(381,968391031027835033),(382,9076897086833086128283),(383,562985691710398496),(393,626471413061252976012841050183),(397,1819524072808636460),(405,140200686117036),(407,108313439240333),(415,42540427879309351946902186056687059008),(422,1153060609204125883),(427,1153061705292906672),(431,46734411726853),(433,33853944789827131569438764),(446,15053115173532513001548),(449,4612176966318350024741),(459,224306412503116),(493,468429893161099341),(519,123709689569425),(539,990910679573102740),(543,77380587570808037050065044),(550,122060287959238),(553,833265447134036008),(560,77379554490089514397761688),(565,6913040391),(567,57181517660167),(568,1819521326512898098),(573,9371954918370892693659),(586,37480131907821365780660300),(632,9371954913422083604622),(645,77380144799411771899838671),(653,16617297288917450319733609813546254340),(671,604185167070210948325298184340),(675,1062977070777794724),(678,2576113625202888476894500503994372),(693,1071984270166769830),(695,1031423831812808851),(698,572019281996062790),(714,128108541542441),(727,168797336005494240533809878571339452063768),(751,9003002018100078477460),(760,77380144848956864486310063),(765,563000534513369133),(766,5152341178370962201361577613508743),(827,14905536733288342437946),(834,5152356035465265054677792481231003),(847,140754468831452),(849,382838957635182617),(859,3407751856396983700894461110689833),(865,1153061708313116862),(866,69825296998447),(883,213856219611140),(884,14899724435),(885,216055242866692),(886,125358017388685),(887,9335097462319832473764),(888,213858904293420),(889,222652312633348),(890,3318039),(891,224851335888900),(892,73753182904656193364131925),(895,3252489),(896,3350793),(898,31435871794158843363450912),(900,68725651152941),(901,9445881516150925017278),(903,4614042436636220921419477936192702999709947338469641746427917507632174644064140967940),(905,3252501),(906,631425591586592153365460287678),(907,3318037),(908,3350805),(910,3252503),(911,25994192743172843956649988),(912,140754468831411),(913,3350807),(914,3186971),(915,3219739),(918,3318043),(919,3350811),(924,3318049),(925,3350817),(927,3252517),(928,1319609671501783044),(930,3252519),(932,3350823),(933,216057927548972),(934,213861052039244),(935,217707194990636),(936,216060075294796),(937,222105241501740),(938,224854020571180),(940,1157494381789184064),(942,3285297),(944,141304359002224),(946,3219773),(950,3350845),(953,1153060609204125822),(955,77380587534764394476380328),(957,3219781),(958,3252549),(959,37480390189264943884836868),(960,1824012829767278596),(962,2089311044680134223620899460161575),(964,3252551),(965,3318087),(967,4575224926977527496780),(968,222657145061452),(969,217709342736460),(970,218259904036963),(971,224307217989731),(972,216060880781411),(975,15053047628335000698926),(976,3318097),(980,3763586205431351590988),(981,3318109),(983,222652782395396),(986,3318111),(987,9445872508950864920789),(989,15053110685878018850874),(990,222108194734179),(991,572024229395554336),(992,9445872513900345000045),(993,3252585),(994,3984965149811403989012),(996,3984965149812410720297),(998,17282012708759935081169266445023084550),(1001,3837377668281373466665),(1004,15301681193),(1007,18135842856281024290144260),(1008,18135842856281025699545094),(1009,77380144857964065217847501),(1010,4026966036),(1011,77380661380311127124476073),(1023,633898145016045478053218156568),(1046,139104663273524),(1098,56631359103055),(1099,101167217877125),(1100,69827377741886),(1101,95118830026900),(1102,46733271146521),(1103,9408812373322977894598),(1104,69825297104947),(1105,1071984270166614182),(1106,572024230469492798),(1107,1153061708313116883),(1108,508942496181723153),(1109,15101321420),(1110,9445881522748665798861),(1111,1148539965267435730),(1112,69827377725500),(1113,12953575596),(1114,495453140528439366),(1115,1148557009576755393),(1116,8302025742199402438809),(1117,77077913186856835860447374),(1118,192970331111500),(1119,14967038078),(1120,1153061709319930076),(1121,1148557007965921461),(1122,9408852909568586088641),(1123,1148557009576796380),(1124,140200551858348),(1125,119307280056404),(1126,508967237945262128),(1127,119307280056406),(1128,69827377872990),(1129,3557064724),(1130,833265441161150488),(1131,69827377872958),(1132,1153061709319930092),(1133,837769048171552933),(1134,69827176415297),(1135,1026943867390058592),(1136,1112523260728615060),(1137,387322763301404676),(1138,106115355779241),(1139,5132068673492159736476835082797088),(1140,117108257234996),(1141,84122639433780),(1142,1153060609002873052),(1143,11207688242),(1144,833250047998459944),(1145,3320765255823988736044),(1146,134152768102547),(1147,1098995419416273043),(1148,69824827482127),(1149,69825901010991),(1150,1153060609606779061),(1151,990910129817165977),(1152,140202833617038),(1153,15301746793),(1154,9445872510600199151790),(1155,140202229817554),(1156,105015844151461),(1157,140754468700371),(1158,1153060609002799309),(1159,140754468872397),(1160,1080989265095893016),(1161,69823350833184),(1162,1153061709319733429),(1163,1148557009375387838),(1164,115460667506835),(1165,140754468700269),(1166,1139543209829400745),(1167,123709555400902),(1168,69825498669118),(1169,9335052421375286984858),(1170,77380587521269540660576461),(1171,572019281996005438),(1172,1148557009979449525),(1173,14899961998),(1174,59380540940324),(1175,127007486173270),(1176,69823350849574),(1177,84122639843460),(1178,10268876934),(1179,74357940935341591244529842),(1180,201766424133708),(1181,33854018585810625662386222),(1182,9445881522749001547998),(1183,3320765255821304053764),(1184,3837386693622100205606),(1185,623995533130310267332200071364),(1186,4026966052),(1187,564567760418380473625071288420),(1188,37783101313563761207377956),(1189,69825498636358),(1190,16980336855),(1191,9335097462319832735908),(1192,4161183782),(1193,1144036364029116558),(1194,3837377660034230853670),(1195,4169419059958408093734),(1196,69827377856604),(1197,69823350874150),(1198,633898146676441616215547707565),(1199,9445818464106941382829),(1200,77078319244940828349309135),(1201,101716705206406),(1202,140204578291884),(1203,562985691106377760),(1204,563017031214440493),(1205,38388007008284184792236081),(1206,508960090515308561),(1207,130300517498972),(1208,218254266122244),(1209,140750441799847),(1210,14899724475),(1211,131956697178221),(1212,563000535318700052),(1213,201764276387884),(1214,8892402627796626964589),(1215,563017029805252677),(1216,81919790981188),(1217,1040433780048076967),(1218,58337459770249213264109617),(1219,46732801245209),(1220,125350030385157),(1221,67623992074260),(1222,4612100396326712680473),(1223,495453140528119846),(1224,554002134774620228),(1225,1126021967399051474),(1226,140202498285778),(1227,73753035317191154129543332),(1228,382835108740366361),(1229,79172421296209),(1230,120956212355205),(1231,549499084701319205),(1232,9408965512754617868478),(1233,1148553160883396798),(1234,13221199957),(1235,13826097307),(1236,1153061709319823535),(1237,4612172464368527114300),(1238,8560320698775009263749),(1239,563017031214735452),(1240,238708374114467845),(1241,14765162643),(1242,936845491127328910),(1243,68725651243059),(1244,8892267487367984693388),(1245,8449599696438547349637),(1246,1148553160883421371),(1247,72543814246061062355009672),(1248,1139529467276443801),(1249,14765744276),(1250,9999974485),(1251,1108007568621101269),(1252,563017031214342189),(1253,4649007398023202455628),(1254,292766963879641105),(1255,123708749963454),(1256,990910679572062229),(1257,8302025743849005637831),(1258,9002984003701568995476),(1259,486445941139071012),(1260,1135039062794535017),(1261,9445818464106941358256),(1262,1080989269122424916),(1263,69825297096763),(1264,936845491261546632),(1265,572024230469492830),(1266,120957890101393),(1267,77077544414117043620905126),(1268,74357239914028594649227462),(1269,1108004270018969747),(1270,77077322904565522978218132),(1271,83572547723273),(1272,9445881521099733999809),(1273,60480052568102),(1274,9408979020803647135925),(1275,101167217672229),(1276,1144046262788087982),(1277,38387490413869084560539692),(1278,4685981958661636407358),(1279,140753663172792),(1280,9445818456959444779215),(1281,1153045214162247888),(1282,9445818456959042117839),(1283,1153045214363582679),(1284,563017031214735420),(1285,118759605084293),(1286,101167217803417),(1287,140750441873553),(1288,1130537659238097044),(1289,37222724842572600752636347593215344664),(1290,121504558719036),(1291,137451705688242),(1292,1108009218291196117),(1293,101167217582213),(1294,14765482132),(1295,15435898921),(1296,1153060609606951141),(1297,9076843046387410083975),(1298,1148557008301686965),(1299,572025879736934494),(1300,124806919266468),(1301,604184865318294815096062640276),(1302,1153060607929024717),(1303,140750441873471),(1304,131956697014313),(1305,9372026932528314458153),(1306,140202632142993),(1307,77380144857964064949264560),(1308,1148541614534877394),(1309,572019282331623472),(1310,9408965512753543889007),(1311,120957353230469),(1312,56631627399206),(1313,1139544861982818427),(1314,9408979023552426025150),(1315,1148550411634352305),(1316,6494006100305684603015),(1317,9076897086833086054523),(1318,131951059410985),(1319,9335065929974743187604),(1320,1153045214430691423),(1321,9076870068535266418886),(1322,28413151353713248478363669),(1323,77380661402831873436532908),(1324,1132442831825463782566938329108517933853001244806646057861426989563908),(1325,3689754181594427990020),(1326,37783101318059662709923844),(1327,16106987561),(1328,140203907358904),(1329,9261364533069014925476),(1330,9445881518899099713708),(1331,131956831232101),(1332,117112149426308),(1333,66498890031610683836121220),(1334,4169432557562009690129),(1335,140754602696888),(1336,454896551270432809),(1337,9003002017000365129797),(1338,4612194980714980483113),(1339,9261305965378909757502),(1340,860283745827127432),(1341,1747442840008957956),(1342,8412706190696794882196),(1343,4612172464368527310884),(1344,508960090381459488),(1345,8188084243),(1346,15302434957),(1347,563000534983155732),(1348,17282053177007426723718187985863229444),(1349,9445881522749001416894),(1350,73752887702699021316554893),(1351,4575067281746565644332),(1352,1026941675615436981),(1353,26642423812),(1354,106115221553215),(1355,495453140528414761),(1356,596753900130835802982527934599),(1357,1837530776884428881),(1358,14831755284),(1359,572008835897319450),(1360,1085481321462112396),(1361,12147925126),(1362,122058542555271),(1363,69826371133531),(1364,8523227183),(1365,8188084283),(1366,4169459613798752714829),(1367,1130538760897487046),(1368,563003285440167968),(1369,119860458823823),(1370,2361457992901419450412),(1371,9335137965575863828625),(1372,60480052568105),(1373,140199880671404),(1374,3689731631706561101828),(1375,3837206520499141812241),(1376,572025876515348512),(1377,990910129817288885),(1378,4132476041012858945552),(1379,572010485097603104),(1380,508942496047636512),(1381,968371786755506323),(1382,968373436022988947),(1383,14429888659),(1384,118761684983879),(1385,7933036799935214919816),(1386,53332421550148),(1387,563003285439782937),(1388,140750441808044),(1389,508960089911697440),(1390,37480722248671019093557292),(1391,1085494518219399313),(1392,563003286044188704),(1393,1842018978986401800),(1394,68725584339004),(1395,468430990793490473),(1396,4648867771589467684908),(1397,549499084701474866),(1398,698235057715145910666859528210),(1399,4575211414528975290444),(1400,53880029593638),(1401,97926681174498902400401412),(1403,1153061709319692478),(1404,1108007568621101235),(1405,9445881522747390746814),(1406,140204712845505),(1407,414377897445457925),(1408,4685972947613352853567),(1409,1026918033095172228),(1410,69825297104955),(1411,4575220423377497473100),(1412,572024229395554366),(1413,139105000063189),(1414,56631627399209),(1415,9445872513900345139405),(1416,1067415241476603984),(1417,69825297129531),(1418,68725181653069),(1419,74357203047562045128589464),(1420,4685981960860727042128),(1421,140754602696880),(1422,1819489987478298665),(1423,4169450606599095320655),(1424,37783101295547713162223652),(1425,4648867771589669011500),(1426,118761685901510),(1427,292763115857453076),(1428,1004420927289540672),(1429,571992890025566240),(1430,68725651243067),(1431,9408965508355497582782),(1432,140202699604172),(1433,140203907358896),(1434,138003609223383),(1435,4685761259737088163884),(1436,9408947493957323702462),(1437,1108007568553976006),(1438,4575283472122811891761),(1439,9445872497403442266260),(1440,37480832969667857997201457),(1441,314465183056012789434441646124),(1442,37480832969669508069965873),(1443,167679415926828),(1444,33852284393686771224117264),(1445,3984965149810598518789),(1446,9408974517205159870566),(1447,9335151509363248971948),(1448,13429788193594314162225),(1449,9408947495606255362220),(1450,52507021154371744473241575591072071706),(1451,56631627472937),(1452,9408979023553701462238),(1453,1837515932202229766),(1454,73752887684684622807072900),(1455,9408979020803647135934),(1456,1153060609002873019),(1457,4686036002406786629717),(1458,77380587633869974691815598),(1459,55531511914573),(1460,382828510462550021),(1461,68725651284027),(1462,486445941273698340),(1463,3837386691975785865248),(1464,77380661402831873436410028),(1465,1824027674583752780),(1466,1783495277937418316),(1467,1639378441399312433),(1468,1135029716073300092),(1469,12818202662),(1470,77380661380308928101482672),(1471,486445941273698372),(1472,12913288357382778961998),(1473,468429892825489444),(1474,2515249074903823188992562502352900),(1475,70126220825214540153864254),(1476,14967038156),(1477,4612194982366664065072),(1478,307042983687456031321362907180),(1479,563003284902903825),(1480,436895898266763281),(1481,132504104681649),(1482,9261364504478491115668),(1483,1108007568553951303),(1484,74357498236003469619675302),(1485,68725986992196),(1486,68726725247067),(1487,562985690770808864),(1488,633902378359595187678180262094),(1489,633902378470248625024578281678),(1490,1040453574210543748),(1491,120960037585041),(1492,1085481871150817420),(1493,1148557009711145135),(1494,117110337872050),(1495,792713258406576263),(1496,132503634845865),(1497,130307430326404),(1498,1468220762757849127),(1499,1643868844672458756),(1500,33853944789819434383802372),(1501,277331515718272872864387997757),(1502,56629211316271),(1503,261234070107922436),(1504,468430992672694351),(1505,761188611106349190),(1506,292766964148019217),(1507,454914145603756037),(1508,42374132388109497791028127430919815206),(1509,563017030878896181),(1510,33853944789819433645621292),(1511,69823350931488),(1512,9335065917328413073556),(1513,9335065929974743072916),(1514,9445872513900143747292),(1515,10402971780),(1516,126457663250569),(1517,8892375604549394137252),(1518,8412706195644597207064),(1519,689131017068421252),(1520,4169450606599229276177),(1521,508960090381090833),(1522,1153061705292906668),(1523,495453140528439343),(1524,3689691126247949647876),(1525,936845491127328904),(1526,77078356043825340945924120),(1527,9335178535359664062637),(1528,959367887847833748),(1529,73753367372096930460377261),(1530,572025878663045180),(1531,9003074085041173471396),(1532,101165338599557),(1533,140204712829121),(1534,50583239565337),(1535,9003002018649968648388),(1536,869299194170900625),(1537,6087988553658181394524),(1538,9003024538847128756372),(1539,1153060608667295957),(1540,508966138433806372),(1541,563000535318634528),(1542,52232909922324),(1543,105015240073371),(1544,75566940623003906559590578),(1545,9003002018649834406021),(1546,66498779337637093843304582),(1547,8188084277),(1548,9445881516150320775343),(1549,1153061707239112879),(1550,1148541614802468880),(1551,292763116058812448),(1552,1031423831812808852),(1553,9445881521099398504670),(1554,6577168443),(1555,140202162692249),(1556,1085491219885859020),(1557,9445881514501254799550),(1558,9445881516150522241214),(1559,122059818131646),(1560,1040450275608510662),(1561,468400752277233669),(1562,9445872510600803426485),(1563,1153061708312993982),(1564,1153061708514320574),(1565,1148557008569901229),(1566,5608377720136916172824),(1567,9335178535359664062669),(1568,120960775823493),(1569,1108004270019068111),(1570,828755250437587089),(1571,9002984002601856114836),(1572,9408879927867479834831),(1573,436884902143926289),(1574,69827377741889),(1575,8302007727800557535380),(1576,999917878962151559),(1577,562996687028002841),(1578,76473561187228334476247204),(1579,1139543212782297220),(1580,572025878663061569),(1581,508960090515251217),(1582,9076798001593970188423),(1583,139102651064473),(1584,106115221553324),(1585,9445872482560035201172),(1586,122059683774599),(1587,572025879736934462),(1588,77380144848956864553558185),(1589,184665178586120209),(1590,9003002018649833898131),(1591,1013428677844263047),(1592,138554573168781),(1593,9003056070092773687460),(1594,1139534415481462938),(1595,95117554851974),(1596,118757524668425),(1597,69823350931504),(1598,9408852908469007302810),(1599,9445872495206566863053),(1600,1108007568822436055),(1601,4169459613797343305769),(1602,562985691106394148),(1603,1085480221950484616),(1604,140204713058533),(1605,77380144848956864620781744),(1606,2597141),(1607,1148557009375387823),(1608,1062977070777794597),(1609,77380661380308926557970608),(1610,120958427021465),(1611,508960088569397265),(1612,135254628827351),(1613,1067415241073754160),(1614,1139543212245655772),(1615,1148557009375502556),(1616,1139534415213011140),(1617,1139548161054703709),(1618,126459138875433),(1619,1148550408278778001),(1620,255035294982229662649265733636),(1621,1031427131354554537),(1622,8892371076208741654664),(1623,9408911461862038323398),(1624,1837528577726980174),(1625,4685878361574743728172),(1626,604186074354943536044875022504),(1627,140202833617080),(1628,1139543212715376833),(1629,1842018980395655174),(1630,2535603286540910613948541442342918),(1631,8265105231902718238868),(1632,418881499220639797),(1633,73752924623204367514050724),(1634,3209994702895569846276),(1635,563000534983090213),(1636,1468229559052197894),(1637,3006791),(1638,9335178535360132718660),(1639,9335065929424987136153),(1640,9002961468658854166676),(1641,1148557009375518910),(1642,626473226744648405331644784657),(1643,572024230469492801),(1644,130306356584580),(1645,1130538761300140230),(1646,77078097870495646521802942),(1647,572025879535558743),(1648,68725986992148),(1649,1148557008704356545),(1650,1031430430090764457),(1651,828755250437587079),(1652,131957302001805),(1653,87046828264671275875835928),(1654,2292152472784079615701248995540996),(1655,140754468946133),(1656,9261364524271848161428),(1657,1153027620230996121),(1658,936844941103145105),(1659,1153045214430691535),(1660,69825565777970),(1661,114905475432480),(1662,436884902009765913),(1663,121510263562405),(1664,1153060609002799277),(1665,125357547167876),(1666,990910679573217428),(1667,139104395829441),(1668,68726255427661),(1669,563012080190726176),(1670,55528894308372),(1671,1837521980522930254),(1672,68726725247027),(1673,139104396026081),(1674,1153060608130326709),(1675,15436415081),(1676,1080994217999433876),(1677,9445872508401713119380),(1678,463926290513469476),(1679,56631627259945),(1680,1837535725022380082),(1681,454892702778163205),(1682,9408979023553500029150),(1683,140754468692149),(1684,2990417),(1685,140754468577477),(1686,468430989384081446),(1687,139103322218702),(1688,1148550411634647238),(1689,1144006672785416293),(1690,4649011904371877331020),(1691,68725584339012),(1693,309515236103133249538357248004),(1694,68727664713805),(1695,13503584176538181550119),(1696,1918569481602930360324),(1697,67707742059745419619147924),(1698,722988418703555085364703068164),(1699,14315123789751604518916),(1700,16107995241),(1701,77078245480481981489201327),(1702,959372835650085017),(1703,131947905556497),(1704,47832245641220),(1705,1139548161054703841),(1706,1148541614467727558),(1707,1153054010859307213),(1708,508963937866604583),(1709,2515298598550983041090666382344268),(1710,563017029805154349),(1711,10256777048638680662034),(1712,999917878961578119),(1713,2292169807269803029477903456124964),(1714,69826371084375),(1715,3763487110841554223108),(1716,38386900045993434027507756),(1717,53332622811168),(1718,30829305680793252013326340),(1719,27203967239144242988359686),(1720,885524789128048197636),(1721,1475820599486753849348),(1722,30224768984008543076139012),(1723,572017631654699070),(1724,16980353230),(1725,1819489987612450848),(1726,99517815898244),(1727,454892702778335252),(1728,9445746396616157954201),(1729,130306893258900),(1730,71939646596761015184359593),(1731,8191327264454321799303),(1732,3542193746401240399948),(1733,8191327264457878454404),(1734,247606143699950350403966746630),(1735,1153051809688305837),(1736,38388006877664403509452853),(1737,4686022496006420889679),(1738,454899300049502253),(1739,8560329705974398263431),(1740,234200376172134404),(1741,1783478785128718412),(1742,13503521126143398363185),(1743,1067476821644869837),(1744,9076870067985174806567),(1745,572025878663061566),(1746,117661570228361),(1747,118761551495321),(1748,74357830308926942525276326),(1749,972894629849899161),(1750,9076870068535266394247),(1751,3763541157889266212870),(1752,9076838537839242788999),(1753,56629010014249),(1754,468430989316923400),(1755,118759605084307),(1756,3320805789321354428420),(1757,508960090381033489),(1758,309519165997544756920166334510),(1759,28715419661567709145317420),(1760,9445881521099197178046),(1761,116561924366485),(1762,1787996129121304626),(1763,9371945897976021762183),(1764,69825297104934),(1765,9335065929974877429893),(1766,463926293332418598),(1767,10773132750418941878293),(1768,468429893160902701),(1769,1842007985816510510),(1770,4685941425713019625513),(1771,387337607111032836),(1772,436884902143983641),(1773,161082346160172),(1774,68726725238869),(1775,135802035544228),(1776,122604069830694),(1777,609136020532996765652872274068),(1778,4685941425714160476201),(1779,38085295888475773427105836),(1780,279808000370424894123485380652),(1781,4612122914324849532953),(1782,4612194981816908029993),(1783,69827377856572),(1784,572025879736934465),(1785,46733808017433),(1786,34156176249234388490338350),(1787,8523395679932774809753),(1788,126457663250575),(1789,2140061028622279057429),(1790,68723436593188),(1791,4161232934),(1792,572024229798355023),(1793,123709488275664),(1794,1824014480712024068),(1795,4462605536486995554869335422533696),(1797,3837377684775725506565),(1798,69826370871355),(1799,51682885640271),(1800,4686036006805369921598),(1801,563017030879060045),(1802,3542202755249762582604),(1803,17531121683047830522052612),(1804,508942496182009897),(1805,68726725271643),(1806,27203708975711765798461486),(1807,990910679573217413),(1808,508942496182009901),(1809,563012080190865453),(1810,13221142548),(1811,4612122903329531928601),(1812,4575224926977527496773),(1813,30829748429675369062522886),(1814,4169450606598961078320),(1815,4612235519711716900941),(1816,8412706195643724668980),(1817,14647183216718607884326),(1818,572019281995743291),(1819,139104060448961),(1820,1031445275444158597),(1821,1013428677709955220),(1822,8301904127414995460222),(1823,120959500714117),(1824,8265105231902517043353),(1825,554003234286264358),(1826,4685981958661636603942),(1827,4575080794195117850668),(1828,218258896732164),(1829,8265105231902718238856),(1830,468430992672546863),(1831,631425591586592153364990525630),(1833,292768064666509353),(1834,4169432579004164341805),(1835,9076798001593969614983),(1836,9335115478367811158180),(1837,12819161141),(1838,14647097629632178044934),(1839,508963938873499696),(1840,319784162456412164),(1841,3468379727613890043908),(1842,1243022086067363844),(1843,1842000836507639812),(1844,468412297619251205),(1845,224855966498820),(1846,9408979023552627589310),(1847,30226540074123042901508100),(1848,4612194982365590298672),(1849,52232909922372),(1850,123314123377398915814506500),(1851,468400752277372935),(1852,292768064666279957),(1853,53882311630898),(1854,572025878461669447),(1855,69827377684559),(1856,123710025187532),(1857,1567320846489067599),(1858,12027736554903505084422),(1859,8032148673669726410788448611188780),(1860,549957119701187065921674457201578011402284),(1861,5624920749386154481781761504936779049792310179106868552892434),(1862,14610258207224705490976),(1863,563017030409134125),(1864,3320805789321354330116),(1865,891803995953307783),(1866,123709890969806),(1867,15101305038),(1868,3579096240098713477140),(1869,76472860125375243847475352),(1870,76473561164703732423573598),(1871,5131994378050512325902531052699716),(1872,68726725025851),(1873,549500184347164711),(1874,85233771693743397298200626),(1875,69827176546369),(1877,12752216206),(1878,4575080794195117875246),(1879,1139534413736427696),(1880,15053115190025522962517),(1881,436899746759057433),(1882,454899300049461268),(1883,1245271),(1884,807175292440344976820114178054),(1886,4575224925327924510740),(1888,9335065917328211706009),(1889,594265624577617304826616905769),(1890,3689740669695563972612),(1893,15053115172981817532478),(1895,46732801286149),(1896,901257829322023520593879793672),(1897,140750441873580),(1898,572019281391763503),(1899,1159747648657206751264525863732923117592428548),(1900,1159747648657206746312765706591402017995931652),(1901,1159747650817283381482278220590130634397106180),(1902,1416238894188407807824419181885374721740152838),(1903,8523595835),(1904,314454301358410541687518576644),(1905,76473561133181838197891236),(1906,119688342177844645083955253),(1907,891803995416363143),(1908,1085491219885859022),(1909,132506252427473),(1910,36907332060313073200918166236049127507381563998212),(1911,1783494178157273166),(1912,17281140446292341691412265411371122692),(1915,119687493325850789502328868),(1916,307039356430422385456828170244),(1917,15053110685878018875453),(1918,468400752680050724),(1920,122116118070794023541743652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33246b88ed11259 0x16bc35b84fd07fa 0x1e3406a80dd02f6 0x7243e68cbb0fa2) (w 0x1114021810d0162 0xe5c1828ae48b5f 0x16a41e58cc91512 0x12246848a7f09fa)) (q (w 0x32ec06a878d0b5e 0x111402187cd01ba 0x724058810d02f6 0xc541a085008b5f) (w 0x1db416a80c505e6 0xf2c3e387d10e4a 0x8bc5a08b51171a 0x3145aa43158422))) (q (q (w 0x1ccc39387650e96 0x182428082d502d6 0x18bc18a827104e6 0x75c11782110c66) (w 0x740be8e0b1696 0x12042438e630022 0x2940e480b1021a 0xb0a18ac4450b5e)) (q (w 0xd8473146b785b6 0x72408683150852 0x29520e4c5af014a 0x2c408681c90912) (w 0x21ea052c5af014a 0xe7a058c6cb0d92 0x2240a941c9987e 0x10401e81d6862b)))) (q (q (q (w 0xd14137816c8b5f 0x5d415b831b0686 0x1b5436b88408ecb 0x184c27a878e8f9b) (w 0x303459383a915ba 0x9c472f842b085a 0x2a261d58612925b 0x119c3c783af1c59)) (q (w 0x2a241cb4af59cbe 0xeac56e4a899536 0xadc1a484f90c26 0x2a2465d85af02ea) (w 0x12f449682711cbe 0xd2415b85ae9683 0x10a468784f71976 0x24b41388e5f1682))) (q (q (w 0x2d0636c887e925b 0x2e3636686cb1081 0x2d065c68b411095 0xea43bf84c114b5) (w 0x3b3c215842d181a 0x1ee477c84cc8eff 0x18d43b2846d171b 0x3c040ba8ca90f2e)) (q (w 0x1cc44b886f31976 0x4443bf80d50dce 0x39d23b2cecf0542 0xbc43dd4c3f872a) (w 0x25442b087970c6a 0x30fc5c64d398542 0xbca704c0d51976 0xadc2a683230ce6))))) (q (q (q (q (w 0x15822a6c2a102ea 0x38b60d68db30d5a 0xc440fd808f1db5 0x38b43cb863505da) (w 0xe8c2a682b91c5b 0x131c2648133072e 0xa840b78e091dba 0x1b9c3b187311976)) (q (w 0x1bac38680070e56 0x32ec5c64e0981aa 0x110c7164b8d81aa 0x5bc099854d0572) (w 0x124c74183a5171a 0x1d94704842908ce 0x1d8c3988cbb0f5a 0x1c34003872b0dce))) (q (q (w 0x2943bf80d50dd6 0x43415081111d9e 0xb540e383428a9b 0x32a41c085dd1a72) (w 0x24b47808175056e 0x130c3ee878d0de6 0x25c465d84c1097a 0x444767877f01aa)) (q (w 0xcc419f45dd8542 0x338c444433f910e 0x20ec19f8a211122 0x1d962f38dc0867f) (w 0x2124447888b0662 0x183c3ac833f1126 0x179415c8951038e 0x1eec0ff82ed05e2)))) (q (q (q (w 0xa843cb86350cd2 0x33ac30942f18fba 0x158411f85e315b6 0x110c17881ad1b66) (w 0x10a41d183ab0bba 0x12f46cd8d0f0742 0x1cc42a684c10986 0x32ec37389710fba)) (q (w 0x4343bf80cf01aa 0x44476780a50976 0x3b640e68a5885e3 0x1c0c1ff8edb00f6) (w 0x21e20e6c6e70eae 0x18dc331869d095e 0x183219fc6790d82 0x734305840104e6))) (q (q (w 0x34740d28d3f011e 0xd74375870d02f6 0x23e373873102de 0x7360bd81d112a9) (w 0x11b431a8525011d 0xd743ee87a3072e 0xc42047c2a1039a 0xf5c76d807b0e1e)) (q (w 0x69404783cd07b2 0xa841ae816f039a 0x1cc43818cbb02f6 0x35437387630eae) (w 0x2e0c2338492811f 0x23c263837c839b 0x5ec0e6842906ba 0x2d9a047ccbb0f5a)))))) (q (q (q (q (q (w 0x23c2608d9b1a1e 0x32ec37989711e02 0x5ec46982b901aa 0xa84767811105e2) (w 0x16b2047c0a5021a 0x1a541d583971cbe 0x2dac58e8ae50bf6 0x36a20e6c7d10612)) (q (w 0x746331851d0bce 0x1f2a178c2b70d29 0x18d434885ad0f2a 0x10b42468ec486fb) (w 0xffe0888ecf0856 0x3b5a249c1ad0ac1 0x33140d289510462 0x1b9c381817500f6))) (q (q (w 0x153434582b88a9b 0x124c3cb86350cde 0xf641eb8eed02de 0x123477783d1079a) (w 0x25c43798cbb0912 0xffc06a86e70e62 0x153676782a10222 0xffc65d8ecf187d)) (q (w 0x3bf43a945dd8222 0x5ac15b830504b6 0xeac28185fb0d2a 0xa841cb84cd0746) (w 0xe441b2425b8f72 0x10a40e685dd04b6 0x1e0c75887310a9a 0x32ec37386f312e2)))) (q (q (q (w 0x29408683ff01aa 0xa840888ecf011e 0x25541188950839b 0xc343798753034a) (w 0x234c15c80d5060a 0x3b3c08881cd02f6 0x202a047c08f0542 0x9c457a41cd88c2)) (q (w 0x1a9c2e7847084b7 0x1043a08d4487ff 0x296a238c001007a 0x19242a1454d803e) (w 0x198c2fa8d248bbb 0x1c0e05889148c1f 0x16cc386c58b0a85 0x221c44688910a3a))) (q (q (w 0x397a381c65b0e06 0xf5c249870304e2 0x2c72387cd3507a2 0x76c13282711d12) (w 0x1f6c37b8021002a 0x13242388791072e 0xd6c3878de5021e 0x283c2df84168e1f)) (q (w 0x212c16d85110d3e 0x1d065128815110e 0x1d0443f88c31081 0xf5c24987030bfe) (w 0x2d0469a83c907a2 0xb4c0eb47038976 0x18d437b8021002a 0x75a3a0c7bd021e))))) (q (q (q (q (w 0x43c37b8021002a 0x21ec76088468eaf 0x1dfe47e87cd1022 0x540ed825704d2) (w 0x19cc37b8d690042 0x6b43a0810f0cd2 0x1e441cb8757034a 0x1c3c38184c908e2)) (q (w 0xd6c23f8c0d1056 0x2164215842d0752 0x9c46198d408e07 0x20cc0e888348e1f) (w 0x212a3e5c8311072 0x20c65a0881518c6 0x245616d89ed06a5 0x184a496c08f1055))) (q (q (w 0x2dec36149ed84e2 0x124c2af85cd0c66 0x23c6a84a59835a 0x23c381801f15eb) (w 0x3a7a5b3c10d014a 0x10a423f80cf04b6 0x2940478b670e06 0x1bda12dc92d021a)) (q (w 0x7c6a8492d8356 0x1cdc0b6834496cf 0x18d43398201151e 0x9bc1698e870f2a) (w 0x30cc0eb825904ca 0x1c3c6a88011003a 0xc7c0878de50222 0x2162100c7030992)))) (q (q (q (w 0x294047820104b6 0x20c441c4201821a 0x1c3628e870c84b7 0x20ea387c78b0701) (w 0x2d0425d833f0662 0x29438180cf04b6 0x23c3438201021a 0x110c52c433f838a)) (q (w 0x12ec5a0825b067e 0x1a1c38180cf0402 0x71408680a5011e 0x1db45aa875484b7) (w 0x18d43968797018a 0x182c13486a707fe 0x204416d8846867f 0x214c3268c9d058e))) (q (q (w 0xb4c509833f0efe 0x75c12b81a505aa 0xe94008801d1866 0x196c3c78d51075e) (w 0x80422084251056 0x4340478703019e 0x29412d84c9098e 0x714343842908fe)) (q (w 0x434047870316ce 0x8060e280a50d0e 0x44412dc0e31a81 0x1c0c10081ad021e) (w 0x1a1c086808f014a 0xa9c5784201838a 0x23c00f8d40867f 0x1a9e08881c5021a))))))) (q (q (q (q (q (q (w 0x20a441c8ce31065 0x1a9e08786a68e6f 0x230c3ac88ed1121 0x1a1c7038d5b128e) (w 0x43c07180de8eff 0x34fc3bf87369063 0x1c44418877f835a 0x121c3c8874d0fb6)) (q (w 0x1a9c214847f09ea 0x130425d810d011e 0x29410084bd0986 0x1dfc3ab4947838a) (w 0x1e442388d0f0fb6 0x10b423f84f5090e 0x12ec04789470856 0x80425e84c30982))) (q (q (w 0x18d23bfc1c5014a 0x2c7433b8347059e 0x35ec4188677984a 0x343c3c887190f7a) (w 0x1a9c21484f7090e 0x12f4260810d011e 0x1a1c10084c30efe 0x1d5a4a3c1c5014a)) (q (w 0x11c43de8d7b0cee 0x13dc2438d0f0f22 0x23c4a3842b085a 0x12f426184c10d0e) (w 0x8043bf81c5014a 0x121c3ab83968cef 0x44412d842b085a 0x12f433b81ad021e)))) (q (q (q (w 0x23c05282010982 0x2bd2100c1c5021a 0x85c0c34677838a 0x223c69f8d5a8eff) (w 0x1c6406187db1062 0x13d42438d0f0f22 0x222c44986630852 0x12f43538b9b1092)) (q (w 0x43404784c10986 0x8040e280a50976 0x21e40e8887a928f 0x1b4c48a4a1390ee) (w 0x224c16d8cb6922b 0x30f441b884910fa 0x2bc62338d35091a 0x35a435882691b39))) (q (q (w 0x350415382cf1866 0x6943ed810f0c6a 0x20c43c887950356 0x19ac2468eef0e32) (w 0x119c086808f1d62 0x1e3a57ac1c5014a 0x714052842908ce 0x22c1478c6096ab)) (q (w 0xb0c09b802f044a 0x20dc16d8c9502a6 0x204c4248b550742 0x2940868af115ea) (w 0x33c10081c5011e 0x1a9c214847f128e 0x216c71e8a1295e3 0x20440e8880e9427))))) (q (q (q (q (w 0x284e5098815101a 0x1e5c3978ea50ea9 0x182c344868d0c6a 0x284c3e5426984d2) (w 0xb4c16a883b04d2 0x38c12b81a3034a 0x4340478d511866 0xf5c2148467128e)) (q (w 0x2bc41e686a70992 0x80442c81c5014a 0x1a9e3378aaa84d3 0x96a3e5c6db13fd) (w 0x4440e2808f021a 0x96e13481ad021e 0x9a63ab81ad0e81 0x76c3a0c257069d))) (q (q (w 0x2af442d80210662 0xb6c216812700aa 0x23c238810f01e6 0x714215848d085a) (w 0x7324a3c25b1076 0x202c40a8a138da6 0x4342208425128e 0x20ec0e280a50976)) (q (w 0x96c215847f19c2 0x251e0e2808f1056 0x6b469f8d5b0eb1 0x1e443ab83530fb6) (w 0x13d42438d0f08e2 0x12f4198842b085a 0x224c38182db0982 0x2944a388371026)))) (q (q (q (w 0x8040e2810d011e 0x9a23abc83b04b6 0x23c758879108e2 0x71405284c9098e) (w 0x10b4134c48d0cd6 0x1c0c3ab825b0856 0x43412d87570986 0x96e0e2808f014a)) (q (w 0x7140478b671735 0x23c5b384288e07 0x37143a74757838a 0x2aae181868b128f) (w 0x19bc0b687391639 0xb54555837d068a 0x9c40d6837d85a6 0x38c12c826504de))) (q (q (w 0x1d5c24686771866 0x19de381825b021a 0xd92381c16d0691 0x1d4a3abc76f0ef6) (w 0x11c455e4aab863a 0x1234216810f011e 0x11c60e286770856 0x964132826f06f9)) (q (w 0x8400a81db03ae 0xf5c2498c8308e2 0x9a469a83d1079a 0x12346708c0d085a) (w 0x29433b825b0856 0x10a212dc1c5021a 0x2162134c42b0a9a 0x29fa100c25b0402)))))) (q (q (q (q (q (w 0xc3a12dc59d13ee 0x10473b437d9ba2 0x15363448aea88e3 0x1bc458e81a71ced) (w 0x37c6a087110e2e 0x204436781cc834f 0xd846a841cd902a 0x714047842b0852)) (q (w 0x32cc69a46778402 0x1a9c77882d08e2f 0x25c429285a90a9a 0x7fc11e82ea85a3) (w 0x1a4476d830f00f6 0x1d9c3ad87070c16 0xb44299862f12e2 0xf341ec83d702de))) (q (q (w 0x16bc4b887351dde 0x23c2448d09014a 0x19dc08781c5021a 0x1a4211ec20106c2) (w 0x8c416b82d18c62 0xf640d2816f1dae 0x1d3c03d837d079a 0x1c1c39a87671dde)) (q (w 0x122468480a512e2 0x43c0e2810d011e 0x14bc0bb83610cee 0x80411e85290d4e) (w 0x1c5c745407b8222 0x80468481c5014a 0x2b60b780ac847b 0x5be3a98b490e72)))) (q (q (q (w 0x1d7439880ad04f5 0xbcc062872b0e4a 0xf341ec82d502de 0x5f407181a5047a) (w 0x14646a08011002e 0x16a42ce868d0c66 0x14e429a85af0d12 0x119c244810d011e)) (q (w 0x19dc08781c5014a 0x5e100807b085a 0x10b400b801d1aa1 0x5e0e2808f00f6) (w 0x1a9c03dcef11ded 0x2b64b885250b52 0x2b203dc97100f5 0x1ea056c52f0b5e))) (q (q (w 0x18bc34883030616 0x90203dc5af0a66 0xf641eb81a5063a 0x1bcc777874f163a) (w 0x14a4353811112e2 0xd84056807b02ee 0x29400b8201021a 0x1ee33b810f038a)) (q (w 0x1ccc3938aed0e95 0x9bc16a834502da 0x35040be80e304b2 0x23c29a85af0c66) (w 0x119c2448017021a 0x10b408781c5014a 0x8042d4868900f6 0x69a056c6770d1a))))) (q (q (q (q (w 0x2b400e8383054e 0x5c047810d0b52 0x10b433b810f038a 0x69a056c20100f6) (w 0x26ac5a583030616 0x43c03d842d015a 0x8040e2808f021a 0x43c7244017802e)) (q (w 0x20da056cd9b00f7 0x6b46e6416f8e6e 0x21f465b8892834f 0x8f45a08776847b) (w 0x20ec0b7880505b6 0x147c25d81c5034e 0x10a41ae8361015a 0x29404780170402))) (q (q (w 0x36e20b7c1c5021a 0x43c0b784c70992 0x294214836106ba 0x2f720b7c201038a) (w 0x11fc08682010a3e 0x23c41581c502de 0x382c748416f838a 0x14645ab81af07b6)) (q (w 0x5bc41d41a78402 0xf146c185c682df 0x6be0a9808d0d42 0x10a41b0835d0159) (w 0x8f60e28201014a 0x71405283610159 0x9ee11e84870402 0x2b40be8b511695)))) (q (q (q (w 0x10b44188d3f1906 0x1c643e787db04f6 0x13d42438d0f0f22 0x130c25e81a7047a) (w 0x43404780a50982 0x7140b780170402 0x5f600b8858815b 0x6be33c865b035d)) (q (w 0x21fc23f823d81e6 0x216a13dc80b105e 0x23c056827b144a 0x5f433b847f021a) (w 0xdf60e282010a3e 0xfcc2e685e71d85 0x1b2c33185111a4a 0x9ec1be88391066))) (q (q (w 0x19dc23f8467034e 0x12ec047810d02fa 0x5bc100851f014a 0x36e20b7c0ad038a) (w 0x131c100836106ba 0x5bc08780a50992 0x745c1417d838a 0x10a4216878f1aa2)) (q (w 0x5bc26384c902fa 0x71404780a5015a 0x60a00bc0170402 0x167459086950426) (w 0x204436887fe811f 0xd743c9873f011e 0x204c1988b9b06c2 0x4341598803102a)))))))) (q (q (q (q (q (q (q (w 0x29600b84c1097a 0x200c40a8cb71015 0x1b4443d40ad91aa 0x434056416f8da6) (w 0x35ba052c017014a 0x33841ae80ad8222 0x43440988011736 0x5f605284bd0982)) (q (w 0x355c2f6849d073d 0x69e4058811039a 0x182c70d83cd0999 0x32ec3dc81a70b3a) (w 0x1b0c08885cd0856 0x202c40083310da6 0x12ec22084251026 0x5f60be80a5021a))) (q (q (w 0x69e4148bfd1005 0x5f441c8bfd1029 0x2072052c0a5034e 0x1b4442b417d922a) (w 0xbc404741a794de 0x1cfc42c859d1642 0x10a41b0835d1b36 0x2b2047c017034e)) (q (w 0xb7c47888251a12 0x13040528017011e 0x29ba047c42b097a 0xf3458f40ad82de) (w 0x5be2ce8e1b1a6a 0x2b4214835d10b2 0xb7c40d408f811e 0x2940478017015b)))) (q (q (q (w 0x44465d408f9076 0x23e047885a814b 0x5f600b89c502f9 0x69e1ac828917c9) (w 0x28aa0e6cadb14b5 0x8060c885910cbe 0xc140b582630ea5 0x13cc65f427b8e6a)) (q (w 0x1104212845302fa 0x5f600b842b019e 0x2ccc30c861b0a85 0x30c36186370c86) (w 0xd6c25d86d10662 0x7c7388a5a85e3 0x1bcc13d8d8c86fb 0x1c24150811112e2))) (q (q (w 0x130425e81cd06fa 0x10ac06a8429003e 0x39c45f441cd802e 0x444198835504ae) (w 0x208c0e6881d0da6 0x5f440b80d505e2 0x207c2158429003e 0x23c00b8827104a)) (q (w 0x2392047ceb7022a 0xcc416f834f12ea 0x736131816a82fb 0x32ec6c6820d1511) (w 0x5c15081110572 0x12ec0be427b81aa 0x151a047ceb7011e 0x5f62c8818d0b6e))))) (q (q (q (q (w 0x23e41d808f10b5 0x73639a81cd0e9d 0xbc61c883930999 0x3a6a1bec8e5069d) (w 0x1b340d34453884a 0x5c40d454d85be 0x23c75b854d0b5f 0x31840c681f8811f)) (q (w 0x23c42d461b85be 0xcd460c408f9076 0x1a262ab8c248cef 0xf042e38bab14c9) (w 0x236434e86470312 0x19e461082c70586 0x185c68d47178cb6 0x1a7c31b86571a4a))) (q (q (w 0x185e28886790d3a 0x1a52392c63711c1 0xd7442947278b52 0xe603e80388e57) (w 0x33c2208425197d 0x3542398c4f30856 0xc2434a4737814a 0x11042128d428e73)) (q (w 0x1d7631882b88eb7 0x294544834104f5 0x41c1d1839684f7 0x10ac214801f1d66) (w 0x1ffe2c68c728eef 0x17ec15c852f1b19 0x44415087390612 0x207e214842b01aa)))) (q (q (q (w 0x10a400f80171aa2 0xd0a414c08f0856 0x20c615c8d8d041a 0x238618083070ea5) (w 0x20ba414c82910b1 0x1a4a4e2c80b01b6 0x289629789f78eba 0x1dde26084bd0eed)) (q (w 0x20a433c892910a1 0x216c04788050eee 0x16442d985468eef 0x24a4067875a9457) (w 0x16bc414885b0cf2 0x5823adc42b0eee 0x198c19986c304a6 0x306a3bbca650412))) (q (q (w 0xee42884929866a 0x20404185c695d7 0x352a576c1530d42 0xe5a578c663066a) (w 0x1cde25e84c10e6e 0x10ac214801f0e56 0x215c3648a208e57 0x140c415827b0cf2)) (q (w 0x10a400f87370746 0x1d6c25e84c10856 0x1cac28f808f1052 0x6dc19f874e84f7) (w 0x22d4130826d0a4a 0xf341eb8e5f0c16 0x8ec306472b87a2 0x1d3c18e826112a2)))))) (q (q (q (q (q (w 0x14a415c8301060e 0x34d423686350a4a 0x185a236c2a10e56 0x11b4058885104ce) (w 0x33c41484bb002e 0x2943dc82f112e2 0x7c08886f30e8e 0x23c21580d50852)) (q (w 0x1ee4178836504f6 0x7c41580a50f06 0x9ec3ad842b0852 0x2c64948776811f) (w 0x185a047c08f10b5 0x2f5a13dc6cb095e 0x41a178c14f00e2 0x1304687880501b2))) (q (q (w 0x350c412446d811e 0x8f230bc0cf0882 0x230c40c872b9842 0x1d6e19a81608e6f) (w 0x4dc3f58a350411 0x30842e0882319aa 0x6bc04686a1029e 0x33c39b865b0cf2)) (q (w 0x109423686170976 0x1224279847f002e 0x3a64409446d811e 0x1dde74c88028c2f) (w 0x17941a2868905ad 0x1d5430582a70632 0x1a84130826d0b36 0x1ddc74c8bed11ce)))) (q (q (q (w 0x185c33c865b1186 0x13dc27a848908fe 0x13043c887db1a1e 0x185e047848708ce) (w 0x1cda344ce411049 0x23bc12a473781e6 0xcd404b82a70632 0x9843f587550b9a)) (q (w 0x9b4305820904ae 0x208c09b88e719aa 0x6bc2cd8d831842 0x3cc04686a1029e) (w 0x1a2439b865b0cf2 0x1094687846d0c2e 0x13cc23f80170882 0x13dc27a84890982))) (q (q (w 0x1cac40d446d811e 0xea421680cf10b2 0x11fc00b8d35091a 0x3adc236808f08ce) (w 0x3409a824e88db 0x49c038807300d6 0xf2407985af05ba 0x93e75b846d0976)) (q (w 0x1ffa236c3030689 0x69a30bc65f0322 0x93c41541a78da6 0x1a2604b80b4849f) (w 0x1cae047848910a1 0x10b4010810f12e1 0x44415080a5057a 0x121c6cd8d0f0e6f))))) (q (q (q (q (w 0x1dde127808f0982 0x204414c1370411 0x10b2461c153029e 0x13341d487b91976) (w 0x1e9a266c4671a6a 0x133474187ad0e6e 0x1cac3bb84cd8222 0x612395c24f011e)) (q (w 0x284c40147378e7a 0x13cc23f8441084a 0x20ec16f81a68eef 0x23c0868777034f) (w 0x1dde2d7872b0976 0x5bc72f826d1b19 0xe0c4d5416f8612 0x85410680ae8707))) (q (q (w 0x30741c18d8d0f4f 0x1b9c37d806502de 0xae4660810f01ba 0xf341ec83090fca) (w 0x12340868d350eee 0x23c233847f002e 0xa84088872b09e6 0x13cc04784cd049e)) (q (w 0x23e42d824f0e56 0xdf20b7c3a90859 0x2954215424f826e 0x32fa1ecc11506fb) (w 0xb7c39844cd819e 0x14a477d86348e57 0x8455e87318dee 0x1dde46987e5085a)))) (q (q (q (w 0x1cac244854d10b1 0x2cc2395ceb70b5e 0x1cac41d48e789ce 0x1dde15087768e57) (w 0xaf415d8d230e61 0x9b410e4731885a 0x1d3c18385a102fe 0x146403b86350cea)) (q (w 0xa843838403177a 0x2fa43d18d67072e 0x32ec1d183cb12e2 0xdf40b480c1003e) (w 0x13fc21584fd0852 0x20da03bc4450086 0x5fe22088251c82 0x1fac04b8b3102c1))) (q (q (w 0x4e41048cd5066a 0x16fc6c18823026e 0x8f435086c9029e 0x205c32d88fd01e6) (w 0x13cc720421d8cf2 0x13cc0bf821d1056 0x1dc23f80170912 0x3adc395808f022a)) (q (w 0x21620bfc4250882 0x1cc094421d8912 0x3a340b4845f0fde 0x1ddc06780dd12e2) (w 0x13cc2208425021e 0x5fc22280430912 0x454047872b00ee 0x3203bc5af1d6e))))))) (q (q (q (q (q (q (w 0x1ac178417f9366 0x16bc079847f024e 0x8f416e881a847b 0x3adc41583d9002e) (w 0x8455e423d811e 0xf6603b885086fb 0x121431a85290a35 0x10b422280210d16)) (q (w 0x146e46982bb0856 0x84348852f1579 0xafc2168631054a 0x2bc38146758576) (w 0x36340328215041a 0x3bbc1c183cb07aa 0xa8440f82b91982 0x1bac4b886fd0e66))) (q (q (w 0xc2433a80c101ba 0x8560218115002e 0xe0e6c683010ea5 0x54a1eac657118d) (w 0xd5410482211d2a 0x1b0c1f781370272 0xcc4480892902ba 0x69c40c86d309c2)) (q (w 0xf6475b80cf002e 0x23c150851a8443 0x146e110823d00ee 0x8410987311ae9) (w 0x234c15d842b085a 0x146c1508111021e 0x88611e80170442 0x9ea28dc0af02d9)))) (q (q (q (w 0xc744a8427b89c2 0x216233ac5e51a7e 0x1114067821504f6 0x8f4047822107b2) (w 0x35d213dceb700ee 0xaec3988021060e 0x10b4150810f11a6 0x10c10a827b0856)) (q (w 0x8f475b8221088a 0x216c047801700ee 0x23e2e9861080ef 0x85618e8261068d) (w 0x8b4110ca1d0411 0x41c1e58396847b 0x3642808ac71ad6 0x93a13dc4c3022e))) (q (q (w 0xf660a7824f9166 0xd3c1e182950115 0x93c45983d90296 0xf0e1618189031e) (w 0x3adc47885af01e6 0xf66415883b002e 0xd6437ec2891165 0x1c1e36c870399e6)) (q (w 0x1d1a395c23b036d 0x156411d81b70e1e 0xc7c35a8dc907a6 0x1dc2228043002e) (w 0x34c06c86f68e1f 0x1d1e2eb86b08e63 0x11fc093806b02fd 0x3c16e801f0852))))) (q (q (q (q (w 0x339c006417f9aa2 0x3c1b088530ade 0x10b41d483970dee 0x16bc16e817f0856) (w 0x132475b8111021e 0x3adc0798077098e 0xf6e28c83da82ff 0x20ac1ec817f0e1d)) (q (w 0xf66067812682ff 0x1dde3588d9d0685 0x1b543d1c4070a21 0x1b6c36a88488fd7) (w 0x207e08e8342902f 0x130c26484c71c51 0x3c006482580ee 0x23c62eb860c91df))) (q (q (w 0x35406e89711ddd 0x20ea480c42d0852 0x195c2ee49298db2 0x284e5ea85910b66) (w 0x20ec42c891d10ad 0x2876035800c923b 0xd1a52ac2130309 0xc7c55482390a36)) (q (w 0x20c418383828a37 0x146c0db83db0707 0x1cd437d874300ca 0x1bac37983a50762) (w 0x3743c789710dce 0xc7c4ad842d1202 0x364466043a58542 0x132426383a5104a)))) (q (q (q (w 0x5c03b8111021e 0x364465e43a582fe 0x22a1d8c2a10cd6 0x54c1ec8c4500e2) (w 0x20ec71b82df1b06 0x33c3c783a110b2 0x24fa1edc4f308fe 0x10b415e83a90042)) (q (w 0x43c1d283b107b6 0x44415084c70992 0x454279817f00ee 0x254439586b487b7) (w 0xf6467382f08e57 0x10b4067883b05be 0x1d3c1928eca85e3 0x8410986f712e2))) (q (q (w 0x330415e882593be 0xbc449fc4270752 0xf6c222870f021e 0x5fc03b81110542) (w 0x114c40942f188fe 0x43c40183b107b7 0x12ec264810d074a 0x5fc08880770882)) (q (w 0xf4c48043a589e6 0xe8445543b191a2 0x3a0c409878f08a6 0x1e343d68eb90762) (w 0xa84220842d014a 0x24fc22284f30222 0x11143878803021e 0xa8417883a5021a)))))) (q (q (q (q (q (w 0xbc60bf80770222 0xbc403b84c310a1 0xaec1d48824874b 0xec6150842d057a) (w 0x21043c7c2df197d 0x86410780ae904b 0x8643d382b88433 0xc8c280874f02d6)) (q (w 0x3b2c1e588f9064a 0x111415084871a1e 0x20944e242198e6a 0x1b9c37d80650432) (w 0x33c06e80a512e2 0x1114387810f0762 0x109417883a5021a 0x44415980170882))) (q (q (w 0xe0a10cc17f00ee 0xbc6150831f0a36 0x24721c1c3ff0c15 0x200a1d2c83b05be) (w 0xe0c1d2880b07b6 0xeb41d183ab05e2 0x3ac41cb806506ba 0x12ec26184c70992)) (q (w 0x1dc15080170882 0x1bcc052842917fa 0x1b9c37d89710e6a 0x10ac06a811101ba) (w 0x3b9200bc17f0432 0xbc644c88b10646 0x21641c1c2df0e0d 0xe7a1d2c8251076)))) (q (q (q (w 0x137c26a8153078a 0x204c22984af1c6e 0x10941d2880b1006 0x146467c43a5819e) (w 0xe8c6648365072e 0xbc41d284fd0796 0x1e3400b84450e1e 0x37405289710f06)) (q (w 0x2ff4214842b01aa 0x44415084410432 0x5e2d7817f00ee 0x15a203bcb9306a9) (w 0x9ec222417f93f2 0x9ee10d8ab48433 0x1bba178c4bb1479 0x17ac2b443a3831a))) (q (q (w 0xf2e36a8bd4874b 0xf6e2d985910a89 0x582229c5c10411 0x1bbc104451b848a) (w 0x7e41218cab1452 0x26444d745af83ea 0x1c1e0388a1c8ddf 0x15a2387ccd90a89)) (q (w 0x16ba3d3c6b10b9a 0xd466c45af8322 0x82201ac5490a8a 0xaac46d4825845a) (w 0x157246dc2c70586 0x36f247cc5d30366 0xf3c30649018b46 0x17e4363491d8c26))))) (q (q (q (q (w 0x26465b88a64927f 0x3492383c7070b5d 0x1c5a4fcc5f30cc6 0xad429a471785ba) (w 0x207e190881e856b 0x15aa478c26111e1 0x94c3634a3d8b9a 0x84216425382c2)) (q (w 0x7d412181c295eb 0x121447941f583f2 0x14a42164b1f891a 0x2d2e11b8b229683) (w 0x13f24bac33312e9 0x101c6d24b519d0a 0x2dc6206851496ab 0x143a1ecc05507b1))) (q (q (w 0x4e40a64b7b89c2 0x28f61bb8a3c971b 0x2af25eec3fd0c21 0xa8408782bd15ea) (w 0x1ad42ac872a957b 0x612395c95b1296 0xc645554be59bb6 0x2fb625788c69557)) (q (w 0xdf6216837d057d 0xba460cc2131c8d 0x2676078899c9837 0x1bf61ac86fd06a5) (w 0x241260ec1791dc1 0xfbc4a94c21848a 0xcaa61ec5f707d6 0x30fe3608c3b9876)))) (q (q (q (w 0x19e435f83eb1515 0x2a2e0b28c6a8d7f 0xcaa622c91b0f89 0x34ac1b8432b8b76) (w 0x162c2a18545006e 0xde28e86570b66 0x179c669832b0c49 0x32ec3c6432b948e)) (q (w 0x1f62523c42b16a2 0x109400b881b006e 0x20742c2887696a3 0x315632b8c5498c7) (w 0x2d44635ca5f1035 0x16cc0d04b51802e 0x1c0e16f87028343 0x2d4642a880516a2))) (q (q (w 0x2242639cd33110d 0x15a264ac8270b0e 0x260c0f84ca98bea 0x33940c883a311ca) (w 0x1b5c6354cab8a3a 0xec2659cb51002e 0x252c523810f099a 0x130c22084250222)) (q (w 0x20ac16f86d910a2 0x35221d8c6cd10b6 0x201416f83b11956 0x15cc6598b510dae) (w 0x206a1d8c855002e 0x291e40284cd8e06 0x291c5a8c6d710ad 0xec400b857f0af6))))))))) (q (q (q (q (q (q (q (q (w 0x11fc32486f88763 0x195c2d988ed1442 0x5fe0bf856c8df3 0x2272523c8b300ed) (w 0x10b252ac98714aa 0x5c469852d8a5a 0xec608683b09957 0x32ce441857b1101)) (q (w 0x32a265ecb611725 0x32a633182091306 0x15a21d8c3b11075 0xe7c10489830bee) (w 0x3306320867b0cfa 0x2782664c5bb0411 0x4f423e49e1850e 0x336631e8639027b))) (q (q (w 0x1825b6c57916d9 0x128c350406182d2 0x90c3134ce38cf6 0x33ae0d18a3c99cb) (w 0x2fda464c3331191 0x8a40a54bf78b16 0x34761fb850099e7 0x114a695c6f311c1)) (q (w 0x12dc34c44538cfa 0x192465a4d338b7e 0x307415c4cb58d32 0x34e61d38adc9a6b) (w 0x114e34e84530d3d 0x8246a0c5c50d3d 0x352e13088e09a87 0x37a26b3c4af08a5)))) (q (q (q (w 0x5d415c4d6f8ba2 0x40e27181029aeb 0x3bea6c1c4571b95 0x1b2c119468b8d16) (w 0x30d632f8c348467 0xf6a4f8c6d313e1 0x195c69943db8cae 0x27d627689f49a67)) (q (w 0x2e626d2c57f1b69 0x1b441954b998cce 0x114e32b84528657 0x37da6b3c6571acd) (w 0xb641e14da989b6 0x30f62f98c3c8787 0x3302696c1b31a59 0xf347074cc18c92))) (q (q (w 0x23d632d88f49b6b 0x150460a80091765 0x19343508653087a 0xb0c32d84b5058e) (w 0x30d468a4c158202 0x345622d8da8986b 0x1bf26d4c0e51365 0x160412d46fd8db2)) (q (w 0x36e6079872484b7 0x2d926dec47f11f9 0x1b45ef4dc18666 0x37361ee85669b97) (w 0x1a7434f867d1991 0x19ec24d869c9bd3 0x381e32486a09bef 0x11fc1ad85dd0d41))))) (q (q (q (q (w 0x382610d860c8bbb 0x334a665cccb0bc1 0x1b2433c89a91b82 0x2c3e58788d89353) (w 0x17926e0c57d03a9 0x4e40ae4e0b92f6 0x38b60bc82bc9c1f 0x24fe2778335127d)) (q (w 0x254a71ec06d0251 0x35b44ad451b8a36 0x39463ec881a9c93 0x15cc21685dd0855) (w 0x15fc41145dd802e 0x130c10c4e638af6 0x20742c3887a8433 0x39d672880169ce3))) (q (q (w 0x1ad24c5c33d1315 0x130c4a58dc919d6 0x16cc32b8ccc99d7 0x37261da8370999b) (w 0x216a742c31f19d5 0x15cc37c8e878d92 0x36ba744ce75002e 0x2b5424380430626)) (q (w 0x11fc2a784c31296 0x14742a1835b0852 0x15cc73a85b30cae 0x345c7448851002e) (w 0xd6c6664313802e 0xc4c36a86f8999b 0xc4e00b85731cea 0x39d600b85731d09)))) (q (q (q (w 0xc4e00b831318d5 0x139c5d8895d1951 0x179c6118333195e 0x257633c86c919a6) (w 0xc4c00b857310b6 0x8242dd87e69d13 0x334c5d583331762 0x190c189885b0d92)) (q (w 0x15dc44647e79d12 0x15dc42a4bab910e 0x214c745c0171d13 0x237c43c4e8d8fce) (w 0x10a4658853691bf 0xadc1cb862f06ba 0x359435a8d770d62 0x35b4554823b18f6))) (q (q (w 0x44408780dd1976 0x153c18f895b1956 0x32c6742882e8a6f 0x32c429b8e8510ed) (w 0xc4c0e280170ae6 0x88229bc3b11d1a 0x99c34f822d0b76 0x43c06780dd1ada)) (q (w 0x7144ad8cab0222 0x1b54279854f0626 0x20ac1d88e8d0a6e 0x14de4298e8b10a6) (w 0x1e5c345c68b182d 0xa8405284290572 0x39226bbc54f085a 0x11fc5a78111045a)))))) (q (q (q (q (q (w 0x10b406a80dd0852 0x147c0e283b11aee 0x2fdc0b983a30a9e 0x195c2d9854306b6) (w 0x5c2b983130a3a 0x35dc65888389aef 0xc4c28e83b112ba 0x344c00b85730a6e)) (q (w 0x1b2446c495d8a6e 0x343a6bbc87f1963 0x327c4468895014a 0x14dc216842908fe) (w 0x3746954e8b92ba 0x4445de82b901aa 0x32c444682a111a6 0x3a2c1ad8a2b02e6))) (q (q (w 0x14dc2d986570626 0x195c6bb83b112ba 0x20e26bbc5370b66 0x16cc32b8d771962) (w 0x195c2ee4cb18a6e 0x8ec6b645dd8b66 0xc7c4ad86b50aa6 0x5c261894b0086)) (q (w 0x154e1d88313038a 0x4440d98d2b1061 0x21e418f895b0542 0x177406a80dd0aa6) (w 0x14dc28f8313038a 0x20ac1d88cb112ba 0x12ac119839e8aa7 0x44441845dd8936)))) (q (q (q (w 0x1be24aec31f0542 0x1b5429b80170ae6 0x196c46d45378aa6 0x1b2433c8dbc8aa7) (w 0x20342bb880e8df3 0x13f425d871691b7 0xa042f7862b07e6 0x43446d82dd0aa6)) (q (w 0x237c37c842b019e 0x15cc3f38bab0d92 0x1be629b8313002e 0x1be44288e750761) (w 0x43472088da8df3 0x5c21284410df2 0x333237cc5370626 0x6441ed8a2b0c92))) (q (q (w 0x1be629b83130df2 0xd3632d834d0411 0x18aa38bce8910a5 0x17ac6568d8516aa) (w 0xd343f3c2070502 0x15cc2208a9d1a02 0x14dc16e86f90daa 0xd3600b83131d6e)) (q (w 0x33c2a982030fcd 0x3adc16e8717069a 0xc4c00b85730882 0xd3637c86d50a6e) (w 0xf6c2a9c6491441 0x1be436a834d0322 0x32ca1a6c3130a6e 0x18ec34e43db94ce))))) (q (q (q (q (w 0x44455e45378c92 0x352400b46f99956 0x20ca46fc34d0fcf 0x2152515c8350af6) (w 0x15ec43d4a678af6 0x5cc4694a9d90f2 0x10b41ad83130ffe 0x20ac3ffc8df0cae)) (q (w 0x7f41808d8c957b 0x1eec1c98af296ab 0x1e5c60b8b5515e7 0xa8408880a50f06) (w 0x1a1c06a80dd1d0a 0xc4c0e280170ae6 0x153c1d888df0a3e 0x2af64158851157a))) (q (q (w 0x15243dd8517182d 0xd6c5f481730726 0x2384214895d0572 0x15cc44a8bbd1a1e) (w 0x147c1508b55002e 0x1be406a80dd0de6 0xc7c261872a912b 0x22543cb8c1715e6)) (q (w 0x2d5437587830e86 0x1be406a80dd014a 0x2a7415081110a3e 0x5c3438abd1456) (w 0xd3418981c50762 0x215a37cc8df0cae 0x8f4724472b94ce 0x714088826710b6)))) (q (q (q (w 0xe8c2a786f909e6 0x237c28e85730626 0x37406a80cf0762 0x195c5f680170ffe) (w 0x8f641588df0df2 0x1caa1d8c57b10ad 0x8f61a68017047a 0x3adc2b782dd0e0d)) (q (w 0x237c18980170ae6 0x107448c423d847a 0xafc0c087de8627 0x19ec34e434d9d6a) (w 0x1c1e33d86988df3 0x1f7e24f84b1073d 0x24123ffc4b50d3d 0x230244ac3550506))) (q (q (w 0xa141aa48df8cb2 0x8f442642859bd2 0x246612c8b2a920b 0x257636a86c910fd) (w 0xc6c1a28d4b068d 0x299e25a88de9457 0x231c42d4a9d90fe 0x54a55ec4a70cb2)) (q (w 0x582579c07d01fe 0xf7c05d4bed8132 0x152a655c09902c2 0x32b632c85bf06ce) (w 0x30861a98c2106b1 0x2144124cb18db2 0x53c0a988e1026e 0x21600780ff0de6))))))) (q (q (q (q (q (q (w 0x26b2659c26d0635 0xd32666c51d0326 0x32cc1a4434d91c2 0x131c54f4cb3868a) (w 0x14d600a8534953f 0x28ac65981fb11c1 0x32ce0348ee69457 0x326a5c2a30575)) (q (w 0x3b44d94d7781da 0x954414815e9367 0x3a12414c3e107be 0x361635286e30b1e) (w 0x1e9a6decc7f073d 0x1e9e32086490cd2 0x15b42b483e7073d 0x19ec21e898306ce))) (q (q (w 0x1964320864b0cfa 0xe7a720c58d0a3a 0x34cc1cf4e4986ce 0x39d6487839e9a67) (w 0x33c2745c1670689 0x106c4c94e8d86e6 0x33124c9c4b50cf6 0xcb444a4cc582ea)) (q (w 0x2bb40418e8c9d23 0x12d432c815315e6 0x231e25a88c695db 0x9fc04b833504a9) (w 0x3a3646185f50376 0x2da74ac6c914cd 0x2de1b980310056 0x3a66373871101c1)))) (q (q (q (w 0x3a6e74c801d0571 0x1ad40d18a3d1295 0x3a7e18f84c31262 0x3a9619281a512a1) (w 0x3a32463c659118d 0xfcc4f64e8d896a 0x1a6634c85150b36 0x32754c0f51d6d)) (q (w 0x32758c0e901f2 0x10745e981290056 0xb82759c45d149e 0x14ec21f812b0db2) (w 0x3acc0358a230b32 0x19145e984a70252 0x3aa422e8a4f0c9e 0x43c60e443f9d6e))) (q (q (w 0xffa29dc11111a6 0x277c08781ab0de6 0x14ec19182eb00ba 0xa844698d0d02f2) (w 0x3aa616f8ce6949f 0x3ba221fc43f10a1 0x129c28a8cf70f6e 0x10fc759c6d508ba)) (q (w 0x275c5384eb59d6e 0x33c53949d782f6 0x196462287d314e7 0x1f4c4e882be9d73) (w 0x1d543cf47d382f6 0x2c2c11281a08f3f 0x2ec403587a703e6 0x232c09541a18b1e))))) (q (q (q (q (w 0x4dc00681a105c2 0x53c4d98153010a 0x3d419c823d096a 0x44418f810f1d6e) (w 0x1f92042c95b0346 0x44404282a11d36 0x3adc08a823d021e 0x19f42dd8a46810b)) (q (w 0x196425a869d0d3e 0x2143e688410343 0x21621f8eb510fe 0x2144178eb31d6d) (w 0x14140b04085887e 0x14160428904887f 0xe7a3d3c65717ed 0x12d468d47cd99ee))) (q (q (w 0xa84538490581ea 0x22ee04b88ba93a3 0x582523ca730f91 0x25c655815908f6) (w 0xe7c1998c3888f7 0x3ec1664a7396ca 0x19ec7244b6585b6 0xe7a509cbd51426)) (q (w 0xd6c3e44bd5893e 0x192c2cd843d1957 0x3aee34e869f1d37 0x3afe32c8c45019e) (w 0x33c6038e9b0d39 0x3a6e2538659188a 0x216a760c4d31845 0xcc461c4ec3993e)))) (q (q (q (w 0x3b163ef8a129873 0xe8c5d885f10411 0x16442d986490cfa 0x10f4376814c8be3) (w 0x284e2f88a128ddb 0x36f25d8c5cd186d 0x196422e85151bee 0x117467b4c37894e)) (q (w 0x6fc1c485709b7b 0x191421e45f78bee 0x129c6de8c369bef 0x27e626e89f8986f) (w 0x2502763c0cf1a35 0xc8c3a94941835a 0x3b2e61a882e9d93 0x23433b849f14e5))) (q (q (w 0x22b433c883311ce 0x15dc4a0881a811b 0x19de0d08818893f 0x30ca4a0c1a11095) (w 0x277c0878e991d5a 0x29ce08884c31d4a 0x16146868a711282 0x1a1c75b81150cee)) (q (w 0x21e233bc2a1047a 0xacc24f86770a0a 0x684421467794ce 0x12d475d46778cee) (w 0x209c6398d0d019e 0x8ec3cf49418cb2 0x2c4c35a894b07a6 0x2504261831f12b6)))))) (q (q (q (q (q (w 0x17fc150849f1b2a 0x3afa24fc67714ce 0x127c40e8c63096a 0x30d4415449f90a6) (w 0x200224fc49f0cef 0x2d5c2f14801986a 0x27ca4a0c7d51572 0xe02631cb6d038e)) (q (w 0x156411d83d31996 0x1ad445082d71296 0xe06261831f0222 0x34d22acc4b51d85) (w 0xa84088810f0646 0x252e2d987fe9143 0xae40888b051839 0x2286150810f1142))) (q (q (w 0x318a24fc94b093d 0x3ada4a5ca3b0b9e 0x291c6224905920a 0x127c4824a478cb2) (w 0x2c166c785c6920b 0x237634e866911b9 0x1832622c10f1d31 0x398c58d82571762)) (q (w 0x1f7c35f86631042 0x30ec46c88b70b36 0x19644118819104e 0x28cc5f087fc9033) (w 0x170445988951122 0x196425a869f0b36 0x20645338c951096 0x1f0240cc905093e)))) (q (q (q (w 0x353c3fc48278cd2 0x28ce24f885691b3 0x161c4508a73149d 0x22543f74a4f8986) (w 0x19a435983170cb2 0x13fc4b6847f0d3a 0x206426186591466 0x277c539853a912b)) (q (w 0x1a1c63584c31142 0x20d229dc823047a 0x14ee08a853b16ca 0x1fe425a8e9108a5) (w 0x196429d881102ca 0x1a1c527881a88a7 0x20aa29dc115047a 0x391229dc53b16ca))) (q (q (w 0x14ec75b4823835a 0x2064482849f08a6 0x1dca229c83b112a 0x1dce25a853b8cb2) (w 0x12d432c84c311b9 0x10f2229c4530ee6 0x209c51d477381f6 0x165c65a481993c6)) (q (w 0x19642a78a3b0b36 0x275c32587c08b2f 0x21e23e0c6591d72 0x114c54e4827810a) (w 0x6a46b28d62906b 0xd520d4c5cf0a32 0x165c3588257062e 0x19a404288790b9e))))) (q (q (q (q (w 0x196434f869d0b82 0x1a9424f845310f6 0x192c5238877106a 0x30d4677859b105e) (w 0x207442084b50ffe 0x21624f84531ce2 0x1a942cd8a3b104d 0x21ec0428271106a)) (q (w 0x127c22982b3103a 0x12d461a869f105e 0x192c546408588a6 0x3d468c81531616) (w 0x2aaa229c4b50cb2 0x127e1a4834504da 0x13cc04286d71075 0x209e5c18aee903b))) (q (q (w 0x49a417c2db1b55 0x3464585483580ce 0x207640e8452912b 0x39aa44ac4b51129) (w 0xde445a48a1821e 0x207475b43798ba2 0x2376552800c903b 0x2dc0338a690879)) (q (w 0x25c041807d0176 0x3d446182871752 0x2de32c87fd096a 0x1044143c40b073d) (w 0x14040b487fd016e 0x106c09c86ec920b 0x12d432c89050736 0x17fc1c0439b81ea)))) (q (q (q (w 0x13cc04286c910b6 0x6bc41546ed903a 0x33c3e241af91d6 0x196435088950b36) (w 0x12d433c823d035e 0x21419c86e30b0a 0x206c40e86ed09e6 0x6be429810d100a)) (q (w 0x1786357823f0bc1 0x1bb622280431b5d 0x20ea40ec2db1829 0x2416279808516a2) (w 0x1a1c40e8a4f1055 0x206c4828115047a 0x13cc04286cd10b6 0x21240eceb71076))) (q (q (w 0x216a3b0c4f30ec2 0x20743b089058702 0x275e261885a8ec3 0x277e1cf88e717d9) (w 0x119418b8b0b0b7e 0x1fbc1388495068e 0x14046b583f51036 0x6bc11e868709fe)) (q (w 0x17fc371867919aa 0x1d8427980850672 0x230a232c81d0cb2 0x1fbc25a80f5146a) (w 0x335423284bb092b 0x1d842ff86e30cf2 0xce427980850cb2 0x582232ceb7103a)))))))) (q (q (q (q (q (q (w 0xcd435085bf11ce 0x5a43f788c3012e 0xce42ff86e30cf2 0x21407a865909e6) (w 0x2074232876109e6 0x20120d7c4b5035e 0x6bc402476182ce 0x6be40e846502ce)) (q (w 0x216c2ff83811039 0x31ac27980850d92 0x1b5c3814085835e 0x114c232c085035f) (w 0x13fc23f853a88a7 0xfcc05b453b9d0e 0x299c42581690736 0x2de743853b08a6))) (q (q (w 0xe6e07a8cf51185 0x114c05b83811075 0x1b2446f40b78bfe 0x1c0e74a885a8a77) (w 0x1fba40ecc151055 0x215c1fe839b8736 0xfcc05b808513c7 0x28ce27f847f0a02)) (q (w 0x5a407a8aed0fdd 0x28cc05b84531076 0x114e36b8c68816f 0x28ce2c885b31076) (w 0x28cc2ff8c9f1209 0x11fc4f18905810a 0x21428084ff07e6 0x15661c0855893c7)))) (q (q (q (w 0x2dc2ff84651076 0x26cc63b824e9467 0x3d46738153029e 0x6e4659424f85be) (w 0xf7403e8da9001a 0x25c13f89bf016a 0xe6c3f780731186 0x93c41d816901ea)) (q (w 0x13cc4f18a33096a 0x186a05bc0b7010a 0x1634127c073052a 0xe6e16e8c1485bf) (w 0x1536042854d1075 0x19d43ea810f0dd5 0x14c40c085190222 0x2bbc1d483af104e))) (q (q (w 0x2bbc1d7860b10a6 0x8f4343853b10ae 0x2dc25e84c10986 0x186e281847f0a9a) (w 0xe7c46180990eb5 0xe8407a89930fde 0x322442b8aef19aa 0x1a1c281847f0c36)) (q (w 0x130425d8659047a 0x153433c80b7097a 0x1e44470849e8c37 0x3a5442b83f9042a) (w 0x2dc25e84c10c36 0x5a424a449f8a9a 0x153405b84bb093e 0x2141cd882a892b))))) (q (q (q (q (w 0x2dc261885b092a 0x35c06886f6816f 0x43405b8804892b 0x68636b81a0816f) (w 0x127e4d881810a69 0x158225ece9510ad 0x5429c44c186ee 0x119440245358026)) (q (w 0x6bc75b44659076 0x14e642b81af810a 0x352416f896d0fdd 0x14e439580b7010a) (w 0x275c0d78eb7016e 0x1c5a0d7c83b17f6 0xb7e05b8c890a9e 0x2dc29ccc890e2d))) (q (q (w 0x95c67d862a8a9b 0x308c18b84bb068e 0x1b242a685e719a6 0x19e40d780b70ae6) (w 0x186e39580b68a9b 0x19d605b89e31a91 0x150a3adcd49016d 0x882413c3b9076a)) (q (w 0x19e457880f5096a 0x12ec3ad851d0746 0x2dc2b980850cea 0x153675b854d0c36) (w 0x15ec2a783811755 0xfcc23f89048ceb 0x19d44eb850109fe 0x2dc1d880b7035e)))) (q (q (q (w 0x216a33ac54d0763 0x2dc2b982a11d3e 0x153405b8717120b 0xe0444649bf835e) (w 0x12d47208b0a8703 0x14741d188d3019e 0x5cc04280b70ae6 0x26fc2d9838117ee)) (q (w 0x19d42a681af0cb2 0x3a1441949bf8bfe 0x2dc2b989bf1072 0x19d633a854d035e) (w 0x186c2a68905035d 0xec22a6c82b0cea 0x1b2404642df85be 0xe02046c2b31352))) (q (q (w 0x3a1442d43818bfe 0x2341c080b70ae6 0x2360d782df0a9a 0xb742b78a1d0b5d) (w 0x33340868573100a 0x15cc042875b0c36 0x2362a6808d016e 0x16cc41d86d70ffd)) (q (w 0xb7e0868464835f 0x2dc38b85ff0ab1 0x3a7c381438185be 0x2dc2b9882b0542) (w 0x36121d8c38105be 0x30d440a833909e6 0xe041d8839b1352 0x23404282df02ce)))))) (q (q (q (q (q (w 0x1d6a1c0c61b05bf 0x93c045439b85be 0x39040a98b0b0b7e 0xe8c41d84b501ea) (w 0xe6c28e8ccd1d6e 0x2dc2b980850702 0xe0674687ee849f 0x39041c086e30d39)) (q (w 0x14741d184b501ea 0x15cc27986591a92 0x93c39581690672 0x21405b82df011a) (w 0x35ac57740859d6e 0x1604421408d89fe 0x3a6c42940b7908e 0x2142127c6d51036))) (q (q (w 0x1b5461a42df810a 0x93c415438185be 0x129c64e82df1a2e 0xb7c36a8c3505be) (w 0xe7c2cd8706849f 0x14541f98c7f0c16 0x20142e78dbd08ba 0x31ac32c885b10ae)) (q (w 0x20ec0868bfb094e 0x24a416f824f10aa 0x6a442d439b85be 0x1f0446f83790602) (w 0x20ac429895702f6 0x31ac40d84a710ae 0x30d41cd82df049e 0xde633c86988353)))) (q (q (q (w 0x3594264820b1a71 0x20642cb8a3b1906 0x11741bc885b0b9e 0x206c42b880504e2) (w 0x129c63586590d0e 0xb7c127810d0a3e 0x6a661a81a90736 0x15746b28e0d0f09)) (q (w 0x252c2d0859f0aea 0x214c42d85190b9e 0x93c635881b10ae 0xb7c0d486cb0736) (w 0xd2405381da86f3 0x1e6c10d82170802 0xe9c6da875115ba 0x9c46b28a3b1906))) (q (q (w 0x206c42b885b0b9e 0x6a436583790a3e 0x93c63580850d0e 0x29e42a839b05be) (w 0x30da0d4c41b1329 0x201416f883b0db2 0xc7c42d424f821a 0x15d4221892686f3)) (q (w 0x231c1bc885b10ae 0xde616f824f1d66 0xe6e31784430ab5 0x173c18f86b10d6a) (w 0x3acc4638883110e 0x201412782df06f2 0x4ac074800c86f3 0x83451d40e99416))))) (q (q (q (w 0xf6c75988da8763 0xb7a1bcc2df06f2 0x4341bc43db957a 0x129c50983ca86f3) (w 0x29c1c1883a8797 0xf2a1c1c2df100a 0xe6c49343cb8daa 0xc7c42b85cf114a)) (q (w 0xb7c1e5838307b6 0x21421c1c0a706f2 0x2141c1872b0796 0x3b12053c0a706f2) (w 0x43405343799916 0xe0e1518b54814f 0x21521cdc1011055 0x192c54840a7814e))) (q (q (w 0xb9c60a43cb912a 0x21475a43db8672 0x110e16f8085814e 0x129c1e543818702) (w 0x4041c0844305be 0x30474c43818886 0x1a842a082ca8797 0x2f4c325865308cb)) (w 0x196422e80fb1172 0x93c04283db094e 0x42c2df0702 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(11,6980034645),(13,8412530502476195242009),(17,117110136283270),(22,14765211781),(25,1098979476296319109),(26,73753035317191154599231637),(27,9445872508951670333652),(28,7231862348606625349765),(44,1148557009576927452),(46,69826370846779),(47,3837138962656239230993),(48,653661659592031801468912713732),(59,1153054008711561402),(60,27491079413798),(61,26642931716),(66,139102516478039),(70,37480279499791652702765088),(71,4169432591649823129647),(74,981896878684758151),(82,1842020082055028757),(83,139103657697367),(85,1085469776657350801),(86,106115288473640),(88,1153061708447334572),(91,1080989267780247616),(97,1148553161084747969),(98,18925436955),(101,12081062043),(113,468396903785209861),(116,972894629849669766),(129,140202431144134),(131,224855966556164),(142,69827176046639),(158,9224371956933029675195),(159,1126004372998078611),(183,51132995575828),(190,1085493417432424617),(191,628947897750361596845895303334),(208,139104395894977),(211,1148541611380252736),(212,140202498285781),(215,1139543212245557312),(228,76473782561666368001491150),(230,980482665629869768148489871384),(232,1148550411634647206),(250,70126183868677649702387846),(256,72846230123373860933148820),(258,9003038031501988372648),(266,62126769430560),(268,4685909891720541315093),(270,138544975421525),(272,120957957406868),(281,9408979023553701355727),(284,3355828239),(286,16979255381),(293,113260906021007),(294,74357498236005667501834374),(297,77078245480486929828659390),(301,55617266090229096805867612),(307,16980353120),(308,3689763195391356551244),(309,2271852729299684337512623165022254),(317,4021678471983831351342),(322,77380587606848379209392318),(323,1085487370991141009),(327,106115355779217),(333,1153054008711561361),(334,8855513613009849483408),(344,1062946280693858449),(346,31435797993673398306627605),(353,101167217803412),(358,9445872482560236757140),(360,68726724984883),(367,139103255044183),(373,4094124070),(375,108312969494662),(376,9408965512751395758175),(381,968391031027835033),(382,9076897086833086128283),(383,562985691710398496),(393,117109934948499),(394,120960037789844),(397,1819524072808636460),(405,9408979020804318355649),(407,108313439240333),(415,6577152038),(422,122105234316143551899140102),(427,1153061705292906672),(431,46734411726853),(433,33853944789827131569438764),(444,42540427911505465924770331834147274921),(446,30226281707103376034119686),(448,139103523479639),(449,30225543832836829366861830),(459,224306412503116),(461,14295408692),(465,9335097462319832473769),(466,74357830281905344559308966),(472,4685981960860659458085),(481,106115020169364),(485,378315564247990276),(490,1148557008570163420),(492,101165337583625),(511,122106193763040056371306546),(519,123709689569425),(539,990910679573102740),(543,1157548813856522382),(545,139102516576343),(550,122060287959238),(553,76473450484245892672528553),(560,77379554490089514397761688),(562,5132068673496439903574474834198676),(565,6913040391),(566,562985691710447648),(567,57181517660167),(568,57177826205703),(573,628941247698933843128195621000),(585,495453140528185385),(586,1842001386330562566),(591,31435797993665150559920133),(606,140204712829040),(608,896276805966422054),(614,140750441619496),(632,9371954913422083604622),(642,9372085527155850346583),(645,77380144799411771899838671),(653,1144036364029141134),(662,472933491915661332),(666,486445941138726917),(667,140754468757724),(668,1148557009375510633),(669,1148557009375428821),(671,604185167070210948325298184340),(675,1062977070777794724),(681,1153060609002873059),(693,1071984270166769830),(714,128108541542441),(750,9408979023553701355741),(751,9003002018100078477460),(752,906210496653181138927253831743),(760,77380587638373577205080233),(763,9076838540037728886919),(765,563000534513369133),(766,5152341178370962201361577613508743),(775,9408979015306290380975),(779,1040457421158785193),(827,140754468642868),(834,5152356035465265054677792481231003),(836,792729751416569992),(837,15053110671582354186293),(847,140754468831452),(849,382838957635182617),(851,8389410875),(859,869294244891926676),(863,9445881522749001294014),(865,1153061708313116862),(866,69825296998447),(883,213856219611140),(884,14899724435),(885,216055242866692),(886,3763559178885583716428),(887,37783101313563761207640132),(888,213858904293420),(889,222652312633348),(890,3318039),(891,224851335888900),(892,1153060609204125915),(894,1139534413736378537),(895,3252489),(896,3350793),(898,31435871794158843363450912),(900,68725651152941),(901,9445881516150925017278),(902,9003096605238333579460),(903,604184865318429938479120285828),(905,3252501),(906,631425591586592153365460287678),(907,15436906601),(908,3350805),(910,3252503),(911,25994192743172843956649988),(912,140754468831411),(913,3350807),(914,135802035544212),(915,563005484933021741),(917,16108011625),(918,3318043),(919,3350811),(920,1842018978516606982),(923,14315123785353289572356),(924,563009333223759925),(925,3350817),(927,3252517),(928,106115624271921),(930,3252519),(931,572024230469156911),(932,3350823),(933,216057927548972),(934,213861052039244),(935,217707194990636),(936,216060075294796),(937,222105241501740),(938,224854020571180),(939,1436703261813415940),(940,1157494381789184064),(942,67623992074276),(944,83569393803297),(946,9445881521099398504638),(950,3350845),(953,73752592523266994365440153),(955,7423676388582859890083266424193084),(957,3219781),(958,3252549),(959,10773389486384832880644),(960,1824012829767278596),(964,3252551),(965,3318087),(967,67707742059752016688914580),(968,222657145061452),(969,217709342736460),(970,218259904036963),(971,224307217989731),(972,216060880781411),(975,33854018585804027250196524),(976,3318097),(977,9445818456959444811983),(979,9335137998565105508516),(980,3763586205431351590988),(981,3318109),(983,222652782395396),(986,3318111),(987,9445872508950864920789),(989,15053110685878018850874),(990,222108194734179),(991,572024229395554336),(993,3252585),(994,3984965149811403989012),(996,3984965149812410720297),(997,132506252222648),(998,9445746396616359346380),(1001,544758907138607916221928480809),(1004,15301681193),(1007,139103053717710),(1008,18135842856281025699545094),(1009,77380144857964065217847501),(1010,4026966036),(1011,131956696866901),(1013,9335137992517187502287),(1023,140754468831445),(1024,9445872493553204494360),(1035,1157557610485874752),(1038,139102516609076),(1039,572024227247915055),(1041,4685981958661636603945),(1042,12483657775),(1043,9003056068993060839629),(1044,63174011882691587900489870),(1046,139104663273524),(1047,972894630453878937),(1048,2028401911310838193864330094723078),(1050,828746454008995975),(1098,9335178533160573640852),(1099,101167217877125),(1100,69827377741886),(1101,95118830026900),(1102,46733271146521),(1103,9408812373322977894598),(1104,27448238084),(1105,1071984270166614182),(1107,1153061708313116883),(1108,508942496181723153),(1109,15101321420),(1110,9445881522748665798861),(1111,1148539965267435730),(1112,69827377725500),(1113,12953575596),(1114,495453140528439366),(1115,1148557009576755393),(1116,8302025742199402438809),(1117,77077913186856835860447377),(1118,192970331111500),(1119,14967038078),(1120,1153061709319930076),(1121,120957957210257),(1122,9408852909568586088641),(1123,140204712927445),(1124,17114325164),(1125,119307280056404),(1126,508967237945262128),(1127,119307280056406),(1128,69827377872990),(1129,3557064724),(1130,833265441161150488),(1131,69827377872958),(1132,1080943082923106385),(1134,999903580679970948),(1136,1819489987679658030),(1137,387322763301404676),(1138,106115355779241),(1139,17114587340),(1140,117108257234996),(1141,84122639433780),(1142,1153060609002873052),(1143,9798991877),(1144,4685981960860726730799),(1145,3320765255823988736044),(1146,139100570427539),(1147,1098995419416273043),(1148,508963939410526255),(1149,69825901010991),(1150,1153060609606779061),(1151,990910129817165977),(1152,37783101318059662709833774),(1153,15301746793),(1155,140202229817554),(1156,105015844151461),(1157,140754468700371),(1158,1153060609002799309),(1159,140754468872397),(1160,1080989265095893016),(1161,69823350833184),(1162,9408852893623049724052),(1163,1148557009375387838),(1164,571992889958408224),(1165,140754468700269),(1166,508966138500735024),(1167,123709555400902),(1168,69825498669118),(1169,9335052421375286984858),(1170,77380587521269540660576461),(1171,572019281996005438),(1173,14899961998),(1174,1841994790200295428),(1175,127007486173270),(1176,69823350849574),(1177,84122639843460),(1178,10268876934),(1179,74357940935341591244529842),(1180,201766424133708),(1181,33854018585810625662386222),(1182,9445881522749001547998),(1183,1148555360443424943),(1184,118479379406200023820910633),(1185,623995533130310267332200071364),(1186,4026966052),(1187,36876001084429078507143212),(1188,37783101313563761207377956),(1190,16980336855),(1191,9335097462319832735908),(1192,4161183782),(1193,1144036364029116558),(1194,3837377660034230853670),(1196,69827377856604),(1197,69823350874150),(1198,1157564208629399648),(1199,9445818464106941382829),(1200,77078319244940828349309135),(1201,101716705206406),(1202,140204578291884),(1203,562985691106377760),(1204,563017031214440493),(1205,38388007008284184792236081),(1206,508960090515308561),(1207,130300517498972),(1208,218254266122244),(1209,140750441799847),(1210,17114579131),(1211,131956697178221),(1212,563000535318700052),(1213,201764276387884),(1214,8892402627796626964589),(1215,563017029805252677),(1216,81919790981188),(1217,1040433780048076967),(1218,58337459770249213264109617),(1219,46732801245209),(1220,125350030385157),(1221,4538191810746502094868),(1222,4612100396326712680473),(1223,495453140528119846),(1224,9445881518900375175340),(1225,139103120875733),(1227,73753035317191154129543332),(1228,382835108740366361),(1229,79172421296209),(1230,120956547899525),(1231,549499084701319205),(1232,9408965512754617868478),(1233,1148553160883396798),(1234,13221199957),(1235,13826097307),(1237,4612172464368527114300),(1238,8560320698775009263749),(1239,563017031214735452),(1240,238708374114467845),(1241,14765695123),(1242,936845491127328910),(1243,68725651243059),(1244,8892267487367984693388),(1245,8449599696438547349637),(1246,1148553160883421371),(1248,1139529467276443801),(1249,14765744276),(1250,8264952076524132671509),(1251,1108007568621101269),(1252,563017031214342189),(1253,4649007398023202455628),(1254,292766963879641105),(1255,123708749963454),(1256,55529364168745),(1257,8302025743849005637831),(1258,9002984003701568995476),(1260,1135039062794535017),(1261,9445818464106941358256),(1262,1080989269122424916),(1263,1148537765438668945),(1264,1085481871150817416),(1266,120957890101393),(1267,77077544414117043620905126),(1268,74357239914028594649227462),(1269,1108004270018969747),(1270,4169450606598088564777),(1271,83572547723273),(1272,1148555360443572417),(1273,60480052568102),(1274,1148557009375387829),(1275,563000534983155748),(1276,1148557008704381135),(1277,38387490413869084560539692),(1278,4685981958661636407358),(1279,140753663172792),(1280,9445818456959444779215),(1281,1153045214162247888),(1282,9445818456959042117839),(1283,1153045214363582679),(1284,563017031214735420),(1285,118759605084293),(1286,101167217803417),(1287,140750441873553),(1288,1130537659238097044),(1290,121504558719036),(1291,137451705688242),(1292,1108009218291196117),(1293,101167217582213),(1295,15435898921),(1296,1153060609606951141),(1297,9076843046387410083975),(1298,37782953708079374922121269),(1299,572025879736934494),(1300,124806919266468),(1301,14905541230836763238432),(1302,1153060607929024717),(1303,140750441873471),(1304,131956697014313),(1307,77380144857964064949264560),(1308,1148541614534877394),(1309,572019282331623472),(1310,1044962118283944007),(1311,120957353230469),(1312,56631627399206),(1313,1139544861982818427),(1314,9408979023552426025150),(1316,6494006100305684603015),(1317,9076897086833086054523),(1318,131951059410985),(1320,1153045214430691423),(1321,9076870068535266418886),(1322,88255274563517779733061636),(1323,77380661402831873436532908),(1324,77380661294670157846200361),(1325,3689754181594427990020),(1326,37783101318059662709923844),(1327,16106987561),(1328,140203907358904),(1329,9261364533069014925476),(1330,9445881518899099713708),(1333,66498890031610683836121220),(1334,4169432557562009690129),(1335,140754602696888),(1336,454896551270432809),(1338,4612194980714980483113),(1339,9261305965378909757502),(1340,860283745827127432),(1341,1747442840008957956),(1342,8412706190696794882196),(1343,4612172464368527310884),(1344,508960090381459488),(1345,8188084243),(1346,15302434957),(1347,563000534983155732),(1348,1010193228048634083570570797104),(1349,436871705521192977),(1351,4575067281746565644332),(1352,1026941675615436981),(1353,26642423812),(1354,106115221553215),(1355,495453140528414761),(1356,596753900130835802982527934599),(1357,1837530776884428881),(1359,572007736318550042),(1360,1085481321462112396),(1361,12147925126),(1363,69826371133531),(1364,8523227183),(1365,222105711403052),(1366,4169459613798752714829),(1367,1130538760897487046),(1368,563003285440167968),(1369,119860458823823),(1370,2361457992901419450412),(1371,9335137965575863828625),(1372,60480052568105),(1373,140199880671404),(1375,3837206520499141812241),(1376,572025876515348512),(1377,990910129817288885),(1378,4132476041012858945552),(1379,572010485097603104),(1380,508942496047636512),(1381,968371786755506323),(1382,968373436022988947),(1383,14429888659),(1384,118761684983879),(1385,7933036799935214919816),(1386,53332421550148),(1387,563003285439782937),(1388,140750441808044),(1389,508960089911697440),(1390,37480722248671019093557292),(1391,1085494518219399313),(1392,563003286044188704),(1393,1842018978986401800),(1394,68725584339004),(1395,468430990793490473),(1396,4648867771589467684908),(1397,9445800442560935329997),(1400,1148555359436914863),(1401,120960574431365),(1402,46731727372293),(1403,1153061709319692478),(1404,1108007568621101235),(1405,9445881522747390746814),(1406,140204712845505),(1407,414377897445457925),(1408,4685972947613352853567),(1409,1026918033095172228),(1410,77380107959970117470134462),(1411,4575220423377497473100),(1412,572024229395554366),(1413,139105000063189),(1414,56631627399209),(1415,9445881522749270032589),(1416,1067415241476603984),(1417,69825297129531),(1418,68725181653069),(1419,74357203047562045128589464),(1420,4685981960860727042128),(1421,140754602696880),(1422,1819489987478298665),(1423,37782363340203724858834988),(1424,37783101295547713162223652),(1425,4648867771589669011500),(1426,118761685901510),(1427,292763115857453076),(1428,1004420927289540672),(1429,571992890025566240),(1430,68725651243067),(1431,9408965508355497582782),(1432,140202699604172),(1433,140203907358896),(1434,138003609223383),(1435,4685761259737088163884),(1436,9408947493957323702462),(1437,1108007568553976006),(1438,4575283472122811891761),(1439,9445872497403442266260),(1440,454917993894551572),(1441,314465183056012789434441646124),(1442,37480832969669508069965873),(1443,167679415926828),(1444,33852284393686771224117264),(1445,4648867771589668995111),(1446,9408974517205159870566),(1447,9335151509363248971948),(1449,9408947495606255362220),(1451,56631627472937),(1452,9408979023553701462238),(1453,1837515932202229766),(1454,73752887684684622807072900),(1455,9408979020803647135934),(1456,1153060609002873019),(1457,4686036002406786629717),(1459,47833386745877),(1460,382828510462550021),(1461,68725651284027),(1462,486445391383175204),(1463,3837386691975785865248),(1464,9445818456959310561485),(1465,1824027674583752780),(1466,1783495277937418316),(1467,1639378441399312433),(1468,1135029716073300092),(1469,1153061707440685272),(1470,77380661380308928101482672),(1471,486445941273698372),(1472,12913288357382778961998),(1473,468429892825489444),(1474,2515249074903823188992562502352900),(1475,70126220825214540153864254),(1476,14967038156),(1477,4612194982366664065072),(1478,120960977109132),(1479,563003284902903825),(1480,436895898266763281),(1481,132504104681649),(1482,9261364504478491115668),(1483,1108007568553951303),(1484,8560329703775375245478),(1485,68725986992196),(1486,68726725247067),(1487,562985690770808864),(1488,633902378359595187678180262094),(1489,633902378470248625024578281678),(1490,1040453574210543748),(1491,120960037585041),(1494,117110337872050),(1495,792713258406576263),(1497,130307430326404),(1498,1468220762757849127),(1499,1643868844672458756),(1500,33853944789819434383802372),(1501,277331515718272872864387997757),(1502,56629211316271),(1503,261234070107922436),(1504,468430992672694351),(1505,761188611106349190),(1506,292766964148019217),(1507,454914145603756037),(1508,42374132388109497791028127430919815206),(1509,563017030878896181),(1510,33853944789819433645621292),(1511,69823350931488),(1512,9335065917328413073556),(1514,1139532216055480524),(1515,10402971780),(1516,126457663250569),(1517,8892375604549394137252),(1518,4169459613798484017169),(1519,689131017068421252),(1520,4169450606599229276177),(1521,508960090381090833),(1522,30225285519868054475153412),(1523,495453140528439343),(1524,3689691126247949647876),(1525,936845491127328904),(1526,122059683774609),(1527,9335178535359664062637),(1528,959367887847833748),(1529,73753367372096930460377261),(1530,572025878663045180),(1531,9003096605238333579428),(1532,101165338599557),(1533,140204712829121),(1534,50583239565337),(1535,9003002018649968648388),(1536,869299194170900625),(1537,6087988553658181394524),(1538,9003024538847128756372),(1539,1153060608667295957),(1540,508966138433806372),(1541,563000535318634528),(1542,52232909922324),(1543,105015240073371),(1544,75566940623003906559590578),(1545,9003002018649834406021),(1547,8188084277),(1548,4575080794195117850661),(1549,4575080795294830805029),(1550,38385534833790349327089670),(1551,292763116058812448),(1552,9445872510600199282872),(1553,9445881521099398504670),(1554,6577168443),(1555,140202162692249),(1556,1085491219885859020),(1557,9445881514501254799550),(1558,9445881516150522241214),(1559,122059818131646),(1560,1040450275608510662),(1561,468400752277233669),(1564,1153061708514320577),(1565,1148557008569901247),(1566,131407143362752),(1567,633902378470293669817414828225),(1568,120960775823493),(1569,1108004270019068111),(1570,3210111784389709971460),(1571,9002984002601856114836),(1572,9408879927867479834831),(1573,436884902143926289),(1574,69827377741889),(1575,8302007727800557535380),(1576,999917878962151559),(1577,562996687028002841),(1578,9335137996365948010660),(1579,1139543212782297220),(1580,572025878663061569),(1581,508960090515251217),(1582,9076798001593970188423),(1583,139102651064473),(1584,106115221553324),(1586,122059683774599),(1587,572025879736934462),(1589,16107503721),(1590,9003002018649833898131),(1591,1013428677844263047),(1592,138554573168781),(1594,1139534415481462938),(1596,118757524668425),(1597,69823350931504),(1598,9408852908469007302810),(1600,1108007568822436055),(1602,562985691106394148),(1603,1085480221950484616),(1604,140204713058533),(1606,2597141),(1607,1148557009375387823),(1608,1062977070777794597),(1609,77380661380308926557970608),(1611,508960088569397265),(1612,135254628827351),(1613,1067415241073754160),(1615,1148557009375502556),(1616,1139534415213011140),(1617,1139548161054703709),(1618,126459138875433),(1619,1148550408278778001),(1620,77077581330138582339649705),(1621,7268503610982702424105),(1622,9335083949870810767524),(1623,9408911461862038323398),(1624,9335151503315935174840),(1625,891805646093164679),(1627,140202833617080),(1628,1139543212715376833),(1629,1842018980395655174),(1630,9445872508951535820977),(1631,8265105231902718238868),(1632,76473819401112418329657513),(1633,73752924623204367514050724),(1634,215419098215602639894023913476),(1635,563000534983090213),(1636,1139543212782207150),(1638,8560329707623531487365),(1639,9335065929424987136153),(1640,9002961468658854166676),(1641,1148557009375518910),(1642,626473226744648405331644784657),(1643,572024230469492801),(1644,1103503969262198971),(1645,1130538761300140230),(1646,77078097870495646521802942),(1647,572025879535558743),(1648,68725986992148),(1649,139104597410011),(1650,72846562344937562890952871),(1651,828755250437587079),(1652,131957302001805),(1653,8560329651540653170750),(1654,2292152472784079615701248995540996),(1655,140754468946133),(1656,9261364524271848161428),(1657,130303738986644),(1659,1153045214430691535),(1660,69825565777970),(1662,436884902009765913),(1663,121510263562405),(1664,1153060609002799277),(1665,125357547167876),(1666,990910679573217428),(1667,139104395829441),(1668,68726255427661),(1669,563012080190726176),(1670,55528894308372),(1671,1837521980522930254),(1672,68726725247027),(1673,139104396026081),(1674,1040455223410622617),(1675,15436415081),(1676,1080994217999433876),(1677,9445872508401713119380),(1678,436900846203306001),(1679,56631627259945),(1680,1837535725022380082),(1681,454892702778163205),(1682,9408979023553500029150),(1683,140754468692149),(1684,2990417),(1685,19647295310230786880356356),(1686,57181517258799),(1687,139103322218702),(1688,1148550411634647238),(1689,9445872513899338350798),(1691,68725584339012),(1693,309515236103133249538357248004),(1694,68727664713805),(1695,13503584176538181550119),(1696,1153060607593390253),(1697,9445872497405053059246),(1698,722988418703555085364703068164),(1699,14315123789751604518916),(1700,16107995241),(1701,32989308690452),(1702,959372835650085017),(1704,47832245641220),(1705,1139548161054703841),(1706,1148541614467727558),(1707,1153054010859307213),(1708,508963937866604583),(1709,2515298598550983041090666382344268),(1710,563017029805154349),(1711,10256777048638680662034),(1712,999917878961578119),(1715,1153060608197533870),(1716,38386900045993434027507756),(1717,53332622811168),(1718,30829305680793252013326340),(1719,34156250045217882449068076),(1720,885524789128048197636),(1721,1475820599486753849348),(1722,270245118056177705),(1723,117107988676740),(1724,16980353230),(1725,1819489987612450848),(1726,99517815898244),(1727,454892702778335252),(1728,9445746396616157954201),(1729,1139534415213011077),(1731,8191327264454321799303),(1732,3542193746401240399948),(1733,8191327264457878454404),(1734,247606143699950350403966746630),(1736,38388006877664403509452853),(1737,4686022496006420889679),(1738,454899300049502253),(1739,8560329705974398263431),(1740,234200376172134404),(1741,1783478785128718412),(1742,13503521126143398363185),(1743,1067476821644869837),(1744,9076870067985174806567),(1745,572025878663061566),(1746,56628070391816),(1747,118761551495321),(1748,14765203603),(1750,9076870068535266394247),(1752,9076838537839242788999),(1753,56629010014249),(1755,118759605084307),(1756,135802035544217),(1757,508960090381033489),(1759,28715419661567709145317420),(1760,4169428057811008667684),(1761,116561924366485),(1762,1787996129121304626),(1763,9371945897976021762183),(1764,116562259910788),(1765,84122438606985),(1766,74357719601440902302277839),(1767,10773132750418941878293),(1768,468429893160902701),(1769,1842007985816510510),(1770,4685941425713019625513),(1771,387337607111032836),(1772,436884902143983641),(1773,161082346160172),(1774,68726725238869),(1775,135802035544228),(1776,122604069830694),(1777,609136020532996765652872274068),(1778,4685941425714160476201),(1779,38085295888475773427105836),(1780,9445872510601608790190),(1781,4612122914324849532953),(1782,4612194981816908029993),(1783,69827377856572),(1784,572025879736934465),(1785,46733808017433),(1786,34156176249234388490338350),(1787,9113790571682171748500),(1788,126457663250575),(1789,2140061028622279057429),(1790,68723436593188),(1791,4161232934),(1792,572024229798355023),(1793,123709488275664),(1794,1824014480712024068),(1795,1139544861982875868),(1796,4169459613796068098093),(1797,38085258954455229361668140),(1798,69826370871355),(1799,14899962046),(1800,4686036006805369921598),(1801,563017030879060045),(1802,3542202755249762582604),(1803,17531121683047830522052612),(1804,508942496182009897),(1805,68726725271643),(1806,27203708975711765798461486),(1807,990910679573217413),(1808,508942496182009901),(1809,563012080190865453),(1810,13221142548),(1811,4612122903329531928601),(1812,4575224926977527496773),(1813,30829748429675369062522886),(1814,238718270792957957),(1815,4612235519711716900941),(1816,8412706195643724668980),(1817,14647183216718607884326),(1818,572019281995743291),(1819,139104060448961),(1820,1031445275444158597),(1821,1013428677709955220),(1822,972861642084851845),(1823,120959500714117),(1825,554003234286264358),(1826,4685981958661636603942),(1827,4575080794195117850668),(1828,1031444175731146949),(1829,8265105231902718238856),(1830,468430992672546863),(1831,631425591586592153364990525630),(1832,15302197353),(1833,292768064666509353),(1834,4169432579004164341805),(1835,9076798001593969614983),(1836,9335115478367811158180),(1837,12819161141),(1838,14647097629632178044934),(1839,508963938873499696),(1840,319784162456412164),(1842,1243022086067363844),(1843,1842000836507639812),(1844,468412297619251205),(1846,9408979023552627589310),(1847,30226540074123042901508100),(1849,52232909922372),(1850,1153060609002782926),(1851,468400752277372935),(1852,292768064666279957),(1853,53882311630898),(1854,572025878461669447),(1855,69827377684559),(1856,123710025187532),(1857,1567320846489067599),(1860,15435898981),(1861,436884902144081945),(1863,563017030409134125),(1865,891803995953307783),(1867,15101305038),(1870,76473561164703732423573598),(1872,68726725025851),(1873,549500184347164711),(1874,69822545518633),(1875,69827176546369),(1876,869287647083921543),(1877,12752216206),(1879,1139534413736427696),(1880,117108257235078),(1883,1245271),(1886,4575224925327924510740),(1888,77380661420846272550281435),(1891,9445872508401713119253),(1892,1819524072674279468),(1893,9445872499604612448308),(1895,46732801286149),(1897,140750441873580),(1898,572019281391763503),(1903,8523595835),(1905,76473561133181838197891236),(1907,891803995416363143),(1908,1085491219885859022),(1909,132506252427473),(1911,1783494178157273166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288c451824703e5 0xaac00689830412 0x185a123c647055a 0x3304123810108ca) (w 0x32b425383a3199a 0x163432c851d0322 0xe0416f80850886 0x2d1c13c4085814e)) (q (w 0x1d2c18082b8814f 0x6dc6b687430302 0x254408781111b2a 0x11d425c42478542) (w 0xb7e2448692849f 0x294a1c0c1691399 0x69470b43db8bd2 0x11962cd8bca8887))) (q (q (w 0x11d626f8c2f0a19 0x183226fc3ab0b59 0x2a4a28ac59d0b06 0x11c050454181ae) (w 0x11e0ae815907da 0x15a42b380510381 0x15363658ba28143 0x171a2acc49b0a1d)) (q (w 0x2534230456f8cae 0x27c2230c9930936 0x232c23045758cca 0x47a230c55909e6) (w 0xa941be4583807a 0xcde128833686fb 0x1ac2230c4d508c1 0xf9c31445979c86)))) (q (q (q (w 0x16be11e884e8b3f 0x34922e3c64f0ae1 0xf741cf461b8cca 0x12bc26d850e8ceb) (w 0x1b64381c45b0d33 0x156626885588e0f 0x1ad23adc641155d 0x6a23c2c4c50baa)) (q (w 0xe1465741a98942 0x28f4222479b8be6 0x2dac3a747c191a2 0x136473648199816) (w 0x19e437148398cca 0x742452c69f0d42 0x35d2028cd3100a2 0x120c1cb48db861a))) (q (q (w 0x97c1308ac491bf 0x19840808c04920b 0x191c329844a8203 0x131c2648d888897) (w 0x252e1fc8aac9253 0x5cc31884650a8d 0x119618482bf0576 0x255e11e808510bd)) (q (w 0x1d3a4c1c4e3073d 0x1d2a4c9c37f0f12 0xdfc3c3833f867e 0x2db410881d4932b) (w 0x11bc4ca49a982ee 0xc241a14995802e 0x1e9e2d987a6937f 0x132a4e6c45b0a25))))) (q (q (q (q (w 0x136430d48bd917a 0x145613885148c37 0x14bc21b847f0d29 0x16fc2a549d786b6) (w 0x27c61848bf493c7 0x16435085bf1a31 0x37438f4059896e 0x23ca38fc2a101aa)) (q (w 0xfbc66e4a1387a2 0xfbe0b0866507d2 0xc4250ec0d51cb9 0xf741c7476d8eda) (w 0x1b4c26c89cc871f 0x9de5a38276939b 0x156a519c32300b9 0x2e722aec55d176a))) (q (q (w 0x136450c4a358906 0x28f61db850e9433 0x2562523c4990a1d 0x12a40804a4f8b36) (w 0xc7c4b58c7a8203 0x31c40a9496b8cd6 0x247e22d891e94a7 0x1bca533c4ed08a9)) (q (w 0x26ba534c0d301b2 0x1e242ae4a738cd6 0x208a54ec793151b 0x24241ac48238afa) (w 0x2040a54aa586a6 0x2abe70d8444955b 0x1dca55ec45d1c75 0x175446847738cc2)))) (q (q (q (w 0x3ec5f84ac59cbe 0x11742548b7a81f7 0x39343824aed8d9e 0x26dc53847058a32) (w 0x29c62448892936f 0x196c5084aef847a 0xf6e1c283da9423 0x2d229fc53f0875)) (q (w 0x37025a8c0bd07c6 0x9c44df4b5584e2 0x2db63188a0896cb 0x224a5bdc2a11909) (w 0xf9472449c19382 0x10645d2845108e6 0x133c27e43e58cce 0x12cc250839e899f))) (q (q (w 0x199c1c289e8973b 0x2ea607a881493d3 0x157c45a823b1bcd 0x12945b8455f8a32) (w 0x86c1088348894b 0x2eae182844296e3 0x2d1e13c8319168d 0x140c27f83cd0805)) (q (w 0x2ed65c986dc9763 0x39225e9c4d11901 0xac0fa4bf189ca 0x2fd6250843883eb) (w 0xe24e0c3091381 0x3d455e4c0586da 0x11ec1218ee6957b 0x362a23dc09109e2)))))) (q (q (q (q (q (w 0x1b3c5be44f189b6 0x122458a8502982b 0x11fc4758438985f 0xd9c6274c35884a) (w 0x313e1c7844c986f 0x2a72631c0f10251 0x1d3a54ecadb16de 0x28542884a8d951a)) (q (w 0x31a61f48df8942b 0x168451d820d1811 0x12b41da85108b43 0x30e27680c29477) (w 0x1a1202fc27300bd 0x1994061427385fa 0xbf609b814a8187 0x1952342c2af0199))) (q (q (w 0x326064844f08f2 0x32421c83e50875 0x1474333865d0832 0xf6e33383da8193) (w 0x39241f2c5b50e19 0x2e00580c88873 0x32669880510719 0x227a21dc6d11845)) (q (w 0xc7c59b4479914e 0xf841ee8478913f 0x2cde36b8cbc88f3 0x1afe3328c3b0d7d) (w 0x30263668665187d 0x153235fc6cd0d7d 0xa9c179454d89b2 0x2a765638a9c9877)))) (q (q (q (w 0x33225acc66516b1 0x128c6f4869f19b2 0x2d62251c90f073e 0x582487c5ed09d2) (w 0xf6a607c15b181e 0x178435943db8b16 0x14742c68d968bc3 0x31c63328b52987f)) (q (w 0x2f3a618c38b1861 0x199c2274bcf82ce 0x31de07f8d7698e7 0x2e3263fca930f25) (w 0x1b141a34b8d8942 0x83c1a346c58636 0x322e04880b89907 0x177a5d0c67f1741))) (q (q (w 0x1c2a64ac65d06da 0x1b24456470b8da2 0x327618f8c4a915b 0x111e22384490d8d) (w 0xc7c224c5cf0b2d 0x14742c683a28b2f 0xc41df83708747 0x20ac0798804995b)) (q (w 0x310c5ec8450996b 0x25a431888da88a3 0x35c00988d297b3 0xca475549b19362) (w 0x92c0ac4cbd851e 0x1bc43e385aa8497 0x125c1c984908b57 0x197c0cb82ca8923))))) (q (q (q (q (w 0x2fce32f8bf2892f 0x66c1cf836b13c5 0xdac2a549e38cbe 0xb2a660c65f0336) (w 0x5c4274cc99546 0x330a66cc84d1997 0x213a661c65f032e 0x8f44044cf5810a)) (q (w 0x16bc4264cfb900e 0x197c0cb8ee29a33 0x34d672485429a4b 0x213269cc3bb0a21) (w 0x197469a4d4f802e 0xf5c233893a9a6b 0x1acc35882350c0a 0x19ac5e583af0686))) (q (q (w 0x23ca6b1c3091162 0xd1434a8231074e 0x35966058b6b0692 0xd3a13dc2e904f5) (w 0x33fc3d34d7585b6 0x24c267fc5b30e1a 0xebc49c4d778c62 0x19ac45886910eee)) (q (w 0xf5c335869308ce 0xb1a3bbc8d71132 0xb0c32f819b1afa 0x304632e8c109273) (w 0xf5250cc6651431 0x2aa44bd43d5895e 0x844348497b9b3a 0x23426bec30b0686)))) (q (q (q (w 0x30e26c2c899047e 0x16346664c398da2 0x23de33088f6999b 0x350a23cc4e908f1) (w 0x12bc6584d43896e 0xfbe27783ee9963 0x124a602c0ff1809 0x19e402c4d898afe)) (q (w 0x15e62bc89a880b3 0x378a142c6d70509 0xf8c41449a99886 0x9ae482826a87c7) (w 0x20a640980db106d 0x5c2b98e2508c9 0x27dc2cd8c9088cb 0xc241ad84270e72))) (q (q (w 0x32462cd870c920b 0x2b946ee8bbb0851 0x2825ddc393090a 0x28631385690486) (w 0x362e367867f1d81 0x10a26c7c30b1789 0x12146ee8bbb0a56 0x2d8c134452b802e)) (q (w 0xd861b0842c84d3 0x41e08581070e62 0x19244b282430ad1 0x3bac4af42438cc6) (w 0x1b3c2b985e71b16 0xac0e181f296c7 0x18b420683710012 0xa342db817d031a))))))) (q (q (q (q (q (q (w 0x80c5b18d170e2e 0x1b0a0bec6cf0ae6 0x5f427086cf1192 0x23220e1c017084a) (w 0x80e00b842502fa 0x8240a1849d18f9 0x70c2f6839f0bde 0x5f41018a570c8a)) (q (w 0x1b3c00b84e1084a 0x1b3c206851082fb 0x5f425684e102fa 0x294c067846482fb) (w 0xee428886d31076 0x185c4158859095a 0x5f46358d490e56 0x69a0e1c017047a))) (q (q (w 0x70c2a38173190a 0x20ac150810d100a 0x1cac11e88590c2e 0x5f42b98c6b1a92) (w 0x33c0a941a7802e 0xd6c65683bb085a 0x69e2708425034e 0x31f40a7863d0069)) (q (w 0x6341cf8139093a 0x32bc4ba85f31952 0x1474212844506ee 0x352439584e1034e) (w 0x5c0be857318d6 0xe7c027892a8387 0x197c165404f871a 0x34415829f01fa)))) (q (q (q (w 0x68c09a895105ae 0xfa41c4856902b6 0x23240c6804f0be6 0x198c28e89cf062e) (w 0x1cac0d381c30976 0x11042b98c6b1a92 0x3322027c01702fa 0xb5c415829f0cbe)) (q (w 0x269c0ae831712a2 0x15cc4ba8ca9031a 0x1cac6a4851d18d6 0x197c0c88cc88407) (w 0x31ac14f82a11056 0x17cc10143899a92 0x15b465781a3037a 0x69c0e184bb009e))) (q (q (w 0x3524395851d0cc6 0x5c2b9817d18d6 0x3bbc0988a9e809f 0x1ef43ca872d0f22) (w 0xe2416b86350646 0x153c28f81a3021e 0x21643958d490cd6 0x18d2098c017047a)) (q (w 0x131c1c4817d8f52 0x147c2b981310f82 0x34f4395854f1a92 0x8f442c8e7f0cd6) (w 0x6443874131802e 0x69e28e865f0c2e 0x69c41582a102f9 0x240de87c1098e))))) (q (q (q (q (w 0x19ac69e8e7f0262 0x216442d851f0a9e 0x10946358d490e56 0x4c600b8573047a) (w 0x1f0473f84c70f21 0x19ac69e86350f7a 0x70e2a780170ae6 0x70c101c23d10b1)) (q (w 0x216c15081bd0a3e 0x10940d3882b009e 0x69e00480170ae6 0x1e7c2b5822d1b8d) (w 0xc7c7538d7d0b9a 0x5f4153866b0a9e 0x39fc69e84bb098e 0x5c2b9866b0f82))) (q (q (w 0x4c42ff883b0a9e 0x20120e1c23d10b2 0x20ac08687cb05b6 0x70c1c4c04f0262) (w 0x1f04263817d0542 0x147c2a7804f0ae6 0x216473f866b1a7a 0xe220e1c017047a)) (q (w 0x34f401d8d3b01ba 0x8f442c8e7f0cd6 0x313425d895287d3 0x6fc08783e91076) (w 0x147c02781c3009a 0x74a026c23d10b2 0x8400a8b1d05a6 0xe2469d883b0f22)))) (q (q (q (w 0xa8415382a91036 0x10b4215848502fa 0x147c01d854f009a 0x216473f866b1a7a) (w 0xe5a026c23d034e 0x69e3ee85e1098e 0x136027804d10b5 0x339c0dfc2dd1055)) (q (w 0x394401d80cf1976 0x148454189708387 0x20140e1842d1312 0x214c3c98397020e) (w 0x34f43e08e7f098e 0x216442d81bd0cd6 0x8f401d804d1ca2 0x13602780170ae6))) (q (q (w 0x31e3c980c712e1 0x262429086350222 0x34f42958853085a 0x216473f85ff0cd6) (w 0x23ba083c23d002e 0x20146cc81c39b52 0x41c0888cbb0e62 0x14ac134839708fe)) (q (w 0x34f402681310bfe 0x13c42d8e7f0cd6 0x41e11e801710b2 0x10b43198c1701bd) (w 0x69c52d817d0e32 0x2eec3358e7f1a7a 0x13c09885ff10b6 0x14083851f0a9e)))))) (q (q (q (q (q (w 0x31a085c10b0002 0x9a40be847f0386 0x20143358e7f1a7a 0x42c086885b1776) (w 0x13c09885ff002e 0x41c28f804d0a9e 0xaea026c23d10b2 0x39fc15080a51b22)) (q (w 0x339c0fa800c814b 0x32d416e81910402 0x20146d480a51056 0x9a41cb847f021a) (w 0x19ac69e8e7f1776 0x1c5c42d8e8910b2 0x4c42ff804d1a2e 0x5c11e8573009e))) (q (q (w 0x37bc10b8944809b 0xa5c728404f861a 0x119c34940a59a92 0x8f443040c78cda) (w 0x42e1068532820f 0x20fa098c4af02a5 0x7520d3c83d009a 0x3dc35b407980f2)) (q (w 0x16cc5318a208387 0x301a0fac6570dae 0x101c36f42018daa 0x31b2134ccf70a1a) (w 0x372405042d381da 0x1474333819b0322 0x197c2c5870d17ee 0x136c51e8a028143)))) (q (q (q (w 0x4b402584f085bb 0xe2648f845b1416 0xfa611e808510c5 0x21ba222cc0d1179) (w 0xf4473e43e987d2 0x114c36b837888cb 0xa5c38b85730b66 0xd3a1bcc72b1a2e)) (q (w 0x182141c32f0506 0x8fc2b0406182ce 0x139c7074237846e 0x114e26a8a46865f) (w 0x13c628783b70a25 0x14860b182751225 0x165a299c5f512c9 0x165e2be856b835a))) (q (q (w 0x127609c849d08f9 0x1b02126c38d0499 0x2df21c6c67f09ce 0x126445c45e18da2) (w 0xddc22646178836 0x13bc23d470f9baa 0x1c6631c8b9488f7 0x3582396c63d19a1)) (q (w 0x1ea622d812d09b6 0x1ef622d84211471 0x68c0d681d11115 0x23be4d88d2a8f83) (w 0x35b43eb82711b39 0x11523ebc1091526 0x3c006838b0b8e 0x68c25d85cd0fae))))) (q (q (q (q (w 0xbac76f8e0d1612 0x4145478acf05da 0x222c333820f063e 0x21cc08488ef106e) (w 0x244c5548105179e 0xe7a3ebc10d02ce 0x1a7433d8a77125e 0x1b8c416850308fe)) (q (w 0x36742ff8adb1536 0x1d243a887dd0742 0x2c240d181b70e86 0x2a3c17682eb1c1a) (w 0x1a9419c84f30fae 0x23bc1078921021a 0x4144898aa90212 0x153c0b38bcf063e))) (q (q (w 0x2404245868e905b 0xc0c584897b11e6 0x20b441bc66b11ae 0xc7c4908aa90a9e) (w 0x2f3c0b38913041e 0x24845548836905b 0x1fda41bc20f063e 0xe7c13a83871966)) (q (w 0x1d443ee83a11b3a 0x3c3a18749001a 0x2c240d18d6d036e 0x253417682eb1c1a) (w 0x2b3c41b87d7151e 0x43443788331042 0x424477820f1242 0xc7c08289131552)))) (q (q (q (w 0x1d264168167179e 0x2dfa3a8c4b51585 0x9945cf47d78aee 0x8a41e285ca8fbb) (w 0x16a46e88dee8453 0x20862618d84878b 0x1842416c3310e15 0x29ea178c4fd05e2)) (q (w 0x13b435e474d8e9a 0x20de0b38ab09067 0x2a6a477c47f12b1 0x10da4bdc59d146a) (w 0xa4c05549cf86d2 0xa4e31c86bc8157 0x12e2505c63d089d 0x377251ec399073a))) (q (q (w 0x1f463e883970b5a 0x1a4a523cb711bdd 0x9ee335895904f6 0x26e253bc65d17ed) (w 0x33c46149b98102 0x2a7e511800c94f7 0x1b1a5b1c65717dd 0x1b922b2c4550aca)) (q (w 0x3c471e4b7d8cf2 0x2e5631f86a096ff 0x1a3a5cfcd650a05 0x2eee24584fd074e) (w 0x1f4203bc6d700ed 0xc743784bef8eaa 0x323c27684a2980f 0xd92251c6c9121e)))))))) (q (q (q (q (q (q (q (w 0x2a6c2148c0d003e 0x342c40c87550efa 0x85456d84ff0a06 0x19cc1918c3a98db) (w 0x31f661c80c89877 0x2402642c5b50c4d 0x15fc3874c8f897e 0xb840388c628e1f)) (q (w 0x2e82631cd15174a 0x84413b4ba1873a 0x1e213bc60b0c22 0x13745004079834a) (w 0x20ac16d8a609953 0x1e8e26e87a294c3 0x32be32c8cf119dd 0x156a659ccd310dd))) (q (q (w 0xea44bf4cc987a2 0x30a624c8c2892ff 0xc7c0d68d770d61 0x14d629a806099a3) (w 0xb0a673c11903ad 0x279a677c8b3032e 0x7c3a649e78716 0x14742c58bf28e9b)) (q (w 0x198c33f86c09a17 0x249636a89249a2f 0x4a4095807305c1 0x31160888c449ac3) (w 0x32083c085020d 0x4d4104839f08f6 0x5640b081370272 0x221a23dc0830102)))) (q (q (q (w 0x22cc464884318b2 0x2cc60d48b309acb 0x41e0838c591109 0x14c059c0b307e1) (w 0x5841c3824904a2 0x53c0068139073e 0x2e2404b807d1366 0x51c0ad43f18106)) (q (w 0x20c5c483f11aef 0x12c05943f1812e 0x14c1ee80ba8167 0x944059c2450166) (w 0x4e41cf81610492 0x35dc4d9814f001a 0x91604b807d0106 0x21da128c4a11385))) (q (q (w 0x2cc44558887020e 0x20c1f8886d048a 0x2324277815e848b 0x128609b815a87e3) (w 0x12845c4810710d9 0x12a443b83f1110e 0x9141048137029e 0x9441cf80990102)) (q (w 0x4d40ac41078106 0x2ec12a8049001a 0xf7c7558209051e 0xe7c04c807d07d6) (w 0x210c459808304a2 0x22cc0b08081020e 0xe7c04c81071086 0x41e041808104a2))))) (q (q (q (q (w 0x916048814502b1 0xf7e5c4810d10d9 0x20340a2808302b6 0x3b4006809101ea) (w 0xf7a083c07d020e 0x4d45ef43df8106 0x2e24455815908f6 0x1f41ef880d0106)) (q (w 0x11dc072868487e3 0x55c1cf8209001a 0x20404c80970122 0x1f41ef880d0106) (w 0x55c6b283f082af 0x21dc11e88850102 0x21b408388611156 0x584083c0831712))) (q (q (w 0x285a0abc0811166 0x8240068683055e 0x26404b8091073e 0x204459815707bf) (w 0xf7a0abc07d0106 0x58403e80830102 0x92405943df820e 0x2ce4648209066e)) (q (w 0x2324059820712a5 0x2cc495839e8167 0xf7c0ab81070106 0x4d40ad40b38102) (w 0x41c03e80b3001a 0x3340a4847c8167 0x3421182f905ea 0x2440aa839f0412)))) (q (q (q (w 0xf7c0598099012e 0x204041807d020e 0x10442dc83c68167 0x130c73f86ec820f) (w 0x55e3c5837e8293 0x338217ac4e31741 0x339c46942f981b6 0xc8c0828109183a)) (q (w 0x127219bc1ad12a2 0x34b412043c789aa 0xc9411c85db0366 0xfc64d88a9287bf) (w 0x6cc208caa90481 0x108e19282390bb6 0x26da23bc3051659 0xeac5dc447b88fe))) (q (q (w 0x27dc34a852f08fb 0x2a1c06e84290bf6 0x10da24ec2a10912 0x128623f868d1956) (w 0x199426ac4e31901 0x5741f681588b73 0x172e1e085ca87db 0x1bb643a804d10d1)) (q (w 0x21e07f808702a5 0x2e4a455c65d0bbd 0xd54495c14f026e 0x270e10b82be936f) (w 0x33824fbc30d1bde 0x34a42d642198432 0x70a201c3a70806 0x2a5444c45ad832a)))))) (q (q (q (q (q (w 0x255e4ab886a965b 0x226e44d8cf30a89 0xe7a351c3010d45 0x18c45e54b3186d6) (w 0x30762698d169743 0x2bcc655c9b30019 0x339e5b98a2a95e7 0x29fc3e280cf0941)) (q (w 0xc2c3aa417b82f6 0x1f165d082ba8943 0x115223dc47b0fa5 0x20aa3e9c38509d6) (w 0x16744a4401b8036 0x2e8675b884e9293 0x6a679cb9d1825 0x2c544794d299bd6))) (q (q (w 0x35de67088589acb 0x93c0a54d85847a 0xab407782ca849f 0x4a45bf8bde81df) (w 0x1bbe2ce86ee96ff 0x273a5aeccf316b9 0xc524e7c39f173a 0x8bc12343158966)) (q (w 0x33ce2768ba497bf 0xaf438fc0410e3d 0x3646150831f12b6 0x1c7e150871f05ad) (w 0x365e4ad81a31731 0x36ae18f831d1c15 0x394a615c5f31855 0xc345d54daf8612)))) (q (q (q (w 0x2fd25d5c0d501ba 0x275c4a4441b8836 0x36ba4a4c59d1356 0x2c1c28049d7863e) (w 0x25c19a815e960f 0x57c5568aba82bf 0x2ab633888bc82bf 0x2fd641e823d107d)) (q (w 0x36d62f984e91279 0x2a4a6dec5d51201 0x33341264dc196d2 0x38aa126c51d0012) (w 0x1f7c45b4ccd8602 0x38ac116817e9b8f 0x1f926e4c54f0346 0x37ec3f24de38612))) (q (q (w 0x21b26f3c2a111b6 0x109c34a4de989b6 0xb4a4d5c9ab0576 0x2db44d542d38952) (w 0x6b45aa49ab8b3a 0x2db618c8c0696ab 0x4f620f84e50279 0x15be34f856f0d39)) (q (w 0x285a603ce490869 0x25ba194c2ab0652 0x25be35e86290cd2 0x1ba619884ed0dd1) (w 0x4aa50bc13507d9 0x37e607a8deb88b2 0x2cca019c0331055 0x18e46784e0b9726))))) (q (q (q (q (w 0x235646a882a99e3 0x36c3198b411331 0x2d4025838e9683 0xe3e6348081136a) (w 0xe7a18dca470635 0x1f42ef8369171a 0x4044154a47973a 0x249620689248203)) (q (w 0x20aa4c8c4ed1321 0xe341cf40f381e6 0xab6156882a871b 0x298a5c6c48309fd) (w 0x197421c4a638c72 0x175c08e86108873 0x340636b8d009c1b 0x1d7216dc2db1055))) (q (q (w 0x2dc41a48bcb041a 0x355c1cf475d860e 0x364c5c18e1496e3 0x27742ce889912b2) (w 0x21940b9819710c2 0x12a41344e158cd6 0x20be417882a84d3 0x11e64e686d308f1)) (q (w 0x20aa0cac1951055 0xb1441541898312 0xb26164882a858b 0x20aa44bc8971055) (w 0xb2c41542c7858e 0xb0e161882a8597 0x20aa07ec0fd1055 0x39c41540eb81d6)))) (q (q (q (w 0x3de07b882a81cf 0x20aa32dc65b1055 0x197c41546618cc2 0xb6616c882a8cbf) (w 0x20aa0c7c18f1055 0xaac41542c18582 0x6460c8882a8557 0x20aa0cbc1971055)) (q (w 0xacc172419b8336 0xb8e15982e285cb 0x672170c2b305c1 0x23f4415419d8566) (w 0x32e15980ca91fb 0x20aa50dca1b1055 0x28a441542fb85f6 0x2b3e567882a9453))) (q (q (w 0x20aa102c2051055 0x29ac41542cd859a 0x27d64fa882a94d7 0x20aa561cac31055) (w 0x2cfc4154a919522 0x2eb65d6882a967f 0x20aa53eca7d1055 0x22e44154ad395a6)) (q (w 0x2b36566882a9173 0x20aa667cccf1055 0x329c41548ff91fe 0x349e693882a994f) (w 0x20aa6a6cd4d1055 0x377c41540238046 0x245648a882a9bbf 0x271212dc25b1055))))))) (q (q (q (q (q (q (w 0x2a8c41549c58566 0x2aee55d882a9547 0x20aa5e8cbd11055 0xf0c41547258e4a) (w 0x2836506882a8787 0x20aa6dccdb91055 0xacc28248f591ea 0x1ade35b882a8a0b)) (q (w 0x20aa07dc0fb1055 0x284441547738ee6 0x23de47b882a9423 0x20a26bacd751055) (w 0x330441548298566 0x330e661882a9983 0x20aa4f1c9e31055 0x125c4154bf397e6))) (q (q (w 0x24e649c882a892f 0x20aa692cd251055 0x28441546178c2e 0x1c6638c882a8143) (w 0x20aa3a8c7511055 0x70c415472d8e5a 0x318e1598c628387 0x3582677ccef1055)) (q (w 0x3bc41542b38566 0x16b62d6882a81df 0x20aa685cd0b1055 0xca4415415f82be) (w 0x20ae70a882a8653 0x13526b0c0150859 0xf5c45e44d588b6 0x385633586b11132)))) (q (q (q (w 0x385e06e8af5057d 0x151a71dcea5177d 0x38f62da862d076a 0x38ea716c0d71c59) (w 0x5e40ba89510646 0x39065198bbe9c77 0x386c174811d1c39 0x235c6f78d930c1a)) (q (w 0x38763358e2f11a2 0x1f3636c8a2d0f99 0x198c3638b7d0d85 0x1a041558654945b) (w 0xb0c23f8c028cab 0x1bba5bec59d14fa 0x377458f88f306ba 0x279455d435d8b3a))) (q (q (w 0x279615582ca8ddf 0x115c20c865d180d 0x301e22e812a9807 0x128259dc6651675) (w 0x376c3bf44a18606 0x26ea3bfc59d0b4a 0x167470e49bb81f2 0x42e108810a9bb7)) (q (w 0x199433f84e30d79 0x19346e182ca9ca3 0x23b451081f50776 0x32820fac65f0dae) (w 0x8061008d8318ae 0x318a510c41f078d 0xb2262bc45b09b6 0x372a631c6370c8e))))) (q (q (q (q (w 0x3286095812d01ca 0x2312501c3dd1405 0x231626c89cd076e 0xe0c41883071c55) (w 0x27360d6895a8707 0x37726c1c7bf11e5 0x27fa1c9c3931772 0x11fc52849ff8dae)) (q (w 0x1cde5b6873694a3 0x2ee606e871f128a 0x12244bc89051735 0x370e07982c6920b) (w 0x8fe11d823f12a1 0x39762c3825d0c22 0x4ba189c2ad0625 0xaa40894e6381e6))) (q (q (w 0x15fc57389310086 0x1d3c3cf871d035a 0x12a443e4e6b863e 0x9740474e6d8612) (w 0x39c60b287f2811f 0x39f62db81970a8d 0x366a321c6431671 0x2ce64b88501171e)) (q (w 0xe7a18dc31b0689 0x18dc5054d9b8872 0x30b63678c2c9417 0x2a820cac1950595) (w 0x360a550cca700fa 0x122c24182111582 0x2f2c0b3881f0692 0x84633583091162)))) (q (q (q (w 0x1ac240fc4bf1719 0xb6c0954b8d847e 0x360e2598ba69797 0xd0a73fc59b1631) (w 0x3a16136860d0436 0x3b52510c67f1441 0x3f40a94e878642 0x1f8c1cf4e8d80fa)) (q (w 0x162c2f38d8b0d9e 0x136c6208ba48fc7 0x83610689449883 0x150a748c3cd0fa1) (w 0x1c7a712c0db1c4a 0x320c1a2471f81b6 0x18bc3c3855c9907 0x3a5602e86b10e96))) (q (q (w 0x254274cc5db11ad 0x25420d8c3250362 0x17ec5dc4e9b8082 0x25e618489790542) (w 0x93e65683bb049d 0x2e6a1ddc9810595 0x12241848739144a 0x28962e78a9c9303)) (q (w 0xd8254ec67d0651 0x12ac4864bb981ba 0x1b642538cf6921b 0x3aae22b8cf49d3f) (w 0x1c1c68c4e9f9d3e 0x1a6a68cc8051d3e 0x23941f145f18be2 0x81c196897305ca)))))) (q (q (q (q (q (w 0x359c65885110b82 0x195c36c84af1c6e 0x16cc2f882e4840f 0xf8e32b86d913fe) (w 0x352405285e9146d 0x305a052c5730e2e 0x10ac2988e2908d2 0x81c2cd88531682)) (q (w 0x4541e484f31c6e 0x213406d85af09ae 0x81e3438d191d3e 0x15b445989631d5d) (w 0x147461f83a30dfa 0x1cac6358667125e 0x1b64052857307c6 0x213411e85af040e))) (q (q (w 0x29674f8d19022a 0xe7a103c461073d 0x187c56c43a38936 0xe8c680869f0a22) (w 0x16bc05286d909b6 0x29436c8d07040e 0x23946a08ad88747 0x118433e82e5073e)) (q (w 0x29436c869d1842 0xf8e32c84a7084a 0x115405a804b1785 0x107c6748b0502aa) (w 0x2d60a08143051e 0x14441ac841705ca 0x1a742e082230c6e 0x31d433d869f0ade)))) (q (q (q (w 0x1b641cf849b09a2 0x14420a0c3a3014a 0x1a7c2df83b91bd2 0x110436c81410956) (w 0x12ac575869e8283 0x18dc05a84168287 0x31d437c869f0a22 0x136c0a1839f0936)) (q (w 0x147c6bf881b0db2 0x29415080db0282 0x50a05ac8050746 0x1b6405a820709b6) (w 0xf8c42685af014a 0x1a7433d87cc816b 0x213436c865908ba 0x2d438385af1a5e))) (q (q (w 0xf846e640a5814a 0x19ec75587cc816b 0x29436c84a711fa 0x63c1614141909a) (w 0x19d422a420785b2 0x190426d81430a22 0x1b6447e867b0c96 0x5042d780a5095e)) (q (w 0x50674d8e2a814b 0x2e320a1ce9b1ad9 0x3fc52343e3864a 0x11a6371880088c3) (w 0x202a24dc02713a9 0xc244d544ab8202 0x2874022855a8adb 0x2a1c3a7862f1c86))))) (q (q (q (q (w 0x1161848b6b0d26 0xbc22b7c47f12dd 0x4d456542f192ca 0x187e18f8d628be3) (w 0x24c421680411b31 0x1b9a33acea70c62 0x1cf433dc1050212 0x13c764469b94aa)) (q (w 0x93c0a9469d864a 0xe7c5988bda849f 0x1be620f8a4a8db3 0x2caa125c3ed0495) (w 0xe5c18d84a1023a 0x5a45c7881f0f22 0xb6c6f5431b8cd6 0x3dc5e546fd91d2))) (q (q (w 0x7e60fc881a8f9b 0xb323e6c8cf0f99 0x196c16342cd8dae 0x207e567800c9003) (w 0x2fba3e6c84f0f9a 0x194416349639a7a 0x64440d463b8c76 0x1f343d488508323)) (q (w 0x4aa3d4c84f05b6 0x286a3e6c2db01e6 0xb1a40fc81f05b6 0x1c9422a863d0ca6) (w 0x216c16d8b2d0976 0x1f34090881f0096 0xcc41a7412184ae 0x213c12b82db0242)))) (q (q (q (w 0x5cc07986b68243 0x206c02a812103b6 0xac37e83708243 0x14745fb85490b6a) (w 0x15cc3ec8a1f0cbe 0x1bf640d858710ae 0xab421082731599 0x199c511800d14c2)) (q (w 0x1f6450f865f0a3a 0x161c42b86fd0052 0x206c42781210ae6 0x266c46c41218d0e) (w 0x1f3607981268dfb 0x1d2090c2db0242 0x49c2758a1b1cae 0x36e471886531af2))) (q (q (w 0x213c16d80f31b86 0x1d609088590cb6 0x1a840a985bf0115 0x115425d84fd08fe) (w 0x1bf400681270096 0x2844329819b032e 0x370c5068db9059a 0x196c16d80f311ea)) (q (w 0x213c090885900ea 0xab4400404b8f52 0x70a03ac2db01ce 0x29e410440e78336) (w 0x286c2d6802f069e 0x20d4155800d051e 0x12c0798dc3141a 0x216403a865b05b6))))))))) (q (q (q (q (q (q (q (q (w 0x3cc1e1402f8242 0x740e9402f805e 0x1d65cd82028097 0x27846538beb1575) (w 0x70e2208cbe8243 0x20bc42d8da31195 0xc5c01781c3084a 0x21442c82db069e)) (q (w 0xb6c0178b030386 0x35343c741c38d6e 0x32fa147c02f0882 0xaac5c986dd010a) (w 0x33bc1638c6106a6 0xb6c0e1865f032e 0xa3c35b802f0882 0x2141028bb48387))) (q (q (w 0x4bc1a9845f0cc2 0x39c50d88b318c2 0xbc22081c30b5a 0xb1a0e1c28f05b6) (w 0x2df2102c6390c9a 0xb3616d85810786 0x215a1e1c7e710c1 0x3ec53083c3059a)) (q (w 0xb1c32f880110b2 0x49a166c02f05b6 0x10f21e1c19f1436 0x4ac22f8b9d1c92) (w 0x2684277821f0786 0xcc4363828f1aea 0x814392802f0882 0x18fc35b891505b6)))) (q (q (q (w 0xa721e1c2cd0ca6 0xcc46ba8c01043e 0x1adc48a82db051e 0xf0c53082cd0556) (w 0x2394156813e851f 0x3aa44598c61001a 0xb6c1028189040e 0x20ac376413f8d6e)) (q (w 0x67c1a78317009a 0x216407d84411606 0x70c279802f1002 0xb6c163865f051e) (w 0x29f207dc13f0d6e 0x286c769812f0a0e 0x70c32f80fb0b5a 0x4fc14782db058e))) (q (q (w 0x21945be886081f7 0xbc5e88859009a 0xbe16d813f18d6 0x4aa09fc45d105d) (w 0x34104809d087e 0xab4073819719de 0x1adc07d82ab154a 0x70c09f802f05b6)) (q (w 0xa3c0e1402f851e 0xbe16d802f0f96 0x5a073c587002d 0x3cc01740fb8af6) (w 0x1ae035881a805f 0x4fe256840d1b01 0x10ea0e1c0f5180d 0x81e274879b0c92))))) (q (q (q (q (w 0xe7a147c4ed1059 0x2f7c4a8429d990e 0x8e01182ca859b 0x20ca02ec2e900b9) (w 0x35ca16dc6790cca 0xf0e08f81050212 0x11e221fc2910455 0xf5c3cf447988b6)) (q (w 0x1d1a283cea709d3 0xe9c55645ad864a 0x168c58c463f9bb2 0xf2e00e83ca8d6f) (w 0x123470a47259d36 0x2a8c0a9478f890a 0xe366ab838c8f53 0x1f9e2d3897f0fad))) (q (q (w 0x2134400c04d109d 0x4d4075814e903f 0x20ae6c1839e81d7 0x11fc19e8e1112b1) (w 0x20be1f98511142a 0x2432083c375020d 0x19e458743758daa 0x236625a8cae9067)) (q (w 0x2012472c66514cd 0x1984077490d805e 0x4f6341813c81df 0xbd2341c4eb18a1) (w 0x1b3c3d142f58cca 0x245607f89ce8f47 0x36d21ccc3990871 0x196c6e144398cc6)))) (q (q (q (w 0x231622d88c492df 0x30224cdc65719fd 0x199426a49a18cf2 0x2646332899089ab) (w 0x2f9a047c57d011d 0x198461a457d8bb6 0x14ae2958202939f 0x36f2508c0dd1a45)) (q (w 0xc243e24a158bae 0x8e33080228f8b 0x33122b2c6630ac9 0x8641014a1b82f2) (w 0x288e06c8d608433 0x11ea51bc68714a5 0xa2440d417b82f6 0xa2e145881a8513))) (q (q (w 0x206a146c28d1035 0x62440d418b8316 0x9f613e881a8313 0x206a14ac2951035) (w 0x164440d4297852e 0x16362c6881a88f7 0x206a2c7c58f1035 0xa6440d42d985b2)) (q (w 0xa06140881a8533 0x206a13fc27f1035 0x77c40d41eb83d6 0x7860f0881a83bf) (w 0x206a0f2c1e51035 0x1c440d407380e6 0x1be037881a80e3 0x206a034c0691035)))))) (q (q (q (q (q (w 0x7b440d418f831e 0x7a60f4881a83db 0x206a0dcc1b91035 0x6f440d41bb8376) (w 0x6360c6881a837b 0x206a0c9c1931035 0x79c40d41e383c6 0x7760ee881a83cf)) (q (w 0x206a0dfc1bf1035 0x7bc40d41f183e2 0x7de0fb881a83df 0x7020f9c1f31035) (w 0x7140cf41c1838a 0x6760e2819c833f 0x1662173c1c505cd 0x7141724591838a))) (q (q (w 0x7160e282e085cb 0x3442170c2a71cd5 0x6442a445998b36 0x89c0ce481b8cbe) (w 0xd5a0cec5490a86 0xd5e3688297015a 0x29a2a1c2490381 0x31c5cf40a7823a)) (q (w 0x272a08ec503079a 0x2062523ca3512b2 0x292e235870512e2 0x2f208ec11d09fd) (w 0x1fe03f828b00de 0x65252ac6610595 0x656326863901fa 0x298619a85f51459)))) (q (q (q (w 0x343a533ca690855 0x29f62818501098a 0x131427a8e0d11e5 0x822543c66b0916) (w 0x612552c28d0502 0x1bc4089873d0006 0x238418083070dea 0x1c7c0da82bb057a)) (q (w 0x11520dac2a105ae 0x94c0b0864b18d2 0x1ce2556c66509da 0xd9c2a347398912) (w 0xa5405e4acb8b6a 0x1b0c29986c0959b 0x21cc6f788748a67 0x2bae1cd82c295b3))) (q (q (w 0x1e52581c04d1099 0xc41b986350a3e 0xc140a9874f077e 0x2c16035800c8f2b) (w 0x612587c0851099 0x16740bd4185803a 0x2c661838e2082f7 0x16fc4a7818d169d)) (q (w 0x16140bd4b2b8cae 0x4ee09d868496fb 0xd762ce8ea106b9 0x10de2598367086d) (w 0x2522342c3170e29 0x26b24a4c7e5019e 0x26b62c6851d0326 0x2fb25c6c36d13a9))))) (q (q (q (q (w 0x31a40b04b9f89d6 0x27f25e1c44d176b 0xbea4fec92715a2 0x71407b4bcb86da) (w 0x1c3a5e8c129025a 0xb0a5edc1ad1bc2 0x126a5efc0f7031e 0x1ac758449b8056)) (q (w 0x1dda5f3c12b025a 0x8225f5c31f12d6 0xb344184bef84fa 0x3a6c1a1810f177a) (w 0xb3618e82a11ca6 0x24d40068071024d 0x8400f88d29063 0x3026465812897ef))) (q (q (w 0x234c3f283051435 0x305e1828d4a9437 0x99458e8aab1bfd 0x1d2c399816c9843) (w 0x1a45d7416d8606 0x3a625d7c0810e67 0x39345094c358642 0x27ec35888b511a2)) (q (w 0x21e24fdc66b0a32 0x21ec43f8841051e 0x284e57e8956851f 0xd621eec3dd0b3d) (w 0x2d222cfc297015a 0x255a02bc1d700ae 0x20ca5a4c87d13ea 0x36cc43c4c3f8cb6)))) (q (q (q (w 0x138c57d8c23062e 0x2d2473a867912ae 0x2bee43e8957121e 0x2d264878d79193d) (w 0x7e2628c5e705b5 0x6e402482090312 0x20b65bc882c98d7 0x2eca657c459115d)) (q (w 0x6ec1d24bb39c7e 0x10e46e343a58b1e 0x6b44c74cb18cb2 0x22d41bb8d54931f) (w 0x186c2e6885310aa 0x135c2854cbf8e2e 0x3316052883c8a17 0x11ec0c8855318a9))) (q (q (w 0x33a62d980a08aa7 0x33be23d81910a8d 0x33ba149c6370525 0x90a31bce490b6a) (w 0x90e2f38c1512be 0x17d4104818d132d 0x1b0c31c8681073e 0x265e28e86c11a2e)) (q (w 0x23141cf83311839 0xdac531447988f2 0x35520ccc5c30332 0xddc2e6836b914e) (w 0x170e26c8a59131e 0x1442462cc6b03e1 0xdaa24cc49909a6 0x18a21b5c4d90bce))))))) (q (q (q (q (q (q (w 0x144a269c40d0b7a 0x30a4287462988ba 0x18a622e8629094a 0xb742298a05073d) (w 0x114c74042dd88ae 0x281c09f839e88a7 0x1294229413f940a 0x18a622e84538c52)) (q (w 0x16de0c685b714ed 0x195c2e0818d0a89 0x1c6038800c940b 0x1cac66c406b80d6) (w 0x3a6c6668344940f 0x2ab418b8b1912a2 0x7ca531c889042a 0x5cc03985938b26))) (q (q (w 0x234c12b87ef0a3e 0xd1c64b81b50346 0x2ab418b89510e3e 0x4545318bbd10ae) (w 0x164a531c4410542 0x6d4039828b0a3e 0x5cc42a87ef177a 0x254438f81a311a6)) (q (w 0x5a412983171192 0xa8408a84ed14c6 0x213433c86650882 0x298e1078e548b27) (w 0x1c7a2c9c5931075 0x12244bc4a77862e 0x2c6642c89799302 0x30762208c15822a)))) (q (q (q (w 0x1c94614c3171559 0x30744338b7b1bc6 0x21442c9883b022a 0x30763958cca8b27) (w 0x28322c9c593140d 0x31ae0588a078312 0x33363f780730f99 0x6fc33c865b19aa)) (q (w 0x31aa66cc72b10ae 0x213c66c86e5117e 0x6fc39586a5002e 0x214441d8593109a) (w 0x26c41838bbe8b27 0x2ef444e81670d46 0x31ae1508855100a 0x21442c9883b109a))) (q (q (w 0x33fe1c788c899b3 0x13b4332844d04a6 0x199433c82529a2f 0x19a416f4d1989da) (w 0x350618b833d0d82 0x3464464828b1a2d 0x19e432d8cd50fde 0x34da68bc72b10ae)) (q (w 0x272c1ae80d906ca 0x302c1e6877d0856 0x122457088371032 0x2b6c10a8d1710b2) (w 0x215c402884f02ce 0x336423186a5002e 0x20ec426872b0b26 0x199459a86c086bb))))) (q (q (q (q (w 0xd761ae88508b27 0x47618484890239 0x128c427477d90b2 0x1cc14e4819802e) (w 0x2c140934cd98532 0x213c65a8acf160b 0x20643be81bf17be 0x1df600b811506ba)) (q (w 0x1fbc487894d19b1 0x5a400b835d109e 0xcbc1cf48198efa 0x5c60a4cd987de) (w 0x64416148199032 0x345e0398126982b 0x5a440c81bf1999 0x33c670477d8efa))) (q (q (w 0x216448281bf182a 0x1df42b987170a72 0x1df6635853986ba 0x16e440ccc3f073d) (w 0x213c60ac6c9121e 0x5c231835d0efa 0x292c23e477d8a72 0x34dc6ee80d301b2)) (q (w 0x215440289cb0856 0x302c28184ff079a 0x122400b85ff185e 0x232430a8b2e98d7) (w 0x33bc73e86491322 0x185623d84ed1036 0x32b421780cf049d 0x31aa127c48906b6)))) (q (q (q (w 0x1df435288590ec2 0x34ca3bec53906ba 0x1c5c33c86c9121e 0x2164101884f0b72) (w 0x31ae38b8573120a 0x305442c824f0c29 0x305638b846318d6 0x8bc16b84031a21)) (q (w 0x1d5418e834704be 0x302c28183cd0fa2 0x12245b584ff185e 0x30542d788590ec2) (w 0x17fc29c877d1d12 0x6fc506425f86ba 0x97c426435d8322 0x381439b425f9076))) (q (q (w 0xc243ae83451556 0x97c428440396f6 0x1f94067812884bf 0x144229cc06b08b6) (w 0x153430d84af07c2 0x21641f0c4d90d96 0x14e2288c04d109e 0xc24026884f0f7a)) (q (w 0xdee1bd855a8a73 0x2974319837d1ade 0xaec15f848d042e 0x1a8c4c68df30f8a) (w 0x385c29c880501b6 0xc2457288570ada 0x35ba15fc8550e56 0x1442022c0450b46)))))) (q (q (q (q (q (w 0xafe12f883b057e 0x3cc6c38071025d 0x4be3de81bf08b6 0x322c05d80830129) (w 0x35521bec40f012b 0x94c0b0864b18d2 0x822288c66509b2 0x322c05d80810126)) (q (w 0xdf417a8bd30a12 0x1fa049c66500d2 0x1ea40068e970812 0xa2c049437d8102) (w 0x1444464833306fa 0x4ba049c7ef159e 0xc5c288412f89b2 0x1026026884f06fb))) (q (q (w 0x201420488a90125 0x20ec42b884f025e 0x213412f804d057e 0x4be2ee88c08127) (w 0x327c460863d197d 0x199442c82331a5e 0x213c12f80930d9e 0x1a7a15fc25f009a)) (q (w 0x1b3c48785bb1a5e 0x82417b8c748813 0xdd420485ef073e 0x216441c861b121e) (w 0x2804278839e86eb 0x1364367845b09aa 0x97c049889d100a 0x13442782bf0612)))) (q (q (q (w 0x27d442c42bf84be 0xafe15f80930813 0x38f41cf84071925 0x1356367847b0322) (w 0x101c2f6856f0f45 0x1b3c6ab8a21073e 0xa34284c66509b2 0x97c04986cf1322)) (q (w 0x97c026884f057e 0x97e55182c28127 0x4ba15fcd2f1181 0x2aea097c6650d9e) (w 0x213229cc1bf140e 0x29ba049c83b0126 0xbc22a6c6cd015a 0xd3c12b828904fa))) (q (q (w 0x15be1988aac85e3 0x9f455d45bb8126 0xb64198834f0512 0x17be57e88588bbb) (w 0x1d8604983570b75 0x118c19884ed0b25 0x24c2dd86d10ec2 0x1d861448bee8b77)) (q (w 0xcc436083550d02 0x1ea616c8cb68efb 0x19943bec6d30ef9 0x16ee2dd84d90126) (w 0x361442847c5983a 0x213c1ab880501b6 0x21342dd80930f8a 0x24c2ee85bb103e))))) (q (q (q (q (w 0xd5e13a8bdc8127 0x33f418c826d177d 0x59c4d882151d16 0x1f16644886c8b77) (w 0x3112460c32f13bd 0x26366f18b7b003a 0x31b24efc16917c5 0x157a4fac48916d6)) (q (w 0x2f1418c8aab02ae 0x42c5a341579d16 0x42e1a48e8b02ae 0x272c1eb8b111149) (w 0x184a0abc47f0902 0x28066ee891d1aca 0x15141ad86510775 0x166c1ddc65f0a8e))) (q (q (w 0x112e22582ca940f 0x2dbc23587050215 0x157a085c1670a32 0xc2c18184a116b6) (w 0x20cc1cf410b8216 0x1afc32b82f50abf 0xadc67046bf8d9a 0x3ec43548339642)) (q (w 0x17441bd40fb90f2 0x168c52e862f17d2 0x2e6c57286950d26 0xa541a7437b8912) (w 0x305c1868be494bb 0x2a02537c7e511a6 0xe2c4184a818916 0x18f434b88e51b52)))) (q (q (q (w 0x49c39989328d2f 0x20c60398bf90102 0x2b6c28081570a05 0x1fbc0b4883a82af) (w 0x55e37e844102ae 0x82434b883110ae 0x1a942768af112ea 0x20c642886e50cf2)) (q (w 0x2d4411583b90829 0x36aa115c081017a 0xd5c2808e5f0632 0x1fbc0b48275192e) (w 0x1bf442b883b06af 0x25d4104820b0456 0x153c2768af109da 0x193c47243b98cf2))) (q (q (w 0x7b41dc8850882b 0x15cc372883103d2 0x40c31e855e83db 0x10e416d856311ca) (w 0x20ec2208b188207 0x40c43e43b98206 0x210443b887b0ada 0x16342b981ed0772)) (q (w 0x55c14582088207 0x1b94352869712ea 0x215c40284ed14c2 0x201408181eb0772) (w 0xe7a081c8510ae6 0x21646bc894d1656 0x13b4530883b120a 0x24c081851d0f36)))))))) (q (q (q (q (q (q (q (w 0x18f4091890682af 0x22441888a502a6 0x35e41cf8d430b8a 0x20144ba8209129a) (w 0x48e2768a611a92 0x11043cd892f0829 0xa2c37e835683d7 0x25d410481eb0246)) (q (w 0x25e442988591b2a 0x35242768a610542 0x20ec049854f0882 0x24c081815710ae) (w 0x1bdc345410390a2 0x1a94082842b0212 0x3c679412381b6 0x2d04091889c82af))) (q (q (w 0x45423181570d36 0x40e08180930247 0x24140abc203109d 0x7b608180930b1a) (w 0x21440f68d491995 0x8aa081c83b0206 0x2cc42a441ed8516 0x64c51c85b90c7a)) (q (w 0x36320c9c45b174a 0x32b40a943579d36 0x33c0b98a530a8e 0x3a5c4098de316f6) (w 0x24c2c6810307aa 0x1e6c08184d90326 0x64e049851d0b1a 0x28841998d43073d)))) (q (q (q (w 0x1b2c41c89f90c1e 0x20342b688130667 0x215c6a484d918ae 0x64e08180930326) (w 0x1364629833310b1 0x20ec08180930326 0xcce39b83568327 0x40c0268193109d)) (q (w 0x64e1f8874e8207 0x8e40b581cd015d 0x2b6c1fc83ad00ca 0x266c64f40658ea6) (w 0x5740cc8bd6815f 0x1c541978965073e 0x1a944a8831716f2 0x66636482da82d7))) (q (q (w 0x73604985e710b2 0x40c0e6897910a1 0x48e04981230882 0x1a94424875918a1) (w 0x48c41d41cd8bfe 0xc2424e88508247 0x48c08185ff02ae 0x1e6c77441239076)) (q (w 0x136461186490486 0x200416dcd8b0d9e 0x24c081858f0246 0x2594223812c8207) (w 0x2b41a7828903c2 0x198c2b485670376 0x195c6bc88b68247 0x40a0f0c6cd0872))))) (q (q (q (q (w 0x25d4104432f8bde 0xd3c1a982890d72 0xcc405681230bea 0x2bfc34d41238a3a) (w 0x297437e43579332 0xcc4056866305e2 0x214c41989aa85e3 0x36c1ab43ad90ae)) (q (w 0x147c1788357900a 0x215c24482a1075a 0x1604091835685e3 0x215c17885731206) (w 0x40c049832f0912 0x1fca091c8510542 0x12ec58d8c5b052a 0x15344048331148a))) (q (q (w 0x216443588710d9a 0x40c04986630406 0x33c09542f18246 0x2b422f884f1b0a) (w 0xbe4404432f90a2 0x1a9c37d806486af 0x1cd437386f317d2 0x2fdc06a85810f2e)) (q (w 0x36144088cbb143a 0x5c17c811100ea 0xa8424485fb06ae 0x202c086886a80cb) (w 0x48c178832f00ca 0x40c19c80930a9e 0x3944103839e80cb 0x10ea091c5e70da2)))) (q (q (q (w 0x1a3c27e86690976 0xfcc2cd88590912 0x21442f086250656 0xa5c36885e70b1e) (w 0x196081809300ca 0x1df2103c6d308f1 0x194400866309b2 0x32032c0930206)) (q (w 0xaac0c481dd13ce 0x23d45068bdf0c76 0x24c0df80f312de 0x17d46d6410380ca) (w 0xaac0c4800d0412 0x23d45068bdf0c76 0x6fc33180f312de 0x19404988590206))) (q (q (w 0x197c01a82c28207 0x77628e858d0322 0x64432f89a50a91 0x39441cf42f18a3a) (w 0xcae48786c9187e 0xd410482ab0591 0x342c0c8865f074a 0x2aea164c58f0a3a)) (q (w 0x29840c7806f03da 0x33543f788bf19e6 0x15cc32d867903db 0x214441d88570d4a) (w 0x2984104432f90b2 0xe7c271841f0caa 0x644502879b129e 0xd5e32d86630a3a)))))) (q (q (q (q (q (w 0x196c33c86a503d9 0x214441d8d4910ae 0x40c231832f06ae 0x40e42c809300ca) (w 0x2b8c55580a9068d 0x59c1fb83970f22 0x20414580bc8153 0x2a61fd80a883db)) (q (w 0x1fd2178c58d05e1 0x6fc079825b1a2e 0x291a12dc48913be 0x2b8461783f512ee) (w 0x96c4028167106e 0xbc442b84890882 0x96e24480650126 0xcbe187873f0ecd))) (q (q (w 0x33843378dd11b9e 0x16744d785290d2a 0x210c05b8b211736 0x122412d884705e2) (w 0x214408180650126 0x179c19588588207 0xe943248af084b7 0x13b429c83578cc6)) (q (w 0x37644b28684875b 0x189c12b828d0502 0xf344e58ddd0b36 0x13fc61783f30976) (w 0x179c3528167106e 0x2012140c4890b1e 0xcac2208281075a 0x19441d825b0bce)))) (q (q (q (w 0x40e42880930206 0x26246a8415782ae 0xbc442780751b0a 0x24c08180650912) (w 0x1942ee885102ae 0x55e16c81dc8207 0x179c2c789db0245 0xafa0eec2970da2)) (q (w 0xa06365865b13f2 0xe2c0de80691dcd 0xafe5788aba851b 0x2162195c8970e32) (w 0x19408183ad8502 0xc5c2b243b98126 0x193432981a305ae 0xac16581f3053e))) (q (q (w 0xef42e4822306e2 0x197c2a28549006a 0x24c28e858d0322 0x10560df8d1487ab) (w 0x18e432681e90595 0x6ec57886430ad2 0x198c55d88c90bea 0x58c10a8a0083d3)) (q (w 0x9d675082751b1e 0x63c195807f03d1 0x103c146800d1546 0x288456782750fde) (w 0x20ec42b880512ee 0xf546a484d9082a 0x24c26c82810772 0x134427810300ca))))) (q (q (q (q (w 0x8cc40c407f8206 0x77c16441e98d9e 0x362c33181d109aa 0x8a417b815083bf) (w 0x188c55285cb0eca 0x10344ed895f0486 0x7a40ef8961073e 0x179c2c78d8b0d9e)) (q (w 0x194049866300fe 0x19408187a90206 0x1c945b6871080cb 0x213203fc01d01c2) (w 0x30403f406580ca 0x40e49a812681c3 0x9fc12a4151837a 0x17d40dd8335012e))) (q (q (w 0x77e18b82528377 0x13b442a86791b66 0x8543a741e98cca 0x59c5b48a93164e) (w 0x192114c0db0d46 0x15472541e983d2 0x7a41f48cfb1b4a 0xce40e282710452)) (q (w 0x13b40ef41e980ca 0x21c4119cdb30cca 0x19e403281e91112 0x8cc4ab41e9847a) (w 0x19433c81e910f2 0xddc66d86c083d3 0x19946d98a59062e 0x2d946a08ac88467)))) (q (q (q (w 0x13b4119888b0612 0xce40f486e50cca 0x11213ac0650b0e 0x2b9439c8bbd16d6) (w 0x21bc244830911b6 0x161c073827510b2 0x1160f480650542 0x11444783090939)) (q (w 0xf644e2404583d2 0x21f41388de31b4a 0x7a4022887910f6 0x1160328339038a) (w 0x1140f4cafd1075 0xa0657e884484eb 0x9d611e8275109d 0xbde0328c291b65))) (q (q (w 0x11417b856f1089 0xcae06a842a85ef 0xdec02182371645 0x39c67080dd11c6) (w 0x36cc15088db1bda 0xbe42c384890656 0x39c17b885910de 0x9d402280650d4a)) (q (w 0x284c42040dd90ae 0x21042b780fa846f 0x11602280dd10f6 0x194022837d1b65) (w 0x200402240dd90aa 0x3434429404581ba 0x1a840a98657019e 0x35e41cf85c50112))))))) (q (q (q (q (q (q (w 0x193c6d089508113 0xe141f788e5062e 0x25d410480890be6 0x1143318a61129a) (w 0x216433c80650672 0x1b946a088508113 0x2243438b6512ce 0x9c419c80450cc6)) (q (w 0x3b1a044c4ed00ca 0x214c21c8d0d1af2 0x19441d81e10d9a 0x37642c8089008a) (w 0xc1407dc66f05bd 0x238c12e8e7684eb 0x9d4221895115d2 0x37446d84890656))) (q (q (w 0x4542c384410d4a 0x19476780890542 0x25c423b874e8113 0x22442840dd8656) (w 0x19411488048113 0x30020f4c1e90112 0x21243fd833112ea 0x20a45bc82291516)) (q (w 0xb9435281e91026 0x3502044c0650112 0x1a1c19c811d0dca 0xf45fe8d7083d3) (w 0x97472e81d907fa 0x13b44a881e915d2 0x9d446d832b0886 0x198c35280890912)))) (q (q (q (w 0x3b3c1508587008a 0x22642b885100ca 0x11410381c51a29 0x18320f4c0650112) (w 0x20ea103c2711236 0x34bc2e68207014a 0x11436589f90c36 0x216403285870112)) (q (w 0x110c73b86f2808b 0x385c06a83191556 0x9c41848de316ca 0x161c150804511b6) (w 0x32dc41d404580ca 0x1940f482e5008a 0x213a022c8570112 0x114032808981ce))) (q (q (w 0x174c547404590ae 0x77c70c40e785d6 0x77e33c81de83d3 0x21540d680e7131d) (w 0x77c12988c90416 0x161c33284ed03d2 0x11442c867900ca 0x1644329849681cf)) (q (w 0xe7c1c281eb11ca 0x3cc4a680591576 0xbc2768a610cb6 0x194022885901ce) (w 0x166022802f1076 0x3462073c6550411 0x9c44028dd9062e 0x77e428806500b2))))) (q (q (q (q (w 0x2b742d88bb715a9 0x233430683f50436 0x17345bc86c283d3 0x147c56d831703d2) (w 0x59c67e8dd916d2 0x204c44586e50036 0xce413881df10fa 0x161c22080450d4a)) (q (w 0x20ea0efc05900ca 0x2014220801b0d7e 0x77c022806500b2 0x77e42c81df046e) (w 0x33ca08dc11b1b49 0x298455d889708c6 0x6c0f081e985ce 0x11040228065100a))) (q (q (w 0x78627681df00b2 0x19419c84ed03d1 0x8dc02281df00b2 0x27d202cc85903c2) (w 0x12ec3608669135e 0x19941a384ff062e 0x33820efc48904e2 0x1dfc50041e19b32)) (q (w 0x2d546d285d30026 0x161c7118271131e 0x35042448b6b10aa 0xce437281df0cca) (w 0x19402280590d0e 0x38c73041e989da 0x1b940d68a5919c2 0x11408a802f108a)))) (q (q (q (w 0x16434380650b0e 0x42469d41eb83d2 0xfe42158b6901a6 0x6c281851f07ea) (w 0x15e43378d6e840f 0x8a652d89af13e6 0x30402181191ae1 0x180c30484931b4a)) (q (w 0x10a407182291bba 0x12242c381ad19c2 0x39ba114c3fd07f2 0x2da408480d30a3e) (w 0x8a4407801b0856 0x13fc28183cd07f2 0x200a11bc4890882 0x8a2129c23715ae))) (q (q (w 0x298c55a422987ea 0x23c1988bc905d6 0x199440781ad0452 0x8dc56b84890b0e) (w 0x1640f481eb04a6 0x23e2768065008a 0x20ea0f4c02f1075 0x11401786e503be)) (q (w 0x77e02c868700ca 0x2012069c0d31a75 0x1104022820703be 0x77e02c848900ca) (w 0x338461984711b31 0x4540f4858704e2 0x7ae02c8065008a 0xf044d34207900a)))))) (q (q (q (q (w 0x3f42a58a3d02be 0x93c679819b1d1a 0x147434384630fde 0x7ac02c80450cbe) (w 0x6c0ef8165011e 0x1140328441040e 0x28fc165405989da 0x9c408d408f81fa)) (q (w 0x16602c88508237 0x2aac500868d14cd 0x2b241a3830b0606 0x161c0848271042a) (w 0x19fc4f4839e83bf 0xa416541eb8c96 0x28e4094863d0ca6 0x116c0798d87001a))) (q (q (w 0x16402287bd09b2 0x81e19885328053 0x2012114ca290069 0x46c42a42378052) (w 0xf84032885903be 0x46e41d823700b2 0x16408d83310a21 0x94e55189388237)) (q (w 0x16402283ad0235 0x87e10f89b485ef 0x18f432988c9058a 0xe2c0488d5502c2) (w 0x225c15f42f989b2 0xbe4551800d040a 0x28842078acf09b2 0xbdc0ef81630fde)))) (q (q (q (w 0xb9c08d8059008a 0xa611b80650052 0x20ea0efc2ab126d 0xe2c6aa40298052) (w 0x15d43258195001a 0xa43698207159e 0x16408d84d90cca 0x17041584029808a)) (q (w 0xa442b4059832e 0x22603280890053 0x2ac41fa80d319c1 0x34e56d810916d2) (w 0xe841b288a10f05 0xd6c6c28943003e 0x222432f851d0852 0x15fc2c28a310912))) (w 0x80c11e887b0ae6 0x224438804d002e 0xa603280450052 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,69823915677937673894011027),(11,6980034645),(13,8412152194057900466201),(17,959364588171739188),(20,140203840405589),(22,14765211781),(23,12953264180),(25,1098979476094623796),(26,73753035317191154599231637),(27,9445872508951670333652),(28,7231862348606625349765),(35,855779597047955593),(37,1771072099552969424901),(38,15100207189),(39,69827377405997),(40,1148550411634647175),(43,152463781642743466027242173780642995929095),(44,9335083922380335226932),(46,69826370838587),(47,4169432557562143907857),(48,79792683055667943508590596),(50,17114497064),(52,79723788034088),(53,84122438541352),(55,79723788017704),(56,689131016531525672),(57,84122371432488),(58,53332153114692),(59,1139543209829449914),(60,468401852191678500),(61,26642931716),(63,207993573600065674446534516754),(66,16980287575),(67,120960574922885),(70,37480279499791652702765088),(71,1098999267303923764),(73,140203169316904),(74,8043717261626612711559),(80,596759038729724023150615363636),(82,16980385985),(83,314473646348316744244521140240),(84,240187571588616422324382670865),(85,132503634845841),(86,106115288473640),(87,9408979020804251230420),(88,1153061708447334572),(89,125354057506916),(90,9076843046387410673871),(91,1080989267780247616),(97,140203907539137),(98,18925436955),(99,68725852823612),(100,9408924972111030304974),(101,12013756469),(105,309519165665534892636727672857),(110,309512818251381413798393987076),(112,25389840527351766900211733),(113,468396903785209861),(115,631423777976479276839243972660),(116,972894629849669766),(117,14765154356),(119,117108995416116),(121,10268876852),(123,84122639835188),(125,563003285440004155),(126,10000310324),(128,123709488275508),(129,101165338525830),(131,5132046385739697410853281790525572),(133,94295812858016162436417797829872520049791639193067526),(142,4612122914324849532960),(144,9408924959461008801844),(145,77077913376038259464437953),(151,9408979022454189727959),(152,139103321620620),(157,115461271486611),(158,120960977658043),(159,9445818456959042117785),(160,252558508504482631453908467751),(161,252558508319983662220550750212),(164,38388006918203398031073356),(168,8523224516204738707496),(171,8523427202929665671208),(175,9408839361381476212788),(181,23295492553315240847505671680569055123479170818086),(182,2535538904591296874710678026518544),(183,51132995575828),(189,534854476883373740126638612521),(190,36876001084446672572481586),(191,628947897750361596845895303334),(194,10773348923201055662101),(196,95118829191208),(197,95118829854760),(198,125905692565544),(199,90718635196456),(200,125905154768936),(201,2140061028622279114777),(203,125905692565556),(204,1148557009375576279),(205,125905155432500),(206,604184865318429929678664278057),(207,1026915284114505769),(208,139104395894977),(211,1013427578131185728),(212,17114554581),(215,1139543212245557312),(216,69822545518599),(218,17115838899642535859787110678134063128),(220,96218475716648),(221,1148544910317723688),(222,127004801294376),(223,101715093651496),(224,95668719894569),(225,123709353820313),(226,105565531840553),(228,76473782561666368001491150),(230,77077913371525862199885888),(232,1148550411634647206),(238,9408924972110090608680),(239,74357940935341591244529716),(240,37782510914142018602057732),(241,101716033871912),(242,128104984256552),(243,101715899654184),(244,10268180532),(245,77078282306412835560415436),(246,936843839980765224),(247,6789194543930004275240),(248,8560118009300832780328),(249,8560081975006121230376),(250,76473450452709699157786676),(251,8560118009300832550952),(252,8560118009300698333224),(256,1139543211977138389),(257,8322211925),(258,138001058529332),(262,32988906004525),(264,4686035998006323879961),(266,62126769430560),(268,572010484829167641),(270,138544975421525),(271,936843841323016334),(272,120957957406868),(276,604184865318366872688959594548),(277,72543814110951425541546120),(281,633902377326437833186681987113),(284,3355828239),(286,16979255381),(287,7449518127),(289,633902378396466153429483135184),(290,855765852548604039),(291,252570296601189082355741343784),(293,104464813080720),(294,609136625549371947773022814341),(295,76170591731938091172896853),(296,14698586260),(297,125906430509108),(301,9408924972110090043444),(303,101166076706868),(307,16980353120),(308,628949710585643652334887755968),(309,277325772619590373231521382449),(313,628949711360505988119847649435),(314,563003285439995957),(315,2292184663456304618860934349520912),(317,38388006873149258003284014),(318,106114751782952),(319,97318524297256),(320,9408979014755862495296),(321,59546717915018034756812941),(322,9335151512112028197054),(323,1085487370991141009),(324,106114751766568),(325,97318390079528),(326,1040449721154461736),(327,67707778565886061436469312),(329,1153061708783010014),(330,106114751537192),(331,132504104607784),(332,132503030603816),(333,1153054008711561361),(334,8892312541508280656008),(341,12550823988),(342,12013690932),(345,7969858215093554257973),(346,31435797993673398306627605),(352,101716839407668),(353,101166076821556),(354,1098979476094877748),(355,1098979476094746676),(356,609139345632466079587206856744),(357,1098976176620339252),(358,391848905736101935),(360,68726724984883),(361,1099002018633785491),(364,106115287646248),(365,9408924972660920426711),(366,1153054010859249877),(367,563017030140862524),(368,172882053839338143530159245263333583298584),(369,105565532651573),(370,101715026550825),(371,105565532651561),(373,4094124070),(375,108312969494662),(376,8523427136951720247336),(378,9445881515601102069975),(381,968391031027605556),(382,12550570124),(383,562985691710398496),(393,117107921674292),(394,117111747092628),(397,4686035998007196393489),(404,137451907014708),(405,50583239565331),(407,10810080291108946346028),(409,16616668452504510596103259396572856324),(411,4685941425711878578201),(415,1769968532713734182),(422,122105234316143551899140102),(427,9408924972110560223272),(430,125904349462568),(431,46734411726853),(432,55531041619973),(433,33853944789827131569438764),(437,77380661380308377943072966),(442,1148550411231879292),(444,1139537163857698921),(448,436884902009708561),(449,138851822372200349363810093619856988585990),(452,1013428127484280985),(454,633902378211998708843492786366),(455,1035937327514755217),(457,309518863434052967383548919812),(459,224306412503116),(460,8892371100950639321293),(461,14295408692),(465,1139543211976958005),(466,9076883578784056729640),(472,4685981960860659458085),(477,71335183677927803335647284),(481,1475883654830077640708),(482,4686036001857030864941),(483,137454054760658),(485,378322711275020294),(493,1085494519158989007),(494,9445818463005751959728),(495,572014334193319983),(497,69827176079407),(498,9003096602489420095684),(502,13893091482),(503,140202162643134),(504,218256615145497),(511,122106193763040056371306546),(513,309516142059515587780902273028),(516,1148550410560045108),(519,123709689569425),(520,4685968424769251753998),(525,1098998720098902164),(529,69825900986415),(539,1031443076219510932),(541,9408965510005369061569),(543,8892393599154546573452),(545,2140020493476518051844),(546,29017724939481407440912404),(548,4685981958661636341798),(549,604181842524216008695037984820),(550,122060287959238),(552,9076834030941080535177),(553,9445818456959042101401),(560,9002979499001959817349),(562,69827377619015),(564,5152358509531216967696757092155416),(565,6913040391),(566,562985691710447648),(567,57181517660167),(570,1013430876934627518),(571,68725651234869),(573,132506789388328),(574,4132561619850535206916),(584,1567320846489067604),(585,495453140528185385),(586,1842001386330562566),(587,1031422182813761588),(588,9445881507354026614992),(589,9002984003701568512133),(590,4612190474917672091701),(591,31435797993665150559920133),(592,1842040971433844782),(593,140204713058519),(594,9445818456959042101453),(597,7933059301985063698456),(606,140204712829040),(608,896276805966422054),(614,140750441619496),(615,866596112242166784197556568142),(617,77380144857960215316136109),(623,13429734148748914237484),(628,33854018585813373099032620),(632,1153045214564909261),(642,9372085527150213128245),(643,2576168110887034289506732560728108),(644,9408924968811555586173),(645,77380144799410672119767247),(650,4612194985665198825513),(653,1144036364029141134),(656,572019279445303313),(661,61578758774869),(662,472933491915661332),(666,5354823561848324623229600619634694),(667,140754468757724),(668,1148513572759175208),(669,1148557009375428821),(671,73753072152125359902728340),(672,218256615088149),(673,105014568730665),(681,9445872508951534665768),(684,9445872500154771898583),(686,98531513050719486512644174),(693,4685981958661636366377),(700,463926289976598566),(702,572014334193737775),(705,17593863929863),(710,128108608659496),(711,132506789404712),(712,131957033566249),(713,9445881505704557863102),(714,128108541542441),(715,572019281995767849),(716,130300517253171),(719,1153054008711258152),(720,572019281996062765),(725,37480832969673354212917292),(726,69827176570927),(727,16980295765),(731,8892371100950303449128),(733,4169401045560368472089),(737,633902377437118297628939370537),(739,9076870067984168173734),(751,9003002018100078477460),(760,118209446576275),(763,9076838540037728886919),(766,5152341178370962201361577613508743),(778,77077913362518663212990504),(779,1013430326977044532),(783,572025878998425653),(788,1153054010859233433),(795,596756317982466026143079628840),(799,172883881487289813921330340642348712984601),(801,1148548762098712766),(813,16980549684),(815,16443547700),(816,16443416628),(826,314470018574778765169584701444),(827,140754468642868),(829,26105552900),(833,118761685901447),(836,792729751416569992),(844,1153060607929024727),(845,3689731649849979510788),(846,1819524076835168309),(847,140754468831452),(849,382841706414252057),(851,8389410875),(859,38388006967746843095203917),(865,1153061708313116862),(866,122106193677446371126640672),(876,72846340952475784269037701),(884,140202162528403),(885,216055242866692),(886,1144038014773264510),(887,9408830365177337749556),(888,213858904293420),(889,222652312633348),(890,3318039),(891,224851335888900),(892,74357940935341591244456059),(894,131951059804241),(895,3252489),(896,3350793),(897,1153060607929016473),(898,3837386693622905561120),(899,1139534415212847257),(900,68725651152941),(901,9408924972110560370878),(902,9003096605238333579460),(903,67103352950395507508256809),(905,3252501),(906,631425591586592153365460287678),(907,15436906601),(908,1130504672546816052),(910,3252503),(911,387356301359226901),(912,140754468831411),(913,3350807),(914,3099332256699643002901),(915,563005484933021741),(917,16108011625),(918,950360687451996212),(919,3350811),(920,1842018978516606982),(921,792713258406567976),(923,30225543850846280074174468),(924,4612172460519162650677),(925,3350817),(927,3252517),(928,106115624271921),(930,3252519),(931,572024230469156911),(932,4685932415214894252057),(933,216057927548972),(934,3320792278522472734741),(935,217707194990636),(936,1139528917520515124),(937,222105241501740),(938,224854020571180),(939,1436703261813415940),(940,1157494381789184064),(941,138003206561990),(942,562985691106353184),(944,106115355779112),(950,15089995133836673368108),(953,8117526774614708133940),(955,38388006963242141405921340),(957,3219781),(960,1824012829767278596),(962,572019281593229374),(964,3252551),(965,3318087),(967,38388006891179600975142974),(968,222657145061452),(969,217709342736460),(970,299481218131928194627409387387677661577260),(971,224307217989731),(972,216060880781411),(973,9408884439714182652111),(975,33854018585804027250196524),(976,3318097),(977,1148550411231920335),(979,1139543212379906212),(981,3318109),(983,222652782395396),(986,3318111),(987,9445872508950864920789),(989,15053110685878018850874),(991,572024229395554336),(992,77078319244939172101038119),(993,3252585),(994,9408979020803109322838),(996,3984965149812410720297),(997,132506252222648),(998,101165338525748),(1000,1010196855121254340687550840876),(1001,1108012516356276431),(1003,59380540940356),(1004,15301681193),(1006,562985690569449504),(1007,139103053717710),(1008,18135842856281025699545094),(1009,9408924972111030395086),(1010,4026966036),(1011,563017030543646797),(1013,9335137992517187502287),(1023,140754468831445),(1024,15101247573),(1035,1157557610485874752),(1037,8560320698773867495464),(1038,139102516609076),(1039,15101247700),(1040,572025878663061551),(1041,572019281996005417),(1042,12483657775),(1043,9003056068993060839629),(1045,981901830580764817),(1046,631425591254550755088939335804),(1047,5192853998652575074272923622055969),(1050,828746454008995975),(1051,4612122914325856264217),(1098,9335178533160573640852),(1100,69827377741886),(1101,73753035317191151981904020),(1102,46733271146521),(1103,571991791386394668),(1105,1071984270166614182),(1106,76473561182726933536538816),(1107,1153061708313116883),(1108,508942496181723153),(1109,8449599695888791928980),(1110,1148557009375371469),(1111,1148539965267435730),(1112,69827377725500),(1113,12953575596),(1114,495453140528439366),(1116,8302025742199402209332),(1117,77077913186856835860447377),(1118,3542202753600629358668),(1119,14967038078),(1120,140201424306321),(1121,120957957210257),(1122,574460400068223070638363279400),(1123,140204712927445),(1124,17114325164),(1125,119307280056404),(1127,119307280056406),(1128,69827377872990),(1129,3557064724),(1130,833201118925619224),(1131,69827377872958),(1132,1153060607123554452),(1133,562979093835259945),(1134,999903580679970948),(1135,15053106167432971141196),(1136,1819489987679658030),(1137,387322763301404676),(1139,17114587340),(1140,117108257234996),(1141,84122639433780),(1142,1153060609002873052),(1143,121504558719084),(1144,4685981960860726730799),(1145,3320765255823988736044),(1146,139100570148916),(1147,117110337593396),(1148,508963939410526255),(1149,69825901010991),(1150,1153060609606778932),(1151,990910129816936500),(1152,37783101318059662709833774),(1153,15301746793),(1156,105015844151461),(1157,140754468700371),(1158,12952436760),(1159,1148557009375387855),(1160,1080989265095893016),(1161,69823350833184),(1162,981903480318443653),(1163,1148557009375387838),(1164,571992889958408224),(1166,508966138500735024),(1167,123709488152729),(1168,69825498669118),(1169,9335052421375286984858),(1170,9335137992517187469517),(1171,572019281996005438),(1172,38386936975519726260879436),(1173,1085488469428805780),(1174,1841994790200295428),(1176,69823350849574),(1177,84122639843460),(1178,10268876934),(1181,33854018585810625662386222),(1182,9445881522749001547998),(1183,1148555360443424943),(1184,118479379406200023820910633),(1186,4026966052),(1187,36876001084429078507143212),(1188,534854476883373740126638669877),(1189,4169459613798752854093),(1190,16980336855),(1191,9335097462319832735908),(1192,4161183782),(1193,1144036364029116558),(1194,3837377660034230853670),(1195,139103255052384),(1196,69827377856604),(1197,69823350874150),(1198,1157564208629399648),(1201,2535603291679657116653693771825196),(1202,140204578291884),(1204,563017031214440493),(1205,572025879736623164),(1206,508960090515308561),(1208,218254266122244),(1209,140750441799847),(1210,17114579131),(1211,131956697178221),(1213,15053106176229601189969),(1214,8892402627796626964589),(1215,68727664648261),(1216,4612140935321771057205),(1217,1148540514956067020),(1218,58337459770249213264109617),(1219,46732801245209),(1221,4538191810746502094868),(1222,4612077877778820014104),(1223,495453140528119849),(1224,1153061708514386092),(1225,25994783133577488414113798),(1226,2109625644049685390797895442464806),(1227,42540468488702864658251884648648392744),(1228,382835108740366361),(1229,9335137995816192155860),(1230,120956547899525),(1231,549499084701319205),(1232,9408979014206577369281),(1233,1148553160883396798),(1235,13826097307),(1236,74357424381469331744301204),(1238,1040457422299242536),(1239,563017031214735452),(1240,29139205824517),(1241,14765695123),(1243,9445818454208719339668),(1244,1085481871016599694),(1245,8449599696438547390597),(1246,1148553160883421371),(1247,562985691710398512),(1248,5152266893807543788071336395907125),(1249,490925348289355796),(1251,1108007568621101269),(1252,563017031214342189),(1253,4649007398023202455628),(1254,572013781887393833),(1255,7969952822022145548340),(1256,55529364168745),(1257,8302025743849005637831),(1258,9002984003701568995476),(1259,572025876515299369),(1260,1135039062794535017),(1262,1080989269122424916),(1264,1085481871150817416),(1265,76473007717344430653481012),(1266,1098981124422664244),(1268,8523409190731657134287),(1269,1108004270018969747),(1270,4169450606598088564777),(1271,83572547723273),(1272,4686035998007666155573),(1275,572025875709927444),(1277,2576175536109455283082613892792364),(1278,65289926931160952604516414),(1279,139104395731128),(1281,9445746394417134690503),(1282,9335097462319832473640),(1283,70126146885084519554785332),(1284,563017031214735420),(1285,134705074340055),(1286,101166076862516),(1287,140750441873553),(1288,454910295165779973),(1290,38388006967750691788636218),(1291,13893091475),(1292,140202833797333),(1293,37782141835142058941251602),(1294,1787975784867209222),(1295,15435898921),(1297,46730921975813),(1298,2576145825548512420449066393706528),(1299,572025879736934494),(1300,124806919127092),(1301,14905541230836763238432),(1302,631421964366411451708906930366),(1303,140750441873471),(1305,8523726907),(1306,68726725288027),(1307,1080994217461973117),(1309,1153045214564819141),(1312,56631627399206),(1313,1139544861982818427),(1315,309517654397570906560058212428),(1316,6494006100305684603015),(1317,2535558723118196673837078000320516),(1318,131951059410985),(1319,130300651741276),(1320,1153045214161264733),(1322,959364588171853876),(1323,77380661402831873436532908),(1324,77380661294670157846200361),(1326,869299194036363304),(1327,16106987561),(1328,77077876478042664596930735),(1329,508963937866719277),(1330,9445881518899099713708),(1332,1824004580007124998),(1333,66498890031595289398247476),(1334,4169432557562009690129),(1335,37782621450487975322484740),(1336,9372080965826292457557),(1337,572025879736918108),(1338,4612194980714980483113),(1339,860234813532446741),(1340,860283745827127432),(1341,120957957185557),(1342,15053115174631689027616),(1343,4612172464368527310884),(1344,563012082338471968),(1345,8188084243),(1346,15302434957),(1347,21104030014091880470053096371689832492),(1348,1010193228048634083570570797104),(1349,436871705521192977),(1350,2231322579063310909998977780138028),(1351,4575067281746565644332),(1352,1026941675615436852),(1353,26642423812),(1354,106115221553215),(1355,495453140528414761),(1356,596753900130835802982527934599),(1357,1837530776884428881),(1358,139101174456372),(1359,74357498236005664011919492),(1360,9408924958911252963380),(1361,10000318516),(1362,132503634845736),(1363,69826371133531),(1364,8523227183),(1365,222105711403052),(1367,563009333156831302),(1369,119860458823823),(1370,2361457992901419450412),(1371,9335137965575863828625),(1372,60480052568105),(1373,140199410892852),(1374,123709353918617),(1375,3837206520499141812241),(1376,572025876515348512),(1377,990910129817288756),(1378,4686036006805034360880),(1379,572010485097603104),(1380,508942496047636512),(1381,8892375604549931081892),(1382,7674714809115245346856),(1383,14429610036),(1384,118761684983879),(1385,7933036797184355401780),(1386,53332421550148),(1387,563003285439782937),(1388,9372081014205542219836),(1389,508960089911697440),(1390,37480722248671019093557292),(1391,1085494518219399313),(1392,563003286044188704),(1393,1842018978986401800),(1394,68725584339004),(1395,468430990793490473),(1396,4648867771589467684908),(1397,117110337732660),(1398,1148550411231862937),(1399,9371513496330056687701),(1400,1148555359436914863),(1401,120960574431366),(1402,46731727372293),(1403,1153061709319692478),(1404,1108007568621101235),(1405,77380661380304522873405481),(1408,4685972947613352853567),(1409,15101231191),(1410,6789090951241762111528),(1411,307038449625372706996845379616),(1412,572024229395554366),(1413,139105000063189),(1414,56631627399209),(1415,16979255380),(1417,69825297129531),(1418,68725181653069),(1419,74357203047562045128589464),(1422,1819489987478298665),(1423,37782363340203724858834988),(1425,4648867771589669011500),(1426,118761685901510),(1427,292763115857453076),(1428,1004420927289540672),(1430,7121271971548870189150),(1431,9408965508355497582782),(1433,140203907358896),(1434,138003609223383),(1435,1139543212245393585),(1436,2535541387121168366561799740375044),(1437,1148539965200310470),(1438,4575283472122811891761),(1439,9445872497402301284404),(1441,314465183056012789434441646124),(1442,37480832969669508069965873),(1444,1148557009375502551),(1445,4648867771589668995111),(1446,9408974517205159870566),(1447,9335151509363248971948),(1448,932341889620869256),(1449,9408947495606255362220),(1450,508963387104108580),(1451,56631627472937),(1452,9408979020804720935127),(1454,73752887684684622807548052),(1455,9408979020803647135934),(1456,1153060609002873019),(1457,1139548160047939757),(1458,4612194960923569856553),(1459,47833386745877),(1460,382828510462550021),(1461,68725651284027),(1462,213859374194732),(1464,9445818456959444795598),(1465,1824027674583752780),(1466,1783495277937418316),(1467,1639378441399312433),(1468,1135029716073300092),(1469,68723839246372),(1470,65289853135177458309832745),(1471,972861642084860049),(1472,12913288357382778961998),(1473,468429892825489444),(1474,2515249074903823188992562502352900),(1475,70126220825214540153864254),(1476,14967038156),(1477,4612194982366664065072),(1478,73752924578173869939130501),(1479,563003284902903825),(1480,436895898266763281),(1481,132504104681649),(1482,1139548160517701811),(1483,1108007568553951303),(1484,8560329703775375245478),(1485,68725986992196),(1486,14832804046),(1487,118211393077393),(1488,1753240),(1489,633902378470248625024578281678),(1490,1040453574210543748),(1491,120960037585041),(1492,1144031413340717080),(1493,37782068084198409412861973),(1494,117110337847348),(1495,792728651904901160),(1496,101553901355201108105232400),(1497,1067478470777938068),(1498,126458736992446),(1500,55531041890309),(1501,563017030140936269),(1502,56629211316271),(1503,261234070107922436),(1504,468430992672694351),(1505,1035949974583173310),(1507,454914145603756037),(1509,8449577176787116400692),(1510,33853944789819433645621292),(1511,572010483352567833),(1512,7969858215092748853289),(1513,1108009218089877719),(1514,1139532216055480524),(1515,10402971780),(1516,4612194960922965811241),(1517,65289926931155452428795945),(1520,4169450606599229276177),(1523,972894629849669672),(1524,3689691126247949647876),(1525,572025878998425660),(1526,122059683774609),(1528,8449613206687674122437),(1529,8892375604550803234868),(1530,1139528367697559616),(1531,4630945797),(1532,101165338599557),(1533,140204712829121),(1534,50583239565337),(1535,9003002018649968648388),(1537,69219305198682468769243342),(1538,8449568142649289932933),(1539,1013427026496004244),(1540,689132115975733332),(1541,563000535318634528),(1542,52232909922324),(1543,122057670303886),(1544,75566940564456010818404530),(1545,9003002018649834406021),(1547,68723436593172),(1548,4575080794195117850661),(1549,4575080795294830805029),(1551,292763116058812448),(1552,1819489986874253350),(1553,9445881521099398504670),(1554,6577168443),(1555,140202162692249),(1557,9445881510652964102334),(1558,1148550411231813822),(1559,563003285440143392),(1560,1040450275608510599),(1561,468400752277233669),(1562,572025879065534511),(1563,8449622214436684669076),(1564,140203907473601),(1565,69823015378970),(1566,131407143362752),(1567,1153061709319610420),(1568,8523409192930747539609),(1569,1108004270019068111),(1571,9002984002601856114836),(1572,9408879927867479834831),(1573,436884902143926289),(1574,69827377741889),(1575,8486502191785355911302),(1578,9335137996365948010660),(1579,8523409190180357349429),(1580,572025878663061569),(1581,508960090515251217),(1582,9076798001593970188423),(1583,139102651064473),(1584,106115221553324),(1585,1112490274037334068),(1586,122059683774599),(1587,572025879736934462),(1588,15436669071),(1591,1013428677844263047),(1592,9408924967162288283820),(1593,1040453574210543826),(1595,14295408774),(1596,118757524668425),(1597,69823350931504),(1598,9408924972111030304961),(1599,405366852517306372),(1600,1108007568822436055),(1601,35738289020960),(1602,72846562326921515114274992),(1603,1085480221950484616),(1604,140204713058533),(1606,2597141),(1607,2576175538829759720132764454305838),(1608,9003096602489420021869),(1610,8449599695888791535749),(1611,508960088569397265),(1612,135254628827351),(1613,1067415241073754160),(1614,572010483352412177),(1616,118759605084305),(1617,1139548161054703709),(1618,126459138875433),(1619,1148550408010080308),(1620,9445881516150522314959),(1621,120960574341252),(1622,14228693133),(1623,9408839394920943468697),(1624,77380661434351572800413889),(1625,77078356138419077612617814),(1626,9999646744),(1628,1139543212715376833),(1630,106114751537294),(1632,8707894651364148551732),(1633,8449626711987856973876),(1634,1139534415010627648),(1635,563000534983090213),(1636,4058752127208774164559),(1637,14362148949),(1639,9335065929424986906676),(1640,572017632728326185),(1641,1148557009375518910),(1642,626473226744648405331644784657),(1643,572024230469492801),(1644,140202162618558),(1646,77078097870495646521802942),(1647,572025879535558743),(1648,68725986992148),(1649,139104597410011),(1650,72846562344937562890952871),(1651,314470925711986937148620578848),(1652,626470506440724837014913581108),(1653,8560329651540653170750),(1654,2292152472784079615701248995540996),(1656,1130524467044843668),(1657,1148544913069760644),(1658,16980295893),(1659,1153045214430691535),(1660,69825565777970),(1661,1139528367697231896),(1662,436884902009765913),(1663,9408875414920392736913),(1664,1139543211641413805),(1665,125357547167876),(1666,990910679573217428),(1667,139104395829441),(1668,68726255427661),(1669,1085494519158644788),(1670,55528894308372),(1671,1837521980522930254),(1672,68726725247027),(1673,139104396026081),(1674,1040455223410622617),(1677,9445872508401713119380),(1678,436900846203306001),(1679,56631627259945),(1680,1837535725022380082),(1681,454892702778163205),(1682,9335083949869669654580),(1683,140754468692020),(1684,564538440425052069116923682841),(1685,19647295310230786880356356),(1686,57181517258799),(1688,1148550411634647238),(1690,71335183677961896652873934),(1692,9445746397715199795397),(1694,68727664713805),(1695,13503584176538181550119),(1698,722988418703555085364703068164),(1699,14315123789751604518916),(1700,16107995241),(1701,32989308690452),(1703,14227931223),(1705,1139548161054703841),(1707,1153054010859307213),(1708,508963937866604583),(1709,2515298598550983041090666382344268),(1710,563017029805154349),(1711,10256777048638680662034),(1713,4686036000755103023157),(1716,38386900045993434027507756),(1717,53332622811168),(1720,885524789128048197636),(1723,138544975355924),(1724,16980353230),(1725,1819489987612450848),(1726,563017027993190445),(1727,454892702778335252),(1729,117111746887825),(1730,53332153114644),(1731,8191327264454321799303),(1732,60480052314153),(1733,1148550411634614491),(1736,38386567995586860351258648),(1737,4686022496006420889679),(1738,454899300049502253),(1739,574474001885821943895133003829),(1740,234200376172134404),(1741,8892371100950639321294),(1742,13503521126143398363185),(1743,1067476821644869837),(1745,572025878663061566),(1746,56628070391816),(1747,118761551495321),(1748,14765203603),(1750,9076870068535266394247),(1751,562985691710398505),(1752,9076838537839242788999),(1753,56629010014249),(1755,118759605084307),(1757,508960090381033489),(1759,28715419661567709145317420),(1760,1787975784061992985),(1762,1787996129121304626),(1764,345767763420896643920313983711795510304774),(1765,84122438606985),(1769,1842007985816510510),(1770,4685941425713019625513),(1771,387337607111032836),(1772,436884902143983641),(1773,4686036006805437218917),(1774,68726725238869),(1775,135802035404852),(1777,68723839246356),(1778,4685941425714160476201),(1779,37781145733483925388730393),(1783,69827377856572),(1784,572025879736934465),(1786,34156176249234388490338350),(1787,9113790571682171748500),(1788,118211795681433),(1789,2140061028622279057429),(1790,68723436593188),(1792,572024229798355023),(1793,123709488275664),(1795,1139544861982875868),(1796,4169459613796068098093),(1797,140203907358906),(1799,14899962046),(1801,563017030879060045),(1802,38388006891177951707627582),(1804,508942496182009897),(1805,68726725271643),(1806,4686036006805437251688),(1807,990910679573217413),(1809,563012080190865453),(1810,604186074354943536038498705433),(1811,4612122903329531928601),(1812,4575224926977527496773),(1813,30829748429675369062522886),(1814,238718270792998917),(1815,4612235519711716900941),(1817,14647183216718607884326),(1818,572019281995743291),(1820,1031445275444158597),(1821,4685711708045015556121),(1823,120959500714117),(1824,4685968415972957298692),(1826,4685981958661636603942),(1827,4575080794195117850668),(1828,1031444175731146949),(1831,631425591586592153364990525630),(1833,292768064666509353),(1836,9335115478367811158180),(1837,12819161141),(1838,508950741915131945),(1839,508963938873499696),(1841,972878684850552884),(1842,1243022086067363844),(1843,1842000836507639812),(1844,468412297619251205),(1845,172882053839338143530159276788530974892056),(1846,76170481055921719178928181),(1848,7895855035226115022873),(1849,52232909922372),(1852,292768064666279957),(1853,53882311630898),(1855,8744328710220390654032),(1857,1567320846489067599),(1858,4169459613796336648237),(1859,572019281391788079),(1862,120956010930228),(1863,563017030409134125),(1864,8275532637153315603952261388664876),(1865,891803995953307783),(1866,2576138397908276654113774499119148),(1867,15101305038),(1869,4161183751),(1870,76473561164703732423573598),(1872,68726725025851),(1873,549500184347164711),(1874,69822545518633),(1875,69827176546369),(1883,1245271),(1886,4575224925327924510740),(1893,9445872499604612448308),(1895,46732801286149),(1897,140750441873580),(1903,8523595835),(1909,132506252427473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b043aa86691a41 0x8cc18b8319063a 0x29d41508bd916ca 0x193424b40458cca) (w 0x46439e8d448113 0x213208dc0e30cf6 0x5e46b840298052 0x43c0098d7082f3)) (q (w 0x9c40888b551b4a 0x5a41fe8b38832b 0x36940ca810f0026 0x656138811116aa) (w 0x81e273813902bd 0x8de0ec80551811 0x762158c2d51c65 0x121c1b242bf98f2))) (q (q (w 0xcac152842d1afe 0x2162001c00301aa 0x334c42c42a59966 0xbde0328029143e) (w 0x1c9a17ccc8910b1 0x30c422437b8616 0x238c3bc800286fb 0xf40ea817516da)) (q (w 0xe7678da5035a 0x33921d6c9171115 0x18e4413816b0b6a 0x1440e8858b073e) (w 0x1c5432187c107b6 0x334c5bc88851346 0x1a9400183ad0bce 0xce418b802900ca)))) (q (q (q (w 0x110a0b5c6650882 0x34344aa8d9501aa 0x64a06ac2a11d9e 0x5ac06d8167164e) (w 0xc7418c806501aa 0x243c61f898281ab 0x21640b5c6c916be 0xc5c01482f701aa)) (q (w 0x236c1d58bcc81ab 0xa844c087391736 0xee65b68d4685ef 0x4c1dc830b198d) (w 0xf066d281ad03aa 0x12245cd84df0d29 0x13fc748850287ab 0x1f1c1ea833d185e))) (q (q (w 0xc7418c8b6d0eaa 0x321c46043d98912 0x393c1f0c7f7194e 0x19a410b81db00aa) (w 0xc2c6ae83810d2a 0xce418b83c107b2 0x35417b86870912 0xa42ff8319063a)) (q (w 0x15e44ca43c180ca 0x6b45ab85191482 0x76c002806087d3 0x1a54619852f01be) (w 0x122421583491736 0x37a002c7110df6 0x30342928e691506 0x23cc5238ad50cda))))) (q (q (q (q (w 0xcf427f8503079a 0xc645b68711000a 0x166848489063a 0x122422083c106f6) (w 0xc6418e80d505ee 0x18603280290bfe 0x33f428f830b07b1 0xbdc22080610036)) (q (w 0x17fc18c831d01aa 0x1c52030c0650052 0x19a43528855117e 0x15fc2c283d91aba) (w 0x354343848900c2 0x19418b80290bfe 0x5d45df40618672 0x4c18e83190006))) (q (q (w 0x36942bf81ad03aa 0x1d2c4a083b88007 0x1f1206ac31d0632 0x4c00180d50af2) (w 0x15fc6d281ad03aa 0x1a9410182a510b2 0x19418b80290bfe 0x6c002400380c2)) (q (w 0xc7417b83d90a3e 0x22ea002c0170632 0x329c0ea8abb0346 0xe0434a87f3042e) (w 0x5c002820b0616 0xbdc2448061062e 0x17fc18c831d0006 0x1e0a002c0650052)))) (q (q (q (w 0x7c1d583651cce 0x33f46708b9b0d2a 0x142c283d90616 0xc74001848905ee) (w 0x19401485ff0632 0x30c57b88488007 0xc5c2ff86a50eb2 0x160148203109e)) (q (w 0x2ff447140618006 0x3561958ecf007a 0x74c24e82b70855 0xcac46d844301aa) (w 0x122476782a104ea 0x1a54619847c81ab 0x76e244842b1736 0x7540c3c32f030d))) (q (q (w 0x76e0ed82e91696 0xa967348c33085d 0x19bc297807915d1 0x1a4c5cd86950c62) (w 0x323406f432f8912 0xba467080c1061e 0x76c28f801b065e 0x37e24482a501aa)) (q (w 0x1a541d58757064d 0x122415281db9736 0x133a197c1fb03fa 0x1ed41b28391162a) (w 0xc9c3b787750ef6 0xcf610d8ddd0852 0x7f424482a5065e 0x16a453f432f83f6)))))) (q (q (q (q (q (w 0x122406f832f02ee 0x1a5400f847c81bf 0x5de2448ce11736 0x238a0c3c585030d) (w 0x3384060803d0232 0x3545a5818703a6 0x37c2c2817705d2 0x8400a81d2830f)) (q (w 0x10bc008804a802b 0x61c55a81a5002a 0x354244817705d2 0x76a008c0df0b0a) (w 0x1942c284890d4a 0x110424486a5067a 0x7ec0fe80650b0a 0x338400f8b9a802b))) (q (q (w 0x37c00880150043 0xa42ff86a50882 0x46030800300ca 0x5642289751c15) (w 0x12ec00a843b0e29 0x4445f48b1509fa 0x11f4087868f0cd2 0x122418b80290bfe)) (q (w 0x5c2c2857f0d0e 0x1946c28075003e 0xc9c03d8770802b 0x7c00a81fd03f6) (w 0x444278d8500ea 0xe352800300c2 0x1c542e68a9710f1 0x46334862f0d8e)))) (q (q (q (w 0x1a4c348848d1799 0xe00188508097 0x1b3c33284d90719 0x32b421f4061985a) (w 0x18b4148883a81bf 0x61e2de840d0b2a 0xc5c42780610051 0x136422d859283a7)) (q (w 0x65c16241db8d9e 0x211442182e70466 0x330c0cb80de83f7 0xb9406fc5bd0b2a) (w 0x7ec148862d06a2 0x192431c806503b6 0x103436185e70c9a 0x1b0433f839f0b7a))) (q (q (w 0x13643328a57185a 0xa4367804d109e 0x19428f818683b7 0xe7c36185e714ae) (w 0x136433286c10cfe 0x30b4367804d109e 0x74a0c3c1db0052 0x287a001c003009a)) (q (w 0x15cc014806505b6 0x36cc1d641d3909e 0xa442c8cd302d6 0x7820b5c0650006) (w 0x12241528da5007a 0xf845678dca83b7 0x321a0f0c80f0fee 0x1fbc1028ca7024a))))) (q (q (q (q (w 0x118c1c2839f196a 0x192c33f844f08aa 0x312c0ed81e10e2a 0xce433280291bb2) (w 0xd0c0b583090d0e 0x33720b5c00300ca 0x263c57385cd06ee 0x5ac42841e18cca)) (q (w 0x2d34361416b89da 0x1d642768b5f03c2 0x19401485ff0d4a 0x9d4195844283f7) (w 0x2fca0fec48912a2 0x19fc00d839f01be 0x1b0440785ed0c92 0x1b44638802f0d86))) (q (q (w 0x19940148065108a 0x37c385883a81bf 0xa3c24482a503fa 0xa42ff86a503c2) (w 0x5ac0fd8065002e 0x7f4147416b8006 0x21020f0cecf1b66 0x13b40b542918186)) (q (w 0x5541db89b882d7 0x263c42a42a58972 0x1945ac8c230b9a 0x13b401486c90cf2) (w 0x81e10382a485b7 0xa960e880510a85 0x1fbc0af82070ddd 0xa44648335196a)))) (q (q (q (w 0xb6c42c83091896 0xc03283431bb2 0x21f20afc16b09da 0x2142103cafb0d92) (w 0xa04445415f82be 0x732140c0651b66 0xa042f3893d105a 0x17fc35287590cca)) (q (w 0x17344c741cd8052 0x243442c884516b2 0x2d2419888488503 0xa403282810036) (w 0x5c01481cd04b6 0xcc442241cd89da 0x76c08c8ce084b7 0x229c58b41199b4a))) (q (q (w 0x20ec33286d1005e 0xa408c825b0bce 0x4660328003039a 0x78408c83311651) (w 0xa42ff86a5039a 0x57c032816b0006 0x213c014815f0522 0x1b244c84119802e)) (q (w 0xc2c42c884f0052 0x82c00b80030686 0x7340fd415f8232 0x236a0b5c017109e) (w 0x86c34741cd8542 0x1c5406f41db8d26 0x1a1c014884f18e2 0x232442784ed01bf))))))) (q (q (q (q (q (q (w 0x18c433482d7035a 0x5ac24481cd03b6 0x57c08c820b0006 0x213c1488065002e) (w 0x46600b802902be 0x4640afc3750051 0x136427881ea83c3 0xdac1ee839e83d7)) (q (w 0x24240cf84d3044e 0x116c1738033058a 0xa4c326868103d6 0x179c6c582a51846) (w 0x18442a84d90d9e 0x1b3c2e181e1137e 0x19408c83390052 0x20ec030cccb0006))) (q (q (w 0x46403081870662 0x1f64057885880c3 0x192057c0650052 0x34f45e64119943e) (w 0x8b431881879a22 0x1440d181c105ae 0x192028c5ff03a2 0xc2c02841e18fb2)) (q (w 0x68c42c82eb0912 0x4640f081d11912 0x161400180290686 0x146032806110a2) (w 0x4660328a1f00c1 0x25440d181d10fb1 0x46403280610006 0x16d409141e18052)))) (q (q (q (w 0x48e2f380a11076 0x6c0f5c02f1019 0xa422081231086 0x48e03285850ae6) (w 0x68c386859905ad 0xd6c3ec81d10cbe 0x213c10180750912 0x14408c81e10246)) (q (w 0x184001802910a2 0x1340e9400380ca 0x2ec2001c00300c2 0x1f1c1ea8341185e) (w 0x2dac3a986f10f42 0xbe401440518912 0x466276823280c3 0x22041d68a771a19))) (q (q (w 0x19400b80290232 0x222c68f88848233 0x19401481190d92 0x18601480610812) (w 0x1f5208ccc890051 0x2ae428c85e3067e 0x6b408c886d16ae 0x994030886f10b2)) (q (w 0xa42ff86a504b2 0x18600b80650006 0x81c030800502d5 0x2ba2002c0650052) (w 0x9d40fe823105ee 0x18624487091d9e 0x96402883e910a9 0xc244870904de))))) (q (q (q (q (w 0x46603280290bfe 0x5ae31882a7030d 0xb5c5748b2301f5 0x1c240d68d2d02d6) (w 0xdf401440fb8912 0x34b41f480fa830f 0x1a9408c884f030e 0x19400180290bfe)) (q (w 0x13b400840fb802e 0xc5c18c833b0096 0x210413286650d0e 0xa9c58f816a8023) (w 0x263c57382d707a6 0x99469681ad0022 0x30c69683e91082 0x1407d887910d6))) (q (q (w 0xc01485ff002e 0x3224445400580ca 0x9bc12c80508023 0x61c025c4890e12) (w 0x17fc2c28ca50022 0x19401480030afe 0x11f468882d680a3 0x361403a8015003e)) (q (w 0x12c0288015909e 0x214400884890e12 0x15fc2c281cf194a 0xa42ff8065000a) (w 0x179c0cc40058006 0x213c00288590052 0xfcc6424011802e 0x12ec27184fd073e)))) (q (q (q (w 0x33840108e64803f 0x1d3c28f87131a52 0x5c12c804b16d6 0x1a3a010c4890e12) (w 0x7c2cd80df0cd2 0xf6c1528d0b0142 0x179c2a782570b16 0x844278489000a)) (q (w 0xc00886a500c2 0x5c01485ff00ca 0x1460f58842803f 0x6c03ac90d1075) (w 0x1a940308021003e 0xc01485ff00ca 0x464288011002e 0x5e00880af0009))) (q (q (w 0x7e4a882311645 0x5dc00f81230029 0x5c24487090096 0x1401485ff0d4a) (w 0xc00881cf0b0a 0x57c002c85100ca 0x46002804d109e 0xa400182570a11)) (q (w 0x1440080050022 0xc246f34003909a 0xa72002c31d0632 0x1d3a008caa100da) (w 0x312c181831d0562 0x5a43ee826f0702 0x5e6138002802b 0x59c18383010325)))))) (q (q (q (q (q (w 0x215440285bb177a 0x7e150885710a2 0xe7a025c0171076 0x6a458583bd0bf2) (w 0x19e43a8839b0dde 0xc5c3638061896a 0x19e466a87ef0cca 0x19642b80030cb2)) (q (w 0xea45b187d710a5 0x174459789cb1192 0x22942cd860b0b9a 0x1404281847f08ce) (w 0x196433c84410d4a 0xa036c8570006 0x10c4692406180c2 0x18459788c916c6))) (q (q (w 0x22d42ad88530a2e 0x11541bb806d0c0e 0x1fbc0328dd9115e 0x21544028cd502ce) (w 0x19e420c866510ae 0x1b9402580030cb2 0x2144276872b002e 0x1bc006404b9076)) (q (w 0xf9c59d406180d2 0x19940018ba3127a 0x2b0a032c6a5117e 0x2e044bb83c91c92) (w 0x140c280860b08fe 0x215c22080030d4a 0x6441cd8a5480db 0x1ed4036897b10a6)))) (q (q (q (w 0x17344b48aab0eaa 0x1b04361864d0cd2 0x199400183170632 0x216410a86a5117e) (w 0xe3c058406d90ae 0x325c12b87ef08aa 0x22fc032806d1bb2 0x215c402801f02ce)) (q (w 0xc20c86650d4a 0x1cac00b804b05ea 0x14ea00fc83b10a2 0x12e456890f17aa) (w 0x1a40378bd70299 0xa6464384b30106 0x1b600b880480cb 0x26c4068840310a9))) (q (q (w 0x2be0b388591bc6 0x34406b81170805 0x2bc43c887d1bc6 0x1b400f80030096) (w 0x2c61b68614815f 0x7c06fc4a310b1 0x64423d81f281f7 0x18dc2598a908233)) (q (w 0xc0d48419073e 0x1c14235810a8247 0x34058871710a6 0x2b3c09183c918ba) (w 0x106433284410d4a 0x21540b385ff0006 0x2bc036801f01f6 0x286400140af90a2))))) (q (q (q (q (w 0x1064657401f803e 0x2d42058c8050006 0x115207dc06f00fa 0x1994198810b976a) (w 0x7e00f80030832 0x2e9462487df1825 0x48e32c841908b2 0x1fa414684b515e5)) (q (w 0x202c408880319aa 0x53600186590cf2 0xf0c3f78af114f5 0x20ec0b38cd51362) (w 0x215c00186590cf2 0x57e00187df003e 0x57c0b5c38508a9 0x48c0a684190cca))) (q (q (w 0x48e428801f0006 0x2984532820b01c1 0x200c5bd83090fca 0x1b9400184251026) (w 0x1cdc3348a08829b 0x35c3ae815f8e2a 0xc246f18167062e 0x216441d8b7b1c4e)) (q (w 0x199400f814d10ae 0xbfa0bbc123002e 0xc5c0af4187822e 0x2984532820b030e) (w 0x2dec1848de301ae 0x5dc43d884110fa 0x7c3328017029a 0x34d2091c1230dca)))) (q (q (q (w 0x32c491839f0b7e 0x147433c87df1822 0x151411181f0829b 0x30441578209031a) (w 0x17d435d82e3001a 0x11542b484590716 0x19944a881a3115e 0xc32e89ad0832)) (q (w 0x1b944cb83170a3a 0x352428e879b029a 0x106433281230ae6 0x32c2091c003003e) (w 0x19940b5414d8d9a 0x5ae001841902bf 0x6a40068087073d 0x19946d886e9173a))) (q (q (w 0x7c0b580030832 0x11645d241238246 0x33cc0d4891482ef 0x106422b89e90006) (w 0x48e0018123003e 0xe7a0c6cb070a05 0x2e74561800d06d2 0x19946d88acf0352)) (q (w 0xc091801f0832 0xc00f841902be 0x2be057883a803f 0x2be05780c3003d) (w 0x378a091c04b10b1 0x3864018b7b01c2 0x33c18b8cf10e29 0x378c71384b3076a)))))))) (q (q (q (q (q (q (q (w 0xe7c2de883b0c4e 0x37c0b580e10352 0x7742c7804b084a 0x82c5528003184e) (w 0x179c33289bd0412 0x37e057801f06ae 0x61c18e8319177d 0xc245bd87e5003a)) (q (w 0x37c43e828f1016 0xd5c4de82090416 0x2bc2a785e7184e 0x12c2ff86650d4a) (w 0xe7a025c003003e 0x2954328879b062a 0x8240c4839b0352 0x179c2c78357137a))) (q (q (w 0x7c332804b015e 0x3fc64a404b8006 0x12c36782dc815f 0x200a00fc003003e) (w 0x2b22022c811008a 0x42a025c30902ce 0x10643328db3062e 0x37e42a801f0006)) (q (w 0x2bca070c65d1719 0x33543f7810b9b62 0x19e432c87df1076 0x5ac20c866510b2) (w 0x37c00f800314be 0x57c0a6885882bf 0x214442b80df0006 0x114025883a829b)))) (q (q (q (w 0x5c0a686870dca 0x42a022c01f14be 0x214a025c6650832 0x293407f8c951716) (w 0x36c4025800d0dfa 0x19940228b9d0dd2 0x297c0b5814d0832 0x11606f801f0006)) (q (w 0x32002c0051b5d 0x1442386e9010e 0x2e740d48db1073e 0x19940b580451022) (w 0x7c00180df0832 0x116428814d002e 0x20ea025c0030246 0x2c4061801f000a))) (q (q (w 0x2072022c0450096 0x2164613804b85ce 0x21e022801f0006 0x110400d89a110b1) (w 0x114043801f121a 0xe6c10286c0810f 0x20ec1388dd9062e 0x1b408a82e710ae)) (q (w 0x11433280030dca 0x1b600f80870d0e 0x2b0c4e583c91c91 0x140c280847f0906) (w 0x2c600186a50882 0x2c437e8d8319b1 0x2a04001839b0352 0x330c07340b18662))))) (q (q (q (q (w 0x25c724839f0a3a 0x11540b083ef18d2 0x30e33084190cca 0x201400d80b110ad) (w 0x2c600f802f0882 0x1fbc0d483310185 0x201400d80b102ca 0x7c220806d005e)) (q (w 0x1b60438003008a 0x2c63308aa108c1 0x37e1378abf1895 0x36c422a8cff0185) (w 0x199465380b1001a 0x2c60d48acf0832 0xc5c50f82050e29 0x2c43f78c4b01be))) (q (q (w 0xc173883b0736 0x201400d806d0d0e 0x21c02280170882 0x2e5c52c4087803e) (w 0x2d4c6858a1f10aa 0x201400d80870da2 0x1994220806d002e 0x11400f80030832)) (q (w 0x13b40018a1910a2 0x7e72488aa802f 0x106422c88e9188d 0x317c43e40458cc2) (w 0xe643ec406d8612 0x39409d4087943e 0x20400682090842 0x2ec05e899d0136)))) (q (q (q (w 0x2162040c295012a 0x140c04dc489129a 0x2b436e8a0e8163 0x13cc673883b129a) (w 0x30e42b801710b6 0x1bf4061809b09fd 0x215c56d839f0162 0x58472d80528137)) (q (w 0x3c40068387013e 0x36a4056806b024e 0x11fc25d8ce71076 0x216c56d85030a02) (w 0x22cc5f64053802e 0x12ec673883b03da 0x27e039801710b6 0x11fc51580811075))) (q (q (w 0x1bf4039809f09fe 0xf243c8805307e6 0x215c56d809b073a 0x201400b885b158e) (w 0x2a4c5ba4053909a 0x1402040c01710b6 0xf4040896d19da 0x2b6c563811f1446)) (q (w 0x213442d885701b6 0x14e0298081802e 0xbac51985cf036d 0x1f94531831103fe) (w 0x49c06789350076 0x11fc2448da900d6 0x1dac5ba87450a06 0x339c41d80ad16e6)))))) (q (q (q (q (q (w 0xee00b885b0742 0x1bf403980831599 0x339c41d803b07e6 0x5c42d88570742) (w 0xa54515883a8077 0x1cc0418791017a 0x14041f986fd07ea 0x2044028ac70076)) (q (w 0x5c426885b10ae 0x167a01dc0530742 0x1b145a140538dae 0x30643f240818f22) (w 0xc6c053409b91a6 0x2acc05d409f9582 0x1b5c14d40b1990e 0xd1455488e0817b))) (q (q (w 0x14c41d831f068e 0x1224243885916e6 0x30e00b885b0a06 0x1c74150831f1abd) (w 0x5c42d844116ea 0x1cc14c80b081bf 0x253406f83fb0fde 0xcac1f9811d10b2)) (q (w 0x37e40280c309ea 0x2c5423b83e311e5 0x14c42c866b009e 0x30c27a80df1076) (w 0x5c42d8ac7098a 0x9ac60f40c3900a 0x2c4c2808d6b0102 0x1cc14c8c868103)))) (q (q (q (w 0xf241fb839f0fde 0x14c41d894d0102 0x140427f848910b2 0x2b1c2ff88050186) (w 0x1bda040c01710b6 0x30e42d8a7d020a 0x36c06184f50855 0xf0c1fb87928187)) (q (w 0x30c6b5850107e2 0x36c08f8a23007a 0x213442d8ac70102 0x2c201dc03b002e) (w 0x20614c8c87050e 0x2c61a08c9b0d3d 0x53c061c13500d5 0x1d0430840df824e))) (q (q (w 0xc9411f86b481cf 0x57208ec09b0217 0x1c7c3f240c38186 0x11fc27d80b1063e) (w 0x20437188570882 0x216c4f88859129a 0xce40b487ef00e6 0x10aa058c4f3002e)) (q (w 0x2c418f81238e3e 0x5c42d88050882 0x26c06780de8163 0x13dc2448edf0216) (w 0x2b400b885b08fe 0x1ab407340df9076 0x2fdc37540e7862e 0x357c38f871b085e))))) (q (q (q (q (w 0x4ee19582a11d36 0x4dc42b8aa5069d 0x4ec18b815d01ce 0x216c22084bb09f2) (w 0x37c41d80ad002e 0x40a0a6c8050162 0x1cc14a80bb0122 0xfcc41d80ad0dfa)) (q (w 0x14c596885880e7 0x53427e8073052e 0x2c441d80ad01be 0xec00b885b100a) (w 0x122476f811c80e7 0x216c21580b189ee 0x5c039816701b6 0x2adc459403b8076))) (q (q (w 0x27fc05e808103ce 0x2132039c295129a 0x262c35a403b8076 0x5c42d40bb8d5e) (w 0x14dc3338dc8817b 0x5c371872b10b2 0x381c62a40df8ae6 0x1c5c42c86570b66)) (q (w 0x13dc05d41038ae6 0x38ac554823b068e 0xc0406f81030a9e 0x11fc3f281730426) (w 0x3a6c09d871f1b22 0x2f418f89f112b6 0xce401d84f30882 0x95c489885a8177)))) (q (q (q (w 0x47c0b9805503f2 0x36c0b3899905c6 0x5c19c80bb022a 0x20ec150803b0ae6) (w 0x82409b824a8177 0x22cc14a827d02fe 0x14740568a0518c2 0x1224517813a81bf)) (q (w 0x199c06f88590dba 0x20143958d49015a 0x15cc27980170882 0x122454a813a81bf) (w 0x2014056805310b2 0x110405d80df052e 0x2fdc21640538076 0x14b434d40bb81b6))) (q (q (w 0x14c06d89990176 0xee42682a10076 0x215c52686fd0c21 0x17602e8e4680a7) (w 0x15c405dc24912a5 0xaf40ba831081bf 0x36cc0be41038576 0x2c433983230f7e)) (q (w 0x120424482a10136 0x582058cea5090e 0x25c5d3839f09d6 0x35e204bc94d1186) (w 0x383a04bc097173e 0x10b208ec39f0976 0x1c7c4708d0d0f02 0x3a94767831f1ca6))))))) (q (q (q (q (q (q (w 0x37d40be414d890e 0x2f8435485cf0baa 0x25c52687ef00a6 0xc5c191809b019e) (w 0x122442c84810542 0x121c220814d10ae 0x57600b885b1d4a 0x1c7a058cd0d0161)) (q (w 0x11040a680b102ba 0x214a0aec01710b6 0x32e42cd85b30f92 0x20ec058842702ba) (w 0x11fc2448859029a 0x2c600b885b0882 0xc7c7298e9b1a55 0x2c04029414d9d4a))) (q (q (w 0x39146e240538dfa 0x168c33589af16e6 0x256434e8bab0e9e 0x25c42c88b1009e) (w 0xc8c21580cf00a6 0x2c442b82a1062e 0x14e00b885b1d4a 0x234c21781c71511)) (q (w 0x1c7c49087850dee 0x215c0298e9b12a2 0x216c058832b0882 0xfb2029cecf002e) (w 0x341c03b839f026e 0x15c06e4077929a 0x13c06a8bab056e 0x10ac03b88591162)))) (q (q (q (w 0x3a9422083170646 0x14c2ff814d1076 0x5c42d80b10656 0x110405881231d9e) (w 0x306c15e40538076 0x14c42640578576 0x2c63268b94812f 0x151206ac2350f3d)) (q (w 0x13ac5f840dd8b1a 0x162c2d98e248247 0x2fe4006415d8a3a 0xc7c4fe415f906a) (w 0x355c3f5839e82d7 0x2dc20bac6d509b6 0xf1a0bec7a30d9e 0x5fe20f8bd30c82))) (q (q (w 0x24942ac850b073d 0x122442441878daa 0x22cc14241999082 0x9fc34441c79a02) (w 0x223c2448864839f 0x74e131861083a3 0xd520eeca7110d1 0x325400641e1865a)) (q (w 0x38fc2ef41e798ee 0x320f5cc77001a 0x10643338db1135a 0x7ee3338db083db) (w 0x7f626884d71805 0xe142b383eb08a9 0x1b6c09f42058cce 0x116c620413f88b6))))) (q (q (q (q (w 0x8e46ac8410840f 0x23e4546421b864a 0xc14186874e8447 0x38607c80e0844f) (w 0x4b409580e500d5 0x26a42108b7e81f3 0x8d622d8c6e8467 0x8e60e782fd0411)) (q (w 0x8e4145818b0455 0xa24769407d80fa 0x1a8c5df418b86b2 0x136c18b8bc28457) (w 0x926084837e8473 0x12fc5b98a9b0d6d 0x32e06582728497 0x37628e865d01b9))) (q (q (w 0x6a40be425b8b36 0x1ac093417d8952 0xdb46fb824c84c7 0x944724424d8cba) (w 0x147432e824d033a 0xc46788894849b 0x2592132c153135a 0x17cc47986c7045a)) (q (w 0x24aa135c6630792 0x9be5998c39173a 0x4a2139c4b51185 0xa242e440c38186) (w 0x37ba13fc1f90a8a 0x17dc0f3425b84b6 0x12d411089b3003e 0x94428e858d140a)))) (q (q (q (w 0xa541aa41e78cce 0x52c45984b30116 0x1b74065889b029e 0x163420c866703ce) (w 0x22e32e851d135a 0x1d0c0ff81b705d5 0x4143b186eb0622 0x340a065c2130cf6)) (q (w 0x8fc10d414b84ca 0x364c3c8421b8542 0x16743a9848b0906 0x996335830514e6) (w 0x256c4898aa90281 0xaea140c167063e 0x2a4c39442859cf2 0xc8c17984bf0266))) (q (q (w 0x251400e86731dbe 0x4ce15082bb01a2 0x745df82170761 0x85e15089450576) (w 0x289a145c20f1c11 0x1314357424b8496 0x4cc6f3428f8baa 0xa4e02988688523)) (q (w 0x33d214ec05310c9 0x2fec41f42af802e 0x20fa158c01710e6 0x4140a642b7814a) (w 0xaf660b8bbe829b 0x21ca16dccc510cd 0x1743f042b7856e 0xb4616882ba85c7)))))) (q (q (q (q (q (w 0x2e92179c1fb0019 0x12a422b84191c3e 0x2ecc46c42f589b6 0x1e9c36b84b50ffe) (w 0x5d64a6817485ef 0x5c43742f9895e 0x14c43a42fd911a 0xbfe001886910fe)) (q (w 0xe0a18ac1a10075 0x244c0828e9b045e 0x45c150831f12b6 0x82409e8d9a8633) (w 0x14742db83a5173a 0x195c0ae432787b6 0x224c00b887282bb 0xcb602988628657))) (q (q (w 0xc9a197c05310cd 0x1b6c16e43278cce 0xb5a19dc83b066b 0x20fa19ecb231c56) (w 0x21fa19fc84b002e 0x5f21a1c86b002e 0x285c1cf417d89c2 0x1a40378251001a)) (q (w 0xc14099406f83e6 0xd261808d4a83e7 0xc7c74d8d2b0509 0x34406b82a107be) (w 0xa845de8bbe850b 0xc344e182d086a3 0x1f9410988d285a3 0xd9618f871e86af)))) (q (q (q (w 0x836183820d18f5 0xc1e19187251bf9 0xf2a1b4c5d90fa1 0x378c4a28e9b06ca) (w 0x30aa1b2c309063e 0xa9636780c9054a 0x391c4a281850fc9 0x30920c2c74f0e7e)) (q (w 0x3a6c0db87430f32 0xdae191813312a2 0x6dc3a187990c69 0xa8c19189511d36) (w 0x2b720c2c1850ce6 0x19c4262860d07f2 0xf8c0858aa90436 0x22f2151c1850bae))) (q (q (w 0x86c3068e5f074e 0x19c435a85d71552 0xa8c10dc5ad064a 0x32a0c2c1850bae) (w 0x1f9469180571d36 0x254202bc2a111a6 0xc8c5df41438286 0x15c06b80d10286)) (q (w 0x23608b808c8547 0xae2151c2a30309 0x18cc15a4375933e 0xade15b886a856b) (w 0x74a1bdc2db10bd 0xc4415d41d387fa 0x24843c886310ed6 0xdf60ff87850e8e))))) (q (q (q (q (w 0x18cc35784f9093d 0x18a1c1cd230c62 0x13e437f811f0b06 0x1db454d406396ea) (w 0x1abc31886710576 0x8c4308838300c6 0x74c4a581ff06fa 0xfc12040638bae)) (q (w 0x45c0c68b770082 0xe5c29887cf092a 0x24843a6862f0f22 0x175c4a587850e8e) (w 0x1aac046403f81b6 0x1dac15a831106ea 0x2a9c06d87910e9a 0x8c4306861107ea))) (q (q (w 0x7fc4a58063007e 0xa8c2eb821b0bae 0xac4014403f830a 0xfe01f85ff10b6) (w 0x10618f814112b5 0xc7c0a140638692 0x18e03180d701a2 0x230a046c3490325)) (q (w 0x335425a87f30376 0x5c33c86590283 0x234067885b0052 0x21aa046c5ff02ce) (w 0x216c0148017118e 0x23617e85ff011a 0x616443801710d9 0x18e031808d0655)))) (q (q (q (w 0x1964463814110d5 0x216c01480170cf2 0x18fc3a34029819e 0x3a1c19086111cbe) (w 0x23613088f10bae 0x18d20a0c1670429 0x1e7420083950f76 0x348c2938a930dee)) (q (w 0x39620c6c3a70542 0x6120c9c58d0a3a 0x5cc2cd8193031a 0x234c454860d0c22) (w 0xc7411f8e9b020a 0xcac0a0826103fe 0x23417e832b0052 0xa62ff803f00c6))) (q (q (w 0xfe02b836b0135 0x210c43680730fe9 0x32c4d8818102ca 0x5cc3d3803f0362) (w 0x20ea01fc8d30fca 0x15e4a2817305ee 0x33c0a183231c8e 0x215401f80d101ae)) (q (w 0x15a031c02910ae 0x6c400387690622 0x35c068806303fe 0x215442b803f019e) (w 0x1e42c884d0052 0x1c06d803f10b1 0x1e014885710aa 0x21da01fc20110a1))))))))) (q (q (q (q (q (q (q (q (w 0x32c5dc88430746 0x22744c3815d0212 0x216442a803f06f6 0xa442b8007056e) (w 0xfe05e884e800f 0x99c0ba4007800e 0x213c42b885910a2 0x1e00380290e92)) (q (w 0xa643880171121 0x17f2003c007007d 0x26cc0f581ed0716 0x240c32c851d096a) (w 0x199c00b85730076 0x216202bc8590bfe 0x15c42b883b062a 0x4ca02bc855000e))) (q (q (w 0x15e02b82810602 0xc6474d83491b91 0x240c28e831f12b6 0x5c2b985ff0b02) (w 0x2144052883b0cce 0x18c0ba885680c7 0x18e42c885104ce 0x365c0d184bb170d)) (q (w 0x18a039c31f12b6 0x216c003885500ae 0x1e75b884f002e 0x71c0a981e70295) (w 0x196425a883b087a 0x36c426820d0832 0x5c42d8357019e 0x2e8442c800710aa)))) (q (q (q (w 0x1bcc1ff8ede800f 0x215c0828e4705c6 0xaec42981730f4e 0x3a9468688d30212) (w 0x7ea02bc2a11c5a 0xefc0f583730246 0x54c2ef89b30062 0x196402b80cf096a)) (q (w 0xc600b885b0832 0x14c4c381cb1c75 0x2944288031109a 0x216c00388551076) (w 0x38b40a64031802e 0x216c01880578542 0x882018c007002e 0x22cc2ef81530506))) (q (q (w 0x213441d8659096a 0xd5c06780db00ae 0xc4003820b05ca 0x2e8442c801710b6) (w 0x85c145805c800f 0xa841ef85cf1466 0xc40d088568063 0x216c2a7883b06f2)) (q (w 0x1c427803b002e 0x15e1018b0e8063 0xcdc42d40318062 0x1c01882af0afe) (w 0x1d8c174810280bb 0x21a433d80db113a 0xa846d983371c5a 0xc402e80030afe))))) (q (q (q (q (w 0xc041a84031800e 0x216c18f820d068a 0xc400b81671362 0x31740064031800e) (w 0x10647248c950246 0x18e101884c80bb 0xc467a808d909e 0x20ec05288508063)) (q (w 0xecc67c83968137 0xa842ec8557080a 0x18bc66440cb92b6 0xc7c7538e950d6a) (w 0x32c0b189b081a3 0x124406885cf0b56 0x1eac5fb8d230032 0x23846e986f30f42))) (q (q (w 0xf7c0828e9b0692 0x83414288d30fca 0x26c22082a1063e 0x1eca00cc0070062) (w 0xf442ae84cb0f12 0x1ad431786710ab6 0x32e2ed83210d62 0x8344c38af50455)) (q (w 0x64065c0db0196 0x1c018809b0882 0x40e587884e8033 0x255c081804d0195) (w 0x1c018809b0032 0x214c68988568033 0x15ec2bb803110a2 0x40a003c0070032)))) (q (q (q (w 0xc42d4019817a 0x1c00c84250063 0x22c429400790b2 0x13cc2ff826518ee) (w 0x2bca00cc03b0d4a 0x6442b8adf173a 0xfc40b287ef051a 0x1f94113803b13ee)) (q (w 0x66335883b07c6 0x152463b84331861 0x240c28e865d0116 0x22e2b984190bfe) (w 0x22c2c485230c69 0x5cc11387c30032 0xa8446987e507c6 0x213c42a883b0076))) (q (q (w 0x6633586a509e6 0x248450a8a8712b1 0x1a045c8d71132 0x13c5df40198032) (w 0x1c33583e303e6 0x844086801901ae 0x66086803f000e 0xaf2065c00310d1)) (q (w 0x215c23d88531a46 0x1d546fd85730496 0x7cc15084230ea6 0x15ec1254133809e) (w 0x3412287328283 0x1ba076c0ed01fe 0x944032808103c6 0x19614b834f01da)))))) (q (q (q (q (q (w 0xc5c46b8ea312a1 0xfc40b287ef00ca 0x5cc099814110ae 0x1d3c3aa875311a6) (w 0x213c41d803b1bf6 0x13c15084230cd6 0x1c00c803f03e6 0x64108803e8033)) (q (w 0x237a00cc10d000e 0xf8c15e40658916 0x251a037c2d10cd6 0xa841f1806f1a46) (w 0xfc60b82d10cd6 0xbd4426406f800e 0xcec42640ed909e 0x3412099c84f01ff))) (q (q (w 0x50620c84570952 0x50e427884d10a2 0x52e42b813310a1 0x33c06d80190285) (w 0x11941bf406f80de 0x43c582d50ac2 0xa842118a6f0d3a 0x173c70e859d18ce)) (q (w 0x21420a1c03f0af6 0x1b6c1aa414d81fe 0xc5c428883b052e 0x10ac242848d1c2a) (w 0x50c42b884f029a 0x23ec7204143807e 0x35c33585cf1392 0x1bc00380190286)))) (q (q (q (w 0x50c06d803f0296 0x43400c800700de 0x35e0be885680df 0x33c42781411099) (w 0x64428810d01b6 0x66003806f1bc6 0xb9463380e7144d 0xfcc227866710aa)) (q (w 0x2df442981fd0a1a 0x4cc254885714be 0x115c20c80051076 0x1c00c8425109e) (w 0x1be2a08226800b 0x3b3c073cea50579 0x1442680db05a2 0xa42002c0070032))) (q (q (w 0x13c073406f80de 0x3a9403782a11c5a 0x64003800510a2 0x2014086803f021a) (w 0x208c5688492800b 0xae40b9825a800f 0x70a00cc2a10612 0x308a037c005015a)) (q (w 0x2b468a40db8486 0x4ce05680f881cf 0x21520a0c6db0c51 0x213c002833918ae) (w 0x39c62b80048287 0x3e2073c84f000a 0x211400280ad08b6 0x2144427814301ce))))) (q (q (q (q (w 0x101c26e80da81cf 0x82c060833281b7 0x5cc00e80dd0b92 0x1f940678c37128a) (w 0x117428f86870612 0x1200ec2a1000a 0x55406141438266 0x12ec4a980f5029e)) (q (w 0x8b4166810b1cda 0xc7c30f8885048e 0x117404286a50672 0x42e00280e710a2) (w 0x117441d86db08a5 0x214408580050297 0x141442c410b90ae 0x53635280e70c3e))) (q (q (w 0x2b414b86db06b1 0x42c432814d034e 0x14428804d0882 0x12ec289410b81ce) (w 0x256c6ac8e8707e6 0x187c4ec8885048e 0x1a9419c86df063e 0x214422e80850bfe)) (q (w 0x1e520a6c00501ce 0x12a455e80f507c6 0x212402789490cd6 0x11742ff80b71086) (w 0x369a05bc0050542 0x117404280b7015a 0x53400280e710a2 0x2144026884d0216)))) (q (q (q (w 0x3d400240b781ce 0x3d454281528217 0x32c00284a9157a 0x39c428804d016e) (w 0x21400c8858816f 0x20ea00cc0e7016e 0x6600c885100de 0x1be36780db0fc5)) (q (w 0x6400e858d10b6 0x21442c8851016e 0x2f9c002401981ce 0x6441d80ad003b) (w 0x2134002885108ba 0x21540738851009a 0x1408a898c8033 0x10940428859016f))) (q (q (w 0xf2c15d40db807e 0x53600281150572 0x143f980f504e5 0x116420c8c7282ab) (w 0x5740aa887282bb 0xd1c35a81690976 0x104116822f0476 0x24c474d814d0602)) (q (w 0x153c00c8005041a 0x36c18f82a1084a 0x36c18f854f1ac6 0x21462c88588083) (w 0x153c00c80db0082 0x36e22c81428083 0x10419f8005109e 0x5d6042885882ab))))))) (q (q (q (q (q (q (w 0x4440a6417d82aa 0x10441d414d8542 0x1ac09a80468303 0x3d4198812714ba) (w 0x44419e822d10b6 0x534182830d0542 0x153c212804102aa 0x140c080ad02fa)) (q (w 0xd4c14b86dc82ab 0x13cc44c8317069e 0x1405684c30d4a 0xa5c54a8cea82fb) (w 0x13cc0c586dd0b1e 0x21400c80ad0d4a 0x1040aa883b000a 0x2d44be40418a9e))) (q (q (w 0x11fc5ce89590bd2 0x33432386511366 0x554035841d026a 0x1407a82970b1e) (w 0x2d40a881f6816b 0xa5c2c78005015a 0x133400240b58302 0x6427980b50dba)) (q (w 0x1a1c0aa86a50a9e 0x4d413140b58302 0x21cc25a814f000a 0x3d405680b50082) (w 0x1406d8181000a 0x316441d40418302 0x336001885b016b 0x33443a861f107d)))) (q (q (q (w 0x1042a780190006 0x10401d8041011a 0x14099854f0032 0x153c00c84f308be) (w 0x153c00c803b0082 0x2dc41d40198082 0x21442c84250083 0x82409b8046819b)) (q (w 0x297413e8289024e 0x3d419880ad069e 0x11e066800510b6 0x76428845d0039) (w 0x2d4023c047007d 0x22641d78928819b 0xc7c1848def1162 0x11c066883b084a))) (q (q (w 0x72066c08510b2 0x2b4042804702fa 0x21442c8005019a 0x13405b401d909e) (w 0x216c05a88511076 0x11e00c801d0126 0x2142056c68702f9 0x23402380ad1606)) (q (w 0x6400e809310b6 0x11e30f8844803b 0x17c200ec01d109d 0x4a44d4806b0c8e) (w 0x106400284590216 0x72035c019003a 0x1a62049c06b0076 0x116c0b588650daa))))) (q (q (q (q (w 0x3af2056c00510be 0x2a0c338813b1d06 0x28441a686f30f56 0x2b438f81b50a32) (w 0xc7c1ef8e9b10b2 0x1ac00281150542 0x74220809301ce 0x2cd473f86a0815b)) (q (w 0x61c50583f3108e 0xc5c09d847f0a1a 0x212422d84db1786 0x454056883d1082) (w 0x39c0358019000a 0xfc00e84410126 0xd92056c01d0882 0x742208005022a))) (q (q (w 0x30a05bc0ad1076 0x33c38f84db062e 0xcfc1a18de308b6 0x24c05680b710d2) (w 0x5c220800500d6 0x317c42c406b803a 0x74002803b015b 0x1cac68988508077)) (q (w 0x1ac00c871710b2 0x154446b403b8076 0x644ad8047063e 0x216c41d803b00d6) (w 0x214200cc01d002e 0x74002814308b6 0x1fc200cc0190126 0x1200ec83d193a)))) (q (q (q (w 0x273441e403b825a 0x11e00c832d00a6 0x640e28df90009 0x30c4074406b808e) (w 0x640e280050832 0x328400e406b80d6 0x714002806b00a6 0xacc3fe406b8032)) (q (w 0x27043f28381019e 0x1ac19f82ff0832 0x6400b8441000a 0x3a0c73d8e2880d7) (w 0x34342158797085a 0x1d3c42f87ad143a 0x394c180806d1ba6 0x273418f83650356))) (q (q (w 0xa84106895b1d4a 0x1408a83431082 0x3a4a036c0190882 0x357c05f800d0716) (w 0x68c72988e10dea 0x256c752831f17f2 0x11c41e801d0542 0x1ac22c80530526)) (q (w 0x1408a81c500da 0x7600b84410032 0x116c00c81c50255 0x1b7a023c005003a) (w 0x143c286839f081a 0x247c22d801713a6 0x367c6a984db000a 0x2cd4505839f095a)))))) (q (q (q (q (q (w 0x3411a84db02fe 0x116c02380e501e2 0x1ca00ec005003a 0x110450f803f0716) (w 0x287a023c0190ae6 0x14e00c84191862 0x640e2812b0009 0xec013893280d7)) (q (w 0x740358047000a 0x256a013c019038a 0xfc4268d910396 0x1408a802708b2) (w 0x20ec00c801d0882 0x173c0038018803b 0x740d08858800f 0x21f411c8db2804f))) (q (q (w 0xee00c832f1116 0x11e6d9831700ed 0x7400c80270076 0x1ac196887880d7) (w 0x14013803b0e0e 0xcbc43e4027803a 0xee002845908b6 0x7400c80470659)) (q (w 0x1ac023887880d7 0x9c22d84590076 0x9e00c801d000a 0xe7c4ac83a11799) (w 0x1d5427584e500ca 0x380418b83231786 0x3a940e68db31a3e 0x215401dc66b0032)))) (q (q (q (w 0x10d45e688ee808f 0x21dc72483a10cba 0x136c27584e51712 0x347c18b83231786) (w 0x6475281cd1b66 0x21e2032c0470832 0x740238065066a 0xec19640478bfe)) (q (w 0x217c1d0836880d7 0x12ec26d8b8911a2 0xc5c1918bc30eaa 0x3a940e68db31a3e) (w 0x4fc43c406d8032 0x14023806b00da 0x233a023c5ff003a 0x11c22c806b812e))) (q (q (w 0x9e0138441000a 0x392432e8ba913a9 0x136c27584e505fe 0x5c22081151786) (w 0x116417f4047800a 0xc5c0c2804708b6 0x11e4468db31a3e 0x5c2208005004e)) (q (w 0xd9c5ff40278032 0x21ec1cf829d0962 0x195c38384eb09ca 0xc5c441888f1786) (w 0x646d98d1f000e 0xcb2039c01d000a 0x222c383887918be 0x9c00e800500e6))))) (q (q (q (q (w 0xec032806c804f 0x1e0138855000e 0x1422c844100d5 0x11040028047000e) (w 0x2c92003c019002e 0x2e746554027870a 0x199c64c8c43122a 0x116400384191862)) (q (w 0x81a01dc097000a 0x2142023c0271d2e 0x116c023403b8076 0x1e00280070076) (w 0xdc22c87b71a69 0xf6c28e86d70b66 0x6740058e48806f 0x14c070865d001a))) (q (q (w 0x14742b9800508b2 0x287c52f87d907b6 0x2eea01dc019000e 0x2f3418b83a1023a) (w 0x10ac5d583e312a2 0x122413a804f12b2 0x161c09f8851093a 0x216433583db0b0a)) (q (w 0x297c50f87d9006e 0xfc002801d0ae6 0x1c01d884d0882 0x40c42c40078032) (w 0xde003801d884a 0x2fc6e58c050019 0x21b40b9883500fe 0xe044e889450fe6)))) (q (q (q (w 0x20fc07a83091bc6 0x10940038005022a 0x7140208019039a 0xee21280370032) (w 0x7140858c070009 0xee01d88510032 0x1408a8307182d 0x13e003884e808f)) (q (w 0x38a029cd831181 0x1d3c50d897105aa 0x3a946d18047021e 0x19600c8111039a) (w 0x216c00280f504dd 0x215c212804f00ca 0x2934198805280d7 0x286c0678c3310b6))) (q (q (w 0x17fc113807b021e 0x13c032801900d6 0x1094027814d084a 0xff4087817880a7) (w 0x39740d2807903b2 0x444002811504ba 0x1ac02980190542 0x50442b4053809e)) (q (w 0x1960298851000a 0xe7c67b834b08e9 0x197421b81c30836 0x117442980f50952) (w 0x214422e801902f6 0xec0298065000a 0x353c0274037806e 0x9444154037806e)))))))) (q (q (q (q (q (w 0x129424c839e8077 0x40a029c6cf1952 0x932032c425000e 0x1e7c4ac83c908fe) (w 0x1c0e68047179a 0x10942bf85870ae6 0x2eec4108cdf143e 0x13c07a866b0986)) (q (w 0xdc2c2806510b2 0x102023c0050032 0x287c023885b18fa 0x13c212800714be) (w 0x6401b806510b2 0x10600c80370fb2 0xa9442d89d70295 0x19442c8a5f143e))) (q (q (w 0x1044288019006e 0xdc3ec8005000e 0x52442840058032 0x134295866b1a7a) (w 0x234427884d10b6 0x6401b857f0b0e 0x1600380050006 0x2f6a003c4bb0e1d)) (q (w 0x318c6214019863e 0x11644748191037e 0x3201bc0050832 0x199c618838513d6) (w 0x11e056801c8083 0x77a027c6e30ced 0x38d45474065800a 0x1418f8bcf0e92)))) (q (q (q (w 0x1b616c8aea80d7 0x23dc54f40738322 0x26b440d83bd04fe 0x199c28e858d01ba) (w 0x1416c81910cbe 0x1e625489b680ef 0x2c2a03dc4971575 0x16cc23d8c550c92)) (q (w 0x5c234407f8322 0x24e00280851012 0x201204bc2d91039 0x1fc42c40ad808e) (w 0x1cac0b5407f800a 0xce400b804e816f 0x5ac42a404f800a 0x7f44e386670e56))) (q (q (w 0xfc02784a708ae 0x20ea027c857010a 0x216403f804f012e 0x1b8c765404f800a) (w 0x13c427407f800a 0x12a027c859010a 0x6bc025c0050672 0x2954323805c812f)) (q (w 0x253425a839b0ea2 0xbca02ec00501de 0x2fe20c836d0246 0x141cd8b9f0075) (w 0x65c53688b30fde 0x215c41d805d02e6 0x1404b8a5f0096 0x13c42c8047015a))))) (q (q (q (q (w 0x2b3c05f401d803a 0x12e33387d2808f 0x1fa4315840b0075 0xe6c4f2831b154a) (w 0x203c46b85cd0bb2 0x11cc640404f800a 0x23fc02ecc63073e 0x23a40df803708b2)) (q (w 0x11ec565804f012f 0x64400e865f064e 0x2b3c0f6404f800a 0x319c44c880f0976) (w 0x1418f801d1022 0x23fc022805c815b 0x23a40df803708b2 0xc7c0c8804f015a))) (q (q (w 0x1a1c27986e1000a 0x25a01bc6a5003a 0x1402280050322 0x200c01b84aa809f) (w 0x1b4002884f009e 0xd7201bc0050322 0x2d400e404f800a 0x70a01bc03700bb)) (q (w 0x201404bc005037e 0x644036803710a2 0x3bc0064037800a 0x23a444c84bb1b0e) (w 0x313a056c00508b2 0x14fc6c3862302ba 0x2b425d85cd0b36 0x197c44c88d712b2)))) (q (q (w 0x11644e78bcb11d2 0xc7c002801d0832 0x1c3c50a8888815b 0x12ec25f830302ee) (w 0x226446b89591162 0x11644e78bcb063e 0x2b4002801d0832 0x13cc3708037109e)) (q (w 0x20ec00e86870d4a 0x1c3c0808878815b 0x1418f88990976 0x2c0208e488187) (w 0x116420c8c31001a 0x30c0028bcb05f6 0x5c01d08b2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2089172),(2,53),(3,65289926931155454442086441),(5,567041525614510548190627373097),(8,631422265859748855400482512948),(10,37782769222621490269462545),(11,2089175),(12,7969961783588312064041),(13,8412152194057900466201),(14,15369674876),(15,69219120722232883017269396),(16,2535578530460909089347347954409513),(17,959364588171739188),(19,127008090284239),(20,131949851967574),(22,14765211781),(23,12953264180),(24,1736830),(25,1098979476094623796),(26,73753035317191154599231637),(27,1031441421179355160),(28,7231862348606625349765),(29,117111813996689),(31,1032278),(34,968391031631585332),(35,8523427204580276478004),(37,127008023134415),(38,15100207189),(39,15369183272),(40,1026875694917255192),(41,9408924968811622998224),(43,16979558487),(44,9335083922380335226932),(46,8449568158041244442711),(47,4169432557562143907857),(48,80274080735272),(49,14228095063),(50,9076897086833690337467),(52,79723788034088),(53,2576173062949238283372317234233369),(54,959372834508275752),(55,9408924972660920459489),(56,689131016531525672),(57,1031441425608638504),(58,4295393304),(59,623994323872435740879917424680),(60,77380144799406822285361300),(61,9408870899774752194612),(62,72543813984835240933236776),(63,76776124679017319793950816),(64,1085487366695616552),(66,16980287575),(67,8892312545358517182505),(68,1130529412162420788),(69,314474553079782135336167489580),(70,14363033724),(71,1098999267303923764),(73,76473413536704103290437656),(74,8043717261626612711559),(75,123709353566248),(77,16979329088),(79,172884214058002178283541249954970136281120),(80,596759038729724023150615363636),(82,16980385985),(83,314473646348316744244521140240),(84,240187571588616422324382670865),(85,132503634845841),(86,567040920376837489780306133016),(87,1031445275377049733),(88,139104060407987),(89,125354057506916),(90,864760955832901719),(91,594280740061572156718108696641),(93,9371945894127663898766),(94,1761406),(95,8523427204580276478098),(98,18925436955),(99,68725852823612),(100,9408924972111030304974),(101,14228111444),(104,314470019275912677503250317356),(105,309519165665534892636727672857),(106,33854018585804027250221100),(107,140202833780848),(111,42207978928262859780472150173070909582),(113,468396903785209861),(117,14765154356),(118,127008693207124),(119,117108995416116),(121,10268876852),(123,84122639835188),(124,118759605084200),(125,932341889620811816),(126,10000310324),(127,1085491219683508288),(128,123709488275508),(131,5132046385739697410853281790525572),(140,72846230033291969760231464),(141,31435760893004823614660629),(144,9408924959461008801844),(145,1031446924644491461),(151,9408979022454189727959),(152,139103321620620),(158,120960977658043),(171,8523427202929665671208),(174,1040453574143418521),(175,828746454009004177),(181,65289926931160952604516417),(182,2535538904591296874710678026518544),(183,51132995575828),(186,14295203927),(196,95118829191208),(197,140750441873448),(199,90718635196456),(200,125905154768936),(202,309519165776215358180107296792),(203,125905692565556),(204,9298167925025503092800),(205,125905155432500),(207,1026915284114505769),(211,1013427578131185728),(212,17114554581),(220,96218475716648),(222,127004801294376),(223,101715093651496),(224,95668719894569),(225,123709353820313),(228,76473782561666368001491150),(231,788209658779205672),(232,9298239993615932465245),(237,68727664771117),(238,9372081013107238641757),(240,140750441808047),(242,128104984256552),(244,10268180532),(247,6789194543930004275240),(248,8560118009300832780328),(250,76473450452709699157786676),(252,8560118009300698333224),(253,1040453574143393927),(257,8322211925),(258,8560329705974398599375),(259,1040455223746420889),(266,62126769430560),(268,572010484829167641),(270,138544975421525),(271,936843841323016334),(273,2292184663457153322226107629912108),(276,604184865318366872688959594548),(281,74357424381469327919054993),(283,378854386114007264477120372774),(286,16979255381),(292,1468220762757849113),(295,76170591731938091172896853),(296,14698586260),(297,125906430509108),(303,101166076706868),(305,828746454009004072),(307,16980353120),(308,628949710585643652334887755968),(309,42373828151970583349088097605146591276),(311,1148550410426392724),(315,2292184663456304618860934349520912),(317,38388006873149258003284014),(318,106114751782952),(323,1085487370991141009),(325,508967238012215341),(326,1040449721154461736),(327,572024230469443663),(330,106114751537192),(331,132504104607784),(332,132503030603816),(333,1153054008711561361),(341,12550823988),(342,12013690932),(351,65287639629466453233967142),(352,101716839407668),(353,101166076821556),(354,1098979476094877748),(355,1098979476094746676),(356,609139345632466079587206856744),(357,1098976176620339252),(361,1099002018633785491),(364,106115287646248),(365,1013426472713093184),(366,1153054010859249877),(367,563017030140862524),(368,172882053839338143530159245263333583298584),(371,105565532651561),(373,4094124070),(375,108312969494662),(376,8523427136951720247336),(380,139104395993303),(381,968391031027605556),(382,126452293746774),(393,117107921674292),(397,4686035998007196393489),(403,8892371100950437994536),(404,137451907014708),(417,123153758814294),(431,46734411726853),(432,55531041619973),(433,33853944789827131569438764),(445,954831297166606400),(448,436884902009708561),(452,1013428127484280985),(457,309518863434052967383548919812),(459,224306412503116),(461,14295408692),(477,71335183677927803335647284),(482,4686036001857030864941),(493,1085494519158989007),(498,9003096602489420095684),(519,123709689569425),(546,29017724939481407440912404),(548,4685981958661636341798),(549,604181842524216008695037984820),(550,122060287959238),(552,9076834030941080535177),(560,9002979499001959817349),(562,69827377619015),(566,562985691710447648),(567,57181517660167),(573,132506789388328),(585,495453140528185385),(587,1031422182813761588),(589,9002984003701568512133),(592,1842040971433844782),(606,140204712829040),(608,896276805966422054),(628,33854018585813373099032620),(632,1153045214564909261),(643,2576168110887034289506732560728108),(650,4612194985665198825513),(653,1144036364029141134),(656,572019279445303313),(666,5354823561848324623229600619634694),(668,1148513572759175208),(681,9445872508951534665768),(693,4685981958661636366377),(702,572014334193737775),(710,128108608659496),(712,131957033566249),(715,572019281995767849),(720,572019281996062765),(727,16980295765),(739,9076870067984168173734),(763,9076838540037728886919),(766,5152341178370962201361577613508743),(779,1013430326977044532),(813,16980549684),(815,16443547700),(816,16443416628),(826,314470018574778765169584701444),(827,140754468642868),(833,118761685901447),(851,8389410875),(876,72846340952475784269037701),(885,216055242866692),(886,1144038014773264510),(888,213858904293420),(892,74357940935341591244456059),(896,3350793),(897,1153060607929016473),(902,9003096605238333579460),(907,15436906601),(908,1130504672546816052),(912,140754468831411),(913,3350807),(917,16108011625),(918,950360687451996212),(919,3350811),(920,1842018978516606982),(921,792713258406567976),(925,3350817),(930,3252519),(932,4685932415214894252057),(933,216057927548972),(936,1139528917520515124),(941,138003206561990),(944,106115355779112),(953,8117526774614708133940),(955,38388006963242141405921340),(967,38388006891179600975142974),(968,222657145061452),(969,217709342736460),(971,224307217989731),(975,33854018585804027250196524),(983,222652782395396),(991,572024229395554336),(997,132506252222648),(998,101165338525748),(1004,15301681193),(1006,562985690569449504),(1011,563017030543646797),(1035,1157557610485874752),(1037,8560320698773867495464),(1038,139102516609076),(1039,15101247700),(1041,572019281996005417),(1042,12483657775),(1047,5192853998652575074272923622055969),(1051,4612122914325856264217),(1100,69827377741886),(1103,571991791386394668),(1105,1071984270166614182),(1106,76473561182726933536538816),(1108,508942496181723153),(1112,69827377725500),(1113,12953575596),(1116,8302025742199402209332),(1118,3542202753600629358668),(1121,120957957210257),(1122,574460400068223070638363279400),(1124,17114325164),(1125,119307280056404),(1127,119307280056406),(1128,69827377872990),(1130,833201118925619224),(1131,69827377872958),(1134,999903580679970948),(1139,17114587340),(1140,117108257234996),(1141,84122639433780),(1142,1153060609002873052),(1145,3320765255823988736044),(1146,139100570148916),(1148,508963939410526255),(1150,1153060609606778932),(1152,37783101318059662709833774),(1153,15301746793),(1157,140754468700371),(1158,12952436760),(1160,1080989265095893016),(1161,69823350833184),(1164,571992889958408224),(1166,508966138500735024),(1167,123709488152729),(1168,69825498669118),(1171,572019281996005438),(1174,1841994790200295428),(1176,69823350849574),(1181,33854018585810625662386222),(1183,1148555360443424943),(1187,36876001084429078507143212),(1190,16980336855),(1191,9335097462319832735908),(1193,1144036364029116558),(1196,69827377856604),(1198,1157564208629399648),(1201,2535603291679657116653693771825196),(1205,572025879736623164),(1208,218254266122244),(1209,140750441799847),(1211,131956697178221),(1213,15053106176229601189969),(1215,68727664648261),(1218,58337459770249213264109617),(1225,25994783133577488414113798),(1229,9335137995816192155860),(1235,13826097307),(1245,8449599696438547390597),(1253,4649007398023202455628),(1262,1080989269122424916),(1264,1085481871150817416),(1265,76473007717344430653481012),(1266,1098981124422664244),(1270,4169450606598088564777),(1271,83572547723273),(1277,2576175536109455283082613892792364),(1279,139104395731128),(1281,9445746394417134690503),(1282,9335097462319832473640),(1283,70126146885084519554785332),(1286,101166076862516),(1290,38388006967750691788636218),(1295,15435898921),(1298,2576145825548512420449066393706528),(1299,572025879736934494),(1300,124806919127092),(1302,631421964366411451708906930366),(1305,8523726907),(1306,68726725288027),(1307,1080994217461973117),(1309,1153045214564819141),(1313,1139544861982818427),(1316,6494006100305684603015),(1317,2535558723118196673837078000320516),(1319,130300651741276),(1320,1153045214161264733),(1322,959364588171853876),(1327,16106987561),(1329,508963937866719277),(1332,1824004580007124998),(1333,66498890031595289398247476),(1337,572025879736918108),(1340,860283745827127432),(1349,436871705521192977),(1351,4575067281746565644332),(1352,1026941675615436852),(1353,26642423812),(1356,596753900130835802982527934599),(1357,1837530776884428881),(1358,139101174456372),(1361,10000318516),(1364,8523227183),(1365,222105711403052),(1367,563009333156831302),(1376,572025876515348512),(1377,990910129817288756),(1378,4686036006805034360880),(1379,572010485097603104),(1383,14429610036),(1385,7933036797184355401780),(1386,53332421550148),(1387,563003285439782937),(1388,9372081014205542219836),(1389,508960089911697440),(1391,1085494518219399313),(1392,563003286044188704),(1393,1842018978986401800),(1394,68725584339004),(1395,468430990793490473),(1398,1148550411231862937),(1399,9371513496330056687701),(1404,1108007568621101235),(1410,6789090951241762111528),(1412,572024229395554366),(1414,56631627399209),(1419,74357203047562045128589464),(1422,1819489987478298665),(1423,37782363340203724858834988),(1435,1139543212245393585),(1438,4575283472122811891761),(1439,9445872497402301284404),(1442,37480832969669508069965873),(1444,1148557009375502551),(1447,9335151509363248971948),(1450,508963387104108580),(1454,73752887684684622807548052),(1456,1153060609002873019),(1457,1139548160047939757),(1459,47833386745877),(1460,382828510462550021),(1461,68725651284027),(1464,9445818456959444795598),(1465,1824027674583752780),(1466,1783495277937418316),(1471,972861642084860049),(1473,468429892825489444),(1474,2515249074903823188992562502352900),(1476,14967038156),(1477,4612194982366664065072),(1479,563003284902903825),(1480,436895898266763281),(1481,132504104681649),(1484,8560329703775375245478),(1486,14832804046),(1487,118211393077393),(1490,1040453574210543748),(1491,120960037585041),(1494,117110337847348),(1495,792728651904901160),(1504,468430992672694351),(1507,454914145603756037),(1510,33853944789819433645621292),(1512,7969858215092748853289),(1513,1108009218089877719),(1525,572025878998425660),(1529,8892375604550803234868),(1530,1139528367697559616),(1541,563000535318634528),(1542,52232909922324),(1543,122057670303886),(1552,1819489986874253350),(1554,6577168443),(1559,563003285440143392),(1560,1040450275608510599),(1561,468400752277233669),(1562,572025879065534511),(1563,8449622214436684669076),(1565,69823015378970),(1566,131407143362752),(1573,436884902143926289),(1574,69827377741889),(1578,9335137996365948010660),(1580,572025878663061569),(1581,508960090515251217),(1583,139102651064473),(1584,106115221553324),(1585,1112490274037334068),(1586,122059683774599),(1587,572025879736934462),(1596,118757524668425),(1597,69823350931504),(1599,405366852517306372),(1601,35738289020960),(1603,1085480221950484616),(1607,2576175538829759720132764454305838),(1608,9003096602489420021869),(1611,508960088569397265),(1612,135254628827351),(1614,572010483352412177),(1617,1139548161054703709),(1619,1148550408010080308),(1622,14228693133),(1626,9999646744),(1630,106114751537294),(1632,8707894651364148551732),(1639,9335065929424986906676),(1640,572017632728326185),(1643,572024230469492801),(1649,139104597410011),(1652,626470506440724837014913581108),(1661,1139528367697231896),(1668,68726255427661),(1669,1085494519158644788),(1671,1837521980522930254),(1673,139104396026081),(1677,9445872508401713119380),(1678,436900846203306001),(1682,9335083949869669654580),(1683,140754468692020),(1688,1148550411634647238),(1692,9445746397715199795397),(1694,68727664713805),(1695,13503584176538181550119),(1700,16107995241),(1707,1153054010859307213),(1709,2515298598550983041090666382344268),(1710,563017029805154349),(1716,38386900045993434027507756),(1723,138544975355924),(1724,16980353230),(1725,1819489987612450848),(1726,563017027993190445),(1730,53332153114644),(1731,8191327264454321799303),(1732,60480052314153),(1737,4686022496006420889679),(1740,234200376172134404),(1742,13503521126143398363185),(1746,56628070391816),(1750,9076870068535266394247),(1755,118759605084307),(1757,508960090381033489),(1759,28715419661567709145317420),(1760,1787975784061992985),(1770,4685941425713019625513),(1771,387337607111032836),(1772,436884902143983641),(1773,4686036006805437218917),(1774,68726725238869),(1775,135802035404852),(1778,4685941425714160476201),(1783,69827377856572),(1784,572025879736934465),(1788,118211795681433),(1792,572024229798355023),(1793,123709488275664),(1801,563017030879060045),(1802,38388006891177951707627582),(1804,508942496182009897),(1805,68726725271643),(1806,4686036006805437251688),(1809,563012080190865453),(1813,30829748429675369062522886),(1815,4612235519711716900941),(1820,1031445275444158597),(1828,1031444175731146949),(1841,972878684850552884),(1844,468412297619251205),(1845,172882053839338143530159276788530974892056),(1848,7895855035226115022873),(1849,52232909922372),(1858,4169459613796336648237),(1862,120956010930228),(1863,563017030409134125),(1867,15101305038),(1870,76473561164703732423573598),(1872,68726725025851),(1875,69827176546369),(1903,8523595835),(1909,132506252427473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7c44c84bb04d1 0x21ac22e8617186e 0x74343831f0016 0x2b447480370d4a) (w 0xc4a005c83b000a 0x5cc52a4041800a 0x69449881d5053e 0x35f418180d50f3e)) (q (w 0x19ac46b8de50eee 0x36b2056c005063e 0x38e400688b90c8a 0x117432f82d30952) (w 0x1450f851d0ae6 0x17fc0568a1f0bd2 0x30dc30b839f0792 0x1400e845d11d2))) (q (q (w 0xc0c48086128187 0x9c41a38c7b105e 0x2b425d84c70bae 0x1b7c52f889911ae) (w 0xf2435286870186 0x23a461b8617073e 0x7402e885108ba 0x2c41d8005063e)) (q (w 0x822005c805006e 0xca40b0800d013a 0x295432088b30336 0xddc14f8455092e) (w 0x226457382d70976 0x2b3c1cd801d0832 0x3201bc005035a 0x2bc00f812318ca)))) (q (q (q (w 0xc9413d847f1586 0x944567801d062e 0x243200fc0050736 0xe6c03c405d800a) (w 0x2a03cc0050db6 0x2e743b9400b80ba 0x14e40d4893f1c92 0x1c643968c6310b6)) (q (w 0x1447481bf0322 0x321c14340af8016 0x10400680670242 0x6a44748ca70022) (w 0xddc5574011800a 0x34c44738bcd04d6 0xc745c780c91a16 0x21c1858303062e))) (q (q (w 0xe046258169143e 0x17fc00887ef002a 0xbc41d81a90882 0x21e002851f003a) (w 0x28b435e80891191 0x198c01d84ef0be6 0x540ca87ef10aa 0x21c52f86e510ae)) (q (w 0x23a4343885b1076 0x2bc01f84f3005e 0xee002801d0016 0x11744748c791b49) (w 0xbc41d885704e2 0x17dc03d4087800a 0x22e44dd8a6b0ca6 0x117461b839f0952))))) (q (q (q (q (w 0x198c28e861711d2 0x2bb40438855000a 0x2bc01d885110b6 0x29a005c8050016) (w 0x59c6be831b08da 0x1ca01dc31f1bb2 0xec41d4073800a 0x19ac42a8e0100e6)) (q (w 0x213c01f8851064e 0x323a01dc857003a 0x19ac4288e1d051e 0x173c5138323064a) (w 0x20ea039c01d18ce 0x214442a874900ee 0x1cc427801d0d0e 0x2fa039c03b0bfe))) (q (q (w 0x215428e881b01de 0x1cc2b9857b109e 0xfc002803b0322 0x2c2404f8dd88077) (w 0x19ac18f81671afa 0x1de16c818a80e7 0x2a036c00500d9 0xee005810d0076)) (q (w 0xec03dc101109d 0xee005810d000a 0x246456084651325 0x287c01f88551baa) (w 0x3132043c1090fba 0x19ac48c8ac10a0e 0x153c3ee803f0113 0x380a043c01d010e)))) (q (q (q (w 0x213c3f788510826 0x21ea04fc16702c6 0x59c04f88710202 0xfa043c005010e) (w 0x21e04382711226 0xfc04fc59710a9 0x1403d8850814f 0xec043816700f7)) (q (w 0x21e005810d0016 0x7e42a801f006d 0x2b0a01bc83b143e 0x144278b9d008e) (w 0xfc01b83db008f 0x7a01bc857109e 0x1e1c124401f8b0e 0x15842d284650e96))) (q (q (w 0x173c19183251c3a 0x161c43781ad18ce 0x2bc00f883a815f 0x7601f801d006e) (w 0x7420c804b008d 0x2c01d8087109e 0x27b2005c00b021a 0x328c1dd401d9202)) (q (w 0x315432480050cbe 0x281c4ac401f8b66 0x6445148c54806f 0x201201dc00508f6) (w 0x2832023c005037e 0x12e00280470322 0x74201bc005006d 0x21e34388b112d6)))))) (q (q (q (q (q (w 0x2012057c0051419 0x1c44c404b8096 0x38047354007863e 0x19ac6688c351aba) (w 0x2134244803f16d6 0x215400585ff10b2 0x28427b8a4e817f 0x3a9c6be85cd0112)) (q (w 0x2c335831f189a 0x30e002854f0bfe 0xe7c16086f90d1d 0x1c341f285490b36) (w 0x30c43481dd049e 0x147433383db0b16 0x2164279865f017e 0x32602580050016))) (q (q (w 0x33a42e68a431d4d 0x2c42640cd9336 0x44c391878c81b7 0x1554154846f06fe) (w 0x33446ea89310bb2 0x2c416540dd835a 0x386002847f01e6 0x8cc310812515a5)) (q (w 0xb2c05586470e42 0x197c07989e50776 0x197c07080050b66 0x2782070c0050b66) (w 0x3cc4618ba7050e 0x13ac60740e5800a 0x39425b839f1532 0x66c006809100ce)))) (q (q (q (w 0x1fdc6718acf01c2 0x16cc32f8a1f01ba 0x197c0668005193a 0xfc002800b0b66) (w 0xc02580c901b6 0x30c01f40678016 0x1f3205fc859017e 0x6b40eb8055000a)) (q (w 0x3cc0af40c3943e 0xbf464e87f7159e 0x2d3a061c0050186 0x266c064cce90bd6) (w 0x2bc0b981970186 0x2c32f80bf0b66 0x23d40af40bf800a 0x2fa061c00501e6))) (q (q (w 0x2562033c04b00ce 0x216412784891922 0x14279800b0cbe 0x19e033884e817f) (w 0x2fc6bc85b30191 0x6440783db1a16 0x2024001881508c6 0x2c32f8067100e)) (q (w 0x19e002804b09e6 0x256446b8b6b1429 0x22c42b40bf8912 0x19ac0438d7d0606) (w 0x2c52f8859063e 0x8141cf4087807e 0x2cfc5d3890b0a7a 0x349c079865f114a))))) (q (q (q (q (w 0x2e7a064c0050a3a 0x13ac1c28c3d01be 0x199c0648d790132 0x1fe444480c98a3a) (w 0x13cc00186e301ba 0x2c52f8c9d010e 0x33602580670672 0x3343f780c9014d)) (q (w 0x13cc3718087193a 0xce4033800b0006 0x23401f88050096 0x2c02580870d0e) (w 0x1403a404b80ce 0x2024017883e80cf 0x140f44075800a 0x12e402804b010f))) (q (q (w 0x208c26284f51ab5 0x30437540a78b9e 0xdfc215878701c6 0x208c24984c50086) (w 0x10e2c385cf035a 0x11040058c590119 0x10a45b38d84811b 0xc046886915de)) (q (w 0x236002804b0016 0x20f442580b50405 0x140058003005e 0x12e046804b100a) (w 0x1542818ae31a1d 0x68c315811907e6 0x28cc17587bf0b9a 0x1cc3708a8f05da)))) (q (q (q (w 0x7c12b8aa9041e 0x13cc18f8913068a 0x17fc0b383390006 0x2c06d847b0322) (w 0x64400f408d800a 0x2b5200fc00508f6 0x10ac4e580d90726 0x2b846178c0b079a)) (q (w 0x7c44981dd106e 0xc28f80db011a 0x12c2ff81670016 0x6b43df8d9c811b) (w 0x2c7461082ed1466 0x59c18f8913068a 0x2c01840c18fb6 0x2da43d780c10063))) (q (q (w 0x17fc0b380db0212 0x236025810d011a 0x16fc1cf84eb162d 0x23f4452890b0c82) (w 0x14005865f129a 0x16c2e782788193 0x25c43af8ae3036e 0x2dd45b98d0f0e8a)) (q (w 0x3b7c51982eb0f7e 0x12242438a8f05da 0x9e2066c005041e 0x1cc45348a9b0ebe) (w 0x334281842b0152 0x414554820f0212 0xc7c4898ac7068a 0xc42d80a982ce))))))) (q (q (q (q (q (q (w 0x302066c00b01b6 0x3060b3891304e2 0x84c1e78b550bc9 0x3764555828b14c6) (w 0x224410a858704e2 0x1ebc3ed8d7b0182 0x36c066810916d2 0x2340b3800b0006)) (q (w 0x1412f408d8096 0xa5c0f881f90092 0x140c8847b05b2 0x28a45f988b28093) (w 0x212416c8297069e 0x7c002847b0322 0x23406d8489003f 0x30401b801e8183))) (q (q (w 0x23406d819108f6 0x2dd468e401f800a 0x4245458a93170a 0x2da43df8c7e8183) (w 0x9545248158819b 0x3a7435985cd062e 0x1fb405580cd09ee 0x345a78a8b013a)) (q (w 0xcc5678197019e 0x20fc17382c5058e 0x23b4334867d0dae 0x8742d986a10162) (w 0x197c23f8481090e 0x23406d8219022a 0x7e002801f0096 0x24845848d3d06c5)))) (q (q (q (w 0xb7c0ed8959113e 0x17fc28f88590cd6 0x7e002801f01b6 0x782019c08d1075) (w 0x65c5b082090dae 0xcc0fa8b370dae 0xc4002800b003e 0x2e7c3ad81c8803f)) (q (w 0x32f402c88b308c6 0x2c32f894d0716 0x3ac746800d0122 0x1454e4031800a) (w 0x25c473482f08067 0x211430086050852 0x319c46b81090f26 0xa3c44f81051242))) (q (q (w 0x256433585a50b46 0x66442488471162 0x2c00184f31096 0x1403b4059800a) (w 0x36c02c84f30dba 0x2c001808d003e 0x2da406040598096 0x10a4734897080ef)) (q (w 0x161c2d186050f26 0x235c584810910ae 0x76c44f81051242 0x216433588b112b2) (w 0x12c00f80db043a 0x34a04ec00500b2 0x274448889315ae 0x36c00f851f00b2))))) (q (q (q (q (w 0x166005804b0006 0x2c5fa86e30191 0x1144738811e813b 0x7bc231805500c2) (w 0x13cc46281b90b1a 0x140c8800b022a 0x156104827d1546 0x194c15682ab16c6)) (q (w 0xb146ef80cf0c9a 0x11fc04e82d90586 0xc08a84f30cbe 0x140c8823d0016) (w 0x2a8c03e800c8157 0x2b3c03084630d06 0x36ec04e87ed1af2 0x4542798bf5108e))) (q (q (w 0x1f6002800b0006 0x10bc1ad8d2500a9 0x33c32982ad0556 0xb0c1628ddf1452) (w 0x197c055807d05b2 0x1560028191047a 0x121c240816500ed 0x215401887ee80ef)) (q (w 0x13cc03b884f0063 0x161c053823d022a 0x147c2408687090e 0x11fc04e885708fe) (w 0x13cc08a800b0006 0x66c07e844a80ef 0x118c42a8ba5070a 0x20ec0188d7909d6)))) (q (q (q (w 0x454279865f0086 0x1dc42b8dbb047a 0x36c046801f00aa 0x1402c804b0016) (w 0xfc06d80590b5e 0x7e06d8059047a 0x2c32f82290585 0x6fc01d4031800a)) (q (w 0x1b542a9403b800a 0x1400f803b1016 0x10e00282c48077 0xb2a025c005058d) (w 0x141614055800a 0x1de002839a80b3 0xc3a03ec00501ed 0x140c1408d800a))) (q (q (w 0x29e002865a813b 0x197a055c0050cc1 0x1415540b1800a 0x326002819a8183) (w 0x2352066c00511d5 0x1417d40d3800a 0x3860028ace81bf 0x2a3a071c0051521)) (q (w 0x1400d40e7800a 0x3a60028bac8037 0x3662077c0050ced 0x1455140f1800a) (w 0x3de00288f481eb 0x227a07ec0050201 0x1465a4101800a 0x42e0028cc08207)))))) (q (q (q (q (q (w 0x282087c00513c5 0x1413d40a1800a 0x44e00287508223 0x207208cc0051a15) (w 0x14667411d800a 0x4860028616823f 0x23a2079c00501e5 0x147464123800a)) (q (w 0x4a6002881a824f 0xba095c0050321 0x140df402f800a 0x4ce00282d8825b) (w 0x19d2011c0050045 0x140c74135800a 0x3ae00280ea826f 0x398a09dc0050311))) (q (q (w 0x1452a413f800a 0x50e00281568283 0x94a028c00500a1 0x141644149800a) (w 0x23e002808e8297 0x11208dc0050235 0x140104045800a 0x204409680ae800b)) (q (w 0x8642c812b0076 0x213c428845b0031 0x8400f80db0406 0x210440b87028077) (w 0x7c017884f0076 0x201406d820310b2 0x116c00c88468077 0x21ec4088871014a)))) (q (q (q (w 0x216400f80210076 0x21fa010c0db0406 0x80c4278b490e06 0x205201dc01f12ba) (w 0xec4058cfb025e 0x216400f800b0162 0x84014802101b6 0x3a82010c0db0406)) (q (w 0x12342428b1f06c6 0x176c2ec8d7d006e 0x2054335851f11ae 0x4ac18f800b0006) (w 0x2c23d8003102a 0xee06d8021009e 0x13c01d80491005 0x4be00f88508077))) (q (q (w 0xfa0a6c0f316fd 0x20ec22d84410032 0x35f4170414f805e 0x33442ed85d91262) (w 0x1bb40d3866b063e 0x5460d68003009a 0x4bc0a7800b005e 0x8606d80210076)) (q (w 0x11946be82a712c5 0x375418f8931186a 0xee2bf866b035a 0xd544f7825703b1) (w 0x53e18b86db0536 0x8642b80211009 0x1c0a0aac0651049 0x56642c81578daa))))) (q (q (q (q (w 0x46405085eb0411 0x564407415f8016 0x1b544278b6102be 0x56642c82030b66) (w 0x235c181830b09d1 0xafa0afc7771132 0x57c12c81a501e6 0x7020b0c31f143e)) (q (w 0x15a46d6815f045a 0x1b620b1c8d70b9a 0x136c64c8ba50192 0x199c1ed858b08b6) (w 0x162c333816282d3 0x116c18f81610a3a 0x840978159009e 0x5a417e404f81b6))) (q (q (w 0x36c0268021009e 0x5a4422404f825e 0x4bc0178021009e 0x7540b98054809f) (w 0xc7c0af8259034a 0x134027884e82c3 0x23ca027c0db025e 0x3a841cf848d02aa)) (q (w 0x16d41eb89591bba 0x2846be8c4d0b36 0x2c418f88d70b9a 0x19ac08c851d0016) (w 0x52a050c66707b6 0x7020a5c00b01a6 0x5562b48dad12e6 0x82425d806516e1)))) (q (q (q (w 0x5542e685eb11a2 0x200c0a586db0cce 0x20241ed86670142 0x162c037804d102a) (w 0x13c407851d0232 0x8406d80b102b2 0x1634018404f825e 0x81a018c12b025a)) (q (w 0x43c5d2406f895e 0x116c28e84db17a6 0x116c087c0270cce 0x2044097804d10e2) (w 0x13c010888901b6 0x297c57c81608297 0x12ec5d2807d0062 0x199c0a58859189a))) (q (q (w 0x134014887108b6 0x2224408802f108e 0x36c010812f009e 0x5bc21540218162) (w 0x19c423386b28053 0x52e6898858809f 0x1e3c01b4159825e 0xc7c00f800b109a)) (q (w 0x11ec0958441006f 0x21520acc0bd02b2 0x147c42680a10076 0x4bc0ac814b0016) (w 0x2c40f403b817a 0x2f669e84448143 0x284097414b822e 0x1f2a01dc03b02b3)))))))) (q (q (q (q (q (q (q (w 0x12441d41618266 0x344c42440498076 0x58c052885882c7 0x2f20b1c03b025e) (w 0x235c44c85d90236 0x53c0d6857f0cd6 0x6b42bf80db1076 0xec097801f0a3e)) (q (w 0x8402481150882 0x14740aa402182c6 0x1c3205ec6670b16 0x186430e839f1a72) (w 0x17ac104835500ca 0x199c26d88b3017a 0x215428e811907b6 0x2c4010883b0db6))) (q (q (w 0xfc024803b025e 0x32402a40218882 0x4bc01080a08077 0x194c0fd402190ae) (w 0x12602c804301ea 0x121445e893b11a1 0xa445e4065891a 0x208c6c48c0d07a2)) (q (w 0xa60d6811b0b9e 0x116c2ff80b710c5 0xc40058021025e 0x4bc005880705b6) (w 0x20ec467816a8143 0x4bc0528441100a 0x842ff88590e56 0x15205bc855003e)))) (q (q (q (w 0x15a40d18931053e 0x200c00781350b9a 0x253c018835b06e2 0x199c2c68129006a) (w 0x2c05880b70a3a 0x4bc42c80a50256 0x280c1c4400f8142 0x116c09686df123e)) (q (w 0x1a1c09786a5005e 0x3c40280210bfe 0x3a140d980d0801f 0x842e7831f0892) (w 0x1bac398835e8063 0x22f426587b10f72 0x18bc338855b07a2 0x1ac408289270212))) (q (q (w 0x26c42c40a18b9e 0x1cac018801f0137 0x2f622080210bfe 0x4443d280c7091d) (w 0x38742d286f10202 0x38bc4688a33003e 0x319c19285cf0cd6 0x2b1458f40c78042)) (q (w 0x16943358111130a 0x387441d81330193 0x319c19285cf1466 0x110401880bd018e) (w 0x215401085ff0e56 0x2f6048851a8063 0xc0c61d872f0189 0x152062c8f3072e))))) (q (q (q (q (w 0x1fbc0e782090182 0x20ec42c8a050a42 0xac65680350042 0x4ac2a283bd06e2) (w 0x3c00581290162 0x14742c6800b0286 0xdc41d400f8062 0xc42c68143001e)) (q (w 0x3e220800b0256 0xae007809f0041 0xa444580a51089 0x161c05b802b06f6) (w 0x8400f800b0a3e 0xae097800f0882 0x7c40288cf021d 0x12a018c12f0882))) (q (q (w 0x56c28d80b9028a 0x103c0fd80910ca6 0x136c058894d0292 0x2164018802a806b) (w 0x216401a87ee8063 0x8409786a50a42 0xac018811505ce 0x7c04d8339001e)) (q (w 0x116c01d8ba48057 0xc605888050206 0xb9c22280cf0095 0x21540768031022a) (w 0xce4220801f0162 0x168c31a829f0976 0x1284417879713da 0x175c25d8e19068e)))) (q (q (q (w 0x235c36f8899158a 0x1a942ff851f0b0e 0xc7c19c8687025e 0x19ac0078cd704e2) (w 0x247a018c0210056 0x21140d685cf0982 0x161c0144035805e 0x22642ea84448053)) (q (w 0xa442a403791ae 0x2c28f884d100a 0x161c01a8441003e 0x84097800f0062) (w 0x28dc08589a68053 0x3a5c07a800d005a 0x38428e838b070a 0x46c69e8036805b))) (q (q (w 0x15c201ac5870cd6 0x173401a81a3005a 0x1474220801f11ae 0x20ec01788050cce) (w 0xac005884d0062 0x4bc014851f001e 0x251a01ac0210bfe 0x15c42e68e1d0b4a)) (q (w 0x161c33581a3059e 0xde19283230a9e 0x17c3f7812711b9 0x11fc070802d006e) (w 0x136c333851d0222 0xac2c3802f100a 0xa441d851f001e 0xc401085ff025e)))))) (q (q (q (q (q (w 0x56401a8325062e 0x21fa010c03f001f 0x7c0108003009a 0x2e005800f0196) (w 0x49c00680bd0129 0x1844a684af081e 0x201a007c4db01c2 0x20200fc83d005e)) (q (w 0x244034815b0272 0x3407d84608043 0xc6c3f482990042 0x3846268b090976) (w 0xc7c055812d1022 0x2d72010c8590cd6 0x10640558855004e 0xa600584590246))) (q (q (w 0x11641b9849b17a1 0x8417380df008a 0x2012010c00b0156 0x2012010c02118be) (w 0xe7a010c0211bf2 0xae4a68d79174e 0x38407981371609 0x2132016c12d015e)) (q (w 0x2112010c84f0042 0x4b40ae8377161a 0x11646fc8b89089a 0x20f441f8803008a) (w 0x8600580211086 0x2c00d807310b1 0xd600588528063 0x14c45a28b3d0a05)))) (q (q (q (w 0x59c3a48557006a 0x7ec1778022806f 0xdc2b987171146 0x2c240d184bb0b9a) (w 0x19cc1758edf1466 0x2aa4490820f01ce 0x59c00d8913068a 0x2c1ad831f0832)) (q (w 0xc434380e10226 0x14643a440238042 0x2aa410780e7184a 0x2132018cdd9068a) (w 0x1cc01840238046 0x59c011886d063e 0x20ec00580210036 0x3a84045402190a2))) (q (q (w 0x2162011c59d1c46 0x203418f80230126 0xc600585ff1222 0x317c42c8df10051) (w 0x342014c0210062 0x8546ec85cf04da 0x17fc18f8d490e92 0xc600581670036)) (q (w 0xde0358df10e91 0xa601080310051 0x254c0ad814714f1 0x13ac5cf8099024a) (w 0x346c07080c3029a 0x8c43380cd0056 0xc7c64b87f10d4a 0x2c43085ff13ba))))) (q (q (q (q (w 0x320c10a80368057 0xac403801b02ce 0x17fc3718029063e 0xa600580210d4a) (w 0x160401180ef10b1 0x2174005831f10da 0x1a942ff86e30052 0x11fc07140238042)) (q (w 0x106403f887d14e6 0x8c43b885f10d6 0x2c01085ff0d4a 0xb440240219076) (w 0x76401e80f08047 0x57c21581a51866 0x37418f8489000a 0xe7c25b80e4800b))) (q (q (w 0x30c0a68adf024a 0x253407087ef10aa 0xa642b8c9d10b2 0x35e40418127020d) (w 0x203c4a68adf073e 0x216401488110fd2 0x109464e80dd000a 0x1600580230042)) (q (w 0x2c00287d90045 0x2ec5cc400590a2 0x13ac1c28099173e 0x1fbc0818d1b1af2) (w 0x21642c8800b10aa 0xb42c3856b017e 0x325c35285ff0dc6 0x8418f8921000a)))) (q (q (q (w 0x1642888050016 0x2a2011c4c51a39 0x14428800b0036 0x25c2002c83b0042) (w 0x2f1c6848b750212 0x144274021820a 0x3409b8058800b 0x1b7414b8c608053)) (q (w 0x4cc036818b0276 0x1a94099811d0057 0xa54399402d800a 0xa607a80288063) (w 0x172016c02d1099 0x2c00280378036 0x9da016c851005a 0x1201dc2231782))) (q (q (w 0x40444c404580ba 0x122416f802103b6 0x59401d40218cd6 0x289447c85a11466) (w 0x8c6ad403b8b9e 0xff42e78ac715b6 0x2c3fa888102ca 0xee28c803a8097)) (q (w 0x2dd4571805b1525 0x316c5c880231a1e 0x35da011c1651b76 0x318409d8059019e) (w 0x1a940c586dd052e 0x2cc01840558266 0xc600588830096 0xc442b803b10a9))))))) (q (q (q (q (q (q (w 0x27fc6a486870672 0x3182018c00b0266 0x10c2fe85c503ca 0x1d6c329864f0d42) (w 0x199c1c58ba51862 0x1a0c6bc839f0062 0x25344ff80290012 0x29c09986a501c2)) (q (w 0xbc022846300aa 0x2144002802d084a 0xb600580368013 0x14943b386a70119) (w 0x226470a8e731526 0x2f1c34781db0202 0xbe684866b1162 0x24b2016c02d10a1))) (q (q (w 0x37040b8805f020a 0xc61cb87930e76 0x26004802d0009 0x21ac00d86a50055) (w 0x1419c800900ea 0x6c099811d0016 0xce4004807510d6 0x1fca015c00b000a)) (q (w 0x1d846308023175e 0x3dc01988710052 0x840c588590dae 0x4cc436802b10ba) (w 0x2403a886b0036 0x1600580050672 0x5d40024009816a 0x26004800500c6)))) (q (q (q (w 0x172010c2250281 0x21440048005021a 0x116c09680f8800b 0x12011c0050013) (w 0x52c1a3402b81fa 0xc7c00284f31552 0x19ac7538c4d07ae 0xce2bf8de4805b)) (q (w 0xde36a82dd109d 0xdc438811f1021 0x3f404b8808806f 0xb84498403b800a) (w 0x235c1eb81ad0afa 0x1614747831f1132 0x502021c0350cd6 0x24c40b98077053e))) (q (q (w 0x57c1a081a503aa 0x3a3c02180890eee 0x2164335803b0b0a 0xd4002831f006e) (w 0xee0118804806f 0x640ab806f1111 0x204200cc00508b6 0x216401d801905f2)) (q (w 0x1c200cc005109e 0x3cc09f8d871b6e 0x213a01dc45b025a 0xf46eb40238046) (w 0x7640ea89310026 0x4e0af8259034a 0x161400c831f000e 0x8c002845b006a))))) (q (q (q (q (w 0xc7c0a88012800f 0x161400c8339000a 0x1c42e80350046 0x1e0438805006e) (w 0x256424680fd100d 0x2012009c0050b4e 0xbe442c4007800e 0x45c5254019800a)) (q (w 0x57c222804f01b2 0x13cc0168d09018a 0x235c44c83d7000a 0xd4082866b1afa) (w 0x2132011c31f000e 0x8e002802301fa 0xe5457283030f3d 0x34240168d7d1c2a))) (q (q (w 0x1c00284f311ae 0xb6335831f006a 0xb401bc07b1099 0x13cc00c80230aee) (w 0x26a00cc035000a 0x8e00c800509e6 0x13cc70a832313f5 0xf1433587e7000a)) (q (w 0x6407f402d8a32 0x58441d4043800a 0xe7c09e8b92808b 0x1b6c26d8d5706aa) (w 0xc9403283c91076 0x121470a802d062e 0x14279802f08fe 0x10c01a80071a12)))) (q (q (q (w 0x112003c0190046 0xd400280070b0a 0x82003c84f0032 0x54c07188b30ca6) (w 0x2c254807700f2 0x1e00388568033 0x2132010c5a71c25 0x11c002804d0386)) (q (w 0x1a011c805000e 0x8e011802d821a 0x1c017c05710b1 0x313426480ac8087) (w 0x48c00380350b0a 0x8c021833905ce 0x1140e18804808b 0x33411b4045800a))) (q (q (w 0x132418180d5034a 0x31345f58ea702be 0x1342798033063e 0x16143358e8f000a) (w 0x1144038035000e 0x8c0218005009a 0x194c0714023800e 0x8e01680228067)) (q (w 0x67a00cc0191075 0xb60478141044a 0x54a00cc0190009 0x2c03b80ab005a) (w 0x8c00c884c805b 0x1e0038005009a 0x6607186530059 0x2c254803301d1)))))) (q (q (q (q (q (w 0x1e00388568047 0x94098402d8b2e 0x21545d2807d17a2 0xce422d8009005a) (w 0x213c402800509b6 0x2944458400990b2 0x12012c0051132 0x9c20b40338076)) (q (w 0x5b42ce80a31102 0x20bc28984f113da 0x12ec0198271068e 0x9444c85d70616) (w 0x13cc6f8890311ae 0x116c18f80070bfe 0x1a1c36f800b000a 0x1a9419c80070bfe))) (q (q (w 0x217422e850e804b 0xc0c185847f163e 0x25642eb85d50976 0x167446b889915b2) (w 0x1418f802510da 0x17fc00486870dbe 0x2c3528339000e 0xc0c1858dbe804b)) (q (w 0x4c44c85d70baa 0x16044ac8e1d1bde 0x94404880d0b3a 0x2c0038009063e) (w 0x22a400787f48013 0x143528885063e 0x4e00580070672 0x4dc01c8a3b06dd)))) (q (q (q (w 0x18414680f5001a 0x28426d80e11116 0x1b7c3fd80fd109a 0x17fc00284f30d4a) (w 0x1c290831f0672 0x1fba012c00b0012 0xce400286a5001e 0x160401280070a42)) (q (w 0x3e00380090026 0x103c0cf8091043d 0x49c4a68049001a 0x1fbc13384db01d6) (w 0x2c053800509e6 0xb442c88a910aa 0x3c1738007063e 0x2619c8009022a))) (q (q (w 0x1ee426589771c35 0x175c2ea8beb0942 0xc7c6f8889911ae 0x1c2ff800509e6) (w 0x26427800b0012 0x1cf404e400d9076 0x2404d400f8de2 0x210a009c00509e6)) (q (w 0x1c2bd85cf1bb6 0x32443040258016 0x387451983250056 0x1c2e7857b18ce) (w 0x2400980250266 0x173c2bd8ddb0016 0xa2012c013000e 0x171a013c13301c2))))) (q (q (q (q (w 0x9c0fd81bd0716 0x1734333800509b6 0x16042ce88551c3a 0x940068035000e) (w 0x24033400d8026 0xc406c8360804b 0x1427980211bba 0x19ac2ce8d930012)) (q (w 0xdc00380130b0e 0xd4012800509e6 0xbc004c84f001a 0x47158930801b) (w 0x2e0c298800f0c66 0xc2c2eb8d6912fe 0x37bc46b88990606 0x242ce858112b2))) (q (q (w 0x340038df10cd6 0x60058853063e 0xd1c181882f0039 0x175c25d84c71c32) (w 0x9c446b8899158a 0x1418f80010b0e 0x17fc19c86df0012 0x1a940068687000e)) (q (w 0x34c011801e8003 0x3e0048005009a 0x3c009c10d0011 0x434028400f8002) (w 0x7600580090002 0x140268019003d 0x34539847f0012 0x74009800b000e)))) (q (q (q (w 0x62000c001001e 0xfa002c00b0952 0x10413140078002 0x442d400981e6) (w 0xc0968008801b 0x1a004c805001a 0x2162004c009021a 0x32a007c00d097a)) (q (w 0x5c42740138002 0x4600887ee802f 0x4400480151075 0xd400b80090b0a) (w 0x3c42b88050026 0x3e428800d0026 0x3c42b807704dd 0x14a007c00d0026))) (q (q (w 0x232c09088571dd6 0x2014006800f09e6 0x43400d400f8026 0x3c008c00b0012) (w 0x35c006400f90a2 0x3e00080cb001e 0x12a4004800b0031 0x76401e8534802b)) (q (w 0x1f6c2f28d3f042a 0xfe44bd87910e02 0x2e2c28a8a35123a 0x17fc0ca885312ee) (w 0x1c042885904e2 0x4004858710a2 0xd0a003c00f0016 0x2e0008011021a))))))))) (q (w 0x5400080070195 0x43401f40078026 0x2c0338001000e 0x1c00280ca800f) (w 0x621280090002 0x80030019 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h14 h15 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h91 h94 h100 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u27 := (R (R (R Z4053 u36 36) u91 91) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3923,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2033 u36 36),Z2860⟩,⟨⟨(R u78 Z287 78),Z4141,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1215,Z2330,(R u121 Z3144 121)⟩,⟨(R u78 Z504 78),Z1501,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3359⟩,⟨Z903,(R (R Z1788 u33 33) u36 36),(R u60 Z2658 60),Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),(R u121 Z2106 121),Z2902⟩,⟨(R Z349 u69 69),(R u57 (R u27 Z1239 27) 57),(R u78 Z2362 78),(R Z3209 u94 94)⟩,⟨Z606,Z1562,Z2544,Z3428⟩,⟨(R Z934 u81 81),Z1905,Z2766,Z3694⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4070,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R Z1154 u151 151),Z2170,(R u121 Z2935 121)⟩,⟨(R u11 (R u1 Z408 1) 11),Z1316,Z2387,Z3260⟩,⟨(R u79 Z657 79),Z1620,Z2586,Z3495⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1939 101),Z2797,Z3773⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4116,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1191,(R (R Z2273 u100 100) u124 124),(R u121 Z2982 121)⟩,⟨(R Z481 u14 14),(R (R Z1442 u91 91) u124 124),(R u79 Z2418 79),(R Z3313 u124 124)⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1732,(R (R Z2619 u59 59) u179 179),Z3551⟩,⟨Z1021,(R u101 Z1987 101),(R Z2829 u53 53),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2046,Z2875⟩,⟨⟨(R u78 Z293 78),Z4150,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1219,Z2341,Z3166⟩,⟨(R u27 (R u11 Z520 11) 27),Z1513,Z2478,Z3376⟩,⟨Z920,Z1810,(R Z2670 u36 36),Z3645⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4035,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2909⟩,⟨Z372,(R u57 (R u27 Z1251 27) 57),(R u78 Z2368 78),Z3226⟩,⟨(R (R Z613 u75 75) u80 80),(R u79 Z1582 79),Z2551,Z3445⟩,⟨Z943,(R u37 Z1910 37),Z2771,Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1166 85),Z2204,(R u121 Z2939 121)⟩,⟨(R u65 Z440 65),Z1338,Z2399,Z3292⟩,⟨(R u78 Z715 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2591,Z3506⟩,⟨Z992,Z1958,(R Z2803 u117 117),Z3811⟩⟩,⟨⟨⟨Z173,Z4123,Z173,Z173⟩,Z1195,(R u37 Z2284 37),Z3105⟩,⟨Z489,(R u21 Z1449 21),Z2425,Z3318⟩,⟨Z797,Z1756,Z2642,Z3602⟩,⟨Z1030,(R u101 Z1997 101),Z2838,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3936,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),Z2053,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u79 Z331 79),Z4164,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1223,(R Z2352 u14 14),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u11 Z532 11) 27),(R Z1524 u14 14),(R Z2485 u80 80),Z3412⟩,⟨Z924,(R u37 Z1873 37),Z2686,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),Z2154,(R u57 Z2925 57)⟩,⟨(R Z377 u136 136),(R (R Z1282 u81 81) u91 91),Z2372,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1589 79),(R (R Z2562 u58 58) u178 178),Z3469⟩,⟨(R u27 Z953 27),(R u37 Z1914 37),(R Z2778 u53 53),Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4105 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),(R Z2220 u75 75),(R u121 Z2943 121)⟩,⟨Z462,(R u27 (R u11 Z1353 11) 27),Z2409,Z3299⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z1654 u94 94),Z2601,Z3522⟩,⟨Z1001,(R u37 Z1969 37),Z2812,Z3817⟩⟩,⟨⟨⟨Z181,Z4129,Z181,Z181⟩,Z1200,(R (R Z2299 u41 41) u173 173),(R u57 Z3117 57)⟩,⟨(R u78 Z496 78),(R u21 Z1462 21),Z2429,Z3323⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1760 u97 97) u100 100),Z2646,Z3609⟩,⟨Z1037,Z2009,Z2842,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4019,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1084 21),(R u121 Z2093 121),Z2889⟩,⟨(R u79 Z335 79),Z1227,Z2356,Z3205⟩,⟨(R u11 Z567 11),(R u27 Z1554 27),(R u57 Z2490 57),Z3420⟩,⟨Z928,(R u101 Z1889 101),(R (R Z2699 u100 100) u124 124),Z3670⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,(R u21 Z1141 21),Z2166,(R u121 Z2931 121)⟩,⟨(R Z403 u80 80),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2376,Z3245⟩,⟨(R u79 (R u78 Z648 78) 79),Z1606,(R (R Z2567 u58 58) u178 178),Z3473⟩,⟨Z968,(R u101 Z1934 101),Z2793,Z3757⟩⟩,⟨⟨⟨Z149,(R (R Z4112 u36 36) u100 100),Z149,Z149⟩,Z1187,Z2253,(R u121 Z2978 121)⟩,⟨Z474,Z1431,Z2414,Z3306⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R (R Z1658 u80 80) u94 94),Z2613,Z3546⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1973 37),Z2823,Z3823⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z4134,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1205,(R u101 Z2316 101),(R u121 Z3132 121)⟩,⟨Z500,(R u85 Z1488 85),Z2444,Z3328⟩,⟨Z897,Z1782,Z2651,Z3632⟩,⟨Z1041,Z2025,Z2852,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R Z2034 u36 36),Z2862⟩,⟨⟨(R u78 Z288 78),Z4144,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1216,Z2332,(R u121 Z3150 121)⟩,⟨Z505,Z1504,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3372⟩,⟨(R Z904 u17 17),(R (R Z1789 u33 33) u36 36),Z2660,Z3641⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4030,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1106 85),(R u121 Z2109 121),Z2906⟩,⟨Z353,(R u57 Z1242 57),(R u78 Z2365 78),(R Z3210 u94 94)⟩,⟨Z607,(R u27 Z1566 27),Z2545,Z3430⟩,⟨Z936,(R u37 Z1906 37),Z2767,Z3696⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4071,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u85 Z1156 85),(R u11 Z2188 11),(R u121 Z2936 121)⟩,⟨(R u1 Z411 1),(R Z1335 u94 94),Z2388,Z3261⟩,⟨(R u79 Z660 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2588,Z3500⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1940 101),Z2798,Z3774⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4117,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1192,(R (R Z2275 u100 100) u124 124),(R u121 Z3036 121)⟩,⟨(R Z484 u14 14),(R (R Z1443 u91 91) u124 124),Z2420,(R Z3315 u124 124)⟩,⟨Z794,(R (R Z1734 u33 33) u36 36),Z2626,Z3598⟩,⟨Z1023,(R u101 Z1988 101),(R Z2830 u53 53),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,Z2047,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z296 u69 69),Z4152,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1220,Z2343,Z3168⟩,⟨(R u11 Z521 11),Z1515,Z2482,Z3380⟩,⟨Z921,Z1811,Z2674,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4038 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1128 u94 94),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2910⟩,⟨(R Z374 u136 136),(R u121 Z1268 121),Z2369,Z3227⟩,⟨(R (R Z614 u75 75) u80 80),Z1583,Z2553,Z3446⟩,⟨(R u27 Z944 27),(R u37 Z1911 37),(R Z2775 u53 53),Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1167 85),Z2217,(R u121 Z2940 121)⟩,⟨(R u65 Z449 65),(R Z1339 u94 94),(R Z2404 u15 15),Z3293⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z1639,Z2592,Z3517⟩,⟨Z993,(R u37 Z1959 37),(R Z2804 u117 117),Z3813⟩⟩,⟨⟨⟨Z175,Z4124,Z175,Z175⟩,Z1196,(R u37 Z2285 37),(R u57 Z3106 57)⟩,⟨(R u78 Z491 78),(R u21 Z1452 21),(R u79 Z2426 79),Z3319⟩,⟨(R (R Z798 u14 14) u15 15),Z1757,Z2643,Z3603⟩,⟨Z1033,(R u101 Z1998 101),Z2839,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3938,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),Z2057,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z332,Z4167,Z332,Z332⟩,Z1224,(R Z2353 u14 14),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R u11 Z534 11) u15 15),(R Z1525 u14 14),(R Z2486 u80 80),Z3415⟩,⟨Z925,(R u37 Z1875 37),(R (R Z2694 u100 100) u124 124),Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1132 21),Z2158,(R u57 Z2927 57)⟩,⟨Z392,Z1288,(R u78 Z2373 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1595 79),(R (R Z2563 u58 58) u178 178),Z3470⟩,⟨(R u27 Z954 27),(R Z1931 u166 166),Z2790,Z3753⟩⟩,⟨⟨⟨(R Z139 u75 75),(R (R Z4106 u36 36) u100 100),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1171 85),(R Z2221 u75 75),(R u121 Z2944 121)⟩,⟨Z463,(R u27 (R u11 Z1355 11) 27),Z2411,Z3300⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R Z1655 u80 80) u94 94),Z2604,Z3524⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1970 37),Z2813,Z3818⟩⟩,⟨⟨⟨Z184,Z4131,Z184,Z184⟩,Z1201,(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨(R u78 Z497 78),(R Z1470 u157 157),Z2435,Z3325⟩,⟨Z883,(R (R Z1761 u97 97) u100 100),Z2647,Z3610⟩,⟨Z1038,Z2011,Z2849,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4022 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1085 21),(R u121 Z2096 121),Z2892⟩,⟨Z336,Z1228,Z2358,(R Z3206 u94 94)⟩,⟨(R u11 Z570 11),Z1557,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3424⟩,⟨Z929,(R u101 Z1891 101),Z2753,Z3690⟩⟩,⟨⟨⟨Z88,(R (R Z4067 u36 36) u100 100),Z88,Z88⟩,(R u21 Z1142 21),Z2167,(R u121 Z2932 121)⟩,⟨(R Z404 u80 80),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3252⟩,⟨(R u78 Z650 78),Z1608,Z2579,Z3475⟩,⟨Z969,(R u101 Z1936 101),Z2794,Z3765⟩⟩,⟨⟨⟨Z152,(R (R Z4113 u36 36) u100 100),Z152,Z152⟩,Z1188,Z2256,(R u121 Z2979 121)⟩,⟨Z475,Z1432,(R u79 Z2415 79),Z3310⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1712,(R (R Z2615 u59 59) u179 179),Z3547⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1983 u167 167),Z2824,Z3824⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4137,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1206,(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨Z501,(R u85 Z1490 85),Z2450,Z3351⟩,⟨Z898,Z1784,(R u60 Z2652 60),Z3633⟩,⟨(R u21 Z1044 21),Z2026,(R Z2855 u117 117),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3928 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R Z2036 u36 36),Z2863⟩,⟨⟨(R u78 Z290 78),Z4146,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1217,Z2335,(R Z3155 u117 117)⟩,⟨(R u27 (R u11 Z515 11) 27),Z1507,Z2467,Z3373⟩,⟨(R Z906 u17 17),Z1808,(R u60 Z2662 60),Z3642⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1108 85),Z2117,Z2907⟩,⟨Z370,(R u57 Z1245 57),Z2366,Z3211⟩,⟨Z611,(R u27 Z1571 27),Z2547,Z3441⟩,⟨(R u27 Z941 27),(R u37 Z1907 37),Z2768,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨(R u11 (R u1 Z417 1) 11),(R Z1336 u94 94),Z2390,Z3262⟩,⟨(R u78 Z702 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2589,Z3501⟩,⟨Z989,(R u101 Z1941 101),Z2799,Z3795⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4120,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1193,Z2276,(R u121 Z3037 121)⟩,⟨(R u78 Z486 78),(R (R Z1444 u91 91) u124 124),(R u79 Z2421 79),(R Z3316 u124 124)⟩,⟨Z795,(R (R Z1735 u33 33) u36 36),Z2639,Z3599⟩,⟨Z1028,(R u101 Z1995 101),(R Z2832 u53 53),Z3871⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3932,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1077 21),Z2051,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4153,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1221,Z2346,Z3178⟩,⟨(R u27 (R u11 Z522 11) 27),Z1518,(R Z2483 u80 80),Z3384⟩,⟨Z922,(R (R Z1813 u97 97) u100 100),Z2677,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4039,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1129,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2911⟩,⟨(R Z375 u136 136),(R u121 Z1271 121),(R u78 Z2370 78),Z3231⟩,⟨(R (R Z616 u75 75) u80 80),(R u79 Z1587 79),Z2557,Z3447⟩,⟨(R u27 Z945 27),(R u37 Z1912 37),(R Z2776 u53 53),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4103 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1168 85),(R Z2218 u75 75),(R u121 Z2941 121)⟩,⟨(R Z455 u75 75),(R Z1340 u94 94),(R Z2406 u15 15),Z3294⟩,⟨(R (R u78 Z719 78) u80 80),Z1650,Z2593,Z3519⟩,⟨Z995,(R u37 Z1960 37),Z2806,Z3814⟩⟩,⟨⟨⟨Z178,Z4125,Z178,Z178⟩,Z1197,(R u37 Z2290 37),(R u57 Z3111 57)⟩,⟨(R u78 Z492 78),(R u21 Z1456 21),(R u79 Z2427 79),Z3321⟩,⟨(R (R Z799 u14 14) u15 15),Z1758,Z2644,Z3604⟩,⟨Z1035,(R u101 Z1999 101),Z2840,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3939,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),(R Z2058 u100 100),Z2887⟩,⟨Z333,Z1225,(R Z2354 u14 14),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z565,(R Z1526 u14 14),(R Z2487 u80 80),Z3417⟩,⟨Z926,(R u37 Z1879 37),(R (R Z2697 u100 100) u124 124),Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4046,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),Z2164,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨(R Z400 u80 80),Z1296,(R u78 Z2374 78),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u79 Z1599 79),(R (R Z2565 u58 58) u178 178),Z3471⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),Z2791,Z3755⟩⟩,⟨⟨⟨Z141,(R (R Z4107 u36 36) u100 100),Z141,Z141⟩,Z1180,(R Z2222 u75 75),(R u121 Z2945 121)⟩,⟨Z469,(R u27 (R u11 Z1358 11) 27),(R u79 Z2412 79),Z3304⟩,⟨(R u79 Z764 79),(R (R Z1656 u80 80) u94 94),Z2606,Z3525⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1971 37),Z2814,Z3820⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4132,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1202,(R u101 Z2311 101),(R u57 Z3124 57)⟩,⟨(R u78 Z498 78),(R u85 Z1484 85),Z2437,Z3326⟩,⟨Z894,(R (R Z1762 u97 97) u100 100),Z2648,Z3611⟩,⟨Z1039,Z2019,Z2850,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1102 u150 150),(R u121 Z2100 121),Z2895⟩,⟨(R u79 Z343 79),Z1231,(R u78 Z2359 78),(R Z3207 u94 94)⟩,⟨Z576,(R u27 Z1558 27),(R u121 Z2516 121),Z3425⟩,⟨(R Z930 u81 81),(R u101 Z1895 101),Z2764,Z3691⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4068,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u21 Z1143 21),Z2168,(R u121 Z2933 121)⟩,⟨(R Z405 u80 80),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3258⟩,⟨(R u78 Z654 78),Z1609,Z2580,Z3488⟩,⟨Z972,(R u101 Z1937 101),Z2795,Z3767⟩⟩,⟨⟨⟨Z155,Z4114,Z155,Z155⟩,Z1189,Z2262,(R u121 Z2980 121)⟩,⟨Z479,Z1434,Z2416,(R Z3311 u124 124)⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1729,(R (R Z2616 u59 59) u179 179),Z3548⟩,⟨Z1019,(R u101 Z1985 101),(R Z2827 u53 53),Z3825⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4139,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1213,Z2325,(R u121 Z3138 121)⟩,⟨(R u78 Z502 78),(R u85 Z1493 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3352⟩,⟨Z899,Z1785,Z2654,Z3635⟩,⟨(R u21 Z1046 21),Z2031,(R Z2856 u117 117),Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3929,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1066 85),Z2045,Z2869⟩,⟨⟨(R u78 Z291 78),Z4147,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1218,Z2340,Z3158⟩,⟨(R u11 Z516 11),Z1511,Z2473,Z3375⟩,⟨(R Z908 u17 17),Z1809,(R u60 Z2665 60),Z3644⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4033,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1109 85),Z2135,Z2908⟩,⟨Z371,(R u57 (R u27 Z1248 27) 57),Z2367,Z3225⟩,⟨(R (R Z612 u75 75) u80 80),(R Z1577 u15 15),Z2548,Z3443⟩,⟨Z942,(R u37 Z1908 37),Z2770,Z3745⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4075,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),Z2201,(R u121 Z2938 121)⟩,⟨(R u11 (R u1 Z420 1) 11),(R Z1337 u94 94),Z2394,Z3263⟩,⟨(R u78 Z706 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2590,Z3505⟩,⟨Z990,Z1957,(R Z2802 u117 117),Z3810⟩⟩,⟨⟨⟨Z172,Z4122,Z172,Z172⟩,Z1194,(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨Z488,(R (R Z1445 u91 91) u124 124),(R u79 Z2424 79),Z3317⟩,⟨Z796,Z1755,Z2641,Z3601⟩,⟨Z1029,(R u101 Z1996 101),Z2837,Z3872⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,(R u21 Z1078 21),Z2052,(R Z2882 u184 184)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4163,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1222,(R Z2351 u14 14),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u11 Z528 11) 27),(R Z1521 u14 14),(R Z2484 u80 80),Z3385⟩,⟨Z923,(R (R Z1814 u97 97) u100 100),Z2680,Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R Z376 u136 136),(R u121 Z1280 121),(R u78 Z2371 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z617 u80 80),Z1588,Z2560,Z3449⟩,⟨Z946,(R u37 Z1913 37),(R Z2777 u53 53),Z3750⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4104 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1169 85),(R Z2219 u75 75),(R u121 Z2942 121)⟩,⟨Z459,(R u27 Z1352 27),(R Z2408 u15 15),Z3298⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R (R Z1653 u80 80) u94 94),Z2594,Z3521⟩,⟨Z996,(R u37 Z1961 37),Z2811,Z3816⟩⟩,⟨⟨⟨Z179,Z4126,Z179,Z179⟩,Z1199,(R u37 Z2291 37),(R u57 Z3112 57)⟩,⟨Z495,(R u21 Z1458 21),(R u79 Z2428 79),Z3322⟩,⟨(R (R Z800 u14 14) u15 15),(R (R Z1759 u97 97) u100 100),Z2645,Z3608⟩,⟨Z1036,(R u101 Z2000 101),Z2841,(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4017,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1083 21),(R Z2060 u100 100),Z2888⟩,⟨(R u79 Z334 79),Z1226,(R Z2355 u14 14),Z3196⟩,⟨(R u11 Z566 11),Z1553,Z2488,Z3418⟩,⟨Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2698 u100 100) u124 124),Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),Z2165,(R u121 Z2930 121)⟩,⟨(R Z401 u80 80),Z1305,(R u78 Z2375 78),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1601 u91 91),(R (R Z2566 u58 58) u178 178),Z3472⟩,⟨(R Z959 u17 17),(R u101 Z1933 101),Z2792,Z3756⟩⟩,⟨⟨⟨Z147,(R (R Z4110 u36 36) u100 100),Z147,Z147⟩,Z1182,Z2250,(R u121 Z2977 121)⟩,⟨Z473,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2413,Z3305⟩,⟨(R u79 Z765 79),(R Z1657 u80 80),Z2607,Z3545⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1972 37),Z2815,Z3821⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4133,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1203,(R u101 Z2313 101),(R Z3129 u53 53)⟩,⟨Z499,(R u85 Z1487 85),Z2439,Z3327⟩,⟨Z896,Z1765,(R u60 Z2649 60),Z3613⟩,⟨Z1040,Z2020,Z2851,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1103 85),(R u121 Z2102 121),Z2901⟩,⟨(R u79 Z344 79),Z1235,Z2361,(R Z3208 u94 94)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u27 Z1560 27),Z2541,Z3427⟩,⟨(R Z932 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2765,Z3692⟩⟩,⟨⟨⟨(R u11 (R u1 Z99 1) 11),Z4069,(R u11 (R u1 Z99 1) 11),(R u11 (R u1 Z99 1) 11)⟩,(R u21 Z1144 21),Z2169,(R u121 Z2934 121)⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2385,Z3259⟩,⟨(R u79 Z656 79),Z1614,Z2583,Z3491⟩,⟨Z981,(R u101 Z1938 101),Z2796,Z3769⟩⟩,⟨⟨⟨Z158,Z4115,Z158,Z158⟩,Z1190,(R (R Z2270 u100 100) u124 124),(R u121 Z2981 121)⟩,⟨(R Z480 u14 14),Z1437,(R u79 Z2417 79),(R Z3312 u124 124)⟩,⟨(R (R u79 Z774 79) u80 80),Z1730,(R (R Z2618 u59 59) u179 179),Z3550⟩,⟨Z1020,(R u101 Z1986 101),(R Z2828 u53 53),Z3854⟩⟩,⟨⟨⟨Z285,Z4140,Z285,Z285⟩,Z1214,Z2329,(R u121 Z3143 121)⟩,⟨(R u78 Z503 78),(R Z1496 u94 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3353⟩,⟨Z901,(R (R Z1787 u33 33) u36 36),(R u60 Z2656 60),Z3637⟩,⟨(R u21 Z1050 21),(R Z2032 u36 36),Z2859,Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

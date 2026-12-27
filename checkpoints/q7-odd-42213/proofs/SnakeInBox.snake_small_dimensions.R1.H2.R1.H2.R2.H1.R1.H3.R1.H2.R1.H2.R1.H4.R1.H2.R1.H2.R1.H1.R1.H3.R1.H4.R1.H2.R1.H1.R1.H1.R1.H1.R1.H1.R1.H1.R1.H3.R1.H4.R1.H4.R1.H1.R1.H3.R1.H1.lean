import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657945423896) (lf 57349) (lf 57349)) (lf 6641602578041397330052) (lf 1614019) (lf 16712016101)) (node (node (lf 92919001325703) (lf 1925315) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 1679437) (lf 1859763)) (node (lf 46732801122323) (lf 3959840787) (lf 51132995510293) (lf 3293443)) (node (lf 155037179789339) (lf 12819341499) (lf 6376054863) (lf 3227973))) (node (node (node (lf 2483101701) (lf 14228414548) (lf 2483101701) (lf 2483101701)) (lf 15503581351) (lf 125907840311429) (lf 7315693645)) (node (node (lf 13758505101) (lf 126459138850916) (lf 13758505101) (lf 13758505101)) (lf 4228259887) (lf 14832738445) (lf 2056315)) (node (lf 99516071190661) (lf 32988905898004) (lf 47834259308566) (lf 3227927)) (node (lf 120958896734348) (lf 11658900734477227950124) (lf 17181688016) (lf 3211601))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 128105521160359) (lf 127008023044231) (lf 7449927759)) (node (lf 26940249612297) (lf 8781505959783715618958) (lf 14027448463) (lf 68727664902204)) (node (lf 118207768879251) (lf 16577257623) (lf 16846135515) (lf 3309861)) (node (lf 158333969637392) (lf 16980091053) (lf 130307766132933) (lf 3309923))) (node (node (node (lf 13355901063) (lf 136351522422836) (lf 13355901063) (lf 13355901063)) (lf 876603) (lf 745549) (lf 7248412720)) (node (lf 3422724115) (lf 91880723694654925561987088) (lf 14027432081) (lf 8188182622)) (node (lf 13745439023113) (lf 16711622809) (lf 1810651) (lf 3195187)) (node (lf 29140078338053) (lf 35738356162593) (lf 60480052314150) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 15771828248) (lf 1106053) (lf 1106053)) (lf 1368103) (lf 1613893) (lf 1117020816129425576)) (node (node (lf 92918464454789) (lf 125358553464916) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 6241755205) (lf 16712130775)) (node (lf 46732801122309) (lf 12148170899) (lf 50583239688212) (lf 3178761)) (node (lf 14698111123) (lf 16845856923) (lf 14967038159) (lf 3162439))) (node (node (node (lf 2483200005) (lf 15302156388) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 56630687948871) (lf 7315497005)) (node (node (lf 13758734477) (lf 138553766936676) (lf 13758734477) (lf 13758734477)) (lf 4228243471) (lf 5436465223) (lf 1007707)) (node (lf 14295408773) (lf 103915996881045) (lf 999917328870719638) (lf 3162395)) (node (lf 14966546575) (lf 12685107381) (lf 13060772241828668530722) (lf 3178845))) (node (node (node (lf 2617319431) (lf 11275165736) (lf 2617319431) (lf 2617319431)) (lf 128105521225897) (lf 13356277897) (lf 7449927727)) (node (lf 2951623176328392572936) (lf 3288719401) (lf 16040845519) (lf 68726725247036)) (node (lf 10268893319) (lf 1107986675349635222) (lf 14698569883) (lf 3227943)) (node (lf 417827) (lf 4362592303) (lf 1062977070778040484) (lf 3309933))) (node (node (node (lf 13745036271623) (lf 117660629778496) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 876635) (lf 811091)) (node (lf 3025491222364862709779) (lf 106114751766697) (lf 6107603027) (lf 67077592039486)) (node (lf 17593863946260) (lf 136901614280873) (lf 14832804045) (lf 3326259)) (node (lf 88255274378863047984037892) (lf 35738289045536) (lf 131407143297191) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 11275624488) (lf 1204359) (lf 1204359)) (lf 10846892702916925472774) (lf 1459221259950268420) (lf 876643)) (node (node (lf 11342520453) (lf 136353669906516) (lf 11342520453) (lf 11342520453)) (lf 11611185293) (lf 14027432133) (lf 2023639)) (node (lf 99516071190675) (lf 1482805) (lf 117112082825364) (lf 3211535)) (node (lf 14832328853) (lf 68723839311931) (lf 14967038159) (lf 3342663))) (node (node (node (lf 10000343173) (lf 1335403) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 14430101703) (lf 139104127590605)) (node (node (lf 96216999387271) (lf 138553901154406) (lf 96216999387271) (lf 96216999387271)) (lf 11879702671) (lf 7449731143) (lf 16846119099)) (node (lf 1237015) (lf 846776247694688404) (lf 1794139) (lf 3244321)) (node (lf 104463940632718) (lf 12953559221) (lf 59930162520133) (lf 3342685))) (node (node (node (lf 4764917767) (lf 105565196386356) (lf 4764917767) (lf 4764917767)) (lf 8560118005452542083208) (lf 15638077577) (lf 7449976913)) (node (lf 936828446616682632) (lf 26941055115281) (lf 5436465169) (lf 1153060609606910140)) (node (lf 14429642899) (lf 12416622761) (lf 68725718556749) (lf 3162411)) (node (lf 1466531) (lf 12953575599) (lf 1892455) (lf 3187075))) (node (node (node (lf 22541129293829) (lf 15772155968) (lf 22541129293829) (lf 22541129293829)) (lf 1925295) (lf 1794253) (lf 2056439)) (node (lf 14161191059) (lf 864788446912544936) (lf 14430150867) (lf 17249018049)) (node (lf 828746454143238280) (lf 136902151184537) (lf 1810637) (lf 3162431)) (node (lf 125905692598437) (lf 141300197728433) (lf 9076870068535266164902) (lf 138548129792016)))) (node (node (node (node (lf 1597587) (lf 12886237248) (lf 1597587) (lf 1597587)) (lf 11342766215) (lf 15369674949) (lf 1925347)) (node (node (lf 6198790635083801870468) (lf 14362173526) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218125) (lf 14832738501) (lf 1153058410315186360)) (node (lf 117110136283283) (lf 33538661720085) (lf 52232641470535) (lf 3277077)) (node (lf 103364428988556) (lf 68723839311917) (lf 140752388325584) (lf 3260747))) (node (node (node (lf 11074117765) (lf 16912769148) (lf 11074117765) (lf 11074117765)) (lf 26391030824968) (lf 14430036103) (lf 1067481769849749676)) (node (node (lf 13892706439) (lf 16913358972) (lf 13892706439) (lf 13892706439)) (lf 16040452263) (lf 4058707078566841466894) (lf 68727732019261)) (node (lf 10256777027746147745798) (lf 12819308695) (lf 6376087635) (lf 3178789)) (node (lf 122058542596238) (lf 16980123837) (lf 59380406698052) (lf 3318163))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 127556637982856) (lf 7382859856)) (node (lf 936845489248239752) (lf 35737416572945) (lf 14027448465) (lf 8255299679)) (node (lf 1761431) (lf 12953526425) (lf 12839492372788973043788) (lf 3309867)) (node (lf 55528357437477) (lf 1564847) (lf 61029808136231) (lf 10939924496))) (node (node (node (lf 9740061023700435124228) (lf 14362894422) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1417261) (lf 1925327) (lf 2056419)) (node (lf 7748434236364146507923) (lf 864788446778294416) (lf 14430134419) (lf 3195139)) (node (lf 101165338640520) (lf 4094124059) (lf 16980353237) (lf 3309887)) (node (lf 99517413499013) (lf 1153027620231151800) (lf 128108608659625) (lf 98966247473176))))) (node (node (node (node (node (lf 155653) (lf 125354526933016) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 1630403) (lf 136904835899561)) (node (node (lf 10268778631) (lf 16644595832) (lf 10268778631) (lf 10268778631)) (lf 7315234853) (lf 5436448837) (lf 1728691)) (node (lf 29138736029701) (lf 11289668610479358230546) (lf 50583239802948) (lf 3318163)) (node (lf 1269907) (lf 16845873339) (lf 1576312102422495310) (lf 3260741))) (node (node (node (lf 4630585349) (lf 14362001443) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 125908377182341) (lf 7315693613)) (node (node (lf 112711552868493) (lf 15301697636) (lf 112711552868493) (lf 112711552868493)) (lf 7449485359) (lf 15906480269) (lf 1024123)) (node (lf 117108257235077) (lf 103916265447589) (lf 51682885550102) (lf 3277079)) (node (lf 10403111055) (lf 106115557187765) (lf 17181671632) (lf 3244369))) (node (node (node (lf 7231862348606289805445) (lf 117659019165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222821) (lf 8486466157489704943750) (lf 909391)) (node (lf 44532435656713) (lf 1450033) (lf 14966972615) (lf 68727664771132)) (node (lf 10268893319) (lf 855785096216887446) (lf 14832853147) (lf 3326245)) (node (lf 1335331) (lf 9298023808194401697964) (lf 128108474179749) (lf 3342691))) (node (node (node (lf 13356032135) (lf 138550545711156) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 876621) (lf 1007715)) (node (lf 1812127763) (lf 106114751783081) (lf 1712273) (lf 8188182590)) (node (lf 18143619768329) (lf 106115288703145) (lf 139103053766869) (lf 3227955)) (node (lf 55528894341157) (lf 35738221944865) (lf 135805726957799) (lf 116557896908816)))) (node (node (node (node (lf 1204357) (lf 136349643374616) (lf 1204357) (lf 1204357)) (lf 25841275035655) (lf 55531042086981) (lf 1925227)) (node (node (lf 9731907717) (lf 126458065109076) (lf 9731907717) (lf 9731907717)) (lf 11879686285) (lf 7315497029) (lf 2040055)) (node (lf 10182836929063844724740) (lf 1532083) (lf 117112149942421) (lf 3293449)) (node (lf 14698111123) (lf 9224227824150620029082) (lf 1827031) (lf 3211591))) (node (node (node (lf 4630683653) (lf 15435874339) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 56630687883271) (lf 68726792429645)) (node (node (lf 918828891648401540) (lf 15435915366) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 6376005711) (lf 1007675)) (node (lf 14295670933) (lf 846777897163571364) (lf 1108007568553951382) (lf 3244315)) (node (lf 14966841499) (lf 139100906021045) (lf 15504023779) (lf 3244381))) (node (node (node (lf 4764803079) (lf 15771959336) (lf 4764803079) (lf 4764803079)) (lf 6789194545579406164104) (lf 15638077639) (lf 131407143362735)) (node (lf 2951695233922430500872) (lf 4362477615) (lf 16040714383) (lf 141304224653533)) (node (lf 118207768879239) (lf 1107989974287171734) (lf 9224371956933029675162) (lf 3260711)) (node (lf 811043) (lf 1432179870104240174) (lf 1044961022799544484) (lf 3342701))) (node (node (node (lf 22541129293831) (lf 125357211287616) (lf 22541129293831) (lf 22541129293831)) (lf 1925293) (lf 1486246157188972620) (lf 811059)) (node (lf 10134659219) (lf 97318390276241) (lf 5704933395) (lf 17249050873)) (node (lf 13745371906056) (lf 136901614280857) (lf 16980353237) (lf 3178813)) (node (lf 88255274414894044026257412) (lf 35738154827808) (lf 9076870068535266394310) (lf 9664552976)))) (node (node (node (node (lf 1335431) (lf 12080021539) (lf 1335431) (lf 1335431)) (lf 10847144907794593103878) (lf 14295867589) (lf 1007723)) (node (node (lf 10268844169) (lf 138552693194836) (lf 10268844169) (lf 10268844169)) (lf 15906218149) (lf 14832771277) (lf 2039929)) (node (lf 117108257235091) (lf 33538661834789) (lf 990909030104334484) (lf 3293455)) (node (lf 12684845197) (lf 68723570860085) (lf 17248805085) (lf 3162443))) (node (node (node (lf 11074084997) (lf 1925283) (lf 11074084997) (lf 11074084997)) (lf 26391030841380) (lf 15503843527) (lf 139104127590573)) (node (node (lf 11745239183) (lf 16643981419) (lf 11745239183) (lf 11745239183)) (lf 16040468655) (lf 5302181903) (lf 1135045110511911098)) (node (lf 47830433718291) (lf 846777897163456660) (lf 6376104027) (lf 3277089)) (node (lf 122056126677134) (lf 139101174472885) (lf 59930162520101) (lf 3211615))) (node (node (node (lf 4765048839) (lf 13087703092) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123400) (lf 127557309087940) (lf 7449976881)) (node (lf 7674638247921714299016) (lf 3288703017) (lf 5436448785) (lf 1153060609606779068)) (node (lf 14429642899) (lf 12416622745) (lf 1567303803656110156) (lf 3195179)) (node (lf 1859747) (lf 1581247) (lf 61029808365639) (lf 3219847))) (node (node (node (lf 22541666164741) (lf 136352327729216) (lf 22541666164741) (lf 22541666164741)) (lf 1532067) (lf 1925325) (lf 2023651)) (node (lf 10403111059) (lf 797232803100295312) (lf 14698586323) (lf 141304157634752)) (node (lf 84122707067016) (lf 9150449853405299277976) (lf 2072797) (lf 3211583)) (node (lf 99517145063557) (lf 141300197695665) (lf 9076870067985174806694) (lf 10200834072)))) (node (node (node (node (lf 873787397950718084) (lf 1597475) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503532199) (lf 14295801989) (lf 2056427)) (node (node (lf 1207006484530044932) (lf 15772336214) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 8707709976289488437388) (lf 15906480325) (lf 140754200477880)) (node (lf 10268876933) (lf 32988906012708) (lf 52232641372183) (lf 3293461)) (node (lf 120956615032972) (lf 68723570810925) (lf 14899970256) (lf 3293515))) (node (node (node (lf 13221601413) (lf 98967321215016) (lf 13221601413) (lf 13221601413)) (lf 97318121824421) (lf 15503777927) (lf 1135037413930401964)) (node (node (lf 13892968591) (lf 138555109113976) (lf 13892968591) (lf 13892968591)) (lf 12819226767) (lf 14027448519) (lf 68727731888189)) (node (lf 1252047976952643590) (lf 12416508055) (lf 8255168603) (lf 3195173)) (node (lf 999903581216882830) (lf 12685058221) (lf 59380406698020) (lf 3342687))) (node (node (node (lf 11208351879) (lf 126455917625396) (lf 11208351879) (lf 11208351879)) (lf 876589) (lf 127557309087880) (lf 7382859824)) (node (lf 1204243) (lf 4362477609) (lf 14027448465) (lf 8255299647)) (node (lf 14429642887) (lf 16711688377) (lf 1567320846287667276) (lf 3326251)) (node (lf 29139809902597) (lf 1581121) (lf 60480052543558) (lf 92368640737296))) (node (node (node (lf 84122371432583) (lf 15302418532) (lf 84122371432583) (lf 84122371432583)) (lf 3288703013) (lf 1794243) (lf 2056403)) (node (lf 1220629) (lf 1466419) (lf 14698569875) (lf 3227907)) (node (lf 101165338624136) (lf 4228341811) (lf 16980353229) (lf 3326271)) (node (lf 125906229502117) (lf 1153027620231151792) (lf 16712016103) (lf 105563317338136))))) (node (node (node (node (node (lf 155655) (lf 126454038577176) (lf 155655) (lf 155655)) (lf 8412526037914533249156) (lf 1728707) (lf 15638241449)) (node (node (lf 11342520455) (lf 16913031292) (lf 11342520455) (lf 11342520455)) (lf 7315365933) (lf 6241787981) (lf 1126035161941164210)) (node (lf 46730922074117) (lf 1482931) (lf 50583239802900) (lf 3326211)) (node (lf 1532059) (lf 16845889723) (lf 14967070935) (lf 3293509))) (node (node (node (lf 2483134469) (lf 14362632278) (lf 2483134469) (lf 2483134469)) (lf 15503515783) (lf 8412670172895966150788) (lf 8389501005)) (node (node (lf 11610988677) (lf 15772450916) (lf 11610988677) (lf 11610988677)) (lf 4228243495) (lf 8707854109071898083468) (lf 8389615707)) (node (lf 117110136316053) (lf 103916265447573) (lf 135804653068487) (lf 3293463)) (node (lf 12819062935) (lf 12953559227) (lf 1859683) (lf 3293521))) (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 97318121808009) (lf 14027382981) (lf 909359)) (node (lf 44533509398537) (lf 35737416622121) (lf 16040714439) (lf 563017030879117372)) (node (lf 1253527) (lf 1107989974287270054) (lf 16846151899) (lf 3162407)) (node (lf 303139) (lf 1564735) (lf 130307497435301) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 13087801408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 745551) (lf 1007699)) (node (lf 3422740499) (lf 97318524493969) (lf 1728595) (lf 8188051518)) (node (lf 18143619751945) (lf 106115288703129) (lf 14832853205) (lf 3277107)) (node (lf 55528894275589) (lf 35738289143856) (lf 131407277777095) (lf 117657408552976)))) (node (node (node (node (lf 1335429) (lf 138548666662936) (lf 1335429) (lf 1335429)) (lf 56628003282983) (lf 55531042021381) (lf 893035)) (node (node (lf 92919001325701) (lf 14227955796) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 5167947789) (lf 16577781975)) (node (lf 10182981059645083369476) (lf 1466515) (lf 120960574963908) (lf 3326217)) (node (lf 10403094669) (lf 1548349) (lf 1827023) (lf 3227975))) (node (node (node (lf 4630814725) (lf 15436374118) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 1468220762757849094) (lf 68726792429613)) (node (node (lf 1216014783430647814) (lf 15772467302) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879702695) (lf 7449747535) (lf 16980599003)) (node (lf 117110136283269) (lf 846777897163571348) (lf 1108003719927611542) (lf 3293467)) (node (lf 14966513807) (lf 16980091067) (lf 8634112179769926238370) (lf 3277149))) (node (node (node (lf 1543626759) (lf 136350717116456) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123428) (lf 14027382921) (lf 131407344877774)) (node (lf 2951695242168969052168) (lf 3288719377) (lf 8781650092566125265038) (lf 141304224653501)) (node (lf 14429659287) (lf 1107989973884518550) (lf 1810525) (lf 3309863)) (node (lf 1351843) (lf 12953575611) (lf 1062975421309026468) (lf 3285391))) (node (node (node (lf 22541666164743) (lf 126456722931776) (lf 22541666164743) (lf 22541666164743)) (lf 1433763) (lf 1695949) (lf 679987)) (node (lf 10403094675) (lf 106114751766673) (lf 6107619411) (lf 141304224751809)) (node (lf 17593863946248) (lf 106115288604825) (lf 1810645) (lf 3309885)) (node (lf 99517413531813) (lf 106115557171377) (lf 9076870068535266394278) (lf 15771762704)))) (node (node (node (node (lf 1597575) (lf 12080930868) (lf 1597575) (lf 1597575)) (lf 11745435815) (lf 15369609413) (lf 1941739)) (node (node (lf 11342585993) (lf 125358687682646) (lf 11342585993) (lf 11342585993)) (lf 12684992653) (lf 15906513101) (lf 141303956185273)) (node (lf 12147925139) (lf 33538661834773) (lf 120960574849172) (lf 3178773)) (node (lf 14832328845) (lf 35738221977645) (lf 17248805073) (lf 3195211))) (node (node (node (lf 13221568645) (lf 16644333688) (lf 13221568645) (lf 13221568645)) (lf 22542538801160) (lf 13893165191) (lf 130307497500845)) (node (node (lf 13892722831) (lf 16644923512) (lf 13892722831) (lf 13892722831)) (lf 12819226791) (lf 7449862223) (lf 2072701)) (node (lf 47830433718279) (lf 12416606375) (lf 6241869907) (lf 3293473)) (node (lf 122058542629014) (lf 12953559213) (lf 55531981545509) (lf 3244383))) (node (node (node (lf 10134560903) (lf 116560312827956) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034107016) (lf 114362498449544) (lf 7449747505)) (node (lf 936845489248256140) (lf 35737416605713) (lf 1513254010252525584) (lf 1139548160517701820)) (node (lf 1237127) (lf 16711622837) (lf 1567320846287716436) (lf 3244331)) (node (lf 1351717) (lf 12953575599) (lf 61029808365607) (lf 83572547584016))) (node (node (node (lf 22541666230281) (lf 138551351017536) (lf 22541666230281) (lf 22541666230281)) (lf 1925307) (lf 1695939) (lf 2023635)) (node (lf 14161207443) (lf 864788446912544912) (lf 14295916691) (lf 3162371)) (node (lf 101165338640532) (lf 4228358203) (lf 139103053717709) (lf 3244351)) (node (lf 125906229469349) (lf 869299194305118384) (lf 136904835916005) (lf 10939990040)))) (node (node (node (node (lf 1089541) (lf 1597603) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 15369543813) (lf 1941613)) (node (node (lf 9731940485) (lf 136353804124246) (lf 9731940485) (lf 9731940485)) (lf 1433647) (lf 13758931085) (lf 136905708339384)) (node (lf 12147957909) (lf 32988906012692) (lf 51682885648454) (lf 3326229)) (node (lf 120958896783508) (lf 11658630518499585720364) (lf 17181688028) (lf 3342667))) (node (node (node (lf 11074183301) (lf 105564391079976) (lf 11074183301) (lf 11074183301)) (lf 101716168335525) (lf 118211393151111) (lf 1957999)) (node (lf 927837190414786694) (lf 16040583343) (lf 14966989007) (lf 68726792364093)) (node (lf 10268893331) (lf 12819161239) (lf 4501428942933745877018) (lf 3227941)) (node (lf 35736342700049) (lf 139100905971885) (lf 55531914428452) (lf 3162467))) (node (node (node (lf 13355835527) (lf 12080472116) (lf 13355835527) (lf 13355835527)) (lf 483375) (lf 127557309071496) (lf 60480387940400)) (node (lf 1543675923) (lf 3288670225) (lf 1712333) (lf 8255168575)) (node (lf 1253401) (lf 12416524441) (lf 14832853205) (lf 3178801)) (node (lf 55528894308389) (lf 35738356260913) (lf 60480052543526) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 15436636262) (lf 92918464454791) (lf 92918464454791)) (lf 4094042157) (lf 1925339) (lf 2056371)) (node (lf 29138736029715) (lf 3959857203) (lf 8043744303020015894674) (lf 3252619)) (node (lf 155035032051730) (lf 3959840795) (lf 1826911) (lf 3350935)) (node (lf 125905692565637) (lf 1153027620231119024) (lf 136904835915945) (lf 13087473688))))) (node (node (node (node (node (lf 1161947396767268868) (lf 10201423896) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 8412526040113556504708) (lf 1859779) (lf 16712016041)) (node (node (lf 84122371432581) (lf 117661971955796) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 7315529805) (lf 16712130791)) (node (lf 46732801155093) (lf 12550840499) (lf 46734747664404) (lf 3350935)) (node (lf 1794203) (lf 12550824091) (lf 1827035) (lf 3342661))) (node (node (node (lf 4630618117) (lf 15301640227) (lf 4630618117) (lf 4630618117)) (lf 8486285992611741450374) (lf 1630279) (lf 8389500973)) (node (node (lf 13758472325) (lf 136354743648356) (lf 13758472325) (lf 13758472325)) (lf 7449468967) (lf 1695823) (lf 8389615675)) (node (lf 12147925125) (lf 101716973625493) (lf 1108007568553951430) (lf 3326231)) (node (lf 14966546583) (lf 139101174472891) (lf 6913040483) (lf 3342673))) (node (node (node (lf 1543577607) (lf 126455112319016) (lf 1543577607) (lf 1543577607)) (lf 101716705222793) (lf 15637995717) (lf 7449927759)) (node (lf 1771031555610981269512) (lf 26941189333009) (lf 13893165199) (lf 563017030879117372)) (node (lf 14429659287) (lf 1107989974287270038) (lf 14967070875) (lf 3211559)) (node (lf 319523) (lf 4362592315) (lf 1062977070778040516) (lf 3195245))) (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 876623) (lf 1007667)) (node (lf 5570224147) (lf 106114751783057) (lf 5839167571) (lf 7382745150)) (node (lf 144128933447761928) (lf 101716973658265) (lf 16980353243) (lf 3309875)) (node (lf 88253503491431971867082756) (lf 35738289143840) (lf 131407277777063) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (lf 56627600613383) (lf 1459212463857246212) (lf 909419)) (node (node (lf 10268778629) (lf 15772319828) (lf 10268778629) (lf 10268778629)) (lf 12684992677) (lf 7315628109) (lf 2023655)) (node (lf 10268876947) (lf 12550824083) (lf 120960574963860) (lf 3293453)) (node (lf 12684845205) (lf 35738222026805) (lf 14967070935) (lf 3293511))) (node (node (node (lf 9463472261) (lf 1925155) (lf 9463472261) (lf 9463472261)) (lf 26940786663433) (lf 1468229558850871302) (lf 110016824868412175078228012)) (node (node (lf 9731956871) (lf 136354877866086) (lf 9731956871) (lf 9731956871)) (lf 12819243183) (lf 6375989319) (lf 16980598971)) (node (lf 7822230218758660702340) (lf 828761849185206420) (lf 1108007568553853078) (lf 3178785)) (node (lf 14966841487) (lf 106115557138605) (lf 1876069) (lf 3293533))) (node (node (node (lf 2617434119) (lf 138549740404776) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 15638077637) (lf 131407344681134)) (node (lf 792713258540826760) (lf 35737416605737) (lf 1712209) (lf 1153060609606910172)) (node (lf 1237139) (lf 12953526453) (lf 68725718605909) (lf 3326247)) (node (lf 1368227) (lf 12953575611) (lf 1062977070777794724) (lf 3252619))) (node (node (node (lf 13745036271621) (lf 12885778496) (lf 13745036271621) (lf 13745036271621)) (lf 1532079) (lf 1679555) (lf 67076786634802)) (node (lf 12013707411) (lf 106114751733905) (lf 5839151123) (lf 17249050817)) (node (lf 17593863929864) (lf 136902151184553) (lf 16980353229) (lf 3326269)) (node (lf 95119098552453) (lf 141300197728441) (lf 9076843046387410583718) (lf 136349106503696)))) (node (node (node (node (lf 1335443) (lf 12885426211) (lf 1335443) (lf 1335443)) (lf 96218610196615) (lf 13758931077) (lf 1958123)) (node (node (lf 11342651529) (lf 126458199326806) (lf 11342651529) (lf 11342651529)) (lf 15906349229) (lf 14027432077) (lf 140754200477928)) (node (lf 14295408787) (lf 29140480991253) (lf 1761367) (lf 3227925)) (node (lf 14832607373) (lf 68723839311925) (lf 17248788689) (lf 3244363))) (node (node (node (lf 10000375941) (lf 16912449571) (lf 10000375941) (lf 10000375941)) (lf 26391030841352) (lf 15503909063) (lf 139104127393965)) (node (node (lf 11745222791) (lf 16912449643) (lf 11745222791) (lf 11745222791)) (lf 11745419407) (lf 7449731087) (lf 68727732019293)) (node (lf 1252013892092182534) (lf 12819308711) (lf 8255152219) (lf 3326241)) (node (lf 122058542629006) (lf 139101174472877) (lf 59930162274341) (lf 3293535))) (node (node (node (lf 11208302727) (lf 117659824472116) (lf 11208302727) (lf 11208302727)) (lf 385069) (lf 1044949476048404616) (lf 7315529777)) (node (lf 936845489248256136) (lf 4362477613) (lf 1712335) (lf 1153060608667254972)) (node (lf 14429642887) (lf 12953526441) (lf 1567320846287716428) (lf 3260715)) (node (lf 29140078370853) (lf 1564859) (lf 56631493189671) (lf 9663963152))) (node (node (node (lf 9739988966106397196292) (lf 14228676692) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944579064430754) (lf 1794255) (lf 2023603)) (node (lf 14161240211) (lf 864788446912512144) (lf 14698602707) (lf 3187075)) (node (lf 828746454143238280) (lf 4094124083) (lf 14832804045) (lf 3277119)) (node (lf 125905424130181) (lf 9445602264933595545776) (lf 15638257893) (lf 92369177608216)))) (node (node (node (node (lf 1409359877) (lf 14227767331) (lf 1409359877) (lf 1409359877)) (lf 11745419399) (lf 125908377247941) (lf 8389501029)) (node (node (lf 11611021453) (lf 138552827412566) (lf 11611021453) (lf 11611021453)) (lf 3288719399) (lf 15906611405) (lf 140754200363192)) (node (lf 14295441557) (lf 29140413874196) (lf 51682885648406) (lf 3211543)) (node (lf 120958896783500) (lf 11658900736126696767532) (lf 140752388325584) (lf 3178833))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 127007486173319) (lf 909415)) (node (lf 1187857) (lf 16040452239) (lf 16040730831) (lf 68727664902236)) (node (lf 10268893331) (lf 16577454247) (lf 14967087323) (lf 3260709)) (node (lf 158331889188880) (lf 16980091061) (lf 59380406452260) (lf 3228003))) (node (node (node (lf 11208417415) (lf 15772057652) (lf 11208417415) (lf 11208417415)) (lf 876591) (lf 647245) (lf 7382630448)) (node (lf 1812111379) (lf 4362477585) (lf 14027432081) (lf 7449862207)) (node (lf 18143619768341) (lf 16711622825) (lf 16980353243) (lf 3162419)) (node (lf 55528088969221) (lf 35738356260897) (lf 56631426072614) (lf 105562780467216))) (node (node (node (lf 9731907719) (lf 1597547) (lf 9731907719) (lf 9731907719)) (lf 7315267629) (lf 1053962173398220994) (lf 1859795)) (node (lf 46730922074131) (lf 3557187603) (lf 1744981) (lf 3260675)) (node (lf 155037179535378) (lf 4501284810151336230938) (lf 6376087639) (lf 3178821)) (node (lf 125906229436549) (lf 1153027620096901296) (lf 15638257833) (lf 116558433779736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd2a45ec5790da9 0xcca1a1c3430cee 0xd2e09381f90776 0xcca45fc305068d) (w 0x1b92460c12703e6 0x139c28f48c38d46 0x1afc3328502918b 0x232633286e4918f)) (q (w 0x2aa465c5ff08ad 0x41c18e48cd893a 0xec41b2832c919f 0x234e15f80bc91a3) (w 0x235633b86810bd9 0x11fa46bc63f0dc5 0x147a46cc58d0b0e 0x19ec28748db8cda))) (q (q (w 0x141246fc6cf11bb 0x4540cc48e189ce 0x50c00d48e38306 0x19d429748e5827a) (w 0x162421885298a52 0x1d2e3e6874a8a5f 0x239e37586f110e9 0x23a61b383651079)) (q (w 0x23ae1e783d504ed 0x1e52476c5a70bb5 0x181c34f48ef8fa6 0xd641ae883c91e3) (w 0x1fdc1ab87fa91e7 0x10dc2f748f591e6 0x23e6348834691ef 0x1b8247dc4370a59)))) (q (q (q (w 0x162c29548fd8d46 0x240633286e091ff 0x104c28649038a3a 0x241e2738506920b) (w 0x9da484c6a30dc5 0x7340f681f5114a 0x243621c85289217 0x4da1b4c36911e1)) (q (w 0x19dc196490f8e3e 0x244e17482769223 0x1b5248ac4130a29 0x1a2c34e49178946) (w 0x1c9248dc6071233 0xdb441d47038e06 0x1e6a392c8e910a2 0x98c23587590f72))) (q (q (w 0x2476344869a91d3 0x1a6a48fc2190691 0xc2419649218d16 0x240a492c1191247) (w 0x6a259c4b3096e 0xecc36944b78872 0x98c383875a9207 0x249e08f81728eb7)) (q (w 0xf4c494c2190685 0x24b633585bc9257 0x9da497c3bf0da5 0x1f3c39049318d5e) (w 0x47408f88549267 0x24de31f86e6926b 0x20ea49cc5790a1d 0x1ed249dc35306ba))))) (q (q (q (q (w 0x1c9a390c7210f9e 0xa1c13b47278e0e 0x20d4441801a927b 0x24fe1ae88489107) (w 0x17c24a0c4390a59 0x250e10d85f18d1e 0xd0a4a2c3bf0659 0xc144a24947842a)) (q (w 0x12de20184b6928b 0x1b5a4a4c6830a59 0x162c294494b8c3a 0x19d43418348929b) (w 0x254633386e4929f 0xd224a9c6ad0a95 0x19b4283495585f6 0x1d663ac826292af))) (q (q (w 0x25662ff821d04a5 0x130c29f849908fd 0x152a4adc5a10b46 0x147a0c4c4fb0312) (w 0x21e4472495d9192 0x23924afc147104a 0xd22472c8771042 0x73c0e889618d22)) (q (w 0x25961dc83fe92c7 0x1a124b3c1dd0641 0x15dc48a45418a82 0x25ae049817292d3) (w 0x1b024b6c6a30d85 0xd543fc496f8d46 0x77418d497186c2 0x25d608d817a92e7)))) (q (q (q (w 0xc724bbc4190b95 0x1f3c37d49798cda 0x25f6003875512f7 0x171c2e582930c75) (w 0x26060ee823292ff 0x11ac003897b0f2d 0x260e211897e92f7 0x16ea4c2c7cf0f2d)) (q (w 0xc1419749878cc6 0x262e2b3854a9313 0x262a4c6c1870a95 0x18c42e3498b830e) (w 0x264605080d0931f 0xeb61d683c104ed 0x16f24c9c03f0949 0x1c1c382499583ba))) (q (q (w 0x1c1e18480f88e0b 0x265e28186690b71 0xcb41eb828f04ed 0x266618288bf065e) (w 0x11724cdc30b0d09 0x454491499d8116 0x267e08a89449247 0x26861e286a10dc9)) (q (w 0x25124d1c30b04ed 0x37c0be49a5824e 0x1a8c35f40df8a0a 0x26a63568684934f) (w 0xfaa4d5c1dd0b7d 0x189c36049ad872e 0x26c616d89ac935f 0xffc1fe83b511d5)))))) (q (q (q (q (q (w 0x172430e86be9367 0x1bf437d8006936b 0x1bf61ad869e8df7 0xfda4dbc66d0a09) (w 0xc7a4dcc2b5055a 0xab41fd49b7936e 0x6140da49bb856a 0x26fe1cb86c2937b)) (q (w 0x1afa4e0c13102d1 0x268c1a349c38916 0xcaa4d1c1cf0442 0x6140cf49c5860a) (w 0x25f64be8262938f 0x26224e4c1fb1389 0x41c4db49cb86aa 0x2736333831c936f))) (q (q (w 0x273e4df8397020e 0x11aa3aac75504c5 0xe8c13b47978f2e 0xeec1d4827693a3) (w 0xcc24e9c8710753 0x26024eac92f0cfa 0xf419649d785b6 0x276e147832c93b3)) (q (w 0xcc24eec107063d 0xd544e249df85f6 0x278e1aa88be93c3 0x141a4f2c6330b91) (w 0x1bd400349e78812 0x279c2e546f58dee 0x27a608388e08def 0x1afa4f5c1310a45)))) (q (q (q (w 0x27be35189ed8c3e 0x27c60e281c913b9 0xf2a4f9c4090a05 0x1e543e989f58ee6) (w 0x61c23f49f788d6 0x27ee1ad886893f3 0xcb24fec4230b95 0x5ba4ffc0fb0762)) (q (w 0x60c0ce4a018206 0x281604f80d49407 0xc74503c6670d85 0x1ca63e887289413) (w 0x1a12505c4230a29 0x3e2506c4f5061a 0x284608b8a0f8306 0x1b12509c4f5061a))) (q (q (w 0x61c0ce46c58d46 0x285e278852a942b 0x1a1250cc3610d39 0x1b021c3c389070e) (w 0x1eca1c4c6270736 0x2f2477c46b11de 0x25c0bd4a1b856e 0x287e0988520943b)) (q (w 0x13f24e8c3af13a1 0xed413b4a2181ea 0x191437043a5874a 0x6d426389f89447) (w 0x27e620188d90372 0x1722512c58b0b35 0x1452513c5cb0936 0x187432d4a298812))))) (q (q (q (q (w 0x28b6019845c9457 0xc7c517c66b0b75 0x220451086849463 0x288630d847d0c32) (w 0x28ce29086690bb5 0x1b4433e82870655 0x2cc06b4a35851a 0x28e631f86e0946f)) (q (w 0x17ba51dc6f10d35 0x28f634385f50b56 0x276618289d913c1 0x28fe27b85850a4d) (w 0x1a440a984f90a59 0x290e33186be9483 0x22e44e84a458b72 0x18fc2f04a478766))) (q (q (w 0x292e2d385dc9493 0xcaa526c6010d39 0x293e13483070406 0x294603080630691) (w 0x193a529c1d50665 0x19244744a55898a 0x16ac2f64a578c8e 0x296e2fd869c94b3)) (q (w 0xd1c52ec2b5044d 0x5e252fc683129e 0x294452e4a6180ae 0x5342968349068e) (w 0x298e31f8a4a94bb 0xcba532c63f0bb9 0x299e090817b0066 0x196a534c63f0bb5)))) (q (q (q (w 0x198c2ed4a6b8c7e 0x29be26e85a294db 0x217c46c4a718ade 0xca42e648d990a6) (w 0x29d62c585a094e7 0x297453bc14d12c5 0x29e62b885a294bb 0x161453dc5610b39)) (q (w 0x29fe047897494fb 0x5d2540c61f0d81 0x1452541c1790062 0x17d434e4a858a9a) (w 0x4741994a878d0e 0xffc17688ea9513 0x2cc1604a8b87f2 0x2a3e1108344951b))) (q (q (w 0x1bbc548c5730da5 0x2a560c2838a9527 0x2a5e01880330665 0x67204cc09908b5) (w 0x18fc4454a99830a 0x24f6157893c9537 0x24f254ec0590bdd 0xffc1968333060e)) (q (w 0x294e52985be953f 0x2a862e486810655 0xff2551c68d0be5 0x1c140034aa58566) (w 0x2a9e14685cc8e0b 0x35a554c0570691 0x2cc0dc4aab89c6 0x2abe05780d6955b))))))) (q (q (q (q (q (q (w 0xd22558c1ff065d 0xad618288bf056a 0x2ace33886af04ee 0x22fa55ac68f151d) (w 0x10ec22d4ab78d1e 0x276e4ed832e9573 0x2aee10483c50685 0xadc0dc4abd8dce)) (q (w 0xd0a55fc3d90686 0xe40d04ac1855a 0x2b162d385de9587 0x2b1e30e86a10da9) (w 0x2662564c28705e1 0x2d42664999856a 0x2b3616e87f09597 0x33a567c2dd0fc5))) (q (q (w 0x1a12568c05700b6 0xb743f34ad381e2 0x2b5e02f834495ab 0x2b661db83a704ed) (w 0x2b061e88ac107f9 0xd0a56dc0350a21 0xb743ef4add87a6 0x11ac4c2878095bf)) (q (w 0x187c31289858822 0x2b8e33c85cc95c3 0x18543684ae58d9e 0xfe41968a9f0cfa) (w 0xa441014a9f8766 0x132c4694ae78072 0x233601d88cc91a7 0x2b9a50dc05b1435)))) (q (q (q (w 0x186c3594ae7839a 0x193630b864c8d67 0x16b2221c4030885 0x101427e45ad880e) (w 0x1096200842489fb 0x193a113c1cf044d 0x185431c464f8c2e 0x18ee30a863a8c73)) (q (w 0x802101c1cd0405 0x7341024201839a 0x81e0e68206840b 0x24f24f1c68b13c5) (w 0x185c52a493d839a 0x234608e88d094ab 0x842317c60d0c5d 0x71c1094211838e))) (q (q (w 0xc0e0e483028427 0x16a20f3c1c503cd 0x7140f445a98c22 0x7ae0e281ea83d3) (w 0x2562495c1551255 0x20644e94959810a 0x27661aa89d893a7 0x246a52dc68714b5)) (q (w 0xef451a4ae986be 0x256e200895a946b 0x293a4d1c68f1345 0x19d452f427384e6) (w 0x12ce2c084b2949f 0x295a52fc60d15c1 0x1c040034a578c1e 0x1be637c80068e03))))) (q (q (q (q (w 0x98a003c6ff000d 0x1d4c13146ff8ea2 0x98e3ab82628ea3 0xc0a3a9c7630605) (w 0x1d8418147578eca 0x1d8e3b383028ec3 0xc0a3afc75f0605 0x1e4c23543038ed2)) (q (w 0x1d9e3ca846a8ecb 0x11aa3b4c79908d5 0x1e7423547938f36 0x1e563df85a888d7) (w 0x16a23ccc7c30b51 0x1ef42d4479b8f82 0x1dc63e887708b53 0x1e223a2c7d10e89))) (q (q (w 0x1f4437f47898fa2 0x1d7e3e8875e8dff 0x16a23b2c7d10ec9 0x1f4c39d45a98fa2) (w 0x1e763e987c68e77 0x1d4237cc7d30df1 0x1f4c3b047518fa6 0x1d9e3e987668ec3)) (q (w 0x1cf238bc7cf0e2d 0x1f3c3a4473d8f9e 0x1e063e787808e93 0x1d4a3c6c7cf0f19) (w 0x1f3c3ca47538f9e 0x1cfe3e6873e8f2b 0x1a3c1c7cd0f05 0x1f3413140078f9a)))) (q (q (q (w 0x1da63e6876884c7 0x1c3a385c7b90e15 0x1ee4389470f8f72 0x1c6e3dc871a8e27) (w 0x1cd2396c7b90e59 0x1ee43c247358f72 0x1e3e3dc878e8f0b 0x1eba3d2c7b90f49)) (q (w 0x1ee43db47af8f72 0x1c063dc87008f6f 0x1dea3c9c7b90f25 0x1df43a1477b8efa) (w 0x1d3e3be874e8e87 0x1c72386c77d0e19 0x1df43b7471d8efa 0x1cde3be87368edf))) (q (q (w 0x6a181c77d0605 0x11d400d477d9102 0x1016202801a88eb 0x6a200c4010035) (w 0x21fc00d47b99036 0x100e201801a8f7b 0x6a203c4070035 0x11ec00d446f88de)) (q (w 0x1efe41f801a88f7 0x6a3e0c87b0035 0x219400d47c390ee 0x1f36442801a8f8f) (w 0x6a3e7c8790035 0x1ff400d47d190fa 0x1ff6429801a8fa7 0x11fa00dc7e10035)))))) (q (q (q (q (q (w 0x207423f40198032 0x3e007847e8fc3 0x1f8200ac01508fd 0x20cc3be447f9066) (w 0x16b60e985ac8efb 0x1ef23dcc1c30f71 0x74c20347bd9062 0x1f861ab892a880f)) (q (w 0x1e6a3ccc1cb0f31 0x72c2d4479b8396 0x1e560e587948b53 0x1f023dfc8110f7d) (w 0x20843e147c19052 0x1f1e40c87c68f87 0x1f3a3e6c8390f99 0x20b43e847cf904a))) (q (q (w 0x1f4e3fa87d28fa3 0x6a3fec8150ff9 0x268c1a1401b8fb2 0x206e3488a5c8fb3) (w 0x28c240ec66b063d 0x4fc3e3483f83ba 0x18742e648538292 0x14442a6867f0d92)) (q (w 0x24b418d48658a2a 0x106c202487783ba 0x15ac287851509ea 0xbfc17e897c90f3) (w 0xc8418e81db10f7 0x276c019820290fb 0x64441487f865e 0x220645a800f002a)))) (q (q (q (w 0x22160a4813f0801 0x24ae0a4813f1105 0x86c496c68f0bdd 0x18fc55e8a4a9347) (w 0x18e414b86d29463 0x145424d867b14bb 0x237e2b588df0a1e 0x25641288287040d)) (q (w 0x216a55ec21d0bfe 0xb7c1f44ae18c7e 0x2bb60f9832e95d7 0x2bbe4a782190809) (w 0x1efa52eca5d0d9d 0x4fc3fe4af1827e 0x86c2f64af38292 0xb7403a823895eb))) (q (q (w 0xff61e883fc95ef 0x2a2e5458ad905ce 0x2be6540866712e5 0x1a842f9863d0dc5) (w 0xf41954afb8cf2 0x9ce139830715fb 0xfe451a82af04ee 0x103a57fca9f07fe)) (q (w 0xb6c1f54b018efe 0x2c1657381a09607 0x290c2dd4b078666 0x13ac274897a9487) (w 0x2c2e14986389613 0x24c2586c9570639 0x24c636b86d3051a 0x2c3e106820f12f9))))) (q (q (q (q (w 0x80a57fc3b315fd 0xcac196803d0526 0x2c4636b86d30cfa 0x2c4e0ea82090465) (w 0x9ce18382730659 0x2c5617682e704ed 0x11aa58bc3c507e9 0x4543e14b198c42)) (q (w 0x2c7633d852c9637 0xe8637f876b0741 0x196a06fc0df0a79 0x8ca58fc60d0c1e) (w 0x262a590c1c7038a 0x262e356858f09ee 0xc2427c815101f1 0x1c8a591c1150306))) (q (q (w 0xfd2592c13b000e 0x1f243174b27869e 0x190c23547c98f26 0x5641e983469653) (w 0x2cae3488305069e 0x8ca596c5b10cdd 0x2cc62da8b2f8426 0x2712599c54d1295)) (q (w 0x18f432f4b35869e 0x2ce60338238966f 0x143a59dc0070e31 0xa1c1014b3d8256) (w 0x1d943d48558967f 0x1a842be86e48ab3 0x15e459e4b418a56 0x2d162ba89049687)))) (q (q (q (w 0x1f1a5a3c5a714d1 0x2d2600780150032 0x3625a5c5b70cc1 0x2aba5a6c09d0116) (w 0x15342824aaf80fe 0x2d4635583ca969f 0x3c5a9c4d901b1 0x33a5aac09d0116)) (q (w 0xd1a5abc0af013e 0xf4c5934b59869e 0x18343078658964f 0x72c2dd882696b7) (w 0x18fc32c4b5d838a 0x24360ab890c96bf 0x22da5b0c61f0b71 0x2d8e30686130d82))) (q (q (w 0x22245b2c6a31501 0x1dac1ce4b679126 0x2dae2788b3c96d3 0x25025b6c6130d7d) (w 0x1644294494182ae 0x2dc635386c296df 0x2abe5a68aaf1105 0x1b8a5b9c0fb0a21)) (q (w 0x1b9a5bac2a10546 0x25125bbc2a10546 0x3ec0b74b79869e 0x2df6182833096f7) (w 0x149a5bfc7650f3d 0x1e1a5c0c68d086e 0x2e0e015840f0e0a 0x2e16182834f0659)))))))) (q (q (q (q (q (q (q (w 0x277a546c3d91519 0x18442dd49df83aa 0xdec3a98754970f 0x2e2e1bb866e9713) (w 0x19ba5b6c60d16d9 0x71411a4b8d8ea6 0x102c4cb4b8f838e 0xe445b84b918c56)) (q (w 0x18ac2418a449727 0x43659d810c948b 0x292a59dc0510bbd 0x5ba5cac2a3053e) (w 0x16ea5cbc073020a 0x12d42ed4b998b4e 0x2cee0278b3a9737 0x16e25cec483081d))) (q (q (w 0xecc4e24b9f8b4e 0x123c2df4ba1869e 0xf2c3714ba38912 0x2e9e0ac834c974b) (w 0x13c42874ba98d22 0x2eb61df8b7c9757 0x1b825d7c67d0da5 0x1b925d8c6130c1e)) (q (w 0xcca5d9c3c70d56 0x2ede1a78bb58762 0x17aa5dcc48f0b71 0x169c59d4bbb886e) (w 0x2efe30e86ce977b 0xf9a5c3c60d170d 0x16cc3374bc1878e 0x2d625e2c6b71787)))) (q (q (q (w 0x1042004b59860a 0x2f262d3866e978f 0x1f025e5c2210699 0xa411a4bcd8232) (w 0x6400a87c0979f 0x1cc11c4bd1801e 0x13c447d4bd383be 0x2f5e3488b5897ab)) (q (w 0x8e25ecc0fb02d1 0x20e45234bdb83aa 0x15f44614a478766 0x2f7e095851297bb) (w 0x1b925f0cb0516f9 0x7345e34be3878a 0x2d264388b48978f 0x265a5f2c6830a55))) (q (q (w 0x31a4cbc483090e 0x3ec5db4be7815a 0xec45c24bb783aa 0x183430885b897d3) (w 0x2fb635586e297d7 0x100a5f7c2090699 0x121c4634bf18032 0xe644be48c78906)) (q (w 0x2f061c88bc092fb 0x2fce16282cf0eb1 0x6400780150f9d 0x4ac5c24bf59136) (w 0xf4c1fb4bf78762 0x1a444a04bf9869e 0x2fee27485029283 0x159e2bd85671101))))) (q (q (q (q (w 0x2e025fec6af0da9 0x1e442164b8189e2 0x300621b845a97ff 0x9ca601c09d01a9) (w 0x80a139c6b30706 0x30161aa89c513b2 0x8da603c12b0a21 0x7341954c098412)) (q (w 0x10e45f84c0b83a2 0x120c2dc4bf18862 0x105e20b845c981b 0x26a423f4c0f89be) (w 0x3046203840303a2 0x16b2607c08b181d 0xd422945ad8c32 0x10942294c1388b6))) (q (q (w 0x305608c8510884b 0x235a57ecafd0659 0xd5434d4c178d46 0x292c115865a9833) (w 0x13e42024c1b8b76 0x2a3e1ec8a8e983b 0x307e09583a90659 0xcc2610c61f14d5)) (q (w 0x18fc60d4c238612 0x12fc3274c1b8b4e 0x309e1a88844984b 0x10b2614cb9507d1) (w 0x19c1274c2b80a6 0x12b425485da985b 0x2bc04e87c6985f 0xfaa618c0d701b2)))) (q (q (q (w 0x8541a242d585aa 0x30d614181e69867 0x30de20681050a11 0x80a61cc3970d81) (w 0x1c8c09b4c3b8832 0x4c41a14c3d800e 0x310608e832c987f 0x1634621c4d70b41)) (q (w 0x6cc15d80bc988b 0x311e23b8587036a 0x1a6a624c63f11f9 0x130c2214c4b8dd6) (w 0x313e30f865a989b 0x5e408880830f7d 0x4840bd4c5182ea 0x1bbc54f4c53811e))) (q (q (w 0x31563458c4a953f 0x297262bc56b0a29 0x51c47f45c18b82 0x2a7602b8a9c98b3) (w 0x316e1a4805702ed 0xd0a62ec14d0a55 0x17a41134c5f843e 0x1a6a031c0630572)) (q (w 0x46c0d045e98dda 0x14b2630c0a50ddb 0x1012631c14d129e 0x1540bd4c658106) (w 0x106c61d4c6782ea 0x1bd43bf84109877 0x31ae4ed820298d3 0x1efa636c8d50689)))))) (q (q (q (q (q (w 0x171a637c10f0236 0x1efa638c5f50b56 0x1efa639c14f02aa 0x30ec28a4c75822a) (w 0x31de1128a3c9877 0xc143458ad713c5 0x31e602f822695af 0x141263dc2090685)) (q (w 0x190c3704c7d820e 0x12ce25984b898ff 0xcba25cc4190a19 0xab41134c819876) (w 0x32162b586d69907 0xd0c643c05b0371 0x27261dd89c89913 0x197a645c1271561))) (q (q (w 0x56c4a64c8d85be 0x323e345830514a2 0x66a63ac12718e9 0x14e42824c91834e) (w 0x16ac34245398a66 0x32561cb8af89927 0x167264bc6a30cdd 0xfc2874c998de2)) (q (w 0x2344ba4c9b8a1a 0x32761dc86d292eb 0x145264fc2bf0371 0x6e2650c1290836) (w 0x135c2cd40bb8176 0x2eea652c5891947 0x32a62d58ca78d1a 0x14b2655c08f02e5)))) (q (q (q (w 0x10642884cad8d1a 0x32c61498200995f 0x1b5a432c41910c9 0x1a3447d4cb38772) (w 0x17162e2851291f7 0x116205dc58d0175 0x304c2124cb5886e 0x32de2d58976884b)) (q (w 0x5ca65cc4190b9d 0xbe08d81a1005e 0x14aa65dc6890d2d 0x1a1c34b4cbd8d12) (w 0x143c24c8510997f 0x330e58a83fa9983 0x32fa662c2d907d1 0x15a428a4cbf8bea))) (q (q (w 0x149c030852a998f 0x332e04181789993 0x333634484f11991 0x166235cc6b90b71) (w 0x171a667c4cf0afa 0x13c45a24cd18832 0x335608f893899a7 0x5ca66bc5911219)) (q (w 0x1bbc2ce4cd98106 0x33762c5890c99b7 0x145266fc4dd0b35 0x338e0928ce18832) (w 0x18ea672c4f50a1d 0x13d46574ce78532 0x33ae2d585ca99d3 0x240a676c58d0b35))))) (q (q (q (q (w 0x332420149038dde 0x143433d86ce99df 0x26ba248c491092a 0x7ac11c49af8732) (w 0x33ce2b8859a99e3 0x279267ac5610a95 0xb6c32f4cf7850e 0x23ee27c88fa99f3)) (q (w 0x14aa67dc3c50699 0x163c2954cfd89ee 0x32c42e34cff89ee 0x340633f8cb18b96) (w 0x33a2681c56d0a29 0x5246654ce98226 0x316e0a48c5a9a0b 0x341e36a861d0cc1))) (q (q (w 0xd32684c4cf0b3d 0xe5c5b24d0b8d22 0x343e2b5850c9a1b 0xcba688c21b0691) (w 0x1646314d13824a 0xf92631c69100ae 0xc7268ac3c50586 0x166a68bc34705f6)) (q (w 0x180450c4d198afa 0x25c0bc4d1b8d16 0x347e3a482129a3b 0xcb2690c2910401) (w 0x7d44c44d2386a2 0xc144ff4d2586a2 0x643e149ff869e 0x349e4478015001e)))) (q (q (q (w 0x14a429584411839 0x46c3e14c1d8d1a 0x2840cd4d29821e 0xacc3274d2b8ae2) (w 0x7d4183832a9a5b 0x244e17189129a5f 0x1482698c68f0689 0x14cc2354d3389ce)) (q (w 0x1a345ea4d35891e 0x266e347899a97ab 0x84269bc0410401 0x34e62ed85df054e) (w 0x2b2a69dc5ab1345 0x4ac1974acb89b2 0x9dc1d68bfc9a7b 0x404084870497fb))) (q (q (w 0x5400c87d29a7f 0x526a0c809001e 0x1b526a1c4d709ba 0x29ce33f867b14e6) (w 0xd0a6a2c38104ed 0xc41254d47828a 0x21ec18e4d49807a 0x352e1cd86c290f7)) (q (w 0x30f26a6c09302e1 0xc7419082ff005a 0xbac1274c3d8a02 0x14a26a7c08903de) (w 0x17e469d4d51829a 0x24162b489049a77 0xa0c3644d538cfe 0x10ba6aac39b0636))))))) (q (q (q (q (q (q (w 0xb6c1f44d578952 0xcb407587b89ab3 0x35760aa87b89ab7 0xea26afc1270f71) (w 0x16ea6b0c82f0386 0x71c5324d638c3e 0xb6c5904d658396 0x35966b2882a9acf)) (q (w 0x35a6413861f16b9 0x14b26b5c30511a1 0x29944154d6d829a 0x72c0e385f71057) (w 0x15344b64a659ad2 0x35c60968aec9adf 0x356a6b9c15b123d 0x17fc4154d5b95fa))) (q (q (w 0xd22415c1cb038e 0x359c4074d7582b2 0x1f5c16e8b209aef 0x20bc0e186ef1516) (w 0xd3c415880f1af3 0x205a532ca65106e 0x29965328d7b9ace 0x20ae532882b101d)) (q (w 0x29960a4813f0f71 0xd2410c81151abd 0x9426bec351060a 0x35fe6ae81f30062) (w 0x3ac1a8882b067a 0xd1402f8d5e867b 0xc146be80eb067a 0xd046bf433d86a2)))) (q (q (q (w 0xcf41a8882b01d6 0xc146b0832a8683 0xabc1264d5f86a2 0x20ac6af82150686) (w 0xd0a6afc34106a2 0x35fe10a8d7d87b2 0xe2c10c80ed0f71 0x35fc13b83d70686)) (q (w 0x357c01e832903da 0x70c19e86710682 0xcf61a88305105e 0xf641a1814f1ab9) (w 0xcbc0f98d61042a 0xcf41a88305065a 0xd061108a58867b 0xc1452cc68f151d))) (q (q (w 0xcf46bb4a8f9aca 0x2a3c1a78d5d902e 0x357e08e8170951f 0x7140e3823500ce) (w 0x5141a9833d101e 0x2406480851e9ac3 0x102420c85bd104d 0x714273881f08ba)) (q (w 0x325c41b4d778396 0x360e16d88169b03 0x138c6bb8d791b01 0x35741a781cb0392) (w 0x1d43eb80671056 0x71c11a8d610fe6 0x357619e880f038a 0xf345ac815b1ab5))))) (q (q (q (q (w 0x274459a81fb04ee 0x20bc0e18d83069e 0x2a3c19e880f060a 0x138c22e4a8f8d22) (w 0x2a3c41385bd0812 0x1d43eb8d5d1046 0x8d40338d610fe6 0x72c0e281c71642)) (q (w 0xcf619e880f1056 0x2e3a415c683065d 0x18e43684a8f80ce 0x7ec4f24b218ade) (w 0x356e33f8976971f 0x2a860fa86051541 0x28e25ddc5ab1775 0x139c3374d5d8afa))) (q (q (w 0x358635181cb0392 0x34be1b183a31a5d 0x35de0a4808102e1 0x144a6bcc235101d) (w 0x13942b68d690832 0xc7c07d81cb0cde 0x204c0e281c9103e 0x11726b4c6a3067a)) (q (w 0x35846b44d81892a 0x1a2c1af869c9ac3 0xcf44f888129ad3 0x27ce2a689f293e3) (w 0x18e24a5c38d1295 0x5c26c1c4a30532 0x25c0b84d85828a 0x203c5478d849b0f)))) (q (q (q (w 0xd646bd4a8f943a 0x203c4f887f3151e 0x27c43f98a8f06ba 0x7140e4831e951f) (w 0x3ec6bdc33d1026 0x181c34c4a8f951e 0x31526c4c68b06be 0x15e43694d8b86c2)) (q (w 0x144a6c7c38d1b1b 0x3ec5144d918cf6 0x28663458a189453 0x28da6c9c36d07f1) (w 0x19ec66a4a3785ca 0x207c6b088371b1e 0x72418d87f3151e 0x335619e8813038a))) (q (q (w 0x29926c7c4bd0b45 0x3ec0bd8175011a 0x359c407835d1af6 0x358441b86ef102e) (w 0x19ba532ccd50fe6 0x139449c4cd58d52 0x20dc547881f1b2b 0x34ec6b24d979ac2)) (q (w 0xa6431c8d67101e 0x1a8421388bd0946 0x72c6cb866f0a3a 0x2a3c40f85790342) (w 0xe3407d8d61106e 0x35ec0e481c50636 0x6e2407c33d1026 0x27405987b902aa)))))) (q (q (q (q (q (w 0x9dc16f83d90fae 0x1b7445e83e90532 0x68441781c30d42 0x15e40ce81850306) (w 0xc6c1c68d7b01f6 0x7240e2833d1026 0x36543374d658afa 0x2a3c40f81cb1aca)) (q (w 0x72407d8d61106e 0x6e20e5c80f1af6 0x2c60588d6587b2 0x27c3dc827702aa) (w 0x72c0de87d7013a 0x60c0c2880f0afa 0xc6c1c681a1033a 0x7246bd80fb0af2))) (q (q (w 0x20dc0e2882f0386 0x204c547881f1ac2 0x23320e5ca65067a 0xa641e985131986) (w 0x1b4c36b81850cf6 0x3ec1dc81a1033a 0x1bbc41781c31af6 0x20dc547881f0ad6)) (q (w 0x70e0e588171ac2 0x19820e5c68f0681 0x2a521a0c48f090a 0x50447d47b98616) (w 0x19c1ae8d788faf 0x3ec0e3817302ea 0x71e0a281c51af6 0x2eaa407c2c312c9)))) (q (q (q (w 0x10dc69d48178af2 0x23ee2718b4c905f 0x209c5ae861f106d 0x207c2788caf1272) (w 0x3ec0e387f313e2 0x208c0e281c9063e 0x70e19e88130386 0x2b5a0e2c4a319cd)) (q (w 0x13c465e41c786aa 0xcf624984908393 0x324a248c68911fd 0x1a446b947f38d0e) (w 0x207e3068d349027 0x2e42411c35d1aed 0x2455e48278aa2 0x1f2630687c8906f))) (q (q (w 0x33124f8c6ef1515 0x19c457d4a65837a 0x2a3e4ed8c809517 0xbde17b826505f1) (w 0x265a17cc085106d 0x12145224837890a 0x231e2a888c6932f 0x1f6a522c355191d)) (q (w 0x220a55ecc7500fe 0x265256bc84d010a 0x19ec2e249958b4e 0x15e436986d713aa) (w 0x18e22e2c12b077e 0x19ec14985130936 0xefc49789d50dae 0x682497c5790256))))) (q (q (q (q (w 0x2bee36b89d59b06 0x8d25aec1e5063d 0x31a25c8c20f00da 0xd7c34c4c698386) (w 0x16b434246998d16 0x323e24d86d69903 0x1482649c4e30b45 0x21ea65ec4ef0266)) (q (w 0xc740f186671446 0x1d62661c1c30642 0xbf437087010c8a 0x16dc18f866705fe) (w 0x2ca2662c1c30c46 0x13b427786e10e0a 0x2f42594c1c30cca 0x1241084bd1914a))) (q (q (w 0x34d61b38c4099cf 0x5bc0b680dd1705 0x4cc28f4d618386 0x20410c82509acf) (w 0x4cc214897a9ae7 0x25ee0e188c50a3a 0x140a6bbc6210b71 0x1c14634846b0a9e)) (q (w 0x270c2814d798386 0xac4be4d7b8aa2 0x70c28285030d86 0x1bd438a810a92fb) (w 0xd9c6c34d838386 0x365613d81ea86cf 0x31ae0928c6b1a25 0x261e30f89871501)))) (q (q (q (w 0x5400780190035 0x363c2ce4d978fda 0x36662b986d49b1f 0x366e1e983570685) (w 0x367614f82a70cbd 0x20fa63fc66518fd 0x14044d54d9f820e 0x77430f8a43107e)) (q (w 0x197c13f87c89b43 0x1b40f44da38cb2 0x36960e1873d0df6 0xb52691c3051a45) (w 0xa546a242d5837a 0x6cc0cd819d0576 0x188c4744295836a 0x70c2de85bb0916))) (q (q (w 0x1a3421b8a3e8577 0x1aa42bf86e09a8b 0x36a63c8842e9b4f 0x23a26d5cb4f0b35) (w 0x36b60e1857f0b02 0x3a467c2fd119d 0x295a6d7c4e109b6 0x70c43e4a578386)) (q (w 0x2c3e0e18b0e90fb 0x1a37ac1c30de9 0x70c37c40078386 0x2c260e18b088df3) (w 0x1bea382c1c30e09 0x70c38046fb8386 0x1d660e187588e03 0x1d523adc1c30eb5))))))))) (q (q (q (q (q (q (q (q (w 0x70c37f47558386 0x1d460e187508dff 0x2c92131c1c304c5 0x70c4744b258386) (w 0x2e260e18b8891d3 0xe825f9c1c317e5 0x70c08643a18386 0x2e0e0e18b82821b)) (q (w 0x21ea61ec1c31879 0x70c69f487b8386 0x34fe00a87be8387 0x94a6d8c39712d9) (w 0x220a6d9c0810432 0x1eb26dac10f0236 0x32dc44b4db78ed2 0x17dc5dd4cb7912a))) (q (q (w 0x36e638087589777 0x17b26ddc36114b5 0x36f62d5821b0bf2 0x1abc1a4821504ed) (w 0x1c226dfc6710cfa 0x370603c87098dea 0x370e0f487010e81 0x37163aa87490421)) (q (w 0x11aa6e3c5810dcd 0x19ac2ee4dc98e0a 0x1a440a9852a9b97 0x12646474dcd89f2) (w 0x373e0ee831e991f 0x256412980910fa5 0xcc12649598bfe 0x19f43674dd184a6)))) (q (q (q (w 0x19dc2ff85ec9ba7 0xa5c0d04dd58d02 0xd641a34dd78532 0x37663418675029a) (w 0x376e3b287a90aa5 0xc6c18e80291b85 0xa5c14683fa9bbb 0x37860fe85ce9bbf)) (q (w 0x19626f1c36518a5 0x379632186e10956 0x21ea487c6f9121d 0xc8409a802104f6) (w 0x27126f3c16902de 0x3746c14de986a2 0x4841a98ab09bd7 0x34463478d109bdb))) (q (q (w 0x37be20d81230a29 0x106c28a803108a9 0x35c61a88d709be3 0x6626f9c21b0be5) (w 0x1df404980f30156 0x29fc633817b02ea 0x9ac07d81071012 0x186c368409388e6)) (q (w 0x1a3c6de4df58c2a 0x37e62fb8cd09bef 0x16726fdc6190c2a 0x1bfc3bf4dfd8ada) (w 0x8c2808b9d054e 0x20fc2df86610cb6 0xe4c52189810472 0x77430f8af90736))))) (q (q (q (q (w 0x38060ee82389bff 0xcb434280f10ef9 0x380e30c861b15fa 0x38163cb878d085d) (w 0x2f42703c67715f9 0x3ac0bd4e0983ba 0x18546684e0b82f2 0x41c0b54cd18c32)) (q (w 0x383e10483449c1b 0x382c0bc814b0ef9 0x1c143208bfe9c23 0x19a427585dd0bbe) (w 0x38446a0806d0a0e 0x11e4239890717ea 0x217a5ffc06708fa 0x2ffc07d80930666))) (q (q (w 0x212c20c841d111e 0x75401085cd0812 0x186430a8233046e 0x2dfc26a40939096) (w 0x369c2c0848716ff 0x18fc53589010cbe 0xd0c0988bff8c16 0xd0c05f81591136)) (q (w 0xf4c16180930412 0x2294138826b05e6 0x2932049c3f307e2 0xee46fa4e118d12) (w 0x35ba70ac8b91c27 0x385e45c83f9071a 0x1a8c32f8ccf0dc1 0xee445c8e170c7e)))) (q (q (q (w 0xac4c24e1787f2 0x133c2be85a09c33 0x18fc351865f0dc2 0xfb46fa88b91c37) (w 0x385e1e982c31c2e 0x10642e640938126 0x387e30c86151c3b 0x2472710c62711d1)) (q (w 0x109c5a3491d86b6 0x1fb4271860908b6 0x212c2e8806700ea 0x383a711c0930b5e) (w 0x217c707c691060a 0x389611c823703ba 0x5e2711c6931c45 0x19c7118809029a))) (q (q (w 0x212c1e982c31c4a 0x11cc23c847d17ea 0xd3c42f4e258126 0x388c11c81dd1c4f) (w 0x3894049884b0586 0x388c1ac88089c47 0x5641a14e239c4a 0x77411982091c4b)) (q (w 0x212c04983d30586 0x11cc23c847d17ea 0x38a671188b506b6 0x11f45fa8e0f14c5) (w 0x217a707c47308f2 0x24c1e98e0f1c52 0x22d671188b506b6 0x383e049861f1731)))))) (q (q (q (q (q (w 0xd12711c3b10655 0x31e61828b5918f2 0x388a703c3b11c0d 0xc1463c8e070406) (w 0x17441e9827104d6 0x2ffa63cc0930b5e 0x22d442582c300ea 0x22d40a28808916b)) (q (w 0x8e410483430262 0x7741e982c30466 0x31e442f884b0126 0x383c6fa88b8916b) (w 0xfb41f9884b03ba 0x22d47138093116a 0x38521f6c3570127 0x1df245ac8b90dde))) (q (q (w 0x5e422e8061007e 0x25c50e845b1c16 0x187c26788a50c0a 0xb0c31f8a6b0cbe) (w 0x31e645a83ed0126 0x1af44c2802d0641 0x1ecc2c188e1120e 0x217c08385390ece)) (q (w 0x18146688aa1111e 0x187c31284d1114a 0x182c51c8a6b0cbe 0x3504351863f0c2a) (w 0x22d470b83f118f2 0x24c1778d9707da 0x11f423c84730586 0xfb62fd86fc8127)))) (q (q (q (w 0x10245e88b611171 0x223c22e8dfb0ad6 0x8dc33484e700ce 0x168c2d0857d0a3a) (w 0x109c42582f309c6 0x17b42f582090436 0x9c413582c30d1e 0x185c30c8ca71136)) (q (w 0x11e423e8093115a 0x1d411b47b388e6 0x2a863828da8916b 0x15342b589a71171) (w 0x22e41c68b6498f3 0x217c5d0834f138a 0x3346119898103aa 0x17cc1a6842713d5))) (q (q (w 0x33445e849eb8d1e 0x82411f884b0bee 0x11f423c84730586 0x31e2668c093115a) (w 0x139c594888f0c42 0x15f4291851d026a 0x2f442d085a317a6 0x10dc2fb844b1136)) (q (w 0x182c23e847908e6 0x33442f982c3084e 0x24c456868f0c32 0x11f46a0884b0c2e) (w 0x17fc3d9847308f2 0x112e04988ad0f66 0x1ece04985ff1159 0x7744478b73063d))))) (q (q (q (q (w 0x111c44d8bd11a66 0x1ecc42584370bee 0x1a0c182813110be 0x34c41a1842705f6) (w 0xfcc30c86170be6 0x11e423e844b07a6 0x24c456868f08e6 0x3ac093877c888f)) (q (w 0x260442f833316b2 0x8cc0ea85f717a2 0x82411f82251096 0xfc4161868f088e) (w 0xf4c04988ad07e6 0x11cc23c847d0896 0x182c2a78b7e888f 0x2ca645e88b88f67))) (q (q (w 0x111c5b9c68f0bd9 0x24c45686170c32 0x24c34788ac99a3 0x27740ea85c89b2f) (w 0x2d641a3885f05f6 0x37ec4478d330262 0x109c653889b0c2a 0x381e30c86170bd6)) (q (w 0x7540ee89c510bd 0x365c7038bd10466 0xb0c4258cd10412 0xf4c22583f307e2) (w 0x350404988ad088e 0x112e239847908fa 0x1a3c30b861915e9 0x22b4223844b08f3)))) (q (q (q (w 0x37ec44744478126 0x186430a85c68897 0x141c07d817a88fb 0x25c23e840915eb) (w 0x111c6fd888f06da 0x37d223ec093115a 0x334645c8271148e 0x365e2e48d370b8d)) (q (w 0x37d630c861504d6 0x11f444d84e7111d 0x186430b8ca71bf6 0x287223ec093115a) (w 0x9ac1288207007a 0x86c04b836d0622 0x24c456844708fa 0x7542e488a488fb))) (q (q (w 0x185410482331302 0x11f45b986191096 0x22b430c86170586 0x13bc337447d8126) (w 0x381e2fb88a496e7 0x381a705c359088d 0x382c6a34e079302 0x5c2705c44707a6)) (q (w 0x8247034e0f8236 0x22b4161884b1c16 0x11f42ff847d0126 0x2d6223ec093115a) (w 0x22b41e9868f028a 0x11f442f84470126 0x444090877c8127 0x18402e81b8888f))))))) (q (q (q (q (q (q (w 0x17e02f8a6080c3 0x9c413585ff05e1 0x138c17a447d8126 0x13943424a6188b6) (w 0x24c13582f09c0f 0x3b42014e0b84e2 0xfaa70bc03f1c2b 0xd4c6354e23871a)) (q (w 0x243c2904c6b860a 0x185430d86ce9c4f 0xe5c6cc88b89c53 0x343a716c85f1c57) (w 0x13c464d4e2f89e2 0x253c2954e318ad6 0x382c23e84789c67 0x185c3478df288fb))) (q (q (w 0x199451c4df38c32 0x226c23e88ad0a3a 0x14962be84270a4a 0x25c71ac14502f1) (w 0x1b542c986d09c6f 0xf94461838d1172 0x21c416186150c36 0x2982368c57d0126)) (q (w 0x2986049827104d6 0x91c3be814f0685 0xf1453080850122 0x217a292c5250da2) (w 0x366469a88b9072e 0x185430d81bd1012 0x2ffa368c38d0cee 0x1b9c33185db0a36)))) (q (q (q (w 0x22b4161863f11ae 0x1b441f44a6188fa 0xf9404988710586 0x24c43882c314c2) (w 0x351a368c6911136 0xb0c5ff4d3586ba 0x21ea5ffc47d115a 0x1df4190801d0506)) (q (w 0xd44057818310be 0x57c1a181b9036a 0x29ac5ff8131026a 0xb0c30581bd0fda) (w 0x20241e4847d115a 0xf1404988711a6a 0x24c43882c307d6 0x185430d8e2a9a8f))) (q (q (w 0x3ec4e04e2b871a 0x217c1a8832d0686 0x351c1c683df1c56 0x1b441e28d351012) (w 0x24c43886911136 0x2ca2292c5250cee 0x185430d838d072e 0x171c4f986d48da3)) (q (w 0x1b4445c888f09ce 0x185430d838d072e 0xbec1a249f38c32 0x17240ea82430636) (w 0x27cc594c3e5078a 0x149416186190c2a 0x2ca24f9c09310e2 0x21c416186190c2a))))) (q (q (q (q (w 0x5043be4b298126 0x41c40481770296 0x10242a6850901f6 0x1b54121824503ee) (w 0x22e444785c90b8e 0x2ca41c683970da2 0x185430d89f31136 0x24c43885250c32)) (q (w 0x24c71588708283 0xfa40988cfa8487 0x2f941a646d182d2 0xf140ac858b13e7) (w 0x1494161824307ca 0x3712121c09310e2 0x29ac09a8a4b0c46 0xfac0de8bff0c7e))) (q (q (w 0xf2469a88091c56 0x8a4161860b078e 0x11f4456809310e2 0x2fc5304b29878a) (w 0x9c41358b2905ea 0x2294121889b0126 0x7cc3be41418282 0x24c68a88708487)) (q (w 0xd4418283449653 0x50442f85251652 0x294428584589653 0x380c34282451442) (w 0xc1469189c50692 0xe3430c861b06a2 0x50442f85251652 0xa0414285ba848b)))) (q (q (q (w 0x204c12182508a17 0xd240a98351060a 0x217c2928351060a 0x35d2121c2450282) (w 0x9141218247060a 0x506292814110be 0x672121c38d1bd1 0xdc0ce42458356)) (q (w 0xbfc5874247833e 0x504178452585fa 0x506138809304d6 0x204e08e835302e9) (w 0x3732510c7050f21 0xe644744b298b16 0x5540324cfb8722 0x217a68ac07f015e))) (q (q (w 0x7744524d35877e 0x1c2638480769a8f 0x1d52701c10f0ef9 0x153c35f4e2b8e7a) (w 0xf147124e398d4a 0x38ee33b832a9c4b 0x185430d83051c59 0x35d41c6809310e2)) (q (w 0x382c1248e2507ca 0x24c43881410586 0xe346204d758d22 0x3896080890e9883) (w 0x29845ff83c5187d 0xbd417880bf0492 0x24c0a0827104d6 0x1722049cd751136)))))) (q (q (q (q (q (w 0x186430a823f0476 0x298c45241418126 0x24c1048e0b0282 0x1a5a049c47d115a) (w 0x15cc36741418d16 0x8fe15288e88477 0x502124c6f10281 0x1c043a641418dd6)) (q (w 0x11f61aa891885eb 0x229423e835f1be9 0x2be41af884a94c3 0x21c423e885f072e) (w 0x50445c89190492 0xc820a0c91914c2 0x8ac2ee424983aa 0x24661e28c1688fb))) (q (q (w 0x28ea530c6071095 0x18044524bff8d16 0x35d61ba88e8987f 0x23a2530ca610281) (w 0x380a705c6230c42 0x8ea701c1751506 0x22e211dc6150c36 0xb6c4568c551842)) (q (w 0x17ec5308bff10e2 0x50430088a50282 0x29825ffc35b14c3 0x1a5411d4c5586be) (w 0x217a11dc14114c2 0x21c45308c9506aa 0x212c11d88b917fe 0x5060a08c3f18aa)))) (q (q (q (w 0x8ee2d381dd1ac5 0x802530c1d50b99 0x40c5ae4bff807a 0x36c057877c987f) (w 0xe4c1cd8b0e98ab 0xc7c18d801d01fa 0x9ac0ea8201046a 0x358e42f884b0c16)) (q (w 0x103a716cb090a09 0x38f64ee831f0206 0x8d271fc54f17f5 0xb3c11c4e418bb2) (w 0x146c69c4e4383b2 0x1c12722c5a7177a 0x1cc03680d718aa 0x284262ac09300ce))) (q (q (w 0x284627a830d029e 0x391e09980ff02d5 0x39260ef840d0b79 0x392e107842b1589) (w 0x11aa726c5810f2d 0xefc45e4e4f8b02 0x41c5864e5190be 0x387c204888f1ca7)) (q (w 0xefc42f82010b9a 0x186c1358d99071a 0x395640486190c2a 0x1d4472bc3c717d9) (w 0x12a410684d50f42 0x22945a38a4b0c46 0x29ac32f84871caa 0x212c16d860b0c7e))))) (q (q (q (q (w 0x1fb42718093169a 0x198272ac809037a 0x346272cc621106e 0x145c64e5b89c6) (w 0x8e410981dd0b66 0x8ca2d9c749046e 0x59410985070b6e 0x1d2427485b300da)) (q (w 0x22f443b8d348b67 0xf7c2d9888f081e 0x23a43c386a90dca 0x1914321875b0eaa) (w 0x198432f86230c42 0x2f4c30a860b0c36 0x16ce4048bb305b6 0x8dc37082a70eb5))) (q (q (w 0x1d9c62a86a91c86 0x182c26a87a10f4e 0x1fb42718093169a 0x14725c6cbb3037a) (w 0x394263fc4a918fe 0x20dc241888f1356 0x16cc63f8b8d0c42 0x17dc4528e5b0b67)) (q (w 0x22b416d86150c36 0x1fb42718a251136 0x2e364048573037a 0xb6c30a861b0b65) (w 0x1fb42718a251136 0x16ce4048573037a 0x37d469ac3bf1b31 0x16ca6fac6150c36)))) (q (q (q (w 0x2e346fa88a51a32 0x1fb442584e31caa 0x16ce4048573037a 0x2e3630a861b1a69) (w 0xe3430a861b1b31 0xb6c2d98d3587d6 0x14cc46145b39096 0xf7c322899711d2)) (q (w 0x19846f286bf0722 0x182c30f8a810cb6 0x112a6fac6a3135e 0x1b04247846b0a9e) (w 0xf7c321875b0d86 0x2ecc46186e10792 0x229435189af0c16 0x2eea721c2db1bea))) (q (q (w 0x394644d8bbb8d1a 0x1b7c1f283911b5a 0x198432f86250c8a 0x26bc16d860b0c2e) (w 0x19444844e558d46 0x25b435f83df1cbb 0x3954267859f0a9a 0x22943518e430afa)) (q (w 0x22b26fac2db1bea 0x212c16d8df51c36 0x133c2a685a29beb 0x187c33086bf1c87) (w 0x3840b44e558d46 0x2e263058b8901ca 0x1e643478e070cdd 0x386c30c861b115a)))))))) (q (q (q (q (q (q (q (w 0x1d6c1828e551712 0x2f041cb83c910be 0x26bc6fa83eb07d2 0x16cc45c86f30d46) (w 0x202430583db05b6 0x384a2d9c1411096 0x1d40e04b898dde 0x23a439b81d90472)) (q (w 0x2024305854f08d6 0x212c3058dfe9beb 0x381e5fb885e9bff 0xdd46fa888f1bfe) (w 0x1afc5408de51186 0x265c32d86450d46 0x2e2445c861f0cc2 0x37d642585b310e2))) (q (q (w 0x384e42f8093164d 0x37d42998ddb1b42 0x37943058661132e 0x187c35f8a81071a) (w 0x21c45c488b90d46 0x7026fac84b0b66 0xdd470dc7590e6a 0x2a0430588c31cab)) (q (w 0x21c45c488b90d46 0xb4c16482dd0b66 0x70272fc84b1bea 0x398e2358e618e6e) (w 0x26ac7034e658c16 0x39942a88489111e 0x1afc29982dd1bca 0x2e2445c86a30c3e)))) (q (q (q (w 0x16cc6fa8e5f10e2 0xec45934df59096 0x23a4467885f1c0f 0x24c305854f1cbf) (w 0x1a8c40486c31ccb 0x1eca733c6430c8a 0x23a4140823900ea 0x1ece242860b0a9e)) (q (w 0x75448381650471 0x171c2e4889b0812 0x185430b85f7194e 0x20246fd888f0c32) (w 0x70415288b4994f 0x194439b89091cca 0x25b4360881f0c4e 0x22e446384ab0d46))) (q (q (w 0x231e40488711712 0xac0b2810719e1 0x1bfc5fd85390e72 0x38b2678c60b11d2) (w 0x8dc039806d02ca 0x189c35e8cf1054a 0x182c36f83750cb6 0x329c4564cf19012)) (q (w 0x329e6fa884b114a 0x2e2445c8cf1118d 0x3152463c4ab10e2 0x135406c87a70072) (w 0x8e403380750fda 0x231c4478e1f03aa 0x305c31284cf0956 0x18fc5358a390cbe))))) (q (q (q (q (w 0x22e43518093194e 0x212c2d988711712 0x231e6fa88a51012 0x1b042a785511ae9) (w 0x1b8432186530d7e 0x3156351860b1186 0x25b43608e61103d 0x3952653cc550d46)) (q (w 0x14cc7314cf18c16 0x33c448486530d7e 0xb74351860b194e 0x22e416482d318aa) (w 0x39426bac8711712 0x1afa716c6170b02 0x35d4728c6250aa2 0x22e43518c551c5a))) (q (q (w 0xb2445288711712 0x22b422588ad05a6 0x33c4653444b914a 0xb744388b891172) (w 0x217a653c2d30592 0x19ac11589dd1656 0x12bc44d85db0bc2 0x305c31f8ca70b02)) (q (w 0x2e2445c86a31472 0x2a3a115c80910e2 0x2c9c1a783050652 0x14cc6ed4ca790be) (w 0x3956305896d1aeb 0xdd44fac75113e9 0x39563058e551cc3 0x32bc6b18329164d)))) (q (q (q (w 0x1784278866b045e 0x1604257889b0bb6 0x8ac4478e1f1caa 0x28e460b86590c4a) (w 0x1a8c049844b0c7e 0x16cc4388b891172 0xb246fa88a51012 0x8ae42588c705a6)) (q (w 0x195c4848cf10d81 0xb24169822b0caa 0x22e435188c705ba 0x212c2d988711712) (w 0x1a8c73386e08457 0x37a194cb891172 0x23a43ac84e90e5a 0x189c19486bd06ea))) (q (q (w 0x190c32288c30c16 0x2e2445c86a30dc2 0x19841ba87b281bf 0xca640486bf0d82) (w 0x190c194862501bd 0x1a8c46186e10c8a 0x397a06fcb891172 0x24c305896d0a66)) (q (w 0xe72194cb891172 0x1bfc29c876b020e 0x384a225c60b11d2 0xe34438844b0726) (w 0x197c31386450652 0x20245c488b90cc2 0x1352194c87101be 0xa9411b865580ea)))))) (q (q (q (q (q (w 0x14cc3b387a11cca 0x2424313860b12da 0x20245c488b90ca2 0x217c07e85048caf) (w 0x1b45938b091af2 0xdd422582a5046e 0x242432b838d0d7a 0x182c30f86270ca2)) (q (w 0x21c45c488b90126 0x2c9c42f46579012 0x19143d9872d8726 0x1afc360865b071a) (w 0x1a8c04983290cae 0x20245cb8b891172 0x197a194c87101be 0xca232bc4ab0c86))) (q (q (w 0x1a8c06f86571ca2 0x37e4388b891172 0x187c194cdfb1149 0x1dac6ff839c8f67) (w 0x1452463c60b0dfe 0x16fc42f84090256 0x212c46381d90736 0x1b0463c83750652)) (q (w 0x1b8445686450f66 0x22e435188c31472 0xca644788711712 0x1ece31f87b31159) (w 0x27d2463c60b1ae9 0x75470f4b098c16 0xdd458482a50466 0x1ecc48488c712da)))) (q (q (q (w 0x187c3138625114a 0x223c4388b891172 0x8ac06f83290cae 0x376a3d9c84b0b66) (w 0x1afc3308533090a 0x37c19486570f66 0x2e2445c86a30c16 0x8ac42585b310e2)) (q (w 0xca6732896c81bf 0x21c419483750895 0x140c07f8c688653 0x19a4107854d1b56) (w 0x176c2f084e3144a 0x12bc716889b115a 0x229448483290b02 0x1fb430f86530c4a))) (q (q (w 0xb2462a857d05ba 0x21c45c488b905a6 0x1cb422543299012 0x1afc3608551071a) (w 0x2e5c62a83291bca 0x2e2445c86a30126 0x21c416982c91012 0x75418d8ca68653)) (q (w 0x14cc474837b1c3e 0x24c305896d0a9a 0xca444782d30592 0x187c45286250456) (w 0x37c32986e11212 0x21c45c488b90d46 0x182c730884b0b66 0x194c48482d30592))))) (q (q (q (q (w 0x21c45c488b901be 0x2dea396c84b0b66 0x13c42f08caf045e 0x12bc716889b115a) (w 0x2294370872d0b02 0x22e4351861f0ca6 0x223c40488711712 0x16cc11580df0652)) (q (w 0x3984360472d9096 0x21c45c488b90d46 0xb4c16488c30c16 0x212c4388b891172) (w 0x231e271859a8f67 0x1cb463c8e5b0f65 0xb743f68329111e 0x212c2d9822b01be))) (q (q (w 0x8ae5c6885e81bf 0xf92194c2a5046d 0x14cc35f45b385b6 0x236c18f472d8d4a) (w 0x4cc09a87048f67 0x1a9c1c986c09613 0x11e263cc8e918ab 0x329e45684798bfe)) (q (w 0x37c32f8cf18c7e 0x22b42138df29ac7 0x13b451c8d758a3a 0x2dfa6fac0df0d52) (w 0x29ac6534dfb8c16 0x31fc6fd8dff890e 0x37d406f81bd1ac6 0x36f44524dfb9012)))) (q (q (q (w 0x23a445686210d1e 0x197c142863f0c86 0x37c30586170cc2 0x387e1ca822a9c27) (w 0x31fc70f8dff11d1 0x37d46fd83eb1c26 0xf1c1e480df0c16 0x232431f8d749beb)) (q (w 0x37d66fa80df0dce 0x1b3a6fdc56b1c51 0x139c08385050a9a 0x334442f8dfb111e) (w 0x37d46ffc8710dde 0x22e440486150c36 0x27427180d89beb 0x60c057877d0112))) (q (q (w 0x6f40da81b90fda 0x162c0ac80df0126 0x121c3174e139012 0x22e47098d349c53) (w 0xee41fb4d35878a 0x384e06f809306ae 0xf1469a88710dde 0xe346cc4d359172)) (q (w 0x186c728c3e51c5b 0xe3436b4e558c2a 0x2544282831d0a9a 0x217c44781071192) (w 0x21c43778cd11bf6 0x37d444d8d351caa 0x37d645c88090c2a 0x198c09a8dc50bb9))))))) (q (q (q (q (q (q (w 0x395631f8a391202 0x8a430583c7194e 0x35d272dc80901be 0x182c5d988c91caa) (w 0x396c40480df0452 0x186c6ff82d70596 0x35d645c88090c2a 0x36926ffc351117d)) (q (w 0x8c02382ff1986 0x5a40b7831d0642 0x202430581071ca6 0x37fc42f8a17111e) (w 0xf1c3aa81590b16 0xf141f083dd0d22 0xb2c16b80df0c16 0x37c67886e69987))) (q (q (w 0xf147094cc39986 0x9f44744cf18dde 0xc7432184891b4b 0x141c28286a90d56) (w 0x232437289510dce 0x223c0838b7719e2 0x1bbc6688dfb10be 0x35d444d8cc310e2)) (q (w 0x22e4404860b1bea 0x11e462488ac96ef 0x173223ccb7701be 0xf925bbc8a51216) (w 0x8aa661c39905ae 0x1eb42ab4cd1820e 0x16042bf8d758ed2 0x37d624484790c16)))) (q (q (q (w 0x2382709c5811ae9 0x202466889071bea 0x121432f4df59172 0x395630583e11bb6) (w 0x36b4242848f0cb1 0xf1c72a83eb05ae 0x160430586df0792 0x166a72ac4790afe)) (q (w 0x397e32f8e5b899e 0x15ac23c857d07c2 0x39866fd86ef10e2 0x1bec732c04510f1) (w 0x379c07d810301fa 0x1b541c6860b1066 0x8ac30d856b0c2a 0x39841f582d70eaa))) (q (q (w 0x182c36f83c9078e 0x1b541c684791012 0x21c430d856b0c2a 0x3992115cdfb0dde) (w 0xbf41bf48339066 0x1cac3aa817f0d56 0x40c07e88330df6 0x11e42bf860b01f6)) (q (w 0x15ac30a86d5071a 0x20245c6885f0c36 0x199c46b8ca682ff 0x2e3442f817f063a) (w 0x8ac1f282d70596 0x1b54377838d10e2 0x37d4447856b1bf6 0x22e406f86150c36))))) (q (q (q (q (w 0x8ae2448d7482ff 0x34d41f08cf110e1 0xf8c729437f9172 0x121424784890cc2) (w 0xb5c16587589067 0x1d94321865717da 0x20cc2ab87a90f5e 0x334423c85390c16)) (q (w 0x22e44048b8d10be 0x358c24188e89067 0xf8c1c786450c86 0x199418e86e31c3e) (w 0x20cc28285090cda 0x14e43058b8d10be 0x22e41bf8cd108f2 0xd5c4b2437f9012))) (q (q (w 0x24c1bf88710dde 0x21ea1bfc8b901be 0x217c5868321005a 0xf246ff83dd05ae) (w 0x37c30583c51a6a 0x1a4440488b919a2 0x20cc71683e69067 0x11c09886150c36)) (q (w 0x22e4668816902de 0x2e2443848339012 0x5fc44d837f1066 0x33243be437f9172) (w 0x13c471886911b9a 0x5fc44d837f111e 0x5fe45c84790afa 0xdfe30c86150b99)))) (q (q (q (w 0x109c2158df31159 0x3fc0828d330e0a 0x20ce06f880902be 0x15345c4c4e30b3d) (w 0x35ec235883311c2 0x1bcc35185810afe 0x182c1ed81bd0fda 0x202435a84790afa)) (q (w 0x226c273814102fe 0x2e3670388709067 0x2dda653c0931066 0x1cb45fd861f0812) (w 0x185413a82710a66 0x5fc23c80df0c32 0x1d0c0f385be84e3 0x26bc35f846b0a02))) (q (q (w 0x8a430586a30b02 0x2024082847901be 0x209c138817f0c3e 0x37c07d8d25114a) (w 0x24c5c6817f10be 0x1bec7264b7790be 0x154409981350046 0x241c470816902de)) (q (w 0x182c1388ca716ee 0x5fc404889b08f2 0x7544c3427190be 0x3494197838d114a) (w 0x37c1a883051a46 0x11e2483c12b02fe 0x241c44749878afe 0x376a138c27110be)))))) (q (q (q (q (q (w 0x241e4b686c10c4a 0x20cc35185810afe 0xe5c44d84790c16 0x7a2419c27102fe) (w 0x2a04360802d0c4e 0xfd41c68b778642 0x1604235874307a6 0x8a4049860b0d46)) (q (w 0x37c1ab817f08f2 0x18946ed81071ca6 0xfd41c686c112da 0x261c351858107a6) (w 0x24c305898786ae 0x202444d847901be 0x20cc438827102fe 0x2e3624286589067))) (q (q (w 0x25b2653c6250d7e 0x379c083817f1caa 0xe5c1f583e70596 0x5fc404889b0c16) (w 0x21c2419c83304e2 0x24c3058833130e 0x202444d847901be 0x22b2138c27102fe)) (q (w 0x5646888dff1232 0x37c1a883050d22 0x1672419c27102fe 0x1bcc4b689878a9a) (w 0x11e42be83db072e 0x5fc419885f0d6a 0x56468b41418282 0x24c1e283f5071a)))) (q (q (q (w 0x24e06f83570d22 0x2a041cd83930895 0x22b46de88a5104e 0x1b8c60b86450c86) (w 0x202430b81070126 0x20cc42f847901be 0x504438817f0d46 0x285a049c2710d22)) (q (w 0x24c44780df82b2 0x9c423c857d0d22 0x37e34880de8127 0x5061e483c70eb1) (w 0xd4c682844702e9 0x235a0bfc1450126 0x5fc049427194da 0x111e5de8d3282ff))) (q (q (w 0x5ca225c4e71af5 0x82411b806715a6 0x24c30c861b069a 0x24a23cc30d05b6) (w 0x75c5874809821e 0x182c11c823703b6 0x19c40481729067 0x11e434788ad1066)) (q (w 0xb6c42f809301b6 0x46c049447990e2 0x8e41bf8d46914b 0x5cc0338033006a) (w 0xb6c23c877d114a 0xd74425887110be 0x63c6cc437f8126 0x17402c81b102e6))))) (q (q (q (q (w 0x186c34782250be6 0x24c30c86150c2e 0x155c63f8db688f3 0x139c4708dab0afa) (w 0x3ec267860b111e 0x121c66c8093023e 0x18fc5358da70cbe 0xf1c1bf8479115a)) (q (w 0x5fc45c82db078a 0x24c1ae884b10e2 0xd7442582db1ca2 0x21c404986150c36) (w 0x380c049437f9172 0x24c0a2837e88f3 0x24c682847886ff 0xdfe049837f028a))) (q (q (w 0x24c3be88a51955 0x162c0308d5088f3 0x11e47288093078a 0xd7442582db1652) (w 0x24c0a686150c36 0x3c462c406190e2 0x2a0c0ba8c630efa 0x534348806102f2)) (q (w 0x22e41bf889b0126 0xdfe05581a080c3 0x22b423cc68f0699 0xf1c11b88330412) (w 0x1fb230ac3e5078a 0x19c30a82d912d6 0x36c186880902e6 0x217c0a283970efa)))) (q (q (q (w 0x1856425809302fe 0x182c19081d710f9 0x5cc03d837e8c2f 0xf941e4861701f6) (w 0x1534049847304d6 0x1ec0b9437f808a 0xb6443e87ed01f6 0x1141bf82cf16ea)) (q (w 0x25b4351860b0c2a 0x5fc42f8145072e 0xbc049835d1096 0x5141cb896d0a9a) (w 0x11ce049817f10be 0x1141bf8b750c2d 0x2a0c0ba861501f6 0x11cc4b686a31096))) (q (q (w 0x217c1cb8093028a 0x9ac13a86b50786 0xdfe438806102fe 0x204305c8090ef9) (w 0xdfc0bc8a8302ea 0x21c4049814508e6 0x9d403086b50786 0x11aa030c17f04d6)) (q (w 0x15cc659417f8962 0x17c305426b8dde 0x24c1a18a8302ea 0xdfe0948a0a84eb) (w 0xd641e9814504e9 0x1782030c0610126 0x1a9c54040938412 0x198c2ee42758eaa)))))))))) (q (q (q (w 0x11ce31f8a390787 0x182e37f876b073d 0x177230ac08d1c1d 0x2fba30bc2a50556) (w 0xa14330461985f6 0x1df61868a0e8c37 0x197a3f6c4b11af1 0x355c21788098962)) (q (w 0x4cc09a86f90f16 0x20ce27388c50a3a 0x187c3798d090cc1 0x1d943d485570d6a) (w 0x20cc2be85390b02 0x31d43de87d305b6 0x12242a68127022a 0x3ec283840d0a0a))) (q (w 0x4d40b5484b89ce 0x14c11b485f80da 0x223e217804b10e3 0x212e34985d11095) (w 0x1e2c584888f0a41 0x14e432b876708d6 0x1137 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(23,990895282383405189),(47,101166278189191),(48,235),(49,131404995559591),(73,91816603738182),(76,574467049676703749769207529604),(88,999895334611198087),(93,113812205592726),(111,14899929301),(134,3099287203109908037636),(160,1819512527936544812),(191,15053043121985788936263),(196,1126021967399051411),(225,1842018980395655174),(226,16913375373),(227,136901949825159),(228,1121518367436087446),(229,1071984270167023791),(243,10773132750418941878276),(244,10773348923201055662084),(245,10773348927599370608644),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(264,1324083581899038726),(265,1324114368627269638),(275,1035923583082487942),(277,4575269962973801201733),(285,563006585048571945),(287,262470492037476331143924383783),(289,99517145055293),(290,1004423676002009236),(291,120958896783493),(292,90713736257556),(305,1806001728584532012),(309,16980476097),(312,60480052314174),(313,76171587928187214358814888),(314,119688268305303805549199404),(330,70730351792705522560581780),(346,1107986675551035542),(349,262473817321413092963657302052),(362,292766964148019217),(378,162179173105668),(379,105564995911824),(380,8523422683936004055175),(385,1842004136921817106),(404,283753167957860360),(414,1153060607123661005),(416,6241755184),(417,104465954029718),(421,101167217877125),(435,815244451555491988),(436,140754199945385),(447,125908847075461),(451,1108009767241474203),(452,68727664451629),(464,37480611392548597437677612),(466,1053948428361777314),(468,1053946228801650850),(470,1139539361270186146),(481,67627347927078),(502,140754200355009),(510,1153027619828400303),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(523,1044949476517675141),(530,8560316187478465282246),(545,1035945575865442438),(547,3800484190580992688135),(549,563017029469773901),(565,1837526928123871308),(567,923326993851793540),(569,6912983078),(570,932334193106534532),(572,1040435979473961110),(573,986377388634980484),(574,4058747620857078947877),(575,119860593524899),(584,136903627784342),(601,4058707082415199346758),(603,968383332164452484),(604,125908847075538),(638,981902380739747986),(645,55531914371117),(658,262474420123940274566078980100),(660,122060220711062),(663,14430101654),(668,52232909922324),(672,9076816019291618558130),(684,37480611536681379847323724),(691,1139547059999326328),(724,213861857525859),(726,15436906723),(729,35738289143849),(736,633901773896644844117984641221),(738,1153060608197435573),(756,1139547611432755384),(760,1071984270166769830),(773,37480611406061045989883948),(778,828755250437603461),(779,56631426015279),(780,1107989972004528167),(781,43984559145005),(791,13429788191944442740780),(796,130307430383788),(797,138554371571884),(806,16040902862),(807,16040706222),(810,101552757571491346751102985),(811,6375989296),(844,140754200363177),(857,138555311210682),(860,4612240016713468903485),(866,68726725247036),(872,609120302651991739086420516884),(886,990895282383323269),(890,213856219611140),(891,70126147164337932551733268),(892,216055242866692),(893,218254266122244),(894,140754200363201),(895,1751958533056086060),(896,222652312633348),(897,3318039),(898,224851335888900),(899,7748447747163028619411),(900,885524789128048197636),(901,3318025),(902,3350793),(903,3318029),(905,3318031),(907,3252501),(909,3318037),(910,3350805),(912,2875671),(914,833250047998459944),(915,3350807),(916,3186971),(918,68726725271643),(922,3318049),(923,3350817),(925,3219749),(926,3252517),(927,3285285),(929,3350821),(930,3186983),(932,3252519),(933,3285287),(935,3350823),(936,1769972931565568044),(937,1787960941393371154),(938,1783483730447679532),(939,1801471740275482642),(940,1819512527466643500),(941,1842030525603495980),(943,1751932144374407186),(944,1769946542883889170),(945,1819486138784964626),(946,1751958535203831884),(947,1769972933713313868),(948,1806001730732277836),(951,3350845),(952,3187007),(957,3350847),(958,115458788458643),(960,3252549),(961,3285317),(962,3318085),(964,3187015),(966,3252551),(967,3318087),(969,1824016129241759820),(970,218259904036963),(971,1783483732595425356),(972,224307217989731),(973,222108194734179),(974,3219821),(978,3318097),(983,3318109),(985,3468379728164451172372),(987,3318111),(988,137451705696443),(990,80273342496875),(991,756685010740740136),(992,1026900988382969956),(993,954843394345042004),(995,864771401797632064),(996,37480722248671019093557292),(998,1134987379439861884),(999,963850593599782998),(1000,1035908187637710950),(1001,684627416702812184),(1003,127008022667411),(1004,8634116662475946819734),(1008,12953395335),(1014,170159628649093779127057260183797836595204),(1017,9224493560170953719986),(1022,810728206269186100),(1028,43985767292976),(1031,1153060605781278769),(1033,12147957910),(1035,139102651064468),(1037,69521167673649961417113753),(1038,54429382639636),(1039,1837528577726980174),(1041,92919001415815),(1043,68726255427661),(1045,950360688592978068),(1047,127008962699433),(1049,30831076779918801397555204),(1051,55531042119757),(1055,486444288650321940),(1061,2575997437365273479413259811077902575325585473),(1065,864775251229179968),(1071,391835709247488007),(1074,8449568142649491169340),(1080,319781964573900807),(1083,454900949786730537),(1084,1139527814585942150),(1085,262461424171356899302904479748),(1086,262461424171356899304313880582),(1087,68915560935102388437680265),(1088,1117012568181407864),(1089,1116972980930379896),(1090,887298197302730884),(1095,12027736546106338050089),(1101,1182078346514173999450472273287828731502690308),(1114,216195324652494865),(1118,1139548160517644476),(1119,1107989974287294614),(1120,846777897163497605),(1121,8389378110),(1122,51682885672982),(1123,14899970193),(1124,6308913214),(1125,8523332619641111781512),(1126,108313439240333),(1127,382838957635182617),(1128,106115020243097),(1129,131401304367238),(1130,1071984270166614182),(1131,8188125246),(1132,122609238179892),(1133,51682885394454),(1134,138003474981012),(1135,1153060608130326676),(1136,50583374045204),(1137,103366240919692),(1138,954847243776589908),(1139,141303955292224),(1140,32039854985043497118449708),(1141,1053948428495978658),(1142,60480052568134),(1143,1580821749363753036),(1144,140754199969961),(1145,101715093749800),(1146,101709120864280),(1147,9076843046387410722982),(1148,968378385838784662),(1149,11812348037),(1150,8389509214),(1151,135254360342678),(1152,60479448473622),(1153,1139548159443738805),(1154,14295908557),(1155,37783433345942191002468412),(1156,8389509182),(1157,6863004042621361627236),(1158,14899929223),(1159,108099036648620036),(1160,1112492474403037332),(1161,8633945523490613698722),(1162,120960574922900),(1163,9335178522163913654413),(1164,12818817127),(1165,16711614633),(1166,140754200223937),(1167,9076626844464413065351),(1168,17181909176),(1169,103366442524819),(1170,959370087072440467),(1171,117108257243272),(1172,855785095612776583),(1173,1116976830361927800),(1174,1044962122311188646),(1175,1153060608130326709),(1176,633901773306272447823716139170),(1177,3252503),(1178,84122639433780),(1179,6912983102),(1180,139102516822164),(1181,101715093651496),(1182,1053947328648847525),(1183,101715094102056),(1184,14430126215),(1185,1071984270166769833),(1186,139100570427540),(1187,855785096015585430),(1188,1108003719122149526),(1189,1153060607592603709),(1190,14430027926),(1191,116010826121366),(1192,6308741171),(1193,9335052421375286984858),(1194,1107986674544197683),(1195,46733808001044),(1196,571983915231563073497886507032),(1197,1153050161427570885),(1198,51682885484566),(1199,84122774044758),(1200,968375086901149846),(1201,118209849352342),(1202,1153060605781278896),(1203,454896551270359060),(1204,14295867540),(1205,84122707067025),(1206,8389361724),(1207,8389492796),(1208,136901613223960),(1209,454896551270432809),(1210,101166412406917),(1211,1044961022799683748),(1212,45633759518740),(1213,144296839291692997547935750815162031980548),(1214,170161456337568176345753887287366488571910),(1215,76170960756909156876255428),(1216,454892702644117542),(1217,623992510520599813130888511621),(1218,32040223973969267557703684),(1219,17181687901),(1220,101167217803412),(1221,16980336855),(1222,1126021967399051474),(1223,9335097462319832735940),(1224,936861432166858888),(1225,71334740861516985945653381),(1226,463926291520200745),(1227,68726255394893),(1228,74357571811288038425936020),(1229,1126026915603955899),(1230,1044949475913769093),(1231,139100570427539),(1232,16845889630),(1233,1044962122311188649),(1234,139100570427525),(1235,8389492828),(1236,9335160511064878760114),(1237,486444289657053225),(1238,562985691106377760),(1239,68727664549933),(1240,562985691106320416),(1241,9445786914167316676770),(1242,70126147164337935236415580),(1243,414377898519330841),(1244,9445602263833815408807),(1245,1153027620096827559),(1246,122058542899350),(1247,563017029805154357),(1248,83015275585556),(1249,563017029805252677),(1250,103366442524836),(1251,120958897053836),(1252,125906430894253),(1253,136901345706132),(1254,67623992074260),(1255,4612100396326712680473),(1256,8633945525140149616802),(1257,864795044452089920),(1258,1067478470777864340),(1259,454899300049428518),(1260,136901815607429),(1261,828761849185280148),(1262,382835108740366361),(1263,846776245680496677),(1264,136901815607460),(1265,136901949825174),(1266,9335097462319832473764),(1267,108307600261140),(1268,414379000178581529),(1269,589329282504707858800415850583),(1270,68727664844892),(1271,8389435484),(1272,9335106449725059252369),(1273,9076798001592627675286),(1274,3910998008641085620268),(1275,262470492037476331694015856686),(1276,1053954476346949782),(1277,1121513967375269952),(1278,8560320698775009263749),(1279,12953493525),(1280,238708374114467845),(1281,120958896734355),(1282,936845491127328910),(1283,68725651243059),(1284,563000534983155732),(1286,1126035161941188755),(1288,1745043),(1289,14295416979),(1290,120960977436820),(1292,16712007833),(1293,113260906021007),(1294,101166412406932),(1295,83018967040070),(1296,179771359150084),(1297,8188051503),(1298,14765711568),(1299,1044961022799618212),(1300,120960573808661),(1301,15905701936),(1302,1044949475913932933),(1303,59380406312996),(1304,828744801721294942),(1305,495452589698629654),(1306,9445872477612233072813),(1307,936844941103079560),(1308,8188125278),(1309,136905708019896),(1310,1121523316177813670),(1311,135254628819142),(1312,14430027923),(1313,563009333827960868),(1314,136903627546759),(1315,869298644079460476),(1316,6912786470),(1317,60480052568102),(1318,136905708314808),(1319,69521019982594984262156422),(1320,1107994922089595015),(1321,56826302738939599989284932),(1322,16040648878),(1323,4095641104608263618604),(1324,127005942497455),(1325,16711999672),(1326,9445872513899271258316),(1327,4612176960270029594628),(1328,1062975421309026341),(1329,6913040422),(1330,292768063391211537),(1331,828761849185116293),(1332,6913015878),(1333,7248601136),(1334,67627347927110),(1335,17181671629),(1336,17181941965),(1337,626468994951359375908892221589),(1338,17181630672),(1339,118209849352345),(1340,17181573325),(1341,17181688027),(1342,17181663447),(1343,12349284485),(1344,68727664844860),(1345,101165338640517),(1346,117111142907997),(1347,136904701681848),(1348,846777897163456665),(1349,1130530513351917630),(1350,1071953480082833553),(1351,66498779220541854063067284),(1352,140754468946108),(1353,139104999710908),(1354,1126004373065261234),(1355,846777897163235461),(1356,120958897053844),(1357,126458065182804),(1358,9076843046387410083975),(1359,9334921797192333410452),(1360,3763487110841554223108),(1361,8781690634858913120422),(1362,9445809432165856247983),(1363,8449626707038779580580),(1364,9076626844463137890439),(1365,96766755192968),(1366,999903582626168977),(1367,9150521906049252991096),(1368,8449437547608159715461),(1369,626473528607488225424522363030),(1370,1040435979876712623),(1371,1040435979876737174),(1372,1044962121102721159),(1373,101165136601127),(1374,6678478041343066439696),(1375,122058140147862),(1376,1153027619828392086),(1377,990895283188695173),(1378,56631627399206),(1379,1139531664621265005),(1380,864788446912512165),(1381,1071978770998018193),(1382,1134986279256465449),(1383,954842291477291049),(1384,792725353370058887),(1386,1026899886588960809),(1387,9150242661430939549736),(1388,9335106449725394895010),(1389,959382179284066437),(1390,106115221471382),(1391,864770297587703849),(1392,126455917699124),(1393,1130533264211607716),(1394,77380587570812985120686244),(1395,125355601207437),(1396,2039977),(1397,35738288914449),(1398,6789217068525546537093),(1399,63777626147688221615734916),(1400,6198795142531518595112),(1401,810732055700734004),(1402,6789090944640598294596),(1403,22542404493329),(1404,563005482785480745),(1405,9445872501804106219668),(1406,846777897163571333),(1407,5192923326925279062998908862267554),(1408,1747442840008957956),(1409,35738154770464),(1410,8412706192894945697940),(1411,68916889132204192324452500),(1412,1842020078028251140),(1413,130307430383781),(1414,382843355748802580),(1415,262474420308376188456381071364),(1416,633901773084911518939671339176),(1417,91820294275113),(1418,8633945523490613641361),(1419,869298094524989503),(1420,15053034114787272507470),(1421,7822234720708013883476),(1422,1130538760830238870),(1423,876592),(1424,77380587633862830215102636),(1425,14429888659),(1426,387322213545590788),(1427,106115490029744),(1428,1761427),(1429,14429986997),(1430,4501496501875354673202),(1431,88859811093664354722414598),(1432,5963280993770635033587318106955782),(1433,1153060605445120093),(1434,106115490029732),(1435,16039673904),(1436,75319768064036),(1437,56631425687559),(1438,120960574963893),(1439,1026918033095172228),(1440,9261373528722122129470),(1441,139102516822197),(1442,139102516822221),(1443,6913040454),(1444,981897982156210240),(1445,454907547460436005),(1446,114361021636741),(1447,121501739794452),(1448,1432212305764409390),(1449,932341889620869256),(1450,8634058123376835305605),(1451,792728651904909447),(1452,1107991623957389462),(1453,876624),(1454,454892702778163205),(1455,7248601168),(1456,68726255534148),(1457,16912310332),(1458,8389435452),(1459,1135032464650698812),(1460,14314961665113761153068),(1461,120960709206197),(1462,8389484636),(1463,118211393142934),(1464,68725651243067),(1465,549493036447842323),(1466,8187682863),(1467,722994766375841373051123204116),(1468,139101174407316),(1469,81915763957768),(1470,103366241058964),(1471,3911115112128344326160),(1472,127008492937429),(1473,3099395315889445421062),(1474,106115490029716),(1475,7181475876),(1476,140752388325521),(1477,549493036112388155),(1478,60480388046925),(1479,9335097462319832539309),(1480,463893304023654407),(1481,68725651284027),(1482,56631627227183),(1483,382828510462550021),(1484,59380540940324),(1485,463924644064911430),(1486,1459212464192790532),(1487,59380540940356),(1488,139101174407332),(1489,55531578957860),(1490,11732678730511248998446),(1491,1108003718585270438),(1492,118210252128422),(1493,120960709206164),(1494,139100368961684),(1495,1153060607593250995),(1496,876638),(1497,6308765755),(1498,869295895300309140),(1499,106115019087893),(1500,454917444675936324),(1501,130857387729111),(1502,56631627014151),(1503,1153060609606778989),(1504,68723839295520),(1505,4501496501875354517541),(1506,37782953708079925550268453),(1507,108312969494662),(1508,549495786166698034),(1509,9076838520244573429910),(1510,68916630846242718391238756),(1511,184668476852469765),(1512,1026940575633997924),(1513,454889953395154949),(1514,127008023158934),(1515,968380035508904086),(1516,81915763957782),(1517,90712930852872),(1518,14966300734),(1519,990909030104334517),(1520,8412706192895818137748),(1521,12818792542),(1522,1108007568553697430),(1523,5476443726140886613743508215889926),(1524,12953493652),(1525,7181475908),(1526,7382483003),(1528,70730204196258027511496836),(1529,14905446628855839596585),(1530,981902380337037398),(1531,14295769269),(1532,1153027620096876720),(1533,50583642480708),(1534,76473266007791356970631330),(1535,810742502202318997),(1536,1044962121573073032),(1537,936845489248256133),(1538,9187505472788638302376),(1539,117112082825397),(1540,91812442480648),(1541,103366442524835),(1542,486444291670548557),(1543,127557107327109),(1544,5132058759699407531524040141357188),(1545,127557309087877),(1546,959382182505652371),(1547,8389451838),(1548,140754200477877),(1549,59380540940329),(1550,8523395679379461947524),(1551,70730019589193056174588066),(1552,68726389776432),(1553,846776246755033235),(1554,16040730798),(1555,1026922432013565992),(1556,3800484178484821090336),(1557,1468220762757849127),(1558,8560081976655523119113),(1559,56631426162767),(1560,62871226962398830050476096),(1561,9076653869361316356265),(1562,10773389459995748507652),(1563,454914145603756037),(1564,563017030878896181),(1565,8117526753722108256404),(1566,230282539526668469289428901894),(1567,454892702778204165),(1568,828761849185116221),(1569,17181688015),(1570,2097359),(1571,986372990856986758),(1572,8389451870),(1573,139104933036216),(1574,1035950524204638342),(1575,68726859538480),(1576,55617266180316484999348264),(1577,101167217713285),(1578,68726724976693),(1579,139102516707476),(1581,9076626844463339307143),(1582,1108007568553951385),(1583,855785096015429767),(1584,990895283725607045),(1586,7785255666367503343748),(1587,101165338624135),(1588,3689691126247949647876),(1589,8412674663849263308932),(1590,74357719601440899886153894),(1591,756688860038086696),(1592,1121526065091354820),(1593,92369111253032),(1594,815243901531111464),(1595,1121523316177813639),(1596,2535568627544799430176281404489772),(1597,104465953898535),(1598,414377900465627161),(1599,51682885640271),(1600,9224480048822248685746),(1601,1035925232349929606),(1602,1153060608667197628),(1603,999903582089298055),(1604,999903583230148743),(1605,1031425481885761669),(1606,60478508769297),(1607,1153060606586691772),(1608,1004423673317326988),(1609,17181671569),(1610,563005483121025065),(1611,68726054076466),(1612,136904097628353),(1613,120960574963845),(1614,1153060609606779073),(1615,1076482369484349590),(1616,14765695109),(1617,14899970255),(1618,14765711567),(1619,68727664918605),(1620,1071984270167023831),(1621,84122707067013),(1622,1040449725517054102),(1623,125908377288852),(1624,70126147164355531113824388),(1626,1044962121572974728),(1627,70125593703468927250366550),(1628,1062977070777933988),(1629,140754200363223),(1630,47833453633555),(1631,140754200355045),(1632,117112082899092),(1633,68723839320109),(1634,2211045120615205820761285750472708),(1635,117111747281044),(1637,101165338640519),(1638,1121518367436087431),(1639,140752253083729),(1641,139102651064525),(1642,53882177339442),(1643,14430101639),(1644,84122707067015),(1645,139103120883905),(1646,1761415),(1647,14899970253),(1648,125908847075476),(1649,1031445275242569881),(1650,120960574455955),(1651,1324083581899038729),(1652,125908376821907),(1653,1044962122512498852),(1654,14765654223),(1655,609133602644441524198700105860),(1657,14899871949),(1658,1126021967331868826),(1659,9335097462319832506541),(1660,60478508769321),(1661,309517049676330112222369390638),(1662,1108007568822427798),(1663,135254628819094),(1664,70126147096801536703266948),(1665,14295793812),(1666,12349284487),(1667,9335178522162771918896),(1668,140752388325457),(1669,968378385436033174),(1670,68726255263797),(1671,139102516822212),(1672,1040432680939102358),(1673,7859141737249454194841),(1674,108862792409223),(1676,14765654111),(1677,16711983257),(1678,101166412406934),(1679,1787985130246430726),(1680,810740302977540228),(1681,103366241099924),(1682,125906229469332),(1683,981901280825409620),(1684,954847243642388564),(1685,112710277824657),(1686,16040706225),(1687,1031430430090764457),(1688,1040435979876712614),(1689,47834460635158),(1691,887308094182588581),(1692,10847149439983603220486),(1693,127008962560169),(1694,959367887847833764),(1695,579421832443704351003906179112),(1696,981897982155882520),(1697,128657491894407),(1698,15503941847),(1700,6789194545579406041221),(1701,563017029805056045),(1702,828746454143238289),(1703,8560068465856640852101),(1704,122060220711065),(1705,15235457229),(1706,563000534513369133),(1707,1468229559052197894),(1708,35738288988192),(1709,1044961021927252132),(1710,14966276199),(1711,828761847507370120),(1712,25390246427772384673071110),(1714,122057535963278),(1715,423386199231766547),(1716,16712007849),(1717,12953493657),(1718,1108003719927611545),(1719,14832083004),(1720,959366238378991749),(1721,8560118005452407775367),(1722,4575269962973801201740),(1723,55531914502212),(1724,20771337617170998147547140217255280644),(1726,101166815166614),(1727,101166815191190),(1728,1067480668794552456),(1729,1918569481602930360324),(1730,101165338624136),(1731,828755250437603476),(1732,17181909161),(1733,16980582553),(1734,1153060609606721724),(1735,17181671631),(1736,1130524467044843668),(1737,9445602264933595422873),(1738,10773348927599706152964),(1739,71335183677961894102401192),(1740,139105000063164),(1741,106114214838422),(1742,5369094183),(1743,3984951630216428855321),(1744,563005484463202345),(1745,37480759142159166646894668),(1746,262470492037476330044412796974),(1747,7382720599),(1748,1837524728295251974),(1749,999913472190464020),(1750,32040039493016630860300332),(1751,1053962173599064197),(1752,68725651284021),(1753,8560118009301034016903),(1754,1116976830227726456),(1756,32038674249289996760563716),(1757,16711999641),(1758,1108016365720871081),(1759,626473528607488220476518711446),(1760,1475820599486753849348),(1761,30224768984008543076139012),(1762,32038674249289998237229062),(1763,60478978646078),(1764,32039854985043494433767428),(1765,60480052158502),(1766,14899929235),(1767,454892702778335252),(1768,8560118009301034123397),(1769,1153060608667254963),(1770,1071983716921057446),(1771,130306893258900),(1772,968389931314954393),(1773,3911128627875431432268),(1774,247606143699950350403966746630),(1775,1153051809688305837),(1776,8707908163811694452869),(1777,106115020038277),(1778,8188166223),(1780,103366241099940),(1781,1918569482702643314692),(1782,1031423832416788613),(1783,120960574496901),(1784,990909029970133125),(1787,130857387729065),(1788,1062976521022226645),(1790,17181688021),(1791,1107989974085869718),(1792,454892702644117512),(1794,32040297760945562395926534),(1796,68916815426303677304217637),(1797,32947139749155317058322478),(1798,382835107062530056),(1800,136904567349432),(1801,37480611545690228772233292),(1802,7342533809698187034756),(1803,7342691439533838475398),(1804,32040223973969267557703701),(1805,32038895664263178060308496),(1806,1062975421309165732),(1808,309517956961044677848734318638),(1809,103908211294240),(1810,25691629129781720024924164),(1811,26297162157911442179801092),(1812,13429788191944442781740),(1813,1319612968828518444),(1815,139102651064516),(1816,139102651064453),(1817,9076798001592225022102),(1818,12349284488),(1819,12349415577),(1820,68726725238869),(1821,1112492474403037348),(1822,97925795604661681705484313),(1823,68725584339012),(1824,4095641094160554164232),(1825,17180631121),(1826,88859848225870223514075159),(1827,391859898503290888),(1828,454917444138770437),(1829,463926292795170823),(1831,15053020597940338221132),(1833,382843355748802585),(1835,7382507579),(1836,55531042086960),(1837,14899970129),(1838,68726792265790),(1839,122060555534384),(1841,32039854985043497520996368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c09381150f81 0x1b9c32283a09097 0xf9458f8bb31186 0xe443228dac914b) (w 0x1d943d485571212 0x122445285390cae 0x2c7c27385050a0e 0x142c452c2db07ca)) (q (w 0x22b61e282db07ca 0x1f6a45cc1bd15d5 0xf143fb88b9015e 0x6f405787e69417) (w 0xb6c45683e91006 0x17cc1e285a51416 0x10ec112834d00ca 0xc1434783111096))) (q (q (w 0x1e44447484b81f6 0x1b40b087050a42 0xf941c68330915b 0x8240ea834d078a) (w 0xc1434782370472 0x3fc4198657115a 0x17442738bd3115b 0x1446f54a0b85b6)) (q (w 0x283e27388c50a3a 0x196c41b86231b59 0xf1c1e486df0cbe 0x3746994a17963e) (w 0x1c743c6810b111e 0x195c2bf846b0f2e 0x8e2569cb1f141e 0x2b4e569801f03be)))) (q (q (q (w 0xc4416d8a0b1cb2 0x13ec3834a0b8ba2 0x1efc05080190306 0x2d3406b80d9016a) (w 0x1c143ed804509c6 0x15fc50b846b1172 0x20cc32b8e591092 0xf5c1c54aeb80c2)) (q (w 0x9dc00c81830d62 0x2cc05a87bf0752 0x1844088305015e 0x35c04f80a117df) (w 0x1f6c27180d9169a 0x2bac631c2df18b3 0x282c3fb810501fe 0x4144564a0b8ba2))) (q (q (w 0x282c422880305b6 0x20ca456c5d109ce 0x141428384891136 0x2cc244dcb1f09ce) (w 0x1aa46d3866f0c8a 0x1be43b3874f01ca 0x144447878b0f22 0x282c63f88089417)) (q (w 0x2314404c51d163e 0x141c20685050912 0x330c4524b3189ce 0x1d943d48557142e) (w 0x122416d8b1f0cae 0x139c28285390a0e 0x1482452c2db1662 0x14e432b8a179c0a))))) (q (q (q (q (w 0x2bac41980050266 0x141c20685050912 0x1fdc631884909ce 0x8e2575c311114a) (w 0xb6c44d8073005a 0x141c57588451006 0x22b62e884e7115a 0x2bae25888fd0aad)) (q (w 0x22b2598c7010281 0x2a2c36a484b9096 0x187435e88a51152 0x174416d83e50cb6) (w 0x229627385050a9a 0x14840298a211aad 0x41407f815f046e 0x200a456c4e702ca))) (q (q (w 0xfa418888ad15a6 0xe34452848705b6 0xb6c1f2865f0cb6 0x3162452c5d10622) (w 0xf1445287f71172 0x179431e8305069a 0x17dc42585e70bc6 0xdd414087588bc7)) (q (w 0x8dc11c8701054a 0x58409a83e907d6 0xa041f545e582be 0x8dc119816503d6) (w 0x22b66348502914b 0x197c32d8487103e 0x1c143a088a50bb2 0x148432b842b0e02)))) (q (q (q (w 0x41427385e5118a 0x288616d8b1f01fe 0x2c24382842b0a41 0x10442998bfa95a7) (w 0x34ca5fdc78708d6 0x83c2158237008e 0xdec1bb83e498b3 0x207c2dc4c638ec6)) (q (w 0x14ec3cb840b0a06 0x17944628521095e 0x184c07f810509ce 0x1c0437d8c630cde) (w 0x3fc08284e715a6 0x14f2659c5a718b2 0x2ee4281437d86fa 0x1d5c3374bb98816))) (q (q (w 0x19ba3abc61304c2 0x318c2ab8cc98a6e 0x334656987010f62 0x183c5c3822d1495) (w 0x155c3d4876519e3 0x23142908539095e 0xc4466881331c8e 0x141c20685050912)) (q (w 0x334672585a709ce 0x2e6e4bd84291735 0x318c337861308d6 0x345e2738ad30e02) (w 0x8b4474862d1731 0x76452b4d33841a 0x34ca69aca4b0466 0xc0469a822d170e)))))) (q (q (q (q (q (w 0x12bc2d386a30cde 0x4cc72388c50a42 0x169c273854f1a2e 0xc446688d179c96) (w 0x141c20685050912 0x12c447e4cd189ce 0x351e2c0851d1a67 0x1e2223c42b088d)) (q (w 0x2e6c3cb4d63837a 0x139c00386fb0eae 0x1034668889a9737 0x110a668c4e70a0e) (w 0x115c06b84c7015e 0x334616d8cd09af7 0x14e46dbc7b10aad 0x1224290851d1612))) (q (q (w 0x379e27385050a0e 0x34ca6f9c4650aad 0x11942174df5895e 0x1e443d88de70aae) (w 0x12240b581351612 0x37ee27385050a0e 0x115c06b82bf14a9 0x178e1ed85e31096)) (q (w 0x9845c3822d1a69 0x12bc3c48765085e 0x155c68b889a9097 0x1414244884b0f52) (w 0x14e42738507081a 0x14840b582db00da 0x369c30f8d749097 0x2d1c31f8a6b0852)))) (q (q (q (w 0x212428284891137 0x345e66884e70a0e 0x10ba69acb091c9d 0x1e34290816b0096) (w 0x195c23587971612 0x122468b88330a72 0x139c283840d0a0a 0x24da419ccd11092)) (q (w 0x5bc5cd83e10a66 0x18246bd80671c8e 0x1a4c2e885a7088e 0x122420485af0a2e) (w 0x138c161840d0a0a 0xb7c3ed84e70a0e 0xf8c37d82749a2f 0x5ac0b78dfb026a))) (q (q (w 0x31cc2f180671c8e 0x138c68b8847169a 0xb7c16b82cb0fb6 0xc440ae88330586) (w 0x212420684090b5e 0x9d666884e70a0e 0x9d418882db1965 0x148403688708bc7)) (q (w 0x223a419cb090e0a 0x139c4628521095e 0x84c12f85e490e3 0x4d411b86f90e8e) (w 0x20cc3c8887102c2 0x21c607f810509ce 0x1b0a659c6110ead 0x2fca668c54f0d4a))))) (q (q (q (q (w 0x21c268bc5e51766 0x9d42f1887185b6 0x1aa43b1866e8bc7 0x2e6c3a38e451766) (w 0x2ee409a86f90e02 0x11aa6bdc4e70b4e 0x14842148dfb8afe 0x2b4c5dc8d7b118a)) (q (w 0x35ee42484e70b4e 0x380e1df857317c1 0x139c28e8d331b51 0x16044248dfa9b53) (w 0x380c42788271b52 0x3ec2d781351612 0x9d408280ff1af6 0x2dfa6d4c5e30622))) (q (q (w 0x37ee30f86610e5a 0x37ea703c62d0d81 0x13ec00c4dfb9092 0x34ac0d980f9016a) (w 0x2d3463987bf0306 0x1f6c2718dfb0586 0x114025816d037a 0x380c42788271542)) (q (w 0x2314290857d095e 0xc442738d7b1b52 0x3fc08280fb0b5e 0x1842f1830504ea) (w 0x4142578aa084eb 0xb0c60445e381fe 0xec459383d30686 0x115a695c875069e)))) (q (q (q (w 0xdec4a84d7b8c12 0x141429b866f0ec6 0x169c46281330622 0x277c3374da989ce) (w 0x3ec28085370b7a 0x199c1be876293bf 0xefc4ef8cd506fb 0x19ba4efc4e70622)) (q (w 0x34ac2a786a506fa 0x2e6c6d4816113be 0x169c7248bb90e02 0x4c413a831109ce) (w 0xdf646281350266 0x1d8a4efc6b50aad 0xf4c5ac4da986f6 0x12244ef4dfb8d1e))) (q (q (w 0x119458487b10a0a 0x4d4283840d1542 0x14741be88c50266 0x37ec43a49df89ce) (w 0x277c47e8dfb9162 0x141c2068aa10962 0x4c4273851d04ea 0xdf446281350266)) (q (w 0x8e414f821293bf 0x3ec5d64e0f846a 0x1be43a38e0f03aa 0x277c0b08133020a) (w 0x387e462813506fa 0x387c6fd8d331541 0x4d41be89df020a 0x231428e81310266))))))) (q (q (q (q (q (q (w 0x35ea1bec27509ce 0x33c473149df89c6 0x14840b48075095e 0x14e45cd81331c8e) (w 0x392c1be82750622 0x139c2d38bb91c92 0x3fc2bf8b9a99e3 0x392c7248bb919e2)) (q (w 0xdf418884e70b4e 0x1ea4257876499e3 0x122429c85571bce 0x35ee27385050a0e) (w 0x2c24382806d02d5 0x1484002842e9c3f 0x1d9c5848e1f0f16 0x391e2c08e2d88d6))) (q (q (w 0x141c244853910de 0x2e82726c4e70a0a 0x39347238b8703aa 0x103428284890a72) (w 0x2422728c4e70a0e 0x1ef41128d31078a 0xec41998127022a 0x22ac0ea8305069e)) (q (w 0x391c3078b87116e 0x12242068e511c9a 0x139c28285070a72 0x393602982349c8f) (w 0x394609a806d0a42 0x14843a381611c1d 0x139c72885e30df2 0x2da22f1c0ff020a)))) (q (q (q (w 0x1b1c33783770ebe 0x14ec28185b70b6a 0x16dc4d3475f8a66 0x396616e81c09cab) (w 0x2c24419823102da 0x414730c46b0e6e 0x7643af882710de 0xc4472380ff0bc6)) (q (w 0x2eb443a858109ce 0x391c2f181d501f6 0x1d7e1be8cf104ea 0x2fac2bf85811cc1) (w 0x3fc08284e70a02 0x39542814beb8bc6 0x209c2f184e717d6 0x391c5db85e297d7))) (q (q (w 0x9d41be8cf10ebe 0x153c481884e86fb 0x141c2a6840d1736 0x4cc18884e70a0a) (w 0x211c2d38671026a 0x4c41e98b590d1e 0x211c2d38bb913fe 0x4c41e98b590d1e)) (q (w 0x9d441e84e7118a 0x31cc64445e386fa 0x2c1c0938c7507a6 0x20f41a785af0762) (w 0x14142a6857d04ea 0x178e1be85e309ce 0x1d7e1d986ef1621 0x2c1c2a6861f1485))))) (q (q (q (q (w 0x16bc1d8833303aa 0x178c07d8b79109e 0xdf413a883d069e 0x1bbc2b98afa84eb) (w 0x21bc6d38d7486fb 0x1fc61845e38d6a 0x17642f14b9b8f8e 0x31a4011802d046a)) (q (w 0x147409a81330852 0x139c28285070912 0x9643b14bb7918a 0x4cc6344c8983d6) (w 0x1224723c13519e3 0x17dc10485ee9cab 0x3954011802d046a 0x109c436868f0b56))) (q (q (w 0x398643584e70a3a 0x139c2828507176e 0x1a843704bb7918a 0x23f443a4e638daa) (w 0xb411a85d9176e 0x4cc7308c690046 0x122428e88c5026a 0x2ede27385050a0e)) (q (w 0xa7c3a482cf0ea9 0xb411a8e0f0472 0x2ec45d98e550046 0x1a9c3604e61826a) (w 0x399e16d82389ccb 0x3954734c023005a 0x139c2828507176e 0x2e342f14bb7918a)))) (q (q (q (w 0x178e2a68e630c3a 0x138c0ce81831735 0x123406487df0ae6 0x178c2818c690906) (w 0x176421482c3015a 0x8d47078239041a 0x2eb41df81d503fe 0x147437c87470e22)) (q (w 0x269a056c86b09ce 0x3262a885030916 0x1474214848d9af2 0x95c10945e389ce) (w 0x383c6ca81eb046e 0x2b42f188748e23 0x1d0438880071966 0x139c37c87470e02))) (q (q (w 0x1c0468b40ad8622 0x2b42f1c133026a 0x57c0b080071966 0xc445db80fb020a) (w 0x231409a813304ea 0xd3c56e40ad89ce 0x2e3611a820915bb 0x141c72a8023005a)) (q (w 0x139c46281310a0a 0x2de42468d2a9737 0x1d0465987110852 0x1be438080070e8e) (w 0x2e6c07d810502c2 0x4cc09a80ad07b6 0x139c462851d0262 0x19ba056c2750622)))))) (q (q (q (q (q (w 0x12361bb8bed0baa 0x175623587371cb1 0x8e416d886f0b02 0x33c45cb8023005a) (w 0x141c29c885f0912 0x2b4273850504ea 0x17562ea82389737 0x8c0168b8d1735)) (q (w 0x217c13a813119e2 0x139c28285070912 0x1e8c26a8658971b 0x1044306860f0f02) (w 0x12bc0398075130a 0x12245c6852102d6 0x139c28285070a72 0x2fea3d1c0ad04ea))) (q (q (w 0x32cc3828b8d8b02 0x41407f84e7000e 0x2aa5cdc311026a 0x6143e382770162) (w 0x67401c82910306 0x21d41df81a1175a 0xf9a058c0611032 0x8d41e386ab091a)) (q (w 0x12362f28d9517e6 0x2e6c24085510162 0x3ec056857d0a9a 0x1c659815f0262) (w 0x1c043a0871109ce 0x58407f86f90e8e 0x9d409a87a3020a 0x15cc43a4b9b8622)))) (q (q (q (w 0x269c24680b18162 0x57c09880fb0afa 0x1d0438880071966 0x58437c87470e02) (w 0x12042458311026a 0x139c5cd85031c8e 0x3fc08280ad04ea 0x14cc727448d8f46)) (q (w 0x2e6c67885029737 0x34aa5cdc13509ce 0x139c06483db16f2 0x1c14659848d1736) (w 0x9d418884e7000e 0x3fc08280fb015a 0x1e8c0b081350262 0x1c146ca8e508193))) (q (q (w 0x1f1a246c7431066 0x53c0aa8bad03fe 0x1544058c0b110ea 0x21ac437846b0902) (w 0x1c0f58e509737 0x2ede12d8cb30e7e 0x8d435585d90dc5 0x36545f983e117f7)) (q (w 0x1b741f24d178e82 0x175c0f5866f0502 0x345c11b823918c6 0x12bc3808aa10e82) (w 0x10ac16d888e9a2f 0x1484257816d1a2e 0x223e5db848d0f22 0x2fb41f385d31715))))) (q (q (q (q (w 0xb3c5f981410d56 0x1b742eb866e9717 0x2e2c1f488a518c6 0x5943808aa10e82) (w 0x2e6c452c88f00da 0x12345db80fb0afa 0xc4413a810501fe 0x139c0648521095e)) (q (w 0x2e2e3d180ad0a66 0x120424589a70161 0x21bc2be857f08d6 0x2b429084af01f6) (w 0x41407f80c9091a 0x2e2c28183110f46 0x2c613a886b09ce 0x2edc29084af1149))) (q (q (w 0x2c4273810501fe 0x9d43d180c9015a 0x365411b40ad8622 0x27fc05640b1846a) (w 0x122463440ad8f46 0x2bc4c880148193 0x1843ed8c75157a 0x60c0508d3e8f47)) (q (w 0x16343d1819d0342 0x1843ed84e30b0e 0x6cc0c680d08f47 0x31d455e88a5815e) (w 0x2fbc6b249918fb6 0x7ec0c280a104ee 0x2af6198819d0342 0x1f6c27187a31322)))) (q (q (q (w 0x74011816f037a 0x204442783bf1caa 0xc14098854d108a 0x26bc47447a380c2) (w 0x230c25882ab1717 0x1e8c351854f11fa 0x122442482751766 0x139c28e85050a0e)) (q (w 0x31a23d1c0ad118a 0x212469a4b9b8046 0x139c28285070912 0x2ede05687a30a72) (w 0x18418288111579 0xea41ec8aac957b 0x1f6c2718991157a 0x74011816f037a))) (q (q (w 0x21144088131176e 0x14142a6850704ea 0x2b43d1857d09ce 0x8c4c2499180c2) (w 0x2ede290816b095e 0x9d43d185391322 0x141428384891092 0x6c23d1c0ad09ce)) (q (w 0x16c13b8991830a 0xd0c4e48c75055a 0xd3c5c283d3164e 0x1841d888110262) (w 0x231429c8bb697df 0x139c28285070912 0x1e8c41e8bef18c7 0x2b413a88451092)))))))) (q (q (q (q (q (q (q (w 0x2fbe5af8aa08f47 0x117c63ac4830916 0x139c28e87870822 0x14dc51c8aa09a2f) (w 0x23f2695c55708ca 0x21242738d2b0fda 0x2fba3f6c4e70a3a 0x1fb422f8485091e)) (q (w 0x345c28184e70a3a 0x2aa3f6c7b109ce 0x6840ff81fb157a 0x15cc55ec3bf0662) (w 0x120424589a7109e 0x31a45f7c57d060a 0x345e07d88450a02 0x213a5c6c8491719))) (q (q (w 0x2e342408551157a 0x15f468b85030a9a 0x3ec42284e70fda 0x4d458483050262) (w 0x1e8c07f810504ea 0x15fc4c247ed815a 0x2e362578849157b 0x269c0ff8bad109d)) (q (w 0x2e342458bef18e6 0x139c29088c5108a 0x41407d82750a02 0x2e3605687ed0f46) (w 0x2eb627186f30b3d 0x1ad40b681bd0fb6 0x1ea438285570096 0x2124349876508d6)))) (q (q (q (w 0x20f429084af0afa 0x13325f7c5330a9a 0x18f405b801509b6 0x2ac32c87bf04ee) (w 0x6840c38183030a 0x2df40ff81fb033a 0x1214247884f077e 0x15345f784810aa2)) (q (w 0x21144088b8d0a06 0x3fc08280fb04ea 0x109c462857d0f46 0x2b427387ed0a42) (w 0x27fc3d140ad80c2 0x142c1cf40ad815a 0x21440ee832105fa 0x369c2ec898084eb))) (q (q (w 0x11a45d98bf30ec6 0x2a842d3866f04ea 0x1db42ab84650a6e 0x1af419042758e02) (w 0x1fb66cf81dd0f47 0x21745c6cd3308d5 0x9d42a78bef8fda 0x14142838489026a)) (q (w 0x139c28e8e1f0f62 0x21ba13ac8c50266 0x345e30686131872 0x141c46282751ca9) (w 0x182a13ac4e70a0a 0x277419082fd04fa 0x1b9a695c86f10a2 0xf847308d3f8bb2))))) (q (q (q (q (w 0x14144628d2b0a3a 0x34ae14f84e70a0e 0x27741a1866717c5 0xf844614d6590a2) (w 0x8e41048d2b1aca 0x8c0168b97046a 0x139c2838275081a 0x214213ac8c50262)) (q (w 0x41c082885d0bc6 0x2b4462837304ea 0x29aa13ac69302ba 0x178e1fd861d0586) (w 0x11941dc826b1542 0x218c37783d30aae 0x4cc09a8b090f62 0x1414244851d118a))) (q (q (w 0xe7a695c4e70a0e 0x2774190828505fa 0xf6c6958d9f03ba 0x4d409987010eda) (w 0x141c4628e55118a 0x2fba695c4e70a0a 0x34ac634854f0912 0x4cc28285070912)) (q (w 0x14744628b09026a 0x29ac3884bef89ce 0x16bc57d4d2b8c3a 0xee41fd82c31a56) (w 0x218c377857304d6 0x153c5c64d2b87a6 0xaac1e54b8d90ba 0x25b447e88c306ea)))) (q (q (q (w 0x209c6bccb8d1acb 0x176447e4e4787b6 0x34ac72380b10e22 0x2fbc07d810702c2) (w 0x1c043a387730e82 0x4d40998b090df2 0x586273851d118a 0xf4c37783b907f5)) (q (w 0x11a42ab4bef90c6 0x1db437f87af1a57 0xbf413e839f0ed6 0xf6c5f789dd0642) (w 0x17647074bef8586 0x2e343a788fd1c8f 0x2e3611a84e70a3a 0x23f45d884b111d1))) (q (q (w 0x396621488e89ca3 0xc8417e839b1ca1 0x2fbc2a78b8d13ba 0xb411a8239053e) (w 0x1cc28285070912 0x4d413a8161020a 0x2b427388c50a3a 0x9d642e8d7a82c3)) (q (w 0x183417f8e1f1c9d 0x2e366cf81dd13ba 0x141428384890a72 0x2eda13ac27509ce) (w 0x2fbe42f885d19e2 0x19ba6f3c51b1bcd 0x2e6c309861105fe 0x379c70fc16b18c6)))))) (q (q (q (q (q (w 0x14e442f827517de 0x139c28285070912 0x34d642e8d3484eb 0x14e43f688511096) (w 0x139c28285070912 0x9d6056816104ea 0x2fbc70f885f19e1 0x141c244853910be)) (q (w 0x1f72425c4e70a0a 0x34d40b580751712 0x14e42be88630dde 0x141428384890a9a) (w 0x122429c8b8d09ce 0x212c27385050a0e 0x1f742e889de971b 0x12bc03380751c5a))) (q (q (w 0x34d4290816b084e 0x9d45c687ed10ba 0x1024244884b0b5e 0x139c28285070a72) (w 0x9d60b08693015a 0x3fc2f2c2db0bc9 0x20ca3f6c10710ba 0x15fc42e846b05b6)) (q (w 0x2ee42d388709067 0x1fb429084af1066 0x1fb608380ff09ce 0xdf2419c7010ec5) (w 0x15fc727437d8772 0x21c642e8b091097 0x15fc2358ad317d5 0x209c4388521095e)))) (q (q (q (w 0x1fb4428837d10c6 0x3fc07d84e70b5e 0x17923f6c10710ba 0x288421745e590ba) (w 0x12343c8888f00da 0x179429084af0fda 0x1796273810701fe 0x1604351844b08d5)) (q (w 0x179442848718afe 0x9d4056810702c2 0x138c00780aa8bcb 0xa6431886ad09ae) (w 0xee4369859f0342 0x184377857304d6 0x223c4388862911f 0x1fb442c848d0bca))) (q (q (w 0x3ec08380ff10ba 0x15f405684e704ea 0xb6c428427582c2 0xf6c2c085d4891b) (w 0x2e5c29c885d091a 0x8e4282848902c2 0x139c0828507005a 0x123613a8073015a)) (q (w 0x383a2eac86f1b59 0x1d4425a87470bb6 0x8d411c829f11d2 0xf4c23c88aa8bcb) (w 0x17542f2860f0bb6 0x19ac17e83e304fa 0x12344ee832105f6 0x8d411c8209053e))))) (q (q (q (q (w 0x122401681310a36 0x1414283853902d6 0x40828073172e 0x586273816104ea) (w 0x11ac6d1874f1c8d 0x78c1904275846a 0x14dc0bf448d872a 0x1c040a086e50dce)) (q (w 0x10342468b0902ff 0x4d40998489020e 0xc841ef89508bab 0x5bc72a802d13ba) (w 0x212441e85d51736 0x41c28285070912 0x4cc273851d1076 0x58405688c5026a))) (q (q (w 0x9ac1dc85e28fdb 0x153c550884f0dde 0x4cc28e850508ca 0x23143f683d3026a) (w 0x20ec0838507081a 0x178e05684e702c2 0x21242f18aeb08d5 0x1ec428e85050912)) (q (w 0x41c283840d1612 0x2b446284e71076 0x26ec1a645e382c2 0x1b4c1fd86711262) (w 0x39424efc0610dde 0x288647e88c30556 0x213c575c54f0736 0xbec17e838d13be)))) (q (q (q (w 0x395401689dd0642 0x4c43f683d30bc6 0x153440888c50a3a 0x41c28285070912) (w 0x58405684e71076 0x5a40258d628bc7 0x1c34584852102d6 0x21242068e4f0fdb)) (q (w 0x139c28285070912 0x41c41e85e30a72 0x2e360b080ad1076 0xb419083970aad) (w 0x11ac3b28b090f52 0x20f45c68c630b02 0x141428384891092 0x41c2f1853909ce))) (q (q (w 0x2e3605681611076 0xbfc2d38c971af5 0x5ac0258705085e 0x1e5c584878d0a42) (w 0x1414244858108d6 0x41c283840d0a72 0x20ec4248beb89ce 0x2fbe2f18161015a)) (q (w 0x1a3c3df805b0699 0x19ac69c88470306 0x7401689dd05f6 0x4d4098874f1612) (w 0xf4c0da81b91c9e 0x2fbc63181310a36 0x178c2be8539171a 0x141428384891092))))))) (q (q (q (q (q (q (w 0x139c0b0883b020e 0xaac4fb40ad815a 0x201411289ea8bc7 0x49c2d285a70fa6) (w 0x36c0728e030cde 0xf1431e890f060a 0x1fe440686e51b4e 0x27ae2d7851d00a2)) (q (w 0x20c5738c230f8d 0xefc01781730342 0x20224fbc875023a 0x169c217878f17e6) (w 0x2ecc48780e50cde 0x2b9e232851d00a2 0x27ac57389f710a1 0x2b427385370a9e))) (q (q (w 0x12242a688c50262 0x20224f5c40d0b5e 0x1ebc3b28bf30852 0x147424485570f52) (w 0x141c20688c50a0a 0x381a4fbcbb309ce 0x1a8c5108ae78732 0x14743fd8bb313ee)) (q (w 0x139c28285070912 0x2a0c68287d093ef 0xd4c18283470d1e 0x202616d8808971b) (w 0x2e325f7c353156d 0x371c1e2890f01b6 0x2b46ba84b10852 0x147402884890262)))) (q (q (q (w 0x2e3620688c509ce 0x1e340728bc9085d 0x12c423587970e0a 0x2f2602888fd0d46) (w 0x21446ba84291011 0x27ac4fb8bc9171a 0x14742828489015a 0x139c283840d118a)) (q (w 0x20341a7875e9013 0x1f324f5c5af0ff2 0x5e44fbc1110106 0xd943af8de302ea) (w 0x16bc4628131171b 0x12c431f8a0a9847 0x139c28e88c50cbe 0x138c3ee82dd081a))) (q (q (w 0x218c37785a3099e 0x27ae05689eb1846 0xd9408e83b1160d 0x27ac2a78bc89417) (w 0x153428e88c51012 0x141c20685050912 0x1c3ab480989ce 0x184c308866f01ca)) (q (w 0x144283840d1012 0x1d5e46284e70a3a 0x369c21785d30cdd 0x155c404c4650a6e) (w 0x1e043c487ab13d7 0x31a420880e50efe 0x139c28e80510912 0x1eae7348789918a))))) (q (q (q (q (w 0x1d3c11985d90425 0x12c4360846b0506 0x1a8c12b82cf0732 0x1eac2a78a2111fa) (w 0x147402884891766 0x141428388c509ce 0x26ec2f947ab89ce 0x28e437088050c7a)) (q (w 0x1abc36b863304ee 0x1bbc33886790d42 0x147421383b31206 0x240e03087f509ce) (w 0x8c0168e411c09 0x153c47e84b1130a 0x1534481880d1377 0x139c28e80510912))) (q (q (w 0x1fec40187f9118a 0x139c28285070f56 0x4741a989448f57 0x1a3c69f886c9207) (w 0xc141a18349078a 0x4c4428820906a6 0x3962583c4e70a3a 0x1d543a982131012)) (q (w 0x2fcc3c787510e8e 0xa7c5838bb3059e 0x8c0168239046a 0x14424487890006) (w 0x26ec46284e70a3a 0x139c28e80510912 0xe447324789918a 0x14143c485069377)))) (q (q (q (w 0x2b43ab87ab09ce 0x1d0c2eb80b08f13 0x39429b87870cde 0x122463489850822) (w 0xb7426a45d780a2 0x1d943cf823904ea 0xb411a85d91b4e 0x231402884890bae)) (q (w 0x9d6273851d0852 0x14dc33785d31b4d 0x8c5cd898501ca 0x144244842904ea) (w 0x9d646284e70a3a 0x1e1c3a287430e21 0x196229bc4110efe 0x355c25882d30c5e))) (q (q (w 0x1d343ce878f085e 0xb411c8e0f0e8e 0x14de02884890a6e 0x14dc033835902f1) (w 0x139c28e813104ea 0x1bbc1ff4275918a 0x390421745378766 0x1e5c4c2878d005a)) (q (w 0x147402888fd0962 0x153c24488c509ce 0x34cc4c245d784ea 0x9d42a785d70046) (w 0x122405687ab0f12 0x139c28e85050a0e 0xb6c58f42758eae 0x9d65d882748baf)))))) (q (q (q (q (q (w 0x23a20bfc70502fd 0x1d52388c429041a 0x8341e547459a3e 0x217448188b68eaf) (w 0x2aec49b4789900e 0x184559479d88e6 0x1eae11285ee8f3f 0x268636989a107f1)) (q (w 0x19c43508be3068d 0xf440e782769567 0x1841a38349079a 0xa458382349793) (w 0x1446f588c5003e 0x1fec46284e70a3a 0x2f3a583c0ad04ea 0xa411c4bcf803e))) (q (q (w 0xd4c4064c23803e 0x2fcc3818136992f 0x37ac02880dd1846 0x2b45838bb11766) (w 0x139c28e805104ea 0x18443374b07918a 0x27fc13a4cf18c26 0x347e1888b070622)) (q (w 0x12a625484b10cb1 0xc82163c2c70ea9 0x2542699c1d7072a 0xc7c190823907ba) (w 0x389269fc023005a 0x34fc0bf4d578212 0x5fe2838d330912 0x34fe0eb827d0641)))) (q (q (q (w 0x1b9425886a908d5 0x9fc11c4d638dce 0x1474028890e9af7 0x172a6d1c8c509ce) (w 0x378e20485ab0bee 0x10a431f8da71309 0x379c6f1886c9bcf 0x12c46ba4de390d6)) (q (w 0x381e37286e70d52 0x50470fc7850821 0x75c6f18e2d9c0e 0xbfc18f81d503ba) (w 0x2ec435a851d1b46 0x139c28285070912 0x1d2451c8e0e9bc7 0xbf413e829f0eaa))) (q (q (w 0xc8411c82350cce 0x39060ed8023063e 0x147402885071bc6 0x378e5d888c509ce) (w 0x139c28e80511c49 0x378a712c109118a 0x1440568b071aae 0x378e46284e70a3a)) (q (w 0xd64507880f1845 0x378c13a86ef0ff2 0x277a407c0ad1a3e 0x2f8c4ef4a0f975e) (w 0x1bbc369867d0d42 0x2b42b983b90fea 0xfe24efc8c50262 0xe341ac8baf87a6))))) (q (q (q (q (w 0x1bbc6d182ff063a 0x14740288bb11c82 0x2f8e2738507118a 0x2f8a720c6450dcd) (w 0x378c05689df1c4a 0xd640ba480f901e 0x1fe458380fb13bf 0x4c468f80ad04ea)) (q (w 0x38b443a4275918a 0x141428384890a3a 0x2882583cbb109ce 0x2c1c510c54f0726) (w 0x75c6d182ff063a 0x122428e81db03ba 0x2c1e27385050a0e 0xbf40bf8aeb10e9))) (q (q (w 0x2c1c18f832105fe 0x231428e80511762 0x139c28285070912 0x8dc033817882ff) (w 0xfd41a182c30412 0x2884406835907a6 0x4c417f831d071a 0x141c244851d118a)) (q (w 0x28860bf84e70a0a 0x2bae30788fd116d 0x383c2ec88fd073d 0x1d5437f87490ed6) (w 0x8e417e829f1a7e 0x8c18f8321046a 0x231428e805103b6 0x28822ecc4e70a0e)))) (q (q (q (w 0x368c17f831f03ae 0x2bac0bf83db0bb2 0x139c28e80511aae 0x2bc032417f918a) (w 0x203c0bf82748bb3 0x12c43c9417f815a 0x199c4a886e11b52 0x1d2470742759762)) (q (w 0x203e11a87550e22 0x288635583750dc9 0x155c3d687830821 0x10a42d447838912) (w 0x19bc20889850efe 0x16a624487830d76 0x1d52231c4631a55 0x1e5a3c1c2d30592))) (q (q (w 0xb1a3d6c5510a9e 0x1c2411a42c785a2 0x1bec3aa82c7053e 0xb4622f8df2858f) (w 0xb1e58782c70465 0x32628280c90a0d 0x1ec422f82d11159 0xd9419947098e0a)) (q (w 0x2bae1c68248915b 0x682583c04b1c99 0x11c11a4be38152 0x2c1e5838521009e) (w 0xf941f382d9037d 0x347e0eb83190282 0x8aa695c88f1005 0x175c28285070a72))))))))) (q (q (q (q (q (q (q (q (w 0x198269fc2db0cae 0x368e4c284830916 0x34821a0c3411ae9 0x37ce2e68de38072) (w 0xd0632b85330681 0x122c3e4839507c9 0x195c67c86610dbe 0x347c5834e2585b6)) (q (w 0x11ac3c987370386 0x140c2bf8e250906 0x175c32b8d3f0682 0x5fc05684e705b6) (w 0x7440e783448e6f 0x183c3b88ba49a3f 0x1ea4309826104be 0x19623b8c5571aea))) (q (q (w 0x1ea6306860f1a12 0x141428384890ee1 0x1cdc2bf858109ce 0x160455e4ba582fe) (w 0x328c5a44abd8212 0x21bc2be8abd0902 0x300c03d84029947 0x136c05a8c31099a)) (q (w 0x2d2432c87df0c7a 0x123c24282c305ba 0x140c3b883410902 0xa540c381831946) (w 0x20644378573028a 0x15fc2be84e70ff6 0x1ee03080fb0b02 0x1dc62b986ef0f51)))) (q (q (q (w 0xb0c377835912c9 0x120c24586610f53 0x1ea41a04965957a 0x1dc469589650a06) (w 0x139c5d280fb00f6 0x5fc39b857d015a 0x173414683f480f7 0x141c18e8409071a)) (q (w 0x21c56682368ee3 0x1dc407d817100ce 0xbec18687cd03fa 0x16ac34787d9068e) (w 0x82402d82b7044e 0xd641e983430372 0x21d440688a9028a 0x2b4273873700f6))) (q (q (w 0x1ee030817f0afa 0x103440f82ff0e09 0x1414283883f063e 0x12bc713408783ba) (w 0x21c20682ff03fb 0x7742738507063e 0xb1e17e82c6810f 0x2e6429d866f0c46)) (q (w 0x12bc550846b0b4e 0x2e1c205890f0a42 0x21c0e181010212 0x1cde27381dd160e) (w 0x140c5d185330aad 0x21c0e187b10e6e 0x139c03d81dd160e 0x33e203dc17f015a))))) (q (q (q (q (w 0x76c4c284ab096a 0x1ad41cb832116c6 0x1dc617f8c688e6f 0x1e541068a570bc1) (w 0x19bc2c0879711d2 0x75c1c986bb0b52 0x1dc4678831f063a 0x141c29c85050aa2)) (q (w 0x1ad45b1477189ce 0x207e2c089848f53 0x1ea658383130f52 0x178420887850f35) (w 0x19bc29084b5009e 0xc7435d85a9130a 0x15443b887a919e2 0x139c28385390a0a))) (q (q (w 0x24241ac8b168b53 0x1dc6307880710de 0xa7c3b8880f0bc9 0xbf41c6839b0586) (w 0xc8411a82390cd6 0x40ed8023063e 0x14e42a887370b52 0x16a627385050a0e)) (q (w 0x1404363848b18d1 0xc5c58383150cce 0x1796080810909ce 0x2c1c37d81fd0f59) (w 0x2d8c080810909ce 0xc5c18a85e50a06 0x7f62d484e70d6a 0x7f467881c310e1)))) (q (q (q (w 0x25b218bc5a909ce 0x140418b8b070632 0x5fc03d85a909ce 0x4dc2904317815a) (w 0x1c8c363c4af0bcb 0x139c0e1800708d6 0x2922003c1010212 0x19bc3ca820f0856)) (q (w 0x139c67887ad0d46 0x14cc2a880070b02 0x7f467883170a06 0x1ec0bf80ad0b52) (w 0x18b416341c389ce 0x2a842d38b990cde 0x243c232853b0a42 0x21c0848101000e))) (q (q (w 0x7744138b87160e 0x5fc05684e70386 0x2fec707407b80f6 0x1c7c2f287930e9a) (w 0x8c3b18da90ece 0x1dfc2088003005a 0x122429c87930eca 0x21e27385050a0e)) (q (w 0xb4011874b1c1d 0x39409b890f0e46 0x12bc25a85210bb6 0x139c283866b010e) (w 0x387c3a08c88810f 0x21c0028001160e 0x139c28285070912 0x21e03d817f015a)))))) (q (q (q (q (q (w 0x21c03d80ad0f11 0x70e0a08bec810f 0x14e40438cf11c25 0x1414283848902fe) (w 0x1e143a0408789ce 0xb1e6118da283fb 0xb6c16383410a05 0x26240ea8b06858f)) (q (w 0x33c41a980e11066 0xc5e07d8261100e 0x5d22d4c6790b8d 0x175c16345e5828a) (w 0xb1e2c0857f09ce 0x2144391c14513bd 0x1dc607d87378ff2 0x2de43fd83530bc9))) (q (q (w 0xb1e16380fb0ee2 0x218c4068c970bc9 0x2b407d82c70ee3 0x21e043807b02fe) (w 0x9da163c6330401 0x1844ad427780c2 0x1ea603088ea8f13 0x1f62407c0611305)) (q (w 0x1844cc47d980c2 0xeb603083ac91d7 0x25fa1d4c0610751 0x1844e8495b80c2) (w 0xe9603083a492cb 0x26ca4bfc06113f1 0x18449e498380c2 0x26660308ad8927b)))) (q (q (q (w 0x2bfa007c061001d 0x18449849b380c2 0x27460308b149263 0x6200ac0610029) (w 0x1845aa401980c2 0x29260308c1e93f3 0x27c255ec06117e1 0x18448949f180c2)) (q (w 0x2b660308d429227 0x36ba57fc06117f9 0x18414a4b1580c2 0x1860308dbe852b) (w 0x2c5e11486b5010d 0x243a597c281165d 0xc5c42e490f81ba 0x13c02380b0862f))) (q (q (w 0x1d9439f84af0a42 0x42c18b87150e32 0x3812027c0050002 0x2c64878521095e) (w 0x1d343b387030d8d 0x7c0148e0f0e8e 0x2c602780b10006 0x1b1e0a2868f11d5)) (q (w 0x36525aac13d0f99 0x1c645838c590e7e 0x1ec273810b1b06 0x204a38cc22902c2) (w 0x2fa4409c7fb028a 0x8a403d81610e6e 0x31ec11a473781f6 0x7544e9806707b2))))) (q (q (q (q (w 0x4744c4832d02e2 0xc141a98ded10a6 0x214443581610ff6 0xfd25d2c22900f6) (w 0x3c3fe4be98586 0x2fee0aa834297e3 0x75411987d30412 0x2e1459a82c3022a)) (q (w 0xec41e98b271916 0xd3c6b58803060a 0xfd414586ec970b 0x16c1d282770ffa) (w 0x73c15b81850306 0xf4c1a181b50372 0x2e143fc8359028a 0x1ec0b088e10a9a))) (q (q (w 0x5fc5d287370afa 0xb6c33046ed8452 0x24244d781408e6f 0x384290866f0ba6) (w 0x1e4c02787191bd6 0x1a8c22580b10b02 0x584273807b0afe 0x13e11486ed02fe)) (q (w 0x1bb402782db1845 0x24241ee8c22809f 0x13c307831716c6 0x2c5c03d816109ce) (w 0x141a027c6ed0452 0x139c376804f1cd2 0x5fc29c8507103e 0x139c02785050aa2)))) (q (q (q (w 0xd4c620404f8452 0x21746788b6305f6 0x584273804f100e 0x21c1148b1700f6) (w 0x11c290404f8452 0xc0c5964087846e 0x142c1ce40b1934e 0x1c445ca8232862f)) (q (w 0x12bc70288e90ddb 0x18b45838deb0a42 0x1b0c36486a70b6e 0x58403d817f19a2) (w 0x140c20688270452 0x360a364c04f09ce 0x16c4583866f01c2 0x1c6629d872d0b6e))) (q (q (w 0x16c408580e10cdd 0x1a8c43889a70e3a 0x5fc2738503081a 0x13c114816100f6) (w 0xa94484481f91c2 0x1a8c5ba8233054e 0x19bc2d38e04962f 0x1406e80e10a42)) (q (w 0x169c7074b858d46 0x400f80291c92 0x1c745c2801f8216 0x139c2c088710e9e) (w 0x13c2a8817f0a66 0x207c114816100f6 0xc0437687588e3b 0x16ec35b862d0cde))))))) (q (q (q (q (q (q (w 0x1adc59646ed8b4e 0x2da637f8b688d6f 0x148436085b70dd9 0x19bc18080e5062e) (w 0xb7411943178b4e 0x2c5c707821300ee 0x1484072866f0b6a 0x1a8c00283171c0a)) (q (w 0xddc18140778f26 0x16d42db866f0d82 0x1dbc03b8705160e 0x1a8c438874f0e1a) (w 0x1c74283840d0b02 0x139c40f85330aa2 0x8a40b0807b02fe 0x7545c34077809e))) (q (q (w 0xd6408e83b10666 0x1dc403885d10de 0x13c114807b02c2 0x12bc105808680ef) (w 0x1c6c3b286ff17e6 0x21e0858d830e2a 0x3843518b2d134d 0x10341cc8719010e)) (q (w 0x23842818b930d92 0x1ec0bf816109ce 0x21e114804f104e 0x169c3768bc50b71) (w 0x1c5c3a4801e8217 0x1e4c3768e04803f 0x33ec360420b800a 0x82c29080e50d6e)))) (q (q (q (w 0x285a105c6a3162e 0x1b8c18080e514ae 0x7642da81410cde 0x1e4c35184e70416) (w 0x14cc02788270b02 0x82e002822902fe 0x384290810b1c09 0x14105850701ba)) (q (w 0x209c2c0879309ce 0x5fc0438533009e 0x1d4a085c22900ee 0x16dc33786c10722) (w 0x103437d8b070b6a 0x1e5c085801f0a0e 0x21c29985810d46 0x58403d817f09ce))) (q (q (w 0x8a403b804f104e 0x7541c68a8880ef 0x21745c38b6306a6 0x1ec0b08077100e) (w 0x1de35a804f0452 0x83438881d90575 0x19bc36c86ab1496 0x12bc2bf8e050b4e)) (q (w 0x141407080dd0a42 0x8a40bf84e7000a 0x37ea002c04f0816 0x21e5bc880d028a) (w 0x21e04387230ff1 0x206443683530d8d 0x392c04388510ff6 0x15fc2c087970df6))))) (q (q (q (q (w 0x5fc206840b000a 0x13c114816100f6 0x139c28280fb00ee 0x2e32002c4e70a06) (w 0xd3c3af880d028a 0x21c66d8862810f 0x21c4098850810f 0x15f403d81610b5e)) (q (w 0x1dc027822902fe 0x2bea002c0050a9a 0x380c3fc40878772 0x141407d87710b5e) (w 0x1ec03b804f09ce 0x1dc2085c22902c2 0x139c28280fb1206 0x8a40b0807b00ee))) (q (q (w 0x36c00f420b8216 0x5cc041808f0ffa 0x1e5c085820b028a 0x3ec205857f0b02) (w 0x5fc27385050a06 0x8a4027816100f6 0xc1443f8d84803f 0x123c39b410b86a6)) (q (w 0x14cc2c08d75106e 0x1dc027817f003e 0x1f32002c229000a 0x2b64007801f8032) (w 0x1f42105c4dd09ae 0xc0e0078019002a 0x16bc28280fb0215 0x175c437410b900e)))) (q (q (q (w 0x22dc085854d19b6 0x13c03b800510ba 0x5840bf807b0afa 0x1fda002c4e70452) (w 0x11aa027c005015a 0x140c07f840b15a6 0x1de2738c370a0a 0x6403dc01517e1)) (q (w 0x7440e6832e8217 0x5fe48983f482c3 0x643df43178f52 0x1abc5904533801e) (w 0x28d448989311a5e 0x14de1d9853705c6 0xfe4363c3cd1225 0x244c1fe46c987fe))) (q (q (w 0x1b241d3c3a71332 0x1fe403b885a87fb 0x216c07f8ad28ddb 0x13a386c4e70ff2) (w 0x1fe238ac35306a2 0x115a38bc80d137e 0x17e46754719812a 0x3c00a801e8e37)) (q (w 0xe3c1ca8758803f 0x1c8e0a787c08e3b 0x1d4e42c81071005 0x1b5404f80a10c71) (w 0xb0c59b475f8342 0x232c6e885f1099e 0x28723b7c21b0bfe 0x23c3df477186ba)))))) (q (q (q (q (q (w 0x204e2cd817315b2 0x33a40fc61f0b7d 0x6840d183ad05ca 0x33a41bc09d0336) (w 0x1a40b640cf8166 0x5260a489289197 0x9da494c63d1919 0x67404f89bf830a)) (q (w 0x1f3250bc3ad0342 0x2a2642788750fc2 0x16dc141873903d1 0x199c01686c10dea) (w 0x4cc729831d0642 0x2c1e0028107026a 0x9da58bc1f51bd1 0x34e2590c3d907ae))) (q (q (w 0xd5c1fe4b2d8b4e 0x5fe0c2817e966f 0xccc33e81f50ebd 0x21423afc3bf065a) (w 0xa525b1c71506ae 0x7b46f44b85830e 0x85c05b8064971b 0x2e966eb86d4842f)) (q (w 0x14745e2c0511aad 0x2ff60c1829497e3 0x307e08a81270fa5 0x32238cc4e30e31) (w 0x16dc0644c31805a 0x199c17f802d0d82 0x139c18e83210a0e 0xe540f1831a986f)))) (q (q (q (w 0x31661868d109883 0x30dc084815d121d 0x14ca61bc051072e 0xe546e14533802a) (w 0x2cc0684c7b805a 0x328e1828d109913 0x2a661d68a9904ed 0x3444668c6811345)) (q (w 0x319c5784ceb8bfe 0x3ec578c17518a6 0x319e002883b009e 0xccc0d081fb0155) (w 0x137408e83b11416 0x14142a68dab118e 0x282e0278c5309ce 0x15f4462813118a1))) (q (q (w 0x13c6338c531416 0x20f439280051076 0x21d2505c005009e 0x2143e34c51928a) (w 0x2ac33e891698a7 0x684196875f03da 0x294a3afc8c10666 0x2a044f6838d0a02)) (q (w 0x3ec69288030c3e 0x1f442ff89a2922f 0x319e10d8d3094a7 0x1f1a678cb0910e1) (w 0x29640a789d31182 0x1c1443680451946 0x3fc082830515a6 0x139c4ff87fb10e2))))) (q (q (q (q (w 0x1a8c48b49ff9416 0x6144898b26922f 0xccc0ce81cd0762 0x14142a68a0b0762) (w 0x319c3e84d0989ce 0x2c9c3e082c31136 0x2c5c18287e107a6 0x282c1d88115024e)) (q (w 0x226a695c6a30896 0x34ac684489b8586 0x34264ff84e70a0a 0xad218bc185062d) (w 0x60c13b87c702aa 0x23040ce81ed030a 0x230640c83331222 0x36b4436830115a5))) (q (q (w 0xa7452c86b70c5a 0x23041c689d30d82 0x139c692886b081a 0xc06182854d0d46) (w 0x9dc316c1ed1c75 0xd0c1ec83d713a6 0x1f1c10c81550692 0xc141808115024e)) (q (w 0x21c468488190ff6 0x139c4ff85070a0a 0xc06351844b1416 0x86c4d186810689) (w 0x672460c3d30d1e 0x17fc46049ff862e 0x1c346788521084e 0x21c450584e7020a)))) (q (q (q (w 0x230618087f910a2 0x34261fa82e913fd 0x21646f385f910b5 0x1ff430f801d1ba2) (w 0x366c098814f0a42 0xe9436082e3042a 0x1f8440a86a3071a 0xdc07587fc9a57)) (q (w 0xba418b819f036a 0xf4c69583f51a12 0x141c282854d0fc2 0xc0440a88511182) (w 0x112c2be8a0b09ce 0xc065058b630d46 0xfd425082ef0155 0xc5c3d489ff0332))) (q (q (w 0xccc0e681ed03e6 0x1d7a3f0c0fb0762 0x1f8443a83bf0ae6 0x1bbc29b475f81f6) (w 0x2f240a78a888a6f 0x7b40f98a9f060a 0x1f861998911039a 0x2b740a78aed1511)) (q (w 0xecc5238215060a 0x230600287e18fc2 0x2c9c47082c30681 0x7345d0883893ff) (w 0x35240758a88953f 0x291c489821515ba 0x2a7c29b89ff0746 0xc043af88c1000a)))))))) (q (q (q (q (q (w 0xefc69143a39416 0x230610c8bfa8ebf 0x1f1c07580ed0369 0x2bf40f68b211182) (w 0xefc18288191bd2 0x282c1d188750ebe 0xff21d1c3010afa 0x21441fec8630dde)) (q (w 0xc0450583a3102a 0x3592180ca0b16c6 0x41437d87750f5a 0x14406e8363122e) (w 0x1a8c37084b1118a 0x1f821d1c4e70a3a 0xe8c07d800506c6 0x1e6a1d1ca0b0602))) (q (q (w 0xdec35b866f0ba6 0x1a8c3708a211cca 0x1b8425885e28d6f 0x1e4c35b84e70a3a) (w 0x141c28e86e10962 0x230c47085510a9e 0x11ca2f1c4e70d46 0x4c46fd8d9b0412)) (q (w 0xd8c54f8537118a 0xc041d185e31416 0xe8e3778b3686c7 0x37fc10a89d31221) (w 0x23141e281310686 0x14de07d8c511186 0x854076838b04ed 0x18446083430f8e)))) (q (q (q (w 0x37a457e81ed1642 0x1863af83051032 0x1823f0cb21128d 0x21d44628131077e) (w 0xd8c5b185370bc6 0x35e2030c3011416 0x112c37d851d0eea 0x1a8c46281351612)) (q (w 0xe8c431436389ce 0x205407f810506c6 0xff21b1c7f910a2 0x21445b183630bc6) (w 0x282c1808061102a 0x282c08e8a1c80c3 0xc0600280610e4a 0x287209ec13d17f9))) (q (q (w 0x18450580050e4a 0x364c36383fe86c7 0x5e21d3c6ef074e 0x43c3fe80810286) (w 0x282c18083630236 0x18603080050e4a 0x4740028af1009d 0x15cc09e4081809e)) (q (w 0x33640b9808f0f7e 0x1449d80808603 0xc145764081809e 0x140420687ec86c7) (w 0x1c121fec00509ce 0x2eda29bc0ff020a 0x15fc47083fd87fa 0x1a8c22584e710e2))))) (q (q (q (w 0x26145c980b08bc7 0x178c07f81050a02 0x139c43885810afe 0x2c635180610896) (w 0x16c433780e10ec5 0x14044c28b93134e 0x3863c986a30056 0x294a363c3630fa5)) (q (w 0x2b4c1b18725880e 0x139c36380ff020a 0x2c43634763884e 0x21c404087630a0e) (w 0x5540a784e70a42 0xa461a47758e2a 0x20142d385bd0b72 0x2afc1d440299006))) (q (q (w 0x1d8c4168183033a 0xa429b80450856 0x139c07085030a9a 0x16042bf857d000a) (w 0x21c43a186a30896 0x1c546518d2500c2 0x244448f47638102 0x2afc06d83a90d8e)) (q (w 0x2014206842b0e0a 0x349418287f51006 0x1d8c28380b11946 0x1484438857d0102) (w 0x2c638a877509ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66526292647977),(3,17614197995917986568899581444951810054),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,1135026966690889852),(20,5923033125598738873224686282670101),(23,990895282383405189),(39,756688308402839637),(47,101166278189191),(48,4464589495232673349684),(49,131404995559591),(59,2150190464163941404825787998781465),(61,8043708269822869651508),(64,6678478025946548576308),(67,9445872501804106260628),(73,91816603738182),(76,574467049676703749769207529604),(86,756671263690891289),(88,246389691984785503873254136903621503516694),(93,113812205592726),(100,30226281806164425760096260),(103,792729751416569992),(111,14899929301),(112,170158797557040720788189468448324252499989),(133,981897982156111924),(134,3099287203109908037636),(158,8191345249715773145235),(160,1819512527936544812),(164,855785095612801159),(176,101167217795220),(191,58337681405931763667320987),(196,1126021967399051411),(225,14905464665794807291948),(226,16913375373),(227,136901949825159),(228,1121518367436087446),(229,1071984270167023791),(243,10773132750418941878276),(244,10773348923201055662084),(245,10773348927599370608644),(254,2662693),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(261,138553096544380),(264,1324083581899038726),(265,1324114368627269638),(267,7305698876042572267655),(275,1035923583082487942),(277,4575269962973801201733),(285,563006585048571945),(287,262470492037476331143924383783),(289,99517145055293),(290,1004423676002009236),(291,120958896783493),(292,90713736257556),(305,1806001728584532012),(309,16980476097),(312,60480052314174),(313,76171587928187214358814888),(314,28413077517189661157908498),(315,102266259734690),(330,8191345249715840270484),(346,1107986675551035542),(349,262473817321413092963657302052),(355,76473302878739515617616004),(360,191323345494095),(362,292766964148019217),(378,162179173105668),(379,105564995911824),(380,8523422683936004055175),(384,626464761460226707046903480360),(385,1035947774888738918),(395,58337607600934473249865883),(404,283753167957860360),(414,1153060607123661005),(416,558504634286317616),(417,104465954029718),(421,101167217877125),(433,828761848581095557),(435,815244451555491988),(436,140754199945385),(446,139103523315860),(447,125908847075461),(451,1108009767241474203),(452,68727664451629),(464,37480611392548597437677612),(465,139101174309026),(466,106115557081250),(467,9334921797191528104089),(468,103915996954786),(470,139100905914530),(481,67627347927078),(502,140754200355009),(510,2507253257489537855686002403121096049032098038019032006676),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(523,1044949476517675141),(530,8560316187478465282246),(545,1035945575865442438),(547,463926292795531271),(549,563017029469773901),(561,191323345608797),(565,1837526928123871308),(567,923326993851793540),(569,6912983078),(570,932334193106534532),(572,1040435979473961110),(573,986377388634980484),(574,4058747620857078947877),(575,119860593524899),(582,454899300049461268),(584,136903627784342),(596,7248404551),(601,4058707082415199346758),(603,968383332164452484),(604,125908847075538),(638,981902380739747986),(645,55531914371117),(658,262474420123940274566078980100),(660,122060220711062),(663,14430101654),(665,981897982156013608),(667,1842018978516606982),(668,52232909922324),(672,9076816019291618558130),(684,37480611536681379847323724),(691,1139547059999326328),(724,1130533264413204676),(726,15436906723),(729,35738289143849),(736,633901773896644844117984641221),(738,1153060608197435573),(746,1182076985218674515633792512832346927977930775),(747,7181180969),(748,7305658333200229924999),(753,170161290184076131476079094883135583862804),(754,12349284500),(756,1139547611432755384),(760,1071984270166769830),(773,37480611406061045989883948),(778,828755250437603461),(779,56631426015279),(780,1107989972004528167),(781,43984559145005),(790,9113538350309682028713),(791,13429788191944442740780),(796,130307430383788),(797,138554371571884),(806,16040902862),(807,16040706222),(810,101552757571491346751102985),(811,6375989296),(844,140754200363177),(857,138555311210682),(859,8194402993298284421019116620996667),(860,4612240016713468903485),(866,68726725247036),(868,9445602263833815359650),(872,609120302651991739086420516884),(886,313089688280357280565598931105094014976052),(890,213856219611140),(891,70126147164337932551733268),(892,216055242866692),(893,218254266122244),(894,140754200363201),(895,1751958533056086060),(896,222652312633348),(897,3318039),(898,224851335888900),(899,7748447747163028619411),(900,307039356024580505036335923204),(901,3318025),(902,8296075034718874563037500253839364),(903,3318029),(904,17614360255194815450199064448174727207),(905,3318031),(906,833265444986740821),(907,76168968148202393189228568),(908,1044943978355826833),(909,1040457421158686884),(910,14905446628856040955950),(912,2875671),(913,1026903737162039396),(914,7305671841799350550630),(915,3350807),(916,3186971),(918,68726725271643),(922,3318049),(923,59378997141545),(925,3219749),(926,3252517),(927,3285285),(929,3350821),(930,32040297616812779986280454),(932,3252519),(933,3285287),(935,3350823),(936,1769972931565568044),(937,8412526029114077519893),(938,1783483730447679532),(939,96113402976907218217410599),(940,1819512527466643500),(941,1842030525603495980),(943,139100369002644),(944,1769946542883889170),(946,1751958535203831884),(947,1769972933713313868),(948,1806001730732277836),(951,69822771876204717198606469),(952,11342651540),(957,3350847),(958,115458788458643),(960,3252549),(961,1783483730447704105),(962,3318085),(964,140751448629445),(966,3252551),(967,3318087),(969,1824016129241759820),(970,218259904036963),(971,1783483732595425356),(972,224307217989731),(973,222108194734179),(974,101165136928862),(975,76473819184912146277613718),(977,4612176961917619044372),(978,3318097),(980,106115691282594),(981,9076843046387410583687),(982,14610384314611744284750),(983,3318109),(985,3468379728164451172372),(987,3318111),(988,137451705696443),(990,80273342496875),(991,756685010740740136),(992,1026900988382969956),(993,954843394345042004),(995,864771401797632064),(996,37480722248671019093557292),(998,1134987379439861884),(999,963850593599782998),(1000,1035908187637710950),(1001,684627416702812184),(1003,127008022667411),(1004,1040435979876663446),(1008,6789190043629247545494),(1014,1012661249297576467108089462788),(1017,9224493560170953719986),(1022,810728206269186100),(1028,807165016497073259030002417670),(1031,76170886956420413016080517),(1033,4503239691520612365576518124060712),(1035,139102651064468),(1037,69521167673649961417113753),(1038,54429382639636),(1039,68726255288356),(1041,92919001415815),(1043,68726255427661),(1045,950360688592978068),(1047,127008962699433),(1049,2140056527769685770244),(1051,5131994374424251488502492041379973),(1055,486444288650321940),(1061,1837526928459489356),(1065,864775251229179968),(1071,391835709247488007),(1074,8449568142649491169340),(1080,15053106172380907757653),(1083,454900949786730537),(1084,1139527814585942150),(1085,262461424171356899302904479748),(1086,262461424171356899304313880582),(1087,68915560935102388437680265),(1088,1117012568181407864),(1089,1116972980930379896),(1090,887298197302730884),(1095,1139536614705864852),(1101,53498878691617260603891788),(1106,67103057509768449823408263),(1110,7121289988698641997972),(1114,216195324652494865),(1116,35738288857105),(1118,1139548160517644476),(1119,1107989974287294614),(1120,104465954054279),(1121,8389378110),(1122,51682885672982),(1123,14899970193),(1124,6308913214),(1125,144128933447737351),(1126,108313439240333),(1127,382838957635182617),(1128,106115020243097),(1129,131401304367238),(1130,1071984270166614182),(1131,8188125246),(1132,122609238179892),(1133,51682885394454),(1134,138003474981012),(1135,1153060608130326676),(1136,50583374045204),(1137,103366240919692),(1138,954847243776589908),(1139,141303955292224),(1140,32039854985043497118449708),(1141,9076626846113210744980),(1142,60480052568134),(1143,1580821749363753036),(1144,140754199969961),(1145,101715093749800),(1146,101709120864280),(1147,9076843046387410722982),(1148,968378385838784662),(1149,11812348037),(1150,8389509214),(1151,135254360342678),(1152,60479448473622),(1153,16980025497),(1154,14295908557),(1155,37783433345942191002468412),(1156,8389509182),(1157,6863004042621361627236),(1158,14899929223),(1159,108099036849946628),(1160,1112492474403037332),(1162,120960574922900),(1164,12818817127),(1165,16711614633),(1166,140754200223937),(1168,17181909176),(1169,103366442524819),(1170,959370087072440467),(1171,117108257243272),(1172,131397008760849),(1173,1116976830361927800),(1174,1044962122311188646),(1175,1153060608130326709),(1176,77380587498732848208527522),(1177,3252503),(1178,84122639433780),(1179,6912983102),(1180,139102516822164),(1181,101715093651496),(1182,105015844151461),(1183,101715094102056),(1184,14430126215),(1185,1071984270166769833),(1186,139100570427540),(1187,855785096015585430),(1188,1108003719122149526),(1189,1153060607592603709),(1190,14430027926),(1191,116010826121366),(1192,6308741171),(1193,9335052421375286984858),(1194,1107986674544197683),(1195,46733808001044),(1196,571983915231563073497886507032),(1197,9298203974172413624516),(1198,51682885484566),(1199,84122774044758),(1200,968375086901149846),(1201,118209849352342),(1202,869298644079460514),(1203,454896551270359060),(1204,14295867540),(1205,84122707067025),(1206,8389361724),(1207,8389492796),(1208,136901613223960),(1209,454896551270432809),(1210,101166412406917),(1211,1044961022799683748),(1212,45633759518740),(1213,144296839291692997547935750815162031980548),(1214,170161456337568176345753887287366488571910),(1215,112163542253718),(1216,454892702644117542),(1217,1153027619828400290),(1218,32040223973969267557703684),(1219,17181687901),(1220,101167217803412),(1221,16980336855),(1222,1126021967399051474),(1223,9335097462319832735940),(1224,104466155225230),(1225,71334740861516985945653381),(1226,463926291520200745),(1227,68726255394893),(1228,1139516821281816738),(1229,1126026915603955899),(1230,1044949475913769093),(1231,139100570427539),(1232,77380587498735597725876318),(1233,1044962122311188649),(1234,139100570427525),(1235,8389492828),(1236,9335160511064878760114),(1237,486444289657053225),(1238,562985691106377760),(1239,68727664549933),(1240,562985691106320416),(1241,633901773084789919550507647138),(1242,70126147164337935236415580),(1243,414377898519330841),(1244,9445602263833815408807),(1245,68726725025851),(1246,122058542899350),(1247,95669055668379),(1248,83015275585556),(1249,563017029805252677),(1250,103366442524836),(1251,120958897053836),(1252,125906430894253),(1253,136901345706132),(1254,67623992074260),(1255,4612100396326712680473),(1256,869296994543485073),(1258,1067478470777864340),(1259,454899300049428518),(1260,136901815607429),(1261,828761849185280148),(1262,382835108740366361),(1263,106113140965524),(1264,136901815607460),(1265,136901949825174),(1266,9335097462319832473764),(1267,108307600261140),(1268,414379000178581529),(1269,57828030189211871394056968010522312710),(1270,68727664844892),(1271,8389435484),(1272,1139516820946174097),(1273,9076798001592627675286),(1274,3910998008641085620268),(1275,76169005046208986663125116),(1276,981896880765149317),(1277,1121513967375269952),(1278,8560320698775009263749),(1280,238708374114467845),(1281,120958896734355),(1282,936845491127328910),(1283,68725651243059),(1284,563000534983155732),(1286,1126035161941188755),(1287,633901772789642017670159417494),(1288,1745043),(1289,14295416979),(1290,120960977436820),(1291,9335043388883439091857),(1292,16712007833),(1293,113260906021007),(1294,101166412406932),(1295,83018967040070),(1296,6308732987),(1297,8188051503),(1298,14765711568),(1299,1044961022799618212),(1300,120960573808661),(1301,15905701936),(1302,1044949475913932933),(1303,59380406312996),(1304,828744801721294942),(1305,495452589698629654),(1306,9445872477612233072813),(1307,936844941103079560),(1308,8188125278),(1309,136905708019896),(1310,1121523316177813670),(1311,135254628819142),(1312,14430027923),(1313,563009333827960868),(1314,136903627546759),(1316,7859141737249454276770),(1317,60480052568102),(1318,136905708314808),(1319,69521019982594984262156422),(1320,1107994922089595015),(1322,16040648878),(1323,4095641104608263618604),(1324,127005942497455),(1325,16711999672),(1326,9445872513899271258316),(1327,4612176960270029594628),(1328,1062975421309026341),(1329,6913040422),(1330,292768063391211537),(1331,828761849185116293),(1332,6913015878),(1333,7248601136),(1334,67627347927110),(1335,17181671629),(1336,17181941965),(1337,626468994951359375908892221589),(1338,17181630672),(1339,118209849352345),(1340,17181573325),(1341,17181688027),(1342,17181663447),(1343,12349284485),(1344,68727664844860),(1345,101165338640517),(1346,117111142907997),(1347,136904701681848),(1349,1130530513351917630),(1350,1071953480082833553),(1351,66498779220541854063067284),(1352,140754468946108),(1353,139104999710908),(1354,1126004373065261234),(1355,846777897163235461),(1356,9335043388884110295188),(1357,126458065182804),(1358,9076843046387410083975),(1359,106115020120188),(1360,3763487110841554223108),(1361,8781690634858913120422),(1362,9445809432165856247983),(1363,8449626707038779580580),(1364,9076626844463137890439),(1365,96766755192968),(1366,999903582626168977),(1367,9150521906049252991096),(1368,8449437547608159715461),(1369,1130504673486356574),(1370,1040435979876712623),(1371,1040435979876737174),(1372,1044962121102721159),(1373,101165136601127),(1374,8043748802220791185540),(1375,122058140147862),(1376,1153027619828392086),(1377,990895283188695173),(1378,56631627399206),(1379,1139531664621265005),(1380,864788446912512165),(1381,1071978770998018193),(1382,1134986279256465449),(1383,954842291477291049),(1384,792725353370058887),(1385,123616465476733266517180420),(1386,1026899886588960809),(1387,9150242661430939549736),(1388,14631444615),(1389,959382179284066437),(1391,864770297587703849),(1392,126455917699124),(1393,1130533264211607716),(1394,77380587570812985120686244),(1395,563017030409134125),(1396,2039977),(1397,103914922221588),(1398,6789217068525546537093),(1399,63777626147688221615734916),(1401,810732055700734004),(1402,6789090944640598294596),(1403,22542404493329),(1404,563005482785480745),(1405,9445872501804106219668),(1406,846777897163571333),(1407,9335115471767049961634),(1408,1747442840008957956),(1409,35738154770464),(1410,8412706192894945697940),(1411,309521583037504719040010199063),(1412,1842020078028251140),(1413,130307430383781),(1414,382843355748802580),(1415,262474420308376188456381071364),(1416,633901773084911518939671339176),(1417,91820294275113),(1418,119860794368133),(1419,125906699329705),(1420,15053034114787272507470),(1421,7822234720708013883476),(1422,1130538760830238870),(1423,876592),(1424,12819202210),(1425,14429888659),(1426,387322213545590788),(1427,106115490029744),(1428,1761427),(1429,14429986997),(1430,10847149441632870662150),(1431,727939572958922749751106805766),(1432,32038932580268222359584772),(1433,1153060605445120093),(1434,106115490029732),(1435,1153060605781156002),(1436,75319768064036),(1437,56631425687559),(1438,120960574963893),(1439,1026918033095172228),(1440,9261373528722122129470),(1441,139102516822197),(1442,139102516822221),(1443,6913040454),(1444,981897982156210240),(1445,454907547460436005),(1446,114361021636741),(1447,121501739794452),(1448,1432212305764409390),(1449,932341889620869256),(1450,9297848146914723266684),(1451,792728651904909447),(1452,1107991623957389462),(1453,876624),(1454,454892702778163205),(1455,7248601168),(1456,68726255534148),(1458,8389435452),(1459,1135032464650698812),(1460,32038895677780574549164076),(1461,120960709206197),(1462,8389484636),(1463,118211393142934),(1464,68725651243067),(1465,549493036447842323),(1466,8187682863),(1467,722994766375841373051123204116),(1468,139101174407316),(1469,81915763957768),(1470,103366241058964),(1471,3911115112128344326160),(1472,127008492937429),(1473,3099395315889445421062),(1474,8191345281052458533012),(1475,7181475876),(1476,140752388325521),(1477,2535603289865899420823979385372718),(1478,103366241132713),(1479,9335097462319832539309),(1480,463893304023654407),(1482,56631627227183),(1483,382828510462550021),(1484,59380540940324),(1485,3689691126247949672454),(1486,1459212464192790532),(1487,59380540940356),(1488,139101174407332),(1489,55531578957860),(1490,9335178522162772680852),(1491,1108003718585270438),(1492,118210252128422),(1493,120960709206164),(1494,9298276027917758103697),(1495,140750441906360),(1496,876638),(1497,6308765755),(1498,869295895300309140),(1499,144296340851476987808024374821573366038548),(1500,454917444139106381),(1501,130857387729111),(1502,56631627014151),(1503,1153060609606778989),(1504,68723839295520),(1505,4501496501875354517541),(1506,3136266277242836017173),(1507,108312969494662),(1508,9076667380160198443158),(1509,9076838520244573429910),(1510,68916630846242718391238756),(1511,22542538678277),(1512,1026940575633997924),(1513,454889953395154949),(1514,127008023158934),(1515,968380035508904086),(1516,81915763957782),(1517,90712930852872),(1518,14966300734),(1519,990909030104334517),(1520,8412706192895818137748),(1521,990904630581239956),(1522,1108007568553697430),(1523,5476443726140886613743508215889926),(1524,869299194305118257),(1525,32040260889980361519833113),(1526,7382483003),(1527,1040435979675181206),(1528,232759024658543926704322306069),(1529,14905446628855839596585),(1530,981902380337037398),(1531,14295769269),(1532,1153027620096876720),(1533,104465954029703),(1535,810742502202318997),(1536,1044962121573073032),(1537,936845489248256133),(1538,9187505472788638302376),(1539,117112082825397),(1540,91812442480648),(1541,103366442524835),(1542,486444291670548557),(1543,127557107327109),(1544,5132058759699407531524040141357188),(1545,127557309087877),(1546,959382182505652371),(1547,8389451838),(1548,140754200477877),(1549,59380540940329),(1550,8523395679379461947524),(1551,815235105438089240),(1552,68726389776432),(1553,26391030702085),(1554,16040730798),(1555,1026922432013565992),(1556,3800484178484821090336),(1557,1468220762757849127),(1558,8560081976655523119113),(1559,56631426162767),(1560,247613700556319662654749818886),(1561,9076653869361316356265),(1563,378847434163305635111655350295),(1564,563017030878896181),(1565,8117526753722108256404),(1566,230282539526668469289428901894),(1567,454892702778204165),(1568,454899300049502253),(1569,17181688015),(1570,2097359),(1571,986372990856986758),(1572,8389451870),(1573,139104933036216),(1574,1035950524204638342),(1575,68726859538480),(1577,7084310912915037257792),(1578,68726724976693),(1579,139102516707476),(1580,1040432680334966931),(1581,9076626844463339307143),(1582,1108007568553951385),(1583,855785096015429767),(1584,990895283725607045),(1585,32040223960462313543352340),(1586,7785255666367503343748),(1587,1040435979876712617),(1588,3689691126247949647876),(1589,8412674663849263308932),(1590,74357719601440899886153894),(1591,756688860038086696),(1592,1121526065091354820),(1593,92369111253032),(1594,23576894600866128080191492),(1595,1121523316177813639),(1596,2535568627544799430176281404489772),(1597,2028411815737883735100150828384262),(1598,414377900465627161),(1599,51682885640271),(1600,9224480048822248685746),(1601,1035925232349929606),(1602,1153060608667197628),(1603,999903582089298055),(1604,936844939492425864),(1605,1031425481885761669),(1606,60478508769297),(1607,1153060606586691772),(1608,1004423673317326988),(1609,17181671569),(1610,563005483121025065),(1611,1135008823070654488),(1612,136904097628353),(1613,120960574963845),(1614,1153060609606779073),(1615,1076482369484349590),(1616,14765695109),(1617,1040432681140428950),(1618,14765711567),(1619,68727664918605),(1620,1071984270167023831),(1621,84122707067013),(1622,1040449725517054102),(1623,125908377288852),(1624,70126147164355531113824388),(1625,1801498680323637266),(1626,1044962121572974728),(1627,70125593703468927250366550),(1628,1062977070777933988),(1629,140754200363223),(1630,47833453633555),(1631,140754200355045),(1632,117112082899092),(1633,68723839320109),(1634,2211045120615205820761285750472708),(1635,117111747281044),(1636,441403896880578610),(1637,101165338640519),(1638,1121518367436087431),(1639,140752253083729),(1640,1044962120431984809),(1641,139102651064525),(1642,53882177339442),(1643,14430101639),(1644,84122707067015),(1645,139103120883905),(1646,1761415),(1647,14899970253),(1648,125908847075476),(1649,1031445275242569881),(1650,120960574455955),(1651,1324083581899038729),(1652,125908376821907),(1653,1040440377923149974),(1654,14765654223),(1655,609133602644441524198700105860),(1656,309517049860838090301228900356),(1657,14899871949),(1658,1126021967331868826),(1659,9335097462319832506541),(1660,60478508769321),(1661,309517049676330112222369390638),(1662,1108007568822427798),(1663,135254628819094),(1664,70126147096801536703266948),(1665,14295793812),(1666,12349284487),(1667,9335178522162771918896),(1668,544751954966973252719281979540),(1669,968378385436033174),(1670,68726255263797),(1671,139102516822212),(1672,1040432680939102358),(1673,7859141737249454194841),(1674,108862792409223),(1675,105561505751093),(1676,14765654111),(1677,16711983257),(1678,101166412406934),(1679,135252682408099),(1680,810740302977540228),(1681,103366241099924),(1682,125906229469332),(1683,981901280825409620),(1684,954847243642388564),(1686,16040706225),(1688,1040435979876712614),(1689,292763115857453076),(1690,3651068964468805915662878618345476),(1691,887308094182588581),(1692,10847149439983603220486),(1693,127008962560169),(1694,959367887847833764),(1696,981897982155882520),(1698,15503941847),(1699,68725315878991),(1700,6789194545579406041221),(1701,563017029805056045),(1702,828746454143238289),(1703,8560068465856640852101),(1704,122060220711065),(1705,15235457229),(1706,563000534513369133),(1707,3136185196506557620230),(1708,35738288988192),(1709,1044961021927252132),(1710,14966276199),(1711,828761847507370120),(1712,25390246427772384673071110),(1713,15053020597389642752062),(1715,423386199231766547),(1716,16712007849),(1718,1108003719927611545),(1719,14832083004),(1720,959366238378991749),(1721,8560118005452407775367),(1722,4575269962973801201740),(1723,55531914502212),(1725,490917101146767368),(1726,101166815166614),(1727,101166815191190),(1728,1067480668794552456),(1730,101165338624136),(1731,828755250437603476),(1732,17181909161),(1733,16980582553),(1734,1153060609606721724),(1735,17181671631),(1736,1130524467044843668),(1739,71335183677961894102401192),(1740,139105000063164),(1741,106114214838422),(1742,5369094183),(1743,3984951630216428855321),(1744,563005484463202345),(1746,262470492037476330044412796974),(1747,7382720599),(1748,1819488887564034066),(1750,32040039493016630860300332),(1752,68725651284021),(1753,8560118009301034016903),(1754,1116976830227726456),(1755,1837536823929946188),(1756,32038674249289996760563716),(1757,16711999641),(1758,1108016365720871081),(1760,1475820599486753849348),(1762,32038674249289998237229062),(1763,60478978646078),(1764,32039854985043494433767428),(1765,60480052158502),(1766,14899929235),(1767,454892702778335252),(1769,1153060608667254963),(1770,1071983716921057446),(1771,130306893258900),(1772,968389931314954393),(1773,3911128627875431432268),(1774,247606143699950350403966746630),(1775,1153051809688305837),(1776,8707908163811694452869),(1777,98967322140813),(1778,8188166223),(1779,262474421858096364675561725956),(1780,103366241099940),(1782,1031423832416788613),(1783,120960574496901),(1784,990909029970133125),(1785,71335072983970160288530573),(1786,8389255239),(1787,130857387729065),(1788,1062976521022226645),(1790,17181688021),(1792,454892702644117512),(1793,1139536062198382740),(1794,32040297760945562395926534),(1795,37480611541186628205207614),(1796,68916815426303677304217637),(1797,32947139749155317058322478),(1798,382835107062530056),(1799,10847144905045612494854),(1800,136904567349432),(1802,7342533809698187034756),(1803,7342691439533838475398),(1804,32040223973969267557703701),(1805,32038895664263178060308496),(1806,1062975421309165732),(1808,309517956961044677848734318638),(1809,103908211294240),(1812,13429788191944442781740),(1813,1319612968828518444),(1815,139102651064516),(1816,139102651064453),(1817,9076798001592225022102),(1818,12349284488),(1819,12349415577),(1820,68726725238869),(1821,1112492474403037348),(1822,97925795604661681705484313),(1823,68725584339012),(1824,6308741167),(1825,17180631121),(1826,88859848225870223514075159),(1828,454917444138770437),(1829,463926292795170823),(1833,382843355748802585),(1835,7382507579),(1837,14899970129),(1838,68726792265790),(1839,122060555534384),(1841,9335115471767988977758),(1843,35736879661064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2032363c14f0fa5 0x2514458475f8ebe 0x53c3bacca30ec7 0x2b4c392c0450e4a) (w 0xd8c07f84e70a6e 0x245e4a288a89227 0x2ee42d38725085d 0x414489879108d6)) (q (w 0x139c3af8363122e 0x1c5421385810afe 0xff423547259a4a 0x15fc28388e10912) (w 0x2021fec4e70b02 0x2c43af83fd0e4a 0x20403084e70a42 0x3843a180288163))) (q (q (w 0x15fc00284e710e2 0x1a8c030844b0b02 0xa40828cf08053 0x2c40988ca31a4a) (w 0x2cb2014c0810e2a 0xff64018805177a 0x67419981851215 0x10340b08abf0752)) (q (w 0x21c43a783fd19e2 0xa447085070a9a 0x146c2be800509ce 0x2c40988ca31a4a) (w 0x1d82014c0810e2a 0x1b6433783e706ee 0x23b42d387470dbe 0x57c48b87631c8a)))) (q (q (q (w 0x1c5428d800509ce 0x8ac28343778266 0xa43af837711c2 0x4c438a8d251946) (w 0x20403084e70162 0x18b2014c5810afe 0x2afc59083490752 0x1c54460821902aa)) (q (w 0x2c63fa8c1f060a 0xdde27385e30a0d 0xff62068bad0fcd 0x1b0430e86050b9d) (w 0xff40fa8b17071a 0x2c24011816f037a 0x1ad435180b106ee 0x15342be83db0d26))) (q (q (w 0x2384244846b0812 0x3ec28385810afe 0x10ac40240b189ce 0x12240588d7486ef) (w 0x141c2c0857f11c2 0x18401484e701f6 0x191437140298102 0x112c27380e08163)) (q (w 0x5141b340e18d46 0x2c5a1fec0290102 0x228445885e3877e 0x37a40f68b208c5b) (w 0x4741fe46d9877e 0x4c41b340298052 0x24cc3d6897c86cf 0x1a8c46181370792))))) (q (q (q (q (w 0x139c28e80511766 0xd9c4624137918a 0x292a1b3c0290102 0xff61e486db0422) (w 0x2c221b3c11d06cd 0x4dc2a7846b020a 0x37428186a30896 0x4de46284e70a0e)) (q (w 0x1c9640287151945 0x147447e84b1026d 0x28c448b413789ce 0x4c46928ca30ec6) (w 0x2314273850701f6 0xa409b80810e2a 0x14044be475f80c2 0x39413a476181ba))) (q (q (w 0x153c70285d30cde 0xf24258876111c2 0x1a8c46188fd0896 0x139c28e80511766) (w 0x1da072c061118a 0x245c21485a719aa 0x243c2738d250eea 0x9d607d80510262)) (q (w 0x9d21fec3fd0a79 0x147401585010e2a 0xac41988c509ce 0x1445d9808101ba) (w 0x18446284e70a3a 0x9d6014875f01ca 0x28e22e9cca30c59 0x18b62148d750d52)))) (q (q (q (w 0x174e244840d0ba6 0x20cc3c887b113d5 0x14740288bb30e0a 0x174c040476189ce) (w 0x1d8409884e70a3a 0x39413a88e10912 0x1d7c0308029118a 0x28c46f345d38e2a)) (q (w 0xc09987250e2a 0x147409880810ba6 0xa41b388c509ce 0x1d7c13a88e10912) (w 0x20649d8a1c8053 0x18f43378da91211 0x109c4d185f10b4a 0x1c34290821b0bfe))) (q (q (w 0x112c4388cf10f26 0x16042bf84e70d46 0x9d63fc810501fe 0x2d3406c8291040d) (w 0x2542718dbd049e 0x1f74347821b0bfe 0xb0c16f863d15c2 0x123c24283410cb2)) (q (w 0x3ec04082751aea 0x18427385070a06 0x16042bf80051076 0x29546de40818052) (w 0x38da13ac68f1a76 0xa4002883b1276 0x6f45d687dc86cf 0x1fb42a6802302de)))))) (q (q (q (q (q (w 0x1ad443880e111c2 0x15f41ed869309ce 0x160404083670ff2 0xa403080050afe) (w 0x174e38c87dc81c3 0x17fc025816d037a 0x102c03b86ed1c0a 0x1de21387f90812)) (q (w 0x120c2458ae10cb1 0x1dc42c89851a76 0x15fc2c084270a36 0x18401480051076) (w 0x18f46fb8ae080ef 0x120c24588590cb2 0x1dc2908d350816 0x20ec273802b0a02))) (q (q (w 0x1fe4040857f000a 0x238203bc02906ce 0x20407080770456 0x361a03bc57f0b02) (w 0x4c4002883b1276 0x139c462850701f6 0x2d7a040c02900ee 0x20244bd848f090a)) (q (w 0x1e443d882d11542 0x1fe408285371066 0x140c09b80dd0102 0x1445d980290a0e) (w 0x1dc46284e70a3a 0x18142e9408180c2 0x10340b78859037a 0x102421387610046)))) (q (q (q (w 0x4cc41d84e70a3a 0x11aa06ec4890a02 0x1be43a38aa107fa 0x17fc668834c81c3) (w 0x10a442d868f0436 0x102c6b183c501c2 0x5f429b84270262 0x14401586fb0e56)) (q (w 0x147407280dd0a0a 0x139c00280811076 0xa41b387f90266 0x18403b8bb3118a) (w 0x1c2463a841081c3 0xac29b878701c2 0x1fe409980dd0a0a 0x14404080e506ce))) (q (q (w 0x139c03b88c50a3a 0xa6002802900c2 0xd74273809715e9 0x186141831a8057) (w 0x1de371865307c9 0xe5c36083890282 0x16043c980818d46 0xdda06ec0290afe)) (q (w 0x4c40a7852112b2 0xe941718215128e 0x23d43fd83d31a12 0x41c00387f501ba) (w 0x139c2a8850701f6 0xac2bf8029000a 0x16945dc40dd8a9a 0x17fc6fb85ed0ea6))))) (q (q (q (q (w 0x18fc402868f0436 0x123c24286590c7a 0x139c28381071aea 0x16042bf80290622) (w 0x139c281802b01ba 0xa540c388128057 0x140c07d854d027a 0x204402781450a0e)) (q (w 0x15f400284e70056 0x2c844de82768057 0xe940bf81b481bb 0xe940bf40e187a6) (w 0x4de1ae8e3681cb 0x8aa09ecb7507c9 0xa20bec5810afe 0x1a8c22587930102))) (q (q (w 0xa20bfc57f0b02 0x226c1fa429597d6 0x2a043b7838d100a 0x1fec3e983d30122) (w 0xa56351844b052a 0x104400e8bb70fa5 0x1484213817f052a 0x139c0988155029e)) (q (w 0x112c3b2877f0812 0x14042bf85810d46 0xa561cb8b7682ff 0x2afc3fa80e10ff5) (w 0xd9e322865a81c3 0x1af46d6837796ea 0x318c583839b0726 0x15f40bf80e117d6)))) (q (q (q (w 0x1d0c28082950896 0xac09b86a310e2 0x297a070c0050052 0x38447089a70212) (w 0xa401585810afe 0x34e413a886c81c3 0x38f46d6866b053a 0x4d4016839b0726)) (q (w 0x21ac28d8cf1160e 0xa5447a8beb18c6 0x1d3c3a18029000a 0x112c3b2877f10e2) (w 0xac2bf85810d46 0x1fea0bfc0e106ae 0x5fc08385010e2e 0x1ad435180e106ae))) (q (q (w 0x4dc01580290622 0x3840be802a81c3 0x109c048876e82ff 0x4c40a785210fa6) (w 0x33ac52a8dd487fb 0x86c1fe8abf1a22 0x1144c28447100a 0x10242c0857f000e)) (q (w 0x31f447081090056 0x15f409b817f09ce 0x37dc40243fd8052 0x1d4c32c863d0c7e) (w 0x14de20584830916 0xac18888e107fa 0x139c014817f18fa 0x133c49443fd826e))))))) (q (q (q (q (q (q (w 0x20dc22b85f10faa 0x14843e984270122 0x86c3fa8131029e 0xeb45d245d38bfe) (w 0x1a041a683d91642 0xf6464f46ed8cf2 0x1c264d185ed14aa 0x86c2ff85d30dda)) (q (w 0x261422388050d1e 0x16042bf8007008a 0x3ec3fa802b0812 0x38440685730212) (w 0x141fe88f511c2 0x4dc0bf84e718fa 0x238429b80290afa 0xc44273817f18fa))) (q (q (w 0x1e09b802b0052 0x60c3df8c6104ed 0x6e40da805b030a 0x2afc1e983a50686) (w 0x140414a88f3107a 0x3860a288110a9a 0x42433785b11309 0x25b44d38505062a)) (q (w 0x112c438874301c2 0x15f401484e70d46 0x13c01585810afe 0xc02070c005000e) (w 0x213c0be850501f6 0x2044027814501c2 0x139c2be802b000e 0x1bec3d64007800a)))) (q (q (q (w 0x141c28181010212 0x1adc14a83ca8057 0x1d9c3c9873d0ee6 0x112c280854f0f5a) (w 0x12c401582ab0d46 0x139c28e805111fa 0x4040848db88057 0x25b42828d4b1442)) (q (w 0x23f402882ab0056 0x1a8c46188c50a3a 0x1c014800509ce 0x21b41d188b08057) (w 0x20b2070c21b039e 0x2f120bec1d11a22 0x2314283851d020e 0x5fe003802909ce))) (q (q (w 0x2314098835d1a39 0xf7c1904295800e 0x2e6c064816f005a 0x140427385d50266) (w 0x10ba180c0510912 0x1ebc23982d185a2 0xe540a08dc50f1e 0x381c1e48301187a)) (q (w 0x122401480051766 0x2314273851d00a2 0x12a45504301800e 0x34ec435840d198a) (w 0xa43fd813310da 0x139c28e8051084e 0x9e43ad43fd918a 0x358c13b86450d56))))) (q (q (q (q (w 0xf341e886e70dca 0xd5c1a1817d078a 0x140431680e107fa 0x147446281310912) (w 0xac003830109ce 0xc7a015c29502fe 0xf5c49e40e183d2 0x5f60a48d731b66)) (q (w 0x5fe10887490f2d 0x31f40038bf11189 0xa401584e70a0a 0xa566ab85068057) (w 0x18b43c787af05a1 0x381c61e83950282 0xa461b82950912 0x1474028804f015a))) (q (q (w 0xac00388c509ce 0x2a0c08787be852b 0xa544798d0502ea 0xac4628131009e) (w 0x1412027c007000a 0x2b4014804f1aae 0x2314273851d00a2 0x7a2003c0070056)) (q (w 0x2fa2014c31d0502 0x223c1be402b878a 0x53c65188aa809f 0x7410887bd0bba) (w 0x98465988330e96 0x2124308860f04be 0x49c1b140ad90ba 0x22aa06dc0db0f7a)))) (q (q (q (w 0x109c21588a31a76 0x4d40f38521170e 0x32cc056873f0002 0x201c06d884904b6) (w 0x1b8c1e288c11c6e 0x183c30984e70cde 0x1c5400288490c22 0x22aa056c00710ba)) (q (w 0x183c104821b0bba 0x1dc440340db8c22 0x1442480fb020e 0xbd20f3c007015a) (w 0x10ac0b58ce70046 0x22ac09885db0bba 0x1b8c1e28d310686 0x97c3098e37100e))) (q (q (w 0x212406d86110c1e 0x1417f81e70a0e 0x1844309866f05f6 0x79e00384e7015a) (w 0x8c3f687b108c5 0x1a3c455425b82d6 0x4c428d834d0bb6 0x183c37183c504b6)) (q (w 0x141c63e80db05f6 0x30e449f8807020e 0x19bc0f3835710de 0x14424861109ce) (w 0x1c3068613015a 0x1c30786130dc2 0x260c17183a4800b 0x272c41a40078d92)))))) (q (q (q (q (q (w 0x30ca056c1cd102a 0xcb44ed83a91642 0x220a0f3c3050d16 0x22fa12dc155029e) (w 0xccc0f689111642 0x79c12d8abf0752 0x1a2c52641e786c6 0xb46303869c852b)) (q (w 0x10a17aca550bd9 0xea41224301838a 0xea2122c2b5117e 0x91448889db0fc2) (w 0x16342c388810ae2 0x2b41b181e704b6 0x4d438040ad860a 0xd0c15e8a5483cf))) (q (q (w 0x86c6758d111baa 0x2b600280ac848b 0xf6459083a91719 0x220c10c825b0686) (w 0x20d40568115024e 0x932056c91b000a 0xb4443043638c0e 0x2b4430868b000a)) (q (w 0x1bac34c40ad800a 0x178c45342d18c0e 0xd44430437d9176 0x2b600280ad06be) (w 0x22021e6c5611101 0x22021fec4db09c2 0x102c6ba44478b1a 0x62e0c58c4688c7)))) (q (q (q (w 0x29b2258c07d16ad 0x12542d145018c7e 0x16fa29bca5d0d9e 0x18f42f645b18c46) (w 0x174e56c859a8b7f 0xccc18381ed04ed 0xbac2584307865a 0x175621485228963)) (q (w 0x38820c9c193036d 0x15c400c45e38c4a 0xee442846998ac2 0x196c2568b7e8d6f) (w 0x12b432d46c98cc2 0x15cc2ce46ed8cc2 0x1c5621585e08e1b 0x1ea1e6c5710799))) (q (q (w 0x4f203dc5610d32 0x24ac0bc413d8792 0x1bca38bc09712ea 0xb2c1b3471987b6) (w 0x50e0a18b548e4b 0x116422e84bb0885 0x1cfe1e288d68e57 0x17523a1c91b0e31)) (q (w 0xd7c3a145d58b02 0x10742e747198e32 0x22023a1c60503ee 0x1d4e26b874f89ba) (w 0x7dc20e83010e85 0x1d7e33f895a8603 0x176a3b0c02d1619 0xf246e247638a36))))) (q (q (q (q (w 0x61c2e988828edf 0x646076811b0322 0x100a2e9c6730b95 0x5543e6477594a2) (w 0x6940ce477f829e 0xe3436047d59a12 0x1afc2a687d50fc3 0x20d418088a70c3e)) (q (w 0x67a180c25b0122 0x1f5617483f1062e 0x35241fa82150749 0x6dc26384548fdb) (w 0xc5c2c98597079a 0x1fb417483f10faa 0x244180803f006e 0x1a8c41a83d304b6))) (q (q (w 0xfe38c800510e6 0xc062a8854f11d1 0x21ca01fcae9007d 0xfc1af800506ae) (w 0x163450d403f8e32 0xfd40da81b105de 0x366c4a383a501ca 0x141a18bc35707a6)) (q (w 0xc5c43943f18b6a 0x1c645748005106a 0x239c45d403f807e 0xfe38c8005007e) (w 0x202c002835d0e2d 0xb7c1f54317800a 0x1d0c30e8c388b6b 0x1a8c12d8d0d114e)))) (q (q (q (w 0x1bda38bc005015a 0xf641a646738ce6 0x1f5610d82750e33 0x1eb410487150df5) (w 0x18fc48c85d5069a 0xbfc33987d5115e 0xc740ea876105f6 0x273c08383970642)) (q (w 0x1445384e7015a 0x1bdc0fb88828bab 0x16ac3ea843b061a 0x19ce302868f1a76) (w 0xc7433587631471 0x175433988af0c7e 0x139c3518107072e 0x144538605015a))) (q (q (w 0x22ec05687171a1a 0x17560028873062e 0x20d4003c357000d 0x17562ea803f000a) (w 0xfe2ea803f1b11 0x268a2eac6810be5 0x5f4441467394aa 0x5146c38615021e)) (q (w 0x604394873882fb 0xc7c1ca81e88303 0x118c28246f7863a 0x2e1444044638a0e) (w 0x1c5e17282768e2b 0x21ca394ce2b03d1 0x139c23147638dde 0x2b4083803f0d6a)))))))) (q (q (q (q (q (q (q (w 0x141c11585048fdb 0x41c35a84e70457 0x15fc2c080ad062e 0x31ec4ee4809807e) (w 0x1f52409c107063a 0x2c246db47d58d1e 0x139c2838505081a 0xf7432f4833820e)) (q (w 0x118c22f883290e3 0xfc35a8107118a 0x1b92231c4e7015a 0x1034380848d0282) (w 0x4cc08384e70a0e 0x3902419c6a9026a 0x118a447c7590282 0x118e05688c51066))) (q (q (w 0x8a427388130a0d 0x21cc23180ad020e 0x4cc404803f0dde 0x204e0028317026a) (w 0x1f54419ca39115d 0x4c440982fb0cce 0x21cc23188a7118a 0xc5c404803f0dde)) (q (w 0x18142294317800a 0x31142c388809027 0x231244dca710e1a 0xf1449b48f39012) (w 0x220c17c88af0292 0xc4430a8d87021e 0xd7400285af015a 0x202c40488f30262)))) (q (q (q (w 0x18140be4149800a 0x202c0a488a706ba 0x15fc3f64149800a 0x52423181490b02) (w 0xd343a1825a8293 0xeb43388b21042a 0x1b5c6e986cf0782 0x16342c388810c62)) (q (w 0x229c18b88350e1a 0x1401f85730292 0x2c3461883208293 0x10542d486ce82fb) (w 0x1ab464e42f98c62 0x16a6140860a88c7 0x20d459b461586ea 0x1418b814910e6))) (q (q (w 0x1bac01f4317807e 0x19dc07c403f862e 0xfc6c4831681f3 0x4d42158a328e87) (w 0x202616b8dc48fdb 0xfe201fc03f1b11 0x4c43ce48f38f52 0xd6c2f4479d8a3e)) (q (w 0x2482485c68b0bd3 0x1bac48587fb06c2 0x244e5cb80c8921f 0x383c11c87490f05) (w 0x24662fd8696922f 0x5aa48dc38d0641 0xd6c34d491f80ea 0x29743568b489243))))) (q (q (q (q (w 0x2d3c2cc84d709ba 0x41c2d788c50afa 0xbf43ab492989ce 0x169c3378a4b0dd2) (w 0xc844a5883e8dd3 0x1ba631f86e88eaf 0x1de4374866713b9 0x169c2de840d0e02)) (q (w 0x2c2442584e703ba 0x103449481350266 0x21b42d385bd0816 0x243c41e81dd1232) (w 0xfe48586eb007e 0x2772374c6010d2d 0x1ba4435484b85fe 0xfe48586eb007e))) (q (q (w 0x242c01f8c1910a1 0x21ba01fc68b0dd6 0xfe345803f0bd2 0x2a422f4c28f0401) (w 0xd64405490f8772 0x1ea4146826a9253 0x1ea249ec3f907fe 0xfe61fc83ff19ee)) (q (w 0x26643d48aa50395 0xfe62d583f9076e 0xb1e2e382c70b95 0x172a49fc0831105) (w 0x1c6a4a5c41d03fe 0x2eba4acc41d03ee 0xfc3b1803f1252 0x21323b1c3b9000a)))) (q (q (q (w 0x2ccc41f4929862e 0xbd42f749758a0a 0x25f605a80d092f7 0x2fe24c1c4d71101) (w 0x26f65d08203146a 0x283a4e9c03d0409 0x231409883d30ae6 0x229a4f5c03f106a)) (q (w 0x218408384e712ea 0x167c318898293ff 0x27fc2b9826b08c6 0x1d8c01f89eb0afa) (w 0x1d8e0fd88f288c7 0x2e841148835137a 0xd3c1828afd007e 0x19c22a446388c6))) (q (q (w 0x22cc231892891e7 0x198c51c4463807e 0xee437784629253 0x32617f80c888c7) (w 0x118a4c1c3d31a3d 0x10544c74463800a 0x118c0028872931f 0x2a4440403f807e)) (q (w 0x159c0ce81a1030e 0x159e047893e88c7 0xc7a3dcc7b904ed 0x139c4ba493f85fe) (w 0x365c14385c892eb 0x6840178d20937b 0x77448d897493d7 0x1d343d284d492eb)))))) (q (q (q (q (q (w 0x2466343891893ff 0x29c46c786ad0605 0x161c5e84a0b8a6e 0x28763868c4514e2) (w 0x15cc505497592ea 0x188c0e18b0e9417 0x83c3808b990c1a 0x77416d863f1302)) (q (w 0xfc48c8a0b143a 0x70e4ba81010212 0x363c107c5870a65 0x70c2b9870d14e2) (w 0x34415882f08387 0x193c04f897c8563 0x1f624bacc2504ee 0x27e4097497d9642))) (q (q (w 0xa640cf80ed030e 0x2aca4fcc637051a 0x6f40b74a0b8cfa 0xd044704a1d80ea) (w 0x1c0438e48e18d6a 0x70e37581c29463 0x1b543198b210f71 0x18c42bd86ce8f73)) (q (w 0x291e34586e8946b 0xb6c1f48b971661 0x294e09a88c494a3 0x29b62c0857f0455) (w 0x70a544c42b0a39 0x2e5c38041c3948e 0x2a4624387c8948f 0x5b20e1c6eb0385)))) (q (q (q (w 0x29c446c4aa580da 0x70c559c5730b3a 0x2b4e142865a8387 0x1c620e1c6eb0385) (w 0xa3c2e647198442 0x2bc636f865e95bb 0x129257ac2cb0e39 0x10542bd84df0142)) (q (w 0x75c18d457b8c62 0x6844fc8d98960f 0x25f450583c1013e 0x15cc47088c50262) (w 0x1fbc01f82db09fe 0xf6c4058373143a 0xfc42688b3106a 0xa640cf48c58386))) (q (q (w 0x2dc2ca80dd0322 0x894204806508aa 0x36d428380830876 0x5142d7883513aa) (w 0x6a406882f6816f 0x36d40cf829b0106 0x161c44084630152 0x2a62b985950b1a)) (q (w 0x1a3c5908bcb15fd 0x2a43a9859a8323 0x366433e86ad0322 0x20d40178205016e) (w 0x246c2b981450b5e 0x226c0ee83db09ce 0x2184426803f118a 0x33b432740a98386))))) (q (q (q (q (w 0x17ac2f78221184a 0x36d40b940b78d1e 0x27aa14cc43b0892 0x36d42e385cb0d9a) (w 0x51405b843b0532 0xa662b985f70b56 0x10740b9803d0b95 0x161c2cd429b811e)) (q (w 0x220c20a84450032 0x10ec219829b058e 0x17dc2d58145016e 0x231414c889a8537) (w 0x2a60e180a9114e 0xa6635a84e714d9 0x1414244862d0a39 0x1ad427382990a0e))) (q (q (w 0x70c45980a9115e 0x51459c81728153 0xa66083880b01f6 0x137426b81450e29) (w 0xa62231c57d0b36 0x229a316c2db03ba 0xfc426862d0536 0x2a4083880b0ae6)) (q (w 0x24da14dc1c310c2 0x118c54487010282 0xa6c457829903ae 0x424080880b0ae6) (w 0x139c05480fb020e 0xb6c43088351166 0x2a60e1884d007e 0x13f2080c68f0e31)))) (q (q (q (w 0x266c1c580f70a92 0x47c69440f78616 0xa6e1828d708533 0x37b21c5c6891895) (w 0x1a447194463860a 0x62e008818a8a93 0x23aa183cc0b060d 0x18342f1462d82c2)) (q (w 0x1c563068e0a8bc7 0xd0238cc4ab18fd 0x3441b4341963e 0xaee5c382ba8ea7) (w 0x143424d85c10d3d 0x19c42b586cf0cea 0x24ba2e0c6eb0d36 0xdb41d345c58b8a))) (q (q (w 0xe9e1d687b886db 0x312a34dc6eb1231 0x2c4234fc68b06aa 0x70a3dcc3bf0ae6) (w 0x2a4432f41c38d3e 0xb4616881c28d3f 0x20de356855f0a6d 0x1c2610d868f0e11)) (q (w 0x226e338867d0699 0x2a2223c587088d 0xb44459803f0292 0x17c4260864e918b) (w 0x874032821708b6 0x20c22d42178876 0xfac12b8b2e8983 0x2e62470c2db14a2))))))) (q (q (q (q (q (q (w 0x23841f586230502 0x1c043a682db14a2 0x2f4c0b4813311c3 0x6ea475ca5305b6) (w 0x634590844704b6 0x2bc068809f0142 0x138c093888300fe 0x6f43f78e03022a)) (q (w 0x231441a88b311d6 0x202c01f884d0b5e 0x4d447041bb85a2 0x5a416d8bd30266) (w 0x96c03f88a491c3 0x45427181271106 0x23840de87ef1c06 0x22cc42681bb0afa))) (q (q (w 0xb4440588c5007e 0xfc45981490b5e 0x1abc07b414985a2 0x2e3c1df8b2104ee) (w 0x17dc18285ab0202 0x229609989128377 0x23865908aad01b9 0x15ec475c4470b35)) (q (w 0x1fbc489c57309c6 0x139c452491b837a 0x22960b4863f0fda 0x17dc0dd894b04b5) (w 0x246c45288af0b56 0x1ad428b837d109a 0x231401f883509fe 0xb440a488a71016)))) (q (q (q (w 0x3a01fc8c51206 0x11620a4c4dd09ae 0x167a0ddc41d0c02 0x109c479437d89b6) (w 0xfc07d8e02914b 0x18c46cc48c58152 0x87c489889b0156 0xefc41a825b1642)) (q (w 0x60c0c2888304ee 0x15cc41a819d0342 0x2df40fd81ff077e 0x231401f80fb077e) (w 0xc1a01fc0a90386 0xc5c01f40a9877e 0x273201fc2d11166 0x161c2ce41c387be))) (q (q (w 0x135c67642d18abe 0xfe002803e860f 0x5a218bc43b0805 0x19e436948c5837a) (w 0x244e2c08aa091e7 0x377248dc2bd04e9 0x1d5a12cc259071e 0xe54447475783ba)) (q (w 0x79443d492f871e 0x147a4cdc48d0642 0x5041f449cd826a 0x138c68c892e93d7) (w 0x22443f787010ad6 0x1b4039869b1166 0x259c49f8a1d02de 0x229a505c03f03ba))))) (q (q (q (q (w 0x19143a24a518d36 0xe541ef89d70dce 0x7740368321071e 0x15f40ee82db0472) (w 0x1fbc2b584e30b36 0x282c34d88b31122 0x282e50e803f0ba2 0x2942529c69b1121)) (q (w 0x1bac34b4a0b9416 0x1c04058871c94a3 0x2a26528884c94db 0x2a245058a5110c1) (w 0x17ec4264a0b8d1e 0x2abc31b82f09513 0x1a0c27a84a514b2 0x111c2098b450142))) (q (q (w 0x138c2b583db0b36 0xdcc4488a1d0fde 0x2a241ed803f0bf6 0x12410942f19416) (w 0x282a52cc2391417 0xe5415287510e8e 0xb6c4b383e9071e 0x29763568a5c92cf)) (q (w 0xbc6178869b1015 0xa4c365803d1875 0x25dc34b85c7058e 0x1a1c2d58a530832) (w 0x1b2e178803f0bea 0x25dc163803d18ad 0x294e2d585f70832 0x2242544c4db0b35)))) (q (q (q (w 0xbc4365803f14a6 0x158c2ba853285e3 0x45c27a89388d97 0x176603f85d8955b) (w 0x2abe112843b1a29 0x214457fc35b0b81 0x239c48c4b0f90aa 0x145248cc2f10d6a)) (q (w 0x108c4fe8b11807a 0x29c4223859c965f 0x24c2599c8730dde 0x2cca5a7c3fb05ce) (w 0xfc4488b338ad6 0xc82178c2f11232 0xd2248cc3eb0462 0x27aa5aac1d1039e))) (q (q (w 0x1c0448c871d058a 0xbf418f49199a66 0x10ec2ec4917922e 0xbec1a645d9844a) (w 0x266418e87a90442 0x27ae347838d076e 0x2466446891910cd 0xb6c2eb8b3107d1)) (q (w 0x28c2524b319a66 0x161c5a4861d0826 0x21ac2cd8307107e 0x1f7c4be8a5309c6) (w 0x1a3c1b98b551662 0x1a4c01f89190af2 0x774529886a8147 0x1d403980a29233)))))) (q (q (q (q (q (w 0x5bc09a81330262 0xf9c57a83e88147 0x16f44224af58282 0x8c010881d14a6) (w 0x25f413c8af50e02 0x28c4248841107a 0x4d4099803f02de 0x1a4c1b9813116aa)) (q (w 0x3562051c68f05e2 0x5bc03987010282 0x2174428897d04f2 0x4d45aa80a31076) (w 0x1a4c1b981310266 0x28e0b4868f05e2 0xe9a40ec4cf0e6d 0x82444483490cfa))) (q (q (w 0x15cc11c823703ba 0x219c4be826505b6 0x28c2598c68f16aa 0xf9436a861d0e4a) (w 0xd0c1a483c50cfa 0x8e411b81db0412 0xf0434782db0bae 0xdcc5aa856b12fa)) (q (w 0x383a518c68f0d26 0x246448b4b5783b6 0x217c5988a3110de 0x58c099803f0ba2) (w 0x1a4c1b981310146 0x17643fe491785e2 0xf0404f81a10252 0x15ac4be87dd1426)))) (q (q (q (w 0x245c42a8851037a 0xdcc01f813116aa 0x1a3c05182f10d26 0x236c4898520922f) (w 0x349a489c66d05fe 0x27e405a812f1326 0x68406881870306 0x24661e0809f033e)) (q (w 0x264e3478b5512f9 0x1f0c04e82b11699 0x24644c98155029e 0xfc3f184e30ae6) (w 0x67c0d4859a8563 0x27e604f84e301a2 0x275c18f820912a9 0x27e43f3495583ba))) (q (q (w 0x19c4aa856b14a6 0xf044c9868f00ea 0x264e34983731326 0x166c0ee857d0f65) (w 0x15ac52984e310d6 0x28470447b38fbe 0x69c46d819f063e 0x138c2cd857d0b0e)) (q (w 0x4a443c41a7860e 0x294c0d3801b001a 0x4a40d041a78ad6 0x1d40d349f9813a) (w 0xc741c68155029e 0xac43d989931226 0x1d4033885f06e6 0x174448b816b00e6))))) (q (q (q (q (w 0x2d120d3c2f10d26 0x15f446c851f09ca 0x1f742b584e30b36 0x5ac03a81a710aa) (w 0x1efa0d3c03f122e 0x27c0d081290bb2 0x20444be8a130782 0x2c5406842b18ad6)) (q (w 0x66c3d9c1870346 0x2740948067122f 0xac40988c7302d6 0x20f40de856b0fb6) (w 0xdcc01f81a71082 0x28e05182f10d26 0x69e2c680b50371 0xac62af856f1a4d))) (q (q (w 0x1d5c44485f705f1 0xac45c485871a4e 0x4c43f183d3034e 0x21040b7816900ea) (w 0x222217cc6ef007e 0xfec31882c31c02 0x1f0a2b7c8410dae 0x15bc4f58017001a)) (q (w 0x2e242c38d270bb2 0xf4c37781a70562 0x283c13682f28adf 0xee413583fb1bbe) (w 0x58c1e9856f0ae6 0x1bbc01f88550262 0x18f43c485ea8adf 0x17242e5861d0cb6)))) (q (q (q (w 0x8c444485ab0bee 0xc7c27181d503ba 0x1d403989130fc6 0x1bbc17c856f02d6) (w 0x174442a884110be 0x25da17cc68f007e 0x17322b7c5ab0bee 0x226a3c4c631083e)) (q (w 0xfec36989310442 0x24c40e7889a9263 0x73c1a649318da6 0x1a3c49889eb03a2) (w 0x15ac09883d312fb 0x294c3f349938dde 0x244c18f81dd1926 0x264c0b5807500e6))) (q (q (w 0x217c377856b0ba2 0xf4c1dc89309227 0x24c6377856b0262 0x5ac03a8c930fb9) (w 0x1bbc2b589131262 0x1b4c33d8c9a9227 0x31cc1dc86ef0ad6 0x15ac37783d312fa)) (q (w 0x28c17c89131076 0xbe652988028147 0x77417c491392aa 0x1fe401f87ff0642) (w 0x1fe217cc0a30fee 0x244e34787f71226 0x9dc32582210581 0x29c0528d4105ee))))))))) (q (q (q (q (q (q (q (q (w 0x6140d281a3013a 0x4a40ce81a1030e 0x244c0aa814f0fa6 0xe343fd856b0fea) (w 0x1ffc349837305f2 0x68e17880a3007e 0x17cc26184bb0b3d 0x9dc6a082210c96)) (q (w 0x20fc40186330c62 0x1b4c30e86af0d5a 0x1fdc3fc8c8511e6 0x15ac3fa86ef0d1e) (w 0x68c1dc803f0ffe 0x34b412740a38146 0x69615782768347 0x2202157c2cb1335))) (q (q (w 0xb0633d86ad168a 0x17b44d1810114a9 0x1a3c36988f30cfa 0x12ec2f942f18436) (w 0x30942f642f7984a 0x1b5401d8d9085f3 0x15ac09489d50342 0x244e09487528077)) (q (w 0xfac0b782c31859 0x255616b81409263 0x27f2124c2491261 0x2c82498c5ab03ee) (w 0x24643e1834d002e 0x1f8c27185d905f6 0x74010806f063e 0x1a3c4468af50e02)))) (q (q (q (w 0x1c222ecc0670ae6 0x67c36a81ab0cf2 0x81c14882930357 0xec1f482c3049e) (w 0x1a3c1a687d5078a 0x13140d1497d8436 0x235418f89a303aa 0x68e10d82fb0d02)) (q (w 0x15cc10d897d0bb1 0xe341ca80670346 0x4c409981350492 0x86c01f816902de) (w 0x16ec2458dac8493 0xc4c4a880b10b7a 0x2c622ecc6670cd6 0x19143928dc71b4e))) (q (q (w 0x2d7458486fb0eaa 0x4cc246838f0bb2 0xabc1f2497d826a 0x67a157c13512fa) (w 0x12c42f881a11c2a 0x2c844ba809f1a9e 0x2224157816b00ce 0x4043ea83c507ae)) (q (w 0x1a3c10d888d069a 0x22420143d79042 0xc340d189a3153a 0x1f8c41083d70d02) (w 0x16ec3f343d78d1e 0x101c6cc84b10c3a 0x25442be87090cf2 0xaba4bac66b0626))))) (q (q (q (q (w 0xbe24bec7e70fd6 0xa4436a80d90cf2 0x86c347824f0526 0x20a2175c09505d6) (w 0x2c8417cc831055e 0xf14080897d05d6 0x86c347834d0faa 0xa3414581aa85d7)) (q (w 0xc844ba831e8357 0xec0d5824f03aa 0x6ae10d83c51426 0x74c145c6730bd9) (w 0x5ac03381ab1642 0xd3408087d505d6 0x1a3c10d857307ae 0x24420141ab807e))) (q (q (w 0xc340d189a3153a 0x68e34781d10d02 0x19c0b582f90759 0xf940ea82c3049e) (w 0x6ac1e2838d0642 0x86c1a681010faa 0x1c5a0d5c1a30d1e 0xf40cf824f030a)) (q (w 0x1f0c6a78753013a 0x268a01ec7e31042 0xea175c4070806 0x53c0aa82eb1262) (w 0x74c136828a85f3 0xf2145c21b0d1e 0x5542b9821b05f2 0xacc1d6403d829e)))) (q (q (q (w 0x148412784270be2 0xc74190866d03aa 0x5ac033803d071a 0x86c01f81ab0262) (w 0x246c6fb403d8516 0x9240de803c8357 0x126c0c78512807b 0x268c15f897f0362)) (q (w 0x1a0434188d51ba6 0xf041d68b210202 0x2054178856b0436 0x244c3ee42498ad6) (w 0x5ac0de87fd00ce 0x4c44e08155029e 0x1ff425887dc85e3 0xf14590803b1172))) (q (q (w 0x86c347834d0faa 0x343a17cca13102a 0x1b5438488d90936 0xbe433e86810d06) (w 0x63c49c42f98ad6 0x1a0c46a82bf0362 0xf041d68b210322 0x205410d82f90d9a)) (q (w 0x15ac17882490ad6 0xf601f803d10aa 0x17620c7c2f51515 0x646190831f05fa) (w 0x314a0c7c679031d 0xa341278a130076 0x219c2b5821b0daa 0x4d443d4249807e)))))) (q (q (q (q (q (w 0x199c03380b102d6 0xe34144831d049e 0x7540f2818f0492 0xf1459082790322) (w 0x1f541a6810110d6 0x68c437821b0d1e 0x12c550418f9032 0xbfc46d85210b02)) (q (w 0xec1c6831d0cda 0x5ac3e3801d1262 0x63c0988155029e 0x214401f88670ba2) (w 0x1eca01ec0a3007a 0xf7c4cd418f813a 0x4cc0f341a38792 0xc745ae83df02d2))) (q (q (w 0xf9c4aa83ea83cf 0x28c2ff803c8493 0xd5c4c183a2807b 0xf6051868f007a) (w 0xf7c33382ff14d9 0x16f2127c321063e 0x5bc33583130046 0x68c4cd81e70e02)) (q (w 0x1c720f3c3c90282 0x92657a824904ae 0x1ccc0df42f18e02 0x21410b42f98ed2) (w 0xbaa10bc5ff02aa 0x85c43c8129155a 0xfc3ff85ff0fea 0x341a01ec0a3007a)))) (q (q (q (w 0xc72051c38d07c6 0x1a0469842eb85fa 0x109c31e83c50be6 0x147c29189011192) (w 0x45c3fe43138d1e 0xf5e08b8a028783 0x28f226dc4db1a4d 0x9ec1f542f585ea)) (q (w 0x35022dec3950642 0xb446c785a3067a 0x19ec25c45d98ad6 0x6420046738ad6) (w 0x108c20f847f002a 0x59403682f08cfb 0x16d2384c0fd0206 0x15f45c44717837a))) (q (q (w 0x4d40af82f08e67 0x268a178c0fd0206 0x21e449c843b0cfe 0x17fc14587538bfe) (w 0x1da601e80fb0517 0xf1411c831907c9 0x204468f82db0e12 0x287c4a747b39062)) (q (w 0x174402282251542 0x1ecc3e347d589ca 0x3ec49c84f510f2 0x5425387d48f67) (w 0x104c20d84f30f66 0x3ec34785151272 0xf42b980fd0206 0x2a623b4c76906e6))))) (q (q (q (q (w 0x1ece2718919146e 0x92438080690fc6 0x40c07d806702ca 0x2084446857301fa) (w 0x1f8c04a87b28fab 0x3ec3ea816d037a 0x223417888210ae6 0x196a3d9c03d007e)) (q (w 0x1b7c6d68cf9090e 0xf9418983c9078e 0x8dc18c81d70412 0x210416d87090472) (w 0x219c17887b306e6 0xf401f8769111a 0xd5c4c18b3685e3 0x294c46f43138d1e))) (q (q (w 0xbc401e80fb0626 0x17ac2fb8afa8627 0x128c69384c30992 0x23cc0ce81a10a8e) (w 0xee42b9826b009e 0x3ec01f83130d1e 0x2d3a027c2f1007a 0x6846eb88cd0f52)) (q (w 0x1bbc02743138772 0x60c3e1404f85e2 0x130e0988aba85e3 0x1d4a2a3c1351549) (w 0xfc42a881501f6 0x8940aa894e8ea7 0x1d4c1b988791272 0xfc42a803d01f6)))) (q (q (q (w 0x36423a9c04f102a 0x1bbc13586d30626 0xc4e07d85790772 0xfc40a8855007a) (w 0x2632027c753009e 0x1d4e2bc86ad09e6 0x13d4279847f0805 0x10cc21d841b0826)) (q (w 0x17ec22d845d0a1e 0x2a740e784048ed3 0x112433f84f50bde 0x1da42878515006a) (w 0x13a224c6870bf6 0xf1c5f9404f8d36 0x623b4c3eb07ce 0x13b428f47b38312))) (q (q (w 0xc1c00a47d58afe 0x315c2798413119b 0x3ec46ac8790a1e 0x1ffc2b587f5007a) (w 0x207201ec03f009e 0x13e36785a30c3a 0x1f02122c35d0489 0x20763df81dd14a6)) (q (w 0x166a46cc11f0079 0xb7c3ed48db8992 0x4fc62c48f385b6 0x399c3df491386ba) (w 0x5cc0338cd9103a 0x5ca40ec93909ea 0x51462b881d006a 0x1dc646c803d0ee2))))))) (q (q (q (q (q (q (w 0x268240ec4cb00c9 0x15f45608b551332 0x1f1c66d86ef06b2 0x10fc40e85f29233) (w 0x8940418413002a 0x37bc48c481d8d1e 0x315c2b5868f103a 0x24e427984f50cfe)) (q (w 0x1dc401e88d9028a 0xf401f89348ee3 0x336440a8878903b 0x5143b8803d103a) (w 0x2bc0684771807a 0x23660ee85ba903b 0x77443b8a290641 0x1f663d487d89233))) (q (q (w 0x642122c1450489 0x5cc07d896707be 0x7744c0823900ce 0x2da0c8c2db072a) (w 0xa642d5843b0bee 0x91442081911112 0x174444681450ae6 0x336417840b7807e)) (q (w 0xbe0a2802f033a 0xfc2b9838d016e 0x5c404687c2816f 0xbec18e80fb1046) (w 0x6461ae89131a22 0x9164b986191301 0xa64699804510f9 0xd42e642f181f6)))) (q (q (q (w 0xc3402787c30d9a 0x4040ea889b19b2 0x19c1d682390442 0x22341788173005e) (w 0x91444485ab1042 0x5140c8884105b6 0xf242b9803f0d1e 0x210416d83e5078a)) (q (w 0x21540a280b70322 0xbe01f803d0ee2 0x1bbc41083591279 0xdb2027c38d007e) (w 0x361205bc03f1042 0xc8411c80fb00ce 0x22242fb83f88203 0x27c4567810103ba))) (q (q (w 0x13c377882106b2 0x215401e80b71082 0x1dc40178867007e 0xbfc5c1402f807e) (w 0x13cc286404f8642 0x940f440b78ac6 0x19d43418344804b 0x34e03380d28203)) (q (w 0x74c23f84f30d09 0xee46c6419183a2 0xbc620489aa848b 0x144a1b6c67b0a19) (w 0x344a1fcc5cd17fe 0xd4c6358c570082 0x143230cc125060a 0x11fc00a86cd8802))))) (q (q (q (q (w 0x19ec0918113067a 0x14dc46f85a3106e 0x3ec04341138ad6 0x10fc2f940878eae) (w 0x1662111c64b0446 0x363c089453789ae 0x1a2c49041138ad6 0x1dc623f84048c97)) (q (w 0xdfc33d8a35002a 0x15ac33e8d0f155a 0x20de05c84cc9047 0x3192162c2c507d1) (w 0x37bc287817309ea 0x244c44285149227 0x47c2bc8def110b 0xb161e482c49227))) (q (q (w 0x246e11c8a0b0465 0x28e235bc3bf0d6d 0x2efa490c93716a2 0x19943ce493d8d42) (w 0xdb4369479d9472 0x29ac714865e86db 0x98c3bb46d38c7e 0x28e449e8a6a84c7)) (q (w 0x8443a58776927b 0x24dc21582a51242 0x1d2e31f8b471496 0x7744b9804f10ed) (w 0x15e44ea88bc809f 0x21de0398b088eef 0x23b24aac0731401 0x2f82320c6410852)))) (q (q (q (w 0x25d62bc812b077e 0x11cc49b82a51241 0x147c0288e049243 0x47c28a497d8a3a) (w 0x2b2a4ccc4191327 0x109c50b80d70566 0x5b429080fb00ce 0xace26c80b502d2)) (q (w 0x17c226cc67f0b99 0x18fc6d3499b844a 0x25c302845c9343 0x146433749a38832) (w 0x275633f898e9383 0x27ae08180fd0e09 0x2806302841908ad 0x86405481190fa5))) (q (q (w 0xa6c1a88343128e 0x280c46086c69407 0x1d9a363c29b06a2 0x248431f87731b4e) (w 0x280e30289768ee7 0x33a420c831708b1 0x15bc0e68931012e 0x544ea8b44862f)) (q (w 0x2dc22c84bb0886 0x24c620c80971346 0x1c8a4d1c00f0809 0x2f3405447239182) (w 0xa6c1a882150432 0xc5c0fa803c8153 0x2b741fc43178ade 0x1aac169826287f3)))))) (q (q (q (q (q (w 0x28e449e8921041a 0x2d1c422426388e6 0x275672b87109243 0x13541f580c30471) (w 0x1f243d082850506 0x33e424387190ece 0x18fc16d8da714d6 0x93e12789669417)) (q (w 0x8024b3c97510b5 0x20444894a1f8072 0x28c62be859c9453 0x15ac4228a358e96) (w 0x208a51bc83d0dde 0x28dc20c80b71b1e 0x28de2b5883d0dde 0x5043d088b909a9))) (q (q (w 0x188c31087930ece 0x83a51ec65b0cbe 0x114c2cd83070826 0x369c51e88f309c6) (w 0x1904490863f084e 0x21243498609108a 0x28a451b87f70ad6 0x1b54575883a841f)) (q (w 0x19fc33d8a730b9a 0xc1c299492181f6 0x338405b89210c62 0x15ac10784190972) (w 0x2fb41bd89c0841f 0x188438887730d56 0x2d1c5258da70c46 0x19042d3863f1836)))) (q (q (q (w 0x1e8432a823886f7 0x1c643e487670506 0x369c535865f090e 0x44c2ec46558c7e) (w 0xdd402788508227 0x369c388861917da 0x18847258b471496 0x21ac31f8c1b0c46)) (q (w 0x44c377886f0ff6 0x18844ea4113807e 0x2d1c5258da70c46 0xb6c2eb863f14d6) (w 0x47c44245d9841e 0x17644018def1052 0x44e2b5820f0226 0x18fc49e8ccf0cbd))) (q (q (w 0x5ac28d82628bb3 0x176460d822f0c1a 0x83c31f8b471496 0x44c46f80fb0ad6) (w 0x19546498ad4845f 0x83c35a822f1146 0x21aa117c1130ad6 0x8bc377886f06f6)) (q (w 0x164229422f841e 0x369c51e405988ba 0x44c2eb86410c7e 0x282c107822f05b6) (w 0x83c35a822f0bae 0x19ac23e85d88227 0x1adc31f8321063a 0x3ec20c836d071a))))) (q (q (q (q (w 0x1fea117c56b19c2 0x106411786ef1326 0x10a43b942638ad6 0x15f45a4851d0902) (w 0x1f7c271859b060e 0x1bbc437865505ba 0x16bc35a8263045e 0x12e42728419016e)) (q (w 0xa3c5ff422f8ad6 0x29ac30e85cd0daa 0x98e16d84190622 0x18c43c485e90da9) (w 0x2b6422a8435002a 0x37bc67187fd0106 0x19fc33d8419016e 0xa3e2b584b909ea))) (q (q (w 0x98c14788071415 0x19ec67085af0d6a 0x8bc2b584b90cfe 0xa3e0aa834c84c7) (w 0x18f421a858d106d 0x175c16d865486f7 0x44c2d7822f04c6 0x216a089c6b5041e)) (q (w 0x237c07d87570b8a 0x22842b588470dde 0x10d4181420f8226 0x13cc2098ad90982) (w 0x20b449c8c5710f2 0x1c24127422f823e 0x7744eb823900da 0x20144b382db17a6)))) (q (q (q (w 0x2284107886d045e 0x22ac42386930c12 0x1bbc122420f8226 0x15ac10784b90cf6) (w 0x9162b58998845f 0x10141ec8155068d 0xc441b9837f074e 0x19ec33a882d0d26)) (q (w 0x15ac25c84f50d06 0x44c117820f048a 0xc0c56c837a848b 0x187431884050cb6) (w 0x91442d8a73025a 0x13d4117886d05b6 0x106425c8ce1016e 0x211c416856b041e))) (q (q (w 0xbfc37c41138226 0x1b74108866f0e8e 0x8a451a420f8c2e 0x2f42117c6ef0ad6) (w 0x8bc6c782d114e2 0x8be089856b0dde 0x19646ce862102fd 0x15f42158e5b02ff)) (q (w 0x1d2c5a38a4b1b4e 0x21ac2b586410c7e 0x44c114822f10de 0xaec0f187f8845f) (w 0xf1c1e486c71b8a 0x9164038229078a 0x133c1228d19126d 0x292c6d3842b02fe)))))))) (q (q (q (q (q (q (w 0x15ac1148b470c82 0x5fe31f85a7100e 0x1c54122c2d714d5 0x292c6d3842b1b8a) (w 0xf1c31f8b470c82 0x5fc401424f8792 0x5fe1178113026e 0x31045de81331b71)) (q (w 0x2ecc4a8895d0c92 0x2ec44a88c3f0dce 0x3f4081870084c7 0x4d421585228577) (w 0xdee2778d6685a3 0x10ac0f28519041d 0x2d1c5258b871762 0x83e2d3863f049e))) (q (q (w 0x310451e8b951b89 0x2fb421586670c26 0x18fc5a388d71496 0x83c13185810afe) (w 0x53c3de420f8452 0xd4414d83431182 0xf14127885d01b6 0x2e54404424f8452)) (q (w 0x2fb42158613147a 0x2d1c46b8da71496 0x83c127863f0c82 0xacc326420f8452) (w 0x2a34334857d0a36 0x1f9c2ee85e108e6 0xb0c16b82df1b8a 0x18fc451882907d6)))) (q (q (q (w 0x64a127c3c9078e 0x133c32680d50992 0x197c1728a8d0166 0x93c0de83e10fce) (w 0x8a41c683ad042a 0x64e1e2863f1052 0xc840b7802110f5 0x29ac1ee83e105ae)) (q (w 0x1ddc45e80fb0c3a 0x8640aa889b0792 0x64c01d83d70f82 0x5fc107856b1146) (w 0xee1e28113045e 0x22e42be88c70fcd 0x1fb42b5803b126e 0x8bc089820f0c7e))) (q (q (w 0x1c8c1a1403b82fe 0x309c14d80a90db2 0x83c414803b10b2 0x44c114822f02fe) (w 0x145c30289308077 0x29aa054c1130076 0x1d1c16b87670c52 0x35020bfc2111b8a)) (q (w 0x2dc33f898f060e 0x15ac20c86050972 0x2a601d81130152 0x64e25c867f1405) (w 0x1bbc1ab8a310f39 0x864147420f8ad6 0x7c40fb87c71642 0x64c33a868309ea))))) (q (q (q (q (w 0x15ac10788190972 0x9620c9c1130076 0xf7436941f185fa 0x7c437f8ddd0f8a) (w 0xe540308a6a841f 0x235c107806185ae 0x5fc2ee866b0cc6 0x602107c63f03e2)) (q (w 0x3a418e86f706f2 0x3a600182ff01fa 0x95c165869f0e49 0x133c20c88128303) (w 0x3a40c0820f16b6 0x240421384290a32 0x1fb411485af1466 0x83a074c63f1b4e))) (q (q (w 0x10a428d81811762 0x5fa107c63f1b4e 0x235c2c0822f8792 0x176c33186111252) (w 0x4cc0f8820f0bc2 0x18fc3f68da701d2 0xec2d782290d6a 0x3a605481930226)) (q (w 0x4ac3ee84e31401 0x5a42138067037a 0x7c607d8a3302d6 0x11cc5d88bb302fd) (w 0x369c214851b0302 0xf1c117417f8c7e 0x184449488d70b02 0x5fc2f085db0cc6)))) (q (q (q (w 0x1fb46d38ce103e2 0x8a435a80e90c7e 0x44c01d856b0b5e 0x244a01dc0a90326) (w 0x2a601d8805105a 0xec089882d0745 0x13cc209801481d3 0x5fe43c893918ae)) (q (w 0x23840d1857d12b9 0x5a446287e90962 0x554022882d1156 0xabc09981e68303) (w 0x12343e880450302 0x2ab40bf80fb0252 0x20b44558113060e 0x3a443688a10ad6))) (q (q (w 0x2352054c03b0152 0x20b4054885b0256 0x52054c03b0ad6 0x2dc33f8405131e) (w 0x12e4183837f155a 0x20b408984190c0a 0xee01d80a90ad6 0xea054c50b0741)) (q (w 0x3ec46f40e9805e 0xcc2089c56b0eae 0x3a20bfc6d51616 0xa9c109418192ea) (w 0x68e112828e8327 0x3a40c0812b0515 0x10ec22941818076 0x2dc08c840515b2)))))) (q (q (q (q (w 0x7fc2b58c3b0972 0x171c18b863301d2 0x15bc20c85f7039a 0xee01d81810b56) (w 0x1a0c45e849b02fd 0x2de5a185150cf6 0x228a074cc8f0c71 0x13c4293411991b2)) (q (w 0x6060ac852882ff 0x1eea0f3c6f10c95 0x119c2c183cb0ef6 0x7c6234825f04c2) (w 0x2264348815917c9 0x83c06d834c841f 0xf140f885d71092 0x184c0ac86e31762))) (q (q (w 0x162c44c86910c1e 0x25e428240db9132 0x83e16d865a83e3 0x216a109c5fb0bd5) (w 0x1634544422f886e 0x9660a6834c849f 0x97e33886771529 0x1982130c55f0b39)) (q (w 0xec434426385be 0xd5c4a3428b90ce 0x19b417f817c851f 0x215401f885682fb) (w 0xec01f87c28537 0x209401f8820855f 0x1ab42af8c9c8567 0x187413543178dde)))) (q (q (w 0xde644581dd1732 0xdfe59b834f1365 0x2154587803b10c1 0x119e377890e87af) (w 0x2e841a783b30ec5 0xfec161865488d3 0x210444685af0d6a 0x1b8c1e283b9166e)) (q (w 0x19cc3ff888b1536 0x1a843778469007a 0xde444443fb88ce 0xf5c01e8b371082) (w 0xf6c37783fb06fe 0x6f3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,140750441750690),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,1135026966690889852),(18,10773348923201055662093),(20,722987208043732520057752944644),(21,869298094524063793),(23,139103724535895),(29,139102516093015),(30,1139537711398584407),(31,16979255381),(39,30528476340580330452099078),(44,127557309071495),(47,101166278189191),(48,463906499304243245),(49,131404995559591),(59,549499082285498428),(61,995408781038223412),(64,1819522976048488501),(67,633901773084911521682879324201),(73,91816603738182),(76,574467049676703749769207529604),(81,76473782453498052925169697),(84,307041170003677785039921643566),(86,92914571714612),(88,8187789359),(91,76472970796831935483519124),(93,113812205592726),(100,247613700556247612757293187076),(103,792729751416569992),(105,7674638247921714298889),(109,876630),(110,999894786331918486),(111,14899929301),(112,722987208043732522256977526788),(114,58337681387911867599700123),(116,77380587575316033448673452),(123,619039843447665090482360778939),(124,9113637413006729183379),(128,116011228922022),(133,981897982156111924),(134,3099287203109908037636),(137,77380587534775384021573673),(140,8412201745201760739369),(155,1384601),(158,67074571862063),(160,1819512527936544812),(161,1134991228871409788),(164,14631444613),(176,101167217795220),(190,30226281707103378114510854),(191,1108007568553976006),(192,14899929286),(196,1126021967399051411),(197,120406590775440),(199,698140965102223493),(200,9224480039474923405475),(201,1324119320187691014),(209,1108012514678292615),(210,860289795288826018),(211,113812205387921),(213,127008962502825),(221,1121522214585303173),(225,4538191810746502094868),(226,16913375373),(227,136901949825159),(228,1121518367436087446),(229,1071984270167023791),(243,2040001),(244,10773348923201055662084),(245,10773348927599370608644),(248,414377898989232148),(254,2662693),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(261,138553096544380),(263,60480387817513),(264,1324083581899038726),(265,9187586565073077551302),(267,15503532167),(273,9076838540037728886919),(275,1035923583082487942),(277,37480611523167832051925012),(279,968383333372051508),(285,563006585048571945),(287,262470492037476331143924383783),(289,99517145055293),(290,59380540645421),(291,120958896783493),(292,1819512527936462880),(295,14765645969),(300,9076766462650535428249),(301,136349576364152),(303,135802438254779),(304,140754468716763),(305,59378997141521),(309,16980476097),(312,60480052314174),(313,76171587928187214358814888),(314,127008962363561),(315,102266259734690),(325,9335016377178527531072),(327,869299193432580246),(330,16711983288),(332,84122639843412),(333,1139528367697461300),(343,9334710100518767632471),(344,1139532215988371540),(345,139102583947427),(346,1107986675551035542),(349,1823986987821080582),(352,9335183041157240832120),(354,35737282355232),(355,626467786025566774630070681732),(360,463922444504342535),(362,292766964148019217),(373,32989308690452),(376,887268506998317097),(378,616568497062355384218412236966),(379,74357461319990176701071526),(380,32039854985043495440547856),(384,309517049787042102961060036652),(385,1035947774888738918),(387,1802447),(393,1139527816666431509),(395,16980336833),(404,283753167957860360),(414,1153060607123661005),(416,68176097026096),(417,104465954029718),(421,101167217877125),(433,9187307307807158878372),(435,7248150575),(436,140754199945385),(438,9445872497405590012092),(443,8188166191),(444,76472380379396346875666516),(445,51682885181459),(446,1153043565163176081),(451,1108009767241474203),(452,68727664451629),(453,139104932782264),(464,37480611392548597437677612),(465,139101174309026),(466,106115557081250),(467,9335178527112722497698),(468,103915996954786),(470,139100905914530),(480,7859123705255805616180),(481,67627347927078),(486,136354274590840),(502,140754200355009),(504,3726688205987186515988),(508,39216871107069651019518920144669016232),(510,1117012568382251128),(512,887298196832829572),(513,896305396087570564),(514,950348591616016516),(515,124804368744580),(523,1044949476517675141),(530,8560316187478465282246),(545,1035945575865442438),(547,136354408792184),(548,9187519001181854236820),(549,563017029469773901),(561,125906229338245),(563,16980590785),(565,1837526928123871308),(567,923326993851793540),(569,6912983078),(570,932334193106534532),(572,1040435979473961110),(573,986377388634980484),(575,119860593524899),(582,454899300049461268),(584,136903627784342),(596,7248404551),(600,95119098388615),(601,4058707082415199346758),(603,968383332164452484),(604,125908847075538),(608,1044949476048052359),(609,101159297933335),(620,1062975420302393508),(621,8043735294171023548500),(638,981902380739747986),(640,8255234118),(645,55531914371117),(658,262474420123940274566078980100),(660,122060220711062),(663,14430101654),(665,981897982156013608),(667,140752388325583),(668,52232909922324),(672,9076816019291618558130),(675,391835709717291015),(676,999917327125627030),(684,37480611536681379847323724),(691,1116976830026424440),(695,127008962683044),(701,139103590523025),(724,37480611406061045989883941),(726,15436906723),(728,55529900974116),(729,35738289143849),(730,35738154696721),(734,292763115857379348),(735,9076843046387410321519),(736,139104932765880),(745,1112516666678870180),(746,9076870067983295602854),(747,7181180969),(753,4612176960270029504558),(754,12349284500),(760,1071984270166769830),(773,37480611406061045989883948),(778,37480611406062145702838309),(779,56631426015279),(781,43984559145005),(790,1107986675550830740),(791,13429788191944442740780),(797,138554371571884),(800,56631627538511),(805,17181909185),(806,16040902862),(807,16040706222),(811,6375989296),(830,1031444175731146949),(844,14832746643),(845,16980582631),(857,138555311210682),(859,139100905013300),(860,4612240016713468903485),(866,68726725247036),(868,3984974150964888338448),(869,9335047913926496157736),(870,66498779337624996866474116),(872,609120302651991739086420516884),(884,140754200477925),(886,7248404528),(890,213856219611140),(891,722987208486467894123423760388),(892,216055242866692),(893,218254266122244),(894,140754200363201),(895,1751958533056086060),(896,222652312633348),(897,3318039),(898,224851335888900),(899,7748447747163028619411),(901,3318025),(902,17181941982),(903,3318029),(905,3318031),(906,4021845121114304888878),(907,35738154639377),(908,5839134799),(909,1040457421158686884),(910,14905446628856040955950),(912,2875671),(914,7248289839),(915,3350807),(916,262473513614020486333089488900),(917,8560325195776425787526),(918,68726725271643),(921,140752253493343),(922,3318049),(923,59378997141545),(925,3219749),(926,3252517),(927,12818792551),(929,92915846799445),(930,32040297616812779986280454),(932,3252519),(935,1117012568382750840),(936,1769972931565568044),(937,139103120875733),(938,1783483730447679532),(939,77380587498685011130130452),(940,1819512527466643500),(941,1842030525603495980),(943,9298203974171406991556),(944,3136216737647807332357),(946,1751958535203831884),(947,1769972933713313868),(948,14905446628855973748768),(951,262462935697620342260434788358),(952,65894242622850078675615876),(954,74356280539201229489848452),(958,115458788458643),(959,138548599619708),(960,3252549),(961,1783483730447704105),(962,3318085),(966,3252551),(967,3318087),(969,1824016129241759820),(970,218259904036963),(971,1783483732595425356),(972,224307217989731),(973,222108194734179),(974,101161982738519),(975,76473819184912146277613718),(977,4612176961917619044372),(978,3318097),(980,106115691282594),(981,9076843046387410583687),(982,14610384314611744284750),(983,3318109),(985,9224371956932157210771),(987,3318111),(988,9445872501801690243240),(990,80273342496875),(991,756685010740740136),(992,1026900988382969956),(993,954843394345042004),(995,864771401797632064),(996,37480722248671019093557292),(998,1134987379439861884),(999,963850593599782998),(1000,1035908187637710950),(1001,684627416702812184),(1002,6107619350),(1003,127008022667411),(1004,8523265057948509159574),(1008,103912238432364),(1014,495452589698260999),(1017,9224493560170953719986),(1022,810728206269186100),(1031,76170886956420413016080517),(1035,139102651064468),(1037,69521167673649961417113753),(1038,936828446482432135),(1039,68726255288356),(1041,9445872502353728020686),(1043,68726255427661),(1045,950360688592978068),(1047,127008962699433),(1049,1117019159613341790),(1055,486444288650321940),(1061,382835107800752147),(1065,864775251229179968),(1071,391835709247488007),(1074,8449568142649491169340),(1080,495439943838457917),(1083,15089828488003660734473),(1084,1139527814585942150),(1085,262461424171356899302904479748),(1086,262461424171356899304313880582),(1087,68915560935102388437680265),(1088,1117012568181407864),(1089,1116972980930379896),(1095,14905446644799228035116),(1101,138001461330070),(1106,114362363207689),(1110,7121289988698641997972),(1114,216195324652494865),(1116,35738288857105),(1119,1107989974287294614),(1120,104465954054279),(1121,8389378110),(1123,14899970193),(1124,6308913214),(1125,144128933447737351),(1126,120960910459015),(1127,382838957635182617),(1128,106115020243097),(1129,131401304367238),(1131,8188125246),(1133,131406405173455),(1134,138003474981012),(1135,1153060608130326676),(1136,999893686149103761),(1137,103366240919692),(1138,954847243776589908),(1139,141303955292224),(1140,32039854985043497118449708),(1141,1117013667827253368),(1142,60480052568134),(1143,1580821749363753036),(1144,140754199969961),(1145,92368640942129),(1146,101709120864280),(1147,9076843046387410722982),(1148,968378385838784662),(1149,11812348037),(1150,8389509214),(1151,135254360342678),(1153,16980025497),(1154,14295908557),(1155,37783433345942191002468412),(1156,8389509182),(1157,16980582593),(1158,14899929223),(1160,1112492474403037332),(1161,139102516428953),(1162,120960574922900),(1163,66496491662127333733630085),(1164,8117526714682196795433),(1165,10847144908894574551076),(1166,140754200223937),(1167,184661330094096401),(1169,103366442524819),(1170,959370087072440467),(1171,117108257243272),(1173,1116976830361927800),(1174,1044962122311188646),(1175,14905446644799228059701),(1177,3252503),(1178,84122639433780),(1179,6912983102),(1180,139102516822164),(1181,101715093651496),(1183,29139474219027),(1184,14430126215),(1185,1071984270166769833),(1186,139100570427540),(1187,855785096015585430),(1188,1108003719122149526),(1189,1044961022799421573),(1190,14430027926),(1191,116010826121366),(1192,6308741171),(1193,9335052421375286984858),(1194,238713322386694149),(1195,46733808001044),(1196,127008962322565),(1197,9298203974172413624516),(1199,84122774044758),(1200,968375086901149846),(1201,118209849352342),(1202,869298644079460514),(1204,14295867540),(1205,84122707067025),(1206,8389361724),(1207,8389492796),(1208,136901613223960),(1209,454896551270432809),(1211,1044961022799683748),(1213,9076843046387410387110),(1214,262474119405294048980687765580),(1215,112163542253718),(1216,454892702644117542),(1217,135252883734691),(1218,32040223973969267557703684),(1219,17181687901),(1220,101167217803412),(1221,16980336855),(1222,1126021967399051474),(1223,1139538264443338957),(1224,104466155225230),(1226,463926291520200745),(1227,68726255394893),(1229,1071984270166769799),(1230,1044949475913769093),(1231,139100570427539),(1232,6912958551),(1233,65894242622850079749456006),(1234,139100570427525),(1235,8389492828),(1236,9335160511064878760114),(1237,486444289657053225),(1238,562985691106377760),(1239,68727664549933),(1240,562985691106320416),(1242,70126147164337935236415580),(1243,414377898519330841),(1244,9445602263833815408807),(1245,68726725025851),(1246,71335183677961894102442152),(1247,95669055668379),(1249,563017029805252677),(1250,103366442524836),(1251,120958897053836),(1252,125906430894253),(1253,136901345706132),(1254,423386199231766535),(1255,4612100396326712680473),(1256,869296994543485073),(1257,1026919682362613909),(1259,454899300049428518),(1260,136901815607429),(1261,828761849185280148),(1262,382835108740366361),(1263,106113140965524),(1264,136901815607460),(1265,136901949825174),(1266,9335097462319832473764),(1267,108307600261140),(1268,414379000178581529),(1269,1842001386330562566),(1270,68727664844892),(1271,8389435484),(1272,1139516820946174097),(1273,9076798001592627675286),(1274,3910998008641085620268),(1275,76169005046208986663125116),(1276,990909028627521669),(1277,1121513967375269952),(1278,8560320698775009263749),(1279,1328606425530335248),(1282,936845491127328910),(1283,68725651243059),(1284,563000534983155732),(1286,1126035161941188755),(1287,633901772789642017670159417494),(1288,1745043),(1289,14295416979),(1290,120960977436820),(1291,9335043388883439091857),(1292,16712007833),(1293,113260906021007),(1294,292756517445337105),(1295,810742502202318989),(1296,6308732987),(1297,8188051503),(1298,14765711568),(1299,1044961022799618212),(1301,15905701936),(1302,1044949475913932933),(1303,59380406312996),(1308,8188125278),(1309,136905708019896),(1311,135254628819142),(1312,14430027923),(1313,563009333827960868),(1314,136903627546759),(1315,122406875367138913148878854),(1316,7859141737249454276770),(1317,60480052568102),(1318,136905708314808),(1319,69521019982594984262156422),(1320,139104933036264),(1322,16040648878),(1323,4095641104608263618604),(1324,88859811093664354722439204),(1325,16711999672),(1326,9445872501804106473676),(1327,4612176960270029594628),(1328,1062975421309026341),(1329,6913040422),(1330,292768063391211537),(1331,828761849185116293),(1332,6913015878),(1333,7248601136),(1335,17181671629),(1336,17181941965),(1338,17181630672),(1339,118209849352345),(1340,17181573325),(1341,17181688027),(1342,17181663447),(1343,12349284485),(1344,68727664844860),(1345,101165338640517),(1346,117111142907997),(1347,136904701681848),(1351,66498779220541854063067284),(1352,37480722248671019294900268),(1353,139104999710908),(1354,1126004373065261234),(1355,846777897163235461),(1356,9335043388884110295188),(1357,126458065182804),(1358,9076843046387410083975),(1359,106115020120188),(1360,3763487110841554223108),(1361,8781690634858913120422),(1363,8449626707038779580580),(1364,9076626844463137890439),(1365,96766755192968),(1366,16980287635),(1367,15503335559),(1368,8449437547608159715461),(1369,140754468372532),(1370,1040435979876712623),(1371,1040435979876737174),(1372,1044962121102721159),(1374,8043748802220791185540),(1375,122058140147862),(1377,990895283188695173),(1378,56631627399206),(1379,1139531664621265005),(1380,864788446912512165),(1382,1134986279256465449),(1384,792725353370058887),(1385,60477233561645),(1387,9150242661430939549736),(1388,14631444615),(1389,959382179284066437),(1391,864770297587703849),(1392,126455917699124),(1393,1130533264211607716),(1394,77380587570812985120686244),(1395,563017030409134125),(1396,2039977),(1398,6789217068525546537093),(1399,63777626147688221615734916),(1400,52232171544624),(1401,810732055700734004),(1403,22542404493329),(1404,563005482785480745),(1406,846777897163571333),(1407,139104932765889),(1408,1747442840008957956),(1409,35738154770464),(1410,8412706192894945697940),(1411,270245118056177705),(1414,382843355748802580),(1416,990909029164556421),(1417,91820294275113),(1419,125906699329705),(1421,7822234720708013883476),(1422,1130538760830238870),(1423,876592),(1424,12819202210),(1425,14429888659),(1426,387322213545590788),(1427,106115490029744),(1428,1761427),(1429,14429986997),(1430,10847149441632870662150),(1431,8560320698775479427205),(1433,1139547059461750848),(1434,106115490029732),(1436,75319768064036),(1437,56631425687559),(1438,120960574963893),(1439,1026918033095172228),(1440,9261373528722122129470),(1443,6913040454),(1444,981897982156210240),(1445,454907547460436005),(1447,633901772789642017670159417489),(1449,932341889620869256),(1450,135252279582870),(1451,88859811116179601865359365),(1452,1107991623957389462),(1453,876624),(1454,454892702778163205),(1456,68726255534148),(1458,8389435452),(1459,1135032464650698812),(1460,32038895677780574549164076),(1461,120960709206197),(1462,8389484636),(1463,118211393142934),(1464,68725651243067),(1465,549493036447842323),(1466,8187682863),(1468,139101174407316),(1469,81915763957768),(1470,103366241058964),(1471,3911115112128344326160),(1472,127008492937429),(1473,3099395315889445421062),(1475,7181475876),(1477,2535603289865899420823979385372718),(1480,463893304023654407),(1483,382828510462550021),(1484,59380540940324),(1486,1459212464192790532),(1487,59380540940356),(1488,139101174407332),(1489,55531578957860),(1491,1108003718585270438),(1492,118210252128422),(1493,120960709206164),(1496,876638),(1497,6308765755),(1498,869295895300309140),(1501,130857387729111),(1502,56631627014151),(1504,68723839295520),(1505,4501496501875354517541),(1507,108312969494662),(1508,9076667380160198443158),(1511,22542538678277),(1512,1026940575633997924),(1513,454889953395154949),(1514,127008023158934),(1515,968380035508904086),(1516,81915763957782),(1517,90712930852872),(1518,14966300734),(1519,990909030104334517),(1521,990904630581239956),(1522,1108007568553697430),(1523,5476443726140886613743508215889926),(1526,7382483003),(1527,1040435979675181206),(1530,981902380337037398),(1531,14295769269),(1533,104465954029703),(1536,1044962121573073032),(1537,936845489248256133),(1538,9187505472788638302376),(1539,117112082825397),(1540,91812442480648),(1542,486444291670548557),(1543,127557107327109),(1544,5132058759699407531524040141357188),(1545,127557309087877),(1546,959382182505652371),(1547,8389451838),(1549,59380540940329),(1550,8523395679379461947524),(1551,815235105438089240),(1552,68726389776432),(1553,26391030702085),(1554,16040730798),(1555,1026922432013565992),(1556,3800484178484821090336),(1557,1468220762757849127),(1559,56631426162767),(1564,563017030878896181),(1569,17181688015),(1570,2097359),(1572,8389451870),(1574,1035950524204638342),(1575,68726859538480),(1578,68726724976693),(1581,9076626844463339307143),(1582,1108007568553951385),(1583,855785096015429767),(1586,7785255666367503343748),(1587,1040435979876712617),(1588,3689691126247949647876),(1590,74357719601440899886153894),(1591,756688860038086696),(1592,1121526065091354820),(1593,92369111253032),(1595,1121523316177813639),(1596,2535568627544799430176281404489772),(1600,9224480048822248685746),(1601,1035925232349929606),(1602,1153060608667197628),(1603,999903582089298055),(1604,936844939492425864),(1605,1031425481885761669),(1606,60478508769297),(1607,1153060606586691772),(1608,1004423673317326988),(1609,17181671569),(1610,563005483121025065),(1611,1135008823070654488),(1612,136904097628353),(1613,120960574963845),(1616,14765695109),(1618,14765711567),(1619,68727664918605),(1620,1071984270167023831),(1621,84122707067013),(1622,1040449725517054102),(1623,125908377288852),(1624,70126147164355531113824388),(1626,1044962121572974728),(1627,70125593703468927250366550),(1628,1062977070777933988),(1629,140754200363223),(1630,47833453633555),(1631,140754200355045),(1632,117112082899092),(1633,68723839320109),(1635,117111747281044),(1636,441403896880578610),(1637,101165338640519),(1638,1121518367436087431),(1641,139102651064525),(1643,14430101639),(1645,139103120883905),(1646,1761415),(1647,14899970253),(1648,125908847075476),(1650,120960574455955),(1655,609133602644441524198700105860),(1657,14899871949),(1658,1126021967331868826),(1660,60478508769321),(1661,309517049676330112222369390638),(1662,1108007568822427798),(1663,135254628819094),(1664,70126147096801536703266948),(1665,14295793812),(1666,12349284487),(1669,968378385436033174),(1670,68726255263797),(1671,139102516822212),(1673,7859141737249454194841),(1675,105561505751093),(1676,14765654111),(1677,16711983257),(1678,101166412406934),(1679,135252682408099),(1681,103366241099924),(1683,981901280825409620),(1688,1040435979876712614),(1689,292763115857453076),(1691,887308094182588581),(1692,10847149439983603220486),(1694,959367887847833764),(1698,15503941847),(1699,68725315878991),(1702,828746454143238289),(1704,122060220711065),(1705,15235457229),(1706,563000534513369133),(1709,1044961021927252132),(1710,14966276199),(1711,828761847507370120),(1712,25390246427772384673071110),(1716,16712007849),(1718,1108003719927611545),(1719,14832083004),(1723,55531914502212),(1725,490917101146767368),(1726,101166815166614),(1727,101166815191190),(1728,1067480668794552456),(1733,16980582553),(1735,17181671631),(1739,71335183677961894102401192),(1740,139105000063164),(1742,5369094183),(1743,3984951630216428855321),(1744,563005484463202345),(1746,262470492037476330044412796974),(1747,7382720599),(1750,32040039493016630860300332),(1752,68725651284021),(1757,16711999641),(1760,1475820599486753849348),(1762,32038674249289998237229062),(1764,32039854985043494433767428),(1765,60480052158502),(1766,14899929235),(1767,454892702778335252),(1771,130306893258900),(1772,968389931314954393),(1773,3911128627875431432268),(1774,247606143699950350403966746630),(1776,8707908163811694452869),(1777,98967322140813),(1778,8188166223),(1780,103366241099940),(1783,120960574496901),(1784,990909029970133125),(1785,71335072983970160288530573),(1786,8389255239),(1788,1062976521022226645),(1790,17181688021),(1793,1139536062198382740),(1794,32040297760945562395926534),(1798,382835107062530056),(1800,136904567349432),(1803,7342691439533838475398),(1804,32040223973969267557703701),(1805,32038895664263178060308496),(1806,1062975421309165732),(1809,103908211294240),(1815,139102651064516),(1816,139102651064453),(1818,12349284488),(1820,68726725238869),(1821,1112492474403037348),(1823,68725584339012),(1824,6308741167),(1825,17180631121),(1828,454917444138770437),(1833,382843355748802585),(1835,7382507579),(1837,14899970129),(1838,68726792265790),(1839,122060555534384),(1841,9335115471767988977758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac4858d8f0581 0x1bbc23383790076 0xec57f88348583 0x2a4a160c2c11042) (w 0xbcc4dc83450ce2 0x1bbc0fd87a907ee 0x27c45d083050766 0x1ee435a8a9f069e)) (q (w 0x149a1bcc6ef069e 0x363c23f437f8862 0x38bc2b583b9191e 0xece37788251042) (w 0x250455e8a410801 0x13c47178e3119a6 0xc4c3ab43d7862e 0xf5c42b8843112a))) (q (q (w 0x21a189c6ef0ad6 0x21542b988890dde 0xde41d983131082 0x287a043c3170582) (w 0x129436b8ae5076e 0x1bbc26e84150c62 0xede2c485368627 0x15cc37783131a4e)) (q (w 0xb041bc8887062e 0x37346774313810e 0x38c4411858902fe 0x14da1ebc69109e2) (w 0xfde377858d0ad6 0x321433c867b07f1 0x19f45fa86310d9e 0xc4c2b583d707ee)))) (q (q (q (w 0x1bbc1bc83b3010e 0xe8a043c2c1062e 0x21c16083170766 0xe8c0ac8962810f) (w 0x209400342c186ae 0x21c01f86ef0582 0x41c5bc8856800f 0xde2160c03f01f6)) (q (w 0xa446cb4313800e 0x4c448f43798b92 0xee45a78a0f0fca 0x225431987a90ae6) (w 0x215c4218825107e 0xb04189826b0c3a 0x21c003803f1002 0x16241bf40078dde))) (q (q (w 0x37346098404810f 0x135c2188087121a 0x2aa135c5890d22 0xde0cf819d006e) (w 0x149a055c5891885 0x2af420282c18b16 0x11fc00a8019001e 0xc5c3778a710156)) (q (w 0x1e00383138d22 0xfc5fa86911ad9 0x100c2028d0f1a4e 0x11fc00c800f0802) (w 0x341453885731b1e 0x1c1ac83170dde 0x2fd401f8d26800f 0x174c33f8526862f))))) (q (q (q (q (w 0x1614130437f8b96 0xece2c5870c8747 0x10021dcc6711639 0x36b21ebc15b02a6) (w 0x17aa1fbc3990722 0xfe634385ab0bea 0x2c1a1fdc3d311f1 0x19ec5a044678736)) (q (w 0x101429344698ce2 0x16046ed447d8806 0x148e00288688a33 0x14de3ad87cb0c5d) (w 0x172a2afc14517dd 0x362c44945c58bea 0xc3402f87c28ba7 0xf1401883470686))) (q (q (w 0x1a2c60b85e502f2 0x174c6dd888b06c2 0x2984190405f828a 0x338425c80fb0cfe) (w 0x1b0c360854d0c3a 0xec14d45d38832 0xe2c159429b90ae 0x73c55142b38b82)) (q (w 0x5145aa438b83a6 0x1fd441a868b06c2 0xbd62fa82f48b83 0x29da2ecc35314ed) (w 0x15b428645e986ba 0x205449a83308c27 0x7340e8838d072e 0xf140a284788c33)))) (q (q (q (w 0x18be2478dda88f3 0x11e231cc8ef0b05 0x20b448481cf03a2 0x193c2648d5088f3) (w 0x20e415787cf086e 0x5c136863d08f2 0x11e64168013001a 0x1f021c5c4370715)) (q (w 0x18642b786559502 0x20b40e680050f86 0x4c15788390d46 0xe2c412800d002e) (w 0x5c3e38479105a 0x19521c5c013001a 0x1ff418e86670ba6 0x3400b80fb024a))) (q (q (w 0x219432a44798026 0x143e1861908f2 0xabc41c86a3039a 0x1f1c00680170026) (w 0x1fd400680170026 0x10c460844798b82 0x174e009800d002e 0x1f3c3fa85d91029)) (q (w 0x4c00b800d08f2 0x18661cb85b28bb3 0x73c3488259078a 0x342f487bf03a2) (w 0x173212cc0170026 0x74c0e684150c62 0x174c27b847e8bd3 0x11fa2e9c5e90862)))))) (q (q (q (q (q (w 0x14b429484f70b22 0x253223fc5e90ba6 0x343e785d3829a 0x29a22f4c0170026) (w 0x1f042d385e9084e 0x1f1c12c883908fe 0x1f3c348814d0716 0x9660098017001a)) (q (w 0x17621c5c57119bd 0x1fd42e0847904b2 0x11e6275850484b3 0x289a23fc56914dd) (w 0x172431d81d3039a 0x7340e88d3c8b83 0x73c0e88ba68bb3 0x99c2e045e9878a))) (q (q (w 0x176a2e0c1d3039a 0x103a32ac5dd1856 0x1aec18e46738f0e 0x18042e0467d8cce) (w 0x7945178b5c8b83 0xfc65d87ce8d3f 0x1a72355c9771042 0x5c35546bb86aa)) (q (w 0x74c0e68013001a 0xd6c4c146ab8c02 0x19ec0c846c38d16 0x1bc41b788f08323) (w 0x1b1e2be8c4886df 0x25ea17ac68705e9 0x1a1c13681d3039e 0xd8c408426d8bf6)))) (q (q (q (w 0xd5461082c305b6 0x1b0c3e381cf039a 0x3400b826d0fa2 0x1f1a136c8390026) (w 0x3400b86c31a1a 0x20e413687fd0026 0x9b6009800d002e 0x9b613685c11051)) (q (w 0x1efc3e081130ff9 0x1aac00b8013001a 0xdb2089c26d0dd6 0x3a62b58c8501d2) (w 0x3a4192835f0225 0xacc13386ab11be 0x1f3a074c26d0dd6 0x3a4410803f0766))) (q (q (w 0x34009826d0dd6 0x15742ce40e9802e 0x15342c5859c8227 0xf6c35a86f312da) (w 0xec459a426781d2 0x99e0e682671032 0x99c1c681cd1669 0x1d6c3dd858284db)) (q (w 0x2c429c86570567 0x20c41ef86a31186 0x1b441cc83910a2e 0x37a434887bf05b6) (w 0xcc407d826d0f8e 0x20840e781cd03a2 0xe340098017001a 0x396c051426784ce))))) (q (q (q (q (w 0xfa42c5815908d2 0x1efc2f482db07ca 0xc4c3e38de90d22 0x99c41c83bf0ae6) (w 0x4c00b800d039a 0xd9408e8bb48147 0x99e0e687f504b2 0x28c136c56d16d5)) (q (w 0x104c0c840a384ce 0x15b428a850f060e 0x209400287c30256 0x5c07488830146) (w 0x143a0c8c013001a 0x4ac2b681910cea 0x28c41280050f86 0x5c00680e91106))) (q (q (w 0x15fc4e640a38026 0x3f42a9870109da 0x6463d78103020e 0x6c2a686f31925) (w 0x1f1c1cb896d0e2e 0x1ff4157883904b2 0x3407488830146 0x3872133c013002e)) (q (w 0x2a0436088290c3a 0x20e435181d3039a 0x220c15780050f86 0x4c00b800d01d2) (w 0x2bdc1648e1a839b 0x5b40b583190472 0x4c05187fd1062 0x35a0e9c017001a)))) (q (q (q (w 0x324c2cd83f3035a 0x19c03a801b09c6 0x4c43e987bf03a6 0x34c41a6835906ae) (w 0x73c0e883d30d1e 0x99c1c9839b07b6 0x28c3fe81cd0ada 0xabc00287c31072)) (q (w 0x5c00680e91106 0x397a0d6c82d0026 0x329c2be8dad16ea 0x15b40d6863f1892) (w 0x1f0c0e6839b0726 0x1ff441886a3000a 0x220c15788390146 0x4c00b800d01d2))) (q (q (w 0x736024816a835b 0x1a440ac83d30699 0x6b43e781cf03a2 0x74e0098017001a) (w 0xdcc0d58c170fa1 0x1a444b1834d0bd2 0xe5c540882902b2 0x5740e781d10d46)) (q (w 0x1ff40d687cf0f8e 0x3a40e982590146 0x28e0098017001a 0x6c27185731449) (w 0x6b43e787c71172 0x5c00681d304b2 0x28e05188390026 0x1f3c05186910bd1))))))) (q (q (q (q (q (q (w 0x5c0068013035a 0x3a62718a248147 0xb020d6c15911c1 0x1a4405184050806) (w 0x74631286be839f 0x3fe07f81050e01 0x193a0e9c5e30d7d 0x99e2f785eb0572)) (q (w 0x256a189c0fb1509 0x15b425c43198c02 0xc6444180050f86 0x2fd42028401080e) (w 0x11ec2378475039e 0x3ec68143258146 0x10046d0883f0f86 0x1ad419287c10c3e))) (q (q (w 0x343c18b43258146 0x101420083250f9a 0x11ec2378475039e 0x187c41f43258146) (w 0x28c20286cc86c7 0x145fa43658ada 0x11bc23a847b039e 0xdb61b287c30146)) (q (w 0x1f1c2e0c3970e2d 0x2541b787d30036 0x22043038459012e 0xd9418b87cd06da) (w 0x100c20083250f7e 0x11bc23a847b039e 0x1d0c3e143258146 0xda422985970a1a)))) (q (q (q (w 0x101420184010f7a 0x11ec30381cf17ea 0x1ff4051846f08ea 0x15345ef4365864a) (w 0x1b140ea824286d3 0x90e3e0861f1486 0x1f0c202836912b6 0x100419287fd015a)) (q (w 0x2fd415787cd080e 0x11ec1b28883039e 0xdbe051846f08ea 0xda41b786050485) (w 0x2b43e187cd080a 0x10041b28883055e 0x11bc23a81cf17ea 0xc943fe80a308f6))) (q (q (w 0xc1413986848487 0x220418c868b06aa 0x1014200840706da 0x28c237847508f6) (w 0x1ad412183250ffa 0x1f3460383168487 0x73c20284010486 0x28c237847508f6)) (q (w 0x2a9a0e7c3250ffa 0x1cb428e4243850e 0xcc22b427389da 0x171c14984950402) (w 0x190c47e42af92b6 0x49419643258cae 0xda607e86f886cb 0xdb62d386171851))))) (q (q (q (q (w 0x10921b7c07f1039 0x25ca203c5fb0866 0x170c1024459940e 0x1064102447b8082) (w 0x145224ac50d1936 0x11ee23d860113a6 0x34022e1c0411621 0x81424a847b0832)) (q (w 0xc2c13b42058b86 0x1324294447b9792 0x2d4c0074495898a 0x3a264c5770aca) (w 0x170e2e185770aca 0xfaa15fc2bf0c9d 0x24b2142c28504fe 0x3cc0cc45e98b56))) (q (q (w 0x13d460a40f381d6 0x1b0e2b68ce08d57 0x143a2e2c5ab0b89 0x198c35c46cd8aca) (w 0x1b3e08f8d028d73 0xc82368c56d0b35 0x3a369c27d04f6 0x101a36ccabd0862)) (q (w 0x84c133846d097e 0x101e20f8cc68427 0x308416187e107fd 0x32aa1ffc6a30c3e) (w 0x1bc41ff441f8236 0x1be632183008dbb 0xd32384c10f02e9 0x176c10484271292)))) (q (q (q (w 0x1bac559470d8bba 0xe34581471190c6 0x55c0a8847c8e47 0x21c0854743983a) (w 0x21e34484f1120a 0x84e109867f0581 0x1a242d5826b04cd 0x21c10984370bf6)) (q (w 0x20542fd8d45086e 0xe2c4bf40878d12 0x305c1e281590a52 0x27b2109c85b0e22) (w 0x2164624857d130e 0x1c4442d86a30de2 0xb0637886fd0c02 0x167a37ec61f1835))) (q (q (w 0x9ec5cc474b9ade 0x216a13dc62314d6 0x1d8e2138437168e 0x42a3b9c2dd1169) (w 0x1bc41f64777830e 0xb0643082c107db 0x662056c0ad1075 0x1a4462e477b830a)) (q (w 0x1e860ac81b48f13 0x1ee626b8d450215 0x1ee24984d700f5 0x5fa3dec15919f9) (w 0x187c131417f8d12 0x12e427188590fba 0x9c2131c07b099e 0x164408542718c7e)))))) (q (q (q (q (q (w 0x5443fe47c58b1e 0x18f45dd8ae08f97 0x1f7e0a881ce8fa3 0x1c4443087d10535) (w 0x109c2ed47d18d6a 0x1f8627286690a4e 0x16ac2fb82b90bdd 0x1934327868d086e)) (q (w 0x1c3411785288573 0x198c2c5869102b2 0x8be37386e1078a 0x824348815913e5) (w 0x216c13885e1078a 0x15f40c08427086e 0x218414d87d1045e 0xa6a117c6b50e22))) (q (q (w 0x1ad438888610302 0xa6c3b1857d0c9b 0x1c44430822f10b2 0x1d8c14d470d8d6a) (w 0x1c44430822f10b2 0xa6c2e987638d6a 0x1f4635a871110c2 0x2e9c133824106e5)) (q (w 0x1644341867f068e 0x1a441ed864d0a5a 0x1d8c3738159078a 0x1c44430829b0e1a) (w 0xdca2c8c7d10d6a 0x14c1a18dc50452 0x292c2ed827b0412 0x5643e8859110b6)))) (q (q (q (w 0x2ecc1e283c90cc6 0xa6c42e86e70dc2 0x21841ed822f10b2 0x8be38686b50e22) (w 0x2b842c8c4371299 0x1c44430829b045e 0x218414d81590d6a 0x3192117c6b50e22)) (q (w 0x29c4085464d811e 0x1bbc1d18573076e 0x1ad438888610536 0x1292117c22f10a2) (w 0x24343e540a7814e 0x110465643a38a52 0xc340a98348876f 0x24143e2470d8d22))) (q (q (w 0x55c27884390a52 0x1f460918ada8ec7 0xf063b181290781 0x33340e480eb0805) (w 0x15dc3e2417f82fe 0x20262b4810a8393 0x1f120abc1570f95 0x3e20e4c1c9122a)) (q (w 0x55c36c852b0a86 0x1d8c20d87fd0746 0x143c0e484f1102a 0x56429540f989e2) (w 0x13c407c851082af 0xf2a07cc4f11982 0xaac51088e90732 0x1de435186e511fa))))) (q (q (q (q (w 0xf0407c41c98f26 0xe8e2b2898c81f3 0xf062868e170a95 0x6e40da80b50eed) (w 0x27441d289c68797 0x5fc5d5454385ce 0x20220bfc4f11936 0xaf432747638aba)) (q (w 0x31c269809a8eef 0x40c1b440c7819a 0xe0414481a4819b 0x26bc3338466834b) (w 0xda626f836e8513 0xf3e4e883cf1321 0x8dc32d82090b7d 0xd3450d81b089bf))) (q (q (w 0x12922dfc30b030a 0x24c5d347799be6 0x14ac2948683084e 0x8c207409382b2) (w 0xc1c2c3801e8f8b 0x20262b68c928f97 0x15562ad84610aa9 0x156e347843b0f55)) (q (w 0x17b22a0c4fb0a81 0x3dc19683370eee 0x1c1a409c3050d1e 0x1c1e182832d0676) (w 0x8840e582bd0699 0xe0440941cb8d1e 0x1a3c496834d098a 0x13d433d83050b56)))) (q (q (q (w 0xaf607a80f109f2 0xc141c083370659 0x172424d863a866f 0xeac19183818b96) (w 0x9a42d580f7156e 0x3d427c84f50cf6 0xcdc15e85ec81eb 0x16ac34780f101ea)) (q (w 0x1a3c2d5897a81eb 0xc9c1c040f784de 0x3dc38380eb156e 0xe1c3578383070a) (w 0x1a3c13480f50d0a 0xcc207ac3050b56 0x7ec2e48297022a 0xc142d5822104ee))) (q (q (w 0xd3207bc0f5002e 0x131418280eb0eee 0x16ac07b85ed125a 0xa5c19840f78d1e) (w 0x72a14bc1fb0b92 0x3dc14b8277029e 0xc142d5801701ea 0x3d62d5855a802f)) (q (w 0x3d4201847504cd 0x252c00b85ab0d1e 0x1eaa00bc0a30b56 0x26a207ac68f0882) (w 0x10842e640f789ee 0x17dc00b41cb83fe 0x61c2c381b2802f 0x7ec1de8330852f)))))))) (q (q (q (q (q (q (q (w 0x1acc23b864e857b 0xc9e2ba86d48647 0x2cd20d1c68f0345 0xcde3d4896503f6) (w 0xe0608a8127039d 0xe0e3ff803f1001 0x215a1c3c2db15bd 0xeae42a8861000a)) (q (w 0x1086448803f1139 0x128c24e84970ef1 0x9bc35944418942 0x1dc61c426f94aa) (w 0x14ca03bc3970d46 0x249a24bc55d0ad2 0x23c0e7449d8106 0x127408f8a1302e6))) (q (q (w 0xc240e7408f828a 0x127619981ff065a 0x128646182ab11f9 0x128e2ae85691101) (w 0x37a158c56b0561 0xf4414740df8b16 0x1316378891c851f 0xe8a1fdc15907f5)) (q (w 0xf4419b43a389e6 0x14de3068536866f 0x1e822b4c68d0e85 0x13743dc457587a6) (w 0xbd62d582f48b9b 0x722357c0fd127d 0x45c48a41c99762 0x1c1e05887588d67)))) (q (q (q (w 0x1d0e406810710c5 0x1dde1868959039d 0x140c2828b6d1c31 0x1e863e5859a8a07) (w 0x167a3d5cbb112f9 0x140a3dcc5610b0e 0x3c0e7444b8896 0x204e0c381830a07)) (q (w 0x1374607869514e9 0x15cc1df81a08d2b 0xd3c3d483449047 0x148e2918866905b) (w 0x10742e5483190e6 0x17dc47b48378bee 0xda2432c68d0b56 0x27c0cf43698142))) (q (q (w 0xf561ea87a9074a 0x3392442c6f31b1d 0x4140b548b5822e 0xec44548bd80e6) (w 0x14dc32c48c5807e 0x236629c863891ab 0x363c2ce85870605 0x231445786eb0ae6)) (q (w 0x22bc375833d112e 0x225c01f888b118a 0x22bc2b986eb0b46 0x162c19ec897118a) (w 0xc0c25d818091bf 0xcf42b9898b0b36 0x16242c283028303 0xe2a0c0c33d0302))))) (q (q (q (q (w 0x23f20c0c18111be 0x2102181c4ad0956 0x178219ec84f0076 0x44a25dc2a50556) (w 0x15c400f41138b0e 0x237e574884e8b13 0x5fa1ebc3d70a59 0x161c53d417f8ada)) (q (w 0x16342c4452d8416 0x14b42d185a10b0e 0x341454187cc8a5b 0x2a0c4fb458986c2) (w 0x16222d0c17902ea 0xd843458349061a 0x162410489d68b13 0x239c68d88a911be))) (q (q (w 0x1682296c1450a5a 0x514296871106d6 0x143c279820a86d7 0x126421244498892) (w 0x239c325442588a6 0xd54316449990ea 0x102459c845c8a5b 0xb6c0ee84e70a0e)) (q (w 0x123429289808b13 0x139c283840d116e 0x138c2c485fb1162 0x203416d8a1d0fe2) (w 0x20344ee88df06d6 0x126446f81dd06d6 0xda43e64589913e 0x15b450889f90f42)))) (q (q (q (w 0x237c0ee8321071a 0x203450e87f109c6 0x224c46f849906d6 0x328468045898b12) (w 0x168620c856d0c26 0x180418888df0452 0xcc2e284428c27 0x11b426e845d08a6)) (q (w 0x1fc23d0c0090c02 0x1cac04588ef943a 0x243d083190b56 0x22a430088df0932) (w 0xc661b5880d0b12 0x110a395c63f041d 0x117422984c700fe 0x28743f884e301aa))) (q (q (w 0x173c6f18201050e 0x16ac458872b0c3a 0x126418888df0452 0x22a41b5880d0c02) (w 0xc6465883190b12 0x180418888df0452 0x139c4f385891152 0x22a43098893113e)) (q (w 0x320c47d43198b12 0x71c1a2877f0fe2 0xfac59082b5037a 0x20e41c683bb0752) (w 0x296c16d83050452 0x203434583550932 0xc6438888df06d6 0xd2456888ee898f)))))) (q (q (q (q (q (w 0x1dfc3e68291050e 0x27644e28c051246 0xc1424c8a4d098e 0x8a418c871106aa) (w 0x1a2c1b5880d11be 0x56452784908633 0x20e41aa8a5b148a 0x83a248c8df0452)) (q (w 0x7c20a85cf0c3a 0x1ef2107c60111be 0x22c431f820f0b0a 0x180413582b91776) (w 0x20e40ea81dd1152 0x237c24888630d16 0x1f3420a8a2c898f 0x3734105801f041e))) (q (q (w 0x10e40ac858b19fe 0x1804135863f0d16 0x1054229420f9072 0x83c51f820b003e) (w 0x1a2c41c860104d6 0x1a5403a87f0841f 0x152400f87cd0472 0x162c67f852f1b9a)) (q (w 0x26041048cdd02b2 0xdac406820f1152 0xb6c24888630d16 0x7e18c84c711be) (w 0x19fc60983d708a5 0x351413582670416 0x1a2c41c85fb086e 0x22c400f84988417)))) (q (q (q (w 0x115200fc3190416 0xc144e5887f0082 0x82e609860106aa 0x1d0c449856d1be1) (w 0x8a4105801f06d6 0x82e00f80fb11be 0x3282107cbdb11bd 0x1d0c449826b8ada)) (q (w 0x272a18cc01f06d6 0x2b3403a8319041e 0x203410584e30fe2 0x237c00f80fb06d6) (w 0x10244ca420b8efe 0x15b467085151152 0xdac43187431126 0x83e46f801f01f6))) (q (q (w 0x3ec345820b0a5a 0xd5452d420b803e 0x224c2b684488633 0x3ec1b583190e86) (w 0x83c458401f803e 0x23b4454420f803e 0x83c1aa8a4d0c7e 0x7c458820b084e)) (q (w 0xd44576401f8d16 0x61c67a420b860a 0x13cc2ae84b8841f 0x7c00288ba86d7) (w 0x48408887cc87af 0x11260fb82548243 0x12463e8868314cd 0x16ac2b78419055d))))) (q (q (q (q (w 0x5ec2488142855f 0x57464b812502ea 0x50e0a58cca824b 0x227a0bdc30512c1) (w 0x49444983d70286 0x5d2248c15d192e 0x12440908c97029a 0x224c1eb889f02ba)) (q (w 0xefc05b4121824a 0x5ba05bc12b0af2 0xfaa092c16910ee 0x2152167c2cf0732) (w 0x10ec4cd449181f2 0x2164627863d15c2 0x284465087fd0b42 0x2ba441d82db0ada))) (q (q (w 0x2144430822f10c6 0x1a8c4d744998582 0x14b61178862898f 0x1ae42a4c7651601) (w 0x27b436281df0d4a 0x1cda2aec61f1486 0x1a4c37989ef1c86 0x14b41ed861f0d6a)) (q (w 0x216c2fd84988b13 0x16262c4886110aa 0x15f451186f9189d 0xb6c296885d0b36) (w 0x131c4dd89ef0a9a 0x14b430f84cf0d46 0x187c16d86610b12 0x173451244c78a5a)))) (q (q (q (w 0x1a4c27f83ab0a9a 0x12b433045898582 0x1dac1648765189e 0x764353839d16d2) (w 0x162452189ed0d8a 0x187c42e88271c72 0x14b4263885110b6 0x8c4086816e873b)) (q (w 0x1e1c3e2458983be 0x151c5c18d61024a 0x162432b851c824b 0x4942dc881f0cd2) (w 0x3e442b8547197a 0x215430f845f0952 0x162433044a98a5a 0x9cc382846b132e))) (q (q (w 0xe7430f885d197a 0x1626296854703be 0x8c43b389970cc1 0x4cc1bd816d0e5a) (w 0x16242178aa10f16 0x14b430f885d0a8e 0x77e0ef839d0952 0x32f41bd872d1c09)) (q (w 0x290c40f8ba3024a 0x2174254854703be 0x3e442b852d0c3e 0x64a092c39d10aa) (w 0x58c38082370e9a 0x14d4139851f00a2 0x265c256855d1bb6 0x21745e98c4f0cc2))))))) (q (q (q (q (q (q (w 0x215c296837b0c3e 0xe7442a812501f2 0x2d945108b68824b 0x49416482d302c7) (w 0x1fe429684c710ba 0x215427186d0824b 0x64e16e87dd0afa 0x15720efc125073a)) (q (w 0x198432b89971bb6 0xe74092872d03be 0x496296861f10ba 0x15f42cd854d134d) (w 0x77e29684cf0c3e 0x1b3c0ec8409103d 0x2d941b38a2116d2 0x145c1d5866103be))) (q (q (w 0xb04349861f10ba 0x49429684c710a2 0x215c2a68a2483bf 0x133c29689ef03be) (w 0x77e296861f0cc2 0xb4c1ce819302c5 0x217426381df0592 0x1bf429641638a5a)) (q (w 0x87c13b416382c6 0x554590834d0b7e 0x216c2fa84988327 0x20ec0b18c1710b2) (w 0x77e388869315d2 0xfdc321830103a1 0x2c437188c30722 0xb6c3518cc307ca)))) (q (q (q (w 0xb0442881df10aa 0x74642e87110d26 0xf2c4bf88d307f1 0x2b2139c38b0372) (w 0x2b60ef885503a2 0x196a0e8c6930931 0x31242c0857f0bc6 0x1c441e483c715c2)) (q (w 0xb0442882db015a 0x2ba441d885b0d26 0x164c20a877883bf 0x9cc4bf861d0b2a) (w 0x17b4180833b0d7e 0x217431e864307f2 0x17d42d5855b0d16 0x26bc41d816310b2))) (q (q (w 0x1a4c16088510d46 0xc040e942738e22 0x9cc6d388fd0b02 0x1a8c65f885d135e) (w 0x74442a83c70792 0x2a1c34982c110a2 0x77c2fa83c50e22 0x2ba441d816310b2)) (q (w 0x162c10940ad815a 0x215c04380ad10ae 0x24420b4087815a 0x198c2d289b4815b) (w 0x14341028d5a83a3 0x24142e18d0083a7 0x10642fb895b08da 0x49442c85ab0ade))))) (q (q (q (q (w 0x215410b85d11076 0x21840ae803d000a 0x28443fe4125810e 0x21542b68ca1024a) (w 0x4960438861000a 0x379471c863911f9 0x1a8c31e861f194e 0x17fc431894310b2)) (q (w 0x21741178437105e 0x49442b80f910aa 0xa1c06987dc83bf 0x378c69b8af7046a) (w 0xc02069c83b03aa 0x196c13c83750592 0x187431d896f0d7e 0x1a8c35a84a708da))) (q (q (w 0x256c06985c8840b 0x217435a8909040a 0x11b407c88551076 0x193c61284cb0a5a) (w 0x16ac10482210bce 0x49442b81df0c7a 0x2164092885710ca 0x49442b88591776)) (q (w 0x34e0ef883b02c6 0x496069808f0ff1 0x4941d5814d0b21 0x34e06987f9010e) (w 0x28e4341857d0f11 0x176c1048663069a 0x1a4442d81450bc2 0x14b2092c0d315c2)))) (q (q (q (w 0x34c42d857d1892 0x13fc6a883aa83bf 0x4920efc1df010e 0x77c2138271078a) (w 0x13fc069885b0756 0xc040e84125810e 0x292c2ee8df510b2 0xdcc120823d0bc2)) (q (w 0xf2468583470412 0x305c72b89af078a 0xf6c42e8ae10d46 0x564348812510b6) (w 0x21c27f80d30756 0x14aa092c6830a5a 0x4940e8cc490afa 0xeac34881590a5a))) (q (q (w 0x21c069885b09fe 0x15b4131859e824b 0x215407c829b10c6 0x216c6ae808710c2) (w 0xa6c37988630d46 0x21c430885501f2 0x15f436841df87b6 0x218414d88631186)) (q (w 0x77a07cc0f9010e 0x1ff20efc0d3024a 0x21540aa814f04d6 0x2340bb4205824a) (w 0x20ec49d8aef0246 0x21540ef84f5102a 0x1934493408d824a 0x139440a85210262)))))) (q (q (q (q (q (w 0x77c278885709ea 0x1152091c12510aa 0x1ee6f7841b00f6 0x8a422a84190c11) (w 0x1ff40468ad90982 0x109c326807b15e6 0x34c04388150246 0x21540ef84f309ea)) (q (w 0xf1407c407b824a 0xd1a07cc34d011b 0x19d41ed8373011a 0x814043807b0d06) (w 0x13cc27a87fd15b2 0x1ee092885503be 0x2b6403d821901f1 0x13d434186750ffa))) (q (q (w 0x215410281df09e6 0x49442a826b024a 0x2366ec878880f7 0x337a07cc0910891) (w 0x1b42085c10b0ec6 0x21641b5810b09ae 0x15f41ab883b02c6 0x218c069885b1892)) (q (w 0x48e03d8851000e 0x1a44092c3c50125 0x15f409183ab02c7 0x216c5708c49182e) (w 0x1ec428800710c6 0x305a091c08701a6 0x218c42d8ae1024a 0x34c03d8851000e)))) (q (q (q (w 0x13fc1d5857d0d22 0x218c42d8c49010e 0x34c03d8851000e 0x15220bbc491010f) (w 0x1a8c5708da7194e 0x2d845cc8641005a 0x169c0bb885710ba 0x218c30f80d310b6)) (q (w 0x216403d8851000e 0x77e04388550972 0x216c3ce857d0215 0x5dc42b812301a6) (w 0x21543b181df09e6 0x1b1c2cd410b810e 0x1c43180d310b6 0x42c26b807b10a2))) (q (q (w 0x1ee04388550ada 0x1ea043c5f7055d 0x12244e140d392ca 0x4365e7810c8217) (w 0x48e01d80051111 0x5de1d28543019d 0x2f420efc1550f81 0x2852102c5870b1a)) (q (w 0x28410242138aca 0xc3c0cb8a94842f 0x9dc3e086b10312 0x2d405980af17a2) (w 0x274050809f1052 0x60c0ef4189842e 0x2740c481b70372 0x20a404f8b21042e))))) (q (q (q (q (w 0x9dc1c2820e8313 0x65e0d780b31052 0x1b8c25a80b111d1 0x228c46781df9186) (w 0xe3443589cf0aa2 0x67c1ea88a90d42 0x9e434c89530f66 0x20a45e88531032e)) (q (w 0x2d41e281830312 0x45c44480f1035e 0x45403d810f1006 0x1a64270859a81e3) (w 0x3c60d780b501e2 0xeb42a6896d1151 0x3c40cc819b071a 0x60c0c488290166))) (q (q (w 0x15c410281b281e3 0x3542708204832f 0x6cc0cb819f034a 0x60c0c4882901e2) (w 0x2d434c40f1829e 0x6be0c181978362 0x17442738d470f55 0xd341a3835f044e)) (q (w 0x273c453854f0d16 0x81444a8481000a 0x3bc44488030b16 0x6bc0cd8117021e) (w 0xea41d6807b1152 0x6d40d8857d0166 0x440c48829029e 0x2f42008c0f10306)))) (q (q (q (w 0x12f40cd853f0926 0x6dc0d880d501d6 0x21ac1d280b305ce 0x60c0c488290022) (w 0x65c0cf401181e2 0x60c078801101e6 0xda43e040118312 0x11f2008c2050022)) (q (w 0x290422a890d0116 0x3ae346843709c6 0x3be10d81ab1a61 0x28e2078c3b7039d) (w 0xd4c68940f38a02 0xec403d4197860a 0x2a0c08781ce833f 0xdc40d5cd0513be))) (q (q (w 0x4fc53f81ce835f 0x6be1b88d05035e 0x85e44f83d71125 0x45e0948117039d) (w 0x1452107c587041d 0x8862a686bd05e2 0x107c0b98083039d 0x8d618681ce845f)) (q (w 0xc343eb84f91035 0x50c68e8a83039e 0x8f61a7807a8287 0x5ea131c2ff16e5) (w 0x5644a64273869e 0x56c3ef429b886e 0x5540a781ce855f 0x1ffc00288008583))))))))) (q (q (q (q (q (q (q (q (w 0x15c02a834285a7 0x894031809880ab 0x290467f86d880c7 0x222a04cc69102a6) (w 0x1ea178c897000a 0xa0c190430f97ee 0x85a1a7c39b12de 0x484406437197ee)) (q (w 0xe16468807a8243 0x22521cec8c5112d 0xe3c46741238246 0xb1438e87688757) (w 0x17e02f87fe8763 0x203c211849f18e1 0xede2fa85ab165e 0xf2e18e80fd1bb9))) (q (q (w 0x1a1c50683b7039d 0x18ec6cb43b78b56 0xc3427c87f287ab 0x17d42d580f5178e) (w 0x8040198cb481eb 0x171400b8c710526 0x17d465443f98bea 0x99452a83b8882f)) (q (w 0x16ac2e48d9701ea 0x295207ac0170bea 0x1bac1ea826704ca 0x32fc24a80f50936) (w 0x1a1c1fc8159082e 0x3d600b85f50b56 0x2c031c0d500c5 0x132c1db868509fa)))) (q (q (q (w 0xc8c63b833508ee 0x295417a864f184a 0xf541328269051a 0x16ac34386eb038a) (w 0x5c2fa8a19150e 0x18a005c49b197e 0xbd43278c250996 0x365c1bc804104ca)) (q (w 0x16ac00589bd0b92 0x2e00b85f51432 0x256a020c6671871 0xcc2fa85ab1b02) (w 0x5c63882930402 0x15142cd40638b8a 0x6427d85410fe6 0x107421984450806))) (q (q (w 0x28c2d58687082a 0x17b42f58225066a 0x2a1c37580630016 0x17d42d58687197e) (w 0x156c3bb400b81ea 0x17d4005835f01de 0x17f46b4400b8b56 0x20fc07d822080c7)) (q (w 0x73a06ac1dd1486 0x2e2a077cca1116a 0x313c4dd86430c8a 0x154430f82db0d46) (w 0x3d601f83d70a9e 0x8861b0835b0ff5 0x18c64a8dbb0fed 0x9a61cc875a84cf))))) (q (q (q (q (w 0x99e133897114b5 0x29fc3e388530e11 0x99c1108a5a85eb 0x99c6dd880284cf) (w 0x10418e42678016 0x354c10788cc8083 0x3bc2ad86790cfe 0x812191c56d0bf6)) (q (w 0x138c2cd8011181e 0x15344e740118bf6 0xe5c38b87e70022 0x4668683231112) (w 0x81600883ed10d5 0x446cf83ed1079 0x2c03182050c3e 0x35457c432384ce))) (q (q (w 0x219c10280d58c3e 0x2c13380110646 0xd6c51d420587da 0x1a1c0088205107a) (w 0x2e13380630016 0x2e005831900f5 0x2e005869b003d 0x4648c854d08b1)) (q (w 0x3c2031c3d11569 0x8944a740f1855e 0x25ca078c0f1039e 0x2fea102c2fd071e) (w 0x49c58d426787a6 0xc8e50887be8633 0x31e219ac5730b45 0x51c5b743798712)))) (q (q (q (w 0xee627986cc876f 0x1ea1eaca9d1571 0x524609411d823a 0x137426b8b488293) (w 0x135c56c89a287db 0x3c3b843f989ba 0x100e00a8502801f 0x105e2b886990ac2)) (q (w 0x18e200cc0190805 0x12d431c44038d52 0x219c01f88688837 0xea61d4807a8847) (w 0x178a222c015001d 0x3b420044498c86 0x3b62868c9b0a96 0x1982200c4dd0031))) (q (q (w 0x295a22cc9ab0906 0x11de32d8661090a 0xfe2130c6eb04c1 0x12e422e847d89ea) (w 0x27ba242c41906d6 0x78c5cc44918602 0x15e465041e38c46 0xa361468de08927)) (q (w 0x167426e85850a65 0x143a24ac0ab0b46 0xf0635685630782 0x1bc462284170b39) (w 0x14cc26e8a788933 0x1bc462284990b0e 0x11c62388a5c8933 0xcaa1cfc76d073d)))))) (q (q (q (q (q (w 0x11c224dc1fb075e 0x15dc359449f8ac6 0x12b657e807a8953 0x210a1dbc431076d) (w 0x12f64268431800a 0x1ab42c7890d01d9 0x13c46698bab0a66 0x213c19e86cb1086)) (q (w 0x1752076c8411022 0x1a3c21d81a3044a 0x329c28c89ee8983 0x18f44228da711fa) (w 0x2d6421d84c1010e 0x21241e98c730646 0x1a3c35186b509fe 0x376c4f7408784d6))) (q (q (w 0x12e423e859a8647 0x21142b6847d86d6 0x16042bf8ca70646 0x211c51c863f0afa) (w 0x13fc4088849010e 0x12a404c40878d46 0x13c44a0826b0f7e 0x21e40880871086)) (q (w 0x126442684ff01da 0xcf466b884281db 0x13fc24c884d010e 0x213c2bc80ed01de) (w 0xfc44ee4087810e 0x3b6083866b0cd2 0x37e2191c0050679 0x187430f88450b56)))) (q (q (q (w 0x12a6253842c87e3 0x1ea095c12b00f5 0xe5c095426d84da 0xe5c50444c1907a) (w 0x132e4f1807a898f 0x316a184c30900f5 0x26b403d44fb86c2 0x14064ec807a89fb)) (q (w 0x1a2c5268c211089 0xd5427e4503908e 0x2dd432f44fd8a06 0x2d941e545038c8a) (w 0x1a8c1c4839305fa 0x14b657883e88a33 0x14c645b803b1119 0xe543a380cd0639))) (q (q (w 0xd446e2821100f6 0x24dc3ce86670792 0x8a41688a3908e6 0xa0c53542119766) (w 0x1fb40ee8dc485a3 0xf2a29fca4b1732 0x21f21e5cdc51b96 0xaee3f683cb0576)) (q (w 0x50415d83dd14d5 0x22341e483c70a7e 0x121c43882ba8797 0x369c2c08dad0e2a) (w 0xaee1e483c70282 0xaec3ce821106e5 0xf6c0ae86930796 0x1e5a108c88d0622))))) (q (q (q (q (w 0x10ac37d8da70c52 0x57c28f8521095e 0xc8433682ff0206 0x223414282830636) (w 0xbe20afc245072a 0x369c0af86290e32 0x222c54d82450cbe 0xc44446802f07d6)) (q (w 0x2fc44382d7072a 0xbc2c581ac805f 0x136a017c2791042 0x84449b415f89c2) (w 0x1ffc01e888b1536 0x32444b541ad8622 0xbc0d642118532 0x1ec1c08822805f))) (q (q (w 0x15f41b78211005e 0x15cc12780190142 0x1bbc433858b110e 0x57c19a86eb1122) (w 0xbe2b988c70b0e 0x1ea0d6c3bb00f5 0x7b403d41f983f2 0x846195807a83db)) (q (w 0x1ea141c32f00f5 0x22fc03d42858696 0xb5e196807a8577 0x1ea17cc35500f5) (w 0xcc403d431b875e 0xcb6199807a8657 0x4ba197c8e300f5 0x49c03d412f8622)))) (q (q (q (w 0x45608a807a824f 0x1ea088c11100f5 0x7cc03d412d825a 0xcc61a8807a83e7) (w 0x1ea199c35300f5 0x7d403d4305860a 0x7ee0fd807a83eb 0xdca0ffc1ff00f5)) (q (w 0xc4410043358622 0x81e18882068403 0x1ea1a5c3bf00f5 0x251403d4351877a) (w 0xd564e2807a86a7 0x1ea1b9c9e100f5 0x269403d43af8c5a 0xef654b807a8777))) (q (q (w 0x1ea1dfc9db00f5 0x2ac403d42b5856a 0x10ae595807a8797 0x1ea26dcb2300f5) (w 0x2f5c03d453f90fe 0x150e5be807a8a83 0x1ea2a2cb2700f5 0x71c03d45499492)) (q (w 0x152e613807a838f 0x1ea2aeca4500f5 0x2a3c03d45639392 0x1626645807a8b0b) (w 0x1ea2c7c98900f5 0x38ec03d45919a46 0x118e231807a8b27 0x1ea2cac79f00f5))))))) (q (q (q (q (q (q (w 0x2adc03d45a19206 0x170e60f807a8b7f 0x1ea2e2c92300f5 0x244403d45c9962e) (w 0x5860b0807a8b9b 0xb1a2eace0300f5 0x267c03d42c78622 0x157e2af807a8bc3)) (q (w 0xf22ecc5d900f5 0x22b403d403d8622 0x17ae6af807a8bcf 0x1ea1b2c36500f5) (w 0x249403d45f58d56 0xcde19b807a8bf7 0x1ea2fec3110e85 0xc4422041cb8396))) (q (q (w 0x184e18887788883 0x1ea15ec2bd00f5 0x127403d43818702 0x5e00b807a893b) (w 0x1ea314c82d00f5 0x5ec03d462d9046 0x74e18881d282f7 0x1ea188c82b00f5)) (q (w 0x2dc03d420b8416 0x65e0cb807a816f 0x1ea31dc6bb00f5 0xdc403d41218242) (w 0xc6618c807a86e3 0x1ea139c27300f5 0x126c03d464d967a 0x10344ab8b5c80f7)))) (q (q (q (w 0x141c33689dc881b 0x222a011c0230042 0x277a24dc8910016 0x34144af87cf021e) (w 0x20c3e7466994fe 0x29fc0ba8179021e 0xb1c2d5883682eb 0x5e638d85ab0bee)) (q (w 0x379471c837706f1 0xb1e41386a30c3e 0x1c10b88871132 0x1b8c20d88c28d0b) (w 0x1d84190441b8d46 0xc942c146878212 0xb0c15588fd0a72 0xf141ba83f50eb2))) (q (q (w 0xd6400382171132 0x1c1a34ac38d110e 0x1a8c34386950726 0x4e439387030f76) (w 0x1c10b88991002 0x221c08480010006 0x160c390813a8273 0x230c48484b50a72)) (q (w 0x4bc2b88be2896b 0x129c0c1818717ea 0x14e42c181b501ba 0xa7415588fd0afa) (w 0x1c7c39387510f76 0xe4c25a83c50276 0x209444c8687071a 0x7400382170262))))) (q (q (q (q (w 0x221c08480010006 0x72200ec13902ba 0x2614729812f8c72 0x297a09cc54f0aa2) (w 0x269c284850509d2 0x1f9209cc1070272 0xb7430e84a50142 0x22541928de5082a)) (q (w 0x3920e4c6a306c6 0x7244218357051e 0x6d40c38bf509ba 0x23f4484857d078a) (w 0x20942538643082e 0x41c00382170262 0x1a1409c40e5910e 0x1c10b88871132))) (q (q (w 0xfd200ec0e5003a 0x16ac3ec83b50486 0x19c706880081cb 0x181407c825312be) (w 0x8543428131112a 0x3e644382e3051e 0x74706806d10f9 0xa741c68899020e)) (q (w 0x4e64128887074a 0x41c09c81d70641 0x3e442186691002 0x209444383a5071a) (w 0x19f41c481388393 0x200442181071412 0xe340e4835906ae 0x4e60038217110e)))) (q (q (q (w 0x75c036801d1c19 0x41c18e832102fa 0x1af4364417d910e 0x42a0e4c54f0aa2) (w 0x14242758c690cca 0x212c37d410b8a0a 0x42c0e487830462 0x383445e806d00ea)) (q (w 0x5f41c9839b003a 0x1c10b889906c6 0xc9200ec887020e 0xf1431c83f50586) (w 0x312460b8ca70a72 0x225413a88970c7e 0xd5c07c86850d46 0x2264083801d1086))) (q (q (w 0x4e40038217110e 0x3e61ac8668803b 0x1f3a00ec01d1002 0x2c4a085c155029e) (w 0xd0c10888430586 0x209419b85c907ea 0x2afc069823d060a 0x3124525857d112a)) (q (w 0x16fc10488970c7e 0x85c41283d30686 0x4e600e823d000e 0xb0c32d8643025d) (w 0x38e441388990a8a 0x85c00e861f033e 0x187c4b78887000e 0x42a097c007042e)))))) (q (q (q (q (q (w 0x4e409788950b12 0x7600e8305047a 0x4be2b285770031 0x369209cc3db13f5) (w 0x196c396837516ea 0x23f4484896f1bca 0x17ca0bec6a3194e 0x89421f82f711b6)) (q (w 0x72633f86750446 0x88e2ff821b12f5 0x8c624d803f112d 0x342121c4d70801) (w 0xadc06b42758116 0x168a06bc3a9055a 0x2ac1e68a7d0e9e 0x14440e284d88157))) (q (q (w 0x220c0ff812d0086 0xe4413440438bea 0x9a619982ba838b 0x73a147c26b1105) (w 0x369c11f42c38306 0x11cc3208bb3126e 0x1bbc433823f83c6 0x15f44438c49042e)) (q (w 0x12042d1859b144a 0xc1c44680190486 0x219a17bc5d11536 0x336c26787e3191a) (w 0x174454d859b118e 0x2e7c2418658876b 0x221c433823f0c42 0x223462283b70dde)))) (q (q (q (w 0x312444985d11536 0xbdc2c383b4847f 0x3124449823f0562 0x109409b8608847f) (w 0x311437588ed084e 0x2a6c1da82b109ae 0x222411f857d0ba2 0x166c2678658826f)) (q (w 0x224c30f89ef0a9a 0x222411f857d026e 0xa2a09bc5d11536 0x227a11fc517000e) (w 0xa2a158c89301be 0xac4003886701be 0x197c38c8a908517 0xc3c4c08da70cb6))) (q (q (w 0x8fc43a8893067a 0x1a0411142f78516 0x292c458868f18ce 0x197c38c84870f92) (w 0xbdc1ab8da70cb6 0x88e145823f10ea 0xfea11fc03f07ad 0x564348835717ca)) (q (w 0x23fc10b428b8b16 0x141c20480ea85ef 0x8dc11380750fe2 0x342c40685fd00b6) (w 0xbdc34184e51bb2 0x162c0dc828b109e 0x20e434881590a82 0x3ae27f821710ea))))) (q (q (q (q (w 0x2b2145c223000e 0x342c1a382270482 0xfb400784370d06 0x33f4294852b080a) (w 0x56466e852f1b9a 0x2064211858b0d22 0x88c27f80eb0516 0xf2415082a50556)) (q (w 0x3e1e2829d04ae 0x35ea056c6770505 0x52c0b940eb83ae 0xe5c008414b8106) (w 0x75e03682388023 0x8241a48c390609 0x187c31f86a31496 0x906231895e8447))) (q (q (w 0x22741b0814502e9 0x47418282d682eb 0x4742c7428b871a 0x19c11b42a183ea) (w 0xf141a182090bd6 0x3532155c2d907ca 0x90415587e5023a 0x90614582a11086)) (q (w 0x1f3c041895f02e1 0x67c18485e703fe 0x904434811d070a 0x5c620c86ce8107) (w 0x7fe27a84f30889 0x1bca020c3970081 0x202412780190af6 0x6f43f7836b0ada)))) (q (q (q (w 0x9060b8880b10e6 0x1642fb86a31065 0x9ac508857d1106 0xdac12184190da2) (w 0x9041ed8b331176 0x93e50881ce8483 0x9040b8816f1015 0x1b42145c06701f6)) (q (w 0x15e43af42a18b1a 0xa842288515195e 0xa2e20c846d0516 0x2dec145812f19c1) (w 0x19c12081711016 0x128c21a8042825f 0xdac12184550ad6 0x3382021c12f0832))) (q (q (w 0x64a021c0430256 0x18d4221805d01a2 0x17623686130882 0x1740ff8435051d) (w 0x19d4341867f09ea 0x37c02180a30972 0x117430285f708aa 0x1064097836b0486)) (q (w 0x1cc0b740438ada 0x8b4292831e80bb 0x207c20c8844825f 0x150c28a81d50812) (w 0x1c5c4d6838d0982 0x20f419187f7037a 0x15b4043888482e3 0x37c421803b0d26)))))))) (q (q (q (q (q (q (w 0x8b60ff850e8327 0x211a120c49712d2 0xfc42be828b9892 0x1a4c379896f0b32) (w 0x90426084970076 0x210c19180870326 0x47c0b8428f81be 0xa3c27187db11e6)) (q (w 0x125c043883d0482 0x21e06f88430326 0x21c426881102fd 0x160451c41718b16) (w 0xf242f186c082ff 0x395c37189a10b02 0x210c24c883d1472 0x211c31f86a302e2))) (q (q (w 0x5c6043884d0016 0x22d432683f90b35 0x13041cb83b90ada 0x126441e881102e2) (w 0x16620b8c087109a 0x1bac2b582610486 0x21c4268171003e 0x18ec2bc81d282e3)) (q (w 0x213430084190d16 0x1bac2d14193810e 0x90c2b58087109a 0x21340c986eb093e) (w 0x2c1454193810e 0x213c0b8857d03a7 0x21e043884d0326 0x2ea46e280610609)))) (q (q (q (w 0xa9433383c500a6 0x28e437380f30412 0x18fc42484731766 0x210411f80619086) (w 0x14c6e240f3810e 0x5c668d884c80a7 0x20f20c9c38f05d5 0x3124427800701e6)) (q (w 0x9061e48e4081e7 0x21c420800b0979 0x1efc20a809884c3 0x90c0a483d508a6) (w 0x17dc2d588111a8a 0x98404cc4370d1a 0x26da079c0f3108e 0x9c2130c1070f46))) (q (q (w 0xf0a092c63f024a 0xa2e31f85031b3a 0xa3e1c588130ae9 0x15f4049c6910125) (w 0x3cc31f8c17078a 0x492150c099108e 0x19c433d8527084e 0x30ac1e141258daa)) (q (w 0x1d4437182710f16 0x9141ee84ab04e3 0x187453586590e4a 0x15f44248e57024a) (w 0x49631f838d0a2e 0xf0a122cbed04e1 0x182a138cb75053e 0x12ac138824506ea))))) (q (q (q (q (w 0x2124535865904fa 0x1b5a14fc63f0a2e 0x20f414f861d0dde 0x211c079838d024a) (w 0x496150884f0132 0x10ac04688cf0fed 0x2892046c0871082 0xa9632c829f899e)) (q (w 0x15f442481630489 0x2320b1c63f0a2e 0x23cc371883d078a 0x196407486630a6e) (w 0x12bc25586570bb6 0x18fc2be816308be 0x9fc14f865e811b 0x3a631f82a50c7e))) (q (q (w 0x1f2429d800f0dc5 0x9c42558a6b090e 0x18fc074808d0516 0x211c07985af024a) (w 0x55a046c2a10132 0x1a24079857d0cfe 0x55a04cc08d109a 0x213434480f30afa)) (q (w 0x15f448640e9811a 0x6ec019837e824b 0x36020abc41d0c02 0x55c2e586d90066) (w 0x494202841d0b8e 0x26407484f909ee 0x2044046884d0c02 0x10c4046c0f30afa)))) (q (q (q (w 0x5c404cc0871082 0xb7c0de84fc81d3 0x20f400588c70fb6 0x3a43fb81258932) (w 0x2134420823f0afa 0x23442180870132 0x35743f0408d81e6 0x213204cc63f0cca)) (q (w 0x210411f800503a6 0x139c22540e9810e 0x2342a685af047e 0x16042bf823f0d46) (w 0x3a6043884101d2 0x3a607482a11085 0x3ce300868914a1 0x2340748573109d))) (q (q (w 0x15841db8532811b 0x113451240e98ae2 0x31bc0a381730ba6 0x213a074ccdd01d2) (w 0x21142a6857313de 0x90c5124157811a 0x18fc0b1c8471a8a 0x1bbc427861f02fa)) (q (w 0x21144248157092a 0x190c0be4171811a 0x187c424888f0f26 0x18e20ddc08d108a) (w 0x231c47981bb064a 0x38e44dd85510b16 0x210442489ef135e 0x5c441e8517010e)))))) (q (q (q (q (q (w 0x1a8c04688450c3e 0x14b20abc157109e 0x1f6c47984cf037a 0x6ee2be88c70b36) (w 0x15cc0dd806102c5 0x1fdc0b8883d02ae 0x1242030c51701d2 0x26bc4dd87251bca)) (q (w 0x1032074c61f0d46 0x3141f541098212 0x153409240c38186 0x21342be86a30d7e) (w 0x234422861f000a 0x21040308843047e 0x312411f40c5810e 0x21340058847018a))) (q (q (w 0x210c0438841000a 0x51411140c580c2 0x3143fb83610d16 0x2c24c8847107a) (w 0x2344228005109a 0x21040308843047e 0x16341be4061810e 0x23601787e2810f)) (q (w 0xec2062c7050ce5 0x220a092c9550e02 0x35fc1d485c5095a 0xcc44608305106a) (w 0x96c093820a82af 0xf246d6415782ae 0x305c6248ca71cae 0x58e35189af0c7e)))) (q (q (q (w 0x4ac19585911609 0x2d944f7838d0a9a 0x58c40280171006 0x1fec40380050ffe) (w 0x16042594171860a 0x20320ddc3030c8e 0xec1c1417182e2 0x342a0b8c51702e2)) (q (w 0x74e0ad821f07b2 0x16c0ea85c30655 0x162c10481b90466 0xc141e281591752) (w 0x2a400b88028417 0x24dc37288050cc6 0x2a640382411766 0x170c093815b1839))) (q (q (w 0x9fe3fa80170baa 0x20145358ac711ad 0x16cc054857d04fe 0x1fec11482db0416) (w 0x2a62b9834b0d6a 0x1ffa105c35b0529 0x200440180e904da 0x1dc4028171002e)) (q (w 0xf1440389090c7e 0x182074c3d30ff6 0xfc3f2426d8b92 0xc03c427f8fc6) (w 0xccc04140798276 0x95612a80608107 0x1820fac1f500c1 0x18214fcae915f2))))) (q (q (q (q (w 0xdd45f6425184a2 0xc7c335850a8543 0x1b62152c5a90c16 0x10e42788cd30782) (w 0xbde00780b08557 0x14da184c4870805 0x29644c0430f890e 0x8541d4432383ba)) (q (w 0xcc41828d1f068a 0x1fbc00287e2867b 0xccc2f2437d8fca 0x1a2c1d7437f823a) (w 0xcf619e85848707 0xf645e3815518bd 0x15245088513015a 0xc142b6812b0bb2))) (q (q (w 0xcc64443858cea 0x1f0c3f1815f013a 0xf6c0b88005037a 0x57e0a7815506fe) (w 0xcc01c891706f9 0x57c40087cf037a 0x1a4c1bf8155029e 0x230c1f0823282bf)) (q (w 0xd0c030857d0412 0x57a1d8c947157e 0x75459083b11ade 0x58410b838d0752) (w 0xd4c2e680ad077e 0x19d4338820f060a 0xc62056c691070a 0x57e0aa810b000a)))) (q (q (q (w 0x58618c80050f9d 0x20720b8c1711001 0x6c400a818d09c2 0x83c19f8057034e) (w 0x5605786750ce2 0x27c19fc4e306dd 0x541a18b2106a7 0x5c400981bd06fa)) (q (w 0x49c08a815f02c2 0xf6c3488385015a 0x2072009c69306fe 0xcbc3e181551552) (w 0xc1414281ad013e 0xef40c78198815b 0xe34540415f813a 0xf2c444816182be))) (w 0x5540a783190f86 0x1a8c0568b210576 0xc14410802f042e 0x15b)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8120885333),(3,2072769),(5,2040039),(7,68177841610799),(8,7858875980883390013481),(9,9113520301268770652193),(10,9113443756023661863047),(11,15504023604),(12,14631420108),(13,657604719426961424),(14,117661972832342),(15,16913473660),(17,3136185197056112009221),(18,10773348923201055662093),(20,722987208043732520057752944644),(21,869298094524063793),(23,139102449180756),(27,8117486230121823289488),(29,139102516093015),(30,1139537709519003701),(31,16979255381),(32,563009331411722260),(33,136354811519096),(39,30528476340580330452099078),(41,32039153918680209994088487),(42,104465953792135),(44,127557309071495),(46,184665178586120197),(47,136903425425432),(48,1376296),(49,1040437629144154287),(59,68723839320117),(60,688374454119786135678038908934),(61,8449478081654073696308),(64,1819522976048488501),(65,1031441972680376372),(67,140752254001297),(70,139102448680976),(71,1745049),(73,999917327527821415),(76,135254359466067),(81,163),(83,8707854109071898083461),(84,76472491055351685236203544),(85,140754133115000),(86,609131184682112815051360075828),(88,8187789359),(91,139103523479604),(93,113812205592726),(97,364827307971584009),(98,3099395315889243996164),(99,663550369790256805917331881988),(100,247613700556247612757293187076),(102,1769943792292634630),(103,792729751416569992),(105,869298643609600052),(106,959335446885081129),(107,62871116241410787239854132),(109,876630),(110,999894786331918486),(111,1761493),(112,722987208043732522256977526788),(114,571997516385011600611828056214),(116,860271100101074968),(117,490921499461754888),(118,454917993894682649),(119,14765695110),(120,8523364137138834784388),(121,139104932896983),(122,32040260880973162265190441),(123,9335160511064878801074),(124,117660697436246),(127,1824004580007124998),(128,116011228922022),(132,55531041890309),(133,117657878691926),(134,25389360857959355314749446),(136,84122639949876),(137,17181663445),(138,10000425012),(139,14295408774),(140,8412201745201760739369),(142,10268876852),(144,138546787024920),(145,1139536064412590180),(146,262462935328608892994501885958),(147,10000310324),(149,14295408692),(150,117107988668468),(151,2150190449655060461316387402489860),(155,8412670144852110508085),(156,1121513967912951894),(158,67074571862063),(160,1819512527936544812),(161,118209849270422),(164,127557980176517),(165,118207768854663),(171,1116997172534902836),(175,56826302603831613651460148),(176,3732337269699377023419447111360564),(177,563008234450509889),(184,7896071238247147536408),(186,117658012811350),(187,66498041373286456242569352),(188,9335092958718191763509),(189,968375086095712308),(190,68726859595882),(191,67077122220111),(192,16980426854),(196,125354057506916),(197,120406590775440),(200,122407170722233866495664149),(201,35738087759892),(203,117108995465268),(207,12953559092),(209,127006345150599),(210,105016045478050),(211,113812205387921),(213,106115221364886),(214,12684992564),(215,16711688345),(221,563006584109260870),(225,4538191810746502094868),(226,15089999660526313381934),(227,136901949448244),(228,1040452474363306119),(229,8707894651364148551732),(230,175654130839355399),(231,9798992004),(232,9076766473643772321895),(233,118209446797447),(235,216195324518277127),(239,309521885969958424293100961836),(241,56631627259949),(243,2040001),(244,10773348923201055662084),(245,10773348927599370608644),(246,95119098552372),(248,414377898989232148),(249,92919806599220),(250,125905154768936),(252,95118829854772),(253,125905692565556),(254,2662693),(255,117112150016204),(256,774711505958502453),(257,1026915284316102788),(258,454899300452180009),(259,1026915284114505781),(261,16711983297),(263,16779010258),(264,846777896962129972),(265,120410818969748),(267,138552828133500),(272,136901613322264),(273,74355726983727489854775361),(275,1035923583082487942),(277,37480611523167832051925012),(278,990909029835964564),(279,84122707067026),(280,9335088446873300566118),(282,12013584516),(285,563006585048571945),(286,12953526324),(287,8322211925),(288,6308765743),(289,1786065),(290,272378848977420079788173148204),(291,120958896783493),(292,1819512527936462880),(295,14295285892),(296,8560118003803140194344),(298,8560118009300698333224),(300,12886237208),(301,136349576364152),(303,135802438254779),(304,4612176957519572533273),(305,549493036447866899),(307,106115221471367),(308,1107989972206665780),(309,1745029),(310,125906698272808),(311,1135045110847455431),(312,60480052142127),(313,968380033898037300),(314,936828446616682629),(315,102266259734690),(317,6913040429),(319,1139528367697166352),(321,828760198978109492),(322,101166680678452),(324,562985691106353193),(325,6912868399),(326,8560320682279919001733),(327,999917328602243206),(330,16711983288),(331,14698070158),(332,84122639843412),(333,1892567),(335,1121465033470476341),(336,7382474811),(338,2515281264668874036450025921691668),(341,9335052418626105172130),(343,14429642884),(344,138546787303508),(345,262472003637517751442032934956),(346,1107986675148177460),(348,131407009210574),(349,1107989974287040564),(350,9335083923479846879284),(351,16040706191),(352,1237124),(353,10402971780),(354,35737282355232),(355,563008234316275765),(359,562985690569449504),(360,56628070424613),(361,963886878691368984),(362,292766964148019217),(363,846777896961998900),(373,32989308690452),(376,1035945576267456614),(378,864792293793644608),(379,68177909194799),(380,16711622708),(384,309517049787042102961060036652),(385,8389271631),(386,1466420),(387,1802447),(388,37178490820791708880085070),(391,37480722248666069948809260),(392,950360687451996212),(393,117111142457365),(395,9335034403677772824780),(397,106115557072948),(401,88859811332358983733592105),(402,8389255216),(403,9335178530960543686844),(404,283753167957860360),(405,846774597487591476),(406,846777896022474804),(408,12416524340),(409,12416393268),(410,9150449853404493840437),(411,1031430430359044148),(414,4990017520497907000120489203105844),(415,9731932295),(416,68176097026096),(417,104465954029718),(421,16980090932),(423,68723033874452),(424,139100905906228),(425,11611021447),(426,103366442385460),(433,563005482315620372),(434,7859159753297231028276),(435,7248150575),(436,13758505095),(437,15369724117),(438,463926291318824992),(439,114358941220999),(440,1135024766794563636),(441,136901815468084),(443,8188166191),(444,2535603290470952680485948456607790),(445,51682885181459),(446,1117010369560313872),(447,1253428),(448,10000318516),(449,1121497472352550964),(451,105562780344361),(452,68727664451629),(453,1818829),(462,1139537163924217958),(463,14905527693099577851948),(464,37480611392548597437677612),(465,137453853434069),(466,106115557081250),(467,9335178527112722497698),(468,103915527094324),(469,382841706414252057),(470,139100905914530),(471,1107986673470439476),(473,17181941975),(477,139100570034228),(478,846777894210412596),(479,828760199582089268),(481,67627347927078),(485,8449437545956878884916),(487,7121240438656440869006),(490,9076843046387410665607),(507,309517049860838085356111241262),(509,118210453504178),(510,1117012568382251128),(511,9445602261630832140389),(515,125908377247892),(523,1810638),(525,4612163449471684411454),(527,10268885125),(528,1139547059529613432),(547,136354408792184),(548,4612185977915450015790),(556,3984951625818382401577),(561,125904350126132),(563,562979093835259945),(564,138003138920510),(565,1837526928123871308),(567,923326993851793540),(568,1153060608130384091),(570,932334193106534532),(571,32644797577758419146113068),(572,50583239294995),(573,74356059178270146623193238),(574,1031446375224221858),(575,17181614285),(578,8560320695476474364040),(582,454899300049461268),(585,16980287621),(590,8449455563653923258420),(592,8389378095),(596,1468287283748200454),(598,846777896961876020),(600,95119098388615),(603,968383332164452484),(605,56629546967087),(609,101159297933335),(610,16711868609),(611,563000535318700052),(612,66801010639396920578080901),(613,136901949571124),(621,14429610036),(623,609136625549358378688950116360),(637,9187586532082493587591),(640,136901815214132),(641,8187936815),(652,4611951759945145458694),(657,963886881375723584),(660,122060220711062),(663,14430101654),(664,558512881428783188),(667,37480722248663321169739820),(668,52232909922324),(671,68915560921586090655162420),(673,103365100077108),(674,106115489988660),(675,391835709717291015),(676,7859141735599918301236),(677,1026922426577354792),(682,191323345494100),(684,37480611536681379847323724),(685,127558852821127),(686,136903627169844),(687,127006344945716),(689,125906430828596),(691,1116976830026424440),(692,1040453574143000708),(695,127008962683044),(698,122060220670106),(701,139103590523025),(708,1031425481684066356),(711,101166076821556),(713,1112492474402897972),(714,76473819184907197804101684),(720,16979796020),(726,15436906723),(728,55529900974116),(730,35738154696721),(734,292763115857379348),(735,1040435979876483124),(736,562985691106189329),(737,684629065969598488),(738,103366442246196),(742,1112492474402766900),(746,1139536061325803572),(747,7181180969),(748,117110337724468),(752,139100570148916),(753,4612176960270029504558),(756,1044962122512515238),(760,1071984270166769830),(765,959370087072161844),(773,37480611406061045989883948),(778,37480611406062145702838309),(779,56631426015279),(780,562985691710398505),(781,43984559145005),(788,74356059151247448944689204),(790,139098154172468),(791,4021867640762514702414),(796,3911137635074820390988),(800,56631627538511),(805,17181909185),(806,120960574963764),(807,16040706222),(810,12027772588649064611918),(811,6375989296),(835,46733271146501),(847,486444288650149893),(855,29139474259987),(859,139100905013300),(865,15369674900),(867,14966300775),(872,14899912912),(873,29140346839060),(878,9187347844598898417765),(884,140754200477925),(886,7248404528),(890,213856219611140),(891,722987208486467894123423760388),(892,309518561423967999809286422572),(893,218254266122244),(895,1751958533056086060),(896,222652312633348),(897,3318039),(898,224851335888900),(901,3318025),(902,118209849376915),(903,3318029),(905,3318031),(906,4021845121114304888878),(907,35738154639377),(910,14905446628856040955950),(913,103908211236896),(914,7248289839),(915,3350807),(916,262473513614020486333089488900),(917,59380540645417),(921,140752253493343),(922,3318049),(923,59378997141545),(925,3219749),(926,3252517),(927,12818792551),(930,32040297616812779986280454),(932,3252519),(933,1153043564357197884),(936,1769972931565568044),(937,139103120875733),(938,1783483730447679532),(939,77380587498685011130130452),(940,1819512527466643500),(941,1842030525603495980),(951,262462935697620342260434788358),(953,22542538711057),(954,74356280539201229489848452),(957,103366643581068),(958,115458788458643),(959,138548599619708),(960,3252549),(962,3318085),(966,3252551),(967,3318087),(969,1824016129241759820),(970,218259904036963),(971,1783483732595425356),(972,224307217989731),(973,222108194734179),(978,3318097),(980,106115691282594),(982,14610384314611744284750),(983,3318109),(987,3318111),(988,17181663440),(994,1459212463857246217),(997,1135029716409483388),(999,963850593599782998),(1001,684627416702812184),(1002,6107619350),(1014,495452589698260999),(1033,113263389139078),(1035,139102651064468),(1038,936828446482432135),(1039,68726255288356),(1048,1117010369560707136),(1071,391835709247488007),(1084,1139527814585942150),(1085,262461424171356899302904479748),(1086,262461424171356899304313880582),(1088,1117012568181407864),(1089,1116972980930379896),(1090,1135043460304855232),(1101,138001461330070),(1106,114362363207689),(1114,14765695123),(1116,35738288857105),(1121,8389378110),(1123,14899970193),(1124,6308913214),(1125,144128933447737351),(1127,382838957635182617),(1130,307042378892522854974721736748),(1132,32040039488517980377677844),(1134,138003474981012),(1136,999893686149103761),(1138,954847243776589908),(1139,141303955292224),(1140,32039854985043497118449708),(1141,1117013667827253368),(1146,101709120864280),(1150,8389509214),(1155,37783433345942191002468412),(1156,8389509182),(1158,14899929223),(1161,139102516428953),(1165,10847144908894574551076),(1173,1116976830361927800),(1175,14905446644799228059701),(1177,3252503),(1179,6912983102),(1180,139102516822164),(1192,6308741171),(1199,84122774044758),(1201,118209849352342),(1204,14295867540),(1205,84122707067025),(1206,8389361724),(1207,8389492796),(1213,9076843046387410387110),(1214,262474119405294048980687765580),(1216,454892702644117542),(1218,32040223973969267557703684),(1221,16980336855),(1223,1139538264443338957),(1226,463926291520200745),(1227,68726255394893),(1230,1044949475913769093),(1232,6912958551),(1235,8389492828),(1239,68727664549933),(1240,562985691106320416),(1243,414377898519330841),(1245,68726725025851),(1247,95669055668379),(1255,4612100396326712680473),(1259,454899300049428518),(1262,382835108740366361),(1263,106113140965524),(1266,9335097462319832473764),(1268,414379000178581529),(1269,1842001386330562566),(1270,68727664844892),(1271,8389435484),(1274,3910998008641085620268),(1276,990909028627521669),(1278,8560320698775009263749),(1279,1328606425530335248),(1282,936845491127328910),(1286,1126035161941188755),(1288,1745043),(1291,9335043388883439091857),(1293,113260906021007),(1294,292756517445337105),(1301,15905701936),(1302,1044949475913932933),(1308,8188125278),(1312,14430027923),(1315,122406875367138913148878854),(1318,136905708314808),(1322,16040648878),(1329,6913040422),(1330,292768063391211537),(1333,7248601136),(1343,12349284485),(1356,9335043388884110295188),(1357,126458065182804),(1365,96766755192968),(1366,16980287635),(1367,15503335559),(1370,1040435979876712623),(1375,122058140147862),(1377,990895283188695173),(1378,56631627399206),(1380,864788446912512165),(1385,60477233561645),(1387,9150242661430939549736),(1393,1130533264211607716),(1395,563017030409134125),(1396,2039977),(1403,22542404493329),(1404,563005482785480745),(1409,35738154770464),(1414,382843355748802580),(1423,876592),(1424,12819202210),(1426,387322213545590788),(1428,1761427),(1430,10847149441632870662150),(1437,56631425687559),(1439,1026918033095172228),(1445,454907547460436005),(1450,135252279582870),(1451,88859811116179601865359365),(1453,876624),(1454,454892702778163205),(1458,8389435452),(1459,1135032464650698812),(1462,8389484636),(1464,68725651243067),(1466,8187682863),(1471,3911115112128344326160),(1472,127008492937429),(1475,7181475876),(1480,463893304023654407),(1483,382828510462550021),(1484,59380540940324),(1486,1459212464192790532),(1489,55531578957860),(1492,118210252128422),(1496,876638),(1501,130857387729111),(1502,56631627014151),(1504,68723839295520),(1505,4501496501875354517541),(1508,9076667380160198443158),(1513,454889953395154949),(1514,127008023158934),(1516,81915763957782),(1518,14966300734),(1523,5476443726140886613743508215889926),(1530,981902380337037398),(1533,104465954029703),(1536,1044962121573073032),(1537,936845489248256133),(1540,91812442480648),(1542,486444291670548557),(1545,127557309087877),(1547,8389451838),(1549,59380540940329),(1553,26391030702085),(1554,16040730798),(1559,56631426162767),(1570,2097359),(1572,8389451870),(1574,1035950524204638342),(1575,68726859538480),(1578,68726724976693),(1590,74357719601440899886153894),(1600,9224480048822248685746),(1601,1035925232349929606),(1603,999903582089298055),(1610,563005483121025065),(1612,136904097628353),(1616,14765695109),(1618,14765711567),(1619,68727664918605),(1627,70125593703468927250366550),(1628,1062977070777933988),(1630,47833453633555),(1636,441403896880578610),(1646,1761415),(1648,125908847075476),(1657,14899871949),(1660,60478508769321),(1661,309517049676330112222369390638),(1663,135254628819094),(1666,12349284487),(1669,968378385436033174),(1670,68726255263797),(1675,105561505751093),(1676,14765654111),(1677,16711983257),(1688,1040435979876712614),(1689,292763115857453076),(1692,10847149439983603220486),(1698,15503941847),(1699,68725315878991),(1704,122060220711065),(1706,563000534513369133),(1710,14966276199),(1723,55531914502212),(1726,101166815166614),(1740,139105000063164),(1743,3984951630216428855321),(1750,32040039493016630860300332),(1752,68725651284021),(1760,1475820599486753849348),(1764,32039854985043494433767428),(1766,14899929235),(1767,454892702778335252),(1771,130306893258900),(1773,3911128627875431432268),(1778,8188166223),(1786,8389255239),(1790,17181688021),(1798,382835107062530056),(1800,136904567349432),(1809,103908211294240),(1818,12349284488),(1823,68725584339012),(1828,454917444138770437),(1833,382843355748802585),(1835,7382507579),(1838,68726792265790),(1841,9335115471767988977758)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c8435181610575 0xeec1428895042e 0x209418281270796 0x1f3c02b881c82c3) (w 0x2c841d4809f0b8a 0x42c15d8349056a 0x2b4002882502c2 0x1a4c1be84e3060a)) (q (w 0xdfc0b881bd0026 0xf6419e40ad87b6 0x4ac2ec854905ae 0x4c18280ad0ada) (w 0xa143ba8528815b 0x136c5aa82bb1642 0x4c05681590b16 0x138c6014013860a))) (q (q (w 0xab40e780ad8166 0x3420b0c14f02aa 0x49c1e5809d0a7e 0x83c12d83fd02ae) (w 0xd1408086710d16 0xc141ec80b302c2 0x73c093815e8203 0x28c0a781550752)) (q (w 0x298a080c0130202 0x200c0afc3450412 0x1f4c1df83cb1642 0x20140aa814f0b86) (w 0x964405800b0d16 0x4c1bf83db060a 0x1f9c590815e82c3 0x3409383cb050a)))) (q (q (q (w 0x2c345801b0fd2 0x6f43f78155029e 0x4c182810102c2 0x1f94111823e801b) (w 0x1f8c00d87e70aba 0x49c09581150ac6 0xe0c3f48b551642 0x1fbc005868b0996)) (q (w 0x6e0068013037a 0x20042dd861f047d 0x754401855d0b4e 0x17c59083730ac6) (w 0xad409585c30752 0x1a2c2658383100a 0x6c12c880b0016 0x34009837f07b6))) (q (q (w 0x8645648aaa8037 0xf6c0e7805700b6 0xea41b98115024e 0xe0c5aa8349056a) (w 0x6c00683050d16 0xa142e2888280af 0x20d41ec8b210752 0x1df405688828203)) (q (w 0x55c33a82271906 0x40415d85bf0686 0x35c2e640ad8702 0xaec1a18055002a) (w 0x281459f8210802b 0x2c841d485630962 0xa5c1fe801507b2 0x20d40568009015e))))) (q (q (q (q (w 0x4c006801b00ae 0x7e41954009860a 0x170c3e983a901ba 0x162c0dc805b056e) (w 0x5641828d0b09b6 0x202c0b8825901d2 0xf6c1bf800905f2 0x340548120801b)) (q (w 0xdfc1ed880b02e2 0x24198806105f2 0x2e421e84cc801b 0x641c084cf0c7a) (w 0x18dc6eb87370cb6 0x4e4c582db0c3a 0x2419c83c508d1 0x540098d98802b))) (q (q (w 0x15cc1a5833100c2 0x2da009c58b0012 0xe0200ac12b057a 0xdf450b809f067e) (w 0x6f400482f90026 0x541328573001a 0x321c6854013860a 0xdf200dc1550b16)) (q (w 0x17541c0801b06a6 0x27c1b74057860a 0x279400d844f06fa 0xaf457186790702) (w 0x15c1d381fb0c66 0xc1413280150026 0x6f400482f90662 0x398a009c573001a)))) (q (q (q (w 0x161c0028bf50c62 0x2384017863f0afa 0x15cc1be8421034e 0x18c419340159642) (w 0x2ec10f80191136 0x5409582131532 0x6040aa85730696 0x561828b210346)) (q (w 0x2bc0d8818d067d 0x542ea80b706fa 0xb0a00acb2102aa 0x18b42a1819d0072) (w 0x6e2b9834b0702 0x542c581d301b9 0x4c182801b02aa 0x6f400482f90662))) (q (q (w 0x6ca009c0a3001a 0x11d200ac1b70672 0x654068836f0116 0x2d404380150306) (w 0x11ba00ac4e30b1a 0x66c0c181a904ea 0x167c05083690702 0x1ee400a84170032)) (q (w 0xbe437980a309c6 0x561ed80130012 0xdf400c812b12d1 0x105c2ce858b0b0e) (w 0x1fa400b87e68037 0x4c379801a805f 0x340de801507b6 0x269a00dc00905f2)))))) (q (q (q (q (q (w 0x1d2c2a683df1cba 0xba01cc4cf0b3e 0x33e439b863f0c3e 0x1fc400d858d0072) (w 0xf6c00986f3002a 0x24198806105f2 0x182004c00d037a 0x8fc298400d95d2)) (q (w 0x560ac810a8027 0x1df200dc39d0461 0xc14314402f829e 0x15e5aa847a8073) (w 0x13ea043c0a308f9 0x274264409f8d16 0x2a605184848143 0x1122056c2a304e1))) (q (q (w 0xabc07840b58c8a 0x2ee351813c8173 0x1162068c4290375 0x41401140d78c42) (w 0x3c617480608047 0x182080c1ef00c1 0xb8c030410583da 0x4f617780608217)) (q (w 0x1820abc60300c1 0x17e4030415f8c0e 0x5c6302806082c3 0x1820c6c5ff00c1) (w 0xd5c030418f86be 0x6661728060832b 0x18204ac09500c1 0x2240304097812e)))) (q (q (q (w 0x1f603e80608113 0x182042c08500c1 0xd74030419b83e6 0x6c619880608353) (w 0x1820d9c21500c1 0x86c03041b7843a 0x74e0fb80608377 0x182048c09100c1)) (q (w 0x93403041ed8432 0x7ce125806083df 0x89a030c25300c1 0x8a410141f78452) (w 0x7ee114820083f3 0x1822100c22905e5 0x8a419a42038452 0x77e30681de8427))) (q (q (w 0x8561cd80eb12dd 0x171c2e5829303f5 0x8660dd85ee83f7 0x86e182833306c9) (w 0xd0a10cc68f0431 0xe9210ec1bb032a 0xd0c1fa82238366 0x6540ac83d312c6)) (q (w 0x8a61a789f4844f 0xc7a092c5470249 0x8c6081816b0042 0x1042064c66d0191) (w 0x1ea2125c5070912 0x6541288d310202 0x2ef40248e0c8203 0x15b4094819c849b))))) (q (q (q (q (w 0xfec5e482170efe 0x9dc185825f030a 0xf4c1fa80f10216 0xe3443a8839032a) (w 0x3fc23c8700833b 0x9660108b2484a7 0x97e459800b1155 0x2c40281af10d9)) (q (w 0x9c62c5888684cb 0x7da13ac1950689 0x96c1a140af815e 0x25bc44f41f783da) (w 0x203401d87fe8527 0xf401d801a852f 0x304c0e7401b8a2e 0x16ac15c84bf07aa))) (q (q (w 0x10dc3468bbb0bee 0x3165e980c48547 0x12e025805102d5 0x1a0c27a809f039d) (w 0x10ec0db85f080a3 0x65e0cd8196813f 0x5842d581d313f9 0x9dc1858100836f)) (q (w 0x944078810b040e 0x4060c681bb00c2 0x57e0c7815f0d39 0x163a0c7c67f03f5) (w 0xa9c4c0420783ea 0xbaa153c2c9189e 0x12bc28f42ad8726 0x5842f442b58a42)))) (q (q (q (w 0x63c28642b78376 0xe20c7c6010832 0x34e18d80d30366 0x2ba15cc00710cd) (w 0x163400c40af8166 0x4141aa40b38226 0x4fc08883ae8227 0x7b40ad817a8223)) (q (w 0xd44089413f8362 0x9f430d41138362 0xaf62088e3e82b7 0xba161c5351991) (w 0x604458402f89f2 0x10440fe81e88303 0x25c0d48e3483fb 0x6a62058d76812f))) (q (q (w 0x182171c13d07e9 0x4f404a82e30446 0x17dc4c74061832a 0x1bb426a42238b56) (w 0x49c561832a85cb 0x67c1c0849c824f 0x17dc2ad81ce85d3 0x21f2175c5ab083e)) (q (w 0x2c0a177c0011846 0xa2614483990012 0x9a2179c4110a0d 0xe4c5b84269829a) (w 0x1f404481ce8633 0x5c40e9825480fb 0x355447441d38122 0x70c37342559bb6))))))) (q (q (q (q (q (q (w 0xa8430541c38dc2 0xc7430a831e8543 0x57e348815e8637 0xc84246802d1309) (w 0xc2c1a3402d961a 0xc9e0518b2104ee 0x52e0a5841f039d 0xbe0a3802f045d)) (q (w 0x50e0a683610285 0xeca0a6c2430b35 0x33fc121422f8dd6 0x162c2cd868902b2) (w 0x532198c54d065f 0x15340a6c58b1316 0xf6c37980aa866b 0x83a055c331066a))) (q (q (w 0x83e27b8cff0ce2 0x5da067c199019d 0x28c4fc809d0112 0x3374652828e8113) (w 0x162c05588730a9a 0x5de32286f88157 0xd40d083ef01c9 0x15a018c0a30062)) (q (w 0x36417382ed07e6 0xd604e859f0062 0x1d5a02bca9b11f9 0x3cc433886b020e) (w 0x1fec00f88e701be 0xcc51585ce81b3 0x197a019c41d08ba 0x3963008033099e)))) (q (q (q (w 0x2ae2a6832f0155 0x564078810b064d 0x3ce0ca8691044e 0xda0ccc1ed0691) (w 0x220201bc0a3137e 0x62107c52f041e 0x9da113c52f19fe 0x28c3d442778146)) (q (w 0xb9e05183ac851f 0xe92176c0a30751 0x28c43c43278146 0xcc60518548865f) (w 0x2c8219ac0a30b29 0x28c06e43398146 0xcf6051891281bb 0xcda19fc0a30ad1))) (q (q (w 0x28c1e743378146 0x69605181a486a3 0xe21a9c0a30ee9 0x28c25b40398146) (w 0xaae05182aa86af 0x402030c0a300c1 0x28c06941018146 0xe2c29788128147)) (q (w 0x162c2ba8159121a 0x5321aec87301a7 0x131c45d414d8ae6 0x41c1ae80ab029a) (w 0xd7640580df1122 0x51c2c5838b041d 0x1dec13b420f86ba 0x8da067c0cf05ce))))) (q (q (q (q (w 0x83a173c20d015a 0x36c400f415f82be 0x192c2b980d886bb 0x228206cc01f11ce) (w 0x2c436820b13da 0xe1c271899c86bf 0x396300841d01ca 0x10540fd867f03a1)) (q (w 0xd6c07282af044e 0x18fc3448e110c02 0x13144f6886a81cb 0x364351835f01ca) (w 0x3660af820f0156 0x24e31f8d5d0125 0x2ac1ae822f041d 0x83c0a180d9041e))) (q (q (w 0xcec05781b88157 0x3660c8879a815f 0x123c072c4890b71 0x268444e41438ab2) (w 0x22cc0a1415f8156 0x169c055889d047e 0x2ac44e864102be 0x22ec2108043114e)) (q (w 0x22ec01e88af0156 0x11da0a1c0ab113a 0xde412e8257059a 0x153c2a886a302bf) (w 0x137420a80a683a3 0x3c406e803704b6 0x23a414e832707ea 0x1874313866f05fa)))) (q (q (q (w 0x139c351854d03a2 0x1843f7857d032a 0x22442a8854f07a6 0x22cc055889d0086) (w 0x153c0af403782e2 0x1af418e40a78aa2 0x1fbc01b866b014e 0x5c435183d300c2)) (q (w 0x22cc0218891020e 0xde201bc8731892 0x61412340618d46 0x3c406e827704b6) (w 0xf4c0ca832707ea 0x2afc0e9825a814f 0x6542be80a70216 0x22740bf8036814f))) (q (q (w 0xb8a01bc6a30156 0x7440ca87ef0e7e 0x376c1bc829d064e 0x169c07286a31166) (w 0x229c32089a10c3e 0x21cc055889d006e 0x22cc053897c806f 0x2274021889109ce)) (q (w 0x160447e40a78156 0x154405380e58c86 0x2ac44e80431122 0xf4c69840a78a9a) (w 0x4040488ad7061a 0x29c0afc1950376 0x50c4398037115e 0x10c0af40a79016)))))) (q (q (q (q (q (w 0x22bc053854f1122 0x50c439880b006e 0x2ad40e98234806f 0x156c4bd83d10216) (w 0x1a3c0dd818d0b56 0x95c1648476814f 0x1bea0afc06104ba 0xc7419082ff03b6)) (q (w 0x41c42f815f0d7a 0x57e2a8854f0f2e 0x22cc021889102fe 0x74635180ab113a) (w 0x22bc0e8823b114d 0x286c219845683a3 0x2942cf80350062 0x61c4418243083a))) (q (q (w 0x6e406e81b50306 0x16ac2fb855b0d1e 0x61413b403187a6 0xfd420e8247051a) (w 0x25ec018833b04b6 0x1a3c2d585f7064e 0xbf4337403187a6 0xc414e80610bc6)) (q (w 0x139c351854d0afa 0x1e5c3ca80ab113a 0x22442a888b30a9e 0x25f42d785d10086) (w 0x227427385d11166 0x22442a785510156 0x2ac44e80e50086 0x3546cf88908063)))) (q (q (q (w 0x74401888a70c3e 0x202c4398143006e 0x10c5b288a68063 0xb40a04035872e) (w 0x1e4c0838397182e 0x22440838040805b 0xbf40ef40379016 0x189c3ca81410cde)) (q (w 0x1e4c01680370c3e 0x139c2a8854f0f5a 0x1a8c45980351122 0x50c40580ab113a) (w 0x22740a180e50062 0x1c43940318156 0x15ac46340359176 0x1c5c3f789370afa))) (q (q (w 0x78c45987930282 0x2ac2108043114e 0x1b443a98242806f 0xdc49780618afa) (w 0x229c32088b30f26 0x2ac44e84210086 0x1fbc27188ea806f 0x1204405856b0e2e)) (q (w 0x1b9c0ee876e814b 0x78c2d38b990bba 0x18407780450c7e 0x1884052838f0af2) (w 0x229c40588b3006e 0xf445784210086 0xd445d80ab113a 0x22ec01e88af1342))))) (q (q (q (q (w 0x229a01bc0ab113a 0x10e351804313da 0x202c02189e91121 0xdc01880ab113a) (w 0x230c25089f48063 0x5842f640378afe 0x241a021c5ab0376 0x1bc38040618d46)) (q (w 0x376135824e814b 0x50e1f382d50281 0x5ca0b0c0f104ed 0x2244508811f0ace) (w 0xd640d54183828a 0x13742234185828a 0x311420b859d0b46 0x60c0c2803f0de6))) (q (q (w 0xc601880ab113a 0xfe40181af10d5 0x1e4a0bac1751001 0x3401841838d52) (w 0x61e650818e830b 0x47c2878ca100a1 0x11c412185a280a3 0x1bac2b9868b0dd2)) (q (w 0x6ae018818f803e 0x28440e781ed04cd 0x22403e80a0835f 0x1f650881af027a) (w 0x2260488085039d 0x21b2048c155039d 0x21aa050c00b03ce 0x6ac05081e70476)))) (q (q (q (w 0xc42b68185030e 0x1fc0c4881c8143 0x32542e087e709c6 0x6ac0c281870142) (w 0x4f62b6803101de 0x6140c380511005 0x4f40508397053e 0x1462b680310356)) (q (w 0x1a8c2a88dad1471 0x5fc0af85048143 0xb209ec4e70d46 0x153c2a886a302fe) (w 0x346c450402d939e 0x32642be805682bf 0x311420b40578016 0xc443386f100ae))) (q (q (w 0x225202bc0510356 0x4e4378820b07fe 0x2c055889710d2 0x228209cc1ab0062) (w 0x2c436820b06c6 0x21bc083813c830f 0x6ac083818703ce 0x4e4018818500ae)) (q (w 0x88436e826480af 0x1fec68282f48273 0x884526803f0272 0x6ac01880570d16) (w 0x231c38b87e4807f 0x1f9202bc3970d8e 0xcc0de8015034e 0x15c20b85971362)))))))) (q (q (q (q (q (q (q (w 0x180434583c50d2e 0x225c44a863f182e 0x61464a82db0156 0xc4005803f0356) (w 0xda46268452802b 0x231c2c38019082a 0x287418387e909c6 0x273c08386010a9a)) (q (w 0x2c055888b1142 0x6140188c9500a2 0x231a02bc1ab007e 0xb040d341398d8e) (w 0x138c0198139082e 0x22242e086010fc6 0x305c1e2863f192a 0x4e43f5403385b6))) (q (q (w 0x41c2a68a1d005a 0x5402b8033139e 0xfc0d5818500a2 0x57c40240158062) (w 0x282016cc950016 0xf1c1e486a3135e 0xb44b68d17182e 0x5d41cb83db00be)) (q (w 0x2ac01f8185002a 0x5602881ab0062 0x2b4a016c0bb10f9 0x1a3c021403184fa) (w 0xfe34181a28067 0x10e16483290161 0x22c2028c19500f9 0xc4c18c4057873a)))) (q (q (q (w 0xfc08b405f855a 0x21b201fc5150a1a 0xd04464407d8536 0x141c28483df07c6) (w 0x21a2050c1071ca6 0xb4419040ab800e 0xae444941178da6 0x233c39483208273)) (q (w 0xbf44fa86e2827b 0x57e150831d0cce 0x14e2ed80530bb9 0xa8418e866b05fa) (w 0x6163c9839e82eb 0x45a055c0ab113d 0xa8443e41178062 0x45e31f8116830f))) (q (q (w 0x62605588170271 0x68e3a48b570df5 0xfd4185810b02c1 0x42e0ca83d3068a) (w 0x27d20b0c38d16cd 0xab460b834f0976 0x5042478190834f 0x1dc4b6821512de)) (q (w 0x8945fd4077872e 0x6ae00282968323 0x46630686110231 0x6d644b80f310d9) (w 0x74662a862f0631 0x2320e9c08d0561 0x19ac59d41e38076 0x1f9a105c87d063a))))) (q (q (q (q (w 0x83e3f287e91776 0x85629b82e50cc1 0x602110c0071151 0x8d60ca8221014e) (w 0xc7419082ff04b1 0x4ec118423b808e 0x93e023816e848f 0xc8212bcbc3063d)) (q (w 0x2d740f282fd0c16 0x93e127816883cb 0x1a40b5804d0195 0x1944329824f0382) (w 0x14e404d840f0b72 0x19ac4a882b308c2 0x1c3c39a831d10f6 0x1d6c3ac860b0f0e))) (q (q (w 0x67204dc1e50c86 0x26c17e831d000e 0xc6c17e89f48137 0x624158409b8136) (w 0x8d404d80fb020e 0x62606f81388137 0x26c0af819d820e 0x141c0c4409b8156)) (q (w 0x2ac25586590b6e 0x1884606865882bf 0xc7c0af81848313 0x6240ce8235063a) (w 0x198c33286a90dce 0xbdc00780ab0cce 0x8d404d825d0c8a 0x13e4044409b802a)))) (q (q (q (w 0x90c2c5852708b6 0x10dc0c6868d1a8a 0x26e04d886d10d2 0x5a40b7824f00f1) (w 0x35141218c0080f3 0x57e0198895031a 0x1554269853d0f25 0x19bc12b80ed0cc2)) (q (w 0x39c07186df0db6 0x4ec16f88b905fe 0x190c381870b00f2 0x19c0af824f02d2) (w 0x38e31e818102de 0x6160af8095041d 0x63421b81bb0be1 0x1f9455780dc8313))) (q (q (w 0x6260c48887033b 0xf7c1f08b4b0641 0x135446c86a90dca 0x28407681a90f26) (w 0x38c0de81850312 0x2860c0863d0c86 0x188412b84d10305 0x39c32d865f0dee)) (q (w 0x4ec16f806f05fe 0x5a4381870b00f2 0x1e639e824f02de 0x2e0444a856b010d) (w 0x2352071c2b103a6 0x14e42c1845f0956 0x672071c57d01c6 0x7c20c1c1d31702)))))) (q (q (q (q (q (w 0x1e4c2ab865707c6 0x60c07681a90a72 0x6f40e1857d01c6 0x1ec43dd80a100f2) (w 0x1d6c3ac87550f4e 0x31a03cc1810326 0xb7c034816d009a 0x1c3c3808189009b)) (q (w 0x3f408381810492 0x622034c0790206 0x41c0c08069037a 0xcbc0e9406980f2) (w 0x11402680a18562 0x1340de80a0809b 0x1d643878701008a 0x3f4034863d1cae))) (q (q (w 0x1e407d81070206 0x1a60018246809b 0x197c32b83090161 0x1c9432282410792) (w 0x26c02680798596 0x2904151404d81b6 0x28650681ce8137 0x10ec04f82bf00c9)) (q (w 0x374183877f0112 0x6ec2b6826b1422 0x145c02b818d042e 0x13400d8065802a) (w 0x6f4046401b802a 0x31e19c8ba8809b 0x31a071c28f04e9 0x9e40dd82190d02)))) (q (q (q (w 0x6c0c08437031a 0x3b60ea8cb6818f 0x29c18680890201 0x6ec434819501c6) (w 0x4a406740e38d1e 0x27650881cf013a 0x102444a81d502f1 0x41c586848d0642)) (q (w 0x254557809d110e 0xe5413c82d50fca 0x6c01e827901c6 0x6e00a80c700ae) (w 0x31c00d8065113d 0x1bec1ef824e8037 0x19b427588c9063a 0x117c23085830456))) (q (q (w 0xc8c48d821503b6 0x1d543d287b70e92 0x36c16d80790eb2 0x602032c193143a) (w 0x34cc03240798536 0x15c01e80aa80cb 0x1f9204ec01500f2 0x22d40e78a1d155e)) (q (w 0x7fa063c26b0ae6 0x3ec49c89690392 0x9ac45a81cf018e 0x41c03240c78ae6) (w 0x6c04e80c7110e 0x5403c8057007a 0x643e583a2807b 0x894209889b0033))))) (q (q (q (q (w 0x3743bf8307007e 0x85c2b6826b07a6 0x21d400a807900ae 0xf14532403f807a) (w 0x37455781910fe2 0x1a4c01f83db0426 0xf410b80570036 0x5d200dc01500f2)) (q (w 0x36a01ec63f022e 0x1c740a1403f8026 0x1e6009889880cb 0x14a40a88493039d) (w 0x2762c582ab121a 0x41c064802913b9 0x94c073824a8053 0x1ce43a086f50f0a))) (q (q (w 0x2362014c1070052 0x1b9c3318c2f090e 0x3c17b828b06ce 0x5431f803d015a) (w 0x93456240c78a2e 0x31a064c1070096 0x36c04e8139020e 0xec09c409d8a2e)) (q (w 0x274063c0ab000a 0x117c208409d802a 0x1d644fa8785048a 0x8341e182f6819f) (w 0x1cc173818681c7 0x39e08b863f0002 0xfc15080cf1ca5 0x18fc07140cf802a)))) (q (q (q (w 0xa8446780ce81c7 0x18fc08b80e701c6 0x37c09c803f020e 0x540638517013a) (w 0xc8417e82a4819f 0xfc06781dd1b9e 0x31c06f8139020e 0x27600a809d01c6)) (q (w 0x18fc49b86570489 0x34e4323842c819f 0x8c433580e780a6 0x1c0c00180010276) (w 0x1d443a387590f1e 0x177a080c0db0326 0x4a60258b3b039a 0x1bdc33582ff0e02))) (q (q (w 0x1d6437f87390202 0x5aa080c19301b6 0x7840948b251b82 0xc74190866b05fe) (w 0x4042de8395037a 0x1d643c780e68203 0x1ed2073c7510e8e 0x12bc32a85830f1a)) (q (w 0x1b9c33186a90bb6 0x4a632483c90dc6 0x324073c48d01cd 0x4061d581010b4e) (w 0x39a054c1710151 0x2cb2073c5a70326 0x1d1c3c581ff0952 0x3ec066893912d2))))))) (q (q (q (q (q (q (w 0x114054889501ce 0x2ab41358089039e 0x5403c88870ae6 0x4cc0524045813a) (w 0x2260b4816f049e 0x3f438081351195 0x13403280890206 0x274022803b011a)) (q (w 0x132022c01500f2 0xf2409483e90076 0x5404e8045015a 0x41c0948100808b) (w 0x1e4022800500cb 0x6c04e8015029a 0x8c0238028808b 0xa6083816902de))) (q (q (w 0x29ac32f84870429 0x1c0203cc2db0c7e 0x169c72480c90d5e 0x130c1f4408d83ba) (w 0x6f416c8167046e 0x1d643d2807900ea 0x38c01f8d330326 0x492052c015013a)) (q (w 0x3f46708887009a 0x15cc09180a501f6 0x540a6809d007e 0x122c16d80c4809b) (w 0x26545c886af1732 0x13604e804d03ba 0x1d643d2808d00f1 0x41c1d58d33143a)))) (q (q (q (w 0x84c071803f009a 0x2741ed8693008a 0x6ba01fc0150036 0x1361358045832a) (w 0x11fc059407990ea 0xf6c046c6f31bfa 0x543498079013b 0x18fc08b818680f3)) (q (w 0x25a446e8018814b 0x15b418380a501f6 0x38c45b863f0fda 0x5406f889f00f2) (w 0x6c3498893013a 0x1b9a00cc03f002a 0x1414056800f0682 0x1a4431f8099007a))) (q (q (w 0x13fc10b8107116e 0x8fc45b8065002a 0x1b4105816a801f 0x18fc08b80a50542) (w 0x89a01ec8b7020e 0x138c2c5815919e6 0x1a4401e8a1d0fe2 0x41c10b800f01c6)) (q (w 0x6c00a801909fe 0xda40e7400f807e 0x219c07988868033 0xf615682288037) (w 0x6a01fc1711971 0xc0400d4065820e 0x6d40c6809f01ba 0x37941bb817d0c7a))))) (q (q (q (q (w 0xd3c351823b0d7a 0x5a400780470a32 0x2f54076407982de 0x6d4357801b031a) (w 0x1f9204cc131164a 0x6c5ea886900a2 0xa404c806f036a 0x4c4023807913de)) (q (w 0xa6007816902de 0x21a2023c149067d 0x11606f826b008a 0x1974065802504c1) (w 0xaa429c85830606 0x191405881c111fa 0x1d443dd873116ea 0x1c7c39389330e76))) (q (q (w 0x424011816b0276 0xd3c35180030002 0x15442844003855a 0x129c22b88d90812) (w 0xa7452a864f184a 0x18f448488fd007a 0x6e2011c18d02be 0x15f4253829d017a)) (q (w 0x23f431c83c5007a 0x153c0bb85511212 0x21404a82ad069e 0x960da82c70046) (w 0x26dc284862503f9 0x5ac0988025134e 0xc163802300ce 0xd3c02281b50036)))) (q (q (q (w 0x222a001c029001e 0x11a00dc89701be 0x37c6a2843704e2 0x25a4183822c8047) (w 0x8c44380258ada 0x3ec083801b031a 0x1a40f440038006 0x1e4418f873b0e4e)) (q (w 0x185c216866b0f16 0x69c01e8df50096 0x5f430f8c17069e 0x114032401b8c7e) (w 0xe001800f0036 0x6e01f821d1141 0x4c400d821d1115 0x1cf40f4802102d6))) (q (q (w 0x1a8c0ef8797078a 0x18946a3861d03aa 0xc74190896f0cda 0x42a00dc2ad069e) (w 0x1bea010c1bb0d1e 0x3040b581350266 0x1d7433082e10112 0x1d643aa86ff132e)) (q (w 0x1a7c6f283771bb6 0xab41a7861f13de 0x8444540238d46 0x8c00d804d071a) (w 0x141a782ad006e 0x234418401b802a 0x145c35a86930036 0x134046401b802a)))))) (q (q (q (q (q (w 0x582011c0150d26 0x219c0ca8021014e 0x41c35a80231116 0x6e00780030036) (w 0x146c335823101c1 0x27ac3ad81a70c2e 0x1e5c23585190e7a 0x5f465387ed0c3e)) (q (w 0x268431f8c490712 0x6c06886a3182e 0x2d6a001c00f0006 0x15342be859b099e) (w 0x3c0018b6d1762 0x147409a842e8007 0x11942bf84ed0faa 0x41c343813c8037))) (q (q (w 0x1e3c3d7801b0aa6 0x25bc04083890c4a 0x1a8c05d896d16ca 0x6e1ed8d17072e) (w 0x8e1ed8d1702c5 0x3ec012401b8036 0x3c00d80028053 0x5641c582268037)) (q (w 0x221c1388691007f 0x6c0838029008b 0x16dc05d813c808f 0x36c0208b0d0642) (w 0x1061cb8687069e 0x1ad4349808d0089 0x6c020801507b6 0xe0078003008e)))) (q (q (q (w 0x16451c85f7112d 0x15b436880ef0afa 0x225420c836b0486 0x3c00186a301aa) (w 0xb6c192401b81be 0x36c0c980bb0602 0xe5c08384c7069e 0x10dc04d4041808a)) (q (w 0x7600e8868808f 0xfe348858b007d 0xc00d8041003a 0xe5c016401b801e) (w 0x1c0403981a2805b 0x1d5460b879904c6 0xab401e87590eb6 0x1a8c1c4885f005a))) (q (q (w 0x1d46538b7e807b 0x10c32285030b02 0xb401b803d0942 0x1a8c1c4885f055a) (w 0xa606a8029005b 0x16ac2fb8a2d03f5 0x21c08c403d8ade 0x2db45d8854d0afa)) (q (w 0xd8c01640298052 0x379401b8254805b 0x27bc1c983151746 0x2be40ee82a70c3e) (w 0x541c48005192a 0x59403b40418d46 0x137a025c3971606 0x16ac2fb81c105ba))))) (q (q (q (q (w 0x2d403685470d1e 0x242439786fb1536 0xdc4fa86ff0eaa 0xb0a026c005111a) (w 0x74431289a101b2 0x1417e831918aa 0x3722028c01501ca 0x10c322806d194e)) (q (w 0x12c0288037009a 0x40c07e80411112 0xe24002888d005a 0x5401480e50d46) (w 0xe00780030036 0x3e23386670711 0x6e0ac8691044d 0xc014c03f1001))) (q (q (w 0x156c13780a0805b 0xcc15b81b706d6 0xce347818d0b56 0xe5c31e88f518d9) (w 0x200c30f896f02fa 0xb4c01d88070066 0x1414b80e90a2e 0xc0c68015005a)) (q (w 0x14a019c1bb0d1e 0x171c02f85a50c2e 0x187c40181710832 0x18fc1c4817d0c3a) (w 0xb4c4038c170d46 0x201400282970a2e 0x5401680030066 0xc40382c6805b)))) (q (q (q (w 0xde04988048067 0x3a40198803008e 0xce00a80030d46 0x1ffc019814d1019) (w 0xf2019c00301be 0x200c1b582430832 0x20040d5802d01aa 0xc00a803305a6)) (q (w 0x10c45284ba807b 0x1a8c60b816313ea 0xdac121800f100e 0x354401841900be) (w 0xb4c01688010356 0xf440280150066 0xb604b80038006 0x73a017c02f0005))) (q (q (w 0xbc087811b19ba 0x23c001402f8006 0xc19e889e8067 0xf60178887005e) (w 0x18742678d191cc5 0xb6c31f8a6b19f2 0xc5a020c573005a 0xbc17582230316)) (q (w 0x15cc0018307028a 0x30c07585368087 0x395c67c838d09a6 0x38c31f8a6b0082) (w 0x54017804305e2 0x2fc2d7802d05b6 0xc1c2c383168083 0x15cc01788c70af6))))))))) (q (q (q (q (q (q (q (w 0x74020827f09fe 0xbc44f803d09fe 0x199c17b87448087 0x3ec6998dcf025e) (w 0x19c102807102e6 0xb6c0ee82390092 0x48c0a2802d13ae 0x226400a801d0086)) (q (w 0xbc44f803d09fe 0x6418b40438006 0xc1c20f8587021e 0xc01788c712d6) (w 0x514021827f0ae6 0x13fc017889f0006 0x440164019807a 0x143c44281fe8023))) (q (q (w 0x15b40088895080e 0x1ad400a8693023e 0xc07c88690032 0xc942f14011805e) (w 0x2ec20d83c705b6 0xa4c4b6854f0aa2 0x21a41cb8011110e 0x2264016800301f2)) (q (w 0x4600c86b5005e 0x1401980411125 0x224c0f180150022 0x5400880050066) (w 0xbdc3338dce8033 0x4dc0b9874501f6 0x22340168003028a 0x5400880051112)))) (q (q (q (w 0x35c02783950066 0x8e40248067040a 0x22244eb82db03ba 0x14019802d0032) (w 0x343400cc0150022 0xd340358c08807b 0x19bc13182fb0e02 0x1a3c3aa84ed0f2a)) (q (w 0xf141e38061037e 0xc94177873505e2 0x8c00786191606 0x51401e82db0102) (w 0x6435183970176 0xb4017800302ba 0x440028033111a 0x23944ef400f802a))) (q (q (w 0x34141ac8a7f0532 0xcc017852306b2 0x44002800f0006 0x4ac0124003802a) (w 0xc086400f8006 0xc04188008023 0xc09586c2802b 0x9440d280548033)) (q (w 0xc0f681b103de 0xc2b6864c8047 0x1fc04581ce804b 0xbe001819e805b) (w 0x842019c0030359 0xc141403d8006 0x10e00182848083 0xb5a023c0030575))))) (q (q (q (q (w 0xc11e40498006 0x136001832a8097 0x4aa027c0030659 0xc09640518006) (w 0x166001830480ab 0xd2a02fc00303d5 0xc1aa40618006 0x19e001837280cb)) (q (w 0xeea034c0030995 0xc176406b8006 0x1c6001850080df 0xe82039c0030779) (w 0xc2a240758006 0x1e6001833080ef 0x152a03fc003038d 0xc25640818006))) (q (q (w 0x21600185628107 0x164a043c0030b11 0xc23140898006 0x23600183348117) (w 0x1ada047c0030b41 0xc1d740958006 0x26600185cc812f 0x157a04dc0030bc1)) (q (w 0xc2fd409d8006 0x29600183368143 0x5a053c0030395 0xc01c40178006) (w 0x2a6001817a8073 0x2da056c0030621 0xc09040b18006 0x2d600183708167)))) (q (q (q (w 0x45205bc00304e5 0xc03d40bb8006 0x2f6001833280f7 0x47205fc00305f1) (w 0xc1c040c18006 0x31600181f48187 0x22064c0030335 0xc0d840098006)) (q (w 0x33600181048197 0x81a068c00304d9 0xc10d40d58006 0x366001811081af) (w 0x4fa06ec0030225 0xc05140e18006 0x39600181968147 0x49a073c00305d1))) (q (q (w 0xc13440eb8006 0x7e00f88ba8007 0xc0435f89a10bc5 0x305c1e483c7135e) (w 0x73a076c6a302fe 0x35402c80870176 0x8e01180bb8196 0x34205dc0e10175)) (q (w 0x22340b140ef80c2 0x5c44580bb110e 0x3be00c80ef1126 0x34400c8061042d) (w 0x153439940f38176 0x18fc4b687e511fa 0x1417886f30b6a 0x3441c680170032)))))) (q (q (q (q (q (w 0x3bc05d800907b6 0x7da077c0f30d6a 0x21c03780c307b2 0x34406580d500b2) (w 0x55c011408781de 0x34406280870047 0x640178830810f 0x8c05d808701a2)) (q (w 0xc3a011c0c501a2 0x395c32f8a6b0062 0x242d78b03058a 0xc631f802305b6) (w 0x112043c0bf1c21 0x1d2022c0190a2e 0x2ee1e3851701b6 0x18c433f80a706ad))) (q (q (w 0x6c29585291b9a 0x6e2c581590d22 0x82411982810175 0xb141f483c51752) (w 0xb6c004805907d6 0x30404b40a78046 0x13ac2a882f2812f 0x2ee07f870104a6)) (q (w 0x22c05e83531aa1 0xf145ee869100b2 0x1a4405e800301b2 0xc07480368007) (w 0x2ea001c6a3002e 0x17c16d81d70b5e 0x1d543ac873d0f02 0xb3c5e082c5172e)))) (q (q (q (w 0x36c00485af0006 0x29c01180450a2e 0x2f449580968007 0xde00186910116) (w 0x1160118017015d 0x162c02287730fdd 0x5645d483470412 0xdc4058c17078a)) (q (w 0x29c348802300b2 0xe00b8003115e 0xde03480850671 0xda001c0870005) (w 0x2fc14a4037817e 0x178c5cb82bc808b 0x5f419287850c4a 0xa241c883c90282))) (q (q (w 0xfac1f4863f0062 0x5444380db112e 0x2400b80190b5e 0xe01182db0006) (w 0x223444581630061 0x5600180170032 0x22bc45980ed047d 0x5c0018015000a)) (q (w 0x73c71180708007 0x2401b8155029e 0xe001802305b6 0x1a8c60b83c50125) (w 0x21b4434801b10ea 0x7200ac003002e 0xc00c801501a6 0xc00c8830802b))))) (q (q (q (q (w 0x802001c0150a2e 0x55410f805b06a2 0xbc07383f504ce 0x16403d80a50046) (w 0xe02280030096 0x560508083039d 0x15400bc0c90081 0x7b403080148033)) (q (w 0x16406e83390686 0x394059895f0196 0x35c1c68b0316ca 0xc44a80091002) (w 0x2ca4060814a802b 0x1ac0e7401b828e 0x3340f940238136 0x13a018c19501e2))) (q (q (w 0x2840e780550192 0x10614381f8806f 0x35f2022c1d51731 0x1e402ac0cb0366) (w 0x16401d80190efe 0x7b45fd405b8196 0xce4011805f8196 0x145c02d821701ba)) (q (w 0xec43a40238196 0x6ac405403b90e6 0x229c09188a880b7 0xad421740618006) (w 0x151c09984ef197a 0x46008805c80d7 0x1e4508809100a9 0xc04080590032)))) (q (q (q (w 0x1400788888033 0x154406f87fe80bb 0x320203cc62b134e 0x54c386808d0376) (w 0x37404181cf09f2 0x16434880cb01c2 0x1ee43a80950006 0x4e406380b50075)) (q (w 0x12201dc0050a2e 0x32412d408180a2 0x30c04c804f008e 0x5c12d404780be) (w 0x11c061806f00aa 0x30a00bc05900be 0x224027825b0332 0xce406680330086))) (q (q (w 0x4437d4017802e 0x1d543a2879100d6 0x7e2008c5470eb6 0x684075804d0522) (w 0x291a019c00300a2 0x3fa023c1350266 0x11c0b6816900da 0x13e0ec85b0808f)) (q (w 0x5da014c08f0051 0x269c0be83910732 0x5430f88870526 0xa405980db112a) (w 0x190c67d40158006 0x25bc3ff854f0c8a 0x1e406f89a702fa 0x5400d88030c3e))))))) (q (q (q (q (q (q (w 0xc06d80290166 0x9ec72b8052802b 0x6e31f85a706da 0xf9c1c68bd90091) (w 0x34c41a483c50262 0x6c44b868f0376 0xfc44c8895002a 0xc065800900b2)) (q (w 0x226413d80748053 0xfa41e382c507d6 0xa416d803f112a 0x1d2024c0030012) (w 0xfa41e382c51132 0xfc16d800907d6 0x120c4ff40538052 0x56c57b891b0dda))) (q (q (w 0x14c0ec8623009e 0x541f582c50092 0x225401482db0012 0x221a00ac003007e) (w 0xe342a681770066 0x22640be83eb134e 0x1a8c0048ae700b2 0xfc44a861f1376)) (q (w 0xc00a802905b6 0xc110886a802b 0xe403980308053 0x2a4157807b0146) (w 0x22c2018c0cb0d22 0x6ec531807d000e 0x2ac01480310412 0xf140674031802a)))) (q (q (q (w 0xabc016834d070e 0x90c22d8c131482 0x3dc06d869100b2 0x2ac348805910ea) (w 0x80c2d6827b01c6 0x82421386930ba2 0xc00a802914c6 0xe402182ae805b)) (q (w 0x82401680b70096 0x18fc2d385db14c6 0xa401880ab0d22 0x20c05c4029802a) (w 0xc9c02c84371482 0x1c02588b100c6 0x2ac02c802900fa 0x8bc01a4007802a))) (q (q (w 0x540558007003e 0x54069886a800f 0x34c03e40298006 0xa430f817d0c7e) (w 0xa606d8007002a 0x65401b818d013d 0xcc3418024805b 0x18fc44b802d0063)) (q (w 0x5f42a6838d0c7a 0x226400e89a712de 0x225430f801510d2 0x1e00180070052) (w 0x268472b87151835 0x241b6801b0c82 0x18fc34980610026 0x1c01d80070a2e))))) (q (q (q (q (w 0x8c00340158d26 0x1a4c04e805a8037 0x1e1c5ce804e803b 0xdec37d87050eaa) (w 0x1439b865b0dbe 0x2c0c1ba82c50026 0xf1400e854717a6 0x15c00482db07d2)) (q (w 0x1c28b8061002a 0x1c02011c01b0d26 0x18840a08dad06f6 0x2f4c2a380230c46) (w 0xfa41ba83c5003a 0x2416282db1606 0x18400a80570026 0x6c34980070a2e))) (q (q (w 0x1c349803a8027 0x6444440138026 0x560018007000a 0x1f14000802717cd) (w 0xf7433084d5081e 0x1e1c3d387131186 0x2e8c0e2875907ee 0xe44002881f170e)) (q (w 0x187c35183770732 0x192000c0070026 0x37941c6800103aa 0x5430f89a712de) (w 0x2400986a30196 0x1ffc028804c8003 0x246c0ea8065017a 0x58c3aa80110e92)))) (q (q (q (w 0xe341c882c50bae 0x416d828907d6 0x1c00280590012 0x65401540018026) (w 0x183c4378b1f0dc6 0x1a002c0130d46 0x202008c00300ba 0xbc200ac0cb00b2)) (q (w 0x18fc00a88310042 0x25bc1c6800502fa 0x1a4c28b80110c3e 0x160008013000e) (w 0x20c01e804100ed 0x56001804b00b2 0x1a4c28b80311062 0x15345b2838d0002))) (q (q (w 0x1c002801113de 0x75440f40018026 0x9428a80ad0812 0x7a002c56d00a2) (w 0x1c11f88910162 0x5a008c0030002 0x4e06580590002 0x229c008861f0e56)) (q (w 0xfa200bc0030002 0x6600982db0012 0x50404e80471015 0x5c4578019078a) (w 0x1a8c459800915ce 0x224400988a70022 0xc0008007001e 0x21cc0178014801f)))))) (q (q (q (w 0x3e0008013001e 0x340074011831e 0x73c3918070801b 0xf14034807f029e) (w 0x44006800f182e 0x2fc00240098012 0x3c00580091142 0x1afa002c0030022)) (q (w 0x187c002888b01ea 0x1c004825f1142 0x1a8c007800b0002 0x6001800d0022) (w 0x19a002c1e7001d 0x3c5b2838d008a 0x4002886b0c3e 0x1443680030022))) (q (w 0x7800b0002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h33 h44 h52 h56 h58 h59 h63 h64 h78 h79 h91 h100 h108 h112 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3930,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,(R u101 (R u65 Z1692 65) 101),(R u100 Z2687 100)⟩,⟨⟨Z175,Z4094,Z175,Z175⟩,(R u21 Z1081 21),Z1905,(R u121 Z2943 121)⟩,⟨Z469,(R u57 Z1254 57),Z2135,Z3325⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1475 85),(R u63 Z2399 63),Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3996,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z980 91),Z1757,(R u56 Z2765 56)⟩,⟨⟨(R u78 Z288 78),Z4141,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1131 21),(R u101 Z1940 101),Z3105⟩,⟨Z499,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3425⟩,⟨(R (R u78 Z723 78) u80 80),(R Z1525 u14 14),(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1024,Z1811,(R u56 Z2812 56)⟩,⟨Z370,Z1180,(R u101 Z1988 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z542,(R u91 Z1387 91),(R u101 Z2310 101),Z3495⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R u78 Z1546 78),Z2579,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1057 21),(R u37 Z1875 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u1 Z414 1),Z1203,(R u112 Z2052 112),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z567,(R u91 Z1430 91),(R u112 (R u78 Z2359 78) 112),Z3555⟩,⟨Z900,Z1614,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3935,(R u65 Z19 65),(R u65 Z19 65)⟩,Z936,Z1712,(R Z2695 u120 120)⟩,⟨⟨Z179,Z4116,Z179,Z179⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R u121 Z3028 121)⟩,⟨Z479,(R u121 Z1271 121),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3351⟩,⟨(R u78 Z651 78),(R u85 Z1493 85),(R u112 Z2413 112),Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4002,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,Z1782,(R u56 Z2769 56)⟩,⟨⟨(R u78 Z293 78),Z4146,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1143 21),(R u37 Z1959 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z503 78),Z1331,(R Z2218 u108 108),Z3441⟩,⟨(R u79 Z765 79),(R u78 Z1532 78),(R Z2511 u33 33),Z3742⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4028,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1033,(R u100 Z1848 100),(R u63 Z2824 63)⟩,⟨(R Z375 u136 136),(R u56 Z1189 56),(R u101 Z1998 101),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z546 91),(R u91 Z1391 91),(R u101 Z2320 101),Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),(R u63 Z1562 63),(R Z2589 u122 122),Z3816⟩⟩,⟨⟨⟨Z146,Z4069,Z146,Z146⟩,(R u85 Z1062 85),(R u37 Z1885 37),(R u57 Z2926 57)⟩,⟨(R Z429 u137 137),Z1219,(R u57 Z2070 57),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1435,(R u112 Z2366 112),Z3561⟩,⟨Z906,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2639,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z957 u27 27),(R (R Z1735 u33 33) u36 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u100 Z183 100),Z4121,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1108 85),(R u101 Z1932 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨Z488,Z1288,(R (R Z2167 u108 108) u122 122),Z3384⟩,⟨(R u78 Z704 78),Z1504,(R u79 Z2426 79),Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R u100 Z1796 100),Z2796⟩,⟨⟨Z332,Z4152,Z332,Z332⟩,(R u85 Z1158 85),(R u37 Z1970 37),(R u121 Z3150 121)⟩,⟨Z512,(R Z1339 u122 122),Z2276,Z3471⟩,⟨(R (R u79 Z771 79) u80 80),(R u78 Z1538 78),Z2547,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4035,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,(R u100 Z1863 100),(R u56 Z2862 56)⟩,⟨(R Z401 u80 80),Z1194,(R u56 Z2021 56),(R Z3206 u122 122)⟩,⟨(R u79 Z551 79),(R u91 Z1422 91),Z2346,Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),(R u91 Z1584 91),Z2594,Z3866⟩⟩,⟨⟨⟨Z153,Z4074,Z153,Z153⟩,(R u85 Z1068 85),(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨(R u65 Z441 65),(R Z1230 u120 120),(R u121 Z2093 121),(R u112 Z3309 112)⟩,⟨(R Z612 u80 80),Z1439,(R u112 (R u78 Z2370 78) 112),Z3606⟩,⟨Z922,Z1647,Z2645,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3988,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z970 91),(R u100 Z1752 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z188,Z4127,Z188,Z188⟩,(R u85 Z1112 85),(R u101 Z1936 101),(R Z3100 u122 122)⟩,⟨Z495,Z1305,Z2181,Z3417⟩,⟨(R (R u78 Z718 78) u80 80),Z1515,(R u112 (R Z2482 u108 108) 112),Z3666⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1800 100),(R Z2802 u120 120)⟩,⟨⟨(R u79 Z344 79),Z4159,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1168 85),(R Z1983 u167 167),Z3167⟩,⟨(R Z536 u27 27),(R u91 Z1373 91),(R u37 Z2287 37),Z3488⟩,⟨(R (R u79 Z775 79) u80 80),(R u78 Z1542 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R (R u100 Z1868 100) u108 108),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R Z405 u80 80),Z1199,(R u100 Z2044 100),(R u63 Z3225 63)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 Z1426 91),(R Z2354 u14 14),Z3524⟩,⟨Z896,(R u91 (R u79 Z1596 79) 91),Z2613,Z3899⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4084,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1076,(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨Z455,(R Z1234 u120 120),(R u121 Z2106 121),Z3319⟩,⟨(R (R Z616 u80 80) u108 108),(R u21 Z1455 21),(R u78 Z2374 78),Z3611⟩,⟨Z926,(R Z1655 u80 80),Z2677,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3932,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,(R u101 (R u65 Z1698 65) 101),Z2688⟩,⟨⟨(R u100 Z176 100),Z4098,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1083 21),(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨Z473,(R Z1256 u27 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3326⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1482 85),(R (R Z2404 u15 15) u48 48),Z3637⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3997,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,Z1758,(R u56 Z2766 56)⟩,⟨⟨Z289,Z4142,Z289,Z289⟩,(R u21 Z1133 21),(R u101 Z1941 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z500,Z1325,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427⟩,⟨(R u79 Z761 79),Z1527,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3691⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,Z1026,Z1817,(R u63 (R u56 Z2814 56) 63)⟩,⟨Z371,Z1182,(R u101 Z1995 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z543 79),(R u91 Z1388 91),(R u101 Z2311 101),Z3496⟩,⟨Z830,Z1548,Z2583,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1876 37),(R u57 Z2923 57)⟩,⟨(R u1 Z417 1),Z1213,(R u112 (R u100 Z2055 100) 112),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z570,Z1431,Z2361,Z3557⟩,⟨Z901,Z1620,Z2625,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3937,(R u65 Z21 65),(R u65 Z21 65)⟩,Z942,Z1729,Z2700⟩,⟨⟨(R u100 Z180 100),Z4117,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1105 85),(R u37 Z1911 37),(R u121 (R u91 Z3029 91) 121)⟩,⟨(R Z480 u14 14),(R u121 (R u91 Z1274 91) 121),Z2152,Z3357⟩,⟨(R u79 Z657 79),Z1496,(R u112 (R u79 Z2415 79) 112),Z3644⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4003,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,Z1785,Z2770⟩,⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R u37 Z1960 37),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z504 78),(R Z1336 u122 122),(R Z2219 u108 108),Z3445⟩,⟨(R u79 Z766 79),Z1533,(R u121 Z2516 121),Z3745⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4029,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1036,(R u100 Z1850 100),Z2851⟩,⟨(R Z376 u136 136),(R u56 Z1191 56),(R u101 Z2000 101),Z3198⟩,⟨Z547,(R u91 Z1392 91),Z2325,Z3503⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1574 u15 15) u27 27),(R Z2591 u122 122),Z3817⟩⟩,⟨⟨⟨Z147,Z4071,Z147,Z147⟩,(R u85 Z1064 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2927 57)⟩,⟨(R u65 Z434 65),Z1220,(R u57 Z2074 57),(R u112 Z3302 112)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1436,(R u112 Z2367 112),Z3598⟩,⟨Z908,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2641,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z962 u27 27),(R u100 Z1749 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u100 Z185 100),Z4122,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1109 85),(R u101 Z1933 101),Z3052⟩,⟨Z489,Z1293,(R Z2168 u122 122),Z3388⟩,⟨(R u78 Z705 78),Z1507,(R u112 Z2464 112),Z3661⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1797 100),Z2797⟩,⟨⟨(R u79 Z334 79),Z4156,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R Z3155 u127 127)⟩,⟨Z516,(R Z1340 u122 122),(R u37 Z2278 37),Z3472⟩,⟨(R (R u79 Z772 79) u80 80),Z1539,Z2548,Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4037,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1040,(R (R u100 Z1865 100) u108 108),(R u56 Z2863 56)⟩,⟨Z402,(R u56 Z1195 56),(R u56 Z2027 56),(R Z3207 u122 122)⟩,⟨(R u91 Z554 91),(R u91 Z1423 91),(R (R Z2351 u14 14) u48 48),Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),(R u91 (R u79 Z1585 79) 91),Z2606,Z3868⟩⟩,⟨⟨⟨Z155,Z4076,Z155,Z155⟩,(R u85 Z1069 85),(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨(R u65 Z443 65),(R Z1231 u120 120),(R u121 Z2096 121),(R (R Z3312 u120 120) u127 127)⟩,⟨(R (R Z613 u80 80) u108 108),Z1446,(R u112 (R u78 Z2371 78) 112),Z3608⟩,⟨Z923,Z1650,Z2646,Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3990,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z971 91),(R u100 Z1753 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4128,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1128,(R u101 Z1937 101),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u78 Z496 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3418⟩,⟨(R (R u78 Z719 78) u80 80),Z1518,(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3668⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4017,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1016,(R u100 Z1801 100),(R Z2803 u120 120)⟩,⟨⟨(R u79 Z346 79),Z4165,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1169 85),(R u101 Z1985 101),Z3168⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 Z1375 91),(R u37 Z2290 37),Z3489⟩,⟨(R u79 Z776 79),(R u78 Z1543 78),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1048 21),(R (R u100 Z1869 100) u108 108),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z406,(R u56 Z1200 56),(R u112 Z2046 112),(R u63 Z3226 63)⟩,⟨(R u91 Z558 91),(R u91 Z1427 91),(R (R Z2355 u14 14) u48 48),Z3525⟩,⟨Z897,Z1606,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3900⟩⟩,⟨⟨⟨Z172,Z4088,Z172,Z172⟩,(R u21 Z1077 21),(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨Z459,Z1235,(R u121 Z2109 121),Z3321⟩,⟨(R (R Z617 u80 80) u108 108),(R u21 Z1458 21),(R u78 Z2375 78),Z3612⟩,⟨Z927,(R Z1656 u80 80),(R u100 Z2681 100),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3933,(R u1 Z9 1),(R u1 Z9 1)⟩,Z933,(R u101 (R u65 Z1703 65) 101),(R u100 Z2689 100)⟩,⟨⟨(R u100 Z177 100),Z4100,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1085 21),(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z474,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3327⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1488 85),(R u112 Z2409 112),Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3998,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u91 Z982 91),Z1763,(R u56 Z2767 56)⟩,⟨⟨(R u78 Z290 78),Z4143,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1140 21),Z1957,(R u57 Z3111 57)⟩,⟨Z501,Z1326,Z2213,Z3428⟩,⟨(R u79 Z762 79),(R u78 Z1529 78),Z2488,Z3694⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z1027,(R u100 Z1845 100),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z372,Z1187,(R u101 Z1996 101),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u91 Z1389 91),(R u101 Z2316 101),Z3498⟩,⟨(R u21 (R u1 Z836 1) 21),Z1553,Z2586,Z3810⟩⟩,⟨⟨⟨Z139,Z4066,Z139,Z139⟩,(R u85 Z1060 85),(R u37 Z1879 37),(R u57 Z2924 57)⟩,⟨(R u1 Z420 1),Z1214,Z2064,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z576,Z1432,(R u78 Z2362 78),Z3559⟩,⟨Z903,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2626,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,Z1732,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z181,Z4118,Z181,Z181⟩,(R u85 Z1106 85),(R u37 Z1912 37),(R u121 Z3039 121)⟩,⟨(R Z484 u14 14),(R u121 (R u91 Z1277 91) 121),(R (R Z2164 u108 108) u122 122),Z3359⟩,⟨(R u78 Z702 78),Z1500,(R u112 (R u79 Z2417 79) 112),Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4004,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,(R (R Z1787 u33 33) u36 36),Z2771⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4149,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u121 Z3137 121)⟩,⟨Z505,(R Z1337 u122 122),(R Z2220 u108 108),Z3447⟩,⟨(R u79 Z768 79),(R u78 Z1536 78),Z2537,Z3746⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4031,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1037,(R u100 Z1851 100),(R (R Z2853 u120 120) u127 127)⟩,⟨(R Z378 u136 136),(R u56 Z1192 56),Z2009,Z3199⟩,⟨(R u91 Z548 91),(R u91 Z1393 91),Z2329,Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),(R u91 Z1580 91),(R Z2592 u122 122),Z3823⟩⟩,⟨⟨⟨Z149,Z4072,Z149,Z149⟩,(R u85 Z1065 85),(R u101 Z1889 101),(R u57 Z2928 57)⟩,⟨(R u65 Z437 65),Z1222,(R u57 Z2076 57),Z3303⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1437,(R u112 (R u78 Z2368 78) 112),Z3603⟩,⟨Z920,Z1643,Z2642,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z967 91),(R u100 Z1750 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u100 Z186 100),Z4125,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1110 85),(R u101 Z1934 101),Z3096⟩,⟨(R u78 Z491 78),Z1294,(R (R Z2169 u108 108) u122 122),Z3412⟩,⟨(R u78 Z706 78),Z1511,(R u112 Z2469 112),Z3663⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1798 100),Z2798⟩,⟨⟨(R u79 Z335 79),Z4157,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1166 85),(R u37 Z1972 37),Z3158⟩,⟨Z521,(R u91 Z1369 91),(R u37 Z2281 37),Z3473⟩,⟨(R (R u79 Z773 79) u80 80),(R u78 Z1540 78),Z2551,Z3753⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4039,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1041,(R (R u100 Z1866 100) u108 108),(R u56 Z2869 56)⟩,⟨(R Z403 u80 80),Z1196,(R (R Z2033 u36 36) u48 48),(R Z3209 u122 122)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 Z1424 91),(R (R Z2352 u14 14) u48 48),Z3521⟩,⟨Z883,(R u79 Z1587 79),Z2607,Z3895⟩⟩,⟨⟨⟨Z158,Z4077,Z158,Z158⟩,(R u85 Z1073 85),(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨(R u65 Z447 65),(R Z1232 u120 120),(R u121 Z2100 121),Z3317⟩,⟨(R (R Z614 u80 80) u108 108),(R u21 Z1449 21),Z2372,Z3609⟩,⟨Z924,(R Z1653 u80 80),Z2675,Z3921⟩⟩⟩,⟨⟨⟨⟨Z35,Z3992,Z35,Z35⟩,Z972,(R u100 Z1754 100),Z2753⟩,⟨⟨(R u78 Z284 78),Z4130,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1129,(R u101 Z1938 101),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u78 Z497 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3420⟩,⟨(R (R u78 Z720 78) u80 80),(R Z1521 u14 14),(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4019,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,Z1809,Z2806⟩,⟨(R Z349 u69 69),(R u85 Z1170 85),(R u101 Z1986 101),Z3178⟩,⟨(R u79 Z539 79),(R u91 Z1384 91),(R Z2299 u173 173),Z3491⟩,⟨Z794,Z1544,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1050 21),(R (R u100 Z1870 100) u108 108),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u1 Z408 1),(R u56 Z1201 56),(R u112 (R u100 Z2048 100) 112),(R u63 Z3227 63)⟩,⟨Z565,(R u91 Z1428 91),(R u112 Z2356 112),Z3545⟩,⟨Z898,Z1608,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3901⟩⟩,⟨⟨⟨Z173,Z4090,Z173,Z173⟩,(R u21 Z1078 21),(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨Z462,(R u57 Z1242 57),Z2112,Z3322⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u21 Z1464 21),Z2382,Z3613⟩,⟨Z928,(R Z1657 u80 80),Z2682,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3934,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z934,(R u101 (R u65 Z1704 65) 101),(R u100 Z2693 100)⟩,⟨⟨Z178,Z4114,Z178,Z178⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u121 Z3027 121)⟩,⟨Z475,(R u121 Z1268 121),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3328⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1490 85),(R u112 (R u79 Z2412 79) 112),Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4001,(R u1 Z42 1),(R u1 Z42 1)⟩,Z985,Z1765,(R u56 Z2768 56)⟩,⟨⟨(R u78 Z291 78),Z4145,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1142 21),Z1958,(R u57 Z3112 57)⟩,⟨(R u78 Z502 78),Z1328,(R Z2217 u108 108),Z3430⟩,⟨(R u79 Z763 79),Z1530,(R u57 Z2490 57),Z3696⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4027,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1032,(R u100 Z1847 100),(R u63 Z2823 63)⟩,⟨(R Z374 u136 136),Z1188,(R u101 Z1997 101),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z545 79),(R u91 Z1390 91),(R u101 Z2317 101),Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),(R u63 Z1557 63),(R Z2588 u122 122),Z3811⟩⟩,⟨⟨⟨Z141,Z4068,Z141,Z141⟩,(R u85 Z1061 85),(R u37 Z1880 37),(R u57 Z2925 57)⟩,⟨(R u1 Z421 1),Z1216,(R u57 Z2067 57),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z586 u28 28) u140 140),Z1434,(R u78 Z2365 78),Z3560⟩,⟨Z904,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2627,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,Z946,(R (R Z1734 u33 33) u36 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z182 100),Z4119,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1107 85),(R u37 Z1913 37),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u78 Z486 78),(R u121 Z1280 121),(R (R Z2166 u108 108) u122 122),Z3378⟩,⟨(R u78 Z703 78),Z1501,(R u79 Z2421 79),Z3649⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,Z995,(R (R Z1788 u33 33) u36 36),Z2778⟩,⟨⟨(R u79 Z331 79),Z4151,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R u121 Z3138 121)⟩,⟨Z509,(R Z1338 u122 122),(R Z2221 u108 108),Z3469⟩,⟨(R u79 Z770 79),Z1537,Z2541,Z3747⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u100 Z1856 100),(R (R Z2856 u120 120) u127 127)⟩,⟨(R Z400 u80 80),Z1193,Z2011,(R Z3205 u122 122)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1421 91),Z2335,Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1582 79),(R Z2593 u122 122),Z3854⟩⟩,⟨⟨⟨Z152,Z4073,Z152,Z152⟩,(R u85 Z1066 85),(R u101 Z1890 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z440 65),Z1225,(R u57 Z2080 57),(R u112 Z3306 112)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1438,(R u112 Z2369 112),Z3604⟩,⟨Z921,Z1645,Z2644,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3987,(R u65 Z31 65),(R u65 Z31 65)⟩,Z968,(R u100 Z1751 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u100 Z187 100),Z4126,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1111 85),(R u101 Z1935 101),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u78 Z492 78),Z1296,Z2170,Z3415⟩,⟨(R u78 Z717 78),Z1513,(R u112 Z2475 112),Z3665⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4013,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1799 100),Z2799⟩,⟨⟨(R u79 Z343 79),Z4158,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1167 85),(R u37 Z1974 37),Z3166⟩,⟨(R (R Z533 u15 15) u27 27),(R u91 Z1372 91),(R u37 Z2284 37),Z3475⟩,⟨(R (R u79 Z774 79) u80 80),Z1541,Z2560,Z3755⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4040,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1044 21),(R u100 Z1867 100),(R u56 Z2875 56)⟩,⟨(R Z404 u80 80),(R u56 Z1197 56),(R u112 (R u100 Z2042 100) 112),(R Z3210 u122 122)⟩,⟨(R u79 Z556 79),(R u91 Z1425 91),(R (R Z2353 u14 14) u48 48),Z3522⟩,⟨Z894,(R u91 (R u79 Z1591 79) 91),Z2610,Z3898⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4082,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨(R u65 Z450 65),(R Z1233 u120 120),(R u121 Z2102 121),Z3318⟩,⟨(R Z615 u108 108),(R u21 Z1452 21),(R u78 Z2373 78),Z3610⟩,⟨Z925,Z1654,(R u100 Z2676 100),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3995,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u91 Z979 91),Z1755,(R u56 Z2764 56)⟩,⟨⟨(R u78 Z287 78),Z4131,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1130 21),(R u101 Z1939 101),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u78 Z498 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3424⟩,⟨(R (R u78 Z721 78) u80 80),(R Z1524 u14 14),(R u112 (R Z2485 u80 80) 112),Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,Z1810,(R u63 (R u56 Z2811 56) 63)⟩,⟨Z353,(R u85 Z1171 85),(R u101 Z1987 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z541 91),(R u91 Z1385 91),(R u101 Z2304 101),Z3493⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),(R u78 Z1545 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4045,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1052 21),(R u37 Z1873 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u1 Z411 1),(R u56 Z1202 56),(R u100 Z2050 100),(R u63 Z3231 63)⟩,⟨Z566,(R u91 Z1429 91),(R u112 Z2358 112),Z3553⟩,⟨Z899,Z1609,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3903⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4093,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨Z463,(R u57 Z1245 57),Z2117,Z3323⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1470 u157 157),(R u63 Z2394 63),Z3632⟩,⟨Z929,(R Z1658 u80 80),(R u100 Z2683 100),Z3929⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

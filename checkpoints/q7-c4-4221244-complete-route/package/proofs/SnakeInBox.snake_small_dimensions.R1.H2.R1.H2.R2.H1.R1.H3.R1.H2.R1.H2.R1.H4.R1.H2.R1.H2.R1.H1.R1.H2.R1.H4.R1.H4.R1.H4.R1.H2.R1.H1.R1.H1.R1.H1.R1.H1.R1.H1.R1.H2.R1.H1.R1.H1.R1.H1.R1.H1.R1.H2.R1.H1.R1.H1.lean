import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2076012 : Store4 := (node (node (node (node (node (lf 57349) (lf 35737416605737) (lf 53332690034775) (lf 3244337)) (node (lf 927837190414786694) (lf 8254890043) (lf 13282160193960349040680) (lf 3252619)) (node (lf 119859250946194) (lf 56630687948871) (lf 1007715) (lf 131956697071716)) (node (lf 57727649128485) (lf 62128917192721) (lf 17249050817) (lf 57727649128485))) (node (node (lf 2508919334607006007301) (lf 106114751766697) (lf 1153045214430691488) (lf 3195205)) (node (lf 3556941843) (lf 11658900734477227950124) (lf 68726792429645) (lf 138548129792016)) (node (lf 15100813465) (lf 15638077639) (lf 2056419) (lf 15100813465)) (node (lf 163831125229612) (lf 712787) (lf 3326211) (lf 163831125229612))) (node (node (lf 11208351879) (lf 12148170899) (lf 468429893160960036) (lf 3342667)) (node (lf 5838659603) (lf 12953575599) (lf 62129856897103) (lf 1867876)) (node (lf 10773348927599102173188) (lf 1679437) (lf 8255135803) (lf 10773348927599102173188)) (node (lf 15906250925) (lf 51682885648406) (lf 3211543) (lf 15906250925))) (node (node (lf 92918464454789) (lf 3422871575) (lf 495453140528185382) (lf 3228003)) (node (lf 13745371906056) (lf 141300197728417) (lf 62129722499121) (lf 138550545711156)) (node (lf 56627600613383) (lf 6376005711) (lf 141304224653501) (lf 56627600613383)) (node (lf 11879702695) (lf 6376087635) (lf 3260709) (lf 11879702695)))) (node (node (node (lf 1106053) (lf 62126769446957) (lf 1843297) (lf 3195197)) (node (lf 2951695242168969052172) (lf 12819341499) (lf 16175145191) (lf 3277179)) (node (lf 104464343318678) (lf 1468229558850871302) (lf 811059) (lf 138554572243056)) (node (lf 468400752277372936) (lf 15101206735) (lf 141304224686305) (lf 468400752277372936))) (node (node (lf 11074183301) (lf 132504104607917) (lf 6913040483) (lf 3342661)) (node (lf 3556941829) (lf 139100906021045) (lf 13429788191944442740780) (lf 105563317338136)) (node (lf 123705863905425) (lf 972891882010476680) (lf 1859763) (lf 123705863905425)) (node (lf 1417261) (lf 5839151123) (lf 3227913) (lf 1417261))) (node (node (lf 1122313) (lf 32988906012708) (lf 8707908163813707907236) (lf 3178845)) (node (lf 118207768879251) (lf 1581121) (lf 1648379043718479918) (lf 98967321215016)) (node (lf 99517145063557) (lf 6241755205) (lf 16980598971) (lf 99517145063557)) (node (lf 15906218125) (lf 1108004270019068054) (lf 3195163) (lf 15906218125))) (node (node (lf 11342520453) (lf 3355754518) (lf 9076870068535266164902) (lf 3178861)) (node (lf 101715631349911) (lf 9445602264933595480224) (lf 508967238012370992) (lf 126456722931776)) (node (lf 96218610196615) (lf 5302181903) (lf 9445872513900345000124) (lf 96218610196615)) (node (lf 12819226791) (lf 1810525) (lf 3211559) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 62126769446929) (lf 53332555735073) (lf 3326269)) (node (lf 1204243) (lf 68723839311931) (lf 132506789388457) (lf 1179664)) (node (lf 53328528744465) (lf 15503909063) (lf 2056437) (lf 53328528744465)) (node (lf 8560118009301034123428) (lf 16174948557) (lf 3162371) (lf 8560118009301034123428))) (node (node (lf 1543577607) (lf 8855234388183685070992) (lf 59930162520133) (lf 3260743)) (node (lf 83572884127876) (lf 139100905971885) (lf 139104396091597) (lf 126454038577176)) (node (lf 55528357437477) (lf 1044953874766004360) (lf 16980549813) (lf 55528357437477)) (node (lf 4094009381) (lf 6241689621) (lf 3326221) (lf 4094009381))) (node (node (lf 22541666230281) (lf 6936804533563976614036) (lf 1892455) (lf 3211615)) (node (lf 14429642899) (lf 35738221944865) (lf 16175194287) (lf 126455112319016)) (node (lf 125906229436549) (lf 6241755149) (lf 68727732019293) (lf 125906229436549)) (node (lf 3288719375) (lf 15101272279) (lf 3178785) (lf 3288719375))) (node (node (lf 11342651529) (lf 101716973658265) (lf 7047274597) (lf 3309933)) (node (lf 7969822190145161576596) (lf 6778626117) (lf 132507192107217) (lf 125358687682646)) (node (lf 126455515504774) (lf 14027448519) (lf 140754267586798) (lf 126455515504774)) (node (lf 16040452239) (lf 6510321741) (lf 3162411) (lf 16040452239)))) (node (node (node (lf 4630618117) (lf 97318524493969) (lf 53332622835744) (lf 3309887)) (node (lf 3025491222364862709779) (lf 68723839311917) (lf 68727060930661) (lf 123154966773776)) (node (lf 1297089471455625232) (lf 127008023044231) (lf 2056439) (lf 1297089471455625232)) (node (lf 8560118009301034107016) (lf 15101206673) (lf 3252619) (lf 8560118009301034107016))) (node (node (lf 4764917767) (lf 3557187603) (lf 57731139018789) (lf 3195211)) (node (lf 47830433718291) (lf 4362592315) (lf 139104127590573) (lf 1474612)) (node (lf 55528894341157) (lf 181425459019852) (lf 16577781975) (lf 55528894341157)) (node (lf 7315365933) (lf 6174572564) (lf 3227925) (lf 7315365933))) (node (node (lf 92919001325703) (lf 9002857884217955877012) (lf 61029808136231) (lf 3318163)) (node (lf 13745439023113) (lf 35738154827808) (lf 1080995317645164718) (lf 123157382692916)) (node (lf 25841275035655) (lf 14832738501) (lf 68727664902204) (lf 25841275035655)) (node (lf 7449468967) (lf 123159866687640) (lf 3293473) (lf 7449468967))) (node (node (lf 1215997189231337478) (lf 101716906541208) (lf 7047274537) (lf 3260783)) (node (lf 155037179535378) (lf 13758931077) (lf 8892402629997261095088) (lf 126458870415456)) (node (lf 57727112241189) (lf 16040714383) (lf 140753999085758) (lf 57727112241189)) (node (lf 62125695688745) (lf 139103322218715) (lf 3309867) (lf 62125695688745))))) (node (node (node (node (lf 155653) (lf 26941055115281) (lf 53332690001999) (lf 3260721)) (node (lf 1771031555610981269512) (lf 4228341787) (lf 132506789404901) (lf 3187075)) (node (lf 10805797015) (lf 56630151012359) (lf 1007699) (lf 138553766936676)) (node (lf 216195324652584968) (lf 12396716473473078771788) (lf 17248952545) (lf 216195324652584968))) (node (node (lf 10000343173) (lf 97318390276241) (lf 1153045214430625952) (lf 3227973)) (node (lf 29138736029701) (lf 11658900736126696718380) (lf 68726792429613) (lf 1245208)) (node (lf 12953329809) (lf 14027382921) (lf 2056403) (lf 12953329809)) (node (lf 1433773) (lf 745555) (lf 3350935) (lf 1433773))) (node (node (lf 11208417415) (lf 12550824083) (lf 486445941139210276) (lf 3260753)) (node (lf 5838659591) (lf 1581247) (lf 62129856897071) (lf 1884262)) (node (lf 10773348927599370608644) (lf 5436448837) (lf 1702428837122097210) (lf 10773348927599370608644)) (node (lf 12684992677) (lf 47834259308566) (lf 3277079) (lf 12684992677))) (node (node (lf 9731907717) (lf 4228177943) (lf 9076870068535266394310) (lf 3309923)) (node (lf 17593863946248) (lf 7121298999747529801888) (lf 508967238281003088) (lf 117660629778496)) (node (lf 6912598055) (lf 7449747535) (lf 139104127525053) (lf 6912598055)) (node (lf 12819243183) (lf 8255168603) (lf 3309861) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 35737416572945) (lf 53332690051153) (lf 3244349)) (node (lf 6493974569610265067656) (lf 12819325083) (lf 132506789404841) (lf 3309947)) (node (lf 104464343285902) (lf 1468229559387742214) (lf 679987) (lf 104464343285902)) (node (lf 468400752277356552) (lf 16174948559) (lf 141304224555201) (lf 468400752277356552))) (node (node (lf 13221666949) (lf 106114751733905) (lf 194620404039779) (lf 3162439)) (node (lf 10182836929063844724740) (lf 106115557138605) (lf 139104396091621) (lf 117657945423896)) (node (lf 123708011454617) (lf 1044949476048404616) (lf 1728691) (lf 123708011454617)) (node (lf 3288703013) (lf 14698602707) (lf 3293449) (lf 3288703013))) (node (node (lf 22541666164743) (lf 32988906012692) (lf 9003056068993060733092) (lf 3244381)) (node (lf 10268893319) (lf 35738356260913) (lf 1648378493358686254) (lf 105564391079976)) (node (lf 125906229469349) (lf 7315497029) (lf 2056411) (lf 125906229469349)) (node (lf 1433647) (lf 9076770979996205891734) (lf 3244315) (lf 1433647))) (node (node (lf 92919001391241) (lf 4161060886) (lf 9076870067985174806694) (lf 3195245)) (node (lf 119307280507017) (lf 9445602264933327044768) (lf 508966138500743216) (lf 131954281152576)) (node (lf 127005338443943) (lf 7449862223) (lf 9445872513899808129212) (lf 127005338443943)) (node (lf 16040452263) (lf 6510321755) (lf 3227943) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 91882494582086001678942224) (lf 53332622934096) (lf 3211583)) (node (lf 1543675923) (lf 68723570860085) (lf 15638241449) (lf 98965710602256)) (node (lf 53330676293657) (lf 14430036103) (lf 2007267) (lf 53330676293657)) (node (lf 8560081976655523119240) (lf 14027432081) (lf 3187075) (lf 8560081976655523119240))) (node (node (lf 2617319431) (lf 1466419) (lf 59930162520101) (lf 3293511)) (node (lf 98966046916740) (lf 864795044787683500) (lf 139104396091565) (lf 131951596797976)) (node (lf 29139809902597) (lf 647245) (lf 16443547829) (lf 29139809902597)) (node (lf 3020201997) (lf 6174687300) (lf 3211535) (lf 3020201997))) (node (node (lf 9739988966106397196292) (lf 9002857885867424759972) (lf 57731273252903) (lf 3244383)) (node (lf 14429642887) (lf 35738289143856) (lf 132507191861423) (lf 131952670539816)) (node (lf 1026915284316102788) (lf 14027432133) (lf 68727731888189) (lf 1026915284316102788)) (node (lf 7449485359) (lf 123709622509721) (lf 3211553) (lf 7449485359))) (node (node (lf 1207006482650996740) (lf 106115288604825) (lf 57731273498665) (lf 3342701)) (node (lf 7969822186296669536392) (lf 6778560517) (lf 132507192107185) (lf 126458199326806)) (node (lf 1384489) (lf 16040730831) (lf 1153058960071049406) (lf 1384489)) (node (lf 1450033) (lf 8389402717) (lf 3195179) (lf 1450033)))) (node (node (node (lf 2483200005) (lf 132503030849705) (lf 53332488618016) (lf 3326271)) (node (lf 10134659219) (lf 68723570810925) (lf 62129722662957) (lf 125353990062096)) (node (lf 1297089473536073752) (lf 1035945575865442438) (lf 2023651) (lf 1297089473536073752)) (node (lf 385069) (lf 16174948497) (lf 3260675) (lf 385069))) (node (node (lf 4765048839) (lf 483379) (lf 59930162274341) (lf 3244363)) (node (lf 1677910023) (lf 4362592303) (lf 1080994217999302828) (lf 1572928)) (node (lf 55528894275589) (lf 1695949) (lf 2056315) (lf 55528894275589)) (node (lf 3984766962290204639244) (lf 1761367) (lf 3277077) (lf 3984766962290204639244))) (node (node (lf 10268778631) (lf 9002857885867424645268) (lf 495453140528414790) (lf 3342687)) (node (lf 18143619768329) (lf 141300197744829) (lf 1974385) (lf 125356405981236)) (node (lf 56628003282983) (lf 15906480325) (lf 68727664771132) (lf 56628003282983)) (node (lf 4228243471) (lf 1794139) (lf 3178789) (lf 4228243471))) (node (node (lf 1216014783430647814) (lf 105565532782744) (lf 7584161893) (lf 3285391)) (node (lf 155037179789339) (lf 15369543813) (lf 9445818464107209818288) (lf 131956428636256)) (node (lf 26940786663433) (lf 1712209) (lf 137455464202430) (lf 26940786663433)) (node (lf 35737416622097) (lf 139103322218701) (lf 3326251) (lf 35737416622097))))) (node (node (node (node (lf 155655) (lf 62125695672361) (lf 1576312652513886286) (lf 3309873)) (node (lf 2951623176328392572936) (lf 8254906427) (lf 15638257893) (lf 3195259)) (node (lf 12819112087) (lf 56630687883271) (lf 1007667) (lf 131956831289446)) (node (lf 468400752277372964) (lf 12396644407632502292496) (lf 17248952513) (lf 468400752277372964))) (node (node (lf 11074084997) (lf 132503030833321) (lf 1153045214162190496) (lf 3260741)) (node (lf 1677893637) (lf 106115557187765) (lf 13429734148748914294828) (lf 92369177608216)) (node (lf 15100813457) (lf 14564237449) (lf 2056371) (lf 15100813457)) (node (lf 1532077) (lf 679955) (lf 3178761) (lf 1532077))) (node (node (lf 13356032135) (lf 1482805) (lf 9003074085041039229124) (lf 3293521)) (node (lf 10256777027746147745798) (lf 1564859) (lf 1648379043718676558) (lf 1966192)) (node (lf 99517413531813) (lf 6241787981) (lf 2072827) (lf 99517413531813)) (node (lf 15906218149) (lf 1108004270019068102) (lf 3293463) (lf 15906218149))) (node (node (lf 92919001325701) (lf 4161159206) (lf 9076870068535266394278) (lf 3342691)) (node (lf 17593863929864) (lf 9445602264933595545776) (lf 508967238281003056) (lf 123158187999296)) (node (lf 6912532487) (lf 6375989319) (lf 9445872513900345131228) (lf 6912532487)) (node (lf 11879702671) (lf 4501428942933745877018) (lf 3326245) (lf 11879702671)))) (node (node (node (lf 9798992004) (lf 62126769446953) (lf 53332690051105) (lf 3277117)) (node (lf 7674638256168252850312) (lf 1548349) (lf 15638257833) (lf 3342715)) (node (lf 1318945) (lf 14430101703) (lf 67076786634802) (lf 1318945)) (node (lf 97318121808009) (lf 132506252353743) (lf 141303419248833) (lf 97318121808009))) (node (node (lf 13221798021) (lf 132504104607913) (lf 15504023779) (lf 3211591)) (node (lf 99516071190675) (lf 139101174472885) (lf 132507057823949) (lf 123155503644696)) (node (lf 1351717) (lf 1044953874094915720) (lf 9224480056518695862450) (lf 1351717)) (node (lf 4094042157) (lf 14430134419) (lf 3178765) (lf 4094042157))) (node (node (lf 13745036271621) (lf 29140413874196) (lf 9003074083391570215076) (lf 3277149)) (node (lf 14429659287) (lf 35738356260897) (lf 16175194343) (lf 123156577386536)) (node (lf 125905424130181) (lf 5167947789) (lf 2056379) (lf 125905424130181)) (node (lf 3288719399) (lf 1108004270018969750) (lf 3277083) (lf 3288719399))) (node (node (lf 10268844169) (lf 106115288703145) (lf 1908841) (lf 3244397)) (node (lf 6789122479188201341064) (lf 9445602263833815416992) (lf 132507192107241) (lf 138551351017536)) (node (lf 127004935774343) (lf 6375989263) (lf 9335178535360133824700) (lf 127004935774343)) (node (lf 12819226767) (lf 68725987057755) (lf 3309863) (lf 12819226767)))) (node (node (node (lf 4630585349) (lf 91882494649641645491191824) (lf 436900847076114464) (lf 3244351)) (node (lf 3422724115) (lf 35738221977645) (lf 16175145129) (lf 105562780467216)) (node (lf 53330676293649) (lf 15503777927) (lf 2007251) (lf 53330676293649)) (node (lf 8560118005452542083208) (lf 132506252353741) (lf 3195139) (lf 8560118005452542083208))) (node (node (lf 4764803079) (lf 434227) (lf 55531981545509) (lf 3342663)) (node (lf 1237015) (lf 1135012671898730668) (lf 132507057627309) (lf 138548666662936)) (node (lf 55528894308389) (lf 745549) (lf 2023655) (lf 55528894308389)) (node (lf 7315234853) (lf 6174687252) (lf 3244303) (lf 7315234853))) (node (node (lf 9740061023700435124228) (lf 9002857885867424759956) (lf 61029808365639) (lf 3277151)) (node (lf 1253401) (lf 35738289143840) (lf 16040911055) (lf 138549740404776)) (node (lf 1368103) (lf 14832771277) (lf 68726792364093) (lf 1368103)) (node (lf 4228243495) (lf 14564384921) (lf 3244321) (lf 4228243495))) (node (node (lf 1207006484530044932) (lf 105565532881064) (lf 7584161895) (lf 3211631)) (node (lf 7969822190145161576584) (lf 1459221259950268420) (lf 9445818464107210014928) (lf 131955757547606)) (node (lf 26940786663461) (lf 16040714439) (lf 140754267586750) (lf 26940786663461)) (node (lf 35737416622121) (lf 8389369933) (lf 3244331) (lf 35737416622121)))) (node (node (node (lf 4630683653) (lf 106114751783057) (lf 1153045214430691536) (lf 3350935)) (node (lf 1220629) (lf 11658630518499585720364) (lf 68727060930637) (lf 126453501706256)) (node (lf 10805780625) (lf 14027382981) (lf 2023635) (lf 10805780625)) (node (lf 483373) (lf 132506252353681) (lf 3293443) (lf 483373))) (node (node (lf 10134560903) (lf 417811) (lf 486445941139456068) (lf 3260747)) (node (lf 47830433718279) (lf 1432179870104240174) (lf 1135039063399170220) (lf 1753174)) (node (lf 10773132750418941878276) (lf 1794255) (lf 8389615707) (lf 10773132750418941878276)) (node (lf 11879686309) (lf 52232641372183) (lf 3293461) (lf 11879686309))) (node (node (lf 11342520455) (lf 4228276263) (lf 495453140528414758) (lf 3162467)) (node (lf 18143619751945) (lf 106115691389089) (lf 62129856946257) (lf 126455917625396)) (node (lf 2751782919) (lf 15906611405) (lf 563017030879117372) (lf 2751782919)) (node (lf 7449600047) (lf 6376104027) (lf 3195173) (lf 7449600047))) (node (node (lf 9731956871) (lf 4228358203) (lf 7047258153) (lf 3309935)) (node (lf 14698111123) (lf 125358017388676) (lf 9445818464106941382832) (lf 138553498501216)) (node (lf 57727649128487) (lf 62128917192783) (lf 17249050865) (lf 57727649128487)) (node (lf 62126769446959) (lf 123160135155916) (lf 3178801) (lf 62126769446959))))) (node (node (node (node (lf 141838207991812) (lf 35737416605713) (lf 1576312102422495310) (lf 3178813)) (node (lf 2951695233922430500872) (lf 4501284810151336230938) (lf 128108608659625) (lf 3219847)) (node (lf 87971266216078) (lf 1468220762757849094) (lf 811091) (lf 138553901154406)) (node (lf 468396903785332744) (lf 12396716465226540220432) (lf 17248821441) (lf 468396903785332744))) (node (node (lf 13221568645) (lf 106114751766673) (lf 9445746396616225063072) (lf 3293509)) (node (lf 3556974613) (lf 139101174472891) (lf 13429788193594314162220) (lf 98966247473176)) (node (lf 15101075617) (lf 1044953874766020804) (lf 1859795) (lf 15101075617)) (node (lf 12483674284) (lf 6107619411) (lf 3211529) (lf 12483674284))) (node (node (lf 7305658333200028598407) (lf 33538661720085) (lf 9003074085041039229092) (lf 3342673)) (node (lf 10268893331) (lf 1564847) (lf 1648379043718676526) (lf 2064508)) (node (lf 125905692598437) (lf 7315529805) (lf 16980599003) (lf 125905692598437)) (node (lf 15906349229) (lf 972895731106496662) (lf 3162395) (lf 15906349229))) (node (node (lf 10268778629) (lf 4161159190) (lf 9076843046387410583718) (lf 3342697)) (node (lf 88520954929301) (lf 9445602264933595545760) (lf 4169459615997977296944) (lf 125357211287616)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 9445872513900345131196) (lf 10847144907794660253702)) (node (lf 16040468655) (lf 1126020867820241050) (lf 3162407) (lf 16040468655)))) (node (node (node (lf 1089541) (lf 62125695639569) (lf 53332689952801) (lf 3309885)) (node (lf 7674638256168252833928) (lf 35738222026805) (lf 16175145189) (lf 83572547584016)) (node (lf 35736342700049) (lf 15503843527) (lf 2023669) (lf 35736342700049)) (node (lf 6789194545579406164104) (lf 15101206733) (lf 1157563658807279808) (lf 6789194545579406164104))) (node (node (lf 1105927) (lf 132503030800529) (lf 1876069) (lf 3227975)) (node (lf 99516071190661) (lf 139101174472877) (lf 132507057823917) (lf 125354526933016)) (node (lf 29140078370853) (lf 1044953874766020744) (lf 16980549861) (lf 29140078370853)) (node (lf 7315267629) (lf 14698569875) (lf 3244301) (lf 7315267629))) (node (node (lf 22541666164741) (lf 32988905898004) (lf 9003074085041038983332) (lf 3342685)) (node (lf 118207768879239) (lf 35738356162593) (lf 16175194319) (lf 125355600674856)) (node (lf 125906229502117) (lf 7315628109) (lf 2072701) (lf 125906229502117)) (node (lf 4228259887) (lf 1108003719927611542) (lf 3326235) (lf 4228259887))) (node (node (lf 11342585993) (lf 106115288703129) (lf 62129454243941) (lf 3260781)) (node (lf 7969714099905612644488) (lf 1613893) (lf 141303419363565) (lf 123159664394326)) (node (lf 95668787273862) (lf 4058707078566841466894) (lf 9445872510601273245884) (lf 95668787273862)) (node (lf 16040583343) (lf 8389369947) (lf 3326247) (lf 16040583343)))) (node (node (node (lf 1409392645) (lf 106114751783081) (lf 53332622934048) (lf 3277119)) (node (lf 1812127763) (lf 68723839311925) (lf 1941613) (lf 117657408552976)) (node (lf 1297071879269580816) (lf 127008023109831) (lf 2007219) (lf 1297071879269580816)) (node (lf 8560118009301034123400) (lf 16175079633) (lf 3227907) (lf 8560118009301034123400))) (node (node (lf 2617434119) (lf 3959857203) (lf 59930430971973) (lf 3162443)) (node (lf 1677910035) (lf 1564735) (lf 139104127590605) (lf 1376296)) (node (lf 55528088969221) (lf 745551) (lf 2023639) (lf 55528088969221)) (node (lf 4094009357) (lf 5503483924) (lf 3178773) (lf 4094009357))) (node (node (lf 9740061028098481635332) (lf 9002839869819446395028) (lf 56631493189671) (lf 3293535)) (node (lf 18143619768341) (lf 35738289045536) (lf 16040911023) (lf 105565196386356)) (node (lf 3154452519) (lf 15906513101) (lf 68727664902236) (lf 3154452519)) (node (lf 3154436111) (lf 15101272217) (lf 3277089) (lf 3154436111))) (node (node (lf 95117487743109) (lf 105565532881048) (lf 62129454243881) (lf 3244399)) (node (lf 7969822190145161560200) (lf 15369609413) (lf 9445818464107210014896) (lf 125359358771296)) (node (lf 22542605918217) (lf 13893165199) (lf 140754267521214) (lf 22542605918217)) (node (lf 26941189333009) (lf 12839492374438441861196) (lf 3260715) (lf 26941189333009)))) (node (node (node (lf 4630814725) (lf 132504104607919) (lf 1013430876934635680) (lf 3178821)) (node (lf 1677893651) (lf 11658900736126696767532) (lf 68727060930605) (lf 131951059927056)) (node (lf 12953329817) (lf 14564253893) (lf 2023603) (lf 12953329817)) (node (lf 483375) (lf 1728595) (lf 3318163) (lf 483375))) (node (node (lf 11208302727) (lf 12550840499) (lf 486445941139456036) (lf 3293515)) (node (lf 5838675991) (lf 12953575611) (lf 1957999) (lf 1835104)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 8389615675) (lf 10773348923201055662084)) (node (lf 12685025453) (lf 51682885648454) (lf 3326229) (lf 12685025453))) (node (node (lf 84122371432581) (lf 4228276247) (lf 468430992672604198) (lf 3195235)) (node (lf 17593863946260) (lf 141300197728433) (lf 62129856946225) (lf 131953475846196)) (node (lf 6912548903) (lf 5436465223) (lf 68726725247036) (lf 6912548903)) (node (lf 4058562945784431820814) (lf 8255152219) (lf 3227941) (lf 4058562945784431820814))) (node (node (lf 11745222791) (lf 4094124083) (lf 7584161833) (lf 3342703)) (node (lf 14698373275) (lf 1630279) (lf 9445818463007429755056) (lf 126459138850916)) (node (lf 26940786647049) (lf 62128917192781) (lf 17249050849) (lf 26940786647049)) (node (lf 62125695688721) (lf 138553297944780) (lf 3211569) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2e1808403077d 0x946128851704b5 0xeca28bc3a10781 0x69a386c5570a06) (w 0xcaa15fc2bf0582 0x14442b5470f891a 0x29c125456b8ade 0xf12388c2350adf)) (q (w 0x142413447138a6e 0x29c06f471588be 0x12c02780068e2f 0x1124289844e8e33) (w 0x147c29484648893 0x14742918570889f 0x1c7628583c08e37 0x159238fc23504cd))) (q (q (w 0xe841da47218a8a 0x1c9629b83c88e47 0x14741e64727819a 0x49c37643c7878e) (w 0x48407a47298dfa 0x9c413786ca8e57 0x1cbe08f80f48e5b 0x15a2398c42908b5)) (q (w 0x18e2399c5450b02 0x19ec33747358d0e 0x1cde2a285688cdf 0x1ce615685310e65) (w 0x15a239dc5870841 0x1cf62bf85450562 0x13a239fc2c7034d 0xf54377474188ea)))) (q (q (q (w 0xc44233474387ae 0x1d1e18883ca8e8b 0x1cb4352826d0d51 0x1d2e1eb86e48e93) (w 0xf323a6c5450acd 0x1cda1e6c5370626 0x11c437b474f8afe 0x172634385c88ea3)) (q (w 0x3123a9c51f04a9 0x8840d345c18b82 0x1d5e13986b68eab 0x75c13247598d76) (w 0xe5c21341d783b6 0x1d761eb86be8eb7 0x15b23afc2350499 0x17123b0c3e9092e))) (q (q (w 0x9cc364459f8b3e 0x18fa2e2c72d0dae 0x68419c85f90cb2 0x1d9626881a68ec7) (w 0x323b3c22d05c9 0x134427b47698626 0x15a23b6c4ab0ed7 0xbaa3b7c531055a)) (q (w 0x17ea3b8c11f0586 0x42a2fdc1a10b46 0xafc17247738586 0x11023bac2ad028a) (w 0xd4c19747778a12 0x6f40d34779865a 0x1df61d083b68ef7 0x1dfe359847b0d5d))))) (q (q (q (q (w 0x1e0636c812b0dad 0xeda2b5c4970ad5 0x17e40d047838a16 0x1e1609084248bf3) (w 0x1e1e246816d032d 0x1e2611081450331 0xb623b9c1270ee5 0x274079478b8422)) (q (w 0x15142b8478d816a 0x1e4634085968f1f 0x12f23c9c0070bea 0x1e56222844b038a) (w 0x12f40e081c50331 0xaa415881a68f2f 0x1c3c8863a8f33 0x8d412447918672))) (q (q (w 0x1e76340863a8f37 0x14b23cfc4b70889 0x9923d0c2430a92 0x168c2d047a3846a) (w 0xecc283843c8b43 0x1e9609a81848b47 0xefa3d3c507076d 0x12d419f47a98742)) (q (w 0x1eae27e84f706e2 0x13d627e81c109e9 0x10623d6c54d034d 0xdec20d47af8702) (w 0x16642cb80068f63 0x93428583b48f67 0x1ede14b855a8f6b 0x155a3dcc0b501bd)))) (q (q (q (w 0x2741dc47bb8696 0x1efe0b581a68f7b 0x6823e0c0a70ebd 0x141412547938f26) (w 0x1edc14b80a70f87 0x1edc14b87c28f8b 0x17d62fa81a08f6f 0x155a3e1c50904c9)) (q (w 0x10f23e3c3b50a06 0x18ec19c47c98a02 0x1f2e15281a68c77 0xecc3e6c5030ab5) (w 0x1f4611181a68f9f 0x9323e9c1c304a9 0x29c35c47d5814e 0x1f6611982588faf))) (q (q (w 0x165e2cc85970e31 0x1aea2ccc4b9088d 0xfac3c847198226 0x164c2c880068fb7) (w 0x164e05f83c28b23 0x38a1d7c3af0a59 0x15142b9452d8176 0x1f7e15b826a8fbb)) (q (w 0x3923f0c23504d1 0x14142ad47e38146 0x1a0c2e347e58496 0x1f9e162857a8b8f) (w 0x155a3f4c09d0769 0x1cd432847eb8932 0x1f9a39ac4070672 0x1c407b47e78a9a)))))) (q (q (q (q (q (w 0x1f2e15587ca8fdb 0x1fbe1268509087d 0x1fc627e835709ed 0xbac173821d0f95) (w 0x14940de82528fe7 0xf123fac1c10ace 0x6f412847f78756 0x133436f47f985da)) (q (w 0x188634386208ff7 0x69411f815304a5 0x1ff60968250834b 0x117a3ffc3ff0839) (w 0xfc07a48018a0e 0x201610f82ea9007 0x109e1fd838f084d 0xbb2403c4990ab1))) (q (q (w 0xb0415f87cb044e 0x149412a47f38fe6 0xedc1f4809d0ad2 0x20041e148098766) (w 0x202e2c382e69003 0x20360f4804302dd 0x1dea407c4ab0acd 0x95412d823f03c6)) (q (w 0x14d4233425b85da 0x144c29482568ef7 0x204e0f385729023 0x2056247839709f9) (w 0x1c022d0c5a1000d 0x117240bc47f08fa 0x1f4c12b48198852 0x1ff614687fc8fa7)))) (q (q (q (w 0x206e106820b0d3d 0x15ca40ec42908bd 0x83c384481f8f5a 0x10404548218d42) (w 0x79c3d6403f807e 0xabc15381a68117 0x15d426887ac9047 0x1e7431148258af2)) (q (w 0x12743cec2f50672 0x1cfc41248278932 0x1cfe29a84cd0fce 0x20a6155822905d9) (w 0x1eb40d382c50ae9 0xab412d82e69057 0x15dc28c857884b7 0x15de298873c8a33))) (q (q (w 0x1e1a1e6c0d30799 0x9b43c4457980ba 0x166629785988e7b 0x20223c3c2b10fe9) (w 0x167400347898a62 0x16562ca80068b3b 0x682003c59b000d 0x17cc0d0459b8be2)) (q (w 0x6862fb81a08be3 0xce22f9c6370671 0x18f419c45f78c72 0x18e631f83388c6f) (w 0x10aa19cc6410671 0x1994215463d8cc2 0x190632f842a8c7f 0x10aa32fc6630855))))) (q (q (q (q (w 0x1a242a1442b8cba 0x198634685428cbb 0x150a331c6850a85 0x1a0c2f345438d16) (w 0x18ae341862a8bcf 0x17ca2cdc6830b35 0x1a0c21545f38d06 0x177634385dc8857)) (q (w 0x19aa304c6870c11 0x1a1c2ca46658d0e 0x17c634385f08b2b 0x19022fbc6870bed) (w 0x1a1c33146418d0e 0x16a634085a88cc7 0x177a2dcc6810b71 0x1a042f545df8d02))) (q (q (w 0x188e34086228bd7 0x18f2317c6810c5d 0x19ec2f0463d8d02 0x19ae33d86788bc3) (w 0x180a312c67b0c49 0x19ec31846038cf6 0x190e33d86428c63 0x682003c67b000d)) (q (w 0x19ec31b41a18cf6 0x16ae32c85aa8c6f 0x17622dec6590b79 0x196431345d98cb2) (w 0x18ce32c86328c4f 0x195a322c6590c89 0x19642ce46578cb2 0x18e632c86388b3b)))) (q (q (q (w 0x179230dc61d0c35 0x18742e745e58c3a 0x17be30e85ee8b9f 0x18422dfc61d0b7d) (w 0x18742d846118c3a 0x187629887868b63 0x1fba32cc26d0ee9 0x125c2264679826a)) (q (w 0x4d4221467b8abe 0x4d43bb82488d03 0x1a1614b86c68d07 0x1a1e25d81c70ad1) (w 0x95a344c2350495 0xb5a345c14b0482 0x11ec384468d8422 0x11ec38247758e06))) (q (q (w 0x1a1c2b2477788e2 0x14640df808a8d0f 0xb0c17582e70aea 0x4d4124408b8a6e) (w 0x1fbe11982668f0f 0x8fc014c02904a5 0x18740f181a7034a 0x69612d82ed05ce)) (q (w 0x187621f85010aad 0x1fd61d283a30f21 0x12ea404c37f0835 0x92a416c35d038a) (w 0x5843c9482f8f06 0x15142ba483182b6 0x20d625f84e49067 0x69615685310349))))))) (q (q (q (q (q (q (w 0x876113821d034d 0xce2113c0b70f65 0x38241bc37d06fe 0x3e241cc18904c6) (w 0x5ec1354097812e 0x57c40c483b81c2 0x106c3b084ea907b 0x38c13181888ec3)) (q (w 0x210611d8792907f 0xb62421c2c305d1 0x1fd41da4845841a 0x211e208837d06fe) (w 0x2126027804b01ba 0x4dc0ae809f0f25 0x62c0c488390262 0xa0c14283e49097))) (q (q (w 0x1fd42d0884b106e 0x29404f815d02ae 0xdfc42488390312 0xf96208840f06fa) (w 0x20e61da80d704cd 0x27406b87ef04b1 0x18e433884a88fdf 0x213e1a583b8909b)) (q (w 0x574428c7f50765 0x62c0c481370876 0x27c05d85a090a7 0x215607280e3014a) (w 0x215e05b809f01bd 0x2166027804b0b41 0x99a42dc85710aa 0x17ec2d0823b016e)))) (q (q (q (w 0x4dc098815d02ae 0x99a42ec18b0312 0x218605b885f847a 0x2166430885910b9) (w 0xa8c07cc0f9050d 0x173419b850b0a06 0x132c1db860f0bf2 0x55c3f7859d000e)) (q (w 0x4dc21d815f02ba 0x9140c58189025a 0x19fc43085310a9e 0xfac1d9485990b2) (w 0x218e29b883290bb 0x219627584970e99 0x106c27583e90ad5 0x211c00f83b88ad7))) (q (q (w 0x624096815d0fde 0x1fbe20888490316 0x1432423c53110ca 0x62c0c48261086a) (w 0x126c2fc484981c6 0x8ec0ab8177087e 0x1674133826b0a12 0xbd4424804b01b2)) (q (w 0xed41d983e3014a 0x20dc1f583a3082e 0x15ac42d837f0c52 0x14620bbc861108e) (w 0x12fc0bb856b856e 0x14c43a6849709ca 0x13a20bbc47f0b02 0xadc1f2857b097e))))) (q (q (q (q (w 0xed4285826687cb 0x15b406e80db07d2 0x13a424b849b10b2 0x14c41f287ef09d6) (w 0x1b9c29b81130a8a 0x14321f2c1130dc6 0x8cc27287ef8862 0xbd42bd8255097e)) (q (w 0xed41d983e3013a 0x18a441b83eb082e 0xdfc1be885b0fea 0x8cc13382b70a3e) (w 0x212412a804b01b2 0xf8c04e80a505ea 0xe8c20b83b50766 0x216c314883707d6))) (q (q (w 0x11fc0b980d504f6 0x15141f2876106fe 0x5de23f81770a62 0x218a1f2c3f11011) (w 0x211e2c088098586 0xaec41f85970be9 0x20fe0af845e8b2f 0x1aea424c35d0ad1)) (q (w 0xab438c828d05b2 0x36c0c3417782ee 0x21960ae826890b3 0x99c052815d1081) (w 0x20ee430883b04d6 0x20ca433c58105d1 0x219c38c48698b02 0x125c2714867821a)))) (q (q (q (w 0x1c64161886690d7 0x7cc2c0884290cf 0x294179802090db 0x138a010c137009e) (w 0x211c35d486f86d6 0x21ce0bb820d10e3 0x48c106886d0dc5 0x83c43986e30d2e)) (q (w 0x1aea436c177041a 0x8344368873855a 0x2ec113417782ee 0x21b624c843c844f) (w 0xa7243ac3f30835 0x21e62cd88778c0e 0x21ee2af85570502 0x14f414085fb106d))) (q (q (w 0x21f62af85570836 0x21fe24c83f30c39 0x140c13480d70769 0x12640ba85570a0a) (w 0x1eca440c3f310fe 0x5740528883813e 0x14fc13483b50bea 0x21e2442c5050a06)) (q (w 0x20ec442855b04fa 0x1b1c44086c09077 0x155c29e88369103 0x1b1c1f9841b09c2) (w 0x5dc23f888110b6 0xa042f988769103 0x155c1be837f0a7a 0x126409884eb0abe)))))) (q (q (q (q (q (w 0x185a43bc3f310fe 0x9f4442c2bd0342 0x1b1c43b86c0910f 0x2226164847f048a) (w 0x14340ab823b0bf1 0x167421d8431030a 0xf8c027804b0766 0xdf441b88530746)) (q (w 0x126c1f284170836 0x13a41b5841890a7 0x2222445c8370672 0x20d2444c88102ee) (w 0x222c1f5851910a6 0xf9415b885710b6 0x1c0c376811305ae 0x44c43b86e6906b))) (q (q (w 0xb5c0ee887c90a7 0x126443b813109ca 0x165a43bc3f310fe 0xb5c148829910ae) (w 0x214c43b86e705b2 0x22242c78245106a 0x5dc26d84091102 0x14f439a417788fe)) (q (w 0x8ec28645978ab6 0x214e29f855a906b 0x1d3243bc5370af5 0xab4433487d8b02) (w 0x22060f988678e32 0x38c0c380370b21 0x144052809f0876 0xe8c1c383b50766)))) (q (q (q (w 0x19a433885f30c8a 0x105c1a38361094e 0x220436348898836 0x20e2440c1af1112) (w 0x191a41cc5050a06 0x9ec128488990b6 0x38c01b81869117 0x82c35d488d8096)) (q (w 0x223c4448386911f 0x106c20b8361108e 0x168c17881f310ce 0x219e36381771102) (w 0x85425386650bfd 0x17cc33484a68ccb 0x222602781869103 0x210a447c1af1101))) (q (q (w 0x166c2fe48438b0a 0x742214891842a 0x14240ba82649127 0x129a44ac43d0886) (w 0x15f43c74897835e 0x9a244dc4cd1133 0x1f6244ec0e302f6 0x15f443147d9825a)) (q (w 0x22860f58798913f 0x12fc266883d0dd1 0x1bac2be85370f1e 0x73c0e6826a9147) (w 0x85241dc83b114b 0x16540c385ff039a 0x2ec1dc82f30876 0x20ec06d80d7016e))))) (q (q (q (q (w 0x73c43d483b835e 0x157c2ab81ad1072 0x44408982451076 0x20ee0e782649073) (w 0x19142ab84a1070d 0x85444886050a7e 0x6b42af460586c2 0xe1a454c4a3114f)) (q (w 0x165c14e860d0c86 0x168a321c41b06c2 0x190a455c4a105e2 0x106c4548605033e) (w 0x19141c346059156 0xd842cb82910bf2 0x190e14888528b2f 0x18140fa85970835))) (q (q (w 0x14322cbc8ab1152 0x10ec218818704c2 0x21ec29e83a30766 0x82c0fb80e30e6a) (w 0x22a4455859700a2 0x91441c841b06c2 0x105a2cbc86702ee 0x5dc43385971072)) (q (w 0x181601c845e8b2f 0x20e60e981cd1031 0x8ec2ca80bb1139 0x214e10a88910bfe) (w 0x392433c8a30dd9 0x10fa451c04f014a 0xbc43fa48a98852 0x116a456c3b50772)))) (q (q (q (w 0x1682457c36506d6 0x4dc07280e30126 0xab436348b182fe 0x181601b86049167) (w 0x225a45ac897087d 0xadc13248b7868e 0x22ee14282bc9173 0x224a45ec4cd09f9)) (q (w 0x22c44444893826e 0x222633486730b22 0x22c61a4834f0885 0x1992441c8830c75) (w 0x2dc2ca4665835e 0xafa460c0bb117f 0x14942b448c38966 0x231629882ad04b2))) (q (q (w 0x19ca463c34f111d 0x232e44b88c98bf6 0xdb42d880750109 0x225c44786650ce6) (w 0x1baa2d8c3dd069e 0x1d2466c57d0b02 0x214c3d980850b5e 0x38c07280930176)) (q (w 0xdb40bf81370356 0x10341ee840b0e6a 0x142421e48cf87e2 0x222444b82650762) (w 0x39404981750176 0x233c0e7817f01c6 0x1cd2467c40d07e2 0x5c04248d187ba)))))))) (q (q (q (q (q (q (q (w 0x110c0d785b10cca 0x394468836d0762 0xa8c14345b19162 0x85445f85fe91a3) (w 0x185415e8264917f 0x22fc0ce80b70f66 0x199421f8509113a 0x16c4027805102f6)) (q (w 0x22c4206888d0816 0x222445a45b1919e 0x73413288610a12 0x223445885b1039e) (w 0x17da2d8c40d119e 0x44410a85ff07d6 0x2ec3ed48b58356 0x22d40e788a510c2))) (q (q (w 0x230413448b5826e 0x224410a823b0bfe 0xc2e185836e8bff 0x20e40e881d3116a) (w 0x73c43085a10c6a 0x5d42ff88a50176 0x4dc20881110356 0xd241a7889483a3)) (q (w 0x4dc2ff81cf03a2 0x74608881ab02ea 0x9a40bd83b101c1 0x17fe1f5863a86df) (w 0x2ec3ed80190041 0x110c458836f016e 0x1bb200cc43f0a12 0x8646687090b0a)))) (q (q (q (w 0x661f588c70031 0xdbe134817b01c1 0x18d403c84c70615 0x1ecc2d085b50cee) (w 0x14241b780b70176 0x10fc45482f30762 0x1e645886650886 0x1e40e688591149)) (q (w 0x44420881d10032 0x660bb85970b62 0x10f203cc8b304a1 0xfc419c41d1869e) (w 0x133428c430b87d6 0x1c24263c70706df 0x146425f883c8b63 0x23142d8c2c30b62))) (q (q (w 0x5fc072809d10ce 0x199601083e9025a 0x37c28483b10881 0xec422147db913a) (w 0x22343d9866d112e 0x3943ed80b71162 0x67442948599146 0x142413281cf057a)) (q (w 0x222430b8897087e 0x13c028817b000e 0x22c43ed80b710b2 0x165c00c8665111a) (w 0xc44231401982ee 0x1f6e26684890ccb 0x2222429c4290c09 0xec42218897013e))))) (q (q (q (q (w 0x223407180df02f6 0xe6c19548599162 0xb5415c85f49113 0x2743d98251051a) (w 0x38c07280b70176 0x7d4096817f026e 0xec407248958402 0x17e415c826502f6)) (q (w 0x225c221843f0a12 0x7d42d0859d0ce6 0x2dc45188b10402 0x9ec44a888d10b2) (w 0x165c0bb817301aa 0x6600c81130592 0x10ce2a884330a19 0x323e4c7c90ab1))) (q (q (w 0xfcc00c402d805a 0x12c29640198b2e 0x6600c86c08a5b 0x229a2cbc01b030d) (w 0x13342c74859835e 0x62a446c5750af6 0xcaa44ac137009e 0xec406f489d8912)) (q (w 0x6e40c2844304c6 0x1c30682a10262 0x22541f988570a5a 0x91416c82d704fa) (w 0x133423448a78032 0x1ccc36348b58a6e 0x14c436348bf9166 0xfcc35d88bf917e)))) (q (q (q (w 0x1c62453c3e9114e 0xfa445383f3117e 0xd0c1a385a2914f 0x231613e82669183) (w 0x1ecc0dc860b053a 0x140c1d285570ab6 0x37406d83b50a16 0x2254463c2450096)) (q (w 0x225408988c6919b 0x99c13e884a912b 0xee43e7850b01ae 0x55c43d843b0766) (w 0x212e0c581310312 0x12cc3a64895912a 0x952158c5310562 0x1d404144b38466))) (q (q (w 0x624098815700f6 0x16cc2d680510316 0x191c2ca8591070e 0x228c42d852d10ae) (w 0x106c20b88c106c2 0x146453801902ee 0x212a041c8090b61 0x44c1228867119a)) (q (w 0x1440bb88a70032 0x229c12288948b63 0x6600c80510226 0x5dc00c80210105) (w 0x662d880510226 0x146298857d0e6d 0x1c3200cc0190d81 0x1292041c343068e)))))) (q (q (q (q (q (w 0xf3a0bbc6390ce2 0x1e4a2d8c57b101a 0xfcc20b47378532 0x148429385b09013) (w 0x5cc45a84cd08c6 0xc4440b846d0a72 0x6423e84790dfe 0x16c629e855a8033)) (q (w 0x212e0fa82010bf1 0xac200cc0190d79 0x149c23148578afa 0x122418884cd079e) (w 0x219e290857a90b7 0x209244ac3a30765 0x207a453c585057e 0x1614114821f057e))) (q (q (w 0x20f41b3845e903f 0x22d60af842908e6 0x207c24484cd0fe1 0x159a460c585099a) (w 0xd8420b45498a92 0x1e3c0f7882a918f 0x2092466c2b110c6 0xe8c42e48cf858e)) (q (w 0x1fce09187f290bb 0x234e114821f034d 0xf3a158c2b1057d 0x119a46ac0b505fe) (w 0x168a46bc3cf0a4e 0xcfa2d1c3f30932 0x14ec2ab48d9861a 0x237629e855691b7)))) (q (q (q (w 0xf1a46fc29905b1 0xbf419648e18622 0x7ac0b748e38ef2 0xc9a472c46708c6) (w 0x157a013c32f004e 0xa412a4327851a 0x7be0f784d88053 0xca2473c8630f1e)) (q (w 0x18e03182f90726 0x15ca474c3ad0019 0xb5a475c4d1058e 0x1062476c2bb1072) (w 0x189c33848af915e 0x23c625288ef85ea 0x23ce1da81b9003a 0x128625082f10e19))) (q (q (w 0x992463c8c70835 0x9a247ac2bb02c6 0x59418348f782ca 0xd7c22d48f988b6) (w 0x95a457c8af06c6 0x81c16c48fb825a 0x23f624b855e840f 0x1f6a47fc4710d85)) (q (w 0x2941dc47db8a6e 0x12fc22e490185e6 0x156c29d85010af6 0x241614b85589207) (w 0x202483c3890849 0x426084810703da 0x7b603380af01ed 0x161c15f82ab0ff1))))) (q (q (q (q (w 0x96e298825a8ff3 0x1592484c1c50e99 0x133440f490b8956 0x3341e4481f8a6a) (w 0x12b427f490d87a6 0x10a424b843c921f 0x1b3c23d86d2887b 0xb94279887c9223)) (q (w 0x13ce3ee84d11046 0x106a489c5810fb9 0x79c11849158702 0x246615f82e6922f) (w 0x2044225491b9052 0x164430f82f4923b 0x248605a8516923f 0x111a040c0810215))) (q (q (w 0x111a491c4af029e 0xac42794925885a 0x13ce05383b48563 0xb8a3d8c7b10655) (w 0x13fa091c123043a 0x11bc21f421d872e 0x216416c446f8852 0x58c42049278532)) (q (w 0x2106135826710c2 0xf44494c3970849 0xf741f083b49257 0x24b6268851887c3) (w 0x24be1cb83d10839 0x159232ec1a10cb9 0xe7421149318afa 0x135418784629267)))) (q (q (q (w 0x52c128430f8a6a 0x13342b8493584e2 0xa0441a49378a6a 0x24ee29c86649273) (w 0x1a2a49ec4cf0a31 0x8b43b8468b8a66 0x9cc08f80f0927f 0x1d1e29c87469283)) (q (w 0x250e0a5826d04a1 0x14bc2a282af0acd 0x151447549458972 0x47403580ec928f) (w 0x252e10582d69293 0xf2a4a6c2970e21 0x7bc2ba494f8086 0x4443d741ef8ae2))) (q (q (w 0x254628282668f5f 0x242a4a9c2350a19 0x5b43bd490b8a5e 0x10824aac315085a) (w 0xf322c5c58b0256 0x12ac390495787a2 0x12ac2a447218a5e 0x25660f184fa8a93)) (q (w 0x203a4adc42d0895 0x15142b6480f8a5e 0x14e4188846892bb 0x258610684e892bf) (w 0x1d1a4b1c2970491 0xe2c27e4747875a 0x259e2dc860a92cb 0x23324a3c57d128d))))))) (q (q (q (q (q (q (w 0x4b422448cd8afa 0x25ae1f983b292d3 0xcc24b6c3ab0791 0x16c07a496f872e) (w 0x25ce24b84ea92e3 0x14bc2a284ab1261 0x25d61d687249263 0x14cc0a580ad04ad)) (q (w 0x1c7638e826892ef 0xf1c1e4831911d1 0x24c3c943198a72 0x99447a82690572) (w 0x52c11f825291d3 0x1d5610b875492f3 0x118a4bdc3a10785 0x14d4234497d8a6a))) (q (q (w 0x210a4bfc4cd08d3 0x49c0454843824e 0x2a42d0408b8b0e 0xfcc3e749818142) (w 0x40614581009307 0x148c28e857f0ae9 0xe241c7833e8517 0x71c14481a68713)) (q (w 0x1fda28ec5690aca 0xec434449858a6e 0x30c432813e930f 0x17e42fa859d0bbe) (w 0x26041f186609313 0x115c286824b0a2e 0x6d42af498b8742 0xce42fc83f5131b)))) (q (q (q (w 0x2a405089810b3a 0xd944c5824b0492 0x25ec22b850d07c6 0x19724c5c5170742) (w 0xf8c4c58295052e 0x25ec1d084570a1a 0xde426c465d8a2e 0x263412441f183e2)) (q (w 0xec1e143798536 0xc2226cc0c304d2 0x18e42a1498b86be 0x264621687da931f) (w 0x1f724c9c52b04ad 0x15b23eec4cd0a6a 0xb641f48497051a 0xe0408a841b09d6))) (q (q (w 0x10b433249958422 0x113e0f3844e8ccb 0xf3a4cbc4bf0a31 0x266e2bd89998a46) (w 0x15624cec3f30e45 0x14d42ba499f894a 0x239629a88e49343 0x9b429982a512f1)) (q (w 0x1f2c15f88049347 0x138a402c91b1052 0x133c4b24829897e 0x1d6e1eb875a9237) (w 0x3b23f6c3d70fd9 0xa34172496580e2 0x269e0908420934b 0x3ba4d4c4d11045))))) (q (q (q (q (w 0x70425d49ab80e2 0x26be08982d8935b 0x26c6139806501ed 0x22da3a3c0c90e8d) (w 0x16044a248b789c2 0x1f762be87dc928b 0x20723a3c3d50e8d 0x11c440c481d88e2)) (q (w 0x26d623888529367 0x25e22a4c52f0a91 0x9c44bb49798a66 0x216e29b885a92ef) (w 0x12824dbc4711151 0x160432c44a187ea 0x230629a88c08cb3 0x2012473c53711cd))) (q (q (w 0x11ec43648058b0a 0x237e10488de90db 0xac2446c5351119 0x9044bb42b18b0a) (w 0x20f6239883c92ef 0x20a455c3f51155 0x14dc466408387ea 0xac629882b0919b)) (q (w 0xae196802b11c5 0x238e23c847d0dfd 0x26e634d84710d39 0x11024ddc1350ebd) (w 0x1e4a4dec429026a 0x73c13e80930c0a 0x9a40c2824d0492 0x26fe0af82350f46)))) (q (q (q (w 0x26fc0c281ad0491 0x9324dfc15f046a 0x61c11a89bf0022 0x26fe214815f08e6) (w 0x19dc2fa849b0991 0x270609d824c8cef 0x24ca4e1c57f0f1d 0x191433849338b06)) (q (w 0x6640f087d0938b 0x1f460a58979032a 0x25e613e827f04c9 0x73c3e1c7c308b9) (w 0x2fc07049c783a6 0x15142c089a09393 0x273632884049397 0xeac1e749cf8bee))) (q (q (w 0xfbc1d949d18a6e 0x168448f89d38672 0x275e11e826893ab 0x1eec1d949d98182) (w 0x7439b47bb87ea 0x1cde1da83b30ab6 0x2aa4edc1d90995 0x25924eec5910b6e)) (q (w 0x6ac0a149df84e2 0x278e2ed814293c3 0x279606480ad01e1 0x15ea38ec0bf0e39) (w 0x31c00649e789ae 0x30406189dc93d3 0x14dc1e749eb817e 0x7340ec84e893db)))))) (q (q (q (q (q (w 0x13a40d7884c93df 0xa642ad49f189c6 0x81e087820693e7 0x99c13280370189) (w 0x14e418887f693eb 0x27de31a83088fef 0x105a2b7c2370add 0x19924fcc419068a)) (q (w 0x260419c4665890a 0x27f62c885a493f7 0x16742f149ff80aa 0x263a501c13f1403) (w 0x263e28688ad07be 0xb5416c82b91095 0x1a943a48766940b 0x142422e4a078592))) (q (q (w 0x20f43584a0984d2 0x26a64d489129417 0x924125801b1405 0x283e13781ec941b) (w 0x18ea508c09313b9 0x99a509c4030802 0xed250ac235017e 0x120c2324a1787e6)) (q (w 0x18ec31783089433 0x28760af81889437 0x287e11a815f04c9 0x26e07a809b01ed) (w 0x1c72510c0a701c1 0x14d42b9471d82be 0x104021810a9447 0x28962d089f68083)))) (q (q (q (w 0x289e134850b0b25 0xf02489c5351225 0x10c4014a298182 0x20741de826a9007) (w 0x28b600d813c9457 0x28be0d881b9087d 0x17ea518c5370ae1 0x18d2519c28f052a)) (q (w 0x16542e04a358b42 0x27f64fe80528b83 0x200618280c31001 0x17d251bc11305ad) (w 0x28ee09e8a398bbe 0x28f629e83ef0aad 0x1c760af8a2b0e39 0x253a51fc0cd078d))) (q (q (w 0x17ec33f494f808a 0x290e09682489483 0x1f12522c4c30ec5 0x4d42374a4787e6) (w 0x29c417446f8932 0x292e1cf83b49493 0x2252526c9b50b39 0x8040c54a4f87de)) (q (w 0xbcc2204a518262 0xc1440e4a53826e 0xf4420f4a5582c2 0x17d40ae87b294af) (w 0x296e05f851694b3 0x297629e83dd0aad 0x297e05c80bd0b41 0xb4a530c2c30af5))))) (q (q (q (q (w 0x1df2531c2990412 0x19341fb4a6585de 0xcc51346378c6e 0x3ea513c0bf006a) (w 0x8f404c80fb8506 0xce42e785a110c2 0x21861a284ea8507 0x25ea533c49909c5)) (q (w 0xe843dd4a69936a 0x9bc2c3877094d7 0x29be280845c94db 0x1eca538c15f13b1) (w 0x5d41244a738186 0x1c2e14a758f46 0xfcc2ad400793ea 0x29de0dc84ea8b87))) (q (q (w 0x26aa4a5c1151295 0x5543d14a7987aa 0x2a43d94a7b856e 0x29fe1b384e894fb) (w 0x2a0602580bd01c1 0xd4541c03b0311 0xd842744a858612 0x43c3464a8786d6)) (q (w 0xefc01c8a108d1b 0x25ea544c3a10a2e 0x18bc0558a850126 0x2a2e19c863b0b7e) (w 0x2a3600881370315 0x29fa547c01f0315 0x168431a8a851316 0xe8428b83bf0072)))) (q (q (q (w 0x168253fc5170182 0x15fc4194a918186 0x2a5648f83b29527 0x297c2d083050785) (w 0x20c24e84ea952f 0xbd41ee88949533 0x25ea54dc6290672 0x58418281890062)) (q (w 0xbc40e883b282c3 0x18a417a89d283a3 0x2a76264845c93a7 0x2a7e1fb83df0a19) (w 0xc6a534c30514d1 0xcac046837700fa 0xcac1cb83d8811b 0xcdc1fb431b865a))) (q (q (w 0xf0c0258a829543 0x16c2541ca5f0b42 0xd7c2ff45b187de 0x10641df89f9082e) (w 0xbc41d945ff8742 0x1e42551c33913f3 0x286c552c15f13b2 0xf841a482f3144e)) (q (w 0xd941da83b71392 0x2fc28b83a10b26 0x17d409889b6954f 0x1ecc15c82bb0cee) (w 0x19de52a871d107a 0x27c05283651449 0x9ac16781889553 0x2aa4296815d0096))))))))) (q (q (q (q (q (q (q (q (w 0x2a9c052809f0cee 0x145c1d0859306ca 0xaec4204677817e 0x2ab633b86b69557) (w 0x1442b6886b0dd5 0x1ccc557c5310a8a 0x202a399c8730a62 0x202e37e88b30e52)) (q (w 0xc2a558c3650be5 0x103420180df14be 0x61a559c3a1076a 0x12c1e18ab58076) (w 0x184c15e4ab7817a 0x9a42ca81dd0476 0x57c52a871d107a 0x2a9c04f80a5017e))) (q (q (w 0x4c40e788848e3b 0x2adc135823b0312 0x2aa40ae84d90096 0xe842c98aa70e3a) (w 0x2ab438ec0bf0a2e 0xbcc51382829553 0xedc4e483e10692 0xe842c98365076a)) (q (w 0x272a141c0bf0a2e 0x2aa435b49cb8586 0x192632483f69553 0x267a05cc0b9123d) (w 0x17cc3b186690a7e 0x14fc2ac499f87de 0x17cc4cf8648955b 0x2ae604b8286933f)))) (q (q (q (w 0x3841b2804f0f39 0xf841a480bf0786 0x2aa41d083b5076e 0x16544e64abb94b6) (w 0xcd41998404939b 0x16844f08ab6957b 0x1012541c5e51506 0x29404f8a830cb6)) (q (w 0xf0c1b282451552 0x296c1ee83a1017e 0x27c541830b1576 0x9145548abb014a) (w 0xe8405f83c306ca 0x150c2864abf94b6 0x2b0e19a8a9a9583 0xf0c1b28ac5880a))) (q (q (w 0x2fc541865b14b6 0x2aa455d80a5013e 0x15ea563c3a1048a 0x6b40c548299052) (w 0x2b2629f829d0362 0x2a12565c0dd0835 0x17841828ab713c2 0x18d4303860d0b22)) (q (w 0x27840c34acd9506 0x28942f1815f143a 0x8cc47d4acf8b3a 0x9ec56784d9156e) (w 0x14cc19c83431596 0xf0c1b2809d0dce 0x29404f80bf1506 0xecc1228aa91576))))) (q (q (q (q (w 0x296c20083a1157e 0xbd247dc0d5158e 0x23ec089841b0686 0x27c5418629158e) (w 0x9145548abb014a 0x23ee1d08abf0766 0x1f6626c87d9156d 0xf0c1b283dd0809)) (q (w 0x29404f8a830cb6 0x101255bc3a1048a 0xd9455fc2f5066a 0x2a0c32d86290786) (w 0x2adc1d083b3048a 0x62255bc0a5013e 0xaf2563c18713c2 0x8ec22e8acb83ba))) (q (q (w 0x57c13582690a12 0x1f642ca8a250c26 0xf0c45986c10a66 0x37456447d98592) (w 0x1f6420d85570abe 0xbd456683430696 0x2a0c31483c3013a 0xc2c1d982c9048a)) (q (w 0xd9454188fb156e 0x29404f80bf0786 0x9141d08a5b1576 0x5448f47d99552) (w 0xd9400a879c91f7 0x39255bc3c301c2 0xed4559840d002a 0x2ada559c3a1076e)))) (q (q (q (w 0x2aa452d83e1017e 0xe841da83b70692 0x145c1f08ab69553 0xe841da83b70692) (w 0x2732564c0bf1577 0x1f6435b49cd86ca 0x2b362aa824e8fb3 0x183614f81a10c19)) (q (w 0xf8454080b9156d 0xe841da83b70692 0x1c7205cca5b154e 0x196c56246778cee) (w 0x19dc541859306ca 0x296c1d0809f014e 0xcdc56140b98172 0x29402789c88cef))) (q (q (w 0x44c20d40b98172 0x296c3eb8ab28e3b 0x2aa205cc0b90fb2 0x1f6405c86c9014e) (w 0x4c415082d28fb3 0x97c11d884b030a 0x183c214815f0a1a 0x1aec060859d144a)) (q (w 0xf7c1f783bf0072 0xbcc28b83a1066e 0x2a063ec86a28c1f 0x13244db81751031) (w 0x269a541c20d111e 0x1d6a4d3c74b0afe 0xd5c3c24aa78242 0x15941eb8aa70d0e)))))) (q (q (q (q (q (w 0x1922554c57f0a8a 0xe41a480c10b22 0xed41db860f05e6 0x19261d083bf0a2e) (w 0x206255bc9610dbd 0x160c5534ac383ba 0x299c562c6c5154f 0x168419c835f06ce)) (q (w 0xe41a483e90182 0xbcc28b83a1077e 0x2a0432486bf0c1e 0x183e1d083b7076a) (w 0x1cea324c7390df9 0x299e35f812b0eba 0x1e0439dc3d70e75 0x2b3e53386a28f03))) (q (q (w 0xed41f487d90c1e 0x30448f460f8742 0x2b4e01c834915a3 0x269e37289a70dd9) (w 0x1b6c36f857f0e41 0x1e1256ac6d90dc2 0x242c40d83d70732 0x206e298857f1552)) (q (w 0x206a553caa70e11 0x206e1068aa70a8a 0x1bec553c48512fd 0x206c554c6f70df2) (w 0x269c1068ad502be 0x7c0c5818702aa 0xfa428b8ad3002a 0x206e1d083bf05fe)))) (q (q (q (w 0xfbc3b18291133d 0x269e1488aac933f 0x57c48f801f030d 0x2b145544aad91f6) (w 0x61c0aa86bb12c2 0x286c00f835f06ce 0x30447d8aad123e 0xd241f4881b07de)) (q (w 0xe417f83b5076e 0x1a8c28b83a1077e 0xe12307c7d90c1e 0x29b4324481b841e) (w 0x1214216877a8c93 0x183c1f48a669553 0xe841da87d90d46 0xc040ad87628c1f))) (q (q (w 0x286c33e8a8294cf 0x2aba541c1f50c72 0x10fa557c6ed10e6 0xa1c132850102ea) (w 0x212c16782d10476 0xb4c140850c958b 0x98c13084350bf2 0x2b140c4818b02ae)) (q (w 0x27f4528ca51094e 0x2abc2ff8961022a 0x172c1af8367012e 0x1ecc2ce86730616) (w 0xd241f480c10b42 0x145c1d083bf0072 0x2b1617983f307d6 0x1b41cd889d0db9))))) (q (q (q (q (w 0x2a0c34986df0e16 0x1a4e17f820b041a 0x4540298a7f14a1 0x17fc2d3870b012e) (w 0x1674339830b0b96 0x3042d087b30b2a 0x2a0456286d70d26 0xd2417787d905e6)) (q (w 0x145c1d083bf0072 0x1b022e5c3f307d6 0x1c12349c57d0e42 0x1c1a44ec7011552) (w 0x1a4c3818a51954e 0x25840aa8693913a 0x7c1af8367030e 0x2ab447d891f1436))) (q (q (w 0xbfc1a483e90182 0x1aec1f983eb0072 0x145c1d083bf0b96 0xfa445f86b88b97) (w 0x175a2e5c5cb07e6 0x138c08b84a90cde 0xedc2e5860e8baf 0x165a2e5c3a1076a)) (q (w 0x6c0c545978022 0x484499460f8022 0x1a8c35f86910d8a 0x24ce244897e8cdf) (w 0x183c105820d0cdd 0x138a4bfc3e91512 0x17d253fc35f06ce 0xa5412741f783ee)))) (q (q (q (w 0x22dc0c54a83825e 0x93c0dc84a6916f 0x27f2553c1350cf2 0x2b160c58aa98112) (w 0x139a0dbc1ad036e 0x2b4e0fc818903b2 0x120c266842d12f9 0x193431282f495af)) (q (w 0x10aa312c34907ee 0xbd43ce861f0602 0xd2431285530a1a 0x14c1c180888857) (w 0x17d2044c18909ca 0x12a2326c20503f2 0xfbc31d4ad9869e 0x80c0fb4adb87ea))) (q (q (w 0x12ac247844883ef 0x7344fe81868407 0x2b763d985f503ee 0x852550c3331541) (w 0x2b861c18adf810a 0x206e570881b09c5 0x612554caa90311 0x2a82418c83115ba)) (q (w 0x26f43418a250aaa 0x193c05483b10d02 0x138c10a49bd9302 0x55c2fa4ae1810a) (w 0x247a572c18515c7 0x2b9e1da83b70692 0x2a52574c15f11d1 0x198254ac3331542))))))) (q (q (q (q (q (q (w 0x6121efc3df0502 0x2b745724aeb82ae 0x2a4099875e95db 0xe844dd8ae695df) (w 0x212c5724af195de 0x8d41248295051e 0x16843278a9495cb 0x22603a8088952b)) (q (w 0x2bce1a883451551 0x191c0eb81dd0112 0x169c3d985af0b42 0x11540444af58b2a) (w 0x1ec1428af30a1a 0x16843238af51312 0x169c3d985b50b5e 0x226512815f0b2a))) (q (q (w 0x2b8240dc0751035 0x115440d8351068a 0x262403d82850a1a 0x2b6404489c702fe) (w 0x16bc2d086730c8e 0x28940af86010b6a 0x2263d985d50236 0x138a0edc1db00f5)) (q (w 0xa1410a850d08aa 0x271c0bf8989010a 0xd0c1a5834d1552 0x46c04483b3123e) (w 0x175411a812f15d2 0x287c0ed815f0c02 0x16d41d08a95144a 0x25e456e40898f66)))) (q (q (q (w 0x614124817f835a 0x2a54512815f0112 0x2b7a044c3a1046a 0x138c0edcac502f6) (w 0xd46140850d0862 0x1d414f819f12f2 0xbc41b38369036e 0xecc512898b0236)) (q (w 0x26f44df824915ca 0xe8411a8089026a 0x16bc2d086350b3a 0x1ecc30586010baa) (w 0xa1415d85f48113 0x197c105850d05a6 0x4bc5028ae90232 0x175411a8ae5052e))) (q (q (w 0x14fc5718aa88b6b 0xccc1b4850d00ea 0x1674512898b0cbe 0x1ecc2d785a10c6a) (w 0xecc1a5855e95bf 0x2b863d98adb13aa 0x1e8c571c1cf0be9 0x2b7c28681750a7e)) (q (w 0x91c57083010cbe 0x1ecc1d08235025e 0x20c456f4ae18b3a 0x924149829b15ba) (w 0x8d42da811b15c2 0x1ecc2ea859d0742 0xda456e8ac495bf 0x262c03a82930236))))) (q (q (q (q (w 0x9245728379144a 0x4d44de89bf0942 0x1754578808915be 0x1ecc2ce86350b5e) (w 0x1f6411a8aef0b42 0x1bfa044c0c30182 0x17d24dec7010e7e 0x8ec12f826103be)) (q (w 0x994142850c84bf 0x2b86282855695bf 0x1f645444af384ca 0xe841df80890b96) (w 0x2b3c35d4af58a2e 0xecc1f487d912fe 0x2242e58af5003a 0x2261d08517077e))) (q (q (w 0x1bb437387210dd5 0xe40608af08e43 0xec41d083bf0a2e 0x91c13182d292ff) (w 0x4544fe8ae50312 0x2a42ce87b30bfe 0xe841df80390126 0xb3c53a4acf8a2e)) (q (w 0x212c2ff8237051e 0x24c054859d0f66 0x2b3c1d083bf0072 0xe844bf83b70a2e) (w 0x2bc649986fe959f 0x2274578890b14a1 0x2b640aa84e70042 0x1984142819d0f46)))) (q (q (q (w 0x197c11a850d0a76 0xbfc385835f06ce 0x24c339859d07d2 0x29d244ec3bf0072) (w 0x143433083df050a 0x1c2c44e865f046a 0x26042ce8acf0616 0x25fc1db80930152)) (q (w 0xe841df803907d6 0x80c375489d8a2e 0x247c1a1841292ff 0xed41d980930152) (w 0xe841df8039113a 0x22763ec80890a2e 0x26041af834313a5 0xed41d984130152))) (q (q (w 0xefc01c889d07e6 0x227604483a10a2e 0x1b6c37089310dbd 0xbfc0af869293a7) (w 0x61c1df820d02aa 0x2a24008801b0316 0xfcc1f487d90742 0x1a4e44e85cb0112)) (q (w 0x1a8c13787890d8d 0x844e986bb1166 0x175c20c47898742 0x83c50d835f06ce) (w 0xefc0af8789040a 0x4400d818b030e 0x1f641d08a890002 0x172c1d883f107d6)))))) (q (q (q (q (q (w 0xfcc1f48693113a 0x7454445d78112 0x1c82349c3a10766 0x1c8601089d30ede) (w 0x22742e587d90d25 0x27bc55345d78bae 0x18d433987a51316 0x167441885f915ba)) (q (w 0x6e411c82370b42 0x93c1f883f305e6 0xed41db8679049a 0x1ecc5724237826a) (w 0xe841df80390b3a 0x83c08b46798a2e 0x129c20c84e90edf 0x1a0c1af83670372))) (q (q (w 0xfc41d8830b0d02 0x1ecc2ea89810ce6 0x8dc05480a10cf2 0xe841df85170072) (w 0x24cc36144a7826a 0x6144bc81f68d03 0x55434086c48d07 0x262c20a81170d06)) (q (w 0xbfc11a89bf0492 0x1ecc2ea89810c6a 0x8dc05480a10cf2 0x4d41df85170072) (w 0xe843ec8089094e 0x22dc4db44158bae 0x104c1c0898b13fa 0x2a409a84a7082a)))) (q (q (q (w 0x260433986350142 0x1f6404485d7046e 0x145c1d083bf0072 0xce414985b0882b) (w 0x128c1af898b1062 0xfcc250861d0826 0x26040508635082a 0xefc01c82370152)) (q (w 0x1f641d081350a2e 0x106211bc5d70112 0x25c14382a305a2 0x19cc2e3861104c6) (w 0x225c465835f0cd2 0xa8e0d781cd111e 0x18242f8809711a1 0x98c08b85d30b92))) (q (q (w 0x83410784e10832 0x6bc28485010546 0x294c4498187039a 0x2a24008801b151a) (w 0x2243ec83eb07e2 0x145c11b85cb0bae 0x942151c3a1077e 0x262c209441584de)) (q (w 0xecc1798a88894f 0x172c2eb87d90546 0x1a4a151c3a1046e 0x2243ec82a307e6) (w 0x1bea044c2370b96 0x1d6a11bc57f0afa 0xa243b242a38b06 0x70c28d88250f1e))))) (q (q (q (q (w 0x14bc2478203088a 0x70e2a2880f0956 0x4842e5c3d71251 0x182601a8ab48baf) (w 0xf0c01b8031030d 0x70c36046098c12 0x194420584048cf3 0xd2442685f709d6)) (q (w 0xed41db83e11506 0x13aa2fbc20d150e 0xd3c43046818696 0x1a0e54383dd0c6e) (w 0x1a0641b86810671 0x103c275834b1099 0x1824097824705b2 0x83454386811302))) (q (q (w 0x1d6e20083a10bee 0x260416c82470c11 0x1d6c1d9830b081a 0xe842fb820d150e) (w 0x16042bf86e48bef 0x26606080988eb7 0x18943b2c4030f39 0xed41db83e10692)) (q (w 0x1012312c3a115de 0x28923c4c65b152a 0x1982418c26902be 0x118431f850d050a) (w 0x1e22430c2350f46 0xe8405089810cee 0x136457780890c4a 0xb4a3c4c3a1046a)))) (q (q (q (w 0xf0c430826302ea 0x91c5748309098a 0x16742fb8ae5025e 0x100c200867f0c6a) (w 0x189405087b31302 0xe8411a84d915de 0x20c61de88308bef 0x1c12430c97f0dcd)) (q (w 0x218436082031396 0x21862668a228407 0x1bb438487070586 0x5d427380210406) (w 0x132c12487a3025a 0x19840cf8281050a 0x8d431f850d0a76 0x1dbc27541758cfe))) (q (q (w 0x11840ee84c907ca 0x20c40ba815f143e 0xbbc1a1834b0bee 0x1004509830b0766) (w 0x19fc2e887890806 0x2844c085910f66 0x2bbc04487d90c4a 0x5d61d0823509b2)) (q (w 0x1d4562817b1035 0x17f42d68383036e 0x14d4361417b8b22 0x1392101c5450aea) (w 0x5ec2718385041e 0x26fc0ab89db00f6 0xbc42ca85b3026a 0x1ee2c885d10236)))))))) (q (q (q (q (q (q (q (w 0x5ee09a817f0f49 0xf8c286843100f5 0xbc433f86470672 0x1ee1d0823502f6) (w 0x6dc03a8351053d 0x1ec1b0836d06d6 0xbc408d817b02ae 0x260409a83a1046a)) (q (w 0x181c2fe85d10b5a 0xfda03dc0a10b22 0xeca0bdc8b107ba 0x4d41d0817b00f6) (w 0x27e203dc9810c9e 0x1ec2018a130616 0x26042ce87b315ca 0x4d43af82490142))) (q (q (w 0x8d457784d902ea 0x1ee04487d90742 0xd2c19c8a870949 0x212c2d883790abe) (w 0x5d633982970c86 0x28620bdc3e30a19 0x5fe29a842d099a 0x273a107c2470abd)) (q (w 0xa161fa83dd07e6 0x1564252863d0cd9 0x2b441e143518a1a 0x92c1f983f50856) (w 0x2bbc1da83b707c2 0xe0e1d0823509b2 0x2aa21fbc15f08c1 0x26240ab87a3039e)))) (q (q (q (w 0x16b411a812f00ea 0x154c12444e78b22 0x18fc286853f09ce 0xdac2da811b07ee) (w 0x2b6c1b2836106da 0x16744c083f307ea 0x2842c885d10f66 0xe8411a84d90706)) (q (w 0x2bbc33b44e795de 0x8d426c83831302 0x2bac2fc45ad8742 0x45c123829303ee) (w 0xd2c20d83790abe 0x8d419c84050686 0xccc17a45b38cb6 0xecc0ba85ad0b66))) (q (q (w 0x1ecc31485d109ce 0x2844c085910b3a 0x1ec04487d90706 0xe8411a84d915de) (w 0x1e940e787a282eb 0xa6c2ce85f902ae 0x1d7c12480a10526 0x2bbc26c8175026a)) (q (w 0x1ee1d0807b046a 0x1bf437287390db1 0xe0e106868282eb 0x2b1c17a86270bc5) (w 0xd941e18031006e 0x43ce84e78002 0x16b600e879c8003 0x25ca2d9c5d70d89))))) (q (q (q (q (w 0x834211856506f6 0x1b6456a85450afe 0xfa409086db0a5e 0x16d61d083b50db2) (w 0x1b5c2c5c3d70b15 0xfa436c86a70b6a 0x270a2dac3a1076a 0x175e3cc853509ae)) (q (w 0x71c4de890b0e0a 0x14c42a285690aca 0x1bdc48586fa8bef 0x17de2a282370bee) (w 0x2a1a312c4830889 0xdac1fb85f7041a 0x19b64e783650cc3 0x1ba233bc0c110bd))) (q (q (w 0x14c439c874f0bae 0x175c39c86e48baf 0x273c1b2836b07ee 0x7c00a81868d07) (w 0x1a0a3b7c9d90b42 0xfa41f085b50cda 0xe841da83b70692 0xb9c0f287ca8b6b)) (q (w 0x192413782c30ee6 0x1c244b086ed0b0e 0xdac1e182a3016a 0x4844e7836506c2) (w 0x1b8435a81e58dfa 0xfa41a485b50c93 0xe841da83b707c2 0x83430789dc8b6b)))) (q (q (q (w 0x1b740bf86de8cdb 0x7451246838db6 0x4ac3fc82e68db7 0x5fc384478984de) (w 0x206e01a8ac68f4b 0x206c1e1483182ba 0x17742ca80c302ba 0x217e03d86b89037)) (q (w 0xc22447c20d09d5 0x1dbc315889d82be 0xbd42f2861f1062 0x742f2c3351536) (w 0x142445c85188c3f 0x57c1fb845f097e 0xf0c03d89ea8c57 0x22430f801d0742))) (q (q (w 0x22741e1461f80f6 0x18c400280c113b2 0x101432886551036 0x1ec04483a10c3e) (w 0x24c48f461f803a 0xccc1b284e70786 0xe8400e861f113b 0x1f64044807b0b6a)) (q (w 0x142415d8a9c8c3f 0x17dc0af826904d6 0x101432a866b0706 0xf741f48365077a) (w 0x183c105866e8bef 0x10141c186511036 0xf0c04983dd07d2 0x16d41d083b30bee)))))) (q (q (q (q (q (w 0xecc1f485f70cc2 0x22403d83a10c3e 0x10122fbc85f0fb2 0xe8440d86510bca) (w 0x55424284668c3f 0x14d4216861f13b2 0x2732330c2ff0e06 0x57c18289d90bca)) (q (w 0x198633087070cd7 0x1c2409684830895 0x984425866d030a 0x18fc216850d0476) (w 0x1b8438185330e0e 0x18a455f466d8126 0x30c40d85a10ca2 0xe8433083c30126))) (q (q (w 0x1ec2da801d0bee 0x15c2330c7d90112 0x160c266866d0a76 0x1c242d0859d0a6a) (w 0xfdc4b080930e0e 0xd841b584e70786 0x74330833306ca 0x1bf42da83a105de)) (q (w 0x1f64044807b0bee 0xe0c151870889cf 0x48427383b307d2 0xe842fb86b50dfa) (w 0x80a151c7d90112 0x7430f8677056e 0xe0e00e866b0eb6 0xe0c273c9eb0785)))) (q (q (q (w 0xe8444e801d0742 0x10b43124383803a 0x7dc0d588908bef 0x2a1411d85df114a) (w 0x1b6c26c86091062 0x741d0881b0c5a 0x8ec2ef864c83ef 0x18b426c8831150a)) (q (w 0x741d0881b0db6 0x80c16186ba8c3f 0x5cc2a782a30eb6 0x186c56982bc8407) (w 0xd1432d823b0022 0x9ac13489dd069e 0xd941de89cf080a 0x57c31589d91002))) (q (q (w 0xfa41ee87210406 0x1d6c1c185450766 0x153c2da82a30742 0x5cc05c808900f6) (w 0xd3e11d8ade8407 0x1ec1c1c01d13b9 0x7da312c1730172 0x189406183c30c3e)) (q (w 0x80c201807b0742 0x1b720fbc1730112 0x143230fc6d71396 0x190430d86259176) (w 0x55c184862d0c6a 0x2544ec86770786 0xe840fb80050182 0x5cc04482030806))))) (q (q (q (q (w 0x276440089dc83ef 0x740af807b0172 0x2aa0fbc1f702e6 0x187a326c9d90b2e) (w 0x19860af89db0e66 0x17cc33e85b70c9a 0xfa420583f10c72 0x1ec1d081f70766)) (q (w 0x80c20084030172 0x1dba0fbc1730112 0x4185867d0cc2 0xfa420583f10c72) (w 0xe840fb83b5076e 0x80c200840300f6 0x2a120fbc1730112 0x9ac1a1841b059e))) (q (q (w 0x30c0ae80010786 0xe8440d862d0706 0x100420180b900f6 0x80c0fb81730112) (w 0x1432330c01d0762 0xc22331c6410cc6 0xf0c15c86630c5a 0x1406080950cee)) (q (w 0x100c2a783a10cc2 0x5cc04482030802 0x14d444d466183ee 0xb5c12e850c8cc7) (w 0x19ae49c884b0a86 0x16fc32f8a050c9a 0x10341f8830b0c72 0x1ec1d086610766)))) (q (q (q (w 0x7dc20084030172 0x5cc044854f0406 0x2814335876e8cc3 0xc2c31c80010cbe) (w 0xed41db840d07e2 0x153c03d83a10cc2 0x5cc04484010806 0x27720fbc20303ee)) (q (w 0xfc4556465f8b2e 0x200432f83b5076e 0x80c0fb815f13b2 0x5cc05c807b0742) (w 0x1214402879483ef 0x10b429982ef0682 0x25431286768407 0x743b785a102ae))) (q (q (w 0x18f400086258c36 0x100420183391426 0x9bc08f82028cc3 0x1ad438186ed0e0e) (w 0x27dc1e142038dc2 0x140426c89eb0c4a 0xe841018a6b0a0a 0x100c0fb80b900f6)) (q (w 0x198400e81730112 0x5cc03d80890742 0x16ec2f081428407 0x19ae0da81428cc3) (w 0xe84101896b0d8d 0xc4563420383ee 0x278454283c3006e 0xc241e1466d8c12))))))) (q (q (q (q (q (q (w 0xf0c1b289ce8cdf 0x42f283c28e43 0x1ec04483a10186 0x9f42ad45e582e6) (w 0x143431f861b057a 0x19dc0ab89cf07c6 0x17944ee809513b2 0xe844f583c306ca)) (q (w 0x5cc05c807b0112 0x179600e83b10406 0x146417384d70f95 0x9bc399c5870586) (w 0x1bb438386fd0e52 0x179440dc6e10d6a 0x7dc0b980b900f6 0x19b431245e58406))) (q (q (w 0x196c2ee86410c62 0x7420286510caa 0xe842f28333066a 0x80c0b9807b0112) (w 0x1be40bf86fa8bbb 0x79c3e545e58dee 0x9bc095878905d6 0xfd440d41e78b0e)) (q (w 0x22405c83dd139e 0x80c0fb817300f6 0x19061d085dd0766 0x107c077832308cd) (w 0x4842168535090a 0x1b9c37286e90e96 0x29b42f243238d52 0x1acc0bf86b08bcb)))) (q (q (q (w 0x17ea2f2c5e50d5e 0x143431f85cf1572 0x81427185510aaa 0x19442f286828ca3) (w 0x55c13082630646 0x183c2cb81f302aa 0x27405c807b13d6 0xecc1ee83e90406)) (q (w 0x2d41b085dd06d6 0x22432083650786 0xccc32483a102e6 0x7dc05c807b0c82) (w 0xecc1ee83e90406 0x5cc04483a10bba 0xc8e29f88348407 0x18240b085e113c1))) (q (q (w 0xe8405589dd0b76 0x5860b980b900f6 0x177608f81270d59 0x14622f2c12b0d7d) (w 0x19063fc81e783ce 0x5cc03d80b90cbd 0x80c0af89d91002 0x9bc3ae80f08407)) (q (w 0xaac11846498bca 0x1dc43f982e700fe 0x161c1618773100a 0x2bc05686bf001a) (w 0xd941e180b50c92 0xfd404483e1139e 0xe841da899d0bca 0x80c35d826f02e6))))) (q (q (q (q (w 0x8c60b980b90d46 0x8c436c87810d4d 0xe844ce83b507d2 0x80c0b980b900f6) (w 0x27c401042318d76 0xb9c33e815f13b6 0x22cc00086390ede 0xedc20583f10616)) (q (w 0x100408f82c3076a 0x1ad42da826f0806 0x2241d082310dc2 0x7dc0b980b900f6) (w 0x582101c6bb0406 0x5741c1416194e2 0x1d92118c67704d6 0xb342af45b58802))) (q (q (w 0x16d41a1834b0836 0x25ac00e89eb0462 0x1ec04483a107e6 0x8c610181730172) (w 0x1430486610155 0x18f40bd84048b6b 0x55c0d085f50caa 0x16d44ee809513b2)) (q (w 0x5ee4f583c306ca 0x16c42af834b139d 0x190c118817b0532 0x27ac1e1836502c2) (w 0x2e403d83b3003a 0x5cc04483a10406 0x16d64f5872082f7 0xf74118807b0742)))) (q (q (q (w 0x5ec1fa81730112 0x17d431e850c8c93 0x212a31ec2910aa6 0xb5429f81190bb2) (w 0x984131863d06a2 0x267c1b283c304c3 0x804105820d02be 0x1924307859703ea)) (q (w 0x2241d0817b07ea 0x8c410181730172 0x8c608c82d882f7 0xd46309862105e9) (w 0x2b9a31ec2bb0bf1 0xf0c060807b0002 0xf841db89cf06ca 0x5ec1da83f5133a))) (q (q (w 0x19261d081730112 0x7d4100820b04c1 0x7c00a818b030e 0xf0c1fb89610c92) (w 0x273c1b2836106d6 0xfd44ce83e1076e 0x5ec10183a1076a 0x5ee0b980b90112)) (q (w 0x61e1da85ad0765 0x22420084030742 0x80c0b9817b0546 0x1214266897c8403) (w 0xd0c1a5888f0e12 0x1c1c17f842d0402 0x744f581610786 0x1ec1d083b50766)))))) (q (q (w 0x7dc0b982030e06 0x27c43d2416182f6 0x5540af89db0e0e 0x80631c867d0e06) (w 0x19341db80010edd 0xfc418585bf0402 0x100c20081610816 0x7dc101817b0546)) (w 0x2e403d80890742 0x182e6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,57181316243497),(3,25994192743172843956649988),(12,8412530502476195242009),(16,141295566585920),(19,1044953874766020741),(20,9002857885867424759941),(21,8560316189676816998536),(22,108312969494662),(31,6494006103054195196039),(32,104464813129863),(40,1139543211641372853),(49,972890232742617221),(60,7121271974300132475004),(61,756661917841793065),(64,62266690256615718287179910),(65,8389271629),(68,756661918311833641),(69,123709488111800),(70,4706088545150464891001834642219144),(75,155037179535383),(76,3210102791484442050579),(77,7969822190145161552008),(92,756661917841694745),(124,698235057715145910666859528210),(125,155037179830299),(128,119859586490514),(132,7600779218981177393286),(145,7121298999747664085137),(186,8265132205116064530484),(187,33853944789827131569438764),(191,132506655170726),(195,3689763195391155224652),(208,220455974060076),(210,633901773084789919550507647136),(219,1159747650817283381482278220590130634397106180),(225,1153060609002873028),(232,468429893161074765),(235,3355828239),(237,125063971277144579623536419961971358486751246160252420125938991108),(242,23021104116323416981708750506547399133518549844009),(243,77379554359468630314524820),(246,7969822201690503454853),(247,9445859000902171279566),(248,131957436235919),(259,292766964148019217),(263,4612172457768235868181),(270,9445818463007429894320),(275,218254736023556),(280,87046201079882417162092560),(283,141304223629408),(296,846777897163456660),(301,77380587377133459514589332),(303,119687714655254476625207310),(321,55531175878676),(322,68725852840014),(325,139103322136766),(344,9335160519309470924981),(351,12953575596),(389,224306882388046),(391,127558852821199),(396,1040450275608019076),(397,72846340884910794071015560),(401,68726054076475),(403,103912238317660),(412,224306412503116),(423,53881573171238),(424,1436703261813415940),(439,140753663484094),(444,563000534513369133),(449,2545884882548090355718),(452,15101280465),(471,75566940623001157109170323),(483,118761685827734),(486,14497276039),(495,1837536825943236669),(496,6376087572),(498,62128917159968),(507,495453140528185385),(522,7121289988698641997972),(531,9445872500154570481824),(533,136128899390811753019663568973790565515268),(537,37782953708079925550268453),(542,1067410293204492356),(548,1062977070777794724),(551,8560329680133324923046),(564,1071984270166769830),(567,4612194981816908029993),(592,8389435469),(595,98531217871284161563123718),(601,9002857885867424514099),(611,9445868005349290639462),(620,47834259144711),(627,3210102802481303166980),(633,50583038238745),(634,9445818464106941382829),(651,6308945942),(652,17181819070),(654,77380587633871626241040558),(662,22542136057863),(673,1819522427433730106),(676,9445872508951535780027),(693,17181818943),(695,32989308690457),(699,1139534415548293293),(700,1040432680804884615),(709,1139534415548391577),(712,213856219611140),(713,47834259308569),(714,216055242866692),(715,468396903785209861),(716,9335097462319832473764),(717,213858904293420),(718,222652312633348),(719,3318039),(720,224851335888900),(721,4612194982366664204356),(724,3252489),(725,3318025),(726,3689754181594427990037),(728,8389353532),(729,140752589103216),(730,1947346557762065627086103225999364),(732,3252501),(734,3318037),(735,3350805),(736,3172948079714691497988),(737,68727664812092),(738,833250047998459944),(739,3186971),(740,3219739),(741,1153054010858799257),(743,3350811),(747,9335065932171618074688),(748,3318049),(750,106113677393944),(751,3252517),(752,3285285),(754,106113677860960),(755,3186983),(757,3252519),(759,3350823),(760,216057927548972),(761,213861052039244),(762,217707194990636),(763,9003096605238333579460),(764,222105241501740),(765,224854020571180),(767,1783478785061609504),(769,3285297),(770,468430992672219143),(772,3837314625581896466439),(774,4575080794195117850668),(775,468400752277233669),(776,3350845),(781,3350847),(782,4612172464368527310884),(783,1139509668616863796),(784,3219781),(785,3252549),(786,67958890897765148638019190185523322886),(787,3318085),(789,1152978686124277801),(791,3252551),(792,3285319),(793,3318087),(795,4575224926977527496780),(796,222657145061452),(797,217709342736460),(798,1819489987813916716),(799,224307217989731),(800,633893309312739997939292905620),(801,68725651284027),(802,3318097),(806,683374336966807570651482882069),(811,3318111),(812,9334921795542730481829),(814,17115575176316046046027324257856569350),(817,16980517095),(818,1108016365720871127),(821,10773389486384832880644),(823,98531217826241567279726598),(827,5838979091),(828,1153060609002602596),(829,604183958513249628683049336892),(832,1010193228048634083570570797104),(834,138542827675701),(835,633901773896676373164203933900),(836,4026966036),(837,8449437547607555735699),(838,508942496181723153),(841,3468402264855359455253),(877,30830486412042050748956678),(901,463924093772251215),(902,68726725247044),(903,8523332619641111781512),(904,4026966041),(905,118761685926086),(906,468430990793293846),(907,29139205824534),(908,105559626096665),(909,17181819091),(910,436899746759057433),(911,4161183766),(912,29017724957496905730457622),(913,6174728212),(914,118761685926038),(915,118761685926041),(916,1134995625105686592),(917,8302007711854148894856),(918,833265447134036008),(919,7969862735735947444360),(920,495453140528439366),(921,8523409178085192802464),(922,427891448395448396),(923,2535603285634363845710905885212678),(924,139102986444981),(925,1013430875390738585),(926,8560158544446727987336),(927,140753663484076),(928,508967237945262128),(929,119307280056406),(930,9076843046387410722982),(931,127008022667411),(932,833265441161150488),(934,1153060609204256956),(935,1139544861244620988),(936,1026943867390058592),(937,9113790554088039424148),(938,106115355779241),(939,106115288473640),(940,101715093749800),(941,141304223498304),(942,14563876960),(943,3557064724),(944,42041906573270440252408935167459459104),(945,3320765255823988736044),(947,77380144655278989490192553),(948,118210855846020),(949,9445818463007429492911),(950,77380587593332633128796335),(952,1153027619828400281),(954,1135039062794535017),(955,131956831232101),(956,1044953874564694152),(957,1044962122311188646),(958,5839028244),(959,1080989265095893016),(961,4563820564),(962,1153045214162190489),(963,454896551270432809),(965,508942496047562769),(966,7969822186295728988181),(967,140754468913390),(968,3320765255821304053764),(969,2140029502323630850052),(970,623995533130310267332200071364),(971,623994324093810174514053849224),(972,139100905971886),(973,4026966052),(974,3689754181594427990020),(975,76473561146694288360972484),(976,76473634987712128386293907),(977,4161183782),(979,6644334612),(980,6308945990),(981,633898146676441616215547707565),(982,16845750444),(983,508960090515251217),(984,70125003331081981381017632),(985,218254266122244),(986,50581091942420),(987,563000535318700052),(988,83015275585556),(989,68727664689229),(990,9999974468),(991,1040433780048076967),(992,3557064729),(993,495453140528119846),(994,563000535318700057),(995,68726725246996),(996,4612172464368527114300),(997,106115557138606),(998,68725651431484),(999,68725651308604),(1000,574473396168393918636818047112),(1001,9002839869819446468756),(1002,29140413874201),(1003,12079800341),(1004,92365956767769),(1005,132506655146199),(1006,139104396042430),(1007,12818104342),(1008,3557081110),(1009,238708374114467845),(1010,563000534983155732),(1011,16510730427),(1012,9999974482),(1013,563017031214735452),(1014,8301863588420205617300),(1015,4501496501875354673202),(1016,9445818464106941358256),(1018,373841655125557252),(1019,127008291619031),(1020,68009198656824039009681556),(1021,1076487316615069748),(1022,828761847171096613),(1023,77380550627779194218217676),(1025,7969822193993922060423),(1026,1085473625417883808),(1027,563017031214735420),(1028,68725987065888),(1029,623980117481219574262028566592),(1030,105014636109975),(1031,9445872513900143747260),(1032,1022418282630906004),(1033,9445859000898815402159),(1034,9445818464106740195504),(1035,131956697014313),(1036,495453140528439334),(1038,56631627399206),(1039,132506654875825),(1040,9298239956233342033961),(1041,139101174472878),(1042,1153056760711856300),(1043,37783101318059662709923844),(1044,75566940379744647374504016),(1045,140753998561452),(1046,1080994217999442085),(1047,37387422310420),(1049,140754468913342),(1051,1837530776884428881),(1052,468430992873758767),(1053,27491079413798),(1054,60480052568105),(1055,468430992672604201),(1056,31132127449513970209177604),(1057,1085491218207965360),(1058,508942496047636512),(1059,16980304065),(1060,77380587633871627382005948),(1061,1819489987478298665),(1062,37480722248671019093557292),(1063,59929558360084),(1064,3394552232119497703428),(1065,468430992873545735),(1066,224852275568648),(1067,139104395632813),(1068,68725651152941),(1069,132506655056022),(1070,6510305348),(1072,1153058959735447742),(1073,140754468659390),(1074,27490542338055),(1075,135255903985854),(1076,139104731275454),(1077,1067415241476603984),(1078,563012082607079492),(1079,4169450606599095320655),(1080,16980303936),(1081,139100905971776),(1082,68725986951200),(1083,137454927143102),(1084,2361457992901419450412),(1085,37782916774043436552929324),(1086,1139544861982597308),(1087,4612194982366664204324),(1088,37480832969667857997201452),(1089,27203708975691972105781252),(1090,288265014660677676),(1091,288265014862004268),(1092,8892375587506359509128),(1093,58035376132517817715196052),(1094,9298285040065083605182),(1095,4169450606598088564777),(1096,33852284393686771224117264),(1097,3984965149810598518789),(1098,6174761028),(1099,13429788193594314162225),(1100,139104731668718),(1103,139104395911358),(1104,1139542110049312935),(1105,22542136057861),(1106,3288719382),(1107,135256105033900),(1108,486445941273698340),(1109,68726456885325),(1110,3726656676937343221764),(1111,3837386691975785865248),(1112,468429892825489444),(1113,106115557138556),(1114,56631627472937),(1116,12818202662),(1118,9445818460808339390640),(1119,120959232548988),(1120,132506654974145),(1121,1139543212782264511),(1122,33539064479766),(1123,53332488609824),(1124,200664764760108),(1126,139104395911349),(1127,1153056760711733420),(1129,132504104681649),(1130,1108003719926571031),(1131,74357498235999620187865238),(1132,119861197504711),(1133,137997098778716),(1134,68726725247067),(1135,563012080190726176),(1136,127008090284182),(1137,126459138875433),(1138,8560329705973257404550),(1139,9445872508401847296206),(1140,255035294982229660999998291972),(1141,1153058960071073967),(1142,3837386693622905561120),(1143,1643868844672458756),(1144,33853944789819434383802372),(1145,277331515718272871215120556093),(1146,56629211316271),(1147,56628204453895),(1148,807170154911494033511581073447),(1149,3689691126247949672454),(1150,130300517253180),(1151,15435898981),(1152,55531511422981),(1153,609123927916993239555825434662),(1154,563017030878896181),(1155,1153045214162182304),(1156,9445872510598051635365),(1157,9445872513900143747292),(1158,1108009217821393049),(1159,77380144830940816776732848),(1160,1080989266169634856),(1161,1139541563112169662),(1162,508960090381090833),(1163,8855513613009849483408),(1164,9445602263833815384224),(1165,1153054011328946352),(1166,604184865318294815096062640276),(1167,3689691126247949647876),(1168,10134208599),(1169,73753367372096930460377261),(1170,9003074085041173471396),(1171,563000535318634528),(1173,1153054010859249824),(1174,140753663148207),(1175,1153054010859290839),(1176,139104396026076),(1177,132506654916774),(1178,8449455562006065258644),(1179,140754267545831),(1180,53881573187643),(1181,1071984270166999255),(1182,140753663287486),(1183,9445818439364708212889),(1184,7969862727489610236052),(1185,8449478083853298245780),(1186,139103590424749),(1187,139104731668655),(1188,6789163011584847675537),(1189,436884902143926289),(1190,68723839246361),(1191,9076770979996205637767),(1192,8254898198),(1193,67076786634805),(1194,1044962122512277639),(1195,15101255815),(1196,77380144857966262831538351),(1197,9003056070092773687460),(1198,1139544861982818492),(1199,1071984270166909094),(1200,4169459613797343305769),(1201,562985691106394148),(1202,6789163015433339715732),(1203,2597141),(1204,1062977070777794597),(1205,68725986967620),(1206,1108005919353659542),(1207,8892375602351109079176),(1208,7969822190145161576583),(1210,118761685434515),(1211,1031423831812808851),(1212,4094124070),(1213,5839044630),(1214,1071984270166999238),(1216,224853684822022),(1217,68725986852924),(1218,120411020517574),(1219,51131921694773),(1221,1468229559052197894),(1222,563000534983090213),(1223,168796837484111449341893368582947433660420),(1224,132506655170775),(1225,9002961468658854166676),(1226,626473226744648405331644784657),(1227,17181425775),(1228,1130538760830238870),(1229,9076870059187202670742),(1230,68725987008532),(1232,140754267463870),(1233,1031430430090764457),(1234,9445602264933327044669),(1235,68726725025851),(1236,9335160519309470974141),(1237,7969754636150751019156),(1238,1080994217999302833),(1239,436884902009765913),(1240,65289115463598735545761925),(1241,60480052568102),(1242,56631627014151),(1243,59380540940324),(1244,1035953268285317136),(1245,55528894308372),(1247,463926290513469476),(1248,454892702778163205),(1249,139104731644129),(1250,2990417),(1251,468430989384081446),(1252,47830433693704),(1254,29017724957488105341894660),(1255,432397797070323788),(1256,120410953269398),(1258,309515235992452785096099938308),(1259,2550317075),(1260,5838782483),(1261,1648378493358686247),(1262,1918569481602930360324),(1263,6678482550991082406036),(1265,14315123789751604518916),(1266,65289927187903518518485139),(1267,1126035162276544687),(1268,84122774061188),(1269,391841756427231236),(1270,118211594469526),(1273,563017029805154349),(1274,10256777048638680662034),(1275,1837524728295251974),(1277,3320765255823652986886),(1278,885524789128048197636),(1279,1475820599486753849348),(1280,161079661477892),(1281,30224768984008543076139012),(1283,5192893603971444587753110965125144),(1284,495453140527923222),(1285,8486186881529671917592),(1286,247606143699950350403966746630),(1287,7969862734087149789317),(1288,1918569482702643314692),(1289,1783478785128718412),(1290,47832916992025),(1291,68725986967572),(1293,3763541157889266212870),(1294,468430989316923400),(1295,56629010014249),(1296,29138736037896),(1298,3763487110841554223108),(1299,47830433603591),(1300,51682885648403),(1301,3800484194979173351462),(1302,10773132750418941878293),(1303,468429893160902701),(1304,140754267521239),(1305,1842007985816510510),(1306,179771359150084),(1307,436884902143983641),(1308,161082346160172),(1309,17531343052985563626119172),(1310,8389492827),(1311,118761685827737),(1312,201764276387884),(1313,90713736257586),(1314,279808000370424894123485380652),(1315,563003284097769497),(1316,37387422310425),(1317,14160723988),(1318,14942326625993236824068),(1319,8389353540),(1321,468429893160738821),(1322,463926292795170823),(1323,1013430876867526816),(1324,17531121683047830522052612),(1325,6308945945),(1326,68726725271643),(1327,1842020078028251140),(1328,137455464202433),(1329,563012080190865453),(1330,13221158932),(1331,2089311044680134223620899460161575),(1332,56631627538439),(1333,68727664730189),(1334,1013416031178588313),(1335,554003234286264358),(1337,1787976882365546500),(1339,4169432579004164341805),(1340,7932861148003331915924),(1341,12819161141),(1342,1787958190533656582),(1343,508966138500735047),(1344,92369178132567),(1345,292763115857453076),(1346,98531291680769657035685929),(1347,508963938873499696),(1349,1159777600484875861610389310281839626846117892),(1350,3837377657284981858309),(1351,3837233542096905895941),(1352,1842020077893992452),(1353,139104731537598),(1354,307039356430408874657946058756),(1355,123616465476733266517180420),(1356,563012082808234032),(1357,15052993576341768601604),(1359,861643747659026959978300276786),(1360,1567320846489067599),(1361,15052998078292933886030),(1362,255042852133814457166240727044),(1364,1159747648657206751264525863732923117592428548),(1365,255035294871549189410982510596),(1367,544751652403188684672771686464),(1368,1751952487889862727),(1369,436901396495933460),(1371,594265624577617304826616905769),(1373,450407793170759700),(1374,192420978090061),(1376,122106083015010073623085106),(1377,3837386693622771343398),(1380,54981420064788),(1381,1432205708694642746),(1382,4612176961917619044372),(1387,132506655170758),(1388,13429788191944442880044),(1389,217711691669582),(1390,17281140446292341691412265411371122692),(1392,68726725247027),(1393,1783460090947706924),(1395,3689718120907678990340),(1398,65798895305566459736377569633347092484),(1399,3557105669),(1401,563009333223735334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076012,get4 s2076012 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076012 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5860c480310785 0x18740bdc7fd0abd 0x28bc14e41f78932 0x1d8c41c81848403) (w 0xf0c1b28a1b14ce 0x10ec25186091422 0x16c42ad855f0a7e 0x5cc05c807b0112)) (q (w 0xe841d982f31156 0x2544ee42038002 0x10ec21886090a1a 0x1c82130c3e314ba) (w 0xc40c442a38126 0x1fba328c0370c93 0x273c044465f8aa2 0x252c029466182e6))) (q (q (w 0x56c40c818903ba 0x2ac54585fb000a 0x16a42dc884b0532 0x18e432182f30406) (w 0x25ac4ce8a130672 0xe84201840107e6 0x22ac05c807b0112 0x5820adc1730002)) (q (w 0x166c425836502b2 0x27742db85bd0be6 0x98415181598156 0x190c10182f30532) (w 0x2e41d087230766 0x4455807b0112 0x15720adc15b02e6 0x189415e843104fa)))) (q (q (q (w 0x286c4fb83e30c36 0x276433b815702be 0xecc1da88ab000a 0x2241b283a10002) (w 0x2b8c0c4416182e6 0xd411d826b0262 0x16e426c815d0c12 0xf0c0b080ab13ba)) (q (w 0xed41d982f313d6 0x5cc05c807b0742 0x30439041618002 0xfcc00088ab0742) (w 0x80e0b9808907ba 0x197c1918add04bd 0x97e3d984310946 0x1d40cf81db12f1))) (q (q (w 0x138c2ac81b7053a 0x1ecc30586010b5e 0x46c12f843f0a02 0xd841b6836b0786) (w 0x1ecc2ea8adb06ca 0x22ac04483a10c12 0x5cc05c807b07e6 0x417981610406)) (q (w 0x9942828558833f 0x55c08d8aa9039e 0x1d4100836106da 0x17543058adb0bea) (w 0x22ac04487b30b5e 0x5cc05c807b07e6 0x4c417981610406 0x67c21a83230876))))) (q (q (q (q (w 0x1c8203ac3a10002 0xe8403a819f8186 0xf741f980011156 0x1d60b9808902c2) (w 0x6de00088ab0cc1 0x1764042c11b0109 0x85208dc5f91122 0x171c30185d1010a)) (q (w 0x46c14380970b9a 0xd841b683c304c6 0x165c0ab81b706ca 0x27740088017151a) (w 0x128c24c85550a12 0x110c22086090aa2 0xf741f980b900f6 0x58410181730112))) (q (q (w 0x41d08075076e 0xf0c55885b6802f 0x5c00d89eb0156 0xf741018075076e) (w 0x1ec04483a102c2 0x445581730172 0x128c1918aec802f 0x2bb203ac7b30862)) (q (w 0x56c00b40858f66 0x10ec3048074812f 0xa4414c808480eb 0x182421f85010ab2) (w 0x55c15d81de810b 0x17d4425836d06d6 0x67c3d9859d15b6 0x21409884350646)))) (q (q (q (w 0x2e41d082f300ea 0xfcc00b80011156 0x80c0b9808907ba 0x3e42f84075812e) (w 0xb5408c85d30b92 0x6dc1b283c304c6 0x2a342cb81f50416 0x1104304850913ba)) (q (w 0xfcc00b80b900f6 0x80c0b9808907ba 0x15441d08075076e 0x25c2aa80010946) (w 0x10cc11d8158810b 0x2e425180850036 0xf7400b88ab00f6 0x25c10181730112))) (q (q (w 0x41d08075076e 0xa4414c8158810b 0xedc04287c91126 0x25c1ee820300ea) (w 0x1ec04480b90742 0x5c00088ab02e6 0x304552866e802f 0x73c2fc4075800a)) (q (w 0x8ec1358131150a 0x5743048a550786 0x1d43d980c309b2 0x100450986390c5e) (w 0x1d6c40540758806 0x216459826f05ce 0x21404bc61f0dc1 0xadc35d86a30bba)))))) (q (q (q (q (q (w 0x2164ec867702be 0x57c1a78acb1455 0x1c1a07cc429107a 0x69208cc6fd0e66) (w 0x177413781190eb6 0x3e435d80970d46 0x46621781730742 0x184c08c411b8c2a)) (q (w 0xd9454281cf0be2 0xf0c11d826b0262 0x13640ae860914aa 0x46c31787b30186) (w 0xbc41798075010a 0x5c00083a10766 0x5cc05c808900f6 0x13140fc8760810b))) (q (q (w 0x14c443985450996 0x25c45f86ed155e 0x18e430d867d01f2 0x102c20683f10616) (w 0x5c03d83a10806 0x22404283dd07d2 0x22fa04bc00102e6 0x3e600b808507d2)) (q (w 0x1a8c07c858b0dc1 0xfa404b81750172 0x5cc03d8017010a 0x7445298aa481f3) (w 0xe8421488b514aa 0x175c37641198002 0x1ec0ba80f90dae 0x46404b83e9002e)))) (q (q (q (w 0x5cc044808507ba 0xbcc1788074810b 0x404483a10766 0xbcc03a409782e6) (w 0x40b980890742 0x224a07cc09707e2 0x258403a8a8d112e 0x3e41db864d13b6)) (q (w 0x18e42df86710cfa 0x25c20583f10616 0xe8420184010232 0x405c807b0112) (w 0x1d60b98085002e 0x15941cb838f0975 0x15fc2a28577083a 0x1fec36e40978a62))) (q (q (w 0xbc403a89ce81f3 0xd9400083a10766 0x28d208dc1730112 0x34542815d0122) (w 0x1b44108a1d0312 0x160c024805b00ce 0xf6c1c487850652 0x22417f83650236)) (q (w 0xf5c1d982f305de 0x2e435a80010742 0x1d400b86fd02e6 0xed41d982f309ce) (w 0x5cc000807b0742 0xae40d0865480b7 0x27ac13384050576 0x4dc09883b70a12))))) (q (q (q (q (w 0x18dc45882f103a2 0x5c000807b0742 0x2241ee8075010a 0xccc0f2406d82e6) (w 0x16c1f483dd00da 0x2241d086e10d6a 0x5cc00b80b900f6 0x12fc505401780ea)) (q (w 0x20cc28c853500b7 0x69c484888a80db 0x1b416382c50f32 0x1a9c35685310afe) (w 0xb24000807b0172 0xed404e801700ea 0x2460b980850742 0x277208dc8570e7d))) (q (q (w 0x4de0af8a5513b2 0x25820acc0750d7d 0x1e144e1837b097e 0x1b0c3ae85b30a6a) (w 0x2e403d81370afe 0xbcc1da801700ea 0xe840b980850766 0x2460ac80910002)) (q (w 0x14d403682c71055 0x1a9c358857f0aee 0x1464163879880db 0x108c1ab868709e2) (w 0x15fc2b2874f0242 0x1afc03685450a62 0xf7408c842f00ea 0x400b809107d2)))) (q (q (q (w 0x5cc05c807b0112 0x12fc2668ab6826f 0x14d421189c306f6 0x4dc36e857f0242) (w 0xf7408c86bf00da 0x2e400b809107d2 0x214000808900f6 0xce2000c07502e6)) (q (w 0xecc04f82f1152e 0x5e1d08901076a 0x21fc2af81b10279 0x13443e5406d8932) (w 0x1acc2c28519140e 0xbc431d85df00da 0x1ad4161896b05e6 0x10fa03ac2450d52))) (q (q (w 0x156c09e84e91102 0x8040cd81cf03ba 0x142411d82bd081e 0x177c30d86110a0a) (w 0xce426c826b01c6 0x286c01d80350c76 0xecc00b859305e2 0x1d405f8ab3014a)) (q (w 0x41d084030802 0x85c3e54075848a 0x216175807b85ce 0x1774044c2c30b0e) (w 0x2463a486a90d5a 0x21042fc825d1585 0x181c100855d0946 0x14342c8859d0476))))))) (q (q (q (q (q (q (w 0x2e605f8429060a 0x4662c385850df5 0x9ac08682b7010a 0x2894513803b01c6) (w 0x91413686c70172 0x27c2c98901017e 0x21635d83a1076a 0xf8c04287eb0d8d)) (q (w 0x164c1788365139e 0xe8403a80910766 0x1b203aca810002 0x13644fd40858bbe) (w 0x267411a82f10123 0xe8435a86a712d6 0x8ec100855a826f 0x184426c85050a12))) (q (q (w 0x25ec19c80171436 0x2fc05386e11156 0x100c1d081371566 0x3e20acc0750802) (w 0xf8c28c87eb0172 0x1b644e782c30b0e 0x27c17883650dc2 0xed41d98593014e)) (q (w 0x1d41d086a31202 0x13cc35440b982b2 0xe8403a80b90dae 0x284c04286d280eb) (w 0x47c17982f1100a 0x41d086d512d6 0x14fc2fd4085848a 0x157c2ad81cb0946)))) (q (q (q (w 0x524128828d0f96 0x277c06380cb001a 0x161449f40b9823e 0xbc405c833881f3) (w 0x1c2205cc3a112d6 0x1cb405c8021127e 0x52403c40b98002 0x277c06380cb001a)) (q (w 0x284c2ef806d023e 0x2e41d982f305e2 0x100c12283a1013a 0x439680850802) (w 0x79a03cc72300ea 0x21636687f90b0e 0x79a05cc8050df5 0x177408c80b90586))) (q (q (w 0x161c03d40b981aa 0x7dc37e8a6d0586 0x3542ee80850172 0xe8439680790fd2) (w 0x1ada03cc0750002 0x8d426c407b8002 0x28450987b3010b 0x25ac36f82f305e2)) (q (w 0x2e61d080210b0a 0x2e40acc93f0d89 0x21fc107806c8173 0x2144c0406d8932) (w 0x177c03686e102b7 0xbcc1788a130672 0xe8403d80b90766 0x100c03c80750002))))) (q (q (q (q (w 0x22ac048406d8802 0x9cc2e286d5046a 0x1d400083a100da 0x1b639184010806) (w 0x21ba03cc11902b1 0x126452e89cf06c2 0x2443f686fc8123 0x1adc03c83b305e2)) (q (w 0x1b42ee80010742 0x1e604e807501aa 0x161c04885cb0da5 0x9cc36a86cd1156) (w 0x2e606a85dd0002 0x1b405c80790769 0x1b635d80750742 0x1d62c3812b0c81))) (q (q (w 0xbac17682ab057d 0x8843e5891880f3 0x1e7203cc079042e 0x74c43d40b987ca) (w 0x209c54c84e310b2 0x103c08cc01d0f3a 0x100420182450172 0x5661d0896b003a)) (q (w 0x12440aec5331239 0x1b1436081618296 0xe844b582ef02b2 0x56604e8a8104da) (w 0x56438188b31285 0xe841da8a81013a 0x49c35f415980da 0x5d404486be82eb)))) (q (q (q (w 0x2260ac8a8104da 0xafa0acc7d70d45 0x67e17382ed0442 0xe841da808902b1) (w 0x7454c879c8113 0x32c032800c8343 0xb840f589df031e 0x149415f85750af6)) (q (w 0x95c15587cb0a3e 0x52c29989430eaa 0x9cc38089771346 0xecc08c870280cb) (w 0x125c41441a58742 0x113416d851f0a4a 0x14cc4a1881104ae 0x103c03c81a50296))) (q (q (w 0xbbc00e80b9021a 0xe8420184010766 0x1e6139809d048a 0xa341d982ef0cf5) (w 0x52c29989431022 0xe8403c86f70dfa 0x1d6139809d00ea 0x9cc03a80f900c9)) (q (w 0xde45064065813a 0x8b4139877080eb 0x22403d86c50b0a 0x3e608c86e080f3) (w 0xb8c36381f30341 0x2e408682730586 0x4661d083b3003a 0x1a020d0c1ff022d)))))) (q (q (q (q (q (w 0x9244c08a0d0356 0x41d08235010a 0x46414681a58142 0x103c07c83a10766) (w 0x10041d9801d0172 0x1ec03283a10806 0x19603c806d0112 0x9cc0cf85870d7d)) (q (w 0xf0c05a896480db 0xf8c1a589cf06ca 0x9cc1d9855b0abe 0x1b1c1d0806d051a) (w 0x1ec04e80650bca 0x12bc22440658112 0x19ea036c491028e 0x1c8a03cc811051a))) (q (q (w 0x1e4128406580ca 0xc9c12c40798a66 0x112c2248529092e 0x1e60a580788113) (w 0x2e62ea81a10be9 0x1aea07ccabd123d 0xab4259406580ca 0x1b6c30f84d90a62)) (q (w 0x2fc1d983c3002e 0x46604f809d0742 0x46413680170c3d 0x2a8a00bca810d46) (w 0xe8400b80851302 0xe842018401076a 0x96c3eb401780ca 0x9b404e858102ea)))) (q (q (q (w 0x46654086a30fae 0xed20bac0a70d45 0x1941d080170232 0xab44a186c0802f) (w 0x2a0404e86a30fae 0x19400b83a1076a 0x196411f8754802f 0x14c4156825104aa)) (q (w 0x67c15387548233 0x16040d0c11f0ee2 0x1d5417541b784e6 0x67c15782a7057e) (w 0x6dc03d419f8b02 0x5e35d8065002e 0x24b2032c8eb1055 0x9540e9c799058e))) (q (q (w 0x151442b80650a3e 0x251c41541db8a62 0x147c0a2835d0976 0x954128874d0ad2) (w 0x77e2988545126a 0x56a0f2c50f0ea5 0x289c3d9415b8742 0x79e04f822701c6)) (q (w 0x22920ffc15b0d4e 0x19dc16b87b30186 0x249c2fc42018576 0xe6c24a83308407) (w 0x106c08a868f00de 0x83e1d982ef0e3a 0x103c50981ff0671 0x7420084030686))))) (q (q (q (q (w 0x28411a807483ff 0x4dc3538297010a 0x40ff871d0d6a 0xecc39184010806) (w 0x190c10140758742 0x4dc0f386b4826f 0x103c50986390402 0x7420084030686)) (q (w 0x1c8c10783a10766 0xeec1ec8a810742 0xb24204858f0812 0x1414521844883cf) (w 0x4da0ffc55b092e 0x83e36a82038402 0xf0c04980c30705 0x1c424a832b05fe))) (q (q (w 0x7417783a1041e 0x284c31c824501aa 0x41bd8343081e 0xecc39184010806) (w 0xb24204858f0742 0x1254444421583ce 0x128c2af421780d6 0x16b428685430443)) (q (w 0xb340b384570bf2 0x19dc4ec82bb0572 0x17ac0558005047a 0x100c50986390b72) (w 0x1a6a12dc01d0802 0x85e17782f1042e 0x2d41e182ff04b6 0x45435b816113be)))) (q (q (q (w 0x91410a841b021a 0xecc177809d0002 0x10242c787230742 0x5c0f380d50592) (w 0x177c21d813e842b 0x1414509824906f2 0xa5c2af855b0696 0x1b8212ec6d50d92)) (q (w 0x740ad8201026e 0x4de39183a10766 0x103c50983390c72 0xecc20084030686) (w 0x96c1e142018742 0x97e0ad825b93d6 0x7420084030672 0x98606a83a10766))) (q (q (w 0x2542131c2970abd 0xa1e535855f059a 0xd2c00e86e113d6 0x1b1a151c3a10766) (w 0x9841a582a304c6 0x80420d83a10766 0x79c3918001042a 0x96c1074215802e)) (q (w 0x10042018a130c72 0x27ac4a8420f803a 0x29ac20d855f059a 0x1b5410783430696) (w 0x741228271041f 0xb6e06a83a10766 0xce431c825f026d 0x35420084031426)))))))) (q (q (q (q (q (q (q (w 0xecc391801d05b6 0x4de00080170742 0x13340bf87e70f7d 0xe6c117808d0a6a) (w 0x1a84248806d00e2 0x45415182630e06 0xd0c1a5841b021a 0xb6c12e813705e2)) (q (w 0xeec2c781e7042a 0xbbc20482c90002 0x1c8c1d083b3003a 0x1f6410741e7802e) (w 0xe841d9801d0002 0xf0a107c0170e46 0x297c07185a1006a 0x8561d08113013e))) (q (q (w 0x85435a825b0405 0x100c50983390c72 0xe841d9801d0802 0x1ad403c86ae84bf) (w 0xbbc17883430e3a 0xecc04e800104be 0x83c00b87230742 0x80c3634079848a)) (q (w 0x1c8c1d083b3003a 0x4509863904b6 0xecc00e84010806 0x91400b87230742) (w 0xa1a12dc07901aa 0xa1e1d083b30696 0x1c0c0a5849302b9 0x277c05a828702bb)))) (q (q (q (w 0xbc41a1841b021a 0xbbc391809d04b6 0x83c1d080170766 0x92203cc079048a) (w 0xae432e420f8a0a 0x1c7c13486db0576 0x1a844a480b50786 0x284042823504c6)) (q (w 0x454130834b0546 0x100c03a82010836 0x7403c825d013a 0x5c1d083b30e46) (w 0x27ac14340798002 0xd0c38e841b0d6a 0x412282db04be 0x1c8c1d083b3003a))) (q (q (w 0x4dc03a4201802e 0x69209bc0170402 0x6960ad868105a2 0xe6c27e84cd0119) (w 0x124c0d28709045e 0x98c350870300d6 0x106c08681150546 0x4dc17883430696)) (q (w 0xeec100825d00ea 0xbbc20084030002 0x1c8c1d083b3003a 0x1d603c81e7002e) (w 0x1c7410a83430671 0x1c8c1d083b3003a 0x2361b284e680f3 0x9141d9801d0b69))))) (q (q (q (q (w 0x4de39183a100ea 0x289c39b8aab1449 0xe841e189f30c86 0xec4208a2483cf) (w 0x79c07182cd04d6 0xf0c351809f03cf 0x5c2ad89f313d6 0xe841d9801d048a)) (q (w 0x4dc1f183370e46 0xb6451785f8826f 0x1c2434682110576 0xcac28684950476) (w 0x16941c4842900aa 0x16442ce88fb144a 0xbbc0718049144e 0x1562c982ff017e))) (q (q (w 0x13aa100caab0be9 0x8ec10082090936 0x191c28687b3070a 0x1c2454b842914d2) (w 0xcac38784950e0e 0x2fc177838900de 0x43c350859305fe 0x7437e809f00aa)) (q (w 0xe8400083b30e46 0x4de09b86c6845f 0x1b3409083d701e1 0x914046425b8002) (w 0x1c8c1d083b3003a 0x166c15d826a84bb 0x2ac4ee85b70076 0x115c2fd863e84bf)))) (q (q (q (w 0x276428682bb0862 0x97c130c0950cee 0x29744f989eb0786 0x974151c9cf07c6) (w 0x91403a80170c86 0x1c8c1d083b3003a 0x4843f6425d81aa 0x97436a86fd05b7)) (q (w 0x27403a8001026e 0x195c10141378e46 0x27ac20282870ca6 0xecc19a8333003a) (w 0x9140ae82038742 0xecc17882ef013a 0x80c36a415d8742 0x409b824502ba))) (q (q (w 0x4de3918075002e 0xe841d9801d0119 0x79c12f408d8e46 0x27cc4f583c304c2) (w 0x273c1f18a5d0b62 0x741228075011a 0x190c39183a10766 0x27cc0f3415d802e)) (q (w 0x79e4e783e30b62 0x97606a808d0545 0x1d400b820302b9 0xcaa0aec723048a) (w 0x986249838900de 0x1a82143c48712b5 0x8bc087870304c2 0x273c1ed83e300aa)))))) (q (q (q (q (q (w 0xecc00e82ef002e 0x1c8c04f80750dfa 0x1ad42c9836505fe 0x4dc00086d504e2) (w 0x273202ac3a102ba 0x112c2168707060a 0x1c0c0a585330926 0x164c02a833505e2)) (q (w 0x1b5413886b5013e 0xbbc00e813702ba 0x41d087230766 0x10ec506405580ea) (w 0x98c14b83790492 0xed40508085046a 0x79a09bc3a10766 0x23404f8593017e))) (q (q (w 0xed41d9801d0d4e 0x4dc12e80170742 0xecc00e80750002 0x15432183a1076a) (w 0x98c1014055802e 0xed403a80550696 0x1561d080170766 0x59a03ac3d71355)) (q (w 0x99c13482bb08ae 0xa542fc408d877a 0x154363415d851e 0x1ab405386d880ab) (w 0x80e107855a83cf 0x100403c422f8876 0xe1427540798806 0x28bc24d8209040e)))) (q (q (q (w 0x14343d9823b0402 0x2a5c2148a690c8e 0x15d212ec0bf0742 0x289429a803b0fbe) (w 0x81c34842618d86 0xc6c100806f145e 0x1ecc362823b092a 0x10a4534825d0a1a)) (q (w 0xf8c35f857f04c2 0x2fc17f8365139e 0x1541dd85450b26 0xed404f89011502) (w 0xe841d982f105de 0x80600b86a300f2 0x112212ec10f0d21 0x270a151c4910956))) (q (q (w 0x138c22584bf0a36 0x1b0436284930296 0x273c1a1834b0d7e 0xe841d982ef0a62) (w 0x2a5c13042e780aa 0xe842c98a9b04c3 0xcd435f857f017e 0x15f433c42eb8a8a)) (q (w 0x1e402a82eb05ce 0xbbc1da809f003a 0x1e61d080170766 0x1a8c03c83650b25) (w 0x1e654083a10402 0xf0c04682b91581 0x27ac00280950cee 0x153c00080958156))))) (q (q (q (q (w 0x1c8c00e824500aa 0x16e420084030c72 0xecc1788a130bd6 0x1e406a83a1002e) (w 0x76e2be81da8403 0x13ac3628161042d 0xd2c20d8115059e 0x27433b879d0686)) (q (w 0xf0c17f827105de 0xecc00e824513d6 0x6ea0b0c3a10e46 0x97c20d828d059e) (w 0xd2c1a6814104aa 0x8cc11d826b0686 0x136401d879d0bc2 0x58405583830b76))) (q (q (w 0x91400089eb0786 0x7404e80d50a62 0x9c439183a10766 0x100c200820100f6) (w 0x50603c8055002e 0xf5c0908907067d 0xf5c04b83f907f6 0x15400086cd0afe)) (q (w 0x1afa04bc14100f2 0x2740b0c27105b6 0x1e421780970282 0x110204bc3a1076a) (w 0xb1c41942018852 0x24d412b87990a3e 0x113210bc14b0a62 0x24d410b88110ac2)))) (q (q (q (w 0x85e13885310296 0x9c410b82db0ded 0xecc177809d00f6 0xe840a08097076a) (w 0x70a03cc07900aa 0x5641da40978afa 0x279a0a0c3a100f2 0x69a0e1c535058e)) (q (w 0x19212fc2c7058a 0x124403684450a36 0x56c04a40658956 0x18e419c85b90bd6) (w 0x100420183a11426 0x153c00082f100db 0xed41d9801d00aa 0x5c0a080d50742))) (q (q (w 0x25c36242e78d82 0x1b41a1841b034a 0x1004173842f0d72 0x1542a780010806) (w 0xed41d9801d05de 0x3541d0801700f2 0xd3c2fa406d8282 0x7f4104843102ce)) (q (w 0xdac54384e30e62 0x13920d2c36506c2 0xaec0fe87a303b2 0x92414782950bea) (w 0xf8c2868431086a 0x69611a81a5139e 0x108421383f9067d 0x15fc1eb8121120e))))))) (q (q (q (q (q (q (w 0x6942d942e78db2 0x1afc55e85ed0afe 0x196c2ce87b30d82 0xb9c0ad80850142) (w 0xecc00e80550002 0xe8400b8079076a 0x1ae200bc06d0282 0x48435f405580f2)) (q (w 0x8dc03286fa80f3 0x3e2032c52f0a8a 0x56c04280a10cb6 0x1b400b842f00aa) (w 0xe841da83b3003a 0x15608e8690802f 0x1b6086841b0702 0x2940718a271105))) (q (q (w 0x50635a80f9817e 0x85207cc0f90d51 0x1ce407c86a3014a 0xfcc1ee83e90282) (w 0x100c18583f1081a 0x1ce435d40f9802e 0x26540ed86c48283 0x151435b827100aa)) (q (w 0x320d2c1410a62 0x25406380cb001e 0x5040d286b713be 0x27407c80d50d8e) (w 0xfcc1f480010742 0x17bc1f883dd0c72 0x100c00b830b0b7e 0x3e655986a2812b)))) (q (q (q (w 0x136404682b9131d 0x95c146823305aa 0xf0c006814904a2 0x2d406380cb05e6) (w 0x69410b89df0d82 0x9c429885ef07e2 0xbbc36381410d6e 0xc2c1f983a1076e)) (q (w 0x5c1f4840d0806 0x142046c0f90002 0x63a028c57d03a6 0x15b40a281c9007e) (w 0xb5c3cc81a703e6 0x42c15b82c7058a 0x265402a869100fa 0x32c02c80510d8a))) (q (q (w 0x23405680af001a 0x14c40a086b704e2 0x25407c86c70a8a 0x10341f983e90002) (w 0xe842c9403f802e 0xd942c986a2811b 0xfd41ee83a1139e 0xa0c55d4095802e)) (q (w 0x25604a86c681f3 0xedc052809f04c1 0x18dc20283490cb6 0x23405f857f06ca) (w 0xf741d086a30d7e 0x2542a2854f002e 0x58435b4095807e 0x273c1a483b7013a))))) (q (q (q (q (w 0x5c1ee80010742 0x1caa0a0c095007e 0x2bc00680590eba 0x9c40b0c2db015a) (w 0x25ec05a86b70d7e 0xfc0a083650002 0x52c143403f812a 0x2d44bd40958a66)) (q (w 0xd9414280168283 0x1f5c07c418f811a 0xfc35c40f9817e 0xfd41ee89ce807f) (w 0x5c1f986be834b 0x86c11281a68393 0x19dc07d809883a7 0x9341db801f0f66))) (q (q (w 0xe84042823502b6 0x284c18580998b9e 0x5c1ee840307e2 0xa0c56440fb807e) (w 0x196c4c083b683b7 0xf744e784050692 0x193c04c864a842b 0x2141ee82151542)) (q (w 0x72407d80998742 0x4fa07dc03f002e 0x4ac35d41c98bb6 0x439d86ca842b) (w 0x63c351821507d2 0x247a10bc0fb002e 0xedc375801f0122 0x27413985830ebe)))) (q (q (q (w 0xf5c03a80f50842 0x2d4060840900e2 0xfa44e783650786 0xe84042840907ba) (w 0x63c351821507ea 0x85c07d8017007e 0x63e0c786a28123 0x1f2210bc27504b5)) (q (w 0x1d410b42578866 0x2d404e818f00f2 0xb2414b83c30d12 0xfd44e7809106ca) (w 0x1024122801707ba 0x26401f83a101f6 0xfc07d8409002e 0xfe52d86a2802f))) (q (q (w 0x2461d086930769 0x259201fc017007d 0x1c8c04e8417021a 0x2661398517016a) (w 0x168421a83df0a19 0xedc00f8ae701f7 0x1b1a0c7c75f0d12 0x1ec04c83f3036e)) (q (w 0x63a04cc017007e 0x26435d418f846a 0x92c4e080fa8133 0x6ea07dc3b7049a) (w 0xa5424d81390412 0x1cc28685410bea 0x16bc1c388f50852 0x191c5128339046a)))))) (q (q (q (q (q (w 0xd0c1af87b3123e 0x454049801d1302 0x1c8c20983b30122 0xe841df8039082e) (w 0x1fc02340738a2e 0x124c3e8407f82d2 0xc2c2d082f30d82 0x11c0b686c30e16)) (q (w 0x3403f807d0f32 0x27405680af076e 0x15434889df00d6 0x14c402886c5132a) (w 0x151435b86b904e2 0x2d400080c10d8e 0xe841df803905fe 0x1cc1f983e90a2e))) (q (q (w 0x5c01f80d50132 0xb3c0b387a2808f 0x1b1a03ec4e903fa 0x264039807f87e6) (w 0x24601f80d5002e 0x5a64998a7b0fb9 0x1b0c0b4807d0d89 0x17a4385835f06ce)) (q (w 0x1ecc2ca830b0bfe 0x3040c780a91302 0x1cc1f980470122 0x145c1df82ff0072) (w 0xe8401f80d50132 0x1ea023c0170002 0x1ada039c0b502c2 0x435f807304e2)))) (q (q (q (w 0x11c01f86b90a2e 0x7c5734073802e 0x5c52d86ac80f7 0x10d4215407d808e) (w 0x7c2a983ef0a1a 0x92c1da83b7077e 0x1bf404e80918ebe 0x8d408f819f12ca)) (q (w 0xe8437282731242 0x2b9a04cc0010d9a 0x8e400f85590876 0x92c12783b70a0a) (w 0x21c11841618742 0x283402b81b30356 0x2b6c12b835f06d2 0x8d409b8249130e))) (q (q (w 0x16543d985a70ba6 0xa5c0b080930152 0xe406a80010742 0x93407d807a826f) (w 0x17e20b0c3b7076a 0x23d419c850d0a82 0x17e20c7c3010852 0x7f428682490502)) (q (w 0x29fc27484310876 0x63c512898b06ce 0x67e31a859d046a 0x4e614a81390491) (w 0x1be40b4819f0df5 0xe841788139031e 0x16744c0823505fe 0x82447441698152))))) (q (q (q (q (w 0x19427184eb08b2 0x2a541a1834b144a 0xbbc0b486f7123e 0x1bf400086cd0742) (w 0x63a032c0a9046a 0xe8409c842903a2 0x8dc4854169846a 0x17e20c7c5450df6)) (q (w 0x2a7a0cfca0d051e 0x13ac272834508aa 0xa541048249036a 0x5a437b818f033e) (w 0xfa45508a2511ea 0x41d080650766 0x2a42ce82350dfa 0x3040b089810c9e))) (q (q (w 0xefc01c8137046a 0xe8403e80990a2e 0x1960398047002e 0x2d403ec0750d6d) (w 0x27400b80010a2e 0x266032803f042a 0x5c1d082350121 0x24604c8073008e)) (q (w 0x7c0d880fb1405 0x1d7c12583b5076e 0x8d404285170182 0x41d080990122) (w 0x1a42048c073002e 0x1e403e40998252 0x145c05a8001013a 0x11c032803f002e)))) (q (q (q (w 0x7c14a8a0280cb 0x3043af824b01f6 0x1941da83b7046a 0x145c1df8039026e) (w 0x11c039803f0122 0x600b80010742 0xb5a00bc4c309d1 0x59a01fc2bb03fa)) (q (w 0x1d540cc404783aa 0x1960a589a30926 0x1ce02c80cb01d9 0x1f60b684870329) (w 0x24604e807901d9 0x462065c1b1027d 0xca207dc3e90fd2 0x166208cc38f05f2))) (q (q (w 0x134c27d4129828e 0x4de3cc85630436 0x111a0b0c5891215 0xaa0b4c4ab0922) (w 0x2892015c48d062a 0x5140d3418f8076 0x67e12a8251047e 0x6ce261816308b9)) (q (w 0x13920dbc68b0019 0x2220ddc4eb06c6 0x20aa044c3b305de 0xe3409b41d1919e) (w 0x135429a89c2826f 0x12b417b8448842b 0x65c0f48518842f 0xaa43cc81d309a2))))))))) (q (q (q (q (q (q (q (q (w 0x74a0efc27103be 0x7c42bd4231858a 0xbec224410b8216 0x20ba0f8c493029a) (w 0x146c2254237803e 0xd940c742578a1e 0xe841e1851704d2 0x284c25387a8831f)) (q (w 0x9860f0817084b7 0x1292140c1d5110d 0x44448a42839192 0xa16087878a8223) (w 0x242154c39109fd 0xc043c840918092 0x5943c942c5860a 0xb9e249895485b7))) (q (q (w 0x92c1268295027d 0xae415d879285d7 0xc6e15c863c8603 0x14bc0b0852102d1) (w 0x20bc03d824e864f 0xcde0d8860c80f7 0xcaa1afc945057d 0x230c3a642fd85fa)) (q (w 0x230c27b43638fba 0xd9e40f84cd0fba 0xda617d81510895 0xdb64a282bf1065) (w 0xd9c359847b0d5e 0x423686b10a6a 0xcfc1c584fe8707 0x11142a388d305ee)))) (q (q (q (w 0xe6e40b8910870b 0x1adc1dec47f0d89 0xf663aa8196877f 0x203c2a485210709) (w 0xd9a1c2c4ab0a5e 0x14d41b6436788da 0xfc61b3839b07c7 0x1bda1fac4d71225)) (q (w 0x682202c6fb08f6 0x135c23241a184e6 0xfc60d083f08817 0xa9c41188d30ed5) (w 0x11fc38284ab101e 0x10362a2846d11c6 0x41c183f10d85 0x1a9423f86b28707))) (q (q (w 0x103620686d087e3 0x103e368847f0e09 0xa1e17d814d050d 0xe0a213c7bf07b1) (w 0x1c421343838b02 0xe14357442784e6 0xe14367442b8d66 0x10ac0d083858da6)) (q (w 0x11c4010800108da 0x153c000847908ea 0x1d6435141a18706 0xf640f584f68857) (w 0x1d5403888230956 0xa9c35b86c50d82 0x423c842a8867 0x1d543b6442b8706))))) (q (q (q (q (w 0x1a9435986af1046 0x6842158433054e 0x11c423a847908da 0x11d401083830002) (w 0x6861c1854f0002 0x208c15782bf07e9 0xd9c1f18700854f 0x11fc23e8173081a)) (q (w 0x10321c1c00108f2 0x11b41c2836708e2 0x1f04065871086cf 0x3e607c81a08197) (w 0x11ec21783670735 0x3ee07d873886cf 0x41b3826d0742 0xd7c4d0840e86cf))) (q (q (w 0x1b3c2a284db08ea 0x3ea1afc46d070a 0xe841b3835f04da 0x3e61c180f90002) (w 0xa3415687110d71 0x1bfa07cc1a101f2 0x3e207dc70108ea 0x102a07cc6bb0b02)) (q (w 0x68629a81a70f7e 0xaa1afc2f70f3d 0x11cc454402b80ba 0xe0e08a805286cf) (w 0x1a1a1c2c4831249 0x29121abc56506ae 0x4bc12443e38982 0x102e1e887f687eb)))) (q (q (q (w 0xf7a206c5390cc9 0x123c10b43df8aa6 0x5a62978168842f 0x28721b4c53306d1) (w 0x14e446b442b88f2 0x19613680648867 0x271a213c48d084d 0x162409b444182c6)) (q (w 0x4d609a89be826f 0x23ea226c7f513a9 0x11ec0fb4455806a 0x159c4d682ec83ef) (w 0x246c118851885db 0x15f408d4231899e 0x115e424874c8237 0x132a22cc4770309))) (q (q (w 0x4cc12644a79482 0x12ee08986a28967 0x1462262c4bf1079 0x12ac24784f703c6) (w 0x1514407879909a2 0x17c07744cb8afa 0x134e3cc819e80bf 0x238c36784710da1)) (q (w 0x11d423c86d289c7 0x433184e289cf 0xecc177809689c7 0x138c1d0893107d2) (w 0x204bc001077e 0x1eac0d043bf877e 0x23fc00041d383a6 0x13ce33184e38d82)))))) (q (q (q (q (q (w 0x254a27bc7510df1 0xfa449843df87be 0x13cc2a0c3a10766 0x1526146879a8a87) (w 0xa8c096857d0e9a 0x14bc04b854305de 0x150e35c84f30956 0x38c2018a271449)) (q (w 0x44c52d80bf0b26 0x15461d0809f014a 0x142269c53109a5 0x11c448f405187d2) (w 0x106c01a85510686 0x44c05f859301c6 0xecc00e8001013e 0x1ac22a8c3a1076a))) (q (q (w 0x77a2a9c6af08e2 0x106c08a89b900d6 0x86c26884fd06f6 0x15442a9827109a6) (w 0x13dc02883b5013a 0x11b41d086630afa 0x150c04b80f90002 0xa8c177854080a3)) (q (w 0x25c02885430296 0x203c09b833e80a3 0x5a41fc83fb0a42 0x1624279814b064e) (w 0x14604b854300a2 0x1b12035c77701f5 0x14407cc6c108f6 0x11d436e40fb8002)))) (q (q (q (w 0xebc19f41378dbe 0xc3c173800d0486 0x14d40d0828706be 0x10b4094852f0a8a) (w 0x423680fb012e 0x3ee23a86c4812f 0x1b0a028c0510d89 0x4028812988ea)) (q (w 0x78c0d34051812e 0x59c2f885e8812f 0x75451381b104fa 0x285413489c90d12) (w 0x5a605f82350ebe 0xa5412781ab05b1 0x77e1d383c08343 0xcfa0f1c3a91451))) (q (q (w 0x2192121c35306e6 0x9cc03940c38186 0xa1e11a878680e7 0x9a2151c2a706c5) (w 0x26a2153c23502be 0x1472157c2af057e 0x24f2173c545058e 0xe2c19743278586)) (q (w 0xb54104831a86a7 0x78c548436385b2 0xe2e242844483c7 0x29ca1d3c1f305b1) (w 0x125411843a98182 0xebe31985ec8463 0x134e35884750d65 0x13ce37484710dcd))))) (q (q (q (q (w 0x1ba207dc0fb0d85 0x1b9a28ec6eb08ea 0xa2a2a0c6eb08f6 0xf12145c57f05ce) (w 0x14541e242e787a2 0x1546013800c8a87 0x24122a9c15714b1 0xd2c252455d892e)) (q (w 0x118c022816e8ac3 0x15fc473456388ca 0x15de3c586f48acf 0x25b412b81510019) (w 0x255c1e3831d0642 0x1b8c2bb869682a3 0x1441cb835702a2 0xa3420e8125021a))) (q (q (w 0x3fc159810301fa 0x15940e38421024e 0x3fe2a383f90ad2 0x151c07f828b07cd) (w 0xf2435e40ff87f2 0x143c28a83e70206 0x10842a3805101fe 0x8e403d40ff87f2)) (q (w 0xc341e2407b8a16 0x149c235410387a2 0xf120a8c539078a 0x14dc4e142398a4e) (w 0xace28785428517 0xf12173c53705cd 0x25f2190c3d10a72 0x17d21abc4d5062e)))) (q (q (q (w 0x2a4a210c9270c86 0xc445645438a6e 0x151e48080df01ca 0x11656b804502fd) (w 0x1fd21fac29b07e9 0xee41da8031002a 0x117a2b4c0df01ca 0x26d40718033006a)) (q (w 0x147c29583c48aef 0x162e00086e28a3f 0x164e2fd86730951 0x4b4282855d0891) (w 0x157614b824f0496 0x1d1c1ea894f0aa1 0x17c22a8c3110a72 0xc1c3fa862d069e))) (q (q (w 0xd9c0d78184860f 0x8ec2f8434f8262 0x1324302867504d2 0xb4a183c001060e) (w 0x15f44074367852e 0x2a400345958a8a 0x9d2003c2350142 0x29f22ccc0f114f2)) (q (w 0xe941da45a78142 0x4241bb81068b53 0x1f341da4107878e 0x59e01981668213) (w 0x23721bbc8f908b9 0xfcc3e343ed87da 0xc8618883208b5b 0x28fa2d7c39914ad))))))) (q (q (q (q (q (q (w 0x2942ce45b387a6 0x11fc00045b5813e 0x16f623680008b77 0x152c2a681d312f9) (w 0x24dc266848b0a42 0xb0415a41d38b06 0x3fa15ac2890346 0x113c0cf40ff8afe)) (q (w 0x83422c419f84aa 0xd9e1068366889f 0x201a07ec0fd07cd 0xdd41e343e78a0a) (w 0x6e40d782d886eb 0x1536149855288b3 0xe1a2e2c23512c5 0x171e20d841706c2))) (q (q (w 0x7c4198838f0f2d 0x160c45e41f185f6 0xfcc041841a871f 0xaa625a82a88b93) (w 0x322e6c1050849 0x154a068c0d301a2 0xe4448745cf8476 0x174e25685f68ba3)) (q (w 0x142c1d2855304d1 0x17662c289368baf 0xdcc1b8871b0e25 0x177630288f686e3) (w 0xdb62c0853706d9 0x133c2f0c5371131 0x17a605288508bcb 0x28ea2f5c537114d)))) (q (q (q (w 0x6c422145ed945e 0x17c62a581ee8887 0x25921b7c58506dd 0x1cba2ffc273023e) (w 0x6fc04b4601819a 0x4c3af40978512 0x9620dfc7e30146 0x14cc0a78447038e)) (q (w 0xa262998922838f 0x1d8a301c3910661 0xb542af81cf068e 0x1816493864305b2) (w 0xebe18483af008d 0xb8e08f826f05c5 0x11e133804704d1 0x103a2f4c5e90771))) (q (q (w 0x1614193440f89ce 0xd7e297835e864f 0x16ba039c11f00e5 0x123c2e84125824a) (w 0xa8e2c082a28b5f 0xd3a1d7c03b075d 0xf542cc434f88e6 0x7c603481f088e7)) (q (w 0x1c0a2bbc4710aed 0x20522ccc70708e2 0x1efc0f584d30b1a 0x268c3aa82ab0f96) (w 0x16361cb838e83d7 0x3dc05981f101f1 0x14403882730136 0x4ac1eb800108da))))) (q (q (q (q (w 0x1b5423f870881ef 0x11b400588e483e3 0x4207839b085a 0x3de07b83be84e7) (w 0x34056814101e1 0x103c1eb82ff062a 0x200c3bd45d18002 0x10b42e88273001a)) (q (w 0x4236839b081e 0xac006427387ae 0x1fb4032809b00d6 0x9bc507827300e2) (w 0x41eb812b01ee 0x119a04dc0b10057 0x26c0cf81e50a26 0x5b42bc83d9054a))) (q (q (w 0x174032806b062a 0x9b4000846d001a 0x40db80f88137 0x2c604d800b04da) (w 0x1c1a07bc0f90001 0x27240f5412b88ea 0x94c3aa80490322 0x14cc0a589a300ca)) (q (w 0x904058809d01ee 0xac000846d0136 0x19407b409b84da 0x25ea04dc09b00d2) (w 0xed41a480e108aa 0x1ad2058c77d0742 0x1e7207bc05103b6 0x2c428b800306ca)))) (q (q (q (w 0x76c351419f92f6 0x29c37041b78056 0x5640db41eb8d6a 0x5a204dc09b0056) (w 0x8d4134875f02f2 0x6de05f8001014e 0xd94226802f11c9 0x25ec52d8a6b05fe)) (q (w 0x2fc207842d08da 0x10bc282809f014a 0x402881f10736 0x26c000802b07e2) (w 0x2fc052809f031e 0x26c01583f109ce 0xfbc0cf402f8002 0xbc1db83b50692))) (q (q (w 0xfc421780bf0742 0xe6c02881f10056 0x1572015c0010136 0x11b4053802f94ca) (w 0xd2c48f409b8002 0x4236802e83e3 0xec40ff8262805f 0x1c220ffc29705de)) (q (w 0x3ec000412b8256 0xda403e800c84e7 0x1ae4138814b12ee 0x4216807108da) (w 0x63a03ec273077e 0x2a403a80b5046a 0x1aec017809d0142 0x144015807d0d8e)))))) (q (q (q (q (q (w 0x3e41398451077e 0x63a03ac1210002 0x27c03ec1c70466 0x12f405f809d014a) (w 0x25422382f701ee 0x1ad423685330296 0x4ac216870908ea 0x3e600080510eea)) (q (w 0x14407c81eb01ed 0xbc0db86a881ef 0x1d407b815908a2 0xbe0158245077e) (w 0xbc28e809b09a5 0xefc03a80f70002 0x2f40cf402f8056 0x1df41a4843900f6))) (q (q (w 0x1f142d8824f0496 0x15043bf8297014e 0x1d407b8001005e 0x286a017c02b077e) (w 0xd241f780e1006a 0x3dc1d0877d076a 0x145c1b2806b08a2 0x1d43bf80bf12f6)) (q (w 0x273a03dc001077e 0x1c3c17783b307de 0x128434f806f0732 0xeca04dc40908f6) (w 0x1c3c17780bd834a 0x26c34d806f0732 0x289401a80e3021e 0xd9403d80a5013e)))) (q (q (q (w 0x2fc4bd851705fe 0x15043bf806b08a2 0x3dc1d080010812 0x1ee01583bf00ea) (w 0xd941d084090179 0x156a04dc97b0a2e 0x141413580e3059a 0x28940c7803b006a)) (q (w 0x76c052809f0762 0x114428b83650136 0x1f425e409b92f6 0xbdc04e80a5013e) (w 0x52c04a81db088e 0x10b404d86d70a66 0x3dc000846d08a2 0x1ec01783bf00ea))) (q (q (w 0x692015c0510056 0xe8404e808906ca 0x145c4bd800108da 0x67a03ec14b0a66) (w 0x1df41da83e10692 0x145c015813700fa 0x3dc1d080010812 0x10bc01783bf00ea)) (q (w 0x1a8a015c0bf00f6 0x74c015c02b00ea 0x1d617b85d2805f 0x16c451e88f31129) (w 0x1ee1d0833507de 0x4236830f067d 0x7842b1407d885a 0x1334044c4f908ca))))) (q (q (q (q (w 0x1f425680750a1e 0xac1cb800108da 0x24da017c02f085a 0xbc03ac5830a96) (w 0x14143dd402f8056 0x273405280b080fb 0x4229830513b2 0x1b0c05f897b14b6)) (q (w 0xf6c017842f0812 0x1a8c03c85ca812b 0xac04a85830812 0x25602886c680f3) (w 0x23435385c50d51 0x8b40c6832b05fe 0x4b417b800108da 0xaa046c2170296))) (q (q (w 0x246c19f409b8b06 0x423685af00f2 0xcfa058c09b0056 0xe5c058808d0462) (w 0x26c04a80790056 0x9a403e82c480f3 0x76c22980a5013e 0xe84000807b12f6)) (q (w 0x10bc01786d1017e 0x1a9404a802b09b6 0xa64103407980f2 0x23623c86c280fb) (w 0xbe017800100f2 0xac1cb85830f09 0xbe271802f07ae 0x28f403d84371129)))) (q (q (q (w 0xe3a03cc00107de 0x784232407b903e 0x26e29a85210f5a 0x13342c1838f126e) (w 0xac1cb800108da 0x160c27a40b1805e 0xe5c01780b1099a 0xae000846d0056)) (q (w 0xbe29e83dd0ab5 0x10fa058c0510de1 0xac37140bd8356 0x38641d8184817f) (w 0x112a07bc0af1361 0x3207cc48505f6 0x5660648137819e 0x1d120c6c27f1189))) (q (q (w 0x67e29c842d090a 0x118c0a5831d0111 0x17dc1c2842d0a72 0x63a044c5330906) (w 0x144379418f88a6 0x6de0898382834b 0x71e0ea81dd08c1 0x74e23c815f0e29)) (q (w 0x52c4d187550321 0xf5447041e184da 0xeba10bc0cd040f 0x276433b897b08a6) (w 0x15d2060c0010182 0x14544c942318a96 0x33c1ea89708467 0x9cc4f2800c84e7)))))))) (q (q (q (q (q (q (w 0xf4c064897484e7 0xb16089887484ff 0xbee24c83ed106d 0x28f2182c5110ae1) (w 0xc563398339094a 0x106a18ec5450b1d 0x235422f432b8c0a 0x142c1cf850704d2)) (q (w 0xd2615d859a8673 0x22541f0801d05e9 0x10842fd8623106e 0xf9420b841b11be) (w 0x545474383807e 0x8e611c893a870b 0x38219ec33d0be1 0x9bc40240e182ae))) (q (q (w 0x146404b84fa875f 0xfec19f84cf071a 0x584255880f07f2 0xebc35c40978a8a) (w 0xe363e586b882c3 0x1ea1d7c7dd0de5 0x1ae203dc3970912 0xfec19f43bf9346)) (q (w 0xab435c43d787f2 0x10b4241828887b3 0xc441e882388513 0x8f42e742398a72) (w 0xfc6053899c87bb 0xcda207c1bf044d 0x9a4133818d03aa 0xcde1a588f0831b)))) (q (q (q (w 0xde4101855f0876 0x1f9428180a90766 0x80e11a83f30b86 0xee400f843b11e1) (w 0xb6a21cc75f0f8e 0x8d438f826903aa 0xb6e29b896c83ab 0x27a20f6c1ed04e5)) (q (w 0x10540a485ff00e6 0xf5408f81ec84e7 0x231c2a3443f84de 0x1ce4416825088a7) (w 0x192156c2ad10fa 0x144384406580e2 0x117e11482a888ab 0x1ed2233c02b0d79))) (q (q (w 0xbbc4b444ab814e 0xac37944e3892e 0xe1c4e284a489cf 0x23641e74347868e) (w 0x129602886ee870f 0x1ae228ec28f0add 0x151e52380198032 0x1b1a2aec0830ec5)) (q (w 0x77a2b1c051133a 0x90c19741df8802 0x1a121c32d08d2 0x8d41338265006e) (w 0x99c1ee826a800f 0x4de09b8318806f 0xc6214dc29b0a99 0xa6a09bc1370192))))) (q (q (q (q (w 0x21fa14dc0a10152 0x5ee1f9849902f6 0x90a013c389004d 0x1b8a121c03d0086) (w 0x13543c7431980a2 0xdc24f8ae0865b 0x247c2f443dd84ce 0x11a64c2833e8803)) (q (w 0xa2c1b885cd06e9 0xdcc3ff428b8ace 0xcf40f785710676 0x92c1d8855e83df) (w 0xd141f1433b8f92 0xcea1a2c4e509d6 0x25aa19dc49907ce 0x57c22743718742))) (q (q (w 0xd2615c834886e7 0x94a19ec5370679 0x104a1bac14f0556 0x1fd21f3c37d0806) (w 0x10dc0c3444f8bba 0x10de1d08a6b0aae 0x10dc282818f04d1 0x158c060897b003a)) (q (w 0x3061f9800106e2 0x28fa014c0290d71 0x12244af418f861a 0x10de21d83b8861b) (w 0x16322a6c0a70ad1 0x25642b9456f8912 0x47402f457989a2 0x47612086b880bf)))) (q (q (q (w 0x83a120c26f0d71 0x116416c89050356 0x51435c420f852a 0x94e12986b8828b) (w 0x1ae212ac2550d71 0xaac35c426f854a 0x96612c86b8854b 0x2ca128c2510d71)) (q (w 0x2b435c40b3848a 0x2be05786b8815b 0x1ae2155c5310d71 0x9b435c44598a66) (w 0x9c613886b884db 0x1ae20a4c1490d71 0x52c35c423f847e 0x53e0a786b88297))) (q (q (w 0x9da13cc24504f1 0x91413a4277848a 0x14c639e86b884eb 0x1ae2299c7d30d71) (w 0x233435c458d8f32 0x172e39c86b88b5f 0x1ae22e6c8a10d71 0x7dc35c42b18562)) (q (w 0x79e12281e683ef 0x1ae20f2c1e50d71 0xda435c411b8236 0x132e26586b886d3) (w 0x11ca20ac4150d71 0xb8c35c4473848a 0x7ae12281ea85c7 0x1ae2044c0890d71)))))) (q (q (q (q (q (w 0x78435c40f781ee 0x8ce11986b883c3 0x1ae2122c2730d71 0x10fc35c41ed83da) (w 0x19603286b884e7 0x1ae2144c2890d71 0x5ec35c42ad855a 0xdd61ba86b882f7)) (q (w 0x10fe17987831381 0x209a07cc42d01f1 0x8dc12745cf870a 0x28c25942378152) (w 0x15ec18e85188147 0xf44145424f8a6a 0xcf2145c5430afe 0x109449583890816))) (q (q (w 0x544406857a863b 0xf1c18784d5091a 0x14e41e285270a46 0x28e433541518622) (w 0x23621e2c499093e 0x20fa1fcc3f907f6 0x2f21fdc2650a12 0x152c2b840bd835e)) (q (w 0x213c21c41af8a6e 0xd4c19f44398f8e 0x17742e0435391b2 0x127e28583a504d2) (w 0x11121fdc15f07f5 0x111617b84ad091e 0x28f2256c6110ce5 0xb9219ac33511e2)))) (q (q (q (w 0x72210fc585043e 0x1c3cd81c98692 0x7fc4c144b38152 0x7fe1f987b7052e) (w 0x1e8a24fc507093d 0x13a40ecc1d903ba 0x9520eec47f03f2 0xb0c1b744e9823a)) (q (w 0x5e0fc801686df 0x15c62c282bf0ecd 0x1746257814f0891 0x112228dc51b10cd) (w 0x160c49e45d391fa 0x10761c4841c8bd3 0x82412481b509c9 0xd8418a4209852a))) (q (q (w 0x29c56684aa8493 0x181605380068be3 0x1edc11a83790965 0xd0c2b44607852e) (w 0x1ef412c43438772 0xe8453581868c13 0x8bc4c14187812a 0x8be1f9829704c6)) (q (w 0x80a1bbc4c906ed 0x2a421f44c9852e 0x110e0dc8442887f 0x302306c5550771) (w 0x158c4f585170806 0x3fc20e40c1812a 0xcb207fc3d10afe 0x122411c432d8a72))))) (q (q (q (q (w 0x169c01d845a8473 0x1f942fa850114de 0xee14b86430ab6 0x121c1df87bf03c1) (w 0x2dc05d859083c3 0x28840198046877f 0x176c2f383bf0fc2 0x11f405840338196)) (q (w 0x25e2c48096808f 0x32e15582b10559 0x21f2156c1990d6d 0xaac1ec85cb06ba) (w 0x52e0a586b68563 0x1802139c2730d79 0x90449f441d87aa 0x2b427445178b0a))) (q (q (w 0xf2e3b483ca89d3 0x19e057806701e5 0x25200dc01b0305 0x149412a437186e2) (w 0x5142b845398a22 0x423e86c50d6e 0x58608f81608ae3 0x15c613982410ae1)) (q (w 0x15c62b881610e01 0x136c00082450735 0x116420a82730ae2 0xb9212ac24104aa) (w 0xe6e15f81a71026 0x16141cd814f0ae1 0x90429c81e509b6 0x53e12a823f082a)))) (q (w 0x90429c81e514c1 0x48c0de891683cb 0x90412282c305c6 0x53c12a823f082a) (w 0x1ac000412383ca 0xa941398065084e 0x14f84de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,852055),(3,387343656371290133),(11,4169432591649823121449),(12,8412152194057900466201),(13,1771072099552969424901),(16,141295566585920),(19,8560302679978654875781),(20,9002857885867223064628),(21,1843287),(22,108312969494662),(23,68725852823612),(25,30831297987706056591220740),(27,279247368904425476),(29,2535573578700973340280330331209772),(31,62126769430560),(32,104464813129863),(34,132506655170695),(35,1139536064412459049),(40,2072663),(42,10805780496),(45,8818579578717122928664),(47,7969682573058819367045),(49,972890232742617221),(50,1031430428882575412),(51,7969822186296669413428),(53,131956832239721),(54,725163660230271068),(57,869287647083921543),(58,132506655138011),(60,68726993674327),(61,132506655137985),(62,562985690569318417),(63,16912228445),(64,62266690256615718287179910),(65,8389271629),(66,47834259169287),(68,72846562344937014544752692),(69,123709488111800),(70,15435898921),(72,6789090952337917386761),(74,1015895),(75,139104396026081),(76,123705863905296),(77,9261337509272361509036),(81,238718270792998917),(86,84122639949876),(87,84122639835188),(88,139103523487844),(89,81923415244853),(92,980482665629869768148489871384),(94,468429893160804397),(95,123709420994624),(96,3579073722098362155012),(97,47832111587335),(101,76473634915636390661357620),(104,14429642884),(112,468401852191678500),(123,65289115463598735545638964),(124,1099005318040682629),(125,16108011625),(126,1126020867820241043),(127,139103322210519),(128,119859586490514),(129,1108009217821393103),(131,65289927079802283383455878),(132,68725651243028),(133,75566940604988955676639382),(136,508960090381033489),(140,8302007723402040770693),(141,139104396042292),(142,12013690932),(145,869298092444385332),(146,123709823836305),(148,15435964521),(149,1135039062928752745),(154,56631627259945),(155,1040450275608043652),(156,454899300049502253),(160,10134151238),(162,95119098552372),(164,92919806599220),(165,125905154768936),(167,8855306454023858757684),(168,127008090284239),(172,118207768879236),(173,224855966785557),(174,1819489987679658030),(176,132504104411188),(179,10847144907794660253705),(180,3763527633344072458260),(186,10200981525),(187,33853944789827131569438764),(189,455606669324540664809006047284),(191,132506655170726),(195,4501455964531443032142),(198,4575080794194580906006),(199,118761685901465),(207,127008962699430),(208,292763115857379348),(210,139103657705574),(215,140753462059223),(217,508963939410526255),(219,79792683055667943508590596),(221,508966138500735024),(223,29139205824517),(225,16779108527),(227,468430990793498671),(228,30225543850846280074174468),(232,140753999110316),(233,56629546786838),(234,31131979916104222539661316),(235,3355828239),(236,7449518127),(237,5838675988),(238,508950741915131945),(239,53332421566486),(240,8523427192482896879668),(241,1842023930479697924),(243,1008889885857587221),(245,1134990677303009301),(246,7969961814928219381812),(247,633901471665230476706299257048),(248,4021840605965778468868),(251,55616048501530842670792756),(255,8560320643241886621749),(256,468430992873914404),(257,563011532582518837),(259,127008022667414),(260,34156213156219589218418733),(263,562985691106353184),(266,139103724904655),(267,15503909017),(270,9445818463007429894320),(271,8892199942722308997295),(272,563005484933021741),(275,218254736023556),(279,563005485268607029),(280,140753998930110),(281,950360687451996212),(283,4026966021),(284,1085498367583985879),(287,12550823988),(288,106115288473652),(289,70126220915314025257164935),(292,1010196855121254346185310306348),(295,8855509139100525920446),(296,846777896022474804),(297,9002857885867223318580),(299,1112516666678870180),(300,9002857882567748780084),(301,980547042331892460781822377990),(302,79169199546393),(303,1564844),(304,126455716831366),(305,563009333223759925),(310,106115288604724),(311,106115557187636),(312,101716168220724),(313,106113140441140),(314,105565532782645),(315,105565532651573),(316,101716101103669),(319,123709487784083),(320,288265014861987879),(321,33853944789819433645621292),(322,508942496047505425),(323,55529364168745),(324,1085494519158644788),(325,1139542662556950743),(333,4611960767144467423253),(337,1139544862318452929),(338,106115557072948),(339,56628405936150),(340,9445818460806594298029),(341,16980549684),(342,8560118009300698333224),(343,1139545961829769405),(344,139101979811892),(345,134704671678662),(346,138551284441263),(351,12953575596),(354,563003285104500761),(365,120411020517526),(371,123709488251078),(373,722987208486467894123423760388),(374,348491185633614272747026863485177120096416),(381,15053106176229601189969),(382,70126110189806989656260740),(384,2398360480549229871108),(386,140753999143150),(387,1248992833770681068656684989039065518198538244),(389,224306882388046),(390,1085498367583903910),(391,127558852821199),(394,123315045791168742289932332),(396,139102583783488),(397,222105711403052),(398,1153045214162247840),(400,127008694264018),(401,68726054076475),(403,16174932161),(405,309514329667076999896604573728),(406,1153060608331669711),(410,37783064384039667796115460),(411,4132561619850535206916),(412,9076766415366501589030),(413,4612194982366663901237),(414,1153053461439013079),(417,3394565744015475679252),(418,2292179711696996158189207577559084),(419,33853944789822183766851600),(420,213859374194732),(423,463926289976598566),(424,1436703261813415940),(425,72846340902935089460641928),(427,1044962122311327951),(431,1139538264443338957),(433,1819516376227217440),(435,4612194960923569856553),(436,1044961022799028276),(438,139103590604993),(439,16175128769),(440,6510272580),(441,508963387104108580),(442,73752924474574033730773044),(443,7424169085695885779005520139108398),(444,563000534513369133),(449,309519165665534896486629195808),(450,468412297619251205),(451,9076779987195460681878),(452,15101280465),(453,9003074084491283415236),(454,106115557081140),(455,8892375605650248040624),(467,97311141625888),(468,218258896773124),(471,9335137986467725099094),(478,16106987561),(479,213856689512452),(482,309519165997400627436425879556),(483,118761685827734),(485,74356907868128915443826820),(486,14497276039),(491,139103322218702),(492,139101174472756),(494,37783101241483073398423556),(495,15052984568043270545461),(496,6376087572),(497,34156250045217882449068076),(498,62128917159968),(499,508960090381541455),(502,68726725288027),(504,563003285574164505),(506,562979093835259945),(507,495453140528185385),(508,1139534415615680711),(509,468430990793490473),(512,247615816028961554266316652548),(514,1080989269927731296),(517,127008694296791),(518,130857387729111),(519,1787958191271911447),(526,968380035106021512),(528,14610384306913283522592),(533,56628070391816),(537,8560329699925943435414),(539,490947890894905364),(540,4612190472166745407508),(542,1067410293204492356),(543,6778429445),(544,57181517258799),(545,468429891147636781),(546,1099010815599329485),(548,1062977070777794724),(550,37782621563094457204654084),(551,257522661627149853982464557060),(553,3726679202632866930708),(554,131949717749847),(555,9445872513900344877244),(556,16443547700),(559,9445818460806594437293),(563,1843414),(564,972895730838110406),(567,4612194981816908029993),(569,64986847074670685694623797),(591,31435871726614742946742276),(592,8389435469),(594,139103255052384),(595,4095636594410358423596),(597,50581091942425),(598,2990397),(601,2028453905699182544543549204135957),(605,83569393803297),(610,131398552559657),(611,9445868005349290639462),(612,563011532582559797),(613,139104396025908),(617,1080990364607520792),(620,47834259144711),(625,1044961014946766885),(627,126458938441830),(628,9002857885865545457716),(633,1035953271506542656),(634,9445818464106941382829),(635,1035953273654026336),(651,1085473624411021364),(652,17181819070),(653,15973769406),(654,35738087759897),(655,118761685827763),(662,22542136057863),(664,8560158540048412770356),(665,9002839868169843277876),(672,1080989267780247616),(673,139103322169534),(675,68913383840948737563500569),(676,12684009508),(678,3394552232118491283481),(680,70126220901799928511389849),(681,2140020493476518051844),(686,37782252641724884092043308),(688,13429734148748914237484),(689,6510272532),(691,9335133491666540486862),(692,3394552232117081939988),(693,17181818943),(695,132506655137968),(699,3800484196624749502471),(700,77380476935391137280688303),(709,117660629925952),(710,139100905914420),(712,213856219611140),(713,37480722248663321169739820),(714,139104396026044),(715,468396903785209861),(716,1135033565236396137),(717,213858904293420),(718,222652312633348),(719,3318039),(720,224851335888900),(721,4612194982366664204356),(723,218256615055366),(724,6174179347),(725,3318025),(726,68726725287956),(727,139104395911220),(728,8389353532),(729,123709488152729),(730,222652782518278),(732,3252501),(733,7584014377),(734,1908823),(735,3350805),(736,3172948079714691497988),(737,68727664812092),(738,68723839246372),(739,101553901355201108105232400),(740,68725986926624),(741,139102986444852),(742,1139542110049198132),(743,2535581007852403211568362258038825),(744,8892375604548789968948),(745,70126147029229946415054908),(747,3062420749206180511748),(748,137455128600769),(750,468430992672440327),(751,3252517),(752,139104396099799),(754,139104395911375),(756,132506252337342),(757,132505581133996),(758,17282012711228561125202492453550333956),(759,3350823),(760,563009880362090521),(761,213861052039244),(762,217707194990636),(763,9003096605238333579460),(764,222105241501740),(765,224854020571180),(767,869287647083937940),(769,8892375597402568556680),(770,47283161178133),(771,309515236361423689322345070616),(772,73751411773994994248482868),(774,563009881368928276),(775,468400752277233669),(782,4612172464368527310884),(784,3219781),(785,3252549),(787,3318085),(789,1152978686124277801),(791,3252551),(792,3285319),(796,222657145061452),(799,224307217989731),(801,68725651284027),(802,3318097),(804,3837138962656239214599),(808,468400752277250055),(811,3318111),(834,138542827675701),(836,4026966036),(901,463924093772251215),(902,68726725247044),(904,4026966041),(907,29139205824534),(908,105559626096665),(909,17181819091),(914,118761685926038),(915,118761685926041),(916,1134995625105686592),(920,495453140528439366),(922,427891448395448396),(928,508967237945262128),(929,119307280056406),(939,106115288473640),(943,3557064724),(944,42041906573270440252408935167459459104),(945,3320765255823988736044),(948,118210855846020),(952,1153027619828400281),(956,1044953874564694152),(959,1080989265095893016),(966,7969822186295728988181),(970,623995533130310267332200071364),(973,4026966052),(974,3689754181594427990020),(976,76473634987712128386293907),(977,4161183782),(979,6644334612),(982,16845750444),(983,508960090515251217),(984,70125003331081981381017632),(985,218254266122244),(988,83015275585556),(989,68727664689229),(992,3557064729),(993,495453140528119846),(995,68726725246996),(998,68725651431484),(999,68725651308604),(1002,29140413874201),(1005,132506655146199),(1007,12818104342),(1008,3557081110),(1011,16510730427),(1013,563017031214735452),(1016,9445818464106941358256),(1018,373841655125557252),(1028,68725987065888),(1035,131956697014313),(1038,56631627399206),(1042,1153056760711856300),(1043,37783101318059662709923844),(1051,1837530776884428881),(1054,60480052568105),(1055,468430992672604201),(1057,1085491218207965360),(1058,508942496047636512),(1059,16980304065),(1062,37480722248671019093557292),(1065,468430992873545735),(1066,224852275568648),(1068,68725651152941),(1069,132506655056022),(1070,6510305348),(1072,1153058959735447742),(1073,140754468659390),(1076,139104731275454),(1077,1067415241476603984),(1078,563012082607079492),(1080,16980303936),(1083,137454927143102),(1084,2361457992901419450412),(1085,37782916774043436552929324),(1087,4612194982366664204324),(1090,288265014660677676),(1091,288265014862004268),(1094,9298285040065083605182),(1095,4169450606598088564777),(1100,139104731668718),(1103,139104395911358),(1105,22542136057861),(1109,68726456885325),(1110,3726656676937343221764),(1111,3837386691975785865248),(1114,56631627472937),(1116,12818202662),(1120,132506654974145),(1129,132504104681649),(1132,119861197504711),(1133,137997098778716),(1137,126459138875433),(1140,255035294982229660999998291972),(1142,3837386693622905561120),(1143,1643868844672458756),(1146,56629211316271),(1151,15435898981),(1152,55531511422981),(1153,609123927916993239555825434662),(1154,563017030878896181),(1158,1108009217821393049),(1165,1153054011328946352),(1167,3689691126247949647876),(1171,563000535318634528),(1174,140753663148207),(1175,1153054010859290839),(1179,140754267545831),(1180,53881573187643),(1184,7969862727489610236052),(1190,68723839246361),(1198,1139544861982818492),(1200,4169459613797343305769),(1203,2597141),(1206,1108005919353659542),(1207,8892375602351109079176),(1210,118761685434515),(1212,4094124070),(1216,224853684822022),(1217,68725986852924),(1218,120411020517574),(1222,563000534983090213),(1224,132506655170775),(1226,626473226744648405331644784657),(1227,17181425775),(1228,1130538760830238870),(1229,9076870059187202670742),(1234,9445602264933327044669),(1235,68726725025851),(1239,436884902009765913),(1241,60480052568102),(1243,59380540940324),(1245,55528894308372),(1248,454892702778163205),(1256,120410953269398),(1259,2550317075),(1262,1918569481602930360324),(1265,14315123789751604518916),(1268,84122774061188),(1269,391841756427231236),(1270,118211594469526),(1273,563017029805154349),(1274,10256777048638680662034),(1278,885524789128048197636),(1279,1475820599486753849348),(1280,161079661477892),(1284,495453140527923222),(1286,247606143699950350403966746630),(1288,1918569482702643314692),(1291,68725986967572),(1295,56629010014249),(1298,3763487110841554223108),(1302,10773132750418941878293),(1303,468429893160902701),(1304,140754267521239),(1305,1842007985816510510),(1307,436884902143983641),(1310,8389492827),(1311,118761685827737),(1316,37387422310425),(1317,14160723988),(1318,14942326625993236824068),(1319,8389353540),(1321,468429893160738821),(1329,563012080190865453),(1333,68727664730189),(1339,4169432579004164341805),(1345,292763115857453076),(1388,13429788191944442880044),(1392,68726725247027),(1395,3689718120907678990340),(1399,3557105669),(1401,563009333223735334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076012 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b140a785bb0d6d 0x9043b8414f84e6 0x48c137814f11a6 0x6f60af8a08829f) (w 0xb844a080f713d1 0x3de0398123029e 0x3ac00681490331 0x90407b85bd018e)) (q (w 0x1cc091814f05be 0xef2039c2730bfe 0x1cc35b814f0b0a 0x9ca039c2730002) (w 0x31e35b84770002 0x31e06381610d89 0x31e06385170d89 0x9cc075c4750001))) (q (q (w 0x78436040c7818e 0x16ec35b80590a62 0x19437f405984e6 0x16ec23d86b700b2) (w 0x2b4057800d0d8a 0x9cc23680c700e6 0x166139800102c2 0x1762032c1950d6d)) (q (w 0x28c2039c3570a42 0x2ec4ff40ad8a8a 0x31e06f80e5016e 0x1a5a07bc4bb0d7d) (w 0x44c34c41238056 0x454356414f8d1e 0x151422b410f821e 0x5861468608822b)))) (q (q (q (w 0x5844c141958f9e 0x125435b416187e6 0x78602c86a28333 0x53a0c7c3d5031d) (w 0x11641ba410f821e 0x7961e8831c829f 0x25210fc2c1043d 0xf540f6424194d6)) (q (w 0x74629b81d083db 0x25200bc477002d 0x10a42bb407980f2 0x88e11186b6848b) (w 0x1ada112c2250d6d 0x8ac35b4145828a 0x8b611686b68457 0x1ada12ac4910d6d))) (q (q (w 0x124c35b426f890e 0xb0624586b684e7 0x1ada16fc48d0d6d 0x86c35b426d84da) (w 0x86610c86b68437 0x1ada037c06f0d6d 0x18435b407180e2 0x17602e86b680c3)) (q (w 0x1ada0a4c1490d6d 0x5b435b416b82d6 0x51e0a386b682db 0x1ada0a6c14d0d6d) (w 0x9c435b406980d2 0x6460c886b684e3 0x1ada0cbc1970d6d 0x5cc0b741938326))))) (q (q (q (q (w 0x54e0b9815282df 0x9e213dc17304f5 0x5cc13a427982e6 0x9d624b8ae082e7) (w 0xb8622c814b0895 0x2922171c1e902dd 0x29c2f8843b0c1a 0xd84017832a863b)) (q (w 0xfb439a402f8836 0x23b43d984208657 0xbc20b4375848a 0x43e08780e48737) (w 0x1dc1118061011d 0x11ac0b782c080c3 0x24dc266852108c6 0xb1c26b824e80ef))) (q (q (w 0x16d42d4859c811f 0xf3c18f83c88447 0xb9613682e4863f 0xef6112821b034d) (w 0x3142ed8003027d 0xa3c14a859f0b36 0x594125824d02ba 0x8d4132860504ce)) (q (w 0x3161f982628007 0x1c2125c2970d11 0x3be07880ef02e6 0x9a43d180390601) (w 0x1c40cc832e81e3 0x5644ba800c849b 0xe44189833105f2 0x5660cc80710ef2)))) (q (q (q (w 0x1c9c0c783ab067d 0x98e291810a831f 0x21da133c2b71119 0x20fc25f85091172) (w 0xf2a180c15f07ee 0x94c05780e70a56 0x662073c4e904a2 0xcbe27f84fb098a)) (q (w 0xf2e17b848f0c05 0x946057814904a1 0x1921f6c3ad0ed1 0xab2130c2ad04c2) (w 0x743af4415844a 0xd941e04427803e 0xdbc37c43c18786 0x129222bc6fb0dca))) (q (q (w 0x14dc1574463908e 0x1bf42d784a4855f 0x16341aa857888ef 0x151425881150aca) (w 0x287c37c41158556 0x12944318937056e 0xd5637e84770a8a 0xabe2ca82af0d75)) (q (w 0xafa056c4cd0159 0x12bc17e42bf828a 0xcfc4e885eb007a 0x13b400580090ed2) (w 0x57c3e1400b89e2 0xf4408283c685fb 0x7942a180ff07f2 0x12bc11284fe87f3)))))) (q (q (q (q (q (w 0x52c224447784aa 0x3a4130448784aa 0xb417c83ff12da 0x1c4189876912de) (w 0xf4429b8199049a 0xc12016c27f072e 0x13d404d40e98a1e 0x936266838f0137)) (q (w 0xcfa0a7c26d029d 0x17a417cc5750a96 0x27b2189c537060b 0xbfc25f80b50e36) (w 0x57c31582fd04d6 0x11ac02189ec871f 0x133438d853500ee 0x13ea021c9370a42))) (q (q (w 0xc5c19f8395096a 0xb740c840438086 0x714005831302e2 0x87403d85eb08be) (w 0x8b427e84d11236 0x111a005c199072e 0x1de29784b9028e 0x1ee0e081c50559)) (q (w 0x18120a3c1ad14ed 0xfcc30341ad856e 0x14ec2e141c1845e 0x71615b82cd0aea) (w 0x29605282f5149d 0xe6a10ec3650e61 0x12ca16ec29707e6 0x1e6c34482d90356)))) (q (q (q (w 0x13bc43b41ab8002 0x174429081d104be 0x95612a82e1090e 0x734132834715c1) (w 0x17ec15d82d703f6 0x249c20d8361062a 0xfcc32184170b92 0x16b427183b8839b)) (q (w 0x7ee1f980a70956 0x724189ca4d03a9 0x83c16a82b90636 0x9520e4c5c5052e) (w 0xc0c22d420f85de 0xec24e83e28607 0xc162c183048077 0x21da18ac28d1085))) (q (q (w 0x14544ca4347897e 0x41c1c9806086cb 0xeb4080825f0166 0x3bc16d810b11b2) (w 0xf340668a3f0e4e 0xeec0e086c70a8a 0x18606a83d50a6e 0x154393854506c9)) (q (w 0x18436281c10d8e 0x3541ea83bb0d76 0xde421c40558d7e 0x8941544061846a) (w 0x28fc0e882db11b2 0x15f40cc83d5019a 0x1540ac818e8167 0xf540c7405587aa))))) (q (q (q (q (w 0x7042cc80ef8796 0x3541ea80710776 0x2a405a81d48217 0x18414982db0142) (w 0xfcc101835306f2 0x1ba427986ed0796 0x8d41ea80710216 0x3ec05984db08da)) (q (w 0x3bc27b40b380aa 0xf5402a80fb0166 0xc2c456405580e2 0xbac21485dd115e) (w 0xf7c2d440b3846a 0xc4fa8429074a 0x2cc01f870481df 0x176c2d081a10bea))) (q (q (w 0xefc01880b7044e 0x6fc28e80e501be 0x42e3518113014e 0x16740f9831b05ad) (w 0x12401880b7055a 0x39406f81a1025a 0x44c05381bf0f82 0x42c0cc81598d46)) (q (w 0x11b40ac410b84ee 0x4fa085c2770216 0x176c185836b043a 0xefc2d081110f5e) (w 0x6fc01880b7018e 0x6c405380e501be 0x1aea0acc7110f82 0x103c06f410b8216)))) (q (q (q (w 0x15408586be831f 0x42e2bf83f880ab 0x42c0d0c6850d11 0x42e08586c6837f) (w 0x72408680cd08e5 0x284054810b0d86 0x42e02a81bf013a 0x40c1f481751495)) (q (w 0x40e29b856701fe 0x6fe351894d0d8d 0x17941eb41038206 0x160c49781bf0393) (w 0x1aec02a810b0206 0xe5c016842480ab 0x160c49781c907a2 0x10a42ee859c805b))) (q (q (w 0x28411a81ab06c6 0xc4c25941038d12 0x1c15c80a10636 0xecc283844e8217) (w 0xdfc2bd825705de 0x1bc427582730822 0x4e40da84bf0982 0x40c167810b0412)) (q (w 0x4b436382b70a8a 0x1a243cd81c1000e 0x35411b8001046a 0x1c38886aa800f) (w 0xd141dc40078002 0x4ec213859310ba 0x17d42ef875f0166 0x40e1f2823511ea))))))) (q (q (q (q (q (q (w 0xbd4230885d07c5 0x75442981650072 0x42e05080a90b4e 0x40c09d82cb0005) (w 0xf94085875f0166 0x189c51982970002 0x23d42fa85df02ba 0xe1478295046a)) (q (w 0xc166860501dd 0x23d40ae8a330b3e 0x1c00080d5046a 0x1aac08981588007) (w 0x1bbc37a86f30006 0x7fc04a40038002 0x1c1a003c6fb0dea 0x11d437c81a503fe))) (q (q (w 0xc236806b000e 0x1e33f83768007 0x1e72035c0010d79 0xdc4062870b0696) (w 0x1af404a83a100f2 0x1bc2059c23709b6 0xa5c04a86c70b2a 0x2ce23880b3051a)) (q (w 0x1c1c11781ff0dfd 0x1ac35f80b3034a 0x119c02a80030332 0x73c043400380aa) (w 0x58c0eb80570f46 0x17542fa85a5022e 0xde404285a70b22 0x20c1a685050a7e)))) (q (q (q (w 0x1e7405081870b92 0xdc42b1870b003a 0xfcc1d080d500f2 0x2cc0fd86a88167) (w 0x13cc23a84710d8e 0xc6437186e508da 0xc37480bf0b16 0x524006400380aa)) (q (w 0x9c406780c904c2 0x2ce0a2841480ab 0x28fc393806707d9 0x19e13883d5019a) (w 0x24e42fc40bf8006 0x31c3fa85b506c6 0x8044db82f30936 0x326122803f0852))) (q (q (w 0x33e0728013018d 0x3be00a87a7115d 0xf3c1c380fd0ed1 0xedc4ae839f096e) (w 0x2d4007801507d2 0x39406f80c70ad2 0x34069831e801f 0x14ac08e82e106d2)) (q (w 0x3a069c2730a52 0x27407280c701de 0x34c0a582ab04b2 0x21dc2e68192801f) (w 0x3c2c682c70432 0x1a44139814b00de 0x3dc1f286a30d82 0xaac2a289950a6e))))) (q (q (q (q (w 0xd8c5178a2c801f 0x32406785b50bc6 0xf9445786a3048a 0x2fc007842901ee) (w 0xc1558545132a 0x3e36186bf0d8e 0xfcc138806d03d9 0xfcc321838280db)) (q (w 0x32603680f7017f 0x21b400f81b30bd9 0xfc21040cf8852 0x1ac409e81130bbe) (w 0x33c2d1801f0532 0x32443f84990abe 0x1afc1f9864300da 0x1b12007c003001e))) (q (q (w 0xe9a036c6c70b5e 0x39c156810d051a 0x1c41ea827103da 0x1acc139814b08b2) (w 0xf840bb40c98e02 0x106c49385ad06c2 0x43404e85c9082e 0x9c402a80f501e6)) (q (w 0x39e1f9807107aa 0xd8439a820f149d 0x42e484170836 0x39c35780f707e6) (w 0x32629b80c90332 0xd0c527801d0669 0x172449383610e6a 0x44c073c2c51012)))) (q (q (q (w 0x3261f980010192 0x1c92077c0670d65 0x15412883c707da 0x3ce03883d504e2) (w 0x10842fd862f000d 0x3cc358842911da 0x249c1b0802f051a 0x190c00084170836)) (q (w 0x1e077819907e6 0xf54138805501e9 0x1c08686a300e2 0x1e06480ef0332) (w 0x114c04f83750d85 0x32400381131202 0x89a003c06d07e6 0x39406f8213009a))) (q (q (w 0x17d42cd85b50bfa 0xb6415c80bd0bf2 0x4c100402f85aa 0x39406f8227002a) (w 0xa442fc85f50b6a 0x23b4122802f0532 0x1c35f402f8852 0x2572003c003001e)) (q (w 0xfac39a836b10d6 0xbbc0b0400f87d2 0x52c22c825501a6 0x1c35d404d8a6e) (w 0x15604e85ac800f 0x1aa036c17b0932 0x4840f64007800e 0xc00386a304e2)))))) (q (q (q (q (q (w 0xfbc2aa8344817b 0x6ec2ae84ea8193 0x14a430440e5947a 0x1164224844705de) (w 0xa4406480e5092e 0xa14108807d051a 0xfa4177819480fb 0xe6403781250662)) (q (w 0xfc03e40c987a2 0x34c064825d0d22 0x9cc0a584590d86 0x1a441f4812480fb) (w 0x269c06782850abe 0x1b0c3608499136e 0x14dc05e86c700fa 0xc00384db0516))) (q (q (w 0x16bc145407d8d76 0xb435140bd8006 0x1b02016c00301de 0x1b0c01781d108ee) (w 0x79408686c70d76 0xb436283970b06 0xb6003807d017a 0xbdc192807b0979)) (q (w 0x52c13982e1088e 0xb4233402f88b2 0xb60948007800e 0x19e00180670d45) (w 0x39a03ec04d0d7d 0x1f427b811307e6 0x16bc36388ff0776 0x1c016806701f6)))) (q (q (q (w 0x1f3450b402d8006 0x134279406787e6 0x16bc01686e50dda 0xb6003800301f6) (w 0xffc182810512d9 0x7940e882250552 0x11b407d8583125e 0x2f41e88537000e)) (q (w 0x11d437a402d805a 0x174a026c051034a 0x1a03ec7cf05de 0x11c437840bd81f6) (w 0x158c00e80c08193 0x1bca067c07906e2 0x34e27b80cf0192 0x322073c1130399))) (q (q (w 0x32602881a50996 0x8fc129828d00f9 0x9c4156807f077a 0x52c36380710d7e) (w 0x734356407d88b2 0x3bc07386be81df 0x11b4217807d01ee 0x136c06986c709b6)) (q (w 0x1c00180bd0192 0x11d4067407d805a 0x1f437486e30dca 0x119c01680070006) (w 0x1c420e4003805a 0x3ac35e80030eae 0x2802003c6c30d8a 0x109c283813f0bba))))) (q (q (q (q (w 0x1fc1dc83b50b52 0x1a243af81b106da 0xc3628475046a 0x1b0c0038175085e) (w 0x91c2d6402d8d7e 0x1abc19d849910fe 0x12643e3407d8d6a 0x211c360807f0d8e)) (q (w 0x1c0ba80030d8a 0x1ac016c02d0d7e 0x134c1f886f2817b 0x2f423a804d0256) (w 0x13601680070d8a 0x13437c80eb0ddd 0x1a8a016c6c5005a 0x148c39280b501be))) (q (q (w 0x794086817503de 0x119c29b828b07a2 0xc003802d0b0e 0x247c2608302800f) (w 0x156c24e88270a02 0xfcc4c185b10abe 0x8ac03782ac805b 0x1a8c0888690809b)) (q (w 0xdb402686bf00fe 0x16436282730296 0x136001800704da 0xac42e5833d07f9) (w 0x1b4360407f8b02 0x1c13686c50d8e 0x13403f86bf0006 0x22c07d8003000e)))) (q (q (q (w 0x1e001800704da 0x1e00380fb00d5 0x5543af878d04d1 0xf541568197025a) (w 0x664351823500e2 0x1d5c351404d845a 0xc003804d00db 0xb0c4d28202809b)) (q (w 0x1af404a87710d5a 0x8b426d804d00da 0x13600180070b0a 0xab40c8805d02e1) (w 0x1b61168199043e 0x74411882a9067d 0x14dc2c2891b0586 0xc003822d0332))) (q (q (w 0x1fc0ed86bc80ff 0x792026c04d014e 0x161402684670016 0x1b2005c003000e) (w 0x161411682e5057e 0xad4496404d84da 0x1341ec8585071a 0xe00180070016)) (q (w 0xf9420c800f0835 0x340a680f8800f 0xcfc0d383ab0f42 0xb7c1af852f00ee) (w 0x67c0b5816d085a 0x5443bc833e8017 0xb7c03883d5130a 0x136351800f8622)))))))) (q (q (q (q (q (q (q (w 0x1b6024806f021d 0xaec166818f0be9 0x1b403281550f46 0x1c443af81b1025a) (w 0x13405382df0a3a 0x1bb2026c00f04ee 0x10b40fd830f0016 0x1b635482df0a6a)) (q (w 0x194219806901a1 0xa7a032c31105be 0x73c30584e5063a 0x25e4443822703b2) (w 0x1940aa87a30fc2 0x1b42a086e71382 0x1c443af81b1025a 0x29c3758277046a))) (q (q (w 0x134372800f0d52 0x25435e404d8006 0xc16f81ff00cb 0x7c2036c04d0d7e) (w 0x31404280a10152 0x2541d0856306e2 0x115437a40778de2 0x1ac03b847b045e)) (q (w 0x1b602686bf00da 0x75c08b80b9010d 0xf941bf834d00ae 0x169414980578bf2) (w 0x28342ce891f0baa 0x158c05085a70b22 0x2141d98379084e 0x7ec1f983a1046a)))) (q (q (q (w 0x1b8c23d85410dda 0x1bac372858b0632 0xc16f804d00da 0xeb4121800c809b) (w 0xc4419083c7004e 0x119c013c3d10816 0xc16f804d00db 0x1b616f806c809b)) (q (w 0x8405640778006 0x216a03fc4db0dda 0xc340aa87e1016a 0x21e001804d099a) (w 0x133429a88990d8d 0x80c35f40ad8006 0x13426d80ad052e 0x1204178825a815b))) (q (q (w 0x56c2d386350cce 0xfcc04283b300c2 0xc6437186ed0742 0x21c05686e50b16) (w 0x13426d800308a2 0xd5c1ca833e810b 0x160c49b8521049a 0x97c2b9408780ea)) (q (w 0x14d41cb824d09ea 0xb040428583099a 0x1b1a026c003009a 0x2b6026808586da) (w 0x182c0aa8979053d 0x6c405a82270866 0x1c443ea843f031a 0x211c11a86b50e06))))) (q (q (q (q (w 0xb7c18882c9015a 0x2b6001800f009a 0x285a019c4270065 0x2d41e7839f02ea) (w 0x14d40cf815504d2 0xca05cc2350622 0x29c2d683b90932 0x1f2019c23507e6)) (q (w 0x153c05c80330efe 0x3c3628451015a 0x21a203ec6bf0006 0xc29a86c70586) (w 0x50407640ad809a 0x47c04e80a1144a 0xdc42b183e7084e 0x1b1435e83a109b2))) (q (q (w 0x1d5c35f83f300e2 0xcc35540b9846a 0x169402b40338dea 0x16442ce891f0646) (w 0x28423d863f0baa 0x1acc4c085a7084e 0xfc426c83710ac6 0xde401980010742)) (q (w 0x1bba019c23507e6 0xcc35681e702d2 0x114403e80ad0172 0xce02682c90006) (w 0x16140d78073067d 0x29c2d64057899a 0xc1b7803280e7 0xce001806d009a)))) (q (q (q (w 0x14d4216830f0015 0xbbc386400b85be 0x1164223844b092e 0xcfa026c42d0296) (w 0x17942be8115035e 0x1f6007800280db 0x17602e80690019 0x1ec2034c16712f1)) (q (w 0x31c34883b100de 0x1be17782f30d46 0xd8c22180690ec5 0x20dc31c85ef10aa) (w 0x23c2c6800706fa 0xf94037885d0d46 0xeec22884bb007e 0x2654360831105be))) (q (q (w 0xc00582ab0a8a 0x1b02003c03300fa 0xc005800708f6 0x1b1c35f86bb0d8a) (w 0x2e137804c800f 0x17cc2cd81fd0375 0x157c517813d0bb6 0x126421a801f147a)) (q (w 0x1dfc455887f0b46 0x1361f986430d5e 0x1d8c31182fb0149 0xdf421085fb0686) (w 0xb1401f85c9124e 0xfcc321804d0226 0x2c00786c5009b 0x3e1f980330006)))))) (q (q (q (q (q (w 0x1a614e85df0c15 0x16b429f8a2f145a 0x12643f584350abe 0x1b9c2a0887f0b46) (w 0xfcc00786eb0016 0x1afc00380330006 0x28dc3d68266800f 0x13e40f982250436)) (q (w 0xd8439a8a3d092e 0xb1420b85c906f6 0xfcc16084cd0226 0x146c05a87de801f) (w 0xc343ed815510b6 0x86c0b5819680df 0x1334037407d8582 0x194003c003000e))) (q (q (w 0x27ac0ef80c080df 0x1bc41b88563003a 0x126402a81f6811f 0x33c37a405587e6) (w 0x1341388054814b 0xfcc005808f014a 0x162c0058540809b 0xc03783f3009a)) (q (w 0x2e35f80070066 0x69c26685350fcd 0x9c403880b300fa 0xcc067800f0d56) (w 0x2c16084db000e 0x3e037854f0006 0xcc00780cf0dc5 0x1afc00584db000e)))) (q (q (q (w 0x2742005c085000f 0xcfc04e810d0f72 0xaac06582ed065a 0x16042a282b107b2) (w 0x14d40f0800b0d8e 0xc188803304da 0xd6c234400b800e 0x111c225802f061e)) (q (w 0xb7c216814b08b2 0x154360400f8622 0x1b14005854f001e 0xc019800704da) (w 0xb043f880568017 0x3e1168585099a 0x1c007800b0d7d 0x47402e400b8006))) (q (q (w 0xd6c25e814f00f6 0x52c22c84470896 0x3e16f826d085a 0x1942a780550d82) (w 0xcc003826d0d8a 0x1012017c00b0006 0x1bbc2528001001e 0x1c0198003005e)) (q (w 0xc003836f0016 0x2b641a2400380ee 0x169c2d4866907d6 0xc407883490bea) (w 0xc0415c812f0266 0x287c15383730856 0x8d40af813511ea 0x11fc10685450a9e))))) (q (q (q (q (w 0x2a0c01f85f4800f 0x44c38b88a3044e 0x1b0a005c0a70a3a 0x14a003c003000e) (w 0x14bc18d89950b56 0x2c409781330062 0x287c15383730856 0x2c00381a5026a)) (q (w 0xc2a2820d08fe 0x15d2003c6bf0d8a 0xadc05a82ff1332 0x14dc50f82a70c56) (w 0xd9c0e28844801f 0x14dc0078707052e 0x11fc16480070b1e 0x190c01d402f8006))) (q (q (w 0xfd42d880c511ea 0x1b1c37983f3052e 0x8d423f85bb005e 0x1c22017c0070006) (w 0xbe003802f0992 0x2d4215809103cd 0x1bf4153820d0496 0x1c01786f90df6)) (q (w 0x1e00182c902e6 0x1aea017c8470dd1 0x14435e8847000e 0xee13187268067) (w 0x382026c58f001d 0x240c50b8887048e 0xea029c3f307ea 0xc0201dc537023e)))) (q (q (q (w 0xf241e3852305fe 0xf5401d40558a6e 0xa9c05a8a1f056e 0x2dc05d8ae68077) (w 0x8d435a81eb0146 0x14dc11a833900a6 0xadc0af8135054e 0x1c026803b143e)) (q (w 0xee001847f0066 0x1b0a026c49d123d 0x2842d4403b8076 0x285c099849e80a7) (w 0x221a02ec15f0ebe 0x17040168039038e 0x11bc2dd805d0152 0xa9c50f823507ea))) (q (q (w 0xb623f83f300a6 0x28c05d804d0771 0x14c01680a700e6 0x1bcc1f9846f054e) (w 0x16ec11a803b0d8e 0x1b1401980070006 0xb623186e4800f 0x152003c0070d7d)) (q (w 0x1c15380b507a2 0x119c361800308f2 0x3341038007800e 0xee29f85c28067) (w 0x2c351404d8526 0x1b1c43880330006 0xb742c781c48017 0x153202ec54f0592))))))) (q (q (q (q (q (q (w 0xe0401889fd01b6 0x7740c4837d06fe 0x1f8402e888503f2 0xfd402985530f46) (w 0x14d400583f3009a 0x2bbc11a847f000e 0x2e36286bf0006 0x3fa02ec485004d)) (q (w 0x1c037c21507ae 0x17438140718016 0x1c03881eb1376 0x17600180330016) (w 0x154c2ce86490fc1 0x8dc05082b90636 0x83414b824b06ce 0x11fc11a805d07ea))) (q (q (w 0x22c35d405d8006 0xc019827900ba 0x22c375405d8016 0xcc3598279129a) (w 0x2c02e806f0e12 0xd7a003c0070006 0x1af2005c42d090a 0x1e00185bb000e)) (q (w 0x1b12019c5bb0d79 0x2bc02f4007800e 0x1541d6800d0d3a 0xf540668727079a) (w 0x1b1c1558545132a 0x176001800708fe 0x1be4066874300a9 0xc23f83bb00ba)))) (q (q (q (w 0xadc1a3405d842e 0x1be0af826b037a 0x1ba406683d500a9 0x16402e800308fe) (w 0x18c19f405d800e 0xf5409b8151130a 0x85c02e40638622 0x12a425682a080bb)) (q (w 0x21dc25f84e50372 0xf9416b82b704fa 0x16a038c20d108a 0xadc21788770032) (w 0xeec07b82d700e2 0xc23f820d00ba 0x16e35f8545000e 0x213425488ef10b9))) (q (q (w 0x1d04272837d0372 0x10bc1f282b7132e 0x44c4d78a371146 0x1ad4383858f0032) (w 0xb24106805b0dfa 0xc23f83bb000e 0xdb435d405b80ba 0x1a8c1dd80718032)) (q (w 0x16c003800300ba 0xb6363805b005a 0x374134823d15cd 0x10ac027804b01b6) (w 0x64351404b82be 0x1cd41ed833f0016 0x125c2b683e9082e 0xdf425f84d509ca))))) (q (q (q (q (w 0xa3415b8761049e 0xeec42283e505ae 0x834164802d00ba 0x1c155800308fe) (w 0x2e02e80f70a8a 0xc00580710d45 0x1afc02e83bb000e 0x135c020816e8017)) (q (w 0x1b1a016c40d033e 0x1fac05f400b8016 0xb5c15b85750a76 0x1061f9820d0a6e) (w 0x392027ca11142d 0x10ac2618013078a 0x298c10682fd06e6 0xfcc32186c308fe))) (q (q (w 0x163c0208537038a 0x1c005854f0592 0x28444eb405b8006 0x137c570405d93ba) (w 0xd40de82690856 0x285c2cb805d0072 0x163c0af862b0672 0x1c06a80590dd2)) (q (w 0x153c001847f0a6e 0x17602d800b07e6 0x26cc1a7853f07c5 0x27f2038c79d0fd6) (w 0x10ac049803901b2 0x137427081bd07ee 0xecc2cb8071147a 0x11fc0af8339142e)))) (q (q (q (w 0xe61c0837f07e6 0x14b404f842f0801 0x1ac400c85691146 0x106c1b0837f0072) (w 0xfcc29b83bb082e 0x6f426f887a80e3 0x12c06b81f9040a 0x12e0af8339142e)) (q (w 0x1ba43548019085e 0xfcc23f85370776 0xdf401c407380e2 0x25e40a388788073) (w 0xe400b82c31206 0x11fc29b86b102be 0x11fc025401787e6 0xeec00c842f07e6))) (q (q (w 0x1c400b85370d86 0x2c02d805d00e6 0x1a5200bc003000e 0x10420d838100c6) (w 0xc00380590b1e 0x5c00583f30a9e 0xee427085ce8073 0x10623f83f30b5a)) (q (w 0x1abc21684590715 0x28f417784970932 0xd841bf8735149e 0xfcc1dd84170836) (w 0x1c00580170072 0x27c296844c8073 0xdf41bf88a30ad2 0xe400c841b085e)))))) (q (q (q (q (q (w 0xfcc00183bb000e 0xc450840398016 0xf842cb818904d6 0x129c24e873502ae) (w 0x2584447841306d6 0x102025c20d07e6 0x1061be8a170746 0x183c1ee86511421)) (q (w 0x714531804b0082 0x14dc1dd820d0c86 0x5a020c3f308fe 0x163c020404b842e) (w 0x1062a782c90226 0x1a8a02dc7190d51 0xb0c016405d8096 0x1144020805b021a))) (q (q (w 0xe400b804b0016 0xc1dd805d0032 0x1554111400b800e 0xa64148831b01ca) (w 0x83401f884505ae 0x5e23f88a30a5a 0xb9a005c00b0d7d 0x74c03782ff0a46)) (q (w 0x1b0a016c055016a 0x11fc1e980cd00aa 0x4040e180808073 0x41c18b85230756) (w 0x16cc48680cd00be 0xe409b8009015e 0xf4c13f85370006 0x2c09080070016)))) (q (q (q (w 0xf4401686c28013 0xe6001800b08fe 0x3401180250465 0x107c1ac8329007a) (w 0xeb41c4833f04f6 0x102c0a88587078e 0xf440f283110642 0x2c00380030072)) (q (w 0x24351400d8012 0x1ba400b87068047 0xb4006810d0516 0x11fc005802307a2) (w 0x4640a940178006 0x27402482330a66 0xcfc05a80df01c6 0xf1c28f82b3090a))) (q (q (w 0x9c190840b02a2 0x8c13d80170622 0x4340048003000e 0x49c00583d1001a) (w 0x26362800b001a 0x2e23c83d10059 0x3600180090065 0x5e11e83a50a19)) (q (w 0x100c1e081e30c51 0x741a0879d05ea 0xecc17785630f2a 0x1c1422c842d00f2) (w 0x11e423e881707e6 0xe8402886fb08da 0x1bd40158001012a 0xc0038009001a))))) (q (q (q (q (w 0x261d786c6800f 0xcfa006c2990441 0x227c3834023888a 0x9e44f86c6804b) (w 0xce15b802d800e 0x260c1fa834b0505 0xa5c11a822f018a 0xf61a489e28073)) (q (w 0x4c01e82991319 0xfe215815f030a 0xfcc4c185610abd 0x105c124841a8083) (w 0x19a402082cd0b92 0xaec15c83490bf6 0x2234361404987e6 0x12e02489f30a76))) (q (q (w 0xfcc16482b7007e 0xaec01980390a9e 0xc00384db0572 0xd3c5298306807f) (w 0x20f445a8429103a 0x140db405182be 0x183c21d80ab0316 0x42416c89830abe)) (q (w 0x162db85a507e6 0x10c41c280170155 0xcac42e853d07c2 0x105c20d83610ec6) (w 0xd242db8005059a 0x22ac1f982bb0572 0xfcc1dd803f001a 0xae415d80330072)))) (q (q (q (w 0x16001800709b6 0x26bc21782990091 0xe41dd80050032 0x136c15c82bb0066) (w 0x12a002c003000e 0xfcc002847908fa 0x1c26d80330a9e 0x161648003056e)) (q (w 0x14035400d80ca 0x1bcc0bf86f0802f 0x24c13483c102aa 0xbd431485bf0156) (w 0x140c00e834b0f3a 0x260c2d8855f0a0a 0xa644f989af00ce 0x5c23c847d0092))) (q (q (w 0x1400683f30072 0x1c26d82b90576 0x9c35e40058006 0x3615b8007012a) (w 0xc42e080a700c1 0x18200bc05315de 0x5c0c18203048e 0x14c1fa85530fc2)) (q (w 0xfcc5778235009a 0x157c3078336802f 0xce1f981091306 0x61401fc0690285) (w 0xce019827d0502 0x1261c2860f0771 0x14fc21d80e11109 0x156c4c1855f0a0a))))))))) (q (q (q (q (q (q (q (w 0x10dc2d6404b87e6 0x24c134405587e6 0x259c055405b847a 0x61402a805b053a) (w 0x64025827d0502 0x12400b8033085e 0xd4415e403387e6 0x12e4c1855f0696)) (q (w 0x66c0ce83f30092 0x20c203841280ab 0x188432b82f50666 0x1c3415e86130c32) (w 0x15402ec1b9147a 0x66c0ce83f30092 0x4c4251861c80ab 0xce1f9803300aa))) (q (q (w 0x260c2af801d066d 0xfa02ac3f300ce 0xcdc1dc403f88fa 0x170202fc3f30b5a) (w 0x2b82030c03101b2 0x175c13483b3066e 0x60c02f805b00c2 0x5c1f98281007e)) (q (w 0xcc23e805504fa 0x7c00a8182807f 0xee4008801a802b 0xfc43c8157002a) (w 0x5c1f9805504fa 0x12a008c03308fa 0x174001847d07e6 0xc23e83bb07e6)))) (q (q (q (w 0x260a00ac19b033a 0x1c3200bc067003a 0x5c0dc85ad003a 0xeec0198011002a) (w 0x14001800709b6 0x2232008c00d07e6 0x155c29d86c30bb2 0xadc00384db066e)) (q (w 0x11f423c854f07e6 0x158c1b8801d0002 0x141406140158006 0xf041e182410612) (w 0x188431883a905ea 0xaf430986170c2a 0x7400a819d0336 0x158c1b8847908fa))) (q (q (w 0x4435e80010742 0x160018005001a 0x1be4266851b0fb5 0x1600286be801b) (w 0x21842b784890135 0x461cb8583099a 0x1c1a00dc3e9125d 0x6c2ab401f8016)) (q (w 0xce1a084db0506 0x7c019883d0d85 0x133429d854b067e 0x150c28c8575097e) (w 0x1c2f485830a6e 0x68401e40338006 0x1bc400988e9012e 0x20f40c280350a12))))) (q (q (q (q (w 0x10ac0af862b08ba 0x146425f84cd09ce 0xadc15c82bb0066 0x4e00180070b06) (w 0x1bfa00fc01f0005 0x1444001800b088a 0xcfc28c84cd0a42 0x14dc2f485750a96)) (q (w 0x1c2c1802b0d7a 0x156c11483148067 0xc41e801b0dd2 0x133425f853b104a) (w 0x1af429b85750a32 0xcc00385830056 0x1464266801f0037 0xac00986bd0a86))) (q (q (w 0xadc00380050b06 0x14842a580228027 0x21c2ba88e30a22 0x17a42c180030a6e) (w 0x139a00fc46d000e 0xc23c801f0022 0x14dc4124011800e 0x4c0d484670b06)) (q (w 0x1c15b80050022 0xc419c804e800b 0xfcc024842b02be 0x4c42d86c28027) (w 0x12401b80b5003f 0x14dc0038a3707e6 0xc169802d052e 0x2d44cd402d800a)))) (q (q (q (w 0xfec13584bf05fe 0xc629b815f05fa 0xc003802d001a 0xc4263400d800a) (w 0x136c010802d913e 0x154a019c003000e 0xfcc3d1804d00a6 0x152c0118018806b)) (q (w 0x1ac426785110a42 0x161402c85190aea 0x14dc00380030dd2 0x2d401a885b0047) (w 0x115c1f98049006e 0x400384db0062 0x1400680330006 0x287c01a8456801b))) (q (q (w 0xbf4361403195de 0xc2f08937097e 0xf6003857d0a8a 0xfe0bf804505c5) (w 0xa5c29b801f000d 0xb4c51b803d0d8e 0xdc05a80050006 0xf436383f30092)) (q (w 0x1bf200fc0050006 0x1afa01ec3550afa 0xbc383401f803e 0x1fa017c003143e) (w 0xbe003802f06de 0x1ba42f084bf05f9 0x1bb2025c1e10d8e 0x12c00c82af0586)))))) (q (q (q (q (q (w 0x1b1a025c0070006 0xbc02584cd00da 0xbe29b8001000e 0x285a025c2c30dd1) (w 0x57c00980d90672 0x216c02540138856 0xbc29b80070026 0xdc05a8003000a)) (q (w 0xbc1f980310092 0x34002800709b6 0x1af435f801f0006 0x15f40e8400d8002) (w 0xa6436386bd000e 0x6a4000800505a6 0xbc0194013801a 0xfd200fc0010d7a))) (q (q (w 0x6e42ab402f846a 0x223401140318ab6 0x153c00386bd0bd6 0x9940af825f0047) (w 0xbc01885050a76 0x6a4002801f07e6 0xc0008013001a 0x4340f2400d8d7e)) (q (w 0x1c002858305ae 0x24ba009c06b001a 0xb2017c5830392 0xc00086bd0036) (w 0x8e200dc0070b06 0xe3c00d804b099a 0x4c35e80050006 0x1c00685830002)))) (q (q (q (w 0x4e0468002801b 0xa0a00dc47d0d81 0x142c016cae10f76 0x5bc13281cb0a0a) (w 0x136c0bf804502aa 0x6e00d80028063 0x25e41f982990061 0x5fc2ca81550d8e)) (q (w 0xb4c14680130036 0x1afc23e8005000e 0x3200dc003001a 0x1b1a018c003011a) (w 0x1b9c289829b0546 0x5fc232879b0ebe 0x143d1815502f2 0xc006847d08da))) (q (q (w 0xc426685350036 0x1643574033800e 0xeec4c886e70032 0x116001847d000e) (w 0x5542fb827504c9 0xbe2024c17f08b2 0x23042c282c3064e 0xfcc17780490dce)) (q (w 0x11435e809506e2 0x6c01885350066 0x11f400280070d7e 0x1bc2002c003001a) (w 0xc4043801b807e 0x11f4002802b0022 0x1c001800d08da 0xb442e485c6800b))))) (q (q (q (q (w 0x166c32286690082 0x361f986430bf2 0x9a008c5af0d8d 0xc0038a1f056e) (w 0x13442c640278d86 0xc629b859500da 0x9e00380270d8e 0x1bfc01281ad1375)) (q (w 0xc0008007001e 0x1c1c09a8702804b 0xc00380250afa 0x4600380270022) (w 0xe4442402580d6 0x2bbc0268035039e 0x1b0a013c3f310b2 0x7d400684a100a2))) (q (q (w 0x141f988590416 0xce001800709b6 0x1414285823b0059 0x2214443803a805b) (w 0x57c220802d04ca 0x142016c3f310b2 0x1b0c220802d0942 0x1400384db0066)) (q (w 0x9601286bf0006 0x1bcc2ca85490061 0x32016c0950e0e 0xfcc42c820b03ea) (w 0x7419b8af2801b 0x1af42b18371002a 0x4e0098024802b 0x181200ec4cd0bc1)))) (q (q (q (w 0x9614389bb0596 0x4c003801d0d8d 0x2c4012811a8063 0xc400486c7007e) (w 0x4c2288005000e 0x7a012c0030002 0x136c01280210ad6 0xf40038013099a)) (q (w 0xda00fc0070006 0x19c00b80ab0126 0x151c2e382cf05a2 0x10bc25085b90c8a) (w 0x3432185f50bf2 0x2164000820b03ea 0x236c011401787e6 0xfc1448089092e))) (q (q (w 0xfcc00984cd08a2 0x7c01380170d7a 0x1c26d8003000a 0xe4419f40218002) (w 0x149c0a889850aa2 0xc343ed831107aa 0x8e26686a90912 0x8c460848900ad)) (q (w 0x5c35e80210032 0x1c26d8003004e 0x7c0008013000a 0x7438140018d7e) (w 0x6c00440179322 0x1c04a801708a2 0xc000847d0026 0x1e8c0e788868013))))))) (q (q (q (q (w 0x5c0228014802f 0xfcc42c800d00aa 0x4c00384db0012 0x14000817d08fa) (w 0x42000c6bf0006 0x400281f30ade 0xb437f4009800e 0x11e423e8181010e)) (q (w 0x4003800908da 0x10f2004c0050006 0x139c028832f05e2 0x11c058839d0ade) (w 0x243638123012e 0x7cc26d820b03ea 0x40038583000a 0x1ca417440098006))) (q (q (w 0xe3c00782b7054a 0x160c204800503e6 0x1af401786ed0bd6 0x401580070012) (w 0x1d4021400d8006 0x3e0d18583099a 0x3c38384790019 0x1af401786ed0bd6)) (q (w 0x7cc00380030012 0x26000802b000a 0xc000800b0d85 0x94c0148152801b) (w 0x108c04c828d04f6 0x125c1ae89050ab2 0xc5c19f839509f6 0x14ec3d681e908d6)))) (q (q (w 0x146424185210a4a 0x1d449b800f01d2 0x7cc00684cd010e 0xb2400480070b06) (w 0x14dc00280030416 0x2600084670002 0x2c0f281270dd1 0x2435e80030b06)) (w 0xe000802b000e 0x1c00281f30add 0x30002 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h27 h28 h36 h44 h58 h60 h64 h78 h79 h81 h91 h106 h111 h127 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u100 := (R (R (R Z3949 u14 14) u36 36) u78 78)
  have u42 := (R (R (R Z3950 u14 14) u78 78) u106 106)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076012 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1193,Z2383,Z3547⟩,⟨(R Z349 u69 69),(R u21 Z1456 21),(R Z2670 u36 36),Z3854⟩,⟨(R (R Z669 u69 69) u78 78),Z1782,(R u57 Z2923 57),Z4144⟩,⟨Z1002,Z2031,(R u127 Z3294 127),Z1002⟩⟩,⟨⟨(R Z61 u130 130),Z1219,(R Z2484 u111 111),Z3633⟩,⟨(R u42 Z469 42),(R Z1525 u14 14),Z2770,Z3916⟩,⟨(R u79 Z810 79),(R u100 Z1850 100),(R u121 Z2939 121),(R u79 Z810 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 (R u42 Z2067 42) 57),Z3327,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1271 121),(R (R Z2565 u58 58) u178 178),Z3670⟩,⟨(R u27 Z528 27),(R u127 Z1588 127),Z2812,(R (R Z3953 u14 14) u78 78)⟩,⟨(R Z907 u17 17),Z1905,(R u57 Z3124 57),(R Z907 u17 17)⟩,⟨(R u85 Z1106 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3424,(R u85 Z1106 85)⟩⟩,⟨⟨Z179,(R u27 Z1355 27),(R (R Z2619 u59 59) u179 179),Z3769⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1648,Z2875,Z4048⟩,⟨Z946,(R u37 Z1960 37),Z3199,Z946⟩,⟨(R u85 Z1156 85),(R u37 Z2287 37),Z3493,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1197,Z2435,Z3599⟩,⟨(R Z377 u136 136),(R u85 Z1475 85),(R u100 Z2679 100),Z3870⟩,⟨(R (R u79 Z773 79) u111 111),(R (R Z1788 u33 33) u36 36),(R u57 Z2927 57),Z4163⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z2042 100),Z3304,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),Z1223,(R u57 Z2490 57),Z3641⟩,⟨(R u42 Z479 42),Z1533,(R Z2778 u53 53),Z3925⟩,⟨Z821,(R u100 Z1866 100),(R u121 Z2943 121),Z821⟩,⟨Z1076,(R u57 Z2080 57),Z3353,Z1076⟩⟩,⟨⟨Z141,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2590,Z3742⟩,⟨Z542,Z1606,(R (R Z2830 u53 53) u63 63),Z4017⟩,⟨Z923,(R u37 Z1910 37),(R u121 Z3138 121),Z923⟩,⟨(R u85 Z1112 85),(R Z2219 u111 111),Z3443,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z183 100),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2645,Z3810⟩,⟨Z597,Z1656,(R (R Z2884 u64 64) u184 184),Z4072⟩,⟨Z968,(R u37 Z1971 37),Z3207,Z968⟩,⟨(R u85 Z1166 85),Z2329,Z3500,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1202,Z2450,Z3604⟩,⟨Z406,Z1504,Z2686,(R (R Z3896 u14 14) u78 78)⟩,⟨Z795,(R u100 Z1799 100),(R u121 Z2931 121),Z795⟩,⟨Z1037,(R u100 Z2049 100),Z3317,Z1037⟩⟩,⟨⟨(R u1 Z90 1),Z1231,Z2547,Z3647⟩,⟨(R (R Z507 u78 78) u106 106),Z1544,Z2793,Z3933⟩,⟨Z896,(R u100 Z1870 100),(R u121 Z2979 121),Z896⟩,⟨(R u21 Z1081 21),(R u42 Z2135 42),Z3380,(R u21 Z1081 21)⟩⟩,⟨⟨Z158,Z1335,Z2594,Z3752⟩,⟨(R u79 Z551 79),Z1620,(R u127 Z2841 127),Z4027⟩,⟨Z929,(R u37 Z1914 37),Z3166,Z929⟩,⟨(R u21 Z1132 21),(R u100 Z2254 100),Z3469,(R u21 Z1132 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1434,(R u60 Z2649 60),Z3816⟩,⟨Z614,(R u42 Z1729 42),Z2888,Z4125⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1985 101),(R u127 (R Z3258 u111 111) 127),(R (R Z988 u81 81) u91 91)⟩,⟨(R u85 Z1171 85),(R u42 Z2340 42),Z3517,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1214,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩,⟨(R Z429 u137 137),Z1515,Z2764,Z3909⟩,⟨(R (R Z799 u14 14) u15 15),Z1811,(R u121 Z2935 121),(R (R Z799 u14 14) u15 15)⟩,⟨Z1041,(R u100 Z2055 100),Z3322,Z1041⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1245 57),Z2557,Z3663⟩,⟨Z516,(R u27 Z1554 27),Z2797,(R (R Z3944 u14 14) u78 78)⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3039 121),Z901⟩,⟨(R u21 Z1085 21),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3415,(R u21 Z1085 21)⟩⟩,⟨⟨Z175,Z1339,Z2613,Z3756⟩,⟨Z567,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2855 u117 117),Z4041⟩,⟨Z942,(R u101 Z1936 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z942⟩,⟨(R u21 Z1142 21),(R (R Z2272 u106 106) u124 124),Z3473,(R u21 Z1142 21)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R (R Z1444 u91 91) u124 124),(R u60 Z2656 60),Z3822⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1751 100),Z2908,Z4134⟩,⟨Z993,(R u101 Z2000 101),(R u127 (R Z3262 u111 111) 127),Z993⟩,⟨Z1189,Z2358,Z3524,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1194,Z2387,Z3548⟩,⟨(R Z374 u136 136),(R u21 Z1461 21),Z2674,Z3866⟩,⟨(R u79 Z751 79),Z1784,(R u57 Z2924 57),Z4146⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z2032 u36 36),(R u127 Z3298 127),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),Z1220,(R Z2485 u111 111),Z3635⟩,⟨Z473,(R Z1526 u14 14),Z2771,(R (R Z3918 u14 14) u78 78)⟩,⟨(R u79 Z811 79),(R u100 Z1851 100),(R u121 Z2940 121),(R u79 Z811 79)⟩,⟨(R u85 Z1060 85),(R u57 (R u42 Z2070 42) 57),Z3328,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1280 121),(R (R Z2567 u58 58) u178 178),Z3692⟩,⟨(R u27 Z532 27),(R u127 (R u79 Z1589 79) 127),Z2813,(R (R Z3954 u14 14) u78 78)⟩,⟨(R Z908 u17 17),(R u37 Z1906 37),(R (R Z3129 u53 53) u63 63),(R Z908 u17 17)⟩,⟨(R u85 Z1107 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3427,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u27 Z1358 27),Z2641,Z3773⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1653,(R (R Z2880 u64 64) u184 184),Z4069⟩,⟨(R u27 Z954 27),(R u37 Z1961 37),Z3204,(R u27 Z954 27)⟩,⟨(R u85 Z1157 85),(R u37 Z2290 37),Z3495,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1199,Z2437,Z3601⟩,⟨Z400,(R u85 Z1487 85),Z2680,Z3871⟩,⟨(R (R u79 Z775 79) u111 111),(R (R Z1789 u33 33) u36 36),(R u57 Z2928 57),(R (R u79 Z775 79) u111 111)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z2043 100),Z3306,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),Z1225,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3642⟩,⟨(R Z480 u14 14),Z1537,Z2790,Z3930⟩,⟨Z822,(R u100 Z1867 100),(R u121 Z2944 121),Z822⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),Z3357,(R u21 Z1077 21)⟩⟩,⟨⟨Z149,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2591,Z3745⟩,⟨(R u79 Z543 79),Z1608,(R (R Z2832 u53 53) u63 63),Z4019⟩,⟨Z924,(R u37 Z1911 37),(R u127 (R u121 Z3143 121) 127),Z924⟩,⟨Z1129,Z2220,Z3445,Z1129⟩⟩,⟨⟨Z184,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2646,Z3811⟩,⟨Z600,Z1657,(R (R Z2885 u64 64) u184 184),Z4075⟩,⟨Z969,(R u37 Z1972 37),Z3208,Z969⟩,⟨(R u85 Z1168 85),(R u42 Z2330 42),Z3501,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1205,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u1 Z408 1),Z1507,(R u100 Z2689 100),Z3901⟩,⟨Z796,(R u100 Z1800 100),(R u121 Z2932 121),Z796⟩,⟨Z1038,(R u100 Z2050 100),Z3318,Z1038⟩⟩,⟨⟨(R u1 Z91 1),Z1235,Z2548,Z3649⟩,⟨(R (R Z510 u78 78) u106 106),(R Z1547 u78 78),Z2794,Z3936⟩,⟨Z897,(R u37 Z1873 37),(R u121 Z2981 121),Z897⟩,⟨(R u21 Z1082 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3384,(R u21 Z1082 21)⟩⟩,⟨⟨(R Z163 u36 36),Z1336,Z2604,Z3753⟩,⟨(R u79 Z556 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2842,Z4030⟩,⟨(R Z932 u81 81),(R u101 Z1932 101),Z3168,(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),Z2256,Z3470,(R u21 Z1133 21)⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1437,Z2651,Z3817⟩,⟨Z615,(R u42 Z1732 42),Z2889,Z4126⟩,⟨Z989,(R u101 Z1987 101),(R u127 Z3259 127),Z989⟩,⟨Z1182,(R u42 Z2341 42),Z3519,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1215,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3612⟩,⟨(R u65 Z434 65),Z1518,Z2766,Z3910⟩,⟨(R (R Z800 u14 14) u15 15),(R Z1817 u97 97),(R u121 Z2936 121),(R (R Z800 u14 14) u15 15)⟩,⟨(R u21 Z1044 21),(R u100 Z2056 100),Z3323,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1248 27) 57),Z2560,Z3665⟩,⟨(R u27 Z520 27),(R u27 Z1558 27),(R Z2802 u117 117),(R (R Z3946 u14 14) u78 78)⟩,⟨Z903,(R u101 Z1889 101),Z3105,Z903⟩,⟨(R Z1102 u150 150),Z2170,Z3417,(R Z1102 u150 150)⟩⟩,⟨⟨(R u100 Z176 100),Z1340,(R (R Z2615 u59 59) u179 179),Z3757⟩,⟨Z570,Z1636,Z2859,Z4042⟩,⟨Z943,(R u101 Z1937 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z943⟩,⟨(R u21 Z1143 21),Z2276,Z3488,(R u21 Z1143 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1445 u91 91) u124 124),(R u60 Z2658 60),Z3823⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1754 100),Z2909,Z4137⟩,⟨Z995,Z2011,(R u127 (R Z3263 u111 111) 127),Z995⟩,⟨Z1190,Z2369,Z3525,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1195,(R (R Z2406 u15 15) u63 63),Z3550⟩,⟨(R Z375 u136 136),(R u21 Z1462 21),(R u100 Z2676 100),Z3867⟩,⟨(R u79 Z756 79),Z1785,(R u57 Z2925 57),Z4150⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2033 u36 36),(R u127 Z3299 127),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),Z1221,(R Z2486 u111 111),Z3637⟩,⟨(R u42 Z474 42),Z1527,(R Z2776 u53 53),Z3922⟩,⟨(R u79 Z812 79),(R u100 Z1859 100),(R u121 Z2941 121),(R u79 Z812 79)⟩,⟨(R u85 Z1062 85),(R u57 (R u42 Z2074 42) 57),Z3351,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2588,Z3694⟩,⟨(R Z534 u15 15),(R u127 (R u79 Z1595 79) 127),(R (R Z2827 u53 53) u63 63),(R (R Z3957 u14 14) u78 78)⟩,⟨Z920,(R u37 Z1907 37),(R u127 (R u121 Z3132 121) 127),Z920⟩,⟨(R u85 Z1109 85),(R Z2217 u111 111),Z3428,(R u85 Z1109 85)⟩⟩,⟨⟨Z181,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2642,Z3774⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1654,(R (R Z2881 u64 64) u184 184),Z4070⟩,⟨(R u27 Z956 27),(R u37 Z1969 37),Z3205,(R u27 Z956 27)⟩,⟨(R u85 Z1158 85),(R Z2299 u173 173),Z3496,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1200,Z2439,Z3602⟩,⟨Z404,Z1500,(R u100 Z2683 100),Z3872⟩,⟨Z777,(R u100 Z1796 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z777⟩,⟨Z1027,Z2045,Z3310,Z1027⟩⟩,⟨⟨(R u65 Z71 65),Z1226,(R u121 Z2516 121),Z3644⟩,⟨Z488,Z1539,Z2791,Z3931⟩,⟨Z883,(R u100 Z1868 100),(R u121 Z2945 121),Z883⟩,⟨(R u21 Z1078 21),(R u121 Z2106 121),Z3372,(R u21 Z1078 21)⟩⟩,⟨⟨Z152,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2592,Z3746⟩,⟨(R u79 Z545 79),Z1609,(R u127 Z2837 127),Z4025⟩,⟨Z925,(R u37 Z1912 37),(R u127 (R u121 Z3144 121) 127),Z925⟩,⟨(R u21 Z1130 21),(R Z2221 u111 111),Z3446,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z185 100),Z1431,Z2647,Z3813⟩,⟨Z612,Z1658,Z2886,Z4077⟩,⟨Z972,(R u37 Z1973 37),Z3209,Z972⟩,⟨(R u85 Z1169 85),Z2332,Z3505,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1206,(R (R Z2457 u44 44) u176 176),Z3609⟩,⟨(R u1 Z414 1),Z1511,(R u100 Z2692 100),Z3903⟩,⟨Z797,(R u100 Z1801 100),(R u121 Z2933 121),Z797⟩,⟨Z1039,Z2051,Z3319,Z1039⟩⟩,⟨⟨(R u1 Z92 1),(R u57 (R u27 Z1239 27) 57),Z2551,Z3651⟩,⟨Z512,(R Z1550 u78 78),Z2795,Z3938⟩,⟨Z898,(R u37 Z1875 37),(R u127 (R u121 Z3036 121) 127),Z898⟩,⟨(R u21 Z1083 21),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3385,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z164 u36 36),Z1337,Z2606,Z3754⟩,⟨Z565,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u127 Z2849 127),Z4032⟩,⟨Z936,(R u101 Z1933 101),Z3178,Z936⟩,⟨(R u21 Z1140 21),(R u100 Z2258 100),Z3471,(R u21 Z1140 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R (R Z1442 u91 91) u124 124),(R u60 Z2652 60),Z3820⟩,⟨Z616,(R (R Z1735 u33 33) u36 36),Z2906,Z4129⟩,⟨Z990,(R u101 Z1996 101),(R u127 (R Z3260 u111 111) 127),Z990⟩,⟨Z1187,(R u42 Z2346 42),Z3521,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1216,(R Z2482 u111 111),Z3613⟩,⟨Z459,(R Z1521 u14 14),Z2767,Z3911⟩,⟨(R u79 Z808 79),(R u100 Z1845 100),(R u121 Z2937 121),(R u79 Z808 79)⟩,⟨(R u21 Z1046 21),Z2057,Z3325,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 (R u27 Z1251 27) 57),(R (R Z2562 u58 58) u178 178),Z3666⟩,⟨Z521,(R (R Z1577 u15 15) u63 63),(R Z2803 u117 117),(R (R Z3951 u14 14) u78 78)⟩,⟨(R Z904 u17 17),(R u101 Z1895 101),(R u57 Z3111 57),(R Z904 u17 17)⟩,⟨(R u85 Z1103 85),Z2188,Z3418,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u27 Z1352 27),(R (R Z2616 u59 59) u179 179),Z3765⟩,⟨Z576,Z1638,Z2862,Z4043⟩,⟨(R u27 Z944 27),(R u101 Z1939 101),(R (R Z3183 u58 58) u190 190),(R u27 Z944 27)⟩,⟨(R u21 Z1144 21),(R u37 Z2278 37),Z3489,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u21 Z1449 21),(R u60 Z2662 60),Z3824⟩,⟨(R u79 Z657 79),(R (R Z1763 u97 97) u106 106),Z2910,Z4139⟩,⟨Z996,Z2019,(R u127 Z3292 127),Z996⟩,⟨Z1191,(R (R Z2377 u78 78) u106 106),Z3545,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1196,(R (R Z2408 u15 15) u63 63),Z3598⟩,⟨(R Z376 u136 136),(R Z1470 u157 157),Z2677,Z3868⟩,⟨(R (R u79 Z772 79) u111 111),(R (R Z1787 u33 33) u36 36),(R u57 Z2926 57),Z4152⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2034 u36 36),(R u127 Z3300 127),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),Z1222,Z2487,Z3639⟩,⟨(R u42 Z475 42),Z1530,(R Z2777 u53 53),Z3923⟩,⟨(R u79 Z813 79),(R u100 Z1865 100),(R u121 Z2942 121),(R u79 Z813 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2076 57),Z3352,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z139,Z1305,Z2589,Z3696⟩,⟨(R u79 Z539 79),(R u127 (R u79 Z1599 79) 127),(R (R Z2828 u53 53) u63 63),(R (R Z3959 u14 14) u78 78)⟩,⟨Z922,(R u37 Z1908 37),(R u121 Z3137 121),Z922⟩,⟨(R u85 Z1111 85),(R Z2218 u111 111),Z3441,(R u85 Z1111 85)⟩⟩,⟨⟨(R u100 Z182 100),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2644,Z3800⟩,⟨Z592,Z1655,(R Z2882 u184 184),Z4071⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),Z3206,(R Z959 u17 17)⟩,⟨(R u85 Z1159 85),(R Z2325 u111 111),Z3498,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨Z35,Z1201,Z2444,Z3603⟩,⟨Z405,Z1501,(R u100 Z2685 100),Z3895⟩,⟨Z794,(R u100 Z1797 100),(R u121 Z2930 121),Z794⟩,⟨Z1036,(R u100 Z2048 100),(R Z3316 u124 124),Z1036⟩⟩,⟨⟨Z88,Z1227,Z2541,Z3645⟩,⟨Z499,Z1541,Z2792,Z3932⟩,⟨Z894,(R u100 Z1869 100),(R u121 Z2977 121),Z894⟩,⟨(R u21 Z1080 21),(R u121 Z2109 121),Z3375,(R u21 Z1080 21)⟩⟩,⟨⟨Z155,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2593,Z3749⟩,⟨Z547,Z1614,(R u127 Z2840 127),Z4026⟩,⟨Z927,(R u37 Z1913 37),Z3158,Z927⟩,⟨(R u21 Z1131 21),(R Z2222 u111 111),Z3449,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z186 100),Z1432,Z2648,Z3814⟩,⟨Z613,Z1712,Z2887,Z4124⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1983 u167 167),Z3210,(R (R Z983 u81 81) u91 91)⟩,⟨(R u85 Z1170 85),(R u42 Z2335 42),Z3506,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1213,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨(R u1 Z417 1),Z1513,Z2753,Z3908⟩,⟨(R (R Z798 u14 14) u15 15),Z1808,(R u121 Z2934 121),(R (R Z798 u14 14) u15 15)⟩,⟨Z1040,(R u100 Z2054 100),Z3321,Z1040⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),Z2553,Z3661⟩,⟨(R u27 Z515 27),Z1553,Z2796,(R (R Z3943 u14 14) u78 78)⟩,⟨Z899,(R u37 Z1879 37),(R u127 (R u121 Z3037 121) 127),Z899⟩,⟨(R u21 Z1084 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3412,(R u21 Z1084 21)⟩⟩,⟨⟨(R Z165 u36 36),Z1338,Z2610,Z3755⟩,⟨Z566,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u127 Z2850 127),Z4035⟩,⟨(R u27 Z941 27),(R u101 Z1934 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u27 Z941 27)⟩,⟨(R u21 Z1141 21),(R u100 Z2267 100),Z3472,(R u21 Z1141 21)⟩⟩,⟨⟨Z285,(R (R Z1443 u91 91) u124 124),Z2654,Z3821⟩,⟨Z617,(R u100 Z1750 100),Z2907,Z4133⟩,⟨Z992,(R u101 Z1997 101),(R u127 (R Z3261 u111 111) 127),Z992⟩,⟨Z1188,(R Z2353 u14 14),Z3522,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1217,(R Z2483 u111 111),Z3632⟩,⟨(R u42 Z463 42),(R Z1524 u14 14),Z2768,Z3914⟩,⟨(R u79 Z809 79),(R u100 Z1846 100),(R u121 Z2938 121),(R u79 Z809 79)⟩,⟨(R u21 Z1050 21),Z2064,Z3326,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1268 121),(R (R Z2563 u58 58) u178 178),Z3668⟩,⟨(R u27 Z522 27),(R u127 Z1583 127),Z2806,(R (R Z3952 u14 14) u78 78)⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3112 57),(R Z906 u17 17)⟩,⟨(R u85 Z1104 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3420,(R u85 Z1104 85)⟩⟩,⟨⟨Z178,(R u27 Z1353 27),(R (R Z2618 u59 59) u179 179),Z3767⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1647,Z2863,Z4046⟩,⟨(R u27 Z945 27),(R u37 Z1959 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u27 Z945 27)⟩,⟨(R Z1154 u151 151),(R u37 Z2284 37),Z3491,(R Z1154 u151 151)⟩⟩,⟨⟨(R u79 Z343 79),(R u21 Z1452 21),(R u60 Z2665 60),Z3825⟩,⟨(R u79 Z660 79),Z1765,Z2911,Z4141⟩,⟨Z1001,Z2025,(R u127 Z3293 127),Z1001⟩,⟨Z1192,(R (R Z2380 u78 78) u106 106),Z3546,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

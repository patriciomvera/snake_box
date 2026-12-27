import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2080349 : Store4 := (node (node (node (node (node (lf 57349) (lf 26941055115281) (lf 6510321741) (lf 123157382692916)) (node (lf 95117487743109) (lf 12819341499) (lf 1941739) (lf 95117487743109)) (node (lf 4093861909) (lf 55531042086981) (lf 3326211) (lf 4093861909)) (node (lf 11678318759) (lf 6375989263) (lf 3309933) (lf 11678318759))) (node (node (lf 4630683653) (lf 106114751766697) (lf 1827035) (lf 109964048269376)) (node (lf 3422724115) (lf 4094074925) (lf 13503516619794991923246) (lf 3422724115)) (node (lf 4362346513) (lf 56630151012359) (lf 3162411) (lf 4362346513)) (node (lf 101716705222821) (lf 101553310987325458780586000) (lf 9664364560) (lf 101716705222821))) (node (node (lf 11208351879) (lf 92484965266054652776169490) (lf 6913040483) (lf 1925187)) (node (lf 5704687637) (lf 1581121) (lf 8892402629997261095088) (lf 5704687637)) (node (lf 303139) (lf 8560262142083443753096) (lf 3178821) (lf 303139)) (node (lf 1925293) (lf 5704933395) (lf 10201423896) (lf 1925293))) (node (node (lf 79790579942186610048679940) (lf 34088551858214) (lf 60480052543526) (lf 876630)) (node (lf 1253401) (lf 9445602264933595545760) (lf 8188035132) (lf 1253401)) (node (lf 125905692598437) (lf 7315529805) (lf 3178833) (lf 125905692598437)) (node (lf 4228259887) (lf 1794139) (lf 1925155) (lf 4228259887)))) (node (node (node (lf 9518817198302440767492) (lf 35737416572945) (lf 6241820749) (lf 131953475846196)) (node (lf 11745239183) (lf 35738222026805) (lf 7584194637) (lf 11745239183)) (node (lf 4093812749) (lf 97926681115943859833552900) (lf 3326217) (lf 4093812749)) (node (lf 26940786663461) (lf 16040714383) (lf 3244399) (lf 26940786663461))) (node (node (lf 13221666949) (lf 106114751733905) (lf 53332690051105) (lf 125357211287616)) (node (lf 46730922074131) (lf 106115557187765) (lf 1974385) (lf 46730922074131)) (node (lf 53328528744465) (lf 113263121064130) (lf 3309867) (lf 53328528744465)) (node (lf 128105521160329) (lf 123709085556937) (lf 15771762704) (lf 128105521160329))) (node (node (lf 22541129293831) (lf 32988906012692) (lf 55531981545509) (lf 13422477384)) (node (lf 1237015) (lf 35738221944865) (lf 1007715) (lf 1237015)) (node (lf 1351717) (lf 876635) (lf 3342661) (lf 1351717)) (node (lf 3288703013) (lf 50583239802948) (lf 12080021539) (lf 3288703013))) (node (node (lf 110510650499207) (lf 106115288703145) (lf 132506789388489) (lf 15772418144)) (node (lf 17593863946260) (lf 565315) (lf 17248952545) (lf 17593863946260)) (node (lf 1026915284316102788) (lf 7315628109) (lf 3211615) (lf 1026915284316102788)) (node (lf 7449600047) (lf 4501428942933745877018) (lf 109962437656616) (lf 7449600047)))) (node (node (node (lf 1597575) (lf 91880723694654925561987088) (lf 53332690034775) (lf 704566)) (node (lf 26940249612297) (lf 4094124085) (lf 110016382146554406048989228) (lf 26940249612297)) (node (lf 855771900466610318) (lf 1026932878448541828) (lf 3195173) (lf 855771900466610318)) (node (lf 26391030841380) (lf 62128917192783) (lf 3187075) (lf 26391030841380))) (node (node (lf 1543577607) (lf 7084346957107568115856) (lf 436900847076114464) (lf 131954281152576)) (node (lf 1677893637) (lf 35738356244535) (lf 62129789829200) (lf 1677893637)) (node (lf 12953329817) (lf 44535120437257) (lf 3244337) (lf 12953329817)) (node (lf 8560118005452542083208) (lf 132505178579089) (lf 10200989720) (lf 8560118005452542083208))) (node (node (lf 22541129293829) (lf 846777897163456660) (lf 55531914428452) (lf 15301640276)) (node (lf 47830433718279) (lf 35738154827808) (lf 811059) (lf 47830433718279)) (node (lf 55528894308389) (lf 1695939) (lf 3260743) (lf 55528894308389)) (node (lf 7315234853) (lf 52232641372183) (lf 1597475) (lf 7315234853))) (node (node (lf 84122371432581) (lf 105565532881064) (lf 131957033566408) (lf 1925222)) (node (lf 6789122479188201341064) (lf 1614019) (lf 141303352131776) (lf 6789122479188201341064)) (node (lf 30239321546759) (lf 15906480325) (lf 3342687) (lf 30239321546759)) (node (lf 16040452239) (lf 53332555817045) (lf 15771959336) (lf 16040452239)))) (node (node (node (lf 1409359877) (lf 106114751783081) (lf 15101321435) (lf 876598)) (node (lf 7674638256168252850312) (lf 4362575925) (lf 1957999) (lf 7674638256168252850312)) (node (lf 1318945) (lf 56630687899719) (lf 3326245) (lf 1318945)) (node (lf 97318121824421) (lf 62128917192777) (lf 92368640737296) (lf 97318121824421))) (node (node (lf 4764917767) (lf 3959857203) (lf 8302034753247350751392) (lf 1597526)) (node (lf 46730922074117) (lf 12953575599) (lf 141303419314353) (lf 46730922074117)) (node (lf 106113677861009) (lf 43985364615176) (lf 3211583) (lf 106113677861009)) (node (lf 385059) (lf 132506252353681) (lf 10201251864) (lf 385059))) (node (node (lf 22541666230281) (lf 103366241058964) (lf 127558718357668) (lf 16107044948)) (node (lf 10256632912558071889926) (lf 141300197695665) (lf 1007675) (lf 10256632912558071889926)) (node (lf 88253503491431971867082756) (lf 1925339) (lf 3195211) (lf 88253503491431971867082756)) (node (lf 12684992677) (lf 51682885550102) (lf 15033172003) (lf 12684992677))) (node (node (lf 92919001391241) (lf 4094124083) (lf 893035) (lf 92919001391241)) (node (lf 7969822190145161576584) (lf 55530505183301) (lf 3227907) (lf 7969822190145161576584)) (node (lf 56628540137479) (lf 6375989319) (lf 3309923) (lf 56628540137479)) (node (lf 62125695688745) (lf 761947) (lf 13087703092) (lf 62125695688745))))) (node (node (node (node (lf 286725) (lf 62125695672361) (lf 6510321741) (lf 12080431156)) (node (lf 112161729937549) (lf 12685107355) (lf 1958123) (lf 112161729937549)) (node (lf 4093911061) (lf 55531042021381) (lf 3350935) (lf 4093911061)) (node (lf 95668787273862) (lf 14966989007) (lf 3342701) (lf 95668787273862))) (node (node (lf 4630814725) (lf 132503030833321) (lf 1827023) (lf 12885590080)) (node (lf 1220629) (lf 4094074925) (lf 16175194319) (lf 1220629)) (node (lf 6509830161) (lf 56630687883271) (lf 3195179) (lf 6509830161)) (node (lf 128104984289445) (lf 101553901283135817486237712) (lf 9664380944) (lf 128104984289445))) (node (node (lf 13356032135) (lf 1482805) (lf 106993846205060452603936802) (lf 1925315)) (node (lf 46732801122309) (lf 35738356260913) (lf 9445818464107209818288) (lf 46732801122309)) (node (lf 319523) (lf 647245) (lf 3195205) (lf 319523)) (node (lf 1925295) (lf 6107619411) (lf 15771828248) (lf 1925295))) (node (node (lf 79791760533807327459983364) (lf 34088551858198) (lf 495452590436827174) (lf 1925206)) (node (lf 18143619768341) (lf 9445602264933595480224) (lf 67077457805372) (lf 18143619768341)) (node (lf 99517145063557) (lf 6241755205) (lf 3211601) (lf 99517145063557)) (node (lf 7449485359) (lf 6376104027) (lf 98967321215016) (lf 7449485359)))) (node (node (node (lf 1106053) (lf 62126769446953) (lf 761941) (lf 12885426230)) (node (lf 13892706439) (lf 4362575931) (lf 7584194605) (lf 13892706439)) (node (lf 6241624085) (lf 125907840344261) (lf 3211543) (lf 6241624085)) (node (lf 22542605918217) (lf 1712209) (lf 3285391) (lf 22542605918217))) (node (node (lf 13221798021) (lf 132504104607913) (lf 53332689952801) (lf 12885737536)) (node (lf 3556941843) (lf 106115557138605) (lf 62129856946257) (lf 3556941843)) (node (lf 53330676293657) (lf 1646665) (lf 3326251) (lf 53330676293657)) (node (lf 6789194545579406164104) (lf 132505178579145) (lf 10200834072) (lf 6789194545579406164104))) (node (node (lf 22541666164743) (lf 29140413874196) (lf 59930162274341) (lf 15772221512)) (node (lf 30238247673875) (lf 35738289143856) (lf 1007699) (lf 30238247673875)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 3162439) (lf 29140078370853)) (node (lf 4094042157) (lf 50583239802900) (lf 442403) (lf 4094042157))) (node (node (lf 92919001325703) (lf 106115288703129) (lf 132506789388457) (lf 131956428636256)) (node (lf 13745371906056) (lf 581699) (lf 17248952513) (lf 13745371906056)) (node (lf 1368103) (lf 15906513101) (lf 3277151) (lf 1368103)) (node (lf 11879702695) (lf 14967087323) (lf 11274977320) (lf 11879702695)))) (node (node (node (lf 1597587) (lf 91882494649641645491191848) (lf 53332690001999) (lf 15033172022)) (node (lf 2951695242168969052172) (lf 499771) (lf 132507057823949) (lf 2951695242168969052172)) (node (lf 999887088542466190) (lf 1630279) (lf 3227941) (lf 999887088542466190)) (node (lf 22542538801160) (lf 62127843418185) (lf 3219847) (lf 22542538801160))) (node (node (lf 2617319431) (lf 8855301943827497320616) (lf 53332622835744) (lf 688195)) (node (lf 3556974613) (lf 35738356211759) (lf 62129789829168) (lf 3556974613)) (node (lf 15100813465) (lf 43985364631620) (lf 3309873) (lf 15100813465)) (node (lf 8560118009301034123400) (lf 132506252353737) (lf 105563317338136) (lf 8560118009301034123400))) (node (node (lf 22541666164741) (lf 103366442524836) (lf 129757943210180) (lf 835668)) (node (lf 47832447000599) (lf 141300197744817) (lf 679987) (lf 47832447000599)) (node (lf 55528088969221) (lf 1794255) (lf 3293511) (lf 55528088969221)) (node (lf 7315365933) (lf 51682885648454) (lf 13422362659) (lf 7315365933))) (node (node (lf 92919001325701) (lf 105565532881048) (lf 128108407095464) (lf 16108052592)) (node (lf 7969714099905612644488) (lf 1630403) (lf 3162371) (lf 7969714099905612644488)) (node (lf 56628540153895) (lf 5436465223) (lf 3162467) (lf 56628540153895)) (node (lf 1450033) (lf 6510321755) (lf 131952670539816) (lf 1450033)))) (node (node (node (lf 2483101701) (lf 106114751783057) (lf 15101321423) (lf 1925174)) (node (lf 7674638256168252833928) (lf 4362575917) (lf 62129856897103) (lf 7674638256168252833928)) (node (lf 2214797329) (lf 47833655336967) (lf 3211559) (lf 2214797329)) (node (lf 101716705222823) (lf 53331750363153) (lf 98965710602256) (lf 101716705222823))) (node (node (lf 4765048839) (lf 3557187603) (lf 9445746397716005126304) (lf 15033983072)) (node (lf 46732801155093) (lf 1581247) (lf 141303419117745) (lf 46732801155093)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 3277119) (lf 123705863905425)) (node (lf 483363) (lf 8855446076609906966728) (lf 123155503644696) (lf 483363))) (node (node (lf 40133852274697) (lf 34638307680279) (lf 129757741613220) (lf 15033172054)) (node (lf 10256777027746147745798) (lf 141300197630113) (lf 7315628093) (lf 10256777027746147745798)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 3244363) (lf 88255274378863047984037892)) (node (lf 12684992653) (lf 123709622395033) (lf 15301640227) (lf 12684992653))) (node (node (lf 110511187435657) (lf 8254890043) (lf 909419) (lf 110511187435657)) (node (lf 7969822190145161560200) (lf 42336097181701) (lf 3252619) (lf 7969822190145161560200)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 3342691) (lf 88859811084653856798556166)) (node (lf 35737416622097) (lf 53332555767885) (lf 109963242962996) (lf 35737416622097))))) (node (node (node (node (lf 155655) (lf 35737416605713) (lf 794717) (lf 12080472116)) (node (lf 112161729912964) (lf 12819325083) (lf 1941613) (lf 112161729912964)) (node (lf 6241394709) (lf 97926090784102505085681668) (lf 3178761) (lf 6241394709)) (node (lf 11678310534) (lf 16040730831) (lf 3162479) (lf 11678310534))) (node (node (lf 11074084997) (lf 106114751766673) (lf 1843297) (lf 12885606464)) (node (lf 1677893651) (lf 499765) (lf 16175194287) (lf 1677893651)) (node (lf 6510092321) (lf 98530627489893313900199942) (lf 3244331) (lf 6510092321)) (node (lf 128105521225897) (lf 123709085573321) (lf 123154966773776) (lf 128105521225897))) (node (node (lf 7305658333200028598407) (lf 33538661720085) (lf 1876069) (lf 16107724912)) (node (lf 99516071190675) (lf 35738356260897) (lf 9445818464106941382832) (lf 99516071190675)) (node (lf 417827) (lf 745549) (lf 3227973) (lf 417827)) (node (lf 1925307) (lf 5839151123) (lf 131951596797976) (lf 1925307))) (node (node (lf 79791760605864921497911300) (lf 30239925518358) (lf 56631426072614) (lf 16107044950)) (node (lf 18143619768329) (lf 9445602264933327044768) (lf 7248511036) (lf 18143619768329)) (node (lf 125906229469349) (lf 7315497029) (lf 3244369) (lf 125906229469349)) (node (lf 4228243495) (lf 8255152219) (lf 11274731560) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 62125695639569) (lf 761933) (lf 13422362678)) (node (lf 927837190414786694) (lf 4362575931) (lf 7315693645) (lf 927837190414786694)) (node (lf 414364153214615564) (lf 125907571875973) (lf 3293463) (lf 414364153214615564)) (node (lf 26940786663433) (lf 53331750412361) (lf 3342703) (lf 26940786663433))) (node (node (lf 7231862348606289805445) (lf 132503030800529) (lf 53332622934096) (lf 12885778496)) (node (lf 5704425491) (lf 105565801365676) (lf 62129856716849) (lf 5704425491)) (node (lf 53330676293649) (lf 44535120453701) (lf 3178801) (lf 53330676293649)) (node (lf 8560118009301034123428) (lf 132506252353741) (lf 92369177608216) (lf 8560118009301034123428))) (node (node (lf 40133852209159) (lf 32988905898004) (lf 59380406698052) (lf 704596)) (node (lf 47830433718291) (lf 35738289143840) (lf 1007667) (lf 47830433718291)) (node (lf 55528357437477) (lf 1679555) (lf 3211591) (lf 55528357437477)) (node (lf 7315267629) (lf 46734747664404) (lf 12885426211) (lf 7315267629))) (node (node (lf 110511187370119) (lf 101716973658265) (lf 128108474212521) (lf 15772450916)) (node (lf 17593863946248) (lf 680003) (lf 17248821441) (lf 17593863946248)) (node (lf 30239724216359) (lf 14027432077) (lf 3293535) (lf 30239724216359)) (node (lf 16040468655) (lf 14967070875) (lf 11274993704) (lf 16040468655)))) (node (node (node (lf 106662426886276) (lf 91882494582086001678942224) (lf 1576312652513886286) (lf 15301640246)) (node (lf 2951695242168969052168) (lf 35738221977645) (lf 132507057823917) (lf 2951695242168969052168)) (node (lf 999903581619568790) (lf 47834058006599) (lf 3260709) (lf 999903581619568790)) (node (lf 26391030841352) (lf 62128917192781) (lf 83572547584016) (lf 26391030841352))) (node (node (lf 4764803079) (lf 8855301943827497320592) (lf 53332488618016) (lf 1597524)) (node (lf 5704458261) (lf 1432179870104240174) (lf 62129789599792) (lf 5704458261)) (node (lf 12953329809) (lf 40136872591368) (lf 3277107) (lf 12953329809)) (node (lf 8560118009301034107016) (lf 123709085524113) (lf 13087473688) (lf 8560118009301034107016))) (node (node (lf 40133852209157) (lf 103366442524820) (lf 129757943210148) (lf 876628)) (node (lf 47832446984211) (lf 106115557171377) (lf 67076786634802) (lf 47832446984211)) (node (lf 55528894341157) (lf 1925327) (lf 3342663) (lf 55528894341157)) (node (lf 11879686309) (lf 51682885648406) (lf 688163) (lf 11879686309))) (node (node (lf 110511187370117) (lf 101716906541208) (lf 131957033337000) (lf 110511187370117)) (node (lf 7969822190145161576596) (lf 1613893) (lf 3187075) (lf 7969822190145161576596)) (node (lf 56627600613383) (lf 6376005711) (lf 3195235) (lf 56627600613383)) (node (lf 35737416622121) (lf 6241869909) (lf 12080037940) (lf 35737416622121)))) (node (node (node (lf 4630585349) (lf 132504104607919) (lf 15101321423) (lf 16107044918)) (node (lf 1204243) (lf 4362575917) (lf 62129856897071) (lf 1204243)) (node (lf 4362346521) (lf 56629748359175) (lf 3309863) (lf 4362346521)) (node (lf 97318121824393) (lf 62127843385361) (lf 13087408144) (lf 97318121824393))) (node (node (lf 10134560903) (lf 3959873587) (lf 9445746397715736690848) (lf 15301640259)) (node (lf 3556941829) (lf 1564859) (lf 9445818464107210014928) (lf 3556941829)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 3326271) (lf 123708011454617)) (node (lf 10994736881380318609442) (lf 5839167571) (lf 125354526933016) (lf 10994736881380318609442))) (node (node (lf 40134926016521) (lf 30239992635415) (lf 61029808136231) (lf 15301640278)) (node (lf 10268893331) (lf 7121298999747529801888) (lf 8188166236) (lf 10268893331)) (node (lf 88255274414894044026257412) (lf 5436448837) (lf 3293515) (lf 88255274414894044026257412)) (node (lf 1433647) (lf 15034163400) (lf 835619) (lf 1433647))) (node (node (lf 110512261177481) (lf 4228341787) (lf 876643) (lf 110512261177481)) (node (lf 14698373275) (lf 55531042054213) (lf 3293443) (lf 14698373275)) (node (lf 88859811120685952352403462) (lf 5302181903) (lf 3178861) (lf 88859811120685952352403462)) (node (lf 62126769446959) (lf 6510321749) (lf 12080283700) (lf 62126769446959))))) (node (node (node (node (lf 286727) (lf 62126769446957) (lf 6241820749) (lf 15772057652)) (node (lf 9731956871) (lf 1548349) (lf 7584194661) (lf 9731956871)) (node (lf 6241624097) (lf 97926681079912863791333380) (lf 3211529) (lf 6241624097)) (node (lf 1384489) (lf 14966972615) (lf 3211631) (lf 1384489))) (node (node (lf 11074183301) (lf 132504104607917) (lf 53332690051153) (lf 123158187999296)) (node (lf 29138736029715) (lf 499757) (lf 1080995317913600174) (lf 29138736029715)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 3260715) (lf 35736342700049)) (node (lf 128104984289417) (lf 132505178595529) (lf 125353990062096) (lf 128104984289417))) (node (node (lf 1122313) (lf 32988906012708) (lf 59930162520133) (lf 13422461000)) (node (lf 99516071190661) (lf 35738356162593) (lf 9445818463007429755056) (lf 99516071190661)) (node (lf 811043) (lf 876623) (lf 3293509) (lf 811043)) (node (lf 128655344124076) (lf 51132995510293) (lf 11274616867) (lf 128655344124076))) (node (node (lf 84122371432583) (lf 34088551759894) (lf 60480052314150) (lf 125359358771296)) (node (lf 18143619751945) (lf 9445602263833815416992) (lf 140753462083774) (lf 18143619751945)) (node (lf 125906229436549) (lf 5167947789) (lf 3293521) (lf 125906229436549)) (node (lf 7449468967) (lf 8255168603) (lf 105564391079976) (lf 7449468967)))) (node (node (node (lf 1204359) (lf 62126769446929) (lf 1826911) (lf 688182)) (node (lf 1187857) (lf 4094124085) (lf 7315693613) (lf 1187857)) (node (lf 12819030159) (lf 918844288368394372) (lf 3178789) (lf 12819030159)) (node (lf 26940786647049) (lf 62127843434569) (lf 3252619) (lf 26940786647049))) (node (node (lf 1105927) (lf 132504104607889) (lf 53332622934048) (lf 15772155968)) (node (lf 46732801122323) (lf 1564735) (lf 62129722499121) (lf 46732801122323)) (node (lf 10805780625) (lf 40136939708425) (lf 3211569) (lf 10805780625)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 98966247473176) (lf 8560081976655523119240))) (node (node (lf 40134925950983) (lf 103915996881045) (lf 59380406698020) (lf 15033172052)) (node (lf 30238247673863) (lf 35738289045536) (lf 811091) (lf 30238247673863)) (node (lf 29139809902597) (lf 1925325) (lf 3227975) (lf 29139809902597)) (node (lf 4094009381) (lf 50583239688212) (lf 548899) (lf 4094009381))) (node (node (lf 110512261111943) (lf 106115288604825) (lf 132506789159081) (lf 131956697071716)) (node (lf 17593863929864) (lf 811075) (lf 141303419248833) (lf 17593863929864)) (node (lf 25841275035655) (lf 14832738501) (lf 3318163) (lf 25841275035655)) (node (lf 12819226791) (lf 1810525) (lf 123156577386536) (lf 12819226791)))) (node (node (node (lf 1089541) (lf 91882494649641645491191824) (lf 1576312102422495310) (lf 835638)) (node (lf 6493974569610265067656) (lf 4362575925) (lf 1067481769849749676) (lf 6493974569610265067656)) (node (lf 999903581619536014) (lf 56630151028807) (lf 3309861) (lf 999903581619536014)) (node (lf 26391030824968) (lf 53331750395921) (lf 9663963152) (lf 26391030824968))) (node (node (lf 2617434119) (lf 3691421747) (lf 123710025179345) (lf 704579)) (node (lf 29138736029701) (lf 12953575611) (lf 62129655382064) (lf 29138736029701)) (node (lf 15101075617) (lf 43985364631560) (lf 3309875) (lf 15101075617)) (node (lf 385069) (lf 132505178546321) (lf 10201235480) (lf 385069))) (node (node (lf 40134925950981) (lf 101167217803412) (lf 1062977070777794724) (lf 1925204)) (node (lf 47832446984199) (lf 141300197728433) (lf 1007707) (lf 47832446984199)) (node (lf 55528894275589) (lf 1794243) (lf 3162443) (lf 55528894275589)) (node (lf 15906250925) (lf 47834259308566) (lf 704547) (lf 15906250925))) (node (node (lf 110512261111941) (lf 4228358203) (lf 1925227) (lf 110512261111941)) (node (lf 7969822186296669536392) (lf 46734412161093) (lf 3195139) (lf 7969822186296669536392)) (node (lf 56628540203047) (lf 7449747535) (lf 3228003) (lf 56628540203047)) (node (lf 26941189333009) (lf 6241869909) (lf 105565196386356) (lf 26941189333009)))) (node (node (node (lf 2483200005) (lf 132503030849681) (lf 1843423) (lf 13087801408)) (node (lf 1543675923) (lf 532541) (lf 13503521126143666798638) (lf 1543675923)) (node (lf 6509830169) (lf 56630687948871) (lf 3326247) (lf 6509830169)) (node (lf 128104984289447) (lf 62128917192721) (lf 109960827043856) (lf 128104984289447))) (node (node (lf 11208302727) (lf 3691405331) (lf 9445746396616225063072) (lf 15302418532)) (node (lf 5704425477) (lf 1564847) (lf 9445818464107210014896) (lf 5704425477)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 3350935) (lf 123708011454609)) (node (lf 1433773) (lf 6107603027) (lf 10201382936) (lf 1433773))) (node (node (lf 40134926082057) (lf 34638307581975) (lf 60480052543558) (lf 835670)) (node (lf 10268893319) (lf 9445602264933595545776) (lf 8188166204) (lf 10268893319)) (node (lf 99517413531813) (lf 6241787981) (lf 3342667) (lf 99517413531813)) (node (lf 3288719399) (lf 14564262040) (lf 876579) (lf 3288719399))) (node (node (lf 110512261243017) (lf 8254906427) (lf 1007723) (lf 110512261243017)) (node (lf 119859250946194) (lf 46734143692805) (lf 3318163) (lf 119859250946194)) (node (lf 96218610196615) (lf 7449862223) (lf 3244397) (lf 96218610196615)) (node (lf 35737416605737) (lf 6510321749) (lf 12080300084) (lf 35737416605737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf4a33ac31907a5 0xf5233bc31f0826 0x132c1e44679877a 0xae40e3467b89ba) (w 0x2ec12442b7856e 0xc641ec467d846e 0x1a060b682608cff 0xf52341c0d301d1)) (q (w 0x8dc131468589a6 0x1a261de83ca8d0f 0x1a2e06e80df0029 0x3e2346c0b30491) (w 0x9ac2f3468f8266 0x4c407c469184da 0x1a56220845e8d27 0x44234bc5930ab1))) (q (q (w 0xf6c32341118576 0xf6c32446998c9e 0x11b4314469b8cb6 0x179234ec5e70c42) (w 0x1a7e2d8860b04de 0x16ca088c1310221 0x1a8634885ad04d2 0x1a8e31083db0c4d)) (q (w 0x57c0b2866d038d 0x36628580d88d4b 0x71a285c50b01b5 0xecc21f46a78442) (w 0x1aae11b824a8d53 0x178a27fc4ff0a19 0x143634885f704de 0xd2c294856f0ab9)))) (q (q (q (w 0x8ac16f46ad837a 0x4c415d82e48d5f 0x6f4281852a8d63 0x17d413685e48a57) (w 0x1ad61de83cc8d67 0x1ade300813d0bed 0x1ae632d813d0c49 0x45a35dc22b0369)) (q (w 0x4c407846bd883e 0x1b0626983cc8d7f 0x10f2294c5290379 0x12f2361c133083e) (w 0xdbc1ad437186e2 0x10f421f838707d6 0x8840af81b4870f 0x10fe31c868a87d7))) (q (q (w 0x3ca345c6350d15 0x48c21846c580f6 0xd2c34b85868863 0x1b260a481908d8f) (w 0x1494365c58f09f1 0x1b2c2ad46cd8012 0x91a365c34b0012 0x163c2ad46cf846e)) (q (w 0x1b4e264844e8da3 0x95236ac12d0869 0x8dc13046d7850e 0x140628185008db3) (w 0x140e1e484cf0899 0x1b6e1ff80c10795 0x1b7631482fd0c41 0x10d236fc3bd07a5))))) (q (q (q (q (w 0x75c25e46e18732 0x75e25e8497098a 0x137a24bc29905a1 0xbf41e446e38916) (w 0x13ec27c80088dcb 0x13ee14384e089f3 0x1832373c29909c1 0x1372306c61505fa)) (q (w 0xe6419b46e986ca 0x1bb605d86aa8dd7 0x922366c6cd0379 0x1b9c14c80bb099a) (w 0x149629281bc8dcf 0x1372377c4d104c1 0x1132378c3cb0996 0x156c1a546f38992))) (q (q (w 0x1bd615481c68ab7 0xf2437bc4cb09c1 0x7660ec82548df3 0x2237dc0bb0495) (w 0xf2a279c4f509e6 0xffc21744f587fe 0x1bfe06983d68dfb 0x3b2380c0590b45)) (q (w 0x8dc1324703819e 0xf5c26982648e0b 0x1c2626983d68e0f 0x1382385c0b701dd) (w 0x922386c249099a 0xf2a387c2a50182 0x121c26e47118146 0x122c15184de8e27)))) (q (q (q (w 0xd2c34b85688e2b 0x1fc07d4417882e 0x1c5e06483d68d2f 0x138237ac2ab0de9) (w 0xdac25f47198816 0x133c22f436b898a 0x1bd238ec3d70e37 0x1c7e17282e10436)) (q (w 0xb841738225056d 0x22604480988e43 0x942391c40b0795 0x150a0eac2e703aa) (w 0x52412845438b26 0x1c9e26784648e4b 0x117a394c21d05c9 0x121c26f472b8992))) (q (q (w 0x1bd411282e68e5b 0x1cbe38f82b9056e 0x1a22398c72707ad 0xc641eb47338816) (w 0x1cde16b80888e6b 0xce2280c5010011 0xe7425b473980ba 0x1cf618c84668e77)) (q (w 0x118239fc0870131 0x76412b47418882 0x1c96143872483b3 0x11923a1c3190c55) (w 0x1d1e18c87458882 0x1d262d0820d0cb1 0x1c8a3a5c3db0bf5 0x1b442a2474d8182)))))) (q (q (q (q (q (w 0x1b4618385458696 0xb9a3a7c4870912 0x129a3a8c2ab044e 0xbcc19444a78906) (w 0xc46178831085e7 0x1242187c2f1061d 0x50c0be432988f2 0x5ee0a1817a82fb)) (q (w 0xc22120c1450481 0xba4183430985d2 0xc961758324860f 0x562193c2eb064d) (w 0x11ec24f41598282 0xc1617483048923 0x110a24fc47b0941 0x5040ad444388fa))) (q (q (w 0x5760a0815c82b7 0xe1a1f5c26907d5 0x11e43a742f185e2 0x128627e8008870f) (w 0x6f2004c4f70011 0x148c0de44f78a42 0x6f629381bc89fb 0x902290c5350481)) (q (w 0x155c1a542418a6e 0x149e2ac834a8a47 0xd2a29ac55d0695 0x15dc221434b8abe) (w 0x155e2bd84428a6f 0x110a2acc5750885 0x15cc221455d8af2 0x152e2c8854a8887)))) (q (q (q (w 0x13da2afc5910b09 0x164429144f78b22 0x110e2c884428a47 0x22288c5930a21) (w 0x164c27e40098b26 0x149e2c9852689fb 0x144a2acc5930ab1 0x163c2a745138b1e)) (q (w 0x14de2c785368a9f 0x154228ac58b0a29 0x162c0de45518b16 0x151e2b78546837b) (w 0x159a2a9c56f0aa5 0x15bc2b645678ade 0x12862b784a08adb 0x14f229ac56f0a69))) (q (q (w 0x14fc28c453d8a7e 0x147e29f851e8a33 0x52284c53f0a11 0xd4400a453f8c86) (w 0x15be2e8801486a3 0x521a6c34d0029 0x18fc00a435786ae 0x15d631a80148ae7)) (q (w 0x522bbc61f0029 0x18e400a45798c8a 0x16162da80148af7 0x522c5c63b0029) (w 0x167400a458f8bf2 0x4e009835a802b 0xd6a006c00d06b5 0x51c2ab40118022))))) (q (q (q (q (w 0x155e0a3855c86b7 0x1562221c1470885 0x51c29b4559828e 0xe1e17483868a6f) (w 0x1576272848508b5 0x8ee11d82390d99 0x95c0ec802502d1 0x5a611b8248804b)) (q (w 0x1cea0ecc16504ad 0xcfa2c8c20f090e 0x91a2c9c3b308de 0x167639684cd02a2) (w 0xc12013c02704a5 0x132426e45b58a82 0xefc36545d1889e 0xe6419c45f98782))) (q (q (w 0x18d605a80ee8c3f 0x114231cc3950869 0x28c26782510292 0x17e231dc3cf0792) (w 0x1b04124463f8096 0x89410d81c68c87 0x191606584f88437 0x1b061c883950695)) (q (w 0x1d02365c0b101dd 0xdbc188473b82e6 0x97c0ca436f8052 0x8f4366474f81da) (w 0x1d5615d82e28ea7 0x12ca3abc20b05a1 0x6423acc47908f6 0xf2a3adc1430282)))) (q (q (q (w 0x14c31f475d816a 0xffc05a80ef0796 0x2a406785008c7f 0x1d7e07780ed0172) (w 0x1d8606580a901d1 0x1d7c029804b0a01 0x8fc131475f8ec2 0xf223b1c0cb0ec3)) (q (w 0x134c131476587e2 0x18e61fd86388ecf 0x113422781530609 0x1dae05284a08ed3) (w 0xffc31f83910869 0x112c25b476d8c72 0x17c1cc8339032e 0x1dc60b882648edf))) (q (q (w 0x10d239fc0690e7d 0x113c2ed477387fe 0x12c23bac141028e 0x33c322477786fe) (w 0x1de602f80ec8c8b 0x18f43bdc4870899 0x1b0231ec2e905de 0x10d426b827b0a56)) (q (w 0xff413dc4e509ba 0x1df630a85cb090e 0x1dfe24383fd0ba1 0x18f40fc82030ef9) (w 0x5043bf85da8efb 0x1df608f877c8f03 0x11e423f83fd09b9 0x1b023bec60f0efa))))))) (q (q (q (q (q (q (w 0x137423f878389ae 0x1d7c1fe8435095e 0x1d7e3c0863d023e 0x121c08f840504f5) (w 0x1d7c32885d50caa 0x80c0fc863d0efa 0xad40de853a84f7 0x18f43b6475f84ee)) (q (w 0x9ec08f87590eb6 0x135c2a287688edb 0x101426e45458992 0x12dc1c883950a8a) (w 0x1db432884870ede 0x9ee13d87590c7a 0x105a2a2c47f09b9 0x135231ec4e109ae))) (q (q (w 0x13642704769847a 0xf223b7c2930edb 0x18d23bec2ed05d2 0x13ac3aa463580b2) (w 0x85c27b852c8eab 0xe8c29185608a5b 0xc1428085488f03 0x11923c2c2e90042)) (q (w 0x77c133478789a2 0x784130478983c2 0x151623c85448f17 0x1e360a181410325) (w 0x123c3c7c1cb09c9 0xdd42a2863e8f23 0x140a31fc77d086a 0x18fc3c9c48d0602)))) (q (q (q (w 0x159e2b383a28c7f 0x1e3410b805f0a66 0xdd43c8863f0372 0x159a10bc793086a) (w 0xa341e4852905fa 0x151420b863d077e 0x1db22b3c77d06ea 0x159c21a463d851a)) (q (w 0x124423185dc8acf 0x15842a5855f064a 0x51c3c6805f0746 0x7d42b38143000e) (w 0x10d41ba8791042e 0x1d5210bc6350f26 0x1bcc26e4463826a 0x13822afc48d06ba))) (q (q (w 0xe42324561853e 0x78c0ef87408acf 0x14c05c80ee8c6b 0x1db6220844e8c7f) (w 0x1e461bc837f08bd 0xc122b3c0370acd 0x9fc15a430586ba 0x1e5e220844c8f2b)) (q (w 0x11323ccc05f0325 0x11042b3479b86d2 0x1b2e02986ca8f3b 0x3ba3cfc05f066d) (w 0x7c0c947a180be 0x4c00885728f47 0x7343c74573801a 0x1e9614f82d08f1f))))) (q (q (q (q (w 0x1e9e1ae83610a05 0x16427c85650745 0xf2c07783c10096 0x10bc1ba87a7016a) (w 0x1d6c31f877d086a 0xdc2fc43a384f6 0x6543be83c908f2 0x1e9c1c6850301da)) (q (w 0x50407780b90672 0x140e02f82fd032e 0x159623c847d0899 0x19ea1d1c5030745) (w 0x131a281c35d06c2 0xa74366463f890a 0x1e9e26b84e08cf7 0x1ea60fa81ff0a51))) (q (q (w 0xffc1d18217085d 0x85e326865d04f6 0x4c00680110af5 0x47c10b427b8cc6) (w 0x40608083e8842f 0x64a1d1c3bf0791 0xdec23243e982e6 0x1eae0b984410e76)) (q (w 0x1d923d6c16f0329 0x127c2594765877e 0x1ec624384b68f5f 0x10d209ac1350e5d) (w 0x8740e34397872e 0xa1c37c4227844e 0x9c12a472f8c76 0x1ece0b98190804f)))) (q (q (q (w 0x1c8a3dac3110675 0x1e2416747b7816a 0x50c0a282648f73 0x18d631a82ce8f77) (w 0xbe617c848d0899 0xc923c8c7910865 0x151c2c047bd8076 0x9822c0c329060e)) (q (w 0x9923dfc2b302ee 0xdcc22f47c182f2 0x1e463c887c386ee 0xf3a3e2c20505a1) (w 0x137a3e3c3030172 0xe6c21947c98532 0x49437e47cb8252 0x1d406380fa8f9b))) (q (q (w 0xadc15581d480eb 0x13a426141d589da 0x1cbe17e872e8f9f 0x3ea263c493098d) (w 0xe7c21a407180e2 0x1f4e06f80f88fa3 0x117a3eac067025e 0xb823ebc49b062e)) (q (w 0x3ea3ecc751056e 0xcf201ec0f5007a 0x150418347db8716 0x1c9c33a47dd89e6) (w 0x1f7e05d83ca8e4f 0x1f860ac85130ab5 0xf3a3f1c20f0969 0x104421747e585fa)))))) (q (q (q (q (q (w 0x1e3c16847e787e6 0x5dc3a947e9853a 0x1d4e13382630ec6 0x9823f5c3b30879) (w 0xf223f6c143028a 0xba417687ef8816 0x1fce05980e88fe3 0x1fd605a83ff079d)) (q (w 0x45a3fbc4a509cd 0x18ca3fcc4e703e2 0x59412847f18fe2 0xa0c07f47fb84da) (w 0x1ff611586b08507 0x1ffe0b2826904a1 0x139a400c41f09cd 0x1b12211c4a30846))) (q (q (w 0x1e407846c5825e 0xabc1724803825e 0x201e11684c4900b 0x98a404c0a30491) (w 0xadc16e480b899a 0x203e20f843a901b 0x139a408c0a301e5 0x1b8a1c2c383070a)) (q (w 0x82c25a46e3853a 0x205614c82469027 0x11ca1d3c3a70989 0x4941664817830e) (w 0x206e1fe83c89033 0x12421a0c3b30681 0x31412b481d83ce 0x1fc07c481f82ca)))) (q (q (q (w 0x208e34282649043 0x209606280c70ae9 0x994158809f0d99 0x94a413c2610f7e) (w 0x864353482982ca 0x20ae1de83d68d4f 0xda61b483e30695 0x39619b80e50865)) (q (w 0x20b605780c30a01 0x1612417c3fd0df1 0x170c00680110026 0xa1614280fe8b0b) (w 0x1a16069868504c5 0x137c00f850106d1 0x20c612384e10492 0x44a11dc23b0491))) (q (q (w 0x1ec1ee4113850a 0x1e02142c0f101ea 0x135c1b08373065a 0x138427283d3085a) (w 0x20ce1de83fd0df2 0x144c06b877102b5 0x20d629485250942 0x129a41bc1d109c9)) (q (w 0x91a0f8c1f10712 0xf5a1c4c2a3106e 0x129e06b82650076 0x51c0a1831908c9) (w 0x5040a18798906f 0x20e6105875a8f33 0x20ee06280c70add 0x10ca41ec11d01d1))))) (q (q (q (q (w 0x2d4399483f8252 0xee409d80989083 0x2116064868e9087 0x1ac099883b01e9) (w 0xb82422c0c9108a 0x142403148478262 0x1d6c24882090b1a 0x1184232831f0326)) (q (w 0x1c0018143106e 0xe0dc81470282 0x16ac284c0d30f75 0x126420784e68eb7) (w 0x5141de84d4906f 0x101421a4849828e 0xff4344484b8736 0x213e05185d5109b))) (q (q (w 0x200a424c8490ba9 0x20e4001480384da 0x21462e585dd0a12 0x11942ea83d10df9) (w 0x51c4018597025a 0x50c0a282650192 0x16ac42885c70bba 0x165e42785cb0a12)) (q (w 0x213e05187330ba9 0x3c4039806b0add 0xc2ee456f84da 0x102c37240039072) (w 0x207c1ed85db0ba6 0x171c136856f108a 0x99406481330006 0x172c0a28143077a)))) (q (q (q (w 0x213c07085970bb2 0x175c2e5875b0baa 0x15be41d81d88007 0x2032284c5090b95) (w 0xaa441445978262 0x14242eb45d384d2 0x5fc41d82568bb3 0x59400185cd04d2)) (q (w 0x9a4035856e8eb7 0x6aa2b7c0030b9a 0x9a40b2856f0eb6 0xc2e685d30d4e) (w 0x1bd4129456f8bc2 0x17340b282690ade 0x16aa2b7c5e10006 0x15be2b785d98bb2))) (q (q (w 0xc2e6884f0d7d 0x1e3402385d70192 0x15bc2e385cb0f76 0x14f415a45d98bb2) (w 0x11941bd83250aaa 0x1c0a187ed08c2 0x14240dd81b9028e 0x17342ec826b0b56)) (q (w 0x1e642ee85cb0006 0x171c2ec826b0b56 0xe00185cd0ade 0x1d4437a82b70e51) (w 0x1b1c24840078fb2 0x177c2e781b909ae 0xdec3ba8487091a 0x176c0a3846508c2)))))))) (q (q (q (q (q (q (q (w 0x21240a185dd0006 0x128c1d340038bae 0x514060824a8287 0x175400185c90282) (w 0x5061ed86a88007 0xf720a2c3db0d2d 0x51e07a80f100fe 0xb420dcc26f108d)) (q (w 0x1cc07d41bb8256 0xac18743a784de 0x10f61dc843c8057 0xbbc2ab44a38276) (w 0x14de17785368a13 0x110a1adc2ef06b5 0xbbc2ac444385de 0x118e117846285df))) (q (q (w 0x207a1b4c47906d1 0x101c3c9455784da 0x1e27580068ab3 0x140a2afc35f0abd) (w 0x5443554503880e 0xfc41fd834a8adf 0xc058876a87e3 0x27c2b386cc87f7)) (q (w 0x92c12381e104ee 0x8dc36c82650322 0x91a2d5c00302e6 0x8dc2d581910396) (w 0x6412545ab82e6 0x92e3f882370b56 0x5cc0c9873b08f6 0xc3ee45ab8882)))) (q (q (q (w 0x17261c583368b8f 0x172e1e280cd07ad 0x9e413045cd8632 0x1bbc23045cf84ee) (w 0x175e0f181e10bab 0x15ca2ecc0d301d5 0x133c1e545738cda 0x149c2b484148bb7)) (q (w 0xd2c1fa83c88bbb 0x177e00185010b8e 0x178606a823f04c9 0x101e20386e90791) (w 0xf2427080210cf5 0x51a33dc0030796 0xdd419b469784da 0x572354c3150dbe))) (q (q (w 0x143c0ae46bf8392 0x1c606380708d8f 0x1cb2366c0d31045 0x1bdc1ea46d38da6) (w 0x3400980148ddf 0x17e2394c5a90022 0x12241e583cf05fe 0x12d23a8c00309b6)) (q (w 0x13823adc1df03ce 0x49c3e2476b853a 0x98401b80da8eeb 0x1a43da40db84c6) (w 0x155419340698016 0x10cc1af842e8f1b 0x13ce00184f28f27 0x17e2004c0030011))))) (q (q (q (q (w 0xc28045f98006 0x13e600184f88a03 0x14a2250c0030941 0xc29545298006) (w 0x149600185248a57 0x13f227bc00309ed 0xc0de44fd8006 0x1ab600186ac837b)) (q (w 0x14b23ccc0030f51 0xc3c2452d8006 0x1d7e001875e8f0b 0x1d4a322c0030c89) (w 0xc41347538006 0x8ee001823a8f53 0x20b23dac0031061 0xc41a47bb8006))) (q (q (w 0x128428e817a8007 0x1f6625085288f8b 0x14123eec7bb0695 0x19603287ed89e6) (w 0x56c406c4a10a2d 0x209e1cc84b4903f 0x4c00680110b15 0x14041a5458b8cd2)) (q (w 0xb441588798905b 0x1a843574831859a 0x1b42357c2c10b5a 0x134423048358732) (w 0x1234356483984ca 0x138427284d909ae 0x92400f881e9077 0x2406c481f848e)))) (q (q (q (w 0x104c208855a81b3 0x102c060870c908b 0x212617b882c908f 0x1ccc1e480bf015a) (w 0x213e18d8315077a 0x214611b80d304c5 0x120424183b30979 0x114c015845490a7)) (q (w 0x19b2015c481069e 0x153c193445388ae 0x1ccc32b48558ab6 0x5cc0ca48578146) (w 0x8dc0b9826090b3 0x162c091877290b7 0x195c1ac834f06aa 0x12f41c5802b10a6))) (q (q (w 0x8bc39484810906 0x21761a7835906aa 0x65442fc1730c35 0x11a4325805d10c3) (w 0x1ca42f881f310ba 0xd3c1ac8355045e 0x5243d9861a90bb 0x7cc42e84b908aa)) (q (w 0x9ea3d9c5f10902 0xd641aa834f0d6a 0x30412886068d6b 0xbd432b86b50146) (w 0x12040c8814908b6 0x19b40f9885f0be2 0x217616c82d70be2 0x177a431c4831001)))))) (q (q (q (q (q (w 0x35c1ca83c90042 0x19dc34481730bc2 0x19e421683bd0cea 0x139c20786630c36) (w 0x195c431858b07fa 0xd641aa834f0906 0x19cc15d864108ee 0x21742f8866d0f66)) (q (w 0x1ece24586ac8cef 0x181c135885704ad 0x7cc0c8814902a2 0x186c0b986cd0b86) (w 0x17c4273840f0cc6 0x217633b84830576 0x5240a882530c0d 0x219630d81730322))) (q (q (w 0x2192433c1730d99 0x19dc42e82d705b2 0x1f6a33bc1f30be2 0x117425947db8626) (w 0x34c243882307b2 0x103c22a86630ae6 0x68430d858509ce 0x7cc13782d9034a)) (q (w 0xd5415d84810906 0x8ac339834f06b2 0x13b443141a18cee 0x121c25b839f0cd2) (w 0xd54114872903e6 0x8ac339834f06b2 0x195a16cc2bb0cee 0xa418745738cf2)))) (q (q (q (w 0x95c22a845b08da 0x2176240834f02ca 0x207c1cf848b096d 0x6e420f82870b16) (w 0x34c06a80d70b86 0x217430382370ae6 0x139c20786630c36 0x19041ac8355069e)) (q (w 0x6e6241866d030e 0x10b442ec3fd0cad 0xd641a783550b16 0x23400780fe90cb) (w 0x7140e18115022e 0x91a046c35906aa 0x9c0ad86070522 0x37406f853f002e))) (q (q (w 0x1ab4289823d011a 0x21942078411108a 0x1224245849d0936 0x190423b84b7096a) (w 0x13b42c5839f030e 0xd641aa87290372 0x5e331861b069e 0x4a4013c85d0869)) (q (w 0x162c1cf80170b0a 0x6e416b82db09da 0xd54114872903e6 0x8ac339834f06b2) (w 0xb6415d81a10cee 0x23618c8332802f 0x195a07fc5010f19 0x134c37f41a19056))))) (q (q (q (q (w 0xef432b41b984ca 0x68606481a085af 0x19c216cc0d507a9 0x13a425e4017802e) (w 0xb6e24084830772 0x114a1aac2310466 0xd6624082f505fa 0x20b2229c1250f49)) (q (w 0x10242ad458586ea 0x102627c83f787ee 0x70c33686a508a9 0xb2a2c5c481038a) (w 0x1ca61578677853e 0x1e3606987670dfd 0x195a3d2c2970c85 0xa7c31746df8dbe))) (q (q (w 0x117437f485d802e 0x12cc26684cb04ca 0x8b433984870e5a 0x7cc06981270b52) (w 0x219633880170c5e 0xbd433984bb0679 0x5243b68451090e 0x103c03f84e70362)) (q (w 0xf5c1ea864b0626 0x19c422084830e6a 0x21942e1826d05ae 0xabc42e81f305a2) (w 0x186c00b862f0b16 0xffc33442d78cc6 0x3e405183db0796 0x1d1c325807f01e2)))) (q (q (q (w 0xef416b80c904be 0x21942e1826d0cae 0x7cc42e82d10232 0x5c317861b0cc6) (w 0x7cc33b86710b16 0x20ea16bc0170c5e 0xc7c1f384150852 0xf141eb83d509aa)) (q (w 0x1904132817909f2 0x13f42b485250882 0x97c3d4485d88ee 0x5540ab885d01ae) (w 0xb4412382490562 0x7cc32084770596 0x18bc33882370f7e 0x5c3178299002e))) (q (q (w 0x11540a4881490bb 0x181c11b885d0cda 0x1204331861b05ae 0x195a16bc0170c5e) (w 0x5c3178299108e 0x12ec25b867290cb 0x1b5225dc1f30716 0x8b425e85a90716)) (q (w 0x5c31784810906 0x1b560b1853e897b 0x99a434c12505a1 0x214a435c74507a2) (w 0x109c25b485389d2 0x7041568252884f 0x1154188486d838a 0x142a188c481069e))))))) (q (q (q (q (q (q (w 0x1d1c336486f8012 0x1d1e24084550cc6 0x119400483190a15 0x99c13084d1047e) (w 0x186c3388641055e 0x1c9e18c87268a17 0x5cc0c881490e8d 0x19c42f881f30c36)) (q (w 0x1fb4031474785ae 0x99c09580d700c7 0x35c39847ed859e 0x73c16847318646) (w 0x13e403185250256 0x1fb415882b30e62 0x190423b86630bc2 0x18bc338808f03e6))) (q (q (w 0x195a3f6c01b002e 0x1fb430d48718dfa 0x1d1c0f98191032a 0x8cc16d86690be2) (w 0x70c0e082d70462 0x17c4338885f002e 0x15c28542d785ae 0x186c0b98859009e)) (q (w 0x1c9a02bc67103e6 0x198c30d82db82e6 0x142e24184e7081e 0x15c3a3c12b059d) (w 0x18bc0f9850b055e 0x64202bc671002e 0x186c0b988590fda 0x70c0e0823103e6)))) (q (q (q (w 0x15c00b81870ce2 0x1fb6143886880af 0x186c42e860704a6 0x7cc236866d0cc6) (w 0x15c2f881a50346 0x217600b862f05ae 0x103c33183190dbd 0x1b7e338848309ce)) (q (w 0x1ab421684110cc5 0x74c24484db051a 0x209c24d84b7093a 0x16a411686730732) (w 0xabc16582cf025a 0x11dc42e864b0dbe 0x5c31781f30c82 0x15e02b85f10ce2))) (q (q (w 0x13c2116c1250c5d 0x5c21280570972 0x144c292405785ae 0x137242ec1590dbf) (w 0xc1442fc4d707ea 0xe842b185430a4e 0x12dc011835d0f86 0x190423b844f089a)) (q (w 0x121c338844103e6 0xcac236866d060b 0xa412b43a1811e 0x116c187848108b6) (w 0xcd2014c481069e 0xbd418c816901ce 0x120422d86630c36 0x684078430f8ce2))))) (q (q (q (q (w 0x28c0b4861a8343 0x170c33183190342 0xa641688119061e 0x192c23880290c0e) (w 0x69c0d181a50742 0x12e433982350466 0x18bc0f981c30382 0x15c16b8671002e)) (q (w 0x7cc02f88608053 0x7cc33b41a38ce2 0x69e00b862f034b 0x120c16bc2af1001) (w 0x5cc3c38260861f 0x5cc43588668743 0xc3c33186710c36 0xf2c0648810889b))) (q (q (w 0x103c32b83bd0cf2 0x1ec0a084a307de 0x11342e1813b07b6 0x8c411984730cc6) (w 0x5c0e181c10be2 0xc3c0d2444d8cda 0xa40d2c0170c5e 0x65a014c0570cd2)) (q (w 0x11a4336405780be 0x6740c144a38c96 0x66422a419d807e 0x150e0148481033e) (w 0x1632226c4e90899 0x60a2b1c4910a56 0xc4c2c9823100d2 0xd3c0e084450e8a)))) (q (q (q (w 0x6740b58671002e 0x1a61d981c30052 0x60e0cf819908ad 0x8c633183190c95) (w 0x13a40d2434f87b6 0x70c0e081870466 0x150c2f841a5802e 0xcfa0d2c66d034a)) (q (w 0x8d411983b5033e 0x67400b81c100d2 0x19c43a283130386 0x198a034c02902d6) (w 0x1a411845438632 0x5ac0d28745069e 0xf7c0d2c6710052 0x60c18683108f0f))) (q (q (w 0xd5401484810332 0x1e1c00b81c30382 0x67c2348232861b 0xa400b81c30382) (w 0xc363c3830d0623 0x7040cf844d0465 0xd5600b80290386 0x19cc11a808f0609)) (q (w 0xc34336835510a6 0x70c0e087870656 0x1d12047c0170cd2 0xa40b580690462) (w 0x1a604786690ce2 0x1a4047c02b0cd9 0xbd405d87a48463 0x8cc2c581830c0e)))))) (q (q (q (q (q (w 0x70c0e0823110a6 0xa400b862f0902 0x19a40d285c30cae 0x192a0c1c0690cda) (w 0x67c18885f10346 0x170c034866d0306 0x1a60148669034a 0x12e40d382af0a15)) (q (w 0x7040cf85f10466 0x192c00b80290386 0x52412341838ce2 0xae0c1802a8347) (w 0x171c23283210da1 0x2bc1b284c909ae 0x20bc27084e50042 0x190423b82990e1a))) (q (q (w 0x1114338802902d6 0x5c317802b0656 0x60e034865707fa 0x162c2f886c908a9) (w 0xa40b581f30902 0x60c30341a5888a 0xae0158311034a 0x12ec33983fd0979)) (q (w 0x1a432b81f3096e 0x127435641838716 0x18bc0928068834b 0xcf41c58773002e) (w 0x114417a83590c96 0x110432b81c3033a 0x19b403487450626 0x67c0b586710056)))) (q (q (q (w 0xcf20d3c0290332 0x67417a844b0306 0x19b43a283130386 0x67c0b586710056) (w 0x69c32b86b50052 0x219430382510146 0x60e014819b0332 0x60c32583fd0fc9)) (q (w 0x19b432b82510146 0x219430380690056 0x1fb401481990336 0x5c317806903e6) (w 0x66600b822c8307 0xb3c0f482770ac5 0x12a40a6819905a2 0x60c2f882330322))) (q (q (w 0x7cc23b81c30382 0x1a43a2874106f6 0xac33680170c5e 0x5e014816b0ce2) (w 0x1db2014c3fd0dcd 0x3941ec402b890e 0xcda034c3990632 0xe2c2d4805b0a86)) (q (w 0x34c33f40e58c96 0xaec273840f0cc6 0x120c25f846f0c96 0x186c33880170902) (w 0x34c10b418389d6 0x16a402c812901da 0x142a0ccc469076e 0x130c0cc864b0576))))) (q (q (q (q (w 0x12042418017097e 0x13ac30d81830be2 0xee407241838ce2 0x60c33483b301cb) (w 0x120c27584c30ce2 0x19120c1c0170902 0x1914292419980aa 0x6761fe872e8337)) (q (w 0x18ba0cfc239048d 0x60e33985c30306 0x120c260838b004d 0x4ac33980170902) (w 0x195a0d3c5c30306 0xa62e181830052 0x1f1c3f487e108a1 0x11dc1fe82fd0eca))) (q (q (w 0x195c17c812b0c82 0x11ac33684410f22 0x7060958673030e 0x198c116c0d30c35) (w 0x7042f8805f01da 0x170c09581a70052 0x190a014c6710306 0x12820d3c0bb05fa)) (q (w 0xfd41d141c18f3a 0x15f2119c2fd0463 0x13a4334423589ee 0xa633980290473) (w 0x19a413bc12b004d 0x13041c582f98766 0x5c240848308de 0x8b410b43058c96)))) (q (q (q (w 0x85a116c12b01da 0x1e041f9842f0822 0x157c3c8822d00b2 0x1304234866d0882) (w 0x11dc24182770716 0x19cc00b86410902 0x17c4338812b0c96 0x1142116c673060a)) (q (w 0x1d120a9c1530606 0x8e213bc1750646 0x170c3398029045a 0xee42d440298306) (w 0x49e09581270cd2 0x130c1c582f90c95 0x8b600b84810906 0x16a4104830f059d))) (q (q (w 0x120c26181270772 0x156a11cc0170902 0x10cc1f9840106f2 0x13e411c8669086a) (w 0x3bc01c809f0042 0x1e7c02f833901da 0xe2c3208477045a 0x120424184c3024e)) (q (w 0x11bc072422d802e 0x130c11685f10ce2 0x12042418017097e 0x9c33440e58ce6) (w 0x130c1c5812701ca 0x5c24084830052 0x9e2e181830ce6 0x14aa014c0090a5d))))))))) (q (q (q (q (q (q (q (q (w 0xed421c40e583ce 0x14940b884f8824f 0x8b610582ca8307 0x186c11cc0d30cf1) (w 0x177a17cc5c30cc6 0xc8c18c80530bc2 0x19c437f885902e6 0xef432084770c36)) (q (w 0x121c25a837f060b 0x9c2f885c30912 0xc341ba8304861b 0x17c42e18489090e) (w 0xbe633182f9004e 0xc1627682bb10c5 0x17c417c820b0c5e 0x219c33842f9804e))) (q (q (w 0x19c2186c6630c36 0xc86133831182e6 0x170a17cc2f90cad 0x1372186c5f1061a) (w 0x195a1aac4d707c6 0x10542b485270a06 0x12dc1aa864108ee 0x9c17c84b306fe)) (q (w 0xc8217cc669061a 0xd6630d832181a6 0x198c30d82af0641 0x82c31784ed09ce) (w 0x19a4186840f05f2 0x170c2f880270906 0x19e4071868885f3 0x10cc1f986c08643)))) (q (q (q (w 0x344280437b885e 0x74429440cd819a 0x1b0423084b703d2 0x128428084d1047a) (w 0x12c0c885e104ca 0x34c42c817300a6 0x198c30d86710822 0x17c42e1864108ee)) (q (w 0xed6186802705f2 0x170c1da83590cc5 0xa4426f43b58be2 0x1004356444d89b2) (w 0x994266823d09c2 0x186c33880d302e6 0x104c20883590ebe 0xc34331864108ee))) (q (q (w 0xed410581f90406 0x9c2e185f105f2 0x186c069857285f3 0x1dea186c6630b86) (w 0x116a1acc44105fa 0xb2a1dac66d0d4a 0x6e225cc29d040e 0x12ee06980350066)) (q (w 0xe54201c4030869 0x190423b85dc897b 0x121c17a83b48a87 0x70c1f183550746) (w 0xc3417c8481038a 0x133425343b5804e 0x150c2b484070012 0x1bfc1bc8641082a))))) (q (q (q (q (w 0x2e4054830d077a 0x186c39183b50b86 0xed63038663077a 0xdfc3c682c70969) (w 0x12da2afc37506f2 0xb1416384e506be 0xdfc38e45638912 0x150e2a1867106f2)) (q (w 0x162e143872d0d49 0x1ed21dac3b50cad 0x19c42a1817909ae 0x5a41328563014e) (w 0x8dc06988510abe 0x190423b82990c36 0x9c2e18663061a 0xd7c258455f876a))) (q (q (w 0x139a2b1c48909ba 0x186c42882af09da 0x103c241855f0c5e 0x170c3318669061a) (w 0x68c0d5455f876a 0x13b431782730532 0xabc0b5804709ce 0x34c428826501da)) (q (w 0x90c2af861b046e 0x5c2418663076a 0xc3420782f90b86 0x158c35641a38cd2) (w 0x10a427d82dc84e7 0x162c12b43b58232 0xed407480a304aa 0x170c00b81c50386)))) (q (q (q (w 0x103c27384f104d2 0x9c2548483061a 0x71617c81a3084a 0x149c36084890961) (w 0x117415a85390a7a 0x136413286ff03ca 0xb040e284cd0996 0xabc27384f10ce2)) (q (w 0x12a432084770906 0x104c0138425081e 0x68c30d80d30822 0x9ca17cc5c3061a) (w 0x18bc22e81770dc6 0x71411e82bb0ce2 0x1e34405826304ce 0x104430d80d305f2))) (q (q (w 0xc3432084770826 0x71601385c30346 0x198a139c77f0cad 0x29c3da41c5838a) (w 0x11dc38a875f02d2 0x139c27882c10c82 0x79420984250952 0x34c11b826502f2)) (q (w 0xabc338861b0cc6 0x181c241830d081e 0x68c01385c3038a 0x13f4200838885f3) (w 0x136415a85390a4e 0x104413281e505f2 0xb0411b80d30826 0x139c278861b0cc6)))))) (q (q (q (q (q (w 0x190423b8483055e 0x1094186840f0952 0x181c01385c30346 0x21443314027838a) (w 0x71430380270c36 0xef420340278b86 0xcdc18c86708347 0x11d41ac808e838b)) (q (w 0x19cc32b864b0ce2 0x9c1ed808f89d2 0x19c418c83a085f3 0xbe4186c61b061e) (w 0x9c1ed864b0be2 0x19cc1c587ce85f3 0x19b417e85910672 0x1cc2d4853f0aae))) (q (q (w 0x120c023806b00f2 0xc3e01380170902 0x19c21dac133004d 0x9b418781a1069e) (w 0x195c42b83b505f2 0x18bc01383db0c96 0x192c047830c8343 0x2164338408f8be2)) (q (w 0x23c03d85a90412 0x186c3178027008e 0x4cc079408f8be2 0x23e42b8027011e) (w 0x19ec0d183f50a85 0x99415882b3099a 0x5cc19185e104ce 0xef433c882b0ce2)))) (q (q (q (w 0x3242f8864108ee 0x186c317808f0cae 0x195a047c6690342 0x3ec0a2864b061e) (w 0x215c1da808f04da 0x18bc33480270342 0x9ac27686b0811f 0x19a40138017011e)) (q (w 0x18bc14c8846811f 0xc1432b808f0c0e 0x16a2047c6630cd2 0xe2c1db8433025a) (w 0x120c23784c1011e 0x17820d0c0170902 0xbe6338800302e6 0xc160478125092d))) (q (q (w 0x195a186c5f10416 0x494047430f9066 0xed60928434869f 0x18c143812d1061) (w 0x52400d82590942 0x1c9c42c85e10322 0x19c420781730e62 0x190423b848309ce)) (q (w 0x23c30d802701c2 0x19cc278820b0e52 0x23c3178857084a 0x11dc096830e84b3) (w 0x21c4254808f0c82 0x7443ec430f811e 0x21640c884e50036 0x190423b82c70852))))) (q (q (q (q (w 0x5cc15982b1011e 0xd8427242c78ce2 0x20c429a8401086a 0x5cc39885e1058e) (w 0xc3c20984110ce2 0x23c30d864108ee 0xb1c40c808e858f 0x21b2163c29f0be2)) (q (w 0x200c06e80df0daa 0x215c168820f0b52 0xc3e013826d0c5e 0x944336814904e5) (w 0xd3c18782870ff6 0x96442b85f104da 0x18bc30380270ce6 0x6140d54259811e))) (q (q (w 0x37406f853f02c6 0x5c0e180791006 0x192a0e1c02704da 0x23c21981a10736) (w 0xc3e200839684e7 0x8141cbc2b10d59 0x11dc16882cd03c2 0xb3a102c61b0c82)) (q (w 0xa7429581fb0566 0xc3c1a58205051a 0x16a413984130822 0xb1c42b834f0386) (w 0x190423b862f04b2 0x70e303861b011e 0xe64078807b0c95 0x215c377842d0192)))) (q (q (q (w 0xaec16e8405050e 0x9c1358131002e 0x7ee04786070386 0x984102c1e90969) (w 0x10ac356875b03f2 0x48c2d481fb0826 0x1dbc30d864108ee 0x1334272848b0912)) (q (w 0x23c20284e109ae 0x5c15d82dd050e 0x70c013826b0262 0x118433841fb8c0e) (w 0x104c25586ad02da 0x135c0fd842f086a 0x1384244848b0992 0xa1c20284e50ede))) (q (q (w 0x11dc15d813105ba 0x9ac30d80170c82 0x23c30381c3004e 0x7ec275867283f7) (w 0x9c13580170d62 0xe1a0fdc6070386 0xf5c26b884f0826 0x19cc27084e507aa)) (q (w 0x1a5c27582870192 0xaec09886b105ba 0x9ac00b864108ee 0x195c1fe83bd0792) (w 0x840478027084a 0xef41fe86890792 0x215c0fd85f10cae 0x70e04786070386))))))) (q (q (q (q (q (q (w 0x7ee339862f061a 0x208c12cc0d709f1 0xe7c03142738bc2 0x3843208827096a) (w 0x23a163c08f004e 0x1e0c270430d880a 0x35c280830d085a 0x190423b85e11046)) (q (w 0x53c188830d811e 0x70c30d8237048e 0x6440a782c6861f 0x7e40f480d7032a) (w 0xc443af85e11046 0xb1e30d81c308ee 0xc460e182a5061d 0x7a41a7c75f0f69))) (q (q (w 0xf4423284670992 0x5cc39885e104ca 0x10a41c4867110b6 0x190423b83110826) (w 0x23c30d81c3046e 0xb1c340852a8623 0xe441a582910546 0x10cc3c9830f07e6)) (q (w 0x8dc3208477085e 0xb1e04781c30c36 0x13240f48715069d 0x9941e8846508ce) (w 0x216c0b987310bc2 0xc4416384130ce2 0x11dc33981fb0582 0x70c2f882370c82)))) (q (q (q (w 0x128a0fdc61b011e 0x19c4123850b02a2 0x13ac3aa84bf050e 0x120424182bb0262) (w 0x17c411b8027002e 0x7ee0fd861b0386 0x11dc15882b305f1 0x62436c42c78c82)) (q (w 0x5440a582c70596 0xa6411b8247029e 0x186c2f881fb0c5e 0x97c2b941fb8386) (w 0x81c18242c78c36 0xacc16382730a4a 0x7c32084770562 0x186c11b8249048e))) (q (q (w 0x9ce04788190386 0x14bc0e4812d0429 0x97c00482cb059a 0x1c9c0bc867f01aa) (w 0x68432586710f7e 0x91c00f82730ce6 0x186c11b86410492 0x23c0fd81870386)) (q (w 0x7120d0c1c3052e 0x1fc2d4864b073e 0x5ac0d5804700f2 0x18bc1378017061a) (w 0x5240fd80270342 0x23c1248247003e 0x7160e1861b046e 0x9ce01380170d61))))) (q (q (q (q (w 0x13ac33982a50389 0x684317826f04e6 0x6860fd81c3004e 0x139a0e2c1790e61) (w 0x109424182af09e2 0x206404781a1081e 0x56a139c08f0c5e 0x149420085131076)) (q (w 0x23c32084770d5a 0xe2421482d0858f 0xac415982c70392 0x85217cc08f046e) (w 0x4b406b80d50052 0x1b6413181df0392 0x12a417c82cb059a 0x924123801f04e6))) (q (q (w 0x70c30d82370c82 0x104420981fb030e 0xa64047862f0342 0xda2014c1c30c5e) (w 0x137c270815b0a32 0x1182096c6410e5a 0xb1c10ac1e503d2 0x61c09684c909b2)) (q (w 0x13ac33984110826 0x120c207867109ce 0xa1c1248247003e 0x5c0d0813105ba) (w 0x9c014826f0576 0x186c11b808f03f6 0x109c1c442738386 0xb1a17cc1d10392)))) (q (q (q (w 0x9cc26c826102ee 0x91c00f82f9025a 0xa1c33986710492 0x4c427382dd09d6) (w 0x104401482bb04de 0x61c0d0840f0826 0x186c0e1823703f6 0x23c01380170906)) (q (w 0x1b640c48246802f 0x1382013c2370596 0x92c0c9402987fa 0x1142047c1510882) (w 0x1b943f284cf048a 0x5e00b8662825b 0xc9c01a803b0329 0xdfc1ba84b48343))) (q (q (w 0x65a0fdc5dd0387 0x40c165424b8046 0xa7c38c4273859e 0xbe61bc83d6858f) (w 0xd2c18383e30745 0xf9426a43058a92 0xc3e1fa87a6861b 0x15541a58233064d)) (q (w 0x11ec41642338a02 0xc460b9873b0bc2 0x5f21a7c2b30ea5 0xda60c9819703be) (w 0x104c07480cd07e1 0xe8e1de83cb0852 0xad21e8c03b0325 0x5f21f2c4fd0a72)))))) (q (q (q (q (q (w 0x1afc0ae8195036e 0xd0c20a417d86d2 0xd7421a4369868a 0x146c28b817c87e3) (w 0x64a1fac0090942 0x145c0b988590d7e 0x652200c4a101fe 0x171a213c1930d7e)) (q (w 0x3ba22ec01d065e 0xf2c1d18429003a 0x12da1d1c3bd079a 0x12841204475841e) (w 0x11de09584348483 0x5f21d1c0b50745 0x110c1ad850f0a3e 0x120e0ae81908903))) (q (q (w 0x125e17f83151059 0x642251c3db0d89 0x102225fc525029a 0x643d14409817e) (w 0x6400f81968983 0x1fc405f80d889e3 0xf4c01c84fb813e 0x1352285c679077a)) (q (w 0x149223ec47f08fa 0x7340cb451f83ee 0x8417e83f48a5f 0x24e049806287eb) (w 0x1d3229fc7f101b1 0x7e42924543877a 0x80428f45498406 0x77c03181928403)))) (q (q (q (w 0x1fc427c85250402 0x67e148819e8a3f 0xfd618c832f07e9 0xa4e26c829309c5) (w 0x14fa049c0930329 0x2104285453f813e 0x1fc4049450b8e66 0x125c284830c8127)) (q (w 0xf2c1e6815106c6 0xef411b847d0d56 0x5b4292430d8632 0xd8c2e3447d8322) (w 0x11f2284c3cb079a 0x53c355447d8a3e 0xc34284455f8186 0x157c25083bd0ade))) (q (q (w 0xf241b284e4861b 0xfde27c83f70bbe 0x3543f880c10619 0x135c427430d81ae) (w 0x1b942b284088a13 0x9fc26a440985fa 0x404271427f84c2 0xc440c884d70896)) (q (w 0xc461e980ff02e6 0x112c0b682930a49 0x158e0cb8195029a 0x4c4301826b01e1) (w 0x158c02385bf0adf 0xc441a3831f0c56 0x13e405183d30192 0x1fc433c80d701aa))))) (q (q (q (q (w 0xef420583c90ab2 0x98413e810c8623 0x244100823d0b9e 0x3fc200817300c6) (w 0xf1c2e3834306ce 0x402048c7f109f2 0x102c1de830f09ae 0x5cc15384828203)) (q (w 0x2441a181a107ee 0x1514080884f0b8e 0xc34399840b0792 0x14042aa83bd07a6) (w 0x1fc406a84a10a2e 0x142c33c80d71082 0xef418a84088123 0xacc15884be821b))) (q (q (w 0x13e4188827304be 0x35c2058545021a 0xf4c33c80d50fe2 0x133426e427d877a) (w 0x112c1a3c2610623 0x14b428f816d03c2 0x1e3c2a482010f32 0xf242a2876f04fa)) (q (w 0x1284048810d0816 0x35442087f109f2 0xf4c186873301ae 0x2462858679077a) (w 0x242086c4ed101d 0x942048c733017e 0xc6c24b420184d6 0xf6c3f5427d85ee)))) (q (q (q (w 0xd9e01a83d0861b 0xf5c01b80310325 0xd9425b436786ce 0xf5a1e8c6c10696) (w 0x1e643d643f781aa 0x1b4429a86ad009e 0x15f40fa84f68803 0xc401b8329032a)) (q (w 0xdd41bf83d71026 0x1392200c40106f2 0xd942004245848a 0xef431e830f09ca) (w 0x10263f885dc8803 0x5f225fc17308cd 0x5f61eb8735065e 0x109c18385470a2d))) (q (q (w 0xf5c0188037066e 0x142e000837906ea 0x13c213803707ad 0x14d436885170636) (w 0x5f2000c0010a16 0x5f604f85170a3a 0xef406c83f507ad 0x171c1fac0210fe2)) (q (w 0x14d40be83f48a2f 0xef401082f70002 0x843f886d10fe2 0x14761ae83b482fb) (w 0x64a28fc0d50ec1 0x17842808023003a 0x4f40ea82e08a5b 0x109a2b1c01704d6)))))))) (q (q (q (q (q (q (q (w 0x162e0b88573806a 0x35c0b8857307ad 0x12da2b9c5110012 0x5cc19345918416) (w 0x15042c5852d0a96 0xd2418283070a32 0x4bc0794305868a 0xd262dd83dd0b4a)) (q (w 0x71a15bc017056d 0x5c17841c7802e 0x152e00b86f485e3 0x1c7a0ebc01703ad) (w 0x5c006458b802e 0x169600b8720801b 0x4210dc0170435 0x5c0094011802e))) (q (q (w 0x75600b81d48027 0x89a09ac0170269 0x5c0034227802e 0x16a600b86a6800f) (w 0x9fa00bc0170b2d 0x1e5426a427f847a 0x13440f482608b2f 0x5cc25f84650922)) (q (w 0x173e09184348b87 0x140409283f10695 0x147a1f8c0210fe2 0x14040b680a10b2e) (w 0x14b629e80210a5a 0xd2c42285370002 0x10d229bc4110826 0xd741b284e50206)))) (q (q (q (w 0xef429b83c70a7b 0x15143f885430122 0x14f40be4537878e 0x150c42085450a6e) (w 0xf1c04884110826 0x5760e8815c8a6f 0x14de1de85371035 0x110c26a82790a41)) (q (w 0xc3c0ae850f0a2a 0x15140be83e706aa 0x1401083c71082 0x2442a1850b06ce) (w 0xcbc2404005877a 0x27c05083d709aa 0x150c42083bd07ea 0x110c26a42798042))) (q (q (w 0x177c18380a10a82 0xef40be83e704f2 0x21043f885430122 0xbe2050c0050042) (w 0x24400280a10a7e 0xef442080210c32 0x2860188426800b 0x1afc0d083d7006e)) (q (w 0xc9c1eb417d86ce 0x14442a8817d0a7e 0xbdc20a85690ad6 0xef40028343068a) (w 0x842a180911082 0x9e613585b0800b 0x12da002c5370009 0xbe6258849f03f2))))) (q (q (q (q (w 0x161de80050fdd 0x41eb831b0609 0x150c04883bd01ae 0x74c19443078fe2) (w 0xfd626e830f0637 0x64221ec1370879 0xfd42a482f902ba 0x150c12e84270662)) (q (w 0x97611e809107ce 0xa9c27181d10a5d 0x1174213816d0a52 0x135411e825d07ae) (w 0xd6c1a5850f07ce 0x13cc25085c70b06 0x244183850109f2 0x1fc42a185730b0e))) (q (q (w 0x13b421e425d877a 0x15bc2e2859507be 0x152217cc3490c56 0x17417c81c30ede) (w 0x32419586a9008e 0x142c1eb84f90b8e 0xef4056825d06f2 0x103c42087f10a86)) (q (w 0x1429b80a30122 0xf1c2a28021078e 0x15440be852c84bb 0x15ac2b8851105de) (w 0xbdc01084150ad2 0xef412e8343068a 0x14dc3f885430122 0x7b42a54005800a)))) (q (q (q (w 0x9ac09e856305ca 0x9ac36b417d89da 0x1704302862d09c6 0x1fba12ec47908fe) (w 0x1da2002c3bd000a 0xc6c27042ef89b2 0x159c37584c909ba 0x1cd418c804f0afa)) (q (w 0xd2c36885230a02 0xbe608184e4809f 0x1fc4056853d009d 0xff404884110826) (w 0x13e1de881b0042 0xc1e0a481f30321 0x13a18dc25105ba 0x150c42083fd04ba))) (q (q (w 0xc3a027c0050146 0x210413c831b050e 0x145a13cc1310576 0x2442ee827902ea) (w 0x28c42087f10a86 0x102c1e480bf015a 0x2841eb4279877a 0x1444004832302ea)) (q (w 0xd1413c85b08143 0x2842b48091082a 0x21043f880ad017e 0x16ea050c3bd0a86) (w 0xf5a0bac131026e 0xd0c1bc850b0a7e 0x14050860a84f3 0x102c1e48279009e)))))) (q (q (q (q (q (w 0x21040488543017e 0x2862a185f5077a 0x7540bec17d09cd 0x98424e82b484f3) (w 0xdfc26885c30ede 0xc6e0b984bf08ca 0xde418c83050829 0x15a429c804f0636)) (q (w 0xf2404885730b0e 0x150c3f884c10816 0x28400281730bc2 0x102c12e4005877a) (w 0x28c2a18841000a 0x1fa420040058e66 0x2b4092829f07e2 0x24420884130fe2))) (q (q (w 0x8400283fd0a8a 0x145a027c3bd1036 0xc3c27283650002 0x102c14f86190792) (w 0x2441de80ad017e 0x1442087f10a86 0x9cc12f81908003 0xf5c287879902ba)) (q (w 0x129c1bc84f30942 0x13942b484cd082a 0xa7c2b9830f09c2 0x2b405f840b0ede) (w 0x1fc42a18091077a 0x6000804f000a 0x4002c40b0a89 0x13e15985288003)))) (q (q (q (w 0x1e02000c0010e65 0xf5a050c1f903ee 0x2840d081950062 0x13940b78103086a) (w 0xd9c0a6844b0d5a 0x21142a784f904ee 0x1dbc3f884130822 0x5be39284e48143)) (q (w 0x13520d0c4870ba2 0x112c22383670482 0x185a0fbc3e706aa 0xde41eb853f04ee) (w 0x150c05081f70bba 0x2b404888410fe2 0x43728559017e 0xf2c3b783bd0792))) (q (q (w 0x286002840b077a 0x111c24782ef08f9 0x11f20fbc7f109f2 0x138a120c7f109f2) (w 0x113c12084c9054e 0x7de1b381f70526 0x156422583550ab5 0x7dc3f884f90122)) (q (w 0xf2439180ad017e 0xef4420840b0dca 0x1392120c0a10002 0x7841a3425d8816) (w 0x97408181090126 0x5b412083750702 0x2443f884f90a4a 0x112c22482ef029a))))) (q (q (q (q (w 0x1c8c05680bf03ee 0xef41e488410dca 0x24600080a10816 0x112c0488311094d) (w 0xf2405680bf03ee 0xef420587230dca 0x1400080a11082 0x442085ac8003)) (q (w 0x13940e781588123 0x1d72049c4870efe 0x12942a540a1877a 0x171427584e70d5e) (w 0xc042ad85130126 0x16cc15d881b0606 0x10443f883a30486 0x103c00083bd0826))) (q (q (w 0x4262a582e08207 0xb9417082a90b51 0x5d40acc2bb09da 0x7de35085b30b76) (w 0x90627684eb0cd5 0x408180a103ed 0x144c04940a18122 0x9de25387dc8207)) (q (w 0x206c42682370602 0xa4e3f883bd0b5e 0x1d741de874d0b5d 0x16ca050c0a1077a) (w 0x17ca177c5f70fbe 0xc0400388450206 0xef440d81310606 0xc1612187f10002)))) (q (q (q (w 0x77424784d90a55 0xa1c2a584e509c2 0x37c2bc816304a2 0xc6e098869701ba) (w 0xc6c1a1c4eb0ff9 0xef440d83010696 0x434884250fe2 0xc0408188448637)) (q (w 0x28c18d83c90606 0x104c12187f1077a 0x434883050822 0x5f2081c6890142) (w 0x7562f781d509da 0x5f2182c0070cd5 0x5d412083050576 0x40c38881a101c2))) (q (q (w 0x103c00083bd0d22 0x3042f141038142 0x129a182c00102fb 0x13e430e831b846e) (w 0xc0c18080af108a 0xef4275881b0c12 0x30430443458fe2 0xd141a4c7fd068f)) (q (w 0x1dfc1228092868b 0x21142898093890e 0xd141e483030602 0x1fc400083bd060a) (w 0x9da122c1030142 0x143434f82370ab2 0x1fc400083bd048a 0x104420980a101c2))))))) (q (q (q (q (q (w 0x9041a442458d12 0x17741ba87768483 0xc0413bc48706aa 0x5f412087f10792) (w 0x9140818001077a 0xc342f941038142 0x13b437282770bd2 0xef413785ef0ab2)) (q (w 0x5d43f8840f0002 0x40c1e5417581c2 0x2841de824502ea 0xc4c06b83d68207) (w 0xe2c056833d09f2 0x1fc41de8119086a 0x5d600085e700fe 0x76c1d583b70105))) (q (q (w 0x58c016833d04a2 0x37c1eb85770626 0x5d434b80c901ba 0x10941de86910c16) (w 0x179c237807f0146 0x3042fb402d8002 0x24c318802d0107 0xc0436e88450a26)) (q (w 0x206c42682f50606 0x2843f88445077a 0x1b94310402d8002 0x179c1de8691028a) (w 0x28c04181330002 0x40c01683cb0c4e 0x1eea016c0a1077a 0x1c440ea40938636)))) (q (q (q (w 0x41de85ef027a 0x13b409e82788143 0x58e15582b68207 0xb820bac2e505ce) (w 0x864110854b056e 0xc4c38b417582ea 0xf6c03f859301ee 0x75605a85c481ef)) (q (w 0xba421a86391069 0x841c382f88483 0x39c13e8336848b 0x16f213bc2e90152) (w 0x91413b827983b2 0x24413482410856 0x8405184110826 0x116213bc3bd1036))) (q (q (w 0x16f213ec16508d6 0x9dc0ea827d016a 0x2441de881b05ea 0x75601683bd0796) (w 0x9e213bc0b503ed 0x413b427984d2 0xef41e581d50122 0x75406085ae83ab)) (q (w 0xb9c11082b683ab 0x2d40ea422185c2 0x9de24a845483ab 0x7561de81d50795) (w 0x3d4064884f07ad 0x904122832b07ba 0x104409880070be6 0x1a4405084250826))))) (q (q (w 0x8405187f1081e 0xef400083cb0792 0x41de83cb02fa 0x19ba050c1d5005a) (w 0x9120bec26f03b2 0xf5c1e487f1109e 0x46434b83bd0192 0x10441e480210482)) (q (w 0x28c1de84250826 0xf2417a855c83b3 0x199c0b287ff050e 0x28c08183bd03b2) (w 0x81c40f04de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5839167529),(1,1182075622925584638699248678375628351238979588),(2,876629),(3,1085473625417883808),(4,1769950938648330244),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(11,7121289990348714901657),(18,8412544059460069523593),(19,2398355985748178935849),(20,67076719550524),(21,62129320009764),(22,32040260889983110433382464),(30,7969822190145161560199),(39,122105418783589787358388268),(43,328789163828871193),(49,178283313818643190094904737796),(50,178283314408939000453610389508),(52,34155954870293305093595161),(56,65288783476248604302254213),(58,65289410679069454651039877),(65,864790090206412821),(68,7674638264415596716168),(70,463918595744276548),(71,32040334703960659788636198),(72,92369177993301),(73,1012661249408333507039676768277),(80,477895633959718236710798794816),(102,15089828501747556081668),(108,19949268380100378662846468),(109,84023517582450822507331602),(114,15089936610131060293671),(123,4888617848253042591941692907774034),(127,252563344724350999821138575364),(128,423388398591057941),(129,2152268304174900792037939919686572653597597717),(132,77378373754333815486398624),(134,1013430876397641888),(136,869279400746729614),(137,67103426629303556386209934),(147,68010268698602296885641361),(150,30528771529025054283636789),(154,1153027619828441233),(160,77380144799410671112683673),(161,9445818460806728720560),(162,68009493773195773224362132),(163,67706635061434667123261588),(169,454917444138770437),(172,8301904129064598577312),(173,10773348923201055662084),(174,10773389486384832880644),(177,106115691421877),(180,32989040254996),(183,6789217052028778020901),(186,9445602261634590777504),(189,10847144907794660253702),(190,594269556206261484951715053668),(193,17613609726801645310645872814238875652),(204,119988581118654520838250505),(205,2150098843603716468584700197396484),(206,6789217026189516513353),(207,3959857188),(208,6789217052029113639004),(209,67076048461901),(210,18777597050402363529304283675741339692),(211,3726625148993857298457),(220,3210048751038498021398),(221,436884902009765913),(222,1806001728584532012),(224,122407539720160235898421252),(225,62128782958640),(226,56630687752199),(227,12483674284),(234,477890798256439778194099970112),(235,77380144857964065150599372),(248,16108085391),(251,54710129021658808197644312),(253,279806488954918483400289959984),(256,7121289988698641997972),(258,508950742586228783),(266,56631426015279),(267,1026874047126118425),(269,106115355779217),(272,9445602263833815359648),(275,132504104681649),(278,508942496182009897),(280,6107603012),(281,144296673280158009538205291932824920702980),(282,1643872141999194156),(284,423386199433338905),(285,2150098844208105591415719610859524),(288,153825244147689484162164352089356153126916),(290,279802257493112332223923888149),(293,310774765319159813),(300,119989097627488584571437060),(302,7248453692),(313,35738289045525),(315,1085495068914458788),(316,58337349278952450379513880),(317,119860593524822),(318,1085493417432490153),(319,441397847418920998),(321,119859452272786),(322,67706635020898421984886929),(329,245028561665181118289999532886883964477464),(347,12953575596),(355,8187977793),(363,140753462108223),(364,423386199232012307),(365,3800452665382795665449),(375,58035080853966462424596544),(376,77379554463061318557016224),(377,13826064583),(387,97317852356646),(388,11953940565911115702276),(391,6107603004),(392,7248511027),(397,391858251249393671),(400,3468402264857574121497),(402,12027664488512367419398),(403,12027736546106405347334),(404,13429734148748914294828),(416,72846340934460285912645768),(417,1085473625417785497),(419,1080962874132307989),(421,15053020595190753755202),(422,112709740839044),(423,144296838723723621970916029299435128274948),(424,113809252466820),(426,7248535643),(427,120406322233476),(428,508963389520388169),(436,192420978090061),(437,9445818464106941358256),(439,125359158239381),(440,77380144857964063808397509),(445,123314603042287727302688800),(450,140751515803838),(452,50581092057133),(459,17614096554156082120668585983660638252),(464,463909248687333417),(467,65289115463598735545761925),(474,53332488618049),(488,8275502924778873322417430557376560),(498,3910998008641085620268),(500,463901000940683272),(501,8560158544446727987336),(507,391858252256043027),(509,1823994134646661126),(513,53331683287072),(515,67075914219597),(516,3911142141423495266380),(523,32040039506532928642973762),(529,140753663287486),(531,88255274414892394825711620),(536,436900847076114449),(543,84122774044758),(550,7248240693),(553,6510092336),(561,132504104698001),(570,508966136890007569),(571,436899746759057433),(577,722987208006830026910370938884),(584,1648379043718479918),(587,144294679154210597108698960016868626284550),(592,1823994134176776196),(593,8301940140817106763921),(595,391858251249369095),(604,62126769553453),(605,391843405828792327),(606,62128917159968),(607,495452588557656105),(608,22542538678277),(611,77380144830940816776732848),(632,26391030702085),(633,1751936540138848260),(634,53332018872340),(635,1751958533056086060),(636,1787965337157812228),(637,3136189700106184990726),(638,1769972931565568044),(639,3318039),(640,1842008532686258180),(641,5704917069),(644,304565289593016104762596712514),(646,833250047998459944),(652,3350821),(654,436899746557763649),(655,47832917008403),(657,14352044320389790793794),(658,1783483730447679532),(659,14499618272979467206722),(660,1819512527466643500),(661,1842030525603495980),(666,14942340130748496445506),(671,1992356458997481521156),(673,5839167541),(674,876636),(675,3318085),(677,106115557138606),(681,3318087),(683,1031423831812808851),(684,6778691661),(685,14610298737421724516418),(686,1031432077813973052),(687,382836208453361669),(688,8188035137),(689,77379554359467530802897044),(690,7181475908),(691,56631425687559),(694,3318111),(698,80273342496852),(701,80273342496854),(704,277331515718200808123054522372),(706,2150170653798360943369593620054020),(709,77378373754333815486283921),(711,810728206269186100),(712,508966136890007593),(718,508962287257034793),(722,9445602263833815285905),(724,106115355779241),(725,3800484172986658922532),(730,14315051745353585434628),(739,247610980104290664207699984388),(740,114903864623112),(741,47833453633555),(742,463918595274121235),(743,53332488618001),(744,59380406648868),(745,1031430430090764457),(746,495452588020785190),(747,463901001477644326),(748,391843405828882440),(749,54432000286740),(750,32040076422541273222185026),(751,144296340648633082010574631419854062665732),(752,47832447107091),(764,262468981064678267941168398340),(774,1026930671908069430),(783,508960089106317320),(794,3800484178484821090336),(797,56826302738913760392159300),(798,6174548027),(799,9445818460806795624557),(802,14647012062339038109700),(826,463922444504809545),(827,4362584112),(828,51682885672982),(829,166075409194554278433489542603624016920582),(830,382838957366747161),(833,391843406298685460),(834,423386197889835033),(835,34088551882774),(836,50583374045204),(837,84122774044756),(838,32988906012697),(839,8302007711854148894856),(840,833265447134036008),(841,7969862735735947444360),(842,60480052568134),(843,67706524380970224865951892),(844,977365238222061640),(845,977365238222078024),(846,8597047484457519939624),(848,833265441161150488),(849,8006751703237483102272),(852,391859902127611912),(853,30240126828564),(854,262470492037476332793191841836),(856,1153027619828400281),(857,833250047327371304),(859,6641553030194527731764),(860,725163659089330240),(861,72846340790327503502999688),(862,1013414380501647502),(864,123314603042287727034376258),(865,1153045214162190489),(867,14315123789751604518916),(869,22542136057861),(870,423386197419933721),(871,32989040255012),(873,508966138299252772),(876,34088551882790),(877,53332018872373),(879,1319612968828518444),(880,508960090381426720),(881,67077793128493),(882,454914145604223049),(884,67076383940677),(886,382836208453320729),(888,59379802611732),(889,67627213692996),(891,6174695484),(892,50583239688252),(893,382835108740366361),(894,53332622876704),(895,391858252256043033),(896,648565628093014025),(897,247715573369208839),(898,30240126844950),(899,391851654179504150),(900,47833453846550),(901,238708374114467845),(902,50581561843732),(903,5704687666),(905,67077793423452),(909,60480052420678),(910,495452589698629654),(913,5704925204),(917,67627347927110),(918,67077793423420),(919,6789217026189180969033),(922,463918595878494230),(923,636364051456599911014700556424),(924,360328106927792145),(925,495452590638030889),(926,495452589698654246),(927,7674750854956036792455),(928,60480052568102),(929,864738962110472256),(930,56631627399206),(931,436884902143983641),(932,1080943081043664937),(933,8302012213254752370740),(935,19042611016973841802141704),(936,18777556485577715617030788684892504070),(937,17614360195766137003243353391516139524),(938,1085473625686278304),(939,508942496047636512),(940,7584178224),(943,3910998008641286946860),(945,34088551653395),(947,45633893752854),(949,67076383842349),(950,59380540940324),(951,753723),(952,247725470047715335),(953,53332018855968),(954,292766964148019217),(956,328785314934104086),(957,62129185767492),(958,6174711875),(959,508962289740324900),(962,25390246441303524251942918),(964,30239858483222),(965,247725470584791078),(966,391851654649405465),(967,6174416941),(968,463924644199129120),(969,53332622811168),(971,59380540940356),(973,454917444675936324),(974,56631627014151),(976,328785314934104084),(980,144296838723723621971026709771024144056324),(981,463926292258414633),(983,110620881945344067928195118),(984,62129185620016),(985,2292182188181057955849465059819566),(987,5704925209),(988,2398355982998862823446),(990,12027664488512367419431),(991,463906499438460975),(992,463901001544548359),(993,56631426162767),(994,252559716987521837668862312452),(996,67077457584181),(997,436900845800595473),(998,53332622876737),(1000,508960090381090833),(1001,7969822190145161461895),(1002,972878684850626695),(1003,508963389319012425),(1004,262463237744553761983627837444),(1005,8560194581487600410695),(1009,508967236401635345),(1011,53332421566496),(1012,50581897322528),(1016,67),(1017,29139205824534),(1018,53332018757657),(1019,1153054010657718447),(1020,9445732869321916678294),(1024,140753462108350),(1026,9445602261634255159359),(1027,77380144857964063808102545),(1028,81917643235378),(1029,67624126308374),(1030,1319590975911280644),(1034,35737685082148),(1035,128108407095337),(1038,1648379043718479911),(1039,2028404386586195586886435954900998),(1040,65289410679062857581273238),(1042,815235655193903188),(1044,1031427681110368425),(1046,262470492037476332790507159556),(1047,53332018757692),(1051,140750239948895),(1052,495452587550883862),(1054,35735805804564),(1055,436900846270357521),(1057,72846082459332233862955144),(1058,119687567288493311217205314),(1059,5704745013),(1060,17614096571487847391846150224063021060),(1061,53331213156369),(1062,53332153114644),(1064,391847256133115929),(1066,2150187984958800258232302042628102),(1068,463901001410486280),(1069,463904850171043881),(1070,262460819671553603842240454660),(1071,7248502869),(1079,25994340200031293565616132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080349,get4 s2080349 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080349 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9bc081834302f9 0xe2440f41038146 0x76613786b082fb 0x762173c0c10d6d) (w 0x40c1a384eb0456 0x76601681d50142 0xf406e80730b1d 0xcac1ee80f501f6)) (q (w 0x30408c80a3048a 0x10441e480210482 0x9bc1de84250826 0xb40ea80a10206) (w 0x7cc0e1403d83b2 0x13b43f885dd0d62 0x138417b83e70c02 0x8842fd82870df2))) (q (q (w 0x9bc30084ed028a 0x76401e82e70182 0x284051802d0206 0xa1c2ae403d83aa) (w 0xf601e86888143 0x18aa050c0a104a1 0xbd422c869d0e6a 0x16cc30580d30792)) (q (w 0xbbc00085e702ca 0xb401e8629077a 0x2860b280a08207 0x20e17a80830d22) (w 0xf220eac0c10a19 0x18a405183bd0106 0xb401e80010bce 0xb61de83cb0206)))) (q (q (q (w 0x45a01ec6db0a19 0x20e06f808b0226 0x22e2fa80bb0b61 0x13e2049c3bd0125) (w 0x2a432280ed0976 0x24e04580930b5e 0xb3c27c80d70f11 0x14a206fc2b30a3e)) (q (w 0x24c1a541038fd2 0x104c1ae842b108a 0x5f2049c0210822 0xa6418d80af046e) (w 0x24c23b82930b5e 0x104420980010116 0x1df41de83c90d12 0x24e31e81028117))) (q (q (w 0x40e2f280df81be 0xf5c29f879d0c2d 0x1fc237833d0626 0xbd41de86150c1a) (w 0x9f406f80e10042 0x44e01082f50206 0x24c16881e10599 0x37c2fa82990127)) (q (w 0xef41e480210efa 0x211429a817d8d12 0x1044209835d0856 0x7661de83c90efa) (w 0x202a122c29909c9 0x68e0d184e5058a 0x40a0ecc1d90769 0x104c4228535024a))))) (q (q (q (q (w 0x40e28e80210822 0xef41e4877d04da 0x14d4092817c84fb 0x9f42088413108a) (w 0x4016877d0d12 0x1df4000810282fb 0xb434483bd0792 0x140401a83d68207)) (q (w 0x4ac05480cd01da 0x49406f4293877a 0xd2c29a82930b62 0x1df42088413108a) (w 0xa4e1de83c90042 0xd7423b80a10b79 0x28c14982f50602 0xb434483bd0792))) (q (q (w 0x68412042e78206 0x10d41c581130c3a 0x843be80a30002 0x49434483bd0792) (w 0x843be80de8227 0x49434483bd0792 0x104c42285350226 0xb9c016877d0822)) (q (w 0x286050861481bf 0xef41e483650345 0x46434b80c90142 0x37c180835d086a) (w 0xbd434480a3084a 0x40c1de802d0792 0x133412340df85ce 0xb406f81d88207)))) (q (q (q (w 0x9f428e829281bf 0x1a241de83c90002 0x5f40454113805a 0xf2428e802d0226) (w 0x22e06f802d077a 0x37e34480b50b61 0x1384264845f0b7d 0x37c089c6ff053e)) (q (w 0x22c204837906fe 0x3fa0bec3bd005a 0x12ec197867b069e 0xf5c3b5863d0792) (w 0x158401641a3877a 0x18720bec17d07ce 0x11140d0860d01ee 0x42f286130142))) (q (q (w 0xf2417a86890146 0x1aa42f440a1877a 0x3d407883db008e 0x3de00085ef0266) (w 0x1aa40a280790b3d 0x464030869701e2 0x1414049812101ee 0x35c14f84f30942)) (q (w 0xde41eb80c9013e 0xf2401080a30002 0x3de0708689077a 0x7662ee829f061d) (w 0x22c01680a101ee 0x1392050c17d0fe2 0xef41e48365053e 0x28601680a101ef)))))) (q (q (q (q (q (w 0xb41bc837f0225 0xcb425a4113877a 0x79c07f82330652 0x13e433d87530afe) (w 0xb1416482670076 0xc3c3b581a301da 0x3fe2ee83e706aa 0x18435484a30bd1)) (q (w 0x141404981210b32 0x35c14f84f30942 0xde41eb80c9013e 0xf2401080a30002) (w 0x7640708689077a 0x5f4359826d0bde 0x90c3f8808b0002 0xb407b802d0142))) (q (q (w 0xdfc22f86168143 0xc3c26485dd06f2 0x22c2fa829909c2 0x5f601680a10fe2) (w 0xe24123844b103d 0xc6c11b82450532 0xef41e483cb015e 0x1bfc06980fe8347)) (q (w 0x842d781130152 0x18f41de83cb0792 0x1d2c07940ff805a 0x166c03080790d52) (w 0x128428280930242 0x35c099829f09e6 0xde41eb80c9013e 0x42f180a3077a)))) (q (q (q (w 0x180407f81d901c2 0x22c000817d0346 0xf2c1e480210fe2 0x3dc01680a1077a) (w 0x724165402d805a 0x1382045c247103e 0x28622580938206 0x45a07bc44108a1)) (q (w 0x71c15e84e703e2 0x44e15f87f881ff 0x3fa0bec49909cd 0x102c01640ff8226) (w 0x68e287815a805b 0x76635188210c41 0x182a093c3db024d 0xc8406c41e784d2))) (q (q (w 0xf4c21780210072 0x1a2404f83c90efa 0x17d206cc3bd0cf2 0xffc06c41e783ce) (w 0x68413c40d9805a 0x28c08c80070b8a 0x1a841fe884d0dfa 0x24400085af0b66)) (q (w 0x1f3411c83bd0db6 0x51a06cc02d01b2 0x1a24051842f0232 0x48c2cc41f1884a) (w 0xf40988425050a 0xf2c05185e7085e 0x19e406483ff077a 0xf601680d90002))))) (q (q (q (q (w 0x75433c80c903e1 0x1a520eac0010d12 0x75406c41f18932 0x1f341ff803d005a) (w 0x4dc0ac403d805a 0xf4309860b0bea 0x16ba06cc09103ce 0x24406c823903ee)) (q (w 0x24601e802d0002 0x107c15d81130211 0x19e409e84ed0192 0x14342f785e70bc6) (w 0x5640a340d98002 0x42609886890146 0x7641de874307a5 0x32408486270266))) (q (q (w 0x4286840b0cf2 0xb401e809101b2 0xf4c28485fa8213 0x1a24051814509c2) (w 0xa1c20587f1077a 0x17dc30084ed0442 0x143406c81090d6e 0xf401680010122)) (q (w 0xf620580de8003 0xd942ad831f0b7d 0xa7c08084f909ca 0xf4c1e583c9017e) (w 0x3543f8840b077a 0xf411c867901ae 0x13ea01ec02d0002 0x2461de83cb01c2)))) (q (q (q (w 0xacc13981df04c1 0x171c24785250122 0xd9426684d7092e 0xa7c27c84e509c2) (w 0xf2431e809f017e 0xf4c01c87f10796 0x52048c679077a 0x1e403985a70aae)) (q (w 0x102c048401580d6 0x150c0168001007a 0xa540aa82468003 0xf61ce87e2805b) (w 0x24615981fd059d 0x174c23685a90369 0xbfc42440d982ca 0x4060e7815a81bf))) (q (q (w 0x2084c35f0665 0x1bcc3894001800a 0x12740bb8460800b 0x73e24487b28227) (w 0x75625b83770965 0x766249830b08ad 0x612075c04d01d5 0x11241e641e783d6)) (q (w 0x7f60f2875e83ef 0x1f42110c2350651 0xc7c41641298252 0x5e43ec42338646) (w 0x56e36f815a846b 0x932027c2b1009d 0xba406f42398036 0x90603f83ea81bf))))))) (q (q (q (q (q (q (w 0x40637681010cf9 0x3b2044c21f0111 0x126c0d2421f8096 0x9ce0a58246834b) (w 0x49a0ecc46903b1 0xbb42fc41278276 0x18e3f8806284f3 0x56206cc26901b1)) (q (w 0x9a40ba415984d2 0x9f6175885482eb 0x20a149c4ed0ac5 0x11e40e7400f801e) (w 0x73e17582328107 0x175a0d2c47b0349 0x5442d5423382ee 0xafe17483d0857b))) (q (q (w 0x211a167c2790bbd 0xd4c00742e7854a 0xafe3ac82be801f 0xf32175c4790ea1) (w 0x6c03142ed85fa 0xcea031c1950322 0x13a177c0fb06de 0xa6c29442f78a8e)) (q (w 0xa84294428b8516 0x72416842f9851e 0xcd217fc295049a 0x34410f430186ba) (w 0x5440a5800281a3 0xf52001c7f1046e 0xf1416c414b8786 0x87e06b877082a3)))) (q (q (q (w 0xbe405580bd0941 0xbe6150875e85b3 0xc0e11b817304c9 0x5a2182c2bb0845) (w 0x34c0dc430b8166 0x5f2186c1730373 0x34c3c6871d055e 0xc3c20783d8861f)) (q (w 0x5cc047430f81a6 0xc6e26087a8811f 0xc8615d813105c5 0xb441668207009d) (w 0xca602980cc840f 0xcbe24d831f0d29 0x33428083c507ad 0x12140a4845a819b))) (q (q (w 0x1ce425b819705ea 0x5a2106c20d00ba 0xa2a082c107020a 0xcee29a82070122) (w 0x81a06ac0d504b1 0x7418442078516 0xfda12cc3370666 0x1842838009078a)) (q (w 0x7141998337003a 0x3ba030c7f10632 0x1d9c39a42398472 0x20f41fd8206867b) (w 0x97c2334207823a 0x15419a43438e3a 0x17742b4800905f6 0xf0c23d837f082a))))) (q (q (q (q (w 0x1bfc3f8871d07b2 0x173418c80d3038a 0x13f4144824685f7 0x5ec3e2851b02ae) (w 0x147c13180d7005a 0x642016c2370db2 0x5b40c140d78036 0x13e41fc855a82f7)) (q (w 0x133c1e941838fe2 0x12ca123c7c306ea 0x16c3234289890e 0xbf43cb43358b42) (w 0xc2e152830a868b 0xd1e2458487103d 0xd26076801901d1 0xc8e0bc83230371))) (q (q (w 0xd3e3f4863d0a49 0x9e2139c2a304e5 0xf3c1e58031003a 0x1192151c0e901de) (w 0x1e740768033006a 0x8f401987d886a7 0x98c133834901da 0x18921aac7630f72)) (q (w 0x8321adc6230002 0x135c041420d873a 0xd9e202876f09c2 0x9e42a6827f09f9) (w 0x7340c8427f864a 0x13f20a6c14d0eda 0x159c2c38265047a 0x9fe000827f0922)))) (q (q (q (w 0xf4a192c2990595 0x4221b7c3c307c6 0x42ba410986c6 0xa26105828886ef) (w 0xcce3e183170665 0x3ea1c0c3c10795 0x1bdc1e543878146 0x3a40cc80ee8747)) (q (w 0x11843de845e8333 0xef61fe86f0876b 0xe8a1e2c0b50745 0x122426e43c78816) (w 0x2a405c84a08793 0xd441bb827a879b 0x3a1a6c357069a 0xf5a1a8c41d0266))) (q (q (w 0xae415643578996 0x15ea0dfc281037e 0x1cba140c0c5018e 0x1cc2bd42ad8816) (w 0x85431a406b80d6 0x82c0c840738882 0xc961058324842b 0xb421bbc05f07d1)) (q (w 0x1c0a0e6c1d3039a 0x122c27241d3809a 0x8dc40a42a7854e 0xf5e091884a87a3) (w 0xf7e14f812105a1 0xf9e134822b0359 0x72e0e581c90499 0x5ea126c4991001)))))) (q (q (q (q (q (w 0xeac26343e9847a 0x15402684f88757 0x17fc00085fc80ab 0xfc61cf843087d7) (w 0x201a1fac5670f81 0x2121fbc3b708de 0x1542ad408583b6 0x13241fa834683b7)) (q (w 0x5a405584e109ca 0x91a1fcc2a5046e 0x6c355424786e6 0x16e205bc70b016e) (w 0x10062ff83738166 0x16e2204c29f0c45 0x4332441d816a 0xf12215c6590847))) (q (q (w 0x1c3c2ff43c58816 0xd8435644318c9a 0xb4416684e503c2 0x1c1a21ec7e90c7a) (w 0x1a52019c0350066 0xc12221c745103a 0x11a41d5430589d6 0xbe614b82f88757)) (q (w 0xd3a223c2b30f71 0x151421e434f8a8a 0xecc27486c2887b 0x75e1b881d68893) (w 0x1382006c00d0699 0x6421b8c4d707c6 0xa9434643e38f16 0x11461b183c88897)))) (q (q (q (w 0xd02176c0bb05d9 0x47c3f942f185e2 0x8ac13782e488ab 0xce018803288af) (w 0xb6636782d90d55 0xf2c1df83c101bd 0x11a417740df879e 0x3a419480ee85df)) (q (w 0xd2c36084028653 0xd2e1bd84130822 0xcda072c0e50b19 0x162429380550602) (w 0x16d2180c4910b0e 0x4ac3b9437b8a46 0x116638482628807 0x109a22dc3cd0a51))) (q (q (w 0x7c40eb4427901a 0x10f421a41d78626 0x119a0f8c405053e 0x1cfa0f1c1df03c6) (w 0x13da189c22f076e 0x74125443d8566 0x115e27584568497 0xdc421a837503e1)) (q (w 0x61222ec29f03e3 0x5840d681b5007e 0x3aa01fc22308d6 0xa6c1aa40eb819e) (w 0x3142bd4161859a 0x21c0408223850a 0xadc04c809b021e 0x9e2040c13505a6))))) (q (q (q (q (w 0x8a41c885ed0496 0xc4c04c866503e6 0x15ec1ae802f010e 0x31406383cb079e) (w 0x1ec1c586610146 0x43e39b854a8137 0x8bc32e81a10cc9 0x43c12882dd02ce)) (q (w 0x1ec04d8285087e 0x9ac09a838b0cb6 0x1f5421f82228137 0x20404d407180e2) (w 0x9ac03883dd00f6 0x48c1c585b90b46 0x10b43128119023e 0x196c1ff87cd085e))) (q (q (w 0xeec1c1800e80e3 0x19c04c809706da 0x5b41f1400f810e 0xfac13580068103) (w 0x43e15281688137 0x48e0ec83070755 0x7cc117870110b1 0x7662a583ea826b)) (q (w 0x3060b480c10c99 0x1ba2111c5d307d5 0x10040b4422f86c6 0xa1c070854b07d6) (w 0x106420d827a850b 0xaac11282e28537 0x8fe11f83e8844b 0xd32036c06d0fa5)))) (q (q (q (w 0x1602036c06d01ba 0x79411a40dd86ca 0x8d611b868704ca 0x741ae80cf0b09) (w 0x10d407783c1077e 0x13d43fa86fd01d2 0x2d608f83ff016a 0x194a06cc07f01b1)) (q (w 0x11ca169c65f0002 0xc1e26284c30926 0x193a120c46f0481 0xd5632d83138002) (w 0x14aa1b6c3650f09 0x14041a54383853a 0xca6194834a8757 0xbc21ddc4870da5))) (q (q (w 0x140c35642f18766 0x52e208814a877f 0xb2002c4870009 0x8fc133402d83be) (w 0x162a0efc7f104c6 0x1dfa0b1c5a502c6 0x5be1fe848702de 0xff431d8287105d)) (q (w 0x98e10b85ec847f 0x321f1c29f0c49 0x98c32d400d8022 0x36009800c8023) (w 0xd7c0d240138752 0x8520d2c4b3096e 0xac421e421582e6 0x121c244825884c7)))))))) (q (q (q (q (q (q (q (w 0x207c246855a84b3 0x2ac05e84a709f2 0x5a427284cb09ae 0x8dc152838909c2) (w 0xe44209842c8753 0x17ac00085ec87d3 0x8163c482048803 0x10660bb817908b5)) (q (w 0x1bea20dc0a3021d 0x2ec26884cf03ee 0x10561b8841483ef 0xfaa0edc5cd03b5) (w 0x2cc17f426b84d6 0x72408142ff823a 0xa540e682d10f92 0x57e0af83ea8207))) (q (q (w 0xfaa0e4c25707d5 0xaa41f541cd84aa 0x95e15583ea84ab 0xfaa128c25107d5) (w 0x31c1f540c5818a 0x9a613483ea818f 0xfaa136c26d07d5 0x59c1f5416582ca)) (q (w 0x9d6121827482cf 0xfaa138c24304e1 0x162c1f5424f849e 0x9601283ea852b) (w 0xfaa03ac07507d5 0x20941f54007800e 0xaae41483ea8553 0xfaa216c55707d5)))) (q (q (q (w 0x6741f5425384a6 0xa4e14983ea833b 0xfaa0d0c1a107d5 0x5d41f5415982b2) (w 0x5600a83ea82eb 0xfaa100c20107d5 0x90c21843e787ce 0xab615683ea8487)) (q (w 0xfaa038c07107d5 0x8941f542818502 0x90612083ea844b 0xfaa06cc0d907d5) (w 0x5bc1f5416382c6 0x8fe11f83ea82df 0x13bc0a082ef067d 0x5620a0c13d0766))) (q (q (w 0x8dc12142ef826e 0xbbe30882ef07d7 0x3fe064841f01fd 0x1844218c1730cbd) (w 0x107221ec2ef0bda 0x134c1e580a30526 0x184421e86d904c2 0x982149c2870c9a)) (q (w 0x102c14943cb8862 0xf142dc42938c9a 0x138426683ca883b 0x17b432686110816) (w 0x1932149c29305de 0x10c413243cb8816 0x18441e584e1099a 0x16e21e5c2ef0bda))))) (q (q (q (q (w 0x134c11b826b0f6e 0xa1c170843d04ca 0x193430881370796 0xf2e14982af09da) (w 0x3fc0ca82250e01 0x97c17785ed0952 0xb8c0f986110796 0xabc170826b0b72)) (q (w 0x3fe27681370526 0x199409ac1350cbd 0xb8c13585b901fe 0x17b4308813705c2) (w 0xa4c15784ed05de 0x1a6c106802481ff 0x168c33280f101ea 0x1c8c14a80070146))) (q (q (w 0x13842dc84cb04d6 0x3fc143840b078a 0x17b43268137084a 0xa4c15784ed05de) (w 0x96c12183cb0192 0x9630882930796 0xe9400940ff8cb6 0x83614683828027)) (q (w 0x121c24586df02b9 0x89633a864682bb 0x143b7802310b9 0x24a002c4870ba2) (w 0xfd44374093854a 0x90e26983c104ca 0xe84157817d097d 0x96e135816282fb)))) (q (q (q (w 0x3fa025c04b032d 0x87416f40ff87fa 0xe6c2d1421d89d6 0xa4e08c8139086a) (w 0x7220d1c2630345 0x3040ec42958292 0x1ec432e40c1850e 0x168c1cf83eb0556)) (q (w 0x13b40f982290cb6 0x199406082e105ba 0xe8a060c2bb08ae 0x193432e81a10146) (w 0x196c14380d9080a 0xe2426c82348557 0x3fc01480af0186 0x28c078864d0192))) (q (q (w 0x197c155823702d2 0xa1c31b866100fe 0xe9c21f40c38cb6 0x56a07fc3dd028e) (w 0xe2427284d9090e 0x202407f414789c2 0x3fe0618287046e 0xab41d18015070d)) (q (w 0x101432683dd07ae 0x196c061864901fe 0xb9416e84ed050e 0x115c33280c10432) (w 0x10c40c840158576 0x7cc0e480c18292 0x30e2f682bb05ca 0x193405682b501b5)))))) (q (q (q (q (q (w 0x14a40de84ff0a76 0x1384153876f099a 0x30c276865b080a 0x198414381d903ba) (w 0x1c33282c101c2 0x36e051801507d6 0xb7410081f30181 0xaec05180db0183)) (q (w 0x36e00a85ed07d6 0x3062f682bb0181 0x138426584f50c99 0x30c276865b080a) (w 0xa2060c0c1050e 0xbac16740c3850e 0x1bc41d184510e26 0xb740f981c30496))) (q (q (w 0xf3c26583c10186 0x1c432d83ff09ea 0xa04017864d004a 0x18dc33080db0182) (w 0xfac00386650576 0xf8a003c0150bda 0x59c21f40158582 0x30642183dc80e3)) (q (w 0x83c0da846b0cc9 0x21c35e40c383e6 0x49415785a30cb6 0xb4416581190242) (w 0xebc042825281b7 0x4bc04c8097001e 0x168c020846d08d6 0x7cc06181ab036a)))) (q (q (q (w 0x31c140843f01b6 0x10b40358165002a 0x10fa007c1650392 0xa040e4400b8016) (w 0xa02005c0710016 0x1ec04c80f1010e 0x64a020c12f076e 0x1ae0788047052a)) (q (w 0x21c3ea80670181 0x197c0b9806b0502 0x19942d1812f0082 0xb443ab81f30412) (w 0x2c00785ed002a 0x45c21b8098802b 0x1140c081ef03d6 0xf6c1a8808705e6))) (q (q (w 0x1f5403381250cb6 0x10608c800b001e 0x3c2f6843100d5 0xa02005c00b0232) (w 0x2e00a800b0082 0x5400581210b45 0x1c312400b8c22 0x189430881310016)) (q (w 0x1724183400b8016 0x126413d81230c92 0xe40be84bf0842 0x130404f886f0062) (w 0x18dc14382d502d2 0x1c18280e109d6 0xaf432e81730e0a 0x115c2f6809b0cbe))))) (q (q (q (q (w 0x43a007c1310576 0x144024886f013e 0x1d542d181f310b2 0x5cc382800f08c6) (w 0x17b407086370cbe 0x4c404d82bb08ae 0x3e33286250c22 0x66a00ac27905d9)) (q (w 0x924074828f0542 0x2dc1b98119046e 0x16e431b86610232 0xa1417140398c22) (w 0x16e430882bb0072 0x9a40ce864c8073 0x1924012865b0072 0xe6332822b09d6))) (q (q (w 0xf9c16f815f056d 0x8ac275826903b2 0x3dc053836c8083 0x110437d844f0d56) (w 0x46c04a4045846e 0x84c1da87c306fa 0x128428085330aaa 0x1bc2d1857b013a)) (q (w 0x6bc023807700fa 0x1140a4815502ae 0xe4195846f0082 0x1a540b5817702f2) (w 0x184431b84410e82 0x8ac0c3800f0b72 0x197c25284990c4a 0xa142dc40398cca)))) (q (q (q (w 0x8dc22585b88083 0xfc0e340458c22 0x197402282690446 0x189400784a50072) (w 0xe2c41f40398cca 0x11bc1fb84c50b46 0xe14210827a807f 0x139c262836b0093)) (q (w 0x1261d8804880a3 0xb8c0d480890081 0x106115811905ca 0x110c07686450b11) (w 0x8c3c8832d0662 0x18dc22087970eda 0x12426184850c22 0x10cc33287cb0b46))) (q (q (w 0x1972033c4e7081e 0x124020806708d6 0x1f2c2d180510cbe 0x139c207803f0c92) (w 0xe4012865b0576 0x199431284eb0456 0xe600785b90c22 0xe342ad801f0c89)) (q (w 0xfcc1bb87790f42 0x44234865f0c92 0x10942f686370cc2 0x103c2198793085e) (w 0x16e430884eb09ce 0x13142dc82bb023e 0x13ac400401189d6 0x4615d80110cb6))))))) (q (q (q (q (q (q (w 0xe2c1db883f0b45 0x1f2c2d1403f881e 0x103c01f86490092 0x196c1d6829a807f) (w 0x13ac15d84e7007e 0x4d4308403f8b72 0xfc00840418bda 0x109a008c5b90082)) (q (w 0x4642d186cb00b2 0x1140ec82e308c6 0x33c06582bb0e76 0x129432f81731072) (w 0x17b402080110932 0x13ac31b86110072 0x3c2dc86650c4a 0xa94202870c801f))) (q (q (w 0x1384255872a8023 0x1c6c1e9403989ca 0xfe209849b063e 0x12c2020c3490755) (w 0xdc3434045871e 0xd7415140378db2 0x2844174049879e 0x1461fe8299048a)) (q (w 0x5202cc26f0801 0x55c09685650f36 0x1bb419982fd03ee 0x11041fa82fd034e) (w 0x21c1544015846e 0x32c06784f280cf 0x1c613786ba80d7 0x184203bc39f0b9d)))) (q (q (q (w 0x22630780858002 0x112204ac39d08e9 0x1dcc326409787b6 0x1ae409c85a3073e) (w 0x266312800f0232 0x189413580070c21 0x27616080998132 0x14a204fc1b50801)) (q (w 0x2b4250876f054e 0x29e0b284008143 0x732056c1310135 0x4f404d40b784d6) (w 0x1d2414a81968183 0x274061c4010002 0x30407d807b008e 0xf6c135813d028a))) (q (q (w 0x30609e825a80f7 0x191c02e809b0185 0x1ec09e826b0b42 0x274000809d0802) (w 0x4f40ac84ed0182 0x306000809c80f7 0x89c061c26b0d61 0x20e2065c0b704aa)) (q (w 0xfa41b340cf82e6 0xfc206dc40509ca 0x193c2d08659080a 0x86c0f684e7081e) (w 0x76415b80cb0186 0x2dc12a82570182 0x36c32c40c380f6 0x3040ec84eb03ba))))) (q (q (q (q (w 0x2dc143809d0fe2 0x1d403640b78186 0x1ec05b831280db 0x1a2c07c4075813a) (w 0x2164023805d0d32 0x96c20085a10e92 0x183c276809b02ea 0x1d4063826b0002)) (q (w 0x17609e8425013a 0xa0c16e81f300c5 0x1784088811707da 0xaec03b85a1010e) (w 0x1a2c20281730262 0x384060864f0c1e 0xcac02e809d04d6 0x31c062834d005e))) (q (q (w 0x10aa017c40100ea 0x5a017c02f015a 0x1fc2378071049e 0x904115826b00ea) (w 0x183a00bc02f0856 0x110415380050226 0x193c32a8651080a 0x61c06c80170182)) (q (w 0x168200bc05d005e 0xaa413583d70faa 0x191c02e864f07ba 0x2740008075002e) (w 0x139200bc0c10ca6 0x1002017c2a5080a 0xb436c405d8362 0xbfc0f0823a805b)))) (q (q (q (w 0x3a41688031059a 0xc6059829701de 0x18e2d180010b41 0x1002038c1370219) (w 0xae410e407588de 0x1ee23c822080ef 0x572043c2e906f5 0x53c001409b88f2)) (q (w 0x27622083528007 0x1002056c15f0801 0x8ac20040b78452 0x30e23684008183) (w 0x1002062c2690801 0x1f4200407980f2 0x1fe03f840080fb 0x1002037c06f0801))) (q (q (w 0x9b420040c782fe 0x3660d684008197 0x100206dc1ab0801 0x61c13a40f98366) (w 0x4360c3827081ff 0xd3a088c47b0601 0x1ce04e807309f2 0xe0204ec1f1085d)) (q (w 0x1ac27980e9020e 0x8e4018406b81d6 0xb7a018c0b3052e 0xff412240b3818a) (w 0x41e14c816881d3 0x3d4079810d00fd 0x1fc03a833e81e7 0x11624d804481eb)))))) (q (q (q (q (q (w 0x43604f81e700b9 0x22a089c35f0bb9 0xb2c28f87bf005a 0xacc11b8027006e) (w 0x8c01086aa804f 0xb62e680548043 0xde32980cf0c1d 0xb6a045c0ad056d)) (q (w 0x2b618c817d081e 0x110a08bc1730ba9 0x3963a2869501ca 0x11c208cc13f02c5) (w 0x3e606d80f9014e 0xff4092845d085d 0x1ac287412d8fe2 0x111c103406b8202))) (q (q (w 0x1cc06e4101838a 0x8c442f80a90172 0x1014204809c80e7 0x4b404ec1250c66) (w 0x70411a40a986b6 0xb34158804f0346 0x2e61e882990206 0xd5206ec0010cb5)) (q (w 0x136c2ed40a98152 0x2a081c7d7008a 0x126c1cb400b8196 0xf4165848b03d2) (w 0x28201ec20f012a 0x133426487bf07ea 0xf340cc40a1817e 0x74c3ac804f0a4a)))) (q (q (q (w 0x1fc415982c50586 0xf3402a80ee817f 0x2440e985290a4a 0x217c0d240558fe2) (w 0x3ac08182eb01be 0x106413340eb8fe2 0xb243f880eb01c6 0xa3405f876300aa)) (q (w 0x2c20e4055853a 0x433283590cba 0x2fc02a8088817f 0xd6432e800b0b72) (w 0x433282d30cc2 0x192202ac35b05ce 0x60a02ac0550002 0x18412385dd02a2))) (q (q (w 0x51c1b78109007a 0x5a43678027003e 0x10943078237038a 0x193418c86330caa) (w 0x183a01ec6590ca6 0x1934212803d05f6 0xf614c86470ca6 0x25412c848b05ed)) (q (w 0x132c1124095873a 0x12ac1b784df0bba 0x25403083930072 0x18cc32a83430936) (w 0xe632382fb0632 0x12b407c816b0e79 0x83c2d0806100f2 0x32c01c82cb03e6))))) (q (q (q (q (w 0x109430782fb0b6e 0x188c01e86530cb2 0x154323864d0152 0xe602a8623053e) (w 0x197201ec29f0789 0x4065800b055a 0x16e41f183c480ab 0x4173864900aa)) (q (w 0xea4123806080ab 0x2ac05c81050242 0xa641e88169003e 0x193407086330caa) (w 0xabc126834280c3 0x210c03380f0812b 0x4840f985a100f2 0x32c09982cd0596))) (q (q (w 0x25422c80c90812 0xc64274860f00c2 0xc3c30740618c9a 0xc6403080678b6e) (w 0x15432386530c9a 0xd6c054803909d2 0x15602c86b08073 0x18633e87f100d5)) (q (w 0x187c00d80190d55 0x10141fc40198042 0xffc14940218c66 0x182003c059000e) (w 0x1c2dc80bb002a 0x197c32480890032 0xe4000865b0cca 0x56000800e800f)))) (q (q (q (w 0xe416080070952 0x5a410282f8800f 0x3ec06480a3067a 0x16430781310d26) (w 0xe6419b80470caa 0x72a00cc3190c9e 0x78c370821101ce 0x14c442282bf06c6)) (q (w 0xb402684110a02 0x16dc03485cb00b6 0x23419b801d0032 0x19541608399007e) (w 0x6618c864f0c66 0x304275805500cd 0x193418c80190cb2 0xf7400386470ca6))) (q (q (w 0xd1c02240078072 0x2f4055840d0306 0x8dc08782a507f2 0x18cc32a860f038a) (w 0x191c32c80250002 0x15200cc0250002 0x64060806709da 0xb4c00086470632)) (q (w 0xe400384ed004a 0x6605a8088800f 0x196c33086370b72 0xe400380170002) (w 0xcdc11781da803b 0xc641cc803f011a 0xb41bf8110805b 0x17340a5835707b2))))))))) (q (q (q (q (q (q (q (w 0x34c0dc81770e3a 0x193c2db83190c1e 0x195431986530c9a 0x1c00b801d0c8e) (w 0x46c076401d8072 0x183c031833501a6 0x9400085b70232 0x5c062801d09da)) (q (w 0x188a003c039000e 0xb6327801d813a 0x126c041403985ce 0xf8410784b5096e) (w 0x49c1c5801300c6 0x1a1c1f782b10872 0x3cc32c80c9028e 0x28c099841f012e))) (q (q (w 0xf4408387bf003e 0xf6c14c860f046e 0x194c3198655000e 0x4e01c82e70c46) (w 0x47431986550061 0xb9c31180130b6e 0x12403984168027 0x1bf41ba85030fd2)) (q (w 0xe605a85be8063 0x5bc24380a30779 0x196c065800b0cba 0x198405a40458002) (w 0x1142dc80010c6e 0x432d80130112 0xbd43ed80e4808b 0x8fc31e84350fd2)))) (q (q (q (w 0x1104092879107fa 0x1fc065800b0cba 0x196c330865f0026 0x114332807506b6) (w 0x100a024c0070002 0x16e409583fd0062 0x18dc32d80450092 0xcac1ad865f0cc2)) (q (w 0xf1a018c001000e 0x102c163829f0142 0x7541df84b6808b 0xf8c12e404990be) (w 0x2c32e8487009b 0x75c19f405b8002 0x1d41d984e90682 0x2c32e805b0cca))) (q (q (w 0x2e00083db00fe 0x2c01ec03d0b71 0x4018835b0cbe 0xb4005c013000e) (w 0xc609287e6805b 0x12f4018833b0c1d 0x188c3278125007e 0x196432686330caa)) (q (w 0x1a3a01fc00b0ca6 0xfc1ed813300da 0x1c009807f0196 0x135c2068086807f) (w 0x1cb42728023065e 0x110432a877b0776 0x402011c651090e 0x16dc307811d01a6))))) (q (q (q (q (w 0x19543118659007e 0x2c32686530c66 0x174021810c807f 0x29c07b86508087) (w 0x3d417a80430292 0xb41d983db0682 0xfc03a800b0ca6 0x4c065800700fe)) (q (w 0x13c14587748027 0x111c076816100ca 0x20f405280b107f6 0x183c0698323023a) (w 0x18cc32a86230656 0x194c00985b70c9a 0x92005c0070016 0x1f404f40138002))) (q (q (w 0x2d42dc4025816e 0x4c00c80dc805b 0x42dc86610c6e 0x6600582e7002e) (w 0x194c30780210c9d 0x1152010c42b0032 0x3ea01fc5b701a6 0x1641ed813d0836)) (q (w 0x10e003800b00fe 0x8dc021844b0b6d 0x6430780190042 0x29c01586508043) (w 0x64329842b0292 0x1274002402b8042 0x30c0b586510e82 0x2dc03e802501b6)))) (q (q (q (w 0x101409482a70b42 0x193c06286550056 0x194c01080170b6e 0x1c005842b0032) (w 0x17406381d8800b 0x30c053810d04a2 0x42c0d04025818a 0x11c01286510046)) (q (w 0x34c34180ed0146 0x4642d0811b0c9a 0x194c307800509da 0x314003832b0856) (w 0x2c01080170b6e 0x1bc0c240058032 0x1d403b809f01b2 0x15401f40198182))) (q (q (w 0x13ac060864f0c9a 0xb9c307800b000a 0x4f417881408043 0x1d403f805907b6) (w 0x8c18585b68047 0x13ac003860f0042 0x86173800b000a 0x304059808b0031)) (q (w 0x3200cc0c509d6 0x12943fb836b0842 0x13ac0a181d9037e 0x8403a80c10032) (w 0x16003800b000a 0xcec1c884130865 0x183c0928031097a 0x193c160801c800f)))))) (q (q (q (q (q (w 0x6605783808017 0xa4400ec4d90051 0x8e04d80488043 0x85442c849d0036) (w 0x9625c820b022e 0x24414e828d0045 0x92011c20b0eae 0x1392012c22d051a)) (q (w 0x18f416282b30136 0x6c1fe8023004a 0xb9c10a820b10b2 0x432d86610c6e) (w 0xb2011c005010a 0xb9c32f80230132 0x432d86610c6e 0x11432f4023810a))) (q (q (w 0x4c31286610c6e 0x108c0008023010a 0x8dc04082d88047 0xa608f80ec804b) (w 0x5ea015c0230c1d 0x64427881fd0a3e 0x9cc35586cf033e 0x135c416402d846e)) (q (w 0x7c05584890063 0xbc04983e909c2 0x195415284050022 0x87c32786590c66) (w 0x1934002802b046e 0x195400340118046 0x188c327864d0c66 0x8c32c8011002e)))) (q (q (q (w 0x7941448482800f 0x146410684f103d2 0x6ec1a58329053a 0xbe10587470256) (w 0x73c26684290791 0x178413280530082 0x71442c830d0d9a 0xfe069814b02e6)) (q (w 0x3b4020818b0bc1 0x1408f80d301a2 0x193432c86330caa 0x183c00385b70c9e) (w 0x9f406640418046 0x10e1c883950d82 0x10140ef876f07c9 0x14c02184b70916))) (q (q (w 0x65c02b804b02da 0x52c01f80410322 0x18cc008802f01a6 0x16dc32c860f0caa) (w 0x14327864d000e 0x8f41f2403f8046 0xa2020c26704ca 0x7e41018041031a)) (q (w 0xbc30780d3007e 0x193c00880070b6e 0x1432c86330caa 0x7ea003c0230c9a) (w 0x15b40a8836906e2 0x9c158804f0006 0xe14c832507a2 0x43c055803109c1))))) (q (q (q (q (w 0xfbc34c838f054a 0xe2c1b080710d86 0x53c24c84b50966 0x13b401682bb1002) (w 0x87c13980030c46 0x19542db802b046e 0x193400384250c66 0xe00280230cb2)) (q (w 0xe001830b0055 0x12bc32383090671 0x11342a084a30912 0x1c141f284f30192) (w 0x6240c786d90bc2 0x5a436780a3003e 0x87c19082870b3a 0x18cc32a860f046e))) (q (q (w 0x80c0fc81f30c9a 0x82c31184ed0e92 0x8c00286590006 0x20144284011800e) (w 0x442db860f01fe 0x1d24311813f09da 0x1c00181f30416 0x1401186590c9a)) (q (w 0x139408983d48007 0x132c26b859103aa 0x82c14e86e30916 0x188c10583de8023) (w 0x196400185b7002e 0x65200fc023000a 0x9e12f80d501ae 0x191a014c1c30829)))) (q (q (q (w 0xfbc0418127062a 0x132c1e186f709be 0xa7c01483d507b2 0x13c292856d004e) (w 0x107c10584250caa 0x1431986590c9a 0xac400f85a1000e 0xc00b86230566)) (q (w 0x7e01185b70c1e 0x1394013835f0ab5 0x4426b859103aa 0x7c14e86e30916) (w 0x183c10584250caa 0xc2db80170c46 0x18cc32c864d000e 0x82c33b80050046))) (q (q (w 0x19642db80170c46 0xe00180050046 0x7e02984f10bb1 0xc9c162805f0e9d) (w 0x5442e581c30052 0x82c0b9817102f6 0x13c2b685530562 0x1282013c0d30022)) (q (w 0x9c2f081950066 0x7c0698011009e 0x4400f81df0416 0xda008c0d30416) (w 0x13b406988010932 0xc01580110c46 0x18cc32c864d084a 0x1c01180050caa))))))) (q (q (q (q (q (w 0x161c3d74007855e 0x240db848b02e6 0x77c13383790076 0x1c3c686850ec6) (w 0x19643198655003e 0x193401580d3000a 0x1762004c0030046 0x1c0ef80530162)) (q (w 0xac06980090406 0x196432686550006 0x1ea001c0050046 0x3a4417827306ca) (w 0x1e14c823700a2 0x9fa004c2630d8d 0x11043a2814d02a6 0x460b9873b0f56))) (q (q (w 0xc25484530029 0x12a4007401581ba 0x2200fc0010006 0x134400d87a9020e) (w 0x118439d8191006a 0xb4c42c817302fa 0x198420f88010932 0x1fc400184e9055e)) (q (w 0x4042801f000a 0x7440264009802a 0x22416981730322 0x5400080090026) (w 0x5ea004c677000a 0x1fc436c80210032 0x3a009c3fd0a8a 0xc25480010012)))) (q (q (q (w 0xc44203807a8013 0x6600b8038802b 0x4c0f0800707c9 0x1e3c2a2855f0042) (w 0x8f400a400787fa 0x72009c4cd09a6 0x4c13083e50ebe 0x1e3c2a281730466)) (q (w 0x64315401587fa 0x90c37240198fe2 0x110410b801102a6 0x8cc00a84450ab2) (w 0x1c096801902e6 0xc25483fd0a8a 0x400287f10012 0x1e04480010cb6))) (q (q (w 0xcac1a288170c7d 0xc6c06f4011888a 0xfbc18e83170026 0x107c0b9843b02fa) (w 0x13a40f984a90022 0x18dc33081ff03ea 0x82403183b90002 0xb4c00280030012)) (q (w 0x1922008c0070112 0x409d8011012e 0x24002820900c6 0x401e80070006) (w 0x400184a9001e 0xb5a003c00b0003 0x34c06782670932 0xc6432380970b6e))))) (q (q (q (w 0x5cc20f817d0c9a 0xc00384e90002 0x43298089000a 0x52413b81c6800f) (w 0x1fdc08a802501fa 0xc14098800d0842 0x1944064812308d2 0x216c0478303055e)) (q (w 0x13ac3198655002e 0x400386230006 0x20da004c00502e6 0x34c36680cf0576) (w 0x71432380090b6e 0x183c0b9864d015a 0x188c00184eb0ca6 0x8005000e))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h60 h62 h64 h79 h81 h106 h123 h126 h127 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080349 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1194,(R u62 Z2343 62),Z4041⟩,⟨Z285,(R u85 Z1475 85),(R u101 (R u85 Z2736 85) 101),Z285⟩,⟨(R u14 Z677 14),Z1729,Z3327,(R u14 Z677 14)⟩,⟨(R (R (R Z984 u81 81) u91 91) u115 115),(R u37 Z1973 37),Z3816,(R (R (R Z984 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R u1 Z44 1),Z1219,(R u127 (R u79 Z2424 79) 127),Z4067⟩,⟨(R u1 Z414 1),(R u14 Z1517 14),(R Z2832 u63 63),(R u1 Z414 1)⟩,⟨(R u14 Z791 14),Z1784,Z3517,(R u14 Z791 14)⟩,⟨Z1026,Z2033,(R Z3907 u106 106),Z1026⟩⟩,⟨⟨(R u65 Z126 65),Z1256,(R u57 Z2490 57),Z4092⟩,⟨(R u14 Z478 14),Z1606,Z2908,(R u14 Z478 14)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1870,Z3632,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1064 85),(R u57 Z2074 57),Z3934,(R u85 Z1064 85)⟩⟩,⟨⟨Z162,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4127 u107 107)⟩,⟨Z565,Z1655,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z565⟩,⟨Z922,(R u37 Z1908 37),Z3689,Z922⟩,⟨(R u21 Z1131 21),Z2276,Z4006,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1199,(R u14 Z2347 14),Z4046⟩,⟨(R u79 Z334 79),Z1501,(R u62 Z2767 62),(R u79 Z334 79)⟩,⟨(R u14 Z688 14),Z1737,Z3359,(R u14 Z688 14)⟩,⟨Z990,(R u101 Z2000 101),Z3821,Z990⟩⟩,⟨⟨(R u65 Z70 65),Z1225,Z2439,Z4071⟩,⟨Z463,Z1527,Z2859,Z463⟩,⟨Z795,(R (R Z1812 u107 107) u115 115),Z3524,Z795⟩,⟨Z1035,Z2048,Z3913,Z1035⟩⟩,⟨⟨Z147,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2551,(R Z4104 u107 107)⟩,⟨Z512,Z1620,(R u57 Z2923 57),Z512⟩,⟨Z883,(R u37 Z1885 37),Z3641,Z883⟩,⟨(R u21 Z1077 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3983,(R u21 Z1077 21)⟩⟩,⟨⟨Z174,Z1431,Z2685,Z4136⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 (R u1 Z1666 1) 37),(R u127 Z3298 127),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R Z932 u81 81),(R u37 Z1913 37),Z3752,(R Z932 u81 81)⟩,⟨(R u21 Z1144 21),(R Z2299 u173 173),Z4022,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1203,Z2383,(R (R Z4055 u91 91) u107 107)⟩,⟨Z370,(R u62 Z1507 62),Z2776,Z370⟩,⟨(R u79 Z771 79),(R Z1763 u106 106),Z3489,(R u79 Z771 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,Z3866,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z90 1),Z1229,(R (R Z2459 u64 64) u176 176),Z4075⟩,⟨(R u14 Z470 14),Z1554,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u14 Z470 14)⟩,⟨(R u79 Z809 79),Z1831,Z3547,(R u79 Z809 79)⟩,⟨Z1039,Z2053,(R Z3924 u91 91),Z1039⟩⟩,⟨⟨Z153,(R Z1335 u89 89),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z4116 u106 106)⟩,⟨Z521,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2927 57),Z521⟩,⟨Z898,(R u101 Z1894 101),Z3647,Z898⟩,⟨(R u21 Z1083 21),Z2188,Z3990,(R u21 Z1083 21)⟩⟩,⟨⟨Z178,(R (R Z1442 u91 91) u124 124),(R (R Z2694 u115 115) u124 124),(R Z4149 u115 115)⟩,⟨Z612,(R u101 (R u65 Z1692 65) 101),(R (R Z3316 u124 124) u126 126),Z612⟩,⟨Z944,(R u101 Z1937 101),Z3757,Z944⟩,⟨(R u85 Z1171 85),Z2330,Z4029,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1213,(R u127 Z2411 127),(R Z4059 u91 91)⟩,⟨Z404,(R u62 Z1513 62),Z2806,Z404⟩,⟨Z777,Z1773,Z3496,Z777⟩,⟨Z1016,Z2028,Z3900,Z1016⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1242 57),Z2483,(R Z4084 u107 107)⟩,⟨Z474,(R u127 Z1588 127),Z2903,Z474⟩,⟨Z820,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3608,Z820⟩,⟨(R u21 Z1049 21),Z2057,(R Z3930 u107 107),(R u21 Z1049 21)⟩⟩,⟨⟨Z158,(R (R Z1339 u89 89) u122 122),(R (R Z2591 u113 113) u122 122),(R Z4120 u106 106)⟩,⟨(R Z533 u15 15),Z1650,(R u62 (R u57 Z3112 57) 62),(R Z533 u15 15)⟩,⟨Z904,(R u101 Z1901 101),Z3663,Z904⟩,⟨(R u85 Z1107 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3999,(R u85 Z1107 85)⟩⟩,⟨⟨Z184,(R u21 Z1452 21),(R u37 (R u21 Z2710 21) 37),Z184⟩,⟨Z616,Z1724,Z3321,Z616⟩,⟨Z956,(R u37 Z1969 37),Z3773,Z956⟩,⟨Z1189,(R u62 (R u14 Z2339 14) 62),Z4037,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1195,(R u14 Z2344 14),(R Z4043 u115 115)⟩,⟨(R (R Z297 u69 69) u78 78),(R u85 Z1481 85),(R u101 (R u85 Z2742 85) 101),(R (R Z297 u69 69) u78 78)⟩,⟨(R u14 Z683 14),Z1732,Z3328,(R u14 Z683 14)⟩,⟨(R (R Z985 u81 81) u115 115),(R u101 Z1986 101),Z3817,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨(R u1 Z45 1),Z1221,(R u127 (R u79 Z2428 79) 127),(R Z4068 u106 106)⟩,⟨Z459,(R u62 Z1518 62),(R u127 Z2840 127),Z459⟩,⟨(R u14 Z792 14),Z1785,Z3519,(R u14 Z792 14)⟩,⟨Z1028,Z2034,(R Z3908 u107 107),Z1028⟩⟩,⟨⟨(R u65 Z130 65),Z1288,Z2511,Z4094⟩,⟨Z479,Z1608,Z2909,Z479⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),Z3633,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1068 85),(R u57 Z2076 57),Z3935,(R u85 Z1068 85)⟩⟩,⟨⟨Z163,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2617 u52 52) u179 179),(R Z4128 u107 107)⟩,⟨Z566,Z1656,(R (R u62 (R Z3183 u58 58) 62) u190 190),Z566⟩,⟨Z923,(R u37 Z1910 37),Z3690,Z923⟩,⟨(R u21 Z1133 21),(R u37 Z2278 37),Z4017,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1200,(R u62 (R u14 Z2348 14) 62),(R Z4050 u91 91)⟩,⟨(R u79 Z344 79),(R u14 Z1503 14),(R u62 Z2768 62),(R u79 Z344 79)⟩,⟨(R u14 Z690 14),Z1750,Z3424,(R u14 Z690 14)⟩,⟨Z992,Z2011,Z3823,Z992⟩⟩,⟨⟨(R u65 Z71 65),Z1226,Z2444,(R Z4072 u115 115)⟩,⟨(R u14 Z465 14),Z1537,Z2862,(R u14 Z465 14)⟩,⟨Z796,Z1818,Z3525,Z796⟩,⟨Z1036,Z2049,Z3920,Z1036⟩⟩,⟨⟨Z149,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2560,Z4109⟩,⟨Z515,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2924 57),Z515⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),Z3642,Z894⟩,⟨(R u21 Z1078 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3985 u91 91),(R u21 Z1078 21)⟩⟩,⟨⟨Z175,Z1432,Z2686,Z4137⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 (R u1 Z1672 1) 37),(R u127 Z3299 127),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z936,(R u101 Z1934 101),Z3754,Z936⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),(R Z4023 u106 106),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1204,Z2387,(R Z4056 u91 91)⟩,⟨(R Z377 u136 136),(R u62 (R u14 Z1510 14) 62),Z2791,(R Z377 u136 136)⟩,⟨(R u79 Z772 79),Z1765,Z3491,(R u79 Z772 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2023,Z3868,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z91 1),Z1230,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z4081 u106 106)⟩,⟨(R u14 Z471 14),Z1558,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u14 Z471 14)⟩,⟨(R u79 Z810 79),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3550,(R u79 Z810 79)⟩,⟨Z1040,Z2054,Z3925,Z1040⟩⟩,⟨⟨Z155,(R (R Z1336 u89 89) u122 122),(R (R Z2588 u113 113) u122 122),(R (R Z4117 u106 106) u115 115)⟩,⟨Z522,Z1641,(R u57 Z2928 57),Z522⟩,⟨Z899,(R u101 Z1895 101),Z3649,Z899⟩,⟨(R u21 Z1085 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3993,(R u21 Z1085 21)⟩⟩,⟨⟨Z181,(R (R Z1443 u91 91) u124 124),(R (R Z2697 u115 115) u124 124),Z4155⟩,⟨Z613,(R u101 (R u65 Z1698 65) 101),Z3317,Z613⟩,⟨Z945,(R u37 Z1959 37),Z3765,Z945⟩,⟨Z1182,(R u62 Z2332 62),Z4030,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1216,(R u127 Z2416 127),(R Z4060 u91 91)⟩,⟨Z405,(R u14 Z1514 14),Z2812,Z405⟩,⟨(R u14 Z788 14),Z1774,Z3500,(R u14 Z788 14)⟩,⟨Z1020,Z2029,Z3901,Z1020⟩⟩,⟨⟨(R u1 Z104 1),(R u57 Z1245 57),Z2485,Z4086⟩,⟨Z475,(R u127 (R u79 Z1589 79) 127),Z2905,Z475⟩,⟨Z821,Z1866,Z3610,Z821⟩,⟨(R u21 Z1053 21),Z2058,Z3931,(R u21 Z1053 21)⟩⟩,⟨⟨Z159,Z1353,(R (R Z2592 u113 113) u122 122),(R Z4124 u107 107)⟩,⟨(R Z534 u15 15),Z1652,(R u62 Z3178 62),(R Z534 u15 15)⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),Z3665,Z906⟩,⟨(R u85 Z1110 85),Z2267,Z4001,(R u85 Z1110 85)⟩⟩,⟨⟨Z185,(R u21 Z1456 21),(R u37 (R u21 Z2716 21) 37),Z185⟩,⟨Z617,Z1725,Z3322,Z617⟩,⟨Z959,(R u37 Z1970 37),Z3774,Z959⟩,⟨Z1190,Z2340,Z4038,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1196,(R u62 (R u14 Z2345 14) 62),Z4044⟩,⟨(R (R Z298 u69 69) u78 78),(R u85 Z1487 85),Z2753,(R (R Z298 u69 69) u78 78)⟩,⟨(R u14 Z684 14),Z1734,Z3351,(R u14 Z684 14)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u101 Z1987 101),Z3818,(R (R (R Z988 u81 81) u91 91) u115 115)⟩⟩,⟨⟨(R u65 Z64 65),Z1222,Z2435,(R Z4069 u107 107)⟩,⟨(R u14 Z460 14),(R u62 (R u14 Z1519 14) 62),(R u127 Z2841 127),(R u14 Z460 14)⟩,⟨(R u14 Z793 14),Z1787,Z3521,(R u14 Z793 14)⟩,⟨Z1033,Z2042,Z3909,Z1033⟩⟩,⟨⟨Z139,Z1305,Z2541,Z4096⟩,⟨Z488,Z1609,Z2910,Z488⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1875 37),Z3635,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1073 85),(R u57 Z2080 57),Z3936,(R u85 Z1073 85)⟩⟩,⟨⟨Z164,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4129 u107 107)⟩,⟨Z570,Z1657,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z570⟩,⟨Z924,(R u37 Z1911 37),Z3691,Z924⟩,⟨(R u21 Z1140 21),(R u37 Z2284 37),(R Z4018 u91 91),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1201,(R u62 (R u14 Z2349 14) 62),(R Z4053 u91 91)⟩,⟨(R Z349 u69 69),(R u62 Z1504 62),(R u62 Z2770 62),(R Z349 u69 69)⟩,⟨(R (R u14 Z695 14) u142 142),Z1754,Z3428,(R (R u14 Z695 14) u142 142)⟩,⟨Z995,Z2016,Z3825,Z995⟩⟩,⟨⟨Z87,Z1227,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4073⟩,⟨(R u14 Z466 14),(R (R Z1550 u78 78) u126 126),Z2869,(R u14 Z466 14)⟩,⟨Z797,Z1819,Z3545,Z797⟩,⟨Z1037,Z2051,Z3922,Z1037⟩⟩,⟨⟨Z150,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),(R (R Z4114 u106 106) u107 107)⟩,⟨Z516,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2925 57),Z516⟩,⟨Z896,(R u101 Z1890 101),Z3644,Z896⟩,⟨(R u21 Z1080 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3987,(R u21 Z1080 21)⟩⟩,⟨⟨Z176,Z1434,Z2689,Z4143⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 (R u1 Z1677 1) 37),(R u127 Z3300 127),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z941,(R u101 Z1935 101),Z3755,Z941⟩,⟨(R u85 Z1159 85),(R u101 Z2317 101),(R Z4024 u107 107),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1205,(R (R Z2406 u15 15) u63 63),(R Z4057 u91 91)⟩,⟨(R Z378 u136 136),Z1511,Z2792,(R Z378 u136 136)⟩,⟨(R u79 Z773 79),Z1770,Z3493,(R u79 Z773 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2025,Z3895,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z92 1),Z1232,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4082 u106 106)⟩,⟨(R u14 Z472 14),(R (R Z1577 u15 15) u63 63),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u14 Z472 14)⟩,⟨(R u79 Z811 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3559,(R u79 Z811 79)⟩,⟨Z1041,Z2055,Z3927,Z1041⟩⟩,⟨⟨Z156,(R (R Z1337 u89 89) u122 122),(R (R Z2589 u113 113) u122 122),(R Z4118 u106 106)⟩,⟨Z528,Z1643,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z528⟩,⟨Z901,(R u101 Z1896 101),Z3651,Z901⟩,⟨(R u85 Z1103 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3995 u106 106),(R u85 Z1103 85)⟩⟩,⟨⟨Z182,(R (R Z1444 u91 91) u124 124),(R (R Z2698 u115 115) u124 124),Z182⟩,⟨Z614,Z1712,Z3318,Z614⟩,⟨Z946,(R u37 Z1960 37),Z3767,Z946⟩,⟨Z1187,(R u62 Z2335 62),(R Z4034 u91 91),Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1217,(R u79 Z2417 79),(R Z4061 u91 91)⟩,⟨Z406,(R u62 Z1515 62),Z2813,Z406⟩,⟨(R u14 Z789 14),Z1775,Z3505,(R u14 Z789 14)⟩,⟨Z1021,Z2030,Z3905,Z1021⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1248 57),Z2486,Z4087⟩,⟨(R u14 Z476 14),(R u127 (R u79 Z1595 79) 127),Z2906,(R u14 Z476 14)⟩,⟨Z822,Z1867,Z3612,Z822⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),Z3932,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z160,Z1355,Z2613,(R Z4125 u107 107)⟩,⟨(R u79 Z539 79),Z1653,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u79 Z539 79)⟩,⟨Z908,(R u37 Z1906 37),Z3668,Z908⟩,⟨Z1129,(R (R (R Z2270 u106 106) u107 107) u124 124),(R Z4003 u115 115),Z1129⟩⟩,⟨⟨Z186,(R u21 Z1461 21),(R u37 (R u21 Z2719 21) 37),Z186⟩,⟨(R u79 Z660 79),Z1726,Z3325,(R u79 Z660 79)⟩,⟨Z962,(R u37 Z1971 37),Z3810,Z962⟩,⟨Z1191,(R u62 Z2341 62),(R Z4039 u106 106),Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1197,(R u62 Z2346 62),Z4045⟩,⟨(R u79 Z331 79),Z1500,(R u62 Z2764 62),(R u79 Z331 79)⟩,⟨(R u14 Z687 14),Z1735,Z3352,(R u14 Z687 14)⟩,⟨Z989,(R u101 Z1995 101),Z3820,Z989⟩⟩,⟨⟨(R u65 Z69 65),Z1223,Z2437,Z4070⟩,⟨Z462,(R u62 (R u14 Z1520 14) 62),(R Z2855 u115 115),Z462⟩,⟨Z794,Z1788,Z3522,Z794⟩,⟨Z1034,Z2043,Z3910,Z1034⟩⟩,⟨⟨Z141,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2547,(R Z4103 u106 106)⟩,⟨Z499,Z1614,Z2911,Z499⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1880 37),Z3639,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2135,Z3981,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z172,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4133⟩,⟨Z576,Z1658,(R u127 (R Z3261 u125 125) 127),Z576⟩,⟨Z929,(R u37 Z1912 37),Z3694,Z929⟩,⟨(R u21 Z1142 21),(R u37 Z2290 37),Z4019,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1202,Z2382,(R (R Z4054 u91 91) u106 106)⟩,⟨Z353,(R u14 Z1506 14),(R u62 Z2771 62),Z353⟩,⟨(R u79 Z767 79),(R Z1760 u106 106),Z3488,(R u79 Z767 79)⟩,⟨Z1001,Z2017,Z3854,Z1001⟩⟩,⟨⟨Z88,Z1228,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4074⟩,⟨Z469,Z1553,Z2875,Z469⟩,⟨(R u79 Z808 79),Z1822,Z3546,(R u79 Z808 79)⟩,⟨Z1038,Z2052,Z3923,Z1038⟩⟩,⟨⟨Z151,Z1331,(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4115 u106 106)⟩,⟨Z520,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2926 57),Z520⟩,⟨Z897,(R u101 Z1892 101),Z3645,Z897⟩,⟨(R u21 Z1081 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3989,(R u21 Z1081 21)⟩⟩,⟨⟨Z177,Z1437,Z2692,Z4144⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 (R u1 Z1678 1) 37),Z3310,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z942,(R u101 Z1936 101),Z3756,Z942⟩,⟨(R u85 Z1166 85),Z2329,Z4025,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨Z35,Z1206,(R (R Z2408 u15 15) u63 63),(R (R Z4058 u91 91) u115 115)⟩,⟨Z400,(R u14 Z1512 14),(R Z2804 u126 126),Z400⟩,⟨(R u79 Z775 79),Z1771,Z3495,(R u79 Z775 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2026,Z3898,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1239 57),Z2466,(R Z4083 u107 107)⟩,⟨Z473,(R u127 Z1583 127),(R (R (R Z2885 u52 52) u64 64) u184 184),Z473⟩,⟨(R u79 Z813 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3560,(R u79 Z813 79)⟩,⟨(R u21 Z1044 21),Z2056,(R Z3929 u106 106),(R u21 Z1044 21)⟩⟩,⟨⟨Z157,(R (R Z1338 u89 89) u122 122),(R Z2590 u113 113),(R Z4119 u106 106)⟩,⟨Z532,Z1647,(R u62 (R u57 Z3111 57) 62),Z532⟩,⟨Z903,(R u101 Z1898 101),Z3661,Z903⟩,⟨(R u85 Z1106 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3997 u107 107),(R u85 Z1106 85)⟩⟩,⟨⟨Z183,(R u21 Z1449 21),Z2700,Z183⟩,⟨Z615,Z1723,Z3319,Z615⟩,⟨Z954,(R u37 Z1961 37),Z3769,Z954⟩,⟨Z1188,(R u14 Z2336 14),Z4035,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1218,(R u127 (R u79 Z2418 79) 127),Z4066⟩,⟨(R u1 Z408 1),(R u62 (R u14 Z1516 14) 62),(R Z2830 u63 63),(R u1 Z408 1)⟩,⟨(R u14 Z790 14),Z1782,Z3506,(R u14 Z790 14)⟩,⟨Z1022,Z2031,Z3906,Z1022⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1251 57),Z2487,Z4088⟩,⟨(R u14 Z477 14),(R u127 (R u79 Z1599 79) 127),Z2907,(R u14 Z477 14)⟩,⟨Z823,Z1869,Z3613,Z823⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),(R Z3933 u115 115),(R u85 Z1060 85)⟩⟩,⟨⟨Z161,Z1358,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z4126 u107 107) u115 115)⟩,⟨(R u79 Z543 79),Z1654,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u79 Z543 79)⟩,⟨Z920,(R u37 Z1907 37),Z3670,Z920⟩,⟨(R u21 Z1130 21),(R (R (R Z2273 u106 106) u107 107) u124 124),Z4005,(R u21 Z1130 21)⟩⟩,⟨⟨Z187,(R u21 Z1462 21),(R u37 (R u21 Z2720 21) 37),Z187⟩,⟨(R (R Z669 u69 69) u78 78),Z1727,Z3326,(R (R Z669 u69 69) u78 78)⟩,⟨Z968,(R u37 Z1972 37),Z3813,Z968⟩,⟨Z1193,(R u14 Z2342 14),(R Z4040 u107 107),Z1193⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

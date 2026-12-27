import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2689107 : Store4 := (node (node (node (node (node (node (lf 17314365446) (lf 15033983072) (lf 17314365446) (lf 17314365446)) (lf 15906218149) (lf 9076770979996205891734) (lf 141304157634800)) (node (lf 927837190414786694) (lf 1396146124410372118) (lf 9445746397716005191840) (lf 3440961)) (node (lf 105014166282391) (lf 125907840311429) (lf 1941613) (lf 3539303)) (node (lf 100616656707719) (lf 7449862223) (lf 2056439) (lf 1925278))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 16846151899) (lf 3514795)) (node (lf 10403111059) (lf 136901614297257) (lf 130307766132901) (lf 3195211)) (node (lf 6509830161) (lf 963883583311200390) (lf 139104127393965) (lf 3539313)) (node (lf 10920688686960707141640) (lf 62128917192783) (lf 16577650871) (lf 15301640227))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 91882494582086001678942224) (lf 1826911) (lf 3211559)) (node (lf 118208171532423) (lf 16845856923) (lf 131407143526567) (lf 3424599)) (node (lf 1351717) (lf 1925325) (lf 1080995317913600174) (lf 3383707)) (node (lf 8560118005452542083208) (lf 132505178579089) (lf 1153058410315055288) (lf 13087604776))) (node (node (lf 92368641532036) (lf 12148170899) (lf 1008928926708973774) (lf 3309873)) (node (lf 120407194820755) (lf 105015575691422) (lf 132506789388457) (lf 3490145)) (node (lf 8412490009117514285188) (lf 14832771277) (lf 141303419347153) (lf 9664552976)) (node (lf 1532067) (lf 186923151409220) (lf 141304224653501) (lf 1474667)))) (node (node (node (node (lf 1597573) (lf 1925315) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 15034163414) (lf 3162371)) (node (lf 114908697059469) (lf 105015777091735) (lf 1859683) (lf 3547567)) (node (lf 122606218076311) (lf 1630279) (lf 13429734148749317144652) (lf 3342701)) (node (lf 127005875364007) (lf 14966989007) (lf 2056419) (lf 11274616867))) (node (node (node (lf 2617319431) (lf 131956428636256) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 9224371956933029675162) (lf 3326231)) (node (lf 14161240211) (lf 136351858458792) (lf 1062975421309026468) (lf 3342667)) (node (lf 15100813471) (lf 180325276237892) (lf 7584211047) (lf 3252619)) (node (lf 1333091880732491784) (lf 62128917192781) (lf 3080313) (lf 876579))) (node (node (node (lf 2751537159) (lf 16643981419) (lf 2751537159) (lf 2751537159)) (lf 97318390276241) (lf 6510338135) (lf 3408169)) (node (lf 963857191810515078) (lf 12685107381) (lf 9076870068535266394278) (lf 3359067)) (node (lf 99517413531813) (lf 1794243) (lf 62129856946225) (lf 3506559)) (node (lf 368675) (lf 1080978823360118928) (lf 1007707) (lf 126455112319016))) (node (node (lf 11611021453) (lf 6863008549520194945170) (lf 53332555735073) (lf 3359031)) (node (lf 14832328845) (lf 175925887369248) (lf 1080992019110461608) (lf 3309923)) (node (lf 56628003282983) (lf 15906480325) (lf 9445818464107210014896) (lf 16912613392)) (node (lf 3288703013) (lf 1540282755446358038) (lf 1153060609606779068) (lf 2064564)))) (node (node (node (node (lf 1335443) (lf 123159664394326) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 6376104027) (lf 3252619)) (node (lf 114908697043081) (lf 7010591510958326464662) (lf 1876069) (lf 3342663)) (node (lf 7010483411371519295630) (lf 5839052807) (lf 132507057823949) (lf 3309935)) (node (lf 8486322024707362447522) (lf 16040714439) (lf 1859763) (lf 12214255651))) (node (node (node (lf 4765048839) (lf 15301697636) (lf 4765048839) (lf 4765048839)) (lf 7583703087) (lf 1567305453124927564) (lf 3473689)) (node (lf 5838659591) (lf 12819341499) (lf 61029808136231) (lf 3342673)) (node (lf 303139) (lf 180325276221448) (lf 7449927759) (lf 3449251)) (node (lf 128104984289447) (lf 7583965201) (lf 141303956300009) (lf 16107044899))) (node (node (node (lf 139273) (lf 136355548954736) (lf 139273) (lf 139273)) (lf 797232803100295312) (lf 12913153249393756520526) (lf 3522857)) (node (lf 270345) (lf 139100905971885) (lf 9076870067985174806694) (lf 3277151)) (node (lf 125906229469349) (lf 5436448837) (lf 1657386792662171696) (lf 92368640737296)) (node (lf 483363) (lf 6107619411) (lf 16980598971) (lf 136350717116456))) (node (node (lf 13758734477) (lf 103366442524850) (lf 1585320401323032608) (lf 3506487)) (node (lf 120957017735308) (lf 1630403) (lf 893035) (lf 3457381)) (node (lf 56628540203047) (lf 8707854109071898083468) (lf 9445818463007429755056) (lf 1474718)) (node (lf 4094009381) (lf 122610110881991) (lf 210014909087838) (lf 125356540198966)))) (node (node (node (node (lf 11074084997) (lf 15772336214) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 14967087323) (lf 3350935)) (node (lf 7674638247921714299016) (lf 9076653869361651826838) (lf 1603340847750594596) (lf 3457353)) (node (lf 8191210140627843072142) (lf 127008023109831) (lf 132507057627309) (lf 3441009)) (node (lf 26940786663461) (lf 8781650092566125265038) (lf 16712130775) (lf 14362001443))) (node (node (node (lf 13355786375) (lf 16913301604) (lf 13355786375) (lf 13355786375)) (lf 3288670225) (lf 139103322218701) (lf 3227941)) (node (lf 100615985488019) (lf 12819325107) (lf 1612349146650951718) (lf 3490133)) (node (lf 1351843) (lf 1486246157188972620) (lf 132507192058031) (lf 3187075)) (node (lf 101716705222793) (lf 123709085573265) (lf 141303956185273) (lf 2064419))) (node (node (lf 92918464454789) (lf 3959873587) (lf 123710025162911) (lf 3309867)) (node (lf 14698143899) (lf 105015642808479) (lf 136905372803303) (lf 3375457)) (node (lf 125905692565637) (lf 7315497029) (lf 1657386792527724592) (lf 117657408552976)) (node (lf 1532077) (lf 981902380672499858) (lf 141304224768189) (lf 14362771542))) (node (node (lf 96217938927759) (lf 1499191) (lf 141302345441489) (lf 3309885)) (node (lf 120958896832652) (lf 630853) (lf 1941739) (lf 3408231)) (node (lf 88859811120685952352403462) (lf 7449747535) (lf 811091) (lf 15033679968)) (node (lf 12685025453) (lf 122609976533143) (lf 141304224751857) (lf 131953610063926))))) (node (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 9076798002144061472918) (lf 141304157634784)) (node (lf 927837191354310790) (lf 170427993604118) (lf 9445746397716005126304) (lf 3473729)) (node (lf 122606352326807) (lf 125358017388738) (lf 62129722662989) (lf 3178861)) (node (lf 127005875314855) (lf 7449731087) (lf 2023651) (lf 16107421808))) (node (node (node (lf 882795696314450053) (lf 126458870415456) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819226767) (lf 14967070875) (lf 3547567)) (node (lf 12013723795) (lf 136901614280873) (lf 1062977070778040516) (lf 3244363)) (node (lf 794657) (lf 1035941177349128326) (lf 8855504637150434525356) (lf 3359091)) (node (lf 1333091880732508196) (lf 53331750412305) (lf 2039929) (lf 15302156388))) (node (node (node (lf 13356032135) (lf 16913317990) (lf 13356032135) (lf 13356032135)) (lf 97318524493969) (lf 53332690034775) (lf 3309863)) (node (lf 118209782210711) (lf 9224227824150620029082) (lf 127008828350631) (lf 3473751)) (node (lf 55528357437477) (lf 1695939) (lf 1076488969238724782) (lf 3408255)) (node (lf 8560118009301034123400) (lf 132506252353681) (lf 1121531562716496056) (lf 117659019165736))) (node (node (lf 9731940485) (lf 12550856883) (lf 1008928926708908190) (lf 3195187)) (node (lf 120409073901723) (lf 175925887369248) (lf 136904835899561) (lf 3514795)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 141303419347121) (lf 15771762704)) (node (lf 1925307) (lf 1761367) (lf 139104127525053) (lf 1925300)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 16644776150) (lf 3187075)) (node (lf 88520417992841) (lf 101717107859607) (lf 6913040483) (lf 3211591)) (node (lf 105014032031887) (lf 5839118407) (lf 13429734148749316948012) (lf 3211631)) (node (lf 127005338427527) (lf 16040730831) (lf 2056403) (lf 11275624488))) (node (node (node (lf 4764803079) (lf 136354475212896) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 1810525) (lf 3375385)) (node (lf 945853788618670227) (lf 4094124083) (lf 1062977070777794724) (lf 3391821)) (node (lf 123705863954577) (lf 1477224662940811272) (lf 62129856897071) (lf 3375481)) (node (lf 97318121824421) (lf 53331750395921) (lf 3080313) (lf 1925155))) (node (node (node (lf 73735) (lf 16644923512) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 6510338127) (lf 3424553)) (node (lf 270359) (lf 139100906021045) (lf 8781695141208057757862) (lf 3277149)) (node (lf 95119098552453) (lf 1925339) (lf 62129856716849) (lf 3539327)) (node (lf 483373) (lf 1728595) (lf 1007675) (lf 11275165736))) (node (node (lf 13758505101) (lf 101716973740197) (lf 1585320401457348688) (lf 3408183)) (node (lf 14832607387) (lf 21475229728) (lf 1117024664621465768) (lf 3342691)) (node (lf 30239321546759) (lf 13758931085) (lf 8892402629997261095088) (lf 1294371)) (node (lf 4094042157) (lf 1540278906820018198) (lf 1139548160517701820) (lf 13087719478)))) (node (node (node (node (lf 1597587) (lf 125358687682646) (lf 1597587) (lf 1597587)) (lf 11142328842871013425166) (lf 8255152219) (lf 3260675)) (node (lf 97317584773257) (lf 9076653869361651925158) (lf 59930162520101) (lf 3375433)) (node (lf 8191075032088930599054) (lf 6912794631) (lf 132507057823917) (lf 3342703)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 1728691) (lf 12215148598))) (node (node (node (lf 9597689991) (lf 15772450916) (lf 9597689991) (lf 9597689991)) (lf 3288703017) (lf 139103322218715) (lf 3490073)) (node (lf 5838921751) (lf 12685107379) (lf 1612349146651181126) (lf 3375445)) (node (lf 319523) (lf 647245) (lf 7449927727) (lf 3473785)) (node (lf 101716168335497) (lf 62128917192721) (lf 141303956299961) (lf 16107462768))) (node (node (node (lf 2751602697) (lf 16913399920) (lf 2751602697) (lf 2751602697)) (lf 1080961229026328744) (lf 123710025195735) (lf 3162411)) (node (lf 153933775552520) (lf 16980091061) (lf 132506789404901) (lf 3293535)) (node (lf 125905424130181) (lf 6241787981) (lf 13577312605488510795824) (lf 12080775184)) (node (lf 876603) (lf 14698602707) (lf 16846119099) (lf 16912810024))) (node (node (lf 918828891648401540) (lf 101167217918116) (lf 141302345490649) (lf 3522871)) (node (lf 120958896832666) (lf 1728707) (lf 909419) (lf 3506533)) (node (lf 56628540137479) (lf 1695823) (lf 1007715) (lf 12215107638)) (node (lf 7315234853) (lf 119311441649815) (lf 25636585582) (lf 126456051843126)))) (node (node (node (node (lf 13221568645) (lf 131955757547606) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 14832853203) (lf 3416479)) (node (lf 7674638256168252850316) (lf 9076653868811560468630) (lf 1603336999258325028) (lf 3490121)) (node (lf 8191210140077751713934) (lf 118211393151111) (lf 139104127590605) (lf 3457393)) (node (lf 22542605918217) (lf 1712209) (lf 16712130743) (lf 14362632278))) (node (node (node (lf 11208351879) (lf 15435915366) (lf 11208351879) (lf 11208351879)) (lf 7583703081) (lf 15101305037) (lf 3260709)) (node (lf 118208171532435) (lf 12819325083) (lf 131407277777095) (lf 3539285)) (node (lf 1368227) (lf 1695949) (lf 132507191861423) (lf 3219847)) (node (lf 128105521225897) (lf 132505178595473) (lf 141303956054201) (lf 2064547))) (node (node (lf 79174032212100) (lf 1378133375436873762) (lf 123710025097375) (lf 3326251)) (node (lf 12550627475) (lf 105015844192430) (lf 132506789404841) (lf 3408225)) (node (lf 125906229436549) (lf 7315628109) (lf 141303419363565) (lf 123154966773776)) (node (lf 1925293) (lf 761939) (lf 139105067180253) (lf 15033860192))) (node (node (lf 113810124972175) (lf 30239992635415) (lf 141302345441441) (lf 3350935)) (node (lf 105014166282395) (lf 6778626117) (lf 1958123) (lf 3424615)) (node (lf 100617059377319) (lf 6375989319) (lf 811059) (lf 15302115428)) (node (lf 15906250925) (lf 9076798002144061571270) (lf 141304224751841) (lf 136351656640566))))) (node (node (node (node (node (lf 1204357) (lf 15436636262) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 9076798001593970114710) (lf 141304157569248)) (node (lf 1187857) (lf 101717107957927) (lf 9445746397715736690848) (lf 3506497)) (node (lf 87421577519247) (lf 112163408068740) (lf 62129722662957) (lf 3244397)) (node (lf 127004935774343) (lf 100949364644900102929432590) (lf 2023635) (lf 16644292728))) (node (node (node (lf 1105927) (lf 15033262176) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 14698569883) (lf 3383707)) (node (lf 14161207443) (lf 101717040857256) (lf 1062977070778040484) (lf 3260747)) (node (lf 6509830161) (lf 5436399685) (lf 9298240007368015970476) (lf 3391859)) (node (lf 1333088032240467976) (lf 6510223437) (lf 3080313) (lf 15435874339))) (node (node (node (lf 7305658333200028598407) (lf 16107044971) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030849705) (lf 6510338139) (lf 3326247)) (node (lf 118209782145159) (lf 1548349) (lf 131407143297191) (lf 3490135)) (node (lf 1315075283132653602) (lf 1794255) (lf 1974385) (lf 3441023)) (node (lf 8560118009301034107016) (lf 1080987069898670284) (lf 1153058409375531192) (lf 123156577386536))) (node (node (lf 95117487743109) (lf 12282388627) (lf 1843297) (lf 3277107)) (node (lf 981886983952621714) (lf 21475328048) (lf 136905372803241) (lf 3539297)) (node (lf 1368103) (lf 14027432077) (lf 141303419314353) (lf 131951059927056)) (node (lf 1053944579064430754) (lf 52232641372183) (lf 1153060609606910172) (lf 16107602032)))) (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (lf 7449485359) (lf 16644833497) (lf 3195139)) (node (lf 114908697059465) (lf 105015642841255) (lf 13060772241828668530722) (lf 3227975)) (node (lf 122606218076303) (lf 6912860231) (lf 13429720636300764741676) (lf 3244399)) (node (lf 127005875298439) (lf 14027448463) (lf 2056371) (lf 1474595))) (node (node (node (lf 2617434119) (lf 16913268832) (lf 2617434119) (lf 2617434119)) (lf 3288719401) (lf 6510321755) (lf 3408153)) (node (lf 1237015) (lf 8254890043) (lf 1892455) (lf 3359055)) (node (lf 15100813457) (lf 180324605132808) (lf 7584211023) (lf 3408249)) (node (lf 101716168335525) (lf 7584096337) (lf 3080313) (lf 1335403))) (node (node (node (lf 2751537159) (lf 2064491) (lf 2751537159) (lf 2751537159)) (lf 132503030833297) (lf 6376087639) (lf 3457321)) (node (lf 188425) (lf 16980091067) (lf 9076843046387410583718) (lf 3342685)) (node (lf 125905692598437) (lf 1053962173398220994) (lf 62129722499121) (lf 10604380176)) (node (lf 876589) (lf 712787) (lf 8255135803) (lf 15771959336))) (node (node (lf 112711552868493) (lf 103916265447589) (lf 1585320401457348640) (lf 3424567)) (node (lf 14832607373) (lf 175925887369248) (lf 1117024664621449384) (lf 3375461)) (node (lf 56628540153895) (lf 15906611405) (lf 9445818464107209818288) (lf 1335454)) (node (lf 3288702989) (lf 1540282755446259734) (lf 1153060608667254972) (lf 117659958689846)))) (node (node (node (node (lf 873787397950718084) (lf 126458199326806) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702695) (lf 8255168603) (lf 3293443)) (node (lf 6493974569610265067656) (lf 9076653869361651925142) (lf 59930162274341) (lf 3408201)) (node (lf 8191210140627843104918) (lf 56630687883271) (lf 139104396091597) (lf 3375473)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 1126035161941164210) (lf 1597475))) (node (node (node (lf 10134560903) (lf 131956697071716) (lf 10134560903) (lf 10134560903)) (lf 3288702993) (lf 15101305051) (lf 3522841)) (node (lf 47832446984199) (lf 12685107355) (lf 1612349146651181094) (lf 3391829)) (node (lf 417827) (lf 745551) (lf 110620845065368920025317422) (lf 3506553)) (node (lf 97318121808009) (lf 101553901350691461298487312) (lf 136905775325369) (lf 16643981347))) (node (node (node (lf 335881) (lf 16913465464) (lf 335881) (lf 335881)) (lf 1080961229026328720) (lf 123710025195679) (lf 3195179)) (node (lf 10671579283) (lf 16980091053) (lf 136904835916005) (lf 3318163)) (node (lf 99517413499013) (lf 7315529805) (lf 13577312605488510795824) (lf 100065222246416)) (node (lf 10994736881380318609442) (lf 14430134419) (lf 1135045110511911098) (lf 12215287862))) (node (node (lf 87420906365063) (lf 103366241173668) (lf 123709890961617) (lf 3178813)) (node (lf 990895282853200012) (lf 1859779) (lf 876643) (lf 3539301)) (node (lf 88858040197222780681601030) (lf 5436465223) (lf 1007699) (lf 1597598)) (node (lf 7315365933) (lf 122609976631495) (lf 25636585566) (lf 12214689846)))) (node (node (node (node (lf 11074117765) (lf 136353804124246) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 16846135515) (lf 3449251)) (node (lf 7674638256168252850312) (lf 101717107974313) (lf 13134568224772871192612) (lf 3539273)) (node (lf 1318945) (lf 127007486173319) (lf 139104127590573) (lf 3482023)) (node (lf 26940786663433) (lf 6510223439) (lf 16577781975) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 15772467302) (lf 13355835527) (lf 13355835527)) (lf 62125695639569) (lf 16980386013) (lf 3309861)) (node (lf 118209782145171) (lf 16845889723) (lf 128108608413863) (lf 3359063)) (node (lf 1466531) (lf 1679555) (lf 131407143362735) (lf 3416479)) (node (lf 8560118009301034123428) (lf 132506252353741) (lf 1153058410315186392) (lf 12080971816))) (node (node (lf 92368171745412) (lf 12282405043) (lf 122610245099679) (lf 3457327)) (node (lf 14698111123) (lf 105015844192414) (lf 136904835915945) (lf 3440993)) (node (lf 6641602578041397330052) (lf 100344827939109294114897932) (lf 132507192107217) (lf 125353990062096)) (node (lf 1532079) (lf 680005) (lf 139105067180221) (lf 15302295652))) (node (node (lf 96217938911367) (lf 170427993702438) (lf 9445746397716005191888) (lf 3375425)) (node (lf 122606352326811) (lf 827461) (lf 1925347) (lf 3457383)) (node (lf 96218610196615) (lf 7449731143) (lf 679987) (lf 15436333158)) (node (lf 12684992677) (lf 8191327264458147414166) (lf 141304224686305) (lf 16912924726))))) (node (node (node (node (node (lf 1335429) (lf 1597547) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 136904298930391) (lf 141303889133792)) (node (lf 44533509398537) (lf 105015777091751) (lf 9445746396616225063072) (lf 3522881)) (node (lf 105014032031895) (lf 125357547602052) (lf 62129722466349) (lf 3309933)) (node (lf 100617059360903) (lf 14027448519) (lf 2023603) (lf 2064542))) (node (node (node (lf 1543577607) (lf 15772418144) (lf 1543577607) (lf 1543577607)) (lf 16040452239) (lf 16846119067) (lf 3277079)) (node (lf 12013756563) (lf 136351858475176) (lf 1044961022799544484) (lf 3293515)) (node (lf 10805829777) (lf 5436383241) (lf 1957999) (lf 3539315)) (node (lf 1333091880732508168) (lf 7583965261) (lf 3080313) (lf 15436374118))) (node (node (node (lf 1122313) (lf 16108052592) (lf 1122313) (lf 1122313)) (lf 132503030849681) (lf 53332690001999) (lf 3375401)) (node (lf 819742003734659206) (lf 173726931304492) (lf 9076870068535266394310) (lf 3539287)) (node (lf 1315106069726666786) (lf 1925327) (lf 62129856946257) (lf 3473791)) (node (lf 385069) (lf 1008921229322190992) (lf 2056315) (lf 125355600674856))) (node (node (lf 112709673787525) (lf 12550824083) (lf 53332690051153) (lf 3309875)) (node (lf 12684894363) (lf 21475328032) (lf 1117024664621465828) (lf 3162467)) (node (lf 30239724216359) (lf 14832738501) (lf 9445818464107210014928) (lf 136349106503696)) (node (lf 1417261) (lf 1540282755446358086) (lf 1153060609606910140) (lf 16644472952)))) (node (node (node (node (lf 1597575) (lf 2064579) (lf 1597575) (lf 1597575)) (lf 3154436111) (lf 1794139) (lf 3227907)) (node (lf 97316510998665) (lf 105015642742935) (lf 15504023779) (lf 3260743)) (node (lf 105014031999119) (lf 6912925767) (lf 139104396091621) (lf 3285391)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 1859795) (lf 1474723))) (node (node (node (lf 4764917767) (lf 126459138850916) (lf 4764917767) (lf 4764917767)) (lf 3288719377) (lf 6510321741) (lf 3424537)) (node (lf 3691175943) (lf 3959840795) (lf 61029808365607) (lf 3178833)) (node (lf 1335331) (lf 180325276237832) (lf 7584210991) (lf 3424633)) (node (lf 101716705222823) (lf 6510223377) (lf 3080313) (lf 1925283))) (node (node (node (lf 2751602697) (lf 2064619) (lf 2751602697) (lf 2751602697)) (lf 132503030800529) (lf 6376054863) (lf 3506473)) (node (lf 2214780937) (lf 12685058221) (lf 9076870068535266164902) (lf 3211615)) (node (lf 99517145063557) (lf 1679437) (lf 1657386792662171728) (lf 10939924496)) (node (lf 483375) (lf 745555) (lf 16980599003) (lf 131952670539816))) (node (node (lf 13758472325) (lf 846777897163571364) (lf 1585320401457250336) (lf 3473719)) (node (lf 103364831690892) (lf 1614019) (lf 1925227) (lf 3391845)) (node (lf 56627600613383) (lf 15906480269) (lf 9445818464106941382832) (lf 11275583528)) (node (lf 7315267629) (lf 119311441748167) (lf 8255299679) (lf 123157516910646)))) (node (node (node (node (lf 9463472261) (lf 14362173526) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 104576584825608357357961242) (lf 3326211)) (node (lf 7674566190327676371080) (lf 9076626847213796245654) (lf 1603340847750594628) (lf 3424585)) (node (lf 8191210140627843104910) (lf 12027736550504854511622) (lf 139104396091565) (lf 3408241)) (node (lf 1384489) (lf 16040714383) (lf 16712130791) (lf 1597603))) (node (node (node (lf 11208302727) (lf 136354743648356) (lf 11208302727) (lf 11208302727)) (lf 7583703085) (lf 16980353243) (lf 3178789)) (node (lf 1252047979033059334) (lf 16845873339) (lf 1612345298024710182) (lf 3473749)) (node (lf 811043) (lf 876623) (lf 132507192058063) (lf 3539321)) (node (lf 128104984289445) (lf 132506252353743) (lf 141303956185305) (lf 16644333688))) (node (node (lf 92918464454791) (lf 1466419) (lf 123710025162959) (lf 3244331)) (node (lf 12550660251) (lf 105015911309471) (lf 128108608659625) (lf 3342687)) (node (lf 125906229502117) (lf 6241755205) (lf 1657386792661942320) (lf 13087408144)) (node (lf 1433773) (lf 14698569875) (lf 141304224768237) (lf 1597620))) (node (node (lf 113809185431687) (lf 103366442524836) (lf 141302345474265) (lf 3244349)) (node (lf 120958896783500) (lf 1613893) (lf 1007723) (lf 3359079)) (node (lf 88859811084653856798556166) (lf 6376005711) (lf 1007667) (lf 14362591318)) (node (lf 11879686309) (lf 118211661586583) (lf 25636487262) (lf 15772074038)))) (node (node (node (node (lf 13221601413) (lf 16913186902) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 14967070931) (lf 3482023)) (node (lf 7674638256168252833928) (lf 136901614297269) (lf 1603340847750348836) (lf 3162443)) (node (lf 270353) (lf 127008023044231) (lf 130307497500845) (lf 3506545)) (node (lf 26940786647049) (lf 7583965263) (lf 16577781943) (lf 15033720928))) (node (node (node (lf 11208417415) (lf 131956831289446) (lf 11208417415) (lf 11208417415)) (lf 7583703057) (lf 16980353229) (lf 3326245)) (node (lf 100615985488007) (lf 12550824091) (lf 131407143526599) (lf 3408215)) (node (lf 1859747) (lf 1794253) (lf 1080995317913796782) (lf 3359103)) (node (lf 8560081976655523119240) (lf 123709085556881) (lf 1153058410315186360) (lf 100066832859176))) (node (node (lf 92368641532038) (lf 12550840499) (lf 122609976598687) (lf 3211569)) (node (lf 14698373275) (lf 105015844126878) (lf 136905372803301) (lf 3473761)) (node (lf 8412526040113757855906) (lf 14027432133) (lf 141303419363505) (lf 126453501706256)) (node (lf 1925295) (lf 761925) (lf 141304224653533) (lf 15436513382))) (node (node (lf 113811198828687) (lf 170427993702422) (lf 8302034753247350751392) (lf 3408193)) (node (lf 88521357582479) (lf 6778626117) (lf 2056427) (lf 3506535)) (node (lf 127005338443943) (lf 5302181903) (lf 1666398938913718322) (lf 1294443)) (node (lf 11611185293) (lf 9076798002144061571222) (lf 141303956250849) (lf 14362894422))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6242bc30f07cd 0x1b72148c2910b0e 0xb3c13b42998e62 0x97414a485982aa) (w 0x21760a7827690b7 0xf8242fc3cd07d1 0x15d42fa48618aea 0x464020839890c7)) (q (w 0x85c10d80e508b6 0x1cf4377486583ba 0x127c434c71710cf 0x1d0435e486b8ab2) (w 0x19a2437c69310db 0x21ce31588718e82 0x21d61b5836701ed 0x132243bc0490001))) (q (q (w 0x17ca43cc5870b22 0xad4072487b8a52 0x9fa15ac0f101f2 0x21fe2fa887d8aee) (w 0x187431087450ce2 0xd32440c6c10d8a 0xfa2441c45b08aa 0x167419148858afa)) (q (w 0x1cfa443c3fd07fe 0x35407748898e82 0xff42c284029117 0x189439f85f687fb) (w 0x1fa428787dc8807 0x16042f2488d8fca 0x224624584b2911f 0x16a439f87410e55)))) (q (q (q (w 0x187439785aa9127 0x1aca44bc6dd112b 0x1a8244cc6bd0e82 0x1d0436c489b8e76) (w 0x11bc44fc73f113b 0x1894391857e9143 0x1bf438e86c28e47 0x22962bc849a9147)) (q (w 0x1b6c453c73d0d69 0xf9c44e86bc9153 0x100e20186d8913b 0x1a14370c6e30dc1) (w 0xffa456c46f1157 0x15d42f848af88b2 0x20cc0f248b187ce 0x22ce09c814902a2))) (q (q (w 0x1a0245ac1850089 0x22de1758895912a 0x1cfc312867d05d5 0x22ee438867c9173) (w 0x9c245ec2eb04fa 0x83c13e48bf8b0e 0x23061b785ea841f 0x1c52461c66904f9)) (q (w 0x143c2f648c58e82 0x225e44b846e918f 0xce432c86d50d4d 0x16642e048c983aa) (w 0x23360c082969197 0x9c2467c59b0b81 0xe0c45848d184c2 0xb142f4437f86fe))))) (q (q (q (q (w 0x75430c865a8707 0x22c643183e68cb7 0xbaa469c2d30bd1 0x14a42fb48ad915a) (w 0x235e34082ea91ab 0x186431448d98c3a 0x236e0fb81e48c53 0x20363db880d0029)) (q (w 0x237621f85150bd9 0x237e378871d0d6d 0x133a470c0d50029 0x9c2471c1830b3e) (w 0x5ec14848e585a6 0x239612e88e491cf 0x1ae245cc8b90bed 0xa8c2df46b98dc6))) (q (q (w 0x4e409d81c091d3 0x23b628085ec91d7 0x1a04397c7310e5d 0x23c622c83fc91df) (w 0x17d2479c7410ded 0x143c2b348f58b92 0x16142c9829691ef 0x23ee2bb85f491f3)) (q (w 0xd3247ec5cf0851 0x19640ea48ff886e 0x2316462873e8cb3 0x187c39949018be6) (w 0x234a30fc71b0b4e 0xe442a14903887a 0xf5c06e8428920b 0x189437b84b2920f)))) (q (q (q (w 0xfa2484c48b0a52 0x1dd400a490b90c6 0x168414b476d8eda 0x4ec09e87930eeb) (w 0x243e0ee8268921b 0x1752488c8bb05cd 0x244e0ef81dd0842 0x221c48ac4410be9)) (q (w 0xa0c13e80ad0aee 0x19f431286690e7e 0x1894461491785d6 0x2446488827c9187) (w 0x246632587310d01 0xda4292491b85da 0xe3c2118460923b 0x1652088c1190222))) (q (q (w 0x11241f3491f8ba6 0x1d1436288b09243 0x19b4338861d0c42 0x1b02491c44904fa) (w 0xf9c360c7450e62 0x15dc2be85f5124b 0x462491c4491246 0x1cc434b4927824e)) (q (w 0xcbc495c6dd1253 0x19b2497c46f125b 0x9f43a2866d8e62 0x1ca430749318bea) (w 0x24d600086571267 0x128c25382010a49 0x7ec10081c4926f 0xb440f249398a4a)))))) (q (q (q (q (q (w 0x24f6398864a9277 0x1a8a49dc2cb1275 0x24ce19c80011266 0x165414a82bd0ba9) (w 0x974139493f84ca 0x1ad439e86949283 0x36421b84289287 0x251e28d84a4928b)) (q (w 0x99c4a4c5d10b29 0x53400a81e51297 0x146c25184a50602 0x253e2bd827c929b) (w 0x254616682d503c9 0x3e247fc43f11fd 0x241a4a9c8ff12a2 0x18c1a680150b9e))) (q (q (w 0x20447f895300d6 0xb6a4aac13b043e 0xaee08c81130576 0x2aa30bc6190c2d) (w 0xb1413b461984c2 0x7ec2b1891c92af 0x54425281c5094e 0x15f413e491d8546)) (q (w 0x15e424b495987c2 0x186c35a86ef07c2 0xb5c0fe81e492b7 0x97442d827304e2) (w 0x257e12e827092bb 0x1b124b0c2630b29 0x259633889638dc6 0x259e13582850549)))) (q (q (q (w 0x25a642e88d10029 0x16524b5c26303c9 0x14840f2496d8b9e 0x17a42e785d1069a) (w 0x25be47f89510bda 0x11ba4b8c4090b79 0x22ac1734973875a 0x227644e846c92eb)) (q (w 0x48c4bbc3ad08e1 0xe1c28c834c92f3 0x1466178856f0ad2 0x25ee2b781fb0acd) (w 0x69a48dc91b034d 0x1884327897d8476 0x25fe1d6832f0d36 0x2594140498180aa))) (q (q (w 0x260e311869c92cb 0x193c4c2c6e30d35 0x26260938114930f 0xcba31ac6230c69) (w 0x2b4069498b80aa 0x263e2cb85be931b 0x24c8c2fd07c1 0x159a4c9c6110c1e)) (q (w 0x250c19649958736 0x1f1c4c08834932f 0x266e17e832c9333 0x10224cec0d70229) (w 0xf4c48f499f88ca 0x14440f2834d1343 0xcb24d1c4f90a26 0xbf43ee49a580aa))))) (q (q (q (q (w 0x26a6280856a934f 0x4385873b0c19 0x2bc22584f30a6a 0xa0c2fa85f3026a) (w 0xbf43f849ab84fa 0x26be11582ea935b 0x4ec0c4896b0529 0x26c414689a29363)) (q (w 0x13e4289813b0312 0xcfc1a0893e851b 0x12940108015060a 0xca2146c28d0946) (w 0x11c436e861d0d2e 0x268e12e826e927f 0xa6623882990c95 0x98c325c2bd0b29))) (q (q (w 0x62409d81e51362 0x26d612e87e29367 0x19ca328c6230ca1 0x26de13e86238c46) (w 0xcba4dcc17f03c9 0x7524ddc055075a 0x55c4d14935926a 0x6c1b48304937b)) (q (w 0x54448e84a5094e 0x270614f8940937f 0x6824e1c92b08e1 0x1d9411c83af0532) (w 0x686091805512fe 0xa6602a897f0fc9 0x125a32bc65703a9 0x1a8c19c497f8ae6)))) (q (q (q (w 0xb3c16481e4938b 0x1c6e38e871a938f 0x11c42ac89c98dbe 0xeb417e893e9397) (w 0xbf4194493f8f8e 0x63c2e88960939b 0x25ec10a81af03ca 0x9d24bdc13b0ade)) (q (w 0x274646989cf8b1a 0xa8c3e949d385a6 0xa8c4b449d58fd2 0x7941ea894a93af) (w 0x252e0a9814d002a 0x17b413681fd02b9 0x128c010830506ce 0x259e0d6896693b3))) (q (q (w 0x10ac1b080990341 0x1a520d0c5ed0ad2 0x277624f89db90ce 0x145441a82fd134a) (w 0x6400e81a10a02 0x6864c0814102c2 0x21aa4ecc51b13b1 0x1d443e7823f0766)) (q (w 0x6417e80990342 0x5844cc821f042a 0x17741b7836303ca 0x4ec28085210a2a) (w 0x174427f814102ca 0x21ae17888fe8343 0x277e13681fd02bd 0x27640d0886b0bda))))))) (q (q (q (q (q (q (w 0x16542e784ff069a 0x4ec18482f112ce 0x16f41f785bf035a 0x130c26284bd0b2e) (w 0x27344cc41a18632 0x11bc36e861d0d2e 0x19440d2486b8246 0x1ef24ecc9a50d3a)) (q (w 0x5940d6829f0532 0x17404c49e18612 0x278e010835f06d6 0xbf44f2c9850651) (w 0x2640d2839b0c9e 0x5844cc8019003a 0x8e43b289e30946 0x1544c087f9122e))) (q (q (w 0xbc418481410246 0x74093809493cf 0x278c25181610032 0x245c11f876f0ea2) (w 0x8544f387cf0f7e 0x27840c781d7043e 0x165427f85cf069a 0x10c09d859705e2)) (q (w 0x16ec18c84c3097a 0x17e40d6812312ce 0x24fa4f0c1650342 0x10ac09183091302) (w 0x24fc42388fe927f 0x8425189df0bd6 0x27842c583d5002a 0x12f4021813b05e2)))) (q (q (q (w 0x17e40d683190986 0x192249fc1650342 0x69424f89df90ce 0x1f3c41a805505fa) (w 0xbf44ee89cc93c3 0x146c4f08999075a 0x175c2ca83d3069a 0x259c49f84f90a02)) (q (w 0x165c18482f1035a 0x50418c84c302ca 0x238249fc1a10bf2 0x9c40af48e18042) (w 0x1dbc08d88e10946 0x57e2ca85d70bb2 0x8fc3a889270edd 0x19a4312867d05d6))) (q (q (w 0x8740af825704fa 0x63c3df81d7043e 0x254a0afc1650276 0x23860ff87cd05e2) (w 0xa5416f80fb0155 0x764178801504ca 0x26040aa87bc81f7 0x3ec470415582ca)) (q (w 0x57c0c489b302aa 0xc2409189810f9a 0xfbc1f881650276 0x24fc2cb85c307e6) (w 0x12f426183190342 0x9c207dc2f10086 0xbf44ec415583fa 0x16520afc0551332))))) (q (q (q (q (w 0x26cc2eb818f121e 0x840ac84a302b6 0x56609d8597000a 0x1654470c5d904e1) (w 0x56400a829904c2 0x3ec3e7884702be 0x59409d830905e2 0x17e40a084c30086)) (q (w 0x170c1f783f30342 0x3ee25e8597127e 0x524130894903c9 0x4ec42387e502b3) (w 0x9f43ea415f82fe 0x19a4377849b0af6 0x1a4c34a86250c36 0x5944d387dd139a))) (q (q (w 0xc142514299875a 0x1bbe4a5834109f2 0x9840ac84ff0b29 0x540af86ef0532) (w 0x4ec2cb830905e2 0x50426184bd0086 0x1f920acc17f0306 0x5640a781530532)) (q (w 0x170c1f780fb0306 0x5040d085f9127e 0x3ee25e85970612 0x17ca0acc5f912dd) (w 0x5643f2415f8aea 0xc6409d82f10fc6 0xb14137415982fe 0xb4c4b441a184ae)))) (q (q (q (w 0x4ec17881590546 0x17642ca41598086 0x1fdc0f2429984de 0x4ec16282d11222) (w 0x54091885d02ca 0xa6412b826104be 0x1bbe021813b05e2 0x1a62487c9550575)) (q (w 0x24fe31886998e3a 0x204487c127121d 0x46a4a4c2f10086 0x17442ca82bf0572) (w 0x29e05382689297 0x1d4c124806d040d 0x175c2ec85cf069a 0x79408d80a70b2a))) (q (q (w 0xbc44a4894b05b6 0x81a036c13b0dde 0x9244a8826980d2 0x252611588bc8bb3) (w 0x165415988ff0bd5 0xbc42ec81e50ba2 0x8ac45e87728567 0xdbc1b180590132)) (q (w 0x7641338523002a 0x15140c181650276 0x10a41a645d984ae 0x17640f280a70a42) (w 0xacc2ef85d70b2a 0x60c261813b05e2 0xace021817f0106 0x10a42ca82bf03c9)))))) (q (q (q (q (q (w 0xd342ef85d70a3a 0x1d4a2ecc94d094a 0x48c03685d90566 0x5fc37782f10086) (w 0x4ec25e84c30306 0x29c4c4878080db 0x13fc3b182db0b2a 0x5fc377806d03c6)) (q (w 0x1b609d84c30306 0x1f7430e86971399 0x1764159c2eb0d02 0x1b411f83b30fc6) (w 0xfcc1f786ef0246 0xc2417885c307e2 0xc6426180430276 0x165c25e817f0306))) (q (q (w 0xeb44c189cc80db 0x1f5414187dd0ce6 0x129427c85d88c3b 0xbc444380ad0c3a) (w 0x243c3b845d98612 0x18763f182f10086 0x1d4c11f89470565 0x1f8c1a683ad0c3a)) (q (w 0xfdc17881230612 0x59409d85d907a6 0xc6426184bd0086 0x11ba159c17f0306) (w 0xeb409189cd1256 0x23ec13e45d98fe2 0x19ce334873f0c3b 0x11bc36c86ef8c4a)))) (q (q (q (w 0x17641d6890f8246 0x176622081650612 0x7c1a6842301ed 0x13e42f085df060a) (w 0x176425284a7128e 0x1b415185bb0566 0x3ec18c84c305e2 0x5642cb84bd0306)) (q (w 0x23a43f1896e80db 0x165c178817f00da 0x1b618c84bd0276 0x9d411f82571179) (w 0x56608c81270ea2 0x49c159c06301f1 0x245c00a823f0ea2 0x5641f983f70176))) (q (q (w 0x26043b787bd05a6 0x56618482f10246 0x562211c9810f7d 0x268a0acc2f111fe) (w 0x3643b745d9853e 0x17ac290834d0852 0x177e17887cd11fe 0x81c34b822b11b1)) (q (w 0xd344cc8071139a 0x177c2eb85cf094a 0xfc41f983ef1366 0xeb42a285970b86) (w 0xbc418c896f0246 0x12f4261818912a2 0x5944c0813b0f9a 0x35c3b740718612))))) (q (q (q (q (w 0xd3429081e50586 0x23fc2c583d30bd6 0x177e3e6895105e2 0x11042eb84a510d5) (w 0x16ec2ef88870b2a 0x25bc143828b050a 0x165c178818900e2 0x151418c80430276)) (q (w 0x1f3425e84c3075a 0x1c618481651302 0x874487844102b1 0x1c40c78423043e) (w 0x4ec18489810f9a 0xeb418c804302ca 0x1d42038c06d01f6 0x216a0acc05500a2))) (q (q (w 0x14742524423853e 0x14640fc85ec8baf 0x1484021897b06c2 0x17441a681e50fca) (w 0xa142ca84ff0b9e 0x4ec17885bb053e 0x1f9412e8298850b 0x221c14285bf0bf2)) (q (w 0x12f4021859705e2 0x62418c84c3098a 0x17e414f87e4850b 0xfbc1b0c5bd0b86) (w 0xfc41f982848a33 0x12f42cb851906c2 0x95c4ab8910850b 0x1fe409187e50532)))) (q (q (q (w 0x5942cb85bf0bf2 0xa9447f89d28533 0x77c18c82f10b76 0xa64021813b031e) (w 0x3ec0368071050a 0x24ca14cc4bd0986 0x34c23680af085a 0x19cc312862b0db2)) (q (w 0x48c48783a5073a 0xa0c43980d286c3 0x221c2efc0ad0a33 0x48c02a83610882) (w 0x21143d887f90f9e 0xbc414c85bd0bf2 0x12f402181650b2e 0x1b403882850632))) (q (q (w 0x15dc4d5429981f6 0x1894334873f04fa 0x1f3c17e89a50d26 0x251c2fc89990ff2) (w 0xf4c1f7834d0b7a 0x63c0ef82090532 0x3ec0368071050a 0x165c256830905e2)) (q (w 0x12f402181650276 0x26aa036c3190986 0x59413e85770412 0x3ee453862c80e3) (w 0x1ad4142c42f07c1 0x19fc351861b0672 0x83430782eb0c22 0x20e417e89ab0002)))))))) (q (q (q (q (q (q (q (w 0x17cc038818f137e 0x15dc2be87e9015e 0x9f414184450896 0x12b4334873f0ce6) (w 0x213c42681650276 0xa663fe81230f72 0xd8630586090001 0x1f4c304c0550349)) (q (w 0x129c0a087e9137e 0x213c17b82fd1072 0x26944eb87d28c17 0x10c09d830905e2) (w 0x594178860b0fd2 0x19f434982e7058a 0xbc414c86250c8e 0x48c26184bd0086))) (q (q (w 0x16f41f981128533 0x49c06c80f50112 0xd34220842b0f0e 0xd8c4878471078e) (w 0xb142b4856f0736 0x1b6417582e70456 0x213c23282f10cfa 0x1c40c740898246)) (q (w 0x19a439f87e911d2 0x1ff414c80890c4a 0x59409d8597095a 0xc6426284bd0086) (w 0xa7c3f4407190a6 0x4ec2cb828c8113 0x5044e087e881eb 0x1a6c310864f034a)))) (q (q (q (w 0x3d441c82fd134a 0x2242e183f307de 0x1c40c187d300aa 0x5942cb830905e2) (w 0xc6426184bd0086 0xa8c3f4407190a6 0x26044ea85be8113 0x11942cb83090c0a)) (q (w 0x1c42a284bd02ca 0x19c4141406d80da 0x2cc1f586c50c42 0xf340b283090ffa) (w 0xa7c4e3827080e3 0x4ec427818904ba 0x1c6036881f00e2 0x18c407ac71d0c99))) (q (q (w 0x1c603887e8851b 0xfaa14cc4090b85 0x8ec17544c392ca 0x186e05780d28c17) (w 0x184430788770002 0x18464c087c28c1f 0x18ba310c0d90699 0x1936340862f8e62)) (q (w 0x1f540c189810f79 0xc243ec87e51246 0xa7c472467382ca 0x444023898c8d47) (w 0xecc3aa8127013a 0x18ac36c846f0736 0x1fe43b986bd0c4a 0xc2422489231242))))) (q (q (q (q (w 0x87410a812308ca 0xb4c4eb818f043e 0x59409d82f10d46 0x1c42fc86730086) (w 0x2272088c3cd00da 0x275c30846b58892 0x19cc088881b05a6 0x4ec18482f10bf2)) (q (w 0x1b4038804302ca 0x11942cb806d12e2 0xbc4190406d897a 0x4462a5846e80e3) (w 0x34a308c64d01a5 0x19a4140464d80aa 0x1a404d46258c4a 0x21ae49f80d28ce7))) (q (q (w 0x2aa43bc24d0135 0x1ac1e2488781aa 0x11c244ec095013a 0x95c13948ab9156) (w 0x23fe3a0864691b3 0xe3c19046698cd2 0xb0415f85948643 0xbc41fc83208583)) (q (w 0xce444d86ce8643 0x226e11c82ec87f3 0xa0a48bc0a507b1 0x16fa49fc2eb1176) (w 0xe4c310494b853e 0xbc44418119022a 0x220e1b484a48c43 0x261c196494d894e)))) (q (q (q (w 0x254e02a82fd034e 0x1bb24aac1190ef1 0x47417349658e82 0x15bc1b1856892cf) (w 0x25be18c840892d3 0x16524bdc055034d 0xd2c27e8809122e 0x101c465491789fe)) (q (w 0x260603c809c9197 0x1cfa4c1c5290be1 0x1cc43a2473f92ca 0x26262ff85be930f) (w 0x94a4ccc59709b2 0x26ae10b82df03b2 0x26ce0eb81d905bd 0x165c26a848f0999))) (q (q (w 0x1400180c8937f 0x250e4a1833093ab 0xfea4ebc45707f5 0x10024ecc3d308a6) (w 0x27762d080bd07aa 0x278625c88a307d5 0x278e0208043052d 0xcb24f3c3910a81)) (q (w 0x14cc46449db93b6 0x21bc19649e98a62 0x27b624784c893d7 0x15444f7c7310e31) (w 0x8740c949f18df6 0x27ce2c988f9052a 0x1bec39887450be5 0x27c64f884b493eb)))))) (q (q (q (q (q (w 0x12da4fbc8690aa1 0x1b142bd86e30dfe 0x27e629484b28d8b 0x12ca4fdc5290aa1) (w 0x1b1426149fd8ae6 0x1b8c37944c387d6 0x27fe28085e68d8b 0x1bf24c3c9870df5)) (q (w 0x116424246fd8e3a 0xedc22b84849403 0x281621d84869407 0x281e22984350901) (w 0x127a37bc8ff0ded 0x12f414b48ff864e 0x1c743784a098802 0x165c26a85c28de3))) (q (q (w 0x1a5e4f786969417 0x14c1d883310ab2 0x283603c822893df 0x17a4507c58d04e1) (w 0x284e1f0842b1423 0x5042c689ff093d 0xa4a4ffc27704e2 0x21b43954a158312)) (q (w 0xf342d283e9142f 0x286e21e85e89433 0x217a50ec0d70585 0x6413b4a1f8d82) (w 0xa3c01f818e9443 0x143c2f3428f843a 0x289629484b49447 0xfac24d89650d79)))) (q (q (q (w 0x1af6245830f05fa 0x133246dc21711b5 0x1cd42d249658072 0x1a6e197869b0dc6) (w 0x9ba50bca170b49 0xec41984a278b22 0x28ae2c882729453 0x133230bc6170001)) (q (w 0x28b624784d30b3a 0xcc2517c1fb0951 0x63414b4a3180a6 0x28d603c81189467) (w 0x9ca51bc2b105bd 0x8841494a3982b6 0x216c10e82969477 0x1a5c1974a3d84ba))) (q (q (w 0xec42948557147f 0x290e24584b49483 0x1692522c59f10b5 0x28f451b4a478e56) (w 0x5541394a3790b6 0x8ec11c876482ab 0x292e15b85949493 0x462343c6890d0d)) (q (w 0x1a2616c8291043e 0x3e2526c3c3013d 0x122c25b4a4f803a 0x17aa529c30f14a3) (w 0x257451b4a558b8e 0x295e12e8271147a 0x2786294830f13c1 0x252362c6c50c65))))) (q (q (q (q (w 0x130a52cc0370076 0x17da261c30f079a 0x1cc437d4987930e 0x1cc624784c68df7) (w 0x12a252dc86f065d 0xbf441c4a5d8b12 0x740ff816094bf 0xa3e09d828e83ff)) (q (w 0x6420ffc13903fd 0x13fc2ea41918276 0x150e27d85428bab 0xc8a29fc4fb0a7d) (w 0xbbc181432385e2 0xf6617983d88607 0xc1a182c2ef0609 0x4ec0c7430785de))) (q (q (w 0x65609d8194831f 0x15020c9c13b0325 0x13e4291454189f6 0x149627c85248a47) (w 0x5720b0c13902c1 0x4e40b1415d8272 0x241627d890482c7 0x29a211c59b0845)) (q (w 0x166c4a540a7857e 0x236e09c88da857f 0x14224a5c4fb13cd 0x13c4286450989e2) (w 0x142e278850a8a1b 0x5e20bac13302e9 0x4cc0bb41798266 0x96e09a825a82ef)))) (q (q (q (w 0x14d20a2c1310289 0x13d4246453589e6 0x51e0988146891b 0x26c24afc29f12bd) (w 0x13e449c49b18b3e 0x188609486209273 0xdfa4f3c58513e5 0x8f44f7437f889e)) (q (w 0x27a627989e893df 0x2572432c21910c9 0x1854000495d947a 0x183630680008c2b) (w 0x752000c6130001 0x19540ea46138ca6 0x84e32e821283ab 0x96a329c66504b5))) (q (q (w 0x199c12d46558cc6 0x197634f833884b7 0xce2331c6a10671 0x1a9c19c46658d4a) (w 0xce635483388ccf 0xe121aec6ab06b9 0x1b2420b43858d5a 0x1a7e375848c882f)) (q (w 0x1232350c6e90919 0x1c942bf448d8dce 0x15fe393857e8d4b 0x105a1c2c7410709) (w 0x1cf41ae44178e82 0x1a9639e86a486bb 0x18ca109c71d0425 0x1ce430946338dc6))))))) (q (q (q (q (q (q (w 0x197639c865c8c27 0x1832246c7390919 0x1cec0ea460d8e76 0x195639d865483ab) (w 0x18e2331c73b0cc5 0x1ca434646398e52 0x18ee387863a8d1b 0x2347c70f0d1d)) (q (w 0x1c3c33240018e1e 0x1a9e36a86d28ccb 0x199a30ac6d50c29 0x19ec31f46678daa) (w 0x191633d86448c7f 0x5233dc8090029 0xbcc00a43438686 0xbbe177801485e7))) (q (q (w 0x52354c7950029 0xbc400a46ab900e 0xbd617a801485e3 0x5219ec33d0029) (w 0x1f0400a43498692 0x1b2640180148d5b 0x52369c80f0029 0x1ffc00a46d59016)) (q (w 0x1b9e3f580148dc7 0x52374c8050029 0x1f5c00a46eb9002 0x563ab80148e1f) (w 0xd32009c0130699 0x241a6471d8f2e 0x3e007834c8013 0x19ea1a6c7af0e39)))) (q (q (q (w 0x4f4053467b8f5e 0x1aa609786a8814f 0xbd2355c7ad0d55 0x4dc34f42f5827e) (w 0x1a8609b86a08d3f 0x1ab2246c1370919 0x1e8c36446ad8f16 0x1b4e3dd86d28d93)) (q (w 0x1b8a36ac7b30da9 0x1e4c37346e38f36 0x1ba63d386e88dcf 0x1c3a375c79f0dd5) (w 0x1d3c00a470f8f1e 0x1c764d88290802b 0x2472392c00b10c9 0x1404254472789c6))) (q (q (w 0x1ce644a82ec8e53 0x9cc0aa801902c1 0x3c009880c8e77 0x133239ec84b0012) (w 0x1d3e0c187418b3e 0x17a23abc62304fd 0x9523cac5230406 0x23bc1734255842e)) (q (w 0xc3c3ef47978b52 0xfb418889928f5f 0x1f9429487de8f83 0x1fae11f88b68faf) (w 0xbca3ffc14f04e5 0x1792400c8f90302 0x220442f47958f2a 0x20160c184c89007))))) (q (q (q (q (w 0x16840628a59052d 0x202612b827e900f 0xbb2405c39b013d 0x7fc07c480f858a) (w 0x23be1e7893290cb 0xcc248ec3ad0661 0x50424d49b19386 0xf842bc82771387)) (q (w 0x2966453886713e7 0x29860b4816f1269 0x1a1c531c1230c15 0x68a532c5af0e6e) (w 0x111447a4a6782ca 0xe841d4833891eb 0x29a62c685ea8743 0x1a403582750a46))) (q (q (w 0x153a535c0f903fe 0x6741414a6d8a06 0x29be0b68a42833b 0x24d613e82591269) (w 0x19d63098675058d 0xbb2538c12305d5 0x13cc2a84a738476 0x4c40d14a7589e2)) (q (w 0xf4c4a24a778266 0x2aa4a2c5cf08ba 0x35413083d50176 0x2dc000862694f3) (w 0x34c0d3802d0c4f 0x29de3288a770c6a 0x9d253dc0cb04fd 0x1432404c0cb1012)))) (q (q (q (w 0x185a53ec6670e0e 0x185a53fc0d3015e 0x2a0e53f8a818092 0x11bc217844b0671) (w 0x227c2364a8588e2 0x10b422288f5150f 0x69c0b586169513 0x3d43994a819502)) (q (w 0xf822d7c5af1517 0x11142364a8d885a 0x10ac4764a8f885a 0x9d2548c4710ab2) (w 0xeb45484a938282 0x2a562e885e89523 0x1a1438d86e11521 0x119430382eb0d06))) (q (q (w 0x6a2548c1230a8a 0x58254bc93d1526 0x171c48a4a9983ee 0xce254dc3ff122b) (w 0x1540d44a9d9502 0x2a02550c141153f 0x117439e4a818ca2 0x27e2551c3ff08be)) (q (w 0x12542ac49f98916 0x1541d683310352 0x2a461698a90892b 0x9f2552c063013d) (w 0xbf41984aa78aee 0x153a555c0551553 0x1a404a4aad8a02 0xea42384aaf80ea)))))) (q (q (q (q (q (w 0x19e033809e9563 0x4c409b84990f41 0x2a4611d8a909567 0x34a55ac0af1325) (w 0x2224315419d833a 0x21fe444887e956f 0x1cdc55cc68714e1 0x299442a4abb8b5a)) (q (w 0x8342f94a659522 0x2af627985f29523 0x9741534abf89ee 0x692560c27704ea) (w 0x1240698ac3805a 0x142a562c6510c6a 0xd54563c65d0e06 0x2642564c4f103de))) (q (q (w 0x13c45634acb879e 0x2a42566c1ef158f 0x1aba567c20b154e 0x7bc28546af8cba) (w 0x283616c8a0c95a3 0x2dc27a86290671 0x219c39b8ac50932 0xb1417340b78e5a)) (q (w 0x2b4e0a08ac10c53 0xe940698ac9016e 0x1a1c532819700aa 0xddc2d687370c6a) (w 0x13d424c40b7888a 0x185c0a0833915ab 0x2acc17382c51582 0xe940698ac9015e)))) (q (q (q (w 0x29940cb80b700aa 0x219c39b86350d0e 0x11141bb85ad0e5a 0x13ec110893a816f) (w 0x2dc236493b8276 0x1cd4370812308e2 0x14d42f940b78b5a 0x2b5e2bd84b69593)) (q (w 0x69256cc20b0505 0x2b0256dc1330262 0xbc25b4add8282 0x8341058a4295bf) (w 0x2b8e378873295c3 0x2b9624585ab0932 0x2b9e1bd83810965 0x1cda56fc02d15bd))) (q (q (w 0x2ba62d580d30c6a 0x125a575c35515a1 0xd6c24f4aed8916 0xd6c5664aef86ae) (w 0x189c017832e959b 0x119c091819f01a6 0x198c3858ac8833f 0x1264572857309ea)) (q (w 0x2224396886715de 0x2362578c5ad0e56 0x67c13c827d054e 0x2acc57881410332) (w 0x65c208844b159a 0x18d431180b714ca 0x261439688670e6e 0x67e11685ad0e6a))))) (q (q (q (q (w 0x236627b84f30be1 0x1cdc343819715a5 0x2b32569c5ad0246 0x15cc2fa4af191ea) (w 0x1cb44338af10932 0x2bc62d6872b1112 0x222457883790bed 0x2b6a578c5ad0e56)) (q (w 0x2b4c5784af380aa 0x2dc532819f08de 0x48c2d687350dc2 0x67e2e585f4816f) (w 0x2b7a569c35b092d 0xde42f84af18916 0x2b5257ac44b08de 0x841774ad589e2))) (q (q (w 0x2be61d7833095ef 0x189a57dca931589 0x18d457d864d0f42 0x20e416985ad0e6e) (w 0x1c8a57ec7f104ba 0xab40b686a107b6 0x196412c82e704fa 0x186a1edc233045a)) (q (w 0x18541ed461b8092 0x1a1c31186350c36 0x2bf42d587370e56 0x2dc09187a11062) (w 0x2bf6056864c87b7 0x185431c81471589 0x2bea562c6590cae 0x1e8441c862705a6)))) (q (q (q (w 0x19343f8825d0246 0x2b2257fc1230c6a 0xb9c13e82ad02da 0x2a0c562871304b2) (w 0x11b4238837715fe 0x188c31a88890dc2 0x1cdc39587350d0e 0x48c11682330b5a)) (q (w 0x1b22562c7a11062 0x2b260048013001e 0x2b1257fc35107c1 0x22dc53280b707b6) (w 0xf6e2d781a6816f 0x29962d68a8b0351 0x261439a4a8b8282 0x2b7656e81a8958b))) (q (q (w 0x2b0205bc123016d 0x4e457b486590ca 0x2c06061829a95ef 0x2b72581c44107f9) (w 0x127a56ec1970ca2 0xd544ad4b058282 0xc245814b0786a2 0x13c427a84969607)) (q (w 0x2c2e2e585f29613 0x2c362d586fd0e65 0x2c3e13f825704e1 0xeec08980e90135) (w 0x30403a800f08be 0x1ec1dd809a9623 0x14dc18c83989627 0x2c5622f807b0776))))))))) (q (q (q (q (q (q (q (q (w 0x2c5e18b868d1389 0x196258cc0090d91 0x132258dc22d0466 0x1b8a58ec5390312) (w 0x20640098009001e 0x11bc4958330963f 0x2c8631380d29257 0x24661758919034d)) (q (w 0x2a1c2fa4b2382ce 0x2c963118282950f 0x1d9c169812710c9 0x2c9e21581970472) (w 0x203e343880f15b9 0x2c9c407869d1555 0x15441b8add88ce 0x24b42384b278f0a))) (q (q (w 0xc244cb83e0925b 0xbf41ff83fd0796 0x1e140618b27081a 0x20dc42a84650882) (w 0x20743fd85a100aa 0x30c3c24997816e 0x2ca657d8932964f 0x172c594874b0be9)) (q (w 0x24ac169839d1192 0x8cc217842d05fa 0x215442487b5045a 0x2cae12e8055106e) (w 0x2cac1698a9711ad 0x2a5e12e805510aa 0x34c496802f0c4d 0x15423686e50c6a)))) (q (q (q (w 0x2cae0cf88c8925b 0x2caa596c3cf07c1 0x24b41ce83a51596 0x229c444822d0466) (w 0x1b9436d86d9101e 0x1fec4cb8a9708da 0x15441b88490f6a 0x2b7442a492d816e)) (q (w 0x265e3c28055106e 0xbec31a860f1389 0x15423889b10dca 0x29643168a828c1f) (w 0x20dc3da82d305fa 0x183c1d288490672 0x1ed42258445132e 0xa9c41b88551092))) (q (q (w 0x24aa4cbc19704f2 0x18d45414a9785fa 0x2cac19c874b1507 0x10b4565c233045a) (w 0x2a7256ec8490f6a 0x1a0447a8a9d927a 0x2b7440782eb0e96 0x1ed454b8353073a)) (q (w 0x265c02a88371092 0x17d42e58674952f 0x2224173822d0466 0x1b9436c8687101e) (w 0x24b44cb8a9708da 0x2dc42487b500aa 0x10fc21b873c816f 0x24b62e885ea901f))))) (q (q (q (q (w 0x19f443fc87110fd 0x1bdc0d3499785d6 0x18c434c83308def 0x126c4ef81a4952f) (w 0x183a56ec48b02da 0x1b6a307c4450896 0xf2c1f04b2f94b2 0x27c07f80989663)) (q (w 0x2cce18483fc81ff 0x8840f24b35815a 0x16242e884cd098e 0x2cde2f685e90a2e) (w 0x1cf259cc0630135 0x48c05b4b3b91ba 0x2cf62e885e6816f 0x133a59fc8e50f0d))) (q (q (w 0x2b43084b418a72 0x257c1628a3705ce 0x257251bc599053e 0x30c14f88e5109e) (w 0x28dc061890d0b32 0x1543b98a37853e 0xbdc1964b43816e 0x1a742178b28968b)) (q (w 0xf825a3caab1362 0x50c24f48a5914a 0x17b446486f50a02 0x2d26215842d1652) (w 0x1b9431a8afb1641 0x1ff257dcb4908da 0x112c5a34b218bf2 0x1d2c5954b479256)))) (q (q (q (w 0xe7457d8b290396 0x7941048b4708ce 0x17b42c685d10a2e 0x10ac216842f11a6) (w 0x8ac4a941cb85a6 0x1fcc04d831302de 0x10fc0048b1500f6 0x94373806301f2)) (q (w 0x254e09389450fee 0x23bc06980fb07c1 0xe943aa89530c4e 0x26c41cd83af073a) (w 0x2c843fe82d30396 0x1fd45a189ad14f2 0x1fc43c887f70f26 0x3ee05b8055146e))) (q (q (w 0x72e22584450ccd 0x27124a9c22d1645 0x17ca51bc44b088a 0x1c4454185350e96) (w 0x111422581cb0672 0x126c0a189349507 0x1d0c2bd862310ce 0x24d62fa89310e96)) (q (w 0x2a044448b0b1635 0xc5c4d2869d0d26 0xce4388868d0a6a 0x111422581cb146e) (w 0x172c33a89109503 0x2a361e78a8c9223 0x1a6424b8aeb1555 0x9f4335866f10ce)))))) (q (q (q (q (q (w 0x264c382865704b2 0x146405782fd0916 0x230e46186468e0b 0x1c1432b81a704b2) (w 0xbf456e89930286 0x246a382c519015e 0x1c140e7822d058e 0x2b740a189930cee)) (q (w 0x1c1628c80af05fa 0x2a0c21783a50c1d 0x146405782fd126a 0x183c2bb89108c1f) (w 0x254c48c87050466 0x290c18b460f8a8a 0x261453f832d0d22 0x1bb4379863511e6))) (q (q (w 0xcdc2798b090dea 0x146405782fd0c1e 0x2b6c4ef849a866f 0x2b2a307c131026e) (w 0x10bc540892b073a 0x24ca488c2fd0c1e 0x2a244d8839d074a 0x1a041ce8a9c9237)) (q (w 0x244454082eb1256 0x183c544891b085e 0x1a644d2491185fa 0x151448849358d6e) (w 0xcdc0b5816702da 0x17ca19bc2fd0c1e 0x2c24376860f9112 0xbf419b84f709e6)))) (q (q (q (w 0x230e46181a4866f 0x18dc32b814704b2 0x1e844188361156a 0x146448c8233015e) (w 0x3c58c4a7f92a6 0xdf42014a819066 0x28dc1ce892f08de 0x2a2417c89931266)) (q (w 0x29e418c8a808807 0x1dec46e8b370b9e 0x20e42fc82d311a6 0x1664201891b0856) (w 0x1e8441888330f46 0x5ac41780b709b2 0xcde19b8a7f02da 0xcda201c42b1361))) (q (q (w 0x187207dc0fb00aa 0xb4c46e43379112 0x1bdc25b461d8bf2 0x34a37bc48b02da) (w 0xa5a146c1a7051a 0x1a7248dc91902ca 0x257253bcaab14ee 0x1fe43c1829f0186)) (q (w 0x2dc2cc88470f66 0xa7c061891a8f67 0x29dc3f8877b04ba 0x16643d9823b075a) (w 0x1ece07d8055016e 0x2444382c16d0e09 0x2bc0b585189223 0x2114488c9531222))))) (q (q (q (q (w 0x125248dc8350f62 0x1a0c49e89290e36 0x25e224ac2eb0d02 0x24a4370833107be) (w 0xbac1d686810d0a 0x1ecc02a891b0476 0xe1c1e240fb81f6 0x246e1d7892a8f67)) (q (w 0x254e09e813904dd 0x10124aec68b062d 0x133253bc0ad0612 0x3ea53fc4050b1e) (w 0x7fc07740fb8246 0x91c04d4a8184ea 0x4c00786d49507 0x21c413f4a9d908e))) (q (q (w 0x25b41a64acb8cfa 0x2b6e17a82f1027a 0x13342638221031d 0x235e31788d695d7) (w 0x246257dc2d304e9 0x24344f34b1982da 0xbca486c27907ee 0x1e404d4b2187aa)) (q (w 0xb6450a4b23848e 0x263631a898c942b 0x17e415f89110fd9 0x205c3cc80b7103e) (w 0x3ec40980550246 0x10242e049118a8a 0x166c14f881f0bf2 0x3ec05b84650fda)))) (q (q (q (w 0x244426c88150e0a 0x205c3cc80b70a8a 0x3ec40980550246 0x206c11d8494816f) (w 0x3ec0918813016e 0x3ee03a8094816f 0x69224ac59304e9 0x1b844bb47058cd2)) (q (w 0x2ca61c585409223 0x2be2595c691062d 0xdec2374af980a2 0x9d25a1c39d0652) (w 0x18c3744b47858a 0x29e404e809f00ea 0x2b841754b49824e 0xca4025831695c3))) (q (q (w 0x2d36184832a9697 0x11ba5a5cb4b0661 0x5c413e4b4f95ce 0x2ad40b9828096a3) (w 0x2d4e32c86570c2a 0x2d561bc83750965 0xc241944b4f969e 0x2d660bd829296af)) (q (w 0xc825adc1f30289 0xaf42ea43218082 0x2d7e05283d896bb 0x11ba5b0c6e10e69) (w 0x2025b1c121075e 0x115408a81130446 0x1a943a14081868a 0x2d962fd85c0822b))))))) (q (q (q (q (q (q (w 0xb7616e81dd05c1 0x1792170c5fd0bc9 0x1d242fb4b678a1e 0x28ce2cf8a3296d3) (w 0x2592520c30f1481 0x243564965806e 0x24be187892e96d7 0x11b436c886d07d1)) (q (w 0x1b0c37e89f887d3 0x2dbe280849696db 0x11c244bc3ad112d 0x2daa4e4c5571392) (w 0x5825b5c013001e 0x12925b8c27302aa 0x13225b9c51302ae 0x2da25bac4c700da))) (q (q (w 0x2da642b852912c6 0x16fa5bbc48f0949 0x123c2514b7989be 0x85404a4b7b89aa) (w 0x89451d4b7d80f2 0x2de62fc8b789477 0x2dd25bfc03f0325 0x2e062cb84d5091e)) (q (w 0x2e0e2cb84d50b7d 0x185a5c2c1f3158d 0x271419c87c10162 0xc2c1bf83848f83) (w 0xdfe444886d0a5a 0xe161f688a30965 0x223e287888f16f1 0x2902462c8c50a9d)))) (q (q (q (w 0x1445144a4180a2 0x2e2610a8192970f 0x26f25c5c693065d 0xf344f049bd859e) (w 0x2e36245849893c3 0x40e081810901e1 0x9f2084c8930be5 0x2e460998b8f826a)) (q (w 0x1caa5c9c0b307d5 0x2e5e2d48b9590e2 0x123c2ca4b9984fe 0x220622488809737) (w 0x2b8e2d38ae3092d 0x120a5cec12d08fd 0xcb25cfc5fd0786 0x13225d0c5a9158a))) (q (q (w 0x285c1f54ba38356 0x2e961d789b0942f 0x12ca5d3c59d0801 0x17ec4814b0d961a) (w 0x2eae1dc84849753 0x16f2457c407115d 0x2b2c1734bad8b2e 0x1bfc4c289a49597)) (q (w 0x165c26c85bc975f 0x2ece26a8bac9763 0x2ed61cd842b08fd 0x2ede1fd804107fd) (w 0x2ee6060831b07f9 0x131c0c583950a81 0x3042024bbb899a 0x101c2ff85bc977b))))) (q (q (q (q (w 0x48448d4bbf8b32 0xff45df8bba8243 0xc7c266803f080e 0x143c252491b8b32) (w 0x2f0618284a69777 0x21a624b88690a9d 0xcb4437c86f1725 0x2f1609484809787)) (q (w 0x34a5e3c26d0949 0x26dc3804bc980a2 0x2e662bb8b989797 0x17a25e6c31b0809) (w 0x162c5db4bcf8b16 0x39c2f44bd18b02 0x2cf62878b3c97a7 0x129a5eac2050a49))) (q (q (w 0x114c47e4bd7891e 0x10ec094847e91fb 0x8fc1d8855697b3 0x2f76101852497b7) (w 0x170a5efc4350851 0x24243494be189ba 0x2f8e49486809213 0x11ba5f2c23b0aad)) (q (w 0x178413b4be78246 0x17861518151094a 0x27a5f4c8a10bed 0x231a5f5c3c100d6) (w 0xe2c2b44bed85a6 0x14ec2b44bef8ae2 0x2fce0c784c897e3 0x7025fac3d307fd)))) (q (q (q (w 0x17f44634bf78306 0x2fee2d0829a97f3 0xc8a5fec5f90b7d 0x60c14b4bff8086) (w 0x300e11582e49803 0x9c2602c4d917f9 0x5444a04c07853a 0x22141404c09853a)) (q (w 0xffc18f8b209817 0x22d2590c59d07fa 0x3c245ac31f00ea 0x1502606c43b00d6) (w 0x97c1374c0f8436 0x9140e14c1182a2 0x167c1494c1382fe 0x285e1e68a16982b))) (q (q (w 0x1324265859d00e1 0xc3c0cd832c982f 0x104419c419b94a6 0x167c4b04c1986b6) (w 0x576010815c92c3 0x12940fec4a303fa 0x231c2f285891837 0x5d260ec5f90a1e)) (q (w 0x307e25984b70422 0x24b2610c48f0e9d 0x23f2496c1e512a2 0x9fa47ec43307a6) (w 0x21b443880b3110a 0x211c0048a9c910b 0x147e28f84a8953b 0x242a610c4d71841)))))) (q (q (q (q (q (w 0xc3c491490b8892 0x258c1e68b929847 0x9f41878671184b 0x4d409985970f4a) (w 0x21c433e82e4984f 0x30a609a813304fa 0xfb235ec3cd0d79 0xfb61878a531146)) (q (w 0x30ae09984dd0f4a 0x271a616c6a30f71 0x126a097c7ab025e 0x31446647ab85fa) (w 0x16be2d78af2919b 0x2bce09b81310f55 0xa4405c80bf0d51 0x53c097817b05b2))) (q (q (w 0xa7412e827104e6 0x6244f6412f8ed6 0x1dae4798a248d53 0x1e2461685af0f69) (w 0x2e5c13e412f825e 0x27b609a81330b5f 0x1ed4512c12f0f22 0x17ec2d787b4972f)) (q (w 0x4bc3c881350266 0x16fc6138798985b 0x4cc4614c279196 0xa8c3c48131026a) (w 0x4bc3c88c2d184e 0x1e2402a8a250f6a 0x4bc3c88c270546 0x230e51287b5185a)))) (q (q (q (w 0x6943238871171d 0x4c6098813300aa 0x1bfa5c7c12f0f22 0x1e64529830f184a) (w 0x137446587a10f4a 0x2e3c3c482a309c6 0x30b451287b51186 0x230e09787910266)) (q (w 0x165c3d2844907d9 0x112461543ed8266 0x17121f6c3ed0b7e 0x1e842718a258812) (w 0x1e441f180b307da 0x230c3ce82a3025e 0x2bcc3b586ec87db 0x13943d087a50f62))) (q (q (w 0x16642df84e309ba 0x4dc09983ed0f32 0x4c43c443ed8546 0x4c6097879107da) (w 0x2e5a1f6c1570bad 0xb142f541318262 0x156439c842b0a02 0x8fc1d9812508e2)) (q (w 0x1e2602b88b48ed7 0x12fe2ca84bf0809 0x1ec23ccc15b128d 0x16b429487b50bf2) (w 0x21c437e872b096a 0x4d4099827d0cde 0x19bc5c84137826e 0x25e42178a7c916b))))) (q (q (q (q (w 0x112c1d6854f15e6 0x1b843a585f711ea 0x1c6c13e86710c46 0x4d409988b50de2) (w 0x230c3ce87a90392 0x1e4409885f90f62 0x19e416348b5825e 0x188c3a588f50cce)) (q (w 0x4d4099827d1852 0x1e743d481d10392 0x140c09787911186 0x1ec42968ab30a92) (w 0x2e043d081310bf2 0x230c3ce88b50a4e 0x1bd43118b908267 0x4ce09787910266))) (q (q (w 0x1e9409989ed0f69 0x4c40978791026e 0x4c64c384b4825f 0x1ee2099c3690609) (w 0x5fc5a0412f825e 0x4de0568404826b 0x13240e4c39100e1 0x166c15085c283a3)) (q (w 0xdbc10285228a93 0x1e762178ab08f23 0x1a923d0c2431301 0xb6408c47a58b92) (w 0x1aa62cf86a88f53 0x1ec61ad83530ab1 0x150a3dac2631439 0xe2e2b485710716)))) (q (q (q (w 0x10fc3dcc0210609 0x16242f684a50946 0xef42b848b59446 0x2ccc25b48c38a2a) (w 0x4be097878c9303 0x2dd23c6c36f17a9 0x167c50a49878b2e 0x22be2cc88ae93db)) (q (w 0x223a50ac5971735 0x1684466488f8bf2 0x1e260608788919b 0x3032558c4db1825) (w 0x13c460c4ab3825a 0x4d626d813495e7 0x29f2392c3450e49 0x167c5044a7d89e2))) (q (q (w 0xdfe227837e9413 0x178225fc59d097d 0x49c58845e189c6 0x17c00180609623) (w 0x132c2c184ce80bf 0x132e1a98b0680c3 0xdfa267c4df1839 0x10bc19c437f873e)) (q (w 0x10f45f64b07885a 0x1e463c880f89667 0x250c1f04b418bda 0x2dd61e682fd1287) (w 0x2e3e0b780490349 0x2e462cd82a10b7d 0x3e4002812901c9 0x2e5e0ff816101ee)))))))) (q (q (q (q (q (q (q (w 0x2e6e2e7843711a5 0x22d25eac4e517f9 0x126a45ac5f90a1e 0x1a64378819b8336) (w 0x264435986b711e6 0x17b25f6c48b079a 0xa7c4674c0d86d2 0x21c44368c0a9827)) (q (w 0x30661b387b89817 0x143c44784a3094a 0x30962728b90983b 0x9f2613c40b0901) (w 0x253c25a4c298556 0x12ca615c20d129f 0x30be2458c2d861e 0x17b2564c8331591))) (q (q (w 0x5d2618c51705a2 0x2d8423841758052 0xc3c1f54c338b4a 0x30de0f48146986b) (w 0x30e61d683af0ec9 0x126c24b81f30a15 0x10f42f5450b8af2 0xef421d84829877)) (q (w 0x82c1088556987b 0x155c0f78a7c987f 0x22844c14c418a9e 0x301e12e8c069143) (w 0x12641ac85051191 0x17c21acc12f0936 0x44a621c5c9089a 0x2e642f94c458256)))) (q (q (q (w 0x16a44f287349733 0xefc1dc800893cb 0x11bc1a9846c988f 0x312e4ad872c9893) (w 0x29824f4c12f13d1 0x4bc1b04a61825e 0x6097800086c3 0x23ba306c12f0c19)) (q (w 0x4bc30b48ef825e 0x264e09789928c2f 0x196230ac12f0c29 0x4bc32d4659825e) (w 0x195e09786568cb7 0x752309c12f0c25 0x4bc31341d5825e 0x232609788c88c4f))) (q (q (w 0x19d258dc12f1635 0x4bc4994675825e 0x2ad60978ab49267 0x1f025a9c12f16a5) (w 0xbf424e412f825e 0x170c2cb87f2893b 0x17e461247c18a92 0x18543218176989b)) (q (w 0x314630a8658989f 0x1322629c879052d 0x3156247818309ae 0x1400e80e501ed) (w 0x31662038b6498af 0x1baa62dc3ad0aad 0x209c0098009001e 0xe74185832898bb))))) (q (q (q (q (w 0x3dc07e80f898bf 0x3f61b38c0c81ef 0x30360e180190379 0x3186102820301f1) (w 0x125a4dcc13b1371 0xc8c1fe49db93b6 0xc2c1f34c639642 0xc7c2664c65889e)) (q (w 0x2712633c59d030a 0x14d2634c4470886 0x5ec4b54c6b841a 0xa842cd8291052a) (w 0x31b617c893292d7 0x1342600c59f1801 0x13fc2f34c6f8306 0x1ee42524c7189f2))) (q (q (w 0x13f427c83410946 0x31d60b284d098e7 0x1c263bc59f18a9 0xbdc5ab4c798072) (w 0x20162cf880498f7 0x13f427d81b71745 0x132402184c69747 0x31fe27e84fb18fb)) (q (w 0x13ec0c689e309a1 0xc7c5de4c8189fa 0x320e2d5884a977b 0x125a642c52918b5) (w 0x30c3c04c878d8a 0x322e0b681a69913 0x2dfe1498b7f0529 0x302a646c2fd17d9)))) (q (q (q (w 0x167440c84490166 0x13ec03084c702ca 0x1541ed4c0b89fa 0x13240b281830f9a) (w 0xf6e27e84fb0b3e 0x1f8a647c97b0f99 0x13fc2f24c91816e 0x5742514c9389f2)) (q (w 0x2b43ab415d894a 0x325e5a382e4992b 0x209c2ff83c30acd 0x13e427d89871933) (w 0x8ac1ed4c9b89fa 0x9441298c9b1096 0x77c63f818f03b6 0x2cc50b43db8992))) (q (q (w 0x159c2fe884e9937 0x327627d84f90786 0x77c0ed825104a6 0x10401e82ba993f) (w 0xec49387809943 0xb6c0c78461007e 0x131c030859f0b3a 0xd2c1a381e309f6)) (q (w 0x76c1288c9f09fa 0x49c650492783be 0x2cc4cb4ca383be 0x305a4cbc4490246) (w 0x11840b287811946 0xd1c27d83e31246 0x327c41384fd0696 0x249c18481db04a2)))))) (q (q (q (q (q (w 0x2fca230c1df0fee 0x118440c859d063e 0x249c27e81df09f6 0x11842cf83da88c3) (w 0x26921edc4fb09fa 0xb4c427446185fa 0x1cd44c284609247 0x1f34493c3090b5a)) (q (w 0x327e02a87cc97e7 0x13443f18587192d 0x69c0d481650282 0x8ac27e84fb193e) (w 0x169c39b86510d0e 0xf6c3e684d91096 0x2fcc0ef81db04a6 0x134c41984d91096))) (q (q (w 0xf6c0ef81db04a6 0x2fce26e8c8287b7 0x320e42782c518e1 0x169439b868705d2) (w 0x137426d884b0c0e 0x209c09183db0456 0x325e45b884a85d3 0x13ec09182e9130e)) (q (w 0xba6413822b09fa 0x129264fc3091399 0x78c0ef88331166 0x2012459c4fd09f2) (w 0xcda402c4fd09f6 0xcde39b872b0c46 0x95c1374ca38b52 0xb940d0827c994b)))) (q (q (q (w 0x8ac0b281af0356 0x1cdc311868707b6 0x4746508c168343 0x68403088b70f02) (w 0x13f41a381df09f6 0x16a43f182790456 0x2e8c13b87e28343 0x1a1c17282c50376)) (q (w 0xf6c0d08bf30e6e 0x9bc3f14ba38456 0xb145d181b70b0e 0x2fcc39b868705ca) (w 0xf6c11581a10376 0x6de20380708343 0x31fc26381af0b86 0x212c2cb84dd0992))) (q (q (w 0x13f41a384fb0342 0x1fda0d0c2e907b6 0x3002174c1a11912 0x20140dd82e9136a) (w 0xba61ed81a10fee 0xba403889b51901 0x60c40284d10376 0x13ec0d087f70b3e)) (q (w 0x6861ed84fd068e 0x1cac43688891161 0x1374174c84b0b4a 0x684184844107b6) (w 0xba2458c31f1032 0x206445884c90b2e 0x13f427d8043063e 0xba618481a10882))))) (q (q (q (q (w 0xd6432081f103a9 0x14bc2b985c902ee 0x17dc2fa802d0a5a 0xcdc43f82e5033e) (w 0x65c256822b09de 0x135c41981a10882 0x1cb443387370d0e 0x211c5f9872b1112)) (q (w 0x328a458c3db09b6 0x13240b281a10882 0x2e8e2ce84fb09fa 0x6bc5d185c31095) (w 0x13f427d88b10992 0x6841f8859d07b6 0x6ec4da8a089747 0xfd45d187f7100a))) (q (q (w 0xc84174807107e2 0xba60d083db068e 0x13f427d859f18dd 0x13ec45880608643) (w 0xfd61ed83210fee 0x131c2cb8ca31095 0x1fdc1fa81650362 0xf6c27e84fb0642)) (q (w 0x68617481a10882 0x7d45aa8b511191 0x15dc2b985c906aa 0x21ec4fd85571616) (w 0x20f411584ef0a52 0x222447988710342 0x93c08f876285d3 0xbac174c2e9108e)))) (q (q (q (w 0x1cdc343822b05ca 0x30b2190c7330e36 0x211c294887b0ae6 0x68441e8763049e) (w 0xbaa1edc88911e6 0x1a1c1ed822b023e 0x1fdc2d088190e6e 0xc862d4872b0642)) (q (w 0xf6a1fac14f0cf5 0x1cac11588b7023e 0x126233dc8190b4a 0x22da458c1f103ea) (w 0x1c6c395822b05d2 0x702174c5a50e66 0xa7412e88cd07ea 0x8ac17482e487eb))) (q (q (w 0xba62d287370d0e 0x97414b80bd07e9 0xc8417487f7053a 0xb92190c67b0fc6) (w 0xc840dc81b512ae 0x1f8c2d287370d0e 0x245c14b41b58456 0x1f8c0dcc59b04ba)) (q (w 0x6d442582a10643 0xca42ff899487eb 0x22cc43d82fd108e 0x1d2413f87e30aee) (w 0x1b0c4b186230d32 0x1fdc0598b930d8e 0x20641e6830f07ea 0x212c27c84fb080e))))))) (q (q (q (q (q (q (w 0xfd60d0883d036a 0x1d8c1278c85108d 0x24a438d82fd15f2 0x48c17586810d06) (w 0x19ee0d0883d0456 0x209c33d8c731065 0x17ec42743f587ea 0x20644cb88270cf7)) (q (w 0x8ac2e285c30b32 0x245e15187e29167 0xfd42a487f71166 0x2da0dac1b51096) (w 0x16f42ff8827132e 0x76c129822b054a 0xfd63e6827903be 0x16644138c231031))) (q (q (w 0x20f42e285c30bfe 0x112448748b38342 0x159c1cd83c3104e 0xfd42cc85b31032) (w 0x94427c84fb1166 0x5b40ef81db04a6 0x31cc3e681a1107a 0x1fdc14f87e287eb)) (q (w 0x166c2e183f50b67 0xfd60da83f50fee 0x2462459c993146d 0x24ba487c12300aa) (w 0x31cc648492f8892 0x26561f1840892af 0xfd43e6846512ae 0x13e427d8c99036a)))) (q (q (q (w 0x76c0da825304a2 0x327441343f583be 0x77c0ed825104a6 0x2b5c13e4251836a) (w 0x23cc39b862302da 0x5bc31349978e56 0x15464581a701a6 0x194431a83e30246)) (q (w 0x20f43e685ad0e6e 0xfd442581b50342 0x4ba0dac22b04a2 0x17c429881231892) (w 0x112442b857507a2 0x222437081b51032 0x16b4395873510da 0x13bc1fa884b04a2))) (q (q (w 0x22b20dac1a1107a 0x18e432b42518246 0xfd602a86f687a3 0x16cc0d0883d0456) (w 0xc3c26f88330f9a 0x6d40ef81db04a6 0xc8231cc1a1107a 0xfd43fb48ad87c6)) (q (w 0x1f341158639115a 0x94c18784df1066 0x20f40da81df03b6 0x32443e643f58342) (w 0x77c0ed825309be 0x23c231cc3f5036a 0x21c41418781015a 0x1bdc0d383090c8e))))) (q (q (q (q (w 0x170414f87f702da 0x209c20380550fc6 0xfd440c85990c72 0x94c2b284df1066) (w 0x8ac0ef81db0f9a 0xfd60da81a1107a 0x170662d8ab90e41 0x8ac4278c59104e)) (q (w 0x139442385290376 0x68441e81b507ea 0xf344c846398b32 0x213c2fd8c930856) (w 0x229c38a8c5b104e 0x8ac61686f911e6 0x14a427188330916 0x6d41fa84e5108e))) (q (q (w 0x10121fac1a1107a 0x20623c0c0c311f2 0x212a1fac3f50c72 0x3292174c3f505d2) (w 0x68c16287e30282 0x188c32882e504fa 0x8ac2d687370d0e 0x1f340b683f51096)) (q (w 0xba60d0883d05d2 0x9e417481bb054d 0x1f8a174c3f5036a 0x504162859304ea) (w 0x1f8c12e8595153e 0x1fdc2d084fd09fe 0xb943e6865105d2 0x18e639b86870456)))) (q (q (q (w 0xa5c14980c305bd 0x77c31c81bb136a 0x1fdc2d081b503c6 0xfd442585a705d2) (w 0x268c55087cc83c7 0xb9408f82c507b6 0x1cac343865105d6 0x212c11585ad0e6e)) (q (w 0x78e0f1881907ea 0x15941158c8305c9 0x77c0ed81bb04a6 0x78c2d687370d0e) (w 0x1f8c1fa884b036a 0x6d417487f6836b 0x6c40d584a4836b 0x20cc0da84fd09f2))) (q (q (w 0x1cdc34389ae8377 0x211c1278763023e 0x5940dd8a430a52 0x16b439588f3036a) (w 0x323a0ddc1a1107a 0x194411581b502ca 0x6ee0dd85ad0e6e 0x6520f1c22b14e1)) (q (w 0x6ac0d081df1382 0x6560da81bb1096 0x206416fc0b30985 0x5940d0883d1196) (w 0x1fdc0d781bb1096 0x19ec0da81950302 0x2522174c1bb1096 0x6540c087f702ca)))))) (q (q (q (q (q (w 0x248c13782570246 0x6bc0d582e9104e 0x209a0cac7e3036a 0x59411588cb121e) (w 0x16541ec829f0f9a 0x166c27e84ff04ba 0x6ec42587e30322 0x77c0ca81930016)) (q (w 0x6ae1a581a1036a 0x15942ff8957104d 0x16541ec83e30356 0xd2c27f87e304ba) (w 0x76c12987cd09fa 0x6442cd81930016 0x6840da81df032a 0x211a0c8c1bb1096))) (q (q (w 0x13ec0c8856912ee 0x10f4413419589f2 0x1a1437081950343 0x10ac63882c505ce) (w 0x213c27f84f90bca 0x65409181a0832b 0x13e427f884f0bca 0x68611d890e832b)) (q (w 0x13e427f843d0bc9 0x30b20dac8270357 0x228436c857311e6 0x112429483ad08de) (w 0x10ac59789768377 0x13e427f82d30bd6 0x8dc46441db85fa 0x20cc0ed87e285d3)))) (q (q (q (w 0x17e44238c7303b7 0x6542fd88270246 0x1f340b681a087b7 0x20f42fc88470546) (w 0x13ec2fd8827130e 0x1f8c0ca83db09fa 0x65642783db0b66 0x6860b680b313c1)) (q (w 0x16540c9800b07b1 0x77c27f825d0372 0x135427184fd0696 0xb4c3f141b9832a) (w 0x76a0efc84f18e2 0x17ec413812309c6 0x1f34272884703be 0x262a0edc84f032a))) (q (q (w 0x2f9c0ed86dd1252 0x13ec2b6839b0892 0x2064187819109f2 0x65442384d9107a) (w 0x69c0b2832083bf 0xbf4194869d0ca2 0x14c11c86f70fee 0x77c41383c30ec6)) (q (w 0x20f40ed8819061e 0x65426f883309b2 0x211c27d856d0736 0x32420efc19109f2) (w 0x137c0ef81db07c6 0x209a190c195108e 0x77e0ef83211196 0x211c0ef85f9109d))))) (q (q (q (w 0x8ec224825083bf 0x1a0c1754251875a 0x94405b40f581ea 0x316a128c4910fc6) (w 0xbdc29483310d2e 0x20cc26a84a9107a 0x3d40d4814104a2 0x13f427c80550246)) (q (w 0xeb40ed823b032a 0x315c0b040f583be 0x141428188c884a3 0x209c5b2884e8643) (w 0x13a42cb834b81ea 0x65c0ef8545032a 0x3d40da43db83b6 0xf6c42781950b6e))) (q (q (w 0x1fdc0dc87e287b7 0x6e620388190342 0x209c2d881ab109d 0x260a0d5c19501ea) (w 0x1a5c4c543f5924a 0x6ac0dc834a8987 0x6541ed84d5107a 0x3d441381db03be)) (w 0x6ae1d3855881eb 0x1d142bc86fb1859 0xc3c294898307ea 0x373))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3284998),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,657604719426961424),(47,11275468937),(48,1071984270166769830),(51,62871706577752443080212613),(54,1121523314164293729),(56,117661570228358),(64,557139212270719285252192338054),(68,138555176722601),(83,100067639189659),(91,1026920227353051177),(122,16712032440),(123,1004423675800445068),(125,53198639737299335484866695),(126,1153060606586691772),(127,62870636590030026458628232),(129,1004423673854222476),(132,8188272750),(136,106389641590200916993515552),(138,1724945734069534770),(144,436900845464985608),(151,103367068710182269697507404),(152,495452590437023782),(153,15906414724),(154,9076883578782177681577),(155,9076798001593970114583),(162,160531650773029),(163,160535408902181),(170,101167217918125),(172,11275468809),(174,71335183677961894102401192),(175,25636487251),(176,1026915284316102788),(177,1026919682631049348),(186,10846928735012546469897),(187,10847144907794660253702),(188,10847144912193109417990),(199,819750800968704134),(200,1925297),(201,1035923583082487942),(202,16712032488),(205,7261984150550986895125064903589929),(206,93702081444539958680616982),(207,25636356155),(208,508963388580618281),(213,1657386792527700016),(218,140754468823136),(219,9187491977934352736390),(220,549501283859152983),(221,508963389251969056),(228,131406002446470),(229,1824016129711661132),(232,609136625549358436973200851078),(234,1769972931565568044),(241,21476286561),(254,584377824689863841435209760933),(255,125355601207437),(263,1396146124410445839),(265,15680227885003563122702),(296,4624934149143260406514033687306398),(298,1080968925809049744),(301,222105241567283),(308,8707709976289488437393),(322,1531277205123473476),(326,1771072099553707737096),(327,105014636109975),(328,855785096552431766),(332,9187586561774072807608),(345,990895282853126277),(346,8117549265122504097932),(349,67102098387169056237207694),(351,1153058409375260853),(352,1108009767241474203),(366,12819284126),(367,56630687752230),(368,9335178533710866424028),(372,279806488733480985624320548910),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(385,15302492357),(386,13691822212),(387,15302434948),(400,279807396018245097444260397102),(401,126457663250566),(411,207264250519590),(412,1837526928123871308),(414,923326993851793540),(417,932334193106534532),(420,986377388634980484),(422,119860593524899),(428,59152937987187786304390413185527955492),(430,126034501605920164077404172),(432,3186694),(447,227056735150159),(449,1153060609606778941),(450,33249260510085932839911446),(453,77380144848956866029813934),(464,15053052129185513554001),(488,1319612968828518444),(492,119861130453138),(500,29319919527919614859411478),(502,9335097462319832539309),(508,1580821749363753036),(510,999917878962077846),(513,8153897773728505528328),(523,124826092304153396034289690),(529,1121500773102297238),(560,180326685524009),(582,213861857525859),(586,116011094679716),(590,1603340847750594596),(607,619042261483807790925434208406),(609,202865264607273),(613,229254953050189),(615,76473745654667421699965096),(644,1639371844329701452),(645,110025384171170425272369220),(646,1639370194458083372),(652,247718872373968904),(655,8449626711987856973988),(657,1080994217999302828),(658,1135039063399170220),(666,13503521126143398363182),(671,131957436235950),(672,131957436039342),(673,131407076245678),(676,1121523865061089449),(703,1945622115810689074),(727,66524144877606),(729,136904969756726),(736,62129789739056),(746,138555311210682),(747,9335097462319832473764),(748,1121499673590669476),(751,680073782853107720),(752,77682819084263437972709545),(772,162730472685604),(773,175929444081696),(774,3219462),(775,27716960366),(776,176473763921928),(777,1751958533056086060),(778,3317766),(779,3350534),(780,945855437886111891),(781,1261038134985228295),(782,1139547611097309365),(783,3022969),(784,70730462401132714161070230),(785,3547447),(786,1860016886029533206),(787,47282624061446),(788,21476384800),(791,3449113),(793,3514649),(794,3547417),(797,3285285),(799,3350821),(802,3350823),(805,9076816013242425368754),(806,153934379614230),(808,3547433),(809,219906218311731),(810,216057927614515),(811,1783483730447679532),(812,1819512527466643500),(813,1842030525603495980),(814,1751958535203831884),(817,1769972933713313868),(818,1806001730732277836),(819,1824016129241759820),(820,2548009),(822,3449143),(825,7674638263316085088398),(826,477415099498610732),(835,3547457),(836,67102172214685994126139542),(838,3252551),(839,3285319),(844,3481929),(845,66525822763016),(847,224307217989731),(848,222108194734179),(849,139104932520117),(850,1878068121400131634),(851,3318111),(852,8781695141208258961583),(853,80273342496875),(854,756685010740740136),(855,1517771354580566092),(858,3579082729299630407712),(860,3514709),(862,463926292795129878),(864,3137879),(866,2924825),(868,1026900988382969956),(873,138548264091780),(874,1080944183911415920),(880,3514721),(881,963850593599782998),(883,819735405523927094),(884,1035908187637710950),(885,1008886589873487968),(887,227055459819558),(888,3481957),(893,3449191),(894,3481959),(898,1400642026651025416),(903,98965845491844),(909,3481969),(910,70730683699002957085638806),(913,1860053722890649650),(914,557135889458790364289495687303),(915,5213203265182545509298726564601992),(916,1031448572636463213),(919,3449209),(920,9076870068535266418886),(924,66524480405536),(925,8412544059460740776073),(926,1117012568181407864),(927,3137893),(928,8560329705973257527462),(935,8560329705973257527465),(939,238047958810646),(949,911230263721344437425042890769),(950,86871217586308),(954,7932928714643804045462),(960,609133602644387472758243901599),(964,8523364128893101547655),(966,138554573168781),(968,8855504633851362640032),(970,77380587633869427754893516),(971,8120664096),(972,76473118411324069772697733),(974,1585329197751574560),(976,62870599741582824055120008),(978,1878054926790836274),(980,67102135285160803283681422),(981,195719848542244),(983,126455917502535),(984,1657386791521067056),(985,1080987069898653895),(986,9224227824150620070047),(988,13691822245),(992,75264192533139553281425462),(1003,131956831846511),(1013,66528037044241),(1023,828761849185247365),(1024,522466313918402277334697787524),(1025,51682885427222),(1026,1058473471284535465),(1027,4361173682034490242070852326752391),(1028,11437828101946676273185),(1029,6493974569610130817105),(1030,1116972980930379896),(1031,1139547059999326328),(1067,1540287703718486098),(1068,101167217877125),(1069,9076653869361651949718),(1070,846777897163497605),(1071,188022797295638),(1072,186925231865924),(1073,25636356179),(1074,74961813522299904649920672),(1075,3416421),(1076,34156213174253781957345348),(1077,180871810433032),(1078,3383639),(1079,1481732111664201783),(1080,3383607),(1081,2547993),(1082,112713163833498),(1083,72845455256526777146785932),(1084,1071984270166614182),(1085,210014909112423),(1086,170432557146134),(1087,227055459819542),(1088,1544788004340949014),(1089,8560320698774472663204),(1090,227055460081719),(1091,945853788954214547),(1092,3383679),(1093,846764701547389068),(1094,130304208404580),(1095,9335174030110769250488),(1096,1612349146651205702),(1097,3137657),(1098,2629753),(1099,544997683829129248),(1100,2810197),(1101,1441184868859117585),(1102,594278926303732231058777817224),(1103,3137889),(1105,2941271),(1106,13135613059886018494500),(1107,3416405),(1108,2892117),(1109,1445708812874547232),(1111,9187491976835109216406),(1112,1603336999258267693),(1113,477434893191184390),(1114,9335174030110970650812),(1115,8120565792),(1116,60479448154144),(1117,2629943),(1118,247725470517608480),(1119,135802304004277),(1120,9335178522163913654413),(1121,77380587593332632860598448),(1122,1724940787072729168),(1123,9445872508951536042172),(1124,32039854985043497118449708),(1126,7932928714643804070023),(1127,1153058408301527223),(1128,103366442524819),(1129,1153060609606779061),(1130,210014305050718),(1131,18857984032),(1132,25636462686),(1133,1053947328648847525),(1134,1153060609002676412),(1135,2924885),(1136,9482766002593493065906),(1137,8781695141206178586793),(1138,139100570443957),(1139,7010591510958125162646),(1140,9445854497302006636713),(1141,1044936279962443912),(1142,1153060607593250925),(1143,477427195468939270),(1145,3383655),(1146,25636380763),(1147,77380587593335931865440464),(1149,25636356147),(1150,1139534415481462938),(1151,13134568224771730079753),(1152,24764170350),(1153,1153060609606820021),(1154,131407076188334),(1155,1126021967399051411),(1156,1481746406724902982),(1157,1720563080654151702),(1158,569517405619501529370367164550),(1159,53329535508518),(1160,1932106369059225632),(1161,138555311251631),(1162,25637642463),(1163,136904969756841),(1164,216195324652552200),(1165,75264192600716641195188359),(1166,1477242806694608904),(1167,9076816018191502762162),(1168,1540284404713799750),(1171,109409527963689),(1172,3449161),(1173,3579091732649654616072),(1174,76473266007791356970631330),(1175,3800466176182147350536),(1176,549490835277103142),(1177,477431043759636486),(1178,187471430713385),(1179,623994323983129723818510745796),(1180,623994324093810174514053849224),(1181,1139542110049312935),(1182,3449129),(1183,247724370334842902),(1184,101167352160420),(1185,414376251064090632),(1186,139102919516319),(1187,9335097462319832735908),(1189,131957435981998),(1190,1044961022799618212),(1191,13209264933140576002086),(1192,1139539361270186146),(1193,103366442524835),(1194,67708037108559861022572640),(1196,12545182136589078683686),(1197,1878060425020145732),(1198,14462706768234515324934),(1199,136901815623861),(1200,9224412492627606724791),(1201,3514711),(1202,9076843046387410083975),(1203,21476155452),(1204,9445818464106941358256),(1205,616564868735153834017265303702),(1206,9335160511064878760114),(1207,1040454673789214919),(1208,9445854497302006989014),(1209,1585329197751713824),(1210,23689920544),(1211,1585329197751697440),(1212,193521630584924),(1213,162730942472230),(1214,1333127614860410888),(1215,1603349094557589572),(1216,886432171481282684979665190950),(1218,3514697),(1219,9187550532977523703905),(1220,9187586566722412093624),(1221,180325276237865),(1222,238054401114120),(1223,1153058409375654072),(1224,186923755470930),(1225,3252230),(1226,15034163287),(1227,1697913689065578537),(1228,1121528813870391480),(1229,180326685523976),(1230,8191210155471317229718),(1231,14564376673),(1232,9076816018191838306482),(1233,846777897297813668),(1234,180324605132841),(1235,15302295621),(1236,8892402627796626964589),(1237,1080968925809016990),(1238,125356539945014),(1240,3579082725450399875080),(1241,12819210398),(1243,238047958810662),(1244,8634116660276118233255),(1245,1477242806694625321),(1246,1031425482020004013),(1247,1121523316177813670),(1248,136901480063140),(1249,1603372183831986244),(1250,1783483732595425356),(1251,1053946228801650850),(1252,34156213124709237045723168),(1253,34156139337732942207516704),(1254,180326685605958),(1255,138001327235236),(1256,9445872497403912167588),(1257,1153060607593193636),(1258,117658348609669),(1259,74357239914028594649227462),(1260,9076811514592278274246),(1261,3984951637364395507720),(1262,972895730301067411),(1263,2924841),(1264,508963388580478998),(1265,9076694401758298259591),(1266,66525822763076),(1267,569516195697485668369336287366),(1268,4095641104608263618604),(1269,188570942341128),(1270,8523224525002509770911),(1271,508966136084504593),(1272,34156213174254881468710950),(1273,881516073602662532766835114052),(1274,24093081710),(1275,1607847196761096240),(1276,1612350795918647366),(1277,1657386792527913008),(1278,1612356293946564678),(1279,881490688558545371189553700932),(1280,77379554463065167451390111),(1281,77380144799408473029337248),(1282,9445746394416664912032),(1283,9445746396066469306528),(1285,1121523316177961144),(1286,71937838568131166416920721),(1287,138001327259829),(1288,9445872497403912192181),(1289,841876607301413202392781570116),(1290,9224493560170953719986),(1291,66526292525078),(1292,66526762426390),(1293,1153060609606820028),(1294,9224227824150620029087),(1295,210562785665046),(1296,846777897163235461),(1297,9445872513900143747260),(1298,9445854489604888641720),(1299,1022420481855627428),(1300,1477242804748034056),(1301,124806919266468),(1302,8892371100950437871782),(1303,8449626707038779580580),(1304,1477224662806372369),(1305,8523224525002509566087),(1306,67102393539577835217404049),(1307,1783483733065326668),(1308,1031425481885761669),(1309,9076874545743393079471),(1310,9076626847213997645974),(1311,202865264607240),(1312,508963388580560913),(1313,1612349146651205670),(1314,8523251547150365401238),(1315,3375225),(1316,131951059410985),(1317,9076816013242291151026),(1318,72846082459336082153635976),(1319,990895283188793477),(1320,1612345298226036774),(1321,1612345298226176038),(1322,1139540462862303355),(1323,74357571811289139212730518),(1324,126037453499358650271760452),(1325,188571613446152),(1326,1130533264211607716),(1327,16913301573),(1328,3911173646276834435111),(1329,175929444540457),(1330,544961945942654984),(1331,1333157302144147492),(1332,1139540462862303411),(1333,5132043909859618731993148339519633),(1334,13577312605488041033805),(1335,13208364209366676987945),(1336,21475631152),(1337,1441214007192395808),(1338,202317723689008),(1339,9076798001593969074199),(1340,118209647992979),(1341,170427993702433),(1342,4021840617514677665836),(1343,609136625549340423124380074134),(1344,68915708509054978114191514),(1345,72845455265533976401526924),(1346,123323420585954960200040480),(1347,549492487162134560),(1348,6510305312),(1349,743160462191173640),(1350,186923487027268),(1351,193520556793888),(1352,210014908588079),(1353,103366241173541),(1354,1153060607593251003),(1355,154486752968712),(1356,1026918033095172228),(1357,115461677146726358398419094),(1358,1080983771162443888),(1359,162730942472228),(1360,162738794266665),(1361,5030646713494869977243921834754168),(1362,7674638256168252801157),(1363,170432557146150),(1364,180326685605896),(1365,180326685605929),(1366,1657454962584436816),(1367,53199119357156548477517959),(1368,8892371076208741654664),(1369,123708816703633),(1370,26642669591),(1371,3137817),(1373,8120967216),(1374,25636585579),(1375,3129451),(1376,1116996073828974756),(1377,10920657159013529616391),(1378,3088713),(1379,4132561614353581309996),(1380,1026940575633997924),(1381,270246217567698966),(1382,4132561616003654074417),(1383,1720545485649223727),(1384,1639371844329504817),(1385,13134536697925876686916),(1386,195720251220004),(1388,1396146124343336982),(1389,5132058759699407531524040141357188),(1390,31133566403654604560826376),(1391,1612345298024325127),(1392,13209309965288424726560),(1393,544994935318528068),(1394,544994935452770340),(1395,1612345298024915023),(1396,66522601144328),(1397,609136625549358428175966994566),(1398,1603340847884836932),(1399,1603336998922854436),(1400,1612345298225651719),(1401,1837528577726980174),(1402,14094897806459651350560),(1403,108312969494662),(1404,180326417072145),(1405,139100369076388),(1406,153941761663008),(1407,1531274456344436813),(1408,74356870862035935812698271),(1409,972895727079120967),(1410,1603372184301772868),(1411,1837526928593756238),(1412,195720251220036),(1413,25636487227),(1414,544996034964373574),(1415,11437828103597084565526),(1416,40047740004103236916432252929966219399),(1417,72845418376549429549342860),(1418,8892371093253319286929),(1419,262474119257702077044296835078),(1420,3800277003554703802376),(1421,1819512527466668073),(1422,74357830281905344559374511),(1423,981902380337037398),(1424,69823657410009289765077124),(1425,72845455265533977341075596),(1426,238047958712342),(1427,1117010917370028152),(1428,131957436063918),(1429,15053002578593220976646),(1430,186923151482948),(1432,186931137445956),(1433,9445872508951536083125),(1434,999917878961037335),(1435,348491185552477204878943435650418651660450),(1436,7674638256168252850309),(1437,633901773822875873974379053176),(1438,9445872508951535780027),(1439,101167352160414),(1440,77380587588826833874288800),(1441,12987985061900917964832),(1442,180333127974920),(1443,99517749035069),(1444,4665486585927598045062429685121126),(1445,99143944944950097314693188),(1446,1477290084553752584),(1447,108211847827261846859669536),(1449,767554864691446076313067438124),(1450,1612345298024800335),(1451,180333262274628),(1452,74355948497810652570968233),(1453,160536012849189),(1454,138555311210687),(1455,119861130453143),(1456,3088737),(1457,193520556818449),(1459,9445872513900143747292),(1460,508963389050642514),(1461,8634058124478226169896),(1462,1544796801508089926),(1463,1603411766250586180),(1464,8412544059460740776068),(1465,8892375604550803300525),(1466,454914145738424328),(1467,1062977070912282788),(1468,9335174032860353700024),(1469,1121526065091354820),(1470,52896666541324006669254792),(1471,609136019573626447386241253544),(1472,1121527164602982497),(1473,1153058409308528824),(1474,4132561614353581309989),(1475,180327490813969),(1476,1035925232349929606),(1477,226504764604424),(1478,1603340847884836900),(1479,1333122117302255623),(1480,1153058409375260841),(1481,1540278906820018231),(1482,3088695),(1483,4624946529149222983783415943594149),(1484,1720441585491435542),(1485,140754468692149),(1486,8302034753247350751377),(1487,76473450434700800018350225),(1488,66525151657992),(1490,3579082718850914066440),(1491,8523368657784919343254),(1492,1139548161390158005),(1493,77379554490087314904318097),(1494,1153058409375654104),(1495,197367035363369),(1496,1153058409979633880),(1497,1153058409308528856),(1498,8302034751044568457297),(1499,9076798002144061571207),(1500,8191327264457945768071),(1501,9335137996365948010660),(1502,74357461301979076927676551),(1503,1121528813937500375),(1504,8560320698774405283972),(1505,3210102802482377187336),(1506,9445746397716005191839),(1507,71335183677961894706487477),(1508,153933775552529),(1509,197366028582950),(1510,74357129229057803783684231),(1511,1153060607593439420),(1512,1130525566757953671),(1513,9445872513898733904027),(1514,9335174032860353331369),(1515,1044962122512498852),(1516,8302034751047790600351),(1517,202317723713553),(1518,1135039063399170237),(1519,9224385468831423414426),(1520,9187586561223779877033),(1521,2695489),(1522,1657386792661942313),(1524,495449291633590304),(1525,8892253978219376681096),(1526,3800484193329905958953),(1527,9445818463007429746864),(1528,77380144848956864486310063),(1530,9076798003793396162710),(1531,70126220762173494038659208),(1532,9335137994716412084412),(1533,7932955736241568268438),(1534,9335174032860353724600),(1535,126457663250599),(1536,8523224525002509721750),(1537,21476286524),(1538,9335174032860353716408),(1539,103366375415977),(1540,125906363785385),(1541,124830261889887226208985143),(1542,8560118009301034123397),(1543,131957436039345),(1544,8449455565305607004329),(1545,1153058408301519029),(1546,8523251547150365376678),(1548,14832672933),(1549,71335183677961894706446504),(1550,76473745654669071571763384),(1551,886453927976544622506294968326),(1552,1040457421293019305),(1554,1153058409979240617),(1555,77380403053828803833544864),(1556,1396149423549374502),(1557,108210298300736012535848998),(1559,1612349146651205719),(1560,9445872508950931742893),(1561,544988887400448032),(1562,1540287703248683030),(1563,160535408943141),(1564,131951059804241),(1565,1139548160517742780),(1566,9445818456959444689056),(1567,1657386790648406055),(1568,911158025127178101262171881548),(1569,210014103625815),(1570,68010268423848631332905102),(1571,8634089656273022886021),(1572,1585320401457225760),(1573,1697916439925325892),(1574,1139547611097129129),(1575,459392453443903494),(1576,477413449425846278),(1577,609138438975003848568770707606),(1578,9076870067985376010409),(1580,9335174032859279843512),(1581,1657386792662081584),(1582,1008926177124515936),(1583,1477234009930588228),(1584,130306893258912),(1585,549710667369995814319500083332),(1586,188022327492687),(1587,8560329705974398263431),(1588,14610298741271156154444),(1589,13503521126143398363185),(1590,477431043759579142),(1592,140754468823228),(1593,15772483813),(1594,9076870067985174806567),(1595,1071983720276615337),(1596,117661570228361),(1597,180333263233104),(1598,9076870068535266394247),(1602,1657386792192319536),(1603,1265570875697807428),(1605,10920936392637465042952),(1606,463926293131092009),(1608,1058471263267897385),(1609,140754468823260),(1610,238054401302578),(1611,136355212820512),(1613,66526292525111),(1615,180333262446672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689107,get4 s2689107 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689107 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c091892f1921 0x3d42dc84fb0ada 0x137c02a819109f2 0x13943e684d9107a) (w 0x16ca0edc195108e 0x1d8c11c811f1632 0x1540ed88270786 0x13642b687cd107a)) (q (w 0x13e427d884709ca 0x65407a85b90322 0x77e48b80f483b7 0x48c17689110d09) (w 0x17942158c71058a 0x3d42dc84ff09f2 0x77c3e6823b032a 0x3d42dc81b503b6))) (q (q (w 0x5ac4c940f5832a 0x6d601e8322832b 0x195a07ac0f5109d 0x2d6c24b41db956a) (w 0x96413e41df8936 0x112c29885f08697 0xfd6226893287b7 0x6a227ec63d0289)) (q (w 0xed22b2c1430466 0x2cc60f45b18d5e 0x16ce2458af107ca 0x16de0b7831514a1) (w 0x1d8a31cc44f0671 0x48c08f88270786 0x2e3c1d288b28cf7 0x10ac0a08c3308da)))) (q (q (q (w 0x1f8c16985eb1582 0x194427c84ef09fe 0x16b439b87350dc2 0x17f441381230f9a) (w 0x3d44258847109e 0xcc41ab84708d2f 0x112464846af874a 0x199c58d82ea8def)) (q (w 0x11bc1ce85f50b92 0x20f426986f7033e 0x222434384ef0d2e 0x1b8435787370e56) (w 0x1542d68735130a 0x48c07a884b0f9a 0x211c42785fd104e 0x11bc01788b28d2f))) (q (q (w 0x1a5c2b5839b1316 0x261437080d30d5e 0x16b439b87350c6a 0x17f4413812300aa) (w 0x64427c84ef09f6 0x213c07a884b108e 0x3d464b46978f9a 0x1f341e187630472)) (q (w 0x13ec34b856d0cf6 0x1abe423819109f2 0x1b84238842b1925 0x1abc41385ad0e6a) (w 0x1a5c2b6839b0cf6 0x211c0c884f909f6 0x19ee42780f51096 0x1a5e0698af11325))))) (q (q (q (q (w 0x11c2357c04b1325 0xbee1d282fb15a6 0x1a5c37bc04b1265 0x2d3c17d8a8f138a) (w 0x18d409184ef0916 0x23cc39688670e6e 0x16b439a86e10e56 0x31ca277c0f51096)) (q (w 0x197a34bc83309c2 0x197e120804b0c1a 0xc2456781eb065e 0x302c04282eb05ce) (w 0x15ac3fb839b078e 0x13bc41e84db100a 0x188c44489850d2e 0x1cdc39587350d0e))) (q (q (w 0xd1c1a084fb0b5a 0x48c0cb819109f2 0x211c42785fd104e 0x2aa2042c0f51096) (w 0xe6c1e1876300a2 0xd0427788268683 0x20cc2d58735130a 0x15b426d84e1107a)) (q (w 0x211c33d80850ad2 0x212c0c884f909f6 0xb4c61d408581ea 0x18220c8c4f909fe) (w 0x14b42ab434182da 0xcc21e3c377068f 0x13ee1a984ef80aa 0x195a0c8c1910fc5)))) (q (q (q (w 0x32c42f4195832a 0x1a5e11d85588cf7 0x185a3b1c23b05c9 0x10403847cd8162) (w 0x1fde09188968fc7 0x199633286cb0861 0x6464138191109d 0x179a365c42f08e1)) (q (w 0x151427c84ff0c0e 0x1a1c17382c508ca 0x3d442585ad0e6e 0x6444278123010a) (w 0x3d60a2849e810b 0xca20c8c1d50c81 0x5da27cc37706f6 0x27f443d41918322))) (q (q (w 0x201621585e489ff 0x221a40cc5730969 0xc40d3482784ca 0x20f608f87ea9067) (w 0x3542e982d70585 0x1ab44e381e50026 0x97403a807900f6 0x22da423c0850f16)) (q (w 0xc541f5484b8196 0x2cb2427c7cd0c2e 0x9c50b48878822 0x19440b78315034e) (w 0xb9218ac5ab0e6e 0x125a450c25b0556 0x271417f83e115e6 0x217c1f5837b082a)))))) (q (q (q (q (q (w 0x219c45383cd1096 0x16ac395886d0e5a 0x264c450872309ee 0x1a1c1e6884f0c2a) (w 0x16ac395886d0e6e 0x240a18ac48b062a 0xabc20b48a18bfa 0xbfc56983e0855f)) (q (w 0x74c3298722882f 0x11340cf41d389ee 0x13cc29886590672 0x2b4457281991486) (w 0x8cc42786150e12 0x274a0ccc5b7045a 0x194e2fe85b7887a 0x309c46e845b16d5))) (q (q (w 0x4a42fe82d31736 0xcd421848ad810a 0x18e63e68638866b 0x105c18a823b0331) (w 0x219c45383cd0916 0x2224479886d0e5a 0x20ca0ccc5ab0e56 0x1f3430b83eb0092)) (q (w 0x73c16382e2862b 0x3342b281a702f2 0x31ac58542e38196 0x74a465c44f1067) (w 0x20cc32b41d389ea 0x15cc2f944f58e1a 0x212c0cf8b1a8caf 0x185400081d30e1b)))) (q (q (q (w 0x22241e68a190162 0x232a419c5ab0e56 0xb8c465cb1b0476 0x1c4c33b864103a6) (w 0x264c30686150002 0xb8e44480b10f9a 0x132c58484111265 0x2aac17e89910622)) (q (w 0x1cb443388a7079a 0x19de1bd8735130a 0xf34171871387d6 0x21b439b86510d0e) (w 0x66441985ab0e56 0xdd421689c48333 0x11bc1f38c4908da 0x132c61942e3879a))) (q (q (w 0xb8c2238c69160e 0x1f344c9800103a6 0x48c43683cd0162 0x23c622683389067) (w 0x1f4c169843d10c9 0x21962d1876f0252 0x1f1247cc1290edd 0x664248886590ca)) (q (w 0xce417f83e09223 0x111c2218617160e 0x34c42f83eb0056 0x1f2c48881231066) (w 0x1cdc31a83cd0332 0x1cac436872d114e 0x6662d587350dc2 0x217c1e686771725))))) (q (q (q (q (w 0x16ac395886d0166 0x2644583886485ff 0x2e4c1bd84910c2e 0x1f2c059885f079a) (w 0x1cb4453872b10da 0xbfe0cc82ff0b56 0x2e4c17f80310505 0x188c43681990166)) (q (w 0xf342d587370e56 0x104c47d87228333 0x15dc157825a85ff 0xabc2e48722855f) (w 0x6a41058178855f 0xc40d24413834a 0x126058804907d6 0x19de2f585c70be1))) (q (q (w 0x215a419c5fd1665 0x2196395886d079a 0x51c0d381c702f1 0x21940bcc413186e) (w 0x183432086150c7a 0x21962d587370ca2 0x1c3605886150e19 0x2cc0cc80cd10c9)) (q (w 0x1c8a432ca190162 0xb9c1558b0b095e 0x30dc58d81a50b96 0x74c06588891096) (w 0x185431e81790002 0x2c4066860d0c82 0x1cac0cc83cd0166 0x16ac39b86510d0e)))) (q (q (q (w 0x185c61b804882f3 0x12247dc63f062a 0x74c31d8001028e 0x1c8a000c86d039a) (w 0x261427d41cd8556 0x74e2d583df0e6a 0x22240e98abf0671 0x5e447d83eb06f6)) (q (w 0x1cdc328872b10da 0x10441e681990b56 0xbe419c41d390ca 0xfac1bd844d0c77) (w 0x1944000886d11f6 0xf342d5872b0e6e 0x2e64279863a8003 0xfac1bd8889089a))) (q (q (w 0xf342d5872b10da 0x23ec43280010c77 0x1944395886d02f2 0x74c1f081990e6e) (w 0xf342d5872d114e 0x69461b81a682f3 0x79442387a883a7 0x3e40ab80d700d6)) (q (w 0x9743c5827501e6 0xabc19c47a9810a 0xc3c17c830b0d3e 0xf9c30a87cb07be) (w 0x16ac395886d079a 0xd4c17f8338855f 0xc3c18583310d3e 0xf341f382af07c2))))))) (q (q (q (q (q (q (w 0x21b439688a70f96 0x1cd44c2872b1112 0x1ea403942af8b56 0x9d407c815b02ae) (w 0xd3c3e9843d05a6 0x1dbc3e2812904ba 0xddc47842ff8882 0x1f1c3e582ff065e)) (q (w 0xf942d58735130a 0xabe3df80ad055e 0x31a45838aff08e1 0x264c15782e3088e) (w 0x2c406580cd0f9a 0x6643e583cd0166 0x1cac436872d114e 0x5e42d587350dc2))) (q (q (w 0x1f2c18883f4855f 0xfac42f82f906f6 0x156217fc3cd10da 0xabc17f43f5847e) (w 0xbfe0bc85ab0e56 0x111e19c83110c2d 0x21b41f5837b0f96 0xee41cc47a98822)) (q (w 0x794293807d001e 0x35c039854f0d5a 0x3e43e780d901aa 0x1dbc09488ad01e6) (w 0xb4c560815b02ae 0xd3c1a9835b0fa6 0xbfc1f0842b0f52 0x1e2c1f185a30f8a)))) (q (q (q (w 0x1cb445381990f8e 0x217c22087330e36 0x21b415783eb0612 0x5e41e685ab0e56) (w 0xd446194199810a 0x185c19c8b0707c2 0x48c22180d30056 0x1cdc31a87cb0332)) (q (w 0xfac1bd872d114e 0x21b4157885f079a 0x5e60bc85ab0e56 0x286444487e10e19) (w 0x6660bc85ab0e56 0x13d2157c7e10c71 0x105c116823b0916 0x113422782af1096))) (q (q (w 0x2c406689930aca 0x229c39b8651079a 0x1cac444872d10ce 0x232a157c7e10b56) (w 0x199c42783150e16 0x11343f083390cc6 0xf34157871285ff 0xabe2d5872b10da)) (q (w 0x1f9212dc61504b5 0x8e411d8753173e 0x10f43b881291096 0xf8218ac7db0fd2) (w 0x229c000835189f6 0xabc39a89850e5a 0xc541f5837b05fe 0x1cac43688890882))))) (q (q (q (q (w 0xf342d587370ca2 0x18ec1a883388003 0x261439688a7089a 0x2e4c1bd80b30e6a) (w 0xf342d5872b10da 0xabc47d87e10002 0x1cdc328872b10da 0x5e40cc83cd0b56)) (q (w 0x1f8406582e28003 0x1cd437080b11326 0x28642d5872b10da 0x1ef40bc80010892) (w 0xc2c499400182f2 0x666156872282f3 0x17d2157c18d0999 0x140458242e38b8e))) (q (q (w 0xce217fc5ed13a2 0x17dc2fa837d0b92 0xd4629785f6862b 0x1c8a221c0750089) (w 0xd6c28644f58d42 0x18e621e882089f7 0x64a19ac3330669 0x10f4412463b8076)) (q (w 0xbe418881788d43 0x10443d8866482f3 0x1044218470d878e 0x17f43f2443195de) (w 0x14a427a47138fb6 0x162425144f58bde 0x1fbc2fe87f88f53 0x123c26984a28f63)))) (q (q (q (w 0x1f7c44687e5108f 0x2140f2484b8fba 0x1c76042871c83cb 0x2542393c0850e4d) (w 0x2144e3484f810a 0x22b6042893690cb 0x236a310c0850c41 0x21452b48cb810a)) (q (w 0x26042800891b7 0x4a007c085001d 0x21459b4013810a 0x23ee0428b1091e3) (w 0x311a488c0851259 0x2144b54917810a 0x21604289b89247 0x2492c3530651))) (q (q (w 0x9640cc492d832e 0x2d418883ea8333 0x24be004870e816b 0x148a49bc8a71321) (w 0x4c373494998c2 0x194c3fc49518012 0x25ae00986d292af 0x24009800f0dd1)) (q (w 0x26be44c8c349307 0x24be009800f125d 0x13840a685130949 0x4f409c8272936b) (w 0x53428984aa9373 0x4c35649c789c2 0x12bc0cc49d38012 0x28261b185e493fb)))))) (q (q (q (q (q (w 0xfaa50bc0630045 0x1f3406986170056 0x2528c3cd0246 0x135c5eb4a57853a) (w 0x24007896a9553 0x2ae6245849a92d7 0x17ac034806b0a45 0x3c3734ad381f2)) (q (w 0x2b5e3aa806300d6 0x1be373806f12a1 0x252572c1511551 0x3e4082884f0486) (w 0x25257fc06301e2 0x30843d74b0580f2 0x92c0f24b098612 0x35c0f24b11848a))) (q (q (w 0x213c07c80f300d2 0xb6416b81e49633 0x16340a88ad2965f 0x2cce169827104ee) (w 0x131a59bcc610bd5 0x3c4e94b5189ae 0x2546007895093a7 0x48c2368a51160d)) (q (w 0x2d6e12e8c0094a3 0x31243e683750671 0x1124065846f151e 0x1cc2c688c096cb) (w 0x3e41388b330292 0x301a460c85d04ee 0x13842b44b3385a6 0x15a63f287dd111a)))) (q (q (q (w 0x12c41088031189d 0xfac5b5cb990506 0xd4c3324ba3879a 0x12c41088c4e97af) (w 0x222449685f7066e 0x21b41e683e7005e 0x2f9e50c85a50e56 0x1baa5f9c25d0ffd)) (q (w 0x20b2605c0b9017e 0x11240008c179666 0x2cc5b58c9a983f 0x188c4968c1f0fde) (w 0x169439588890e6e 0x17f45094b6b8892 0x307e169843d1182 0x1d541dc800f00dd))) (q (q (w 0x36406a833100a2 0x3cc07c834f06a6 0xb4c19c83e108fe 0x185c0bc8129087a) (w 0x261439688a7079a 0x113c22684410e6a 0xf8c20583110ee6 0x21b41f587fd0b46)) (q (w 0x1be1e685a50e56 0x2d6c611c8e51085 0x311e4728838985b 0x315e0f881e90e71) (w 0x2bbc198814501a2 0xf8419c863706a6 0x5e4623861706c2 0x229c49683cd0622))))) (q (q (q (q (w 0x1cd44c2872d10ce 0x3024227844d0b4a 0xfac037800114ae 0x1694395886d079a) (w 0x7a4386406f96d6 0x10c417f81450f62 0x95c27a4c618ffa 0x5444ab82750a9e)) (q (w 0xd6c1a98c610fe2 0x18dc63687fd07c2 0xd8430a86cd0672 0x1ff430b843d05a6) (w 0x229c49683cd0162 0x1c6c395872d10ce 0x112400085a50e66 0x1bc5b5844f089a))) (q (q (w 0xb9c155865489eb 0x122c32085ef0e46 0x311c61185b31122 0x1a1c49683cd0196) (w 0x169439588f30e6e 0x30245ad8a5707ca 0x1bc05684f514ae 0x24b45d1406f8002)) (q (w 0x188c395888910da 0xf9605985a50e6e 0x14bc2f9406f80de 0xfac013832c89eb) (w 0x2614395886d0622 0xb6447340278e6a 0x17be1a983308b67 0x1dcc3fe8129183d)))) (q (q (q (w 0x2b5a320cc2d0fde 0x11fc3d8845b1452 0xe6c06c80d5090e 0xb4c19880f301f2) (w 0x1dcc3fe80cd0252 0x26143208a570fde 0xf8c20580ad0e6a 0x229c1f0842b0b46)) (q (w 0xc3c52883cd0e5a 0x1cdc31a87350dc2 0xf3463283e71432 0x19062d2872b10da) (w 0x1f3412d869f0f49 0xc3c32082fd02f2 0x22240cf80010e5a 0x21b41e683e7005e))) (q (q (w 0x1bc50c85a50e56 0x229c24584168003 0x2f9c000441790ce 0x514218400180de) (w 0x1c3461082370fba 0xca438983090f5e 0x1b341cd86370fd2 0x185c23f848106c2)) (q (w 0xf8c01381290816 0x1cd44c288670b46 0x24b43de87330e36 0x11243ed84410faa) (w 0xf8421580010ee2 0xf342d2872d114e 0x30844a58c54804f 0x1f341f5406f8b3e)))))))) (q (q (q (q (q (q (q (w 0xbe44d383391612 0x11342278027079a 0x21b449687bd0faa 0x9e00085a50e56) (w 0x1c8c293848909a1 0x60c09785c91886 0xcc43d783530b3e 0x21b41f383091112)) (q (w 0x115422d892e825f 0x1b3419a812e87d7 0x2d94066861704b6 0x261439688a707c2) (w 0x24b43de87350dc2 0x22240cf80010faa 0x21b41e683e7005e 0x9c50c85a50e56))) (q (q (w 0x4bc58489a6825f 0xf343ea802707ce 0x1ef42d2872b10da 0x61f2892d0002) (w 0x9e2fe83b70905 0x4be597899d03c9 0x2cda12dc52f0aa1 0xa6c16c8b2f109e)) (q (w 0xf9a19ac5890b22 0x30043d343e593d6 0xc3c1f24431827a 0x138428787a887cb) (w 0x27a42fb464196ce 0x1cac4448abc8cab 0x4366c4f70b4a 0x1e3c4e087b68003)))) (q (q (q (w 0x2cbc5ac47238272 0x166c138815510ca 0x2e440647a584ba 0x2cbc42d47a7817e) (w 0x219413b8149117e 0x2fcc3d287a70d12 0x30d44518a528d13 0x7460e884cc8f53)) (q (w 0x252c26447b189ba 0x269c484832891cf 0xe6c3ef87af0fba 0x2e4424184dd09c6) (w 0x31342fd843d0fca 0x4a434487e70fd2 0x1dc2344c0010e46 0x305c3ed4909967e))) (q (q (w 0x110422489090d12 0x22444518c348d13 0x2152496c7df0f5e 0x24224abc00111ca) (w 0x1e9600087230f4a 0x267641c8a5f0935 0xf9a3d2c7a512ad 0x1f7c3d787dd16da)) (q (w 0x1f945c884dd09c6 0xf343f48c4d0bf6 0x43d287e70d12 0x170c26e87de8d13) (w 0x1f6c1f184090376 0x217c5b283e692af 0xf9e1e689630dc2 0x31343f2812312ad))))) (q (q (q (q (w 0x166c34487db0fd2 0x1a2600087a50fce 0x30923d2c7a70f09 0x91460649578bfe) (w 0x17ec50d4a1989ca 0x112450f88d49437 0x92c63c81c2943f 0x8944a5839103ca)) (q (w 0xa4426e88790e9e 0x166c14b82630b22 0x294626e898e9453 0x1f9a529c14d0bad) (w 0x434482a1053a 0x295e02887668d13 0x1cf255ec5390991 0x30f41db8ad7886a))) (q (q (w 0x1cf2584c4850902 0x2cea59bc3b9077e 0x1cf259dc5cf08b6 0x2cec6134b3f88b6) (w 0x215416988a10bfa 0xb4c09488c10252 0x2d6622d80269677 0x2cea5adc3630905)) (q (w 0x21541f1882b087a 0x220442f4b3b8002 0x2d9605988818892 0x2cee00087fb1676) (w 0x26be1e689af1321 0x1a2459d80010f09 0x2abe02b8aae9677 0xdfe1bf830b1715)))) (q (q (q (w 0x7925b5c5fd16cd 0x85c08c4b6d8a3a 0x2e8e2eb81e49717 0x2e8a5f3c3670609) (w 0x8541698c11144e 0x17125d1c1c1038a 0x30d25f9c4e50bfe 0xca4349886d0166)) (q (w 0x1292604c3cd061e 0x304625381338266 0x284a60bc6870e41 0x132246fc9ff11be) (w 0x307e2f989ff8a4e 0x23ae0a888eb1745 0x113406885ef1265 0x2e4c42f82e70616))) (q (q (w 0x258c33e8991016a 0x19c443888a70d32 0x2cc13f866b0cde 0xb1412b83cd05fa) (w 0x1a243fe827704e6 0x13944c445ef9072 0x228e4518c2e9313 0x208c0598529186a)) (q (w 0x14a41c24ba39052 0x214c059848b061e 0xf345d184491086 0x139426e87fd1072) (w 0x161c13943858b86 0xa0c61f81769747 0x1bd443386230e2e 0xce428183a7093e)))))) (q (q (q (q (q (w 0x1854185844d0c86 0x2d45c9885f0c2e 0x2cc35e82fd079a 0x9fc2bd899c9847) (w 0x1b1c35f862310ce 0x1aec2bd87568d8f 0x2cc3638c228eaf 0x1a240cb87fd10a6)) (q (w 0x21ea363c5ef0282 0x20e2360cc350d82 0x1b1e59d89890d8e 0x1ff442180b30d79) (w 0x1a244cec5970282 0x20e459d86c70bde 0x1a244ce83848d8f 0x1b1c20485ef1676))) (q (q (w 0x237a1c2c83907c6 0xbf41e685fb05a6 0x13942fc85c48bdf 0x1fcc26e87c08b8b) (w 0x6ec06883e48d8f 0x11242e287f90d8e 0xf8c2f784090fde 0x2cea0ddc2fd079a)) (q (w 0x165c5f045ef8bde 0x317c21784468d8f 0x1a644c88a8d0652 0x217c35f86c3114e) (w 0x20fc0598449075a 0x111e17e83cd1046 0xde42a38b071051 0x125c1948c2f0c2e)))) (q (q (q (w 0x5cc43386990dfa 0x26bc3d486bf0d86 0x122c18780b31726 0x10242e286c7088e) (w 0xf8c17e81bb0bde 0xe1459d8689079a 0x2ea41698a0e8377 0x17be0f48550888f)) (q (w 0x1b1c41a8a1f105d 0x111c20488210b8a 0xe140dd87f10166 0x6ee59d868907c6) (w 0x80c1b489890a49 0x9dc25384a50b0e 0x5442718a2b04e6 0x170c47484090bf6))) (q (q (w 0x6ec27181511746 0x2c2a0ddcb3b07c6 0x4562e58259022a 0x9dc12f814903c9) (w 0x237e432838584e2 0x12d24c4c249155d 0x30d225ac52b02e2 0x14ae3ef87af13d6)) (q (w 0x267621a843b0025 0x1c40bf8541098d 0x1fa2507c5970f62 0x305c1754a1f8376) (w 0x70427287e4955f 0x5040b280470a8e 0x1ea42958329092e 0x269c24586bd125a))))) (q (q (q (q (w 0x43f383cd0fba 0x120a0e0c7af0fbe 0x4b43b8851b07d6 0x10ac1cd87530bca) (w 0x14ac1f0832900a2 0x2cc00087e70bf6 0x1b0c34c86bf114e 0x24b61e687af1726)) (q (w 0x153c621839f18d9 0x22344f0852902e6 0x2cc17b84a30a02 0x16042c1892d0922) (w 0x1d240e084e30b7e 0x258c43386990e36 0x2cc5c986bf0d86 0x17ec52887df0f5e))) (q (q (w 0x287c34487d5079a 0x70600081bb0fce 0x1f6c496cb650fa9 0x6ee34481bb0382) (w 0xbf44d78bb51811 0x70605983e30816 0x4a458485fd10a9 0x11043c283e30816)) (q (w 0x1fec00080b31006 0x6ec15180010d12 0x16344a48c3a93c3 0xee4039494984ea) (w 0x36400e81490e7a 0x11fc07980f91292 0x102c3328129069e 0x2154169844d089e)))) (q (q (q (w 0x200c22089e10856 0x2cc41583e30f0a 0x6ec15186890ff6 0x30fc62740738002) (w 0x21b438d8283016a 0x1acc35b839b0c46 0x7044c8847f0d76 0x200c22083e30816)) (q (w 0x1e141e680b30252 0x1cc42a843d0002 0x1fec0cb89e110a2 0xa8c41588370d12) (w 0x2d2039c0010376 0x7061e689911132 0x1d5e1f087570935 0x1fec059888100e5))) (q (q (w 0x1a2400081bb0546 0xc2c43784f880e7 0x2266094878490df 0x8fc46bc8d701a5) (w 0x149c5a8494980a2 0x30d42a783091082 0x1c6c4b1839b1726 0x19c4280812908fe)) (q (w 0x30ec3c284410cde 0x16342c8880304fe 0x214413a858704ae 0xf3432982d3087a) (w 0x102c0a880010166 0x4415885507c6 0x1fec05980731102 0x40dd86890546))))))) (q (q (q (q (q (q (w 0x2d418889ea80e7 0xce41858bc28623 0xc461e683110c2e 0x5124f0c1290ee1) (w 0xa0c3ab8177038e 0x188c378863d0c86 0x70435d86b70c2a 0xf3417e89af1322)) (q (w 0x173c0078a0e8383 0x18f61dc87950b12 0x47c24187530786 0x13743f485fb023a) (w 0x1e5654b80d28eaf 0x4b45cf863d0905 0x1d5c3ca80510ea6 0xd4c60487df09ba))) (q (q (w 0x10444378665069e 0x2cc1f183cd0882 0x1fa42fd86890faa 0x1cc21587e70fb6) (w 0x200a31ec3df0002 0x1f5431e87578166 0x70231ec0730d12 0x1f5431e80b3032e)) (q (w 0x70603987dd0d12 0x27fa31ec3051159 0x283c38f854f030a 0xee424789850fca) (w 0x1d4c2958331173e 0x138c1f1811f01a2 0x239a437c5fb0906 0x5dc24789bf0412)))) (q (q (q (w 0x5942bb86c10fbe 0x1b063f2828304fe 0xc243d785270e61 0x1a6438d83290a9e) (w 0x190c3f286c10cde 0x12c3a98615173e 0x16d4437879500a2 0xf343b881290902)) (q (w 0x1f9c2fd84e30166 0xc122dac1970002 0x128c252835f02a6 0x190e27185e50b12) (w 0x31b45c9804b14b5 0x190c28085b502f2 0x10f409484830736 0x113422781c1079a))) (q (q (w 0x2cc40184410ee2 0x17ec0dd86890faa 0x1cc3f387db0fd2 0x47c4a441798002) (w 0x70621e8bc48377 0x22040bc45b58bf6 0x1a2403987d50166 0x5445d188e880e7)) (q (w 0x10ec56b417989c6 0x5e615181788c87 0x24ba344c0510ea5 0x96a360c4330872) (w 0x60c3d8425b8462 0x21be59789228f63 0x215a491c583094d 0x278c17848a39146))))) (q (q (q (q (w 0x26be1ec8a149293 0x27ae05c80bf0da5 0xa6a4ffc4e30b85 0x60c0378a0f85b2) (w 0x1ec62cd87b0943f 0x16fa528c2a114a1 0x16245294a5b89c6 0x2b5e11f82ea952f)) (q (w 0x167c50f4b09824a 0x213c5888bf0943f 0x2c445f74b3b859a 0x13842878b3b167a) (w 0x98c55e81e49677 0x167c597829b0b22 0x2ed61d7832e96a3 0x2f1609a884f11e1))) (q (q (w 0x233a5f0c3a70cc9 0xe1c24148cf8542 0x222446a4bef871e 0x1a6437e819a9813) (w 0x122c35f86c310ce 0x1f6c3ee89a71242 0x66e18783cd0f7a 0xc3e3ee89a717d9)) (q (w 0x1ea2361c1c915d5 0x1f7c3ea816d0166 0x182632886089243 0x7920ffc1ff139d) (w 0x14dc2b349cf943a 0xfe01f84cc97db 0x1332611c21b0d51 0x1ec04b48e791ce)))) (q (q (q (w 0xa6c0c489ce984b 0x14542b849cf8b3e 0x30b61f387348ae3 0x7924e7cb2f139d) (w 0x2c742f68c2f8a2e 0x1c2621c5890ba2 0x2d640308b51017e 0x311e42781290312)) (q (w 0x792629c59f18a5 0x222418a47b58f6a 0x1b6c36c87cd082e 0xf3423683e90d6a) (w 0x306c51143158892 0x17e428785810b06 0x166c4b846b589be 0x13640cd87de92e3))) (q (q (w 0x11942fc83e312e2 0x2c740f2419b925a 0x311a496c5890ba2 0x288e42782d50a72) (w 0x136421e8c431435 0x2c762cd878f0bf2 0x122c21588ed13b5 0x2c743ef87af061e)) (q (w 0x1543ee89a70bf2 0x11d45f686c0963b 0x288c3b844758bc6 0xf8c26c8bad08ea) (w 0x2bca23ac78f0bf2 0x276c058844f0c2e 0x14ac187848b07ca 0x2c7423a87df0f5e)))))) (q (q (q (q (q (w 0x1f6c4d383cd00aa 0xa944cc40b18fba 0x1f743ed80b11242 0x22d2058c3cd0336) (w 0x10f44b8419b89be 0x133c2fc84df07c6 0x1ad426f85bf054a 0xf965978118861f)) (q (w 0x1ef42fc830f0161 0x134c5bb40b18fce 0x113e4fb8b8c861f 0x27c04b821904a5) (w 0x15040348c248433 0x94e0938b2903ca 0x1ed223ac5d116d9 0x14ae2f5851d165e))) (q (q (w 0x178e28d843f0bc9 0x149c2948b810fe5 0xf9c34282ea8bcb 0x1ad6224823b0246) (w 0x154a3dac0030d85 0x149c2808309147e 0x624354815d137e 0x154e24784d503ae)) (q (w 0x17b245ac12d0139 0x11d642785e908ea 0x283a1c1c5c70705 0x305c17249218312) (w 0x1f943f086b492e3 0x11d621e847493ef 0x1c7c176870d0cf5 0x1a4c4c2868710da)))) (q (q (q (w 0x8ec5558b750d3a 0x1d5c3ea467b80aa 0x303c10a84d1066a 0x40c04b809b18f2) (w 0xfac22d807900d6 0xec424187530882 0xb14427867b0736 0x1e3c1f181291682)) (q (w 0x10f424887e50fc2 0x1f6c2fd87710fb6 0x22d219ac59713ee 0x14f4113875318f2) (w 0x308c1cd83b1137e 0x11d42a981890d52 0x13542df82a500aa 0xf8c2cb83350fba))) (q (q (w 0x17ec3f2823b0f1e 0xcd63de89f70fb6 0x120c1cd84c317c9 0x29043a9812b087a) (w 0x1ebc5b484410ee2 0x17ec19a87d70fbe 0x1ef411d89f70fb6 0x2c605883cd0fca)) (q (w 0x248219ac06b06e1 0x10941ec43eb8b3e 0x98c4b082c30152 0xb0e05887e684c7) (w 0x230a212c59918b1 0x167453f44c38bfa 0x19ee2d087808aa7 0xe123abc9b911bd))))) (q (q (q (q (w 0x13c4190438592a6 0x1e0626f8c1c8643 0x30aa3d7c9b911b5 0xb4c46048c382e2) (w 0xdfe1cf837e9183 0x2bfa386ca750e19 0x136c5e248db800e 0xd6656a835891bf)) (q (w 0x2622490c2d311a1 0x213c2954953824e 0x236e09388da8a57 0x1e024b0c5971809) (w 0x2b1a3c0cb790b06 0x10f45084989874a 0x104433249b985a6 0x1d2c2bd89b693ef))) (q (q (w 0x4c629488d50262 0x14f42418387098d 0x17b428d895108b6 0x2e6c21e84750252) (w 0x1e4e247879305a6 0x1944436804918d9 0x1261e687210e2a 0x191c43680b518d9)) (q (w 0x12434b83270352 0x128c25385010282 0x12611d83cd05ee 0x274a05ac29f1371) (w 0x17b4241851b0772 0x4ac169843d1736 0x1a5e0eb852a864f 0x17a42f685d1185d)))) (q (q (q (w 0x294c0f249b7909e 0x26e629585890ba2 0x2cfa507c7e100e5 0x7d42a84a2388aa) (w 0x2cbc51a812e947f 0x1896312862a946b 0x2542520c5c91191 0x2c1c18a4a7596ca)) (q (w 0x1f343fa87f10fe6 0xbfa18ac1230166 0xfa4379842b07be 0x1fd43f8844907ce) (w 0xc544408123079a 0xc5629d81e485ff 0x1fd43df86b50ff1 0x47c46b43e996ca))) (q (q (w 0x5b43d446b5809e 0xdcc5d882fe8f53 0x18740cd8b9b14ea 0x1a8c1f482d30bf2) (w 0x208a17fc3e30812 0x66c5d888210f52 0x2dd21f4c3cd0bf2 0xbf42158311074e)) (q (w 0x154412882114d6 0x1ea63e2882905a6 0x229c38f870d07c1 0xe9c2778695130a) (w 0x135424780490622 0x1d6c41181270f52 0x6841bf8779089a 0x20a440181bb0476))))))))) (q (q (q (q (q (q (q (q (w 0x15416980b307d2 0xbfc41287c50fde 0xf8c05884090d46 0x5b40984049879a) (w 0x8cc0cf86748263 0x48c53882e7045a 0xf9c34287490343 0x20ac22487d11092)) (q (w 0x22ac58440498092 0x2e5a17fc1250766 0x17b44e885d10402 0x2ea416983119736) (w 0x2c402485fb087a 0x14a43c987f286ff 0x194439085510ee6 0x1fe402a823b0352))) (q (q (w 0xa7c28084a10f7e 0x163413885ed0282 0x20cc16989d10b02 0xece2fd843d1752) (w 0x594241811d0a31 0x131c264838f070e 0x2b6c575438f8a7a 0x1541c7800f0026)) (q (w 0x2cc21e82790bf6 0xfa63828282871f 0x4ac226c3b90905 0x200c3af877d0882) (w 0x5b441f89830376 0x2cc1c7805507d2 0x162c2c48b9b087a 0xe3e2fd8ba90b02)))) (q (q (q (w 0x1d443b78441064d 0xe3c3e781bb1006 0x146c25084750166 0x17b409c814102b6) (w 0x10f441982d313a2 0x2c402483b30bf6 0xc4446940b186fe 0x30ea188c2d3087a)) (q (w 0x10f43c880f903fe 0x7fe18885fd05a6 0xb0c05880491132 0xc9e5c582ba8623) (w 0x4621bfc321092d 0x2cbc511807f0f4e 0x1cf415387850252 0x16340ad851b04e2))) (q (q (w 0x234c5cd89d10bda 0x11d43f381d705a6 0x2c43db8049087a 0x11045b4438f8622) (w 0x2cbc1f581191082 0xece3db825d0f4e 0x1fec15380b3161d 0x1f432388710766)) (q (w 0x15440681e50352 0x4a407980d501ae 0x5040ab815b0f0a 0xf3421e82d31582) (w 0x1f4411d83110f6e 0x1241c785fd10a2 0x21ea024c2c30162 0x17e45d8407d9032))))) (q (q (q (q (w 0xb0e50780488163 0x11241d688c511b1 0x13c42798825108a 0xf8c20485c500e6) (w 0xc4602482c30546 0xc4416182a3088d 0x8c432d42c38092 0xb4c1c24311846e)) (q (w 0x21240398048871f 0x8cc33a40498586 0xece1af83048587 0xc3a024c0010091) (w 0x10a20fec48f03fa 0x2a540f240e381c6 0x4c3b643e985a6 0x11d62c485e8888f))) (q (q (w 0x11fa2e2c3091689 0x4ec14b46a38772 0x6240f24705827a 0x41448b80968f23) (w 0x1ec08c410581b2 0x102c243479388b6 0x4641c4809c8f53 0x10c451447cd80f6)) (q (w 0x10c60c184ad0542 0x13743d880410e9d 0x200e10b81e48f63 0x1d3a44cc05911b5) (w 0x2fda46bc2f505e2 0x235c1448b2f0296 0x41246cc0bf0172 0x110a082c0630252)))) (q (q (q (w 0x171c60f48db80ae 0x2e7a48bc5810b12 0x6244db4a0f825a 0x48c3cb4a238276) (w 0xe62535c2c51453 0x2cc4854a758612 0x29fe08f8bc89217 0x4a54ac04b189d)) (q (w 0x2cc3b94ad5920e 0x16945b0897895b7 0x7c00d809695e7 0x2c3e0938b1895ff) (w 0x2c6611d823f0ea1 0x2c6658c8a490f9d 0xc7426883970089 0x9564d98254963b))) (q (q (w 0x7f246dc30911b5 0xa4a0fec50f09a6 0xcba59fc5850b26 0x5b416f486b90d6) (w 0x133c2c48bc685bf 0x143c5b3888f118e 0x2643a8488f89be 0x2d165248a9e9683)) (q (w 0xfa21a6c34d05e5 0x8b41754b619862 0x2dd612381e496db 0x6e60dc857516d1) (w 0x13aa5b4c23b0e71 0x50425484ab091e 0x15640d482f70a02 0x14e11e80531462)))))) (q (q (q (q (q (w 0x242a518c58909a1 0x16b4395886d1112 0x291e6048a469217 0x2dde1b1835f0945) (w 0xa6a5c5c50113f5 0x22245cc4b97817e 0x2f1608f8764973f 0x2e5a5e3c23b153d)) (q (w 0x7745b04b97831a 0xe0c2fa41e183c2 0x1b64343888905ce 0x4c35543838dca) (w 0x1dfa5b0c00f0012 0x1a840134bc98252 0x153a350c4651792 0x101c1cd88490c3e))) (q (q (w 0x13c421e84810906 0x424424461f89e6 0x13cc27b861f0bf6 0x187e061877e8213) (w 0x15441fe898d0e41 0x11f402a823b070e 0x17ec467843d0f96 0x47427984f1080e)) (q (w 0x4ac3bf48cf8212 0x1ccc38d8bdb0ec2 0x233c42484f30b4a 0x205c35088450212) (w 0x14dc39841098fea 0x426084884c89e7 0x2d82350c6cd1091 0x2d82398c4330872)))) (q (q (q (w 0x2fd42c587619412 0xf4c3b048cf87fe 0x15443547618b16 0x2b43b083fb0612) (w 0x1f2c1cd811d119e 0x17ec150847d0902 0x1b344248425080e 0x1684084884d0e62)) (q (w 0x1dfa084c8170fea 0x42640b810908b2 0x17640ab8b2f0efd 0x1eb4350842305a6) (w 0x2ccc3e5461f8c3e 0x205c412861f016e 0x10341fe461f909a 0x16cc27189b88d43))) (q (q (w 0x187c3f046cd8542 0x652084c7f50212 0x17fc429416782ce 0x116c3514195905a) (w 0x131c021818e8c3f 0x2f4c47e46a38992 0x1cc621985cf0902 0x1cc43b0c0490fb1)) (q (w 0x1cc621985cf11a6 0xa6c14a817b0551 0x4ac61347ad85b2 0xb6e11282da90d7) (w 0xa6a467c11f0e99 0x219c576498d8086 0x303402d81c29373 0x282617e8aec80b7))))) (q (q (q (q (w 0x120a576c8190be5 0x4ec3c84b3388b2 0x2c7a3c8c48f09a2 0x115c5d54b618092) (w 0x1cc622987309757 0x31a5e4c4590381 0x17da5e9c40108b2 0xa6a5f6c44b0a5a)) (q (w 0x17b2602c25d0f4e 0x6c0df4c098c0e 0x2d4a60bc153094e 0xeb42a78c410a0e) (w 0x13542634507888a 0x2a6a5a9c597091e 0x2aa54dc5810b16 0x306e1ea8265017a))) (q (q (w 0x22dc2d48b9515b1 0x9640148c5095b3 0xa613f828301a6 0x1cdc311863515b2) (w 0x224c5674ad98b52 0x161c2c983fa9127 0xbc417983fa972b 0x308e2ff8bb0983b)) (q (w 0x14a612c0490fd9 0x1c2428640538762 0xea4536450d8cb6 0x1c2626a84a68753) (w 0x62438e822518a5 0xa843e0471d83ae 0x226a536c27909ba 0x13745fb4c2b823e)))) (q (q (q (w 0x101c5f94bf78542 0x24e600d893897e7 0x1f64617c0b70f85 0x269c27787bc9863) (w 0x4ec09f84cc9887 0x2e340f781a2988f 0x219c39b86510286 0x143c1874c518e5a)) (q (w 0x2f661df8bd898ab 0x4fc09d800d03a1 0x7461ab8924801b 0x23ba1abc3f908a1) (w 0xefc23f43f9809a 0x2d541868328924b 0x316628d84a896ab 0x12e60b983130971))) (q (q (w 0x253262fc3870645 0x189a09fc13f0272 0x2abc62d494d8062 0x2f8e5f182ea955f) (w 0x3186091823b1376 0x1ba2632c42b1321 0x16944064c6991aa 0x31c6000880c98df)) (q (w 0x4e409e8afb0f1d 0x9fc45d8a70827b 0x31ce3028bac9177 0x2c2a63fc13d0f75) (w 0x11644c04c819112 0xbb24c0c0ad0af6 0x1c2641c23f023e 0x23b424b4bef97de))))))) (q (q (q (q (q (q (w 0x28d2476c5790856 0x101c1fd4c898186 0x13443744c8f8b32 0x149c2948c9182ca) (w 0x30c3738b990506 0xbc417a8405015a 0x2e62649cc7f05e6 0x1b9c37485290196)) (q (w 0x222464985a10b3a 0x16a439b872b0c46 0x1db422c8c8f101a 0x324e63f82f305e2) (w 0xd24649812318b9 0x324e63f833d0686 0xbc42028441112d 0x235a64bcc7f05e6))) (q (q (w 0x222463f8c6909ba 0x25ec4a680d298d3 0x1ab411d80551376 0x18d4328892918d2) (w 0x11bc37286d90dba 0x22bc2208c5d075a 0x9e43b680c3080a 0xcf41a182f10692)) (q (w 0x324c1f18c7f05e6 0x149c648494d8b32 0xbd445c86ef11aa 0x19f44448c7f05e2) (w 0x2bf42024c6985d6 0x1a043178c690882 0xbcc178823b05d6 0x1b9c2cc8c9318fe)))) (q (q (q (w 0x2a540694afd929a 0x18bc43d84f50506 0x1a042bb88711112 0x13d617588bb0cfa) (w 0xa6317866d0051 0x25e421581271181 0x8dc11880290dba 0x1c3c15186d309ea)) (q (w 0x2b406381bb002a 0x1104647840518ba 0xbc41a486ab0a8a 0x31fc179833d0686) (w 0x253437385991926 0x131a063cafd0d5a 0x235429386e909ba 0x31fc17882f50bee))) (q (q (w 0xa605680288cdb 0x1004203897318b9 0x1d2437085990052 0x8dc118866d0e8a) (w 0x2bf435680c718d2 0x1aac2cc894d0dce 0xcf41a182f10692 0xa66498c7f05e6)) (q (w 0x44462e40c798de 0x44622084590bee 0x114446482fb0a0d 0x196425986a706f6) (w 0x2c2c2bb8573082a 0x1ba429488d510f6 0x1db408884050b3a 0x8dc1188ad9015a))))) (q (q (q (q (w 0x2224370871b05d6 0x1a1c311886711e6 0x1cb439587350e66 0xd2435580c70e6e) (w 0xbcc19e834305e2 0x203464983e318fe 0x325c62e40c78052 0x1db4061840508b2)) (q (w 0xcf41a182f10692 0x20346498c7f05e6 0x31c37385a10052 0x131c11085408053) (w 0x1aac03940c7899a 0xcf41a18029163e 0x1b4a088cc7f0692 0xcf41a4802916c2))) (q (q (w 0x28ba110cc7f0686 0x114c5db450783ee 0x165421380128cdb 0x3012353c48f0632) (w 0x226a45dc7b7165e 0x122c5a7489b824a 0x23862c688e09183 0x229645388671149)) (q (w 0xe2a4a6c31909e5 0xe2e0eb81f70402 0x2524b9c23b18b5 0x128a04ac09f071a) (w 0x2fd21c6c4df0a22 0x8ec5574a2f88ba 0xebc455889a952b 0xe441ca83fc9137)))) (q (q (q (w 0x12c01680d2872b 0x2bf61c384049157 0x275a01fc03f15d5 0x1ce24ebc59d0632) (w 0x2ba239cc1f503de 0x1d025a7c04b015e 0x2840774bb7891e 0x2f861cf8be08143)) (q (w 0x11f2602c45317e9 0x1c22634c3b70bfe 0x72c32c4709891e 0x24ba648cb6d18df) (w 0x20a649c3bf0772 0x27d45374083844e 0x325e22c877093eb 0x24ba64cc2a50b7d))) (q (q (w 0x8c433a4c9b886e 0xb9c5858c9d846e 0x1bf4343874705d6 0x27d2650c7e10e02) (w 0x1c04311816d154e 0x1243f449f594de 0x1c6c556820694df 0x25dc4e486df0456)) (q (w 0x30fc0ba4aa7875a 0x261438b8a430662 0x1bb4379886711e6 0x5d40a287aa82eb) (w 0x1f744d381e70916 0x1e3c13c86cd10de 0x1dc429481970fd2 0x328425c861682eb)))))) (q (q (q (q (q (w 0x2fa42258b070faa 0x12e63f083ad0a52 0x1f6425c80c302e9 0x18fc215877114de) (w 0x112c3f08b070c8a 0x5d61d6852917d2 0x15d446482f907c1 0x229c444887b1616)) (q (w 0x8dc11886db0db2 0x112c54489c908e2 0x12e61d6852917d2 0x24ba0bac7e102ea) (w 0x1b362b789690776 0x24bc03583c11645 0xaea437c1270a76 0x21bc2a1845f00f6))) (q (q (w 0x25a612781270d9a 0x24bc59d89a71361 0x290e3c7842b087e 0x31b43ee850112b5) (w 0xb14057819b0bda 0x18d422582e701a6 0x1b9436d83830d0e 0x17e454487e108e2)) (q (w 0xe0e1d780510fd2 0x112c0578617160d 0xebc028892b0f2a 0xbdc32089a69257) (w 0x290c1c1892b0c83 0x25a43a98051075e 0x139425687e1128a 0x1f942fc8c4d0faa)))) (q (q (q (w 0x1f643f4812302ea 0x21bc366496994de 0x24ae495875290df 0x26dc320824510de) (w 0x2514272878f0856 0x31343ea85f90ee2 0x48c3f481750fca 0x2ab63f08a6f0fb2)) (q (w 0x1441d78a430705 0x1f542fc8771128a 0x1fa40ba87e5189a 0x2ab453787d90246) (w 0x21bc58985428707 0x93c09380630d9a 0x30438783830ea6 0x12b44a289690176))) (q (q (w 0x1f942fc877109ca 0x1f6409187e902ea 0xf042b8417594de 0x1b64293860e8707) (w 0x16242e38977130e 0x150e2f685e70856 0x1b8448b880508e1 0x21433e86851112)) (q (w 0xb1416a82cd05ce 0xb5626e83ad0a86 0x2e040308c9f0fb9 0xba42aa4543875a) (w 0x1e742a185271616 0x24a438d86e117da 0x1a0434186851112 0xb9c04282090cfa))))) (q (q (q (q (w 0xb14101884f059a 0x2a241d687e10f1e 0x48c26e82d50a02 0xb363f481750fbe) (w 0x10fc2f488c5122d 0x1404293853d125e 0x148c21f847485d3 0x148a2aacb81130e)) (q (w 0x252c2a089bf0676 0xba63f287e905d2 0xc1400f80990ea5 0x148c2158aa905fe) (w 0x174419d83970bd2 0x6b404280c71652 0x1b40bf81b3035e 0x16642aa82e90982))) (q (q (w 0x263c3b88945075a 0x1f6409184dd05aa 0x1fa40ba87df14de 0x2a9a036c7e5059a) (w 0x1e3c29382531256 0x7640eb87e50fc2 0x2b459286f4835b 0x163c2448405092e)) (q (w 0x5940d981ad130e 0x80416685010b32 0x14743ee89a7040a 0x1484497831908be) (w 0x25143f282d500da 0x1f54091898f0ee2 0x1f7c3f484dd14a2 0x6b653787d902ea)))) (q (q (q (w 0x154c02380ad0f29 0xc640d681bf03b3 0x7ec4d3892f08be 0x1b4100851d0a42) (w 0x1f941d6894505aa 0x13743f481230ee2 0x29bc3ec81750fbe 0x1c744a58c5280db)) (q (w 0x30c3b841ad87e6 0x1d3c2c88c0103f7 0x70a0d6c183035a 0x2fa4115844103b2) (w 0x1844d38527155e 0x1f7c09184dd137e 0xeb453787d902ea 0x1e745f6893283b3))) (q (q (w 0x12c370874b0403 0xa0c28c86710c46 0x1e7451b42059512 0x30a464e425388de) (w 0x1a1c3118a7105ce 0x1b9455a8252859b 0xeb43f08205059a 0x89c053811a840b)) (q (w 0x245c4a584bf044a 0x1f6434e874b0a86 0x1f7c3f284dd14de 0x8c462740a782ea) (w 0x18d416aca711156 0xfcc1f780a70d0e 0x8140b281d907e2 0x16ec0d687d50ee2)))))))) (q (q (q (q (q (q (w 0x1f7c09184dd032e 0x1f9453787d902ea 0xb54166406d80da 0x65c3f086870c6a) (w 0x29b43ea87e50246 0x29e0ba87df00da 0x2c8406080bb1839 0x15dc33a8aca835b)) (q (w 0x150a0eccb0b0be6 0x8c40ec81650a4e 0x81455a84f5046e 0x1a74372874b04a6) (w 0x1b453687d5014e 0x48c26e81970fc2 0x1f941d681750fbe 0x2c541c1892e80db))) (q (q (w 0x19045a688de814f 0x1441d784710856 0x766372869d0f1e 0x30a2053c24f014d) (w 0x19d40578205989e 0xb9c0698235045e 0x1a1c311863514e2 0x29c3a9805103b2)) (q (w 0x65c3f487e1128a 0x31343ea87710fbe 0x1374091806d0bf2 0x16643f481750fbe) (w 0x25ca036ca6f0fb2 0x2472053c7e50fae 0x1f844d3899107f2 0x2e043ee85030fba)))) (q (q (q (w 0x149c29688a71252 0x27244e586db0dba 0xeb403687bd08e2 0x1f9411d81230fca) (w 0x13ba0bac06d0f7a 0x24a43de83ad07be 0xeb45f281d98e32 0xc5a117c06d0f7a)) (q (w 0xeb44e6891d009a 0x10bc4d386630d16 0x2f8c3ee87e1085a 0x149c2968b810246) (w 0x12b45378175045e 0x1b43de87e50476 0x125c4ef81a6809b 0x1404244822b02ca))) (q (q (w 0x159c4c3856f00c2 0x10fc64d417589b2 0x1e3c29b8539136e 0xe6c2018a22845f) (w 0x13642fc817500c2 0x1a1c31485e682eb 0x26944ed869d0a02 0x1f744d381750612)) (q (w 0x1ef402a85991932 0x12242c4812300da 0x13642fc822f130e 0x1fa453787d9009a) (w 0x1342fc822f1702 0x1bec4a7404d8fd2 0x7644bc41758c46 0x2234053871f0dc2))))) (q (q (q (q (w 0x1fa403687bd0a1e 0x2722117c491009a 0x8ec29480a703b2 0x1ef43ef8545075a) (w 0x2fc449740a78246 0x10fc3a98437048e 0xb14427842b1136 0x1f940cd84cf09be)) (q (w 0x1ef43c78123014e 0x8bc02687e900da 0x29e05387e483b3 0x1343f481d90bf2) (w 0x13405341d980da 0xbec56340a780da 0x15945468a091182 0x229c43388f30dbe))) (q (q (w 0x1a5434986990ca2 0x2a32117c48b0d3a 0xc4c4998a8f1152 0x310c4d2839d074a) (w 0x269c02a8123045e 0x1ef402687df0fc2 0x15140ec87dd00da 0x2ebc25b404d814e)) (q (w 0xef4497406d8916 0x17ec5e440a7876e 0x1f6c3f48771080e 0x1363f48761009a) (w 0x2e320dac3930369 0x76628289fb03d2 0x129425383691271 0xd7c241422f82a6)))) (q (q (q (w 0x9640b342358876 0x2bc0b58624848f 0x1d12129c57d0c36 0x5d62f9874b02ea) (w 0x24ba166c3ad0a9d 0x10c5f742d58782 0x13542478b530992 0x109c2ea42e98b2e)) (q (w 0x3ba17dc2c10b2a 0x16744a642ff81ae 0xe0e288884686bf 0xe4e06185a10809) (w 0x30ca041c3970105 0xe5e215839b0246 0xe5e1cb843d0fb5 0x1fa21d7c0010fb1))) (q (q (w 0x1343f34397872e 0x222427f4397872e 0x1dc21fcc52911e6 0x11bc220842901b2) (w 0x17ac2ad85e88807 0x12fe05d870e8853 0x7ee22081fb07f9 0x2e12260c87d0be5)) (q (w 0x219c3d58a09082e 0x133e0cf8654882f 0xd7a142c2f90509 0xdf42fb435f89a6) (w 0x2b1c225839d0652 0xdf419444f58a8a 0x13fe225839d0be2 0x11a6017846915d1)))))) (q (q (q (q (q (w 0x24cc025832d0662 0x13d424b857309fe 0x1cac44488670fc2 0x229c5468735130a) (w 0x1f9c3ee85a50e5a 0x148621789a7009a 0x14d419884670be1 0x198c499870b0096)) (q (w 0x282424b857309fe 0x1cac44488670fc2 0x229c5468735130a 0x1f9c3ee85a50e5a) (w 0x148e21789a7009a 0x11aa2a1c1271911 0x127a235c44b073a 0x219c091873918ae))) (q (q (w 0x2a922aac5a50e5a 0x135c633456780b2 0x23bc1f04571891e 0xea458588c88be3) (w 0x14a424581d9096a 0x12d618f8ba683b3 0x168413280bd052d 0x18964dc87168c1f)) (q (w 0x12fa314c4e10ad5 0x1a458944bf8182 0x1b360f582ea8cab 0x48c56c870b9452) (w 0x1c762d687370d0e 0xeb45f681d91881 0x1f7c3f087e50fae 0x8942a041d991ea)))) (q (q (q (w 0x14a431285508e73 0x123c26b8a528c4b 0x7c1b58304900b 0xac40fc8802803f) (w 0x200e0a789c083f3 0x184268848f09d9 0x152c18481a702ca 0x1540cb84ef065a)) (q (w 0x69c2938c7490df 0x247a43ec23b17ca 0xa2c30c489b87ae 0xa6a454c25d04e2) (w 0x62435488c1844a 0x7243a048df8b3e 0x7261ea800b091e 0x974158828704e1))) (q (q (w 0x29141368c10850f 0x162c002848f04c6 0x1322052c0a507aa 0x167c05282870392) (w 0x2f403840a5891e 0x132414d83910393 0x165415e800b0e82 0x167c247825d014a)) (q (w 0x165416082b71152 0x974247859f014a 0x12941018274814b 0x6240f2820382ae) (w 0x294008825d091e 0x7940e488de84c7 0x1d0426483910406 0x2c00880a504c6))))) (q (q (q (w 0x29612e848f0b3e 0x9d40f283d91495 0x12940388513068a 0x128a0e4c00302b6) (w 0x143c496842917ce 0xc7446f854105a6 0x6343a084c90082 0x123c1f6825d0b3e)) (q (w 0x98c02486e284c7 0x56c57d4263814a 0x98e12e8263050f 0x11244268c2d0b51) (w 0x98c42a881f105a 0xb2c0f2442998fe 0xc0410182750a4a 0x56c0e484a7094a))) (q (q (w 0x1aa409d818d05e2 0x123c2cf84c9098e 0x80a09dc0a504ba 0x11f20e4c25d091e) (w 0xc14251855b0aba 0xf6420f841b067e 0x102c21482bd0b2a 0x1044a5829f0536)) (q (w 0x167c0c6874113c6 0x4ec052825d091e 0x156c15f8c708407 0x1b8c17780c70946) (w 0x167c10182f10686 0x79409d80a5091e 0x2038392 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991319),(4,119860593524869),(6,1108013067185864867),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(15,1613965),(19,76473450434700800018735264),(20,968354193227153521),(31,609136625549358428175966994583),(36,2072663),(38,2039988),(41,61151141169391593414703981282243977233),(45,70124486732194071538958470),(47,11275468937),(48,1071984270166769830),(51,62871706577752443080212613),(54,3800484181234002763814),(55,8855477612800871088297),(56,117661570228358),(57,11342266455),(62,14094924823110485860390),(64,557139212270719285252192338054),(65,131402243891334),(66,1040433780048076967),(68,138555176722601),(74,7637744768020833730696),(80,846764701010518156),(82,8560329707621518319763),(83,1085491219885858996),(88,1139547611097522392),(90,9445872513349313814709),(91,1026920227353051177),(99,74357793388417197140459718),(113,75566055071195379099197599),(122,107605171330685332583972904),(123,1004423675800445068),(125,53198639737299335484866695),(126,1153060606586691772),(127,62870636590030026458628232),(129,1004423673854222476),(130,68007944116079295816859781),(132,7181353014),(136,761188610368110705),(138,495449840583925815),(144,436900845464985608),(151,549700692219197857197966221462),(152,508963389050380329),(153,8560320698773935521924),(154,9076883578782177681577),(155,9076798001593970114583),(157,71939646596778059493728437),(158,2072739),(159,127558718431395),(162,160531650773029),(163,160535408902181),(170,101167217918125),(172,11275468809),(174,71335183677961894102401192),(175,25636487251),(176,1026915284316102788),(177,1026919682631049348),(179,3910970982644335321127),(186,549499634591391782),(187,10847144907794660253702),(188,1153058409173917865),(199,819750800968704134),(200,262474118076930293647676858374),(201,1035923583082487942),(202,1157563659410341984),(204,15237452002731642806327),(205,1139547611097505980),(206,93702081444539958680616982),(207,25636356155),(208,14094753682475482595369),(213,1657386792527700016),(214,609136322985817104540134269060),(218,15436669071),(219,9187491977934352736390),(220,62129319952471),(221,7583481873),(224,9445872500154973225119),(228,8560329707621518319789),(229,1824016129711661132),(230,15237560097920202022971),(232,180326148710470),(233,10921787597705579905032),(234,1769972931565568044),(236,63478101611936548127623860798618173495),(237,3910970982644469563415),(239,13135396887104307363880),(240,9445872508950931792053),(241,21476286561),(242,102266259734690),(252,105016045478050),(253,7969961822626344501343),(254,76473450461726243993059496),(255,9335079445719279796384),(256,945892579655598212941518995462),(257,4706091025564236587702082923151492),(258,767553654216104463091649282054),(263,1396146124410445839),(265,15680227885003563122702),(268,594274089346039146732810502280),(272,80273342496881),(279,623994323909329235072704127109),(282,9445746397714998403232),(291,3910957469646429954087),(296,4624934149143260406514033687306398),(297,373829008393240583),(298,1080968925808935056),(301,202317723697199),(305,626467786099367271619597082786),(308,8707709976289488437393),(322,186923486953549),(323,1139536611954278533),(326,1771072099553707737096),(327,105014636109975),(328,855785096552431766),(332,9187586561774072807608),(343,74357498236005667501957255),(345,990895282853126277),(346,8117549265122504097932),(349,67102098387169056237207694),(351,1153058409375260853),(352,1108009767241474203),(353,3910984495092820459561),(358,1657386792662171745),(362,8892312543159561650321),(365,131404458836150),(366,12819284126),(367,56630687752233),(368,9335178533710866424028),(369,25637642334),(372,5192913424614001442187910292619424),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(381,9298267022916855414939),(383,846779545021571212),(385,15302492357),(386,13691822212),(387,15302434948),(391,1085497268072390820),(392,1842034377115516977),(394,8892407117650882560162),(400,34156176249234388490338350),(401,126457663250566),(403,67102098400679855119319182),(410,8707854109071898083473),(411,207264250519590),(412,1837526928123871308),(414,923326993851793540),(416,1333122118241820708),(417,932334193106534532),(419,1657386790648668208),(420,986377388634980484),(421,170428262178854),(422,65894242622850078675615876),(424,210014304976943),(427,32040076422541273759072332),(428,7220817623877866079342033702862884),(430,126034501605920164077404172),(431,1085494519158989007),(432,3186694),(447,7220817623877866079342034374049838),(449,1085494519158907076),(450,846777897163538601),(453,9445818460808271995045),(454,9187564042126802657476),(455,1139511872942620841),(457,8191322758108935544991),(458,1076479072627450006),(459,14832771252),(464,15053052129185513554001),(468,13577312605488041173069),(471,14362771577),(473,14027366532),(483,1657386791655301168),(488,1319612968828518444),(492,119861130453138),(493,1720442134777831503),(498,549700692145365843807275499662),(499,1932102520768544855),(500,77380587498728999716487330),(501,8523220018653901873302),(502,9335097462319832539309),(506,1657386792527724561),(508,227056735281222),(510,999917878962077846),(513,7140027217004031377930655711756320),(521,732949363068065805943653335046),(523,1032475846487440555511403659342),(529,1121500773102297238),(530,1139547610023649464),(532,614088385706513474370244370613),(536,9187518997881305768086),(545,59847953106111429574983815),(547,8043708269821393158276),(550,77379554490089513927573649),(551,34156213174254881670037540),(560,180326685524009),(564,36573585130572132519051271),(565,193520556802127),(570,1153060608063275196),(582,213861857525859),(586,116011094679716),(590,1603340847750594596),(602,8523368657784918950023),(604,4169441598850219081760),(607,968372886602702980),(608,1720545489340260374),(609,9335137996365679403184),(613,229254953050189),(615,14093776394758803521580),(631,180325276221481),(633,74357830281905344760897734),(634,7748692630102511770296307254067244),(636,180326282944580),(637,1639370194458222636),(638,222104301928485),(639,14094789720068594458692),(643,1031448572636569773),(644,1639371844329701452),(645,110025384171170425272369220),(646,32947139744644019507281964),(652,247718872373968904),(655,8449626711987856973988),(656,8892357563205601173548),(657,68915413050362936800550958),(658,1135039063399170220),(661,626473226191728011716364353695),(666,13503521126143398363182),(671,131957436235950),(672,131957436039342),(673,67103315912816914985115793),(676,1121523865061089449),(681,70126220933327874010955926),(682,544991086759149613),(690,1333121018059104264),(691,7674638261117061832837),(692,77380033916260054220013668),(696,1040457422433755271),(703,1945622115810689074),(727,66524144877606),(728,277330608876325199904686833680),(729,6789226074075533926550),(730,9335174021314206433439),(731,1153060607928737956),(736,62129789739056),(738,180333263233032),(746,138555311210682),(747,9335097462319832473764),(748,1121499673590669476),(751,680073782853107720),(752,77682819084263437972709545),(753,1153060609606852813),(754,75264081699513687138377782),(759,13577312605488510509093),(760,102762605791361158047367174),(772,238047019188260),(773,175929444081696),(774,3219462),(775,968375087236694163),(776,176473763921928),(777,1751958533056086060),(778,3317766),(779,3350534),(780,945855437886111891),(781,1261038134985228295),(782,1139547611097309365),(783,68010194893606652984156305),(784,8301953676907440758934),(785,3547447),(786,4169450606049742061616),(787,47282624061446),(788,72846562344935913623519401),(791,3449113),(793,3514649),(794,3547417),(796,1139536064882180192),(797,1035923583082487951),(798,76171182117838041390874756),(799,3350821),(800,77380587593326032770637893),(801,1117016417478754424),(802,3350823),(805,9076816013242425368754),(806,153934379614230),(808,3547433),(809,1139543211976859812),(810,72845418376556576442146961),(811,25636487267),(812,1819512527466643500),(813,1842030525603495980),(814,1751958535203831884),(815,33851730937318615227170825),(817,1769972933713313868),(818,3911142140323983638604),(819,1824016129241759820),(820,2548009),(822,74357239927539943622721671),(825,7674638263316085088398),(826,477415099498610732),(827,115461750888668854173417566),(829,67103315980377507874783391),(835,3547457),(836,12080775177),(838,3252551),(839,3285319),(843,626473226191728011716297244831),(844,3481929),(845,66525822763016),(847,224307217989731),(848,9150593988936689303702),(849,609138438975003871658447847592),(850,1878068121400131634),(851,40878446674046132131719805835955888275),(852,8781695141208258961583),(853,80273342496875),(854,756685010740740136),(855,3252233),(858,26391030710289),(860,3514709),(862,463926292795129878),(864,1139534415615606964),(865,4990064567963310287404147288637574),(866,2924825),(867,1121523315305283753),(868,1026900988382969956),(869,1585320400517701664),(870,175925954453536),(873,138548264091780),(874,1080944183911415920),(880,3514721),(881,963850593599782998),(883,819735405523927094),(884,1035908187637710950),(885,1008886589873487968),(887,227055459819558),(888,3481957),(891,477431043759636489),(893,3449191),(894,3481959),(898,1107986675685154966),(900,1121523316177797284),(901,1441218407721967648),(902,13577312597791057092656),(903,98965845491844),(905,1157564204535644256),(909,3481969),(910,544993835538112534),(913,12282257528),(914,557135889458790364289495687303),(915,636377351706831180215142916232),(916,1031448572636463213),(919,3449209),(920,9445872500154771898583),(924,131957436039359),(925,8412544059460740776073),(926,1117012568181407864),(927,3137893),(928,8560329705973257527462),(935,8560329705973257527465),(939,101167217885353),(944,16980295860),(945,175929444237353),(949,911230263721344437425042890769),(950,86871217586308),(954,7932928714643804045462),(960,1139547611097505976),(964,8523364128893101547655),(966,138554573168781),(968,609138438938101360918879723692),(969,68009715161141307633746065),(970,360325355732647944),(971,8120664096),(972,76473118411324069772697733),(974,1585329197751574560),(976,62870599741582824055120008),(978,1116993323036344440),(979,9150409306713055330424),(980,77380403053827703919214752),(981,195719848542244),(982,614092615175773992823112851606),(983,1107986675685302422),(984,75264155684703895750516887),(985,1080987069898653895),(986,4990064567963310287404147288637573),(988,13691822245),(992,75264192533139553281425462),(998,512564606734553706001419346056),(1003,131956831846511),(1009,117661570228375),(1013,66528037044241),(1019,66528037576798),(1023,828761849185247365),(1024,522466313918402277334697787524),(1025,1121496924677283973),(1026,1139537714687090857),(1027,4361173682034490242070852326752391),(1028,11437828101946676273185),(1029,6493974569610130817105),(1030,1116972980930379896),(1031,1139547059999326328),(1036,1612356293946564646),(1043,945856537733283987),(1049,1139543212245655733),(1054,8121098257),(1059,1085497268072390852),(1061,882804490528145508),(1063,139100905914530),(1067,1540287703718486098),(1068,101167217877125),(1069,9076653869361651949718),(1070,846777897163497605),(1071,188022797295638),(1072,186925231865924),(1073,25636356179),(1074,103915996954786),(1075,3416421),(1076,34156213174253781957345348),(1077,633900261816965561004399517841),(1078,3383639),(1079,446499651866762026700518465496358962364457),(1080,3383607),(1081,2547993),(1082,112713163833498),(1083,72845455256526777146785932),(1084,1071984270166614182),(1085,210014909112423),(1086,61150492008485134181330549415197614088),(1087,227055459819542),(1088,53332152868886),(1089,8560320698774472663204),(1090,227055460081719),(1091,186923352809540),(1092,3383679),(1093,846764701547389068),(1094,130304208404580),(1095,77380587629366377950445736),(1096,1612349146651205702),(1097,1396182408629723183),(1098,2629753),(1099,544997683829129248),(1100,76472675419213485837525125),(1101,9076816018189959184531),(1102,594278926303732231058777817224),(1103,3137889),(1104,1139548160853287093),(1105,4058747622509366665298),(1106,1878056576125272100),(1107,3416405),(1109,153934245396487),(1110,76171182117838041390874820),(1111,9187491976835109216406),(1112,1603336999258267693),(1113,477434893191184390),(1114,8301971678658546483336),(1115,8120565792),(1116,60479448154144),(1117,5030646703519977415668542332764280),(1118,247725470517608480),(1119,135802304004277),(1120,74357756274223527499186326),(1121,13209264929289064030255),(1122,1724940787072729168),(1123,9445872508951536042172),(1124,32039854985043497118449708),(1125,105015844151461),(1126,7932928714643804070023),(1127,10604380193),(1128,103366442524819),(1129,1153060609606779061),(1130,210014305050718),(1131,574474000446768720772995268740),(1132,4706091014078297540169694620868744),(1133,51083240913905368058355783),(1134,1153060609002676412),(1135,70126220964835477874401430),(1136,1157564209300963509),(1137,8781695141206178586793),(1138,139100570443957),(1139,74357793388417197140197542),(1140,9445854497302006636713),(1141,76473118411300978417803400),(1142,881490688558545325553915420740),(1143,477427195468939270),(1144,42540427923886377474907663916414238882),(1145,3383655),(1146,25636380763),(1147,77380587593335931865440464),(1148,123706333732904),(1149,4888607949871806898032869779841159),(1150,1139534415481462938),(1151,13134568224771730079753),(1152,24764170350),(1153,1153060609606820021),(1154,131407076188334),(1155,1126021967399051411),(1156,12349530270),(1157,66526963753015),(1158,569517405619501529370367164550),(1159,53329535508518),(1160,9335115471767049961634),(1161,138555311251631),(1162,25637642463),(1164,216195324652552200),(1165,75264192600716641195188359),(1166,1477242806694608904),(1168,139100570427539),(1169,1112516666678870180),(1170,68010268698602297154076817),(1171,109409527963689),(1172,3449161),(1175,119860593524916),(1176,549490835277103142),(1177,477431043759636486),(1178,187471430713385),(1179,229254953140306),(1181,1139542110049312935),(1182,3449129),(1183,247724370334842902),(1184,101167352160420),(1185,414376251064090632),(1186,139102919516319),(1187,9335097462319832735908),(1188,609126650177158998776142250116),(1189,131957435981998),(1192,981897982156128310),(1193,779215654939140231),(1194,67708037108559861022572640),(1195,1121528813467394217),(1196,12545182136589078683686),(1197,1878060425020145732),(1198,14462706768234515324934),(1199,136901815623861),(1200,1139547611097522360),(1201,3514711),(1202,9076843046387410083975),(1203,21476155452),(1205,138553096519884),(1206,9335160511064878760114),(1207,1040454673789214919),(1208,24763662384),(1210,23689920544),(1211,1585329197751697440),(1212,193521630584924),(1213,162730942472230),(1214,1333127614860410888),(1215,1603349094557589572),(1216,7261659776414903508167460131225623),(1217,1035947774888738918),(1218,3514697),(1219,9187550532977523703905),(1220,33853944776316332888670252),(1221,180325276237865),(1222,74356280566225577106915463),(1224,186923755470930),(1225,3252230),(1226,15034163287),(1227,1697913689065578537),(1228,1121528813870391480),(1229,180326685523976),(1230,123709890871443),(1231,14564376673),(1232,9076816018191838306482),(1233,846777897297813668),(1234,180324605132841),(1235,15302295621),(1236,8892402627796626964589),(1237,1080968925809016990),(1238,125356539945014),(1239,619045283798388354345298444434),(1240,3579082725450399875080),(1241,12819210398),(1242,1085493419445690537),(1243,9445872508950931685538),(1245,1477242806694625321),(1246,1031425482020004013),(1247,1121523316177813670),(1248,136901480063140),(1249,1603372183831986244),(1250,1783483732595425356),(1251,1085493417432424617),(1252,34156213124709237045723168),(1254,180326685605958),(1255,5071174386037333283627667668852886),(1256,9445872497403912167588),(1257,981897982156013608),(1258,117658348609669),(1259,8523409190731657134287),(1260,9076811514592278274246),(1262,972895730301067411),(1264,15100969121),(1265,9076694401758298259591),(1266,66525822763076),(1267,569516195697485668369336287366),(1268,4095641104608263618604),(1269,1135007722082852996),(1270,8523224525002509770911),(1271,508966136084504593),(1272,34156213174254881468710950),(1273,881516073602662532766835114052),(1274,495452590638030889),(1275,3911142141423696592972),(1276,1612350795918647366),(1277,1657386792527913008),(1278,1022572023941617020918951239719),(1279,9187586560124268249257),(1280,77379554463065167451390111),(1281,77380144799408473029337248),(1282,9445746394416664912032),(1283,9445746396066469306528),(1284,195720318345317),(1285,1121523316177961144),(1286,71937838568131166416920721),(1287,9335137992517187502225),(1288,9445872497403912192181),(1289,841876607301413202392781570116),(1290,9224493560170953719986),(1291,882795696649994373),(1292,75264524430412744175698053),(1293,1139548161390158012),(1294,9224227824150620029087),(1295,594281042772498319145079922838),(1296,846777897163235461),(1298,9445854489604888641720),(1299,1022420481855627428),(1300,8120967228),(1301,124806919266468),(1302,8892371100950437871782),(1303,9076784491345179041942),(1304,9261373541367915528358),(1305,8523224525002509566087),(1306,549700692145365843807275499665),(1307,1783483733065326668),(1308,1031425481885761669),(1309,9076874545743393079471),(1310,9076626847213997645974),(1311,13577312605485356417069),(1312,37178380014216029816602668),(1314,8523251547150365401238),(1315,66528037625950),(1316,131951059410985),(1318,72846082459336082153635976),(1319,990895283188793477),(1322,1139540462862303355),(1323,136349106503689),(1324,126037453499358650271760452),(1325,9445854497301805334697),(1326,1130533264211607716),(1327,16913301573),(1328,3911173646276834435111),(1329,175929444540457),(1330,544961945942654984),(1331,1333157302144147492),(1332,1139540462862303411),(1333,12684566625),(1335,1474647),(1336,21475631152),(1337,1441214007192395808),(1338,8781650092566124806215),(1339,9076798001593969074199),(1340,118209647992979),(1341,170427993702433),(1342,4021840617514677665836),(1343,18790662161),(1344,68915708509054978114191514),(1345,72845455265533976401526924),(1346,123323420585954960200040480),(1347,549492487162134560),(1348,6510305312),(1349,743160462191173640),(1350,186923487027268),(1351,193520556793888),(1352,210014908588079),(1353,103366241173541),(1354,508967237542289440),(1355,9335183032362221281449),(1356,1026918033095172228),(1357,1720513060862091414),(1358,1080983771162443888),(1359,162730942472228),(1360,162738794266665),(1361,5030646713494869977243921834754168),(1365,180326685605929),(1367,508967237542346784),(1368,8892371076208741654664),(1369,123708816703633),(1370,26642669591),(1371,3137817),(1372,1603338098971279396),(1373,8120967216),(1374,74357830281905344559308966),(1375,3129451),(1376,1116996073828974756),(1377,10920657159013529616391),(1378,3088713),(1379,4132561614353581309996),(1380,1026940575633997924),(1382,4132561616003654074417),(1383,1720545485649223727),(1384,1639371844329504817),(1385,626473226597592430476898074769),(1386,9224371956932157210771),(1387,175929444007953),(1388,4464589477637735579670),(1389,100066162040855),(1390,31133566403654604560826376),(1391,1612345298024325127),(1392,13209309965288424726560),(1393,544994935318528068),(1394,1040457421158785193),(1395,1612345298024915023),(1396,66522601144328),(1397,609136625549358428175966994566),(1398,1720571877619720230),(1399,1603336998922854436),(1400,1612345298225651719),(1401,66528037576796),(1402,14094897806459651350560),(1403,108312969494662),(1404,180326417072145),(1406,74357129229057803918368918),(1407,7674732831760427630725),(1408,74356870862035935812698271),(1409,972895727079120967),(1410,53199193144132843315757192),(1411,1837526928593756238),(1412,175929444540433),(1413,25636487227),(1414,544996034964373574),(1415,9335043388883439181969),(1416,1085469776657326242),(1417,72845418376549429549342860),(1418,8892371093253319286929),(1419,262474119257702077044296835078),(1420,131952670801969),(1421,1819512527466668073),(1422,609136323133350497794323972231),(1423,981902380337037398),(1424,69823657410009289765077124),(1425,72845455265533977341075596),(1427,1117010917370028152),(1429,15053002578593220976646),(1430,186923151482948),(1431,860288145685758111),(1432,186931137445956),(1433,77379554481079565960872095),(1434,999917878961037335),(1435,9150598490336890331256),(1436,7674638256168252850309),(1438,9445872508951535780027),(1439,950363987329343654),(1440,515036255277526834930159779856),(1441,12987985061900917964832),(1442,1333197440761012260),(1443,99517749035069),(1444,4665486585927598045062429685121126),(1445,99143944944950097314693188),(1447,66524144730119),(1448,4888635188480499354405059534512278),(1449,1121527164602982598),(1450,13209345994085242626116),(1451,180333262274628),(1452,76473450434699699634307231),(1453,77379997225459182223335584),(1454,138555311210687),(1455,119861130453143),(1456,1139530566855147724),(1457,193520556818449),(1458,6510272567),(1459,9445872513900143747292),(1460,544997681345667104),(1461,9335178533710396661980),(1462,175925014896672),(1463,1603411766250586180),(1464,8412544059460740776068),(1465,8892375604550803300525),(1466,8892168410377017901201),(1467,1044961022799651021),(1468,9335174032860353700024),(1469,1121526065091354820),(1470,52896666541324006669254792),(1471,609136019573626447386241253544),(1472,1121527164602982497),(1473,1153058409308528824),(1474,4132561614353581309989),(1475,180327490813969),(1476,1035925232349929606),(1477,1657454962584379440),(1479,1333122117302255623),(1480,1153058409375260841),(1481,1540278906820018231),(1482,999917878962077875),(1483,74357461157846294518292615),(1484,1720441585491435542),(1485,140754468692149),(1486,8302034753247350751377),(1487,1860053173939920918),(1488,66525151657992),(1489,135802035544228),(1490,3579082718850914066440),(1492,1139548161390158005),(1493,77379554463065167384281233),(1494,1153058409375654104),(1496,1153058409979633880),(1497,1153058409308528856),(1498,1477234008789229576),(1499,8560329707622524969126),(1500,8191327264457945768071),(1501,9335137996365948010660),(1502,74357461301979076927676551),(1503,1121528813937500375),(1504,8560320698774405283972),(1505,3210102802482377187336),(1506,131951059927073),(1507,162735304548388),(1509,197366028582950),(1510,74357129229057803783684231),(1511,1153060607593439420),(1512,1130525566757953671),(1513,40878324964733532166222064296324644998),(1514,9335174032860353331369),(1515,3911142140323983663182),(1516,8302034751047588896913),(1517,202317723713553),(1518,1135039063399170237),(1519,9224385468831423414426),(1520,4169441595001659932753),(1522,1657386792661942313),(1524,495449291633590304),(1525,8892253978219376681096),(1526,210014305001551),(1529,9187564039927041032361),(1530,9076798003793396162710),(1531,9187518980837935972488),(1532,9335137994716412084412),(1533,7932955736241568268438),(1534,9335174032860353724600),(1535,126457663250599),(1536,8523224525002509721750),(1537,21476286524),(1538,9076811514592278274198),(1539,103366375415977),(1540,76473708756679523212951740),(1541,8264965591174996852832),(1542,8560118009301034123397),(1543,131957436039345),(1545,1153058408301519029),(1546,8523251547150365376678),(1547,70126147164344535259332741),(1548,14832672933),(1549,118209782169747),(1551,115461492616243473594761338),(1552,1040457421293019305),(1553,1121528813870391512),(1554,139102583701558),(1555,77380403053828803833544864),(1556,1396149423549374502),(1557,175925887311889),(1559,8412679167448890220630),(1560,1026938374059728982),(1561,544988887400448032),(1562,1540287703248683030),(1563,160535408943141),(1564,131951059804241),(1565,1139548160517742780),(1566,9445818456959444689056),(1567,1657386790648406055),(1568,911158025127178101262171881548),(1569,1477306034184061008),(1570,68010268423848631332905102),(1571,1108013067185733795),(1572,1585320401457225760),(1573,1697916439925325892),(1574,1139547611097129129),(1575,459392453443903494),(1576,13909308957866978517030),(1577,71939646596753318401589398),(1578,1139543212379906212),(1580,9335083949870273822884),(1581,1657386792662081584),(1582,1008926177124515936),(1583,126457864577158),(1584,62128917102633),(1585,549710667369995814319500083332),(1586,186931808608338),(1587,8560329705974398263431),(1588,75264524615086170844102863),(1589,13503521126143398363185),(1590,477431043759579142),(1591,32040113316021722717470764),(1593,76171514195261814784917720),(1595,1071983720276615337),(1596,117661570228361),(1597,180333263233104),(1598,9076870068535266394247),(1599,163),(1600,27716862011),(1601,175929444237329),(1602,1657386792192319536),(1603,1265570875697807428),(1605,10920936392637465042952),(1606,463926293131092009),(1607,9187491980683735875782),(1608,6490633545776819385615621797781536),(1609,1013429776953016465),(1610,238054401302578),(1611,123710025162932)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689107 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2420f841b08f9 0x14dc2ad855d0b2a 0x10a42058525056e 0x129414f830104ea) (w 0x80c0ad8a39094e 0x974247859f03ca 0x80e0e482630276 0x14f446f87e30e81)) (q (w 0x97424782030312 0x1cda09dcc7f0276 0x2034101c5a70c12 0x88436a42638d5a) (w 0x107e02a8ba08837 0xabe2cf831f055d 0x2416585370a49 0x2bdc1808275094a))) (q (q (w 0x98a214c48f05de 0xa436a855b057e 0x129c251814102b6 0x7240f289a10852) (w 0x131c62381650312 0x9742cf84cd1842 0x123c09d82af014a 0x2af42ee852484c7)) (q (w 0xf4c0f285950312 0xc0413a80091342 0xbc40ad84a7094a 0x29412e859f0392) (w 0x98c18c848f055e 0x4fc5e040a58276 0x123c05280070272 0xf543538c1a814b)))) (q (q (q (w 0x31fc18f82f10277 0x17520e4c59f04ba 0x98e19f82bd0a36 0x50421c83351689) (w 0x98c54d84a9081a 0x194405e85cf0026 0x16ac39588890e6e 0xcfc0e4433590a2)) (q (w 0xcbc1cd83350baa 0x107c39a82f7130a 0x165415e80550b56 0xbc405e83d517f6) (w 0x31fc12e848f0b3e 0xc6418f84bd0612 0x135442884d70f9e 0x214a0e4c0a509a6))) (q (q (w 0x25b219ac0a509a6 0xc0462c442987a6 0xcd4214855d8012 0x123c2cf81c902b6) (w 0x15720e4c31904ba 0x221c4e2455d82b6 0xca41cf86af0bea 0x222439688a7065a)) (q (w 0x16b439a89850e56 0x1e14162888a8bbb 0x1a1c17582e5023a 0x8ec02a832d0d3a) (w 0xbdc00f85dd0fa2 0x18261df88b48bbb 0xcbc1d88bc70ea1 0x19444c2860902b2))))) (q (q (q (q (w 0x1e142d687370e6a 0x794111843f1812 0x55c13688cb165e 0xaf42ee84a90282) (w 0xd3c28d805d0b8e 0xf540098bfb0b2a 0x1574014860f017a 0x974247859f0852)) (q (w 0x134c63f84d709aa 0xc7c05284bd0612 0x9e41f181090632 0x2d1c64142238392) (w 0xec40ac869a8bbb 0x6a40a085dc8c13 0xcbc34e86870ca2 0x1f4452b823d0762))) (q (q (w 0x165211ec25d0c12 0x2f41ea8bfb04c6 0x12a43c680230052 0xbdc32881a90282) (w 0x8ec2d6841f0e6e 0x8f43b3875100aa 0x135412e848f00be 0x12f418f830909ae)) (q (w 0x17e2cf80a509a6 0x18642ca80db0ba9 0x123c2cf80bd07aa 0x318441540db84ba) (w 0x2acc08e87970fa2 0xcfc59780e5056a 0x24c11440e580d6 0x39458082b50116)))) (q (q (q (w 0xb3c43282c906da 0x8c13a84a9058a 0x36c178815b0602 0x123c2cf805f00d6) (w 0x31fc26b84d504ba 0x29425e84bb0612 0x724111833f063e 0x17e5ee84a88047)) (q (w 0x167c3078a391291 0x29425e8c7f04ba 0x4b411e874c8117 0x10341678b2f01e2) (w 0x36e63f828907fe 0xca409683ad0f89 0x2614196815900aa 0x29ca072c5ad0e6a))) (q (q (w 0x1f4402a823d8c22 0x2b4078811d01ca 0x108416280db0536 0x165413a8427083a) (w 0x12a41e982f7003e 0x123c2cf815b0012 0xc2426b84d504ba 0x72418c80a5097a)) (q (w 0xa2045c0230116 0x9742cf808b0276 0x22e01181c9063e 0x22c2508bdd04e9) (w 0x294269825d0046 0x23942ea40238446 0xd145af8595057a 0x30544f1829700e2)))))) (q (q (q (q (q (w 0x29425e825d091e 0x1752045c0230b3e 0x56c13a82b705a6 0x1c41a28c7f05e2) (w 0xb4c02f40db8082 0x194454f405f84da 0x42d687c30e6e 0x4ee26a878481cb)) (q (w 0x43e1823b01c9 0x9d20e4c4d70276 0xc140e4814100be 0x165406d80050172) (w 0x1c419d834516be 0x134c12e848f0082 0x22c011859f014a 0x36422a8c4480bf))) (q (q (w 0x1e1400087768117 0x135413a82cf165e 0x17c14d802318fe 0x9742cf80a5097a) (w 0x55c59781c881b7 0x17c14d80db0282 0x29463f84bd04ba 0x214202fc0230b3e)) (q (w 0x8c02f881b0002 0x8e05284d509a6 0x17e0ab82d104e9 0x7943c881891181) (w 0x8c63f825d0b3e 0x6262cf8b9681b7 0x7263e1897d1035 0x28ca111c1570a3d)))) (q (q (q (w 0xbec60d4263818a 0x894432429787aa 0x59413a84d10536 0xa5c072897b0282) (w 0x194411d825d0b3e 0x1dda14bc5a50e6e 0x414b80bd0172 0x29463f84d7091e)) (q (w 0x39214bc3350046 0x28e40a0841b018a 0x1dda072c25d04e6 0x8621b6c189018a) (w 0x233a10cc759059e 0x864061808315fe 0x7c00d8a73023a 0x56c13a84a9058a))) (q (q (w 0xe6c280836d0836 0x13442938be50aa2 0x167c072828b0512 0x4011825d091e) (w 0x194402986870476 0x1cd44c284d50e6e 0x134c2d287330e36 0xa5c05284d7066a)) (q (w 0x134439c829a80a7 0x11c0b28b1d0107 0x56c0d481a30836 0x974247859f0282) (w 0x39601180a509a6 0x68e16482cf01b5 0x14c072821984ea 0x169439b8651052e))))) (q (q (q (q (w 0x14e19a823b04ba 0x14c05284d70fa5 0x55c2c589ce80a7 0x68c06a82750156) (w 0x14c09d8c7f04ba 0x22ec3c240e5814a 0x56c0ab841b031a 0x29426a84d30b3e)) (q (w 0x97407282190277 0x40c43540e580a6 0x1d9c41580630c86 0x1e9c11e811f0246) (w 0x14f430087850186 0xa2c16284d110ca 0x123c2cf894104ea 0x21440118c7f04ba))) (q (q (w 0x135c3e8805509a6 0x2b405284d500a6 0x56c3d2410381ca 0x135402980e50206) (w 0xf5409d4053814a 0xb2c2e882750b2a 0x123c2cf805f01b6 0x14c024881d04ba)) (q (w 0x207459380a509aa 0x14c05284d50092 0x40e143841a81cb 0x294269825d018a) (w 0xb4c549413b80a6 0x12440d823b153e 0x16b439b865104ba 0x86602487c28347)))) (q (q (q (w 0x134c09d81a38346 0x39402980a509ae 0x4ec05e81a28277 0x14c05284d709a6) (w 0x3f4111413b81ca 0x115c06d801305a2 0x101420685d108e6 0x10a41ea89dd0b2a)) (q (w 0x8c072813b0346 0x29426984d509ae 0x167c247825d00a6 0x106c0c6808281b7) (w 0x4ec0d184290aba 0x134c26b802301ca 0x123c12e8053014a 0x17aa041c0db0b3e))) (q (q (w 0x9d207ec5e708ee 0x97416980fd0942 0xff42cf84050b16 0x4ec0d1808308ae) (w 0x135c01184d300a6 0x40a07ec0e5014a 0x10341ca84d1031a 0x4ec0d1808301fa)) (q (w 0x135426b802301ca 0x97402980a509a6 0x8e06d859f091e 0x14e3e28be51051) (w 0x2072041c3af0fcd 0xdac5bd40a58092 0x7742ea40db86de 0x312c2d640e59296))))))) (q (q (q (q (q (q (w 0x306462a40fd85fa 0x16ba081c50f108e 0x984110413b8aee 0x63613b815b04e2) (w 0x12c0d1c3610c6d 0x1f7c247887c8443 0x2f9462183090962 0x25ec02a8197065e)) (q (w 0x12c43ef42238476 0x8f62a2852710de 0x322c3ea867b0ee1 0x1f740a08728850f) (w 0x17340e682e4852f 0x123432e8613079e 0x7363f081470c6e 0x8440e681f105c9))) (q (q (w 0x1f7c24782970aa2 0x1ccc38d86870e56 0x1cdc3288a9f12f6 0xbdc4cd87dd0476) (w 0xcbc1cf832d05f2 0x1542d68735130a 0x13ac5c584aa839b 0x1f7417b81cd095a)) (q (w 0x168c2a2899b065a 0x1cd44c28055032e 0x2a7c0a087330e36 0x8ec2d687370ca2) (w 0x1f7c2ce823c839b 0x15442ac84b1064a 0x88c2ce87de8423 0x8ec4bd85470962)))) (q (q (q (w 0x8f630b86908447 0x8f418b8c97050d 0x316c2ab87db073e 0xc2401882110446) (w 0x1c6c4bd8165039a 0x1cd43998651130a 0x8ec15485ad0e6e 0x168c0cb80830002)) (q (w 0x35c08b41cd80aa 0x88e09587928423 0x13ca143c43d141d 0xf4c336429789a6) (w 0xc962d08b0085a3 0x6b219ac4f10a19 0x49c51a41ad8b3a 0xdb617e88a486d7))) (q (q (w 0x23c21b7c2390d69 0x8543514395988e 0x106a1d7c56b0992 0x36406a841d8012) (w 0x2b940a881328843 0x1244094133891e 0x34c0578616884f 0x28dc19c86af091b)) (q (w 0xe9436544ab8896 0xce437b848c8977 0x10bc2168123097b 0x1234025861689e7) (w 0x10f416980f88a1b 0xaae155827e81f3 0xa5a28fc2df1045 0x123c1c6800f063a))))) (q (q (q (q (w 0xecc1d742978b2e 0x123c2ce815b02a2 0xc762698847061e 0x7921c6c4df177d) (w 0x7e410b824d167a 0x16be2fe83c30ada 0x2a0a2e6c2a30d8d 0xefc4c145dd8786)) (q (w 0x18464a2877c8c13 0x182230cc5a10fe5 0x146c1b846098772 0x19b622c877c8c87) (w 0x1ac34dc0f90fbd 0x89429f46a7825a 0x30418d81190732 0x106c03180f88637))) (q (q (w 0x1f7c29fc12d14f2 0xa1c3be807b0636 0x1824353898308ae 0x18440248815025a) (w 0x11fa18dc049102a 0x1df2304c3b908ae 0x12440a46118252 0x184433684808d4f)) (q (w 0x1a9c20385fb087a 0xd961b2869a8d6b 0x260c01387eb107d 0x210421e811f06ca) (w 0x251418d875f0d6a 0x20f441f43658d4e 0xd943be469b8bfa 0x210434d843d0906)))) (q (q (q (w 0x19b418d875f0d6a 0x25aa18dc6a70c22 0x22bc3c343658876 0x19b606187868c23) (w 0x184234dc84d00e5 0x1a6c3e94611815a 0x1d1c26046b5903e 0x1b2e38086fd0c46)) (q (w 0x1664184866d0801 0x8840ef46d5880e 0x219c4c286f7865a 0x122c44886f90dfe) (w 0xa440187e88df3 0x1b544ee8593119a 0x297c37c83090ffa 0x170c27188390a52))) (q (q (w 0x1b1c4218bf310a6 0x1f4c35a8599080e 0x100464a874a8dab 0x15f42ba83cb0be6) (w 0x8dc28286248dfb 0x18543ab82090cb2 0x1b5437e81150fd2 0x297c37c83090626)) (q (w 0x2fcc4298529109a 0x170c27188390916 0x101c36388430b32 0x1f4c04487d30d6a) (w 0x45608f8ad68113 0x4341628c030135 0x1ac559843b01ee 0x47c4b58769077e)))))) (q (q (q (q (q (w 0x34c22a845b023a 0x221433e862b0f0e 0x22422080b300aa 0x20e44fb8990821b) (w 0xaea32cc3cd109a 0xfc4df80750316 0x47c184876915d6 0x258c0698b93023a)) (q (w 0x165c05982790c66 0x307a35ac4d5091e 0x9fc141857702ca 0x135435a86710e92) (w 0x1e1c2cb80b3091e 0x192443387aa8d6b 0x9640b385650286 0x1b1e13f82830af6))) (q (q (w 0x2aac42f83530cb1 0x229c34c89631322 0x1b1c335866f0ce2 0x20e452f8bc30616) (w 0x1541e688430d6a 0x119442680b305be 0x4360868089032e 0x27d2185c56502cd)) (q (w 0x47c14643538a52 0x177c1fe404f809e 0x1e1c5008459023a 0x13bc036839b0612) (w 0x210c41c8a5f02da 0x22402a8bb1071a 0x214c086881f080e 0x31920cac465032a)))) (q (q (q (w 0x1164647847f0796 0x154069811d0f0e 0xc5a146c4070112 0xa34057823d847a) (w 0x26941cd839f0612 0x20e452f8aab06a6 0x2240ca86b90c66 0xa36086881f130a)) (q (w 0x6b4384815b0549 0x14a40ba42a59416 0xa9442185df82da 0xe7c17b8c6d0b92) (w 0xff4184898b065a 0x2b4057878708b2 0x9e40cb87bb109a 0x2240ca840700aa))) (q (q (w 0xa34086881f130a 0x25ec33482828cb3 0xa942e289be8cd3 0x19a40b2816d1086) (w 0xa3432c878708b2 0x1eec4c281950476 0x101c02a8279032e 0x656044810d103e)) (q (w 0xaac02684950c21 0x5040f882c502ce 0x8ec4bd8a9f05ca 0x101c4268c2310a6) (w 0x654338864f0d0a 0x59e044810d103e 0xa0c13e89810f0d 0x1bfc0b3884302da))))) (q (q (q (q (w 0x207c20381950ce2 0x210a086c089021a 0x2b406486bd13da 0x1400188650f5e) (w 0x27045b882710282 0xa7c40f859b0f76 0x1641c804d04ba 0x1ff42038089032e)) (q (w 0x26f45974167821a 0x1eec056885b0f0e 0x1da45068786832b 0x28ec115823902ca) (w 0x50443281a9034a 0x21b432389c104e2 0x8c4218195186a 0x13414f825d02ce))) (q (q (w 0x4343fe859b0f76 0x207c1e6808900aa 0x19b43d74167880e 0x65c026829f000a) (w 0x22408687fd0b36 0x2264f1890c800b 0x166c3f4829f0f5d 0x28e20cac10d0ffa)) (q (w 0x27ac3f4829f04ba 0x1ff400281950f0e 0xa743ff4005821a 0x68c0ef410d84ba) (w 0x2f7a0cac8670916 0x442a41a381b2 0x20b2152c005051b 0x18f224ac2a516ca)))) (q (q (q (w 0x31c575833b0006 0x10b420b4611891e 0x228c64686bf0a62 0x210c41c848b10ae) (w 0xa341e684d909be 0x20b422485450fa6 0x166c1f18299054a 0x12543fe804d053e)) (q (w 0x304a14cc2a5051a 0x12543fe804d132a 0xa3415282990c0a 0x2624619428d8d36) (w 0x9743ba429981fa 0x7ac1028674854b 0xbac449871d015e 0x16b439b86230d0e))) (q (q (w 0x2b8a102c1231452 0x4a43bb43cd8916 0x65c40f81ff082f 0x19663ec80b71022) (w 0x7343f3466b8922 0x17143844671809a 0x2a7c0b28141137e 0x154494893d034e)) (q (w 0x31e18480c68b8b 0x2dd2310c33b0c41 0x93432a469b849a 0x1ad60948a048cab) (w 0xf2c18489351321 0x1c6235fc3ff07fa 0x2e042938be50b8a 0x21da36ac23b075a)))))))) (q (q (q (q (q (q (q (w 0x305c38746f980d2 0x15c450f821b04ca 0x123c63b806f09ae 0x272037c0c30306) (w 0x11c3ed86fd8256 0x303c113839b075a 0xc644a589cd1336 0x1fda37fc7e50612)) (q (w 0x1f9c3ed840d03f6 0x10ac5874701809a 0x57c2c983e107d6 0x1bfc38084590726) (w 0x1cb4453878f0a4e 0x1d4c061872b1112 0x16ac39a8985170e 0x1f9c3f28a6f0fb2))) (q (q (w 0x163c1c9415f809a 0x2c3a1f5c59f09a2 0x1b041cd80470f42 0xc2418c89cd1336) (w 0x1e3c22c812b07d6 0x1d4c3ee87e90306 0x1cd44c289a7170e 0x1343f387e50b56)) (q (w 0x1c041d68b5687d7 0x1fa40af83eb0fb6 0x1dc403787dd134e 0x1f942d58735130a) (w 0x1343f38a6f0fb2 0xe6c4d4849680df 0x16ac39689e510ce 0x1e3c0618b510496)))) (q (q (q (w 0x167c0c184c90912 0x269c02687e70612 0x1dc424884db11c6 0x1164206840082bf) (w 0x13342a9858f07d7 0x1bfe026899b0612 0x88432b89a703bd 0x26143b880c30dfe)) (q (w 0x1cac39a88671112 0x57c29385a90e5a 0x60c0cb859f0922 0x57e02687e709b6) (w 0x2f4132864b0535 0x53438781e507aa 0x1fa2132c78f02a6 0x2af4132829b98aa))) (q (q (w 0x57c3ee848f0ae2 0x167c0c1806f09b6 0x212a037ca6f0fb2 0x1cd44c2832d05ee) (w 0x2edc18485ab00aa 0x1343de87e7095a 0x57e3ee84d30a8a 0x2bdc5fc840d13b9)) (q (w 0x212c62a81fd0206 0xabc2a284ad009a 0x1fa43ee848f09a6 0x1f920afc15f098a) (w 0x1f640af8265839a 0x1bc3de87e714de 0x9943de415f809a 0x996026806f0fce))))) (q (q (q (q (w 0x5940d281410535 0x194413284d30992 0x57c2d580550e6e 0x1f9c2cf87dd091e) (w 0x57e026806f0f7a 0x142c18b84691321 0x199c4e287070d1a 0xdd443388a7151a)) (q (w 0x9962d5872d0996 0xa6e2e484110be9 0x2cb456344698cca 0x9942b2846901fa) (w 0x1544d283750996 0x22244c289a71886 0x1cac39a8651114e 0x19c42d587370e5a))) (q (q (w 0x1bc3de815f0922 0x1f9c25687e114de 0x7c447f406f809a 0x8dc28282ed0ab2) (w 0x1a441ba831682bf 0x33430b832d0662 0x14044d383cc83e3 0x10f45fc85ed0fba)) (q (w 0x1f9c23285450e26 0x26d43ee4265809a 0x189c4f08af1025e 0x18d413c878f14fe) (w 0x16a439588f30e6e 0x1f9c000806f0fbe 0x13404184590186 0x19c49742ed8ee2)))) (q (q (q (w 0xbb43a982230256 0x6040d781b30e1e 0x1eb414a80a70552 0x163c1ea83d317f6) (w 0x20c06185a10b26 0x462033c771009a 0x1884191803d13c2 0x16840378067080a)) (q (w 0x13404184590186 0x271c3de40678ee2 0xcb411c82f7134e 0x261408f8051116e) (w 0x1343f385a90e6a 0x6ce2898628835f 0x1f744d3848b0ded 0x1fa20d9c1970366))) (q (q (w 0x107c4d385130b5e 0xf0c12681b30f7a 0xc2448281af0ea6 0x1cb4433878f080a) (w 0x1f7c2d48735130a 0x1f6c02680830fce 0x16841548088835f 0x2c440d940898b26)) (q (w 0x1e3c18489050112 0xf4c053806f0fbe 0x1fa2176c04d0106 0x2644280842b05c2) (w 0xc5e4da87dd1412 0x8ac11c86fd0ea5 0xdc01d816512f6 0x1ef415489e70cf6)))))) (q (q (q (q (q (w 0xf4c05382ed062e 0x6bc2c583cb0b1e 0x19c16b82d9165e 0x19443c787db08b2) (w 0x1cb443388a70e6e 0x1f7c2d48735130a 0x30c2d087e700de 0x19e3b8804d0106)) (q (w 0x12ec1ff8441099d 0x11943958889081a 0x1cd43708123151e 0x29e02687e70b52) (w 0xc2448281b30111 0x133c2f581fb072e 0x103405384bb1536 0x8ac16287e90a2e))) (q (q (w 0x2cbc55d8a2903ce 0x1cb4433878f05b2 0x16844c2872b1112 0x11943b880830186) (w 0x1b840338123151e 0x1bc3ef85a90e6a 0x792044c04d0fce 0x317c1c8817b0366)) (q (w 0x2ffc1548a1d0612 0x2fec14a81fb0086 0x12ec54d8593099e 0xb140f5840d014e) (w 0x1e3c55d8a290456 0x1cac444872d10ce 0x20c06185a1130a 0x48c54784650ee2)))) (q (q (q (w 0x16a439a86e100ce 0x1343f3806f0fbe 0x1a5c1b540438112 0x1dac4e687530fba) (w 0xffc1fe858b0612 0x103444b842b0882 0x119409183ad15e6 0x1cd437089850f1e)) (q (w 0x1f942d487330e36 0x10c04180c30b42 0x19e3b8804d0fce 0x2c3a044c30907f1) (w 0x2241c985930f5a 0x10f43eb8bdb0ea6 0x1fa403387db192e 0x1ccc38d872b0f1e))) (q (q (w 0x16843f287df0b52 0x1bc02180830186 0x10e3b8804d0fce 0x19e1d282f909dd) (w 0x15e41408a77096d 0x12aa037c57d0796 0x1f8409181a100ce 0x1a1c02187d511ea)) (q (w 0x1cac44487370c6a 0x1f9c2d48735130a 0x20e3ed87bd009a 0x123c2638c7b0945) (w 0x22629387d70b3a 0x29e2f985750509 0x23d424880891882 0x2472044c7e5075a))))) (q (q (q (q (w 0x11c44c289a701a2 0x1cd437087e5075a 0x68602687e70b52 0x135c3eb80a703b1) (w 0x10c3ea81a10112 0x1cb443388a70106 0x2614395888911e6 0x1b8423587330e36)) (q (w 0x1343f385a90e6a 0xa62053c5010fb6 0x26440f9857d14f6 0x10c3ea87dd06da) (w 0x1514453804d0fce 0x29f406584ba8343 0xb920d7c57d04fe 0x6bc0f781b383ea))) (q (q (w 0x29c0d084910d0e 0x1f54395888911ea 0x1cd4370846b0086 0x16a439687370c46) (w 0x6be3ed804d0fce 0xa1432e87030a11 0x15140d08491035e 0x1cdc31187e1014e)) (q (w 0x1b84235872d114e 0x1cac44488f50e6a 0x1343f387db0b52 0x68656f8c6c814f) (w 0x684141817318d9 0x138442584a30912 0xf843ee888d05ee 0x10c3ea87e11322)))) (q (q (q (w 0x23ba0d0c5450106 0x1f7a0d7c329074a 0x59418484b1145a 0x31b407e81af0fba) (w 0x9f413f85f3005a 0x1f840d0857d0aea 0x1cb445387370c46 0x1b84235898511e6)) (q (w 0x1cac44488f50e6a 0x10c3ea87db0b52 0x686053804d0fce 0x6be13e82570851) (w 0x146c18c8165125e 0x135c04484c70992 0x1f5c3ee859d091e 0xeb42a780fd0a4e))) (q (q (w 0x1fa405381a10fca 0x188c04180430faa 0x222439688a70e6e 0x1ccc38d89850e56) (w 0x16a439a86e108d6 0x29e3ed804d0fce 0x46c2f580e70231 0x1dc422085c7015a)) (q (w 0x89c2fb85f31732 0x1343f3852705b6 0x39e0ee80430faa 0x13ca0d0c3bb05a9) (w 0x6843a98b630896 0x39c2b58771128a 0x1cdc31a87e1048a 0x1cd4370872b1112))))))) (q (q (q (q (q (q (w 0x1f5402687e70b4a 0x10ac3ed87e90086 0x17aa073c083014e 0x39c4278911152e) (w 0x1fa421580830f1e 0x2d0c27940e7814e 0x1f8407389a70246 0x1b844c287370c6a)) (q (w 0x1f6c05385a50e6a 0x1343f380430faa 0x148c0e3852081cf 0x15143f485010a1e) (w 0x28242aa84f48343 0x13843ef87dd134e 0x10bc0d080e709b6 0x22243968867085a))) (q (q (w 0x169439a89850e56 0x1f9c3ed8083014e 0x2fb458b40e7809a 0x2734256891d0056) (w 0x1f843ee84e7134e 0x2224216842f07c6 0x169439a89850e56 0xeb402687e7014e)) (q (w 0x6863ed80e70fca 0x10bc0d084d703b1 0x2224479872d10ce 0x1694399871b0e56) (w 0x10c3ea8083014e 0x1f6c073804d0fce 0x1f5425681d88343 0x47407941c78086)))) (q (q (q (w 0x17441e9840301be 0x5fc042892f109e 0x149c26384c90632 0x2fb40448c410a36) (w 0x1f7c2ce848f100a 0x10bc3c78491038e 0x219c45387e9085a 0x1cac44488f30e5a)) (q (w 0x1c6c39a86e1130a 0x29c21585a50e66 0xeb402687e70106 0x6843ed80e70fca) (w 0x2fb42568b168107 0x10c3ea87e103b2 0x273448e802b0fca 0xeb404187dd134e))) (q (q (w 0x261438d80e70fca 0x1ccc43388f31112 0x1694396872b0e6a 0xf8c053842f085a) (w 0x20e3ed804d0fce 0x20e04187610fd1 0x17c2042c1fd118d 0x1b1c057837908d2)) (q (w 0x21842f9408980aa 0x2241ba8469014f 0x269c621899b0996 0x17f421e80850fba) (w 0x11943f087df0fd2 0x1cdc31180830faa 0x1cac444872d114e 0x10c2d48735130a))))) (q (q (q (q (w 0x1ef402a804d0fce 0x22612c81da810b 0x9f414181e9045a 0x2140b683411916) (w 0x188c3ea87e100aa 0x1ef42d487370ca2 0x21602687e70086 0x5b44cb8b350505)) (q (w 0xcc206fc7370c46 0x39e1cd83c30d12 0x269c50485010ada 0x15a20d0c0830fba) (w 0x2142a281a10922 0x261439688670fbe 0x1343f385a90e6a 0xbac08f87528343))) (q (q (w 0x71e042822b049e 0x20c0d085fd0fd1 0x16a439b8687038e 0x1e5a0d0c04d0fce) (w 0x9945cc82c50196 0x16a439587e91112 0x1f543ef81a10a4e 0x1343f380430106)) (q (w 0x2e6405781f08343 0x149c073856e83b3 0x22244c281c703b2 0x1cdc39587350d0e) (w 0x17f42d4843d0c82 0x10c04187d50092 0x2140d084db095a 0x2163f4804d0fce)))) (q (q (q (w 0x20a073c2210289 0x2e7c395414593c2 0x1f9c02187d50b56 0x226425f41a1809a) (w 0x594268858f080a 0x1d4c3de82830ee2 0x167408a81cd192e 0x1f940d085270fae)) (q (w 0x16ac39b86230d0e 0x1f9c02187d50ec2 0x20c21e8085009a 0x6c42b341a18fd2) (w 0xf5426384d10e1e 0x16743c484050b1e 0x1ef40a285270fae 0x1dc44a28c93039a))) (q (q (w 0x2b464b81150ea6 0x1a1c3f280830342 0x1fa43b085ab0e6e 0x516042804d0fce) (w 0x154c0ec84d7134d 0x1cd44c283e3095a 0x2b464b81cd0f7a 0x4ec0b280830342)) (q (w 0x1cac44481450be6 0x1f543f287610b56 0x1343f387e90086 0x185c36b413b810a) (w 0x2b9c0e3c4510363 0x172409d87df03b3 0x5142f985f70ae6 0xf8c0418465015e)))))) (q (q (q (q (q (w 0x16ac395888911e6 0x1fa402187d50ec2 0x4ee0d0804d0fce 0x2cb417b8643134d) (w 0xd3c03583570822 0x14b44a2892f1926 0xf8c2328b9910fe 0x20c09d83190d82)) (q (w 0x1cac444872d114e 0x1a1c3b881150ea6 0x1fa43b085ab0e6e 0x10c3ea80850fca) (w 0x5163f0804d0fce 0x1c3c49780e111f9 0x129c25181530a36 0xbdc4d3848f09ae))) (q (q (w 0x4ec18f83190106 0x1d843b881cd0f7a 0x1f9c04287e50fd2 0x51405781f1009a) (w 0x1cd44c283e3095a 0x10c3ea87610b56 0x10e02687e70fd2 0x2224041c6570965)) (q (w 0x1f5c2d6872b11e6 0x4ec18480430fbe 0x10e02687e7010a 0x2c7a026c5fd11ed) (w 0x2dca042c4330872 0x2b22070c48f09a6 0xe6209dc45f08ba 0x1c9404e40918122)))) (q (q (q (w 0xe404841458772 0x204c02488388123 0x4ee035813b02a7 0x241c13380ed1439) (w 0x2b240f286c90ba6 0x1e8c03d807900ea 0x4ec031806b00d2 0x51444088208343)) (q (w 0x30401a87f11026 0x2b456486c9017e 0x46406c80d503ca 0x1e8c0d081170422) (w 0x18c0358069024e 0x2d9440941458276 0xee402288210182 0x85c048809d070e))) (q (q (w 0x1fc40f282db043a 0x54a022c7a3165e 0x77415d80918182 0x1163d18b2f008a) (w 0x2b2406c80910225 0x4ec0358127008a 0x1f1a022c069028a 0x24641882df00e6)) (q (w 0xee40388a3115a9 0xb240fc82db013a 0xa3c02e8a8101da 0x1cc051806300d6) (w 0x20c4048882f0b2e 0x1f7403186c90f46 0x2d944108001106e 0x44c05d88130fe2))))) (q (q (q (q (w 0x49c02286c901aa 0x514597813b00c6 0x2aa022c7a300d2 0x79436483d70572) (w 0x1e403a810b1592 0x514022810f00f6 0x1e8c034806b00c6 0x48c4ba8978808b)) (q (w 0x28e43280428123 0x2ee1e0851506e1 0x207a076c43d1071 0x11540d1410b851a) (w 0x5c44618212821f 0x106a09dc20f0a66 0xa420a2c0c5017a 0x20520d0c037006a))) (q (q (w 0x1243bb41a38002 0x7a60248810839b 0x282c0fdc2a30085 0x75c2a086a283fb) (w 0x56c021420f8a4a 0x1fe436a87ee8423 0x1efc3fe85f90bf6 0x1efa0fecbb303fa)) (q (w 0x17e42f087f90daa 0x1fe2109c7d5091e 0x40c44742178daa 0x23a43df821704b3) (w 0x13542cb87d50426 0x1fbc2038c248427 0x5720fec1fd0426 0x149418284a502b6)))) (q (q (q (w 0x62c038833b115a 0x1a8c26484c703ae 0x23a40214071891e 0x62e0a8804282bb) (w 0x21d2109c4d50265 0x7f43fe40d781ae 0x85e44d801283fb 0x10a132c7b10861)) (q (w 0x7f60fe80238046 0x99e2fd84070e61 0x1812140c3010011 0x14416428f8092) (w 0x6de1c881b68533 0x16443a783f304c9 0xa842cb82930522 0x99626e85490306))) (q (q (w 0x30040a288030085 0x8944a5874f0b22 0xaa615084dd04ca 0x89463f81f90709) (w 0x235a15cc2a104ca 0x2fdc01a808f0142 0x275412a89b302c6 0x11ec1328c7f03f2)) (q (w 0xb5626e8b910a92 0x300416a810701e5 0x31fc0fc82a10b22 0x152423b847b04ca) (w 0x102415c84dd1722 0x8944a5874f0a92 0xaa426e81fd04ca 0x58c15883848553))))))))) (q (q (q (q (q (q (q (q (w 0x235c05c89b303ca 0x30340de81c3006a 0x30040c18c7f0552 0x8944a5874f0b22) (w 0xa8426e81fd04ca 0x24c04780a0806b 0x26cc603816317ee 0x7e44ea80c904aa)) (q (w 0x3ba047c26518fe 0x40446c8949002e 0x7e404780b9020e 0x99402083f318fe) (w 0x165c26e82a10a92 0x24840b38604802f 0x2e44d981630542 0x5c60681bd05e2))) (q (q (w 0x2e440c182a118fe 0x10426e854904ca 0xd44718c5310f2 0x13740fe82a10306) (w 0xd603987ec802f 0x13742cb860502b9 0xb4c42e802880e7 0x9c2047c2a31242)) (q (w 0xb4c0478c670b22 0x1243f680430546 0x5c3fc84dd00e6 0x1cc203803480e7) (w 0x1f0200bc0170fea 0x5c0fd84dd095a 0xd61df8486802f 0x194454f81410b6d)))) (q (q (q (w 0x2e1c3fe869d0bf6 0x2812039c23b0086 0x2eac5038951077e 0x1d543f68407025a) (w 0x10c05b87ef00e6 0xfa039c7bf135a 0x115c4eb83fd0b1e 0x17ec3fe40938632)) (q (w 0x10c05b87ef00e6 0x7f43fc80170f7e 0x286024828c80e7 0x30425a407380e6) (w 0xefc4e940c98dce 0x1cc05a80428203 0x257a05ac0050bf6 0xa7c63f89ed10ca))) (q (q (w 0x1dbc021810784ba 0x10a0aec073002e 0x59e0fe8163816e 0x1f4a0aec15d07c6) (w 0xa3c60941f98432 0x10c0fc80b70812 0x1cc00b81fd02ba 0x41c3bc4017816a)) (q (w 0x5c03981078086 0x41c3f74017816a 0x10ec21a800880e7 0x41e15f8042816b) (w 0x1cc00b84d90bfe 0x2efc612800482bb 0x1cc00b84d902ba 0x57602487fc80e7))))) (q (q (q (q (w 0x58c3df82a30fa9 0x165c3fe8bfd02ba 0x1cc00b84d903fa 0x5c26c810702bb) (w 0x14dc18c806083fb 0x157c60682f084ab 0x13644c3874f055e 0x183c0fe8073002e)) (q (w 0x1ca132c15d0542 0x19b4600416782ce 0xa840c182650b22 0x1eec40f81670fa6) (w 0x5c0fe85f902ba 0x170c4cf807282cf 0x13642cb815d053e 0x59c1f18043002e))) (q (q (w 0x1ce2fc8258802f 0x2af20aec5fb1759 0x6c393416782fe 0x23a40998ae50bc2) (w 0x4ce26a848f0b2e 0x84a0c1c55b0949 0x7f626e848f045e 0x2402109c789011d)) (q (w 0x8be434854f0ae6 0x91e13f82470505 0x1724297852d06fd 0x17d42fb819f0ae6) (w 0x19fc433867d1112 0x232419081aa84cb 0x1724297852d1162 0x67c2fa85f70ae6)))) (q (q (q (w 0x4c0148b608357 0xa621c8009001e 0x1c22146c9f30085 0x2cc3bb428f9106) (w 0xa8658c893e8167 0xa82154c0090699 0x474094812d0166 0xabe18f80608543)) (q (w 0x2042158c00f0839 0x2dc3e942b9985e 0xb5614c83e3057f 0x67a16bc4d50b9a) (w 0x1d0c4bd830b0e1a 0x8ec02a86490e2e 0x1d8c38681aa85db 0x261434388890e3e))) (q (q (w 0xc0611d869d0d26 0x10440b5857b1261 0x2f8411e84970b92 0xc0455589a50a8e) (w 0x14b4176886705fa 0x32c31186c68617 0x10442f988b90e96 0x2aaa18bc0550b92)) (q (w 0xbb4433830117c2 0x208411d830b062e 0xbb641287c51052 0x17b42f585b911c1) (w 0x8be169822f0a02 0x18c434c86af0661 0x8bc29684f3138a 0xbf4217842d075a)))))) (q (q (q (q (q (w 0x2dc3e587c70f9e 0x1734256842b05da 0xb5c00b83e309aa 0x1c6c0af80e6845f) (w 0x26c4343886706da 0xeb437286db0dbe 0x1f3c17e812312f2 0x32c175415f8f8a)) (q (w 0x15f4343862304fe 0xbf455589430d3a 0x5ac33442d780aa 0xc2e2f880cb0603) (w 0x91c22080ad0d7d 0x1c6c3b185650356 0x188c32888890de2 0x1aec35986b70d0e))) (q (q (w 0x6ae11d805505fa 0x26442f8830b04a5 0xb5c1d3839f0356 0x209441482fd0476) (w 0xf8c021815f016e 0x208405b87c682bf 0x165c117815e8357 0x5c26a83e30356)) (q (w 0x8f2117c0430b9a 0x2aac4d2816b073e 0x1adc328869912f6 0x91e11d82fd0d76) (w 0x1252129c2190929 0x28415c42d78092 0x135402185cd045e 0xb5e16b8016845f)))) (q (q (q (w 0xcbc5f2837d0479 0x1a0c0b589290e36 0x15417589190d02 0x10d4158430b8476) (w 0xc2a18bc43b133a 0x11f4240839b023a 0xac600982b0869b 0x4744678487077e)) (q (w 0x1164229826505d6 0x8ec17e834d0882 0xf82132c34d08ae 0xa44eb83cb048e) (w 0x17ec13382650856 0x119400b84ad0532 0x1ad43c1402985fa 0x162c4eb8a9d06c6))) (q (q (w 0xb4c5d4843d0bda 0xd2123c5fb04ce 0x2eac1584035825a 0x9960968035140e) (w 0xa601482470009 0xee409580ed08fd 0x2b40dd875d0ef6 0x6ee18c845707fa)) (q (w 0xc2a123c3bf1739 0xcb2133c11f0762 0x1a040b58929047a 0xc2c1758919073e) (w 0x3c21a6c23b00aa 0x2f6402280030842 0x1dec0768459035a 0x15fa076cc7f023a))))) (q (q (q (q (w 0x31b413d869f0b92 0x18bc47780d30a1a 0xe7c340868702d6 0xbac48c834d074e) (w 0x99c3ae80ed0616 0x20c441a823b0376 0x196402a84ad0052 0x7c2014c4d5002e)) (q (w 0x18b434a80d30c36 0xb5c01440ed80aa 0x8ba014c22f0086 0x10c2e6802911f2) (w 0x11940ff82988053 0x10c2e684d5045e 0x94c3e140298052 0x1c43da863c8377))) (q (q (w 0x6ec00b41f1891e 0x8be0148c728377 0x12415c86d51035 0x17340dd822f03d2) (w 0x57408541bb8086 0xff20aec0290376 0xa04384403f807e 0x30e419541bb82b6)) (q (w 0x48c06986310d32 0x20a44f7875a845f 0x8be0ac822f0f8a 0x285448980e50d45) (w 0x106c631826107aa 0x24c63f8c050376 0x165c2e6801704f2 0x1a8a129c48f1236)))) (q (q (q (w 0x285407285d503ba 0x106c31e8261067e 0x5c13c8611091e 0xcfc10741dd8b2e) (w 0x7740ad81bb094a 0x24c48d825307ee 0x165c24786050c22 0x2eb42e6801704f2)) (q (w 0x3c403183c88127 0xb520eec0030842 0x1734014815d0126 0x14b45f440938086) (w 0x94e51b89c5041f 0x2ad409186af0f29 0x10bc21683ad04a6 0x1f2c3e782fd0246))) (q (q (w 0x12b40af82ed016e 0x165c02183e30356 0x17ec0ae80170b9a 0xa40498043175a) (w 0x186c3ce893282bf 0xce41ce8be88357 0x94e544850d0956 0x17dc53882331921)) (q (w 0x18cc44486851616 0x48c12981230c56 0x2db458582c284a7 0x1a1c4448a7105ce) (w 0x94c25d86e50db2 0x48c36a8527108a 0x99e00b815f1702 0x2f9418c852716a5))))))) (q (q (q (q (q (q (w 0xae61a783a718ba 0x31f418c855d0835 0xb0e247859716a6 0x17dc1cf85c906ad) (w 0xb0c29380530be6 0x1de453c89450572 0x8ec2e287190e8a 0xf8c13388251052)) (q (w 0x2eb42fd815f02ba 0xa404980430b9a 0x264056822e80a7 0xbdc00f801b17ea) (w 0x157460782270a02 0x252c25287090f66 0x56c3cc83090632 0x11043b781ad007e))) (q (q (w 0x2e04091852717d2 0x14c3e787c5075a 0x5c13c8c7f0b2e 0x17ec0af848f02ba) (w 0x17340148bad0126 0xb5408540298086 0x10c01485cd0162 0x1dbc3bf8252807f)) (q (w 0xc140d6834f00a7 0x2dec187813902b6 0x17345c085270ab6 0x24e2208bb1002e) (w 0x2b407f836f0eb5 0x15842b1801f0036 0x6ec252870917ea 0xd7c24781ad02b6)))) (q (q (q (w 0x24c3e2879f0882 0x17342cb84d91846 0x308c04987791762 0x26605882988127) (w 0x67207bc0f708c5 0x18d407b8b21015a 0x17dc45c874b0c46 0xc141b3801f0246)) (q (w 0x9b40f289a10fa6 0xc3c09c815b04d6 0x149c29c855b16f6 0xd7c04980991702) (w 0x13642e180b11846 0x5c5d885cd0b2e 0xfc08580e1091e 0xa602180290162))) (q (q (w 0x17fc15182590531 0xa420480431332 0x1354247828e807f 0x285407286108127) (w 0xcfc1ec809304d6 0xa8c361800b03e2 0x5c13c84d5091e 0x9b42f640938b2e)) (q (w 0x2664a3851b0872 0x17a429e85cf16c1 0x176c4d740b187d2 0x9ac13680b10866) (w 0x264182870916f6 0x2c001809307da 0x123c00b82790d86 0xa8c26a8597001a))))) (q (q (q (q (w 0xa8421e82e8801b 0x1c424784c902ca 0xa420485bb001a 0x5c13c84d50546) (w 0xad2006c5970086 0xcfc06d800b0232 0x1041c8803d0e72 0x184403881f1036e)) (q (w 0x11ec23b847303fa 0xfc0068b830bf6 0x5c13c85970812 0x2e26a80290086) (w 0xc7428880d918b9 0x20a411d8918801b 0x46408d811d001a 0x59410e821f0ef2))) (q (q (w 0x1a8c4b783f307e2 0x9e42cb8b530992 0x15426a848f002e 0x101c02181330f8a) (w 0xc24308400d8052 0x2a7c3278985065a 0x2dec25282f70282 0x171438c85510a02)) (q (w 0x9e42cb88290476 0x15426a848f002e 0x35a01fc5270f8a 0x31741c1877910ca) (w 0x14e40f2825f1342 0x3401f80e106be 0x4cc3cf848f0b2e 0x3601484070086)))) (q (q (q (w 0xcec4c280c70659 0x56c0d483050c9e 0x2dec25282f70282 0x135424780430b2e) (w 0x4744aa403f80aa 0xfc4175821d043e 0x2d4c26486a307e6 0xfc28085510a4e)) (q (w 0x8ec2e286810e32 0x1f1400680731052 0x135400584070266 0x5c13c8597091e) (w 0xbaa005c0290086 0x194454f81411012 0x8ec34e86870c46 0x5c3e282d31052))) (q (q (w 0x360218029080e 0xdd411e80af0601 0x8ec00689a51556 0xbf41f184ad0f8a) (w 0x101c4108829002e 0x1de2006c00b0052 0x270c513403f8426 0xb4c0478c670912)) (q (w 0x137417e869510ce 0x1d6a038c0430546 0x340388b87007e 0x208417e80431052) (w 0x360058029080e 0x256c3ad811f01d9 0x179c3bc8501162a 0xe54263842b0b12)))))) (q (q (q (q (q (w 0x2e6c62e896f0a6e 0xa8c3e282d30c3a 0x3426c89610bf2 0xf8c0218597095a) (w 0x101c005882105fa 0x1462006c0170052 0x131c0b2858f026e 0x1374474403f80c2)) (q (w 0x36006829880c3 0x1c600684090051 0x12433580610f85 0x10c2cb82990bf6) (w 0x34005807102a6 0x219416088748017 0x26841af800f052e 0x10c07081e504be))) (q (q (w 0xa42048b810a72 0x123c2cb800b08ca 0x162c50e8052801b 0x5c007834f001a) (w 0x2684432852706be 0x1194014840904be 0x14e402180e103ca 0x165c247800b1702)) (q (w 0xbc416080aa801b 0x3457583ef07e6 0x79412f89a10376 0x136400b82790b2e) (w 0xd7c02180e1091e 0x14e423280290812 0x1c22006c00b1702 0x1c09c813f060a)))) (q (q (q (w 0x10c15f84d9001a 0x2562006c2d70016 0x18b431588a710e2 0x2b3c614867480a7) (w 0x222417582e703da 0x1b64343862306ba 0x12ec1d286e50db6 0x1404029850d0672)) (q (w 0x59421585890bce 0x14dc12a8395098e 0x2a2417e837312de 0x2dc3e389d30f96) (w 0xb4c30e8b9b0246 0x102400680730bf2 0xa4021859709b2 0x5c16b800b08ca))) (q (q (w 0xbe44948b4a801b 0x25dc34883390dba 0x48c54484f30a1a 0x5da029cbed075a) (w 0x19141558c29015e 0x8c411b83391192 0x1b9417582e70976 0x14c31986350d0a)) (q (w 0x2a24438888917da 0x143454240538246 0xeb4029862b0db2 0x48c3e587cf1512) (w 0x186c595832a80a7 0x1b7431a89290a1a 0x12ec1d282f90dca 0x149c42282530666))))) (q (q (q (q (w 0x2dc02a8b810daa 0x10c256812300a6 0x34029c00b002e 0x12743bd400d85ae) (w 0xb9c280867f10ce 0x234404682c50ad6 0x102417a805b14f2 0x6f411480390282)) (q (w 0x14e45588a190912 0x5fc09a8167048a 0xa8c2cb84650052 0x3426e81230086) (w 0x614157405b8016 0x18626e898705ea 0x10c151805b0ead 0x60c5c0405b801a))) (q (q (w 0x23a4005848f02a2 0x16c26e85970086 0xb4c302405b801a 0xc7c490841a80e3) (w 0x13340e18c790c0a 0x5fc10d853d181a 0x1c413840738eae 0x1ce03980718b22)) (q (w 0x10c47482a308ca 0x16c00684dd0b2e 0x1c44c3408d8016 0x2c232808d00e3) (w 0x165c02188e90546 0x3602d800d09ba 0x53c2048a7900c1 0x119401489871456)))) (q (q (q (w 0x10c15184dd0016 0x16c29c875680b7 0xa8c006827905ba 0x1c202dc0170086) (w 0xa8c474805b00e6 0x1194021859709ba 0xf8c029405b8016 0x2c23280290812)) (q (w 0x48c005405380b6 0x85c00782a880c3 0xaf44d0834f142a 0x149c16d825304be) (w 0x2dc1af848f1702 0x165c3e9884d103e 0x9e402d800d0086 0x1c60058053002e))) (q (q (w 0x2c5422f8159007d 0x2dc4e9896f0a6e 0x187412c8b9b0812 0x10c2cb80710bf2) (w 0x136400584650052 0x18400b827905ba 0x2654006805b00a6 0x2e00584650052)) (q (w 0x3621b843f0561 0x5940c8820911cd 0x17ec2de4017895a 0xfe2cc89d88053) (w 0x10a029c1b90f85 0x974021405b91ca 0x1c614f804280c3 0xee41df831703b9)))))))) (q (q (q (q (w 0x8dc155867480e7 0x188c17582e70462 0x1d2c041408d8d0e 0x30c3df86cb011a) (w 0xc243e581230ede 0x14a42fd87c5015a 0x2c3e485f90f9e 0x1a6c59c40838fa6)) (q (w 0x1d440ac8bb4811b 0xf4c22e80e2811f 0x26650189d28127 0x1f0a055c2710085) (w 0x17bc24c40b18002 0x2ce402e40b78a0a 0x6d462f80c7813a 0xe741d2893281af))) (q (q (w 0x266c54683290096 0x119c2fa40db85fa 0x29e42ae86ac81c7 0x1f4c2478043128a) (w 0xc7c06d876f0f8e 0x1cb445387cb0632 0x16b439a89850612 0x1f44058800b0fa2)) (q (w 0x12ec45940b18016 0x16b439a81230dc2 0x122428340e58f96 0xcb425b854305ee) (w 0x12c45580d70f7e 0x1f1c0728025169e 0x1e2c3e5812701b6 0x18d405887c90246)))) (w 0x23cc39688a70e6e 0x1cd44c2808f0e56 0x1f0c3b783090b5a 0x6bc4410002))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991319),(2,16913473761),(4,119860593524869),(5,2040039),(6,139104328851662),(7,119860593524871),(9,119860593524883),(10,657604719426961424),(11,334877730596168020177704891170579147972614),(15,1613965),(17,15504023735),(19,76473450434700800018735264),(20,9335174032859749687512),(26,9445746396616225038481),(31,9187491979034535583942),(33,180),(34,1026908135946821732),(36,2072663),(38,76473450493253093336817872),(39,216195324652470289),(41,7895963130414406287400),(45,16980050103),(47,1139536611954278573),(48,1499315),(51,180326417145897),(54,3800484181234002763814),(55,7261870235288784176542525006733350),(56,16711622839),(57,72543851153051213502750853),(62,14094924823110485860390),(64,557139212270719285252192338054),(65,77682671357171964398723112),(66,9335065932723589333078),(68,3910957469646564196375),(69,8302021208908934291598),(70,596749969941091719748711989381),(71,12101820796262211436584),(72,62128917282876),(73,9224362949183750496415),(74,7637744768020833730696),(76,42540184482970700091045944135030931496),(80,87),(81,12685000866),(82,139104865665144),(83,1720561982014980164),(85,12617973938),(88,1040440926604632104),(89,117658347823127),(90,123709890871429),(91,111234309995293603084910637),(93,76473450412173454421926028),(99,62870636630567370907304070),(100,4685771473528018408750400775684150),(107,7342560812600763605032),(111,113949449825943250681651241),(112,1085494519158710445),(113,1720442134375145553),(115,24191940468745),(122,107605171330685332583972904),(124,1139534412930875532),(125,53198639737299335484866695),(126,66527702065244),(128,68010121075104611535298600),(129,1139543212379906269),(130,68007944116079295816859781),(131,140754200363191),(132,7181353014),(133,2064598),(134,100617462030469),(135,1126023616599310495),(136,761188610368110705),(138,21475762193),(144,436900845464985608),(151,549700692219197857197966221462),(152,508963389050380329),(157,128461577598983638876569647),(158,2072739),(162,1080982120351064196),(163,160535408902181),(170,101167217918125),(176,1026915284316102788),(177,125350835830825),(186,549499634591391782),(188,1153058409173917865),(196,8523251546600273862791),(197,15369314469),(198,8449455563656137850993),(199,819750800968704134),(201,1035923583082487942),(202,15385048483765286141958),(204,15237452002731642806327),(205,1139547611097505980),(207,25636356155),(208,855785096552194183),(209,126458199482470),(213,58491711169031809867275662833788198944),(214,69823657410009289765150852),(215,767599297991842413924594409510),(216,2875398),(217,175929175703597),(218,15436669071),(224,9445872500154973225119),(227,3542202753600629358598),(228,89469366052500624518725640),(229,1824016129711661132),(230,16980295838),(232,180326148710470),(233,10921787597705579905032),(234,1769972931565568044),(236,886396201584181589773164134406),(237,3910970982644469563415),(239,13135396887104307363880),(240,9445872508950931792053),(241,21476286561),(242,102266259734690),(244,139103255052384),(252,14362673192),(253,16711622825),(255,9335079445719279796384),(256,945892579655598212941518995462),(257,66523205255204),(258,4464589503479815790632),(263,4169401061504629465120),(264,15369281669),(268,139102583586856),(272,2400265),(273,8301967182756440096913),(282,9445746397714998403232),(286,459414446226857990),(291,8302034753247350726801),(296,4624934149143260406514033687306398),(301,202317723697199),(305,8523364137141049639047),(306,77380107905922524700663953),(308,8707709976289488437393),(320,1031444175261311109),(322,186923486953549),(323,1139543211977195665),(326,107606942578450010838106180),(328,855785096552431766),(332,16913473632),(333,25636347995),(338,7932928714644005372054),(344,131956026753228),(345,990895282853126277),(349,67102098387169056237207694),(358,1657386792662171745),(360,9076811514592278274183),(367,56630687752233),(368,9335178533710866424028),(369,25637642334),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(381,9298267022916855414939),(383,846779545021571212),(385,15302492357),(386,13691822212),(387,15302434948),(391,1085497268072390820),(392,1842034377115516977),(394,8892407117650882560162),(395,131956496638158),(397,139103657795686),(398,596759038729724023150615118005),(400,34156176249234388490338350),(401,126457663250566),(402,7932955736241568268447),(403,67102098400679855119319182),(410,4021840609816753848364),(411,207264250519590),(412,1837526928123871308),(414,923326993851793540),(416,1333122118241820708),(417,932334193106534532),(419,1657386790648668208),(420,986377388634980484),(421,170428262178854),(424,210014304976943),(425,508963389520142377),(427,32040076422541273759072332),(428,7220817623877866079342033702862884),(431,1085494519158989007),(432,3186694),(434,1135030815988334798),(437,67102135271651103913197713),(438,229254953140260),(453,9445818460808271995045),(454,1121528813736173783),(455,1139511872942620841),(457,8191322758108935544991),(464,15053052129185513554001),(468,13577312605488041173069),(471,40878649520431437027892218338399928488),(473,14027366532),(483,1657386791655301168),(486,544994935452770372),(488,1319612968828518444),(493,1720442134777831503),(498,549700692145365843807275499662),(499,1932102520768544855),(501,614092616651671162300564496534),(506,1657386792527724561),(508,227056735281222),(521,732949363068065805943653335046),(523,123709420740694),(525,131951194325124),(529,1121500773102297238),(530,1139547610023649464),(531,139103523487844),(532,9335160511064878801074),(545,59847953106111429574983815),(547,8043708269821393158276),(550,77379554490089513927573649),(551,34156213174254881670037540),(560,180326685524009),(565,193520556802127),(570,1153060608063275196),(582,1842126182913671176),(604,4169441598850219081760),(605,193520556679200),(606,84628718488134521171927072),(608,1720545489340260374),(609,9335137996365679403184),(613,229254953050189),(631,180325276221481),(636,180326282944580),(637,1639370194458222636),(638,222104301928485),(639,14094789720068594458692),(644,1639371844329701452),(646,224868918812704),(652,247718872373968904),(655,8486511133005321789481),(661,626473226191728011716364353695),(666,13503521126143398363182),(671,626470203729582503455095922822),(673,67103315912816914985115793),(686,76473007717344430653874309),(690,1333121018059104264),(728,277330608876325199904686833680),(729,6789226074075533926550),(730,9335174021314206433439),(736,62129789739056),(747,9335097462319832473764),(748,1121499673590669476),(750,72846082454832482526281868),(751,549501283858833449),(753,1153060609606852813),(754,75264081699513687138377782),(772,68010194893611054184792209),(773,175929444081696),(774,3219462),(777,1751958533056086060),(778,3317766),(779,3350534),(780,1112515566226948150),(781,1261038134985228295),(782,1139547611097309365),(783,68010194893606652984156305),(785,3547447),(786,4169450606049742061616),(787,47282624061446),(791,3449113),(793,3514649),(794,3547417),(796,1139536064882180192),(797,1035923583082487951),(799,3350821),(802,3350823),(806,153934379614230),(808,3547433),(809,1139543211976859812),(810,8892262983769364095121),(812,125358687567913),(813,1842030525603495980),(814,1751958535203831884),(815,33851730937318615227170825),(817,1769972933713313868),(818,3911142140323983638604),(819,1824016129241759820),(825,7674638263316085088398),(826,477415099498610732),(827,115461750888668854173417566),(835,3547457),(838,3252551),(839,3285319),(848,9150593988936689303702),(850,1878068121400131634),(851,139103657705574),(852,8781695141208258961583),(853,80273342496875),(854,756685010740740136),(860,3514709),(862,463926292795129878),(866,2924825),(868,1026900988382969956),(869,197369719611414),(870,175925954453536),(873,138548264091780),(880,3514721),(881,963850593599782998),(883,819735405523927094),(884,1035908187637710950),(885,1008886589873487968),(887,227055459819558),(892,8892267487368991350926),(893,3449191),(898,1107986675685154966),(901,1441218407721967648),(909,3481969),(913,12282257528),(919,3449209),(925,8412544059460740776073),(926,1117012568181407864),(927,3137893),(945,175929444237353),(950,86871217586308),(960,1139547611097505976),(971,8120664096),(979,9150409306713055330424),(980,77380403053827703919214752),(981,195719848542244),(983,1107986675685302422),(988,13691822245),(998,512564606734553706001419346056),(1024,522466313918402277334697787524),(1027,4361173682034490242070852326752391),(1028,11437828101946676273185),(1029,6493974569610130817105),(1030,1116972980930379896),(1031,1139547059999326328),(1036,1612356293946564646),(1043,945856537733283987),(1049,1139543212245655733),(1054,8121098257),(1059,1085497268072390852),(1063,139100905914530),(1068,101167217877125),(1069,9076653869361651949718),(1073,25636356179),(1075,3416421),(1076,34156213174253781957345348),(1080,3383607),(1081,2547993),(1085,210014909112423),(1087,227055459819542),(1091,186923352809540),(1092,3383679),(1095,77380587629366377950445736),(1097,1396182408629723183),(1098,2629753),(1102,594278926303732231058777817224),(1103,3137889),(1104,1139548160853287093),(1107,3416405),(1109,153934245396487),(1113,477434893191184390),(1115,8120565792),(1118,247725470517608480),(1119,135802304004277),(1122,1724940787072729168),(1123,9445872508951536042172),(1124,32039854985043497118449708),(1127,10604380193),(1128,103366442524819),(1129,1153060609606779061),(1130,210014305050718),(1133,51083240913905368058355783),(1134,1153060609002676412),(1136,1157564209300963509),(1139,74357793388417197140197542),(1141,76473118411300978417803400),(1142,881490688558545325553915420740),(1145,3383655),(1146,25636380763),(1148,123706333732904),(1149,4888607949871806898032869779841159),(1150,1139534415481462938),(1153,1153060609606820021),(1156,12349530270),(1157,66526963753015),(1159,53329535508518),(1160,9335115471767049961634),(1162,25637642463),(1164,216195324652552200),(1166,1477242806694608904),(1168,139100570427539),(1169,1112516666678870180),(1170,68010268698602297154076817),(1171,109409527963689),(1172,3449161),(1177,477431043759636486),(1179,229254953140306),(1181,1139542110049312935),(1182,3449129),(1184,101167352160420),(1186,139102919516319),(1187,9335097462319832735908),(1188,609126650177158998776142250116),(1192,981897982156128310),(1193,779215654939140231),(1195,1121528813467394217),(1197,1878060425020145732),(1198,14462706768234515324934),(1199,136901815623861),(1202,9076843046387410083975),(1203,21476155452),(1205,138553096519884),(1208,24763662384),(1211,1585329197751697440),(1212,193521630584924),(1213,162730942472230),(1215,1603349094557589572),(1217,1035947774888738918),(1218,3514697),(1222,74356280566225577106915463),(1224,186923755470930),(1225,3252230),(1229,180326685523976),(1232,9076816018191838306482),(1233,846777897297813668),(1234,180324605132841),(1237,1080968925809016990),(1238,125356539945014),(1243,9445872508950931685538),(1245,1477242806694625321),(1246,1031425482020004013),(1248,136901480063140),(1250,1783483732595425356),(1252,34156213124709237045723168),(1256,9445872497403912167588),(1257,981897982156013608),(1266,66525822763076),(1268,4095641104608263618604),(1272,34156213174254881468710950),(1276,1612350795918647366),(1277,1657386792527913008),(1278,1022572023941617020918951239719),(1279,9187586560124268249257),(1281,77380144799408473029337248),(1284,195720318345317),(1288,9445872497403912192181),(1289,841876607301413202392781570116),(1291,882795696649994373),(1293,1139548161390158012),(1296,846777897163235461),(1298,9445854489604888641720),(1299,1022420481855627428),(1301,124806919266468),(1302,8892371100950437871782),(1303,9076784491345179041942),(1307,1783483733065326668),(1308,1031425481885761669),(1310,9076626847213997645974),(1311,13577312605485356417069),(1312,37178380014216029816602668),(1314,8523251547150365401238),(1315,66528037625950),(1316,131951059410985),(1318,72846082459336082153635976),(1319,990895283188793477),(1322,1139540462862303355),(1323,136349106503689),(1324,126037453499358650271760452),(1325,9445854497301805334697),(1326,1130533264211607716),(1327,16913301573),(1328,3911173646276834435111),(1329,175929444540457),(1330,544961945942654984),(1331,1333157302144147492),(1332,1139540462862303411),(1333,12684566625),(1336,21475631152),(1337,1441214007192395808),(1338,8781650092566124806215),(1340,118209647992979),(1342,4021840617514677665836),(1343,18790662161),(1347,549492487162134560),(1348,6510305312),(1349,743160462191173640),(1350,186923487027268),(1351,193520556793888),(1352,210014908588079),(1354,508967237542289440),(1356,1026918033095172228),(1359,162730942472228),(1360,162738794266665),(1361,5030646713494869977243921834754168),(1365,180326685605929),(1367,508967237542346784),(1371,3137817),(1372,1603338098971279396),(1373,8120967216),(1374,74357830281905344559308966),(1375,3129451),(1376,1116996073828974756),(1377,10920657159013529616391),(1378,3088713),(1379,4132561614353581309996),(1382,4132561616003654074417),(1383,1720545485649223727),(1384,1639371844329504817),(1385,626473226597592430476898074769),(1388,4464589477637735579670),(1389,100066162040855),(1390,31133566403654604560826376),(1392,13209309965288424726560),(1394,1040457421158785193),(1395,1612345298024915023),(1396,66522601144328),(1398,1720571877619720230),(1399,1603336998922854436),(1400,1612345298225651719),(1401,66528037576796),(1402,14094897806459651350560),(1404,180326417072145),(1406,74357129229057803918368918),(1409,972895727079120967),(1410,53199193144132843315757192),(1411,1837526928593756238),(1412,175929444540433),(1413,25636487227),(1414,544996034964373574),(1415,9335043388883439181969),(1417,72845418376549429549342860),(1421,1819512527466668073),(1423,981902380337037398),(1425,72845455265533977341075596),(1430,186923151482948),(1431,860288145685758111),(1432,186931137445956),(1433,77379554481079565960872095),(1435,9150598490336890331256),(1436,7674638256168252850309),(1438,9445872508951535780027),(1439,950363987329343654),(1440,515036255277526834930159779856),(1441,12987985061900917964832),(1444,4665486585927598045062429685121126),(1445,99143944944950097314693188),(1447,66524144730119),(1450,13209345994085242626116),(1452,76473450434699699634307231),(1453,77379997225459182223335584),(1454,138555311210687),(1456,1139530566855147724),(1457,193520556818449),(1459,9445872513900143747292),(1460,544997681345667104),(1461,9335178533710396661980),(1462,175925014896672),(1463,1603411766250586180),(1465,8892375604550803300525),(1467,1044961022799651021),(1468,9335174032860353700024),(1470,52896666541324006669254792),(1471,609136019573626447386241253544),(1474,4132561614353581309989),(1475,180327490813969),(1476,1035925232349929606),(1479,1333122117302255623),(1482,999917878962077875),(1484,1720441585491435542),(1485,140754468692149),(1486,8302034753247350751377),(1489,135802035544228),(1490,3579082718850914066440),(1500,8191327264457945768071),(1501,9335137996365948010660),(1502,74357461301979076927676551),(1506,131951059927073),(1509,197366028582950),(1510,74357129229057803783684231),(1511,1153060607593439420),(1512,1130525566757953671),(1513,40878324964733532166222064296324644998),(1514,9335174032860353331369),(1515,3911142140323983663182),(1517,202317723713553),(1520,4169441595001659932753),(1522,1657386792661942313),(1524,495449291633590304),(1525,8892253978219376681096),(1526,210014305001551),(1532,9335137994716412084412),(1533,7932955736241568268438),(1534,9335174032860353724600),(1538,9076811514592278274198),(1539,103366375415977),(1541,8264965591174996852832),(1554,139102583701558),(1555,77380403053828803833544864),(1556,1396149423549374502),(1557,175925887311889),(1560,1026938374059728982),(1563,160535408943141),(1565,1139548160517742780),(1566,9445818456959444689056),(1567,1657386790648406055),(1568,911158025127178101262171881548),(1572,1585320401457225760),(1574,1139547611097129129),(1575,459392453443903494),(1576,13909308957866978517030),(1578,1139543212379906212),(1581,1657386792662081584),(1582,1008926177124515936),(1588,75264524615086170844102863),(1589,13503521126143398363185),(1590,477431043759579142),(1591,32040113316021722717470764),(1598,9076870068535266394247),(1599,163),(1600,27716862011),(1602,1657386792192319536),(1603,1265570875697807428),(1607,9187491980683735875782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689107 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c09381e30139 0x1cdc34380b1036a 0x1dbc1848985011e 0x48c06b846f0736) (w 0x23e2d687350dc2 0x11b404783df0659 0x2614091830901ae 0x23e2d687350dc2)) (q (w 0x1cac31188890981 0x115c63440b18e6e 0x36e211804281af 0x274a072c075064d) (w 0x10a076c41908be 0x257c02140f784c2 0x14bc548855681ff 0x4ce16780428237))) (q (q (w 0x10a09ac1490085 0x9cc021413784de 0x4fe42c80428273 0x10a0a4c85b0085) (w 0x9dc021415184ea 0x53e0a7804282a7 0x10a0acc29d0085 0xb24021415b84be)) (q (w 0x57e165804282bb 0x10a0abc1570085 0xb4c021416784da 0x60e469804282ef) (w 0x10a0c8c9a30085 0x2704021419d8bb2 0x6de51080428353 0x10a0dcca130085)))) (q (q (q (w 0x1ebc021415582aa 0x70e51e80428377 0x10a0eeca390085 0x28ac02141e3944e) (w 0x7c653c804283db 0x10a0feca590085 0x1cec02142139012 0x89e5608042842f)) (q (w 0x10a114c61d0085 0x24ec021422f93a2 0x956481804284a7 0x10a12cca110085) (w 0x26f4021425d9692 0x9864a0804284bf 0x10a133cc070085 0x2e6c021426b9066))) (q (q (w 0x9be450804284db 0x10a138c6530085 0x2b940214273948a 0x9de468804284eb) (w 0x10a147c8bf0085 0x23ac02142979746 0x5e60bc8042853b 0x10a0ffc1ff0085)) (q (w 0xe3c021429f9242 0x7860f080428543 0x10a151c8e10085 0x2dcc02142a98aba) (w 0x17e02f80428557 0x10a0c6c18d0085 0x3e402142af863a 0xa96152804281f3))))) (q (q (q (q (w 0x10a086c10d0085 0x38402142b58a7e 0x2fc05c86e28087 0x3c004844681c3) (w 0x56c0ae81508573 0x85410f809c857b 0x129a15fc0a3025a 0x4a461e41ed83da)) (q (w 0xb0e06a841a8583 0x2aa164c02302c5 0xb2e030815902ee 0xb3e20084730809) (w 0x3212063c3c3018d 0x2c2c52042d38476 0xe7c1d3888910f6 0x21a43768231046e))) (q (q (w 0x122c17e8a090c4a 0x2f2c40c42d58a52 0xb6e0ba82d78aee 0x2aba0bac16d02e9) (w 0x1fb2092c23f024a 0x2632059cadb0166 0x4ac23f40418082 0x185a16ec7510736)) (q (w 0x55c0a842e98056 0x16b45628af885db 0xc2e1d68be88603 0xc2a029c40700a5) (w 0x6cc2a8430b8246 0x14a418541b3846e 0x17ec02982648617 0x1f4408a87510a8a)))) (q (q (q (w 0x1d2c34387c3148e 0x14e05087d311aa 0x14e029830b0f89 0x1f4c132c5f9111d) (w 0x1cbc2d487d10617 0x19da18ec0530f9e 0x1c2c4f4432b82ee 0x48c5478c490656)) (q (w 0x67c28786dd0d02 0x9943e8831d0e8a 0xcae02987cf0fa6 0xcac3e282e305c1) (w 0xc743a287d30a1e 0x1f22029c0530f9e 0xb462742e18046 0x22241a886ef10fe))) (q (q (w 0x2c3e885a50e56 0xb84016c7bf0f92 0x2952170c0530f9e 0x11bc59180e3109e) (w 0x2d8c091875108da 0x22243c587c508c6 0x16a439a86e10e56 0xb8e3e4800b0fa2)) (q (w 0x130c026821b136d 0x123c2698b770bfa 0x6b409382e2863b 0x10345b1876f0ea2) (w 0xcfc5bb831d0f8a 0x8439a83050dc2 0xd7c42385a9003e 0x1e2c10c850f18aa)))))) (q (q (q (q (q (w 0x134c00587d1091e 0x1f4c02987c905c2 0x7bc62d850880a7 0xd3c32e8a7d0e06) (w 0x128c2528021060a 0x2d2a10cc4910a02 0x1cd44c284ad07c6 0xd3c331868b05ee)) (q (w 0x128c62a8021060a 0x86416687cf0a1e 0x1ccc38d87cb088a 0x123c00587d10b52) (w 0xb86029844b0fa6 0xbdc1708467014d 0xb343e7850f0946 0x229c444871b0432))) (q (q (w 0x112c396872b0e66 0x14c3e585a9088a 0x123c3e985270fa2 0x10340d640a78016) (w 0x1e2c25184a50042 0x14c3b7848f0882 0x1efa10cc00b08ca 0x95c0f286a904fa)) (q (w 0x274c21485cf0126 0x188c10c851d0a36 0x5942d4876f0e6e 0x29c26384c90632) (w 0x1674247878b0fa6 0x274a049c00b0fa2 0x1674247851b035e 0x169439b86230fa6)))) (q (q (q (w 0x5943df800b0fa2 0x131c18c84c90046 0x2d02053c59d091e 0xca419683b1008e) (w 0x1f3c2d58735130a 0x63c1d78215043e 0x132463e800b0fa2 0xecc01184c70612)) (q (w 0x129417b801f0042 0x167424780a70946 0x5c0d987ce8043 0x171c057827d16d6) (w 0x1f2c2f98b990aee 0x1cdc3118687091e 0x222458587330e36 0x1f443df85a90e56))) (q (q (w 0x24c3e2859d0016 0x1f4c01180210a4e 0xaa40d6876e802f 0xc641f987d30852) (w 0x149c12b816509a2 0x2b45cc827f0506 0x123c02984410f16 0x222439b86230b3a)) (q (w 0x2c3e885ad0e56 0x1342010c0230f7e 0x46415d8225043a 0x4ac15a831f00ea) (w 0x4543e2876f0ea2 0x14c22087cb040a 0x1f3c2ce848f095a 0x16b439b868709a6))))) (q (q (q (q (w 0x1efc00587d1002e 0x5e3e980230042 0x12e2010c68b1695 0x196c58380938246) (w 0x25c462d40a78f96 0x14a4053823703ea 0x232411b8a70814f 0x22242f98575050a)) (q (w 0x1c5c38a8687114e 0x1f2c053854f0e42 0x29e1d687c90a52 0x29a0c7c1230975) (w 0x7520d6c4450896 0x1b3c2ab854f03de 0x1f2c1ab8451074e 0x1ccc38d852907c6))) (q (q (w 0x10542f941af8b4a 0x1cac444805303eb 0x1f2429487d10b4a 0x7d40d74205802e) (w 0x222402981ad0a52 0x1f243e885a50e56 0x140425141af802e 0xe7c17b84890a9e)) (q (w 0x1c6c0d784f915ce 0x1cd439988f3130a 0x1f4427585a50e56 0x1f24294854500a6) (w 0xb4419141af802e 0xfe2cc8407007e 0x2f6c3a8812b1249 0xfc4e983f90e2a)))) (q (q (q (w 0x11041b9837b0ede 0x7d620387c90a52 0x103c23f86090201 0x11043b784510256) (w 0x75436787c507c6 0x155c2a7875103de 0x1f1420387cb17b6 0x120416289668203)) (q (w 0x1f4c2e385fb0bd2 0x1c8434385290be6 0x75620387151112 0x4043a8839b1739) (w 0x101c0fa81d517b6 0x11040d687c5035e 0x5c3e4852900a6 0xee401f89d28203))) (q (q (w 0x2f6c3a88b9d077e 0x1c6c2d287d1080e 0x2c2c3a287470e5e 0x31020d6c7c90a52) (w 0x1d2438d86e1031e 0x11142258b0b0e8e 0x11040d687c5075a 0x17020c7c7c90a52)) (q (w 0x20620d6c5290462 0x1f2208dc11b187e 0x14a408d41af835a 0x1c6c395888911e6) (w 0x8141ab411b8e66 0x169408d8377074e 0x1f241f187cb0fa2 0x12440c78101035e))))))) (q (q (q (q (q (q (w 0x155a08dc053002e 0x7541188bdb05ba 0x11043b7811b080e 0x6bc3e287c90a52) (w 0x5c248818f0202 0xe94194401780a6 0x1b343cb410185f2 0x103404783fa8237)) (q (w 0x162c2c084650fa2 0x29ac2f5418f8882 0xc2c02987d1031e 0x14e00b87cf0a1e) (w 0x14c3e2817717f1 0x5e3e980170f9e 0x14e548820b1031 0x16641ff808307f5))) (q (q (w 0x5e00b81f88107 0xfa078c06901e1 0x1f4a01fc00b068a 0x6be00b818f887a) (w 0x111458581ad014d 0x2c3e488d50a52 0x222439785a50fa2 0x2e52053c6d90dba)) (q (w 0x1ab41088151011e 0x1dbc0f880ed1772 0x5dc05087c3081a 0x274c0d787c50fa2) (w 0x1f4c00b8437087e 0x222422588d4811f 0x1f3c4bb86d9014e 0x2c3e480170856)))) (q (q (q (w 0x6bc3e2808f0246 0x29e0bb819a802f 0x5e3e9808f002e 0x2322047c1230e15) (w 0x111422583a9016e 0x235438d8ae11616 0x1b7c34388f31112 0x122c3e586e50db2)) (q (w 0x2de29480170f8e 0x11642a181d7161d 0x1d443c5802d0ede 0x1cd44c282fd170e) (w 0x5c3e385ad031e 0x3b600b81fe805b 0x3d6396886701e9 0x10443e288d50059))) (q (q (w 0x229c17e8b2d151a 0x1f4c39588890e5a 0xb600b87c70b5a 0x8c41a88abb06ad) (w 0x3d20c7c5030642 0x22240c7825b07a2 0x16b4399871b0e56 0x131c184899a831f)) (q (w 0x125c07a84890442 0x1cd44c2872d10ce 0x86331802081eb 0x167407a85030a8e) (w 0x2c2c43d85270f92 0xf8c3e5818f0b96 0x1cd44c2872b1112 0x3d600b87c70b5a))))) (q (q (q (q (w 0x3f42ac83ad17c1 0x1ccc38d8505046e 0x13e42fb418f8b5a 0xb40c780f50a5a) (w 0x15142d184ed05fa 0x1cd44c2872b1112 0x1f2c00b87c70b5a 0x1b6c43380b6805b)) (q (w 0x4dc0a08ab8816f 0x20c3a185bb10ce 0x162c2c685c70be6 0x10ac22085ed0bd6) (w 0x140405b897908de 0x48c0bb852910d2 0x122c17e83ad0fa6 0x5c00587c70f92))) (q (q (w 0x1f4a041c02d0fa2 0x20c3e284070052 0x151400584e90b32 0xb601687d1002e) (w 0x18dc198802b06c1 0x17aa041c4cb0202 0x2de2e3857316de 0x1a2c2b980e31695)) (q (w 0x2b1c3318a09092e 0x20c0ef40f5885e 0x256c2358493158e 0x20e4538a8d10ce) (w 0x10ac07a80b709fd 0x229c54688670106 0x13fc07180208107 0x3f42b9842f0043)))) (q (q (q (w 0x22244338a09092e 0x2a3439a89850e56 0x38e2d6872d114e 0x82041c1f30105) (w 0x2ae41b68aef0ae6 0x5dc07180830936 0x22244c286e1151a 0x1cac39a88a710ce)) (q (w 0xf8c3e585ad0e5a 0xb400b87c705fa 0x12f43df40218fa6 0x5dc09180ff0976) (w 0x1ae43708b55151a 0x1bb4379863511e6 0xbf43e5849b0dea 0x5c3e3848b0fa6))) (q (q (w 0x843e8800b0f92 0x143425d83388107 0x1bd437986350dc2 0x179c2c6815081c7) (w 0x2a240718a090a02 0x6741b987bf0246 0x8a40bb826d13a6 0xb43e785f90f96)) (q (w 0x1f2400b87c70fa6 0x50401087d10016 0x2ae2041c08301c7 0x20c34a886701c6) (w 0x843e8800b0f92 0x8600b87c705fa 0x1344202828b054d 0x162c4e9853908ae)))))) (q (q (q (q (q (w 0x11d41368259136e 0x10f412a81770612 0x132c3e989e50bfa 0x16743e885ad0e5a) (w 0x1f1c17e878b0016 0x1f1401687cf002e 0x9c2041c34f0042 0xd6c3e9836d0282)) (q (w 0xbf42d683cd0e5a 0xb43e780170f8e 0x280a071c0210f8a 0xfc20389d311f2) (w 0x1f2407187d10bfe 0x1f1401687cf0106 0x262041c34f0042 0x17fc22c81290582))) (q (q (w 0x101c01f802d0f9e 0x2663b780210f8a 0x29fc578861509f9 0x4b407687d281c7) (w 0x843e280e30ea2 0x1cac47987370c6a 0x1cb44338ab903e6 0x1f4417e83cd0b5a)) (q (w 0x26600b87c70132 0xf3c19c863f03bd 0xdd44cd40e38af2 0x38c07380ed8662) (w 0x15e43d5849703e6 0x5c3e382fd0f96 0x261439688670106 0x2c3e885ad0e6a)))) (q (q (q (w 0x1f4a041c0990f92 0xb43e7814104e2 0x17b2071c0210f8a 0x1f4c073c5fd02ee) (w 0x10ac071849f0a02 0x1f1c17e808307c2 0x1f1401687cf002e 0x1cb443388a70042)) (q (w 0x1f2400587d10b5a 0x113200bc1f90132 0x2c4c1402188b6 0x2d6c2f6402d8e7a) (w 0x1cfc3d540838872 0x4dc40d814110f6 0x16042c685c717aa 0x1a9c24580491436))) (q (q (w 0x266213800b03f6 0xbf40fe88ed0371 0x732071c867114e 0x2dc2fa84410382) (w 0x1cb443382fd087a 0x102c2d5872b1112 0x26604c8427014a 0x91c5b085cf15a5)) (q (w 0x187c05b85f50882 0x1d640e6812b087a 0x1cdc343840b022a 0x1cac444872d10ce) (w 0xbf440d80a50b4a 0x17ec2fe8049084e 0x1a9a04cc1770132 0x29432c800b05be))))) (q (q (q (q (w 0x5a07ac099002e 0x3f602480990cb2 0x1edc2d980a30155 0x1e9a080c15900c2) (w 0x2032080c101021a 0x43600b805900ae 0x3140c382d917f5 0x23cc444807c830f)) (q (w 0xba4194407d8a52 0x2bc1b0418f8662 0x3fe0bb80fe833b 0x17e425285890bcd) (w 0x6b60bb850f09be 0x6b407a41af9862 0x33c36541ad8b46 0x191c40c82eb0392))) (q (q (w 0x14a403e81750cfa 0x2c40a881b0476 0x137c07a4175832e 0x168c07a41b98b46) (w 0x13459e831481eb 0x6b41db81770716 0x1e6c07a8265010a 0x2c0cb81b90bf2)) (q (w 0x5c0bc8098809b 0x41a026c5f9009a 0x21602687ed0bf2 0x5c04284df0cb1) (w 0x13602687ed189a 0x2042017c02f0c4d 0x2160cb804d035e 0x2140cd81670f01)))) (q (q (q (w 0x216026881102c6 0x13942fc81fb1449 0x1360268085002e 0x5d2042c92909dd) (w 0x5c07f87ed02da 0x266026800b102a 0x2c40a88170125 0x10ac408804d1036)) (q (w 0x38a049c183087a 0x204c43d874302ee 0x24c2c085c714b6 0x13440d800b102a) (w 0x17ca049c09903f6 0x99c3f640e3918a 0x17dc5858c6e81eb 0x19f43a583a90366))) (q (q (w 0x19bc43886230e36 0x62c12b881304fe 0xa840a980ab0412 0x205440d8529102e) (w 0x204407a81fb0016 0x24c02680990bf6 0x1c5c1d488c881ff 0xd642278867046e)) (q (w 0x23d45858bed0642 0x1d62083c48b0a52 0x1bec08a89f911b6 0x6dc18241678d0e) (w 0xa740f18947094e 0x5d60fd84e30316 0x1d2c3a2817d02cd 0x53c07b81070222)))))))) (q (q (q (q (q (q (q (w 0x54c05582090282 0x2cc0ba88130542 0x3d413c80ff015a 0x206c0058815102e) (w 0x204404c81fb009a 0x1360bb80930bf6 0x1ea204cc3b107e9 0x1ddc5ac8b1f077a)) (q (w 0x1342fe8b670b9e 0x5a059c417087a 0x62c00b40f5838a 0x3fe4ff801681ef) (w 0x41e22f845d18b9 0x18ea088c3550669 0x48c3bc416780f2 0x1d64000876682eb))) (q (q (w 0x66e2cd81ba82f3 0x16840d6c05b0215 0x6e60008658835f 0x18c0db810501dd) (w 0x5c0a0820281df 0x25241c988010322 0x59459780a3027e 0x1c1415281490386)) (q (w 0x6b4061845903e2 0x4160308909035e 0x20a20c8c1230eb5 0x1cac411824d00fa) (w 0x1bac2d48263100e 0x2cbc09f80690246 0x1c14152814902ca 0x1842d080c303e2)))) (q (q (q (w 0x47c0c88175023a 0x440841ad820a 0x4140d68123035f 0x48c0cd882a820b) (w 0x2df414941ad820a 0x18c59780a30032 0x166c0aa80ab0272 0x48c3cf882b1816)) (q (w 0x5d408f8191035a 0x66082811d00c2 0x18c59c85dd00e5 0x31c20d407380f2) (w 0x2fc0bd821500e6 0x25a063c0790172 0x4040ee8063042e 0x166c08787a7166e))) (q (q (w 0x31c1498b3f0b02 0x1e603082d900f2 0x16545b08b5d16fd 0xbd4005859b12ae) (w 0x106c179833d0686 0x28c07787a70692 0x2e405f80c300c2 0x2aa03cc0790e46)) (q (w 0x5dc002409780c2 0x6403c8785012e 0x1af203cc105023a 0x7740d4875d0282) (w 0x2c3ac80150ebe 0x1d9c06180bf0172 0x2b403c811f119e 0x1d9a03cc10500c2))))) (q (q (q (q (w 0x1e4082811f0336 0x2e603c819a812f 0x28c09f82771019 0x31e3db82d9165e) (w 0x2e2441380731019 0xa4408085850326 0x1ce063814904e6 0xa440d082bf051d)) (q (w 0x2a6409b40c78292 0x28c12f89530ce6 0x2cdc06382d9165e 0x1cc00180750116) (w 0x25c05c87850f6e 0x184082801900f2 0x59c08c4003823a 0x39a00cc0c317f6))) (q (q (w 0x62039c43d0a2e 0x12440d876508b2 0x1e60dc80a48033 0x55c2c484eb0bad) (w 0x1cc0ff852b0046 0x1c40ac811d03ae 0x19da045c43d0006 0x2c7c395851b1112)) (q (w 0x110422a80010b52 0x294111836b0a52 0x5dc597843d02f2 0x2cbc0c4831b017e) (w 0x62400c807900c2 0x66597801700c2 0x89c079801d0585 0x7621e817701f2)))) (q (q (q (w 0x6422c8187025d 0x66030801d017e 0x3c17884590725 0x14540048b610026) (w 0x39c5ac858b0b9e 0x474045801904de 0x47c001807102b2 0x150a00ccc7f087a)) (q (w 0x10d406c808101e2 0xaca00ec4590186 0x2c4c03a805d016a 0x93409986f9013e) (w 0x11642a180690786 0x47c00c87bb0ed2 0x1760018159023a 0x44a03cc0d501e5))) (q (q (w 0x42a040c1170512 0x7202ec05d0032 0x1154613808100ea 0x102a00ec07101b2) (w 0xac401a83bf1666 0x31fc0388317003a 0x150c0fb8226803b 0x3ac074840b0136)) (q (w 0x841dc8081090a 0x47400e845b00f6 0x1743008c7f02b2 0x1da400180710032) (w 0x89a00cc11f0032 0x7600b80d11516 0x8ec010c82d02ee 0x20ac0ac80171052)))))) (q (q (q (q (q (w 0x48c00180710032 0xacc18380ba806b 0x1760bb843f00d6 0x41c62e86550a85) (w 0x1763cf894500ba 0x6441581590041 0x86091800300e2 0x51c4118b8f0c29)) (q (w 0x20b402e84910046 0x67c58d86130c6e 0x1cdc39586511112 0x8cc41681e90b5a) (w 0x5c08e8021045a 0x209408f819102b2 0xc03880191056 0x2c3a010c0350246))) (q (q (w 0x9345898c5d087e 0x25142a181d700d2 0x1104416879f03d2 0x47c0c880350042) (w 0x660918019023a 0xae2010c141044d 0x17f4229845711ba 0x8ec00e4035850e)) (q (w 0x1243bb80350f06 0x1e14467878702ee 0x1c400b801902ea 0x2a7a001c00302b2) (w 0x194400b823b0042 0x1694484873702b2 0x10f430484070f0a 0x66096878702ee)))) (q (q (q (w 0x1040ac89ab0139 0x24243b6803d0072 0x301406e840508f2 0x114c47e826d07a6) (w 0xacc0a285a100c2 0x1e1c0bb843d025a 0xae403580f8803b 0x15140968019003a)) (q (w 0x22dc3c240198f0e 0x1d3411f890900e2 0x5a00cc0030032 0x298c00b401d8596) (w 0x16b439b86870596 0x14a40018a948043 0x1e1400e800b0efa 0x1e1c00c87790042))) (q (q (w 0x1de200cc787039a 0x1240b18777084a 0x1c46268b79002e 0x78412840218b36) (w 0x9ac039826d04e2 0xe62fe8177087a 0x5045c786270c99 0x18d400b8177044e)) (q (w 0x1242d687370ca2 0x1de4164877d0f0a 0x12400182790072 0x643c18021002e) (w 0x663c382cb0f0e 0x26ec209803103a5 0x9d461b801700aa 0x2d2c17b89ad05fa))))) (q (q (q (q (w 0x1fcc31f86450d1a 0x14b42948b07138a 0xeb43fa82cd0ab2 0x86216842f0002) (w 0x62c10880c909d5 0xbdc4d68a5d0946 0xc62f5858b0b12 0x151401885010041)) (q (w 0x10ac3fd80010fda 0x3445a189328043 0x7c4010891d0096 0x1b8438d81770ee6) (w 0x1cd43998651130a 0x10b43fe85a50e6e 0x1fd42068af3085e 0x1fec00087ed08ca))) (q (q (w 0x10fc21b89508043 0xe663f82ee8063 0x2f5201ec13d0da5 0x58c375404183f6) (w 0x10400b80a1084a 0xcf41a48b610b32 0x106c369803d0686 0x101c5e98c8e8097)) (q (w 0x12c03881630dd6 0x106c2cc8041002e 0xd245b082f305e2 0xf41a1833d0da6) (w 0x4401e40418142 0xf622f8bb88023 0x41a025c0c301c1 0x47c0c8405d88b2)))) (q (q (q (w 0x1e003808c80e7 0xf9a029c20d00a5 0x139400b40818892 0x23612480168117) (w 0x5a04bc24b002d 0x4d400b40a58296 0x2e62718016816b 0x5a05fc4e1002d)) (q (w 0x136c00b40c789ae 0x34612780168193 0x5a06ac245002d 0x16400b40dd8486) (w 0x15e02b801680b3 0x5a070c14f002d 0x5f400b40e782b2 0x3ae0bf801681d3))) (q (q (w 0x5a077c185002d 0x60400b40f1829a 0x4160fd80168203 0x5a083c1bd002d) (w 0x65c0c94017837e 0x4be0cb8160822f 0x13a209ac197054d 0xf740ca413d832e)) (q (w 0x1674374848b0332 0x2bc0cf8441080a 0x2b3c56c8675015a 0x48c17582e7011e) (w 0xd245b082f305e2 0x1b24008833d0686 0x1aac369804902c6 0x1cb439b86230d0e))))))) (q (q (q (q (q (q (w 0x20342d4872b1112 0x7ac56c408f8082 0x10142c0826e828b 0x116417982f1015a) (w 0x23c375841b0eda 0xcf41a1834916c2 0xb9a0a3c6d30022 0x520a2c8b7028a)) (q (w 0x51c0a2811f050e 0x1cdc343876d08b2 0x1aac04786eb0b52 0xd0c1a48b610836) (w 0x20343698011067a 0xe4c3b640158082 0xd0c1a48b6105e2 0x1b4c00882f3067a))) (q (q (w 0x222448a80150dce 0x16842ca85a90e56 0xcf41a1834916c2 0xbd400a86e700c2) (w 0x2034369801105e6 0x5041a040158082 0x16ac39b86510952 0x203442386e9017e)) (q (w 0x106c28784a309be 0x5436982f50072 0x12c1f583928083 0x104373876d0b42) (w 0x5428784a309be 0xbc420d803905ea 0xd245b0804905e6 0x1b4c008833d0686)))) (q (q (q (w 0x5607b84a68023 0x4b45264039817e 0x27a020c06301a2 0x196032808d00b2) (w 0x23e424800b1075 0x25e04b80d503c9 0x26a06ac40701ad 0x20a2019c09f0066)) (q (w 0x2c0c1fc409b96d2 0xcda06bc88911aa 0x29f206fc0df0882 0x3dc1304147874e) (w 0x52e1a58b1a8293 0x2e120a6c08b17f9 0x122c5048ab916aa 0x79405a80f4829f))) (q (q (w 0x2af201bc0e9006e 0x1ee205ac0c901d6 0x25c2518bbb0986 0x231c5b382b70b12) (w 0x32605f850f18fe 0x3a62878023055d 0x4201bc037020d 0x26009800f0012)) (q (w 0x3e28e80f10949 0x168c3f780210ff1 0x40406282a48027 0xc4419c402181ce) (w 0x95c0708150818b 0x2b4060827f0022 0x2f4400840f183e2 0x55618d88428203))))) (q (q (q (q (w 0x27403580770561 0xee415840338066 0x2203bc033077e 0x2cc07e415980f6) (w 0x12942c8815082c3 0x81c1b183c482cf 0x1a6034809f012a 0x22da09bc15b026d)) (q (w 0xe8c19c848d010e 0x48c2d487370c6a 0x30422140878756 0x3be18f80ef00ae) (w 0x15442a7822b1015 0x45e10f811682eb 0xbb20bcca4f02a1 0x7dc33941338266))) (q (q (w 0x5f60ad89a082f7 0x5dc0ab851d04d1 0x33431b81d282af 0xec08b417f833a) (w 0x45e0608bcc8077 0x106a0c0c0510cbd 0x5a0c2c05700b2 0x2720c3c0f7017e)) (q (w 0x2760938beb02b2 0x2fac04e83bb0011 0x87415d409d81a2 0x1be422f83e481a3) (w 0x49c06183bb00f6 0x31b4598415998fe 0xc342b98b0c8313 0x10120c5c3db0a62)))) (q (q (q (w 0x62618483130312 0x2720c8c44b041d 0x14c45f4409d824e 0x16fa0c9c44b073a) (w 0xefc00441958172 0x9c00441978772 0x17f422c81290582 0x6660318010804f)) (q (w 0x614096809500ee 0x27c03580088337 0x6140968b370336 0x66e02b8010813f) (w 0x38a06ec0dd1609 0x2adc58540e38a52 0x6862948be8833b 0x10120d6c59d1779))) (q (q (w 0x3642c08113036a 0x220dbc3d3021e 0x6e62d08159145e 0xe4c2c9803b17f5) (w 0x31fc0f2403b836a 0x6f663f884e836b 0x2442051cc7f0145 0x31fc59741bf98fe)) (q (w 0x25e63f80968383 0x32201bcc7f006d 0x462064c43d0bfa 0xbfc0da403b8076) (w 0x1a208cc0dd037a 0x4640de808d014a 0xea034c06301ba 0x14c0d3403b8186)))))) (q (q (q (q (q (w 0x13dc071405382d2 0x28440e408d89e2 0x8fc04f8766814b 0x4204fc8510456) (w 0x27452b40e380b2 0x43404e4119808e 0x19603281b4837b 0x66a0e1c04d103d)) (q (w 0x2743b4419b80b2 0x28fa028c04700a2 0x30c35041c583d6 0x7362ce86188393) (w 0x11441d3818f0dad 0x229c27c888706ae 0x63e39a89850e5a 0x9a0b0c161103d))) (q (q (w 0x75621e8027928a 0xbe069802f0659 0xea069c1551045 0x704192403b88b2) (w 0x14cc0b48aec82ab 0x75e059881a82d3 0x16b205ec0bd0021 0x6d206fc16d01be)) (q (w 0x2b406b41df82fa 0x35e294872b0162 0x2cf207fc10501fd 0x4140ca41e182be) (w 0x143c0bb8166832b 0x177c0b682d682cf 0x123458341e38a52 0x61c1cd804708e2)))) (q (q (q (w 0x2bd429381650ade 0x19d41568b0b1852 0x8ac44981eb0c06 0xbac55f82e702ce) (w 0x2fc07b812308ca 0x1cdc31a86230d0e 0x1cd4370872b1112 0x3dc0b341e58b52)) (q (w 0x7943fe81ef817e 0x16a4040873483cb 0x17aa040c90b0fea 0x2bd463541f58546) (w 0x52c1568b0b02da 0x2afc17582e71636 0x18540fbc7110246 0x18d444486e10c36))) (q (q (w 0x1cac39a86870c46 0x151409185a90e6e 0x7d446341f983ca 0x1ff40fdc1770a1e) (w 0x45c01841ff8856 0x8442c98a690022 0x5dc0a9828f0156 0x11040f887fd0a1e)) (q (w 0x1cd437081ff08da 0x7e43f685a90ee6 0x20409181e5026a 0x2060bb822e8063) (w 0x10bc33a88b3033d 0x1984120411783d6 0x21c30b86150742 0x7ac057811708e2))))) (q (q (q (q (w 0x2a3c0a282e71126 0x1a1c0918abf05d6 0x1cac44487370c46 0x21e2d487350dc2) (w 0x48c175823b03ed 0x21c30d8615022f 0x188c31a88890dc2 0x1cdc39587350d0e)) (q (w 0xc400981230b52 0x1a4008403188ca 0x51654784bc80d3 0x3dc05f816710a9) (w 0x7d42f6416790a2 0x10ac0fd885483cb 0x2224342811683eb 0x72c315863310e2))) (q (q (w 0x11b423584bb028a 0x19c51b41178246 0x185458d8993033e 0x222449482eb0c36) (w 0x1b6436e86870c6a 0x4d40fa81170dca 0x59c42888490246 0x2152033c0310ff6)) (q (w 0x1194303842b0102 0x2224370820082cf 0x63433e8685004a 0x8ec09a82eb1512) (w 0xc403388490246 0x7de018878483eb 0x181c2f180f11545 0x21540bb80a1103a)))) (q (q (q (w 0x5442c3858d0b26 0x59c4bc86e50c46 0x15143fd817703ee 0x21542328067081a) (w 0x7d2033c03101ee 0xc4033885502ee 0x23240b28c288063 0x8ac56781eb020e)) (q (w 0x22243428a7105ce 0x1434315863310e2 0x19e091842f160e 0x7b2083c15d026d) (w 0xdc07a80110036 0x3dc0f88107012e 0x3d61628152806f 0x4143c080370f0d))) (q (q (w 0xde05081c309be 0x199c28688730295 0x41e091842f160e 0x45c372865102fd) (w 0x64c28c890f020e 0x154421884d02da 0x124405381231512 0x1ff201bc0370016)) (q (w 0xde0188037014e 0x1b8409bc4bb0289 0x48c34086850c5e 0x51407a82e6828b) (w 0x48c07b81050326 0x19d43118c2881eb 0x51408b82e70dca 0x64c1168233020e))))))))) (q (q (q (q (q (q (q (q (w 0x15409189191512 0x20fc42280f502da 0xdc01887f90016 0x3d60b6807c806f) (w 0x41e07b810502a5 0x8ec2ef85771179 0x2fb40d5411782da 0x1a14444862f0dc2)) (q (w 0xbac544867d0d02 0x18120a5c23b0246 0x16fc2a2846502ee 0x41405c8107052e) (w 0xdc01880b981ee 0xdc091811702bb 0x23c0a580b8822f 0xdc01885a3022e))) (q (q (w 0x1c641ef8084811f 0x48c2f282d31392 0x1fcc0ae823b075a 0x23c01b80310016) (w 0xde06f882a8063 0x149c2f9817714a9 0x21628780e90206 0x10c15785390369)) (q (w 0x4405482fa811f 0x28c0ad817901e6 0x28b455e831f036a 0x16742698043091e) (w 0x2a60bf82828147 0x188c24881ef02da 0x20b42d487370ca2 0x2205cc0311052)))) (q (q (q (w 0x17440be85eb06ce 0x1674423808f02be 0x20b4408850f06be 0x208c24780310142) (w 0x2e601888290172 0x2e441580a71059 0x29d2053c0311052 0x6d41db853b00fe)) (q (w 0xaf40288009065a 0x129408782f70a22 0x160c2c289230556 0x9ac05f80f70b02) (w 0x12c40e8866480ff 0x15cc0ec40b98a62 0xa6c05c85f30bee 0x9ec53f40b9957e))) (q (q (w 0xf741da85c90d4a 0xcb419782f918da 0xaf404b8187008e 0x12c425786170d62) (w 0x59407b80310a62 0x624259404782e6 0x2b42b985c915ce 0x11c5cc85f30bee)) (q (w 0x18d401881730172 0x1fc479872d114e 0x2afc39b878708b2 0x9ac1f1872b1112) (w 0x29c2d48735130a 0xf844438bd6808f 0x163c01c82f70662 0x2b9c0288309080a))))) (q (q (q (q (w 0x2b42bd81b7096e 0xa0c19b827d00de 0x1164094807f008e 0x12b4018826b0f0e) (w 0x1cb445387370c46 0x2afc39a898511e6 0x29c2d4872b1112 0x29c1c680c910aa)) (q (w 0x14440be896a8073 0x167405a830f036a 0x210c247804306be 0x29c06480f70072) (w 0x188c32880a88073 0x5b424885ad0e6e 0x10c13588548087 0x50409c4047871a))) (q (q (w 0x59413e81a504ae 0x1e1c02a81290146 0x1944311826b01a6 0xd92028c5a90e6e) (w 0xd7c0428051086a 0x16a4395888901a6 0xe3409a80470062 0x17f40f0808e80a3)) (q (w 0x14442088550a1e 0x29c01c838d008e 0x42c02480b28073 0x54201cc039014e) (w 0x164400a40478b0e 0x3dc07c8151003e 0x4a4429805182ee 0x1be05380390f06)))) (q (q (q (w 0x2f3c2c08afd0561 0x10f40c180830906 0x29a40a8407f82ee 0x20e0bb843d0a36) (w 0x19d41ee89fd1615 0x334173811b065a 0x9fc16783090196 0x95c2c9827d0276)) (q (w 0x222447986230e66 0x1a1c39a89850e56 0x11c0a885a90e6e 0x5dc4a280f100fe) (w 0x4a422c80f710a6 0x16a439b86230f06 0x11e01c8845014e 0x1fe2cc840701fd))) (q (q (w 0xe4053804710a2 0x2160a08152808f 0x214420385b510a5 0x11c3c184590086) (w 0x1ba021c039014e 0xe4021883f018e 0x29244b28076808f 0x84454f80110456)) (q (w 0x1be24781530282 0x4461d858b0359 0x1bc0a982110942 0x25140bb81f10252) (w 0x1164023813510a6 0x16a439b86510f06 0x20fc005859d10a2 0x10e01c80a70086)))))) (q (q (q (q (q (w 0xe402180a11035 0x10602c80408073 0xe43f7826b0ff1 0xe601c87fd0062) (w 0x18fc30b816f03a5 0x11e61287fc8087 0x17240d983c7028d 0x19f438a8be50aa2)) (q (w 0x3d429481310bbe 0x61403440598476 0x208c0f8812701de 0x20f406b87790eb6) (w 0x15142d185a9081a 0x41a034c0390062 0xc4034882b02ee 0x188c0bb821280d3))) (q (q (w 0x299445b87370282 0x208c005882b0b4a 0x124411d805500b2 0xc441680690072) (w 0x1be01881af00d3 0x3dc204829701fd 0xc4037882b020a 0x2c28f406f80d2)) (q (w 0x204403780011056 0xf82034c03100d2 0xbe4381854f09f6 0x5c44648613074e) (w 0x1f42ba85c9061a 0x1a1c0d9887b07f2 0x1c6c39688a70e6e 0x22242948b0b0e66)))) (q (q (q (w 0x1092037c5a70e56 0x2afc037407d820a 0x16b439588890922 0xdec0e3406f8072) (w 0x2bc2b985c90966 0x23cc5cc85f311aa 0x14a42d6872b1112 0x1bc01880d2811f)) (q (w 0x11440b981b0812f 0x27c280837313e2 0x20c0f88c3b0e7a 0xf8c2a28177128a) (w 0x171c46a852901ee 0x215443d85c90ae6 0xc401c88410f0a 0x20e04b806900fe))) (q (q (w 0x61400880e500ed 0x25140f882b301e2 0x4ac22c843d02ee 0x188c08a87670f0a) (w 0x2154041874b0d0e 0x1fc01c80970a8a 0x56c0a8407780d2 0x103c1ab4083836a)) (q (w 0xca400486ef074e 0x1324184831902ca 0xf8c293852d098e 0x2c2c0ed40978b3a) (w 0x96c04b81b30162 0x1cac44487370d0e 0x1ccc38d8735130a 0x16943958889157e))))) (q (q (q (q (w 0xda417b85010062 0x5401c80f7094a 0x25e03b848f018e 0xc6407581df0059) (w 0x167425684c70992 0x94c0758082805b 0x239c10d80168107 0x2154007802d0106)) (q (w 0x6c2ce807f012e 0x3dc2528369060a 0x5401c854500d2 0x3e03b848f018e) (w 0xe401881e301a5 0xa6442a4017801e 0x6b42c980aa805b 0x1de22c8039031a))) (q (q (w 0xb1454f81410425 0x188c328876305d6 0x8ec2d687370d0e 0x1da041c00f0072) (w 0x1e1403bc13502ee 0xb4034800b001e 0x3e00b80310106 0x42a00bc39f068d)) (q (w 0x68c063812900a2 0x3c034806f0eee 0x14600780a50002 0xa5c0ca85fb0215) (w 0x1a407b8051020a 0xb141094051801e 0x1a1c31181410ec6 0x8ec39b8a65116e)))) (q (q (q (w 0xe4007881d0b5a 0x292034c05100aa 0x1a600780690002 0x124408580590d4d) (w 0x3c02880690016 0x394019400f8072 0x65c15980110182 0x6144a28177087a)) (q (w 0xce095845903e2 0x14a45ed87550ffa 0x15142d587330e36 0x1fc3fd87730072) (w 0x14600780310fde 0xa041cd817d00c9 0x131c18483190652 0x4ac06e81750a4e))) (q (q (w 0x26418287550036 0x14041b482f7003e 0x123c06384a5002a 0x3dc02887f3039a) (w 0x1ccc38d8735130a 0x1fec3b980390b56 0x3c01887ef00fe 0xe9c0f98334802b)) (q (w 0x2c2c5f28a6513f6 0x1c6c29484910476 0xe444480530e66 0x194402a872b11e6) (w 0x6e00a85a90e6e 0x1fec20385b50ff9 0x1fbc3b984590036 0x1dca00dc031001e))))))) (q (q (q (q (q (q (w 0x1fcc005801500ee 0xc400787ef0036 0x3c023800f0ffa 0x3c0738148801f) (w 0x27ec0e28110802b 0x29cc5b68b0b0aae 0x1ccc34388890e36 0xc24887370e56)) (q (w 0x14a400a800f0476 0x12ec02183388037 0x2a3c00fc0550316 0x4240018491105a) (w 0x1cdc328827907c6 0x1cd4370872b1112 0xc600a800f0b52 0x7a01cc141171d))) (q (q (w 0x7e54780150922 0x5dc313803902a1 0x9e4018805515d2 0x1cdc32883e300c2) (w 0x3c00180150b52 0x189c0a08ac28063 0x154326817702a2 0x18d432880311086)) (q (w 0x18413c85a90e6e 0x3c00180150046 0x2c8c0df403187c6 0x55c1e0843f00d6) (w 0x30c28781b9024e 0x8ac11c8767001e 0x17c0aa4039802a 0xc030891902ca)))) (q (q (q (w 0x10e00a800f00aa 0x215420687850072 0xea018c03110a2 0x4cc00c81290382) (w 0x54007802300c2 0xc45b40318062 0xe600a823b001e 0x215411d80430f09)) (q (w 0x560188039002a 0xc606d825f0381 0x6400780710186 0x7a200ac00f002a) (w 0xc08581d7003e 0x194401188150212 0x1b8439588890e6e 0x3c13c85a90e6a))) (q (q (w 0xc200fc015103a 0x7a018c00f00e2 0x7e05080150386 0x205440e801b0b51) (w 0x7c00a800f0046 0x774025401b8142 0x5403087770062 0x284007801b00e2)) (q (w 0x44c06c809c801f 0x49c060807500ae 0x1cc0cd809c802b 0x132c3478b4a8037) (w 0xe0422886650da2 0xa6c05b85f50be6 0x7e17e88670856 0x251407780e30139))))) (q (q (q (q (w 0x1d540a787fd0fe6 0x7c44d683010976 0x2a3c3f887f90ee6 0x219c0b18123010e) (w 0x1b844c288f30e5a 0x3c2d4872b0e6a 0x2c2c258823c8047 0x19d44cd80ed1852)) (q (w 0x46c5a788930302 0x261434382eb05ce 0x2afc39b86230e6a 0xbf42d4872b1112) (w 0xa3200dc01b0063 0x6c09a8037003e 0x20b40f8894502ee 0x20a43bc840d05fa))) (q (q (w 0x229c01188210fde 0x1cd44c2872d10ce 0x16a43958889157e 0x21c009401b801e) (w 0x4e007854502c6 0x7c4c8818f10c5 0xbf441681770047 0x4c41087ef011e)) (q (w 0x22244c28abf0036 0x1cb43958735114e 0x24da009c00f0b52 0x2a1c23686db0aea) (w 0xde17e81208037 0xdc01cc1bd0ecd 0x1e140f889450232 0x14d201bc00f106e)))) (q (q (q (w 0x22240e78b0b1412 0x18b431582c710ce 0xb9c2868ad103d6 0x19e4383871105d6) (w 0x112c0e58145160e 0x21242178855006e 0x3c4288123106e 0xe40918ba4806f)) (q (w 0x7c442a89450232 0x1fec42880370f0a 0xde007883705fa 0xe6237889f033d) (w 0x5dc0c182b30201 0xf40cc80948077 0xe4220803b101e 0x1d9c33a810d024e))) (q (q (w 0x2c2411582370462 0x5140f882eb05ce 0x181c42a81910f0a 0x103401b8545075a) (w 0x20ac09187fb1092 0x3c009882b02c6 0x4409f81c08027 0x18406181f1052a)) (q (w 0xde01080e70b42 0x4c0b180398032 0xdc3bc403b801e 0x50c5338154807b) (w 0x10e03081e70466 0x1ac05d8179060d 0x5640938009087e 0x19d4615809b0eb6)))))) (q (q (q (q (q (w 0x1844168177128a 0x1de4021800f0006 0x22243288821033e 0x1a1c0018b6d0e56) (w 0x10e00785a90e6e 0x3c41089270391 0x42402184410ef2 0x4c01d803d04f2)) (q (w 0x58c01b87848077 0x3c009803b1056 0x20440b180868027 0xee0078013103a) (w 0x1fb40b1801d0215 0x3c00988110076 0x4407081528027 0xf600788388077))) (q (q (w 0x50428686c50f55 0x64c0338b070087 0x6c421884d0916 0x414005803d1512) (w 0x6e09180130116 0x6a40dd80e10179 0x862cc81050042 0x4c010801b0ff9)) (q (w 0x122c02180668037 0x10bc421884d0672 0x18b436d81368087 0xb9c162804783fa) (w 0xf417e884d028a 0x112c01e8043020a 0x22c082801b088a 0x48c3fe80130016)))) (q (q (q (w 0x4a00dc0130042 0x143200dc01b0386 0x2abc19c80c5033a 0x14a454481930a06) (w 0x210c429812305aa 0x2c007884d1072 0x6c0e180210ffa 0x6e00982990026)) (q (w 0x1140c2812701f5 0x2abc3bd875d0456 0x5dc01d8123024a 0x2c4178529053e) (w 0x4142cc814d106a 0x321c286403d801e 0xbf40918b07159a 0x2a240a282eb008e))) (q (q (w 0x122c42282fd0326 0x14040f240438246 0x1b62022c42b05aa 0x2444bb86751902) (w 0x2abc0468237008a 0x14a416d8171075a 0xf40bb81230086 0x6c0268599029a)) (q (w 0x24ca021c013020a 0x21a4222844b0a06 0x14a41d682fd0342 0x48c02181090ff2) (w 0x94010803d0916 0xa7c2cc814d0076 0x6c026810502ee 0x34422140258026))))) (q (q (q (q (w 0x22741c383890f9a 0x614093807504ba 0xbac060875f0456 0x6440a2877d022a) (w 0x1fcc41f8123075a 0x8400580251076 0xa7c2cc814d0076 0x6c026810502ee)) (q (w 0x29042f940258026 0x7f41b987431616 0x5c40f2842b001a 0xb6c28085030a0a) (w 0x5dc3f782fd05aa 0x14a441088250042 0x534414800b1046 0x9400781050b32))) (q (q (w 0x36009801b009a 0x86007801b82c6 0x4403182ff000d 0x164c0a84007824e) (w 0x8e402780ad080a 0xc9c47d40258eb6 0xeec03d80070182 0xc240408025024e)) (q (w 0x1b40a081f100ba 0x15417e8add0ef2 0x17e413682290012 0x1fbc0b6882d02ee) (w 0x208c414859900e2 0x8441080130016 0x2b72003c00f001a 0x5dc02a82fd010a)))) (q (q (q (w 0x4c0058823105a 0x3c00680211042 0x1fbc02d882c804b 0x1e0108007004a) (w 0x1c43bc80c30375 0x166400683530fde 0x844118821000e 0x1e00780130016)) (q (w 0x3c003801b1021 0x18e401340078142 0x1c3bd800f08ca 0x20e400788351026) (w 0x3c41c8049001e 0x8a406a8008801b 0x233a004c03f087a 0x1e1c0bb8031006a))) (q (q (w 0x42009c007001a 0x47c3b48041002a 0x1164006803103e2 0x4c0ea80070026) (w 0x31440444013800e 0x5b40b4827d0506 0x222447987370c46 0xbaa00ac5a70e56)) (q (w 0x2cb200dc11f0472 0x3b426585b10536 0x6c02a8aab05fa 0x229c4448985157e) (w 0x1cb439587350d0e 0x119400985a70e6e 0x1e1a009c00d000e 0x1dca010c7fd006e)))))))) (q (q (q (q (q (w 0x8400e802583aa 0xba010c013000e 0x1ff40018a5f00aa 0x1cd44c287370c6a) (w 0x62013c00f0b4e 0x84013802503aa 0x1a009c013000e 0xc2009c01302c2)) (q (w 0x1fe43c18033178a 0x214c006881b000e 0x4c429801d0026 0x5dc00f81fc8033) (w 0x1fe409a82fd002a 0x21142d1800708ca 0x261439588890e5a 0x214c00685a70e6a))) (q (q (w 0xba009c0190026 0x4c13c800305fa 0x1cdc31a801900aa 0x342d38735130a) (w 0xb40048784801b 0xb40ea800708ca 0x26006800708ca 0x17f400480931039)) (q (w 0x340038465005a 0x18340b6895c8013 0x243c14013834e 0x101c2da8004802b) (w 0x34428801508b2 0x26004881b000e 0xf8c05240018002 0x12000c0010012)))) (q (q (q (w 0x400783e301fa 0x3f2000c0070012 0xcc3bd4009801e 0x1c41c883d0eba) (w 0x3600780010a8a 0x38450b82350605 0x210c0c280ef0022 0x1e1c047845903e2)) (q (w 0x11943008769025a 0x408a8545000e 0x23c0694015801e 0x66000800708ca) (w 0x1cb445382c50045 0x222455f8735130a 0x400384650e56 0x313c141401f85fa))) (q (q (w 0x2794198802b019e 0x1cdc3118735130a 0x17ca010c2fd0b4e 0x842a5854d12fe) (w 0x7c3cb82e50462 0x5400c84ad05fa 0x1cb443387370d0e 0x342d3872b1112)) (q (w 0xcc3b9400d8002 0x1ff44d68b870eaa 0x169c39a8985001a 0x3c0008545000e) (w 0xb145508152801b 0x1cdc34386510ec6 0x56000823b0b5a 0x65c097807502f5))))) (q (q (q (q (w 0xacc4a281530022 0x4d400a401180f2 0xcc3c2400d801a 0x151408a80158ece) (w 0x40038465005a 0x2e1c00a4019801a 0x64340892905fa 0xb441b80010a8a)) (q (w 0x3c006800708ca 0x47421e8010802b 0xbac3c28767058a 0x8ec003801b0ec6) (w 0x1182008c00f0002 0x25ec00b816b0026 0x1a0c494893d0e36 0x4d402a80110d02))) (q (q (w 0x1fec01680150476 0x1c232800d106e 0xe2006c00f0002 0x3400180010c16) (w 0x2692009c8950023 0x20dc17e88ab047a 0x2c2c5304015801e 0x5c2b280150a52)) (q (w 0x7411d805512f6 0x24a449e862f0e36 0x19f434086831112 0x4c41b802d0022) (w 0xc000800708ca 0x3c00682790212 0x1f409e80288007 0x2c0008545000a)))) (q (w 0x3c00384070b32 0x2440f40018006 0x508001000e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  intro h10 h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h58 h59 h62 h63 h64 h78 h96 h100 h106 h122
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u9 := (R u42 (R u12 (R u10 Z463 10) 12) 42)
  have u2 := (R u42 (R u12 (R u10 Z474 10) 12) 42)
  have u26 := (R u42 (R u12 (R u10 Z475 10) 12) 42)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689107 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33),Z4086,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u33 33)⟩,(R u85 Z1109 85),Z2220,(R (R Z3312 u96 96) u127 127)⟩,⟨(R Z349 u69 69),(R (R Z1365 u28 28) u59 59),Z2484,Z3616⟩,⟨Z756,Z1757,Z2753,Z3792⟩,⟨Z970,(R u37 Z1972 37),(R u121 Z2935 121),(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R u101 Z2316 101),Z3337⟩,⟨(R u65 Z443 65),Z1429,Z2580,Z3663⟩,⟨(R u12 Z795 12),(R Z1813 u100 100),Z2799,Z3832⟩,⟨(R Z1010 u28 28),Z2019,(R u121 Z3041 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4151,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1205,Z2382,Z3500⟩,⟨Z556,(R u85 Z1493 85),Z2633,Z3719⟩,⟨Z883,(R u101 Z1892 101),(R Z2856 u127 127),Z3881⟩,⟨Z1039,Z2053,(R Z3101 u122 122),Z4021⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u121 Z1271 121),(R Z2429 u127 127),Z3550⟩,⟨Z657,(R (R Z1604 u96 96) u127 127),Z2686,Z3762⟩,⟨Z932,(R u101 Z1933 101),Z2899,Z3912⟩,⟨(R u85 Z1069 85),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3199,(R Z4044 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R (R (R Z2271 u76 76) u100 100) u106 106),Z3317⟩,⟨Z383,Z1373,Z2488,Z3620⟩,⟨Z763,Z1765,(R Z2774 u62 62),Z3817⟩,⟨Z980,(R u101 Z1986 101),(R u121 Z2939 121),Z3981⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4137,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2325,Z3430⟩,⟨(R u65 Z450 65),(R (R Z1446 u76 76) u96 96),(R Z2592 u122 122),Z3670⟩,⟨(R u78 Z807 78),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u63 Z2811 63),Z3854⟩,⟨(R (R Z1015 u28 28) u52 52),Z2025,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4156,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1220,(R u63 Z2388 63),Z3509⟩,⟨(R Z560 u76 76),(R u78 Z1532 78),Z2642,Z3733⟩,⟨Z920,(R u101 Z1898 101),Z2863,Z3885⟩,⟨(R u21 Z1045 21),(R Z2060 u100 100),(R u63 (R u57 Z3117 57) 63),Z4027⟩⟩,⟨⟨(R u78 Z287 78),Z1282,Z2450,Z3572⟩,⟨(R u78 Z706 78),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2696 u100 100),Z3773⟩,⟨Z943,(R u101 Z1937 101),Z2907,(R Z3916 u62 62)⟩,⟨(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),(R Z3207 u122 122),(R (R Z4048 u26 26) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1142 21),(R u37 Z2278 37),Z3322⟩,⟨Z392,Z1388,Z2541,Z3651⟩,⟨Z771,(R u36 Z1774 36),Z2791,Z3824⟩,⟨Z984,(R u101 Z1996 101),(R u121 Z2943 121),Z3985⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4142,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1191 32),(R (R Z2353 u14 14) u62 62),Z3436⟩,⟨(R u12 Z521 12),(R u85 Z1475 85),Z2613,Z3696⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u63 Z2823 63),Z3861⟩,⟨Z1022,(R u36 Z2030 36),Z3083,Z4009⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4162,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R Z1229 u96 96),(R Z2404 u15 15),Z3515⟩,⟨(R u12 (R u10 Z576 10) 12),Z1544,Z2646,Z3754⟩,⟨Z924,(R u37 Z1906 37),(R (R Z2881 u52 52) u64 64),Z3900⟩,⟨(R u21 Z1053 21),(R u57 Z2076 57),(R u121 Z3138 121),Z4031⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1337 u74 74) u122 122),(R (R Z2461 u44 44) u64 64),Z3578⟩,⟨(R u78 (R Z719 u74 74) 78),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3780⟩,⟨Z954,Z1957,Z2911,(R (R Z3964 u15 15) u26 26)⟩,⟨(R u21 Z1081 21),Z2201,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),(R u101 Z2304 101),Z3328⟩,⟨Z402,Z1392,(R (R Z2563 u52 52) u58 58),Z3656⟩,⟨Z775,Z1808,Z2795,Z3828⟩,⟨Z990,Z2009,(R u121 Z3028 121),Z3997⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4146 u62 62),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1199 32),Z2369,Z3491⟩,⟨Z550,(R u85 Z1484 85),(R (R Z2619 u52 52) u59 59),Z3713⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2839,Z3866⟩,⟨Z1032,Z2046,Z3096,(R Z4013 u62 62)⟩⟩,⟨⟨Z179,(R u57 Z1248 57),Z2415,Z3524⟩,⟨(R u78 Z648 78),Z1596,Z2678,Z3758⟩,⟨Z928,(R u37 Z1911 37),(R (R Z2885 u52 52) u64 64),Z3908⟩,⟨(R u85 Z1062 85),(R Z2112 u106 106),Z3188,(R Z4040 u26 26)⟩⟩,⟨⟨Z334,Z1341,Z2478,Z3603⟩,⟨(R u78 (R Z723 u74 74) 78),(R u42 (R u36 Z1723 36) 42),(R u101 (R u85 Z2736 85) 101),Z3786⟩,⟨Z962,(R u37 Z1961 37),(R u57 Z2926 57),(R Z3972 u15 15)⟩,⟨(R u85 Z1104 85),Z2214,Z3301,Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),Z2221,(R (R Z3313 u96 96) u127 127)⟩,⟨(R Z352 u69 69),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2485,Z3617⟩,⟨Z757,(R (R Z1759 u100 100) u106 106),Z2765,Z3810⟩,⟨Z971,(R u37 Z1974 37),(R u121 Z2936 121),(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4134,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1169 85),(R u101 Z2317 101),Z3339⟩,⟨(R u65 Z446 65),Z1435,(R Z2588 u122 122),Z3665⟩,⟨(R u32 (R u12 Z796 12) 32),(R Z1814 u100 100),Z2802,Z3833⟩,⟨(R (R Z1011 u28 28) u52 52),Z2020,Z3052,Z4002⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4152 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1214,Z2383,Z3505⟩,⟨Z557,Z1496,Z2636,Z3721⟩,⟨Z896,(R u101 Z1894 101),(R Z2858 u127 127),Z3882⟩,⟨Z1040,Z2057,(R Z3102 u122 122),Z4024⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1274 121),(R Z2432 u127 127),Z3555⟩,⟨Z660,(R u32 (R (R Z1627 u28 28) u31 31) 32),Z2688,Z3763⟩,⟨Z934,(R u101 Z1934 101),Z2900,Z3913⟩,⟨(R u85 Z1073 85),Z2170,Z3204,(R Z4045 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3318⟩,⟨Z384,Z1375,(R u57 Z2490 57),Z3644⟩,⟨Z764,(R u36 Z1770 36),(R Z2777 u62 62),Z3820⟩,⟨Z981,(R u101 Z1987 101),(R u121 Z2940 121),Z3982⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2329,Z3432⟩,⟨(R Z455 u74 74),(R u21 Z1452 21),(R Z2593 u122 122),Z3672⟩,⟨Z812,(R (R u36 Z1840 36) u44 44),Z2813,Z3858⟩,⟨Z1016,Z2026,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4006⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4157,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1221,(R u63 Z2390 63),Z3510⟩,⟨(R u12 (R u10 Z566 10) 12),Z1533,Z2643,Z3746⟩,⟨Z921,(R u101 Z1901 101),Z2869,Z3886⟩,⟨(R u21 Z1046 21),Z2064,(R u63 (R u57 Z3118 57) 63),Z4028⟩⟩,⟨⟨(R u78 Z288 78),Z1316,(R (R Z2456 u44 44) u64 64),Z3574⟩,⟨(R u78 Z707 78),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z2698 u100 100),Z3774⟩,⟨Z944,(R u101 Z1938 101),Z2908,(R Z3961 u15 15)⟩,⟨(R u21 Z1078 21),(R (R Z2194 u44 44) u59 59),(R Z3209 u122 122),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4125,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1154 u31 31),(R u37 Z2284 37),Z3323⟩,⟨Z396,Z1389,Z2548,Z3652⟩,⟨Z772,(R u36 Z1775 36),Z2792,Z3825⟩,⟨Z985,(R u101 Z1997 101),(R u121 Z2944 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1193 32),Z2358,Z3437⟩,⟨(R u12 Z522 12),(R u85 Z1478 85),(R (R Z2615 u52 52) u59 59),Z3707⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1873 37),(R u63 Z2824 63),Z3862⟩,⟨Z1023,Z2031,Z3085,Z4010⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4163 u62 62),(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1230 u96 96),Z2409,Z3517⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u78 Z1545 78),Z2674,Z3755⟩,⟨Z925,(R u37 Z1907 37),(R Z2882 u52 52),(R Z3901 u26 26)⟩,⟨(R u21 Z1057 21),(R u121 Z2102 121),(R u121 Z3150 121),(R Z4032 u62 62)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1338 u74 74) u122 122),Z2467,Z3579⟩,⟨(R u78 (R Z720 u74 74) 78),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3782⟩,⟨Z956,Z1958,(R u57 Z2923 57),(R Z3965 u15 15)⟩,⟨(R u21 Z1083 21),Z2205,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),(R u101 Z2307 101),Z3331⟩,⟨Z403,Z1393,(R (R Z2565 u52 52) u58 58),Z3658⟩,⟨Z776,Z1809,Z2796,Z3829⟩,⟨Z992,Z2011,(R u121 Z3029 121),Z3998⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1200 32),(R u78 Z2370 78),Z3493⟩,⟨Z551,(R u85 Z1487 85),Z2626,Z3715⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1889 101),Z2842,Z3868⟩,⟨Z1033,Z2047,Z3097,(R Z4014 u62 62)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z1256 u9 9) u26 26),Z2417,Z3525⟩,⟨(R u78 Z650 78),(R (R Z1601 u96 96) u127 127),Z2680,Z3759⟩,⟨Z929,(R u37 Z1913 37),Z2887,Z3909⟩,⟨(R u85 Z1064 85),(R u42 (R u10 Z2124 10) 42),Z3192,(R Z4041 u26 26)⟩⟩,⟨⟨Z335,Z1355,Z2480,Z3613⟩,⟨Z753,(R u36 Z1724 36),(R u101 (R u85 Z2742 85) 101),Z3787⟩,⟨Z967,(R u37 Z1969 37),(R u57 Z2927 57),(R Z3973 u15 15)⟩,⟨(R u85 Z1106 85),Z2217,Z3302,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),Z2222,(R (R Z3314 u96 96) u127 127)⟩,⟨Z353,Z1369,Z2486,Z3618⟩,⟨Z761,(R (R Z1760 u100 100) u106 106),Z2766,Z3813⟩,⟨Z972,Z1983,(R u121 Z2937 121),(R Z3978 u15 15)⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R u85 Z1170 85),(R u101 Z2320 101),Z3341⟩,⟨(R u65 Z447 65),(R (R Z1441 u76 76) u96 96),(R Z2589 u122 122),Z3666⟩,⟨(R u32 Z797 32),(R u36 Z1819 36),Z2803,Z3835⟩,⟨(R (R Z1013 u28 28) u52 52),(R u36 Z2022 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4003⟩⟩,⟨⟨⟨Z139,Z4154,Z139,Z139⟩,Z1215,(R u63 Z2385 63),Z3506⟩,⟨Z558,Z1500,Z2639,Z3722⟩,⟨(R (R Z904 u2 2) u26 26),(R u101 Z1895 101),Z2859,Z3883⟩,⟨Z1041,(R Z2058 u100 100),(R Z3104 u122 122),Z4025⟩⟩,⟨⟨Z285,(R u121 Z1277 121),Z2435,Z3559⟩,⟨(R Z670 u69 69),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2691,Z3764⟩,⟨Z936,(R u101 Z1935 101),Z2903,Z3914⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2188,(R Z3205 u122 122),(R Z4046 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1133 21),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3319⟩,⟨Z386,Z1378,(R Z2511 u33 33),Z3645⟩,⟨Z765,(R u36 Z1771 36),(R Z2778 u62 62),Z3821⟩,⟨Z982,(R u101 Z1988 101),(R u121 Z2941 121),(R Z3983 u26 26)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4139 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1187 32),(R u42 Z2330 42),Z3433⟩,⟨Z512,(R u21 Z1456 21),Z2594,Z3680⟩,⟨(R u78 Z818 78),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u63 Z2814 63),Z3859⟩,⟨Z1017,(R u36 Z2028 36),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u36 Z151 36),(R Z4158 u62 62),(R u36 Z151 36),(R u36 Z151 36)⟩,Z1224,(R u63 Z2394 63),Z3512⟩,⟨(R u12 (R u10 Z567 10) 12),(R u78 Z1536 78),Z2644,Z3749⟩,⟨Z922,(R u101 (R Z1904 u69 69) 101),Z2875,(R Z3897 u15 15)⟩,⟨(R u21 Z1048 21),(R u57 (R u42 Z2067 42) 57),(R u57 Z3124 57),Z4029⟩⟩,⟨⟨Z289,Z1325,(R (R Z2458 u44 44) u64 64),Z3575⟩,⟨(R u78 Z717 78),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2699 u100 100),Z3775⟩,⟨Z945,(R u101 Z1939 101),Z2909,(R Z3962 u15 15)⟩,⟨(R u21 Z1079 21),(R (R Z2195 u44 44) u59 59),(R Z3210 u122 122),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4126,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1156 85),(R u37 Z2290 37),Z3325⟩,⟨Z400,Z1390,Z2560,Z3653⟩,⟨Z773,Z1785,Z2793,Z3826⟩,⟨Z988,(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),Z3990⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4144,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1196 32),(R u78 Z2359 78),Z3439⟩,⟨Z532,(R u85 Z1481 85),(R (R Z2616 u52 52) u59 59),Z3708⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1879 37),Z2829,Z3863⟩,⟨Z1027,Z2035,Z3088,Z4011⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z4165 u62 62),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R Z1232 u96 96),Z2412,Z3519⟩,⟨(R u78 Z645 78),(R u78 Z1546 78),Z2675,Z3756⟩,⟨Z926,(R u37 Z1908 37),(R Z2883 u64 64),Z3902⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2106 121),(R Z3155 u127 127),(R Z4034 u26 26)⟩⟩,⟨⟨Z331,(R (R Z1339 u74 74) u122 122),Z2472,Z3598⟩,⟨(R u78 Z721 78),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3783⟩,⟨Z957,(R u37 Z1959 37),(R u57 Z2924 57),(R Z3968 u15 15)⟩,⟨(R u21 Z1085 21),Z2207,(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u101 Z2310 101),Z3333⟩,⟨Z404,Z1422,(R Z2566 u58 58),Z3660⟩,⟨Z777,Z1810,Z2797,Z3830⟩,⟨Z995,(R u36 Z2016 36),(R u121 Z3039 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4149,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1201,(R u78 Z2371 78),Z3495⟩,⟨Z554,(R u85 Z1488 85),Z2630,Z3716⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1890 101),Z2851,Z3875⟩,⟨Z1037,Z2051,(R Z3099 u122 122),(R Z4017 u26 26)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u121 Z1265 121),Z2421,Z3540⟩,⟨(R u78 Z651 78),(R (R Z1602 u96 96) u127 127),Z2682,Z3760⟩,⟨Z930,Z1931,Z2888,Z3910⟩,⟨(R u85 Z1066 85),(R u42 (R u10 Z2126 10) 42),Z3193,(R Z4042 u26 26)⟩⟩,⟨⟨Z343,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2482,Z3614⟩,⟨Z754,(R u42 (R u36 Z1726 36) 42),(R u101 (R u85 Z2745 85) 101),Z3789⟩,⟨Z968,(R u37 Z1970 37),(R u57 Z2928 57),(R Z3974 u15 15)⟩,⟨(R u85 Z1107 85),Z2218,Z3304,(R Z4063 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,Z2255,(R (R Z3315 u96 96) u127 127)⟩,⟨Z372,Z1372,Z2487,Z3619⟩,⟨Z762,(R (R Z1762 u100 100) u106 106),Z2769,Z3816⟩,⟨Z979,(R u101 Z1985 101),(R u121 Z2938 121),(R (R Z3979 u15 15) u62 62)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4136,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1171 85),(R u101 Z2322 101),Z3427⟩,⟨(R u65 Z449 65),(R (R Z1445 u76 76) u96 96),(R Z2591 u122 122),Z3668⟩,⟨(R u78 Z805 78),(R u36 Z1831 36),Z2806,Z3841⟩,⟨(R (R Z1014 u28 28) u52 52),(R u36 Z2023 36),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4004⟩⟩,⟨⟨⟨Z141,Z4155,Z141,Z141⟩,Z1218,Z2387,Z3508⟩,⟨(R Z559 u76 76),(R (R (R Z1525 u14 14) u26 26) u62 62),Z2641,Z3724⟩,⟨(R (R Z908 u2 2) u26 26),(R u101 Z1896 101),Z2862,Z3884⟩,⟨(R u21 Z1044 21),(R Z2059 u100 100),Z3105,Z4026⟩⟩,⟨⟨Z286,(R u121 Z1280 121),Z2437,Z3560⟩,⟨(R u78 Z700 78),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),(R Z2694 u100 100),Z3765⟩,⟨Z941,(R u101 Z1936 101),Z2906,Z3915⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),(R Z3206 u122 122),(R Z4047 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4100 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1141 21),Z2276,Z3321⟩,⟨Z391,Z1384,(R u121 Z2516 121),Z3647⟩,⟨Z767,(R u36 Z1773 36),Z2790,Z3823⟩,⟨Z983,(R u101 Z1995 101),(R u121 Z2942 121),(R Z3984 u26 26)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1190 32),(R u42 Z2340 42),Z3434⟩,⟨(R u12 Z520 12),(R u21 Z1464 21),Z2607,Z3689⟩,⟨Z830,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u63 Z2815 63),Z3860⟩,⟨Z1020,(R u36 Z2029 36),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4008⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4159 u62 62),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1227,(R u63 Z2399 63),Z3514⟩,⟨(R u12 Z570 12),(R u78 Z1543 78),Z2645,Z3752⟩,⟨Z923,Z1905,(R (R Z2880 u52 52) u64 64),Z3899⟩,⟨(R u21 Z1050 21),(R u57 (R u42 Z2070 42) 57),(R u121 Z3137 121),Z4030⟩⟩,⟨⟨(R u78 Z291 78),(R Z1336 u122 122),(R (R Z2460 u44 44) u64 64),Z3577⟩,⟨(R u78 (R Z718 u74 74) 78),(R u101 (R u65 Z1692 65) 101),Z2700,Z3776⟩,⟨Z946,(R u101 Z1941 101),Z2910,(R Z3963 u15 15)⟩,⟨(R u21 Z1080 21),Z2198,(R u63 Z3225 63),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4127,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),Z2299,Z3327⟩,⟨Z401,Z1391,(R (R Z2562 u52 52) u58 58),Z3654⟩,⟨Z774,(R Z1791 u33 33),Z2794,Z3827⟩,⟨Z989,(R u101 Z2000 101),(R u121 Z3027 121),Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1197 32),(R u78 Z2365 78),Z3488⟩,⟨(R (R Z538 u9 9) u15 15),(R u85 Z1482 85),(R (R Z2618 u52 52) u59 59),Z3712⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1880 37),Z2838,Z3864⟩,⟨Z1028,Z2045,Z3095,Z4012⟩⟩,⟨⟨Z173,Z1235,Z2413,Z3521⟩,⟨(R u78 Z647 78),Z1591,Z2677,Z3757⟩,⟨Z927,(R u37 Z1910 37),(R (R Z2884 u52 52) u64 64),Z3905⟩,⟨(R u85 Z1060 85),(R u121 Z2109 121),Z3186,(R Z4037 u26 26)⟩⟩,⟨⟨Z333,(R (R Z1340 u74 74) u122 122),Z2473,Z3601⟩,⟨(R u78 (R Z722 u74 74) 78),Z1712,(R u37 (R u21 Z2720 21) 37),Z3784⟩,⟨Z959,(R u37 Z1960 37),(R u57 Z2925 57),(R Z3971 u15 15)⟩,⟨(R u85 Z1103 85),Z2211,(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z4131 u62 62),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R u101 Z2313 101),Z3335⟩,⟨Z405,Z1424,(R (R Z2567 u52 52) u58 58),Z3661⟩,⟨(R u32 (R u12 Z794 12) 32),Z1811,Z2798,Z3831⟩,⟨Z1001,(R u36 Z2017 36),(R u121 Z3040 121),Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4150,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1202 32),(R u78 Z2375 78),Z3496⟩,⟨Z555,(R u85 Z1490 85),Z2632,Z3718⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),(R Z2854 u127 127),Z3880⟩,⟨Z1038,Z2052,(R Z3100 u122 122),Z4018⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u121 Z1268 121),Z2426,Z3546⟩,⟨(R u78 Z654 78),(R (R Z1603 u96 96) u127 127),Z2684,Z3761⟩,⟨Z931,(R u101 Z1932 101),Z2894,Z3911⟩,⟨(R u85 Z1068 85),(R u42 (R u10 Z2135 10) 42),Z3198,(R Z4043 u26 26)⟩⟩,⟨⟨Z346,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2483,Z3615⟩,⟨Z755,(R u42 Z1729 42),(R u101 (R u85 Z2746 85) 101),Z3791⟩,⟨Z969,(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3975 u15 15)⟩,⟨(R u85 Z1108 85),Z2219,Z3307,Z4084⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

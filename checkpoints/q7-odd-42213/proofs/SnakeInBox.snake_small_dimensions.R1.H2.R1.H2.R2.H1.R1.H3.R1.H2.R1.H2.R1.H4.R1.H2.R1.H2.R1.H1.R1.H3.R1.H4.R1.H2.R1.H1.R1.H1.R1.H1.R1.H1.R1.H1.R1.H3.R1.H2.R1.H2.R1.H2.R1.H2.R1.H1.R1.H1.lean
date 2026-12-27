import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2696055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156577386536) (lf 57349) (lf 57349)) (lf 876603) (lf 6510223439) (lf 141304224653533)) (node (node (lf 1155085) (lf 1925232) (lf 1155085) (lf 1155085)) (lf 97318457409704) (lf 16846119067) (lf 3522857)) (node (lf 100615985488007) (lf 12819341499) (lf 1603340847750348836) (lf 3490135)) (node (lf 55528894341157) (lf 12027736550504854511622) (lf 7584211023) (lf 3408255))) (node (node (node (lf 2483101701) (lf 12080513076) (lf 2483101701) (lf 2483101701)) (lf 7315234853) (lf 1728595) (lf 3162371)) (node (lf 927837191354310790) (lf 1482805) (lf 16980386013) (lf 3473717)) (node (lf 14698143899) (lf 11658900734477227950124) (lf 128108608643271) (lf 3342691)) (node (lf 8412526040113556504708) (lf 745549) (lf 1007715) (lf 9664593936))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 120960776290500) (lf 3293455)) (node (lf 3422724115) (lf 846776247694688404) (lf 1008928926708973774) (lf 3506497)) (node (lf 122606352326799) (lf 4228309039) (lf 136355080077480) (lf 3342701)) (node (lf 127005875314855) (lf 7315497029) (lf 3080313) (lf 16644292728))) (node (node (node (lf 7305658333200028598407) (lf 15772418144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 972895731106496662) (lf 3490073)) (node (lf 12147925125) (lf 855785096552530086) (lf 8302034753247350751392) (lf 3162443)) (node (lf 1335331) (lf 6778626117) (lf 62129722466349) (lf 3424633)) (node (lf 101716705222823) (lf 7449731143) (lf 8389615675) (lf 15435874339)))) (node (node (node (node (lf 1106053) (lf 15771959336) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 7583965261) (lf 1153060609606779068)) (node (node (lf 11610988677) (lf 16913358972) (lf 11610988677) (lf 11610988677)) (lf 3959857203) (lf 68725987057741) (lf 3260715)) (node (lf 819742003734659206) (lf 16845889723) (lf 130307497435301) (lf 3277149)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 7449731119) (lf 3539327))) (node (node (node (lf 4630814725) (lf 117659958689846) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 1761491) (lf 3252619)) (node (lf 114908697059469) (lf 1387141674136125476) (lf 16980386013) (lf 3408183)) (node (lf 12684845205) (lf 12685058221) (lf 127008828350631) (lf 3457381)) (node (lf 30239321546759) (lf 1679555) (lf 811059) (lf 1335454))) (node (node (node (lf 2617434119) (lf 16913031292) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 120960776175764) (lf 3178773)) (node (lf 12013707411) (lf 34638307581975) (lf 193520556802128) (lf 3227973)) (node (lf 105014032031887) (lf 105015844126878) (lf 876643) (lf 3342703)) (node (lf 127005338427527) (lf 14832771277) (lf 3080313) (lf 12080021539))) (node (node (node (lf 2751537159) (lf 126459138850916) (lf 2751537159) (lf 2751537159)) (lf 7583703087) (lf 16711885015) (lf 3309861)) (node (lf 1237015) (lf 855784546461073558) (lf 9445746396616225063072) (lf 3293515)) (node (lf 811043) (lf 13758931077) (lf 110016824881924623630434348) (lf 3539321)) (node (lf 128105521160357) (lf 14027448519) (lf 16980598971) (lf 1335403)))) (node (node (node (node (lf 1204359) (lf 100067638165556) (lf 1204359) (lf 1204359)) (lf 1532067) (lf 6510223377) (lf 25636585582)) (node (lf 113809185431687) (lf 92484965266054652776169490) (lf 1567320846489067596) (lf 3178801)) (node (lf 153933104447496) (lf 1548349) (lf 1062975421309026468) (lf 3375457)) (node (lf 99517145063557) (lf 5436399685) (lf 131407344681134) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 12214689846) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 14430134419) (lf 3326211)) (node (lf 6493974569610265067656) (lf 101716973740197) (lf 16980353229) (lf 3522871)) (node (lf 846764701211852940) (lf 1135011022429913260) (lf 1071984270166769830) (lf 3408231)) (node (lf 56628540203047) (lf 1925327) (lf 2056403) (lf 1597598))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 11879702671) (lf 188022327492630) (lf 3326229)) (node (lf 7748434236364146507923) (lf 1396149973036613654) (lf 141302345490653) (lf 3227975)) (node (lf 8191210140627843104918) (lf 175926021685296) (lf 1925347) (lf 3457393)) (node (lf 1384489) (lf 13758931085) (lf 136904835801273) (lf 1597475))) (node (node (node (lf 139273) (lf 136354743648356) (lf 139273) (lf 139273)) (lf 7583703085) (lf 1794139) (lf 3227943)) (node (lf 5838659591) (lf 136901614280873) (lf 15504023779) (lf 3457359)) (node (lf 1859747) (lf 1630279) (lf 130307497500845) (lf 3391869)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 1711436586065690716) (lf 16643981347)))) (node (node (node (node (lf 1597587) (lf 125356405981236) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 123709085573265) (lf 141304224751841)) (node (lf 96217938911367) (lf 12550856883) (lf 16980353243) (lf 3309875)) (node (lf 18790645768) (lf 4094074925) (lf 1612349146651181126) (lf 3490145)) (node (lf 125905692565637) (lf 1477224662940811272) (lf 1657386792662171728) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 138550679928886) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 14161584277) (lf 3514795)) (node (lf 7674638256168252850312) (lf 101716973625493) (lf 123710025162911) (lf 3375425)) (node (lf 990895282450497676) (lf 4228309039) (lf 136904835915945) (lf 3539303)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 1728691) (lf 15436333158))) (node (node (node (lf 13355835527) (lf 138552827412566) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 122609976631495) (lf 3375385)) (node (lf 1243022085866012676) (lf 105015777091751) (lf 141302345474257) (lf 3424585)) (node (lf 10805829777) (lf 1630403) (lf 62129722662989) (lf 3391859)) (node (lf 1333088032240467976) (lf 8707854109071898083468) (lf 136904768684216) (lf 15033172003))) (node (node (node (lf 92918464454789) (lf 15435956326) (lf 92918464454789) (lf 92918464454789)) (lf 7583703057) (lf 14967087323) (lf 3408169)) (node (lf 10256777044238822162438) (lf 4228358203) (lf 1603340847750594628) (lf 3359063)) (node (lf 55528357437477) (lf 5839052807) (lf 1957999) (lf 3506557)) (node (lf 385069) (lf 14966972559) (lf 1711436585126035516) (lf 98967321215016))))) (node (node (node (node (node (lf 155653) (lf 125355600674856) (lf 155653) (lf 155653)) (lf 10994736881380318609442) (lf 7583965263) (lf 141304224653501)) (node (node (lf 9731940485) (lf 16643981419) (lf 9731940485) (lf 9731940485)) (lf 97318457409680) (lf 9224371956933029675162) (lf 3162411)) (node (lf 118208171532423) (lf 12685107355) (lf 130307766132933) (lf 3539287)) (node (lf 55528357404677) (lf 127008023109831) (lf 7584210991) (lf 3441023))) (node (node (node (lf 4630585349) (lf 136351522422836) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 6107619411) (lf 3187075)) (node (lf 44533509398537) (lf 33538661834789) (lf 1843421) (lf 3506485)) (node (lf 14698111123) (lf 12685107381) (lf 131407277777095) (lf 3375461)) (node (lf 1368103) (lf 745551) (lf 1007699) (lf 136349106503696))) (node (node (node (lf 2617319431) (lf 1597547) (lf 2617319431) (lf 2617319431)) (lf 3154436111) (lf 120960776290452) (lf 3457297)) (node (lf 3422740499) (lf 846777897163456660) (lf 1008928926708908190) (lf 3522881)) (node (lf 87421577519247) (lf 105015911309471) (lf 1925227) (lf 3211631)) (node (lf 127004935774343) (lf 7315628109) (lf 3080313) (lf 16912728188))) (node (node (node (lf 1122313) (lf 15033303136) (lf 1122313) (lf 1122313)) (lf 3288719401) (lf 999917878962077846) (lf 3522841)) (node (lf 1220741) (lf 855785096552530070) (lf 9445746397716005191840) (lf 3195211)) (node (lf 303139) (lf 6778560517) (lf 68726792429645) (lf 3449251)) (node (lf 97318121824393) (lf 5302181903) (lf 1007707) (lf 15436374118)))) (node (node (node (node (lf 1204357) (lf 11275206696) (lf 1204357) (lf 1204357)) (lf 1433763) (lf 62128917192781) (lf 1139548160517701820)) (node (node (lf 13758734477) (lf 16643981424) (lf 13758734477) (lf 13758734477)) (lf 3557187603) (lf 1567305453124927564) (lf 3309867)) (node (lf 963857191810515078) (lf 12550824091) (lf 1062977070778040516) (lf 3293533)) (node (lf 99517413531813) (lf 1035945575865442498) (lf 110620845065368920025317422) (lf 10604380176))) (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 1794259) (lf 3260675)) (node (lf 114910844559503) (lf 1387141674136125460) (lf 16980353229) (lf 3424567)) (node (lf 12684845197) (lf 139100905971885) (lf 1071984270166999238) (lf 3506533)) (node (lf 56628540153895) (lf 1794253) (lf 679987) (lf 11275583528))) (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 91277957943850287122137102) (lf 1761367) (lf 3227925)) (node (lf 14161191059) (lf 1396149973036711974) (lf 23623114844) (lf 3293509)) (node (lf 122608365592731) (lf 4228358193) (lf 1007723) (lf 3375473)) (node (lf 127005875298439) (lf 15906513101) (lf 141303956185305) (lf 12080930868))) (node (node (node (lf 2751537157) (lf 15301697636) (lf 2751537157) (lf 2751537157)) (lf 3288703017) (lf 136904298930391) (lf 3326245)) (node (lf 3691175955) (lf 101717107974313) (lf 1859683) (lf 3342667)) (node (lf 1351843) (lf 125907840311429) (lf 110016824868412175078228012) (lf 3187075)) (node (lf 128105521225897) (lf 14966989007) (lf 1135045110511911098) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 7583965201) (lf 210014909087806)) (node (lf 96217938927759) (lf 12282405043) (lf 15101305051) (lf 3326257)) (node (lf 18790662164) (lf 4094124085) (lf 1062977070777794724) (lf 3408225)) (node (lf 125906229469349) (lf 5436399625) (lf 62129856946257) (lf 100065222246416))) (node (node (node (lf 11074117765) (lf 15772074038) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 14832836819) (lf 3350935)) (node (lf 7674566190327676371080) (lf 101716973740181) (lf 123710025195735) (lf 3178813)) (node (lf 990879889287708812) (lf 1564735) (lf 1071983720075411622) (lf 3424615)) (node (lf 56628540137479) (lf 1794243) (lf 2056371) (lf 14362591318))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 1540278906820018198) (lf 3227927)) (node (lf 1220629) (lf 105015777091763) (lf 141302345490649) (lf 3293511)) (node (lf 8191210140627843104910) (lf 21475344432) (lf 2056427) (lf 3482023)) (node (lf 26940786663461) (lf 15906611405) (lf 140754200363224) (lf 1597603))) (node (node (node (lf 2751602697) (lf 138553766936676) (lf 2751602697) (lf 2751602697)) (lf 3288670225) (lf 6241869907) (lf 3309863)) (node (lf 5838921751) (lf 101717040857256) (lf 8634112179769926238370) (lf 3178833)) (node (lf 1351717) (lf 5839118407) (lf 139104127393965) (lf 3416479)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 1711436586065690684) (lf 16644333688)))) (node (node (node (node (lf 873787397950718084) (lf 126455917625396) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 123709085556881) (lf 17249042680)) (node (lf 113810124955783) (lf 12282388627) (lf 1810651) (lf 3375413)) (node (lf 1269787) (lf 8389107765) (lf 1612349146651181094) (lf 3514795)) (node (lf 125906229436549) (lf 180324605132808) (lf 1657386792662171696) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 14362894422) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 14832836805) (lf 3547567)) (node (lf 7674638256168252833928) (lf 846777897163571364) (lf 123710025097375) (lf 3408193)) (node (lf 990895282853150860) (lf 516151) (lf 136904835899561) (lf 3178861)) (node (lf 100617059377319) (lf 6241787981) (lf 137454121795762) (lf 1294443))) (node (node (node (lf 11208417415) (lf 125359358771296) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 122609976533143) (lf 3408153)) (node (lf 12147925139) (lf 105015777091735) (lf 141302345441489) (lf 3457353)) (node (lf 15100813471) (lf 1728707) (lf 62129722662957) (lf 3252619)) (node (lf 1333091880732508168) (lf 1695823) (lf 2056315) (lf 15033720928))) (node (node (node (lf 92368171745412) (lf 136354877866086) (lf 92368171745412) (lf 92368171745412)) (lf 91882494582086001678942224) (lf 16846135515) (lf 3424553)) (node (lf 100615985488019) (lf 4094124083) (lf 1603340847750594596) (lf 3408215)) (node (lf 29139809902597) (lf 6912794631) (lf 7584211047) (lf 3539325)) (node (lf 368675) (lf 16040714383) (lf 141304224768237) (lf 100066832859176))))) (node (node (node (node (node (lf 155655) (lf 126455112319016) (lf 155655) (lf 155655)) (lf 1433773) (lf 62128917192783) (lf 1153060609606910172)) (node (node (lf 11611021453) (lf 16644923512) (lf 11611021453) (lf 11611021453)) (lf 1466419) (lf 1810525) (lf 3195179)) (node (lf 118209782210711) (lf 16845873339) (lf 130307766132901) (lf 3359067)) (node (lf 55528894275589) (lf 118211393151111) (lf 7449927759) (lf 3473791))) (node (node (node (lf 2483200005) (lf 138550545711156) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 5839151123) (lf 3195139)) (node (lf 10035389090457605750792) (lf 29140480991253) (lf 139103322218701) (lf 3522869)) (node (lf 981886983952621714) (lf 139100906021045) (lf 131407277777063) (lf 3391845)) (node (lf 30239724216359) (lf 1486246157188972620) (lf 1007667) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 1597552) (lf 4764803079) (lf 4764803079)) (lf 7449468967) (lf 118761350267028) (lf 3522833)) (node (lf 82814444134824463330082835) (lf 1499191) (lf 1004422578034032798) (lf 3547567)) (node (lf 105014032031895) (lf 105015642808479) (lf 893035) (lf 3244399)) (node (lf 100617059360903) (lf 100344827939109294114897932) (lf 3080313) (lf 11274616867))) (node (node (node (lf 2751537159) (lf 136354475212896) (lf 2751537159) (lf 2751537159)) (lf 62125695688745) (lf 999917328870719638) (lf 3178789)) (node (lf 1482901) (lf 828762948696850582) (lf 9445746397716005126304) (lf 3244363)) (node (lf 319523) (lf 1459221259950268420) (lf 68726792429613) (lf 3473785)) (node (lf 101716168335497) (lf 7449731087) (lf 1007675) (lf 876579)))) (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 53331750395921) (lf 1153060608667254972)) (node (node (lf 1216014783430647814) (lf 16912449648) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3959873587) (lf 1567320846489067610) (lf 3326251)) (node (lf 963870385950048390) (lf 16845856923) (lf 1062977070778040484) (lf 3342685)) (node (lf 95119098552453) (lf 963883583311200390) (lf 131407143362735) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (lf 11611185293) (lf 1728659) (lf 3293443)) (node (lf 97316510998665) (lf 1387137825643986964) (lf 1810637) (lf 3473719)) (node (lf 10805747853) (lf 16980091061) (lf 1071984270166999206) (lf 3539301)) (node (lf 56627600613383) (lf 1695939) (lf 1666398938913718322) (lf 12080889908))) (node (node (node (lf 4765048839) (lf 125358687682646) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 47834326425623) (lf 3277077)) (node (lf 10403111059) (lf 1396149973036711958) (lf 23623114832) (lf 3342661)) (node (lf 7010483411371519295630) (lf 175926021685296) (lf 1941739) (lf 3408241)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 141303956185273) (lf 12214255651))) (node (node (node (lf 73733) (lf 15772450916) (lf 73733) (lf 73733)) (lf 62125695672361) (lf 16711950553) (lf 3162407)) (node (lf 5838659603) (lf 136901614297269) (lf 6913040483) (lf 3490125)) (node (lf 1368227) (lf 15369543813) (lf 139104127590605) (lf 3219847)) (node (lf 128105521160329) (lf 16040730831) (lf 2072701) (lf 917539)))) (node (node (node (node (lf 1597575) (lf 117659824472116) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 62128917192721) (lf 25636585534)) (node (lf 113810124972175) (lf 12550840499) (lf 139103322218715) (lf 3162419)) (node (lf 153933104447496) (lf 8389107771) (lf 1892455) (lf 3440993)) (node (lf 125905424130181) (lf 5436383241) (lf 62129856946225) (lf 13087408144))) (node (node (node (lf 13221601413) (lf 12214730806) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 14564352197) (lf 3416479)) (node (lf 7674638247921714299016) (lf 103916265447589) (lf 123710025195679) (lf 3309885)) (node (lf 990895282853200020) (lf 4228341815) (lf 136904835916005) (lf 3457383)) (node (lf 88858040197222780681601030) (lf 1053962173398220994) (lf 1859795) (lf 15033679968))) (node (node (node (lf 13355786375) (lf 14362214486) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 188022327394326) (lf 3277079)) (node (lf 3556941843) (lf 101717107957927) (lf 123710025179297) (lf 3375433)) (node (lf 8191210140627843072142) (lf 21475328048) (lf 1941613) (lf 3539313)) (node (lf 26940786647049) (lf 14832738445) (lf 140754200363192) (lf 14362001443))) (node (node (node (lf 335881) (lf 15435915366) (lf 335881) (lf 335881)) (lf 7583703081) (lf 8255152219) (lf 3326247)) (node (lf 47832446984211) (lf 136351858475176) (lf 1876069) (lf 3211601)) (node (lf 29140078370853) (lf 6912860231) (lf 1067481769849749676) (lf 3441021)) (node (lf 8560118005452542083208) (lf 13893165199) (lf 1711436586065559612) (lf 16912449571)))) (node (node (node (node (lf 1089541) (lf 12080472116) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 123159329751244) (lf 17249042656)) (node (lf 113811198828687) (lf 12550824083) (lf 16980353243) (lf 3391797)) (node (lf 10671579283) (lf 8389107757) (lf 1612345298024710182) (lf 3539297)) (node (lf 6641602578041397330052) (lf 180325276237832) (lf 1657386792661942320) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 15033983072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 14832836757) (lf 3383707)) (node (lf 1204243) (lf 846777897163571348) (lf 122610245099679) (lf 3440961)) (node (lf 105014166282391) (lf 516143) (lf 128108541542568) (lf 3244397)) (node (lf 127005338443943) (lf 7315529805) (lf 2039929) (lf 1925278))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 999917878962176198) (lf 3424537)) (node (lf 1220755) (lf 101717107859607) (lf 141302345441441) (lf 3490121)) (node (lf 123705863954577) (lf 1859779) (lf 68727060930637) (lf 3375481)) (node (lf 1333091880732491784) (lf 5436465223) (lf 1024123) (lf 15301640227))) (node (node (node (lf 92368641532038) (lf 138553901154406) (lf 92368641532038) (lf 92368641532038)) (lf 97318524493969) (lf 16846151899) (lf 3457321)) (node (lf 118208171532435) (lf 8254890043) (lf 1603336999258325028) (lf 3424599)) (node (lf 55528894308389) (lf 56630687948871) (lf 62129856897103) (lf 3359103)) (node (lf 483373) (lf 8781650092566125265038) (lf 139105067180253) (lf 13087604776))))) (node (node (node (node (node (lf 1161947396767268868) (lf 11275165736) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1532077) (lf 6510223437) (lf 1153060609606910140)) (node (node (lf 13758505101) (lf 16912449643) (lf 13758505101) (lf 13758505101)) (lf 3691421747) (lf 68725987057755) (lf 3244331)) (node (lf 118209782145159) (lf 12819325083) (lf 128108474179749) (lf 3178845)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 7449927727) (lf 3506559))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 1522266157846519826) (lf 3227907)) (node (lf 10035389090457605734408) (lf 33538661720085) (lf 15101305037) (lf 3359031)) (node (lf 10805797013) (lf 16980091067) (lf 128108608413863) (lf 3424613)) (node (lf 56628003282983) (lf 1695949) (lf 811091) (lf 1294371))) (node (node (node (lf 1543626759) (lf 16644595832) (lf 1543626759) (lf 1543626759)) (lf 4228243471) (lf 120960373522580) (lf 3490067)) (node (lf 10134659219) (lf 34638307680295) (lf 1843297) (lf 3178821)) (node (lf 122606218076311) (lf 105015844192430) (lf 909419) (lf 3285391)) (node (lf 127005875364007) (lf 14027432133) (lf 3080313) (lf 11275624488))) (node (node (node (lf 73735) (lf 138553498501216) (lf 73735) (lf 73735)) (lf 3288719377) (lf 15101272279) (lf 3227941)) (node (lf 12147925125) (lf 855785096552431766) (lf 9445746397715736690848) (lf 3260747)) (node (lf 417827) (lf 15369609413) (lf 110016382146554406048989228) (lf 3506553)) (node (lf 101716168319113) (lf 12322920481182758518798) (lf 16980599003) (lf 1925155)))) (node (node (node (node (lf 1597573) (lf 138549740404776) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 7584096337) (lf 8255299647)) (node (node (lf 87420906365063) (lf 138555109113976) (lf 87420906365063) (lf 87420906365063)) (lf 3691405331) (lf 1567320846287716428) (lf 3457327)) (node (lf 1543675913) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3318163)) (node (lf 125905692598437) (lf 1035941177349128326) (lf 131407344877774) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 14698602707) (lf 3318163)) (node (lf 97317584773257) (lf 1387141674136010772) (lf 2072797) (lf 3506487)) (node (lf 12684894357) (lf 16980091053) (lf 1044962122311188646) (lf 3359079)) (node (lf 30239724199943) (lf 1794255) (lf 2056419) (lf 12215107638))) (node (node (node (lf 9597689991) (lf 126458199326806) (lf 9597689991) (lf 9597689991)) (lf 12819243183) (lf 188022327492678) (lf 3293461)) (node (lf 12013723795) (lf 1396146124410372118) (lf 193520556802128) (lf 3211591)) (node (lf 8191075032088930599054) (lf 21475344444) (lf 1958123) (lf 3441009)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 141303956054201) (lf 12215148598))) (node (node (node (lf 2751602697) (lf 15301738596) (lf 2751602697) (lf 2751602697)) (lf 3288702993) (lf 136354476007638) (lf 3211559)) (node (lf 3691175943) (lf 136901614297257) (lf 13060772241828668530722) (lf 3359055)) (node (lf 1466531) (lf 1026932878448541828) (lf 139104127590573) (lf 3375485)) (node (lf 6789194545579406164104) (lf 14027448463) (lf 68726792364093) (lf 1335408)))) (node (node (node (node (lf 1335443) (lf 123157382692916) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 101553901350691461298487312) (lf 25636487230)) (node (lf 113811198713999) (lf 12148170899) (lf 15101305051) (lf 3227955)) (node (lf 18790662152) (lf 68723570860085) (lf 61029808136231) (lf 3473761)) (node (lf 125906229502117) (lf 180325276237892) (lf 62129856716849) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 136351656640566) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 14564352149) (lf 3449251)) (node (lf 7674638256168252850316) (lf 103916265447573) (lf 123710025162959) (lf 3350935)) (node (lf 990895282853200012) (lf 516155) (lf 128108608659625) (lf 3506535)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 1859763) (lf 15302115428))) (node (node (node (lf 11208351879) (lf 136353804124246) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 119311441649815) (lf 3293463)) (node (lf 3556941829) (lf 101717107957911) (lf 141302345490641) (lf 3408201)) (node (lf 8191210140077751713934) (lf 1614019) (lf 68727060930661) (lf 3359091)) (node (lf 1333091880732508196) (lf 15906480269) (lf 140754200232120) (lf 14362632278))) (node (node (node (lf 92918464454791) (lf 15772467302) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 12765696388745191374874) (lf 3375401)) (node (lf 47832446984199) (lf 136351858458792) (lf 59930162274341) (lf 3162451)) (node (lf 24741763391493) (lf 6912925767) (lf 1135037413930401964) (lf 3473789)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 14020088513050138345532) (lf 16912769148)))) (node (node (node (node (lf 1409359877) (lf 15772057652) (lf 1409359877) (lf 1409359877)) (lf 4094009381) (lf 114912791199888) (lf 17249009888)) (node (lf 927837190414786694) (lf 6863008549520194945170) (lf 15101305037) (lf 3424565)) (node (lf 12550660251) (lf 68723570810925) (lf 1612349146650951718) (lf 3309923)) (node (lf 8412490009117514285188) (lf 180325276221448) (lf 1657386792527724592) (lf 9664552976))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 14564237461) (lf 3211535)) (node (lf 1543675923) (lf 828761849185206420) (lf 122609976598687) (lf 3473729)) (node (lf 122606352326807) (lf 4228341815) (lf 136355080093864) (lf 3309933)) (node (lf 100616656707719) (lf 6241755205) (lf 3080313) (lf 1294448))) (node (node (node (lf 13356032135) (lf 15033262176) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 999917878962176150) (lf 3473689)) (node (lf 12147925139) (lf 105015642742935) (lf 9445746397716005191888) (lf 3539273)) (node (lf 15100813457) (lf 1613893) (lf 68727060930605) (lf 3408249)) (node (lf 101716168335525) (lf 7449747535) (lf 8389615707) (lf 15302156388))) (node (node (node (lf 92368641532036) (lf 917611) (lf 92368641532036) (lf 92368641532036)) (lf 97318390276241) (lf 14967070875) (lf 3506473)) (node (lf 118209782145171) (lf 4228341811) (lf 13134568224772871192612) (lf 3473751)) (node (lf 55528088969221) (lf 56630687883271) (lf 62129856897071) (lf 3383707)) (node (lf 483363) (lf 1712209) (lf 139105067180221) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113a448c377089d 0x12bc305489386fa 0x1c5244bc311112b 0x132c44cc65d0ec6) (w 0x227614982e29137 0x227e07081910585 0x1852450c5dd0c29 0x1741fe48a38b46)) (q (w 0x94c09284bb02aa 0x1c921fec20d049e 0x22963a687258ee6 0x196431e86f908a9) (w 0x1be2454c117114f 0x22b636a88ab8efe 0x1964457c77f0d4d 0xa1c08982cd1163))) (q (q (w 0x22d63b987709167 0x22e62f888b78e26 0x158c24488bb8996 0xd040d282ca917b) (w 0x199434381870406 0x188431386230c52 0x16dc29648bf800e 0x230e2bd86129183)) (q (w 0x1144462c8ab0cb1 0x23260388117118f 0x1854465c5a50599 0x18e43c186af119b) (w 0x233e37e87010c6e 0x234625d84b50769 0x6a469c5ab08a1 0x1104221803901ba)))) (q (q (q (w 0x18142d8844291ab 0x236614382cc91af 0x1dbc46dc77f0ef9 0x237e467845091bb) (w 0x17c4470c8b50e99 0x13b428c48e38b32 0x1df43bf875c91cb 0x1d842e248e78b86)) (q (w 0x23ae38a88e98c6e 0x1b8a476c7730d75 0x1dfc38848ef8eda 0x1334479c77d11e3) (w 0x18f43ab85ac91eb 0x18f43be86148eaf 0x1a7a47cc6b911ef 0x1d4c37f469f8ec6))) (q (q (w 0x23c437c48fb8e6a 0x1a6a47ec44f11e3 0x1c6c38c48ff8c7a 0x1334481c6c11203) (w 0x241e476869c920b 0x242631a869d0559 0x117a485c5dd0c21 0x168c308490d8972)) (q (w 0x1712488c44f121f 0x245631a89138ebe 0xd5248bc5dd0c25 0x24141aa49198d76) (w 0x247619d86149237 0x70c030491f8bba 0x248e3bf86b89243 0xd4c474c8e90d79))))) (q (q (q (q (w 0x18f435c8352924b 0x1dfc3b749278efa 0x24ae45786b89253 0xab448ac9150d39) (w 0x8400f8287125b 0x91c12182ca925f 0x24c619d83528487 0x1842499c2870559)) (q (w 0x1dfc3a549358b4a 0x195e3178656926f 0x1ba2475c8eb0999 0x80c1d2868b0e1e) (w 0x24ee0df82e49273 0x24f606f82970579 0x244249fc0df0035 0x18221f1c3e307ca))) (q (q (w 0x18cc34643e58622 0x1dcc3af468d8406 0x10a422149418d3a 0x2516451844e9287) (w 0x18224a3c5a909f9 0xdc42274949865a 0x25362f482149297 0x194a4a7c90506a5)) (q (w 0x15ec30b46538eb6 0x254e257844292a3 0x255624d84ad0769 0x6a4abc7730d39) (w 0x1a8a423c7f3108e 0x47400d49598e36 0x25760e0853092b7 0xb9a4afc32d0579)))) (q (q (q (w 0xa4c4af49618376 0x1df24b1c0e512bf 0x249c30b49239246 0x259e483835492cb) (w 0x18324b4c2f10ba9 0x1d8c3b0496b8aaa 0x1cba4b7c6bd12db 0x178c30a49718efe)) (q (w 0x25d62dc82e492e7 0x120a4bbc5a50c29 0x12e43d549798bce 0x25f6345820292f7) (w 0x167449bc9370ef9 0x184a4c0c61712ff 0x15e430b4983926e 0x18542d282ac930b))) (q (q (w 0x18d43be869d130f 0xd4c35c86bb0c7a 0x18f439785189313 0x230a4c5c4ed0af6) (w 0x228c228498d924e 0x1ea43d8801a931f 0x5bc17287ce8f63 0x24ac1a7499182da)) (q (w 0x1a7e34f87749327 0x1dd24aac95511a9 0x1a7c2fa49958ec6 0x2666073893e932f) (w 0x5f413a8967055d 0x266e19d834e92cf 0xaac34e86350d76 0x17742fa499d850e)))))) (q (q (q (q (q (w 0x26862ee85f2933f 0x1dba4d1c8dd0be5 0xcec2fa82cb115e 0x10a44aa49a58bba) (w 0x269e19d82ca92ab 0xb2a4d4c63d0d4e 0x1dc24d5c33b1326 0x1d8c35e48ed91da)) (q (w 0x26be1aa89ad8cf6 0xfc423fc47f0981 0x1ae2260c155029a 0x1d0a4d4c9311352) (w 0x23be2c583a511de 0x25541c649b1867a 0x26ce02f816d06b2 0x18e43c187011289))) (q (q (w 0xb2c35586af0c6e 0x1d8c37e49458676 0x26d622787830dfb 0x25142d285ab123a) (w 0x26de0ac8154928b 0x1c544dcc7630db1 0x13344dec39d1377 0x1aae3b186aa937f)) (q (w 0x185416589c18f06 0x1a1c3ad86269387 0x8bc2bb49c5800e 0x8524e3c50b0a1e) (w 0x1d8c33d49c98656 0x111a4e5c74f0cf7 0xc944e449cd890a 0x273e18685ea9393)))) (q (q (q (w 0x122445cc8b90991 0x17d24e8c5a30aba 0xdb44e349d3916e 0x275e14382a893ab) (w 0xafa4ecc5a109f5 0x127424149db8526 0x277e090848293bb 0xaf24eec12113b9)) (q (w 0x16a416549e18622 0x279614382ca93c7 0x279e193832f0429 0x18524f4c17d09f9) (w 0xc1c1a349eb91e6 0x18c24f6c155029e 0xa5c06846318c66 0x27be263861c8c67))) (q (q (w 0xaf41a1822b0429 0x27c6149889d057e 0x1c024f9c2990b75 0x27d635787018e36) (w 0x8524fbc17d03ad 0x3844af49f98532 0x27f62ee85f093f7 0x16ea4ffc33b13c9)) (q (w 0x5f42804a018bce 0x281620784cc9407 0xd3a503c8b7099d 0x23f426549039206) (w 0x20b42ab883491fb 0x282e483834e9413 0x103c2674a0d8556 0x284607982d0941f))))) (q (q (q (q (w 0x132a4e9c9d30995 0x11a42e94a1391e2 0x285e0ac80b8942b 0xd5450cc8ed0be5) (w 0xc6c4d54a1b8636 0x7341788815050e 0x26ae0d1816d1052 0x9d418d89af03b5)) (q (w 0xbb43ff881500ea 0x68c42a89ab0382 0x19fc13a81da9357 0x103c1ce86dd0c72) (w 0x1ffc42a8a1d80ea 0xdc44d581bd143f 0x26fa4d5c05f0346 0x28861b8840f00ea))) (q (q (w 0x11544fac9f5059d 0x1fea511c0f3050e 0x288c4104a219442 0x251441a4a25906a) (w 0x25145104a2786e2 0x28860d18371144e 0x18442f985930999 0x18e43be87710e32)) (q (w 0x1aec360863d0c6a 0x17ca31cc5dd0d72 0x28a618d87198abe 0x28ae3d387ad0406) (w 0x1a2c51583f502ad 0x17ac374830d0c5e 0xcf42a385bb074a 0x108421189d1066e)))) (q (q (q (w 0x1dc422788a10c22 0x18f431a86f90efa 0xf6c1f887110e26 0xe3426683af0762) (w 0x17b41b88359081e 0x5643d0462f8bba 0x1a2e38884cd0822 0x113c21089cf0b75)) (q (w 0x55c345863d0df2 0xe341d783b107e2 0x13042f6837106b2 0xe343df83f5098e) (w 0xb7416a82ed0c5e 0x17c1ac8a2105b2 0x1b72317c9ab0a52 0x273e33f86dd8e36))) (q (q (w 0x18444e8c5950be5 0x18f431a877d0ee2 0x13341aa87110e26 0x204418d840f0c72) (w 0xbc451385dd128a 0xdc44d5862f0382 0x18ec331462f8346 0x18ba331c1190c73)) (q (w 0x286a317c527142a 0xe724d5c2750aae 0x103c2cf4a2780ea 0x18bc29385d49457) (w 0x18a431380068c5f 0x28be0d181d8945b 0x46244dc89b0231 0x47c0a84a318cb6))))))) (q (q (q (q (q (q (w 0x28d603781169467 0x1d2251bc0750735 0x3a40894a398d1a 0x28f61e085f09477) (w 0xb8a49fc037127d 0x27e60b681c713f2 0x1c5431b86d9072d 0x290614982ba947f)) (q (w 0x1a02521c293103d 0x18ec35846818c76 0x6a522c2cb0d63 0x227e15e889f052e) (w 0xe72523c1bd0429 0x292e03a8a49881e 0x1a92526c11f0429 0x271410146a58c76))) (q (q (w 0x293e17689da938b 0x80a528c40f072d 0x168427c4a538d0e 0x1b9637283a494ab) (w 0x295e19483230429 0x202a44fc2f1113e 0x1d4252cc40f00ea 0x296e38b87518ea6)) (q (w 0x29764a485b30581 0x297e34e87730cb5 0x27da530c7250dad 0x5640584a6384ea) (w 0x299e392867894cb 0x1b0c2cf863b0ea9 0x29a601b82bc8c77 0xaf2535c02f00f5)))) (q (q (q (w 0x1d4c36d4a6d8456 0x29be08c865f0db7 0x1df44d385a51239 0x1c44538c63d0d4e) (w 0x29d62078a73899a 0xd4a53bc2ed1481 0x1c43c74a798d7a 0x29bc5244a7b80ea)) (q (w 0x22642674a4980ea 0xbb444e4a6f8232 0x29fe2b7850c94fb 0x45a540c977134d) (w 0x1a458c2d11162 0x203a310c6230c42 0x24fc15e4623943a 0xa4c1768a5714ee))) (q (q (w 0x1d4c33e493f838e 0x462541c65f0cfb 0x288c41c4a8580ea 0x27d64fa84529447) (w 0x24fa543c0e908a9 0x227c0e6493f82da 0x1dc44cf489f82da 0x266c35d8a898c6a)) (q (w 0x2a3607781169517 0x1972547c1210769 0x2a4e35e8a918ec6 0xd641c64a958226) (w 0xdc41c18a1e952f 0x2a6e50a8a969533 0x149c02f81a31532 0x2a660de81c71442))))) (q (q (q (q (w 0x16ec21989e70c11 0x162c19b8a388867 0x28e630886150492 0x28e43be863d0d15) (w 0x176c2f48215042e 0x1fb43df81550866 0xf6c1fa83f110fe 0x14541ac838d0762)) (q (w 0xb7422585d30a52 0x2a640e682d905aa 0x149c2ea805f02da 0x1a2e3888a048867) (w 0x46454eca5f0559 0x35c0368118953f 0x18dc003865d1543 0x133431487150c4e))) (q (q (w 0x1fe4101840f0d0e 0x85410b8a1d0f8a 0xcf42a985e90a8e 0x3c42dd8611066e) (w 0x10842d184251146 0x1be43be844f08aa 0x68c1b8868b0c7a 0x73416a82ed0a52)) (q (w 0x149c2ea805f02da 0x2892219ca990866 0x1c41cc462786e2 0x564223879306be) (w 0x55c2578629824e 0x1084074833313da 0x113c22a88a30f5e 0x18dc37c877d0db2)))) (q (q (q (w 0x133438887150c7a 0xfd41f88945081e 0x112c1b88359071a 0x10cc0e082f10c4e) (w 0x149c2ea805f0346 0x285c3d944339532 0xa1c4d482790f2e 0x20a440a83f507d2)) (q (w 0x17c0d18469152e 0xbc40e085d30866 0x149c2ea81e503c2 0x78450a885483c3) (w 0x287a0f0c4330a4e 0xdc421981e108d2 0x78629385d30346 0x10ce0d18371143d))) (q (q (w 0x10cc313c42908bd 0x70429385d905ba 0x111c1af83988867 0x12bc3c7812700e2) (w 0xccc26089b702ae 0x228c3d5842101d2 0x1df436c844f08aa 0x1c5431e86370df2)) (q (w 0x287420784cd0e22 0x7040d184c706e2 0xd641c683f107ea 0x231408b412780be) (w 0x27e421080e9089e 0x17a414c83430b76 0xe660e3816d042a 0x279c04281590275)))))) (q (q (q (q (q (w 0x34c20884850f42 0x1c4408c84cd0996 0x168c51c465d8cb2 0x18f437c877d089e) (w 0xe6432ec2170cba 0x21fc3f680750f7e 0xf6c50f81271016 0x173c234838d0762)) (q (w 0x5b428a837106b2 0x784294805f0346 0x1972093c1c70382 0x29343df87ed10fe) (w 0x202c03a87bf02ae 0x108425788d483c3 0x1c4431e86f9089e 0xdc41ccc40f099a))) (q (q (w 0xfd41f881e106b2 0x112c1c683b107b6 0x78628a837106b2 0xf6e2078a3f0999) (w 0x11642dd85531365 0x7842198a1f07e2 0x17c0d1816d06e2 0xb740e381c10a52)) (q (w 0x49c2ec82d505b2 0x165c26641278a4e 0xb6653a885483c3 0x12bc46a84291052) (w 0x17c0d1816d06b2 0x25141cc88348867 0x5b41b883590866 0xe66093805f0346)))) (q (q (q (w 0xccc260862902ad 0x1ebc21088a301d2 0x1df436c844f08aa 0x1c5431e86370df2) (w 0x20d420784cd0e22 0x10ce26383711052 0xdc4219894505b1 0xe341fa83f1095e)) (q (w 0xd64093839908d2 0x1992093c05f0346 0xec444f42d98ed6 0xbc42ec8469071a) (w 0x266429381c1037a 0x6f61ac816d00be 0x287a1ccc36d0a1d 0x6f40d183711442))) (q (q (w 0x16ac2294433838e 0xe0c234895488b3 0x17c0b683590866 0x18742e94433841e) (w 0x18a654981168a53 0x1d408b463786aa 0xe341d8893e8cbb 0x73417685d908d2)) (q (w 0x5b41ac81bd0866 0x4620dec52700be 0x5f40ec438d81ae 0x18f435382ce8867) (w 0x1a1e51188588c7b 0x4d2353c05f152d 0x49c4f746f9823a 0x23162d285f4913f))))) (q (q (q (q (w 0x18d434e87710556 0x19844ac82aa8c6b 0x4d4041895a8d3b 0x1dc621f843b0276) (w 0x235622a88f10999 0x1122478c28505c5 0x34c223493f86da 0x1d421949558556)) (q (w 0x2a2438984ca92b3 0x16ea4ccc31b12b7 0x23f24d4c42d0536 0x3424d9c4870846) (w 0x27be06e89b7823a 0x188a50bc42d0536 0x68c343462385de 0x1a1c311888c8d0f))) (q (q (w 0x227c31785d5104a 0x149c1b881a30706 0x1c72093c1bd024e 0x6f626580d30cc6) (w 0x149c093889f1535 0x17742fb412780be 0x188e3bf86768bef 0xaa2317c1210269)) (q (w 0x155c2f846639416 0xc3418585ba8d0f 0xc0e18183308617 0xd5204fc257013d) (w 0x9e43c5430d84e6 0x184449b859a8663 0x282e2c18265113f 0x24ae1a9892b05a1)))) (q (q (q (w 0x2a3a50ec2ed0ba9 0x23440aa815107ea 0xf3c2864a1f86b2 0x273c1cd4a218a1e) (w 0xd7c2244a2383b6 0x272e4e581da944b 0x1112526ca9506a9 0x1dfc3914a758852)) (q (w 0x2a3e2d484fa9513 0x11a42ec4a95855a 0x76c54181189533 0x1d40ed4aa380ea) (w 0x260e4c1859a954b 0x2a9e22985a70a31 0xe72554c46d0bad 0x24c05c4aab8826))) (q (q (w 0x2abe2bd8610955b 0x1842544ca890ef9 0x1d8c3c1497f92fe 0xd2410382809563) (w 0x81c1a44ab3849e 0x13c42974ab5840a 0x42a55cc535156f 0x1c9a55dc00b0012)) (q (w 0x12dc22e4abd932a 0xa4c5348a76957f 0x62416c868294d3 0x12cc22e42d98406) (w 0x10c42304ac1885e 0x3fc4234ac381fe 0x13e42d085f0958b 0x2b261af8510958f)))))))) (q (q (q (q (q (q (q (w 0x146c2f989290e5d 0xaea494c4ed0aae 0x2b2e1038295033e 0x2b3602e805f05c9) (w 0x4ea567c3f30b21 0x161c49c4ad1845a 0x169c28e4ad38b0a 0x2b5e456839a95ab)) (q (w 0x1d3a56cc4f10a59 0x1ccc2cd8adb8ec6 0xb8c12a81ce95bb 0x167256fc5b912ea) (w 0x2b7428d4ae18e96 0x15ec4944add8aae 0x15ec56e49298bba 0x22942cd4add89da))) (q (q (w 0x2b962bd851895c7 0x1462573c57b0b35 0x1d8c3934ae98b42 0x2bae38d872a8e4f) (w 0x1cca3bec8ff0ef9 0x17744bf48ff9562 0x207c46887ac92ff 0x1d4c39a48d19026)) (q (w 0x2ac625384e88e6b 0x2bb6259849709c5 0x17ca311c6230e5d 0xdc4299472f8aae) (w 0x68c578c57915df 0x2bd61ca850095e7 0x2bde230852705c9 0x1762394c7530e51)))) (q (q (q (w 0x2b6c36c4af98a6a 0x2bee1cf859f0db3 0x97a57ec0730826 0x71c1704aff8126) (w 0x26564ca87609603 0x1774581c5bf0bea 0x1154455875c960b 0x1822583c3770b7e)) (q (w 0x47c1874b098952 0x2c2e47388a0861f 0x4d2313c4670c4d 0xddc42a4b0d823e) (w 0x2c462bd851a961f 0x167a589c0550a5d 0xaea58ac5f111c2 0xd7c1cf4b178b6e))) (q (q (w 0x2c6e209839e9633 0x1a58ec3cb09d1 0x177458a46318c62 0x2c7e039839e962b) (w 0x147a590c1cb05c9 0x24c0aa4b2386ee 0xd261808348964b 0xb82593c19b057d)) (q (w 0x9541724b2984b2 0x854595c293113a 0x2cbe276851a965b 0xd22598c75d0b7d) (w 0xafa1a4c89d1656 0x2b6c3b04a6d94da 0x2b6e19982e68ec3 0x9cc3d04b338346))))) (q (q (q (q (w 0x155c50c4b3584ea 0x1b0e36286c29433 0x2cde3c4835186a2 0x55259cc33305c1) (w 0x2cee1a282e704ae 0x4ea59ec4130b3d 0x13b428e4b3f8066 0x182a5a1c3771683)) (q (w 0x2d1e2aa8b458bb6 0xaf459589f10691 0x2bac33043498526 0x15c0584aeb8a02) (w 0x32c2dd4b4980a6 0x2d2e02d82e08197 0x1cca5a6c8ff0c2d 0x128422147338ec6))) (q (q (w 0x2d3e278852a8ec7 0x18124d1c9a31141 0x8b40cf4b518a06 0x15c04f4b538066) (w 0x2d4e0b58b52813f 0x17aa14fc16f053d 0x153c2c745eb8aa6 0xe2e1ac838a8b1f)) (q (w 0x13ca1c7c359071d 0xd5c1b744f386ba 0x7360b681cc86df 0x16420e7c16d039d) (w 0x15342ba45918a9e 0x15de2a685768aeb 0x6720cfc16b033d 0x5ac0d0419d82d6)))) (q (q (q (w 0x2b3e2a78ace8343 0x15a22b5c5450ad5 0x15142b345698a8a 0x6d60b281b48acf) (w 0x6da0dcc1650371 0x59c14841b782ca 0x162e2a3858a8523 0x61a277c54909dd)) (q (w 0x58c0c4418782c6 0x29a61768a688313 0x287a554c6191551 0x8445654a1f82b6) (w 0x2bf613b8afc9597 0xff2569c54715a5 0x2cac4f8425184a2 0x1dc61ab877087fb))) (q (q (w 0x1a45fc163117d 0x1894003462d8c5a 0x1e31580068c4b 0x80a062c6470189) (w 0x1a14101462b8d06 0x80e34482028c8f 0xa42125c68f0495 0x1a6414846838d2e)) (q (w 0xa4634a82908d0b 0xe92344c6e10749 0x1b9c1d2468f8dc6 0x1a5e37483a48d2b) (w 0xf121d2c6eb0749 0x1bbc1f343c58dda 0xf9e37883e68d33 0x11da213c6f7084d)))))) (q (q (q (q (q (w 0x1c8427744778e0a 0x13be38f84ee8dc3 0x1a622d6c7590b59 0x1dfc23b46998efe) (w 0x16b63b985ac88ef 0x92a321c7530c85 0x1d4c1f3424b8ea6 0x198638d866087cf)) (q (w 0xf12062c71b0189 0x1b1432243c58e36 0x19b63b5866c8c8b 0xa42315c76b0c55) (w 0x1dac34442918ed6 0x109e3b584268d13 0x191a312c76d0c49 0x1db434746478eda))) (q (q (w 0x192e3ad864a8d1f 0x19c2333c75b0ccd 0x1d6c36446718eb6 0x1b263ad86d08d8b) (w 0x1a341c75b0d05 0x1d1c10140078e8e 0x1a563a386948407 0x193a320c70f0c81)) (q (w 0x1c3c365464f8e1e 0x1b4638786d28d97 0x18b2369c70f0e15 0x1c3c34b462d8e1e) (w 0x19ae35b866a8d2f 0x194233ac6b70ce9 0x1adc34946518d6e 0xeb61d6801a8d27)))) (q (q (q (w 0x6a1adc35b0035 0x1f4400d435786ae 0x1b8e421801a8d6f 0x6a1acc3590035) (w 0xea400d435d86ba 0xece1d9801a8753 0x6a373c7fd0035 0x212400d46e9907e)) (q (w 0x1bb6422801a8dd7 0x6a377c83b0035 0x210400d46f1904e 0x1c1641e801a8def) (w 0x6a385c8130035 0x641da401b8f2a 0x1c3e3e983b48033 0xed2007c00f0769))) (q (q (w 0x1fac3874015802a 0x13ce0b884f2876b 0x1b8a35bc1610d6d 0x5c41ae46e38fd2) (w 0x1b860b486e086bb 0x1b9a277c16909dd 0x1f7c37446e78f8e 0x1bae3fb86ea8dd3)) (q (w 0x1bba376c7ef0dd9 0x1f3c37846ef8fae 0x1bde3f186f68de3 0x1c2a382c7db0e09) (w 0x1e3400d470b8f96 0x1c3e4fc82e68037 0x1dc2128c01104a1 0x5f454a471b82b2))))) (q (q (q (q (w 0x1c862aa85108e3f 0xaa23a3c8e906a9 0x27123a9c17d128e 0x5ec3acc28b0512) (w 0x1d4a3adc2af0556 0x211a3a9c9570e4a 0x221400780150032 0x1aec39284fa8ed7)) (q (w 0x155c4d583550b42 0x2a3c154476d82fa 0x1dd435287270ee3 0x5f42ab85f30ef6) (w 0x1dfe0e0852e8ee7 0x1e363c486b10599 0x1e562ba82330c11 0x110c22483cf0b62))) (q (q (w 0x1f4e25087d191ae 0xaaa141c24f0505 0xd3a3f5c5c11282 0x2cf23fec5c312de) (w 0x24e2409c2790aae 0x13f42a2821d0782 0xddc40d482789f6 0x10941bc8a2c9077)) (q (w 0x206a41ec45108aa 0x249241fc8210af6 0x64415f484184f2 0x1e563ca86049087) (w 0x14b2422c441079e 0x1ca427d48498382 0x1dcc15485a10d42 0x111a474c55702fa)))) (q (q (q (w 0xc6c3b6494186be 0x1694474476d84ea 0x15e430947738ee6 0x23a62d785db0a66) (w 0x11824b7c2350175 0xc441aa49ab81d2 0x27e601b82ba93e3 0x28aa54acacb052a)) (q (w 0x2d4c09d4a2b8ea2 0x2cf6207839e9597 0x25325aac22f0ae9 0x253630686090452) (w 0x27125abc4690bad 0xaf24e2c1a7035a 0x28b254ac295152a 0x16442994b5981d6))) (q (q (w 0x101420583a496b7 0x15d42d9860a8817 0x2d4c04280870582 0x16c42304b5d8276) (w 0x2d860d58b2e96bf 0x2d8e08b82c903b5 0x1ace31586b30641 0x166a5b2c27506a9)) (q (w 0x75a5b3c5450a8e 0x27725b4c16502c6 0x27762f384bd085e 0xa5c21880fd01a1) (w 0x2d8a068c0db023a 0x13325b1c6810c72 0x1c32a4b6b8e3a 0x1cfc2b54b6d81f2))))))) (q (q (q (q (q (q (w 0x1943184b6f8d2e 0x23cc2654b7180d6 0xa3407582cc96e7 0x6a40d2868d0c62) (w 0x7740ed817f02f2 0x2dde14782cc96eb 0x2dc45ba4b7981d6 0x19f43b24b7196f2)) (q (w 0x2da42e4c5c916eb 0x167c242896a96f7 0x16ac1664b7d899e 0x34c0b982c096ff) (w 0x12bc0728b5c9703 0x1c3264b5d8f2e 0x9406c80ef000f 0x46408b81dd16f2))) (q (q (w 0x1a0431c86b116c6 0x1a24383848e9707 0x2e1e01d836e970b 0x111c2d983cf0582) (w 0x12bc07286090c1a 0x2e26263861f0852 0x1e5a5b8cb710749 0x7725aecb5d02b2)) (q (w 0x2e360b98b8b80ea 0x2df43d9841516b9 0x24040e884c70c3e 0x2e243b287510ece) (w 0x3942214b5d8b8e 0x110a5c7c4af16fb 0x12f43b54b9181ce 0x2e2442b4b93897e)))) (q (q (q (w 0x13b45724b5d96ba 0x77427b859e95cb 0x1d4207839f09ef 0x2d761968b5c9713) (w 0xb3a5cac5a50595 0x2140584b978352 0x151c2cc4b99811e 0x13ec3ee4b9b8a8a)) (q (w 0x2d725cec16302d2 0x3bc5ac4b5d84ea 0x2e7e06c811496b3 0xd7c5d0c0d31399) (w 0x103c1cf8119099e 0x236c4664ba380ea 0x1c7438886b1119b 0x2e9e2ab84f8974b))) (q (q (w 0x15142a585f3110d 0x2eae2ee872e9753 0xdba5d6c0d30885 0x4ec22383d1006a) (w 0x152c2f84baf81ca 0x1d9c36e8b889763 0x1d943a887690d02 0x17842fa4b898b8e)) (q (w 0x18e42148ba29767 0x1d9c48086dd0ed2 0x16e45d74ba38b8e 0x2ed609d8b530582) (w 0x2e8c42682751711 0x2e8e45a89fc9713 0x21c45dbc55713f9 0x2ee451587769773))))) (q (q (q (q (w 0x21c413a888f0aae 0x211a515cb8916ba 0x2b125dcc0fd0206 0x103c57d4ac5820e) (w 0x394223835f00ea 0x9d451584850852 0x21c442b888f0aae 0x184a515cb5d1712)) (q (w 0x46257dc23d047e 0xa4c17a4b5d81a6 0x7625c4c2c30582 0x18e403281170092) (w 0x1cec2b44bbb8d02 0x2ef610e85450d12 0x8f411d8b9515f5 0x1bce34486f2977f))) (q (q (w 0x2bfa2b4c21d0ad1 0x9c08c4aff868a 0x2f0e2a484fa9783 0xbfe17f868314a5) (w 0xe925e2c58b0c25 0x8ec1684bc78d26 0x15145d84bc9847a 0x3e400080d89763)) (q (w 0x5940b181d89797 0x2f3e18a8bb2979b 0x2b1e2b183b9158d 0x2e22003c00701b1) (w 0x24042654bd182e6 0x2f562e3876717a7 0x2cba5ebc04b0a39 0x1d925ecc23f0476)))) (q (q (q (w 0x13b42e284fb0e52 0x2f060358bc097b7 0x1da25ebc04917ad 0x171408b8bdd8c72) (w 0x2f8627684f897bf 0x2f8e1df83c30a01 0x2ef25f2c32d1711 0x1d0c5e24bbd8786)) (q (w 0x152449c868f066e 0x2f8c27d8bdb0b42 0x1d7446d875f0e4a 0x1a343a047438b8e) (w 0x18422b4c5450ad2 0x3625e2c54b0a8e 0xd3c19b82030c9a 0x34c05f8b890622))) (q (q (w 0x7540bf81170232 0x744150817302c6 0x98c3b486390d86 0x1d7446d8bc504d6) (w 0xcdc4b942038b8e 0x28e2326c569177a 0x193427d8bdb0b42 0x236c5e2875f0e4a)) (q (w 0x13ea326c5c70eba 0x184419b85a10ad2 0x1c9432683df0c2e 0x171c3ae88db0ebe) (w 0x1d45e6464d8776 0x1334101864d177b 0x1da43408bd51456 0x98c2e387671202)))))) (q (q (q (q (q (w 0x179430a420384d6 0x171a5f3c3370c9b 0x13b45eb4be997ba 0x2fb6214844697d7) (w 0x3e25f7c5550c09 0x13b40dc86730cae 0xf7c3084bf189fa 0x15145e14bf3899a)) (q (w 0x159410d85f29787 0x152414885ac97eb 0x192421386890402 0x2fc00380d901de) (w 0x7540bf81170232 0xa4619b834e83ab 0x2f0c3a189390bde 0x12241508bf303aa))) (q (q (w 0x1da431c86c3090e 0x2bec3b389010e4a 0x17745fa875d11b6 0x7562e3875f116a) (w 0x13f421480e51281 0x17ca213c16302d2 0x10041ce464994aa 0x295605f80068e87)) (q (w 0x7625fbc03b06ad 0xc0358bc117e2 0x2f06208839e8007 0x2fc62b289d917e9) (w 0x1d7c392842703a9 0x2f5424282030b8e 0x6ac07c41d59456 0x1b24012838103b2)))) (q (q (q (w 0x12c05f8a550caa 0x45c08c86950dca 0x1d41cf839b0802 0x1a0436e8bed06be) (w 0x1da43b380e50c72 0xa8424484870b8e 0x12140ea87dd10d6 0x109e0e382e88407)) (q (w 0x2eba32ac0df0dd1 0x2fd6214832d02b2 0x1214139879b0f6e 0x2eec5c0811897f3) (w 0x2a325c0c63900ca 0x2fe44394a8d80ca 0x19720eac1d50406 0x940ec420381d2))) (q (q (w 0x2fd62578bf49777 0x3c00c80150dd1 0x7560ea8bd497f3 0x2fee0bf806b03b9) (w 0x29525fec33d06a5 0x76c08b81190092 0x19840894bff96d2 0x300e07386ea9803)) (q (w 0x34c5f4cbe90225 0x301e2e481da980b 0x772604c2e90346 0x7725bac5c716ea) (w 0x1d9a605c1191506 0x303e1cf8c0d8dba 0x1d45ff4c118b8e 0x1da431c868117f6))))) (q (q (q (q (w 0x2fca609c2a10b8a 0x7546094c158b42 0x305e0e582e89827 0x4640ee80d317a1) (w 0x306e20084cc9833 0x307621480e5088d 0x1852565cacb1711 0x5ac5fb4c1f8666)) (q (w 0x2ffe5fd8bfe97ef 0xba2610c6390d02 0x1a0460c4c23820a 0x162a60cc1d10c72) (w 0x194c07c4c258e8a 0x2f3c5b1824114a6 0x2ec45b486c306a6 0x2fc34081db0092))) (q (q (w 0x2ec631c81170232 0x2f3e2a2854909f1 0x1d92613c5e50c25 0xba2614c5c50e6a) (w 0xb62615c0e90346 0x1ac0d181d7043e 0xa4c0828c1905d2 0xcec19e882d0f6e)) (q (w 0x1a041a9833305f2 0x171c18887690d86 0x21ac0ea82a10e8e 0x159a0eacc130fba) (w 0x162a16cc6970e7e 0x13b451c473f8e92 0x2fec27e826b0b42 0x12c1ee8a5502fe)))) (q (q (q (w 0x11241af839b073e 0x1d408b811901a6 0x28ac15084c708de 0x1a0431c88510faa) (w 0x236c3af87250ed2 0x171c3b386dd0eba 0xa420eac1d5109a 0x9ac4be4291862a)) (q (w 0x3945f2474984c6 0x2f562428bd49457 0x5437741d583aa 0x2f964298019001e) (w 0xa609c0e51769 0x2e24131800702e6 0x7441508c191702 0x2fc36b87250d02))) (q (q (w 0x1b7c31c81170232 0x1ec05080b48007 0x1e8c0ac81250022 0x81c11283a70756) (w 0xdbc1ff8411040a 0xec1cf8139033e 0x2b2c5c4800316a6 0xa4c43887f103a2)) (q (w 0x1d460e835f106e 0x75442b848501ca 0x13344dd839e8007 0x2a4433d8bfe8273) (w 0xa424ddc3550d7a 0x23e41484b538d86 0x4e42008939066e 0x8e44dd826b0bba))))))))) (q (q (q (q (q (q (q (q (w 0x1d4001831114ae 0x12242438c1d06be 0x1fc43f982a1090a 0x215c43888851106) (w 0x26b40ed400383aa 0xd2c45049bb86a6 0x2e0403a8bb09703 0x1c4418e88b511b6)) (q (w 0x132c4e9871d0e26 0x26ea001c0030bba 0x1d225c0c1a50672 0x1b0c5c186970522) (w 0x247409c87890802 0x3945f6835f00ea 0xa842428489090e 0x2e0e2ee88830fe2))) (q (q (w 0x17745c18b731239 0xe0ea88570006 0x30625b9cac508bd 0x133a4f8c6c313e2) (w 0x23e41a749bd937a 0x1a0451782e89707 0xe6c0cf86df156a 0xb041af81730076)) (q (w 0x2fd419680e5183a 0x223c0e8846506e2 0x9cc3d184850526 0x4143e04a2f8852) (w 0x18e45ae8bec9763 0x133409c871d06be 0xb041d38b8697ff 0xcb40728c1d0986)))) (q (q (q (w 0x10045c2847117ea 0x131c5178bff0776 0x1214149888f1106 0x1d45d882730f46) (w 0x2e1e5fa87c0945f 0x133420887a3111e 0x1d451789f10e3a 0x2ec65f38938945f)) (q (w 0x2e1e1398b870f45 0x28bc265871d13e2 0xc4478857106e 0x223a517c1d500ea) (w 0x19ec5b84b87970e 0x1ae435e8973115e 0x2e1c4f883530f12 0x12145ff83bb0802))) (q (q (w 0x1d443888830fe2 0x17943594b718676 0xd3c131826b123a 0x1c4436189f111b6) (w 0xcec5b884cb0e3a 0x1fc41508075145e 0x75400188571106 0x75654981188007)) (q (w 0x27c6258849d0ed5 0x182a517c1590f81 0x22bc4664b718bd2 0x2e1e1a986b9119b) (w 0x2fd632f86db073d 0x13e260cc3630735 0x15e43084c2d957a 0x30c604180b6985f))))) (q (q (q (q (w 0x2a562f583051529 0x110c22283cd06dd 0x30d600580df1867 0xbb45208a69033d) (w 0x30e60748628986f 0x111461dc35f0735 0xd6432f80e70db6 0x3a40818371022e)) (q (w 0x11a461a845f08ba 0x3c1b74c3d8852 0x31060728444987f 0x110c22283cd187d) (w 0x2e061318b809887 0x6f2622cb850995 0x11a42208445090a 0x236c54041bd8852))) (q (q (w 0x110a623c8af1503 0x1214624c42908d2 0xdc44d54c4b81a6 0x22845e28c449357) (w 0x1b6c46d871712e6 0x1e2430b4c458daa 0x45c31c858b189b 0x118436480e90e8a)) (q (w 0x28da364c3710702 0x100420386c9188a 0x30f43df46c98272 0x197c36d8a4b0fde) (w 0x117c1b880e9022e 0x30f6214846908ba 0x30f2541ca83022d 0x4e261ec00300ea)))) (q (q (q (w 0x311620781bd06be 0x1bb45fb80e7149d 0x14f40de8af7020e 0x20d414982ed1532) (w 0x10a42348c35188a 0x3116001807503a2 0x311a5b1cb6306a5 0xfc32c86c90356)) (q (w 0xda406986ed0232 0x12f425f8c3f1886 0x6f41af833b0f7e 0x11a461a88811702) (w 0x311403a80030852 0x1b0c5b14003987a 0x6f613a84cd0e3a 0x311403a8003081e))) (q (q (w 0x103620684ce8007 0x1b260b7816b0575 0x13325b1c5b3057d 0xb325c0c1191132) (w 0xd6261ec6b9115e 0x177c2f84c4381be 0x23b64768354988b 0xd640b78a010769)) (q (w 0xcec4664c4786ba 0x14ac12c81cc919b 0x2a4453c4c4f8a5e 0x13ce2a884f294f3) (w 0xaf25c3c33b170d 0x17744c649f993f2 0x314623d85ea931b 0x13ec59781d30b35)))))) (q (q (q (q (q (w 0x3156218835a98a7 0x23ce26588f30c21 0x2da62bc0870275 0xd145804c598126) (w 0x39452b82bc9603 0x9d46108b6a98b7 0xa8403a8855081e 0x2c2001c003109a)) (q (w 0x15ec6294c21811e 0xfb42c84c5389da 0x2f060388bc098bb 0x317e40182eb1059) (w 0xd4a630c0e50581 0x158c27c4bd997b2 0xf3c1b74c6386c2 0xe5c033838098cb))) (q (q (w 0x18c0f94c67873e 0xce40d882ca98d3 0x31b60d982ce98d7 0x25f4529862d16b2) (w 0xf7c1ee851898df 0xd52639c4cd18e3 0x168c581426f84de 0x31de18d85f298eb)) (q (w 0x31e629183f3071d 0x124c063800f06b1 0x1742208445093e 0x31f6066812498f7) (w 0x133263fc3090bd5 0x3a41734c818822 0x15ec2ee88e29907 0x15ec2ee889e91c7)))) (q (q (q (w 0x321630c85d6913f 0x260e2ab85dd1305 0x1e52643c4a10891 0x1d442ce4c898a06) (w 0x2c4e0298b129917 0x323638888ab08a1 0x132a647c5a308a1 0x168c4e94c8d991a)) (q (w 0x23ae20788ea9923 0xdd62be83750a31 0x324e2ce8a5b099d 0x67a503ca070bf1) (w 0x224264ac2bf14da 0x49c2964ad595aa 0x13c428541278a56 0x32662aa8c978a6a))) (q (q (w 0x1b9a594c25b1651 0x118264dc0fb0202 0x37c3734c9d8852 0x72c55c4c9f81ce) (w 0xa4c5a58a7c9943 0x328e02d81ce9697 0x49a4f5c9eb0995 0x1752652c53509e2)) (q (w 0x3c43184ca78a6a 0x1b941d2883d01da 0xf8e1f186989953 0x236c455858106e6) (w 0x32ae47d85188d33 0x14725d3c4ed174d 0x24dc2cc4cad91f6 0x32be1af8440926f))))) (q (q (q (q (w 0x2c6a4a1c4671285 0x25c45534cb180e2 0x8bc5964aa79156 0x2904304860d0bd2) (w 0x32ce12681ce965b 0x183265ac6d50739 0x23fc3094cb78942 0x2c9e0708b269973)) (q (w 0x13ea65dc1071939 0x51c0994cbd89da 0x108c646413f827e 0x22dc2fc4cbf890e) (w 0x3306244855d141e 0x330e2ee88e70c25 0x33160b281670595 0x1d72663c0f308a5))) (q (q (w 0x332e2e18cc9915e 0x333e1438ccd859a 0xaaa668c4f10b75 0xcec1664cd3850e) (w 0x300660086a299ab 0x110a66bc6db0735 0x147201cc4410072 0x2fda66cc6ad0e6a)) (q (w 0x111c16182bd052e 0x337619d88ce99b7 0x32924e8c9d10c25 0x9740aa4cdf8af2) (w 0x1da4361899a99c3 0x57c270499b8b86 0x339604e815499c7 0x30362e18c0d0735)))) (q (q (q (w 0x111a673c3ef02a9 0x12ec6724ce98a12 0x33ae361835499cb 0x1182676c41909cd) (w 0x117a677c45f07e2 0x11ac4864cf188d2 0x33ce2558c48921b 0x111267ac46d0ec5)) (q (w 0xd3a67bc443079a 0x23fc28c4c3d987a 0x33ee361872c99f3 0x112267ec5350ba5) (w 0x17422f4cff893e 0xe142314d0188ba 0x11a46804d038206 0xfdc2c84d058852))) (q (q (w 0x341e297852b0392 0x118a684c10308c9 0x14bc02d846b1a0e 0x16c2304d0b8712) (w 0x13e445285989a1b 0xe6c4568cc6914b 0x56c27148ad80ea 0x34461438cd49a1f)) (q (w 0x174a689c0f3059d 0x345646b8c870a06 0x251268bc071022d 0x169466649458356) (w 0x34662aa8894999b 0x183268dc5b11a01 0x128c2214b1d963a 0x347e21684429a3b))))))) (q (q (q (q (q (q (w 0x143a690c2350aed 0x12cc4bc4d2389e2 0x349619d834c92f3 0xf2c22085b10c09) (w 0xc7438c4d27878e 0x129c0ad84e08e33 0x34ae0798d109a53 0x34b613c84130b39)) (q (w 0x120a697c2330aed 0x14e42ec4483892e 0x34ce4dc86bc9a63 0xaa269ac2750b39) (w 0x17b430e4d378636 0x31363588c4c9a73 0x110269dc8f50c2d 0xe3c22e4d3d895e))) (q (q (w 0x35060d181da9a7f 0x7d26a1c42f08bd 0x17c1c74d458382 0x352625084409a8f) (w 0x130a6a5c1c105c9 0x19c40dc4d4d8756 0x354617582bc9a9f 0x354e175819313b5)) (q (w 0xd3a21fc43f0a1d 0x234c1674d558636 0x117c1c48c549aaf 0x23c4904c5588c6) (w 0x21c09949218712 0x94c2c84d59894e 0x357623685d29ab7 0x6d26afc03b0339)))) (q (q (q (w 0x358628c851d048a 0xafa6b1c4f10efd 0xa4c1768d6581ca 0x8544f38b709acf) (w 0x10b406f863296e3 0x5f418d856a9ad3 0x125421789789ad7 0x3cc46982cc92f3)) (q (w 0x8526b6c8ab115e 0x182430282330602 0x324159829e9adf 0x1d663ac82aa9ae3) (w 0x1e40c6827f03e5 0x35d62b885109ae7 0x17e26b1c5371ac5 0x255c18f82a90442))) (q (q (w 0xcec4c74d77916a 0x1ac438087891af3 0x188c5b44d7b8d5e 0x1fb41bb82750a3a) (w 0x5a40b285350fc2 0x58c0b38d369afb 0x1f9c0b083489a6f 0x36064e7839e9aff)) (q (w 0xcec45786b90699 0x360e0b38165134e 0x11526c2c9290fd9 0x23ee1bb8b4311f6) (w 0x45c06980e91afd 0x2f326bfc2ed0232 0x1d46bf865f0cfa 0x1f840e082e0979b))))) (q (q (q (q (w 0x236c30a8aaf0666 0x1fb420784cd0e22 0xbb41498bcd0f8a 0x3a46a587e09aff) (w 0x1c4445584511122 0x168c3f6840f099a 0xa4c5e68d7f0f8a 0x35fe0018bcd85da)) (q (w 0x1e9a6c3c3450f4d 0x31c6c4c6b70202 0x29a41768293057a 0x5843f38d871392) (w 0x13cc18480ca9b17 0x6fc0e082150d6e 0xa4c3f381610316 0x18642548b2c8197))) (q (q (w 0x32c3e28d7f0fb2 0xaf45348d8b05ca 0x1f9c6c389c90576 0x13ce176829302c2) (w 0x1e9a596c57b0fc1 0x65c6bfc2150686 0x1f9c6c389c90576 0xbb4279829302c2)) (q (w 0x31c4fd86b689e7 0xbb42798a7d1696 0x1ada279c2ed12be 0x1e9c080895f81c2) (w 0x5946c249c9818e 0x2a94311851a93f7 0x1f746a987c504ea 0x5a40b289fb0af6)))) (q (q (q (w 0xaf418884f30fea 0x27ee3f682ed0526 0x27ec3f0846d15f1 0x2af45ce49fb85da) (w 0x27ec3ee85570e5e 0x13cc3fa87ed0bba 0xbb414982bd0622 0x2d5c5e687d493f7)) (q (w 0x272417689fb0fb2 0x13cc4e489fb0c3a 0x27ee20789bc9393 0x2af63f3816114ad) (w 0x2f364e482ed1656 0x2d2065c1930195 0x35fa096c0b9025a 0x1f9c1768b2b02c2))) (q (q (w 0xaec0cb89c914fa 0x35fe1768293179a 0x155c1a98cfb1739 0x35fc3f687dd04ea) (w 0x1f1419984f30fea 0x29a415d82e50196 0x2cac1498bcd057a 0x32e4e48a7d05da)) (q (w 0x5a40b283770a39 0x2da45338b9c89e7 0x1f143ee82750aae 0x1f824e4c5390a6a) (w 0x1f1429b87ed1622 0x1a040b48165177a 0x299e3ae89710ed2 0x24ea421c0e71085)))))) (q (q (q (q (q (w 0x155c3f6493b820e 0x1c945b4c7dd173a 0x1fc42df875f14ce 0x17245de4bcd8196) (w 0x2f344b187f48b93 0xbac4b14bcd85d6 0x2f342e487c492c7 0x2dea5e6c0cb0fe2)) (q (w 0x171c3f84b7b84ea 0x170c5ee811899f7 0x6fc06d895e97bb 0x35fe175829305ca) (w 0x36240c8802d03e9 0x31c1758bcd05be 0xb8402d895e83eb 0xa4c6bf80c703ea))) (q (q (w 0x40435b41f585d6 0x6ec1a282e701f6 0xaf415f8191157a 0x1e9c0fa82eb0526) (w 0xb7e08287a683eb 0x11424afc1c715b1 0x17243f8490f921e 0x32e0fa87c50196)) (q (w 0x59c0b28ccb134d 0x2af606587cd03eb 0xafa56ccc2909e5 0x33241674bcd8b72) (w 0x6435b4c298b8a 0x269a6bfc00f002a 0x76433b88af02ce 0x1f340b1816500ea)))) (q (q (q (w 0xbc45544d858196 0x2af43f88d850f8a 0x361e0798454957b 0x24826c4c19714fd) (w 0x2ef43e2492180ee 0x146c2bd87ec9b17 0x5944d386ad0e6a 0xe5a6c6c16902ce)) (q (w 0x31344d34d8f8782 0x1f3419d816702ca 0x1ad41904c4d8196 0x1ac43c489730d2e) (w 0x59c0b289a71b06 0xa843f281ff03f6 0x32c3e6833b0bda 0x16045ce85950ab2))) (q (q (w 0x15e465287dd0fda 0x7ee55e87d9189a 0x7ec39686b11989 0x7ee06587cd0676) (w 0x7ec0fac1f50fe1 0x32c3e68d8d0fc2 0x7fe5a6851a83f7 0x1f12190c9c90fd9)) (q (w 0x175a35ac2f11b0a 0x131c0fd86b50c3a 0x2cb43f649c988d2 0x1f6423585d90642) (w 0x7ec3fa8c4d1392 0x19f45de41fb8d6a 0x59c0b28d128643 0x2abc66f87e08d6b))))) (q (q (q (q (w 0x59458849c98c22 0x35ec35a4abd82d2 0x1f340fd87d501e6 0x32c3e681f50196) (w 0x1d744b88abc8197 0x2a5a0fac7f10b82 0x34da0fdc52d07e6 0x2c4606587c912ae)) (q (w 0x35fa596c53b16d1 0x2d363f384ad0936 0x2ef25b4c1fb0efd 0xbbc3e28b110cf2) (w 0x2c443af85c30fe2 0x313468987cc989b 0x2c44354816702ca 0x244e5888912989b))) (q (q (w 0x175255ecabd0fc1 0x31342ec846d1a72 0x362a626c9130fe2 0x313427987e10a72) (w 0x1fc458887310cf2 0xbbc2ec4c4d9226 0x25ae188896a998b 0x344e1eb82350ae9)) (q (w 0x1f240b181671259 0xc84350492d8196 0x34de30c8d5c8643 0x182269ccc4d0fea) (w 0x103c3f64d83895e 0x16c42234d85899a 0x34c25788951b1b 0x36461af85550622)))) (q (q (q (w 0x13f427d82a9055a 0x1f240b4816302ce 0x1c9438e86a50196 0x168c4a54d938e26) (w 0x364c3ee89c91ac6 0x1fd43f684f30fc2 0x22ac69c87d9189a 0x362c38888db12e2)) (q (w 0x13343e6871d0d02 0x1fb40b2840f14e6 0x2892279cd390fb2 0x242435449c981a6) (w 0x58c0b38165134e 0x19e2512c0cb0f92 0x35f427949099212 0x1f746c98d8494e7))) (q (q (w 0x34e662687f514e6 0x1f4c53180d31211 0x58c0b381650fda 0x11b406587c90fba) (w 0x29cc69c87d90c32 0x13f2484cc4d0fea 0xab41548b9d1b22 0x1ce439886a50e4a)) (q (w 0x14e43ee87e11686 0x58c0b381650a76 0x1fd406587c902d2 0x1f12279c4f3189a) (w 0xaa2279c4f31212 0x2ab2484c311122a 0xfac274491584fa 0x108c2f185ac94e7)))))))) (q (q (q (q (q (q (q (w 0x123a556c16902ce 0x287c5a74b9d8776 0x2b6453381010fc2 0xd41e8836f0d6e) (w 0x184422383330af2 0x1f9c2d184211146 0x1d7446d84f30fe2 0x1f3462687f5095e)) (q (w 0x1ade3b486b10d6a 0x2dec3e28d631579 0xf5c11a87ed0aea 0x113c2ed8371112a) (w 0x1d7c0b486b70b5a 0x1f343ae89711156 0x47409d86b10d6a 0x1fd4257815b026a))) (q (q (w 0xaa418880d3189a 0x58c2e187690d4a 0x32c3e4892d02ce 0x1f6427987f10f4e) (w 0x1d9c48084cb0d6b 0x1ade27987f10b86 0x2fcc1ee85a3089d 0xeec38386890f4f)) (q (w 0x236c48084cd173a 0x1d743b38aad1156 0x31343f285c30ebe 0x1ad435b84f30fe2) (w 0x1ad614c830e89e7 0x1ade22a8af1121d 0xb9c17080e90b6e 0x299e06989528fcb)))) (q (q (q (w 0x103c03a8d811779 0x110c1af84a30fb2 0x10a43f680d3088a 0xab427987d508d2) (w 0x32c3e4816302ce 0x34c51243218642 0x2c443fa84af1892 0x1f240b289ff0d52)) (q (w 0x11a466287cd0196 0xc843e284f30faa 0x1fd41af8d3c8d53 0x1cc43928b2d09fa) (w 0x1f743f0857b0a36 0x1f14354853b0a72 0x5a40b181650642 0x1f5423484290fda))) (q (q (w 0x1f9c6bf432189e6 0x1f661908cfa8d53 0x1fc20fac32103e9 0x2792512c321125a) (w 0x59c4844aad9996 0x1f2419087f102c6 0x163429540cb8196 0x15b410a86a90706)) (q (w 0x1f84065860d0ade 0x16bc2f485e703ea 0x13cc3ea87e702c2 0x18220b0c4af0fda) (w 0x58625781610196 0x10a4223835f09fd 0x170c069875f0e4a 0x1f540b48163125a))))) (q (q (q (q (w 0x155419087f109e6 0x5843ee80cb0c1a 0x14dc3ee40cb895e 0x172439287c509fa) (w 0x2fb41af87d90ebe 0x58c51280d3095e 0x1fc427987d502d2 0x1fb2065c0cb0642)) (q (w 0x32e06587e103ea 0x1d8a0b0c4a51639 0x1fd20b1c42908ce 0x244c3f840cb8196) (w 0x187a065c0cb0642 0xc8427987d508ce 0x2cc43f840cb8196 0x2d3422141698642))) (q (q (w 0x32c22f846107e2 0x32e27987d50852 0x32c4d382df0f99 0x5940698169115e) (w 0x24b427987d502ce 0x3482065c3210fe2 0xbb45a5416587ae 0x5a62148cf082cf)) (q (w 0x24820fac3c91a4d 0x57c6ac42df8206 0x9461d782508643 0x35aa1e4c54516dd) (w 0x8645f844f3843e 0x1f4004807e89ff 0x1fe2168c3480fb 0x1a622e4c3bb158d)))) (q (q (q (w 0x13b44f446998806 0x29742d88ce88d53 0xcb425786090c1a 0xec63247c581ca) (w 0x297430685b1088e 0x12bc072832d1292 0x1f36689813a8f93 0x61415647d58c1a)) (q (w 0x6b403281d88fb3 0x1f8617785d48fbb 0x1f9e2f3849d1291 0x175a3f6c3cf0c19) (w 0x22ac6ab47f185da 0x3b422947f5915e 0xb2a484c377084a 0x146a165c2f905f6))) (q (q (w 0x244e11f823d13c6 0x248601d850706dd 0x24b62078557140d 0x13b44a4c3770a31) (w 0xe5c210894093c7 0x1b743ae88ab089e 0x3cc08a49e98ece 0x28964368bf8940f)) (q (w 0x114a52ec0ed08a1 0x156427c4abd86ee 0x310a563c5a706c2 0x28641aa4ad981ce) (w 0x3d414782ce9433 0x2c4610c818895e3 0x2c7620784110f41 0x138a4ecc9d90e5d)))))) (q (q (q (q (q (w 0x12a43054a7394e6 0x8ec122859c965b 0x2d362338d489697 0x2aba5a7c7250e3d) (w 0xa4c6a84b6f91ea 0x2ef62f1861096f7 0x184a0a7c15d029d 0xd443bd4bf1999a)) (q (w 0x106c20c800e86a3 0x1e542b7860497f3 0x310e2da8446986b 0x313626683bb0995) (w 0x2b4a51cc0cb1471 0x32c3ad4ad38196 0x271606589c48eb7 0x1882413c0cb104d))) (q (q (w 0x32c31246218196 0x18c606586308c4b 0x18b2516c0cb1459 0x32c4be462d8196) (w 0x1a36065868c92fb 0x18aa529c0cb14a5 0x32c323462b8196 0x20f6065883c8c8f)) (q (w 0x2ec25b6c0cb16d9 0x32c49c4bb18196 0xbfe06582fe9273 0x1aca3a4c0cb0e91) (w 0x32c00346b38196 0x29560658a54800f 0x2d622b4c0cb0ad1 0x32c6374b598196)))) (q (q (q (w 0x32a60658ca898df 0x24e2065c0cb0eb1 0xc6c4cf47598802 0x33c629d8cc49997) (w 0x6da67dcab50341 0x1c22689c62d0ce6 0x25f234acb9d0d2a 0x28b43a247098c5a)) (q (w 0x113c1f083790b16 0x14e46624b9d9122 0x349e46082e49a43 0x13c40e085370a59) (w 0x21340be87fe9a73 0x354620887a49a7b 0x19a60c3862d0cd1 0x355e52986710369))) (q (q (w 0x16726acc46b1909 0x543824d6b881e 0x35f64308019001e 0x117a6bfc6310749) (w 0x1fb26c0c43101fe 0x5f415647ed879a 0x7dc01781f09b0b 0x36462d986049b17)) (q (w 0x364e11a82330275 0x122a523c16d148d 0x19a2383c6890e0e 0x19a615482ab004a) (w 0x236c6cac5810c21 0xbac5204d978eba 0x70c1c4852e9b33 0x210e17588429b37))))) (q (q (q (q (w 0x1e0a6cec0e7088d 0x184c0eb8d9f8cf6 0x36862ee857b0356 0xb326d1c1a315dd) (w 0x14ca6d2c28701e6 0x154c3034da78382 0x68c2994da98a9a 0x289c6d18aa49b57)) (q (w 0x2a5a6d6c5510a9e 0x5f40ee4daf80aa 0x14b402f852a9b63 0x36d62a8854f1b67) (w 0x14ca684c3891a11 0x36a44444db7952e 0x36ee0d589e49b73 0x260a6dec5dd1185))) (q (q (w 0x5cc5644dbf8af6 0x370608287bc9593 0x34fe68284291a7d 0x76a6e1c1cf05c1) (w 0x5f45c54dc58356 0xb8465182e29b8f 0x20cc6e082e69947 0x59c1498dc29b83)) (q (w 0x370e1bb839682cf 0x68c0be8a4305c1 0x14c2521c1db03ba 0x1d46034dc986e2) (w 0x14b40d181c11012 0x2c626e5c5510a9e 0xdc45434dcd80ea 0x373e2998a8785d2)))) (q (q (q (w 0xe6a6e8c1a31549 0x150403a81dd1592 0x2b2640485510a9a 0x166a6e9c8951111) (w 0x16ac6634dd58aae 0x154c3024dd7859e 0x357c2854dd98a9a 0x15341048d5f8a1a)) (q (w 0x3d42284ddb8aa2 0x377e21085ba9bbb 0x11525c3c0f3170d 0x376c4364de199ba) (w 0xc4418d8db89bc7 0x379625184e49b73 0x21262a8854f1091 0x1da43ae86b11501))) (q (q (w 0x379e5bf8cc69503 0x22ac3b486b101e6 0xc6c6e94de98eba 0x374e188854d0aa6) (w 0x2d326f5c46b152d 0x10a401c4b4d8852 0x1b0c1a94ded8942 0x369a6f8c7691bdf)) (q (w 0x25226d3c5510a9e 0x37d64618df38b42 0x24e26fbc0e917d1 0xcec4194df98672) (w 0x37f651d82e89bf7 0x37fe18983190d19 0x22ac46d88a31121 0x241e483834c9c03))))))) (q (q (q (q (q (q (w 0x380e144828b1389 0x19fc702c9010999 0x26ea704c1dd1c0f 0x383619d8e0b80ea) (w 0xc54707c31d1271 0x384e0bd81dc9c23 0x1d5256ac37715a9 0x37026f7cd6b1bde)) (q (w 0x37626e0c3330676 0x22ac55e4dd98942 0x385e2e3875d1c2b 0x3866174833306a5) (w 0x2a02641c3331905 0x73a70dc1ab0676 0x34320f1c05303c6 0x25c456a4d0d80be))) (q (q (w 0x169c2274ad59156 0x387e15383549c3b 0x38862a8854d0a19 0x21b44fb8623165d) (w 0x15ec004819d1c42 0x83c1048877039e 0x27de0d18809103e 0x14ac4308deb0ba5)) (q (w 0xec44fb81270396 0x202413a8a1d0aa2 0xec62a7888105de 0x1aa457283910b39) (w 0x1a0439289710eaa 0x15ec13a86790cee 0x220413a8b8b1102 0x202450e881f02fa)))) (q (q (q (w 0xec4296887705de 0xbbc6f1854f0aa2 0x36d40e643b1943a 0x283c44049f78a5a) (w 0x378e25488609b6b 0xd3c36089011b6a 0x18142428da90622 0x20cc19d85530a9a)) (q (w 0x27da6d4c8890762 0x27de2a8820f0a9e 0x214a4c9c9931b49 0x20cc19d8993142a) (w 0x36a4178881f0636 0x5cc71049938762 0x6ac56e8da110da 0x20244fb827510ee))) (q (q (w 0x22046d4833b1326 0xec62ea83b11066 0x25224c9cdd910c1 0x2dbc38885a112e2) (w 0x2b762bd840f099a 0x3374469878d0c2d 0x21da6d2c0f30676 0x15442a7812715ba)) (q (w 0xec430c88611102 0x36a454c88529b53 0x202471080029b6b 0x186443082f10562) (w 0x36a442984290b76 0xec46da85510aa6 0x84c6b889528563 0xbbc13a88088427))))) (q (q (q (q (w 0x1c74361821306aa 0x154c21485bb099a 0x103c158881f1ba6 0x173c6d488531102) (w 0xec430c88611b6a 0x2fc33442138aa2 0xa1c6dd82ab059a 0x27fc38c872f0366)) (q (w 0x1a9435885dd0636 0x36f43c088b50f12 0x68c4ff42b18676 0x153c424852d1066) (w 0x18b433948498aa2 0x11b430e4d719ac2 0x176410983b11b53 0x234c28b89c28763))) (q (q (w 0xcec6d28cdd1bc2 0x2b4c48549c381e6 0x36ee2438ad29b6b 0xcec43b82751b7d) (w 0xbc441989f71012 0xec4109888905da 0xac443b4dd39102 0x1ac441988491bb3)) (q (w 0x1cbc404877b05de 0x374c40f831b0ee6 0x84c44485dd0762 0x9d46d047739102) (w 0x27dc404833b10ee 0x222417682f11066 0x5cc44083b10426 0x21263b9886d1c42)))) (q (q (q (w 0x77c419852d1bb1 0x212440f8ddb05de 0x22043b9886d1c42 0x153c10988890762) (w 0x74c28d42138aa2 0x74e3928733197a 0x25221d8c37715c9 0x1bf439988910b4e)) (q (w 0x378a3b9c90b0f06 0x278c39b8901141e 0x214a424c57b090a 0x181442489f796ae) (w 0x14e443b854d0aa6 0x84c440853b10da 0x166c1a588c29093 0x22d43a587850e5e))) (q (q (w 0x155c39889710e6a 0x27da6d0c5dd0af6 0x22242bd8da113c6 0x14ec43688811092) (w 0x2126109853910ee 0x27de27c8a61072d 0x2cbc30b81a31b81 0x1334388897111b6)) (q (w 0x103c2bd853b10da 0x18644308add10a6 0x14e443b88811092 0x1662424c2131012) (w 0x1c943a884f90722 0x37046de87810f0a 0x278c59788530346 0x22242ab8da115ca)))))) (q (q (q (q (q (w 0x2204276857b1092 0x14e429d887710da 0x290a424c2131012 0x253c1998b6b0d02) (w 0x103c13a8b871066 0x5f440f800300ea 0x103c70381dd09ea 0x35aa4a7c27500ea)) (q (w 0xd7c2bd839f0db2 0x21b429a851110ee 0x381c0ee8173129e 0x84c2a8854d00ea) (w 0x2204207884904ea 0x156c2ac89388db3 0x30dc5c38832929f 0x1db450c881f0622))) (q (q (w 0x82464288890bba 0x21b436c886104ea 0x290e42481d11102 0x84c2e586d91325) (w 0x207c1888c369327 0x22242ee876d1432 0x290c5c388331326 0x220443682750412)) (q (w 0x24724c9c84903a2 0x30dc419833b124e 0x207c2ee8a190622 0x214c6ac88890eda) (w 0x218413a82091326 0x744440886d0db2 0x248c55742099092 0xc6c4c9c5dd06aa)))) (q (q (q (w 0x59c642881f1112 0x2594199833b1066 0x220413a820f0af6 0x21240e886d910c2) (w 0x1b64430846d10ee 0x59e10982090a6a 0x1e320eac1d506a9 0x3cc48f88cf11a6)) (q (w 0x26d455742098676 0x1b666d08ae4841f 0x169c3c6c7331291 0x15ec557820f0f06) (w 0x5f4154420f86ee 0x154c25786049093 0x59c10985cd0a9a 0xd544d681dc936b))) (q (q (w 0x20cc158881e9433 0x14e417782f110ee 0x222444081670426 0xd443974a43936a) (w 0x2de45fd8a2c94c3 0x1af40d488af0cf6 0x294c1a989bb0d72 0x160c5308315063a)) (q (w 0xbb4419833b1306 0x21b43b68075103e 0x84c0b385430a6a 0x9d44da88890bba) (w 0x26ee4408a431012 0x6ac6de8d9f1549 0x246a61bc2750676 0x2cdc6de4c85881e))))) (q (q (q (q (w 0x207c6dc89929ab3 0x173461b883305da 0x9d44dd88770426 0x26d44448a431012) (w 0xe3a0b3c1671102 0x35c3ec421380b2 0x26d614482a89327 0x29524ddc5850c21)) (q (w 0x1b341b24a43804e 0x119c2704d9f8c62 0x13fc3844db98972 0x374e2518db889ff) (w 0xddc6ecc423089d 0x1cee315873a9bc7 0x2c126f5c28b16d9 0x9ac0ee4e078e0e))) (q (q (w 0x3c40034e2182f2 0x1bce37984169c47 0x10b414d80fb13dd 0x6b41bf8b4093df) (w 0xe7c1df84ce9683 0xcdc6134e25880e 0x38a61968b2c9c4f 0x376e2a685531bb6)) (q (w 0x38a62a685531c51 0x376c5648aef0a7d 0x38a440f817d10da 0x2a9403a81a303ba) (w 0x1a0443085510a9e 0x171c3b386dd0ed2 0x202413a8167110a 0x15046e54ac99102)))) (q (q (q (w 0x13d42ab8ae710ee 0x22042e387650ea2 0x2fa26e5c167110a 0x150c17f80c30182) (w 0x16b2061c167110a 0x15442a986e11bbe 0xa4c6e580c3155e 0xcf440f88330d1a)) (q (w 0xd4c148831b0676 0x22242ee871906aa 0x1b0c2a182751592 0x236c3af88b50ed2) (w 0x220440485c70eba 0x111a061c167110a 0x1d41cf45518946 0x294c0d48a2c9593))) (q (q (w 0x15ec6d688768353 0x1b743b486810b3a 0x171c3b287510ece 0x103c0b388851102) (w 0x202406182751102 0x9d42cf40c39102 0x1334243840a9013 0x3c4318440b8996)) (q (w 0xc5c2f94dad81da 0xdc46d34dcb8bc2 0x2abc6edc44f10ee 0x30c44085e30846) (w 0x2cb26efc8db1156 0xd54188854d0aa6 0x170c3b486c31112 0x294a2a6c167110a)))))))))) (q (q (q (q (q (w 0x153443045538b06 0x3c46ab851a8a9b 0x15ec557890f0b42 0x1a6456389389113) (w 0x34e41b8886d089e 0x377c44488771b4e 0x22042a1854f066e 0x22ac3af872503a2)) (q (w 0x170c3ae88db12e2 0xb140b388850186 0x38a619d88331bbf 0x2f9c45188891bb5) (w 0x22ac0e888810a86 0x35b441988db12e2 0x221406185c30eba 0x9c41348e2902ce))) (q (q (w 0x12e431348899102 0x1ef4714c1051bb7 0x27da3dec33b1066 0x34e41b8886d06c2) (w 0x165c43b89391b4e 0x178c2bd85810b2a 0x185430b8be70b42 0x9c406185430a9e)) (q (w 0x1d7446d888104d2 0x165e0b388850b8e 0x2a046668049036d 0x191c33785971066) (w 0x185430b8be70af6 0x150c2e1875d11b6 0x59c44280c303a2 0x1ef4440826904e2)))) (q (q (q (w 0x21842a6888910a6 0x20cc38c8dde8a87 0x22d410485dd067a 0x221444085c30ebe) (w 0x236c450854302ce 0x22142a185c30eba 0x1774557454d82ce 0x221458585428b2f)) (q (w 0xbac40f47bd82ce 0x21b43978dc10636 0x2abc43b81c11a72 0x1d7c3ae88b511b6) (w 0x2204061854f0b7e 0x214c2ee8167110a 0x150c58585430a9a 0x30e6fd8167110a))) (q (q (w 0xd322a1c1490161 0x1ef22a6c31d04e2 0x59c44288eb0186 0x10c6eb40c39102) (w 0x283a0b3c0f3008a 0x191c337454f890a 0x207e23384e28f7b 0x25f23dec7bd036d)) (q (w 0x230a419c33d066e 0x230a429c57b15d2 0x24fa430c1a315b6 0x68c168486d81c6) (w 0x22062d0851a90ef 0x24e2442c57b155e 0x12242064889890e 0x904124851a881b))))) (w 0x2a0619d8cce927f 0x45256dc1a103e5 0x667c06501e2 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051177),(3,234198726703366148),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(28,120960776290437),(62,11275468937),(63,125358822563987),(79,113260906021007),(97,235),(98,129660319644891343849947155),(101,6247244619348885847475056300572676),(104,118209647992979),(147,9187550532977523703905),(150,7674638250120938897544),(156,53331683213320),(159,8228238736213790589068),(167,68010268423848631332905102),(176,77380587521266241387331744),(177,139103322169492),(178,16913375373),(179,12618969110134265028615),(180,136904097587350),(195,10773348923201055662084),(196,10773348927599370608644),(206,810742502202318980),(207,1026915284316102788),(208,1026919682631049348),(212,2150079035656061487387155575750660),(218,10846928735012546469894),(219,10847144907794660253702),(220,10847144912193109417990),(222,4169401053806370037768),(230,819750800968704134),(231,1035923583082487942),(233,8539926918379562255679575762018345),(234,32988570222600),(240,1585329198691262513),(241,1035925232752582793),(250,1153060607324987597),(253,70126220951341722831732870),(255,495452590436761638),(257,18791718953),(260,8389320759),(263,67077793439831),(265,126457663250575),(289,1396146124410445839),(293,128452426897000134244352014),(296,557135889458790364289495687303),(311,175925887344657),(321,105015240130704),(328,21475860539),(335,837769598330101906),(344,563012082740944949),(357,1396149423549374502),(364,277331515939669833294834925612),(367,8523364128893101547655),(383,262462330902642123870004674578),(385,1135011022027194523),(389,124258908332187),(390,175925887311889),(391,9224227824150620029087),(400,1013422626436186257),(408,86871083196465),(420,70728949673533180319285396),(424,209461126332464),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(439,125358017388676),(442,1612350795918622799),(453,126458200178887),(454,153935184723973),(455,126457663250566),(460,1044961022799282309),(466,1837526928123871308),(468,923326993851793540),(470,932334193106534532),(472,1612350795918647383),(473,986377388634980484),(474,119860593524899),(482,129661279064764051601522700),(484,37480722248671019093557292),(493,62128917102660),(497,1022653937483565694363330273350),(498,1153060609606778941),(499,15680227902597896912910),(510,579411555725583813176189960340),(517,15054128499942889439329),(518,1585335794821341201),(531,8523251546600273993878),(537,10920927384338228887560),(543,8560320698775277699221),(556,1540278906014556182),(571,15237560094622271291418),(575,1008928926440472731),(577,9224385468831423414426),(608,554661822473859659052858130574),(631,222108194734179),(633,110016271317446433922424869),(635,7464659628802952667877398832029704),(639,517288350901202567492977914605763867754500),(660,1135044010866114776),(673,472946293646752569844844036232),(678,1441220607819104301),(679,193528878473313),(680,123709152592020),(681,14610330274165867102252),(691,13429734148748914294828),(692,307042983687456031321362907180),(693,13429788191944442740780),(698,130307430383788),(699,138554371571884),(709,13503521126143398363182),(711,16040902862),(712,16040706222),(715,210015110439015),(726,1878068121400131634),(740,14021128846212858519629),(757,138555311210682),(763,1711436585126035516),(784,213856219611140),(785,2941225),(786,216055242866692),(787,123709958054038),(788,21542125576),(789,1751958533056086060),(790,222652312633348),(791,8117553784115428581524),(792,224851335888900),(793,7748447747163028619411),(794,15385147558008749203476),(795,32988570238984),(796,3547417),(797,1445717610041311280),(798,1860016886029533206),(800,3318031),(801,3481873),(802,3547409),(803,1769972931565568044),(804,114861087508179586625601596),(805,3252501),(806,25636094011),(807,3318037),(808,3350805),(809,3252503),(810,8412530531066719535204),(811,3318039),(814,18790817814),(816,3514649),(817,279256165802983460),(819,3252517),(820,6247229764068414440926157362839558),(821,3350821),(822,3186983),(824,3252519),(826,3350823),(829,3449129),(830,3481897),(832,3547433),(833,14646976032994075500562),(834,14905230450026009223186),(835,14020088513050473963612),(836,1751958535203831884),(837,27649777761),(838,1842030525603495980),(839,1769972933713313868),(841,3350833),(842,37480611536681379645997132),(843,1824016129241759820),(844,227056735150159),(846,1265544484197122068),(847,3121461),(850,3547445),(851,117661570228391),(852,13134545706772720951337),(853,3449143),(856,3547447),(857,37480611392548597437677612),(858,9224227824150620070047),(859,115465034386599273395052566),(865,3547457),(866,3252549),(868,103366442524835),(869,3318085),(872,3318087),(873,3318109),(876,563012082741321798),(877,3481929),(878,3514697),(880,224307217989731),(881,80273342496875),(882,1783483732595425356),(883,756685010740740136),(884,1026900988382969956),(885,1134987379439861884),(886,80273342496880),(887,963850593599782998),(888,819735405523927094),(889,277330608876325199904686833680),(891,1035908187637710950),(892,8117414157133750108307),(894,3449175),(896,3514711),(898,1008886589873487968),(899,3911142140323983638604),(900,32038674249289996760563716),(901,810728206269186100),(903,70730683699002957085638806),(908,1711436586065731629),(909,65591494578024475350147206),(911,107605761626495690282967060),(912,1031448572636463213),(914,3416421),(915,3449189),(916,3481957),(919,14020088513050473963580),(921,3449191),(922,3481959),(925,1643872141999194156),(927,15053047628335000698926),(929,1477234009393643528),(931,8120664112),(932,1819512527466668073),(936,3481969),(937,15385039458423552778281),(939,1860053722890649650),(940,262472608100405039658971807788),(941,6247244619348885847475057709973510),(944,3088753),(945,1139534415280095380),(949,1117012568181407864),(950,563012082606710825),(952,107605761626495690752827428),(953,68726859554903),(958,3137845),(959,8560329705973257527465),(966,1896075923175522391),(970,9445872513899271258316),(979,115465403821309382422569039),(984,86871217586308),(990,262474118076930293647676858374),(994,140754468774069),(996,140754468765877),(998,8744783632612264771732),(1000,9445872501804106449044),(1001,9445872501804441993364),(1002,77380587534779238151618708),(1004,11363649242107861958661),(1006,1333122117302255623),(1008,1153058409375260841),(1010,945889561694859127967733563479),(1011,140754468692149),(1013,544968543817842708),(1014,1153060606586691772),(1016,1153058408301519029),(1018,1860034478551121942),(1022,8120680508),(1028,1657386792527724585),(1033,1657393389933207569),(1039,9445746397716005183648),(1043,7220787912409933663545093641322532),(1049,222108462866476),(1053,1035926876180766772),(1054,1788117074393088004),(1055,126455917699124),(1056,66528037290001),(1057,824258249557876869),(1058,633901773896644841369205670098),(1059,1116972980930379896),(1060,11363649245956354228265),(1065,14094924823110015828030),(1072,945841807353916740964562296871),(1078,125908847100037),(1083,1396207697866973206),(1088,1612356293946564646),(1090,1720571877821046822),(1092,2535563673064669874986708757757996),(1096,188023401275474),(1097,1540287703248683087),(1098,139105000063164),(1099,139105000063037),(1100,2892057),(1101,53332488126472),(1102,855785096552554646),(1103,563012083076882480),(1104,25636610110),(1105,25636266046),(1106,34156213174253781957345348),(1107,154487222747158),(1108,47833453608968),(1109,3383639),(1110,3210102802482377187369),(1111,3383607),(1112,279253416017051656),(1113,279253417023684628),(1114,3416445),(1115,3121505),(1116,4612235516962065317968),(1117,563017030879158364),(1118,563017030409396301),(1119,421967749281292422864199527452802608578564),(1120,1071984270166614182),(1121,1720442135448969278),(1122,1711436584052031539),(1123,154487222845462),(1124,47834258915345),(1125,1396183508611162134),(1126,27716411414),(1127,188570405363734),(1128,1013432525396541492),(1129,188022327238678),(1130,436896997980028950),(1131,9445872506202152960148),(1132,1396149973036736534),(1133,3383679),(1134,3137917),(1135,391858251719172118),(1136,3121521),(1137,4612194984565821636688),(1138,1612349146651205702),(1139,3137657),(1140,14094443002827449352254),(1141,8121098337),(1142,25568968752),(1143,277332120402588647808677019694),(1144,855785096552300595),(1145,67077592064092),(1146,25703489616),(1147,27716960318),(1148,21542944830),(1149,463926292795146262),(1150,436899747228958790),(1151,3137895),(1152,3514721),(1153,23689936956),(1154,21542740048),(1155,169878707732528),(1156,188023401275411),(1157,25636610158),(1158,9187491976835109216406),(1159,1720563081526566934),(1160,1720563081526566982),(1161,108210298300736012535848998),(1162,62870599741582824055120008),(1163,210015110414398),(1164,27917778992),(1165,53331683147824),(1166,25636585527),(1167,25636610103),(1168,128106796458149),(1169,3137857),(1170,8120680496),(1171,25703202864),(1172,4612194981816908087334),(1173,279253416688271382),(1174,4612194980717128286268),(1175,544965795038437381),(1176,21475287088),(1177,1387138925356941332),(1178,25636487219),(1179,1724940787072729168),(1180,32039854985043497118449708),(1181,7932928714643804070023),(1182,103366442524819),(1183,1612345298024652847),(1184,120960373129285),(1185,123709823836308),(1186,463918595073040425),(1187,1603336997244919844),(1188,1612349146651181143),(1189,188029843726418),(1190,633901773306272447823716139170),(1191,279807396018245097444260397102),(1192,210014305050686),(1193,139102718148756),(1194,93095405623582556569378866),(1195,3416373),(1196,1333121018595975206),(1197,68725987049532),(1198,8781695141206178586793),(1199,8781695141208258961583),(1200,7010591510958125162646),(1201,139100503318697),(1202,7382482992),(1203,4169419057209629024276),(1204,1153058409375244457),(1205,1153060607592603709),(1206,3449209),(1207,71636529450430094686429320),(1208,3383655),(1209,25636331582),(1210,950360688727212182),(1211,25636094003),(1212,1139534415481462938),(1213,1013432526134640680),(1214,1819512527466643500),(1215,563012083210911792),(1216,508967236401610800),(1217,4612194985665198800944),(1218,25637543998),(1219,14094699615087745073172),(1220,279252317176627220),(1221,1860048775424024646),(1222,563012082741002288),(1223,1720563079982858262),(1224,101166009729078),(1225,1387164214124494853),(1226,3121529),(1227,1391681012522254396),(1228,68725987049525),(1229,8120664119),(1230,32989040254996),(1231,208915598639164),(1232,208915598770236),(1233,563017030878871612),(1234,4612100382582146220070),(1235,170427993702438),(1236,137454121574547),(1237,972895731105456151),(1238,2629929),(1239,19931824176),(1240,277332120402588647808677019711),(1241,563003285842878534),(1242,1387141674538803236),(1243,7748434239112925577363),(1244,3449161),(1245,210014909030479),(1246,436899746759098376),(1247,53331683229704),(1248,3137847),(1249,67077122220087),(1250,262474420308376188456381071364),(1251,76170960756909156876255428),(1252,120960775135253),(1253,1661854653530554376),(1254,115461875466333),(1255,2695465),(1256,945901042579129439503023308849),(1257,563017030140919868),(1258,76170960756909156876255365),(1259,1387141674270367780),(1260,940942028867029695485570416676),(1261,828762948898160788),(1262,139102919516319),(1263,9224371956933029675167),(1264,828761849185075261),(1265,1612349146651205719),(1266,1396149973036736550),(1267,1139539361270186146),(1268,13909835904864723009606),(1269,67076719607870),(1270,67102098387169056237207694),(1271,12282224787),(1272,1139547059999326328),(1273,1126024165750956215),(1274,26297162157928486757777430),(1275,3984951637365066612804),(1276,846777897163571333),(1277,508960090381402120),(1278,208915598770268),(1279,170427993727014),(1280,1139534965237235890),(1281,13134568224770857803817),(1282,23623245921),(1283,1261055728110698504),(1284,1026920778988101686),(1285,549501284194312233),(1286,279256165802983444),(1287,193521630584924),(1288,1396163717401862182),(1289,23019135068),(1290,140754200363223),(1291,100615985479827),(1292,270242368673054728),(1293,563017030878797872),(1294,1153058409375260853),(1295,70730462401132714161070230),(1296,1044961022799618212),(1297,2582850441485029261320),(1298,1026940575633997924),(1299,180325276237865),(1300,14020088513050473570349),(1301,1139547057314660516),(1302,218254266122244),(1303,136350247559288),(1304,27917451272),(1305,8191210155471317229718),(1306,153934379532305),(1307,180324605132841),(1308,115456917283212510542544940),(1309,18791718932),(1310,14020088513049064480837),(1311,194069171585092),(1312,846777897297813668),(1313,310776963134562310),(1314,1950092727203282982),(1315,8634116660276118233255),(1316,508960088904769556),(1317,1477242806694625321),(1318,32988570238996),(1319,1121496924677243028),(1320,1477242806694625348),(1321,1783483730447679532),(1322,234199826416320516),(1323,1053946228801650850),(1324,92365486956553),(1325,3023201),(1326,188022327492627),(1327,2531609),(1328,37783433377473434231472176),(1329,10920981453922841731110),(1330,6493970066010637697160),(1331,139102718148629),(1332,1121499673590669445),(1333,92370050818182),(1334,828761849185280148),(1335,436899746758688776),(1336,27716411430),(1337,9445746396616225054880),(1338,118761685811348),(1339,1121499673590669476),(1340,18858098736),(1341,11275468809),(1342,1121500773102297238),(1343,9335097462319832473764),(1344,66524144902166),(1345,19931512840),(1346,18790817812),(1347,103370500236976677299994711),(1348,3137893),(1349,68725651243063),(1350,153935319212039),(1351,1603340847750209572),(1352,3449113),(1353,2629913),(1354,76171587928187214358814888),(1355,117661570228358),(1356,136904768676024),(1357,9445854489603680559238),(1358,1265540635704983572),(1359,238718270457413640),(1360,18790916101),(1361,26391030841364),(1362,162730942472230),(1363,15237506057473788264470),(1364,139104932864184),(1365,1477242804882251784),(1366,544969643463712806),(1367,210014909112423),(1368,9445746394416664912032),(1369,105015240097950),(1370,12819210398),(1371,1044962122512515238),(1372,1121523316177813670),(1373,117658348609669),(1374,1540287703248683030),(1375,8302007728900404797638),(1376,1013430327178879174),(1377,972895730301067411),(1378,9150553435095270719608),(1379,1603343596529541197),(1380,180325276221481),(1381,614087176374680818892150145172),(1382,896317493198864519),(1383,16040648878),(1384,8117414164280978440340),(1385,4095641104608263618604),(1386,227056064061478),(1387,188570942341128),(1388,896315842521899142),(1389,4706083583113257583045430704406660),(1390,62129319977047),(1391,569516195697485668369336287366),(1392,1855545176266244144),(1393,1607847196761096240),(1394,1612350795918647366),(1395,1657386792527913008),(1396,1612356293946564678),(1397,1265570875697561636),(1398,9445746396066469306528),(1399,1071983720075149383),(1400,1396163716931960851),(1401,1040455766186188839),(1402,13134568224771730079753),(1403,4726373431238916359465472586301590),(1404,1121523316177961144),(1405,210014908588079),(1406,508966136084504593),(1407,71937838568131166416920721),(1408,8523224525002509770911),(1409,563017031751532604),(1410,68727597662268),(1411,66527366406166),(1412,1153060609606820028),(1413,8389599294),(1414,8117414171977224282260),(1415,117655261208647),(1416,10773348927599706152964),(1417,1044962122310688903),(1418,4612194984565083340848),(1419,1022420481855627428),(1420,180333128056840),(1421,1477242804748034056),(1422,9664471121),(1423,1477224662806372369),(1424,8523224525002509566087),(1425,1612349146651090982),(1426,67102393539577835217404049),(1427,1031425481885761669),(1428,1076461478293684399),(1429,828762948898250902),(1430,1139548160517742780),(1431,1612349146651205670),(1432,3375225),(1433,828762946816958503),(1434,9664077865),(1435,210560637960240),(1436,828762948696850495),(1437,67102172214685994126139542),(1438,1477242806694608904),(1439,8117414159882596286597),(1440,13208332683068834127879),(1441,1612345298226176038),(1442,1139540462862303355),(1443,1139531664621265005),(1444,6494006103054195196039),(1445,1657386790648406055),(1446,139103322169540),(1447,126041880375618785197236244),(1448,77380587633865579531305157),(1449,29059162171),(1450,130307430383781),(1451,140754200223928),(1452,218256749289476),(1453,8523413688832585220262),(1454,18791702536),(1455,1130522268155822230),(1456,13208364209366676987945),(1457,1130504673687797908),(1458,175929444237353),(1459,202317723689008),(1460,574474002033391384641664237702),(1461,28991823952),(1462,3173083187703512612868),(1463,549501283859177552),(1464,76473266007791356970631330),(1465,614085362838499057492575682680),(1466,544961945942654984),(1467,1396149973036482579),(1468,170428463505427),(1469,846777347407683732),(1470,120960776290485),(1471,1396161518378606614),(1472,53331682820104),(1473,8187789372),(1474,4575269962973801201740),(1475,5838921776),(1476,9150431836806961201300),(1477,162730942472228),(1478,162738794266665),(1479,139102718148789),(1480,990910679371653253),(1481,9150589481488032718968),(1482,1396183508611162150),(1483,11437229051169969717255),(1484,53199119357156548477517959),(1485,202317723689040),(1486,846784840889718360262058328068),(1487,84634990209952006361120772),(1488,115461875015701),(1489,229256563884124),(1490,194067963502614),(1491,13134644792563942072388),(1492,208924121587772),(1493,1711436585461653564),(1494,120960776290325),(1495,8412706204990915911840),(1496,115456326888307565126860844),(1497,1711436584052031547),(1498,68916889132202542184530068),(1499,1711436585461653596),(1500,9150553421901131186296),(1501,10920657160112907026437),(1502,25636487259),(1503,1720545485649223727),(1504,180326417072145),(1505,195720251220004),(1506,3129451),(1507,1373656166504710220),(1508,1396146124343336982),(1509,688378080897308045903734677522),(1510,950360688592978068),(1511,195720251220036),(1512,9150431836806961070117),(1513,28790497372),(1514,14832050273),(1515,1612345298024325127),(1516,13209309965288424849455),(1517,544994935452770340),(1518,8120336392),(1519,8120352776),(1520,1603340847884836932),(1521,1603336998922854436),(1522,981902380337037398),(1523,3129403),(1524,8120352788),(1525,1612345298225651719),(1526,120960709066900),(1527,1153060609606778989),(1528,14093857468346309992470),(1529,1720568579890094159),(1530,154486752968712),(1531,108312969494662),(1532,8634089656273022886021),(1533,1333121018260430853),(1534,21475229743),(1535,990910122031710216),(1536,20736819220),(1537,9297974246605583335548),(1538,10000211990),(1539,544961945942671368),(1540,470472529852408370454791004168),(1541,216195324518236168),(1542,66525151657992),(1543,207263311101960),(1544,66525822746632),(1545,8412706192895818137760),(1546,1720568578346590287),(1547,8523251546600273789063),(1548,1477236207812411397),(1549,23623114831),(1550,120960709066933),(1551,25637150842),(1552,53198639737299335484866695),(1553,7932955736241568268447),(1554,14610325770565971460142),(1555,210014103388219),(1556,544965794837348374),(1557,855784546460033047),(1558,1715930838434857028),(1559,25637544058),(1560,7674638256168252850309),(1561,1026939476390346884),(1562,9445872513898734256301),(1563,563012082740944937),(1564,21543182344),(1565,180333127974920),(1566,279256165937201174),(1567,8634103167071704154309),(1568,118761350267061),(1569,124809335308436),(1570,1711436585126035547),(1571,626461136084909589234153734276),(1572,136903963369620),(1573,136903626825749),(1574,23623114829),(1575,70126220951332925597876358),(1576,138555311235258),(1577,911232080909486138256526188585),(1578,69823657410009289765077124),(1579,8117490733720645304465),(1580,62870636662092569238446220),(1581,8633904988345255444642),(1582,16040730798),(1583,8412548563055132721192),(1584,103366241173668),(1585,1603350193599430733),(1586,130307430326404),(1587,99143944944950097314693188),(1588,8560081976655523119113),(1589,1396172513025081391),(1590,11437445226701466550279),(1591,51509735027116656698627264127892078596),(1592,1612345298024800335),(1593,13209454080476299665487),(1594,563016480049487932),(1595,1711436586065690677),(1596,131407277514886),(1597,4746640985561912119879232652591255),(1598,981886983952621719),(1599,138555311210687),(1600,23623114769),(1601,828762947890700311),(1602,62128917020720),(1603,1139534415279980692),(1604,633901773896644844117984641221),(1605,1914091971422060592),(1606,436899747228958742),(1607,188024743452694),(1608,563003285909954620),(1609,4169459609949858037808),(1610,68915560935102388437680260),(1611,1121526065091354820),(1612,1121523316177797229),(1613,6752265023136403062824),(1614,118761685827734),(1615,815243901531111464),(1616,9187519006128649724039),(1617,69520245219352135872135336),(1618,1121527164602982497),(1619,1153058409308528824),(1620,103367068692166221316587524),(1621,1544795152240623686),(1622,1544791303614152742),(1623,120960776290373),(1624,180327490813969),(1625,1035925232349929606),(1626,226504764604424),(1627,1153060608667295932),(1628,197370525368382),(1629,972895730301067399),(1630,1603340847884836900),(1631,563003285842878486),(1632,563012082338471996),(1633,68727597809726),(1634,1121523865061089449),(1635,1540278906820018231),(1636,3088695),(1637,208915598639157),(1638,554009278781251606),(1639,1261055727171174407),(1640,1126026915805282482),(1641,1387141674270367764),(1642,170427993702422),(1643,233650919079944),(1644,1400676115538296870),(1645,66498668558093459783843974),(1646,23018790934),(1647,1121523316177100897),(1648,72241508932122967436157078),(1649,8302034753247350751377),(1650,68009715161149554038136982),(1651,67103094659984316997820566),(1652,8744788136213368578196),(1653,29058629680),(1654,77379554490087314904318097),(1655,972895731106570390),(1656,1121522215793647785),(1657,1139547609352478868),(1658,1139547610023608468),(1659,118761350340756),(1660,1724939137335443526),(1661,8412575584107504058500),(1662,1153058409308528856),(1663,1013428677173084308),(1664,999917878962176135),(1665,8191327264457945768071),(1666,136904097587335),(1667,8560329705974935371911),(1668,8523395679382683246727),(1669,75264192600716641195188359),(1670,972895731106242695),(1671,9445746397716005191839),(1672,170427993726998),(1673,30829305680793252013326340),(1674,633901773859715322775500161172),(1675,18790662161),(1676,139104999669869),(1677,1130525566757953671),(1678,123709555359892),(1679,120960775782547),(1680,1121523315305275561),(1681,1044962122512498852),(1682,175925887426608),(1683,71939646596753318401589398),(1684,8302034751047790600351),(1685,170430141227061),(1686,202317723713553),(1687,138554371571901),(1688,1121523315305283753),(1689,2695489),(1690,1657386792661942313),(1691,139104932921569),(1692,1071983720276615337),(1693,60479649742910),(1694,8412679160296561352741),(1695,9187514498681939878094),(1696,1333157302144147464),(1697,999919528296767638),(1698,70126220762173494038659208),(1699,126457663250599),(1700,1139534415280095428),(1701,8523224525002509721750),(1702,1008928925903593630),(1703,14647174191377277050886),(1704,1134986279256858705),(1705,1031424932129874068),(1706,175930249560117),(1707,262460819745340580137078677510),(1708,4612194981814290841648),(1709,16040706225),(1710,140754200363233),(1711,71335183677961894102401192),(1712,886453927976544622506294968326),(1713,1040457421293019305),(1714,101167217918116),(1715,136901480063140),(1716,99516138307731),(1717,1657386792662081584),(1718,227054990114871),(1719,633901773896631326170330546338),(1720,7261357683376656168054850616082436),(1721,8560068465856640852101),(1722,8449626711987856973988),(1723,15385147558008279416877),(1724,1720563079982800918),(1725,170979897040918),(1726,1008926177124515936),(1727,32039854985043494433767428),(1728,999917878961954963),(1729,140754468946108),(1730,11363649242107862130708),(1731,188022327394359),(1732,9335097462319832539309),(1733,8560118009301034123397),(1734,138003474841748),(1735,1477240606530576454),(1736,1153060608667254963),(1737,1067474069577007252),(1738,210014909112399),(1739,207266130042959),(1740,846777347407683748),(1741,8560329705974398263431),(1742,990907379897245829),(1743,3689691126247949647876),(1744,1616860993286889573),(1745,1071983720074371111),(1746,7382687799),(1748,141304157642969),(1749,1071983720075411495),(1750,224855966539780),(1751,117661570228361),(1752,10920927384338698674184),(1753,1071984270166999175),(1754,115457027923135758315503660),(1755,71939609680763667063554182),(1756,8302025743298779676831),(1757,309518561313305554164793163820),(1758,1720443784716410942),(1759,4612194981816908103728),(1761,1477237308465479748),(1762,10920936392637465042952),(1763,1333121018596032553),(1764,1071984270166507591),(1765,1711436585125765173),(1766,180333128056873),(1767,6937173413731375992851509940633687),(1768,162738928484393),(1769,1013428127618302111),(1770,13577366650333441073200),(1772,188022595969094),(1773,123709487833238),(1774,1540278906819895315),(1776,47833453879318),(1777,188023401308247),(1778,1153045214564843680),(1779,103374594950228149008785430),(1780,1697904892972613687),(1781,25993897608793307228454916),(1782,1139534415280136325),(1783,508967237542461488),(1784,25300549680),(1785,1612356293946564695),(1786,115465624150921100168716350),(1787,10134429716),(1788,262470492037476331143924473900),(1790,10331032465823809978388),(1791,1842030525804879918),(1792,227056064061502),(1793,262474420123940274566078980100),(1794,28790497360),(1795,309521583738530549931226791996),(1796,3579028664660873478152),(1797,34088082022438),(1798,30239791325222),(1799,309517049676330112222100930606),(1800,37782842978067640652111918),(1801,10920711208807335788549),(1802,1860043276791988246),(1803,544992185599803414),(1804,11806740463773598007344),(1805,207264854499369),(1806,188023132840006),(1807,1441181021038223381),(1808,1333121018059104264),(1809,3209967668651878400004),(1810,1585447395251560456),(1811,25636487227),(1812,123709488029855)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696055,get4 s2696055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114a6d3c62d1065 0x37066d6863106fe 0x242a23ac4750ead 0x377e2278dd787c2) (w 0x17ca6fdc15b0f55 0x8ec0dc4e2b8aca 0x762716c1d903ba 0x3c40328453009a)) (q (w 0x182c2ed86109c5f 0x17862f085f29c63 0x21fa0fcc1f90371 0xcec3094e338b32) (w 0x76458881da9c6b 0x38de28b82d09623 0x38e61d283790c61 0x38ee2a2854b18ed))) (q (q (w 0xaba342c62d0d09 0x38aa71ec3190302 0x6240eb4e2b863a 0x390613a8b669c7f) (w 0x25426a7cd4f14a5 0x14ba599c8851666 0x307c1714e438396 0x7c5dd4e458bb6)) (q (w 0x7c01281dc9777 0x152c2a487569c8f 0x392e3378e2c9c93 0x39360ba8319055d) (w 0x185a727c21d03b9 0xcfc3264e518b06 0xa1c0ba88be8c9b 0x23c03048bf82fa)))) (q (q (q (w 0x179417c86149ca7 0x9b41328a529cab 0x26d618b89b484db 0xb82123c2470119) (w 0xe7272bc16f02da 0x1a41cd4e598082 0x3d45bb406986f2 0x2dde2b7819c81eb)) (q (w 0x275210ac0c30429 0x30c38749d58186 0xff606183fc8e1f 0x295a4f3c0c313cd) (w 0x30c4e34a578186 0x287e0618a1e938f 0x3a1a4c0c30691 0x30c4a6400f8186))) (q (q (w 0x560618014929b 0x30fa00cc0c30031 0x30c62d4c3f8186 0x31ee0618c7a98b7) (w 0x2dc26b7c0c31add 0x30c5fc4b718186 0x30e0618a4697f3 0x114a523c3bb072d)) (q (w 0x1c2a72dc0f706f2 0x4041734e5d801e 0x398619c897c9cbf 0x398e00780190de1) (w 0x1bda732c0190dd5 0x399e0078019002a 0x6472ec0151cb9 0x5bc0b582be9cd3))))) (q (q (q (q (w 0x3c00c86e69cd7 0x39be5eb8d609cdb 0x17e201ec0830079 0x169415445f98636) (w 0x348e29b8d229ce3 0x399600780151cc9 0xaa433482190699 0xc4c18c897c9ce7)) (q (w 0x39de07d86e89ceb 0x13f2738ce710be9 0x21c2ba4e7989da 0x39ee09d860b010a) (w 0x140273ec3150ff9 0x64c69145018aae 0x279c13e80b09a47 0x20c099813b0286))) (q (q (w 0x39fe04980b08287 0x3a061b88d631075 0x4d4042811f0429 0x3662741c9e70276) (w 0xd0c10a4e858326 0x13b46b04e87868a 0x3a266c9860a9ac3 0xaa2745c22b0c19)) (q (w 0x39b2746c3190302 0x547314e6d802a 0x15fe2bf859c9cc7 0x852747c2931a95) (w 0x6da586c9e7161a 0x6de57880f50482 0x397a578c0c70e15 0x743184e5f837e)))) (q (q (q (w 0x3ec08087049d23 0x3a5652b82c09d27 0xe6a74bc5830c25 0x22ac1bc84530082) (w 0x3a663b386dd0eba 0x3a6e6cc818b1d0d 0x3a6a74ec34512c1 0x2b3c69c4e9b865a)) (q (w 0x12ec7344e9f9ac6 0x8841544ea1896a 0x184c2ca834c9d47 0xc6c2f98a291066) (w 0x28cc10a4ea58bba 0x2bec1a64a339d0e 0x3aa62c1859a9d4f 0xd1474389e71d11))) (q (q (w 0x3a262d785b705d2 0x14b4567834519c1 0x2b5c2274ce18efe 0x3ec4234ad786ee) (w 0x7ec2974eab8202 0x14b2756c53903f7 0x296c2ce4eaf959e 0x3ace078862c9d63)) (q (w 0x3ad600f80271679 0x2c2275bceab0f81 0x36bc0fb4b098c32 0x1dfc12d8ace9b5f) (w 0x16dc17385391182 0x14e42ea4eb985ca 0x184466f881a9d77 0x63c53f4cdf955e)))))) (q (q (q (q (q (w 0x3afe470872e9d7b 0x1daa760c0710f45 0x106c3b54ec3892e 0x32b46634ec58832) (w 0x3b1e25d876a995b 0x32d25ccc0771731 0x2ba265ac69906e6 0x15bc10a4ae98af6)) (q (w 0x3b2e36187549d93 0x27da766c5790a59 0x160c68949f78aae 0x1bc2767c61300da) (w 0x62c10a4ed1817a 0x3b4e15e82c3052a 0x3ab25ccc27f1731 0x129c00c4ed59626))) (q (q (w 0x2d2c6894ed7892e 0x3b66090876a9697 0x1f02191c3230581 0x29e408b4edb82b6) (w 0x3b7e03882791dbb 0x3b860f681eb0171 0x343a5facbf5022d 0x129c7614d0f8952)) (q (w 0x125c76b8e5c9d87 0x3a9e19e8ea69cbb 0x45276bc2691d51 0x3b960788ee380ce) (w 0xe92773c5790a61 0x165463b4ee99b5a 0x1b0c3528e729dd7 0x3bbe0e08eac9ddb)))) (q (q (q (w 0x2cba3c6c78d0f05 0x2b341ac4ef19972 0x3bb67768788959b 0x3bce07d81010dd5) (w 0x176277ac1650275 0x1cec2b34ef78a76 0x16641af8c988e77 0x22442d08caa9933)) (q (w 0x752655c20f06ee 0xba20eac07104f2 0x70474f8ef9868a 0x3bf609081329df7) (w 0x35fa75dc2ef1d75 0x1dfa6bfc37f06fa 0x23fc4a84eff959e 0x3b9e1b88ee691ff))) (q (q (w 0x1daa780c27906a5 0x61a781c60b0ada 0x61e15582ad0632 0xd52782c7510b3d) (w 0x279c3ea4f0784e2 0x398619a8e609e13 0x175a655c57b1955 0x279c3044f0b85de)) (q (w 0x166452d84cc9e1b 0x22fe0bd88be9e1f 0x3c4642e8ca710b5 0x27b2789c059152d) (w 0x3c562c683f707f6 0x236c22880e91665 0x2c6a599c8ab12e2 0x16a428c4b1b80e6))))) (q (q (q (q (w 0x3c665678ca09e2f 0x2ae278dc7511ad5 0x9b278ec3710346 0x3c7e71681dd0ce2) (w 0x1c7a790c4b51cc5 0x8524b5c2af12d6 0x2ce44bb430f861e 0x26410a4f23850a)) (q (w 0x130612e84c09e4b 0x2dde2858b770a1d 0x221202dc05b0a5d 0x14ba442c97111b6) (w 0x2540594f279d5e 0xba40e3830e9e53 0x854260852e861f 0x130614c82d51182))) (q (q (w 0xaba795c5750c15 0x3a7c3f14f2d94be 0x55e07481569e5f 0x1daa187ce87061d) (w 0x4d409d81210116 0x1ad410a4f3193e2 0x3cce49189768d6b 0x143279ac0090339)) (q (w 0x3b9a79bcd5f044a 0xcdc5694ee78346 0x166a79cc6150c22 0x2b8c65e4f3b8e9a) (w 0x16440428f2895c7 0x3ca60ac8c5d042a 0x130279ece870e1d 0x130679e8e870b6e)))) (q (q (q (w 0x2a265e28a891785 0x38ba79fc62d1ce9 0x3b22717c6790df6 0x3a1c35a4ec98bd2) (w 0x181235ac60b0ade 0x20ca7a0c56d0962 0x16bc6af4f438d2e 0xef41e44f458c0a)) (q (w 0x15ec652882e8793 0x19408b4f478af2 0x3d2e03a8b809e93 0x18327a6c3cb0f29) (w 0x3b264f386091d92 0x3d2a7a6cf4d0c09 0x3d464378f4f881e 0x34d21f2c5db07c9))) (q (q (w 0x15cc30643c98792 0x3be27a9c9e7042a 0xd7c0344ef9838e 0x14ac0e58a969eab) (w 0x29fa7abc5910a5a 0x30c2745c56f1d16 0x16045704c3197f2 0x2dda570c4030d32)) (q (w 0x9a473a4f5986be 0x3d764e78b3c9eb7 0x3b227afc01f1c8e 0x5d41544f618952) (w 0x3a1c2138b709ec7 0x3cce7998a0c884f 0x241c1554f65869a 0x25f2483c2870676))))))) (q (q (q (q (q (q (w 0x9746db4f6782ea 0x78a6dbc09d0132 0xa4c42141e3849a 0x37b62338dec9087) (w 0x374a747c2eb1d1d 0x8742b44dd382b6 0x34fe2348d3e8ad3 0xff2769c6c91da5)) (q (w 0x15144a743fd9cd6 0x36de12b8db6929f 0x244a1a4ce6b0691 0x16cc72249138362) (w 0x6de00281b69c8b 0x28e265ac4031969 0x340a14a39978a 0x39ae196893c8287))) (q (q (w 0x142466d800918c9 0x16cc30585b9088e 0x39416184af057a 0xe41b74cdb865a) (w 0x1f163e287c89ed3 0x1ad23e4c1591731 0x5c474446b593ce 0x50e0ac81429733)) (q (w 0x2912744c075140d 0x7fe0ff87890b52 0x14aa522c57b12a2 0x252c2954f6b87d2) (w 0x17a475e82149297 0x4627b6c6b50b5e 0xc445844f6f80e2 0x33860e08ce09613)))) (q (q (q (w 0x3b1a7b8c5b305d1 0x27476c4ec7896a 0x15b4763815502a2 0x6ec1a28f71165a) (w 0xc44254815b1eda 0x2a14406409d8fe6 0x3b66111859a950b 0x28ce7438b251465)) (q (w 0xd3a31ec63d0cb1 0x16a44fa4b259e66 0x3b72656c0f3195a 0x6ac5224edd80de) (w 0x28b47108a52948b 0x3d767ae81dc9e67 0x25927b6c41909c9 0x3b1c2724f738b06))) (q (q (w 0x22044614f7582b6 0x2a440b381169103 0x1af47bbc8af1156 0x1f345b84f798d72) (w 0x1fcc4f389f11e62 0x3cc6134868c96e3 0x2a5a7bdc32d1da5 0x12d42714f7d8b1a)) (q (w 0x16dc1714495892a 0xba419986169eff 0x14bc29885b70af2 0x113c228837101d2) (w 0x1ec27c0c8ab11b6 0x16bc3044f838032 0x3e1e12d8e9e9f0b 0x3e260fe83130cd1))))) (q (q (q (q (w 0x3e2e160828519a9 0x26c27c6c3130ad1 0x2f14451861117e6 0x168c38e8789189a) (w 0x1d40be8a9e9363 0x38941448568953f 0x1b6c38e82ad0e3e 0x18e413189570e4a)) (q (w 0x464605865b0cbe 0x25aa38fc17d00ea 0x25ae0be89570e4a 0x3a4463c8c70225) (w 0x3b460082ac9f1f 0x2fcc51c4c018516 0x1c7472682ad0b4a 0x196431c895711b6))) (q (q (w 0x26227c8c17d0cb6 0xc4c18c87491066 0x1d2448c4f9382fa 0x2c94157833712ae) (w 0x333c035862d1f26 0x300443f8f910232 0x1ac316491982fa 0x2a246058f9300ca)) (q (w 0x300448c827512ce 0x3dcc4be491982fa 0x3b44634a899066 0xc6454448c7884a) (w 0x10b44db4c018626 0xba40e586e701ba 0x2b3c29749b79936 0x229e45381129ee7)))) (q (q (q (w 0x38f415781850195 0x30067ad8c009f23 0x2d3a7c9c0f108a1 0x24647a84b4f92ae) (w 0x1c7e38f886e9ea3 0x30047cac833069d 0x3e66036862d1f2f 0x44c08c8e3d01e2)) (q (w 0x1c7436186390d4a 0x103c40388c7099a 0x14547a888031016 0x197c2bc8c8a9ea3) (w 0xdc408c81a30a62 0x292403a840f1546 0x3d4441087f904ea 0x3cee5a78f3a9917))) (q (q (w 0x218a7cdc5a51d2d 0x302a7cec88b1a6e 0x9d40be8f9f80ea 0x21c469b885a9f43) (w 0x3e8c7d08f9c9f47 0x203469b88009f4b 0x208c69b88169f4f 0x322e6458fa71f4a)) (q (w 0x3d444108f4f0ff1 0x12844b58a309ea3 0x21bc43180750c32 0x28c413a8f9e9463) (w 0x19e45c54f9f82fa 0x29cc0b08a249f4b 0xc443db815b092a 0x46433086c106aa)))))) (q (q (q (q (q (w 0x11b430c84a100ea 0x28c413a8f9f10b6 0xdba24acf510a82 0x57c071844102c2) (w 0x11b41888b090b62 0x3e6a0b0c4a10c32 0x38f47c882ab1066 0x3b446d89570c5a)) (q (w 0xd5452686b90d76 0x1b4033878f02c2 0x28c6401880700e2 0x1eac2d980e3136d) (w 0xd4c1aa83331612 0x28c408c86610d82 0xd3c0768da6936f 0x255c33086bb0226))) (q (q (w 0x1b40338f910d46 0xde407884589463 0x255c4558f910556 0x28c408c865b0cb2) (w 0x9a413c878f02c2 0x200c40389b704e2 0x202c23686190fa6 0x3d4424a880d1002)) (q (w 0x40407d870a82c3 0x18242d88f710072 0xd5419983110f5a 0x68c33086c106a6) (w 0x1d413a8aa30232 0x205c23686190942 0x58441188210ff2 0x6e20b0cc8b1ea2)))) (q (q (q (w 0x164c49a44598086 0x2d3c46d8b6b055a 0x19e433b868112ae 0x11640ee449582fa) (w 0x191c337849514c6 0xc4c18c8989067a 0x116613a817d12ce 0xbcc55489191055)) (q (w 0x20dc3fd882d1022 0x3d0a0b0c51502c2 0x3d2c30b8c4d0802 0x1c7432c88db177a) (w 0x393403a81190c72 0x1d408c865b12ae 0x1256652857910fe 0x9d45248f1d1545))) (q (q (w 0x30ea24ac4951233 0x2ae4287893586e2 0x197c0d181730db6 0x13c408c8aa31816) (w 0x3e7413a80750a6a 0x12560b08535092a 0x20f24c4cf4f1115 0x9041738a5301d2)) (q (w 0xd541a983130666 0x5d40bd88ab0d82 0x302c32c86610346 0x1d44418a851546) (w 0x16e458049b784ea 0xdb40718447161a 0x28c63f98f3d1d56 0x222a526c41909c1))))) (q (q (q (q (w 0x125417b8837136e 0x18b473a82aa892b 0x3c403685a5067a 0x44c08c86110c2e) (w 0x1c4431c86a511b6 0x201c26688c70e3a 0x12642558e6c936f 0x202c20789b694c7)) (q (w 0x14d47d381270af2 0x5842788495101a 0x205c48c8820892b 0x208c3fc85351a6e) (w 0x13320b0c161092a 0x10b44a944959d62 0x2264089491981ba 0x1122542c4cd136f))) (q (q (w 0xdb41cc8b09806e 0x322e03a8bdc9877 0x10041c98dd91951 0x5b41724eb180da) (w 0x1e9c2664f4382de 0x3d4664587fa9e9f 0xd4a7cdc1c70429 0x202a7adc34f1eb6)) (q (w 0x1eac79e82171f32 0x18e408c8c8b100e 0x3b42e187690d86 0xbdc0748f4301e2) (w 0x1fe27ccc1610b7a 0x3d440b08f991916 0x170c3b486390226 0x5ec716416182c2)))) (q (q (q (w 0x3e6658089e69ea3 0x4ea7a1cf431e79 0x5527cfc08301c6 0x2e27d4c4bb012a) (w 0xfae04a815507d6 0x3eae2b683670a21 0x3eb60e082ef1d71 0x222c7d7c9011409)) (q (w 0xccc17786150f0e 0x7040748f711a96 0x1ada7d8c5db0b66 0x44c32c88ab11b6) (w 0x7047c286091f62 0x3bbc02e877e8d6f 0x8bc0d04eef8a72 0x44a7d8c1f11b16))) (q (q (w 0xccc7d8826114f2 0x16dc278860b05c2 0x3eb40748eef0b5e 0x704225853905de) (w 0x58425786b70c3e 0xba41998b2494f3 0xa142d58f8f1f63 0x356c0f94f8f8556)) (q (w 0x3ed612782149f67 0x16dc0b882e10602 0x3eb40f88eef044e 0x3ede0e0853905de) (w 0x29e418881c11f1d 0x56448a4a7982c2 0xa646c88233042a 0x28c19987a305d2)))))))) (q (q (q (q (q (q (q (w 0x1adc1888355069e 0x18c074848507fe 0x44c26584cd0f82 0x70475d87f30232) (w 0xccc4518f808d6f 0x3eb477785b705c2 0x704225853905de 0x1aec35b861f11b6)) (q (w 0x1a8c4ab86611202 0x1a8e0b08a790d36 0x1f6c7498d731d0d 0xccc76f87990f6a) (w 0x3bbc07485b705c2 0x14e41778f9d1d72 0x70422586a310ca 0x103c54246a382c2))) (q (q (w 0xbbc4108eb901d2 0x7043518823102e 0x300478346a382c2 0x29e631686b79f2e) (w 0x2e0438e806d0d86 0x3c441a840f099a 0x2a16418881101da 0x1334211840f1361)) (q (w 0x18e4455871d08a2 0x145454281130cb2 0x2e061348f90950b 0x1a8e3518a851055) (w 0x2b3a542c6191d75 0x16cc296877f1df2 0x3ae60e086091f0a 0x16bc278841b0f29)))) (q (q (q (w 0x3e3e0ae8ce109ca 0x279c043827d18b1 0x5747c78ec70836 0x3ae418881d50f46) (w 0x1b431c838c98b3 0x300430a862d0f12 0x176c7b88fb10666 0x14ca7c7c8830b66)) (q (w 0x1dac7ba8c5d07d2 0x3dc477c8e870ae6 0x3e1430685b30bce 0x3b1a7d8c7f30c12) (w 0x3ee65198ee10836 0x222c25087f318b1 0x7045b44c59950a 0xda4071844696d3))) (q (q (w 0x16d427887951f77 0x4047558b690b5e 0x2a14250844b18b2 0x56c07187d498b3) (w 0x1f047d88eab0942 0x10242cc4fb18942 0x1fcc7dc89609f7b 0x3ee6049834502ba)) (q (w 0x3aac04180790161 0xcbc13e80931f72 0x7543d1815d13ce 0x14dc4458fb10622) (w 0x1fcc0e087c118b2 0x2e645b44c59950a 0x3ec60e0800901c6 0x6141c6836315d5))))) (q (q (q (q (w 0x225c316855500da 0x2bae4418f8f1802 0x9e42098f050cbd 0x15543e487a31ede) (w 0x16bc2db8897061e 0x81456d430f8fe6 0x2c4c1c38acf1ab6 0x211c187852d0efe)) (q (w 0x2740ad8a171f62 0x2a1444584a10382 0x16dc48a8f56813b 0x28cc1748fa909ae) (w 0x211c3e480771d0e 0x1fcc0e08a171f62 0x225a187c15d0942 0x38c2d784f10f9a))) (q (q (w 0x404755815b16d2 0x2762508a85013a 0x7543d1844b061d 0x14c2187ca851116) (w 0xe9c48a8591152e 0x182c01c857509b6 0x1e42d785b509e2 0x4047558b691ae6)) (q (w 0x7543d1815d061e 0x12840e0844b013a 0xc3a04eca851116 0x279a187c09d0622) (w 0x16d401c84db122a 0x4047558b6900f2 0x7543d1815d061e 0x1fcc225809d0622)))) (q (q (q (w 0x276542888b0942 0x3cf451984d71dc1 0x2baa187c7c9011e 0x222c0e080ed01e2) (w 0x15d6542853710e2 0x182c0448e871ee1 0x225e07187cd0276 0xa143ec88c70c59)) (q (w 0x21c43f98e8705d2 0x104c12380a4918f 0x1e8c13c80711dbe 0x3e5c32088c70f92) (w 0x255c34c86430d82 0x196c32c865f0cc2 0xc6444588830226 0x15d444b8847007e))) (q (q (w 0x1fcc0e0815b142e 0x91e54285370942 0x285c44b830f108d 0x128454287f30382) (w 0x7543d1815d0a6e 0x91e542888b048e 0x4ec30580351b19 0x12840ad80e30f9a)) (q (w 0x14dc1238eab006b 0xcbc7dc4247950a 0x7543d187f313ce 0x2a1444582470622) (w 0x15d60718142861f 0x1e8c1878eab00f2 0x274123831103aa 0x2a1444588230942)))))) (q (q (q (q (q (w 0x2765428c590f82 0x27441b85391a6d 0x31a204ec1610d46 0x5cc1aa811904c2) (w 0x28ec7b84247855e 0x14b43bf8acf04b6 0x70425786091f0a 0xc3e2e187690c72)) (q (w 0x1a941878311048d 0x170c3b486c30c72 0x9c441942478382 0x19064758820861f) (w 0x50a123c247102e 0x6541cc414380f2 0x16f430f46a389e2 0x58404e8247112f))) (q (q (w 0x14c44608a86848f 0x228c30883330af2 0x236c4558f810b46 0x5cc1f98fb2918f) (w 0x16dc46082ad0efe 0x261a542c1c1050a 0xd4c13081f302e6 0x18c54282e90666)) (q (w 0x236c089811901d2 0x1a9436186390eba 0x2a160e085c30ed2 0x1f645168e5114a5) (w 0x3b471e831312ee 0x2e041a64a8781e2 0x1e7c543c0f1150e 0x1a94361879b0f42)))) (q (q (q (w 0x170c3ae88db0ed2 0x2bae77f852c95b7 0x2e061ae83590efd 0x7040b8820b15d5) (w 0x3a1c0c68d4495d7 0x40407d8b8105b6 0x1a943618a86831b 0x170c3ae88db0ed2)) (q (w 0x30067c38d3885b7 0x5341e78129088d 0x36443bf825d143e 0x3be42db85b91182) (w 0x56c19789e71d0e 0x3ae462cc4a10382 0x1e42634c4a10f96 0xd4420870b0f92))) (q (q (w 0xba477d83331d0e 0x285c41087cb0382 0x3a841e78d489ae7 0x16e43058ce109a6) (w 0x12846b985b30b6e 0x4a43b14d7382b6 0x338412e84d3029a 0x109c2db85b91182)) (q (w 0x180c19789e71d0e 0x1f2c0e0815b1ae6 0x2a146fb8c690942 0x58404e8a850f5a) (w 0x3d4c1b74129848e 0x35bc2d884410072 0x91e1748ef90686 0x16cc2dc88451b21))))) (q (q (q (q (w 0x1f6c47587ee8c07 0x12bc30f8603048e 0x91e0e08a3b0b7a 0x1ed4301c8eb0f7d) (w 0x16f4225846f048e 0x91e2df87690c72 0x279c0428543026d 0x3be474381eb03da)) (q (w 0x150e0e082e905ca 0x179c47483870029 0x21164f386091ea6 0x16ec0a4852100c1) (w 0x1f3411a8437026e 0x5221bc15b165a 0x23a411b83870116 0x312290c5e70bf6))) (q (q (w 0x46c151862d0842 0x4dc7c88e751a92 0x15cc11a8ed706de 0x148459684370aaa) (w 0x261c08a8021108a 0x6c3cf8adb007e 0x150c01a87a10f36 0x14dc0ad8a1713ce)) (q (w 0x1d443ae88db0ece 0x3be435284a90eca 0x7b40f581e90686 0xccc7b78e8705ca) (w 0x1da431c81c105d2 0x2dc56d40c58b7e 0x35240a4811509b6 0x7bc1b7813700c6)))) (q (q (q (w 0x3a1c1148573046a 0x56c2dc833305a6 0x136c4b78a328293 0x2d6a0f4c15b09a6) (w 0x6c04d80591b6e 0x7ac0f681e902aa 0x704225814905ce 0x134c0ad829b0b6e)) (q (w 0x16e429b8c651a92 0x182c30480351ede 0xaac156831102e6 0x14dc06282850b66) (w 0x1da431c86a50952 0xb6c08940c58b7e 0x1f7c17483330293 0x3140b787e90fde))) (q (q (w 0x1da431c85370382 0x1da431c8a3b0b7e 0x31604e81610b7e 0x16fc3b486390291) (w 0x44c0768eb28293 0xa146fe41e98fb2 0x524199883303d2 0x1eec3df87b71c7a)) (q (w 0x1a9431c81c1018a 0x58429b85bf0ed2 0x134c51940c5813a 0x1c2c63287c91a92) (w 0x1f2c01a8b2d0c12 0x52650b815d0942 0x5340f6812b0161 0xd144b0827d0126))))))) (q (q (q (q (q (q (w 0x16cc2dc814913ce 0x12843e585370a86 0x18c2ba412b82ba 0x40407d81150e16) (w 0x4ae250812b01d2 0x5261a7830f06a9 0x1eb47b7812b0f21 0x16fc3b48639018a)) (q (w 0x14dc123809d02c2 0x31604e812902c2 0x15641b084090789 0xe942ac8fbc8253) (w 0xd8c4a3412b977a 0x1b920b0c1850fb2 0x114441e8423158e 0x8d61e3836e83d3))) (q (q (w 0x29e2123c02309f9 0x1b0c418811900da 0x1da431c80f101da 0x204441a8be90b86) (w 0x394a04ec09d018a 0xa2415540c580ee 0x14cc2db82e08547 0x228c1b885790666)) (q (w 0x236c2288455121e 0x2bbc22742d39156 0x185c451857905b7 0xf160798a80861f) (w 0xb4407a8ecf140d 0x1ac431c88db06f2 0x16fc3b4875d1bd2 0x37a221bc0f3199a)))) (q (q (q (w 0x2fc42e185791b92 0x22bc43b80f311b6 0x10dc410452181e6 0x74428a83c50676) (w 0x3b9c4874437813a 0x1c2a2a1cd870fea 0x3a243fc455981ba 0x170c3b48639078a)) (q (w 0x1be221bc09d086e 0x3cc089457381ba 0x22bc6884575813a 0x27407985750cb2) (w 0x1be67578ab88aeb 0xc64157821906a9 0x22ac46d85428feb 0x44c32c854381e6))) (q (q (w 0x3cc2ba88230a72 0x3d6221bc437013a 0xfcc54b839b0012 0x14d455c852d06e2) (w 0x2e1a422c85b09e2 0x15d43fc882104ea 0x241a04ec09d086e 0x6da21bc31904e2)) (q (w 0x6de529862d0ce2 0x16422bac53905e5 0x12bc78648779e2a 0x107c5fc836e91d3) (w 0x14ca4a3c3c707d2 0x251c0618c3f07da 0x1f54272832f078e 0x16bc2d885e7088e))))) (q (q (q (q (w 0x13943ea8f4d064e 0x1edc0ad89478942 0x25be00a8a9692c3 0x30c1b3852f07d2) (w 0x16c42f485e7088e 0x31624c3c53709e2 0x1fcc29b86a31d56 0x3382540c8370f82)) (q (w 0x13c46b18b6900ba 0x20d43df8a858a6e 0x2b1c7668598958f 0x2a042e187650ea2) (w 0x18142aa83270186 0x13941ff89870c12 0x14dc25084f11d16 0x14b41f9896e930f))) (q (q (w 0x111c06183670a5e 0x13c42d885e90bce 0xcc43df496f8a6e 0x56c0af83318e8e) (w 0x25bc30483111502 0x13c429b8e8b130e 0x1f424b0c4a112c2 0x261e23787d1895e)) (q (w 0x30bc6e74ac78896 0x2b6e2d785b30bb6 0x170c2098071181d 0xd7c3e087bf0f16) (w 0x251c223815b02be 0x1f02577c4a10b62 0x13940ad815f0662 0x2bbc3048f4d0622)))) (q (q (q (w 0x307c56d43318942 0x2b6e2ed88ab11b6 0x3b1c21383691d55 0x1d742e187f30f82) (w 0x2bbe2d984a115b6 0x32a42bc842305b5 0x236c34c83b70c22 0x12ec3ae8e631156)) (q (w 0x20dc3d788350b86 0x17fc2238aef1062 0x16bc2d885db0bce 0x52216dc32f0942) (w 0x22ac22880f10c5a 0x170c3b4875d0d86 0xba44188837106a 0x4cc2dc84210296))) (q (q (w 0xf5c2628447027e 0x1e541d383ab079e 0xc9c06182db0c0a 0x13543ea8311065e) (w 0x35406b844b0662 0xb6e06987d30942 0x1d7408b85c31d81 0x13d416d43278cb2)) (q (w 0xdc42bc89108663 0x3c82488cd631a72 0x236c48887af0976 0x2a042e1875d1156) (w 0x25844b786091e82 0x14dc25084f11d16 0x274069833105b6 0x244456342db8896)))))) (q (q (q (q (q (w 0x1d74198c8ab11b6 0xb6c41588650b86 0x1eaa16dc09d01a6 0x56c0af8355166a) (w 0x18247a6831109ca 0x56c50187aa92c3 0x128465b87d50aaa 0x1f1c7cc87aa9503)) (q (w 0x2a0418887530ff6 0x56c7844a818e4a 0x20b43ef87b71602 0x16cc223835f1502) (w 0x1d7c36189610b62 0x258625085c30ed2 0x279c7a685b31601 0x1f040ad87d509ca))) (q (q (w 0x12844b088370fe6 0x1efc58d878a92c3 0x2bbe0ad815f0f56 0x1f1c3fd8b011ec1) (w 0x2b243d54b1b9592 0x2bbc27283ff1636 0x16c42d9844706be 0x30fc2234aef8942)) (q (w 0x1dc258dc5b10bce 0x9cc0ee477182fa 0x3a41694b5b80ea 0x1fec4f38f43038e) (w 0x109a607c32f0f8e 0x2a0409f882d0fbe 0x17fc223835f07a2 0xcbc2d885b31636)))) (q (q (q (w 0x12843e984d50faa 0x5f478f45ff8976 0x20b4078810f17ce 0x10847a18451106a) (w 0xf3c1eb8447027e 0x303c2ff86050f2a 0x236c5e288ab0a2a 0x1f4c26a87d5065e)) (q (w 0x371a2ffc0d30942 0x1eac3df87b704ea 0x1d743af89610bfe 0x34c2e187690d02) (w 0x71c79182a88bff 0x12ec3ea8b710622 0x236c4b087c109aa 0x77433c867712ae))) (q (q (w 0x21c403a827502fa 0x17fc41b888b101a 0x135625080d30fa6 0x179441a87491511) (w 0x5d407485ad1e86 0x10847168451054a 0x18b4223866f09de 0x2b241bc835f0c4a)) (q (w 0x34c28a807513d2 0x1a043af80d501ae 0x1d9c36e88ab0ed2 0xffc3ae88db178a) (w 0x12840ad8c0f09ca 0x9d43a344e58eba 0x13943d587bf09df 0x18247a08c350622))))) (q (q (q (q (w 0x13d425080d315de 0xd5a272c7670dba 0xd9c1da80150032 0x3a479e45ff86da) (w 0x30d422883b51cc6 0x111c2d884211e82 0x128425d84b50bfe 0x77415387468f2b)) (q (w 0x1eac3df827500ea 0x1a0406984e50f2a 0x170c3ae88ab0ed2 0x12840ad8a3089cb) (w 0x1fcc7b082050f82 0x135626a84e5106e 0x30fc00c835b088d 0x13961da8015001e))) (q (q (w 0x135604e82f709a9 0x21b40d18e9312e9 0x11bc55289530fa2 0x1e564318275095e) (w 0x35406b806514f1 0x2004069879480cb 0x170c3b487b50d02 0xbdc26a882b10ca)) (q (w 0xb6e04e844b05b6 0x20d2198c4c70661 0x1d7419884d591d6 0xcc434547958b86) (w 0xcc63ca88371116 0xcc23cac1c1118d 0xb6c198c09d01a6 0x1f941a288e8918f)))) (q (q (q (w 0x1f9646d88ab15b6 0x2b1a3eac1590fa9 0x1ad2474c4c701a6 0x140c5808f8102da) (w 0x235c2d885b90842 0x258625789530892 0x34c22588e908de 0x180c2e1875d098e)) (q (w 0x71c76489868c07 0x12bc263844b0fca 0x180e30184d48fcb 0x1f42474cfaf0ecd) (w 0xcbc7a147d192c2 0x2b6c169860901d2 0x112c23787d092c3 0x3acc08b47d1898e))) (q (q (w 0x1ae432c80650d6e 0x1f024c3c0d501ae 0x222c40689870fa2 0x34c30188371106) (w 0xb6c04e88c705ee 0x35c0788a7885b7 0xd8471c460381aa 0x18b23e8c39f073a)) (q (w 0x231e35b811700ce 0x2cb44f4c36f1b19 0xd43e6813b0116 0x28c60ad89e7161a) (w 0x21ac5e783950b31 0x18b435b85450a8e 0x36dc0aa4a8180ce 0x2a2608b80e91732))))))))) (q (q (q (q (q (q (q (q (w 0x18e43618a81022d 0x1d443af87250ed2 0x35c30185c30eca 0x170c3b486c301aa) (w 0x45c02284549503 0x35406b86030c5a 0x1b0c35b88ab0c72 0x1d7446d8bc50ed2)) (q (w 0xf846124ac78b86 0x2bbe22a890f107a 0x18b41428e8d12f9 0x2bbc07480f11df2) (w 0x24444378a310472 0x14545f38ac70fde 0x1a9425480d501ae 0x34c46d8bc50ed2))) (q (q (w 0x2b1e2e1875d1156 0x1eda577c06714f1 0x180c34c891103d2 0x1da436180d70f7e) (w 0x236c5e2875f0e4a 0x2b1c2e1875d1156 0x35406b88c6958f 0x20d43018639118f)) (q (w 0x170c3b486c31062 0x27416d861f158e 0x3aac0908c30958f 0x24c13e8a3302a6) (w 0xd14102815b0fe6 0x2dc1e884489637 0x2c6c26b84d31d8e 0x2c6e0ad809304fa)))) (q (q (q (w 0x22ac21183611951 0x1c419388c917ea 0x190c04680a4864f 0x180c31286bf0c7e) (w 0x1c4570832701e2 0x2c6c3d182790826 0x34c4388a310472 0x220c25480d501ae)) (q (w 0x1122046c88b0fe6 0xe1c26984b50bfe 0x14dc6b18a8516d2 0x112c0ad808d09e2) (w 0x7a2046c0d30952 0x1ae435d88ab0e4a 0x19c1bc88a8814b 0x20dc04687c0864f))) (q (q (w 0xb6c30f809d158e 0x4047be852e811b 0x2c0459d85b71182 0x404030463f838e) (w 0x1f41c3809b0396 0x22404285ff06ae 0x179c09d8573088e 0x1ad44f38b0d0b62)) (q (w 0x111c1b683568113 0x2cec2dc829b0202 0xd32044c0891602 0x19419981dd054e) (w 0x1fa43e38e5704ea 0x28c2321c6810d86 0x56c04485410c7e 0x18fe32187ee8113))))) (q (q (q (q (w 0x180c55281a305a5 0x2c04518464384ea 0x254c22485b90bfe 0x22426984bb096a) (w 0x1eac32187be8113 0x34c225863f0112 0x1da434086c30952 0x170c3ae88db178a)) (q (w 0x18fe17b809d0c3e 0xcf419b883d14a5 0x7741538175069a 0x1fec301827500ca) (w 0x22ac31f8831106a 0x1da43ae86c30d02 0xb6c04e80d70b86 0x112c04487c08c7f))) (q (q (w 0x20dc3f984a901a6 0x187c04682f70c7e 0x2e72046c09d05b6 0x108c5de8973067a) (w 0x392a16dc4011952 0x1b1c1b2463f8c4a 0x56c54289468c87 0x4fc2dc8ef89193)) (q (w 0x18141e783d7088e 0x3a844888adb1462 0x1d7445588db1192 0x1f2c22581c10b7e) (w 0x37444b043d78942 0x9d43b4875d0d02 0xf5c17b87f90b86 0x204404e80d31042)))) (q (q (q (w 0x23425088230f5a 0x170c3f2875c87af 0x274069833105ee 0x208c3d688110f96) (w 0xcc604683d7102e 0x321a1ebc0f11e91 0x106420d8121187e 0x24c48a815309b6)) (q (w 0x56c03180710f22 0x2a1451883451512 0x1f2c0e0815b0942 0x4fc21347e581a6) (w 0xf441e785b9040a 0x244464387631462 0x236c3f284d31d42 0x1da43ae86391156))) (q (q (w 0x1f2c069844b0b7e 0x222213c4a10f5a 0x187c250842705ee 0x1f2c04e80d30896) (w 0x23441187ad1022 0x3c419340898662 0xc9e6bd8d10811b 0x3cc6bc433181e6)) (q (w 0x1abc35887010f12 0x1f96466875c884f 0x208c464c0f30b7e 0x632044c0890662) (w 0x16dc62182e10062 0x1ed474981011d5a 0x1f6c7d682ef0382 0x14e469b844b1056)))))) (q (q (q (q (q (w 0x2941bc8a788063 0x3d1c1f0882d014b 0x2f1422a890f106a 0x22ac29c80310f2a) (w 0x3ebc360403191b6 0x20ac41a87958c06 0xc40748fad1062 0x34dc06a80d701a6)) (q (w 0x3edc44a40318a72 0x13e427e855502e6 0x13c46218fa306be 0x3eb477785af09d6) (w 0x14e469b85bd1056 0x351455d8cfa9223 0x13c403182e1031a 0x3eb477781170b6e))) (q (q (w 0x112c17781c115d6 0x20d24a3c0890a72 0x3a44a34961940a 0x1c8c48889611f5a) (w 0x112c01886590e22 0x12bc044809d01a6 0x11b467e87d28063 0x2a0c0ee49118c32)) (q (w 0x258670f81dc928f 0x197c330867d0d82 0x9d403a8a31822e 0x2a16069891110c6) (w 0x7740d1817d1089 0x26e433d8801154a 0x112c08786030d7a 0x9d442f8089013a)))) (q (q (q (w 0x218c4008a851002 0x22404e80d31222 0x29440148458062 0x9d451840a59016) (w 0x18e436089b100ca 0x236c5e2865d0cc2 0x29445584510846 0xf845e280d501ae)) (q (w 0x22ac22a88db121e 0x14544878579194a 0x202a032c8db1156 0x2f143ca40a58f2a) (w 0xb6c26643e191b6 0x2f1436e89011c4a 0xa9c0ba8f9485b7 0xb6c360867f1c5a))) (q (q (w 0x1894337862d178a 0x14541f080d701aa 0x43c07888db1156 0x19446d8bc5014a) (w 0x45c52c84cc814b 0xf8605287110cb2 0x16e426085d112a5 0x3a0c1028ef91e86)) (q (w 0x1fbc3df87a102b2 0x13342428411081e 0x1c441f080e90996 0x131c069844b014a) (w 0x261c3ca8064814b 0x29441888350ff6 0x21140188089013a 0x3ad400340318662))))) (q (q (q (q (w 0x23542288379084a 0x1c544dc87111156 0x2b22032c40f099a 0x3eb452a87f9004e) (w 0x26e403280e901e2 0x205c20784cd0e2a 0x205a052c0d31222 0x3cc069891100ca)) (q (w 0x27441080a51022 0x45a018c0310112 0xcdc3a440658cb2 0x27a2044c355069e) (w 0x4ec7cf8e7b010e 0x3cc3d7409d895e 0x1b0c3408960814b 0x103c13a8b6b07c3))) (q (q (w 0x108c22844c180ea 0x16742b085528f2b 0x1b9413684090b3e 0x154e2128ddc84db) (w 0x3d7a422c1591d05 0x9d448d490f804e 0x9e43c74911881e 0x2cd4405496184ea)) (q (w 0x20f4136498792c2 0xa0a4d8c4510846 0x23c0594283956a 0xf1c1f680148167) (w 0x28c62e187c093d3 0x250207bc0f7172d 0x25064b5875301a6 0x27263a989c9055d)))) (q (q (q (w 0x352239fc68d0e7d 0x10ac2204a5586de 0x334a544c499150b 0x30a252fc11314be) (w 0xaaa563c2870356 0x19644ab88ab11a6 0xb8256dc1130cb6 0x11fc0aa4aeb8b72)) (q (w 0xfae04983eb029a 0x23ea23fc5ab089d 0xb8417181a301d2 0x2d0c311843291f7) (w 0x2cb679681189637 0x27d416785a719b1 0x11024faccad0b56 0xd8c27e4b3b8b62))) (q (q (w 0x12ac6be4b7182fe 0xe452a4b978932 0xa343844a558942 0xddc07989f49733) (w 0xe1c29949f58356 0x3a225cec58d0392 0x16c452a4a9d953a 0x303e2d88d48979f)) (q (w 0x307e65b860918ca 0x2b5a612c2b701ce 0x33d4643842106be 0x2cd45c54ad788da) (w 0x3d340fa8bce966b 0x128468a4c298942 0x2d445444c2f88da 0x140c6074a898bce))))))) (q (q (q (q (q (q (w 0x140e2508cb70c12 0x545a8c3b506b5 0x246443685b11e82 0x303e25085ff1a92) (w 0x30c623685031a6d 0x228a61ac0d30229 0x2b5458388910592 0x228e3ae88db1156)) (q (w 0x3a346ab4ad58b86 0x31665f585ab187f 0xd4a634c7c5102d 0x224451c426384c6) (w 0x2f6a656c4230bc6 0x1d1c7c88569054a 0x15a62e187690d4a 0x98a666c06b1c41))) (q (q (w 0xddc51b4263867a 0x20ac74982e899b3 0x314a670c3330676 0x1d744b8875f0e4a) (w 0x2cca629c7650ea2 0x32aa599caaf0b46 0x322a107c20f0b46 0x32ae2de846f175a)) (q (w 0x1f2a59dcb3b0c11 0x32b434b46c98d92 0x133462688330f4e 0x22ac46d8901069e) (w 0x1d743b3826b0d86 0xc442e187470ed2 0x1e9e475880b10fe 0x32aa656c20f1009)))) (q (q (q (w 0x132c24286090b62 0x24043d3880b0896 0x1e9e47585c70ece 0x2b9c2aa853f1e89) (w 0x2fba655c5bd0a2a 0x1c944a087710b62 0xc4655885c8ee3 0x1a943a8877110b6)) (q (w 0x17043b4875f0eca 0xc443e2832f102e 0x1e9c400886304ea 0x2506018885c8ee3) (w 0x25023b8c4af0ee1 0x218c13a855515ce 0x1d943a882a11002 0x183440b87a70b82))) (q (q (w 0x1dc43d384af0f8a 0xd3c1388e608ee3 0x1f3444a47a786aa 0x1ac6d647cd895e) (w 0x2fbe035838c9283 0x15f62be837d11c9 0x32ae46d88ab1e9d 0x2b2a67ace4110fd)) (q (w 0x2b2e25780e5065a 0x1dc626388970ee1 0x162e30882490b15 0x144428984f10a7d) (w 0x7741af855502e6 0x9dc0398b1f0b3e 0x225e31086c684ef 0xddc2108caf0735))))) (q (q (q (q (w 0x39bc22a4b1f9122 0x33ee44883770b4e 0xd6a0f1c1e305d1 0x15ec5de4d15802a) (w 0x19c44dd86e49adf 0x224467d85a30846 0x236c5e289711156 0x35e61b981e89ae7)) (q (w 0x35ee2a389e310e9 0x361e2a285471c65 0x18c26c8c0810275 0x35ca6dbc0d701aa) (w 0x1d74464877103a2 0x1d9c4808c4d0b8a 0x236c59947718b8a 0x6141234b339662))) (q (q (w 0x35416d4247871a 0x18e47588119071a 0x1d7445588db0ed2 0x1d9c4808c4d099a) (w 0x21d440d88e90b8e 0xb6e01885c70ee2 0x1f123b8ce871cbd 0x131c2de88e98c3e)) (q (w 0xf1c28542db85b6 0x397c73b4d738796 0x6fc32a8f7a9b8f 0x195642182eb0376) (w 0x1fec1bb833b1bd1 0x9cc7094dc9900a 0x1bd4362841706ca 0xe741dc868f0dca)))) (q (q (q (w 0x12bc58f44178736 0x16f4225846f00ea 0x1d9c36e875d1156 0x217416d88010b82) (w 0x31c420b46c585b6 0x105e44885a70846 0x38841b18be71389 0x200a37acb431af6)) (q (w 0x16fc3ae89710762 0x3a445bb4b439016 0x152427581ad074a 0xee434c89490a3e) (w 0x33644848a2706be 0x1b744b888ab06ee 0x236c2bd8bbd0ece 0x21ba5bbc5c70eba))) (q (q (w 0x25c43b486810dea 0x1bd62e0875d11b6 0x18c436683b106c9 0x76c0ee81ad0052) (w 0x289c1dc86f504ea 0xddc03a890919b2 0x25c445587690d02 0x17043b386dd0eba)) (q (w 0x3a443046f59686 0x2524553851f0b42 0x25c44058dc90af6 0x21861bb875d11b6) (w 0x105e1bb84171041 0x33d403a8a2716ee 0x14fc16d837710c2 0x1a042de82f709ea)))))) (q (q (q (q (q (w 0x1d744b888ab0ed2 0x1d943a887670dba 0x1b3229fc6f50b8e 0x1f1429f48619b5a) (w 0x16741de868e8a7f 0x6d4138866f15ce 0xcdc19e833b1aae 0x2ef42d080491186)) (q (w 0x15ec4a48aa70a3e 0xddc403880b0d32 0x367a461c8db12e2 0x77420481ad0052) (w 0x1d466c8a27154a 0x28ca5a1c3771212 0x134c1ad8b350202 0x321c116803302e6))) (q (q (w 0x15cc09d8b89088e 0x105c19680e502b6 0x1d466c8a2706be 0x16f43f787bf106a) (w 0xddc27a84a105b6 0x25c445587690d02 0x386c67a87670dba 0x1d743b287511186)) (q (w 0x9d45a144178b8e 0x1b743a888c3082e 0x1d9c3b286811156 0x13d42e387690eba) (w 0x105e362853f0dea 0xcdc17380e91361 0xd4c13a8ae10666 0x206c0bd8d2b105e)))) (q (q (q (w 0x201413a887505ee 0x399c2b6851289a7 0x144e25d84b50bfe 0x68c0b98a2b09a5) (w 0x1d4403a8aa503ba 0x1b0c35886811156 0x171c3b4875d0eca 0x105c402887904ea)) (q (w 0x40417444178b7a 0x14fe10c8ae689a7 0x355c4a7827115cd 0x15f45978bbd06fe) (w 0x25c446d875115ca 0xcdc2bd875d0eca 0x169461f46c5867a 0x2cbc472861106fe))) (q (q (w 0x113a37ac33d066e 0x1a9428b845518b2 0x1d744b888ab0ed2 0x2fac07687089187) (w 0x25dc4c785871d1a 0x1da4352861717ce 0x1d7446d89711156 0x1da435289771326)) (q (w 0x369a4bbc75d11b6 0x114446984251d1a 0x2f6c1e08568931f 0x20cc73a818109fa) (w 0x3b4226862d0eae 0x230c28e837f131e 0x1a945e286f50c1e 0x22ac3af87250ed2))))) (q (q (q (q (w 0x228c3ae88db12e2 0xcf419b84ed0b8e 0x1c943b48639048e 0x91e27685c70ebe) (w 0x1d7446d8bc512ed 0x13f60368c18889b 0x189418c80d70555 0x3c42d5866f0c8e)) (q (w 0x1a94583889119f6 0x22ac48489710ed2 0x18b22b4c5c70eba 0xdfc22a460f81ae) (w 0x109452e464781e2 0xddc4848d708deb 0x91c5e286c48eaf 0x171c451875d11b6))) (q (q (w 0x171c2f681d1089a 0x20d44b18820848f 0x228c12383b1089b 0x91e2e3875d12e2) (w 0x1d1c1388d571645 0x228c435875d12e2 0xcdc437857b0b8e 0x1b160e88311067a)) (q (w 0xabc08c80210195 0x1554573834b04e2 0xcf43e6889501a6 0x1ba40df81011ee2) (w 0x18e436280350ae6 0x1d943a887690d4a 0x228c416886f10d6 0x1edc0ad84a10b8e)))) (q (q (q (w 0xb6c20b824710b6 0xdfc55340358666 0xd46fa40cb81e2 0x15ec06588db12e2) (w 0x1d7420b824710de 0x371c17340358b8e 0x317c42186551d36 0x1edc41680351032)) (q (w 0x171c45182470fbe 0x184a01ac41703a2 0x15ec4b888db1be6 0x1a3c2b08ae6848f) (w 0x6d46ab866f04e2 0x1a64553851f0092 0x15ec5de897106ee 0x1d8419e833711b6))) (q (q (w 0x25c44a485490b7e 0x3e221bfc2470af6 0xcf42b445618512 0x1ac4695875d1c02) (w 0x3c42b085c70ed2 0x24241bf887f160e 0x34ac27a88ab0d4a 0x171c3ae87690d62)) (q (w 0xd620b803503a2 0xd4451837f0899 0x105c0e885c70eba 0x21d45408878806b) (w 0x5840f4444d806a 0x1d7c39286a5089a 0x22ac43a88790d32 0x21a42df875d0ed2)))))))) (q (q (q (q (q (q (q (w 0x5846d341e9806a 0x3b43018a871c7a 0x1a9436181e901e2 0x21d443c875f0e4a) (w 0x16fc3b4875d11b6 0x2eba0f4c03510d2 0x11360ad87cd0b62 0x1586250832d01ca)) (q (w 0x37c0c587710ded 0x3a741968f7b1b32 0x3cc417884305d6 0x206a2b4c7e301d2) (w 0x21743dc81e90ac2 0x231a0f4c2db006a 0x163a2b0c87910ea 0x9f448a825f0832))) (q (q (w 0x24e0dd83450126 0x3e7c10a87c90ded 0x279c2f485730cab 0x1e7403180930d6a) (w 0x1f8c2b08f6f022a 0x144a2b0c15b0942 0x3a7451981ed03ce 0x56c3f182050126)) (q (w 0x279c2f486548127 0x3dbc3ce80930d6a 0x15840748603142e 0x21e425087e310ea) (w 0x105c695882f02b6 0x1b0c0f482db10ba 0x171c3b486390d62 0x20ba049c0350f72)))) (q (q (q (w 0x258c19680e51f16 0x24c40d81930ad2 0x171c3b486b10f72 0xd601a841703d2) (w 0x24e29586a70a59 0x11520f3c0310069 0x23a40f341e99af2 0xcec29041ed8b7a)) (q (w 0x182c5aa82c085b7 0x1eac64d8ef8882f 0x2dc0278a6a8a27 0x9d45c545218176) (w 0x1f1426e8aca8ac3 0x15a60f681e70b7a 0x105e20b83cf0c15 0x321c2d885b9065a))) (q (q (w 0x15a40f384a10ec6 0x15a60f380e503da 0x28aa269c1cb09a5 0x2da43e7465582d6) (w 0x1132347c01302e2 0xcb45bd87af0942 0x15a40f381ed1192 0x182a226c1e701ca)) (q (w 0x15a62d985b919d2 0x182c284c5090581 0x2e242b482bc8b67 0x1a9e1b685108ad3) (w 0x79a2d9c32d0b65 0xbd42b486c5865a 0x79c25085bd058a 0x1a9a2b4c44d03da))))) (q (q (q (q (w 0xa4c28946a78336 0x305c1ad47618ff6 0xd0c4f98c9b1352 0xa4c10a87ab0bd2) (w 0x113427887fb0ec2 0x4043764761806a 0x3a1c0ae82e90ae6 0x68c41a87bf0526)) (q (w 0x1d40ee81d904ea 0x1da43408761166a 0x5cc0cb819b0b8e 0x16f42b486c51712) (w 0x11340f681e70942 0x16f432a81e701ca 0x94c0f9456983ce 0x85458988c103e7))) (q (q (w 0xb6c59842538186 0xa54129835685b7 0x25bc2d94253852e 0x94c0f684a10896) (w 0x3af40f381931a46 0x13c42b485370d46 0x79c0728035089a 0x79c16d868e83cf)) (q (w 0x11342b485370896 0x83c4054035806a 0x27d43fc41e7900a 0x2b7441a41ed9036) (w 0x7b619881ec84a7 0x1c4445589710ead 0x26fc266806700da 0x1304524429586ee)))) (q (q (q (w 0x9ec3158690889b 0xd4c7c68cbc8ad3 0x380435c8723069e 0x101c58d81a702fa) (w 0x16ce03a8377137e 0x188e1d8862303b9 0x1d429e8f9d04ea 0x217442d880102fa)) (q (w 0x1d244d78e208c57 0x18b419b88331cea 0x1c7c06a80d70b66 0x2c6c0d381ad10fe) (w 0x79c226886f00ea 0x1162226c5ed06ee 0x21a440288790982 0x18ac0f6844d10ea))) (q (q (w 0x2b7441041ed806a 0x7b60f6881b102e 0x19da226c4c71f4d 0x5f413a81dd1316) (w 0xddc01a88711116 0xd42268d5d00ea 0x5f403a8622889b 0x21c4406888b04ea)) (q (w 0xd429e844d0c32 0x14f469b444d83da 0x7b401a844d10f6 0x22ac36d8b1e889b) (w 0x34c08c86590cbe 0x1fe4236807515ae 0x128422688231036 0x37820f6c03503da)))))) (q (q (q (q (q (w 0x1f140f6444d81e6 0x336a2d9c61f08b3 0x2514129862385da 0x188c415425386ee) (w 0x16cc0f3894504a6 0x27820f3c1ed06ee 0x244406982ed0526 0x9d45c38f4b105e)) (q (w 0x21744028879081e 0x7b401a81e710f6 0x270c66e8c8e83cf 0xc445a241ed81e6) (w 0x1a5c419834d0c26 0x102420185550ab6 0x1e1469a859b177a 0x25c439a86c30e96))) (q (q (w 0x9d42bd83b10e72 0x21c4406887b1116 0x128422c86191106 0x38220f3c03503ce) (w 0xc40f3407380e6 0x104403942538f8a 0xa24331407384e6 0x116613587491066)) (q (w 0x79c2d9c2a10061 0x1e8c5e880728c47 0x3941968bb5145e 0x208c01a880d095e) (w 0x1ce01a88650c46 0x103c13a84f71679 0x13de3a886db0cfa 0x105a311c33b0ff5)))) (q (q (q (w 0x2e3c22485b10b72 0x39466d832d0b9e 0x79c0188417895e 0x1ce039825384a6) (w 0x94c01a8edb1595 0x1ce0f3803100e6 0x79e43f840f1b0d 0x462315cd4705cd)) (q (w 0x117232ac63907c2 0x58a347c42908ce 0x4143dd469181a6 0x1c7e46e8c768d8b) (w 0x20c442886c50c4d 0x1c8e473890a8d8b 0x214436284b90f75 0x1d2623484608d8b))) (q (q (w 0x79a3abc40f16dd 0x21fc20784cd14b6 0x6a2362c6c510be 0x3bac30941a9834a) (w 0x1a6c35288db0ef6 0x177414382ab120e 0x1dc625d8a4c8ec3 0x1f2625d8ce709c1)) (q (w 0xe3a421ce1d18e1 0x228e22f8461097e 0x35c0d48b59059d 0x3bc2461c28701aa) (w 0xd52463c3410362 0x181418885550c76 0xb74296463b8c12 0x1b41438dea91d3))))) (q (q (q (q (w 0x2fa45ee87eb0082 0x5bc0b885ba920f 0x251602f82e8922b 0x1d4219823b03b9) (w 0x8b46af443382fa 0x5b47cd49638a1a 0x2d324b7c4f10a66 0x5400c83b506ae)) (q (w 0x33b24bbc41b17f2 0x12e4687498b896e 0x264e0048108931f 0xd5a4d7c5810c2d) (w 0x44a4d8c10701fe 0x13ea00fc117003e 0xc7450c41838306 0x3aac17449c384d6))) (q (q (w 0x7c31849e18526 0x1af44578a9116f2 0x28c26649f38d72 0x35b432c8711022e) (w 0x1ae250bc35301e6 0x21fa50bca171ada 0x187c3064a1996ce 0x13c429a852a9457)) (q (w 0x1e040e98782945f 0x13b42cb857b113e 0x127c22041d38aae 0xc7c7b14a4d8bfe) (w 0x3934753875a94b7 0x1d7436186a511b6 0x121c1d24a5d8ed2 0x2fcc2658c4d1503)))) (q (q (q (w 0x1472543c68d0bba 0x2fac08b8043008a 0x250e0728942808b 0x24942e18cc91791) (w 0xa3402187089597 0xb34168801f022e 0x1ac45bc86391596 0x2efa021c5c30ed2)) (q (w 0xd6c22e470991ce 0x17745304acb86b2 0x104c13b4ad78676 0x1a343a0856a84ef) (w 0x2c1e29a850e8ad7 0x71c387825b1a4d 0xc6c1a6470f840a 0x2cc613a8d58963f))) (q (q (w 0x46407480d307f9 0x14e46a24b43822e 0xc3ff4b4585de 0x5b40b8852e96ab) (w 0x2da601a881496cf 0x5e465e821d03ad 0x1d7c39287690d02 0xddc20788d496ef)) (q (w 0x1be629a86f8976b 0x7ea5e8c41b1a51 0x7ee0b8816d0026 0x291a5edc4a30881) (w 0xf0c3834a47877e 0x2fc619d8bf097d7 0x268260bc27515ad 0x30662df875f116a))))))) (q (w 0xed261fc56d0a21 0x320c5534c59885e 0x31c646d857b1b7a 0x1b26188831b0d91) (w 0x9d45258d3306a5 0x1497 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1026920227353051177),(3,234198726703366148),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,18790662149),(24,139103724535895),(26,16979533911),(28,120960776290437),(30,7231862348606625349765),(33,4464589481486764572694),(34,13209129821303330324487),(45,8560329705973257265287),(50,27649032200),(52,1477228511097069575),(57,139103523110999),(62,11275468937),(63,125358822563987),(68,1819630178432155689),(70,712711),(73,8781695141208057888974),(78,9335079425376905232529),(79,113260906021007),(82,100066162040855),(89,62870046294216368882516103),(97,1040433780048076967),(98,59848063818106017361830023),(101,1860047126156468231),(104,118209647992979),(122,1396163717401862163),(123,11437373169107428777991),(147,9187550532977523703905),(148,15827815377532200001548),(149,1010274538049956106892246556750),(150,7674638250120938897544),(156,53331683213320),(159,8228238736213790589068),(161,626464157034196875981207249029),(164,1819630178902294588),(167,68010268423848631332905102),(171,8191210140077751648279),(176,13135468944695324999685),(177,139103322169492),(178,16913375373),(179,12618969110134265028615),(180,136904097587350),(193,13134568224772871004165),(195,762659319474213650280250245124),(196,10773348927599370608644),(198,4706091014078297540169694620868744),(206,810742502202318980),(207,1026915284316102788),(208,1026919682631049348),(212,262460819782225059435908317188),(218,10846928735012546469894),(219,4516322870451773115204483610472812604219768836),(220,10847144912193109417990),(222,4169401053806370037768),(230,819750800968704134),(231,1035923583082487942),(233,563012082741321769),(234,62126433665041),(240,1585329198691262513),(241,69520245214845787398389897),(243,24696938593),(244,881516675298209404272649617412),(246,6912925751),(249,72241877799447149084442760),(250,1153060607324987597),(252,10847144912193042309126),(253,127558852722851),(255,14130701413049537323046),(257,18791718953),(260,8389320759),(263,7584145495),(265,126457663250575),(266,102266259734690),(282,125358352932996),(289,1396146124410445839),(291,1860048775423909950),(293,128452426897000134244352014),(296,557135889458790364289495687303),(297,1139547610224590935),(305,21475221545),(310,980559736458867315306297507881),(311,175925887344657),(315,7464738912279247193432722392817681),(321,105015240016016),(328,21475860539),(330,31133455853812146300698664),(335,837769598330101906),(337,1387141674538803220),(344,563012082740944949),(357,1396149423549374502),(361,124830114099735463992156182),(364,277331515939669833294834925612),(365,1044962115263848503),(367,8523364128893101547655),(383,262462330902642123870004674578),(385,1135011022027194523),(389,124258908332187),(390,175925887311889),(391,115465034386599273395052606),(400,1013422626436186257),(401,842272648067317908),(403,47832447229974),(408,5838921781),(420,828762948898046100),(424,209461126332464),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(439,125358017388676),(442,1612350795918622799),(447,124826055496239688580513832),(453,126458200178887),(454,153935184723973),(455,126457663250566),(460,1044961022799282309),(466,1837526928123871308),(468,923326993851793540),(470,932334193106534532),(472,1612350795918647383),(473,986377388634980484),(474,119860593524899),(482,66526292402229),(484,61147003104704681321083656176239214633),(491,153937466695687),(493,62128917102660),(496,15975119085003753037832),(497,1022653937483565694363330273350),(498,1153060607592718397),(499,15680227902597896912910),(501,37222724788103240020365959704943403144),(510,6789226077373397647508),(517,15054128499942889439329),(518,1585335794821341201),(523,1157564209167106229),(531,20871569463),(537,1333121018596024361),(539,508936998019768340),(543,8560320698775277699221),(550,5839044663),(556,122105418761066291059302436),(570,15237452008780970213426),(571,15237560094622271291418),(575,188022327394355),(577,9224385468831423414426),(586,508967237542608944),(608,508960087763918869),(617,8523251546600273862791),(618,100063679094838),(626,8412706209390170570900),(631,66528037273641),(633,110016271317446433922424869),(635,15680241424942858838024),(638,180326685523973),(639,517288350901202567492977914605763867754500),(640,13134644792563807584292),(641,77380587557302186574282940),(644,71637304308265030409142420),(649,69822218392812764749922344),(656,62870636630570120693031052),(660,1135044010866114776),(671,13577312604388663336997),(673,1860114204955697207),(678,1441220607819104301),(679,193528878473313),(680,123709152592020),(681,188022327271443),(684,810729855536627764),(688,162735304548388),(691,13429734148748914294828),(692,277330607474187983474303238160),(693,307042076882518952194490089516),(697,990895282853240979),(698,9187528014426543669428),(699,138554371571884),(702,13208377720165559361615),(703,13577312601638340788271),(709,115465919339359775612321855),(711,16040902862),(712,16040706222),(715,210015110439015),(726,1878068121400131634),(729,139103723774005),(740,14021128846212858519629),(752,1711436585125773371),(757,138555311210682),(763,1711436585126035516),(764,1711436585126035509),(767,125908712800453),(769,96718235010760385149198357),(775,1823986987552620550),(784,213856219611140),(785,100066832932904),(786,216055242866692),(787,123709958054038),(788,21542125576),(789,69520835582720337681768598),(790,222652312633348),(791,8117553784115428581524),(792,224851335888900),(793,7748447747163028619411),(794,15385147558008749203476),(795,32988570238984),(796,3547417),(797,77380587633858424919949360),(798,1265541735216627734),(799,6003845798770920023015486570676228),(800,98964167467060),(801,1747451636101980164),(802,3547409),(803,188023401275399),(804,114861087508179586625601596),(805,3252501),(806,25636069431),(807,3318037),(808,3350805),(809,3252503),(810,1950087778931122184),(811,3318039),(814,18790817814),(816,3514649),(817,279256165802983460),(819,3252517),(820,6247229764068414440926157362839558),(821,3350821),(822,3186983),(824,3252519),(826,3350823),(829,3449129),(830,3481897),(832,3547433),(833,14646976032994075500562),(834,17531416866987303042596868),(835,14020088513050473963612),(836,1751958535203831884),(837,27649777761),(838,1842030525603495980),(839,123709958054086),(840,139103322169365),(841,3350833),(842,37480611536681379645997132),(843,1824016129241759820),(844,227056735150159),(846,1265544484197122068),(847,3121461),(849,1044962122512277637),(850,3547445),(851,1062975421308903557),(852,13134545706772720951337),(853,3449143),(856,3547447),(857,37480611392548597437677612),(858,626473226191728011716364353695),(859,1819630178902294581),(865,3547457),(866,7181353014),(868,101166009524285),(869,3318085),(872,3318087),(873,3318109),(876,563012082741321798),(877,3481929),(878,3514697),(880,224307217989731),(881,80273342496875),(882,1783483732595425356),(883,756685010740740136),(884,1026900988382969956),(885,1134987379439861884),(886,80273342496880),(887,963850593599782998),(888,819735405523927094),(889,277330608876325199904686833680),(890,22951944211),(891,1035908187637710950),(892,9187519006130528698534),(894,3449175),(896,3514711),(898,1008886589873487968),(899,3911142140323983638604),(900,1396182408629723183),(901,810728206269186100),(903,8560329682882506645654),(908,1711436586065731629),(909,65591494578024475350147206),(911,1724947384947802165),(912,1031448572636463213),(913,8389599342),(914,3416421),(915,3449189),(916,3481957),(919,14020088513050473963580),(921,3449191),(922,3481959),(925,277331515939669825596911108140),(927,277332120402588641210264829996),(929,1477234009393643528),(931,8120664112),(932,1121514518809723030),(936,3481969),(937,15385039458423552778281),(939,67077793439841),(940,262472608100405039658971807788),(941,6247244619348885847475057709973510),(944,37783101106373986005458964),(945,1139534415280095380),(949,1117012568181407864),(950,563012082606710825),(952,68010194893606652984156305),(953,68726859554903),(958,3137845),(959,8560329705973257527465),(966,1724939137335443543),(970,188022595969046),(979,14906410425567597264951),(984,86871217586308),(990,262474118076930293647676858374),(994,17181941941),(996,557139516568425717738950090902),(998,9335178526560819085460),(1000,54500498012690629842802972243997556740),(1001,9445872501804441993364),(1002,633901773084911518937993347217),(1004,11363649242107861958661),(1006,1333122117302255623),(1008,1153058409375260841),(1010,25300492310),(1011,140754468692149),(1013,544968543817842708),(1014,1153060606586691772),(1016,1153058408301519029),(1018,1441321209106374676),(1022,8120680508),(1028,1657386792527724585),(1033,1657393389933207569),(1039,9445746397716005183648),(1043,7220787912409933663545093641322532),(1049,222108462866476),(1053,1035926876180766772),(1054,1788117074393088004),(1055,126455917699124),(1056,66528037290001),(1057,108211478892374324280942662),(1058,76472675441733133778714769),(1059,1116972980930379896),(1060,11363649245956354228265),(1065,14094924823110015828030),(1072,178676478173188),(1078,125908847100037),(1083,72241840937486947433308310),(1088,115465624150921100168511526),(1090,227056735281190),(1092,2535563673064669874986708757757996),(1096,188023401275474),(1097,1540287703248683087),(1098,139105000063164),(1099,178671847522308),(1100,2892057),(1101,53332488126472),(1102,855785096552554646),(1103,563012083076882480),(1104,25636610110),(1105,69521204589670399349014662),(1106,34156213174253781957345348),(1107,47833453608980),(1108,47833453608968),(1109,3383639),(1110,3210102802482377187369),(1111,3383607),(1112,279253416017051656),(1113,279253417023684628),(1114,3416445),(1115,3121505),(1116,4612235516962065317968),(1117,563017030879158364),(1118,563017030409396301),(1119,6287809437951800097015480319098886),(1120,1071984270166614182),(1121,8052884167512744383904839171907605),(1122,1711436584052031539),(1123,4501501006575768625199),(1124,8120885303),(1125,1396183508611162134),(1126,27716411414),(1127,188570405363734),(1128,1013432525396541492),(1129,188022327238678),(1130,436896997980028950),(1131,9445872506202152960148),(1132,1396149973036736534),(1133,3383679),(1134,3137917),(1135,391858251719172118),(1136,3121521),(1137,4612194984565821636688),(1138,1612349146651205702),(1139,3137657),(1140,71939646596776408280129687),(1141,8121098337),(1142,25568968752),(1143,277332120402588647808677019694),(1144,855785096552300595),(1145,67077592064092),(1146,25703489616),(1147,27716960318),(1148,21542944830),(1149,57430765657770606170251351),(1150,436899747228958790),(1151,197369921331262),(1152,3514721),(1153,23689936956),(1154,21542740048),(1155,544982837938790420),(1156,188023401275411),(1157,25636610158),(1158,9187491976835109216406),(1159,4169401036213244305413),(1160,62128917020713),(1161,13209264929289064030255),(1162,16778936483),(1163,210015110414398),(1164,16980312211),(1165,53331683147824),(1166,25636585527),(1167,25636610103),(1168,128106796458149),(1169,3137857),(1170,8120680496),(1171,25703202864),(1172,4612194981816908087334),(1173,279253416688271382),(1174,4612194980717128286268),(1175,544965795038437381),(1176,21475287088),(1177,1387138925356941332),(1178,180333263233032),(1179,1724940787072729168),(1180,32039854985043497118449708),(1181,7932928714643804070023),(1182,103366442524819),(1183,1612345298024652847),(1184,1842020079101992969),(1185,123709823836341),(1186,7342659925882862485639),(1187,216195324518252552),(1188,1612349146651181143),(1189,103371939272192002494226514),(1190,77380587498732848208527522),(1191,34156176249234388490338350),(1192,210014305050686),(1193,139102718148756),(1194,93095405623582556569378866),(1195,3416373),(1196,1333121018595975206),(1197,68725987049532),(1198,8781695141206178586793),(1199,8781695141208258961583),(1200,92368641335345),(1201,71335183677961894102368397),(1202,7382482992),(1203,4169419057209629024276),(1204,1153058409375244457),(1205,1032519373351505834276999733268),(1206,3449209),(1207,71939609694265668510605484),(1208,3383655),(1209,25636331582),(1210,950360688727212182),(1211,76472860107361394892587153),(1212,1139534415481462938),(1213,1013432526134640680),(1214,1819512527466643500),(1215,563012083210911792),(1216,508967236401610800),(1217,4612194985665198800944),(1218,25637543998),(1219,11275468849),(1220,1116958684795445268),(1221,77379554463065167384281233),(1222,563012082741002288),(1223,9445872500154570563743),(1224,101166009729078),(1225,819742003734659205),(1226,3121529),(1227,1391681012522254396),(1228,68725987049525),(1229,8120664119),(1230,32989040254996),(1231,208915598639164),(1232,208915598770236),(1233,563017030878871612),(1234,4612100382582146220070),(1235,170427993702438),(1236,137454121574547),(1237,972895731105456151),(1238,2629929),(1239,210014304854078),(1240,7932987261437885997188),(1241,563003285842878534),(1242,1387177408666705956),(1243,23689609236),(1244,3449161),(1245,210014909030479),(1246,436899746759098376),(1247,53331683229704),(1248,3137847),(1249,562974695184695304),(1250,262474420308376188456381071364),(1251,9298203974172413624516),(1252,8458527442285835888176340052287524),(1253,1661854653530554376),(1254,115461875466333),(1255,2695465),(1256,945901042579129439503023308849),(1257,563017030140919868),(1258,9298203974172413624453),(1259,1387141674270367780),(1260,940942028867029695485570416676),(1261,828762948898160788),(1262,139102919516319),(1263,9224371956933029675167),(1264,614075690214303885016150605944),(1265,1612349146651205719),(1266,1396149973036736550),(1267,139100905914530),(1268,1076480171736342663),(1269,67076719607870),(1270,67102098387169056237207694),(1271,12282224787),(1272,1139547059999326328),(1273,15090882341863350779910),(1274,56630687752233),(1275,37783101282035263871696964),(1276,846777897163571333),(1277,508960090381402120),(1278,208915598770268),(1279,170427993727014),(1280,1139534965237235890),(1281,13134568224770857803817),(1282,23623245921),(1283,1261055728110698504),(1284,1026920778988101686),(1285,549501284194312233),(1286,279256165802983444),(1287,193521630584924),(1288,1396163717401862182),(1289,23019135068),(1290,140754200363223),(1291,436896996771946513),(1292,24696938544),(1293,563017030878797872),(1294,1153058409375260853),(1295,8301953676907440758934),(1296,1044961022799618212),(1297,2582850441485029261320),(1298,1026940575633997924),(1299,180325276237865),(1300,14020088513050473570349),(1301,9335169523762027266236),(1302,218254266122244),(1303,1121527164602982598),(1304,25234964638),(1305,549700692145365843807275499665),(1306,153934379532305),(1307,180324605132841),(1308,14093861973048133533740),(1309,18791718932),(1310,14020088513049064480837),(1311,194069171585092),(1312,846777897297813668),(1313,310776963134562310),(1314,508963386902896681),(1315,180326148710470),(1316,508960088904769556),(1317,508960088904941609),(1318,69219305189674169667272909),(1319,1121496924677243028),(1320,1477242806694625348),(1321,1783483730447679532),(1322,9335079445721628950732),(1323,103915996954786),(1324,92365486956553),(1325,11363757328498919055401),(1326,933443665769654962207645138950),(1327,270246217768943636),(1328,37783433377473434231472176),(1329,1139532215585407016),(1330,6493970066010637697160),(1331,139102718148629),(1332,1121499673590669445),(1333,92370050818182),(1334,828761849185280148),(1335,436899746758688776),(1336,27716411430),(1337,9445746396616225054880),(1338,118761685811348),(1339,1121499673590669476),(1340,96718235010741691102576644),(1341,11275468809),(1342,1121500773102297238),(1343,9335097462319832473764),(1344,123315045764145496264917068),(1345,19931512840),(1346,120960977666244),(1347,945892580098320070708400865324),(1348,77380587557302186238763224),(1349,68725651243063),(1350,153935319212039),(1351,1603340847750209572),(1352,3449113),(1353,2629913),(1354,76171587928187214358814888),(1355,117661570228358),(1356,136904768676024),(1357,9445854489603680559238),(1358,26296165957184563393626132),(1359,454892702778335252),(1360,18790916101),(1361,26391030841364),(1362,162730942472230),(1363,15237506057473788264470),(1364,139104932864184),(1365,1477242804882251784),(1366,544969643463712806),(1367,210014909112423),(1368,9445746394416664912032),(1369,105015240097950),(1370,12819210398),(1371,1044962122512515238),(1372,1121523316177813670),(1373,117658348609669),(1374,1540287703248683030),(1375,8302007728900404797638),(1376,1013430327178879174),(1377,972895730301067411),(1378,9150553435095270719608),(1379,4464575966839457521686),(1380,180325276221481),(1381,67103352950414751847989380),(1382,60150848751903525773131908),(1383,16040648878),(1384,8117414164280978440340),(1385,4095641104608263618604),(1386,66527366406199),(1387,4612194980714644955184),(1388,896315842521899142),(1389,391846156487016468),(1390,62129319977047),(1391,569516195697485668369336287366),(1392,62128246087728),(1393,34156213174254881670037540),(1394,1612350795918647366),(1395,1657386792527913008),(1396,1612356294147891270),(1397,950363987329343654),(1398,9445746396066469306528),(1399,96718235010741691102601220),(1400,6641507992001781465140),(1401,1040455766186188839),(1402,13134568224771730079753),(1403,4726373431238916359465472586301590),(1404,1121523316177961144),(1405,210014908588079),(1406,508966136084504593),(1407,71937838568131166416920721),(1408,8523224525002509770911),(1409,563017031751532604),(1410,68727597662268),(1411,9187519006130528878756),(1412,990910678431998085),(1413,8389599294),(1414,626464157218722869561577955476),(1415,117655261208647),(1416,732948758531360015135107252228),(1417,1044962122310688903),(1418,4612194984565083340848),(1419,1022420481855627428),(1420,180333128056840),(1421,31133566489221897969254408),(1422,9664471121),(1423,1441220604396478512),(1424,8523224525002509566087),(1425,1612349146651090982),(1426,34088887427092),(1427,1031425481885761669),(1428,1076461478293684399),(1429,828762948898250902),(1430,270245117116448776),(1431,1612349146651205670),(1432,4612194981814290841641),(1433,6789226044384961421399),(1434,162737384923172),(1435,210560637960240),(1436,828762948696850495),(1437,9445872497405791338684),(1438,1477242806694608904),(1439,8117414159882596286597),(1440,13208332683068834127879),(1441,10331005444226247024648),(1442,9187518980837935972488),(1443,1139531664621265005),(1444,6494006103054195196039),(1445,7464206539423253271344979938164740),(1446,139103322169540),(1447,15385071001762416369684),(1448,65894242622850078675615876),(1449,29059162171),(1450,8412679167448890220630),(1451,140754200223928),(1452,218256749289476),(1453,162730472669201),(1454,18791702536),(1455,1130522268155822230),(1456,13208364209366676987945),(1457,1130504673687797908),(1458,175929444237353),(1459,127558852591779),(1460,1139528365549494324),(1461,28991823952),(1462,3173083187703512612868),(1463,549501283859177552),(1464,1603336999258103813),(1465,614085362838499057492575682680),(1466,544961945942654984),(1467,13909308957866978517030),(1468,170428463505427),(1469,846777347407683732),(1470,120960776290485),(1471,1396161518378606614),(1472,574474000446768720772995268740),(1473,8187789372),(1474,4575269962973801201740),(1475,5838921776),(1476,9150431836806961201300),(1477,162730942472228),(1478,162738794266665),(1479,139102718148789),(1480,990910679371653253),(1481,9150589481488032718968),(1482,1396183508611162150),(1483,1139533865859792992),(1484,262459912940295404721463672836),(1485,202317723689040),(1486,1040455772629491847),(1487,84634990209952006361120772),(1488,115461875015701),(1489,229256563884124),(1490,194067963502614),(1491,13134644792563942072388),(1492,208924121587772),(1493,1711436585461653564),(1494,120960776290325),(1495,8412706204990915911840),(1496,115456326888307565126860844),(1497,1711436584052031547),(1498,508963389251969046),(1499,1711436585461653596),(1500,9150553421901131186296),(1501,1333088032240345093),(1502,25636487259),(1503,1720545485649223727),(1504,180326417072145),(1505,195720251220004),(1506,3129451),(1507,1373656166504710220),(1508,1396146124343336982),(1509,688378080897308045903734677522),(1510,950360688592978068),(1511,9335183030162929942732),(1512,8302034751047588896913),(1513,28790497372),(1514,14832050273),(1515,1612345298024325127),(1516,13209309965288424849455),(1517,123709555359940),(1518,8120336392),(1519,8120352776),(1520,1603340847884836932),(1521,1603336998922854436),(1522,981902380337037398),(1523,3129403),(1524,8120352788),(1525,4021867642411983519822),(1526,120960709066900),(1527,153935184994309),(1528,1720441585491435542),(1529,1720568579890094159),(1530,43985028694024),(1531,108312969494662),(1532,1013429776952729733),(1533,1333121018260430853),(1534,21475229743),(1535,990910122031710216),(1536,1040457420823257257),(1537,9297974246605583335548),(1538,10000211990),(1539,544961945942671368),(1540,470472529852408370454791004168),(1541,216195324518236168),(1542,66525151657992),(1543,77380587539285588571783374),(1544,66525822746632),(1545,8412706192895818137760),(1546,1720568578346590287),(1547,4612194980714644955177),(1548,68727597793340),(1549,23623114831),(1550,120960709066933),(1551,633901773084934054532141777028),(1552,53198639737299335484866695),(1553,7932955736241568268447),(1554,5192923325111779774727305236488341),(1555,210014103388219),(1556,9445872501804441993425),(1557,855784546460033047),(1558,1715930838434857028),(1559,9445872513349582594196),(1560,9445872513349582594236),(1561,1026939476390346884),(1562,153941627289608),(1563,563012082740944937),(1564,21543182344),(1565,8560320698775479451781),(1566,279256165937201174),(1567,9335083949870273822884),(1568,118761350267061),(1569,124809335308436),(1570,1711436585126035547),(1571,626461136084909589234153734276),(1572,136903963369620),(1573,136903626825749),(1574,23623114829),(1575,70126220951332925597876358),(1576,138555311235258),(1577,13909353997715435724841),(1578,69823657410009289765077124),(1579,8117490733720645304465),(1580,968389932187484323),(1581,828761849185288354),(1582,16040730798),(1583,8412548563055132721192),(1584,103366241173668),(1585,1603350193599430733),(1586,130307430326404),(1587,99143944944950097314693188),(1588,1153060607860932660),(1589,1396172513025081391),(1590,11437445226701466550279),(1591,51509735027116656698627264127892078596),(1592,8377090783557078034445216713990214),(1593,13209454080476299665487),(1594,563016480049487932),(1595,1711436586065690677),(1596,131407277514886),(1597,557138307421240675575851663511),(1598,981886983952621719),(1599,138555311210687),(1600,23623114769),(1601,828762947890700311),(1602,62128917020720),(1604,633901773896644844117984641221),(1605,8120508436),(1606,436899747228958742),(1608,563003285909954620),(1609,4169459609949858037808),(1610,68915560935102388437680260),(1611,1121526065091354820),(1612,911199133069738041490151178309),(1613,6752265023136403062824),(1614,118761685827734),(1615,815243901531111464),(1616,9187519006128649724039),(1617,69520245219352135872135336),(1618,1121527164602982497),(1619,1153058409308528824),(1620,103367068692166221316587524),(1621,1860180166660776015),(1622,1035920280855961640),(1623,120960776290373),(1624,180327490813969),(1625,1035925232349929606),(1626,62128246087688),(1627,1153060608667295932),(1628,197370525368382),(1629,972895730301067399),(1630,1603340847884836900),(1631,563003285842878486),(1632,563012082338471996),(1633,68727597809726),(1634,1121523865061089449),(1635,1540278906820018231),(1637,208915598639157),(1638,1333121018059104261),(1639,1261055727171174407),(1640,1126026915805282482),(1641,1387141674270367764),(1642,170427993702422),(1643,233650919079944),(1644,1477237308465381417),(1645,16980050101),(1646,23018790934),(1647,945861454095721041458751086644),(1648,67706413686994432560988223),(1649,8302034753247350751377),(1650,68009715161149554038136982),(1653,29058629680),(1655,972895731106570390),(1656,1121522215793647785),(1657,1139547609352478868),(1659,118761350340756),(1660,1724939137335443526),(1662,1153058409308528856),(1663,1013428677173084308),(1664,999917878962176135),(1665,8191327264457945768071),(1666,136904097587335),(1667,8560329705974935371911),(1668,8523395679382683246727),(1669,75264192600716641195188359),(1670,972895731106242695),(1672,170427993726998),(1673,30829305680793252013326340),(1674,65894242622850079749456004),(1675,18790662161),(1676,139104999669869),(1677,1130525566757953671),(1678,123709555359892),(1679,120960775782547),(1680,1121523315305275561),(1682,175925887426608),(1683,71939646596753318401589398),(1684,8302034751047790600351),(1685,170430141227061),(1686,202317723713553),(1687,138554371571901),(1688,1121523315305283753),(1689,2695489),(1690,1657386792661942313),(1691,139104932921569),(1692,1071983720276615337),(1693,60479649742910),(1694,8412679160296561352741),(1695,1121522765952377038),(1696,1333157302144147464),(1697,999919528296767638),(1699,126457663250599),(1700,1139534415280095428),(1701,8523224525002509721750),(1702,1008928925903593630),(1703,262474118076966323544475885574),(1704,1134986279256858705),(1705,1031424932129874068),(1706,175930249560117),(1707,262460819745340580137078677510),(1709,16040706225),(1710,140754200363233),(1711,71335183677961894102401192),(1712,886453927976558133305177079814),(1713,1040457421293019305),(1714,101167217918116),(1715,136901480063140),(1716,99516138307731),(1717,1657386792662081584),(1718,227054990114871),(1719,210014305050715),(1721,1044961022799651021),(1722,8449626711987856973988),(1723,15385147558008279416877),(1726,1008926177124515936),(1727,262474421489161483201370275844),(1728,999917878961954963),(1729,140754468946108),(1730,11363649242107862130708),(1732,9335097462319832539309),(1733,8560118009301034123397),(1734,138003474841748),(1735,1477240606530576454),(1736,990895282853150733),(1737,1067474069577007252),(1738,210014909112399),(1739,207266130042959),(1741,8560329705974398263431),(1742,990907379897245829),(1744,1616860993286889573),(1745,1071983720074371111),(1746,7382687799),(1748,141304157642969),(1749,1071983720075411495),(1750,224855966539780),(1751,574468863360720706075104714918),(1752,10920927384338698674184),(1753,1071984270166999175),(1754,115457027923135758315503660),(1755,224853684822022),(1756,8302025743298779676831),(1757,309518561313305554164793163820),(1758,1720443784716410942),(1759,4612194981816908103728),(1760,123625283092460846325055492),(1761,1477237308465479748),(1762,10920936392637465042952),(1765,1711436585125765173),(1766,180333128056873),(1769,123709488234655),(1770,13577366650333441073200),(1771,210015110160455),(1772,188022595969094),(1773,123709487833238),(1775,14094852772111974023247),(1777,188023401308247),(1778,1153045214564843680),(1779,103374594950228149008785430),(1780,1697904892972613687),(1782,139103322169477),(1783,508967237542461488),(1784,25300549680),(1788,262470492037476331143924473900),(1789,123706333732904),(1791,1842030525804879918),(1792,227056064061502),(1793,262474420123940274566078980100),(1794,28790497360),(1795,309521583738530549931226791996),(1797,34088082022438),(1798,30239791325222),(1799,309517049676330112222100930606),(1800,37782842978067640652111918),(1802,1860043276791988246),(1803,544992185599803414),(1804,11806740463773598007344),(1808,1333121018059104264),(1809,3209967668651878400004),(1810,1585447395251560456),(1811,25636487227),(1812,123709488029855),(1813,1711436586065633325),(1815,15348082927576656674823),(1816,14094452012776959737966),(1818,210014909087799),(1819,93695846661227923003334678),(1821,208915598762037),(1822,1387164214124453908),(1823,6004316229888901275515296751599620),(1824,202317723689001),(1825,8560329705973257527431),(1826,1720513058714345622),(1827,1333091880732368901),(1828,227056332455986),(1830,1387137825308483604),(1831,10920963408737201324040),(1832,210014304714799),(1833,59847953106111429574983815),(1834,25636085819),(1836,1477224662940442631),(1837,1540278906819895303),(1838,8302030241950336450612),(1839,7010591510957722427527),(1840,1819512527802261548),(1841,981897982156128310),(1842,1135026966690889852),(1843,1035947774888738918),(1844,981897982156111924),(1845,139100570427539),(1846,981897982156013608),(1847,886453927976544622506294968343),(1848,114859316620739711664037924),(1849,53175367061161308051770947012514693126),(1850,1819512527668027438),(1852,1603338098971279396),(1854,68727597416507),(1855,53199193144132843315757192),(1856,69217755492009345446109236),(1858,1031427681043259561),(1859,860288145685758111),(1860,1261055728110870548),(1861,77380587552798587014054061),(1862,1387164214124494893),(1863,1040432131384615062),(1865,8264965591174996852832),(1866,6678523091085048430740),(1867,1720442135448633391),(1868,1697904893777969159),(1870,6789226074075533926550),(1871,1040457420286312617),(1873,11363685274753373192237),(1874,1000371018179327175831755505717),(1875,1720550987703746607),(1876,1657386792527462447),(1877,9150409306713055330424),(1878,75264155684703894810968198),(1881,1824005679384510468),(1883,1116993323036344440),(1885,1153058409308151977),(1886,9335097462319832473769),(1887,13614260143428863828028),(1888,136349106503689),(1889,1117016417478754424),(1890,9150598490336890331256),(1891,9150598493085333971064),(1893,3023169),(1896,819728808319303699),(1897,6936804533563708219540),(1898,616564265785070718620582330505),(1899,202317723697199),(1900,13577312605485356417069),(1902,279249567927681041),(1903,62126567899153),(1905,153933104447495),(1906,153937466523655),(1908,32039855025576994484183044),(1910,7768410484947010900460645147361286),(1911,75264155684703895750516887),(1913,9297983259302731743356),(1914,9298226487220197654676),(1915,1121522215793655977),(1916,8523220018653901873302),(1918,8117553768722198593676),(1920,175929444253713),(1921,5132068674705365723200650558799992),(1923,175929444237357),(1925,1153058408301519017),(1927,508967238280945744),(1928,77380439942792452984569952),(1929,117661570228367),(1931,1612349146650951731),(1932,75264450855135319577444487),(1933,1914091971422199856),(1934,1121523316176773159),(1938,6862963503626974257287),(1939,1044962122310992038),(1940,72240180694484919417708680),(1941,76473782489603825087250604),(1943,8449433040159637790822),(1944,15089945617330315075628),(1945,49183586029541293431822139553807908868),(1946,810742502202318983),(1947,71335183677961894102442152),(1948,14093861968099525885996),(1949,279807698323486957053413761044),(1951,32038784961280735921094660),(1957,53331682992148),(1960,6004321182253595136336352428212229),(1962,1477288985511665671),(1965,14906410425567597281333),(1966,34155733378734739530481672),(1970,279256165802967060),(1971,122105418752059091603234853),(1972,8412706208290927378629),(1973,8781695141208057848015),(1974,77379554490089513927573649),(1975,18790645777),(1976,1130507972356915350),(1977,8818588629355476664486),(1978,633900261816956547207403921528),(1979,15534018544541993451527),(1980,1445703312832905223),(1981,9334881263145949929620),(1983,1022421581367271574),(1985,8043708269821393158276),(1992,762603104460526585018107199494),(1993,188022327492615),(1994,1819630178432155692),(1999,990895282853126277),(2000,508962286787174420),(2002,228701640138788),(2004,68009715161141307633746065),(2005,1139536614974398628),(2006,1121523313090568342),(2010,860289795288826018),(2013,120960373596293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c00688eb108d 0x31646234c878026 0x3400b85330706 0x311e0b8816d0026) (w 0x14e41b88a4b0dcd 0x3400b852d0a66 0x26140b8816d0026 0x26144a886f6930b)) (q (w 0x5c266871111b6 0x1fcc2078013001a 0x5bc6b2498591d6 0x308c3d44a4b82d6) (w 0x5bc00b833b0de2 0xccc0b68013001a 0x388a62cc9851847 0x45c260890f017e))) (q (q (w 0x9d427b865f0232 0x14d437386e900ea 0x31643eb81fb1d5a 0x4c00680170fc6) (w 0x2b74643817102da 0x243c61186ee921f 0x26140098017001a 0x261656e86f6921f)) (q (w 0x2fb262cc5bf108d 0xebc2f54b199632 0x10a41088d3f122a 0x323e19f8c26990f) (w 0x1d7a622c4871889 0x1f625d1c5c71746 0x6144ab8725151e 0x2a3e13a8c0a8fb3)))) (q (q (q (w 0x84464384b30bd5 0x3c9a48ac429122a 0x302e105817102da 0x5ac0b7831118c1) (w 0x1f2c61185dd14c2 0x13a2530c2750eda 0x2d3461487ed025e 0x186462384a519e6)) (q (w 0x1b9c63c8a610fee 0x1be43748c0b0a72 0x82c48787db08d6 0x3400b816d02e2) (w 0x12dc34744a58026 0x5c4299820b0b22 0x56c3d44a6182da 0x1f6c2528a609817))) (q (q (w 0x23846ea44a5921e 0x1b9c36482750e5e 0x17745b385390b9a 0x82c30c8acf0fee) (w 0x3400b890f0fb6 0x7a2364c5790026 0x22ac3788bfb01e6 0x1d2c17686810e4a)) (q (w 0x175c3e587550e9a 0x1b9c13a876d1baa 0x15e425287d70fd2 0x82c37c86e90d92) (w 0x3400b816d02e2 0x14e47b941e98026 0x5b40b8820b03d2 0x1fdc756825283d3))))) (q (q (q (q (w 0x5b400986f903d2 0x12943eb820b02e2 0x7a648787db08da 0x1b26487846d0fb5) (w 0x139a470ca4b0f95 0x1b2447085cd1816 0x1b9c1f887f70eda 0x2a5c1f486e904a6)) (q (w 0x14b429985350a72 0x5b425287d703d2 0x5c48787db02e2 0x166a0f4c013001a) (w 0x155c2bd85dd1d7e 0x129610787d684a7 0x1bdc48787db122a 0x4c006801703d2))) (q (q (w 0x303c0978a728d93 0x140c5448c2f11c3 0x11b430c8d370a7a 0x285425245038942) (w 0x5c0f486f70a76 0x1b2430c8013001a 0x307a252c90f0fb6 0x1f4c61484e9025e)) (q (w 0x129428149158942 0x18640f4800d122a 0x243c3ed846d0d92 0x129645a8baa83d3) (w 0x250a281c27906a9 0x243c3ed86c98946 0x1f8c43b85329287 0x5b46638abd06e2)))) (q (q (q (w 0x3cc086820b02e2 0x4c00687d70de2 0x1b4c245410d802e 0x1c642f98e610aba) (w 0x168c2118c75059a 0x3cc3d4810d0b56 0x22d435887e90de2 0x57c3ae88ab0ebe)) (q (w 0x1da436185030036 0x39416083110b7e 0xd43fb816b02de 0x7a442389430fae) (w 0x1f6c009800d002e 0x3d54003410d921e 0x11442108425088e 0x3a403a81151c8e))) (q (q (w 0x9d41a6833305d2 0x5b408682eb0dce 0x1a0431c84a30542 0x1d9c36e875d1156) (w 0x292c2df87690d86 0x5bc07282c10622 0x211c4a187d702d6 0x4c006801703d2)) (q (w 0x3492086c90f0fb6 0x1f8e2ee833b13a2 0x5c0098d2b0de1 0x108c7c94877801a) (w 0x35c06a848b0c5a 0xdfc79749438da6 0xd7c74c8a5d0f8e 0x82c0b8816b0a22)))))) (q (q (q (q (q (w 0x1f7c3588877058a 0xaac2d585550e5e 0x17742f9855d1286 0x1fa436188db1d4a) (w 0x22ac3af88b5133e 0x1a9418d890f0eba 0xd43fb85c30ed2 0x7a4423810d0e16)) (q (w 0x5c60098017001a 0x1bda1bfc4671229 0x308c17b8c011b7a 0x1bc4082899105d2) (w 0x1cbc3f187df0f52 0x5b40b785dd0636 0x1d7c45a87690d86 0x1bbc2e0875d11b6))) (q (q (w 0x211c086870b02e2 0x4c00b800d03d2 0x5be082862682db 0x3ea41da841b1b71) (w 0x6c25489dd02b6 0xcec688884101d2 0x84410586f1068e 0x1da4358890f0fb6)) (q (w 0x1c2c0b886ef0b82 0x211c0b687f7021a 0x4c00b800d03d2 0x243c3ed84b902de) (w 0x5c00681710dde 0x5c00687b10026 0x414519400d8026 0x436235845c8037)))) (q (q (q (w 0x5b60d185330ded 0x5be3d3831d1cc1 0x5c6143831b1879 0x1d220f4c39109f1) (w 0xd6c1ac87b1020a 0x15e40b6420b801a 0xd744b28a7112a2 0x1ae446d800d06b2)) (q (w 0x9d40b6c33b06a6 0x2e62108c20b0de2 0x7c5bc82cd00ce 0xd1e54886ab022e) (w 0x15e437b85390a55 0xd641ae861712a2 0x3a41a343b5801a 0x11ac5028d7c8d57))) (q (q (w 0x1e1c48086ab08c2 0x9c413483b50f06 0xcec10886e702da 0xecc371820b0de2) (w 0xd6c1d483ad06b2 0x82e62c816d801a 0x12e430b81e11af9 0x10c07487b108ca)) (q (w 0x236c480835304e2 0x1da43ae87670d86 0xecc371833b0416 0xd6c1d483ad06b2) (w 0x82e0b68847001a 0x119425c88eb1af9 0xd641d987b1020a 0x341ad83a9075a))))) (q (q (q (q (w 0x82c378816d108e 0x82e473895082db 0x1642108c3751271 0xdd6297852b04b2) (w 0x28921dac4690889 0x119c22046ab8e42 0x1c8654a85ba8dc7 0xd743a4c53906e9)) (q (w 0x261400683ad06b2 0xea41d6816d17ca 0x31023d3c00d0766 0xd5c3d38d7d08da) (w 0xecc1d483ad06b6 0x83465147a9801a 0xa4c2dd8c7f0bd6 0x14544fa86f105da))) (q (q (w 0x1c823efc6e706ba 0x1c86176829315f2 0x196c37488b5176d 0x1bc46278e890a6a) (w 0x34c3ef86f70e42 0x352422284850dd6 0xd641ae846d0882 0xd5c1ad87a90dce)) (q (w 0xea41d6816d17ca 0x197a390c00d0766 0x14d4374811709ee 0xd743788c4f01e6) (w 0x1ea4373807506b2 0x1c846be816d17ca 0x341d983a9075a 0x2ca44b7819e8fbf)))) (q (q (q (w 0x359c62d8a6d041a 0x1f7c14982ed01ca 0x261400687a906b2 0x5b45f287211afa) (w 0x341d983a9075a 0x14441158ad08e43 0x13b44fb422b9b26 0x1d263a486f68f53)) (q (w 0x1f7e6be846d1a91 0x1dca3f4c46d17b5 0xeb40b68be50af6 0x21de00683b30752) (w 0x239e2d380f30529 0xd743a488770dd5 0x1d2600683ad06b2 0xecc3a487a70fbd))) (q (q (w 0xd6c1d483ad06ae 0xd5c3f44749801a 0x1baa3d3c00d06b6 0x14d437480730eda) (w 0xd7456e86f706ea 0x1b9c390870b06b2 0x35f40b68be50e92 0xecc1d483ad0f4e)) (q (w 0x153c22046f7801a 0xd6c1ab8d7d08de 0x5b42df87671202 0x341d983a9075a) (w 0x2c0a390c6f7108e 0x31da3a4c7eb0b4a 0x16940b9872f0d56 0x1aae18d87eb055e))))))) (q (q (q (q (q (q (w 0x1c2a3d3c57b1291 0x111c06980e50d56 0xd6c1ab835d0946 0x1d7c45a87690d4a) (w 0x2f9401a86eb0b7e 0xecc1d483ad02da 0xd7637b8847001a 0x7042a043b38e42)) (q (w 0x3402355c5330a56 0x12cc68046f7896e 0x1f7e2d184528e43 0xe0c2dd84810031) (w 0x290c08c487789e2 0x34bc5c4490f822e 0x13c46a9819b0d4e 0x16c42158f029293))) (q (q (w 0xae415a89f1088e 0x10b418549858062 0x17fc4c249919ad2 0x179c10a896f0b1a) (w 0x187a4c2c7f30bd2 0x141430586070942 0x26a442381cb0a5e 0x65c0cd84f1130a)) (q (w 0x14160c982f5056a 0x181e3f98e8713c1 0x199433981f90311 0x3cc07686210c5a) (w 0x46408b8049004a 0x9d403a8aa503ba 0x20cc728897c8313 0x19ce06a862483f3)))) (q (q (q (w 0x1fce276893f17b1 0x248667b89210889 0x231442449858586 0x39c2424c957116a) (w 0x1f4a462c957116a 0x174a4e8c46d185e 0x235c2d883cf1912 0x133a46bc4430892)) (q (w 0x2a724f0c4070912 0xec58449f7850e 0x2ec1f780b09467 0x290e25e8d4287df) (w 0x2c7a525c2751bdd 0x100446a4a5d84ea 0x6cc31e811694c3 0x1694397463d80ce))) (q (q (w 0x1ca435287770552 0x1cb62ab8cbd0e5a 0xed254ac4290769 0xee214803b006e) (w 0x17fa1dac4bf0bfd 0x3154230847907e2 0xfdc22e4a9d8852 0xfdc2314abd8a56)) (q (w 0x12408b4ad187e6 0x16c6274b0980ce 0x12b424d800e80b7 0x2afe1c18abe963f) (w 0x50605a81410175 0x88c5b3c21d0e8d 0x31c06681308447 0x4cc181813a819b))))) (q (q (q (q (w 0x2e661dc83648607 0x2c1a5ecc4b31a85 0x12f42ff4b0789e2 0x302e24d84429803) (w 0x110a01ec36d0079 0xaba60fc42d01be 0x25d2611c21b0432 0x170c4114c418346)) (q (w 0x25b638a896d188f 0x17fa62cc0dd1529 0x3246778cd108fa 0x31d62348429018e) (w 0x2a74734845b1579 0xd9c63a844308f2 0x11a46cd870b18b2 0x1a8c27887cb0852))) (q (q (w 0x226644c865c88b7 0xd9c67f4c59899a 0x106c20c8e6898eb 0x28612e80a098f3) (w 0x39a263fccb916c1 0x12e43d64c87894e 0x1cae480872a9913 0x328e13882690d65)) (q (w 0x1ac40d58b9518fd 0x29125b0cb610e72 0xc440d4a458676 0x2e56412882115ba) (w 0x20fc63fc40f1a75 0x228a65cc8210a2a 0x1eb417781051cbe 0x32e4199833b1022)))) (q (q (q (w 0x2e5440a84690852 0x2b3c6934cb98a2a 0x328a387c4570e1e 0x1ac41a9834f0596) (w 0x11a440a42cb8d86 0x116c04e4ca3972a 0x1eb40698c5502b2 0x1b400f811901d2)) (q (w 0x9a41888d13003a 0xd3c5bc8b090f22 0x18e41658f0106a6 0x20743e586c30d62) (w 0x2e5440a882103a2 0x3484408833b0a72 0x209465c881b1946 0x276410840f16d6))) (q (q (w 0xb2e62c89ab137d 0x10a403a8821081e 0x205404e87f908d2 0x2c24487409d972a) (w 0x103c03a8ac9154a 0x1a0431c87f904ea 0x116e3a789b90eaa 0xdfa5cac33b1021)) (q (w 0x263a1bfc6191bda 0x20943d6846b0c32 0x20824c7c09d102e 0x263e4c78815041e) (w 0xdfa62ac15f09d1 0xc440a846b19fa 0x205c30c898f1036 0x31e204ec825013a)))))) (q (q (q (q (q (w 0x263e27184e90966 0x263c24b898b190d 0x263e3c8849782be 0x374230838906b9) (w 0x2f6c62480391362 0x14f417984290946 0x2f6a1aec7cb03a2 0x10a43928be106be)) (q (w 0x2742ab88130e9a 0x1fe429c881b131e 0xd7650a881906ba 0x125c3c8841312fd) (w 0x14ec3fc8275107e 0x2741ae8cfd0ba6 0x1734286435d9042 0x3a1c5658adf0332))) (q (q (w 0x287c73485b5070a 0x139c5ec845f08c6 0x1eb40ad81051a52 0x20642aa83ff1b02) (w 0x74c44f897f1022 0x11ac04e87cb148a 0x1fe413a881b107e 0x125e6a382e88333)) (q (w 0x139e28f81a318e1 0x32f2109c3f50425 0x8662ad8ae70432 0x25c439381e911c9) (w 0x7a6276876f0eea 0x236c3438cdf1031 0x283c3898711116a 0xe7a343c09d0bba)))) (q (q (q (w 0x32a440c836300da 0x236c34c89b919be 0x207438887151156 0x121c244840f0bba) (w 0x32ea343c09d0d0e 0xa340d4489f8712 0x2b2e08187ac931f 0x54a0ffc1ff0c25)) (q (w 0x2cdc45041538242 0x2cde5268e6895bf 0x32422f847d0b75 0x33c2dd4bdb818e) (w 0x110c222847b153a 0x33e278842917b6 0x111a4dbc9b7099d 0xe45784a9d96ba))) (q (q (w 0x124c5ec87210886 0x2bc62148abf166e 0x2bc25aec4ad0881 0x4142324af188ce) (w 0x2861fd80a097b7 0x316603680671459 0x175a22ec42908b9 0x11a422e435d86ba)) (q (w 0xf5c4878ac888bb 0x224c49c490f80ea 0xebc2598d3e98e3 0x328e1888f9e990f) (w 0x39a25ebcbd718d9 0x38d2636c4bd097e 0xe9c6a648cb9196 0x162e2c586149973))))) (q (q (q (q (w 0x132200dc1590035 0x14dc6cd4cbd8802 0xe242304cc989e2 0x9846e287f899bf) (w 0x2cc05b806300ee 0xf441e3808f02b2 0x31b464084410f22 0x2044214810308c6)) (q (w 0x1a0448087ad1976 0x339e2e387690ece 0x33a614d80ff05c9 0x1d5a676cda111c9) (w 0x1c5a3abc09d0bba 0x103c03a84cd09ee 0x33f43fc881919e7 0x20843ab881b0a72))) (q (q (w 0xd7650a835d102e 0x17b41ae8c890c39 0x31c1d44757813a 0x10a401c8c4906de) (w 0x32241e68e5c9913 0x434682816918f6 0x1f2c5788abf0eae 0x17b41ae861d0852)) (q (w 0x3c5c16643cd813a 0x1e243c186b10e66 0x3314408833b1c6a 0x3a467688190a76) (w 0x4340b4819906e2 0x187441085dd0852 0x20fc04e85ed06ba 0x2e9a0ccc3cd1036)))) (q (q (q (w 0x20641af87578e4a 0x165c59b84410f02 0x66425984b709a2 0x208430e83cd1036) (w 0xd7404e85ed0852 0xd7607185588333 0x34140b480c706b1 0x32e41b743cd88ba)) (q (w 0x208c5ea881689a3 0x128c21484430332 0x383a2acc4290886 0x185448582491caa) (w 0x15405947cb8bba 0x206c3d68ce702b2 0x208c214835d19be 0x2f043c885590332))) (q (q (w 0xf442df87670dba 0x205c220835f078e 0x12b40cc88230852 0x31e46e987ac907f) (w 0x18e40698f6f0f22 0xeac41f85bf0ed2 0x6660cc88230ab2 0x15640cc8acb06b9)) (q (w 0x20fe24d89de8333 0x118c68d83851cd2 0xd743d68c6d0206 0x6660cc85590852) (w 0xd4a1c2c49b1df9 0xcec021899b0436 0x15662e387690d86 0x25b60cc846912d9)))))))) (q (q (q (q (q (q (q (w 0x119c40b840f1041 0x205c4b684cd0332 0x2fb20ccc19908ce 0xf34624496d86da) (w 0xf3621484690072 0x3af24efc25b0b21 0x242a565c4f10a6e 0x19ca578c69b11b6)) (q (w 0xf74421467381ae 0xc041138fb49087 0x24be497838c966f 0x34d40ed85791b55) (w 0x37643834ba784ea 0x22ac3af88b513fa 0x169c7374bd58eba 0x25c44558455089e))) (q (q (w 0x12441d0848c98db 0xaf416e86328743 0x96c174448d8526 0x18ce0e3895f0923) (w 0xfcc4afc0ff152d 0x44297852d05d2 0xa4c21685bb0612 0x37c246430989e2)) (q (w 0x16ec18583050612 0xc2614984f1085a 0x143411980db0581 0x13c40e38215032e) (w 0x123618480170526 0xa4c06389df05d1 0x1234296852f07e6 0x8cc1604c7989e2)))) (q (q (q (w 0x18ca119c1970a1a 0x31e4119821512be 0x1234297852d07e6 0x13c400880170612) (w 0xe641ab40178526 0xd640cd83098a1e 0x13c4296852b0396 0x1bb2246c1fb002e)) (q (w 0xc240cd895f8766 0x1743198ace8613 0x13c418481cb0a5e 0x12340fd80170526) (w 0x13c400b830883f7 0x123603a8c0c802f 0x5c006c00d0fdd 0x1fbe1c48e42802f))) (q (q (w 0x5e27881fb002e 0x30fa0fdc42f1401 0x28060cd800f06d6 0x14424d6c9ad1715) (w 0x18a45b24c0d9a5e 0x29ee53d81168c53 0x1a246d6842308a5 0x102420186c70d9a)) (q (w 0x2e2c51380291732 0x1d9c34088ab0dba 0x12342e387690eba 0xcb46064c3f84ea) (w 0x1a045c54c0d856a 0x14d43e04c798ed2 0x48425a814e98f7 0x1ffc2468856829f))))) (q (q (q (q (w 0x17407d83589913 0x66c0cb8e8705d2 0x3a43ef4ce78526 0xc4452b85f31df2) (w 0x339c28882c10aaa 0xa4c27887bf01ca 0x1d74455875f116a 0x1d9c36e839b06be)) (q (w 0xdc401a888d0b8a 0x202c006852700ea 0x5c29a888b0a6e 0x9d43d547df90aa) (w 0x171c3b486c3069a 0x33b619983450f82 0x1d4450c8c3f0f55 0x13d43e085c70eca))) (q (q (w 0x1f7c1b885370a6a 0xdb46064a19802e 0x98450c80fb06b2 0x2a5c1d383f504be) (w 0x33b417082e900ba 0x14dc29a829309e2 0x5c00685270a46 0x3452b83110fbe)) (q (w 0x1eac6738c6084bf 0x149c29b82750526 0x97c3ef8017001a 0x141c2a8846e87eb) (w 0x1084283c2c11242 0x3a402e845315b2 0x22ac1b885350526 0x3412f85c70eba)))) (q (q (q (w 0x1da43618e19002e 0x5c29382930b8e 0x339c63d43f587ea 0x318400b800d0a4e) (w 0x97e149825f07ea 0x6e40028049173d 0x19b4328859b048a 0x144436386cd0aaa)) (q (w 0x289c0b980291732 0x1b743a88aa51716 0x1d9c3b286390d02 0x1d41af85c70ed2) (w 0x1ffc42b8c8904ea 0x145427a82c504be 0x14dc29a82a109e2 0x163ef801706e2))) (q (q (w 0x1a9c23d83d3001d 0x12b4223425f92da 0x3fc6b4887706ce 0x2b642dd825f06b2) (w 0x141c483830852 0x16006829309e2 0xd9c22384ab0bd5 0x28aa12fc4810852)) (q (w 0x17ac197856f095e 0x97c00c83f712de 0x2b0c232848108ce 0x14d407f8d691322) (w 0x10a42dd8005002e 0x1bb212fc4f10526 0xf4c697416d82da 0x66c35382c10bfa)))))) (q (q (q (q (q (w 0xfdc4ef43f592da 0x72c232853305d2 0x39c1fa4453820e 0x5b406f825e87eb) (w 0x10a42dd845307ea 0x5b6002829309e2 0x97e0cb832b0581 0x8544b781c70921)) (q (w 0xfd6002800d0526 0x114e405830d0f41 0x12041fa825f0bd5 0x37c1498d691322) (w 0x29ea23dc4f11352 0x1da451844818c72 0x2ca44b744818902 0x29b4248c305042a))) (q (q (w 0x140068293127a 0x148e27889a901be 0x57c6f283ff1591 0x111c60f835f08de) (w 0x17ac628861b08fa 0x1b7418280df085a 0x3eac00c45278ece 0x149c28945518bce)) (q (w 0xc1410a800b0526 0x16342a88a31001a 0xb74299800d042a 0x3a407d8481000a) (w 0x14d429b816d08f6 0x13c44d48305002e 0x2d2293c523056a 0x814113823118ba)))) (q (q (q (w 0x284005807b0a4e 0x13c429182dd0a66 0x3ec2408011000a 0x14d429b847b01d2) (w 0x14d41498507002e 0x37c00b842d02da 0x17ac1d785908143 0x65c19482c0844f)) (q (w 0x1d428942318526 0x379436e83ff073e 0x4043b3848102be 0xd7c23783570b8e) (w 0x11f422384431292 0x17ac62880e90756 0x3429b83f5042a 0xa4c2dd80a102da))) (q (q (w 0x5c29a861b09e2 0x11ec182850688f7 0x16ec0b680170a6a 0x11ee11884f10526) (w 0x17fc5f284ab088d 0xd44b782150b1a 0x11ec2f385e904be 0x16ec0b68005001a)) (q (w 0x1daa23dc4f10526 0x25bc10a8fab0b1a 0x179c2f4825f0a0a 0x14006829309e2) (w 0x5c29a816d10ae 0x1f044a4860684bf 0x25bc29285eb0756 0x11f600b8535000a))))) (q (q (q (q (w 0x31ec42381cb0c0d 0x11f418282c10336 0x14d423d825f0462 0xa4c2dd80a1002e) (w 0x124415e423189e2 0x13c42dd823114da 0x8c6002800d0526 0x4fe09f815b1bc9)) (q (w 0x4fc63e83210901 0x12b41e5844908de 0x3a430d8d2f02ca 0x28047d58d14827f) (w 0x3415a8511027e 0x1efa09fc42b0bfe 0x1da434087ab0ac2 0xd6c0808c7b0b8e))) (q (q (w 0x4fc16081730336 0xfd410a8b290b1a 0x14d414984f112de 0x1400b800d0a6e) (w 0x4fe11880a102da 0x9d45ba81731d29 0x343d587bf00ea 0x5c29b829304bf)) (q (w 0x5c63d813f041a 0xd6c0cd8322856b 0x8c4050829309a6 0x8342c84231801a) (w 0xc8e0cb8d74860b 0x4fc15a8e870461 0x13c41b38323001a 0x4045f487c08463)))) (q (q (q (w 0x14cc18283f501d2 0x34c07383a90396 0x5c00685350462 0xc8c1d380a1000a) (w 0x185a118c4f106ce 0xad62e3875d11b6 0x336c282832d18c1 0x5b442b80050526)) (q (w 0x184a0b6c0170a6a 0x5b444785dd124e 0xad4406888b04ea 0x14cc2bc85370666) (w 0x14d400284f10396 0x1d461a4005802e 0x1da431c87ab04be 0x4fa0b6c7c10b8e))) (q (q (w 0x5b4102820d01ca 0x134c00b85350a6e 0x72c00282e901d2 0xc9409f40058526) (w 0x1a9c4a482c10ade 0x144af80e70336 0x14d414984f10462 0x2d2002c0a1002e)) (q (w 0x142a00bc0950832 0x16e45ae40958bfe 0x177447b875c8143 0x124c24f8e6c827f) (w 0x8c62d58e5a82db 0x132c26684870eb1 0x247c408425f989a 0x20942df875d11b6))))))) (q (q (q (q (q (q (w 0x8742f942b596d2 0xe5a191c31d069a 0x1a641ef856706c6 0x363a1d4c5470d2e) (w 0x22d452389fd077a 0x16fc3b386dd0ebe 0xf7c72c8a2c87eb 0x108c21289390752)) (q (w 0x1d044858455089e 0x22ac4be868d14a6 0x92448543a991b6 0x12845cb447b9142) (w 0x120629b86a288fb 0x3ea21aec0e506b9 0x1864617449182ba 0x141e30c8c308a0b))) (q (q (w 0x2742289c42f0e41 0x10ac41f45238c32 0x149e24c8a888a4b 0x15aa2a8c41912ed) (w 0x38c01e456b8a8a 0x17f61c18abc807b 0x1be2303c5470e7d 0xdcc530465189e2)) (q (w 0x1a8e0068f288cdb 0x1a52353c2731db9 0x3bc31e46958776 0x1b1e5e287ca8c7b) (w 0x20a213bc1d104ed 0x364c18146ed9a4a 0xc7413746f982ca 0x1a1472483a484df)))) (q (q (q (w 0x3c407680f31b5a 0x15142a5820118ee 0x257a100cdad074a 0x48408e8685801e) (w 0x29cc20d8a248e43 0xcb409d473f89d2 0xbe416647598952 0x37468f42fb85f6)) (q (w 0x1f7e1788d308f97 0x169416383230351 0x303a0d4c28f051a 0x29cc6ae89150a4e) (w 0x12a430c846d01c6 0x2bb42a842c782be 0x20fe0af84a909d2 0x57c2a88db90f71))) (q (q (w 0x154601a884f0952 0x213c2a889dd0f71 0x12e43dc4551806a 0x106425b84e090ef) (w 0x18642a8887a922b 0x235a2a8c467107e 0x21ec30c846d058e 0x12a42a8884f006a)) (q (w 0x399c25a87b8858f 0x11b42548a7309c6 0x213c01a887b0c32 0x148c09785068aa3) (w 0x18640fa85511852 0x213c01a887b08da 0x15460ad87b883eb 0x12a430c81f509d2))))) (q (q (q (q (w 0x213c01a887b08da 0x154443b84e283eb 0x7d423586190952 0x20fe43b81f48aa3) (w 0x414420833b105d 0x138473383e908c6 0x12a43dc815b13ba 0x21e40fa82c70f3a)) (q (w 0x399a163c55110f6 0x7d416384b70966 0x34a41e38b4c858f 0x7d4163883f0f72) (w 0xb1c23381f4858f 0xb340d482d083eb 0xf7c48541a98676 0xfa618d8746858f))) (q (q (w 0xa022a8c899141d 0x203a140c207041a 0x92428f483f806a 0x2e641cd48778482) (w 0x12e43e14899873a 0x249e69588591243 0x1ac449386c90139 0x34c443e89510f12)) (q (w 0x2526236888d0676 0xb344b7c5a90f4d 0x1ccc4a4885901e6 0x25443c487830d62) (w 0xcec698888d10fa 0x109c493494988da 0x24343e14427904a 0x83c42c490d81d2)))) (q (q (q (w 0x232a493cd3110fa 0x1ce439a86b10f0a 0x249c44649778676 0x21f2493c80f08da) (w 0x25dc4724991841e 0x117c08680e906e2 0x22342bd846b1292 0x38a43e1410d8852)) (q (w 0x34c443e810d1072 0x11ac2ec853b10e6 0xf32086c80f124e 0x24843fb89278946) (w 0x252613c89309243 0x39942158bad0225 0x11b4270841b0832 0x216407984a302be))) (q (q (w 0x43417788391242 0x1ae44a487a5101e 0x34ac3578661115e 0x21641788427104a) (w 0x43417788391242 0x192086c88d101e 0xcec07980751ada 0x38d2213c10d00cb)) (q (w 0x21624e8c52d0af2 0xb1417984270d92 0x19da4fec10d03a2 0x3944c24a0194e2) (w 0xd346d88311013a 0x1d423686b90cee 0x233454c8429021a 0x6ac43e8af910e6)))))) (q (q (q (q (q (w 0x223448682751c1a 0xcec21388590852 0x109e236810d13fa 0x28ca486c57b16c1) (w 0xa4c5278c950946 0x109c41c81d105da 0x4aa4c2c10d08da 0x28dc318859307ba)) (q (w 0xd7c0348a03073e 0x1d54624844910b2 0x128c39288db0dba 0x19e433b867f0d02) (w 0x209406a80d71b62 0x1d44438275130a 0x34c086887308da 0x3e840864069911a))) (q (q (w 0x2c8408087c28cff 0x1764073853d0dd6 0xbb4149807f130a 0x4340e8867f013a) (w 0x109c41c846d10e6 0x2a92034c88d00d2 0xccc0d182470cee 0x1f0c779889d05ca)) (q (w 0x2c9c43e892110b2 0x9d41768293000a 0x434213883900d2 0x1a457c8990848f) (w 0x28842bb467f88da 0x19441028d5f033a 0xb54107887d0a6a 0x91c08681d10b6e)))) (q (q (q (w 0x109c41c80690cfe 0x18cc0e58650821b 0x27bc37589910a6a 0x20e47798069021a) (w 0x128c436410d884e 0x4362368069021a 0x1f0a123c8971131 0x12cc732410d821a)) (q (w 0x1fa41e68367096e 0x216421487f70946 0xd22034c069021a 0x2a5c1ba410d85da) (w 0x1a6034888c884f 0x313a241c1210905 0x313a33fc5b50a6a 0x2b7443e47f7952e))) (q (q (w 0x248614982e4912f 0x18524c2c92f1e7d 0x1d7446d86b305fa 0x156407789850436) (w 0x2de436189310e12 0x1da431c833b0d62 0x236c450899b0b8e 0xbf62e3833b0eba)) (q (w 0x30722acc33b1615 0x1d444d4985895e 0x44c4a081189137 0x36606c8cce9283) (w 0x1d7446d86c71c0d 0x20741fa85850b7e 0x108c2258b69104a 0x26462d383770a32))))) (q (q (q (q (w 0xc5419b83510bc1 0x167c1ca8e2086a3 0x1a0439387510a02 0x5e43bd87750eee) (w 0x5e62ee85570e32 0x274411819916d1 0x35042984395904a 0x37642a083710726)) (q (w 0x172449c8199102a 0x37544048ea90af2 0x1c9445a88ab0ea2 0x1d743b28d970d02) (w 0xd442e287690ebe 0x20742de85dd02f2 0x206c2ab81d109ea 0x23022e4c275072a))) (q (q (w 0x134c0e582e70b9a 0x4dc385814b028e 0x6e20a3c3111946 0x2a9441e844f0096) (w 0x1dbc34088ab17f6 0x20440a38bab0ef6 0x23442398209010e 0x1e4427484e10e0e)) (q (w 0x202440983ff0776 0x11b43e584c71036 0x208c3d6815b090a 0x66440a8ae10b92) (w 0x160c52986710af2 0x9d41a88179103a 0x6e20a3c3950aae 0x19c4104883d01e2)))) (q (q (q (w 0x1a044558bfb154a 0x294c0a387550e96 0xd440bc881d0b06 0x20541ca855704ea) (w 0xf5c0dc41478332 0x1a045298aa50ce2 0x1d5419e833b0c72 0x20740a38dd51306)) (q (w 0x155c13a835102f2 0x51e0cc8815072a 0x12245058ae11271 0x177440e8817090e) (w 0x5e40a38199102a 0xe542ab827506a2 0x1bd406c862c828f 0x2fec754897d0c9e))) (q (q (w 0x18e434088ab0ea2 0x20543bd876f0eee 0x5e41a88199176e 0x9d41ca8557103a) (w 0xe4422740d9828e 0xe540e980d8828f 0x5e61b987428297 0x6e640882090139)) (q (w 0xe5618a828d1879 0x172648089f30815 0xd4c49586c1035e 0x1b020d7c0f304d2) (w 0x1c522e4c0f30b92 0x1534346840b068e 0x20440d780f3072a 0x17221a3c81d013a))))))))) (q (q (q (q (q (q (q (q (w 0xd1c35c86bd1eee 0x2044079809d103a 0x15360798f78868f 0x178645788ab1bcd) (w 0x2062327c3690891 0x14ec40d883b0db2 0x1d0e04e8cc51a42 0x1af433d8a910311)) (q (w 0x52c13a8353131a 0x6e404e87430ff2 0x24d4583418988da 0x2e2c0d181731572) (w 0x1d44dc867b03b6 0x14ec6628b948e87 0x27441d86d891a3 0x62423688d11032))) (q (q (w 0x34845ca48d19036 0x234623688d10312 0x3cdc4b1815f0a41 0x15543c883ff0a1a) (w 0x9d42cd8d2d0b3a 0x14863fc814b1032 0x287a49ac20f1035 0x72c16e8a97074e)) (q (w 0x14842bc8a2f0a5a 0x13c413a87430e9e 0x1fe40a588190a6a 0x2be40dc83330896) (w 0x52c40c89350f5a 0x62423688d10ff2 0x56c558414b9042 0x14860cc88148313)))) (q (q (q (w 0x1874785414b8296 0x66447e881491a3 0x243a49ac14b102e 0x1c5431c890f9372) (w 0x205c1c884cf0e3a 0x34c44d49638296 0x205c49a8421088a 0x20541af89630296)) (q (w 0x292441044458332 0x208249ac14b102e 0xdc441d8391174e 0x19f422085b5126a) (w 0x34c08c865f0ea2 0xd7c22284850892 0x11160cc881500ea 0x23440cc81b91029))) (q (q (w 0x2742f684450ff2 0x20ec3d441b98296 0x33c469088191036 0x6e40cc8815013a) (w 0x11160a58817081e 0x202436f85ef19d5 0x1fe422d82751592 0x103c0dc809d088a)) (q (w 0x3aea222c14b102e 0x206c56487f90c3a 0x283c38a89b91b86 0x205404e85ed088a) (w 0x205c20781b90332 0x1a0dcc8210296 0x45c00f80670aa6 0x3cc37e8a910226))))) (q (q (q (q (w 0x283c2448696888b 0x111435e871502de 0xd1c079866d197e 0x27440e81b91022) (w 0x66440a814b102e 0x2d4c3c4409d9042 0x38aa0b7cbb11272 0x6e618e826b11da)) (q (w 0xd1e131892308f5 0x33f20bbc1771385 0x1d0c3a744458c3a 0x103c65285791a6a) (w 0x1a1c502445b84ea 0x2054410814b102e 0x26fa04ec09d08d2 0x5bc0a5c40106e6))) (q (q (w 0x154e046863082df 0x1b1c111c2231341 0x132c6268a87090e 0x2404148847b17e6) (w 0x1d9c36188b511b6 0x170c3b4875f0eba 0x27462345ef8bba 0x209440e85ee8c63)) (q (w 0x17be04e88230062 0x2f52343c5791215 0x404062837107ea 0x56c4f78f9f0e16) (w 0x204c24283110f22 0x20745db872f0aae 0x1d443ae8699102e 0x16fc3af88b50eca)))) (q (q (q (w 0x3162ee809d1046 0xfd45de8e271271 0x3a7c74085790472 0x1eb406288191a72) (w 0x177440e81c10e32 0x1a6446d875f116a 0xc441285bf0eba 0x27441185ef1042)) (q (w 0x68c3438532818b 0x9d461f8aa506e2 0x236c3b48681103a 0xc441285bf0eba) (w 0x2064278809d1046 0x3143fc851501b2 0x178c51c40c59042 0x316062852081b3))) (q (q (w 0xd542cf821f15e9 0x16b2290c2710ab6 0x264444840c18182 0x2054263809d1046) (w 0x25c4062881b0332 0x316318875d1156 0x14ce04e86411045 0x31629980c5102d)) (q (w 0x14ce11d823f0a3d 0x17be22a801f1afd 0x122426483bd0be1 0x17c60778ee28993) (w 0x2fc2318c4a319c5 0x19062e2875d11b6 0xad2343c0d31a39 0x27441180c50332)))))) (q (q (q (q (q (w 0x43c17d8a52813b 0x28f2062cb7918b2 0x37c6014199877e 0xad60758c6e81bf) (w 0x144e28986f70029 0x1a136ca2d04d9 0x8c407b46f79776 0x2c5c21f82c281ef)) (q (w 0x29c1888d908463 0x1b0c32280d30a06 0x16fc038876917ba 0x40437440a784f2) (w 0x12ec512443f93de 0x234c61e4645896a 0x94405c470b99ba 0x126c31742518832))) (q (q (w 0x10a42338a548c5f 0x1e4666f895e8e87 0x193a3d4cae9155d 0xa3c4c747ad893e) (w 0x38c06e895e851f 0x20462ee89a28ff3 0x168e64685a313d5 0x22fc499810f03b1)) (q (w 0x3bc35886810d4a 0x2b1c3b4833f01d6 0xcfe0d585c5155a 0x92a241c4b50905) (w 0x90c2c381b11226 0x24bc5ac41b18682 0x92e3588b7e8487 0x39fa40ac0351119)))) (q (q (q (w 0x53240bc1cf1966 0x257a0a6c15107f2 0xb9a40cc10701fe 0xaba029c05300a2) (w 0x206e18f89a10442 0x110c60f8a3306b5 0x207674987b486b7 0x213a410cc4d1709)) (q (w 0xd44254823806a 0x20ee01a884c904b 0x2a5a45fc4891b75 0xdd426b84d9079a) (w 0x1e4c0ae80170176 0x7943bd86c30a06 0x194463b87af0386 0x33f43e7861d0bba))) (q (q (w 0x15540b28835040a 0xc6c0c7850d0452 0x14d42788ebd1072 0x79657c82f1013a) (w 0x2c1c28683670aed 0xaba114c53509e2 0x10ac22180d315e2 0x14b42bc81730926)) (q (w 0x18740ef84f10a6a 0xbc404e831b19fa 0xaba26bc83915f2 0x15540698c770d3e) (w 0x135c731809518ea 0x20e430e831b0bba 0x5cc178809d19fa 0x77c2968ab907e6))))) (q (q (q (q (w 0x135e278853515f2 0x20a46cd89190765 0x14d427884d70062 0x120441a8af905e2) (w 0xecc06485ba89af 0x20a46cd84291892 0x8a42fd86010062 0x13c424084d70a1a)) (q (w 0x2be41788cfd0a6a 0x8a2064c83503ca 0xbcc57c41e5833a 0x16c4f644d78192) (w 0xe1c5ce809b0976 0x110c378842b1cc6 0x128c63a886d0f96 0x20ac3d7815b01ca))) (q (q (w 0x1fec29a84f108b6 0x16e26b88350192 0x336c178845b0ff5 0x11a44148031106a) (w 0x11b4415409b80b6 0x26e02d809b0193 0x16a26bc05d02a9 0x26c30e40c98192)) (q (w 0x242a26cc0c9098e 0x20e42aa85dd0e3e 0x11fc154471f813a 0x1e243c186a50dfa) (w 0x2ae41b8847f9216 0x1c7c286817303be 0x329c4b4809d0636 0x16c234882909b2)))) (q (q (q (w 0x49c2bc809b1072 0x16e29a84f10192 0x2cf226cc4691051 0x49c2bc840f1932) (w 0x1d4441a853509e2 0x242c3c187851372 0x15e404d883900ea 0x14d427880c9024e)) (q (w 0x22202dc05b0ff6 0x1ffa044c2631cea 0xf4c64b409b88b6 0x13c461d89d506da) (w 0x35433440c98a6a 0x3244af43d38556 0x1112064c4f11352 0x3bbc7d64669898e))) (q (q (w 0x13c411389a88e3f 0x140f28207040a 0x1f3c78c895e8f9f 0x1438f81e5040a) (w 0x79629a84f1024e 0x7922bbc5771abd 0x286a0f2c66908d2 0x11a433447cf8bba)) (q (w 0x14d427883a7084e 0x13c44ea81e50012 0x1c7a0f2c1e50a6a 0x7046788d630e1e) (w 0x19a629a84f105de 0x30ec4af470f8136 0x357c2fd86011352 0x10a42fe8591040a))))))) (q (q (q (q (q (q (w 0x19a42348a150fde 0x23462788535000a 0x794018870f10a9 0x13c409388d1000a) (w 0x49e02d81e50a6a 0x2fdc14d843119a1 0x79629a84f10fde 0x6741d38009084d)) (q (w 0x325c58389c7045e 0x672213c53509e2 0x325c583822f0076 0x8142bb470f800a) (w 0xe0c00781fb159e 0x2be416b82dd1572 0x2064002853509e2 0xb7623587b485af))) (q (q (w 0xb7457c82d711d1 0x13c440c810506d6 0x187216bc70f0a6a 0xb542ff81fb17b2) (w 0xb5c3878cfd15f2 0x14d429583830a5a 0x1d451141fb89e2 0x11ac400886304ea)) (q (w 0x14ac0d1837103f6 0xd7c29a84f10a5a 0x2b3c5af41fb8e1e 0x14346af81e5040a) (w 0x796002853509e2 0xb766be8a430f69 0x15dc1ba8205159d 0x7941e782dd0c32)))) (q (q (q (w 0x7ec2348cfd15a2 0x14d4278870f05ae 0x79602d8127000a 0x2b3c1138ca10191) (w 0x15dc0fdc205040e 0x1429a84f10c32 0xc430e42d799fa 0xf3c16b42dd9096)) (q (w 0xb5c0fd8d5e85af 0x33f427882dd0c32 0x31da0fdc0050a6a 0x1421342d78b4a) (w 0xc430c884a86d7 0x81c2f580c88e1f 0x2a5c1d383af0aee 0x7ec296852b0396))) (q (q (w 0x13c467e870f06d6 0x17aa064c0050a6a 0x10d42bb8cd1040e 0x2a6c21383a7075e) (w 0x3c4416a853509e2 0x13d428a846d0c3a 0x72c29580050192 0x7ee27885350a5a)) (q (w 0x109a1b5c06910cd 0x8146af8577079e 0xebe29a84f1159e 0x81c11384350b75) (w 0xb541d389c70aee 0xebc2978375038e 0x7ec236861d1e22 0x14d427884f50a2a))))) (q (q (q (q (w 0x49c0f280050192 0x11b442541c780b6 0x71c103c03103f7 0x49c00281e50192) (w 0x1a7c63b40c980b6 0x71e0ad8302824f 0x16e02d86690191 0x16dc3bf84570e3d)) (q (w 0x70417782e105ce 0x3312064c539198a 0x21520f2c53908d2 0x187416e80311bde) (w 0x10f41128f2a844f 0x18741138f7b0576 0x3459b846d04c2 0x1dfc2d785b703ca))) (q (q (w 0x96c4ef83a7159e 0x331406483330af2 0x14e402d87e105de 0x6841808ed283cb) (w 0x3ec0638ab5042a 0x7c40fb80511702 0x70400681e51b16 0x2b3c3bf85b71a96)) (q (w 0x14e402d80c904b6 0x2b406641e585de 0x2dec0d08b45015e 0x42c1418ab5018e) (w 0x3240068b371576 0xb40158130815b 0x51409e818d159a 0x3459b80ad01f6)))) (q (q (q (w 0x3314064805d08ae 0x36a2015c53905de 0x2ad40d082ef1cd6 0x362c0f8835901f6) (w 0x704177800d0056 0x14e466280c90fc2 0x257469388c100ba 0x16c17781c103ca)) (q (w 0x284c22a402b8a72 0x14e430e8968805b 0x3e7c2b983b2815b 0x31e18d892c815f) (w 0x32606b80d50aa5 0x35c3ec86d71679 0x102a066c06d06c6 0xa4419e82710d1a))) (q (q (w 0x1b0c4188d551436 0x31dc3bc89010ef6 0x18744b485dd013a 0x20e42ab882b0a72) (w 0x16c015882d106a 0xc420b89688263 0x136409ec05b0a72 0x516236802b0262)) (q (w 0x1adc16f8ed10c59 0x19c03686c30f26 0x4e465c871d00e2 0xe41af836f099a) (w 0x27441883cd0882 0x103c02d8d3105e2 0x28ea09cc4291056 0x12bc09c418d8c72)))))) (q (q (q (q (q (w 0x34098813d1052 0x4c60a2802b106a 0x1a6409585791295 0x20a2095c8db1156) (w 0x9c4346812b0852 0x20c450d829104d2 0x1d443b785b50842 0x31dc3bd86c30eee)) (q (w 0x27441685570bba 0x4e67728f908257 0xbc430c812b1071 0x16c29c8d310ba6) (w 0x4c40158145106a 0x4f634382aa8257 0x124c4148abf1cc5 0xa942208139093e))) (q (q (w 0x16a427c84fb06be 0x1c9c3a88ed7027a 0x1dd43bb86390d4a 0x155c18d8c770ef6) (w 0x174c30c88390bba 0x4ac69882f1013a 0x20b441a81450262 0x16c29c802b1062)) (q (w 0xd7c6168baa8057 0x39460984490622 0x20b42ab87af02b6 0x4c607284488257) (w 0x1d3a095c4a30255 0x13dc404865f121e 0x1d42ab8003081e 0x11b4095413d8542)))) (q (q (q (w 0x20b4179813d1056 0x2bcc2cd41458ff6 0x26e43a88aa5146e 0x1dec3ba87770d02) (w 0x57c60983110e5e 0x11241af8afd0f26 0x155c3fd80e50946 0x20ac23681a1905a)) (q (w 0x16c4168275027a 0x168427582f30ff6 0x16c41a802b028a 0x2d3415b87ec828b) (w 0x20ac30c85230e86 0x1cc17988290006 0x20e402d802b0ff6 0x106c2744145828a))) (q (q (w 0x7c62ef88ba83cb 0x20b43b6813d0139 0x1b1c324413d8ff6 0x1b5439288b511b6) (w 0x12242438ac90dae 0x2720fbc5dd1172 0x34c07286fb169e 0xd7c1b184491952)) (q (w 0x1214243848903ee 0x155c2ee8cb51172 0x20b441880731072 0x7de3fd8075081e) (w 0x17742ab840f1171 0x96e0818cde844f 0xdbc3e58cb90de2 0x12141e680390882))))) (q (q (q (q (w 0x10a4416800d044e 0x20d441581f71052 0x462141c05b0056 0x20e427b865f14ce) (w 0x7dc41484290506 0x1d441a805b105a 0x7de415802b0ff6 0x20e2141c35f1399)) (q (w 0x11a44148073027a 0x20d4015882b03ee 0x13ac0d0413d80b6 0x9d423685dd0256) (w 0x1fec41a876d013a 0x4f455488390056 0x4ae02d882d028a 0xaaa09ec31d0d19))) (q (q (w 0x38a43d5414585ae 0xc6c76b81388343 0x1ffc3b688070aae 0x18e435287510342) (w 0x2eac3b6877b0eee 0x3acc41941a18636 0x14040c088a108a2 0x236c455835f100e)) (q (w 0x2eac3ba87270ede 0x1ffc210876d0636 0x35462484430892 0x128c0d080d301ae) (w 0x2c4a0d0c76d08da 0xb9c05985b70b9a 0x754199879b09a6 0x56c21f81891eca)))) (q (q (q (w 0x11b43e583b30396 0xf1c1e887b70946 0xe4221836f01a6 0x128c23682750fd2) (w 0x1a8c29641f78636 0x3be41a185cd1626 0x72c08084d312ea 0x138216ac5b50b72)) (q (w 0x38c3d68bf90c8a 0x1f2c39f82d50dd2 0xb560ad84a308da 0x34c4dc8dcd0891) (w 0x140c0ea84130d7a 0x10ac16a879a83ab 0x128c0fb87b703aa 0x684401831b08da))) (q (q (w 0x686095802b00b6 0x128c0728a331929 0xa4c176846d1ace 0x4ac02d81a1013a) (w 0x9a409c41a18056 0x25ac13a8fa483ef 0xdfc3ff884d1a7a 0x1cc3f880d3013a)) (q (w 0x186423685230942 0x4ac02d81a100d2 0xdfc42a41a18056 0x2f8c38342d58062) (w 0x377c710899f01b2 0x236c33e87290ef6 0x1a6c35086a51156 0x38bc2198f3281b3)))))))) (q (q (q (q (q (q (w 0x11241af87530cf2 0xabc06980d701aa 0x5f443f80d9136a 0x10a442a84210636) (w 0x255c4e440d980ea 0x145406c42d782fa 0x366251846d098e 0xb7616b84851091)) (q (w 0x2dc05d808f00f5 0xdbc0ae83c707a2 0x128c22080390f7e 0x2e2c1308b3508da) (w 0x202c437817d0cf2 0x202c16a806901b2 0xb5a03dc86f013a 0x11b418d807b0946))) (q (q (w 0x21bc04e82d500d2 0x404590407b9016 0x295c534893d12be 0x343df80d99602) (w 0x1ec16ac2ed0526 0xbb400680d880f7 0x68403d40d98526 0x1ee095802b00b6)) (q (w 0xd1c45e848702dd 0x270c0b7c5dd12b6 0x25020d0c31b00ea 0x20643c840c98192) (w 0x12bc48c803905bf 0x2bda180c4690852 0xd6640c82df0536 0xb74677865b0405)))) (q (q (q (w 0x12bc58f888d0636 0x10a4234886f0072 0xb7c06e8c32875f 0xebe2348429075e) (w 0x215401881a11119 0xb5404e817d075e 0x21bc431887f1016 0x1ec095802b00b6)) (q (w 0xb5618d89108343 0xebe16a8cf310e5 0x167c18885b11a31 0x1d542578b65088e) (w 0xf8406986bf06be 0x1d454784f71eba 0xc469e884d081e 0xebe04e8275075e))) (q (q (w 0x4ac17681a10056 0x5e43e8442780b6 0xc6c25286d682f3 0x35434e8110887b) (w 0x10f40bc80ed0516 0x155c066831b081e 0x102a088c0c7090e 0x1c746e5859f1e62)) (q (w 0x197c31c88b50ea2 0x19b437241798cb6 0x10f606a810f18b2 0x1b0c35281f706a9) (w 0x44c6d6840b0e3a 0x3362ab80cd0636 0x196c0bc89571c79 0x121c088843d019a))))) (q (q (q (q (w 0xc6c2ab80c71982 0x103c018880f018f 0x109c40388030ffe 0x2740d0802b00b6) (w 0x102a066c12b05da 0x12bc62441119282 0xe0c25f846482f3 0x4ac18080cc83ef)) (q (w 0xe406e82de884f 0x10a423482df9892 0x15444d589fa887f 0x1d4165445780ea) (w 0xb7a252c40f0597 0x11a42148457090a 0xb7e09580cd0342 0x1de421f89010a9d))) (q (q (w 0x177418d85570be6 0x109c16f8803101e 0x16c176809d019a 0x3360d0812b0056) (w 0x177401c84851171 0x10a454c8359081e 0x200c407855708d2 0x4ac015805b0602)) (q (w 0x27216fc0cd0342 0x10a425243598006 0x11a416f81a1084f 0x68415083af05bf) (w 0x2eaa21fc05b0056 0x1cc3ff44578eee 0x31e20780c6894b 0x103c26688b71755)))) (q (q (q (w 0x1ffc40380c689b3 0x68416f84a5101e 0xac02d843f1006 0xa4c0728c94818f) (w 0xd2406c810a887f 0x10fc005800901ce 0x33416f80c7013a 0x31e095802b00b6)) (q (w 0x155c39288b513b1 0x36606c87b4819b 0x36404e876d1001 0x216c0d0802b0256) (w 0xae03d805b018e 0x219c01883011095 0x31c09580d90056 0xdcc1d4402b80f6))) (q (q (w 0x2c7c01c405b9472 0x31e49188a080f7 0x9d46ea40d99aaa 0x4ae30c85d28217) (w 0x11020d0c4a918a9 0x193a16fc42908d2 0x6ba180c00f163e 0x10fe205868d0672)) (q (w 0x15342e48901066a 0xcd41ca44a58d82 0x6bc062834e866b 0x1ac431c8117094a) (w 0x3cc19a843f0e3a 0xce40db8e60818b 0x45c00f8167018a 0x1c4435886391156)))))) (q (w 0x3cc19a843f0e3a 0x31613c891a803f 0x5e448c80e30765 0x68c46d89d082cf) (w 0x17744cf89a50ede 0x185c4e08d10835f 0x6de19d846101d2 0xa762f4829d19a1)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1026920227353051177),(2,127008962437301),(3,234198726703366148),(6,163),(7,119860593524869),(10,119860593524871),(11,68009715098090362155139208),(12,119860593524883),(13,67103315912816914985115793),(15,20771479608898642668840876385602174997),(21,16711999542),(22,436899747228860438),(24,139103724535895),(26,16979533911),(28,120960776290437),(29,136903627415685),(30,1031414484353220741),(33,4464589481486764572694),(34,13209129821303330324487),(41,855785096552194183),(45,309078187232527056794331992904369838310379680505905196),(50,5838921769),(52,138555177050236),(57,139103523110999),(61,118761350348933),(62,11275468937),(63,125358822563987),(68,1819630178432098345),(70,712711),(73,8781695141208057888974),(74,8707908163813708087502),(77,616563963479774770180395901014),(78,1474612),(79,113260906021007),(80,118761014722739),(82,100066162040855),(83,8117288034900619427857),(86,9298280536465456144553),(87,66497856775239680685817969),(89,62870046294216368882516103),(96,15385134050509878108179),(97,1040433780048076967),(98,508960089576013841),(99,21542969406),(100,1842126185061326889),(101,1860047126156468231),(102,15385147569556372815908),(103,571997517233665424536315781252),(104,118209647992979),(108,8389115957),(111,1135006621899997308),(122,1396163717401862163),(123,12618969110134265290759),(133,13577366650333441073193),(134,1121496924677128340),(136,7140101464690489106736088684503060),(147,1391681012522385461),(148,15827815377532200001548),(149,1139547610493493464),(150,7674638250120938897544),(152,120960776175797),(156,6247675436386975157466415852011540),(158,15089999660526044921902),(159,25301065790),(160,67405289081771194986889352),(161,626464157034196875981207249029),(162,114859316620748507757060116),(163,1540278906820108357),(164,1819630178902294588),(165,53332153065480),(166,7637807818416556556438),(167,8302021208908934291598),(169,8191340761509778415758),(171,8191210140077751648279),(176,13135468944695324999685),(177,139103322169492),(178,16913375373),(179,9335174016365933674609),(180,136904097587350),(182,1013431426019033128),(183,2535563674273743309077527222624264),(184,562984041973194774),(187,562974695184465925),(188,139104932782228),(193,13134568224772871004165),(195,762659319474213650280250245124),(196,9445746394416664912031),(198,29059375124),(204,1711436586065436741),(206,810742502202318980),(207,1026915284316102788),(208,9445872500154570506385),(212,7708108024709140588039879178502148),(215,574474002032990514239733424178),(216,128461577598983638876569647),(218,10846928735012546469894),(219,65289927305006451322708021),(220,563017030408970281),(222,4169401053806370037768),(227,623989789994563116374036742284),(230,819750800968704134),(231,1035923583082487942),(233,563012082741321769),(234,8117540232078148575249),(240,1585329198691262513),(241,69520245214845787398389897),(242,77379554481080115515359377),(243,24696938593),(244,14056914439506230026321),(246,6912925751),(248,563009333559525467),(249,72241877799447149084442760),(250,139103657795686),(251,8523364151436311257238),(252,14906689648744494219308),(253,1121515618588950614),(255,4501501006573151379494),(256,68629102907557883435809344204633726980),(257,18791718953),(259,76473745609624827953840224),(260,8389320759),(261,66528037625918),(263,7584145495),(264,59485244986134619735526171165673766956),(265,15436669071),(266,102266259734690),(268,13578406981846893895725),(273,1711436585998188589),(275,563012082607071324),(276,9298280536465791615140),(277,69219342092158518741434516),(280,70126147123818736689520804),(281,70126147164347284642439316),(282,125358352932996),(289,14647975868945192624151),(291,99135606872476204293734404),(293,1950104272545177622),(296,4564054720894298257203219592708231),(297,4612194981816908087344),(301,8523368657784919023751),(303,106390084289540685469958188),(305,21475221545),(310,61146779980861834829728285065610313732),(311,175930249420817),(315,911223011752837792163388792849),(320,12550807720),(321,115458653790277),(327,32038563591343554183880708),(328,21475860539),(330,31133455853812146300698664),(334,9335092958719131476115),(335,837769598330101906),(337,1387141674538803220),(344,563012082740944949),(346,51509735027116656698627264127892119556),(355,210015110176847),(357,7969961829217642086441),(361,124830114099735463992156182),(362,563012082338275369),(363,126038634235050572542025769),(364,277331515939669833294834925612),(365,1044962115263848503),(366,126038486251270416774897705),(367,136903963369668),(381,1396149423549374486),(382,8121040951),(383,262462330902642123870004674578),(384,981903479848206469),(385,76170444013856571874508940),(386,16040706235),(388,70126147164347283568476294),(389,124258908332187),(390,175925887311889),(391,115465034386599273395052606),(400,1013422626436186257),(401,14020966716627682312237),(403,47832447229974),(408,5838921781),(410,68723436609558),(415,4464589504026753015849),(419,8388993065),(420,828762948898046100),(424,68726724976688),(427,887298196832829572),(428,1026874047126208553),(429,66498889887486700271337606),(430,10000318516),(437,138555176222816),(439,125358017388676),(442,1044962122311254214),(447,1139547610225058007),(450,986376289995882636),(453,126458200178887),(454,153935184723973),(455,126457663250566),(460,1044961022799282309),(464,191323345518685),(466,1837526928123871308),(468,562200971036788626617051219028644070801452),(470,932334193106534532),(471,571997214817580924713529253929),(472,1612350795918647383),(474,8449613208337075708063),(482,66526292402229),(484,61147003104704681321083656176239214633),(486,1121518367771648162),(489,762601289559132622183368818694),(491,153937466695687),(493,62128917102660),(496,15975119085003753037832),(497,1022653937483565694363330273350),(498,1153060607592718397),(499,15680227902597896912910),(500,68727597342768),(501,37222724788103240020365959704943403144),(503,7637744768020833730696),(506,68727597539398),(510,6789226077373397647508),(517,15054128499942889439329),(518,1585335794821341201),(523,1157564209167106229),(531,972895724596109353),(537,1333121018596024361),(539,508936998019768340),(542,262472608100432061256400281609),(546,9298280536465792041176),(550,5839044663),(553,1441244249399885884),(555,1909594969065955388),(556,122105418761066291059302436),(557,9187519006122944765993),(558,136904097587398),(570,15237452008780970213426),(571,15237560094622271291418),(573,25636610095),(574,139103053660256),(575,37782990538505032326094884),(576,127008962322565),(577,1126023616599310495),(582,66525151658025),(584,8301967182756440096913),(586,508967237542608944),(587,69520835582720337614618774),(608,508960087763918869),(612,14021110831815758454861),(616,8412724226536854765700),(617,8523251546600273862791),(618,100063679094838),(619,67102725648525156399825031),(620,563012082607071292),(626,8412706209390170570900),(627,68628656840651636662133108715886927942),(631,66528037273641),(633,110016271317446433922424869),(638,180326685523973),(639,517288350901202567492977914605763867754500),(640,13134644792563807584292),(641,175929444237329),(642,1139547610292166804),(643,1139547610292166844),(644,71637304308265030409142420),(649,8302007728900404772999),(656,111234310927540375217610761),(657,139104932864148),(658,137453853434015),(659,9445872504553489522904),(660,1135044010866114776),(665,1612345296145489967),(671,13577312604388663336997),(673,1860114204955697207),(684,8389599287),(688,162735304548388),(691,13429734148748914294828),(692,277330607474187983474303238160),(693,37480722248663321169739820),(697,990895282853240979),(698,9187528014426543669428),(702,13208377720165559361615),(703,13577312601638340788271),(709,14094960856855441358926),(711,16040902862),(712,16040706222),(715,210015110439015),(721,436899747228794902),(726,1878068121400131634),(729,139103723774005),(752,15237402456538739040278),(759,6937277362911205752382561066336274),(760,153935319040007),(763,1711436585126035516),(764,1711436585126035509),(766,70126220951342823417462991),(767,125908712800453),(769,96718235010760385149198357),(771,33854018585804027250196524),(775,1823986987552620550),(784,213856219611140),(785,100066832932904),(786,216055242866692),(787,123709958054038),(788,508939745993342984),(789,69520835582720337681768598),(790,222652312633348),(791,986391683225870484),(792,1013431976446263441),(793,70126220964835477874401430),(794,15385147558008749203476),(795,32988570238984),(796,3547417),(797,77380587633858424919949360),(798,56628540227591),(799,6003845798770920023015486570676228),(800,66527835906070),(801,1747451636101980164),(803,188023401275399),(805,3252501),(806,25636069431),(808,1121523316177617062),(809,3252503),(810,1950087778931122184),(811,3318039),(814,18790817814),(816,3514649),(817,279256165802983460),(819,3252517),(821,3350821),(822,53332153065494),(824,3252519),(825,216057591799814),(826,3350823),(829,3449129),(830,3481897),(831,616563963479761275878819299462),(832,3547433),(833,14646976032994075500562),(834,981897982155833478),(836,1751958535203831884),(837,27649777761),(838,1842030525603495980),(839,123709958054086),(840,139103322169365),(841,3350833),(842,4575269962973801226318),(843,1824016129241759820),(844,227056735150159),(850,3547445),(851,34087612104721),(852,13134545706772720951337),(853,74962182506742967994728631),(856,3547447),(857,37480611392548597437677612),(858,626473226191728011716364353695),(859,1819630178902294581),(865,3547457),(866,7181353014),(867,14093875471750777110589),(868,15101255861),(869,3318085),(872,3318087),(873,3318109),(876,563012082741321798),(877,3481929),(878,3514697),(880,224307217989731),(881,1013430876867543236),(882,1783483732595425356),(883,756685010740740136),(885,1134987379439861884),(886,11806880077555700301872),(887,963850593599782998),(889,277330608876325199904686833680),(890,22951944211),(891,89462429297534701574176774),(892,9298226487219660783764),(894,3449175),(896,3514711),(898,1008886589873487968),(899,3911142140323983638604),(900,1396182408629723183),(901,391847256468676630),(903,77682819084264536679022688),(908,1711436586065731629),(909,65591494578024475350147206),(912,927853684095934598),(913,8389599342),(914,3416421),(916,3481957),(917,2924897),(918,37783101291044111051563044),(919,14020088513050473963580),(921,3449191),(922,3481959),(925,277331515939669825596911108140),(931,8120664112),(932,4612231004563861577748),(936,3481969),(939,15385147569556507369540),(940,9335065910729732423820),(941,6247244619348885847475057709973510),(944,37783101106373986005458964),(945,1139534415280095380),(949,1117012568181407864),(950,563012082606710825),(952,68010194893606652984156305),(953,68726859554903),(958,3137845),(966,1724939137335443543),(970,188022595969046),(979,1612350795918622807),(980,1720571877821046854),(982,1013428677172691077),(984,86871217586308),(990,262474118076930293647676858374),(994,17181941941),(996,557139516568425717738950090902),(997,14765719699),(998,9335178526560819085460),(999,68726724927536),(1000,54500498012690629842802972243997556740),(1001,9445872501804441993364),(1002,633901773084911518937993347217),(1006,1333122117302255623),(1007,1121523315305259177),(1009,115466436739913713262755895),(1010,25300492310),(1011,140754468692149),(1013,544968543817842708),(1014,1153060606586691772),(1016,1153058408301519029),(1017,1612464595372122159),(1018,1441321209106374676),(1019,574474002033391397286920388742),(1020,1220742),(1022,8120680508),(1028,1657386792527724585),(1032,68726725001276),(1033,1657393389933207569),(1034,68177842012247),(1035,4665370207171640728446653743300742),(1036,118209782145156),(1037,14020912673427523215380),(1038,1008906931979452512),(1039,9445746397716005183648),(1040,106390047396052540400025678),(1041,1139537163924217958),(1042,1139533865389334624),(1043,7220787912409933663545093641322532),(1049,222108462866476),(1053,1139536064412590180),(1054,1788117074393088004),(1055,756672915240050728),(1056,66528037290001),(1057,13209409044479287631951),(1058,76472675441733133778714769),(1059,1116972980930379896),(1065,14094924823110015828030),(1072,178676478173188),(1078,125908847100037),(1083,1612345296145604655),(1088,115465624150921100168511526),(1090,227056735281190),(1092,2535563673064669874986708757757996),(1096,188023401275474),(1097,1540287703248683087),(1098,139105000063164),(1099,9298194909241214246999),(1100,12102523333613012975620),(1101,53332488298516),(1102,855785096552554646),(1103,1040450275608289415),(1104,25636610110),(1105,69521204589670399349014662),(1106,34156213174253781957345348),(1107,47833453608980),(1108,47833453608968),(1109,3383639),(1110,3210102802482377187369),(1111,3383607),(1112,279253416017051656),(1113,279253417023684628),(1114,3416445),(1115,3121505),(1118,563017030409396301),(1119,37783027504065619404734508),(1121,8052884167512744383904839171907605),(1122,15385147558008749203492),(1123,4501501006575768625199),(1124,8120885303),(1125,14094708648675883016214),(1126,27716411414),(1127,188570405363734),(1130,436896997980028950),(1131,9445872513348978540692),(1132,1396149973036736534),(1133,3383679),(1134,3137917),(1135,391858251719172118),(1136,5192923325414011229632064122232981),(1137,4612194984565821636688),(1138,1612349146651205702),(1139,31133418915285803584520215),(1141,8121098337),(1143,277332120402588647808677019694),(1144,855785096552300595),(1145,67077592064092),(1146,25703489616),(1147,27716960318),(1148,21542944830),(1149,57430765657770606170251351),(1150,436899747228958790),(1151,197369921331262),(1152,3514721),(1153,23689936956),(1154,21542740048),(1155,544982837938790420),(1156,188023401275411),(1157,25636610158),(1158,4169428086949476229161),(1160,62128917020713),(1162,68010194893611054184792209),(1163,210015110414398),(1164,16980312211),(1166,25636585527),(1167,25636610103),(1168,828762948898177174),(1169,3137857),(1170,8120680496),(1171,1121520017173307554),(1172,4612194981816908087334),(1173,279253416688271382),(1175,1261074419808641029),(1176,21475287088),(1179,1724940787072729168),(1180,32039854985043497118449708),(1181,7932928714643804070023),(1182,103366442524819),(1183,1612345298024652847),(1185,1002834798520928818214163882005),(1186,7342659925882862485639),(1187,216195324518252552),(1188,175929444196369),(1190,77380587498732848208527522),(1191,34156176249234388490338350),(1192,210014305050686),(1193,139102718148756),(1194,93095405623582556569378866),(1195,3416373),(1196,1333121018595975206),(1197,68725987049532),(1199,9798992004),(1200,92368641335345),(1202,7382482992),(1203,4169419057209629024276),(1206,1031445275376517253),(1207,1612350795918532659),(1208,3383655),(1209,25636331582),(1211,197369719611414),(1212,1139534415481462938),(1213,1013432526134640680),(1214,1819512527466643500),(1215,563012083210911792),(1216,508967236401610800),(1218,139102650925237),(1219,11275468849),(1220,1116958684795445268),(1221,77379554463065167384281233),(1222,563012082741002288),(1225,819742003734659205),(1226,3121529),(1227,1391681012522254396),(1228,68725987049525),(1229,8120664119),(1230,32989040254996),(1231,208915598639164),(1232,208915598770236),(1233,563017030878871612),(1235,170427993702438),(1238,176474837819428),(1239,210014304854078),(1240,7932987261437885997188),(1241,563003285842878534),(1242,1387177408666705956),(1243,436899746758705172),(1244,3449161),(1245,210014909030479),(1246,436899746759098376),(1247,53331683229704),(1250,262474420308376188456381071364),(1253,1661854653530554376),(1255,2695465),(1257,563017030140919868),(1259,1387141674270367780),(1261,828762948898160788),(1262,139102919516319),(1263,16040706239),(1264,193522435891277),(1265,1612349146651205719),(1266,1396149973036736550),(1267,139100905914530),(1268,1076480171736342663),(1269,67076719607870),(1271,12282224787),(1272,1139547059999326328),(1274,56630687752233),(1275,3209981195944777252884),(1276,846777897163571333),(1277,508960090381402120),(1279,170427993727014),(1280,19931783206),(1283,1261055728110698504),(1284,1026920778988101686),(1285,549501284194312233),(1286,279256165802983444),(1287,193521630584924),(1288,1396163717401862182),(1290,140754200363223),(1291,436896996771946513),(1294,1153058409375260853),(1299,180325276237865),(1300,14020088513050473570349),(1302,218254266122244),(1303,1121527164602982598),(1305,120960775921797),(1306,153934379532305),(1311,194069171585092),(1312,846777897297813668),(1313,986407080079646870),(1314,62129319632937),(1315,180326148710470),(1316,508960088904769556),(1317,508967237542461481),(1318,69219305189674169667272909),(1319,1121496924677243028),(1320,1477242806694625348),(1321,1783483730447679532),(1323,103915996954786),(1324,92365486956553),(1325,11363757328498919055401),(1326,11806479219254102499369),(1327,270246217768943636),(1329,1139532215585407016),(1330,6493970066010637697160),(1332,1121499673590669445),(1333,92370050818182),(1334,828761849185280148),(1335,436899746758688776),(1338,118761685811348),(1339,1121499673590669476),(1340,96718235010741691102576644),(1342,1121500773102297238),(1343,9335097462319832473764),(1344,123315045764145496264917068),(1345,19931512840),(1346,120960977666244),(1349,68725651243063),(1350,153935319212039),(1351,508929300297318408),(1352,3449113),(1353,2629913),(1354,136903627669652),(1355,117661570228358),(1356,136904768676024),(1358,1261128856037261320),(1359,454892702778335252),(1360,18790916101),(1361,26391030841364),(1362,162730942472230),(1363,15237506057473788264470),(1364,139104932864184),(1365,1477242804882251784),(1366,544969643463712806),(1369,105015240097950),(1371,1044962122512515238),(1372,1121523316177813670),(1373,117658348609669),(1376,1013430327178879174),(1378,9150553435095270719608),(1380,180325276221481),(1381,1139537714687090857),(1382,60150848751903525773131908),(1385,4095641104608263618604),(1386,66527366406199),(1387,4612194980714644955184),(1389,391846156487016468),(1390,62129319977047),(1391,68723637977136),(1392,62128246087728),(1393,34156213174254881670037540),(1394,1612350795918647366),(1395,1657386792527913008),(1397,950363987329343654),(1398,9445746396066469306528),(1399,96718235010741691102601220),(1400,20737663086),(1404,1121523316177961144),(1405,210014908588079),(1406,508966136084504593),(1407,71937838568131166416920721),(1408,8523224525002509770911),(1409,563017031751532604),(1410,68727597662268),(1411,1121523316177797284),(1412,18790801415),(1413,8389599294),(1414,626464157218722869561577955476),(1415,117655261208647),(1416,732948758531360015135107252228),(1417,1044962122310688903),(1418,4612194984565083340848),(1420,12102055022478920122376),(1421,31133566489221897969254408),(1422,9664471121),(1423,14832746629),(1425,1612349146651090982),(1426,34088887427092),(1427,1031425481885761669),(1429,828762948898250902),(1430,270245117116448776),(1431,1612349146651205670),(1432,4612194981814290841641),(1433,6789226044384961421399),(1435,105016045478050),(1436,828762948696850495),(1437,9445872497405791338684),(1438,1477242806694608904),(1439,8117414159882596286597),(1440,13208332683068834127879),(1441,10331005444226247024648),(1443,1139531664621265005),(1444,6494006103054195196039),(1445,7464206539423253271344979938164740),(1446,139103322169540),(1448,65894242622850078675615876),(1450,8412679167448890220630),(1451,140754200223928),(1453,162730472669201),(1457,1130504673687797908),(1458,175929444237353),(1459,66527768838189),(1461,28991823952),(1462,3173083187703512612868),(1463,549501283859177552),(1464,1603336999258103813),(1465,614085362838499057492575682680),(1467,13909308957866978517030),(1468,170428463505427),(1470,120960776290485),(1473,8187789372),(1474,4575269962973801201740),(1475,5838921776),(1476,9150431836806961201300),(1477,162730942472228),(1478,162738794266665),(1479,139102718148789),(1480,990910679371653253),(1481,9150589481488032718968),(1485,202317723689040),(1488,115461875015701),(1489,68727597793372),(1490,194067963502614),(1492,208924121587772),(1493,1711436585461653564),(1495,8412706204990915911840),(1496,115456326888307565126860844),(1497,1711436584052031547),(1498,508963389251969046),(1499,1711436585461653596),(1500,9150553421901131186296),(1501,1333088032240345093),(1502,25636487259),(1503,1720545485649223727),(1504,180326417072145),(1505,195720251220004),(1506,3129451),(1507,1373656166504710220),(1508,1396146124343336982),(1509,688378080897308045903734677522),(1510,950360688592978068),(1511,9335183030162929942732),(1512,8302034751047588896913),(1513,28790497372),(1515,108210298300759652438523911),(1516,1013430327178879126),(1517,8191322758108935544991),(1518,8120336392),(1519,8120352776),(1520,1603340847884836932),(1522,981902380337037398),(1523,3129403),(1524,8120352788),(1525,4021867642411983519822),(1526,120960709066900),(1527,153935184994309),(1529,1720568579890094159),(1530,43985028694024),(1533,1333121018260430853),(1534,21475229743),(1535,990910122031710216),(1536,8449613206687204286623),(1538,10000211990),(1539,544961945942671368),(1540,470472529852408370454791004168),(1541,120411020476564),(1544,66525822746632),(1545,8412706192895818137760),(1546,1720568578346590287),(1547,4612194980714644955177),(1548,68727597793340),(1549,23623114831),(1551,120960776052883),(1552,53198639737299335484866695),(1553,1387137825576951828),(1554,5192923325111779774727305236488341),(1555,210014103388219),(1556,9445872501804441993425),(1557,855784546460033047),(1561,1026939476390346884),(1563,563012082740944937),(1564,21543182344),(1566,279256165937201174),(1568,950360688727080999),(1569,124809335308436),(1570,1711436585126076507),(1572,136903963369620),(1573,136903626825749),(1574,23623114829),(1575,70126220951332925597876358),(1577,13909353997715435724841),(1579,8117490733720645304465),(1580,26642366473),(1581,828761849185288354),(1583,8412548563055132721192),(1585,1603350193599430733),(1586,130307430326404),(1587,99143944944950097314693188),(1588,1153060607860932660),(1589,1396172513025081391),(1590,124832438024644398577795112),(1591,51509735027116656698627264127892078596),(1592,56826647010265992777535161801512435756),(1593,13209454080476299665487),(1594,1031448024223162516),(1595,1711436586065690677),(1596,207261163397156),(1599,62129789739070),(1600,23623114769),(1601,828762947890700311),(1602,62128917020720),(1603,1121522766153736407),(1605,8120508436),(1607,210014103363639),(1608,563003285909954620),(1609,4169459609949858037808),(1610,68915560935102388437680260),(1611,1121526065091354820),(1613,6752265023136403062824),(1614,118761685827734),(1615,815243901531111464),(1618,1121527164602982497),(1619,1153058409308528824),(1620,103367068692166221316587524),(1621,1860180166660776015),(1622,1035920280855961640),(1623,120960776290373),(1624,180327490813969),(1627,1153060608667295932),(1628,123160269267102),(1629,972895730301067399),(1630,193520556802127),(1631,563003285842878486),(1633,68727597809726),(1635,1540278906820018231),(1636,1040457422433755271),(1637,208915598639157),(1638,1333121018059104261),(1639,1261055727171174407),(1640,1126026915805282482),(1641,1387141674270367764),(1642,170427993702422),(1643,233650919079944),(1644,1477237308465381417),(1645,16980050101),(1646,23018790934),(1647,8523368657784918950023),(1648,67706413686994432560988223),(1649,8302034753247350751377),(1650,68009715161149554038136982),(1652,968375087236694163),(1655,972895731106570390),(1659,118761350340756),(1660,1724939137335443526),(1662,1153058409308528856),(1664,999917878962176135),(1665,8191327264457945768071),(1666,136904097587335),(1667,8560329705974935371911),(1668,8523395679382683246727),(1669,75264192600716641195188359),(1670,972895731106242695),(1672,170427993726998),(1673,30829305680793252013326340),(1675,18790662161),(1678,123709555359892),(1682,175925887426608),(1685,170430141227061),(1686,202317723713553),(1687,138554371571901),(1689,2695489),(1690,1657386792661942313),(1691,139104932921569),(1693,60479649742910),(1703,262474118076966323544475885574),(1704,1134986279256858705),(1706,175930249560117),(1707,262460819745340580137078677510),(1709,16040706225),(1712,886453927976558133305177079814),(1715,136901480063140),(1717,1657386792662081584),(1719,210014305050715),(1721,1044961022799651021),(1723,15385147558008279416877),(1726,1008926177124515936),(1729,140754468946108),(1730,11363649242107862130708),(1732,9335097462319832539309),(1734,138003474841748),(1738,210014909112399),(1739,207266130042959),(1742,990907379897245829),(1744,1616860993286889573),(1745,1071983720074371111),(1746,7382687799),(1750,224855966539780),(1751,574468863360720706075104714918),(1752,10920927384338698674184),(1753,1071984270166999175),(1754,115457027923135758315503660),(1755,224853684822022),(1758,1720443784716410942),(1759,4612194981816908103728),(1760,123625283092460846325055492),(1761,1477237308465479748),(1765,1711436585125765173),(1769,123709488234655),(1771,210015110160455),(1773,123709487833238),(1777,188023401308247),(1778,1153045214564843680),(1780,1697904892972613687),(1782,139103322169477),(1783,508967237542461488),(1784,25300549680),(1788,262470492037476331143924473900),(1789,123706333732904),(1791,1842030525804879918),(1792,227056064061502),(1793,262474420123940274566078980100),(1794,28790497360),(1797,34088082022438),(1800,37782842978067640652111918),(1802,1860043276791988246),(1803,544992185599803414),(1808,1333121018059104264),(1810,1585447395251560456),(1811,25636487227),(1812,123709488029855),(1813,1711436586065633325),(1816,14094452012776959737966),(1818,210014909087799),(1819,93695846661227923003334678),(1821,208915598762037),(1822,1387164214124453908),(1823,6004316229888901275515296751599620),(1824,202317723689001),(1826,1720513058714345622),(1827,1333091880732368901),(1830,1387137825308483604),(1831,10920963408737201324040),(1833,59847953106111429574983815),(1840,1819512527802261548),(1843,1035947774888738918),(1845,139100570427539),(1846,981897982156013608),(1849,53175367061161308051770947012514693126),(1850,1819512527668027438),(1852,1603338098971279396),(1854,68727597416507),(1855,53199193144132843315757192),(1858,1031427681043259561),(1859,860288145685758111),(1860,1261055728110870548),(1861,77380587552798587014054061),(1862,1387164214124494893),(1863,1040432131384615062),(1865,8264965591174996852832),(1867,1720442135448633391),(1870,6789226074075533926550),(1873,11363685274753373192237),(1874,1000371018179327175831755505717),(1875,1720550987703746607),(1877,9150409306713055330424),(1878,75264155684703894810968198),(1883,1116993323036344440),(1888,136349106503689),(1889,1117016417478754424),(1890,9150598490336890331256),(1891,9150598493085333971064),(1893,3023169),(1898,616564265785070718620582330505),(1899,202317723697199),(1900,13577312605485356417069),(1903,62126567899153),(1908,32039855025576994484183044),(1910,7768410484947010900460645147361286),(1913,9297983259302731743356),(1914,9298226487220197654676),(1915,1121522215793655977),(1916,8523220018653901873302),(1923,175929444237357),(1927,508967238280945744),(1928,77380439942792452984569952),(1929,117661570228367),(1933,1914091971422199856),(1934,1121523316176773159),(1938,6862963503626974257287),(1939,1044962122310992038),(1946,810742502202318983),(1948,14093861968099525885996),(1949,279807698323486957053413761044),(1957,53331682992148),(1960,6004321182253595136336352428212229),(1965,14906410425567597281333),(1971,122105418752059091603234853),(1972,8412706208290927378629),(1973,8781695141208057848015),(1974,77379554490089513927573649),(1975,18790645777),(1976,1130507972356915350),(1978,633900261816956547207403921528),(1983,1022421581367271574),(1985,8043708269821393158276),(1992,762603104460526585018107199494),(1994,1819630178432155692),(1999,990895282853126277),(2013,120960373596293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30c10a81f30a59 0x33f461282f283e7 0x186425085231552 0xe56236802b058a) (w 0xb421d9c4190c61 0xaa147c2cd051e 0x30a4274443f8676 0x25841a644a58942)) (q (w 0xe0c25f845c869b 0x13de2158c0a89d7 0x1eca0f0cba503c1 0x261c49544f981e6) (w 0x3c5a845398676 0x153e19d85a28a9b 0x16d421589e90a55 0x212a295c4430892))) (q (q (w 0x2d522a8c801115a 0xd7c1b68551089a 0x39c21084290892 0xac1b8895f1722) (w 0x203a226cc1f0fbe 0x1366401880b09b2 0xc0798cdd08a1 0xdaa26cc4d90007)) (q (w 0x200442d8863182e 0xc442e688d709b2 0x19fc1608bcd189e 0x28cc2dc84210b6a) (w 0xac1628b9101ce 0x307c4af844d0fbe 0x1cc104836a889b 0x136629a802b1096)))) (q (q (q (w 0x1ffc31180f311bd 0x108421484d90006 0xac29a87df058a 0xc0728c328007) (w 0x154e29a844d0012 0x117412d84d105bd 0x168e00485778852 0x39461985b91929)) (q (w 0xf4458980b28b77 0x112429585b506de 0x2407281591866 0xcec3da86a70f32) (w 0xac400884b01e6 0x17262a9844d0fbe 0x3cc2a186590cb9 0x17ae104880e8bd3))) (q (q (w 0x19b465f8df9142d 0x201c407878f066a 0x85c05a85e901e6 0x295c160819f044a) (w 0x2c4c1db81c900ae 0x16d41b783d10a5e 0x30cc224852b0b72 0x17245aa807301ca)) (q (w 0x2400987df0056 0x242bb8553089a 0x17ec30e4057889a 0xacc15c8cd10a1a) (w 0x13c42ec85d30886 0x16e421c8508844b 0x112415c8b068567 0xc94159860a8a13))))) (q (q (q (q (w 0x10e411982150c3a 0x8942d885b90a12 0x15c2788ab90392 0x4c2a985d90ba6) (w 0x17fc2844013889a 0x1cc294405795f2 0x15c1af855116aa 0x11341c483870856)) (q (w 0x1f7c210801306e2 0x2df409880030056 0x110c15c82288007 0x17fc328842b040a) (w 0x13c4184838700be 0x2be4284800d183e 0x14e2009c5350256 0x13840ad815f09f2))) (q (q (w 0x2ae468383ed0346 0x342c0098375145e 0xac27885350612 0xc00687df183e) (w 0x1b0c1a684528027 0xc4471a833b0f12 0x81405a819f0582 0x14b479385791ab6)) (q (w 0x2c4c1ba805900be 0x15e004802b0b9a 0x15c26f81890989 0xdbc1d383c707a2) (w 0x112427b85b90b6a 0x4c07286c91866 0x1f7c1ca836b0bba 0x2740048003098e)))) (q (q (q (w 0xd3c46686b880af 0xac07983110676 0x213460b885480bf 0x1f7c015805f0ffe) (w 0xb0418884c706d6 0x39c51985b90852 0x307c02b895f1722 0xc3ef83950026)) (q (w 0x28cc5e64003813a 0xc2dd8b9101ce 0xe04e87df0026 0x212a009c0150d09) (w 0x3cc2a7405796aa 0x39e45b8bb680bf 0xac02b805f09b1 0x30cc25f899280bf))) (q (q (w 0x10a41c18cef08ba 0x1fc009852900be 0x39424d84ad088a 0xc24284a3095e) (w 0x2743ef802b058a 0x4e00c80128007 0x4a00cc15f03c9 0x57c00c8aed1316)) (q (w 0x17e20d8ce28033 0x15e02b845b10a9 0x1c840998083083d 0x160469d41318012) (w 0xb4478e8cc68267 0x1e243c186b10dfa 0xac079833b1c6a 0x62412587888313)))))) (q (q (q (q (q (w 0xac079833b1c6a 0x16a45b841898bba 0x22d416681a90393 0x1e0436186b10e4a) (w 0x62471a885b0f12 0xcec2ee80f310be 0x72414741898056 0x295c04e41a9859a)) (q (w 0xc23688628393 0x2742e787c483cb 0x89604e8cdb0006 0xc23680ad0139) (w 0x2b5c78840ad844a 0xdac01585150c3a 0x2b44008275044a 0x8a60f2800308da))) (q (q (w 0xc441618173128d 0x1d413a80e50452 0x3cc04e80ad1002 0xc23684691096) (w 0x251a114c1e50056 0x9d403a802b01e6 0x14b42bc81888467 0x16dc5418aa50346)) (q (w 0xc4411981730582 0x39413a80750ba2 0x79411482f11002 0xac234884b01e6) (w 0xc236822506d6 0x200403a8629013a 0x3cc0f2822905e2 0xac23684691096)))) (q (q (q (w 0x11420c4c003013a 0x79601580f30842 0x32fc49c83390351 0x202c43783351c42) (w 0x2cf20d4c66d111a 0x7940d48a0f0506 0x1d4438e8e2503ce 0x22bc455867d0db6)) (q (w 0x196432f86390e4a 0xac07981170cb6 0x7a0d4c189194e 0x1c943a881130a42) (w 0x1c4c38b86c30c72 0x133403a80f30e3a 0x201c405880f1006 0x329c0d4807514b2))) (q (q (w 0x7e01581890a2a 0x6a632c865d0bd5 0x17442a1802b01e6 0x39401587c5003e) (w 0xaa00fc09d0006 0xc00f85cb0a86 0x7c2e78cdb0352 0xc01580f3013a)) (q (w 0x11a402b401f815a 0x6242638003013a 0x15c23487fe80af 0x272001c01f0006) (w 0x334389401f81ca 0xe056800280af 0x55a056c0150a99 0x279416787b30666))))) (q (q (q (q (w 0x344401540cd850e 0x1d445a541578006 0x198c35f818502fa 0x9146f74189869e) (w 0x7441d741a98476 0xc6418981a90f7a 0x269c42a840f0312 0x55c07580ef0676)) (q (w 0x213442882870a2a 0xc15080310056 0xc150803103f6 0xc150820682af) (w 0x2e141df8c668313 0x1adc50789af0da2 0xcec4b98855081e 0xc442885ed0a2a))) (q (q (w 0x62401580030542 0x1b6c48086b90f12 0x1ab435788af0d62 0x3cd40e6415782ae) (w 0x329c0c4cab903be 0x15bc30083f30b1a 0x12ac64b8b0717ca 0xac162843b0932)) (q (w 0xc4236884b194a 0x7360ab80030542 0xb141f9858d0311 0x62600182a10056) (w 0x13c400484810fed 0x10ac2f38cd083cb 0x2542b68be483f7 0x8340fdc29f03f6)))) (q (q (q (w 0x77c75680110b22 0x3a2c0c481e5033a 0xc401582c5194e 0x14d427880030542) (w 0xdd412c8dae8313 0xa720efc5911ab6 0x70c1d681e5885a 0xfcc2c68ab9042a)) (q (w 0x1ffc565819503be 0x1f5c0c485cf08b6 0x2154652853509e2 0xc40ab846d1096) (w 0x6260e680030542 0x70c36d8ac90ffd 0xa7406683570d5a 0x2ae410a81a30616))) (q (q (w 0xfdc1f983fb0b1a 0x103c65287d70056 0xc4236884b10aa 0x29fc1cc80030542) (w 0x10d41af84f10a6a 0x3360ab8189160e 0xc15080310135 0x30c76a81f28137)) (q (w 0x29fc066809b060a 0x212c65288550312 0x55c278853508da 0xc15080310fae) (w 0x127425880128137 0x26e234809a8187 0x103c4ff8e050d5d 0x55e18987bc819b))))))) (q (q (q (q (q (q (w 0x62651683610dc9 0xe41ab825b09a1 0x3421483cd05be 0x33442a41cd8136) (w 0xa84018802b039a 0x246426384f50006 0x175a066c4af0136 0xac16285d30aea)) (q (w 0x73604d80030542 0x2a7c50681a902ad 0x214442a84370676 0x112416f80d302af) (w 0xc401582870a2a 0x6a6001809b0542 0x28320efc3890b45 0x77c0ab41f38626))) (q (q (w 0x22542d8895301a6 0x257c01f81a918ca 0xc401582870a2a 0x246426380030542) (w 0x13d406684af0136 0x1ffc2608a9e82af 0x16d42148ead10aa 0xac14380090072)) (q (w 0x26c00182a10062 0x35c0be8d128353 0x30f4506866301d6 0x279c11c82870676) (w 0x257c0ab803f0622 0xc01585150352 0x12bc04d8919001a 0x1ed2066c0cd0346)))) (q (q (q (w 0x218c214816704b6 0x3340e686190e1e 0x33604d80030542 0x1c14067c0cf0bfd) (w 0x30c664848105be 0x14d457c85fd05e6 0x1c3c42d842909e2 0xac16281cd0c32)) (q (w 0x26c00680030542 0x337c07488b282af 0x21bc0bc816701a6 0xc442684290136) (w 0xac19d80030542 0x83400881fa8353 0x13c41ba8591152e 0x70c0f286ee839b))) (q (q (w 0x7342c68f27042a 0xa84018802b058a 0x14d4278800d0006 0xb7a018c4811596) (w 0x3324061895f019e 0x120401884290bfa 0x14d457c8ca505e6 0xb140ab81a909e2)) (q (w 0x3400182a10056 0x422018c0cd0136 0x2403d8cef09d6 0x11a401582c50016) (w 0x96c3e1400b8852 0xc461980dd0dd6 0x1114005842908d2 0x1ee263803108d2))))) (q (q (q (q (w 0x34c62484851515 0xa1c18d843f141a 0x1ee001807b0056 0x34c48e877d19a5) (w 0x11a4214800b1866 0x1774001831b0056 0xd5a04dc03106d6 0xb7c3e582f31992)) (q (w 0x1214234800b1532 0xb143ed831b035e 0xdac01582870542 0x14d427880030062) (w 0x1f2c4af400b8136 0x6bc2428d0b0902 0xa1c29a84f10636 0xbcc015846b0006))) (q (q (w 0x26c005846b15f2 0xac162807b06d6 0x2e01880030542 0x155c2ee833b1345) (w 0x2154001831b0056 0x2c03dc03110b2 0x184c06a8eec8137 0x177419d85790ec2)) (q (w 0xbcc01f8db303a2 0x14d44368af90dde 0x215404d884d09e2 0xc6c251846d0f96) (w 0xac14382a1058a 0xc018800b10b2 0x38d44918d548137 0x32942bc85dd0676)))) (q (q (q (w 0x2c42c809b1096 0xc601580030062 0x2c018807b1099 0x160c49b8e968017) (w 0x5ec41e40318682 0x22ac52988c313ee 0x3cc45782cf034a 0x1a24321407b850e)) (q (w 0x3cc19380028137 0x17ca001c00b0056 0x1ea005c31f1d46 0x272015c28714b6) (w 0x23745d5407b85e2 0x2132067c597019b 0x2a12084c7b70972 0x128c3e541578926))) (q (q (w 0x10c407e845e8353 0x5c619d8170835f 0x28242bd84ed1149 0x73641a882f105a) (w 0x9c42ad818115c5 0x20c40b82e083bf 0x40464d8e8714d6 0x1f1c527834914da)) (q (w 0x7960ac82930006 0x7ee3c4873910a5 0x1102103c0390dcd 0x12b416f420d8bfe) (w 0x8a635889e4844b 0x8ce06185ff05bd 0x1eaa125c9f90139 0x88c4194259897a)))))) (q (q (q (q (q (w 0xda41c284e48447 0x2c7c0418bed12da 0x23ac405428382b2 0xa761bb8c6c851f) (w 0x1d7435888db1195 0x27214fc33b0ed2 0xc6c00f42b38d92 0x38ac1b388028573)) (q (w 0x184424288bf05be 0x20143bd8789133e 0x2c9419b85dd0006 0x10a467b80d30636) (w 0xa1424b42cd88d2 0xccc16686a50556 0x1fec0828c9d164a 0xc6c1d38003133a))) (q (q (w 0x33dc069880f0f56 0x33da166c4690852 0x11a404e842901ca 0x7b440240e5859a) (w 0x7943d542cd8006 0x1e3c16687fb05da 0x1ffc00f809d1902 0x3cc08687fa83cb)) (q (w 0x1bd42f7410d81d2 0x1c7438886391156 0x43465f880703ca 0x201404e83b7003e) (w 0x203c07287ff0006 0x7961bb8454821b 0x2cb432f802919ad 0x36b462c80d7071a)))) (q (q (q (w 0xedc40383a50dca 0x100447342cd8636 0xddc0f282cd1126 0x26cc00188051212) (w 0x796001880506ee 0xb3e089843d022d 0x306c16780ed0599 0x1c0c45586390e22)) (q (w 0x201c1bb89b303ca 0x7960018805076e 0x16ac01088930401 0x18d415582af090e) (w 0x1aec4558957116a 0x31c2100c31b0d72 0xd542d58289047a 0xaac3fa84871aaa))) (q (q (w 0x255c31a88ab0d82 0xc6c32d86590cc2 0x203c0f2810c859b 0x39b2072c0e50ffe) (w 0x10a40b48cef04b2 0x1fec0b8809c821b 0x1eac0818105193e 0x394407810d01d2)) (q (w 0x79653e809c821b 0x196c16684890c69 0x2014403801f04b3 0x34c15c87ff0006) (w 0x87409387f4859b 0xdf4010847e824f 0x20cc49c88bf0c5a 0x12241008355024e))))) (q (q (q (q (w 0x256c19b833d090e 0x3b42ee801f01b2 0xb34089811901e2 0x201440387ff0572) (w 0x432093c0d30006 0x436407812708d2 0x202c507840f147d 0x80625f8e6c824f)) (q (w 0xdc409342cd88f2 0x3943d582cd08ba 0x31242428a9506be 0xa5c04e40e5821a) (w 0x49e64888fc821b 0xa5e2ef848713a5 0x272166c31b1515 0x23c39042cf94d2))) (q (q (w 0x12440a8815517a2 0xa245d583d285e3 0xc162ee8a29062e 0x2b9a184c035110d) (w 0x8408c430b8442 0x8651680d7055a 0xc960cc8409073d 0x272193c3290139)) (q (w 0xaec04e418b8316 0xafe15f809c8577 0x272194c89d0139 0xbb404e42bd857a) (w 0xb06160809c85db 0x272161c2c30139 0x36c04e40e181c2 0xade15b809c81b7)))) (q (q (q (w 0x2720c8c1910139 0xa4c04e42eb85d6 0x64e0c9809c8527 0x2720cbc1970139) (w 0xa8417b419b8336 0xbce15082f285ef 0x2720cec2a10339 0xcac04e432d865a)) (q (w 0xcd6520809c8657 0x27219cca770139 0x293c04e434187fa 0xd5650e809c869b) (w 0x2721abca6d0139 0x2cac04e43498692 0xda65c7809c86c3 0x272068c0d10139))) (q (q (w 0x2ebc04e43859712 0x1fe03f809c872b 0x2721d7cc5b0139 0x2c9c04e43f398be) (w 0xfee4ed809c87ef 0x2721fecd670139 0x1f1404e44318fce 0x10e66ce809c886f)) (q (w 0x27221dce8f0139 0x3a1404e443d927a 0x111666d809c887f 0x272226cd890139) (w 0x304c04e44519cd6 0x116e5a1809c88a7 0x27222fc7f10139 0xa841814417882e)))))))) (q (q (q (q (q (q (q (w 0x16002809c8607 0x27223cc2a10df1 0x248404e447f8eb2 0x124e5b1809c8903) (w 0x27224bc9850139 0x8c404e4499979a 0x37e06f809c8463 0x71a1adc35b0139)) (q (w 0x2df404e41c78542 0xb1c6eb839c813b 0x1a042de82768543 0x1d443b386dd0ed2) (w 0xe7224ec5bf0eca 0x1bba1cec1db1b46 0x1ecc07dc10101f6 0x12c619d8c7e8957))) (q (q (w 0x1e5c13c84131301 0x212c2368c290342 0xcec2bd84f50962 0x26720d0c2b110b2) (w 0x141428380d30622 0x39ca258c2b110b2 0x236c0758e3507ca 0xa7c0d986c30d4a)) (q (w 0xcfc55687690eba 0x214425888570b8a 0x213419d857b050e 0x6ce15888590942) (w 0x215a1f2c8db12a1 0x6ca258c33b0416 0x12c430c884b0342 0x6ce15888591096)))) (q (q (q (w 0x103c19d857b1a75 0x540078f828963 0x119c214820c801f 0x4f618a813c802b) (w 0x60618f81810e59 0x5164ab88b50289 0xb62260c57b0c81 0x17cc4dd8489090e)) (q (w 0x20e216cc5dd0bea 0x219c3e188591c52 0x13460028358898b 0xa4c175832d0495) (w 0x137e0ba8e4e89b3 0x12bc3e685b10729 0x2432272c32d003e 0x273c44c44eb8676))) (q (q (w 0x1b2c316837b0fba 0x11644d644f980ea 0x35c06a84f90112 0xb6222cc075165a) (w 0x1ae435d88db116a 0x13e61e1856685b3 0x142618d85f518ee 0x14243bc890104bd)) (q (w 0x98c148868d0e82 0x177422c817505b2 0x2fcc49c41758636 0xc6c65b885885b3) (w 0x3346de44598622 0x6ac19d81fe819b 0x14262168c3283ff 0x148612282491559))))) (q (q (q (q (w 0x13e2295c36d0871 0x7f44da8dcb02fa 0x1d7c45a87690d4a 0x14b6132857e89f3) (w 0x2b229ac4a11049 0x297a056c42d0856 0x1744a2442b81e6 0x14e626486c6885b)) (q (w 0x71c70b80051009 0x111c041822b0842 0xdb4071878f1886 0x128c0748c9b1a2e) (w 0x170c3b4863902b6 0x3ce22a6ce290ffe 0x22d44d083c316ce 0x236c2ee8b030ebe))) (q (q (w 0x37a22a7c5c30eba 0x3cc19d8e351c6e 0x1d7446d87690d62 0xc746ab851c8aa3) (w 0x113c2d384230a9e 0xcf419b83770c8e 0x1d744b888ab100e 0x20fc2ee85c30aa2)) (q (w 0x170c3ae88db1142 0x22d4111451d907e 0x1da4361834f0ebe 0x57427042238b86) (w 0x154606981128a9f 0xe5c3c783ff0a9d 0xdc4220835f1962 0x12e42a880e908c6)))) (q (q (q (w 0x5b440584670852 0x1b743b486390f56 0x5b422185c70ece 0x34720b6c4670852) (w 0x1e3a1cbc42908ce 0x1da431c8f6f0766 0x5b425b84670b8e 0x16a0b6c39701a6)) (q (w 0x284202dc5dd11b6 0x1fec31182390f7a 0x1b9c0028215007e 0x114c019822d023e) (w 0x4ec09a8573070a 0xc4418a82b90636 0x8e640287c7100e 0xbdc1bc88f10041))) (q (q (w 0x141d48a530666 0x1bd45f38b0b0a9a 0x306440187fb0786 0x3a9c5d587e3160a) (w 0x1c643d588050472 0x16f440385dd0a3a 0x1a9435886c3006a 0x236c455875f116a)) (q (w 0x128c3b386dd0eba 0x170c3b486391bf6 0x202c0b687ff107e 0x5b60cb82c08043) (w 0x121c10e829105b1 0x31dc75387470912 0x1b0c2ee831b133e 0x24043ae88db0ed2)))))) (q (q (q (q (q (w 0x132a10ec5c30ece 0x12f41004239890e 0xae62568c568403 0x86010828f1001) (w 0x40c07e8a63040d 0x10a422e8461097e 0x3f6010880d08d2 0x35ac3c782610169)) (q (w 0x2b944b8874b1a5a 0x202c00188050af6 0xf442ff83c71006 0x298c1c7844100aa) (w 0x12f425f82011002 0xdc423484290972 0x203400180fd0426 0x12bc1e640fd8042))) (q (q (w 0x8440687c701fa 0x1f1c49340fd8f56 0x8440680e51002 0x394400897b01fa) (w 0x396010880d01fa 0x32b207ec2ed0889 0x1ffc010880d0006 0x166a010c80b01ca)) (q (w 0xc6413882a90442 0x8060268d5681cb 0xcb410a81970671 0x29a0cbc2ed06c2) (w 0x38409d40a78826 0xc64342078106 0x84649f821084e3 0xa3e4f2804911b1)))) (q (q (q (w 0x3db2154c0d30581 0xc73342d98976 0xfb47b543398ed6 0xe5e0ae84e4871f) (w 0x1b0c4a487970f66 0x215c42a85bf0ed2 0x1f041cb87a28753 0x222c079833b1dbe)) (q (w 0x10dc30c83a9006a 0xddc07988a6872f 0x11b43e980d303ea 0x11521d4c0030c32) (w 0xddc69586af0e02 0xea42d9887b01e6 0x213c0d088548753 0x213442b80030c32))) (q (q (w 0x31ba0d0c3970752 0xcec5bc88f70bca 0x1d7c3928e79030a 0x21443528e8d0eba) (w 0x1da4358828718d6 0x39d43fe41858b8a 0xea64288b790c5a 0x31ac0c283630676)) (q (w 0x13b43b486b117ae 0x17143ae8971050e 0x6160d0883b072e 0x182c2aa8ed710a9) (w 0x1ef42908e350bb6 0x12a419d89ff051e 0x236c35883110626 0x3a343b287510eba))))) (q (q (q (q (w 0xa1c2e287690d4a 0xa3c1d4436390a2 0x27fc376833b0476 0x6141b187eb01ae) (w 0x1b0c14381d1058a 0x20ec2e287690d62 0x68401a83970342 0x18243f68bce830b)) (q (w 0x11121b1c4a11676 0x21521cbc0751b62 0x1da4340839704ea 0xbd4010883b0b82) (w 0xb140c281a10b7a 0x222039c18500e6 0xa0a044cbef0c5a 0x236c2cb418581c6))) (q (q (w 0xf8a141c75d0343 0x236c45582c70b0a 0x25c446d8880858f 0x9a410043978af6) (w 0x82134c51b0a32 0xcec09f43a9887e 0x3ac07786208767 0xe5c35c8930878f)) (q (w 0xc427885504ea 0x12c5b643e38676 0x35c0358b2c87db 0x9d42078494887f) (w 0x213c01084538af6 0x197a22ec8550006 0x2a8c08c85171e36 0x118e13a80751492)))) (q (q (q (w 0xc445738ecb16c9 0x9d4001884f0a0e 0x1174425802110aa 0x21342bd8f3a89cb) (w 0x9d4001884f09ca 0x148c069802110aa 0x2132272c45d1096 0x18144b385e711c2)) (q (w 0x13942aa8459196e 0x148c23684a101a6 0x212c30c802110aa 0xbb4554445988ba) (w 0x116622c845d1096 0x20a41f1c1ab07c5 0xc427802108b2 0x116403d844488b3))) (q (q (w 0x139649b861288bb 0x147600184b1109d 0x1c45fa452190aa 0x111c0a1835f0f2e) (w 0x3ec20784af01c6 0xd1474e8aeb01d2 0x148441482ef0376 0x21543eb87b313ce)) (q (w 0xbbc554414388b2 0x212c0d988290a43 0x213c42a84590286 0x2dba0a1c45d0006) (w 0x103c2bd8f0f168e 0xc4278855095e 0x148442541438286 0x50c0d9882908b2))))))) (q (q (q (q (q (q (w 0x2154001884f08ba 0x4f457d8bfc8287 0x8e434b83a50446 0x1da436185dd081a) (w 0x1d9c480875d11b6 0x64c01041b38b86 0x88e77b80208327 0x309a19cca4d0671)) (q (w 0x12f46be440d85f2 0xcf474b4459897e 0x16741de856a88bb 0x2cbc19e834b15ce) (w 0xef62bd8971072e 0x372c51482111b79 0x1d2c45a897111b6 0x166424484870e9a))) (q (q (w 0x17742ab84ed11c6 0x213a108c57b081e 0xe0c00945218006 0x153e22287c28a9b) (w 0xe122a8c0870165 0x2d24174438582e6 0xd7409283070502 0xa4c23f813701b6)) (q (w 0x34c1c24125865a 0x8413a8c8b1716 0x153c3b482eb0d02 0x245423587c10b7e) (w 0x57c3e1832d0952 0xbac55980b88503 0x1ec402c8055085a 0x48c23284db0a9e)))) (q (q (q (w 0x25e4218842f17b2 0x81c40c82930966 0x1f0c19684a902be 0xd74175893a8247) (w 0x3c043847f024a 0x81c40c82810246 0x12a4196829302be 0x11443d8400f8f86)) (q (w 0xa4c175893b09b2 0x301c1998c2a8247 0xbb43e0892517be 0x48c010806f0a9e) (w 0xa4c007878b04f2 0x206421d400f8f86 0x112c268802109b2 0x68c199839680df))) (q (q (w 0x136440c84810652 0xccc40c8328824b 0x9d418883530496 0x1ee4092802109de) (w 0x1da43ae86c300de 0xd22037c2930b8e 0x2dac06986390406 0xc3dc840f08c6)) (q (w 0x4940918020824b 0xef2037c06f0f82 0x1d7434081d7043e 0xd4c17c87650ea2) (w 0x9d42e387690d86 0x44c0cd82a88247 0x68c17480e91032 0x18e41a983330246))))) (q (q (q (q (w 0x171c18887690d86 0xd6426887b909de 0xbb401087c104ea 0x3c3da806f05d6) (w 0x3e3e182930896 0x1ecc01a80fd0f81 0x3e3df87c3001e 0x2ec2037c0351051)) (q (w 0x55a091cbf30472 0x12fc681412588da 0x3ee08280fa82af 0xc020cdc4b908b1) (w 0x129c02f41d781c6 0x80e0ae877080bf 0x10da103c15d05b1 0x11a40b34239882e))) (q (q (w 0x5ae0b5835a82cf 0x231a140c5450e75 0xc35542a98b0e 0xc062a388ee85b3) (w 0x2ba183c33b0e15 0x25c12840af82b2 0x51618d8144812f 0x3a9a0f8c48703e1)) (q (w 0x105406242518bba 0xb1e1be82c6818b 0x82022c4ed0089 0x62c010427f84fe) (w 0xca629d80208317 0x821adc5370041 0x9f401042ef85de 0x7ae0f5802084fb)))) (q (q (q (w 0x8203cc0790041 0x644010407780ee 0xbae17580208323 0x820ddc1bb0041) (w 0x70401041c38386 0x63e0c780208383 0x820cac1950041 0x1ec01041bf837e)) (q (w 0x860f7802080f7 0x67a0e7c1d1039d 0x7440ce419f83a2 0x1f60e8807c833b) (w 0x15020f7c1d105e9 0x74429e42f583a2 0xbde0e882f686bb 0x9620e8c1d105e5))) (q (q (w 0x86c02142598636 0xc7c26f89a08087 0xc7e0c9850e85e7 0x142c287822f0339) (w 0x8be0e0852e833b 0xdf64628ba1055d 0x17cc24285a512a9 0x5cc28885550bee)) (q (w 0x13fa1bec8b506fa 0x10cc6d889b50092 0xe1603a817d12b2 0x1d221cbc9950439) (w 0x9bc7ca43bd8636 0x105e57d8568882b 0x4c2217c01f0585 0x23c20d895f01c6)))))) (q (q (q (q (q (w 0x128c05880170176 0x2c62c288e4802f 0x4c60dd824f05cd 0x93e3c387370f51) (w 0x27c4218c4291f75 0x10a43714433874e 0x1e8c7608aaa8877 0x1166366889888a3)) (q (w 0x7740d68029048d 0x1bf433d8909154a 0x26e466c807506ee 0x1144699850283bb) (w 0x83c44542478f46 0x10ec42b845190f6 0x11ae236849f06ce 0x11fe0df8eb705cd))) (q (q (w 0x2d43d182790f9d 0x8bc54b805500b2 0xd6c44584f1074e 0x1f0406981c680b3) (w 0x2d6447831b0856 0x20dc02c8d5b0125 0x5942b8888f016a 0x35cc18f85550ada)) (q (w 0x215c1d3835b012a 0xeac24f843b09e2 0x1661b3846d08d6 0x20dc1be8c411549) (w 0x3a407989570cf6 0x2d9431486bb0d7a 0xbdc2d9888f0636 0x2d613a807509e2)))) (q (q (q (w 0x5cc0b2c311085d 0x7bc07989470c6e 0x9d405a8005106e 0x10ec42b805900ea) (w 0x11ac445849f06ce 0x13c05b405988da 0x1264223404f8176 0x35c3ad8304816b)) (q (w 0x16b2000c3170002 0x449c40b78846 0x62ee8a291952 0x1a94000855d18ed) (w 0x177434c88ab0ed2 0x236c23d875f116a 0x3042000c5c30eba 0x35c15785930052))) (q (q (w 0x3164516831b18ee 0x3c45f38a2914a6 0x11ec37a80010f2a 0x1f0c3dd85dd1216) (w 0x22d43b486a5006a 0x1d7446d88ab0ebe 0x16dc18740018b86 0x3a417382e50666)) (q (w 0x236c45581c105a6 0x3274677862a81e3 0x12431f422f8852 0x58408a828b1c06) (w 0x1a9431c817d1b0a 0x256403a875f0e4a 0x1582024c7690d02 0x218c2e087690d02))))) (q (q (q (q (w 0xa2c156416182fa 0x6541cc42ad81aa 0x29d2169c35b09e2 0xd9c112430586da) (w 0x1ef20cdc7b50336 0x19dc0ed4225848a 0x2b3465d895e83b7 0x38401d834c848b)) (q (w 0xdc447f8ae48077 0xc44718430f993a 0x19e433b82d711b6 0x2464071895e85af) (w 0x6dc415439982f2 0x15464e405d80ba 0xc21488a300ab 0x1460288054874f))) (q (q (w 0x33a41718255039d 0x76a02ac29b01fe 0x6ec10a41cf910a 0x47c792895e83b7) (w 0x9560a88155023a 0xa8a14dc19307f5 0xf0c14042a3862e 0x7041ad8ab68503)) (q (w 0xfee39484568757 0x10ae001820f10b9 0x245a217c0771841 0x1432223c33d0b0e) (w 0xcd222bc56f031e 0x1dc010446b8316 0x18b47ad4021837e 0x6fc0838480894f)))) (q (q (q (w 0xcac235448185d6 0x37fc1d2432b85d6 0x129e5bc84a688d7 0x11d215ac7f50569) (w 0x244009447588e6 0x24602780b9010e 0x106620d84190025 0x56c3c540918122)) (q (w 0x90c5f4441b82be 0x90e2e187690c72 0xfbc11b83cb0839 0x2ea11bc0850176) (w 0xf2e0ac808504fe 0x70c03b81031ca5 0xf3c69741c38712 0x38459f82c0879f))) (q (q (w 0x5b6193816c883b 0xf1c08786651621 0x42c71f43279776 0x4f472382490482) (w 0x102c088831d0cd6 0x1b0c13a83530e8e 0x24043b486810c72 0x171c3b287510ece)) (q (w 0x1ac7238a068217 0x1b0c18e8b648223 0xc5c5d942498ed2 0x9ac18e8746862f) (w 0x31ac15a811284d7 0x1e44af42b5850e 0x21c217407980ee 0x6160c2801312be))))))))) (q (q (q (q (q (q (q (q (w 0x24bc66983130569 0xf60ca803c856b 0x257c1af80dd17d9 0x11941b8838914a2) (w 0x25b20cac4291032 0xf8464543c781c6 0x27146a743e180ea 0x391c17c821f0482)) (q (w 0x2d945528b8b06a6 0x61a10fcc8b04ea 0x1b120c3ca2d017e 0x9062a585471c6a) (w 0x277400984bf0035 0xbe6006856d0ade 0x76a0f9c28903e5 0xb8c17382170532))) (q (q (w 0x4641c9853283b7 0x1e0c49c86390e66 0x259430b84010f12 0x2c9418c8ad31a76) (w 0x1a943fa41f383e6 0x8ec11442178d86 0x162430b89650f12 0x161469d42298676)) (q (w 0x305463942898802 0xe4e38e87390f12 0x240a205c0bd12bd 0x8a438684cd1bfe) (w 0xcec5c2848f0802 0xc6418985688453 0x24041a783531902 0x25cc3c487870d86)))) (q (q (q (w 0x3b042088bfe89a3 0x19cc36744d98f46 0x1b0c35b43818702 0x2e1424783930da6) (w 0xdc44dc8a468727 0x2e4c2cc8bdb0e9e 0x1f041c983b70786 0x21ec258857b106e)) (q (w 0xe4e20784291106 0xb4c3d183110fa9 0x3a45dc8edf187a 0x4c3fc838308ca) (w 0x1f045c989dd1a12 0xa1c19d8229076e 0x10a444185ed090a 0x8a644584c70c3e))) (q (q (w 0x1362232c54d17b5 0x1214219895f0386 0x10cc5c984648867 0x20dc3e089dd13de) (w 0x10a42f683930452 0xfe426142299116 0x70c03b819500c2 0x1fe407181070712)) (q (w 0x319c0e0835f17da 0x1adc48e86d1106e 0x21ec36188db1372 0x2dbc38e87110e2a) (w 0x11c42f184cd09b2 0x112c20782290746 0x222c44184c7090a 0x25cc2c38cf8832b))))) (q (q (q (q (w 0xb9a0f9c1f309a2 0xccc19d883505de 0x1184276837103e6 0x32e41b3810310de) (w 0x11a468684c7076e 0xc43c887f0852 0x1efc4ee83b483e7 0x10a401c81f306de)) (q (w 0x34c16f83cd08d2 0x32720f9c00d1892 0x13341b8871d031a 0x11a40c6c40f07b6) (w 0x34c0f9822986be 0xb7c2348c490732 0x394a0cac485032a 0x36203bc077037e))) (q (q (w 0x10c43b540d98676 0x1e8c0e1895e86df 0x3165c980c50862 0x14941c1836f12bd) (w 0x3dc40628bdb1a12 0x70408289ef0852 0x70e1ad850c818b 0x155c43884f1031e)) (q (w 0xccc74389a30aaa 0x21ea062c00d018a 0x20dc062836f96de 0x103c3e085dd01b2) (w 0x1214447888b0636 0x6343df40c5832a 0x34c16f835f08d2 0x26740e640d99892)))) (q (q (q (w 0x7ac177812d163a 0x28545ab82350426 0x40c30e85ff193a 0x14406c84bf097a) (w 0xf3400184c70ff2 0xd7c23484290072 0xc6c62480d305be 0x2232028c485001a)) (q (w 0xd7c0698051031a 0x121416f84691892 0xbbc19485d480a3 0x65402880c481b3) (w 0xccc0ed883280a3 0xa6417140c5801a 0x40e0068e87042a 0x257c4ac896d10e1))) (q (q (w 0x3545b6803f1612 0x2fbc32e811901a6 0x1d4225867b1522 0x63625f8c00825b) (w 0x26220cac9111115 0x13640ac82b901a6 0x1f045c981950622 0x1b7a0cac48500a2)) (q (w 0x2fb41af8ac90caa 0x222c3fc8275081e 0x1f042148d0900ea 0x144242887b032a) (w 0x1b0c31c8088832b 0x654229888a839b 0x34c7a5419580a2 0x144242840f1892)))))) (q (q (q (q (q (w 0x76e0ca800310f2 0x21ba109cc4b0329 0x1efc392818d0d52 0xd7c03a81190cb6) (w 0x12141e682df08c6 0x6540288213001a 0x7d442e405183b6 0x8cc1f88cba832b)) (q (w 0x2d5c1ae852703a2 0x76e2348003142a 0x7d642d818d0f69 0x31243fc81db0c32) (w 0x76e00683cd05be 0x1d413a82d71b61 0xdfc63288630af6 0x10a416f84690072))) (q (q (w 0x76c001819509ea 0x84e1bf885a83b7 0xca40c6812b0f69 0x206402e423388d2) (w 0x15ec0ef8833061e 0xdfc109885f10c6 0x312401c87f90466 0x10a41e682df08d2)) (q (w 0x76c0068003032a 0x12142f683a10da6 0x33c0fa403980a2 0xc6c001885d10c6) (w 0x33c3dc405d86d6 0x17fc18d81090f7e 0x17425b84b30972 0xc22583cd05be)))) (q (q (q (w 0x121401c800d06d6 0xcec1f2403980a2 0x257c01b823680bb 0x4dc217811d00f2) (w 0xcbc1028159108a 0xde006808504fe 0x46001801100a9 0xb9c22b81bb0205)) (q (w 0x96c3e040559efe 0x10a46f6891912be 0x14401c886508ce 0x33e71487c0810b) (w 0x17419d86b91eb5 0x21443d80cf106e 0x17b41d0888b0da6 0xe402888651106))) (q (q (w 0x257c1b38512810b 0x21c443687cb0876 0x1e8c13c87cf0aae 0x1214445861b0032) (w 0x14443284670852 0xe601c8085111e 0xfbc048808312bd 0x4a028c07902be)) (q (w 0x3b1402880bb010e 0xba2028c07902be 0x18cc79340858382 0x2ee13e8e7e8123) (w 0x93a067c57b09c9 0xd92084c8850402 0x8f408440298052 0x1c4448085e50ab6))))) (q (q (q (q (w 0x2dbc78784951a76 0x26ea084c57b099a 0x5209bc40111ea 0x2dca00ac4b3096e) (w 0x57e2148467078e 0x65633e86db0739 0x4a0edc99719a5 0x29ba0efc4ad0936)) (q (w 0x7d63d18ec10822 0x1b43168e611eb5 0x85c08c85f101d6 0x18e4361840f136e) (w 0x129a075ca0f0e3a 0x3be19d8d1101de 0x1c7436186b101ae 0x219444580eb141e))) (q (q (w 0x2532075c0391106 0x12fc0c2827d13ce 0x12bc4ee80370036 0x223a00dc00d02b2) (w 0x2f43e0801b1996 0x220c35b861f0c5a 0x1c4c45a871d0d86 0xe4432888b141e)) (q (w 0x26dc08c804100da 0x283c38e863903ea 0xe4432888b081e 0x45c02589fa817b) (w 0x35c06a8a7900ce 0x1b0c31c8837017a 0x21944458a0f0e3a 0x2f607580391106)))) (q (q (q (w 0x32f411d840708d5 0x25cc1a78931099e 0x236c360871d13fe 0x19643308639115e) (w 0x266444740eb8676 0x219401c889a830b 0x2f4c36041f5817a 0x220c0758a8d0112)) (q (w 0x4b438a84ca8113 0x12bc044883713de 0x1f0401c81850072 0x2f443281f501aa) (w 0x2f600682148113 0x1c6a075c00d0391 0x341d6412d801a 0x72600683ae830b))) (q (q (w 0x1ad20fac00d1d0d 0x345864213801a 0x85e0068844842b 0x2cda119c00d1361) (w 0x341e64237801a 0x65e0068196847b 0x912127c00d04a9 0x17740ed400d801a)) (q (w 0x5468087f883b7 0x12a4214846702c6 0x374c3e042458112 0x2246f68b4d046a) (w 0x76c41b4235848a 0x54221815f01a6 0x119c214831b0072 0x620afc0890946))))))) (q (q (q (q (q (q (w 0x1b0c28187a30c36 0x21c42ab85f90ef6 0xc6c23384a302be 0xe44458235111e) (w 0x30c10640198112 0x2262148cef1486 0x620afc5790329 0x69c4e5419588d2)) (q (w 0x21a20d3c52d04ca 0xc43c887d044e 0x836108882c83b7 0x12bc06982290881) (w 0xc43c842912a6 0x8a619485d2844f 0x131c113861d03b6 0x30c6578a5083b7))) (q (q (w 0x26e464e8cef06e2 0x283c4db871501d2 0x33a061c429081e 0x15142a586c50676) (w 0x30e01c80c2844f 0x30c0bcc0d302f1 0x7ca061c019032a 0x30c00c8399095e)) (q (w 0x83441c40c3832a 0x89c2588b5705de 0x131c30e844b081e 0xbbc545883483e7) (w 0x7cc4468b570636 0x76c061861d0452 0x131c0ca80190072 0x38e07183048187)))) (q (q (q (w 0x226a0abc1570309 0x5d443c418582f2 0x223427a887f0006 0xc1ae852882eb) (w 0x61421384c702ea 0x65400c80390186 0xc3c199822e8187 0x41c0b341758006)) (q (w 0x2243da410782ea 0x7ec3588d1101d2 0xcec2bd81b706e2 0xbbc095882b10ba) (w 0x10a400182230652 0x3a44bb8ae48113 0xcec0db830f06e2 0x41a0b3c57b0852))) (q (q (w 0x21740b3882b05de 0xc044837f10b6 0x4ac194837e8113 0x41c0448862820f) (w 0x22600c81950186 0x238a083c4a30479 0x15ec2ab8bb703d2 0x20bc71487b882cf)) (q (w 0x6843b7417590ba 0xc6c0ba8185933e 0x6861b58003059a 0x6de41a8e290f7d) (w 0xdac0d08863059a 0x22406180190072 0x68617782228113 0xc120edc1050f69))))) (q (q (q (q (w 0x34140d787050ff2 0x4a0cdc19b0f6a 0x41c25b8015093e 0x30c0ca819b04e2) (w 0x5e454741078032 0x216c0be816710ce 0x1d4001885d10c6 0x1ee418d818482cf)) (q (w 0xdac0e88e290f7e 0xd742ec81670256 0x30c0ca8039020e 0x6600c80030112) (w 0x164412e84d7152d 0xe3c049837513be 0x22624185fe8073 0x13a42718d731d8d))) (q (q (w 0x37408e83208127 0x139a028c0510ed6 0x30e1bb857b12e2 0x37643d820f10ad) (w 0x6442b888f0b66 0x476107887a820f 0x1ada06ec01901b9 0x1a5c383840f120a)) (q (w 0x2ac05480168257 0xccc762807902a6 0x140c4508ac90f46 0x3dd436188db1372) (w 0x1dd4763815b13de 0x31dc432877b0ede 0xf0c1df84890776 0x17744458485076e)))) (q (q (q (w 0x82441b831b0f82 0x1daa054c01910ae 0x211c049838700b2 0x13c4169835b156e) (w 0x7ac29840938382 0xdc42bc820700a2 0x140c227890b0f46 0x1b0c45588db01e2)) (q (w 0x21c45d5877b0ede 0x186c44581c10126 0x20dc4f7815b0bda 0xc0a028c7c10412) (w 0xdb4288822b0066 0x24e3fc895f08f2 0xb9c19980c714b9 0x13c404981cb0202))) (q (q (w 0x14417b876d10e2 0x11cc432815b13de 0x2a40958471090e 0x12144418209106e) (w 0x6442b831b0f82 0x41c2f6861b01ba 0x289c1e940519116 0x115422780470b56)) (q (w 0x215c1b9840307ce 0x26e438c872f0032 0x1e0c3c288b50dfa 0x1604578890b0f02) (w 0x41c18d85dd00a2 0x16cc22840479116 0x14600c8857111e 0x1a6444186970291)))))) (q (q (q (q (q (w 0x267c3bd86c30ede 0x6442b831b1116 0x4a404080168127 0xd6c58a887104c2) (w 0x106429285af0072 0x186c4f78de500f2 0x1ac469588370bda 0x2404507886502ba)) (q (w 0x1b0c28187a30ef2 0xc6c3e0899f0ef6 0x10242ae801910ae 0x157420488091116) (w 0x1ddc3a8888b0126 0x21c200bc31b133e 0x7e402c80d71c7a 0xcdc2748ca90d2e))) (q (q (w 0x22847628ec3076e 0x5c25a84bb1d8e 0x1a942f6861b1106 0x1dbc34c88db1156) (w 0x2404507886502ba 0x1b0c28187a30ef2 0x1f04445899f0ef6 0x5e00c88570636)) (q (w 0xb643b685b70109 0x3b0c274805910e2 0xdc40a8814d1d8e 0x15e408d80e90666) (w 0x1e5476288a1089e 0x11c42118bbd08ee 0x283c432815d002e 0x1f042f6861b0bba)))) (q (q (q (w 0x24043b788db1156 0x1b0c28187a30ef2 0x1ac469588371116 0x215c18d899f0ef6) (w 0x3946ab40178032 0x32c59185a905ee 0x15ec3d380c31c4e 0x222c441801710f6)) (q (w 0x1ddc3a889710d4a 0x1b0c3b788db04a2 0x1dec3588d2b106e 0x14418d8047133e) (w 0x31d200bc01910ae 0x15c41ec403980b2 0x36dc56d40478116 0x146046866d074a))) (q (q (w 0x251a02cc4f10385 0x9641c6408181d2 0x1446d68db700da 0x4dc0468489074a) (w 0x26cc18d85dd12b6 0xe946db889a80a3 0x1c0a042c4070d2a 0x3b40428de3039a)) (q (w 0xddc04688a9137e 0x5c2042c0750296 0xd14672408b81e6 0x267c5f585f28127) (w 0x3e4414040a98bba 0x18d40a286c10fea 0x46432d866112ae 0x2a4c51a40ab8636))))) (q (q (q (q (w 0x181c47940c3861a 0x3762578216818f 0xc42c88971119 0x3c60bd843e81cb) (w 0x15ec6b783c915cd 0x35bc054410784ea 0x7743ba878315c2 0x46e0a188588153)) (q (w 0x1adc37a8aa10c59 0x1c4436186391156 0x103c04684cd0e3a 0x2174094c00310ea) (w 0x5c08d820f0006 0x8c312412b8032 0x22443378dc3084a 0x1c54455829d1372))) (q (q (w 0x26fc26680410e22 0x132a011c40f06ee 0x7b443c40419042 0xf44af41438006) (w 0x31443789ef0202 0x19bc30a8d610f7e 0x18b42f187350f0e 0x2c7437f87010ce6)) (q (w 0x35c06a869500c6 0x22a446a8455011a 0x20d443f88a7005a 0xbbc00188790cda) (w 0x84a016c143106a 0xd140c78a7f0b5e 0xbbc194805503ea 0x7d409883ea807b)))) (q (q (q (w 0x1e40ac80370206 0x21bc2768295163a 0x3a43df89ef007a 0x21e41778b0f005a) (w 0x12bc0a188350006 0x6408d8863111a 0x212016c0170256 0x46c001887910fe)) (q (w 0x4ac4318019002e 0x4bc252402d805a 0x11b430c822906c6 0x149c47040378a46) (w 0x11b430c84a90a0e 0x148c0018d3706ba 0x5c0168069006e 0x8e0118bb4805b))) (q (q (w 0x187441480d91099 0xb42f682b10422 0x5c001884f10a2 0x4044af40378032) (w 0xdc0948016807b 0x2ed4079802280ab 0x5a011c03700aa 0x64011884b0856)) (q (w 0xb458780508047 0x5c001887910fe 0x8c431801910aa 0x8c16a802c8047) (w 0x9d43b680a8806f 0xc42e885f0636 0x8c01b80191096 0x26f201bc017005a)))))))) (q (q (q (q (q (q (w 0x3ba2028c489080e 0x49c0a588a90912 0x1d418d829701e2 0x21e443f802d161e) (w 0x6442a80170006 0x8e011803710c6 0x213a01bc4891111 0x5c00180190562)) (q (w 0x1560168209005a 0x24a419e83370401 0x21340c086d9019a 0x214442788290342) (w 0xc6c00b80030032 0xf441e581c680c7 0x13dc22484190026 0x4e4101807901a6))) (q (q (w 0x236c28182510f3a 0x1dbc36186390d4a 0x21a45d587b90ef6 0xc43a882f0342) (w 0x11b40d484a30bda 0x154031820f0636 0xb400b802308da 0x21605082e880c7)) (q (w 0x73c00985ff0346 0x17fc04240a9896a 0x1384090809f083e 0x2a40a8815505e2) (w 0xccc0ad80fb0f92 0x9d418d8b310f66 0x1db4426886d00ea 0x6442788290946)))) (q (q (q (w 0x5c001802308da 0x216031802d00aa 0x2cc0fa85cd00a5 0x13a40438047033a) (w 0x106400985ff0b6a 0x80c047814f0672 0x56c08081d50f3a 0x21a4436895f0f72)) (q (w 0x11b40d484a3105e 0x15400b80030046 0x18c016876d0636 0x2aa029c085041e) (w 0xcf419b80c50c1e 0x22a45c180e901da 0x177418d8071011a 0x2b47b4812480ab))) (q (q (w 0x11b4270805f0832 0x40403b405f8946 0x17c25a81d712be 0x1543d082030716) (w 0xbbc0d087bf02b6 0x6a4251808b106a 0x21e4587887f08da 0x14c00c88550006)) (q (w 0x15601680170046 0x9cc18681dd0d79 0x2cc0fa81e280bf 0x21c0508047009e) (w 0x53c00984190bfe 0x17c3d08203011e 0x128c3df815b0202 0x21e44fa88350636))))) (q (q (q (q (w 0x21b44af404790de 0x11e251886f008e 0x24246f180b10311 0x1cc40d68cd909fa) (w 0xb7458d86d70df6 0x11b40d48075008e 0xc6c001887910fe 0x8c0168b0f00aa)) (q (w 0x215400b800310f2 0x2f1200bc01900a6 0x662a385490f1a 0x5a011c50912bd) (w 0xa3c3de402d9336 0x27fc1208931177e 0x1ac436183310676 0x170c3ae88db0ed2))) (q (q (w 0xb418c8313002e 0x18b473a899a805b 0x31ac06b80d50c7a 0x1b0c14381e7056a) (w 0x1da435286390d62 0x5c2e187650ea2 0x31bc110853e808f 0x275c155802501aa)) (q (w 0x86c76c4025850e 0x219c2ed8d82809f 0xc441588e350c3e 0x15ec0d88c8f004a) (w 0x16f4023886310be 0x1da435286b1050e 0x1d443ae88db12e2 0x5c01685c30eca)))) (q (q (q (w 0x14e4758016808f 0x27bc00d8c810f41 0x22343df803510aa 0x79c0298835043a) (w 0x1d9c480875f116a 0x5c2e187650ea2 0x5c02385bd0c3e 0x1e644f7801a80ab)) (q (w 0x18e44158f6f0037 0x2c6202fc7b50ed2 0x35431684af00ce 0x1b7402f80d301ae) (w 0x5c41285bf0ece 0x17c209801a80bf 0x209441588630f6a 0x1654391401b802e))) (q (q (w 0x17e18d83e91832 0x217c35b801b10ce 0x1da436185bd0c3e 0x11c00b88630b7e) (w 0x12c1c0401b80aa 0xd7c2468c1b008f 0x197406984af17da 0x24043b486391916)) (q (w 0xd442a85c50ece 0xa9c1be404b802e 0x2c244af81d906da 0x112c2148b6d007e) (w 0x1d435286810ebe 0x17143b4863917de 0x15600b8c8b01aa 0x9d4025821d1119)))))) (q (q (q (w 0x1d7c45a876907c2 0x17143b2875103ce 0x2db2025c0170036 0x2fb41af848d06f6) (w 0x322c32e80d301aa 0x17143b4863917de 0x21542578017067e 0x1d943a881e7006a)) (q (w 0xe5a031c0170b8a 0x17143b2875103ce 0x14c031888d002e 0x11a025c01b0096) (w 0xd7c2468ac907ba 0x2f7c06984af17da 0x17143b386dd1916 0x5c412803500ea))) (q (q (w 0x11e02588670036 0x187c17b8e450c09 0x206400b85bd05f2 0x236c3da84af078e) (w 0x12743cc85c50eba 0x58442d88251056 0x11c00b885f067e 0x6c025886310ce)) (q (w 0x1ed44f78054808f 0x3541c2885b09e2 0x18e45f7885f1916 0x1d45ef88b50d02) (w 0x1d7c39287690d4a 0x20ac42e80170b8a 0xa7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,711635269162033205),(1,2040039),(2,127008962437172),(3,234198726703366148),(5,114859316620756203868667949),(6,65289927187904619238015108),(7,100615918157876),(8,9187446923794593243177),(9,14631420108),(10,1031448024693047511),(11,983093),(12,7181492311),(13,15032819752),(15,1220660),(16,55617340003327623834951720),(17,1026939472229482628),(18,500947157939720048122089950495753736986670),(20,1459221259950268453),(21,8377397775155182643885397886017577),(22,56078784438312),(24,4501514520122020519983),(26,16979533911),(27,309517049934652084347755413548),(28,1031448023484498040),(29,1121514516997251124),(30,824246153117843588),(32,12987066332525944848462),(33,36573917032342874652811286),(34,1612442605139566599),(35,15033401397),(36,933438829881882041356288073748),(37,15033180213),(39,1657386792661786669),(40,563003284903215112),(41,554662121974800087842510250025),(43,13023964328121550209060),(44,1062976521021718568),(45,4605550354733433283909078133956638130705907756),(46,227056735281207),(47,68727597834293),(50,5838921769),(52,138555177050236),(55,1139528365683712054),(57,1139536065151549495),(59,59848580295409935699730472),(60,80274080735272),(61,136901613223976),(62,9664798761),(63,125358822285364),(64,680069934763769864),(68,75566313348125461099094175),(72,574474002144125892280053973142),(73,68009715129624356646543510),(74,8707908163813708087502),(75,557135586046667267725002342535),(77,32040223973969267557703684),(78,120960776290356),(82,100066162040855),(83,990879887072829457),(86,14161658060),(87,8117414156583054655601),(90,8117450199125244149812),(91,15385134050510482628658),(93,52896408282395678191190056),(94,12483674284),(96,15385134050509878108179),(97,32988100476945),(99,2474731301045491199800536233001004),(100,1842126185061326889),(101,1860047126156468231),(103,4501514520123564228670),(104,118208171499572),(109,10000425012),(110,1139506373907873937),(111,1134989028707237940),(112,10000310324),(113,125908578656389),(114,1135044009657335905),(115,1589839395522650204),(117,12685000756),(119,96725503059461069599055876),(122,1396163717401862163),(123,12618969110134265290759),(125,824246153117728854),(126,139104932519988),(129,6789226073525979439254),(131,7748791629944721977970080956645417),(132,279806489213199925878546939944),(133,309521583996830006808328699945),(134,12013690932),(136,89470841220007243649720325),(141,136903559970902),(142,1117019159479066711),(145,7748752016166028355607417730744364),(150,8006774240481301897350),(153,508960089576169534),(155,67077122302031),(156,6247675436386975157466415852011540),(158,1842040974185308206),(159,25301065790),(160,67405289081771194986889352),(162,1878069771338424340),(163,1540278906820108357),(165,53332153065480),(167,8302021208908934291598),(171,7969961827572535935108),(175,1052318857197084243358136999944),(177,139103322169492),(178,101166076108852),(180,136904097587350),(181,8117540260671357239348),(182,1031422182813761588),(183,2535563674273743309077527222624264),(186,1035946118641090614),(187,562974695184465925),(193,13134568224772871004165),(195,65969186995971582951074521176621498372),(197,95118829191208),(198,1031446924644360351),(200,90718635196456),(201,125905154768936),(203,76473745600600584188248116),(204,1711436586065436741),(207,1026915284114505769),(211,4169428075403597389832),(217,4612231012262926204945),(218,10846928735012546469894),(219,123709487448118),(220,563017030408970281),(221,100617059360808),(222,4169401053806370037768),(223,100616522227752),(224,127005875298344),(228,101167016558644),(233,563012082741321769),(234,8117540232078148575249),(237,1008924526313136224),(239,1810638),(240,34156250018180890112696342),(242,1121500773102043188),(246,6912925751),(247,136351858475049),(248,68726725288027),(250,105015642783903),(251,8523364151436311257238),(255,549499634591391785),(256,262464748901864310168371920935),(257,8302025743848468373649),(259,9445746396615620681873),(260,8389320759),(261,66528037625918),(263,7584145495),(266,76472675441738631404052628),(267,9335043388883237765265),(268,13578406981846893895725),(271,6491103970245966965700301653426182),(273,1121522215793655848),(274,274854729018971232707811794950),(280,70126147123818736689381428),(281,968382234062151812),(283,12819341489),(284,139104932888628),(288,25636462678),(289,1787995576210989076),(291,9150233644884560494652),(292,1697925786579083305),(293,846777896961876020),(295,67102393526067036335292548),(296,1720550987905073199),(297,4612194981816908087344),(303,106390084289540685469958188),(305,21475221545),(308,487303127007551872439725129523111605403688),(309,68727597277225),(310,61146779980861834829728285065610313732),(311,175930249420817),(315,911223011752837792163388792849),(318,97318524297256),(321,207266331369575),(324,56631359037502),(328,21475860539),(329,12282388532),(330,31133455853812146300698664),(333,8449437548705657290792),(334,15238334719805224304680),(335,207265324261398),(336,1720555385951739912),(337,1387177408666705940),(340,549495786166476847),(342,169328347742227),(345,15101255732),(347,103916265185332),(348,923341288442593425),(349,846777896962129972),(350,846777896961998900),(351,828760198978109492),(352,846774597487591476),(353,846777896022474804),(355,1860055372493676623),(357,7969961829217642086441),(359,1121499673590276148),(361,127008962027560),(365,1044962115263848503),(367,136903963369668),(373,101717106917416),(374,136901614297140),(377,114858873898860501151326216),(378,136355080077353),(381,1396149423549374486),(382,8121040951),(383,262462330902642123870004674578),(384,33854018585810625662386222),(387,47832782790678),(388,68177841971287),(389,13577312601636193280037),(395,1711436584052023349),(399,8560320698773867495464),(401,14020966716627682312237),(402,114860054490519156277485576),(403,732890728431811546300861833237),(404,136904835899432),(405,1139511322648936488),(406,16980090932),(410,846777897297674292),(415,4464589504026753015849),(416,6789226065278165745716),(419,8388993065),(420,828762946817654836),(422,1121496923536261172),(424,68726724976688),(426,1153058409375260724),(427,828760199582089268),(428,1026874047126208553),(429,128108608659496),(430,128108541542441),(432,828762948495392820),(433,9445872501804441993404),(436,139102718148660),(437,138555176222816),(439,74961886867886048046489680),(450,4237626200992595553742750400532104340266172420),(453,126458200178887),(458,8412706204990915739700),(466,1837526928123871308),(467,9187451444435040256137),(468,1031427681042202664),(469,1040457421293019176),(472,1612350795918647383),(473,25301065783),(478,563016480049242132),(482,66526292402229),(487,138554371514557),(491,153937466695687),(496,1950125162662068265),(497,9187442375658234634281),(502,3173159765939943784452),(505,8412548518521824772136),(506,68727597539398),(507,1031425481684066356),(509,1607853794032132156),(510,136901479923764),(517,8993669139),(518,210014103380027),(522,14906410432164667031569),(523,7748182559818357654923888069771280),(524,123709689569425),(525,15100813328),(526,8117414167029421744180),(534,896320791733747847),(539,17181941812),(540,990907379896852532),(542,103366442246196),(546,16980049972),(547,210015110357039),(550,9335097462319832473652),(552,136354877866071),(556,15054020399805050716164),(557,10331005444224769753096),(558,210014909112367),(559,1153058408301518900),(561,508963389251592212),(570,1860040528415645746),(572,9298226487218318508085),(573,25636610095),(574,139103053660256),(575,614075690251206363318582181928),(576,968374534258720808),(584,8301967182756440096913),(585,1130504672546816052),(587,139102650925108),(588,950360687451996212),(597,963870935705747542),(608,544997684231462934),(610,1134975282261442614),(612,14021110831815758454861),(617,8523251546600273862791),(618,100063679094838),(620,9150575970685123756129),(629,508963389520142377),(633,110016271317446433922424869),(636,933516806482952131245741875241),(640,13134644792563807584292),(642,1139547610292166804),(643,1139547610292166844),(654,9187442381156531224631),(656,136903559790678),(657,139104932864148),(661,1031445275040849972),(666,1139532216121892960),(668,7748821409414879352555054981300285),(673,1860114204955697207),(680,62871706505694299286470791),(684,8389599287),(691,13429734148748914294828),(697,990895282853240979),(702,13208377720165559361615),(709,14094960856855441358926),(711,16040902862),(715,210015110439015),(726,1878068121400131634),(752,15237402456538739040278),(769,96718235010760385149198357),(771,33854018585804027250196524),(787,123709958054038),(790,222652312633348),(791,986391683225870484),(796,3547417),(797,77380587633858424919949360),(799,6003845798770920023015486570676228),(805,3252501),(806,25636069431),(809,3252503),(811,3318039),(814,18790817814),(816,3514649),(819,3252517),(824,3252519),(826,3350823),(832,3547433),(833,14646976032994075500562),(837,27649777761),(838,1842030525603495980),(839,123709958054086),(840,139103322169365),(841,3350833),(843,1824016129241759820),(844,227056735150159),(850,3547445),(856,3547447),(857,37480611392548597437677612),(859,1819630178902294581),(865,3547457),(866,7181353014),(869,3318085),(873,3318109),(876,563012082741321798),(877,3481929),(878,3514697),(880,224307217989731),(887,963850593599782998),(889,277330608876325199904686833680),(890,22951944211),(891,89462429297534701574176774),(899,3911142140323983638604),(900,1396182408629723183),(908,1711436586065731629),(914,3416421),(917,2924897),(919,14020088513050473963580),(921,3449191),(931,8120664112),(936,3481969),(939,15385147569556507369540),(941,6247244619348885847475057709973510),(945,1139534415280095380),(953,68726859554903),(970,188022595969046),(979,1612350795918622807),(982,1013428677172691077),(990,262474118076930293647676858374),(998,9335178526560819085460),(1000,54500498012690629842802972243997556740),(1010,25300492310),(1013,544968543817842708),(1017,1612464595372122159),(1020,1220742),(1022,8120680508),(1028,1657386792527724585),(1032,68726725001276),(1033,1657393389933207569),(1034,68177842012247),(1036,118209782145156),(1037,14020912673427523215380),(1038,1008906931979452512),(1039,9445746397716005183648),(1041,1139537163924217958),(1043,7220787912409933663545093641322532),(1049,222108462866476),(1053,1139536064412590180),(1056,66528037290001),(1057,13209409044479287631951),(1059,1116972980930379896),(1072,178676478173188),(1083,1612345296145604655),(1100,12102523333613012975620),(1103,1040450275608289415),(1104,25636610110),(1108,47833453608968),(1109,3383639),(1112,279253416017051656),(1114,3416445),(1118,563017030409396301),(1124,8120885303),(1126,27716411414),(1127,188570405363734),(1133,3383679),(1141,8121098337),(1148,21542944830),(1149,57430765657770606170251351),(1152,3514721),(1155,544982837938790420),(1156,188023401275411),(1157,25636610158),(1166,25636585527),(1167,25636610103),(1170,8120680496),(1175,1261074419808641029),(1176,21475287088),(1180,32039854985043497118449708),(1185,1002834798520928818214163882005),(1188,175929444196369),(1191,34156176249234388490338350),(1192,210014305050686),(1199,9798992004),(1207,1612350795918532659),(1208,3383655),(1209,25636331582),(1214,1819512527466643500),(1215,563012083210911792),(1222,563012082741002288),(1232,208915598770236),(1233,563017030878871612),(1239,210014304854078),(1241,563003285842878534),(1262,139102919516319),(1264,193522435891277),(1265,1612349146651205719),(1269,67076719607870),(1271,12282224787),(1274,56630687752233),(1280,19931783206),(1284,1026920778988101686),(1285,549501284194312233),(1299,180325276237865),(1302,218254266122244),(1313,986407080079646870),(1314,62129319632937),(1317,508967237542461481),(1321,1783483730447679532),(1330,6493970066010637697160),(1344,123315045764145496264917068),(1352,3449113),(1355,117661570228358),(1358,1261128856037261320),(1363,15237506057473788264470),(1364,139104932864184),(1373,117658348609669),(1376,1013430327178879174),(1378,9150553435095270719608),(1385,4095641104608263618604),(1386,66527366406199),(1387,4612194980714644955184),(1390,62129319977047),(1391,68723637977136),(1395,1657386792527913008),(1399,96718235010741691102601220),(1406,508966136084504593),(1407,71937838568131166416920721),(1408,8523224525002509770911),(1410,68727597662268),(1413,8389599294),(1415,117655261208647),(1425,1612349146651090982),(1431,1612349146651205670),(1433,6789226044384961421399),(1436,828762948696850495),(1440,13208332683068834127879),(1451,140754200223928),(1453,162730472669201),(1458,175929444237353),(1462,3173083187703512612868),(1467,13909308957866978517030),(1468,170428463505427),(1473,8187789372),(1475,5838921776),(1477,162730942472228),(1478,162738794266665),(1485,202317723689040),(1489,68727597793372),(1490,194067963502614),(1492,208924121587772),(1493,1711436585461653564),(1499,1711436585461653596),(1502,25636487259),(1504,180326417072145),(1505,195720251220004),(1507,1373656166504710220),(1508,1396146124343336982),(1509,688378080897308045903734677522),(1517,8191322758108935544991),(1518,8120336392),(1519,8120352776),(1520,1603340847884836932),(1523,3129403),(1524,8120352788),(1526,120960709066900),(1527,153935184994309),(1529,1720568579890094159),(1533,1333121018260430853),(1538,10000211990),(1540,470472529852408370454791004168),(1544,66525822746632),(1548,68727597793340),(1549,23623114831),(1553,1387137825576951828),(1563,563012082740944937),(1564,21543182344),(1570,1711436585126076507),(1574,23623114829),(1577,13909353997715435724841),(1580,26642366473),(1585,1603350193599430733),(1586,130307430326404),(1588,1153060607860932660),(1596,207261163397156),(1601,828762947890700311),(1602,62128917020720),(1605,8120508436),(1609,4169459609949858037808),(1614,118761685827734),(1620,103367068692166221316587524),(1621,1860180166660776015),(1633,68727597809726),(1638,1333121018059104261),(1639,1261055727171174407),(1642,170427993702422),(1644,1477237308465381417),(1648,67706413686994432560988223),(1650,68009715161149554038136982),(1655,972895731106570390),(1668,8523395679382683246727),(1672,170427993726998),(1673,30829305680793252013326340),(1682,175925887426608),(1685,170430141227061),(1686,202317723713553),(1690,1657386792661942313),(1703,262474118076966323544475885574),(1704,1134986279256858705),(1707,262460819745340580137078677510),(1719,210014305050715),(1723,15385147558008279416877),(1734,138003474841748),(1738,210014909112399),(1739,207266130042959),(1744,1616860993286889573),(1746,7382687799),(1750,224855966539780),(1754,115457027923135758315503660),(1755,224853684822022),(1758,1720443784716410942),(1759,4612194981816908103728),(1760,123625283092460846325055492),(1769,123709488234655),(1773,123709487833238),(1777,188023401308247),(1780,1697904892972613687),(1782,139103322169477),(1784,25300549680),(1792,227056064061502),(1797,34088082022438),(1800,37782842978067640652111918),(1802,1860043276791988246),(1811,25636487227),(1813,1711436586065633325),(1818,210014909087799),(1821,208915598762037),(1824,202317723689001),(1827,1333091880732368901),(1830,1387137825308483604),(1854,68727597416507),(1860,1261055728110870548),(1865,8264965591174996852832),(1874,1000371018179327175831755505717),(1877,9150409306713055330424),(1891,9150598493085333971064),(1903,62126567899153),(1913,9297983259302731743356),(1914,9298226487220197654676),(1916,8523220018653901873302),(1923,175929444237357),(1929,117661570228367),(1939,1044962122310992038),(1960,6004321182253595136336352428212229),(1971,122105418752059091603234853),(1975,18790645777),(1999,990895282853126277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b841d282a5016d 0x1a641eb80c90c7e 0xe141d980531096 0x2fbc6458bdf01aa) (w 0x1a9434086390eba 0x177419287250ed2 0x1b7403a875f116a 0x5c42f85c50ece)) (q (w 0x218c023859710c6 0x17143ae88db0096 0x21f200dc0170036 0x8cc41c40479046) (w 0x34c22481630f5a 0x3a40098be9093e 0x2b043478c9d096e 0x3ba025c467002e))) (q (q (w 0x102a029c017125e 0x1b40ba8b6d0712 0x34c08c811300ce 0x18e426381631bda) (w 0x131400b85bf0ed2 0x1b0c26380530096 0x16fc3b486390d62 0x227c3fc404b802e)) (q (w 0x12e025801a80ab 0x4a02ac05502c5 0xe1c031c4190aa2 0x2bc0478077029e) (w 0x44c48380e90622 0x5c2df87690c72 0x20c377407182b6 0x85c31680bb007e)))) (q (q (q (w 0x1c406980d701aa 0x14c41489ef00f2 0x1ecc0ad80a70f2e 0x18e435886c30d6e) (w 0x128400b85bf0ed2 0x6c0258859109e 0x1da413a83e0807f 0x1d7446d8241007e)) (q (w 0x5a01fc0170b7e 0xfe01f804b80be 0x6d41458b2f030d 0x199c338824318b2) (w 0x19c036840d14a6 0x18e408c8113120e 0x236c4b887690d4a 0x15ec00b85bf0eba))) (q (q (w 0x58c02e84c480bf 0x1d74263805f01a6 0x131202ec0170b7e 0x13c01289070d22) (w 0x1ac4263805d03fa 0x1d943a887690d4a 0x962bd80170b7e 0x1d7446d833d12a1)) (q (w 0x5c2df802500bb 0x308c18582ae804b 0x3a4248858e80cf 0x9f41a281bb15fe) (w 0x35462c8217022e 0x18e402f8a5301a6 0x16fc02e85150ed2 0x3c1a02fc4a9002e))))) (q (q (q (q (w 0x20a43cb805f009e 0x14c7138d2d0f66 0x1b0c00d802510b2 0x236c3b486390d62) (w 0x16fc3ae87650ea2 0x9601f857b002e 0x14e28c82010a35 0x92027c04f00cd)) (q (w 0x6b428f40258096 0x15ec027405f86f6 0x2b9c20484f2809f 0x3e415682751a6a) (w 0x25f434686570e82 0x454027875b081a 0x236c3b486a50c72 0xcfc03a87650ea2))) (q (q (w 0x1d744b8857b00be 0x19e00b85bf00ba 0x9d47138f671715 0x19c06b80d50c5a) (w 0x236c3b4868100ba 0x1d744b8857b00be 0x9401f80170b7e 0x189c2518014804b)) (q (w 0xffc6e987ba802b 0x6c01288511736 0x5c2df87650ea2 0xd6c7798090804b) (w 0x4e443982d309e2 0xaac14285a508ba 0xc243ae88db0d4a 0x1da431c80010382)))) (q (q (q (w 0x18a01fc0170b7e 0x2bc779808f029e 0x1e401f83111f3e 0x106c25189ef040e) (w 0x20e430d8f6f0f4a 0x18e400d85bd078a 0x112c02385bf0ed2 0x5c01280350002)) (q (w 0x19c47a88a2c807f 0x5c645803e80bb 0x10340838d56807f 0x16a42d087eb08ba) (w 0x1e9c0278b230196 0x2b542bd83b10d32 0x1da43528309007e 0x1d443ae88db12e2))) (q (q (w 0x5c01285bf0eca 0x31642c98c10807f 0x294c014848b177a 0x3a9412886cb0da6) (w 0x1d7446d87690d86 0x1d7c45a8e3b0636 0x155c2af80170b7e 0xaac157828b0aba)) (q (w 0x131c18d8145077a 0x1da435282a30ebe 0x6c01f80170b7e 0x254789814e8053) (w 0x13c41ad83ab1de6 0x1024654403f85a6 0x1da43618aee809f 0x35406b80170b7e)))))) (q (q (q (q (q (w 0x18e02787d080bf 0x26c01f83c11011 0x13c031839f10e6 0x81c02f86030f2a) (w 0x186c23c88390f4a 0x128c0ad8d2b014e 0x1b0c2de8035008e 0x1b7445587690d62)) (q (w 0x112c3b287510ece 0xa406a80d701a6 0x16fc3ae86990612 0x5c012801b0002) (w 0x36dc08784588003 0x15ec1d880cb154e 0x1d744b8800106ee 0x942df87670dba))) (q (q (w 0x12c01480d7002e 0x43c43088988003 0x1efc0748dda804b 0x1da4358801b1a22) (w 0xa600b80010b86 0xa441a846700a9 0x400d888d10f2 0xfe684895e8053)) (q (w 0x6c01483b3036d 0xa600b80010b86 0x16443782510271 0x514157855502e6) (w 0x1a9431c86c310f2 0x1d7446d875f0ed2 0x223418d887f0b86 0x2a5a025c017006a)))) (q (q (q (w 0xa1410383ab09a6 0x159400587a110de 0xf0c4a18833082a 0x268430d87bf0666) (w 0x16f42ee813f160a 0x1a943618879098e 0x22ac3af88b50ed2 0x223418d85c30eba)) (q (w 0x215443f84a3006a 0x12c0168835002e 0x401488550036 0xc5c3a084f88017) (w 0x3a2407b802b1b6e 0x1da435286390d62 0x1d74455875f116a 0x1cf2015c0170b86))) (q (q (w 0xf0c2b380ed00ba 0x39340a281150092 0x18e43af8ccf077a 0x170c3b486a50d02) (w 0xae0158075002e 0x268441983c31285 0x1a0409f8b0505e6 0x22ac3af88b50ed2)) (q (w 0xc6c00b85c30eba 0x223400580750056 0x131c0148855006a 0x443f80170036) (w 0x277420c8dd28017 0x1a447b787a10f7e 0x1da431c801b10aa 0xa600080170b7e))))) (q (q (q (q (w 0x121425c815b103d 0x186c18d8b050f7e 0x16f442a8029111a 0xa600b80010036) (w 0x2b4c49c88771985 0xb1c6f183f51036 0xa8c1bb89711156 0x35dc6da402b802e)) (q (w 0x370438385ab062e 0xfd401583a501ae 0x1da435282c71bc6 0xddc46d875f116a) (w 0x16fc3ae88ab1212 0xa401a888d002e 0x443f801b098e 0xe6a000c0170016))) (q (q (w 0x162a005c11707da 0x151c48540178e8a 0xa601a88668037 0x16a015c06f1071) (w 0x2c1412883370786 0xb646d8b0b1342 0x2f82024c4891501 0xa82025c1990ac6)) (q (w 0x1d9c36e875d11b6 0x18bc15c8012809f 0x278c6f18ad280ab 0x131c30f843680b7) (w 0x17e2de800100bb 0xc1a031c8eb1119 0x3cc5c3833b0086 0x219c15988588087)))) (q (q (q (w 0xb6a031c00100c6 0x2234260804706b6 0x19e03180f30896 0x160417d804d04d9) (w 0x1e546f48b7905a2 0x3cc19d829f1a4a 0x1d7445586b10d86 0x1a0408887650ea2)) (q (w 0x171c3b4863904ea 0x221c033888d00db 0x6fc641406780c6 0x34c06f834f17d2) (w 0xbac1d4829b0622 0xac2e387690d86 0x4031844b00ce 0x45c013802480df))) (q (q (w 0x1d466c8c8b06ee 0x1d9c36e87690c72 0x11c03780258b8e 0x112c033802b000a) (w 0x9e00084f500c6 0x18e000861f18d1 0x42de805f0566 0x36c4af405f804e)) (q (w 0xbac240829b07ee 0xb02033c0010526 0x7c19683690b72 0x131c237806f8002) (w 0x26405c40718b7a 0x1bc03c84db04fa 0x3740ad8573015e 0x1e5c00f832d086e))))))) (q (q (q (q (q (q (w 0x16fc3b486c31292 0x14d4000803510aa 0x64c3d980711096 0x17c0138001006a) (w 0x1de19683a880e3 0x9c02f80710056 0x7bc22240718002 0xdb40c6803e8107)) (q (w 0x3444af403f8852 0xdb40c68bdb085a 0x414981f50852 0x21e1628082810b) (w 0x401385bd00e2 0x5cc63c85c68117 0x400f832d0582 0x9d4045802b0526))) (q (q (w 0xd4038805f10aa 0x88a013c001004e 0xb7a02fc00100f6 0x6340a0801307aa) (w 0x290c0b483a719de 0x354413087c301d2 0xb2c70588b107fe 0x17c0d5842900ea)) (q (w 0xdac001887d08d2 0x4e19d8027111e 0xec038c0110019 0x4c41c829305da) (w 0x9c447846900be 0x11a402f40138002 0x23600084368117 0x4009808b00b9)))) (q (q (q (w 0x174159886480bb 0x17600080270116 0x402e80870025 0x5b404287c080bb) (w 0xa4c009801f092e 0x4013805d106e 0x292c0af86be80bb 0xda2042c33b1262)) (q (w 0x4c214805d08d2 0x1dc41b40138002 0x1a2a02ec00103da 0xd6c41b888b0a86) (w 0x402e887b000a 0x85403c809680bb 0x15cc096813500aa 0x574250832d00de))) (q (q (w 0x1f043d1801f0002 0x1134079833b1dbe 0x141ad8837063e 0x2194445845109e2) (w 0x223c009885700ba 0x1760008193004e 0x20c00080050239 0x222c447801310ae)) (q (w 0x9e000802700ba 0x39202ec1ed10f9 0x1be013836b0026 0x141455482b70a0d) (w 0x1ec22240778002 0x1e6000806f004e 0x83c4fa80fd1069 0x1d40de40838002))))) (q (q (q (q (w 0x3f44174087881e 0xc0418879010e 0xd0c0cb40838002 0xbb41fb8e9303ca) (w 0x27d441587b50526 0xc03c808310ba 0x9c03b80130236 0x143a009c00100de)) (q (w 0x17b41ad8059079e 0x9e00081930026 0xafa037c13d0091 0xbf203bc10d01b6) (w 0x824009407990a2 0x23e2ac8012810f 0x151c14683790449 0x33542f0832305a2))) (q (q (w 0x177456a833b1c6a 0x1da435886c301e6 0x1d7446d875f116a 0x9c77a40918b86) (w 0x4c2f684f100b2 0x9e000801f0326 0x25cc1a789e11c21 0x236c360871d088e)) (q (w 0x4dc32c86610c72 0x23c44540598bba 0x103c2ee836e812b 0xd6c01f831e812f) (w 0x1f04068809709e2 0x23c43280950026 0x23c42b82b30002 0x1da01fc0870002)))) (q (q (q (w 0x13c30340778002 0x6941648cc31cfa 0x322c5ef83270356 0x1da4340826b00ea) (w 0x4c27a80010b82 0x40b28d24809f 0x1b0c3408b8b02e6 0x13c2e282750ed2)) (q (w 0x13e01f82c503de 0xc9a047c0010ded 0x16445881191402 0x419d80750356) (w 0x103c03a808480b3 0x30dc43d84f104ea 0x21944458013007e 0x215c000804f0566))) (q (q (w 0xc0201fc087009e 0x1242438675053a 0x132c60d847b0036 0x1d7c45a890b0992) (w 0x1d9c480875d11b6 0x1354415404f8bba 0x23ac0274085807e 0x9c417404f8b86)) (q (w 0x1ebc0ad88350506 0xfc25180130b86 0x22405a4027810a 0x81c0b984930932) (w 0x7bc30d87af1716 0x1a0401385ed04ea 0x7c00985c30ed2 0xfc41a80850946)))))) (q (q (q (q (q (w 0x20d413b87930002 0x1a043b386dd004e 0x170c3b287510ed2 0x7c14d4027807e) (w 0x2f2a042c00105d6 0x294c05f864b0ca6 0x9ac131829117be 0x1da436186c51916)) (q (w 0x22600080750b8e 0xfc01380850026 0x540718818812b 0x1f4030401588ce) (w 0x71404c838b00aa 0x4d408f80bd0126 0x4040ad84a3003e 0xa446a740618002))) (q (q (w 0x1c0478e470476 0x94076800110ea 0x322c1eb826b022e 0x1da434086390d86) (w 0x13d400280750b82 0x9c01f8085012a 0x82003c0010026 0x222c123847f046e)) (q (w 0x215c188884706ee 0x19c1d4807707ee 0x21ec149819305d6 0x1c01f8837000a) (w 0x1c44540218002 0x4dc0378c92804b 0x103c2ee857b190a 0x9413a840f034e)))) (q (q (q (w 0x8403a88830026 0x2194012c00510f6 0xfc41b8857002a 0x20da013c001000e) (w 0x401f8007004a 0x18420e8846804b 0x56c4f784a30526 0x2b429540618002)) (q (w 0x56c2518ce5049e 0x19e000801f0072 0x10e432c84211c29 0x3a4755811706da) (w 0x3b1c03080eb00ce 0x5b4251803903ea 0x1443d8293003e 0x9c225802100ea))) (q (q (w 0x94432803f106e 0x1c3e08001000e 0x3440ab81de800b 0x1e0008429013a) (w 0x177402c854703fd 0x8400387b88043 0x9400387b4804b 0x9400387ae804b)) (q (w 0x38c045800309ea 0xacc009800508d2 0x17c00240078002 0x1c427882907c6) (w 0x2e0a012c0050006 0xc4400985dd0676 0x64c03d83290462 0x1c00280251052))))) (q (q (q (q (w 0x11b442580210002 0x1c414884f004a 0x14001801309ea 0x4251809c800f) (w 0x9604380068043 0x4f45c181771065 0x161c34b83a51b5a 0x4dc4d980511152)) (q (w 0x17741bb80750ee6 0x20bc1078834804f 0x1c0028003004a 0x6600c8026800f) (w 0x4c2f6861d08bd 0x40038005098e 0xd240b98080804b 0x118c069834d0073))) (q (q (w 0x11a4427885504ea 0xbb403a8003004a 0x40038085000a 0xc00c8878804b) (w 0xff400f80388033 0x9d401cc00105da 0x21400980750032 0x660028007004a)) (q (w 0x1c431801510a9 0x12ac0f240158032 0xc427898d0666 0x11a403840258002) (w 0xfe00082ed0526 0x4c00a82750049 0xa4c1fb8085007e 0x4002800705da)))) (q (q (q (w 0x1bcc1378938802b 0xe6c14888430772 0x1b046f18447144e 0x22ac4b888db0db6) (w 0x116c32c865f0cc2 0x21fc58780750f7e 0x400182ed10f2 0x9d403a803880a3)) (q (w 0xfdc01f801500a2 0x1400c82ed0526 0x400380850026 0x1e00082ba800b) (w 0xaf2009c001057d 0x416040158002 0xe600082c28033 0x36a00fc001003d))) (q (q (w 0x415b403f8002 0x17e00080e080b3 0xcb2030c0010525 0x419a40678002) (w 0x1c600081e480df 0x3aa03bc0010681 0x4167407d8002 0x21600083548103)) (q (w 0xd82043c00106ad 0x41b4408b8002 0x25600086828127 0x1fa04bc0010729) (w 0x417f407f8002 0x26e00086b28133 0x72204fc00106b1 0x41f940a18002)))))))) (q (q (q (q (q (q (q (w 0x2a6000824a814f 0xd22055c00107f9 0x422d40b18002 0x2d600082b28167) (w 0x10f205bc0010471 0x424b40b98002 0x2f600084988177 0x272062c00102d5)) (q (w 0x4222409d8002 0x32e00082ec8193 0x3a03dc00100f5 0x40c8400f8002) (w 0x34600082ea819b 0xcaa06ac0010315 0x424040d78002 0xee000803a81b3))) (q (q (w 0x42a06dc0010839 0x5cc00c40018002 0x3861b5888e81bf 0xbf2071c52110ad) (w 0x3ae3e087af0f76 0xbf2077c64d0135 0x170c3ae88db0482 0x249419e825e81e3)) (q (w 0x38ac5f981b3082e 0x1da436185dd0522 0x1d7446d875f116a 0x3de2e187671202) (w 0xd7c0ac8bc10f25 0x12bc03380bb012e 0x3dc41c80050852 0x20c42e187670dba)))) (q (q (q (w 0x1404f80f1105a 0x1a3402489ea8177 0x3c62ee82890552 0x1e8c0fb815900a9) (w 0x97c5e4826701d2 0x1e243c386b11202 0xc44078887b1142 0x24c41a782910436)) (q (w 0x21c400f88830852 0xcec47c80050676 0x56426c40f18bba 0x223c21484af012e) (w 0x3c44478067000a 0x2ee07580bb106e 0x20a403cc07910ad 0x12bc04b40bb8176))) (q (q (w 0x1d7446d80ee81d7 0xd3c10d86b10e12 0x1b0c19d885f124a 0x236c48f85c30ed2) (w 0x3aa077c5c30eba 0x2192075c00500ce 0x2ee05d882b01de 0x2a605c80a912bd)) (q (w 0x27c3db80f7001d 0x2e600282c50d8a 0x354188801f0071 0x1b0c0818333069e) (w 0x3443b4808b05c6 0x2e4082809f0b86 0x4a01cc00500c2 0x2c2009c05f019a))))) (q (q (q (q (w 0x4c562895f007e 0xe404f80d101b2 0xe600280bb00c2 0xb9c0df80670151) (w 0x34403080d703ea 0x17c07b885880bf 0x34400987b301f6 0xe442b884d013e)) (q (w 0x2ec16286c500c2 0x3fc0584039800a 0x364009895f007e 0x1e6201fc06101a2) (w 0x67c5ad820501ba 0x34c188801902e6 0x19c00c408b800a 0x33840d181d902e6))) (q (q (w 0x1b0c030808b069e 0x170c3b4868101a6 0x22e3da8c8b00ea 0x2fb40ba81f708f9) (w 0x2c5b6835f008a 0x10a4162808b003a 0x1d744b887690c72 0x34c2e187670dba)) (q (w 0x1d45ef80bf01d2 0x1ed4425885b1916 0x224262400b800a 0x2194425803f0016) (w 0x2e05d82c50072 0x39c12f401d91d6 0x4f418a831d0092 0x17742ab89a30062)))) (q (q (q (w 0x103c099808d111e 0x20dc44188710676 0x14005861f003a 0x12141888096803b) (w 0x5642ee8bb70e5e 0x1ed43cc806310ce 0x170c3af88b51082 0x2194425833b0852)) (q (w 0x2c00e885b1056 0x27c01f401d800a 0xccc6044031800a 0xc4492807503b6) (w 0x2192018c03f00c2 0xfc13a8031013e 0xc6002800b003a 0xa446ca833d006d))) (q (q (w 0x17745858bb70e32 0x1ecc07d805f10b2 0x236c04f80d10026 0x1d7c3ae86c3116a) (w 0x213442585c10ed2 0x184362803110ae 0x14005801d058a 0xd4c05181168017)) (q (w 0x2e9435c8659099a 0x278200ec33b119a 0x1fe2018cc630e56 0x1dc01bc2e5037e) (w 0xfe03d8b568073 0x215428e840f0211 0xfc071884d10a2 0x2c30e80050b7a)))))) (q (q (q (q (q (w 0x212c30e8b56807f 0x324005807b007e 0x27c01fc00b00f6 0x3202fc005008b) (w 0x1e2448e400d8076 0xcec0d582d10d62 0x32c008800c8077 0x3a401d882b00c2)) (q (w 0x77c1b58cef0bba 0x10a4234809d0126 0x2c001805f10ba 0x114425400b807e) (w 0x10a005c0050016 0xf7c5e3400d8612 0x133413d8c4d0f2a 0x86c11f8ba5119e))) (q (q (w 0x369419d8307003a 0x23240798883170e 0xd1417340118016 0xe200ec0d10376) (w 0xd4009800f1de6 0x112c01580d100c2 0xfe06880c88077 0x4401d888f106e)) (q (w 0x13c005403b8016 0x46445803b0022 0xc00580c900b9 0x3a01dc01100f6) (w 0x23ec03080a1068a 0x21cc41c887d00c2 0x324002807b0006 0x4401d800b00f6)))) (q (q (q (w 0x10e104800a8077 0x38ac13d40458076 0x1a4c09e876f15be 0x161c20883a51c02) (w 0xc409b89b30666 0x2c3c47d8773052a 0x21e441a84ed00c2 0x2c225887f10de)) (q (w 0x1774008807b0006 0x4600280450076 0x340f780c9111d 0x2ddc04c400d858a) (w 0x2ef423a844f0a2e 0x236c455842312e6 0x28b2018c4ed0eba 0xc400b8607199a))) (q (q (w 0x132c02085e3177a 0xf5c37a8be71956 0x22ac46d890104c6 0x1d9c36186390d02) (w 0x221c2e187690eba 0x5e002888f10e6 0x3400b80351115 0x48a006c0110016)) (q (w 0x1d7446d847b04d6 0x17743b389010992 0x6c2e1875f116a 0x5e2e1875d11b6) (w 0xc5409e8049018d 0x1d4013816f0296 0x220c43881b9068e 0x1400585dd002e))))) (q (q (q (q (w 0x2a006c00d0022 0x380432c401780ca 0x3c47d80b30666 0x20e403080cb00ea) (w 0x14001887310fa 0x4400580170106 0x9c4174017801a 0x1e7200dc2091062)) (q (w 0x95c532879f004e 0x30c19982e1049a 0x2e0c55d8033005e 0x2c4188819f01d2) (w 0x2ac0508015010e 0x6c03080cb003e 0xc008800b0896 0x1400b85dd001a))) (q (q (w 0x4640a888a801b 0x3cc5c381e11b49 0x5e19d800d0016 0x14438883b10e5) (w 0x234475888e804f 0x10c017c00d0c3e 0x2eac62285388063 0x365c45a88db1202)) (q (w 0x171c3af875d0ece 0x28458088688067 0x29c0308b330f6e 0xd60028871105a) (w 0xce2ab85dd0065 0x541888b391021 0x344050801f0376 0x155c019883700c2)))) (q (q (q (w 0x340058031006a 0x44384031805e 0x25fa000c00510d6 0xd4449c8581080a) (w 0x9d445e81f10372 0x155c0198a0b1106 0x3400580310002 0x21a2000c02f0bba)) (q (w 0xbe002800315ba 0x2c22580b701c9 0x15a018c0050002 0x540b984cd0622) (w 0x20bc03080ab081e 0x1ec017801f15ba 0xc00d402f8006 0x40188017005e))) (q (q (w 0x21200dc00b001a 0x5c017801b06ba 0x2c01885ed0c3a 0x140008003001a) (w 0x219405b88668003 0x14000800b0052 0x5e464800a801b 0x3440098e930071)) (q (w 0x6e00080610f6a 0x2fec2d68423104d 0x1c94316809502fe 0x10940608be88053) (w 0x13b4163802901da 0x18e41eb86810eba 0x38ac1318a5312fa 0x216c2ee875f116a))))))) (q (q (q (q (q (q (w 0x1da4361829110be 0x1400580010b86 0xc6076865c805f 0x18b4047806b0231) (w 0x25f40178d4f0062 0xa4400d826307ae 0x22d471580171056 0x1d7c36186390d02)) (q (w 0x217c42d85c30ed2 0x2c000800d0bba 0x10c0064017800a 0x18401b80b08037) (w 0x4009881d005f 0x2282019c0cb00c2 0x236c07480710666 0x2c1bb88ab08aa))) (q (q (w 0x2e000800310ba 0x2c32c80b30f69 0x20ac065803300ea 0x3400b88650036) (w 0x2e05a80018002 0x2844f7803d0039 0x29c006c0610026 0x21ba00bc005105a)) (q (w 0x344006401b800a 0xce0058854803b 0x2942e187e50f5d 0x232401940358066) (w 0xe61048032806f 0xee188801f0029 0xa2006c00d0f81 0x1a0427682c70dea)))) (q (q (q (w 0x1d74455875f0ed2 0xcc2ee801b0b82 0x2f72014c97d14a6 0xf6516806b011e) (w 0x1d744b888ab00b5 0x1c9445a85dd0096 0x6c01985c10ebe 0x353c018803c8083)) (q (w 0x18e41eb868114a6 0x37a018c5c10ed2 0xc45d48bc30622 0x1d7c45a8725003e) (w 0x98c14880410b82 0x17b43b486c300c2 0x1d7c45a85dd1c56 0xdc019801b0b82))) (q (q (w 0x111c5f38028807b 0x1d7446d89711682 0x1d7c45a85dd1c56 0x20c4019801b0b82) (w 0x16e404b4029806e 0x7c0168311002a 0x1d74000815b0946 0x1d9c36e87690d86)) (q (w 0x1d7c45a85dd1c56 0x20c400d80330b82 0xd40f78029000a 0x67a00dc037007a) (w 0x4ec06d8019045a 0x16e4014c005003e 0x1efc00e8834805b 0x222c008801b006e))))) (q (q (q (q (w 0x1641b140118066 0x186455485230037 0x14000801108da 0x7401c8068803b) (w 0x1efa01ac0110002 0xbc03f895f0202 0x184000846d0026 0x4401a88350196)) (q (w 0x131c0284013800a 0x7403480330896 0xd441a80110002 0x4e52280118026) (w 0x21a200ec00500e5 0x4e002882d0026 0x33c3c083910ead 0x14a017c6d91b7a))) (q (q (w 0x13b43f982191c4e 0x25c43af87250af6 0x1d943a8875d11b6 0x2162019c0110b82) (w 0x760058001003a 0x213a01ac00b00f1 0x155c01a8003005e 0x2134008801d0bba)) (q (w 0x20a4002833b0016 0x301400a401d8016 0xccc07487fd0622 0x213c0e082e105ca) (w 0x17043b486c30066 0x2144426811b10ae 0x34403082c50016 0x3062017c005003a)))) (q (q (q (w 0x7406880610076 0x2134008802f0aae 0x9a201ac0050016 0x268c6df8315063a) (w 0x2cbc0d182e10666 0x38c2bd84ed1b42 0xbc2ee8557006a 0x2144426801101a2)) (q (w 0x7403082c50016 0x86404d402f800a 0x1d7c392874710a2 0xcdc13187650ea2) (w 0x17043b486c306a6 0x2c426811b10ae 0x14008802f04ea 0x1fe45c68018806b))) (q (q (w 0xccc01a884f09a6 0xc44361868106a6 0x17043a387690f66 0x74030811b10ae) (w 0x2c008802f04ea 0x12140ad8028806b 0x1d1c5d187b30622 0x155c00e80610002)) (q (w 0xbc13a800b109a 0xde00280350022 0x9412983110101 0xd401b885701c6) (w 0x213400e802f04ea 0x2e00280110016 0x76008833b0415 0x35bc713894f18a5)))))) (q (q (q (q (q (w 0x236c3f980330afa 0x1da43ae86c312e2 0x16f401383090b82 0x112c00e80110af6) (w 0x26bc008401d8016 0x344c4a78182804b 0x160c2d4828d0f7a 0xa7c66a82d1009a)) (q (w 0xc240798de90f2a 0x22ac3af8725003a 0x943b486b101ea 0x442e0875d11b6) (w 0x16f4005844b004e 0x2c184806d0676 0x7d400740258022 0x1ff4188800701aa))) (q (q (w 0x3440e082e10666 0x11c012802b00c2 0x1e005844b003a 0x22ac18486f5043d) (w 0x1b0c1eb86810eba 0x17043b48639004a 0x1e003800b0022 0x7600380910015)) (q (w 0x742e282751be1 0x15200ec0110676 0x56c4098793040e 0xc443a8801f0f5e) (w 0x2e8c60c8765090a 0x744168a090b82 0x17b4008861b0002 0x7600285bd000e)))) (q (q (q (w 0x7416280170f6d 0x51c2cf4017800a 0x13ec2d388a10696 0x2c00385570a02) (w 0x5cc03740258022 0x22ac46d8751004a 0x1d743b283110e4a 0x155c2e08c190ebe)) (q (w 0x1c00880d1002e 0xa0c0184017803a 0x1d4418a82631c82 0x1d9412487470d86) (w 0x5c2e282750ed2 0x2c008801d058a 0xc0094007800e 0x4e002800710e2))) (q (q (w 0x1ccc079896f19a9 0x36f43c487830d62 0x4c03d8aa900d2 0x20b4001833b10d2) (w 0x2c008800110e2 0x20da009c005000e 0x2c225807b00e6 0x3240028001000e)) (q (w 0x20dc104800a802f 0x5c070807b003b 0x9600084c7000e 0x1c00b801d01c1) (w 0x140200ec001098e 0x540b9831107f6 0x11242dc80bd06be 0x44251801f0042))))) (q (q (q (q (w 0x7400ac00108da 0x131c00b80e1004a 0x5e00980070002 0x11b429186190035) (w 0x324002800103de 0x56c016401b802e 0x1ee425180210622 0x4413a84eb15ae)) (q (w 0xc263800701c2 0x20ba00ec00108da 0x4c001801d03a6 0x131c003801b01c2) (w 0x7600080170022 0x16e4251815b012d 0x1f0456b83110076 0x38400e883703de))) (q (q (w 0x4c00b82750036 0x1c0088001098e 0x38401f8013800a 0x5e0038001098e) (w 0x2e005820f0021 0x182c5488c651539 0xd4c2d785b50d7a 0x3be419980671e4e)) (q (w 0x2408081cb09a6 0x4c00084a100c2 0x7543d14009800a 0x6405683110406) (w 0x8c06287630f5a 0x3c00487f900c2 0x1d4005887b0026 0x5c008827505ea)))) (q (q (q (w 0x426380e10942 0x3aa00cc005000e 0x426380e1086a 0x1f3200dc0070032) (w 0x6c6c6800500ce 0x4c00780090ff2 0xbd403a800b10f6 0x384250801104ea)) (q (w 0x1c0008017098e 0x19c306401b800a 0x760088afd0aaa 0x741af8d8d0c75) (w 0x1e8c209801b09ba 0x4c00780090ff2 0xbd403a800b10f6 0x128400b801104ea))) (q (q (w 0x1c00084c701c2 0x3be200cc0050032 0x2ba00dcb651872 0x3c004801900ce) (w 0xbd403a800b10f6 0x384250801704ea 0x4c0088001098e 0x32004c005000e)) (q (w 0x3600980d1000e 0x1c43881d30011 0x260028011001a 0x1d4188801b00f9) (w 0x1f04251815b0052 0x1c008800910f6 0x4006801300c2 0x131c55480e08013))))))))) (q (w 0x2406580070002 0x32c00a40018026 0xc00588690026 0x280010012) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h47 h52 h58 h59 h63 h64 h78 h96 h100 h106 h120 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4025,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1057 21),(R u36 Z2016 36),Z3198⟩,⟨⟨Z247,(R Z4155 u120 120),Z247,Z247⟩,(R (R Z1230 u96 96) u120 120),(R u101 Z2322 101),Z3515⟩,⟨Z555,(R u85 Z1475 85),(R (R Z2567 u52 52) u58 58),Z3722⟩,⟨Z901,(R Z1791 u33 33),(R u63 Z2814 63),Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4046 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1083 21),Z2064,Z3317⟩,⟨(R Z352 u69 69),Z1288,(R u106 Z2367 106),Z3568⟩,⟨(R u78 Z648 78),(R Z1525 u14 14),Z2623,Z3774⟩,⟨Z934,(R u37 Z1875 37),(R u57 Z2923 57),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),(R (R u106 Z2164 106) u122 122),Z3388⟩,⟨(R u1 Z414 1),(R Z1339 u122 122),(R Z2429 u127 127),Z3618⟩,⟨Z759,(R u63 Z1571 63),(R (R Z2699 u100 100) u120 120),Z3817⟩,⟨Z971,(R u37 Z1911 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3978 u15 15)⟩⟩,⟨⟨⟨Z139,Z4136,Z139,Z139⟩,Z1182,(R Z2220 u123 123),Z3437⟩,⟨(R u78 Z502 78),(R Z1389 u123 123),Z2483,Z3661⟩,⟨Z830,(R u36 Z1724 36),Z2769,Z3860⟩,⟨Z1020,(R u37 Z1970 37),(R u57 Z3112 57),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4029,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),(R u36 Z2023 36),(R Z3207 u122 122)⟩,⟨⟨(R u78 Z290 78),Z4159,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u57 Z1242 57),Z2343,Z3522⟩,⟨(R Z559 u76 76),(R u85 Z1488 85),Z2586,Z3746⟩,⟨Z908,Z1811,(R u63 Z2826 63),Z3886⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R u121 (R u106 Z2093 106) 121),Z3322⟩,⟨Z383,(R (R Z1310 u28 28) u58 58),(R u78 Z2371 78),Z3574⟩,⟨(R u78 Z703 78),(R u78 Z1543 78),Z2636,Z3780⟩,⟨Z944,(R u101 Z1890 101),(R u57 Z2927 57),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4100,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),(R (R u106 Z2169 106) u122 122),Z3412⟩,⟨(R u65 Z440 65),Z1358,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3635⟩,⟨Z764,(R (R Z1603 u96 96) u127 127),(R u37 (R u21 Z2719 21) 37),Z3825⟩,⟨Z981,(R u101 Z1933 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3983⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4141,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u32 Z1191 32),(R u106 Z2252 106),Z3495⟩,⟨Z512,(R Z1393 u123 123),Z2487,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1756 106),Z2777,Z3864⟩,⟨Z1030,(R u101 Z1985 101),(R u121 Z3138 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1069 85),(R u36 Z2029 36),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨Z333,Z1256,(R (R Z2355 u14 14) u42 42),Z3545⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1500,(R Z2592 u122 122),Z3758⟩,⟨Z923,(R u36 Z1819 36),(R (R Z2856 u120 120) u127 127),Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),(R u121 Z2106 121),Z3327⟩,⟨Z400,Z1316,(R u78 Z2375 78),Z3579⟩,⟨(R u78 Z718 78),(R Z1548 u96 96),(R Z2645 u123 123),Z3786⟩,⟨Z954,(R u101 Z1896 101),(R u121 Z2940 121),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1158 85),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3420⟩,⟨Z455,(R (R Z1366 u28 28) u59 59),Z2464,Z3645⟩,⟨Z773,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3829⟩,⟨Z989,(R u101 Z1938 101),Z3098,Z3990⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4145,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u32 Z1197 32),Z2276,Z3501⟩,⟨(R u12 Z521 12),Z1435,(R u121 Z2516 121),Z3684⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,Z2798,Z3874⟩,⟨Z1037,(R u101 Z1995 101),(R (R Z3179 u58 58) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4042,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),Z2046,Z3302⟩,⟨Z343,(R u121 Z1274 121),(R u106 Z2361 106),Z3560⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u32 Z1511 32),(R (R Z2615 u52 52) u59 59),Z3762⟩,⟨Z928,(R (R u36 Z1840 36) u44 44),(R (R Z2880 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4063,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,(R u106 Z2152 106),Z3337⟩,⟨Z404,Z1328,Z2415,Z3614⟩,⟨(R u78 Z722 78),(R u32 Z1558 32),Z2682,Z3792⟩,⟨Z962,(R u37 Z1906 37),(R u121 Z2944 121),(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4131,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),Z2207,Z3432⟩,⟨(R (R Z484 u14 14) u42 42),Z1372,Z2475,Z3654⟩,⟨(R u78 Z805 78),(R u101 (R u65 Z1698 65) 101),Z2765,Z3835⟩,⟨(R (R Z1013 u28 28) u52 52),Z1957,(R (R Z3102 u122 122) u123 123),Z3999⟩⟩,⟨⟨⟨Z179,(R Z4150 u120 120),Z179,Z179⟩,(R u32 Z1202 32),(R u101 Z2304 101),Z3509⟩,⟨(R Z538 u15 15),(R u21 Z1449 21),(R (R Z2562 u52 52) u58 58),Z3716⟩,⟨Z896,(R u36 Z1774 36),Z2806,Z3878⟩,⟨(R u21 Z1044 21),(R u101 Z1999 101),(R (R Z3184 u58 58) u64 64),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4026,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2017 36),Z3199⟩,⟨⟨(R u78 Z284 78),Z4156,(R u78 Z284 78),(R u78 Z284 78)⟩,(R (R Z1232 u96 96) u120 120),Z2325,Z3517⟩,⟨Z556,(R u85 Z1481 85),Z2579,Z3724⟩,⟨Z902,Z1808,(R u63 Z2815 63),Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4047,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R u57 Z2076 57),Z3318⟩,⟨Z372,Z1293,(R u106 (R u78 Z2368 78) 106),Z3569⟩,⟨(R u78 Z651 78),(R u78 Z1532 78),Z2626,Z3775⟩,⟨Z936,(R u37 Z1879 37),(R u57 Z2924 57),Z3915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4093,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1141 21),(R (R u106 Z2166 106) u122 122),Z3395⟩,⟨(R u1 Z420 1),(R Z1340 u122 122),(R Z2432 u127 127),Z3619⟩,⟨Z761,Z1591,Z2700,Z3820⟩,⟨Z972,(R u37 Z1913 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3979 u15 15)⟩⟩,⟨⟨⟨Z141,(R Z4137 u120 120),Z141,Z141⟩,(R u32 Z1187 32),(R Z2221 u123 123),Z3439⟩,⟨(R u106 (R u78 Z503 78) 106),(R Z1390 u123 123),Z2484,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1728 36),Z2770,Z3861⟩,⟨Z1021,(R u37 Z1971 37),(R u63 (R u57 Z3117 57) 63),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1065 85),Z2025,(R Z3209 u122 122)⟩,⟨⟨(R u78 Z293 78),(R Z4162 u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,(R u57 Z1245 57),(R (R Z2351 u14 14) u42 42),Z3524⟩,⟨(R Z560 u76 76),(R u85 Z1490 85),(R Z2588 u122 122),Z3747⟩,⟨Z920,(R Z1812 u100 100),Z2829,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4056,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),Z3323⟩,⟨Z389,(R (R Z1311 u28 28) u58 58),(R u106 Z2372 106),Z3575⟩,⟨(R u78 Z705 78),Z1544,(R Z2641 u123 123),Z3782⟩,⟨Z945,(R u101 Z1891 101),(R u57 Z2928 57),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1154,Z2170,Z3415⟩,⟨(R u65 Z441 65),(R (R Z1363 u28 28) u59 59),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3639⟩,⟨Z766,(R u32 Z1608 32),(R u37 (R u21 Z2720 21) 37),Z3826⟩,⟨Z982,(R u101 Z1934 101),Z3095,Z3984⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4142,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u32 Z1193 32),Z2255,Z3496⟩,⟨(R u12 Z515 12),Z1422,Z2488,Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),Z1757,Z2778,Z3866⟩,⟨Z1033,(R u101 Z1986 101),(R Z3155 u127 127),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),(R u36 Z2030 36),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z334,(R u121 Z1265 121),(R u106 Z2356 106),Z3551⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u32 Z1501 32),(R Z2593 u122 122),Z3759⟩,⟨Z924,(R u36 Z1825 36),Z2862,Z3902⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4060,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u106 Z2144 106),Z3328⟩,⟨Z401,Z1317,Z2409,Z3598⟩,⟨(R u78 Z719 78),Z1553,(R Z2646 u123 123),Z3787⟩,⟨Z956,(R u101 Z1898 101),(R u121 Z2941 121),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R (R Z2194 u44 44) u59 59),Z3425⟩,⟨Z459,Z1368,Z2467,Z3649⟩,⟨Z774,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨Z990,(R u101 Z1939 101),(R (R Z3099 u122 122) u123 123),Z3992⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4146,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u32 Z1199 32),(R u37 Z2281 37),Z3505⟩,⟨(R u12 Z522 12),(R (R Z1441 u76 76) u96 96),Z2537,Z3689⟩,⟨Z883,(R u36 Z1770 36),Z2799,Z3875⟩,⟨Z1038,(R u101 Z1996 101),(R (R Z3180 u58 58) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4043,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1078 21),Z2052,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨Z344,(R u121 Z1277 121),(R u106 (R u78 Z2362 78) 106),Z3563⟩,⟨Z618,(R u32 Z1513 32),(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨Z929,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),(R u106 Z2154 106),Z3339⟩,⟨Z405,(R Z1336 u122 122),Z2417,Z3615⟩,⟨(R u78 Z723 78),(R u63 (R u32 Z1560 32) 63),Z2688,Z3810⟩,⟨Z967,(R u37 Z1907 37),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2214,Z3433⟩,⟨(R u78 Z491 78),Z1373,Z2478,Z3656⟩,⟨(R u78 Z807 78),(R u101 (R u65 Z1703 65) 101),Z2766,Z3854⟩,⟨(R (R Z1014 u28 28) u52 52),Z1958,Z3105,Z4000⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4151,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1205,(R u101 Z2310 101),Z3510⟩,⟨Z550,(R u21 Z1452 21),(R (R Z2563 u52 52) u58 58),Z3718⟩,⟨Z897,(R u36 Z1775 36),(R u63 Z2811 63),Z3879⟩,⟨(R u21 Z1045 21),(R u101 Z2000 101),Z3186,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4027,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),Z2019,(R Z3205 u122 122)⟩,⟨⟨(R u78 Z287 78),Z4157,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1235,Z2329,Z3519⟩,⟨Z557,(R u85 Z1482 85),Z2580,Z3733⟩,⟨Z903,Z1809,(R u63 Z2823 63),Z3884⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4048,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R u57 Z2080 57),Z3319⟩,⟨(R Z378 u16 16),Z1296,Z2369,Z3570⟩,⟨(R Z670 u69 69),Z1533,Z2627,Z3776⟩,⟨Z941,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2925 57),Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4096 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1142 21),(R (R u106 Z2167 106) u122 122),Z3399⟩,⟨Z429,Z1341,(R Z2434 u127 127),Z3620⟩,⟨Z762,Z1596,(R u37 (R u21 Z2710 21) 37),Z3821⟩,⟨Z979,Z1931,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3981⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4138,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1189,(R Z2222 u123 123),Z3488⟩,⟨(R u106 (R u78 Z504 78) 106),(R Z1391 u123 123),Z2485,Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1737 u33 33) u42 42),Z2771,Z3862⟩,⟨Z1023,(R u37 Z1974 37),(R u63 (R u57 Z3118 57) 63),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4031,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),Z2026,(R Z3210 u122 122)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4163 u120 120),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 Z1248 57),(R (R Z2352 u14 14) u42 42),Z3525⟩,⟨(R Z562 u76 76),(R u85 Z1493 85),(R Z2589 u122 122),Z3749⟩,⟨Z921,(R Z1813 u100 100),Z2851,Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4057,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1108 85),(R u121 (R u106 Z2100 106) 121),Z3325⟩,⟨Z391,(R (R Z1312 u28 28) u58 58),(R u106 (R u78 Z2373 78) 106),Z3577⟩,⟨(R u78 Z708 78),(R u78 Z1545 78),(R Z2642 u123 123),Z3783⟩,⟨Z946,(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4125,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),Z2185,Z3417⟩,⟨(R u65 Z443 65),(R (R Z1364 u28 28) u59 59),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3641⟩,⟨Z771,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3827⟩,⟨Z983,(R u101 Z1936 101),Z3096,Z3985⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4143,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1195,(R u106 Z2261 106),Z3498⟩,⟨(R u12 Z516 12),Z1424,(R u57 Z2490 57),Z3677⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1758 106),Z2796,Z3868⟩,⟨Z1035,(R u101 Z1987 101),Z3158,(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4040,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2031,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨Z335,(R u121 Z1268 121),Z2358,Z3553⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u32 Z1504 32),Z2594,Z3760⟩,⟨Z925,(R u36 Z1831 36),Z2863,Z3905⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4061 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),(R u106 Z2145 106),Z3331⟩,⟨Z402,Z1325,Z2412,Z3603⟩,⟨(R u78 Z720 78),(R u32 Z1554 32),Z2675,Z3789⟩,⟨Z957,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4129 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3427⟩,⟨(R u12 Z462 12),Z1369,Z2468,Z3652⟩,⟨Z775,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2753,Z3832⟩,⟨Z1001,(R u101 Z1940 101),(R (R Z3100 u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4148,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u32 Z1200 32),(R u37 Z2284 37),Z3506⟩,⟨Z528,(R (R Z1445 u76 76) u96 96),Z2541,Z3690⟩,⟨Z894,(R u36 Z1771 36),(R Z2802 u120 120),Z3876⟩,⟨Z1039,(R u101 Z1997 101),(R (R Z3181 u58 58) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨Z35,Z4044,Z35,Z35⟩,(R u21 Z1080 21),(R (R Z2058 u100 100) u120 120),(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨Z346,(R u121 Z1280 121),(R u78 Z2365 78),Z3564⟩,⟨(R u78 Z645 78),(R u32 Z1515 32),(R (R Z2618 u52 52) u59 59),Z3764⟩,⟨Z930,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z3911⟩⟩,⟨⟨⟨Z87,Z4086,Z87,Z87⟩,(R u21 Z1131 21),(R u106 Z2156 106),Z3341⟩,⟨Z406,(R Z1337 u122 122),Z2421,Z3616⟩,⟨Z756,(R u63 (R u32 Z1562 32) 63),(R (R Z2696 u100 100) u120 120),Z3813⟩,⟨Z969,(R u37 Z1908 37),Z3052,(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),(R Z2217 u123 123),Z3434⟩,⟨(R u106 (R u78 Z492 78) 106),Z1375,Z2480,Z3658⟩,⟨Z812,(R u101 (R u65 Z1704 65) 101),Z2767,Z3858⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1959 37),(R u63 (R u57 Z3106 57) 63),Z4001⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4152,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1214,(R u101 Z2316 101),Z3512⟩,⟨Z551,(R u21 Z1456 21),(R (R Z2565 u52 52) u58 58),Z3719⟩,⟨Z898,Z1782,Z2812,Z3880⟩,⟨(R u21 Z1046 21),Z2009,Z3192,Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4028,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1062 85),(R u36 Z2022 36),(R Z3206 u122 122)⟩,⟨⟨(R u78 Z288 78),Z4158,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1239 57),Z2332,Z3521⟩,⟨Z558,(R u85 Z1487 85),Z2583,Z3742⟩,⟨Z906,Z1810,(R u63 Z2824 63),Z3885⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R (R Z2086 u33 33) u42 42),Z3321⟩,⟨(R Z379 u16 16),Z1305,(R u78 Z2370 78),Z3572⟩,⟨(R u78 Z698 78),(R u78 Z1536 78),Z2630,Z3778⟩,⟨Z943,(R u101 Z1889 101),(R u57 Z2926 57),(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4098,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1143 21),(R (R u106 Z2168 106) u122 122),Z3408⟩,⟨(R u65 Z434 65),Z1352,Z2435,Z3632⟩,⟨Z763,(R (R Z1601 u96 96) u127 127),(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨Z980,(R u101 Z1932 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4139,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u32 Z1190 32),(R u106 Z2250 106),Z3491⟩,⟨(R u106 Z505 106),(R Z1392 u123 123),Z2486,Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z1755 106),Z2776,Z3863⟩,⟨Z1029,(R Z1983 u47 47),(R u121 Z3137 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4032,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u36 Z2028 36),(R u63 Z3226 63)⟩,⟨⟨Z331,Z4165,Z331,Z331⟩,(R u57 Z1251 57),(R (R Z2354 u14 14) u42 42),Z3540⟩,⟨(R u12 Z567 12),Z1496,(R Z2591 u122 122),Z3756⟩,⟨Z922,(R Z1814 u100 100),(R (R Z2853 u120 120) u127 127),Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u121 Z2102 121),Z3326⟩,⟨Z396,(R (R Z1314 u28 28) u58 58),(R u106 (R u78 Z2374 78) 106),Z3578⟩,⟨(R u78 Z709 78),(R u78 Z1546 78),(R Z2644 u123 123),Z3784⟩,⟨Z953,(R u101 Z1895 101),(R u121 Z2939 121),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4126,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1157 85),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3418⟩,⟨(R u65 Z446 65),(R (R Z1365 u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3644⟩,⟨Z772,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3828⟩,⟨Z985,(R u101 Z1937 101),Z3097,Z3986⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4144 u120 120),(R u12 Z158 12),(R u12 Z158 12)⟩,(R u32 Z1196 32),(R (R Z2274 u76 76) u100 100),Z3500⟩,⟨(R u12 Z520 12),Z1429,(R Z2511 u33 33),Z3680⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1761 u100 100),Z2797,Z3873⟩,⟨Z1036,(R u101 Z1988 101),Z3178,(R Z4010 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4041,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,Z2035,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨Z336,(R u121 Z1271 121),(R u78 Z2359 78),Z3557⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1507,Z2613,Z3761⟩,⟨Z927,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2869,Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4062,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,(R u106 Z2147 106),Z3333⟩,⟨Z403,Z1326,Z2413,Z3613⟩,⟨(R u78 Z721 78),(R u63 (R u32 Z1557 32) 63),Z2677,Z3791⟩,⟨Z959,Z1905,(R u121 Z2943 121),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4130,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),Z2205,Z3428⟩,⟨(R u12 Z473 12),Z1370,Z2469,Z3653⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),Z2764,Z3833⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1941 101),(R (R Z3101 u122 122) u123 123),Z3998⟩⟩,⟨⟨⟨Z173,Z4149,Z173,Z173⟩,Z1201,(R Z2299 u47 47),Z3508⟩,⟨Z532,(R (R Z1446 u76 76) u96 96),Z2560,Z3697⟩,⟨Z895,(R u36 Z1773 36),(R Z2803 u120 120),Z3877⟩,⟨Z1040,(R u101 Z1998 101),(R Z3182 u64 64),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1081 21),(R (R Z2060 u100 100) u120 120),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨(R Z349 u69 69),Z1282,(R u106 Z2366 106),Z3566⟩,⟨(R u78 Z647 78),Z1518,(R (R Z2619 u52 52) u59 59),Z3773⟩,⟨Z932,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3912⟩⟩,⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u21 Z1133 21),(R u106 Z2158 106),Z3384⟩,⟨(R u1 Z408 1),(R Z1338 u122 122),Z2426,Z3617⟩,⟨Z757,(R u63 Z1566 63),(R (R Z2698 u100 100) u120 120),Z3816⟩,⟨Z970,(R u37 Z1910 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z3977 u15 15) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,(R Z2219 u123 123),Z3436⟩,⟨(R u106 Z495 106),Z1384,Z2482,Z3660⟩,⟨(R u78 Z818 78),Z1712,Z2768,Z3859⟩,⟨Z1017,(R u37 Z1961 37),(R u57 Z3111 57),Z4002⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z4154 u120 120),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1220,(R u101 Z2317 101),Z3514⟩,⟨Z554,(R u21 Z1458 21),(R Z2566 u58 58),Z3721⟩,⟨Z899,Z1785,Z2813,Z3881⟩,⟨(R u21 Z1053 21),Z2011,Z3193,Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

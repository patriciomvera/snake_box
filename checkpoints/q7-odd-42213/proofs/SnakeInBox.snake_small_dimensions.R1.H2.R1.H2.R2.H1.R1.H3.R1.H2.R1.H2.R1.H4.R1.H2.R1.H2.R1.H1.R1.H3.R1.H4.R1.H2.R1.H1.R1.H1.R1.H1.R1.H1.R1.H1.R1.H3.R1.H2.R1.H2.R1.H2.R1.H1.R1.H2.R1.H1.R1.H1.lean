import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2678354 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 846777897163571348) (lf 1612349146650951718) (lf 3539325)) (node (lf 5570224147) (lf 630853) (lf 3080313) (lf 5570224147)) (node (lf 29140078370853) (lf 16040730831) (lf 3178789) (lf 29140078370853)) (node (lf 1532077) (lf 8389369933) (lf 3490133) (lf 1532077))) (node (node (lf 13221666949) (lf 7010591510958326464662) (lf 136355080093864) (lf 123156577386536)) (node (lf 5838921751) (lf 56630687948871) (lf 16980598971) (lf 5838921751)) (node (lf 125906229502117) (lf 114912791199888) (lf 3309867) (lf 125906229502117)) (node (lf 15906349229) (lf 6376054863) (lf 3375457) (lf 15906349229))) (node (node (lf 13356032135) (lf 12819341499) (lf 1648378493358686254) (lf 126458870415456)) (node (lf 1269907) (lf 180325276221448) (lf 1153060608667254972) (lf 1269907)) (node (lf 10847144912193109417990) (lf 1540282755446358086) (lf 3522871) (lf 10847144912193109417990)) (node (lf 1450033) (lf 1585320401323032608) (lf 3408231) (lf 1450033))) (node (node (lf 9731940485) (lf 12685107381) (lf 2056403) (lf 9731940485)) (node (lf 14966841499) (lf 14832771277) (lf 3326211) (lf 14966841499)) (node (lf 1333091880732508168) (lf 16644776150) (lf 3408201) (lf 1333091880732508168)) (node (lf 12550840499) (lf 55531981545509) (lf 3391859) (lf 12550840499)))) (node (node (node (lf 9798992004) (lf 1499191) (lf 127008828350631) (lf 3441023)) (node (lf 14161207443) (lf 6778560517) (lf 141303956054201) (lf 14161207443)) (node (lf 55528088969221) (lf 13893165199) (lf 3227943) (lf 55528088969221)) (node (lf 3288703013) (lf 16980353243) (lf 3424599) (lf 3288703013))) (node (node (lf 4764803079) (lf 9076653869361651826838) (lf 1639370194458083372) (lf 117659958689846)) (node (lf 12282159251) (lf 118211393151111) (lf 1711436586065690684) (lf 12282159251)) (node (lf 1026919682631073957) (lf 679955) (lf 3309873) (lf 1026919682631073957)) (node (lf 3288719399) (lf 123710025162959) (lf 3514795) (lf 3288719399))) (node (node (lf 73735) (lf 16845889723) (lf 1007715) (lf 126459138850916)) (node (lf 10403094669) (lf 1695949) (lf 25636487262) (lf 10403094669)) (node (lf 127005875314855) (lf 119311441748167) (lf 3244349) (lf 127005875314855)) (node (lf 3288670225) (lf 9445746397716005191888) (lf 3539303) (lf 3288670225))) (node (node (lf 113809185431687) (lf 139100905971885) (lf 1728691) (lf 113809185431687)) (node (lf 999903581619568782) (lf 15906480325) (lf 3514795) (lf 999903581619568782)) (node (lf 128105521225897) (lf 6376087635) (lf 3539273) (lf 128105521225897)) (node (lf 12550824083) (lf 1603340847750348836) (lf 3424633) (lf 12550824083)))) (node (node (node (lf 4630814725) (lf 170427993604118) (lf 9076843046387410583718) (lf 117657408552976)) (node (lf 12147925139) (lf 125907840311429) (lf 1121531562716496056) (lf 12147925139)) (node (lf 10773348927599370608644) (lf 1712209) (lf 3408169) (lf 10773348927599370608644)) (node (lf 7315234853) (lf 16980353229) (lf 3178845) (lf 7315234853))) (node (node (lf 9597689991) (lf 136901614297257) (lf 130307497500845) (lf 1490998)) (node (lf 14429642887) (lf 126457663250566) (lf 141304224768221) (lf 14429642887)) (node (lf 56628003282983) (lf 14430134419) (lf 3424565) (lf 56628003282983)) (node (lf 12819243183) (lf 14967038159) (lf 3342691) (lf 12819243183))) (node (node (lf 2751602697) (lf 1548349) (lf 811059) (lf 1884262)) (node (lf 846764701211852940) (lf 1679437) (lf 17249042656) (lf 846764701211852940)) (node (lf 127005875298439) (lf 9076798002144061571270) (lf 3440961) (lf 127005875298439)) (node (lf 1466419) (lf 9445746397715736690848) (lf 3309933) (lf 1466419))) (node (node (lf 927837190414786694) (lf 12819292335) (lf 16712130743) (lf 927837190414786694)) (node (lf 270353) (lf 1695823) (lf 3375385) (lf 270353)) (node (lf 8560118005452542083208) (lf 9224371956933029675162) (lf 3260747) (lf 8560118005452542083208)) (node (lf 1387141674136125476) (lf 1044961022799544484) (lf 3539321) (lf 1387141674136125476)))) (node (node (node (lf 13221568645) (lf 101717107859607) (lf 128108608659625) (lf 1179664)) (node (lf 3691175955) (lf 5839118407) (lf 8389615675) (lf 3691175955)) (node (lf 99517145063557) (lf 6510223377) (lf 3522857) (lf 99517145063557)) (node (lf 15906250925) (lf 53332690001999) (lf 3211615) (lf 15906250925))) (node (node (lf 11208351879) (lf 136351858458792) (lf 1957999) (lf 125358687682646)) (node (lf 18790662152) (lf 180325276237892) (lf 141304224653533) (lf 18790662152)) (node (lf 56628540203047) (lf 22817685572) (lf 3408183) (lf 56628540203047)) (node (lf 16040452263) (lf 53332689952801) (lf 3457381) (lf 16040452263))) (node (node (lf 92918464454789) (lf 4094074925) (lf 2023651) (lf 138555109113976)) (node (lf 990895282853150860) (lf 6241755205) (lf 3227907) (lf 990895282853150860)) (node (lf 26940786663461) (lf 9076798002144061472918) (lf 3227975) (lf 26940786663461)) (node (lf 3959873587) (lf 194620404039779) (lf 3309935) (lf 3959873587))) (node (node (lf 7674638256168252850316) (lf 21475328032) (lf 2039929) (lf 7674638256168252850316)) (node (lf 1843361) (lf 6375989319) (lf 3490073) (lf 1843361)) (node (lf 483373) (lf 8389369947) (lf 3375445) (lf 483373)) (node (lf 101716973740197) (lf 61029808136231) (lf 3391869) (lf 101716973740197))))) (node (node (node (node (lf 1106053) (lf 828761849185206420) (lf 128108608413863) (lf 3359103)) (node (lf 10134659219) (lf 6778626117) (lf 3080313) (lf 10134659219)) (node (lf 55528357437477) (lf 14027448463) (lf 3227941) (lf 55528357437477)) (node (lf 1532079) (lf 12839492374438441861196) (lf 3539285) (lf 1532079))) (node (node (lf 13221798021) (lf 9076653869361651925158) (lf 1941613) (lf 1376296)) (node (lf 47832446984211) (lf 56630687883271) (lf 138555311210682) (lf 47832446984211)) (node (lf 125905692565637) (lf 1728595) (lf 3326251) (lf 125905692565637)) (node (lf 15906218125) (lf 12913153249393756520526) (lf 3408225) (lf 15906218125))) (node (node (lf 7305658333200028598407) (lf 16845873339) (lf 131407143362735) (lf 1835104)) (node (lf 1532059) (lf 647245) (lf 210014909087838) (lf 1532059)) (node (lf 100617059377319) (lf 1540282755446358038) (lf 3391803) (lf 100617059377319)) (node (lf 3288719401) (lf 141302345490649) (lf 3424615) (lf 3288719401))) (node (node (lf 11611021453) (lf 139100906021045) (lf 2056371) (lf 11611021453)) (node (lf 855771900466610318) (lf 15906513101) (lf 3350935) (lf 855771900466610318)) (node (lf 1333091880732491784) (lf 16644833497) (lf 3424585) (lf 1333091880732491784)) (node (lf 12148170899) (lf 1603340847750594628) (lf 3252619) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 170427993702438) (lf 9076870068535266394310) (lf 3506559)) (node (lf 12013756563) (lf 6778626117) (lf 1153058410315186392) (lf 12013756563)) (node (lf 55528894341157) (lf 16040845519) (lf 3309863) (lf 55528894341157)) (node (lf 4094042157) (lf 139103322218701) (lf 3473751) (lf 4094042157))) (node (node (lf 2617434119) (lf 9076653868811560468630) (lf 1639378441399271468) (lf 123157516910646)) (node (lf 14429642899) (lf 127007486173319) (lf 1711436586065559612) (lf 14429642899)) (node (lf 1026915284316102788) (lf 6107619411) (lf 3309875) (lf 1026915284316102788)) (node (lf 7449485359) (lf 15101321431) (lf 3539297) (lf 7449485359))) (node (node (lf 1140924421) (lf 12550824091) (lf 1007699) (lf 1867876)) (node (lf 14832328853) (lf 1794253) (lf 141304224751841) (lf 14832328853)) (node (lf 127004935774343) (lf 122610110881991) (lf 3350935) (lf 127004935774343)) (node (lf 11215841098488869093392) (lf 8302034753247350751392) (lf 3178861) (lf 11215841098488869093392))) (node (node (lf 11745239183) (lf 16980091061) (lf 1126035161941164210) (lf 11745239183)) (node (lf 999903581619536014) (lf 13758931085) (lf 3547567) (lf 999903581619536014)) (node (lf 128105521160329) (lf 16846151899) (lf 3162443) (lf 128105521160329)) (node (lf 837769598330101906) (lf 130307766132901) (lf 3449251) (lf 837769598330101906)))) (node (node (node (lf 9463472261) (lf 101717107957927) (lf 9076870068535266164902) (lf 123154966773776)) (node (lf 12147925125) (lf 13691822212) (lf 2056315) (lf 12147925125)) (node (lf 99517413531813) (lf 6510223439) (lf 3424553) (lf 99517413531813)) (node (lf 7315365933) (lf 1826911) (lf 3244381) (lf 7315365933))) (node (node (lf 10134560903) (lf 136901614280873) (lf 139104127393965) (lf 136351656640566)) (node (lf 14429905047) (lf 4765294601) (lf 141304224768189) (lf 14429905047)) (node (lf 30239321546759) (lf 119861130453138) (lf 3506485) (lf 30239321546759)) (node (lf 16040468655) (lf 1843297) (lf 3375461) (lf 16040468655))) (node (node (lf 139273) (lf 4094124085) (lf 679987) (lf 138553901154406)) (node (lf 990879889287708812) (lf 5436448837) (lf 3162371) (lf 990879889287708812)) (node (lf 819750800968704134) (lf 8191327264458147414166) (lf 3506497) (lf 819750800968704134)) (node (lf 3691421747) (lf 9445746396616225063072) (lf 3342701) (lf 3691421747))) (node (node (lf 6493974569610265067656) (lf 105015844192430) (lf 16577781975) (lf 6493974569610265067656)) (node (lf 6509830161) (lf 5436465223) (lf 3408153) (lf 6509830161)) (node (lf 8560118009301034123400) (lf 1810525) (lf 3293515) (lf 8560118009301034123400)) (node (lf 169328817643570) (lf 1062975421309026468) (lf 3187075) (lf 169328817643570)))) (node (node (node (lf 11074117765) (lf 105015642841255) (lf 136904835915945) (lf 136349106503696)) (node (lf 5838659603) (lf 6912860231) (lf 1007707) (lf 5838659603)) (node (lf 125906229469349) (lf 12396644407632502292496) (lf 3162411) (lf 125906229469349)) (node (lf 12684992677) (lf 6510338135) (lf 3277151) (lf 12684992677))) (node (node (lf 13355835527) (lf 4094124083) (lf 7449927759) (lf 1753174)) (node (lf 153933775552520) (lf 1477224662940811272) (lf 1153060609606910172) (lf 153933775552520)) (node (lf 56628540137479) (lf 22817767492) (lf 3424567) (lf 56628540137479)) (node (lf 12819226767) (lf 1585320401457348688) (lf 3506533) (lf 12819226767))) (node (node (lf 92368171745412) (lf 8389107765) (lf 2023635) (lf 92368171745412)) (node (lf 12819112087) (lf 7315497029) (lf 3252619) (lf 12819112087)) (node (lf 10920688686960707141640) (lf 9076798001593970114710) (lf 3260743) (lf 10920688686960707141640)) (node (lf 3691405331) (lf 15504023779) (lf 3342703) (lf 3691405331))) (node (node (lf 7674638256168252850312) (lf 21475229728) (lf 3080313) (lf 7674638256168252850312)) (node (lf 15100813457) (lf 7449731143) (lf 3522841) (lf 15100813457)) (node (lf 483375) (lf 6510321741) (lf 3391829) (lf 483375)) (node (lf 103916265447589) (lf 1612349146651181126) (lf 3416479) (lf 103916265447589))))) (node (node (node (node (lf 1204357) (lf 846776247694688404) (lf 131407143526599) (lf 3383707)) (node (lf 10403094675) (lf 827461) (lf 3080313) (lf 10403094675)) (node (lf 29139809902597) (lf 14966972615) (lf 3309861) (lf 29139809902597)) (node (lf 12483674284) (lf 139103322218715) (lf 3359063) (lf 12483674284))) (node (node (lf 7231862348606289805445) (lf 9076653869361651925142) (lf 68726792429645) (lf 1474612)) (node (lf 47832446984199) (lf 12027736550504854511622) (lf 2072701) (lf 47832446984199)) (node (lf 125906229436549) (lf 712787) (lf 3178801) (lf 125906229436549)) (node (lf 8707709976289488437388) (lf 123710025195735) (lf 3440993) (lf 8707709976289488437388))) (node (node (lf 1122313) (lf 12819325107) (lf 16040902830) (lf 136354475212896)) (node (lf 1794203) (lf 745549) (lf 25636585582) (lf 1794203)) (node (lf 127005338443943) (lf 1540278906820018198) (lf 3440955) (lf 127005338443943)) (node (lf 3288719377) (lf 141302345474265) (lf 3457383) (lf 3288719377))) (node (node (lf 13758505101) (lf 16980091067) (lf 1859795) (lf 13758505101)) (node (lf 999887088542466190) (lf 14027432077) (lf 3416479) (lf 999887088542466190)) (node (lf 101716168335525) (lf 6376104027) (lf 3457353) (lf 101716168335525)) (node (lf 12550856883) (lf 1603340847750594596) (lf 3375481) (lf 12550856883)))) (node (node (node (lf 2483101701) (lf 170427993702422) (lf 9076870068535266394278) (lf 3539327)) (node (lf 14161240211) (lf 5167947781) (lf 1153058410315186360) (lf 14161240211)) (node (lf 55528894275589) (lf 16040714383) (lf 3326247) (lf 55528894275589)) (node (lf 7315267629) (lf 15101305037) (lf 3490135) (lf 7315267629))) (node (node (lf 4764917767) (lf 101717107974313) (lf 139104127590605) (lf 125356540198966)) (node (lf 118209782145171) (lf 127008023044231) (lf 14020088513050138345532) (lf 118209782145171)) (node (lf 1368103) (lf 5839151123) (lf 3375413) (lf 1368103)) (node (lf 7449468967) (lf 15101321423) (lf 3228003) (lf 7449468967))) (node (node (lf 2751537157) (lf 16845856923) (lf 1007667) (lf 136354743648356)) (node (lf 14832328845) (lf 1794255) (lf 17249042680) (lf 14832328845)) (node (lf 127005875364007) (lf 119311441649815) (lf 3375425) (lf 127005875364007)) (node (lf 97318390276241) (lf 9445746397716005191840) (lf 3244397) (lf 97318390276241))) (node (node (lf 13892722831) (lf 16980091053) (lf 16712130791) (lf 13892722831)) (node (lf 999903581216882830) (lf 15906480269) (lf 3383707) (lf 999903581216882830)) (node (lf 8560118009301034123428) (lf 14698569883) (lf 3195211) (lf 8560118009301034123428)) (node (lf 1482805) (lf 1062977070778040516) (lf 3473785) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 105015777091751) (lf 9076870067985174806694) (lf 125353990062096)) (node (lf 98966046916740) (lf 15302434948) (lf 1024123) (lf 98966046916740)) (node (lf 95119098552453) (lf 6510223437) (lf 3457321) (lf 95119098552453)) (node (lf 11879686309) (lf 53332690034775) (lf 3277149) (lf 11879686309))) (node (node (lf 11208302727) (lf 101717040857256) (lf 130307430383788) (lf 138550679928886)) (node (lf 118209782145159) (lf 5436399625) (lf 139105067180253) (lf 118209782145159)) (node (lf 56628540153895) (lf 186923151409220) (lf 3522869) (lf 56628540153895)) (node (lf 12819226791) (lf 53332690051153) (lf 3391845) (lf 12819226791))) (node (node (lf 335881) (lf 8389107771) (lf 1666398938913718322) (lf 2031736)) (node (lf 990895282853200020) (lf 6241787981) (lf 3187075) (lf 990895282853200020)) (node (lf 1035923583082487942) (lf 9076798002144061571222) (lf 3522881) (lf 1035923583082487942)) (node (lf 3959857203) (lf 1859683) (lf 3211631) (lf 3959857203))) (node (node (lf 7674566190327676371080) (lf 4094042145) (lf 16577781943) (lf 7674566190327676371080)) (node (lf 794657) (lf 6376005711) (lf 3424537) (lf 794657)) (node (lf 8560118009301034107016) (lf 6510321755) (lf 3342667) (lf 8560118009301034107016)) (node (lf 169328347856932) (lf 1062977070777794724) (lf 3219847) (lf 169328347856932)))) (node (node (node (lf 13221601413) (lf 100617327796375) (lf 136904835899561) (lf 98967321215016)) (node (lf 3691175943) (lf 6912925767) (lf 1007675) (lf 3691175943)) (node (lf 125905424130181) (lf 123709085573265) (lf 3195179) (lf 125905424130181)) (node (lf 11611185293) (lf 6510338127) (lf 3293535) (lf 11611185293))) (node (node (lf 11208417415) (lf 8254890043) (lf 7449927727) (lf 136353804124246)) (node (lf 18790744072) (lf 180324605132808) (lf 1153060609606779068) (lf 18790744072)) (node (lf 10846928735012546469894) (lf 1761367) (lf 3473719) (lf 10846928735012546469894)) (node (lf 16040583343) (lf 1585320401457348640) (lf 3539301) (lf 16040583343))) (node (node (lf 92368641532038) (lf 8389107757) (lf 2023603) (lf 92368641532038)) (node (lf 10403111055) (lf 7315628109) (lf 3260675) (lf 10403111055)) (node (lf 1333091880732508196) (lf 136904298930391) (lf 3342663) (lf 1333091880732508196)) (node (lf 11289668611578937106450) (lf 15436906723) (lf 3482023) (lf 11289668611578937106450))) (node (node (lf 7674638256168252833928) (lf 175925887369248) (lf 3080313) (lf 7674638256168252833928)) (node (lf 15100813457) (lf 7449862223) (lf 3162395) (lf 15100813457)) (node (lf 163831125229612) (lf 8389402717) (lf 3424597) (lf 163831125229612)) (node (lf 101716973625493) (lf 1612349146651181094) (lf 3441021) (lf 101716973625493))))) (node (node (node (node (lf 1204359) (lf 846777897163456660) (lf 131407143526567) (lf 3408255)) (node (lf 14161191059) (lf 565253) (lf 141303956185273) (lf 14161191059)) (node (lf 55528894308389) (lf 16040714439) (lf 3211559) (lf 55528894308389)) (node (lf 1417261) (lf 15101305051) (lf 3408215) (lf 1417261))) (node (node (lf 1543577607) (lf 9076626847213796245654) (lf 68726792429613) (lf 136351522422836)) (node (lf 10256777044238822162438) (lf 127008023109831) (lf 1711436586065690716) (lf 10256777044238822162438)) (node (lf 810742502202318980) (lf 745555) (lf 3244337) (lf 810742502202318980)) (node (lf 1433647) (lf 15101321435) (lf 3490145) (lf 1433647))) (node (node (lf 2751537159) (lf 12819325083) (lf 16040706222) (lf 138553498501216)) (node (lf 10805797013) (lf 181425459019852) (lf 25636585566) (lf 10805797013)) (node (lf 100616656707719) (lf 1540282755446259734) (lf 3178813) (lf 100616656707719)) (node (lf 3288703017) (lf 141302345441441) (lf 3506535) (lf 3288703017))) (node (node (lf 9731956871) (lf 12685058221) (lf 1859763) (lf 9731956871)) (node (lf 999903581619568790) (lf 14832738501) (lf 3449251) (lf 999903581619568790)) (node (lf 97318121808009) (lf 8255152219) (lf 3490121) (lf 97318121808009)) (node (lf 12282388627) (lf 1603336999258325028) (lf 3408249) (lf 12282388627)))) (node (node (node (lf 4630585349) (lf 1396146124410372118) (lf 8781695141208057757862) (lf 100065222246416)) (node (lf 7748434236364146507923) (lf 6778560517) (lf 1153058410315055288) (lf 7748434236364146507923)) (node (lf 10773348923201055662084) (lf 8781650092566125265038) (lf 3375401) (lf 10773348923201055662084)) (node (lf 4094009381) (lf 16980386013) (lf 3539287) (lf 4094009381))) (node (node (lf 4765048839) (lf 136901614297269) (lf 139104127590573) (lf 126456051843126)) (node (lf 12282159239) (lf 117661570228358) (lf 141304224768237) (lf 12282159239)) (node (lf 30239724216359) (lf 14698602707) (lf 3391797) (lf 30239724216359)) (node (lf 11879702695) (lf 14967070935) (lf 3309923) (lf 11879702695))) (node (node (lf 73733) (lf 9224227824150620029082) (lf 811091) (lf 138553766936676)) (node (lf 14832607387) (lf 14631420108) (lf 141304157634784) (lf 14832607387)) (node (lf 127005338427527) (lf 118211661586583) (lf 3408193) (lf 127005338427527)) (node (lf 97318457409704) (lf 9445746397716005126304) (lf 3260781) (lf 97318457409704))) (node (node (lf 13892706439) (lf 12819325111) (lf 16712130775) (lf 13892706439)) (node (lf 1318945) (lf 8707854109071898083468) (lf 3277079) (lf 1318945)) (node (lf 8560081976655523119240) (lf 16846119067) (lf 3244363) (lf 8560081976655523119240)) (node (lf 33538661834789) (lf 1062977070778040484) (lf 3506553) (lf 33538661834789)))) (node (node (node (lf 11074084997) (lf 105015777091735) (lf 136904835916005) (lf 126453501706256)) (node (lf 1237015) (lf 1630279) (lf 8389615707) (lf 1237015)) (node (lf 125905692598437) (lf 53331750395921) (lf 3506473) (lf 125905692598437)) (node (lf 12685025453) (lf 6510338139) (lf 3342685) (lf 12685025453))) (node (node (lf 13355786375) (lf 136351858475176) (lf 138554371571884) (lf 123159664394326)) (node (lf 18790744086) (lf 5436383241) (lf 139105067180221) (lf 18790744086)) (node (lf 56627600613383) (lf 22817767506) (lf 3359031) (lf 56627600613383)) (node (lf 11745419407) (lf 53332690051105) (lf 3424613) (lf 11745419407))) (node (node (lf 92918464454791) (lf 68723570860085) (lf 2056439) (lf 2064508)) (node (lf 990895282853200012) (lf 7315529805) (lf 3195139) (lf 990895282853200012)) (node (lf 1384489) (lf 9076770979996205891734) (lf 3547567) (lf 1384489)) (node (lf 3557187603) (lf 6913040483) (lf 3285391) (lf 3557187603))) (node (node (lf 7674638247921714299016) (lf 21475328048) (lf 16577650871) (lf 7674638247921714299016)) (node (lf 1319057) (lf 7449747535) (lf 3473689) (lf 1319057)) (node (lf 385069) (lf 68725987057755) (lf 3178833) (lf 385069)) (node (lf 169328817643556) (lf 1892455) (lf 3375485) (lf 169328817643556)))) (node (node (node (lf 11074183301) (lf 135802505322663) (lf 128108541542568) (lf 117659019165736)) (node (lf 5838659591) (lf 5839052807) (lf 16980599003) (lf 5838659591)) (node (lf 99517413499013) (lf 123709085556881) (lf 3244331) (lf 99517413499013)) (node (lf 15906218149) (lf 6376087639) (lf 3318163) (lf 15906218149))) (node (node (lf 13355901063) (lf 11585104750433446281242) (lf 7449731119) (lf 125359358771296)) (node (lf 155037179535378) (lf 180325276237832) (lf 1139548160517701820) (lf 155037179535378)) (node (lf 10847144907794660253702) (lf 52232641372183) (lf 3506487) (lf 10847144907794660253702)) (node (lf 16040452239) (lf 1585320401457250336) (lf 3359079) (lf 16040452239))) (node (node (lf 92368641532036) (lf 11658900734477227950124) (lf 2056419) (lf 92368641532036)) (node (lf 12819062935) (lf 14027432133) (lf 3293443) (lf 12819062935)) (node (lf 1333088032240467976) (lf 15034163414) (lf 3375433) (lf 1333088032240467976)) (node (lf 12282405043) (lf 1876069) (lf 3359091) (lf 12282405043))) (node (node (lf 1812127763) (lf 1613893) (lf 3080313) (lf 1812127763)) (node (lf 1351717) (lf 14027448519) (lf 3326235) (lf 1351717)) (node (lf 1433773) (lf 68725987057741) (lf 3473749) (lf 1433773)) (node (lf 846777897163571364) (lf 1612345298024710182) (lf 3506557) (lf 846777897163571364))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8a232dc29d0681 0x1692110c22108ba 0x197627a82298bd6 0x99c103465f877a) (w 0x89208fc093023e 0x1254263466183be 0x199619283428cc7 0x16d2333c44b098d)) (q (w 0x74c0f946698bf6 0x19b630285848cd7 0x13c4337c6050a6d 0x74c05b820d0ce3) (w 0x19d62fd85f88ce7 0x19de023804d0001 0x19e622e84670819 0x83233dc66d09e1))) (q (q (w 0x182429f84c7089a 0x16242c684e709d2 0xeb41d382ce8cfb 0x1a0622983428cff) (w 0xcda341c1d30419 0x11cc1584685864a 0x180a343c35306aa 0x116c1ac46898c0a)) (q (w 0x180c264435386a6 0x18142f2435989da 0x1202345c47f0c06 0x1694346c4e70bd2) (w 0x161430285788d1f 0x1a4e2fd854e8d23 0x173a34ac5f50ad9 0x16822e7c5950bae)))) (q (q (q (w 0xefc34bc6030c0a 0x1a6e34883388d33 0x177e27685df08a9 0x1a762768603098d) (w 0x14b234fc5eb0a61 0x17ec2bd46a18cde 0x169a352c5a30d47 0x1a4c29745a78b52)) (q (w 0x1a9e24a84c28d27 0x7d2354c5eb0af9 0x1aae2c084e90a66 0x182a356c3ab06a9) (w 0x168c1e0460b89d2 0x1202357c57b09ca 0x15ec27286b18bce 0x1312359c3250672))) (q (q (w 0x18142a646b5892a 0x1a3634685508d6f 0x180c276854d04f5 0x1aee337854c8d73) (w 0x82a35ec45d0401 0x74c0fa46bf8a6e 0x14842cf85728d83 0x802361c17d058e)) (q (w 0x138c29146c583c6 0x17ec2f3452382fa 0x11441f346c78a5e 0x1b2e13584bc8d93) (w 0x14ba366c1950309 0x16a429946cf8bf6 0x1aac19c46d18b02 0x16e42ee857e8d57))))) (q (q (q (q (w 0x104a369c3e70672 0x80236ac14908ea 0x50c11046d784d6 0x1b5e0ef86d68db3) (w 0x132235bc6b70c05 0x1abc19d46b98d72 0x1b6e2d485808d5f 0x17a236ec2330919)) (q (w 0x179a2f4c5510bd6 0x18142df46df8d46 0x1b8624d84c68b7f 0x1b8e22d8469044d) (w 0xb3a372c44d098d 0x114c19c46e78712 0x1486290817c8dd3 0x14e2365c38f0d95))) (q (q (w 0x11dc11346eb89ca 0x1bbe0c181ea8ddb 0x17f235dc6bb04f1 0x17ac2fe469f8d3e) (w 0x13942a782788de3 0x74c379c1f30a5e 0x1bde24a84aa8deb 0x128a37cc4950951)) (q (w 0x17da37dc18306d6 0x1254255820b0cde 0x1bfe1c984c68dfb 0x82c04b844d0d0e) (w 0x13b429b86030422 0x1afa380c27b0a9a 0x1c0e29686bf89da 0x144235dc6bb0415)))) (q (q (q (w 0x17ac2a847058bf6 0x10da383c27d0a26 0xe6c1a0470985d2 0xb1c34a85d48e17) (w 0x17ac2c4470d8882 0x1c4607b80ea8e1f 0x1694389c5eb0ac5 0x18242f5853a8e2b)) (q (w 0x1c662f184d88e2f 0x10da38dc0010a3e 0x1c761f683f1033e 0x10dc0cc819f02e9) (w 0x1c8613481848e3f 0x1c82391c5eb0a25 0x1c642b7472184c6 0x80a38cc2c70002))) (q (q (w 0x17ec2b0472583be 0xe241b847278af6 0x10b41f74389818a 0x1cae250846a8e53) (w 0x1144105472d83d2 0x1cc60e9820a8e5f 0x996132826d0309 0x6921c8c3910dcd)) (q (w 0x41c1f346e7803e 0x39412382728e67 0x138c270424781d6 0x13860f1808e84e7) (w 0x5d41f881990e11 0x666119811b07de 0xf8a271c3b309a1 0x15ec2da8335089e)))))) (q (q (q (q (q (w 0x66c0c245b589ca 0x1984101820104de 0x244004473583be 0x1ce60f2846a8e6f) (w 0x163239dc66d0bed 0x1cfe29f873d8b52 0x1d060fc82130469 0x612362c0910d89)) (q (w 0x24c36b474383ca 0x139c30486628e8b 0x162619283410b12 0x11aa3a3c495094d) (w 0x96c35d4749893e 0x5823a5c1d301ea 0x1cfc10747078e0e 0x13b430186628e7f))) (q (q (w 0x16a42b3474d8b42 0x13ee27584fa8acf 0x15415f474f817a 0x1d4e236848c8ea3) (w 0xcd23aac2850675 0x1aa42fe4757850a 0x9fc253833b0d53 0x1d661f783f10846)) (q (w 0x17f4273857d0ea9 0x1d2e096874a8eb7 0x1604255844b066d 0x14cc27384e90bfa) (w 0x1d2c31245318a62 0x1606201846d0dba 0x1d64255875b0c59 0x5942c0849504b6)))) (q (q (q (w 0x5241be8409091a 0x11b420186dd0c4a 0x136c26c80008b03 0x139c2be83368e97) (w 0x12ac0f985fd08a6 0x1c142bd457d8a62 0x1c16142833b02be 0x15f232fc65f0179)) (q (w 0x12541be875b84b6 0x1d6e24a875a8ebb 0x24251836f011d 0x7e40fe812508d6) (w 0x12940a982350306 0x8bc312475f891a 0xd241a6875f0ec3 0x1d64245848d06be))) (q (q (w 0x100c02083b308da 0x1d742c0837d0812 0x154382475f892a 0x1d8e39382bc8e0b) (w 0x1d7c32587050c45 0x1c162c0837d025a 0x1d661be84950eb1 0x2f23afc2850579)) (q (w 0x154279876581ea 0xcec2bd84e50c46 0x3fc3ac864b050a 0xdf420484030e0a) (w 0x30c07345818b02 0x1d6602a82bc8e0b 0x42ea85f509ad 0x131404e839d0882))))) (q (q (q (q (w 0x129a2eac211098e 0x1d0c11242db85b6 0xa523b3c14d0e87 0x158c15c42958046) (w 0x1da61e085a509ce 0x144a3b5c1df03fd 0x11aa114c3c10452 0x6143b381e50492)) (q (w 0x13ac28c4513829a 0x150627585408a33 0x138a3b6c1450309 0x14d22c0c581094a) (w 0x1c6c0be44eb89d6 0x1c6e21184a68a6b 0x1c923b7c1210ed5 0x1c541e04771845e))) (q (q (w 0xc64114815a8ee7 0x3d402a86190392 0x113429881f282b7 0x147e28f817c8453) (w 0x612298c56f058d 0xae2130c26704c2 0x118c102456f850a 0x614198872c8eeb)) (q (w 0x1cb608e81170012 0x1dde29785fb09e5 0x13040fd819b024d 0xfb4011829305ce) (w 0x1d060b287408ef3 0xdcc170807702b5 0x19a42b0415b8982 0x192c142875907d2)))) (q (q (q (w 0x5c00d815b0846 0x1de20adc0ff0256 0x56c31142e1885a 0x12dc0c281b7035e) (w 0x56e250812d0866 0x4a60fd819b0251 0xb840ad83910982 0x1d04235849f059e)) (q (w 0xd242468165052e 0x1024201846d0916 0x15bc325415b854e 0xefc2d284e70ac6) (w 0x14640af42e181ea 0xb822b1c7590ad2 0xa5c14a82ef0622 0xb8637481f4852b))) (q (q (w 0x13942b7c52f0af6 0x189405e84f30ef3 0x9fc311877b80aa 0x6741c9829507da) (w 0x8bc10c81850d0e 0x10242018041029a 0xb3c07f816501ea 0x16c03b4295854e)) (q (w 0x16e01182df05d6 0x145c14285670571 0x6c03b815f0622 0xfb4095864b002e) (w 0x1c040e4861900b6 0x3fc07a80550c62 0x6dc0d78623052e 0xb3c14a815302fe))))))) (q (q (q (q (q (q (w 0x11ac258849f0942 0x1024201804108da 0x5943a08489054e 0x12fa02dc12d02b6) (w 0x8c1f681290722 0x16c23083310012 0xa9c20484030082 0x19a4288405b82ca)) (q (w 0xa140af83e90253 0x10b4311864b00aa 0x12bc235832f059e 0x5943a0805b0846) (w 0xa9c204812d08da 0xfb202dc15b01fe 0x7c100429584fe 0x66e0cd82008963))) (q (q (w 0x15432582850ac5 0x54c377846a8a23 0xfb40928513095e 0x11b400280230246) (w 0x1dec0cf82948247 0xa5607f8511024e 0x11ac25980910401 0x48c004829503c6)) (q (w 0xa5c31180f50a22 0x3fc2048041025a 0x12441a4834d02b6 0x48e201846d00b6) (w 0x44c0f1872b0309 0x1cc4375856e82b7 0x192c142815b0c4a 0x3fc09686310e5a)))) (q (q (q (w 0x1b020adc1450292 0x2214ac1d30e06 0x1024020846d02b6 0x18c414a862482b7) (w 0x5240ad8119052b 0x16c24883490246 0x100c096846d01fe 0x48e096829480b7)) (q (w 0x6ac19c844b0989 0x149408781cb050a 0x426984d50a02 0x2f413d800d00a6) (w 0x13c42a685790c12 0x27404c84ed09ce 0x19cc12c85370a76 0x55c0e986bb0416))) (q (q (w 0x48c096863101ea 0x7fa091c6250292 0x82c13c81d104a2 0x13b427385370aa2) (w 0x11aa0adc4f109ea 0x7340c284a103c2 0x11402981750c32 0xd2407a815b017a)) (q (w 0x48c11984910c62 0x52402d8409025a 0x48e2368403028a 0x56e0ff84b308d5) (w 0x7aa0bac5dd0ac9 0x1c9c19c408b8116 0x12ce372820a852b 0x134e27685370c06))))) (q (q (q (q (w 0xf0226ac22f0ed5 0x8bc33044e78cba 0x145e21783ee8a03 0x14ee32581070a21) (w 0xb3c39486230c4a 0x84c235849f0ac7 0x15960968297045e 0x41c31281df02b5)) (q (w 0x144c28b864b0a22 0xa5c2b2848d0c46 0x1024201812d08da 0x8bc2b1415b854e) (w 0xa5c19783490922 0x12bc1f7853a8693 0x84c311862508d6 0x4b42458491045e))) (q (q (w 0x14441a6815a8a23 0x4b423682970692 0x56e15384090806 0x76c19c82870ba9) (w 0x15ec105844d08a6 0x13b427285370c06 0x3d405e84f109e6 0xfdc31180550c62)) (q (w 0x1040a981a7025a 0x16e02d812302b6 0x48e10886710175 0xce40adc6a309e5) (w 0x102602a815e8693 0x16e2c0805b0cad 0x1634274853f0421 0x1452274c0a1068a)))) (q (q (q (w 0x13de27b85118bba 0xd12289c0550179 0x182c26145158cf6 0x1cfc1a245378b1a) (w 0x158e27581f48a77 0x153c27285f90ded 0x27405d456584f2 0x136433b80010adf)) (q (w 0xadc1df44d989b6 0x15e42d080bd0672 0x1c2c2c284ed09e2 0x3d414b83250736) (w 0x13b606282ce89b7 0x154427ac5eb09e9 0x160613d80b70af7 0x16e02d84db0c75))) (q (q (w 0x57a26dc0550175 0x18c03c45d5820e 0x7cc22684aa8c07 0x1396272852f0bf2) (w 0x175227ec5f309f9 0x304047452f80aa 0x934125846a8bab 0xb1c34a8598849b)) (q (w 0x17e60e4827c8b33 0x13b2305c22f0919 0x19fc07580e70612 0x19fe17483ee8cef) (w 0x16ca343c2ff0795 0x13dc05e46058c0a 0xa9c1af469582c2 0x105c1ed84108d77)))))) (q (q (q (q (q (w 0x1bc42db46eb88da 0x1bc61d483508ddf 0x12c60ef84b109a9 0x1c0619783a506a1) (w 0x11dc056833106ad 0xfc02082268e07 0x1c9e18384468e17 0x1cae21d843d0d85)) (q (w 0x1312396c3db0819 0x1cfe2e185eb0c12 0xa7434286910689 0x171c1ff4691864a) (w 0x14ec2c684510b52 0x17ac2db453b868a 0x16de2d485ba8b1b 0xf4a2ddc5dd0b89))) (q (q (w 0x1bbc25645c5871a 0x17742dc43e987d2 0x11b420b8490895b 0x171e0a682228b73) (w 0x11ec1a1866d0bc9 0x30c12745dd864a 0x1d0634586628ddf 0x1dee00a8017040d)) (q (w 0xc9423d86df066d 0x1df614e863a8dbf 0xd141f386050b09 0x16161eb829d050a) (w 0x1042302c1b10d99 0x119c0ff46cd806e 0x1e0623382028eff 0x89a139c2730001)))) (q (q (q (w 0x1ac075478382a2 0x1e1e09282028f0b 0x77c33081b5044d 0x115c2508185036b) (w 0x1e2e1eb83fc8f13 0x80a3c6c4750cc1 0xa5415e419b8336 0x1e460e486188f1f)) (q (w 0x3aa2aac5570aa9 0x155e1388221036e 0x1cd20e7c195039d 0x16dc27c4735836a) (w 0xd401c80728b6f 0x14ee192853a8f27 0x4aa2e1c5eb0b85 0x14022f5c01b033a))) (q (q (w 0x92c045450188e2 0x92e238860a8117 0x1d9a258c22f0961 0x3e433b460b88ea) (w 0x137e26f80008cef 0x226bc4d70001 0x146c0be400189ba 0x5f628e817c89bb)) (q (w 0x8fa0eec52b03b9 0x151411f451b8a86 0x14762b582c6847f 0xb1a295c56d058d) (w 0x15cc16345438ae2 0xb1e2ba82c68a8b 0xf622b5c5ad07b1 0x16bc1ec456d8b62))))) (q (q (q (q (w 0x11562f0845487b3 0x115228dc5fb0a35 0x16a427c44558bf6 0x13762f984dc89f3) (w 0x135a28ec5f30a39 0x17d40be44d78bea 0x14ae2fa852a82fb 0x1422281c5e30a05)) (q (w 0x178c2ac45098bc6 0x15ae2f1856a8ab3 0x22adc5d70ab5 0x175c2a140018bae) (w 0x15c62cf859c8a87 0x151226fc59f09bd 0x152c27f45458b3e 0x14362a5850c89ff))) (q (q (w 0x6622a5c60b0441 0x1a3413e4199883a 0x75c0ea853484fb 0x7dc0f981050ae7) (w 0x66c00b812a8aeb 0x11d4208459d8406 0x8322d4c1490b3f 0x16be30685ad8a82)) (q (w 0x16c623e86c703e5 0x175e23f85e904f1 0xd1c196829f0e95 0x46410143438686) (w 0x1b8c0a38008868f 0x178e33e86648bc3 0x1c622f4c01f03fd 0xcea2f9c329064e)))) (q (q (q (w 0x17ee05e85f582b6 0xcea305c7730581 0x1ba40f9468d8d46 0x15f2363c6cf0d46) (w 0x4dc29a42298452 0x67c09541378262 0x118c0ff8201003e 0x1d2a00fc4c1097a)) (q (w 0xe5c370457d8132 0x1fe03f80be8dc3 0x1e2a05fc46106ad 0x151c12f46e9826a) (w 0x3d413d454789ba 0xebc19783888ecf 0x2ac0474389893e 0x24406081e30662))) (q (q (w 0x29c00084ee8ee7 0x29e04c80b68003 0x13be026804704e5 0xef23cac0a7017a) (w 0xdd41cb86e10d2e 0x76404c820c8d2f 0x4cc097852304e6 0x58c0b081090206)) (q (w 0x1e660ed820c8f2f 0x13bc3cb479b8132 0x14442f644ef8f36 0x1a8c19c4485890a) (w 0xdd41cb83bc8a23 0x1a2433383368bdb 0xef42d185a10d46 0x1e76229820c8f2f)))))))) (q (q (q (q (q (q (q (w 0x2f23cfc4a10979 0x65409547a189ea 0xd5424986fe8257 0x1e8e09a83fe8dff) (w 0x58a3d2c4ef058d 0x146427747a780aa 0x113410544ef8a82 0x15414282c08f53)) (q (w 0x19c03180728f57 0x15f604e857c8f5b 0xf023d7c68909e1 0x126425547b186fa) (w 0x1ed60d584c48f67 0x81c10281df046d 0x14742e5842a8f6f 0x1ed23ddc18d0f73))) (q (q (w 0x15da3dec1a90f52 0x63421545778a3a 0x17c427d85128f7f 0x1f0e07a87c18906) (w 0x16d23e2c45107fd 0x1eca3e3c4250516 0x13405e47b384aa 0xbe417e83fa8f93)) (q (w 0x1f3627d85f08f97 0x1efa293c74b0a4d 0xf5c1f147bf85ae 0x1eee16e87ba8f9f) (w 0xf8a3e8c49d098d 0x1f3424147d385ba 0xefc17b84c28fab 0x8c00444c3873a)))) (q (q (q (w 0x15be023856e8faf 0x2da040c081066d 0x1f5405b47d989f2 0x121624281608fab) (w 0x1f6e05e84f702c5 0x130a3eec5670bdd 0xe4c1a947df8892 0xb4c16b85b48fc3)) (q (w 0x1f8614b87e08b6b 0x10a23f1c49d0989 0x11023f2c5450ba2 0x95413c45db8bb6) (w 0x70c0e385208fcf 0xefc38a82c08fd3 0x9ec3d085508e2b 0x1d363a683bc8f43))) (q (q (w 0x1eaa3f5c12f0d29 0x19341da874f0ad2 0x1d8c19a43b580aa 0xd541a98323052e) (w 0x2cc1da8363050a 0x15432683b30726 0x1f0c31e863308ee 0x1d3c30684c68c67)) (q (w 0x1c5418986c3093a 0x71c1bd8375050a 0x1e8402a864d0386 0x15432f476380aa) (w 0x1fbe3e886c28fdb 0x197a3f8c3270669 0x1f0c02a86330ec6 0x14c43cd84d88c67))))) (q (q (q (q (w 0xa24141854109f6 0x1541e0860b0b56 0x1a3427987948507 0xc54163864d050a) (w 0xe741cb83b50506 0xa1438a42838c9a 0x183427d8794876b 0x71c0e187ef058e)) (q (w 0x1e92305c37509b3 0x1b84391c66f0e46 0x9ec306854d0aa2 0xb54189860b0e9e) (w 0xa0c02a864d076a 0x15431982830cbe 0x4a40af42838f86 0x4a61eb813507ce))) (q (q (w 0xa0a1dac06100f1 0x19c43cd428381ea 0x18ce1be85fa8c17 0x3fc05e84f702bd) (w 0x4b40da82610ed6 0xfa227bc1df044e 0xfa6081825d084e 0x1512326c5410b91)) (q (w 0x1faa32fc39d072e 0xe5c298474f8386 0x182c05d4763873a 0x1fa2305c57d0e96) (w 0x157c27786890fc6 0x110415287590ad2 0x1d8c16385d90ab2 0x13be1cb839d0cbe)))) (q (q (q (w 0x1eaa2acc2850c65 0x19a40ba83e30f7e 0x76410585390a7a 0x42430585cd0a3e) (w 0x27414283d70252 0x1afc287453d8246 0x14f428f816103b2 0x4a4084860b0206)) (q (w 0x143e091809d050a 0x5ec0e1825f0e0d 0x40c30585490a1e 0x27414281290212) (w 0xc4c26c41298246 0xa141bd84ef0e2a 0x1544189872282f7 0x13bc13d87150a9a))) (q (q (w 0x1a5c2fd837b02f6 0x1a24262417b850a 0x12ce34484b284bf 0x18c411780b309ed) (w 0xa0e02a828308de 0x15640bd81350251 0x27409981228253 0x192c0f6874f0252)) (q (w 0xefa094c28300aa 0x10420bdc0bd0cba 0x4a2141c35b08ca 0x19bc106412981ea) (w 0x6e40a944d98a9a 0x812277c4110816 0x1a9419b44f784d6 0x17a4100450f877a)))))) (q (q (q (q (q (w 0x152604982048a7b 0x171a2acc3310011 0x4a431d45c784e2 0xc0618084468253) (w 0xa922aec55d0549 0xa9616082b90092 0x82a2f4c7cb077d 0x4ec107460b8272)) (q (w 0x148428f84df0afa 0xbdc17983fa8c67 0x88a2f4c5e90d4b 0x1a3c1de46bf8286) (w 0x1c1e12d84a88d1f 0x39c07281bb00e1 0x1ac2038c2cd074e 0x1e0a073c2850d1a))) (q (q (w 0x108c1fa41bb88ea 0x1b3601a86cc8d63 0x196a38ac42307c5 0x10bc25f47238cda) (w 0x102c02d840c8e9f 0x105c1ed83ec8f07 0x1ac0d780728f2b 0x105c1ed87828f4b)) (q (w 0x105c24647bf88da 0x27c13947eb88da 0xb1c1a187ef8136 0xa1436943438a62) (w 0x6bc0aa47f387ae 0x99e133876e8feb 0xd7405a83ab06a5 0x1dbe23881df0e16)))) (q (q (q (w 0x13121f2c3d707c9 0xcda3fbc4950d16 0xd121b4c36506d2 0x19bc2f247f98142) (w 0x11aa3fdc20d08fe 0x17d405b47fd87b6 0x1ffe07a80b68beb 0xf2a400c39b0cf9)) (q (w 0xea4343480381fa 0x11fc3ee82bc8d0f 0xd5e23983568fbb 0x163a402c24d0945) (w 0x132c36545ad8b5a 0x16f627585bc8d97 0x201e2ef852d03e5 0x122a356c35d0d59))) (q (q (w 0x202620b848b88da 0x202e1a8803f06a9 0x102c0a7830b088d 0x2c41ad480d8822) (w 0xd744068352901f 0x11bc1568411007a 0x204607c83cc901b 0xd6a3fdc44d0ff5)) (q (w 0xf6c1f848138552 0x205e0508682902b 0x124240cc38706e1 0x1a64264481b8836) (w 0x20760a581708d33 0x5c240fc32f06a9 0x11dc11548218292 0x209602082b09047))))) (q (q (q (q (w 0x49a413c149044d 0xab42ac419d833a 0x1566239835306aa 0xaba414c1b3088d) (w 0x20ae206840f08e6 0x49a39cc4750e71 0x6b409e482d8046 0x16a209ec3fb07fe)) (q (w 0x1d3c0c243fb87b6 0x1c86138826f0e42 0xfca2b9c57303e5 0x10641fd44318862) (w 0x1616192858487f7 0x1e8602881c90f41 0x1f3623f87cd0179 0x145a396c14d0e59))) (q (q (w 0x1c5c262482f8242 0x20c617482928e2f 0x10a425448338032 0x20de18382ae906b) (w 0x8c42484839881a 0x68c21a483b88e2 0x11d439642ed85da 0x1bbe0f286ee886b)) (q (w 0x1e0a396c0230525 0x11d42e3478388da 0x1ab623786ac8b8f 0x1f1a3fec46d0ff9) (w 0x3c43d047c78702 0x174001805e8f43 0x103c22c841280bb 0x103e16a85b480bf)))) (q (q (q (w 0xb1a209c22f0edd 0x1cca2dac37506f6 0xbb406c473387ae 0x1dbe08681f485db) (w 0x123623882310919 0x11aa368c6d103ed 0xba426043dd87ba 0xcb404d8344907b)) (q (w 0x16f41f3432d853a 0xd841e6483f83ea 0x2dc33d86649083 0x210e29381ca8cf7) (w 0xff211dc23b0415 0x21160d5872f8e5e 0xd12423c0a10171 0xb6c19a4849853a))) (q (q (w 0xb6e33a86a30702 0x9da425c38f097d 0x156226cc1d309b2 0x213600283ab0156) (w 0x1312427c0fb01c9 0xa3419c47fb8ff6 0xe7c1d086c2851b 0x214e0ea81f290a3)) (q (w 0x215618f831d059d 0x192c42bc41d1075 0x106c20e864890b3 0x217621d865090b7) (w 0x103242fc679044d 0x21861ed81490832 0x143a3cbc39b0f2d 0xae21cac39506ea))))))) (q (q (q (q (q (q (w 0x20f2287c3130532 0x41c0fa42e785ce 0x5cc00b816c907b 0x68c0d080d890c7) (w 0x156415883528347 0xe8414c834090cb 0x21a6116876a90cf 0x11cc0a582ad0821)) (q (w 0x11060d5844090d7 0x209a436c2810e31 0x17cc19c482788ea 0x1cb639683ee90df) (w 0x203a438c037055d 0x16dc1f1480f855a 0x21ce27d80b88b6f 0xfb20b0c13502c1))) (q (q (w 0x12ca416c3ef105a 0x12ce2f885e50a82 0xaba3cec79d0ff1 0x1b8c1aa487586ba) (w 0x38607080d490ef 0x21e612982590a45 0x4da349c69304ed 0xd7a09bc1d503ae)) (q (w 0x1f14105487b867a 0x16fc2f88541026a 0xa1439947c58bca 0x125c1bc84a68e67) (w 0x2cc371835a90fb 0x21fe07f81f68dc7 0x198c33e86810b5d 0x1aa43ab45af8142)))) (q (q (q (w 0x1a0608381f08cfb 0xce201dc03b0561 0xdf40734881850a 0x220e0ec820a81cf) (w 0x1fc2442c2850d8d 0xd023f8c28506f2 0xcae14e832b073e 0x2443c4dd0b95)) (q (w 0x15dc18d488983ae 0x15de04d80b88637 0x426084828f07cd 0x1d2c1cf83a10a61) (w 0x22361d082c69117 0x149a447c5f31101 0x149e0e5804f0092 0x1022000c0810001))) (q (q (w 0x4cc3a54081826a 0xfc15748918a3e 0x150c2ca83829127 0xf022cac2d90a87) (w 0x5f4283489586f6 0xc9416d417d827e 0x225e002829285b7 0x15d60fb81010ae9)) (q (w 0x1ee244cc2fb058d 0x11241fe47b98bda 0x1cc40ac81f087fb 0x15542a084eb04ee) (w 0x7c60f385d482b3 0x1756023809f0171 0xcd239bc0930e6d 0x177a145c28b0fa6))))) (q (q (q (q (w 0xbec35347d386ce 0x22761d083411137 0x220217cc2f91135 0x12042f386a3064a) (w 0x22363f7888c9137 0x2202213c4270951 0x6a40a0489f8d46 0x16d20a0c15f02c6)) (q (w 0xe643ea88a18fde 0x1a8c1928337076e 0x2e21ccc4810bce 0x228e3f78273008e) (w 0x772452c5910705 0x5042ef811102f2 0xd0c283850506ce 0x137c2b680550532))) (q (q (w 0x26c05087ef09ae 0xb643368341013e 0x14240e3851e8223 0x57c0a081630352) (w 0x1f44088800f0022 0x44604f80a10d12 0x1b0c2e584991069 0x12a20bcc3790a3a)) (q (w 0xbd416344998932 0x1d4619f87ef0ea2 0xe8428e81791149 0x2e20bcc275038e) (w 0x15b43e9483580aa 0x165c0ee829d0706 0x28416c87ef09be 0xc94143809f0136)))) (q (q (q (w 0x226c3e8874103da 0x1a8c19b83390d12 0x19b419283410bce 0x3d42ee84810bca) (w 0x13ec1a082b3017a 0xce42f2866d0be2 0x12042f386a3064a 0xce416c888c83bb)) (q (w 0x1a8c1b48325066e 0xa1c0ee84810bce 0x179c35183250672 0xacc05c41dd8902) (w 0x3c05e456d868a 0x17c427d8399076e 0x1a8c1928339066e 0x15b21ccc4810bce))) (q (q (w 0x19b42f884fb03ba 0x1a8c19283390bca 0xce20eec4810bce 0x15b619283b78ada) (w 0x1a241c18367098d 0x26c27d88a30b2e 0x1a8c19c833705b2 0x12042f285f10bce)) (q (w 0xd0a2cbc3250bba 0xd0414c859706f2 0xce416c85e50cda 0x179c3518325066e) (w 0xfe426445978902 0x1a2413a81f70222 0x14642f2866d0682 0xcdc2ee85f109d6)))))) (q (q (q (q (q (w 0x179c35183250672 0x1f240af81630902 0x165c147800f0022 0x146427d83250672) (w 0x12042f386a30be2 0x19b43a8856c8223 0xcdc19c82d906d2 0x1a8c2f78567064a)) (q (w 0x17942f884fb0bce 0x5e213ac1110902 0x4443e483690cea 0x13ec147833705b2) (w 0x440af81630352 0x179c35183250672 0x13424085f10a32 0xacc3b2411184ea))) (q (q (w 0xc941a0833902c7 0x179c35185f109f6 0xe6c24085e50cda 0x42c0fb41118222) (w 0xd9c44c417984b2 0xb643f784c70992 0x4437281f484eb 0x1a242f884eb04ea)) (q (w 0x1a8c30e83370672 0x19b419283410bce 0x7742ee84810bca 0x96c1c142758222) (w 0x1fbc2c8801103ee 0x15b41d082c70a3a 0x19b42f884eb09f6 0xcdc19c82d90bca)))) (q (q (q (w 0x187413a8369064a 0x12042f386a30222 0x58c1a041dd83ba 0x19b419c81dd0732) (w 0x179c2f284fb0d46 0x58e19284810be2 0x12620eec25d084d 0xa6438c427584aa)) (q (w 0x54420842b3850e 0xe6624984c686cf 0x7da0a0c5070281 0x150a080c10104b2) (w 0x131c264849b05f6 0x164414c851c884f 0xf6224cc2d90706 0xf6614c829d0a8a))) (q (q (w 0x14761c083790a61 0xaca2c8c03902a9 0x672159c281053e 0x7bc2ef419d8036) (w 0x165e051879883df 0xae22efc42f024d 0x64c214461d85aa 0x1d4605782208327)) (q (w 0x2052014c0290689 0x96429047658832 0xf5c1f3479984a6 0x1d9608d876487cf) (w 0x35403180c30309 0x21a2061c26501b2 0x9bc0c247d38236 0x44c434488d84e2))))) (q (q (q (q (w 0x19041fd863e90d3 0x10bc13684be8c83 0x1d460a387509133 0x176a44dc88d0db1) (w 0x6b4017813f0a1a 0xd143fd821107f2 0xa1c436402f864a 0x14ac14684d68a1b)) (q (w 0xfe40d6813f0a0e 0x1324259849b05f6 0x1a8c08884c70146 0xd0401686890bce) (w 0x11ec2f2866d064a 0x77c1a3402d8bba 0x6b60578008827f 0x13ec1db428d8152))) (q (q (w 0x179433686a30be2 0xbee23d85e7064a 0x1a8c192850d0671 0xe841cf847b0bce) (w 0xbee17d809f0136 0x1a243368111005d 0x17c42a083a10bca 0x984102402f88f6)) (q (w 0xbe050802e8223 0x1b621dbc4cd079d 0x46c40a44b384e2 0xfec39388608a0f) (w 0xbc016452b88ea 0x22343828184805b 0x1b663da8276805f 0x109a382c2fb0e81)))) (q (q (q (w 0x19b41a0868905b2 0xbec192847b0bca 0x109e35987050766 0xa7432083750685) (w 0xc941a08867052e 0x19b416c8287050a 0x1acc213847b0bca 0xdd4159434385f6)) (q (w 0x26c1a084270c56 0x12042f285dd0cda 0xbec19286b30686 0x43a0b1c1630dbe) (w 0xb40b1418f831e 0x98444686be805b 0x77c23882010336 0xbee054800882c7))) (q (q (w 0x44c35e888d0cc1 0xa342ab8261040e 0x20e42084343827e 0x1c9c20644278836) (w 0xd0a320c4110bbb 0x984070434381f2 0x982070c1b50cc2 0x38435e819b1136)) (q (w 0xeb41d382cf071a 0x3e409f8343051a 0xdf43cb40e183be 0x384322813f81ea) (w 0x38601686d70cb2 0x9c4446826110d1 0x51c14682210687 0x38404880930012))))))))) (q (q (q (q (q (q (q (q (w 0x24404981ac81c3 0x14020b1c0e102c6 0x189407081630686 0x16a40de872681c3) (w 0x119c110841b0cf2 0x1d4a0b1c471044e 0x45c28b41ad8836 0x8c411686268687)) (q (w 0x14e2070c02d01c2 0x196619286278a22 0x1992359c02d0ca9 0x1afe050839b1002) (w 0x13e436bc73d0ad9 0x1b7e29c853f0d46 0x1eb2382c1d1041a 0x10bc0c2475380ae))) (q (q (w 0x1eb60d880ea8f2f 0xfba33ec67d0955 0x20061f887fb9062 0x192642d881d0c91) (w 0x205626284390819 0xce42bc866d0ff1 0x19441928285053a 0x207632580e10c62)) (q (w 0x196605086590419 0x5c241cc6270419 0x2e41088045025a 0x160c27d85410142) (w 0x106c19282850672 0x207407086310d66 0x284382820290b7 0x9840d9805e8e0b)))) (q (q (q (w 0x19240ff816d006e 0x84439b81d1025a 0x28438286df041a 0xfdc20d885b0c5a) (w 0x18b635980e1103a 0x18c436984510cb1 0x3fc0708325050a 0x21cc2c7462d8c5a)) (q (w 0x18b6316864a8c93 0xfba32cc46d1035 0xf6c28381991066 0x1c220ccc11b083a) (w 0x81c1f883ef0342 0x141e08d841d0f02 0xfc41f780211061 0x5c402280b88e0b))) (q (q (w 0x13ec2dd83ff025a 0x2843fc858f0b16 0xc94328829d0c62 0x141c38283d50236) (w 0x6660cc811b083a 0x116422e87050405 0xd7c26581988a0f 0x46c28384910dba)) (q (w 0x38419e862d083a 0x44c0c240e18d66 0x984100820703c2 0x7860e687528333) (w 0x141e1c3838d059d 0x1952070c0e10c49 0x189401680e10466 0x162e149871c81c3))))) (q (q (q (q (w 0x132c2ddc38f1021 0xc9434d88488c5b 0x74c41c4709850a 0xe8414c85888ea7) (w 0x1d4e19287528b13 0x5e408686d90ae5 0x181c2c184eb03ee 0x15ce44283390a9e)) (q (w 0x27c3c0c0490171 0xa14442857309e6 0x96c408c495064a 0x1a8440b481b81c2) (w 0x58a350c6310cd6 0x7bc2bc481d8292 0x195a0f7c3390da6 0x1b7c40b48319036))) (q (q (w 0x20c432548338142 0x1c1c13f86b09063 0x1ac612d86750d8e 0x163c2c384eb10fe) (w 0x21242b5483984b6 0xe7c22a873d0a62 0x14e429f82810742 0xc9410687530bc6)) (q (w 0x7ca22ac49503a6 0xde4286456b89d6 0x160c30083390dee 0x29405185890ad6) (w 0x74c12d832508aa 0x1b6c2b640a387be 0x14b4299866d09f2 0x109e0a48426814b)))) (q (q (q (w 0x2c13981d7100d 0x2a405782c70012 0xd1414c829f07b2 0x125412d83df1072) (w 0xde41c08325012e 0xf66070841d0eb6 0xfbc17481a3086d 0x3fc1ed870507e2)) (q (w 0xdcc42481f70c5e 0x3e43ad8839014a 0x25c12d841d064a 0x38424a83d908aa) (w 0x1c1a0d1c09707be 0x9fc21183390d52 0x2e21ecc3f107de 0x4400686c709e6))) (q (q (w 0xa6414f81d70e32 0xde41a281f303ee 0x1d6c41c80a50702 0x38412d841d064a) (w 0x142409e40a5892a 0xe842e083d50a3a 0x45c1a086b107b2 0xcf4328802f0efa)) (q (w 0x20e41048157064a 0x155c29580e1092a 0x96c1148231083a 0x14b214cc09f01c2) (w 0xa64052425f84be 0x107441d83c70786 0x38412d86a0814b 0x20c40d180a50533)))))) (q (q (q (q (q (w 0x133c052c657099a 0xa7e39f878a8347 0x1d74052881b0c7d 0x1c2c00443d581c2) (w 0x25c1cd867a87b3 0x2941ea864701ea 0xa1434d865a88ab 0xe6c32984cf864a)) (q (w 0xf54323864f103a 0x11540d18231014a 0xcfe19f83fe88ab 0x115431a80a10ce5) (w 0xf5432380f501c2 0x21ec41d43d5814a 0x2940d183d5083a 0x18ac05180e08347))) (q (q (w 0x28e0d183d5014a 0x3821eac3330ff9 0x18d2051c0a30eba 0x28c32381a30d7e) (w 0xde436140a3814a 0x107424840a58702 0xf861f083388347 0x8aa1ffc8870851)) (q (w 0x11c4213445584e2 0x142620e848c884f 0x38412d88110c95 0xa6405186b30a12) (w 0x6b611881ac8147 0x1942051c0a30cad 0x165419b42998836 0x16b4332451d8672)))) (q (q (q (w 0x964087452b83a6 0xd12299c1f303ea 0x1cf419c83370932 0x83429c853f0d46) (w 0x15ca1a2c1d3064a 0x7be228844d03de 0x13cc2c380290171 0xa3c4504029813e)) (q (w 0xa3e1928339066e 0x168c3b788a10779 0xa3c2c186a309d6 0xe7c1a2428f81ea) (w 0xa3c0ba850e868b 0xa1419c81ef0afe 0xe6c33d809f064a 0x28429541ef81ea))) (q (q (w 0x12662658642851f 0x1442287c0a30d66 0x2841a245118b2a 0x14ae1cd850e868b) (w 0xcf40f7835f10b1 0xa3c318850f0996 0x28c35980e10a56 0xa64246862e83df)) (q (w 0xa6424686308a1f 0x14ae0f786b30533 0x212434885110b0d 0xf5c2994511864a) (w 0x1414285813d08a2 0x5d415e804f09be 0x15e42bf84eb0b7e 0x27c28683390b06))))) (q (q (q (q (w 0x14ac14e85110136 0x12940708157064a 0xd141cf83a10146 0x28e05184a501c2) (w 0x192a09ec28f0531 0xa1431881758a12 0xd042c386a30672 0x28c147813d053a)) (q (w 0x7bc35980e1064a 0x5d4267850e8147 0x1acc0f78631035a 0x38414780a30736) (w 0x19da051c0a30736 0xa1435540e1807e 0xbfc1e7413d820e 0x20dc2774175860a))) (q (q (w 0xabc0dc86ea835b 0x114436941ef888e 0x1924332413d827a 0x41c142813c851f) (w 0xa663248848827b 0x154147434580aa 0x146420444cf8736 0x14162f587748813)) (q (w 0x14261f685df07e1 0x217a01ec03d0821 0x1bbc0c2450b88ea 0x144635b86e48a1f) (w 0xd02295c003024d 0x19b401485771116 0x160c2bc86a309f6 0x22342a54029864a)))) (q (q (q (w 0x14407887da8a67 0x155e26f879880a3 0x143a2b5c4a10f2d 0x143e25f842f111a) (w 0x12ee25d845f1059 0x11e04f8047051d 0x2f4328872309e1 0xd7c07a80551012)) (q (w 0x5ea2b6c3b3067a 0x6b20bdc0f500aa 0x15ac26045738006 0x15b22b5c265097a) (w 0xc9409e864b0736 0x3840f7456d8c86 0x53421684430dd6 0x18c425d888d086a))) (q (q (w 0x15ac20b883302fe 0x3861c7833d0c96 0x14220f7c14d08a9 0x12ee00184558526) (w 0x15b4192813d01c1 0xc9409e864a81c3 0x14b41cf8722827b 0x164c34285750706)) (q (w 0x137c3a580290f32 0x27c04d8281050e 0x1540d382990f1e 0xc94328856b053a) (w 0xecc1c7813d094a 0xa6311856d01c2 0xc4c04d850d0691 0x133c0238395017a))))))) (q (q (q (q (q (q (w 0xe6c02a80f502f6 0xa42658643064a 0xbba014c6250c46 0x1444379404780ca) (w 0x4f623a81ee81c3 0x93c046836d0665 0x7ca046c1e50e72 0xa0a0f2c1d30d26)) (q (w 0x11dc37141ef88e6 0xa0e23b8876849f 0x1b1214cc1391089 0x3dc0f042ef84d6) (w 0xdb6132850e83c3 0x7a1cac055108d 0x140200fc26b071e 0x1d14133828d111a))) (q (q (w 0xfac260439b845e 0x133e135838f0ed6 0x2f4279889f0c95 0x190c02a832501ea) (w 0x7a1cdc6310736 0x132c125822f082e 0x133c20f401f8736 0x132c117824b003e)) (q (w 0xce200fc6310736 0x19b42cb87f90566 0x13c41cf86a30cde 0x2841ca828f09e6) (w 0x188c1928055003e 0x14c05e401f8052 0x28c00f402981e2 0x22343c2802e803f)))) (q (q (q (w 0x7e00f86b2805f 0x147a070c0e104f1 0xc741e7424b83b2 0x364282884a851f) (w 0xace135838f05da 0x151a123c7ad048d 0x119c11242ed838e 0x1e7c0c2439b88b2)) (q (w 0x94c0f944cf84d6 0x142632e80b68a0b 0x612287c0971069 0x215403a4511829a) (w 0x3aa06ec0c501ba 0x58a2b5c3ad00da 0x16a20b1c1490462 0x109e20d8427007e))) (q (q (w 0x6121a0c5370681 0x45441041b18362 0x2a40048217111a 0x3e406e4115815e) (w 0x75c0f940dd80c2 0x1dbc14486c88adb 0x17743754289821a 0x15de20d82348aeb)) (q (w 0x30a0a0c4d70281 0x4bc39840c381ee 0x1626033807489af 0x1a022c9c5230bb5) (w 0x11a411145958d26 0x16f40fb459788b6 0x1df4050853a8b5b 0x1e443d3453b826a))))) (q (q (q (q (w 0x17060e1827a8b7b 0xfb22edc29d0eb1 0x8aa2eec2e305be 0x3c430c45df815e) (w 0x14160ea85048bc7 0x14922efc1510bbd 0x1b4a26ec1cb09ba 0x41c142883f08a6)) (q (w 0x4be09788908a4b 0xa7a2f5c4230e0d 0x1040a9429f8272 0x1b5a315c40d0816) (w 0xc82317c4f90db6 0xf2416582cd01fa 0x22221e4c385079a 0x16c4013804f03a6))) (q (q (w 0x1f3a2d8c7d50f9a 0xff42624635850a 0xf3e1d583ce87fb 0x14461ed85110829) (w 0xf22327c2ff059d 0xeac2dd43c9874a 0x2fe22b80be8b77 0x13ec05e800f0675)) (q (w 0x194e2d186a30b56 0x197612e825510a1 0x4741f8801902dd 0xf6c20b840a82df) (w 0x118437f466588da 0x3c2f9467788ae 0x2f419d8337004e 0x2b40474027816e)))) (q (q (q (w 0x1ef2047c33103ce 0x105c1f840b78d16 0x152c0de850a8be7 0x17e22a5c17f029a) (w 0x6438f45f981e2 0x11342f583f48033 0x96c0fb81f301fe 0x19ee094861e8bd7)) (q (w 0x1a06292844f1101 0x40c1f2818d02b9 0x179c33485f10a32 0x57620b85748207) (w 0xe8a16cc2d90c39 0x19d437c43e58b32 0xae22bac47b0bce 0xfca15cc6a50536))) (q (q (w 0xbfc1584599885a 0x1876268848a85ff 0x18d20aec46d02b9 0x111a2c6c5fd0b1a) (w 0xc041db45fd8592 0x5d60ba82ae876f 0xba31ac7cb0a39 0xde4255402f8166)) (q (w 0x102c0dc84468d0b 0x56c440468b8822 0x202a348c325072a 0xdbc1674693874a) (w 0xdbe1ed82a708d6 0xc0e03e830300e5 0xd421d7c3af103d 0x1a6e239840b0616)))))) (q (q (q (q (q (w 0x1a86183830b06a5 0x1bc201ec03d09dd 0x207a352c473054e 0xf6c2f946a9874a) (w 0x1ac61d588648be7 0x1ade2e0865f0a41 0x4d43d4873f0dd1 0x1afe37485c90a82)) (q (w 0xc6618c84e70051 0xd342a587270a15 0x2c4055800889cf 0x170c397454b8ab2) (w 0x132c2dd45598a82 0xea364c35d0b77 0xba400c403b8612 0x6608e83ef07e2))) (q (q (w 0x1822369c1d9025d 0x1566262860d0ab2 0x1994206804102e9 0x5d6236841707b6) (w 0xd6a284c5090781 0x1d2a332c0b308ee 0xd6a36bc04f0092 0xba371c469043a)) (q (w 0xc4c1dd402f81ee 0x106443543bb873a 0xab41ab46e587b6 0x79c056822686af) (w 0x62c13d46e988ee 0x1bc60de84468ddf 0xd0e1ed84190685 0x7600e82eb0525)))) (q (q (q (w 0x65e12081970361 0x77c100821909c1 0xbae0de822a8363 0x138623a814d086a) (w 0x1c1ed88370b3d 0x85410046ff8662 0x200210ac1df0482 0xf6c046878d03f6)) (q (w 0x2241988461000a 0x85437f840c8113 0xf6c23a80870112 0x22605682ae810f) (w 0x167c206822b060e 0x21c2358249000e 0x23623a83db03be 0x1e340fec1fd0e09))) (q (q (w 0x92404681b10106 0x21c235824d0486 0x21e0ef83db08ea 0xfbc0d080910409) (w 0xf6c0a681850242 0x8aa046c08703be 0x77c04181b18de2 0x234206859f060e)) (q (w 0x812041c47507b6 0x68609083ef0342 0x6840c2808909c1 0x167c20683070106) (w 0x11d40038087011a 0x111a041c1df07b6 0x103401f82ab09c2 0x77c23a81510b3e))))) (q (q (q (q (w 0x21e041800907b6 0x21c092870509ed 0x612043c1df07b6 0x684102843704c6) (w 0xfc41f787050522 0x10d40a88009024a 0x77c1ed8475081a 0x1c140d040898106)) (q (w 0x2360ef83db0242 0xf6c0a887270b3d 0x68604180090112 0xfc41f78291086d) (w 0x21c1ed81a1024a 0x224c2cf4087811a 0x21c0a6844309c2 0x21e04481df07b6))) (q (q (w 0x22623e84090be1 0xd9a0d0c0550fb9 0x10da10ac475055a 0xa4410283ef04c6) (w 0xf6c00480210fae 0xfc409280088043 0x53404681850042 0x20c0ef84750822)) (q (w 0x861ed8087042a 0xcbc23584b7086d 0x1c141488205059e 0x2409283f107de) (w 0x20c0ef8475011a 0x8415383db042a 0x2440474021810e 0xab4004833106de)))) (q (q (q (w 0x128a041c47503be 0x21e1658249085a 0x3fc1c580470b79 0x21c33b83f306c6) (w 0x1464056849f059e 0x12042f286890be2 0xb2c04140478caa 0xafc18880470946)) (q (w 0x6842f7827f0ace 0x11ac12480550902 0x2405683311046 0xa5c0ef83db08ea) (w 0x188c15382ad0806 0x8420b86550832 0x1be41288548808f 0x9fc33a83f30846))) (q (q (w 0x195c23f81a10bce 0x49414b81df07b6 0x106431184170caa 0xcbc3a440838042) (w 0xb3c1488598810f 0x4940418087011b 0x77c1ed8475008e 0x4940464047854e)) (q (w 0x9604980248107 0x213a046c7370409 0x18ea0d0c0c5074e 0x8420b80470d66) (w 0x4841348204808f 0x14440a682ea8457 0x11c0ef8475030a 0x128c16684468483)))))))) (q (q (q (q (q (q (q (w 0x44607f81108487 0x10c2124c4750bbd 0x10e43fb42638242 0x11c1ed8475082a) (w 0x534088815e8557 0xaac02a81df025a 0x188c24085f10a32 0xeda088c0210832)) (q (w 0x54419b841506e6 0x24c33280090646 0x3d432183ab027a 0x44405980bd01de) (w 0x77c1ed847500aa 0x18ec32b8047082e 0x1a8c2f884fb005a 0x106431184810bce))) (q (q (w 0x201404741118042 0x11ac1ad836b0122 0x18ec08880ad0662 0x77c1ed8475005a) (w 0x6c420a408f808e 0x17c427d850e8223 0x23c32a413d8906 0x1952047c021082e)) (q (w 0x2320d8c021082e 0x236004812504d6 0xaae04781df016a 0x4f609e801f0c3d) (w 0x23c01084190556 0x2b409e42ab8362 0x23c01084190556 0x7c31d413d8362)))) (q (q (q (w 0x9a417382628557 0xf0c1d48241059e 0x11ac1ad83630942 0xaac04383310e06) (w 0x8420b8047027a 0x11d41ed81df011e 0x240a881108483 0x4f415580870106)) (q (w 0xf6c0ef808f008e 0x1472041c24108ea 0x129421c84c50936 0xd6c19183b305e2) (w 0x1a242f386a308ea 0x20c1d484830bca 0x11c047813d0556 0x54404641118362))) (q (q (w 0x11c088808d882a 0x11d41ed81df011e 0x1a8404641118482 0xaac041811106c6) (w 0x8420b8047027a 0x11d41ed81df011e 0x7c31e40218482 0x1c9c0c184a2808f)) (q (w 0x9dc0c684a88107 0x1b4419c408d84ba 0x44619284e8811f 0x1a4a09ec0fb0ad5) (w 0xa9c34d41b1865e 0x5761ed815c8483 0xc62028c1c900a1 0x46c3fd40f381e6))))) (q (q (q (q (w 0x2f20e4c3db0eca 0x2252131c7630dae 0x29c13942e7862a 0x29e05e804f0092) (w 0xbae1c7826b01b1 0x2e2188c2330cb1 0x234097404d809a 0x4be0ed81d9089a)) (q (w 0x111218cc36907c9 0xaa4075830f037a 0xea41e542a98162 0x4bc1084363863a) (w 0xbd4353412f841a 0x11941ab42f585ee 0xc941a242f7901a 0xc9414a85da868b))) (q (q (w 0x160c2288562852b 0xd5e08386810a4a 0xd1a1b3c2af0d15 0x20621a3c1df045a) (w 0xc2c54369818a 0xf6c34584ef0592 0xdbe117849086d7 0xcdc19383290a19)) (q (w 0x77c37643298676 0xde41c0831a876f 0x102607a87b087e7 0x1056337866d0f39) (w 0xb9a218c0f90b89 0x29c16344358b46 0x10d63e38434888b 0x12de189829b0ed1)))) (q (q (q (w 0x174c163842910f9 0x126c1b284c689c3 0x6a40d584008937 0x13a604e87808803) (w 0x127624e81d90a35 0x131438382fd0fc9 0x13ac34486010cc6 0x76c36944f78a5a)) (q (w 0x143e395859283b7 0x221b4c3a706d1 0x29419b4511815a 0xd40198220814b) (w 0x1c1c34f81f6866f 0x1476223862a8a37 0x152621b852582fe 0x20b20f5c1eb010d))) (q (q (w 0x10dc14983ef024a 0x53c15782c90e3a 0x18ac206840b02fe 0xfc075414f87b6) (w 0x1c9c3788875037e 0x105c0e44563860e 0x1b0c189817a8393 0x141407a85c10d6e)) (q (w 0x16ac08082e70bda 0x13e427d86cf0aa6 0x15407a80bd09e6 0x58e213816282f7) (w 0x162a213c4371059 0x1d7432b44378bfa 0xfec27381628ad7 0xf6c118814910ae)))))) (q (q (q (q (q (w 0x5ec31143fb882e 0x5ee010862507f6 0x18c210cc2190d41 0xcc43fe417b82f6) (w 0xf6c10a87d703ce 0xc1b341e7882e 0x1c740cf81270592 0xf6c23687950be6)) (q (w 0xd743214367882e 0x96c24a851a89cf 0x3fc21186250cae 0x146e2f980210f2a) (w 0xf26265835d0791 0x1e5421682cf0c86 0x184a28dc51b054e 0x1461ae862100a2))) (q (q (w 0x1dc02882190b71 0x73c3458301061a 0x146c208840b029a 0x6740cf8127002e) (w 0x11b43ca85f301fe 0x14620b802107b6 0x1de04386a909a1 0x128a043c291059d)) (q (w 0x11ac41681810932 0x24149833105d2 0x16e41098077010e 0x14401082151012) (w 0x102c153840d0166 0x139c1ed841708da 0x5fc39380be80ef 0xf6c1f7882d03ce)))) (q (q (q (w 0xb3a05fc021082e 0x1a8405f82e9075e 0x144059807709ce 0x146318817b08da) (w 0x11ac19980050b15 0x90c10982cd00ef 0x5fc0c0815d088e 0xf6c23684cb084e)) (q (w 0x202401084170b72 0x18dc00f84d0817f 0x2fe17480be824f 0x20b4011817f086d) (w 0x49c26580bf07de 0x8420b880907b6 0x2fe22687068047 0x17fc1f781f30846))) (q (q (w 0x160c36d80ff09d6 0x96c1928339011e 0x49e0108366811f 0x53600f84cb0c6d) (w 0x109c0c084a300ed 0x84c15782c9059a 0x8c206840b02a2 0x20242dc814d024e)) (q (w 0x8420b83db08da 0x1fac1e380ea8047 0x11ac109821d0436 0x140c083330946) (w 0xc241828293084e 0x21d41b382c9059a 0x10340a8840b0042 0xd7c1ed846d082e))))) (q (q (q (q (w 0xba41b340238046 0x1c9c0bf882d084e 0x23a03bc41707b6 0x1a2c164871d04fe) (w 0xf6c236802300ee 0x843128657082e 0x18ec318817b00a2 0xfec02882ab00a2)) (q (w 0xd340b140238c62 0x88c11084670b52 0x20ec0a4823108da 0x52412740518836) (w 0x6f439386f10616 0x35203bc23100a2 0x37c08a8009002a 0x119c41380af0152))) (q (q (w 0xf1c02881970462 0x106c246883b078a 0x1c9c2d4883b06be 0x1dc20d8051037a) (w 0x5cc01982fa80ef 0x209c0a4807710c6 0x6f439385a908ce 0x1de118841b00a2)) (q (w 0xf6400a801301a1 0x2a406f80db022a 0x106c1188051032e 0x218c17d401388da) (w 0x106c0a482310026 0x1b542858679007e 0x106c118814900ee 0xc7c1e940138c62)))) (q (q (q (w 0xd4c232803c802b 0xf615383a90d4a 0x7ca01fc25d0a45 0xd5c3254051817e) (w 0x6ea03bc6230c4a 0x12c43628009015e 0x8bc0ef85c704c2 0x18c4009802300ee)) (q (w 0x188c09486428027 0x1de09486248047 0x12ea002c00503d5 0x1c9c22384ef0592) (w 0x132c245408f87b6 0xf6c00c81c8817f 0x1a2440a40198836 0x1bdc37e85f7025a))) (q (q (w 0x7a43fe40db892a 0x76c10840df8942 0x74c0ac4115841a 0x70c2ca8428824f) (w 0x151438685d102ee 0x13141b282dd05fa 0x183437b84a90cc6 0x74c24a81270c02)) (q (w 0x110c047414d84b6 0x105c009820908da 0x54633f85f2811f 0x4ba0acc0c101d9) (w 0x13c42a0815d809a 0x10542c7854d0bee 0x58e19280a10ff2 0x17a026c04d0229))))))) (q (q (q (q (q (q (w 0x19ec31b405f855a 0xcf40948622822b 0xcf4011862482ef 0x189418884170047) (w 0x1d5c0ad80ba82f7 0xc941be864b01ea 0x154050801f0cae 0x2ec348863e8177)) (q (w 0x4c0bd81150c46 0x2ee20b86250622 0x45619283490729 0x1b7c2a985ff025d) (w 0xa1c00980a10c5e 0x7c0098657022a 0x4be348864a822b 0x1a9416782e30861))) (q (q (w 0x1b2c1c784c108c2 0x56e26583c904d6 0x186200ac0fd0029 0x19d40ae417b8f42) (w 0x15842aa854109f6 0xa5c04b82bd0ad2 0x1541d28701103e 0xc7c1d583ca82bb)) (q (w 0x60607e8363059e 0x160c2a084fb0099 0xc8c1a98335012e 0xfa435282a70752) (w 0x5740c083730a0e 0x56c32b849502f6 0x136009846d050a 0x192a0adc31f1005)))) (q (q (q (w 0x45420b863b009a 0xc4431180bb0c4a 0x15cc2c5404d8c4a 0x187205dc3db029e) (w 0x4ba08ac2ab009a 0x11b40b1829706d6 0xc4431180130412 0x45405f86570c4a)) (q (w 0x17ca05fc63b009a 0x18aa043c125010e 0xcc43fe86fb0106 0x21c004886503c6) (w 0x4c104803d0d52 0xf6c406846d0622 0x128c0c1862a822b 0x78c16587fd0106))) (q (q (w 0xdac1ed80090b16 0x4be23680130412 0x21c1f782cb0a91 0x4541a7812f024a) (w 0x13441b5803d101a 0x4c104846d07b6 0xc82043c48b0622 0x45627680d300c2)) (q (w 0x17406c81fb0049 0x4540ad82df05ca 0x141c39b80f90796 0x4c104803d0756) (w 0xc23684910622 0x21340588009004b 0xc4404381770c86 0x176312804d017e))))) (q (q (q (q (w 0xf417b80250d61 0x4c104848b09a2 0x13402e831108da 0x8a012c0bf0c4a) (w 0x122c26580bf0622 0x8e02680250c4a 0x98c16383130d31 0x1ada01ec697014e)) (q (w 0x1f8c2648767038e 0x13c427c86890aa6 0x26401e405d81ea 0xf607a805d09b6) (w 0x9e42e087e305d9 0x16842aa86890ece 0x10e401e82e70b56 0x8c25287bf01ea))) (q (q (w 0x132c32180250026 0x188c02680250916 0xf92011c6250622 0xf6c0a8402585fa) (w 0x20c1b5404d882e 0xccc02681f90ffa 0x6b400380bb0596 0x82420b83db0466)) (q (w 0x130202ec46d0026 0x1ca4216838b03f6 0x110c24f82ce8107 0xf52043c4cf097a) (w 0x7ec0438385096a 0xa4c2f9879503f2 0xc02e882f0106 0x4c10481ad000e)))) (q (q (q (w 0x8cc20b846d07b6 0x3e41c78174800f 0xd7c2448007029e 0x82420b82330046) (w 0x1e23686250026 0x641b58563029d 0x1fac26583c70786 0x824236835f000e)) (q (w 0x105c01186250026 0x8a003c02309ce 0x1f2429a401989ce 0x1f9c2e0879b0ade) (w 0x1762aa854109f6 0x4c34880a30c45 0xaac32b40838c76 0x1c041864a810f))) (q (q (w 0x98431240078032 0xecc43d80228033 0x157415d4083800e 0x13ec38980a70ade) (w 0xc5414085ab0b4a 0x10e401e82c305ce 0x188c09480550f7e 0x4c31283f701ea)) (q (w 0x17a01ec083000e 0x17e20d80090296 0x13c4041c39306b1 0x11401980bd03de) (w 0xce0a582ad02e6 0x11639b886b06bd 0x22051c26b09a1 0x21c426882ad05de)))))) (q (q (q (q (q (w 0x110c431841102e6 0x1140cc81450366 0x28e0518200808b 0x160418680970085) (w 0xcc0e081671052 0xd7c271826b03fe 0x101c20280a30e6e 0x8c21c804508ce)) (q (w 0x189436e82330766 0x3d401e841b08da 0x17c1af4033800e 0x8c31280930122) (w 0x119c05180070766 0x1c1d980330f06 0x11b431286dd0466 0xef2003c03d0836))) (q (q (w 0xc542d186d70ec6 0x17ec35786a30132 0x8e14287550bea 0x1e52002c00508a9) (w 0xce20b83db0e5a 0x1bac0b2852b02a5 0x4c10483070886 0x2201ec00703da)) (q (w 0x5bc1a6834b02b2 0x20a4378868b037e 0x1b943b681851056 0x105c1ed846d0686) (w 0x1416740438556 0x10b4292882c800b 0x8242368043000a 0xaac00381ed0026)))) (q (q (q (w 0x1472002c41707b6 0xf6c009820908da 0xdc2021c183082e 0x934345834b0722) (w 0x105c1ed846d065e 0x11615580050942 0x474004833101bd 0x1b9402282cf009a)) (q (w 0x1615580050086 0x17cc13f86270e61 0x1b941988009023a 0x4c375812d0646) (w 0xd7435d840b011e 0xaac20b83db08da 0x10e002800703da 0x3a429f80ef0fb1))) (q (q (w 0xd6c1228097041e 0x1284021824d0ffa 0x6e4185830d030a 0x1bac205842f025a) (w 0x1416486bb0066 0x74c23683db082e 0xaac1ae8013000e 0x2f43bb876e800b)) (q (w 0x10fc34c4033809e 0x1d8c298851f0626 0x8c019837b0afa 0x96412986970ce6) (w 0x192c0e980f50de6 0x4c00380050047 0x16155835d0c86 0x11b42458577091d))))) (q (q (w 0x1c0f680130412 0x94c3794033800a 0x83c13f86268087 0xc8c04b85f3025a) (w 0x904350803d0dd6 0x105c1ed81d3054e 0x4c10482350686 0x142dc800703da)) (q (w 0x1b04225825e807b 0x225c02680ff0d56 0x2421c81d304fe 0x1a2c02d882902de) (w 0x105c23687bf007a 0x82411a86e507b6 0x16e400381ed0026 0x45800a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,102762089255492298718887940),(2,139104932913369),(3,16711999540),(9,16711999542),(10,9445746396616225038481),(12,12685000756),(14,1613965),(15,2072663),(16,127008962437301),(17,125350835576885),(18,4095609582160590848076),(19,12545047028600928829472),(20,2293777),(22,991319),(23,999917327058567313),(25,140754468937959),(29,15436669071),(30,76473745645661322561118415),(31,1842040971165384750),(33,32439150198816),(34,76473745609631425090855009),(35,139104865665144),(40,14020912673431214325813),(45,1121523314164293729),(46,15975443348025415901216),(56,68010157747887788702957702),(59,1026874047126208553),(63,155037179535383),(64,1333122118241820708),(65,27717787758),(67,1753212),(68,66523205255204),(69,100067639189659),(70,1711543788650840109),(82,102763306722599961528483884),(83,224868918812704),(91,1396182408629723183),(97,1139531663681945745),(109,4990047236500343914805263549784114),(110,8301732974134400450693),(112,51681073471520),(115,68727597736033),(121,6510313489),(128,169328347815977),(129,13909308957866978517030),(132,1603336999258103813),(136,47833453879334),(138,66498631745681099364401285),(143,101167217877125),(145,247718872373968904),(147,1950091627691679785),(149,1026918033095172228),(155,31131795439656287464644612),(158,1013423728363749521),(159,8389402711),(160,6003845798770920023015486570676228),(166,563006032205750313),(173,8302034753247350726801),(176,10920936392637465042952),(183,70126147164344535259332741),(188,169331569106989),(190,30829748429675369062522886),(199,10773348932546904498180),(201,1639370194458083389),(203,12819341489),(205,828761849185280148),(208,1013430322749120654),(209,9187586560124268249257),(216,9076811514592278274183),(218,9076626847213997645974),(238,1711436586065633325),(240,95119098388615),(242,32989040255024),(248,945856537129287827),(254,8560320698773130354837),(272,855785096552431766),(276,68725651243061),(277,9335083925129450070164),(285,1396149423549374502),(287,15495814494059871223834),(291,8191174121176740053134),(292,1040435979809603719),(293,1783455692431409196),(306,16980091054),(307,1031425482020004013),(313,224851335888900),(314,208915598770235),(318,66524480405536),(321,67103352950426848959185046),(324,1603450798913003525),(325,13135613059886421262413),(326,12282159236),(327,77379554490089513927573649),(330,56630687858729),(332,13209264929289064030255),(335,4501501006575768625199),(338,99143944944950097314693188),(340,569519521387300352600585650311),(345,76472970819332340091977876),(348,13209345994085242626116),(355,224306412503116),(364,180326148710470),(365,1878069772278227021),(368,1531393202660483108),(371,193520556679200),(373,9335065910729732423820),(375,139100570427539),(378,210015110176847),(380,210015110160455),(383,126457864577158),(385,7637744768020833730696),(396,12544218367919296987212),(397,3542180230654153293840),(404,186923151376390),(405,188023401308247),(406,188023401275411),(411,855785096552194183),(415,108202661326193491427246103),(416,4501501001627026997318),(418,56630687637526),(419,824258248953725061),(425,999917878962077846),(427,6778429481),(436,137454054760658),(438,9335178527112722571438),(439,9187586561773535682741),(452,16980336855),(460,25637642334),(461,1022421581367271574),(474,7674638256168252850309),(475,7932928714644005372054),(477,193520556802127),(487,9445746396616157954208),(492,74356280539203979342659716),(494,9224480048822248685746),(496,1531279405287620645),(499,1603338098971279396),(505,4612118415124342620176),(510,1720571877619720230),(511,4021840609816753848364),(512,1612345296145489967),(516,193522435891280),(519,229254953050189),(521,9187491976833297457287),(522,1860034479557894166),(538,563005485268705312),(544,1648378493358686257),(546,10330582048129866457120),(578,544961945942671368),(588,141304224751712),(589,25636347995),(590,1878034033922203674),(598,3481957),(601,828762948495548566),(603,3800466178930859606048),(609,14094897806459651350560),(617,227055459819558),(618,1121499673590669476),(619,1396146124611772457),(620,270246217769156630),(622,2140043014223769698320),(623,222652312633348),(624,123324453689193129317072940),(626,1878069770264739893),(628,18790932487),(629,3547445),(634,3449113),(635,765084727711683930480359940140),(636,3514649),(637,3547417),(638,3186971),(639,3350811),(640,1121500773102297238),(641,3252517),(642,20670013493),(643,15101305038),(644,436899746758787094),(646,405366852047486982),(647,33551012259561783586832428),(648,968374535333134468),(649,18790817824),(650,1265559329550417942),(651,9335097462319832473764),(652,3547433),(655,217707194990636),(656,222105241501740),(659,14811038588914363713847305),(663,1333121018595975206),(664,217709342736460),(665,1040432681274671254),(667,188574432346206),(669,963826950945038377),(670,846777897163571333),(672,3547447),(673,4575224926977527496780),(674,222657145061452),(675,4575067281746565644332),(677,1040453574210543748),(682,3547457),(683,2250741493062791380996),(684,549499634591391782),(685,3285319),(690,68725651243040),(691,3514697),(693,16912228405),(694,169328817643539),(695,1261038134985228295),(696,3318111),(698,68727597793340),(701,2629913),(702,218256749289476),(706,463926292795129878),(708,7674566190327542120583),(710,209464213692517),(712,1035923583082487951),(715,950363987329343654),(718,68915560935102388437680265),(723,3514721),(726,196266852524068),(727,68725785681975),(728,544982837938790432),(730,224306882388046),(731,1265570875697807428),(732,1121523316177961144),(733,1139547610023657687),(735,3383655),(736,175925014896672),(737,3449191),(743,2990429),(746,153937466695687),(747,8120664096),(749,1477237308465381417),(750,1044961022799651021),(752,63777626210742464689619076),(753,1179681),(756,108211847827261846859669536),(757,114859317102700197466578997),(758,193520556793888),(761,1121523316177797284),(764,175925887311889),(769,7674638263316085088398),(770,105015844151461),(773,1396172513025081391),(790,1139547610023706840),(793,6287802010311564371225781291073540),(794,7261944474814512949098282364911698),(800,9076843046387410387110),(804,23018520584),(806,2941239),(807,119860794851527),(809,194069976580101),(813,1540287703718486098),(814,4612113908225844682798),(815,222657614962764),(816,9076653869361651949718),(817,25636610142),(818,999917328870719671),(819,25636356179),(820,3416421),(821,169328817659957),(823,3383607),(824,2547993),(826,3416445),(830,4612235513113438994492),(833,170427993726998),(834,1711436586065551420),(835,68010194893611054185111712),(836,3383679),(837,9076843046387410649286),(838,27985150020),(839,544988887534764064),(842,216195324652552200),(843,6510305312),(844,495449291633590304),(846,27716960350),(849,3416405),(852,9076811514592278274198),(853,369332556396904484),(854,1121520016703504534),(855,436899746759082016),(857,2031703),(858,25636610158),(860,60479448154144),(862,1112492474403037332),(863,495452590638030889),(864,169328482099236),(865,3320765255823988736044),(866,103366442524819),(867,229252738285621),(868,139104932864215),(870,9076843046387410083975),(871,3416373),(875,26642366473),(876,1720550987703746607),(880,25636380763),(881,74357129229051205103542439),(882,1040457422433755271),(883,71333560125763488272449669),(884,968375087236694163),(887,175925954453536),(889,32988906012704),(890,32989040255008),(891,208915598639164),(896,9076811514592278274246),(898,1044961022799282325),(899,1711436586065690677),(900,56631627538454),(902,4095636601008770613294),(903,3449175),(904,999903580948406414),(905,3449161),(906,1603411766250586180),(907,20871856238),(909,1711498158918287452),(912,76473782494107423842164917),(914,828762948898160788),(917,4095641104608263618604),(920,170427993727014),(921,1603338098971156521),(922,9076626847213997441172),(923,12147925126),(925,3121495),(928,8389599326),(929,74355948497810652302508182),(930,1139511873076895877),(931,208915598770268),(933,218254266122244),(934,563003286044246048),(935,9335178527112722612397),(936,855785096552456327),(938,22817841244),(941,8389361717),(942,8389402677),(943,180326685523976),(944,136901614297140),(945,217709812637772),(947,21475631152),(949,846777897297813668),(951,1387164214124494853),(952,1121496924677243028),(953,14429888659),(956,229252738228260),(957,846777897163235461),(958,14362140743),(959,1022420481855627428),(963,8449437547608159715461),(964,76473819184913246393303190),(966,8523251547150365401238),(968,9664077865),(969,6494006103054195196039),(970,1121526065091354820),(972,222105442885678),(973,20804198419),(977,13208332681418425950249),(978,6457112614906776092808),(979,162730942472228),(981,180326685605929),(983,3137817),(985,208915598639163),(986,210014908588079),(987,9150431836806961201300),(988,871547268379142867151990652960),(989,4575283473772683313201),(990,1720545485649223727),(991,1121527164602982497),(992,8120508448),(993,8120967209),(994,1697913689065578537),(995,229256563826765),(996,153934379614213),(998,8120434696),(999,1603340847884836932),(1000,25636356155),(1001,1031427681043259561),(1002,8120434710),(1007,14094897793815267631136),(1008,972895727079120967),(1009,25636487227),(1010,4021840617514677665836),(1011,175930249535520),(1012,222105241526313),(1014,436900847075794976),(1015,224855966539780),(1016,186925366157403),(1017,56631627497508),(1018,1035925232349929606),(1019,8389599342),(1022,9224493560170953719986),(1023,18791276566),(1028,1153058409308528856),(1031,9076838537839242788999),(1033,74357129229057803783684231),(1035,170430141227061),(1041,7932955736241568268438),(1042,126457663250599),(1044,16040706225),(1054,1387164214124494889),(1056,77380403053828803833544864),(1057,121332028120386467543837097988),(1060,1540287703248683030),(1061,1139548160517742780),(1064,3505273228957730586668),(1065,169328817692725),(1066,123709689569425),(1070,15435948111),(1079,12544137292679435304964),(1084,224854221955118),(1088,22817841234),(1089,170428262178854),(1090,229254952878133),(1094,12819292332),(1095,12544240876570913325060),(1100,1139548160047939757),(1102,14094852772111974023247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2678354,get4 s2678354 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2678354 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x22c296808306e1 0x3fc16787fd0d82 0x17cc21684b9095e 0x2419880450f2a) (w 0x1a2c414805b02de 0xf6c23686e5007a 0x8d420b87bf0872 0x7b400982091012)) (q (w 0x1600285b9000e 0x4b40be81a70c81 0x1431d403d87ee 0x112c34e4005803e) (w 0x152c355852d0726 0x74c005810d0ede 0x1c01180128017 0x12640194005800a))) (q (q (w 0x1c5c3414005800a 0x1432b4023892a 0xcc3ae80068067 0x2c04e8842808b) (w 0x1a0c3cd87bd03ba 0x19bc3448601050a 0x13ac078864b029a 0x19ac37981e50a5a)) (q (w 0x96c24a81d307ee 0x1c00286570026 0x232005c64306ba 0x13ac27b854f0c02) (w 0x19ac1c083790d9e 0x96c06d849504b6 0x195c00981d308da 0xf6c1ef8007000a)))) (q (q (q (w 0x18ec022800b082e 0x1c1c16e86f6800b 0xe840d586750e1a 0x16bc0118539073e) (w 0x28412d84d9102e 0x4c00383f7092a 0x1892002c0050066 0x9fc2f540078466)) (q (w 0x2ac1aa400b8d8e 0x11bc38040138662 0xce29e86248047 0x114422783e103e9) (w 0x179c35185f109d6 0x1cc01b82fe808b 0xde01d80630c06 0x3aa026c5010c49))) (q (q (w 0x91a02dc0ed018e 0x44c312405f80ce 0x20e0ff862480e7 0x1892045c2030c49) (w 0x1984312408f823e 0x2ae10086248147 0x189205dc2050c49 0x7b404a40bf840e)) (q (w 0x24e0498624812b 0x1892048c0910c49 0x8b431240c78232 0x37e0ef862481b7) (w 0x1892076c11b0c49 0x494312410d8242 0x4660f682388227 0x189208dc26b0c49))))) (q (q (q (q (w 0x1dac312411d84d2 0x48626a8624823f 0x1892092c7350c49 0x1dc431241298e8a) (w 0x5163bd8624825f 0x18920a5c19b0c49 0x1e1c312414d836a 0x5463bf8624829f)) (q (w 0x18920a9c7730c49 0x1edc31241598b3a 0x58e209862482bb 0x18920b2c2670c49) (w 0x1c9431241678e42 0x5ce3c4862482df 0x18920bac78d0c49 0x1f4c31241778d8a))) (q (q (w 0x5f635e862482f7 0x18920c0c2b30c49 0x8ac312418385de 0x66639b8624830b) (w 0x1892010c0210c49 0xedc312419b85d6 0x67e1a38624833b 0x18920d3c36f0c49)) (q (w 0x3417041ab83fa 0x94331400d801e 0xafa007c495098a 0x1ea012c2f505f2) (w 0x6407e81af036e 0xfe12a803e835b 0x146367867500a1 0x1e8a060c0c10011)))) (q (q (q (w 0x6ce2df820b08a2 0x10a20dac01f0cad 0x96c255870705ba 0x6e626186c2836f) (w 0xf9a0ddc1350ab1 0x1f9c0dc41bd895a 0x9f41bf8377031a 0x1bdc38380f50db2)) (q (w 0x17c42aa849504b6 0x17bc2d385e50d12 0x11c40d3418d88fe 0x19d412d800a834f) (w 0x18404980d88017 0x179c275800a81b3 0x3fc170400b8be2 0x6e61f683ef04fe))) (q (q (w 0xd7401181b10561 0x1bbc2eb402388de 0xffc17e87e28363 0xb3401141bf8fca) (w 0x2b41ad4023800a 0x1a0a0e4c4770662 0x9a0e7c7310056 0x12fa013c33b05a6)) (q (w 0x76e24984490e2a 0x77e16082f30ebd 0x15fa0f1c3ad051d 0x6f63aa8285037a) (w 0x640bb80330011 0x36c3a880df0966 0xa34049819e83cf 0x5ec311419f83ce)))))) (q (q (q (q (q (w 0x79e24b868482f7 0x120201cc03900b5 0x3b4311405b8f8a 0x7a632687a281db) (w 0x188a0d1c1a30c45 0x21e413c417182e2 0x1a2400741eb8b82 0x7be035859083db)) (q (w 0x16220f9c4710249 0x38c16780c9063e 0xda410f8035027a 0xd6033845b08ae) (w 0x11dc064c02d0c75 0x51406e80d081c7 0x3fc04440d180c2 0x19942f0811f0c46))) (q (q (w 0x223400c808f07b2 0x674051814d025a 0x32405983ab02a6 0x184a044c0df01c6) (w 0x3d432140dd81ea 0x18143c940898112 0x6403180090242 0x223413780930122)) (q (w 0x1340f98227029a 0x3d406f864508e2 0x3c406e808901de 0x5c3d2822281c7) (w 0x22c030888d0032 0x11c4049814b0156 0x38c07a8645051a 0x3bc06f80f101ba)))) (q (q (q (w 0x141c08a40178112 0x24c1da831d063e 0x6bc045c00900d6 0x1d2055c0a9015e) (w 0x24c0a7806102b2 0xda41468855033e 0x2ac111859708ae 0x18606f827100d6)) (q (w 0x64004809301a1 0x5c03080a9015e 0x3fc2c2406181de 0x24c0a7812f0c2a) (w 0x1430880090c2e 0x186c05980af0152 0x37c04b806101e2 0xc943f940618112))) (q (q (w 0x185407f81630c22 0x640b280090242 0x53444680930122 0x11c402681f30c2e) (w 0x224078861b000a 0x22035c061002e 0x223400c808f02ee 0x7c4045407584e2)) (q (w 0x67c22d81550fea 0x1d405181750442 0x6b40be40758332 0x28c1108337006a) (w 0x180c0958082806b 0x223400c816503c2 0x68442a803504e2 0x1ac03a800300ce))))) (q (q (q (q (w 0x3bc06f801700c2 0x5e16283a28007 0x2cc41181ef01d5 0x117c21081aa8033) (w 0x6143b080db02ce 0xd601080df111a 0xc9c0ef840f0635 0x192c44082850f56)) (q (w 0x1a8c2b38055006a 0x195423f85e70bde 0xc06d86230ec2 0xd61c780f501e2) (w 0x18ec30c83ab0031 0xe44114019803e 0x11a01cc0af0756 0x6040cc80390192))) (q (q (w 0x108428b403981be 0xdb4010810d08be 0x3bc0bf80350072 0xe3c001876101b6) (w 0x37c1248018806b 0x6c0604019911a 0x6640cd815d01aa 0xd400c838f0236)) (q (w 0xc3b080db01de 0x18c069401981e2 0x240388093005e 0x54c0598387018a) (w 0x85c072401b8756 0x19c00d403581d2 0x3141d38841006a 0xf3c1b0401b8ec2)))) (q (q (q (w 0x6c1678015063e 0x57200ac7610a0e 0xd8403c802f032a 0xf4406780cd0196) (w 0x1b40f1831d006a 0x36c0778015075a 0xc3b08019099a 0x3d432180f10c32)) (q (w 0x5622e86e28007 0x6d200cc38d02b5 0x10f414f401b85b6 0xe612d8050806b) (w 0x1b62023c37d07e5 0x1bc1544051892a 0x19e0e6862280c3 0x188a035c0730c45))) (q (q (w 0x1064311406f883a 0x1ce118862280e3 0x188a03ac1690c45 0x15c311405980b2) (w 0x226063862280af 0x188a045c0db0c45 0x50c311409182d6 0x28e0a486228127)) (q (w 0x188a054c1170c45 0x1c31140ab828e 0x2be0b68622800f 0x8da060c15702a9) (w 0x55c21040c582ae 0x3260ab841e818f 0xfc2065c1570231 0x3c413c40cd81da))))))) (q (q (q (q (q (q (w 0x3463da84dc819f 0x34e18c83810651 0x356055828d0441 0xc603e803100f1) (w 0x75c09b802b0281 0x41c41e82890172 0x179c33484eb09f6 0x17c428c852f00aa)) (q (w 0x1e60eb81f48057 0x36e08385ad0e65 0x1b0206ec0ed02dd 0x95c42940118022) (w 0x39644187e881c7 0x1752074c43d0d69 0x3ae04f82a30a2a 0x692077c13b0651))) (q (q (w 0x41e054806300ce 0x2a621780a907dd 0x672035c06b023d 0x2d604580ab016a) (w 0x1ae045811d00d5 0x1732086c879058d 0xb3a087c10f0a06 0xc403d806500d2)) (q (w 0x6da034c8550063 0x10bc083407b821e 0xfd413f833a820f 0x1f208ac423021f) (w 0x1f607b806300ce 0xffa08bc1510e09 0x46625584a90702 0x47626f80990ffd)))) (q (q (q (w 0x204a08fc25b024d 0x14c29341218162 0x15c02c800880a7 0x1b5c0c7807880af) (w 0xe743b1888f0a06 0x21ba006c049001a 0x1661df8313056e 0x13ac19e800d0b61)) (q (w 0x169c17385e70d46 0x1f3424185f10bde 0x1f34027804900b2 0x169c2f386a305ce) (w 0x13e07a84830bde 0xe2416783b1005d 0x199202cc42d085e 0xe4c13880c10082))) (q (q (w 0x118c1cc8225044e 0x16d2020c47708c2 0x7ac163407983d6 0x3061cb83150772) (w 0x135c09381cf0aad 0x75402141278a82 0x21437380948087 0x994061843301ae)) (q (w 0x19407b8271111a 0x2f415a840080cb 0x182436184fb0b86 0x1ae426483130c1a) (w 0x38412c872b0d32 0xc0a042c0f50086 0xdc16781c900ae 0x186407b806500c6))))) (q (q (q (q (w 0x22340c386c3038a 0x1862031c1c10712 0xec3cc8711038a 0x8840e880150de6) (w 0x2cc23b8063044a 0x15b436b40158086 0x1a8c27a80bd001a 0x1d9c2a785510d9e)) (q (w 0xe7432f8763002a 0x3d432880850726 0xdcc32a8073000a 0x182a006c37b06ea) (w 0x16d43cc80a70ce2 0x21437a839d0cbe 0x74c1bd837501ea 0x18c432a80050ca2))) (q (q (w 0x10ec34c400d801a 0x17a200ac39d0626 0x16ac2e4860d0fbe 0x341be86568077) (w 0x10e4468742801b 0x18e32a80050ca1 0x13ec2a9803b00f1 0x3d428980f509f2)) (q (w 0x41a006c063001a 0x34321403b84da 0x19621682ce80c7 0x17e203cc6c900c5) (w 0x1ea042c0290af6 0x7b4296407b850e 0xa0c24385dc812b 0x119434388250c9e)))) (q (q (q (w 0x2cc35686a906a6 0xf2c1e6846f000a 0x183a061c3ab06ba 0x21543c881e5010a) (w 0xf2c12d80c30046 0x1942042c3ab06ba 0x192a061c25b01b6 0x1407c80c3010a)) (q (w 0x18c03c865706e6 0xd4c3438824810b 0x1403980b30506 0x19aa061c35d0756) (w 0xcf412d8631012a 0x18c04280f90186 0x1e432b83790702 0x10a006c00d06e6))) (q (q (w 0xe6c11080a90126 0x3600686548087 0x1f401b81c900ad 0x203a01bc02f00ce) (w 0x2ac113406388e6 0x194c351800080cf 0xc5408640018b46 0x9ec1e083bb0352)) (q (w 0x16ac39886e104f2 0x13ec33786890aa6 0x1e607a84f109f2 0x1f3a017c3ab005d) (w 0x12b42d183150f72 0x15fc35186af096e 0x6f43aa82850216 0x1cc400a80ee80fb)))))) (q (q (q (q (q (w 0x10e4468042810b 0x21405e80490001 0x168c2a084fb0d46 0x3d428483c10b56) (w 0x29c34b82c68003 0x10a024c0f500f2 0x12431880730166 0xec00083150626)) (q (w 0x3cc325861900de 0xcf432880f500fa 0x19542378005001a 0xd743218043894a) (w 0x1ce2b580498caa 0x34039875b0c8d 0x126024865506ba 0x2f4189857b0181))) (q (q (w 0xcf407a80010fda 0x602a80050ca2 0x34024835d0c86 0x10c2b540498caa) (w 0x632a800d0002 0x12432a85bb0c85 0x1d6c32b40018002 0xca2000c001001a)) (q (w 0x64403d400d8b06 0xe4363888503ee 0x10e12d86cf0cea 0x21a024c0510231) (w 0x1b5c15d40518002 0x11c04f85310a1a 0xa41968849113a 0x13cc2b085870c0e)))) (q (q (q (w 0x1254192877d0086 0x18ec11483790702 0x4002865104b6 0x196a023c65500a2) (w 0x14341d0885d0a6e 0xc941a282950136 0x8a41bc804701d6 0xc940028651092a)) (q (w 0x144000863b04b6 0xa841a040018caa 0x18ea023c3a10876 0x63432b801f009e) (w 0x423f85e70cea 0x190c00087c30c86 0x1a0c04c8126809f 0x118c3a740518a82))) (q (q (w 0x11d4299822704da 0x2e038800a80e7 0x13a412c82530079 0x15040e9820b0cd6) (w 0x11fc2f884eb09f6 0xf603883db0002 0xec01e802f0c61 0x13ec014861908e6)) (q (w 0xee000847f0be2 0x423f88850bcd 0xe0c2e7842a807b 0xc9c19d83e305ba) (w 0x5e44408285008a 0x19441d9803b0c96 0x19a435185f109d6 0x13c32b847f0bce))))) (q (q (q (q (w 0x2c325403b8002 0x194401d825b007a 0x1de2005c00108fe 0xd6a01dc287020a) (w 0x1cc0dc84610806 0xe3c02c826d0e9e 0xbc1ed83ab08e6 0x125412d8048807b)) (q (w 0x144318803d0cae 0xd5c282803b0c96 0x2e40808619012e 0x13ac27d85550052) (w 0x179c33a86a30be2 0x15423f85e50d12 0x11e400580cb0002 0x2e3288001009e))) (q (q (w 0x2c31d802d0001 0xb5418c86668017 0xb0419c833b0536 0x18cc36b8011057a) (w 0x964129879b0a3e 0xecc0e9860b0cd6 0x179c35184eb0a82 0x17bc2b385e50d12)) (q (w 0x2c23d85f1009e 0xe2442a40118002 0x18c407e83ab006e 0xfdc01486190022) (w 0x18ec23d85f109f6 0xde000800b009e 0xdc32b84950085 0xb4000847b0bce)))) (q (q (q (w 0x10444c40378002 0x25c1c7802f0c96 0x40405c86190056 0x18ec06586310052) (w 0x13c23c801f0022 0x17c427584fb07ee 0x2c23d85e50d12 0x4601b80550002)) (q (w 0x139416e80e907fd 0x40407180390056 0x179434484eb0bce 0x11ec2f8811f04b6) (w 0xdc00886570002 0x4c41fe40018016 0xde4007400b887a 0xbf418c40118702))) (q (q (w 0x17943448024803f 0x68a012c5ef0ace 0x6ca015c001000e 0xb5c3f2402f8cde) (w 0x5c40cb8336806f 0x4055808b015e 0xee08a87468073 0x1f8c09a84c30881)) (q (w 0x9e43f480e5047a 0xf62ec80f504f6 0x9e1e0839d004d 0x14a405e804b0395) (w 0x1f443b1865f0e96 0x62c1be837b0a8e 0x9c34740418002 0x1e6c05b809d0082)))))))) (q (q (q (q (q (q (q (w 0x3d413d87d504f2 0x17c427d85410aaa 0x179434485e70d46 0x9e23f85ef0b4e) (w 0x15bc3e4811d0079 0x13ec34485a7004e 0x17942f785550a82 0x18c407a847f0be2)) (q (w 0xf041cb80368083 0x111201bc4c3077a 0x1c6c08740438bda 0x143a022c6a30cea) (w 0x13143de80d1062e 0x168c303827b0812 0xe74022854f0a72 0x95412e874d0d2e))) (q (q (w 0x125407680f50aca 0xdc25340458002 0x1742d586010c1a 0x3d424a856504ba) (w 0x1a242a9803c806f 0x197c27884f90cde 0xef41dd82e70086 0x10432a403d81ea)) (q (w 0x129c0c984aa8083 0x12e08b80be8093 0x19c4072404f84a2 0xdec2da8545014e) (w 0xdf401b405181ea 0x10e1738042806f 0x15442a984f50b4e 0x13c13c405981ea)))) (q (q (q (w 0x1c037801500b2 0x13e00080f501da 0x16ac2a385410475 0x14402c803d04f2) (w 0x1a5c00a81c3038e 0x4d402a80f50d2a 0x14328804f0002 0xdf40378044807b)) (q (w 0xdc0208631007a 0x104318803d07be 0xf6000804a806f 0x23a020c0010105) (w 0x405d40458002 0x13e00080be8097 0x44a028c00101bd 0x408d40738002))) (q (q (w 0x136000804c80f3 0x4a203dc0010249 0x4097407d8002 0x21600081528107) (w 0xca03bc00100ed 0x40b240338002 0x23e0008172810f 0x82049c0010305)) (q (w 0x40cd40218002 0x26600081a6812b 0x66204dc0010ec1 0x406c409f8002) (w 0x2ae00080cc8153 0x3b2003c001000d 0x404440af8002 0xe00080028113))))) (q (q (q (q (w 0x5ea045c0010115 0x406e40b98002 0x1ae000806a8177 0xba000c0010169) (w 0x79c0df402f826a 0x19d4270803f0aea 0x11f42f286890bce 0x114c0ec80a4816b)) (q (w 0x39413b40a58416 0x3c30685550a82 0x10ec2a282c7007e 0xe041bc8135087a) (w 0x15e404680a4807f 0xba05ec54d0bee 0x25c05e84d30fc2 0x10ec21e81350422))) (q (q (w 0x190a017c4950376 0xb642a140bd806e 0x18d205fc43b07f2 0x131426484490896) (w 0xea05fc49b017e 0x1a8c33a86890022 0xdc23f85e70bca 0x1fc27e85ca8023)) (q (w 0x15c400b403b8852 0x234253852107fe 0x83401d823e802f 0xee0ec825504ea) (w 0x71c04e805d0019 0x3602a86950246 0x18343d980170cc5 0x19bc2a086750a9a)))) (q (q (q (w 0xec428405d8a72 0x17dc2a0801b011a 0x161c38781390a9a 0x212408884150b1e) (w 0xc940508495053a 0x34a00dc5af073e 0x624052403b8266 0xec242815f0f7a)) (q (w 0x17c428c85410e82 0x179434485e70d46 0x9623f8055004a 0x1a8c02d829b0149) (w 0x150414c81350bce 0x5840c485e50b7e 0x17c428c808100aa 0x1c14025403b88fe))) (q (q (w 0x2aa02dc45908ba 0x254025801d08ce 0x19200ec079015e 0x117c232884b0242) (w 0x16c00e809f0e0a 0x4432b80790712 0x3e41d580af067a 0xa430c4011817a)) (q (w 0x24403a809f00d2 0x131c00f84c4803b 0xb44216884b0926 0xca200fc079006e) (w 0x744105813b017e 0x16fc2f386a30a82 0x17bc2b385e50d12 0x10202dc47f0be2)))))) (q (q (q (q (q (w 0xbc402d804b003a 0x1e41c4801f059e 0x2bc19e80370cae 0x1a242f386a309f6) (w 0x11fc2f880f90bca 0x5a00ec011017a 0x217405a83810f66 0x1fdc3a080e9011a)) (q (w 0x19d4344801d092a 0x17c42f385e50aaa 0xcf401b83df08fe 0xd74015401787ee) (w 0x2f400b865508de 0x20407f803c802f 0x17c432b851900f2 0x11fc01d80c5018e))) (q (q (w 0x17200ec3f708f2 0xbc42e843d007e 0x18b432b84950376 0xeac00e865506ba) (w 0xdc1ef83f7002e 0x4200bc33d017a 0x1944002865500e2 0x1b340344011802e)) (q (w 0x1e9c00481c10f22 0xf6c01e80ff00e6 0x27c2348062803b 0x18a00fc04f0082) (w 0xfac004884b08c2 0x3e400e801f00e6 0x195c1c48079010a 0xeac00880c5004a)))) (q (q (q (w 0x195423f85f10a32 0x5c328800508e6 0x4619e80bd006e 0x1432883df0035) (w 0x18ec0da802d0caa 0xde402440118022 0xcb200bc5d3058e 0x6e13987ef0c92)) (q (w 0xb1c00b873b0655 0xa5414382810036 0xc9424a804701d6 0x44318401780aa) (w 0x13fc03f820c8023 0xb1c0ec8255093a 0x17c018401b8d86 0x215405480090162))) (q (q (w 0x15c1c48079071e 0x7607d83ab010a 0xc05c82510bad 0x27a00fc6550022) (w 0x2bc00f806f0072 0x4404580bb0172 0xe00187c0803f 0x9632a801f0022)) (q (w 0x2cc02680871119 0x18ec01280110136 0x7c1ef8016804b 0x440108651036a) (w 0x1f1c0074011804a 0xa9200bc6a30fe2 0x150c2cd840f0ab6 0x131c26282fd0746))))) (q (q (q (q (w 0x19a41b9849b03b6 0x9c318401f850a 0x1f32010c01100ee 0x9ec0d880b700a6) (w 0x17c42a0879b0aaa 0x84321402588fe 0x29c3d787b48043 0x10d43f382c70d86)) (q (w 0x9e413d818b092a 0x1952015c0f500b2 0x11444640218042 0x2cc04282250012) (w 0x4045847700a2 0x440108077005b 0x24c03e80088043 0x860108642805f))) (q (q (w 0x9a018c0e70cad 0x8431e863700ee 0x223406a40278022 0x22c035807d005e) (w 0x9c31480770062 0x8431e86390c6e 0x22402740218022 0x1442013c09f0012)) (q (w 0x27c041807b0112 0xbe23780070002 0x1a3427985a30085 0xde008864a8063) (w 0x1a5c3a6839d0055 0x195c07a803706fa 0x8431d802f0c62 0x77415c801a8057)))) (q (q (q (w 0x150433a87130b86 0x3c30686070c12 0xa141eb83790702 0x34200dc495006a) (w 0x13cc303827b0052 0x95412e868d0a9e 0xa614284950aca 0x29a015c02b0c85)) (q (w 0x3d42da87bb0b6e 0x16413d8031050a 0xf5c14280150d2e 0xac01b84a501ea) (w 0x8431d802f0c62 0x190c01080050ca2 0x84200ac01100ee 0xd4404b829703d2))) (q (q (w 0x190a010c13506aa 0x4fc0da8015802a 0xcfc3314015802a 0x14404b8227025a) (w 0x1a242df84710136 0x5600a86428057 0x92a017c58d094d 0x82c10881030afa)) (q (w 0xf5c09a800b0212 0x179c33485f10a82 0x11f42f286890b7e 0x23c05183dc8017) (w 0x2419880ad0dd2 0x22c000806b0066 0x1e4008805108ee 0x742f180248003))))))) (q (q (q (q (w 0x195c31d80150c62 0x632b863b0002 0x2c03c801f0d19 0x541d98631050a) (w 0x159c2f286890bce 0x195c01b847d0bde 0x5c00080030002 0x1a242f380150766)) (q (w 0x601b847d0bca 0x19f40308251004d 0x215400c8327059e 0x10943038619001e) (w 0xa4017868d01e2 0x18c401182850036 0xdc1d98007005a 0x11bc00980050ca2))) (q (q (w 0x18b432b849501f2 0x432a83ab06ba 0x195a001c63b002a 0xeac1ae862d001a) (w 0x19443188135002a 0xd3c1234007800a 0x1b4004830f076a 0x215400c82cf00c2)) (q (w 0xcbc00380f10c32 0x8421c885d007e 0xf5c1d986310d7e 0x4c01b80050ca2) (w 0x18b432b80f908de 0x432a83ab06ba 0x1e001863b002a 0xc00380c90131)))) (q (q (q (w 0x432a835d000a 0x600880150c76 0x105410883f90d69 0x72a001c66f0d12) (w 0x151413b8529019e 0x16cc0ee828b0cba 0xc2a685f70af2 0x28401b83d7006a)) (q (w 0xe7c1d08325092a 0x27a001c0010b5e 0xac2af400780ce 0x6d41eb87090bb6) (w 0x2601b82850002 0xa005c6b30001 0x14328833d0a76 0xe00081b50016))) (q (w 0x1c2404b800700f5 0x1432880370012 0x18c4238809b00a2 0x800b0006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h56 h58 h59 h63 h64 h78 h96 h100 h106 h120 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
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
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u79 := (R (R (R Z3977 u15 15) u56 56) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2678354 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1337 u122 122),(R (R Z2619 u52 52) u59 59),Z3879⟩,⟨(R u1 Z421 1),(R u42 (R u36 Z1723 36) 42),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u1 Z421 1)⟩,⟨Z894,(R u101 Z1987 101),Z3488,Z894⟩,⟨(R u85 Z1062 85),(R u42 Z2346 42),Z3713,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1388,(R (R Z2698 u100 100) u120 120),Z4025⟩,⟨(R u12 Z522 12),Z1782,(R u121 Z3138 121),(R u12 Z522 12)⟩,⟨Z927,(R (R Z2060 u100 100) u120 120),Z3524,Z927⟩,⟨(R u85 Z1111 85),(R u63 Z2399 63),Z3758,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1475 85),(R (R Z2829 u53 53) u56 56),Z4134⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z3210 u122 122),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z962 u17 17),(R (R Z2191 u44 44) u59 59),Z3579,(R Z962 u17 17)⟩,⟨Z1182,(R (R Z2461 u44 44) u64 64),Z3786,Z1182⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1532 78),(R u121 Z2940 121),(R u78 Z284 78)⟩,⟨(R u79 Z766 79),(R u101 Z1933 101),Z3327,(R u79 Z766 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3653,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u121 Z1268 121),Z2551,Z3835,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1341,Z2636,Z3883⟩,⟨(R u65 Z447 65),(R u36 Z1728 36),Z3097,(R u65 Z447 65)⟩,⟨Z899,(R u101 Z1997 101),Z3501,Z899⟩,⟨(R u21 Z1077 21),(R u78 Z2365 78),Z3719,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1392,(R (R Z2776 u53 53) u56 56),Z4055⟩,⟨(R u79 Z550 79),Z1809,(R (R Z3180 u58 58) u64 64),(R u79 Z550 79)⟩,⟨(R Z931 u81 81),(R u57 (R u42 Z2074 42) 57),Z3550,(R Z931 u81 81)⟩,⟨(R u21 Z1130 21),Z2413,Z3763,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1488 85),(R u57 Z2923 57),Z4141⟩,⟨(R u78 Z702 78),(R u101 Z1889 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u78 Z702 78)⟩,⟨Z971,Z2198,Z3601,Z971⟩,⟨(R u32 Z1199 32),Z2482,Z3792,(R u32 Z1199 32)⟩⟩,⟨⟨Z333,Z1544,(R u121 Z2944 121),Z333⟩,⟨(R u79 Z774 79),(R u101 Z1937 101),Z3337,(R u79 Z774 79)⟩,⟨Z1033,(R u37 Z2287 37),Z3660,Z1033⟩,⟨(R u121 Z1280 121),(R (R Z2567 u52 52) u58 58),Z3860,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2644,Z3908⟩,⟨(R u78 Z491 78),Z1757,(R Z3102 u122 122),(R u78 Z491 78)⟩,⟨(R Z908 u17 17),Z2011,Z3509,(R Z908 u17 17)⟩,⟨(R u21 Z1083 21),(R u78 Z2375 78),Z3742,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z115 65),Z1429,Z2798,(R (R Z4061 u56 56) u120 120)⟩,⟨(R u79 Z556 79),(R (R Z1814 u97 97) u100 100),Z3187,(R u79 Z556 79)⟩,⟨Z943,(R u121 Z2106 121),Z3566,Z943⟩,⟨(R u85 Z1157 85),(R u79 Z2426 79),Z3774,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1500,(R u57 Z2927 57),(R (R Z4150 u56 56) u120 120)⟩,⟨(R u78 Z718 78),Z1905,(R (R (R Z3314 u96 96) u120 120) u127 127),(R u78 Z718 78)⟩,⟨Z982,Z2217,Z3616,Z982⟩,⟨Z1235,Z2486,Z3816,Z1235⟩⟩,⟨⟨(R Z349 u69 69),(R u79 Z1596 79),(R u121 Z3029 121),(R Z349 u69 69)⟩,⟨(R u32 (R u12 Z794 12) 32),Z1958,Z3432,(R u32 (R u12 Z794 12) 32)⟩,⟨Z1039,Z2325,Z3666,Z1039⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2591 u122 122),Z3864,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1375,Z2677,(R (R Z3914 u56 56) u120 120)⟩,⟨(R u12 Z515 12),(R u36 Z1770 36),(R u57 Z3112 57),(R u12 Z515 12)⟩,⟨Z923,(R u36 Z2029 36),Z3515,Z923⟩,⟨(R u85 Z1106 85),Z2387,Z3752,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1446 u76 76) u96 96),Z2806,Z4125⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3198,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,⟨Z954,(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3574,Z954⟩,⟨(R u85 Z1168 85),Z2444,Z3780,(R u85 Z1168 85)⟩⟩,⟨⟨Z179,(R u32 Z1511 32),(R u121 Z2936 121),Z4165⟩,⟨(R u78 Z723 78),(R u37 Z1910 37),Z3321,(R u78 Z723 78)⟩,⟨Z990,Z2221,Z3645,Z990⟩,⟨(R u57 Z1248 57),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3824,(R u57 Z1248 57)⟩⟩,⟨⟨Z403,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z3052,Z403⟩,⟨(R u79 (R u78 Z807 78) 79),(R u37 Z1969 37),Z3437,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u21 Z1046 21),(R u42 Z2335 42),Z3707,(R u21 Z1046 21)⟩,⟨Z1316,Z2613,Z3874,Z1316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1338 u122 122),Z2630,Z3880⟩,⟨(R u65 Z434 65),(R u36 Z1724 36),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R u65 Z434 65)⟩,⟨Z896,(R u101 Z1988 101),Z3491,Z896⟩,⟨(R u85 Z1066 85),(R Z2353 u14 14),Z3715,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1389,Z2753,(R (R Z4030 u56 56) u120 120)⟩,⟨Z528,Z1785,(R (R Z3155 u117 117) u127 127),Z528⟩,⟨Z928,Z2064,Z3525,Z928⟩,⟨(R u85 Z1112 85),(R Z2404 u15 15),Z3759,(R u85 Z1112 85)⟩⟩,⟨⟨Z139,(R u85 Z1482 85),Z2851,(R (R Z4137 u56 56) u120 120)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1873 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u79 (R u78 Z647 78) 79)⟩,⟨Z967,(R (R Z2193 u44 44) u59 59),Z3591,Z967⟩,⟨(R u32 Z1187 32),Z2467,Z3787,(R u32 Z1187 32)⟩⟩,⟨⟨(R u78 Z287 78),Z1533,(R u121 Z2941 121),(R u78 Z287 78)⟩,⟨(R u79 Z771 79),(R u101 Z1934 101),Z3328,(R u79 Z771 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3654,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u121 Z1271 121),(R (R Z2562 u52 52) u58 58),Z3854,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2641,Z3885⟩,⟨(R u65 Z449 65),(R u42 Z1729 42),(R Z3099 u122 122),(R u65 Z449 65)⟩,⟨Z901,(R u101 Z1998 101),Z3505,Z901⟩,⟨(R u21 Z1078 21),Z2369,Z3721,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1393,(R (R Z2777 u53 53) u56 56),Z4056⟩,⟨(R u79 Z551 79),Z1810,(R (R Z3181 u58 58) u64 64),(R u79 Z551 79)⟩,⟨(R Z932 u81 81),(R u57 Z2076 57),Z3560,(R Z932 u81 81)⟩,⟨(R u21 Z1133 21),(R u79 Z2415 79),Z3764,(R u21 Z1133 21)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1490 85),(R u57 Z2924 57),(R (R Z4144 u56 56) u120 120)⟩,⟨(R u78 Z704 78),(R u101 Z1891 101),Z3302,(R u78 Z704 78)⟩,⟨Z972,Z2201,Z3613,Z972⟩,⟨(R Z1205 u56 56),Z2483,Z3810,(R Z1205 u56 56)⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1545 78),(R (R u121 Z2945 121) u122 122),(R u79 Z334 79)⟩,⟨(R u79 Z775 79),(R u101 Z1938 101),Z3339,(R u79 Z775 79)⟩,⟨Z1035,(R u101 Z2316 101),Z3661,Z1035⟩,⟨(R Z1282 u81 81),Z2580,Z3861,(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1369,Z2645,Z3909⟩,⟨(R u78 Z502 78),(R (R (R Z1760 u97 97) u100 100) u106 106),Z3105,(R u78 Z502 78)⟩,⟨Z920,(R u36 Z2016 36),Z3510,Z920⟩,⟨(R u21 Z1085 21),Z2382,Z3745,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1435,Z2799,Z4062⟩,⟨(R u79 Z557 79),(R u36 Z1822 36),Z3188,(R u79 Z557 79)⟩,⟨Z944,(R (R Z2112 u97 97) u106 106),Z3569,Z944⟩,⟨(R u85 Z1159 85),Z2435,Z3775,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u32 Z1501 32),(R u57 Z2928 57),Z4152⟩,⟨(R u78 Z719 78),(R u37 Z1906 37),Z3317,(R u78 Z719 78)⟩,⟨(R Z983 u81 81),Z2218,Z3618,(R Z983 u81 81)⟩,⟨(R u57 Z1239 57),Z2487,Z3817,(R u57 Z1239 57)⟩⟩,⟨⟨Z400,(R (R Z1601 u96 96) u127 127),(R u121 Z3039 121),Z400⟩,⟨(R u12 Z795 12),(R u37 Z1959 37),Z3433,(R u12 Z795 12)⟩,⟨Z1040,Z2329,Z3668,Z1040⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2592 u122 122),Z3866,(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1378,Z2682,Z3915⟩,⟨(R u12 Z516 12),(R u36 Z1771 36),(R u63 (R u57 Z3117 57) 63),(R u12 Z516 12)⟩,⟨Z924,(R Z2035 u56 56),Z3517,Z924⟩,⟨(R u85 Z1107 85),(R u63 Z2388 63),Z3754,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1452 21),(R u63 Z2823 63),(R (R Z4129 u56 56) u120 120)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R (R u36 Z1840 36) u44 44),(R Z3205 u122 122),(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨Z956,(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3575,Z956⟩,⟨(R u85 Z1169 85),(R (R Z2456 u44 44) u64 64),Z3782,(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u32 Z1513 32),(R u121 Z2937 121),(R (R Z191 u76 76) u100 100)⟩,⟨(R u79 Z756 79),(R u37 Z1911 37),Z3322,(R u79 Z756 79)⟩,⟨(R Z1010 u28 28),Z2222,Z3647,(R Z1010 u28 28)⟩,⟨(R u57 Z1251 57),(R u121 Z2516 121),Z3825,(R u57 Z1251 57)⟩⟩,⟨⟨Z404,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z404⟩,⟨(R u79 Z812 79),(R u37 Z1970 37),Z3439,(R u79 Z812 79)⟩,⟨(R u21 Z1050 21),(R u42 Z2340 42),Z3708,(R u21 Z1050 21)⟩,⟨Z1325,(R (R Z2615 u52 52) u59 59),Z3875,Z1325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1339 u122 122),Z2632,Z3881⟩,⟨(R u65 Z437 65),(R u42 (R u36 Z1726 36) 42),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u65 Z437 65)⟩,⟨Z897,(R u101 Z1995 101),Z3495,Z897⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2358,Z3716,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z87,Z1390,Z2770,(R (R Z4046 u56 56) u120 120)⟩,⟨Z532,(R Z1791 u33 33),Z3158,Z532⟩,⟨Z929,(R u57 (R u42 Z2067 42) 57),Z3545,Z929⟩,⟨Z1128,Z2409,Z3760,Z1128⟩⟩,⟨⟨Z141,(R u85 Z1484 85),(R (R (R Z2854 u117 117) u120 120) u127 127),Z4138⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1875 37),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),(R u79 (R u78 Z648 78) 79)⟩,⟨Z969,(R (R Z2194 u44 44) u59 59),Z3593,Z969⟩,⟨(R u32 Z1190 32),Z2473,Z3789,(R u32 Z1190 32)⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1536 78),(R u121 Z2942 121),(R u78 Z288 78)⟩,⟨(R u79 Z772 79),(R u101 Z1935 101),Z3331,(R u79 Z772 79)⟩,⟨Z1017,(R u37 Z2278 37),Z3656,Z1017⟩,⟨(R u121 Z1274 121),(R (R Z2563 u52 52) u58 58),Z3858,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2642,Z3886⟩,⟨(R u65 Z450 65),(R u42 Z1730 42),(R Z3100 u122 122),(R u65 Z450 65)⟩,⟨Z903,(R u101 Z2000 101),Z3506,Z903⟩,⟨(R u21 Z1080 21),(R u78 Z2370 78),Z3722,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1422,Z2796,Z4057⟩,⟨Z554,Z1811,(R Z3183 u58 58),Z554⟩,⟨Z936,(R u57 Z2080 57),Z3563,Z936⟩,⟨(R u21 Z1142 21),(R u79 Z2417 79),Z3769,(R u21 Z1142 21)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1493 85),(R u57 Z2925 57),Z4145⟩,⟨(R u78 Z706 78),(R u101 Z1895 101),(R (R (R Z3312 u96 96) u120 120) u127 127),(R u78 Z706 78)⟩,⟨Z980,Z2205,Z3614,Z980⟩,⟨Z1220,Z2484,Z3813,Z1220⟩⟩,⟨⟨(R u79 Z335 79),(R u78 Z1546 78),(R u121 Z3027 121),(R u79 Z335 79)⟩,⟨(R u79 Z776 79),(R u101 Z1941 101),Z3341,(R u79 Z776 79)⟩,⟨Z1037,(R u101 Z2320 101),Z3663,Z1037⟩,⟨Z1288,(R Z2588 u122 122),Z3862,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1372,Z2646,Z3910⟩,⟨(R (R Z509 u76 76) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106),(R u63 (R u57 Z3106 57) 63),(R (R Z509 u76 76) u106 106)⟩,⟨Z921,(R u36 Z2022 36),Z3512,Z921⟩,⟨(R u85 Z1103 85),Z2383,Z3746,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1441 u76 76) u96 96),(R (R Z2802 u117 117) u120 120),Z4063⟩,⟨Z558,(R u36 Z1825 36),Z3192,Z558⟩,⟨Z945,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3570,Z945⟩,⟨(R u85 Z1166 85),Z2437,Z3776,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u32 Z1504 32),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u78 Z720 78),(R u37 Z1907 37),Z3318,(R u78 Z720 78)⟩,⟨(R Z985 u81 81),Z2219,Z3619,(R Z985 u81 81)⟩,⟨(R u57 Z1242 57),Z2488,Z3820,(R u57 Z1242 57)⟩⟩,⟨⟨Z401,(R u32 Z1620 32),(R u121 Z3040 121),Z401⟩,⟨(R u32 (R u12 Z796 12) 32),(R u37 Z1960 37),Z3434,(R u32 (R u12 Z796 12) 32)⟩,⟨Z1041,(R u42 Z2330 42),Z3670,Z1041⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2593 u122 122),Z3868,(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1381,Z2688,Z4017⟩,⟨(R u12 Z520 12),(R u36 Z1773 36),(R u63 (R u57 Z3118 57) 63),(R u12 Z520 12)⟩,⟨Z925,Z2046,Z3519,Z925⟩,⟨(R u85 Z1108 85),(R u63 Z2390 63),Z3755,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1456 21),(R u63 Z2824 63),Z4130⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z3207 u122 122),(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44)⟩,⟨(R Z957 u17 17),Z2170,Z3577,(R Z957 u17 17)⟩,⟨(R u85 Z1170 85),(R (R Z2458 u44 44) u64 64),Z3783,(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u32 Z1515 32),(R u121 Z2938 121),(R (R Z192 u76 76) u100 100)⟩,⟨(R u79 Z761 79),(R u37 Z1913 37),Z3323,(R u79 Z761 79)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2255,Z3651,(R (R Z1011 u28 28) u52 52)⟩,⟨(R Z1256 u17 17),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3830,(R Z1256 u17 17)⟩⟩,⟨⟨Z405,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z405⟩,⟨(R u78 Z818 78),(R u37 Z1972 37),Z3441,(R u78 Z818 78)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u42 Z2341 42),Z3710,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1328,(R (R Z2616 u52 52) u59 59),Z3876,Z1328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1340 u122 122),Z2633,Z3882⟩,⟨(R u65 Z441 65),(R u42 (R u36 Z1727 36) 42),Z3096,(R u65 Z441 65)⟩,⟨Z898,(R u101 Z1996 101),Z3500,Z898⟩,⟨Z1076,(R u78 Z2359 78),Z3718,Z1076⟩⟩,⟨⟨(R u1 Z90 1),Z1391,Z2771,Z4047⟩,⟨(R Z538 u15 15),Z1808,(R (R Z3179 u58 58) u64 64),(R Z538 u15 15)⟩,⟨(R Z930 u81 81),(R u57 (R u42 Z2070 42) 57),Z3547,(R Z930 u81 81)⟩,⟨Z1129,(R u79 Z2412 79),Z3762,Z1129⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1487 85),(R (R (R Z2856 u117 117) u120 120) u127 127),Z4139⟩,⟨(R u78 Z698 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),(R u78 Z698 78)⟩,⟨Z970,(R (R Z2195 u44 44) u59 59),Z3598,Z970⟩,⟨(R u32 Z1193 32),Z2480,Z3791,(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1543 78),(R u121 Z2943 121),(R u79 Z331 79)⟩,⟨(R u79 Z773 79),(R u101 Z1936 101),Z3333,(R u79 Z773 79)⟩,⟨Z1027,(R u37 Z2284 37),Z3658,Z1027⟩,⟨(R u121 Z1277 121),(R (R Z2565 u52 52) u58 58),Z3859,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1365 u28 28) u59 59),Z2643,Z3902⟩,⟨Z455,(R u42 Z1732 42),(R Z3101 u122 122),Z455⟩,⟨(R Z906 u17 17),Z2009,Z3508,(R Z906 u17 17)⟩,⟨(R u21 Z1081 21),(R u78 Z2371 78),Z3724,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1424,Z2797,Z4058⟩,⟨(R u79 Z555 79),(R (R Z1813 u97 97) u100 100),Z3186,(R u79 Z555 79)⟩,⟨Z941,(R u121 Z2102 121),Z3564,Z941⟩,⟨(R u85 Z1156 85),(R u79 Z2421 79),Z3773,(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1496,(R u57 Z2926 57),Z4146⟩,⟨(R u78 Z707 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3313 u96 96) u127 127),(R u78 Z707 78)⟩,⟨Z981,Z2211,Z3615,Z981⟩,⟨(R (R Z1230 u96 96) u120 120),Z2485,Z3814,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),(R u79 Z1591 79),(R u121 Z3028 121),(R u79 Z344 79)⟩,⟨Z777,Z1957,Z3427,Z777⟩,⟨Z1038,(R u101 Z2322 101),Z3665,Z1038⟩,⟨Z1293,(R Z2589 u122 122),Z3863,Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1373,Z2675,Z3911⟩,⟨Z512,Z1765,(R u57 Z3111 57),Z512⟩,⟨Z922,Z2026,Z3514,Z922⟩,⟨(R u85 Z1104 85),(R u63 Z2385 63),Z3749,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1445 u76 76) u96 96),(R (R Z2803 u117 117) u120 120),Z4124⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),(R u36 Z1831 36),Z3193,(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44)⟩,⟨Z946,(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3572,Z946⟩,⟨(R u85 Z1167 85),Z2439,Z3778,(R u85 Z1167 85)⟩⟩,⟨⟨Z173,Z1507,(R u121 Z2935 121),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u78 Z721 78),(R u37 Z1908 37),Z3319,(R u78 Z721 78)⟩,⟨Z989,Z2220,Z3620,Z989⟩,⟨(R u57 Z1245 57),(R u57 Z2490 57),Z3823,(R u57 Z1245 57)⟩⟩,⟨⟨Z402,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u121 Z3041 121),Z402⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 Z1961 37),Z3436,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1044 21),Z2332,Z3689,(R u21 Z1044 21)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),Z2594,Z3873,(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1385,(R (R Z2696 u100 100) u120 120),Z4024⟩,⟨(R u12 Z521 12),(R u36 Z1774 36),(R u121 Z3137 121),(R u12 Z521 12)⟩,⟨Z926,Z2052,Z3521,Z926⟩,⟨(R u85 Z1109 85),(R u63 Z2394 63),Z3756,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1470 u31 31),(R u63 Z2826 63),Z4133⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z3209 u122 122),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R Z959 u17 17),Z2188,Z3578,(R Z959 u17 17)⟩,⟨(R u85 Z1171 85),(R (R Z2460 u44 44) u64 64),Z3784,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z1525 u14 14),(R u121 Z2939 121),(R (R Z193 u76 76) u100 100)⟩,⟨(R u79 Z762 79),(R u101 Z1932 101),Z3325,(R u79 Z762 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3652,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u121 Z1265 121),Z2541,Z3833,(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z417 1),Z1712,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z417 1)⟩,⟨Z883,(R u101 Z1985 101),Z3449,Z883⟩,⟨(R u85 Z1060 85),Z2343,Z3712,(R u85 Z1060 85)⟩,⟨(R Z1336 u122 122),(R (R Z2618 u52 52) u59 59),Z3878,(R Z1336 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

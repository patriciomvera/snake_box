import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2675972 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685025453) (lf 136904298930329) (lf 3342667)) (node (lf 756688309476966532) (lf 103366442524836) (lf 56631426072614) (lf 1335382)) (node (lf 972865490711134344) (lf 4161241136) (lf 15638077617) (lf 126459138850916)) (node (lf 99517413531813) (lf 7315628109) (lf 8188182622) (lf 99517413531813))) (node (node (lf 873787397950718084) (lf 4228243471) (lf 1567320846489067596) (lf 3309933)) (node (lf 13892722831) (lf 12416524441) (lf 136904835915945) (lf 13087604776)) (node (lf 12617728140) (lf 6778560517) (lf 2023635) (lf 12617728140)) (node (lf 56628003266567) (lf 7449862223) (lf 3293443) (lf 56628003266567))) (node (node (lf 2617319431) (lf 3288670225) (lf 53332555735073) (lf 13087408144)) (node (lf 1204243) (lf 16845873339) (lf 68726792429645) (lf 15772057652)) (node (lf 53328528744465) (lf 113263053914246) (lf 141303956185273) (lf 53328528744465)) (node (lf 22542538801160) (lf 6510223377) (lf 3195163) (lf 22542538801160))) (node (node (lf 1677795335) (lf 12148170899) (lf 59380406698052) (lf 123155503644696)) (node (lf 10268893331) (lf 16980091067) (lf 16040911023) (lf 16644595832)) (node (lf 811043) (lf 1695949) (lf 2072701) (lf 811043)) (node (lf 1433773) (lf 14564352197) (lf 3178801) (lf 1433773)))) (node (node (node (lf 548871) (lf 11611185293) (lf 6241869907) (lf 3293521)) (node (lf 112709673787525) (lf 12416508055) (lf 127008828350631) (lf 15302156388)) (node (lf 972878685320454280) (lf 1597507) (lf 1153052362329948336) (lf 138553766936676)) (node (lf 125906229469349) (lf 15906513101) (lf 17249050873) (lf 125906229469349))) (node (node (lf 2483200005) (lf 12819226791) (lf 53332690001999) (lf 3285391)) (node (lf 927837190414786694) (lf 136901614280857) (lf 16712016041) (lf 126455112319016)) (node (lf 10403111055) (lf 15369543813) (lf 2056371) (lf 10403111055)) (node (lf 127005338443943) (lf 14966989007) (lf 3293455) (lf 127005338443943))) (node (node (lf 4765048839) (lf 11879702673) (lf 53332488618016) (lf 126453501706256)) (node (lf 5570224147) (lf 9224227824150620029082) (lf 16980484325) (lf 1597526)) (node (lf 1319057) (lf 5436399625) (lf 1153058410315055288) (lf 1319057)) (node (lf 128104984289447) (lf 14027448465) (lf 3326245) (lf 128104984289447))) (node (node (lf 2751537157) (lf 33538661834789) (lf 59380406452260) (lf 15771828248)) (node (lf 1237139) (lf 16980091053) (lf 17248936173) (lf 15301640278)) (node (lf 1859747) (lf 1695939) (lf 68727664771132) (lf 1859747)) (node (lf 1925307) (lf 1720516) (lf 3309875) (lf 1925307)))) (node (node (node (lf 1106053) (lf 15906218125) (lf 14967070875) (lf 3293533)) (node (lf 11610988677) (lf 1107989974287270054) (lf 9076843046387410583718) (lf 1925155)) (node (lf 1269907) (lf 811075) (lf 1007699) (lf 138553901154406)) (node (lf 125906229436549) (lf 1695823) (lf 141304157634784) (lf 125906229436549))) (node (node (lf 11074084997) (lf 16040583343) (lf 6376054863) (lf 3187075)) (node (lf 114908697059469) (lf 4228358203) (lf 909419) (lf 138549740404776)) (node (lf 14966841487) (lf 6912860231) (lf 1126035161941164210) (lf 14966841487)) (node (lf 15503581351) (lf 13893165199) (lf 3293461) (lf 15503581351))) (node (node (lf 11208351879) (lf 11879653521) (lf 1153045214564843680) (lf 138548129792016)) (node (lf 1243006692703223812) (lf 68723570860085) (lf 16980484269) (lf 15302418532)) (node (lf 15100813457) (lf 5369282568) (lf 8389615707) (lf 15100813457)) (node (lf 8560118009301034123428) (lf 15101206673) (lf 3309863) (lf 8560118009301034123428))) (node (node (lf 2751668233) (lf 32988906012692) (lf 1062977070778040484) (lf 11275624488)) (node (lf 13745439023113) (lf 516143) (lf 17248936113) (lf 16643981398)) (node (lf 55528357437477) (lf 1925339) (lf 140754468946156) (lf 55528357437477)) (node (lf 4094042157) (lf 52232641372183) (lf 3227973) (lf 4094042157)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 68725987057741) (lf 3293535)) (node (lf 1216014783430647814) (lf 1107989973884518550) (lf 136904835916005) (lf 16912449571)) (node (lf 12550627475) (lf 1859779) (lf 679987) (lf 16913358972)) (node (lf 8412526040113556504708) (lf 5436465167) (lf 3219847) (lf 8412526040113556504708))) (node (node (lf 13221798021) (lf 3288719401) (lf 123160269373646) (lf 10939924496)) (node (lf 7674566190327676371080) (lf 4501284810151336230938) (lf 1958123) (lf 123157382692916)) (node (lf 999903581619568782) (lf 56630687948871) (lf 2039929) (lf 999903581619568782)) (node (lf 1384489) (lf 1712209) (lf 3227927) (lf 1384489))) (node (node (lf 13356032135) (lf 3557187603) (lf 106993846205060452603936802) (lf 98966247473176)) (node (lf 47830433718279) (lf 68723570810925) (lf 7449927759) (lf 1925187)) (node (lf 1335331) (lf 745549) (lf 16980599003) (lf 1335331)) (node (lf 8560118009301034107016) (lf 5839151123) (lf 3244331) (lf 8560118009301034107016))) (node (node (lf 84122371432581) (lf 846777897163571364) (lf 1892455) (lf 1597475)) (node (lf 13745371906056) (lf 4228358177) (lf 17248919729) (lf 15033262176)) (node (lf 55528894341157) (lf 6241787981) (lf 140754468831420) (lf 55528894341157)) (node (lf 7315234853) (lf 51682885550102) (lf 3195211) (lf 7315234853))))) (node (node (node (node (lf 286725) (lf 11879686285) (lf 136354476007576) (lf 3178833)) (node (lf 1155085) (lf 12416606375) (lf 60480052314150) (lf 15033172003)) (node (lf 972878685320454294) (lf 4161241120) (lf 1153052362330144976) (lf 15301697636)) (node (lf 95119098552453) (lf 6241755149) (lf 8188182590) (lf 95119098552453))) (node (node (lf 1089541) (lf 7449600047) (lf 1826911) (lf 3342701)) (node (lf 11745222791) (lf 16711622825) (lf 16712016101) (lf 11274993704)) (node (lf 12617777292) (lf 11953940561512599404548) (lf 2023603) (lf 12617777292)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 3318163) (lf 10846892702916925472774))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 53332622934096) (lf 9664380944)) (node (lf 1543675923) (lf 16845889723) (lf 68726792429613) (lf 136351522422836)) (node (lf 6509830169) (lf 1035941177349128326) (lf 141303956054201) (lf 6509830169)) (node (lf 26391030841352) (lf 12396644407632502292496) (lf 3244315) (lf 26391030841352))) (node (node (lf 2751537159) (lf 1532083) (lf 59380406698020) (lf 125354526933016)) (node (lf 10268893319) (lf 12685058221) (lf 16040714415) (lf 16912449603)) (node (lf 1351843) (lf 1679555) (lf 68727732019261) (lf 1351843)) (node (lf 1925293) (lf 14497235140) (lf 3211569) (lf 1925293)))) (node (node (node (lf 286739) (lf 15906218149) (lf 8255152219) (lf 3178845)) (node (lf 11611021453) (lf 16577405079) (lf 131407143297191) (lf 15435874339)) (node (lf 1269787) (lf 565315) (lf 1153052362061512880) (lf 15435915366)) (node (lf 125905424130181) (lf 15906480325) (lf 141304224751841) (lf 125905424130181))) (node (node (lf 4630683653) (lf 11745419407) (lf 6510338135) (lf 3309935)) (node (lf 1187857) (lf 136901614182553) (lf 1117020816129425576) (lf 11275165736)) (node (lf 14966546583) (lf 1026932878448541828) (lf 1859795) (lf 14966546583)) (node (lf 11342766215) (lf 14027448463) (lf 3178773) (lf 11342766215))) (node (node (lf 10134560903) (lf 97318390276241) (lf 1153045214564909264) (lf 9664552976)) (node (lf 945853788618670227) (lf 1548349) (lf 15906676941) (lf 15033172035)) (node (lf 1843361) (lf 5369282628) (lf 1121531562716496056) (lf 1843361)) (node (lf 128104447402121) (lf 15101206733) (lf 3211559) (lf 128104447402121))) (node (node (lf 22541666230281) (lf 29140480991253) (lf 128108474179749) (lf 136349643374616)) (node (lf 1237127) (lf 1135011022429913260) (lf 16040960209) (lf 15435874390)) (node (lf 1351717) (lf 1794255) (lf 68726725247036) (lf 1351717)) (node (lf 1053944579064430754) (lf 1769668) (lf 3277117) (lf 1053944579064430754)))) (node (node (node (lf 1335429) (lf 8707709976289488437388) (lf 16846119067) (lf 3342685)) (node (lf 13758472325) (lf 1107989974287270038) (lf 9076870068535266164902) (lf 1335403)) (node (lf 1532059) (lf 1614019) (lf 1007667) (lf 16643981419)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 3162371) (lf 6641602578041397330052))) (node (node (lf 13221568645) (lf 16040452239) (lf 12913153249393756520526) (lf 3219847)) (node (lf 97316510998665) (lf 4094124083) (lf 876643) (lf 12080144436)) (node (lf 855771900466610318) (lf 6912925767) (lf 16712130791) (lf 855771900466610318)) (node (lf 127005338427527) (lf 16040845519) (lf 3326229) (lf 127005338427527))) (node (node (lf 13355835527) (lf 797232803100295312) (lf 1153045214162190496) (lf 10200834072)) (node (lf 1243022085866012676) (lf 4094074925) (lf 139104127590573) (lf 15435874371)) (node (lf 10805780625) (lf 5369266184) (lf 8389615675) (lf 10805780625)) (node (lf 8560081976655523119240) (lf 1008921229322190992) (lf 3326247) (lf 8560081976655523119240))) (node (node (lf 84122371432583) (lf 29140413874196) (lf 1044961022799544484) (lf 12080021539)) (node (lf 18143619768329) (lf 1564859) (lf 16040730801) (lf 16912449622)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 1153060609606910140) (lf 29139809902597)) (node (lf 3288702989) (lf 51682885648454) (lf 3293509) (lf 3288702989)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 1567305453124927564) (lf 3318163)) (node (lf 9731956871) (lf 12416622761) (lf 128108608659625) (lf 16912769148)) (node (lf 12684845197) (lf 1613893) (lf 67076786634802) (lf 138555109113976)) (node (lf 1368103) (lf 6375989319) (lf 3227907) (lf 1368103))) (node (node (lf 882795696314450053) (lf 3288719377) (lf 1843297) (lf 92368640737296)) (node (lf 7674638256168252850316) (lf 12819341499) (lf 1925347) (lf 125356405981236)) (node (lf 999903581619536014) (lf 56630687883271) (lf 141303956299993) (lf 999903581619536014)) (node (lf 22542605918217) (lf 6510223439) (lf 3277079) (lf 22542605918217))) (node (node (lf 7305658333200028598407) (lf 11289668610479358230546) (lf 15504023779) (lf 10201096216)) (node (lf 1252013892092182534) (lf 11658900734477227950124) (lf 7449927727) (lf 1597547)) (node (lf 303139) (lf 647235) (lf 16980598971) (lf 303139)) (node (lf 385069) (lf 1794259) (lf 3260715) (lf 385069))) (node (node (lf 92918464454789) (lf 103366442524850) (lf 61029808136231) (lf 1335363)) (node (lf 17593863946248) (lf 4228259873) (lf 15906513073) (lf 15772418144)) (node (lf 55528894275589) (lf 7315529805) (lf 8255299679) (lf 55528894275589)) (node (lf 7315365933) (lf 16711950553) (lf 3244363) (lf 7315365933))))) (node (node (node (node (lf 155655) (lf 15906250925) (lf 1794139) (lf 3211601)) (node (lf 9731940485) (lf 12819308711) (lf 135805726957799) (lf 15033720928)) (node (lf 972878684850667656) (lf 4161142816) (lf 1153052362330144944) (lf 15772450916)) (node (lf 125905692598437) (lf 3984911095072614285324) (lf 8188051518) (lf 125905692598437))) (node (node (lf 1409359877) (lf 11879702695) (lf 53332690034775) (lf 3211631)) (node (lf 13892706439) (lf 16711622809) (lf 15638241449) (lf 123156577386536)) (node (lf 12819112091) (lf 15369609413) (lf 2056419) (lf 12819112091)) (node (lf 10847144907794593103878) (lf 4058707078566841466894) (lf 3326211) (lf 10847144907794593103878))) (node (node (lf 2617434119) (lf 97318524493969) (lf 53332622934048) (lf 123154966773776)) (node (lf 3422724115) (lf 12550824091) (lf 13429720636300764741676) (lf 138550545711156)) (node (lf 6509830161) (lf 5436399685) (lf 1153058410315186392) (lf 6509830161)) (node (lf 26391030824968) (lf 15101206735) (lf 3326235) (lf 26391030824968))) (node (node (lf 22541666164741) (lf 1466515) (lf 55531914428452) (lf 126454038577176)) (node (lf 1253527) (lf 139100905971885) (lf 131407143362735) (lf 16913031292)) (node (lf 1368227) (lf 1794253) (lf 68727664902236) (lf 1368227)) (node (lf 1532079) (lf 1769682) (lf 3227955) (lf 1532079)))) (node (node (node (lf 548883) (lf 12684992653) (lf 6376087579) (lf 3195229)) (node (lf 13758505101) (lf 12819259559) (lf 9076870068535266394310) (lf 15436374118)) (node (lf 155035032051730) (lf 581699) (lf 1153051262549885104) (lf 15772467302)) (node (lf 99517413499013) (lf 13758931085) (lf 17249050849) (lf 99517413499013))) (node (node (lf 4630814725) (lf 16040452263) (lf 6510338127) (lf 3342703)) (node (lf 1771031555610981269512) (lf 1116994424494424216) (lf 1925227) (lf 15771959336)) (node (lf 12819062927) (lf 1630279) (lf 1859763) (lf 12819062927)) (node (lf 15503532199) (lf 14966972615) (lf 3227925) (lf 15503532199))) (node (node (lf 11208302727) (lf 11879686313) (lf 1013431976446263456) (lf 15771762704)) (node (lf 29138736029715) (lf 4094124085) (lf 15906676909) (lf 15033983072)) (node (lf 10805780625) (lf 43985163288584) (lf 2056315) (lf 10805780625)) (node (lf 101716168319113) (lf 123709085556881) (lf 3227943) (lf 101716168319113))) (node (node (lf 1677860873) (lf 33538661720085) (lf 130307497435301) (lf 138548666662936)) (node (lf 1253401) (lf 1564735) (lf 16040960177) (lf 876630)) (node (lf 29140078370853) (lf 1925327) (lf 141304224768189) (lf 29140078370853)) (node (lf 1417261) (lf 52232641470487) (lf 3350935) (lf 1417261)))) (node (node (node (lf 1597573) (lf 1433647) (lf 1126021967331868826) (lf 3211615)) (node (lf 13758734477) (lf 1107986675349635222) (lf 9076870067985174806694) (lf 1925283)) (node (lf 1794203) (lf 1630403) (lf 811091) (lf 16644923512)) (node (lf 8412526040113757855906) (lf 6376005711) (lf 3187075) (lf 8412526040113757855906))) (node (node (lf 11074117765) (lf 8781505959783715618958) (lf 15101321435) (lf 83572547584016)) (node (lf 114908697043081) (lf 4228341811) (lf 1007723) (lf 13087703092)) (node (lf 999887088542466190) (lf 5839052807) (lf 2040055) (lf 999887088542466190)) (node (lf 15503515783) (lf 14966972559) (lf 3162391) (lf 15503515783))) (node (node (lf 11208417415) (lf 1466419) (lf 1859683) (lf 10939990040)) (node (lf 1237015) (lf 8389107765) (lf 9298226494919463764140) (lf 15436636262)) (node (lf 15100813465) (lf 647245) (lf 1007707) (lf 15100813465)) (node (lf 8560118005452542083208) (lf 1728595) (lf 3162411) (lf 8560118005452542083208))) (node (node (lf 92918464454791) (lf 32988905898004) (lf 1062975421309026468) (lf 12080930868)) (node (lf 18143619751945) (lf 1564847) (lf 17248919785) (lf 125359358771296)) (node (lf 55528894308389) (lf 1679437) (lf 140754468946108) (lf 55528894308389)) (node (lf 7315267629) (lf 51682885648406) (lf 3342661) (lf 7315267629)))) (node (node (node (lf 1335443) (lf 4228243495) (lf 1567320846489067610) (lf 3342691)) (node (lf 96216999387271) (lf 12416622745) (lf 16712016103) (lf 98967321215016)) (node (lf 10738679948) (lf 6778626117) (lf 2056439) (lf 10738679948)) (node (lf 56628003282983) (lf 7449731143) (lf 3252619) (lf 56628003282983))) (node (node (lf 1105927) (lf 3288703017) (lf 53332690051153) (lf 98965710602256)) (node (lf 7674638256168252850312) (lf 12685107379) (lf 2056427) (lf 126455917625396)) (node (lf 1318945) (lf 127007486173319) (lf 136905775325369) (lf 1318945)) (node (lf 26940786663433) (lf 6510223437) (lf 3293463) (lf 26940786663433))) (node (node (lf 1122313) (lf 1482931) (lf 1876069) (lf 13087473688)) (node (lf 1252047976952643590) (lf 12685107381) (lf 13503516619794991923246) (lf 1925315)) (node (lf 319523) (lf 745551) (lf 16846119099) (lf 319523)) (node (lf 483373) (lf 1728659) (lf 3309867) (lf 483373))) (node (node (lf 92919001325701) (lf 101167217918116) (lf 60480052543558) (lf 1597603)) (node (lf 17593863929864) (lf 4094042145) (lf 17248886993) (lf 136354475212896)) (node (lf 88253503491431971867082756) (lf 6241755205) (lf 8255299647) (lf 88253503491431971867082756)) (node (lf 3984766962290204639244) (lf 15101272217) (lf 3260747) (lf 3984766962290204639244))))) (node (node (node (node (lf 286727) (lf 12684992677) (lf 6376104027) (lf 3244369)) (node (lf 95117487743109) (lf 12819308695) (lf 128108608413863) (lf 15301640227)) (node (lf 7969822190145161576584) (lf 4026925088) (lf 1071986469257216176) (lf 136354743648356)) (node (lf 99517145063557) (lf 14027432133) (lf 7382745150) (lf 99517145063557))) (node (node (lf 4630585349) (lf 12819243183) (lf 6510338139) (lf 3244399)) (node (lf 13892968591) (lf 101716973658265) (lf 136904835899561) (lf 125355600674856)) (node (lf 14966595735) (lf 13758931077) (lf 2056403) (lf 14966595735)) (node (lf 11745435815) (lf 14027448519) (lf 3350935) (lf 11745435815))) (node (node (lf 4764917767) (lf 11879702697) (lf 53332622835744) (lf 125353990062096)) (node (lf 3422740499) (lf 16845856923) (lf 13429788191944845393964) (lf 704579)) (node (lf 1319065) (lf 4765294601) (lf 1153058410315186360) (lf 1319065)) (node (lf 97318121824421) (lf 123709085573265) (lf 3227941) (lf 97318121824421))) (node (node (lf 1677795333) (lf 1482805) (lf 486444291670442020) (lf 10201423896)) (node (lf 10268893319) (lf 16980091061) (lf 1076488969238724782) (lf 15033172054)) (node (lf 1466531) (lf 1925325) (lf 68727664902204) (lf 1466531)) (node (lf 1925295) (lf 14497235140) (lf 3277107) (lf 1925295)))) (node (node (node (lf 9518817198302440767492) (lf 15906349229) (lf 4501428942933745877018) (lf 3277149)) (node (lf 112711552868493) (lf 855785096216887446) (lf 9076870068535266394278) (lf 876579)) (node (lf 155037179535378) (lf 680003) (lf 1007715) (lf 136354877866086)) (node (lf 125906229502117) (lf 1062963875027648652) (lf 17249018081) (lf 125906229502117))) (node (node (lf 9463472261) (lf 12819226767) (lf 6376087639) (lf 3252619)) (node (lf 2951695242168969035784) (lf 1531963) (lf 893035) (lf 136350717116456)) (node (lf 14966546575) (lf 5839118407) (lf 1728691) (lf 14966546575)) (node (lf 11745419399) (lf 16040714439) (lf 3277077) (lf 11745419399))) (node (node (lf 13355786375) (lf 11879686289) (lf 1153045214564909216) (lf 136349106503696)) (node (lf 29138736029701) (lf 8389107771) (lf 16980484301) (lf 15301640259)) (node (lf 15100813465) (lf 4698177544) (lf 1024123) (lf 15100813465)) (node (lf 128105521225897) (lf 14027432081) (lf 3260711) (lf 128105521225897))) (node (node (lf 2751602697) (lf 32988906012708) (lf 1062977070778040516) (lf 11274616867)) (node (lf 18143619768341) (lf 516155) (lf 17248936169) (lf 1925206)) (node (lf 24741763391493) (lf 1794243) (lf 141304224653501) (lf 24741763391493)) (node (lf 3288703013) (lf 47834326425623) (lf 3178821) (lf 3288703013)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 68725987057755) (lf 3244383)) (node (lf 918828891648401540) (lf 1107989974287171734) (lf 15638257893) (lf 16644333688)) (node (lf 12550627475) (lf 1728707) (lf 811059) (lf 16912449643)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 3195139) (lf 8412490009117514285188))) (node (node (lf 13221601413) (lf 1450033) (lf 15101321423) (lf 9663963152)) (node (lf 6493974569610265067656) (lf 8254906427) (lf 1941739) (lf 12080300084)) (node (lf 999903581619568790) (lf 6912794631) (lf 2023655) (lf 999903581619568790)) (node (lf 8486285992611741450374) (lf 8781650092566125265038) (lf 3211543) (lf 8486285992611741450374))) (node (node (lf 13355901063) (lf 3959857203) (lf 6913040483) (lf 92369177608216)) (node (lf 47830433718291) (lf 8389107757) (lf 1957999) (lf 876611)) (node (lf 15100813457) (lf 630851) (lf 1007675) (lf 15100813457)) (node (lf 8560118009301034123400) (lf 6107619411) (lf 3195179) (lf 8560118009301034123400))) (node (node (lf 92919001325703) (lf 103916265447589) (lf 1062977070777794724) (lf 548899)) (node (lf 17593863946260) (lf 4228358193) (lf 15906709713) (lf 126458870415456)) (node (lf 55528088969221) (lf 5436448837) (lf 139105000063164) (lf 55528088969221)) (node (lf 4094009381) (lf 47834259308566) (lf 3162443) (lf 4094009381)))) (node (node (node (lf 1597587) (lf 7449468967) (lf 1567320846287716428) (lf 3178861)) (node (lf 11745239183) (lf 16711622837) (lf 15638257833) (lf 11274838056)) (node (lf 12617777306) (lf 5167947781) (lf 2023651) (lf 12617777306)) (node (lf 56627600613383) (lf 5302181903) (lf 3260675) (lf 56627600613383))) (node (node (lf 1543577607) (lf 3288702993) (lf 53332690051105) (lf 9664225296)) (node (lf 7674638256168252833928) (lf 12685107355) (lf 1941613) (lf 12080472116)) (node (lf 2214797329) (lf 126457663250626) (lf 141303956185305) (lf 2214797329)) (node (lf 26391030841380) (lf 53331750395921) (lf 3326231) (lf 26391030841380))) (node (node (lf 22541666164743) (lf 12550840499) (lf 59930162274341) (lf 10201251864)) (node (lf 10268893331) (lf 139100906021045) (lf 16040911055) (lf 16643981379)) (node (lf 417827) (lf 12175328519692063703106) (lf 1135045110511911098) (lf 417827)) (node (lf 10994736881380318609442) (lf 14698569875) (lf 3326251) (lf 10994736881380318609442))) (node (node (lf 92919001391241) (lf 103366241173668) (lf 60480052543526) (lf 704547)) (node (lf 828750302635278472) (lf 34088887386144) (lf 17248886961) (lf 138553498501216)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 7449862207) (lf 88255274378863047984037892)) (node (lf 11879686309) (lf 16711884953) (lf 3293515) (lf 11879686309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfca38ec33307e5 0x15da38fc3390852 0x148c14b47218596 0xb8c140428f851e) (w 0x974149418d831a 0x1c8e2a78584852f 0x25a392c5110b09 0xccc1a74727871a)) (q (w 0x1cae19983f88e53 0x123a396c4190889 0xf92397c5230a5a 0x1b407d473187b6) (w 0x10dc21a83728e67 0x1cde28c83f48e6b 0x15c439cc52707c9 0x37c07180208e77))) (q (q (w 0x173e31485ce8e7b 0x11f239fc51d0ae1 0x18cc2fc474188ae 0x1d161fe86a48e87) (w 0x1d1e15382a90d5d 0x16023a4c14f0201 0x1d361f9874b8a22 0x1d1c34e82ab0d85)) (q (w 0x170631985c08e8f 0x51c08346158c2a 0x16de2db80da820f 0x9ea3a7c1470265) (w 0x51c07f47518a46 0x1d560a381348ea7 0x16f23abc4c90af1 0x186c2ff45a38b46)))) (q (q (q (w 0x16f60ef835f0bba 0x9ea3acc5350a91 0xe8c3a6475b84c2 0xbb4149439f873e) (w 0x77c2d385de8747 0x1d360d5828e8bbf 0x15d23aec51708c9 0x51c080475f85ce)) (q (w 0x16e631785b88ec3 0x1d8e14e82a10d39 0x16fe06d85a70b7d 0x823b2c1ff03d5) (w 0x124a370c6970dc2 0x1da60d687678a6e 0xa3a3b5c2e704f5 0x9743b5476d834e))) (q (q (w 0x58c0b281d48ed7 0x1dc625f85788edf 0xa523b9c5550b09 0x77a3bac5210a5e) (w 0xebc27345dd8bba 0x1dde39283f489cf 0x1cf634086c90e79 0x19623bcc54f0ad1)) (q (w 0x9ba3bdc2a5053e 0x104421c477d82ea 0x4ec09983ad0823 0x1e060a283068eff) (w 0xf6c3c1c55d0a61 0x1e1e28985688f0b 0xfca3c4c51904e1 0x1d0c312478b8856))))) (q (q (q (q (w 0x1e3626e874386be 0x1e2c32f478f85e2 0xcb4141853107aa 0x1e4e18a83408f23) (w 0xf543c5479580b2 0x152c24487908f2f 0x1e4639c84870a66 0x94c3ccc1490275)) (q (w 0x1e6e2858503040a 0x1e6a3cec145088d 0xa2415181b1050a 0x1bc31a479b8a86) (w 0x1764317859a8f3f 0x157c29847a1801e 0x1e9617281ea8f47 0x1e923d3c175037d))) (q (q (w 0x4f409c42df85be 0xf5c20784450216 0x16642fc835f082e 0xbb417884dd0c4a) (w 0x196c33387230b02 0x42e1de854f0856 0x1e6414682f30f45 0x159a2ccc0d50cd2)) (q (w 0x42c33647a3897e 0x18d41ea85988217 0x42c1f9879d07f2 0xdac32f842b065a) (w 0xd041d683b10722 0x11e42c48059062a 0xe9c1d6879b0a8e 0x1e4418a83410762)))) (q (q (q (w 0x14cc02c848b0912 0xb542b3410b890e 0x1e4628784628b33 0x10523cdc25d04f9) (w 0xb2c13d4415822a 0xb8417481ea8f4b 0x1ea60ba846485c3 0x32a2d2c5a70b49)) (q (w 0x81c0f545a784c2 0xa5c13e827b05e6 0x97413d47ab84ba 0x1ebe13185308f5b) (w 0x140a3d8c26303d5 0xc0a102c50b040a 0xd423d9c14305aa 0x8dc18347b580e2))) (q (q (w 0x1ee60a481368f6f 0x3a3ddc0d501f5 0x32a2cec59d0b36 0xe2426a44138826) (w 0x142a26ac5050a16 0x44c09b47bd8772 0x1f06038834e8f7f 0x3da3e1c5df0c59)) (q (w 0xdfc2b247c581aa 0x6c43d882928f8f 0x97413c47c982ca 0x98c16185308f97) (w 0x6c40b281eb0f92 0x1f3e17685828f9b 0x1f2a3d0c7a103bd 0xa7c3cd47d1831e)))))) (q (q (q (q (q (w 0x17662ec81de8fa7 0xd7a3eac50f08c1 0xb740f547d78bf6 0x156c3d747d985c6) (w 0x142c102822503d6 0xc4040420582ca 0x1f6e103827a8f5f 0x48a3eec143088d)) (q (w 0xa7c3e547df810a 0x1c4036863a8fc3 0x1f9626984708fc7 0x3a3f3c5130b09) (w 0x9ea2c9c5950b26 0x97414f85958fb2 0x1fae06a83f88fd3 0x1fa60b281b10fd1))) (q (q (w 0x15d23f6c11506e5 0xbbc3e147ef85c2 0x16042c2822309ba 0x1fc606780fc8f87) (w 0x1fbe10285270fdd 0xdb41d387970409 0x16419683150682 0x14cc24584870912)) (q (w 0x1bbc1d387ee840b 0x5940d882050f26 0x14cc244848b00b2 0x1e5c2984205890e) (w 0x8162c482048f2f 0x3ea3f7c32908e5 0xdb43f447f380e2 0xd0602c83150682)))) (q (q (q (w 0x47a3f4c1750381 0xbb418147f58222 0x1fe604580ba8fef 0x1faa3fdc78704e1) (w 0x14643c547fd865a 0x200621584448fff 0x111a401c24f0175 0xf043ce48058782)) (q (w 0x1e663cc86510f3b 0xa34179855f0f2d 0x10ac38c832d0f32 0xca41f5428d8de6) (w 0x3ec06a828c8f2f 0xdac1d883ad00e2 0x42c0a184890a66 0x1e5410281ad0d62))) (q (q (w 0xdae03880fc851b 0xc1c11b87a30a0d 0xe9c2a7814305aa 0xa34243848b0216) (w 0xeb603887e8851b 0x14c2244c42b0d45 0x1e2a3cac3dd04ca 0x444065479987ae)) (q (w 0xf74403c2650f47 0x3c01180211013 0xd7c2fd862f0b36 0x3643cc88010832) (w 0x1c407d80d501ae 0x19cc35986bf0d3a 0x50c14686b70d8a 0x16418a832d02ca))))) (q (q (q (q (w 0xe441a082050216 0x42e02c8793035a 0x2e2102c51304e1 0xffc2a5428d80f2) (w 0x14cc2cdc2a50683 0xf92085c10b090e 0xffc2a2448787ba 0x202e08a811e8bf7)) (q (w 0x14c2406c1470275 0xc1a162c2c7058a 0x21414642c78482 0x203e15f82ea851b) (w 0x152a408c22b0151 0x3b43bd42a98552 0x205629985449027 0x151240bc29f0a8d))) (q (q (w 0xec43f6481987f6 0xc5439a813b026e 0x1fb603881c28763 0x118a40dc31b07d5) (w 0x207e139881d8a2e 0x11f2410c3fb0a91 0x2f2411c3f70a2a 0x116c2484825813e)) (q (w 0x2082413c5330932 0xc6c23a48298a6a 0x20b622b847e9057 0x20be02b80590529) (w 0x16f2418c2090245 0x1202419c4d909b6 0x8a40db48358a2a 0x20de29787750526)))) (q (q (q (w 0x20e6084803104f9 0x160241dc4d70905 0x1b0439a483d8a9e 0xcb424a47358d6a) (w 0x35414a483f89ae 0xcc1f548418336 0x211604f82349087 0xb22423c1b10521)) (q (w 0xc6c23242c98226 0x212e089811e9093 0x1d92426c3fd0205 0x13c2484765844e) (w 0x21462968278909f 0x15922d2c5a5001d 0x1bc1a948538a9e 0x215e0da829490ab))) (q (q (w 0x9f242cc09f0275 0x8a414a485b8322 0x211a42ec25d052e 0x14dc14b485f8a6e) (w 0x1f6e3ed827c90c3 0x48a431c3d1017d 0x115c2404865806a 0x1eaa434c33310cf)) (q (w 0xc6c01d47ab90ba 0x21b622d848c90d7 0x11d2437c54f0b05 0x8240cb48718a4a) (w 0xdc3934873806a 0x204602888108e4f 0x157a439c16310e5 0xc5419f455f897a))))))) (q (q (q (q (q (q (w 0xd0e18a8342867f 0x6da195c3130655 0x58c0cb41b782ca 0x64e0b18192832f) (w 0x6520ccc1630331 0x12e4273419582c6 0x205e29a881689cf 0x131a3b2c1630ec9)) (q (w 0x12bc26244c7895e 0x68e0ae81a2898b 0x96a0d2c15d0349 0xc2c191425b82be) (w 0x5f60ad817c8647 0x116226ec4b109b9 0x56c0bf44598966 0x1eb614f87ac82ff))) (q (q (w 0x1f22146c1530519 0x52c1d847c98a6e 0x20de29088368763 0x20ca1cfc431073d) (w 0x14dc3e648338962 0x16862d0800e8f9b 0x3a2cbc597001d 0x17540ef400f8b3e)) (q (w 0x17562eb81de8b3f 0x96a0efc5db03bd 0x179c12d45d78bca 0x96e2f4825a8bb7) (w 0xd7a2f2c5f706bd 0x17f41af45e78bf2 0x17de2ff835e8bd3 0x11621afc60106bd)))) (q (q (q (w 0x18c42da44598c3a 0x167e318859e8b6b 0x18322f2c6310bc9 0x18cc2cb45f98c66) (w 0x175631985d48b2f 0x16b22f3c6330bcd 0x18bc2e345ad8c5e 0x173631785cc8b8f)) (q (w 0x175a2f8c62f0be1 0x18a400745d78c5e 0x77e31481de801f 0x16a22f4c6290bd1) (w 0x186c2d845a98c36 0x17ce30d85f28b63 0x18422fec61b0c11 0x186c30c45ff8c36))) (q (q (w 0x168630d85a08c03 0x17222fbc61b0bed 0x17b42e245c98bda 0x174e2f685d28b8b) (w 0x822d9c5ed0b65 0xda401045ed8dba 0xc5e18b802086d3 0x82189c3130041)) (q (w 0x1b6c01046098cf2 0xc2618480208c1b 0x8218ac3150041 0xd8c01043198632) (w 0xdbe1b7802086c7 0x82308c6a10041 0x1b9401046198da2 0x187636480208c37))))) (q (q (q (q (w 0x82314c6d50041 0x1b34010462f8cba 0x18ce35a80208c63 0xdca010c6410041) (w 0x19f41b9401f803e 0x5600a83728c83 0x190200dc01b06e5 0x1a542f643738d2a)) (q (w 0x18260ac86088bdb 0xc22306c6930c19 0x5a418c43098cf6 0x11660b084588633) (w 0x1862308c6710c21 0x1a6c30d46198d12 0x1876340861c8c37 0x18ba314c68d0c51))) (q (q (w 0x1a14318462f8caa 0x18ce33a86328c63 0xa3a010c6390041 0x5d440f46398f92) (w 0x19760ba84688c83 0x19e60ba875d04dd 0x19f612c82570f41 0x1a5613a827102e6)) (q (w 0x9f43ed8031032d 0x6c00f86e08d43 0xc4a35ac715002a 0x9ba364c0e701c2) (w 0x14dc24846cd903a 0xdfc2de46d1835a 0x118c23284af03ea 0x1b6e19986bc8dab)))) (q (q (q (w 0xfe41ec83350b39 0x61c13e46dd87ea 0xc4a38ac25d0dcb 0x1f261f583e507ba) (w 0x71240ec1ad091d 0xc6c1f4481f80d6 0x6740cf87a090eb 0x21de0cd81be8f43)) (q (w 0x146a3b9c4270ee5 0x15fc22348798afa 0x37400785ba90f7 0x21f62ad8574801f) (w 0x77e16d81df0bd5 0x107a16dc1ff032d 0x7122f5c5e50c16 0x22c05b487f80e2))) (q (q (w 0x34c07c48818136 0x12d42b387169107 0xdc1954885895e 0x221e09183e9071a) (w 0x221a444c5530ad1 0x48c439827f0a5e 0x86410d858290e7 0x223612e827e9117)) (q (w 0x223e2f2861f098d 0x224625781f506f6 0x7d4447c4af111d 0x22562cf85e09127) (w 0x180a44bc02b08d1 0x7d426346038bca 0x164c2d580d29133 0x211617a88449137)))))) (q (q (q (q (q (w 0x2276186830b0f81 0x176244fc4b308c5 0xad615a88a18bae 0x37606e800101a5) (w 0x16442c184d70a11 0x153c2b0823705ee 0x5740ad81c09147 0x159425f88a2914b)) (q (w 0xee421d854f0ef2 0xb3c44448a38892 0xddc3ea8564914f 0x50c22248a98982) (w 0x22b602384809157 0x22be10d82171059 0x11f2458c45708c5 0x22b2459c39b0742))) (q (q (w 0xac23248ad808a 0x22de22b8460916b 0x225a45cc0710381 0xe04234489782ee) (w 0x14a42ba48bb86fa 0x177c31148bd84fe 0x160244cc4af1132 0x229245fc4b50962)) (q (w 0x155c2c248a580e2 0xe0423048c185de 0x231622b88ac9187 0x10b422383970b01) (w 0x227e257889e918f 0x159a464c2ef0605 0xeec1a848cb8faa 0x233e061889a919b)))) (q (q (q (w 0xd4a468c0390625 0xa40e048d38782 0x7c00d861891ab 0x1940e248d7802a) (w 0xbc418248d982ee 0x2376176858491b7 0x1372468c16311a1 0x155c2c148df8c4e)) (q (w 0x2841e480ba91c3 0x1f3e26b87ce91c7 0x23962fb86210989 0x2242473c62d09b9) (w 0x1f0c21e88a3084e 0x119411e850f08ae 0x233c0bb88d9112e 0xd3c1a980470726))) (q (q (w 0x3ec07e83eb0636 0x10ec076840300e2 0x1bb4363867f04ce 0xb3c46448918dd2) (w 0x8e411e85dc9147 0x23a6173888c9193 0x23ae27081b1091d 0x7c00a801b0c39)) (q (w 0x50c44848ed8dde 0x23be03883529123 0x15da478c8c10b79 0xc841a748f38ab6) (w 0x23de22b846491eb 0x160247cc37b0ac9 0x8b40f548fb89ae 0x14942ad8491091a))))) (q (q (q (q (w 0x23f62bc857509a2 0x2342249c4e10925 0x5419548ff8036 0x10b421385f69203) (w 0x10b421387d69207 0x241e1dd8446920b 0x9e21dfc3bf0891 0x2ea484c16702c6)) (q (w 0xb5c183490b8492 0x243e1e087dc921b 0x2ea488c08d0245 0x211a489c249013e) (w 0x1eec3d5484785ea 0x1bbc4488535053e 0x224603881430d02 0x234a48ac09b016d))) (q (q (w 0xa6c35348d380da 0x246603080fa922f 0xc7448dc4c108c1 0xe2e1c5832a923b) (w 0x188248fc8b3088d 0x225412149218be6 0x248e02e81d2912b 0x24961cb839308f9)) (q (w 0xc2c1a5491f923e 0xbc05d4927861a 0x8fc183402f817a 0x24ae21d85909253) (w 0x36a496c1f902f9 0x8bc054492f8b76 0x1842054c137026a 0x15c2498c0df01c6)))) (q (q (q (w 0x13242b849338b1a 0x215e29b8856926b 0x20e4019852f07cd 0x24de1d3879287cf) (w 0x412427c04d109d 0x118249cc295009a 0x6bc147493b897e 0x24fe03c8108927b)) (q (w 0x65a4a0c0730c21 0x422235c03908d6 0x65a4a1c1030096 0x15da4a2c27d0fb6) (w 0xf6c1f4494789a6 0x20d641a871c9293 0xbb406a828f0336 0xccc391894b8e56))) (q (q (w 0x13340c78470929b 0x14cc24e8546929f 0x1234085848e92a3 0x255622d847092a7) (w 0x11ba4abc4a30a8d 0x18424acc49908b6 0x209a4adc0e901d6 0x16244ab495d836a)) (q (w 0x257e1dc850892af 0x14cc24c845b12a5 0x14cc24c854692c3 0x35c06c85a492c7) (w 0x25963eb835f0dba 0x255a1cfc39f0749 0xf8a1d2c4c90e7e 0x8940db49678636)))))))) (q (q (q (q (q (q (q (w 0x1f4617187d092d3 0x4724b5c201016d 0x1112093c1270256 0x25b620b812b884a) (w 0x146a2a4c3ff0a91 0x25be188830f0a9e 0x249a4b8c3fd07c9 0xf4422849738772)) (q (w 0x29c09d49758b1a 0xc3c186878a92ef 0xc3c18683f692f3 0xfac019810092f7) (w 0x25fe02e834e92fb 0x2606185830d069d 0x260e188830b0f51 0x1a7a105c20b0325))) (q (q (w 0x10dc4bb4985913a 0x158c2bb86e292ef 0x158e25f854d0596 0x3fa4c3c3fb07c9) (w 0x1b2a4c4c14d00fe 0xb54137498b92f2 0x20862c78820931b 0x263e299849d0a89)) (q (w 0x74a40ac4991029 0x11c24c8c05d04a2 0x52c22749938992 0xc3c18683f2932b) (w 0x9de13b8470932f 0xd2a4ccc4230895 0x1204369499b8772 0x267e2938574933b)))) (q (q (q (w 0x1b1a4d0c4370899 0x269621189a387e6 0x26924d3c9730899 0x15c24d2c30f061a) (w 0xe1c1c483e30a4e 0x26a60a5844c8713 0x26ae188830d08f9 0x26b61e7808d017d)) (q (w 0x22524d7c2e70ead 0x141244ac6d70cee 0x1e2c36349b189c6 0x26d613282949367) (w 0x82e239820b08dd 0x7524dbc14f0205 0x39c49c49b9835a 0x26ee2c687569273))) (q (q (w 0xc3c186857f1345 0xff44d986ca9347 0xd024dec30f061a 0x6b414a49bf893a) (w 0x41601981049383 0xd022cdc5350b35 0x11321a0c5350952 0x53c4d349c38846)) (q (w 0x26ca4d2c9a5137a 0x2694365830f061a 0x269e0c4827c934b 0x64a4d9c5cd0349) (w 0x10ec20149bd8412 0x6b44ce49c5934a 0x2676188830d0336 0x1e4c029814b0275))))) (q (q (q (q (w 0x126c2478491075e 0x146c2bd89ab0da6 0xc3c14c82550a5a 0x26764ce84230622) (w 0xc0c12b82d31129 0x1b4079851b060a 0xd3c2bd84db1346 0xc3429b86d31356)) (q (w 0x2274188830b061e 0x174244ac9a50cb6 0x68c1e189c78bfa 0x249c1a784db00da) (w 0xd6c18689ab0902 0xd5c188830b0012 0x11c21abc9a50cb6 0x116c24d835b899a))) (q (q (w 0x7ac0c283570da6 0x22544ce82f505e6 0x2714365889d0d3e 0xfcc29c86d90cf6) (w 0xc3418783f701aa 0xd5e36389a50cb6 0x6b411b849f03a5 0x9a42b1851a912b)) (q (w 0x3cc0b58895060e 0xd3c232846100ba 0xc44185830f061a 0x260c34f89a50cb6) (w 0x158e186830f07ee 0x146c07782b70605 0x1754166825704e2 0x87c0bc81a30b96)))) (q (q (q (w 0x1b4c433847d08ca 0xd5c36789830ac6 0x19dc187830d07ee 0xc4418580090dae) (w 0xade36389a50cb6 0xad418182b31141 0xace00686d70cee 0x68c11e89a30609)) (q (w 0xacc0ee85db0b9e 0x3610f800d0012 0x146c00680f3069d 0xc3423e84810af6) (w 0x196c188830b061e 0xc341fb83f3134a 0x3615b86c7061e 0x196c14a829b1309))) (q (q (w 0xadc359825d134a 0x35400686d30a6e 0x3cc0d6898481e7 0x3436989a50cb6) (w 0x1b1c187830d07ee 0x3ce14d827a801b 0xace14d81890f35 0xade4d2889d0cb5)) (q (w 0x9e21abc08d0239 0x14122b1c18904be 0x15e417084e1048e 0x176e29b82908b9f) (w 0x81c36bc0390325 0x1494238889588de 0x162426487570ae2 0x120410f81a2913b)))))) (q (q (q (q (q (w 0x116c36848a188fa 0x7ac17088f2924f 0x6c00f862e91e7 0x7aa4c2c669002a) (w 0x15c410782bb8576 0x394147499d8aea 0x19f633e82709347 0x249a4d5c0e30ec1)) (q (w 0xccc24049278936 0x27260a680fe938b 0x19cc0ad815f1319 0x273607586089397) (w 0x27160b0815d1389 0x273e45284a50cdd 0x1daa329c8a50ca5 0x14dc42348a58536))) (q (q (w 0x274617a828e908f 0x21241f449d3834e 0x153c28d83d51093 0x5640af82df0d32) (w 0x27560b0815b0d22 0xbd414780e91399 0x9f40c389d5034e 0x1a1c14d825d04f6)) (q (w 0xa6c38a49cd8566 0x275621183f48e2b 0xc0a4ebc4bf08c5 0xbb407f813d0f4a) (w 0x70402e825d052e 0x2734337815b02ba 0x2714345415d853a 0x3940ae85370cfe)))) (q (q (q (w 0x27663a583f482bb 0x2734337815d0ca5 0x194e297827c82bb 0x16024e6c37f0695) (w 0x159a4edc54f0856 0xa9c4c449dd898a 0x124e0d4849293bf 0x278624783af0f25)) (q (w 0x1b424e5c15d1395 0x14cc4df49e393c2 0x14d4151854a937f 0x1dc616587708a97) (w 0x19cc0ad815f04e5 0xb2c2ba49e582ba 0x27a629383e893cf 0x32a4f5c2cb04dd))) (q (q (w 0x209208cc3dd0232 0x267c1f249ed848a 0x12fc2338686933f 0xfa42bc87570636) (w 0x5840ad89e70a4e 0x9bc4e586990596 0x574339815b02be 0x27be1d484528d0f)) (q (w 0x1a1c4e5858d0d31 0xf5c2aa851a8d0f 0x1dda4f8c16102be 0x111c4f9c2f901b6) (w 0x27d6215800b000e 0x11124fbc379083d 0x27c44fa89f713e6 0x16cc2da86130856))))) (q (q (q (q (w 0x279413780d10b56 0xc0af86870d06 0x272c0ad800b000e 0x22aa001c15d0ce6) (w 0x14dc43640078856 0x273c075868b0762 0xe341958609138a 0xfa417684d7006e)) (q (w 0x14441ea87250b02 0x16344f3400b8d22 0x2c28d85b58a9a 0x47c088812302c2) (w 0xb2c4e586990296 0x19cc0af815b04de 0x9ba005c00302ba 0x56c0ae86730b6a))) (q (q (w 0xcf449345b582be 0x1c400d868b0cde 0xe341958609138a 0xfb41f480fb006e) (w 0x1a442da851b07aa 0x454088812302c2 0x272c34c814b023e 0x57c0ad826f0596)) (q (w 0x2c001815d0ce6 0x27417a813a82c3 0x22c30481eb01d6 0x58409f8637010a) (w 0x444089800b0846 0x1a0c0a58123023e 0x57c13782cb000e 0x19cc0ad869102b2)))) (q (q (q (w 0x1e2a0acc00302ba 0x56e46383930a22 0x27dc1bc860b0bca 0x27c40a1815d888e) (w 0x272c34786770856 0x18da0acc1590006 0x108c09e813f12ea 0x564341800b02c2)) (q (w 0xe00189cb0d32 0x2762005c2630591 0x35429683f9107e 0x10ac29b828f0522) (w 0x57e0a1830682b3 0x58626783cb0a19 0xb2608a855f0a61 0x196a001c0030cfd))) (q (q (w 0xc4422c45b5934a 0x1826299895288b3 0xd021d2c5890749 0x55c1ab43418542) (w 0x18de15389a686af 0x173a249c49f0925 0x98431b45cf893e 0x196e251889c8c6f)) (q (w 0x1ea2337c3791151 0x7c47f467388ae 0xfa401c838a8cef 0x1d7c45e85790a4e) (w 0x1c43cf438b85ce 0x1a0e0bd82728cff 0x1a1e0cf805f0381 0x1a2e29a82a30a8d))))))) (q (q (q (q (q (q (w 0x1ef2347c29f0eb1 0x35c1fb469189ae 0x1d66199869987b2 0x7423afc4a90d15) (w 0xccc23e479f894e 0x21d241fc4570f7b 0xfcc1a5889d87aa 0x22ae38288d69153)) (q (w 0x22f626882e50af1 0x9ea46bc0410345 0x35c1fa48ff854e 0x269619983f692a7) (w 0x16a4d3c42b0e55 0xcfe11984e3067e 0x6c00a801f0041 0x27bc22749c58c9a))) (q (q (w 0x273e1e584509397 0x15a24f2c25d01e5 0x4fc49449e785ae 0x8bc10682ba9253) (w 0x4dc3aa811d023e 0x15542178580845f 0x1d560a881348577 0xc21784310b79)) (q (w 0xf341e3801493df 0x27ce29583e893e3 0x27d622383790889 0x20ca3e1c0030f85) (w 0xc34a48338006 0x1e8600187a08d2b 0x164a36ac0030da9 0xc2cb45938006)))) (q (q (q (w 0x169600185a48b2f 0x16822cec0030b39 0xc2ee45a18006 0x177e00185de8bbb) (w 0x167a2ecc0030bb1 0xc2ea459f8006 0x1b7600186dc8bab 0x23c2007c003001d)) (q (w 0xc2de48f18006 0xad600182b48b7b 0x77a464c0031191 0xc44d41df8006) (w 0x233e00188ce9137 0x259244cc0031131 0xc33e49658006 0x19f61dd85bc8007))) (q (q (w 0x1d7a4fcc3ff0cbd 0x17a4307475f8b12 0x16842ee460f93ee 0x16842e881a293f7) (w 0x189a4fec0c3115a 0xe7419a84dd0b3a 0x123a4ffc71d0f16 0x280622d81ad0936)) (q (w 0x280e37481750d45 0x28162ec85cd0345 0x7c00a801b0c61 0x16941af4a078df6) (w 0xeec197834a9413 0x28360ba82729417 0x283e0eb803103a1 0x48a508c5290ae1))))) (q (q (q (q (w 0x2172108c211041e 0x182c20d4a13853a 0xcbc1f94a158bca 0x165c2db4a178862) (w 0x28660bc826e8b6f 0x1f5a50dc29b0f95 0x1372212c429084a 0x69c3d84a1d8436)) (q (w 0xa8c29a828f0526 0x287e14e885a8f63 0x1b924e0c5371381 0x5d40e246e58536) (w 0x1252511c0711443 0x12f42b94a25835a 0x14dc5004573896e 0x289e21587229403))) (q (q (w 0x2072514c04f0f25 0x164246481d8a6e 0x16625d84b9091e 0x12e40da882f0929) (w 0x15cc38c4a2b8976 0x38407385ec945b 0xd4c0b5882a945f 0x20ae25d84b7038a)) (q (w 0xd9c1a7833311d9 0x15c2476c37106da 0xa62518c4bd096e 0x14dc24a87fd8ffa) (w 0x1f2e3e586c09467 0x1b0251ac5770e31 0x1b5c2374a3782ea 0x12dc0f186d788e2)))) (q (q (q (w 0x71c2384a398976 0x28ee1ec851a838f 0xee04283290075 0x15602a80511019) (w 0x12ec25e83d50a61 0x12ec29b848c901b 0x1643c94a3d8972 0x16651e836d0a6e)) (q (w 0x28f612e829d04f9 0x6fc0b581750d82 0x10bc06b8a08947f 0xfcc1fb8395063a) (w 0x20343da87c1007a 0x1b04196879304ba 0x7140cd8175092a 0x12e403888d90386))) (q (q (w 0x1b6425d84ad06da 0x1bbc29b86ad046e 0x290602c84970e0a 0x290e12e829d1289) (w 0x1ab40e281750d82 0xb545164a458e0a 0x16dc1fb4a2d8596 0x28b4137851904b2)) (q (w 0x19a436c8a430d82 0x29140348a43146e 0xcb43c98011007a 0x1c14356823706da) (w 0x28fa51bc6690dde 0x19a451b84950336 0x12ec25c85371482 0x1c1427f86ad046e)))))) (q (q (q (q (q (w 0x207202cc059092e 0x28d240ec4bb0972 0xc041658a3585aa 0x12dc25e8a34946f) (w 0x28dc3604a358596 0x28ac147825d05da 0x12540e7879300ae 0x12f429b81ad103a)) (q (w 0x12ec25b836d0972 0x289202cc059046e 0x289625d84b90a6e 0x281450cc2d31431) (w 0x1c6416a86c09457 0x4fc334857711fe 0xb2c29184b7097a 0x28de128864c91ff))) (q (q (w 0xc0411b88ff0609 0x268a47fc237146e 0x4fc51b4a3f8542 0xbb451f8669146f) (w 0x1b02520c237060e 0x29041658a3501e6 0x19a2079c52311fe 0x28dc18348ff947e)) (q (w 0x8dc51f8669146a 0x28d41804a3785da 0x269251bca37046e 0xa544068a4181aa) (w 0x164386829b04ba 0x28dc36080f30dde 0x7dc0fd846281e7 0x291611185bc946f)))) (q (q (q (w 0x1f72523c7250e39 0x9643d047dd8856 0x16744824a4984ae 0x29360a183049497) (w 0x1c141e184571249 0xddc2ce84770c0e 0x67c0b5802d0636 0x1ed40e181c5069e)) (q (w 0x1b6425b80710eb2 0x1643868333046e 0x181c1fe86688c0f 0x9ba527c6ef0df6) (w 0x1b04528c2d502e6 0xa3c14e88ad0b6e 0xbb428c851507b2 0x1b6439183f907e6))) (q (q (w 0x270c33480590e1a 0x19a4356814d07a2 0x3940f381e304a6 0x1bbc19986070cd2) (w 0x1c6452780590e1a 0x12dc1e885030b1a 0x94c05586fb0972 0x3cc35681e703c6)) (q (w 0x140e16b85bc8157 0x1b04303c1730389 0x19a42db829d00d2 0xa44b249c38db2) (w 0x1c44fa80fd038a 0x136414789c30286 0x354456858105da 0x14541eb83d90e4a))))) (q (q (q (q (w 0xccc38e83f90a22 0x12b405586ef0856 0x16438682370db2 0x20d2055c0f30d5a) (w 0x288c36040f38666 0x8dc152829f0cd2 0x2ac25187050d5a 0x2ac27f8829106b)) (q (w 0x10ac392878a9387 0x1c34199828f05da 0xccc21587eb00b2 0x270c37d80590e1a) (w 0x2ac25486ef106a 0x8dc3d28300906b 0x12aa3d2c28f05da 0x4fc326885b04a2))) (q (q (w 0x17b43a882cb060e 0x8dc33480eb01d2 0x1e9441a80ab00b2 0x26924e1c7a501ca) (w 0x1e9406a89c3101a 0x1e9637780590e1a 0x1c64391842308a1 0x50c16586fb0ae6)) (q (w 0xbb41828301027a 0x8dc4068a410532 0x140427f80590e1a 0x1bbc3d2829d0cd2) (w 0x1c447645738156 0x16438683e90636 0x15cc29086690d5a 0x2ac3d281cf053a)))) (q (q (q (w 0xfa419487048ae7 0x17b428c826f02ea 0xa3c07580e91482 0x193412886ad055a) (w 0xc0418382ed027e 0x1b0411b8521145a 0x20d437780590e1a 0x1e9605584ff0cd2)) (q (w 0xc02406c1cf0559 0x203414882ed145a 0x15cc36082370f4a 0x1e9605584ff106a) (w 0x3cc1ec819f0b6d 0x17b4011872b0e3a 0x4dc09d81110136 0xdb437d84390856))) (q (q (w 0x1c3437786d906e2 0x203609e80ed00b2 0xbb440683fd08a5 0x8dc183813d0602) (w 0xa3c0e786ad04a6 0x394516830105da 0x78c27f85010f4a 0x15cc360823703ce)) (q (w 0x30c39541cf8156 0x18c241859d0afe 0xc6c199834f0376 0xbc438285d908ea) (w 0x5cc0ba816d05de 0x9bc138830102d6 0x13fc12e86c1145a 0x12ec25b84ad0d5a))))))))) (q (q (q (q (q (q (q (q (w 0x1c3405582370db2 0x73c12a86ef00b2 0x4fc17688fe8377 0x193411b83070602) (w 0x1b020ddc1bb04a2 0x13fc0dd8a2d04ba 0x71a055c0ab039e 0x2ac25d84b70392)) (q (w 0x5ac14287ca8377 0x14409d82cb146a 0x6dc0a88301037e 0x15fc37d86ad04a6) (w 0x1e2c0dd80d50846 0x1c1428a89a507e6 0xccc43484810906 0x66c11b81e703c6))) (q (q (w 0x1bbc02c870d0156 0x1662ef862c80a3 0x2ae29a82a50a91 0x12dc25c80510a09) (w 0x71e2a785668377 0x17420e4c3330fd5 0x94e45081cf8b42 0xee42cd87dd0cd1)) (q (w 0x12dc25c80510a0e 0x163c37d42858dde 0x19a20ddc1bb050a 0x5ac13a42858a92) (w 0x1c7428a87bc8a03 0x1ab425481ba8a93 0x111c0a182848ae7 0x14241dc842b0a6a)))) (q (q (q (w 0x1bbc02884b70972 0xa1441486fa850b 0x5dc1908464850b 0x1f2e3eb859d0f4b) (w 0x36406b8445082e 0x1c40a180fb0e5a 0x4123eec6d9095a 0xd9c1f5832b01ca)) (q (w 0x13643ee86690a7e 0x162438c842b13b6 0x115c142858f0df6 0x128c382849d0e1a) (w 0x41637781bb0ae6 0x1bba142c2ed1345 0x15ce223853f8856 0x12e428483b90286))) (q (q (w 0x14425b81050a82 0xc1a3eec1bb0cd2 0x4fc14f86c1145a 0x1bec1e8864d0482) (w 0x12a428486ad0fba 0x150402884b70972 0xa9433481bb020a 0xb2c1384105820a)) (q (w 0x1506215894c8377 0x11823eec0cf0d05 0x2822406c465125a 0x95c1374835819a) (w 0x10b426c858091db 0x24b601588ce91ff 0x24ae08285611255 0x25361a883330ddd))))) (q (q (q (q (w 0x1b44a6881d0e19 0x141c1dc83d10c9a 0x253602884b70972 0xd44033806104a5) (w 0x1b6437783330eb2 0x22824d1c4570372 0x1841a483c3138e 0x115c492891d00da)) (q (w 0x136c19089fc9387 0xccc434883f069e 0x270c07d80fd0dde 0x270e38284570db2) (w 0xccc1eb842f07e5 0x18142f386ef138f 0x24944e1813f0786 0x1c1422b891d1346))) (q (q (w 0x253424f84a50e1a 0x1bec36c84ad0372 0xa406189fa929b 0x3f416b804905e2) (w 0xc140e288a301f6 0x90409f83070fda 0xee41e887b50c9a 0x270e03886d9095a)) (q (w 0x222c511c59f0c3d 0xc1c1c081f5098a 0x153c25687790ace 0x11ec1a74a2d9146) (w 0x1e8417b802b10de 0x22340b581c1038a 0xb2c16a82d70d82 0x3ec07e80c3145a)))) (q (q (q (w 0x1c436c84ad1146 0x293e22e86690d5a 0x21bc0b5847b0381 0x20ac18d82fb08ea) (w 0x12ec25b87b506a6 0x28543bc482b80e2 0xfcc17e842f14a7 0x5ac1ea81c5142e)) (q (w 0xc6c1bb847507d2 0x20ac3778333069e 0x12b423c84ab149e 0x1c408286d90976) (w 0x1bec35689c30a0e 0x12dc25c80510cd2 0x1142d088c89057 0xb543f487f1060e))) (q (q (w 0x3ec06186d9095a 0x226a527c07101fa 0x1ed41a980470642 0x295606180710db2) (w 0x295e0b8823d0389 0xe4c3e183f10ddd 0x36444d4a59895a 0x29643e083210dde)) (q (w 0x3f40618a4f14aa 0x153c36c88a301f6 0x1c3424b870514ae 0x12e402889c30a0e) (w 0x1de2527c071096e 0x10bc3f68a1505fa 0xcbc24a87c30336 0xc741f486ef0a42)))))) (q (q (q (q (q (w 0x1ed41a9832d0636 0x153c36c84bb095a 0x1c14527807114ae 0x144283870d092e) (w 0x1bec4e184b70972 0x296630183c294ab 0x1f0c1e1842f0c05 0x1602301c6d9095a)) (q (w 0x1bbc3018397072a 0x293c09f8a550cde 0x1c3424b870514ae 0x1c44e185071056) (w 0x1bec2a7894d0d5a 0x14425b84b91256 0x3a43d146038cd2 0x219a415c3dd04ca))) (q (q (w 0x1932495c19f0676 0x50c09f86fb07a2 0x12e44e18508929b 0x1f5a4e1c051096e) (w 0x111c20b84190736 0x16744e186fb0892 0x3f402380c30056 0x1ed4038835301f6)) (q (w 0x25341dc86d9095a 0x14425b84b90a12 0x1c341dc89a2929b 0x1ab42528705093e) (w 0x1442828509129a 0x19a430184b70972 0x1c7444e834e8c07 0x112244ec42b0666)))) (q (q (q (w 0x25361de835306fa 0x1ab4038889d0ddd 0x1c642c686fb0cd2 0x1143f4489d8c06) (w 0x224444b86c10b3a 0x10b42158905111e 0x1c436c84ad084e 0x236a44bc7050186)) (q (w 0x15542fb88f11192 0x230422383bb0f86 0x125c3828a57112e 0x1b64256889d0e1a) (w 0x1c44a680fd01f6 0x1bec33481430d5a 0x225e30187190b1a 0x111c023802b1495))) (q (q (w 0x141c1dc87b506a6 0x3f4061894d112e 0x1bec0a1807101f6 0x12dc25684b90b1a) (w 0x1c6433480510db2 0x1c6451886ad0c06 0x230c22448978c06 0x1bba44ec3bd063a)) (q (w 0x17ac22284090e3a 0x247c44e853f088a 0x50c36c84ad08ae 0x141c1dc85728a7f) (w 0x12dc25c8705094a 0x165c2f1457380a2 0x2276121806700c2 0x14fc386849f1039))))) (q (q (q (q (w 0x163437d81430ae6 0x1c6444b85710e32 0x19a425b84bd0c06 0x14fe17788e0897b) (w 0x15922b9c5370929 0x1692301c551080e 0xf92334c0d701b2 0xb442b3481d8806)) (q (w 0xcb451248978aa6 0x15c3c948c38e1a 0x6b4512828f11c3 0xcd42ce491f86da) (w 0x246606c89189347 0x270e17882ef0bb9 0x6da512c58d1461 0x14dc02a881113be))) (q (q (w 0x79c14b828f0276 0x12f4072829d06da 0x12f414e884c80ab 0x79e25e814f01ca) (w 0x1e82426c3fd0979 0x7140e1817302da 0x1bea4efc6d9095a 0x1bea512c719144a)) (q (w 0x25c0914a4b909a 0x293e29b8298812f 0x70c4ef819b0e1a 0x277e18082ed05de) (w 0x1fa4255819b0ae5 0x1c8c17d8a2d08ba 0x1e4c283844d0846 0x277c120864d07a2)))) (q (q (q (w 0x304132810100ba 0x12dc1b684b90bda 0x39416a80510976 0x4140f386c1029e) (w 0x25a4efc6ad097a 0xd9c0f1810100e6 0x53c07289df097a 0x25f425e82a1109a)) (q (w 0x12f40a780e5109a 0x53c5258102812f 0xbac25e80e5012e 0x79c0f181e90ac2) (w 0x26aa04bc6fb144a 0x1b9451741e780e6 0x422372c25d097a 0x1a8407f46fb82aa))) (q (q (w 0x14dc2468497109b 0x1e2c38e832d0e1a 0x39402a82ed0e4a 0x10ec21c84bb0972) (w 0x25c215837106da 0x25f612e84bd053a 0x53422383c10c99 0x12f44be89df827a)) (q (w 0x291a4bec0970856 0x2704386805505da 0x1b9425e82a704ba 0x10ec21c842b12fa) (w 0x277c04b837106da 0x15625e80970856 0x1c140ca886b0cf1 0x21405f84fd1472))))))) (q (q (q (q (q (q (w 0x44404d85ed00f2 0x78c0a282f90c9a 0x1b0404b84bd00a2 0x1c743e141958d5a) (w 0x8f42de855507ae 0x27d41dd8a35060e 0x4ec09b8195088e 0x1b6425682ed05e2)) (q (w 0xdc41b6843b0872 0x1ab404b842b1182 0x11920cac0550d82 0x1c143f48175068e) (w 0x123424a84970336 0x143c196870d0a6e 0x1c942c2878b0e3a 0x25c21584bb0972))) (q (q (w 0x12b40ca8a30895b 0x39435680550d82 0x2c40914195897a 0x142417683d30276) (w 0x1c6417585910e46 0x12e40f180e5032a 0x14425b836703d2 0xdb421d8439097a)) (q (w 0x15404b842b06e2 0x51c25e4051820a 0x143c23f405180a2 0x66c079870c80ab) (w 0x12f41508a3f123e 0x1e2c38e88c28163 0x10ac05882ed0e4a 0xefa028c051012e)))) (q (q (q (w 0x16ac06840978832 0x88c23f40b18b26 0x1443774105843a 0x17c06c80f880a3) (w 0x78e205851a832b 0xfcc0f4c39d1079 0xb9c43943678862 0xdc6261856686db)) (q (w 0x7040e282170349 0x12602481c0877f 0x12b62bb854d0b01 0x277225bc58d135d) (w 0x159a25cc61f0aa6 0x147424844bb8aa6 0x154e0fb81c4897b 0x9d212dc5a104b5))) (q (q (w 0xdc22f6c2d302f2 0xa74430437185ae 0x1ab614e876a8c9b 0x176225dc2cf0975) (w 0x14b414c46c19366 0x153446e82928db3 0x9446a46e58a3a 0x9401481c48ddf)) (q (w 0x1c1614e866c804b 0x9d2386c5cb077d 0xd7a38cc16d05a6 0x16141ce886b8aaa) (w 0x7d40e248c38b0e 0x9d40fd84c691ab 0x16a263c1750c82 0xac42c2491f8136))))) (q (q (q (q (w 0xb44476497d8aae 0xd7c2e981a491db 0x1224d9c32f0666 0xfc0e040498086) (w 0x12602483f7008a 0xa424dec0351379 0x9c24eec16702ca 0x9642d247218e42)) (q (w 0xcd4031834e93bf 0x28b62c686b8944b 0x11ba517c52508dd 0x7aa518c45b092e) (w 0x14431c41eb80a2 0x1f3602887cc8c73 0x13523d5c0510f55 0x14417044d580a2))) (q (q (w 0x1f6602887d885c3 0x1d921d8c0510761 0x14416f476580a2 0x56028801485bf) (w 0x7a00dc0510035 0x14447e401f80a2 0x2406028890091fb 0x26722cac0510b29)) (q (w 0x1442e7499d80a2 0x23ce02888f28b9f 0x8ba4f8c05113e1 0x14433b422f80a2) (w 0x14602887b08cef 0x1ec62da80c30b6d 0x18ca51ac0df0c35 0x3ac1474a39802a)))) (q (q (q (w 0x97414e827a9497 0x87c10e886e94ab 0x2976270884494b7 0x18a252fc1b10492) (w 0x298600a801f0036 0x28e600f801b1471 0xd6e252818506b5 0x12940c284cd08ed)) (q (w 0x298e01f835088ef 0x299600a801f0c21 0x9ba533c8ad1141 0xb4c2ee4a698a26) (w 0x3a430c4a6b859a 0x59c0b1827c94db 0x29c616985bc94df 0x2da539c2cf0605))) (q (q (w 0x48c09482e1048a 0x2da122c085023a 0x39c3a64a75813e 0x91c12681ea8e9b) (w 0x29e608981ea94ef 0xb84091811f0116 0xbd417981ea94f7 0x29fe22b88a094fb)) (q (w 0x1a72540c4d70e81 0x8442bb4a838d5a 0x2a1e088822e950b 0x7aa532c01b14c9) (w 0x1b42425c2e11096 0x292a544c9c10a5a 0x37c5434a4b8356 0x2a1e29b8a1281bf)))))) (q (q (q (q (q (w 0x2a2e07480eb0c61 0x37a546c0e90c5d 0xfc1a740df803a 0x28fa547c33507ee) (w 0x60453e4a9194fa 0xd4a50dc2df1436 0x13ac3b34a9386f2 0x2a5e0fc826e952b)) (q (w 0x28762c18a1d0601 0x2a662c683c508a1 0x1efe53e87bf03d5 0x2a1254dc88b0601) (w 0xa6417a8a7d05c2 0x1a32542c5250a5a 0x2a2254ec1671382 0x13245174a89893e))) (q (q (w 0x5fa517c935094a 0x5fe139827103ee 0x26da1bcc3790695 0x1f4c34b49b781ca) (w 0x1b8254fc1630cea 0x1242550c0eb01d2 0x2a8e25089e193c2 0x934552ca2903ad)) (q (w 0x1b4411883af03d6 0x14b414784a10e5e 0x2a9e29a829504c6 0x123a554c1850fc9) (w 0xf3435a4aab89c2 0x10dc35a4aad878e 0x2ac621b8a98955f 0x24d2440c0751101)))) (q (q (q (w 0x12942384ab38b1a 0x134c0f54ab58992 0x21443f281ea956f 0x76411282df0ac6) (w 0x108c38e41d583aa 0x1f963ec82808ac7 0x7560c4876f03a9 0xa0412f818103d5)) (q (w 0x92c440476f84f6 0x666008819890a3 0xc62399c13f0e65 0x75455a807d00ee) (w 0x7560c48637094a 0x1cbc1d78a771549 0x6b44e08a8904c6 0x27061788a9a9103))) (q (q (w 0x2a2606c806101f1 0x2a9a51ac0e31469 0x167430b4a9b835a 0x2a960d68aa28c2f) (w 0x186a028ca7d00a1 0x131255cc0e901d6 0xebc5144a239446 0x2af617a82989577)) (q (w 0x2a9255fc3cb08a5 0x129c3454aa58a6a 0x2b0608a811c894f 0x7460b1816503a1) (w 0x270a551c5331545 0x1e4c24a4ac38b42 0x98c55581ea958b 0x14dc53e82990a5a))))) (q (q (q (q (w 0x2a6e1518a9a958f 0x124e24982e111f9 0x2da47ec2e10ae9 0x58c55a4ac98292) (w 0x2b3647d86089597 0x1c0242ac3c110a9 0x9d2567c49d0946 0x1dc43204ad18596)) (q (w 0x954423477184ea 0x2b5626881ea95a7 0x14942ad88eb0af2 0x6c41704ad78aea) (w 0x2096124882495b3 0x2ac43b388e1158d 0x2b6e170814b0362 0x142a56ec00b03d5))) (q (q (w 0x29f414c822d044a 0x7fc2864adf83d6 0x11c2570c6d708e2 0xa620ffc6d703fe) (w 0x15642bb4ae381ca 0x1604177883295cb 0x23ac0f54ae78b0a 0x2b6a574c5250ab6)) (q (w 0x19541708adb89c2 0xba456d4aeb85d2 0x3940804adb85c2 0x255624b895495db) (w 0x2b36292854d1599 0x2ada577ca7d0c71 0x29f456e4ab78ab6 0x1ec256ec57709a6)))) (q (q (q (w 0x17c07d4af1808e 0x2bce0a1836a80bf 0x15e257ac2570b79 0x2ade1708575156e) (w 0x289255ec1b11579 0x2341c74af78636 0x2bee0b6826e95f3 0x14a455ec5371579)) (q (w 0x2bfe03986e095fb 0x29c05182331589 0x287e12e8a1e8467 0x5823a6c2a10e99) (w 0x5a456541618b1a 0x23ae29b88ea9597 0x16da44cc1f51131 0xa9c0ea45b78b6a))) (q (q (w 0x1dbe484876e83ab 0x8ca484ca6f0f55 0x51c11742338456 0xcfe270833e845f) (w 0x2202372c5290dc9 0xcd44d94881893e 0x230e18688c2866b 0x2a123e1c8bf0f85)) (q (w 0x4c12249b38a3e 0x124e24f8492848b 0xe2a414c58b1051 0x524428438b935e) (w 0xcfe116833e90a3 0x230a19ac30d0669 0xb8456e48c3917e 0x26ce0b489b2935f)))))))) (q (q (q (q (q (q (q (w 0x2572122c1490489 0x29f41484a85905e 0x15e42ad8ad495bb 0x7aa56ac2e10aea) (w 0x26bc292855b1552 0x2c0e03680fc9603 0x14a414c4b05827e 0x10d45574b078a3a)) (q (w 0xebe1d788e0955f 0x238650089271102 0x1efa500c36b0d5d 0x9ca42cca7d10b2) (w 0x25f40ef4b0982e6 0x29341818239047a 0x1e40804b0b8286 0x2c3e0a58450961b))) (q (q (w 0x21321e3c3c708a1 0x213614e825d01ca 0x114c22783cb155d 0x2abc2284b11829e) (w 0x1142db4b138296 0x263a58ac8230906 0xb7c3b74b178b12 0x81617c82048edf)) (q (w 0xa4a58cc435089d 0x255258dc51f0a5a 0x161a44ac45b112a 0x14b426b829905da) (w 0xcb406a84910ece 0x10ac29b878b07ea 0x2c7e1508880963b 0x163456584c90b9d)))) (q (q (q (w 0x3941508b1a8b9f 0xb7c43e81ea9643 0x7c00a831890fb 0x14942ba4b238036) (w 0x2c9e29b8ad6964b 0x2c9c17081b11639 0x14dc5688ad6964f 0x14dc0dd8ad695a3)) (q (w 0x1604463878e8377 0x2bcc34e478f8e4a 0x2cae52b87c29653 0x2c9c28c81bb1651) (w 0x162457986ae8377 0xdac35241bb8376 0x14dc40c8a00964f 0x2b6c56b4b27964e))) (q (q (w 0x191452f8ad49653 0x14dc09f8b29165b 0x163437e4b27964e 0x6ee0dd8b270b12) (w 0x1dc2593c14301f9 0x1bf42c6877182ea 0x1b0c357870715e6 0x1a120ddc1bb093a)) (q (w 0x12742c4881915e6 0x14dc0dd86970ce2 0x5d432a8ad08377 0x195c331849d0b12) (w 0x6ee0dd866b0cb2 0x1e8a139c25904e5 0x5ec00147a387ba 0xbc4568c5ed04ea))))) (q (q (q (q (w 0x3641fa4b2f8606 0x2cce4e183029663 0x1bd459ac58b1031 0x1040d24b378e0e) (w 0x2cee32d81ba9673 0x125c26488951375 0x212c2978846967b 0x2bbc550832907d2)) (q (w 0x22c091484b8d2e 0x212c5a0c2e9167f 0x280409e813f0c9e 0x212e0dd8b3b055a) (w 0x6ec425865b0cd5 0x212e21586e48377 0xeec1a4879912c9 0x14bc40e479980ce))) (q (q (w 0xb842688576903b 0x59414a4a0195de 0x212c5004b3b82ce 0x14dc59d8aef03c2) (w 0x14e407b80d5055a 0x56c2234a018376 0x28060a18a009687 0x9d44aa81750cc5)) (q (w 0x13442bb82cb040e 0x8e41cb88f0968b 0xbb418287730b0e 0x111c4fa8b450c72) (w 0x199c2da842b1096 0x18d231cc6570e32 0x4f40a28aef1682 0x291231cc6550c72)))) (q (q (q (w 0x27641eb8725073a 0x23044fa83f507f2 0x212e33385b50856 0xb2c1708ad304e1) (w 0x18d431780850246 0x4f40a280eb01d2 0x1c6431c80d51096 0x195c32c8655055a)) (q (w 0x1242db46398a72 0x6ec50086389097 0xa5426887cc8c73 0x15d42bc85270a52) (w 0x15e2500c537164a 0x28441d14a4589a2 0x2914165820f0606 0xab406a8b3b15de))) (q (q (w 0x1a921d1c5390a6e 0x18e41d1836b0b1a 0xa521d1c0f70376 0xb2c138825515b2) (w 0xab429b8b3b1402 0x2d045774a018a72 0xab459d8645148b 0x4fc2c685370a72)) (q (w 0xe8c31c8a01027a 0x18f2500c1bb01aa 0x280409f8aef1682 0x14e415680d51676) (w 0x14dc1d1813d0376 0x14dc59d8aee9403 0x280403880f895a7 0x29163388a449403)))))) (q (q (q (q (q (w 0x45409489f10171 0x3e4042805d023a 0x18ec52280d512b6 0x18e450086a5027e) (w 0x4f40dd8539055a 0x28409d43a38746 0xea405e49f1886e 0x7aa500c0a10276)) (q (w 0x190433184d3108e 0x15d425f85290ab6 0x190632a86570af2 0x9d40ba8b3d0cc5) (w 0x195c32c86390cc2 0x6c411a4a458746 0xb2c2c6864095b3 0x196429c82ad148a))) (q (q (w 0x6ec1d186390cc2 0xe8e250868a8377 0x11e41518a9d154d 0x15c3684639835a) (w 0xa62320c4a1154a 0x14dc4f1468b8fee 0x19c3f847f7835a 0x231c1788a7093c7)) (q (w 0x14441eb872504e2 0x2c7446089f50a32 0x643fb4a458856 0x29c629b8ad7164a) (w 0xc1c07e82371245 0x2a763428b2c9247 0x22fc58e830f1489 0xc3e0d681430856)))) (q (q (q (w 0x123a280c5011245 0x14942a68b070f9e 0x14dc56384d10aee 0x17412286448f9f) (w 0x2a2c07b80f9027e 0x1a140d687cf01aa 0x94452e4245861e 0x4fc342864505c2)) (q (w 0x9d40b589230286 0x9160d682450596 0x2c7428883d70f1d 0x1ae40a1842b13ea) (w 0x11e412286bf0d66 0x1ff2122c1bb035a 0xbb426b87670e5e 0x2c7428887250b02))) (q (q (w 0x29c2187c5370856 0x6b428082cb0b1a 0x14940b4899c8a03 0x123c55d86d08f1f) (w 0xc0411b81d30f1e 0x14dc14c8abd05da 0x13cc3b3478f835a 0x108c19681d308a2)) (q (w 0x3e439b83f700ba 0x3543c744f38a32 0x9d412a816b09e6 0x6b453882cb04e2) (w 0xc6418a86d089e7 0x29f40c189b88da3 0x3ac07486d1050e 0x4f42c684f28f1f))))) (q (q (q (q (w 0x163459444f38a02 0x6ec27986750a6e 0x29ac5684245848a 0xbc417c8ad089e7) (w 0x91424f81ba8a03 0x1a0c190875c848b 0x9c232468382f6 0x127c5758ad68ffb)) (q (w 0x91429b86550b1a 0x127c18749238376 0x95c138499d835a 0x248c4ce86609373) (w 0x176a0ddc2450376 0x135c17684950a5a 0xfe44ec8725065a 0x2cd2122c53707ea))) (q (q (w 0x7bc18349238a66 0x1672522c2d304ea 0x6a456a4a5d80d2 0x28a43b34a7182ca) (w 0x2a6427d84eb03a6 0x58227dc49f08a2 0x1e4c480801914ee 0x123c24883e909be)) (q (w 0x1494293855b0ab2 0x1e4a514c49f0a3a 0x2a5454c84fb0332 0x2ca20ccc49f08a2) (w 0x24da27dc6890a6e 0x1384563850b01d6 0x124c56a82e9048e 0x6b429b849f15ae)))) (q (q (q (w 0x28ca285c6850927 0x1494294854d11f6 0x124a46ec54d11ba 0x2ac40cc843506e6) (w 0x133c2ba82e90296 0x29c42e78a290ae2 0x5444ba41998a16 0x156448083e88a17)) (q (w 0x19c456d45cf8a4e 0x1b360ba86cc91f7 0x12fc27b84fb11f6 0x173c2ba85710596) (w 0x52c4e78ab108a2 0x13ee12081c489ef 0x108c27bcb3d09ed 0x6c00f831291f7))) (q (q (w 0x24de194832506e6 0x1b941f4838d024d 0xfa2093c5270b9e 0x240400f85cf862e) (w 0x1b961b9801b002a 0x1b9426781270ae1 0x2cf427b8437086a 0x13de0d88ad4824f)) (q (w 0x2ac429680eb1589 0x14dc0a5884715a6 0x240627081b103c2 0x49e15688fb024d) (w 0x1ac09f87bb15a5 0x1a1456a8a9d03c2 0x66415681270d4a 0x49e0d6830e80d7))))))) (q (q (q (q (q (q (w 0x2b4a0ccc99d00d5 0x9142ba80d505d2 0x59427b424591ba 0x1eee0a1830289ef) (w 0xab421584f70489 0x27ca035c06b0332 0x3c44bd41998636 0xe7446f42459302)) (q (w 0x1b761fc89d90dba 0xc4a46ec057051d 0x3ac3e748df8652 0x14ac55587f705c2) (w 0x127c29b840307ca 0xefa47dc685035a 0x172c37a83bf82ea 0x2a3c4238597135e))) (q (q (w 0xc6c293852f07aa 0x100c03883eb07ca 0x1a9434286cb08f2 0x33c2c688fb055a) (w 0x1ae03581bb019a 0xaec3b982f113fd 0x23ee1dd896507ae 0xa4c4fa82ed1185)) (q (w 0xfd406a80ef0cd2 0xf9429783d50f16 0x10ec0678403132e 0x23ea461c5370856) (w 0xab446148fb8856 0x1ae0dd806b133a 0x2a62386c5970e19 0x17bc19148c38296)))) (q (q (q (w 0x28a62978abc92f7 0x2b5424982ad1201 0x28ce03586751203 0xbd4156881d0bb5) (w 0x28cc56a84f70926 0x17a249c06b0cea 0x35c47d405f81b2 0x50c03886ef01f6)) (q (w 0x27d417681590336 0xab434e8b0b088e 0x28b42158143133a 0x1afc0dd85610926) (w 0x1c92035c06b0d66 0x1b744ec83f50446 0x6ee1ed841482b3 0xcc3c744938ab2))) (q (q (w 0x2a8c29689f30bb6 0x6b43c7ca8b01d6 0x248c34286390546 0x1ac25081270942) (w 0x128618d893a824f 0x2ba422a89f30ae2 0x2b5459b81e111d6 0x12741fd86850cb6)) (q (w 0x14cc29c8b170b12 0x1fca093c12700d6 0x23ec223481d8286 0x33421588bf129a) (w 0x27660388923819e 0x2b340b281b111f9 0x162424e842b061e 0x2c5a035c06b024e))))) (q (q (q (q (w 0xc6c3e0412787f6 0xc0c17788c891fb 0x66c2ed4a2d860e 0xdc01980b88bb7) (w 0x10bc1eb83f49467 0x56457883f294e3 0x2a3e2da842f07ae 0x163403586551201)) (q (w 0x2c62da80b09203 0x240603589010cc1 0x2af454ac14914f5 0xfd442a80d50c6a) (w 0xfac29783d50636 0x100c215865507ca 0x1ac4ce86570876 0xf641fa49019202))) (q (q (w 0xc3a54ec0b10f62 0x1624093866109ee 0x1ae480806b093a 0x2bb2480c2a1136d) (w 0x26c05c4aa38066 0x1f9c2a68720954b 0xf741f447218b0a 0xc5c18983e2954f)) (q (w 0x6c00a801f06e6 0x114c4e587310796 0x2aee2c683fd1397 0x2b160358abd829e) (w 0x2b362ba8afd15a9 0x2441f48a2903d5 0xe341f44091806e 0xcf42938a071453)))) (q (q (q (w 0x13d427784950aee 0x18c40da87cf1366 0x44c08a8acd0122 0xb2c4048123023e) (w 0x1b32048c5370d0a 0x24d42b886f5097e 0x13d643a867889df 0x2a3c50b80491411)) (q (w 0x146412c802b063a 0x5d43be867904ea 0x225409146cd8b6a 0x255424b86d70412) (w 0x1b3437a845b0992 0x1be407684790122 0x1a140728b1f0d4a 0x206c33c409180d6))) (q (q (w 0x239e2ef88e68f9f 0x24603581470121 0x242547c4c912a9 0x2b1435c4091958a) (w 0xcac1f140918122 0x2b5e1ed83e2959b 0x132444ac4971129 0x1484297829095b7)) (q (w 0x2bb628a83f295d7 0x13d2577c3c10c91 0x21d432e4af18596 0xf5428a884895fb) (w 0x4cc208813a9093 0x193a208c09f1402 0x66c4344a0180da 0x15d258ec2911617)))))) (q (q (q (q (q (w 0xa64583825513d6 0x148429e83e493d7 0x28bc2ac89368a7b 0x156449a4a2f926a) (w 0x25844ac84df126e 0x149c27749618992 0x12fc57e44ef89ea 0xb2c2ba85790a4e)) (q (w 0xa277c4ef15fb 0x275c4994a899512 0x13d43be85270a2e 0x1ed227acafd02ea) (w 0x1af436d883f0d22 0x1a4635d869d0956 0x2c4257ec4f50d11 0x21044344b1187fa))) (q (q (w 0x7aa420c33307f2 0x156c5548a771362 0x26c625284c90a4a 0x9d40bc86831511) (w 0x1cec26786e49513 0x10d420a4b1f8e62 0x2ca62ac83db164b 0x28ba461c4371185)) (q (w 0xcf424a49b19362 0x2bc20d9c4e50366 0x149413b44e58a4e 0x24d41d287570cb6) (w 0xfaa13bc4a30992 0xfec22b873b0942 0xe9427a86a8874b 0x112a1d2c3fb162e)))) (q (q (q (w 0x2c7c1ea83c50ac6 0x712250c3fb130e 0x128456745638cfe 0xfec414853d0a8a) (w 0x261e1b983168a7b 0x22c418e8a37111d 0x115c0ba86730efa 0x21f645e887c945f)) (q (w 0x28ba51bc38b0d71 0x20fc28c83d709b2 0x277c5174acf8e3a 0x28aa4efc42f06be) (w 0x2bc64628a2f8a32 0x20fc395871d09b6 0x2c5e46088bf10d2 0x15842158979159e))) (q (q (w 0xbd43bf8494963f 0x26cc56a823309c2 0x14dc072814709ee 0x19c4354823380d6) (w 0x168c53549b384ce 0x2762596c6cd01b6 0xfd40618b2d0286 0x2b5410a88490092)) (q (w 0x10ac45f868d0ee2 0x1f0a3b8c97902ea 0x15d4424854d142e 0x3b436682cb05a6) (w 0x22fc133877100d6 0x2c7c4d981750856 0x1b3427786a48d9b 0x5cc535826e89df))))) (q (q (q (q (w 0x3b406d85b70b46 0x1c94176828f055a 0x67c06a851907b2 0x1cac38e819b033a) (w 0x1c0c133853901e6 0x1c02366c6a70856 0x1bd434486cd0466 0xc12119c26709de)) (q (w 0x1c743e144ef8472 0x26ce1eb85550ee3 0x2f402e8a5711e2 0x2b5410a8249013e) (w 0xeec1e0863d0292 0x19d422389f50772 0x2766359842b0d7e 0x1e458fc0730c65))) (q (q (w 0x202417a82490822 0x196431e80e515aa 0x276409e8143028a 0x21324ecc6750d3a) (w 0xe2c4ec484d829a 0x1bc27d49d98466 0x9f4322816b09f7 0x974352829d109a)) (q (w 0x8cc4ec8a36909b 0x27641c586ba93b3 0x27a42b842338466 0x226413588b093b3) (w 0x2a72135c30715a2 0x19452b4b2d804a 0x13be17884ee966f 0xc1c1dc82370a11)))) (q (q (q (w 0x39409d4b3d888e 0xeac1d483c90c6a 0x92457186348757 0x2b8c32a4b41844a) (w 0x14245a08ab702ca 0x4f40a181450756 0x160417684d7167a 0xfa449b842b0b0a)) (q (w 0x149c28e84c91422 0xb2c49a85590a9a 0x7aa55bc2330eae 0x2f41008b3d8492) (w 0x198432280a1029a 0xee402e807100de 0x24dc199834b069e 0x2b6c37b83e90636))) (q (q (w 0x2adc352868504ce 0x24d42ac855b0a4e 0x1d5c55b8a370466 0x2ce40df42018466) (w 0xac4254233838a 0x146412c873701de 0x19e40ba877d04ea 0x28de1c5806a9097)) (q (w 0x270c0ad89b30bed 0x8f4181844713ea 0x1eaa4d9c42b060e 0x28623d5c29d01ca) (w 0xd143e181790eba 0x1e2c5418b170ebb 0x56c30783d70aaa 0x15844fa8445088e)))))))))) (q (q (q (w 0x2ade24486ab0d3e 0x202420880791281 0x250618082ed01ca 0x1cc00d83c90179) (w 0x1fd408a8611011a 0x2d0608f87df0246 0x30c0bd80470161 0x1c94390826f0f16)) (q (w 0x1a7417d87e70eee 0xb2c2b782e71282 0x2a5404f82491682 0x19c409e81450c76) (w 0x3b421d82010912 0x1dc22b7c6a7156e 0x1c861eb855505a6 0x7ec3b8c34508d1))) (w 0x1aac39081df03ee 0x50c223815b1182 0xf5c3c5877305e2 0xefc6570d4e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(3,53332488675353),(5,137451705696443),(6,14563614787),(7,3173137230899041058820),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,26391030702085),(23,7674638256168252850309),(29,1031414484353220741),(36,391858250309730311),(40,1121490876557967510),(42,67627347927078),(44,1652879341253935148),(47,391835709717291015),(53,1139537711398584407),(72,1139537711398125655),(75,563003284902903825),(84,67102983767830900373586054),(85,17181909145),(88,108097937136992260),(110,84030527453283572114432018),(111,122056529354899),(121,56631157776422),(130,56631426015279),(131,972878684850667656),(133,1121523314164293729),(140,102816283803795),(147,139104932913377),(149,436899747497435168),(172,3763559177234906529796),(173,436896998047211552),(174,2515281263461055165612601863847968),(175,53330340872217),(176,1139538264174731440),(190,10773132750418941878276),(191,88255274419400942389723140),(198,101167217877125),(201,810742502202318980),(202,391835709247488007),(203,1026915284316102788),(204,1859653),(209,1324083581899038726),(210,1324114368627269638),(217,9076838540037728886919),(219,1035923583082487942),(221,16779034843),(227,8389492796),(228,83020040880215),(231,1328598175166021636),(232,1044936280432255139),(234,1139536611954204825),(239,37886405701054768080645120128199401512),(241,441403896880578610),(243,118757524643975),(244,68725785616455),(245,102266259734690),(255,71335183677961894102442152),(256,9445872499601592754263),(258,553977392339886100),(261,70126147164355531113824388),(264,15906218144),(279,999888188054118550),(281,10847144908894574551076),(290,47833252306965),(297,255045269358210324930184134660),(301,19949416080169151068422148),(309,11327819769023137955605046455165370258604431769606),(313,29139474219027),(315,1153060609539743912),(322,101166211080255),(326,936832844864536709),(327,104465954029718),(331,1107989974287294614),(340,9187586561773535666329),(345,15369412777),(346,32038858743756181790359570),(347,548905),(349,7382720599),(354,1108009767241474203),(355,32988100558865),(356,76171403451734880096239771),(365,1026918033095172228),(367,1139514621721690274),(368,139100905914530),(388,80273342496835),(391,1044962118283829335),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(401,1459221259950268420),(405,125358017388676),(410,32039855025575894637199399),(415,1076456528276422791),(416,16711491737),(417,126457663250566),(427,123708816703633),(429,125909249401001),(431,15053020595190753755202),(433,923326993851793540),(435,68725315878991),(436,932334193106534532),(437,22542136057876),(438,1139536062198382752),(439,986377388634980484),(440,68727664844845),(441,119860593524899),(444,51132458647620),(452,1153060607324987597),(453,17181941941),(463,4058707082415199346758),(465,140754200354985),(466,77380587629357577762807861),(469,7711671372397800521744),(470,454892702174330905),(471,16040648855),(472,1013422079700615318),(479,88859811332358983263518726),(483,9445746397715132317841),(499,65288783476248604302188677),(520,554654568070324189892155941000),(521,9261251928781256573075),(522,137453853434066),(530,119687567288493311217205314),(556,224307217989731),(565,1049447026616762533),(571,125907236135081),(579,1769619),(580,92365487071272),(585,16980361435),(592,77380587629359230855471191),(595,140754200338601),(598,1139540460714180702),(603,139103590686901),(604,117270416639039205540323372),(605,8389492795),(606,9261310487124506099878),(610,1639370194458083372),(611,110016824832366882230444052),(618,77380550686333686760472748),(622,1648378493358686254),(626,1130507417097248809),(627,131407076188334),(631,3154452512),(633,1000287592003346619396503273478),(634,9445872500146851717161),(635,140754468790439),(637,2751758353),(640,262473816140699861310733713414),(641,2535563670948496279326199804018734),(645,139103322226833),(670,77380587629359230855446615),(671,901179),(672,828731057825914967),(676,60480052510807),(677,136904768684201),(681,274745968568901640),(687,138555311210682),(689,684626311419076644),(695,626466574848915578998275891240),(697,1071983720075411622),(713,1751936540138848260),(714,828761849185288354),(715,1769950938648330244),(716,68727664902197),(717,16712007833),(718,1787965337157812228),(719,1751958533056086060),(720,1823994134176776196),(721,3318039),(722,1842008532686258180),(723,945855437886111891),(724,3318031),(726,3252501),(728,3318037),(729,3350805),(730,548888),(731,108099036648620036),(732,3252503),(734,262470492037476332793191841836),(735,1841985443277717510),(736,3219739),(738,3350811),(739,3252517),(740,3350821),(742,3252519),(743,882794597205459076),(745,3350823),(746,1769972931565568044),(747,1787960941393371154),(748,1783483730447679532),(749,1040435979876712487),(750,1819512527466643500),(751,1842030525603495980),(754,14352044320389790793794),(755,14499618272979467206722),(756,14794766178158820032578),(757,37480611536681379444654146),(758,55528894341140),(760,3252549),(761,3318085),(763,14942340130748496445506),(764,3219805),(765,1153058410315186329),(766,3318097),(767,3318109),(768,3318111),(769,68726725271643),(771,238717171281231877),(772,9187550532977523703905),(774,80273342496875),(775,307041169708493862060008505410),(776,756685010740740136),(778,2875675),(779,1580799754298769412),(780,1026900988382969956),(781,1134987379439861884),(782,80273342496854),(788,1035908187637710950),(791,684627416702812184),(792,1008886589873487968),(793,810728206269186100),(795,1031423831812808851),(796,136904701190294),(800,1121523315976249495),(806,1040435979675181206),(809,116010826244260),(813,1139547610291798184),(814,486444289657053225),(820,15089828501747556081668),(823,68726255394893),(825,463926291520200745),(827,981897982156251301),(828,454900949786730537),(830,2150175605558518084890695901233196),(831,83572547723273),(833,55528894136325),(835,463893304023654407),(837,9076599816268303269920),(839,140754200232117),(840,42540326472220347031800517598516772889),(842,2150098844208105591415721020260358),(844,47833453633555),(848,8412544059460740776073),(854,16980025497),(858,1117012568181407864),(864,32040297616812779986280454),(868,887298197302730884),(870,564551437263133211360760619061),(872,70126220694607953212260484),(874,2048766033420227578026672261546020),(875,71335183677961894102401192),(876,1108010315654938774),(877,1035926876180766772),(878,30831076779908355902849028),(880,1116972980930379896),(882,125358956986572),(887,22542538678277),(893,1013428675763445896),(898,1135008823070654488),(902,252559716803036370987714134020),(906,12148088965),(908,29140078370836),(910,56631157776466),(911,463924093772251215),(912,3468397761257477218357),(913,8389378110),(914,6308913214),(915,108313439240333),(916,56630687858696),(917,56631157776406),(918,563003286044123168),(919,1071984270166614182),(920,1794264),(921,1677901841),(922,1013432525396541492),(923,51682885394454),(924,2056408),(925,140754468831448),(926,84122774044758),(927,140754468921580),(928,60480052568134),(929,13540387581146570522690),(930,977373488384573480),(931,833250051756556328),(932,1013428673683046536),(933,7382745171),(934,104464947290247),(935,855768601864618126),(936,135802304004277),(937,101165338640520),(938,8302034716959037333646),(939,140754468774076),(940,56630687506451),(941,103366442524819),(942,302088200920698645909099569205),(943,16980582569),(944,118757524684936),(945,101715093651496),(946,105015844151461),(947,1071984270166769830),(948,1071984270166769833),(949,16980050101),(950,855785096015585430),(951,9334881263145949929634),(952,486444290529615908),(953,6510305342),(954,116010826121366),(955,51682885484566),(956,8389361724),(957,136901613223960),(958,454896551270432809),(959,8265037665812069138574),(960,53330340872209),(961,9076816018191502762162),(962,1108009767845454002),(963,68725651243059),(964,45633759518740),(965,53332153090118),(966,274854729019115366590001463342),(967,41376927459829558516576475483181604960),(968,67627213692964),(969,13826056326),(970,137455464104083),(971,15369699461),(972,2150175606767665287957705822248969),(973,12349513892),(974,6510329873),(975,75264081708555524902273188),(976,2150190453584585897409895756611588),(977,11946606739),(978,55531914207237),(979,454892702644117542),(980,454917442998018089),(981,135252078248089),(982,16711647413),(983,756695457309204614),(984,108099036849946628),(985,563003283896442905),(986,43985163067417),(987,11878760480),(988,999903581216882833),(989,53330475188249),(990,60480052543575),(991,8191138089631076319382),(992,38487470710809),(993,549495235941089324),(994,83015275585556),(995,563017029805252677),(996,118758128533636),(997,17614319710183555543598510614759227398),(998,69823804956923239918264470),(999,972833048876195881),(1000,125906430894253),(1001,16711590052),(1002,67627213692996),(1003,14610298737421724516418),(1004,103915996954786),(1005,101167217918125),(1006,454892702778204165),(1007,103364831617157),(1008,136901815607460),(1009,92368640614409),(1010,828761848916770978),(1011,6308741171),(1012,454892702174330888),(1013,83019436843078),(1014,26391030841369),(1015,1044961022799282309),(1016,238708374114467845),(1017,22542136057878),(1018,12617777299),(1019,1044962122310951046),(1020,7674638263316085088398),(1021,563000534983155732),(1022,454917440850173957),(1023,53332152991795),(1024,53332488675360),(1025,7674624745369370738828),(1026,53332622442513),(1027,14094090387),(1028,1228947),(1029,14698381472),(1030,88255311515560969450618884),(1031,1135011022027194523),(1032,113260906021007),(1033,136901614051380),(1034,1153058409308528856),(1035,140754200363189),(1036,1153058410315186401),(1037,1769541),(1038,53329065615382),(1039,216195324518277137),(1040,136905708282040),(1041,495452589698629654),(1042,936844940499099784),(1043,1121523316177813670),(1044,139104932864184),(1045,147),(1046,60480052568102),(1047,1107994922089595015),(1048,103365704196256),(1049,33551491928950896100589612),(1050,17614096554156082120614521895129235460),(1051,69521019982594984262156422),(1052,65288783476258500376731781),(1053,131398552305702),(1054,8389509214),(1055,60480052568151),(1056,74355727109816184658968663),(1057,14496637061),(1058,1071953480082833553),(1059,127005942497455),(1060,6778675236),(1061,30528845325001400544206881),(1062,8412724203445164384352),(1063,9076843046387410083975),(1064,95119098388615),(1065,8389492828),(1066,53330877685777),(1067,1040432680938946695),(1068,8191129076934129139857),(1069,1031425481885761669),(1070,1107986675551035542),(1071,1040435979876712623),(1072,1040435979876737174),(1073,8301827554674377588872),(1074,103365167284357),(1075,56631627399206),(1076,56631627538470),(1077,15053097165180512075842),(1078,9076870068535266418886),(1079,8389509182),(1080,1130533264211607716),(1081,1026924081281564832),(1082,1720389),(1083,91812442480676),(1084,499953440211329074),(1085,499952890321297440),(1086,1153060604975890594),(1087,26391030824985),(1088,1040432680335065238),(1089,83417800127395165368287236),(1090,16912310332),(1091,125358419968160),(1092,68725651243067),(1093,8187682863),(1094,12617949348),(1095,37480722203628425615786028),(1096,8412530502476195242009),(1097,37480722203628425615786033),(1098,8707903660211597377704),(1099,68726724976693),(1100,4575283464424686755886),(1101,2435204416456364179460),(1102,1338760365869130634451910846971913),(1103,7181475876),(1104,10847149439983603220486),(1105,8389091360),(1106,16980025513),(1107,8389361723),(1108,51682885632070),(1109,1026940575633997924),(1110,56631425687559),(1111,56631627227183),(1112,59380540940324),(1113,56631426277455),(1114,454917440850272261),(1115,59380540940356),(1116,22542538801177),(1117,55531578957860),(1118,140754468380845),(1119,876638),(1120,770107),(1121,16980385999),(1122,56631627014151),(1123,67076719501344),(1124,1819512527466668073),(1125,563009333827764284),(1126,53331616120840),(1127,2435204417556077133828),(1128,108312969494662),(1129,53330877554705),(1130,490917101146767368),(1131,1324083581899038729),(1132,454889953395154949),(1133,3221610528),(1134,896320791800758407),(1135,1031432627436011654),(1136,1040457420353380514),(1137,932341890627543180),(1138,269902968788186869195566759980),(1139,33551602663459632861003820),(1140,16980025508),(1141,127558852821167),(1142,68723436593188),(1143,43985028849689),(1144,262471701406026817888745537580),(1145,1139540459775164578),(1146,55530034888709),(1147,56631627382820),(1148,563017029805285453),(1149,2150175604651823720179721805381636),(1150,108306593292313),(1151,67077122302031),(1152,123709555024025),(1153,14942340134597927993410),(1154,14610298741271156064322),(1155,53332622827552),(1156,135252279730326),(1157,7674633752568625479820),(1158,68722698330144),(1159,53332622385169),(1160,112712559624337),(1161,936844940499099788),(1162,6493974569610130817159),(1163,1026922432013565992),(1164,47830903496711),(1165,563005485335814212),(1166,68726255534157),(1167,7305658333200229924999),(1168,2990405),(1169,240186664193149317618755346440),(1170,56631426162767),(1171,127008962560169),(1172,32988368936977),(1173,463926292795170823),(1174,2545947948336170573830),(1175,1801453046631383046),(1176,756688860172288040),(1177,139105000063201),(1178,140754468946149),(1179,125908712800453),(1180,9076770962951627808903),(1181,130298906689604),(1182,855785096015429767),(1183,7969822190145161535621),(1184,37221954019397681673255357092771266600),(1185,972878685320454279),(1186,8412544059460740776068),(1187,1139548160047677613),(1188,1794244),(1189,6788865741569619705919),(1190,53331481591816),(1191,1044961022799421613),(1192,140754200355000),(1193,423386199231766547),(1194,129757876101284),(1195,1139547611433050296),(1196,1121526065091354820),(1197,92369111253032),(1198,1121523316177813639),(1199,1153052362329686097),(1200,9445872513349716844641),(1201,1153058409308528824),(1202,2150168177918503742550628370685956),(1203,14497235013),(1204,1035925232349929606),(1205,57128128270896396512624776),(1206,563003285842878496),(1207,8389156914),(1208,15101214873),(1209,1712195),(1210,1139534415682338961),(1211,8301967182757513920662),(1212,6510272579),(1213,1747451636101980164),(1214,6308732987),(1215,9194487876),(1216,548872),(1217,55529833930793),(1218,981897982155882520),(1219,65894242622850078675615876),(1220,828755250437603473),(1221,15033098307),(1222,68723033915428),(1223,140754200355032),(1224,8560050449808729710601),(1225,1139538264443338916),(1226,140752589668568),(1227,6308945987),(1228,1153045214162190431),(1229,14026326084),(1230,127004935200855),(1231,140754468667580),(1232,1013428677374501024),(1233,14647106646730057334788),(1234,56630687973398),(1235,56631359102998),(1236,123709958062288),(1237,118757524570247),(1238,923334691372802184),(1239,1139548160047562914),(1240,9445872514449093763234),(1241,32040113279987428274544672),(1242,1107986674544197779),(1243,123709555146905),(1244,32989308690452),(1245,139103590686908),(1246,98967322140813),(1247,136904701313177),(1248,8187772975),(1249,222108462866476),(1250,981897982155816976),(1251,6912958551),(1252,828746454143213704),(1253,140752589619360),(1254,59928753053766),(1255,1153045214564819104),(1256,101166815166614),(1257,101166815191190),(1258,122601385639958),(1259,130298906689572),(1260,140754468831428),(1261,68726859505751),(1262,135252682408099),(1263,11327819769023138341022827847027423885527131144196),(1264,9076843046387410321542),(1265,29139205824517),(1266,12617949353),(1267,68727664771117),(1268,2056388),(1269,633901773748859185507483426852),(1270,7674633757517434462344),(1271,262472003526792244406432153644),(1272,8301967182756507205777),(1273,1859780),(1274,53332622811168),(1275,1567320846287716433),(1276,136903760986136),(1277,262463237744553761983627837444),(1278,2089330845372795292462036887445508),(1279,2251587654785923644575542805676036),(1280,1116971880478351369),(1281,1026913079789002789),(1282,32038674249289998237229062),(1283,1008926177124515936),(1284,262470492037476332790507159556),(1285,53332153065540),(1286,454892702778335252),(1287,8560118009301034123397),(1288,140754468831411),(1289,1107985025880760470),(1290,32040076413534073967444034),(1291,5839142991),(1292,55528894382125),(1293,9334912788343341523106),(1294,13503566157190258999356),(1295,125906229338245),(1296,454892702644117512),(1297,32947139744644019507281964),(1298,47833319546887),(1299,68725987008574),(1300,14094540941),(1301,2150185499406392676243147325759494),(1302,1819512527600820256),(1303,2150185506962363529786115645300742),(1304,129757876101316),(1305,7674732831760427630725),(1306,1134991228871409788),(1307,1153060608331153495),(1308,981897982156111924),(1309,549493036447842323),(1310,12148048025),(1311,104464947396761),(1312,83020040822866),(1313,1026920232118329476),(1314,29140078297108),(1315,56631157776446),(1316,2150190453584401461496005454520324),(1317,104465954054279),(1318,53330475089945),(1319,1040435979473961110),(1320,562979093835227141),(1321,309517049897745085402662322236),(1322,12617949337),(1323,55528357437448),(1324,262472305868950137102397882384),(1325,8388993063),(1326,14647012054641986838534),(1327,15503581329),(1328,1035947774888738918),(1329,43985162919943),(1330,981897982156013608),(1331,10847149439983603220503),(1332,67623992074276),(1333,1819512527668027438),(1334,1026903737162039396),(1335,12349513891),(1336,6107619350),(1337,68723637968928),(1338,6494042131851214160008),(1339,102266461036706),(1340,95669055668379),(1341,1139506374109298833),(1342,12819202210),(1343,10847149441632870662150),(1344,131398552559686),(1345,1139503074969550888),(1346,75264709109552351578308743),(1347,1040431031470203030),(1348,2150185508171584528834970257661972),(1349,123155436830816),(1350,684630165481881624),(1351,139103724937380),(1352,774712055781671065),(1353,51132458631176),(1354,139099899183249),(1355,490925348289396781),(1356,1139534415682724000),(1357,1121523312150986902),(1358,3468379712220525805572),(1359,10939727924),(1360,136349576364152),(1361,972885832146034821),(1362,7674566190327542120583),(1363,1605779),(1364,9335097462319832473769),(1365,9076843046387410395302),(1366,9150598490336890331256),(1367,1117016417612955768),(1368,139103322103968),(1369,139105000005857),(1370,1139536614974103716),(1372,138548599619708),(1373,139103321718937),(1374,16980385945),(1375,1153045214162165920),(1376,14698152076),(1377,32038969473756369778688004),(1378,1139537714418712663),(1379,8560329676284295921814),(1380,792713258540826760),(1381,139103590228131),(1382,1026939476390805636),(1383,307040263309295073963719172137),(1384,262473816140686350512724017158),(1385,127005942448278),(1386,140754468323490),(1387,14698610884),(1388,8781690615065086386318),(1389,9335092958717722132648),(1390,9076626844464614523042),(1391,5192905995159528256576300774604950),(1392,633896635297792662644333117608),(1393,1107989973884518553),(1394,139104060399804),(1395,36876037950913222093062188),(1396,76473819464163364680597666),(1397,116011228922022),(1398,54432134520902),(1399,1035907085978312785),(1400,17614360282428286724493957822606008343),(1401,53329065615380),(1402,2150158270771006118239079124811820),(1403,108307734142983),(1404,1062963875027648657),(1405,270245118056177705),(1406,77380587534781985252089897),(1407,74959046177398833338679416),(1408,9335097462316342780066),(1409,17593863929873),(1410,1677885457),(1411,138001461330070),(1412,238718270792957957),(1413,91816133959767),(1414,7969714099905612619909),(1415,140752589668560),(1416,1153057859149439096),(1417,9445849982155896750200),(1418,33249260460533138571018244),(1419,3800484194429417463848),(1420,1153045214363582624),(1421,124807321944214),(1422,74355948497807898758127703),(1423,54407307243950137368674356),(1424,124807321821337),(1425,124809201172684),(1426,137454054760658),(1427,53327991832584),(1428,16980386011),(1429,36876001088952471222820872),(1430,28412966710607934780514310),(1431,262473816140686350511784493062),(1432,423386199231766535),(1433,1819512527600844832),(1434,1139547611433074913),(1435,454888304127713285),(1436,1324114368627269641),(1437,135252279582870),(1438,837766849014022289),(1439,103365704155281),(1440,465518653706192695874917875752),(1441,436900846740561952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675972,get4 s2675972 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675972 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7c56880cf13fd 0x7de32b80d70d56 0xb9c446816b0ee1 0xc1c44c81f70d3a) (w 0xbc415d88c103be 0xfd43c580470ee6 0x111c0ad860f07ae 0x1c355814313ea)) (q (w 0x1a9c24485610d3e 0x3fa0adc56f0cae 0x96405841df80e6 0x15be032866883ef) (w 0x1d023b8c0650fe1 0x224c23449ff8672 0x2594190817711b2 0x1045964893932e))) (q (q (w 0x5d426387a7038a 0x10440428b1e898f 0xbd412489131012 0x18f433a8a7b01ca) (w 0x2324263836d0f4f 0x4f40a283b91182 0x17dc22284430c3e 0x56c2b085eb0bca)) (q (w 0x2ade21d80ed0b6a 0x18b40df85d31671 0x1f0c26e817114ae 0x31c0bb825a963f) (w 0x115c23d851b037e 0xbec17c884b163e 0xbc41fa83f3008e 0x1c741a48b2a818f)))) (q (q (q (w 0xb9c0a3887284b7 0x31c12d84469097 0x23042aa87730576 0x56c55b83d707e6) (w 0x1f0a55bc0ed0b6a 0x2c7e0b8850f08ae 0xe0445d837d08c2 0x118458f84689657)) (q (w 0x2cac221837b06ee 0x11a645f815b156e 0x2ade234832f1151 0xe4c1cb874b0f15) (w 0x11a62158469156e 0x2324263836d0cb1 0x187c22288c1027a 0x224c2f285eb0bee))) (q (q (w 0x265c234815b0ac2 0x230406344c7917e 0x110c20585810b0a 0x187e1eb8997088e) (w 0x187c1eb825b07e5 0x131c222840b02b6 0x187e120881e84b7 0x15543b980c70575)) (q (w 0x131c1eb825b1182 0x2d0c063c99702b6 0x199426c89fe84b7 0x4f40a1836d00d6) (w 0x31e23480c704b6 0x19641bd83770cb9 0x50c595836d0886 0x31c1aa89f5027a))))) (q (q (q (q (w 0x31e215846902b6 0x26cc16986cd0f85 0x17ac20586ad0d76 0x56c2b08b43088a) (w 0x31c21586cf0e06 0xbb426b8ad884b7 0xccc3b982bb0e02 0x1c0c22188a90bd6)) (q (w 0x1862234c42b0d9e 0x234039832b154e 0x924489828d017a 0xcbc234428d813e) (w 0x27c14683b91152 0x5143238a7b0492 0x1a242b0825b027a 0x2d0a12dc0c70856))) (q (q (w 0x8f43e144698856 0xdac47d871d004a 0x35c0a1844708d2 0x26ca263c42b07ea) (w 0x10ac0a184690e42 0x5ac30f86468cbb 0xb9c1b6888d0292 0x11142f5865d0d76)) (q (w 0x50c234842b0ac2 0x1c0c367825b0cc6 0xcaa0adc0c702b6 0xfa408e825b810a) (w 0xf2445583db022a 0x198c3238a7b051a 0x1a2409e8143028a 0x10ac0ad837513ea)))) (q (q (q (w 0x135c28340c7818e 0x116c56d81ff095a 0x13720adc4c9092e 0x1c94146c5810446) (w 0xfbc36e44ad8a22 0xd4c45480690666 0x1c9428885810446 0x19761ea83e90636)) (q (w 0xccc1ea8967069d 0x299c1fc46cd8e3a 0x1b7638e83330a2a 0x1aa40ad82671505) (w 0x8f42a9830682b7 0x1c741a4815b0f86 0x183c1eb840b07e6 0x16d406385610776))) (q (q (w 0x111445f89f501da 0x56e21584470772 0x154e24b81b50ecd 0x1e5c38e86110d52) (w 0xcb4404843b0806 0xfd41f984d701aa 0x11a430783d70576 0x31c29c85610d56)) (q (w 0x2d0c2f54721932e 0x22fc4cb89f50ac2 0x135c2a9862e8e97 0xaec24387970cca) (w 0x131a2a9c3d70e3a 0x154c45f899713ea 0x102c21d85390806 0x1d2c1eb83f3065a)))))) (q (q (q (q (q (w 0x56c0638721088a 0x10ac223844513ea 0xbec52386a882b7 0xb2c173894115b6) (w 0x31c21d82491682 0x19c454a809f027a 0x131e0ad81450c76 0x9c1ec80630b25)) (q (w 0x282c30583f306a2 0x107e2f5841f065e 0x29f42a9c2490821 0x2b6c3468649135e) (w 0x13242bb82e905ce 0x5ac13f87a68c17 0x2a740fe83ab0e32 0x24dc17682fb05f2))) (q (q (w 0x15b41f485850f86 0x149c294854d0ab2 0x19741fa80d50c16 0xd4c199805d00d2) (w 0xe0c1be8a250696 0x110c20f83550702 0x16d40a2813d0ac2 0x31c263815b0286)) (q (w 0x7f621d8201117e 0x2bbc54a82150669 0x7140b589550d1a 0xd2446088c90386) (w 0xef445f84c90666 0x289452e834e866b 0xf541ec83e90636 0x17dc3eb833507e6)))) (q (q (q (w 0x16d40fe83bb077a 0x31c263815b0286 0x1ab436d41fd917e 0x6940df816b12aa) (w 0x137438c862d0ba6 0x1f0c17882fb165a 0x13240a185850b02 0xfd4023871d06ba)) (q (w 0x7f42aa83d707e6 0x696263815b018e 0x261438e81b30cc9 0x14841ea852b07b6) (w 0x2a541f583e5064a 0x121c3cb862f0caa 0x18d421d85390806 0x31c0d28143028a))) (q (q (w 0x1c02063c42b02b6 0x168c06d415b933a 0x1cac02283d90ba2 0x696079871d0dba) (w 0xf5c2e585f913ed 0xfca0d9c71d0dba 0xf5c2aa815b0eba 0x11144fa860f0366)) (q (w 0x22fc0dc8b43088e 0x173447f87d683fb 0x1c7436e851107ae 0x22d43d84335917e) (w 0x28642f681790a2e 0xfd41f987c3008e 0x1f521c1c3d70aaa 0x14042f68585111e))))) (q (q (q (q (w 0x11c1a280db0186 0x189425683f507e6 0x17ac2f385bb0886 0x22fc2da83830bd2) (w 0xf6401f85b681b7 0x285c1fc83510642 0x36c1dd832f1416 0x7f40dc833502b6)) (q (w 0x143c3e1403f8b6a 0x56c45d846102f2 0xe041be834b0666 0xfc1aa83bd0886) (w 0x2674577403f81da 0xf5c1fa80d51312 0x11144fa83350c1e 0x3b42da8b43088e))) (q (q (w 0x36e0dc8763117e 0x1d8c4c4899d0c91 0x8c0ac415b8372 0x694072815a83fb) (w 0x158401f80db028a 0xfe07680c70372 0x1af206dc0e51311 0x56e0dc876311c2)) (q (w 0x135c16987b70a0d 0x17ac20582bb0f86 0xeec0d9815b117e 0x111c22289f50772) (w 0x3b42da81b90ac2 0x2b2c0ea84c9094a 0xcd41de88a882b7 0x36c32441a58666)))) (q (q (q (w 0x6e40d282a111c2 0x51456580ed0b6a 0xfe01f80c702b6 0xd441a580270645) (w 0xfe215803e81b7 0x56e06780cd0b49 0x19940d2c9f50669 0x31c0dc826700d6)) (q (w 0x1dba0eac03f0b6a 0xa6c32a83358eda 0xd145258a8c868b 0x31a1a2c7150536) (w 0xfc0ea8659114a 0xa454e41d58856 0xa617c827104de 0x1cdc1fc87770676))) (q (q (w 0x1c9445680288707 0x1c741c185190a2a 0x75403586590cca 0x31c452842b007e) (w 0x1fc40bd87fc8053 0x7563f885a082f7 0x31c0dc81b30889 0x3f20d9c561088e)) (q (w 0x111c4cb87991246 0x6cc38586bd13ea 0xfe01f806b0052 0xfa0d9caf504e1) (w 0x50c06388a50856 0x1ac33240298052 0x1db45258a6c807f 0xa6c45e887d14fa))))))) (q (q (q (q (q (q (w 0xe0e4f9846e818f 0x163432b84f50cc5 0x102e2c6838a8757 0x24da1d5c3ab0cb1) (w 0xccc3e0441f9562 0xc8421889de88c3 0x24ac37c86cb159e 0x19cc0ba88b106fe)) (q (w 0x16da256c0290ac2 0x131e38e872b07b2 0x2c5404d80c10c61 0x108c176857f0276) (w 0x6f441d85068183 0x131c0608301046e 0xee4034806f0c8a 0xca4512834b069e))) (q (q (w 0x13241c183330636 0x30601484ad0dea 0x29f40f582bf026d 0x2fc05e820d013e) (w 0x131c3228423057f 0xd3c02e806900de 0xe0e1998685144a 0x22b413781730b6d)) (q (w 0x1cac28c851507b2 0x90430344dd8e3a 0x18142f883c30646 0xd441bb85e70fae) (w 0x1bc15f86448b47 0x13f41c185a300ba 0x1be436580c109fe 0x39419984ad0d0a)))) (q (q (q (w 0x137421784310846 0x30601480ed0596 0x53418382410c89 0xa416580c1027a) (w 0x7ac0478a068183 0x2fc05e809f0142 0x1a1402e806f0c8a 0xafe2d1834e811f)) (q (w 0xee404784ff03fd 0xfa418d834b069e 0x149c2ad8559028e 0x132406085770a4a) (w 0xccc35284ad0dea 0x23e01482010d72 0x306218842f057d 0x198420180710d9a))) (q (q (w 0x1b2c29c8333011e 0x1a9435c84ad0df2 0x266c283408f8052 0x894116831b08d6) (w 0x29f416f828f07d2 0x1f6c13d84c90a42 0x9f4072884d0f56 0xa412e8685053a)) (q (w 0x1c440d834e845b 0xccc11686610806 0x23c01486a50a72 0x8b60a4836c811f) (w 0x23e014808f0ded 0x1b921c1c33311f9 0x124c0a589cf1532 0x1a742c68b170846))))) (q (q (q (q (w 0x12b604786a90d4e 0x14541eb8925057d 0x1c43da80c10e3a 0x13d436787030666) (w 0x1e8215fc58d0052 0x8dc190830105de 0x1d644338a570f82 0x1b6c35d869100e2)) (q (w 0x14e415f86b30d7e 0x2af41d584ad0b1a 0x1c0215fc2cb011e 0x13762c686bd09ea) (w 0xf1456f80c10391 0x1c0c455833300e2 0x163401484f515fa 0x7ac1128adc8183))) (q (q (w 0x3406086750d22 0x14a42ad855907ca 0x133c268851d0a4e 0x137415f85790aea) (w 0x163425584ad0756 0x23c55e8539055a 0xfa446189368183 0x30455985270ab2)) (q (w 0x23c2c6838b011e 0x3060758298811f 0x72641f857f0e55 0x22dc1a5837b111d) (w 0xae4002810e857f 0x29ac2e282570346 0x17dc1af88330ba2 0x10bc2bd82bf063a)))) (q (q (q (w 0x2a4417681ed148e 0x87c26c819b147e 0x6e4199883f10d2 0x1bd42b086850df2) (w 0x274c3b740058052 0xa8407280050d72 0x16d433080290d0a 0x722002c029011e)) (q (w 0xeae22b833314ce 0x231438e8a2f0cb1 0xbbc0e4857f068a 0x21a433381b905da) (w 0xf2c4c2434589b6 0x52c2c68ab108a2 0xd1441f44ad8926 0x291c21184ac868b))) (q (q (w 0x23c55e8663068a 0xff44db4005800a 0x1b340338596868b 0xeac2bf88c50b96) (w 0x100c3ac883f0392 0x12b636580ed0a72 0x160419d85131455 0xbc4177882d0e82)) (q (w 0xfe457883f289bb 0x2a2c19a457b88f6 0xcd6342829b0e2a 0x12b601481b90959) (w 0x269446281cf14cd 0x115c01183e507aa 0x7b453e45a38666 0x14bc18d8299057e)))))) (q (q (q (q (q (w 0x2a2c1f283eb0a42 0x1364217819b0b46 0x1d6441f8a4710d2 0x3b429c84030666) (w 0x27ea15fc6850d96 0x136c50c88c501ae 0x161c46087e70eee 0xafa2d1c7e70fba)) (q (w 0x12b401481b90ac2 0xcd417a8a1a857f 0xafc37a43358d0a 0x286456142bf8052) (w 0x12b61fa873707b2 0x1194458837f04d5 0x29ac279817901de 0xfbc2d0851b1386))) (q (q (w 0x120419d84ad01ae 0x22fc26e857d0af6 0x9ae17882ef08ae 0x14021f7c57f107d) (w 0x9ac000817b019e 0x622b83ef117e 0x25cc0068999132d 0x168a000c00102f7)) (q (w 0x27f407d426b917e 0xfbe09f806d160a 0x9b428d83ed01ed 0x15d436a854d04d2) (w 0xc0c45782cb059a 0x2712134c457060a 0x2a6422883cb0926 0x9a409e813f12ea)))) (q (q (q (w 0x9ac2118431085e 0x5ec2b080010b1a 0x23140e740018b1a 0x7263ac81c90756) (w 0x7240e7c06711e9 0x16340bd81b90666 0xfbc015834e8393 0x142c31e806d160a)) (q (w 0x291c43484db0846 0xe2c22b86db107e 0x40e4858d02f6 0x23c00282bf0372) (w 0xb4c06782708003 0x14642e585d50b2e 0x1cac38e86dd01b2 0xb4c49441c98eb2))) (q (q (w 0x120c32380d9140a 0x108c2bf850b1046 0x16340bd83330392 0x5ee17882ef0e06) (w 0x31e3448715018d 0x273c2498ab11155 0x5ec52384230296 0x163400080c70d76)) (q (w 0x1404781b9057e 0x36419d83f88003 0x31e1ec8952800b 0x5ee199875904a5) (w 0x72656589b11565 0x7ac46882630231 0x1db455a8aa908de 0x1294342874d1642))))) (q (q (q (q (w 0x76208cc2a10992 0x11dc0c2831b12fe 0x4641798a7d14ee 0x1a1425282a101ca) (w 0xa433080290666 0x72208cc001011e 0x23c08c81c98b1a 0x115455a41198002)) (q (w 0x135c19f87bd039a 0xbd4051876d046a 0x6ac2528b01048e 0x121c3cb86311516) (w 0xa434285390806 0x23c00081c901da 0x240404740018232 0xa437b866507fa))) (q (q (w 0x273c37241198002 0x33c0ac84230926 0x94e0a58ab10b1a 0x192402e83d113d9) (w 0x1b4c1298b0501f2 0x16340a5868d15aa 0x133c5948a6084a7 0x94c06a8b071266)) (q (w 0x2b5455881a705ea 0x4640a5868d0b1a 0x404780290dee 0x46420586bc8233) (w 0x46601480010dee 0xa437b81c9011d 0x244000c0010232 0x246425808f8052)))) (q (q (q (w 0x5240b5861f0c89 0x1984035836d11d2 0xa400086a50122 0x244452808e8123) (w 0x24456280008123 0x94e09e844c8233 0x246048840b0231 0xc5a060c1b50181)) (q (w 0x14c43ca885d01ce 0x97414e856d05be 0x116c52a8a1f0a6e 0xa400080910d0a) (w 0xfaa000c201011e 0xb9c474857708da 0x420183e50a4e 0x604780910a72))) (q (q (w 0xa40008335011d 0x26ec173808e8003 0x2762000c0910002 0x1194458831b097e) (w 0x1e2a014c17508ae 0x1b0c0ba83331092 0x1bf438386af0e1e 0x2aa047c59b0002)) (q (w 0x23c25580918b12 0x90c2cf85e0811f 0x12240a181a48157 0x466354869f0cae) (w 0x1cea014c0290cc5 0x100c0ba88b1097e 0x27aa0d2c0010e0e 0x3ec06a8a4705da)))))))) (q (q (q (q (q (q (q (w 0x21a40cd81750286 0x15d2100c42b00e2 0x20408d81af160e 0x209401789130266) (w 0x2b5417a809f0492 0x35432382698292 0x111c07d83b90782 0x14d410086890856)) (q (w 0xa40a18071034a 0x16842e883be8053 0x334067815901b2 0x1994579842b00e2) (w 0x46401486d30e02 0x139427585708053 0x9243ef8235005e 0x4f409f8645013e))) (q (q (w 0x27ac06a8a8b01f6 0x5d43428ad505ea 0x66c00086fd0a6a 0x1a94330807110d2) (w 0x23c01486f70dea 0x4662c4866a8053 0x66c06a877507c9 0xab4038886901f6)) (q (w 0x162438386af0806 0x23c00081190286 0x162438741198052 0x46601480010232) (w 0xa408c85890df9 0x9a431e40298002 0x3ec1dc83c101aa 0x1b0c2c4842b088e)))) (q (q (q (w 0x1c40a186750002 0xa435c86590d3a 0xe943534029811e 0x23e2c680010d5e) (w 0x163400084f50e0d 0x163427a853c8233 0x23e014808f0232 0x1b0c35e858b0941)) (q (w 0xa60008029011e 0x1484420408f8716 0xa7413e803907d2 0x97400087071486) (w 0xf04116864e8233 0x4643358143088e 0xa42c486fd0856 0x23a014c001011e))) (q (q (w 0x4014870f0b12 0xa42c6808e8053 0x23e52f8a948053 0x10ac3ce864f0d2e) (w 0x437e80290002 0x12742fd8a368233 0xa408c85330b12 0x69629783e48233)) (q (w 0xa2100c1470211 0x2c42093c119024e 0x49c0148a370002 0xa608c858d0232) (w 0x46625984b108f9 0x12d425785990e2d 0x12bc25a8598845b 0x9ae26f886c84d3))))) (q (q (q (q (w 0x1d02136c58912c1 0x12fc2cc42bf8962 0xcd62c786fe85bf 0x2bb219dc37f0989) (w 0x7aa1b6c925072a 0x20bc3c9437f849e 0xe96247849109be 0x1b5a1d5c0010d01)) (q (w 0x24321dfc4710412 0xfbe0a183c1847a 0x102e16b82cf13dd 0xd7a228c2d915f5) (w 0x1c4fa8465882e 0x177c2a788c70856 0x10c240446d8286 0x128646280fb0082))) (q (q (w 0xb1a256c0e50c99 0x35448444b3827e 0x93453e44b581f6 0x435b44dd941e) (w 0x13ae2c7898e89cb 0x6fa105c4a30415 0x5c60b888b103ea 0x14d415280e51675)) (q (w 0x2782279c6550d2e 0x13d60b481650032 0x2b32280c68d0a6e 0xd840098521092e) (w 0xe9c226450b87fa 0x53c1fe850b092a 0x1c8c211842b0d0a 0x434d816902ca)))) (q (q (q (w 0xb5413f8674892b 0x142e0b181670596 0x14f61eb840707e5 0x293a1bcc37d06f1) (w 0x59c24a82ed01ca 0x1256280868d02ca 0x1a0424a87930ae5 0x64346816902ca)) (q (w 0x15361c08a14892b 0x1a6c43782ed15c5 0x135c24286810002 0x5940b38501092a) (w 0x58c23844858d1a 0x10ac50a449582d2 0x136c26c88f10a03 0x125430c883f0986))) (q (q (w 0x159c29e8381097e 0x1a4c33d854f0ef2 0x434d850b0666 0x15b6009801d0032) (w 0x15ce00081c70d35 0x1a4180857f098d 0x15b42528611037a 0x11d418d834f0082)) (q (w 0x58c2858573097e 0x1214199868902d2 0x195427980010d36 0x1a600e80190026) (w 0x1a141fe814f0899 0x15a41f9843d0846 0xee423e850f0a2a 0x12fc23a831b0696)))))) (q (q (q (q (q (w 0x5a40b1850b0ae6 0xccc000869b0d12 0x14f421e8a58837b 0x18442b483f300de) (w 0x1204252850f0a2a 0xdec1b681bd00d2 0x11d418d834b069e 0x58c3448573097e)) (q (w 0xccc349867b02d2 0x15b4000869b0a16 0x4c00e84f3090a 0x29ca034c6550032) (w 0x20cc4e183fd04a6 0x10f426185f70d0a 0x19ec2b485670a7a 0x247441f850b0d26))) (q (q (w 0x1a6c1b683b908ae 0x6f621183330002 0x6f429e84c311e1 0xdb42a785690ace) (w 0x142c19986930cf6 0x21a410f8457123a 0x6f6000869b107e 0x58c0b382a704f9)) (q (w 0xfdc1ec859684a7 0x2b4446b89fd0b96 0x9c02082530c66 0x6e40de83510696) (w 0x20fc43484ab043e 0x15b4034845d08ae 0x434d83330a16 0x4c00e86930cf6)))) (q (q (q (w 0x121423c85390032 0x1872034c4f30caa 0x6f600c8013003a 0x5a40b184c908e9) (w 0x94e1cd85bc82d3 0x1ca2034c0690379 0xbb43d941bd8636 0x12165378674854f)) (q (w 0xf641f48af71135 0x14dc34644ab87aa 0x74009861108c2 0x10bc59844c78032) (w 0x33420d85a107ae 0x173a279c5ff019e 0x81c418456d8626 0x111a2b9c21108ea))) (q (q (w 0x180c1f943ed87da 0xff41f5457587ae 0x144628883f68af7 0x15f603c80730c39) (w 0x168e03b807d0c39 0xbfa2ddc0cd0b2d 0xbfe22b8105115e 0xb1a2e2c7870ef9)) (q (w 0x1840bd42c7828a 0x1064224417b80ce 0x132c23745cf877a 0xfe22f0c4a30ba3) (w 0x11407d45ed8852 0x7d418345f980c2 0xe541f941fb83f6 0x51c06f45fb8726))))) (q (q (q (q (w 0x17fe2d880d081bf 0x48a2e2c2d50b89 0xc8a301c11d101e 0x163c225460586ee) (w 0x89448f4607878a 0x104604d877f0822 0x182e15283ff0205 0x183e0f881ef04e9)) (q (w 0x1b1230fc32507d5 0x1d7c093464792ae 0x49e36285350c8e 0xa4323c58904ed) (w 0x1adc09382a30d8a 0xf141e58a38824f 0x197619b834e8c9b 0x1cba2a2c4a30a89))) (q (q (w 0x42c148828f075e 0x135c41e410b8a6a 0xb2616282c8875f 0x19ce49b84cb1461) (w 0x1a3603380610b39 0x1b0a06dc5f101b5 0x1f7a2f8c12709ca 0x24c1c746918596)) (q (w 0xa3614685848d9b 0xeec2c0839d0695 0x15842f8439d885a 0x88c4be8502885b) (w 0x140e2a78585107a 0x17c624f81ad03a5 0x214017891306fd 0xd0c01a85f086ff)))) (q (q (q (w 0x2f404d80a10c66 0xc121a1c251017e 0x12844fd41f183e2 0x19b2372c457115e) (w 0x16ea390c6b10556 0xe4c1b645bb819e 0x165c0b7887e86db 0xa343e18625047a)) (q (w 0x1c41a78a25065e 0xe4e3f180f882df 0x117c19d89210c09 0x16219dc02d03f2) (w 0x1c8c146897d0446 0x1662a7842f0576 0xfe41f9851514cd 0xc9c044838e8c4b))) (q (q (w 0x10841ac841c8113 0x107600086e286b3 0x169a1efc3df0f05 0x108612e827b0512) (w 0x14dc22d801713c1 0x14c416282c10842 0x97422d853707ba 0x11c4107827e8843)) (q (w 0x116c0d881eb031e 0x2784210801d04ba 0x5e22d8537002e 0x108634d8163151d) (w 0xf6c49b85d10035 0x15c14c82c30a62 0x7ac12e848b0f26 0x13d422d88eb129e))))))) (q (q (q (q (q (q (w 0x18ba161c4df0a6e 0xc5c3e6829d1172 0x116c0b581910c22 0xc4a245c1b50336) (w 0x16522d3c4730fde 0x169c493848b0512 0x5c1618491036a 0x116c475894f04ba)) (q (w 0x169a144c53709ea 0x12340da83150322 0x13d400b845b091e 0x22e200bc2890a6e) (w 0x10d43aa42898336 0x125c00b42c3822a 0x30629b80c0802f 0x11ba245c0e710ad))) (q (q (w 0x101c3c6448d926e 0x16142c1821b0742 0xe042b088850602 0xb543bc854f0b32) (w 0x174613187648b4f 0x1c961b083650871 0x159c50e83810e85 0x15a4203854f0ef2)) (q (w 0x21bc39183a10a9e 0x38e07181de8e53 0x19f20efc50b0f75 0x27d42228447082e) (w 0xc040fa85668cfb 0xc841a5473b85ae 0x12c42fb8397098a 0x214c1bd89cc8e87)))) (q (q (q (w 0x298c2ce437986f2 0xf642de8743072e 0x20f41fc83f307ae 0x177c2ec89ef0c46) (w 0x88c41e47438bba 0x5444f8474b8e46 0x9ae24b826a8e9b 0x239a3a4c3fd0e91)) (q (w 0x147457447558962 0x1d960a488588ebb 0x9ca2f6c32f0bd9 0x14dc1d24273819a) (w 0x5ee038817a874b 0x140a263c4c700d1 0x81c0914503917e 0x180a3b6c9bd0c06))) (q (q (w 0x10d458747278e4e 0x20cc20584b88edf 0x12e626d84b10bca 0x24a23bac4bf038d) (w 0xf141db477785ae 0xd7c217828c8eff 0x15a2316c86b0c5a 0x118a2a8c551080e)) (q (w 0x16342bc478383de 0x1e4e1e2844c8f0f 0x29823ccc3d11215 0x162c1c48731078a) (w 0x1bac000870f07f6 0xe240a584528713 0x438783fb0b16 0xe6c0f443898dd6))))) (q (q (q (q (w 0xf5c18f85f683d3 0xa341fa81590c56 0xe5441e431f8616 0xd6c0f54397872e) (w 0x1ac21adc52d04c6 0x88c241439b8002 0x18141a7421d843a 0xfec2a5422386a2)) (q (w 0x114e35884a90d62 0x115c1f5831b0f51 0x13ac34787110d8a 0xfec229843b066a) (w 0xa7c48444538e12 0x114c19a85448a97 0xcd629a843b07f6 0xe92229c3fd0df5))) (q (q (w 0xf9c51a43a5835a 0x1e4039861a8a8b 0x181607687048b17 0x40a315c3db12e1) (w 0xff40a784530a8a 0x1eaa229c6050dfe 0x252c52345458d36 0x1c44347c3330856)) (q (w 0x181437985450a6e 0x534071445388a6 0x3dc2b780fc8a8b 0x1816215874a8adf) (w 0x294a069c0d30329 0x1afc1bc84d90a06 0xf5c27286c50d66 0x65628a833308fa)))) (q (q (q (w 0xde426c85e9125d 0x11f61ec83d70666 0x1cd237dc58f1031 0x19a44414705957e) (w 0x1a6431685b30f4f 0x1ea635986bf06f2 0x19be18e866f06a5 0x1f5a3d8c32f1199)) (q (w 0x1afc1f983d7072e 0x1ede27286c50d66 0x1edc1ca842f0fad 0x1c41a886b30d7e) (w 0x16721cac7c1063a 0x73c1ca85ad01a6 0xfaa069c6b30d32 0x93c59e4327864e))) (q (q (w 0x163c0a58704872b 0x163c1fd899507f6 0x1ede20c85f68e0b 0x231c2fb89c30e45) (w 0x1acc35f8007082e 0x153c1b8842b0e5a 0x49c38286b90286 0xef41f785bc8e5b)) (q (w 0xf5c2158143088e 0x51c30547cd8f16 0x135c4ed460b81ca 0x49c35b849d0c12) (w 0x19623eac7050d72 0x116c35b86bb0e5a 0x2c72396c60b0faa 0x11223eac72305da)))))) (q (q (q (q (q (w 0x73c40644498776 0xd7c2e4845708c2 0x1acc35f84491236 0x49c0a1812b08ae) (w 0x1112224c7050d72 0x1a3407d45c98852 0xd7c3eb86690eb2 0x112418e83210b92)) (q (w 0x50c35986bf0256 0xd42095c7050d72 0x24642d24449887a 0xd7c0a187590b93) (w 0x105c35986bf0832 0x49c38286b90256 0x1adc36d8469039e 0x1ae430586590286))) (q (q (w 0x1cb435e86bb0e0a 0x18962e586248257 0xeec52382ef0f99 0x1afc34e84ef088e) (w 0x19640a181270d66 0x49e38286b90856 0xca40d5882b0c65 0x1441ad8477052a)) (q (w 0x1fac151867513a6 0x49c38286b90856 0x1cb435e860b0db6 0x14629a86b70256) (w 0x140c093c1fb038d 0x11144fa846d082e 0x50c4518605118e 0x1afc095c42b0a9e)))) (q (q (q (w 0x3b403586c50d66 0x11de3da869c88db 0x127c0d6872f0531 0x135c1fc80d508ee) (w 0x20f40f4839705da 0x1ac36285370e46 0x28e223bc43101da 0x270c2fb83750376)) (q (w 0xaec2c181ed0846 0x135c26f81eb107a 0x14b4131872f1556 0x1acc35f86750a52) (w 0x127c23b854f0a6e 0x3b403586c5035a 0xbb406087f68a07 0x14dc24784d70b06))) (q (q (w 0x119a247c1ad093e 0x8c2b2817d06fa 0x3a431985c70982 0xa6406085d913de) (w 0x1afc17682ef05e2 0x153c1b885370d66 0x17c402e87a882fb 0x11dc23c80230306)) (q (w 0x934076806b0d8a 0xde40e78a0888cf 0x1b1435986bf007a 0xcb435d80ed00d6) (w 0x1c9c01983428acb 0x193431983e908ce 0x15940a584151056 0x135c3b4832d0d32))))) (q (q (q (q (w 0x14ac22a817d0b06 0x127c0dc848f0a4a 0x10bc2118503035a 0x11dc35d83710f86) (w 0x1ac362854f08f2 0x116c247417d81da 0x1ac362854f02fa 0x21d20bec50301da)) (q (w 0xee432688ef07b6 0x2b4a1a1c69d0d72 0x5bc0f6831f01aa 0x5be23c80c70f86) (w 0xfc4467802b0f81 0x1acc1b5805f01f6 0x22c401431f80e2 0x3ac04d8ad3082b))) (q (q (w 0x1de42a681c688cf 0x119c3198691091f 0x20ac18f813f0c7a 0xd0c0b7842f0296) (w 0x1a742a786b30d7e 0x3b4156806b0d8a 0x14435c847702fa 0x18ca0b7c6b708da)) (q (w 0x1d8406f8797109e 0x39424b83fd08b6 0x5f60b786590a6e 0xff40be861f0e69) (w 0x5f635c816f0cb2 0xc7e08080330af5 0xcbc22684230f85 0xc6c195834f0796)))) (q (q (q (w 0x153c080805d0af6 0x3940a78371063e 0xff42a784790d6e 0x5f435d816f0cb2) (w 0x5f635c842d0d8a 0x7a417c8743038d 0xdc43aa867d06aa 0x276c2a786b30d7e)) (q (w 0x10ac46087230c0a 0x71c20c84c4863f 0x19f431182f90ef2 0x230439186050bbe) (w 0x1db44aa43438856 0xd0c16b81c7097e 0x1b140a3831f0d76 0x6e40be86b709ca))) (q (q (w 0x14436186b30d7e 0x5f60b7865908f2 0x19643b186751101 0x3940be869d02de) (w 0x146a0b7c16f0cb2 0x10bc25c40c5818a 0x13642a787230e76 0x1b0c0ca871c82fb)) (q (w 0x102c529419580a2 0xde40ca831f885e 0x10ec35986bf0db6 0x14436184e50d8a) (w 0x1af426c84db0d6e 0x11423e419582de 0x1b6c39580f30f16 0x1acc095816f0d7a))))))))) (q (q (q (q (q (q (q (q (w 0x1b1435b842b0d7e 0x20f402886c309ca 0x139436286b70856 0x2962095c0510d86) (w 0xaec28a806d0bf6 0x1ef41bc834f0696 0xfa418d86db032a 0x1b1435e86b30d7e)) (q (w 0x25c432c816f09ca 0x144361812b0d72 0x86c241434b8d6e 0xd5610e8305042e) (w 0x10b635b816f0db5 0x1741a7831b0af5 0x10b6072842d0e92 0xd2c1ea8a410d6d))) (q (q (w 0x20da217c16f0d7a 0xec31e4467855a 0x1aec111818b00da 0x172c36d81b914fe) (w 0x8c2c985ef0b2e 0x269406c87590d66 0x1adc0b786bd07aa 0x119c21686590696)) (q (w 0x5bc02886750022 0xee217842d0696 0xddc176817d10dd 0x1ed406984610526) (w 0x1484359869d055a 0x196436d842f0a5e 0x1b140b786bd0d6e 0x1b0c216834b09ca)))) (q (q (q (w 0x65443740d380a2 0x14bc290829905da 0x1b0c27286c5085e 0x11ca028c34b00a2) (w 0xec0c583290396 0x6ac43486330d76 0x1af406980510336 0x1adc1ee852b02de)) (q (w 0x4ac35c403b8696 0x23e4221403b8076 0xb40e240518832 0xf9c3e44027804e) (w 0x34e1be87c6805b 0x244a095c6ef1135 0x27c0a481390236 0x148414e890882df))) (q (q (w 0xf6c15e80ca82fb 0x26c45581eb0c32 0x1a2409980a1013e 0x20ac0758618832b) (w 0x22c0428195057b 0x656046811b0292 0xd2e21a84371155 0x22c3448a7d0329)) (q (w 0x2d605a83b6832b 0x2d21bec0850579 0xe9c05e40b5809e 0x8c411380b500b6) (w 0x6c1be813b0452 0x1fd408f8619022a 0x654042808d0292 0xaf4208405b813e))))) (q (q (q (q (w 0x2d60428149044e 0x2ce059804d1089 0x27c05980b50179 0x22ac1d483b30696) (w 0x2340a481951016 0x20ac30c405b80b6 0x29f202dc08500b6 0xaf409940b38d12)) (q (w 0x16c0f581130166 0x284042808b0d12 0x5240ca880b1156 0x3436f405b811a) (w 0x2ce27681fe801b 0x222205ac4d709a9 0x1c5401d419585a2 0x6dc4b48a74844f))) (q (q (w 0x4dc1da81328453 0x8c612c8a3a826f 0x12e026804b051d 0x8d215ec7ab0075) (w 0x9d204ec1af013a 0x6be16c81c703f2 0x17aa1a5c4530cd9 0x4375437d93ea)) (q (w 0xece00086e6874f 0x20d21dbc0010dd1 0x5243b643e7819e 0x13bc5358a2c8823) (w 0x334217c5a1085b 0x24645798443819e 0x50c38b86e30de6 0x11b6398848c88cf)))) (q (q (q (w 0x5c233c4670075 0xd6c1d244778d62 0x19b423b82a306b7 0x126447584210b36) (w 0x7441ad43a588b6 0x23ac15184a709e2 0x25720e8c45b0932 0x26321adc1b511ba)) (q (w 0x5ac00b803b04aa 0x11de2998a848843 0xc4c07482a70525 0x11c401c842108ee) (w 0x14cc274854308de 0xec24c845b0c12 0x104c3ca42a7802e 0xe1c074867707c2))) (q (q (w 0x14cc238850d11a2 0x5c0e880b309be 0x104e24c845b0c12 0x7ac46f83df003d) (w 0x14cc20984cd0996 0x116c30484df11d6 0x15c34543df8932 0x14cc1ef81b512ba)) (q (w 0x5c01d814305aa 0x1e140f54057854e 0x82c2f084cd002a 0x23ac299805712b2) (w 0x116c30481d109be 0x2b2202bc0170932 0xe1c1e9884f00a6 0x11c428683bf11a2)))))) (q (q (q (q (q (w 0x7ac41384cd08de 0x15c13282630506 0x10ec29982a712c6 0x74405984df11d6) (w 0x5c24c845b0c12 0x14e24c853309ea 0x135c02989db13f1 0xe9422d84990c12)) (q (w 0x13a422d846c80a7 0x182426f8053102a 0x19b2029c49908b6 0x190431c40578b36) (w 0x14a0e8c45b0167 0x144c2cc405384da 0xa0e19a86fe84db 0x2b8426f841107a5))) (q (q (w 0x116c0ff850508e2 0x6d40658312854f 0x7ac5638263058a 0x4941ad42c591d6) (w 0x20ac3b681210c62 0x22541df82a70a86 0x2a2c16284cd08e2 0x14cc19283e10652)) (q (w 0x1264323845b0d0a 0x2562090c3fb002e 0xec2a7812105be 0x4863238283002e) (w 0x1b5a092c14b0c05 0x5c01d845b05be 0xcf4398801a854f 0xc94243863112ba)))) (q (q (q (w 0x133423784710072 0xa0c22d854f054e 0x48427584990c8e 0x2ca029c1d100a6) (w 0xa8c29982910a5a 0x3342e440b3835a 0x17b41af80f7019e 0x74616b85de8243)) (q (w 0x1eb2136c26d04e1 0x1f3a153c8470fb2 0x224401d42c585aa 0xcd60ba84fa85bf) (w 0x2843fc433d8dea 0x2243018a07049e 0x2f21adc149010a 0x213c5528ac70406))) (q (q (w 0x18c454581b50136 0xf6c25f814906b6 0x27cc1f4859907ba 0x19e43be831b0a26) (w 0x191413386850a66 0xa0c16a849d067a 0x14c37386f50052 0x252450342038372)) (q (w 0x19e41e483cf0636 0xa414182d50406 0x6e4373833d0c8a 0x2a6a101c0530dea) (w 0x6b4342849d0f1e 0x80e10186a50546 0xa7c12e8685054d 0x48a101c2030076))))) (q (q (q (q (w 0x1bec10142a78fb2 0x2822101c49d0a66 0x2cba19ec907019e 0x270c3d9435b85aa) (w 0xd6c06780cd0b42 0xd6e1b881431232 0x1d7422a89d70ae1 0x280c56a81e111d6)) (q (w 0xec029806b0dd2 0xa941d1849d102e 0x119c358438792a2 0x205c1c380570746) (w 0x80c24e853309ea 0xe962fc870c870f 0x33c1dfc0710fd2 0x50c03880fd019a))) (q (q (w 0x1a8c37486c71406 0xe8c101805308f2 0x27e424e88170076 0x1ec42f243cf931e) (w 0x2c406880630b56 0x5d413a85b50f4a 0xb543be82590a2e 0x199c2e284170832)) (q (w 0xa9432b80530cc6 0xec4a883cf0746 0x80c1c3849d102e 0x1f0c197874287a7) (w 0x1d521f0c37107bf 0x276c1b888ed118e 0x153c0a184ef02ea 0x75421644118076)))) (q (q (q (w 0x1c0c07d8af30186 0x50c20889190d9e 0x11e40eac0710076 0xe1c1e783d300a6) (w 0x104624e8203102e 0x1a7c1adc35b0d4d 0x153c1d180530d56 0xec1c383cf07a6)) (q (w 0x104424e8203102e 0x9744238594870f 0x33c4c183be8747 0x50c0ba80fd019a) (w 0x1a8c16f83bf80e2 0x14c23c86e90cbe 0x137436843cf8406 0x2a6c07480eb0166))) (q (q (w 0x6b4151849d0d02 0xf3c15289be8167 0x80c4ce80b38166 0x251406a81fc879f) (w 0x14c23c825d1212 0x80c37185330856 0xe1c2c480b3079e 0x15c1e786b108ce)) (q (w 0x80c1c38589093a 0x2bcc067870c87a7 0xa7c01d817504e6 0x1ac4038891907a6) (w 0x1b8c02b8143079e 0x127402984790e12 0x80c05983870b12 0x153c355835a80af))))))) (q (q (q (q (q (q (w 0x11e40ea83cf0d3e 0x2cc133805700a6 0x7f431740538406 0x1d9c58d81b501aa) (w 0x20ac2da84790216 0x135c304872305da 0x10ac029859b13b6 0x127410180b300ae)) (q (w 0x14c2a183e480a7 0x276c26b86090a56 0x80c0598387093a 0x13d41d1405380ae) (w 0xec24e8533053e 0x12cc321405380a6 0x2c34039831680af 0x2844b540b38202))) (q (q (w 0xc9c00a41018c06 0x75637785a08217 0x261a0fec7910b31 0x1f6401d4203802a) (w 0x80e00d8202864f 0x159a1adc5e512f5 0x1de21c3c2d9152e 0x8a414843a385aa)) (q (w 0x256c53e87af010a 0x1f4c48487db01d6 0x97429a80530ce2 0x122422242298292) (w 0xb06160855e879f 0x3e213dc27b0075 0x2021e9c067019e 0x1842208c0bd005e)))) (q (q (q (w 0x270a209c7df0fea 0x18ac5324127824e 0x53c3a2844d0796 0x172c36e44218d4a) (w 0x492233c5e70f1a 0x15ec25681ed071a 0xf5c38e86a90eaa 0x2aec355869f08ce)) (q (w 0x1d821c6c375029e 0x7a41cb835100ba 0xbbc17882ed071a 0x1ac441e80e50e46) (w 0x10d4532814f1576 0x1a943a284210846 0x8a614f8228871b 0x3b401d890f0c76))) (q (q (w 0x35429a854a8843 0x1086244842088db 0x1484154846b07d5 0x6941f2827d0fb6) (w 0x195c0d2c3ff0e8e 0xaa601d85390842 0x1f5c2b4868d0891 0x1a7c2f683f90a22)) (q (w 0x1d6419983750d56 0x19a434687f08843 0x1aac34f835f0fae 0xeec1f6444986ea) (w 0xb5421084490e3e 0x14c35487590286 0x18421ddc14312da 0xd8408584871356))))) (q (q (q (q (w 0xeec32b83ff06ca 0x6f41f5410b80ba 0xffc02986a90216 0xaa435183bb0cae) (w 0x98401d410b8d62 0x250c016810884c3 0x50c32b874707fe 0xec29c8671027a)) (q (w 0xec29c81a4805b 0xec236872a8213 0x69621180530d52 0x35c48c833d164d) (w 0x25b422284190242 0x11a43eb42a98286 0x48406b82a90d1a 0x50c4b684450832))) (q (q (w 0x1aac34f83ff0cae 0x33c522433d8846 0x10642de835f0cd2 0x1ecc17782f1082e) (w 0xe44355869f079e 0x106409043bb8286 0x50c1dd896d088a 0xeee21186ab0d3e)) (q (w 0x6ca1f6c2a51271 0xc0c1838219148a 0x11120d9c6ab0d3e 0xb540d98421882e) (w 0x6ce21189f50846 0x34401183ed0c21 0x30c4fa835f0b66 0x1a7c1fa84210366)))) (q (q (q (w 0x14bc29084230d56 0xf741dd86570722 0x6ce35183e507aa 0x18ec519895b0165) (w 0x195c0d9813d028a 0x29941da83a90776 0xfac1f283db07ba 0x1ac433881a5067a)) (q (w 0xe1a0d2c6a30216 0xbc4ad41b38a32 0x52405083c90eca 0xc1c11b823f0c76) (w 0xe442fb89c303da 0x105c33886ab0d3e 0x14c3548a470832 0x1f8c06a87b8805f))) (q (q (w 0xffc32b82a90242 0xbc5328731022a 0x1a7c2448a4705da 0x1aa420c84170d56) (w 0x1f8a017c6a300a6 0x8a632b80fb0452 0x1aa434f87590d19 0x1aa4199835100a6)) (q (w 0x1f5c395843d00a6 0x42432b846d0bda 0x1aac34f802f0076 0x69408580530d52) (w 0x1ac420c84170d46 0x4242368228805f 0x1ac401782d50076 0x210c01b8100805f)))))) (q (q (q (q (q (w 0x1cc4308841314ca 0xffc06f81e707d6 0xb431d865704ce 0xbc09e81450286) (w 0xe8c016c1a50216 0x24fc498402f8d62 0xffc01787470206 0x51431d813d0a72)) (q (w 0xb41e781430cae 0xbe2678786805b 0x29a206fc0010e2d 0x7ec183859903de) (w 0xb8c01d410185a6 0x42e0c0803a8213 0xea0c0c2790075 0x63401d41a584fa))) (q (q (w 0x79e14b803a831b 0xea114c29f0075 0xa0401d423f84fe 0x61e0c3803a84f3) (w 0xea13ec29b0075 0x97401d427f853a 0x97e12f803a84bb 0xea140c2dd0075)) (q (w 0x63c01d41898312 0x6460c8803a831f 0x64a14bc2670559 0x99c175419384ce) (w 0xa76173803a8537 0xea14fc2e50075 0x242401d42a98fc2 0xb763e9803a855b)))) (q (q (q (w 0xea171c8170075 0x20e401d42e58fb6 0xbae42d803a85cf 0xea19ec6a10075) (w 0x165401d43b5911a 0xf3e48b803a8777 0x196a1eac7d10075 0xacc01d43ed84ce)) (q (w 0x104e3cd803a8567 0xea21ec6370075 0x12dc01d444993ca 0xe2e1c5803a88d7) (w 0xea236c7510075 0x1ab401d44779426 0x120e430803a88fb 0xea24cca870075))) (q (q (w 0x1f9401d449d8eb6 0x12de3b5803a895b 0xfa0ffc26703fd 0x21cc01d403f84ce) (w 0x12d625a803a8973 0x1aa105c2670415 0x99c301406b84ce 0x5e00b803a89ab)) (q (w 0x1c9a26ec2670ed9 0x114c01d44e584ce 0x13a6329803a88a7 0xea275ca3d0075) (w 0x5f401d434b8696 0x496133812482fb 0x187201dc2a70075 0x2c22133c0eb01d2))))) (q (q (q (q (w 0xa0411f42a7819e 0x8ac05e425f84be 0xa061938157044a 0x15320e8c2cf03a1) (w 0x13b63bc81c70aa2 0x153c391873b13dd 0x140e0fa878289e3 0xb640df81f5038d)) (q (w 0x27d43eb450d82da 0x144606780ef0b3a 0x1042295c5230349 0x5b446a452d87a2) (w 0x10b434385a08a67 0x1c407e80cf019a 0x152e1c084c48a87 0x153616a85690b32))) (q (q (w 0x15322afc9030cf9 0x13bc45185df0c46 0x153c0a1854302da 0x334462800e8a9b) (w 0x1c407e87f30fe2 0x1ba22b2c1430a9a 0x15922b3c4a30f9e 0x7da2b2c6c70dda)) (q (w 0x1c64228819f004a 0x1c8c47882fb0a1a 0x17dc2168143087e 0xe0420b89c111fe) (w 0x1b1c37681c70ef2 0x7de2a782d50d46 0x270c19082590bfd 0x130c33c877d04ea)))) (q (q (q (w 0x13744aa86e91406 0x71c39484bf028e 0x158435186c70dda 0x197c16a81f70dd6) (w 0x15c646385bc89bb 0x105c11c823d05de 0x15a40af85a70832 0x1bb40fb84dd0286)) (q (w 0x153c16a86a30d8e 0x100415289b683ef 0x1006378843b0dce 0x1bc21a0c3410de1) (w 0x7dc37944dd8122 0xd0420086e709ba 0x3b44fc82e683ef 0x9743788813028e))) (q (q (w 0x1cf415642e783ee 0x7dc409853505ce 0xca41f441f78de2 0x1cf413087a285cf) (w 0x13ec32143418c3a 0x5ac0c8861d0a8a 0x190a200c279093a 0x53c0a686e7058e)) (q (w 0x40e20082cb0206 0x190c0a680e30681 0x40c1fe86e7058e 0x100416581910e7a) (w 0xff43c086e681c7 0x1514321824107ca 0x69413082e70c3a 0x100416580e309d2)))))))) (q (q (q (q (q (q (w 0x62427482e681c7 0x40c39e87528207 0x38c351843d0b46 0x225c0ba854a81c7) (w 0x80a081c1dd11da 0x186a0a6c3dd07b6 0xb5413641919056 0x15bc02f815a8407)) (q (w 0x19603280fc84c3 0x2b9c0fa815f1429 0x71c1c0869f0d56 0x20f426c854f0ad2) (w 0x102c2ea862484db 0x47c08981eb042a 0xde41a186a50296 0x1a7c33886ab0666))) (q (q (w 0xed40c782d7059e 0x1a9c1cd82d50596 0x1a7c355883f09da 0xe6c4ed883d0862) (w 0xb5c5028480842b 0xfcc28a83d704da 0x8542bf8333000a 0xe6c35582f105de)) (q (w 0x13b41bc840a842b 0xccc215843109b6 0x1aac10a872310de 0x12e210ac39b0d3e) (w 0xb2c16a826d802e 0xb9e10a86a90736 0x1a7c355814b09da 0x10ac35284310736)))) (q (q (q (w 0x49e09383028687 0x1e4a1edcabf14c9 0xf6a200c4370296 0x10ec1c643db9632) (w 0x1a9a1c6c4010d46 0x71c354867307c2 0xe3432b82e7042a 0xdd40a5869f0d56)) (q (w 0x26a421188c10e96 0x153c2008a650796 0xe3639886a30736 0xd0c1c081fb07bd) (w 0x8543bc81c705de 0x1aac17d82190a9e 0xe341fe86570d3e 0xf7a1f0c6a30736))) (q (q (w 0x7fc28344018a9e 0x1a9c24b801708b6 0x20f426b84010986 0xd0c3548381097e) (w 0x8543bc81c705de 0x18ec1e8854f1382 0x1aac1f08307027e 0xe341fe86570d3e)) (q (w 0x1c8a0ffc6a30736 0xff432b81ff0686 0xb9c351839b071a 0xe341fe86570296) (w 0x105c3c641ff8d46 0x1aac0f48007042a 0x14430289db0d3e 0x153c0ff86a50856))))) (q (q (q (q (w 0x11a43c642e78736 0x1a7c3558143042a 0x10ac028860513b6 0x1e2c1eb839b0a9e) (w 0x8560ff86a505ce 0xeec42f85410d51 0x7fc35282e514fa 0x1d8c12e86710736)) (q (w 0x244a10ac2150cae 0x1aac23342e7811a 0xb543bc841700a2 0x276c30282150a9e) (w 0x1a7c1cd81ff0d4a 0x14641c384008687 0x16641a188ff06ce 0x153c30280511182))) (q (q (w 0xe6c34f86ab0912 0x7fe10a81ff0d4a 0x105c0fa88a30ae1 0x50c4e083070832) (w 0x153c16a87790b32 0xd0e2138420842b 0xd320ffc1ff0d45 0x53419983e30636)) (q (w 0xee41e586570fc6 0x113c225814f02a2 0x1a8c02986a90c0e 0x7fc357858f07f6) (w 0x1a8c13b8028829f 0x1abc0a786a5005a 0x1a94016858903fe 0x53e0ff86af029e)))) (q (q (q (w 0x1aba13bc229096d 0x1a8c01481ff0c8e 0x10dc0a583da869b 0xb435283fb029e) (w 0x163c0ff86af069a 0x1abc1a6802d0d4a 0x7c4181402d83fe 0x288c1d0853e829f)) (q (w 0x85c02a41f191ca 0x136c43741ff9116 0xe364e185dd069b 0x10ba1cdc437078d) (w 0x274c1dd43a18ee2 0xf1e13e825d0d2e 0xf1e1e382271541 0xb403d80750dc1))) (q (q (w 0x212450b862c87b7 0x8ca1f0c1d11176 0x214c26084f105ee 0x5ac01685cd07c2) (w 0xb3c11f84490bb2 0x153c1b8825d0596 0xe5c0f488a88467 0x130417789ef0f86)) (q (w 0x16d411981c70e52 0x198c1b884790cce 0x12e20f4c54f002e 0xc14165813d0892) (w 0x7a4178888b1382 0x13c20f4c0170a9e 0x8ce167823905ee 0xdc426c850115cd)))))) (q (q (q (w 0xd3a11cc54f107e 0x19fc0e283510676 0x198c159802d0482 0x1de40e3853d0472) (w 0xccc1bc86670b6a 0xbde31a81e90cca 0x5ac01682330ac5 0xbdc165823f0892)) (q (w 0xde412e86670b6a 0xbde0f486650666 0x17dc0ce87430ae9 0x26141198391037e) (w 0x24441c6816b005a 0xb5c11f84491016 0x199c2da82cb059e 0x524199837904ba))) (q (q (w 0xf241ca80bc8467 0x47c4c281130142 0x52432a880b1222 0x135c4ed8660859f) (w 0x2094124884507a2 0x1740cd82cf064e 0x1d0c0fc81c5037e 0x19542da830105de)) (q (w 0x153c4e081490cce 0x8f40f88ae6837f 0x198c159802d037e 0x71c4e0853d0472) (w 0x16d417b82330ef2 0xccc1bc854f0cce 0xdfc1e90cca 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(1,2150098844208105591415719610859524),(2,463922444504342535),(3,53332488675353),(5,137451705696443),(6,16644776003),(7,3173137230899041058820),(10,119860593524869),(11,15504023604),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,26391030702085),(19,37936372719621),(20,139103523110999),(22,1376296),(23,139103322087612),(29,783715406342881332),(31,9334737104521325355032),(36,391858250309730311),(37,104465953792135),(40,563017030140936269),(41,2040039),(42,67627347927078),(43,648565629368213529),(44,309517050119110522834740813868),(45,125354057506916),(47,391835709717291015),(50,184665178586120197),(52,1335320),(53,1139537709519003701),(68,1062963875027230853),(71,139103724388497),(72,16980582553),(75,563003284902903825),(78,8781505959783715446919),(84,67102983767830900373586054),(85,32038674262801896899411984),(88,108097937136992260),(89,534853873785734690390368469137),(90,77380550659309886483300463),(96,127006345150599),(98,549493036112060435),(99,51682885181459),(105,68727664648261),(109,1787984033016807494),(110,84030527453283572114432018),(111,68177841971287),(113,1031425480005959732),(121,56631157776422),(128,68723033874464),(129,13429792686745225437225),(130,56631426015279),(131,972878684850667656),(132,12684992564),(133,95119098552372),(140,7181492294),(144,17614238560737193540154000016945651734),(146,1135030812699361333),(147,1819522976048447520),(149,19949194669693524028571654),(155,932349587209011350),(166,14161658060),(167,4161118240),(172,3763559177234906529796),(173,15089733919008555704326),(174,2515281263461055165612601863847968),(175,53330340872217),(176,1139538264174731440),(180,139103590449315),(183,8191291221915823628433),(184,463926289976598566),(189,3800470679780835139593),(190,116008745615412),(191,88255274419400942389723140),(192,846777896962129972),(195,92919806599220),(196,125905424130100),(198,101166680678452),(199,125905692565556),(200,138547458769020),(201,774711505958502453),(202,68725651234869),(203,1026915284316102788),(204,1859653),(209,1324083581899038726),(210,101167016476724),(215,68723033874452),(217,563017029201076269),(219,1035923583082487942),(221,16779034843),(222,108308808261640),(223,684615868675948568),(227,8389492796),(228,139103590686889),(231,55530035027973),(232,1842040974185308206),(234,122406174390867410452365318),(239,734155465248194585),(241,441403896880578610),(243,1107989974287040564),(245,102266259734690),(251,10268639318),(253,7315234848),(254,563009333827641380),(255,60480052142127),(256,118759605084296),(257,68726724927508),(258,553977392339886100),(261,75264081897717704300724277),(264,15906218144),(266,4612163453318632742937),(270,56629546967087),(273,1459221259547115524),(275,11342487604),(276,16711622708),(278,16912310325),(279,999888188054118550),(280,549493036447866899),(287,103366039732276),(290,47833252306965),(297,2150170653798176453410861072367660),(301,1026932878448140429),(302,1466420),(303,12550701108),(304,123615875086331373792002073),(307,10134519894),(308,8389484597),(309,1108012517295775942),(310,1040434879291195444),(313,29139474259987),(315,16980582452),(316,103366442385460),(317,103366442500148),(318,12416524340),(319,12416393268),(320,557135888794662534491845754932),(321,138555176222816),(322,101166211080255),(324,91811972677657),(326,1648384540672770126),(327,104465954029718),(331,1116994423688986677),(333,1135011022429847605),(334,16980090932),(335,139100905906228),(339,238718270792998917),(340,136901815468084),(342,135252279476276),(346,32038858743756181790359570),(347,548905),(349,7382720599),(350,135250803105844),(351,58830785126470),(352,138555311210685),(353,1013430322749120654),(354,972846245767192617),(355,53330340814865),(356,9298267022916855414939),(365,1026918033095172228),(366,16711450676),(367,8412152194057900466201),(368,139100905914530),(369,140754200363060),(370,101167016550452),(371,936861434180272273),(373,1031425481684066356),(383,463926290983280672),(388,80273342496835),(391,1044962118283829335),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(399,2535563672762512247592843668373550),(401,1459221259950268420),(403,103915527094324),(405,125358017388676),(410,55528894308369),(414,8412544057810801991732),(415,1076456528276422791),(416,689124419125821492),(417,68725987041312),(418,15101001881),(421,138546787024920),(422,68726389456943),(426,56629546836000),(427,123708816703633),(428,191323345518685),(429,262473514794756239832709087236),(431,15053020595190753755202),(433,923326993851793540),(435,68725315878991),(436,932334193106534532),(437,22542136057876),(438,56630687965263),(439,986377388634980484),(440,68727664844845),(441,119860593524899),(444,8389238854),(446,2515281263461055165612601259868192),(447,62871005538427247334113413),(449,887265757279625241),(451,563017027187785773),(452,139103657795686),(453,17181941812),(454,14905532219791767978028),(457,756683903913345044),(458,102266460979345),(459,8389271631),(461,1153045213557817489),(462,67076719501380),(463,4058707082415199346758),(464,262463237560063796651795562502),(465,8389361717),(466,16948995686814389966223647953607786500),(467,139103656943718),(469,16979878009),(470,454892702174330905),(471,16040042590),(472,1013422079700615318),(473,139103254290528),(474,12617809972),(475,139103522725988),(477,828760199649312820),(479,3763590707928984002585),(480,68722496970784),(483,136350784225332),(487,1026922426577354792),(489,29138736037893),(490,125906430828596),(493,9150242665829321605160),(495,1393962650816102994871799345282557451912462380),(499,2150158270771006118239077379776518),(502,1139547610291699765),(503,563003282755493913),(512,170159296342099787378513737324039007223852),(520,515036255277607906321127030918),(521,12349374516),(522,936843840987472014),(526,68177841807427),(527,9335083949321390432416),(528,563003286044237856),(530,119687567288493311217205314),(534,1819512527131058208),(535,262463237560063796651325702148),(545,262463237560063796651795587078),(552,562979093835259945),(553,138548733771828),(556,224307217989731),(560,463918594938707993),(562,1010196854899879905402200621122),(564,53332153065504),(565,139103590686772),(566,135802304004148),(571,1107981725869457460),(574,16979796020),(577,1040435979876483124),(578,12349366324),(579,1769619),(581,1040432680938971271),(582,8707908163813708087502),(583,37782843005095835620360252),(585,16980361435),(586,129757943210147),(588,1040427731458900020),(590,103366442246196),(592,3800484196624749502471),(595,140754200338601),(597,26297199033400585795837956),(598,828757999954968628),(601,32988100501521),(602,9076626775185985576968),(603,16980049972),(604,1026924080409083956),(605,8389492795),(606,9261310487124506099878),(610,1639370194458083372),(611,1112481477876703300),(618,1135001674835918901),(626,9298046316844944588853),(627,131407076188334),(629,11007107124),(630,37782843005098584399429692),(631,3154452512),(633,8214613602077204696530230297436181),(634,135255501365411),(635,140754468790439),(637,2751758353),(641,55531914272813),(645,10939768893),(646,562979093499682854),(648,1182071540700742911100902374766373612128714758),(661,135802035404852),(662,557126216613310835667697254534),(665,490921499461754888),(671,901179),(672,828731057825914967),(673,262474420603564626032179019801),(676,60480052510807),(678,2535563674878316944388579479855129),(680,68725852823612),(681,67706856449385149200736392),(687,67294702850284430108386867537387028512),(690,37782732329132792289239065),(691,75264229426573817315500073),(694,89070240841860),(697,1031448572636536992),(701,15101100185),(702,689131017068421206),(709,9297848144166682435708),(716,68727664902197),(717,16712007833),(718,1787965337157812228),(719,1751958533056086060),(720,1823994134176776196),(722,1842008532686258180),(723,563006032944021557),(724,3318031),(726,3252501),(728,3318037),(730,548888),(731,108099036648620036),(732,3252503),(733,14499438108649850052614),(734,262470492037476332793191841836),(735,1841985443277717510),(736,3219739),(739,3252517),(742,3252519),(743,68725986926624),(744,105015374389413),(745,3350823),(746,1769972931565568044),(747,1787960941393371154),(748,1783483730447679532),(749,1040435979876712487),(750,1819512527466643500),(751,1842030525603495980),(756,14794766178158820032578),(761,3318085),(763,14942340130748496445506),(764,21442624430087),(766,3318097),(768,3318111),(770,68725987008559),(773,2039961),(774,80273342496875),(775,29140346839060),(778,2875675),(779,1580799754298769412),(780,1026900988382969956),(781,1134987379439861884),(782,80273342496854),(783,15369699533),(788,1035908187637710950),(791,684627416702812184),(792,1008886589873487968),(814,56629412298759),(820,15089828501747556081668),(823,68726255362056),(825,1040457422635385037),(828,454900949786730537),(831,83572547723273),(833,55528894136325),(835,463893304023654407),(838,1787965337627672585),(839,101161982763095),(842,2150098844208105591415721020260358),(858,1117012568181407864),(864,32040297616812779986280454),(868,887298197302730884),(870,1062963875027648645),(874,2048766033420227578026672261546020),(876,1108010315654938774),(878,1324114921604702248),(880,1116972980930379896),(882,144296839433610434885571216589253932892164),(902,252559716803036370987714134020),(910,56631157776466),(912,9298280511169976664088),(913,8389378110),(914,15034212557),(916,4612163456067411886140),(917,56631157776406),(920,1794264),(921,1677901841),(923,51682885394454),(924,2056408),(926,84122774044758),(927,140754468921580),(928,60480052568134),(929,20771398479255693815495819495978942508),(932,123705327009928),(933,8389378095),(934,1013423728363749521),(935,855768601864618126),(938,4095636594410358423596),(939,140754468774076),(940,56630687506451),(943,16980582569),(946,999893686149103761),(951,140752589643984),(952,238713322386694149),(953,6510305342),(954,15905824828),(955,68722496839697),(956,8389361724),(957,136901613223960),(958,454896551270432809),(959,8781663611061588770958),(964,45633759518740),(965,53332153090118),(966,274854729019115366590001463342),(969,1013431976446255264),(970,137455464104083),(971,15369699461),(972,8301823051074750234764),(974,6510329873),(975,75264081708555524902273188),(976,2150190453584585897409895756611588),(978,55531914207237),(979,8296188897091790514343010029862916),(985,563003283896442905),(986,43985163067417),(987,1002769214664167623753611198530),(989,53330475188249),(990,60480052543575),(991,8191138089631076319382),(992,38487470710809),(993,549495235941089324),(994,83015275585556),(997,17614319710183555543598510614759227398),(999,972833048876195881),(1002,609122116483713265018054885463),(1003,14610298737421724516418),(1007,103364831617157),(1014,26391030841369),(1015,1044961022799282309),(1016,238708374114467845),(1017,22542136057878),(1018,12617777299),(1020,7674638263316085088398),(1021,563000534983155732),(1023,53332152991795),(1024,53332488675360),(1026,53332622442513),(1027,14094090387),(1029,14698381472),(1032,113260906021007),(1036,1153058410315186401),(1038,53329065615382),(1040,136905708282040),(1042,936844940499099784),(1044,139104932864184),(1045,147),(1046,60480052568102),(1049,33551491928950896100589612),(1054,8389509214),(1055,60480052568151),(1056,74355727109816184658968663),(1058,1071953480082833553),(1064,95119098388615),(1065,8389492828),(1066,53330877685777),(1073,8301827554674377588872),(1074,103365167284357),(1076,56631627538470),(1079,8389509182),(1080,1130533264211607716),(1083,91812442480676),(1084,499953440211329074),(1085,499952890321297440),(1087,26391030824985),(1090,16912310332),(1091,125358419968160),(1093,8187682863),(1099,68726724976693),(1100,4575283464424686755886),(1101,2435204416456364179460),(1102,1338760365869130634451910846971913),(1103,7181475876),(1104,10847149439983603220486),(1105,8389091360),(1107,8389361723),(1108,51682885632070),(1110,56631425687559),(1112,59380540940324),(1113,56631426277455),(1115,59380540940356),(1119,876638),(1120,770107),(1123,67076719501344),(1125,563009333827764284),(1127,2435204417556077133828),(1128,108312969494662),(1129,53330877554705),(1131,1324083581899038729),(1132,454889953395154949),(1133,3221610528),(1137,932341890627543180),(1138,269902968788186869195566759980),(1142,68723436593188),(1143,43985028849689),(1144,262471701406026817888745537580),(1145,1139540459775164578),(1147,56631627382820),(1151,67077122302031),(1154,14610298741271156064322),(1160,112712559624337),(1161,936844940499099788),(1162,6493974569610130817159),(1164,47830903496711),(1166,68726255534157),(1167,7305658333200229924999),(1170,56631426162767),(1172,32988368936977),(1173,463926292795170823),(1174,2545947948336170573830),(1178,140754468946149),(1179,125908712800453),(1181,130298906689604),(1182,855785096015429767),(1187,1139548160047677613),(1188,1794244),(1190,53331481591816),(1194,129757876101284),(1199,1153052362329686097),(1202,2150168177918503742550628370685956),(1206,563003285842878496),(1207,8389156914),(1209,1712195),(1211,8301967182757513920662),(1212,6510272579),(1216,548872),(1218,981897982155882520),(1221,15033098307),(1222,68723033915428),(1224,8560050449808729710601),(1225,1139538264443338916),(1227,6308945987),(1231,140754468667580),(1232,1013428677374501024),(1233,14647106646730057334788),(1234,56630687973398),(1235,56631359102998),(1236,123709958062288),(1238,923334691372802184),(1242,1107986674544197779),(1243,123709555146905),(1244,32989308690452),(1248,8187772975),(1249,222108462866476),(1250,981897982155816976),(1251,6912958551),(1252,828746454143213704),(1253,140752589619360),(1256,101166815166614),(1258,122601385639958),(1261,68726859505751),(1262,135252682408099),(1265,29139205824517),(1267,68727664771117),(1268,2056388),(1271,262472003526792244406432153644),(1273,1859780),(1274,53332622811168),(1280,1116971880478351369),(1281,1026913079789002789),(1282,32038674249289998237229062),(1283,1008926177124515936),(1286,454892702778335252),(1288,140754468831411),(1290,32040076413534073967444034),(1291,5839142991),(1296,454892702644117512),(1297,32947139744644019507281964),(1299,68725987008574),(1300,14094540941),(1304,129757876101316),(1314,29140078297108),(1315,56631157776446),(1316,2150190453584401461496005454520324),(1318,53330475089945),(1320,562979093835227141),(1323,55528357437448),(1324,262472305868950137102397882384),(1325,8388993063),(1333,1819512527668027438),(1336,6107619350),(1340,95669055668379),(1342,12819202210),(1343,10847149441632870662150),(1344,131398552559686),(1348,2150185508171584528834970257661972),(1349,123155436830816),(1351,139103724937380),(1353,51132458631176),(1354,139099899183249),(1359,10939727924),(1360,136349576364152),(1361,972885832146034821),(1362,7674566190327542120583),(1363,1605779),(1365,9076843046387410395302),(1366,9150598490336890331256),(1367,1117016417612955768),(1368,139103322103968),(1372,138548599619708),(1374,16980385945),(1375,1153045214162165920),(1376,14698152076),(1379,8560329676284295921814),(1380,792713258540826760),(1384,262473816140686350512724017158),(1385,127005942448278),(1386,140754468323490),(1387,14698610884),(1394,139104060399804),(1397,116011228922022),(1401,53329065615380),(1404,1062963875027648657),(1407,74959046177398833338679416),(1409,17593863929873),(1410,1677885457),(1413,91816133959767),(1417,9445849982155896750200),(1421,124807321944214),(1422,74355948497807898758127703),(1425,124809201172684),(1426,137454054760658),(1427,53327991832584),(1428,16980386011),(1433,1819512527600844832),(1434,1139547611433074913),(1435,454888304127713285),(1439,103365704155281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675972 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36e3eb8a5901b5 0xe5c26c8431073d 0x40df866c83d3 0x7c616a81bf8cbe) (w 0x2852119c54f0ad2 0xc0c0e38381087e 0x1364119840703e2 0x199c2da872310de)) (q (w 0x169c0df41f185da 0x7c617681f10b6a 0x2cd2092c1ed0249 0xb2c3e742338a6a) (w 0x20a41fd8229133e 0xb411984a30dd2 0x3a119c5890ebe 0x14c37586c70d0e))) (q (q (w 0x50c07e80cd019e 0xb7c0dc8a0300e2 0x14e40fb865f0946 0x3a11cc2330dce) (w 0x8e43f942b3808e 0x197c11986e70286 0x1b9a11cc53903ee 0x7dc32f823315e6)) (q (w 0x1a1c1d042cf8a72 0x1bb406683ed1406 0x50c02986eb0d8e 0x6e432f82330dce) (w 0xb8c167853903ee 0xb2119c5890472 0x197a119c2330ebe 0xb2c55e815100ae)))) (q (q (q (w 0x27a202bc58d0eae 0x163449a8559083e 0x72402b802c8473 0x9fc07140578472) (w 0x74444588da81c7 0xd0c2fb835f024e 0x25e2a78145012e 0xb2093c1d90059)) (q (w 0x127437041898312 0x10c41cb88a88393 0x1de03b802c83b3 0x7f211cc25d0915) (w 0x69c19341fd82ea 0x9f412e89dd0522 0x89419e80b6859f 0xb5e364857a816f))) (q (q (w 0x29f2171c27f0689 0xbde12e804b05ca 0xc429584770959 0x1a413f813d01fe) (w 0x18c219dc0e501da 0x3fc0be82f7100e 0x5f6076806904fe 0x5f217bc5350559)) (q (w 0xb8c09e80e50676 0x289c17d81c482fb 0x1cc03f8341005a 0x1504321407380ba) (w 0x51419d80730c92 0x4f423e845301fe 0xeec24c84eb02d6 0x394076806904ba))))) (q (q (q (q (w 0x24f2039c17d04fe 0x14ac17a88d101d6 0x12141dd882b07d2 0xb203fc52104ba) (w 0x5ac16782910512 0xeec0d2827b05ea 0x1cc12e81bf090a 0x50c322407f80fe)) (q (w 0x514330417d8c6a 0x27c05b4145827e 0x29f414883bb044e 0x2de175818d010a) (w 0x19aa144c2f70df9 0xa240a182cf85ee 0x2da144c07300fe 0x19ac31780b78a6a))) (q (q (w 0x2a2a19dc25d00d2 0x50c34286fd016e 0xa2407580e90676 0x4f412e814502fa) (w 0x1e6205bc07f00e6 0x14b2144c09f010a 0x27c07581a7044a 0x21419e80b88677)) (q (w 0x2a8455683c705d6 0x2bac28e8535164a 0xbd404f833b0522 0x9741dd433b84ba) (w 0x1cc09e833b153e 0x21da19dc0b700fe 0x5ac01682910482 0xb9416e822714fa)))) (q (q (q (w 0x14d407580e90c5e 0x974034866b0c6a 0x89e19d807f00e6 0x4fc32785351041) (w 0x2dc03f833b044e 0x4fc17b864e844f 0x1cc167822700fe 0xbda167c22700fe)) (q (w 0x23455242f7844e 0x29f43b2804b155e 0xf4434b809b082a 0xc9c0c681c88677) (w 0x63634b82f514fa 0x6dc40382890dc1 0x120c14783c70a42 0x11b20c6c18d03ce))) (q (q (w 0x79c147804b0502 0x1fe416d81808097 0x29f419383d510a2 0xb0c556804b05ea) (w 0x1a5c0c680110136 0x2dc11382cf05ee 0x4609e825d00fe 0x12e26080d3116d)) (q (w 0x1c8c26d84d9063d 0x19aa03fc54f0b06 0x1cc0088229037e 0x6062c6838a816f) (w 0x4241938a7d12ed 0x29f44bb87be831b 0x1e640468aae837f 0x4ca0e4c16f013e)))))) (q (q (q (q (q (w 0x1d3400d41e78136 0x48c046856d01d6 0x1fd43ef811f022a 0x89c59f8a7c844f) (w 0xc5c1458530844f 0x2c8c1608133003e 0x10d408d808d0036 0x27c3cc8289086e)) (q (w 0x4241938a7d02de 0x4d2084c3d104ba 0x89a09ac139050e 0x4f400881810212) (w 0x192426f877e8213 0x12ac1fb89a5065a 0x3ac1c980210046 0xb421b863f01aa))) (q (q (w 0x63c25c413984fa 0x9740df818d047e 0xc9c08f416f886e 0x5bc09c8129014e) (w 0x2712053c82b04fa 0x47404980371292 0x20ac07581290042 0x47c05183268273)) (q (w 0xe0c32440a98152 0xa64290853707d2 0x204412e80a9025a 0x148451440a98272) (w 0x4bc4e28299023a 0x4e405484350262 0xc9a054c25d1022 0x47e08f813305ea)))) (q (q (q (w 0xbd453e80950075 0x100423d87428077 0x71c43f81c303f2 0x1d2c46082f905f6) (w 0x4ec2118585107a 0x27141ba867f0076 0x1cc09e811f022a 0x18fc325827d005a)) (q (w 0x4fc32880110a9e 0x9b201dc181016e 0x269427686490596 0xe4c255836707ea) (w 0x35407580210046 0x20ac05380a90076 0x190c325863f0ca2 0x9f4016813d0212))) (q (q (w 0x2dc0a1813f0022 0x275409a403b8302 0x3e408d80250956 0x104403880b9046e) (w 0x9f401680d50102 0x25633d80190026 0xdcc04680810171 0x4c13e80950586)) (q (w 0xc6c26340958032 0x4b41b98299071e 0x29e0b2811d1582 0x2854054c32f03b1) (w 0x234084c373080a 0x29e349867b014e 0x29c09483570211 0x1a4c33d825d012a))))) (q (q (q (q (w 0x2560b1827d076a 0x4d4040811b0171 0x12fc04a84370142 0xed42b481c70702) (w 0x842a783d10a16 0x640b1869b0d02 0x4f401d801d0026 0x4fc008827d00e6)) (q (w 0xee0c080b70286 0xe5442283af0dfd 0x8fc12f8327053a 0x21fc3f6816b0336) (w 0x1a1413e802d04ba 0xec039813f02fa 0x25605b81430022 0xbec39183b30dfd))) (q (q (w 0x8a401d86fd012a 0x25605b81430022 0x29e11483b30df9 0x105409a882514f1) (w 0x7141e480a100ba 0x2444405816b140e 0x13b416582fd076a 0x29c37f86e70862)) (q (w 0xb409e80950846 0x1cc09f817d04fa 0xec37c86850d96 0x4605b81430022) (w 0x71a01dc8710aed 0x1a5a039c4bf0a16 0x401480958ebe 0x1d0c1998400814f)))) (q (q (q (w 0x10c427640b79182 0x71c4e080b70173 0x153c21d850b06e2 0x18a4230802c8213) (w 0x1834084411b80d2 0x186c30c83750612 0xc4c30e8325014e 0x129424b811a814f)) (q (w 0xcaa084c3130636 0x1cc30d40a7814e 0xc642518993092a 0x1ce053831311a2) (w 0x142c08487750929 0x42618980010c36 0x187408480730d2d 0xd3a039c0a70626))) (q (q (w 0x843e0802d1322 0xc6424888d3065a 0xc4c0b288d10636 0xc4a053c0730c62) (w 0xd0c478410980d2 0x153c215811b918e 0x3542638298823f 0x50c0ef87f305da)) (q (w 0x186c0dc816502ce 0xc4c18d81b90052 0x42430e80730c62 0x864260811e8253) (w 0x77c0af88cb03ea 0x430d81430a16 0xc4c18d83090c1a 0x1cc31881090c32))))))) (q (q (q (q (q (q (w 0x1b4010411f8c3a 0x234402e81d304a2 0xb4254810902ca 0xc4c08f86970252) (w 0x14c0de86288213 0x424189811f0d2e 0x13e43cf41098c3a 0xc4c0b284a70546)) (q (w 0xc6408484a308e2 0x18342a6411f91a2 0x117403986310612 0x186c029862900d2) (w 0x234418c84a31326 0x47c01681090626 0x47c1148484823f 0x14dc053411f8626))) (q (q (w 0x1692053c109092e 0x334067868d0cba 0xb2c1af87d7047e 0x214c0e38419082e) (w 0x59c25f854f11fe 0x18c403480a70c52 0xc6c468831300e6 0x1872094c60d0612)) (q (w 0x1294096c02d08c2 0x29c3148129092a 0xc4c084831b00d2 0x23bc220836a8253) (w 0x3f42208352825f 0x129412881d300ba 0x4be0b2812f005a 0x11c425f850b0ad5)))) (q (q (q (w 0x18a4097812d094a 0xc6446980a70042 0x42418988d10636 0x4a403480730c62) (w 0xeac34d40218626 0x47c37083130042 0x5a4014861c8043 0x252039c61b0042)) (q (w 0x1ce30d80730756 0xdbc00082770d69 0x186c039836306d2 0x1d7c1058028812b) (w 0xc6400086b5012a 0xd8c1b783690042 0xa630e861b00e6 0x5f2039c27f0471))) (q (q (w 0xd843394095828a 0x4260a8839a814f 0x288a08fc01306fd 0x12c43c64129895e) (w 0x4be25788e4825b 0x2702098c21b03fd 0x54c05941358a9e 0x4e619c81e88167)) (q (w 0x16209dc4570941 0xaac016405986ba 0x596254802c828b 0xb20b3c24b0059) (w 0x60c0164169849a 0x42e085802c82df 0xb20bec4a50059 0x127c01641818936))))) (q (q (q (q (w 0x636151802c8307 0xb20c7c2510059 0x1f401641bd848e 0x1ee03d802c80fb) (w 0xb203ac0750059 0xa840164187830e 0x71613e802c837f 0xb20e5c1cb0059)) (q (w 0x6a401641a7834e 0x6b60d6802c8353 0xb20c2c1850059 0x734016418b8316) (w 0x6ae0d5802c839b 0x6da016c1d70059 0x6e40cb41b78372 0x64e0dc8192832f))) (q (q (w 0xa5a040c1b90101 0x14cc0e341b98372 0x62423941d385b2 0x7660d6849083af) (w 0x15b2034c0ed00d1 0x1a42b6416382c6 0x77e02480b080d3 0x7a612e827f04f5)) (q (w 0x7620ebc17d03ad 0xc2410a41d98a6e 0x1fea0ffc0290c1a 0x2a24094420b85aa) (w 0x7e41c08257026a 0x82c101827104ea 0xa4306830905aa 0x82e30e80690c5e)))) (q (q (q (w 0x86609f87771665 0xe044e1807f0b4d 0x1fe16a8779038e 0x186443f817d08dd) (w 0x1fc1b881f903ea 0x71c25f838109e6 0x82c16a854f0ef2 0xc64010860d0612)) (q (w 0x1a4317843b0052 0x7fc318407f8c3a 0x1fe034862f00fe 0x14c416081630551) (w 0x8a4242831706de 0x158418c825d0a6a 0x58e03f86e10052 0xc52055c88b0155))) (q (q (w 0xc6429b81d909ea 0x16bc3d341d98306 0x24944e385e906be 0x24740e7817b06a2) (w 0x183418483330eb2 0x764314845700fe 0x187401480690c5e 0x1b040ea85dc82f7)) (q (w 0x35c27788a306e2 0xc2402f836b01f6 0xa42a7861d0c1a 0x1a4317817b00e2) (w 0x75603f801108f2 0x1d6409c89c70f95 0x75431484571256 0x183418480710cde)))))) (q (q (q (q (q (w 0x187401480690c5e 0x3ea0bdc61902f6 0x4402f836b125a 0x5c314846100e2) (w 0x1fc0bd81d70612 0x1a431780210632 0x55c43140218c3a 0x55e042818f00d3)) (q (w 0x2fa0bdc4cd12a9 0x21e043816700f6 0x2ec04d807b0321 0x4720eac151017e) (w 0x7ac0a881d78226 0x2220ecc69b013e 0xfa411f814d041e 0x124386408984ba))) (q (q (w 0x96412b87a10093 0x1df41d681750a32 0x84c23a82cb0e12 0x7b437986e30e2e) (w 0xcc4f980890422 0x2fc02e80230062 0x26c0ea81d90322 0x2260a880bb0142)) (q (w 0x1e5405dc1ab0041 0x63429a8b1b051e 0x6460be850682a3 0x7aa0eac4d90e81) (w 0x820b4c169037a 0x1f403b81cb136a 0x17d411141cb837e 0xf341928af883b3)))) (q (q (q (w 0xf404c41f58996 0x24c2d48aa702c6 0xbc38d87770bba 0xc1416582b10442) (w 0x90409f87130966 0x20c05680af0732 0x9041e584cb071e 0x1c40fa864f027e)) (q (w 0xfec19283fd0cd6 0x5f44f9848c805f 0xc941b283610996 0x8240c9402f805e) (w 0x7ac08b80208107 0x19b2049c1b1036a 0x11438640998002 0x1a0c07c82591492))) (q (q (w 0xeb40388175141a 0x10c02380f8808b 0x2b60c384ea8087 0x60422d818b0fdd) (w 0x3840e5859a815f 0x14d403b807d0c62 0x45c0a28106822f 0x1744016410781ca)) (q (w 0x7aa016c28f052a 0xffc0834117834e 0x39c0708162820f 0x60634282bc81cf) (w 0x128c2cd418b8a6a 0x72e1bb8a588363 0x62c3be81b10de9 0x24437f4107820e))))) (q (q (q (q (w 0x41e0c5810705aa 0x1bdc0728b0b0529 0x954152853500a6 0x41e08381b10dea) (w 0x228c45381030021 0xe3450a89e68317 0xde42fb86210316 0x4e42a78333138e)) (q (w 0xecc37f86f90d96 0x257a0c5c1070dfa 0x104157835102d2 0xdc453f84d71066) (w 0xccc2a78869107e 0x214c4f384bf025e 0xde41af85d3142a 0x153c3428333138e))) (q (q (w 0x1be436585910272 0x41c37e83b30dfe 0x62420940418316 0x1b2c14285a68313) (w 0x62e37b81ad037e 0xa5407080ad0c61 0x6fc29b825d00e6 0x62c02086f7035a)) (q (w 0x1bf41d986ff0082 0x14dc0c04073820e 0x28c2070c0410dee 0x153c2cc84bf0652) (w 0x1bf41d986ff01c2 0x60602086f7020e 0x841ee82c90195 0x30429b845b0302)))) (q (q (q (w 0x38407285a705da 0x1bfc02086f70d96 0x60608386fd0766 0xe041b889ef016d) (w 0x153c16a85690b32 0x116411880d0816f 0x270c2ef81730b62 0x954228898d04e2)) (q (w 0x4d405b86f50302 0x38416a85a705de 0x3b437c86cb00e6 0x1bf41d986ff0a9e) (w 0x26e2020c041020e 0x1d448a407385a2 0x1d940b181670116 0xd3205bc1491056))) (q (q (w 0x41412940e185e2 0x20cc2c18741107a 0x118a082c54f08ae 0x12083c4c302f2) (w 0x6a455540058856 0x24ec28241638306 0x13840b181bd08aa 0xe40c941798306)) (q (w 0x6c00a80208303 0xa9c4b24015803e 0x6e38e851907ae 0x11c200fc18502f5) (w 0x1fa0bdc4d3030a 0x2ea03bc07700fa 0x9e2016c02d02de 0x1f60e2829f0216)))))))) (q (q (q (q (q (q (q (w 0x78a020c0410dcd 0x28400a40bb8812 0x1cc09482028217 0x62e0208660830b) (w 0x5240458167017d 0x6a6456800e82cf 0x22720d8c865047d 0x44403f41e380da)) (q (w 0x23403a807b023a 0x8203fc18f135a 0x4e00e80130032 0x225a00cc1411605) (w 0x2f200ec1dd025e 0x42e0a489ad0216 0x26b408583c90029 0x8142c34111831e))) (q (q (w 0x44c09b41f58b02 0x11443be8128826f 0x17cc191839c83f3 0x1df43108173025e) (w 0x225c168810311da 0x10642a781dd04ae 0x98c08b4103882e 0x45e149828f03da)) (q (w 0x5ea088c1490221 0x13242bb88f30a4a 0x5ee00982e10e0e 0x247a0ffc8050c9d) (w 0x12020d5c0750356 0x45c4e142038bf2 0xa4a08bc01305da 0x4c53e81eb04c6)))) (q (q (q (w 0x82e2fc83a0840b 0x14944c9818108dd 0x162425184c9126a 0x83e03a80208303) (w 0x84e198833707cd 0x820a0c14103fd 0x50432741ff815e 0x86e47186b48283)) (q (w 0xb820f5c01303d5 0x4c19342218026 0x8c600983ba844f 0x29f2117c013045d) (w 0x4c56342398026 0x92e0098ad4848f 0x2a52126c0130ec9 0x4c04742518026))) (q (q (w 0x2ce00980b2811f 0x2da129c01305ad 0x4c0b440b78026 0x4e009809282d3) (w 0x24e0ce81310385 0x2c9a0cec3a30e21 0x10941af868d02b6 0x97e0a1896d0852)) (q (w 0x9b61b083c51625 0x7344c9851f0db1 0x28c11a828f067e 0x2a8401082f5034e) (w 0x11740be879702f6 0x96c56b40a3890e 0xf6c08580bf135a 0x50422381490772))))) (q (q (q (q (w 0x2a051c4870146 0x5a4110855b05e6 0x1bc421580a3037a 0x19a2005c71b0286) (w 0x10641af812113c6 0x50c2a7880111fe 0x1b7c2e7825e8147 0x19ac0a186f10e26)) (q (w 0x42e1ed8110817f 0x1b7c005896d0145 0x1bf40a184030e26 0x2e378870f0cd6) (w 0x60c051c1ad061d 0x2e37e800b0de2 0xef41af815b06d5 0x10ac48c8447138e))) (q (q (w 0x1c3c0a0c14308d2 0x1c4c36f871b00d6 0x2c37e866b0de2 0x36406b80be82f7) (w 0x5ec37886fd103a 0x2c9a05fc00b0cd6 0x246422383bd07ce 0x1b7c4b68469017e)) (q (w 0x1c40a186f10e26 0x1bf40bd866b0016 0x2abc24986b48017 0x135c41f8706817f) (w 0x5841e5850902fa 0x9b40de80bf099e 0x1c3c005858d0496 0x586378871b00d6)))) (q (q (q (w 0x28440178b1d0e0d 0x2fc2678abf0e7e 0x16340a5826d05ea 0x1c3c0b081b90496) (w 0x1bc438d806b0b1a 0x83414d402f8016 0x6ec560880b0aba 0x2fe415810b00d7)) (q (w 0x21e1268087016d 0xcc08a86cd0d69 0x1a40408211023a 0x93c3fc808b0142) (w 0x2fc03f8aae80d3 0x3342d082190c9e 0x1b7c48c80fd019e 0x52c16a85610e26))) (q (q (w 0x1bc4335802f0016 0x2a841ed8156805f 0x52c043408181d2 0x26b441583da810f) (w 0x63c0408087155e 0xbc09f864f07a2 0xbe005814b0cd6 0x21e48c844301f9)) (q (w 0x1a61e8814b00d1 0xa3c55782e7036d 0x1a411c824d15a6 0x2de1e8814b0676) (w 0x21448981d703d5 0x2dc0758aa100d2 0x21c09f864f07a2 0x1bc438986df0296)))))) (q (q (q (q (q (w 0xbc0dc800b0cd6 0x20421a824c805f 0x1c402e811102ce 0x19ac0178a0107a2) (w 0x6b4123400b8016 0xc0c49489c2805f 0x20ac03b80fe80d3 0x2060df80e5028e)) (q (w 0x86a03cc07915fd 0x2b0426a824f135a 0x2de17a8552810f 0x7ac04d81130e9d) (w 0x21404586e10472 0x1e405b8251010e 0x193c0a380e51056 0x1bc4215800b0f3a))) (q (q (w 0x45411740878876 0xff40df89b68137 0x2fe00580870dfa 0x1e4c557809b0d69) (w 0x1c1c0728325155e 0x5541fe857b1442 0x1bf405f824100de 0xf9204dc00b010e)) (q (w 0x2a8c12984870166 0x2ce2bd83fd02aa 0x39441580790e91 0x193c04386fd0016) (w 0x7dc32f400b8136 0x21e11986f280f3 0xffc24380770401 0x26e332814500ef)))) (q (q (q (w 0x1de336872100ed 0x150a05fc37d0889 0x3ac01040ff82ea 0x26e029809a8217) (w 0x17dc18187c5022d 0x23fc16a8419082e 0xb543bc854f0286 0x21456081108227)) (q (w 0x190c0a4811d80f6 0x56c01e861d0432 0x106420b85f706be 0x153c47f882b05aa) (w 0x21c29a818d0226 0x1bb400580530dd6 0x21c16a87790d8e 0x14d440c403d8016))) (q (q (w 0x59401e86e70b1e 0x1594375403d8016 0x2c043803d00a6 0x14d42b388188227) (w 0xf404382d507f6 0x2c08986e70b1e 0x14d40c68546807b 0x2dc0168204810f)) (q (w 0x83a016c18f024e 0x272a016c02d00f6 0x163c03dc3fb0296 0x2c0b280868227) (w 0x524415802c810f 0x3dc00c80d50ca2 0x45c52340198286 0x33406785a101aa))))) (q (q (q (q (w 0x269c21581431232 0x1c4438b86e30032 0x16240b280530506 0x14d401e80870b1e) (w 0x54200cc00b031a 0xa4c2d085290046 0x48406a80d7022e 0x108448c841905da)) (q (w 0x1bdc21588010f66 0x14d402986d30e16 0xcc0934023831a 0xfa40b481eb02de) (w 0x14bc13181a702a2 0x354149828f0a52 0x5943d982ed134e 0x64011818d0a6a))) (q (q (w 0xf400580870b1e 0x52403581108067 0x1ccc07d864500ba 0x17619983f90846) (w 0x4462d081170605 0x49e16a80fd00ce 0x36409380cf0221 0x1be402e80d501ae)) (q (w 0x162401180330d96 0x14d401e80870b1e 0x6416a800b031a 0xb408e8a8a8033) (w 0x4f40a180951056 0x163c0b280ed0032 0x2c0c68535010e 0x8e1fd89ca8033)))) (q (q (q (w 0x138c08f809d0041 0x1c9408a80150752 0x92404f824d0266 0x20ac3ce86490292) (w 0x3540f081e50472 0x10ec2c4881d0496 0x14c01e80190856 0x35c21740338016)) (q (w 0x106420b87710242 0x24640198711033a 0x1c2c36980190286 0xce01e800b00a6) (w 0x14c01981130ded 0xba40c040338016 0x132400585890af2 0x211204ec01900bb))) (q (q (w 0x502088c2491502 0x4762158979117e 0x47404e807b0de9 0x162401e80190066) (w 0xcc00c80ff0016 0x3fe01186f480f7 0x3b404a81110495 0x3fc434819b0046)) (q (w 0x162403d813d013a 0xcc08e83330016 0xe82011c03d0032 0x1ee3f980d701b2) (w 0xb5407787890e39 0xb5403d80b907f2 0xccc00580230506 0xf400c8033023a))))))) (q (q (q (q (q (q (w 0xf418584608047 0x128c40c409d8032 0x1be415f87030b1e 0xccc08e809d0046) (w 0xf400585350032 0x19a40ec40198066 0x2c00c809a8047 0x162400c80768067)) (q (w 0xb404a403d8016 0x1edc08b402d827a 0xb4523880111fe 0x10ec4e383f901aa) (w 0x20ac2a7842b0666 0x14d42cd818d0cce 0x5942da8087007a 0x6403c80330016))) (q (q (w 0x138c0cd8844805b 0x1c9408a801510d2 0x1cac06a824d0266 0x78417a8249013e) (w 0x17433181490496 0x1e7431a843b0b12 0x10ac00580530cca 0x1e2019c01900f2)) (q (w 0x16da01ec019134e 0x67c079405d94a2 0x10ac3c583d900ba 0xf400c80790666) (w 0xccc019866d0ffe 0xb400580530cca 0x2c305801900f2 0x64089818a805b)))) (q (q (q (w 0xd42005c02d0016 0x85200cc33700c2 0xe9c388402d856e 0x18403380028067) (w 0x268c1a7400381fa 0x1c3201ec35b0fae 0x3c4011405d8d06 0x16f410e886e8047)) (q (w 0x271c1bc81af1066 0x1de03983330272 0xd3a03cc3890e21 0x190a043c0fb0566) (w 0xfac047831b11a6 0x100c37380330de6 0x5e2047c00b0a72 0x1ba412581630332))) (q (q (w 0x14dc37980570b1a 0xca047c08f00f2 0xba04ac00b0146 0x224042808b1572) (w 0x26e0c183d1031e 0x1a4182823b14d5 0xbc2d081ed1386 0x1fc406680d501b2)) (q (w 0x1b4582813f0e66 0x26c32840698306 0x404a86ff00d2 0xcc0c1841d01be) (w 0x21a034c00b011e 0x25342f980cd0646 0x50c216836b0ee2 0x11743858071056e))))) (q (q (q (q (w 0x9cc0a1820a80db 0x1b438083ad02ea 0x1b63858069056e 0x1b603680790ded) (w 0x1c415b87710749 0x1e60ba8273075a 0x81c4a3832d0979 0x7040c987c10336)) (q (w 0x28c40b580390636 0x116c2648a8f092e 0xefc374408f80e2 0x1a400583b3011e) (w 0x2114321408f80da 0x13dc27d823709c2 0x1ba40ba8a210496 0x1b4047858d00ae))) (q (q (w 0x1b6379806900e2 0xf7413280130195 0x56401084cd01aa 0x5ac0b987ef12aa) (w 0xc3c0cd81b50382 0x1c415b845b092e 0xf4c0ac40138856 0x364077805c811f)) (q (w 0x1c240ba8079011e 0xadc21580c70026 0x4e005803300e2 0x1f0202ec2b700f5) (w 0x9ac19687b506ee 0x1ac01e80a7002a 0x23c06684230862 0xadc1e980f914e2)))) (q (q (q (w 0x22201ec45d00e2 0x354569824f0116 0x4fc32883d1007a 0x14e40dc814b00ba) (w 0x4c37f853701be 0x1b401980690002 0x146402440138016 0xbf4022877d019e)) (q (w 0x288403c827314ae 0xadc009870902ea 0x406f806900e2 0x71a009c06d0016) (w 0xa3201ec2d90986 0x852024c627120a 0x4c37386c70dda 0x222c52d81c280bb))) (q (q (w 0x40c0ca40698a9e 0x2b44021834e80d7 0x4a412c845f0d1a 0x6bc13882750bb2) (w 0x153c2cc8381026a 0xba021c2d50ef2 0x60c00f80af04ce 0xd742a887c2803f)) (q (w 0xdc42ef86130836 0x169c177801f0dd2 0x4d41c086c70dd6 0x1bb416a85990ef2) (w 0x17421d80130a9e 0x288417d8078803f 0x1de41c082ef0252 0x1a416a85990b4e)))))) (q (q (q (q (q (w 0x7c15b807103a6 0x1be200fc0130a9e 0x1b2a02ec4b113b6 0x1cc055804302be) (w 0xb541348b05035e 0x2bc545406d8a9e 0x7b41b882470dea 0x1bdc4e18183035a)) (q (w 0x9a42d3821509e6 0x166416a87790702 0x1b6036898b0a9e 0x14645388a17091d) (w 0x270c080838701de 0x169c177804309e6 0xb543bc838104d2 0x26a203cc54f0b32))) (q (q (w 0x344b989970846 0x14e4036843b00f2 0xb403c400d8016 0x7c134800d056e) (w 0x21e4526400d8026 0x5fc1218457105a 0x175450285c70bc6 0xbc452640138bb2)) (q (w 0x324009401f8262 0xc00782cd04b2 0x291407b8b050dda 0x50c07e806700c2) (w 0x52001c6c7003e 0xf44084876f00fe 0x1b9c321858d0296 0x340018b050de6)))) (q (q (q (w 0x1b942f983228007 0xbbc4e1894d010e 0x33c0af87bb03c6 0x1bb400f8143019a) (w 0xcdc09d82228027 0x17642f985a10d1a 0x4c1668a6b005b 0x50c06680cf0dda)) (q (w 0xd2443d4013803e 0x172c0d188a108fe 0x3ea030c0610b76 0x9bc28b80610352) (w 0xb4c0a7815f03de 0x50c06680cf0026 0x88a009c6c7003e 0x7e2f985a1066e))) (q (q (w 0xbbc4e181e30dca 0x186181830705e2 0x155c15c840d021d 0x17042ea82571182) (w 0x19e18082430bc6 0x88c18e81d50785 0x168419b8019069e 0x19a00cc5f30bfa)) (q (w 0x644e183010262 0x33c030813f01ea 0xb42ee406d819a 0xb409888da805b) (w 0x68430b843280f3 0x143c2aa80551166 0x29ac26d85870b06 0x4fc07a82f90032))))) (q (q (q (q (w 0x1bb403682cd00f2 0x15600980cd019e 0x84a036c2cd00f1 0xd242bf8385081e) (w 0x2284086847f068e 0x170c07d835911ae 0x167400786130b96 0x334067815b0b76)) (q (w 0x3c19b8202801f 0x9bc28985170a32 0xc1c0fd81ef03e6 0x76c0ee86ed029e) (w 0x2ac400a400f85a6 0x1b9c3218b2900fe 0x24a4379800f027a 0xc009805505a6))) (q (q (w 0x29fa001c6c7001a 0x4a418680090b9a 0x1cc0d780430bb2 0x1de40e3838101c2) (w 0x228c016400f85aa 0x644e1401381c2 0x4c09f80f500ce 0x33406782d501c2)) (q (w 0x139a009c215001e 0x99c03a81ab067e 0xf4404280210322 0x1ba441584d5031e) (w 0x1ddc09e86e70c86 0x4c0f6810106e2 0x153c2b08479042a 0xc16a81c7097e)))) (q (q (q (w 0x2812009c00d0dda 0x120407a82570202 0x24188898112de 0x3840078013061a) (w 0xe00686ed0006 0x1442007c0010dfd 0x142a4872b09b2 0xccc08c87590856)) (q (w 0x5740034005938e 0x6aa009c42b0286 0x8e455c80210762 0x2240458085011a) (w 0x1944415818f07a2 0x2c14009800f0002 0xccc08c89c700ee 0x1b403040138016))) (q (q (w 0x146401189a48033 0xc1c0f7826f1162 0x1d6400c82d303f6 0x661998119019e) (w 0xd3c1a884310395 0x4fc07780f50e56 0x271c00980050032 0x2812002c3330232)) (q (w 0x1204039821f035e 0xc4420e82450f7a 0xccc08c80050012 0xe005800d0006) (w 0x160b6860f10fd 0x7d42c185550865 0xbf430087ed08f6 0xcc434a8a6b05f2))))))))) (q (q (q (q (q (q (q (w 0x1bb4002836b066e 0x2bcc0388093056e 0x9c428b88ac8013 0x9c11140138d2a) (w 0x1f0453582fd0be6 0x4c022836b0012 0x3e400286ed0126 0xc00682b700e2)) (q (w 0x17741d6801e800b 0x33c03882b70f42 0x18540874009819a 0xae426c840d0866) (w 0xbbc2ab853f0f76 0x4e16682571182 0x240b6823d10fd 0x1c404986ed0026))) (q (q (w 0xc0068005019a 0x296409f8260800b 0x6c4e3842b06be 0xdb415b846106ee) (w 0x1419981190f6a 0x197c001c00d0006 0x153c4f783de800b 0x3ac07481fe8013)) (q (w 0x7b401e802f0cc6 0x4d417783810012 0x16d42d38779038e 0xb5433281830cce) (w 0x14001803f0cda 0x16f421f88a2801b 0x153c47f841711e2 0x6622b81068027)))) (q (q (q (w 0x1de40708013091d 0xccc09c8379138e 0x26433385b505aa 0x2c00680050006) (w 0x153c0d9878a8027 0x26400983330037 0x2c0028003001a 0x4e44e3848e8027)) (q (w 0x1404c801305aa 0x199c2da800b001a 0x1a42cf400d8006 0x2c406880630b56) (w 0x9d433c82590056 0x4e0ba88ed04de 0x4d417783810011 0x2639481c70ef2))) (q (q (w 0xbb428682550bb5 0x153c3948009070e 0x14e433282d50372 0xc04c86670b6a) (w 0x7e005800d000a 0x9e302806b0bb9 0x7403780930b79 0x41200ec37901b6)) (q (w 0x9c00e817511da 0x271c09c83790bee 0x1bc06d401d8666 0x7400c81d30036) (w 0xccc4e3813906f2 0x1404c801f0033 0xc2da8667001a 0x106423240038016))))) (q (q (q (q (w 0x360d78184800b 0x6e0208abd0de5 0x190a00ec0810005 0x1fd42be401f84a2) (w 0xc00580010c86 0x11c2df8004804f 0x96439b878b06ce 0x14417781f90a32)) (q (w 0x289c2158779038e 0x3b42da86050a9e 0xb616a801d0006 0x146412c832103bd) (w 0x5d43be867904ea 0xbe00e800301da 0x2f200dc01b0005 0x13f427f8643004e))) (q (q (w 0x264c0148855014a 0x149401b831b126e 0x15dc57281230076 0x1bcc264801d0af2) (w 0xa600181471056 0xb1c321857d016d 0x10400e82cb0442 0xee001814701ca)) (q (w 0xa44f480370105 0x51c01d85770246 0x1bcc264801d1056 0x2da014c0030082) (w 0x13ec321801f004e 0x39441581470076 0x5d400e80030de6 0x2c00e8029076e)))) (q (q (q (w 0x10ec00d401f8de6 0x18c058401b803e 0x8f40e98259004a 0x1064006812903f2) (w 0x4d43bc81c700d6 0x7400180ed0b6a 0x3600d845d05aa 0x1ba40fe84c30025)) (q (w 0x7400180ed001a 0x10400d82d50dda 0xf144d0400d8006 0x55430f83e5029a) (w 0x72009c00307fa 0x4c374401f858a 0x3400d83fd003e 0x4dc0f5400d8006))) (q (q (w 0x2841e484150472 0x202c48880148027 0x8e40f38020802b 0x454560808b010a) (w 0x27cc2b9401b9056 0x6c21c8937049a 0x19442c580b70026 0x1e74072882b028e)) (q (w 0x3400080410856 0x7200dc0030016 0x2dc009401f866a 0x39441580150b16) (w 0xbc165800302a6 0x6c384801f0ca2 0x4e005800d0002 0x1c2419989550065)))))) (q (q (q (q (q (w 0x1bc0b58175069e 0x1944272821109f6 0x2c0068001003a 0xc2bd831b02aa) (w 0x4e00180130166 0x8b4001802d0081 0x4c005800d0002 0x641358648802b)) (q (w 0xa6417683010482 0x14bc3a4804f009a 0x94c01080b30a42 0x1cc4194893707ca) (w 0x3b42da857b090e 0x34000801d045a 0xff400982d50016 0x2200dc003002a))) (q (q (w 0x16d427281ed0032 0x3b416a8001045a 0x34001857b02aa 0x54009801d0016) (w 0x4a402d81248033 0x1de409a88c10702 0xf442268423038e 0x400d81550032)) (q (w 0x541fe82c505aa 0x74005800d0006 0x271c41940038026 0xa742bb400b907e) (w 0xc23e400d8006 0x622009c00308a6 0x8a00ac003038a 0xdac19980fb0056)))) (q (q (q (w 0x5400cc07108c2 0x1bcc00b80110066 0x1b8c009866d08ba 0x14bc11f401b8006) (w 0x76001829d07ca 0x132400fc7390019 0x14e4201801b0047 0x1b9a013c43b0026)) (q (w 0x6c000802700ae 0x10ec20180228037 0x8e00d871b0026 0x1c6c011846b0df9) (w 0x12d200dc0030036 0x14d40a1801500e2 0x4c33682830452 0x9da009c0030036))) (q (q (w 0x4c00d80238006 0x6e054812c8027 0x9e50a80d31525 0x4bc1bd80d311dd) (w 0xa62a7885313ce 0x4b2015c0030255 0x1420b85d30dba 0x1114234860500ba)) (q (w 0x10ec21589db00a2 0x38c32f40058a9e 0x105c00d402d8006 0x10ac347877900a2) (w 0x9fc2a789db0c0a 0x4c00181e90596 0x188426284ba8037 0xd544b685f70b7a))))) (q (q (q (q (w 0x441c885cf0782 0x117430f8731130a 0x199419986670026 0x5c2da80150036) (w 0x62c00d84030006 0xb8a00dc02d0b6a 0x228c2de402f8006 0xd5409c89c706f2)) (q (w 0x441e080338666 0x199400186670b6a 0x6c0178003002e 0x6e01680150026) (w 0x153c03880270051 0x16b42dc80dc804f 0x228c07d85d90186 0x441b583c109de))) (q (q (w 0xa600180710dda 0xb600d80150026 0x9410b88a30d81 0x1c2c008889b0056) (w 0x3ec00c80d70006 0x441b5805f0782 0xb400182b700e2 0x5400b801308ba)) (q (w 0x270a009c0030036 0xd7c0e8830307de 0x25b42e784db0bee 0x153c0a189db11fe) (w 0x20ac08582ac802b 0x14d4114825d05d6 0x692009c0030026 0xc13d40178006)))) (q (q (q (w 0x6e001823e8033 0xa72012c00304b9 0xc156402d8006 0xee001877a806f) (w 0xb9201ec003044d 0xc2eb403f8006 0x10e00182b48083 0x233a022c0031135)) (q (w 0xc16f40478006 0x13e0018230809b 0xb7202ac003079d 0xc1c540578006) (w 0x18600184b480b7 0xd2a031c00309d5 0xc25b40678006 0x1ae001827e80d3))) (q (q (w 0x61a036c0030451 0xc008406f8006 0x1ce00181c48023 0x1f203ac00303d1) (w 0xc05640778006 0xe00181b080f3 0x270a03dc16b0035 0x2ac18282f10abe)) (q (w 0x228c1b888c7012e 0x177203ec54f0b9e 0x221a03fc5cf0abe 0x5a040c013005a) (w 0x1fc44c401780de 0x23dc2318503063a 0xc0c17f830705de 0xdc29b86eb08ae))))))) (q (q (q (q (q (q (w 0x4437680790e7a 0x5ac03586e90d8e 0x4c03a82cb00c6 0x3944e48642806f) (w 0x65c18380310482 0x1ac01f82cb006e 0x44012806300ea 0x88400c40378026)) (q (w 0x1dc11c828f034e 0x1bca031c073004a 0x5c133806300fa 0xdc32f804d00e6) (w 0x1bb401286c70dd2 0xde37380130022 0x19a01cc039032d 0x39c031404d8002))) (q (q (w 0x19c026866b00f2 0x44002406f806e 0x1be01b806f0b6a 0x1d603981a713a1) (w 0x5c55c8077809e 0x1e603980250002 0x9400b8aa100c5 0xdc03c871b00e6)) (q (w 0x50c4c5800480c7 0x16031806f006e 0x2c7401282f5009d 0x1c2438880250a6a) (w 0x1a4009818d00a6 0x18e0028037031a 0x199401285350fa9 0x2d44ed40698cc6)))) (q (q (q (w 0x13c01f853b037a 0x634290852307ca 0x1be00981650ac2 0x13c0d382f50521) (w 0xdc0c6806f004a 0x9429a884080df 0x18c037800480f3 0x18e2688196800b)) (q (w 0x741f584d10071 0x18a00ec013003e 0x14bc006801b0006 0x4c01680810a4e) (w 0x19c000866b028e 0x10a000c037000a 0x2ec1f9847b02e2 0x10ac1eb87730576))) (q (q (w 0x50c05f400d88ae 0x1d5459b859c803f 0x155415d800d0092 0x11a400389f5003e) (w 0x13bc02f80c71182 0x10ac38487170dc6 0x72003c0130286 0xdc07680070806)) (q (w 0x46a000c0050002 0x153c02886050782 0x17400880078856 0x400285b5006e) (w 0x262c02e8006801b 0x140068143006e 0xec03c40018002 0x19c04886630cca))))) (q (q (q (q (w 0x402980370856 0x1c403040078026 0x1c0a1853500da 0x1a2003c001000a) (w 0xdc215803b0c16 0x4c003800100a6 0x192431f8014801b 0x8941158ac90c96)) (q (w 0xc425982ed0522 0xb2c0cb8303006a 0x15c0278019007e 0x50c012853500da) (w 0x14c0028037001a 0x600980070002 0x4c38383b70e11 0x3c01186fc800b))) (q (q (w 0x1e00086ff006e 0x1cc00b8a8b00ed 0x1b52006c001004a 0x5dc46c851b07ae) (w 0x3da007c5a10082 0x3c06b83d9018a 0x17c36584570272 0x13bc2ec85dd0316)) (q (w 0x1be437a854f06e2 0xdc00080111146 0x35c3f9400f8026 0x660158064802b) (w 0x3c36080150b42 0x34277805f0bba 0x1bd41b880111146 0x153c37c86cb0316)))) (q (q (q (w 0x4c01b8001000e 0x1e00986e88003 0x1c24002806d1051 0x198a002c0130002) (w 0x360098001005e 0x13c415810b00e9 0x154007c025002e 0x16401340178026)) (q (w 0xf0401980090152 0x1b3c21d8011002e 0x1c00680010e06 0x197a002c013000a) (w 0x16a003c001005e 0x3637980010b1a 0xa4007c073001d 0x134003c007001a))) (q (q (w 0x1d643d28044801b 0x17c22b841d06d6 0x1c0028011001a 0x1b041f888c0802f) (w 0x35c023802b039e 0xdac03880fb14ae 0x13bc02f841d01be 0x5c00380050022)) (q (w 0xc010400d801a 0x199400480c10596 0x40a5882b0066 0x942da854f06e2) (w 0x1433381f10022 0x340358009800e 0xd140044017801e 0x3c0068001002e)))))) (q (q (q (w 0x12c15b800a8013 0x2e00280070a9e 0x1b0400a80190b39 0x1ea00ac05f0bb2) (w 0x54442889f0596 0x13bc451800b056e 0xdc42b080250022 0x2400380050a9e)) (q (w 0x65a002c00f001a 0x48c001801b0412 0xbc00040038026 0x722003c0050cd6) (w 0xbd4259864f07a2 0x52c00182cb007a 0x4003800f004a 0x8113000a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h32 h36 h44 h52 h58 h59 h63 h64 h74 h78 h79 h91 h96 h100 h106 h107 h110 h120 h122 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2675972 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1104 85),Z2268,Z3670⟩,⟨(R Z191 u100 100),(R (R Z1340 u74 74) u122 122),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3998 u107 107)⟩,⟨(R Z613 u74 74),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u120 Z2904 120),Z4141⟩,⟨Z920,(R u37 Z1913 37),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z920⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1143 21),(R (R Z2355 u14 14) u42 42),Z3816⟩,⟨(R u79 Z335 79),(R u91 Z1428 91),Z2682,Z4021⟩,⟨(R (R u78 (R Z722 u74 74) 78) u110 110),(R u36 Z1728 36),(R u121 Z2937 121),(R (R u78 (R Z722 u74 74) 78) u110 110)⟩,⟨Z955,(R u37 Z1972 37),Z3325,Z955⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1199 32),Z2450,Z3905⟩,⟨Z406,(R u85 Z1482 85),Z2770,Z4045⟩,⟨Z795,(R (R Z1813 u100 100) u107 107),Z3096,Z795⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2029 36),Z3443,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z150 36),(R u121 Z1271 121),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3931⟩,⟨(R u91 Z541 91),(R u78 Z1536 78),(R u120 Z2839 120),Z4098⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),Z3158,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1060 85),(R u106 Z2145 106),Z3545,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u85 Z1108 85),(R u37 Z2281 37),Z3694⟩,⟨Z286,(R u91 Z1375 91),Z2636,Z4002⟩,⟨(R Z617 u74 74),Z1659,(R u120 Z2909 120),Z4146⟩,⟨Z924,(R u101 Z1934 101),(R u120 Z3301 120),Z924⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1166 85),Z2387,Z3823⟩,⟨(R Z349 u69 69),Z1436,(R u120 Z2691 120),Z4027⟩,⟨(R u79 Z761 79),(R u106 Z1758 106),(R u121 Z2941 121),(R u79 Z761 79)⟩,⟨Z969,(R u101 Z1986 101),Z3388,Z969⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1218 120),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u1 Z421 1),Z1496,(R u120 Z2790 120),(R Z4084 u107 107)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u36 Z1825 36),(R Z3101 u122 122),(R u79 (R u78 Z805 78) 79)⟩,⟨Z1022,(R u120 Z2047 120),Z3496,Z1022⟩⟩,⟨⟨(R u36 Z157 36),Z1293,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3935⟩,⟨(R u91 (R u79 Z550 79) 91),(R u78 Z1546 78),(R u120 Z2887 120),(R Z4125 u107 107)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1073 85),(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3560,(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1112 85),(R u101 Z2317 101),Z3747⟩,⟨(R u78 Z290 78),(R u91 Z1389 91),Z2644,Z4006⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 (R u1 Z1678 1) 37),(R u57 Z2924 57),Z4152⟩,⟨Z929,Z1958,(R (R Z3313 u96 96) u127 127),Z929⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1170 85),(R u63 Z2399 63),Z3866⟩,⟨Z383,(R u21 Z1449 21),(R u37 (R u21 Z2716 21) 37),Z4032⟩,⟨(R u79 Z770 79),(R u36 Z1771 36),(R (R u121 Z2945 121) u122 122),(R u79 Z770 79)⟩,⟨(R u91 Z980 91),(R u101 Z1997 101),Z3418,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u120 Z1227 120),(R Z2485 u110 110),Z3916⟩,⟨(R (R Z481 u14 14) u42 42),Z1507,(R u120 Z2794 120),Z4088⟩,⟨(R u79 Z812 79),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z3111 57),(R u79 Z812 79)⟩,⟨Z1037,(R u120 Z2057 120),Z3505,Z1037⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2589 u122 122),Z3982⟩,⟨Z567,(R u63 (R u32 Z1562 32) 63),(R u120 Z2894 120),(R Z4130 u107 107)⟩,⟨Z896,(R u101 Z1901 101),(R (R Z3205 u110 110) u122 122),Z896⟩,⟨(R u21 Z1078 21),Z2188,Z3635,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1131 21),Z2343,Z3755⟩,⟨(R (R Z326 u5 5) u15 15),(R u91 Z1393 91),Z2675,Z4013⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1704 65) 101),(R u57 Z2928 57),Z4159⟩,⟨Z934,(R u37 Z1962 37),Z3320,Z934⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1187 32),(R (R Z2429 u107 107) u127 127),Z3899⟩,⟨Z401,(R Z1470 u157 157),(R u101 (R u85 Z2742 85) 101),Z4041⟩,⟨(R u79 Z774 79),Z1782,Z3052,(R u79 Z774 79)⟩,⟨Z989,Z2011,Z3425,Z989⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),Z2511,Z3923⟩,⟨Z521,Z1518,(R u63 Z2823 63),Z4092⟩,⟨Z830,(R u37 Z1875 37),(R u121 Z3137 121),Z830⟩,⟨Z1041,(R u57 Z2080 57),Z3521,Z1041⟩⟩,⟨⟨Z178,(R Z1336 u122 122),Z2594,Z3990⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1609 32),(R u120 Z2900 120),Z4135⟩,⟨Z901,(R u37 Z1907 37),(R (R Z3210 u110 110) u122 122),Z901⟩,⟨(R u21 Z1083 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3663,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1105 85),(R (R Z2274 u100 100) u107 107),Z3689⟩,⟨Z247,(R u91 Z1369 91),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3999⟩,⟨(R Z614 u74 74),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u120 Z2906 120),Z4142⟩,⟨Z921,(R u37 Z1914 37),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z921⟩⟩,⟨⟨Z35,(R u21 Z1144 21),Z2382,Z3817⟩,⟨(R u79 Z343 79),(R u91 Z1429 91),(R u120 Z2684 120),(R Z4024 u107 107)⟩,⟨(R (R u78 (R Z723 u74 74) 78) u110 110),(R Z1737 u42 42),(R u121 Z2938 121),(R (R u78 (R Z723 u74 74) 78) u110 110)⟩,⟨(R Z957 u27 27),(R u37 Z1974 37),Z3326,(R Z957 u27 27)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1205 u56 56),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3908 u107 107)⟩,⟨(R u1 Z408 1),(R u85 Z1488 85),Z2771,Z4047⟩,⟨(R u32 Z796 32),(R Z1814 u100 100),Z3097,(R u32 Z796 32)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z2035 u56 56),Z3445,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u36 Z151 36),(R u121 (R u91 Z1274 91) 121),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3932⟩,⟨(R u79 Z543 79),(R u78 Z1543 78),(R u120 Z2842 120),Z4099⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),Z3167,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1064 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3546,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1109 85),(R u37 Z2284 37),Z3742⟩,⟨(R u78 Z287 78),(R u91 Z1377 91),Z2639,Z4003⟩,⟨Z618,(R u37 (R u1 Z1666 1) 37),(R u120 Z2910 120),Z4148⟩,⟨Z925,(R u101 Z1937 101),Z3302,Z925⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1167 85),(R u63 Z2388 63),Z3824⟩,⟨Z353,Z1440,(R Z2697 u100 100),Z4028⟩,⟨(R u79 Z763 79),(R Z1761 u100 100),(R u121 Z2942 121),(R u79 Z763 79)⟩,⟨(R u91 Z970 91),(R u101 Z1988 101),Z3412,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z116 65),Z1220,(R Z2482 u110 110),Z3912⟩,⟨(R Z455 u74 74),Z1500,(R u120 Z2791 120),Z4085⟩,⟨(R u79 (R u78 Z807 78) 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z3102 u122 122),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1025,(R u120 Z2051 120),Z3500,Z1025⟩⟩,⟨⟨Z158,Z1296,Z2583,Z3937⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1548 u96 96),(R u120 Z2888 120),(R Z4126 u107 107)⟩,⟨Z883,(R u101 Z1895 101),(R (R (R Z3184 u58 58) u64 64) u190 190),Z883⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3602,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1128,(R u101 Z2322 101),Z3749⟩,⟨(R u78 Z291 78),(R u91 Z1390 91),Z2645,Z4007⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 (R u65 Z1692 65) 101),(R u57 Z2925 57),Z4156⟩,⟨Z930,(R u37 Z1959 37),Z3317,Z930⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1171 85),(R Z2404 u15 15),Z3868⟩,⟨Z391,(R u21 Z1452 21),(R u37 (R u21 Z2719 21) 37),Z4036⟩,⟨(R u79 Z771 79),(R u36 Z1773 36),(R u121 Z3027 121),(R u79 Z771 79)⟩,⟨Z981,(R u101 Z1998 101),Z3420,Z981⟩⟩,⟨⟨(R u65 Z127 65),(R Z1229 u96 96),(R Z2487 u110 110),Z3920⟩,⟨(R (R Z484 u14 14) u42 42),(R u32 Z1511 32),Z2797,Z4089⟩,⟨(R u78 Z814 78),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z3112 57),(R u78 Z814 78)⟩,⟨Z1038,(R Z2059 u100 100),Z3506,Z1038⟩⟩,⟨⟨Z172,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2591 u122 122),Z3983⟩,⟨Z570,(R u91 (R u79 Z1591 79) 91),(R u120 Z2895 120),(R Z4131 u107 107)⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R Z3206 u122 122),Z897⟩,⟨(R u21 Z1079 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3639,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),(R (R Z2351 u14 14) u42 42),Z3756⟩,⟨(R u79 Z331 79),(R u91 Z1422 91),Z2677,Z4014⟩,⟨(R u78 Z705 78),Z1712,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4165⟩,⟨Z936,(R u37 Z1969 37),Z3321,Z936⟩⟩,⟨⟨(R Z87 u74 74),(R u32 Z1190 32),Z2435,Z3900⟩,⟨Z403,(R u85 Z1475 85),(R u101 (R u85 Z2745 85) 101),Z4042⟩,⟨(R u79 Z775 79),Z1785,Z3084,(R u79 Z775 79)⟩,⟨Z992,(R u36 Z2016 36),Z3427,Z992⟩⟩,⟨⟨Z139,(R Z1256 u27 27),(R u121 Z2516 121),Z3926⟩,⟨(R (R Z533 u15 15) u27 27),(R Z1525 u14 14),(R u63 Z2824 63),Z4093⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1878 37),(R u121 Z3138 121),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1044 21),(R u121 (R u106 Z2096 106) 121),Z3522,(R u21 Z1044 21)⟩⟩,⟨⟨Z179,(R (R Z1337 u74 74) u122 122),Z2613,Z3991⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1614 32),(R u120 Z2901 120),Z4136⟩,⟨Z903,(R u37 Z1908 37),(R u63 Z3225 63),Z903⟩,⟨(R u21 Z1085 21),(R u106 Z2261 106),Z3665,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1106 85),Z2276,Z3690⟩,⟨(R u78 Z284 78),(R u91 Z1372 91),Z2625,Z4000⟩,⟨(R Z615 u74 74),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u120 Z2907 120),Z4143⟩,⟨Z922,(R Z1931 u166 166),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z922⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1156 85),Z2383,Z3820⟩,⟨(R u79 Z344 79),(R u91 Z1430 91),(R u120 Z2686 120),Z4025⟩,⟨(R u79 Z753 79),(R u106 Z1755 106),(R u121 Z2939 121),(R u79 Z753 79)⟩,⟨(R Z962 u27 27),(R Z1983 u167 167),Z3327,(R Z962 u27 27)⟩⟩,⟨⟨(R u1 Z102 1),Z1214,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u1 Z414 1),(R u85 Z1490 85),(R Z2776 u56 56),Z4048⟩,⟨(R u32 Z797 32),(R u36 Z1819 36),(R Z3099 u122 122),(R u32 Z797 32)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u120 Z2045 120),Z3449,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3933⟩,⟨(R u91 (R u79 Z544 79) 91),Z1544,Z2851,Z4100⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1066 85),(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3557,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u85 Z1110 85),(R u37 Z2291 37),Z3743⟩,⟨(R u78 Z288 78),(R u91 Z1378 91),Z2641,Z4004⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R u1 Z1672 1) 37),(R u120 Z2911 120),Z4149⟩,⟨Z926,(R u101 Z1938 101),(R u120 Z3304 120),Z926⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1168 85),(R u63 Z2390 63),Z3825⟩,⟨(R Z374 u136 136),(R Z1446 u96 96),Z2700,Z4029⟩,⟨(R u79 Z764 79),Z1765,(R u121 Z2943 121),(R u79 Z764 79)⟩,⟨(R u91 Z971 91),(R u101 Z1995 101),Z3415,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1221 120),(R Z2483 u110 110),Z3913⟩,⟨Z462,(R u32 Z1501 32),(R u120 Z2792 120),Z4086⟩,⟨(R u79 Z808 79),(R (R (R u36 Z1840 36) u44 44) u164 164),Z3105,(R u79 Z808 79)⟩,⟨Z1029,Z2052,Z3501,Z1029⟩⟩,⟨⟨(R u36 Z159 36),Z1305,Z2586,Z3938⟩,⟨Z565,Z1553,(R u120 Z2889 120),(R Z4127 u107 107)⟩,⟨Z894,(R u101 Z1896 101),Z3188,Z894⟩,⟨Z1076,Z2183,Z3613,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1129,(R Z2325 u110 110),Z3752⟩,⟨(R u78 Z293 78),(R u91 Z1391 91),Z2646,Z4008⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1698 65) 101),(R u57 Z2926 57),Z4157⟩,⟨Z931,(R u37 Z1960 37),Z3318,Z931⟩⟩,⟨⟨(R u65 Z67 65),Z1180,(R u79 Z2412 79),Z3895⟩,⟨Z392,(R u21 Z1458 21),(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨(R u79 Z772 79),(R u36 Z1774 36),(R u121 (R u91 Z3029 91) 121),(R u79 Z772 79)⟩,⟨(R u91 Z982 91),(R u101 Z1999 101),Z3422,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z128 65),Z1235,Z2488,Z3921⟩,⟨Z512,(R u32 Z1513 32),Z2804,Z4090⟩,⟨(R u78 Z816 78),(R u37 Z1873 37),(R u63 (R u57 Z3117 57) 63),(R u78 Z816 78)⟩,⟨Z1039,Z2064,Z3517,Z1039⟩⟩,⟨⟨Z173,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2592 u122 122),Z3984⟩,⟨Z576,(R u91 (R u79 Z1596 79) 91),(R u120 Z2896 120),Z4133⟩,⟨Z898,Z1905,(R (R Z3207 u110 110) u122 122),Z898⟩,⟨(R u21 Z1080 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3641,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1140 21),(R (R Z2352 u14 14) u42 42),Z3774⟩,⟨Z332,(R u91 Z1423 91),(R u120 Z2678 120),Z4017⟩,⟨(R (R u78 (R Z719 u74 74) 78) u110 110),(R u36 Z1724 36),(R u121 Z2935 121),(R (R u78 (R Z719 u74 74) 78) u110 110)⟩,⟨Z943,(R u37 Z1970 37),Z3322,Z943⟩⟩,⟨⟨Z88,(R u32 Z1193 32),Z2437,Z3901⟩,⟨Z404,(R u85 Z1478 85),(R u101 (R u85 Z2746 85) 101),Z4043⟩,⟨Z777,Z1810,Z3088,Z777⟩,⟨Z995,(R u36 Z2022 36),Z3428,Z995⟩⟩,⟨⟨Z141,(R u121 (R u91 Z1265 91) 121),Z2541,Z3927⟩,⟨(R (R Z538 u15 15) u27 27),(R u78 Z1532 78),(R Z2829 u56 56),Z4094⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),(R u121 Z3150 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1046 21),(R u121 (R u106 Z2100 106) 121),Z3524,(R u21 Z1046 21)⟩⟩,⟨⟨Z181,(R (R Z1338 u74 74) u122 122),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3992⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1620 32),(R u120 Z2902 120),Z4138⟩,⟨Z904,(R u37 Z1910 37),(R u63 Z3226 63),Z904⟩,⟨(R Z1102 u150 150),(R u106 Z2262 106),Z3666,(R Z1102 u150 150)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1107 85),(R u37 Z2278 37),Z3691⟩,⟨Z285,(R u91 Z1373 91),Z2630,Z4001⟩,⟨Z616,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2908 120),Z4145⟩,⟨Z923,(R u101 Z1932 101),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z923⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1157 85),(R u63 Z2385 63),Z3821⟩,⟨(R u79 Z346 79),Z1434,Z2688,Z4026⟩,⟨(R u79 Z757 79),(R u106 Z1756 106),(R u121 Z2940 121),(R u79 Z757 79)⟩,⟨(R u91 Z967 91),(R u101 Z1985 101),Z3328,(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z103 1),(R u120 Z1215 120),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u1 Z420 1),(R u85 Z1493 85),(R Z2777 u56 56),(R Z4083 u107 107)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u36 Z1822 36),(R Z3100 u122 122),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1016,Z2046,Z3491,Z1016⟩⟩,⟨⟨(R u36 Z156 36),Z1288,(R (R Z2566 u58 58) u178 178),Z3934⟩,⟨(R u91 Z546 91),(R u78 Z1545 78),(R Z2858 u127 127),(R Z4124 u107 107)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1068 85),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3559,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1111 85),(R Z2299 u173 173),Z3746⟩,⟨Z289,(R u91 Z1388 91),Z2642,Z4005⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),Z4151⟩,⟨Z927,(R Z1957 u110 110),(R u120 Z3307 120),Z927⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1169 85),(R u63 Z2394 63),Z3854⟩,⟨(R Z379 u136 136),Z1447,(R u37 (R u21 Z2710 21) 37),Z4031⟩,⟨(R u79 Z765 79),(R u36 Z1770 36),(R u121 Z2944 121),(R u79 Z765 79)⟩,⟨(R u91 Z979 91),(R u101 Z1996 101),Z3417,(R u91 Z979 91)⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1224 120),(R Z2484 u110 110),Z3915⟩,⟨Z473,(R u32 Z1504 32),(R u120 Z2793 120),Z4087⟩,⟨(R u79 Z810 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u63 (R u57 Z3106 57) 63),(R u79 Z810 79)⟩,⟨Z1033,(R u120 Z2053 120),Z3503,Z1033⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2588 u122 122),Z3981⟩,⟨Z566,(R u63 (R u32 Z1557 32) 63),(R u120 Z2890 120),(R Z4128 u107 107)⟩,⟨Z895,(R u101 Z1898 101),Z3199,Z895⟩,⟨(R u21 Z1077 21),Z2185,Z3632,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),Z2332,Z3753⟩,⟨(R Z296 u69 69),(R u91 Z1392 91),(R u120 Z2674 120),Z4012⟩,⟨(R u78 Z650 78),(R u101 (R u65 Z1703 65) 101),(R u57 Z2927 57),Z4158⟩,⟨Z932,(R u37 Z1961 37),Z3319,Z932⟩⟩,⟨⟨(R u65 Z68 65),Z1182,(R u79 Z2417 79),Z3898⟩,⟨Z400,(R u21 Z1462 21),(R u101 (R u85 Z2736 85) 101),(R Z4040 u107 107)⟩,⟨(R u79 Z773 79),(R u36 Z1775 36),(R u121 (R u91 Z3040 91) 121),(R u79 Z773 79)⟩,⟨Z985,Z2009,Z3424,Z985⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),(R u57 Z2490 57),Z3922⟩,⟨Z516,(R u32 Z1515 32),Z2806,Z4091⟩,⟨(R u78 Z818 78),(R u37 Z1874 37),(R u63 (R u57 Z3118 57) 63),(R u78 Z818 78)⟩,⟨Z1040,(R u57 Z2076 57),Z3519,Z1040⟩⟩,⟨⟨Z175,Z1325,(R Z2593 u122 122),Z3989⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1608 32),(R u120 Z2897 120),Z4134⟩,⟨Z899,(R u37 Z1906 37),(R (R Z3209 u110 110) u122 122),Z899⟩,⟨(R u21 Z1081 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3661,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1142 21),(R (R Z2354 u14 14) u42 42),Z3810⟩,⟨(R u79 Z334 79),(R u91 Z1424 91),(R u120 Z2680 120),Z4020⟩,⟨(R (R u78 (R Z720 u74 74) 78) u110 110),(R u36 Z1725 36),(R u121 Z2936 121),(R (R u78 (R Z720 u74 74) 78) u110 110)⟩,⟨Z946,(R u37 Z1971 37),Z3323,Z946⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1196 32),Z2439,Z3904⟩,⟨Z405,(R u85 Z1481 85),Z2753,Z4044⟩,⟨(R u32 Z794 32),(R (R Z1812 u100 100) u107 107),Z3095,(R u32 Z794 32)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2026,Z3430,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z149,(R u121 Z1268 121),Z2560,(R Z3930 u107 107)⟩,⟨(R u79 Z539 79),Z1533,(R u120 Z2838 120),Z4097⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R Z3155 u127 127),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2109 121),Z3525,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z184,(R (R Z1339 u74 74) u122 122),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3997 u107 107)⟩,⟨(R Z612 u74 74),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R u120 Z2903 120),Z4139⟩,⟨Z906,(R u37 Z1911 37),(R u63 Z3231 63),Z906⟩,⟨(R u85 Z1103 85),(R u106 Z2265 106),Z3668,(R u85 Z1103 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

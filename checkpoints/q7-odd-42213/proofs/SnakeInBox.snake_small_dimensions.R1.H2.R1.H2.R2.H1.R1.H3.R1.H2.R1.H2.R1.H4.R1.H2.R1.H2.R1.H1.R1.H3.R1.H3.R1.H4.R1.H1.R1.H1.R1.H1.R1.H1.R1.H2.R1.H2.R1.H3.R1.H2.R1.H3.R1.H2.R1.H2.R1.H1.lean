import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (lf 57349) (lf 10994736881380318609442) (lf 13893165199) (lf 68726792364093)) (node (lf 95117487743109) (lf 3557187603) (lf 6376087579) (lf 3227955)) (node (lf 13745371906056) (lf 12819325107) (lf 9445746397715736690848) (lf 14362001432)) (node (lf 55528088969221) (lf 5839052807) (lf 8389500973) (lf 138550679928886))) (node (node (lf 1409359877) (lf 4094009357) (lf 123709085573265) (lf 17248936159)) (node (lf 13892968591) (lf 32988906012692) (lf 15101305037) (lf 3178845)) (node (lf 120957017735308) (lf 16980091067) (lf 128108474179749) (lf 1335363)) (node (lf 6641602578041397330052) (lf 5369282628) (lf 16040911023) (lf 123159664394326))) (node (node (lf 2617434119) (lf 7449468967) (lf 14832787653) (lf 3227907)) (node (lf 3025491222364862709779) (lf 34088551759894) (lf 15101321435) (lf 3342701)) (node (lf 14966513807) (lf 1564847) (lf 131407277777063) (lf 98967321215016)) (node (lf 100616656707719) (lf 1925327) (lf 811059) (lf 136354743648356))) (node (node (lf 22541666164741) (lf 3288703017) (lf 122610110881991) (lf 3178789)) (node (lf 10256632912558071889926) (lf 136901614297257) (lf 53332690051105) (lf 9664225296)) (node (lf 15100813457) (lf 1728707) (lf 136355080093864) (lf 123157382692916)) (node (lf 26391030841352) (lf 15906611405) (lf 140754200363192) (lf 26391030841352)))) (node (node (node (lf 9518817198302440767492) (lf 1433763) (lf 1712209) (lf 68726725247036)) (node (lf 112711552868493) (lf 12282405043) (lf 9224371956933029675162) (lf 3277119)) (node (lf 1269907) (lf 9224227824150620029082) (lf 106993846205060452603936802) (lf 876568)) (node (lf 88255274378863047984037892) (lf 127008023109831) (lf 139104127590605) (lf 15033983072))) (node (node (lf 4630683653) (lf 15906250925) (lf 123159329751184) (lf 140754267521214)) (node (lf 97316511015053) (lf 101716973740197) (lf 16980386013) (lf 3211615)) (node (lf 10805797015) (lf 16980091053) (lf 1044961022799544484) (lf 15033172003)) (node (lf 30239724216359) (lf 647245) (lf 7449976881) (lf 15772336214))) (node (node (lf 11208302727) (lf 16040468655) (lf 14497235140) (lf 3318163)) (node (lf 29138736029715) (lf 105015777091751) (lf 15101321423) (lf 3309935)) (node (lf 999903581619568790) (lf 4094042145) (lf 131407143297191) (lf 117659019165736)) (node (lf 127005875364007) (lf 5436448837) (lf 2056403) (lf 136354877866086))) (node (node (lf 1677860873) (lf 3288670225) (lf 999917878962176198) (lf 3211559)) (node (lf 118209782145171) (lf 136351858475176) (lf 53332622835744) (lf 125353990062096)) (node (lf 319523) (lf 5167947781) (lf 909419) (lf 15772057652)) (node (lf 101716705222821) (lf 5436465223) (lf 8389615707) (lf 101716705222821)))) (node (node (node (lf 1597573) (lf 1925307) (lf 6510223437) (lf 1153060609606910172)) (node (lf 9731956871) (lf 12282388627) (lf 1567305453124927564) (lf 3227973)) (node (lf 14698111123) (lf 68723570860085) (lf 55531981545509) (lf 11274616867)) (node (lf 125905692598437) (lf 1035945575865442498) (lf 1135037413930598572) (lf 15436636262))) (node (node (lf 11074117765) (lf 15906349229) (lf 5839151123) (lf 17249050873)) (node (lf 7674566190327676371080) (lf 101167217918116) (lf 16980353229) (lf 3318163)) (node (lf 12819112087) (lf 4228309039) (lf 56631493189671) (lf 15435874339)) (node (lf 56627600613383) (lf 876635) (lf 7382859824) (lf 126458870415456))) (node (node (lf 11208417415) (lf 16040583343) (lf 52232641470535) (lf 3293449)) (node (lf 1237015) (lf 105015642841239) (lf 14967070935) (lf 3219847)) (node (lf 1318945) (lf 4026925088) (lf 1071984270166769830) (lf 11275165736)) (node (lf 8486322024707362447522) (lf 7315628109) (lf 1728691) (lf 16912449643))) (node (node (lf 92918464454791) (lf 97318524493969) (lf 999917328870719638) (lf 3326247)) (node (lf 118209782145159) (lf 4094124083) (lf 141302345490649) (lf 138548129792016)) (node (lf 1368227) (lf 13758931077) (lf 1958123) (lf 13087719478)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 16980599003) (lf 8560118009301034123428)))) (node (node (node (lf 1335443) (lf 4094042157) (lf 794705) (lf 1153060608667254972)) (node (lf 13892722831) (lf 33538661834789) (lf 15101305051) (lf 3195211)) (node (lf 14832328845) (lf 68723570810925) (lf 55531914428452) (lf 12214255651)) (node (lf 99517413499013) (lf 5436399685) (lf 7449927759) (lf 16643981379))) (node (node (lf 1105927) (lf 3288719399) (lf 14698602707) (lf 141304157634784)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 1576312652513886286) (lf 3342691)) (node (lf 12819062935) (lf 1564859) (lf 56631426072614) (lf 1925283)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 1007715) (lf 138553498501216))) (node (node (lf 1122313) (lf 3288719401) (lf 51682885648454) (lf 3211543)) (node (lf 47830433718279) (lf 855785096552431766) (lf 1827031) (lf 10939924496)) (node (lf 6509830161) (lf 680003) (lf 136904835915945) (lf 100067638165556)) (node (lf 26940786663461) (lf 14027432077) (lf 141303956185273) (lf 26940786663461))) (node (node (lf 92368641532038) (lf 97318323159184) (lf 16711950553) (lf 3260715)) (node (lf 18143619768329) (lf 12819341499) (lf 9445746397716005191888) (lf 12080021528)) (node (lf 29140078370853) (lf 1630279) (lf 8389501029) (lf 126456051843126)) (node (lf 8560118009301034107016) (lf 16040730831) (lf 16846119099) (lf 8560118009301034107016))))) (node (node (node (node (lf 155655) (lf 1433773) (lf 16040845519) (lf 68727664902236)) (node (lf 112709673787525) (lf 3959873587) (lf 14967087323) (lf 3277107)) (node (lf 17593863946248) (lf 16845889723) (lf 9445746396616225063072) (lf 15033171992)) (node (lf 55528894341157) (lf 6912794631) (lf 68726792429645) (lf 14362001475))) (node (node (lf 2483101701) (lf 7315365933) (lf 123709085556881) (lf 17248936127)) (node (lf 1187857) (lf 29140413874196) (lf 16980386013) (lf 3244381)) (node (lf 120958896832666) (lf 12685058221) (lf 130307497435301) (lf 1597603)) (node (lf 8412490009117514285188) (lf 4698177544) (lf 16040714415) (lf 125358687682646))) (node (node (lf 4764917767) (lf 7449600047) (lf 14832836805) (lf 3252619)) (node (lf 10403111059) (lf 279253416822489110) (lf 123710025162959) (lf 3211631)) (node (lf 14966841495) (lf 4228358193) (lf 128108608413863) (lf 100066832859176)) (node (lf 127005875314855) (lf 1794243) (lf 679987) (lf 138553766936676))) (node (node (lf 1677795333) (lf 3288703017) (lf 119311441649815) (lf 3227941)) (node (lf 10256777044238822162438) (lf 136901614280873) (lf 53332689952801) (lf 13087408144)) (node (lf 15100813457) (lf 1859779) (lf 136355080077480) (lf 125356405981236)) (node (lf 26391030824968) (lf 15906480269) (lf 140754200232120) (lf 26391030824968)))) (node (node (node (lf 1106053) (lf 1532079) (lf 6510223439) (lf 141304224768221)) (node (lf 11610988677) (lf 12550840499) (lf 1810525) (lf 3326271)) (node (lf 1532059) (lf 1548349) (lf 15504023779) (lf 1925144)) (node (lf 88255274414894044026257412) (lf 118211393151111) (lf 139104127590573) (lf 15301640259))) (node (node (lf 4630814725) (lf 12684992677) (lf 123159329734800) (lf 140754267390142)) (node (lf 114908697043081) (lf 103916265447589) (lf 16980353229) (lf 3244383)) (node (lf 12819112091) (lf 1135011022429913260) (lf 1062975421309026468) (lf 15033720928)) (node (lf 56628003282983) (lf 745549) (lf 7449747505) (lf 136353804124246))) (node (node (lf 13355786375) (lf 12819226791) (lf 14765670596) (lf 3326211)) (node (lf 29138736029701) (lf 105015777091735) (lf 15101321423) (lf 3342703)) (node (lf 999903581619568782) (lf 4161241136) (lf 1071984270166999238) (lf 123156577386536)) (node (lf 127005338427527) (lf 6241787981) (lf 2056371) (lf 138553901154406))) (node (node (lf 2751602697) (lf 401449) (lf 999917878962176150) (lf 3227943)) (node (lf 12282159239) (lf 136351858458792) (lf 53332488618016) (lf 126453501706256)) (node (lf 417827) (lf 6778560517) (lf 876643) (lf 136351522422836)) (node (lf 128105521225897) (lf 6376005711) (lf 8389615675) (lf 128105521225897)))) (node (node (node (lf 1204359) (lf 1053944579064430754) (lf 663629) (lf 1153060609606910140)) (node (lf 96216999387271) (lf 12550824083) (lf 1567320846287716428) (lf 3293509)) (node (lf 12684894363) (lf 4094074925) (lf 59930162274341) (lf 11275624488)) (node (lf 99517145063557) (lf 963883583311200390) (lf 1067481769849749676) (lf 876611))) (node (node (lf 13221601413) (lf 15906218125) (lf 1761491) (lf 17249050849)) (node (lf 7674638247921714299016) (lf 103366241173668) (lf 1826911) (lf 3342687)) (node (lf 14966595735) (lf 1432179320012849198) (lf 61029808136231) (lf 15436374118)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 60480387940400) (lf 15033262176))) (node (node (lf 13355901063) (lf 16040452239) (lf 52232641470487) (lf 3178773)) (node (lf 30238247673875) (lf 855785096552530086) (lf 1827035) (lf 3277179)) (node (lf 2214797329) (lf 1597507) (lf 1071983720075411622) (lf 15771959336)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 137454121795762) (lf 16913358972))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 15101272279) (lf 3162411)) (node (lf 963870385950048390) (lf 4094124059) (lf 123710025179297) (lf 286744)) (node (lf 1466531) (lf 125907840311429) (lf 1925347) (lf 117659958689846)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 16980598971) (lf 8560081976655523119240)))) (node (node (node (lf 1597587) (lf 7315267629) (lf 6510223377) (lf 17249034479)) (node (lf 113811198713999) (lf 29140480991253) (lf 16980353243) (lf 3244363)) (node (lf 14832607387) (lf 11658900734477227950124) (lf 59380406452260) (lf 12215148598)) (node (lf 125906229502117) (lf 4765294601) (lf 7449927727) (lf 16644595832))) (node (node (lf 1543577607) (lf 4228259887) (lf 14430134419) (lf 3162371)) (node (lf 1204243) (lf 34088551858214) (lf 1576312102422495310) (lf 3195245)) (node (lf 14966546583) (lf 12819292335) (lf 60480052314150) (lf 16644333688)) (node (lf 88859811120685952352403462) (lf 1925325) (lf 1007699) (lf 126459138850916))) (node (node (lf 22541666164743) (lf 3288719401) (lf 51682885648406) (lf 3277079)) (node (lf 47832447000599) (lf 855784546461073558) (lf 1827023) (lf 92368640737296)) (node (lf 1297089471455625232) (lf 811075) (lf 136904835899561) (lf 12080144436)) (node (lf 26940786663433) (lf 14832738501) (lf 141303956054201) (lf 26940786663433))) (node (node (lf 92368641532036) (lf 1466419) (lf 136354476007638) (lf 3309867)) (node (lf 18143619751945) (lf 12685107379) (lf 8302034753247350751392) (lf 12214255640)) (node (lf 55528357437477) (lf 5839118407) (lf 7315693645) (lf 12214689846)) (node (lf 385069) (lf 14027448463) (lf 2072701) (lf 385069))))) (node (node (node (node (lf 548871) (lf 1417379) (lf 16040714383) (lf 68727664902204)) (node (lf 11611021453) (lf 3691405331) (lf 16846135515) (lf 3277117)) (node (lf 17593863929864) (lf 12550824091) (lf 1859683) (lf 15301640216)) (node (lf 55528894275589) (lf 56630687948871) (lf 68726792429613) (lf 14362894422))) (node (node (lf 4630585349) (lf 11879686309) (lf 123159329751244) (lf 16040845503)) (node (lf 26940249612297) (lf 32988905898004) (lf 1843421) (lf 3277149)) (node (lf 120958896783500) (lf 139100905971885) (lf 1062977070778040516) (lf 14362001443)) (node (lf 8412526040113556504708) (lf 5369282568) (lf 1076488969238724782) (lf 126458199326806))) (node (node (lf 4765048839) (lf 11879702695) (lf 120960776290500) (lf 3260675)) (node (lf 12013756563) (lf 105015777091763) (lf 15101321431) (lf 3244399)) (node (lf 855771900466610318) (lf 4228358177) (lf 131407143526599) (lf 11274838056)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 67076786634802) (lf 15435915366))) (node (node (lf 2751537157) (lf 3288702993) (lf 118211661586583) (lf 3309861)) (node (lf 12282159251) (lf 101717040857256) (lf 53332622934096) (lf 117657408552976)) (node (lf 1335331) (lf 1613893) (lf 1925227) (lf 126455917625396)) (node (lf 101716168335525) (lf 8707854109071898083468) (lf 136904768684216) (lf 101716168335525)))) (node (node (node (lf 1204357) (lf 1925295) (lf 663631) (lf 141304224653533)) (node (lf 13758472325) (lf 12148170899) (lf 68725987057755) (lf 3350935)) (node (lf 1794203) (lf 4094124085) (lf 8634112179769926238370) (lf 16643981336)) (node (lf 99517413531813) (lf 127007486173319) (lf 130307497500845) (lf 15302418532))) (node (node (lf 11074084997) (lf 11611185293) (lf 1728595) (lf 140753462083774)) (node (lf 114910844559501) (lf 846777897163571364) (lf 1810637) (lf 3277151)) (node (lf 14966595739) (lf 1564735) (lf 1062977070777794724) (lf 15301640227)) (node (lf 30239321546759) (lf 876621) (lf 7315529777) (lf 138552827412566))) (node (node (lf 11208351879) (lf 11745419407) (lf 14765719748) (lf 3350935)) (node (lf 1243006692703223812) (lf 101717107859607) (lf 1843423) (lf 3252619)) (node (lf 999903581619536014) (lf 4161241120) (lf 1071984270166999206) (lf 125355600674856)) (node (lf 127005875298439) (lf 6241755205) (lf 1859795) (lf 16643981419))) (node (node (lf 2751668233) (lf 3288670225) (lf 972895731106496662) (lf 3260711)) (node (lf 14429642887) (lf 1531963) (lf 123710025212121) (lf 9664552976)) (node (lf 811043) (lf 11953940561512599404548) (lf 1007723) (lf 138550545711156)) (node (lf 128105521160329) (lf 7449747535) (lf 13946297033705294348346) (lf 128105521160329)))) (node (node (node (lf 1335431) (lf 1417261) (lf 6510223437) (lf 1153060609606779068)) (node (lf 113809185431687) (lf 6863008549520194945170) (lf 15101305051) (lf 3342661)) (node (lf 14832378011) (lf 8389107765) (lf 59380406698052) (lf 12080021539)) (node (lf 125906229469349) (lf 1035941177349128326) (lf 1135037413930401964) (lf 1925187))) (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 1794259) (lf 17249018081)) (node (lf 7674638256168252850316) (lf 103366442524836) (lf 53332690034775) (lf 3228003)) (node (lf 14966595727) (lf 12819325111) (lf 60480052543558) (lf 1925155)) (node (lf 56628540137479) (lf 1695949) (lf 7382630448) (lf 15772418144))) (node (node (lf 13356032135) (lf 8781505959783715618958) (lf 47834326425623) (lf 3293461)) (node (lf 47830433718291) (lf 855785096552530070) (lf 14967038159) (lf 9663873040)) (node (lf 53328528744465) (lf 565315) (lf 136904835916005) (lf 136350717116456)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 2039929) (lf 138555109113976))) (node (node (lf 79174032212100) (lf 97318457409704) (lf 16711885015) (lf 3195179)) (node (lf 18143619768341) (lf 4228341811) (lf 141302345474265) (lf 1335320)) (node (lf 1859747) (lf 15369543813) (lf 2056427) (lf 123157516910646)) (node (lf 8560118005452542083208) (lf 14027448519) (lf 2056411) (lf 8560118005452542083208)))) (node (node (node (lf 873787397950718084) (lf 4094009381) (lf 663569) (lf 17249034463)) (node (lf 11745222791) (lf 33538661720085) (lf 1810651) (lf 3293515)) (node (lf 14832607393) (lf 12685107381) (lf 130307766132933) (lf 548899)) (node (lf 125905692565637) (lf 5436399625) (lf 13503516619794991923246) (lf 16912449603))) (node (node (lf 2617319431) (lf 7449485359) (lf 14698569875) (lf 3187075)) (node (lf 1543675923) (lf 34088551858198) (lf 123710025195735) (lf 3260781)) (node (lf 12819062927) (lf 12819292335) (lf 128108608643271) (lf 16912449571)) (node (lf 100617059377319) (lf 1695939) (lf 1007667) (lf 15301697636))) (node (node (lf 1677795335) (lf 3288719377) (lf 47834259308566) (lf 3326235)) (node (lf 47832446984211) (lf 101717107974313) (lf 1843297) (lf 98965710602256)) (node (lf 1319057) (lf 1614019) (lf 136355080093924) (lf 13087703092)) (node (lf 26391030841380) (lf 15906480325) (lf 136904835801273) (lf 26391030841380))) (node (node (lf 1155085) (lf 3691421747) (lf 1794139) (lf 3326251)) (node (lf 144128933447761928) (lf 12685107355) (lf 9445746397716005191840) (lf 548888)) (node (lf 29139809902597) (lf 6912860231) (lf 7315693613) (lf 15772074038)) (node (lf 483373) (lf 14966972615) (lf 68727732019293) (lf 483373))))) (node (node (node (node (lf 548883) (lf 1925293) (lf 8781650092566125265038) (lf 68727664771132)) (node (lf 13758505101) (lf 92484965266054652776169490) (lf 16846119067) (lf 3211583)) (node (lf 155037179789339) (lf 16845856923) (lf 6913040483) (lf 15435874328)) (node (lf 88253503491431971867082756) (lf 56630687883271) (lf 110016824868412175078228012) (lf 15033172035))) (node (node (lf 2483200005) (lf 12685025453) (lf 114912791199888) (lf 140754267521246)) (node (lf 2951695242168969035784) (lf 103916265447603) (lf 15101305037) (lf 3293533)) (node (lf 120958896832652) (lf 16980091061) (lf 1062977070778040484) (lf 14362632278)) (node (lf 1368103) (lf 5369266184) (lf 7449976913) (lf 14362173526))) (node (node (lf 10134560903) (lf 12819243183) (lf 14765719762) (lf 3293443)) (node (lf 945853788618670227) (lf 101717107957927) (lf 15101321431) (lf 3285391)) (node (lf 999887088542466190) (lf 4228259873) (lf 127008828350631) (lf 13087604776)) (node (lf 100617059360903) (lf 1679437) (lf 2056419) (lf 15772467302))) (node (node (lf 22541666230281) (lf 401453) (lf 122609976533143) (lf 3326245)) (node (lf 14429642899) (lf 136351858475188) (lf 53332622934048) (lf 123154966773776)) (node (lf 303139) (lf 6778626117) (lf 893035) (lf 12080472116)) (node (lf 128105521160359) (lf 1695823) (lf 2056315) (lf 128105521160359)))) (node (node (node (lf 1335429) (lf 1532067) (lf 6510223439) (lf 141304224653501)) (node (lf 13758734477) (lf 12550856883) (lf 68725987057741) (lf 3178821)) (node (lf 14698111123) (lf 8389107771) (lf 1876069) (lf 16912449560)) (node (lf 95119098552453) (lf 127008023044231) (lf 139104127393965) (lf 15435874371))) (node (node (lf 13221568645) (lf 15906218149) (lf 6107619411) (lf 137454927200446)) (node (lf 6493974569610265067656) (lf 103366442524850) (lf 2072797) (lf 3293535)) (node (lf 10805764239) (lf 4228341815) (lf 1892455) (lf 15302156388)) (node (lf 56628540153895) (lf 745551) (lf 7382859856) (lf 125359358771296))) (node (node (lf 13355835527) (lf 16040452263) (lf 1761367) (lf 3211529)) (node (lf 1243022085866012676) (lf 105015642841255) (lf 14967070935) (lf 3187075)) (node (lf 999903581216882830) (lf 4161142816) (lf 1044962122311188646) (lf 126455112319016)) (node (lf 6715398561535624495238) (lf 7315497029) (lf 1859763) (lf 16644923512))) (node (node (lf 79790579942186610048679940) (lf 401425) (lf 999917878962077846) (lf 3309863)) (node (lf 14429905047) (lf 4228358203) (lf 123710025179345) (lf 136349106503696)) (node (lf 1351843) (lf 15369609413) (lf 1941739) (lf 12214362166)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 2072827) (lf 6789194545579406164104)))) (node (node (node (lf 1597575) (lf 3288703013) (lf 53331750395921) (lf 1139548160517701820)) (node (lf 11745239183) (lf 1482805) (lf 139103322218715) (lf 3162443)) (node (lf 12684845197) (lf 8389107757) (lf 59380406698020) (lf 12080930868)) (node (lf 125905424130181) (lf 1035945575395639430) (lf 1957999) (lf 1597547))) (node (node (lf 882795696314450053) (lf 1433647) (lf 1728659) (lf 141304224751841)) (node (lf 7674638256168252850312) (lf 1499191) (lf 53332690001999) (lf 3309923)) (node (lf 10403111055) (lf 12819325111) (lf 60480052543526) (lf 1335403)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 7248412720) (lf 136354475212896))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 52232641372183) (lf 3326229)) (node (lf 30238247673863) (lf 828762948696850582) (lf 14967038159) (lf 9663963152)) (node (lf 6509830169) (lf 581699) (lf 128108608659625) (lf 138549740404776)) (node (lf 1384489) (lf 15906513101) (lf 141303956185305) (lf 1384489))) (node (node (lf 92368171745412) (lf 97318457376912) (lf 136904298930391) (lf 3244331)) (node (lf 13745439023113) (lf 8254906427) (lf 141302345441489) (lf 11274616856)) (node (lf 1351717) (lf 1026932878448541828) (lf 1941613) (lf 125356540198966)) (node (lf 8560118009301034123400) (lf 14966989007) (lf 2056379) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 7315234853) (lf 6510223377) (lf 17249034431)) (node (lf 13892706439) (lf 32988906012708) (lf 16980353243) (lf 3342667)) (node (lf 103364831690892) (lf 139100906021045) (lf 130307766132901) (lf 1597475)) (node (lf 125906229436549) (lf 5436383241) (lf 16040911055) (lf 16913031292))) (node (node (lf 4764803079) (lf 4228243495) (lf 14564352197) (lf 3195139)) (node (lf 5570207763) (lf 30239925518358) (lf 15101321435) (lf 3309933)) (node (lf 12819030159) (lf 1564855) (lf 131407277777095) (lf 16912769148)) (node (lf 127005338443943) (lf 1794255) (lf 811091) (lf 15772450916))) (node (node (lf 2751537159) (lf 401455) (lf 51682885550102) (lf 3293473)) (node (lf 47832446984199) (lf 136901614297269) (lf 53332690051153) (lf 100065222246416)) (node (lf 1843361) (lf 1630403) (lf 128108541542568) (lf 117659824472116)) (node (lf 22542538801160) (lf 13758931085) (lf 140754200363224) (lf 22542538801160))) (node (node (lf 9731940485) (lf 3959857203) (lf 6376104027) (lf 3195187)) (node (lf 17593863946260) (lf 16845873339) (lf 9445746397716005126304) (lf 1597464)) (node (lf 55528894308389) (lf 6912925767) (lf 8389501005) (lf 136351656640566)) (node (lf 876603) (lf 16040714439) (lf 68727732019261) (lf 876603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11622f6c56d0bd9 0x12dc22c47d786fe 0x37c00447d9870a 0x12bc30b47db81ba) (w 0xad23efc30b0fbb 0xb523f0c1990646 0x64c15a47e38512 0x1f9e26a84688fcb)) (q (w 0x15323f4c37f08bd 0x6342c947eb8b9e 0x17441ee82b3032a 0x1fbe2e486268fdb) (w 0xaf23f8c0690205 0x13041e247f38b7a 0x170c22d47f58996 0x1fe62e484468fef))) (q (q (w 0x9f415e47fb8c22 0x1ffe2f786108ffb 0x1ffa336c6c70cd9 0x1dac3b688018c62) (w 0x201628385349007 0x1af2403c6d10d31 0x17bc30a46bd8d8e 0x17bc19286149013)) (q (w 0x18c42ef480b8c66 0x203e19f82d8901b 0x1bec408c33f05a9 0x2056263846a9027) (w 0x84a40bc5ef0c25 0x5bc0c681950f7e 0x206e0e280569033 0x38240ec6331011)))) (q (q (q (w 0x9f415140e18cb2 0x122c2bb86168cb3 0x19ec358869c903f 0xaba410c2010766) (w 0x193433e4823851a 0x10cc223467d8402 0x209e2e08518904b 0x111a414c3270c29)) (q (w 0x12b41e2482b895e 0xa24157482d893a 0x1cec3cd801c905f 0x12bc2f788288f37) (w 0x20ce19382ae9063 0x84a41ac1bd05b1 0x15e43824337866e 0x20e62e8844a906f))) (q (q (w 0x18c42f0483b8566 0x20fe17185e0907b 0xb5a420c5770c31 0x19ec10048438ba2) (w 0x192610a86490cf7 0x7da422c4a31039 0x12a44144847838a 0x120c1ed83c49053)) (q (w 0x10f408784889093 0x10f64168446821f 0x10f2416c17f0549 0x182221ec3930866) (w 0x9f4150484b8af2 0x213e135834e909b 0x111a428c43308d5 0x1c12424c4491092))))) (q (q (q (q (w 0x214e2bb85790a4e 0x111a42ac17f053d 0xd42305c5d30c16 0x2166137885782b2) (w 0x181a2fcc5f90ba5 0xcb415d485b8b7a 0x13a242fc62f10bb 0xc5430348618832)) (q (w 0x16dc0bb885290c7 0x219620c826b03ba 0x122c25788630e1d 0x1be42e485e7088e) (w 0xe4c1fe862e90c7 0xb2416385d30866 0x219e02a835f05ca 0x10f602a835f0879))) (q (q (w 0xe82434c2e50bc9 0x75c433486b86ca 0x150c2f285470a92 0x9f442f486790c6) (w 0x219c37b81c30df6 0x1be4431843d07fa 0x218e3858549034e 0x69c31888650e1d)) (q (w 0x179417186f70bbe 0x218e2a3854310c6 0xaea432c15909d1 0xb8c37c886784fa) (w 0xb2412586fb039e 0x69c0b8862d065a 0x21be2f7862690db 0x21c60a6815109d1)))) (q (q (q (w 0x1b52436c5db10d9 0x1b34320487380d6 0x21de004867710eb 0x1494294822f0b29) (w 0x21ee192821290f3 0x16da43ec17f03b9 0x122c225487f8aee 0x21ee18f887a9103)) (q (w 0x139243ac8750d35 0x172c3174883891e 0x1bec409833f110b 0x34437e86f30fb6) (w 0x204e30f82d48fb7 0x21c2443c2910ba6 0x7444386fb10ba 0x190c32087db003e))) (q (q (w 0x114c44183b30d36 0x10b437e870901a2 0xb0a42ec42f0b86 0x1bec0d3862f065a) (w 0x187c084814e90e3 0x170c216888710e2 0x220e18a860490e3 0xabc01a86f910a6)) (q (w 0x53c08a81130896 0x44e2e5861f029a 0xcb416782c30df5 0x74089862f0ba6) (w 0x10b40d3817110e2 0xafa089c5c30b76 0xdd443c42c3834e 0x187e2bc85b6859f)))))) (q (q (q (q (q (w 0xb3c429c0e50039 0x1bdc135861f0e0a 0x44c16186fb0386 0x5c41af85c310ba) (w 0x15242a18055034e 0x1c3c380870b0a8e 0x9f414f41138832 0xde4435887890bb)) (q (w 0x106438585470a86 0x221e366869a90e3 0x12d43ed88750765 0x1bf4384845908ba) (w 0x10641d0836706d6 0x21d62dc85168fb7 0x16da444c2890561 0x1f6c382488b84d6))) (q (q (w 0x1784318811310e2 0xf9c20083fd10da 0x11d43808393076a 0x1541bc835f10c6) (w 0x1222089c5490a86 0x149a3edc10d093e 0xca410948638b12 0x5fc28c486d8642)) (q (w 0x192e326864a90e3 0x84a326c28d018d 0xac415783350456 0x174a446c2890fc6) (w 0xa3c109488f851e 0x224e2bc87769123 0xb0244ac41909d5 0x11842ef489781b6)))) (q (q (q (w 0x11d42ef48998c5a 0x227618a834c9137 0x73c17181570ebe 0x18b4196824b0592) (w 0x226c2f0839307fa 0x227e02a817106be 0x55c44e88970eb1 0x92c16481cf05c6)) (q (w 0xe4c1fe862d065a 0x1540d3817106be 0x15242f0889f089e 0x55c44e48978a86) (w 0x225e44b8112913f 0xd42450c5f70425 0x9ac0f048a3862a 0xe92453c06d114b))) (q (q (w 0x22ae03688a98832 0x22aa456c06d0749 0x36c22f48af86f2 0x22ce13e82be9163) (w 0x1b8245ac5810c09 0x9ac45148b782ba 0x22ee06881029173 0x190632186410011)) (q (w 0x522321c8a70e99 0x19c08148bd8216 0x17e621c85f8917f 0x3fa460c06d0745) (w 0xf3c30148c381a2 0x72444882d4918b 0xa2415648c782e2 0x1f94146801c9193))))) (q (q (q (q (w 0x6fc10948cb855e 0x21de43b8200919b 0x13aa467c2df1111 0x10641d048d18836) (w 0x19de33b820091a7 0xeca46ac5b90a29 0xc74109469b8d36 0xb8c46588d78646)) (q (w 0x2366259862e9197 0x122246dc6310f85 0x17d426988dd821a 0x21f6135887c91bf) (w 0x1da470c15d0171 0x8ac1574077805a 0x316062829491c7 0x2322472c07f024d))) (q (q (w 0x1a436d48e785be 0xb7c3f148e980da 0x23b62c5852691d7 0x18ee31e863b0011) (w 0x117231ec8d7055d 0x34422f48ef81b6 0x22862ba88a091e3 0x232e0b888cb039d)) (q (w 0x18a2479c0d70205 0xcb416048f58bde 0x23e61af839291ef 0x21ba47dc0cb0209) (w 0x11d41af839307fa 0x150c2ef854900aa 0x23fe245844691fb 0x2182480c8a70e91)))) (q (q (q (w 0x36c15f490382ae 0x23f631888fc920b 0x11d41c983c11195 0x70c0df82e30bca) (w 0x232e1af80550a86 0x84c17f82f90c5d 0xa2446782af0456 0x152402a8171039e)) (q (w 0x170c15f49078ea6 0xde4485c45d1213 0x7243a4874301b6 0x11d41c983fd120e) (w 0x44c2a181a70bca 0x241e465835f00aa 0x1d24485c0db1215 0x1214317490d86f2))) (q (q (w 0x111c22483db078a 0xd7c1c484331092 0x92c48687530a92 0x176c16f81cf0e86) (w 0x69c3ab8897120e 0x232c0b880550226 0xdd4294484991fa 0x241e2e1845c9197)) (q (w 0x2124486c8af0225 0x243e03681029093 0x77a488c33f0c5d 0x15447c491382fe) (w 0x245e0848122922b 0x57436f826f1145 0xd3248cc781029a 0x9bc1a8491b865a))))))) (q (q (q (q (q (q (w 0x52c0ae86df123b 0x246c48c80f30186 0x30e3c0831502ae 0xa8248cc0850169) (w 0xff4061485b90b6 0x30e02a84010712 0x10f248fc27b0541 0x30c21ec91508ea)) (q (w 0x30e47e81130efa 0x149c00683770891 0x17942e981e5052a 0xd7c1c984750866) (w 0x15d40e7805502e2 0x83410883bb0ade 0x150c02a8171087a 0x192445049218a8e))) (q (q (w 0x24041d981bf0d3a 0x242c3c187250f4e 0x179c303848f091a 0xcb4198832f0c5e) (w 0x69c0b8837910ce 0xf9c18a81130a92 0x212449083fd0712 0x34415f46498186)) (q (w 0x10cc48184b308d6 0x44c13e81a708ea 0x240448587ac9203 0x44c0d383790c92) (w 0xb52061c0c311fa 0x106c432464984f6 0x24061ba844c90cb 0x1d5a490c1a7114d)))) (q (q (q (w 0x23f406181c3121a 0x248e1358350921b 0x10f2492c06d0209 0x179416385d30aea) (w 0x150c1c484750866 0x204a163c0c30a8e 0xdd442945478b96 0x15e4321481386be)) (q (w 0x122c2e4844b1026 0xc542f386070c0a 0x53c08a814c8c87 0x151c2ed82c9088e) (w 0x187448a84010c86 0x1540d381710b92 0x243408980c30386 0x1b44894115858e))) (q (q (w 0x152408a8910829f 0x174a08ac0c307fa 0x31a2a3c4370522 0x229c3a0461d8212) (w 0x212408981a7022a 0x190e19c862e822b 0x30c3af890b0eb1 0xde40d381150386)) (q (w 0x30e1c488490226 0x45617088a70ead 0x1eb40d3890b0f01 0x30c44b85e1022a) (w 0x150c1bc81a70712 0x10f2061c8fd0226 0xd7c1c982c70ed2 0x30e02a80c31092))))) (q (q (q (q (w 0x21ba089c4371055 0x43409141158c62 0x204e2bc8602858f 0xc1e18383050ba5) (w 0x21262c083190c09 0x1aa2429c26906a1 0x201e25d83b3100e 0x190a17ec2fd0655)) (q (w 0xff41c946438bee 0x1e821c9c8990c5a 0x225e38187751216 0x69c2ef837908f2) (w 0x150c44d85430186 0x226416483929133 0x15242a1805506be 0x1782164c5430bc2))) (q (q (w 0x11e42ef439385be 0x229e03681e09133 0x113247ec3dd0a4d 0xfd427d490d86ca) (w 0x24562bb85b09227 0xb2431a89210e05 0x1ed421e49218186 0x10cc224443d8186)) (q (w 0xde40d38896924f 0x18d4490874b0386 0x10f244bc0c30592 0xb2431a88970712) (w 0x10f62e085168593 0x11d42f248978546 0x24a623c85e29243 0x1174495c5bf0a69)))) (q (q (q (w 0x24be20e83a4925b 0x2da498c0a10295 0x142c2a74933812e 0x49a49bc555126b) (w 0x16841094939810a 0x24f626184689277 0x14da49fc4cd0c55 0x15416b49418a0e)) (q (w 0x8b4093494380a6 0x251e2df8538928b 0x14ea4a4c50b0a99 0x16e429a494b835e) (w 0x1d743b487f4929b 0x253e2bc86048feb 0x146a4a8c3790aa5 0x150c16b4953873e))) (q (q (w 0x122c226495588da 0x25662aa85e492af 0x9524adc41d074d 0xde42a7495d812e) (w 0x724169495f834e 0x258e4a3845c92c3 0x2142184c10b0611 0x42c091485188e6)) (q (w 0x259e025854e92cb 0x18a24b4c4b30299 0xd941d3496b8b8e 0x25be2e782b092db) (w 0xe9a325c64b0011 0xdfc29d497180d6 0x25d604b814c92e7 0xac219bc33d066d)))))) (q (q (q (q (q (w 0x165c3144977833e 0x93c1694979865a 0x17bc19e862912f7 0x1f8c12582d692fb) (w 0x238c158497f8512 0x26062cb862e91c7 0x49a4c1c41d0b6d 0x141c29c49858062)) (q (w 0x9d24c4c37f130f 0x25fc446498b844a 0xa244be887a911b 0x25fe11680b292fb) (w 0x1b524c6c05105a5 0x5cc158498f883a 0x128c223499182de 0x265612488a09327))) (q (q (w 0x179c15e832d0c55 0x221c34849978b7a 0xce431548878766 0x68a4ccc8a10426) (w 0x266e0b78031045a 0xa520e8c17103a1 0x15c42d2429582e6 0xe461af83908b4b)) (q (w 0x14321cac35f0729 0xd741bb450d86c6 0x73e0b881ce86ef 0x74a0eac17103a9) (w 0xd7c1cb41d382e2 0x164e2b78592872f 0x16422cac56f0b29 0x5bc0d145918ade)))) (q (q (q (w 0x6860b781a08347 0x3120d2c16f0349 0x159c2c340c5860a 0x6de0b481b6860b) (w 0x6e20ddc1690375 0x5ac14341b982d2 0xdb61aa836c850f 0x16720c3c167030d)) (q (w 0x15ac28445878ad2 0x6260b381888a13 0x20ba0c5c1670315 0x15bc3f6459d85be) (w 0x191e32380088fdb 0x2231fc63f0011 0x19cc10040098c8a 0x19ce33a82008c8b))) (q (q (w 0xa1a100c6790401 0x1a0c14346758d02 0xa1e33f82868cf3 0xeca33fc6970765) (w 0x1a741d946818d32 0xece34f83b28d07 0x142234bc6b50a11 0x1adc28446998d72)) (q (w 0x17b636985ec8a13 0x19fa322c6cf0c89 0x1b4435d467f8d9e 0x18fe368863e8d3b) (w 0xa1a339c6d10ce5 0x1b4434042878da2 0x198e36686628d03 0x1a42335c6cd0cd5))))) (q (q (q (q (w 0x1b3433a46918d9a 0x1a5e36686968ceb 0x802004c6c70011 0x1ac432842018d8e) (w 0x195635886548ca3 0x1a4a32fc6b10cbd 0x1ac435346938d62 0x1a9e35886ae8d3f)) (q (w 0x1a0a323c6b10c8d 0x1a3434546838d62 0x199e34686668d17 0x19c232ec68d0cb9) (w 0x1a3432b46718d1a 0xef61de801c8caf 0x721b0c3610039 0x1c7c00e435d86ba))) (q (q (w 0x1abe3cb801c8d1b 0x721a9c3530039 0xd8c00e435f86be 0xede1db801c86c7) (w 0x721e1c3c30039 0x1e3400e46b18e8e 0x1ade3cf801c8d6b 0x7235cc7850039)) (q (w 0x1e4400e46bb8ee2 0x1b3637f801c8d8f 0x72367c7890039 0x1b8c00e46d18eba) (w 0x6e00d83c4803b 0xf12369c7230789 0x5c1e240118022 0xf1639c86d2802f)))) (q (q (q (w 0x312286c1750a19 0x59434640c582e6 0x1abe39b86ae8d1b 0xd8a1a9c72106a5) (w 0x5b434c436382ea 0x14260b685088d33 0x1ac234bc16d0d2d 0x1cbc35a46b18e26)) (q (w 0x1ade39f86b68d6b 0x1aea35cc7270d71 0x1ccc36346bb8e36 0x1b3637a86cc8d8f) (w 0x1b42367c72b0d9d 0x1b6400e46d18e2e 0x1b4e46382d8803b 0x146a36cc17f112d))) (q (q (w 0x209c14f46e382fe 0x9fc43b46ff82fe 0xa840be871f8502 0xb40d14723854a) (w 0x1e6a3a3c2b111c6 0x1f3c00880170036 0x1dc60e1854e8ebb 0x164c3c2c2310c29)) (q (w 0x11341ee85c90f13 0x128c3c6c7fb088e 0x9bc2bc89828f23 0x1e7e1bf87648f2f) (w 0x117c21883810c81 0x9bc1a747cf88b6 0x20be0c982b08ff7 0x7041b048978512)))))))) (q (q (q (q (q (q (q (w 0x1e2430848439086 0x231e22283dd0f13 0x267625187ff0bde 0x78a4cfc3650a29) (w 0x89c4ca49a180ce 0x268613689a0932b 0x112a4d1c4af0c29 0x55c45c49a586ca)) (q (w 0x253c2de8854934f 0x26ae13d82bc9353 0xd424d6c1571129 0x16e430149af8616) (w 0x10641d349b18a2e 0x26d611785929367 0x178a4dbc1571245 0x6c443b49b988ea))) (q (q (w 0x17bc31549bb8356 0x26fe2cb85b0937b 0xeca4e0c0d30c81 0x271620789c3882a) (w 0x25024e3c57b0b5d 0x207c2db49c9835e 0xa2c184481f89d6 0x40c15c81e09397)) (q (w 0x165c2598626939b 0x159c2b485b0939f 0x5a40b381dc93a3 0x134421c87da93a7) (w 0x39c06347db8be2 0x2756084828d0876 0x38e07180090cb5 0xc1232dc9ab0565)))) (q (q (q (w 0xaf235fc6830d7e 0x34e06989ab850a 0x1d724ebc3e10b25 0x165c2da49d9899e) (w 0x27762e182bc93b7 0x1a124efc5f30c29 0x53218dc31b0402 0x1a8424946858122)) (q (w 0x278e23f89e18cfe 0x1f724f2c4d908d1 0x27a62d889e78aee 0x18524f5c1af0a71) (w 0x126c3ae49ed87c2 0x276626b89d893df 0x27c60f185130b6d 0x27ce0368419074e))) (q (q (w 0x16ba4fac1ad057d 0x3b434249f78aee 0x27e604280ae8d0b 0x15a42d749fb8122) (w 0x145c39649fd8ace 0x16ba4ffc16702da 0x35c4e04a0187e6 0x13ac1b2888081af)) (q (w 0x27060368419074e 0x13a2501c5790a29 0xcc1bb4a0587e6 0x281e093844b07be) (w 0x1712504c56d0c05 0x17ac3034a0b8506 0x10cc0ab89c0941b 0x283e2e88a069383))))) (q (q (q (q (w 0x2846093899b0566 0x1e8c4f9c26b13e5 0x18ba4e0c9c11427 0x6ac29b4a15937e) (w 0x3b43cd41ab8b36 0xa241744a1781ce 0x26f250cc2b50566 0x194c0674a1b867e)) (q (w 0xcec4ae4a1d8c76 0xd5c1aa88c092bb 0x28862b58516943f 0xbd433ac6750ced) (w 0x15c4127887a9447 0x8e41604a2582e2 0x8ec15d4a278476 0x28262b38a089453))) (q (q (w 0x28ae0b4816703bd 0x2832516c2190c11 0x23543014a2f861e 0x28ce2c183c91463) (w 0x2862515c06d1455 0x10c29c4a3582ee 0x8f411c89408087 0x28e62838516946f)) (q (w 0x28ee1f783f30a69 0x1452021c0410085 0xf4428d4a3d8a0e 0x11fc4034a3f879a) (w 0x290e1e885149483 0x18ba522c5070085 0x10cc2254a4789b2 0xd32525c3651493)))) (q (q (q (w 0x2882526c32d0616 0x8643024a218ace 0x23543024a4f8b0a 0x294620583a491ab) (w 0xd72529c0bd1439 0x106c1d34a55806a 0x161443a8a4e94af 0x293e02d88f28b0b)) (q (w 0x77a52cc0d1121d 0x5c35a4a5b804e 0x28b252ec0110036 0x18e43154a2d8436) (w 0x60403081e294bf 0x298e0d381e094c3 0xb6a532c17703c5 0x5bc52a4a67839a))) (q (q (w 0x159c2b5851494ab 0x267e4cf844a94d3 0x96612c82610cf5 0x1ae2535c3271431) (w 0x1ea400d8011002e 0x29be344833294db 0xd3a538c06d074d 0xcbc1a64a738662)) (q (w 0x171c3174a75861e 0x29e6219847094ef 0xe8a4f7c4b113dd 0xf6c1bb4a7b86d6) (w 0x3453ec4470892 0x29fe1f584e6801b 0xf6c540c01106ed 0x152a541c4470892)))))) (q (q (q (q (q (w 0x13a2542c6270b8e 0x11fc25d4a878816 0x2a261bc83a28977 0x2a2e2198475088d) (w 0x3bc4084a8d8916 0x205e3188816951f 0x13a2548c5870b61 0xffc3174a938966)) (q (w 0x2a5e1fa8424952b 0x189a20bc41709d5 0x5bc1564a998aea 0x15c454c42ad82e6) (w 0x2a6e2e582b09533 0x2a76068837908e1 0x47a54fc38f08d9 0x180a4cdc2b31336))) (q (q (w 0xc5c1a84aa18bd2 0xd7c24e83c49547 0x152c12781ce954b 0x15cc2864aa78a9e) (w 0x2aa612885a48a1b 0xd824f6c9ed102d 0x21c0934aab8876 0x2abe2468806955b)) (q (w 0x1064558c26b0c3d 0x2ad604b80b49567 0x258255bc3410c51 0x24405749618676) (w 0x2aee0d785869573 0x13a252bc06914ad 0x61a55ec3a107de 0x102c55e4abf8cce)))) (q (q (q (w 0x2b0602e8102957b 0x1452561ca37069d 0x2b161b385838b06 0xe82563c3dd06ed) (w 0x2af2564c35706aa 0xfbc1d04abd9496 0x2b3651d84e89597 0xaea53fca7f09d5)) (q (w 0xafa567c3310366 0x19dc32380d7036a 0xfa429a4ad18cf6 0x2b365668ad387da) (w 0xd4255ecabd100d 0x133c234426584ca 0x2b5e10f818695ab 0x153256cc5bb0c0d))) (q (q (w 0x2b6e2a582c98592 0x2b7629f83ff0729 0x14c1fe846711f1 0x2b7e31a85e288cf) (w 0x2352570c5790b61 0x2b743134ae38af2 0x126024896695bb 0x212a4b3c31515c5)) (q (w 0x15240e94ae5862a 0x16da573c055049e 0xdf429a4ae9883e 0x14840d14aeb8b32) (w 0x238c0d14aed806a 0x162c30b4aef8562 0x2bce21a844a95e3 0x15324a3c9470fad))))) (q (q (q (q (w 0x1492061c54b0186 0x2ba57ac5550a16 0x25ea57bc097048a 0x3ac358497b84a2) (w 0x73449b4af981ca 0xa244c688ea95f7 0x18c44be8614931b 0x1440e94afd8bde)) (q (w 0x155428580c295ff 0x2c0e2aa85e09603 0x1f3c06a80d90c95 0x280a582c69b0766) (w 0xdfc1d24b078a0e 0x209623988249613 0x2b7a4adc06912b5 0x9140e94b0b88f2))) (q (q (w 0x2c3e034892e961b 0x4ce099813b0241 0x123409dc4b509cd 0x2c4e24788949623) (w 0x2c5618b8a2d06a1 0x2c5e0b4816b0575 0x2c661ac835711dd 0x26a258dc50b0ba5)) (q (w 0x11d42354b1d862a 0xabc1468a54963f 0x55c07f4b21856a 0x2c86590844a9647) (w 0x532592cb190f05 0x2c92593c62d04a6 0xd5c4694b2588e6 0x10245644b2986aa)))) (q (q (q (w 0x2cb60b084fa9657 0xad2597c0a10299 0x2ca43c34b31832a 0x244e26189129667) (w 0x2cd61ac835708b9 0x2cde1aa83570745 0x21c61ad835510e1 0x154a59cc22f0341)) (q (w 0xdd42254b3b8b3e 0x2cfe50f8744967b 0x18b2597c4cb165d 0x1f743ce4b41899a) (w 0x15dc2f3830b0bfe 0x2d1621085009687 0x2d1e23583fd08d9 0x2a2a5a4c4db0c55))) (q (q (w 0x18c44de4b4b895e 0x111c1ed8448969b 0x2d3e18a829e87b7 0x2c7a5a8c3890fcd) (w 0x165c29a4b5389aa 0x2d5e2aa85de96ab 0x177a5acc4a10899 0x18d444c4b5b8c6a)) (q (w 0x11a4029846a96bb 0x2d861ee859296bf 0x2d8e219847516bd 0x20325b2c5ff0a29) (w 0x3b42384b6788ea 0x2dae2c681a096d3 0x2b6a5b6c15f09f9 0xd5c22c4b6f8b8e))))))) (q (q (q (q (q (q (w 0x2aa43154b7186b2 0x36c15e4aa98c4e 0x2dd606d810296e7 0x11c25bbc5390f1d) (w 0x9ec2e94b798716 0x27e04f814c96f7 0x2df621984731029 0x13fa5bfc4a509fd)) (q (w 0x2c943b74b81899a 0x10dc223476f8dfa 0x2e0e1198594964b 0x13ea5c2c50b0a51) (w 0x12943b784cd1656 0xfe4316476f82be 0x17243084b8787ee 0x2e261e983d7088a))) (q (q (w 0x13ea45ac3171169 0xd5c29a4b8b82be 0x10742da4b8d86b6 0x8c42ca4b8f84de) (w 0x2e4e21c8b5e9723 0x2e225cac5590bc9 0x9ac2da4b8987aa 0x1dbe3b78b32972f)) (q (w 0x11a25ccc4370c99 0x10e42354b9b872a 0x2e7e0e181f4973b 0xb6a5d0c87f0c2d) (w 0x18c42f14ba3867e 0x2e9e2518444974b 0x128c5d4c6330ffd 0x2eb60e182d69757)))) (q (q (q (w 0x6ea5d7c59711e9 0x8b40d04bb18cd6 0x2ed626e847a9767 0xd5c0d381c316ed) (w 0x26025bbc76f06b6 0x57c0a64bb78966 0x153c1ff88f9009e 0x2e343c785570a9a)) (q (w 0xb6c2e585cf176e 0xcfc5bb84b30ede 0x2ed43c38a1f0e8a 0x34422c85d50ede) (w 0x1bf41ab835908ba 0x2d0c2e24b778f06 0x3e42d683510532 0x2b241d185190a2a))) (q (q (w 0xd6c1aa835906ae 0xd5c1ac845d0dfa 0xa663c18b770f16 0x12cc3b785e71221) (w 0xbc433a4b438b2e 0x1e4c38e8a23069a 0x19d63b782b7000e 0x6dc1308333069d)) (q (w 0x19e4143866d0d0e 0x1c002867503fa 0x16120876f056e 0x171400280f90745) (w 0xd5c29a85391686 0x1bf41ad835506b2 0xd641ab845d08b2 0x2cfa002c2990f06))))) (q (q (q (q (w 0xa2437e82d705ba 0x3443b782990eb6 0x1c0e18b3e800f 0x143c786fd0ede) (w 0x1e0c1ac835708ba 0x1e16e82ae800b 0x1600284731665 0xa1e16e81951111)) (q (w 0x2e8a14cca1f0df9 0x14d40d38597110a 0x1fdc15f43558a72 0x19e619c89ca8ceb) (w 0x11bc235838f1555 0xe3c048881a8e3b 0x129c04381208f27 0xf4423f83b29037))) (q (q (w 0x272e01a81a0910b 0x14d429c8241036d 0x288e2858770943f 0x104c30183cd0741) (w 0x3e42744aab8afe 0x6c3664b33874a 0x2cfe3858011002e 0x2d0e2e48633127d)) (q (w 0xaf25bbc33711e9 0x84a5c6c0db0fee 0x1854308823105f2 0x9c3258884976b) (w 0xa7c30382a10c0a 0x1c7e38f82a0976f 0x7ca21cc43915a9 0x2b56039818f04e6)))) (q (q (q (w 0x288a5dcc58d0a55 0x27d40c44a238aae 0x19dc323866301be 0x87c3044bbb8cf6) (w 0x94c20285a4977b 0xc645de829e84a7 0xafc022845c880b 0x9ac4e94bbd81be)) (q (w 0x2efe1bf853893a7 0x2f060b3816b169d 0x5a45df4bc38e2a 0x15e44ff4bbf82da) (w 0xa24419472d8e5a 0x20bc346483385ba 0x2f1e19d82d8978b 0x204407280eb1789))) (q (q (w 0x225a5e2c2dd0512 0x12cc22d489785ba 0x25225e5c62f1793 0x2efc39849498392) (w 0x2f364e98710977f 0x13144de4bc5978a 0xac25e7cb17065a 0x5a415f4bd18ba2)) (q (w 0x36c3924bd382d6 0x5ac0b48bcf057e 0x2f1438c86f30c66 0x5ac0b48904979f) (w 0x185a5ebc6f317ab 0xd4424585770616 0x107c0ac84eb0b6e 0x1c43c94bd984de)))))) (q (q (q (q (q (w 0x174c2a284708f27 0x64c21d868c8a8b 0x2b522a2c2b30a8a 0x1a34109853f0a92) (w 0x1744146828b08e2 0x16843c9887b0a8a 0x18bc2cb85370e62 0x1bcc06d872509b2)) (q (w 0xcb43888bd90dae 0x2f4c0688b1713a6 0x1cd40b281690bde 0x1ca45e2871902da) (w 0x2c1bb416d979e 0x1a361718bcc8a8b 0x1b5e2cb84b30c59 0x1cb60b6872d0e79))) (q (q (w 0x1a34396855b1241 0x11c2346c9d30e22 0x11dc56f472d8b92 0x1a345eb87248e63) (w 0x1c62346cbc50e32 0x1c923c9cbc517ae 0xe825e6c79316fa 0x26b420c848b1496)) (q (w 0x18ac2e4847106f2 0x1c9426c816d0c72 0xcb45e687290f26 0xafc06886f3162e) (w 0x1c64346816b02d2 0xffc47c4169978a 0x5a45e1416d8a9a 0x1e4e2cb85ae8d1b)))) (q (q (q (w 0x19d258bc16d0ee1 0xb842f2467581b6 0x210618588409787 0x2f161f182330b25) (w 0x268a5e6c37f1161 0xdfc4554bcf8616 0x2f5e2e4844a97a7 0xc2c4d1c5ef1345)) (q (w 0x1a3439e8167053e 0x2f6e0b581690e2a 0x124a5eec3f70a05 0x3ac0a64bdf8796) (w 0x2f8e1e585b697c3 0x84c184c28f0611 0x70c2ab854d0b42 0x1cd40b283370a16))) (q (q (w 0x1c644ff858b177e 0x15dc4e98bd50e22 0x17bc14f830b0fba 0x1cf40b3816b0de6) (w 0x5960b487150d1a 0x1cf2346c15706a1 0x5a438a8bc11056 0x1c9423a84330e6b)) (q (w 0x11cc4c9473d82ca 0x18e45ed49938866 0xb2c38c473d8e7a 0x11c43fe81f90c5e) (w 0x3dc28e85230b2e 0x95c1a1837900b2 0xe9c4ff85af0966 0x15dc274881f0742))))) (q (q (q (q (w 0x29243ee815706ca 0xc2c39e84af0bde 0x5943928433053e 0x5ac51587110546) (w 0x10640b4871502ce 0x59439284730e52 0x10cc39241678de6 0x59c39a416582ca)) (q (w 0xd6c284416582ca 0x5a61ad869682cf 0x2e0a0b5c35b0d31 0xb7c4c641f987c6) (w 0x147658c86fc8a13 0x2d4a34bc433163d 0x58c40d46998866 0x1c462b388848de7))) (q (q (w 0x267238ac5ef13d9 0x159c35f47198c66 0x1c9616f8afc8d7f 0x2a8a2c2c2170b09) (w 0x2c03d472984ce 0x80c13c407980f2 0xed4214407b84ee 0x10dc00642778856)) (q (w 0x9e63188714801b 0x21ca214c3cb1465 0x2f14093442b80da 0x10c43b47158c32) (w 0xa7c11d82ef017a 0x219c15f81dd0546 0x10e0b281af04fa 0x10c0ee8219053d)))) (q (q (q (w 0xa8a021c1af04fa 0x1dbc13e80430042 0x141c0d781df056e 0x10e4e4856902fe) (w 0x21ba39ac1850545 0xb842f0473d8c66 0x21ce0d789889037 0x21de21880d508b9)) (q (w 0xbc415d488586fe 0x14841bb42f185de 0xdfc29a4521806a 0x26924cec507131b) (w 0x11641d089a5885a 0x274e06d81009393 0x174a4f6c7bf14b9 0xf40db49ff8bde))) (q (q (w 0x28ce06a845a9457 0x297634086a90971 0x113257ec37f08b9 0x15ec28a4b1990d6) (w 0xafa58fc5bf06ce 0x161a5a9c0dd050a 0x85c0c54b838482 0x2f062d08550977f)) (q (w 0x28e25eac61b0ba5 0x16843174bdb8af2 0x15e443a894e97cb 0x24ee2b8893a90eb) (w 0x2f7427e4be78aa6 0x8e412085b497bb 0x1e144800697d3 0x24c25f5c15304c9))))))))) (q (q (q (q (q (q (q (q (w 0x108400849318682 0x18cc50d4bed8846 0x2fc62e6844a97df 0x2fce27483cb09cd) (w 0x26ea391c1650e45 0x59431d49bb82ca 0x260b280088c77 0x192a31fc1650c7d)) (q (w 0x594320464b82ca 0x191e0b286468c83 0x19f233dc1650cf5 0x59433b467d82ca) (w 0x19160b286448cef 0x802339c1650ce5 0x5943e7420182ca 0x38e0b280e28f9f))) (q (q (w 0x962410c1651041 0x59418d425982ca 0x28760b28a1c8637 0x35a529c16514a5) (w 0x59456840d782ca 0x2c160b28b0495a3 0x2eda38fc1650e3d 0x5945dd4bb782ca)) (q (w 0x2eee205882082cb 0x1c025fac55b1785 0x2fe63868bf788ea 0x2fee323866f0371) (w 0x6da5fec6470cf5 0x14e25ffc6470cde 0x15645e14c018706 0x70c2ab854c9807)))) (q (q (q (w 0x191c3324c058a16 0x19ac0db4c078312 0x4543c04c098cee 0x303620c85b49817) (w 0x6c00880170d9d 0x192c1d94c0f8f6a 0x12c424f8b3e9823 0x102c1bd83a09827)) (q (w 0x4940968126982b 0x305e0bf82a2825b 0x30660fb802d03e1 0x8ce1198231024d) (w 0x1242466c1711199 0x301a60dc67f0d42 0x301e14f82a1004e 0x11620cec19d0a59))) (q (q (w 0x18fc0704c1d86f6 0x29be1008a6e81c3 0x232260fc183053d 0xe3c2a74c2185ba) (w 0x12d434d4c23838a 0x6f44484c25896e 0x224617082d905aa 0x20ba613c3370c5d)) (q (w 0x69c4a8482f85ba 0x2dce13e8b729853 0x1b4615c17f03c5 0x30be02588f8985b) (w 0x274a618c6450d1d 0xe3c5b44c3380da 0x9f40d782ba96d3 0x30de0d781e0986b))))) (q (q (q (q (w 0x2e6a61cc1af114d 0x208261dcb630866 0x6bc4594c3d8b02 0x2632620c0db187f) (w 0x1b40f14c438b82 0xb4c57f82d4988b 0x311e49487b495ff 0x23ba624c37f0741)) (q (w 0x1492625c2bf0b86 0x15bc10385271396 0x2fc2e242078ae6 0x1fc1ba80369397) (w 0x313e1ba852a989b 0x2442628c0dd08b5 0x15c42ba8c538966 0x315e10387be98ab))) (q (q (w 0x8343df88190a4d 0x31662b9856f0422 0x277606d89dd11dd 0x15d462dc32d0c5d) (w 0xc4c60f4c5d8ae2 0x317e1988820983f 0xcb42b88575148d 0x15d4262862e948f)) (q (w 0x13343174c618ae2 0x15c42ba832d18c7 0x319e14482d298cb 0x31a610e82230a2d) (w 0x2252635c3150695 0xa044dd4c6d9102 0x55c1a74c6f84fe 0x251e1bf894698e3)))) (q (q (q (w 0x258a639c4d90f51 0x251a4b1c38701be 0x23644304c75835e 0x31de331867691b3) (w 0x9ec1694187830e 0x31ee196862898f3 0x311263ec4cd0c4d 0x19f43654c7f82ee)) (q (w 0x320e02a83949903 0x2082642c177053d 0xa741a84c878b36 0x15cc2b785269913) (w 0x32361358c449917 0xe4c3b48c8f82fe 0x315c17087530e16 0x28e262bc39305c2))) (q (q (w 0x324e2bc8c9182fe 0x31ee2b8857518f5 0x31ec5b9889b0f51 0xb8c3b4870b0efa) (w 0x9ac6384c5798ae 0x15c42ba8c7c992b 0x1c2c64a87b518fb 0x178463d8c570ea6)) (q (w 0xdfc599845e98af 0x18c462b4b338832 0x12cc48d862e98f7 0x1ea406d837f08be) (w 0x2b6c3e385751242 0x1ed40ab85730ae2 0x325e62b870b0c6a 0x210c62a837f11e1)))))) (q (q (q (q (q (w 0x248441785470f52 0x15c456d87c70e72 0x15cc2ba82890ba6 0x1ed40ab89230ea6) (w 0x1df43858c570c6a 0x17446364739992e 0x55c1dd8377055e 0x143c38586350f6a)) (q (w 0x21cc3a943bb98ae 0x24841dd87a90fca 0x15cc2b88adb0f8e 0x1df21ddc7390616) (w 0x1ce418583bb0b3a 0x1ce61bf88ac8777 0x1c2c4908bd30f51 0x1f1c1dd8c590ea6))) (q (q (w 0x1ed42b9857115b6 0x13a21ddcc570c6a 0x106464b877d18aa 0x315c31a87b502ae) (w 0xeec3b483150e16 0x19ba1ddcc7b0fa6 0x16da417ca1f0c8e 0x2c44198867d138a)) (q (w 0x9ac18b830f192a 0x1df43a989c11246 0x1e542b282df05c6 0x18d43da81570776) (w 0x315c2bc850f0e16 0x139a421cc7b0fa6 0x12cc22d842d11fe 0x36c5b9832d0c5e)))) (q (q (q (w 0x1df40ab85710aea 0x1ea4523834c91e3 0x269c3a982e111e2 0x1f4c4218769062a) (w 0x55c1dd85db18f6 0x1c2c62b86350f6a 0x30e61358c389087 0xb7c171877d0ea6)) (q (w 0x2b6c3e383bb0e16 0x1df262bc5730ae2 0x81c18a82e110ba 0x322c0bb8c570ed2) (w 0x31ec3e988430f7e 0x6bc4b942078776 0x1f5c2df898c8777 0x25ce25989029087))) (q (q (w 0x81c2ac85751552 0x311e3858c470782 0xdfc4d6848b1631 0x30ea58cc70b0832) (w 0x55c20c83c11526 0x1ed458c87a90e16 0x175c2ac87c70c6a 0xf061038753188e)) (q (w 0x6060c0836b0a31 0x139c24589af0c2d 0x18bc1968c708f8f 0x15c42ba84e90966) (w 0x55c1e0841904d6 0x15ec41043c18e16 0x18d463e49af8afa 0xf0458587b49633))))) (q (q (q (q (w 0x2c6658c87b48783 0xb8c3b488f118e5 0x176454c85dd05c2 0x1d4a478c2070782) (w 0xcb40ab88f1109e 0x15d410385d90c52 0x1c2c58c83c10ae2 0xf06135834a840f)) (q (w 0x1392427c0c915a1 0x2b5c28a48f1891a 0x9fc14f4a998a32 0x2c660148a5295af) (w 0x311e325869506d9 0x315e263847309f5 0x315a62cca450c8d 0x9840f14c57894a))) (q (q (w 0xcb444e4c6d82f6 0xa44072861c98e7 0xe1c4c34c7b886e 0xf3427549878362) (w 0x13aa63ec411074e 0x104620883671486 0x1902521c4a50895 0x2eaa645c677035a)) (q (w 0xcfc6314c978ade 0x326663f8a1898c7 0x1d4a632cc650f69 0x1da4103870b1932) (w 0x31941a5830b062a 0x9ac3da8c970fa6 0x12cc62e4c998ea6 0x17a423f860298bb)))) (q (q (q (w 0x15d40ab87c69937 0x1f1e64c870b0ade 0x15d464ec6390c51 0x81c64c84dd0ae2) (w 0x27123e3c7c7065a 0x327e27384e9091a 0x328606a80d90c95 0x326438587c718e1)) (q (w 0x32643858c7118ba 0x326623d84468f8f 0x328e2f583110c09 0x1d4e3a9826b0f8d) (w 0x1f1e3e98c970f69 0x2df23f1c2dd0fc5 0x15d46314c9781de 0x2e343be8c638ae2))) (q (q (w 0x319638587b518ca 0x1ed2652c05311f1 0xcb46304ca798c6 0x32a663287a90f6a) (w 0x21440688b7b0579 0x13142b985750866 0xd2a5bdc77d0ae7 0x1ed2655c31704ce)) (q (w 0x1df463287a90ae6 0x1c2a2b9cca9194e 0x16ba2b9c5731206 0x1902632c5b50436) (w 0x97c4104ca98702 0xfc01e8c4a995b 0x27844d64c4b81b6 0x12dc38587950aca))))))) (q (q (q (q (q (q (w 0x185a657c573096a 0x1054275848b064e 0x55c657856f0aea 0x32be3e987c70e16) (w 0x185c658c48b1359 0x15d4523834d0616 0x15be38581570ade 0x1f1c3e98caf0f52)) (q (w 0x1df462d8b72948f 0x15c42ba87a918aa 0x1da438585730966 0x1f4c3e38a470ade) (w 0x1e542b28a5c8adf 0x1f1e0bb88748acb 0xa1c158830b0f7e 0x1d4c16e8289000e))) (q (q (w 0x19cc33447bf8ade 0x27741a385b48fa7 0x291e1f583ef07e6 0xd141a38be30c11) (w 0x206432d4c558afe 0x181c2bc830b068a 0x8342f4847f1936 0x15bc2b987530422)) (q (w 0x180c1a48be2841b 0x15fc62a87f30c0a 0x15cc523820d0aca 0x15bc3df877d01b6) (w 0x34c50e420d8e16 0x40c0108c4b18ba 0x1efc3be80db01fe 0x83438585730f2a)))) (q (q (q (w 0x2dca106c7a90ed2 0x15cc653877d18ba 0x836106870b0f52 0x15fc30183cb0b5d) (w 0x15961f58aca8423 0x2dea32dc7d30371 0x834630832d18c6 0x18e4313420d8f6a)) (q (w 0x15cc25985710aea 0x15bc10684dd0bf6 0x8c3204207840e 0x2d4c0ee81e101be) (w 0x15be20c84e4841b 0x20822b8c48d1775 0x123c20b4573896a 0x15d61978820882f))) (q (q (w 0x16d2385c25d14e5 0x37c32047538486 0x1df619786768ed3 0x1e5631d86530199) (w 0x14da3d4c1b512c5 0xa7a3dac23f0486 0x9f41a5886703b2 0x1a0c0bd867a8f7f)) (q (w 0x16c06c81008fa7 0xfcc1f585b49033 0x291e0a987fa92c7 0x74a539c4cd17dd) (w 0x2b2e0a6804d049a 0x13340af8ba3067e 0x78c11c81ba96f7 0xa245d14bbb83be))))) (q (q (q (q (w 0x17ac3024be38f02 0x77c5df81e097df 0x2efe13785b683bf 0x1d643b68a730ec1) (w 0xc4c0c182a498ab 0x317653986fa98b7 0x772630c4bf167d 0xc3c5f7418b8316)) (q (w 0x274613589d098c7 0x153a5d8cbb10ced 0x8452d4ca7839a 0x8401381e294b7) (w 0x1dd43198828995f 0x15ac2e248298bde 0x29a43de4cb38ada 0x32de3348bba996b))) (q (q (w 0x32e61f483f10b5d 0x32ee0bc83130549 0x16ca65ec09100ad 0x16ce12d81e10482) (w 0x32fe3bb8a730f5d 0xdec1bf868302cd 0x98c12d867682cf 0x330e1e883049983)) (q (w 0x2eca56bc31115ad 0x33162958bb38062 0x331e0b9817105a5 0xe8a664c0dd08b9) (w 0x1cf2665c38100be 0x3744d54ccd8b42 0x333e2c581a09357 0xb3a109c2070425)))) (q (q (q (w 0x81c36942cf840e 0x2236103888c8da7 0x235a436c20710d9 0x81c43c48d7840e) (w 0xcde103833690f3 0x266243dc20710f5 0x81c4be4999840e 0x46103801092fb)) (q (w 0x6a00bc207002d 0x81c541401b840e 0x2a061038a809507 0x1c9231ec2070c79) (w 0x81c5da4725840e 0x2dde1038b76976b 0x22425f6c20717d9 0x81c6134891840e))) (q (q (w 0x81e10388cc984f 0x16bc2db823d0b0d 0x1bf405e80e0919b 0x161c12d85b681c3) (w 0x17ac5054cd18b5e 0x334e00886d09417 0x77266ac0eb05b1 0xcc433d4cd78572)) (q (w 0xf8c119859299b3 0x1aea66dc1270c2e 0x1ada66ec0110036 0x8043564cdf8036) (w 0x338625c8331065e 0xc9c66dc5ef19b5 0x6c00b86c699c7 0xde422e4ce58022)))))) (q (q (q (q (q (w 0x2ef613e8bbc99cf 0x334e00d801719a5 0xeae1d483ab0971 0x33a6008801b0d61) (w 0x1822675c3410425 0x16f414f4ced862a 0x2e162ab8b8499df 0x337e008801719bd)) (q (w 0xa7c60382170695 0xc34189867a99e3 0x33d61c0845c99e7 0x18b2593c341164d) (w 0x21c2c94cf78682 0x33e60938617010a 0x18b25f2c34117c9 0x33f62d78cfb8b2e))) (q (q (w 0x33d267fcb271331 0x23c59f4cf581be 0x48c085810d0426 0x167c4368c13024e) (w 0x340637a85ef17ca 0x146a681c30f0699 0x6545c24d058af2 0x21b413880ae9a0f)) (q (w 0x1fc0908127026e 0x342e04b80ae9a13 0x3436319886d1011 0x48c042810b0425) (w 0x622687c86d024e 0x29cc3a146618cc2 0x6546104d118eae 0x287e2838a1e9a27)))) (q (q (q (w 0x186268ac3ff0c4d 0x172c49f4d178456 0x134c26d8c0e9a33 0x34762698c0e9a37) (w 0x161c5c1833110cd 0x10842118cde9a3f 0x33a600b8ce899bf 0xd3a66ec01719b9)) (q (w 0x84a690c33104be 0x6e24b2c86d12ca 0x2d4c4d58d23847e 0x349e0e182d29a4b) (w 0x3352694c5cf05a5 0x3ac3674d2b8382 0x3943664d2d81ca 0x21ec19b8d2b106a))) (q (q (w 0x1c3c44b800711c6 0xe8a003c2890dea 0x34be1c0845d0076 0x21ec610818d066d) (w 0xcdc45e82129a63 0x34ce1e583a0917b 0x34d607580e50f35 0x15640b6c16d0a9d)) (q (w 0x14b40fc80369a6f 0x34ee06c86469a73 0x47a69ec2530295 0x18c44044d3f8116) (w 0x350e2ac85e09a83 0x1d726a2c19111d9 0x19e26a3c4210846 0x234233cc2131142))))) (q (q (q (q (w 0x36c07f4d4982b2 0x3536265875c9a97 0x1e2430883d709fd 0x353e2f78633099a) (w 0x27ea6a8c4d30eb9 0x162c10949fb80e2 0x355625987d69aa7 0x355e2ac85a115b5)) (q (w 0x16526acc3410c5d 0x205a6adc52707ba 0x20fa6aec2790b26 0x6341094d5f8c62) (w 0x358615782b50516 0x9cc4fd4d6391ae 0x12dc1c2845e93f7 0x166c0d985369acb))) (q (q (w 0x30f62bf8c3c9acf 0x35a624c84a70035 0x16c26b5cbe917f5 0x2da6b6c5b707da) (w 0x18ba6b7c1ed03d6 0x1d7426d8d718b46 0x1fc26b9c5d111be 0x167c39e4d7582a6)) (q (w 0x35de2cf875c8e7b 0x84a6a6c4bf1a99 0x136c6a84d798516 0x35ee03483a49aa3) (w 0x58c08180690db9 0x1740804d7d82a2 0x26fc2a64d7f81b2 0x36062cb8550937f)))) (q (q (q (w 0x18ba6c1c1530ddd 0x29726c2c14d04a6 0xe046084d8792c6 0x12e432086aa9b13) (w 0x36360e18d369b17 0x2eb416c86230fd5 0x250c1af4bad8386 0x2eb62ac8bac9287)) (q (w 0x363e07280eb0d6d 0x49a5cfc557173d 0x156c2f24d9183f2 0x24760a9891c8bcb) (w 0x2db26c9c33b05b5 0x4340904b6d899a 0x365e3358c249b2b 0x36026ccc1b517f9))) (q (q (w 0x5643fd4d8186f2 0x9cc13882129b37 0x31de63b81889b3b 0x2ff26cfc86d0e29) (w 0x2ba26d0c32f0662 0xcbc66c4ae984de 0x16841a088f499b3 0x34362548d0c9b47)) (q (w 0xe926d2c4b31435 0xd242db441b8836 0x3641c3892c9b4f 0x134c26d8cdc9b53) (w 0x36b643686149b57 0x26f26d7c15d015d 0x36c62f786290806 0x330245fc155117d)))))))) (q (q (q (q (q (q (q (w 0x36ce5dd81e30cd6 0x210615288410db1 0x84a6dac22b0341 0x333c2944db7813a) (w 0x16842a64ccf8a4a 0x36ee13d89609b73 0x36e610982071b71 0x3602184c3090425)) (q (w 0xce46754d81834e 0x33ae2d08b768673 0x1b4a6dec5a511e9 0x17cc6a94dbf866e) (w 0x370668d8a1a9aa7 0x185c2c583370611 0x162425886108613 0x37162698ce89b87))) (q (q (w 0x40a6e3c32d127d 0x55c492405b80b6 0x18546d1886c9b93 0x37361eb87889b97) (w 0x21b430a8d530c31 0x354e6d88dbc8c33 0x1842630cdb118c1 0x7246c94dbd9b9a)) (q (w 0x332e1b28cca9b27 0x23b62c58d1711d9 0x186268bc25f19e5 0x16844a444a98952) (w 0x321e2cc8c869b9b 0xa7a6e7c08707c9 0x167c3f74dd182f2 0x375602f81e09ba7)))) (q (q (q (w 0x315a498c4db1261 0x11d461d4c5782be 0x19e646b86789877 0x358a5d6c2e11759) (w 0xab46b04d639322 0x35865398dc0855b 0x59a446c9911119 0xb74003416786b6)) (q (w 0x30f62b38c3c800f 0x321a4d7c567135d 0xc6924c878ad2 0x35ce2e58d729a4b) (w 0x2b1a684c00f1a11 0x112c2918b210016 0xabc2e586170ba2 0x2c8619382b5095e))) (q (q (w 0x27ea494c6371251 0x15ac0b349fb82ba 0x35ce1a08d7282cf 0x3422184c86d0611) (w 0x33345da4d0982ba 0xfd42a54dc1937a 0x104c0328c109baf 0x17cc6a282129823)) (q (w 0x1bea6ecc3090b8e 0x1a40824ddb85c2 0x1d726efc1531bbb 0x172c16d4de18b46) (w 0x32961ff8ca49bc7 0x22f26f2c9250ea9 0xe8a4bac33712ea 0x161a608c3a11822))))) (q (q (q (q (w 0x4340a44de79902 0x37ae0be82a29bd3 0x19e03381530205 0x35c626d83411ae1) (w 0x2b6a6f6c4b317c9 0x37be28585550b3e 0x13fa6f8c15f09fd 0x97c33e4df38842)) (q (w 0x21ec1564df584ce 0x125c26084fc9bef 0x13062e782d4892f 0x277e43d89df0425) (w 0x37e62e7828f1b71 0x37ee0e1833705a6 0x1bd46098dcd1bb1 0x304e5118c0507fe))) (q (q (w 0x37660fe830d180d 0x4126fec69319b1 0x5fc4204dff82ae 0x380614082a29083) (w 0x1c7a30ec4370c39 0x380e62d82a5030a 0x18c46d2cda509d1 0x37243aa8e058832)) (q (w 0x29cc3db4e0782ae 0x382e31b88989c13 0x383664787c10f5e 0x383e3aa8e0b0e95) (w 0x38343b58e0b0ec1 0x9e2706ce071c1e 0x1cac6d18d6110da 0x125c4f64e118c62)))) (q (q (q (w 0x5442818bdd1712 0x18dc03681050946 0x158c64787af08f2 0x18dc3c844979c0e) (w 0x125c3aa874b08f2 0x39436844979c0e 0x13f45c487f4991f 0x249425181510a06)) (q (w 0x1d043b084790c6e 0x383470384970ed6 0x6ee01e81ba892f 0x20b418584af1a81) (w 0x17bc3188dca8feb 0x1fd4382482d895e 0x125c38686f90dee 0x24a46e48774892f))) (q (q (w 0x1dfc3a186fb05ca 0x38443ba4497892e 0x125c2aa8dc91c16 0x2e2621a888e8feb) (w 0x112c4b285d112c1 0x1cec6df8d3506ea 0x383621084fa9c0f 0x1bbc70383291271)) (q (w 0x128c6f2815102a6 0xbac3bf8dc90f6e 0x33a23fac4970fea 0x33a26f2c49b0956) (w 0x23b42c482131712 0x37bc3188de50c22 0x1d0c2aa85ef1b9a 0x142c3fa87550e26)))))) (q (q (q (q (q (w 0x10644ed47f5892e 0x2c044edc26b11db 0x155470587031713 0x125c3fa870d0dee) (w 0x17bc3c287fe892f 0xb542e88c988f0b 0xb5a3fac5d505d6 0x1fd26f2c17302e2)) (q (w 0x137422787f5867e 0x125c07f80d1095e 0xa8419686489c0f 0x381c49287429c23) (w 0x36cc13f82a29c0f 0x381e0ab8e069b67 0x15dc2c586d90e09 0xc2c19687dd0da6))) (q (q (w 0x17bc1358351069e 0xca409346d38dee 0x36fc36a8085095e 0x1bd4369815102b2) (w 0x2f2c21788208da7 0x15dc2d885970486 0x207c3ee8415081e 0xd3c185830d065a)) (q (w 0x1bf42f7826b06a2 0xa8236cc7090dee 0x49c185886d1b76 0x1b5436684af00fe) (w 0x5440ac80eb01ca 0x32ec36980d10db2 0x1bdc37c86f505d6 0x72410946d38baa)))) (q (q (q (w 0x381c36986fa8db3 0x29cc3a546d3892e 0xd3468b834e9b77 0x36fc25787849a2f) (w 0x381e2ea82eb1bca 0x1fd631984af0fe9 0x381a709c17d1775 0x125c068844f0fea)) (q (w 0x1fd64b0886c892f 0x125e24b806d0201 0x2c26dfcde51b7d 0x3796086813717da) (w 0x125c6dd4e078242 0x1b43a144978da6 0x33cc0be86469b77 0x12a411b8db30e46))) (q (q (w 0x1dbc29788410eee 0x32ec251877b0e36 0x35431987430eb2 0x1dd440c8dbb0202) (w 0x125e36984970e86 0x132c391c0990299 0x16241b7852a9083 0x56e32f815a9977)) (q (w 0x125c3698c5d0e05 0x36340298770892f 0x8bc0d2465f8ab2 0xcda0d2c1f11832) (w 0x185c16981a50452 0x171c2e781750a16 0x15641708bad0cbe 0x35da0d2c1c3089e))))) (q (q (q (q (w 0x163c6a8862f11be 0x1f0465d8d728da7 0x8dc6798647030a 0xa840bb86d30426) (w 0x174414786170546 0xb6c6f1827b0b9e 0xcfc39d87990f9a 0x70c06880d501b2)) (q (w 0x20240d2815701fe 0xb6a0d2c497095e 0xa8413d88c31236 0x84a369c1c302ae) (w 0xc2c3694809848e 0x20f20d2c497034a 0x1edc369c55905c2 0x1daa0d2c497034a))) (q (q (w 0x69624b81a50da6 0x2ed424d84ab19b9 0x17ec60589bd0b3e 0x368c4b985ef0e36) (w 0x6943bf87750c62 0x1b4e0e18b16834b 0x230e03f8073015d 0x29cc3bf85591c15)) (q (w 0x334a0d2c497034a 0x65c465491b89a6 0xd7c3b849738a16 0x1e146754b1786c6) (w 0x302e25186331a1a 0x30665d185d11055 0x1b3c37384af1a11 0x4040ab815300b2)))) (q (q (q (w 0x34407580e501fe 0x113c23d81c31832 0x57c6f24c198baa 0xd147014ceb80fe) (w 0x3fc06a8d3a9ae7 0x34ee1508735068a 0x69424b8a731831 0x1cd41b58826834b)) (q (w 0x2c7c34d4827830a 0x306622d87cf085e 0x14626bbc3d306ed 0x13346e04d8d804a) (w 0x128c6d9c5ef0c66 0xeca6e0c71b1b77 0x12dc65083a1079a 0x2184031847f08ae))) (q (q (w 0x1dbc0ab89ad0832 0x55c07f81050ef6 0x6960d28dc10eea 0x31726e0c0eb1b25) (w 0xa3c16d4de5834a 0xd245d04e03866e 0x12cc6804ba18616 0xa842e187f71796)) (q (w 0x17bc0a884af1742 0x9fc1504d01867e 0x185c410830b1c2b 0x99c12f857707a2) (w 0x24442cb8c0d0b5e 0x12cc25b84b50916 0x106468084e909d6 0x17bc38187090dfa))))))) (q (q (q (q (q (q (w 0x155c6094d018df6 0x23943ee8445158e 0xa8418584af02ba 0x1b545d1827b0ba2) (w 0x70c227847b17b2 0x3442f787030baa 0x1bec24b8de51a02 0x20f2609c1a50df2)) (q (w 0x304c38685591bb6 0x21320d2c497034a 0x9f415e80ff068a 0x36ec3b0449781b6) (w 0x125c38b80db1646 0x32cc3394c13834a 0x6e45fd86690862 0x8c625821d05de))) (q (q (w 0xafc4e9884d047e 0x1dbc13e865916e6 0x372a680c0db056e 0xc2c4224dcb895e) (w 0x19f43658d1e9bcb 0x16dc430825f096e 0xc3420c85af1742 0xc2c30b85770626)) (q (w 0x17bc384852f1a3f 0x21346f284af0e06 0x69660986f9034a 0x37c15f804508bd) (w 0x37962ac82e49827 0xdda6d6c4af1b59 0xf4c1fa842717da 0x1e241eb8df0884f)))) (q (q (q (w 0xfe42a947898c22 0xf4c21382071502 0x112c38a84ff0652 0xc842e385c90be2) (w 0x128c27f87151b7a 0xca6257878c8643 0x1c52213cce70ee1 0x1fd23c6c4a302be)) (q (w 0xc2c37f87430e26 0x57c6cf46ff8f1a 0x1bfc3bb872f12c2 0x17242e5844b06ca) (w 0x30aa37fc4a30f12 0x6c1ae478984d6 0xdd41b783c5002e 0x6c1b0844a8f1b))) (q (q (w 0xf1400b80111502 0x339e0ab834c8feb 0xd941bc8bf10ee1 0x2fc26cfc3a7074a) (w 0x1b4c1d18dbd86ca 0xecc32580390702 0x37c62278d9f0826 0xe9c1d283671b11)) (q (w 0x26964d283a29b13 0x385e59b80f71669 0x19a43d7817f1775 0x34bc4b0863f0612) (w 0xd942e485d1085a 0x11ec036844d1056 0x1cac3c3852f089e 0x32da5ddc74b095e))))) (q (q (q (q (w 0x1a3c1b64cb78c7e 0x26cc23d890c9c33 0x36402d490d80da 0x2b0606c8ac080b7) (w 0x12bc2f8843511b9 0x5fc0bc81648be3 0x15645d6881a9c37 0x11e45ab87909037)) (q (w 0x32240f147918c6e 0x32261b288c0975b 0x112c34d836514d1 0x10b42178b1f06f6) (w 0x12cc22d845f0f9e 0xca423d8321166e 0x12bc2278557197e 0x37c45118cb494d3))) (q (q (w 0x117c21783790732 0x10345bf84b308b6 0x12bc59b8d9f0812 0x1b9c6d18d0e996b) (w 0x12bc5348cb50e56 0x10b42d08bca94d3 0x17bc19f882b1a1e 0x18cc395847b0dce)) (q (w 0x29a6257844f14d2 0x29cc3958da30c31 0x5fc3a84619895e 0x2c7c14f837b0d36) (w 0x1fdc22f87cf085e 0x2cdc37f84b308b6 0xca438a847b0616 0x12bc2278619197e)))) (q (q (q (w 0x18cc5dd461985d6 0x54c53482eb0c32 0x324065815101f6 0x7fc34d4619834a) (w 0xccc2178b1f06f6 0x97c344845b08be 0xd441a680090c82 0xc2c2598cbf166a)) (q (w 0xc8625787150642 0x293442246ff8aae 0x1bfc279c4f3137a 0x302a37fc5570652) (w 0x1c5628586d3002a 0x1c5419484f30641 0xc86227805d0dfe 0x1b419087131815))) (q (q (w 0x10d43c643218206 0x36c4415844d0652 0x1cac23d8785066e 0xc86257844f0642) (w 0x16842d7886d13cd 0x1d2c0e185530b2e 0x40c1bc839d00da 0x20ac21685cd08ba)) (q (w 0x18cc395847b0bde 0x32c22786190642 0x1dd2190c1a50192 0xc86190871b1b76) (w 0xb545d181c305d5 0x11ec415833f0ba2 0x1dd2194c44f14e6 0x12bc194871b1b66)))))) (q (q (q (q (q (w 0x386a190c32101a2 0xca615b876f04fa 0x2fec5de83811349 0x3ec1a2829f0652) (w 0xadc3b780c90196 0xcbc13e80db057e 0x2dca279cb730662 0x18662f786331b8e)) (q (w 0x40c198806d17f5 0x10b467a8b73057e 0x1ecc23d882b09e6 0x14bc22784af0c32) (w 0x36c0d280c90196 0xc8415b876f04fa 0x13ce2f78dca8643 0x13ca087c10f0035))) (q (q (w 0x1c4446646198e56 0x192c22d88950d86 0x34bc07b80fb0c7e 0x10b41b289b3182a) (w 0x106423d882b089a 0x137406480cb089e 0x14bc59486ff895e 0x952190c1a50642)) (q (w 0x6fc13880970682 0x1c560ae8d0f0b42 0x1f3e0ae89611a1d 0x1bba466c26b1759) (w 0x55c46649e79342 0x136c08a48cd80da 0x23343894a698b3e 0x540b881751a6e)))) (q (q (q (w 0x18c430c844f09e6 0x69619081a50f22 0x334a190c5971221 0x1c5436e46198956) (w 0x17bc4868bd90e82 0x12bc38b8dbb0ec2 0x23d2486c1a5089e 0x2ed42bb8b1f8f26)) (q (w 0x17bc38b85fb1006 0x126c30c4bbb8832 0x29a46d18bbb0c33 0x1e443b086310baa) (w 0x2c2486c1a5121a 0x152a534c033005e 0x79e2e3855303ce 0x1e525ddc42f08b5))) (q (q (w 0x9c14f47958dfa 0x10c46284c0b8f2a 0x32d60ae8d0e98a3 0x1e54070843108b5) (w 0x34be05e87949a1f 0x367e48686f51b75 0x1b5438ac4af0e29 0x36ce2f786f517b2)) (q (w 0x17445ec87cf0da9 0x1bd4257882b05d6 0x113c23d8db30bde 0x1f3e4868d9f0e06) (w 0x21546b8878d0e09 0x113465a84350dee 0x12bc41587151a3e 0x113c23d8bd90daa))))) (q (q (q (q (w 0x17bc38486f50a5e 0x1bec6cf827d0e06 0x1c5648686f90f9e 0x1c543e7c6f51059) (w 0x9bc36d4715921a 0x244058482d84d6 0xf4c1fc80169a3f 0x27d606f89f49b3f)) (q (w 0x21326d9c43d10a9 0x2152605c27d1816 0x8042f64dc784fa 0x17b62e882d28403) (w 0x22fa6e5c5bf08b1 0x1a437748bf81b6 0x386e21a85d29be3 0x38760b98175078a))) (q (q (w 0x387e2f783411769 0x153a710c1a71311 0x1a420d42c38586 0xafc2e18afc8837) (w 0x32443d84e23835e 0x32463b0874b0f5e 0x1c7a371c3650dc5 0x12fc2f84d7f9afe)) (q (w 0x389621787d6897f 0x35fa713c99d0e0d 0x35fe1528183104e 0x3240658c4b0c8d) (w 0x38ae5fd82be9c53 0x19ea716ce1f0c59 0x40c198832f1c52 0x36c5b98c1f01fe)))) (q (q (q (w 0x1b5c4964e2984fa 0x6bc1bf890a8daf 0x10b45e489bc9c5f 0x36c5b9832d0896) (w 0x24b41968cfa937b 0x38c606d89dd1793 0x30ac3b08da313bd 0x1b406d8e230f62)) (q (w 0x1e143d7872b0e06 0x1d826d1c74b04d6 0x1dd43928703185a 0x1cac3a5826b1b46) (w 0x10ac0f147258f5e 0xf141b04c2d84d6 0x1cf6264873c9b47 0x117a719c0cb104d))) (q (q (w 0x36c7188e358966 0x136c26989ec9c63 0x38e62cb899c9c6f 0x36ca71dc8310ec5) (w 0x18543ff830b0aee 0x18426d9c5ef02fe 0x32bc6874e3d97ae 0x39060d38de29c7f)) (q (w 0x390e20c837f1391 0x391638984f30e9e 0x2ebe2bb8baf0b61 0x16c267ec57719f9) (w 0x1afe35f88210486 0x31040d78b530f29 0x213452d827d13ea 0x31443ca4e47835e)))))))))) (q (q (q (q (q (q (w 0x9d611382749c93 0x33da725c8310e29 0x12cc67e4cf78b46 0x106472287ff1c3e) (w 0x1ffa67ec4af0e26 0xcb4257826b175e 0x2e5a5d7c26b0696 0xc2c5d74e4599f6)) (q (w 0x29ba5d7c9a319fa 0x25e42d84cfd8486 0xc2c3ff85770696 0x2ebc3a5826b0bde) (w 0x10923ffc9a3095e 0x99c66c497987a6 0x24424d1c351069a 0x35fc3a186ff1c72))) (q (q (w 0x1d443a285d51c52 0xd44673823b0bde 0x338a37fc6f702ae 0x1bfc3a04baf895e) (w 0xcfc57c8d848dff 0x38a4185874311ca 0x2ebc3a087150dfe 0x55c48184b302ba)) (q (w 0x17bc5ec86db0dee 0x1d143a68751095e 0x393613f88548dff 0x2012727c0611941) (w 0x2f82728c599070a 0x33cc7264be18122 0x222c43e8be9135e 0x15ee2bd888a935f)))) (q (q (q (w 0x305a726c43108b9 0x1bec71f833f18f2 0x21f40218987034e 0x1c5437c82eb0e0e) (w 0x21840a88157175e 0x10e2ea86ff04d6 0x2eba2bdc4150af5 0x21c6438875b116e)) (q (w 0x2f6443889e11129 0x1bfc4e884b70bde 0x261e2fd8043096a 0x138c4d78baf0df1) (w 0x1a0c4c3815102ae 0x1bfc4e88bd910e2 0x10c25a84b70bde 0x19ca021c6ff0af6))) (q (q (w 0x2ebc34387630626 0x116c06d815d0666 0x17ec27389e1085e 0x15ee177878b0f7a) (w 0x33cc0ae8baf0ec5 0x1c142bd84b50d06 0x103c2bb85b10486 0xd3c185881f0fba)) (q (w 0x9ac3c587bd1246 0x103e2f78bd90dd2 0x1bfc20781570e09 0x2f943dd440f8086) (w 0x12bc1d08cb506fe 0xf3c1e884e50966 0x1ba420784151116 0x10c39785ef17b2))))) (q (q (q (q (w 0xbd42e240438dfe 0x14b4285856085eb 0xd942bb81770a56 0x1ac4b885b703c6) (w 0x18ec34743cf84da 0x2145f28964881f 0x95c1bf80af0e9e 0xf3402c85b70742)) (q (w 0x27840488c7d07a2 0x24044d684190d62 0x1b6c0ae847b0226 0x1bdc2f784af17b2) (w 0x17ec3a287130ea2 0x10c26e85d5089e 0x218425a84b70966 0x16c40d78b828af7))) (q (q (w 0x1a2c364833303ba 0x1a0c0fd821d0446 0x105417786bf138a 0x3442c5897483f7) (w 0x1b8445b845d0fba 0xd5c3b7872106b2 0x17bc40f8bd903f6 0x2744491834f0616)) (q (w 0x12dc25a857b04d6 0x143c2fd88610966 0x17c31d41fb8086 0x11641d280250862) (w 0x124c1bd8c150d42 0x335c199457b93c2 0x1a2c66181fd043e 0x161c36186cb0d3a)))) (q (q (q (w 0x10bc121845b0fae 0x2e842bd834b075e 0x1394445848b07a2 0x1bf42fd8419181a) (w 0x1c242f7826b02ae 0x55c021850f0dee 0x69c47b404383f6 0x1be47238706875f)) (q (w 0x1f7437d83270e2a 0x2e842cb85771222 0x12bc2f78b971116 0x10c25984e30dee) (w 0x3062021c1fb02ae 0x3743b441fb86f6 0xcc4197865a8af7 0xdb2343c7fd057e))) (q (q (w 0x1a2e1d283a1004a 0xe942088d971455 0x26744c485070b36 0x309234ec41906fe) (w 0xf3435fc68b0d22 0x3932361c4eb0742 0xd9c61286410af6 0xdfc3d483a106d6)) (q (w 0x33d401e89088dff 0x1e2e2188cc88ed3 0x21c61bf87a90f2a 0x18fa03ec07d024d) (w 0x193e037864f0f16 0xb0e1bc84570585 0xe841d280250c9d 0x193e37e837f0f52)))))) (q (q (q (q (w 0x268a3c5c5c70aa5 0x38c245bc68319e6 0xf444f048f786fe 0x32432549098b5e) (w 0x1fb422649658196 0x25c623d84af1056 0xadc3b786ff0d85 0x1c2437fc41906fe)) (q (w 0x218414b87150e0e 0x116c2178bde930f 0x1bfa4d7c4e909ce 0x26bc1bf892d0ad2) (w 0x312c5fd863b0d42 0xafc06580c90662 0x36c5918b730206 0x10c0eb85fb130e))) (q (q (w 0x1bfe13e82b70ede 0x75c4c3c4190c9d 0x55c38381590086 0x1bfe14b87150dfe) (w 0x26be19389710fb9 0x17542278bdf8df2 0x1bfc2f7804309ba 0x117438a879e9833)) (q (w 0x242648484ea98f3 0x287421889af18f1 0x2c8c0818c4b0042 0x17542278c1901b6) (w 0x17bc3b7804309ba 0x2f7a4d7c6ff056e 0x17bc37f89af02ae 0x10c26e85d5089e)))) (q (q (w 0xdfc34e86c28dff 0x1c54383869d8832 0x1c2437e804303ae 0x17ec00388610dfe) (w 0x1e37f86fb0086 0x1c5438384af1c85 0x1b3412b88c28d87 0x94c07280eb0b6a)) (q (w 0xcfc4888d850b2e 0x1b0c25984e30bde 0x56436a88330e2a 0x10c37d800702a2) (w 0x78dfe 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14563614787),(3,1139477232688488472),(4,1805979735667294212),(6,15302590611),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(33,1139503072822435927),(36,1044962122310688903),(45,391835709717291015),(51,22541666271249),(59,92370050818182),(60,11275468937),(61,11879645328),(62,120958896832525),(79,8191286718314249896071),(97,9187550532977523703905),(98,100067639189659),(105,34088551653395),(107,14647012062339038109700),(112,1992356458997481521156),(113,25994340335139282386731012),(135,9224371956932157210771),(137,16980312211),(138,139104932970718),(150,122610311987340),(153,122610311684236),(157,436899747497435168),(167,454892702174330905),(173,1824010627857973264),(178,1182075622925584638699248678375628351238979588),(179,3689794720588882346055),(180,218259904036963),(181,224307217989731),(182,8560329705974331129990),(192,55531914207237),(195,262460819671553603842240454660),(196,10773348923201055662084),(197,722987208006830026910370938884),(206,8707908163811694452869),(208,810742502202318980),(209,1026915284316102788),(210,9335092931772841107481),(213,56631425884201),(219,10846928735012546469894),(220,10847144907794660253702),(221,10847144912193109417993),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(234,1035927981531652230),(239,88255274414892394825711620),(243,9261337508720391168169),(252,16913375373),(253,262473817173825625727344754692),(256,37481238784526679382802476),(259,1040433780048076967),(262,982950687764386498554651525143),(264,68727664918605),(265,102266259734690),(281,130306893258912),(297,16040902799),(300,1819512527466668073),(306,32988368994321),(314,103915728519336),(315,15034097808),(316,139104932700348),(323,125906363785385),(330,837769598330101906),(332,548905),(342,846777897163538601),(353,574474002032855403502871437362),(355,120960977436832),(356,9187550532977523704007),(359,9298203974172413624453),(376,33539064520742),(378,549493036112404539),(382,1135011022027194523),(386,13429788191944442740780),(387,124258908332187),(388,76473782494107423305220258),(397,37480611392548597437677612),(400,137453853139055),(404,17614035657403322253988199937570127876),(411,105015642783906),(412,12819202210),(425,80273342496835),(426,67102393575601130919706694),(430,887298196832829572),(431,896305396087570564),(432,950348591616016516),(433,124804368744580),(438,1459221259950268420),(443,125358017388676),(456,126458200178887),(457,1153058409375260853),(458,126457663250566),(459,126458200121478),(469,192420978090061),(471,105014568083478),(473,15053020595190753755202),(475,923326993851793540),(477,495452589698506793),(478,932334193106534532),(480,4161241129),(481,986377388634980484),(482,119860593524899),(487,9150616477238951223313),(493,14497235149),(514,563000534513369133),(519,1463706163987136516),(520,454917444944371744),(523,563003284902903825),(525,53331011772433),(531,574474002033251765351130742806),(532,68726255394893),(533,9664012297),(540,120411020517574),(542,59380406312996),(563,14966907031),(587,391843407707971604),(596,9445872502354197463202),(605,1576312102623821902),(607,16980386011),(608,1022421581367271574),(633,140754468790434),(644,1121500773102297223),(646,15436906723),(654,5839020087),(656,128106796458149),(674,125358017388679),(675,137454121574547),(690,6375989316),(695,6510329948),(696,20771337609745775726571586984662646828),(697,17614238573116594006839822205619388460),(698,2150158270771006118244576951386156),(701,14647106643980540108804),(705,563005485335814212),(706,68726255132717),(707,1648378493358686254),(712,138554371768492),(713,130307430383788),(714,138554371571884),(718,136901815623861),(722,131407076245678),(729,486432743375577096),(754,1121522215793655977),(758,950363987329343654),(760,16980361435),(764,1017933926738911410),(773,9482765988851745439922),(780,1139532215585505332),(782,11946606739),(783,68726255386672),(797,1751936540138848260),(798,828761849185288354),(799,1769950938648330244),(800,1787965337157812228),(801,15973728443),(802,1751958533056086060),(803,1823994134176776196),(804,855785096552300595),(805,1842008532686258180),(806,945855437886111891),(807,31133049948863736154619920),(808,3318025),(810,3318037),(811,3350805),(812,30240126828564),(813,262474118076930293647676858374),(814,3350811),(815,75264155684703895750516887),(816,14315123785353289572356),(817,3252517),(819,3350821),(821,3252519),(822,3285287),(824,3350823),(825,1769972931565568044),(826,423386197419933721),(827,1783483730447679532),(828,99517480665250),(829,1819512527466643500),(830,1842030525603495980),(831,14352044320389790793794),(832,14499618272979467206722),(833,14942340130748496445506),(834,8191322747111268819079),(835,2150187974379776882291625731211270),(837,1459221260218761286),(838,53330340872217),(840,3252549),(841,3318085),(843,136904097587350),(844,136903627759766),(845,14610298737421724516418),(846,2150190462955126252153255246495776),(847,3318109),(851,3318111),(855,80273342496875),(856,756685010740740136),(858,1026900988382969956),(859,1134987379439861884),(860,963850593599782998),(861,819735405523927094),(862,3285357),(863,2150183035314890539879303909785666),(867,1035908187637710950),(870,80273342496792),(871,1008886589873487968),(872,810728206269186100),(873,70126220951341721758015622),(875,77378262682007271071334422),(876,8523233532201361793186),(881,887268506998317097),(889,123708816703633),(895,1139477232688488503),(901,30239724142609),(904,15053034108739421585474),(906,139103724535895),(908,1139536065151566034),(910,69823657410009289765077124),(911,2150098844208105591415719610859524),(913,8191286718314249896081),(914,5192923331458751026185147052195927),(916,8388976672),(918,1130525566690705558),(920,136904298913976),(922,454892702778163205),(924,463918595744014361),(926,139103724904655),(931,8412544059460740776073),(937,43984693362735),(942,1117012568181407864),(948,391843405627465735),(951,1491011),(952,8560329705973257527465),(958,14610298722576773791788),(962,140754468700333),(964,55528894308360),(965,1130534363857469606),(966,125908712800453),(968,139104932913377),(969,16039903312),(970,108097937136992260),(971,8389435409),(973,1116972980930379896),(975,1035926876180766772),(980,56630687752199),(986,56631426015279),(991,279256165937225769),(995,90718098726972),(999,139104932913176),(1001,17614319690372888063741565640026431525),(1003,56631157776466),(1004,463924093772251215),(1005,16980336855),(1006,139105000063164),(1007,139105000063037),(1008,101167217877125),(1009,855784546662424726),(1010,846777897163497605),(1011,972895731106570438),(1012,56631157776406),(1013,1071984270166614182),(1014,8744707058774215925929),(1015,140753462083795),(1016,17593863946257),(1017,67624126308374),(1018,1026941675950948556),(1019,51682885394454),(1020,16846127320),(1021,4161011729),(1022,34088551882774),(1023,1153060607861522519),(1024,139104932954332),(1025,8707854093673298853940),(1026,60480052568134),(1027,32040039506532928642973762),(1028,860289795288826018),(1029,1139534415548293293),(1030,139104932921560),(1031,101167352037526),(1032,101167352135830),(1033,68727664844892),(1034,1013428677844287638),(1035,139104932954300),(1036,391835709247488007),(1037,1121523313090568342),(1038,139103322210492),(1039,76473782309392211704676384),(1040,262470492037476332793191841836),(1041,103366442524819),(1042,15101296855),(1043,55528894136325),(1044,1139510773430353974),(1045,16980312274),(1046,11275468849),(1047,2089330846582459044890558647549956),(1048,17181941941),(1049,139100503318697),(1050,7010591510958125162646),(1051,125352715067416),(1052,14765555891),(1053,990899682778980516),(1054,139104932921528),(1055,1153058409375244457),(1056,8301967182756507205777),(1057,60480052510807),(1058,16980385980),(1059,70126220762169645747732615),(1060,68727664451629),(1061,68726255484988),(1062,32989040254996),(1063,1182079702824601934320332160512943456423944196),(1064,123709958054038),(1065,32988100558865),(1066,454896551270432809),(1067,53330340872209),(1068,6510051345),(1069,563000534983155732),(1070,32989040255012),(1071,9224444015615572066342),(1072,6510329888),(1073,9335097462319832735908),(1074,6510329873),(1075,34088551882790),(1076,9187523502580377747624),(1077,13221101638),(1078,139100905914530),(1079,140754468847838),(1080,3800421122589929414660),(1081,463926292795285545),(1082,68726255222820),(1083,47833453633555),(1084,9298203974172413624516),(1085,1139514621721690274),(1086,55528894308390),(1087,15905456176),(1088,14094467165),(1089,68727664902197),(1090,56630687506451),(1091,11990861078954968186946),(1092,101167352160420),(1093,7248412713),(1094,101167352160406),(1095,1126024165750956215),(1096,75262642858011976906588310),(1097,1026920778988101686),(1098,6510313504),(1099,100617462030469),(1100,140754200363233),(1101,140754200363223),(1102,68723637919776),(1103,563003283896442905),(1104,138000387637410),(1105,68723033899040),(1106,2751774728),(1107,26391030841369),(1108,6510133256),(1109,53331011903513),(1110,43985163067417),(1111,109407916859417),(1112,423386198426705945),(1113,30240126844950),(1114,8389607469),(1115,2150158270771006118240178770657312),(1116,68723033841696),(1117,83015275585544),(1118,67102135280663800927486102),(1119,3579060193706555678737),(1120,38487470710809),(1122,563017029805252677),(1123,633901773896644841369205670098),(1124,846777897297813668),(1125,1044961022799282309),(1126,436878303664742421),(1127,136901480063140),(1128,53332488224785),(1129,6510133316),(1130,563009333827764284),(1131,103915996954786),(1132,1126030761477808160),(1133,1157562008733712484),(1134,1126021967399051474),(1135,14765744338),(1136,936845489248239752),(1137,101167217918125),(1138,990895282853126277),(1139,1121499673590669476),(1140,92368640614409),(1141,1121500773102297238),(1142,16039813168),(1143,391858252256043033),(1144,563003286044237904),(1145,247715573369208839),(1146,140754468847806),(1147,1152978135294599193),(1148,117661570228358),(1149,238708374114467845),(1150,8560320698774472663204),(1151,14497235037),(1152,125908847100037),(1153,6510329881),(1154,391843407506751513),(1155,47833453846550),(1156,2515291169701563209735861913010208),(1157,391851654179504153),(1158,1139537711398051865),(1159,22542136057878),(1160,137454927200439),(1161,68010194893611054185111712),(1162,15905701936),(1163,120958896832659),(1164,7674638263316085088398),(1165,1004415980292964404),(1166,4026736657),(1167,98410317651988),(1168,136904768676024),(1169,4026867744),(1170,22542136057876),(1171,14497276100),(1172,139104932864184),(1173,60480052420678),(1174,495452589698629654),(1175,4697759752),(1176,113811198836890),(1177,7674638264415596716168),(1178,1044962122512515238),(1179,1121523316177813670),(1180,990895283725664401),(1181,1076487317018214562),(1182,8302007728900404797638),(1183,140754267414718),(1184,60480052568102),(1185,60150848751903525773131908),(1186,990895283725705376),(1187,56631157776422),(1188,8781695141208258961583),(1189,495452588557656105),(1190,67627347927110),(1191,68727664844860),(1192,1071983720075149383),(1193,486444290529329161),(1194,4726373431238916359465472586301590),(1195,14497120349),(1196,1121523316177961144),(1197,4563607569),(1198,8781474434586324025489),(1199,1044962122310148135),(1200,1040432681274720431),(1201,6375989296),(1202,15089733919008555704326),(1203,68726255288373),(1204,855771900198109279),(1205,140753462124734),(1206,13221101576),(1207,124806919266468),(1208,626472622023984141023009218729),(1209,1044962122512277637),(1210,67102135271651103980306577),(1211,1031425481885761669),(1212,123159329751237),(1213,1076461478293684399),(1214,77380587359119061139497122),(1215,62870636653088117823225992),(1216,137453853196399),(1217,7248150545),(1218,990895283188793477),(1219,31133418915270407737245712),(1220,56631627538470),(1221,97318457376933),(1222,60480052543575),(1223,9664339992),(1224,12349513891),(1225,16980386007),(1226,1130534910794539170),(1227,1153043558652370966),(1228,1153043562075881634),(1229,68915708509054978114191514),(1230,60480052568151),(1231,990907373991010402),(1232,22542404493329),(1233,1819512527600934944),(1234,120951849664520),(1235,563003283292364825),(1236,563005482785480745),(1237,47832917008403),(1238,6510313497),(1240,563009333827960868),(1241,6510116872),(1242,130307430383781),(1243,53330340814873),(1244,140754200223928),(1245,2150190453584585897409895756611588),(1246,633901772789655471835266326553),(1247,8560329705971109429296),(1248,1026874047126118425),(1249,123314344747334449559617602),(1250,15053020599039849799746),(1251,60479918178381),(1252,990843600907141190),(1253,549493033964576787),(1254,19042611016973841802141704),(1255,140754266480735),(1256,876585),(1257,391843405828882440),(1258,14429888659),(1259,130307430523052),(1260,1117015317564457080),(1261,16039813161),(1262,391851654649405465),(1263,77380587498728999716487330),(1264,37480611536681379444654146),(1265,37480611545690227966836802),(1266,118761685926086),(1267,9150233644879728377881),(1268,1139548157295575088),(1269,463924642386993193),(1270,1026940575633997924),(1271,1139547059999326328),(1272,3726602628795891785736),(1273,55531847098393),(1274,391843407506776071),(1275,15905701968),(1276,6494033124651959435400),(1277,95119098388615),(1278,876624),(1279,139103389237426),(1280,59380003897423),(1281,68726255534148),(1282,499952890321428512),(1283,1026941675413930144),(1284,8389484636),(1285,563003834994483255),(1286,68725651243067),(1287,1026941673937461408),(1288,8412706192895818137760),(1289,8412679121263898468377),(1290,1126021965384876080),(1291,1117010915222388856),(1292,1116996073828974756),(1293,140754468716727),(1294,2435204416456364179460),(1295,88859848225856477404135430),(1296,7181475876),(1297,1040457421293019305),(1298,1139542110049312935),(1299,30239858483222),(1300,247725470584791078),(1301,10846928735012546469897),(1302,68725651152941),(1303,8389361723),(1304,563009333827960900),(1305,423386199231766547),(1306,1116996073828974629),(1307,56631627227183),(1308,59380540940324),(1309,56631426277455),(1310,59380540940356),(1311,55531578957860),(1312,32040039520043727525085250),(1313,15101214916),(1314,56631627014151),(1315,4160954385),(1316,14765711556),(1317,14765711429),(1318,12819341344),(1319,247720521641435143),(1320,53331616120840),(1321,2435204417556077133828),(1322,108312969494662),(1323,53330877554705),(1324,83015879622681),(1325,22542538678277),(1326,32040076422541273222185026),(1327,9298285049410932687038),(1328,454889953395154949),(1329,91812442480648),(1330,90712930852872),(1331,8523251546600273789063),(1332,7674732831760427630725),(1333,1139547057314660516),(1334,981902380337037398),(1335,3910993502292410744876),(1336,43985028849689),(1337,16980385975),(1338,68723436609568),(1339,130857119236286),(1340,122060220711062),(1341,55530034888709),(1342,125358822801540),(1343,53332488609824),(1344,1026940575633998021),(1345,1026940576305135822),(1346,9445804950009457393862),(1347,53332622827552),(1348,13355221000),(1349,16711909591),(1350,16711868509),(1351,118209849516210),(1352,13503503106795475697710),(1353,122602056712224),(1354,1126021966526472382),(1355,123159329734855),(1356,88255311515560969450618884),(1357,138001058799780),(1358,999917328869679127),(1359,8523368657784918950023),(1360,68726725247067),(1361,68722698330144),(1362,66800752511110365427318916),(1363,70126220951332925597876358),(1364,1153058958997176526),(1365,68727664648262),(1366,990904630581133457),(1367,2535563673064743729522496907083842),(1368,68726255386665),(1369,68726255525929),(1370,7674638264415596716172),(1371,140754267521199),(1372,6493974569610130817159),(1373,110620808023233943598080039),(1374,36558130864622579898908861108215889952),(1375,15089670863666976956420),(1376,47830903496711),(1377,463926291117498400),(1378,68726255534157),(1379,130307430326404),(1380,655427),(1381,69521425837986203972141206),(1382,463924644199129120),(1383,56628540227631),(1384,144296838723706290810476723457673614475268),(1385,56631426162767),(1386,8560068465856640852101),(1387,68723436593188),(1388,68725651431484),(1389,1121527164670107874),(1390,9445858993754137485446),(1391,136904298922168),(1392,68726859538480),(1393,68726255288380),(1394,68726255484981),(1395,131404995559591),(1396,7248551953),(1397,6913015887),(1398,1049447026616762533),(1399,8412544059460740776068),(1400,9335178527112722612397),(1401,14765744324),(1402,1121526065091354820),(1403,6457112614906776092808),(1404,824251100920053800),(1405,9187519006128649724039),(1406,56630687973398),(1407,69520245219352135872135336),(1408,1121527164602982497),(1409,1153058409308528824),(1410,2150168177918503742550628370685956),(1411,68726389776452),(1412,56630687957000),(1413,16711950520),(1414,1035925232349929606),(1415,4697825297),(1416,563003285842878496),(1417,68725986926624),(1418,68725651120160),(1419,574474000446768720772995268740),(1420,2545947948336170573830),(1421,1126026915805282482),(1422,68726255165481),(1423,1153060605579329616),(1424,16980050101),(1425,53327991848980),(1426,14765719699),(1427,1153043562142892182),(1428,794691),(1429,1712195),(1430,8302034753247350751377),(1431,8301967182757513920662),(1432,1031427681110368425),(1433,463924094242054169),(1434,5839020054),(1435,548872),(1436,1067452079008948356),(1437,1040455772629680294),(1438,125908847050885),(1439,119860593524760),(1440,140753462108350),(1441,139103322136766),(1442,77379554490087314904318097),(1443,972895731106570390),(1444,140754267267262),(1445,16980582615),(1446,139104932839614),(1447,68723033915428),(1448,1040450275608510671),(1449,47832447107091),(1450,131398552535110),(1451,1153058409308528856),(1452,123709555318980),(1453,136904768757976),(1454,16712007905),(1455,999917878962176135),(1456,130307430326444),(1457,136904097587335),(1458,4612240016713468903485),(1459,139104932921559),(1460,1040453574143393927),(1461,71637304344289428509073540),(1462,140752589652184),(1463,1130540411641463015),(1464,6308945987),(1465,391847256133115929),(1466,391843406298685448),(1467,9445872507299181199522),(1468,8191322758109539254407),(1469,8486515684439812800662),(1470,15101255830),(1471,1153045214564843680),(1472,1153045214430625952),(1473,1648378493358686247),(1474,1040457421158686884),(1475,140751515803838),(1476,1121523316176986153),(1477,1013431976714764496),(1478,423386197889835033),(1479,901137),(1480,138554371571901),(1481,999919528296767623),(1482,1121523315305283753),(1483,7382630441),(1484,99516138307731),(1485,69521425955105635693084806),(1486,999919528296767638),(1487,69823915520293541906776200),(1488,9335178522155524005921),(1489,100617260679318),(1490,139104932790456),(1491,1139534415280095428),(1492,139104060448988),(1493,16980476129),(1494,1955571067137462280200),(1495,139103523217568),(1496,262474118076966323544475885574),(1497,98967322140813),(1498,77380587633858430155210914),(1499,170161456337575601869779096912309474443270),(1500,8449626711987856973988),(1501,51683154124822),(1502,391858251249393671),(1503,7248412689),(1504,1044962120431952038),(1505,1121523865061089449),(1506,15906668685),(1507,828762948495523990),(1508,77379443273623589295218710),(1509,9224443998025533767702),(1510,463922444504588313),(1511,140754468945981),(1512,116010826244260),(1513,463924093771915289),(1514,1157556511042060466),(1515,16846127300),(1516,139104998924305),(1517,68726389776420),(1518,9445746396616225054880),(1520,8191210153272293859463),(1521,9297974255951700525110),(1522,137454457438383),(1523,69823804902881143901438114),(1524,5369094183),(1525,32988368936977),(1526,1013429776952729733),(1527,68726724984891),(1528,15235514564),(1529,53332622811168),(1530,1121522215793647785),(1531,136903760986136),(1532,119305065381912),(1533,252559716987521837668862312452),(1534,262463237744553761983627837444),(1535,163424407381515613988601249796),(1536,56631425810439),(1537,1121523315305275561),(1538,1071983720276615337),(1539,2028404386586195586886435954900998),(1540,262460819745340580137078677510),(1541,2213857015963320467462),(1542,7382769712),(1543,1008926177124515936),(1544,2150158270770784766324540019195910),(1545,423386197420032007),(1546,53332153065540),(1547,454892702778335252),(1549,32040076413534073967444034),(1550,51682885648463),(1551,55528894382125),(1552,846777347407683748),(1553,8560329705974398263431),(1554,119687567288493311217205314),(1555,9224444015624163000482),(1556,1071983720074371111),(1557,454892702644117512),(1558,9664012324),(1559,117661570228361),(1560,1463728156904374316),(1561,391843406902665236),(1562,463904850171043881),(1563,463901001410486280),(1564,56628540153881),(1565,1121522765952377038),(1566,37782953658532082238308398),(1567,463901001746030614),(1568,3800421122591875735577),(1569,60480052453427),(1570,26391030824985),(1571,30225949706249592599789572),(1572,56630687957060),(1573,391843405828792327),(1574,1031414484353220741),(1575,1062975421308764293),(1576,51682885427219),(1577,137454926880863),(1578,810716109090504756),(1579,15101255888),(1580,122407539720160235898421252),(1581,55528894341140),(1582,139103320850456),(1583,2150158270771006118244577152786476),(1584,77380587521270089610936344),(1585,8389492795),(1586,7382630445),(1587,855785096552554662),(1588,55531914371117),(1589,68723637919792),(1590,55528357437448),(1591,2150190453584401461496005454520324),(1592,53330475089945),(1593,105011749494816),(1594,463922444504588329),(1595,262473513614020486333089488900),(1597,1499283),(1598,53331481591816),(1599,90712930852889),(1600,1652879341253935148),(1601,126457663250599),(1602,90713736257586),(1603,33551491928950896100589612),(1604,108306593292313),(1605,17613609726801645310645872814238875652),(1606,2751758361),(1607,6752319061932744146996),(1608,69521647352044072953806944),(1609,563006585048571945),(1610,53330475032601),(1611,15101255863),(1612,1117015867655897298),(1613,68726725271643),(1614,9298285049411872227518),(1615,123315045764145496331927584),(1616,15089828501747556081668),(1617,68726724976693),(1618,131406002446487),(1619,8560329705973257527431),(1620,14647106646730057334788),(1621,8389115949),(1622,262470492037476332793191866412),(1623,26391030702085),(1624,14831853593),(1625,7181320242),(1626,1139531663682060433),(1627,2068969203979667413389927084244996),(1628,7248404551),(1629,1139536614974398628),(1630,7305658333200229924999),(1631,1139536056761974838),(1632,1783483730447704105),(1633,13429788191944442880044),(1634,71335072983970160288530573),(1635,104465954168995),(1637,108307734142983),(1638,1139537714419056815),(1639,626467786025566774630070681732),(1640,13503503106795610161193),(1641,981897982156111924),(1642,855785096552431751),(1644,1819512527802261548),(1645,1139536064815792288),(1646,981897982156128310),(1647,9298172442926566744188),(1648,262472306053458110235267227692),(1649,1139536064815734944),(1650,1035947774888738918),(1651,53330475188249),(1652,981897982156013608),(1653,8301732974134400450693),(1654,68726725247029),(1655,67623992074276),(1656,2028404387190916764624879892971526),(1657,1819512527668027438),(1658,47834259185671),(1659,140752388219055),(1660,76473782489603824013279377),(1661,140752388079727),(1662,4095654600562530762796),(1663,9445732859425439613078),(1664,30830818381368988665061396),(1665,68723637968928),(1666,68726255288356),(1667,1040457421158785193),(1668,76472675419209087388287109),(1669,6494042131851214160008),(1670,139103321833634),(1671,28412966737620186494451716),(1672,1013402283457036328),(1673,1031427681043259561),(1674,1153058958460182727),(1675,1819512527735136288),(1676,140752589406387),(1677,123160269258848),(1678,1008928925903585376),(1679,7674566190327542120583),(1680,3691372576),(1681,10847144917140509089798),(1682,10847144930335655264275),(1683,8523251547150365376681),(1684,1022421581367271590),(1685,855785096552456327),(1686,1008906931979452512),(1687,108099036849946628),(1688,76471605571119701638324386),(1689,51132458647620),(1690,1116993323036344440),(1691,75264155684703894810968198),(1692,76170886956403917052772485),(1693,8214625979663433999105997542727700),(1694,8818579617206003564698),(1695,846771848440135813),(1696,139104932823228),(1697,1153058409308160169),(1698,9335097462319832473769),(1699,9150598490336890331256),(1700,6510313489),(1701,391843406298685460),(1702,1117016417612955768),(1703,1139536065151598752),(1704,136354408792184),(1705,1153060608264356014),(1706,122602459422802),(1707,1121523315976298665),(1708,137454927200431),(1709,76170886956420411942076580),(1710,1139547610224754860),(1711,1139547610493132969),(1712,1153060606519468128),(1713,101167217885353),(1714,463924093772226582),(1715,56631425949743),(1716,123709890871443),(1717,252563948965760251819355848708),(1718,7248404528),(1719,70427603671345663134802062),(1720,16778911919),(1721,2150185501824613263864678278397958),(1722,1677901841),(1723,125358352932996),(1724,815249950523097250),(1725,43985162936337),(1726,8301845569616400818198),(1727,2150185508171584528834970257661972),(1728,1044962114592628775),(1729,1116971880478416921),(1730,9224407986827613700246),(1731,32040076422541273087885360),(1732,17614319690375608294463698737041571844),(1733,237713202851774110547277037572),(1734,454917440850173957),(1735,1135007721545826428),(1736,1135037412990746784),(1737,1040432131183337622),(1738,120960977207436),(1739,89162190343223924555874370),(1740,17614360195764928077432756408097587204),(1741,6510067729),(1742,837766848812695697),(1743,1076480171736342663),(1744,262463237929061735117369688068),(1745,65894242622850078675615876),(1746,9445872477056839319584),(1747,59378997108769),(1748,495452589698260999),(1749,122609238196278),(1750,1153060609606402210),(1751,792713258540826760),(1752,140754468593854),(1753,9445872497398072647721),(1754,851279296895164548),(1755,837764099563708551),(1756,70126220951326327857029282),(1757,139103724904610),(1758,15235514437),(1759,1040432681274671254),(1760,1040432131183337607),(1761,1153060609606852813),(1762,1004415980292866088),(1763,454896551404675113),(1764,53329065615380),(1765,54432134520902),(1766,1044962122512392367),(1767,8707854109071898083473),(1768,270245118056177705),(1769,1153048513099751631),(1770,26391030841351),(1771,8781695141208057848015),(1772,247607957310054215329660420102),(1773,1121498023382663192),(1774,17593863929873),(1775,1677885457),(1776,9150661540731338219640),(1777,1130507972356915350),(1778,9187528014426543669428),(1779,33551602663459632861003820),(1780,999919526551486614),(1781,238718270792957957),(1782,137454457053279),(1783,136904701681871),(1784,1116971880478351369),(1785,77379554490089513927573649),(1786,224857241894961),(1787,9334881263145949929634),(1788,70126220757667695589400738),(1789,70126220762173494240026786),(1790,1463728157239992364),(1791,53327991832584),(1792,29139474219027),(1793,6899906536868322492566),(1794,1139547607204110368),(1795,557139514502138155163993571461),(1796,1139547057448484960),(1797,139104932921569),(1798,68010268698602297288294545),(1799,9335097428777613656104),(1800,55617339886178502481190932),(1801,727939572700690847966047551493),(1802,32989308690452),(1803,47833252306965),(1804,1747451636101980164),(1805,137454121869490),(1806,137452779569315),(1807,1153060607593275554),(1808,91816133959767),(1809,463918594066292758),(1810,56631157809239),(1811,1035888394213449752),(1812,262473816915476624306270896153),(1813,16948995721480035981189144502956244996),(1814,9445872507301798838434),(1815,463918594066292761),(1816,9445196884334363467801),(1817,55528894177285),(1818,122601385541654),(1819,125359292514404),(1820,131398552559703),(1821,1153060608129400884),(1822,1153060608667254980),(1824,1130507972356784167),(1826,1153043563148869673),(1828,28412966742123786121822212),(1829,140754468790359),(1831,123615875086324775648419849),(1832,56631627538511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3632271c5971319 0x2182361c8fb030a 0x10c0eb86ff0d3a 0x15a42b5898c9187) (w 0x6f44ae48c39186 0x14d42f78980935f 0xd5c3b7835b067e 0xd5e43084b31186)) (q (w 0x18bc2cb84191211 0x1f143c7833f0bde 0x12dc25a83570ef2 0x17ec38a88610966) (w 0xd9441d435b8dfe 0x15dc51c851502ee 0x32d241dc5070c2e 0x2f945ec86df095e))) (q (q (w 0x1de443084b30bde 0x20cc1ab86ff0e36 0x1c0ab804306b6 0x10e38a8706800f) (w 0xd5e1eb83d30a49 0x1fb42e9435b884a 0x17bc6dc831f0516 0x1d3c47b87428dff)) (q (w 0x230e1bf88c08fdb 0x2152484c1610db5 0x15f40c08c6f0fbe 0x324443e85070aee) (w 0x1ec43d987870f5e 0xca20c0c7610e96 0x774198832f00ca 0x6bc61a8c3716a6)))) (q (q (q (w 0x215600387028fbf 0x5dc19f8d290a51 0xbac0f181a706ca 0x215403688a71186) (w 0x1d840c087df0eea 0x17bc3a5826b0f66 0x17542b080070f62 0x10b462987d68303)) (q (w 0x1dd42cb828913fe 0x14343d78873133a 0x14b243ec5ef0f62 0xd940bb844d0c1a) (w 0x1b4461847b03c6 0x9ac0c0887d10aa 0x113c3d887ff0e96 0x6062ea8561000e))) (q (q (w 0x18362fd8e311a21 0x1bda43ec16109fd 0x165c3c28b770fda 0x128c389874d133a) (w 0x36cc37c47ed8302 0x31524c0c4a30e0a 0x192c34a836d02fe 0x7840f181b10056)) (q (w 0x230c45683c904d6 0xdfc717806d110a 0x260400385fb0532 0x1fb641881810fda) (w 0x1be413587df18b9 0x18323efc6f713a2 0x5f4623460d86fe 0x229c0f18c550362))))) (q (q (q (q (w 0x230c45683c904d6 0x183414c8e2f00da 0x1c2fd837f110a 0x6043f687df0a1e) (w 0x6c60c086331062 0xd4420481511701 0x20742bb830b1116 0x9ac2518bab0c66)) (q (w 0x6060c081b10e9e 0x6c63198e1f1685 0x237a306c5c10f69 0x35c468e47df886a) (w 0x1fb62f7872b0612 0x38c24c0c0eb05b5 0x57c6a74b438f3e 0x165c7134b778946))) (q (q (w 0x128c31984cd1c5a 0x2e0642a86f50e0a 0x225c69688351bed 0x34c241ac72b05ba) (w 0x20d639588350676 0xe8a53dc06314f5 0x32c3234bdf8052 0x307c1508cd90192)) (q (w 0x1ea4714827d068a 0x10c406a8bca9833 0x20141c38bfe9797 0xbdc17a4bff9282) (w 0x1a2434d8333085e 0x117a004c0090c82 0x2217ac0d9070e 0x134c5e58c0f078e)))) (q (q (q (w 0x1ecc3c3862109b6 0x10c45194009865a 0xcce1908bfe85ef 0x141c3da87870012) (w 0x32c6b940098eea 0xbdc00486898d86 0x141c3da8e5105ea 0x263c387b31832)) (q (w 0x1b0e14080c91a75 0x19bc361868917fd 0x25044028387036e 0x220dbc5070f6a) (w 0x165c47a862f0966 0x1ecc3c38c19036e 0x20ea004c32d0bde 0x6de3b084af064e))) (q (q (w 0x1c2f781d70012 0x1c5b981b68013 0x33e44d7886c836f 0xd2c1a6825702a2) (w 0x2ffc323859719e6 0x1ecc3c381d705ee 0x1dd452386e70e56 0xdfc442882e8cdf)) (q (w 0x1dd43c383328d13 0xbcc24082008667 0x30460f85c50542 0x10c406a82810192) (w 0x17ec33784b30666 0x17bc3d9850703ae 0x12cc19042019c66 0xc00082f517fe)))))) (q (q (q (q (q (w 0x17bc3c381d70402 0x21b44f442018eea 0x80411b825f0b36 0x17bc0db872b095e) (w 0x20d43b04201800e 0x240db87750402 0x2e045bb80070bde 0x26f465f40098302)) (q (w 0x1c3d784a30c66 0x8c42c983dd1c76 0x128c5d58633103a 0x2e0400380090f5e) (w 0x6de1b683a28013 0x213414f802710e1 0x128c40e830b04fa 0x1624630862a8403))) (q (q (w 0xbce2f78bab0c66 0x80417983370df5 0x21545d5858b0dea 0xae429d42018012) (w 0x21f44c742f3925a 0x18b42cb85af0812 0x15dc4ef8341099a 0x128c5d586331016)) (q (w 0x80442a86f90dea 0x1114209886a8403 0x10b421783f314ba 0x2bf43f4847b125a) (w 0x1e1c2ea844f06fe 0x1c25780db0f66 0x57419f896885eb 0x16fc37387d70122)))) (q (q (q (w 0x24b44c68b8f01a2 0x7a4431433386fe 0x9543f685cf03d6 0x274407891105b6) (w 0x165c19f83091a5a 0x240436781c10666 0x1754227847b0226 0x17bc17a87750e56)) (q (w 0x362a0f4c007095e 0x24b4065842f07e6 0x1ea428e88ef0fd2 0x22141bf80db092e) (w 0x237c2d18cdc85eb 0x34340d884cd1c5a 0x162453986330e36 0x3762184c4a31756))) (q (q (w 0x19b4515433384fe 0x12e420986ad074a 0x16fc217853914ba 0x12061bf87e915fa) (w 0x7a400382f50611 0x2600481810402 0x18fc1b480630745 0xfcc25c8a5d0d52)) (q (w 0x24b422f842f0ad2 0x36c3d488ef0ede 0x7a6442837f056e 0x15a42cd85990901) (w 0xdfc57e892d06b2 0x3154419882885eb 0x2400385fb03d2 0x1ec2004c2010302))))) (q (q (q (q (w 0x606003800916ee 0x3392100c15f19b5 0x237c31684ff07f2 0x6c42668e1f02be) (w 0x2eac2c486330e66 0x243d884a30302 0xba45904009800e 0x2eba0c0c5d5056e)) (q (w 0x1d2c4d086e702ba 0x21544868327146a 0x6c600380090baa 0x220fdc1fb08bd) (w 0x25c430b43098e2a 0x12bc2ea844f0bde 0x6c60d88309064e 0xd6630b89b50565))) (q (q (w 0x185a1b4caf91b25 0x26021acc35907ba 0x5bc53543f3839a 0xc9c25182008903) (w 0x319a0d8c3090362 0x112a100c1c305ba 0x148c159449786de 0x1f74291844c8a3b)) (q (w 0x1724257832714d6 0x6043ba82890c16 0x142c2ea844f08f6 0xc243ff80090362) (w 0x1bfc293460b800e 0x351418481951a0e 0x1cac305866d8aae 0x240d8850b000e)))) (q (q (q (w 0x6060c08308800f 0xda2305c19f189d 0x1b321b4c7430512 0xc9c184466f9b82) (w 0x151c53383608d5b 0x17cc19a888f15f2 0x1d0c1b482890426 0xcd600481b10a16)) (q (w 0x19a431f80bb0cdd 0x1bec29782370376 0x15dc28f89be8377 0x6ec10985f30c2e) (w 0x774032805f034e 0x1bec135828903c6 0x5dc25180090a16 0x66c0cf83350532))) (q (q (w 0xcd464683090362 0x28640bb819b033e 0xc242ea81810d5a 0x175424081b1000e) (w 0x142c33681818612 0x38720ddc0090362 0x32ec0dd85ef0e7a 0x604184850b032a)) (q (w 0x1e00481b1000e 0x1f043aa88730f91 0x12bc71e4009800e 0x146451c83650aee) (w 0x20f20c0c17f0a0e 0x2415b82e50abe 0x55c20c8da48013 0x6ee37b87430363))))))) (q (q (q (q (q (q (w 0x1c3868bcf136d 0x6c40c087048613 0x6ec184883d05ca 0x23346e441818bde) (w 0x6043a787070363 0x1c920c0c0090abe 0x1c0c087b7095e 0x6ee318870c8303)) (q (w 0x6ec31888ab0ea9 0x6ee0c0800706fe 0x1c0dd86310f91 0x18c43db41bb8302) (w 0x60600381810376 0x1d843ac81571c09 0x240c0876b0df2 0x382c3864009800e))) (q (q (w 0x60600480070abe 0x1dfa0ddc4dd1c1d 0x22640038e2f14e6 0x157c31980070376) (w 0x382a0c0c0090302 0x1c0c087c90abe 0x1c32004c8310012 0x1edc3aa8419115a)) (q (w 0x24318800706fe 0x1f2431880088303 0x220c0c0070302 0x222a004c1810c66) (w 0x106419387dd0aee 0x1d542f780070f6e 0x6060048715000e 0x2dd20ddc1570205)))) (q (q (q (w 0xcd6036830982ae 0x106413589f11365 0x12060368b7486d3 0x18c4004ce4b0011) (w 0xd620c0c1810a33 0x20ac22685c90ba2 0x12bc59083270bb6 0x604319800886b3)) (q (w 0x19cc186829e8013 0x6e45fd8669030a 0x26ac15e80df183e 0x16920c0c27d10ce) (w 0x11c4127854907fe 0x18ac31685c91bc6 0x152620c89fc8373 0x4400b801b1549))) (q (q (w 0x111c1ed84cf08da 0x1a5c34c843308ea 0x12745a88a808be7 0x112422383db06ea) (w 0x16c2336c43308ea 0x3bc40a466f84d6 0x15ac2b485348d5b 0x159c44187d08ad7)) (q (w 0x147c4da46c38ada 0x25f4473881704f2 0x15b444142798726 0x11cc23443938ace) (w 0x1bfe5be87b28adb 0x119623184650d59 0x1194392c4330ad9 0x1ecc37f877b098a))))) (q (q (q (q (w 0x1812232c7a70a92 0x6a464546ff987a 0x1fb62bb88828e7b 0x372a3ffc4cb1c19) (w 0xafa1f5cad307d6 0x324065873d01ae 0x2a741d2480b84fa 0x344080481d8206)) (q (w 0x5cc0ba85d29053 0x15602a82da905f 0x1b6229ec53d0a19 0x1b66285855302e2) (w 0x1092419c4c31689 0x12743ef483587f2 0xe5e23183968fbf 0x20ee2c08579180d))) (q (q (w 0x2156081802101fd 0x6d60da83871215 0xeca130c2611545 0x19f45c684b7082e) (w 0xd3c18b830f04ba 0x19da12ecb11069a 0x185a1c3cb15145e 0x15542a546178bde)) (q (w 0xc646e848638a16 0x21c67248d0e90d7 0x14e243ec48d0765 0x2914081803d007e) (w 0x2336513834e9133 0x40c141803d17f9 0x233415e82c110aa 0xd8423448df81a6)))) (q (q (q (w 0x10741e748e786be 0x19f43608304879f 0x105620a89c6860b 0x30f2360c5550a51) (w 0x117a486c5eb0bd2 0x14b24b4c92d139e 0xa840bb85bd0fda 0x1d22296c315054a)) (q (w 0x1c3af47ed9382 0x263e219882e92e3 0x1ac24d0c6311aa5 0x17bc4c749af84d6) (w 0x5c400a816c931f 0x11fc22c49b582ea 0xf3469949b7885e 0x1ad42c28cac937b))) (q (q (w 0x6412c87130aae 0x1c843418015001e 0x16b434542598e6e 0x155c39745ad8af2) (w 0x2e5c2d787130af2 0xdbc2fa8e1c937f 0x16c42bb852b0f1a 0x642ab86b104d6)) (q (w 0x5d40b78015001e 0x2fbc2f48258938f 0x1ad42bc894f0b62 0x26fc209840d138e) (w 0x5400780190b3e 0x9ac57042598b2e 0x271e2458608937f 0x129409349cf889a)))))) (q (q (q (q (q (w 0x5d40b7852693bf 0x14a41b7859493d3 0x144c4e749f193d2 0x1a7425d451386ca) (w 0x16941f386810d52 0x1c4c1e885570d8e 0x218423f8b970b5e 0x540078019135a)) (q (w 0x165c39b87210412 0x1a0620c86f502ae 0x1cfc4d08a4d102d 0x55c10485af0af2) (w 0x6435a86f50832 0xed42c98015001e 0x8142ad85590b4a 0x10645cb87130412))) (q (q (w 0x4544f845938b2e 0x5d40b782050ab6 0x18e42f7862e8d3b 0x12cc2cb88178c5a) (w 0x263c35c49cf865a 0x3c4f8c007131f 0x2082515c0150032 0x14ac19783650aca)) (q (w 0x18b439789e90d02 0x28ac39f86390af2 0x99c12f857707a2 0xcb44e78c0d0b5e) (w 0x1cdc390817502de 0x11fc259841909ba 0x1bd44d6815710c2 0x5400c800f0f36)))) (q (q (q (w 0x273e50088208d03 0x1c84681848f0c02 0x11fc0ab834d0e6e 0x1bd4638825f04ce) (w 0x27a44f8873e93d3 0x3c00c8861135a 0x1bd40ab8419002a 0x26be4d78c0c93d3)) (q (w 0x36c4da8afd0d8d 0x20bc35d842d0b26 0x17bc31881151436 0x540078019089e) (w 0x1cec4c784b30dea 0x54007801913d2 0xde445586b08b27 0x642a685530ab2))) (q (q (w 0x5d40b88015001e 0x15644d7482f8dea 0x263e00a800f0032 0x55c20c859309d1) (w 0x227c37a45938dea 0x1ac22c9c5930e7e 0xb8c39389af9c5e 0x233c4c88a8b0d76)) (q (w 0x122c0b785930e2e 0x3c37a8157112a 0x27a439d80150032 0x226c2198bd48b27) (w 0x20bc2cb898f136a 0x27a439d85930e66 0x226a2c9c17502e6 0x5d40b980c317aa))))) (q (q (q (q (w 0x2704358482f8866 0x3c00c85590aaa 0x1ccc41786f5002a 0x20be2c98681089e) (w 0x155435889f30d69 0x1ccc41789b51a6e 0x5c400a800f0032 0x164c34086f502ea)) (q (w 0xb8c4d786ba905f 0x54007801905be 0x5bc0b987170562 0x359445b498f8dea) (w 0x1c8419880db1622 0x55c4c78b130e6e 0x1a044d0873f0dea 0x20bc2978593065a))) (q (q (w 0xb8466342098412 0x22ac38982090d76 0x54007801906fe 0x164c340832d0dea) (w 0xddc2244209905e 0xe9403687130d3a 0x11a41da837907fe 0x11d421984d91876)) (q (w 0x82435c86f50832 0x1a0400a8019001e 0x826417852f0b26 0x2922234c7930aa5) (w 0x2a822c9c0fb12da 0x10f439a4681891a 0x2d6a0c2c0cb030a 0x36c4b4443d8aaa)))) (q (q (q (w 0x179c4a7469d86fe 0x11e42528b6c8e6b 0x824395882f8c6a 0x25b62528824916f) (w 0x154a4c7c2090e56 0xde439989b504b2 0x5c44778afd04b3 0x1c9c35d80db02ea)) (q (w 0x1cce00c8015001e 0x33642bf869f0921 0x2b6415e88b50c0a 0x1ccc2e185bb085e) (w 0xc2c39b86bb01b6 0x1cfc0b781730566 0x1e6c4c78727000e 0x3c00c86f5116e))) (q (q (w 0x2872399c209002a 0x10b4218844b1996 0x2bf412c845c8e6f 0x1b40808caf0e6e) (w 0xd2c19682db01a2 0x1ccc16e86b104d6 0xa5c390817502e2 0xacc1858991094a)) (q (w 0x1c39f816f02e6 0x22dc3cd898f0e4e 0x5400780190dea 0xf120b7c2090e56) (w 0x12944208127010e 0x2dcc19687df02be 0x5422786bb01e6 0x1b1a0bac00f0032)))))))) (q (q (q (q (q (q (q (w 0x10846b789b505ea 0x4dc0eb87df078a 0x331c16d82eb01a2 0x48c15b844f02e6) (w 0x12940b18127010e 0x247400e817502e2 0x83c102832b062a 0x1b4437a82090e56)) (q (w 0x1e6c003873f02de 0x5400c800f116e 0x247400e8175067e 0x83c102832b062a) (w 0x1b44003873f0dea 0x3c45b879b02de 0x82439580150032 0x744c786b8803b))) (q (q (w 0x7600c800f002a 0x15b20b7c0ef12e9 0x131c00e836106be 0x741ae8a4882e7) (w 0x303c36689ad0916 0xf0c1db83bd02e6 0xd7c4f24173803a 0x156458b417586c2)) (q (w 0x8264058cc0840b 0x1112107c4750891 0x21408f425988e6 0xc640c18cee85eb) (w 0x22044d643c59092 0x15b62ad8878898f 0xd741b084c70d99 0x2c2c60744c7803a)))) (q (q (q (w 0xedc1de82e3098e 0x1122263c01d0786 0xd741b0872188f2 0xc2435d4733803a) (w 0x1b3426386b100da 0x1ccc607817314da 0x741e183b7077a 0x25ec36c81a28613)) (q (w 0x233c31e88e30416 0xd7c184828905be 0x1b1a105c01d098e 0x303c20c820b1612) (w 0x29b4366806d0e66 0xf0c1db83bd02e6 0x82e26386b1003a 0x8cc295822b1289))) (q (q (w 0x131e48286cc8613 0x34dc35d81a704fa 0xef40b98a6d040a 0xedc10586d10786) (w 0x203a39bc363003a 0x36c35d82e11c42 0x2bf459f80d10d8e 0x5cc53687370d8e)) (q (w 0x15b435a83c3077a 0x741ae83b70bf6 0x3554554473786c6 0x1c5436385ef0c62) (w 0xef40b98a6d0416 0x1adc00e83c3076e 0x11e45d347378e6e 0x1746c4473f981e))))) (q (q (q (q (w 0x10c425b8c250c82 0x14541b58367085e 0x10642bc87e90b7e 0x114e22984e88a2b) (w 0x1abc36681570a2a 0x10640b98a6d06a6 0x15b435a8721181e 0xd8439b86b706c6)) (q (w 0xf0c1db83bd06ba 0x69c2634353803a 0x1b1c1028d370d76 0x5cc536836306a6) (w 0x741e183b7077a 0x1fa2102c7370b86 0x1b34259815708a6 0x10642f786311552))) (q (q (w 0x81438a86c70e6e 0xef40b98a6d0416 0x1cfc00e83c3076e 0xef41ae83c3040a) (w 0x81600e8361076e 0xd74225848b1361 0x1b440bf801d06c2 0x15e410286b10416)) (q (w 0xdfc45586cc86a7 0x21e4263c5550d8e 0xd8c2fd835313da 0x29b43998c0f06ba) (w 0xedc10286b102e6 0xd4e00e83c3077a 0x1adc00484c7199d 0x1ac43998c0f06a6)))) (q (q (q (w 0xd741b1820b040a 0xedc1de817314da 0x1112102c01d0786 0xd74607847b1962) (w 0xedc1de817306c2 0x1b34102801d0786 0x82e26e81e8840b 0x741b0835d1485)) (q (w 0x70c2b14205840a 0x11621a9c5530a96 0x13921b1c42f1936 0x369a1dec419096a) (w 0x16ec22e43c38bfe 0x174c243801a898f 0x2862243c50b0712 0xa1c0cf860b1722))) (q (q (w 0x10dc18342878a16 0x17d470d45159732 0x18fe064863e8adb 0x1dbc4d58b731439) (w 0x1ed456146af856e 0x148422446b78a0e 0x1b1e15a852187b6 0x3142390c15910a5)) (q (w 0x3802399cd251b2e 0x1a2239bc0c902fe 0x211a344c06300ba 0xdec341473f80e2) (w 0x211e24784ea8f6b 0x1132429c26b1819 0xfec0574881806a 0xc5442e43fb8172)))))) (q (q (q (q (q (w 0x24162688b9c916f 0x117a4a2c26b18d5 0x3245fd498f896e 0x10cc01a820e9323) (w 0xffc201846e841f 0x11be2e580c68807 0x26be02e80410205 0x424f2c06d1039)) (q (w 0x24f24f4c4ad093a 0x1254008493d8712 0x2a4c40e49f18942 0xd421cdc39b0732) (w 0x23ca10dc2230436 0xc4439e422380ba 0x274c69280ce91e7 0x19a469180011896))) (q (q (w 0xafc66c86730caa 0x36c15e8331065e 0x48417e81268003 0xbf61e4836c819f) (w 0x1e321b6c50b0d81 0x127422343c989a2 0x1b062dc8b648ce7 0x280610c82170549)) (q (w 0xb2628582c910c5 0x286e5d28adf0f71 0x11de23b85c90d59 0x11dc31582cb0d2d) (w 0x11de26286350e62 0x36c33a895f08bd 0x1a5e1b78b588ceb 0x1ab6211842119a5)))) (q (q (q (w 0x334a4afc6351ba5 0x15e42d74a2b8942 0x36c3cf89689467 0x1db431885ef0df2) (w 0x1c543b24a358a5e 0x111251ac76d146a 0x133c3c68cd30956 0x1db43188b4d1b62)) (q (w 0x11b2522c43308ea 0x11dc1658761115e 0x29143a086f905ca 0x226c21984750ab6) (w 0x22be3b686311372 0xc045a380e70529 0x12ac24d85d319a6 0xb942ac84470a1a))) (q (q (w 0x18c44dc889b0bde 0x22bc21984750eda 0x174c29e846c852b 0x17bc14a82c50596) (w 0x1db431889b91136 0xa56457843308ea 0x133c66984ab088d 0x10cc14a8b4d1b62)) (q (w 0xa563b6863108ea 0x34406d88910eb1 0x1be438a879f08be 0x12cc30c87850a32) (w 0x18c438b8b4d1b62 0xb1614a875f0eda 0x452165c7171c3d 0xb2c30c84db1c72))))) (q (q (q (q (w 0x1d7c31887150eca 0xb143b1876d052a 0xb1619f8758822b 0xa5614a8a350ebd) (w 0x18c430c833f1b61 0x2d346d8891a8597 0x200c3c28589066e 0x45414a87590596)) (q (w 0x1db431887170baa 0xa561858922822b 0x239a165c4750ebd 0x11b638e80ed01ce) (w 0x78224dcbfb05e1 0x12f4356451984d2 0x28aa29ec4fd0a06 0x58c29e84991066))) (q (q (w 0x18663cb81148a7b 0x1d8c30c853d0db9 0x156c23b82e48a7b 0x1cf223bc53d0bbe) (w 0x98c2db453d8506 0x1c7620c85ae8c33 0x1344088846f0911 0x44621984430f1a)) (q (w 0x1112237c4330ce5 0x334c3c68803895a 0x10cc5a8843308de 0x26cc0ab839a88df) (w 0x10cc3a088ab00da 0x11bc37c84730ec2 0x31606284888737 0xa4c1e385f919a5)))) (q (q (q (w 0x153434782070d16 0x18c02e85970c76 0x143c3ad83a50b5e 0x6441bc80bb0832) (w 0x4442928577170a 0x39c21984710712 0x1be4239876109b2 0x11bc61189730da2)) (q (w 0x4461cd85570a16 0x81e21c8b930729 0x1902149c0ef08e1 0x1d821cdc06300ba) (w 0x19a46914439935a 0x13aa237c2bf057a 0x34f431745f982ae 0x20ce04881468cd3))) (q (q (w 0x122c20485f90df1 0x224425287609123 0xb1606d82c49123 0x2afa12ec15704b9) (w 0x16dc01583b304ce 0x28f45628aeb1562 0x226e28385791472 0x5ba457c30b11c9)) (q (w 0x224427e416f82ba 0x3a416b44fd8a02 0x2a4c23542d78522 0x61e63481868a03) (w 0x224621980ed153d 0x365246ec49d11b9 0x8641a748e7893a 0x1fc60aa87f09237))))))) (q (q (q (q (q (q (w 0x2d24dcc3711491 0x1e4c3174a358122 0x29161ba8a48947b 0x21ba523c21911bd) (w 0x17bc3158bb504a2 0x29045258564949b 0x113c3b3875b10c2 0x1d840ab83c70916)) (q (w 0x1c5c3b68a4d0c66 0x292e26c848b0df2 0x1d8c08882531b5d 0x165c6ce85af0af2) (w 0x1c5c315862d0bee 0x21c036874100b2 0x106440e80690dba 0x1be40ab843309b2))) (q (q (w 0x97c4e74a679496 0xd3c6818cab0c02 0x2184533832d19ce 0x18e40ab848d0832) (w 0xf1c3b3875b0ec2 0x209437c8a4b0bf6 0x189a4e7c48b1516 0x1d8431c84190f26)) (q (w 0x2de23c9c5fb0af2 0x13642198a4b81da 0x1e4c684876c94cf 0x2ec0b98a450ec6) (w 0x1d6c06880ff143a 0x1b7402e806300b2 0x2074036874100d2 0x299c0ab84330832)))) (q (q (q (w 0x273c3ef8cd30ec2 0x1be424584d91516 0x27842fd86388f27 0xde41ff89bd0c4e) (w 0x218423f879308e2 0x1d9c3ad876102ae 0x136454586f90866 0x1f7c66983e70916)) (q (w 0x3446be4793939e 0x11cc40a87251226 0x10cc3ef8cd30f26 0x122c26c86f9139e) (w 0x55c40388608f27 0x1d841f3848f091a 0x17bc4128cd30eda 0x1d9c3ad87930bea))) (q (q (w 0x273c37c848b089e 0x20561cd869a8f27 0x11da412c4951455 0x225223bc7310c6a) (w 0x1d84398c1570f26 0x1be43b5847508ee 0x1186230862e88ef 0xfaa31fc0cb0c7d)) (q (w 0x89c40443e987d2 0x16f443542f985f2 0x8c32c43eb916a 0xf92404c8fb0196) (w 0xd8c60d4913998a 0x23e41fe8a94939f 0xdc404183e49457 0x14660d785188107))))) (q (q (q (q (w 0x1932533c0070f39 0x193614482af059a 0x2524535c25105b5 0x3a447c49498392) (w 0x153416d83ff152b 0x174c18180130a9e 0x19342858289086e 0x10dc2e9830705fe)) (q (w 0xaca181c2890a16 0x19360cd85270462 0xa2428581c90426 0x2522550c3030032) (w 0xffc3268213152a 0xc0c550854f0a9a 0xa2428580130032 0x14a4465835c8607))) (q (q (w 0x25260cf820486bb 0x193419b435d86ba 0x7342a7805305b6 0xc0c144850b06ba) (w 0xc0c1ae464d936a 0x329a181c01d0a16 0x19341818a95871e 0x163419b43038a16)) (q (w 0x2a865c8852a8c9b 0x19fc650842f08b9 0x104c206868f0d2a 0x3114456802b05fa) (w 0x2a82551c26b1182 0xd7a550c2ab064e 0xcdc16d805301ca 0x2a96144819f0336)))) (q (q (q (w 0x3941af83751541 0xb6c02988f9076a 0xa24285833b05a6 0x235c181801d0a86) (w 0x2a941594aa1803a 0xc0c00e85430512 0x2a942954aa19542 0x12141f08010954b)) (q (w 0x2a92242ca450c16 0xb6c243836f0c9a 0x12141af80e91732 0xe3c1c484330ba6) (w 0xa2428585431542 0xaca1afc303003a 0x29aa242c19b064a 0xa2410986d90392))) (q (q (w 0xaca243c35f003a 0x121c2a1c19b0646 0x39428582890a2a 0x14562fb8be6890f) (w 0x14522a1c2890a85 0xa242e9835f003a 0x2524159464d8a16 0x15040e686d905fe)) (q (w 0xd7c18185430c9a 0x142c14485d3090e 0x7449d86d88a83 0xc74159454386be) (w 0x1b660cd8bb88c9b 0x74144833707e5 0x24ee285836f0db2 0x24ec1b0819f0c99)))))) (q (q (q (q (q (w 0x7414485410a86 0x142c1b786d9090e 0x167c2b680168a83 0xd7c0e685530adb) (w 0xd7e28582890a82 0xacc2c5831f0a85 0x8140cf860b050e 0xa24285854106be)) (q (w 0xa1e24383030aaa 0x13dc5d1833f1a31 0xb62181c4a107ca 0x10cc238862505d6) (w 0x154c49b830308f6 0x142c2958bb3039a 0x5c3c68a23050e 0xfca181c20501d6))) (q (q (w 0x16341098337051e 0x142c2a985a10606 0x741028017039a 0xc7e3c685248607) (w 0x37340c88e030425 0x203a1afc557170a 0xa1c3c6835f05d6 0x7423c81cd00a6)) (q (w 0x2bd2243c2050606 0x206c3c6836d1672 0xe3c143848708f6 0xc0e102830300a6) (w 0x121e31784f10c51 0x2bd2278c5d11005 0x250c19b82eb0b1a 0xa1c3c684f105b6)))) (q (q (q (w 0xc0c00b81cd003a 0xd7a2a0c20500a6 0x7402985410f1a 0x2cea1afc205039a) (w 0xdb22a0c1cd071a 0x142c3c6831f16d6 0xf7c57a45438aaa 0xa24175458b87c6)) (q (w 0x33a2305c2db05b2 0x17e224ac4950942 0x280c3b64625873a 0x17dc6dc464d8ec6) (w 0x155416446d98b8e 0x200e2e18cf48593 0x11741bc839908d1 0x146c28b85bf0a0a))) (q (q (w 0x215402286ae8733 0x36c4ee8d4b0582 0x139c2b884e888d3 0x348c15f451b97e6) (w 0x18cc5264571857a 0x16e45aa862e8d5f 0x14144a8493b8bce 0x2526085814a9287)) (q (w 0x346a4a8c55712e5 0x14c1cb4973899a 0x21060b08840872f 0x2372264c4c912bd) (w 0x18c413c48dd886a 0xc162b3830484f3 0x33fa28ac5c70a29 0x5744ba495f803a))))) (q (q (q (q (w 0x263e1bd898e92eb 0x1a22466c3311199 0x28241c3468980da 0x7ee5b881fa870f) (w 0x33a1e7c1d7079d 0x2faa119c1f90466 0x7419b4a6b862e 0x4c005835e9543)) (q (w 0xed42858a230da6 0xebc2a64aa58772 0x4410243af8c5a 0x2afe08681091563) (w 0x2b0e2f4847f0c0d 0x33c093822b006d 0x772569c3d507a6 0x13145af4a299452))) (q (q (w 0x2c261718b9495bf 0xdd458bcbf10a51 0x21b43ee4b39832e 0x47c17c814a9677) (w 0x1c3ab4b458212 0x8fc121853a969b 0xe9417e83a296ab 0x14e4720891096b3)) (q (w 0x18e43164b658b2e 0x2db625680ce96d7 0x2a2a5bac07f1c0d 0xb7c4464b79894a) (w 0x155c28582c29703 0x7f419788de8587 0x28ac5f341fd83fe 0x17d4086866883ff)))) (q (q (q (w 0x17d4269862a8cd3 0x1da601d87689457 0x2daa577c5d115dd 0x12bc5244b858b2e) (w 0x118657384609727 0x2e6607f8e4f0209 0x211e1d989c5108d 0x271664f84b7096a)) (q (w 0xda61b4806d0df1 0x1d8421984730e31 0x1dac4b8850f06d2 0x113238cc76d022a) (w 0x129439283791912 0x10e437c8473098a 0x145a5cec7930df2 0x16e42f482430fa6))) (q (q (w 0xfb45f7894f0696 0x222c214826b15c2 0x298c2a847d38af2 0x7822a8c379073a) (w 0x204c12086c1073e 0x15441b18c1b1042 0x1f4c18783170ac6 0x165c1f684290832)) (q (w 0x2e743af8ae11116 0x75c287875b0ece 0x9ac38c87650af2 0x20bc3b043638baa) (w 0xd8e1b1876b06d2 0x1e4c3af80d50fd1 0x229c4dd8c9b1026 0x1d6c64385e90ece))))))))) (q (q (q (q (q (q (q (q (w 0x9ac2838a61158a 0x1c642bc83630df2 0x1d6c3b387d286d3 0xda4570439f8e32) (w 0x1b4636839f061e 0xda638c86f904d6 0xb14081815116fd 0x10a41d3439f8c5a)) (q (w 0xdec52843ed86ce 0x154612f8c708853 0x340c655867d1389 0x1d6c08a855102ae) (w 0x241c15e46c18ece 0x1f4e1b8844c8e33 0x2bfa483c55916b5 0x57c27e497b92f6))) (q (q (w 0x13f623c8635099a 0x11da528c5d915b9 0x1ca441044778baa 0xcc44d6848f14c3) (w 0x255c2fc4a63865e 0x1d8456ec3650832 0x2c1c3b24ae189fa 0x4545fa8c030ec6)) (q (w 0x29c43a04b9d95c2 0x1d8420c8ae1173a 0x55c5314a7189fa 0x36c4c78b1114c7) (w 0x29c43ac8ae18d82 0x55c08a875b0ece 0x11dc3af84fd0ec2 0x2e762e089ea94e3)))) (q (q (q (w 0x206a538ca710df1 0x2e963ac865f8cbe 0x4543ad876715c1 0x2b8627e876102ae) (w 0x1d045c483630ec5 0x1be43b08ae1174a 0xd8e27e875f0a5e 0x206e40d84631445)) (q (w 0xd8e538847506c5 0x1d64170833f1a4d 0x1d0423b875f15c2 0x1d8c2e786f906d2) (w 0x2a621b1c3630a16 0x199c28388c314f6 0x1d9c53f85830766 0x55c09d85070eb6))) (q (q (w 0x160e27e8761022a 0x40a53fc4b709cd 0x32844428a998736 0xdac53f83b30d36) (w 0x1d9c09d858306ce 0x13f43b081570eb6 0x160e26f83a48277 0x221453fcac10c95)) (q (w 0x1d9c24783b302ae 0x1d8409d848d0eb6 0x4ee53d811509fa 0x4ec543c4b7150d) (w 0x55c23b875f0f3e 0x1d8c27e87610df2 0x1b4209dc3630eca 0x34ac2458c7b1672))))) (q (q (q (q (w 0x10643a085f90ab6 0x11de3ac84fd0ec2 0x11da570ccaf14a5 0x1d844558759067e) (w 0x298c360447789fa 0x12dc3b384770d83 0x1d840ab8861096a 0x11de3ad811509fa)) (q (w 0x11dc17086c10eb1 0x12dc25a88ab0e82 0x4543ad876710c2 0x1be427e876102ae) (w 0xb2c09d83630f3e 0x70c407411594e2 0x1d4017819c8277 0x7c45cf82730452))) (q (q (w 0x155c0298dfb0322 0x1b7203ac1c31446 0x1cc0cec6f91aea 0x6720f8c13b01a2) (w 0x3440e181ef04e6 0x7c4647419d8276 0x11e09d819d008e 0x25c41cc85790ed9)) (q (w 0x67608a876b0ebe 0x67416b80f102e5 0x11c0bb818f01a2 0x4ec03a87630386) (w 0x119c31740478e2e 0xa3c1098be70b42 0xcdc69385cb0b9e 0x4ec0e18717008e)))) (q (q (q (w 0x1d60728ba2808f 0x90c177822114dd 0x2e3c48e80a7069e 0x1074034826f02a6) (w 0x1e4c5be84388277 0x8744a941738df2 0x99c2be83510b6e 0x5ce077817283e3)) (q (w 0x1b746ce819103e5 0x15b45c7828f1bf2 0x2a9436985970092 0x1c5c2858c050aae) (w 0x25fa110c1c302e6 0x13c2d781f30812 0x1b4c3b885970092 0x9cc0e185cf0fd6))) (q (q (w 0xb140bb819c8597 0x14c02482db03e6 0x9cc3af86d30ee2 0x1d9c09d86dd0596) (w 0x1be411087630af2 0x1dac4b8876d056e 0xb5e0e18173022a 0x7cc03880750da1)) (q (w 0xb5c282851702ee 0x15e456a82730596 0x70c0b989710eda 0x8843b1813b0dba) (w 0x4543b582b70df2 0x103452e40758ece 0x326c52f8a3d09ba 0x19341b581fb0966)))))) (q (q (q (q (q (w 0x4543ad8767158a 0xb2e3b687630af2 0xb2c2df8505084d 0xcdc6fc82db01a2) (w 0x25c438b80750db2 0x1dac0e181730ebe 0x306a03ac221022a 0x165c52f821109ba)) (q (w 0x15941bc83530a2a 0x116c22e847f0966 0x16e42df85111026 0x26c47c42d7866e) (w 0x228429f805304aa 0x141416b409b8a2a 0x3440ce809b0596 0x1db43af875b05b6))) (q (q (w 0x1b740e1817312e2 0x1be411087630276 0x1d9c08a876b056e 0xcdc023807503d6) (w 0x168412a409b8e2e 0xa3c0ff82130126 0xcdc04d85cb0b9e 0x1b740e181730e2e)) (q (w 0x1d9c15b86f90276 0x24e023807503d6 0x11f4669808911c1 0x1034209825f1042) (w 0x167c2d785b10812 0x8543ad87670b2e 0x18a426686388113 0x7b404980890c5e)))) (q (q (q (w 0x1b74631807503d6 0x1d8c2bc87670276 0x1dac4b8876d0442 0x11c37c8173022a) (w 0x1004059409b856e 0x14c47c808507ea 0x22404d8de303ce 0x1d40f581ed0126)) (q (w 0x1d9c09d86dd18c6 0x1db411087630af2 0x5cc08a876b12e2 0xadc02386f90386) (w 0xda43a04047867e 0x2ee46694075808e 0x228444740898f1a 0x174404480938426))) (q (q (w 0xb4c3ef85a10b3e 0xde40d381770aa6 0x1c5c55188a7188a 0xbac285875b0ece) (w 0x1d0413580750ec6 0x45437c80470ebe 0x4441b4876280eb 0xcfc03a80470e82)) (q (w 0x1be4398875e808f 0x3092044c76100eb 0x106424783a50736 0xdfc442876d135a) (w 0x55c4308089000e 0x1d6c3b387610df2 0x11c3b281150ed6 0x174207868a8137))))) (q (q (q (q (w 0x1d9c1d2889b00c6 0x11fc52e41118eb6 0x4ec1f481108277 0x13743ad8767110a) (w 0x25c43b6847f0136 0x1e4c3af837f137a 0x11c3b281150ed6 0x27ec4ba41118df2)) (q (w 0x2a8c368874101d6 0x24ec3038813115e 0xcfc63d875f06fe 0x1c5c0a986dd192e) (w 0x1d9404d875b0ece 0x12cc37c8151008e 0x4ee04d84a50222 0x24320cec4a30d5d))) (q (q (w 0x182412f85b915d6 0xeaa0f3c3510c0e 0x97c410867d0d66 0x16c42098c8683ff) (w 0x17fc57581ff0b6e 0x29ba0ffc5b90bd2 0x325c3af42218ece 0xadc1108b550f3e)) (q (w 0x1db409d8b15145e 0x1c5c04d84b3033a 0x88608880470eca 0xde43cf87250ebd) (w 0x16b43488386851f 0x15fc110834f04be 0x1d9c0f381ff0c06 0x2c5451784dd0eb6)))) (q (q (q (w 0x1c5c0ce876d0276 0x12cc14781110eca 0x14ea088c0470136 0x2d541a78239047a) (w 0xb145b2898c8277 0x1f5c3f485bf01a2 0x444023876506fe 0x13340b9875f0df2)) (q (w 0x172c23040478136 0x44619886448137 0x19040d6805f03bd 0x11c3ac875b0cc6) (w 0x5ce2c0861880bf 0x1b24345837f0b0d 0x12d461286830d22 0x2aec178419d896e))) (q (q (w 0x20843418bef0d92 0x6b41bd89c8835b 0x674272848b091a 0x1d9c2db85af047a) (w 0x1d6420c81730eb6 0x3144207419d808e 0x12dc345876900ca 0x49a0d6c37b0852)) (q (w 0xd942958bb31b6a 0x1943cf89b30a16 0x1a4402f868b003e 0x544245848d0d36) (w 0x1d9c628886109ca 0x1d0420c81ad0ec6 0x17e3ad80470eb2 0x6a460682430581))))))) (q (q (q (q (q (q (w 0x115c5058c3d04b6 0x1a44345845102ce 0x6b402f84b5184a 0x1d6c3b3819d0aee) (w 0x106402387410eb2 0x180c1e1860880bf 0x17c247857f09d6 0x26b437c405f8832)) (q (w 0x17c03a41678f26 0x17e3a0876106d2 0x4543b5816712e1 0x1d402f876c80eb) (w 0xdec22f405f8ec2 0x1d6425b86f901b6 0x21da03ac761008e 0x1da442a864b0c4a))) (q (q (w 0x1d9c4e180db0206 0x1be458880750eb6 0x1db402387590ec2 0x4543b5844f12e2) (w 0x17e43b086f902ae 0x1d8203ac7610df2 0x1cca0b3c6f902ae 0x21543b48a1d110a)) (q (w 0x123c0b3810301fe 0x1d9c37c80db00ea 0x75c02387590eb6 0x113c4b8876d00be) (w 0x17e3b081150ed6 0x192c2188afd0e65 0x17c04440758af6 0x1d643b2820b00bf)))) (q (q (q (w 0x1d62044c0470ebe 0x59e3b280471686 0x1be43af80db1ae9 0x1ab20cec0470eb2) (w 0x6740d6c6dd0fbe 0x1294596419d80be 0x12942668b8a83bf 0xeba0cec19d00be)) (q (w 0x171c3b187410aae 0xe7c313881300da 0x13b40b3859f132e 0x36c24584f5104a) (w 0x6743af805f0df2 0x4543b589710eda 0x17a0f3c0470eb2 0x7c43b141ff9afa))) (q (q (w 0xa1443b80010586 0x1b43a08a1d18a2 0x3fc08188550446 0x1d6406d875b0ece) (w 0x104c52e41f1808e 0x131c2db8cb908b6 0x160413385bb0bd2 0x33843f94221916a)) (q (w 0x369c302423d8bd2 0x244a147c4130afe 0x155c2cf856d0f1a 0x69c13d854f0aa6) (w 0x1b4416082bd0a16 0x22bc1a28763122e 0x2b0c40985770616 0xa3c52e847f1936))))) (q (q (q (q (w 0x7fc1bc837b047a 0x1f7c6ba86dd03ce 0x88404481e903e2 0x25c43b686f901b6) (w 0x1d6402f84dd0ebe 0x1d6c08a876b008e 0x10bc6c341e78ece 0x131c22e8347051e)) (q (w 0x1d6c06d81e713ba 0x13740f481f10ece 0x1be402387590112 0x1dac4b8876d00be) (w 0x1bfa0f3c75f022a 0xd141bd85bb085e 0x117c22d832f0662 0x7a40f881e7171a))) (q (q (w 0x36c26e875b0112 0x1db43af805f0df2 0x1d6408a876b12e2 0x19c42b84089808e) (w 0x16d436e83b304da 0x17d42cb86ad0422 0xdec217862b0c5a 0x1fdc22d832d0702)) (q (w 0x1d6c3b38b8d08be 0x36c4cb840900be 0x29720f3c0470eb2 0xcb431685970422) (w 0x17c26e875b0ece 0x2e0c10c8c8083e3 0x30f430285af0b6e 0xb0415e8be90506)))) (q (q (q (w 0x10243ad876703e2 0x14bc0f380db132e 0x13bc023875902ce 0x17c37c808909ee) (w 0x1dac4b8876d033a 0x38aa0f8c75f022a 0x289c2e1876900c6 0x117443b88ad074a)) (q (w 0x7fe06d837b12c6 0x14941e785570e81 0x1d8c4ad850b06ca 0x1ab440985770dba) (w 0x7c423e847f1936 0x14bc4cb81e703fe 0x102427b84ef02ce 0x67437c80db0112))) (q (q (w 0x1d6c3af89710eda 0x11c3ac81150ed6 0x35d40d6404780be 0x17a044c6f900be) (w 0x226044804718ae 0x11c04480d116f9 0xa142b8404780be 0x2260d48a2880bf)) (q (w 0x18aa08ac3cd1189 0x200c4fa41678bea 0x26ac198877c833b 0x19943318655019a) (w 0x21c20d6c0270312 0xc2c03e41e79826 0x54c034891d014e 0x924316407d84de)))))) (q (q (q (q (q (w 0x136c4f640a78c72 0x10d417d80c683e3 0x2444f682130d6a 0x1cbc0a28099012e) (w 0x51617f8212818f 0x50404b89ed11ba 0x21c042872f0132 0x50471b814a8283)) (q (w 0x574042807f018e 0x1cbc19c8087022e 0x2ac20340c7810a 0x46449889ec8157) (w 0x2b42034117893a 0x14c02885a304aa 0x245c35a80170272 0x31c0ae8097022e))) (q (q (w 0x146086808700fe 0x2da055c04b0155 0x91c055805707ea 0x1440a6824b04a2) (w 0x48c35a810d002e 0x21c0ae8117122e 0x14604b80c700fe 0x142055c49d058d)) (q (w 0x52a028c0871c6e 0x42c056c33909b6 0x21439780510426 0x31c05589ed0132) (w 0x27b2028c08702ba 0x48425680c78fbe 0x424028815d0132 0xf541fb89ec822f)))) (q (q (q (w 0x48417c8483016a 0x45c0a3872f023e 0x45e084805102ba 0x1eba08cc4211ad1) (w 0x2d402c81190376 0x1c145a28121015e 0x45c068813f0286 0x424028815d0e5e)) (q (w 0x46624181f0822f 0x4640a58099018d 0x57409084ad02ba 0x31e08b810900a2) (w 0x812002c0050f31 0x12843e94117953e 0x506142853c8233 0x28320a1c80901ad))) (q (q (w 0x1b8c22641478622 0x18ba0ddc48b0c02 0x8fc6cc41f18f16 0x7fe13e87fd057e) (w 0x342a108c897008d 0x81210cc1d3161a 0x1e92074c0f101d2 0x1c3d040f1800e)) (q (w 0x91e00387a2847b 0x337421a89c7088d 0x15dc1ee83151bde 0x35141b685270f02) (w 0x11c2aa850b0322 0xdb2128c95905c6 0xb0e2aa850b1ab6 0x148c2ca83e10899))))) (q (q (q (q (w 0x22542458488858b 0xb1418f8435060e 0x18843ba81570586 0x37bc36c8db915b6) (w 0x15542858b5b101a 0x25646ed8b570e36 0x18d43ba425184a2 0x9443a18b571712)) (q (w 0xb8c5c4874284a3 0x11d43b98715107a 0x1dd2162c55504a2 0x94416282c788f2) (w 0xb1e1638250858b 0x1aec21b8497021d 0x95c13786df0e7e 0x2544304848b06a2))) (q (q (w 0x10fc0628bd48597 0x15dc292831f0886 0x1e0402383150596 0x37bc37d8157058a) (w 0x142c061861b0c42 0x94416385db0aaa 0x149c11882c2818b 0x355c0628195055a)) (q (w 0xb142aa850b0bb6 0x57411940c584a2 0xd44245826f0dbe 0x11c18a81570c12) (w 0x28aa156c5770f02 0x5c6dc856d0602 0x79449b8d3707fe 0x1494293836f0322)))) (q (q (q (w 0x314581883f055a 0x94438d84750df6 0x142c16380c3058a 0x11d43b940c58aaa) (w 0x1d0c5c482c683cb 0x2e243a440c5818a 0xdd41f08af484a3 0x15542858901059e)) (q (w 0xa840648c06855b 0x2bec3ef835e8587 0x186c1568547040a 0x37bc2aa850b0186) (w 0x214c37b42c596ae 0x37bc2a1801a858f 0xa1c28585470bea 0x134c2ed81668597))) (q (q (w 0xc0c0b3c33f101e 0x73457d838d00a6 0x142c32f82cb040a 0xb5e1628475058a) (w 0x1d5a17cc5db0c55 0x11d416242fb9712 0x55c45182fa85ff 0x1b5418a885685f7)) (q (w 0x65c41682fb0e1e 0xdcc143804706da 0xbe440842fb85ae 0x2e4059812f026a) (w 0xcdc4c585d105f6 0x153c0e480931142 0x65c01682ff11f2 0xd6c57a836d0b1a)))))))) (q (q (q (q (q (q (w 0x142c1da858b06e6 0xb1400e84dd0aaa 0x142c16782d70016 0x197a097c2d70aaa) (w 0x4d62858bf51036 0xa1c097871504a2 0x314097855516ce 0xa4421d8b1a825f)) (q (w 0x15542858a9514aa 0xb162698de884a3 0xdb4117820f0341 0x3a216bc28715ea) (w 0x94217cc2d706ea 0x155428585270c36 0x2414607425196ae 0x100c12883dd16b6))) (q (q (w 0xb5c17c82c908ea 0x946062812f0aaa 0xb12164c5bd1105 0xc543c6835102a2) (w 0x188c3dc874b04d6 0x15544068def0c6a 0xb5e5ab8287008e 0xb5c1668ca5126d)) (q (w 0xab40d042d792b2 0xdb41438af5045e 0x1c5431b87a0855b 0xab416b8ada85f3) (w 0x15542858b5705f2 0x20bc3dc42ad850e 0xb3c165820485af 0xb2e2aa850b06de)))) (q (q (q (w 0x2bec165891515e9 0xb3e3a5826b0b2e 0x8bc0d0800b11f1 0x37bc1438af506da) (w 0x14c0b3878c8343 0xb3c57381a10596 0x142c56d8def055a 0x94415684790aaa)) (q (w 0x1e820b3c0c5025e 0xab40b3871508f2 0x314097828704a2 0x59e0af80ce825f) (w 0x3160628135025d 0x173c3b884630cbd 0x70c17082d305b2 0x4be19f85591786))) (q (q (w 0x358c10186d917c9 0xde4171845f0966 0x4bc3b9801d0ab2 0x6fc5e0413588ea) (w 0x15641718d630343 0x245c1024135826a 0x2b943bb422f91ca 0x29fa128c047018a)) (q (w 0x3fc156c0cb0192 0x55c4c783b30597 0x123c23a86fb0ee6 0x4d40238251091a) (w 0x1dd43c0877b0ede 0x32844e24135825e 0x11d43b9818504a3 0x15e43bd876f02ae))))) (q (q (q (q (w 0x12b45f842cf808e 0x18bc5018dab06ca 0x16841a086d90a0a 0xb8c6b182031aae) (w 0x156400e86fb059e 0x1e043ba80c50eee 0x1c5209ac12f026a 0x794167c5591abe)) (q (w 0x4d623c812f026a 0x173406185971465 0x1e04572848b088e 0x4d45ca82e3008e) (w 0x106406287770ab2 0x2a2a0f2c12f0eea 0xb3c3b982f99962 0x4bc3ba86fb03ca))) (q (q (w 0x7962458cec825f 0x4be0978135120d 0x26c209ac82f0ee9 0x20d20ddc17f0376) (w 0x6ec4d442cf87b2 0x1d0c4f987768377 0x31409787750df6 0xc5c33e42fb905e)) (q (w 0xb2616482a085ff 0x306a0ddc5790375 0x235c2ce4301947e 0xa2416f801d12c2) (w 0x45e07481168607 0x3a408b829112a9 0x269c4f987c2822f 0xd4c38a8a1286a7)))) (q (q (q (w 0x10a46c44353808e 0x35406480fc86b7 0x61420c815706b6 0x3f6572848d0af2) (w 0x3dc1cd898f0d35 0x94407f43638192 0xd8c2bc818502ae 0x2b94589848d01fa)) (q (w 0x9465cc89c481fb 0xd8e1c484d708e1 0xda620c8a590a01 0x17ca1b9c20f119d) (w 0xd4c1c0c2fb01de 0x1c021a9c0c5052e 0x2c743d643998012 0xe6458e870e873f))) (q (q (w 0xd4c062812f0702 0xd4e06283530e0a 0x3f21ccc0090e91 0x1d143a886f702ae) (w 0xe041cc87570e92 0x4bc06283530e9a 0x3f4181804681fb 0x1f1c46740fd85f6)) (q (w 0xc0e3d7859d0616 0x1e8418180090f71 0x24841b981168607 0x45e18184750866) (w 0x45c0238b1d0e95 0x3f43d7812f05f6 0x1e82181c82f018a 0xd4e3dc87151696)))))) (q (q (q (q (w 0x31417d81170606 0x45e097882f01fa 0xb7c0238b1d06a5 0x3f43d7874b022e) (w 0x31409782fb105e 0x3f646b8126818b 0xaca08bc9e9088d 0xd64023412f851a)) (q (w 0xc0e18a884c85f7 0x2eea1a9c0590205 0x15e45184373896a 0x10cc23a84448703) (w 0x358c4b78d568733 0xf365b7862e8787 0x41c060839b06b5 0x12dc61283b30cba))) (q (q (w 0xa741b385bb08b6 0x328c34088130c12 0x15e40c289b10702 0x36c15b876f0832) (w 0x312060c0c504fa 0x45c53e41078cea 0x444f487d286b7 0x2fec01e81028703)) (q (w 0x32406d82b70ede 0x2dcc19881d70196 0x9f406d82bf02ae 0xf3201ec0c50a5e) (w 0x4921e6c59f09b6 0x12b404781270256 0xf5604c89f88257 0x31406d803d1645)))) (q (q (q (w 0x19f41988550807b 0x55c15b876f138a 0xabc2e78d5687b3 0xf621f0c2e31ac6) (w 0x117a1ecc15714ea 0x68436c83791bda 0x741e18d63031a 0x156417180c501b6)) (q (w 0xfde18589a28343 0xf601e81a1008d 0xd1c12f81810359 0x68615b876f04ce) (w 0x19c432b8d250199 0x123c2bf86088807 0xeca213c315081f 0x12dc25a84270806))) (q (w 0xa7c01382b70ede 0x100e18a827d0542 0x1b340398ad30105 0x33c09089fb0212) (w 0x109e25680870466 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150187984051257235195452025274393),(2,16644776003),(3,16979533911),(4,139103523110999),(6,15302590611),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,163),(30,9187518973136522108953),(33,1139509668617052184),(35,1474612),(36,1044962122310688903),(40,125354057506916),(42,7342659925882862485639),(45,391835709717291015),(47,88859811125186252303917062),(51,22541666271249),(58,556767917372121757327912916880681334784004),(59,92370050818182),(60,11275468937),(61,11879645328),(62,990879884320645137),(65,8707854109071897665669),(68,247725470450524196),(73,8338874177855457427618),(77,65592158710366119300235431),(79,8191286718314249896071),(83,76171477229710573017899183),(85,14698381472),(86,7637726754722842624142),(96,41376906914941000162242985600741711897),(97,9187550532977523703905),(98,16711999542),(99,125354191757412),(103,9298149904035226058892),(105,34088551653395),(107,14647012062339038109700),(112,1992356458997481521156),(113,25994340335139282386731012),(116,118209782145156),(120,1139537163924217958),(126,8117382639633141334156),(131,75264192600716632402878489),(135,9224371956932157210771),(136,14352044305545041469484),(137,16980312211),(138,68727664648261),(139,118761350348933),(140,123709555318917),(149,112712761180333),(150,122610311987340),(151,103366241058963),(153,122610311684236),(154,136901412257846),(157,56629546836000),(160,262463237633895815541051154436),(161,119988322814696793961603095),(162,1130507421997170850),(163,68725651234869),(167,454892702174330905),(173,1824010627857973264),(178,1182075622925584638699248678375628351238979588),(179,9298172444024132436108),(180,218259904036963),(181,224307217989731),(182,8560329705974331129990),(183,8191322743263783567505),(185,68724845813801),(186,7969961802832651796612),(192,17614340000019892293831591029203386408),(194,486444288650190853),(195,17614319710174790093428444218620420100),(196,10773348923201055662084),(197,722987208006830026910370938884),(206,47832447131655),(208,144296672996129991127942146782126437236757),(209,1026915284316102788),(210,9335092931772841107481),(213,56631425884201),(214,2150183032291100057640057381781525),(216,53329871052825),(218,463918594066161671),(219,11953940561512666038276),(220,9445732883066818846870),(221,972846245767192617),(231,819750800968704134),(232,1035927981531660455),(233,1035923583082487942),(234,1035927981531652230),(239,1013431976446263441),(242,121504424362037),(243,28412966742138079974432772),(244,463923544016216089),(248,8781690632658748948646),(252,16913375373),(253,3911164658871674519556),(254,2435235960346393124886),(255,17614360195764928077464281604348329988),(256,1040435979809628329),(258,9798992004),(259,8486502193434690511054),(260,17613609726801645568922809493711167509),(261,1013366546846113817),(262,982950687764386498554651525143),(263,136903627415685),(264,100616656429108),(265,102266259734690),(268,569503199117631917162293690502),(269,7315234848),(272,37782843005094185547440150),(273,30238717452295),(279,990895282853126278),(281,1135037412990681248),(286,1139533865389334624),(291,1139536064412590180),(296,2535563673064448459995385516204052),(297,16040902799),(300,1013430876867543236),(302,2535563673064448460006931931799569),(304,68722496970784),(306,32988368994321),(314,103915728519336),(315,15034097808),(316,9335173998771600531618),(323,127008962437301),(327,68727664648225),(329,999917328870719671),(330,12683911200),(332,548905),(342,123615875086331373187964949),(353,2028404386586195586886435954958342),(354,120409275236502),(355,92366359502872),(356,563009331076177940),(357,123615875086331373187964950),(359,131406673617037),(363,138555176222816),(376,33539064520742),(377,4058747614811174461495),(378,846771848440135825),(379,51682885181459),(380,136903626858521),(381,1157564209167106100),(382,1459221260285812740),(383,15089999660526044921902),(384,262473817247639634066113314852),(385,68723168157716),(386,37480722248663321169739820),(387,124258908332187),(388,8449626720234194182304),(397,37480611392548597437677612),(399,8707908163813708087502),(400,137453853139055),(404,17614035657403322253988199937570127876),(409,30225580726324976785965062),(410,436896996302069785),(411,105015642783906),(412,12819202210),(425,75318694191126),(426,67102393575601130919706694),(427,1044961022799651021),(428,1157564209167106229),(429,125358822801614),(430,70126147164347283568476294),(431,571997517196726891597939228804),(432,950348591616016516),(433,1040449725517127830),(436,65289927304950921354805273),(438,1121523316177797284),(441,53332421566486),(443,125358017388676),(448,119861264629893),(451,1783494178089844768),(456,126458200178887),(457,8389484597),(458,126457663250566),(459,126458401448087),(460,136903963369668),(461,1787965337627672585),(463,9298122839000980299817),(469,192420978090061),(471,633897239760711477159113711638),(473,15053020595190753755202),(475,923326993851793540),(477,495452589698506793),(478,53332488708183),(480,4161241129),(481,9187518981388497133732),(482,68726255165485),(484,1031446924644434117),(486,1121523866067919038),(487,136354810109969),(490,7637744775168665985160),(492,37782843009597784436604953),(493,14497235149),(496,1121523313426210985),(500,56630687965263),(501,68723033874473),(502,68726255362056),(505,1040435979809603719),(507,1819558160420495392),(509,7637744768020833730696),(513,20771337622126385561803371974947569688),(514,563000534513369133),(519,68725986926652),(520,454917444944371744),(522,60479918317645),(523,563003284902903825),(525,53331011772433),(531,76169890611532711320494104),(532,53332153065480),(533,9664012297),(542,1121523316178034904),(553,3579060209102335770647),(562,7181353014),(564,391847256132943897),(566,8523395679932774629508),(567,118478493705750165850341382),(576,391843406902722585),(578,1139536611954278573),(579,1126030763827601598),(586,1013431426019033128),(589,16948995736338036867776265537529626628),(596,9445872502354197463202),(605,1576312102623821902),(607,16980386011),(608,1022421581367271574),(611,67625804152854),(612,1121523315909484751),(625,131398552535127),(632,118761014722739),(633,140754468790434),(644,1121500773102297223),(646,15436906723),(649,7969556445325915815973),(652,463901000940527624),(653,2535563673064706714421764238442528),(654,8744788123567508594866),(656,128107601871013),(662,8560320682276428357652),(672,1040455772629557383),(674,125358017388679),(676,876641),(690,6375989316),(693,7181492294),(694,8818584123005593862279),(695,6510329948),(697,17614238573116594006839822205619388460),(698,2150158270771006118244576951386156),(701,14647106643980540108804),(705,436901396898955272),(706,68726255132717),(707,1648378493358686254),(712,138554371768492),(713,8117535710334767276053),(714,138554371571884),(722,131407076245678),(726,11954053169645695320113),(729,486432743375577096),(754,1121522215793655977),(758,950363987329343654),(760,16980361435),(761,16711868566),(773,9150440845105727586454),(774,56629077106735),(779,139104060407996),(782,11946606739),(783,68726255386672),(797,1751936540138848260),(798,828761849185288354),(799,14499438108649850052614),(800,1787965337157812228),(801,15973728443),(803,1823994134176776196),(804,855785096552300595),(805,1842008532686258180),(807,31133049948863736154619920),(808,3318025),(810,3318037),(812,30240126828564),(813,262474118076930293647676858374),(816,14315123785353289572356),(819,3350821),(820,1035949974784295072),(821,3252519),(822,136904701567109),(823,7382859817),(825,14698610898),(827,1783483730447679532),(828,99517480665250),(829,1819512527466643500),(830,1842030525603495980),(831,14352044320389790793794),(833,14942340130748496445506),(834,8191322747111268819079),(835,2150187974379776882291625731211270),(836,31133455808764603409833993),(837,1459221260218761286),(838,53330340872217),(840,3252549),(841,3318085),(843,125909182644429),(844,136903627759766),(845,14610298737421724516418),(846,9445858922276820803609),(847,3318109),(851,3318111),(856,756685010740740136),(859,56631627210784),(860,963850593599782998),(862,3285357),(863,2150183035314890539879303909785666),(865,16912310325),(867,8597155631329501970613),(870,80273342496792),(871,1008886589873487968),(875,77378262682007271071334422),(889,123708816703633),(901,30239724142609),(904,15053034108739421585474),(906,139103724535895),(908,391851654649405462),(910,7382859873),(911,2150098844208105591415719610859524),(912,53330340814865),(913,8191286718314249896081),(914,123709958054086),(916,8388976672),(918,1130525566690705558),(922,137997098721340),(923,454892702174224403),(924,463918595744014361),(926,2150098843603716459575852614696964),(931,8412544059460740776073),(937,43984693362735),(942,1117012568181407864),(948,47832446869511),(951,1491011),(962,140754468700333),(964,55528894308360),(966,125908712800453),(968,139104932913377),(970,108097937136992260),(971,8389435409),(973,1116972980930379896),(980,56630687752199),(986,122407650351096630683951170),(991,279256165937225769),(995,90718098726972),(999,139104932913176),(1003,56631157776466),(1004,463924093772251215),(1005,16980336855),(1006,139105000063164),(1007,219),(1008,101167217877125),(1009,855784546662424726),(1010,846777897163497605),(1011,972895731106570438),(1012,56631157776406),(1013,1071984270166614182),(1014,8412679160297299820569),(1015,140753462083795),(1016,53327991848977),(1018,1026941675950948556),(1020,16846127320),(1021,4161011729),(1022,34088551882774),(1023,8302025743848468381841),(1024,139104932954332),(1026,60480052568134),(1027,32040039506532928642973762),(1028,247727118711201797),(1029,65965089389670053909351535265074847765),(1030,139104932921560),(1031,101167352037526),(1032,101167352135830),(1033,68727664844892),(1034,262470492037476332790977019913),(1035,1117023564505792702),(1036,391835709247488007),(1038,67103316034363518663991304),(1039,76473782309392211704676384),(1040,262470492037476332793191841836),(1041,103366442524819),(1043,55528894136325),(1044,83014805782536),(1045,16980312274),(1046,11275468849),(1047,2040033),(1048,17181941941),(1049,8191075029339883053191),(1051,125352715067416),(1052,14765555891),(1053,2535571091334512887541831674511366),(1056,1013423728363749521),(1057,60480052510807),(1058,16980385980),(1059,1010196854899879903752933097504),(1060,68727664451629),(1061,68726255484988),(1062,32989040254996),(1063,1182079702824601934320332160512943456423944196),(1064,123709958054038),(1066,17593863946245),(1068,6510051345),(1069,563000534983155732),(1070,32989040255012),(1071,9224444015615572066342),(1072,6510329888),(1073,1121527164602982598),(1074,6510329873),(1075,34088551882790),(1076,9187523502580377747624),(1077,562979093835259945),(1078,139100905914530),(1079,140754468847838),(1080,3468379712220525805572),(1081,463926292795285545),(1082,68726255222820),(1083,47833453633555),(1084,9298203974172413624516),(1085,1139514621721690274),(1086,1010196854899879905402200621122),(1087,15905456176),(1088,120960775921797),(1089,68727664902197),(1090,56630687506451),(1091,11990861078954968186946),(1092,101167352160420),(1093,7248412713),(1094,101167352160406),(1096,127008090284167),(1097,1026920778988101686),(1098,6510313504),(1100,3800484196624749502471),(1102,68723637919776),(1103,563003283896442905),(1104,138000387637410),(1105,68723033899040),(1106,2751774728),(1107,26391030841369),(1108,6510133256),(1109,53331011903513),(1110,43985163067417),(1112,423386198426705945),(1113,30240126844950),(1114,8389607469),(1115,68723168157732),(1116,68723033841696),(1117,83015275585544),(1118,67102135280663800927486102),(1119,3579060193706555678737),(1120,38487470710809),(1121,463918594938707993),(1123,633901773896644841369205670098),(1124,846777897297813668),(1125,1044961022799282309),(1126,30239724142614),(1127,136901480063140),(1128,53332488224785),(1129,6510133316),(1130,563009333827764284),(1131,103915996954786),(1132,1126030761477808160),(1133,1157562008733712484),(1135,262463237892168246970890264598),(1137,101167217918125),(1138,990895282853126277),(1139,14698152076),(1140,92368640614409),(1141,1121500773102297238),(1142,16039813168),(1143,391858252256043033),(1144,563003286044237904),(1145,170158797070203461017491916287379673071620),(1146,140754468847806),(1147,1152978135294599193),(1148,117661570228358),(1149,238708374114467845),(1150,8560320698774472663204),(1151,14497235037),(1152,125908847100037),(1153,6510329881),(1155,1121523315909525673),(1156,1013402285939949584),(1157,391851654179504153),(1158,4612240021110173220910),(1159,22542136057878),(1160,137454927200439),(1163,120958896832659),(1164,7674638263316085088398),(1165,34088954470432),(1166,4026736657),(1167,98410317651988),(1168,136904768676024),(1169,4026867744),(1170,22542136057876),(1171,14497276100),(1172,139104932864184),(1173,60480052420678),(1174,495452589698629654),(1175,4697759752),(1176,113811198836890),(1177,7674638264415596716168),(1178,1044962122512515238),(1180,990895283725664401),(1181,999903579136122950),(1182,8523409190731657134287),(1183,140754267414718),(1184,60480052568102),(1185,1071983716048068679),(1186,68723637919785),(1187,56631157776422),(1188,999903583431557262),(1189,495452588557656105),(1190,67627347927110),(1191,68727664844860),(1195,14497120349),(1196,1121523316177961144),(1197,4563607569),(1198,8781474434586324025489),(1199,1153043561941565590),(1201,6375989296),(1202,15089733919008555704326),(1203,68726255288373),(1204,9445858922276820926486),(1205,140753462124734),(1206,1843415),(1207,124806919266468),(1209,14966947936),(1210,8191178622027722571921),(1211,1031425481885761669),(1212,123159329751237),(1213,72241804080033096134967464),(1214,77380587359119061139497122),(1216,855784546461073543),(1217,7248150545),(1218,990895283188793477),(1219,31133418915270407737245712),(1220,56631627538470),(1223,53332153065494),(1224,16948995716527066676862577939511820292),(1225,16980386007),(1226,1130534910794539170),(1228,1153043562075881634),(1229,68915708509054978114191514),(1230,60480052568151),(1231,990907373991010402),(1232,1139547610358988974),(1233,1819512527600934944),(1234,120951849664520),(1235,563003283292364825),(1236,563005482785480745),(1237,47832917008403),(1238,6510313497),(1239,21442624430087),(1240,563009333827960868),(1241,6510116872),(1242,127558852722851),(1243,51133398310982),(1244,120960709140613),(1245,2150190453584585897409895756611588),(1246,6241755206),(1247,68726859538473),(1248,1026874047126118425),(1250,123315045764145495862165536),(1252,990843600907141190),(1253,549493033964576787),(1254,19042611016973841802141704),(1255,20771378196848810874185394762438721602),(1256,876585),(1257,391843405828882440),(1258,14429888659),(1259,130307430523052),(1260,1117015317564457080),(1261,16039813161),(1262,391851654649405465),(1263,123707675902092),(1264,37480611536681379444654146),(1265,37480611545690227966836802),(1266,67103316034363519268028441),(1267,9150233644879728377881),(1268,14832746629),(1269,463924642386993193),(1271,1139547059999326328),(1272,123709890871429),(1273,55531847098393),(1274,391843407506776071),(1275,15905701968),(1276,6494033124651959435400),(1277,95119098388615),(1278,876624),(1279,139103389237426),(1280,29140346839060),(1281,68726255534148),(1282,499952890321428512),(1283,1026941675413930144),(1284,8389484636),(1287,1026941673937461408),(1288,8412706192895818137760),(1290,1126021965384876080),(1291,1117010915222388856),(1292,1116996073828974756),(1293,1121515066820100192),(1294,2435204416456364179460),(1295,88859848225856477404135430),(1296,7181475876),(1298,1139542110049312935),(1299,30239858483222),(1302,68725651152941),(1303,8389361723),(1305,68726859538512),(1306,7674638256168252833927),(1307,56631627227183),(1308,59380540940324),(1309,56631426277455),(1312,32040039520043727525085250),(1313,15101214916),(1314,125908847091845),(1315,2150098844812863689663359781904406),(1316,14765711556),(1317,999917328870793351),(1318,1153060607727730850),(1319,247720521641435143),(1320,75567051253923803100029062),(1321,2435204417556077133828),(1322,108312969494662),(1323,53330877554705),(1325,22542538678277),(1326,32040076422541273222185026),(1327,9298285049410932687038),(1328,2535563670948496279326199602593824),(1329,2535563673064559194516769277927449),(1330,90712930852872),(1331,68177841807427),(1332,7674732831760427630725),(1333,68722496839697),(1334,981902380337037398),(1335,3910993502292410744876),(1337,16980385975),(1338,68723436609568),(1339,130857119236286),(1340,122060220711062),(1341,55530035027973),(1342,125358822801540),(1344,1026940575633998021),(1345,1026940576305135822),(1346,9445804950009457393862),(1347,53332153065504),(1348,13355221000),(1349,16711909591),(1350,16711868509),(1351,118209849516210),(1352,13503503106795475697710),(1353,122602056712224),(1355,123159329734855),(1356,14647012049694654382098),(1357,138001058799780),(1358,999917328869679127),(1360,12819292332),(1363,70126220951332925597876358),(1364,1153058958997176526),(1365,68727664648262),(1366,990904630581133457),(1367,2535563673064743729522496907083842),(1368,981897982155833478),(1369,68726255525929),(1370,7674638264415596716172),(1371,140754267521199),(1372,6493974569610130817159),(1374,36558130864622579898908861108215889952),(1375,113263389139078),(1376,47830903496711),(1377,68725852823612),(1378,68726255534157),(1379,130307430326404),(1380,655427),(1381,69521425837986203972141206),(1382,463924644199129120),(1383,56628540227631),(1384,144296838723706290810476723457673614475268),(1387,68723436593188),(1388,68725651431484),(1389,1121527164670107874),(1390,118753765924889),(1391,1013428677844287623),(1392,19949194701220370821849094),(1393,68726255288380),(1394,68726255484981),(1396,7248551953),(1397,6913015887),(1398,1049447026616762533),(1399,8412665658300148547716),(1400,9335178527112722612397),(1401,14765744324),(1403,6457112614906776092808),(1404,824251100920053800),(1406,56630687973398),(1407,69520245219352135872135336),(1408,1121527164602982497),(1410,2150168177918503742550628370685956),(1411,68726389776452),(1412,1121523315305259177),(1413,16711950520),(1414,1035925232349929606),(1415,4697825297),(1416,563003285842878496),(1417,68725986926624),(1418,68725651120160),(1419,1044961022396891300),(1420,2545947948336170573830),(1422,68726255165481),(1423,1153060605579329616),(1424,16980050101),(1425,53327991848980),(1426,14765719699),(1427,1153043562142892182),(1428,794691),(1429,1712195),(1431,8301967182757513920662),(1432,1031427681110368425),(1433,463924094242054169),(1434,5839020054),(1435,548872),(1437,1139548160517324962),(1438,125908847050885),(1439,119860593524760),(1440,140753462108350),(1443,972895731106570390),(1444,140754267267262),(1445,16980582615),(1446,756672915240050728),(1447,68723033915428),(1448,1040450275608510671),(1449,47832447107091),(1450,56629546967087),(1452,1459221259547115524),(1454,16712007905),(1455,999917878962176135),(1456,130307430326444),(1457,136904097587335),(1459,139104932921559),(1460,1040453574143393927),(1461,9298276036714119807166),(1462,9298082350040815501452),(1464,6308945987),(1465,391847256133115929),(1466,68010194641374286519009413),(1467,16980410593),(1468,16711950551),(1469,8486515684439812800662),(1471,1153045214564843680),(1472,136901480063126),(1474,9298276029017403932783),(1475,140751515803838),(1476,1121523316176986153),(1478,423386197889835033),(1479,901137),(1480,138554371571901),(1481,16980304068),(1482,1121523315305283753),(1483,7382630441),(1485,69521425955105635693084806),(1486,463909248217538601),(1488,9335178522155524005921),(1489,100617260679318),(1492,139104060448988),(1493,16980476129),(1494,1955571067137462280200),(1495,139103523217568),(1496,262474118076966323544475885574),(1498,77380587633858430155210914),(1499,170161456337575601869779096912309474443270),(1502,391858251249393671),(1503,7248412689),(1506,15906668685),(1507,828762948495523990),(1508,77379443273623589295218710),(1510,463922444504588313),(1512,116010826244260),(1513,463924093771915289),(1514,1157556511042060466),(1515,16846127300),(1516,139104998924305),(1517,68726389776420),(1518,9445746396616225054880),(1519,38484316323845),(1520,8191210153272293859463),(1521,9297974255951700525110),(1522,137454457438383),(1523,69823804902881143901438114),(1524,5369094183),(1526,1013429776952729733),(1527,68726724984891),(1528,15235514564),(1529,53332622811168),(1531,136903760986136),(1532,119305065381912),(1533,252559716987521837668862312452),(1536,56631425810439),(1540,262460819745340580137078677510),(1541,2213857015963320467462),(1542,7382769712),(1543,1008926177124515936),(1544,2150158270770784766324540019195910),(1546,53332153065540),(1547,454892702778335252),(1549,32040076413534073967444034),(1550,51682885648463),(1551,55528894382125),(1552,846777347407683748),(1554,119687567288493311217205314),(1555,9224444015624163000482),(1556,1071983720074371111),(1557,454892702644117512),(1558,9664012324),(1559,117661570228361),(1560,1463728156904374316),(1561,391843406902665236),(1562,463904850171043881),(1563,463901001410486280),(1564,56628540153881),(1567,463901001746030614),(1568,3800421122591875735577),(1569,60480052453427),(1570,26391030824985),(1572,56630687957060),(1573,391843405828792327),(1574,1031414484353220741),(1575,1062975421308764293),(1576,51682885427219),(1579,15101255888),(1580,122407539720160235898421252),(1581,55528894341140),(1583,2150158270771006118244577152786476),(1585,8389492795),(1586,7382630445),(1589,68723637919792),(1592,53330475089945),(1593,105011749494816),(1594,463922444504588329),(1595,262473513614020486333089488900),(1597,1499283),(1598,53331481591816),(1599,90712930852889),(1601,126457663250599),(1602,90713736257586),(1603,33551491928950896100589612),(1606,2751758361),(1609,563006585048571945),(1610,53330475032601),(1611,15101255863),(1612,1117015867655897298),(1613,68726725271643),(1614,9298285049411872227518),(1616,15089828501747556081668),(1617,68726724976693),(1620,14647106646730057334788),(1623,26391030702085),(1624,14831853593),(1625,7181320242),(1626,1139531663682060433),(1627,2068969203979667413389927084244996),(1630,7305658333200229924999),(1632,1783483730447704105),(1633,13429788191944442880044),(1635,104465954168995),(1638,1139537714419056815),(1640,13503503106795610161193),(1642,855785096552431751),(1644,1819512527802261548),(1647,9298172442926566744188),(1649,1139536064815734944),(1651,53330475188249),(1652,981897982156013608),(1653,8301732974134400450693),(1654,68726725247029),(1655,67623992074276),(1656,2028404387190916764624879892971526),(1659,140752388219055),(1661,140752388079727),(1662,4095654600562530762796),(1664,30830818381368988665061396),(1665,68723637968928),(1666,68726255288356),(1667,1040457421158785193),(1669,6494042131851214160008),(1673,1031427681043259561),(1674,1153058958460182727),(1675,1819512527735136288),(1679,7674566190327542120583),(1680,3691372576),(1682,10847144930335655264275),(1684,1022421581367271590),(1686,1008906931979452512),(1687,108099036849946628),(1690,1116993323036344440),(1692,76170886956403917052772485),(1695,846771848440135813),(1696,139104932823228),(1697,1153058409308160169),(1699,9150598490336890331256),(1700,6510313489),(1701,391843406298685460),(1702,1117016417612955768),(1704,136354408792184),(1708,137454927200431),(1710,1139547610224754860),(1712,1153060606519468128),(1713,101167217885353),(1714,463924093772226582),(1715,56631425949743),(1716,123709890871443),(1717,252563948965760251819355848708),(1718,7248404528),(1720,16778911919),(1722,1677901841),(1723,125358352932996),(1724,815249950523097250),(1725,43985162936337),(1727,2150185508171584528834970257661972),(1728,1044962114592628775),(1729,1116971880478416921),(1730,9224407986827613700246),(1732,17614319690375608294463698737041571844),(1735,1135007721545826428),(1736,1135037412990746784),(1737,1040432131183337622),(1741,6510067729),(1743,1076480171736342663),(1744,262463237929061735117369688068),(1745,65894242622850078675615876),(1748,495452589698260999),(1750,1153060609606402210),(1755,837764099563708551),(1757,139103724904610),(1758,15235514437),(1759,1040432681274671254),(1761,1153060609606852813),(1762,1004415980292866088),(1763,454896551404675113),(1766,1044962122512392367),(1767,8707854109071898083473),(1770,26391030841351),(1771,8781695141208057848015),(1774,17593863929873),(1775,1677885457),(1776,9150661540731338219640),(1777,1130507972356915350),(1778,9187528014426543669428),(1779,33551602663459632861003820),(1781,238718270792957957),(1783,136904701681871),(1784,1116971880478351369),(1785,77379554490089513927573649),(1786,224857241894961),(1790,1463728157239992364),(1791,53327991832584),(1796,1139547057448484960),(1800,55617339886178502481190932),(1801,727939572700690847966047551493),(1802,32989308690452),(1803,47833252306965),(1804,1747451636101980164),(1809,463918594066292758),(1810,56631157809239),(1815,463918594066292761),(1818,122601385541654),(1826,1153043563148869673),(1828,28412966742123786121822212),(1832,56631627538511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb421383cd167d 0x5440d087df18d6 0x100c42c86d510c2 0x17ec2ac81d70a5e) (w 0xa8414b829f0e12 0x31401e831504fa 0x7446b83e08343 0x280c2458dbc879b)) (q (w 0x15e41f0830b0c12 0x2c0456d87050a0a 0x16841e644038ab2 0x6840238403079b) (w 0x156449087010343 0x100e5ca84790e06 0x350c20183590e1d 0x183c5c843598a1e))) (q (q (w 0x654598836f0a4e 0xd64382850b1a0e 0x6021accd430ab2 0x100c38741818472) (w 0x248438083590e2a 0x12b459f43598ab2 0x1c545a587008807 0x10e626c846c884f)) (q (w 0x2fdc2198b51022e 0x1c3c0d086f50e02 0x1c0a08bc2e3084e 0x45e2ac811716ba) (w 0x336406f80270c8d 0x2d4c14f82a1183e 0xadc3b78867057e 0x45c1ac41a184fa)))) (q (q (q (w 0xd660a88922822f 0x2f7428183d3167d 0x5dc0b18c2c884f 0x109c1ac830b0566) (w 0x111c22685d1086a 0x11e43828b1d008e 0x18d425281170dee 0x11e43c8870f087a)) (q (w 0x109e1988de686b3 0x1dbc15e81410581 0xd643814141856e 0x10ee18a87be86b3) (w 0xadc3b7831911e5 0xb1a228c29f0887 0xd645808597022e 0x118621a8672858f))) (q (q (w 0x21d2231cd7111ad 0x119e2bc88d50a26 0x174456d859f06b5 0x2acc382435b8b9e) (w 0xb1e37b8359058e 0xd662d08d7917a9 0x109a1b6c8fd06d9 0x22a46cd830f06f6)) (q (w 0x1ac60687210e52 0x3682134c26902b2 0xadc3b787bf13ea 0x336415e446d84fa) (w 0x45e08b82c688ef 0x2f9a163c5cd14f9 0x278c274447d8396 0x12263188a4c8907))))) (q (q (q (q (w 0x45e08b87cf0e1d 0x125e04b83410295 0xbd633c88d705e9 0xbd2272c109092e) (w 0xbd62fa810d17ca 0x125c08f80850cf1 0x13b60088da2823f 0x13be49187511345)) (q (w 0x173421a8d9f0a95 0x1d2a27ac447089a 0x294406144f79182 0xd941fe83ff09ee) (w 0x10cc2268bd111f2 0x111c44085c90b9a 0x2c2408b8379040a 0x92c0e743fd964a))) (q (q (w 0x442cf86290aa6 0x2f4455383710bb2 0x17242e68435089a 0x31415b84471102) (w 0x2c9410283fd1612 0x73c0058a7c839f 0xc7423e424b8aaa 0xff600a88d70646)) (q (w 0x4ae095812d0c55 0xf7c1fe82b315da 0x1744005844d06ee 0x73c584824b0b92) (w 0x2bbc53e424b8aaa 0x2c2412585d908fb 0xb1c2aa81cf0016 0x92e0e7800b0aaa)))) (q (q (q (w 0xddc1ef80491a3d 0x29f422684f50b9a 0x19c373800b02ba 0x3143a587a101b6) (w 0x92c0e78b09022e 0x2c4462f825c80cf 0x1d5c36d8a75131e 0x36c15b876f0ea2)) (q (w 0x89410a80b3121e 0x49c15981510346 0xf1c0e5804d11ae 0xddc1ef854f0092) (w 0x113427a85d10b9a 0x1fb400480db14fa 0x2c2408b80c500ce 0x92c0e7800b002a))) (q (q (w 0x147200ac1cf1122 0xdbc2b640678ba2 0x218c22385d1089a 0x560e780150a16) (w 0x1fb20e5c78d0899 0x3141b284f711de 0xe3c1bc8b09022e 0xe3421a81cb085a)) (q (w 0x111c22681cf002a 0x111a0e5c43d002b 0x11320e7c0150992 0x18d40e584f91aee) (w 0x89600a84cd002a 0x10d422681191501 0x540e78225088e 0x1b1a00ac0470396)))))) (q (q (q (q (q (w 0x5c55841198882 0x73e3f687a08397 0x155443c8def0f19 0x118c15942258a16) (w 0x173453e8449006a 0xd6c2cf8adb0b8e 0x2a6c231424b803a 0x11f400e80350232)) (q (w 0x340e5824b0bb2 0x12742568b09044a 0x35c431e4035895e 0xd422485c90ba2) (w 0x72c125801d0bb2 0x12742568225001a 0x4744984035895e 0x172c29082b30236))) (q (q (w 0x72c1258d710b92 0x12742568225001a 0x14841594119895e 0x136c31387ef0b96) (w 0x92c00e811911ae 0x340e580350b3e 0x12bc24e84ad044a 0x72a00ac047002a)) (q (w 0xd62538d690932 0x73a00dc01b0395 0xdb208cc1171712 0x11a0e5c5550a16) (w 0x176c41841cf91ae 0x2c8400a8047044b 0x21d43d7424b808e 0xb1e18583e084bb)))) (q (q (q (w 0xf0c0bb819504b9 0x11e412582d7058e 0x2b6a125c047002a 0x25bc5e8832306b2) (w 0x31fc12ec5e1056a 0xb1e3a5872b022e 0x235c1acc5a1156d 0x31140bb82b51536)) (q (w 0x9ac39582c70bae 0x45c125874b008e 0x45a125c01508f2 0x4aa163c26b188a) (w 0x303c33c84ad011e 0x15341ff87df0b42 0x173c45381a70a9e 0xb1c0bb82b30b96))) (q (q (w 0x17742ed872b0616 0x92c171874b04d6 0x11c00a8479022e 0x12b40e58a06811f) (w 0x153c05583ff181e 0x173c2e882a70fd6 0xd044b58ada8257 0x4ac15988d70b42)) (q (w 0x31144538177034e 0x1d2c13581170e56 0x23c491815105c6 0xb8c2ed85dd0e96) (w 0x5402384790496 0x98c0bd8c44811f 0x92e23a87488257 0x271424780751849))))) (q (q (q (q (w 0xadc3b784eb09d2 0x1743a8875704c7 0x40c036841900c6 0x11c41882c781b6) (w 0xd6e0478117018a 0x21543a8805d04c5 0x36c20c890f0206 0x98e0478117018a)) (q (w 0x5dc1318c8d0ead 0x2c842eb89b504ba 0x113c023835b0bb6 0x2c8212ec015022e) (w 0x55c12e4225844a 0x45a12ec117011e 0x9740478263807a 0x5423a811884bb))) (q (q (w 0x54125808f09ba 0xf34023411984ba 0x171c46c424b8232 0x45c0ab824b0186) (w 0x30e08c8559011e 0x11c17183411ac5 0x55c16340c38186 0x2c0423a82250fda)) (q (w 0x30c0478015008e 0x5612580c5022e 0x196a00bc01709d9 0x1c9c279408f8472) (w 0x45c00a8297034a 0x12c400d40c38c62 0x11d40614119893e 0x177c6f285e28187)))) (q (q (q (w 0x5414b80c5056e 0x305a061c6310186 0x114415f42258196 0x19b421c423984fa) (w 0x1d22125c475003a 0x11e400a839f120e 0x1e8a12ec24b0186 0x92c23c825d087a)) (q (w 0x29b464281ca84bb 0x37bc18a827d0fbe 0x31400a80c30f5a 0x22cc00a41cb8496) (w 0x28142c342c7818a 0x35c36284190486 0x15e40c282b70ede 0x14bc16388670b5e))) (q (q (w 0x1e8c06187ad0af2 0x9743d084190396 0x31408b80150496 0x24940958208858f) (w 0x2802095c2b70ede 0x4ac32d8bfb0192 0x4ae11182b70ede 0xc446e389911099)) (q (w 0x88c15b876f0256 0x14bc16385b717d2 0x15e40c284190f4e 0x72c3d180c30f5a) (w 0x9743d08015018a 0x1e840ab824b022e 0x4ae125811704ba 0x1740c2c63f08dd))))))) (q (q (q (q (q (q (w 0xadc3b7810301fe 0x14bc24080db04fa 0x5406281170256 0x8262ac8b5c8397) (w 0x9f411287370471 0x256211cc17f01b6 0x31415b847905ca 0x4aa125c015052e)) (q (w 0x8243d7425d84c6 0x19dc4058c328413 0xafc0d482b70ede 0x1eca163c27d01b6) (w 0xdec60d424b8496 0xd6e1978b7285cb 0xb1a1b6c67f1c31 0xb1e13e886b06b6))) (q (q (w 0x15a43de871d0495 0x3140eb82c70ace 0x92e00a812b022e 0xb1e08b81570395) (w 0xb1c12582090e99 0x7e42c68b6c8413 0x37bc3ef831f0036 0xa5c104850b0aaa)) (q (w 0x72c0a880c3002a 0xdc403980368413 0x4844fd81090d9e 0x6c2568087019e) (w 0x1b9c3ef8adb0b3e 0xa5c5a7815302ee 0x30c062801504fa 0x2d7408b81cb02a2)))) (q (q (q (w 0x11e4434424b84ba 0x5414b80c5056e 0x1384060425d8496 0x1d4412e874b020e) (w 0x4ac08b80150496 0x52060c2090396 0x15e44cf410783ca 0x3042e68505020e)) (q (w 0x1d2a060c2090af2 0x72c08b8157105e 0x2822060c0c10ab2 0x288439e41078922) (w 0x89460b83110192 0x5fc4d4814f10d6 0xadc3b782090182 0x54062811704fa))) (q (q (w 0x3045c482d68183 0xf43ab414f8186 0xb5c08b812b029e 0xb5a01ec0c30182) (w 0x4ac06180c104c6 0x1dbc1b98d88829f 0x3242148419056e 0x1d5c0368c17044a)) (q (w 0x1f4401e87c3029e 0x5413e80c105ae 0x45c09580db0186 0x202c33b4015818a) (w 0xadc3b7886b109a 0x3454554403d84fa 0x30e17180468183 0xb4a062c32f0221))))) (q (q (q (q (w 0xcdc03b807f0432 0x223447180eb15f2 0xa2400a8713119e 0x122c480407782ba) (w 0x9d401a81268223 0x29a405c80970132 0xd603f815d005e 0x1a2a08bc78d0889)) (q (w 0xe62095c5790afe 0x21ba0a7c1190f1a 0x72e26a87e707fe 0x1d20f2ca270ea5) (w 0x36c42a81030ed2 0x82665082ca80eb 0xf6a10cc4db1b89 0x136c391422588f6))) (q (q (w 0x9762e484488497 0x98e03180cb0201 0x29141b888e70fe9 0x5744f4807f1492) (w 0x1134524847a84eb 0x122c26f83a106ca 0xde42ea84dd135a 0x1242163c15710c2)) (q (w 0x16ec2178ad9051e 0xb2e56184b8851f 0xa3c22e845b06f6 0x34941cd8103068a) (w 0x19dc34f86a70cd6 0x11ec26e822119b2 0x1d443a2852f002a 0xcc4197874901b6)))) (q (q (q (w 0x82c531874a851f 0x117c2df842f1476 0xa3c3a7837f15fa 0x1d2406d87510e8a) (w 0x11d421983da851f 0x36c5c0874285c7 0xdfc3a7435b81a2 0xfdc3a14377802a)) (q (w 0x21c0ae8077024e 0x1d4420c83a511d2 0x12dc34184ad02ae 0x55c58887510e8a) (w 0x1d5c1e3890306ee 0x1de1718749008e 0x1a0c277831707b1 0x2c443a88745096e))) (q (q (w 0x1dc16f87431206 0x11c3ab83c702ae 0x1de37b82e30e92 0x160a1bbc8851029) (w 0x131c34d86070736 0x1d443a2898f08be 0xe66442837f078e 0x1a6c650839b11f5)) (q (w 0xf1c3a887450766 0x1f6420584528743 0x55c18a83990742 0x2c4400a874f110a) (w 0x1dc3a486f702ae 0x11a03bc2e30eae 0x133c10342e391d6 0x26b437b4207877e)))))) (q (q (q (q (q (w 0xbe617c86f68733 0x11a1d0c4d719d1 0x55c37b428d851a 0x37fc03182088787) (w 0x12341d986f7055a 0xf9c3a8848f0e8a 0x8263a487df19d2 0x1d14156c8850735)) (q (w 0xdfc1d280150e9e 0x1fa426f80150e9e 0x1bdc1ad898f0d36 0x1d443a28209008e) (w 0x1d2403b80150e9e 0x1d5c247848d05f2 0x1ca466c40778786 0x1dc1cc4209913a))) (q (q (w 0xd6e00387d080ef 0xd44441821719dd 0xe9a10bc3130436 0x11a1ccc1150826) (w 0x66402343238646 0x6360c680468333 0x11a158c2b1008d 0xabc02343c38fc2)) (q (w 0xb7e16f8046855f 0x11a159c2b3008d 0x1f9402342b5856a 0x64e0c98046879b) (w 0x11a16ec2dd008d 0xa9c02342898512 0xaa61548046854f 0x11a145c28b008d)))) (q (q (q (w 0x654023431d863a 0x66e0cd8046832b 0xbaa0cfc19f008d 0xa5c17342eb852e) (w 0xcae14b832a85cf 0x11a155c2ab008d 0xc940234327864e 0xf664648046864b)) (q (w 0x11a1f0c88d008d 0x238c02343f7919e 0x10a643d80468817 0x11a21ec97d008d) (w 0x2754023444192de 0x11463a38046888b 0x11a229ca19008d 0x18f40234463944a))) (q (q (w 0x11f6284804688df 0x11a24cc99b008d 0x2224023449f92ee 0x12c64188046894f) (w 0x11a264cc21008d 0x2f8c02344ed8fc6 0x13ce33c804689df 0x11a27ac823008d)) (q (w 0x338c02344f79a26 0x13f6590804689f3 0x11a0d2c2970349 0xa5c02142018402) (w 0x14065d780468087 0x11a281ca11008d 0xa5c38a427984f2 0x33e14b80ce8a13))))) (q (q (q (q (w 0x11a143c287008d 0x1214023435d86ba 0x8ce14b8232890b 0x11a288ca9b008d) (w 0x4bc023451397a2 0x59e14b8166825f 0x11a14bc4e5008d 0x47c02342f585ea)) (q (w 0xff61fe8046823f 0x11a033c067008d 0x17541e7404781fa 0x78461483a481fb) (w 0x14560bc82a489cb 0x145e07580e50d71 0x147624e84ad0035 0x1c12291c0cb1bd5))) (q (q (w 0x24e4279453d95c6 0x4241db453f839e 0x5340a4875d0122 0xcfc69a86690496) (w 0xc7415943b7803a 0x10cc08b431d8516 0x1104294411788e6 0xbfe18782fe8a87)) (q (w 0x47e08f8497039d 0xaea2a3c18317b5 0x252a15dc1af173a 0x152e15d832d19f6) (w 0x19822a8c7970dc9 0x35c44364553818a 0x17bc30886130232 0x15661378c0c8aab)))) (q (q (q (w 0x906120824310cd 0x18242f5857918ed 0x16d22b3c607080a 0x1872120c25b0482) (w 0x6ac38f425b851a 0xa840bc817d0b82 0x128c11e41ab854a 0x10dc21a8016851b)) (q (w 0x1560298054802f 0x1f522b6c3150591 0x169c4a645719172 0x11622bec6090c0e) (w 0x12dc2cc83851256 0x9e616f8278870b 0x59c57e82870e9d 0x112c03f8309085a))) (q (q (w 0x35d41ba86db17e2 0x57c25280d115f2 0xc2222ccc970e92 0x8140e983750a16) (w 0x534126804d117a 0xcfc38984590c16 0x31ec25284cd14e6 0xd9441c445982be)) (q (w 0x11c175896705aa 0x13445e82050116 0xcfc305814d049a 0xb94263404d98f6) (w 0x23544a7860906ce 0x7ec64d88e50616 0x1d446ba86db0af2 0x29cc3ab84dd0e8a)))))))) (q (q (q (q (q (q (q (w 0x3443a68c970e92 0x242216acaf9003e 0x13406882d51aea 0x129426687130e9a) (w 0x1164539875702be 0x664229404d8dee 0x204417582d5839e 0x297c45086b10b96)) (q (w 0x31ec38981c9039a 0x1343aa8749000e 0x2502172c33f0c16 0x1c172874f170a) (w 0x69c02687550e92 0x892172c33f0c16 0x251c3a742258b92 0x12cc19f860b034e))) (q (q (w 0x36fa22cc4d90e92 0xf940e7823105d6 0x1ac40468371025a 0x102422c81c9039a) (w 0x86463d84ad09d2 0xcfc30587130966 0x1343a586f702ae 0x85c32482c2825b)) (q (w 0x1bdc3a282eb062a 0x29ac4ba86da8463 0x14fa22cc713042a 0x20b431c815d164e) (w 0x8ec5378a2f0916 0x1d440ab868d069a 0x2d3400385d50e26 0x1ffa2c1c2b709ba)))) (q (q (q (w 0x256a2c5c4a502c6 0x129437b844d06ca 0x111a2c5c58b0db6 0x125422683d3002e) (w 0x13340ef459d8b16 0x11341b2895b0db6 0x1bdc2ce858b092a 0xa0c022808e892b)) (q (w 0xb04110834b13ba 0x36c105828f057a 0x1d143a8804d0e86 0x175437b874909ba) (w 0x12544b68749169a 0xb0401c865a811f 0x8dc06d820b051e 0x245c27987430d62))) (q (q (w 0x140c0cf819b009a 0xc3c18a831708a6 0x12940af808f0616 0x1bdc2ea87130ea2) (w 0x25b43a48b4d092a 0x1d2c0ab8a86809b 0x66c279408f809a 0xa240e7820b8566)) (q (w 0x182c118874d038e 0x31ec09682e50d62 0x32843a1801f067e 0x1c4c06880d901b6) (w 0x192a096c44f0e8a 0x117c42a8103007e 0x2fcc24683b3025a 0x1d143a882f709ce))))) (q (q (q (q (w 0x1d2c0ab8b4d0baa 0x21d201fc08f009a 0x1d143a889c505fe 0x67c3a68157169a) (w 0x1c4c279823702ee 0x3262110c04d0e96 0x17242f386070916 0x884159830b14be)) (q (w 0x1c2278b4d0baa 0x13401f833f0966 0x66415942218512 0x884141c3230463) (w 0x66c15942218512 0x71c185820a8337 0xb94305874d0b06 0x88457c86b108b2))) (q (q (w 0x2d342ea87130512 0xfc63d833f0966 0x82e026874b089e 0x29bc1c3871117dd) (w 0x32411d86410c96 0x227c18a82171146 0x1d143a887430416 0x3fc01f808f169a)) (q (w 0x55c081805d10aa 0x196a105c04d0e96 0x22cc10b80c915a2 0x7f646681fd04fa) (w 0xeca000c37f0001 0x2c542478c2500ea 0x287414288770002 0x40c02e820b03fa)))) (q (q (q (w 0x1d143a880ff10aa 0x12d40478157169a 0x6026874b007e 0x12d4000812d108d) (w 0x1d440ab808f007e 0x1d2c5a685d50e8a 0x992000c6f7009a 0xfbc2d6403f85fe)) (q (w 0x220c303848f0e22 0x19f40ab851b062a 0x1d611d86770d22 0x12cc03a85e714bd) (w 0x17543a287510a36 0xd4411d832d0bf6 0x55c10b889f062a 0x26c30540758e96))) (q (q (w 0x3bc547829308d6 0xcb4197874309b2 0x1bdc175889f00ea 0x10cc026874b0baa) (w 0xe8203ac0010e92 0x12b4556408f89a2 0x1344d6874a8137 0xce4076809e825b)) (q (w 0x49c524822d14aa 0x1c4c229812d0916 0x1d422286f70baa 0x33a40008749011e) (w 0xce42d18b6a813f 0x23c02685d50e26 0x73c67480010e92 0x17ec389809f0646)))))) (q (q (q (q (q (w 0x295c36d408f80ea 0x27412b80b5013f 0x1ac4023830b06a2 0xdc41ef83d3140e) (w 0x12b4524836506de 0x55c2198713011e 0x1114026874b0dee 0x23e000874900ea)) (q (w 0x1d2c524836514ad 0x2d60008749009a 0x1b6c05a848b11a1 0x1bdc0ab808f02ba) (w 0x1d2a047c04d0e96 0x20ca04fc04d013e 0x57413a86b101da 0x4345798365013e))) (q (q (w 0x23c1df849d09a2 0x1bdc0008749088a 0x1414208407580ea 0xb4452289ff0e9a) (w 0xcb446f874301d2 0x16bc13385970c5e 0x15944f083d10b6e 0x11c4068844b06ca)) (q (w 0x26b416384b308fe 0x17bc0ab88610832 0x1d2c21987450ea2 0x1d5c37b84af009a) (w 0x6000874900ea 0x1d2a026c1cb029d 0x43aa82f916f2 0x4417875480eb)))) (q (q (q (w 0x1dc2578488811f 0x1d54389808f0e96 0x18c4258409f8002 0x18c46e18218816b) (w 0x27c00087550bde 0x2603a87490012 0x1d5403b808f0e95 0x16c2000c0090002)) (q (w 0xc4c133829f043e 0x1d60228c088013 0x285203bc41d00f9 0x160413383390bce) (w 0x16ba03ec215116a 0x246c1a6408f881a 0x219c02087fc813f 0x53e2658df2825b))) (q (q (w 0x375a0fec7e90f55 0x18cc258420b87f2 0xc05e86868433 0x275c30a421f84fa) (w 0x22e438742218c26 0xa3e27b800084cb 0x5f40d589bb1801 0xa942e0827f0502)) (q (w 0x328c33d41ab8542 0x1c9c26684888503 0x15dc2aa429f8946 0x24fc3d084190b5e) (w 0x17bc31485970e4e 0x26b43d042c18c62 0xd045da848b053e 0x17bc38087270582))))) (q (q (q (q (w 0x27dc400429f8c62 0x10745df42c18b2e 0x14fc31c8cf6858f 0x6560ca800085a3) (w 0x2172c5cb055d 0x231c30842f78bca 0x7d60fa800085f3 0x103417e84551821)) (q (w 0x110c120868f1166 0x5f40bf83290c76 0x10bc218827d13ea 0x1ed41d142418622) (w 0x19ec03280290732 0x90432c80890f2a 0x10c42178c0b0622 0x21ac4fa86fd0b76))) (q (q (w 0x17a4341424184fa 0x5ac1bd84130b8a 0x6bc1d183a71a0a 0xbf60328a5b0052) (w 0x17fc341841319a1 0x326c18043878bd2 0x17140b585791026 0x117457e83ef070e)) (q (w 0xbf4320857b18a2 0x19dc33d867d0d96 0x1964044885d15ae 0x22613e886b13ea) (w 0x7642e2890d1521 0x19f45a981690d96 0x5f413e83290cee 0x604433416982fe)))) (q (q (q (w 0x7660c684c88303 0x4b417ec0271a5d 0x6f40e743018ffa 0xb741448cc705a6) (w 0x1fc0168af6870f 0xfdc20586cd09e6 0x11f417182d301ca 0xe8619f828905be)) (q (w 0x9141d3c451015d 0x1fc2798097037a 0x39436683c3093e 0xa2440882d301d6) (w 0x2440e943bf867e 0x13640b7814d0406 0x93c64e416f867e 0x8962568225008e))) (q (q (w 0x21c0b78701000e 0xb6c162824b167e 0x1c3419f86f50512 0xf7e23d8380849f) (w 0x110e3ef895d0b46 0x4ce26d89e90265 0x2e1c159802d0161 0xf7c16886390236)) (q (w 0x1f7c099811f026e 0x1c04366807f000e 0x93c07780eb01ca 0xe8438683bf05ba) (w 0x13740ac86d5067e 0x4de37a81510512 0x2bf4252842d0895 0x1bd408f8ceb005e))))))) (q (q (q (q (q (q (w 0x3bc38080d1099a 0x93e07280eb0d9a 0x10ac57e837f1349 0x34425282110002) (w 0x1c0407280eb0d9a 0x544383824f01de 0xb6a108c1370e06 0xcfc10884ed1596)) (q (w 0x1c0c0a88289099a 0xa245bd4137826e 0x84416e88108423 0x21c11242118512) (w 0x5bc3db8c0f047a 0xb14171824b09da 0x1cac373833f1746 0x54c0a882890422))) (q (q (w 0xe9a0b7c13702ae 0x2c340e9849f012e 0x1fc0758289059a 0x29c22142119a5a) (w 0xcfc14482d305be 0x13cc0e78230814f 0x8f409980a7044b 0x84416982df0f6e)) (q (w 0x1fc19f872b0512 0xf32053c0ef1a5a 0xcfc05382dd070e 0x13ca053c6e71a5a) (w 0x331c16981bd03b2 0xcfc14482dd070e 0x8461e9844a83b3 0x93e00889f109fe)))) (q (q (q (w 0x172412785a30449 0x3c266893f1682 0x954675807a844b 0x67c27984990142) (w 0x3c1598199005a 0x1ffc1cb84068333 0x24c403d811b17da 0x6640e780a104aa)) (q (w 0x1ee00784cd0c36 0x13cc0e7808b13bd 0x894007807b1ae2 0x1ee0a884cd0cd2) (w 0x2fc41f2835d0b21 0x3e046800f06e2 0x108c1e98079006d 0xaac0468561001e))) (q (q (w 0x27c404681270646 0xb7c166807b0022 0x19a40ec8a730512 0x133407580e5040a) (w 0x54c0ab816f014e 0x3e19f8151026e 0x52c52a811b0895 0x9342e4851105ca)) (q (w 0xb4c4bd8aff1222 0x3ac07281d9001e 0x29c14484cd067e 0x4dc0a9815702de) (w 0x33f44df400f82a2 0x1ee5618a5c8023 0x35b40fd84130616 0x9ac25285031116))))) (q (q (q (q (w 0x1c2438787010af2 0x426e86fd0e0a 0xb54109408b803e 0x165c6f38643046e) (w 0x15e44df8c631ada 0x1f603e800104d6 0x2fc42b181c902d9 0x2fb401a84a5008e)) (q (w 0x1f437482f500fe 0x74143852f13a2 0x13341008001002a 0x236144833f07e6) (w 0x12940238bd717c9 0xbd403f8bed006a 0x23400e84cd0de2 0x54c539833f0402))) (q (q (w 0x39410082050116 0xcfc1f98a7301de 0x3c14381510512 0x4cc03e403581a2) (w 0x34b403f823d0f72 0x1cac3d987b70f5e 0x540a981570dce 0x80407782870a5e)) (q (w 0x11e0078035067e 0x1c099807d0e1d 0x1c0c0ac86d500fe 0x1c1438487010d9a) (w 0x80402386f50e1a 0xa2419f83f301ca 0x3c143852f002a 0x81201ac03501de)))) (q (q (q (w 0x22f40e781090462 0x2e8c26681710292 0xa2419f83f31b26 0x11e007803502a2) (w 0x1b5412584030a7d 0x544162870302b2 0x92c04d8c0e80fb 0x1f40a981570dce)) (q (w 0x2e8c1628171039e 0xa24023833f1b26 0x3e007803502a2 0xd636a81570dcd) (w 0x11e0a981590e05 0x6a03ec0070ee5 0x145a045c4cf09aa 0x11c01a408d81de))) (q (q (w 0x28600a89a0806b 0x12c2053c161029d 0x15a46f3413385f6 0x52e00a8a5e826f) (w 0x8ba0a7c01d06b9 0x15a4213416f82ba 0x6600c829682e3 0x47a0ccc015102d)) (q (w 0x57429f411f82ba 0x5f60be83288393 0x22620ecc57f0b59 0x51417242018a0e) (w 0x20a2c5cb0816 0x63c000422584e6 0x6360c68000831f 0x2117c55b0001)))))) (q (q (q (q (q (w 0xb8400042318aae 0x9361388000846f 0x20f5c1eb0001 0x1c4000407380e6) (w 0x64e0c9800080e3 0x2127c2dd0001 0x6f400041ed83da 0x6fe0df8000837b)) (q (w 0x20e2c1c50001 0x64400041c38386 0x65e0cb80008323 0x20e0c1c10001) (w 0x7bc00040c38186 0x7de0fb800083df 0x742000c1f30001 0x75c0e941d183ae))) (q (q (w 0x68e0eb81a283a7 0xba203cc1d700f1 0x75c2b141f383ae 0x9ce0eb856084e3) (w 0xbaa14bc1d70abd 0x291c1a641d783ae 0x136453c42ab869e 0xb360ca8528858b)) (q (w 0x153a0eac1d50001 0x2fc3ca42d18386 0xb4e18a885a817f 0x290a063c0c70dd1) (w 0x98c5fd42d5886e 0x2022c04506fe 0x1cc05c42dd8322 0xa0a170c081044a)))) (q (q (q (w 0x16840cc42838b96 0xc8c69f42e38682 0x4e609883390272 0xf0c2888d7109e5) (w 0x1f3400a87c485d3 0xed44f789b885d7 0x966219825885eb 0xbee3778df1125d)) (q (w 0xdfc17d43299a8e 0xb458b435d8f92 0xe1e34a8b58805b 0x108c250836f1b9d) (w 0x13345eb8910872f 0x15dc13585b10b2e 0x1c34717877f072e 0xdbc12c87ab0f92))) (q (q (w 0x1eaa1cbc4790942 0x964386839706ba 0xd7623c84a106de 0xdfc386808705f5) (w 0xdbc12c87ab0f92 0xca41f284790942 0x1eac38687c906fe 0x11e4250836f04b2)) (q (w 0x166404743978772 0x40c0598df0811f 0xdc06d8361013a 0x93c0f681eb0efe) (w 0xb5410982cd0a26 0x65418e8bf10896 0x9643d5873b1106 0x2ce2f484790e1a))))) (q (q (q (q (w 0x1dfc25980d112e9 0x1a54206868a83d7 0x1741cd864b0d36 0xc2c09341ed80c6) (w 0x1bbc60d81630c12 0x1f3426e82c7011e 0x1f5405982d58f32 0x7ac57e40b388f2)) (q (w 0xdfc39d88ef0fae 0xc761268ab483d7 0x1bbc16a842f03d5 0x16343ea80b302a6) (w 0xe5c2bb858903f2 0x1c341dc83c70652 0xd743d587c906fe 0x12841b7825908f2))) (q (q (w 0x7e42c681668167 0x8c418f82cd0b12 0xee4250850b076a 0x15c20f5c36f0166) (w 0xad216ac70d034a 0x78c1a881770616 0x9ac16a828703e6 0x9643d581eb00da)) (q (w 0x2cc38684a106de 0xde40db41eb88f2 0x714325854f0d2a 0x112c21b83610072) (w 0xa8c07d80cb0192 0xe63cc873b04fa 0x12c02780b11b05 0xe43bf82d111f2)))) (q (q (q (w 0x16240fc8177032e 0xc7c1ab82cd0a52 0x143c1e383b50462 0x54428583b906de) (w 0x21c11983e48073 0x5440a986ef0846 0x1eac38681a503d6 0x11e4250836f04b2)) (q (w 0x7cc289404f8166 0x347c6c141a58896 0x67c28f82050092 0x7e422581a5086e) (w 0x7ac01c81510b12 0x13c143850b0e1a 0xdbc12c84790166 0x21c4f3404f8942))) (q (q (w 0x96438681eb0072 0x142c295817708f2 0x128402783e50166 0x351c6c1403986de) (w 0xee438681eb0072 0x144c225403988f2 0x23bc29888b2809f 0x1c3a059c5bf01b6)) (q (w 0x9c0c441a5800e 0xdd457287ae8313 0x122c49380e702ea 0x1cac26c8b5f1516) (w 0x125a0bac5f30866 0x13cc08d86e7023a 0x172c14187970566 0x29f409c820f0c5e))))))))) (q (q (q (q (q (q (q (q (w 0x13542f9872b0a1e 0x12b460787e707fe 0x81c2198175088e 0x39c102411b802a) (w 0x17cc08d87af06ea 0x303c3f3838b124e 0x541038447095a 0x113208dc4330f6e)) (q (w 0x13208ec4ad06de 0x170442f404d8866 0x6bc4a589eb0b2e 0x142c0cb88ca8273) (w 0xdd449341758462 0xa440e08204836f 0x8120f5c811101e 0x534084810b1b6e))) (q (q (w 0xf2c52e41498292 0x83e0ca84a683f3 0x26ac567818119e1 0x9f43df812d0696) (w 0x313c10241818662 0xac014865884b3 0x22612080888507 0x1964426831102f9)) (q (w 0x9061888e1482fb 0xa8e22e83ef08b5 0xb460b981370b5d 0x307216acaab14b9) (w 0x33b4303890d12c6 0x24d2194c31515b2 0x306a1abc1c30462 0x17b4225435d8826)))) (q (q (q (w 0x2842558371037a 0x286318833f1ac2 0x2860508d2d03d5 0x2141b0c0711571) (w 0x25d4102838b844a 0x1c7a1cbc15d18f6 0x282001c0030192 0xe5453c40a1846e)) (q (w 0x1ae0358518872b 0xe862628adf1735 0xe9e3e58e2f0f01 0x2c121dac3bb0e0d) (w 0x1f5c2e1842f0a46 0x2dc16780ae8773 0x165c12985b504ae 0xefe0c683d88777))) (q (q (w 0xefa1e1c6471a2d 0x8821dfc24f064a 0x88621e83bf051e 0x136419f80ef0371) (w 0x742f782208373 0x37d41d94221849e 0x7dc0ca855c851f 0x2e3c37343bf83de)) (q (w 0xf3606883528797 0xadc3b780d30785 0x9ec0c982b287b3 0x34407682bd040a) (w 0xfbc40242bd888a 0x31941e883051042 0xcc431785970b5e 0xadc3b7832d065e))))) (q (q (q (q (w 0x2c2182c47f0966 0x814204807f00e6 0x165c12980ed0b6a 0xcb41a3862f1b0a) (w 0x1bea1efc4d902a2 0x7fa1f2c157001e 0xcbc66c855318b2 0x22dc18a8217069a)) (q (w 0x21c04a801a83ff 0x6a04aca35016e 0x2541f9c4230842 0x90c2cc85748807) (w 0xb1c5c7834b0b02 0x2974724440b84de 0x26f4205864f07d2 0xfa60138567136e))) (q (q (w 0xb1c09585811bf9 0x8432c440b883a 0x8614189b30046 0x31241d2811506ed) (w 0x8e1bf8419070a 0x219c11281a703dd 0xa0e00e832d0672 0xadc3b7814301fd)) (q (w 0xcbc133884e8287 0x9f4673868d109a 0xdde0ab88091a42 0x2b4433b80c90285) (w 0x85c27084048287 0x108e2d48da88843 0x904150860d14dd 0x10ae15184b8884f)))) (q (q (q (w 0x9f40d6842103cd 0x6b618188b7004e 0x280c0158d67030d 0xae2bc8a390a0e) (w 0xfec11a83d70849 0x8940c3c0850172 0x8420c8d6a83cf 0x2e211ac2b70ede)) (q (w 0x10860ae8085044a 0x71403880ed1979 0x165c4a140ed871e 0x105620a89bd0822) (w 0x194a1eac22507a9 0x9c0668301018a 0x10de32389a2885b 0x86c0b8443d8446))) (q (q (w 0x15642748963065e 0x9bc20f8d9b15d2 0x15e40c4417182b2 0x19f46318ad70482) (w 0x271410b825f0cce 0x62618a81570d1a 0x190220fc21f0859 0x2182216c66b1a4a)) (q (w 0x196a221cb13184a 0x68465185bb177a 0xc542bc83c5129e 0x25c12682548343) (w 0x6fe2d081bf0682 0x18aa1e2c3dd1721 0xcb406883790e5a 0x114661a8c3f0a96)))))) (q (q (q (q (q (w 0x2ea2229c6390371 0x261415944558b12 0x66e191819a88b3 0xc8e0e7851117c9) (w 0x9b44c180fd106d 0x16d41388d8088d7 0x107407e88a7115a 0x2e5a07ec5d504da)) (q (w 0x1b420683a507e2 0x179c0b589ca84db 0x1954315867d019a 0xcb41978331195e) (w 0x2514181845119b2 0x9ac58e827d07d6 0x9c62d982d0819b 0xcbc25b8c3f02d1))) (q (q (w 0x21c405f82fd0302 0x22dc18a8945004e 0x9f443589f50606 0x134c086811e817f) (w 0x8fc4df818a821b 0x199c17f8caf0486 0x1a344e28251062e 0x5a61358c7102ae)) (q (w 0x35b430481f908b5 0x16042dd85e91116 0x62e1358317116a 0xb2a0fcc2b90419) (w 0x32bc4e9420d92c6 0x1b44e6406180c2 0x1cf4628820d068a 0x3364353832f04d6)))) (q (q (q (w 0x191a106c0db0316 0x8345a981e10ed2 0x18406d818b19b2 0x62c030814104d6) (w 0x248a030c0db04d6 0x62e1f58317001e 0x8364a2800f069d 0xf2121c33f0f01)) (q (w 0xf6198832f062a 0xf0a128c301116d 0x18bc07f832d0192 0x16bc53c859701a2) (w 0x1744de83d106f2 0xb2e219881d00c6 0x141c10d86bd1985 0x124c575808f0d4a))) (q (q (w 0x12cc23f82cb13c2 0x10644d6815710c2 0x1dd423287790df6 0x17bc2fd876f089e) (w 0x1bc63e84928437 0x4b468b86510d3e 0x842fd8707060a 0x218423f85ef17b2)) (q (w 0x312037c41909d6 0x124c4b186a104ce 0x88c16583d913c2 0x2184275847f00de) (w 0x106401085ef0bf6 0x6c6b88cb480df 0x1bc01a84af0fbe 0xf7a062c5ef003a))))) (q (q (q (q (w 0x217418081210212 0xd45d08087109a 0x1064037815102ae 0x152406284ab0bde) (w 0x165c004814280df 0xf64196832f0c5e 0x9f456788090446 0x21b4525816e818b)) (q (w 0x12bc2f784331ae2 0xf7c0738d848243 0xa0a0a1c151065a 0x361432c807102ee) (w 0x1ff406880f5072a 0x54401a81210286 0x1ecc3d88703018a 0x13642f7801d00de))) (q (q (w 0x1dbc2ea82e70436 0x141415385d280df 0x201c2318aeb077e 0x95c2bb83d10c2e) (w 0x17542cb8c0d0b5e 0x11fc24584190ede 0x23c2088806818b 0x185c3bb85770a0e)) (q (w 0x18bc19c832515e2 0x12cc40e8059018a 0x26b4430848b08fe 0x1de437d841907ca) (w 0x10cc227877508ca 0x1bc2f7876f003a 0x26f429982f0818b 0x23c2d789e10636)))) (q (q (q (w 0xc2c12f86170aee 0xc141a6809f069e 0x2184275848b08fe 0x50e20c85ef0bf6) (w 0x2e4c3ef81210f19 0x544153c5010507 0x1c1c5ec86d50286 0x17a165c5ef003a)) (q (w 0x19dc323866b01ae 0x18bc2cb8c6519b2 0x17e196832f0662 0x191c12f849b0cf5) (w 0x34c6738c71013e 0x207402e806300be 0x17bc21984190286 0x168c00d40d782ae))) (q (q (w 0x7243ef87dd07ba 0x17bc00e8b93064e 0x22ec53c4143895e 0xb2a168c379073a) (w 0x314037876f01ae 0xb2e2a485d50c72 0x50e19681430c5d 0x50a165c4d90595)) (q (w 0x13e20a1c4d90bde 0x1f7c0ae81210f1a 0x1a43738b93095e 0x136400e8433103a) (w 0x201414187ae85e3 0x1b9c0a1834f0b56 0x74178841d05a2 0xa9c01a414389b2))))))) (q (q (q (q (q (q (w 0x1c0c26c814302a2 0x1bc00e82cb0f62 0x12c2141c5d50c72 0x2af2153c28300de) (w 0xb2e589848b091a 0x1064227886109d6 0xd1c476862c85e3 0x94418142fd865a)) (q (w 0xc06112891884a3 0x189c04c83f90672 0xc1600e8aa90c56 0xc5e03880730409) (w 0xce409e822513f1 0x47c18b83bb0c5a 0xd417e8251088a 0x1c3c26c82f102a2))) (q (q (w 0x7437d8419054e 0x47e2a482830ede 0x3143c08b131579 0x122c2a4876f089e) (w 0x55c43089ad08fe 0xc32340c5823e 0x3034004834319b2 0x3484196862d0b2e)) (q (w 0x2184259827d07b2 0x141c345400982ae 0x201c3498aeb06fa 0x16bc63283d119b2) (w 0x11fc196862d0b2e 0xea4249413d8966 0x1aac33b84bb061e 0x27c1cd825f0d46)))) (q (q (q (w 0x11fc0698ce718e2 0x1a2a04fc15710c2 0x33642bc83ef0d26 0x2c4c45a85af100e) (w 0x18b43e585e70b2e 0x27c196813d0c56 0x18c062800901ae 0x11fc259881d00ba)) (q (w 0x113c4d6841910c2 0x1524141876f0866 0xa04fc11f02ae 0x1ee418a81ff042e) (w 0x1dbc03788091a42 0x1c0c3ba87b10f66 0x5741dd406f813e 0x1b9c40e8059018b))) (q (q (w 0x2da06bc597171e 0xacc0ae811f932a 0xae40ca810300b2 0xb44402853b0f5e) (w 0x2e3c37380d70812 0x18b42e5859704a6 0x74219832d0c56 0x35e3ba87b109b2)) (q (w 0x65418b818712bd 0x3443d7844502ba 0xc2c01582570dce 0xd3c3fd8d030556) (w 0x50c3dc80d7069a 0x1ec4141876f00de 0x1c0c3d9877509b2 0x154c3fe402b813e))))) (q (q (q (q (w 0x22dc4a780f50196 0x1be45a83150606 0x10240e48249016d 0x181c12983bb0916) (w 0x7419683450c5a 0x6340f340b782a2 0x741a08339039e 0x102408f82bc81af)) (q (w 0x18b412983bb029a 0x6418b80b701ae 0x179c2f787b900de 0xac0a88035060a) (w 0x1ecc3ba870309b2 0xae141801d013e 0x464524836511a5 0xa4c488837907fe))) (q (q (w 0x114c01585ef0866 0x27e26c802b0baa 0x36142cb815d0795 0x17bc19f80ef1222) (w 0x27c01585d508a6 0x21c1b0402b89b2 0x27e13a801b040a 0x207452982d117bd)) (q (w 0x2de2198103020a 0xfea04fc15d013d 0xfd462b411f80fe 0x11cc21983a10e4a) (w 0xc5c08f402b8056 0x4f60cb8c4c823f 0x12bc0a1c01d1969 0x10cc5b44187837e)))) (q (q (q (w 0x946436816e83ff 0x17bc5ec8be50dbe 0x5546ee4253803a 0x6c1ee8a4882ab) (w 0x17bc5f287df1676 0xa0e00e81190056 0x3443fe81ff04a5 0xe240cc8471065a)) (q (w 0x10cc25782830b3e 0x3b40b741ff8056 0x2cec2bb82c70dce 0x7fc2578be510da) (w 0x3b600e802b0bde 0xb8c4cc8215083d 0x1bec45b8315109a 0x18e4297870f0e12))) (q (q (w 0xcca0ffc01d0baa 0x179c5378003129e 0x52c12f805d00c6 0xcb43468217103a) (w 0x106444f831502ae 0x7fc3b784330f02 0xe07686c30056 0x840ab82230011)) (q (w 0x219c09682348013 0x18e4004406381a6 0x34e36185d50013 0x4b60a587350aa5) (w 0x7fc3b780d30005 0x1ff2001c0ed0056 0x4b2129c89d01ea 0x266410a8253065a)))))) (q (q (q (q (q (w 0xc5418180cb05c6 0xc3ba87b9116e 0x18e401581ff0d86 0xe00e85d501da) (w 0x22cc19681a703e1 0xe2423880d10ffa 0x2082076c4330b3e 0xe02096cc1b080a)) (q (w 0x24f400e84390fbe 0xac0f8c43308e6 0xa4410240038006 0x3a423882db071e) (w 0x17ec22941ff8386 0x6a148c5d50507 0xa9e52483710fbe 0x2cec102858f021d))) (q (q (w 0x11c419e8337071e 0x17bc21980e903fe 0x464153801d0232 0x175422980030056) (w 0x120c275410f8006 0x43c1c4829283ff 0x43e001802b0866 0xa9e387884b0e09)) (q (w 0xe0018c97021d 0x292410283710035 0x2da422287df0a3a 0xe001802b0866) (w 0x1cc0408225015d 0x39c203820504ee 0x292c098813f0672 0x741c484710b3e)))) (q (q (q (w 0x10cc001859f0332 0xe01581f10056 0xae61f8a9d0271 0xc2f789db0c5d) (w 0x1c3c004878080e7 0x1c1a004c76f0baa 0x1cc015832d192a 0x152400485ef0436)) (q (w 0xaa039c0030866 0x1ee43ba87b10bde 0xae001843300e6 0x269c1c980cd0df5) (w 0x1ec2057c00300e7 0x18e4057877508a2 0xac2fd80030baa 0x10640ab89e48057))) (q (q (w 0x33621986fb015f 0x2f6436a82e30285 0xac07681190bde 0x164c4148470821f) (w 0x22ac03689e506f2 0x4642198419021e 0x24015800301da 0x2600180cd0a92)) (q (w 0x12bc1718b6904a1 0x1ee438180fd0dce 0xc01584330012 0x18e40394009803a) (w 0xc00485fb0baa 0xf601e843a8057 0xac3d987750e06 0x2e5a004c0030012))))) (q (q (q (q (w 0x1c3c2f784190642 0xc21980af0006 0x2eb4492402b8012 0x3bc407407380da) (w 0x75c13588a7034e 0xc2ea802b0e06 0x2600482910012 0x13f2015c295103d)) (q (w 0x2438780ed83e6 0x2da077c5d50006 0xc0368157149e 0x1dbc00480ef019a) (w 0x3c01540b78006 0x1c3c2f7841904d6 0x2dc0018433015e 0xd040a2402b8012))) (q (q (w 0x2e5c2cb862d0c4e 0x18e400481f30832 0x1754001802b0bf6 0x106472240af803a) (w 0xcfc00185d50c72 0xae01585fb015e 0xad2057c5d501d9 0x30dc0bb87b10646)) (q (w 0x24036826b188a 0x1dd438185d503e6 0x2de00e802b0006 0x32bc05e89af01c5) (w 0x9ac4928103114e 0x1b415b8787001e 0xc00480b70e06 0xe4b6802b089e)))) (q (q (q (w 0xa004c78d1491 0x26ec5d8400389b2 0x32bc177821d047e 0x248c4538c45069e) (w 0x2512015c92504d6 0x52205bcb9719fa 0x7403f80850672 0x1bbc12b809e819b)) (q (w 0xe540098559181a 0x1f7c00d82f5142e 0xf9c3e4859909b2 0x16245638a48813f) (w 0xb8c00d8b3b05ea 0x137404f84d90fbe 0x278400e83e70bde 0x1e643e685fb0916))) (q (q (w 0x48416386ee813f 0x744ec87df0036 0x27e04f83c707a2 0x27c23f89030e19) (w 0x32f204fc48b1516 0xd42071c0710382 0x2fe422340ef851e 0x1f02087c433089e)) (q (w 0x167c00481219466 0x1064639862d0b2e 0x13643ef810f02ae 0x157412481f68263) (w 0x242d28c830096 0x1f7c16283ff072a 0x2914090400989b2 0x18b42cb8009142e)))))))) (q (q (q (q (q (q (w 0xb9c0988c7309b2 0x43c0ab84190372 0x12e11885268013 0x122c3ea86390011) (w 0x213a004c09f09ba 0xc0c1978267004e 0x227c1a88acf10ba 0x2204fc27d062a)) (q (w 0x135c1e44009951a 0x1c340d88008821f 0x48626c82e28013 0x742004ca8d0011) (w 0x46c16b4131848a 0x4fe0ae80ce8273 0x1edc239843311fd 0x812004c009151a))) (q (q (w 0x58c1fd840300fe 0x21c00d4143862e 0x58c6a381430172 0x93468540b9862e) (w 0x51618c85148287 0x45a08dc4750235 0x26b208bc4bd0986 0x1c343db81998012)) (q (w 0x6e600e82128363 0x21b20e0c01d1141 0x740e741d1803a 0x84e00e8428839f) (w 0x11ba10dc01d1331 0x74613421d803a 0x92600e84f2848b 0x25d2128c01d0951)))) (q (q (q (w 0x746dd4267803a 0xa4600e8dac84ef 0xce213cc01d04f1 0x7404942ab803a) (w 0x2b600e80ac8127 0x12220e4c01d0391 0x740a442b9803a 0xaf600e83968293)) (q (w 0x432168c01d05d1 0x25b40d8401d803a 0xbe40e58118821b 0x72e23a810c8363) (w 0x6c216dc22f0bbd 0xb6c0d8c5ef0866 0xb6e0e5810d0c62 0x2d1c5b180e70d99))) (q (q (w 0x11241ed878d0116 0x39e1038433036e 0x66408680150396 0xb9c572870485cf) (w 0x240cc82db0e1e 0x136318804c8013 0x2a243f34199840e 0x81c22483650f1a)) (q (w 0xb6e219806d002a 0x55c54188bb0d31 0x5421982db040e 0x540cc42db80da) (w 0x66414b880c8333 0x540734199802a 0x324c38240e785b6 0x1c1c0cc870f01ce))))) (q (q (q (q (w 0x43400482db002a 0x1340d840098396 0x43400a82070c62 0x4e4086404d8396) (w 0x72c004804d16f2 0x4243794009821a 0x33a026c0b90eba 0xdd429583090062)) (q (w 0x1a5a018c2050466 0x167c28e40e78072 0x4362788ba28213 0xd5209cc96501fd) (w 0x12cc28380d108ae 0x2c4c4c780ee8333 0x29d458880db02ae 0x1e6428487d5062a))) (q (q (w 0x1c343bf81570f9a 0x27820d8c0090f56 0x12d44d681cb937a 0x1f343cc87e906fe) (w 0x1dfc06d87c91aca 0x6c400487ab0e1a 0x1dfc0d887c9013e 0x1c340ab87cd0f32)) (q (w 0xb6e3fc862a8363 0x122c27484b3067e 0x12a173c1570832 0xb9c44a404b8a16) (w 0x18e40d8815708f6 0x243d5850909ba 0x72a0d8c7c90e1a 0x1e6427484b5096e)))) (q (q (q (w 0xdfc20c81570f9a 0x72e4d680090f56 0xe941d9805d0271 0xdfc0ab8b11131e) (w 0xe6c4b28dfe8273 0x2c4425b8c250766 0x35427482e782ae 0x72c589813901b2)) (q (w 0x1eac3e687990832 0x6620e5c1570012 0x72c0d84199867e 0xf9c03d41b18e1a) (w 0x1e643e080e70eba 0x72e18a87b70f9a 0x2d3c0c18a990ced 0x29d43e687990396))) (q (q (w 0xcc413e80ff0192 0x243d580db113a 0x1a9c4d141838efe 0x72c1d581828397) (w 0x60e3e6877f062a 0x32c0648ac1086d 0x36c3e6879901fe 0xc5400487ab0efe)) (q (w 0x13411281668397 0x21c01c87c10472 0x243d587cd0eba 0x246201cc4a50faa) (w 0xe340b7832b044e 0x167c04c8643080e 0x1bbc1f981df0072 0x13343e481cb02a6)))))) (q (q (q (q (w 0x1f7c3db84a502be 0x14240d8877f0faa 0x243d5870d0f92 0x11543ef8de0809b) (w 0xaac5a08b7704a2 0x72e31984a30f0a 0x1eac06d818303f9 0xc0a0c1c77f0012)) (q (w 0x2b0c25c86a90c7e 0x7f411cc1b5062a 0xfcc27d803907ce 0x1e640c181530dde) (w 0x1f540af84a501b6 0x1edc00487ab0efe 0x1340e584cd0fbe 0xe60d887b70e1a))) (q (q (w 0x13601c81b11c11 0x39c01885410eb9 0x1bba0c1c4a50a16 0x72e12b826f0172) (w 0x60c3e08b1d1146 0x7f663d815f0fbe 0x1edc0a8804d0305 0x1f7c01c8c7b0362)) (q (w 0x34d4041875c8307 0x70412282670b3e 0x6fc05c82250b22 0xfcc0c187c1163a) (w 0x129463d87df0dde 0x1f5401c870d02a6 0x6c43db84cd009a 0xe40d887b703fa)))) (q (q (q (w 0x1532041c04d0faa 0x2e628581c30462 0x15b2041c0830f91 0x72c1a841838af2) (w 0x70618a87b71246 0x2c1ba8bf10061 0x7040a986ef076e 0x129463d815f0fbe)) (q (w 0x1edc266852f0faa 0x72e63d80308383 0x13404181c10071 0x33a0e0c1b10e1a) (w 0xedc1f9807f05c2 0x58426684a50fbe 0xbec0e087c1163a 0x1343ea870d06fe))) (q (q (w 0x20c29780090f56 0xe60d887b70072 0x2cba026c37504b9 0x166444340838676) (w 0x6c62db85b50256 0xfec01b83710849 0x8941708081031e 0x2062bd8140806f)) (q (w 0x25a20a0c1d31bc5 0x63e1bf85ef0c62 0xae20e0c29f0f59 0x1c1c0ab84191526) (w 0x543d887cb095e 0x3a7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8560081975006121230376),(1,1761401),(2,16644776003),(3,16979533911),(4,14429388853),(6,15302590611),(7,12281348129),(8,309517050082090917953225981993),(10,2040039),(11,14161658060),(12,999887088072663092),(13,14631420108),(14,14698029108),(16,53330005368837),(17,2535603289866379121745986811609113),(21,262463237596957284799214665734),(22,8560320695475333308549),(24,623990999141923797274878591029),(26,15033565217),(27,67706229192524401388593192),(28,16643981365),(30,4612163430228016046105),(31,123617277219021112790482961),(33,1139466786656657432),(34,14456794668666924536489712367167520786),(35,15032655889),(36,1044962122310688903),(37,1062976521021718568),(38,138004078985349),(39,990899682510405684),(40,125354057506916),(42,896320791733747847),(45,391835709717291015),(47,2787895338172493634067583933313089390826799108),(48,309517049897731568005300953113),(49,30831187347776760631853081),(51,8744788131264694026292),(53,56628540153873),(55,309521885969800785660282675225),(56,79723788034088),(57,238717171281428505),(58,262464748901864310168371920935),(59,120957016678417),(60,9664798761),(61,309517049897767603400799174716),(62,1139528365683712054),(64,8052379082234613485014668005416964),(65,8301967178909223223446),(68,20771337607268081705774499539674497048),(69,14967038156),(70,100615448461398),(71,7248601167),(73,1017928976788996268),(74,65894131807253458274287751),(77,112712559624337),(79,2535563674878206124306501460033561),(80,9335174020761832390696),(83,1153045214430617745),(85,14698381472),(86,932339691604361358),(87,1139510769403461673),(89,3800475183379724541977),(90,16980582452),(91,309517049307305146660197597225),(92,1071983720276615208),(95,2535563673064448460003083507015704),(96,1153058958997176519),(97,136901613223976),(98,8818579618302495096912),(99,125354191388688),(102,999887088273989773),(103,9298149899636374077493),(105,623989484110279029072083722265),(107,67706893275311054931787816),(112,1992356458997481521156),(113,7305734894393895215144),(115,125909182554232),(116,118209782145156),(118,1139547057380818985),(119,262470492037476332793326157856),(120,1139537163924217958),(126,1040398037127733265),(131,12839496884085584511052),(132,16040911069),(134,7969916785530559053974),(135,125909048418501),(136,125908577984605),(137,16980312211),(138,68727664648261),(139,1031448024693047511),(140,16980353230),(141,9187487473229777272928),(142,15369699533),(143,62568405139627220013195304),(144,127008627155119),(149,1459235006060298310),(150,170158797678747556601492693161788345565230),(151,103365100068916),(152,1035927981732978729),(153,139104932888628),(154,136901412257846),(155,4095636594410358423596),(156,170158797820741757707835094579167331819542),(157,56629546836000),(158,1031404038388752424),(159,9298149899635367444533),(160,621515419966475741585923424297),(161,6457081081462711713832),(162,562979093499682836),(163,68725651234869),(164,8191210147224979947652),(165,9298285040065083850942),(167,8560320698770512724020),(170,53327991832593),(173,1824010627857973264),(178,1182075622925584638699248678375628351238979588),(179,9298172444023595302965),(180,309517049934625056152518729753),(181,224307217989731),(182,8560329705974331129990),(183,120958896709766),(184,56081603026961),(185,68724845813801),(186,127008962027560),(190,2535563670040953260794049395326994),(192,32039744250527063038402607),(193,68726255165460),(194,16948995721480942823127809714049687558),(195,139103724249128),(196,309517049934625056152585830425),(197,100613702918185),(198,95118829191208),(199,1139547601835319318),(200,125905692565544),(201,90718635196456),(202,125905154768936),(203,125905155432488),(204,6751972257271028310039),(205,125906028175412),(206,47832447131655),(207,125905155432500),(208,2535563674576122337931026017665064),(209,1026915284114505769),(210,68177841807384),(213,262474420603596157827177324564),(214,2535563673971511854171121753849880),(216,2535563674877947932951410322718768),(218,463918594066161671),(219,125908578656389),(220,12483674284),(221,972846245767192617),(222,100617059360808),(223,127005338247208),(224,136903559970902),(225,127005875298344),(226,127004801294376),(228,120957957185588),(229,623990999141923809920201834549),(231,12685000756),(232,16980091054),(233,136904231059558),(234,4706088535477877643378293350645800),(235,136351857418281),(236,1459235006060216369),(239,1013431976446263441),(242,360322608497287190),(243,554653963496684378539074584616),(244,463923544016216089),(245,828762946817523752),(246,2150183033198569302710008221417481),(247,6789194543930004275240),(248,15503990999),(249,136351858475049),(250,8560118003803140194344),(251,8560118009300832550952),(252,982950687764422531200430972951),(253,3911164658871674519556),(255,307041169856022777004009472032),(256,463926289104052231),(258,9798992004),(259,126458535805143),(260,14905532219788546711584),(261,1044962122311278799),(262,824227455446679593),(263,1031425482018947112),(264,120960373629133),(265,139100905914420),(267,68723033874464),(268,16980385844),(269,140752387948716),(270,101167016558644),(271,262474117966281354402810994707),(272,1153060605109108776),(273,30238717452295),(274,97318390079528),(279,136904835899432),(280,128108608659496),(281,1135037412990517301),(282,252569086494723791718059229190),(283,136901614297128),(284,20771276760041689377269297991265984537),(286,1139533865389334624),(288,68723436593172),(289,138551283908662),(291,1139536064412590180),(292,11678351412),(293,932349587208978577),(294,97318524297256),(295,101717106917416),(297,4611965271844411613205),(300,8707894651361397194886),(301,10067533876),(304,68722496970784),(305,29138736037893),(306,1134936245907226648),(307,999899734134145169),(308,309517050119137544430961369105),(310,5301936153),(312,309517654581970785604282425352),(313,136355080093737),(314,118211325599877),(315,16980435169),(316,139104932519988),(320,122106119953543011462660140),(321,1117015867320098941),(323,127008962437172),(324,12282388532),(325,12550823988),(326,1139532216121892960),(327,32039854985043497655418929),(328,140754468946094),(329,999917328870719671),(330,12683911200),(331,128108541542441),(332,548905),(337,47834259382294),(339,1135032456597438488),(340,101716839407668),(341,1564844),(342,14647178713120188342281),(343,103366442500148),(344,101167016476724),(345,103366039732276),(346,103366442385460),(348,139104932839644),(349,463909248687333417),(350,8191178609931953668136),(352,1139547610963214416),(353,2028404386586195586886435954958342),(354,14430027926),(355,884753),(356,563009331076177940),(357,4361027581835043802248454253068320),(358,8560320698773867495464),(359,131406673617037),(360,932346288942391348),(361,68725651185684),(362,2535603289866120858321755019198530),(363,138555176222816),(365,1153043565163249854),(366,70126146939162904421793832),(367,136901614297140),(369,127008627212463),(370,138001327259700),(371,170158797699042348325620311518649572802566),(373,8053940326),(377,4058747614811174461495),(379,1121522215793655848),(381,1116971880478720025),(382,1153043556907606049),(383,1842040974185308206),(384,7674624745369370738728),(385,68723168157716),(386,77380476863323092781506600),(387,124258908332187),(395,80274080735272),(398,7674633752568625463336),(399,8707908163813708087502),(403,16980090932),(404,37782326455716179289178158),(405,1135011022429847605),(410,436896996302069785),(425,75318694191126),(427,1040457421293019176),(428,140754267463855),(429,68177841971287),(430,32040076413534074168787010),(431,571997517196726891597939228804),(433,1040449725517127830),(436,65289927304950921354805273),(438,262473514794756239832709087236),(441,53332421566486),(443,262474421747321315843962740761),(448,119861264629893),(450,56631359103055),(451,1837523628246237188),(453,779210706197209128),(456,126458200178887),(457,8389484597),(460,68727664648200),(461,1787965337627672585),(463,9298122839000980299817),(467,76170812957718852141391897),(471,633897239760711477159113711638),(473,15053020595190753755202),(474,8485997717697851629592),(476,17614360265098335838291605338993270809),(478,53332488708183),(480,4161241129),(482,138554371514557),(486,83022322073625),(487,136354810109969),(490,7637731257221951586344),(492,262462028708085201512987410436),(496,101167351906356),(498,53329938251809),(500,51427341030019303235550586801470988387052614680524878149421539334),(501,68723033874473),(502,68726255362056),(505,123709689569425),(507,136901479923764),(509,7637744768020833730696),(510,8523413684433934409780),(517,4612163438475024457745),(519,68725986926652),(520,454917444944371744),(522,69821590856694201330540576),(523,563003284902903825),(525,53331011772433),(528,936843839980765224),(529,4021854126662345760775),(531,2535563674876951718687341690585108),(533,105784551419033653483290646),(534,982955222011022847953982242820),(542,262463237818381264078512472068),(544,124806919127092),(545,119688268305301608338047008),(546,14429610036),(554,1139536614907412685),(556,8117414167029421744180),(560,1794264),(562,7181353014),(563,118755645235260),(564,391847256132943897),(565,563016476626452497),(566,2150150837689829395888759013261316),(571,14905446623357744545814),(576,391843406902722585),(578,1139536611752910900),(579,1126030763827601598),(591,1031425481684066356),(607,16980386011),(608,1022421581367271574),(611,67625804152854),(625,131398552535127),(626,71939609680689989180268552),(631,9297906693159451541556),(634,103366442246196),(638,16980049972),(640,139103523045428),(646,15436906723),(648,138001058660404),(654,1810638),(656,128107601871013),(662,8560320682276428357652),(670,1026889439081103384),(672,1040455772629557383),(673,8560320682280388689972),(674,125358017388679),(675,563006585048571949),(676,876641),(680,963849493483921494),(690,6375989316),(691,20771337597356400662571190830609244164),(693,7181492294),(694,68726724927508),(695,6510329948),(697,17614238573116594006839822205619388460),(701,14647106643980540108804),(702,4612149939771978334268),(706,68726255132717),(707,1648378493358686254),(714,138554371571884),(760,16980361435),(783,68726255386672),(800,1787965337157812228),(805,1842008532686258180),(807,31133049948863736154619920),(821,3252519),(823,7382859817),(827,1783483730447679532),(831,14352044320389790793794),(833,14942340130748496445506),(834,8191322747111268819079),(836,31133455808764603409833993),(837,1459221260218761286),(838,53330340872217),(840,3252549),(845,14610298737421724516418),(846,9445858922276820803609),(859,56631627210784),(863,2150183035314890539879303909785666),(875,77378262682007271071334422),(901,30239724142609),(908,391851654649405462),(924,463918595744014361),(942,1117012568181407864),(951,1491011),(964,55528894308360),(966,125908712800453),(971,8389435409),(973,1116972980930379896),(980,56630687752199),(995,90718098726972),(1003,56631157776466),(1005,16980336855),(1006,139105000063164),(1007,219),(1012,56631157776406),(1016,53327991848977),(1020,16846127320),(1021,4161011729),(1024,139104932954332),(1026,60480052568134),(1027,32040039506532928642973762),(1032,101167352135830),(1036,391835709247488007),(1039,76473782309392211704676384),(1040,262470492037476332793191841836),(1043,55528894136325),(1045,16980312274),(1047,2040033),(1053,2535571091334512887541831674511366),(1056,1013423728363749521),(1057,60480052510807),(1058,16980385980),(1060,68727664451629),(1061,68726255484988),(1062,32989040254996),(1064,123709958054038),(1066,17593863946245),(1068,6510051345),(1072,6510329888),(1074,6510329873),(1081,463926292795285545),(1086,1010196854899879905402200621122),(1087,15905456176),(1089,68727664902197),(1090,56630687506451),(1093,7248412713),(1097,1026920778988101686),(1098,6510313504),(1105,68723033899040),(1106,2751774728),(1107,26391030841369),(1110,43985163067417),(1112,423386198426705945),(1113,30240126844950),(1114,8389607469),(1115,68723168157732),(1117,83015275585544),(1119,3579060193706555678737),(1121,463918594938707993),(1126,30239724142614),(1130,563009333827764284),(1133,1157562008733712484),(1143,391858252256043033),(1144,563003286044237904),(1146,140754468847806),(1147,1152978135294599193),(1151,14497235037),(1157,391851654179504153),(1159,22542136057878),(1160,137454927200439),(1166,4026736657),(1167,98410317651988),(1168,136904768676024),(1169,4026867744),(1170,22542136057876),(1171,14497276100),(1172,139104932864184),(1174,495452589698629654),(1177,7674638264415596716168),(1181,999903579136122950),(1186,68723637919785),(1188,999903583431557262),(1191,68727664844860),(1195,14497120349),(1199,1153043561941565590),(1201,6375989296),(1202,15089733919008555704326),(1203,68726255288373),(1206,1843415),(1209,14966947936),(1212,123159329751237),(1216,855784546461073543),(1217,7248150545),(1219,31133418915270407737245712),(1220,56631627538470),(1223,53332153065494),(1225,16980386007),(1230,60480052568151),(1233,1819512527600934944),(1235,563003283292364825),(1238,6510313497),(1240,563009333827960868),(1241,6510116872),(1243,51133398310982),(1245,2150190453584585897409895756611588),(1246,6241755206),(1247,68726859538473),(1248,1026874047126118425),(1250,123315045764145495862165536),(1252,990843600907141190),(1255,20771378196848810874185394762438721602),(1256,876585),(1269,463924642386993193),(1273,55531847098393),(1278,876624),(1281,68726255534148),(1283,1026941675413930144),(1287,1026941673937461408),(1291,1117010915222388856),(1293,1121515066820100192),(1294,2435204416456364179460),(1295,88859848225856477404135430),(1302,68725651152941),(1307,56631627227183),(1312,32040039520043727525085250),(1314,125908847091845),(1317,999917328870793351),(1323,53330877554705),(1326,32040076422541273222185026),(1328,2535563670948496279326199602593824),(1330,90712930852872),(1331,68177841807427),(1335,3910993502292410744876),(1337,16980385975),(1338,68723436609568),(1339,130857119236286),(1341,55530035027973),(1342,125358822801540),(1345,1026940576305135822),(1346,9445804950009457393862),(1347,53332153065504),(1355,123159329734855),(1360,12819292332),(1365,68727664648262),(1367,2535563673064743729522496907083842),(1375,113263389139078),(1376,47830903496711),(1377,68725852823612),(1378,68726255534157),(1379,130307430326404),(1380,655427),(1382,463924644199129120),(1383,56628540227631),(1388,68725651431484),(1390,118753765924889),(1392,19949194701220370821849094),(1394,68726255484981),(1396,7248551953),(1397,6913015887),(1406,56630687973398),(1410,2150168177918503742550628370685956),(1411,68726389776452),(1413,16711950520),(1415,4697825297),(1416,563003285842878496),(1417,68725986926624),(1418,68725651120160),(1420,2545947948336170573830),(1422,68726255165481),(1423,1153060605579329616),(1425,53327991848980),(1426,14765719699),(1428,794691),(1429,1712195),(1431,8301967182757513920662),(1433,463924094242054169),(1434,5839020054),(1435,548872),(1438,125908847050885),(1439,119860593524760),(1444,140754267267262),(1449,47832447107091),(1450,56629546967087),(1456,130307430326444),(1457,136904097587335),(1459,139104932921559),(1460,1040453574143393927),(1464,6308945987),(1465,391847256133115929),(1466,68010194641374286519009413),(1467,16980410593),(1471,1153045214564843680),(1478,423386197889835033),(1479,901137),(1480,138554371571901),(1481,16980304068),(1483,7382630441),(1489,100617260679318),(1493,16980476129),(1499,170161456337575601869779096912309474443270),(1506,15906668685),(1507,828762948495523990),(1508,77379443273623589295218710),(1510,463922444504588313),(1513,463924093771915289),(1515,16846127300),(1516,139104998924305),(1520,8191210153272293859463),(1522,137454457438383),(1531,136903760986136),(1540,262460819745340580137078677510),(1542,7382769712),(1546,53332153065540),(1549,32040076413534073967444034),(1554,119687567288493311217205314),(1557,454892702644117512),(1559,117661570228361),(1560,1463728156904374316),(1561,391843406902665236),(1562,463904850171043881),(1563,463901001410486280),(1564,56628540153881),(1568,3800421122591875735577),(1569,60480052453427),(1570,26391030824985),(1572,56630687957060),(1573,391843405828792327),(1574,1031414484353220741),(1581,55528894341140),(1585,8389492795),(1586,7382630445),(1589,68723637919792),(1592,53330475089945),(1594,463922444504588329),(1597,1499283),(1599,90712930852889),(1603,33551491928950896100589612),(1609,563006585048571945),(1613,68726725271643),(1616,15089828501747556081668),(1620,14647106646730057334788),(1623,26391030702085),(1624,14831853593),(1625,7181320242),(1627,2068969203979667413389927084244996),(1630,7305658333200229924999),(1632,1783483730447704105),(1638,1139537714419056815),(1642,855785096552431751),(1644,1819512527802261548),(1647,9298172442926566744188),(1654,68726725247029),(1662,4095654600562530762796),(1664,30830818381368988665061396),(1675,1819512527735136288),(1679,7674566190327542120583),(1680,3691372576),(1684,1022421581367271590),(1686,1008906931979452512),(1692,76170886956403917052772485),(1696,139104932823228),(1699,9150598490336890331256),(1700,6510313489),(1701,391843406298685460),(1702,1117016417612955768),(1704,136354408792184),(1708,137454927200431),(1710,1139547610224754860),(1718,7248404528),(1720,16778911919),(1722,1677901841),(1725,43985162936337),(1727,2150185508171584528834970257661972),(1730,9224407986827613700246),(1735,1135007721545826428),(1736,1135037412990746784),(1766,1044962122512392367),(1770,26391030841351),(1775,1677885457),(1784,1116971880478351369),(1800,55617339886178502481190932),(1801,727939572700690847966047551493),(1803,47833252306965),(1809,463918594066292758),(1810,56631157809239),(1815,463918594066292761),(1818,122601385541654),(1832,56631627538511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa442bb8341163d 0x10642f786311002 0x22c20fec039095e 0xdfc15c87750966) (w 0x74c25781fd0142 0x28600480390382 0x50c31682cf0129 0x86c155816f049a)) (q (w 0x7f60ae87df0656 0x8941fd82110035 0x17dc0fe80850842 0x5743ef83050b92) (w 0x2541678254810b 0x25240dc824d0286 0xe2c048815d0556 0xdc09f409582ba))) (q (q (w 0x8142268033027f 0x2522019c15d164a 0x8ac067832b0152 0x176c19681f503ee) (w 0x5bc0198b730bae 0x1bc40ae8085012a 0x12cc02c80690fbe 0x242c3f483a5034e)) (q (w 0xdfc00a878101b6 0x240e081d30832 0xce01c80a105ae 0x4fa042cd8f0579) (w 0x57404280a980fe 0x12cc02c80690de2 0x74c1bf87e9074a 0xb5c20c80090382)))) (q (q (q (w 0x1a601980390142 0xdd443081990f85 0x7ac40885d10896 0xcc11b806901a2) (w 0x240e081d302ae 0x32c4050803905ae 0xce01c80a105ae 0xd2034c4af0571)) (q (w 0x6c1eb83e3063a 0x20040a887df09b6 0x17bc3188291095e 0x106403484b309d2) (w 0x1c3c01987030072 0xa546a040338066 0xcc01c84af02ae 0x1a45e987ca80d3))) (q (q (w 0x2401c81c1002a 0x63c3d840698066 0xb5c00481c1002a 0x165c33740858072) (w 0x200419f857711ea 0x1dd416b84af0c62 0x704034808501b6 0x1a601980390012)) (q (w 0x12bc20c887f1001 0x1c0c019826b0072 0x20bc034870f00d2 0xb469c40338072) (w 0x27a016c19706ea 0x1a60ab87a70f06 0x2b92042c08d03d5 0x1e8c04fc0cf0916))))) (q (q (q (q (w 0x21403f813d006e 0x2474372815d062e 0x8dc18a85fb18f6 0x543d280690ee6) (w 0x1a601c80090066 0x7ac042c0eb0409 0xdc04f87ba8143 0xc5c050807f027a)) (q (w 0x31ec48e86eb02ba 0x1a0c1048779046e 0x543c787c51626 0xcc18a85fb0072) (w 0x1a425b84b502ae 0x35406c82e6813f 0x2c4c1c98ac90272 0x27c0ab80330832))) (q (q (w 0xc5c054406980d2 0x17ec0ae8c7b0142 0x27e01c82370066 0x1a60ab806910c1) (w 0x8e45b9859905e5 0x1ec41bf87870153 0x14740164139802a 0x297463d83e70142)) (q (w 0x8bc56187b30f0e 0x4e43ba82370bf6 0xc5401c80090f42 0x1ea016c0690066) (w 0x1e8401687af1ca2 0x1ec43c387b30012 0xcc18a8039002a 0x47c050402d80d2)))) (q (q (q (w 0x1f7c63d815d0036 0xd4412b826f0dce 0x8dc016807b878e 0xcc18a81390eea) (w 0xe403480090f42 0x2a61bf80a8805b 0x2640a189490371 0x147401b807f023f)) (q (w 0xc5c19f809f0142 0x2a43ba823718f6 0x12cc0168151006a 0xe400a87b10066) (w 0x1a400487a10f0e 0x34e41e684c0805b 0x8bc0cb83750a52 0x394458240a9846e))) (q (q (w 0x28400f80a90f5e 0x1e1c2fd8c7b067e 0x22c43ba82370f66 0x543d8837f005a) (w 0x1a401980090f42 0x8dc712807b0072 0xdfc18a88b10eea 0xe400a87b1005a)) (q (w 0x1a400487a10066 0x1fc26d811e803f 0x28418b851d006e 0x8dc63d833f013e) (w 0x54401a8bcd0eea 0x543d8802d003e 0x2403487a10072 0x7c4d38032803f)))))) (q (q (q (q (q (w 0x1a62bf888a805b 0x2b0c4b18a5d0826 0x1ecc3c3831504d6 0x389460d857c80f7) (w 0xc5439c840d0826 0x1ecc3c3837f00f6 0xb43d080150f62 0x7c01c80330012)) (q (w 0xb600a8706803f 0xc5437e840f0d7d 0xb41bf87090066 0x1c0c20c80390e02) (w 0x1bea03dc009003e 0x1b5404f834d065e 0xd44245826f051e 0x12d437e85fb054e))) (q (q (w 0x143c3848315096e 0x141c0198a0306ce 0x1c0c01c8701005a 0xb603d801f0012) (w 0xb42bc84e119d9 0xcc00f870300f6 0x1a3c1c2867e805b 0xdfc38486fd0d16)) (q (w 0x15bc247841911e2 0x1c0401680150e0e 0xe401980090e06 0x15ec23b407b803e) (w 0xdac13e869b0d06 0x280c2a386fb1ca2 0x1b5403d809f0a0e 0x23c438486fd10b2)))) (q (q (q (w 0x15bc247848b0832 0xb400a8707062a 0xcc00487030e02 0x1afa016c01f0072) (w 0x2c741bf841900d2 0xdfc20c81b080d3 0x1a4478856f091e 0x1c2413584190dfa)) (q (w 0x1c0401c80150e0e 0x2400f87030066 0x20bc01c4009805a 0x10840b340098012) (w 0xb65c786d4803f 0xce4d8829d0c11 0x1afa01ccca1070d 0x2f2438c406989be))) (q (q (w 0x27e02e83a480f7 0x12cc02f40a18706 0x106459488610446 0x55c03180210bde) (w 0x17e004800300fa 0x79411a8045013d 0x340406d80c9057e 0x1e043d6827d00c6)) (q (w 0x1064594800300be 0x61c372405f8012 0x17bc00380f117b2 0x1f0a031c0090006) (w 0x26f420a837906ae 0x2ca444a8a8703fe 0x1eb40ab81c30832 0xc02f80630f96))))) (q (q (q (q (w 0x1dca02fc0090a92 0x17ec594800301a6 0x115c20d40638012 0x624031409f8fe2) (w 0x18e02f85491652 0x6c1b2808d0219 0x1f7c1f385650702 0xc3d288070386)) (q (w 0xc23d81890012 0x18c2a48b290baa 0x225424688611626 0x52a02fc05f0012) (w 0x55c02f40638ff2 0x2a607887ca80bf 0x26ca069c957028d 0xc23d80f195ba))) (q (q (w 0x2402f806d0baa 0xc2c1a1881e80bf 0x842f7837707b2 0x2ca400187730f5a) (w 0x8600484190142 0xdfc1c289bd03fd 0x43644a84191652 0xc5c29780c51221)) (q (w 0x17bc5ec86e50226 0x12cc08687ad0042 0x1754001847b10c2 0x2402f84190a92) (w 0x1804161402182ae 0x23c63288050b82 0x201c1be859915d6 0x2c4c4308895091a)))) (q (q (q (w 0x55c20c80a10a92 0x3e4263408f8f06 0x12d415680230886 0x2ca420c8b33074a) (w 0xc010808f06fe 0x86004805f0a92 0x11ec010806d01e1 0x8600485d50006)) (q (w 0x340406d82230309 0xf544bc402384fa 0xbb406981b90842 0x6fc63d815d062e) (w 0xd3411d86e714de 0xc544518217123a 0x1e1c3d980230eea 0xc11e87b90f42))) (q (q (w 0x297202fc7b10012 0x1034209808f885e 0x1141d288ef08be 0x32407d88b3047e) (w 0x11668080db16e6 0x18e316810900c5 0x113410283d31a3d 0x14741c08087810e)) (q (w 0xc5c03184db12e6 0xd43ef8c7b067e 0x54402287750c72 0x1ecc2ea847b00be) (w 0xc11e87a10f0e 0x17e01087b10012 0x40c06480db0055 0x1e1c3d9892500b6))))))) (q (q (q (q (q (q (w 0x24001806d0f42 0xdec20688ac8143 0xca40888d2c818b 0xcb40d3823f05b2) (w 0x25140eb8775114e 0x6ec3d7803d04d6 0x1ecc2ea847b00be 0x8f43dc87a10f0e)) (q (w 0x17e00480210006 0x2bac2178aab0765 0x2cc4778965098e 0xdfc11180db1a96) (w 0x318c211883a81e3 0x4ec1a68a6f04fe 0x3c418a88a3042e 0x8f43dc87870f66))) (q (q (w 0xc3d0837f110a 0x10bc16a40f18012 0x23bc3f484c715d6 0x2ce1bf80db0166) (w 0x3e61bf86d70fd1 0xe441c080e30409 0xcfc07c80d10496 0x54431c87df18f6)) (q (w 0x14bc2ea847b01e2 0x1dd41bf8b0f0dce 0x8f43dc805f0166 0x1ecc3c380030f42) (w 0xdb2071c0210012 0x3c61318afd085e 0x104c07880f50a59 0x31445683650f5e)))) (q (q (q (w 0x28413988c30376 0x17c297837f01c6 0x1e1c3d0823d0f72 0xc23d80210f66) (w 0xb6a010c0090baa 0x1a0c68b8639065a 0x13ac25984b50916 0x11ec5898861150e)) (q (w 0x106438486fd0baa 0x1c040d280070e06 0x17e01080090006 0x28618a84670359) (w 0x14741c080870035 0x31ec18b806309b6 0x1f7c05086fb067e 0x17c0a880350c72))) (q (q (w 0x1c0c38485d508f6 0xc38081a5000e 0x17e01087070012 0x34a031c48d0779) (w 0x2dc3ef84db0f1a 0x2fc31c826505fa 0x6ec0b98705128a 0x1bf42ea847b00be)) (q (w 0x1c38184190e12 0x840018701034a 0x1614140405f8012 0xdb43488a3703b2) (w 0x9434d86830362 0x193c6044025874a 0x29429c804103b6 0x16e4263859b145a))))) (q (q (q (q (w 0x2aac0a385af0b6e 0x94247857f1626 0xe141bf8c49074a 0x10640d2806300be) (w 0x1bf438487030e02 0x8600480030042 0x9629a80750a6d 0x1060a283150355)) (q (w 0x17e42884a5022d 0x2400182770f59 0x2e8c0ba808c80eb 0xa842bc827b0f46) (w 0x1dcc0e183150ada 0x21e00480030606 0x2400187a70079 0xc5448f8810807b))) (q (q (w 0x34401e877303ae 0x1754043806d0202 0x8400480750006 0x324065843c810f) (w 0x35b41ae85b68143 0x1bc1a385e90bfa 0x22dc19885670142 0xc54065827d04a6)) (q (w 0x33c03f808c80df 0x31ec18b842104ce 0x1b941f9806f0ee6 0x1e0c3d384dd00ee) (w 0x13342fd806f8006 0x243ef84a502be 0xc42a0878c811b 0x311428581770a56)))) (q (q (q (w 0xe7c119826b0f46 0x23401e877318f6 0x21c0af84a50fbe 0x2403a85fb0006) (w 0x2400187a50042 0x213453987728063 0xc3d688450616 0x16a401240758012)) (q (w 0x17042138c6b04be 0xc0c2b682a10b02 0x90400187a7062a 0x1d4020800900ea) (w 0xc3c187a70042 0x2dfa012c0090062 0x18cc26685f107e6 0x15dc16386e502c6))) (q (q (w 0x10600187ad1756 0x129403740758012 0x1f7c26680750bf6 0x149a037c15f0012) (w 0x229c0bb81a71a52 0x8cc0eb826b188a 0xf43d18773067e 0x57c03782731926)) (q (w 0x17ec252852f0baa 0xc4012800300ea 0x1902012c0210012 0x41a018c66b1c26) (w 0x31aa01ec3ad0762 0x19dc66088a7047e 0x35401886a3007a 0x51461988190202)))))) (q (q (q (q (q (w 0x36c59a80b28063 0xe8a01ec37f0ad6 0x1be1b6869b1952 0x11401140758732) (w 0x11620683a48047 0x21e1f68c1b06f6 0x17ac209857f04e1 0x314036807500de)) (q (w 0x21c1cd86a280df 0xd9c67685e90922 0xc544b38579129e 0x2b144e7803280eb) (w 0x15ac28385791ca2 0x2dd46c7403386fe 0xfcc18b842104ce 0x1f7c25284cd18f6))) (q (q (w 0x1e046ef86f102be 0x9400380211a02 0x12940e540878012 0x209c65b408d8a16) (w 0x24404687c302fe 0x35412184cd029a 0x5443c086f101a2 0x30cc40c80fd0202)) (q (w 0x2a4043806d124a 0x299c003844f0042 0x99a043c009004a 0xc5c210813d1b1e) (w 0x13343ef8c7b07e6 0x13743e181e90f02 0x3022046c009000e 0x1a24186810101b2)))) (q (q (q (w 0x166c0f48c5b1afe 0x234283899d1312 0x1bc4533835b09ba 0x24003837f161e) (w 0x25c0488140811b 0x90c259814d1b0a 0x54420980d10772 0x24941d388ad0202)) (q (w 0x2340368c41018a 0x14bc1bf8b0f0de2 0xd6c0038021010e 0x21e004802514ce) (w 0x1fec189830d19f9 0x2360a9891d171e 0x99c067807f1b1d 0x31ec1f983170842))) (q (q (w 0x58c25284cd0fbe 0x1e0404686f100ff 0xd6c00384dd0046 0x2102050c00914ce) (w 0x1e3419687811b1e 0x14ac1e0846d06ea 0x5dc14e81790fbe 0x142c119826b188a)) (q (w 0x324065835b0f86 0x3f43788163094a 0x21c00380a90142 0x840048025089e) (w 0x84050806d0f12 0x1fc3c040a1804a 0x2400384dd03d2 0x30ac07a80f080ff))))) (q (q (q (q (w 0x22b4209826b00e6 0x1fc03688c3018a 0x2841bf8b0f0de2 0x841ad8a67010e) (w 0x1ce0048025000e 0x1fe3bc804b0eed 0x12a043cddf0dd5 0xa942bb86e902ee)) (q (w 0x60c18a856d1bbe 0x2141334087810e 0xfcc18b8421027a 0x1eec26687df18f6) (w 0x1de42b685790143 0x5dc03f40a59a02 0x15b415285770af2 0x89416e40b3862a))) (q (q (w 0x4c1af84350126 0x5b46e6859f185e 0x5d411880b906ae 0x7a009c1c30a16) (w 0x1f7c028831707e6 0x1294003801f818e 0x5ba028c0a30012 0x1294266833f17c2)) (q (w 0xb24049c30b02c6 0x2cc00980510af2 0x846808087014a 0x1460398025089e) (w 0x21e4fe841d0dd9 0x1baa052c08d0dbd 0x150418f40b3811a 0x142c0ba8231040a)))) (q (q (q (w 0x1ba411987df18f6 0x2cc046807502be 0x8c00384a5014a 0x23626e80090726) (w 0x26405683070371 0xc7c0c881df087e 0x8c403f83f30a4a 0x13340df87df0a16)) (q (w 0x12940b187770466 0x8c003877900ea 0x8e26e80090726 0x13741c980750141) (w 0x4c03a801e8143 0x28c01184a50142 0x32470b8393011a 0x113c01084dd00a2))) (q (q (w 0x1cc0048025000e 0xa641208030803f 0x32840b5402380da 0x10bc561845b0b8a) (w 0xa7414d806f0bd2 0x1b414c8c451856 0x8c13580c90196 0x8426e801f0726)) (q (w 0x11200fc073004a 0x181c4db8c1b03da 0xcfc49d894f1556 0x2943708315099a) (w 0x15ac26e803d110a 0x306a011c37f161e 0x15fc4db85c115d6 0x15ac2b682d30542)))))))) (q (q (q (q (q (q (q (w 0xf618a803186fe 0x2b642cc8aab1835 0x2bf449684c71586 0x1161bf856b0fd2) (w 0x11401cc0f70071 0xc5403a803d0196 0xdfc2b588850ede 0xf40498030807b)) (q (w 0xc44096403189ba 0x10bc2cc859b1556 0x24b426380450b86 0xf61bf856b15fa) (w 0xc406580330071 0xc61bf84dd007a 0x2cac5b884b303bd 0x17540118031000a))) (q (q (w 0x1cc00480250042 0x2da41024005803e 0x8e0e68cd4803f 0x1c0438381f10041) (w 0xc3804025800a 0xce00480050063 0x165410a821f02c9 0x14a42bb83dd18c6)) (q (w 0x1c1428582310096 0x6040bb80270342 0x1bf413e8303116e 0x1c3c18a87070e12) (w 0x165c01640278086 0xa3a009c0b90026 0xb62d785b1081a 0x17a40168597090d)))) (q (q (q (w 0x119c1b38c630bce 0x1c1429e8579129e 0x9c37d833f0026 0x113c021870f062a) (w 0x1bf401087070066 0x22da009c0050e12 0xc541818acf07d2 0x8426e827d0f52)) (q (w 0x6941bf87090dfa 0x1401980090026 0xa846438c42804f 0xec070402d8482) (w 0x15941d2892d0052 0x1bf452e840d0b32 0x169c4e4403b86fe 0xb401dc03b1086))) (q (q (w 0x2aac303848b136e 0x133449d88491106 0x9c37d833f062a 0x1c2437e802109ba) (w 0x2400981a506fe 0xf02009c0050066 0xa7404440279c22 0x56c66c402d8dfa)) (q (w 0x3940bb8258807b 0x15b401382a50aee 0x23c22f4027862a 0x37541ce80e108ba) (w 0x1034209823f03c2 0xfac37e80b714de 0x1161358caf128a 0x1140a3848b0395))))) (q (q (q (q (w 0xf437d8023004e 0xcb4382850b079e 0xfac4a28b1d02a2 0x13742ea81d704ca) (w 0x1c3c38380130e12 0x2401080250086 0x6940194023800a 0x2eda012c0050012)) (q (w 0x16fc0be87d7005a 0x2d545a985990b72 0x6740d783b513d6 0x8426e827d186a) (w 0x14bc00987090dfa 0xcc1bf8005004a 0x26dc01d40278046 0x6ac30386050916))) (q (q (w 0x24ec4248aab0126 0xdfc01084dd099a 0x324c38283cf0daa 0x94019833f0baa) (w 0x2438480130046 0x1401386fb0dfa 0x2600187a4800b 0x1e9a009c0030ee5)) (q (w 0xc3d640218006 0x9600187a08047 0x1ee2013c66b143d 0x1f43c0402d800e) (w 0xee00187a28067 0x29140878a4b0409 0x24ca01ec4330f1a 0x123c43e4043849a)))) (q (q (q (w 0x2ac04d801a808b 0x1be230878c80a3 0x1ce00283270fb9 0x106444585770bde) (w 0x204424f8d8e80eb 0x23da03ec0050512 0x8c26e85d50c72 0x19c47f40898e1e)) (q (w 0xf7423d8b91135a 0x142c118804b059a 0x17540ca80890152 0x1c3c011844f09ba) (w 0x1c3c0ab8481000a 0x69c27740678046 0x5dc0cf81dd1b1e 0x9ac18582b3000a))) (q (q (w 0xa2403e824f1246 0x8c22780670066 0x19e002870f02ae 0x19c3dc896d0f59) (w 0x71402480008113 0x8a4097814f0093 0xb341ee85951722 0x2a428582310096)) (q (w 0x19c387819503d2 0x2360028089089e 0x144415a8be5039d 0x13340548c4502ee) (w 0x2340f9826b03d2 0x19c3dc85d5056e 0x143878089089e 0x236127820e80cf)))))) (q (q (q (q (q (w 0x22422780670066 0xa401c408f800a 0x230c492837f0206 0x2a4047802980da) (w 0x19c0198287001e 0x1c3c2878089089e 0xc201cc0050f3a 0x232033c039000e)) (q (w 0x17441594089800a 0x23600283271056 0x23e2ea84dd08f6 0x247400d80a70dc9) (w 0x18cc22a830b097e 0x23c3d0828d108a 0xe40028007032a 0x2ba033c00300ce))) (q (q (w 0x2e4a047c005056e 0x4bc3ed84af007a 0x43c00f403d800a 0xe200fc43306ea) (w 0x812049c067011e 0xa4c02a80a1888a 0x2a842198375021e 0x12145c980050512)) (q (w 0x28e15b80ec80ab 0x141938c7f0565 0x9ac04980330512 0x1c03380030e02) (w 0xbda01cc0050072 0xda2033c0050186 0xb5c387843302ae 0xe43ea847500ce)))) (q (q (q (w 0x140ca803c80cf 0x14033832700ce 0xf40518066807b 0x154033403d800a) (w 0xe401e877f0512 0x299415a403d800a 0x11d44154055800a 0xf60338433007a)) (q (w 0x11ec00281950119 0xe43ea803d09ba 0x1f241bf807a80cf 0x35343bf8ccd01b6) (w 0x18cc22a82130442 0x19c3db84a3108a 0x1f5401e87ab0e1a 0x243a033c0050072))) (q (q (w 0x1e640828ac115c2 0x14135815700da 0xe401e87ab0e1a 0x8643db406780ce) (w 0x1401c87d500ce 0x14061820e8073 0x69c02c81f480cf 0x10641bf890b074a)) (q (w 0x65416b80150f96 0x1e04002822f0186 0x1c3c01e81c100ce 0xb7c03e40678072) (w 0x1c3c01e81c1074e 0x140338039002a 0xf405a8038807b 0x25b43d84039800a))))) (q (q (q (q (w 0x19e002825a807b 0x1f6002819f1899 0x8c402583c50a51 0x140ca80390bf6) (w 0x73c5eb8358811b 0x1f7c028878d0a3a 0x33640404093800a 0x26cc34d868300ca)) (q (w 0x20615b876f182a 0x1a2051ca971979 0x11c6a488651626 0xadc3b7837f0c9e) (w 0xc02023c7030e12 0x82c2ca840102ba 0x12c2cf8a850daa 0x1c1c0b8850b0462))) (q (q (w 0x136c31c8419008e 0x143c3ef811d167e 0x11ec01c81950bf6 0x1c3400187010e06) (w 0xc3c6184047800a 0xd2c2cd85810256 0x9bc5c782c70816 0xc5c0214069883a)) (q (w 0x133425280190392 0x1024021c00502c2 0xdfc03486d50c9e 0x1a600187010e12) (w 0x1b540e280710001 0x4bc1638229029e 0xb342bb83dd0b2a 0x142c118804b011a)))) (q (q (q (w 0x6542fd80690e0e 0x1ea038c0050072 0x11a03dc37f1c6a 0x452023c70d00e2) (w 0x31244f586bf0b72 0xadc3b7837f18ea 0xf9c1b640718832 0x1394040809300ca)) (q (w 0x18e42cb857f02ba 0x17ec1358b971116 0x5cc03182b70ede 0x142c1e786d50832) (w 0x11c38180710e0e 0x1c2438680030e02 0x19da038c50f0072 0x9ac19788b503f2))) (q (q (w 0x27ac15d859b0b72 0x14bc1bf8e23076a 0x1c0438482b70ede 0x14c1fe40818006) (w 0x2f940a682e501e6 0x640e48341012e 0x140b084cd094a 0x1c1c15b81f300a7)) (q (w 0x142c38680030102 0xf3c36a80810e0e 0xe4386804700e2 0x7e097801e808f) (w 0x295c3f88b1902a9 0x7c1664071800a 0x7e2858231011a 0x55c4d682cb10c1))))))) (q (q (q (q (q (q (w 0x20601082b70ede 0x113440383e700dd 0x2c4c245848d08f6 0x55c4d6808110c2) (w 0xadc3b78021004a 0x268a037c039008e 0xa8c4e2868305fe 0x287414284311966)) (q (w 0x2c4c08188551896 0x1dbc0ab8b231a42 0x1406d8373056e 0x8c42cf83ae8103) (w 0x20401c40938a16 0x1ec2052c04700de 0x6c0f489730126 0x18e406d8461023a))) (q (q (w 0x1bc227847b0bf6 0x1be05280470072 0x1b94049c3f30085 0x12940af80770fbe) (w 0x2346c8407792da 0xe42fd850b0096 0x24a052c005032a 0x29437580a78fbe)) (q (w 0x36c6ba84a502be 0x1bc26e807703d2 0x57417d406f808e 0x3042e5819b12be) (w 0x34426c82c506f2 0xe42fd8639008e 0x532055c00500de 0x57450b809101ae)))) (q (q (q (w 0x4f405d879b09b2 0x16402e8df1143a 0x1dbc08180ff10aa 0x11c0ab80ab056e) (w 0x176002806f0f6e 0x1740028195003d 0x7e03787ab12da 0x1e6a02ec07b0f91)) (q (w 0x165409782290092 0x5d404682cd07ba 0x17428582310096 0x65401c85fb0c72) (w 0x1bc023801f01b6 0x37c40814049800a 0x1ee6a3804280bb 0xdfc02487df05f6))) (q (q (w 0x1bc3e4801f008e 0x7141a980008123 0x16540978229029e 0x12c04682cd07ba) (w 0x17ec048850b0462 0x11c06d81950072 0x1ea000c005003e 0x54c00fc6ef0fbe)) (q (w 0x124023806f0002 0xf601e87a48003 0xd441858c7f0569 0xf2024c00504d6) (w 0x9ac023806d186e 0x25b402986e4807b 0x55c01e850b004a 0xadc0f9804902a6))))) (q (q (q (q (w 0x18201ec0470002 0xf4240815713a2 0x11c15b876f0072 0x4840e7403d8002) (w 0x7cc61c87c900aa 0x11c03682b704d6 0x1401e896d0002 0x1bba024c03d0f56)) (q (w 0x9a4171848b0392 0x1f2426e87cd135a 0x4746a880051c5e 0x113c01c84dd08f6) (w 0xf400080470092 0x14c6ba86ee8097 0x36c22782b703e6 0x12c3db8e2f0f92))) (q (q (w 0x12471787c90a16 0x601e8001008e 0x1bea01ec0890df5 0x29bc10640478002) (w 0x4ec491826b061e 0xdfc384800f04c2 0x141438707000a 0x401e8039008e)) (q (w 0x4009403d8062 0x1b7c6b881c8808f 0x2184245809f0ff2 0x474230801b135a) (w 0x11ec002877507ca 0x401e8047089e 0x2c3c05386de8093 0xb1c36f404b86fe)))) (q (q (q (w 0x1fc052857702c6 0x143c252804b0ef2 0x40238005032a 0x1e32023c049007a) (w 0x5dc288804f1ae2 0x7cc62287df0392 0x129401e804704d6 0xf3c36f80050092)) (q (w 0x26ea023c0470002 0x229c657830f017a 0x62c49289230206 0x1b4004800f04d6) (w 0x22414380390532 0x4232803d008e 0x6dc0744049800a 0x260202ac47300be))) (q (q (w 0x17e0028289038e 0xe44028807900ad 0x6e404181c7013a 0x57c25281230216) (w 0x1f14015405781d6 0x16c081802901aa 0x1414c806d001e 0x224143850f0092)) (q (w 0x14000803d008e 0x1dfa015c70d0053 0xf601480010112 0x1eac02a82830071) (w 0x11e01480010efe 0x17c6b8804d0f35 0x118463d82490eba 0xcfc144819b023a)))))) (q (q (q (q (q (w 0x1400080290efe 0x11c22784dd08f6 0x15c22c879a8093 0x57c63d84a50512) (w 0x5c59e404d800a 0x57c2528b2f0292 0x1340e788bb01ce 0x66c0738aa11a9a)) (q (w 0xf403682870512 0x3c0158047089e 0x1243db80010efe 0x282000c0050052) (w 0x6dc08e808b16c6 0x1c0400bc0050002 0x5a014c00117ee 0x149a00bc00108ea))) (q (q (w 0x150c220836f1722 0xad400280390bf6 0x40ca80c3045e 0x1e9461c802b800a) (w 0x400a80170ee6 0x4c405140178052 0x5406683fb0162 0xa604c815d09b6)) (q (w 0x19c02c807d040a 0x118400d86d5114a 0x1ac26e81af023a 0x40158e2301a2) (w 0x20bc000403d802e 0x54383803d0e06 0xa400d403d8002 0x1142b78c25078e)))) (q (q (q (w 0x192c3ef8067040a 0x1942cc807d0af6 0x9ac4528c0d00b2 0x1b5406880df01ba) (w 0x1c0c0d7806b1c46 0xf423c87090e0e 0x5400b876f0072 0xd4200dc02b0002)) (q (w 0x6a014c04505fe 0xf601580171c5e 0x263c0f081a90051 0x1dbc0ab806d135a) (w 0xbac00b801b01b6 0xf4015826b0baa 0x1ec200dc0390002 0x5401e801b105e))) (q (q (w 0xe637d801b8002 0x1de40158bd3002d 0x6c01c8001002a 0x5e000801b026a) (w 0x127c63d808507c1 0x5c00082df0512 0x29941fb4001800a 0x141584017800a)) (q (w 0xae00282ae8037 0xad201cc0050565 0x14144403d800a 0x12600282a8808f) (w 0xc9a026c0050515 0x140e74055800a 0x16e002844480af 0x87202fc0051439))))) (q (q (q (q (w 0x141244065800a 0x1ae00284f480cf 0x9e2037c0050a01 0x140994079800a) (w 0x1f6002851080f7 0xb7a03fc00509f9 0x1400c4083800a 0x22600281c88033)) (q (w 0xb92045c0050185 0x140c9408d800a 0x3e002800e8123 0x63204cc005049d) (w 0x14027409d800a 0x27e00282d0809f 0x1162050c00501ad 0x140b440a3800a))) (q (q (w 0x16002801c814b 0x1eda00ec1770071 0x24400d40ab804a 0x814048803c815b) (w 0x2c60488204815f 0x2f1a035c06b015d 0x1c32057c099037a 0xcc3bf40b3834a)) (q (w 0x2de04e803c816b 0x43e082470f85 0x2ee00087048173 0x19463d8085015d) (w 0x21604c8047015a 0x68a00ec30b0039 0x49c0518039045a 0x283c03240398002)))) (q (q (q (w 0xe2032c00100ae 0x2dda01cca070ba2 0x22c38640998002 0x2b604081e88147) (w 0xec00180b90176 0x2be00087c10eee 0x2cc03f80310145 0x29044d640a38e1e)) (q (w 0x55c566841110c2 0xc0108507047a 0x8e01180990ede 0x221453d805f1645) (w 0x6d406d837f03d2 0x1dbc011844f016a 0x752011c0a3015e 0x2c01782030452))) (q (q (w 0x1cc0248ac716c2 0x1574000807f1726 0x14bc28684330ba6 0x8c3d587d50bde) (w 0x574037402f8002 0x10646bd86ef0002 0xbc5bb837f0f6e 0x405180230faa)) (q (w 0xbe018870c8047 0x2b144d68aaf10c1 0x141c3b78157159a 0x2bc01780210046) (w 0x8403b80248043 0x168c0334021805e 0x18b41028275006e 0xc5c0ae80a10d0a))))))))) (q (q (q (q (q (q (w 0x1bba01bc05b09b2 0x15e431c803715d2 0x843d580230bf6 0x2c1a024c4dd015e) (w 0x2bc239892706ca 0x1eac02480ab0046 0xfc41040218042 0x15ca01fc48d008a)) (q (w 0x105c01f84e7162a 0x141c53a86b7159a 0xdfc2b5898702b2 0x1140348702808b) (w 0x2bc01080230ede 0x9c22140458df6 0x1dbc0ab820106fe 0x1dd2013c0ad0ef6))) (q (q (w 0x11405680270096 0x9e01080af0046 0x263c53040458e1a 0x6cc2838b11158a) (w 0x1f3453a837f1216 0x36c057876f0046 0x84013877f008a 0x8c04987b68047)) (q (w 0x36c6ba86ef0fbe 0x9c01080450efe 0x55c05387b68047 0x36c6ba86ef0046) (w 0x84013877f008a 0x1c2c01f4021810a 0x352420b8a8714ea 0x137438486d5006a)))) (q (q (q (w 0x19c1ea851c8047 0x6fc18b815d0112 0x137423d800d0046 0x1c1c003870f0006) (w 0x222011c0010042 0x1e5c36a8027837e 0x1c140118703094a 0x1c3c3b780210e0e)) (q (w 0x1bec0008031000e 0x15c04e81e68047 0x57418b81bf00ce 0x3411180710dca) (w 0x1dc3d0847b02ae 0x400180210012 0x8c001876f0ee6 0x1ec404986ea8013))) (q (q (w 0x2a43ef80811aea 0x3192018c0db0006 0x1b1433b84190b0e 0x233442a832f085a) (w 0x15241118a8708d2 0x19a01ac0db02ae 0xc5c0df805107aa 0x119c373830b02ba)) (q (w 0xb43d78d75001a 0x8c004800308f6 0x337c021400d8002 0xfe3ef8d750de2) (w 0x10c43558c9b0855 0x215402f842d03f6 0x15e406d82231a96 0x104c64d8a5c8087))))) (q (q (q (q (w 0xd142db8d6d171a 0xa8c60d40458692 0x18241b385bb0bd2 0x10c02288d5129e) (w 0x9c04386e90af2 0x36c252803f1aea 0x1dbc0038031006a 0xc401a800d0002)) (q (w 0x2406d876f0042 0xa3c30f40078046 0x18c5438b130832 0x1294013400d82ae) (w 0x318c36f800d0eea 0x243b788930f2e 0x1de43bb877b0046 0x1c00180b50042))) (q (q (w 0xd8c55f40078002 0xf74092800b0252 0x1cc02a8bc5158e 0x17bc03784af1726) (w 0x1eac21980210f92 0x1bba004c001000e 0x1f5431c80370f2e 0x1eac3e0896d0012)) (q (w 0x1c32004c001000e 0x9c02e400b800e 0x36c01087c91962 0x24003877f02ae) (w 0x1e5c00f40098016 0x243db8b770faa 0x21400080070f82 0x22c05b8d5c800f)))) (q (q (q (w 0x46416040098002 0x17bc1a08d710c52 0x744004400b8c62 0x1c0c20c80098016) (w 0x2e003808b1252 0x148453e809f1505 0x362198921040e 0x112c00fcd710a39)) (q (w 0x2742e8804d0372 0x22c046803d0056 0x1f400f804e8043 0x8418580570f8e) (w 0x7e2838a0306ca 0x1c3c38280150e0e 0x4003808b0016 0x8e14780288017))) (q (q (w 0x400a84750019 0x89c12681b8801b 0x6c01e81ef009a 0x64102401b8116) (w 0x244002815d012a 0x218425984dd0036 0x69c0ab83a500b2 0xdfc6bd86f11216)) (q (w 0x340e080150f96 0x1c04584190f02 0x1c20c80090016 0x1dd434e87b0800b) (w 0x11e42f786310f42 0x1450d82d708ea 0x1c045800b002a 0x26c2a28020800b)))))) (q (q (q (q (q (w 0x40ae808b00d6 0x1c045800c8013 0x1e8c0048550801b 0xa3a00cc001000e) (w 0xd442468a7515d6 0x2b1400c830b1096 0x1e8c3d387a50a0e 0x1400a81570ede)) (q (w 0x400680070016 0x6c04a80b0801b 0x69c06386e900b2 0x242c6bd83a50966) (w 0x1eec1bf88610fbe 0x420c801509ba 0x29d401189ac8033 0x242c0d9854902ae))) (q (q (w 0x1dbc283837f158a 0x1406d8b11131e 0x3ba00dc00b02ae 0x26b4004848f0616) (w 0x1e5c00d87c50dd6 0x1dbc00380150032 0x36c53a8b11131e 0x2c0ab8005001a)) (q (w 0x1ddc00f8778801b 0x1c0458015001a 0x46a006c001000a 0x95200ccb0b0baa) (w 0xd0404b824d09c6 0x1ec4283800900ae 0x22c58587af002a 0x242c37381a70002)))) (q (q (q (w 0x643d0837f0f2e 0x2c2c3ba87b10f5e 0x22c0058015001a 0x2140008005000e) (w 0x1e02b8050800b 0xe2004c3351381 0x12005c0050002 0x1e82004c0010012)) (q (w 0x363d88e2f0236 0x1e2cf85a1000d 0x1c00cc34114ed 0x133425280530112) (w 0x1440468b48800f 0xc2c19686f102ba 0x1a3463888bf0c72 0x9ac4e0808f014a))) (q (q (w 0x27442ea81f30ede 0xb200dc0050002 0x1dbc00d802500c2 0x4a00dc00513a2) (w 0x6c3ba8033014a 0x143b7800313a2 0x6e03f87d48007 0x1400089c10049)) (q (w 0x62c00887ae803f 0xbbc4e882b7014a 0x3c491826b069e 0x460008005003e) (w 0x7e000803b0f81 0x1c0c38780750009 0x7cc001801a8043 0x2d9c3dc401b800a))))) (q (q (q (q (w 0x1400089c10f42 0x965e987788047 0xa5c011807b074d 0x14010801b002a) (w 0x2704055401b8002 0x12011c0050002 0x8f43db402793e6 0x113c05c80270f72)) (q (w 0x1e43dc40238046 0xa5c2f088db004e 0x8401180150106 0x6e00280010036) (w 0x1064135861f0175 0x8600d8703000a 0x43db80270f81 0xc59b80108047))) (q (q (w 0x84036801b0046 0x240124003800a 0x2600080051382 0x54004800d0ee9) (w 0xc00b80050baa 0x9ac00d802100da 0x2643874003800a 0x2e252800a8013)) (q (w 0x1294029801900c9 0x1b5438384cd02c2 0x113c4c1887303e6 0x26fc2cb826b0af2) (w 0x2ec37d80050012 0x1eaa004c003005e 0x3602087d51326 0x35d40a880070de1)))) (q (q (q (w 0x26406d83a70206 0x1b4006844f016a 0x26fa003c00503e6 0x6a4631826d026e) (w 0x78c0f0817b035e 0x15e4036826b0026 0x25b43d5400d800a 0x36003801f001a)) (q (w 0x1b7c03e8d590111 0x1e5c25284cd0b2e 0x27440308777137e 0x137413581e302ee) (w 0x4002806d0ede 0x240f98007001a 0x1c02000c0050006 0x1e38789930166))) (q (q (w 0xc2c36a81630015 0x3c135835108d6 0xc003870d000a 0x740f140078002) (w 0x9ac002806d06a2 0x4003800f008e 0x20bc0014001800a 0x2)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  intro h28 h32 h36 h44 h52 h56 h58 h59 h64 h74 h76 h78 h79 h96 h100 h106 h120 h122 h123 h127 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),Z3178⟩,⟨Z285,(R u57 Z1245 57),(R u37 Z2291 37),Z3557⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u85 Z1484 85),Z2486,(R Z3930 u76 76)⟩,⟨Z899,(R u36 Z1774 36),(R u56 Z2768 56),Z4063⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1084 21),Z2046,(R u127 Z3245 127)⟩,⟨(R u79 Z346 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2366 106),Z3742⟩,⟨(R u78 (R Z719 u74 74) 78),(R u78 Z1536 78),Z2583,Z3991⟩,⟨Z930,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u127 Z2850 127),Z4124⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),(R u106 Z2148 106),Z3321⟩,⟨(R Z429 u137 137),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3817⟩,⟨(R u79 Z768 79),(R u127 (R u79 Z1599 79) 127),Z2627,Z4017⟩,⟨Z970,(R u101 Z1896 101),(R u57 Z2927 57),Z4145⟩⟩,⟨⟨Z155,(R u32 Z1193 32),Z2201,Z3488⟩,⟨(R Z533 u15 15),Z1429,Z2439,Z3904⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1703 65) 101),(R (R Z2698 u100 100) u120 120),Z4041⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R (R Z3100 u122 122) u123 123),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1065 85),Z2011,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z289,(R u121 Z1265 121),Z2325,Z3610⟩,⟨(R u79 (R u78 Z645 78) 79),Z1496,Z2511,(R Z3934 u76 76)⟩,⟨Z906,Z1808,Z2796,Z4086⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1106 85),(R (R Z2062 u100 100) u120 120),(R u127 (R Z3259 u123 123) 127)⟩,⟨Z382,Z1316,(R u78 Z2371 78),Z3752⟩,⟨(R u79 Z751 79),(R u78 Z1546 78),(R Z2591 u122 122),Z3999⟩,⟨Z941,(R u37 Z1873 37),(R u56 Z2863 56),Z4128⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3326⟩,⟨Z462,Z1372,(R u127 Z2416 127),Z3824⟩,⟨(R u79 Z773 79),(R u32 Z1620 32),Z2639,Z4024⟩,⟨Z980,(R u37 Z1906 37),(R u121 Z2940 121),Z4151⟩⟩,⟨⟨(R u36 Z159 36),(R u32 Z1199 32),(R Z2217 u123 123),Z3500⟩,⟨Z554,(R (R Z1445 u76 76) u96 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1725 36),(R u37 (R u21 Z2716 21) 37),Z4045⟩,⟨Z1026,(R u37 Z1959 37),(R u57 Z3111 57),Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1073 85),(R u36 Z2022 36),(R Z3205 u122 122)⟩,⟨(R u79 Z331 79),(R u121 Z1277 121),(R (R Z2351 u14 14) u42 42),Z3635⟩,⟨(R u79 Z657 79),Z1507,Z2551,Z3981⟩,⟨Z922,(R Z1812 u100 100),(R Z2801 u120 120),Z4090⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1111 85),(R u57 Z2080 57),(R u127 Z3291 127)⟩,⟨Z401,(R (R Z1338 u74 74) u122 122),(R u78 Z2375 78),Z3756⟩,⟨(R u79 Z756 79),(R u32 Z1558 32),Z2610,Z4003⟩,⟨Z946,(R u37 Z1885 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4134⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),Z2181,Z3357⟩,⟨Z512,Z1379,(R u79 Z2421 79),Z3868⟩,⟨Z777,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2645 u123 123),Z4028⟩,⟨Z984,(R u37 Z1913 37),(R u121 Z2944 121),Z4158⟩⟩,⟨⟨Z173,Z1214,(R Z2222 u123 123),Z3506⟩,⟨Z558,(R u21 Z1452 21),Z2467,Z3916⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z1756 106),(R u101 (R u85 Z2742 85) 101),Z4052⟩,⟨Z1037,(R u37 Z1970 37),(R u121 Z3137 121),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1078 21),(R u56 (R u36 Z2028 36) 56),(R Z3210 u122 122)⟩,⟨(R u79 Z335 79),Z1293,(R u78 Z2359 78),Z3663⟩,⟨(R u78 Z706 78),Z1518,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3985⟩,⟨Z926,(R u36 Z1819 36),(R u56 Z2812 56),Z4097⟩⟩,⟨⟨Z88,(R u21 Z1130 21),(R u121 Z2102 121),(R (R Z3316 u96 96) u120 120)⟩,⟨Z405,Z1358,(R (R Z2406 u15 15) u63 63),Z3774⟩,⟨(R u79 Z762 79),(R u127 (R u79 Z1595 79) 127),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4008⟩,⟨Z959,(R u101 Z1891 101),(R u57 Z2923 57),Z4139⟩⟩,⟨⟨Z141,(R u32 Z1187 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3424⟩,⟨Z521,(R Z1392 u123 123),(R u127 (R u79 Z2427 79) 127),Z3899⟩,⟨(R u32 Z797 32),(R u37 (R u1 Z1677 1) 37),Z2682,Z4034⟩,⟨Z990,(R u101 Z1935 101),Z3096,Z990⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z1234 u96 96) u120 120),(R u106 Z2261 106),Z3522⟩,⟨Z570,(R u85 Z1475 85),Z2482,(R Z3923 u76 76)⟩,⟨Z894,Z1765,(R u56 Z2764 56),Z4058⟩,⟨Z1041,(R u101 Z1987 101),(R u121 Z3150 121),Z1041⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1060 85),(R u101 Z1998 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z286,(R u57 Z1248 57),(R u101 Z2304 101),Z3559⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u85 Z1488 85),Z2487,(R Z3931 u76 76)⟩,⟨Z901,(R u36 Z1775 36),Z2770,Z4083⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1085 21),Z2052,(R u127 Z3246 127)⟩,⟨Z353,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3745⟩,⟨(R u78 (R Z720 u74 74) 78),(R u78 Z1543 78),Z2586,Z3992⟩,⟨Z932,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u127 Z2852 127),Z4125⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),(R u106 Z2154 106),Z3322⟩,⟨(R u65 Z443 65),(R (R Z1367 u59 59) u155 155),Z2413,Z3820⟩,⟨(R u79 Z769 79),(R u32 Z1608 32),Z2630,Z4018⟩,⟨Z971,(R u101 Z1898 101),(R u57 Z2928 57),Z4146⟩⟩,⟨⟨(R u36 Z156 36),(R u56 Z1195 56),Z2205,Z3491⟩,⟨(R Z538 u15 15),Z1435,Z2444,Z3905⟩,⟨(R u78 Z818 78),(R u101 (R u65 Z1704 65) 101),(R (R Z2699 u100 100) u120 120),Z4042⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R (R Z3101 u122 122) u123 123),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R u36 Z2016 36),Z3187⟩,⟨(R u78 Z290 78),(R u121 Z1268 121),Z2329,Z3612⟩,⟨(R u79 (R u78 Z647 78) 79),Z1500,(R u121 Z2516 121),(R Z3935 u76 76)⟩,⟨Z908,Z1809,Z2797,Z4087⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1107 85),(R (R Z2063 u100 100) u120 120),(R u127 (R Z3260 u123 123) 127)⟩,⟨Z392,Z1325,(R u106 Z2372 106),Z3753⟩,⟨(R u79 Z753 79),(R Z1548 u96 96),(R Z2592 u122 122),Z4000⟩,⟨Z943,(R u37 Z1875 37),(R u56 Z2869 56),Z4130⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3327⟩,⟨Z473,Z1373,(R u79 Z2417 79),Z3825⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2641 u123 123),Z4025⟩,⟨Z981,(R u37 Z1907 37),(R u121 Z2941 121),Z4152⟩⟩,⟨⟨(R u36 Z160 36),(R u56 (R u32 Z1200 32) 56),(R Z2219 u123 123),Z3501⟩,⟨(R u79 Z555 79),(R (R Z1446 u76 76) u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1728 36),(R u37 (R u21 Z2719 21) 37),Z4047⟩,⟨Z1033,(R u37 Z1960 37),(R u57 Z3112 57),Z1033⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 (R Z1075 u69 69) 85),(R u56 (R u36 Z2023 36) 56),(R Z3206 u122 122)⟩,⟨Z332,(R u121 Z1280 121),(R (R Z2354 u14 14) u42 42),Z3639⟩,⟨(R u78 Z700 78),(R u32 Z1511 32),Z2560,Z3982⟩,⟨Z923,(R Z1813 u100 100),(R Z2802 u120 120),Z4091⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1112 85),(R u121 (R u106 Z2093 106) 121),(R u127 Z3293 127)⟩,⟨Z402,(R (R Z1339 u74 74) u122 122),Z2382,Z3757⟩,⟨(R u79 Z757 79),(R (R Z1579 u15 15) u63 63),Z2613,Z4004⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2882 u52 52) 56) u184 184),Z4135⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),Z2183,Z3412⟩,⟨Z515,(R Z1389 u123 123),(R u127 (R u79 Z2424 79) 127),Z3870⟩,⟨(R u32 Z794 32),Z1659,(R Z2646 u123 123),Z4029⟩,⟨Z985,(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4159⟩⟩,⟨⟨Z179,Z1220,(R u106 Z2250 106),Z3517⟩,⟨(R Z562 u76 76),(R u21 Z1455 21),Z2468,(R Z3920 u76 76)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1757,(R u101 (R u85 Z2745 85) 101),Z4055⟩,⟨Z1038,(R u37 Z1972 37),(R u121 Z3138 121),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1080 21),(R u36 Z2029 36),(R u127 Z3239 127)⟩,⟨Z336,Z1296,(R u106 Z2361 106),Z3665⟩,⟨(R u78 Z707 78),(R Z1525 u14 14),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3986⟩,⟨Z927,(R u36 Z1822 36),(R u56 Z2813 56),Z4098⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1131 21),(R u121 Z2106 121),Z3317⟩,⟨Z406,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2408 u15 15) u63 63),Z3811⟩,⟨(R u79 Z763 79),(R u79 Z1596 79),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4012⟩,⟨Z962,(R u101 Z1892 101),(R u57 Z2924 57),Z4141⟩⟩,⟨⟨Z149,(R u56 Z1189 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3427⟩,⟨Z522,(R Z1393 u123 123),(R u127 (R u79 Z2428 79) 127),Z3900⟩,⟨(R (R Z799 u14 14) u15 15),(R u37 (R u1 Z1678 1) 37),Z2688,Z4036⟩,⟨Z995,(R u101 Z1936 101),Z3097,Z995⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1235,(R (R Z2274 u76 76) u100 100),Z3524⟩,⟨Z576,(R u85 Z1478 85),Z2483,(R Z3924 u76 76)⟩,⟨Z896,(R u36 Z1770 36),(R u56 Z2765 56),Z4059⟩,⟨(R u21 Z1044 21),(R u101 Z1988 101),Z3158,(R u21 Z1044 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1061 85),(R u101 Z2000 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z287 78),(R u57 Z1251 57),(R u101 Z2310 101),Z3602⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1490 85),Z2488,(R Z3932 u76 76)⟩,⟨Z903,Z1782,Z2771,Z4084⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1103 85),(R (R Z2058 u100 100) u120 120),(R u127 Z3257 127)⟩,⟨Z370,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 (R u78 Z2368 78) 106),Z3746⟩,⟨(R u78 (R Z722 u74 74) 78),Z1544,(R Z2588 u122 122),Z3997⟩,⟨Z934,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2855 u120 120),Z4126⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1156 85),(R (R u106 Z2164 106) u122 122),Z3323⟩,⟨(R u65 Z449 65),Z1368,(R u127 Z2414 127),Z3821⟩,⟨(R u79 Z771 79),(R u32 Z1609 32),Z2632,Z4020⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4148⟩⟩,⟨⟨(R u36 Z157 36),(R u32 Z1196 32),Z2211,Z3495⟩,⟨(R u79 Z550 79),(R (R Z1441 u76 76) u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩,⟨Z830,Z1712,Z2700,Z4043⟩,⟨Z1017,Z1957,(R (R Z3102 u122 122) u123 123),Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),(R u56 (R u36 Z2017 36) 56),Z3198⟩,⟨(R u78 Z291 78),(R u121 Z1271 121),Z2332,Z3613⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 Z1501 32),Z2537,(R Z3937 u76 76)⟩,⟨Z920,Z1810,Z2798,Z4088⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1108 85),Z2064,(R u127 (R Z3262 u123 123) 127)⟩,⟨Z395,(R Z1336 u122 122),(R u106 (R u78 Z2373 78) 106),Z3754⟩,⟨(R u79 Z754 79),Z1553,(R Z2593 u122 122),Z4001⟩,⟨Z944,(R u37 Z1876 37),(R u56 Z2875 56),Z4131⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1167 85),(R (R u106 (R Z2169 u74 74) 106) u122 122),Z3328⟩,⟨(R (R Z481 u14 14) u42 42),Z1375,(R u127 (R u79 Z2418 79) 127),Z3854⟩,⟨(R u79 Z775 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2642 u123 123),Z4026⟩,⟨Z982,(R u37 Z1910 37),(R u121 Z2942 121),Z4156⟩⟩,⟨⟨(R u36 Z161 36),(R u56 Z1201 56),(R Z2220 u123 123),Z3503⟩,⟨(R u79 Z556 79),Z1447,Z2462,Z3912⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1737 u42 42),(R u37 (R u21 Z2720 21) 37),Z4048⟩,⟨Z1035,(R u37 Z1961 37),(R Z3129 u63 63),Z1035⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,(R u56 Z2025 56),(R Z3207 u122 122)⟩,⟨Z333,Z1282,(R u106 Z2356 106),Z3641⟩,⟨(R u78 Z701 78),(R u32 Z1513 32),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3983⟩,⟨Z924,(R Z1814 u100 100),(R Z2803 u120 120),Z4092⟩⟩,⟨⟨(R u65 Z71 65),Z1128,(R u121 (R u106 Z2096 106) 121),(R u127 Z3296 127)⟩,⟨Z403,(R (R Z1340 u74 74) u122 122),Z2383,Z3769⟩,⟨(R u79 Z759 79),(R u79 Z1591 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4006⟩,⟨Z956,(R u101 Z1889 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4136⟩⟩,⟨⟨(R u65 Z130 65),Z1180,Z2185,Z3418⟩,⟨Z516,(R Z1390 u123 123),(R u127 Z2425 127),(R Z3895 u76 76)⟩,⟨Z795,(R u37 (R u1 Z1666 1) 37),Z2675,Z4031⟩,⟨Z988,(R u101 Z1933 101),Z3052,Z4165⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z1230 u96 96) u120 120),(R u106 Z2252 106),Z3519⟩,⟨Z566,(R u21 Z1458 21),Z2473,(R Z3921 u76 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1758 106),(R u101 (R u85 Z2746 85) 101),Z4056⟩,⟨Z1039,(R u101 Z1985 101),(R u127 (R u121 Z3143 121) 127),Z1039⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1081 21),(R u56 (R u36 Z2030 36) 56),(R u127 Z3240 127)⟩,⟨(R u79 Z343 79),Z1305,(R u106 (R u78 Z2362 78) 106),Z3668⟩,⟨(R u78 Z713 78),(R u78 Z1532 78),Z2579,Z3989⟩,⟨Z928,(R u36 Z1825 36),(R Z2832 u63 63),Z4099⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1133 21),(R u121 Z2109 121),Z3318⟩,⟨(R u1 Z408 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2409,Z3814⟩,⟨(R u79 Z764 79),(R u127 Z1597 127),Z2623,Z4013⟩,⟨Z967,(R u101 Z1894 101),(R u57 Z2925 57),Z4142⟩⟩,⟨⟨(R u36 Z150 36),(R u32 Z1190 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3449⟩,⟨Z528,Z1422,Z2435,Z3901⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2694 u100 100) u120 120),Z4037⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z3098,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z247,(R u57 Z1239 57),Z2276,Z3525⟩,⟨(R (R Z586 u28 28) u140 140),(R u85 Z1481 85),Z2484,(R Z3926 u76 76)⟩,⟨Z897,(R u36 Z1771 36),(R u56 Z2766 56),Z4060⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),Z3166,(R u21 Z1046 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1064 85),Z2009,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z288 78),Z1256,(R u101 Z2322 101),Z3608⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1493 85),(R u57 Z2490 57),(R Z3933 u76 76)⟩,⟨Z904,Z1785,Z2778,Z4085⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1104 85),(R (R Z2060 u100 100) u120 120),(R u127 (R Z3258 u123 123) 127)⟩,⟨(R Z379 u136 136),Z1315,(R u78 Z2370 78),Z3747⟩,⟨(R u78 (R Z723 u74 74) 78),(R u78 Z1545 78),(R Z2589 u122 122),Z3998⟩,⟨Z936,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u56 Z2862 56),Z4127⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R (R u106 (R Z2166 u74 74) 106) u122 122),Z3325⟩,⟨(R Z455 u74 74),Z1369,(R u79 Z2415 79),Z3823⟩,⟨(R u79 Z772 79),(R u32 Z1614 32),Z2636,Z4021⟩,⟨Z979,Z1905,(R u121 Z2939 121),Z4149⟩⟩,⟨⟨Z158,(R u56 (R u32 Z1197 32) 56),Z2214,Z3496⟩,⟨(R u79 Z551 79),(R (R Z1443 u76 76) u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1724 36),(R u37 (R u21 Z2710 21) 37),Z4044⟩,⟨Z1024,Z1958,Z3105,Z1024⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1069 85),(R u56 Z2019 56),Z3199⟩,⟨(R u78 Z293 78),(R u121 Z1274 121),Z2343,Z3632⟩,⟨(R u78 Z651 78),(R u32 Z1504 32),Z2541,(R Z3938 u76 76)⟩,⟨Z921,Z1811,Z2799,Z4089⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1109 85),(R u57 Z2076 57),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z400,(R (R Z1337 u74 74) u122 122),(R u106 (R u78 Z2374 78) 106),Z3755⟩,⟨(R u79 Z755 79),(R u32 Z1554 32),Z2594,Z4002⟩,⟨Z945,(R u37 Z1879 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4133⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),Z2170,Z3352⟩,⟨(R (R Z484 u14 14) u42 42),Z1378,(R u127 Z2420 127),Z3866⟩,⟨(R u79 Z776 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2644 u123 123),Z4027⟩,⟨Z983,(R u37 Z1911 37),(R u121 Z2943 121),Z4157⟩⟩,⟨⟨Z162,(R u56 (R u32 Z1202 32) 56),(R Z2221 u123 123),Z3505⟩,⟨(R u79 Z557 79),(R u21 Z1449 21),Z2466,Z3915⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1755 106),(R u101 (R u85 Z2736 85) 101),Z4051⟩,⟨Z1036,(R u37 Z1969 37),(R u127 (R u121 Z3132 121) 127),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1077 21),Z2026,(R Z3209 u122 122)⟩,⟨(R u79 Z334 79),Z1288,Z2358,Z3661⟩,⟨(R u78 Z705 78),(R u32 Z1515 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3984⟩,⟨Z925,(R Z1815 u100 100),Z2806,Z4093⟩⟩,⟨⟨(R Z87 u74 74),Z1129,(R u121 (R u106 Z2100 106) 121),Z3302⟩,⟨Z404,Z1341,Z2387,Z3773⟩,⟨(R u79 Z761 79),(R u127 Z1592 127),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4007⟩,⟨Z957,(R u101 Z1890 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4138⟩⟩,⟨⟨Z139,Z1182,Z2188,Z3420⟩,⟨Z520,(R Z1391 u123 123),(R u79 Z2426 79),Z3898⟩,⟨(R u32 Z796 32),(R u37 (R u1 Z1672 1) 37),Z2677,Z4032⟩,⟨Z989,(R u101 Z1934 101),Z3095,Z989⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z1233 u96 96) u120 120),Z2255,Z3521⟩,⟨Z567,(R u21 Z1462 21),Z2478,(R Z3922 u76 76)⟩,⟨Z883,(R Z1761 u100 100),Z2753,Z4057⟩,⟨Z1040,(R u101 Z1986 101),(R u127 (R u121 Z3144 121) 127),Z1040⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1083 21),(R u56 Z2031 56),(R u127 Z3241 127)⟩,⟨(R u79 Z344 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3670⟩,⟨(R u78 (R Z718 u74 74) 78),Z1533,Z2580,Z3990⟩,⟨Z929,(R u36 Z1831 36),(R u127 Z2849 127),Z4100⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1140 21),(R u106 Z2145 106),Z3319⟩,⟨(R u1 Z415 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u127 Z2411 127),Z3816⟩,⟨(R u79 Z767 79),(R u127 (R u79 Z1598 79) 127),Z2626,Z4014⟩,⟨Z969,(R u101 Z1895 101),(R u57 Z2926 57),Z4143⟩⟩,⟨⟨(R u36 Z151 36),(R u56 (R u32 Z1191 32) 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3473⟩,⟨Z532,Z1424,Z2437,Z3902⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2696 u100 100) u120 120),Z4040⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R Z3099 u122 122) u123 123),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1242 57),(R u37 Z2278 37),Z3555⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u85 Z1482 85),Z2485,(R Z3927 u76 76)⟩,⟨Z898,(R u36 Z1773 36),(R u56 Z2767 56),Z4062⟩,⟨(R u21 Z1057 21),(R u101 Z1996 101),Z3167,(R u21 Z1057 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

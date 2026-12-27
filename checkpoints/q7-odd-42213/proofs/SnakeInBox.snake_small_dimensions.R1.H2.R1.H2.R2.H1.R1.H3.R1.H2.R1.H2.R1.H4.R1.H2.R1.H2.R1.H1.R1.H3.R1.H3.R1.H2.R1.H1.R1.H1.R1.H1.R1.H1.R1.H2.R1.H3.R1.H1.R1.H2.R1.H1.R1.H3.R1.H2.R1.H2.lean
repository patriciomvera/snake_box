import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2610775 : Store4 := (node (node (node (node (node (lf 57349) (lf 8781505959783715618958) (lf 123709622509721) (lf 3440961)) (node (lf 13758472325) (lf 12685107355) (lf 1585320401457348688) (lf 3506545)) (node (lf 153933305774088) (lf 140750441906352) (lf 2056371) (lf 14228414548)) (node (lf 100617059377319) (lf 6376005711) (lf 3514795) (lf 2031811))) (node (node (lf 2483200005) (lf 106114751766697) (lf 68725987057755) (lf 3244363)) (node (lf 1466515) (lf 12953559227) (lf 15906709669) (lf 3359103)) (node (lf 103364428988556) (lf 14295801989) (lf 2056315) (lf 13087604776)) (node (lf 1044928033423917192) (lf 794705) (lf 3244315) (lf 16644833376))) (node (node (lf 4765048839) (lf 12282388627) (lf 14832853205) (lf 3490135)) (node (lf 14295408787) (lf 1564735) (lf 876643) (lf 117657408552976)) (node (lf 1335331) (lf 180325276237832) (lf 141304224653533) (lf 15772057652)) (node (lf 1053944579064430754) (lf 14430150867) (lf 3162411) (lf 1053944579064430754))) (node (node (lf 79790579942186610048679940) (lf 103366241058964) (lf 53332690001999) (lf 3539297)) (node (lf 1253511) (lf 1581121) (lf 202317387923504) (lf 10201423896)) (node (lf 99517145063557) (lf 6241787981) (lf 141304157634784) (lf 117660629778496)) (node (lf 15906218125) (lf 972894631594852500) (lf 3359031) (lf 15906218125)))) (node (node (node (lf 1204357) (lf 4362477615) (lf 136903762026649) (lf 3547567)) (node (lf 11745239183) (lf 35738222026805) (lf 1585320401323032608) (lf 3539315)) (node (lf 14563877001) (lf 680003) (lf 1126035161941164210) (lf 15033720928)) (node (lf 1384489) (lf 14027448519) (lf 3211529) (lf 123159530176596))) (node (node (lf 11074084997) (lf 864788446912544936) (lf 68725987057741) (lf 3359055)) (node (lf 46730922074131) (lf 16980091067) (lf 129757943185572) (lf 3473791)) (node (lf 120958896734348) (lf 647239) (lf 1007707) (lf 11275165736)) (node (lf 483373) (lf 123709085573265) (lf 3326241) (lf 16912449643))) (node (node (lf 1368199) (lf 33538661720085) (lf 15101305045) (lf 3293533)) (node (lf 14295441557) (lf 4362592311) (lf 2056427) (lf 138548129792016)) (node (lf 811043) (lf 1695949) (lf 1153060609606779068) (lf 12214362166)) (node (lf 7315267629) (lf 8043744303020015894674) (lf 3309867) (lf 7315267629))) (node (node (lf 84122371432581) (lf 170427993702438) (lf 6376054863) (lf 3457383)) (node (lf 14429659271) (lf 1441187619047702560) (lf 1007699) (lf 11274616867)) (node (lf 12148056197) (lf 7315628109) (lf 3162371) (lf 16644571200)) (node (lf 4228259887) (lf 52232641470535) (lf 3506487) (lf 4228259887)))) (node (node (node (lf 1597575) (lf 35737416572945) (lf 1117015867454554264) (lf 3375433)) (node (lf 82209907429036952849055752) (lf 68723839311925) (lf 141302345441489) (lf 3219847)) (node (lf 155037179789339) (lf 1728707) (lf 141303956300009) (lf 2031651)) (node (lf 1333091880732508168) (lf 8781650092566125265038) (lf 3178773) (lf 138552693194836))) (node (node (lf 13221601413) (lf 3959857203) (lf 12839492374438441861204) (lf 3424597)) (node (lf 46732801155093) (lf 12953559213) (lf 24025776198) (lf 9663963152)) (node (lf 122058542629006) (lf 5839118407) (lf 1135045110511911098) (lf 100067638165556)) (node (lf 1417379) (lf 123159329751184) (lf 3309861) (lf 1417379))) (node (node (lf 1677795335) (lf 11363464594523139899412) (lf 139103053717709) (lf 3318163)) (node (lf 12147925125) (lf 11732417495893935570990) (lf 13429788191944845393964) (lf 98966247473176)) (node (lf 1859747) (lf 1695939) (lf 25636585566) (lf 123157516910646)) (node (lf 11879686309) (lf 1531274456545771540) (lf 3211569) (lf 11879686309))) (node (node (lf 756688309476966532) (lf 12282388647) (lf 123710025162959) (lf 3309933)) (node (lf 14429905043) (lf 106115691421873) (lf 679987) (lf 12214255651)) (node (lf 3154452519) (lf 14832738501) (lf 3252619) (lf 14362001475)) (node (lf 11142112670088899641358) (lf 188022797295686) (lf 3277117) (lf 11142112670088899641358)))) (node (node (node (lf 1089541) (lf 91880723694654925561987088) (lf 14967087323) (lf 3490121)) (node (lf 936845489248256136) (lf 11658900736126696767532) (lf 1153045214564909264) (lf 3441021)) (node (lf 12550627475) (lf 5167947781) (lf 140754200477928) (lf 98967321215016)) (node (lf 128104984289417) (lf 6510223439) (lf 3424537) (lf 16644751446))) (node (node (lf 7231862348606289805445) (lf 12282405043) (lf 123709890978005) (lf 3359063)) (node (lf 10268876947) (lf 139100905971885) (lf 16712016041) (lf 100065222246416)) (node (lf 53330676293649) (lf 4765294601) (lf 1711436586065690716) (lf 116560312827956)) (node (lf 1532079) (lf 6107603027) (lf 3424553) (lf 1532079))) (node (node (lf 22541666230281) (lf 103366241173668) (lf 9298167940976811344076) (lf 3440993)) (node (lf 7822230218758660702340) (lf 12953575607) (lf 7315529777) (lf 13087473688)) (node (lf 10773096719422698307588) (lf 1925339) (lf 141304224751841) (lf 138550679928886)) (node (lf 12684992677) (lf 121510599237829) (lf 3424565) (lf 12684992677))) (node (node (lf 95117487743109) (lf 4228358203) (lf 14967038159) (lf 3408241)) (node (lf 14429905031) (lf 1153027620231151792) (lf 2023635) (lf 1597475)) (node (lf 30239724199943) (lf 15906480269) (lf 3375365) (lf 1925187)) (node (lf 16040468655) (lf 123709622509781) (lf 3277119) (lf 16040468655))))) (node (node (node (node (lf 155655) (lf 1450033) (lf 136903762043033) (lf 3473729)) (node (lf 918828891648401540) (lf 16845889723) (lf 1585320401457348640) (lf 3539313)) (node (lf 153933775577096) (lf 1597507) (lf 1859795) (lf 14362001443)) (node (lf 96218610196615) (lf 6375989319) (lf 3522821) (lf 16912449603))) (node (node (lf 4630814725) (lf 97318390276241) (lf 68725718605909) (lf 3260747)) (node (lf 1728659) (lf 139101174472891) (lf 15637979301) (lf 3383707)) (node (lf 120956615032972) (lf 954875284410613892) (lf 1024123) (lf 116559507521576)) (node (lf 1044931881915957384) (lf 6510223377) (lf 3293467) (lf 138553498501216))) (node (node (lf 1122439) (lf 12550824083) (lf 16980353243) (lf 3539287)) (node (lf 117110136283283) (lf 35738356244535) (lf 1007723) (lf 123154966773776)) (node (lf 303139) (lf 180325276221448) (lf 141304224653501) (lf 16644472884)) (node (lf 1417261) (lf 14698586323) (lf 3195179) (lf 1417261))) (node (node (lf 84122371432583) (lf 1499191) (lf 6510338135) (lf 3359079)) (node (lf 1499289) (lf 35738356260897) (lf 24696717360) (lf 15771828248)) (node (lf 12148088997) (lf 7315529805) (lf 141304157634752) (lf 123158187999296)) (node (lf 8707709976289488437388) (lf 990909030104334484) (lf 3408183) (lf 8707709976289488437388)))) (node (node (node (lf 1335429) (lf 35737416605737) (lf 136904298930329) (lf 3178821)) (node (lf 13892722831) (lf 68723839311931) (lf 123709890961617) (lf 3252619)) (node (lf 119307280490633) (lf 811075) (lf 16712130775) (lf 1925155)) (node (lf 10920688686960707141640) (lf 14966989007) (lf 3293453) (lf 14227955796))) (node (node (lf 13221568645) (lf 864788446912544912) (lf 68725718556749) (lf 3457359)) (node (lf 46732801122323) (lf 106115557138605) (lf 127558517031076) (lf 3506559)) (node (lf 1269903) (lf 712775) (lf 1007675) (lf 15771959336)) (node (lf 483375) (lf 123709085556881) (lf 3178789) (lf 16913358972))) (node (node (lf 1630343) (lf 1387141674136125476) (lf 139103322218701) (lf 3342685)) (node (lf 99516071190661) (lf 4362592303) (lf 1941613) (lf 10200834072)) (node (lf 1351843) (lf 1679555) (lf 1139548160517701820) (lf 13087719478)) (node (lf 4094009381) (lf 1744981) (lf 3326251) (lf 4094009381))) (node (node (lf 92918464454789) (lf 170428463505446) (lf 12913153249393756520526) (lf 3506535)) (node (lf 14429905049) (lf 11806208975238779502624) (lf 1007667) (lf 11275624488)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 3187075) (lf 138551351017536)) (node (lf 4228243495) (lf 1540282755446358086) (lf 3522871) (lf 4228243495)))) (node (node (node (lf 1335443) (lf 4362477609) (lf 1794139) (lf 3408201)) (node (lf 792713258540826760) (lf 68723839311917) (lf 1013431976714764496) (lf 3375485)) (node (lf 1269907) (lf 1859779) (lf 141303956299993) (lf 2031779)) (node (lf 1333091880732491784) (lf 1712209) (lf 3277077) (lf 123159664394326))) (node (node (lf 11074183301) (lf 3557187603) (lf 12839492374438441861196) (lf 3473749)) (node (lf 46732801122309) (lf 139101174472877) (lf 24025776166) (lf 10939924496)) (node (lf 35736342700049) (lf 5839052807) (lf 2072701) (lf 105565196386356)) (node (lf 1532077) (lf 123159329734800) (lf 3227943) (lf 1532077))) (node (node (lf 2751537159) (lf 1387141674136010772) (lf 14832804045) (lf 3342687)) (node (lf 14295408773) (lf 106115691405495) (lf 16980484301) (lf 100065759117336)) (node (lf 1351717) (lf 1794255) (lf 25636585534) (lf 12214689846)) (node (lf 12685025453) (lf 1531270608053633044) (lf 3309873) (lf 12685025453))) (node (node (lf 1155085) (lf 12819292327) (lf 15101321431) (lf 3342701)) (node (lf 1499271) (lf 141300197744817) (lf 1666398938913718322) (lf 12215148598)) (node (lf 30239321546759) (lf 15906480325) (lf 3293443) (lf 14362894422)) (node (lf 11879702695) (lf 1540282755446358086) (lf 3309885) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 106114751783081) (lf 9224371956933029675162) (lf 3539273)) (node (lf 936845489248239752) (lf 11658900734477227950124) (lf 1153045214430691536) (lf 3473789)) (node (lf 14832328845) (lf 5704818693) (lf 140754200477912) (lf 100066832859176)) (node (lf 792726454291169416) (lf 6510223437) (lf 3473689) (lf 138552827412566))) (node (node (lf 1105927) (lf 12550840499) (lf 139103322218715) (lf 3408215)) (node (lf 99516071190675) (lf 16980091061) (lf 16644907176) (lf 105562780467216)) (node (lf 1297071879269580816) (lf 5436383241) (lf 1711436586065690684) (lf 117659824472116)) (node (lf 1925295) (lf 5704933395) (lf 3457321) (lf 1925295))) (node (node (lf 1677860873) (lf 103366241173652) (lf 1826911) (lf 3473761)) (node (lf 1253523) (lf 12953575599) (lf 24696946768) (lf 116558433779736)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 141304224751809) (lf 12885450816)) (node (lf 11611185293) (lf 119311307415701) (lf 3473717) (lf 11611185293))) (node (node (lf 11611021453) (lf 4094124083) (lf 1843297) (lf 3441009)) (node (lf 1253401) (lf 140750441922748) (lf 2023603) (lf 1335363)) (node (lf 3691372583) (lf 8707854109071898083468) (lf 3416479) (lf 1597547)) (node (lf 12819226791) (lf 136903762043093) (lf 3350935) (lf 12819226791))))) (node (node (node (node (lf 9518817198302440767492) (lf 35737416622121) (lf 136904298930389) (lf 3506497)) (node (lf 9731956871) (lf 9224227824150620029082) (lf 12986944728738600452128) (lf 3359091)) (node (lf 1261025489527668744) (lf 565315) (lf 1859763) (lf 14362632278)) (node (lf 783718705347707014) (lf 5302181903) (lf 3547567) (lf 16913031292))) (node (node (lf 78582687194285503361908741) (lf 106114751766673) (lf 53332555767885) (lf 3293515)) (node (lf 1220629) (lf 12685107381) (lf 15906414757) (lf 3408255)) (node (lf 120958896783508) (lf 1630279) (lf 8389615707) (lf 117659019165736)) (node (lf 1044931881915941000) (lf 663569) (lf 3211553) (lf 2031723))) (node (node (lf 11208302727) (lf 6863008549520194945170) (lf 123709890928845) (lf 3178845)) (node (lf 10268876933) (lf 4362592315) (lf 1941739) (lf 15771762704)) (node (lf 319523) (lf 745549) (lf 1153060609606910172) (lf 138550545711156)) (node (lf 3288703013) (lf 14295916691) (lf 3244331) (lf 3288703013))) (node (node (lf 92918464454791) (lf 1396149973036711974) (lf 6510338127) (lf 3408231)) (node (lf 1761433) (lf 35738221944865) (lf 202317387923504) (lf 16644243480)) (node (lf 11342749829) (lf 6241755205) (lf 141304157438144) (lf 12885778496)) (node (lf 1433647) (lf 990910679573102740) (lf 3424567) (lf 1433647)))) (node (node (node (lf 1597573) (lf 3288703017) (lf 1008925627905638552) (lf 3227973)) (node (lf 1187857) (lf 68723570860085) (lf 141302345474265) (lf 3449251)) (node (lf 118757524668552) (lf 1614019) (lf 16712130743) (lf 1335403)) (node (lf 1333091880732508196) (lf 14027448463) (lf 3440913) (lf 15772319828))) (node (node (lf 10000375941) (lf 1466419) (lf 105181121531399715726983244) (lf 3375445)) (node (lf 29138736029701) (lf 12953559221) (lf 129757540286628) (lf 3539327)) (node (lf 1564827) (lf 5839052807) (lf 16980599003) (lf 16644374568)) (node (lf 10994736881380318609442) (lf 123159329751244) (lf 3195173) (lf 16913465468))) (node (node (lf 1122313) (lf 1387141674136125460) (lf 15101305037) (lf 3211615)) (node (lf 117108257235077) (lf 4228341815) (lf 8389501005) (lf 10939990040)) (node (lf 1368227) (lf 1794253) (lf 1153060608667254972) (lf 116560447045686)) (node (lf 7315234853) (lf 51132995510293) (lf 3457327) (lf 7315234853))) (node (node (lf 92919001325701) (lf 1396149973036711974) (lf 123710025195735) (lf 3539303)) (node (lf 1499283) (lf 1441187619047604256) (lf 811091) (lf 12080021539)) (node (lf 1368103) (lf 14832771277) (lf 3195139) (lf 14227767363)) (node (lf 3154436111) (lf 188022797295698) (lf 3391803) (lf 3154436111)))) (node (node (node (lf 1597587) (lf 3288670225) (lf 6376104027) (lf 3424585)) (node (lf 936828446616682632) (lf 68723570810925) (lf 1153045214564942040) (lf 3391869)) (node (lf 1532059) (lf 1613893) (lf 141303956185305) (lf 16912449571)) (node (lf 97318121824421) (lf 6510223439) (lf 3375385) (lf 14362173526))) (node (node (lf 13221666949) (lf 3959873587) (lf 12839492372788973043788) (lf 3490133)) (node (lf 10182981044251920580612) (lf 16980123837) (lf 196819158614054) (lf 92368640737296)) (node (lf 53328528744465) (lf 113263053914246) (lf 68727732019261) (lf 12080144436)) (node (lf 1925293) (lf 1728595) (lf 3375401) (lf 1925293))) (node (node (lf 22541666164741) (lf 103915996995749) (lf 16980353237) (lf 3375457)) (node (lf 14295670933) (lf 12953575611) (lf 16980484269) (lf 105563317338136)) (node (lf 29140078370853) (lf 1925327) (lf 210014908956734) (lf 15772074038)) (node (lf 11879686285) (lf 1531274456545656852) (lf 3375413) (lf 11879686285))) (node (node (lf 1207006484530069517) (lf 1107989974220161190) (lf 15101321423) (lf 3285391)) (node (lf 1761415) (lf 141300197728433) (lf 2056439) (lf 12885426211)) (node (lf 3691323431) (lf 13758931085) (lf 3326211) (lf 15033172035)) (node (lf 12819243183) (lf 14564384967) (lf 3326269) (lf 12819243183)))) (node (node (node (lf 2483101701) (lf 97318524493969) (lf 1810525) (lf 3162443)) (node (lf 10109185075051814354963) (lf 11658900736126696718380) (lf 1859683) (lf 3506557)) (node (lf 12684796045) (lf 11953868503918561476612) (lf 136905708339416) (lf 105564391079976)) (node (lf 1044931881915957412) (lf 663629) (lf 3490073) (lf 15033262176))) (node (node (lf 2617319431) (lf 12148170899) (lf 15101305051) (lf 3424599)) (node (lf 117108257235091) (lf 16980091053) (lf 1925227) (lf 13087408144)) (node (lf 1297089471455625232) (lf 180325276237892) (lf 1711436586065559612) (lf 123157382692916)) (node (lf 1532067) (lf 6107619411) (lf 3506473) (lf 1532067))) (node (node (lf 2751602697) (lf 99517749035156) (lf 53332690034775) (lf 3490145)) (node (lf 12282175635) (lf 12819325111) (lf 24696946736) (lf 117657945423896)) (node (lf 99517413531813) (lf 1679437) (lf 141304224555201) (lf 13087801408)) (node (lf 15906218149) (lf 990910679573217476) (lf 3506485) (lf 15906218149))) (node (node (lf 13758505101) (lf 8254890043) (lf 53332690051153) (lf 3457393)) (node (lf 18143619751945) (lf 1153027620231151792) (lf 2056419) (lf 1597603)) (node (lf 3691307015) (lf 1695823) (lf 3449251) (lf 1925315)) (node (lf 16040452263) (lf 119311441764505) (lf 3375425) (lf 16040452263))))) (node (node (node (node (lf 1106053) (lf 3288719401) (lf 123709622493337) (lf 3522881)) (node (lf 113809185431687) (lf 1548349) (lf 1585320401457250336) (lf 3391859)) (node (lf 14563877013) (lf 581699) (lf 1728691) (lf 15033172003)) (node (lf 819750800901554310) (lf 12322848423588720590862) (lf 3383707) (lf 117661971955796))) (node (node (lf 10000343173) (lf 106114751733905) (lf 68725987057749) (lf 3342667)) (node (lf 29138736029715) (lf 139100906021045) (lf 129757943185604) (lf 3441023)) (node (lf 120958896783500) (lf 5839118407) (lf 8389615675) (lf 123156577386536)) (node (lf 385069) (lf 6510223377) (lf 3293473) (lf 2031851))) (node (node (lf 13355835527) (lf 1482805) (lf 139103322218709) (lf 3277149)) (node (lf 12147957909) (lf 35738356211759) (lf 1925347) (lf 16644177936)) (node (lf 417827) (lf 12175328519692063703106) (lf 1153060609606910140) (lf 105565330604086)) (node (lf 4094042157) (lf 14698602707) (lf 3260715) (lf 4094042157))) (node (node (lf 92919001325703) (lf 170428463505458) (lf 6376087639) (lf 3424615)) (node (lf 12282175623) (lf 1441187619047702576) (lf 1007715) (lf 138548666662936)) (node (lf 12148121765) (lf 7315497029) (lf 141303889002688) (lf 15772155968)) (node (lf 3288719399) (lf 1761367) (lf 3473719) (lf 3288719399)))) (node (node (node (lf 1335431) (lf 4362477613) (lf 1117012018962530456) (lf 3342661)) (node (lf 26939175854089) (lf 35738221977645) (lf 141302345474257) (lf 3187075)) (node (lf 155037179535378) (lf 1630403) (lf 16577650871) (lf 1925283)) (node (lf 1333088032240467976) (lf 13893165199) (lf 3358995) (lf 16644735060))) (node (node (lf 11074117765) (lf 3691421747) (lf 12839366271999406669900) (lf 3391829)) (node (lf 46730922074117) (lf 139101174472885) (lf 129757942939812) (lf 83572547584016)) (node (lf 12819062927) (lf 581639) (lf 16980598971) (lf 138549740404776)) (node (lf 1433773) (lf 114912791199888) (lf 3227941) (lf 1433773))) (node (node (lf 22541666164743) (lf 1387137825643986964) (lf 16980386013) (lf 3277151)) (node (lf 117110136316053) (lf 4228309039) (lf 8389500973) (lf 92369177608216)) (node (lf 1466531) (lf 1925325) (lf 8255168575) (lf 117659958689846)) (node (lf 7315365933) (lf 1531274456545771588) (lf 3178801) (lf 7315365933))) (node (node (lf 92919001391241) (lf 12819292339) (lf 15101321435) (lf 3178861)) (node (lf 1761427) (lf 1441187618913386528) (lf 811059) (lf 12080930868)) (node (lf 30239724216359) (lf 15906513101) (lf 3227907) (lf 14228676692)) (node (lf 4228243471) (lf 188022327492678) (lf 3178813) (lf 4228243471)))) (node (node (node (lf 873787397950718084) (lf 4362477585) (lf 6376087635) (lf 3457353)) (node (lf 936845489248256140) (lf 11658630518499585720364) (lf 1153045214564942032) (lf 3416479)) (node (lf 1794203) (lf 5704884293) (lf 1153058410315186392) (lf 16912769148)) (node (lf 128104984289447) (lf 663631) (lf 3408153) (lf 15772336214))) (node (node (lf 13221798021) (lf 3691405331) (lf 12839492374438441812044) (lf 3539285)) (node (lf 10182981059645083369476) (lf 12685058221) (lf 24025546790) (lf 98965710602256)) (node (lf 53330676293657) (lf 5436399685) (lf 68726792364093) (lf 13087703092)) (node (lf 1433763) (lf 5839167571) (lf 3408169) (lf 1433763))) (node (node (lf 1677795333) (lf 103915996881045) (lf 16980353229) (lf 3408225)) (node (lf 117110136283269) (lf 106115691372719) (lf 1135037413930401964) (lf 10201096216)) (node (lf 29139809902597) (lf 1794243) (lf 25636356158) (lf 16644489270)) (node (lf 15906250925) (lf 117112149942421) (lf 3391797) (lf 15906250925))) (node (node (lf 9731940485) (lf 1531963) (lf 14967070935) (lf 3375473)) (node (lf 1761463) (lf 106115624304816) (lf 2023651) (lf 12886237248)) (node (lf 2751782919) (lf 14832738445) (lf 3350935) (lf 15033983072)) (node (lf 11879702671) (lf 9076798002144061571270) (lf 3211583) (lf 11879702671)))) (node (node (node (lf 4630585349) (lf 106114751783057) (lf 53332555817045) (lf 3195211)) (node (lf 1220755) (lf 106115557187765) (lf 15906709701) (lf 3539325)) (node (lf 14832607373) (lf 14295867589) (lf 140754200363224) (lf 11274838056)) (node (lf 8560081976655523119240) (lf 6510223437) (lf 3522841) (lf 15772418144))) (node (node (lf 4764803079) (lf 12550856883) (lf 139103053766869) (lf 3473751)) (node (lf 12147925139) (lf 9298023808194401697964) (lf 893035) (lf 116557896908816)) (node (lf 1297089473536073744) (lf 180324605132808) (lf 1711436585126035516) (lf 12080472116)) (node (lf 1925307) (lf 5839151123) (lf 3522857) (lf 1925307))) (node (node (lf 2751668233) (lf 846776247694688404) (lf 6510338139) (lf 3514795)) (node (lf 14429659283) (lf 12819292335) (lf 202317387923504) (lf 123155503644696)) (node (lf 11611218085) (lf 5436448837) (lf 141303956119745) (lf 116561118134336)) (node (lf 15906349229) (lf 990910679573217428) (lf 3522869) (lf 15906349229))) (node (node (lf 11610988677) (lf 94905178124558541550665754) (lf 53332690051105) (lf 3482023)) (node (lf 153933775577108) (lf 140750441922736) (lf 2056403) (lf 14227767331)) (node (lf 88858040197222780681601030) (lf 5436465223) (lf 3482023) (lf 2031683)) (node (lf 16040583343) (lf 136904298930391) (lf 3408193) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfaa3d7c32b07d5 0x152a3d8c33108c2 0x1a3432c47b388aa 0x58413047b58b32) (w 0x148c2aa47b781a2 0x1eee1db83ec8f73 0x1ef60ec81db0241 0x1efe29c84e9079d)) (q (w 0x9323e0c4e90aa9 0x1f1611787c38162 0x18e23e3c2ad04b5 0x1f2e30887c98d46) (w 0x17a425a84ef04d1 0x19042bf85810cd2 0xcac0ba83f10c7e 0x1f3635185e08aff))) (q (q (w 0x3fc13387cf8b2a 0x1a523e8c0b1045e 0x1f5632b87d38d2e 0x99a3ebc7c90b29) (w 0x17a42aa87d989d6 0x19042be85810d4e 0x11bc1ad47db8c7a 0x13c41f647dd88ea)) (q (w 0x1f8627f83de8fbf 0xf423f1c22f04cd 0x1a8c35047e5876e 0x5a3f4c6930fcf) (w 0x19e23f5c0db01c2 0x136c29c87ed8fa6 0x156c2ac87628fdf 0x1e8c2af876a8fe3)))) (q (q (q (w 0xb6c0e047f38fe2 0x33c1ef47f585aa 0x18e4351862c8fef 0x1fee34b85fe8ff3) (w 0x19523fec6910c3d 0x200635087ff8d46 0x1a142794803890e 0x1a342ec46858b0e)) (q (w 0x19a433f863e900b 0x202634b862e900f 0x12e43b4480b8cae 0x18e2407c71d101b) (w 0x20461f587ff8ffe 0x181432ec65f0cb9 0x20563fd85d69027 0x205e2bd85d7049d))) (q (q (w 0x154240cc68d0c61 0x155240dc3eb09d2 0x1a8c2fe481d8592 0x20863e685fc903f) (w 0x96a411c2ed04ca 0x8840e0482589f6 0x7bc0f68264904f 0x7be2f0826483db)) (q (w 0x1542414c22f049d 0x1a8c33b482b89d6 0x19e2417c663105b 0x194431248318d2e) (w 0x20ce0d683470b92 0x146a41ac50b0a35 0xe1440d48378a1a 0x206e0ae8260870b))))) (q (q (q (q (w 0x152241cc2af0a91 0x172a41dc41d050e 0xf7a2e5c1ad0aee 0x1f041f5483d8782) (w 0x210615d8548907f 0x1ce2421c52f0381 0xf7a422c0c70192 0x7440e0484788aa)) (q (w 0x212e34b85d69093 0x1e063898781002d 0x96a426c80b0911 0x207c350484f8576) (w 0x213642683d490a3 0x1b9a429c65f0c69 0x5340d04855884e 0x1a8c33148578296))) (q (q (w 0x216e294855490b3 0x6b242ec4f107a5 0x20b435045c98b92 0x20b622788408d43) (w 0x152242fc8510aa5 0x1dcc3f5486189ea 0x213a3f5c0e50e0a 0x201434c484f8472)) (q (w 0x94c432c53d10c7 0x21a603b809290cf 0x1a52435c2c904c9 0x1a5c2db47fb8ff6) (w 0x314086486d8bae 0x21c61b984d690df 0x20fa439c4f10499 0x15f42c086a70c82)))) (q (q (q (w 0x118c13285e50bd2 0x1a3431e483f8592 0xfac43bc6a710eb 0x13ac278881d10f3) (w 0x185241fc463107e 0x21f632c887b8d1a 0x2206243887f8682 0x1a9c2f2c68d0bc9)) (q (w 0x22162aa82651107 0x15ba443c05d0d5d 0x142e288898d16 0x12ac0ee84d69117) (w 0x7740d2488d894e 0x702447c4d703ae 0x1a342dc48918572 0x634449c67b0b73))) (q (q (w 0xa9e1538890912b 0xd1c00288890c41 0x12243ea853c9113 0x161c2f082689123) (w 0x2266117824a912f 0x97244dc68b0c41 0x118c1f5489d8472 0x18bc34b8612913f)) (q (w 0x7be2c381ee9143 0x106a411c2c91045 0x12a2451c1170886 0x8bc13248a589a6) (w 0x22a60b38258914f 0xaa615482bd0381 0x1552455c1630951 0x1f3430848ad9002)))))) (q (q (q (q (q (w 0x15d62bb8574915f 0x69425581d710e1 0x12022bbc1630952 0x1a4a438c6ab0cba) (w 0x197c32048b18f92 0x1ee245ac5e91167 0x1a9c241853d05c6 0x161c2be86550d26)) (q (w 0xedc1f586390c7a 0x229a2c3c4270a46 0xc5425548b78592 0x22ee291853c9173) (w 0xba245ec3a1090d 0x120a45fc4831026 0x1a6429c48119022 0x23061e886310afa))) (q (q (w 0xba2461c3b707d5 0x1222462c24d102a 0x1ffc24148c78742 0x232e1fd85169193) (w 0x9a2466c7fb0a75 0x8bc1f888cf916a 0x234e267853a91a3 0x16f446ac65f0c31)) (q (w 0x167e2c2859e8b7b 0xac43fa48d7820a 0x121a46cc30105fe 0x206434c48db874e) (w 0xc5429c83d511bb 0x237e25484ab0996 0x238629e84e907a1 0x15f42c086990c6a)))) (q (q (q (w 0x122c0c5d90bba 0xf422b7c5710ade 0x1a64278857d0c62 0x15c62c0853d049a) (w 0xbe22bec7f9113d 0x122217cc1fb03e6 0x16408145d9826a 0xf2c23d840c8c63)) (q (w 0x2c414885708c6b 0x23961b3853891c7 0x16fa473c23904b1 0x23a60c885bf8b0a) (w 0x9942f5c5850bd5 0xbdc160855291d7 0xe841a048ed8406 0x49a478c05f11df))) (q (q (w 0x2c441448f3822a 0x177e2c285de9053 0x239a445c88b0359 0x21f424448f582ce) (w 0x17661d085d891ef 0x23e627585810499 0x238e47182910162 0x6b247dc71d0e32)) (q (w 0x13bc13245c58b8a 0x23fe02f833e91fb 0x702310c621068d 0xa940e04901853e) (w 0x240e3b382a5856e 0x14f23fdc7fb0a7d 0x1a541e7890589d2 0x19f2317c57b0c5e))))) (q (q (q (q (w 0x241e32d867d8cfe 0x97a484c48909ca 0x1a0a485c8410a02 0x161630384e50b0a) (w 0x1c2486c03304b5 0x76412d490f8052 0x244e058824e9223 0x166c30bc67f0c2d)) (q (w 0x245e03d81e2922b 0xf4a48cc9150209 0x13ac40e491b9142 0x247e03b8128923b) (w 0x1ad2490c4d50a95 0x23ba491c05f00b6 0x1222492c05f1232 0x12a2493c1050f6a))) (q (q (w 0xc541e9492989aa 0x1f3c081492b8956 0x20242cb492d84d6 0x15ac2b48004925f) (w 0x15ae16c82f68ad3 0x16ea498c7c90ba9 0x24ce2cd85bb8cfe 0xfba49ac7d707dd)) (q (w 0x118c2c34937919e 0x24e649780fe8b0f 0x51c489493b87a2 0x17dc168493d8286) (w 0x166634685988bef 0xedc44f493f8c02 0x2b402b8104913f 0xbbc40f86389283)))) (q (q (q (w 0x207e11782688c73 0x250e052841d07bd 0xfba4a2c3210955 0x17c081494789e2) (w 0x252e05681049293 0x4924a6c3fb0a39 0x1ec04b494f8226 0x934275853c92a3)) (q (w 0x15ee2bd85d70d2a 0x121a0cac1950951 0x40a2ebc3f10ffe 0xc841f24953922a) (w 0x255e02f810492ab 0x19824acc4630e49 0x13ac12648d791ae 0x2576204851c92b7))) (q (q (w 0x1472409c8130911 0x1a404a495f8806 0x258e35185b492c3 0xf1442345e18bc2) (w 0x133c14a853a92cb 0x25a63ff848092cf 0x1ff61a387fd0c99 0xafa4b0c07712c1)) (q (w 0x84417742818502 0x9b445a83ee92d7 0x2406155890084db 0xf224b6c16904b9) (w 0x1a8426e40a38146 0x208413543c98aa2 0xdcc254496f85da 0x102c28e49718956))))))) (q (q (q (q (q (q (w 0x14fc46e83ce92e7 0x25de449819092eb 0x14f24bcc3c107c1 0x24cc08248dd91ba) (w 0x6424bdc05f0322 0x23d40e0497d80be 0x28c284497f9202 0x13241ac84c70efa)) (q (w 0x260627684b08147 0x87c480498387de 0x9624c2c2ff05f6 0x13ec4c3c5470942) (w 0x262628f851b09ea 0x9624c5c3ff1069 0x75c2a3850103a2 0x263e1d28340931b))) (q (q (w 0x138a46ec8dd07a1 0x264e2a889918d42 0x146a4cac68d0d4d 0x22841a14997880a) (w 0x266e2af898a9333 0x243611c890d11cd 0x26761e3846d07ed 0x1ee24cfc0f10f01)) (q (w 0x18f631e868d0d4e 0x26863dd87f907a1 0x7024d1c65f0cd5 0xfba4d2c2a10562) (w 0x18624d3c4b7100e 0xb5c4bf46199346 0x4a24bfc27505a6 0x1f2c19f41db83b6)))) (q (q (q (w 0x268e346867a8f97 0x20ca4d4c66709ba 0x133c16682cf08ce 0x154c2a8838106c6) (w 0x19dc35384e309ba 0x198c33386a30d1a 0x26ae2918175096e 0x12ca4d6c67709c5)) (q (w 0x1fe41f749a99352 0x1fe61db832b0fca 0x32c086802904b9 0x26c6286851c935f) (w 0x13bc32f866b0969 0xb5c4d246418c82 0x12c24d9c2ff0602 0x190413649b589ce))) (q (q (w 0xabc4c4464187de 0x26564ca8666936f 0x1f724c9c5231325 0x19a23eec7370e82) (w 0x11cc24c46698cfe 0x11b421e84949373 0x198e4b186629377 0x9824b1c4a307c1)) (q (w 0x268c30a49bd818e 0x268e0f982fe8c2b 0x26fe15589010fea 0xbec18082250fe9) (w 0x80604482009383 0x24044df87f5043e 0x96a4dfc9c10556 0x113c2a449c38a02))))) (q (q (q (q (w 0x271e16981c0938b 0x9824e4c1150509 0x4924e5c0270052 0x132c25649cd822a) (w 0x274633184b6939f 0x8ec424c1f51091 0x274e180825b04c2 0x13924eac0cf07c1)) (q (w 0x9624ebc5390fda 0xc541a149d98a0a 0x2776282825c93b7 0x124efc3c113a9) (w 0x148c4eb45758aea 0x27860eb84ac93af 0x268e16b89a304e9 0x9d24f1c16904c1))) (q (q (w 0x18541a041fd83fa 0x279e1d284e313cb 0xcfa488c91104b9 0x20c426e491b9236) (w 0x182430346958d2a 0xbe01781288c0f 0x269a418c2150d5d 0x157c41b49e98656)) (q (w 0x27b610a86be93d7 0x9d24f7c7f505fd 0x26542ab49f18092 0x199e346866693e7) (w 0xf7a346c3a50d5d 0xa8c0e049f5888e 0xedc4d049f78566 0x27e601583e09343)))) (q (q (q (w 0x27ee27c80cd021a 0x154a4fec49f0a89 0x226c30649ff8a46 0x13f4256489b868e) (w 0x140426285469403 0xabc17d825b13a6 0x9160a7824493a7 0xcd2298c4c90a61)) (q (w 0xc341914335861e 0x61e0a681868647 0x135a0c2c14d0309 0x52c0b544d7898a) (w 0x232e28588ca82d7 0x2532501c50d0a31 0xff44ef494d8a16 0x21260a5884893bf))) (q (q (w 0x13423e3c0c70f8d 0x5140bf44d1897e 0xc76182831c82ff 0x56a0acc14302b1) (w 0x1bdc481415b8286 0xae615c898c9207 0xe12447c4c5111d 0x15cc002438588d2)) (q (w 0x162b680048ae7 0x922b6c5790049 0x163c04e40258b06 0x15e62e081ac813b) (w 0x6b22c1c5c30359 0x17340f841ad8b8e 0x9fe2f6827e83e3 0xd1a2c7c61d068d)))))) (q (q (q (q (q (w 0x188c1a345c18c3e 0x171e31283468b87 0xe1a1a3c627068d 0x18ac1c345cd8c52) (w 0x17b634384f2870f 0x272279c68909e5 0x1a8c2e6409d8d46 0x9fe34b827e8b9b)) (q (w 0x7c22f6c6970bd9 0x19fc1c341f18cfe 0x167632f859c870f 0x15e2012c6090049) (w 0x1a3c2c745798d1e 0x16b634885ac8b1f 0x160a002c6910009 0x1a442e045838d22))) (q (q (w 0x16be34585ae8b83 0x18322d9c68b0b65 0x19d40d646098d16 0x170e33a85c2835b) (w 0x168a2c5c6510b15 0x19442d345a38ca2 0x183632886488b4f 0x171a2b9c6510ae5)) (q (w 0x17ec2fa45c78ca2 0x16a62fd85a88beb 0x5a2fdc77d002d 0xc4400b435186a2) (w 0xc3618680168623 0x5a30ec6f9002d 0xc0c00b461f8ef6 0xc3e18780168607)))) (q (q (q (w 0x5a189c313002d 0xd5c00b434b8696 0x188e390801686af 0x5a312c76f002d) (w 0x1e1400b46278eba 0x18ae3b980168c53 0x5a324c74b002d 0x1ddc00b46518db2)) (q (w 0x19d639b80168cbf 0xd6a00bc6bd002d 0x1bf41ad4015802a 0x36006835a8cff) (w 0x19fa008c01106b5 0x1c3c2fd435b8e1e 0x18760a0861c8bf7 0xc0a30fc70d0c3d))) (q (q (w 0x54418943038df6 0x188e37586228627 0x189a312c7010c49 0x1c5c31446278dee) (w 0x18ae382862a8c53 0x1942324c6f30c91 0x1c2432f46518d9a 0x19d637786748cbf)) (q (w 0x15da00bc6b3002d 0x8c444545778972 0x9340ab867f8466 0x543c0468784a6) (w 0x1a263d3800d0022 0x1ab4345c5eb04cd 0x8e40b0825c8d1f 0x1a5e1e2830c8d23))))) (q (q (q (q (w 0x188a351c3e50fee 0x271a359c0e701ba 0xc0417d821f044a 0x1b6616b82fe8d7b) (w 0x1be635e89f7043e 0x222237ec137118d 0xd0a387c3bb0772 0x23dc1a147218742)) (q (w 0x202442e824c8e6f 0x75c421474b9096 0x15c23aec54d0a92 0xfec28d457191f2) (w 0x5dc445476f8a16 0x87c0e0477382e2 0x117c42d4777844a 0xe641cf83468ef7))) (q (q (w 0x1e1611d89c88efb 0x1fde17e87770a5e 0x1372421c21305dd 0x50c0c6485b897e) (w 0xf1c451485d828a 0x1a0a444c52d08ee 0x1ddc363488b8b3e 0x40a451c7130f4e)) (q (w 0x1a0c27148f78b3e 0x171c33884d091f3 0xd9e1b383d48ce3 0x117c3bd88010905) (w 0x8dc133477b883e 0x263620f83ce846f 0x271e20f845f0905 0xa6e14d81ad0be1)))) (q (q (q (w 0x281623c84770d11 0x3400880150c4d 0x28262758264940f 0x1222505c07b0125) (w 0x1f9c2ca439f873e 0x283e2138488941b 0x15e4508c5ef052d 0x14fc29c84c304fa)) (q (w 0x284e16082fc84fb 0x14f250ac4c30a71 0x3d43c04a178a4e 0x3e44cf4a1981de) (w 0x286e0f48552933f 0x28260f481e71412 0x80250ec23904b5 0x13bc25a420185be))) (q (q (w 0x285625f8a14943f 0x28860a28143031d 0x285a511c1c70a7d 0x2bc0824a258516) (w 0xe0c2584a2780aa 0x28ae1578a1c9453 0x239a516c05f031d 0x2a421a4a2f855e)) (q (w 0x18842e1856f0c8e 0x28ce26185509463 0xf8a51ac52b0aa9 0x17c1a04a378782) (w 0x28ee23285509473 0x40a51ec2c505d1 0x7245114a3f809e 0x290618a8a369447)))))))) (q (q (q (q (q (q (q (w 0x290e08289330325 0x28ea520c0a51481 0x3541f14a4589ce 0x281a524c3c1148f) (w 0x11942aa4a078ece 0x293629585529497 0x293e133822d04b5 0x40a08dc11b012d)) (q (w 0xa2c51e4a518f6a 0x81410585c8947b 0x34008862a94a7 0xd0a52ac797002a) (w 0x295e243887d90fa 0x122252cc7d31175 0x24fc082487f90fe 0x115c221868894b7))) (q (q (w 0x1f9c48e826694bb 0x35450e491d8f9a 0x5d40c74a1d855a 0x298603b809694bf) (w 0x994531c5eb0cd9 0x233646682e894cb 0x299e232845f0b8d 0x29a6232845f0c41)) (q (w 0x16d24c6c3b91319 0xfec1ef41ef83de 0x1ab42ab4a6b8782 0x24ce499810294db) (w 0x2402537c3890759 0x27044df898503fe 0x26fe2138482930b 0x29c60a7814b04b1)))) (q (q (q (w 0x414539c7b5090d 0x29de213875894eb 0x98243ec87d0901 0x261435f4a79855a) (w 0x29c253dc7010f1a 0x1f341334a7d855a 0x1fec1774a7f8bfa 0x24723fdc293099e)) (q (w 0x17f4176491d8592 0xf4248ec2c9123a 0x154a540c4831016 0x217c1764a838fce) (w 0x20042a84a858a46 0x1542544c483150f 0x22404b4a8b8a46 0x2a3e06a825e951b))) (q (q (w 0x121a548c32507ed 0x5ec1324a299452 0x5f41344a93858e 0x12c254ac5c90ae6) (w 0x189a1bfca2906fe 0xcf2514c06500d6 0x9d254bc307060a 0xa4429d4a998302)) (q (w 0x2a7614185309537 0x2a7e28584030a35 0x236a550c3a10901 0x148c3f74aa3826a) (w 0xf2629183c8954b 0x188a553c5590a35 0x2aae06d8aa981c2 0x2ab6205850d154d))))) (q (q (q (q (w 0x136a557c44707c9 0x1aac2ab4ab18cfa 0x2ad633e84e29567 0x12ba55bc32b13cd) (w 0x1ffc1f64ab98996 0x1a408647ff8906 0x2af62ad851a9577 0x1eba359c0690d65)) (q (w 0xc544e74abf8f92 0x2b0e19484b09583 0x2b1627189070911 0x12aa563c0430219) (w 0x12941f14ac989ee 0x96c28085070a96 0x2b3632a84809597 0x2b3e05c80c50c45))) (q (q (w 0x2ace3d788b31565 0x7f2568c32b0b0d 0x3cc31141fd83fe 0x35c4b641ff81da) (w 0x2b5605f862295a7 0x2b5e06b80c30c45 0x27c611c850d13e1 0x61256cc32b07e1)) (q (w 0x1ddc46c4adb8092 0x1243114add8542 0x120a56fc275013e 0xe142e648ad915a) (w 0xe163f387c9064e 0x2ac22e6c8070961 0x201c25a4ae18996 0x2b8e35084da900f)))) (q (q (q (w 0x2b744e04ae58aa2 0x2b76068896c9383 0xbda454c2ab1151 0x16c55b4ae78eee) (w 0x2bae1fc883c95d3 0x260e3e488591305 0xd02576c1f30309 0x111c2a64aef8c22)) (q (w 0x2bce43d86a695e3 0x23d257ac8770aa1 0xedc4f442b7856e 0x2bde0e9809291eb) (w 0x1ffa56ac0d115a9 0x2be6210845d077a 0x133446387d50a7d 0x288c17747d58852))) (q (q (w 0x105c1e84a238526 0x51c1324afb882a 0x8bc1264afd828a 0x2c062af849495ff) (w 0x2c0e1ee803507bd 0x1522582c06d10dd 0x4dc07f4b07856a 0x118c16487da9613)) (q (w 0xc2418383ee9617 0x2c3e0b18260961b 0xc0a588c3930925 0x1532589c015001a) (w 0x1a2c3214b15856a 0x2c5e2ef824c8d17 0x126258cc5591059 0x12e428f4b1b8752)))))) (q (q (q (q (q (w 0x27162ac89c4963b 0x2c7e1ef837107c1 0xba2590c1690071 0x2c961488b2394fe) (w 0x147a40ec5231039 0x12c2593c40b0abe 0xc2c1838553132a 0x2cae16082fe9653)) (q (w 0x8bc2f64b2d8406 0x12e02583f6965f 0x2cc628583c107f6 0x14724afc50b12bd) (w 0xb245944b338a16 0x229419184aa9653 0xc2405883d2966b 0x148c5944b37860a))) (q (q (w 0x15642af87830eb6 0xc2c18384b09653 0x2c3431f86691673 0x19b42f5886a961b) (w 0x2cf60ba883e9677 0x257259fc4631039 0x2941264b418972 0x211e06488469687)) (q (w 0xbda5a2c3c107fa 0x13fc2a44b478fea 0x2d2e1e283de9693 0x2c4e3bc80111625) (w 0x20e25a6c1e109ad 0x11bc5894b4f8aba 0x2ca424d4b1388ea 0xa4c4694b51889a)))) (q (q (q (w 0x2d4e226849291a7 0x2d463a48b510efd 0x8bc5aac2c904cd 0x85c1d284e296af) (w 0x2d44589849896b3 0x2d460ef84d69627 0x2c4a20dc43d0835 0x1d263bf87491652)) (q (w 0x2a5a589c3c70095 0xc1c258866b11aa 0x1d241c98a978616 0xffc58687708e93) (w 0x2a5a3a4c77f0e92 0x1d263a487750742 0x1382586c21309c5 0xa4412544e18cfa))) (q (q (w 0x29b62f58a6c9653 0x29aa5adc8030aad 0xf6c12e4b5d8192 0x24bc0804b5f8956) (w 0x2d8619a83f6925f 0x248615389210381 0x20f606783fd1079 0x146a5b1c0e30e91)) (q (w 0x111c1ee4b658812 0x2da6067825c96cf 0x9725b5c50d12b9 0xa125b6c1630176) (w 0x58c44e41198232 0x2dbe1ed84aa850b 0x18925b8c29105d1 0x1e34008800d002a))))) (q (q (q (q (w 0x113403e812296e7 0x58c11d825896eb 0x209e10d882696ef 0x2de61b48415068d) (w 0x2dee16682cf1065 0xcf25bec4050a2d 0x13341ce853906ca 0x2ac059857496ff)) (q (w 0x2e0e213862e9703 0x3400880150ca1 0xb744904b858dc6 0x1f7c133492185be) (w 0x66a5c3c7c90f9a 0x9325c4c033004e 0x156c4e9467f8cfe 0x2e2e14a853c93a7))) (q (q (w 0x2e3643585e110b9 0x84c25a866310b9 0x2e3e0a481450656 0x20fe0a2832b107d) (w 0x1bfc45983b707dd 0x21ac19584050bd2 0x51c0a2883f0e0e 0xedc23187ae907f)) (q (w 0x2e4e2f488b31723 0x2ca60a181471651 0x118c21386851599 0x1c0c37f83a1076e) (w 0x5240a384030812 0x8540c54acd8a46 0x179c35886e90b76 0x134134806900da)))) (q (q (q (w 0x38408686f10c3a 0x51c0a280e301b6 0x1c1c38a8acd0286 0xd0a566c55f0ab6) (w 0x84c5c64b958b7a 0x1ac403786e8971b 0x1ba25cbc2170426 0x16ec0c54b998972)) (q (w 0x9a403685e70dd2 0x38c06d86f10c3a 0x1340a18147028a 0x2b3437a8b970086) (w 0x10245c986fe8317 0x51c0a28269021a 0x2e5e205810c9727 0x1bc43818b930e0e))) (q (q (w 0x2940c580e301ca 0x96c04f861c8317 0x34430e4b93921a 0x12ca30ec09f01e6) (w 0x84c4be8b9b8cc6 0x5240a282850dd2 0xe8443f461d8c3a 0x187415686f4973b)) (q (w 0x25fc11c80491726 0x143411c870b0282 0x12ba30ec61d0dea 0xcac25a497f862a) (w 0x21645c9c149028a 0x187407186ca973f 0x275620489d48c3b 0x28b60a181451459))))))) (q (q (q (q (q (q (w 0x217230ec61d0e21 0x1be43588ba1842a 0x2e8e38581410aba 0x2a7a5d2c0590209) (w 0x21725d3c7110ab2 0x21ac37a4ba98426 0x19b42f58989055e 0x51c0a285591726)) (q (w 0x18743788ba70e06 0x2eae283825c974f 0x1c425d3cba70e21 0x1c425d3cba70816) (w 0xcac1364bad8ab2 0x1bfc17d83b70582 0x142c28f8703080a 0x51c0a282af0a32))) (q (q (w 0x1c445d6861d0de2 0x147c41f870284db 0x1bc413686f51316 0x9b63888bad0c3a) (w 0x17c0c788970b69 0x2eb60a18147028a 0x2e9c365861d0de2 0x9b6388826d1732)) (q (w 0x13dc27d8b5f0819 0x12e40b185190a3e 0x2d7e13680fb07ce 0x142c5ccc4b90a31) (w 0xfb25afcb5f0e06 0x19a45c948cf919e 0xcac461863f174f 0x147c20486ff08c6)))) (q (q (q (w 0x1b2c54f87030972 0x9b6136870716be 0x21aa5afcba70bcd 0xbea5d3c147028a) (w 0xb045d386f5055e 0x18743788b5f15fa 0x17c5cd8a2096bf 0x51454f86cb1443)) (q (w 0x1c0c13686e90292 0x1ba2136c71116be 0x156c3884b5f9752 0x179c33484b29737) (w 0x5240a3814510d6 0x18743788b9b0dea 0x2e3437a426d84da 0x2e360a381450ab6))) (q (q (w 0x138a4f9c9f30965 0x220c2a948939126 0x148c43582c91737 0x18743788147028a) (w 0x138a5d7c26d0e2a 0x12e428e4bb18742 0x2ed628584031767 0x1ba25dbc3730645)) (q (w 0x5240a284b91442 0x276405288de9443 0x1ba40b182ad161e 0x1bfc2138a21175a) (w 0x1bc420183fb0d96 0x148c5d786f50c3a 0x1b2a46fc26d0e2a 0x237c28e8a2101ca))))) (q (q (q (q (w 0x266c38348df8a16 0x237e5d786f511be 0x147c20288f50dfd 0x1ac2510c55f028a) (w 0x19b42df8ba1130a 0x50425c86e91726 0x1c0c510855f0e16 0x2e9c378414191be)) (q (w 0x1ac60a086f50c3a 0x148c385c2c90aa5 0x1bd435885eb0d5a 0x1c5430e86f10282) (w 0xedc2f6414184da 0x16d230ec149028e 0x118c2a846b1973e 0x5141344a218a46))) (q (q (w 0x5142594ba1828e 0x1a9c3338bad8292 0x1c0c0a087071442 0x506136871511be) (w 0x1c42136c4270fc9 0xa7c5bb41418282 0x15441d0887091bf 0x1074224870708c6)) (q (w 0x2a1c2404baf87be 0x2ee429b8ae49773 0x101438383a108c6 0x93c12580a5175e) (w 0x17b41da884b0286 0x51c0a481410dda 0x50459486ec975f 0x1bfc5d787109653)))) (q (q (q (w 0x2ca64258b28975f 0x2eba5ddc5bb1459 0x19945c94baf8a46 0x18725d7cbaf177b) (w 0x18765de8baf0a46 0x147a5d7c4b9164d 0x2e3c3744bbd8816 0xe7e212839e977f)) (q (w 0x2e8c1f584630e0d 0x19b433585bf1166 0x12e4374832b1726 0x1c441db861d0e2a) (w 0x2e8e388850d0a32 0x22cc57e854f1185 0x199433585eb0bda 0x51c1958b930cda))) (q (q (w 0x2e8c37883b70292 0x179c2dd8ba88293 0x153e0a486f5174e 0x1ba425c883f0a3d) (w 0x52437a87110a9e 0x17b62868b988a9f 0x1bd42a786f1177e 0x1b2a0a4c7110292)) (q (w 0x51c49e824f0316 0x153e0a086ed0286 0x175241fc40d1361 0x118c1db854f157e) (w 0x1c440a485590e0e 0x2e820a4c61d0e2a 0x29412985d50f9a 0x15241ef86f1050e)))))) (q (q (q (q (q (w 0x2df427a84f90a1a 0x50c2ac8405088e 0x52437f81410dda 0x23425d0c61d0e2a) (w 0x143437884630656 0x50437681450a32 0x156c468cba10e0e 0x19525d1c61d0e2a)) (q (w 0x118c1d08487173e 0x1c1c5d186f5026e 0x205c2f14b9f9742 0x50c0a3814510d6) (w 0x1bc20a2c1410dda 0x1b2c0c5814516d6 0x52437f88d1173e 0x51625c8ba30dea))) (q (q (w 0x84c42e88170b6d 0x1bd40c581450dd2 0x51c2048abd0a36 0x1bfc0a086ed0286) (w 0x143430e87150292 0x1ba43588a2c8293 0x5260a486cb028a 0x16fc57e8b2d10b9)) (q (w 0x1bd45c9866d0bd6 0x5143748b8d171e 0x187438a81490de2 0x5261c5849a828b) (w 0x1c420c5c23f1391 0x24f43764145828a 0x2e54516461d8282 0x112438383a100be)))) (q (q (q (w 0x2941f083df062a 0x51438183fb0782 0x1bb40a18147049e 0x21645d641418282) (w 0x5045dd85da8287 0x5144a687028283 0x5060a086e90972 0x1c0c1fd83c1108d)) (q (w 0x51e0a086cb028a 0x2ca42db84b916bd 0x2b320a3c1470e2a 0x51c37a8a9f0192) (w 0x50436581450e06 0x142c0a086cb12ba 0x15c20a0c1450e06 0x50c2ea4147884e))) (q (q (w 0x5042a786fe8287 0x187437f454f8286 0x1c0a0a0c1430282 0x1b2c2a78145153e) (w 0x1b408641418282 0x51622b85448287 0x1c422a7c0370645 0x2d8c36b41418282)) (q (w 0xde61bc8b4c8c3b 0x2de2358cb370c39 0x33c35146cb897e 0x19c625f86708d47) (w 0x1fea36bc55d0df1 0x11a41c246e9841e 0xecc1a483b0870b 0xece11e8b6c8763))))) (q (q (q (q (w 0xe12376c4631565 0xad43fb4385872e 0x107c21283468de3 0x1be602f88868deb) (w 0x63237fc0f70e8d 0x2bd43dd41ef83de 0x1c1e4cc83ce8e07 0x1c460bb804f031d)) (q (w 0x153238ac17504d1 0x24d408047f786e6 0x205e02f87fb8656 0x217619583bf07dd) (w 0x1eea443c40f0929 0x6723ebc0ff0fae 0x9ec13248d18972 0x23f4259493584f2))) (q (q (w 0x12c249ec1e911fb 0xf40bf4a2d8656 0x2bf619583ee959b 0x202421588e5079d) (w 0x7140ad4b298fa6 0x2d362d5815a966f 0x197a55dc0cb1575 0x5a5afc0e101b6)) (q (w 0x1b14008800d002a 0x5260a484948d8b 0x138a5b1c44f0a95 0xfe45b34b6b83ce) (w 0x138c0e4867096db 0x200c2a84b7989b6 0x2e36149853c9007 0xb241178a7f05cd)))) (q (q (q (w 0x26464c8855694ff 0x2e3e29484670aa1 0x50423384691065 0x2e5611887c29727) (w 0x2e7e1d583a90019 0x26aa5d0c50307c5 0x50434349ab8282 0x1dce0a087728d0f)) (q (w 0x122b4c1410ad1 0x50438740058282 0x15d60a085748e1f 0x15ca2b7c1410add) (w 0x5042e445738282 0x172e0a085ca8b93 0x15e22e2c1410b89 0x5042c145798282))) (q (q (w 0x6b60a081ac8b07 0x20ca13ec14104f9 0x50452948338282 0xa6e0a0829a94a7) (w 0x2a52518c1411461 0x5045bd4a958282 0x19fe0a0867e96f7 0x26c20a0c1411701)) (q (w 0xff43cc4b818972 0x102436e4ba38dca 0x1b6a5d1cba307f6 0x191a5d3c7870806) (w 0x15cc2e44ba98b86 0x2eee19784b4975b 0xd1a5d3cba3174d 0x15cc2d841418282))))))))) (q (q (q (q (q (q (q (q (w 0x16cc0bf4bbf82b2 0x11a42ab417f8b8a 0x2f0e1ff8aa69783 0x2a024c8c3a11321) (w 0x197a5e2c45d083e 0x1e7c00a800d0022 0x2f262ba8346978f 0x2f2e1ca83270679)) (q (w 0x9a45e6c4ef0965 0x2e6c4534bcf90b2 0x1fda5e8c17b059e 0x77c094437186e2) (w 0x191421741e183c2 0x845df442f8b1e 0x25b23fbc24b049a 0xc5c5e44bd38196))) (q (q (w 0xac01a810c97ab 0x16e43534bd78646 0x5d42a9818d17b3 0xc8c2564bdb8a46) (w 0x2f7e16c875497bb 0x2f8626284c90a8d 0xd3c253854f0951 0x278a2a7c4c7098a)) (q (w 0x100c3d349e38196 0x1c0e231870297c7 0x18f444f4be58a46 0x1e345e3832b08c6) (w 0xd3c3d384090816 0x1eac160835906aa 0x1e5c17982f117c2 0x2842fd463d97c6)))) (q (q (q (w 0x278c0638ac704b6 0x432050c2f10c7a 0x17840c8489f813e 0x1cac0ba88a70bc3) (w 0x666101804d0332 0x66444f80e10bf5 0x147c05087410582 0x17ea4f1c2f30f4e)) (q (w 0x1d525f1c0dd01ce 0xbcc3d389e3106e 0x6660cc886e93c7 0x1d540cc851f0f4d) (w 0xbcc16089e305b2 0x229a050c0a10e82 0xedc376419982ea 0x100c3c68bc70f2e))) (q (q (w 0xd541a784090816 0x2f9e16089e386b2 0x1f8a050c63d0141 0x1d0431ec5231736) (w 0x280c254875502c6 0xb0426384c50972 0xbcc1788be10f56 0x1f3413542f18f4e)) (q (w 0x2e6e0ba897d0b6a 0x153a5efcbdf0582 0x2f7c3954be9880a 0x80c0508b8505e2) (w 0x2861ac8355069e 0x402178c0f714a9 0x9d43aa4bdf8162 0x14225f5c16d02ea))))) (q (q (q (q (w 0x3341eb8be3048a 0x43444f8bd7019e 0x25f428a85110dc6 0x13425484ad0f4e) (w 0x13240c6819102a6 0x131c262834f037e 0x3345f141bf8e56 0x1454371810d17ae)) (q (w 0x1cac1a784bb00be 0x17c5c24245809a 0x914254803717c6 0x13141ac8355069e) (w 0x1cac0ba8755098e 0x4340198be2848b 0x12ec02f85150dc6 0x13412284a7095a))) (q (q (w 0x5d43aa84c7098a 0x118c17842458e56 0x1eac5e383a11326 0x80c25d855b0abe) (w 0xbc61ac8355069e 0x12a25f1c59f0201 0x9140c9815305e2 0x80c0df81750eaa)) (q (w 0x91639584c7098a 0x1e9c2af8bb1178d 0x80c12285bf0d06 0x9161ac8355069e) (w 0x2d82178c94d0a9d 0x2fb62858b310782 0x2f825f7c28705f5 0x264a5f8c7ab056a)))) (q (q (q (w 0x1dbc3cb84630742 0x2fbc29e4bf38406 0x109c5d886790fa6 0x2841018bf30f1a) (w 0x133c4194bef8a46 0x1e9c1228bee97e7 0x12dc331897c97df 0x16545ef87408cc7)) (q (w 0x198c5f589830472 0x102c3c68b8500be 0x1d54286851b132e 0x262c3cb832b1356) (w 0xd3c1018bef0f3e 0x1de425e835906aa 0x1e9c122872b0142 0x2fae2778a2c8143))) (q (q (w 0x28612280a117e1 0x9d2122c55b17c1 0x20ac1264adb95b6 0x91615a82449057) (w 0x1e5c5f7c32b0679 0x12e425382f1062a 0x19ec43d84c7098a 0x80c3d383a509c6)) (q (w 0xd641aa82270d8a 0x64a050c0a1069e 0x1640c8435990da 0x21b63d987aa8d8b) (w 0x98425680350645 0x2fd626384c5069e 0x15125fbc94704d1 0x24725fcc4c50992)))))) (q (q (q (q (q (w 0x22aa5fdc463026e 0x2db2455c4c7098a 0xf045814b6d8782 0xa444364bfd888e) (w 0x21b626284c9050e 0x28e28682390145 0x172a5ffcbe90f4d 0x18e2600c289051e)) (q (w 0x8e43a083f110da 0x2843b3820304ea 0x1f9c3e087ae8c73 0xb0417685fd0f92) (w 0x2fec3aa850d0c72 0x1b8c231832b026e 0x153c1fd84090f2e 0x1d9c1018bff0f3e))) (q (q (w 0x49231cc7a70142 0xb9a5ffc127005a 0x5ec5c94815902a 0x9ac46983ed0516) (w 0x17ac3e9887505ce 0x1a943538b290c0e 0x1eac4ff85230d5a 0xedc5fd879f0ab2)) (q (w 0x147c28e850b0f2e 0x1d9c1018779097a 0x2fe43d54bfb8142 0x1d044368a7e97f3) (w 0x2843b387550406 0xb245fd878d1156 0x18e43b389b10eaa 0x17ea436c0a10f4e)))) (q (q (q (w 0x384086889f0066 0x6d4115806f0342 0x21b437180a10376 0x217c17345fb8c72) (w 0xa4431cc5230592 0x21b6063825c90bf 0x227e11882330ee5 0x1e5a53fc42711c5)) (q (w 0x17ec11442f185e2 0x17ee0dd80a1036a 0x2fe25b0c04b16c1 0xbb25fcc41d084e) (w 0x16bc2e24bfb826e 0x301622785449807 0x8a250fca1f04c9 0x6ec0da87a70972))) (q (q (w 0x9622fdc5fb0142 0x17c0c94c0789f6 0x302e3b9818c9813 0x131c26281970329) (w 0x92417741958bf6 0x2840da8228832f 0x2b62050c1bb032a 0x65651086a710ea)) (q (w 0x142c3cb81b588c6 0x17ee5f881bb8a32 0x2b663cf8be90a3d 0x278c28f45fb8bf6) (w 0x22fc231879693c7 0x1464143841d0a16 0x13142648be10a8a 0xb244f186e3026e))))) (q (q (q (q (w 0x1eaa2fdc5fb0ece 0x6ee56c85fb0376 0x6ee0dd8a030ea9 0x118c2ad81950f55) (w 0xbc40dd855f0f3e 0x257427c8846832b 0x28b22fdc54f0812 0x195427388bf90b2)) (q (w 0x25761d084871006 0x1a3c2ab49e388c6 0x118c1648b0b0fbe 0x2fa609b89e295b3) (w 0x6543b385fb0dc6 0xbc40dd85590f3e 0x17ee2f587e285e3 0x15925f8c2c90c79))) (q (q (w 0xbc40ca81bb080a 0x1caa0ddc51d0a9e 0x2fc40ba87411156 0x154c35685eb04d6) (w 0x6ec28687550592 0x1eac0ca87670a46 0x54c129419585e2 0xbc605082fe8377)) (q (w 0x21ec5f388f10dc5 0xcac51086a705fe 0x146c25c872b0142 0x153e12287ab032a) (w 0x22ae05082ad0601 0x2c42b882870601 0x1e345fc88ab0e82 0x1e5c54f83fb0dc6)))) (q (q (q (w 0x9143d580a10a9e 0x5d447a454f8a36 0x1d5416c82f09157 0x262c3c687971156) (w 0x1cac2a7879f132e 0x27fa178c1950972 0x153e33486a91656 0x1e5c0ba832b096e)) (q (w 0xbc4286850b0eaa 0x1cac12287ab0142 0x1d52178c1950972 0x17ac38a898b81ee) (w 0x116c11685510d5a 0x13241e08bed0a12 0x12e439584c706aa 0x1e5c29185150a22))) (q (q (w 0xbc42af879f036a 0x28860ca82450f56 0x1e5a595c2151325 0x157c3cf81b501ca) (w 0x2f9e12287ab05e2 0xb040c78bd913fd 0xab45fa82f702a6 0x299c4424bf58142)) (q (w 0xa3417b85c90582 0x8bc5e88571050e 0x17c5fa87410162 0x12f40ba8be70dc6) (w 0x12e439580a10ef2 0x2a9426784cd0a46 0xe84510878d084e 0x1eac178855f0f3e))))))) (q (q (q (q (q (q (w 0x1e5c4c58195048a 0xbc42af879f036a 0x1202050c2450f56 0x2c43a5424588c6) (w 0x262e4178a2c85e3 0x1cae0ca84b90e55 0xc541a186151761 0x224c0c98153095a)) (q (w 0x84c26384c500be 0xe8405087670e56 0x47e08f80969443 0x2f9e51080e50dc5) (w 0x2cf45fac0e30ea9 0x2884371872b0656 0x2f9c3cb80a10ece 0x296e52d82ee9443))) (q (q (w 0x1a3e3ed87df0d1d 0x30123efc2c9103a 0x1e5a264c4c50992 0xcfc1958be781ee) (w 0x54c3aa84ad062a 0x21ec4be819302ea 0x131435686a70b7e 0x2e4a5fcc05f098e)) (q (w 0x1a4c30888d316fe 0x1de425e832b1306 0x2f9c05087670a46 0xb2416282cb0eaa) (w 0x148c5fc85530aa2 0x1cac1098aa70f56 0x28843cf80a10ece 0x1eac19589aa96ff)))) (q (q (q (w 0x142c26487550f2e 0x1de425e85110a1a 0x1cac05087670426 0x2f9e0ca8a210f3e) (w 0x28e243cc8790aa1 0xe4c2718bf98c2a 0x107443c845b092e 0x1d54051874111c6)) (q (w 0x22ac1db832b0a46 0x13243c687970f56 0x2dfc28a840507fe 0x1cac109819517ce) (w 0x28843cf80a10ece 0x132614382e68147 0x1a9c27686671459 0x1d06195855110f2))) (q (q (w 0x12f419589ab17e9 0x5d40df478d8ef2 0x3ac3aa41bf8312 0x1ab42df81bf16ff) (w 0x2843b382130aa2 0x1eac291851b0e56 0x28c371840b154e 0x12b20dfca210f3e)) (q (w 0xb245ed815317ae 0x84c26384c5069e 0x6fc22d8bed16fe 0x1cac050876706aa) (w 0x1b8c2058aa70f56 0x6fe510879f0146 0x1eac0df878d0f2d 0x2843b38213154e))))) (q (q (q (q (w 0x28c371840b0e56 0x2f82051ca210f3e 0x19b43d586070992 0x5d419584b71356) (w 0x142c3aa87970592 0x12f405185110a1a 0x1d9c10981950ef2 0x12da050c72b0142)) (q (w 0x2f644be40a394c6 0x84c164817513fe 0x27fc42882e6832b 0x11e0238334837f) (w 0x2f221a7c46307e1 0x8c41254355814e 0x11cc1fc8492897b 0x131e3b984b4898b))) (q (q (w 0x1222264c0a90201 0xe6e1cd834306ca 0x4fa371c2c51499 0x17c1a1472b8b4e) (w 0x17140b9856e8eab 0x121c210877c8ecf 0x5d413544838906 0x149c146853a8ef3)) (q (w 0x133c5bd45279066 0x1e5e10782e68f1b 0x1df4243479f8526 0x138c0e484da8f57) (w 0x288609b8b7090a3 0x170e2e186470865 0xb6417f464786ca 0xfc01e8bf696e3)))) (q (q (q (w 0x2f5e052828496ff 0x136a5ecc36109c9 0xcf25edc53906c2 0x17225f0c3810706) (w 0x154a5f3c2cb058a 0xedc5944bf5936a 0x301601583e497ef 0x30362ae844f1629)) (q (w 0x12ca607c0d312a9 0x304e2a88c1189ce 0x17be2bc85ef0531 0xf5260ac1eb0965) (w 0x2cc2b74c178636 0x28605087a69833 0xfba3d3c38109c5 0x2f9c5e04c1b8666))) (q (q (w 0x152c29085509783 0x307e1098190983b 0x2cde0c78b370321 0xf4c1f783390201) (w 0x2a6c3b24339876e 0x17c2610c4bf0986 0xf2c44345f1835a 0x148c5fb83469847)) (q (w 0x221a612c46708d2 0x31c4274887889e 0x30a61938bc8984f 0x15741804c2b8636) (w 0x5c44194c2d855e 0x6c0108192985f 0x55414782529863 0x30d60e481929867)))))) (q (q (q (q (q (w 0x28d261bc2d905f5 0x9e42aa4a35859a 0xc9c2c74c398a56 0x163e1b284330c8a) (w 0x1712322c2b50e8d 0x134261dc20d040e 0x108c3104c3d86d2 0xa246054c3f8856)) (q (w 0x113c3b14c0b851e 0x12f614684bc9883 0x14e2621c2b505f5 0x113c3ce4c4589d6) (w 0xc5c1968c2a988f 0x170c1b48bd89857 0x9d25ecc7a7082a 0x12da624c14f029a))) (q (q (w 0x10542194c4b82ea 0xcb4029833e989b 0x313e10984e4865b 0x1fd20e0c0a10381) (w 0x28446c47f58142 0x15de050857691b3 0xa92154c0a10551 0x28444642a58142)) (q (w 0x24060508900911b 0x26ca4d2c0a11349 0x28442449b38142 0x27be05089ee9093) (w 0xa9a4fbc0a113ed 0x28400642a78142 0x1af605086bc801b 0x1d72378c0a10de1)))) (q (q (q (w 0x2843bb475d8142 0x4605080108eef 0x261200ac0a10029 0x28457349858142) (w 0x270605089c095cf 0x248236bc0a10dad 0x28441349218142 0x2e7e0508b9e904f)) (q (w 0x56a050c0a1168d 0x3433a4b47839a 0x314e16385c898a3 0x193a508c5791421) (w 0x446284c55835a 0x209c17b4c51802a 0x19f426e4c578fea 0x3400a862298b3))) (q (q (w 0xbec169882698b7 0x209c36c4c5d8602 0x1b6662e82a313ee 0x2944fbc2bb161d) (w 0x5b40b281a098bf 0x318e05886d298c3 0x1dc01c4c658e62 0x31a6148853e98cf)) (q (w 0x1722635c4eb0495 0x1cf2636c289051e 0x14f2637c6df0162 0x58c4734c6b98d6) (w 0x24a639c2bb18e3 0x4a409582a9043a 0x24a63ac0770246 0x31432f4c778112))))) (q (q (q (q (w 0x4540e040b98172 0x4a4092807b18f3 0x16ac0ac4c7b8552 0xb7c16e81c098fb) (w 0x170c1b283d285bb 0x32060ae88e698ff 0x2efa62dc01118b5 0x7025dfc023051e)) (q (w 0x27340e042d385a6 0xc6c19f49cd8552 0x1d1c427876a9907 0x315e08a8c56990b) (w 0xbdc1108c87824a 0xddc11380829913 0x1fd4643812105ee 0x270c41c437798ae))) (q (q (w 0x157436c4839855e 0xc0411087f498af 0x209c4f74c8785f6 0x321c159c2b30546) (w 0xb4a646c55d1917 0xc6c5ea42d385ae 0x3b4079865e97ab 0x15d2648c691191f)) (q (w 0x154a649c0a9015e 0x92a64aca2d09ce 0x2f9c2a94c97839a 0x326e29189671933) (w 0x5622fbc5830bed 0xd8419e4c9d8396 0x26cc10d89a4993f 0x22743774c5d98ba)))) (q (q (q (w 0xb7454c4ca18296 0x143412d8911054a 0x3b43c04a998472 0x1a4454c8ca381e6) (w 0x4840e988d08d23 0xb7409687bd00fe 0x3b433a850d04ea 0x5b44f4407f81e6)) (q (w 0x32841db807f0f7b 0x5b447a4a998e86 0x32843488a98994b 0x22e419f4ca7814a) (w 0x15d402884b902ca 0x18ec31f8c250c2e 0x1d0c1db832b15fa 0x22e607986750e6a))) (q (q (w 0x2bf445986ab0aa5 0x2bc05488b89953 0x1b4465385050482 0x2940718ca10d22) (w 0x1d142ac85ec9173 0x32843488743194f 0x1a44648873c8d23 0x1a4605284631172)) (q (w 0xe625783790071 0x2a2a45cc90709c5 0x1a443dd88b30d56 0x32465eb8743194e) (w 0x38c36881371179 0x329e3dd87c90caa 0x1cf2655c8b30f75 0x2f5c3488c91194e)))))))) (q (q (q (q (q (q (q (w 0x32462af8c5c8d23 0x2af2653c4630e7a 0x2a2c3a28cad881a 0x38c6488cab0d56) (w 0x1ccc1f383cb194e 0x32845eb87430a1a 0x3202348c691014a 0x2f5e16f82dd054a)) (q (w 0x320614280d11945 0xa940c08bd704e9 0x14ea0c0c50d0472 0x20243e983d31582) (w 0x148c1db8afd0c76 0x95c0c0871702a2 0xa1463882870576 0x12da0c0cc810d22))) (q (q (w 0x1bda12bc9ff132a 0x1bbc03f428594fa 0x6043a1826f04e6 0x12e40b2892a80ff) (w 0xedc19589830c5a 0x3cc33a826f8e86 0x90428281810d22 0x6043a1850d04ea)) (q (w 0x1594501407f80fe 0x1fc1388a988483 0x2ba435b407f8302 0x3645c482030446) (w 0xf2c07182dd0da2 0x9c60c0809f0dde 0x1414071826f01b1 0x27c286827104ea)))) (q (q (q (w 0x1d0c348807f0796 0x1564206407f8302 0x1fe652807e8303 0xedc137c5231951) (w 0xf4c60d8c9284e3 0x17a44048c251166 0x1e02139c3b70bc6 0xdda348c0db01c2)) (q (w 0xdde15687b71036 0x206e1d483ab0d11 0x24ae1db893907a5 0xfba49cc2270d8d) (w 0x11d43444807900e 0x118c58587ba9533 0x268405283769617 0xb2413743778e26))) (q (q (w 0xce25ebc3b704df 0x20242ce8c1b9166 0x1d5a638c5e30bd2 0x2bba640c07f17ae) (w 0x9c2648c385064e 0x209c15682f70582 0x32043b4871311be 0xb24638826684e3)) (q (w 0x14043728b4f0ed2 0x96405280c7045a 0x1d5c22782bb04c2 0x26f25a7c7ad02c6) (w 0x13540e049bd8576 0x32960b189bc9903 0x2a8c0cd80650d8d 0x1edc0e087810306))))) (q (q (q (q (w 0x107432a854b09aa 0x1b943dd83770f92 0x140446f8713104e 0x58c1578259047a) (w 0x3294585876908c6 0x1eb43ab8b4f0f42 0x1ede49481c086ef 0x9c603f827106ed)) (q (w 0xa9c5bb89d90f6d 0xa9e0d081a503e6 0xdde07080db0c91 0x18a23dbc40b160a) (w 0x25d246fc06d00ce 0x12a421383150996 0x277414387510956 0x12e40b18b0f0f6e))) (q (q (w 0x189a3dbc0c7076e 0x974156823d17ae 0x2c14063816304c2 0x24a6063840b158e) (w 0x277432f806d0aed 0x31c0b183b301c2 0x1fc3db892917ca 0xa94130457784e2)) (q (w 0x6940d081f3018e 0x12e40b183b311be 0x15de13885770e2e 0x1a0a3dbc40b154d) (w 0x150c25448df8c0e 0xa9a2a1c26113ba 0x2cd2153c16310ae 0xa9c03680670626)))) (q (q (q (w 0xf2c25c81630766 0x1d421d9c57704e2 0x190a2bbc759036a 0xdcc26b485797c6) (w 0x98425584a903be 0x77e0b184b913ba 0x12ac2548035176d 0x19a435489fe9253)) (q (w 0x1b9c36a8a2d0592 0x13408049758da6 0x12d40b68aa78342 0x190c31f859f0cd2) (w 0xedc4ba832b07de 0x14642af80a502c6 0x77c49484f7093a 0x77e1e581630972))) (q (q (w 0x13dc27d892904b9 0x10342ac81de92eb 0x58c4ba851d0a32 0x1fc1f383cb0972) (w 0x19020efc3b304e2 0x2e4a138c33302fa 0x2dfc08143b3841e 0x2d3e0bd84b2966b)) (q (w 0x19d25bbc4cd17e5 0x1f2c57e4b7f81b6 0x113400a47cb8656 0x9bc3994bb7887a) (w 0x9be25c83b7164e 0x9bc5ebcbe50e79 0x1d1403f87310da2 0x3092137c1df0e86)))))) (q (q (q (q (q (w 0x9c402b863b0aea 0x8dc1db87cb15fa 0x1d2416487df04e6 0x9ce0ef807f0e62) (w 0x190c5ea85eb046d 0x9cc1db8afd04e2 0xb243ef846908ce 0x1cc413787450e92)) (q (w 0x2ba2138c1df00fe 0x236435b82738406 0x9c4399855f1382 0x77c13787430dde) (w 0x9be0ef874517ae 0x2c72138c8df05d9 0x2f5e2ac87cb8816 0x151426987dd092d))) (q (q (w 0xf3c19e841d0726 0x18ec40487430ab2 0xcac1f7863f0c2e 0x13245ea4be3876e) (w 0x136c5c7833b072e 0x129c26588f502fa 0x13d427b8be3062a 0x19f435584b90a32)) (q (w 0x190c31f88b30b3e 0xcac5eb86d107de 0x1cc43a483b70ab2 0x77c3a1826f00fe) (w 0x15442738a2c80ff 0x18fc45986690d56 0x1cf4137c4631722 0x1ada03fc1df00fe)))) (q (q (q (w 0x7449741df9382 0x8241764b9187a6 0x2fce191888c97c7 0xd02612c3170b85) (w 0x113c24a4ca58c2e 0x1462655c559194f 0x32be25c816312ea 0x17ac3348beb04cd)) (q (w 0x32c657e86430c7e 0x151c17d84d50fe9 0x230a159c2b31967 0x11a4193881d10ee) (w 0x21de0288100903b 0x11a43e98b771535 0x1d0431d82cb058a 0x230e2918afd1952))) (q (q (w 0x2ae2654cc710fc5 0x1f4c1788a9b062a 0x18ec2ef81bb0522 0x6ee05882910c86) (w 0x2bf255cc2e10ac5 0xedc13385e91166 0x19ea65ac2c9045e 0x214c19c4cb7900a)) (q (w 0x17542ee87c90b3a 0x32e605887c50673 0x18743a084671185 0x6ec57e4cbb8a46) (w 0x1fc25c83b70a46 0x6ee03f83b71976 0x12a41b981e109ad 0x230a65dc9290956))))) (q (q (q (q (w 0x238c2118749076e 0x230e03f8cb50da6 0x2a9a0ddc1bb1571 0x23d44c1816d0b2a) (w 0x3cc31481650656 0x102c37380b101da 0x18a2553c4b91362 0x102c07080db160a)) (q (w 0x1b9c0588c70997b 0x8bc1648267197a 0x6ec03f8aa70eb2 0x22c43dd41bb9572) (w 0xa4421384631176 0x6ec17085649163 0x7ce0f981868377 0x18a2553c1a50342))) (q (q (w 0x154a55cc0ed01e6 0x2fdc355896716f6 0x22cc23484670d26 0x1d0419589830c76) (w 0x32f629183b715fa 0x3226644812d0249 0x3ec30e8cbd00fd 0x189a65fc0e30eae)) (q (w 0x102c07080db160a 0x187465e4b058abe 0x32fc582875101f6 0x2c1603f81bb01c6) (w 0x5b464482f50335 0xedc3fc89e9083a 0x3226651871302ca 0x2e241c9820309c5)))) (q (q (q (w 0x10740b686770926 0x1fe44f4898308b6 0x2e261db87410656 0x2bbe195898315dd) (w 0x1ac3638cbf874a 0x328c5c48c89009a 0x32f43ab4b898a46 0x1b94058877f1712)) (q (w 0x1fc1e583e7081e 0x2e2658281bb0ed2 0x27a61db8c6113d1 0x1345148cbf0d75) (w 0x3cc076862713d2 0x32f43a3480d901a 0x6ec03f875b101a 0x108c419480d8abe))) (q (q (w 0x20345c449e98856 0x28a65c087a0901b 0x10345148cbd0ea1 0x1fc3ba83e70796) (w 0x2e42406cb05101a 0x15e42d581590046 0xce43f18829059e 0x32e4146829518e2)) (q (w 0x1fcc3d64a298e8e 0x1eba0ddc1bb101a 0x1732406c3a112d2 0x1d0419587af09ce) (w 0x6ea3d7c4630b9b 0x12e441f41bb84de 0x25a610b8ab6907f 0x1fc0718cb50ead))))))) (q (q (q (q (q (q (w 0x2cfa582c7690dca 0x296a59fc8bb0fd2 0x296e099805b042e 0x11bc34483ab0d8e) (w 0x103c24d84950292 0x238c20e8b8981f6 0x2c414883e70796 0x1eb40dd87a100fe)) (q (w 0x2c1453f8769160a 0x2c163d6807f0ed2 0x321a5c8c71311b1 0x2e44150c8270542) (w 0x2c160dd8b050e26 0x202e1e8880b0901 0x17b25c8c0e30ead 0x1f2a630cb050376))) (q (q (w 0x1b4a644cb050376 0x322603f8c89196a 0x318464487cb0da9 0x230a644cb050376) (w 0xedc6308a2901f6 0x1fc64480b10312 0x192c1b28c4c9187 0x172c49d892b0fae)) (q (w 0x31c43f182c705c6 0x1d6465c828f0512 0x2c4461876b0bda 0x1fc1db847b1912) (w 0x1d42461cb050376 0x230c03f88b1196a 0x2f943b148b198c2 0x1d62458c8c31162)))) (q (q (q (w 0x230c3d18c6115b2 0xc02458c8b10ed6 0x32f42bb48c3934a 0x32f43694577964e) (w 0x17b430e84b90aee 0x1fc0dd8b051162 0xa1c16082fa8aef 0x8bc6388cb904ce)) (q (w 0x9ce13986b89257 0x24ac37989c111b2 0x2c1445881bb0bda 0x1fc2bb81bb8162) (w 0x2ebc13787a28aef 0x15dc58288b10dce 0x30a20ddc07f0376 0x38c37245778666))) (q (q (w 0x24ae29487409163 0xedc658493b88ce 0x1da2582c2c91453 0x1fc0dd855d196a) (w 0x31363d787a09853 0x22c43ab83b71852 0x4e410b82ec9163 0x16162c282e69853)) (q (w 0xcf430ac61509b5 0xf4c61283d098c3 0xedc1648ab2984b 0xf442c783ee9567) (w 0x17a440488b307a6 0x8bc1db82670bc6 0x88c10e81c08b1f 0x1a2e34587ba9913))))) (q (q (q (q (w 0xb8c2e58bc50f55 0x30923d5c3b7051e 0xedc57e863b1012 0x22c4058877f0a66) (w 0x6ec233846900fe 0x9345df8912996b 0x118c65a4bbf8162 0x10cc3068bc0996b)) (q (w 0xa3c41544338c8e 0x1aac1e983650866 0xce431d88b31012 0x2c41db87bb1342) (w 0x1da403f85330867 0x32d40dd87a10aba 0x32d4495877f1162 0x2c409b87d69057))) (q (q (w 0x1b1c113856a9257 0xb3c2f849a1826a 0x20a461c81cb0532 0x26843ab8cb90fb6) (w 0x177c32a86ab117a 0x1eec32187c91166 0x14cc4958769056a 0x1fc4588cb51056)) (q (w 0xccc49b45f18376 0xb0c62947db82fa 0x38c58287569057 0xb242c748b18dca) (w 0x2e44372458f88ce 0x22c464587689343 0x22c62f887130376 0x2e22443c0fb110d)))) (q (q (q (w 0x1a24269854d050e 0xf2c443847508de 0x22c405885f107ce 0x1e840dd844f00fe) (w 0x221c231892a910f 0x1f12443c07f1162 0x1a2c17186430bbe 0x8bc05887d70f76)) (q (w 0x1da43898c569257 0x308a5c4c1bb110e 0x1e8422d80fb07ce 0x17ba5c8c7a1089e) (w 0x30e613c8bc18396 0x9a43e2882903d6 0x1a2c32185eb0bbe 0x1d5c1178b910f76))) (q (q (w 0x6ec29987a11712 0x221c03f88b10be2 0x1b6638986d89713 0x4d4160893905f9) (w 0xad423187d70d16 0x2e2436c8757045e 0x22c405888870ed2 0x17c60dd807f0be2)) (q (w 0xd841b48ab10c65 0xedc32385c307a6 0x31bc23384690eea 0x17c42ac80e3048e) (w 0x191e03f81bb0a66 0x91c0718c6f0ff1 0x17c40dd855900fe 0x2c143a846478c8e)))))) (q (q (q (q (q (w 0x156429987f30c8e 0x2bd2323c5f10376 0x1dd421987bb0a52 0x1fcc03f80e30dbe) (w 0x17c40dd85590a66 0x2acc3f944338c8e 0x191c21987510a66 0x1ebc0dd85f10ab2)) (q (w 0x3843134433876e 0xf2c41f464781b6 0x170e1ce85c28d17 0x18b4308833d079e) (w 0x1f5e20584988db3 0x1f5c41fc0e30ea1 0x1b6418b8b790726 0x14cc1db89830cee))) (q (q (w 0x11a422d80b10c3a 0x10cc195807f08ce 0x22c60dd85f108c6 0x91c45885ed18c9) (w 0x2c1403f84330be2 0x24e61db85cc9163 0x1ac463f48b19162 0x2bf43fc863b1012)) (q (w 0x2ac62348467076e 0x22c40dd853300fe 0xedc3d783b70b9a 0x20ee41d824c8377) (w 0x22c626d8907090d 0xaca483c7f505f5 0x10cc3668b9909ea 0x1c2464542b38daa)))) (q (q (q (w 0x2ace21984b9164e 0x1d8c205880f0a3d 0x9bc15981891566 0x21845cc42b38866) (w 0x1fe465c841d050e 0x1fc21982b30162 0x322c2f686f28567 0x280a379c4330566)) (q (w 0x6243798747101e 0x32ca159c4330566 0x1edc27a86eb056a 0x20ec3fc46f38e4e) (w 0x1bce37986ce9077 0x1d72430c8591895 0x2364559c2fb03ea 0x1bcc0ba893695eb))) (q (q (w 0xacc1db832b04de 0xad44e246f3845e 0x5d423188ce960b 0x2e261db822f0e3a) (w 0x102c24a845b119d 0x8bc5c487631882 0x1c7436a8175076e 0x18d2379c2b30de6)) (q (w 0x2acc4d94b8987ce 0xad45c48c6f089e 0x143455e86cd048e 0x18d455e4ab38da6) (w 0x19c231ac3e70a1a 0x55418b846908ce 0x64c1e983eb09be 0x16fc40487c90d02))))) (q (q (q (q (w 0x186c309861111aa 0x1be4418868d0682 0x18d436f86d70656 0x1b3436786d31566) (w 0xfae30e8533076e 0x14343a886451389 0xad461b44df89ea 0x137c3db87510c6b)) (q (w 0xacc37983eb04de 0x137e137876287d7 0xfac36a8747155a 0xae43fa43eb8de6) (w 0x1bce3d7873c8c8b 0x191417d4ab3855e 0xabc3668645985a 0x1b441578989081a))) (q (q (w 0x8ec4c3498987ce 0x29c415c81c10a5e 0xc040fa86f3130f 0x2acc28c83b705f6) (w 0x32ca0fac3b70f6e 0x29c465946f38dde 0x7d427a86f31567 0xfac1e58989056a)) (q (w 0xfae3db84de83eb 0x1d1c1958175134d 0x1b5438e83eb0a1a 0x7d615983b703ea) (w 0x1fc21f5c67d1761 0x18c20fac1f504de 0x1ddc17e44df826a 0x1bce09a8ba48c63)))) (q (q (q (w 0x236e09a88db0f6a 0xf9c1e5840d0a35 0x11ec2ad81f501f6 0x269e0588ca89313) (w 0x205a42bc8570f75 0x2e460588b89876e 0x1ad429782c10c61 0x31c402d85490fc6)) (q (w 0x32e43fd841d050e 0x2e44375871b0ff2 0x18c6058855b076e 0x165c40486b11849) (w 0x17c29983b70202 0x30de23384690162 0x215a620c30517a9 0x30de058805f186e))) (q (q (w 0x1b5c35a805b0ff5 0x18c461b86eb0e4e 0x1cc2318c3b70162 0x29c44e946d79156) (w 0x1fee05286d7055e 0x30b417d82db130d 0x205a4c3c519055e 0x1fee31883b70ff6)) (q (w 0x1fec38c89870e4d 0x1d723fdc6310ab6 0x113c4d985011346 0x29465082b5138a) (w 0xb4a4c3cb890ab6 0x28bc4868adf02ce 0x1bac15782391456 0x1fec65689870e32)))))))))) (q (q (q (q (q (w 0xf9c1e589890c62 0x18c60fa80fb0566 0x1c6437582af1965 0x261e5c881f48ff7) (w 0x1c6c11783391075 0x7d415980b1130e 0x18c428684f50ab6 0x1b5c1578ab28673)) (q (w 0x18c428684f50ab6 0x13d419c87fb0672 0xce62ad82b30c62 0x1c72318c05f10ad) (w 0xce415981f51722 0x18c6318871c8daf 0x2943b189c31059 0xce436b87330576))) (q (q (w 0x1c740fa8b8904de 0x28c23fdc3390566 0xe7c4e3804f0732 0xedc08187ff090e) (w 0x1954321859f015e 0x13e23187bb0f92 0x1c0c2758175119d 0x2946428463076e)) (q (w 0x18c43f885330e3a 0x1fc40fa84630566 0xce436b87330ff6 0xace2058abc83eb) (w 0x2e6419cc8170e51 0x1b84058855b076e 0x311c41c46318566 0x32bc19c46d7814a)))) (q (q (q (w 0x156c1db83cb0dae 0xace3ce82b30dc2 0x1e7415986310e7d 0xace0fa876504de) (w 0x241a19cc63b07d9 0x151c60381dd0e1a 0xce4597873f055e 0x130426183b708c6)) (q (w 0x14343a984f50ab6 0x774582879c83bb 0x7d43b282b309ea 0x7d6296854883bb) (w 0x304a159c7130fe9 0x1f9c60943398d5a 0x25fc383463190b2 0x153402e83a5083a))) (q (q (w 0x6cc0e881d71146 0xbec18084bb0566 0x1cb20ebc189076e 0x7743d281d70be2) (w 0x157462641d7856a 0x75e0ee83b703ae 0x1f12159c2d50f09 0x1cfa36bc829193a)) (q (w 0xb646244703965e 0x1fee16982fa8f0b 0x75e0ee81d70ed1 0x7020eec4430a91) (w 0x8c426347ff8316 0x2cf2263c4ef0466 0x14bc64048178656 0x135416e87fe905b))))) (q (q (q (w 0x134c0a247ff8a96 0x20e62e38be6828b 0xedc183857d0d61 0x196c61e84e08afb) (w 0x2f14540866f0efa 0xb8c2bc85cb0f56 0x118c29983b70596 0x75c144828f0afa)) (q (w 0x19be1b186708afb 0x13a358cb0d09ba 0x13e0eb8533026e 0x17c0828abf0b29) (w 0x20ee2ef8c328f57 0x126a42bc1371249 0x20b42a648cf8816 0x131a416c2a90a92))) (q (q (w 0x2f5436c44c78636 0x19f461986b08db3 0x84c31b86330bbe 0x11a42338c250d63) (w 0x1e74492c5cd120f 0x14cc4bfc26f0eea 0x216a4c3c3b703ae 0x30924c4c4c11316)) (q (w 0x246a497c3b7125e 0x119c4978307060a 0xedc02f893908d2 0x84c4c4847b0a66) (w 0x91b83ae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(18,130868728892618215167950853),(23,990895283188695173),(28,76170886807767536089759877),(35,13826056335),(37,9076798002144061571207),(39,5131712102331862359842771100180501),(63,761166616981053492),(78,15237379927543069704211),(80,869298093988085922),(81,20871430182),(92,1008890439170834528),(140,9224227824150620029075),(141,8154397726069541183630),(143,8154397733217776050318),(160,2150158272886700134584118252052486),(161,972870438513442949),(162,140754468946125),(163,4612122914324513988628),(164,1153045214430691535),(172,1315075283132653572),(173,1315079681447600132),(181,810742502202318980),(191,262460819745340580137078677510),(192,77682819084256840097890456),(194,95668787273862),(195,100067236438150),(197,1126004373065261239),(202,562985691240538137),(203,96716463884617087231197205),(204,1396149973036736553),(214,1806001728584532012),(218,8389402711),(221,761166616981053505),(223,562985691710455856),(224,102266259734690),(235,139094060081216),(237,990895283725705364),(238,1153060609606770876),(239,9445602259434291494928),(240,130306893258900),(246,1396146124410445839),(247,18740379571081232657989668),(248,15680011712221449338894),(249,100067437764742),(250,1153060607593504956),(254,1108016912255041711),(255,100616589312040),(256,8781474434586324025489),(283,170428463505427),(288,9298280537015212048567),(290,1585320401323090000),(299,68724174864422),(310,12544348973408069525524),(311,6510272597),(312,1661864000788758560),(313,6715412059134997479449),(318,940872212773663052359887339564),(319,126035017979635242799349786),(320,9298023808193998979227),(322,12148039744),(333,37480611392548597437677612),(336,1153027619358580898),(338,103915996954786),(339,1139538261221646472),(340,139100905914530),(345,1126006022332702901),(347,12282405037),(348,1153060604975915181),(361,869299743725289634),(366,105015642783906),(376,15384967400829514850329),(380,1153027620096827559),(385,80273342496835),(390,887298196832829572),(391,896305396087570564),(392,950348591616016516),(393,124804368744580),(398,1459212463857246212),(401,116561924366468),(406,1477228511097069575),(410,13826056326),(412,237518537343014),(419,15053020595190753755202),(421,923326993851793540),(423,188022998622278),(424,932334193106534532),(426,17614096554156082120614521895129235460),(427,986377388634980484),(428,1391638675888308232),(429,119860593524899),(435,12544276913065118244884),(440,1153060606586691772),(443,100065826865206),(444,16913375373),(447,13209454077727453339680),(450,27716673615),(451,15680155845003858984974),(461,12987985061900783452168),(463,1585320400853245984),(472,15034097808),(473,2150170652891482066181341298696238),(484,68726725263408),(501,28522061872),(525,9224385468831423414426),(535,262472305979671137239970709570),(537,1157518020081016917),(577,1010265462141159845005571407904),(606,1387177408666705956),(610,1013430876867567824),(611,59485102957263937815816155987395837993),(612,1261054626585796616),(616,1639378441399271468),(619,138554371571884),(623,1261061224729354257),(624,233653469315120),(633,1945622115810689074),(659,517249969098023311461261407400700556984364),(664,138555311210682),(673,9482765992147931136148),(679,1616933016667816061),(692,1751936540138848260),(693,106115490046128),(694,124521868339641412000743429),(695,1787965337157812228),(696,4612100396326377136148),(697,1823994134176776196),(698,1842008532686258180),(699,262470492369517728869279481860),(700,1751958533056086060),(701,15385147558008749203476),(702,42038985542302616451818481050792099860),(703,51682885427241),(704,11400650838089163833364),(705,1769972931565568044),(706,3984857043629741932592),(707,4612122915425703477313),(709,3318029),(711,168797668211076184868447184064901103919124),(716,3449113),(718,3514649),(719,3547417),(721,3318043),(723,3318049),(724,3350817),(726,3219749),(727,3252517),(729,3252519),(732,3449129),(733,3481897),(734,2695465),(735,3547433),(736,14499618272979467206722),(737,307041169819187842249151594562),(738,1783483730447679532),(739,14942340130748496445506),(740,1819512527466643500),(741,1842030525603495980),(742,6308946002),(747,3579091736498750930976),(748,1585320401322582033),(751,3547445),(752,1400645875143065608),(754,3449143),(757,3547447),(758,140754199961769),(759,37480611406061045989883948),(760,1116985623434682453),(762,3350845),(763,32038895686787773938122796),(765,238048428613685),(771,3547457),(772,3252549),(774,3318109),(778,22079701072),(779,3481929),(780,2941257),(782,548888),(783,80273342496875),(784,14610298737421724516418),(785,756685010740740136),(786,954843394345042004),(787,864771401797632064),(788,1134987379439861884),(789,963850593599782998),(791,15385147558010427047996),(792,27716730918),(794,140754468479159),(796,562985691576197168),(798,68723637936181),(800,3210102802481974534182),(802,77380587521253595862704290),(803,105563385004096),(804,819735405523927094),(808,684627416702812184),(814,3514721),(815,1008886589873487968),(817,315278364946776089),(819,3449191),(820,3481959),(823,37480722203630075017445420),(824,37480722203628425615786028),(826,810728206269186100),(830,3481969),(831,51177427936563469212387987540404125700),(834,1860053722890649650),(835,51177427936563469212387987541813526534),(836,136354073264332),(837,75263897376226624918454357),(838,83572548050968),(839,1724930340168384567),(840,16644251780),(842,25569361968),(843,7859263343234412232836),(848,3137905),(849,544758907138954726934582444164),(856,6916608711178671319552155883741204),(857,6752265019837465567272),(862,9445602263833748193425),(866,10920688686960707051537),(869,15053034108739421585474),(875,762659318920820336917485920260),(876,4594122308565519430961221444959598810545405958),(881,25636118587),(884,563000535318634528),(886,53332153090110),(888,77380587377136758049489041),(889,10330613552982870097937),(890,123314344747336099095494722),(892,83572547723273),(894,1585320401322909721),(895,118210385412150),(897,126037158072189611890327607),(899,3394583760616229994504),(901,210014908719159),(903,262468981064678267941168398340),(904,1333088032106160135),(906,170427993702441),(912,180326417072136),(917,1824010629938421776),(923,3579082725450399875080),(928,8188051543),(932,1491011),(933,15384967400829514850324),(938,1477224662806372377),(942,77380587498732848208527522),(947,17613609726801645310645872814238875652),(951,140754200223957),(953,262463237744544753136515039236),(955,869296994543485073),(956,170428463505449),(957,436899197338763296),(958,15053020599039849799746),(960,136349240836228),(962,135252883726499),(966,2535571103424878000936832075292727),(971,1441187619047702573),(975,1441220604597878829),(979,202316515500080),(981,28412966863730322648014868),(983,6510272594),(984,1540284404713799759),(985,1139548160517644476),(986,2892057),(987,1139547611433017497),(988,210015110283326),(989,188022797295701),(990,11207893074),(991,114860497212369227316109380),(992,210013029818430),(993,11363577188362316300313),(994,11363577188362450542617),(995,106115020243097),(996,3383639),(997,1153058408905384089),(998,3383607),(999,2547993),(1000,3136225745947647541273),(1001,3416445),(1002,563003284903133216),(1003,9445854485756463677593),(1004,170432557203511),(1005,391858251249369095),(1006,1013432525396541492),(1007,563001636306821175),(1008,1130524467246309524),(1009,170428463505461),(1010,1531274456680013844),(1011,3383679),(1012,3137917),(1013,10268737622),(1014,3121521),(1015,563017030879117392),(1016,1157564209166024768),(1017,1157562001754161216),(1018,106115691282594),(1019,6247145584145743035067464222392326),(1020,50583374045204),(1021,9445602263833748275362),(1022,12950091770787864870978),(1023,76473782453557434472841378),(1024,3137889),(1025,549492487162036256),(1026,3449141),(1027,441400597741617190),(1028,3416405),(1029,29319919527918515348176916),(1030,436900847076171858),(1031,128105990062120),(1032,29319919527919614859722784),(1033,1445708812874547232),(1034,1391648023146627120),(1035,436896996973273129),(1036,3449173),(1037,1117016417277452433),(1038,4612077878329515450423),(1039,170427993727014),(1040,2629943),(1041,2398324455052759318560),(1042,135802303979668),(1043,869296994543542434),(1044,11363577185613537116185),(1045,14905446628856175190060),(1046,1153060607593136290),(1047,3023207),(1048,684626311486185496),(1049,262470492037476332793191841836),(1050,140754200232151),(1051,140754200232119),(1052,262470492037476332793661743148),(1053,15975173130948329152532),(1054,990910129817165977),(1055,123155570753590),(1056,1153060609606779061),(1057,1441187618913329184),(1058,84122639433780),(1059,1139529467276443801),(1060,105015844151461),(1061,3416373),(1062,29319845709414273399390228),(1063,139100503318676),(1064,24696717357),(1065,3514709),(1066,9297843613625530097688),(1067,3578983638010448519188),(1068,3383655),(1069,24696938544),(1070,22951944211),(1071,562985691240636464),(1072,227053849206825),(1073,3121461),(1074,1391681012522254396),(1075,37783433282875301464145940),(1076,792713258540793989),(1077,1396151622304153638),(1078,99517749035161),(1079,118757524570245),(1080,1724931989905834064),(1081,1387154318989631508),(1082,3449175),(1083,153933305774087),(1084,549490837424848966),(1085,3449161),(1086,3579091739247529984008),(1087,3579082725450534092808),(1088,3579091732649788833800),(1089,3137847),(1090,4501428926438655279142),(1091,9150346227176918655041),(1092,16980336855),(1093,3023129),(1094,1135034664614461636),(1095,9298226493818341236872),(1096,37783433305410893599178784),(1097,19931988016),(1098,1661854653530554404),(1099,227052842532902),(1100,1387141674270367780),(1101,11990861078954968186946),(1102,100617461989524),(1103,262463237560108839246212947972),(1104,2793801),(1105,1116998822943662096),(1106,1139538264241840292),(1107,1396149973036736550),(1108,106115020243117),(1109,47834460512297),(1110,4501442454832206561312),(1111,2695479),(1112,486442092378849312),(1113,3514711),(1114,2810167),(1115,1396151622304178214),(1116,23690084400),(1117,208915598639164),(1118,193520556818464),(1119,27716763735),(1120,37783433354950489835978772),(1121,1153027619291512994),(1122,19647332235247982129446932),(1123,193520556802080),(1124,1544788004811014176),(1125,1153058409375523029),(1126,37783433354935644885319712),(1127,9445854485756329459865),(1128,1121493075581255844),(1129,1711436586065338413),(1130,3514697),(1131,1589788262325714952),(1132,140750441808034),(1133,3579091711206292094993),(1134,37783433282889047305846804),(1135,3023169),(1136,114860497212360430753120276),(1137,4612100396326712680473),(1138,14020088513049064480837),(1139,103366375415972),(1140,1950085029682266120),(1141,1950092727203282982),(1142,1720481173145075761),(1143,180326417088520),(1144,1477234008789426201),(1145,120958897053836),(1146,5839167526),(1147,238046415101960),(1148,28991684656),(1149,475423382946137693177195593753),(1150,1612459095062143014),(1151,1477219165248233497),(1152,869298644079460514),(1153,864795044452089920),(1154,1711436584052219964),(1155,1382790497985136106442319922159989299196796948),(1156,3984933619668022067232),(1157,77380587498732848476881044),(1158,103366375415941),(1159,756695457309204614),(1160,99517749108884),(1161,11363577184513824161817),(1162,2695449),(1163,8707709976289488437393),(1164,1481701871268823048),(1165,76472859517318364175474708),(1166,423374102792110112),(1167,990895282047819909),(1168,76473782453559083740340386),(1169,92368640614409),(1170,168797668211056377223245027708745738952724),(1171,29319845686869884097691656),(1172,1044959372592316565),(1173,28412966877254317213392921),(1174,2287643984012358393864),(1176,2810165),(1177,163279624413192),(1178,1396149423549374502),(1179,3210102802481504731174),(1180,6308946005),(1181,745559),(1182,13209264902900382294054),(1183,2629913),(1184,1261037034869563397),(1185,972894631594008597),(1186,1044959372659425413),(1187,188022327394355),(1188,153934379614233),(1189,10330415389651463372805),(1190,136904768676053),(1191,120958896734355),(1192,936845491127328910),(1193,180871810457608),(1194,990910679572709509),(1195,1261030437799796756),(1196,963862685744357416),(1197,1387176309222187028),(1198,53332622893088),(1199,136904768675993),(1200,936832844864536709),(1201,8597155632980245651604),(1202,1139529467275935891),(1203,1711436586065240109),(1204,47833118023688),(1205,11806208974137992675345),(1206,99517748904069),(1207,2398355982998929981472),(1208,127558517104804),(1209,1121531562716569753),(1210,1112516665537896612),(1211,1661854653530554376),(1212,972895731307806868),(1213,1771072099553707761684),(1214,1333091880732508185),(1215,4543566786644989841713981573898260),(1216,24025653318),(1217,27716673606),(1218,1153027619626958993),(1219,76472822623830217561808916),(1220,7181361200),(1222,1531277205727518788),(1223,180324604715016),(1224,53332622688304),(1225,68725785624624),(1226,3137895),(1227,1153058410315129045),(1228,187472101801992),(1229,136904298913985),(1230,9076811514592278274246),(1231,136353871749252),(1232,16643440664),(1234,106115557081250),(1235,3210116308882340356121),(1236,59380204961830),(1237,309517049565613613484863782953),(1238,27649507376),(1239,972877037260972165),(1240,136904768684215),(1241,1153027619761291426),(1242,24025980998),(1243,9445872513348709916853),(1244,1153045214162247888),(1245,1153045214363582679),(1246,139100368961689),(1247,12987070831177568526368),(1248,140750441693329),(1249,138001327235220),(1252,1126004373065261234),(1253,103366240837765),(1254,9335043388884110295188),(1255,124257968619629),(1256,19931906086),(1258,9187437930889862357145),(1259,563009333223882800),(1260,124807187701924),(1261,180333128056840),(1262,124806717800596),(1263,968391031027835033),(1264,1017921279804940452),(1265,6510272544),(1266,202865264607240),(1267,38486128336904),(1268,2535563671855448907461402672087084),(1269,1121520016770474167),(1270,954842291477291049),(1271,1153027619291496610),(1272,1121500773102297223),(1273,53882378502182),(1274,9335065929974743187604),(1275,139100369002644),(1276,7969952822021810364549),(1277,1112507869511753861),(1278,9445872513899606802629),(1279,25636610110),(1280,138004548583588),(1281,140754200363191),(1282,136354408882380),(1283,981897982156210240),(1284,1720545485649223727),(1285,792728651904958600),(1286,3137817),(1287,12987070831176964505632),(1288,32038895677780574549164076),(1289,1153027620096835647),(1290,208915598762076),(1291,1711436584052031547),(1292,16644759684),(1293,210014908588079),(1294,117110941868213),(1295,13209264911147591983142),(1296,96718677692073663508422681),(1297,114859759342597481028755488),(1298,1711436584052072507),(1299,10330559509787811454981),(1300,47834460569655),(1302,24025776215),(1305,25636462686),(1306,210013029621815),(1307,990910129817288852),(1308,1477224662940590105),(1309,210014908981327),(1310,1441220604597854240),(1311,1261030437799796743),(1312,990910129816248341),(1313,14508622630536774728974344),(1314,210013365477455),(1315,990909030104334517),(1316,990910129817288885),(1317,1720442134375030846),(1318,25636094011),(1319,11437828101945602588727),(1320,194065949990920),(1321,14905446628855839596585),(1322,981902380337037398),(1323,3579091732649654616072),(1324,229256563753020),(1325,292766962805800977),(1326,139104865722574),(1327,1333095729023189000),(1328,936845489248256133),(1329,2941239),(1330,1616826354777866278),(1331,14942340134597927993410),(1332,14610298741271156064322),(1333,1121517267924459668),(1334,20871626814),(1335,123159329734855),(1336,12617949347),(1337,1265564827913945120),(1338,29319919473846178935898120),(1339,9297978721614351212598),(1340,106115020128404),(1341,9445687834975312445456),(1342,12953493667),(1343,4612122914324849532953),(1344,29319919527918515347783700),(1345,27716960318),(1346,562985691710357536),(1347,23690428510),(1348,549492487162134560),(1349,25636610142),(1350,936845491261546636),(1351,959370086871089316),(1352,9076798002144061571143),(1353,1396151622304153647),(1354,51509734935509093791509123785356886020),(1355,655427),(1356,1117016417613070540),(1357,14020088513050138124341),(1358,138555311210687),(1359,140754200223897),(1360,193520556818524),(1361,1585320401456799761),(1362,68726725247056),(1363,8560108998253152895110),(1364,756688859836743720),(1365,92369245470760),(1366,1139547610023387289),(1367,9335065929974743072916),(1368,307041169819196847799407124500),(1370,28521922608),(1371,47831977173000),(1372,138550747103356),(1373,972877035583185029),(1374,1139547611432943809),(1375,227055460081746),(1376,124255820685381),(1377,24025776207),(1378,436899746758918176),(1379,118757524668551),(1380,135805256892580),(1381,76472675617387814373859476),(1382,10846928735012546469897),(1383,756688860038086696),(1384,563003285574426689),(1385,117110136520837),(1386,815243901531111464),(1387,7859128219301800099880),(1388,53332152950839),(1389,9076653868811560534184),(1390,12148162693),(1392,28523208784),(1393,25703579728),(1394,67077457821776),(1395,7121298999747663904913),(1396,47831977238545),(1397,1013430876867567764),(1398,97318054715526),(1399,5839126536),(1400,9445872506202488479932),(1401,3137865),(1402,9445872497404247769250),(1403,6973648462321869226120),(1404,563003285842878496),(1405,1531276106215890964),(1406,22951944274),(1407,1387141674270367764),(1408,9187491980684071469249),(1409,990910679573217413),(1411,1153060609606779073),(1412,1261061226339966996),(1413,436896998315532343),(1414,202315508752425),(1415,103366241099924),(1416,1013431976714764369),(1417,9076798003793396162695),(1418,1153060608667254977),(1419,1950091627557437460),(1420,1139548161390158005),(1421,9445746397715736682641),(1422,140754200232105),(1423,972894631594926228),(1424,7231938909799955103877),(1425,2398355985748178911264),(1426,37781330218940160975192096),(1427,1121523865665151129),(1428,15385147574503101579341),(1429,563001635836862481),(1430,140750440882225),(1431,15385134050509878386741),(1432,1121518367436087431),(1433,136904768684247),(1434,846844688952788766475688288263),(1435,89471283784231328468238340),(1436,2932803),(1437,1616828004045307942),(1439,37782510945686460199043127),(1440,1121531561441042585),(1441,1387190602873348146),(1442,139102651064473),(1443,1315111018065862660),(1444,1153060607593439420),(1445,990910679572709523),(1446,1747425245675167748),(1447,196819158491183),(1448,138554371571901),(1449,1013431976446263501),(1450,170428664832050),(1451,170428664832053),(1452,24696594449),(1453,436900846270660640),(1454,1121517267924459673),(1455,123155571048544),(1456,9076798002144061571278),(1457,1139548160517742780),(1458,1153058410315030681),(1459,9335065929974743187652),(1460,959366238378950809),(1461,202315508604967),(1462,1139534415213011140),(1463,8560307183028324827285),(1464,140750441865392),(1465,981901280825409620),(1466,1013422626436186257),(1467,309517956961044677848063229998),(1468,111225750602444116205338690),(1469,262470492037476332793527459884),(1470,9445854497302006997205),(1471,810732054559883316),(1472,136903694672041),(1473,15385147560759206117436),(1474,981897982155882520),(1475,1860038328989499447),(1476,391859899577081876),(1477,14020088513049064284205),(1478,14020088513049064382509),(1479,25636331607),(1480,391859900382519321),(1481,262472003526792244406432153644),(1482,11363577188362718978073),(1483,1121520012542247048),(1484,140754200477865),(1485,279253416688295961),(1486,436899746087698440),(1487,1013429776952729733),(1488,1022438075987951764),(1489,119311306506264),(1490,10330361346455935025169),(1491,1121515609998917656),(1492,12876304794493026664514),(1493,116010624778388),(1494,262463237744553761983627837444),(1495,1121520015226773657),(1496,24696856624),(1497,136905708208297),(1498,136903627448473),(1499,123709890871443),(1500,549492487162134608),(1501,196819158351879),(1502,1153058409375604889),(1503,419242000493701092102178197566111518703622),(1504,37480611406061045989883941),(1505,1139547611433017559),(1507,1008926177124515936),(1508,262470492037476332790507159556),(1509,1477234009930588228),(1510,24025391142),(1511,227069955334182),(1512,67073900716079),(1513,99517748945029),(1514,262470492295739758674184388614),(1515,1139547610023272601),(1516,911161349525590077253867814960),(1517,14021182889409796472909),(1518,8707881132868618190980),(1519,1261054628464893960),(1520,180326282944580),(1521,1441187619047596064),(1522,68725987008597),(1523,1819512527936544812),(1524,53332152950809),(1525,24025686067),(1526,9187478466586318905550),(1527,180325746081860),(1528,68723839262773),(1529,9298203972522206658692),(1530,210030746452030),(1531,15385147574503235821645),(1532,1661872247662780441),(1533,11806353092076257017881),(1534,9335065929974877429893),(1535,120958896783493),(1536,15089914069593136472110),(1537,1319612968828518444),(1538,8117540287059636330629),(1539,135802303979684),(1540,1333091880732491801),(1541,402911936044135275360143178249250392915972),(1542,139104060448961),(1543,120960776315013),(1544,24025980966),(1546,196819158556719),(1547,1531274456545263621),(1548,119989023840511190087385094),(1549,129669839200694831606341652),(1550,14094452012776959737950),(1551,1333101226581344264),(1552,1711473419906539573),(1553,633900261816965561004399460437),(1554,56494705102122083274512523221138948116),(1555,139100503318681),(1556,1441205211435089937),(1557,262470492369558261266127536146),(1559,2150158270771006118241827434078247),(1560,1333091880732368901),(1561,11363487112520941248532),(1562,10920963408737201324040),(1564,37480611406062145702838309),(1565,1783483730447704105),(1566,1639378441399410732),(1567,119688268305299409180672066),(1568,32039855016569794759639046),(1569,140754468479166),(1570,1711436585126035507),(1572,135252682399907),(1573,196817279442985),(1575,1657384041869484073),(1576,981897982156111924),(1578,1580821747216007212),(1580,28522151984),(1581,981897982156013608),(1582,1153027619761234082),(1583,139100369002517),(1584,59378997182532),(1585,6715299436706505596949),(1587,7231862348606625349765),(1588,14020088505352482988085),(1589,114859316620739711664037924),(1590,14905446628856040955950),(1591,8264952076524132671509),(1593,139100503318697),(1594,626464157034210385130620518533),(1595,792729751416569992),(1596,95669055668379),(1597,9335043388883439091857),(1598,1747420847360221188),(1601,1477227411719389189),(1603,1153027620096778402),(1604,837766848812695697),(1605,1153060605781156002),(1606,1139534413736255650),(1607,123157584314464),(1608,47834125164552),(1609,15089819494548301324294),(1610,210030746591294),(1611,11363685274753373192237),(1612,14906689653692296601644),(1613,122115602804986445734354997),(1615,1477231810236170308),(1616,100616253898804),(1617,16644497540),(1618,233651590184968),(1619,1153060607929073880),(1621,1139547610023706840),(1623,1153058408033067177),(1624,47834259243063),(1625,9445872513896922185890),(1627,3023157),(1629,9298203972522743595172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610775,get4 s2610775 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610775 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262448d861d1249 0xedc0eb85330426 0x31ba48dc98708f6 0x1b62492c3b70f5e) (w 0x1d4411788610fb6 0x11a423386d981c6 0x2624137832b0b9a 0x14cc1db89250426)) (q (w 0x2c430e80ab03ae 0x260c33b48619236 0x125c1c98b0d1237 0x113c19585cd08b6) (w 0x2184492c1d7076e 0x1ebc55885cc90c3 0x21843948533076e 0x116c2058ca6925f))) (q (q (w 0x1b3c3d785cd0e4e 0xedc430892f0162 0xcb45e5814090c3 0x5061e68425083e) (w 0x30ac196c05311dd 0x1204230845d17aa 0x21ec32e8141079e 0x19e433d86811012)) (q (w 0x50605583a1076e 0x16122b6c31b0ad9 0x16162e3867117ce 0x138c2c2883b0d05) (w 0x237c17345858426 0x14cc1db897e9077 0x2c32497c1d70ab2 0xe84058861d0282)))) (q (q (q (w 0x1a8442d414183ae 0x84c23181411466 0xe144d6414183ae 0xcac36c497f872e) (w 0x18740558533076e 0x24e4233879d0162 0x24bc0a08c6f12fe 0x21842ac81d70426)) (q (w 0x24be1048c6c8db3 0x21842ac826f0e4d 0x16f439046d98db2 0x2186227882c8b7b) (w 0x126c3eb844b0fb9 0x2c32225c40b0ab2 0x1cc41c98c4b105e 0x2c32225caad0896))) (q (q (w 0x113c24b839317f2 0x173422d844b0da2 0x9bc39e85590656 0x75c1db86d90e32) (w 0x1b660aa824a8897 0x5d411788970bf9 0x262e1248c0a930f 0x94a48fc0c5123d)) (q (w 0xedc48349a3902a 0x2642483c1d70a66 0x84c48384630afa 0x1e941db85cd03ae) (w 0x112c39687430efe 0xb2440a824c8afb 0x19c462c4815845e 0x268c17381550c06))))) (q (q (q (q (w 0xd6461949078426 0xcec4838be702aa 0xf4c18b85c70b0a 0x15f42e684670d62) (w 0x1e9429983b712fe 0x75c10987430efe 0x27421acc44b0e5a 0xa24195898b0ee6)) (q (w 0x84c3bf87a5051e 0x2ac059872d03ae 0x15f6225874306b2 0x2f4a2c2c50b1785) (w 0xfe45fe46b18472 0xdde0718376920f 0x2fb2184c3090e1d 0x12fc5bb470f87f6))) (q (q (w 0xc1e18385769317 0x32422bbc17b1279 0x216c5ec493d872e 0x268e0058c7490b7) (w 0x35413084551595 0x127c28f49ad8576 0x151420284f907ba 0x15644cb84f5088e)) (q (w 0x1ffe15487fe938b 0x209615d80c71049 0x113c47384a10a99 0x156450189c78576) (w 0x1ab427788ea93a3 0x1b7a475c55713e6 0x2e241db8c270f5e 0xedc3d7875093a7)))) (q (q (q (w 0x27464e889d393a6 0x274436988250f6d 0x138a3dbcb8913a6 0x22ac3db48258cde) (w 0x15644e385188f6f 0x1c6c286826f0e4e 0xb2465847b78f6e 0x75c1db844b0f6e)) (q (w 0x130c26084f28f6f 0x24ac3f1858f0bd6 0x1d2416483b7045e 0x412279cb0b04c6) (w 0x75a2c7c13300b6 0x6044d8492b8376 0xf2c49587531406 0x1fa495c0fb07ce))) (q (q (w 0x24ac27989c78e7e 0x13ce0eb84b90a66 0x1d4c55687af0f39 0x75c1db81bb0dc2) (w 0x1a9451947af89e6 0x1cfc3ce8b2f08c6 0xedc0dd84c30982 0x1ebe3db87af03ae)) (q (w 0x2ef4495c6e10375 0x12e427987af0ab2 0x602279c1d70f6e 0x25d42a1851d0216) (w 0x13cc1538163195e 0xf9c1e587b70972 0x6062378a988217 0x1e940eb888706b1)))))) (q (q (q (q (q (w 0xedc3d543598216 0x1b940eb813708c6 0xd62279c10b0f42 0x31cc1ac4543984e) (w 0x1d5c2a184f30e5a 0x255c39644f38216 0x2c341ce8b928a87 0xbbc16282cb0396)) (q (w 0x290c33e860505da 0x84c02f859b0b3a 0x1dfc3d2872d0a86 0x75c3d28939110e) (w 0x4c22a1c10b0dca 0x24843ff87ab8112 0xeac344852d022e 0x24e422d84930752))) (q (q (w 0x150c09986c7089e 0xf2c1f386e5081e 0x1d5c1ac81d70e26 0x1d5c07184f30216) (w 0x298c25a43598216 0xcac0ba8640896b 0xd6416483b709e7 0x221c396435983ae)) (q (w 0x42c0eb87a506b2 0xd6644b85948217 0x20ca2a1c157049d 0x29442747af8a52) (w 0x1d4c027871a8f6f 0x13bc49b404f8e92 0x2c2c02747ff900e 0x205c369404f83ae)))) (q (q (q (w 0x1edc0eb804f0d9e 0x1c9c4558750809f 0x42c22587b7009e 0x7ba3dbc0e3009f) (w 0x96c0a9822d02ea 0x84c16482bb137a 0xcac62541ef83ae 0x1c9c0f78750900f)) (q (w 0x13c22587b704de 0x190a027c10b014a 0x4dc02f87bb11ee 0x75c231872d0dca) (w 0x42c0a0874283df 0x205c3ab41418e5a 0x7bc0a081d7184e 0x13e027872d0f42))) (q (q (w 0x270a0a0c5bd0325 0x7be0528b190576 0x42a2dec3a9092d 0x7be225804f03de) (w 0x287a225c181092d 0x190c31f85eb0cd2 0x13c492872c8f6f 0x261c173481783de)) (q (w 0x84c2be89a10592 0x205c396855d0ed2 0x42c3a180b1009e 0xb24527457d83de) (w 0x16d43e68ca30eae 0x54c0b4805f0326 0x29437282bb04c2 0x15743b482130216))))) (q (q (q (q (w 0x7bc02788170e5a 0x19f42f3484f8afa 0x1d5c16484f2910f 0x15743b483b7184e) (w 0x7bc02788170e5a 0x154a027c84f0afa 0x166459a41ef9822 0x1804279c7cd0f92)) (q (w 0x29b4549457d8bfa 0x2c44e348178592 0x75c495810b009e 0x2b8c519484f809e) (w 0x12fc3ce84630742 0x2f5c0eb804f0376 0x42a0ddc04f109e 0x42e02781bb18be))) (q (q (w 0x6ee10782090b95 0x42c02787a50be1 0x42e171895a809f 0x6a60d482890fed) (w 0x2df20ebc0e116fd 0xea424945f18ab2 0x10fc2288c5a909f 0x22e645c8486912f)) (q (w 0x3fa490c0c112c9 0x115458a49258f6a 0x17c1d08a749257 0xbf410f875c9273) (w 0x235e02f88d68ebb 0x2f9c174892f05d9 0x1dc0698128925f 0x4ac5cf809492b7)))) (q (q (q (w 0xe7426d4965822e 0x2686652859a930f 0x268a4e1c20f17cd 0x1dc4b249a380d6) (w 0xba44e182ee92cb 0x270c0d38c6c9387 0x8c412641a7925e 0x253e060894e925f)) (q (w 0xbba4e1c3a916e5 0x27461478253038a 0x2056147820f1029 0xd6c00880150619) (w 0xbea4e9c321063e 0x157457a49f38aba 0x65c0c94a03856a 0x16742dd8605032f))) (q (q (w 0x287e10981030b36 0x294a501c44f1405 0x28ae17782e9058a 0x65a50fc05f143d) (w 0x287a0cbc6070b7e 0x29cc0814a1f826e 0xc40158094945f 0x15a42c880b49463)) (q (w 0x5bc45340b58c3a 0x85c35a4591859e 0xf0c1ee4a338426 0x1b1a527c43f1487) (w 0x102455e4a5380b6 0x26864d0810494e7 0xd0254cc455160d 0x13b425a495392a6))))))) (q (q (q (q (q (q (w 0x13c425ac93704d2 0x8d45d647ff8ffe 0x2ac60ba87fe955b 0x1ffe0ba832b0ffd) (w 0x147a559c4070291 0x13fc5b34acb8812 0x17c627a85f095bf 0x27f629689fd149d)) (q (w 0x2bc42a4849f15bd 0xd6c1884a4f888e 0x13fc0a2801115bf 0x274c5b38921181e) (w 0x293c2f84145888e 0x17c620284470a92 0xbb2527c4f115f9 0x8a2102c2cb040a))) (q (q (w 0x13a455f4af183a6 0x13a42e64abf8aa2 0x5d431845cd8e82 0x29c653886ee8e83) (w 0xbbc174820f1055 0x2c1e5d48434960b 0x182a02ac0551295 0x12fc26d494b8ad2)) (q (w 0xcf400f831c9633 0x840ac4b2f8682 0x2b40538574966b 0x13b41f484b0967b) (w 0x2afe3f38abe87d3 0x173247fc32b11fd 0xefc1f64b7788b6 0xcce1998982877f)))) (q (q (q (w 0xfb642c87e71929 0xbda0d4c2310351 0xc7c1f14b7d844e 0x1296252825e87c7) (w 0x173a42bca1f10ad 0x298c1334a1f8af2 0x1c6a1f4c4f107d2 0xe8458c4a638592)) (q (w 0x2e264e983dc96ff 0x200a5d6c0f70f29 0xf425dec45b0742 0x2eb43a9487390e6) (w 0x2f0e4c5853a975b 0x2a6a0b7c16f0ecd 0x30fc05a47678996 0x175205ac61d0ade))) (q (q (w 0x8bc1268bc59506 0x11d44274bcb8a46 0x2f4e09c8486909f 0x227e0c6889f0495) (w 0x2f562ce88531835 0x2f5e0a781510a11 0x2f6639c804f0e75 0x27ca5f6c4d31819)) (q (w 0x9d24f9c2b505b2 0xb40414bfd85f2 0x1c02016c127024a 0x2dca041c705009e) (w 0x1252092ca55009e 0x1574200844f08e6 0xd6c1868b6c9817 0x2e7c5b98011002a))))) (q (q (q (q (w 0x11c458d435b8756 0x294602f8a509637 0xf525b6c4650aad 0x167c0578105003e) (w 0x7e32b88090cc2 0x2dce081801b01fd 0x3036149828b1725 0x166411b8b730ae9)) (q (w 0x304e2fe86010f9a 0x288e5118a250b89 0x46260dc5670a99 0xf7208cc52f0546) (w 0x1b62151c9d3088a 0x141c58f46d9852a 0x5a44ee8944984f 0x2bae06a8aea9857))) (q (q (w 0x30b627d850707ed 0x30de187831107ed 0x1892623c5df0c35 0x292620e84271492) (w 0x31363a7804f0e99 0x13462e5867309a1 0x27aa629c4630b99 0x84c0df4c578816)) (q (w 0x31964d282fa98bf 0x223a638c13312d5 0x1d9c257488f8056 0x94c126815309d6) (w 0x161404147678522 0x53c4364083938a 0x1bc115486d8296 0x3c0d8819d154e)))) (q (q (q (w 0x8ae0db814d0296 0x8aa639c50b1765 0x2c1bb422b8972 0x31d4131822a98eb) (w 0x1ab40f7422b8e26 0x6642f385eb0cd2 0x8ac311819982ea 0x19d43138c750592)) (q (w 0x4c005800f10da 0xeac5a9422b8d9a 0x2d4e1b28c9e90db 0x11aa63ac369085d) (w 0x2ac60c47fd8ffa 0x5f419784b69833 0x32061dd83d098ff 0x13b41dc8c151065))) (q (q (w 0x1faa60ac70d0df6 0x1baa642c6cd0016 0x314c3844c918972 0x5d46484c95964e) (w 0x1e04117832b096a 0x3214007800b0026 0x327464a8712993b 0x3216642822b0d9a)) (q (w 0xcd2548c45b1521 0x102c41b43898712 0x2c6428376992b 0xabc53846cd8d9a) (w 0x29f43774a718dde 0x1baa366c22b0d9a 0x314c3824a7d9732 0x32766258c90990b)))))) (q (q (q (q (q (w 0x25c60a8814b12e1 0x17c58688f70d05 0xa6c4a08a94993f 0x29344ff820f09d6) (w 0x2fec17482370aa6 0x180c2f3859b0d52 0x8ac09b870d0df6 0x1c4a4a0c2c905c2)) (q (w 0x5440a584a90972 0x250433e84db0996 0x4dc1d08c9f0dd6 0x2ec24a0c2e10456) (w 0x8244a0427184e2 0x8ac09b82c904e2 0x25c426b494185c2 0x299c5f349718952))) (q (q (w 0x4c0058780993f 0x3dc3244ca5801e 0x3c00580131282 0x1f9c2ab49418c56) (w 0x314c4a04ca78caa 0x250600780130016 0x4c32480f71909 0x2342642c00f0016)) (q (w 0x2ac400b86eb044e 0x1b34195895d026a 0x52c007800b0026 0x32144a086f7029a) (w 0x52c0d88970829b 0x5343c048d182a2 0x536007800b0026 0x29407e89db146d)))) (q (q (q (w 0x276e50f821892e3 0xa164a082850ddd 0x29f250fca8b0e2d 0x1f9c50f855b0e82) (w 0x1bdc1d084810caa 0x18ac2858c851282 0x3c009800b029a 0x14845724ca98e26)) (q (w 0x156c2a685490996 0x18443f38a1e995b 0x17c1ee83150e42 0x189431183fb0782) (w 0x1c5c46884270972 0x250437b83a1195a 0x4c005814d0c56 0x287e20e8713001e))) (q (q (w 0xc541268c470e41 0x29ac02f83dd014a 0x189431183fb0782 0x1c5c46884270972) (w 0x4c005814d0c56 0x3214389822f001e 0xa1c15a841d050a 0x32a44a086f7143e)) (q (w 0xad41b8414d8d9a 0x2a3c37742858ab6 0x2f5c1a9853086e3 0xf040de850b0e1e) (w 0x3c00580130f02 0x2c00984630c56 0x287e0a6845b001e 0x188c64e861911e1))))) (q (q (q (q (w 0x232c1fb84b9064a 0x1c4c28583fb0ab6 0x118c31583c10d9a 0x1bdc007800b0026) (w 0x53422d8c851282 0xb345264a1f943e 0x142c02f8a7c951f 0x262a53ec6cd0ab6)) (q (w 0x13343df4bd7859e 0x17c6484c47862e 0x29f653e86cd11a2 0x1b3425c805f0c45) (w 0x29f4382804f11a2 0x3c0058013194a 0x287c38089410dee 0x31fc649810094fb))) (q (q (w 0x1a0c33b859f10b2 0x52c25684cb09b6 0x32141d086fb02a2 0x1b3453e8a1f0e02) (w 0x287c14283229923 0x2c65289410dee 0x21ec18b8342850b 0x136c648867b068e)) (q (w 0x1c041d0870d0df6 0x119422f8a7d143e 0xa140a684ad0996 0x2a920a6c1510296) (w 0x3052142c7170996 0x9944be81c7126a 0x16fc31788591586 0x184427884ed0bd6)))) (q (q (q (w 0x1c1c1ae861b0c26 0x12b418a83230e42 0x12e43118175050a 0x53438b88d1084e) (w 0x1c0453e8ca50d9a 0x2c0098c85143e 0xe840a8814b001e 0xa4447386ee829b)) (q (w 0x2fea132c14b050e 0xfba142c2671042 0x11241f2461b9262 0x53404187088def) (w 0x5344cd87088df7 0x192428687848e0f 0x188c38387050ffe 0x2c37d88d10972))) (q (q (w 0x2f7237dc013001e 0x5c094837900fa 0x2c44718a5b083a 0x19d415f80d90522) (w 0x6f40a8814b0362 0x1c04313871701f6 0x8ac009800f0016 0xdd41b5809a837b)) (q (w 0xdbc04d42bf8646 0xafc25684d706f2 0x19240ba897c857f 0x2943008ca10b72) (w 0x189c1098a5b18e2 0x6f415f8017048e 0x8ac07d80710c46 0x6dc46884b90452)))))))) (q (q (q (q (q (q (q (w 0x6c40a581510df6 0xdbe007800b0026 0x1924052817512f5 0xdbc143826504be) (w 0x6f415f80170266 0x1c5c0a8814b029e 0x1c40d881b70452 0x188c109822b01f6)) (q (w 0x1bec31388d10972 0x546007800b0026 0x53c143829106e1 0x1434624414b8296) (w 0x6fc0ca82c10c92 0x188c10981510296 0x189c38b88d10972 0x2c00986fb0456))) (q (q (w 0x5240a2414b801e 0x1c24041814a828b 0x10e424a414b829a 0x85c09982ee829b) (w 0x5460998ba4829f 0x1e020d8c44915d5 0x3c009800b0296 0x142c1ff83f68017)) (q (w 0xc3c2398781001f 0x1e02009c00b0622 0x1fac5c2414b8a16 0xd5c0098bc7026e) (w 0xf9c005834b06a2 0x6f6211853c836f 0x8a658282931055 0x188a115c22f1649)))) (q (q (q (w 0xbb4109888d0972 0xc4c46386610c0e 0xc34524834b036e 0x14e2132c6290016) (w 0x16644a442bf899a 0x6dc10982ed0c02 0xdbe07b86490592 0xa142fe84eb1505)) (q (w 0x2ab2142c2c905da 0x2dcc11b826700a2 0xdc62cc85e50206 0x2942f4859d1611) (w 0xa6c11a89f704ce 0x8241b8860105d2 0x9942998285041e 0xfec31287d10cea))) (q (q (w 0x116c0078c37178e 0xc3c1ab83030c3e 0x2c188834b06a2 0x1924164850b036e) (w 0x9961b7862301ee 0x155c142c3710d4d 0x99448e820f0412 0x187c07b86490592)) (q (w 0x6de3c081b70606 0x2e12132c42b188d 0xd441a581b701ca 0x1faa0dbc00b06ae) (w 0x2bc2b9436f87ce 0x11241ee43798152 0x5ce0b98b368df7 0x1a22380c3fb07c1))))) (q (q (q (q (w 0xd2c1a8814b1732 0x23e2383c00b06ae 0x4d410a870991ee 0x261400b805f0742) (w 0x39432881b7140e 0xd2c1a88013178e 0x1c1c311800b06ae 0x1c3628a888c8e0f)) (q (w 0x281c2ad830d0626 0xd2c1ab8351036e 0x80c1f547858016 0x116c2a882f70d52) (w 0x14c43c2829f07ee 0x142429086890ab6 0x281c188830f0626 0x2f1c0a582c1036e))) (q (q (w 0xd5c1a583510026 0x188a009c7070016 0x1ab42f584b90e2a 0xfdc28e845b0aa2) (w 0x52c0058311061e 0x156c314870d0a46 0x6dc503830d0626 0x2c1ab834b06a2)) (q (w 0x8b407b86490e0e 0x2232009c7810026 0x1c1e5cc84b90ab6 0x1f3413481750c46) (w 0x6dc503830d0626 0xd5c1a886890296 0x1924117800b0696 0x1c1a386c0130cea)))) (q (q (q (w 0x6dc503830d0626 0xd5c1a886890296 0xce2383c00b0696 0xce62f385eb0cd2) (w 0x1894468c05f17bd 0xce247bcc3707f6 0x5d440f88f708b6 0x1c342ca87070c46)) (q (w 0x52c07286510c92 0xd4434480130cea 0x3dc005834b06ae 0x52e04489a48027) (w 0xc441878473001d 0x2af431447078016 0x1de4311470d8f72 0x1ab42f5851d0972))) (q (q (w 0x4c0db8a070e1a 0xd4407b86490a16 0x1c3600583570696 0x29244c2855b0c51) (w 0xc345518481002e 0x4c0db8a07194e 0x1c341d084030ca2 0xd2c1a88707178e)) (q (w 0x1f8a00bc00b06ae 0x4c00b867514da 0x310200bc0f70c92 0xf5408083bb00a2) (w 0x11fc404859d07a2 0x1f8c3e885e30bd2 0xa7c298470d8162 0x1e1417d4779855e)))))) (q (q (q (q (q (w 0x6dc50385310506 0x2c1a5835706a2 0xbec42483008f0b 0x9643c2855b0a5e) (w 0xc4418985090ef2 0xd440db8a070a16 0x966005834b06ae 0x1de6005855b1965)) (q (w 0x1fd409681d5024d 0x2232096c8d905f6 0x2c1a5830d0626 0x75428a812c83ab) (w 0xd5c1a5877908b2 0x135c256412d8016 0xabc155825509af 0x19d412c8501025a))) (q (q (w 0xfec32886250e1a 0x117c2328c3706de 0x1c1c5e3801708b6 0xc4c28580f70c92) (w 0x6dc503830d0c3e 0x2c1a5835706a2 0xfe41ee40138026 0x4e0098780802f)) (q (w 0x752096c41d148d 0x1fc31289ad0972 0x4c52a82470c3e 0x2c1ab834b06a2) (w 0x95650e8a0683ab 0x2a7429881b915b5 0x143411c850904b3 0x188c18987ff0c92)))) (q (q (q (w 0xc440ea840516ce 0xd440098a55061a 0xaae00583570696 0x196c09686fd04a9) (w 0x2ac41a086490c2e 0xaac5e383a10656 0xc344ea865100be 0xd440098a550622)) (q (w 0x188c00583570696 0xa0c56d412d83aa 0x75412c42558372 0xd5c009812d024a) (w 0x8e428483510696 0xc4c00583110a1a 0x4944558648824b 0x4b431281d50c46))) (q (q (w 0xd441a5801314aa 0x135a092c00b06ae 0x7640ed412d82d6 0x27820b5c1e1095a) (w 0x1bb45e341d183a2 0x230c17b855f0582 0xd2c1a8801314aa 0x6bc158800b06ae)) (q (w 0xf4c263824c835f 0x54c4e78c6883ab 0x2cc0b5889f083a 0xa4410981d5014a) (w 0x19a40e881af0c4e 0x16fc2ef88090fa6 0x70c321863b0c7e 0x188c096832b15fa))))) (q (q (q (q (w 0x187c189888d0972 0x19d41db830d0606 0x29540278629024a 0xd5c1a583510026) (w 0x101437d41258016 0x18940058311061a 0x314c52a4125824a 0xd440928bc70026)) (q (w 0x4e00583570696 0x1e02092c4070ded 0x11c402540138026 0x5ae236804a825b) (w 0xedc1e788a117dd 0x374073862a835f 0x1a4031862a81cf 0x19c036862a80c7))) (q (q (w 0xedc30d87c483a3 0x7664b1826083ab 0x94427584f111b9 0x4e44b541db8b02) (w 0x212c3e98c6a83c3 0x966251851c84a3 0x64a141c4f912c5 0x10a424442ab9266)) (q (w 0xc0e02f8a2e8563 0x24a186c175103d 0x2692188c09b071a 0x84c0c64313843e) (w 0xd5e10982708697 0xdbe1d1881303c1 0xe360ba832b0969 0x12d623083950bad)))) (q (q (q (w 0x1440be83590205 0xa8615088d886b3 0x1c02263c3c10e01 0xde1e080370066) (w 0x2e6226bc47913a5 0x297a284ca9909ea 0x144081453180be 0x1104188800c8b03)) (q (w 0xa0409445d788a6 0xcc0a142818246 0xd7e1af831c8c37 0x274a2e1c3970b85) (w 0x11041ef461f88ee 0x49606481248c4b 0x7160e381c504a5 0x4341ef802b0d2d))) (q (q (w 0x4962248125158e 0x271438b840b0192 0x192653385c88c53 0x19463eb844d0fb9) (w 0x2a4c1458c0302b5 0x311429f801d0396 0x16fc3e98191031a 0x313c34186790bd6)) (q (w 0x2a4a34bc1750426 0x16ac2bc8b4f09de 0x6440c6801d02b6 0x19dc2f585bf10b2) (w 0x6360ba82130d06 0x16ae1d583a918a1 0x1cfc145818d1619 0x1a5c26786390726))))))) (q (q (q (q (q (q (w 0x636109873f0726 0x1cc40c68651119d 0x125420e840b106e 0x5d416488eb08b6) (w 0x20dc39887cb0e32 0x80c2a7418d8816 0x1cec19589ab1896 0x1cd40c68733153e)) (q (w 0x102c41b87310e7e 0x2f620c6c7cb0e32 0x6343a28a9f0c52 0x5d45e6886a831b) (w 0xfcc1b18b928a9f 0x322427184dd04ee 0x1bc46981a30406 0x1adc276816d02f6))) (q (q (w 0xcac5ac8a2d096e 0x148c39f87350dde 0x19f443a86a50fa6 0x1474285873b0d52) (w 0x153c38c84b90816 0x1ab42f586a70cce 0x15643a282c913fe 0x6360c6855f0e66)) (q (w 0x6360c680e30e61 0x23aa0d1c07f0e71 0x2c0a13bc2c902ea 0xfdc077830f08aa) (w 0x4dc5ad845b0096 0xfec28587450dde 0xe84629873b0782 0xd8c5a086d086c7)))) (q (q (q (w 0x142c1fd8abd0e66 0xd8e3a28c530e76 0xb241f9c0f70e61 0x2af439983630c53) (w 0x1cec285874507f6 0x18a439d436398a6 0xa14526465198a6 0x9c410782090b92)) (q (w 0x2d6c2128a670e62 0x3dc39f87350742 0x1ce43288c530e76 0x394368428586c6) (w 0x314c39d82850d2f 0x20cc18b83ce850b 0x1f9c2a98a4d09d2 0x82432b86551012))) (q (q (w 0x1dec5628489041e 0x1bb61d08b5b08ca 0x1ce439f8735050a 0x1a5a142c65106c6) (w 0x1cec1428363826e 0x156c5cc428598a6 0x1d1414287330ca3 0xa16629873b0a16)) (q (w 0x40a37bc3a11619 0x1c64368805f026e 0x1cc237dc6830b3e 0x16bc53447018592) (w 0x1cfc39a8631166e 0xc5c3fd873102ea 0x16fc43d87550636 0x136c34186770cf6))))) (q (q (q (q (w 0x1b4402f84cb09aa 0x1c64629873b153e 0x156c1d08739050a 0x18c63778745056a) (w 0x1c1e2f5866711f9 0x1cc435686a702ea 0x1c3616082d90aa6 0x18c42a3852105f6)) (q (w 0x1c643a2855b056a 0x127c4954631850a 0xf0422a83dd1196 0x1d142ad863107f6) (w 0x1cea24fcc530e76 0x1bec37b4631906a 0x127c39980e50e32 0xa161428c530e76))) (q (q (w 0x2f6224fc21715d1 0xa1439e8745138a 0x1d14142873d0b0a 0x199c2a783f2850b) (w 0x1ab42f587190d4e 0x153e142862913fe 0xbfc1018ae903bd 0x157c37787190e1a)) (q (w 0x1cec0c686d10a46 0x12e40efc2851336 0x147c20281a28c53 0x266c39d855f0e7e) (w 0x11a0efc1df0c52 0xe0c3fe4047871e 0x10140d1873a871f 0x223a0d1c73f07fe)))) (q (q (q (w 0x59425484ab06e6 0x148c2138bb886e7 0x2a1a314c3a1050a 0x1c3614286fb8a46) (w 0x23c430cc619096d 0x1e0646b88c68ef3 0x2842362c2150d89 0x2a823c2c2cd059e)) (q (w 0x11e430f47d18e1a 0x30433a8b310c3f 0xf0453583dd1606 0xa1420e84270e72) (w 0x1ab438386a68ceb 0xe8455247078aa6 0x1cd422f84651316 0x148c38382cf059a))) (q (q (w 0x19d40ba87d1050a 0x1f5e0da873a8ceb 0xfcc3a182850cea 0x1cec0da82848ceb) (w 0x1f5a33ac7430cea 0xa1425c851d0a16 0x19d633a87190e86 0x4c2347c68f0f71)) (q (w 0x27fc14247b9822e 0xc6c0b98c408faf 0x16fc43d82370eaa 0x1f5c35686a70bd6) (w 0x133c5348b7b0b5e 0x1cfc39a8539099a 0x109c02f83a10a46 0x18a4232845f050a)))))) (q (q (q (q (q (w 0xb3c4c587ee82e7 0x1a4c3f387d7059a 0x18a422f846502e6 0xa142918735084e) (w 0x13920b9c7190742 0x314c39d44e5841a 0x1d0c33a83fb0c53 0x1ce421387ee8fbb)) (q (w 0x262c29183a10fba 0x1d0c14282cf0e6a 0x117c3e847dd859a 0x1f463a182850842) (w 0xfec39d8327069d 0x197424084270e72 0x2a2c35386ab10ea 0x1d0c142839908ca))) (q (q (w 0xd3c3e887dc869f 0x118c347434f8cea 0x1a3e14283fb0e76 0x1fd403d815f03c5) (w 0xa1c35b8b7d044e 0x14e429e85d90996 0x1a9435587d30cba 0x100c36881730fae)) (q (w 0x148c3778be50e76 0x19d43478739084e 0xfcc3a1834f050a 0x77c39e41738c52) (w 0x1af20efc74302e6 0x3142189c9b30626 0x249424442a38546 0xa8e23682a2869f)))) (q (q (q (w 0xfce02b80510add 0x21fa0ebc06903ad 0x1adc09c873d0656 0x5cc399841d0726) (w 0x5ce02681d70e7a 0x52e17b814b0261 0x75e19783291881 0x1ada33ac2c90f09)) (q (w 0x63436885ab093e 0x10f43a181df0e66 0x122c24787430c62 0xdb41d6448b8e7a) (w 0xf041fb448f88f6 0xc72318c50b07f6 0x139c3058539099a 0x14402b88bf0ad2))) (q (q (w 0x195c3e9887f067a 0x1f2442e865910f6 0xcac09b84890caa 0x182e3d888328ad3) (w 0xd4c22c83cb0ad1 0x10741c98735075a 0x122c23d853306da 0x77c3998743050a)) (q (w 0x10240b9810c8ad3 0x11ec1a984590192 0xa14299836d0916 0x5ce2b486d10e86) (w 0x5ce0b9848f0915 0x29bc1a9863108b1 0x15a61b683ad091f 0x1cc21b6c36d091d))))) (q (q (q (q (w 0x1f9c29180f70e16 0x1ccc14284890caa 0x122c1c9841d03be 0xd8c0b9873b0e86) (w 0x5cc39d81df0e66 0x11ec1d641738916 0x1c3a1a6c34d06a6 0x20e21b1c35308da)) (q (w 0xcf430883ed070a 0xd8c521873b062a 0x1cfc39a8743080a 0x133426784130726) (w 0x1ce40b9834d0e7a 0x11b43188742870b 0xe14192832b0e76 0xe1639c834d0e7a))) (q (q (w 0xd8c39d832b18c1 0x101452183150726 0xd3439e417382e6 0x1ce41c2874302e6) (w 0x21643f38bf482e7 0x5cc1428742869b 0xfdc19284b082e7 0x2721b1c3b509da)) (q (w 0x841e9409d8222 0x1202010c15b0636 0x27e2088c465072a 0x3346024385819a) (w 0xa8e23882a2872b 0x12c21d6c449181d 0x17ac333826709de 0xb2438586ad0d4e)))) (q (q (q (w 0xc9425c89b10e62 0x148c1e0800f0a9e 0x1dbc0ef85650e66 0x159415182850a66) (w 0xa1429981df0782 0x27c187400f8ede 0x1d0a151c6311662 0x4ac049400f801e)) (q (w 0xc3e304831c8257 0xcfe1a0835f067d 0x23ca042c085012d 0x87e10f8777134a) (w 0x3e00783fb0e85 0x29aa1afc321146d 0xf041fd8b030546 0xfb602e813a8547))) (q (q (w 0xc8a1fbc2c905d9 0x171a1bac03106ea 0x14f42348be706d2 0x2e3c54585530a76) (w 0x17542ef87e70d3e 0x140413a448b8a46 0x10dc1a28430891f 0x10c660f8724868b)) (q (w 0x1c9221bc0d10025 0x2fc21b468f81ee 0x1b6c02786dc817f 0x1c8c0278724886f) (w 0x1e3c02787988d7b 0x10e42228c5a8ddf 0xabc2ae86448873 0x96c11e8012888b))))))))) (q (q (q (q (q (q (q (q (w 0x1902322c26102d2 0x4540984641876e 0x1e162868abc8edf 0x39a3d8c55b153d) (w 0x15642f840e781d6 0x1f4606b8c2a8be3 0x5aa08cc2d50231 0x10fc4fe416b878e)) (q (w 0xd6e1d4835a8faf 0x952268c4bf09a1 0xe2c1b64255847e 0xe2e19384b486db) (w 0x2efa1b7c13906dd 0x285451144b5860a 0x130438187528fbb 0x2c43a247038986))) (q (q (w 0x3400947fb8dce 0x20d608b81131027 0x212629284150a79 0x223653483f30205) (w 0x144447cc9301fd 0x9e4133489f8206 0x3045a5427b84f6 0xab42af82fa9157)) (q (w 0x126c4dd835a917f 0x134426d48c3889e 0x233e57d87fc89a3 0x235e1d484710925) (w 0xc8446ecba10955 0x294437e48f382ca 0x7ac25b48f7826e 0x536237814c91fb)))) (q (q (q (w 0x1f2a48ac9150201 0x1e6c39787a90866 0x1d640a988288f97 0x12e42f68b991592) (w 0x202405883d3062a 0x18ec219807f0bbe 0xedc3d48afd0c86 0x1e443e586e70e5e)) (q (w 0xfa465847cb8f36 0x2e043ac43e98592 0x2c743f985cd07d2 0x80c0ce491d8f36) (w 0x101448e492b82a6 0x1f2e397847b0f96 0x1f2c28583ff1765 0x112415147cb8e5e))) (q (q (w 0x4cc10b83f6923b 0x24ce02e8ab69263 0x1d643cd87ff0f95 0x1c1a49ac0e501c6) (w 0x84c5cd494182ea 0x1f2c49a86e70592 0x1ffc4cd879a9293 0x25263e589490ed6)) (q (w 0x8440b682010d91 0x63c3b581fd0406 0x54c15682a50326 0x404052889d04b6) (w 0x2bf43e485950b6a 0x143438b82850472 0x1f2c02f89490eb2 0x1e6c1db89350dce))))) (q (q (q (q (w 0x63e202879107fe 0xffc3cd8b910f95 0x10143c889350dce 0x1fcc41b418f831e) (w 0x252455c875883fb 0xcfa100c18f075a 0x3dc3ac43ad9296 0x2b724a5c9490e2f)) (q (w 0x216c3dd49638472 0x20243e4867d0fca 0x23442cb85950b36 0x2ae44b187450ff6) (w 0x8043c8894b0f36 0x1b9c3e587830426 0x1d640c781fd126a 0x106a0c7c47b1292))) (q (q (w 0x4d436441fd822e 0x106e0c787ac8403 0x106e20d8c530f45 0x26ba2bfc4630afd) (w 0x31021c2c3850a0e 0xf541e883b90776 0x106c072879a8d93 0x170e1dc85c28e8b)) (q (w 0x11741a3877d0561 0x2672158c48308c2 0x2a2a241cc51066a 0x4dc50747839726) (w 0x1f2e0b884b28f77 0x1fee213800f0e71 0x2c8a42dc7ff0e61 0xac249ac28b046a)))) (q (q (q (w 0x5e44a4c65d1826 0x8245fd896f0c0a 0x25243024179826e 0xac41b886589293) (w 0x4dc49a879f0b96 0x77c399873102f2 0x5e639f8735050a 0x17f430084f31291)) (q (w 0x1cd439f813702f2 0x1cc40ef8733050a 0xfc32080b682f3 0xc08180ff007a) (w 0x1044a340038002 0x1f343e4826b04ce 0x6b42c980030b2a 0x15f43cf82ed0412))) (q (q (w 0x293c1334003926a 0xf62ca87cd0f92 0x1f343e4894704cd 0x217445a8236816f) (w 0xbb410485c50ade 0x1cd419580b70bfa 0xc01e8b73126a 0x1ccc14987310e7e)) (q (w 0xd1a01ec28503be 0x1f4c26683831092 0x304c4668b87016e 0xba427585fd0bfe) (w 0x1cfc001803d1646 0x77c39982850e6a 0x5cc2d540038e62 0xf2c20284490926)))))) (q (q (q (q (q (w 0x1c6201ec1df0e66 0x1f7a05bc85b138e 0x2dc39c803d08b6 0x1cf400181330d6e) (w 0x1ccc142873102f2 0x84c542400383be 0x77c3998b810e32 0xe2028003050a)) (q (w 0xc099803d0d6d 0xe0ef873316ee 0x119c0c88265185d 0xa4c34985b50c5a) (w 0x6fc1a685cd0516 0x25fc39a873f0656 0xa140ef87330426 0x1b44001805f0e72))) (q (q (w 0x1fc38c40b7831a 0x1cfc0018739016e 0x1c02001c18d0da2 0x12e40ef87331362) (w 0x2de00181a300ff 0x1f4c5fb8c0d0a75 0x119c4c584dd0cf2 0xb2c162897f0b9a)) (q (w 0x116c01e41738a46 0x5cc2e686b70e72 0x1b4439a873f15d2 0x2dc38c8213031a) (w 0xc0ef8733050a 0xc2a7873a8007 0x9201ec1df0e66 0xfcc010831b00ea)))) (q (q (q (w 0x16bc2b7858b06f2 0x172411b826506c6 0x20243e986670b8a 0x4cc0bd817d0bd6) (w 0xa4c35686a50d4e 0x27fc54287070516 0x1cd439f84730c72 0x1ce414285230a16)) (q (w 0x77c399807f001e 0x26c4398818d0da2 0x1cec1ff803d0972 0x5ac24140218006) (w 0x962d583ab0752 0xf4403ac3790b91 0x94249841d144a 0x20243e9866706c6))) (q (q (w 0x1c1c35286a702fa 0x1cd439f847313fe 0x1ce414285230a16 0x26c4398807f001e) (w 0x1cec1ff803d0972 0x8240c686d10006 0x8410b86b7041e 0x2f8a001c1df0e66)) (q (w 0xfcc2b987dd0452 0x2c2408180a900a2 0x195c303859f0fa6 0xa12007c8c70cc2) (w 0x86001873d0ff6 0x1a5a012c0a90ee5 0x77c399802111ee 0xc39e8c730e32))))) (q (q (q (q (w 0xd241a98458807b 0x2de3038a3c80ff 0xc39e803d0c51 0x1ccc2c38284807b) (w 0xcac001873d03be 0x100c39d84090e72 0x1c3445e4179807a 0x118c0ef8733026e)) (q (w 0x22320c6c0030e7a 0x167c32e8237073e 0x1c2c35686ab0bd6 0x1cd439f87310592) (w 0x148c0ef8733026e 0x68e001873d050a 0x4dc463801f001d 0x11741de8810801f))) (q (q (w 0x5e40c686d0803f 0x8a625c8240831b 0x1cc416481a31159 0x4dc29985230452) (w 0xc39e81790da2 0x1ce401081df0e66 0xf40c6873b07f6 0x17c5ce41a3850a)) (q (w 0x1b4409b81a30e32 0x1ccc001873d02f2 0x63439d802103be 0x1b241bc8c988347) (w 0x195414988090fce 0x4dc3dd88910cae 0xca419783a10a46 0xf401083fb0e72)))) (q (q (q (w 0x77c39980030e7a 0x68c39f8735050a 0x5e4368818d0e76 0x8639585b08007) (w 0xc1a01ec1e7096d 0x15e20bcc3f116e6 0x133c272418d858e 0x77e02b83428347)) (q (w 0x71e29d81c709b9 0x276a114c20314c1 0x90626d84e30392 0x1d0a142cc930ca5) (w 0x156c17d40038006 0xe1435142b1855e 0xc1e4808002858f 0x23921b1c2af0005))) (q (q (w 0x4b4008436586ca 0xb3413f412d82d6 0x98213fc52b046a 0x31da1b8c9d916de) (w 0x20ca1dec9a5043e 0x44436444598412 0x139616d89a48907 0x1ddc11287f50edd)) (q (w 0x13ce4da8550844b 0x4a1c2c1090709 0x106c3cd454f81b6 0x161e21383d08afb) (w 0x30606980c10025 0x2e2a0a3c0b1028d 0x61a2c5c6d910c6 0x11bc0fe418783f6))))))) (q (q (q (q (q (q (w 0x5ec2bb81f083f7 0x7c20fec2cf03da 0xb3c0f6817b1412 0x9ec0f58bc083db) (w 0x31da0f8c26904ce 0x4a2bbc18515da 0x1b9a07cc0f901e2 0x29fc36945938e8a)) (q (w 0xd5605683548b57 0x2e52314c8a107a9 0x31b451546418512 0x38c36d4653840a) (w 0x93405387f68d2f 0x1ade2758a9a8d47 0x1e4a368c18f0f45 0x23241f84701809e))) (q (q (w 0x1c6653381a68e1b 0x1532395c3ab0935 0x1acc0864731889e 0x1ade35b824c8d67) (w 0x316a399c40513d5 0xe2c31047358756 0x29aa1c5c0a707e6 0x2a444a9473988aa)) (q (w 0x4a181c05f0606 0x43456380dd00d2 0x13c136841a81bb 0xa040458af684db) (w 0xf041fd83dc8e77 0xc06a8a7887bb 0x248406980128e7b 0x259c29347398e72)))) (q (q (q (w 0x1cfe2af8b988a4f 0x1e223a1c9a30fd5 0xf0c31247018e02 0x1dbe12d80028c4b) (w 0x1eee0708abb0a9d 0x31c55d8ac7036d 0x2a7a0dbc40301be 0x6dc00147dd8aca)) (q (w 0x360068ade836f 0xf5e28383d70949 0x18c2252c0111025 0x10f425247fb88b6) (w 0x1292408c44d176e 0x26ec58d8015802a 0xeac24944a58e56 0x3e213800e8e57))) (q (q (w 0x20d40918077075d 0xe7c5e44123800e 0x1d7c0278760875f 0x1d8c1ff87609027) (w 0x216e4d680029093 0x155629186750aa9 0x1554232845f068d 0x227c1328539099e)) (q (w 0x167c40487d30fce 0x224433086570caa 0xe841318749141e 0x209a2aac4270a46) (w 0x299a33ac2f71392 0x1d240074827899a 0x44006400f84c6 0x14e45eb8552801b))))) (q (q (q (q (w 0x98c3a4869d0d56 0x28fc44740118a46 0x42446c2630e92 0x18b43f38853151e) (w 0x110c22b8014911f 0x1f8c45783429143 0x167408048ad80a2 0xa2446248af8bd2)) (q (w 0x10fc2288014916b 0x11463e788d0887f 0x98c3a4816f04d2 0x29fc3c3416f845e) (w 0x22f64928a0e8f9f 0x1bce37987b50bb1 0x148c1488bc50f89 0x218c57f47b58592))) (q (q (w 0x325c29d48c58a76 0xdcc5f948c9852a 0x1d2c18a876686e7 0x1ab435285df0fa6) (w 0x1124455474b8522 0x8ae164822a8ecf 0x189a28bc5590a2d 0xd2a313c0ef01ea)) (q (w 0xb0c0c6434b82ea 0xb0e285899c831b 0x1ad41d2891b09c5 0x1c7446c89c10406) (w 0x1b445f8832b0dd6 0x1c6a466c47b009e 0x1c6a466c8cd192a 0x157c38e8bf101c6)))) (q (q (q (w 0x11ec02786d1119a 0x24f42338838919b 0x1c742e688d30aa6 0x1ca438f855f1652) (w 0x13c3688523076e 0x1c7241cc7d308f6 0x1c6c27d87c70e16 0x1aac41c88370a36)) (q (w 0x148c1f7863b1166 0xc063810d009a 0x1b441db840b119a 0x1f1e195847b009e) (w 0x243c03b857704e9 0x244407981ff05ba 0x15de28686eb113a 0x18941f2884f13a5))) (q (q (w 0x15da41cc4050892 0x2c400185778472 0x1b3c05288390e46 0x23362e687249167) (w 0x7fa472c45b08e6 0x213c249886d0246 0xb2c1d9817291ef 0x1d2c2e685530dc6)) (q (w 0x23dc1ff85150e4a 0xc47d841d0856 0x157c38e87290e3e 0x11ec2ac86d10a46) (w 0x1c8c367857711ca 0x102c06e43b39072 0x2b3a1d9c3b301bb 0x1164271451581c2)))))) (q (q (q (q (q (w 0x175433b8967172a 0x17344c184690d26 0x3dc1c987250656 0x107421584230926) (w 0x1c8c14888fb11ca 0x7fc06880d30006 0x157c38e87290e3e 0x11ec2ac86d10a46)) (q (w 0x6fa22cc5150d9e 0x1c94148820302e6 0x124400187230136 0x344069802707fe) (w 0x1dc394871f08b2 0x22ca0b9c55f0e3a 0x3760b983b301ba 0x5ce3938c530d1d))) (q (q (w 0x15640b940dd81ba 0x4a206ec0dd0e5e 0x2240458af11022 0xd40158a310136) (w 0x140c0fd402b80ee 0x1af45a884ad09fa 0x49c06980350066 0x2e7c40888350246)) (q (w 0x1dc00383a90756 0xd613d829a8067 0x48e356866d17e9 0x216432e8c7f0905) (w 0x19e433b86811012 0x5ce39483a109b6 0x279a0fdc2ad0005 0x236435a89230406)))) (q (q (q (w 0x1b3c2af86eb1382 0x2e2213dc32b0f8e 0x11240a4429b8872 0x10140a684f90536) (w 0x157c13d8723132e 0x5344cd8724829b 0x9ee4388a8a829b 0xa5c19780b10d91)) (q (w 0x176410c81ab007a 0x19f432e853d1762 0x1aac40487d30cce 0x148c35286a70d52) (w 0x9ec2328aa5099e 0x1c6a01ec3a1084e 0xf44ff8b7b01ee 0x117c53385d30be6))) (q (q (w 0x133c266827b08ca 0x1c8c3678427154a 0xe8439283fb0806 0xb84394871f18a6) (w 0x310a01ec14d0e4e 0xb0439781ab8ab6 0xece01e82978aa6 0x98438d80a502e5)) (q (w 0x151c26584a111ce 0x142c2ad82af0a32 0x5343938c530e4a 0x72c5b585ee855f) (w 0x19f4127824d0966 0x18b431985df10b2 0xc05883d10c6e 0x139c274852b055e))))) (q (q (q (q (w 0x1ca41d984eb0a42 0xe8401e872f05c2 0x100c36783fb0e46 0x5343938c530e4a) (w 0x1a0c2cf889e8397 0x136c37a847f055f 0x14842658a3b0aa2 0x107415a85490a9a)) (q (w 0x156c394871f0396 0x1c8c1d0803d0e5e 0x1c9420186cf07f6 0x72e0a6872718a6) (w 0x1ad21d9c41d1629 0x132c1d985d91382 0x1aac33e865d09b6 0x100c36781cb0d52))) (q (q (w 0x1bac62983a10e4a 0x1cbc2ad814d0e4e 0x1334597403d807a 0x10e62d886d68397) (w 0x116605883a11179 0xee434d877d09c1 0x128621388c10a72 0x1df440483b90b0d)) (q (w 0x299c545827b0d4a 0x174410c84a1099a 0x2f442e585c90b06 0xb84394871f0a46) (w 0xa3414a80b1084e 0x12860a68727028e 0xb6457382550315 0xa1c250871b0a1a)))) (q (q (q (w 0x53439386eb028e 0xab4159418b8d6a 0x132c0b381e284ab 0x1a940bd87d304fa) (w 0x27fc38381c300f6 0x2b9c3bb82c10fea 0x534393842705c2 0xc29186eb055a)) (q (w 0x9f607a8ad48387 0x1c6c0e1823b04b6 0xab45f2872501ee 0x4d435a818b0006) (w 0x1c920c5c14d0e4e 0x53439380e517ca 0x62e0c581c38d9e 0x15aa11dc4590aa9))) (q (q (w 0x8ec562871b0406 0x256407286cf0742 0x109c39485231512 0x62e0c5814d0e4e) (w 0x534393814703f5 0x3944ac4147850e 0x62c0a381c28477 0x4432e839e828f)) (q (w 0x2f44232845f1066 0x4621385231512 0x46a0c5c45307b9 0xbf208dc131044a) (w 0xe8413d411f823e 0x22c08f822508b6 0x53439386eb0d6a 0x11042298c5b083a)))))))) (q (q (q (q (q (q (q (w 0x256208fc1470e46 0x4d413d86cf153e 0x4c60a68727074e 0x256208fc41d023e) (w 0xe4c13d845b0ad2 0x70e20e85330e4e 0x11044a8808b18b5 0x1fd43bb825b88a6)) (q (w 0x1ad40e1811f05aa 0x1c8c0a686eb0262 0x1b3a08fc41d028e 0xe9c09a827b0476) (w 0x1c92098c14d0e4e 0x96c1c9836d048a 0x110462d81310d6a 0x27fc355865d08a6))) (q (q (w 0x1bac16087f505e6 0x1c8c0a687270a66 0x47e08f841d028e 0x46a0e1cc530e49) (w 0x22c0e1836d08f2 0x11040988c5b0d6a 0x53439386eb08a6 0x10740a387230a66)) (q (w 0x187c151411b823e 0x1bac6298725023f 0x1c8c0a687270236 0xf740e14131828e) (w 0x1c8c0a687270262 0x248a08dc11b028e 0x1b3c0098ac50452 0x39407783a110fe)))) (q (q (q (w 0xf040258325008e 0x25641b686310a16 0x11045448c5b08b6 0x1c9c299841d08a6) (w 0x51c391811b0a46 0x1c92023c14d007a 0x534393813193c6 0x8a45de82a28453)) (q (w 0x11c39385230dd6 0x51c391814d0236 0x10fc4e983dc808f 0x51e07a87388237) (w 0x20243338c7f0d91 0x148414b86a50d4e 0x5cc15a84cb0a8e 0x1c8c0588729083a))) (q (q (w 0x1c9c3c2871b028e 0x156c4db8003029a 0x1cbc3d886cf007a 0x1f120b9c37d008e) (w 0x17940f8c82903e2 0xa5a114c22f100a 0x136c26585450a42 0x5cc114867b0d4e)) (q (w 0x1c8c1d082e10e52 0x1b3c3c2871b028e 0x156c4db80030f62 0x1c9c01e80470e5e) (w 0x117c5bc4173829a 0x196433d81110902 0x2b0c36442298742 0x199c1e88c7f09da))))) (q (q (q (q (w 0x134c1d982291032 0x2c4394871f06ba 0x1e1438d81470e46 0x26dc001814d0e4e) (w 0x1ec4367803d0ab6 0x316a0a3c0470e5e 0x2d820a3c14702e6 0x51c1a983c708ee)) (q (w 0x2a2201ec03d0a16 0x314c393414789d2 0xf601e8725029a 0xd7a0a6c32112f1) (w 0xf4396417381a6 0x15c05681008453 0x5ec0be80748477 0x256c4a7862280eb))) (q (q (w 0x96e1908622848b 0xa0d8c1b10005 0x1c7414880d581aa 0x1bb464f827a852f) (w 0x4dc37483a1084e 0xf438e87290e3e 0x1cbc1ae8723084e 0x11ec01e87dc855b)) (q (w 0xab615686cf0567 0xbbc0e282090cfd 0x15c02886070bbe 0x116c2438a750cc2) (w 0x1ca438f870f0742 0xd2401e871d026e 0xf0458f8297014a 0x1b3c06a803d07f6)))) (q (q (q (w 0xfec1e08b1f0566 0x1c72156c72f055a 0x1c6a16ac03d15b2 0x2a8c35a82d50aee) (w 0x1c9407d80d50006 0x1f241df817885ab 0xb5433086550b3e 0x4dc1ae8af90e52)) (q (w 0x2564392803d0e3a 0xf920bcc2ad0e5e 0x13e428e84a308a6 0x10246138b1f16d2) (w 0x35400181790d9e 0x2bf41da83e282f3 0x108400f42d588a6 0x3fc1c58102803f))) (q (q (w 0x7c16a86430b3e 0xd74394871f0656 0x7e01e871d026e 0x13c411881e90c15) (w 0x27442108a2105de 0x15ec3e48605049a 0x165c2ca859d1096 0x3fc081c1370522)) (q (w 0x1c7c09b801f014a 0xf438e835d0e52 0x114c18f83e4803f 0x7c36784090192) (w 0xab439781790e4a 0xab45688724803f 0x1c74397801f0e46 0x25644df401f807a)))))) (q (q (q (q (q (w 0x9b44048657026e 0x5e6392803d0e3a 0x15c20f4c0c70005 0x31c001826d8522) (w 0xf438e872f084e 0x32439140c7814a 0x9f400140c7818e 0x31c367872f14fe)) (q (w 0xa13ec03d0e3a 0x3dc56b871b0456 0xf438e813701ea 0x31c13e87230d9e) (w 0x10a42bd427d8e5e 0x1c7c06a85970206 0xa5c392871d0e52 0xf405281790e46))) (q (q (w 0x1c7409b80a501fe 0x31c367827d007a 0x39436740c78e5e 0xf438e8103826e) (w 0x1ca4007871a82f3 0x1b3c07b803d0e3a 0x9f6391872f0566 0xab620c847918b5)) (q (w 0xab459880ef04b5 0x9f453584c7003e 0x8f4001425b818e 0x9f6195870c847b) (w 0x102456382c70219 0x1c7437581370d9e 0x2eaa156c003007a 0xf7c27c83e504b2)))) (q (q (q (w 0x96c09842598006 0xe54018873a8263 0x1894311824518b6 0x102406d80e107ca) (w 0xab435a86cf048e 0x1c8c0988139026e 0xf438e841d084e 0xc639780c7003e)) (q (w 0x1c6c0188291167d 0x1acc397825b0e4a 0x4dc36780c70812 0xf438e81390d6a) (w 0xc55d8aaa8263 0x4e435a84090262 0xf438e81370d9e 0x4dc55486ce8263))) (q (q (w 0x2c82122c03d0e3a 0x74c14081af062a 0x247c4b080930726 0x36c122806900ee) (w 0x22c098872300fe 0x31c12d872508f6 0x1b3c09c86b50062 0x1fe01e871d026e)) (q (w 0x1c740718b0b0e35 0x1b3c3918725007a 0x24e01e871d026e 0x316c04984090c49) (w 0x1c7409b86cf00fe 0x96c063801f007a 0x1c944ac827c803f 0x7e12d8031003e))))) (q (q (q (q (w 0x1c2c018c0eb0e35 0x148c27186770fce 0xa03fc03d0e3a 0x286c2714093921a) (w 0x4c61d589c2818f 0x74e1b2839d0685 0x91631b869f11c1 0xa0aec15d0005)) (q (w 0xa7c001425d84ba 0x33e067800284fb 0xa12fc25f0005 0x91c06c426184c2) (w 0x346068800281b3 0xa05dc0bb0005 0x32c00140c38186 0x35e06b80028197))) (q (q (w 0xa0b0c1610005 0x58c00142398472 0x59e0b3800282c7 0xa0b4c1690005) (w 0x210400142818576 0xab612388fa853f 0xa159c9030005 0x227400142a5854a)) (q (w 0xb1e4e580028577 0xa16ac9df0005 0x26bc00142b98572 0xd7e4b6800285e7) (w 0xa1b6c9d90005 0x1bc4001438b93ba 0xece4858002872b 0xa1daca7b0005)))) (q (q (q (w 0x27c400143bf930a 0xade15b8002878f 0xa1f1cb0f0005 0x20f4001445995ba) (w 0x128e55d80028943 0xa263cc070005 0x91c63744e18d62 0x14564ba800289fb)) (q (w 0xa2a3c9bd0005 0x32bc00142a7854e 0x15a64db80028aab 0xa2b5c7d10005) (w 0x111400141d983b2 0x91e1238702888b 0xa05fc0bf0005 0x2b4c00145778c8a))) (q (q (w 0x176645f80028ba7 0xa158c2b10005 0xe14001437186e2 0x17963dd8002870b) (w 0xa1ebc3d70005 0x954001460b9152 0x9560fd82f68007 0x18aa30fc15504a5)) (q (w 0x52312c0f301da 0x1c82220c44108a6 0x13b425944539232 0x22bc134462b87a2) (w 0x150e05685428c8b 0x1df44c584290fdd 0x117c23285cb1066 0x1c1c5e88339059a))))))) (q (q (q (w 0x1e6c3c98523103e 0x1dc43ca855b0abe 0x1e6a358c15502ea 0xc0416082b513fe) (w 0x1ab44be820305fe 0x207c2f385eb0b76 0x6aa358c6b102ea 0x16d43e688a70582)) (q (w 0x6ae35881750a62 0x17142dd87110add 0x148c40f8bd10bce 0x29c0ba87710f2a) (w 0x1b6425e8543049e 0x8bc35881ab0f36 0x179c3348c7e8357 0x2f442e28a950ade))) (w 0x2b4053822f0a46 0x12f4125824f052a 0x16ee11787710f2a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,137451907014708),(2,1769950938648330244),(5,163),(6,981900731069595794),(7,37782843009596685596155929),(8,20771337609743357321448964674084503584),(9,9798992004),(10,14631420108),(11,8302025743299115630788),(15,1135044006570106920),(16,1319607471672926224),(18,17613995112392061941514234988108881924),(21,68009752086172245234425989),(22,8117486230121823289488),(23,990895283188695173),(24,968366289129488424),(25,68009973501131129594355752),(26,767560304968328317385627254828),(27,1121514519010779269),(28,76170886807767536089759877),(30,136902151045160),(35,1121502421362647080),(37,9076798002144061571207),(39,16979255381),(42,10330415394599735599109),(49,7895895594564756512854),(58,2150145887743171673261244556714005),(63,616559125525718791452147187752),(65,139104932864163),(66,936845489248239751),(73,103366375022644),(78,1022623705040790198749849878547),(80,869298093988085922),(81,20871430182),(90,2535563671855190409825249164050436),(91,1950127362490720288),(92,1008890439170834528),(93,84122639949876),(95,10000318516),(96,14295408774),(97,117107988783156),(99,1720577375982977071),(101,84122639835188),(103,117108257234996),(104,10000310324),(106,14295408692),(107,117107988668468),(108,7822104116319625445429),(110,77682671213039732348985384),(115,100615582679126),(124,14429905028),(129,7932856609763181789217),(133,93091826302137192954470420),(136,193520556802127),(140,1139516821147631763),(141,9335174017465445949646),(143,9187469458837174001826),(145,28991602750),(146,8302007727797671501972),(149,792718756300292232),(150,74357239914028594649202823),(152,8302016734450324480084),(160,3578974621465345032200),(161,972870438513442949),(162,77380587521268441283231957),(163,436900847076139040),(164,1153045214430691535),(165,67102504287605068179652753),(166,972895731307413637),(167,1441187618913198097),(168,10330469437794794242065),(172,1315075283132653572),(173,1315079681447600132),(174,95119098552372),(176,92919806599220),(177,11342749748),(179,11611185204),(180,11074052148),(181,9076811514592278274183),(183,17613995092584114950638344843007508484),(185,120960709206149),(188,9187446914992727982113),(191,262460819745340580137078677510),(192,136354543165644),(194,95668787273862),(195,105015575634054),(197,1121514519011107012),(198,14352044306644888641580),(199,138555177050236),(202,562985691240538137),(203,1072075721021279122924192833544),(204,34088551882793),(209,1657393387718156329),(211,14906410421716555046944),(212,762591013874160361819242381318),(213,6247598716748930789887573974392857),(214,1806001728584532012),(215,414379000178802756),(216,123709488275508),(218,8389402711),(219,9187446906749612204084),(221,1842030526073356337),(222,14020088513048997437500),(223,562985691710455856),(224,102266259734690),(225,117659019255848),(226,1387137825576951828),(227,14021182889409796472877),(229,99143871261569238558179398),(232,7895967656007152246870),(233,14021002745424701399048),(234,26297272838395678129823769),(235,3911115114326897762322),(236,70427898945374173921443892),(237,37782326446705681499455508),(238,1153060609606770876),(239,1477224662806241285),(240,11806353092076122742801),(244,10268876852),(246,15681453008138768105519),(247,210030746386470),(248,51513832125864584202741948334274396185),(249,100067437764742),(250,1153060607593504956),(253,12953559092),(254,15681344921747711213615),(255,100616589312040),(256,9297807599672186118169),(258,1441187618040913952),(271,8117436684477937098892),(274,8191223660772775305358),(276,12953387048),(277,562985691240636448),(283,170428463505427),(284,12282388532),(285,153935184863237),(286,12013690932),(288,911155908400026984057489653776),(290,15938549880221713530900),(291,1878101107352944693),(296,15385147558008749203492),(298,106115624206388),(299,68724174864422),(300,9187469459386929414196),(301,9298280527665604337704),(302,97867541938228),(303,846774597487591476),(304,103365100077108),(306,1711554783766814797),(310,4612100396326712680468),(311,6510272597),(312,436884902143983648),(313,6715412059134997479449),(315,51681409032233),(317,563003286044246096),(318,106115557187636),(319,1878034033922203674),(320,16980090932),(321,9113741029887247163540),(322,12949997181997993336838),(331,64382384200889967424544808),(333,557138912105542943020330319912),(335,1153060609606778932),(336,140750441750690),(337,9187478468785342161058),(338,103915527094324),(339,1139538260416069684),(340,139100905914530),(341,1771072098454196133896),(342,475419754582110236312508629017),(343,15091098527290586562585),(344,1139547607875960884),(345,864795043981426740),(347,12282339380),(348,1153060604707446836),(349,100616321007668),(351,1711436586065559629),(353,9187491979034535583942),(355,103363288014900),(361,869299743725289634),(362,968391031027605556),(366,105015642783906),(376,15384967400829514850329),(377,972875386315644980),(380,1153027620096827559),(385,4990007617582793082260203461935129),(387,869298643609600052),(388,32039670540121858879045636),(390,170427993727017),(391,1787975236655292420),(392,932341889620869256),(393,1153027619761176721),(398,1459212463857246212),(401,116561924366468),(406,1477234008789426183),(409,27716673543),(410,13826056326),(412,20871626790),(415,12102523324816919953412),(418,1567320846489067604),(419,15053020595190753755202),(421,1333101227520892964),(422,27716534334),(423,3579082725447983898644),(424,932334193106534532),(426,2150158270771006118239077379776518),(427,436884902143926304),(428,247725469443760135),(429,76472860107361394892087380),(431,97866468073524),(433,139101174472756),(434,1711436586065436741),(435,12544276913065118244884),(438,124807187562548),(439,3579082717203525869585),(440,8560266648430977515572),(441,9298203972522206658729),(442,14228693133),(443,10268737590),(444,14942245541958624911366),(447,13209454077727453339680),(450,959350842464444468),(451,15680155845003858984974),(452,14027382918),(453,124805576818740),(454,47832447205417),(455,262472306053458114634186285122),(458,77380587377136756774281268),(461,12987985061900783452168),(463,1585320400853245984),(470,812114055796262785337379569668),(471,479135186863242093145582478421381026463748),(472,15034097808),(473,77380587498732847335899188),(474,9445687834968802623504),(478,66498041373286456242569352),(479,1153027618351751220),(483,1121500773101920308),(484,68726725263408),(491,8744716073670656098356),(494,1121517267924459716),(497,103365435621428),(500,52232641323063),(501,28522061872),(502,10625612839375056601097),(505,1787965337627672585),(507,1441187618577842208),(525,16912449623),(535,262472305979671137239970709570),(536,89468406614598127376973832),(537,1157518020081016917),(539,1139528367697231896),(540,1000348642166891808214816595972),(543,139103053717710),(544,14832804046),(546,1139534413736198196),(549,9445849982156702089420),(552,1400666216913510425),(553,3578974612668178137096),(556,11946467380),(577,871612550262721600382352654342),(581,765084727121329560131620798508),(583,1130538759152394406),(591,47833118089233),(592,990910129816936500),(593,972861641883426868),(594,9445746396616225120401),(602,51177002013390943920313896783812116486),(606,1387177408666705956),(610,1013430876867567824),(611,135802303840308),(612,1261054626585796616),(616,111225750557405919565955116),(619,1004422578101199045),(623,1261061224729354257),(624,100615582687284),(626,106115691421858),(633,210030746648646),(638,8264825944947502260245),(644,9445872513348508590249),(650,1112516665537757236),(651,9335174032859749687512),(659,517249969381982002508687944186045084901422),(664,1333095729023189017),(673,11363433067675876794373),(675,139099228020788),(679,10268754052),(682,1153058408032968756),(692,9445872513348709916724),(693,127557644099636),(694,124522495528939918125498373),(695,1787965337157812228),(696,4612100396326377136148),(697,1823994134176776196),(698,1842008532686258180),(699,103364026220596),(700,1751958533056086060),(701,15385147558008749203476),(702,16913186940),(703,53332152868905),(704,153933775577095),(705,1769972931565568044),(706,139104932864215),(707,12544348973407935283220),(709,37783433282871452972195881),(711,1261043631469527057),(712,1396146124611772457),(713,16912449560),(716,3449113),(718,3514649),(719,3547417),(721,3318043),(723,3318049),(724,3350817),(725,450656118093146690296769593397),(726,3219749),(727,3252517),(729,3252519),(732,3449129),(733,762635746343216990234175897625),(734,9445746397716005118097),(735,3547433),(736,14499618272979467206722),(737,307041169819187839500506767426),(738,1783483730447679532),(739,14942340130748496445506),(740,1819512527466643500),(741,1842030525603495980),(742,770135),(745,117109934825524),(747,66801010639396920578080901),(748,1121520015226945588),(751,3547445),(752,1400645875143065608),(754,118757524643892),(757,3547447),(758,140754199961769),(759,37480611406061045989883948),(760,1139547610023633084),(762,3350845),(763,32038895686787773938122796),(765,238048428613685),(771,3547457),(772,3252549),(773,106114818875444),(774,3318109),(778,22079701072),(779,3481929),(780,22079389734),(781,972870439318790277),(782,548888),(783,11363464594522804396052),(784,14610298737421724516418),(785,756685010740740136),(786,117660026175574),(787,118210385969216),(788,1481734860644581396),(789,13209400031232584368148),(791,15385147558010427047996),(792,1121518367436087494),(794,140754468479159),(796,562985691576197168),(798,68723637936181),(800,11363577191111498047513),(802,2029367048981818015752),(803,105563385004096),(804,262472608284849956900372332588),(808,1139547611432755369),(809,122113314174702018944639008),(814,3514721),(815,1008886589873487968),(817,315278364946776089),(819,3449191),(820,3481959),(823,37480722203630075017445420),(824,37480722203628425615786028),(826,75564985024914070546227362),(830,3481969),(831,51177427936563469212387987540404125700),(834,1860053722890649650),(835,51177427936563469212387987541813526534),(836,136354073264332),(837,75263897376226624918454357),(838,83572548050968),(839,100616588935208),(840,16644251780),(842,25569361968),(843,116560514154520),(848,3137905),(849,6247145584145743035067464222449670),(859,940927521757171778295085572116),(862,1139528367697362984),(866,1333088032240377873),(868,102762605791365006471888902),(869,15053034108739421585474),(870,1335320),(872,138555176222816),(875,762659318920820336917485920260),(876,11363757328498919055401),(881,25636118587),(884,563000535318634528),(886,262472608174210024855231250464),(887,139104865665236),(889,3579082704007037354001),(890,123314344747336099095494722),(891,202316649603113),(892,83572547723273),(893,23690453086),(894,1585320401322909721),(895,118210385412150),(896,1139533865390080096),(899,67074370494502),(900,360314360616394760),(901,210014908719159),(906,170427993702441),(907,138552894521398),(908,6490633545776819385620021253677088),(912,180326417072136),(917,8302034753247350726801),(920,1153060608667295932),(921,1121520016569147575),(922,68010121075104611535298600),(923,3579082725450399875080),(926,117110941712436),(927,1121531562246545577),(928,227055459819561),(929,76472675419210187101315158),(930,16912687228),(932,1491011),(938,1477224662806372377),(942,633901772789642017670159417489),(947,123709555384467),(951,103366039601204),(953,262463237744544753136515039236),(956,436887649513685017),(957,436899197338763296),(958,15053020599039849799746),(960,3579082704007507157012),(961,7748189985644503742582932820574252),(962,1139547609419489463),(966,2535571103424878000936832075292727),(971,1441187619047702573),(975,1441220604597878829),(979,202316515500080),(981,999903582626201745),(983,304565289076457720656460890156),(985,1139548160517644476),(986,4612068860133533720601),(987,1544773159256252454),(988,122060489080974),(990,11207893074),(991,114860497212369227316109380),(992,210013029818430),(993,11363577188362316300313),(994,11363577188362450542617),(995,75263934062532691300622376),(996,3383639),(997,196819158425641),(998,3383607),(999,529902414494705247877689942041),(1001,3416445),(1002,563003284903133216),(1003,9445872504552818409685),(1004,170432557203511),(1005,391858251249369095),(1006,9298280532616561557657),(1007,563001636306821175),(1008,1130524467246309524),(1009,170428463505461),(1010,1531274456680013844),(1011,3383679),(1012,3137917),(1013,10268737622),(1014,3121521),(1015,563017030879117392),(1016,1157564209166024768),(1017,1157562001754161216),(1018,106115691282594),(1019,6247145584145743035067464222392326),(1020,50583374045204),(1021,1121514519011049567),(1022,262472306053458114634320543810),(1023,5838921769),(1024,3137889),(1025,549492487162036256),(1027,196818420293673),(1028,3416405),(1029,29319919527918515348176916),(1030,436900847076171858),(1031,128105990062120),(1032,15101305038),(1033,1139528367697559616),(1034,292764215905984532),(1035,423374102792126511),(1037,1117016417277452433),(1038,4612077878329515450423),(1039,170427993727014),(1040,2629943),(1041,2398324455052759318560),(1042,911161349636243510750699978796),(1043,122408351412950271336898626),(1044,11363577185613537116185),(1045,14905446628856175190060),(1046,1153060607593136290),(1047,3023207),(1048,684626311486185496),(1049,262470492037476332793191841836),(1051,140754200232119),(1053,1661864000788856880),(1055,123155570753590),(1057,1441187618913329184),(1058,84122639433780),(1059,1139529467276443801),(1060,9187455935386055524416),(1061,3416373),(1062,29319845709414273399390228),(1063,1013430876934627473),(1064,24696717357),(1065,3514709),(1066,9297843613625530097688),(1067,3578983638011253956633),(1068,3383655),(1069,16980287540),(1070,22951944211),(1071,562985691240636464),(1072,1153060607928680610),(1073,3121461),(1074,1391681012522254396),(1075,37783433282875301464145940),(1076,792713258540793989),(1077,1396151622304153638),(1078,1013431976446238865),(1079,118757524570245),(1081,102770058275970783923052564),(1082,3449175),(1083,153933305774087),(1084,549490837424848966),(1085,3449161),(1086,3579091739247529984008),(1088,3579091732649788833800),(1089,3137847),(1090,4501428926438655279142),(1091,3023159),(1092,16980336855),(1093,3023129),(1094,123622995615113318110593049),(1095,12581242458806910828599),(1096,37783433305410893599178784),(1097,19931988016),(1098,1661854653530554404),(1099,9335047913926496157736),(1100,1387141674270367780),(1101,11990861078954968186946),(1104,16980353230),(1105,1116998822943662096),(1106,1139538264241840292),(1109,120960776315027),(1110,24181025428740025016852487),(1112,486442092378849312),(1114,19647332230744382502076436),(1115,1396151622304178214),(1116,436900846270545952),(1117,208915598639164),(1121,77380587521266242058068052),(1122,37783433354932895636430868),(1123,193520556802080),(1124,114859316620756203868667949),(1125,1153058409375523029),(1126,117659019231272),(1127,56494339993990114379708428226505752596),(1128,1261054628465025049),(1129,1711436586065338413),(1130,3514697),(1131,8302025743849005637777),(1132,140750441808034),(1133,3579091711206292094993),(1134,8560280159230396498068),(1135,3023169),(1137,4612100396326712680473),(1138,123710024777768),(1140,1950085029682266120),(1141,51681207705638),(1142,1720481173145075761),(1143,180326417088520),(1144,1477234008789426201),(1145,8560280159228584427653),(1146,5839167526),(1148,28991684656),(1150,196817279508527),(1151,1477228511097069593),(1154,1711436584052219964),(1155,1139534415213011077),(1156,3984933619668022067232),(1161,11363577184513824161817),(1162,180871340654600),(1163,8707709976289488437393),(1166,9187491980683735900322),(1171,29319845686869884097691656),(1172,1044959372592316565),(1173,1044928033422975013),(1174,2287643984012358393864),(1175,1387141674538803220),(1176,1441187618577653777),(1177,47831977369617),(1179,3210102802481504731174),(1180,3579091711206761898004),(1181,745559),(1182,5839118344),(1183,2629913),(1184,67074370494505),(1185,972894631594008597),(1186,1044959372659425413),(1190,136904768676053),(1191,120960574783635),(1193,360326455244300296),(1194,990910679572709509),(1195,1261030437799796756),(1197,990909028627521669),(1198,53332622893088),(1199,136904768675993),(1202,1013395138041413765),(1203,1711436586065240109),(1204,47833118023688),(1208,812155164624347527336851349525),(1209,1121531562716569753),(1211,1661854653530554376),(1214,1333091880732508185),(1215,5839118384),(1216,24025653318),(1217,27716673606),(1219,24696946765),(1220,7181361200),(1221,37782953658532082238308398),(1222,1531277205727518788),(1223,180324604715016),(1224,53332622688304),(1225,68725785624624),(1226,3137895),(1227,1153058410315129045),(1228,187472101801992),(1229,136904298913985),(1231,136353871749252),(1232,2951794321361308123144),(1234,106115557081250),(1235,3210116308882340356121),(1236,59380204961830),(1237,309517049565613613484863782953),(1240,136904768684215),(1241,1153027619761291426),(1244,1153045214162247888),(1248,140750441693329),(1250,139104932864213),(1254,9335043388884110295188),(1259,563009333223882800),(1266,202865264607240),(1267,38486128336904),(1268,2535563671855448907461402672087084),(1270,954842291477291049),(1271,1153027619291496610),(1273,139103321989303),(1274,9335065929974743187604),(1277,1112507869511753861),(1279,25636610110),(1280,138004548583588),(1281,139103321989282),(1282,136354408882380),(1285,792728651904958600),(1286,3137817),(1289,1153027620096835647),(1290,208915598762076),(1291,1711436584052031547),(1292,16644759684),(1293,210014908588079),(1298,1711436584052072507),(1299,10330559509787811454981),(1300,47834460569655),(1302,24025776215),(1305,92368640942129),(1306,210013029621815),(1308,1477224662940590105),(1309,210014908981327),(1312,990910129816248341),(1314,210013365477455),(1317,1720442134375030846),(1318,25636094011),(1319,22951944243),(1320,194066554028057),(1321,136349105725449),(1323,3579091732649654616072),(1324,229256563753020),(1326,139104865722574),(1329,819747495520755752),(1330,1616826354777866278),(1331,14942340134597927993410),(1332,14610298741271156064322),(1333,1121517267924459668),(1335,123159329734855),(1336,139101174259764),(1337,9335174032858474356889),(1338,29319919473846178935898120),(1339,9297978721614351212598),(1344,29319919527918515347783700),(1345,27716960318),(1346,562985691710357536),(1349,25636610142),(1350,936845491261546636),(1351,25636069431),(1354,51509734935509093791509123785356886020),(1355,655427),(1357,14020088513050138124341),(1359,140754200223897),(1361,1585320401456799761),(1362,68726725247056),(1363,8560108998253152895110),(1367,9335065929974743072916),(1369,9445746396616023728281),(1370,28521922608),(1371,47831977173000),(1375,27716730967),(1376,124255820685381),(1377,24025776207),(1378,436899746758918176),(1379,118757524668551),(1381,1153058409375506585),(1382,10846928735012546469897),(1392,28523208784),(1393,25703579728),(1394,67077457821776),(1395,7121298999747663904913),(1396,47831977238545),(1399,5839126536),(1401,3137865),(1402,9445872497404247769250),(1406,22951944274),(1407,1387141674270367764),(1408,9187491980684071469249),(1409,990910679573217413),(1411,307041169708493863709275947074),(1413,436896998315532343),(1414,202315508752425),(1416,1013431976714764369),(1417,9076798003793396162695),(1419,1950091627557437460),(1420,24696938576),(1422,140754200232105),(1423,972894631594926228),(1427,1121523865665151129),(1429,563001635836862481),(1430,140750440882225),(1432,1121518367436087431),(1433,136904768684247),(1434,1315075283132653589),(1436,2932803),(1437,1616828004045307942),(1438,15089733919008555704326),(1441,1387190602873348146),(1442,139102651064473),(1443,1315111018065862660),(1444,1153060607593439420),(1446,1747425245675167748),(1448,138554371571901),(1449,180326148710470),(1450,170428664832050),(1451,170428664832053),(1452,24696594449),(1453,436900846270660640),(1454,1121517267924459673),(1455,123155571048544),(1457,1139548160517742780),(1458,1153058410315030681),(1462,210013231112254),(1464,140750441865392),(1466,1013422626436186257),(1467,1826903),(1468,111225750602444116205338690),(1469,262470492037476332793527459884),(1471,24696938593),(1473,15385147560759206117436),(1476,8117549295912521187534),(1478,14020088513049064382509),(1479,25636331607),(1480,391859900382519321),(1481,262472003526792244406432153644),(1483,1121520012542247048),(1484,140754200477865),(1487,1013429776952729733),(1488,1022438075987951764),(1489,119311306506264),(1491,1121515609998917656),(1492,12876304794493026664514),(1494,7181353014),(1495,1121520015226773657),(1496,24696856624),(1497,136905708208297),(1498,136903627448473),(1501,196819158351879),(1505,7707625171273014369665196663193646),(1507,1008926177124515936),(1509,4611965274593325129748),(1511,227069955334182),(1512,67073900716079),(1513,12986944728737795022865),(1514,1932092074602209300),(1517,14021182889409796472909),(1520,180326282944580),(1523,1819512527936544812),(1524,53332152950809),(1525,24025686067),(1526,139103322087617),(1527,180325746081860),(1528,68723839262773),(1531,15385147574503235821645),(1532,1661872247662780441),(1534,633899656173320000190058741935),(1535,120958896783493),(1536,15089914069593136472110),(1537,1319612968828518444),(1540,1333091880732491801),(1541,1139534415212847257),(1542,2535563672459985595237813312790574),(1543,120960776315013),(1544,24025980966),(1547,1531274456545263621),(1548,14647097636781151133702),(1549,76473708738658527365038268),(1550,14094452012776959737950),(1552,1711473419906539573),(1553,633900261816965561004399460437),(1554,56494705102122083274512523221138948116),(1556,1441205211435089937),(1558,999917878962077875),(1560,1333091880732368901),(1561,11363487112520941248532),(1562,10920963408737201324040),(1564,37480611406062145702838309),(1565,1783483730447704105),(1566,1639378441399410732),(1567,119688268305299409180672066),(1568,32039855016569794759639046),(1573,196817279442985),(1574,1139528367697477686),(1577,794711),(1578,1580821747216007212),(1579,1121520015226888345),(1580,28522151984),(1581,981897982156013608),(1582,1153027619761234082),(1583,562985691710455849),(1585,6715299436706505596949),(1586,1153027620231037090),(1587,7231862348606625349765),(1590,14905446628856040955950),(1592,11806208974137992618001),(1594,269902968640626434002379194434),(1596,95669055668379),(1597,9335043388883439091857),(1598,1747420847360221188),(1599,24025423879),(1600,1531274456545263635),(1601,1477227411719389189),(1603,1153027620096778402),(1605,1153060605781156002),(1606,1139534413736255650),(1607,123157584314464),(1609,15089819494548301324294),(1613,122115602804986445734354997),(1617,16644497540),(1621,1139547610023706840),(1624,47834259243063),(1627,3023157),(1629,9298203972522743595172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610775 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c2ad85090f0d 0x1c9441485bb0a13 0x1f3440f45bb8356 0x5d40d586b18baa) (w 0x2dec456856e8357 0x1334267845f14d2 0x11043f7827b06fa 0xf7c1d08315083a)) (q (w 0x157c289879307c2 0x1c9428485230542 0x1dc438287950356 0x29c05680a509f2) (w 0x2ec2220c0b10f0e 0x177c33e85bb1256 0x1c1c35686a902da 0x148c0d5872513fe))) (q (q (w 0x13ec27a86748a13 0x17245338a8a8b77 0x175426684cf0fce 0x16ec1438aff118a) (w 0x2f4428482c1059a 0x14443cd87930a46 0x1c94150855b0abe 0x1c143ca84410356)) (q (w 0x2a3c32444418ee2 0x299c13d45099516 0x1a8c14685370b92 0x133428486ad0bbe) (w 0x31fc27184db0392 0xe8411786690cfa 0xafa2ddc52317a2 0x1aa44b385090852)))) (q (q (q (w 0x148c5e885bb0d36 0x2e643c9855b0f36 0x1e540d587250e7e 0x208a15fc4410ee2) (w 0x1c62220c17b0412 0x27143cd45098c0e 0x16ee3cc876117e2 0x21644298ac31849)) (q (w 0xa1c3e285d50bba 0x139c27485290a92 0xd0a324c0b10a42 0x741ea83d30b86) (w 0x20a40d484b5152a 0x177c404887b046e 0x1a9c0ba817d0bd6 0x154c38386ad0d4a))) (q (q (w 0x113c41681e50c92 0x16ec3c380b1102a 0x8bc3b887050f2a 0x1d845f8879b0592) (w 0x1e4c3cc85590f26 0x6a63b08bf10f36 0x2b402b831908a5 0x8dc5478a951066)) (q (w 0x119411787cd0fce 0xc661d08b5b08be 0x136c1e9cc010d95 0x195433b82e90dfa) (w 0x83c23283190bfa 0x4dc220827116b6 0xc6611783a10592 0x2d6c17483d30911))))) (q (q (q (q (w 0x1fac045886887a7 0xb945a187431142 0xf4a037c06f0406 0x1c940378b5b08ca) (w 0x2c3426d86c10412 0x195433b8c291762 0x1dc43ca85fd0baa 0x315c3cc406f8742)) (q (w 0x99446743d38f26 0x110633c88090fa6 0x12aa229c5e104d1 0x101c09244b58716) (w 0x133c6018b46824b 0x170e3a086548b77 0x1ada2f0c0cd12a9 0x14f2324c84b0fa6))) (q (q (w 0x13c20d4675885e 0x1a8e27d825c8837 0x282a359c3290d91 0x6ce0d986c71146) (w 0x1ade425880910e5 0xd2378c1551869 0x181c2f582e916ae 0xa425640358592)) (q (w 0xe843f7810d0996 0x1e6c2af85230f26 0x140c3cc8a7316ca 0xc8420e83e109f2) (w 0x17863b087eb0bc2 0x972381c6a30a35 0x1f3445b886b045a 0x1d3c0ba81910b6a)))) (q (q (q (w 0x1c94026821101c6 0x8bc10a84528423 0x157c3a7870302ea 0x1b04108876107a6) (w 0xa403680630e4a 0x1e4c205804d004e 0x1cc43cd40098012 0x2e5a031c2870522)) (q (w 0x1fac23d8009018a 0x2cec60840098f32 0x5d4164870709d6 0x1c1c3348c108423) (w 0xf4e16488b70bce 0x114e0ba82c90e0d 0x1c3629980090ac9 0x2d9456582830e05))) (q (q (w 0x155407d8ba3019e 0x1d843cc870d17e2 0x22640c68c7c8507 0x155605985df0bf6) (w 0x151a376c2c90dd9 0x1f343f1470382c6 0x1e4c11782c900de 0x2d5a037c7030012)) (q (w 0x1bc3b047038f9a 0x1d3a037c2830f36 0x1e62037c06f01c6 0x265463f42839766) (w 0x2dec364870d93fe 0x133422f8465111e 0xe84552827b099e 0x2941418ba7084e)))))) (q (q (q (q (q (w 0x1e4c07d87710f2a 0x38c3a787990012 0xa1c3f183e28507 0x1a942f587d30a7a) (w 0x11945bd89ff0d5a 0x9ec26784cd08be 0xe842138523154a 0x1dc43ca8bb3174e)) (q (w 0x1d3c004879301f6 0xa0e141879901c6 0x1bc14186510f35 0x156c64542838f32) (w 0x19463cc870500de 0x27fc1438b830d49 0x129c5bd8c87062a 0x132c267845f08ca))) (q (q (w 0x109c1ae87ef04f6 0x2c745658ba706e6 0x1c143ca83a10972 0x13dc03780fb0ee2) (w 0x1e6c291850d0e9e 0xa0c00487930ca2 0x186c553406f8f32 0x36c3f580e103a2)) (q (w 0x1bc28885130a1a 0xf4a037c2830f32 0x38c3a781d182ea 0x962141c06f0e4a) (w 0x109c4228787174e 0x243c980fb083a 0x1c543a7435d8f32 0xdce392822d0472)))) (q (q (q (w 0x9a4143882103c1 0x128c11685770d82 0xa0c00382f30196 0x1c940ba80090f26) (w 0x7863a787eb00de 0x10c42df86831761 0x243c98213009a 0x1bc3a7872502ea)) (q (w 0x1b0418a8c6685e7 0xa1c2f1836f0c5e 0xd7c0b4857706e6 0x7a417987eb000e) (w 0x1e6407d81e1174e 0x243c9806f0e4a 0x1384003c28306ba 0x1e00380e70506))) (q (q (w 0x39e14081e90edd 0xd2c2da87cd10d5 0x151c0738153045a 0x5d4003879b0506) (w 0x1bc071874f0e4a 0x1d8438288d8800f 0x17447440e7800e 0x27045d886c10d06)) (q (w 0x1d8400487930e0a 0x1bc3928175000e 0x1782073c0e70406 0x3ec3c38ba70192) (w 0x420f0c799000e 0x169c07d808d0276 0x784213858b0b92 0x8bc00487930ee2))))) (q (q (q (q (w 0x2f443928199059a 0x1bc2ad879b0a46 0x1c3b0879901ce 0x209c4eb40118f2a) (w 0x1b0410a83a71326 0x109c2c585c90022 0x6645e882cd03c2 0x39c2ad879b0a46)) (q (w 0x1e4c3b88795045e 0x1c9400387610012 0x1faa004c79900de 0x7ec0f4826102d2) (w 0x1d3c00480070ec2 0x7a4086400781c6 0x13bc3e5867e8013 0x94c126815502ae))) (q (q (w 0x1be10384e28023 0x32073c2010dcd 0xdac1ef83c50786 0xfc2ba400d87ca) (w 0x8061d18bd283c3 0xa0e22a82b512b5 0x11dc23c88971711 0xbce39683fb0782)) (q (w 0x1bac17984550545 0xe845ad42f38e5a 0x1c9c375891c86bb 0xdae179872d04b6) (w 0xdac238846d0535 0x96c39383fb0782 0x259a12dc72d05e6 0x148c2ef848b0d3e)))) (q (q (q (w 0xbce22482588537 0x112439680d504b1 0x136a12cc72d080a 0x14ec34d867d1622) (w 0x2e3c23482cb1316 0x1c7c2a886e30aa6 0x96c392803d0e3a 0x11243968523080a)) (q (w 0x294006849286d7 0x13bc35a824d109e 0x199c33e8a2d16b2 0x11241b586a70d52) (w 0x1c7c39482590536 0x96c392803d0e3a 0xbca006c72d080a 0x1c7400682970522))) (q (q (w 0x363968405007a 0x63c2ac84470929 0x363968405001a 0x34393825b0385) (w 0x3612d872516ee 0xc60db8bf10061 0x316c07a83890585 0x235c239886d0926)) (q (w 0x1c9439686b507fe 0x1aa433e85cd16b2 0x1f4c45d84270e4e 0x343918a8b0d4a) (w 0x7a456385768387 0x15c2b642598816 0x221440b8a9500ea 0x8e438d8a63046e))))))) (q (q (q (q (q (q (w 0x9843b78153045a 0x34391871f0e52 0x17ac3f3812900e6 0x1a943e988d30d5a) (w 0x964367828b0a46 0x1c9c0e182870522 0x1c743968533003e 0x239439542599516)) (q (w 0x142c46b816b18b6 0x17345ac87250d6a 0x1aa433e8259017e 0x7c39381c30522) (w 0x2a2c38e872d0a66 0x9661ff88cc8387 0x1cb400f87270386 0x11c39641c38a66))) (q (q (w 0x3dc53140478386 0x96e39285570387 0x83c12581cd09b9 0x106c12d41cd851e) (w 0x1a3a125c00d0e46 0x96e00687230836 0xd7214bc04102fd 0xd7639382f3826e)) (q (w 0xb9a12dc04704b5 0xdae10784dd039e 0x30f43398c01036d 0x2ec417284d9090a) (w 0x15643938c290d6a 0x1c9439484cb0a9a 0x1cbc00687230836 0x126a172c28706d6)))) (q (q (q (w 0xe4c1d087270ab2 0x100c39782e509b6 0x34391841b0e4a 0x6dc2aa8afe85cb) (w 0x1b3c17282e71466 0x1c8c20d87250e52 0x181c1b585df001a 0x156412c84a485cb)) (q (w 0x5ec17289310d6a 0x1aac32e8a6311d6 0x1c9439686a90cfa 0x1ab4303825b0e36) (w 0x1cbc114871d0496 0x11c00687230836 0x23ac0bd82e506ba 0x197412d871b14c6))) (q (q (w 0x1ab435486ab0cfa 0x8a438e872d0496 0x1f0c1404047808e 0x154460e84eb050e) (w 0x8a6114871c8497 0x1cb212cc0b10b1d 0x96e00687230f8e 0xb9603b80d10251)) (q (w 0x1bb2173c39709b5 0x1ca42e586f502f2 0x1c7400687230e3e 0x20ec5d8435d807a) (w 0x1c741ae820f039e 0x1f6438541cf807a 0x1a0c33b85eb0fce 0x1c7453181cf09b6))))) (q (q (q (q (w 0xe8438d872d007a 0xd760bc839e839f 0x11940e7c0f7039d 0xb0c0b5833486df) (w 0xd320b5c50b07fe 0x1cac35a42c38386 0x316c161867716b2 0x116c1be838302d6)) (q (w 0xb0e01e871d07fe 0x104c24988d70e69 0x1c9c1f3845b08d6 0x1ad40e485830c9a) (w 0x1ca45ac84e309b6 0xf438e872707fe 0x1cbc2ac84948393 0x70c33b87e713fe))) (q (q (w 0x70e01e871d07fe 0xb0c0e18b110391 0xdbc393872d07fe 0x316a0e4c04708b6) (w 0x124c1d583a902d6 0xffc38e8b590d6a 0x1aa433e872d007a 0xb1411442c3949a)) (q (w 0xd745bc42c38586 0x1aa4355867d0cba 0x7c38e85330dc6 0x117c232872d007a) (w 0x1c7c16187270742 0xb0e22d800d0e46 0xb2c104810304e1 0x1cb4081c03d0e3a)))) (q (q (q (w 0x82458884e2866b 0xf41ff871d0386 0xcd4393845b0e5a 0x70e02382c30392) (w 0x30420e4cacd0681 0x1cb20f3ca1b03ce 0xfa438e42c3803e 0x70c392872d007a)) (q (w 0x1f1c3914335808e 0x1cb400f87270e4a 0xd7600681c30d7a 0xdbe35a8a3315d1) (w 0x1c741b780dd03fd 0x1c941ae86cf007a 0x7fa06ec72d0386 0xdbc06e84970066))) (q (q (w 0xd74367803d0e3a 0x1cb435e801f0e4e 0x116c00681c30e4a 0x7e19a871b008e) (w 0x5aa019c88b16b1 0xe9403f404786a6 0x1cb401886b51466 0x1c9400f844f0e5e)) (q (w 0x20ac514403184b6 0xf3c6208525171a 0xde431d88090fa6 0xedc3fc83ef0152) (w 0xadc16e407f8656 0x1c9403f871b078e 0x1bac394803b01ea 0x10f462d837d0e3e)))))) (q (q (q (q (q (w 0x113c39782ad089a 0xb84367801f083a 0x7fa06ec00d0e46 0x1cbc156823908b2) (w 0x1b3c00f841d089e 0x5ae006872305c2 0x1fc0be8a6304d5 0x190c2f5816b0e36)) (q (w 0x1ca439283b715fa 0x10f462d837d0e3e 0x1074227872f089a 0x1c8c01886cf003e) (w 0x289403a407f801a 0x1f4c3cf80758d92 0x1a940be86071012 0x148c4ff87070d5a))) (q (q (w 0x1c8c38f872914c6 0x188a0b5c71b001a 0x5ac11c80f108b2 0xab439680dd00fe) (w 0x1c8c17080310d9e 0x113c397841d001a 0x113421e8c5b06fa 0xb0a018c229003e)) (q (w 0x1fe01887270a66 0x1c743718103039d 0x19543f3872d007a 0x34391841b0e4a) (w 0x106c0bc8724807b 0x316c1be803d0912 0x1fc397844308ae 0x1c8c1d0801f083a)))) (q (q (q (w 0x1cb40188727001a 0x7e60c86c8801b 0x182001c52f0005 0x18842c48be10402) (w 0xfc0558c19000a 0x26343908425067a 0x111c0a440318742 0x11d42de403d8aba)) (q (w 0x206c5298aee80c3 0xd243cc844b0726 0xfe42ae844706a6 0x1b9201ec03d080a) (w 0x111c559803d138a 0x1614372403d8aba 0x9a203fc03d086e 0x5d4625866d0bd6))) (q (q (w 0x102c1958b1d001a 0x1fc60580070dde 0x1fe01e822f0aba 0xafc3ff8c8d0019) (w 0xf4377807f0106 0x1fe3898a02807b 0x7d201ec03d0b0a 0xad45f680150876)) (q (w 0x111201ec03d0aba 0x1e3a01ec03d14e2 0xfa42e640839336 0x3c61678a8281bb) (w 0x15602a85730ca5 0x40e42c87e703dd 0x6f20a4c9430a79 0x1dcc5dd416b8a4a))))) (q (q (q (q (w 0x8c411981570022 0x46126825309de 0xd0c19e801b03c1 0x55e53b874c8037) (w 0x5e640487d30f7d 0x1f4c45d87db0169 0x2cc11783b70522 0x178c5ab40b58156)) (q (w 0xa445e5881d016a 0x1afc02786c0816b 0xa040498624809f 0x6f608185b48127) (w 0x1d3a0e1c1630019 0x10343c285690356 0x156c00680070dba 0x2bd43828a0308aa))) (q (q (w 0x73e2ad8705056a 0x84c1d0805f0e11 0x142434141e1826e 0x7be1098b0d1172) (w 0x320a3c1471501 0x1d8400386dd03c2 0xfac2cd41e1839e 0x4dc109805f020a)) (q (w 0x1a0c2cf895683eb 0x7fe00386dd09ba 0x21644258c330021 0x1e5442185fd0bfe) (w 0x1c36e80b10ee2 0x18c26581fe8403 0x1d8410980b10402 0x3400386dd039e)))) (q (q (q (w 0x18e0f087930ab2 0xa1c26e88df1085 0x73c3b082130be2 0x1e1c0f08793001a) (w 0x14b40a241ff80c6 0x111c0ff84cb0a8a 0x15640318787080a 0x18e04981e10f26)) (q (w 0x125c3dc8b9f0c49 0x1c2049c2df0112 0xdec04a802b0086 0x54269807d0756) (w 0x2184044809308de 0x1b0422780610e0a 0x1d8400386dd0266 0x1e4c2ac8063039e))) (q (q (w 0x844006402b83c2 0xac3a781cf0ec2 0x10e57185528057 0xc8a030c3e30055) (w 0x12ac1638bb307b6 0xa9c263836d114a 0xac03084b902c6 0x17b43a740618502)) (q (w 0xac38282a080c7 0x11ec34540718ab6 0x1c36e83190e9e 0x12ba049c7950ee2) (w 0xc840b2859b15c2 0x1c36e862501fe 0x115447941458972 0x4dc0a28625014a)))))))) (q (q (q (q (q (q (q (w 0x1dc418c874f0742 0x18404987870f2a 0x1c36e80710ec2 0x18a049c02b0972) (w 0x24c3c981a90ab2 0x1b74015806100e2 0x694006402b800e 0x32c0b4826080c3)) (q (w 0x2ec11e825c80c7 0x24e081867680e3 0x4a05dcbb30019 0x8f4031814581c2) (w 0xa400940638ede 0x2ada0b1cac7021a 0x6a636181a5842a 0x320e7c1fb00c5))) (q (q (w 0x7a40e7406780ce 0x8bc1c6800c839f 0x3ec36688d883c3 0x1ae402e89e683ff) (w 0xcac15089c1001a 0x80c41b80fb0d9a 0x24ca0ffc40b03fe 0x26cc00686c30406)) (q (w 0x7fc3a88c5d0626 0x7fe62980fb0d9a 0x7fc2af8c53107d 0x1e7421982a083ff) (w 0x9bc07d86cd175e 0x7fc0f081ce8403 0x265462541e18402 0x39400341ff9516)))) (q (q (q (w 0x314c00341e183c2 0x1b44114c0e50403 0x13e4204884684a7 0x1e2212dc25314e6) (w 0x1d3401e826b8452 0x78412d825301c6 0x1e245da820084a7 0x96e0f084b9164e)) (q (w 0x9ae0f0855f04d5 0x148c4d58b2d0e0d 0x9ac54f80070656 0x187412d800d02ea) (w 0x1d343c5825301f6 0x5120f0c1e101c6 0x2f60f080bd019a 0x10240a18ac70a9d))) (q (q (w 0xdda05ec0bd03c2 0x20fc2af899713f6 0x2f6a066c1e10812 0x262c41987d30cee) (w 0x119c3328859041a 0x7fc25b89ab08d2 0x3ec30e879d0656 0x2bfa0a1c1750a46)) (q (w 0x51642587d30292 0x5260ba85e304d1 0xa1c0a484f90289 0x50c2af899705f6) (w 0xb0416680e5000e 0x3341178bd10332 0x148c0f08409039e 0x8a405e800d04a6))))) (q (q (q (q (w 0x3360648124817b 0x32092c4b90019 0x34412f41438342 0x11e423b8bc68293) (w 0xb1410585ca8343 0x81460082e905de 0x13342148aa483c3 0x1abc09b86c2840b)) (q (w 0x4cc09c86de8417 0x94e10484d08453 0x23fa12dca010a95 0x90c08c42698c26) (w 0x90e07b86248233 0x82a0d0c4730341 0x2fdc20d420b8452 0x9ae03b85d68453))) (q (q (w 0x16ea150c2910c91 0x88400642a7897e 0x88e111800c8443 0x320aec15d0019) (w 0x89c006421b8436 0x87610e800c844f 0x32036c06d0019 0x194006406b80d6)) (q (w 0x5860b0800c80cb 0x320c1c1830019 0x594006415f82be 0x6760ce800c82cb) (w 0x320cdc19b0019 0x6240c2400d833e 0x6260c484ba830b 0x2b4080801d049d)))) (q (q (q (w 0x88c035809a803b 0x32042b9407980f2 0xad40ee419f86f2 0x119437a41dd8a5a) (w 0x20ca156c489090e 0x10a4232847d018e 0x19ac27940c78a46 0xf0400b42b78d56)) (q (w 0x1b1c529898e802f 0x8e42e98ca2857f 0x9c46e42c38eae 0x8c1d640298052) (w 0x21744be819302ee 0x17c19588750b72 0x2a32163c87b11fe 0x105c34242dd843a))) (q (q (w 0x5fc1c1898b045e 0x12cc25881eb0082 0x1f9c42c89ff0aa2 0x14d425f828d052a) (w 0x12f459a824c8083 0x16b42c1828d0462 0xa3e147879683d7 0x3201fc03f0201)) (q (w 0x4944af400d82ca 0xba6092894c85bf 0x312a16ac32105a9 0x1dd442c8741071e) (w 0xe0419c42ef8f3a 0x27a429b881f09b6 0x175433b89670f8a 0x10ac21182ef0d26)))))) (q (q (q (q (q (w 0x2f440ba879d0eea 0xbbe0cc82cd0a46 0x62a191c3250ff5 0x28a0c5c1a1063e) (w 0x32c1af40a3864a 0x686092851e8197 0x97219ac1251361 0xdc15d43438386)) (q (w 0x8f41a1403781ae 0x84c0de819081af 0x2e4036810c8323 0x50a05cc0e116be) (w 0x5940dec06103e6 0x49407180e116be 0x146205cc0b90212 0x4262b280e1824a))) (q (q (w 0x2d616480b50835 0xb243db8a4f0719 0x1d8c071875102ea 0x2e619580b9017a) (w 0x1e820f9c82509b9 0xa3449740b98172 0xf9c06987008577 0x12bc2a08ba08687)) (q (w 0x4944a283210a32 0xf9c380834302ca 0x27fa1a1cc8f0a1a 0x57403043498596) (w 0x1160c180450382 0x1d7c01e89f30e99 0x116022819c82bb 0x57c03d822303c5)))) (q (q (q (w 0x19c03680128307 0x2e605c87928447 0xc20ddc1bb068d 0x58412f4031879a) (w 0x99c05f8013045a 0x2520b0c0ef01ea 0x5204ac07700d6 0x21404c807d010e)) (q (w 0xeac1d48014810b 0x672042c085010f 0x14dc26d409982da 0x60e26a8182845b) (w 0x14fa133c53709b9 0x30fc0b58621099a 0x1f4c482858686a7 0xbda1aec4271012))) (q (q (w 0x86c632435f844e 0x2e436f436f85fe 0xdee2d5875086e7 0xe0608680db0445) (w 0x5e6265831502f1 0x97a196c32f0659 0x12a017c0d1005e 0x24a2025c0130822)) (q (w 0x2fc2bb436d86da 0x59c26a8916817f 0x7ec05f41678502 0xe366188c168713) (w 0xe3e3a381cf0da5 0x12220c6c18d1699 0xcee19d805d0276 0x285a1cfc22f0db1))))) (q (q (q (q (w 0x1ac00943a3851a 0x3bc00943a980ca 0xeb6036886e8757 0x2c7a1e1c1730025) (w 0xf161e083fd019e 0xe840d1822d0021 0x57e0af81e2845b 0x78e261870b1759)) (q (w 0x42e2a8810b0aad 0x119423f81e10de9 0x93c0aa8298878f 0x81c5d84299849a) (w 0x93461c824e879f 0xf8e11888b487b7 0x9c2179c46505e5 0xf8c17983e58376))) (q (q (w 0xfa62328b5a85e7 0x94a1f1c3e307c9 0x1aa44c8867d041e 0x2642129c3a116da) (w 0x109420f82530376 0x197415b425388fe 0x172c2328329055a 0x83e1d0820f0376)) (q (w 0x83c47c85091171 0x83e16582c50742 0x21ec018c65d0061 0x17fc30086051012) (w 0x1a840f142ad8166 0x1d2417941e396fe 0x2c409b820f026e 0xb7c369420f8e92)))) (q (q (q (w 0x69c15683e285e7 0x109420f83e90b8e 0x2c5c35642ad8742 0x8bc1298a350512) (w 0x185c018425388fe 0x178c2f385e91012 0xab412987e30166 0x94e17987568063)) (q (w 0x109410787490062 0xb241294031883e 0xf9c0f1820f0062 0x3dc212841f0a66) (w 0x78e42884d08063 0x132c2ef87e70495 0x121c45886610caa 0xdfa107c4650732))) (q (q (w 0x198433686ad148a 0x183430381a68497 0x92e58384350496 0xc64129c0f70ead) (w 0x2d14372877f0f4a 0x200a144c0310f1e 0xe84125845f0a52 0x82401a82968497)) (q (w 0x1b8c1388103051e 0x1a0c30386770fce 0x1d3201ac3a109b6 0xd4164827181ee) (w 0x136c33d887b16a6 0x1db43c5824b06d2 0x39436d40358742 0x14cc01a424b826e))))))) (q (q (q (q (q (q (w 0x135a018c0310496 0x2c1ee82a31112 0xc620e82890062 0x1b945d180c907bd) (w 0x8aa01ac3c107ce 0x1e3c01a8253026e 0xc420e87ad084e 0x2c08f83dc806b)) (q (w 0x42208fc41d0193 0x142c23d810985c2 0x1982018c031006a 0x7441294035832e) (w 0x2c32115c031032f 0x152125c6030cfa 0x167c09b80a70b02 0x1d3434186970c0e))) (q (q (w 0x1db43c581d10dee 0xc420e80a514d6 0x7d434b40558456 0x15408f81d10e9a) (w 0x1bd202ac22b0062 0x21ec279801b0652 0x19ec23f88590fce 0xe8437b81ef0cee)) (q (w 0x18741e680ab084a 0xf9c0e88bad0162 0x177c3f3810a8037 0x1a0c33b81ef078e) (w 0x10941d086f70496 0x6c1f381d1175a 0x42c0fa861c8217 0x6e01880550036)))) (q (q (q (w 0x4cc58688df03c1 0x156446186bf074a 0x1e2c3c486db07fe 0x7443a640318192) (w 0xc60188b5d01c6 0x1e241ff81250a2d 0x192c018850b0192 0x6c20e8533068a)) (q (w 0x3245f882708063 0x6c20e80310da2 0x15607b87508063 0xcc12c40c983a2) (w 0x42e0928b328067 0x4a099c2bd0305 0x3bc07a83a9001a 0x362006c125043a))) (q (q (w 0x4540938077013e 0x3415489cd0382 0x3dc3a883d302da 0xf2c01986c30266) (w 0x2c20e80c90dbe 0x7440758750801b 0x6c018800d05be 0x24fc638400d8b0a)) (q (w 0xe5c4c5409f82a2 0x1e9a0a8c3c91326 0x1ff41cb838317f2 0xb14165818382a2) (w 0x1dd43ce83e718be 0x1b7c14882130da2 0x142c08441e18da2 0x1b44215842303c2))))) (q (q (q (q (w 0x78600d8031001a 0xb2445b888313fd 0xb7c075875102ea 0x6c00686d103c2) (w 0x318c04f86b881d7 0x21c109885f0da6 0x124c14880f7008e 0x1b4420e847307fe)) (q (w 0x3ac018801b001a 0xcc35c409f81ca 0x2fc43698047010e 0x3dc1ff84730926) (w 0x3a4062801283c3 0x78406f8223021a 0x1b4407583ff013e 0x6c20e8031001a))) (q (q (w 0xc62c286d0801b 0xd6a04fc90701f1 0x1b1c3c784c51112 0x1d5c38185fd1262) (w 0x1b9420e809f813e 0x3400d87a10f1e 0x1d5c287812c81d7 0x5c0a28013063e)) (q (w 0x53c2ff8c0f1156 0x148c2b184a50d8e 0xf0437282e1083a 0x6c3d0878f07f2) (w 0x3407587ad0522 0x3ae0068196802f 0x25604580951431 0x45406c80790381)))) (q (q (q (w 0xaa463d81270226 0x25400a807d05ba 0x1e600588891036 0xc4404280770025) (w 0x1f400a40858752 0xea440d80850136 0xcc03c86c6810b 0x5c37283cb0067)) (q (w 0x6c3d080eb083a 0x1ed4129401b801a 0x6c3d686e5002e 0x1daa006c0e5001a) (w 0x5e3af8763084e 0x23c200dc1750d61 0xf6a03cc2b711aa 0x8bc00d8199059e))) (q (q (w 0x14cc07b8747012b 0xabc5bc409b8eca 0x107410780eb8dea 0xe84212841f0a66) (w 0x26e058809a825b 0x6f20a2ccb716f1 0x189c07a816500d6 0x3dc09681350d76)) (q (w 0x1d6c3b2809b024a 0x26e3af86d50ec6 0xe84181847f15c9 0x153427f85210996) (w 0x156c20e82b50a92 0xfd41c8414f8a16 0x7dc0fc83b108f2 0x134c17e875d002a)))))) (q (q (q (q (q (w 0x774416854d05b6 0x10740f0c00b056a 0xbe424741ef8ab6 0xad441682d70a92) (w 0x7e616b8bfc83ef 0x47c04d81ef029d 0x156c28580e1001a 0x53e006811f0136)) (q (w 0x8340aa889509b9 0x7be0ba819916f6 0x54369837d01c2 0x187441684d303f2) (w 0x152428081dd0dc2 0x156c15a854d0996 0x1b6c20f84250016 0x26c285841d029e))) (q (q (w 0x7da0a7c00d023e 0x776285800b0ab6 0x207a0fbc59d11a1 0x7743a8817508a2) (w 0x53c07086df0f12 0x107408f809b0ab6 0x203a04dc50b001a 0x177c333867d045a)) (q (w 0x154435686a70d52 0x29ac465845b014a 0x5c2b285230546 0x1d8c3b2875b0ed6) (w 0x53e005800d083a 0x7ba0eec3390619 0x109c214898b0f16 0x7be0cc82cf059a)))) (q (q (q (w 0x1e443d480b107b5 0x83e0ba81dc83f3 0x1e440fc84250289 0x117c23e846503de) (w 0x8bc0cc82cf041e 0x51607b874902ae 0xf6a0f7c8550db5 0x2d6c33082cf0bbe)) (q (w 0x61a0fcc22f090e 0xd7c0ce806100ca 0x1f14414828702a6 0x2a3c0f14065844e) (w 0x21643f3867d03fa 0x61e2ea85db0f9a 0x7e40c3806501cd 0x1ea411781250742))) (q (q (w 0x55c3c884250162 0x8645d840e783de 0x1e2c0f585d11546 0x1aa433e86ad0bbe) (w 0x1f4c4b386ab0cba 0x2f442918a8b0d4a 0x55c0738523084e 0x109407540e783de)) (q (w 0x11f422f87910f52 0x20ca075c46508fe 0x67657f82bb052a 0x19f45478851018d) (w 0x6742ea85db0fce 0x11f41178359167a 0xd1c2918bd108fe 0x31e232845f0852))))) (q (q (q (q (w 0x39c07584270f16 0x51407b874902ae 0xa5430f40e783de 0x27fc579834081d7) (w 0x17e41cb832905a2 0x420a2c1ad1066 0x16fc42c868304ce 0x81c0b8897d0b6a)) (q (w 0x108c15d80eb028a 0x1772075c05f0856 0x1dd43ce80eb03ee 0xd020a2c3e705de) (w 0xca41c38219011e 0x15e441985cf072e 0x1a9c43d86a902a2 0x71434a408f9516))) (q (q (w 0x23a0a8c4cf12ce 0x1ab42ef81510576 0x2792047c5231516 0x14dc36182e700b6) (w 0xe5c3a887c500ca 0x16c12040658652 0x185c33e8a8f0682 0x1942ea85db0fce)) (q (w 0x23c3fe83970652 0x1dd43ce83e7024a 0x2f440a2842b0846 0x13f407b85230ea2) (w 0x39c36f87890da2 0x3404d814f023e 0xca4197835480cb 0x1b1c1418a188137)))) (q (q (q (w 0x3d41e140e7826a 0xad420e811f929e 0xc720a2c00d0ed2 0x1940a240238046) (w 0x1dfc3d2812c828b 0x4cc11380a0825b 0xad409681350d8e 0x1e3c372800d0ed2)) (q (w 0x2c03287a1028a 0x212c3e681f0825b 0x1bd444685970b2a 0x4ce117847f08ca) (w 0x87c63d807701b1 0x2b9c17b81b90232 0x6ca08cc00b056a 0x44c09780d9004e))) (q (q (w 0x1fd463d807b024e 0x236c363811905b6 0x1dfc3d2841d0266 0xad437280b10a66) (w 0x94c00587690f1e 0x343d08145025a 0x1dfc06340d980ca 0x46612981138f4a)) (q (w 0x4b62918bd1011d 0x4b4353887b12e1 0x10741d084871516 0x1bec213878f001a) (w 0x1e943bf84290842 0x4663d6811904a6 0x3643d681130dc9 0x19412980650f42))))))))) (q (q (q (q (q (q (q (q (w 0x4be4e086c68227 0x133c2ef86670021 0x1ab4353809b0a6e 0x10a4545807915ca) (w 0x4ce1d085230842 0x1eb4089877f0f4a 0x1e8437280d90232 0x1ac1de406580ca)) (q (w 0x366005895b00ee 0xc7401180ad049d 0x44e0b98a188047 0xfe41e08b03133d) (w 0x51620e81128233 0x177c0a7c5af0dad 0xa3414a86830b8a 0x2c429188c509b6))) (q (q (w 0xc6c43d8be082e7 0x5ce26d81730cf6 0x2a3c15f808d0481 0x176c3f386170cfa) (w 0x5cc29b87c50baa 0x2f4409687fd0652 0x2c4291877f0f4a 0x11ec1f3842b0846)) (q (w 0x343b4807f0f5a 0x4b20b9c1450f1e 0xf9c0b983970ffa 0x2c43bf87a508f6) (w 0x5143c7842b0846 0x343b4807f0f5a 0x4b603286e504a6 0x11aa0a2c31b03bd)))) (q (q (q (w 0x105462581738652 0xc342f383390cd2 0xe7c16681ad0c9e 0x5d45e8801b0332) (w 0x212c075419d8a46 0x1e3c46880b10b2e 0xf9c0ce87570232 0x1dfc3d2847b083a)) (q (w 0x1da403f87ad0dca 0x3ae0968065001a 0x20cc29388630575 0x148c103820d09b2) (w 0x26cc11082d2825b 0xffc08541ad8016 0x71603280eb0367 0x10742af83ff0929))) (q (q (w 0x194239806501d6 0xc623d803083bf 0x11ec1f3819d0dfd 0x7140ef80310eca) (w 0x39403280eb001a 0x115415a811e801b 0x196058834e8063 0x286403b806b0621)) (q (w 0x9c095406b844e 0x1f409481271432 0x1b1c113806b0d12 0x344448065026a) (w 0xe84018878f056a 0x1b1a013c6e50f42 0xe84032813500d6 0x1e84018878f001a))))) (q (q (q (q (w 0x9e0138a5d0dca 0x177c3f383db0f81 0x13a4330865501e2 0xc6117880b0902) (w 0x20cc4ff87e90745 0x117c2328b7b00d7 0x814552827b099e 0x1dfc3d2800d0742)) (q (w 0x4ba03ec52317a2 0x1f43d640eb826a 0x75a013c7a1004e 0x94a03ec3bb0772) (w 0x219457f4027804e 0x2c63c802c823f 0xa3414a85c4805b 0xe8409b834e824f))) (q (q (w 0x4ae00687a10ed2 0x29c2c08573034d 0x167c09b812b015a 0x1da437e86610c0e) (w 0x343d2877f0f42 0x1cda013c6e5004e 0xe8402f87811482 0x1b94006845501ce)) (q (w 0x30ea073c0270f42 0x21ec60481d3061e 0xa3412485bf0fa6 0x2b433086570cb2) (w 0x1e0446387371122 0x3ac1d0805f0f4a 0x39c3d685610a46 0x1e841e58027001a)))) (q (q (q (w 0x2342073c00b0dca 0x9e402140eb8b2e 0x19c41a385f50532 0x1dfc3d2800d0222) (w 0x1b22095c3a10a66 0xf3c01f83db1496 0x1f9c43d867d11e2 0x195432c865b0b3e)) (q (w 0x244c0aa812b0cc2 0x13c427483b9062e 0x202435b83d107aa 0x1e9429980eb1096) (w 0x1e84006878f0162 0x1b94013876901ce 0x2c4379812e807f 0x1b943c78027001a))) (q (q (w 0xfc2b0800b0f42 0x1bf201fc76901ce 0x4dc3c0805f006a 0x1e84013803f0426) (w 0x44a013c00d0dca 0x53a01ac0270892 0x3c41ea81270636 0x165c2ca884b1012)) (q (w 0xfe29180b1023e 0x39e18d86290289 0x1e3c0588a530201 0xf5418d819e8227) (w 0x177407888530b92 0x1b5a078c0b10baa 0x2c400e80ff0042 0x2c443b80f1045e)))))) (q (q (q (q (q (w 0x740468112803b 0xa3414a803f08f6 0x1eb429180b1023e 0x1dfc013876900fe) (w 0x1e3c372800d0f4a 0x14e42768040803b 0x165440487d307a2 0x167c12285230b2e)) (q (w 0xfe03d815e8043 0x7601a801d04a5 0x150c1e883bb02dd 0x2c42cb884b1012) (w 0xa5414688d1045e 0x12ba020c0b10ae2 0x132c48981530312 0xf5429c84f1062a))) (q (q (w 0x212c40487d307a2 0x3429180b10b2e 0xd43c786e511a2 0x74013807f0f5a) (w 0x2c0e0401d8ed2 0x1ee00587f4806b 0xa92046c00b11b1 0x2c18341138016)) (q (w 0x4be00589a48257 0xe520a2c00b13dd 0x2c1a8414f8016 0x57e0058ae682a7) (w 0x2820b7c00b1381 0x2c57a40a18016 0x67600583128313 0xa8a0a5c00b0295)))) (q (q (q (w 0x2c112419f8016 0x70600584e4834f 0x3320e2c00b077d 0x2c1b740cd8016) (w 0x2e005804483af 0x1b9400e809f0f1d 0x1b92022c027089e 0xf2c013844f0066)) (q (w 0x1e3a019c045003a 0x148c08f404591c6 0xf7c08c80a50eae 0xf0400e8291001a) (w 0x114013844907f2 0x7400680330f5a 0x65c00e40278dca 0x25dc5d8401d804e))) (q (q (w 0x170c240402782ea 0x164444383ce8067 0x76072801c808b 0x61c429836709b5) (w 0x93435b85dd0cf2 0x1ec17d409f845e 0x23410d8221025e 0x9a08cc561011b)) (q (w 0x4420cbc05d042a 0x20ca0efca3b1002 0x20243e983a304ca 0x7ae146898a83c7) (w 0x7be285855b01c1 0x8bc53381870871 0x7f45478240830f 0x17ac42c87e70cfa))))) (q (q (q (q (w 0xf5431b862d0c66 0xc409a8187062e 0xe84073822f00ca 0x14cc37f80318162) (w 0x1b543af87650eb6 0x382032c3fb03de 0x19628580650fe2 0x13b41dc8ac316f1)) (q (w 0x202442c867d07a2 0xc5c32b86550cb6 0x2a5c0c3c84d0912 0xc6413841ef8742) (w 0xfec36d876d0f16 0x4dc0f741f1803a 0x3dc36941ef8162 0x18dc330848283ef))) (q (q (w 0xb241e9817d0bf6 0x31b40e687f683f3 0x179c2b9884b0cfa 0x5ec05980ab0bc6) (w 0xf4c0fc87e302fa 0x3dc369822f0592 0xe8454b81ef0dc2 0x73600681f10a66)) (q (w 0x177c11b86411529 0x48a0f8c22f0bd6 0x5ec0f886370d66 0xb241e9881502fa) (w 0x1e743ba80f70ea2 0xfec3c486df0162 0x7b43d7412387fe 0x1904385822f102a)))) (q (q (q (w 0x17ac2ef87e70ea2 0x18dc316863301ee 0x39c1ea839d072e 0x1e743ba81230636) (w 0xfec3c486df0162 0x7400681cd07fe 0x19600e800d00ca 0x1d345bd8bd100d5)) (q (w 0x77c267845f01ee 0x148c1028aa504f6 0x1db43c587910742 0x21440f18b7880d7) (w 0x1f9c33e81e71632 0x119422f831710b2 0x2b1432b86550cb6 0xe844638147109a))) (q (q (w 0x3dc01887588247 0x21dc07840318f52 0x1ea078c0b10dae 0x1ae4113835f007e) (w 0x3c407b84cb0e8e 0x5640ed8287051a 0x12fc2678a670b62 0x9ec1028aa50042)) (q (w 0x39c09a80310a46 0xc61d080b10246 0x223c5bd870d003d 0x29a426780f70da6) (w 0x81455281df08be 0x1b84373852304f6 0x1ac1d08a970062 0x7e00e800d07f6))))))) (q (q (q (q (q (q (w 0x7a018c8e303dd 0x741ff850b0212 0x47c02a401f80ca 0x49a01fc0b10a46) (w 0x148c0788bd10b5e 0x2a942678055051a 0x1dd4058802101ce 0x2602010c03f0f3a)) (q (w 0x199c1ea83d1066e 0x27fc35286a71012 0xe94361835f0582 0x1d8c01f82870042) (w 0x1e243d180b111c6 0xfec006801f0dbe 0x7e032801d07fe 0x1d7c35f855b02dd))) (q (q (w 0xfe52888c68043 0xfc09a81370041 0x81c0b889768043 0x8c3aa403f80de) (w 0x1a7c34c85df10f6 0xfc4c583a30462 0x77c22f8a690c12 0x148c13d8205154a)) (q (w 0x17c1d080210f22 0x8636d876d0f16 0x8bc00d83db0331 0xc5c22f86708037) (w 0x444240885109b6 0x184c32b86790eaa 0x167c46840238742 0x2de4035c68300cb)))) (q (q (q (w 0xc5c27483b903be 0x8c40483d507a2 0x2c41d08a970a66 0x1c5a037c3fb0042) (w 0x2c401f87a90036 0x7aa078c05f0742 0x2a942b881df08be 0xfc078852304f6)) (q (w 0x2c402f803100de 0xe8454b83fb0042 0x1be31a86d28063 0x2142084c3a1030d) (w 0xf6c2f785db0cfa 0x27c0cc8045059a 0x156c03783a1045e 0x27e29986e10daa))) (q (q (w 0x2db419683170611 0xe341ea83d105c6 0x202435b87e710f6 0x19e433b867b0b7e) (w 0x27c10986f70d06 0x8429981090dc2 0x30ea04fc3a1152e 0xbf460c82c1149a)) (q (w 0x80c3f3887b065a 0x122456286550cb2 0x69a084c6e10742 0x78417e88a10116) (w 0xcc35782c108b6 0xad41d081970332 0xc436a855b00de 0x7440fb406f87fe))))) (q (q (q (q (w 0x1be018806f0117 0x81c01f83ed1589 0x9b42b8828d1066 0x2a5c2e085a50742) (w 0x148c0ef82050dc2 0x9ec55284cf08be 0x5dc30c41118742 0x44460c832f065a)) (q (w 0x44613d820514d2 0xc4370806f0dce 0xfec01083a1152e 0x1be4cc83d48063) (w 0x2c43ce801b00a9 0x1e2402f8533007e 0x2c3200dc3ff07f6 0xfec3c4801b00d6))) (q (q (w 0x6743a8401b87fe 0x1e743b187f1012a 0x14cc1fd87890162 0x1b7c00d83a50d86) (w 0xc4064803107fe 0x1f451c401b87fe 0x166c404861707a2 0x1ae02f806f0b2e)) (q (w 0x198a03ec5eb0619 0xf54364833702ee 0x1ac4684095872e 0x48e058879d0193) (w 0xf4404a83b90259 0x2561cb839d0162 0x48c04a80650c6d 0x1e743c4801b0f46)))) (q (q (q (w 0xfec01886df0eea 0x74006801f07fe 0x6c085801c8037 0xc6069814c803f) (w 0x198447883230901 0xe842cd859f0c2e 0x3bc07a815280cb 0x2940a68a6b087e)) (q (w 0x25602f80650202 0x17c11781750c89 0x2eb4064874c8217 0x42e1d083e70216) (w 0x2eb43af806b0201 0x4dc08582630f0a 0xe8402f83e7124e 0x1ae04a80210162))) (q (q (w 0x21f422d8b310755 0x2940a683e1062a 0xe8402f80650202 0xca43bc40658782) (w 0x285415d81e30ee6 0x5541dd83b90fa6 0x20241e884f1049e 0xfc07880b11096)) (q (w 0x1bc4938305026e 0x8407580b101ce 0x1941d0806b00be 0x18c4051830c8043) (w 0x5d43eb811b08f2 0x1e142ad86d31196 0x1ae04586d480cb 0x772032c02100ca)))))) (q (q (q (q (q (w 0x66416685c914ce 0x1b8430e8175008a 0x133c0fb83a1040a 0x19437383a1154a) (w 0x14c0a040658042 0x1418b820302aa 0x16a41a382fd0b06 0x117c16082cd0b4a)) (q (w 0xcc0cc813b08ca 0x1b4c0848197008a 0x1b543c2855b056a 0x27c05580b30116) (w 0x1b6c1d086e10c3a 0x442002c02100ca 0x1b9c1d086e10c3a 0x8403286db000a))) (q (q (w 0x6c00e800d003e 0x11cc224819e800b 0x1160d681d68043 0x14e3a688e30e8d) (w 0x3bc32f80c10299 0x42032c18b1662 0x1a7c0aa8b390bbe 0x15ec29e88670cca)) (q (w 0x8403240118a46 0x8600e80050036 0x5d431b866d0c55 0x13f402a806580fa) (w 0xe4c24c40558f12 0x1542c2801c80df 0x34002801f0042 0x22e55a85e680fb)))) (q (q (q (w 0xe4c098830d13da 0x2c403240959372 0xe4c5954065812a 0x129424d845b0d72) (w 0x1bc0644095892a 0x2c404a881108e2 0xf9c0328bad0e9a 0x196023855f106e)) (q (w 0x2fc43af87650081 0x1b4403280f700a6 0x6c006805500fa 0x8400e801f000a) (w 0x20c4045830c801b 0x1b4c4dc8393010e 0x1b7c023855f106e 0x1400d800d00d6))) (q (q (w 0x1d32002c01d003e 0x3a40a9400d81c6 0x1607280048037 0x117c533877d0409) (w 0x1d341bd8758803b 0x146298798803f 0x18445a9842e8043 0x17344c1841508d2)) (q (w 0x1e643d2877f0656 0x1e0a020c3cb000a 0x1a7435585dd1192 0x10ac16782cd17aa) (w 0x1043c789a70162 0x1eb429187a50efe 0x1e6411787a100fe 0x1da401086e5000a))))) (q (q (q (q (w 0x14e1958982808f 0x124c04381170295 0xafc16c840f044e 0x14c22d86110082) (w 0x10743cc832b0b9a 0x843d086e5000a 0x1063b480470eae 0x1e6403f8c530f41)) (q (w 0x18545a94047800a 0x10ba02ac36906c2 0x1963d2877f0796 0x1540328b910f1d) (w 0x314c19585cd082a 0x17c0028799127a 0x256c65140658dca 0x106032804080d7))) (q (q (w 0x177c15d81511065 0x2ffa032c5270d3e 0x88401a8ca3022a 0x1be16c812f05ee) (w 0x1f6198846910f1 0x10542348ba90859 0x314c19585cd00aa 0x1e6420d87a50efe)) (q (w 0x308c217407f800a 0x1e8402a845b082a 0x1dfc629832b0b9a 0x143cc841d0f4a) (w 0x1fc17085330ac6 0xc9c1f840418082 0x1a9c43a80050f32 0x1fc02084691516)))) (q (q (q (w 0x1da2020c0050f32 0x319a023c7ad008e 0x328c060832102ca 0x15607683a901e6) (w 0x1b8c0dd8ae90d8e 0x11c37780dd0eae 0x1eb437285cd08d2 0x1dfc3d280050f32)) (q (w 0x21ec02a82be80ff 0x1d5c195807f0d4e 0x1b9402386ef01ba 0x1fe00287990f5a) (w 0x137437889830b69 0x84c163867b03e6 0xcac20d877f00be 0x1e6437285cd08d2))) (q (q (w 0x1fe023807f000a 0x84c58682c70cf5 0x1fc1ce8055010f 0x3743ab841b0efe) (w 0x11c24f86c70dde 0x143cc86e50f5a 0x11e00287991276 0x18f202ac06b0d8d)) (q (w 0x1ae14a846916f6 0x148c29e89830d25 0x143cc807f8656 0x262c1ce8aa48117) (w 0x119c2918bd100d6 0x15204ac28d08d2 0x1bc02f8207156e 0x314c3d0844903ca)))))))) (q (q (q (q (q (q (w 0x262c1ce804280ab 0x1be29188330bee 0x143cc80550dc9 0x1f9c47e89fe80ab) (w 0x2c43f2862d10b2 0x1d5c03780550f1e 0xa1c1468295012a 0xcac23384690116)) (q (w 0x1e643d2877f0b9a 0x1043b486e5000a 0x10403f4055808e 0x1e6402a80470522) (w 0x2143634041800a 0x14ea023c203042e 0x15629188bb18ea 0x1be23d85330231))) (q (q (w 0x1fe4b387ed0345 0x184a037c06f0ed1 0x3343d0408584a2 0x2563de819a8117) (w 0x4a404082210059 0x254113821b05ea 0x88c083869102ca 0x143cc848d01b6)) (q (w 0x1e843b48041011a 0xeb4348402d8042 0xedc01640818082 0x143cc808b0f1e) (w 0xb604080210082 0x20602080210115 0x1e9404080b50f1d 0xb43ab80fb0f32)))) (q (q (q (w 0x1040718041000a 0x2060718040805b 0x4ba02ec05d0349 0x4840c081c10f56) (w 0x1a403b896516ea 0x1a4402e86c7018a 0x104002802d0f32 0x1e3a016c0210f42)) (q (w 0x1e643d280b5019a 0x843d0804101f6 0xb43b480050eae 0x9940b585c68043) (w 0x1a6c31986a91936 0x204010402d8522 0x1b0462986c28043 0x17606e87508083))) (q (q (w 0x1d92034c50d01c1 0x1d7a040c6e1017a 0x682045c6db017a 0x2ea04ac4050abe) (w 0x27e010850d080a 0x262a051c0070db9 0x156403440ab88d2 0x1a0417388328167)) (q (w 0x14dc146829502f6 0x24dc5ea842b0846 0xedc11787f903aa 0x2e3c02a40b58656) (w 0x316401640c192fe 0xb144bf84671316 0xa442e68c5f0596 0xac3cd40c98426))))) (q (q (q (q (w 0x36e2ad808c8057 0x1fcc15a84550311 0x39e0158c530da2 0xac0738c530ec5) (w 0x1d7a073c0050042 0x106c073879101b6 0x36e00280210056 0x13a075cc530da1)) (q (w 0x2afc0ce86551546 0x156c2bf8463189a 0x1e443c4875f0116 0xac20d80db01ce) (w 0x172027c0050042 0xac0278c530686 0xac07580050042 0xaa02ec0050042))) (q (q (w 0xdcc01080db98a6 0x3ae195885681cf 0x17401080050056 0x182419f40f1809e) (w 0x165430886210476 0x2bbc4c18467073a 0x17c19585cd12fe 0x106c3ce877501ef)) (q (w 0x84002802b0426 0x39c027805d01e2 0x27140c7404f800a 0x39e027802100bb) (w 0x57405980dd0e99 0x106c073804f031e 0x2ce00280210056 0x84c3b6878b01ed)))) (q (q (q (w 0x39c027818f02ba 0x14010802b0836 0x15640d040b38166 0x10dc00681d10816) (w 0x63c059805d02ba 0x14015841b009e 0x7ac08f404f8042 0x117c23280c700ca)) (q (w 0x148c5e883a1040a 0x9ec210808e80bb 0x2f441d0820500ba 0xa34042405d8a46) (w 0x133c4c581590396 0x26c55285b10c12 0x11940638a6714d2 0x2f441d0820508be))) (q (q (w 0xd02032c0ad0a46 0x108407e887b0136 0x2a2c13d88030d4e 0x148c102805d00ca) (w 0x13c3ca87710742 0x5941214065800a 0xf6455284cb095e 0xa401c4085883a)) (q (w 0x90c06981650642 0x14cc19a8125010a 0x1d3c1d08021009e 0x1e4c00283cb00ca) (w 0x3cc0094029800a 0x9aa032c0ed0073 0x19411380d90752 0xd9444d408581da)))))) (q (q (w 0x148c5f784db0396 0x173423484670656 0x23e33b86110d26 0x23c1ce806b0ce9) (w 0xcac29189830d26 0x1ae2e6846908ce 0x14c02083a5011d 0x1d8c0358751010a)) (q (w 0x1462987750f3a 0xa602780290796 0x2fc42b280690e9d 0x84170804f0a66) (w 0x118c020c029000a 0xa409b804112ba 0x83 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139101174456372),(2,1761333),(3,14362550358),(4,118757524570164),(5,70124560519167615516966952),(6,116558500888630),(7,37782843009596685596155929),(8,37782842987064942758535188),(9,9798992004),(10,14631420108),(11,9298167936027263213632),(13,968387729606983812),(14,123325376026400114604761154),(15,623989487467969303735219699765),(16,2031669),(17,1030003592964927170419532046361),(18,17613995112392061941514234988108881924),(19,436879403646263304),(20,8265100646930438225945),(21,136903559970902),(22,1049810936156958022756301545525),(23,990895284060987444),(24,118761685950597),(25,3579091739247529877545),(26,12483674284),(27,9187446939737511731252),(28,12282118276),(30,139103321989175),(31,43983619563528),(32,8265100665072380084249),(33,67077457707070),(34,140750441865256),(35,74961702832805165608083496),(37,41211057896759131286836115241543286916),(39,1015861),(41,3383383),(42,7707625166437532506188656820109372),(46,20771337609737614850005306991400132628),(48,1044931881580167208),(49,103364361879604),(50,1499268),(51,84121834545192),(53,309517049897731577901643915317),(54,84121834528808),(55,1116961433574703144),(56,90170222338100),(58,284380816862834623372305323091904841439732316823035910),(60,436900845599399961),(61,12953575596),(62,67076048437327),(63,4612235501565949354025),(64,136896378830872),(65,1013428127887007828),(67,26297235989946826190299161),(69,1121512861085466648),(70,17181450280),(71,124523971583754627277520962),(73,24763678758),(74,1121520016569147432),(76,1044931881579380775),(77,262470491963666838499881066517),(78,1022623705040790198749849878547),(79,1013427026428076072),(80,106115489988780),(81,14362001432),(85,309517956555216313174255419438),(90,2535563670042060123990215731912724),(91,1950127362490720288),(92,123159664861280),(93,136905708208168),(94,16711688345),(95,12617564212),(96,63478344423896170463649464985519095856),(97,117107988783156),(100,309517049565681167479945469993),(101,97866803617844),(102,15101239449),(103,117108257234996),(104,10000310324),(106,14295408692),(107,81373725884456),(109,136903559970913),(110,5839003703),(112,140754200477736),(117,3579060199204919255065),(124,14429905028),(129,27716468774),(137,12685000756),(146,16712015912),(147,14610384314609596538926),(149,106115557081140),(153,2535563673064706836023352693694489),(161,1044926384022028328),(162,140750441808044),(164,846774597487468596),(167,9445872482560639115316),(168,11363757366432271540244),(171,9298113876332685008950),(173,1315079681447600132),(175,869299194305134737),(176,93699683966796274644451368),(177,972868239490187410),(178,11074052136),(179,1139507474359001140),(180,11074052148),(183,17181450385),(185,12913153249393756520519),(188,15385652018895737552981),(191,262460819745340580137078677510),(193,1393940870584300003486468770947451776208805913),(194,95668719894569),(198,262462935697606835859867607044),(200,292768063391318024),(202,562985691240538137),(203,53330005270545),(206,140750441865361),(212,8264789916150617415688),(213,616558824216299311820578299929),(215,414379000178802756),(216,123709488275508),(217,136904298913832),(218,8389402711),(219,9187446906749612204084),(221,262470492037476332793661702193),(222,8560108995502494761000),(223,562985691710455856),(225,11073388584),(226,140750441553972),(227,14021182889409796472877),(228,812177524770745469035511873575),(231,12953264180),(233,14021002745424701399048),(234,26297272838395678129823769),(236,70427898945374173921443892),(239,67076719607887),(244,10268876852),(250,436884900734509076),(253,12953559092),(254,15681344921747711213615),(255,563001635165888553),(256,14362550369),(258,68725986951245),(261,1008889889078911009),(264,4362526761),(269,106114751782952),(270,97318524297256),(276,1878068120661958733),(283,170428463505427),(284,12282388532),(286,12013690932),(289,12282003542),(291,1878101107352944693),(298,106115624206388),(299,68724174864422),(301,9335115471768526487716),(302,97867541938228),(303,846774597487591476),(304,103365100077108),(306,1711554783766814797),(308,1873545278305673241),(311,6510272597),(313,6715412059134997479449),(315,51681409032233),(317,563003286044246096),(318,106115557187636),(319,1878034033922203674),(320,16980090932),(322,12949997181997993336838),(333,765084727121329560131620798517),(335,1153060609606778932),(336,15385147566805177770004),(339,37782953514402599168942084),(341,1771072098454196133896),(344,1139547607875960884),(345,864795043981426740),(348,1153060604707446836),(353,136353736474676),(355,127242652626247201904205849),(362,968391028141760564),(366,936844939492425768),(367,136903627317288),(370,990895281846394932),(371,24696946767),(372,136903627808808),(376,15384967400829514850329),(385,4990007617582793082260203461935129),(398,1459212463857246212),(409,27716673543),(410,136903694671912),(413,7140121263267862005615655804665865),(419,15053020595190753755202),(420,210015110045743),(421,1333101227520892964),(422,27716534334),(425,980563363679048014214071861308),(427,436884902143926304),(430,15385147560759206051860),(433,139101174472756),(434,1711436586065436741),(437,1657500589095370797),(438,8560244116687334580276),(440,8560266648430977515572),(441,123159664394264),(442,14228693133),(443,10268737590),(444,14942245541958624911366),(448,118757524668456),(450,959350842464444468),(452,12953108532),(453,124805576818740),(454,102769615554113014088409093),(455,819690320177823768),(461,12987985061900783452168),(465,1711436584052023349),(468,80274080735272),(469,14429503620),(471,479135186863242093145582478421381026463748),(473,77380587498732847335899188),(474,9445687834968802623504),(482,968391031631585332),(491,8744716073670656098356),(500,436893149622157344),(505,1787965337627672585),(507,1441187618577842208),(525,8322211925),(544,61313176869252007149931193747896811540),(553,67074571821097),(556,11946467380),(591,47833118089233),(592,990910129816936500),(593,972861641883426868),(602,1044942876696543284),(611,135802303840308),(612,1261054626585796616),(623,1261061224729354257),(650,1112516665537757236),(664,1333095729023189017),(675,139099228020788),(693,127557644099636),(695,1787965337157812228),(697,1823994134176776196),(702,16913186940),(706,139104932864215),(713,16912449560),(716,3449113),(718,3514649),(719,3547417),(721,3318043),(724,3350817),(727,3252517),(729,3252519),(735,3547433),(738,1783483730447679532),(739,14942340130748496445506),(740,1819512527466643500),(741,1842030525603495980),(742,770135),(745,117109934825524),(748,1121520015226945588),(751,3547445),(754,118757524643892),(757,3547447),(771,3547457),(773,106114818875444),(779,3481929),(782,548888),(796,562985691576197168),(803,105563385004096),(814,3514721),(819,3449191),(820,3481959),(823,37480722203630075017445420),(826,517249969381977047726216280651070498684988),(830,3481969),(835,51177427936563469212387987541813526534),(836,136354073264332),(838,83572548050968),(849,135800693096500),(866,1333088032240377873),(868,102762605791365006471888902),(869,15053034108739421585474),(872,138555176222816),(881,25636118587),(884,563000535318634528),(887,139104865665236),(889,3579082704007037354001),(891,202316649603113),(892,83572547723273),(894,1585320401322909721),(899,67074370494502),(901,210014908719159),(921,1121520016569147575),(926,117110941712436),(930,16912687228),(932,1491011),(938,1477224662806372377),(947,123709555384467),(956,436887649513685017),(957,436899197338763296),(966,2535571103424878000936832075292727),(979,202316515500080),(985,1139548160517644476),(996,3383639),(998,3383607),(999,529902414494705247877689942041),(1001,3416445),(1002,563003284903133216),(1006,9298280532616561557657),(1007,563001636306821175),(1008,1130524467246309524),(1011,3383679),(1015,563017030879117392),(1020,50583374045204),(1022,262472306053458114634320543810),(1023,5838921769),(1025,549492487162036256),(1027,196818420293673),(1028,3416405),(1030,436900847076171858),(1033,1139528367697559616),(1047,3023207),(1049,262470492037476332793191841836),(1058,84122639433780),(1060,9187455935386055524416),(1064,24696717357),(1068,3383655),(1069,16980287540),(1085,3449161),(1086,3579091739247529984008),(1088,3579091732649788833800),(1092,16980336855),(1097,19931988016),(1105,1116998822943662096),(1117,208915598639164),(1123,193520556802080),(1129,1711436586065338413),(1137,4612100396326712680473),(1141,51681207705638),(1142,1720481173145075761),(1143,180326417088520),(1144,1477234008789426201),(1146,5839167526),(1156,3984933619668022067232),(1162,180871340654600),(1171,29319845686869884097691656),(1174,2287643984012358393864),(1180,3579091711206761898004),(1184,67074370494505),(1190,136904768676053),(1193,360326455244300296),(1203,1711436586065240109),(1204,47833118023688),(1209,1121531562716569753),(1214,1333091880732508185),(1215,5839118384),(1217,27716673606),(1219,24696946765),(1220,7181361200),(1221,37782953658532082238308398),(1225,68725785624624),(1229,136904298913985),(1232,2951794321361308123144),(1236,59380204961830),(1237,309517049565613613484863782953),(1267,38486128336904),(1268,2535563671855448907461402672087084),(1270,954842291477291049),(1274,9335065929974743187604),(1279,25636610110),(1282,136354408882380),(1286,3137817),(1289,1153027620096835647),(1292,16644759684),(1298,1711436584052072507),(1299,10330559509787811454981),(1302,24025776215),(1323,3579091732649654616072),(1324,229256563753020),(1330,1616826354777866278),(1335,123159329734855),(1338,29319919473846178935898120),(1346,562985691710357536),(1349,25636610142),(1351,25636069431),(1355,655427),(1357,14020088513050138124341),(1367,9335065929974743072916),(1376,124255820685381),(1377,24025776207),(1378,436899746758918176),(1379,118757524668551),(1396,47831977238545),(1399,5839126536),(1406,22951944274),(1408,9187491980684071469249),(1413,436896998315532343),(1414,202315508752425),(1417,9076798003793396162695),(1438,15089733919008555704326),(1442,139102651064473),(1444,1153060607593439420),(1448,138554371571901),(1449,180326148710470),(1450,170428664832050),(1452,24696594449),(1457,1139548160517742780),(1462,210013231112254),(1464,140750441865392),(1469,262470492037476332793527459884),(1471,24696938593),(1479,25636331607),(1480,391859900382519321),(1481,262472003526792244406432153644),(1491,1121515609998917656),(1496,24696856624),(1505,7707625171273014369665196663193646),(1511,227069955334182),(1512,67073900716079),(1523,1819512527936544812),(1524,53332152950809),(1525,24025686067),(1528,68723839262773),(1540,1333091880732491801),(1542,2535563672459985595237813312790574),(1543,120960776315013),(1544,24025980966),(1549,76473708738658527365038268),(1552,1711473419906539573),(1554,56494705102122083274512523221138948116),(1558,999917878962077875),(1565,1783483730447704105),(1567,119688268305299409180672066),(1574,1139528367697477686),(1577,794711),(1578,1580821747216007212),(1583,562985691710455849),(1601,1477227411719389189),(1609,15089819494548301324294),(1613,122115602804986445734354997),(1621,1139547610023706840),(1624,47834259243063),(1629,9298203972522743595172)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610775 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11a4029869300a9 0xa441e5806988ce 0x1e743ba804f0052 0x173402080050f26) (w 0xa600280410f26 0x41446384210135 0x167432e88f10736 0x17c2ed85dd0c2e)) (q (w 0x1fc04d86868083 0x17c01f852308be 0x1043ea832f0742 0x1402787710f2a) (w 0x172c00e85c88083 0x17c01f828d052a 0x13c3b887950742 0x1044a9401d800a))) (q (q (w 0x7602f83a1003a 0x183c09387d50639 0x29c1978b3d0ade 0x24e452b8881015a) (w 0x1e543b883cb003a 0x141d0805f007e 0x21ec478401d809e 0xe8c00886990136)) (q (w 0x117c2328833051a 0x81402f803f08fe 0x1061d0852300fe 0x74020813304f5) (w 0xe843ca8771009e 0x3cc0c2401d800a 0x57c0dc823f04ea 0x7203fc50d05b2)))) (q (q (q (w 0x19d200ec02918a6 0x184403f81d3050e 0x11a402981a90d26 0x1dd41e5852308ce) (w 0x1ffc3a8805f0f3a 0x1a6435380c080ff 0xa441098085858e 0x1dd41e5807f0ec6)) (q (w 0x743c985cd0f3a 0xa4010804f000a 0xa662980a2803b 0x74002807f86e6) (w 0x26e0028028803b 0x2c043b0876500d5 0x11ec1e5804f000a 0x742248021080a))) (q (q (w 0x232035c2630e92 0x143b0808d8abe 0x1734010801d014f 0x27c3a3806b08b6) (w 0x1ae010801d012a 0x13a04ac0cd0da9 0x2b6035809f97e2 0x8400283350e9d)) (q (w 0x1b8c428817e8167 0xccc33e84b70692 0x23c34d88590fce 0x11a4233832b00aa) (w 0xcd43a940558b9a 0x124c1c98a9700aa 0x2cc23d85cd08b6 0xf2c224806b0522))))) (q (q (q (q (w 0x8400e8405015a 0x6ac3b04055809e 0x1543ff8021000a 0x1ccc3a7406b813e) (w 0xe4c577408f8ec2 0x11242e6845b0926 0x14047805f080a 0x1ac0108055003a)) (q (w 0x11246078242811f 0x7420280050e9e 0x21a035c06b0042 0x116c2498393152e) (w 0x11241e580878b9a 0x74047806b080a 0x261a035c02100aa 0xb345bd898b0cee))) (q (q (w 0x119c2348859041a 0x2f4440389ab04ae 0xcac0ba852303fe 0x27e040861d011f) (w 0x25405e87330da5 0xe204acbf1013e 0x1d9c22486d3181e 0x28c0668095080a)) (q (w 0x13c002805500d6 0x1d3a00ec01d0042 0x1e1c058833500ba 0x843c987710f2a) (w 0x1407d840d009e 0x2d43a84039803a 0x1e743c480b1066a 0x13c0108c530eea)))) (q (q (q (w 0x7400280fb081a 0xe6002807f0072 0x17c493804104f5 0x1e1c1d084270162) (w 0x13c3c987710f2a 0x10600e80050072 0x1040da8b910f11 0x1fc01c801d009e)) (q (w 0x1f3c3c94039800a 0x75419a801e8083 0xa441958be90f12 0x3ec206853301f6) (w 0x7401c80410042 0x1e2200fc005009e 0x3ac3ba879d0192 0x740028041003e))) (q (q (w 0xdca00fc04f0072 0x7e002801f0136 0xe600f808d0041 0x67435f89ed13cd) (w 0xcac3ff805f0e9a 0x22c3af80390abe 0x7401080050f0e 0x29c0104039803e)) (q (w 0x91c05a4041803e 0x98c1f787490c76 0x156058832b076e 0x7c02a808d0e8d) (w 0x13c01c80410042 0x40402d813e80ab 0xd1c2ca85a901fe 0x16e291807d00a6)))))) (q (q (q (q (q (w 0x16a022c55f0089 0x11ec211842b076e 0x16e022875b0162 0x16a02ec0b10ff1) (w 0x154022805d0eca 0x13c00f80390082 0x31432340418042 0x23436a840b0702)) (q (w 0x1060208021003e 0x11601080050355 0x279c27183290881 0x80c36083a51326) (w 0x1143a78b71033a 0x1e543b0805f0abe 0x11ec02780050ee2 0x2c40108041003e))) (q (q (w 0x2e4402040458072 0x1b4a01cc0450072 0x20430e80bd011e 0x1140478746808b) (w 0x2bba022c0810c3a 0x157c0ce868d0df2 0x38c36a4055817a 0xe4051804500aa)) (q (w 0x7c0278021000a 0x13c5f880398082 0x11648a83408083 0x2f9c33685df02a1) (w 0x5b42918257096e 0x15cc12181650286 0x114026805100ae 0x402022c3970652)))) (q (q (q (w 0x1ff41f98a8b141a 0x10ac0588045187e 0x272022c8e30846 0x1b8c64d85a30776) (w 0x17542ef87e70d3e 0x2c40228233049a 0x1d3c14888e30846 0x7c23d81250082)) (q (w 0x843ca8771009e 0x1e1c00386dd0072 0x1732003c005003a 0x743c5876d00d2) (w 0xe4148801f08f6 0x2faa010c007009e 0xa6c016824d0cd2 0x148c03e80b10522))) (q (q (w 0x1994516402d876e 0xc1418582f10083 0x13041508040808b 0xa44022802d097e) (w 0xe4010802d8162 0x722020c007009e 0x95c175820909b2 0xd4c2d985c717ce)) (q (w 0x1b2c2d4813d1842 0x2a6c4b38b5316b2 0x1a4c30886771176 0x1f423380530bfa) (w 0xb8423d832b0b9a 0x2fc41db861d0522 0x1c02080210a46 0x1e027801f0072))))) (q (q (q (q (w 0xb1421584230305 0x6fc05880110596 0x143b887950f0e 0x13c148847b003a) (w 0x1c01c8213003e 0x1e2c3b680848023 0x11ec00e8011005a 0x13c109801f0522)) (q (w 0x1b6a008c0070072 0x2624064400d801a 0x745f8800d0426 0x18740038039009e) (w 0x1600280110146 0x2a2c5c780ab09b9 0x1a4c34d87e70cfa 0xd342948172800f))) (q (q (w 0x363f382c90e16 0x4d410a83a70121 0x2d143a2401180b2 0x33c06b801a803b) (w 0x24a00dc00505aa 0x7e37b82c902ea 0x8600282810f65 0x14010828107ad)) (q (w 0x111c55789f50fc2 0x33c10080b9080e 0x763a2801d000a 0x860ba805f1259) (w 0x4dc1fd850b0176 0x1eb4368801d0dce 0x76200ec76b0592 0xf044a681fb01aa)))) (q (q (q (w 0xb600287ad07f6 0x743ac803701f1 0x7600287ad005a 0x72016c2c906ad) (w 0x1eb200ec00510b6 0x36a01bc00510b6 0x216c01b86d1003a 0x1064589401d800a)) (q (w 0x1a8c03880150026 0xff425083c505aa 0x70c37280cf0036 0x1f7a00dc0a3000a) (w 0x6c00e876908c6 0xdcc06686e4806f 0x1cf400d83e7006e 0x114a00dc0050386))) (q (q (w 0x6c00e80378a46 0x73c372401b8ed2 0x97200dc0050036 0x1cf201cc23d0186) (w 0x2dc0dd4041800a 0x27fc266845f0d5a 0x1e940218a851006 0xb241d083e90a46)) (q (w 0x4dc00e82630e92 0x1da2021c01b0f42 0x70c02180418082 0x143cc81b1000a) (w 0xe600280388087 0x70c02080dd0085 0x4dc0104041800a 0x6c43d080218592))))))) (q (q (q (q (q (q (w 0x10e002801b0082 0x15841018a130e0d 0x17c2998523004e 0x116002817503f6) (w 0x6c43d08041003a 0x1402187690036 0xb0c02087ff0f32 0xe844a9401b800a)) (q (w 0xc407a83aa8083 0xf2c5d380a30063 0xfec01840438036 0x35435140318036) (w 0x1400d81c30176 0xc43a78211009f 0xc7c5a884a880a3 0x7429984b50716))) (q (q (w 0x14e1b880d5000a 0x6c02881c3024a 0xc43a78037000a 0x9f40054051803a) (w 0x147428f84c705ea 0x86c0054055800a 0x1541b8827d0256 0xe43b0856b0026)) (q (w 0x6c0e182e9024a 0x80c12a400b800a 0x1c1c160805f004e 0xe6002852302ea) (w 0x80c1d288930d89 0x157c0e282ff0d82 0x1c1c16080390f26 0x6c0ba801d0a46)))) (q (q (q (w 0xc43a78761000a 0x2e02180510016 0x49402781c300a5 0x2a00ec0050036) (w 0x2f3a018c01d0ffe 0xe141bb40438f9a 0x1b4c0678409021a 0x13e002801b0062)) (q (w 0x4dc02f832b0081 0x106027801d0016 0x1d442028449010d 0x74018804f0082) (w 0x76005801b0796 0x512020cc530015 0x13ec30581c504e6 0x1d44202855f0a36))) (q (q (w 0xc41c787470082 0x1400d800b003a 0x8e42e980648017 0x6f2005c0050016) (w 0x1b9200dc01300da 0x1da200ec79901ca 0x1d5a018c6e5039e 0x74005878f1616)) (q (w 0x12a00ec0050062 0x134c068801508f2 0x306c5a483b309ea 0x3bc4448281053e) (w 0xa00ac0050016 0x324c3644003800a 0x109c00a87ac8063 0x11ec2b380fb083a))))) (q (q (q (q (w 0x1e3c3b48b0b0f32 0x52402540158016 0x2c27b85050a06 0xeba020c00501de) (w 0x197411b8b6d144e 0xec3e687e70b32 0x2fc2fe86010c0a 0x84c16483f70ef6)) (q (w 0x2c3c78749026e 0x143ab801d0f4a 0x16342cc84de8097 0x107409480730022) (w 0x12ac0bc84a88023 0x1e641648160809f 0x1da4005878f0836 0x17ac00287ad0502))) (q (q (w 0x1d5c00a86fd0cc2 0x143b481c3003a 0x14607a8388802b 0x2c3c7841b0f32) (w 0x12a00ac015000a 0x1da400a87ad0502 0xbc50c404b800a 0x268422d8325185a)) (q (w 0x2dea017c00514ea 0x1e4475820d0652 0xbc23f8175004e 0x1e3c20e841f084a) (w 0x2c1b1805f0f4a 0xb92017c0050742 0x10450c84ad0a82 0x115c12d4041800a)))) (q (q (q (w 0x1060208a0509a6 0x1b1c45181670141 0xd8c001802f0de6 0x1dc50c402f800a) (w 0x107400881290d8e 0x1e6401780a506c6 0x10443d6878f0836 0x1423d80fb0016)) (q (w 0x115c5378c2c8023 0x21f4094809708b6 0x224020831506ea 0x59c03d8035029e) (w 0xc0c09a86c71146 0x104412f84fb0a0e 0x17c23d80fb0016 0xe002800306c6))) (q (q (w 0x4400181691431 0x3ec208802f014a 0x106c3cc847b0f5a 0x141d0800b0f1e) (w 0x743a480150096 0x3c03740038eae 0x46005878f0f4a 0x3c3b4847b0089)) (q (w 0x44005878f0f4a 0xe00e87570006 0x7a456384a30025 0xdb4130400f800a) (w 0x1e1c01682de8023 0x18a00ac00b18a6 0x1b6c2c988450502 0x22a00ec0050016)))))) (q (q (q (q (q (w 0xc00586db002a 0x6dc0da80a2802b 0x7400a81390d7e 0xc005808b0db6) (w 0x2c0084015800a 0x4941408011800a 0x7600285930386 0xbe16481750205)) (q (w 0x7201ac1e902c5 0x151a00ec003005a 0x37c2018005006a 0xd74052838a805b) (w 0xe842448657009e 0x70c0928011050e 0xd600284270006 0xbb41c6818d0695))) (q (q (w 0x12fc30385bf1012 0x122448486610cae 0x109c37482130742 0x5400e8035000a) (w 0xb60168002803b 0x140e181250021 0x164c140801f0023 0x50a01ac0050006)) (q (w 0x1c400d80670092 0x1400181c3024a 0xb8423d87dc8037 0x11613780a28083) (w 0xd429980030082 0xea40304035802a 0x44c206821d01de 0x49400885150a3a)))) (q (q (q (w 0x7c002800b0386 0x11ec00e80350416 0xcec477401d8006 0x18fc3e486170caa) (w 0xc5c1a385a915fa 0x20340d7846108ba 0x204c1db832b002e 0xe8400d80e50146)) (q (w 0x11ec3a4800b039e 0xc00e8081002a 0xae403d4017800a 0x156c1b182b10602) (w 0x1402886d48037 0x5400e8017008a 0xc0168040802b 0x1400a86d3071e))) (q (q (w 0x106c01540158052 0x761408564802f 0x145428c82e108f6 0x44092800b0386) (w 0x8400fc0050006 0x21ec3aa4021802a 0x1bdc562867b079a 0xe84005874d026e)) (q (w 0x5400f81f50426 0x7ec008401f8042 0x65c1da4021800a 0x1400580210ab6) (w 0xa401c87908053 0x86005875f0042 0x7600281fb0039 0x1454070801108f6))))) (q (q (q (q (w 0x1400581250386 0x14ac38340298006 0x107c2128b7b1066 0xa74087827e805b) (w 0x15bc2f985c90b42 0x1b2405780a906f2 0x8c019880908be 0xca4197820d005a)) (q (w 0x17c3bc803f004e 0x20bc25940238742 0x8c013c4c116fe 0x8e002802102ea) (w 0x8143f7845f0f19 0x148c1d081df04f6 0x8c21385230e0e 0x860108175004e))) (q (q (w 0xa200dc0050035 0x5400187490042 0x6c0ab4021803e 0xc00f87470016) (w 0x6c3ac40238042 0x19f44768bb0804f 0xc431686330fce 0x9ec0ef845f068e)) (q (w 0x8c0138523040a 0x1d240fd83890076 0x2c3a683a10ea6 0x84001801f0e8e) (w 0x8e2001c005002a 0x140ad4015800a 0x860028280803f 0x44a011c0050565)))) (q (q (q (w 0x141c54027800a 0xb600284588053 0x1762018c0050a29 0x142f24033800a) (w 0xe600282a6806b 0x73a01dc0050385 0x14038403f800a 0x2600280088083)) (q (w 0x32a022c00502c1 0x141c74049800a 0x1600283888097 0x2c092803112e5) (w 0xfcc641404f8076 0x17242e283290ae6 0x1484385405193d2 0x14e01084d316c6))) (q (q (w 0x156114836504d1 0x14a41b587a70cdd 0x17f433b8b0d09ba 0xb24017827708a6) (w 0x42017c7490426 0xbc00187a10042 0x1e8202bc0030f46 0x1e8c02b87630036)) (q (w 0x7428c401b8006 0x1e842858011024a 0x3d4002401d8006 0x742298763000b) (w 0x6e001801b0a46 0x2c20680310175 0x2e43d081250076 0x1e4c3ff801b0006)))))))) (q (q (q (q (q (q (w 0x4a00dc0030036 0xc9461680e90092 0x154c22d84e70962 0x7642c87e70aae) (w 0x19dc5ac800f0d8d 0x1043b482c9003a 0xec01f840105be 0x3e00d81b30dca)) (q (w 0x11ac612817d0509 0x11c265837d1352 0x14c0778b630d12 0x1e941f380211112) (w 0x13a427385210aae 0x1da416485530a52 0x2c3c787ad007a 0x6cc3a48003001e))) (q (q (w 0xdac62a401d8036 0x2164006867d03fa 0x18b431986070bd6 0x155c275801d0c6e) (w 0xf9c0018a8f0aa6 0xf43b482c90f4a 0x3600d81b30f5a 0x1ab42f580210089)) (q (w 0xf43b482c9001a 0x3600d81b30f5a 0x76419823516a9 0xb9c19e849d1581) (w 0x21ec1cb83291586 0x1aa433e86a70cce 0x7421180748043 0x19f41b582650042)))) (q (q (q (w 0x181c2f588090fa6 0x1a94354817b02fa 0xb242a987070d5a 0x1e3c29187a50e92) (w 0x262c0e3401d8016 0x143b4402193d2 0x6cc01d800d003a 0xbc002c00f0036)) (q (w 0x3e36887ac801b 0x1c1c2758a651821 0xf42c28768803b 0x6c001800d001e) (w 0x3e1cb8b0c801b 0xbe00280370019 0x10a01bc0830ebd 0x1441ea403d82ea))) (q (q (w 0x7c000831b015e 0x25f41068c3b0b5e 0x184431684c90a62 0x17c01e85950b6a) (w 0x1e943b4803f0dca 0x5d400580370e92 0xbc4a082cf059a 0x1400d800d0a46)) (q (w 0x4c00c801e8003 0x83461d80f50b5e 0x10c2da853112fa 0x1d9407780e50daa) (w 0x250416680011336 0x34291801b02ea 0x1bba000c005005e 0x262002c57d002e))))) (q (q (q (q (w 0x8429c400d8406 0xb3434986771316 0x32c4233898302f6 0x1f42e6832b11ea) (w 0x1e942be83b70a46 0x2c3cc86ef0f1e 0x7200bc0010e92 0x212431c82c9001a)) (q (w 0x7e06e875e801b 0x260c16686931785 0x1f465881e508ce 0x37401185cd0656) (w 0x148c006801f076e 0x2ec2ac855f0afa 0x44018828701c2 0x2c01d8017024a))) (q (q (w 0x400d80030e92 0x1d841608032801b 0xac0ba8195003a 0x3400b87ff0146) (w 0x32ea000c01b0002 0x474014400d8016 0x6cc3ab401785ba 0x6e00180010ea2)) (q (w 0x7600080e50da5 0x296200fccab0eb1 0x302415585b705c6 0x1374267803913d2) (w 0x3e109805f001e 0x4044be88d30049 0x19e42cf85bf0fa6 0x4c00c800f0d06)))) (q (q (q (w 0x1b8c4ff834901ea 0x3e291821300be 0x10741c68a250071 0x13740b883930926) (w 0x19f44be8193161a 0x1aa42df88090fa6 0x17c00786ad0d4a 0x1d1c00f821308e6)) (q (w 0x1d5c1ff899b01de 0x1d3400d87530e92 0x1d44239801d0016 0x1ae2007c0030002) (w 0x127c013800d002e 0x12342af84910e8e 0xc4369851d0a32 0xec02781250022))) (q (q (w 0x1d5c3a78c4d0ea2 0x4001800b001e 0x1344b486b8801b 0x1b4c2058009006a) (w 0x3c3ab874f0096 0x2600180010ea2 0xa2c0b882291725 0x317c0c886a50526)) (q (w 0x3032008c5230aa6 0x262c003853b00aa 0x119c00882cb058a 0x84c29185cd12fe) (w 0x143a9874900be 0x3c3a78009001a 0x1600580010e9a 0x5bc35c821515d1)))))) (q (w 0x2400287470abe 0x3c3a78757001a 0x600180010ea2 0x3cc076802d0025) (w 0x1002a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h28 h36 h44 h51 h56 h58 h59 h63 h64 h75 h78 h79 h80 h92 h100 h114 h115 h120 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u56 (R u51 (R u36 Z2653 36) 51) 56)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610775 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1180,Z2256,Z3616⟩,⟨(R u78 Z291 78),(R u85 Z1481 85),(R (R Z2456 u44 44) u64 64),Z3831⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R (R Z1658 u80 80) u92 92),(R u121 Z2941 121),Z3996⟩,⟨Z967,(R u37 Z1960 37),Z3337,(R Z4098 u60 60)⟩⟩,⟨⟨(R u1 Z43 1),Z1219,Z2332,Z3665⟩,⟨(R u75 (R u65 Z446 65) 75),(R u78 Z1529 78),(R u114 Z2580 114),Z3880⟩,⟨(R (R u78 Z718 78) u80 80),(R u114 Z1758 114),Z3105,Z4021⟩,⟨(R Z1039 u92 92),(R u56 (R u36 Z2028 36) 56),Z3445,(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1277 121),(R u78 Z2362 78),Z3722⟩,⟨(R u78 Z492 78),Z1553,(R u37 (R u21 Z2719 21) 37),Z3908⟩,⟨Z830,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3198,Z4045⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2093 121),Z3517,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z162,(R (R Z1340 u92 92) u122 122),Z2387,Z3764⟩,⟨(R u79 (R u75 Z543 75) 79),Z1606,(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3934⟩,⟨Z923,(R u37 Z1907 37),(R (R Z3311 u120 120) u127 127),Z4069⟩,⟨(R u85 Z1112 85),(R Z2167 u122 122),Z3572,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u56 Z1191 56),Z2265,Z3620⟩,⟨(R u79 Z334 79),Z1501,(R (R Z2461 u44 44) u64 64),Z3841⟩,⟨(R u75 Z600 75),(R u37 (R u1 Z1677 1) 37),(R (R u121 Z2945 121) u122 122),Z4000⟩,⟨Z989,(R u101 Z1985 101),Z3352,Z4115⟩⟩,⟨⟨(R u65 Z64 65),(R Z1230 u120 120),Z2343,Z3680⟩,⟨Z463,(R u78 Z1536 78),(R (R u114 Z2589 114) u122 122),Z3884⟩,⟨(R (R u78 Z723 78) u80 80),(R u51 (R u36 Z1771 36) 51),(R u63 (R u57 Z3117 57) 63),Z4028⟩,⟨(R u21 Z1046 21),Z2046,Z3475,Z4158⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1305,(R u78 Z2368 78),Z3747⟩,⟨(R u78 Z498 78),(R u63 Z1560 63),(R u101 (R u85 Z2746 85) 101),Z3916⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R Z3207 u122 122),Z4051⟩,⟨(R u21 Z1080 21),Z2112,Z3524,(R u21 Z1080 21)⟩⟩,⟨⟨Z178,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u63 Z2399 63),Z3789⟩,⟨(R u75 Z547 75),(R (R Z1629 u28 28) u64 64),(R u57 Z2924 57),Z3981⟩,⟨(R u114 Z929 114),(R u37 Z1913 37),Z3317,(R Z4076 u60 60)⟩,⟨(R u21 Z1131 21),Z2181,Z3578,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1199,(R Z2275 u100 100),Z3652⟩,⟨Z379,Z1513,Z2478,Z3868⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 (R u65 Z1703 65) 101),Z3083,(R Z4011 u60 60)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2009,Z3412,Z4122⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R Z2352 u14 14),Z3710⟩,⟨Z475,(R u78 Z1540 78),(R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59),Z3898⟩,⟨(R (R u79 Z774 79) u80 80),(R u51 Z1782 51),(R Z3155 u127 127),Z4034⟩,⟨(R u85 Z1061 85),(R (R Z2062 u100 100) u120 120),Z3495,(R u85 Z1061 85)⟩⟩,⟨⟨(R u36 Z150 36),(R Z1313 u58 58),Z2372,Z3756⟩,⟨(R u78 Z502 78),(R Z1574 u15 15),(R Z2778 u50 50),Z3923⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),Z4056⟩,⟨(R u85 Z1103 85),(R (R Z2140 u44 44) u58 58),Z3546,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z191 u100 100),(R u75 Z1381 75),Z2413,Z3816⟩,⟨(R u75 Z554 75),Z1634,(R u57 Z2928 57),Z3985⟩,⟨(R u51 Z943 51),(R u101 Z1936 101),Z3322,Z4083⟩,⟨(R Z1154 u55 55),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3602,(R Z1154 u55 55)⟩⟩⟩,⟨⟨⟨Z35,Z1203,(R u101 Z2304 101),Z3658⟩,⟨(R Z404 u80 80),(R Z1524 u14 14),(R Z2486 u80 80),Z3876⟩,⟨(R u79 Z656 79),(R u36 Z1725 36),(R (R Z3100 u92 92) u122 122),Z4017⟩,⟨Z1034,(R u56 Z2019 56),Z3434,(R Z4130 u60 60)⟩⟩,⟨⟨Z87,(R u121 Z1265 121),Z2356,Z3716⟩,⟨(R u78 Z486 78),Z1544,(R u114 Z2688 114),Z3902⟩,⟨Z797,(R u36 Z1822 36),(R (R Z3179 u58 58) u64 64),Z4039⟩,⟨(R u85 Z1066 85),(R u57 Z2070 57),Z3510,(R u85 Z1066 85)⟩⟩,⟨⟨Z158,(R (R Z1336 u92 92) u122 122),Z2376,Z3760⟩,⟨Z509,(R u79 Z1585 79),(R u56 Z2875 56),Z3927⟩,⟨(R Z906 u50 50),(R u101 Z1901 101),Z3302,Z4063⟩,⟨(R u85 Z1107 85),Z2154,Z3566,(R u85 Z1107 85)⟩⟩,⟨⟨Z285,(R u21 Z1449 21),(R u79 Z2426 79),Z3827⟩,⟨(R u75 Z558 75),(R Z1654 u92 92),(R u121 Z2937 121),Z3990⟩,⟨Z953,(R u101 Z1941 101),Z3329,Z4092⟩,⟨(R u85 Z1159 85),Z2250,Z3610,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1182,Z2259,Z3617⟩,⟨(R Z296 u69 69),(R u85 Z1488 85),(R (R Z2458 u44 44) u64 64),Z3832⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1659,(R u121 Z2942 121),Z3997⟩,⟨Z968,(R u37 Z1969 37),Z3338,Z4099⟩⟩,⟨⟨(R u1 Z45 1),Z1220,Z2335,Z3666⟩,⟨(R u75 (R u65 Z447 65) 75),Z1530,(R u114 Z2583 114),Z3881⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1760 u100 100),(R u63 (R u57 Z3106 57) 63),Z4023⟩,⟨(R Z1040 u92 92),(R u36 Z2029 36),Z3447,Z4139⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R u121 Z1280 121),(R u78 Z2365 78),Z3724⟩,⟨Z495,Z1554,(R u37 (R u21 Z2720 21) 37),Z3909⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3199,(R Z4047 u60 60)⟩,⟨Z1076,(R u121 Z2096 121),Z3519,Z1076⟩⟩,⟨⟨Z172,Z1341,(R u63 Z2388 63),Z3784⟩,⟨(R u79 (R u75 Z544 75) 79),Z1609,(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z3935⟩,⟨(R u114 Z924 114),(R u37 Z1908 37),(R (R Z3312 u120 120) u127 127),Z4070⟩,⟨Z1128,(R Z2168 u122 122),Z3574,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1193,Z2268,Z3632⟩,⟨(R u79 Z335 79),Z1504,Z2472,Z3854⟩,⟨Z606,(R u37 (R u1 Z1678 1) 37),(R u121 Z3028 121),Z4006⟩,⟨(R Z1010 u28 28),(R u101 Z1986 101),Z3378,Z4118⟩⟩,⟨⟨(R u65 Z65 65),(R Z1232 u120 120),Z2346,Z3684⟩,⟨Z469,Z1537,(R (R u114 Z2591 114) u122 122),Z3885⟩,⟨(R u79 (R u75 Z761 75) 79),(R u51 (R u36 Z1773 36) 51),(R u63 (R u57 Z3118 57) 63),Z4029⟩,⟨(R u21 Z1050 21),Z2052,Z3488,Z4159⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R (R Z1310 u28 28) u58 58),Z2369,Z3749⟩,⟨Z499,(R u63 Z1562 63),Z2753,Z3920⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R Z3209 u122 122),Z4052⟩,⟨(R u21 Z1081 21),Z2117,Z3525,(R u21 Z1081 21)⟩⟩,⟨⟨Z179,(R (R (R Z1366 u11 11) u28 28) u59 59),(R Z2404 u15 15),Z3791⟩,⟨(R u75 Z548 75),(R Z1630 u64 64),(R u57 Z2925 57),Z3982⟩,⟨Z930,(R u101 Z1932 101),Z3318,Z4077⟩,⟨(R u21 Z1140 21),(R (R Z2191 u44 44) u59 59),Z3579,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 Z1200 56),Z2276,Z3653⟩,⟨(R Z400 u80 80),Z1515,(R Z2483 u80 80),Z3873⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1704 65) 101),Z3084,(R Z4012 u60 60)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2011,Z3417,Z4124⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),(R Z2353 u14 14),Z3712⟩,⟨Z479,Z1541,(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z3899⟩,⟨Z794,(R u51 Z1785 51),Z3158,Z4035⟩,⟨(R u85 Z1062 85),(R (R Z2063 u100 100) u120 120),Z3501,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1314 u28 28) u58 58),(R u78 Z2373 78),Z3757⟩,⟨(R u78 Z503 78),Z1580,(R u114 Z2796 114),Z3924⟩,⟨Z883,(R u101 Z1895 101),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),Z4059⟩,⟨(R u85 Z1104 85),(R (R Z2141 u44 44) u58 58),Z3550,(R u85 Z1104 85)⟩⟩,⟨⟨Z247,(R u75 Z1384 75),(R u79 Z2415 79),Z3817⟩,⟨(R u79 (R u75 Z555 75) 79),Z1641,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3986⟩,⟨Z944,(R u101 Z1937 101),Z3325,Z4084⟩,⟨(R u85 Z1156 85),(R (R Z2196 u11 11) u59 59),Z3603,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1213,Z2325,Z3660⟩,⟨(R Z405 u80 80),(R Z1525 u14 14),(R Z2487 u80 80),Z3877⟩,⟨(R u78 Z706 78),(R u36 Z1727 36),(R (R Z3101 u92 92) u122 122),Z4018⟩,⟨(R Z1036 u92 92),(R u36 Z2022 36),Z3436,Z4131⟩⟩,⟨⟨Z88,(R u121 Z1268 121),Z2358,Z3718⟩,⟨Z488,(R u78 Z1545 78),(R (R (R Z2698 u100 100) u115 115) u120 120),Z3903⟩,⟨(R (R Z798 u14 14) u15 15),(R u36 Z1831 36),(R (R Z3180 u58 58) u64 64),Z4040⟩,⟨(R u85 Z1068 85),(R u57 Z2074 57),Z3512,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1337 u92 92) u122 122),Z2382,Z3761⟩,⟨(R u79 (R u75 Z539 75) 79),(R u79 Z1587 79),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z3929⟩,⟨(R Z908 u50 50),(R u101 (R Z1904 u69 69) 101),Z3303,Z4065⟩,⟨(R u85 Z1108 85),Z2158,Z3568,(R u85 Z1108 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1452 21),Z2435,Z3828⟩,⟨Z565,(R (R Z1655 u80 80) u92 92),(R u121 Z2938 121),Z3991⟩,⟨(R u51 Z954 51),Z1957,Z3331,Z4093⟩,⟨(R u85 Z1166 85),Z2252,Z3613,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1187,Z2261,Z3618⟩,⟨(R u79 Z331 79),Z1496,(R Z2459 u64 64),Z3833⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u121 Z2943 121),Z3998⟩,⟨(R Z985 u115 115),(R u37 Z1971 37),Z3339,Z4100⟩⟩,⟨⟨Z61,Z1222,Z2340,Z3668⟩,⟨Z459,(R u78 Z1532 78),(R u114 Z2586 114),Z3882⟩,⟨(R (R u78 Z720 78) u80 80),Z1765,(R u57 Z3111 57),Z4024⟩,⟨(R Z1041 u92 92),(R u56 (R u36 Z2030 36) 56),Z3470,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1282,Z2366,Z3742⟩,⟨(R u78 Z496 78),(R u63 Z1557 63),(R u101 (R u85 Z2736 85) 101),Z3913⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1875 37),(R Z3205 u122 122),Z4048⟩,⟨(R u21 Z1077 21),(R u121 Z2100 121),Z3521,(R u21 Z1077 21)⟩⟩,⟨⟨Z173,(R (R Z1363 u28 28) u59 59),(R u63 Z2390 63),Z3786⟩,⟨(R u79 (R u75 Z545 75) 79),Z1620,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3937 u60 60)⟩,⟨(R u114 Z925 114),(R u37 Z1910 37),(R (R Z3314 u120 120) u127 127),Z4073⟩,⟨Z1129,(R Z2169 u122 122),Z3575,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1195 56),(R Z2271 u100 100),Z3635⟩,⟨Z353,Z1507,Z2473,Z3861⟩,⟨(R (R Z617 u80 80) u92 92),(R u101 (R u65 Z1692 65) 101),(R u121 Z3029 121),Z4007⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1988 101),Z3394,Z4119⟩⟩,⟨⟨(R u65 Z66 65),Z1235,Z2350,Z3707⟩,⟨Z473,(R u78 Z1538 78),(R (R u114 Z2592 114) u122 122),Z3886⟩,⟨(R u79 (R u75 Z762 75) 79),(R u36 Z1774 36),(R u121 Z3137 121),(R Z4031 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2058 u100 100) u120 120),Z3489,(R Z4165 u60 60)⟩⟩,⟨⟨Z141,(R (R Z1311 u28 28) u58 58),(R u78 Z2370 78),Z3752⟩,⟨Z500,(R u63 Z1566 63),(R u56 Z2767 56),Z3921⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R Z3210 u122 122),Z4054⟩,⟨(R u21 Z1083 21),Z2135,Z3540,(R u21 Z1083 21)⟩⟩,⟨⟨Z181,(R (R Z1367 u11 11) u59 59),Z2409,Z3792⟩,⟨(R u79 (R u75 Z550 75) 79),(R (R Z1631 u28 28) u64 64),(R u57 Z2926 57),Z3983⟩,⟨Z936,(R u101 Z1933 101),Z3319,Z4081⟩,⟨(R u21 Z1141 21),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3591,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u56 Z1201 56),(R u37 Z2278 37),Z3654⟩,⟨(R Z401 u80 80),Z1518,(R Z2484 u80 80),Z3874⟩,⟨(R u79 (R u78 Z647 78) 79),Z1712,Z3095,Z4013⟩,⟨Z1016,(R u36 Z2016 36),Z3432,Z4127⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R Z2354 u14 14),Z3713⟩,⟨(R Z481 u14 14),(R u78 Z1542 78),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3900⟩,⟨Z795,(R (R Z1814 u100 100) u115 115),Z3167,Z4036⟩,⟨(R u85 Z1064 85),Z2064,Z3508,(R u85 Z1064 85)⟩⟩,⟨⟨Z155,Z1319,(R u78 Z2374 78),Z3758⟩,⟨(R u78 Z504 78),(R u79 Z1582 79),(R u114 Z2797 114),Z3925⟩,⟨Z894,(R u101 Z1896 101),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4060⟩,⟨(R u85 Z1105 85),(R (R Z2143 u44 44) u58 58),Z3563,(R u85 Z1105 85)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R Z1389 u92 92),(R u79 Z2417 79),Z3823⟩,⟨(R u79 (R u75 Z556 75) 79),Z1647,(R u121 Z2935 121),Z3987⟩,⟨(R u51 Z945 51),(R u101 Z1938 101),Z3327,Z4085⟩,⟨(R u85 Z1157 85),(R u75 Z2205 75),Z3604,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1214,Z2329,Z3661⟩,⟨(R Z429 u11 11),(R Z1526 u14 14),Z2488,Z3878⟩,⟨(R u78 Z714 78),(R Z1737 u50 50),(R (R Z3102 u92 92) u122 122),Z4019⟩,⟨(R Z1037 u92 92),(R u56 (R u36 Z2023 36) 56),Z3437,Z4135⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),(R u78 Z2359 78),Z3719⟩,⟨Z489,(R u78 Z1546 78),Z2700,Z3905⟩,⟨(R (R Z799 u14 14) u15 15),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z3181 u58 58) u64 64),Z4041⟩,⟨(R u85 Z1069 85),(R u57 Z2076 57),Z3514,(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1338 u92 92) u122 122),Z2383,Z3762⟩,⟨(R u75 Z541 75),(R u79 Z1591 79),(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),Z3930⟩,⟨Z920,Z1905,Z3306,Z4066⟩,⟨(R u85 Z1109 85),(R Z2164 u122 122),Z3569,(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1456 21),Z2437,Z3829⟩,⟨Z576,(R Z1656 u80 80),(R u121 Z2939 121),Z3992⟩,⟨(R u51 Z956 51),Z1958,Z3333,Z4094⟩,⟨(R u85 Z1168 85),Z2253,Z3614,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z1189 56),Z2262,Z3619⟩,⟨Z333,Z1500,(R (R Z2460 u44 44) u64 64),Z3835⟩,⟨(R u75 Z595 75),(R u37 (R u1 Z1672 1) 37),(R u121 Z2944 121),Z3999⟩,⟨(R Z988 u115 115),(R Z1983 u55 55),Z3341,Z4114⟩⟩,⟨⟨(R u65 Z63 65),Z1225,Z2341,Z3670⟩,⟨Z462,Z1533,(R (R u114 Z2588 114) u122 122),Z3883⟩,⟨(R (R u78 Z721 78) u80 80),(R u36 Z1770 36),(R u57 Z3112 57),Z4025⟩,⟨(R u21 Z1044 21),(R u56 Z2031 56),Z3473,(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2367,Z3746⟩,⟨(R u78 Z497 78),Z1558,(R u101 (R u85 Z2745 85) 101),(R Z3915 u60 60)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R Z3206 u122 122),Z4050⟩,⟨(R u21 Z1078 21),(R u121 Z2102 121),Z3522,(R u21 Z1078 21)⟩⟩,⟨⟨Z175,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u63 Z2394 63),Z3787⟩,⟨(R u75 Z546 75),(R (R Z1628 u28 28) u64 64),(R u57 Z2923 57),Z3938⟩,⟨(R u114 Z927 114),(R u37 Z1911 37),(R (R Z3315 u120 120) u127 127),Z4074⟩,⟨(R u21 Z1130 21),Z2170,Z3577,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 Z1197 56),(R Z2273 u100 100),Z3641⟩,⟨Z359,Z1511,Z2475,Z3866⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 (R u65 Z1698 65) 101),(R u121 Z3041 121),Z4008⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1997 101),Z3401,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),(R Z2351 u14 14),Z3708⟩,⟨Z474,Z1539,(R (R u114 Z2593 114) u122 122),Z3895⟩,⟨(R u79 Z764 79),(R u51 (R u36 Z1775 36) 51),(R u121 Z3138 121),Z4032⟩,⟨(R u85 Z1060 85),(R (R Z2060 u100 100) u120 120),Z3491,(R u85 Z1060 85)⟩⟩,⟨⟨Z149,(R (R Z1312 u28 28) u58 58),(R u78 Z2371 78),Z3754⟩,⟨Z501,(R u63 Z1571 63),(R u56 Z2768 56),Z3922⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),(R u63 Z3227 63),Z4055⟩,⟨(R u21 Z1085 21),(R (R Z2138 u44 44) u58 58),Z3545,(R u21 Z1085 21)⟩⟩,⟨⟨Z184,(R u75 Z1379 75),(R u79 Z2412 79),Z3810⟩,⟨(R u79 (R u75 Z551 75) 79),(R (R Z1632 u28 28) u64 64),(R u57 Z2927 57),Z3984⟩,⟨Z941,(R u101 Z1934 101),Z3321,Z4082⟩,⟨(R u21 Z1143 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3598,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u56 Z1202 56),(R u37 Z2287 37),Z3656⟩,⟨(R Z403 u80 80),(R Z1521 u14 14),(R Z2485 u80 80),Z3875⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1723 36),(R Z3099 u122 122),Z4014⟩,⟨Z1022,(R u56 (R u36 Z2017 36) 56),Z3433,Z4128⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),(R Z2355 u14 14),Z3715⟩,⟨(R Z484 u14 14),(R u78 Z1543 78),(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),Z3901⟩,⟨Z796,(R u36 Z1819 36),Z3178,Z4037⟩,⟨(R u85 Z1065 85),(R u57 Z2067 57),Z3509,(R u85 Z1065 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1331,(R u78 Z2375 78),Z3759⟩,⟨Z505,Z1584,(R Z2803 u120 120),Z3926⟩,⟨Z897,(R u101 Z1898 101),(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),(R Z4062 u60 60)⟩,⟨(R u85 Z1106 85),Z2152,Z3564,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1447,(R u79 Z2421 79),Z3826⟩,⟨(R u79 (R u75 Z557 75) 79),(R (R Z1653 u80 80) u92 92),(R u121 Z2936 121),Z3988⟩,⟨(R u51 Z946 51),(R u101 Z1940 101),Z3328,Z4086⟩,⟨(R u85 Z1158 85),Z2217,Z3608,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1216,Z2330,Z3663⟩,⟨(R u75 (R u65 Z434 65) 75),Z1527,(R u114 Z2579 114),Z3879⟩,⟨(R u78 Z717 78),(R u114 Z1755 114),(R (R Z3104 u92 92) u122 122),Z4020⟩,⟨Z1038,(R u56 Z2025 56),Z3439,Z4136⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),Z2361,Z3721⟩,⟨(R u78 Z491 78),Z1548,(R u37 (R u21 Z2710 21) 37),Z3907⟩,⟨(R (R Z801 u14 14) u15 15),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3184 u58 58) u64 64),Z4044⟩,⟨(R u85 Z1073 85),(R u57 Z2080 57),Z3515,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1339 u122 122),(R u63 Z2385 63),Z3763⟩,⟨(R u75 Z542 75),(R u79 Z1596 79),(R u56 (R (R Z2882 u52 52) u55 55) 56),Z3931⟩,⟨(R u114 Z922 114),(R u37 Z1906 37),Z3309,Z4068⟩,⟨(R u85 Z1111 85),(R Z2166 u122 122),Z3570,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z290 78),Z1470,Z2439,Z3830⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R (R Z1657 u80 80) u92 92),(R u121 Z2940 121),Z3995⟩,⟨Z957,(R u37 Z1959 37),Z3335,(R Z4097 u60 60)⟩,⟨(R u85 Z1170 85),Z2255,Z3615,(R u85 Z1170 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

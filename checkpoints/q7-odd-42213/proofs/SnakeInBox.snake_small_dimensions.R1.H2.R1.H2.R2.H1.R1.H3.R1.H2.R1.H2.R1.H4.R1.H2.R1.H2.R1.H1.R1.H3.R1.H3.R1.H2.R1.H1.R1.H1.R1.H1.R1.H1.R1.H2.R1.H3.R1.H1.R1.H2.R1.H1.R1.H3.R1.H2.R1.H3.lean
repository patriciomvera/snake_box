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
private def s2613087 : Store4 := (node (node (node (node (node (lf 155653) (lf 5839052807) (lf 3408193) (lf 155653)) (node (lf 47832447000599) (lf 990910679573217428) (lf 3391869) (lf 47832447000599)) (node (lf 385069) (lf 24025546790) (lf 11275075624) (lf 385069)) (node (lf 1107989974220062870) (lf 210014908956734) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 11074084997) (lf 1695939) (lf 3342667) (lf 11074084997)) (node (lf 153933305774088) (lf 136903762043093) (lf 786448) (lf 153933305774088)) (node (lf 3288719399) (lf 24696717360) (lf 13087719478) (lf 3288719399)) (node (lf 11658900734477227950124) (lf 3449251) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 1677795333) (lf 12322848423588720590862) (lf 3293533) (lf 1677795333)) (node (lf 29140078370853) (lf 12839492372788973043788) (lf 2031640) (lf 29140078370853)) (node (lf 3691421747) (lf 1859795) (lf 14227767363) (lf 3691421747)) (node (lf 4228309039) (lf 3178789) (lf 4228309039) (lf 4228309039))) (node (node (lf 46730922074117) (lf 6107619411) (lf 3285391) (lf 46730922074117)) (node (lf 2751782919) (lf 14967070935) (lf 14362632278) (lf 2751782919)) (node (lf 1387141674136010772) (lf 16980599003) (lf 14362083414) (lf 1387141674136010772)) (node (lf 1859779) (lf 3391797) (lf 1859779) (lf 1859779)))) (node (node (node (lf 1335431) (lf 4765294601) (lf 3522881) (lf 1335431)) (node (lf 10256777027746147745798) (lf 52232641470535) (lf 3539325) (lf 10256777027746147745798)) (node (lf 1417261) (lf 1007723) (lf 138549740404776) (lf 1417261)) (node (lf 94905178124558541550665754) (lf 2105592) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 4764803079) (lf 5436448837) (lf 3424597) (lf 4764803079)) (node (lf 1794203) (lf 14967087323) (lf 1335320) (lf 1794203)) (node (lf 12819226791) (lf 1007667) (lf 12214689846) (lf 12819226791)) (node (lf 16980091067) (lf 3211529) (lf 16980091067) (lf 16980091067))) (node (node (lf 79790579942186610048679940) (lf 6510223439) (lf 3440993) (lf 79790579942186610048679940)) (node (lf 99517413531813) (lf 139103053717709) (lf 12080021539) (lf 99517413531813)) (node (lf 3691405331) (lf 16712130743) (lf 786499) (lf 3691405331)) (node (lf 1441187619047702576) (lf 3375401) (lf 1441187619047702576) (lf 1441187619047702576))) (node (node (lf 12147925139) (lf 14698602707) (lf 3457393) (lf 12147925139)) (node (lf 100617059377319) (lf 193520556818512) (lf 1335403) (lf 100617059377319)) (node (lf 99517749035156) (lf 1711436586065690716) (lf 138552827412566) (lf 99517749035156)) (node (lf 5704818693) (lf 3522869) (lf 5704818693) (lf 5704818693)))) (node (node (node (lf 873787397950718084) (lf 180325276221448) (lf 3424585) (lf 873787397950718084)) (node (lf 12282159239) (lf 1540278906820018198) (lf 3441023) (lf 12282159239)) (node (lf 4094009381) (lf 8389501005) (lf 13087703092) (lf 4094009381)) (node (lf 35738222026805) (lf 3227907) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 10134560903) (lf 7315497029) (lf 3359063) (lf 10134560903)) (node (lf 319523) (lf 68725987057755) (lf 524312) (lf 319523)) (node (lf 4362477615) (lf 1666398938913718322) (lf 1597504) (lf 4362477615)) (node (lf 16980091053) (lf 3293463) (lf 16980091053) (lf 16980091053))) (node (node (lf 5570224147) (lf 794705) (lf 3539297) (lf 5570224147)) (node (lf 12148088997) (lf 1826911) (lf 524323) (lf 12148088997)) (node (lf 12148170899) (lf 140754200477912) (lf 2031683) (lf 12148170899)) (node (lf 1597507) (lf 3522857) (lf 1597507) (lf 1597507))) (node (node (lf 14295408773) (lf 1531274456545771588) (lf 3359091) (lf 14295408773)) (node (lf 1384489) (lf 129757943185604) (lf 16912769148) (lf 1384489)) (node (lf 34638307581975) (lf 141304224653533) (lf 16912449632) (lf 34638307581975)) (node (lf 954875284410613892) (lf 3473719) (lf 954875284410613892) (lf 954875284410613892)))) (node (node (node (lf 2483200005) (lf 12175328519692063703106) (lf 3162443) (lf 2483200005)) (node (lf 13745439023113) (lf 9076798002144061571222) (lf 196624) (lf 13745439023113)) (node (lf 12684992677) (lf 16980484269) (lf 12080472116) (lf 12684992677)) (node (lf 68723839311925) (lf 3318163) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 22541666164743) (lf 5436465223) (lf 3490135) (lf 22541666164743)) (node (lf 1368227) (lf 68725987057741) (lf 14362001432) (lf 1368227)) (node (lf 4362477609) (lf 2023603) (lf 876608) (lf 4362477609)) (node (lf 35738356211759) (lf 3473689) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 29138736029715) (lf 1728595) (lf 3506535) (lf 29138736029715)) (node (lf 1368103) (lf 6510338135) (lf 1597603) (lf 1368103)) (node (lf 33538661720085) (lf 8389615707) (lf 117661971955796) (lf 33538661720085)) (node (lf 811075) (lf 3309867) (lf 811075) (lf 811075))) (node (node (lf 30238247673875) (lf 1531274456545656852) (lf 3449251) (lf 30238247673875)) (node (lf 1333091880732491784) (lf 129757942939812) (lf 11274838056) (lf 1333091880732491784)) (node (lf 855784546461073558) (lf 1153060608667254972) (lf 16913465468) (lf 855784546461073558)) (node (lf 712775) (lf 3178813) (lf 712775) (lf 712775))))) (node (node (node (node (lf 9518817198302440767492) (lf 118211393151111) (lf 3440961) (lf 9518817198302440767492)) (node (lf 47832446984211) (lf 972894631594852500) (lf 3416479) (lf 47832446984211)) (node (lf 876603) (lf 16712016041) (lf 11275165736) (lf 876603)) (node (lf 9076653868811560468630) (lf 25636356158) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 13221666949) (lf 1794243) (lf 3359055) (lf 13221666949)) (node (lf 155037179535378) (lf 14564376788) (lf 2031632) (lf 155037179535378)) (node (lf 4228259887) (lf 202317387923504) (lf 116560447045686) (lf 4228259887)) (node (lf 11658900736126696718380) (lf 3514795) (lf 11658900736126696718380) (lf 11658900736126696718380))) (node (node (lf 22541666230281) (lf 14966972615) (lf 3318163) (lf 22541666230281)) (node (lf 29139809902597) (lf 139103053766869) (lf 16912449560) (lf 29139809902597)) (node (lf 3959857203) (lf 1859763) (lf 14228676692) (lf 3959857203)) (node (lf 12819325111) (lf 3227941) (lf 12819325111) (lf 12819325111))) (node (node (lf 46732801155093) (lf 5839151123) (lf 3375473) (lf 46732801155093)) (node (lf 3691372583) (lf 14967038159) (lf 786467) (lf 3691372583)) (node (lf 103915996881045) (lf 16980598971) (lf 14362173526) (lf 103915996881045)) (node (lf 1613893) (lf 3424565) (lf 1613893) (lf 1613893)))) (node (node (node (lf 1597575) (lf 180325276237892) (lf 3547567) (lf 1597575)) (node (lf 10256777044238822162438) (lf 52232641372183) (lf 3359103) (lf 10256777044238822162438)) (node (lf 3288703013) (lf 1941739) (lf 100067638165556) (lf 3288703013)) (node (lf 12819341499) (lf 3162371) (lf 12819341499) (lf 12819341499))) (node (node (lf 2617434119) (lf 6241787981) (lf 3473749) (lf 2617434119)) (node (lf 1564823) (lf 9224371956933029675162) (lf 11274616856) (lf 1564823)) (node (lf 1450033) (lf 811091) (lf 16644489270) (lf 1450033)) (node (lf 12685058221) (lf 3277077) (lf 12685058221) (lf 12685058221))) (node (node (lf 11610988677) (lf 6510223437) (lf 3473761) (lf 11610988677)) (node (lf 95119098552453) (lf 14832804045) (lf 12080930868) (lf 95119098552453)) (node (lf 92484965266054652776169490) (lf 16577650871) (lf 1597536) (lf 92484965266054652776169490)) (node (lf 175926223028284) (lf 3424553) (lf 175926223028284) (lf 175926223028284))) (node (node (lf 14295408787) (lf 14430134419) (lf 3482023) (lf 14295408787)) (node (lf 100616656707719) (lf 193520556802128) (lf 1925283) (lf 100616656707719)) (node (lf 846776247694688404) (lf 1711436586065690684) (lf 876640) (lf 846776247694688404)) (node (lf 11953868503918561476612) (lf 3359031) (lf 11953868503918561476612) (lf 11953868503918561476612)))) (node (node (node (lf 1409359877) (lf 876621) (lf 3457353) (lf 1409359877)) (node (lf 14429642887) (lf 1540282755446259734) (lf 3473791) (lf 14429642887)) (node (lf 7315234853) (lf 8389500973) (lf 116560312827956) (lf 7315234853)) (node (lf 68723839311931) (lf 3252619) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 11208302727) (lf 7315628109) (lf 3408215) (lf 11208302727)) (node (lf 417827) (lf 68725718605909) (lf 548888) (lf 417827)) (node (lf 35737416605737) (lf 2056439) (lf 14227767360) (lf 35737416605737)) (node (lf 1564735) (lf 3375385) (lf 1564735) (lf 1564735))) (node (node (lf 10134659219) (lf 6510223377) (lf 3359079) (lf 10134659219)) (node (lf 11342749829) (lf 53332690034775) (lf 1335360) (lf 11342749829)) (node (lf 12550856883) (lf 136905708339416) (lf 2031811) (lf 12550856883)) (node (lf 565315) (lf 3162411) (lf 565315) (lf 565315))) (node (node (lf 14295670933) (lf 1531274456545771540) (lf 3391859) (lf 14295670933)) (node (lf 1333091880732508196) (lf 129757943185572) (lf 98967321215016) (lf 1333091880732508196)) (node (lf 1396149973036711974) (lf 1153060609606910172) (lf 2031723) (lf 1396149973036711974)) (node (lf 1630279) (lf 3506487) (lf 1630279) (lf 1630279)))) (node (node (node (lf 4630683653) (lf 1695949) (lf 3244363) (lf 4630683653)) (node (lf 153933305790484) (lf 9076770979996205891734) (lf 11274616848) (lf 153933305790484)) (node (lf 15906218149) (lf 1135037413930401964) (lf 16644472884) (lf 15906218149)) (node (lf 68723839311917) (lf 3326211) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 1677795335) (lf 6376005711) (lf 3539287) (lf 1677795335)) (node (lf 1466531) (lf 68725718556749) (lf 786456) (lf 1466531)) (node (lf 3288670225) (lf 2056419) (lf 1925184) (lf 3288670225)) (node (lf 4362592311) (lf 3490073) (lf 4362592311) (lf 4362592311))) (node (node (lf 46730922074131) (lf 5839167571) (lf 3539303) (lf 46730922074131)) (node (lf 30239724216359) (lf 6510338127) (lf 14227767331) (lf 30239724216359)) (node (lf 1387141674136125476) (lf 8389615675) (lf 14227865684) (lf 1387141674136125476)) (node (lf 1614019) (lf 3326251) (lf 1614019) (lf 1614019))) (node (node (lf 47830433718291) (lf 121510599237829) (lf 3187075) (lf 47830433718291)) (node (lf 1044931881915957412) (lf 24025776198) (lf 13087604776) (lf 1044931881915957412)) (node (lf 1107989974220161190) (lf 8255168575) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5839052807) (lf 3277117) (lf 5839052807) (lf 5839052807))))) (node (node (node (node (lf 1335429) (lf 113263053914246) (lf 3473729) (lf 1335429)) (node (lf 47832446984199) (lf 990909030104334484) (lf 3441021) (lf 47832446984199)) (node (lf 10994736881380318609442) (lf 893035) (lf 15771959336) (lf 10994736881380318609442)) (node (lf 4228358203) (lf 210014908956734) (lf 4228358203) (lf 4228358203))) (node (node (lf 13221798021) (lf 1053962173398220994) (lf 3375445) (lf 13221798021)) (node (lf 1269907) (lf 16644776148) (lf 16912449552) (lf 1269907)) (node (lf 11879702695) (lf 1007715) (lf 117659958689846) (lf 11879702695)) (node (lf 12685107381) (lf 3547567) (lf 12685107381) (lf 12685107381))) (node (node (lf 1677860873) (lf 6510223439) (lf 3375457) (lf 1677860873)) (node (lf 10773096719422698307588) (lf 14832853205) (lf 11274616867) (lf 10773096719422698307588)) (node (lf 3557187603) (lf 1728691) (lf 14362001475) (lf 3557187603)) (node (lf 12819292335) (lf 3309861) (lf 12819292335) (lf 12819292335))) (node (node (lf 46732801122309) (lf 14430150867) (lf 3408241) (lf 46732801122309)) (node (lf 3691307015) (lf 1585320401457348688) (lf 1335392) (lf 3691307015)) (node (lf 103366241173668) (lf 2072701) (lf 15772336214) (lf 103366241173668)) (node (lf 5704884293) (lf 3473717) (lf 5704884293) (lf 5704884293)))) (node (node (node (lf 1335443) (lf 180324605132808) (lf 3178821) (lf 1335443)) (node (lf 12282159251) (lf 1540282755446358086) (lf 3383707) (lf 12282159251)) (node (lf 4094042157) (lf 1925347) (lf 12080119860) (lf 4094042157)) (node (lf 9224227824150620029082) (lf 3187075) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 4764917767) (lf 7315529805) (lf 3490133) (lf 4764917767)) (node (lf 1335331) (lf 1810525) (lf 12080021528) (lf 1335331)) (node (lf 35737416622121) (lf 811059) (lf 138550679928886) (lf 35737416622121)) (node (lf 139100905971885) (lf 3211543) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 44533509398537) (lf 663629) (lf 3490145) (lf 44533509398537)) (node (lf 11611218085) (lf 16980353237) (lf 12214255651) (lf 11611218085)) (node (lf 12282405043) (lf 1153058410315186392) (lf 876611) (lf 12282405043)) (node (lf 175926223028272) (lf 3457321) (lf 175926223028272) (lf 175926223028272))) (node (node (lf 117110136283283) (lf 1744981) (lf 3506545) (lf 117110136283283)) (node (lf 819750800968704162) (lf 1859683) (lf 2031651) (lf 819750800968704162)) (node (lf 103366241058964) (lf 1711436586065559612) (lf 1925216) (lf 103366241058964)) (node (lf 14295867589) (lf 3408183) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 2483101701) (lf 876623) (lf 3490121) (lf 2483101701)) (node (lf 14429905047) (lf 9076798002144061571270) (lf 3506559) (lf 14429905047)) (node (lf 7315365933) (lf 13429788191944845393964) (lf 117659824472116) (lf 7315365933)) (node (lf 68723570860085) (lf 3260675) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 13355901063) (lf 14832738501) (lf 3424599) (lf 13355901063)) (node (lf 811043) (lf 53332555767885) (lf 1597464) (lf 811043)) (node (lf 3288703017) (lf 2023651) (lf 14362001472) (lf 3288703017)) (node (lf 35738356244535) (lf 3408153) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 7748434236364146507923) (lf 663569) (lf 3424615) (lf 7748434236364146507923)) (node (lf 12148121765) (lf 6510338139) (lf 1597475) (lf 12148121765)) (node (lf 12282388627) (lf 2056315) (lf 16912449603) (lf 12282388627)) (node (lf 581699) (lf 3244331) (lf 581699) (lf 581699))) (node (node (lf 117110136283269) (lf 1531270608053633044) (lf 3539315) (lf 117110136283269)) (node (lf 1333088032240467976) (lf 127558517031076) (lf 100066832859176) (lf 1333088032240467976)) (node (lf 1396149973036711958) (lf 1153060609606779068) (lf 2031851) (lf 1396149973036711958)) (node (lf 5839118407) (lf 3522871) (lf 5839118407) (lf 5839118407)))) (node (node (node (lf 4630814725) (lf 1679555) (lf 3260747) (lf 4630814725)) (node (lf 1261021641035644936) (lf 9076798002144061472918) (lf 524304) (lf 1261021641035644936)) (node (lf 15906349229) (lf 24696946768) (lf 138550545711156) (lf 15906349229)) (node (lf 68723570810925) (lf 3350935) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 2751537159) (lf 6375989319) (lf 3178845) (lf 2751537159)) (node (lf 1859747) (lf 12839366271999406669900) (lf 876568) (lf 1859747)) (node (lf 4362477585) (lf 2056403) (lf 2031680) (lf 4362477585)) (node (lf 4362592303) (lf 3522841) (lf 4362592303) (lf 4362592303))) (node (node (lf 46732801122323) (lf 6107603027) (lf 3309933) (lf 46732801122323)) (node (lf 3154452519) (lf 6376087639) (lf 14228414548) (lf 3154452519)) (node (lf 1387141674136125460) (lf 1007707) (lf 14227955796) (lf 1387141674136125460)) (node (lf 1630403) (lf 3309875) (lf 1630403) (lf 1630403))) (node (node (lf 30238247673863) (lf 119311307415701) (lf 3219847) (lf 30238247673863)) (node (lf 1044928033423917192) (lf 24025776166) (lf 116559507521576) (lf 1044928033423917192)) (node (lf 1107989974220161174) (lf 25636585566) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 581639) (lf 3309885) (lf 581639) (lf 581639))))) (node (node (node (node (lf 1597573) (lf 5436399685) (lf 3506497) (lf 1597573)) (node (lf 10256632912558071889926) (lf 1761367) (lf 3473789) (lf 10256632912558071889926)) (node (lf 1053944579064430754) (lf 876643) (lf 16644374568) (lf 1053944579064430754)) (node (lf 4094124083) (lf 2105596) (lf 4094124083) (lf 4094124083))) (node (node (lf 1105927) (lf 1679437) (lf 3391829) (lf 1105927)) (node (lf 1532059) (lf 6376104027) (lf 286744) (lf 1532059)) (node (lf 12819243183) (lf 1007699) (lf 12214599734) (lf 12819243183)) (node (lf 139100906021045) (lf 3383707) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 2751668233) (lf 663631) (lf 3408225) (lf 2751668233)) (node (lf 10773132750418740527108) (lf 16980353243) (lf 11275624488) (lf 10773132750418740527108)) (node (lf 3959873587) (lf 16712130775) (lf 14362894422) (lf 3959873587)) (node (lf 35738356260913) (lf 3227943) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 10182981059645083369476) (lf 14295916691) (lf 3441009) (lf 10182981059645083369476)) (node (lf 88858040197222780681601030) (lf 193520556818524) (lf 1925155) (lf 88858040197222780681601030)) (node (lf 103366241173652) (lf 68726792364093) (lf 16644751446) (lf 103366241173652)) (node (lf 5167947781) (lf 3506485) (lf 5167947781) (lf 5167947781)))) (node (node (node (lf 1597587) (lf 180325276237832) (lf 3408201) (lf 1597587)) (node (lf 14429642899) (lf 1540282755446358038) (lf 3408255) (lf 14429642899)) (node (lf 7315267629) (lf 1941613) (lf 12080144436) (lf 7315267629)) (node (lf 1548349) (lf 3195139) (lf 1548349) (lf 1548349))) (node (node (lf 4765048839) (lf 6241755205) (lf 3539285) (lf 4765048839)) (node (lf 303139) (lf 53332555817045) (lf 12214255640) (lf 303139)) (node (lf 3288719401) (lf 679987) (lf 548928) (lf 3288719401)) (node (lf 16980091061) (lf 3277079) (lf 16980091061) (lf 16980091061))) (node (node (lf 1543675923) (lf 6510223437) (lf 3514795) (lf 1543675923)) (node (lf 99517145063557) (lf 16980353229) (lf 12215148598) (lf 99517145063557)) (node (lf 12550840499) (lf 140754200477928) (lf 1597547) (lf 12550840499)) (node (lf 175926223011888) (lf 3506473) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 12147925125) (lf 51132995510293) (lf 3539313) (lf 12147925125)) (node (lf 783718705347707014) (lf 15906414757) (lf 2031779) (lf 783718705347707014)) (node (lf 1499191) (lf 1711436585126035516) (lf 2031712) (lf 1499191)) (node (lf 14295801989) (lf 3424567) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 4630585349) (lf 876635) (lf 3539273) (lf 4630585349)) (node (lf 118209782145159) (lf 8191327264458147414166) (lf 3539327) (lf 118209782145159)) (node (lf 12685025453) (lf 16980484301) (lf 12080382004) (lf 12685025453)) (node (lf 35738221977645) (lf 3293443) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 13356032135) (lf 15906480325) (lf 3473751) (lf 13356032135)) (node (lf 1351843) (lf 68725987057749) (lf 14227767320) (lf 1351843)) (node (lf 4362477613) (lf 2023635) (lf 786496) (lf 4362477613)) (node (lf 4362592315) (lf 3424537) (lf 4362592315) (lf 4362592315))) (node (node (lf 1220629) (lf 6510223377) (lf 3457383) (lf 1220629)) (node (lf 12148056197) (lf 53332690001999) (lf 1335363) (lf 12148056197)) (node (lf 1482805) (lf 1024123) (lf 16913031292) (lf 1482805)) (node (lf 680003) (lf 3260715) (lf 680003) (lf 680003))) (node (node (lf 1237015) (lf 12544200348022960848916) (lf 3252619) (lf 1237015)) (node (lf 1333091880732508168) (lf 129757540286628) (lf 11274813480) (lf 1333091880732508168)) (node (lf 1396146124410372118) (lf 1139548160517701820) (lf 16912449643) (lf 1396146124410372118)) (node (lf 647239) (lf 3391803) (lf 647239) (lf 647239)))) (node (node (node (lf 10000343173) (lf 1925325) (lf 3293515) (lf 10000343173)) (node (lf 153933305790472) (lf 9076798001593970114710) (lf 14362001424) (lf 153933305790472)) (node (lf 8707709976289488437388) (lf 24696946736) (lf 12214337590) (lf 8707709976289488437388)) (node (lf 11658900736126696767532) (lf 3416479) (lf 11658900736126696767532) (lf 11658900736126696767532))) (node (node (lf 22541666164741) (lf 5302181903) (lf 3277149) (lf 22541666164741)) (node (lf 1351717) (lf 12839492374438441861196) (lf 1925144) (lf 1351717)) (node (lf 1466419) (lf 2056371) (lf 16912449600) (lf 1466419)) (node (lf 4228341815) (lf 3244315) (lf 4228341815) (lf 4228341815))) (node (node (lf 29138736029701) (lf 5704933395) (lf 3342701) (lf 29138736029701)) (node (lf 3691323431) (lf 6376054863) (lf 14362001443) (lf 3691323431)) (node (lf 1387137825643986964) (lf 1007675) (lf 16644735060) (lf 1387137825643986964)) (node (lf 1728707) (lf 3375413) (lf 1728707) (lf 1728707))) (node (node (lf 47830433718279) (lf 990910679573217476) (lf 3375485) (lf 47830433718279)) (node (lf 1044931881915941000) (lf 196819158614054) (lf 117659019165736) (lf 1044931881915941000)) (node (lf 1107986125593821334) (lf 25636585534) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5839118407) (lf 3375425) (lf 5839118407) (lf 5839118407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa322bdc1f90519 0x6022bec1ff05ae 0x11220bcc1790672 0x5f20c0c3b708f2) (w 0xd5c1c0457f829a 0x160e12d828e8b03 0x16161b4832704e1 0x5722c3c3270701)) (q (w 0x162e0a0858980c6 0xfaa2c6c48d0861 0x5d41d983eb891a 0x163e03181410136) (w 0x111c2c8c4830901 0x16562c683b28b27 0xfcc1c0832902e9 0x10e41d083a30922))) (q (q (w 0x96c1394597886a 0x166e246848a8b33 0xa5e14b83370539 0xc741b4859108c9) (w 0x10c42468424853b 0x167e24184008b3b 0x122c2d0c48d0889 0xcc22d2c2e90b47)) (q (w 0xf8a238c3a708e2 0x11ac21b45a788f2 0x120c21345a988ae 0x14f22d6c4470b57) (w 0x10c22d7c4f70606 0x113c22645a18b42 0x16c61748407089b 0xdf22d9c59f07c1)))) (q (q (q (w 0xe022dac28d064e 0x12341ff45b78376 0x21e1d680868b73 0x5cc1d6c3eb07fd) (w 0x5040af45bb839a 0x16fe194837c8b7b 0x114c2e0c48d08c5 0xe661cc83b08b87)) (q (w 0x8641ec8443083d 0x8fc2da43b1820a 0x4141ce83da847f 0x161e2c3828c87b7) (w 0xf822dac1af06e9 0x154c00845c58906 0x113c1f3455389de 0x17262d682ea8b8f))) (q (q (w 0x5e22e5c1af02cd 0x16e424545cd81d2 0x17262e482788b73 0x3f22e7c44f0859) (w 0x114a2e8c0b70172 0xd741c045d3891a 0xf661ec81048bab 0xdfa245c5c10915)) (q (w 0xd2c0bf45c18b72 0x172e0a685ca8baf 0x12122ecc3ad0395 0x6ec0b945a78b4e) (w 0x6ec2ec81728bb7 0x167e2cf84808bb3 0x17761e584790805 0x161a2efc32f02b9))))) (q (q (q (q (w 0xe841d184910872 0xb640b983ef07e6 0x11e421a45878376 0xa342f0c491086b) (w 0xca419785b70bc7 0x10422c3c2d90b0e 0x179e22485e588f2 0x17ae17485e9841e)) (q (w 0xe421f7c47907dd 0x17b600183d508ee 0xbc417a811b0635 0x17be0d681068237) (w 0x119c1e5c4790795 0x69e0d385ee8be3 0xbac2c9c59306d9 0x17ce0a681688bdf))) (q (q (w 0x103a2fac2d90519 0x16ea213c4270906 0xb1c15545bb8376 0xc5c17940a98152) (w 0xb1e0a081728557 0x6a60d481b1020d 0xe6a0d8c5a30701 0x4640834381873a)) (q (w 0x15fc0b481670386 0x11341724119829a 0x163423f439b892a 0x10e62278438873b) (w 0x54c08345f787e6 0x17ee03785ca8bf3 0x10c41d3844505cd 0xadc12d83a7851a)))) (q (q (q (w 0x17f60dd82c68863 0xba22ffc35706d9 0x96c146460184a2 0x5742d981ca8c07) (w 0x181612882ea8b67 0xd322c9c59305cd 0x17dc0bb434d8542 0x181e189836a8bef)) (q (w 0xf3c304c44f0829 0xef61d283bc8c17 0x95c174460d8142 0xdb419382728c1f) (w 0xe841d18485085a 0xa1d1c3e307ce 0x9ca1c8c3930722 0xcbc1c9c3a10852))) (q (q (w 0xe8c1b6815d090a 0xf8e03181990743 0x592118c23106d1 0xe941e84429829a) (w 0xfd61d283f487a3 0x944107442d82e6 0x16f2309c0470c23 0xe941f445bd80c6)) (q (w 0x17b62f6810487d3 0xbaa30ac0d50851 0xe8c0ae46178bce 0x66403183a38652) (w 0x13dc27983e387c6 0xf561ea81048c33 0xda230dc32d02e5 0x109423f8273064e)))))) (q (q (q (q (q (w 0x187e023820c8c3b 0x41a20dc41b0431 0xdba0d2c1ab034a 0xc9c1b6459f8b3e) (w 0x11a623584688c43 0xbac19186238896 0x189e2f3820a8c4b 0x18a62da833f02d5)) (q (w 0x18ae1f084830769 0x102419183a508dd 0x18b6031815e874b 0xee4209c46b0825) (w 0x1844318c0a10c5f 0x6041754633808e 0xc6417946358142 0xbd40f182748c6f))) (q (q (w 0x18ee2d583b48c73 0xa31ec2b504e1 0xf7a1c5c38d0716 0x11ac1e6438d8b1a) (w 0xa4231fc3b9079b 0xb6421845f78bee 0x2bc059862c8863 0xede23c83b68c83)) (q (w 0x96c2fa46438806 0x17c02080a08c8b 0x19260f782f48c8f 0x27a325c047013d) (w 0x17c050464d8c86 0x194615083528c9f 0x12040ae832906d9 0x5721cfc39f07c2)))) (q (q (q (w 0xba21f0c3bb0b8e 0x171e14984818b42 0x282317c62f013d 0xb6427f4653808e) (w 0x1ac05280548cab 0x196624683c88caf 0x676189819d06d5 0x3da32dc0d702d1)) (q (w 0x994141465d8be2 0x198602380f68cbf 0xe1617d83250709 0xa44331c32b05f5) (w 0x199e12a820e8ccb 0x19a61be848b0641 0x9ca335c4790921 0x1162336c5830b3a))) (q (q (w 0x16a4148466f889e 0x19bc20a46718602 0x19be19582fe882b 0xc82339c47908cd) (w 0x1674148467588c6 0x167612d81f90b32 0xbea33bc34906a5 0x19ac22a4679864a)) (q (w 0x19a61ab86688cd7 0x114a22bc46b08ad 0x19cc20844538cb2 0x11ae33782908823) (w 0x5b2053c0a70319 0xbda00fc01f0042 0xd0c0b24021861e 0x19661a18168831b))))) (q (q (q (q (w 0xc021c0c3810005 0x4a40bf467383f2 0xe0a094c14d0afe 0x1044107467b8b72) (w 0x5e233ec2550642 0x102233fc0d90366 0x4a408c44098816 0x102e0fc86708233)) (q (w 0x1152335c66b0705 0x96c336445588f2 0x19b609d849c88f3 0x3b2338c35706fd) (w 0x77410240ed8172 0x7c60ed81f0840b 0xc6a077c0b901dd 0xd242bf431b8616))) (q (q (w 0xd361a3834c8aff 0xc52328c3470ca1 0x2c40734315860a 0x52e059814a81cf) (w 0x3120f5c1d303d5 0x2bc06340c5815e 0x8fe16f823e818f 0xa1cbc3970005)) (q (w 0xe54001438f871e 0xe561e981048007 0x52a082c3d70209 0xfdc0c4414b87ba) (w 0xf4e20c82188313 0x8621ebc41d0431 0x108410c43dd883e 0x90621182408433)))) (q (q (q (w 0xcc21fbc4730661 0x1234120433188ea 0x62624181888483 0xeea1fbc48307ed) (w 0x11ec1ca43bb889e 0xf4e23d83d2872b 0xf0a1c7c47d071d 0x11dc1e343c388ee)) (q (w 0xe2308002878f 0xf5a082c4610209 0x110c22043d788c2 0xe5e22183968833) (w 0x421eec44307b9 0x77c00842218442 0x76e0ed801083bf 0x4220ec4d50021))) (q (q (w 0x744008441f8a9e 0x7760ee801083a3 0x420f0c1e10021 0x88c008421d843a) (w 0x108627d80108447 0x42211c5430021 0x155c00844418a62 0x113e2a380108887)) (q (w 0x42230c5210021 0x152c0084473896a 0x46288801088eb 0x892007c00f0449) (w 0x1c112447789b2 0x2e0058224800f 0x1072112c4eb08ed 0x13a420f441d815a))))))) (q (q (q (q (q (q (w 0x74626b81d0883f 0x10820f0c0bd03c1 0x13742114421898e 0x110626984408847) (w 0x113a221c4f10885 0x133c230444f89c2 0x11ce254847288c3 0x4223ac4e508e9)) (q (w 0x50c2f640118996 0x3c2a94477828a 0x11ee2ba80070016 0x84223ec5970b05) (w 0x18ec13c448384a2 0x185c108448d8142 0xe861d183a0896b 0xd461a382a106a1))) (q (q (w 0xe8e06e80e10bd9 0x1752267c0790721 0x93c10c44d585aa 0x5c407b44d98492) (w 0x4e40e744dd813e 0xb8413480a889d7 0xef423740a986c2 0x9ac047805486c3)) (q (w 0x15603480a502a2 0x2961e883bd09b9 0xeba26ec46f0641 0xc52045c08b0006) (w 0xb9a1d7c3dd08ba 0xabc16a84d50b46 0x1e40a4817488bb 0x13ee15782708293)))) (q (q (q (w 0x144615782d505cd 0x4160d0810507f5 0xa02001c0030755 0xb8423d41a180e6) (w 0xfee14c83ab85c6 0x1c005800f0881 0x11ee187831c8883 0x133a127c24f05d5)) (q (w 0xadc17544cf80fa 0x14c618483688a43 0x14c21adc35b06d9 0x4341b74531860a) (w 0xd6e0c9835a86df 0x282001c00300cd 0xbea033c03f00c2 0x11c07a4543847a))) (q (q (w 0x10fc02d82c08a8f 0x152e20d83d70722 0xdf22a7c2650509 0x6dc0e5455785b6) (w 0xe02780028bab 0x14602d805104e5 0x155a1b7c10f06dd 0x1cc14245ed864a)) (q (w 0x2540c1461784ca 0x110629d84408c77 0x27a340c35f06fd 0x64c2ea46838302) (w 0x4b409983d88bab 0x1c005844e8d0b 0x842343c565001e 0x177407b46898bce))))) (q (q (q (q (w 0x17a417545dd839a 0x1a2e0e181068bd3 0x84233dc67b0399 0x3d2346c3b90826) (w 0x96413840f581be 0x1a460e083d88d1f 0x1a4e03b81f3052d 0x116a34ac3570b25)) (q (w 0xb541ee469787ea 0xb5420d469985b6 0x97427d469b85b6 0x994150828089f7) (w 0x3dc31f809e8d3b 0x102405281cc8c7f 0x1a8615b82e68d3f 0x284351c18105d1))) (q (q (w 0x1a2634482e48d4b 0x1a9e1ff83eb02e9 0x66c189859f039d 0x1aa606f85dc8b3f) (w 0x16b617385ad04e5 0x732355c59b06fd 0xdf22e0c3570b82 0xd5c1be46ad8b46)) (q (w 0x1ac60f982948d5f 0x5ca2a1c54305d1 0x5da359c1b901c6 0xf541cb84cf01ca) (w 0x8e417d46b587b2 0x74c10545438a86 0x6641b546b783aa 0x1aee03b81788d73)))) (q (q (q (w 0xc7235ec3570539 0x12541c146bf88d2 0x1b0e23483208d83 0xa3a33ec1f90cf9) (w 0x15ea2d0c2e70b42 0x78c01046c58b1a 0xa6412182048043 0x7dc17d46c78536)) (q (w 0xc8431182ea8d93 0x19be337857a8d97 0xd141bb82ef0509 0x1b02177c167067e) (w 0x10c2360c57b0872 0x1d432d46cd83f2 0x1b46132829a8d9f 0x1082369c0690841))) (q (q (w 0xb9a03ac07500da 0x8fc12041b18362 0x8fe2cd858d03ea 0x1afa120c5a905f5) (w 0x16a417f46d5861e 0x1b5e245831c8b53 0x199232dc06f0cb5 0xee2332c58d0ba6)) (q (w 0x17841be46c38d86 0x6ae0d586148db3 0x1b42205c25b0815 0x1bc36946db812e) (w 0xb4c13085a08da7 0xdbc0e746dd8562 0x204148436f8336 0x9fc01182808dbf)))))) (q (q (q (q (q (w 0xb640dd85968dc3 0xfdc247837e8b2f 0xd5c0ec81d70282 0x3440b641d78376) (w 0xa64121829a87ef 0xd1c15082988487 0xa0411a82828dc7 0x66435381ca846b)) (q (w 0x16de1ab85b68503 0xd614a80350531 0x1a9e0498203052d 0xd1c13282a10069) (w 0x1b9e1a383528dcb 0x1ba622d83f50bb5 0x16da2c3c0df0b0d 0xcf41ba46eb85b2))) (q (q (w 0xdd60cd8606867b 0x181e0a081bb02e9 0x95609e82550641 0x1ada08ec11d0635) (w 0x75417d84590c12 0x179420141d983b2 0x152412881d88637 0x1ade09c83208c13)) (q (w 0xa52376c5a50705 0xb8414c4205840a 0xd2c0c1426984d2 0x1bbe1a2817c8307) (w 0xbd2378c0d10be5 0x6640e546f384fa 0x3440a781648deb 0x8cc1538218829f)))) (q (q (q (w 0x6fc0e083b08def 0x17403283808df3 0x2c00784728df7 0x572239c4bf000e) (w 0xb642bd447788ee 0x182c10846fd84b6 0x1a2e06a868a8dff 0x14c048806f0839)) (q (w 0x198422982fc883b 0x2c437884c50272 0x17a220ec41d016a 0x1074268470184a2) (w 0x139c05681a4883b 0x1c0e20e83490252 0x59427380ad0d15 0xd24094814d0e06))) (q (q (w 0xbfa056c41d0afe 0x174c05a80b103f2 0x2b605684a6883b 0x139e05780b10a8d) (w 0x282056c0ad09d9 0xc0c1a740438086 0xfc422b82fc8a8f 0x2d405980b10bb6)) (q (w 0x2b605684cd09a2 0xc82266c66b05f9 0x94419044d18be2 0x17c618183528bb7) (w 0xdf211bc23703e1 0x6ec1bf466b85a2 0xd5c16c837c8d17 0x2d405882fc8e07))))) (q (q (q (q (w 0x2d615b85988163 0x139a2ccc6ad05c9 0xad41274705879a 0x151e1a48546849f) (w 0x1112383c2a30ced 0xb6412882e9083a 0x54c053441d89c6 0x2b432084c8814f)) (q (w 0x11c37f84e68c83 0xa0c0f184e304a2 0x137c150826500ae 0x2bc059815f083a) (w 0x2c2056c0ad0992 0x1c141f240af8ba6 0x194426f40ad815a 0x2b42628303083a))) (q (q (w 0x2bc1ef40ad894e 0x2b432084da815f 0xdca056c4a7015e 0x940f840af859e) (w 0x2b605684ec804b 0x1b6a058c2650dc5 0xc1437b40b38696 0xdce18283ae859f)) (q (w 0x8fa1d7c1370b3d 0xb64360423f85be 0x8fe123823e87cb 0x107615782b50431) (w 0x160a253c0950a3d 0x132604184c58db2 0x160408a81850d21 0x164424a853106d2)))) (q (q (q (w 0x15ec05684330872 0x2b43048085072e 0x7a412d84c9098a 0x96c362847f06da) (w 0x9c4362842486d3 0x1b7a1b4c25b06d2 0x11c0fc809d0b2a 0x1ec14844c58102)) (q (w 0x160a264c1f904c6 0xbf226dc09b0b2a 0x7e417d44df8c36 0xa3e03d828e89c7) (w 0x9c2273c1f90521 0x16442d582bb0462 0x31e1e080c689db 0x16560a081990bb1))) (q (q (w 0xdca090c1210641 0x167e18e8321021e 0x2222ecc5a506f9 0x2260ba81730056) (w 0x5ce1ae82dd06f9 0x2b416e82df0761 0x19060a185888c37 0xb9a1a0c3410509)) (q (w 0xe8a348c2e90456 0x2b41c543a3815a 0xe3e056838e8717 0xe421c0c0ad0701) (w 0x2b41cb4391815a 0xf6605683d8872f 0xf521edc0ad07b5 0x2b41ca43d5815a)))))))) (q (q (q (q (q (q (q (w 0x22e056808a872b 0x1a121d8c0ad0761 0x2b40824685815a 0x152e056854a820b) (w 0x133a001c0ad0005 0x2b435a44cf815a 0x1b6e05686f88d6b 0x1bea23bc0ad08ed)) (q (w 0x9141d840ad815a 0x1bde18186768dc7 0xf6237cc3d7087d 0x7f417f46fb872e) (w 0x129612984a48dff 0xf1606283970789 0x39e1ea83c701cd 0x16b21e3c2df0705))) (q (q (w 0x136a2d6c2d3055e 0x2c23a47058102 0x1c262b6800f000e 0xaf2385c3810431) (w 0xf1215ec3d3087a 0xf160ad815d0032 0x106a043c38f010d 0x17e2386c2d705a6)) (q (w 0xd240bc817d01d2 0x1c3e0f2870a8bf3 0x1c460a0808102e9 0x87c178802505e5) (w 0xda2012c30d0616 0xb1a10fc35705b2 0x96c1f242f181be 0xf96031809c86d3)))) (q (q (q (w 0x92389c3bd0139 0x99410240258ca2 0x19a2102c3470dca 0xc4c1d8466984a2) (w 0xc0422986608e2b 0x1c5e19684e288a7 0xa4a2dfc5bf02b9 0xf6a38cc2d90b2e)) (q (w 0xf8a38dc191032e 0x942b2471d856e 0x15960fc866e804b 0x11ae100808508d5) (w 0x21a0b2c33902c9 0x6cc35d408780ba 0x3b401b80b28cdf 0x174c2b2403781de))) (q (q (w 0x5640e740b38b1a 0xde150803681db 0x111419285d309c5 0x3be12882e90bb2) (w 0x942b6856585b2 0x5d402783c4804b 0x3940a082f102ba 0xd5c0cc85fd06ea)) (q (w 0x164424b83e907ea 0xbc60dd8671091e 0xdd606f80810815 0x9601283030a09) (w 0x78c10884110bb5 0x134407c80bf05ee 0x4e4186830b008e 0x12fc128853b004a))))) (q (q (q (q (w 0x2fe2f1837c804b 0x1244195845509c5 0x2fe0fc837d017e 0x1372012c0250ad9) (w 0xbde12881cf0812 0xc2e33885b90391 0xf52186c041099d 0x1e404d440b899e)) (q (w 0x12fe0a1815a8823 0x195a268c01b0005 0x99e1338155011a 0x842282c1b70d01) (w 0x1fc1c0453b808e 0xc4c36d456d80f6 0x195e09b81c88bc7 0x1aee190810f0639))) (q (q (w 0xf5e1eb843f057d 0x15c378443f845e 0x8ec11e820a8e3f 0x6f40db83d8847b) (w 0x1c8e33c837e8e43 0xc02276c25b09d9 0x1c9e0bc872581b2 0xdf4394c32505f9)) (q (w 0xe541fc819e8e57 0xfe6072846a833f 0xe42235c1e904f1 0x942ba472d80ca) (w 0x8ee11d8320804b 0xdf21e3c721078d 0x2721aac37706aa 0x96c13a82910412)))) (q (q (q (w 0x52e1cb814a8aeb 0xb7c1ab84ed0431 0x7d4385472f85ba 0xe0a399c1e90e63) (w 0x3e239ac72b0cfe 0x11c200cc0130032 0x58239bc309060e 0x21a39cc0c1032e)) (q (w 0xf4a043c4b300ca 0x8bc15f843d03ea 0x10f6119831487a7 0x1cee15d82b30835) (w 0x1cca25fc195097d 0x41a0fdc1e503f6 0x9408c4107804a 0x6a601281a88233))) (q (q (w 0x46a0d2c0250349 0x940d3411b804a 0x1e0128006834f 0x3a005c0250015) (w 0x942fc400f804a 0x17e60488178804b 0xc7a399c1b907b1 0x3c210473d88d2)) (q (w 0x6bc1fb473f800e 0xf1408581c88e83 0x65c1ec43c582b6 0x18c28b47438322) (w 0x2dc0b447458976 0x34421447478176 0x7140e181068e93 0x32606484288387)))))) (q (q (q (q (q (w 0x862214c00b0e7d 0x1444348856d0472 0x75416c806105d2 0x17e607585f88473) (w 0x11d2387c1e90e1d 0xe0239fc08d0122 0x17323a5c05b00c2 0x1c841bf45cd838a)) (q (w 0x6761ab819d0e9b 0x1cea393c1b30e4d 0x9c402e80650722 0x444062473b84ea) (w 0x1d46115820a8e9f 0x1d4e18380d905f9 0x1d56048808d0aa5 0x145a3abc6230641))) (q (q (w 0x8e414647598aca 0x96c21c844d0b06 0x1c7e38f87588473 0x7140e181a50191) (w 0x13bc3aa81790193 0x1a4037855301d6 0x3240bd47598de2 0xd240a681a501d2)) (q (w 0x9d4010836a8eb7 0x139c21985ab0b22 0x13c405e835704b6 0x63c0d781630eb6) (w 0x1c7c378874900ee 0x2e406440218eb2 0x534010857f02fe 0x18e2010c7590692)))) (q (q (q (w 0x1994212830301a6 0x4428d825b03f2 0x1dc010871f0122 0xd240bd81550686) (w 0x2ae05580210a36 0x10e422b84950e55 0x145c16c8583086e 0x8405580d900ee)) (q (w 0x6cc1b485168157 0x2ae05581790042 0x116421c86450a2d 0x2ac06c81f90602) (w 0x33431b40218042 0x3262d486de8157 0x58e16c85970b05 0x14f21b4c0810981))) (q (q (w 0x13c6295856f02c6 0x13c22cbc637020d 0x86010852b06d2 0x69c0a7818d0b2d) (w 0x3fe07e80ff024a 0x11ba092c2b7043d 0x174407f414f8812 0x1c4c21d40ff81a2)) (q (w 0xbcc0118236843f 0xce40b4802385ea 0xa8c1a94237866a 0x9b418180d1046e) (w 0x1c52010c021050e 0x53c0e643538622 0xdf419284e286d3 0x10dc21c8457092a))))) (q (q (q (q (w 0x145c271c2d90dfa 0x732010c02109e3 0x1a3404f45978262 0x17460f283d68b53) (w 0x10e422b84950709 0x7fc16f828d086e 0x115c38b8174870b 0x139c21d843707ea)) (q (w 0x16dc2f08602886f 0x8622dbc2df03ea 0x10e427345e18ada 0x50412d817507e6) (w 0xfa41e246038376 0xacc38743c58812 0x10bc244873b0bfe 0x21404185b7078a))) (q (q (w 0x66412d81bb0c06 0xfe405645b78282 0x1cbc22b843902ba 0xfb41f883f30b8a) (w 0x6640dd817508fa 0x173c2ba40ad8282 0xf7c1f3858d0776 0x960e1802487cf)) (q (w 0xb642ff839d0b05 0x21c1c9439d856e 0x10c42ff802d090a 0xe7415b819904b6) (w 0xf1424b40878332 0x58c0dd86eb0056 0xe8402e81410b2a 0x21e04382b70332)))) (q (q (q (w 0xf6c387841d04e1 0x65c0c886b309aa 0xf141fa85ab092a 0x21421d84330872) (w 0x1c6432283850106 0x504078825b0376 0x147a041c1f90042 0xc941204085824a)) (q (w 0x49605f81f90af6 0xc0c383424185b2 0x130438e856e870b 0xe4e2bc80210a7a) (w 0x151a056c0810159 0xe4e1c9839d870e 0x182407885b70a4d 0xf143048086878b))) (q (q (w 0x149a043c0f10042 0x84043871d015a 0x212043c3930c12 0x21604385370726) (w 0x15c41c980830a59 0x20e042853f0aaa 0x2aa042c2010e61 0x174413940878676)) (q (w 0x6ec36040ad84ea 0x65c06240f184b6 0xa42062c15d02be 0x10e413a827307a6) (w 0x5d41f683f30b56 0x1782100c14104b6 0x82c106824d0082 0x1c3c13a842b0826))))))) (q (q (q (q (q (q (w 0x1fc145807b04b6 0xafc20c83c6849b 0x65c2df4291887e 0x125413a822f0522) (w 0xf9c21984390b56 0x18c12d858308f2 0xafe03184da8523 0xe4e2d584470c01)) (q (w 0x15b414684d90901 0xa32104c0170412 0x2841d9858d03f6 0x1ec2a8825b0412) (w 0x18c2d6839304ea 0x1cca0fdc2bf04b6 0x6ec1004209836a 0xb640fd420185ba))) (q (q (w 0x7ee01084c10ade 0x67a146c0630e09 0x10aa0cfc1850222 0x9d411582330d7e) (w 0x152412d843f07ae 0x55c3a282dd05be 0x8ae010808306ca 0x840ab87450b39)) (q (w 0xb7c2a4824d0456 0x12ec0ab874505ba 0xd7436c422b8042 0x9362a482910b06) (w 0x5fc0d980d90999 0x18dc1a182ed02fa 0x93403b8025019a 0x841a484bb0606)))) (q (q (q (w 0x20c27283650a6e 0x14da041c22b03f6 0x8ac041852701e2 0xe12041c25b0482) (w 0x188c17440f184da 0x11a42ed422b863a 0x9d62718536849b 0x1c3a10fc21f0b05)) (q (w 0x69c30a41d383a6 0x69e2bf81290386 0x144401c82490a95 0x27c2d082e9049e) (w 0x10ec1de806104b6 0xb642c1858d088a 0x174c2cd872a8073 0x16f43a7858a8523))) (q (q (w 0x18ac0b042bf8782 0x29e053810685db 0x29a1c2c1f90b0d 0x29e1bb83190386) (w 0xdca057c317015d 0x1adc18f822d845a 0x1c8408880f88727 0x2640e681cf072e)) (q (w 0xe420383cf00fe 0xd9411c805b00c2 0xe616c82750272 0x11c05086c50765) (w 0x94402386a48223 0x11a439c83928473 0x4e4217842b07d2 0x49416f82dd015a))))) (q (q (q (q (w 0xd9427185490ad6 0x1d12056c25b04ea 0x2b6056825b0482 0xe4e12d82410a01) (w 0x18c25540ad815a 0xf1e01e8610878b 0x19d20a7c14f0391 0x1d0a11fc247047e)) (q (w 0x182c24143cf8262 0x13c21e9c0130032 0x16c40e740ad815a 0x816150820487af) (w 0xd4a1f3c7470231 0x7540424353860a 0x5b416682ee810b 0x29a0eac1af00e6))) (q (q (w 0x70c2bf40a78352 0x13942fd81ab0e7e 0x125c196842c85df 0x8e21f6c383099a) (w 0x2ca11cc52705b2 0x1dc1d9817f01b2 0xbbc16c821f0142 0x11c11c8349029a)) (q (w 0x12ea059c25b098a 0xe4c059825b0482 0x2ac08340b3815a 0x2ae053833b06c6) (w 0xfd418483070661 0x50414687110402 0x58c30481bb04b6 0x11405042018102)))) (q (q (q (w 0x20c3838528843f 0x8211cc28704da 0xc0c1b282390402 0x12f4041420184ea) (w 0x2ce05982010107 0x130416c825b0221 0xbfa088c0b30ade 0x7ec28342018d2e)) (q (w 0x2ce05985730222 0x58a088c0570b95 0xe427a41638102 0x17da01cc6090a52) (w 0x32604080c9065a 0xe613a81630071 0xe42558385095d 0x149a01cc11104ea))) (q (q (w 0xe425d850106ea 0xe605980ad0222 0x82056c72906fd 0x20c059803900c6) (w 0x4c41ed40218072 0xd0c0be4039826e 0xb242144083866a 0x1d5c17440b38586)) (q (w 0x6060c0809a8223 0x7ee05d80b902fd 0x1c840e583cf0399 0x49e09381068473) (w 0x72c0e781370e41 0x90408087428483 0x42c0e741018472 0x76a11cc19702c2)))))) (q (q (q (q (q (w 0x7b4112800b001e 0x3b407c422583de 0xeec1e6840701db 0x90609c809f0772) (w 0x73c0e581b70d09 0x906023824084eb 0x3b20acc15901f1 0xba2076c40907a2)) (q (w 0x105c22886130516 0x94409c824101da 0x1a8c04f4241808e 0x6e00d83d28517) (w 0x36e0e080db058d 0x706128813907ad 0x5ea146c3e10135 0x128a177c337068a))) (q (q (w 0xcbc2fa42ff808a 0xbb617680a08663 0x80219ac62f041d 0x8062fb81770656) (w 0x80213dc27b05f1 0x1bea064c0c9065e 0x2040644201828e 0x732064c0df03f2)) (q (w 0x492096c1bd025a 0xa4205fc0bf064e 0x4dc104412581be 0xb0219bc1cf0396) (w 0xfc32743438df2 0xd8e1c5840c807f 0xbea1bac3050639 0x187a144c32b0512)))) (q (q (q (w 0x98c147439383f2 0xa3e0f6828484c7 0x5d2120c2410c65 0xa2619782890d2e) (w 0xdd21e6c1bb09e9 0x89413f437584a2 0x6cc04a817c879f 0xd2c184837f07a7)) (q (w 0x5fc181803687af 0x5341a586510252 0x13a40d38572806f 0x4a62b180950696) (w 0x15c2cd82b70c39 0xdc08c83d70aba 0x5341a584e9060a 0x4a42bb80950ae6))) (q (q (w 0x1d4a01bc5630ad6 0x6cc1bf849108aa 0xd2c184817d02fe 0x4a612885d88233) (w 0x4641a2829f05a2 0x46604a834b0612 0x14e20bfc3090251 0x177c13941a78e3a)) (q (w 0x112c234859e87af 0x85c10982150c0a 0x2aa109c2510a9a 0x140a055c5cd0606) (w 0x84c15680ab0c66 0x157403181a70aee 0x13a416880950162 0x4640bf81f30a32))))) (q (q (q (q (w 0x18c04d41198ae6 0x15ac01b811882ff 0xde2948563097a 0xe0a08cc0470d05) (w 0x5c13c41a785b6 0x11441de80610142 0x26a00bc4470b56 0x186a109c09f0026)) (q (w 0xf5210ac19b0326 0xde210bc36f06b6 0xac410c436f8712 0x7740ef829486f3) (w 0xadc30b842287c3 0x117c18a43f9855a 0x4e4185431587b6 0x1dc02b83e6881b))) (q (q (w 0x17c2216c09f0142 0x8bc3a84431868e 0xaf611982bc8867 0xc0221cc05d0e59) (w 0x1ac2072c0e503fa 0x19bc332443f85a2 0x11ba23cc59b0ce2 0x11c09c86b70d3e)) (q (w 0x41432386b488fb 0x1a0433881370652 0x7340e5814906fe 0x10141f883b90926) (w 0x6ec25484e909ae 0xbcc18184ee8903 0xc7418780bd016e 0x11f4263848108d2)))) (q (q (q (w 0x176a05bc4a904a2 0x4c405b40bd86d2 0x1c8205bc1bb017a 0x142a943698d32) (w 0x28223ec009001a 0x2540fd430d861a 0x1400680b708c2 0xb6422783470012)) (q (w 0x24006800509de 0x118205bc2510dda 0x2ec00681bb0c76 0x6cc05c8009000a) (w 0x113c05b847d068e 0x2400680050aca 0x2604a8182800b 0x1a02002c00509a5))) (q (q (w 0xc442c2400d837e 0xeb40e640b783ca 0xe3436f40b982ea 0x1600284e48177) (w 0xdb20c1c13d039d 0x66c10441fb8566 0x5041404209866e 0x46c18184208503)) (q (w 0x114420481cd0272 0xfe410e81e10c0a 0x46e221800503b6 0x166c1c1867f0521) (w 0x1c2412882e9088a 0x88c04a829f05a2 0x77c10e822103ba 0x19ea0edc347000a))))))))) (q (q (q (q (q (q (q (q (w 0x1dc32541e18376 0xedc0f082d1053e 0x77409c81cd0806 0x6ec1a3800503be) (w 0x1aaa0f0c1db08c2 0x73405c83ff0652 0xec10040b98376 0x27c109814902ea)) (q (w 0x26a100c3b707de 0x5d402b83f30776 0x72c08281470e82 0x4dc09882010806) (w 0x4408d83650172 0x1dc15084230b1e 0xb4414f83e10e12 0x77411181d1083e))) (q (q (w 0x140ef821d0442 0x76c23081bb068e 0x1c22008c1e10842 0xe0c24a844d0c02) (w 0x76c23081bb0022 0x1410e82210446 0xaec05b40118aa6 0x8740088472816f)) (q (w 0x4600282230442 0x2e602d8061072d 0x110208dc2a10505 0x87411182210022) (w 0x11c1f24011800a 0x442b2868683a3 0x88c10e82210e12 0x134405041db800a)))) (q (q (q (w 0x2ec2c541df813e 0x11c14540bb84b6 0x3ce09c80f283c3 0x171a10ec1390179) (w 0x46a111c2d7048a 0xb8c112411b84ca 0x3d602380f484b7 0xae01d802b013d)) (q (w 0x8920f5c22903d5 0x42c0b0422585c2 0xb6434a410b821a 0x4dc0988104821b) (w 0x124c0e681cb0d02 0x146422d84570812 0x37c1f642298376 0xb34370428b8376))) (q (q (w 0x2c414a808f03ba 0x132c37682d1006a 0x99415083470a3a 0xace12885650a2a) (w 0x142c04a85f90d8d 0x143415981b30376 0x14541a382a104ca 0x11ec08f42b38aca)) (q (w 0x1b2c225812b08d2 0x29a08fc2510c0a 0x6a4025811f055a 0xcfc0aa80110196) (w 0x17e401285cd02fa 0x6cc0dd850b012a 0x14541a3851d0996 0x132c05540118aca))))) (q (q (q (q (w 0xc34100404b8a3a 0x1a0424b8491077a 0x4c407283d90e96 0x142c05e8229026e) (w 0x1a6434d82db083a 0x143c12886ed056a 0x25402540a78a32 0xab42b28515014e)) (q (w 0x12b415985130022 0xec40f282708097 0x166c1bf8681064e 0x4c422384450b56) (w 0x117436582eb026e 0x29e12886ed05b6 0x144c28c850f0096 0x4628680110566))) (q (q (w 0x77a025c2510d6d 0x284330826f0056 0x143c25680470a76 0xef4279813904a2) (w 0x119c2f2846f07a2 0xfd422a84de8157 0x12c05586ca8197 0x143427982510272)) (q (w 0x1662008c5170022 0x9440088357056e 0x441ab86ac8157 0x47e20a830081cb) (w 0xb8c112412b8c26 0x125c065849082ab 0x2ac28940cb86fe 0x77e09a83228157)))) (q (q (q (w 0xbaa100c5650a29 0xd2c14f41818302 0xec1c84225812a 0x99414a42298082) (w 0xec2138c3470542 0x166c39142b38afa 0x7cc17d42bb8ba6 0xa5612c832b052a)) (q (w 0xb92180c1e50c79 0x17aa186c2db048a 0xa6c14c81f305a2 0x441b283868537) (w 0x14c0ee433786a2 0x14e13886e50162 0x8320eec3370a35 0x153a0f5c20f03d6))) (q (q (w 0x14c34e433783de 0x14e13282a10dc2 0x49a1a8c1bb0399 0x18ea08bc18b022e) (w 0xa5c1a281f30e4a 0x13aa093c0950532 0x6b40b5418b8c9a 0x1bc0ed40d581aa)) (q (w 0x8427f41ad80d2 0x4e4336438d89fa 0x59c0a881da875b 0x1b8a06bc16d01ae) (w 0x1a4417382e90562 0x59e0eb82f082a3 0x88a0ebc3050629 0x14c410b422383ea)))))) (q (q (q (q (q (w 0x52c39b8218842f 0x1fc03d80810ada 0xc1418481030d72 0x76a081c56d0432) (w 0xa9c1b64007800e 0x1f43a5414b86b2 0x8a4153c0a1013e 0xb9e16d869b0432)) (q (w 0xec1c0874b0821 0x5d2153c2a70082 0xbd20c2c187030a 0x61e06981ef0682) (w 0x10da08cc1190c09 0x7aa144c1bb0512 0x91417441eb86c6 0x15942b842f185b2))) (q (q (w 0xd8e0618380862b 0x9cc12e825f03a5 0x5342eb425f84f2 0xf8606e82fc86db) (w 0xf9615b81dd0a25 0xe5c10b82090b2d 0x27c02d803b0452 0x10241de85910136)) (q (w 0x8263028451088e 0x85e28b83e50021 0x77416880ab0a2d 0x46434985e88157) (w 0x85c256804704a2 0x145c055843109e6 0x46620485d48157 0x2ae28b80ab0401)))) (q (q (q (w 0x145c16c80e50c01 0x52412782e681cb 0x12541fa83bd089a 0x142c0dd868b092e) (w 0xd5c286850f0a32 0x77628b82d50022 0xf5409881b90399 0xebc00b8209099e)) (q (w 0x16441ad84510812 0x17aa100c605088e 0xe9a0fac24503ea 0x6c2104c2d304c2) (w 0xe7428581bb03ba 0x145c256836506ae 0xa8428982170a1a 0x4405580e50a2a))) (q (q (w 0x13cc02387008363 0x85c28b84ad0362 0x1d320d8c0e50a2a 0x16ac2cd825f0172) (w 0x17bc22384450336 0x7f412883570a42 0x85c150851303ee 0x4428685170156)) (q (w 0x14540d885190a1e 0x212008c4ad01ca 0xe52042c2930426 0xc4c0ef40ab8372) (w 0x21e043837681cb 0x146a0d8c0410421 0x8bc11840118022 0x51c0df81888373))))) (q (q (q (q (w 0x1bcc0b6414786be 0x19e41be4189831a 0x77e15b827283bb 0x1ae038806b03b5) (w 0xe8a109c4cf0d35 0xc40bc405180a2 0x1c7425740318066 0x85e1d281ce8067)) (q (w 0xfa421a833102b5 0x8be38184970922 0x1902118c42704f1 0x1d0c13a42618322) (w 0x842b04275825a 0xb4e2d386b88527 0xf6a173c6990201 0x88c20d43318336))) (q (q (w 0x26602c80990452 0x1dc0f0843f0669 0x16020f0c0470536 0xb64111c6f50b72) (w 0x8405a83148537 0x994150827e816b 0xa4e149855a84ff 0x9c2003c00b000d)) (q (w 0x3c003400b85a2 0x3e15b8200800f 0x42100c24f0e15 0x182400741d583aa) (w 0x6460c885b2801f 0x9c616182c9000d 0xa62161c71d0ab1 0xa02135c26b011e)))) (q (q (q (w 0x6ec2d942818376 0x37c07942998282 0x2ae0da80aa81e7 0x1aba082c1850209) (w 0xb2c13f41858736 0xb262b284fe836b 0x197a0aac15500a5 0x7bc210435b83de)) (q (w 0x1ce03980108737 0x6121cec4f70332 0x94415b80a706d2 0x13dc28184f9075e) (w 0x89c1d2c4fd056e 0x4c423b43a78a12 0x10241f481cf0216 0x1a9422880410076))) (q (q (w 0x81412882d105d2 0x86c27b850309f2 0x99411a839d00ae 0x8d425580730542) (w 0x14241d382a104ca 0x86e307849a840b 0x20427a834907cd 0x98c042423580ee)) (q (w 0x114422283bd0b1a 0x8d436e85030436 0x13fc008822700e6 0x12ac10285090caa) (w 0x86e12c828e810b 0x104c106423589ce 0x193c17683b9003a 0x106c2b6822900be))))))) (q (q (q (q (q (q (w 0x89c28184f90432 0x86c2be420d8332 0xb2c27b8235041a 0x82210dc4c903f2) (w 0x7e410d82098562 0x26c04c809e8437 0x26403d820c8133 0x16341de844505e2)) (q (w 0x7e4104821b0876 0x13dc113850309f2 0x82627c82288133 0x1c34174804d0935) (w 0x89c28184f90412 0x15f4081404d80f6 0x584158832f002a 0x17142c8839f02ba))) (q (q (w 0x6641ff84010b1a 0x42c0a183d48207 0x82422883e902ba 0x1bd40e78123009a) (w 0x89c27b81990206 0x13603d84f90a06 0xcbc0a181230565 0x8e415886f5039e)) (q (w 0xe7c2c6840702ba 0xed41d983bb0b8a 0x134050410b8332 0x26402b810b0136) (w 0x13dc113850309f2 0x142404284ff0956 0x1b3427f404d840a 0x142402684fd040a)))) (q (q (q (w 0x111c32a86a0809b 0x21627f80b50b56 0x26612182e10851 0x1b4a05ac0930da5) (w 0x10a417182970406 0x1c7400880b504d2 0x13dc255804d0a12 0x26405840b5868e)) (q (w 0x4204cc265068e 0x25403a84f50502 0x13dc04c80770126 0x142405a84fd009a) (w 0x2662bf801080eb 0xed408582b9073d 0x13dc28184f900e6 0x21427e839d09fe))) (q (q (w 0xb4c11c40b580ae 0x54117410b821e 0x1c841d8839703fe 0xae408181cf0216) (w 0x4340db81bd0562 0x1ec1ab80730536 0x2d404d80a100fe 0x13fc04284fd073a)) (q (w 0x13dc02b850309f2 0x1d415083a4802b 0x1ee28484ab002a 0x1ec0f2824b0b91) (w 0x1d415084fd056e 0x142402b84ab002a 0xd1c04a83e6802b 0x140c00784f480eb))))) (q (q (q (q (w 0x12ac30c807509ee 0x13f400a8509056e 0x1814128862680eb 0xaa4171842880f7) (w 0x1b94047839a80ff 0x46c026807f0162 0x5600a80750d3a 0x1361ac82b10b25)) (q (w 0x4203ac0150591 0x5ac008407f82d2 0x2d60b68010810b 0x42037c06f0021) (w 0x1b4008406980d2 0x33e067801080db 0x42081c14d0021 0x6bc00840d181a2))) (q (q (w 0x4362da80108217 0x42087c3e70021 0x17cc008411b834a 0x7e00f80108247) (w 0x420a6c18d0021 0x15400841698cb2 0x5ae314801080ab 0x420b6c1ab0021)) (q (w 0x196c008418d87ee 0x5960b28010834b 0x420abc1570e89 0x8dc00841ab8e92) (w 0x3fe07f8010835f 0x420ffc42d0021 0x6b400840d581aa 0x35e06b8010835b)))) (q (q (q (w 0x42101c6cf0021 0x624008420586da 0x460d080108313 0x686048808d089d) (w 0x82616282cb000d 0x102a106c6310905 0x6fc0a0817701b6 0x3d406180c1058e)) (q (w 0x38c09885ba81b7 0x3d620482e681c7 0x17c02081e70419 0x52400686b50762) (w 0xb6c0a083eb0b36 0x3612886ed05aa 0x181418e871b059d 0xffc22284630396))) (q (q (w 0x1bb409b82db001a 0x9440dd80e3017a 0x5a417a400d8282 0x38e0c983308083) (w 0xc52092c1250889 0xce403f40218042 0x17142d583d680ff 0x72c30381048283)) (q (w 0x4160dd840907ea 0x1ca20a8c69902a1 0x6ec06583290dd2 0x115c394417781be) (w 0x6ec2fe83f10196 0x37c0dd80ca837f 0x79e0dd80a68397 0x6fa106c13d0179)))))) (q (q (q (q (q (w 0xf8423b41bf81be 0x57406080c3065a 0x4bc190421b82c2 0x8be01483808453) (w 0xb8417180b3079d 0x2ce28382a104ca 0x131c05982cd00a5 0x94437640b38a0e)) (q (w 0x2cc00a8500846b 0x5628082c90a0e 0x2ce28380750a01 0x4dc088423786ca) (w 0xbc073850104a2 0x140c2e9829103ba 0xe0c0dd81bd0a0a 0x56c089831e8473))) (q (q (w 0xc7a0adc197026e 0x740e38277087a 0x56c062815d02be 0xf5422f83c3078a) (w 0x1094231815b07b6 0x25404c823907be 0xc9c0d981bd079a 0xdf41c185050652)) (q (w 0x8427f85070a06 0x4820adc01509fa 0xbc073850104a2 0xc941af872905f6) (w 0x140211cc16f0a06 0x124422a82390252 0x13dc0ad849308d2 0xbc0734129846e)))) (q (q (q (w 0x39e11a8500805f 0x25404c83c502c1 0x44c08a81c90366 0x141c0948137063e) (w 0x125c1f4840909fe 0x13dc0ad849308d2 0x8dc00a84fd0042 0xc7c08a81c88227)) (q (w 0xf340734129826e 0x42a073c4f70226 0xd54194818f0b12 0x18c10f411386fa) (w 0xf6c20e81e682b7 0x5427e84f90a06 0x53c2ed41c989ee 0x13dc0e48137022a))) (q (q (w 0xec409b81cc829f 0x166c34583270602 0x119423184090b56 0xf340a7831d08de) (w 0x13e428184f509ee 0x53e128801509fa 0x70c04c8197042d 0x2542638109026e)) (q (w 0x93c1d841c989ee 0xc74236844d0392 0x13f412884f90a06 0x50404c41c9802a) (w 0x7f40d981c70172 0x1ec05386cb088e 0x75c20e81e50c0a 0x13e428183d907b6))))) (q (q (q (q (w 0xd9400a84fd04a2 0xbda03dc4f700ea 0x12ac03d8137022a 0x53c04a84f70392) (w 0x140416a82db0a0e 0x93c2cf407b81ce 0x124c24a8469089a 0x1d427b83650a0a)) (q (w 0x94416a82db0a0e 0x5427e84f90a02 0x6f409880bc80eb 0x1d403d850109ee) (w 0xd2c093407581ce 0x541c680b280f7 0xd8412a401580ea 0xc9c335829480eb))) (q (q (w 0x8f43078048814f 0x10e41c7841b0752 0xad4105802900ba 0xa612884fb0906) (w 0x1260408289017d 0x20601f839704e9 0x2b62e9859b0159 0x7ea059c1ab0029)) (q (w 0xe8c37f40e786b2 0x50c0a280c30436 0x30e0ae8161065a 0x8441058013045d) (w 0x1e403e838a8027 0x1e41f482be80f3 0x16ac2c8858480f3 0x49e05683c8822b)))) (q (q (q (w 0x10a0a0c0d10029 0x7fa021c2570d86 0xf4427580a102b2 0x11c26e8409077a) (w 0x11ba0a2c13904a2 0x4e435b811101ea 0xd240a28014829f 0xee20a2c5350972)) (q (w 0x4e402380a1049a 0x5160a2856082b3 0x149429a81770029 0x1b5c1bf4145828a) (w 0x6360c6814482c3 0x7c2f8827d03e1 0x5940a682ab05ea 0x63418180d101fe))) (q (q (w 0x3200fc10b028a 0x12e400f85450ac6 0x3fe031828c81a3 0x78c24f80450b51) (w 0x15641668071050a 0x68409f825101fe 0x17340bd82ef00ee 0x14941a480e9038a)) (q (w 0x12e427081a901a2 0x14d40c7801f028a 0x3c429240d18ac2 0x158c2a284b9001a) (w 0x21e18c808681e3 0x34c1dc86d505f1 0x1dc0d0809b03de 0xc0c25c84e1004a)))))))) (q (q (q (q (q (q (q (w 0x15c16681868137 0x1384012809b0342 0x1514006852504a2 0x7c07885590ac6) (w 0x51418184b90a6a 0x33413d8086804b 0xc0c37b80250632 0x12e4006852501a2)) (q (w 0x3c42ac85630a8a 0x15840a2801f0a6a 0x962f88014803f 0x21e250813b0cf9) (w 0x5204dc3030029 0xb8438440d181fa 0xae435e40f185c6 0x103c1c940fd8622))) (q (q (w 0x1360a5804c81ff 0x8209dc2e30d4d 0xb5c0fa414589da 0x33e06780148297) (w 0x52074c0e90029 0x34c00a40cd819a 0x3ae075801481a7 0x107200ac0fb0029)) (q (w 0x3ee17582e905b6 0x59624a845903b9 0x5ee25182ff0ccd 0x3e4070801d03d5) (w 0x10d41e584c90cc2 0x17941c9804703f2 0x5ec18d8182803b 0x1d540bc40f98946)))) (q (q (q (w 0x65c32b417b81d6 0x11c09c86a88307 0x166c0538470830f 0x7cc00540a78ba6) (w 0x3c40f681b48017 0x63604d867681e3 0x3de09c812701ed 0xe1c093c09b069d)) (q (w 0x174c39382ba832f 0x48e0a081228343 0xc4425f83630431 0x1c414941ab86a6) (w 0xdc41a041b5850e 0x19240f7834f05f2 0xa4c0da80d30136 0x1282069c349050e))) (q (q (w 0x1cfc0d0846304aa 0xdda069c0d303f2 0xbca0dac2ad0352 0x8120e3c319019a) (w 0x86204bc0eb012e 0x9bc01440398072 0x17413780128053 0x4fc06780848027)) (q (w 0x24c0ba81ad03b6 0x19ca049c05500ee 0xd9c18e40cf81b2 0x164431081de827f) (w 0x149a0bac2b70b56 0x78c08a40338066 0x7f41e34115861e 0x76c15280348393))))) (q (q (q (q (w 0x8e0a68022806b 0x14ea06bc1ad01ad 0x944302815904de 0x6600c846a829b) (w 0x74a055c0ab018d 0x23c0ed403d807a 0x39409f80c2811f 0x13c06240c384a2)) (q (w 0x1a2c01b404f8722 0xf410740c58612 0x74c347403d8416 0x31e0f981fd053e) (w 0x3960ae819f02bd 0x8d209fc1430321 0xe405e414385b6 0x76409f814302bb))) (q (q (w 0x1a64115414384a2 0xddc084830f0e42 0x54c07481a9020e 0x6cc0be8179067e) (w 0xb9c1744109800a 0xeec1de840708a2 0x50c084807702fe 0xd2c031825103b2)) (q (w 0x57e143816f006e 0x5720bfc2db0dd9 0x1794009813f827e 0x10741ee81010806) (w 0x94415a82af02fe 0x12cc143816f006e 0xd2c15a82ad0212 0x944143816f006e)))) (q (q (q (w 0xab40af80950966 0x592009c2b5055e 0xb6c0fb80fb089a 0x94409b803907b6) (w 0x137407a811081f7 0x6f40db825101f6 0x1794226802881eb 0x100420184070b56)) (q (w 0x122c062402980ca 0x3d40a1406586ea 0x4fa062c60900c6 0x5fc1ee81010052) (w 0x182412882b5055e 0xa615782b5018a 0x31401481bb095d 0xad4157828700ca))) (q (q (w 0x166c08940138026 0x1144222830f07d2 0xb6c12482e90456 0x125c2f685428053) (w 0x128a032c45108b6 0x102408040c5841a 0xd0c16080650832 0x7cc2f2843280cb)) (q (w 0xeac18e822508ce 0x14ac03282270466 0x9942a88573001a 0xd9407ac2510abe) (w 0x176207dc0130982 0x3ec084c2d506ba 0x42403240fb84a2 0x4027406584a2)))))) (q (q (q (q (q (w 0xf5400680890782 0xca40178105072a 0xdfc05681830262 0x14141f483f5017a) (w 0xe640fe84630b36 0xc7423784090202 0x1bbc112400184a2 0x6cc0dd8523012a)) (q (w 0x7cc000804f868e 0xb4423385e50866 0x194119822b063a 0x9442a0855d050e) (w 0x600980fb06ca 0x9fc02980a904b5 0xab407d8001000a 0x88c02f82128003))) (q (q (w 0x6640dd82990502 0x6dc16d80388027 0xd5c06282f70bb2 0x6642a8857304a2) (w 0x42bc82b90562 0x140aa827e80cb 0x65a05ec2ad0113 0x403280c5868e)) (q (w 0x41c0a9817c8003 0x6aa032c0050386 0x8ec016812100b2 0x184433080a10646) (w 0x17941e583b708d2 0x100420184050b8a 0x9440c584eb0382 0x3ee02381990272)))) (q (q (q (w 0x22c013833703b5 0x192c050805700b2 0x154414383b7007e 0x4cc0a8403f808e) (w 0x17540e78275025a 0x99c01f84030892 0x15cc0cc80130a56 0x4e2af84c10aa2)) (q (w 0x2242ae854101f5 0xadc15c82b10026 0x19a201fc2ad0002 0x22425b41058272) (w 0xadc15c8013007e 0x442009c001055a 0x401fc13904a2 0x41c16a80f4820f))) (q (q (w 0x562009c26d0026 0x4c2af800100c6 0x9440a740138982 0x164015808081eb) (w 0x10241de83d10cc2 0x1574025846f096e 0x15c34e81390a82 0xae0098001055a)) (q (w 0xac05e8159096d 0x3d2009c0130002 0x18c259802b856a 0x20614381bf006e) (w 0xa1c0df80370055 0xac0ac84b28057 0x600080130102 0x415680890ab5))))) (q (q (q (q (w 0x128403a815a8027 0x26c373402b8976 0x4015801280eb 0x71c07480648027) (w 0x194a040c08302f2 0x15ba041c1cd0c86 0x14fa000c0010026 0x4e2998537056e)) (q (w 0x10742cf8361054d 0xabc1b282ad0052 0x5e2014c251056a 0x129c0e1806501d2) (w 0x196002834702de 0x18c24e83ad0085 0x71c19d81b48087 0x20403281c50632))) (q (q (w 0x1404d8347012a 0x204014851e8103 0x14dc29785390086 0x405e85330962) (w 0x11a406185ae8053 0x124424983e908aa 0xb4402b837d092e 0xd5c029869d069a)) (q (w 0x14bc29f8013070e 0x415685370a72 0xdd406d4013800a 0xa4009404381be) (w 0x4c000853c8027 0x9142d285568003 0xa60f481b08027 0x604228801700f1)))) (q (q (q (w 0x18d200bc06305d6 0x14e25182ff04a6 0x1c0203cc0010ade 0xb601d809f005a) (w 0x16401683970201 0x10241de807900be 0x15bc29e860508a2 0x130400085730aa2)) (q (w 0x7a41188028805b 0xee002811a8053 0x70a03cc0050441 0x1408b4081800a) (w 0x37c32e85da800b 0x9a413883ce8113 0xb9204fc2650486 0x168c18640bd824a))) (q (q (w 0x6541a940c38aae 0x5e128801681b7 0xbe402281e30969 0x11618c80cd093a) (w 0x5c02280650a3d 0x14cc128852f0136 0x5e29b82a10962 0xcac12e86c90b3d)) (q (w 0x16ac2e9846904e6 0x79422384450896 0x764022c5c905d6 0x13c056406584a2) (w 0x68416881f3005e 0x166c28280950e6a 0x148c09881370ba6 0x3412886cb088a))))))) (q (q (q (q (q (q (w 0x12dc2a0855d0c0a 0x3601682a10002 0x1262017c06300c9 0xbc12886cb027a) (w 0x36000800d06ca 0x34150802b0ab5 0xb40008017005a 0x5e1f1802e801b)) (q (w 0x3600680c50059 0x22a015c1590a65 0xf44234864b0086 0x112c0fe83f5077a) (w 0x11c302870108a2 0x1504015805f00b2 0x4bc06e865c8057 0xac25b402f8452))) (q (q (w 0x79416a83728057 0xc3417286bb063a 0x103c22384650a76 0x5c401b404384a2) (w 0x174c07281d105fa 0x11bc2318161077a 0x30c2cf80c106e6 0xc9c195825d0c5a)) (q (w 0x9e413981e5065e 0xbc02185c50b56 0x5c12881d906ca 0xa840158063008e) (w 0xb5406d4037850e 0x61435e83a10186 0xdc017853f06ae 0xac0318047002e)))) (q (q (q (w 0x9440ec82870542 0xd941288044802f 0xde12881d90056 0xf2022c0170961) (w 0xb9416882d5018e 0x16ac2f2844d061a 0x1194233846d012a 0x9440df804b095e)) (q (w 0x174022803d897a 0xa840158347006e 0x1b2a022c017050e 0xe840ca83b1025e) (w 0x3f425e81d904a2 0xc4c16a83570186 0x13e12881850d7a 0x7f40e480e1023d))) (q (q (w 0x3f434d804f0872 0x114261804f830a 0x9440ec8017097a 0x5e14382a10056) (w 0x198439c826100a1 0xf441f485ab03a2 0x1adc2378465077a 0x152401485370272)) (q (w 0xa842ad80630ad6 0x174c33182728053 0x81c1da83b30b56 0x18c014848d0142) (w 0xa842ad84bb008e 0x3842294017802e 0x91c13c825f040e 0x400b800c8053))))) (q (q (q (q (w 0x1d4016400d805a 0x1c41ad4017801a 0x184c00582e4808b 0xee41de841308a2) (w 0x4ec03c400b84a2 0x184c2f382e480a3 0x1b4405881f305a2 0x23a02cc251068e)) (q (w 0x78c34482d10dca 0x27402b835b0506 0x11c005805900ee 0x18d2005c26504a2) (w 0x11c143802b00c6 0x27a005c00b04a2 0x12c40df84af012a 0xc2a015c00b068e))) (q (q (w 0x4e40cc810506d2 0x3f435e83130962 0x130c12884bd0966 0x12c2015c00b0056) (w 0xa1c01b805d007a 0xd1c005802b096e 0x12f4259804e806f 0x12dc01b84c304a2)) (q (w 0x400b800b0056 0xd6a005c00d005a 0x1b94135847500d6 0x2c006834701e2) (w 0x1834217402b805a 0x29c2314037808e 0xcbc193832b0d6e 0x4e401b82730052)))) (q (q (q (w 0x156c0ab85370ad6 0x2c0068001068e 0x12ec015802d002e 0x19ac03d40018016) (w 0x14b2005c5d30b36 0x11e2006c5230066 0x5e0fc85d3019e 0x42b385650add)) (q (w 0x17fc15e836a8053 0x39c1ee402b86ae 0x10ac249819d016e 0x149a016c199090e) (w 0xd2409340338092 0xf616f8352806f 0x12611f81730055 0xb741a9873d0059))) (q (q (w 0x10340de81b7047e 0xb609c8199017e 0x14da00fc01f0ad1 0xa400f804f8aca) (w 0x34c01940598002 0xa400f80590aca 0xa400f83150002 0x159400f40338002)) (q (w 0x17e25d802900bb 0x902019c0010066 0x400f806383f2 0x16602c80330052) (w 0x7c02c8047010d 0x17c01980290002 0x429a401f8002 0xdc2924033809e)))))) (q (q (q (q (q (w 0x7c1b28167070e 0xde01980010052 0xda027c09103b5 0xde01b80ef05b2) (w 0xb7c00b847f0055 0x9b40b3852705ba 0x152400f80330332 0xdc00085610ad6)) (q (w 0x401b8561017e 0x3b4244804c802f 0x66409c815901f6 0x151400f80470a6a) (w 0x5c2b280010ac6 0x121424880488057 0x14dc0cc8139003a 0x15842b5854904da))) (q (q (w 0x5c00f80010056 0x12ec2b284b8802f 0x5e00b801d8002 0x32015c2c30ac1) (w 0x15942ad80bb031a 0xa8c1b2819903f2 0x5c019802b0052 0x156a006c001003e)) (q (w 0x18c2a4856b005a 0x5c000802b001a 0x600e801f0066 0x1abc0b9803d063d) (w 0x11fc243859b08d2 0x4e16d8012801b 0xde2004c0810011 0x1b40ed40178572)))) (q (q (q (w 0x40c04b81230406 0x12940f0401d8002 0xa841a3802504ca 0x7e2bc85710986) (w 0x7a014c1bb0439 0x15e200fc00103aa 0x172015c00103aa 0x7540158571003e)) (q (w 0xd5c0e5401f8002 0xb607180168057 0xb5424b81190071 0x17042ec86710622) (w 0x5fc1ab857302c2 0x7c30481bb04a2 0xc2019c53d0ade 0x3ac00a80d1000a))) (q (q (w 0x7e407c853c800b 0x740598567031e 0x426080330a56 0x4c01686ca802b) (w 0xbc128835705ee 0x15cc00f813904a2 0x15bc00a80470aa2 0x822009c53d0982)) (q (w 0x994008805500a2 0x4c15080450002 0x94039807e8023 0x5600080130282) (w 0x76008852502ee 0x5a40f6811d05e5 0x400f83650082 0x26c016c18900e6))))) (q (q (q (q (w 0x4009801d0282 0x7c00885250056 0x740088534803b 0x540a0802c8023) (w 0x5600080130136 0x5400883850975 0x7600a80110192 0x15b400b402b895e)) (q (w 0x52c2f4801b066a 0x11c0fc815904a2 0x44304801f0272 0x740158529002a) (w 0x4200ac01d0a4e 0x4600a85370aca 0x1cc133804f021d 0x4c1a481030406))) (q (q (w 0xd2008c0010022 0xc5c037800705c6 0xdbc19e816b0666 0x154054810b021a) (w 0xadc2bc80010022 0x58c2b38389055a 0x1e008855f0a7a 0x5240d380670401)) (q (w 0xfac2cd83b7089a 0xffc2018407004e 0x6ec1a8845d01ae 0x442af86090272) (w 0x429584c10ae6 0xbd408a82f28027 0x2bc04983fa802b 0x842b383890376)))) (q (q (q (w 0x42c29e80110abe 0xcfc1a280010af2 0x14c02b80850672 0x1c302845107ea) (w 0x1304152852b0216 0x40a080110af2 0x15e40858012800f 0x1e000853d000e)) (q (w 0x157c2b9800f0a79 0x130429580070022 0x3e01180b4800f 0x3a009c011096d) (w 0x42c007c0010022 0x426181410136 0x6ec06f80ac802f 0x1c0148016803b))) (q (q (w 0x5d402b8168802f 0x9441758447002a 0x50404d800f031e 0x5600082b7000e) (w 0x73400c80ab01e5 0xc1420483d10b56 0xbac3128451088e 0xadc1d7813904a2)) (q (w 0x4c00b80150002 0x50404d800e8027 0x4c258400f8002 0x42c1c34013895e) (w 0x5040d7834f002b 0x1c007809b0022 0x1f400140078002 0x564023801b0c7e)))))))))) (q (w 0xe00080df0272 0x29420b84510299 0xc09c8187008e 0xe0098609000e) (w 0x119c13785e50a75 0x44291804b0d96 0x1c0ac813904a2 0x1c0030026)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,12214607937),(2,8560140531147125874728),(3,12214607912),(4,968374537145385126),(5,15237983500613853831290),(6,115154796396161311636324398),(7,16711647272),(8,213),(9,12214607896),(10,17248526388),(14,227053513662505),(16,8322211925),(18,136905708208168),(23,43983619563528),(29,12685000756),(31,53332622712873),(33,1030003592964927170419532046361),(52,10000425012),(64,12819292332),(65,2398355979150169415700),(68,436879403646263304),(76,1121500773102043188),(77,16712015912),(89,103366374359080),(92,14942245541958624911366),(94,3579091739247529877545),(95,770135),(97,67076719607887),(100,47832447131673),(101,67074370494502),(106,1139508573870653492),(123,292768063391318024),(126,68725986951245),(127,1873545278305673241),(129,12282388532),(133,16980090932),(145,100615246479400),(147,140754200477736),(148,1657500589095370797),(149,436887649513685017),(160,11073388584),(162,1878068120661958733),(163,1878034033922203674),(182,12282339380),(189,9150440845103512715304),(194,563003286044246096),(210,11946467380),(214,10000318516),(215,1112516665537757236),(220,1711436586065436741),(229,67074571821097),(237,9798992004),(266,2535563672459985595237813312790574),(278,37480722203630075017445420),(285,202316515500080),(287,5839118384),(303,102762605791365006471888902),(325,51681409032233),(334,563017030879117392),(425,37782953658532082238308398),(442,24696938593),(456,1787965337157812228),(472,262470492037476332793191841836),(489,1108003718115508287),(492,1819512527466643500),(518,562985691710455849),(725,3416405),(736,68723839320112),(737,3023207),(749,24696856624),(750,2398355979150169522184),(753,2535571103424878000936832075292727),(772,67),(781,262472003526792244406432153644),(859,202315508752425),(877,262470492037476332793527459884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x5200bc0110a65 0x56093800f0002 0x1b6c1d8835f0195 0x51a00cc2af056a) (w 0xf641df81a30146 0x16c05c839107fa 0x16ac16a825f00c2 0x4d400c8043017a)) (q (w 0xbc04481f703fa 0x6612880470256 0xc1c1ba85c305f9 0x5c06f80190037) (w 0xb542f140198002 0x30c0c280fd053a 0xd5c065835704a2 0x37c00d8019056e))) (q (q (w 0x4c3048007002e 0xc28f40078006 0x40814003800e 0x4e000810a800f) (w 0xea00bc0010131 0x40b640198002 0x7e00081a48037 0x352011c001035d)) (q (w 0x403440278002 0xae00081ac8053 0x2ca016c0010281 0x4091402f8002) (w 0x5140dc80fe8003 0x4a411d822c8063 0x118c35b831f06ba 0x7414581cb07fe)))) (q (q (q (w 0x7630481390376 0xc2b78013001d 0x14dc0018571003a 0xd1c00a400f8006) (w 0x14da009c0030ade 0x3c1ab80130396 0x8c012400f8006 0x26c01680110546)) (q (w 0x32400780030ade 0xc00785610976 0x3740a2861a801f 0x3dc247819b0326) (w 0x4e1ab837f081a 0x341b580310429 0x4c0de81b706a6 0xd5c05f823f05ba))) (q (q (w 0x149a006c0470272 0x76a001c003001e 0x4003801f0052 0x5ea002c0050006) (w 0x7c00c802b038a 0xc0178001000e 0x404d80048003 0x6001802f005a)) (q (w 0x22002c0110abd 0x20c06c8057004e 0xc02380070bba 0xdec00540098002) (w 0x176c01f81b308c6 0x15bc26082a50012 0x42bc81390022 0xf4c2e040098006))))) (q (q (w 0xd2c00080070272 0x202004c0030012 0x2e00b80030036 0x159c0018009012a) (w 0x2e00580028013 0x244046801f03b5 0x1302003c0070016 0x15cc2a88021001a)) (q (w 0x1c0008009000a 0xc003853d0006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h28 h36 h44 h51 h56 h58 h59 h63 h64 h78 h79 h80 h92 h100 h114 h115 h120 h122 h127 h188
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
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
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
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u72 := (R u80 (R u79 (R u78 Z805 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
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
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u51 Z1785 51),Z3615,(R u1 Z5 1)⟩,⟨Z522,(R Z2166 u122 122),Z3874,Z522⟩,⟨(R u21 Z1044 21),(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),(R Z4025 u112 112),(R u21 Z1044 21)⟩,⟨(R Z1392 u92 92),(R (R u63 (R Z3234 u59 59) 63) u64 64),(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z64 65),(R u101 Z1894 101),Z3670,(R u65 Z64 65)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z2252,(R (R Z3909 u72 72) u112 112),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1130 21),(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64),Z4052,(R u21 Z1130 21)⟩,⟨(R Z1525 u14 14),Z3333,(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1983 u55 55),Z3747,(R u36 Z156 36)⟩,⟨Z894,(R Z2354 u14 14),(R (R Z3937 u60 60) u76 76),Z894⟩,⟨(R u57 Z1239 57),(R u121 Z2942 121),Z4081,(R u57 Z1239 57)⟩,⟨(R u63 Z1571 63),Z3488,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z474,(R u57 Z2076 57),Z3823,Z474⟩,⟨(R u51 Z946 51),(R u79 Z2421 79),Z3998,(R u51 Z946 51)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z3137 121),(R Z4124 u112 112),(R (R Z1314 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3564,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u36 Z1822 36),Z3619,(R u65 Z26 65)⟩,⟨(R Z534 u15 15),Z2181,Z3879,(R Z534 u15 15)⟩,⟨Z1076,(R u37 (R u21 Z2720 21) 37),Z4032,Z1076⟩,⟨Z1470,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u127 127),Z1470,Z1470⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1906 37),Z3710,(R u1 Z92 1)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z2304 101),(R Z3921 u76 76),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1166 85),(R u57 Z2925 57),Z4059,(R u85 Z1166 85)⟩,⟨(R u78 Z1536 78),Z3352,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨Z162,(R u56 Z2019 56),Z3760,Z162⟩,⟨Z920,Z2372,Z3983,Z920⟩,⟨(R u57 Z1251 57),(R u121 Z3029 121),(R Z4085 u112 112),(R u57 Z1251 57)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3508,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z491 78),(R u121 Z2102 121),Z3829,(R u78 Z491 78)⟩,⟨Z967,(R (R (R Z2460 u16 16) u44 44) u64 64),Z4007,Z967⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z3179 u58 58) u64 64),Z4131,(R (R Z1338 u92 92) u122 122)⟩,⟨(R u36 Z1727 36),Z3570,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3654,(R (R u65 Z34 65) u69 69)⟩,⟨(R u79 Z555 79),(R (R Z2194 u44 44) u59 59),Z3883,(R u79 Z555 79)⟩,⟨(R u21 Z1081 21),(R u56 Z2767 56),Z4037,(R u21 Z1081 21)⟩,⟨Z1501,Z3321,Z1501,Z1501⟩⟩,⟨⟨(R u65 Z116 65),(R u37 Z1911 37),Z3716,(R u65 Z116 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2332,(R (R Z3925 u76 76) u96 96),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u56 Z1191 56),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4066 u96 96),(R u56 Z1191 56)⟩,⟨(R u78 Z1546 78),Z3428,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R u1 Z421 1),(R u56 (R u36 Z2028 36) 56),Z3764,(R u1 Z421 1)⟩,⟨(R u114 Z924 114),Z2382,(R Z3987 u96 96),(R u114 Z924 114)⟩,⟨(R u121 Z1271 121),(R (R Z3101 u92 92) u122 122),(R Z4097 u60 60),(R u121 Z1271 121)⟩,⟨Z1659,Z3515,Z1659,Z1659⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z2138 u44 44) u58 58),Z3833,(R u78 Z503 78)⟩,⟨Z989,(R (R u114 Z2588 114) u122 122),Z4014,Z989⟩,⟨Z1358,Z3198,(R Z4139 u112 112),Z1358⟩,⟨(R Z1760 u100 100),Z3577,(R Z1760 u100 100),(R Z1760 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 (R Z1888 u5 5) 37),Z3661,(R u1 Z43 1)⟩,⟨Z567,Z2219,(R (R Z3895 u72 72) u76 76),Z567⟩,⟨(R u85 Z1107 85),(R u114 Z2797 114),Z4044,(R u85 Z1107 85)⟩,⟨Z1513,Z3326,Z1513,Z1513⟩⟩,⟨⟨Z149,(R u37 Z1959 37),Z3722,Z149⟩,⟨(R u85 (R u65 Z868 65) 85),Z2343,(R Z3930 u76 76),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u56 Z1200 56),(R u121 Z2938 121),(R Z4073 u96 96),(R u56 Z1200 56)⟩,⟨Z1558,Z3436,Z1558,Z1558⟩⟩,⟨⟨Z462,Z2064,Z3791,Z462⟩,⟨Z936,(R u63 Z2388 63),Z3992,Z936⟩,⟨Z1305,(R u57 Z3111 57),Z4114,Z1305⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3524,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z515,(R (R Z2143 u44 44) u58 58),Z3861,Z515⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R u114 Z2593 114) u122 122),Z4020,(R (R Z1015 u28 28) u52 52)⟩,⟨(R Z1388 u92 92),(R Z3210 u122 122),(R Z4165 u60 60),(R Z1388 u92 92)⟩,⟨(R u51 (R u36 Z1773 36) 51),Z3598,(R u51 (R u36 Z1773 36) 51),(R u51 (R u36 Z1773 36) 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1809,Z3616,(R (R u1 Z18 1) u5 5)⟩,⟨Z528,(R Z2167 u122 122),Z3875,Z528⟩,⟨(R u21 Z1057 21),(R u114 Z2688 114),Z4028,(R u21 Z1057 21)⟩,⟨Z1393,(R (R u63 (R (R Z3236 u55 55) u59 59) 63) u64 64),Z1393,Z1393⟩⟩,⟨⟨(R u65 Z70 65),(R u101 Z1898 101),Z3680,(R u65 Z70 65)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z2271 u76 76) u100 100) u112 112),(R (R Z3915 u60 60) u72 72),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1131 21),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4054,(R u21 Z1131 21)⟩,⟨(R Z1526 u14 14),Z3337,(R Z1526 u14 14),(R Z1526 u14 14)⟩⟩,⟨⟨Z158,(R u101 Z1995 101),Z3756,Z158⟩,⟨Z897,Z2361,(R Z3938 u76 76),Z897⟩,⟨(R u57 Z1242 57),(R u121 Z2943 121),Z4082,(R u57 Z1242 57)⟩,⟨(R u79 Z1591 79),Z3491,(R u79 Z1591 79),(R u79 Z1591 79)⟩⟩,⟨⟨Z475,(R u57 Z2080 57),Z3826,Z475⟩,⟨(R u51 Z954 51),(R u79 Z2426 79),(R Z3999 u112 112),(R u51 Z954 51)⟩,⟨Z1331,(R u121 Z3138 121),Z4127,Z1331⟩,⟨Z1712,Z3566,Z1712,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3620,(R u65 Z27 65)⟩,⟨(R Z538 u15 15),Z2188,Z3880,(R Z538 u15 15)⟩,⟨(R u21 Z1077 21),(R u101 (R u85 Z2736 85) 101),Z4034,(R u21 Z1077 21)⟩,⟨(R u85 Z1475 85),Z3317,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1907 37),Z3712,(R u1 Z102 1)⟩,⟨(R u80 (R u79 Z756 79) 80),Z2325,(R Z3922 u76 76),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1182,(R u57 Z2926 57),(R Z4062 u60 60),Z1182⟩,⟨(R u78 Z1543 78),Z3417,(R u78 Z1543 78),(R u78 Z1543 78)⟩⟩,⟨⟨(R u78 Z290 78),(R u36 Z2022 36),Z3761,(R u78 Z290 78)⟩,⟨Z921,(R u78 Z2373 78),Z3984,Z921⟩,⟨Z1256,(R u121 Z3041 121),(R Z4086 u112 112),Z1256⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z3510,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R u121 Z2106 121),Z3830,(R u78 Z492 78)⟩,⟨Z970,(R (R (R Z2461 u16 16) u44 44) u64 64),Z4008,Z970⟩,⟨(R Z1339 u122 122),(R (R Z3180 u58 58) u64 64),(R Z4135 u112 112),(R Z1339 u122 122)⟩,⟨(R Z1737 u50 50),Z3572,(R Z1737 u50 50),(R Z1737 u50 50)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u37 Z1876 37),Z3656,(R u1 Z37 1)⟩,⟨(R u79 Z556 79),(R (R Z2195 u44 44) u59 59),Z3884,(R u79 Z556 79)⟩,⟨(R u21 Z1083 21),(R u56 Z2768 56),Z4039,(R u21 Z1083 21)⟩,⟨Z1504,Z3322,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z117 65),(R u37 Z1913 37),Z3718,(R u65 Z117 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2335,(R Z3926 u76 76),(R u21 (R u1 Z847 1) 21)⟩,⟨Z1193,(R u121 Z2935 121),(R Z4068 u96 96),Z1193⟩,⟨Z1553,Z3432,Z1553,Z1553⟩⟩,⟨⟨(R u65 Z434 65),(R u36 Z2029 36),Z3784,(R u65 Z434 65)⟩,⟨(R u114 Z925 114),Z2383,(R Z3988 u96 96),(R u114 Z925 114)⟩,⟨(R u121 Z1274 121),(R (R Z3102 u92 92) u122 122),(R Z4098 u60 60),(R u121 Z1274 121)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3517,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z2140 u44 44) u58 58),Z3835,(R u78 Z504 78)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R u114 Z2589 114) u122 122),Z4017,(R (R Z1011 u28 28) u52 52)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z3205 u122 122),(R Z4156 u60 60),(R (R Z1363 u28 28) u59 59)⟩,⟨Z1765,Z3578,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u101 Z1889 101),Z3665,(R u1 Z44 1)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2220,(R Z3900 u72 72),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1109 85),(R Z2803 u120 120),(R Z4047 u60 60),(R u85 Z1109 85)⟩,⟨Z1515,Z3327,Z1515,Z1515⟩⟩,⟨⟨(R u36 Z150 36),(R u37 Z1960 37),Z3724,(R u36 Z150 36)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2346,(R (R Z3931 u76 76) u112 112),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u56 Z1201 56),(R u121 Z2939 121),(R Z4074 u96 96),(R u56 Z1201 56)⟩,⟨(R u63 Z1560 63),Z3437,(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z463,(R u57 Z2067 57),Z3792,Z463⟩,⟨Z941,(R u63 Z2390 63),Z3995,Z941⟩,⟨(R (R Z1310 u28 28) u58 58),(R u57 Z3112 57),(R Z4115 u112 112),(R (R Z1310 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3525,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z516,Z2154,Z3866,Z516⟩,⟨(R Z1037 u92 92),(R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59),Z4021,(R Z1037 u92 92)⟩,⟨(R Z1389 u92 92),(R u63 Z3227 63),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u36 Z1774 36),Z3602,(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1814 u100 100) u115 115),Z3617,(R u65 Z22 65)⟩,⟨Z532,(R Z2168 u122 122),Z3876,Z532⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 (R u21 Z2710 21) 37),Z4029,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u21 Z1449 21),(R u63 (R (R Z3237 u55 55) u59 59) 63),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u101 (R Z1904 u69 69) 101),Z3707,(R u65 Z71 65)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z2275 u76 76) u100 100) u112 112),(R Z3916 u72 72),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1156 85),(R u57 Z2923 57),Z4055,(R u85 Z1156 85)⟩,⟨(R u78 Z1532 78),Z3339,(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩,⟨⟨(R u36 Z159 36),(R u36 Z2016 36),Z3758,(R u36 Z159 36)⟩,⟨(R Z906 u50 50),(R u78 Z2362 78),Z3981,(R Z906 u50 50)⟩,⟨(R u57 Z1245 57),(R u121 Z2944 121),Z4083,(R u57 Z1245 57)⟩,⟨(R u79 Z1596 79),Z3495,(R u79 Z1596 79),(R u79 Z1596 79)⟩⟩,⟨⟨Z479,(R u121 Z2093 121),Z3827,Z479⟩,⟨(R u51 Z956 51),(R (R Z2456 u44 44) u64 64),(R Z4000 u112 112),(R u51 Z956 51)⟩,⟨(R (R Z1336 u92 92) u122 122),Z3158,Z4128,(R (R Z1336 u92 92) u122 122)⟩,⟨(R u36 Z1723 36),Z3568,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3632,(R u65 Z31 65)⟩,⟨(R u79 Z550 79),(R (R Z2191 u44 44) u59 59),Z3881,(R u79 Z550 79)⟩,⟨(R u21 Z1078 21),(R u101 (R u85 Z2745 85) 101),(R Z4035 u96 96),(R u21 Z1078 21)⟩,⟨Z1496,Z3318,Z1496,Z1496⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1908 37),Z3713,(R u1 Z103 1)⟩,⟨Z830,Z2329,(R Z3923 u76 76),Z830⟩,⟨Z1187,(R u57 Z2927 57),Z4063,Z1187⟩,⟨Z1544,Z3424,Z1544,Z1544⟩⟩,⟨⟨Z372,(R u56 (R u36 Z2023 36) 56),Z3762,Z372⟩,⟨(R u114 Z922 114),(R u78 Z2374 78),Z3985,(R u114 Z922 114)⟩,⟨(R u121 Z1265 121),(R Z3099 u122 122),Z4091,(R u121 Z1265 121)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z3512,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩⟩,⟨⟨Z495,Z2117,Z3831,Z495⟩,⟨(R Z984 u115 115),Z2488,(R Z4011 u60 60),(R Z984 u115 115)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z3181 u58 58) u64 64),(R Z4136 u112 112),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u114 Z1755 114),Z3574,(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z1880 37),Z3658,(R u1 Z38 1)⟩,⟨(R u79 Z557 79),Z2217,Z3885,(R u79 Z557 79)⟩,⟨(R u21 Z1085 21),(R Z2778 u50 50),Z4040,(R u21 Z1085 21)⟩,⟨Z1507,Z3323,Z1507,Z1507⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1936 101),Z3719,(R u65 Z129 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2340,(R Z3927 u76 76),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u56 Z1195 56),(R u121 Z2936 121),(R Z4069 u96 96),(R u56 Z1195 56)⟩,⟨Z1554,Z3433,Z1554,Z1554⟩⟩,⟨⟨Z455,(R u56 (R u36 Z2030 36) 56),Z3787,Z455⟩,⟨(R u114 Z927 114),(R u63 Z2385 63),Z3990,(R u114 Z927 114)⟩,⟨(R u121 Z1277 121),Z3105,Z4099,(R u121 Z1277 121)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3521,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z505,(R (R Z2141 u44 44) u58 58),Z3841,Z505⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R u114 Z2591 114) u122 122),Z4018,(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z3207 u122 122),(R Z4157 u60 60),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u36 Z1770 36),Z3579,(R u36 Z1770 36),(R u36 Z1770 36)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1890 101),Z3666,(R u1 Z45 1)⟩,⟨(R (R Z589 u28 28) u44 44),Z2221,(R (R Z3903 u72 72) u96 96),(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1111 85),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z4048,(R u85 Z1111 85)⟩,⟨Z1518,Z3328,Z1518,Z1518⟩⟩,⟨⟨(R u36 Z151 36),(R u37 Z1969 37),Z3742,(R u36 Z151 36)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z2351 u14 14),(R Z3934 u76 76),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u56 Z1202 56),(R u121 Z2940 121),(R (R Z4076 u60 60) u96 96),(R u56 Z1202 56)⟩,⟨(R u63 Z1562 63),Z3439,(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩,⟨⟨Z469,(R u57 Z2070 57),Z3816,Z469⟩,⟨(R u51 Z943 51),(R u63 Z2394 63),Z3996,(R u51 Z943 51)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u63 (R u57 Z3117 57) 63),Z4118,(R (R Z1311 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3560,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z520,Z2158,Z3868,Z520⟩,⟨(R Z1039 u92 92),(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z4023,(R Z1039 u92 92)⟩,⟨(R Z1390 u92 92),(R (R u63 (R (R Z3232 u55 55) u59 59) 63) u64 64),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u51 (R u36 Z1775 36) 51),Z3603,(R u51 (R u36 Z1775 36) 51),(R u51 (R u36 Z1775 36) 51)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u36 Z1819 36),Z3618,(R u65 Z23 65)⟩,⟨(R Z533 u15 15),Z2170,Z3877,(R Z533 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 (R u21 Z2719 21) 37),(R Z4031 u60 60),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u21 Z1452 21),(R (R (R (R Z3314 u96 96) u112 112) u120 120) u127 127),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z88,Z1905,Z3708,Z88⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z2278 37),(R Z3920 u76 76),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1157 85),(R u57 Z2924 57),(R Z4056 u112 112),(R u85 Z1157 85)⟩,⟨Z1533,Z3341,Z1533,Z1533⟩⟩,⟨⟨(R u36 Z161 36),(R u56 (R u36 Z2017 36) 56),Z3759,(R u36 Z161 36)⟩,⟨(R Z908 u50 50),(R u78 Z2365 78),Z3982,(R Z908 u50 50)⟩,⟨(R u57 Z1248 57),(R u121 Z3028 121),Z4084,(R u57 Z1248 57)⟩,⟨Z1608,Z3501,Z1608,Z1608⟩⟩,⟨⟨(R Z484 u14 14),(R u121 Z2100 121),Z3828,(R Z484 u14 14)⟩,⟨Z957,(R (R (R Z2458 u16 16) u44 44) u64 64),Z4006,Z957⟩,⟨(R (R Z1337 u92 92) u122 122),Z3178,(R Z4130 u60 60),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u36 Z1725 36),Z3569,(R u36 Z1725 36),(R u36 Z1725 36)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3653,(R u65 Z32 65)⟩,⟨(R u79 Z551 79),(R (R Z2193 u44 44) u59 59),Z3882,(R u79 Z551 79)⟩,⟨(R u21 Z1080 21),Z2753,Z4036,(R u21 Z1080 21)⟩,⟨Z1500,Z3319,Z1500,Z1500⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1910 37),Z3715,(R u1 Z104 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2330,(R Z3924 u76 76),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u56 Z1189 56),(R u57 Z2928 57),(R Z4065 u96 96),(R u56 Z1189 56)⟩,⟨(R u78 Z1545 78),Z3427,(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R u1 Z408 1),(R u56 Z2025 56),Z3763,(R u1 Z408 1)⟩,⟨Z923,(R u78 Z2375 78),Z3986,Z923⟩,⟨(R u121 Z1268 121),(R (R Z3100 u92 92) u122 122),Z4093,(R u121 Z1268 121)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z3514,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z502 78),Z2135,Z3832,(R u78 Z502 78)⟩,⟨(R Z985 u115 115),(R u114 Z2586 114),(R Z4012 u60 60),(R Z985 u115 115)⟩,⟨Z1341,(R (R Z3184 u58 58) u64 64),(R (R Z4138 u60 60) u112 112),Z1341⟩,⟨(R u114 Z1758 114),Z3575,(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z1885 37),Z3660,(R u1 Z39 1)⟩,⟨Z558,Z2218,Z3886,Z558⟩,⟨(R u85 Z1104 85),(R u114 Z2796 114),(R Z4041 u112 112),(R u85 Z1104 85)⟩,⟨Z1511,Z3325,Z1511,Z1511⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1937 101),Z3721,(R u65 Z130 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2341,(R Z3929 u76 76),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u56 Z1197 56),(R u121 Z2937 121),(R (R Z4070 u96 96) u112 112),(R u56 Z1197 56)⟩,⟨(R u63 Z1557 63),Z3434,(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z459,(R u56 Z2031 56),Z3789,Z459⟩,⟨(R u114 Z929 114),Z2387,Z3991,(R u114 Z929 114)⟩,⟨Z1288,(R u63 (R u57 Z3106 57) 63),Z4100,Z1288⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3522,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z512,(R Z2142 u58 58),Z3854,Z512⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R u114 Z2592 114) u122 122),(R Z4019 u96 96),(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z3209 u122 122),Z4158,(R (R Z1365 u28 28) u59 59)⟩,⟨(R u51 (R u36 Z1771 36) 51),Z3591,(R u51 (R u36 Z1771 36) 51),(R u51 (R u36 Z1771 36) 51)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u101 Z1892 101),Z3668,(R u65 Z63 65)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z2222,(R Z3908 u72 72),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z1128,(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64),(R Z4050 u96 96),Z1128⟩,⟨(R Z1524 u14 14),Z3331,(R Z1524 u14 14),(R Z1524 u14 14)⟩⟩,⟨⟨Z155,(R u37 Z1971 37),Z3746,Z155⟩,⟨Z883,(R Z2353 u14 14),(R Z3935 u76 76),Z883⟩,⟨Z1235,(R u121 Z2941 121),(R Z4077 u96 96),Z1235⟩,⟨(R u63 Z1566 63),Z3445,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨Z473,(R u57 Z2074 57),Z3817,Z473⟩,⟨(R u51 Z945 51),(R u63 Z2399 63),Z3997,(R u51 Z945 51)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u63 (R u57 Z3118 57) 63),(R Z4121 u60 60),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3563,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z521,(R Z2164 u122 122),Z3873,Z521⟩,⟨(R Z1041 u92 92),(R (R (R u51 Z2618 51) u52 52) u59 59),Z4024,(R Z1041 u92 92)⟩,⟨(R Z1391 u92 92),(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u51 Z1782 51),Z3614,(R u51 Z1782 51),(R u51 Z1782 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

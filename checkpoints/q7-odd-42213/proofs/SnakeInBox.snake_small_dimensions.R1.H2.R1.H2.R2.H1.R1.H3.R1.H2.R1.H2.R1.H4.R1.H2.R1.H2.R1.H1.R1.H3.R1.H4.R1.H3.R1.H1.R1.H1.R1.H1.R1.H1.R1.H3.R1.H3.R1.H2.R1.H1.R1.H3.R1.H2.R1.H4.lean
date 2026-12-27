import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2750554 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819308711) (lf 17114587343) (lf 3547567)) (node (lf 113809185431687) (lf 1728707) (lf 128108541542568) (lf 3424627)) (node (lf 1351843) (lf 7449747535) (lf 3080313) (lf 16643981347)) (node (lf 4094042157) (lf 6376104027) (lf 141304291885304) (lf 16913358972))) (node (node (lf 303109) (lf 12819341499) (lf 9445746397716005191840) (lf 3293515)) (node (lf 115460667555987) (lf 1630279) (lf 8389501005) (lf 3506557)) (node (lf 125906229469349) (lf 663631) (lf 8523833435) (lf 139649252048936)) (node (lf 1433647) (lf 53332555767837) (lf 3547567) (lf 1433647))) (node (node (lf 9597689991) (lf 8389107757) (lf 1603340847750348836) (lf 3440993)) (node (lf 10537361555) (lf 180325276221448) (lf 69826438291535) (lf 138548129792016)) (node (lf 11342766215) (lf 6107586579) (lf 141304224768237) (lf 16644595832)) (node (lf 8781505959783715618958) (lf 139103053766813) (lf 3178789) (lf 8781505959783715618958))) (node (node (lf 2751602697) (lf 1432213954964701230) (lf 13208364209366475784230) (lf 3457383)) (node (lf 12819112091) (lf 6241787981) (lf 202317522141232) (lf 11275624488)) (node (lf 8560081976655523119240) (lf 120960574963908) (lf 141304358985967) (lf 138553498501216)) (node (lf 1482931) (lf 12913288357932669026382) (lf 3309867) (lf 1482931)))) (node (node (node (lf 1335429) (lf 12752191654) (lf 193520556818524) (lf 3211591)) (node (lf 10035389090457605750792) (lf 6778626117) (lf 893035) (lf 3424633)) (node (lf 1351717) (lf 14027448519) (lf 3080313) (lf 17046683683)) (node (lf 4094009357) (lf 16846135515) (lf 3162371) (lf 139654620758136))) (node (node (lf 11074084997) (lf 16845856923) (lf 1859683) (lf 3424597)) (node (lf 237573) (lf 15503843527) (lf 139104127590605) (lf 3408255)) (node (lf 125905692565637) (lf 6510223437) (lf 16980599003) (lf 125356405981236)) (node (lf 4228243495) (lf 68725718556749) (lf 3490065) (lf 4228243495))) (node (node (lf 13355835527) (lf 139100906021045) (lf 130307497435301) (lf 3539297)) (node (lf 120407060603027) (lf 1695949) (lf 140203773452463) (lf 98966515908636)) (node (lf 15503581351) (lf 14295916691) (lf 1153060609606910172) (lf 125358553464916)) (node (lf 401455) (lf 139103322218701) (lf 3227943) (lf 401455))) (node (node (lf 92368171745412) (lf 1564847) (lf 127008828350631) (lf 3342701)) (node (lf 122058542678158) (lf 7315496973) (lf 1007667) (lf 1597603)) (node (lf 10994736881380318609442) (lf 14967054535) (lf 140204578824415) (lf 15772450916)) (node (lf 1466515) (lf 15101321435) (lf 3391797) (lf 1466515)))) (node (node (node (lf 1597575) (lf 16711622825) (lf 123710025179345) (lf 3424585)) (node (lf 7674566190327676371080) (lf 55531042086981) (lf 1941739) (lf 3539321)) (node (lf 55528088969221) (lf 14966972615) (lf 140754200363224) (lf 116559507521576)) (node (lf 15906250925) (lf 1810525) (lf 3252619) (lf 15906250925))) (node (node (lf 13221798021) (lf 4094124061) (lf 8634112179769926238370) (lf 3244381)) (node (lf 696325) (lf 1035941177349128326) (lf 1067481769849749676) (lf 3539327)) (node (lf 8412526040113556504708) (lf 6510223377) (lf 16846119099) (lf 136351522422836)) (node (lf 12819243183) (lf 105181121531399715726917660) (lf 3211543) (lf 12819243183))) (node (node (lf 2751537159) (lf 139100905971869) (lf 1062975421309026468) (lf 3391845)) (node (lf 4093878285) (lf 1695939) (lf 1144045712696787118) (lf 125354795368476)) (node (lf 26940786663461) (lf 1744981) (lf 1153060608667254972) (lf 136353669906516)) (node (lf 401449) (lf 121510330736797) (lf 3424553) (lf 401449))) (node (node (lf 95117487743109) (lf 4228358193) (lf 1044962122311188646) (lf 3408241)) (node (lf 15100813457) (lf 15906480325) (lf 2056419) (lf 15033720928)) (node (lf 1433763) (lf 14899937478) (lf 1153061709118554302) (lf 15435915366)) (node (lf 1387141674136125476) (lf 15101321423) (lf 3277119) (lf 1387141674136125476)))) (node (node (node (lf 1089541) (lf 4228358203) (lf 123709622460577) (lf 3162443)) (node (lf 7674638256168252833928) (lf 125907840311429) (lf 1941613) (lf 3391869)) (node (lf 99517413531813) (lf 16040714383) (lf 2056315) (lf 11275165736)) (node (lf 12684992653) (lf 68725718605909) (lf 3350935) (lf 12684992653))) (node (node (lf 4764803079) (lf 4094074925) (lf 1603340847750594628) (lf 3211615)) (node (lf 152833659912198) (lf 180325276237892) (lf 7449927759) (lf 123154966773776)) (node (lf 10846892702916925472774) (lf 114912791199888) (lf 1711436586065690716) (lf 15033983072)) (node (lf 11745419407) (lf 139103322218715) (lf 3473689) (lf 11745419407))) (node (node (lf 73733) (lf 1135011022429847708) (lf 1612349146651181126) (lf 3539301)) (node (lf 990895282853224602) (lf 1925339) (lf 7315529777) (lf 136349911810076)) (node (lf 1333091880732491784) (lf 121510599237829) (lf 1720444884832075870) (lf 126458870415456)) (node (lf 97318390276241) (lf 9298154428528259072156) (lf 3162411) (lf 97318390276241))) (node (node (lf 112711552966797) (lf 21475344432) (lf 128108608659625) (lf 3506545)) (node (lf 303139) (lf 8707854109071898083468) (lf 1859763) (lf 15436374118)) (node (lf 1925307) (lf 16711950553) (lf 141304359002361) (lf 139653412798566)) (node (lf 101167217918116) (lf 17114587355) (lf 3440961) (lf 101167217918116))))) (node (node (node (node (lf 1161947396767268868) (lf 104465954128038) (lf 1843297) (lf 3178821)) (node (lf 11745239183) (lf 1859779) (lf 136355080093864) (lf 3252619)) (node (lf 1368227) (lf 6375989319) (lf 3080313) (lf 16644333688)) (node (lf 7315267629) (lf 8255168603) (lf 141304291885280) (lf 17046683755))) (node (node (lf 565253) (lf 12685107355) (lf 9445746397716005126304) (lf 3342667)) (node (lf 237587) (lf 6912860231) (lf 8389500973) (lf 3539325)) (node (lf 125905424130181) (lf 6510223439) (lf 8523833403) (lf 13087703092)) (node (lf 3288719399) (lf 68725987057741) (lf 3383707) (lf 3288719399))) (node (node (lf 11208302727) (lf 8389107741) (lf 130307497681061) (lf 3473761)) (node (lf 12550643867) (lf 745549) (lf 69826438291503) (lf 10469269532)) (node (lf 15503532199) (lf 1522266157712302098) (lf 139105067180253) (lf 16913031292)) (node (lf 1450033) (lf 123709890928845) (lf 3227941) (lf 1450033))) (node (node (lf 335881) (lf 1564859) (lf 131407277777095) (lf 3506535)) (node (lf 12819062927) (lf 7315529805) (lf 202317387923504) (lf 12080021539)) (node (lf 8560118005452542083208) (lf 120960776315076) (lf 141304358887647) (lf 139653010145376)) (node (lf 12550840499) (lf 1576312652513886286) (lf 3326251) (lf 12550840499)))) (node (node (node (lf 1597573) (lf 12752142502) (lf 193520556818512) (lf 3293511)) (node (lf 10035389090457605734408) (lf 6778691653) (lf 909419) (lf 3449251)) (node (lf 55528357437477) (lf 14966989007) (lf 141303956185305) (lf 17046986878)) (node (lf 7315365933) (lf 14832853147) (lf 3187075) (lf 139654889193596))) (node (node (lf 13221568645) (lf 9224227824150620029082) (lf 6913040483) (lf 3490133)) (node (lf 434205) (lf 13893165191) (lf 139104127590573) (lf 3441023)) (node (lf 125906229436549) (lf 794705) (lf 16980598971) (lf 126455917625396)) (node (lf 7449468967) (lf 68725718556701) (lf 3522833) (lf 7449468967))) (node (node (lf 13356032135) (lf 139100906021021) (lf 1062977070778040516) (lf 3162467)) (node (lf 14698111123) (lf 1679555) (lf 131407143362735) (lf 13087506460)) (node (lf 15503515783) (lf 1794259) (lf 1153060609606910140) (lf 126458065109076)) (node (lf 3288703017) (lf 123709890863261) (lf 3326247) (lf 3288703017))) (node (node (lf 1155085) (lf 17114325167) (lf 131407143297191) (lf 3162479)) (node (lf 122058542629006) (lf 14027432133) (lf 811091) (lf 14227767331)) (node (lf 1433773) (lf 122060287918278) (lf 140204578824383) (lf 136354743648356)) (node (lf 12550824083) (lf 15101321423) (lf 3473717) (lf 12550824083)))) (node (node (node (lf 1335443) (lf 136901614280873) (lf 141302345490649) (lf 3457353)) (node (lf 7674638247921714299016) (lf 11953940565911115702276) (lf 1958123) (lf 3187075)) (node (lf 88253503491431971867082756) (lf 16040714439) (lf 140754200363192) (lf 123156577386536)) (node (lf 12684992677) (lf 53332555817045) (lf 3260675) (lf 12684992677))) (node (node (lf 882795696314450053) (lf 8389107771) (lf 1876069) (lf 3277149)) (node (lf 696373) (lf 5436399685) (lf 1135037413930401964) (lf 92368640737296)) (node (lf 1368103) (lf 123709085573265) (lf 9372081034554964132026) (lf 138550545711156)) (node (lf 11879702671) (lf 105181121517887267174711324) (lf 3227927) (lf 11879702671))) (node (node (lf 73735) (lf 139100905906333) (lf 1062977070777794724) (lf 3424613)) (node (lf 6241624093) (lf 1794255) (lf 7449976913) (lf 126454307012636)) (node (lf 1333091880732508196) (lf 6241820741) (lf 2089087) (lf 138552693194836)) (node (lf 3288670225) (lf 139103053717661) (lf 3457321) (lf 3288670225))) (node (node (lf 95118293082253) (lf 175926021685296) (lf 1071984270166769830) (lf 3441009)) (node (lf 123705863938193) (lf 13758931085) (lf 2056403) (lf 15301640227)) (node (lf 1532079) (lf 14899888326) (lf 1153061709118423230) (lf 15772467302)) (node (lf 101716973740197) (lf 17114603743) (lf 3350935) (lf 101716973740197)))) (node (node (node (lf 73733) (lf 4094124083) (lf 141302345441441) (lf 3195211)) (node (lf 1204243) (lf 125908377182341) (lf 8389501029) (lf 3416479)) (node (lf 95119098552453) (lf 8781650092566125265038) (lf 8523849851) (lf 15771959336)) (node (lf 15906349229) (lf 68725718605853) (lf 3416479) (lf 15906349229))) (node (node (lf 2617434119) (lf 4094074909) (lf 1603340847750594596) (lf 3318163)) (node (lf 188425) (lf 1477224662940811272) (lf 7449927727) (lf 125353990062096)) (node (lf 10847144907794593103878) (lf 1728595) (lf 1711436586065690684) (lf 15302418532)) (node (lf 16040452263) (lf 123709890977949) (lf 3490073) (lf 16040452263))) (node (node (lf 2751537157) (lf 1564735) (lf 1612349146651181094) (lf 3359079)) (node (lf 8117414157133615939724) (lf 1053962173398220994) (lf 202317522370640) (lf 138548935098396)) (node (lf 101716168335525) (lf 990910679573217476) (lf 1720444884832075838) (lf 15033262176)) (node (lf 97318457409704) (lf 1826911) (lf 3195179) (lf 97318457409704))) (node (node (lf 918828892453707908) (lf 21475328048) (lf 136904835915945) (lf 3539313)) (node (lf 319523) (lf 1695823) (lf 1728691) (lf 1925155)) (node (lf 1053944579064430754) (lf 136904298930389) (lf 141304359002337) (lf 16643981419)) (node (lf 103366241173668) (lf 17114587343) (lf 3473729) (lf 103366241173668))))) (node (node (node (node (lf 1106053) (lf 12752191666) (lf 53332690051153) (lf 3227973)) (node (lf 13892722831) (lf 1613893) (lf 136355080077480) (lf 3375481)) (node (lf 1466531) (lf 7449731143) (lf 3080313) (lf 16912449571)) (node (lf 4094009381) (lf 104576584825608357357961242) (lf 141304291852512) (lf 17047576702))) (node (node (lf 4630814725) (lf 16845889723) (lf 9445746397715736690848) (lf 3227987)) (node (lf 434195) (lf 6912794631) (lf 68726792429645) (lf 3359103)) (node (lf 99517413499013) (lf 6510223437) (lf 8255135803) (lf 116560312827956)) (node (lf 4228259887) (lf 53332555702301) (lf 3178765) (lf 4228259887))) (node (node (lf 13355786375) (lf 95509714816837451367415836) (lf 125909316706469) (lf 3490145)) (node (lf 14698127515) (lf 745551) (lf 110621361574202983892762670) (lf 10940022812)) (node (lf 127004935774343) (lf 1745107) (lf 139105067180221) (lf 17047249022)) (node (lf 3288719401) (lf 139103322218709) (lf 3309861) (lf 3288719401))) (node (node (lf 92918464454791) (lf 17114325179) (lf 131407277777063) (lf 3539303)) (node (lf 122056529363086) (lf 6241755205) (lf 1007715) (lf 12080930868)) (node (lf 8560118009301034107016) (lf 14967054547) (lf 141304358887615) (lf 126459138850916)) (node (lf 12148170899) (lf 1576329145188302926) (lf 3227955) (lf 12148170899)))) (node (node (node (lf 1204359) (lf 12416622761) (lf 193520556802128) (lf 3342663)) (node (lf 97316511015053) (lf 5704818693) (lf 876643) (lf 3473785)) (node (lf 29139809902597) (lf 16040730831) (lf 141303956185273) (lf 98967321215016)) (node (lf 11879686309) (lf 16846119067) (lf 3195139) (lf 11879686309))) (node (node (lf 11074117765) (lf 1548349) (lf 13060772241828668530722) (lf 3391835)) (node (lf 696349) (lf 127007486173319) (lf 130307497500845) (lf 3473791)) (node (lf 6641602578041397330052) (lf 6510223377) (lf 17114816731) (lf 12080472116)) (node (lf 7449600047) (lf 105180088500219139439820828) (lf 3227925) (lf 7449600047))) (node (node (lf 891803995215036551) (lf 103915996946589) (lf 1062977070778040484) (lf 3342691)) (node (lf 14698373275) (lf 1794253) (lf 140203773255855) (lf 116558702215196)) (node (lf 8486285992611741450374) (lf 1728659) (lf 1153060609606779068) (lf 14227955796)) (node (lf 401453) (lf 139103322218653) (lf 3375401) (lf 401453))) (node (node (lf 9887797121271134789636) (lf 2089151) (lf 1071984270166999238) (lf 3285391)) (node (lf 10805813393) (lf 15906513101) (lf 811059) (lf 14228414548)) (node (lf 1532077) (lf 14899937490) (lf 140203773386943) (lf 138553766936676)) (node (lf 1482805) (lf 17114603743) (lf 3522869) (lf 1482805)))) (node (node (node (lf 1597587) (lf 136351858458792) (lf 141302345474265) (lf 3490121)) (node (lf 7674638256168252850316) (lf 125908377247941) (lf 1925347) (lf 3219847)) (node (lf 88255274378863047984037892) (lf 13893165199) (lf 140754200232120) (lf 125355600674856)) (node (lf 11611185293) (lf 68725987057755) (lf 3293443) (lf 11611185293))) (node (node (lf 1105927) (lf 68723570860085) (lf 59930162520133) (lf 3293533)) (node (lf 5704687645) (lf 4765294601) (lf 1957999) (lf 98965710602256)) (node (lf 56628003282983) (lf 123709085556881) (lf 2072701) (lf 139650057355316)) (node (lf 16040468655) (lf 105181121531399715324264476) (lf 3277079) (lf 16040468655))) (node (node (lf 2751537159) (lf 851282596235411612) (lf 1892455) (lf 3457381)) (node (lf 121506840682651) (lf 1925327) (lf 7449976881) (lf 10469859356)) (node (lf 1333088032240467976) (lf 1531274456545771588) (lf 69827243532351) (lf 139652204838996)) (node (lf 401425) (lf 139103053652125) (lf 3506473) (lf 401425))) (node (node (lf 112710479126669) (lf 21475344444) (lf 1071983720075411622) (lf 3457393)) (node (lf 123156108116112) (lf 15906611405) (lf 2056371) (lf 15302156388)) (node (lf 1925295) (lf 15101272277) (lf 1153061708313116862) (lf 136354877866086)) (node (lf 846777897163571364) (lf 17114587355) (lf 3375425) (lf 846777897163571364)))) (node (node (node (lf 4630585349) (lf 8254890043) (lf 9445746397716005191888) (lf 3244363)) (node (lf 188435) (lf 954875284410613892) (lf 7315693645) (lf 3441021)) (node (lf 125905692598437) (lf 1712209) (lf 8389615707) (lf 136350717116456)) (node (lf 15906218125) (lf 53332555767885) (lf 3449251) (lf 15906218125))) (node (node (lf 4764917767) (lf 8389107765) (lf 1603336999258325028) (lf 3375457)) (node (lf 18790662152) (lf 180324605132808) (lf 8523735119) (lf 9664552976)) (node (lf 11745435815) (lf 6107603027) (lf 1711436586065559612) (lf 15436636262)) (node (lf 16040583343) (lf 139103053766869) (lf 3522841) (lf 16040583343))) (node (node (lf 2751602697) (lf 8523341883) (lf 1612345298024710182) (lf 3408231)) (node (lf 990895282853224588) (lf 1679437) (lf 202317522370608) (lf 139648446742556)) (node (lf 128105521160359) (lf 120960776315090) (lf 1720444884831944766) (lf 15772418144)) (node (lf 3959857203) (lf 69825498701915) (lf 3244331) (lf 3959857203))) (node (node (lf 1171471) (lf 1614019) (lf 136904835899561) (lf 3359091)) (node (lf 417827) (lf 5436465223) (lf 137454121795762) (lf 1335403)) (node (lf 1417261) (lf 136354476007636) (lf 141304358969569) (lf 16644923512)) (node (lf 103366442524836) (lf 1827023) (lf 3506497) (lf 103366442524836))))) (node (node (node (node (lf 1204357) (lf 12349489318) (lf 1585320401457348688) (lf 3293509)) (node (lf 927837190414786694) (lf 5704884293) (lf 1925227) (lf 3408249)) (node (lf 1859747) (lf 7449862223) (lf 3080313) (lf 16912769148)) (node (lf 7315234853) (lf 14967087323) (lf 141304157634784) (lf 138555109113976))) (node (node (lf 9463472261) (lf 12550824091) (lf 9445746396616225063072) (lf 3391829)) (node (lf 696339) (lf 1468229558850871302) (lf 110016824868412175078228012) (lf 3383707)) (node (lf 125906229502117) (lf 663629) (lf 17114833147) (lf 123157382692916)) (node (lf 7449485359) (lf 68725987057693) (lf 3293453) (lf 7449485359))) (node (node (lf 11208351879) (lf 103916399665309) (lf 130307766132933) (lf 3514795)) (node (lf 102814874558611) (lf 1486246157188972620) (lf 140203773452495) (lf 92369446043676)) (node (lf 11745419399) (lf 14698586323) (lf 141304224653533) (lf 123159530176596)) (node (lf 3288719401) (lf 123709890928797) (lf 3326245) (lf 3288719401))) (node (node (lf 92918464454789) (lf 17114325179) (lf 128108608413863) (lf 3309933)) (node (lf 122058542678170) (lf 7315628109) (lf 1007699) (lf 1597475)) (node (lf 385069) (lf 14564352199) (lf 141304358756543) (lf 15301697636)) (node (lf 1532083) (lf 15101321435) (lf 3309875) (lf 1532083)))) (node (node (node (lf 1335431) (lf 16711622837) (lf 141302345490653) (lf 3408201)) (node (lf 6493974569610265067656) (lf 6778560517) (lf 1007723) (lf 3506553)) (node (lf 55528894308389) (lf 14027448463) (lf 141303956054201) (lf 13087604776)) (node (lf 12685025453) (lf 9224371956933029675162) (lf 3227907) (lf 12685025453))) (node (node (lf 13221601413) (lf 4094124085) (lf 15504023779) (lf 3178845)) (node (lf 434181) (lf 15503777927) (lf 139104127393965) (lf 3506559)) (node (lf 8412490009117514285188) (lf 663569) (lf 17114816699) (lf 15772057652)) (node (lf 11879702695) (lf 105181121531399715726983196) (lf 3277077) (lf 11879702695))) (node (node (lf 1122313) (lf 139100905971885) (lf 1044961022799544484) (lf 3375461)) (node (lf 1286173) (lf 1925325) (lf 1076488969238724782) (lf 123155772080156)) (node (lf 1384489) (lf 14698569875) (lf 1139548160517701820) (lf 15772319828)) (node (lf 3288670225) (lf 139103053717709) (lf 3408169) (lf 3288670225))) (node (node (lf 86321394720901) (lf 17114325167) (lf 1071984270166999206) (lf 3375473)) (node (lf 15100813469) (lf 14832738501) (lf 1666398938913718322) (lf 15033172003)) (node (lf 1925293) (lf 14497235142) (lf 1153061709118554334) (lf 139653278580836)) (node (lf 4094074917) (lf 1843423) (lf 3326269) (lf 4094074917)))) (node (node (node (lf 873787397950718084) (lf 1531963) (lf 141302345441489) (lf 3539273)) (node (lf 7674638256168252850312) (lf 117111747289221) (lf 2056427) (lf 3375485)) (node (lf 88255274414894044026257412) (lf 16040845519) (lf 136904768684216) (lf 126455112319016)) (node (lf 15906218149) (lf 53332555816989) (lf 3326211) (lf 15906218149))) (node (node (lf 2617319431) (lf 68723570860061) (lf 59930162274341) (lf 3342685)) (node (lf 10182981059645553131524) (lf 5436383241) (lf 8523735143) (lf 116557896908816)) (node (lf 56627600613383) (lf 123159329751244) (lf 68726792364093) (lf 14228676692)) (node (lf 12819226791) (lf 123709890978005) (lf 3424537) (lf 12819226791))) (node (node (lf 2751537157) (lf 1135011022429913260) (lf 61029808136231) (lf 3506533)) (node (lf 990879889489084556) (lf 1794243) (lf 7449747505) (lf 15771861020)) (node (lf 1333091880732508168) (lf 119311307530437) (lf 69826438225983) (lf 125359358771296)) (node (lf 97318524493969) (lf 8265136760400524181660) (lf 3522857) (lf 97318524493969))) (node (node (lf 95118293049477) (lf 175926021685296) (lf 136904835916005) (lf 3482023)) (node (lf 1335331) (lf 15906480269) (lf 1859795) (lf 15435874339)) (node (lf 1532067) (lf 16711885013) (lf 1148555359906676926) (lf 138553901154406)) (node (lf 103366442524850) (lf 1827035) (lf 3408193) (lf 103366442524850)))) (node (node (node (lf 106501) (lf 4228341811) (lf 8302034753247350751392) (lf 3260747)) (node (lf 417811) (lf 1026932878448541828) (lf 7315693613) (lf 3473789)) (node (lf 99517145063557) (lf 6510223439) (lf 8389615675) (lf 138549740404776)) (node (lf 8707709976289488437388) (lf 68725987057749) (lf 3514795) (lf 8707709976289488437388))) (node (node (lf 4765048839) (lf 4094009373) (lf 13134568224772871192612) (lf 3408225)) (node (lf 1270046982634954770) (lf 180325276237832) (lf 8523735087) (lf 136349106503696)) (node (lf 127005338443943) (lf 5704933395) (lf 1711436585126035516) (lf 1597547)) (node (lf 16040452239) (lf 121510733455517) (lf 3293467) (lf 16040452239))) (node (node (lf 139273) (lf 8523341871) (lf 1612349146650951718) (lf 3424615)) (node (lf 10805797007) (lf 5436448837) (lf 1657385143260282928) (lf 11274616867)) (node (lf 8560118009301034123428) (lf 118761551708356) (lf 1720444884026638398) (lf 136354475212896)) (node (lf 11289668610479358230546) (lf 69825498701903) (lf 3260715) (lf 11289668610479358230546))) (node (node (lf 9731956871) (lf 1630403) (lf 136355080093924) (lf 3391859)) (node (lf 811043) (lf 6376005711) (lf 2039929) (lf 1925283)) (node (lf 3288703013) (lf 1794139) (lf 141304224751841) (lf 16912449643)) (node (lf 12416606375) (lf 2089183) (lf 3522881) (lf 12416606375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8ec2a783d30db1 0x9340fe478d845a 0x784102478f824a 0x1e4e28d855c8f23) (w 0x1e5629c84e706a9 0x19c43cbc69b0ca1 0x1e6e1fd836a8f33 0x18fc3cec69b0d31)) (q (w 0x10243d0c5390f3f 0x1e9627c846e8f47 0x24a3d3c4b70ab5 0x1ee16d807b0102) (w 0xb6a040c4f30add 0xd723d4c3f107d2 0x15223d5c54909e6 0x1a9c35247ad8a4e))) (q (q (w 0x14e43ce86708f5f 0x15e43d647b189b6 0x1ed621584588f67 0x141435286a70d09) (w 0x1ee634d85f68f6f 0x15323ddc6950c35 0x1a9c31e47bd8a4e 0x1f0620587bf8d4a)) (q (w 0x168e2d1867d09dd 0x82233ec5790a21 0x9b410247c384da 0x1f1e34d86268f8b) (w 0x17f43e4c6470c89 0x18a23e6c40b0f97 0xfbc1b646298d16 0x1f46293854a8f9f)))) (q (q (q (w 0x464090876902f5 0x51402647d38202 0x1f5e35385f48fab 0x153a3ecc6a70d2d) (w 0x19ba3edc3910932 0x1e6427147dd8d4e 0x14142cf868e8fbf 0x18ec31047e18c8a)) (q (w 0x1f8e0b482c70bc2 0x178a3f2c141040d 0x1a1a2f1c1690b32 0x1f9e28285e90d36) (w 0x10323f4c34506b9 0x13b421e47eb8c7e 0x1fb6128854c89db 0x16ca3f7c52b02f5))) (q (q (w 0xf4c1ae45b38d06 0xefc1e882da8fe3 0x102c3e582788fe7 0x1fd60c6817a8f97) (w 0x5a3fbc69b0bd1 0x7da3a0c7030e82 0x9940bd47f984a2 0x1f5e3eb86a484cb)) (q (w 0xdba315c6470c55 0x12642a847fb89f6 0x1ffe34586888ffb 0x200e28188018bf2) (w 0x1a9c32d480584f2 0x2026290855c900f 0xb6a405c4fb040d 0x17840b4480d8782))))) (q (q (q (q (w 0x1f763ee86a48bc3 0x1f742ad480f89c2 0x204e1e687ec9023 0x20561c382ef05b5) (w 0x3261a780c9071d 0x81a1a7c7d70f4d 0x1fe240bc103020a 0x1fcc1ae47f983c2)) (q (w 0x2066345869c8fe7 0xd7240dc1d104f5 0x1a6240ac35f102a 0x207613a87b98f72) (w 0x54c2f4869b0b9d 0x17a608781d103e2 0x207e2e8868b0bf1 0x14c427e482184f6))) (q (q (w 0x9fc1a287f28a63 0x208e34586108fe7 0x102c15f88258c82 0x20a6293856e904f) (w 0x1774415c6830b1d 0x65c259482d8006 0x592417c44b089e 0x5962598191032e)) (q (w 0x1742418c24f02f5 0x20ce33985d18d16 0x20c241ac39106c1 0x20ac30e48318492) (w 0x102a415c2c70006 0x89429948378f92 0x20e60f484fd040a 0x14f23d0c7a1080d)))) (q (q (q (w 0x20f6206883b8f3e 0x10ea41fc29b105d 0x7840fc484189ca 0x3141e0838e9087) (w 0x92c129817a908b 0x20361ea880c8497 0x211e406824b01b9 0x165a424c10f0879)) (q (w 0x79405045978b32 0xd5427584388b33 0x212e2cd86270ca2 0x7dc131819302f5) (w 0x21360f0879103f2 0x101a427c1e709f9 0x54a203c6af0f92 0x79c0bd4851821e))) (q (q (w 0x215628d853890a7 0x5ea42bc52909f9 0x14a429582db095e 0x203412585510a9a) (w 0x1e7e3cf840c90b3 0x207429e485b8a72 0x2176195840c903b 0x217e34c859b0c7e)) (q (w 0x15c241dc83b0811 0xda4288486184da 0xddc28848638aea 0x144c100886290cb) (w 0x5ea431c46708d6 0x1ee429d48678a5e 0x21ae11e827b10d3 0x74411e882102ad)))))) (q (q (q (q (q (w 0x7440ab482180c6 0xafc30a859f0baa 0x21be031886d8656 0x8f4438c4a30a75) (w 0x21d6323861490e7 0x16842de48778baa 0x4cc150886c8b7b 0x21b60a1871100c6)) (q (w 0x21aa43cc3f706d9 0xafa43dc1d10936 0xa2c1aa487d80c6 0x220605686c890ff) (w 0xa314c6290d39 0x14e22c7c5910b1e 0x21bc38a45918936 0xcac24d885a9107))) (q (q (w 0x126c21c485b8a36 0x19441aa84eb110b 0x39a328c59b0c4e 0xd2c29848878186) (w 0x222603182bc8a63 0x812445c28b0e51 0x2236081814910a6 0xa7416682cf1071)) (q (w 0x112c2268031002e 0x167430882b89073 0x7d2447c40d0c82 0x89427e489183c2) (w 0x40c0bd888d03ce 0x16842eb48938292 0x103441282ba8baf 0x225609f817a8577)))) (q (q (q (w 0x20e244bc4030b05 0x20e613f851706ce 0x18c44cc32b057d 0x16862d085ec9137) (w 0x14e22f6c82d02d1 0x49c448482d8932 0x40c1078838913b 0x83c42148398096)) (q (w 0x2286412840c913f 0x1acc195805f0575 0x6e40d7809310de 0x13f441c852f02f6) (w 0x79416782eb05e6 0x5c14e8069069a 0xa140188121024e 0xa8413f844b089a))) (q (q (w 0x6be02581330206 0x13f428c885f0a71 0x4ac00b834d03ca 0x1264025810304fe) (w 0x6be29a81af113e 0x21bc15dc0b30e19 0xa840d781431073 0xd4423484670266)) (q (w 0xcac15c41af873e 0x17762ee81689147 0x10e2452c25b0aed 0x187416348a789ca) (w 0x934123817a8c3b 0x22ae3dc853e9153 0x1a641aa84e70a79 0x19d22cdc59b0c4e))))) (q (q (q (q (w 0x19d632186278cee 0x226234cc40d09c6 0x22b619588a19142 0xa2c44748af80c6) (w 0xe7c45787150656 0x223a458c2a10286 0x6bc458488f8656 0x22c614582b8835f)) (q (w 0xfe4459c0c5071d 0x1e5c30748b58a5a 0x22e60e88850916f 0x167430888b11105) (w 0x20e245dc40b0c82 0xa84099815b041e 0x22f601480689073 0x211c45fc0ad0d8d))) (q (q (w 0x211e0ca871b04fe 0x7a410280e10141 0xaea070c27f002e 0x2306099886f024a) (w 0x224c46080e1108d 0xa84437871b0292 0x145c1b381330206 0x119c23482a91072)) (q (w 0x64c0fb40e18096 0x3860a180e09073 0x2202309c6770c25 0x21bc45f48478166) (w 0x230610788909103 0x153c25788b305b5 0x230e13f871b101a 0x70c2ce85f904f1)))) (q (q (q (w 0x1e4458819f0c22 0x113416d825b1106 0x13d42a08529040a 0xda41b388931186) (w 0xaa442c832b0a2e 0x22040a4824b04fe 0x40c38d846708d2 0x1676150813310de)) (q (w 0x5ec115c0c30455 0xd2c2a782db095e 0x92c13f880d09e6 0x113445d480d8e36) (w 0xdb427e83db0a82 0x8040ff850f101a 0x9fc0a4859d10b2 0x220419582a90206))) (q (q (w 0x21bc38d846708d2 0x50c07082a10266 0x18c02f86b281c3 0x203610787908b3b) (w 0xa42cc4ab0899 0x1c7a2c4c58b0b12 0x6bc070814310de 0x9ea070c1330542)) (q (w 0x22a40fb41af8bee 0x21be0f0820f0b17 0x16e4440c6770ba5 0x220e13685768b73) (w 0x83c0fb489387b6 0x125c43348bb83c2 0x40c0a4886e90cf 0x230e06282da90df))))))) (q (q (q (q (q (q (w 0x17e42dbc68b0b6d 0x231e2938570918b 0x21b2464c19b04a9 0xd141b640e181c2) (w 0xf6c465c37710db 0x233e1bb8516919b 0x2f2468c29b089d 0x231405e48d380c6)) (q (w 0x167c322885c918b 0x14ea322c5fd0b3f 0x30406c48d5847a 0x2366039809491af) (w 0xd8a3f9c3770fe5 0x125c40a48db8536 0x145c0ff836d09fa 0x9fc1548377068a))) (q (q (w 0x386070846908ce 0x217240ac2851145 0x7a427e48dd8722 0x30405048df8692) (w 0x15da470c34903d2 0x1a9c2e648e384ce 0x8a411384fc91cb 0xb1c3dd8638844f)) (q (w 0x95a3ddc3e50453 0x14bc47142238446 0x21e0dc808684af 0x174c29d86770d3d) (w 0x8f42f488b909d2 0x64c12c45d38936 0x21bc44f88bb04ae 0x1f7426e45e988d6)))) (q (q (q (w 0xfcc2b747dd8ab2 0x22e6107851290df 0xdec471c0b30ea9 0x1d8c45c87350a22) (w 0x218e070846710c6 0x3a407383151185 0x1c823d4c27f0f52 0x15fc099878b1042)) (q (w 0x50c43180e10ec6 0x113c178844c9043 0x55c43b82bc9187 0x23a6184841e91cf) (w 0x1cd4475c20f0a2d 0x1d8c1bc84671042 0x20cc0ab482181c2 0x174c417875691db))) (q (q (w 0x11a423385e90e4e 0xb242bc87610eba 0x185415e82850622 0x18c0ab85d50c8e) (w 0x38409982a103a2 0x11a643188210afa 0x2cc36787f30e8d 0x9b441045d38156)) (q (w 0x3843ae85d28bd3 0x11a443188210afa 0x11a4406872688d3 0x218c410857d0bd2) (w 0x90c13d446981c2 0x11a40a187128ba7 0x38443188210afa 0x17a6353864e88d3))))) (q (q (q (q (w 0x137230ac06302ad 0xdec28a46a79022 0x20461bc85148fe7 0x25a410c32f057d) (w 0x12dc2ac48638106 0x17a62f486a491df 0x1aaa352c80f0ab1 0x10bc238480f8d16)) (q (w 0x206432948f188ee 0x23d6220853b11e7 0xdba47bc3eb06d5 0xfcc2b948f9869a) (w 0x11643ec865a91f7 0x23f602582068fb3 0x37247fc31309a1 0x130c3f14901832a))) (q (q (w 0xe4420e49038982 0x241e217846e920b 0x532484c68b0ce5 0x13ec4058205036e) (w 0x243627284589217 0x197a329c68b0ca5 0x146c352480f901e 0x198633b86608d4b)) (q (w 0x243e1f383bb0841 0x14ea32dc8e50cb5 0xa8423a48e58936 0xa2c24d88f49223) (w 0xdbc233820691eb 0x195633b86549227 0x184233bc4770a2d 0xb0427186119212)))) (q (q (q (w 0x245e030832f122b 0x1a2248cc1490405 0x140429e88199032 0x1e4a48ec51b1237) (w 0xdd443647938f6e 0x247e142843c90db 0x1fd2490c4b70e95 0x11423847f58362)) (q (w 0x249614282c09247 0xa493c32f0581 0xfb41b845978b2e 0x24ae0c884509253) (w 0x992496c08301d1 0xeac29e426584d6 0x9660b98258925f 0x7843c881b7040d))) (q (q (w 0x24ce3eb855e9263 0x7e249ac42b08b5 0x242434448399072 0x24261f6836c8d13) (w 0x4cc49bc25b0411 0x24ee25b84dc9273 0x21a249ec4b50aed 0x18042ff493f8936)) (q (w 0x1ac413bc2770bff 0x250e19784e29283 0x76a4a2c2650f21 0x24c44264947831a) (w 0x252628d853c909b 0x197a4a5c80f0abd 0xf141ae465f8d16 0x253e1428032929b)))))) (q (q (q (q (q (w 0x152247ac51b11e9 0x146c2ad4951888e 0x25563f7854c92a7 0x4ba4abc28b0ed9) (w 0x21a4acc02d032a 0x4044ac4087808e 0x14ce24b853292b3 0xac2267c493099d)) (q (w 0xa0c21842b184fe 0xa7613e829c8863 0x53214fc27d053d 0x124c268414d8206) (w 0x12c624884b089a3 0x4ba259c4910965 0x404096412f8202 0x4c60808130825b))) (q (q (w 0x23fa3fac1010fe9 0x122425348ff8926 0x4e607d8138894f 0x77a09dc0fb0275) (w 0x3e408941df81fa 0x131624584c48227 0x452216c48d0859 0x3e408b411581f2)) (q (w 0x5962488164822f 0x245a3d4c0ef0f51 0x122c481491783a6 0x1ee008807a9207) (w 0xa2cac5950005 0x164c001458d8b1a 0x164e2ec81688007 0x5a22ecc5db02d1)))) (q (q (q (w 0x17940ef41698bbe 0x77e2f381de8bb7 0xb1a2efc619058d 0x187c16345e58c36) (w 0x186631082c68bcf 0xd0a163c623058d 0x18b41c243438c4a 0x186e326842c870b)) (q (w 0x13ba216c64b0859 0x1a04277461f8cfe 0xe1634d838489df 0x13ba30fc69b0c3d) (w 0x191c2d444ef8d16 0x16ee32385ba8b53 0x19aa2d5c6010b55 0x1a4c2c946018d26))) (q (q (w 0x177e34985de8b27 0x1632216c6930859 0x1a542ec458d8d2a 0x179634a85e48bb3) (w 0x170a2d6c6830b59 0x1a0c2e445c38d06 0x181634186048b93 0xd0a2edc6830bb5)) (q (w 0x19b400143438d06 0x5a633681688007 0x169a2f3c66d0bcd 0x18ec2df45a78c76) (w 0x181e31d86068b7f 0x18d2305c63b0c15 0x18ec2ca46218c76 0x186631d86188b2b))))) (q (q (q (q (w 0x172a2e3c5f30b8d 0x17cc2f745cb8be6 0xb4616880168bdf 0x5a140c281002d) (w 0x1b9c00b427d84fa 0x188e39f80168be7 0x5a13fc27f002d 0xb2c00b42838506)) (q (w 0xb5e16b80168597 0x5a312c70f002d 0x1cdc00b462d8e76 0x18ee3a180168c6b) (w 0x5a323c745002d 0x1ce400b464b8e7a 0x19ae39180168c9b 0xb6a00bc6cb002d))) (q (q (w 0x1ba416d4015802a 0x2e00582da8cdb 0x19b2008c01105b5 0x41c21842db8dfe) (w 0x17ce07b85f28863 0xa0a311c6fd0c45 0x3fc30d4283820e 0x10b607f842c8c37)) (q (w 0x18b2312c6e10c49 0x1bb431a462d8dea 0x18ee383863a8c6b 0x192a323c70b0c8d) (w 0x1bc4326464b8df2 0x19ae372866a8c9b 0x82200bc6c5002d 0x1403d466d911a)))) (q (q (q (w 0x19fe24c845080f7 0x7c2340c80304f5 0x4ba276c10f09da 0x1a0e0fc88390052) (w 0x13b63fb879709d9 0x2c00880150e81 0x1e5c21d468b8efa 0x9ec27285f70d27)) (q (w 0x1a56087849b10f6 0x153234dc14308e1 0x13cc365c4b10336 0x1eac1ae836305e2) (w 0x99410246e7878a 0x141440082748dd3 0x75424d89428df3 0x1c3e25b872a8dff))) (q (q (w 0x7e2391c1d51009 0x1b2239bc1e1023e 0x152239cc23d0486 0x149c1ad82f10d96) (w 0x1cee1e286cb8f5a 0xcbc280868909c5 0x1cf641984e28d13 0x1a5239fc28506c1)) (q (w 0x14e234ac1d1047a 0x1e5c3ce843b09ca 0xcfc19e882a8e87 0x1d1619582c0867f) (w 0x1a623d6c85f0a7d 0x10f2400c49d0652 0xd5427581fd0212 0x1fba415c7c70f2e)))))))) (q (q (q (q (q (q (q (w 0x1fbe2a8854d0322 0x17b2419c3770a29 0x15ca2f6c135026e 0xf74404487b8a4e) (w 0xc8c19482c69013 0x250e24e84da911b 0x2e24adc4f306dd 0x138a2dac0030b6a)) (q (w 0xcac3edc40d0fb6 0x257e0f1822a92bb 0x258627085570815 0x54c4b1c10903f5) (w 0x175c105813312cb 0x74413c825b03c2 0x1d4428486910bfe 0x25a6116881a92cf))) (q (q (w 0x142434885ff12ce 0x122c26e49678ea2 0x3e40a9496b8912 0xd2c422496d81f6) (w 0x282422c52907ee 0x79606081e5069a 0x13724b7c06f0c5a 0x19ec4b049718cf6)) (q (w 0xec2da49618c92 0x55c05880a712e7 0x175c4b685bd017a 0x186433384a692eb) (w 0xe741ef82c68ccf 0x25de446840d0816 0xf7440487bf0811 0x10d430f49798726)))) (q (q (q (w 0x25ee440868c886b 0xe4c1aa497d8a12 0x26061ee840892ff 0xffc43d49838726) (w 0x138c1c887fc930b 0xfd434547fd881a 0x1f24293895c930f 0x142434686270d1e)) (q (w 0x262e19587fc9313 0x1a3c3e4868d0c4e 0x100c4c485850a12 0x5241c889549313) (w 0x12dc2ab87750812 0x127c4b8877d0e06 0x260c4bb85e302fa 0x25563bd87010c92))) (q (q (w 0x25544b2c5d712c9 0x97412f820b0266 0x262a4aac1e104b6 0x17ec2fe86270f92) (w 0x16143c4895504f2 0x1fc07449558806 0x13844b2867a92e3 0x15dc10584b50266)) (q (w 0x20024b2c1e107fe 0xcac4b24801873a 0x25964aa852704b6 0x258e2e8896302b1) (w 0x17f431387c912b9 0x149c4b282790bf6 0x259c4c4876b12aa 0xe00185ae92ab))))) (q (q (q (q (w 0x25ca2d7c3971301 0x2f40ab80a30152 0xa7a4aec5d70b7a 0xbc40fd89658062) (w 0x15342a8836109ea 0xdaa4b3c34507a6 0xbc44b2497387fe 0x259e2c2896692cb)) (q (w 0xb024bbc2f50a99 0xfdc34549818c22 0x19ec3fe498387fa 0x1614031895d0c92) (w 0x100c19589670db2 0x1ff64c489550e02 0x258c32086730fb5 0x1ff429380630656))) (q (q (w 0x12dc22c47fd83c2 0x10dc27149558856 0xcac160843782b2 0x17fc13d495d80c6) (w 0x1ff4116868092c7 0x189c4ae876a92cf 0x17e42fd85d11046 0x1ff4116896704f6)) (q (w 0x18c14582c08ffb 0x262624c84da92cf 0x1cc047498b8fa2 0xca4206498d80fe) (w 0x122424584da931f 0x3fc21d86f29323 0xc1c26d499381f2 0x10341428834932b)))) (q (q (q (w 0x20d6031832b0582 0x10323fec1d10ff9 0x14ec3bf4997873e 0x23924ccc489091e) (w 0x178c446499b8a36 0x14e4206851d043a 0xe7c3a1421d8a7e 0xbd40cf499d8936)) (q (w 0x5ec00580dd024a 0x314061862d12de 0x39c03f80850106 0x7943b486f501d2) (w 0x1384183840a8deb 0x22364b5888d058e 0xa1403781250065 0x30c1aa863b02f6))) (q (q (w 0x39c19f807f0106 0x13c02b805101d2 0x1b044ba81e501da 0x10341ed83310646) (w 0x1c1c2eb896d0812 0x10ac09d41258f02 0x127c08581530876 0x25d4122805102ce)) (q (w 0xe4c44685cb0bde 0x1b6c40081ed024a 0x8642eb896b015a 0x1db413d827904b6) (w 0x1a3c3e487c70bfe 0x189c34886870f2e 0x872092c5090d1a 0x42c26e8279035a)))))) (q (q (q (q (q (w 0x25ac3ce899d0936 0x253c316413b873e 0x6cc03f8355128e 0x1bd4074833f011a) (w 0x3b4027805700a2 0xf6c0a7897503ca 0x1b4419886bb0812 0x175c4b68323015a)) (q (w 0x9ec116840d0652 0x4ec2ff827904b6 0x1f1c2ff8125073e 0x25b4343868f0f92) (w 0x189c4b586910bae 0x2232046c5090d1a 0x6b42f1821d072a 0x137411982410652))) (q (q (w 0x126c13d827909c6 0x25ac04687530e92 0x175c2ff81d112da 0x1a3c3e4879d0d22) (w 0x1424343868d0c4e 0x123c29c408d8ffa 0x1a3c43a895c824b 0x1a3431386910bae)) (q (w 0x147c29e413b8a12 0x20d211bc237043b 0x1f2443a808d068a 0x4ea046c5090d1e) (w 0xcac34c413b83a2 0x1e1c3b5849b048b 0xc8e0e887fd011a 0xa14031832b1229)))) (q (q (q (w 0xe7c3a8834506c2 0x126c0e883230722 0x1ff4046876b0f0e 0x6940d3855a811b) (w 0x17be0f081fa8647 0x1102360c10902a9 0x9b443d46f58046 0x2006246843a8ffb)) (q (w 0x87e10f85db0bb9 0x552092c4890249 0x14fa2edc0fb01f2 0xa4442541818302) (w 0x8cc10e4291894a 0x176e03185da906b 0x129416f88a70a71 0xe00180b6911b))) (q (q (w 0x24d248ac03d08b9 0x1a320d3c1a70346 0x10ac283843b0caa 0xc0c1838458929f) (w 0x245601d891492bb 0x141c05e85bd0d21 0x25be215843892db 0x187237ac1110de9)) (q (w 0x28c1d94975863e 0x179c2c78633014e 0x13d42a6499d8c3a 0x122c2ac499f83f6) (w 0x148c2ae49a1891e 0xe043dd49a384ba 0x269e1738438934b 0xd8248ac42b1229))))) (q (q (q (q (w 0x8b413a49a9868a 0x102c18085589357 0x122440049ad87be 0x26be12e82749003) (w 0xa453c8a70a75 0xc413e49b1813a 0x26d619682c09367 0x2c00a80110c59)) (q (w 0x6060c18180936f 0x5624dcc2851351 0x1a3a02bc11100ae 0x13944d649bb90ea) (w 0x25f64be8158935b 0xdc24d9c1011365 0x123421c49bd87b6 0x148c2ad49bf8912))) (q (q (w 0x141c330868c9383 0xb7c17187949387 0x26be11989ae938b 0x271e0e281cb0bc1) (w 0x209620588250581 0x55a130c5f104c1 0x15da2f8c279103e 0xd141b9481f89e2)) (q (w 0x272e4dc88249393 0x9e24e6c33d06a9 0xf0434549339266 0xa3c15e49cf87aa) (w 0x20ae415863e93a3 0xa7a4e9c2a106e1 0x1c1ae835f05de 0x275e14282bc93ab)))) (q (q (q (w 0xbbc4ecc00b053d 0x20724edc35d06be 0x9d240ec3a70486 0xf7430c49dd90d2) (w 0xf7430e49df87be 0xe041f249e187be 0x25fe19e897e87cb 0xd144f1c37706bd)) (q (w 0x279e1ff875493cb 0x27a61a2837706b9 0x1f424f5c2a106dd 0x7843e249ed8af2) (w 0x2f24f8c20f13df 0x4cc10345b98b72 0x83c3c8825b0be2 0x27d60e889f383c2))) (q (q (w 0x27d24fbc20f0f89 0x23604689f580c6 0x212a4fcc57910f5 0x27b42a684990722) (w 0xe7c20449fb8a4e 0x27fe1d3840893fb 0x280624b856f0f09 0x280e082810103e9)) (q (w 0xdca500c4931401 0xe7c3284a058542 0x128c455827a8ca3 0x1ee413d48ab8482) (w 0x9fc1df82da940f 0x12542184a09802e 0x282e0de84ce8863 0x27b2506c87b1052))))))) (q (q (q (q (q (q (w 0xd3c13c497792ee 0x54426e434f8a36 0x283e313843b126a 0x1562508c34d0501) (w 0x15623dfc4090f7e 0x1d406e4a138a36 0x285e0418094942b 0x23a50cc2691231)) (q (w 0xc342684a1b80fe 0x183630682a6943b 0x102a4dac05f1369 0x287e18f82b90606) (w 0x1a02510c0530179 0x1f842064a238482 0x69e0d382788fc3 0x129614484a50871))) (q (q (w 0xa7a512c5c30225 0x14c153429f85e2 0x25742054a278572 0x289e51382c09453) (w 0x28a418082fd08b1 0x25c013809485fb 0x28a60c38112804f 0x11ba515c6870a09)) (q (w 0x28b62a9846d08d2 0x1ec2517c7c90d1d 0x1f723d8c4b70a36 0x14523eec4b70a36) (w 0x15f428a4a318afe 0x126c28d86a69467 0x28d61e283628d4f 0x1bfa51bc62709b5)))) (q (q (q (w 0x229a37fc32f1302 0xa2c15e49818936 0x248e02189229473 0x102a4c0c23d1301) (w 0x532517c501145e 0x28ee02581bb08d6 0xac2517c32b145d 0xdbc51ec36d0622)) (q (w 0x12e41518458947f 0x290625b855e8547 0x290e27086750819 0x4ba3cfc79f0a7d) (w 0x11ba097c1f91072 0x112a522c46d01c2 0xdba523c477085e 0x52c4784a49868a))) (q (q (w 0x11dc2178a449497 0x22162158884949b 0x249a3f4c3750fd1 0x93444e4a4f80be) (w 0x2946215843a913b 0x1eb61d184a10f59 0x606120818104f5 0x294e28d87b70ab5)) (q (w 0x254e25a825b12a5 0x107a52ac42f09f9 0xfac4744a5781e2 0x14144dd82bc91d3) (w 0xc3e18780e89377 0x153a224c44906c1 0x270c22c4a5987a6 0x2976199842494b7))))) (q (q (q (q (w 0xdba52fc5a10cb1 0xdb2530c36d0622 0x17a421c4a6386ee 0x29961bc87ce8bd3) (w 0x299e1ae82ef06bd 0x298a534c2a90f35 0x11dc2884a6387f6 0x29b62ff827894d7)) (q (w 0x9e42fc85d10c29 0x29c62be851094df 0xdc2539c0f10849 0xa742274a758556) (w 0x10e43cc84da94ef 0x29e607784208f33 0x1eac51a84470a21 0x1eae02f80bc888f))) (q (q (w 0x28d62b78a0b0ae5 0xdca03ec07d01d1 0x13cc1b64a7b8556 0x29fe1a4835c94fb) (w 0x113a540c19d0965 0x9044384a83885e 0xf2c077841e90e3 0x75419784e0950b)) (q (w 0x2a260cd84b2950f 0x145a545c34b06d9 0x208c2fc4a8d88f6 0x2a460e884e0951f) (w 0x7c2549c23d0a7d 0x1f042af4a95847a 0x2a661ed840a952f 0x58a43cc34b10f1)))) (q (q (q (w 0x9b410541638286 0x108a54ec4fb1537 0x15e428a4a9f863a 0x2a8e02582b09543) (w 0x8120e7c1cf02b1 0xf141ad4aa589f6 0x2aa60a18206954f 0x7da555c1950259)) (q (w 0x4844214aad841a 0x9440fd4aaf841a 0x2ace11e82749563 0x4400580150c69) (w 0x99c4af4ab58e9e 0xdb41578a1084cf 0x1fc3ea495f86e2 0x6d426847d5855e))) (q (q (w 0xb9c1c082c69423 0x2ae61bd8510956f 0x1e8e1cf851b0f45 0x1a6a55dc0310259) (w 0x146c3df4abd885e 0xe7c2cd47bf873e 0x2afe1a485988b37 0x15240cd822102f5)) (q (w 0x7640b04ac18a9a 0x1142561c0670236 0x11e455e4ac5895a 0x6fc18c84ce957b) (w 0x2b26145843c958f 0x2a5607c80fd1529 0x2b2e37d80f71099 0x1b243bc8770581)))))) (q (q (q (q (q (w 0x175c2ed406d85d2 0x2b2e1078aca85d3 0x2b361d382431075 0x264a567c4b708b5) (w 0x1a424c9c6f30936 0x1c04174c50305d2 0x14243804ad19596 0x4f4134820895a7)) (q (w 0x1bac48f836095ab 0x187c1c883ab0676 0x1c14361851b1292 0x3dc07e88311152) (w 0x1e5c07f80f90df6 0x7dc56a822d0f3a 0x8340f085050d0e 0x2b2c3808aaf0de6))) (q (q (w 0x247c3e28708923f 0x241a48fc20d03c2 0x2b4436f49078292 0x542f9491f923e) (w 0x153a2f9c00b0022 0xe4424c8acb845a 0xcc420684e30d02 0x1943ea4ad183aa)) (q (w 0x252e4a5845a8fab 0x1382416c82d0899 0x13cc1b94ad78656 0x28ca56dc57715b3) (w 0xf6c4774add86f2 0x2b862be851295bf 0x173a571c1d10c29 0x3ec56746938d26)))) (q (q (q (w 0x1fdc54a4acf81fe 0x264a572c91f0dc6 0x2a54371499388fa 0x2b945154a95923e) (w 0x84428b4a2b8e02 0x247c05986e295cb 0xbdc0ce84b095cf 0x263e1ce898e95d3)) (q (w 0x218a3f3c7e703e1 0xc2c213486383ae 0x8ae0f3822a8617 0x2bae11d87f10d85) (w 0xcac03188770bb5 0x1b0c14283c70dde 0x1b8c055835f06ba 0x176e1bb8345123e))) (q (q (w 0x2b9243bc96104f1 0x2bb62ed86df06ee 0x1c1454a8a5f1325 0x8444194a5f8af2) (w 0x176c36f8aed14be 0xe4442e86ee94bf 0x1c14142835b154e 0x1e5c3e48993087a)) (q (w 0x12dc22d865d0cc6 0x1bcc37b8a5f0e12 0x1b7c576847d08f6 0x3fc07c80fb0bb6) (w 0x7c22edc377068a 0x144a2f5c8810bd6 0x2b9c37549938422 0x1bec2f945db8bb6))))) (q (q (q (q (w 0x297e2ed8ad28be7 0x176c38089c3159d 0x2b3e018829c952b 0x1b8c1e980b30dd5) (w 0x8b43f34ad3923e 0x176c38080f901fa 0x11b23f3c91f0dc6 0x5ec2f982a90996)) (q (w 0x1f9c2a884ab0952 0x14a43848a950dee 0x3dc27885270a56 0x153207bcad30df6) (w 0x3de56980f70fce 0xd141b08285087d 0x2cc34386eb0f2e 0x1c0407f80f90a0a))) (q (q (w 0x126448f86e30bb6 0x3dc37987e70aa2 0x2ac36140f795a6 0x3de48f86e301ee) (w 0x10fe3fb868714bd 0x1b7c21e84790de5 0x297c34382e90f2e 0x1bac1e989a9050a)) (q (w 0x3e405580b30d86 0x1b8c2ed870101fe 0x17ca07bc0f7123e 0x15bc17a83f507f6) (w 0x8b425a854d0fa2 0x168440381f108b6 0x3f407d86910d0a 0x247c37180ff01f2)))) (q (q (q (w 0x176c38085030a4e 0x3dc37b8a950e12 0xd141ba894c81ef 0x3de07b870481f7) (w 0x3dc07fc5db1455 0x281207bc5db0b0e 0xa1420582b907b6 0x21d407b83d31352)) (q (w 0x1bac1a2868f0f92 0x297c05586c30166 0x1bbc195891f0dc6 0x1b8c05986eb06ea) (w 0x3fc38240f7923e 0x3f457581f081ff 0x247c37180f701f2 0x10fc57386eb068a))) (q (q (w 0xbdc54040f781fe 0x3f6106873681f3 0x2ada07fc34514c5 0x149c4bb42e98912) (w 0x176e2bd873a887f 0x22aa2f9c4890ccd 0x15e44fd4667839a 0x1b7e1a489d48d87)) (q (w 0x223221fc579087d 0xea44e246e385c2 0xe4c1ce82c68dd7 0x1bce21588488ddf) (w 0x15444cf84f30891 0x112612883d30a9a 0x1544279896506c1 0xf4c12887ed133e))))))))) (q (q (q (q (q (q (q (q (w 0x1bee57480dc8def 0x15ec41447018aa2 0x1c2617885508e0b 0x1e7a39bc20f0a29) (w 0x26da39dc32b0936 0x149c27e479f8ed2 0x1f9e01b81388fa3 0x126c42e87430c7d)) (q (w 0x1fb61a583728e87 0x45a424c93f04f5 0x2104472488d82fe 0x1082455c49b1083) (w 0x15e4414430b8616 0x24fe1e6854e923f 0x13824b2c3ed06e5 0x2a9a0d1c1a30356))) (q (q (w 0x60c2f9497786ea 0x23ba2f9c4db09c2 0x784556499f8f82 0x2716120853c936f) (w 0x3924eac04b06e1 0x9dc35140e581e2 0xcd4199800a84ef 0x1ff62bd87fc93f7)) (q (w 0x28ae20582e10811 0x297e282884b0d0d 0x17b2481c0f71205 0x3dc2c445ed81ee) (w 0x163607b858c8b13 0x165a19fc0f7067d 0x3dc2c7459781ee 0x165607b85948b1f)))) (q (q (q (w 0x178a2f0c0f70bc1 0x3dc2ee45e381ee 0x164e07b85928bbb 0x5a22ecc0f70bb1) (w 0x3dc2da416981ee 0x1f8e07b87e28b6b 0x271a10fc0f7043d 0x3dc4ce49c781ee)) (q (w 0xe07b8002933b 0x2b9207bc0f71361 0x179c31949b188fa 0x2a0623d8ae494c7) (w 0x11ba54ac7a5040d 0x2a9e217814308f2 0x45608a85950b89 0x4e62ee85c90271))) (q (q (w 0x19322e4c3791461 0x1d7400a800b0022 0x2ab61a6836c8c9b 0x1b32384c2ef0e11) (w 0x2b4e0598ab78156 0x6760ce819b01b9 0x45244ac1031129 0x136a08ac1f10042)) (q (w 0x1ebc25e855905fe 0x2b9634686270d0a 0x2b9e0b5817304a9 0x22420b4c16904c1) (w 0xabc2384261841a 0x4f44294ae9828a 0x844104820510a7 0x82442986e895d7))))) (q (q (q (q (w 0x2bb6132857690a7 0x11d2577c1331221 0x125c2a54af18286 0x2b3c2264af38922) (w 0x125424882cf0896 0x2bd60998474959f 0x124c43e8aef0c29 0x43c0ac4aef892a)) (q (w 0x2be6157837295ef 0x25ee283897b02ad 0x1e9a57dcaf30f01 0x12dc3534afd8a36) (w 0x2bfe4678ace8d4f 0x2b3a580c9d308bd 0x2b3e3b484550906 0x13f2581c4a30fc5))) (q (q (w 0x78424a8497068a 0x175c4118aee960b 0x2c1e271867b0ce6 0x1c6c4bdc06312f5) (w 0x124c23781330286 0x1740ab4b09892a 0x2c2e031892480bb 0x2c363c08a590dad)) (q (w 0x112a587c49b09b9 0x5bc55dc44d1576 0x13f2588c4950922 0x125c4494b138676) (w 0x2c443b448938926 0x25ee099897a962b 0x2bee116823d15f5 0x1df258bc3c70845)))) (q (q (q (w 0x1f4c2264b19900a 0x12440bc81750ed2 0xd144bb4179892a 0xae43a782850fa7) (w 0x202c1b649779162 0x12542498af09637 0x8ec11e8b0c95e3 0x2c362488497045a)) (q (w 0x125c58ec3ed0aed 0x1fc1584b1f8926 0x124c24b886e9643 0x125c2be886e9647) (w 0x12dc56b486f8926 0x8bc11c85e2964b 0x1da424d8780964f 0x1772594c47d0af2))) (q (q (w 0xe6429c4b2b8b86 0x8f43404b2d8a3a 0x23ee13688fa965f 0x29b656b8a6d0cf5) (w 0x562598c80b06e5 0x12c5244b3380c6 0x12c1b74b35829a 0x24164828354966f)) (q (w 0x9ea59cc4bb0fc5 0x2cc39741ef83de 0x2cd61bb8b349677 0x2cf624a84910899) (w 0x1da4428865b1269 0x12dc002812d167a 0x5d40b78773029a 0x5be099871b0e5e)))))) (q (q (q (q (q (w 0x29143ae83790a21 0x8042b8878502de 0x74445c8495092e 0x5be24982110e36) (w 0x1bcc4aa82b309c1 0x175c3cb88070cf6 0x12dc0e885cf0b9a 0x80608781d11666)) (q (w 0x125c10088610f09 0x84438d88b90e5e 0x12540b7846f0ee6 0x22e41088b150926) (w 0x80628d853a82df 0x21720b7c16f0a25 0x9442a783911056 0x2cec1458491092e))) (q (q (w 0x1da432dc0ad0dae 0x1d74467874f15fe 0x232379c16f0afe 0x84c0f9871b167a) (w 0xd1427e857f0eba 0x5bc3798495092e 0x8440e8871a83e7 0x102c32485ff04f6)) (q (w 0xcac0f9872f161a 0x1d7437988cb07b6 0x2cea0f9c16f0afe 0x1bcc0f9874f041e) (w 0x1f2444989fc83e7 0x1d3c1cf853f0d42 0x7cc3c0849b119e 0x1a860b7857d0eba)))) (q (q (q (w 0x1d3c13d859b0bed 0x1c6c142835703a2 0x1a843b481790896 0x124424b81e109fa) (w 0x145c0f98781092a 0x5e60b7857d0eba 0xa2c42e86510c7d 0x22ea2cdc39f06af)) (q (w 0x5e60bc86a1845a 0x1cbc05988cf0e9d 0x225c0b7417982f2 0x1d720b7c17903e6) (w 0x5be28b816f06f2 0x84438d4179841e 0x1e040bc872f0d2a 0x2c420f9c16f03e6))) (q (q (w 0x7cc3b481790422 0x2b43a7416f82de 0x23743ae837b02f3 0x283a0f9c6d70f92) (w 0x1a7434f88070ca6 0x2cea379c42b0d2e 0x20443a783d704a2 0x125c57985491066)) (q (w 0xb3e24882d9059e 0x10e414588330e9d 0xcac205863f0f2e 0x1e0424d87730856) (w 0xf6c23e8769059e 0x5bc23d8497146a 0x2c8c3ae42d985aa 0x1e9a16cc2d91023))))) (q (q (q (q (w 0x1ab447284dd04e2 0x201c330879d0cde 0x146c25b849b0cba 0x2bf414585e88cc3) (w 0x4cc41989370e9e 0x1e1425b8661126a 0xb3c3c0849b05b2 0x1dcc23e87690856)) (q (w 0xae2167c16f08f6 0x1f8a16cc439116e 0xe443d088350a3a 0x12e425d81cd06b6) (w 0x10e426d84e3050a 0x1e5c3ce8627094a 0xf6c205863f0c86 0x10ac24383451196))) (q (q (w 0x1d3a2f4c32b0ee6 0x1d743c085e90b36 0x11ec2be8aa11652 0xb3c285847d0ed2) (w 0x157a2f4c16f0e36 0x201c3d789351272 0x1d3a3d0c40b0c7a 0x1e841ed88cb0cb6)) (q (w 0xcac25b847d0ed2 0x17a43c2857f0eba 0x1c6c23d8773059e 0xacc26d42cf82de) (w 0x1ab43cb86270872 0x4cc49b8afd0d52 0x126c3308955126a 0x1e1425b82cf0f02)))) (q (q (q (w 0x1dcc3b4842b0bd2 0x5bc38d847b08fa 0x96c1ed87ca859f 0x17a62bc88c7123e) (w 0x10cc240849b160d 0x4240ac465b829e 0xa1432484510bae 0x125424888250816)) (q (w 0x21f422b8ad68f43 0x17e42fd88230c4e 0x15dc12d8a6f04f2 0x11dc3b987a107b6) (w 0x17a43c0865b0ed2 0x7440b78493092e 0x17a616780630656 0x175c32dc5fb10ed))) (q (q (w 0x23439747a19102 0x1e840ac8433021e 0x20960e880630656 0x12dc160861115ad) (w 0x11dc2288773050a 0x56408488250ed2 0x18c2f487850f42 0x7440b784950922)) (q (w 0x1f8a2f4c32b059e 0x1d723d0c49f093a 0x1cba412c5e91466 0x146c34a88490d42) (w 0x28c43c286a18f02 0x17a43ae81d1104a 0x2042412c2cf0ed2 0x7cc2fe48118bd2))))))) (q (q (q (q (q (q (w 0x152411683cd04f6 0x744248849715e6 0x142c16785e90eba 0x20443c286a102de) (w 0x1da40e888250a16 0x23ba0f9c2cf02de 0x8f428d827b0fae 0x2034518872f0f02)) (q (w 0x1e1425b893304b6 0x17a43ae81d11466 0x1d741bc8773059e 0x5bc0f984770bd2) (w 0x125c2be8a348a17 0xb562f4875d05aa 0xd3c49b89d50299 0x7440ba85c90f02))) (q (q (w 0xb3c0a785e90eba 0x11dc16a87850ee6 0x142c1ed816f03e6 0x5d62f4875d06f2) (w 0x124424b83cd0a91 0x14e4314887e83e7 0xb56437875c859f 0x1f2a285c21102e9)) (q (w 0x142c38d81d10656 0x15c412d8a0107b6 0x5bc0ba850d0f0a 0x1e1416a8493092e) (w 0xf140bc86d685ab 0x125c2a481f302f3 0x5bc0ba850d0922 0x8b4322827a83e7)))) (q (q (q (w 0x12442a4839115e6 0x5bc0ba850d092e 0x17a6285871b03a2 0x7ce2f481f30eb9) (w 0x1da434a820f0e5d 0x1e040b7817508ee 0x17a6285871b03e6 0x9ec1a785ff12c1)) (q (w 0x250457e46298656 0x138419082e88c8b 0x1e7431388ef1292 0x17dc2fd85e30f5e) (w 0x21ac13d84a30bea 0x97425b851b090e 0x1cbc57d864504be 0x1dcc0b7850d041e))) (q (q (w 0x142c38d81d10bd2 0xb540ba81f30f02 0x12602482b082df 0x7ce1b8817581d2) (w 0x10e216ac10908a1 0x7c2285c43d1452 0x13042ac45e983ba 0x8c07b44c187be)) (q (w 0xa2c1cc89cc8047 0x42c0e581588d43 0xb04172840c8f97 0x269c20647d7864a) (w 0x2702408c3250512 0x94449f482584ba 0x153a415c491092e 0x124424b893f02f2))))) (q (q (q (q (w 0x212611d86d682f3 0x1d7413d822d02f1 0x1df428486910bfe 0x5e638d81d102de) (w 0xf6c18e8b17159d 0x214625b88ef09c2 0x24ec3b984851611 0x1a3431384330936)) (q (w 0x21860b7877d0a12 0x87e243809f043d 0x125c30d8b130c3d 0x218410f8851092a) (w 0x1b5c2f180ef03c2 0x8f4121825f0e5e 0x21c413d8279135e 0x5e43c085810a36))) (q (q (w 0x1d742a9848703a2 0x1a1c3ce86910bfe 0x1a3431386850f5e 0x5bc3be871b0a12) (w 0x87e25e84e082f3 0x1cba24ac0630581 0x1dca30dc6d71056 0x175c27084b715de)) (q (w 0x189c34788750d22 0x5bc3be85090d1a 0x1c6c0bc81d10656 0x187e0e884e282f3) (w 0x2c72415c1d104e5 0x2146249849704da 0x5e43c2825b163d 0x1a442ff82790eba)))) (q (q (q (w 0x7440b7877d0a12 0x125c45248618e36 0xf6c0bc87850926 0x14741c0853890df) (w 0x224e0b78b1890ef 0x102413d83911595 0x1a442ff8491092e 0x2184284868f0f92)) (q (w 0x15c244bc16f0efa 0x1e1424984970b0e 0x5bc430840302f2 0x17fc13c889704b6) (w 0x5bc3be85090d22 0x1a442ff827910de 0x5e60b7877d0a12 0x218628f82350a75))) (q (q (w 0x5e638d81d102f1 0x1dcc24e8aa70ed1 0x62c25b84bd0fc6 0x121c24984e309c2) (w 0x8fc30d471b82f2 0x21443c2486f8472 0x2bc41508976912f 0x12dc1618773094e)) (q (w 0x5e427184e10e36 0x121c2f186690f02 0x1cbc49f88488e37 0x124424b8937041a) (w 0xb8c2534849845a 0x1dcc25b893b126a 0x1c6c42481330286 0x9ec43785e30cd2)))))) (q (q (q (q (q (w 0x97c3c08179090e 0x201c34885ff04ba 0x189c34788750d0a 0x2c7c3c285050d1a) (w 0x224c0b7877d04b6 0x8343c8471b8eba 0x21be059874e9093 0xfbc424872f10da)) (q (w 0xb62449c17904b6 0x2a9c15087690512 0x135c3b987e315e2 0x148425b84bd09aa) (w 0x15742af89a309ca 0x7340bc84870926 0x142434287af0392 0x2c8a144c16f0efa))) (q (q (w 0x224c14442d98af6 0x1d7438d82d90f0a 0x146c47742898f02 0x8f4106872e85b3) (w 0x2a9c3b488e5126e 0x1ebc47787730286 0x140434386850f3a 0x5bc3be81790926)) (q (w 0x96c58f87850a36 0xac238dc2890eba 0x1e4c44b48939552 0x5bc3be82890eba) (w 0x73413942898e36 0xa223c9c2410e37 0xa260b7877d145e 0x1d7405980ad0c35)))) (q (q (q (w 0x3ec3a7461b8f02 0x186e3ae87810c36 0x26dc12880ad0dad 0x1f8a44bcb3b02f2) (w 0x225c3c048a58392 0x225c582874e912f 0x16141e98548916f 0x96c05585770dae)) (q (w 0x124c24b8b0d04ea 0x5bc14483db0922 0x142434885ff0806 0x22dc397816f0efa) (w 0x1e0430d88970e9e 0x1da408488aa8923 0x26dc55781f9045a 0x12440bc820d03c2))) (q (q (w 0x1424343879d0f2e 0x136a24bc16f0efa 0x1e74250853905c2 0x186e34686270d0e) (w 0x1dcc12d84b714a5 0x214455488490f0a 0x5bc3be820d03c2 0x5e63ae849102f2)) (q (w 0xe44210837510dd 0xf6c11e85811292 0x1cbc3ae85350512 0x1a1c3ce855302f2) (w 0x5bc3be84910a06 0x2d436b875d01de 0x21b236bc1790e5e 0x1d3c3ae828907b6))))) (q (q (q (q (w 0x200c3be46d78dae 0x96c11e827502de 0x1cbc36b8785163e 0x5e6248875d02f2) (w 0x1b5e3c285870ae9 0x1d3e12f825d0bc1 0x21cc30d875d93be 0xa24243851b0aae)) (q (w 0x1b5c343879d0922 0xa241ed849304b6 0x5e428484030a6a 0x1cbc0b7877d0922) (w 0x125c3978ab3092e 0x124428486910bfe 0x1e9a0b7c16f0efa 0x4cc22f4179921a))) (q (q (w 0x116a243c2090513 0x12dc477849189ca 0x6a40d6845a8927 0x1b5e1c8840c892f) (w 0x1cbe30c810b0bc1 0x1da618382ff09c1 0x24ba3b9c3f30ff9 0x15ec43d477d8486)) (q (w 0x1e161c089cc8f03 0xec2182c3051425 0x246a1d8c5e70c66 0x78454d45e78a3a) (w 0x147e28f853a8c67 0x55a10dc21b0b45 0x138a0aac155111a 0x123c46a45a383aa)))) (q (q (q (w 0x1dcc39a47fd8912 0x231a428c7330e4e 0x24d2437c4c904de 0x8cc28f415182a2) (w 0x225e0e8896a911b 0x22ae24989391481 0x56245bc14b08e1 0x13245cc01b0042)) (q (w 0x8f43bf491b80fe 0xe6430e492f9332 0x8d42f449338752 0x1d6c1e686d48bd3) (w 0xb60168aaa926f 0x17124a0c28706a9 0x12ac09649618c0e 0xb5624c82d492ef))) (q (q (w 0x5ea4d3c2ff0571 0x5bc03d417b82de 0x20fe0b7883e80f7 0x2132336c16f0cd9) (w 0x5bc125484d82de 0x22a60b788a88497 0x1ea2417c16f105d 0x5bc3fa47a982de)) (q (w 0x9960b782648feb 0x2512418c16f1061 0x5bc374494582de 0x2e0b7800a8dd3) (w 0x423f7c16f0fdd 0x5bc00a401182de 0x26de0b789da802b 0x162a4eac16f13b1)))))))) (q (q (q (q (q (q (q (w 0x5bc560458b82de 0x276e0b789fa93b3 0x2bb24fdc16f15d5 0x5bc44a4a0182de) (w 0x5be0b78852912b 0x19aa429c187022d 0xa2c4df4a0f8016 0xbdc0ce84b09453)) (q (w 0x149c12880dd0a9e 0x18ee00a863a8963 0x1f824d3c303134d 0x445074a338656) (w 0x4040fc4a0f802a 0x9b40b741f9820a 0x2c00a862482df 0x2aae176854894df))) (q (q (w 0x18ea541c4791505 0x178231dc00b0022 0x1cca117c22f0472 0x90c3634aaf8166) (w 0x2b2e05987269583 0x152a21ec42b0879 0x3bc2114acf8956 0x140451b868c95d7)) (q (w 0x2bb611986f8946f 0x24d2577c49b0881 0x7b456549c39386 0x1cc061817a95e3) (w 0x2bce12580dd01b2 0x5ea57dc12104c1 0x5a57fc26904c6 0x2c1600580150022)))) (q (q (q (w 0x19aa1c2c51d0709 0x445374b0783d2 0x2c2625d84e094df 0x2012586c1e11551) (w 0x5041044b118392 0x29c05885969627 0x2c5e17082b8962b 0x2c6655e88ff154d)) (q (w 0x9ca0c3c18703e1 0x21cc3a7855b09aa 0x7c628d823d0a76 0x221e57f888702f5) (w 0x9ca243c25b090d 0x12fc26e4b1d8646 0x50c22d8770963f 0x2c8e246848b0266))) (q (q (w 0x42409088010ecd 0x2ca605686d89003 0x145a59dc0ad0d9d 0x19d42704b3d88fa) (w 0xa2c02f86fe967f 0x2d062c189928dff 0x144a3dec5790f79 0x47442c4b4388f6)) (q (w 0x2d1e02f86be968b 0x99e0bd886704cd 0x2632063c0c702f5 0x12dc486498d80ca) (w 0x99e4548266921b 0x2d2634b87af15f9 0x13725a5c5ff0cf5 0x4640bd4b4d82fe))))) (q (q (q (q (w 0x22a40fb81fd03c6 0x26360ec898c83c7 0x249a581c4a11605 0x249e339805f1046) (w 0x2d3e1dd83cb0029 0x2d46271830109b9 0x15da5a9c1c904f1 0x3bc2124b55899a)) (q (w 0x2d6614e882e96af 0x2d6e1dc83c9141d 0x2c7a58ec25f1639 0x2b1c2bb4b5d8392) (w 0x2bfc4fd4b5f81d2 0x8242b287a493f7 0x9fa2b2c1431552 0x11ec2b247a591fa))) (q (q (w 0xea41cc87e28acb 0x2d86134820a91fb 0x264a5b1c1431632 0xfcc53c4b6588fa) (w 0x29e606280d687e7 0x29025a1c2111685 0x75c0bd4b67901e 0x8b406e4b6983b2)) (q (w 0x258e4b1867a96d7 0xec25b6c32d057d 0x84428a43b1864e 0x2dbe076808e8a2b) (w 0x2dc626d86750815 0x149c2b8831710f5 0x2dd60dd820896e7 0x25de2258977089d)))) (q (q (q (w 0x124a5bbc4c908dd 0x242249c8070f5e 0x22545bb4b79810a 0x1e43454b7782f6) (w 0x1e606c80dd018a 0x1132115c22b02f5 0x240a5bdcabb031a 0x15662ae855904ba)) (q (w 0x231a437c86f0495 0x6cc0ed48c7899e 0x2de2481c0990122 0x28740bd84d100e6) (w 0x2bfc3364b7981da 0x12ac57f822a96fb 0x2dcc463422b8a9e 0x2dfe1108254918f))) (q (q (w 0x25da5c0c14916c1 0x4cc30a4977853a 0x2e162ab84e09707 0x241a5c3c1c9045d) (w 0x12e459c4b898992 0x1f363e6827a8973 0x2c323f6c3f50fd9 0x8442b24b0d841a)) (q (w 0x78e0fc81e28acb 0x2c0a59cc1f91099 0x12243d04b038912 0x12e624584b88f43) (w 0x2632224c4490ded 0x92c11546f781da 0x26360a582068457 0x2bfa5c5ca191061)))))) (q (q (q (q (q (w 0x5ac1154b8d824e 0x14ac5a2817a971f 0x82a5c8c22b09e2 0x62c26e4b9389ea) (w 0x2bfc4968886972b 0x2e5e06280e6925b 0x2d52362c0ad0d89 0x1e9a5aac40104de)) (q (w 0x7242f14b998922 0x79c5bb4b9b839a 0xa844eb4b7789f2 0x2e7e199841e973b) (w 0x2e861de83cf14dd 0x5ea59fcb3f0815 0x2e1c13c4ba38292 0x2df25c3c74f04ea))) (q (q (w 0x1bc06e4b7d902e 0xfc404280e8974b 0x2ea60d8817a974f 0xf4c1de83cf1609) (w 0x2eae0e6874e960b 0x2eb6217812311a1 0x2ebe1e283cd0d99 0xa0e141827f0d35)) (q (w 0x2eae13a8bab04f5 0x2e1c5d58167045d 0x2e1e1998ab482cf 0x18c0f7c1ef02b1) (w 0x74434885ff0bae 0x5413e4bab8a0a 0xa6c14a82db0022 0x5414083609763)))) (q (q (q (w 0xb6c008800b13aa 0x16e62dc815893ab 0x9ec13a825d138d 0x3260648014938f) (w 0x7be2ff85d703dd 0x2bca5d9c3911465 0x16bc4ba4af381da 0x1f324baca2b0816)) (q (w 0x1aca515c32b03a2 0x23225dac1d103aa 0x82c2a6854903ce 0xc6402648c99726) (w 0xd6a156c2ad08ea 0x111a5dbc3bd068e 0x2eda223c37b078a 0x10324a8c52912a2))) (q (q (w 0x9e25dbc325074a 0x1840e741c5838a 0x71612f81c480c3 0x1b920e7c18f03b5) (w 0x298c1d94a039406 0x16c147874494c7 0xa3e4d0878280b7 0x9ea49ec93d09b9)) (q (w 0xa4a11fc23f0396 0x7615f82b9003a 0x298a035c06b01b9 0x26424d0c4db05ce) (w 0x26842064bb98656 0x1a34313868f0f92 0x2eee4c4844a9343 0xbb617682eb0895))))) (q (q (q (q (w 0xd1c45a4bbd866e 0x274602c89d0916b 0x73411c81871275 0x25402088bc830f) (w 0x52c10540418132 0x4ac14d8450977f 0x2f0e12e87e29783 0xcac0e884370e89)) (q (w 0x10de31386131102 0x133a0d7c4ed035d 0x6ec23584ed8626 0x15d42798b9306e6) (w 0xa2c3284bc58ae6 0x2004106815e8ca3 0x2d14132887a82bf 0x1cb446a877f0af6))) (q (q (w 0x1224217847902be 0x50c1f6848f0dfa 0x1a34313889682bf 0x225e38c88018a12) (w 0x144a5a2c771161a 0x159623d82110aca 0x78437e88391289 0x545044839841e)) (q (w 0xfd41b7800b0022 0xd141bb835d14ce 0x2ac3a688cb01fe 0x1e0c41c872d0166) (w 0x20e61bc8a7081ff 0xcac0e1815f0eb5 0x1e74313899112d6 0x1c64343868d0f2e)))) (q (q (q (w 0x1dec3b388010a0e 0x57e3c1877101fe 0x1dfc3e9828b0e99 0xa14247848911aa) (w 0x2ee43ad4801937e 0x1e5c3ce86271002 0x57c28386870d1a 0x1cb20afc0ff0ef6)) (q (w 0x3fc3bd815f168a 0x57e551820881ff 0x2cc2400c8190a05 0x116422d82a10266) (w 0x122c2838685100e 0x1dfa40cc3ed091a 0x1b54448881d049e 0x1e4444e812704b6))) (q (q (w 0x1e4624786fd128a 0x1414343879d11a9 0x207624784890efe 0x159c255824b0a95) (w 0xdcc132826b0daa 0x4cc40582090156 0x201c22c845b0542 0x207429385050d0a)) (q (w 0x122c37e87910e5a 0x1f0a3c8c783091a 0x43c40387191646 0x1224283894f0d0a) (w 0x81c09989c2903b 0x1d9c40e872d03c2 0x20643ad848b0f22 0x2ee23c8c78301fe))))))) (q (q (q (q (q (q (w 0x235434f88198c4e 0x12241bb8aa10efe 0x2cc3a6481d891e 0x20763c1881d1123) (w 0x1d6c40e89ef0e59 0x1e0c3c8877b15ba 0x2c00a86228f23 0x7bc33d481d8022)) (q (w 0x18c19581d11322 0x84410787190e5a 0x141440c868c928b 0x25144a7c77b1033) (w 0x2c31149458f22 0x2a2c4ec83c90022 0x21ec29386fd155a 0x2a744b2496b87da))) (q (q (w 0x116422d82a10266 0x1dec2838685100e 0x1d6c246848b06f2 0xc4c135896a9323) (w 0xfb4382857b10f6 0x296c3bd487b9252 0x25ae246848b041e 0x25ac39687d911a9)) (q (w 0x24a4150887b0efe 0x122c24784891322 0xdaa3ecc75b091a 0x1f6243dc34506ea) (w 0x3fc3c18791128a 0x1e0e11e872c81ff 0x2c6c12d83db0abd 0xdd43f847918412)))) (q (q (q (w 0x2ac3a686d5068a 0x2b43a646d58166 0xf162018937078a 0xde418e8a370ef5) (w 0x12241e284210846 0x2e9c35e47d98916 0x189c2ad8a8704b6 0x1404342868d0f5e)) (q (w 0x123c3ec857f0ef6 0xc241b847d98916 0xde42bf83c5083a 0x2a1c07886bc878b) (w 0x122c280868d0c4e 0x3fc3ec83c50ef6 0x1af65c1820a878b 0x1cb457d81e10e32))) (q (q (w 0x28a43b388d504e2 0x1224247853b045a 0x11643b847d984b6 0x1d3443d82a10552) (w 0x201c3d7855b0fb2 0x1a142eb87970f3a 0x123c28086910d0e 0x1f663bf848d0916)) (q (w 0x42411688c10e59 0x1e740ac853b11aa 0x137433d86710bae 0x122438c806303a2) (w 0x266249bc48b091e 0x188a479ca2911e6 0x7843f280fd81fa 0xa8459846238422))))) (q (q (q (q (w 0x1a5c40384591646 0x844311872d11aa 0x122c2478489126e 0xde4556877f091a) (w 0x24de15483708c47 0x1dec1bc86230ee2 0xf1607f83c50fb2 0x23cc11688bb0f05)) (q (w 0x2cc39646238efe 0x19dc5514783841e 0x1e0c1bc83711636 0x232c3a686230ece) (w 0x113c03186c08c47 0x1dc40a184670e32 0x13ec105813308c2 0x122c1b8836d0542))) (q (q (w 0x9c40ab4461891a 0x82c38c813300c6 0x123612d81e11092 0x1e7429d87fd0e5a) (w 0x294c34886870bae 0x122c24784890a0a 0x188c3bd877f01fe 0xac41b94623878a)) (q (w 0x7843f2834d161a 0x8343f280fd041a 0xf2440e40fd83c2 0x3f444b43c98772) (w 0x3f436a872c81fb 0x207207ec3c50c46 0xdb454584f31556 0x1dec1bc857f083a)))) (q (q (q (w 0xf1431183c901fa 0x96c10240fd87de 0x122c247855b078b 0x19dc23e8b348793) (w 0xddc4678931040e 0x188e4a781e1041e 0xa8403189d708c1 0xdb41b8871909ee)) (q (w 0xf241ed825b041a 0x1ebc43a828f0ab6 0x1a1434785d7100e 0x1dec1be85050d22) (w 0x7842a9848b091e 0x2302147c75b0c46 0x20344988831171a 0xa3e37e828f041e))) (q (q (w 0x4cc49a880f0791 0x83455482070ee2 0xa3c3b3808d0e32 0xa3e3ad81e10916) (w 0xf2637e820f1099 0x175c3ce848d1331 0x141452986910d0e 0xa3c3bf83c90ef6)) (q (w 0x20643ad428f8916 0xcac4cf43c981fa 0x2b5423e8b9088c3 0x232c448448b8422) (w 0x2ee2246c72d07b6 0x1234195840b0cea 0x1d6c14783c90ef6 0x2e7a07ec0ff01fa)))))) (q (q (q (q (q (w 0xc3c20f40ff87e2 0xe9c39d428f87e2 0xf262bd8a0c861f 0x107416682d30671) (w 0xee61dc842101e2 0xafa246cb4b09bd 0x123e3478875140a 0x852311c1d504f5)) (q (w 0x9a41058205027a 0x41408384fc84d3 0x12e025820a8ceb 0x25ba360c79712dd) (w 0x65455d46d58516 0x40c5d14195889a 0xac23b3c42f08ea 0x1f4a3b8c3090022))) (q (q (w 0x4400a82db04fa 0x1dfe19a89db156a 0xee23c1c3eb14b9 0xefc45a43b987ce) (w 0x1f6600d80bc8fa7 0x17723fec1e10415 0x1e02407c181106a 0x149c2c2478187da)) (q (w 0x58240cc5510a9e 0x2076091844f0056 0x2126217847708d9 0x1e5c32f81510875) (w 0x12dc3ee86a90d56 0x54624d842b05b2 0x21365d883c306b5 0xb1a448c4fb14cd)))) (q (q (q (w 0xe422e4897872a 0xde48a80bd006e 0xe61a681e90141 0xdaa45ac4fb06d5) (w 0x129a479c27f0502 0x250a253c5e30cd2 0x11dc22746698652 0x250e34a8752922b)) (q (w 0x52433681bd1529 0x8f4139466d82d6 0x253e0e88644928b 0x58e108847b02c5) (w 0x1c9444584950e19 0x40c083847092d7 0x2cc0f186e49323 0x192a0f1c1710d8a))) (q (q (w 0x40c23a4999896e 0x15e446349bf820e 0x28260e886249387 0x2a12514c3450ce9) (w 0xb9458b4a37866a 0x126c26c801c94b7 0x28a62938a2894bb 0xcfa114c22907c5)) (q (w 0xfb43824a9d80aa 0x2aae19a841e8e0b 0xb6a57dc4a908a1 0x1bea16dc3f507f6) (w 0x1bee1ea854f0952 0x3a418a831915b5 0x2c3618482b095b7 0x280e116823d1405))))) (q (q (q (q (w 0x230e08381011185 0xbec2f2863907c9 0x1b841738479099e 0x1a343138a9109b6) (w 0x28cc51785010702 0xcac25a86fd02e2 0x2c5e01f85b487cb 0x185445c889b013a)) (q (w 0x16f42eb8823017a 0x744548867b0ce6 0x1c0c23e862500c6 0x3c004801307ca) (w 0x9e21f2c32b096a 0x74444d8a8f951e 0x41c080867e9647 0x26564ca87e28cff))) (q (q (w 0x1bf457683a30a6e 0x1a3431383810df2 0x17fc13c81c9039a 0x1b9259ac5090d22) (w 0x40430c822f04c2 0x1bb2130c22d0dfa 0x19fc514862d1162 0x269c26d870b050a)) (q (w 0x4c183830307be 0x19fe195800f0012 0x12d44df89990e15 0x18d44d082a11452) (w 0x9841d2839d14b6 0x1b8459a87070cfe 0x189c13c81d10392 0x1a341c085ff10ea)))) (q (q (q (w 0x28bc51986910d1e 0x2400986f90a12 0x98619586fd001e 0x84433fca0914d9) (w 0x3c0048013102e 0x4c4c9867e8dfb 0x205e2bc800f0012 0xf94240821103c5)) (q (w 0x28a425a86ed102e 0x1c0c1ed870b123e 0x12dc37e41e384c2 0x984381864b03c6) (w 0x78e00780130012 0x11ec1508b230c49 0x24009846f08ea 0xf960838103001e))) (q (q (w 0x24009847b0cfd 0xd9c33a467f801e 0x23fc1b3c5270cfa 0xf9425a867f1322) (w 0x984381817103c6 0x26441b3870a83c7 0xf9425a867f0abe 0x18b41c8887e86cf)) (q (w 0x126414e84510a92 0x12d426784db0592 0x4c0b881070202 0x41e376800f0012) (w 0x247c16d89ab087d 0x19d419d8a29020e 0x290438585270af2 0x1ebc31383670c96)))))))))) (q (q (q (q (q (w 0x18f432185ff0f8e 0x78c20586490c7e 0xcac00780090026 0x9e2083c2610e06) (w 0x2400982131412 0x280c13a4171801e 0x17fc55986e502e2 0x1c1c13087030c92)) (q (w 0x27a43814171820e 0xe7c31a839104c2 0x41c383817110ba 0x41e00780130012) (w 0x96c08181050415 0x26a2083c1070207 0x12843ca4171924a 0x2ac437241e3850e))) (q (q (w 0x40408280b30d8a 0x232c1f385328427 0x5de1a2867502ee 0x15f41f6808106d9) (w 0x2a3c444426186f2 0x84e10986ec85b7 0x7b410781f90dc9 0x1bb4059866a83f3)) (q (w 0x7e4009800f0012 0xdec1e383f283f3 0x41c378857d03f2 0xd9c055801686cf) (w 0x24009820f0cd6 0x15f40fc87f3001e 0x7e40bb81070de2 0x1b9a00bc1070de2)))) (q (q (q (w 0x5de1bd857f088e 0x1bc400b857f088d 0x5c2bf86e7020e 0x84c08386f106f6) (w 0x4140fd4017802e 0x40c37c41058202 0x3c00980090e82 0x5e00b8105045a)) (q (w 0x1bb2081c3c70fd1 0x5c335886d0166 0x2408386f107de 0xdaa007c00f0026) (w 0x9fc4b2401786f2 0x26a2082c00f0502 0x1f2446e800f04fa 0x2192083c5090d1e))) (q (q (w 0xf6c51741f98af2 0xa0413f821386e6 0x4141b3c64d001e 0x3c16b82cb05a2) (w 0xddc059863487cb 0x15260e68b94888f 0x14e2083c1070c69 0xf943a045398942)) (q (w 0x25ca1f2c1e113ee 0x19d6007828104fe 0x111c3a080b3020d 0xb44082864d0cea) (w 0x19ac00782d70596 0x15e44c2410587ca 0xa0e23d8282820f 0x124a1f2c2b30871))))) (q (q (q (w 0xa0c3258a411272 0xa0e3d7800f0422 0x185405e80a7162d 0x74405880631136) (w 0x175c41182830c4a 0x192431e86410b7a 0x193431a832b0816 0xdbc53283db06ee)) (q (w 0xb4413f82d706e6 0x191c00782810596 0xea40f14105820a 0xdcc1f7836683c7) (w 0xb2c168827f05ae 0x4143a0800f0502 0xa0615187e2820b 0xa0e05380b10b29))) (q (q (w 0x11c423681bb09a1 0xb462be83f28597 0x67422881931201 0xd9e5c9888285af) (w 0x521d4c18d1255 0x10bc15484fd071a 0x8e01180bc87e7 0xd2655f8349044d)) (w 0x52c3818aff0ff9 0x4478e82 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3099287206958198734852),(5,119860593524869),(7,163),(8,119860593524871),(10,119860593524883),(11,1121520017173266630),(14,99143871148965503710101574),(17,84627906736805388904103942),(19,7674638256168252850309),(22,98967322140813),(27,13209129821303330324487),(28,1261715),(32,62870636630570120693031052),(36,126457663250575),(37,109414159106183),(43,1333121018260430853),(45,1477236209624621061),(46,1333091880732508177),(48,162730472669201),(53,990895282853224461),(54,9887945740058838016004),(60,614084758006532751171349880952),(61,4422080338314117699579800034803847),(62,122058542678031),(64,1153061708313116883),(67,113260906021007),(70,125356473065513),(99,6420241645857810899091),(100,75566055071188231870718099),(112,1121523314164293729),(114,1013431972284997774),(123,3099287206958534279172),(124,16913375373),(125,16980386005),(126,107),(127,8302025743848468381841),(129,15101239453),(130,9798992004),(131,140204713124030),(137,10773132750418941878276),(138,6247229764068414440926157362839558),(139,10773348927599370608644),(146,208915598762076),(150,810742502202318980),(151,8412544059460740776068),(152,1026919682631049348),(156,32038674249289998237229062),(157,66527232270377),(166,1035923583082487942),(168,4686036001307275018281),(170,732948758531360015135107252228),(175,1035941177349095608),(177,1121523312151003272),(178,76171071437359852419358856),(179,1819630179841818677),(180,4649056922773817245740),(183,1148519071593341090),(184,1477301638351421448),(186,8486502186286723874976),(187,139104932864213),(188,115465624213971494951764030),(189,102266259734690),(192,1711543788650594349),(195,111232539170909070238826541),(202,71335183677961894102368397),(206,1067474069577007261),(209,202315508604967),(211,13209309965288424849455),(215,3726548580652896616489),(226,175930383654953),(231,103915728519336),(239,1819486138784964626),(241,1711554783766814797),(242,12147990675),(247,1950087778931122184),(248,1000371018179327176932072439861),(249,8486502191784751775904),(252,1148557009912398037),(256,1711437685778645052),(265,115462009462881),(269,15237560097920202022971),(270,1711436584052031547),(271,1657394487230062640),(273,1135011022027194523),(275,124258908332187),(276,3911142141423495266380),(277,76473782494107422701142173),(279,1819512527668027438),(283,1711436584052023325),(287,175924880678941),(290,59380138213424),(293,1139514621251829917),(299,140203706269883),(300,1135011021691650204),(304,140204444598497),(306,140200551743650),(307,9408654724793481052317),(308,136351522898095),(315,209461126332464),(318,887298196832829572),(319,896305396087570564),(320,7261365112529082334672294693421100),(321,27179786246),(324,1612380483202375750),(327,8302025743848468627616),(328,15385147562958699274317),(334,116561924366468),(335,130307430326404),(337,196819494387791),(342,8523413689380193239175),(344,126457663250566),(349,98967321485352),(355,1837526928123871308),(357,9371990951566763475142),(359,37783433354955438108090450),(360,9408960997608910422173),(362,1031448572636012581),(363,69219342092158518741434525),(364,1720444885033345118),(365,315289361472421929),(372,1837528577726980174),(374,1044961022799651021),(382,13209454080476299665487),(386,14093884498192559104071),(389,9445746396616225054880),(391,563005485268566045),(401,1720444884831576111),(415,32039670540121858879045636),(417,1787978535727161362),(420,1017930626324930707),(423,572025879065509936),(427,563005485268828245),(435,1148548761762906278),(450,126035128804232467466305562),(468,1031448572636569773),(472,307041169819187842249151594524),(476,1153060607929049304),(482,12349489215),(484,9408979014756534567118),(498,13134568224772871299143),(505,571997516901569979218996191379),(515,1724931989905834064),(534,213861857525859),(536,15436906723),(538,126035018191326966817792050),(539,1914085373479559176),(542,1603338098971279396),(543,1148557009912176828),(547,74961924027115162997653624),(548,1153060607123431581),(560,572024229798355038),(564,1121523314164293758),(579,13208697479587527442495),(581,76473745600619274946494621),(582,1445715960773869616),(583,1697979119402876936),(584,1612356293946564646),(585,1860056472005361702),(586,180325276221481),(587,1612345298024652847),(594,1603350193599430733),(595,307042076882518952194490089516),(600,77078356079875580388180125),(601,138554371571884),(604,4095641104608263618604),(608,14093884496543895789647),(610,13503584176538181550126),(615,131407076245678),(616,139654017433774),(630,131407076188334),(631,1896082519909613618),(645,881501563282706316697627066372),(650,140754200232105),(655,1711436585125773371),(664,124259512311986),(665,1144052860663316666),(668,1711436586065559629),(676,202317521985581),(684,945824577910272770929064509484),(690,140204444541097),(708,213856219611140),(709,6789217068525882196125),(710,216055242866692),(711,218254266122244),(712,1711436586065633372),(713,1751958533056086060),(714,222652312633348),(715,224851335888900),(716,115460868882579),(717,68726255525973),(718,11275468809),(719,28790497372),(720,3547445),(721,202317387923473),(723,3318029),(724,3514641),(725,3547409),(726,3252501),(727,1585336894333083677),(729,3252503),(730,12645591728132),(731,3449113),(732,216195324518252552),(733,3514649),(734,3547417),(735,3318043),(737,3252517),(739,3350821),(740,139104932864184),(741,3350823),(744,3449129),(745,175930249445405),(747,3547433),(748,1769972931565568044),(749,77078356079878331516494034),(750,1783483730447679532),(751,1751958535203831884),(752,1819512527466643500),(753,1842030525603495980),(754,1769972933713313868),(755,563016480049553468),(756,1387177408666705956),(757,1337602078235050020),(758,262474420308376188456381071364),(759,12617949348),(760,279249567927812104),(761,911161349673182041492402323532),(767,3547457),(768,3187055),(770,3252549),(771,3318085),(773,3318087),(774,1837524728295251974),(776,3023177),(777,3481929),(778,162730942472230),(780,1824016129241759820),(781,1697925787183595597),(782,1783483732595425356),(783,202317387923497),(784,3318109),(785,21475328017),(786,756685010740740136),(787,3481969),(788,4686036001307006304304),(789,3514709),(790,1026900988382969956),(793,17114243238),(797,1135026966690889852),(802,4686036001304657494064),(806,1008926177124515936),(808,1878069770869022805),(809,3449189),(810,3481957),(813,15939896475752556265520),(815,3449191),(816,1616862093603823717),(819,8389361709),(820,1657385142790660173),(821,810728206269186100),(822,127558852477103),(827,1121523316177961144),(830,1148557009912398040),(832,8120664112),(833,8412544059460740776073),(836,66527701630993),(837,1117012568181407864),(841,1337628469735735332),(842,68726255165481),(844,486442092244631600),(845,1044962122311188649),(848,1531292599561445461),(850,4686036005155095838768),(851,4686036001307274756144),(862,1333169955252076585),(864,1878060425154437188),(865,1032519071120181582840877195332),(869,633902378470194576331089027282),(874,1603340847884836949),(875,193528878342224),(879,125358822826131),(881,14021128846212858519629),(884,1148519071996018850),(885,14021056788617746849869),(887,15053020599040051159118),(889,14056914439506230026281),(890,1603340847750127621),(891,779215654804922503),(892,8120680508),(893,9335178513916435366045),(895,68726255427601),(896,77380587534779238151618717),(898,140204713033953),(900,1153060606586691772),(903,1035926878865449012),(909,175926021685293),(913,8120680465),(919,2150185509078721687464053985058853),(923,140754200232117),(924,98966516506685),(925,563005485268828220),(926,163284725137456),(927,120960574963781),(929,563005485268828196),(930,180326417072136),(935,1819524075560099884),(942,38387305919409498479910956),(947,8781690636507039613100),(948,202316515500080),(952,1035947775090065607),(953,17114833121),(958,1711436586065502237),(959,76472860107358096155877460),(960,140204712927422),(961,9445746394416597434513),(962,1531276106215891012),(966,626473226892776360600414953525),(967,828761848849604741),(968,14094285350999820329070),(969,175930249560109),(971,3416421),(972,4058770140507771895876),(973,1148536666329833670),(974,3416445),(975,1026940575633997924),(976,4021845121114304888878),(977,4686036004055785652309),(978,7342632901535245418628),(979,1720444884832018494),(980,1013422079700615325),(981,18790662161),(982,68725986926652),(983,3383679),(984,4686036004056188289104),(985,1148557009912430812),(986,1612349146651205702),(987,3137657),(988,3121473),(989,4649056940368151035980),(990,1148557009912299708),(991,4686036005155297280085),(992,210562987049040),(993,17114267814),(994,17114267826),(995,3416405),(996,3514721),(997,1333121018059104264),(998,436900846270644272),(999,15101264082),(1000,1148557008368713906),(1001,140202431127709),(1002,127004935594119),(1003,1585447395251560456),(1004,18790662149),(1005,911230263721344474257608540208),(1006,4686036004056188305456),(1007,196270073970736),(1008,66526963794000),(1009,32039854985043497118449708),(1010,101167016517767),(1011,1324083581899038729),(1012,15101296853),(1013,228704928890960),(1014,17114554566),(1015,77380587498732848208527522),(1016,1139529467276443805),(1018,105015844151461),(1019,3416373),(1020,139100570427549),(1021,14497136819),(1022,12752167078),(1023,3449209),(1024,3121273),(1025,2629753),(1026,8120680496),(1027,3383655),(1028,1720444883154198590),(1029,14161477798),(1030,16711663797),(1031,119697677108564914904727598),(1032,13135667103081949831245),(1033,9445872513899069612189),(1034,180333128196166),(1036,9335169523762027266236),(1037,21475328041),(1038,70126147164344535259332741),(1039,1148548762098712766),(1040,180324604715016),(1041,3449161),(1042,210015244632123),(1043,436900846270726152),(1044,1153061709319880926),(1045,175926021685289),(1046,940904556004053346858570825820),(1047,9298203974172413624516),(1048,1139514621721690274),(1049,140754200207544),(1050,208915598639163),(1051,235851754487888),(1052,140204444549345),(1053,4612235510914550038588),(1054,4612235510914415722556),(1055,76170886956420413016080517),(1056,114861087508179586625536036),(1057,12349513892),(1058,16980336797),(1059,12080873557),(1060,1121527164602982598),(1061,15385071001765033975876),(1062,567044548113810799563835556045),(1063,137454121795771),(1064,810717210481524788),(1065,10773389486384832880644),(1066,1711437685778645084),(1067,1139534965237235890),(1068,9335097462319832473764),(1069,572025878931578972),(1070,23623114844),(1071,25569271900),(1072,1711436585125765173),(1073,7674633757517434462344),(1074,140754200363221),(1075,1148555905367113890),(1076,1445724208050831420),(1077,563017030878797872),(1078,15101313237),(1079,77380661434351571055165597),(1080,208915598884909),(1081,1711436586065240109),(1082,3514697),(1083,1711436585126060123),(1084,1794264),(1085,123709958037702),(1086,180325276237865),(1087,1531279404817883218),(1088,3481897),(1089,140204511707358),(1090,1603350193733673028),(1091,8191138089631076319389),(1092,180324605132841),(1093,1026919676791791668),(1094,208915598770235),(1095,53332488536132),(1096,118761551667379),(1097,7600954875861198512262),(1098,1040433780048076967),(1099,123315045764145496264917068),(1100,180326417088520),(1101,180326417088553),(1102,1031425481885720733),(1103,16711590052),(1104,436899746759098376),(1105,180326417088580),(1106,32039854985043497118474284),(1107,114861087508179586625601596),(1108,851279847053607069),(1109,14094924862144289497182),(1110,53332488536072),(1111,53332488536105),(1112,1477236208819634246),(1113,9224371956933029675165),(1114,122060287819955),(1115,1044962122311188615),(1116,162730942472197),(1117,16711647413),(1118,92370050818182),(1119,92369446412328),(1120,136901815607460),(1121,127558718431395),(1122,21542125576),(1123,9445881522747927412910),(1124,77380587498733947921416348),(1125,16711925973),(1126,16711852127),(1127,136904768659640),(1128,8560320698775009263749),(1129,18790817814),(1130,1711436586065690677),(1131,990895282853224595),(1132,62870636653085369849487502),(1133,1031445275444158597),(1134,23624130657),(1135,137454121820307),(1136,14295474323),(1137,139652204838965),(1138,1711436586065633340),(1139,2582850441485029261320),(1140,8302025743848468701344),(1141,136904768684213),(1142,1661854653530554376),(1143,1720444884832018526),(1144,1121523316177813670),(1145,8191327235316793786500),(1146,4686036000206689370148),(1147,1013428677508718790),(1148,14497136787),(1149,140754603163873),(1150,309517049787042102961060036652),(1151,139654017376430),(1153,62870489056614781230874760),(1154,6896653158551950739426306333229124),(1155,1071984270167023791),(1156,140202833805522),(1157,8486452634594114289798),(1158,1612358493842235462),(1159,9445746396066468855965),(1160,1071983720075149383),(1161,8597223188623923806386),(1162,9187519006130528878756),(1163,59378191638545),(1164,1040435979876712623),(1165,891803995416363143),(1166,572025880273715260),(1167,1148557009912447198),(1168,1035944471051493460),(1169,1044962122310688903),(1171,24763727889),(1172,140202833805510),(1174,8191129076934129197201),(1175,208924121587765),(1176,12349513903),(1177,14610384314611744284750),(1178,1612349146651205670),(1179,127008492945615),(1181,1657394489109307440),(1182,111230584370045441329168432),(1183,9335178530961348853917),(1184,1531274456545771597),(1185,9298113831801591341097),(1186,1441220604396478512),(1187,97318457376933),(1188,1711437685778513980),(1189,38387453520385336395939878),(1190,1139534415280120018),(1191,4686036001304657494057),(1192,633901773269419509667948331221),(1193,1720506462113882237),(1194,1612358492500041798),(1195,1135032458745126981),(1196,125355601207437),(1197,16846094534),(1198,1612345298024915023),(1199,1040453574210109572),(1200,2662693),(1201,24763662384),(1202,140202833756358),(1203,1477236208819634217),(1204,21476384809),(1205,99140329878559292205432884),(1206,8120352776),(1207,1603340847884836932),(1208,999903581619495047),(1210,119696643221691613122904093),(1211,5132024103121443089840328007811204),(1212,572010485097603134),(1213,91817341485097),(1214,544961945942654984),(1215,1531277205727518788),(1216,14021128846212858413109),(1217,136354408792184),(1219,9408956492908831801464),(1220,202326045212752),(1221,111230621286068629181153360),(1222,127005942497415),(1223,193520556744781),(1224,127558852591779),(1226,61146678568815328171471639820791824428),(1227,1585335794821406800),(1229,1711437685778587708),(1230,307041169708493860410606272516),(1231,4686022490508124471376),(1233,210015244501051),(1234,4649056940368352362572),(1235,180326282944580),(1236,14765695172),(1237,21476384830),(1238,14094897809208564785231),(1239,175930384293947),(1240,136904567357609),(1241,108312969494662),(1242,180326417072145),(1243,8412697201091874013390),(1244,14765695045),(1245,66525151657992),(1246,14497136735),(1248,1720444884026376251),(1249,9408979025202230313134),(1250,1711436586065559597),(1251,14906410433264178659369),(1252,14899912902),(1253,8117526712485455462408),(1254,1531274456948449348),(1255,9335169515514481582200),(1256,180326685523973),(1257,14899937351),(1258,8412706209390640349388),(1259,180333127974920),(1260,77380587633858430155210914),(1261,1013429776952729733),(1262,563017030878871612),(1263,14942434715138039472204),(1264,14610393321811267543116),(1265,136903493566660),(1266,16711852228),(1267,122609774608468),(1268,16711909589),(1269,14497235015),(1270,1148557009912430780),(1271,17114267829),(1272,17114800309),(1273,1121495816239128584),(1274,16711589929),(1276,1148557009912316094),(1277,136900741767330),(1278,1585335794821480533),(1279,1585335794821480477),(1280,9408965508355497230498),(1282,14899888199),(1283,25568968752),(1285,131407076245695),(1286,9445881522747927675086),(1287,981897982156111924),(1288,139654017433777),(1289,1720444885033402462),(1290,8117490733720645378193),(1291,7674638264415596716172),(1292,127005942497455),(1293,6493974569610130817159),(1294,139654017458350),(1295,1585447395251576900),(1296,18790662151),(1297,68727597301805),(1298,14646949005897947717636),(1299,12102532341912451006532),(1301,53332622671913),(1302,9408961004756541432034),(1303,8120967262),(1304,1139547610023657656),(1305,8120967260),(1306,9445881521098660233422),(1307,8302034751047588880529),(1308,1477236208819552264),(1309,131404995559591),(1310,1035946675645505670),(1311,126458334429318),(1313,495449291499372592),(1314,9187550532977523703905),(1315,1121526065091354820),(1316,14497259718),(1317,1121523316177813639),(1318,1121527164602982497),(1319,22012264465),(1320,1603340847884836900),(1321,572025880273862718),(1322,1126026915805282482),(1323,8302034753247350751377),(1324,9335178530960543547549),(1325,180326148710470),(1326,812186593374775202268337193009),(1327,4464598510128979419204),(1328,14497235151),(1329,307041169708493863709275947036),(1330,16711950546),(1331,118761551708365),(1332,1148544913069719759),(1333,1153058409308528856),(1334,60479649595440),(1335,981897982156013608),(1336,1148554809748234456),(1337,9445746397715736690833),(1338,122060287893639),(1339,70126147164364328817426564),(1340,990912325283455116),(1341,122059885240455),(1342,16846143704),(1343,120960776315027),(1344,136904701575337),(1345,1040457421158686884),(1346,8302034751047790600349),(1347,24696963089),(1348,138554371571901),(1349,14899962072),(1350,1121523315305283753),(1352,202317522141225),(1353,1711436585126035509),(1354,1071984270166655142),(1355,4685968444013859700798),(1356,193529012559952),(1357,17114218662),(1358,262468981064678267939490701316),(1359,9445746397716004733009),(1360,1148557009912266936),(1361,126457663250599),(1362,14161526968),(1363,130857387729065),(1364,127005942497449),(1365,68010268698602297154076817),(1366,14899937427),(1367,138550545711189),(1370,981901280825409620),(1371,116558702215221),(1372,1153058409375604949),(1373,71335183677961894102401192),(1374,127008962560169),(1375,117110136324243),(1376,756690507694317608),(1377,8560068465856640852101),(1378,8449626711987856973988),(1379,16040902799),(1380,1603336999258464292),(1381,123157382692949),(1382,563017030140936221),(1383,9445872513899338105005),(1384,111234163051921928396480529),(1385,14228357173),(1386,12349464745),(1387,202317522280496),(1388,16846143686),(1389,1148539964663251104),(1390,140204444491960),(1391,1720497661725851751),(1392,1148554809748234424),(1393,19864559654),(1394,1697926886695206991),(1395,103915929854108),(1396,1044962122310951047),(1397,9445746397716005126301),(1398,68727597416507),(1399,1603350193599184932),(1400,123151745458229),(1401,9335043388883439165585),(1402,1071983720075411495),(1403,10920927384338698674184),(1404,127008492896391),(1405,9335083949870273822884),(1406,1720444885033345086),(1407,12819202210),(1408,13208868674647953825830),(1409,4612176960270029504558),(1410,1139532216055480348),(1411,810746348211044404),(1412,1657381293090275375),(1413,180333128056873),(1414,126457864577158),(1415,1657393389731881008),(1416,8120680495),(1417,104465954054279),(1418,27448221702),(1420,1144041314314469545),(1421,122060287705254),(1422,14094753694022032130095),(1423,1657394489108856879),(1424,1035941177348726927),(1426,1657394488773713968),(1427,1842030525804879918),(1428,136349911810133),(1429,1319612968828518444),(1430,1711436585126027349),(1431,68727597342768),(1432,122059079745702),(1433,162730942472228),(1435,118761350029447),(1436,1507509),(1437,123155772080213),(1438,1121522215793655977),(1439,495449291633590320),(1440,9372081033455318335657),(1441,140754200354985),(1443,136349106503689),(1444,1715941285405974590),(1445,3023169),(1446,1657385143259996197),(1447,1013431426018943123),(1448,202317387915312),(1449,21475344431),(1450,140204511453359),(1451,9445746397715736690845),(1452,76170886956420412948971652),(1453,9335065932723052249140),(1454,202318663221295),(1455,9408965503957450866848),(1456,11946811558),(1457,1144041314314502313),(1458,140754200338601),(1459,1616862092127354942),(1460,837766848812695697),(1461,990879889488969789),(1462,1477234008789229576),(1463,6493961058811382956168),(1464,495455339148984400),(1465,1153061709319626942),(1466,131404391710895),(1467,77077581330112742876848290),(1468,628945780137667664568038596744),(1469,71335183677961894102442152),(1470,15503655084),(1471,860291444757594268),(1472,15503605935),(1474,13577375647635077586992),(1475,68010121088617062100770900),(1476,1148545463832322223),(1477,76473081337668845903954082),(1478,1031429330176352418),(1479,76473782494107422634033309),(1481,16845881510),(1483,999919526551486621),(1484,115465624213971494951698470),(1485,224857241894961),(1486,180333263233032),(1488,9335047913926496157736),(1490,8117414157133615865989),(1491,1013423728363831441),(1492,860289795288826018),(1493,8120606761),(1494,8560329707623531487365),(1495,1139534415614607388),(1496,1031444175731146949),(1497,14832050273),(1498,11275468849),(1499,193520556679197),(1500,24696938593),(1501,111229735725244657940938832),(1502,8560320698775747829966),(1503,127006345150599),(1504,8707894651364685815941),(1505,314468809833471633321831546924),(1506,140754602934462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750554,get4 s2750554 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750554 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d63b484bd1425 0x69e2158497034d 0x191e29f87b91035 0x1744599464b8486) (w 0x2b5a33ac1d10bf2 0xc41b1467f83a2 0x1b9e0e889448d8b 0x278a378c3d313d1)) (q (w 0x195a018c3450062 0xc445d846fd906e 0xd144af836f070e 0x11b418b836a8e07) (w 0xc4c18b83708e0f 0x1d0615088a28e17 0x2823caca050579 0xec05e40a189ea))) (q (q (w 0x18c24747b980a6 0xefc00547f387b6 0xaa447b481787a2 0xf0c1db800a906f) (w 0xd143e748f78d8a 0x2a6424747cf86ea 0x1a3c3e482b50566 0x35c11180dc856b)) (q (w 0xb7e16f82928447 0x2a2a1d8c3210761 0x10bc48a490187ce 0x24961fb8bb0922b) (w 0xfb42b784631251 0x24e627989089257 0x24ae1bc857d1256 0x24e2323c7390c8d)))) (q (q (q (w 0x23ee2be88fb06f2 0x19043ff85050e61 0x25ce1db8a0e928b 0x283a48bc9170d69) (w 0xb3a4c2c3350666 0x1a74329843909d6 0x222c167c51b0b22 0x41a4c9c7290936)) (q (w 0x1b52083c73304da 0x82a37ec32b0dfa 0x116409982a10ff6 0x233454b47fb88b6) (w 0x1c3c19581070e6a 0x233622a81070e6a 0x96c1088b13147d 0x11541bb8345119a))) (q (q (w 0x189c4c4819e919b 0x217452186430386 0x126437e419f8656 0x8ac2a789df0e52) (w 0x1dc0cf8391073a 0x41408d88470496 0x5f427a81e90e9e 0x1c3c4fd8ad5040a)) (q (w 0x1b9412d82111626 0x1c9422a87330e5a 0x1de0838735119a 0x24d416081a30fcd) (w 0x1e5c40388750ce2 0x44a0cfc64f0cae 0x10ac0cf8ac90162 0x27ec394888b02fa))))) (q (q (q (q (w 0x53c39986e50916 0xe440838735096e 0x1cb437785cb0b8e 0x12dc03b8a9707be) (w 0x1c9408387350656 0x25043f1419f919a 0x1ebc3d389c109ce 0x72431f863d0f8e)) (q (w 0x25e4521840d039a 0xcac25b8a9707be 0xe840cf86c88583 0x41c39a872d0582) (w 0x1de03b88cd0e4a 0x67e03b8b430e55 0x122e33688ff1529 0x139e34d84f91551))) (q (q (w 0x11ec28781430916 0x67c03b872b020e 0x1de03b872b1502 0x232c1ed89eb104d) (w 0xddc1a280630656 0x1c9403b870d033f 0x19fa2e3c84709f3 0x2a743a245cb8e1e)) (q (w 0x16c396888b10fe 0x1ca424e84f90e52 0x12f43e38823149a 0x1a6431f8641096a) (w 0x41c39a840d1486 0x74419580770e1a 0x8a02dc0770e1a 0x125430a83530f72)))) (q (q (q (w 0x1c340e8832b00c6 0x208c33d85d70b7a 0x33c54883538ce6 0x1dc386832b0b8e) (w 0x1d1402a82a68c9f 0x9e202ac32b1162 0x17fc321840b0aae 0x152153c6170c26)) (q (w 0xe7444585e50c12 0x13e4394872d0726 0x12d425e8a4d054e 0x41c39a805b0c9e) (w 0x1c340e8832b08aa 0xd4c521405580ee 0xcac0e884b70b96 0x33c39a870d0e56))) (q (q (w 0x1dc02a81070b8e 0x16e1e6884680ab 0x15fc1bc84810a21 0x53c21984550e66) (w 0x145203bc0550e4e 0x1c9c399857f06f2 0x1de03b870d00aa 0x13ac159831d1209)) (q (w 0x116c22f83db1522 0x1f1c40384930cf6 0x18542e785cd0bae 0x258c26e42a783a2) (w 0x12f608b8853030a 0x16c425e80b90b71 0x29c141858d0b8a 0xfbc21044bd83a2)))))) (q (q (q (q (q (w 0x4dc05884bc89d7 0x115439a870f054e 0x3ec392870d00c6 0x1ca41bc851108fa) (w 0x154393857f00ee 0x245a03bc733020e 0x1544380849901e6 0x1ad40798426820f)) (q (w 0x208c4b58a4f063a 0x41c116827b0bf2 0x1c94445805b108e 0x11ec38681d10e1a) (w 0xde4535851102ee 0x1c9c2bf80770e56 0x261202ac73300aa 0x1de210842707ce))) (q (q (w 0xeec3c183cb141d 0x192a03bc0f300ee 0x1ad403b86c90756 0x174a083c49b0dfe) (w 0x4de364873910d2 0x4dc153c3c713d1 0x1cd428d81070e4a 0x53c0e884811256)) (q (w 0x41e02a87290936 0x41e08385150e19 0x1bfc35a8077108d 0x1ca408388650e4a) (w 0x29cc35a410780aa 0x2a4454383ef063a 0x1b242e985fb0c4e 0x3bc03e413783a2)))) (q (q (q (w 0x96c1ed85ab0112 0x2a1c1a786a50cf6 0x4dc03b86b5065e 0x74447d87350e1e) (w 0x1cac23e870d00c6 0x1540838a6b0a22 0x1f6308861e80ef 0x242c094850d0899)) (q (w 0x13dc1558aff11e6 0xdb41b887a9141e 0x2a1421289010113 0x17fc2e986c901de) (w 0x1264358831d155a 0x1f7416c86a50e52 0xde402a86e502a2 0x1c340e8872b0e1e))) (q (q (w 0x10941bf8088820f 0x1ca41148aad150a 0x1da424c84a1063a 0x189c26e84e1161e) (w 0x100c39686e50d5a 0x744387837900aa 0x22607781070e1a 0x13ec18a8aa30415)) (q (w 0x96c1b6837101d2 0x22457e413781de 0x1cac1bc8055026e 0x8a41cd89488113) (w 0x189c26e87690942 0x174c2fb85fb0f3a 0x1cb404486c90e72 0x74438780550806))))) (q (q (q (q (w 0x2a7a044c1070e1a 0x5fc52841078722 0x1ed209bc49f1276 0x1a74403865307ca) (w 0x15a0bfc42b0d2e 0x172088c1110d26 0x222c444405d83a6 0xcac26d439b8542)) (q (w 0x10960628a0e87cb 0xd7a25ec84d141d 0x13e61a2835d0e06 0xfdc06580a1071d) (w 0x2861a283591762 0x2922065c00709f1 0xa6c1af44f9855e 0x1b9406584f90cd6))) (q (q (w 0xad43a240cb868a 0x1a3c43a889b00c6 0x1c9c28083450e1a 0x134215ac0cb06ea) (w 0x11b409f831707fe 0x11e4217836908e2 0xb742988a0e89f3 0x180c44a801d03d6)) (q (w 0x14c25a858908de 0x189c15f84db00b2 0xd44347868d10ea 0xa8404d832b0866) (w 0x112c24c8a83023a 0xd141b982a90142 0x19ac1ba872709f2 0x10bc0658ae9175a)))) (q (q (q (w 0x7628482b508f2 0x16602c80530b1d 0x2472050ca330e4d 0x2043cd40cb8e72) (w 0x7ae1a2836a8103 0x20618683090101 0xd720f5c37703d5 0x1ebc0bc42b586f6)) (q (w 0x211a0bcc4b7100e 0xff45074309819e 0xcec1b9436b87ee 0x13e627d83728897) (w 0x1cd21e4c3ed0791 0x3b4496453187fe 0x10bc23c8ae88aaf 0x2c419f83548b1b))) (q (q (w 0x171e157836e8b63 0x209a2e5c1e9040d 0xdbc1b682a107b6 0x180e36086708b9b) (w 0x184e02a851b08c1 0x18c20584370c85 0x29ac38687290656 0xf6c309872b08f6)) (q (w 0x219403b87271196 0x27a417789728c27 0x160c1a2883706be 0x154c02a85350c26) (w 0x193e33087b485df 0xa8432789b10e51 0x160c1a280170112 0x154c02a85350c26))))))) (q (q (q (q (q (q (w 0x5e177872b0e1e 0x1ca414287971109 0xb6425e835b0d52 0xf6c1f383eb081e) (w 0x160c177872b002e 0x15429a8553068a 0x2ecc39840178c26 0x1642177c727002e)) (q (w 0xbbc1ae440f8a36 0x32c39942ef868a 0xd1400b8731129a 0xd741778391078e) (w 0xefc4594017868a 0xce08d80328197 0x238437b80730cd6 0x29e208dc6e50aae))) (q (q (w 0x21421242ef877e 0x1be2073c0e901ce 0x155c1ac807316d6 0x1b94073825b0236) (w 0x1b2402788d30e1a 0x16f43d586b5017a 0xddc39885090d22 0x1ad436480ed002e)) (q (w 0x142434885bd0f56 0x46e00b83770e62 0x163c1acc9e112e9 0x14c08d80a3176e) (w 0x16f439687d9017a 0x142434787c90d22 0xddc39883750e4e 0xf444c411b802e)))) (q (q (q (w 0x27439689e10b1e 0x1f2408d80bb0fae 0x1c9c284868f10ea 0x5c1bb873106ea) (w 0xf44eb89a8877f 0x10244ba83910b1e 0x5c1ba87270e5a 0x27405483bf084b)) (q (w 0x21d43e4811b0176 0xddc39885090d1e 0xf401143bf802e 0x12f619689b5057e) (w 0xc7c12d88090c39 0xafc2d680ed01ce 0x1cb4000803d016e 0x39e364809d0176))) (q (q (w 0x39c011c0230f29 0x1f5c1df84bd0d6a 0x21d43e4811b0176 0x1a1434785bd0f5e) (w 0xd141a885090d22 0xddc39883750e4e 0xd4401140e7802e 0x21d434885bd068a)) (q (w 0xddc39885090d1e 0xbe2011c0bb002e 0x155c18e8285033a 0xf415f82bd01da) (w 0x21d437280bb0046 0xddc39885090d1e 0x1b2403a83d1002e 0x16f4510402381ce))))) (q (q (q (q (w 0xddc39885090d22 0x5ea05dc023002e 0x1fc041866b0066 0x2da404c808f05d6) (w 0x1b9407680d70186 0xc386809b00ea 0x25b4027801b00c6 0x1b241e880230176)) (q (w 0xddc39880e706a2 0x77c21a4003802e 0x1e7428d823710aa 0x1ccc1e789a88037) (w 0x101414282930036 0xf44ef82bf057a 0x163c02980bd084a 0x16bc1ac86050686))) (q (q (w 0x1f2400180a30152 0x1a1c34785bd10ea 0xd4439685090d22 0xddc39883750e4e) (w 0xe07382dd002e 0x6e00b83771289 0x26d2011c2971351 0x1a3c1c888751372)) (q (w 0x1ad419685090fc2 0x1cc41ba87270006 0x1c9a001c01706ee 0x102c00b83750656) (w 0x1c9c00183db0036 0x28d2001c01706ea 0xa6c4d440178a5a 0xce2b382088037)))) (q (q (q (w 0x20a2051c0030a61 0x149c2b989d9037a 0x26944dc89a68177 0xb741c8872d145e) (w 0x142434788750006 0x15ec39380550e62 0x1cd437287330176 0x30e05183910006)) (q (w 0x1ca400e8ac716dd 0x12d45b484db0936 0x1b942b985750a5e 0x1c34027868d0c4e) (w 0x17c35a807500c6 0x1424051832b091e 0x1b240018735068a 0x2652073c0c3074e))) (q (q (w 0x2bb43c985370392 0x39c12d86f904f2 0x17fc313832b145e 0xe5428486910d1a) (w 0xb7439687270b0e 0x1fa439880c30a6a 0x107a061c39113d2 0x1f4c39a40e781e6)) (q (w 0x14d42c3411b8006 0xc4c52d856f14c6 0x28bc1c083730542 0xd141a8872d0e4e) (w 0x21d406780030e6a 0x27a439885010d1e 0x283c17d83910146 0x242208dc0c30236)))))) (q (q (q (q (q (w 0x1cd41a2811b06ea 0x1eec517411b8006 0x1c9c17d83a3072a 0x149c3f48a0f0e66) (w 0x1cd4396811b0a5a 0xe444f487310006 0x37c04c411b8186 0x206412a81990126)) (q (w 0x70c1c78499019a 0x1da4507833709b6 0x13c3dd82fb060e 0x28bc568848f0d6a) (w 0x149c3e486270656 0x1424399868f0d1a 0x1c9c1d38397074a 0xc39a83450e5a))) (q (q (w 0xe4405189e90e62 0x28e08d86c90186 0xd1400189090e69 0x15da051c0a306ea) (w 0x6f426840c386d2 0x12dc30184dc819b 0xbc179829c81bf 0x6ac19087e28237)) (q (w 0x74430a849509ba 0x15dc27a82028333 0x8840c78ba883bf 0x11d42178484831f) (w 0xa840ab813308e6 0x53c24a82bd09ae 0x12d457a422180c6 0x8de0e88a9102ae)))) (q (q (q (w 0x13ec15082890415 0xeba12ac36d06e2 0x82a144c3b50586 0x5244838293837a) (w 0xd34113859885d7 0x66c0fd4343885e 0x5ea0cdc127089a 0x4c1a1819b05d6)) (q (w 0x66a009c1e1085e 0x9f20cdc1e1085e 0x4121a1c44f11a2 0x4c1a183598256) (w 0x18c4dd4343885e 0xd0e0078342872f 0x12ca1d7c2af116d 0xa640fd844d0492))) (q (q (w 0x926217827d1366 0x5ec1248359089d 0x11c44c881490336 0x10bc1d7801303c2) (w 0x13f42a284b28493 0xa640fd800b0696 0x9fc095844f089a 0xebc00981e10336)) (q (w 0x4e12482a9085e 0x2408088c314ed 0x10bc1d783430026 0x12a413285328013) (w 0x4e1668225095a 0x215a080cb8d08a1 0xa6457d419b8696 0x1872124c12b0016))))) (q (q (q (q (w 0x1c8402c855d0f0a 0xaf415c8321072e 0x1a143d786870f8e 0x9f6284868f10ea) (w 0x9f438e81d105b5 0x1464080809b050a 0x1f4416e84a904b6 0xd3400a820b09fa)) (q (w 0x10bc0cd8249020a 0x3c23c847703c2 0xabc00484670542 0x82a04dc0fd0552) (w 0x119c3fe410195fe 0x12b457f427d8012 0x114216dc27d001e 0x14ca1a1c12b0532))) (q (q (w 0xd3427e82250c66 0x10bc16d8343020a 0xabc004846703c2 0x26e13e809b059a) (w 0x8b412686f91651 0x8960078aff04b6 0x82a13ec8c51035 0x78409581fb044a)) (q (w 0x896004846708ee 0x4141a683f30071 0x26c15781e1044a 0x45c4b082de8137) (w 0x2ccc43e8025030a 0x17fc2eb887504e6 0xe5c28486910d1e 0x7b4105825b03a2)))) (q (q (q (w 0x26c388875103c2 0xa8423c84770866 0x392012c00908ce 0x40204dc0c507d2) (w 0x2a072c1e1024e 0x6c5e0838905ea 0x4c07284508203 0x2afc10583f3052a)) (q (w 0xd1427e810104fe 0x119c01282af0552 0x2400781e1085e 0xf3c1ff85328027) (w 0xe341a2829506c2 0x941fe8014804b 0x2afc1a48373071a 0x7841a284fd0026))) (q (q (w 0xbd45444025885e 0x4ac5e081fb0a86 0x15a406640e58036 0xdcc23a820b062e) (w 0x9408241018296 0xd1427e810101ca 0x9600981e1085e 0x396093824f03f5)) (q (w 0x5ec3b381490525 0x406009800f03c2 0x2b12112c35903f5 0x994066427f824e) (w 0xe344b285328527 0xe427e837d044e 0x10bc0f0834d11f2 0x94009800908ee)))))))) (q (q (q (q (q (q (q (w 0x89e12d86bc8073 0x7840fd822d04e6 0xa4c105429583a2 0x13c09982ad08ea) (w 0x49c0ac8153020a 0x78421781090256 0x4020acc013001e 0xa52123c247049a)) (q (w 0x17fc2eb803902b2 0x5660e885010d22 0x161a149c24703f5 0x119412b857107da) (w 0x404132852f0416 0x24007847703c2 0x11e412388be84af 0x254c10542958012))) (q (q (w 0x95c0a5872108ea 0x7ec0958127020a 0x4c0f0842f052a 0x2423c80390e3e) (w 0x56428086850f5e 0x1b34084829282b3 0x17fc2eb85d31666 0x1d4c0e885010d22)) (q (w 0x940f081590e22 0x111a0acc00908f2 0x2423b812b024e 0x7ec1238b2884af) (w 0x1d440f0803904ae 0x2423b8159004a 0x93c384827e8073 0x104c1f58101002a)))) (q (q (q (w 0x13f41b9837d0a56 0x940cd834d11f2 0xe400484770026 0x82a080c42f03c2) (w 0x4140a58475019a 0xe4009819b0492 0x566080842f03c2 0x91e2a584150a9d)) (q (w 0x20c412384ab15fd 0x78423284cb0416 0xdc41b984f3001e 0x4c01c815907d6) (w 0xccc04942478012 0x20c41124085810a 0x89623a81490296 0xe4009800f048e))) (q (q (w 0x91e080842f03c2 0x91c1be870b0449 0x4c012800f02b2 0x78401c800908ee) (w 0x82a0acc101085e 0x4140a584750ada 0x4c0cd83fb0492 0x40421781e10072)) (q (w 0x394132410182b2 0x4041b8837d0f02 0x4c012803902b2 0x7840048477001e) (w 0x13f42b5820a8013 0x9615781048027 0xe617b82f3148d 0x297a080c57d0e6d))))) (q (q (q (q (w 0xe641c241598516 0xf0c5374225867a 0xb8c3f14247876e 0x9ec13a853f034a) (w 0x20e20c0c181106a 0xa0c2e241a59256 0x224c47c425780a6 0x15ec05d427f8fca)) (q (w 0x10bc11b4293879a 0x25ac15084570e56 0x18c0a782bf1522 0x1caa11bc1d10c2a) (w 0x88625a822108ae 0x9ca14ac2d50e51 0xcf412e85250436 0x10b42ef8593098a))) (q (q (w 0x1cb408b85c10c02 0x86c0c2881a8437 0x10bc14a84dd0356 0x189c2ff86850e56) (w 0x175c59986150d1a 0x28e439481d10d22 0xaf41468287050a 0x1a3c43a82bf0642)) (q (w 0x77a10dc0630a12 0x1cd425a83ed04da 0x114c24c893b09ba 0x1c9c10d84550906) (w 0xaf444d8729050a 0x18c0a784ff1472 0x1a34313868f10ea 0x2ccc08486150266)))) (q (q (q (w 0x74428486910bae 0x138c159822083bf 0x134c11b421b89ba 0x1c9c1f78b308443) (w 0xa8410d822115ae 0x189c30a813303be 0x1a3c34685d710ea 0x74410a85090d22)) (q (w 0x77e27f814f06a2 0x86e40781c91611 0x1c32110c4291221 0x3c45d3423783be) (w 0x2061fd8080851b 0x2542065c3470195 0x100456d4295877a 0xb36199877e855b))) (q (q (w 0x1c1a16ac489094d 0x149c37d42db8552 0xbde0078b7885e7 0x60219ec125101d) (w 0x6741114125824a 0x3c132418181f2 0x88e0058104833b 0x9621a1c0c50182)) (q (w 0xe0429e425982d6 0xcd43cf43498a3a 0xb42185c4270616 0xb321acc3c706f6) (w 0x3cc1e68427121e 0xf3407784ea859b 0xe261bc857f070b 0x14e2182c3030609)))))) (q (q (q (q (q (w 0x92c52c438d85ca 0x5b40b981da8733 0x6a40d6845e82e7 0xafc16f82bc876b) (w 0x204545863a85bf 0x15f41bc83ed083a 0xfb41bc8370877f 0x20e42318a3487a3)) (q (w 0x15f41f6856f0592 0xf461bc893907a2 0xeec31d808116ad 0xfce1f6857d06f2) (w 0xde4465890107b1 0xf441df83ed07e6 0xf461bc89ea877f 0xaf412b80b30a15))) (q (q (w 0x198c3cb887513a2 0xf6621587b50cba 0x414557811f113d 0xf4447c84fb0fca) (w 0x1d4c4ab83d90542 0xefc3c584b70f9e 0x1ddc28b847d0eda 0x84438f8379151a)) (q (w 0x1f44b3411f8e3e 0xefe1078b3880fb 0x27ca1e8c0b300aa 0x1b6a1ecc11f00c6) (w 0xf6439980ab054e 0xf443a9811f03a2 0xf4605686da823f 0x31606283bb071d)))) (q (q (q (w 0x81a086c10d0b2d 0x147c0cc438f83c2 0x21d4145849b03c6 0x195434f87970ce2) (w 0x66632b862b0d42 0x147a1eccb150c19 0x9de119825d04ee 0x2bbc27182b70f95)) (q (w 0x1a7c2eb86530c4e 0x21c408586a30d3a 0x1cc21f9c51b0936 0x1cc209dc0550276) (w 0x109602a840183be 0xc1ba85db0e69 0x1c9c2128725068a 0x4ee39984330276))) (q (q (w 0xa841b18285072d 0xdd41f683c710f6 0x28c32586c90142 0x6b4397843a8143) (w 0x239413984e50a3a 0xc0434885ff0a3e 0x187c37181d1161e 0x1e7424d868d0c4e)) (q (w 0x1c92180c6870f2e 0x77c09d849b0142 0x23f400187248143 0x1e74313840f163e) (w 0x140c343868d15ca 0x1cd428d83f304ee 0x4ec24d872d0142 0x28c39240a183a2))))) (q (q (q (q (w 0x192c1ac86c884ef 0xe5e09d849b0e62 0x1c941cb80030e69 0x10962cf8678872f) (w 0x9dc1cb82450e4d 0x2840e8813b0936 0x19cc41189668143 0x91609d849b09c6)) (q (w 0x1cc0d080c70cd5 0x3742f1803500de 0x8cc120858f01b2 0xe4449982c7045a) (w 0x1a8445386f5014e 0x1f1c3cb879d1096 0x4ec24d872d0dca 0x8cc47e8354818f))) (q (q (w 0x10e432b81990c56 0x6ac23a833f0852 0x4cc150803f096a 0x18543e58889161e) (w 0x173c307867100ae 0x36603181d10936 0x36442380f3018d 0xc8419787270d6a)) (q (w 0x222c122832b064e 0x74409d84330e5a 0x191a050c72b0142 0x1862063c6c9074e) (w 0x1d3c43b8303071a 0x1c3c35381510de6 0x1cb428d83f312aa 0x4ec05084550936)))) (q (q (q (w 0x33c1a9415183a2 0x744063861f0d32 0x126c063c32b029e 0x19840a841998276) (w 0x28409d849b01be 0x23ec39a40df83a2 0x1c9c0a7821501be 0xe7c13b41518332)) (q (w 0xc9c3ef84a48333 0x27c27741ab8936 0x9dc2c8409f8856 0xd0404f869d165a) (w 0x1cb42eb86150bda 0x4440d584b90a3a 0x126c05081d10856 0x15f455c409f8276))) (q (q (w 0x1b5428087250e62 0x1cc2088c6590d22 0x1cb4180850115c2 0x1204063872702a2) (w 0x1cd42198455029e 0x28409d849b01be 0x140447d873082a3 0x27c58786730ffe)) (q (w 0x175c3e581510466 0x31c24087270222 0x74406f873500c6 0x4ec24d80a108aa) (w 0xd8a04fc14f0866 0x2e7448a40a1852e 0x2ccc099810911e2 0x18c41185d102ae))))))) (q (q (q (q (q (q (w 0x6540798040818f 0x1ad418e844d16f6 0x137454384e10932 0x1c3404f872903a2) (w 0x2261f780888083 0x1cd203bc37900ed 0x22603b857d0112 0x283c09482991229)) (q (w 0x241c48082a9110e 0xfbc077895f1092 0x10bc3398041096a 0x211c0448477018e) (w 0xde4372870d03a2 0x15f439a80030e4a 0x24044c2404180ee 0xde44d880408113))) (q (q (w 0x3c4044841e8083 0x1ad44c9839107de 0xde402087290dfe 0x1cd4001872500aa) (w 0x1caa020c0770afa 0x66402a407794d6 0xcf2044c0410e4e 0x7242ff879d0b86)) (q (w 0x192431f82410226 0x126c39d87430d32 0x26c4394832b10ba 0x22402a80410e4e) (w 0x9fa06fc019029e 0x19ac47c8aad0622 0xcc1b641118fca 0x14540828583166e)))) (q (q (q (w 0x84408884fb03d2 0x37c02080550a6a 0x1cac523888a8067 0xa1405f82250ab2) (w 0xb7419d8355014e 0x17842df836b06de 0x17fc3e387af038a 0x8cc324863f0c7a)) (q (w 0x20ec20484990316 0x1c9c3968acd0f46 0xcc38680890082 0xc392851b07b6) (w 0x2fe1ff80550e6a 0x1ca4477858300ed 0x1cd428d80410a6a 0x10cc1cd407780aa))) (q (q (w 0x19043d7882300ee 0x10439389fd0c7a 0x2fc1ed80330e1a 0xffc39a80030e4a) (w 0x10a4416407780aa 0x274c45040bf89ca 0x1c3404480630656 0x10439380770066)) (q (w 0x1de04f87288067 0x19ca04fc243061d 0x293425a8a91018e 0x1c9206fc1d10656) (w 0xddc044805506ae 0x44602087270066 0x2d94094c0df0e19 0x14d408887290b06))))) (q (q (q (q (w 0x4ee02a80410e4e 0x159402081290e4d 0x1c9409d83570e52 0xcc02a83770112) (w 0x1ca2094c0410e4e 0x11f45a041118222 0x15408880410a6a 0x114c08e816e8277)) (q (w 0x546108847d02ca 0x5bc08e84ad08a5 0x208c15c828502a2 0x21744508641009e) (w 0x11f409d82110656 0x1c9c02a85350dca 0x44604481110082 0x1c9c08888af0e19))) (q (q (w 0x86a088c0890082 0x189c05880a70b1e 0x18fc32185ff0f3a 0xa94195885d0c92) (w 0xddc04487250222 0x1c9c39681290e56 0xce01980550082 0x2b9449981851449)) (q (w 0x103c4728aef0162 0x1e5c396851b0936 0x1cc428386870f3a 0x19aa020c28b0066) (w 0x2d8c0da81e9103a 0x2a9c58c84790b1a 0x25a02ac143085e 0xcac027872701e2)))) (q (q (q (w 0x28e450881bf063a 0xa8415488ff1162 0x22639a80030e4a 0x1c9c1be89bd145d) (w 0x44601987310006 0xe44094caf3108d 0x112c27d83551702 0x22408883ef06e6)) (q (w 0x1ad434387c70dca 0x141c3478875149e 0x1cc439a80030e4a 0x13dc1b940898066) (w 0x218c094413b88ea 0x28e45ad831d009e 0x4ec15082a91162 0x50c37283ef01e2))) (q (q (w 0x53c39480410e66 0x21d44458a4f0d6a 0xc39285070d1e 0x442094c0330e62) (w 0x22409487270e82 0x1ca444580410e66 0x141c347887500aa 0x1cc439a80030e4a)) (q (w 0x1c9411b814f0066 0xcc39887350006 0x9945bb820a8007 0x1060a180030dca) (w 0x9e40d6821902d1 0x1ad40ea8a870c46 0x1cb4020817d1586 0x17fc0a180030aa6)))))) (q (q (q (q (q (w 0x140434686270d22 0x5a2020c0330e62 0x9e40d682190312 0x75454386230116) (w 0x16ac2ff832f00be 0x140434686270d22 0x9b41ff836680ab 0x13ec23183728113)) (q (w 0x50c1ff8a9b0112 0x2a6a020c0410006 0x1ad402087d5160e 0xcc398872d00aa) (w 0xe0a180030aa6 0x1060bd8867109d 0xcc398801d00ed 0xc842ef401d8e1a))) (q (q (w 0x100202acb2d09b6 0x1c3400e87250066 0x11ac2bb40038006 0xdc09c401d86e6) (w 0x2a1c35a4077926a 0x1ca45c785568113 0xa8456888b10d6a 0x1b241b6837109e6)) (q (w 0x28bc1c883a107b6 0x100c1958a3306fa 0x1a3c3e488750dca 0x1cc4282868d0c4e) (w 0x211a088c03306a2 0x16c37287290456 0x1c9c27d826909e6 0x16e01987330222)))) (q (q (q (w 0x96c074828d1641 0x4a607882a102f2 0x4dc21581a700ed 0x1e5c2de872d00b6) (w 0x20940ef88070d0e 0x2a1c35a812906e6 0xfbc34686270e1e 0x214434287af0e4e)) (q (w 0x1a442ff87330222 0x1cc4001872b0a0a 0x23f405f405b8066 0x24d422d83050e52) (w 0x8540ae815b08be 0x97c10582050266 0x2bf4412887104b6 0x1e74396870f0a36))) (q (q (w 0x1a143d788070d0e 0x1cc4001872b0a0a 0x1de27d805b0066 0x15cc5af80ef0b0d) (w 0x1dc39a826d07fe 0xc24364853509e6 0x1de019800300b6 0x1ea407782c902e9)) (q (w 0xffc5e283730b0e 0x4a404440bf84da 0x1d3c1b989df0e4e 0x2bf41ed88710c36) (w 0x1cd438782d90a36 0xc243648077017e 0x1ebc313805b0a6a 0x1a1c342868d0f3a))))) (q (q (q (q (w 0xc395872d0a0a 0x1032001c0330e62 0x28c519405b824a 0xcc39880030e4a) (w 0x1f3c39240338e4e 0x5a001c0330006 0xc54024401785a6 0x12629685728067)) (q (w 0x188c045822d00d5 0x17c34885ff0b56 0x1e7a02fc1d50a02 0x1d22035c3e907e2) (w 0x7c03640778166 0x261a00fc18b01a2 0x171c082406d87f6 0x28e48688ee8113))) (q (q (w 0x5a050c3c30141 0xfa4062401787ea 0x3164008200817f 0x3460018847156d) (w 0x2874268831911b1 0x123413d411182d6 0x71411789c6824b 0xcac0e881248253)) (q (w 0x291a09bc29b0e22 0x236c41f829b05ea 0x1c4209dc477085e 0x26c409d815181be) (w 0x4ee00480030166 0x2400180b302a1 0x456052811482a3 0x237c08280251495)))) (q (q (q (w 0x15844d8813b02a2 0x160c23b842f148a 0x1c7a012c40314d6 0x143c02440df81be) (w 0x12613687c307f2 0xdca09dc4b31575 0x1344009856901c2 0xbac27e8b590592)) (q (w 0xebc08281e9069a 0x11dc2178a4506ee 0x143c2b94013804a 0x99427d8365040a) (w 0x10bc5c4804110ce 0x146c3aa40e188ee 0x2ed406f80b310d6 0x134450881bf0126))) (q (q (w 0x3c522837701c2 0xb245de8039004a 0x126421784770806 0x48c0148a47095a) (w 0xc0098299122a 0xd2c00e40258012 0x9b41fc852d0092 0x291418c800b09a2)) (q (w 0xcda01cc477085e 0xe40494049861a 0x11dc2178a450092 0x2cc09b40398806) (w 0x291425a80df047a 0xac0b1844d0932 0x10bc012882f1366 0x4c002800708ee))))))))) (q (q (q (q (q (q (q (q (w 0x122a009c0090006 0x8440a18abd0aca 0x28ec245402588ee 0x26cc42c8b7c8093) (w 0x244bb8007075e 0x10bc23b8013004a 0x291c2558b7c800f 0x12416582c9000e)) (q (w 0x4c23b842f148a 0x1b5c2a64007804a 0x19e43e48125045a 0xe45da832b09be) (w 0xb401489470073 0x12d452389150932 0x940048977148a 0xa621784770026))) (q (q (w 0x216424c81db0071 0x26cc015802f089a 0x143c279834d0052 0x1c2c18b837312ee) (w 0x11c416581490592 0x940098a45096a 0x10bc1d780070012 0xe2c464402988ee)) (q (w 0x143c1b480eb108a 0x12a44bb800b10f2 0x3340b581bf1576 0xa41548a3b11fe) (w 0x4c23b842f148a 0x1e0038009004a 0x2164255819313d9 0x10bc003867d01c2)))) (q (q (q (w 0x1e009800f08ee 0x151c46f88db0209 0x13440b58abb0a82 0x21941d7834505b6) (w 0x11dc004802506ee 0x291400381f9085e 0x1e0098477085e 0x26cc0f4834d14a9)) (q (w 0x4e23b842f075e 0x1a72014c3f9172d 0xb60e888d5018e 0x1d8c38987610a36) (w 0x13a42f5402f86f2 0x8f40e8802d1666 0x2454084811f0006 0xb60048a470932))) (q (q (w 0xb401cc0b30e21 0xc0178a6b0b06 0x65c09680310932 0xb648a8009148e) (w 0xbe2bf83790771 0xbc024c0b30e8d 0xc400184a90016 0x245238197025a)) (q (w 0x82a017c2a9122a 0x994234809389f6 0xb42a98b890082 0x3c23b842f005e) (w 0xb65238915032e 0x384535856306e1 0xbe217847708da 0xb2c38583790091))))) (q (q (q (q (w 0xc4016846d005e 0x291c48a8197025a 0x3c0048003085e 0x24042c1402d88ee) (w 0xa64005402f8336 0x14cc2bf80488017 0xbc427e8abb02da 0x2c082829d069a)) (q (w 0x19dc0ff802f1762 0x2400183af14d6 0xaa4516846f005a 0x2e217847708da) (w 0x1c4c0e8806311cd 0x4cc150800b06f2 0x11dc217846f08da 0x122005c02d050a))) (q (q (w 0x31e1bc802f86ee 0x5ac4ad856111fd 0x10bc2268abb0026 0x4e535800908ee) (w 0x23fa066c8790c99 0x29c409d82cb02d6 0x4c17880cd0afe 0x2c0638a6b0e16)) (q (w 0xc23b842f005a 0x1d82003c0070012 0x94003400b823e 0x50c1088208800f) (w 0x6f447f84e68027 0x84423d85650026 0x11ec1088143152a 0x2e9446b81048027)))) (q (q (q (w 0xb611e873a804b 0x182063c9df02cd 0xa030c1d30e7a 0x9042f140cd8d2a) (w 0x2bbc084889e81bf 0x1c42070c28b0f2e 0x48e34a80b3054e 0x11ba096c3c70569)) (q (w 0x98c286892305ee 0x52c5df880b1702 0x107a09bc4f709f6 0x18b405089db00d6) (w 0xdec53f830b026e 0x1ae1ac80ef078e 0x17e44118b0b06c5 0x1aea050c623065e))) (q (q (w 0x4b4050834700d6 0x1dc11e837b078e 0x4c00381230e2a 0xf1c362812e80d7) (w 0x784107837b113e 0x42411688f480ef 0x784107889f03ee 0x1dc38887150e42)) (q (w 0x20aa03bc20f15ba 0x22a448c825b0cea 0x227c0fb8109045a 0x1dc107800f03c2) (w 0x4c003806b0006 0x784107898c80d7 0x286056871080ef 0x17fc0428bb50ba5)))))) (q (q (q (q (q (w 0x256447b8259039e 0x227c0fb86830d46 0x146c31282430a76 0x1b7c080872100ee) (w 0x1b1c24d80a106f6 0x83c0f089f50e2a 0x1ac29a8013000e 0x21605586c680ef)) (q (w 0x21405586950da1 0xc0358013000e 0x2d4388406b80ee 0x1842d3801e80ef) (w 0xcbc311808b0252 0x220435b85a90bf6 0xde457b82cd0baa 0x6940e880630eaa))) (q (q (w 0x15fc08780b301a2 0xde41c240618006 0x1862bf80610da2 0xe2050c33514dd) (w 0x1c07e800300c2 0x186035811f0026 0x47c030820f0b91 0x2e2c45d406180d6)) (q (w 0x34205ac20f03c2 0x3c03080b5019e 0x47c0bb806b023e 0x22a445d406180d6) (w 0x784107800f1432 0x2d6135891880d7 0x22604481e91225 0x4061fd84c70add)))) (q (q (q (w 0x18c0f784370cb5 0x1d54087c1d10656 0x2ad208fc0b30e92 0x10fc2a683c10202) (w 0x47c2bc852710de 0x3c00380b30e22 0x40610780030026 0x34208fc49913d9)) (q (w 0x1b72068c20f0202 0x1c05586d1021e 0x4c042820f0006 0x344378820f0006) (w 0x29a45d086ca8203 0xd140808579033e 0x4c00380d106ee 0xe4442f8a9281a3))) (q (q (w 0x2cc24d871113d2 0x67c080c7150e3e 0x4c107800301a2 0x18c2e64123800e) (w 0x2cc4a18748825b 0x1c0808123025f 0x34410780030026 0x48e195812c81a3)) (q (w 0x20cc2c580b50b05 0x1c4205ac1e1001e 0x27c36380b50b36 0x1c7c38a81010006) (w 0xd745308ba0813f 0xa05ac377068a 0x1b1c03581018166 0x27c05a8711015a))))) (q (q (q (q (w 0x3440308013000e 0x234087800280d7 0xd142e6409f8eaa 0x2a841958063013e) (w 0x232c1ff8582815b 0x234001410f9066 0x2b4087812f025b 0x43e1a28122815b)) (q (w 0xa056c0ad0e92 0x2b405981239672 0x1ac00380d100c2 0x1c059812c815b) (w 0x21bc3ed40d180d6 0x1b342bc85270cf6 0x2ac09785d70c86 0x27c0018af7086e))) (q (q (w 0x2340e8832b00c6 0x2b41bb80d10e92 0x1ae035800f000e 0xaea046c031113d) (w 0x1e74420409f83da 0x222056c49b0f2e 0xddc1a288cf011a 0x1d1c3fc8b3a8113)) (q (w 0xc9c06c408d8112 0xa2c03e80e10642 0x1d1c046800b0936 0x1c4c3ad87570112) (w 0x1c4c3ab80cd0113 0x3360448100811b 0x18400380130119 0x2ac367408d80d6)))) (q (q (q (w 0x234068c7610de2 0x22400180cd0e8e 0x4c030806b000e 0xa144f287468113) (w 0x74400181af1596 0x1b3c3788048811b 0x1a543b0808d0476 0x1c4c044820f0006)) (q (w 0x4c030806b0eae 0xf5455a4007800e 0x1bac3f140138782 0x1ae2bf851080c3) (w 0x2261a2837706b5 0x2292046c1d50f99 0x73429f88350942 0x3661458710819b))) (q (q (w 0x1c7a070c5790175 0x7442e9412f9582 0x460088222826f 0x4ee1e58b4f0776) (w 0x39a008c0150021 0x126c1674015866a 0x35c037833881cf 0x39a06bc0050686)) (q (w 0xf3c00840e78516 0xfdc3264149877a 0x138c17084b88297 0x16745b6415189ba) (w 0x2ec41ad41578d66 0x57620382d882b7 0x2260a48bb10111 0xfec3cd83131051))))))) (q (q (q (q (q (q (w 0x5960fb800282c7 0x5b624f8b4d0875 0x9e04b802700d1 0x236404780451619) (w 0x9a047c03300e6 0x2672013c033161a 0xc7c19285b1073e 0x28e44bf82b900a6)) (q (w 0xae20b7c28b13a2 0xe4451784050e7e 0x142434788750542 0x5d61a280070e3a) (w 0x18920c4c8151351 0x40442281e50492 0x1c54363871f085e 0x1c440b783a1073e))) (q (q (w 0x1c6415482af02ea 0x21d415086870f8e 0x1c38e85090d1e 0xa5c17789d48203) (w 0x205c03789a90036 0x404519401b81da 0x155a080c0070e3a 0xf4c0bacaf302d6)) (q (w 0x1a3c43a81570dc2 0x64e38f82a10a12 0xbcc31282ab14dd 0x27842f787210256) (w 0xc2c781e504a2 0x3b405880b3014e 0x1f244c7884502ae 0x64c388816f0e2a)))) (q (q (q (w 0x1f1c347887507b6 0x1c6415085090d0e 0x10a41d441958e3e 0xaf422e8557050a) (w 0xd402987b9004e 0x1c440b78715032a 0x1b8438c80ed0326 0x1a442de81010e2e)) (q (w 0x1a1440386870f8e 0x1424347887502ae 0x26a2013c3db0542 0x1c4415b840d0722) (w 0x1a3c3e48027117e 0xa8444c82850a12 0x228c284868f10ea 0xa84284868f10ea))) (q (q (w 0x26e43884027945e 0xe44202839f0572 0x142434788751466 0x9e51782a1004e) (w 0x40622089810225 0xe7c160875d02b9 0x27c415d41578656 0x199c0ab87110e42)) (q (w 0xe7c00387170e32 0x55e38f82dd0e22 0x55c1bb834514cd 0x576406800282af) (w 0x5be38883bf0575 0x29ba0c9c3f51515 0x223a0cac38707fa 0x55c0ca81eb0542))))) (q (q (q (q (w 0x27a41c889e5050a 0xe5441d415782de 0x22ec001416f8a3a 0x21e451b8a6e832f) (w 0xc8c270419987de 0x266c08a419b897e 0x146c439823503ba 0x17fc5c28278822b)) (q (w 0x67e34686270d22 0x38c04a81b115e5 0xaac0de831a834b 0x1d40828af3156a) (w 0x38c06081a500de 0x1cc2ab406f8dda 0x63c50b40c18dda 0x1bc06080db0496))) (q (q (w 0x33c5d780f10dda 0x2e1a037c413082e 0xfbc07440c1866a 0x108a06dc07f01e2) (w 0x36c422806f07de 0x36e0678baf01e2 0x1fc06d809b0181 0x32406b81048137)) (q (w 0xccc20880c10a52 0x33c5d780f1066a 0x20c579409b8136 0x1bb4422806f01d2) (w 0x3c40678baf0846 0x302037c3ef0136 0x1bc1f7841f108a 0x1be06780f1175e)))) (q (q (q (w 0xa04dc24d0005 0x7d400140d78232 0x38e3c7800281b7 0xa08cc20f0005) (w 0x7f4001418f83f6 0x6ae1068002834b 0xa0d6c1e10005 0x49c00141218242)) (q (w 0x4ae0958002824f 0x4c20d7c1ed0429 0x944001413183da 0x6d612780028363) (w 0xa0dfc8c10005 0x227c00141cf9152 0x776418800283a7 0xa0efc9310005))) (q (q (w 0x17bc00141e183ca 0x7ae409800283cb 0xa0fac9ef0005 0x210c00141f7913a) (w 0x7ee224800283f3 0x211a0fec1ed15cd 0x99c001420183da 0x83e2588002841b)) (q (w 0xa10ac1ed16fd 0x394001421b8e6e 0x26004800281cb 0xa0c0c1ed0301) (w 0x23ac00141ed871e 0x1d44003874a8007 0x1a143d786348447 0x284a112c68d0c4e)))))) (q (q (q (q (q (w 0xa443f1422f8f6e 0x126c3ce8b2d11fa 0xdd41a2815a846f 0x37e11980de82b7) (w 0x126c2518b2b10a5 0x9263e78760848b 0x18e41f0424d8ea6 0x104c1b9424f8bca)) (q (w 0x744592425186de 0x146028897c84b3 0x6b412d8b4911a9 0x24d409982070412) (w 0x126c25b851b0cc2 0x7560ea8a6c840f 0x9d40e2823f1785 0x99e0e38b0884c7))) (q (q (w 0x9a62218a8903c9 0x9de359831d14ad 0xdd41a2824706b9 0x14f428e80cc848f) (w 0x1c7c38c812f0ba6 0xd741c883c70d8e 0x1e7434885ff129a 0x91c17d85090d0e)) (q (w 0x84a066c34506ea 0x3343898345004e 0x33405a871c819b 0x84e1958a96816b) (w 0x1c740ab87cf0e25 0x66205ac0b5019a 0x1acc1bc80f301fe 0x12dc2808a870e3a)))) (q (q (q (w 0x1ab431386ab0ffe 0xeac363839f0e26 0xb64354879d1292 0x65a066c0b50e22) (w 0x1c74066822d047a 0xb6435587ff0a06 0x4e40c381ac819b 0x13a412d803f0416)) (q (w 0x157c05181330352 0x124c31389a311de 0x1a342d088070f5e 0x1c6428186910d0a) (w 0x73459f4187896e 0xde409c87130656 0x124c05187fb007e 0x61c38e8719100e))) (q (q (w 0x96c47784e5104a 0x28e25b855f04be 0x65e12d80b302b9 0x61c38e84b70abe) (w 0xe20ccc0b50e22 0x6a60ae8039816a 0x1c741bc84610e25 0x6a438e4247830e)) (q (w 0xfc09c41a9830e 0x4e64a58459007f 0x86c2bf82130e25 0x61c38e871f0166) (w 0x197c09c84e5048e 0x1c6425b81990d56 0x6fa09cc0b50e22 0x77c0ee817b024e))))) (q (q (q (q (w 0x1b8410b80b30232 0x61c38e80b50e22 0x6fc5a98138837f 0x1ac42ff81a904b6) (w 0x336066871f0332 0x13740c5819704e5 0x1c7425b80cd039a 0x189c35885ff030e)) (q (w 0x2d438881990d5a 0xfd42548a6e819b 0x55c07087b307f6 0x1c843708a2f0e3a) (w 0xfb405d4139819a 0x28d205dc6e10af6 0xde420e808114fa 0xcbc247418787da))) (q (q (w 0x1b1c07986b30b3a 0x120c17684230efa 0x13cc28c86870f3a 0x1c7c51a850309e2) (w 0xfb405a87110176 0x115416481870e3a 0x2d445f8710832f 0x106402f86b28353)) (q (w 0x2bac18e80810666 0x5c53781a907da 0x11540c3871d032e 0x107c18e805e8103) (w 0x22a00ac0150d66 0x16741978689003e 0x1acc28186910b56 0x1c740778014803f)))) (q (q (q (w 0x17e197805e802b 0x22e3f188fd0bcd 0xa6412d89710c49 0x13640f082f904e6) (w 0x1c4428f80b30932 0x2b620cbc075016a 0x96c1da85770542 0x6840e484cf04e6)) (q (w 0x65c04541a188aa 0x2d438882dd0e32 0x99428c893c832f 0x5f443884a3039a) (w 0x17fc0d08196837f 0xb2434288070d22 0x1e743468627037e 0x2dac37085030d0e))) (q (q (w 0x1acc03a83ed0642 0x1c7438f81a900be 0x4e438980bb0afa 0x123a0cbc0cd0e42) (w 0x2b1c027857709e6 0x70c12d80950132 0x1a442ff827b0df2 0x1acc03a819716d6)) (q (w 0x5420d841700be 0x1c7428181a907da 0x4e438980810afa 0x5622a80cd0e42) (w 0x9cc226825b103d 0x2b1c0e1818d0322 0x13e04880991206 0x113c229818104d1)))))))) (q (q (q (q (q (w 0xae03488bd0056 0x1145ac84f704a1 0x30a002c02b000a 0x25c25a81730fea) (w 0x1154150803308b2 0x13c427b842904a2 0x46c07c882f08a6 0x120c002804f0057)) (q (w 0x1a1440383ed083e 0x6a431186b301e6 0x2d428186910bfe 0x2ec040857d0e3a) (w 0x64c537404588aa 0x114027c4170666 0x1a442ff86230d66 0x2042be871d0a06))) (q (q (w 0x1a14403802a808b 0x3cc38e80b50a06 0x15f422a8483009e 0x107c241800501ba) (w 0x6a41f680f3009e 0x1154040857d016a 0x1605d8045045a 0x2a1c2d284bb0b25)) (q (w 0x1a343138719003e 0x7e3598bb50a06 0x1141208233000a 0x2042be871d0e3e) (w 0x1c8400a80058176 0x5609c8713019a 0xae296834b017d 0x2d438880b30011)))) (q (q (q (w 0x5600a8717008b 0x1da027ca330e39 0x18245134069816a 0x57411c812480ef) (w 0x1b840be81cd15fe 0x2044c787e28103 0x1c6426d86790f92 0x20605a87110656)) (q (w 0xa1c44782a50505 0x17842f182d50dde 0x14d405a87110e32 0x258c56b409182ae) (w 0x20404881cd0316 0x17ca040c717096e 0xf945818091931e 0x1a3c34687c90c4e))) (q (q (w 0xf7c040871d0a0a 0x2d4388832b07ba 0x176204ac717096e 0x18e427084db0306) (w 0x1c6411483e3064e 0x14043468627096e 0x22fc16b8556812f 0x1acc22c80f10852)) (q (w 0xf6c370832f0566 0x1f1c4e68285100e 0x1a1400a83810d0e 0x2d4388871d0a02) (w 0x2fe0228717096e 0x60c16a82710115 0x156c05f84e109b6 0x1c6404b82c30706))))) (q (q (q (q (w 0x5404a8713096e 0x189c34287af0866 0x1c5c38e85010d1a 0x22e05a8711008a) (w 0x25e14284291775 0x22c4d3895d0642 0x1a3440388750c4e 0x120c28086850d1e)) (q (w 0x1c5c25b80150e3a 0xde4480408b808a 0x33612d82548187 0x37625b880702f2) (w 0x2a1c35980f11555 0x30c53780dd0cde 0x12dc1ed82fb0606 0x28206ec3790e2e))) (q (q (w 0x3c41bf841f01fe 0x18e438983db07c6 0x136c35981830bb2 0xde438c8a8709c2) (w 0x26ac2a640a18e26 0x156c38f85190afe 0x19ec2ff84b715fa 0x201c066866f0f5e)) (q (w 0x3e61bc84b70cde 0x3e454382770141 0x1c4c045837901ba 0x541ed8433012a) (w 0x22e0228717096e 0x3cc2bf812f04e9 0x29ba04ac41f083a 0x25419a83330186)))) (q (q (q (w 0x1c741bc8a870d66 0x17fc3ff86270a02 0x270435886ab0d5a 0x25612e8717096e) (w 0x141434287af1049 0x1f2404840a18e3a 0x209435686af0c4e 0xf7c05081570a6a)) (q (w 0x254389832b07ba 0x12dc1ed80b50e22 0x72453640918e2e 0x124204ac4b704be) (w 0x1c5a050c19b0346 0x12dc05040c3812a 0x189c34287af100e 0x2fc11440a18d1a))) (q (q (w 0x140405082ff064e 0x1c4c38b87190e3a 0x10cc048808b0186 0x1382050c015008a) (w 0x3e40e48a8704ee 0x12dc1ed80a106f2 0x22c06187130e2e 0x5402284330122)) (w 0xe4c1ce87ba8117 0x123 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136904768684084),(2,631418639340742614967586185256),(3,2040039),(4,15504023604),(5,138555176222816),(7,163),(8,14631420108),(9,9335047913376740253780),(10,1031445272221958184),(11,140754603000027),(13,959379980864856197),(14,77078245412923038471012519),(15,415991378993969869154723135528),(17,120960574922885),(18,8117414157133615865990),(19,896308692944429096),(20,1148538314254712989),(21,140202833830045),(22,563005485268828213),(23,1121519467080974389),(24,136903493197957),(25,15436669071),(27,13209129821303330324487),(28,11274723368),(31,32039153918680209994088487),(32,9408857406568056324258),(34,127008962314280),(36,123159530176565),(37,109414159106183),(39,1116985073074929704),(40,544961945942654983),(42,7890798281476144269944055298433100),(43,1333121018260430853),(44,26642366473),(45,7708187255893969360901993266790460),(46,162730472685585),(47,990879889488814097),(48,517285692445210994337682371364176338993196),(52,92362533830685),(53,1139547610493493464),(54,1148554259388268664),(55,9335065927771961303124),(59,14463724590546528354372),(60,614084758006532751171349880952),(61,4422080338314117699579800034803847),(62,486444290798125097),(64,338959456165892806351050775350867122307112),(66,92369446150184),(67,113260906021007),(68,9335174023512961229006),(69,1031445272222228520),(70,436900846270644241),(71,69520577224711166858862737),(72,38085074464505842327265358),(73,14161526950),(74,69825901371439),(75,111229735725180879756722245),(77,103915459944500),(79,92364681420840),(81,124835684944357339685437480),(86,1878069770868719652),(90,14295564328),(93,9408979012007419510824),(96,8302016734450324480084),(98,572025880273846332),(99,96718751519599949393788981),(100,75566055071188231870718099),(101,1126021967331893405),(102,13208868674647953825855),(104,9187487472130198339637),(107,95119098552372),(108,954855486757838888),(109,846777896962129972),(111,1842040974185308206),(112,9408979025201693687970),(113,828757449729155124),(114,1139536611752910900),(115,572025878931538005),(123,3099287206958534279172),(125,16980386005),(126,107),(128,63145551060597169817078419157548335108),(129,15101239453),(130,9798992004),(131,9445746397711977652305),(134,15089675365617135403014),(135,118761550782505),(136,76775607881924838671229073),(137,10773132750418941878276),(138,940927521831035312484584325126),(139,10773348927599370608644),(140,16711622708),(143,1148557009912037485),(144,125905424130100),(145,1507380),(147,125905692565556),(148,14906410433264178602025),(149,125905155432500),(150,125350835552297),(152,1026915284114505781),(155,175930249388061),(157,123709890871453),(164,139103053717710),(165,1008928925903585376),(166,1035923583082487942),(168,911156513711617640744901541932),(170,732948758531360015135107252228),(171,1135044006570106920),(172,544994935318478933),(173,8449622216636043534542),(174,16711663668),(175,1035941177349095608),(177,9445881522746988052687),(178,103366442500148),(179,1819630179841818677),(180,4649056922773817245740),(182,13578406980197492211757),(183,563003286044237884),(184,1477301638351421448),(186,9335052421371461345425),(187,139104932864213),(188,1860056472005165118),(189,102266259734690),(191,14056914439506230026321),(195,9445881520548904444124),(196,1477301638351560774),(199,103366039732276),(201,17114554584),(202,1004424226630074408),(204,14094069146877397024808),(205,14094969866804146077743),(206,17114325164),(207,1697926884883038256),(209,202315508604967),(210,103366442385460),(211,1612464595372122159),(212,11275567144),(213,12416524340),(214,1466420),(215,136351858360373),(216,139100905775156),(218,139100905906228),(226,175930383654953),(231,851275997957562420),(233,16711450676),(234,60479649595409),(238,1139514621251829812),(240,10537295924),(241,1711554783766814797),(242,12617809972),(245,9445872513899069415476),(246,12349390900),(247,1950087778931122184),(248,1000371018179327176932072439861),(249,8486502191784751775904),(250,17114267700),(251,1031425481348718644),(252,12349374516),(253,1153060607123234868),(254,103915594154037),(256,10469679157),(259,828732158813986917),(262,9408623198495906701364),(263,77078356079875578978869300),(265,572017632325910590),(266,860291444220592181),(270,1711436584052031547),(271,1657394487230062640),(272,1071983716048068679),(273,116556286443604),(274,1697926886896295984),(275,1333163350464790569),(277,76473782494107422701142173),(279,572025880273862750),(283,8458074321772828756794144199131180),(287,175924880678941),(290,309517956960900548364993863684),(292,138552760303712),(293,1139514621251829917),(294,138546787385428),(295,38085074460002242498510924),(298,13208868674653322592359),(299,19663593481),(300,1657394488773713961),(304,140204444598497),(305,6490685541978368007296442041704477),(306,140200551743650),(307,1657381293090267177),(318,32988100476936),(320,7261365112529082334672294693421100),(321,27179786246),(324,12839492374438441811996),(327,8302025743848468627616),(329,9408979012007553679517),(330,77380587557302186171629781),(335,130307430326404),(337,196819494387791),(342,140201625632928),(344,126457663250566),(355,1837526928123871308),(358,77380587521266238165753940),(360,9408960997608910422173),(362,37480722248663321169739820),(364,1720444885033345118),(367,99143871148965503038455812),(372,1837528577726980174),(374,1044961022799651021),(382,13209454080476299665487),(386,1720444885033148487),(420,1711436584253612092),(423,572025879065509936),(452,139104932864157),(460,76473782525628771802038429),(472,37480611550193828399554588),(482,12349489215),(484,1148557008637272270),(488,138548935098453),(492,459413896471044102),(498,202317522370657),(519,1711437685778587740),(530,24763965532),(536,15436906723),(542,1603338098971279396),(579,13208697479587527442495),(583,1697979119402876936),(586,180325276221481),(587,1612345298024652847),(608,14093884496543895789647),(615,131407076245678),(630,131407076188334),(636,14899790003),(655,1711436585125773371),(676,202317521985581),(683,999893686149161105),(708,213856219611140),(714,222652312633348),(719,28790497372),(720,3547445),(721,202317387923473),(726,3252501),(729,3252503),(730,12645591728132),(731,3449113),(732,216195324518252552),(733,3514649),(734,3547417),(737,3252517),(740,139104932864184),(741,12349390995),(744,3449129),(745,175930249445405),(747,3547433),(750,1783483730447679532),(752,1819512527466643500),(753,1842030525603495980),(754,1769972933713313868),(756,1387177408666705956),(758,262474420308376188456381071364),(760,279249567927812104),(767,3547457),(771,3318085),(773,3318087),(776,3023177),(778,162730942472230),(781,1697925787183595597),(784,3318109),(785,21475328017),(786,756685010740740136),(787,3481969),(788,4686036001307006304304),(802,4686036001304657494064),(805,563009333223563293),(808,1878069770869022805),(820,1657385142790660173),(832,8120664112),(837,1117012568181407864),(842,68726255165481),(865,1032519071120181582840877195332),(874,1603340847884836949),(883,1441220604396478505),(884,1148519071996018850),(888,139104932765853),(892,8120680508),(895,68726255427601),(898,140204713033953),(901,16040788175),(909,175926021685293),(913,8120680465),(935,1819524075560099884),(948,202316515500080),(952,1035947775090065607),(953,17114833121),(960,140204712927422),(966,626473226892776360600414953525),(968,14094285350999820329070),(971,3416421),(972,4058770140507771895876),(973,1148536666329833670),(974,3416445),(976,4021845121114304888878),(978,7342632901535245418628),(979,1720444884832018494),(981,18790662161),(982,68725986926652),(983,3383679),(984,4686036004056188289104),(985,1148557009912430812),(988,18790801415),(989,4649056940368151035980),(990,1148557009912299708),(991,4686036005155297280085),(992,210562987049040),(993,17114267814),(994,17114267826),(995,3416405),(996,3514721),(997,1333121018059104264),(999,1843413),(1000,1148557008368713906),(1001,140202431127709),(1008,66526963794000),(1009,32039854985043497118449708),(1013,228704928890960),(1014,17114554566),(1015,77380587498732848208527522),(1016,1139529467276443805),(1017,1697972514615590953),(1019,3416373),(1023,3449209),(1025,2629753),(1026,8120680496),(1027,3383655),(1032,13135667103081949831245),(1036,9335169523762027266236),(1037,21475328041),(1040,180324604715016),(1041,3449161),(1042,210015244632123),(1044,1153061709319880926),(1049,140754200207544),(1050,208915598639163),(1051,1040455223477944527),(1052,140204444549345),(1054,4612235510914415722556),(1058,16980336797),(1069,572025878931578972),(1070,23623114844),(1072,1711436585125765173),(1074,140754200363221),(1078,15101313237),(1080,208915598884909),(1081,1711436586065240109),(1082,3514697),(1089,140204511707358),(1092,180324605132841),(1094,208915598770235),(1096,118761551667379),(1099,123315045764145496264917068),(1100,180326417088520),(1105,180326417088580),(1106,32039854985043497118474284),(1109,14094924862144289497182),(1110,53332488536072),(1114,122060287819955),(1116,162730942472197),(1123,9445881522747927412910),(1125,16711925973),(1129,18790817814),(1130,1711436586065690677),(1134,23624130657),(1135,137454121820307),(1136,14295474323),(1137,139652204838965),(1138,1711436586065633340),(1140,8302025743848468701344),(1142,1661854653530554376),(1149,17114800353),(1152,15101288664),(1156,140202833805522),(1165,891803995416363143),(1166,572025880273715260),(1167,1148557009912447198),(1168,1035944471051493460),(1170,1031446924510216389),(1171,24763727889),(1172,140202833805510),(1175,208924121587765),(1179,127008492945615),(1181,1657394489109307440),(1183,9335178530961348853917),(1188,1711437685778513980),(1191,4686036001304657494057),(1194,1612358492500041798),(1202,140202833756358),(1204,21476384809),(1206,8120352776),(1207,1603340847884836932),(1213,91817341485097),(1215,1531277205727518788),(1217,136354408792184),(1221,111230621286068629181153360),(1223,193520556744781),(1227,1585335794821406800),(1229,1711437685778587708),(1231,4686022490508124471376),(1235,180326282944580),(1236,14765695172),(1238,14094897809208564785231),(1239,175930384293947),(1243,8412697201091874013390),(1244,14765695045),(1249,9408979025202230313134),(1250,1711436586065559597),(1252,14899912902),(1253,8117526712485455462408),(1255,9335169515514481582200),(1260,77380587633858430155210914),(1262,563017030878871612),(1263,14942434715138039472204),(1267,122609774608468),(1268,16711909589),(1270,1148557009912430780),(1276,1148557009912316094),(1279,1585335794821480477),(1280,9408965508355497230498),(1283,25568968752),(1285,131407076245695),(1286,9445881522747927675086),(1289,1720444885033402462),(1290,8117490733720645378193),(1293,6493974569610130817159),(1295,1585447395251576900),(1297,68727597301805),(1299,12102532341912451006532),(1301,53332622671913),(1303,8120967262),(1304,1139547610023657656),(1305,8120967260),(1308,1477236208819552264),(1310,1035946675645505670),(1313,495449291499372592),(1316,14497259718),(1319,22012264465),(1321,572025880273862718),(1325,180326148710470),(1326,812186593374775202268337193009),(1328,14497235151),(1329,307041169708493863709275947036),(1330,16711950546),(1331,118761551708365),(1334,60479649595440),(1335,981897982156013608),(1338,122060287893639),(1341,122059885240455),(1342,16846143704),(1347,24696963089),(1352,202317522141225),(1353,1711436585126035509),(1357,17114218662),(1361,126457663250599),(1362,14161526968),(1366,14899937427),(1372,1153058409375604949),(1379,16040902799),(1383,9445872513899338105005),(1385,14228357173),(1387,202317522280496),(1391,1720497661725851751),(1393,19864559654),(1394,1697926886695206991),(1400,123151745458229),(1401,9335043388883439165585),(1404,127008492896391),(1406,1720444885033345086),(1407,12819202210),(1408,13208868674647953825830),(1409,4612176960270029504558),(1410,1139532216055480348),(1414,126457864577158),(1416,8120680495),(1421,122060287705254),(1422,14094753694022032130095),(1427,1842030525804879918),(1428,136349911810133),(1429,1319612968828518444),(1430,1711436585126027349),(1431,68727597342768),(1433,162730942472228),(1438,1121522215793655977),(1439,495449291633590320),(1443,136349106503689),(1445,3023169),(1448,202317387915312),(1450,140204511453359),(1454,202318663221295),(1455,9408965503957450866848),(1456,11946811558),(1459,1616862092127354942),(1464,495455339148984400),(1465,1153061709319626942),(1466,131404391710895),(1472,15503605935),(1476,1148545463832322223),(1481,16845881510),(1484,115465624213971494951698470),(1485,224857241894961),(1493,8120606761),(1495,1139534415614607388),(1496,1031444175731146949),(1497,14832050273),(1500,24696938593),(1501,111229735725244657940938832),(1506,140754602934462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2750554 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7c0ab839f009d 0x13a050c0b50e22 0x22c39080a101c2 0x244370801507b6) (w 0x1c4404580150e32 0x25c4d34091816a 0x201c43a86270546 0x1404342868f0d1a)) (q (w 0x1b8407084830e3a 0x1c84022871707b6 0xc7c00a83070116 0x1f8438e40978122) (w 0x25c38f8157073e 0x2d43888091063e 0xbfc2418bba8123 0x10a4346862709fe))) (q (q (w 0xc1c342880708b2 0x21d44d382850606 0x1c5c00a85010d1e 0x15f40c34097808a) (w 0x1c4c0458721008a 0x3cc50a40a18122 0x20d40d4801f000a 0xd241168383138a)) (q (w 0x1f1c0f1824f0702 0x5438c80970f3a 0x24438980bb0e3e 0x1404343808b0e42) (w 0x11438b80a10e3a 0x952002c0b50e22 0x125c1404015900e 0x1464266856e803f)))) (q (q (q (w 0x73c48e853d0e42 0x2f12045c6e1045a 0x294a048c127033a 0x25e3a785e10986) (w 0xa0a050c34d06e5 0x25c0508625006a 0x244390851b138a 0x1c6404581e50256)) (q (w 0x1a1c3ce883507d6 0x1c7402287170a02 0xf2c1dd8a6f013e 0x2d438883cd0e3e) (w 0xd600284150722 0x79409581e10c49 0x105401a82ab0116 0x1404343879d07d6))) (q (q (w 0xeec537809f0e3a 0x1c441e6871f0796 0x141c881a9016a 0x14642668a00806b) (w 0x26c48e853d0e42 0x4ac0f2822d039e 0x27c3708aad0c4a 0x2d438880050722)) (q (w 0x1e7401a8a750e3a 0x1c741f585010d0e 0x1c7c1e583bb14de 0xd600281a9079a) (w 0x4640ae81f715fd 0x2d4388809f0dc2 0x1201ac1a9006a 0x55c38e80459766))))) (q (q (q (q (w 0x22e01a87130a6a 0x11601a80450e25 0x126425a842509b5 0x11438e89ed123e) (w 0x6c453783fb0656 0x141c883c107aa 0x22c38f80350e26 0xb241ff8a0c808b)) (q (w 0x2d4003801707ae 0x1c7c01a80050af2 0xe4402780450116 0x5e01a8713000a) (w 0x6f426d824b023d 0x1c744fc891f096a 0x190c3ff86270a02 0xfec19588dd0c82))) (q (q (w 0x1b1c1e083d514de 0x14370801700d2 0x22c38f80350e26 0x209404a8080802f) (w 0x1c5c0cc84b707ba 0x1ffc280871d000e 0x11631e86410f5e 0xf5453782fb081a)) (q (w 0x10cc045871f0782 0x1c4c19580050722 0x13e00b8721006a 0x212034c37d06e1) (w 0x9c45a404f809e 0x29d4312812b031e 0x6c41be81e1032a 0xd4389871d009e)))) (q (q (q (w 0xf041ea8a6f016a 0x22c38f80050352 0x1ebc1ef80a2804f 0x10cc42e863d008a) (w 0x5c39080050722 0x1c4c01380070e2e 0x5b43f14005806a 0x20941ee83df0cd2)) (q (w 0x1ebc0518627034e 0x18f432185ff100e 0x1c5421587190c92 0x1c7a00bc4b7000a) (w 0x1c541c883cd081e 0x5ac5794027800a 0x1b841f78174806b 0x21d406c8a4f0d66))) (q (q (w 0x1a1c3ce80270d1e 0x1438a80b50a12 0x2d745728236804f 0x126c28d8871111a) (w 0x1a3431386870f3a 0x2cc0108112808b 0x13e34387970882 0x3644bf80270e25)) (q (w 0x11438f86870f8e 0x1c4400287150a12 0x2c42040c719016a 0x13a042c7a104be) (w 0x189c0428b5d1656 0x28e2042c5090d1a 0x10a412b846d0542 0x1a1c3cb8439009e)))))) (q (q (q (q (q (w 0x1da027c68f10ea 0x13c24e84d30bca 0x9743d384b50e2e 0x1c640428523104a) (w 0x1a3c43a86850f5e 0x1c5405a87110a12 0xcac1d84077800a 0x127c0e6815909c6)) (q (w 0x216284868d0c4e 0x1dc0138a1f0e25 0x3640678081010a 0x1f2443a84ff090a) (w 0x1424022871f0d1e 0x2d438880050e2a 0x237438940278e32 0x2cc0d8893f0a9e))) (q (q (w 0x126424d871f0a4e 0x1c44284868f0f92 0x1c840028715016a 0x12d402a4045804e) (w 0x21c4080804f0b82 0x3cc107871f03c6 0x121438c8a4f0d66 0x1a3c43a879d09fe)) (q (w 0x9c390868d0c4e 0xe4427286d50e2e 0x1f1c21c802102b2 0x1e5c06c80450882) (w 0x2d438885090d0e 0x8601c80050e2a 0x194438f81b103c9 0x42401c80210e26)))) (q (q (q (w 0x1a1c3cb80450882 0x2d406c87110a12 0x1faa010c0050e2a 0x9e3de86c30722) (w 0x5e31f8797002d 0x1e5c06d81090879 0x156c1b686a90a1e 0x1d3c27984f50a32)) (q (w 0xf6c4ef85510a9e 0x5c42e840b0722 0x1e6424c849d093e 0x6c40138721096e) (w 0x36438c832b02ae 0x1c38a87170856 0x1c44010871d000a 0xde40014017816a))) (q (q (w 0x1c24080170e26 0xe4010871d000a 0x7f42a640058352 0x4a200bc527118e) (w 0x2d82010c0af0b2a 0x1ebc5cc4027828e 0xfa01cc4b7100e 0x1c2c50540458392)) (q (w 0x13e003837904c2 0x2cfa02ac03d0b69 0x1de25b81d10656 0x16a040c32f0b45) (w 0x1a1c3ce86910bfe 0x1202dc68f0f92 0x2cf400240858242 0x2461fe814a8117))))) (q (q (q (q (w 0x9ec12e81cb0bc5 0x2560e28b2704ea 0x2bf204bc2e305a9 0x1ebc4308873003e) (w 0x19c4337879d100e 0x1ec426d83a3072a 0xcac28d849b0856 0xaa4008401f896e)) (q (w 0xfd41fd80108137 0x4e1e98012813f 0xd82050c34902dd 0x242051c0ab160a) (w 0x1c4e1409187de 0x960768024816b 0x2c7205dc4890489 0xcc404640bf8a36))) (q (q (w 0x30e2508a5c811b 0xda06cc1831149 0x76400240378856 0x35e06b800481b7) (w 0x1206ec47d0009 0x84400240f988f2 0x4060eb800481ff 0x12033c0670009)) (q (w 0x6ac002406580ca 0x46e09e80048227 0x1208fc13f0009 0x50c0024121828a) (w 0x47608e8004824b 0x12093c1410009 0x53c0a6400582c2 0x4ae0a781da8253)))) (q (q (q (w 0x6ba097c14f0901 0xd2402d4139829e 0x103417f86870f3a 0x26202dc68f0f92) (w 0x1c603880db00ce 0xf7c202819b0fc5 0x1d4204cc51b0746 0x4f616489cf0046)) (q (w 0x4fe35f8b471041 0x4203fc07f0251 0x29840af4141876e 0x1c6a0a1c3451492) (w 0xffc46541458472 0x29220a5c75f028f 0x42c0a8414d947a 0x2b4325851f0a3a))) (q (q (w 0x1e740e8849b11ca 0x206c2fd86270bee 0x4cc58040ad8486 0x1ebc455879107b6) (w 0x2922085c4b7100e 0xc40e9414f8f4a 0xf6c5b389548063 0x54652488cb0542)) (q (w 0x4a20a6c3450299 0x7a42e58205036e 0x82408d817a82af 0x566374826503ce) (w 0x12dc403848702f1 0x21604281f882bb 0x12842f4810d058d 0x19450d410d9606))))))) (q (q (q (q (q (q (w 0x41406d807302bf 0x1ce07688e10aae 0x1a615889c900d1 0x36e1ae8a670281) (w 0x113203fc08300fd 0x6920a0c4ab023a 0x9b45af40d781ae 0x12c034416187fe)) (q (w 0x220c1b884fb0626 0x149c1ff826d06da 0x13fc2c384ff06fa 0x44c09381ec80d3) (w 0x44c0da80d682db 0x46c0ee816481af 0x6b406b819d0406 0x9b45e2416f8226))) (q (q (w 0x1a6034817387fe 0x7d20bacb9b058d 0x2a1c35c41798226 0xab4014801082f7) (w 0x5f61f682928053 0x1c141e6830d0845 0x6061f6857b0792 0x25920c1c0b302f1)) (q (w 0x2d7c07484f30066 0x44c042418787da 0x96c0788186810b 0x1a442ff86230d6e) (w 0x1a442ff82750a06 0x1c8c35b41878a06 0x1e040c0825b01e6 0x8f411d87530d9a)))) (q (q (q (w 0x1a40c18179030e 0x5e62c3817280d3 0x2cb45a8806109c5 0x60629381ea80c3) (w 0x5040ce80930081 0x49407c8b89085e 0x24e42280108083 0x44c092826d0405)) (q (w 0x19448d4141835a 0x1a2090c2af0242 0x60e05981418282 0x1d4c034800f0081) (w 0x12d411041878306 0x62e3348a5b1022 0x18c415f80a500b1 0x62c53183b30606))) (q (q (w 0x28cc0558a2f0702 0x1d243a68069024a 0x1f2443a86870f2e 0x142434686270d1e) (w 0x61c0c187470656 0x63629a8178830f 0x61e0c3819189fe 0x30403841958ee6)) (q (w 0x155c01581e9020a 0x3cc136820b0242 0x188c05586b70d9a 0x8f428086910bfe) (w 0x4940c3800f07da 0x60c0ca875300d2 0x4040e0402b8282 0x132408f826f0106))))) (q (q (q (q (w 0x9ac5ba8a0080d3 0x13b427c407182d6 0x1c603882050aee 0x1fc043408389ea) (w 0x58415680e91726 0x6ec094408784da 0x30602585770416 0x4a208fc0ef010d)) (q (w 0xffc44141418372 0xac0e88ad7096a 0x1f0c27d801c82c3 0x60200ec7c509ea) (w 0xec2da41818af6 0x2b8c03180bd013a 0x1a442de80b10bae 0x3020c1c02b0a12))) (q (q (w 0x61e484892909e6 0x1d1a08fc3ed023d 0x189c3a9852702c2 0x6340c185090d1a) (w 0x7408f416189fe 0x13fc09c86e704b6 0x1d4c2e986cd07da 0xac0e881610ee6)) (q (w 0x89c13c401d8306 0x74400e81ad0273 0x142434885ff0bae 0x11c0a0401d8056) (w 0x17fc120881a8057 0x8d410e40478d22 0x5860e58a228283 0x2d541258a7b0049)))) (q (q (q (w 0x60e1e98527068a 0x19603280670209 0xa8418981490311 0x21d41a283731106) (w 0x7429385090d1e 0x19e1ff84ff02f2 0x2d7c25a80ed02f5 0x2ac367826d1106)) (q (w 0x149c284868d0c4e 0x13fc0bc800f02de 0x16a033c3ff00ce 0x1f2412189ff074e) (w 0x1d40af405b8d1e 0x6e00d8011020a 0x19e03387cf0039 0x1d600780830409))) (q (q (w 0x622012c24b0049 0x20e1a283730542 0x82c15781e90209 0x26a20afc12506e6) (w 0x1be41168819053e 0xd1427f815f04b6 0x740a480670082 0x1f4c008416f801e)) (q (w 0x5bc0bdc9a9052e 0x16220c4c01d0292 0x14c1d9862f014a 0x28bc247818b0702) (w 0x624368832b10ba 0xd44055816f0032 0x1a1c3cb8125068a 0x189c34787c910ea)))))) (q (q (q (q (q (w 0x19c02085090d1a 0x32200cc00f003a 0xabc1cc8105095e 0x57c1b9826b04ca) (w 0x3c0a48527068a 0x6405586cf02f6 0x5e400e80670292 0xaa41b9401989fe)) (q (w 0x19c1a281910032 0x6600e87cf003a 0x106092811303d9 0xd141ba883701b5) (w 0x19c00c80408193 0x10608981228033 0xdca012caf90049 0x19e2ab80ed011e))) (q (q (w 0x22e404e87b90b69 0x16f40e880bd0c2a 0x18c28486910bae 0x661ff8019011f) (w 0x31a06dcbb11351 0x57e49083e505ce 0x1eec3c582fb0125 0x28bc4c789970726)) (q (w 0x643aa832b10ba 0x189c5dc868f0f92 0x452049c5090d1a 0x21cc04c848f00a6) (w 0xd2c42287530a36 0x1a1c3ce86910b42 0x1a3431386850f5e 0x28bc1c083db0656)))) (q (q (q (w 0x142434787c910ba 0x17fc0af40998166 0x217434686270d22 0x28bc284868f0f92) (w 0x26400889370166 0x13fc1be8a2f07b6 0x1a343138bb90806 0x24e56980930a12)) (q (w 0x28bc063801911c5 0x1a442ff809305ba 0x142434686271772 0x1c4257806c8127) (w 0x82409280b51032 0x3c0ac816b0a4e 0x1c6007815904a6 0x199435889ad05f9))) (q (q (w 0xcb44e540998c92 0x2a1a05ac6bf168e 0x1cc35f813f0c22 0x220c1b984b50542) (w 0x4f41ff8527068a 0xbec3a887d30022 0x33c29a8a63001e 0x202063c0b30ef6)) (q (w 0x440c186bf124e 0xb9c007806d0fa6 0x1e2406382dd05ca 0x12040c0b30ea2) (w 0x237c3e881ff00ca 0x11fc21881590262 0x1e340e184a9095e 0x3c293827504f2))))) (q (q (q (q (w 0xe640d98004818f 0xa8424c8109009a 0x3c451896f087a 0x1414280a2800b) (w 0x1f44032810503fe 0x1dac23f843111be 0x1c406d87750a4e 0xb2409e80c704b6)) (q (w 0x163a883450806 0x1403681830021 0x18fc3cb86490bfe 0xcac20586411046) (w 0x160078751016a 0xd141ff80690049 0x1e2405a8005001e 0x2041bf83810ea2))) (q (q (w 0x1afa002c0b30722 0x7541ed81c300ce 0x1dd425b821314da 0x17fc0b34025801e) (w 0x298c1d980990c42 0xa844118a5a809b 0x260c26d83730ce6 0x12dc02682dd05ce)) (q (w 0xd143bd80cf0eea 0xdca032c32b0ea2 0x48405a40678136 0x4f4531810507be) (w 0x33c29a839105ba 0x19a034c7510ef6 0x211447080691306 0x1d441a2853500ca)))) (q (q (q (w 0x289a032c0050166 0x208c0b3860b1372 0x267c32486410bfe 0xb141ee85210816) (w 0x1dec1c8832b00ca 0x1600280b30ea2 0x3c3aa89e701c1 0xf74290899e80cb)) (q (w 0x112026c32b009a 0x20945368039028a 0x19ec2ff866f0f5e 0xdca022c32b09b6) (w 0x19e12d80ff154a 0x208c52d82a1008a 0x2dc426d83db0ce6 0xcac3a6804d05ce))) (q (q (w 0x248411180cf0a6a 0x14003839100ca 0x1600286f10166 0x11600280ab0db1) (w 0x27c00b84af0429 0x1ecc07087bd0af2 0x2b4a00bc00f000e 0xe4402289e9000a)) (q (w 0x116011868a800b 0x8c35f81210209 0x8e1ed8983011a 0x32c15480450209) (w 0x2e4c011837315f2 0x8e09288e1068a 0x10bc08e80f90899 0x277424c849b0ed6)))))))) (q (q (q (q (q (q (q (w 0x3c011825b15fe 0x9741ef81748047 0x1dd40128629133e 0x5cc3c4851b0046) (w 0xd1411e877b0656 0xe5436c85870ea2 0x1e1c1cf83a70746 0x8e00284030722)) (q (w 0x279a012c39113d1 0x9b403a4045873e 0x1d54022800701fe 0x1160118025073e) (w 0x1d2407f80dd0a25 0x1142a9801f0b06 0xe7c3a682230806 0x7e0028023004a))) (q (q (w 0x9400f80b30ea5 0x432002c0050046 0x1da401e81a3014a 0x189c44c861509c6) (w 0x17ec3fb88230ba2 0x206c51585f70bf2 0x8f40e8832b04fa 0x8e3bd801f80c6)) (q (w 0x8c4f4874d003d 0xe44002839f072a 0x8e1fe8924803f 0x185a012c1ef0c91) (w 0x26a4142849503de 0xe4403181d10656 0x2cc3a84045800a 0x88a022c045009b)))) (q (q (q (w 0x1141c889e90166 0x2943dc802080d3 0x17fc2de85d70c2a 0x1d3403282590cf6) (w 0x27a43a989e903a2 0x11400f80050722 0x2922002c0b300d2 0x4bc14a80890622)) (q (w 0x7e1bb800710ca 0x862bf80230ead 0x24845488b4b0129 0x5f435b8755065e) (w 0x1d1c1bc857f059a 0x3c00389e90e9a 0x1d1c07f85c88047 0xa2431b802313d2))) (q (q (w 0x33c00283910a6a 0x1160a587628047 0x96c077828f03e5 0x8f4003894f07de) (w 0x13c2b9406986f2 0x13e2be83ed14fa 0x1a61bc80690eaa 0x107c1b881271619)) (q (w 0xfbc07f80ef1636 0x1a4036c379000e 0x2c4f482230e8e 0x8e00283910046) (w 0x1a606e80ff0a2d 0x8a01ac00f0069 0x25a2011c00515e2 0x29f433d854d0bfe))))) (q (q (q (q (w 0x1c620e831d1522 0x55a03ac3890045 0x21a006c007001a 0x1434176408187fe) (w 0x23a455187711636 0x2994480837109ee 0xde420f8421000e 0x54337408787de)) (q (w 0x12dc4a78a9104b6 0x8f400380870eca 0xfbc1bc841f063a 0x54043876e802b) (w 0xde416880ef0d2a 0x1403a800b0722 0xe44011806d0046 0x24841f78070802b))) (q (q (w 0x15fc00b8755000e 0x172407f837913d2 0x5e00589e90e8e 0x96c40383ef04a9) (w 0x1d541a785f51242 0x1c47d81d11036 0x1d22011c379047a 0x1d5407f808b040e)) (q (w 0x1d1c1bc802311f6 0x5e4f480170446 0x2c34025802713b1 0xdb41b884f309f6) (w 0xde400383ef083a 0x5a011c00f0afe 0x5400283910402 0x5e3e78750802b)))) (q (q (q (w 0x2cc00a80050ebe 0xc7c3e084c0800b 0xf9c1f5815a802b 0x1b619487e2804f) (w 0x6c080824b0fdd 0x211401a855707fa 0x6e00780ed07a6 0xa4039813d0b0d)) (q (w 0x9b41ff80ed02e6 0x22b2014c00f06a2 0xd602980bd007a 0x16d401487ab0d7d) (w 0xd42ca81670f12 0x2ac36c80af014a 0x217432485ff0b7a 0x134002877b0ebe))) (q (q (w 0x18c012885c8053 0x1d7c014802583a2 0xac1054029800a 0xae019837309f6) (w 0x772019c00f039d 0x3c57f4035801e 0x136007820c807b 0x155a038c00f0455)) (q (w 0x3c0a74073801e 0xa40598016801f 0xa601580e8802f 0xae1ae81630291) (w 0xa8401f80670071 0x2094455815d07b6 0x73440387af01fe 0xcac521863d0392)))))) (q (q (q (q (q (w 0x1d2c3a6892110ba 0x5c1bb8007000a 0xde41bb80490166 0x5c1bb88e3002e) (w 0x8f428d883c8073 0x234a01fc7530656 0x192415285bd0b6a 0x294031885d115a)) (q (w 0x19e003874b015e 0x99c0e3813511d9 0xddc059806680eb 0x1401c8379005e) (w 0x8b44c5402f802e 0x96c4148275096a 0x17fc3138b7307f6 0x19432486430026))) (q (q (w 0xcac2a9857910ba 0xa8c06c827a8027 0x1eb441e80a109ca 0x201c0a0823d1526) (w 0x18fc31e85ff0f3a 0x1c3a5885d0c92 0x1d4c19580b30e9a 0x2b4c05980130073)) (q (w 0xbc00b8377000a 0x5c1bc83770092 0x1ddc42d8764805f 0x1fc2032c0070ef2) (w 0x1c05586d3068a 0x21e06e851080cf 0x1d2c033858300ca 0x19620180070166)))) (q (q (q (w 0xd144f48a611609 0x2174085863c80cf 0x2ac07f80670eaa 0x1400b802f00ca) (w 0x3fc41940658166 0x1dba01fc03f00cf 0xfa016c78b005a 0x100c2c1802d0166)) (q (w 0x140328583010e 0xb6201802f002e 0x4a015c3450055 0x15e40158ad30166) (w 0xb40178017000a 0x228c150879a8027 0x5c0178068807f 0x26dc142803e80cb))) (q (q (w 0x2174320882306be 0xe201fc193068a 0x14032803f0166 0x4c016802f002e) (w 0x50a009c005004a 0x3fc003815104b6 0x5dc3ab87590ec6 0xaa012c00700d2)) (q (w 0x122012c0250af2 0x4c01280ff1462 0x1ec2012c017005e 0x126c20784b702fe) (w 0xb63e787588057 0xe63e7858300cd 0xe401fc147002d 0x1d2a01cc017004a))))) (q (q (q (q (w 0x1963bc876501ce 0x332033c0b30e95 0x1ebc16c8afd07b6 0x252425b8697100e) (w 0x1a4032823d11c6 0xbc002800b000e 0xe400b8013004a 0x940278048804b)) (q (w 0x4c01780170072 0x7c010835e804b 0x7e21983451196 0x53402588910121) (w 0x191412d8a491196 0x1d643b181d1047a 0x7e00f800b000e 0xfac01383c30021))) (q (q (w 0xbc3e7801e8023 0x7e01280170026 0x1d8c3ab802b01a1 0x7c3e780070eb2) (w 0x1600b8013000a 0x2cc0558baf0045 0x4c0028049002e 0x2b4c0778028803f)) (q (w 0x8f44a7825b07de 0x2c471800700ce 0x940098049003e 0xfc002c005002e) (w 0x1402780130092 0x952002c017005e 0x12dc40387af15be 0x5e3e787568027)))) (q (q (q (w 0x11ba00fc07f01d1 0x86217812501f2 0x52011c13b00f1 0x20c049401587be) (w 0xe44284868f10ea 0x28cc0028a2f07b6 0x238400d4025800a 0xf4c02981708037)) (q (w 0x2bc05287470b2a 0x1b3c34788750166 0x9e00285010156 0x6e35c801b0091) (w 0x2ac3678027065e 0xf6c0888072804f 0x1d5c076822f0042 0x266c0e186b909aa))) (q (q (w 0x8f45978623018a 0x1d6c0b380270ec2 0x1614343879d0ec6 0x17fc05586cf09fe) (w 0x9400285010d22 0x6a010c0250eb2 0x1a3431384b7150e 0x1405586cf0a02)) (q (w 0x186c05983ac8037 0x252428d82d90692 0x188400d8761047a 0x17fc3ad80ab02ce) (w 0x1ebc343879d0d22 0x12dc00285010d0a 0x943b180210b0a 0x28ba00dc00509fe))))))) (q (q (q (q (q (q (w 0x8619585070fe6 0x640028bab0035 0x3ec126401b800a 0x9600d83510806) (w 0x3bc037805f0d6d 0x1d4c00286cd175e 0x9400d80ab0166 0xc141748a12804b)) (q (w 0x181c06184d50bc6 0x2cbc4d780bf123a 0x17fc11e81f111aa 0x21d434287af0d22) (w 0x1e7428d88730d1e 0x2cc00285010d0e 0x6c3e788e3004a 0x1e740128535125e))) (q (q (w 0x6400285010d0e 0x643bc4005800a 0x2f402a82bc8037 0x9e00c878a804b) (w 0xb7a015c0190ec5 0x165402c82a5006e 0x16f42f085dd0c0e 0x21d434288070d22)) (q (w 0xb7a017c5010d1e 0x17142c4860700a6 0xfbc01440378b82 0xe600c876e8053) (w 0x1b7201fc03d0415 0x743aa40498032 0x13e1d188968097 0x102016c02d0e95)))) (q (q (q (w 0xcac517819f03a2 0x92400280270a12 0x1060028084804f 0x142c281fb0d9d) (w 0x1041a2802080a7 0x14e07d80528043 0x27401782311035 0x2f40e280a90eb2)) (q (w 0xd4411f800901f6 0x1a442de85ff00c6 0x13fc02980050a12 0x10401080fd0032) (w 0x3ec015402f804e 0x860138021005e 0xddc034810f0015 0x3a013c0210f0e))) (q (q (w 0x6b408c8031001a 0x3e07d875e801b 0xe9406985ff04c5 0xf7c1ee8a430cf6) (w 0x74403b84b704b2 0x243ba402b8656 0x16140fd86d90056 0x14201877b0aa6)) (q (w 0x17541c8859e8057 0x4242228b3306c2 0x3041b9402f83a2 0x63c1168a2b07b6) (w 0x1f44072819d005e 0x142938345035a 0x9c01587890012 0x3c00280410042))))) (q (q (q (q (w 0x32007c0270042 0x14020800f06ee 0x3e06f804e801b 0xdd443689010021) (w 0x2dc00080b88023 0x177404e85ad0b66 0x5840e289af12da 0x142434885ff01fa)) (q (w 0xd44000c00500c6 0x2742f64021819e 0x25b430a88b90466 0x6c0e880471036) (w 0x17fc2eb80630042 0x2400685090d22 0x8600280fd0082 0x552013c0010091))) (q (q (w 0x16d43dc82a5006e 0x9c02d80a9005a 0x16f403180bd013a 0x1a3c43a86910bae) (w 0x10cc01080050a0e 0x104004800d06a2 0x3c5214021800a 0x146c25b8629002a)) (q (w 0x5cc3c4400f8656 0xcac2c38075001e 0x1dec006853503a2 0x243ba804100c6) (w 0x1401080110ebe 0x3e0818044801b 0x14008c1190245 0x14008800c802b)))) (q (q (q (w 0x4600280e2801b 0x63a010c00502c9 0x140d64027800a 0xb600281168057) (w 0xca017c0050245 0x1401a4031800a 0xd600281e08067 0x4b201bc00501ed)) (q (w 0x140264045800a 0x13600280e48093 0xa004c0050011 0x1408c4003800a) (w 0x14e00280ba809f 0x35a02ac0050225 0x140b64059800a 0x16002818080b7))) (q (q (w 0x87a02fc00b0f0d 0x12c3a840658642 0x7e078801e8097 0x138449d8549012d) (w 0x189c40d81c5104a 0x1a1434685ff0f5e 0x1040e884330d22 0x1d440258509096e)) (q (w 0x54004800d0e96 0x17fc09b800080cf 0x1d4402585030d22 0x54033800d0082) (w 0x4cc026803e80cf 0x104031802b0be2 0x17fc2eb813880d3 0x1be01585030d22)))))) (q (q (q (q (q (w 0x4a039c08f0081 0x1dc12d866f0aaa 0x1d7c1be806915ae 0x1043c381d1001a) (w 0x240398775096e 0xa40778b28801b 0x1e1c006806904b6 0x744033800900e6)) (q (w 0x4cc105400d8082 0x1a04015818502a6 0x17fc13c825b0bae 0x1040e885030d22) (w 0x5a409a86148027 0x9e410c80130053 0x140c34885ff0bae 0x3f4004801b0d02))) (q (q (w 0x4e006804103a2 0x1ea034c0d500e1 0x1a407a804d0256 0x133c02182c9061a) (w 0x6ec3f680eb0252 0x20444180c1158e 0xac1368a9b07fe 0x1e2429380410012)) (q (w 0x10e0098787001a 0x9ac0ce8033159d 0x149c021857b0f02 0x3400987870f12) (w 0x7440288282801b 0x17742f085c3005a 0x17fc4d781c50162 0x10cc282869102c2)))) (q (q (q (w 0x4e020806701fa 0x206c40282330051 0x17fc2eb816103a2 0x4c00d85030d22) (w 0x3407e80410012 0x90450389c48027 0x104004801e8037 0xf7c1ee806c803f)) (q (w 0xe7c3df8a430036 0x2a1a00dc51b0ebe 0x1afc02e85d70cf6 0x4cc00d83ef003e) (w 0x96c12f825d0416 0xac0e884b7069e 0x3403380fd0082 0x6e00480130eea))) (q (q (w 0x3400d818d0f11 0x17435f400d8026 0x9b454d8133003e 0xac13c85f90ba2) (w 0x341f6804103a2 0x7e009801b0f12 0x5cc040841b030d 0x341f6801f04b6)) (q (w 0xac009801b0f12 0x2600a80410012 0x1bc006c055005d 0x4c022875e8027) (w 0x4e004800d03a2 0x81408280110079 0x16c02a802b006a 0x6e01583c48023))))) (q (q (q (q (w 0x4a00fc0ff005d 0x1540104015802a 0x441e840218056 0x46c0194029849a) (w 0xac02c8021007e 0xa2c05380248043 0x1d42016c0b100c6 0x4bc001402f9652)) (q (w 0x100c01080288067 0x25ec1054029802a 0xa40e8827904b6 0x92014c8030056) (w 0x2c405385bb10ea 0x18c30a828b0baa 0x1f3c10587510266 0x840e8827904b6))) (q (q (w 0xa402f876b0056 0x8600480150806 0x2222012c0fb0029 0x1d4414587b907b2) (w 0x96004876b004a 0x17b43e780a70ea1 0x1f2c01284b7104a 0x15c031861500ca)) (q (w 0x16dc313800d03a2 0x17ec3d788230ba2 0x17c01085f50bf2 0x5420180290ed6) (w 0x2cca010c00901fa 0x1d2403080b100a6 0x175c00a8403002e 0x189c3ce87c70d22)))) (q (q (q (w 0x2428186870d1a 0x5c11b8000802f 0x90c11985ff038a 0x1a043488687008e) (w 0x340e88503044a 0x1b62000c02101fa 0x6c4ee82430022 0x1dac24d851b00aa)) (q (w 0x3bc08340118012 0x1d44017807d01ce 0x126c00887cf07de 0x14d42c080010ed6) (w 0x2400a85530042 0xc097801e8003 0x54000800706f2 0xc401140018012))) (q (q (w 0x407787890092 0x15f40978ab88007 0x460068009000e 0x4242fe8969004d) (w 0x74405e85b90b76 0xe43b54017801a 0x1e1a00dc0010012 0x2b43ba401f81f6)) (q (w 0x8608186d90192 0x8e00080fb0f15 0x660118019003d 0x185402b803b006d) (w 0x17fc2eb8017026e 0xac0e885010d22 0x12c00c801b00c6 0x84000800d002a))))))))) (q (q (q (w 0x12c00a801b0032 0x1aa00bc001001a 0x2e201800b06f2 0x1de400780ad0db9) (w 0x13fc20180110ede 0x4003812f0016 0x1d52005c009001a 0x1c09780151072)) (q (w 0x4004800d002e 0x2e00b80150016 0x21d4016400f86a2 0x1424348868f0b7a) (w 0x2c006876f0f12 0xa008c0090002 0x9b408f82ad1702 0xac37f86bf01e6))) (q (q (w 0x4c201800500be 0x34008801d0ed6 0xe004800f0016 0xc008801d1651) (w 0x1d8a001c00f0016 0x4004800d008a 0x41bc80328003 0x240068003000e)) (q (w 0xac02787c48003 0x10006 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h107 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u75 := (R u107 (R u91 (R u79 Z557 79) 91) 107)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2750554 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1372 91),(R u79 Z2428 79),Z3620⟩,⟨Z333,(R u101 (R u65 Z1703 65) 101),(R (R Z2696 u100 100) u120 120),Z3837⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1961 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4011⟩,⟨(R u21 Z1078 21),(R u37 Z2278 37),(R (R Z3312 u96 96) u120 120),Z4159⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u85 Z1475 85),Z2484,Z3668⟩,⟨(R (R Z455 u74 74) u75 75),Z1765,(R u56 Z2767 56),Z3878⟩,⟨Z924,(R u56 (R u36 Z2017 36) 56),(R u57 Z3117 57),Z4033⟩,⟨Z1129,Z2342,Z3339,Z1129⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1515 32),(R (R Z2567 u52 52) u58 58),Z3760⟩,⟨(R u79 Z645 79),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2823,Z3916⟩,⟨(R u91 Z970 91),(R u57 Z2083 57),Z3186,Z4098⟩,⟨Z1180,Z2365,Z3488,Z1180⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1579 u15 15) u27 27),(R Z2620 u59 59),Z3789⟩,⟨(R u79 Z753 79),(R u37 Z1907 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3982⟩,⟨Z1038,(R (R Z2168 u74 74) u122 122),Z3239,Z4139⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z2403 u43 43),Z3524,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3644⟩,⟨(R Z378 u16 16),(R u36 Z1724 36),(R u37 (R u21 Z2710 21) 37),Z3860⟩,⟨Z883,(R u101 Z1985 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4015⟩,⟨(R u21 Z1084 21),(R u101 Z2310 101),Z3317,Z4166⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1493 85),Z2488,Z3710⟩,⟨(R u12 (R u10 Z470 10) 12),(R u107 Z1808 107),Z2796,Z3882⟩,⟨Z928,(R u56 Z2025 56),(R u121 Z3137 121),Z4042⟩,⟨(R u21 Z1140 21),Z2346,Z3397,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1533,Z2586,Z3764⟩,⟨Z651,(R u101 Z1889 101),Z2850,Z3944⟩,⟨(R u91 Z980 91),(R u121 Z2100 121),(R Z3205 u122 122),Z4116⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2369,Z3501,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u91 (R u79 Z1596 79) 91),Z2636,Z3817⟩,⟨(R u79 (R Z775 u75 75) 79),(R u37 Z1915 37),(R u57 Z2925 57),Z3992⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u107 Z2201 107),Z3251,Z4143⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u79 Z2412 79),Z3564,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1429 91),Z2466,Z3654⟩,⟨Z401,Z1729,(R u101 (R u85 Z2736 85) 101),Z3864⟩,⟨Z899,(R u101 Z1995 101),(R (R Z3099 u122 122) u123 123),Z4023⟩,⟨(R u85 Z1106 85),Z2329,Z3322,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1503 32),Z2537,Z3745⟩,⟨(R u12 (R u10 Z474 10) 12),(R Z1814 u100 100),(R Z2802 u120 120),Z3886⟩,⟨Z934,(R u56 Z2031 56),(R u121 Z3150 121),Z4047⟩,⟨(R u85 Z1157 85),Z2353,Z3424,(R u85 Z1157 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1545,(R Z2592 u122 122),Z3776⟩,⟨(R u10 Z688 10),(R u101 Z1894 101),(R Z2856 u120 120),Z3953⟩,⟨Z990,Z2117,(R Z3210 u122 122),Z4121⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2373,Z3510,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z285,(R u32 Z1608 32),(R Z2644 u123 123),Z3827⟩,⟨(R u79 Z812 79),(R u101 Z1937 101),(R u121 Z2939 121),Z4000⟩,⟨(R u85 Z1065 85),(R (R u107 (R Z2221 u75 75) 107) u123 123),(R Z3259 u123 123),Z4148⟩,⟨(R (R Z1310 u28 28) u58 58),(R u79 Z2417 79),Z3610,(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1449 21),Z2479,Z3661⟩,⟨Z405,Z1757,Z2753,Z3874⟩,⟨Z920,(R u101 Z2000 101),Z3105,Z4028⟩,⟨(R u85 Z1110 85),Z2335,Z3328,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1511 32),(R (R Z2562 u52 52) u58 58),Z3752⟩,⟨(R (R (R Z538 u15 15) u27 27) u43 43),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u56 Z2812 56),Z3909⟩,⟨(R Z957 u27 27),(R (R Z2060 u100 100) u120 120),(R (R Z3179 u58 58) u64 64),Z4086⟩,⟨(R u85 Z1167 85),Z2358,Z3436,(R u85 Z1167 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R Z1550 u96 96),(R (R Z2615 u52 52) u59 59),Z3783⟩,⟨(R Z720 u74 74),(R u101 Z1901 101),(R u56 Z2875 56),Z3958⟩,⟨(R (R Z1015 u28 28) u52 52),Z2154,(R (R Z3232 u59 59) u64 64),Z4134⟩,⟨Z1220,Z2380,Z3517,Z1220⟩⟩,⟨⟨Z293,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2677,Z3831⟩,⟨(R u21 (R u1 Z836 1) 21),Z1957,(R u121 Z2943 121),Z4004⟩,⟨(R u85 Z1073 85),(R u107 Z2255 107),Z3291,Z4153⟩,⟨(R (R Z1338 u74 74) u122 122),(R u79 Z2424 79),Z3616,(R (R Z1338 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R u91 Z1389 91) u123 123),Z2435,Z3632⟩,⟨(R u79 Z334 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2698 u100 100) u120 120),Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4012⟩,⟨(R u21 Z1080 21),(R u37 Z2290 37),(R (R Z3314 u96 96) u120 120),Z4160⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R u85 Z1481 85),Z2485,Z3670⟩,⟨(R u12 (R u10 Z460 10) 12),(R u36 Z1771 36),(R u56 Z2768 56),Z3879⟩,⟨Z925,(R u56 Z2019 56),(R u57 Z3118 57),Z4037⟩,⟨(R u21 Z1130 21),Z2343,Z3341,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1516 32),Z2574,Z3761⟩,⟨(R u79 Z647 79),(R u37 Z1875 37),Z2824,Z3941⟩,⟨(R u91 Z971 91),(R (R Z2086 u33 33) u43 43),Z3192,Z4100⟩,⟨Z1182,Z2366,Z3491,Z1182⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u91 (R u79 Z1591 79) 91),Z2626,Z3791⟩,⟨(R u79 Z764 79),(R u37 Z1908 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3983⟩,⟨Z1039,(R (R Z2169 u74 74) u122 122),Z3245,Z4140⟩,⟨(R u121 Z1268 121),(R (R Z2404 u15 15) u43 43),Z3525,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3649⟩,⟨(R Z379 u16 16),(R u36 Z1726 36),(R u37 (R u21 Z2716 21) 37),Z3861⟩,⟨Z896,(R u101 Z1986 101),Z3095,Z4016⟩,⟨(R u21 Z1085 21),(R u101 Z2311 101),Z3318,Z4167⟩⟩,⟨⟨(R u65 Z65 65),Z1496,(R u57 Z2490 57),Z3713⟩,⟨(R u12 (R u10 Z471 10) 12),(R u107 Z1809 107),Z2797,Z3883⟩,⟨Z929,(R u56 (R u36 Z2028 36) 56),(R u121 Z3138 121),Z4043⟩,⟨(R u21 Z1142 21),Z2348,Z3399,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1536,(R Z2588 u122 122),Z3765⟩,⟨(R u79 Z657 79),(R u101 Z1890 101),Z2851,Z3948⟩,⟨(R u91 Z982 91),(R u121 (R u107 Z2102 107) 121),(R Z3206 u122 122),Z4117⟩,⟨(R u32 Z1193 32),Z2370,Z3506,(R u32 Z1193 32)⟩⟩,⟨⟨Z247,(R u91 Z1597 91),Z2639,Z3818⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 Z1932 101),(R u57 Z2926 57),Z3995⟩,⟨(R u85 Z1060 85),(R (R u107 Z2217 107) u123 123),Z3252,Z4145⟩,⟨(R u121 Z1280 121),(R u107 Z2413 107),Z3568,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1435,Z2467,Z3656⟩,⟨Z402,(R Z1737 u33 33),(R u101 (R u85 Z2742 85) 101),Z3866⟩,⟨Z904,(R u101 Z1996 101),(R (R Z3100 u122 122) u123 123),Z4025⟩,⟨(R u85 Z1107 85),Z2330,Z3323,(R u85 Z1107 85)⟩⟩,⟨⟨(R Z87 u74 74),(R u32 Z1504 32),Z2541,Z3746⟩,⟨(R u12 (R u10 Z475 10) 12),(R u36 Z1819 36),(R Z2803 u120 120),Z3900⟩,⟨Z936,Z2046,Z3155,Z4048⟩,⟨(R u85 Z1158 85),Z2354,Z3425,(R u85 Z1158 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1546,(R Z2593 u122 122),Z3778⟩,⟨(R u10 Z690 10),(R u101 Z1895 101),(R u56 Z2862 56),Z3954⟩,⟨(R (R Z1011 u28 28) u52 52),(R u10 Z2135 10),Z3211,Z4122⟩,⟨(R u56 Z1201 56),Z2374,Z3512,(R u56 Z1201 56)⟩⟩,⟨⟨Z287,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2645 u123 123),Z3828⟩,⟨Z818,(R u101 Z1938 101),(R u121 Z2940 121),Z4001⟩,⟨(R u85 Z1066 85),(R (R u107 (R Z2222 u75 75) 107) u123 123),(R Z3260 u123 123),Z4149⟩,⟨Z1316,(R u79 Z2418 79),Z3613,Z1316⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u21 Z1452 21),Z2480,Z3663⟩,⟨Z406,Z1758,(R u56 Z2764 56),Z3875⟩,⟨Z921,Z2009,(R u57 Z3106 57),Z4029⟩,⟨(R u85 Z1111 85),Z2339,Z3331,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1512 32),(R (R Z2563 u52 52) u58 58),Z3756⟩,⟨(R u12 (R u10 Z567 10) 12),(R (R u36 Z1840 36) u44 44),(R u56 Z2813 56),Z3910⟩,⟨(R Z962 u27 27),Z2064,(R (R Z3180 u58 58) u64 64),Z4088⟩,⟨(R u85 Z1168 85),Z2359,Z3437,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1553,(R (R Z2616 u52 52) u59 59),Z3784⟩,⟨Z721,(R u101 (R Z1904 u69 69) 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3959⟩,⟨Z1017,(R Z2164 u122 122),(R (R Z3233 u59 59) u64 64),Z4135⟩,⟨(R (R Z1230 u96 96) u120 120),Z2382,Z3519,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2682,Z3832⟩,⟨(R u21 (R u1 Z842 1) 21),Z1958,(R u121 Z2944 121),Z4006⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2261,Z3293,Z4156⟩,⟨(R (R Z1339 u74 74) u122 122),(R u107 Z2425 107),Z3617,(R (R Z1339 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u91 (R Z1390 u75 75) 91) u123 123),Z2437,Z3635⟩,⟨(R u79 Z335 79),Z1712,(R (R Z2699 u100 100) u120 120),Z3858⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1970 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4013⟩,⟨(R u21 Z1081 21),Z2299,(R (R Z3315 u96 96) u120 120),Z4161⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1488 85),Z2486,Z3701⟩,⟨(R u12 (R u10 Z462 10) 12),(R u36 Z1775 36),Z2770,Z3880⟩,⟨Z926,(R u36 Z2022 36),(R u57 Z3124 57),Z4039⟩,⟨(R u21 Z1131 21),Z2344,Z3372,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1525,Z2577,Z3762⟩,⟨(R u79 Z648 79),(R u37 Z1879 37),Z2832,Z3942⟩,⟨Z972,(R u121 (R u107 Z2093 107) 121),Z3193,Z4102⟩,⟨(R u32 Z1187 32),Z2367,Z3495,(R u32 Z1187 32)⟩⟩,⟨⟨Z173,(R u91 Z1592 91),Z2627,Z3792⟩,⟨(R u79 (R Z772 u75 75) 79),(R u37 Z1910 37),(R u57 Z2923 57),Z3984⟩,⟨Z1041,(R u107 Z2197 107),Z3246,Z4141⟩,⟨(R u121 Z1271 121),(R (R Z2408 u15 15) u43 43),Z3557,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1422 91),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3651⟩,⟨Z382,(R u36 Z1727 36),(R u37 (R u21 Z2719 21) 37),Z3862⟩,⟨Z897,(R u101 Z1987 101),Z3096,Z4017⟩,⟨(R u85 Z1103 85),(R u101 Z2322 101),Z3319,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z67 65),Z1500,(R Z2511 u33 33),Z3735⟩,⟨(R u12 (R u10 Z472 10) 12),Z1810,Z2798,Z3884⟩,⟨Z930,(R u36 Z2029 36),(R u121 Z3143 121),Z4044⟩,⟨(R u21 Z1144 21),Z2351,Z3415,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z139 u75 75),Z1543,(R Z2589 u122 122),Z3774⟩,⟨(R u79 Z660 79),(R u101 Z1891 101),Z2852,Z3950⟩,⟨Z985,(R u121 (R u107 Z2106 107) 121),(R Z3207 u122 122),Z4118⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2371,Z3508,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R Z272 u5 5),(R u91 (R u79 Z1598 79) 91),(R Z2641 u123 123),Z3823⟩,⟨(R u79 Z805 79),(R u101 Z1934 101),(R u57 Z2927 57),Z3996⟩,⟨(R u85 Z1062 85),(R (R u107 (R Z2219 u75 75) 107) u123 123),Z3257,Z4146⟩,⟨Z1288,(R u107 Z2414 107),Z3570,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1446 u76 76) u96 96),Z2473,Z3658⟩,⟨Z403,Z1755,(R u101 (R u85 Z2745 85) 101),Z3868⟩,⟨Z906,(R u101 Z1997 101),(R (R Z3101 u122 122) u123 123),Z4026⟩,⟨(R u85 Z1108 85),Z2332,Z3325,(R u85 Z1108 85)⟩⟩,⟨⟨Z88,Z1507,Z2547,Z3747⟩,⟨(R u10 Z478 10),(R u36 Z1822 36),Z2806,Z3901⟩,⟨Z943,Z2052,Z3158,Z4049⟩,⟨(R u85 Z1159 85),Z2355,Z3427,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1547 u96 96),Z2594,Z3780⟩,⟨Z701,(R u101 Z1896 101),(R u56 Z2863 56),Z3955⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z3227,Z4123⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2375,Z3514,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z288,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2646 u123 123),Z3829⟩,⟨(R (R Z829 u76 76) u96 96),(R u101 Z1939 101),(R u121 Z2941 121),Z4002⟩,⟨(R u85 Z1068 85),(R u107 Z2250 107),(R Z3262 u123 123),Z4151⟩,⟨(R Z1336 u122 122),(R u107 Z2420 107),Z3614,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1456 21),Z2482,Z3665⟩,⟨(R u10 (R u1 Z408 1) 10),(R Z1760 u100 100),(R u56 Z2765 56),Z3876⟩,⟨Z922,Z2011,(R u57 Z3111 57),Z4031⟩,⟨(R u85 Z1112 85),Z2340,Z3333,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1513 32),(R (R Z2565 u52 52) u58 58),Z3758⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2814 56),Z3912⟩,⟨(R u91 Z967 91),(R u57 Z2070 57),(R (R Z3181 u58 58) u64 64),Z4090⟩,⟨(R u85 Z1170 85),Z2361,Z3439,(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1557 32),(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨(R Z723 u74 74),Z1905,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3960⟩,⟨Z1024,(R (R Z2166 u74 74) u122 122),(R (R Z3234 u59 59) u64 64),Z4136⟩,⟨(R u57 Z1242 57),Z2385,Z3521,(R u57 Z1242 57)⟩⟩,⟨⟨Z300,(R u101 (R u65 Z1692 65) 101),Z2688,Z3833⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1959 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4007⟩,⟨Z1076,(R (R Z2275 u76 76) u100 100),Z3296,Z4157⟩,⟨(R (R Z1340 u74 74) u122 122),(R u107 (R u79 Z2426 79) 107),Z3618,(R (R Z1340 u74 74) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R (R Z2456 u44 44) u64 64),Z3639⟩,⟨(R Z349 u69 69),(R u36 Z1723 36),Z2700,Z3859⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1972 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4014⟩,⟨(R u21 Z1083 21),(R u101 Z2304 101),(R (R Z3316 u96 96) u120 120),Z4165⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1490 85),Z2487,Z3708⟩,⟨(R u12 (R u10 Z463 10) 12),(R (R Z1791 u33 33) u43 43),Z2778,Z3881⟩,⟨Z927,(R u56 (R u36 Z2023 36) 56),(R u121 Z3132 121),Z4041⟩,⟨(R u21 Z1133 21),Z2345,Z3378,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1532,Z2579,Z3763⟩,⟨Z650,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2849,Z3943⟩,⟨(R u91 Z979 91),(R u121 Z2096 121),Z3198,Z4115⟩,⟨(R u56 Z1189 56),Z2368,Z3496,(R u56 Z1189 56)⟩⟩,⟨⟨Z179,(R u79 Z1595 79),Z2630,Z3816⟩,⟨(R u79 (R Z773 u75 75) 79),(R u37 Z1913 37),(R u57 Z2924 57),Z3990⟩,⟨(R u21 Z1044 21),(R u107 Z2198 107),Z3247,Z4142⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u107 Z2409 107),Z3560,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1424 91),Z2464,Z3653⟩,⟨Z400,(R u36 Z1728 36),(R u37 (R u21 Z2720 21) 37),Z3863⟩,⟨Z898,(R u101 Z1988 101),Z3097,Z4021⟩,⟨(R u85 Z1104 85),Z2325,Z3321,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u32 Z1501 32),(R u121 Z2516 121),Z3742⟩,⟨(R u12 (R u10 Z473 10) 12),(R u107 Z1811 107),Z2799,Z3885⟩,⟨Z932,(R u56 (R u36 Z2030 36) 56),(R u121 Z3144 121),Z4045⟩,⟨(R u85 Z1156 85),Z2352,Z3417,(R u85 Z1156 85)⟩⟩,⟨⟨Z141,Z1544,(R Z2591 u122 122),Z3775⟩,⟨Z671,(R u101 Z1892 101),(R Z2855 u120 120),Z3952⟩,⟨Z989,(R u121 Z2109 121),(R Z3209 u122 122),Z4119⟩,⟨(R u32 Z1199 32),Z2372,Z3509,(R u32 Z1199 32)⟩⟩,⟨⟨Z284,(R u79 Z1599 79),(R Z2642 u123 123),Z3826⟩,⟨(R u79 Z807 79),(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩,⟨(R u85 Z1064 85),(R (R u107 (R Z2220 u75 75) 107) u123 123),(R Z3258 u123 123),Z4147⟩,⟨(R u10 Z1305 10),(R u107 (R u79 Z2415 79) 107),Z3604,(R u10 Z1305 10)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1447,Z2478,Z3660⟩,⟨Z404,Z1756,(R u101 (R u85 Z2746 85) 101),Z3873⟩,⟨Z908,(R u101 Z1998 101),(R (R Z3102 u122 122) u123 123),Z4027⟩,⟨(R u85 Z1109 85),Z2333,Z3327,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1510,Z2560,Z3749⟩,⟨(R u10 Z484 10),(R u36 Z1831 36),(R u56 Z2811 56),Z3907⟩,⟨Z946,(R (R Z2058 u100 100) u120 120),Z3178,Z4082⟩,⟨(R u85 Z1166 85),Z2356,Z3434,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z155 12),(R Z1548 u96 96),Z2613,Z3782⟩,⟨(R Z719 u74 74),(R u101 Z1898 101),(R u56 Z2869 56),Z3956⟩,⟨(R (R Z1014 u28 28) u52 52),Z2145,Z3231,Z4133⟩,⟨Z1214,Z2377,Z3515,Z1214⟩⟩,⟨⟨Z290,(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2675,Z3830⟩,⟨Z830,(R u101 Z1941 101),(R u121 Z2942 121),Z4003⟩,⟨(R u85 Z1069 85),(R u107 Z2252 107),(R Z3263 u123 123),Z4152⟩,⟨(R (R Z1337 u74 74) u122 122),(R u107 (R u79 Z2421 79) 107),Z3615,(R (R Z1337 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R u21 Z1458 21),Z2483,Z3666⟩,⟨(R u10 (R u1 Z414 1) 10),(R Z1761 u100 100),(R u56 Z2766 56),Z3877⟩,⟨Z923,(R u36 Z2016 36),(R u57 Z3112 57),Z4032⟩,⟨Z1128,Z2341,Z3337,Z1128⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1514 32),(R Z2566 u58 58),Z3759⟩,⟨(R (R Z639 u5 5) u15 15),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u56 Z2815 56),Z3915⟩,⟨Z969,(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64),Z4093⟩,⟨(R u85 Z1171 85),Z2362,Z3447,(R u85 Z1171 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u32 Z1562 32),(R (R Z2619 u52 52) u59 59),Z3787⟩,⟨(R u79 Z752 79),(R u37 Z1906 37),(R (R u56 Z2883 56) u64 64),Z3981⟩,⟨Z1037,(R (R Z2167 u74 74) u122 122),(R (R Z3236 u59 59) u64 64),Z4138⟩,⟨(R Z1256 u27 27),Z2390,Z3522,(R Z1256 u27 27)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 (R u65 Z1698 65) 101),(R (R Z2694 u100 100) u120 120),Z3835⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1960 37),Z3052,Z4008⟩,⟨(R u21 Z1077 21),Z2276,Z3302,Z4158⟩,⟨(R u91 Z1369 91),(R u107 (R u79 Z2427 79) 107),Z3619,(R u91 Z1369 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

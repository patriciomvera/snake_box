import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s2595794 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 12839492374438441861196) (lf 3309861)) (node (lf 92918464454789) (lf 8254906427) (lf 8121032807) (lf 117657408552976)) (node (lf 14429642887) (lf 7047012421) (lf 9445818464107210014928) (lf 1597524)) (node (lf 127004935774343) (lf 62128917192721) (lf 9445872513900345131228) (lf 127004935774343))) (node (node (lf 873787397950718084) (lf 97318390276241) (lf 17114603727) (lf 3244349)) (node (lf 44533509529617) (lf 1548469) (lf 1117024664621465768) (lf 126454038577176)) (node (lf 155037179789339) (lf 1925327) (lf 2007219) (lf 17046683732)) (node (lf 128104984289445) (lf 12470404365078758055954) (lf 17249067261) (lf 128104984289445))) (node (node (lf 1543577607) (lf 837768498751226002) (lf 53332488618016) (lf 3293515)) (node (lf 12013707411) (lf 2089151) (lf 139104396091565) (lf 15033720928)) (node (lf 158331889188880) (lf 15906480325) (lf 17114800375) (lf 136354877866086)) (node (lf 1433763) (lf 5839044630) (lf 9482770506747171700960) (lf 1433763))) (node (node (lf 22541666164743) (lf 4161060886) (lf 495453140528414758) (lf 3211631)) (node (lf 12147925139) (lf 1459212463857246212) (lf 132507192058063) (lf 126455112319016)) (node (lf 11611218085) (lf 13893165199) (lf 8255135803) (lf 11611218085)) (node (lf 15906218125) (lf 549489738181656602) (lf 3211543) (lf 15906218125)))) (node (node (node (lf 286727) (lf 1450033) (lf 16980353243) (lf 3227943)) (node (lf 11611021453) (lf 12550824091) (lf 66528037642281) (lf 131951059927056)) (node (lf 13745439023113) (lf 57179973926980) (lf 9445818464106941382832) (lf 1925315)) (node (lf 26940786663461) (lf 132506252353741) (lf 9335178535360133824700) (lf 26940786663461))) (node (node (lf 4630585349) (lf 16174686377) (lf 1794263) (lf 3211583)) (node (lf 792713258540826760) (lf 2072765) (lf 2056427) (lf 138548666662936)) (node (lf 14698373275) (lf 1679437) (lf 2056419) (lf 131955757547606)) (node (lf 8560081976655523119240) (lf 51132995625029) (lf 17249067249) (lf 8560081976655523119240))) (node (node (lf 4764917767) (lf 32988906012692) (lf 194620404031522) (lf 3227987)) (node (lf 1220629) (lf 1564849) (lf 9298240007368015970476) (lf 16107044899)) (node (lf 319523) (lf 1695823) (lf 17114783959) (lf 16644923512)) (node (lf 1417261) (lf 136904298930391) (lf 3227907) (lf 1417261))) (node (node (lf 1140924421) (lf 12148088985) (lf 127008828350631) (lf 3342703)) (node (lf 810731505810817156) (lf 6912860231) (lf 140203773452463) (lf 138549740404776)) (node (lf 12148056197) (lf 1712209) (lf 16980598971) (lf 12148056197)) (node (lf 4228259887) (lf 1794203) (lf 3195163) (lf 4228259887)))) (node (node (node (lf 1204357) (lf 62125695672361) (lf 16980353229) (lf 3195179)) (node (lf 11745239183) (lf 68723570860085) (lf 16712016103) (lf 10200834072)) (node (lf 13745371906056) (lf 57179973910536) (lf 1007667) (lf 17047249022)) (node (lf 468396903785332744) (lf 1080987069898670284) (lf 69827176546366) (lf 468396903785332744))) (node (node (lf 10000343173) (lf 434227) (lf 2089175) (lf 3350935)) (node (lf 936845489248239752) (lf 1564735) (lf 62129722466349) (lf 12080021539)) (node (lf 120958896783508) (lf 6241755205) (lf 1728691) (lf 126458870415456)) (node (lf 385059) (lf 50583239802900) (lf 17249050873) (lf 385059))) (node (node (lf 11208351879) (lf 12148056213) (lf 1062977070576468132) (lf 3318163)) (node (lf 29138736029701) (lf 1614019) (lf 62129856897071) (lf 16912449571)) (node (lf 1368227) (lf 5302181903) (lf 16712016089) (lf 138554572243056)) (node (lf 4094009381) (lf 136354476007638) (lf 3326211) (lf 4094009381))) (node (node (lf 22541666230281) (lf 2039961) (lf 8781695141208057757862) (lf 3309947)) (node (lf 1677910023) (lf 6912794631) (lf 1974385) (lf 117659824472116)) (node (lf 56628003282983) (lf 53331750412305) (lf 2072701) (lf 56628003282983)) (node (lf 7449468967) (lf 53332555817045) (lf 3211553) (lf 7449468967)))) (node (node (node (lf 1335431) (lf 97318524493969) (lf 1843419) (lf 3326251)) (node (lf 13892968591) (lf 12685107381) (lf 136904835915945) (lf 13087473688)) (node (lf 14563877001) (lf 1679555) (lf 67076786634802) (lf 1925204)) (node (lf 11342766245) (lf 6107603027) (lf 17114816751) (lf 11342766245))) (node (node (lf 11074183301) (lf 417811) (lf 53332555735073) (lf 3162443)) (node (lf 3422740499) (lf 1564859) (lf 16980517101) (lf 1335380)) (node (lf 12819062927) (lf 14027432133) (lf 16712114357) (lf 138553498501216)) (node (lf 1433773) (lf 47834326425623) (lf 141303956250849) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 4228177943) (lf 1892455) (lf 3178861)) (node (lf 10182836929063844724740) (lf 1613893) (lf 69826438291503) (lf 13087604776)) (node (lf 29140078370853) (lf 1712335) (lf 8389615707) (lf 139654889193596)) (node (lf 12684992677) (lf 1794139) (lf 3178773) (lf 12684992677))) (node (node (lf 79790579942186610048679940) (lf 4228358203) (lf 1908841) (lf 92368640737296)) (node (lf 5838659591) (lf 127008023044231) (lf 508967238012370992) (lf 131953475846196)) (node (lf 6912598055) (lf 62128917192781) (lf 68727664902204) (lf 6912598055)) (node (lf 11879702695) (lf 68725987057749) (lf 3326241) (lf 11879702695))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 12839492372788973043788) (lf 3326245)) (node (lf 756688309476966532) (lf 4501284810151336230938) (lf 66527500754985) (lf 123154966773776)) (node (lf 963853893275631750) (lf 4765294601) (lf 9445818464107210014896) (lf 14362894422)) (node (lf 127005338427527) (lf 101553901350691461298487312) (lf 9445872513900345131196) (lf 127005338427527))) (node (node (lf 1089541) (lf 11879686289) (lf 1843407) (lf 3309885)) (node (lf 2951695242168969052172) (lf 16980091061) (lf 1941739) (lf 15771828248)) (node (lf 1269907) (lf 1794243) (lf 2056439) (lf 123159664394326)) (node (lf 11342749833) (lf 14698602707) (lf 141304358969569) (lf 11342749833))) (node (node (lf 2617319431) (lf 1482805) (lf 15101305049) (lf 3342667)) (node (lf 12013756563) (lf 17114325179) (lf 16980484301) (lf 15435874339)) (node (lf 158336117121048) (lf 13758931085) (lf 16712130791) (lf 138553901154406)) (node (lf 1532079) (lf 14564384979) (lf 3162371) (lf 1532079))) (node (node (lf 1677795335) (lf 1482921) (lf 468430992672604198) (lf 3244399)) (node (lf 10268876933) (lf 112163408068740) (lf 132507192058031) (lf 15771959336)) (node (lf 12148088997) (lf 1958095) (lf 13946306041455445753914) (lf 12148088997)) (node (lf 8707709976289488437388) (lf 1810651) (lf 3227927) (lf 8707709976289488437388)))) (node (node (node (lf 286739) (lf 26941189333009) (lf 139103322218701) (lf 3309863)) (node (lf 13758505101) (lf 16845856923) (lf 7584161833) (lf 136349106503696)) (node (lf 18143619768329) (lf 43985163288584) (lf 9445818463007429755056) (lf 16107724912)) (node (lf 22542605918217) (lf 123709085556881) (lf 9445872510601273245884) (lf 22542605918217))) (node (node (lf 2483200005) (lf 132503030800529) (lf 2089179) (lf 3244351)) (node (lf 936828446616682632) (lf 12685058221) (lf 1941613) (lf 139648178307096)) (node (lf 12550627475) (lf 5436448837) (lf 2056403) (lf 136353804124246)) (node (lf 385069) (lf 51132995624981) (lf 17249067233) (lf 385069))) (node (node (lf 4765048839) (lf 29140413874196) (lf 1892579) (lf 3178845)) (node (lf 29138736029715) (lf 1548465) (lf 1957999) (lf 16107462768)) (node (lf 417827) (lf 5436465223) (lf 16577781975) (lf 16913358972)) (node (lf 3288703013) (lf 123709622509721) (lf 3252619) (lf 3288703013))) (node (node (lf 22541666164741) (lf 16711590057) (lf 131407143297191) (lf 3252619)) (node (lf 1237015) (lf 5302181895) (lf 131407143362735) (lf 139649252048936)) (node (lf 6641602578041397330052) (lf 6510223439) (lf 17114816699) (lf 6641602578041397330052)) (node (lf 7449485359) (lf 14698569883) (lf 3293467) (lf 7449485359)))) (node (node (node (lf 1335429) (lf 62125695639569) (lf 1135030266232520908) (lf 3244331)) (node (lf 13892722831) (lf 68723570810925) (lf 15638257833) (lf 10939990040)) (node (lf 17593863946248) (lf 745551) (lf 811091) (lf 14362001492)) (node (lf 468400752277372936) (lf 1008921229322190992) (lf 8523825214) (lf 468400752277372936))) (node (node (lf 11074084997) (lf 3959857203) (lf 2089167) (lf 3178821)) (node (lf 1543675923) (lf 8523341883) (lf 1639378441600868428) (lf 12080930868)) (node (lf 120958896783500) (lf 7315497029) (lf 9224480056518695862450) (lf 15772418144)) (node (lf 483375) (lf 46734747664404) (lf 141304224686305) (lf 483375))) (node (node (lf 13355835527) (lf 9002857884217955877012) (lf 1099005867595432100) (lf 3228003)) (node (lf 46730922074117) (lf 1630403) (lf 69826572574799) (lf 16912769148)) (node (lf 1466531) (lf 7449731087) (lf 9445854497302812360920) (lf 139654083887216)) (node (lf 7315234853) (lf 123159866687640) (lf 3350935) (lf 7315234853))) (node (node (lf 1677860873) (lf 16711491737) (lf 9076843046387410583718) (lf 3342715)) (node (lf 47830433718279) (lf 56630687948871) (lf 62129856946225) (lf 123157382692916)) (node (lf 2751782919) (lf 6510223437) (lf 68727731888189) (lf 2751782919)) (node (lf 4228243471) (lf 68725987057755) (lf 3244321) (lf 4228243471)))) (node (node (node (lf 1597575) (lf 11879702673) (lf 15101255887) (lf 3178801)) (node (lf 1187857) (lf 1548475) (lf 16712081641) (lf 10201235480)) (node (lf 972861642219094152) (lf 1794253) (lf 2023669) (lf 16107044948)) (node (lf 11879653543) (lf 5704933395) (lf 9445881521099734106302) (lf 11879653543))) (node (node (lf 13221666949) (lf 12550840499) (lf 6510313552) (lf 3195211)) (node (lf 5570224147) (lf 17114325179) (lf 16175177933) (lf 14362001443)) (node (lf 1269903) (lf 14832771277) (lf 2072821) (lf 139653010145376)) (node (lf 1417379) (lf 5839142982) (lf 17249018097) (lf 1417379))) (node (node (lf 1122313) (lf 4161159206) (lf 61029808365639) (lf 3195245)) (node (lf 10182981044251920580612) (lf 5704884293) (lf 13503521126143398363182) (lf 11274977320)) (node (lf 29139809902597) (lf 16040730831) (lf 8389615675) (lf 29139809902597)) (node (lf 11611185293) (lf 6241869907) (lf 3227925) (lf 11611185293))) (node (node (lf 84122371432583) (lf 4094124083) (lf 66528037642343) (lf 98965710602256)) (node (lf 10256777027746147745798) (lf 963883583311200390) (lf 508966138500743216) (lf 136351522422836)) (node (lf 6912532487) (lf 7584096337) (lf 68727664771132) (lf 6912532487)) (node (lf 16040468655) (lf 68725987057741) (lf 3178789) (lf 16040468655))))) (node (node (node (node (lf 286725) (lf 16040452239) (lf 139103322218715) (lf 3162407)) (node (lf 1155085) (lf 12685107379) (lf 7047274537) (lf 126453501706256)) (node (lf 1253401) (lf 5436399625) (lf 8892402629997261095088) (lf 15033983072)) (node (lf 783718705347707014) (lf 123709085573265) (lf 9445872513900345000124) (lf 783718705347707014))) (node (node (lf 1409359877) (lf 16174686381) (lf 2089185) (lf 3326269)) (node (lf 2951695242168969035784) (lf 1548461) (lf 1958123) (lf 131951596797976)) (node (lf 1532059) (lf 1925339) (lf 2023651) (lf 126458199326806)) (node (lf 15637815465) (lf 14430134419) (lf 17249067257) (lf 15637815465))) (node (node (lf 4764803079) (lf 33538661720085) (lf 1153045214430691536) (lf 3178833)) (node (lf 14161240211) (lf 17114325167) (lf 16980484269) (lf 15436374118)) (node (lf 158336117121040) (lf 15906611405) (lf 16712130775) (lf 139653412798566)) (node (lf 1925295) (lf 14564384967) (lf 3187075) (lf 1925295))) (node (node (lf 2751537159) (lf 1482905) (lf 495453140528185382) (lf 3285391)) (node (lf 12147957909) (lf 1630279) (lf 140203907735727) (lf 131952670539816)) (node (lf 11342749829) (lf 1695887) (lf 17114833147) (lf 11342749829)) (node (lf 1433647) (lf 14832853147) (lf 3277079) (lf 1433647)))) (node (node (node (lf 1161947396767268868) (lf 62125695688745) (lf 15101305037) (lf 3326247)) (node (lf 1216014783430647814) (lf 9224227824150620029082) (lf 8121032745) (lf 138548129792016)) (node (lf 18143619751945) (lf 57179302821896) (lf 1007715) (lf 16644595832)) (node (lf 26940786663433) (lf 132505178579089) (lf 2089087) (lf 26940786663433))) (node (node (lf 4630683653) (lf 16174686353) (lf 17114521807) (lf 3277119)) (node (lf 936845489248256140) (lf 16980091061) (lf 68727060930637) (lf 11274616867)) (node (lf 103364428988556) (lf 6241787981) (lf 2056371) (lf 138552827412566)) (node (lf 368675) (lf 51132995510293) (lf 141304224751857) (lf 368675))) (node (node (lf 11208302727) (lf 32988905898004) (lf 1099008067021586628) (lf 3277149)) (node (lf 46730922074131) (lf 2105521) (lf 69826572574823) (lf 16643981347)) (node (lf 811043) (lf 7449747535) (lf 2039929) (lf 17047576702)) (node (lf 4094042157) (lf 136903762043033) (lf 3260675) (lf 4094042157))) (node (node (lf 1677795333) (lf 1384601) (lf 9076870068535266394310) (lf 3187075)) (node (lf 1677910035) (lf 6912925767) (lf 9372026984762365821102) (lf 13087703092)) (node (lf 1368103) (lf 7583965263) (lf 16846119099) (lf 1368103)) (node (lf 4228243495) (lf 16846119067) (lf 3326235) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 11215841098488869093392) (lf 15101288663) (lf 3260715)) (node (lf 113811198713999) (lf 1423171021246464044) (lf 136905372803303) (lf 92369177608216)) (node (lf 17593863929864) (lf 181425459019852) (lf 811059) (lf 15033172052)) (node (lf 468400752277356552) (lf 1728595) (lf 8523726910) (lf 468400752277356552))) (node (node (lf 11074117765) (lf 3557187603) (lf 1144037465285902542) (lf 3227973)) (node (lf 1812111379) (lf 8523341871) (lf 1639371844329504812) (lf 1597603)) (node (lf 120958896734348) (lf 7315628109) (lf 16980582645) (lf 131956428636256)) (node (lf 483363) (lf 50583239688212) (lf 17249050865) (lf 483363))) (node (node (lf 13355901063) (lf 4228276247) (lf 1099008066618687652) (lf 3309923)) (node (lf 46732801155093) (lf 1728707) (lf 69826572574767) (lf 17046986878)) (node (lf 1859747) (lf 495439944778039310) (lf 2056315) (lf 138555109113976)) (node (lf 7315365933) (lf 136354006220952) (lf 3178761) (lf 7315365933))) (node (node (lf 2751602697) (lf 136351522816152) (lf 9076870068535266164902) (lf 83572547584016)) (node (lf 5838675991) (lf 56630687883271) (lf 508967238281003088) (lf 126455917625396)) (node (lf 6912548903) (lf 7583965261) (lf 68726792364093) (lf 6912548903)) (node (lf 7449600047) (lf 68725718605909) (lf 3277089) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 16174686383) (lf 17114603735) (lf 3211569)) (node (lf 26940249612297) (lf 139100906021045) (lf 16175145129) (lf 117657945423896)) (node (lf 1269787) (lf 1925325) (lf 2056437) (lf 16643981396)) (node (lf 128104984289447) (lf 6107619411) (lf 141304359002361) (lf 128104984289447))) (node (node (lf 13221798021) (lf 12148170899) (lf 6510313504) (lf 3244363)) (node (lf 3025491222364862709779) (lf 1564847) (lf 16175177901) (lf 14362632278)) (node (lf 104463940632718) (lf 15906513101) (lf 16980549813) (lf 15772467302)) (node (lf 1532077) (lf 5839142934) (lf 17249018081) (lf 1532077))) (node (node (lf 13745036271623) (lf 4161159190) (lf 61029808136231) (lf 3309933)) (node (lf 10182981059645083369476) (lf 5167947781) (lf 13503584176538181550126) (lf 117659019165736)) (node (lf 10773096719422698307588) (lf 1695943) (lf 8523833435) (lf 10773096719422698307588)) (node (lf 15906218149) (lf 8255152219) (lf 3277077) (lf 15906218149))) (node (node (lf 92918464454791) (lf 8254890043) (lf 7584161895) (lf 13087408144)) (node (lf 14429659287) (lf 1035941177349128326) (lf 132507192107217) (lf 138550545711156)) (node (lf 88859811084653856798556166) (lf 6510223377) (lf 68726725247036) (lf 88859811084653856798556166)) (node (lf 12819226791) (lf 68725718556749) (lf 3195173) (lf 12819226791))))) (node (node (node (node (lf 155655) (lf 8781505959783715618958) (lf 15101305051) (lf 3211559)) (node (lf 9731940485) (lf 12819325107) (lf 8121098345) (lf 15771762704)) (node (lf 18143619768341) (lf 5436383241) (lf 9445818464107209818288) (lf 15436636262)) (node (lf 1384489) (lf 132505178595473) (lf 9445872513899808129212) (lf 1384489))) (node (node (lf 2483101701) (lf 11879653521) (lf 17114554583) (lf 3162431)) (node (lf 79724190736521) (lf 16980091053) (lf 1925347) (lf 136349643374616)) (node (lf 1794203) (lf 1053962173398220994) (lf 2023603) (lf 15772336214)) (node (lf 15637749897) (lf 981902380672499858) (lf 141304358904033) (lf 15637749897))) (node (node (lf 2617434119) (lf 32988906012708) (lf 1859683) (lf 3211601)) (node (lf 7748434236364146507923) (lf 1564861) (lf 15906480301) (lf 1925283)) (node (lf 303139) (lf 15906480269) (lf 17114783975) (lf 16108052592)) (node (lf 1053944579064430754) (lf 9076770979996205891734) (lf 3195139) (lf 1053944579064430754))) (node (node (lf 22541129293829) (lf 2039989) (lf 128108608413863) (lf 3309935)) (node (lf 12147925125) (lf 5839118407) (lf 140203773452495) (lf 136350717116456)) (node (lf 12148121765) (lf 16040714383) (lf 16980599003) (lf 12148121765)) (node (lf 3288719399) (lf 1794259) (lf 3326231) (lf 3288719399)))) (node (node (node (lf 1106053) (lf 26941055115281) (lf 16980386013) (lf 3162411)) (node (lf 9731956871) (lf 1548349) (lf 16175145191) (lf 139647641436176)) (node (lf 17593863946260) (lf 57179973926920) (lf 1007699) (lf 16913031292)) (node (lf 468400752277372964) (lf 132506252353681) (lf 8523825262) (lf 468400752277372964))) (node (node (lf 4630814725) (lf 1466419) (lf 1761487) (lf 3309887)) (node (lf 936845489248256136) (lf 16980091053) (lf 68727060930605) (lf 11275624488)) (node (lf 120956615032972) (lf 7315529805) (lf 1859763) (lf 139652339056726)) (node (lf 483373) (lf 50583239802948) (lf 141304224751841) (lf 483373))) (node (node (lf 13355786375) (lf 12685058213) (lf 1099008067021586596) (lf 3342685)) (node (lf 46732801122323) (lf 140750240579760) (lf 62129856897103) (lf 16644333688)) (node (lf 1351843) (lf 7449731143) (lf 17249018089) (lf 136355548954736)) (node (lf 7315267629) (lf 136904298930329) (lf 3293443) (lf 7315267629))) (node (node (lf 2751537157) (lf 2039977) (lf 9076870068535266394278) (lf 3219847)) (node (lf 47830433718291) (lf 5839052807) (lf 9372022478413690945710) (lf 12080283700)) (node (lf 3154452519) (lf 62128917192783) (lf 9372081034554964132026) (lf 3154452519)) (node (lf 3154436111) (lf 1810525) (lf 3178785) (lf 3154436111)))) (node (node (node (lf 1204359) (lf 11216124826914795126800) (lf 17114603739) (lf 3309867)) (node (lf 11745222791) (lf 1423205656064114732) (lf 132506789404841) (lf 98966247473176)) (node (lf 14563877013) (lf 1695949) (lf 679987) (lf 15435874388)) (node (lf 97318121824421) (lf 5839167571) (lf 69827176546366) (lf 97318121824421))) (node (node (lf 13221601413) (lf 483379) (lf 1843297) (lf 3293509)) (node (lf 5570207763) (lf 1432213954964701230) (lf 1639378441399271468) (lf 688163)) (node (lf 1269911) (lf 6241755149) (lf 2040053) (lf 136354475212896)) (node (lf 1342104577880981538) (lf 1761367) (lf 17249050849) (lf 1342104577880981538))) (node (node (lf 13356032135) (lf 3422871575) (lf 1099008067021340836) (lf 3342691)) (node (lf 46732801122309) (lf 1859779) (lf 69826438291535) (lf 98967321215016)) (node (lf 1351717) (lf 14027448519) (lf 8523849851) (lf 139654620758136)) (node (lf 11879686309) (lf 136354476007576) (lf 3244303) (lf 11879686309))) (node (node (lf 2751668233) (lf 1531963) (lf 9076870067985174806694) (lf 10939924496)) (node (lf 5838659603) (lf 127008023109831) (lf 508967238281003056) (lf 15772057652)) (node (lf 56627600613383) (lf 5436448785) (lf 68727664902236) (lf 56627600613383)) (node (lf 4058562945784431820814) (lf 53332555767885) (lf 3293473) (lf 4058562945784431820814)))) (node (node (node (lf 1597587) (lf 132503030849681) (lf 1843415) (lf 3178813)) (node (lf 44532435656713) (lf 16980091067) (lf 16712016041) (lf 123155503644696)) (node (lf 155035032051730) (lf 1695939) (lf 2007267) (lf 16912449620)) (node (lf 11879653541) (lf 5839151123) (lf 141304359002353) (lf 11879653541))) (node (node (lf 1105927) (lf 12550824083) (lf 6510215200) (lf 3260747)) (node (lf 10403094675) (lf 17114325167) (lf 139104396091597) (lf 15033172003)) (node (lf 53328528744465) (lf 14832738501) (lf 2007221) (lf 131956831289446)) (node (lf 1925293) (lf 47834259308566) (lf 17248952545) (lf 1925293))) (node (node (lf 1140924423) (lf 3355754518) (lf 495453140528414790) (lf 3342701)) (node (lf 10268876947) (lf 5704818693) (lf 140203907735783) (lf 123156577386536)) (node (lf 10773132750418740527108) (lf 16040714439) (lf 8523833403) (lf 10773132750418740527108)) (node (lf 15906349229) (lf 6241869851) (lf 3162391) (lf 15906349229))) (node (node (lf 84122371432581) (lf 4228341787) (lf 62129454243881) (lf 9664364560)) (node (lf 14429642899) (lf 5436399685) (lf 132507192107185) (lf 139650057355316)) (node (lf 127005338443943) (lf 7583965201) (lf 139105067180253) (lf 127005338443943)) (node (lf 11745419407) (lf 12839366271999406669900) (lf 3227941) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x164a3adc2ed0775 0xe5c1de475d8aae 0x15dc28783ae8ebf 0xaec15f81c68ec3) (w 0xafe28785928577 0x161e2c5851d0b0d 0x162e11880d50491 0x1d8e231851504bd)) (q (w 0x115a3b2c2ed0781 0x96a228c4510a3e 0x6dc15a845782de 0x172c2fd861302ba) (w 0x342e185c90b8a 0x1da607a810e8ecf 0x9723b5c5170779 0x15942c0476d8462))) (q (q (w 0x1dc61cb83b08edf 0x1dbe29a859d0edd 0x1dce37d86fd0dfe 0x1be43bac4b90df9) (w 0x1c6c25c871e8eef 0x16c42de87388ef3 0xae415e81c68ef7 0x15942d085848efb)) (q (w 0x16942d887588eff 0x1e0e337863a8f03 0x1e16138826d0dcd 0x1e1e151853d0efd) (w 0x13e23c4c3970775 0x16843ab478b88f6 0x11323c0c7810eaa 0x9bc353478d8972)))) (q (q (q (w 0x163a3c7c7850d2a 0x1e4e1dd87918a1e 0x1e5613282630d29 0x17a23cbc5650b05) (w 0x178407d45e98cde 0x7cc0f7825a8f33 0x1e6e118824a83df 0x1e762a085450e5d)) (q (w 0x1e7e29c85350df9 0x1b5a3d0c4b90b0d 0x1e2a3d1c26504da 0x194432047a5899a) (w 0x1e9e0db83150c2e 0xd461a883530f25 0x14f41a9c2a30b09 0x6dc2e986188f27))) (q (q (w 0x178e33585e28c33 0x394377462b8c56 0x179e2e985e681cb 0x1c36367870d0041) (w 0x1ea620884bf0b0d 0x1aa23d5c3970765 0x15742c947ad87f2 0x1ec625c85028f5f)) (q (w 0x6da3d9c5170765 0x13342ca46178c2e 0x1ede20787928f6b 0xd741f1833f064d) (w 0x12ac22747b9888a 0x1ef62ab857a8f77 0xe4419c833d0899 0xd741f484348f7f))))) (q (q (q (q (w 0x15b429943e9827a 0x15b628b8248886b 0x19823e0c1870f1d 0x1e0e26d83150f06) (w 0xc223e1c3ef0875 0x8c412d47c585b2 0x1f2603a86748f8f 0x184c3e5c66b0b91)) (q (w 0x77426447cd801a 0xc223e7c44d08a6 0x1f2c31e47d185ca 0x6423e5c315001a) (w 0x5b412f47d3805e 0x1f5e11882468fab 0x113a3ecc2d9075d 0xabc0e347db8986))) (q (q (w 0x58c227429f853e 0x17462e985d08fbb 0x15da2e9c0c90769 0x15542bb47bb8f76) (w 0x12ac2bb47df8a66 0x47a3f1c5570fc3 0x15da05ac3b1016a 0xdec21d47e58aae)) (q (w 0x1fa62dd86a50fcf 0x1fa41fc85b10d51 0x159c29947e98d36 0x1fb61e985528fd7) (w 0x1fa423384370a86 0x92a3f7c537076e 0xdec21f47f182ae 0x1fd61e285528fe7)))) (q (q (q (w 0x119c2a187ef0d3a 0x1f023f4c5370fd2 0xac43e347c18a9a 0x1fde16982fa8fdf) (w 0xb3a3fcc5370aa5 0xdec22047fb851e 0xf1428e85528ffb 0x9bc0c247ff8b36)) (q (w 0x5443ff81fd1003 0xd7417d480380ae 0x15c1698803100b 0x200e2a1846708d6) (w 0x66e0fc819b0309 0x20022b5c56b038d 0xdec187480182a2 0x1dc404c48b100f))) (q (q (w 0x142436e87291017 0xd5c40081f902fe 0x15c17282d305f6 0x202a17dc46708d6) (w 0x3d41e0480185ca 0x203e118825e901b 0x15e2408c2e51019 0x122c0c94813895e)) (q (w 0xf1440882fa902b 0x14dc23385430aa6 0xe0421f42fb8fd2 0x172c2e4800c9023) (w 0x55c29b87ba8b93 0x205e29b844c8b97 0x35411885cb0495 0x172c28783b08b97)))))) (q (q (q (q (q (w 0x3541fc846908ce 0x145c1d848198fd2 0x7e4167481b8496 0x4fc220481d83fa) (w 0x114c16c83b4903f 0x1c408948218a6e 0x10d61d184349047 0x15da412c4ab0a09)) (q (w 0x196425a48278666 0x20a618a86390b8a 0x1642415c17f038d 0x3543cd482d8562) (w 0x1f363e681b6905f 0x172a418c1571035 0x1dc18745cb8aae 0x1be440586d69067))) (q (q (w 0xb942e585bb04de 0xbec3f4846908ce 0x70c0c245cb87f2 0x8f418d85330ade) (w 0xf401082e3074a 0x5441698817089e 0x1f8218dc53700ae 0xc6a3f0c55707f2)) (q (w 0xf40b182e3063a 0x172c3f08817089e 0x119c2a182d30b1a 0x172e29b857108d2) (w 0xc6a3f0c37b103d 0x58c171831d0b4a 0xb4c40b844f007a 0x8f43ef431b8a6e)))) (q (q (q (w 0xb4c0b48021074a 0x12ac29b805702a2 0x6e42dd84c88fbf 0x1f7c2298341030a) (w 0x54418d84a304d6 0x9ae29b857100ae 0x92218dc0d51035 0x20c441047df8462)) (q (w 0x9ac2d286ff01aa 0x11a423385430b96 0x9ae17d83f90fd2 0x6da234c37b0611) (w 0x145412d45cb8c26 0xec428785768c27 0x18f631e83149037 0xaae1558299038d))) (q (q (w 0xebc40fc50f0af5 0x20c629b87f49043 0x90241ac0d50495 0x21c09a40c38186) (w 0x1dc0398678906f 0x150c2d887f49073 0x113a3fac53508ce 0x14442c9483b898a)) (q (w 0x20fe1fb83ae907b 0x170e2e285c30019 0x16ec23385431061 0x202c37445c58ea2) (w 0x1fd42e282e504de 0xefa135c7e904d6 0x1fa417285c581ea 0x1fd6135872d072e))))) (q (q (q (q (w 0x20c61fc80d50ee1 0x15aa420c3970b89 0xfe421e456b8952 0x211617288409087) (w 0x211e0a3814b1069 0x1bc2424c0710d01 0x1fd4422881904ce 0x44a3fac7e904d6)) (q (w 0x16c43fa481981e2 0x212e2b2859a908b 0x1fb20cdc1510335 0x9ac3fa8535108a) (w 0x9ae23384370a86 0x97a3f6c0d10229 0x145c12f47f581ea 0x64a422c0f5077e))) (q (q (w 0x213624580770426 0x2022427c5bb0e35 0x2004427485185ca 0xbee13582fb0fd2) (w 0xbec3f4c26f0db5 0x224056426b84d6 0x924288857a85f7 0x213e075825e9003)) (q (w 0xe42429c37d087d 0xe4605480af0116 0x14ca135c27104d5 0x15e2145c28b0512) (w 0x1ff242ac4af0526 0x1ffc402485787f2 0xf3c3fc47ff85a6 0x9cc0c248058e76)))) (q (q (q (w 0x54440287ff03fa 0x150c3fc41fd80ae 0x1cbc420872084e7 0x1cec17282730792) (w 0x9ac0fe88030d56 0x7f62a1846708d6 0x113a139c0771029 0x11ae22984678682)) (q (w 0x1cea3fcc0770325 0x1ffe0fe826b0b7a 0x1ffa401c37f09f5 0x4420fec1fd0b4a) (w 0xcf428147ff80ee 0xbdc1e948058a12 0x2106266858e902b 0x150c248844b08e5))) (q (q (w 0x216e044813490b3 0x2176151874b0555 0xa9614d82a5038d 0x4d242fc35f09d9) (w 0x13643d341db83b6 0x144c231486189ae 0x21960ba846490c7 0x163a433c50d08bd)) (q (w 0x103422248698aae 0x21b6172847690d7 0x1d4437c37f0621 0x5b4172847290e3) (w 0x21d643183be90e7 0xa3243bc40f0b09 0x4940984879824a 0x21f6255845490f7))))))) (q (q (q (q (q (q (w 0x1c5a43fc4b90b05 0x140a440c71b099a 0x16dc3db4883891e 0x221626688688f6f) (w 0x11da443c4770941 0xcf422248898a96 0x17462e8800c867b 0x112c247854b08e5)) (q (w 0x223603a83109117 0x141a447c2ed077d 0x12ec28348918956 0x225626684f69127) (w 0x225e25585550b11 0x1c6a44cc56b0b35 0x2a244dc67f0426 0x160a026c04d00a2))) (q (q (w 0x112c23640518a76 0x227e2ab8590913b 0x902450c52908a9 0x12a42b7424182a6) (w 0x13be25284ee8adf 0xe9a17ec2d305f9 0xb4417143a785aa 0x6160a8818485c7)) (q (w 0x1322276c4a509d9 0x53c0b544c98946 0x30e14480c282d7 0x5f2144c4a510bd) (w 0x51c0ae417d8292 0x57e0a3815e82bb 0x20ea3edc53b0fb5 0xb443dc483b8a76)))) (q (q (q (w 0x1d9e0a387668f73 0x322e7c5cf0019 0x173400645c78b8e 0x173630781b6801b) (w 0x6da307c611036d 0x18e418a41b78c2a 0x185631d83148c23 0xc5231cc63f0629)) (q (w 0x190c18a463b8c82 0xe8632483a0862b 0x112231fc6530891 0x195422446418cae) (w 0x190e33985628893 0x189a2b1c6710ac5 0x19b42ef46278cda 0x181633686048bbf))) (q (q (w 0x18422e6c66d0b99 0x19bc2fe46118cda 0x1926337865a8bfb 0x183a2e3c66f0b8d) (w 0x19bc30a460f8cde 0x176e33585da8c2b 0x18222ffc66b0bfd 0x19ac31a46098cd6)) (q (w 0xe8633583a08c6b 0x3231fc66b0c7d 0x19940db400d8cca 0x18e63328638836f) (w 0x17da2f5c6510bd5 0x194431b45f78ca2 0x173e32885ce8c6f 0x180a31dc6510c75))))) (q (q (q (q (w 0x18c42f646038c62 0x1836318860c8bdb 0x17e2312c6310c49 0x1c2401045f98c62) (w 0xc7e18f80208c63 0x8216ac2d50041 0xb4c01042d185a2 0xb5e16b802085a7)) (q (w 0x8218cc3190041 0x1b6401043238646 0x194e38080208ca3 0x8232ac70f0041) (w 0x1c2c01046578e22 0x199638180208cb7 0x82335c7070041 0x1c14010466d8d32))) (q (q (w 0x19c637680208cdf 0xc9a010c67d0041 0x1ad4193401f803e 0x5600a83268ce7) (w 0x19ca00dc01b064d 0x1b1c31843278d8e 0x30e0a980c28c63 0x190216bc15505ad)) (q (w 0x5342244641829a 0x18fe0a6863e8893 0x194a328c6af0ca1 0x1b4c32a46538d72) (w 0x195e36a86568cab 0x199232dc6cb0cb5 0x1b1433546658d7a 0x19b6349866c8cd7)))) (q (q (q (w 0x19c2337c6c10cdd 0x19dc01046718d66 0x19ce24588708043 0x1f3233bc87d0af9) (w 0x1c3233ec2350466 0x1d2400a801b003e 0x12ec1c485008d33 0xe7c17785c88d6b)) (q (w 0x1bd2363c3bd0782 0x200a36cc6f9099a 0x1c40ca46ed890e 0x8bc12e47018426) (w 0xe6c1cc87ca8e07 0x1c1e1bd83108e0b 0x71a384c7b30491 0x1722385c2230436))) (q (q (w 0xde418a470f81da 0x14ac1e3437986de 0x1ece11d88788e23 0x1f2e08982590325) (w 0x1f360a48147031d 0x31e1d280ff018d 0x8f60708123047a 0x1a2a401c3f10629)) (q (w 0x217e36787490e16 0x94a438c10704b9 0x1c0e06481070e06 0x228e31d865d096d) (w 0x3b4452c23904b9 0x22a61f883ae914f 0x1772455c3f10879 0xd142c245dd801a)))))) (q (q (q (q (q (w 0x10bc2148698915b 0x225e44b858e915f 0x5cc12f48b189ea 0x5400d86569167) (w 0x12ac27a48b58e9a 0x22e616082ce916f 0x44a387c0f10e1d 0x187c14a48bb80ee)) (q (w 0x22fe2ac8378917b 0x9e415b81b70c59 0x230e15882ce9183 0x15ea462c2370a31) (w 0x40438648c78ab6 0x7ac2c840ff81fe 0x7ac2ca48c983d2 0x16843cb48cb83d2))) (q (q (w 0x233e3be82ce919b 0x186a468c5a91171 0x1912469c2170b9a 0xacc12d46458c22) (w 0x7a412d48d5846e 0x5240a3819091af 0x236e0e6857c91b3 0x118a06ec5dd01b9)) (q (w 0x34c08a45dd8092 0x11c2ee48dd80d6 0x1b543a688ce8bbb 0x237e26f8508919f) (w 0x172432680cd0805 0x164a201c63d0c72 0x16d43a948e18abe 0x16a43ac48e38b42)))) (q (q (q (w 0x163a471c8e30ea2 0xc3a472c43f069a 0x2cc06e48e786d6 0x23ae03b811491d3) (w 0x2062476c37d0621 0xac0c848ef80c2 0x236e0e788da91e3 0x2172479c18b04bd)) (q (w 0x164a42ec2a30da6 0x198c26d48f58562 0x23e62af859091ef 0x23ee195832f0ec1) (w 0x78a47ec66909b5 0x199247fc0890982 0x1c9c00f80150036 0x240e1cc83ae9203))) (q (q (w 0x241620884090d31 0x2262483c5690b11 0x16a4112821d0576 0x242611682ce9133) (w 0x2b204ac095015d 0xcec056490b810e 0x243e2b48582921b 0x22d2454c3991151)) (q (w 0x1c8245ac74d003e 0x16743cb49118862 0x245626e84f69227 0x245e112821d038d) (w 0xc9a48cc1270259 0xb5c16981530fd6 0x11b410081849237 0x22b4489491d88e6))))) (q (q (q (q (w 0x244e0458134915b 0x87c48fc0910159 0x24861ad84ec843f 0x10fa476c07311d9) (w 0x5ec12f492386d6 0x185c2e585cf0e1e 0x11b40fe846e924b 0x249e2a0858d03fb)) (q (w 0x14ca429c13f10a5 0x137c44c4929874e 0x12ac22848998a8e 0x24b62d0884a9257) (w 0x13ea497c2e70c79 0xfe437449318702 0x24d616c887c9267 0x117e26782e908bd))) (q (q (w 0x1d6a49bc4810dc1 0x59c227486390c6 0x121c3724939897a 0x11b4135846e9277) (w 0x24f6225844e84d7 0x24fe248844b102d 0x150c248844b04d5 0x2506269858e84d7)) (q (w 0x1b1c07780f30ba1 0xd524a1c63d062a 0x134c173835186a2 0x25162ff863c86ab) (w 0x251e0a4814b04b5 0x14ca4a4c5b50f41 0x16124a5c5370896 0x8c428c494d8552)))) (q (q (q (w 0x254629d8584929f 0x14ec2c04953851e 0x65c23749558972 0x25661a2845092af) (w 0x5aa4adc54b078d 0xaa42c3495d83ba 0x25324b0c4b912bf 0x160a4a6c5a10a76)) (q (w 0x14ec2b28963854e 0x17fc0ae4965898a 0x25a6261858892cf 0x161a43bc5af10ed) (w 0x150c2a9496b8986 0x150c24a855292db 0x25c6248855292df 0x11b40c1836309d9))) (q (q (w 0x16e42a9497388e6 0x113a4bac5450792 0x14dc4b849778972 0xfac1d349798a86) (w 0x93e127844e87d7 0x161a408c13f1021 0x133444f433d867a 0x25f6114850a92f7)) (q (w 0x1322487c4b9121d 0x112c229497f83c2 0xd4e2db83529303 0x252a43fc53b10fd) (w 0x22c058494b8a86 0x18824c1c38d0163 0x61423745db8bb6 0x1e3629d878c930b)))))))) (q (q (q (q (q (q (q (w 0x159425c859f0b01 0xfbc2c449878a76 0x1da606a87689313 0x194a4c5c76b04bd) (w 0x1c6400d8015003e 0xb0e16187b2931b 0xefa4c7c1fb09d9 0x151c2364991872e)) (q (w 0x11c42a587f69327 0xad43d3499588de 0x3d43af49978566 0x266e01e816a9333) (w 0x14a4227881703b2 0x16b425c87a10b02 0x117e23e845e933b 0x267e15485b50b0d))) (q (q (w 0x241e0e3829f120d 0x268606780d70ba1 0x19b2410c3f91041 0x1a8c00a801b003e) (w 0x1204243873e9347 0x3d43b5825c934b 0x26a606a871a934f 0x23f233ec67d0491)) (q (w 0xad4159834d0c32 0x15ea4d5c5930b1e 0x131c22a49ad8526 0x3e4459815c898f) (w 0x185c2e585cf0bfe 0x91c0e9857c935f 0x12c1df49b18526 0x14624d9c0f904be)))) (q (q (q (w 0x52412f49b5872e 0x26e607589b78296 0x11424ddc07711b1 0x84c3e649bd85b2) (w 0x1e463c883bc937f 0x1fd24e0c0710229 0xb3a4e1c14b0292 0x271e3e689c58412)) (q (w 0x272626f85471095 0xb8a4e5c3330611 0x52c4da49cd8682 0x98c35649b5829a) (w 0x99c366848d139f 0x1a444dd89ce93a3 0x26524e7c9d104ca 0x10ea4e8c47106ae))) (q (q (w 0xd7c3fb42ff85fe 0x26ea4eac46f13a7 0x137c49349bb891a 0x276617383ba93af) (w 0xebc31682db0c72 0x155c2ac8573056e 0x52c4a389b5048e 0x1ac40da81b1028e)) (q (w 0x15ce35b8397139e 0x26d64e788470d61 0x1f624edc8470d21 0x112c2c0844d07de) (w 0x1b24361853b0972 0x1b0e23c84890906 0x91a3ecc5b312a9 0x1ac40a3814b12a6))))) (q (q (q (q (w 0x1b4420785b7139e 0x52c28c85550ae6 0x46a4a9c397029a 0x1b0c4e349dd87a2) (w 0x26fc0a0843e8d87 0x16d4364848906f2 0x17dc15b855d0d86 0x187c31186250c4e)) (q (w 0x1ab44a382b1052e 0x1b440da81b1035a 0x53428c85550ae6 0x1afc0a38247051e) (w 0x254c1cb89cf0d62 0x5360a586cd136a 0x5321bcc59f10fd 0x5364da869104da))) (q (q (w 0x189e4da82710d21 0x176c06d414d829a 0x6b40058005052e 0x92c2b9814d036a) (w 0x1ac40a3814b048e 0xd642224005939e 0x15ce2ae8518829b 0x275a002c9c30009)) (q (w 0x126c2a945db892a 0x189e31386b68aa7 0x140c285835b09dd 0x254e20885808d87) (w 0x10444dac03d05c5 0x14ec2c3844f089a 0xac414789c4937f 0x21fc29489be9387)))) (q (q (q (w 0x211e42386b6937f 0x1ea219ec40b0679 0x270c4a349c78552 0xb3c158894693af) (w 0x12343e649df8452 0x277c35689471386 0x51c0a58247051e 0x273c35886270d9a)) (q (w 0x12244eb818e8f9b 0x524123826d0d5a 0x1ac43e686c9028e 0x189c366814b139e) (w 0x1adc4e786b113b6 0x49c2b785328293 0x1ac2364c28b0186 0x26da3e6c9cf108e))) (q (q (w 0x14005800901f6 0xa5c30f85df108f 0x91c2b881b5035a 0x273c35881470296) (w 0x23ec21d45df8f9a 0x211c2f08649096a 0x155c1fc8577035a 0x189c2c685c109e2)) (q (w 0x52635f86d10292 0x251c07d862b056d 0x6c40058009136e 0x177c0a48005036a) (w 0x1f3434883cb0d6e 0x1a42002c0050d76 0x46a004c7cd04da 0x144dd86911372)))))) (q (q (q (q (q (w 0x92c06488d900b6 0x189c36680090d5a 0x51c4e786b10296 0x1b3400486ad091a) (w 0xd1c4bf40058c4e 0x2e2d089648013 0x271a0a3c59f1391 0x8b446841498b6a)) (q (w 0x6b629d890e8297 0x22b20d8c53d06a5 0x14dc4ce41b58aca 0x11c4292847486a7) (w 0x6d62ce81b488e3 0x23ea1a9c49b06a5 0xdb41aa447587fa 0xcfc1a1813286ab))) (q (q (w 0x268440183ae8a4b 0xdcc1b580650e0a 0x1406b8309061a 0xfc41fb83148bbf) (w 0x18ae24689368c4f 0x1462324c0770f91 0x3dc12a85d10c82 0xef43ae82ef05da)) (q (w 0xb7c348c0050776 0x1ab61cb83af072e 0x1ac62d684b9137d 0xc3a35bc3410b0d) (w 0x3d43ff46bb86d2 0x1b3619f89b48d7f 0x9740bc82791249 0x96a368c00504be)))) (q (q (q (w 0x11823e4c27904f6 0x184e0f581e90c26 0x257a3e6c0f50221 0x144c1d847ff8b42) (w 0x3dc11c825e9007 0xff441383ae908f 0x170c2ec80d8915b 0x72c0af40d9800a)) (q (w 0x844107838291b3 0x444016831091f7 0xf04173894300da 0x82487c00501ea) (w 0x1a1c00d8015003e 0x250e1fc843a926f 0x251e0f381f109f1 0x228a4b2c50f1281))) (q (q (w 0x25fe27a84f9039e 0x97412d804701f5 0x10fc196843c933b 0x21860028860936f) (w 0x322e1c0050b85 0x142e3400d800a 0x1c1600287048b8f 0x17222e8c0050ba1)) (q (w 0x142e745c9800a 0x185e00286168b9f 0x172a30cc0050c31 0x142e645cb800a) (w 0x183e002860e8b9b 0x1b1a0dbc005036d 0x143d346c7800a 0x234e00288d28f4f))))) (q (q (q (q (w 0x372201c0050805 0x1447440dd800a 0x230600288c091d3 0x2492387c0050e1d) (w 0x144d54925800a 0x265e00289969357 0x268233ec0050cf9 0x144d749a1800a)) (q (w 0x1c4c1e6869a800b 0x37c071870c935f 0x173c305817c9373 0x5742e786008c17) (w 0x26fe1bd84f89377 0x15062a085430e89 0x7c00a801b0cdd 0x174418a49c38e66))) (q (q (w 0x104420489a2938f 0xed4122881e9393 0x145423049cf87f2 0x275e0ba851584be) (w 0xd141f184331345 0xa8c29e88cd0f0e 0x276e24e85028f0f 0x277e0bc82b50f8d)) (q (w 0x160235bc33f0d6d 0x27862b2884b0a36 0x4d24f1c3cb0889 0x20aa0efc1e103be) (w 0x192c1ff41e182a2 0x26ea1efc3df0c22 0x20ae12382490056 0x1e9c44f81f10f8d)))) (q (q (q (w 0xa441fe83f5132e 0x268432049e58526 0x11ca4f3c2ed05de 0x27a62a5818105f2) (w 0x1c124f5c0b301b1 0x7ac26d49ed86d6 0x27c616d89c693df 0xa36294852f0519)) (q (w 0x972436c16d10d9 0x1b8a4f9c23101ea 0x1424fac7470452 0x113a028c4a30952) (w 0x27de22689b5936a 0x27d24fcc16d08dd 0x1d1a4fdc48d090e 0xdf41bd8687045a))) (q (q (w 0x1f4616c87d093fb 0x255a4ffc48f08dd 0x68625384a50342 0x255e237805708d9) (w 0x18f2500c4a7094a 0x1fdc23b4a038c7e 0x12a429e8582940b 0x5d412d4a078946)) (q (w 0x282e2ab86ac9413 0x160a504c2311411 0x120c4fa4a0d8a6a 0x12a450649f588f6) (w 0x99c4cd4a0d8946 0x14dc24d8817089e 0x283e25384a3037e 0x1d4508c1750325))))))) (q (q (q (q (q (q (w 0xc9419089370dc6 0x27d41168209063a 0x4424faca0f0e92 0x273c1d74a0f81aa) (w 0xaa402849cf87f2 0x1094442874c9427 0x13344df4a158e8e 0xe5c3ad4a1788fe)) (q (w 0x166c2a487271433 0x28544e18a170e9a 0x1c6416580510e96 0xc7425284a90412) (w 0x1d1c16483250642 0x27d616686e313ea 0x203a50ac4af0f4d 0x16c45064a1b82ea))) (q (q (w 0x13341bf878a941b 0x287e28d844e943b 0x1d2450e874d0b36 0xb340d2819f04de) (w 0x128c25284a90412 0x89c49b82c9094e 0x1d1c18e83250642 0x1f7a0cfc9f50452)) (q (w 0xaa450641a58522 0x67c248873c93eb 0x11bc500819a941b 0x150c25384a5141a) (w 0x166a506c19f0e7a 0x3d44c54a1d8a8e 0x5b42a587271443 0x1294511c47108da)))) (q (q (q (w 0x89c3434a25894e 0x20cc18786e300e6 0x289e506874913f6 0x26f23fcc7f90dc5) (w 0x65418689bd82ae 0x1a1c11386e300ee 0xda4280874706fe 0x12942518209144e)) (q (w 0x28343a489fb05ca 0x67c39e84a71446 0xc8419289a3094a 0xacc0024501863a) (w 0x3d43af8718941b 0x5b40ce87f89447 0x1cf20cec4790412 0x107c48047f9891e))) (q (q (w 0xc8419289a31446 0x27f45134a29863a 0x12942a5847705ca 0x289e0cf873d094e) (w 0xfbc1fd85810e95 0x128c4fe843b121e 0x12a407a83bd073a 0xf0417284770a36)) (q (w 0x674513872701ea 0x1cf42538a291386 0xc944d184a5033e 0x140423c831d0642) (w 0xec171419d859a 0x55c50f846e8a03 0x243e0c9819502da 0x171612f85170b89))))) (q (q (q (q (w 0x1144226851b0341 0x16020d0c4a70946 0x27f625184a90a6a 0x1d2c0e2885d140d) (w 0x27ec03a890e90bb 0x8b449b84a30412 0x9c43a482290dc6 0x129c0cf873d033a)) (q (w 0x129418e8321064a 0x113c4cd844c921f 0x129c25181bf140f 0x289e237851b037f) (w 0x67413889fb0e91 0x11b40cb8a1e93f7 0xdfc18482e508e2 0x128c25281a105b2))) (q (q (w 0x24dc0cf873d094e 0xc741928321044e 0x65e487874713f6 0x113c28d8a010309) (w 0x7140b6818f02ae 0x289c25386e30946 0x129410489fb032e 0x90c0cf873d094e)) (q (w 0x6861cf8518832f 0x186430b86410b9e 0x1bc12382930522 0xe7c348490f8316) (w 0xacc3ae46918aae 0x1a461188691000a 0x1a4249bc63f0a31 0x243c0ca815902b6)))) (q (q (q (w 0x5cc028874b0aae 0x8c4371847902de 0x56c15a8a0c8d23 0x63c12d884702b2) (w 0x8c437184790d22 0x172c05d89368d23 0x19415a82b30ece 0x97c12d815902b6)) (q (w 0x2ee118818f0326 0x243e404841f0e65 0x173c31f80b70a31 0xa4c14886170b96) (w 0x62c037879b048e 0x2ec0b78173121e 0xb94028874b0aae 0x1a44480854b08ee))) (q (q (w 0xc8418e84a50412 0x11e439e84a7064a 0x1d1a05bc2310dc6 0x1d3405b8691891e) (w 0x12a416682cb143a 0x67c39e82c9094a 0x155c05d40b7832e 0x2874028874d0e96)) (q (w 0x2dc0b682cd0596 0x129425482090dc6 0x11e40cf873d0592 0x3dc1de4051832e) (w 0x2ee2a3892c816f 0x1cf40cb849300a1 0x9940ce4051833e 0x65c02886f6832f)))))) (q (q (q (q (q (w 0x65e17c898480a3 0x67625384a30fb9 0x1fda0cfc83d04b5 0x14fc0ce42cd8792) (w 0x1f764fe874a833b 0x218a3ccc5c70f31 0x3e443a486385da 0xfe43ee42f585ea)) (q (w 0x5d443147dd87de 0x166c2a4872710eb 0x15da487c4a50952 0x65249bc55907ea) (w 0x13443d3498580ee 0x9bc29b81be89a3 0x155c2bc41bf84ce 0x27f61f9886093f7))) (q (q (w 0x1f7406a828f1001 0x282415882cf0e32 0x153c02889f50e96 0x1cf413386f70d46) (w 0x9bc37181bf0922 0x27d620f87268fbb 0x5d43ee87330fea 0x1b8c11884910e7a)) (q (w 0x6fc133826f0dee 0x14c17e41bf8d46 0x6fe13881be8fbb 0x128c25285a91105) (w 0x12944ed47f580a2 0x16a4500c0510946 0x11e4160890e941b 0x128c25280510a06)))) (q (q (q (w 0x1cf42d48a0d0dc6 0x129444147f58fea 0x220e02884a30e8e 0x283606880cb1249) (w 0x187415988a70b8d 0x184c10b802f11a6 0x64418882f10396 0x5d403b88330326)) (q (w 0xe4c04d8a010dc6 0x141c1b48321063a 0x14428184790e7a 0x1fd43a684a3094a) (w 0x55c22a42178e8e 0x1b8c0ba853f0322 0xb6439e84a71402 0x1a1c03983690622))) (q (q (w 0x141c2818479071e 0xe4e02884a3094a 0x56c500c70f0b95 0x97c309820f0566) (w 0x5d45088a090322 0x1bdc118849d0dc6 0x11e43fa874d0726 0x1a1c039873d0a06)) (q (w 0x128c2528507071e 0xa3c124439380a2 0x220c1c982168d0f 0x1c6210bc6a30e8e) (w 0x128c2288157105e 0x9240e885ca8727 0x1b4084870f0f36 0xb641c948838462))))) (q (q (q (q (w 0xad415988830616 0x26540b687c704be 0x67437b823113d2 0xda42538321094a) (w 0x1c9c2a5819705ca 0x71451282e5101a 0x12940288505094e 0x65e3fa874d0946)) (q (w 0x220a0e2c0ed021d 0x1b42190c109034a 0x1e6c12380cb0526 0x97c0b681a902ae) (w 0xc4402d806d0642 0x277c240839305b2 0xda40ce86f70462 0x128c25280510a0a))) (q (q (w 0x65c39e87f50e9a 0x6420cec1bf0e92 0x5d403b8311137a 0x1cf40ce86e30906) (w 0xda40df8749032e 0x128c25280510a0a 0x65e3a385b50e96 0x155c1f988610b1d)) (q (w 0x3c40768766833b 0x64412f815902b6 0x8c450481750566 0x1dc3fa874d08f2) (w 0x1bdc3a3849d0dc6 0xc8611982468353 0x1d1c0cb81a90ff1 0xe4e46a88d28353)))) (q (q (q (w 0x72c22a82d911da 0x2844309819102ae 0x129c251853f02ea 0x11e43a387f50e9a) (w 0x6a43fc86e300ee 0x16fc3998197093a 0x135c2c741978e8e 0x1a8c0cb82168353)) (q (w 0x85e1fa8902832f 0xe0a368c5cd0cb1 0x1c3c08743838c8a 0x1fd62db8a128c8b) (w 0x155c2bd83f5132d 0x26123fcc19709a6 0xcb41fa87a703a2 0x23562fb81449107))) (q (q (w 0x642476c2390a31 0x1d72481c17500ee 0x1d2c2ab858f0ff2 0x2d41f047f98fea) (w 0x1e9c30b83990bd6 0x12bc3fc857504f2 0x163c26984d50eba 0x65c3fa874b0aae)) (q (w 0x13ec13c8882816b 0x122435185770af2 0x1fe60df8749032e 0x134c3fc84ad0169) (w 0x155c3ae858f09aa 0x1ccc0cb87f50e96 0xa5205ac6e30e32 0x173430f82750486))))))))) (q (q (q (q (q (q (q (q (w 0x13cc2c747f984f2 0x1ccc3fa874b0aae 0x15e2279c0b5032e 0x1fd43a585570ff2) (w 0x1dc18847f9837e 0x8343fc875c9107 0x65c3fa874b0422 0x1ccc05a84f30dc6)) (q (w 0x13ce3f38196816b 0xaa429d858907de 0x64a3fcc4a30952 0xaa42c449bd83da) (w 0x1d2a50fc3ef1427 0x5cc2e447f98ff2 0x1fe405a4a258b96 0xaa429d85888ff3))) (q (q (w 0x23e2513c43b07de 0xfe427948f98566 0x2d605a87f90e32 0xac40ba8a1d0e79) (w 0x3d4279c9a71316 0x12a42d5841d0e4e 0x1d3435186e3094a 0x12a427945ab816a)) (q (w 0x13ce39380f5094a 0x13ca2d5c5ab0e65 0x12942d0892d0a92 0x1b8c35180b50e9a) (w 0x41c3b844f38562 0x10c439347718ebe 0xfe442187710ff3 0x16ac279874b0e32)))) (q (q (q (w 0x269c35180b50e9a 0x3cc2e844f38d46 0x13cc3fc40ef81de 0x15e205ac0b50e9a) (w 0x1a8a079c55b0522 0x1fec2c544f39446 0x16dc42e86f70e32 0x1d2c35180510562)) (q (w 0x1dc626a85ca8b57 0x9241f7828f0b0d 0x35415f883d0762 0x21743a686f70e32) (w 0x1c9c2d585b7083a 0x1ccc35184a309e6 0x12bc4cb45ab8e96 0x1ef42bc83fd07ea))) (q (q (w 0x12b418a47f98aae 0xec42bb86190732 0x1bdc06a89e50526 0x65c05a87f904c6) (w 0xacc15a85570d46 0x155c2c784d30e32 0x10743a685ab032e 0x2d627987270e66)) (q (w 0x1ccc3ae841d0e99 0x2d427987270b56 0x13e40e784f4816b 0x12a41bd8a268b57) (w 0x1d2c0cb80b50946 0x265c14788128d47 0x10ec1f983fb059e 0x17042c784d306f6))))) (q (q (q (q (w 0x13c4028858d0aae 0x2d43518571086e 0x2d615881bf032e 0x2d40cbc4310e99) (w 0x65a05ac4f30e4e 0x13cc39380b50eba 0x193420040b58d46 0x13ce19881978c72)) (q (w 0x1152326c3f70881 0x1a8e25384a30a76 0x181a090c27f0241 0x13d213fc17d0c1e) (w 0xe5c45647f9895a 0x204e13280b48ff7 0x20f62db840f12bd 0x1d9c22482b31411))) (q (q (w 0x33c28c89b30b9e 0x1c640158231072e 0x9b4371485d8aae 0x15e412381d310ba) (w 0x8c42ab80b50fbe 0x204c37b87f50e96 0x27644f286ac90bb 0x1bdc2ab8719072e)) (q (w 0x1fd43a5885d1026 0x1cca356c73313ea 0x1ab6356874d084a 0x1f9a399c1cb048d) (w 0x143423047f587de 0x27d6266884110bb 0x288e2e6861f052d 0x8440c782590ebd)))) (q (q (q (w 0x15c451181590e32 0x14414782cf0b82 0x1bdc0df86ad086e 0xad415982b11026) (w 0x1b1a513c4f10e9a 0x56400285cb01ee 0x8c43ef82470056 0xc3a514c2b50566)) (q (w 0x10fc173814100ea 0x2d408289ab09b6 0x17dc33488750d5a 0x21a414986170c32) (w 0x1d1c2da874b0aae 0x28a41478a27059e 0x14415882b3056a 0x26ae40986f70e9a))) (q (q (w 0x128c2548a1f0fcd 0x11dc28d86910d5a 0xeec39e82e508e2 0xafc504874b02da) (w 0x12944d5875d0f8e 0x204c37b874d094e 0x26ae05a826d0dc6 0xb3a50fc8130ded)) (q (w 0x1442d08a278552 0x28ae07c85c89453 0x36a516c9bf0d59 0x1ab405a810507f2) (w 0x10ec45f857a945f 0x170c2e885d9145e 0x1ab4423898b01f2 0x151c4288476917f)))))) (q (q (q (q (q (w 0x5b40ba818b0e7a 0x1f7c123815b117e 0x8c44d584a7094a 0x28b245fc6ad143e) (w 0x1634460820d03ea 0x19c0ca4a2d9356 0x173c0a0815b0426 0x5bc30786170be2)) (q (w 0x97412d80f901ee 0x22fc1488293145a 0x287c11880b5020a 0x28b422b861880cf) (w 0xdbc18a82910526 0x10fc4db88bf07e6 0x1ab450f8231087a 0xb04514874b00ce))) (q (q (w 0x19e4d586e30e8e 0x16a450e890f0e79 0x1b8c25284a90582 0x2d2033c0671356) (w 0x19e033836f84da 0xbd222bc9670b95 0x7d423042f582f6 0x342f244a983da)) (q (w 0xad4307400d933a 0x1d342f2c5f10566 0x2d408284310282 0x1c6245fc0670e4e) (w 0x1d421d8311075a 0x1b8c35688bf06fa 0x1d34159819c917f 0x1cf42da85a90e96)))) (q (q (q (w 0x1294282848f0a0e 0xda435680510946 0x6741bd8746833b 0x22fc21e843f136e) (w 0x1f7c12381590d5a 0x1b8c40986f70462 0x1a420cec0b504da 0x11dc23782e51012)) (q (w 0x5b40ba873d0a96 0x1c9c35684a7094a 0xfe42bd44a380ce 0x123c40387468d23) (w 0x152c23b846f05ca 0x91c0b6873d0316 0x129411887c71412 0x19c39386ad094e))) (q (q (w 0x204c37b86e3033a 0xb7c1da419d86de 0x1d3415a85cc900f 0x1d2c14b85a10c3e) (w 0xec416d89ec8c3f 0x1d2c1fc89cf0876 0x55c18e82e30d46 0x37c318803f02b6)) (q (w 0x8c4064824b01c6 0x2d440986f70d5a 0x18c60ea84fa81bf 0x1d1c1bd861f0422) (w 0xb3c13c874b0b6a 0x67414780510562 0xe641f0461f8d5a 0x16a43a68557132e))))) (q (q (q (q (w 0xdec1b5811d0e8e 0x104c21d813106e6 0x187c2b883f90526 0xc9418e82b1059e) (w 0x674147843700a2 0x204c37b86ad01be 0xeb4183843a80a3 0x11dc3cd82e50bbe)) (q (w 0x128c39e818b0a96 0x1443e38a0902da 0x19c39384a7094a 0x1c6440986f70d5a) (w 0x14605a826d0dc6 0x1d24028848d0dc5 0x35c2e44051837e 0x1461b7805080cf))) (q (q (w 0xeec05ac04913d5 0x65206fc3970ebe 0xf7428c411d805e 0x6fe1a78868833b) (w 0x15943db431d8776 0x1860308110864b 0xdbe2c485550b1d 0x1462251c55b0af1)) (q (w 0x73427d44a58ac6 0x64446c8192894f 0x177e0e881948ac7 0x187e1d782db0629) (w 0x1a8e1df83030221 0xeca356c1250279 0x3d4351c3970d46 0xa540d582b68dc7)))) (q (q (q (w 0x171c2e786290c46 0x18a60e68a228c47 0x9d237bc2df0765 0xc943544719820a) (w 0xc9634b869f0d56 0x151c27482c51095 0x132c40e8476858b 0x71c420858f0d42)) (q (w 0x161c3d084c50d4a 0x148c29485550ad2 0xb9415181b10b6e 0x14434983970776) (w 0x146412b85628363 0x1c9e320860107ba 0x1cf616f82e7138d 0x1d1e10884b709e9))) (q (q (w 0x1cf42e885cf0e4d 0xbb4181839705be 0x1c9e198804901ee 0x4723a4c27d0a31) (w 0xd3c45b411d8052 0x1e1c355474b8696 0x25323a6c6970d52 0x1c9c3af47878aca)) (q (w 0xec41d983970776 0x1d1c27c4727872e 0x944784747869e 0x9401581948f6f) (w 0x22fe13286aa9027 0x1594352859f0f25 0x6c434f459f8d56 0x9643ae41b184ca))))))) (q (q (q (q (q (q (w 0x9940c886a90f27 0x37c012802b0362 0x1d7c39383ef1332 0x82c2e541b18486) (w 0x1cf412c87ae8417 0x173c30082db0ac6 0x1d7c1cb83bb0092 0xeec01680b491b3)) (q (w 0x2d61cb875f075e 0x90c478c7271332 0x157418a41b18362 0x16542c9834f121f) (w 0x259e0e78194929b 0x1d9c39e82b30f5d 0x8c407b879b02b2 0xcc43af83bb0092))) (q (q (w 0x26ae1cb83b10766 0xb6c39e89e70ae5 0x23624e7c0cf072e 0xb41cb83bb0606) (w 0x2366393875f0166 0x1df409180190ce1 0xaa416781df0262 0x8c4098209107a)) (q (w 0x23641d783ef01be 0x1c9c37980c90b6e 0x1440d88999072e 0x1e6c0ad89aa8047) (w 0x26ae11889ce91b3 0x1d9a470c2b311c1 0x25424f6c23102b2 0x5d432085190aaa)))) (q (q (q (w 0xa3c14b81cd031e 0xfbc47089ed048e 0x188411889ab075e 0x35c06789a10b92) (w 0xeec02485b711b2 0x8c2b8875f072e 0x65402d89dc9357 0x27b41238297039a)) (q (w 0x1724310823111c2 0x236406480d7019e 0x15c401189ab0d3e 0x3ac4cc83b70a9a) (w 0x1d7c1cb83bb0092 0x1edc2e886408047 0x96412a851908b6 0x2cc2ab875d10d2))) (q (q (w 0x1240d887270dfa 0x8c3af83970776 0xa4c15a85ca8363 0x23c02c49ab8eba) (w 0x48c043865500b3 0x1a341f78131026a 0x5b41818075075e 0x7340ca818f00b6)) (q (w 0x91c14789ab052e 0x172431088e113da 0x3dc46c80c901ae 0x12401181b10462) (w 0x1d7c07583bb05ca 0x199c4f74023872e 0x157c30c863b0422 0x16542c9894d069e))))) (q (q (q (q (w 0x232c12c817507ee 0x204c0c883af1152 0x37c012802d0056 0xeec3af89990e4e) (w 0x164a0d8c023072e 0xa5a333c55f04f2 0x63a454c6270c4a 0x277612c8297039a)) (q (w 0xd3c26d83f70fcd 0x1f1c2ca894d02de 0x91c4d589dd1412 0x19a431088e113da) (w 0x236406b89a10b92 0x1240d8823101ee 0x8c3af83970776 0x137c22589928047))) (q (q (w 0xbb450141b1891e 0x253628c88d985ce 0xb9c46c863b0949 0x84410685ca894b) (w 0xff41fa863c9327 0x82e107820a9357 0x672190c2910641 0xecc198873d0892)) (q (w 0xbb41cb82310762 0x1f1c0c5831093bb 0xf7413e864293df 0x287e0ad879a943b) (w 0x173c4ee4a2981ae 0xa044f749dd9452 0xf742008643065a 0x64a1eec64f075a)))) (q (q (q (w 0x140b787c703d2 0xc0c16d83150ac2 0xe5c0ac83dd075e 0x6521eec2e70462) (w 0xa5c1d781cd0606 0xf74123827d143a 0x187a13ec231072e 0x146413e89ab0ab2)) (q (w 0x18841cb823113ce 0x28a42e485d105ce 0x9f607b80f913ba 0x1bca046c1f30119) (w 0x1c9a0f9c69f04ca 0xe5c1dd827d01be 0xc0e3af89990046 0x7cc13284250dfd))) (q (q (w 0xeec13e8999064a 0x7ce1cb80230ebe 0x191c2ad88fb0c31 0x18fc18a86150a32) (w 0xcb40f989ab07ea 0xebc40982e70622 0x95c0ba816f005a 0xc0c01580250322)) (q (w 0x8c1dd827d0e4e 0xeba0f9c3970ebe 0x1d24124425785fe 0x236439e8235094a) (w 0x189c4d083b3072e 0xb9c1cb83f107ee 0xeec024825704fb 0x95a181c3970ebe)))))) (q (q (q (q (q (w 0xe5c1dd830307f2 0x1be2181c1f30046 0xc9637f86fd130e 0x1c1c19282650e99) (w 0xeb44cc80df004a 0xfe41f783030e4e 0x23c2011c02303e6 0x1cf2011c0230606)) (q (w 0x267a06fc2db05de 0x3dc05e41f38972 0x112c26f89fe817b 0x18dc30043038a8e) (w 0xf76247844c864b 0x1aa2200c0f71149 0x5aa252c6fd04ca 0x22fc37f4561898a))) (q (q (w 0xf7622583dc8c3f 0x1bd43bb86f90a76 0xaee02882ba8c87 0x1ee20e3c051038d) (w 0x1443be464780a2 0xa7e028829e8c9f 0x1f3a155c0510555 0x144152472780a2)) (q (w 0x560288014854b 0x6a385c0510e15 0x14400f401b80a2 0x1cf60288916803f) (w 0x241a3a4c0511131 0x1440f0474d80a2 0x1b2c18186c480a3 0xefa0f0c1510daa)))) (q (q (q (w 0xe5c177c0f905de 0x1df62ad88c4877f 0x22f23dcc0150ce1 0x8c44d947cf8b9a) (w 0x1ee2452c9a11133 0xc3a3dcc01f0036 0x12f4228405f80be 0x19da45ec49d02c2)) (q (w 0x7c3284677851e 0x9b437548bf802a 0x22961cb88a4918b 0x1bca46cc4931301) (w 0x1be2478c69f01aa 0x1c1a47dc6a501aa 0x9b436f4907804a 0x48405e49178046))) (q (q (w 0xecc01785c90802 0x226411888a50496 0x71a05ec5ed072e 0x4d40988089024a) (w 0x2f431e4121853e 0x95e1cb8256817b 0xec2290c52110f1 0x27aa05ac397016a)) (q (w 0x1eaa2f6c3ad120e 0x1aa42cf85ed01be 0x2d41f783f107f2 0x1d7c07c80f70d2e) (w 0x2d61cb83bb1332 0x2d412b83f904f9 0xe5c3af80f90776 0xebc17f83ba816b))))) (q (q (q (q (w 0x13dc3724257872e 0x146c49684cb09fe 0xb3c3bf84ab0412 0x1ba42d082a90ffe) (w 0xb0412b83ef07f2 0x2d605a826d0046 0x1a5a12bc1d90b0d 0x1e8c01189990f2a)) (q (w 0x15641f0427d8046 0x2d44cc869e85ff 0x2d621280b5122e 0x1aaa2cfc01b117d) (w 0x1bac13680b51332 0x5f205ac0b50046 0x211c20085ed83da 0x22fe1fa894c8fff))) (q (q (w 0x26dc077834b0629 0x41c069843f1156 0x1be43bb89da81df 0x5f60f8817c920f) (w 0x174248bc2df13e1 0x94a496c0cd01a6 0x13542c8494d8556 0xe5c2ab88be9303)) (q (w 0x15ce3208572917f 0x22fe06f8235117d 0x33c06b85c91355 0x65a4c3c3b3075e) (w 0xfd445f49b38ae6 0x27642ab87fb130e 0x7440ae48bf872e 0x26de1968308930f)))) (q (q (q (w 0x16524d9c2311365 0x1cca0bec7c702fa 0x2342e580a3039a 0x1e40be82b50566) (w 0x26cc19683370622 0x17cc2ea86070286 0x17242e185c70bae 0x8c1d980d7114a)) (q (w 0x22fc17689d90462 0xe5c44c8789016a 0x8e13e875f01ee 0xb7c48b85d10ae5) (w 0x2764176802300f3 0xe5c44c8231016a 0x9f43af80f70f12 0xfdc1f880bc8047))) (q (q (w 0xe5c4ec80230c4e 0xec2011c27d1332 0x1e2401183af139e 0x2d41cb88990462) (w 0x1cf4167402384fa 0x28e4ea8472811b 0xa2423740b58932 0x1d7c07783ba817b)) (q (w 0x7543e740ef872e 0x223a0bec1f50287 0xfe41d8427d872e 0x12660b0883a866f) (w 0x1a622b9c4e308dd 0x15ac16145d5880e 0x108c34c42c3838e 0x175e19783088ad7)))))))) (q (q (q (q (q (q (q (w 0x113a399c4cd10cd 0x71a433c4b9093a 0xfe45054899898a 0x113c01d89cc917f) (w 0x12b450a403b88a6 0x9f607a827c9367 0x1c9a4e6c9470c15 0x59417149cf85c6)) (q (w 0x175620685d493ab 0x276e0e380510ae5 0x4424eec5290ad2 0x132c23849e780c6) (w 0xff41fa87a693df 0x27fe0f688c093e3 0x12d250ac9f304be 0xdec4a146d18da2))) (q (q (w 0x17541c48444943b 0x175620c84230d32 0x20d205ac5430169 0x27ba516c23102ae) (w 0x13cc1d849ef85ca 0xa3c09a44f38766 0x28c60e88a22945f 0xdf41874a3384f2)) (q (w 0x28de0918132946b 0x1f9a51cc28904d5 0x65a51dc3550c4e 0x48c494419786ea) (w 0x56c4f640c38186 0x27b615488769253 0xecc1f880df0775 0x1d7c1cb80f70762)))) (q (q (q (w 0x10dc1e9897081bf 0x11ba4b8c543076e 0x20740a684eb0aa2 0x15a41a381c71346) (w 0x77c09a85290ace 0x23c441e840f10ee 0x14d406482a912e2 0x1a842a186930486)) (q (w 0x2074237497184e2 0x268c0e38a3d89d6 0x131426185670ad2 0x1a4c29a883d10ee) (w 0x1a8422584910a86 0x37c34f82310d0e 0xe5c3ad827112e2 0x21de1be888c8d0f))) (q (q (w 0x1dfa4b8c00b0575 0xd8c2cd4a3f8552 0x99c34b459b8aca 0x2472343c68704e2) (w 0x16c434349d393a6 0x208e09f88228d0f 0xb3a4e0c13f1381 0x26643434a418c9e)) (q (w 0x20bc0c581108d0f 0x35407a823104be 0x29164e0868e9487 0x1b7a4f6c53513d9) (w 0x1dc5074a47884a 0x292e26082ba9493 0x5aa526c2710d41 0xf8c34c4a4f83b2))))) (q (q (q (q (w 0xa7c3cb877f068a 0xaec05d859b09d2 0x2e29d86cf0016 0x12e4247814913ed) (w 0x28ea15dc44b0a76 0x27de3af80f91342 0x1d5c06f82bb0e9e 0x99437d87410016)) (q (w 0x2e34380230d4e 0x1d3c4fbc9f701bd 0x15c400585b50f02 0x8c35382650df6) (w 0xa9c35b400b8d0e 0x113c01e899b05c6 0x14ec25c848f089a 0x159c2b5499b8896))) (q (q (w 0x103c41e85850986 0x1cdc2db853b0552 0x1a1c011800b1477 0x16143fa874e8017) (w 0x148c28d82a910fe 0x28ec34380230016 0x1cda3fac6870046 0x16d42db874f13ee)) (q (w 0x2c2a387570fea 0x1d0435382650df6 0x114a005c6870046 0x158629d844d0ac2) (w 0x137c0a38a4b0a05 0x266c3a747f58e92 0x1a9c136878f0916 0x1e3a4fbc2430d0e)))) (q (q (q (w 0x27dc2da874f0916 0x1a1c3a0800b0d0e 0x1ade35b82e293ef 0x99437d4a3b82d2) (w 0x1a1e34386a713ee 0x1ec614f84e30f61 0x25da4fbc1ad0e79 0x13a405d49778a76)) (q (w 0x11ba05dc971053e 0x122436b4a4b89d2 0x9b43494a518df2 0x11341518a3a94a7) (w 0x112c25c899b089e 0x11e431586e50a76 0x59435b844c9337 0x14ec22588670972))) (q (q (w 0x9b435246b788f2 0x1a8235bc6b710cf 0x266c35b8a3b84da 0x1ec235bc48d090e) (w 0x28ec433822914a6 0x1234243899b0d6e 0x1ade343800b08f2 0x121c3d8c8670dc9)) (q (w 0x1adc2da848d10cf 0x2e50c800b0d0e 0x11ca343c4810045 0xae43d940bd817a) (w 0x1e5e26187968d6f 0x162a005c9990015 0x1b8a3d9c82f130e 0x138c14f498781aa)))))) (q (q (q (q (q (w 0x144525499b8a06 0x161250cc547038e 0x138445a4a3b8812 0x13040e34a4b89be) (w 0x281c0eb844e94a7 0x29560b689ee83af 0x24f2358c49b0d61 0xdc421f4a57891e)) (q (w 0x22662b4889894b3 0x281a4a9c4c312a5 0x24722c0c5810a52 0x3c4e94a5b85ca) (w 0x161444c858694bb 0xb8c2b04899853e 0x20ea530c00f14bf 0x26fa12bc4c504ae))) (q (q (w 0x103c44c483b8916 0x134626784d094c7 0x20da532c159048d 0x3141f540e381c6) (w 0x25c1028a04818b 0x14d40da40978132 0x6d629d89528133 0x28421f5c47b1129)) (q (w 0x15c432148378906 0xb0e15582c28c87 0x22623fac5a90fe9 0x14ec53148958a76) (w 0x25e0ff80969133 0x1ffa0ffc1790c25 0x9e43114007800e 0xdd403789c68c27)))) (q (q (q (w 0x122c242873e8c47 0x161c2b48a528fff 0x30a4a9c29f0b0a 0x10642b540c3824e) (w 0x271e0ea84f68ad7 0x122c18486230619 0x28160ad824a8c47 0x249a529c1c30e99)) (q (w 0x249e225849109ce 0x24ea531c48b0329 0xce4171493b891a 0x29a6240873094cf) (w 0x1612535c4810de9 0x1be2536c5290a3e 0x2ec3bf4a6f890e 0x29ce10489be94e3))) (q (q (w 0x29d6202840b1319 0xe741f0c55d07c1 0x182c1cf83bc94ef 0x1f340f6806300da) (w 0x3d411889f304be 0x29ee1cf860a94f3 0x11640058a790ddd 0x29543c84a7d830e)) (q (w 0x29fe406898b14ab 0x8c43cd88f314f1 0x1afc36b48f381ea 0x116453e87cd11e6) (w 0xef415a8a7a91e7 0x29ee07a89a71316 0x1a6a53ec0f514fd 0x23ce4798a7f8016))))) (q (q (q (q (w 0x97c540c04b0781 0x8b42844a8381f2 0x95e12b8580950b 0x23da2c0c48709e9) (w 0xf043c886c7069e 0x21c09186528d8f 0xafa47bc131026a 0x1b1c3c883bd03ea)) (q (w 0x2a1e540860a8d8f 0x8c407a825f030e 0x12544c9f3056a 0x2a2413a4a8b82b2) (w 0x23cc22c80cb01a2 0x262c5408a7a9513 0x2c3774a7b81ea 0x2632544ca891503))) (q (q (w 0x124444c84c3147a 0x27b441e8a6d0ace 0x1c542d7840f0552 0x2c35c8a890a86) (w 0x27b61e989789133 0x22642d88437076e 0x28ec4c648999512 0x29b62458882947b)) (q (w 0x9d2544c2311515 0x7b4541860b030e 0x3d411889f304be 0x23cc06580d108b2) (w 0xa7c04c8a3c91e7 0x1ae429a82c50866 0x2c390859d0aca 0x2a04162c8f31132)))) (q (q (q (w 0x17e1bf805e9133 0x29fa479c39d0779 0x176406d48999132 0x12c43b840db8b86) (w 0x264c1ba84fb09f2 0xac12344b18c7a 0xe7c05b45d981b6 0x1dc605980da816f)) (q (w 0x28f615a816f0f8d 0x24a2055c08f0155 0x22ca53fc79b016e 0x8c453f88b381f2) (w 0x24a2333c66714ff 0x2a0611888b311c2 0x1f7a47ec61911f9 0x26322ecc2310bb2))) (q (q (w 0x4c426181270846 0x199c064840f0b0e 0x1bbc147826d0db6 0x2a02333c00b0b6e) (w 0x2a2e1188247016e 0x1c5413686db0cce 0x199e00586ef1132 0x1c82546c53b14ad)) (q (w 0x1aaa333c00b0cce 0x25c42cd4a8f84e2 0x2a4e1ac85069523 0x1aca54ac9f7059d) (w 0x3d44114a9784ca 0x2a6e039868a9533 0x21160ba82ed1089 0x1e841a98529049d))))))) (q (q (q (q (q (q (w 0x93e24d84b912aa 0x1ffc372847d0dc1 0x158418b82e286a7 0x2474100800f09da) (w 0x12442a1885908da 0xacc30b45618896 0x36c31488128fff 0x281a54ec0b70c53)) (q (w 0x1e8429482a70546 0x1d6a153c4b912aa 0x1a2254fc8410a1e 0x8244614aa186fa) (w 0x2a960ba89f49547 0x275a551caa30b21 0x1dac54149d7899a 0x2a9e03587ec8ed7))) (q (q (w 0x136e2c781f509b5 0x1282554c50f057e 0x55c22a84510896 0x13ec0ca82d90956) (w 0x12861098075111a 0x25f2446c5b50dc9 0x3dc515497d8b6a 0x2aae015815c9457)) (q (w 0x2ab606880cb0ba1 0x1d4a557c8990d41 0x9b444c4ab1890e 0x2ad624087449567) (w 0xfaa55bc4810d41 0x3d43b24ab98396 0x186e2e6861a9577 0x13d21f2c3e50825)))) (q (q (q (w 0x12e441e4abd86f6 0x1386270889c957f 0xec244ec49108d9 0x3442e4456d8ada) (w 0x28960b78a249583 0x2b0e2e489ab01b5 0x97a562c3330969 0x3445128ac78e1e)) (q (w 0x1482564c2310196 0x15c0c245218a3a 0x21e2565c46f08da 0x2542293c5230a4e) (w 0x2c37848798ace 0x130c41e49518dde 0xb942658886907b 0x2404005898c910f))) (q (q (w 0xd5c00d82fc959b 0xe2e1c5898c959f 0x1652388c5230e21 0x27bc1dd4ad189a6) (w 0x112c44e49ef90d2 0x15c181489d8a86 0xa4c53243038362 0x277624b89dc94cb)) (q (w 0x25e2569c3f30629 0xdfc2504ad58b72 0x186432f84b695af 0x2b662488452896f) (w 0x2b6e2ad85591365 0x1c5256ec39d0eb5 0x109c3dc4adf8016 0x257440b4ae1885a))))) (q (q (q (q (w 0x257624d853708a6 0x22260aa81511111 0x7040a88a3910b1 0x28e625c8a8c8383) (w 0x5540a880190145 0x26de19889b68147 0xc9a546c2590ec9 0x15941bc4ae38746)) (q (w 0x14ec25c845486f3 0x32572c155029e 0x3611880cf01ae 0x19a573c427064d) (w 0x9b43574067819e 0x2bae349887715d3 0x2bb60bd82f108c9 0x33c577c39b0761))) (q (q (w 0x2bce1be843a95e3 0x2bd62178429064d 0x144c1cc84a90f4d 0xec41fc88a88953) (w 0x92c13c81d10952 0x82254c2310fbe 0x1b4c57582a91226 0x741f783f9075a)) (q (w 0x22a606480190026 0x22c575caf30041 0x741548411026a 0x2baa57bc0190026) (w 0x2bae00c8013003a 0x10f436a85e50281 0x26c4575809b0862 0x8c44548af70da6)))) (q (q (q (w 0xca424084a90192 0x74009866515ea 0x8240c944a98032 0x22a613886ce8bcb) (w 0x199420f86c10952 0x1a4c0098019003a 0x12a45048ae88953 0x4c00e86530d26)) (q (w 0x1a1c45444a98032 0x12a634984a90d72 0x2a5a17ec35705f9 0x163a254c6930952) (w 0x135c0ba84610a1a 0x9b432884830952 0x4c34982710e1a 0x224a230c019003a))) (q (q (w 0x84573822d071a 0xeec2d480750cca 0xd34289865b061e 0x119423184cb099e) (w 0x120c230865705d2 0x9b4386865102ea 0x74254834904e2 0xeee34980190026)) (q (w 0x11860aa814f08d5 0x246a231c44f0992 0x7423b82f715c6 0x5540a880190026) (w 0x11ae447866a88cb 0x70442c89270fed 0x19aa254c1510032 0x7427884a90eca)))))) (q (q (q (q (q (w 0x144e1db80190026 0x5540a781bb08c5 0x121c01186528377 0x4c28984638e1a) (w 0x12a2289c019003a 0x3d41dd86c5076e 0x7423184f10a26 0x1732254c0190026)) (q (w 0x4c32945138566 0x1152343c019003a 0x222426182e50f8a 0x132c362854b08ca) (w 0x1dfc36a88b1099a 0xfe4369853b0552 0x53c343843b07de 0x12a4332837b02aa))) (q (q (w 0x121c00c801d0026 0x12a630d821488cb 0x7042aa88410cd5 0x16c43bf85850daa) (w 0x64009801d09e2 0xfe432941c18a6e 0x4c0e0861b8da6 0x11943678019003a)) (q (w 0x4c30d41c187de 0x7041548019003a 0x1d820e0c37b0876 0x8a232c2db095a) (w 0x3b4088461b890e 0x1dfe20f86648d0f 0x4c0e086c10016 0x1f1635c801d0032)))) (q (q (q (w 0x22260e0841f0d81 0x194444488450d79 0xeec3e281bb093e 0x4c27885370cd6) (w 0xb320ddc01d0032 0x21644bc80a305ee 0x16f40dd85430922 0x70436081510032)) (q (w 0xd761ae87f68377 0x6ec386861b0d71 0x6ee00e80130032 0x7400980190efd) (w 0x6ee0dd81c10d82 0x2b6c3d383f50af5 0xff423241c1895e 0x73c22f87a688cb))) (q (q (w 0x13d40f6850d0502 0x13344fa878b1082 0xe440104281890e 0x194409882130276) (w 0x8241368119022e 0x860dd831f09e2 0x13c4328853b15ad 0x9b432a870d090e)) (q (w 0x134c18a85f90282 0x1954154802109f2 0xfbc1fc83f707e2 0x121c1bd87f30876) (w 0xf344e1870d0ca6 0xc64191831f0796 0xa02010c1050376 0xdec32983f707e2))))) (q (q (q (q (w 0x107c4e1837b0876 0x15142a5870d0cd6 0xc7c16a82d3078e 0x3f40dd83190646) (w 0x34c2e740218042 0x35427942d5819a 0xf1e13186530ce2 0x13d414083350875)) (q (w 0x157422f83c706f6 0x2104328850d0a1e 0x11ec2668aa5110a 0x15142a5870d0cd6) (w 0x1c3a140c0210cda 0x5d403b88830fa6 0x1874429821513ae 0x13d40e785cb0c1e))) (q (q (w 0x856266837b137e 0x8541e3c41f1385 0x6ec18c8323063e 0xad415980210cda) (w 0xc8c18f83c6842b 0x10ea1e3c1bb0632 0xdec0888653075a 0x127e010866d0e0e)) (q (w 0x644108802f0ecd 0x96407880ed04e6 0x1c1c159849f04aa 0xf1c010866d00ee) (w 0x8623c84930ca2 0x11cc236820109d9 0xb5c27880210403 0x16340dd831f05a6)))) (q (q (q (w 0x11ec10a40218502 0x2a9210ac0210cd6 0x9bc328825588fe 0x85434c80210cd6) (w 0x6ec18c8323063e 0x11dc0b6819e8043 0x165433584cb0a96 0x8416982d70f6a)) (q (w 0x10c432b40218376 0x9c44d140218042 0xc64010890101ea 0x67e0dd8323063e) (w 0x77c22a81d903b5 0x1c9c248846a83b3 0xb4416b84f10a6e 0x84480800b072e))) (q (q (w 0x6ec1918319063e 0x24042318653033e 0xc8c18f83190042 0x122c3a740218376) (w 0x76e06585c6833f 0x18ea0efc3f90eb1 0xfec220421585ce 0xbdc270428186e6)) (q (w 0x118e2dd8552878f 0x11ae2a5836308d9 0x2062239c0cb1581 0x2744284449f80c6) (w 0x13ce1488a2489c3 0x16c0c5884f0235 0xcae19582e08237 0x14ec51c89d507b9)))))))))) (q (q (q (w 0x65e1b681968a1b 0x154e29b844b15b1 0x15760e681cb0499 0x7f6225854103f9) (w 0x30601c80c105a5 0x15061fc84750881 0xf8c1ac833b0f71 0x288443983c08c37)) (q (w 0x1244225854301ea 0x102421687b88c3b 0x16342a68773036a 0x1bf44a8859d0aca) (w 0x25442618ae08ce3 0x1ac2338c6710dfa 0x1dfe37e87738552 0x1dfc37c88510ac1))) (w 0x19c4138869700ee 0x158637e826f0dae 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,215419098104922177101034045444),(3,1324114371378741267),(4,138554573168781),(5,16979255381),(6,25995041347459373445849094),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496881),(17,66527433515093),(29,1099005867595169941),(38,792725353370058887),(40,1040433780048076967),(44,7305658333200229924999),(47,508963937195270151),(48,184661330094096391),(51,1787975784867209222),(60,2576118585124475645575046105284614),(70,9445818437715709345954),(74,7674777876554807648392),(75,9076838540038198648975),(76,1148557009912176828),(81,1108013067185864867),(85,936828446482432135),(88,936861434247258248),(90,75264155684703894810968198),(91,712723),(93,1148557008704086178),(94,628947897750361596845895303334),(96,7342610376390283010182),(97,75566940623001156773642395),(98,14363025563),(99,968371786755506323),(108,1918569481602930360324),(109,3099161102320341663748),(110,3099287203109908037636),(111,53332153114644),(113,990895282383364229),(114,84122639433780),(119,436896998315204629),(121,68726724976693),(127,1117010915222388856),(141,65287639629436765950222345),(142,468412297619251205),(144,9335043388883439091857),(161,490925898380771374),(163,1148557009375518910),(164,16980517069),(165,140203907317905),(166,1153045214430691535),(174,1315075283132653572),(175,1315079681447600132),(181,810742502202318980),(190,4095668111361614233652),(194,95668787273862),(203,4575301489820661661777),(205,11879637126),(206,441403896880578610),(207,1117024657037140009),(208,549493036447842323),(210,68723436593172),(212,69827176489039),(214,1153060609002537147),(216,140203907670214),(218,140754468946125),(219,220455974060076),(221,1335409),(223,69827377619015),(224,2535581007851702181249265651105838),(226,17593863929875),(227,102266259734690),(235,73753182904654541010378920),(236,9003029042445480730772),(237,14499379546461262888964),(239,9372080965826292457557),(240,89618654298214),(247,3355828239),(249,16980517084),(254,9187550532977522884710),(255,57181517258799),(256,628947897750361596845895565510),(261,1783457341564592145),(266,1824007332947394631),(267,68725584339012),(271,1085481871150817420),(286,14429888659),(288,102266662445202),(295,77380587629368028023193768),(298,69826572509225),(299,5192923329947888935604138980835496),(309,136905171460193),(313,508933148923707417),(318,56630687997977),(319,30829748429675369062522886),(320,68725986926624),(324,1144046262788087982),(325,9076897086833086128283),(326,1022421581635739802),(335,139100905914530),(338,12685000866),(339,77380587606848380014919848),(341,103915996954786),(349,16980517095),(351,8523505726),(353,1148517422460141730),(354,76473081297118850762317849),(358,9187491977934352736390),(360,887298196832829572),(361,896305396087570564),(362,1824004580007124998),(363,124804368744580),(369,13691822212),(375,5839142919),(378,57181517570055),(381,936845491127328910),(382,126457864577158),(383,563000537063768090),(385,140203907670151),(394,224306412503116),(396,923326993851793540),(397,414377898519330841),(398,572025877991931983),(399,932334193106534532),(400,68723436593188),(401,986377388634980484),(402,2662693),(403,119860593524899),(405,1459212464192790532),(411,563003285440184340),(414,9445872500154570481852),(424,4685968438515362029638),(425,131956831748201),(426,69826572378191),(430,14362927238),(439,76473561164703736517353582),(444,140204713058492),(449,33853465129440271045066768),(453,8302016732800855711828),(456,72543814246061062355009672),(457,38387527064138660698177552),(464,14647120165776485146642),(467,119861130453138),(477,10939588632),(479,5839167495),(483,9076883579334148415695),(494,1099010816069132484),(495,3542193743102302847003),(496,572007736318509082),(498,1135030266232406171),(500,76775054650753708889129102),(501,4686017992406793510960),(512,5838979091),(513,2515249074903823188992562502352900),(538,74357940935341591244529842),(548,27112816739),(552,129757942939812),(555,2140029502325107499012),(559,62129319985231),(560,134155989524643),(561,1121531563522007256),(562,68727060734029),(563,9003056067342384013476),(564,508963939007643716),(565,8560329705974398574790),(568,1071984270166769830),(569,1787958190802116614),(570,68725181653069),(588,1139538264241578153),(591,2147688455),(592,5030641768986533322563523849822225),(593,68726724984891),(594,138546787024920),(595,4169450606598088532013),(596,2140043014223769698320),(600,980486898678226526699266719785),(603,4575283464424686731308),(611,9003029034199143522468),(612,1135039063399170220),(616,34156250045217882449068076),(621,110621398517234025747824703),(624,5192893617573409778599405383106694),(630,1144046262788145326),(631,1144045712428351662),(633,309503447895647244559117860868),(640,13691822229),(646,9335137998565105303721),(649,1751970078263722028),(650,495453140527923222),(656,134702926627003),(658,112713163833498),(659,135802438254779),(672,563003285440143392),(681,136904701411492),(686,29140346839060),(688,9187518979185648082996),(689,88255421988844984502124548),(693,136354543009912),(694,414377898989232148),(695,1144052860663316666),(697,74357830281905344559308966),(704,544997684701659216),(707,1153060608667254972),(709,46733271146521),(717,9445881522749001294014),(719,981897982156013608),(725,508967238012370989),(737,213856219611140),(738,391851653038546966),(739,216055242866692),(740,218254266122244),(741,217707194990636),(742,213858904293420),(743,222652312633348),(744,224851335888900),(745,81919790981188),(746,9445849990953130721400),(747,490949539155984452),(748,3099323249499515797510),(749,1148554810352263394),(750,468430992672219143),(751,3837197513300155637768),(753,3252503),(754,797194311400996872),(755,3350807),(756,3219739),(757,3318043),(758,10847144917140509089798),(763,3318049),(764,3350817),(766,3219749),(767,3252517),(769,3350821),(770,3186983),(772,3252519),(773,30829305680793252013326340),(774,3350823),(775,216057927548972),(776,213861052039244),(777,38083487882362272186679300),(778,216060075294796),(779,222105241501740),(780,224854020571180),(781,121510062096436),(782,136904700518425),(783,139646432870424),(785,279801652587444636142385905670),(786,3350845),(787,1837521980522930254),(788,168797335660604134706836356310732061687814),(789,126455112474729),(792,4169432579004164341805),(794,3252549),(795,3318085),(796,220458121805900),(797,222657145061452),(798,217709342736460),(799,26643054691),(800,27381252195),(801,9334935305787561263156),(802,1787946645930016772),(803,9445746394416664862917),(804,83572547723273),(806,436895898468458528),(807,12819202210),(808,756685010740740136),(809,80273342496852),(810,1134987379439861884),(811,1143994578694602878),(813,1080944183911415920),(818,963850593599782998),(819,9372085527155850346583),(821,1035908187637710950),(822,684627416702812184),(823,1008886589873487968),(824,1148554806257745972),(825,62126970707985),(827,73752813807623138194727004),(830,18135842856281024290144260),(835,13745237680136),(840,563017030140862524),(844,1117012568181407864),(849,391859898503315476),(854,104466155225230),(856,139104932995260),(858,9445818464106941522125),(859,137451571470517),(861,114905944997896),(863,47831507476500),(865,633902075796053850299794063534),(867,4685977453961423273988),(868,628949711360505988119847665819),(870,14832672933),(872,4132561606655657492524),(876,8855473082259450224692),(881,47834460266516),(886,544997684566949905),(891,46734747271173),(896,4169432557562009690129),(897,604171565363247440830805516309),(898,3136320334185749331972),(899,508963939007627272),(900,382843355748802580),(901,102266460979345),(902,1116972980930379896),(903,218254736023556),(904,1130522268155822230),(908,136351522816025),(915,76171329727821077353693380),(921,4686026999605779816518),(926,132503634845858),(931,7383104139014942495836986222895145),(932,1148550411634221218),(933,1067415241073745991),(934,76473561164703735578198178),(941,6912925778),(942,8523849790),(943,5839167510),(944,563009333223923780),(945,468430990793293846),(946,6912925718),(947,314454301247743588044143378436),(948,391859900382445593),(949,5838651399),(950,4161183766),(951,1148557009912430812),(952,3099161103420054618116),(953,16980582641),(954,1085497814404792372),(955,1067452076055724084),(956,130300450308180),(957,141303955292256),(958,68726054076475),(960,141295700902008),(961,33854018585810625662386222),(962,10268639272),(963,17114833116),(964,5839167558),(965,4464621033075656753200),(966,1139543212446990532),(967,8053391384),(968,69826371051542),(969,69827377291287),(970,12147032088),(971,9445881522748867059900),(972,3172948079714691497988),(973,3557064724),(974,136905774579798),(975,136905640345652),(976,1153060609002799292),(977,10268082216),(978,4686017992406457778224),(979,3320765255823988736044),(980,1153060609002676412),(981,47834460618772),(982,9297843613625530097688),(983,8523571262),(984,131948911853592),(985,10773281374154447331332),(986,69826572509246),(987,468396903785209861),(988,981897982156111924),(989,73753035303646265017843804),(990,69827377725500),(991,73753330478607133639844046),(992,16711491608),(993,14831853648),(995,4161183782),(996,4094124070),(997,31434395815928970195705864),(998,47830433693704),(999,274751466596843564),(1000,109414628261968),(1002,11207589910),(1003,4026966052),(1004,1139548160853287132),(1005,1139538264241840292),(1006,126457663250575),(1007,4026966036),(1008,508960090381033489),(1009,130300651741276),(1010,69827377856604),(1011,7584096348),(1012,16710795304),(1013,76473634987712128990462130),(1014,238708374114467845),(1015,12818227238),(1016,90713266470932),(1017,7584096288),(1018,9408979020804318355618),(1019,117661570228358),(1020,4612194985665400275021),(1021,563017029469773901),(1022,62128917282848),(1023,1819524072674279468),(1024,563000534983155732),(1025,54432000286740),(1026,9445818464106941358256),(1027,50583239294981),(1028,508960088904769544),(1029,508960088904769561),(1030,5839044633),(1031,3557081110),(1032,62128916733969),(1033,468400752277233669),(1034,8523404687681248616600),(1035,1121526065158439108),(1037,563009333223923732),(1038,140750106255527),(1039,68725651431484),(1040,563003285440069692),(1041,436871705521209361),(1042,8892402627796626964589),(1043,563017029805252677),(1044,4132561614353581309996),(1045,18135842874295424141901830),(1046,105011884277870),(1047,46732801245209),(1048,4612122915425703338009),(1049,468418346409599001),(1050,382835108740366361),(1051,544992182982221832),(1052,92368640614409),(1053,508967237542346793),(1054,16980385997),(1055,436895898602676292),(1056,69827176570983),(1057,68725986992160),(1058,56630687637529),(1059,5838782483),(1060,7895855029175781105673),(1061,9445881522749001547966),(1062,508929300431577105),(1065,6509764625),(1066,563017031214342189),(1067,563012082338537504),(1069,990895283725566097),(1070,554003234286264358),(1071,1116994974048518160),(1072,38387490413869084560539692),(1073,57181517570086),(1074,495453140528185385),(1075,1080930438069157912),(1076,8523849838),(1077,1153045214162190541),(1078,9076870067985173766183),(1079,508963937061052424),(1080,279250666902462485),(1082,57181517570089),(1083,468427692124217361),(1084,1153060607593504956),(1085,120958897053844),(1086,1099002567047020653),(1087,1153060609606951100),(1088,1080990362929848404),(1089,468418346275381273),(1090,69827377897575),(1091,5030646720749089049756153724919879),(1093,1085494518219325606),(1094,1157564203730337832),(1096,9445818464105330507885),(1097,9445818464105330745520),(1098,1153060607593136290),(1099,76473561092628546199601261),(1100,1139537711398584407),(1101,1080943081043664937),(1102,136905171460294),(1103,69827377872958),(1104,1130537662727880868),(1105,4575283472122610548780),(1106,1842020082055028757),(1107,4160954387),(1109,53332421550112),(1110,563017029335531597),(1111,136353871921272),(1112,5132053810960900509428407214080080),(1113,47832111587335),(1114,1144034165945630846),(1115,1067415241476603984),(1116,140754602655920),(1117,22542136057878),(1118,132504305901737),(1119,572025878663061589),(1120,567488191758975020),(1121,140750106263615),(1122,139648245415976),(1123,68725651243067),(1124,69827176046639),(1125,8523227183),(1126,1148557009576886460),(1127,9445876983410548113534),(1128,140203907317936),(1129,4132331908230449299472),(1130,222657547345936),(1131,27491079413798),(1132,1099005315826131108),(1133,68725651152941),(1134,382828510462550021),(1135,77380661380308928101482672),(1136,1040443),(1137,141295700902000),(1138,572024229395554336),(1139,468427692862652424),(1140,3099287204209620992004),(1141,22542136057876),(1142,67076786634771),(1143,22542136057863),(1144,8264952076524132671509),(1145,6107619350),(1146,12818833530),(1147,8117414150535740702804),(1148,8523726907),(1149,8855247886883912065045),(1150,33854018585804027250196524),(1151,76473450268042321884119185),(1152,981902380337037398),(1153,468430988847120409),(1154,1139547059999326328),(1155,633897237842002364171157372980),(1156,1153054008510218385),(1157,936845489248256133),(1158,8154384215269987958924),(1159,1837538475210555468),(1160,14429438036),(1161,990904630581035153),(1162,7423673909982550660257605573017646),(1163,3320796782121629925382),(1164,120409140920460),(1166,74357498236005667501834374),(1167,936845491261546636),(1168,1144046262788169902),(1169,6510207008),(1170,255033179362054345897000714244),(1171,140204444541135),(1172,38385534833790349327089670),(1173,127556503502957),(1174,1842018978516606982),(1175,1783474936301060167),(1176,4169450606599229276177),(1177,9297915671219568025640),(1178,1099002564899086405),(1179,68726725238869),(1180,9003096603038974386349),(1181,131952670613609),(1182,1099008067021627556),(1183,136905037242564),(1184,69827176570959),(1185,68725986992208),(1186,161084493905996),(1187,508963937866604583),(1188,139104395952316),(1189,1126036811544150194),(1190,73751153519583464705507476),(1191,67076786634805),(1192,139102583685172),(1193,77380587606848379209236642),(1194,1153060609606951132),(1195,9076870068535266394247),(1196,1044956623343747236),(1197,8523368657784919343254),(1198,75264524619575474135564420),(1199,140754468831452),(1200,140754468872412),(1201,9445872513900345131181),(1202,69826572345423),(1203,4021858607171692167176),(1204,9335178535359059959996),(1205,1153060607593390268),(1206,9445854496202495418584),(1207,9445854496203099398360),(1208,140204712648866),(1209,628947897750361596845895499911),(1210,9187577559523157352663),(1211,1139543212446990500),(1212,140754200355032),(1213,572025879736934462),(1214,9335137998565172445353),(1215,307043285955930541509908742220),(1216,572024230469156911),(1217,1085480221950484616),(1218,468400752277356569),(1219,47834460495897),(1220,9335178535360133562461),(1221,5838782486),(1222,119860593524820),(1223,1144046262788145329),(1224,47834460635158),(1225,1783487578738401321),(1226,71939646596776409689276550),(1227,4685878361574743728172),(1228,5839167513),(1229,5192923329041194570895913798467746),(1230,10256777048638680662034),(1231,139104396083420),(1232,1842018980395655174),(1233,981897982155882520),(1234,131956831363177),(1235,5838979097),(1236,1080925486777049109),(1237,1783494178157273166),(1238,563017029805056045),(1239,1121515609998917656),(1241,37783101318059662709833774),(1242,9003074085040837722309),(1243,57180846399558),(1244,1116976830227726456),(1245,1623493642813708484612),(1246,3837206520499544596488),(1247,508967238012510256),(1248,436871705521192977),(1249,1008926177124515936),(1250,140750240579633),(1251,4169459613796068098093),(1252,1139532215585275928),(1253,490949539357368390),(1254,2292169807571370176393482675994628),(1255,76171329727821077353693316),(1257,609138741206458775317888958598),(1259,4685981958661636169750),(1260,5839142991),(1261,4990069519723467428909853051265186),(1262,626473529050466815860102471842),(1263,69825901010991),(1264,77380661434355422500454590),(1265,9445746396616157954201),(1266,38388006877664403509452853),(1267,13745371906055),(1268,8560329705974398263431),(1269,1918569482702643314692),(1270,9445854489055132827800),(1271,70126220681077911466991698),(1272,37782363340203724858834988),(1273,47832916992025),(1275,9445872508948784226466),(1276,9076870068535266394151),(1277,69827377856572),(1278,2576175538225075449395465706487852),(1279,567488191758958631),(1280,2140029502324100751364),(1281,459421593857802316),(1282,238718270792957957),(1283,73753182904654541010337960),(1284,56629010014249),(1285,572025878327517269),(1286,255033179472752825838554259477),(1287,382835107062530056),(1288,468430989316923400),(1289,1139548161054703836),(1290,311987186287233942722688786454),(1291,4685981958111477760041),(1292,631419546256495266526410383522),(1293,56628405936150),(1294,68727060832341),(1295,29139809763333),(1296,5838782489),(1297,558479892791279660),(1298,2140020493476518051844),(1299,140754468454576),(1300,46732801286149),(1301,218258896773124),(1302,90715413979161),(1303,120956212314173),(1304,558479892791279653),(1305,558480992504234021),(1306,468427692258238472),(1307,120958896726156),(1308,139104396042404),(1309,9445872513900344991932),(1310,69822545518633),(1311,140204713083100),(1312,1153024870512427170),(1313,391859900382519321),(1314,76772102775329063059005460),(1315,140199007617064),(1316,382835108136296470),(1317,8892407130847169839230),(1318,136904633532440),(1319,851279296895164548),(1320,8855247895680609230900),(1321,76473561164703736450613410),(1322,70126220505415532142714902),(1323,1099010816069132452),(1324,53331615809553),(1325,74357498236005665488289863),(1326,609138741206458775317888958597),(1327,76473118397801174584852612),(1328,76473118397801174584852615),(1329,508933148923691016),(1330,562979093835259945),(1331,14027366532),(1332,1035951067718557792),(1333,1035926878462746676),(1334,508950742921715737),(1335,1080962874736451636),(1336,9408979022453518598306),(1337,797199263834374241),(1338,1139534415615606868),(1339,572007736318550042),(1340,3763527633344072458260),(1341,4685932409715658268676),(1342,1044962115666501657),(1343,4685864839779201654804),(1344,4685864837029617246226),(1345,5838880775),(1346,9445818464106941382801),(1347,252566063848074814472298053636),(1348,215419098215602639894023913476),(1349,572004985458827305),(1350,56630687817767),(1351,139654687866904),(1352,9445881522749001293986),(1353,9445818464107209810096),(1354,9445872508948918534306),(1356,436896995362414609),(1357,1116971880478351369),(1358,168797335721508309666735604171304272568326),(1359,69826572509271),(1360,1080943082923106385),(1361,9445579712296412626993),(1363,238713322386694149),(1364,13503588680687564775502),(1365,1315075283132653589),(1366,1842001386330562566),(1367,9334863232799689334808),(1368,1144046255204147305),(1369,1139537711398723671),(1370,1144040757646008425),(1371,1035911485299957784),(1372,38387859393796452441759781),(1373,6912925721),(1374,508967238281003105),(1375,16980517089),(1377,309513120224451282288920018948),(1378,1639371844329447468),(1379,1787956542407122948),(1380,119988027657779468155691029),(1381,74357719601440902301991080),(1382,1139530566855147724),(1383,1035947775090065607),(1384,69826572312638),(1385,15053106167432971141196),(1386,1121528813870391512),(1387,614092012815738930976992337937),(1389,4612240023311276949550),(1390,6912958551),(1391,139103254085719),(1394,139104395755683),(1396,10939998248),(1398,60480119693319),(1399,50583239294995),(1400,50583239565331),(1401,6510313489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595794,get4 s2595794 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595794 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5c37a8485116d 0x19c437f86d904de 0x1ac437c837b0ac2 0x28423bfc6fd0552) (w 0x155441682cf0412 0x1ac436c877f0b06 0x1bd424286710dfe 0x1a5c03b82a90ac2)) (q (w 0x1e7c37e85b104e2 0x19ea2b0c26f0dae 0x254437e4671950a 0x15862b086f3083e) (w 0x25e2358c40f0299 0x1e8c34b477f8792 0xd861b087dc8f3f 0x1f161bd89430ac1))) (q (q (w 0x1bec422861d0de9 0x9c434b826f0dae 0x29cc167461d8df6 0x187630e86f08fa7) (w 0x28923eec2a5059d 0x10c430e4819846e 0x1bfc2a78a7c909f 0x1a5c42286f5109e)) (q (w 0x1bec13786d704e2 0x1b5c42286f512f2 0x1bec138869704de 0xacc15a87ce8a9f) (w 0x118c3f386f890a3 0x153c37885450a6e 0xfe4377454f8df6 0x281a439c56110b3)))) (q (q (q (w 0x222627a81b90956 0x153e37d88730a9d 0x250c1b4837d0ce1 0x16ec2b088690996) (w 0x1bec2a785510dde 0x1d722a7c84f0dfe 0xa3c48445518562 0x213e10884fa8ce3)) (q (w 0x1be437d87c50ddd 0x122c427454f8a9e 0x11bc02b835c8f8b 0x150c248844b113a) (w 0x11bc02b819a86bb 0x16f43bf405788da 0x153c20f86f28337 0x31606286c88a9f))) (q (q (w 0x8a2a7c54f0c39 0x1b262a7861d891a 0x1bfa427c48f1009 0x1b2437888738862) (w 0x87414f89f68d93 0xf1e2a583c6911f 0x172244ec13f0229 0x10ea454c06d00c6)) (q (w 0x143436b48b786d2 0x1436535848d0972 0xc0e0d883030fed 0x223a48dc41f0de1) (w 0x1524548488f8b6a 0xac1d945498b42 0x20fa4d8c15f05be 0x123c1e3483f85b6))))) (q (q (q (q (w 0x136e26d8592878f 0xdac2c7834f0611 0x27461b5843a8b1f 0x9e42bb817d10d1) (w 0x1ef63ae817d8f7a 0x124c4f449d58aae 0x16a427749e98896 0x256a277c5050a16)) (q (w 0x15342a7495b85f2 0x31e09580c68a9f 0x4ae187832b0619 0xdec4bd8ad112fd) (w 0x1ebc37a86f90db2 0x27de04780ac93eb 0x126622584930931 0xde01b834305c5))) (q (q (w 0x1e6a0edc0d103b5 0x1fb63f680d1004e 0xae638582b90d59 0x53c0dd8a390d95) (w 0x24e629f89388d5b 0x1b2a32dc0210cb5 0xe8c3f546cb8376 0x14fc0b384c68fd7)) (q (w 0x384073865a898f 0x1a6c005869c9423 0x1b6c00586dc94e7 0x24ec0cf86e6950b) (w 0x24ee5278134833f 0x1bbc37d80230de1 0x1c74005872a9523 0xd1c1a1893e952f)))) (q (q (q (w 0xe641fa82fe8687 0x15ec13c814285ff 0x7b428785770287 0x3d44d38a21077a) (w 0x108c3d4898c868f 0x16cc0058419055a 0x28e2552c1051132 0x1b3625c83dd0d9a)) (q (w 0xbba0fec49103f9 0x19dc1294ac18a2e 0x3541d686b30a7e 0x5540a781530192) (w 0x17b412f415585b2 0xb742eb45ed84ba 0x185c4db85cf0fca 0x1d6c1ce84d910c2))) (q (q (w 0xbd43ae82b3016e 0xcbc4e542f585da 0x21a22ebc9b70fca 0x6ec0f0467783ea) (w 0x78657286ca8377 0x3020fec45903f9 0x8fc06340c1829e 0x118e29b8462818f)) (q (w 0xe2a127c537049d 0x148c4ee438b870a 0x11ae17b846a8a47 0x240a153c5b5054d) (w 0x14ec12b4903890a 0x26de23f89d684af 0x12c237bc0d70ded 0x61c56b44b18916)))))) (q (q (q (q (q (w 0x128624584a09397 0x1aa24ebc4810e85 0x1bf2371c00b0dc6 0x2b2a4eec6a901aa) (w 0x7e6282846f03f2 0x1d4256bc26313b9 0x5432d4ad9890e 0x58c508894c95c3)) (q (w 0x8bc1188a6f0a7e 0x29da4a6c54d033e 0x17ac31d89ab023e 0x146415984490c7e) (w 0x5fc423894d04b6 0x1164365839702da 0x26942a6819f0aae 0x2536011800b15b2))) (q (q (w 0x27ba501ca030a31 0x1fec4d28479129a 0x2c56c831d0aae 0x27ba4a6c3970046) (w 0x2b64558894d0302 0x1534005819f134a 0x25360118479072e 0x229400380790f55)) (q (w 0xe5c4ec82310c1a 0x183624686e880f3 0x197c3f289ad0969 0x35c06789a11586) (w 0x2e448b48a58aae 0xc041fa89911406 0x1fec1cb87ab0762 0x19a426d40b98046)))) (q (q (q (w 0xc742ab80b8935b 0x231435540b9872e 0x12342128999118b 0x22943d149d98046) (w 0x8c24689ef8172 0x155c3fd8397063a 0x98c05c88a50d2e 0xe5c18e845909e2)) (q (w 0xefc4cc85570ff6 0x22964ec8425129a 0x1fec45289ef0d29 0x12344ec8557063a) (w 0xefc22c84f1072e 0x8c212894d1332 0x229648789ac877f 0xefc011826d0c19))) (q (q (w 0x2b5c371490f8016 0xefc011860d121e 0x9a435043bf8016 0x2e403c892d14d6) (w 0x2294246862b05de 0xe5c18e85570ff6 0xefc55a800b13ae 0x253427880230902)) (q (w 0x74c3eb4079884a 0x1f9205cc29313f6 0x184432589b307fe 0x44c078892c84d3) (w 0xdcc326431d822a 0x174449681c4877f 0x71618e806d00c6 0xc7620782ad0269))))) (q (q (q (q (w 0x972326c8d7031d 0x21fa13dc27b04f2 0x14ec2da84b91142 0xa9404481328dc7) (w 0x7e23fdc2bd0c9e 0x152c0b4816314ce 0x123c1ee8a570896 0x126c4ba41f98a7e)) (q (w 0x1c940058716914b 0xd361a6886891af 0x296a487c26f0dd1 0x1cb24bac30d001e) (w 0x9c43548845083e 0x1dec4bc49ad921e 0x26b64d68743086e 0x1c7c52182670ac1))) (q (q (w 0x243c4d683c90e5a 0x8022b0c2710d52 0x5d43b1490f8fee 0x4fc34647638906) (w 0x275e22e8790935b 0x27662b080790ea9 0x3be4ec80ef0e71 0x8c3d583010f11)) (q (w 0x1aa2077c0ef0eaa 0x8c30680ef04da 0x1541f440ef8eaa 0xd7c04b82030fee) (w 0x3c4e740978512 0x112c100891d062e 0x1aa204bc0970407 0x3be077899904e2)))) (q (q (q (w 0x60c2388053040d 0x1ec32a4053891e 0x16a446f407f80fe 0x14cc2cc89728603) (w 0xd7e2a580170482 0xec41cc839b122d 0xe641f043e9876a 0xfd41fe838287c3)) (q (w 0x265c2f3899c8a67 0x145c1cc839b062a 0x179e1f989d48b33 0x2292306c2e711cd) (w 0x249c18147ab8a6e 0xc5425a8936914b 0x50c3f248df8cbe 0x235430041438aae))) (q (q (w 0x1b262c686c891cf 0x22f40b0803703c5 0xcbc2bb48bd897a 0x232197c3fb0876) (w 0xb6c441408d8b6a 0x1c662a78718926f 0xfa428a87b713d5 0x132c37a8aed02ea)) (q (w 0x223c4e885070d9a 0xfbc30d853b0972 0x16d4246871903e6 0x1bec36b86ef0d66) (w 0x21442c945158a9e 0x1ef22c9c57703aa 0x1bf42ab86ef07f2 0x1bcc37786c90dfe))))))) (q (q (q (q (q (q (w 0x1b261b989368c37 0x145c1da885110e1 0xfe42a088ad0666 0x186a2a0c1d50aae) (w 0x145637986d70a2a 0x132c11c87d508ed 0xb9445889eb01b2 0x14ec154806f00ca)) (q (w 0x112c37e87070612 0xfbc1fc83ad0a96 0xdec12a843b0dea 0x1944b2870481b3) (w 0x1c1c1d983f700de 0x5ac43e461b876a 0x134c3d381c90f8a 0xaa445880e309aa))) (q (q (w 0xfc422586fd0a76 0x10ec37a83ef07f2 0xdec36b825511c2 0x1bf429d89ca81c7) (w 0x10ec07183f90cf6 0x36430d82d905b6 0x2a443778275020a 0x153c37d86d714a2)) (q (w 0x145437c86f306f6 0x38e25787c481b3 0x294454880d910e5 0x3662a786fb0a2a) (w 0x265a257c4330605 0x14561bd84d301c6 0x50a30dca7d0d2d 0x20a233dc3f9056a)))) (q (q (q (w 0x15ec3f281d513a2 0x15043cf46d78aae 0x3640c384f10dae 0x155c2bd87e50dde) (w 0x27e43e445418de6 0x26cc2a5844b0926 0x150437c86d909aa 0x15ec3f2889f0996)) (q (w 0x1ebc4e880d90aae 0x1f4422645418de6 0x1b642a5844b08da 0x143c41f46d78996) (w 0x1b5c4bf86ff8b22 0x1bf43d786ef0a76 0x27d238cc6f906f6 0x1c6424986d90dfe))) (q (q (w 0x274437780d914de 0x1504379854f0df6 0x8a448346ff8956 0x143c2c884cb0b6a) (w 0x1bfc27886fd01b2 0x1964259479f8a82 0x13c43cf883f0c22 0x1ebc4e886ef0dfe)) (q (w 0x245a259c5410de6 0x245a2eec0b30bba 0x98412e817b0472 0x113424084470bba) (w 0xb6424e853b0c86 0x3641d883af0eee 0x1bf42a786fb0dde 0x94382417b89e2))))) (q (q (q (q (w 0x111e184830d06e6 0xb9422e888b0de9 0xca43c1445d82da 0x153c37d850d0902) (w 0x1174223450d89e2 0x11c48b83e90a1a 0x96c12e859103e2 0x5ec28b850f0736)) (q (w 0x1bcc3d789d10dde 0x1faa0bdc5410dfa 0x5b43dc825b045e 0x11b423784c305ee) (w 0x112c249853b0e32 0x160426586d90a96 0x5ec37c8a6f06f6 0x3642a086fd0966))) (q (q (w 0x1bcc2a786fb13a2 0x127445b897c82f7 0x1bf437c86f30eee 0x1bcc33d87e701b2) (w 0x276a0bdc6ef02f6 0x152c225849914a6 0x121c53587770a76 0x1bec359847914de)) (q (w 0x1bf2117c6fd0a9e 0x1bbc37983f9133e 0x1dd2223c17b07de 0x5ec377844707f2) (w 0x73c25b44478de6 0x1e2c47c8581056a 0x1bd422ec6d913ea 0xfe411783f70926)))) (q (q (q (w 0x3640bd83ef0dde 0x1be41bd854f0df6 0x1172259c6f3088e 0xdec2a786fb08b2) (w 0x73c4df445d8df2 0xdec25584b70dae 0xacc37e853b0df2 0xbdc3dc44b7856a)) (q (w 0x132c36b846d0986 0xdec21484b70b02 0x152c37e853b0df2 0x1bec22e86f50896) (w 0x30409844b78a9e 0xb643f5812911b2 0x14418487b9053e 0x11bc17282f702fe))) (q (q (w 0x25fc26184cb08da 0x126425b8ad10e32 0x1bd42a589e90896 0xfdc359853b08ba) (w 0xfe411786fd07e2 0x3640bd83ef0dde 0x1bcc22386f906f6 0x129c4fd40518966)) (q (w 0xcbc060c9b3132e 0x179c15982b506aa 0x1be4537837b0eba 0x4a62a786fb0aae) (w 0x186a0bdca8d10c5 0x61c37a84970f46 0x1d74094817b01b2 0x14437889510dfa)))))) (q (q (q (q (q (w 0x61c3d141298de6 0x4a423c8a6b0c36 0x153c37d80510de2 0x9b406c405181b2) (w 0x1bf41a3869681b3 0x1bf442c83b712a2 0x36437983b712a2 0x1bc4028887281b3)) (q (w 0x1b4188405181b2 0x4a607889e681b3 0x1bec37780791235 0x12a2028c0510a9e) (w 0x5ee27a84f9039e 0x19320e7c7050765 0x994028422f82de 0x8b44248836868f))) (q (q (w 0xaac02844478412 0x101420589008557 0x129e151805088bb 0xa92198c331104d) (w 0x108448044a98d7a 0x123c49c44b3882e 0xacc14144b78896 0x22ca141c55f046e)) (q (w 0xaf4152450d9582 0xafc4b289968a83 0x153e3998840857f 0x1c7a2afc2391031) (w 0x179e39685dd81de 0x1b0a308c26700a1 0xb2432782bd097a 0x13fe27f81d68c37)))) (q (q (q (w 0x13fc321c82d059d 0x112c26584e3054a 0x20c436d464d84d6 0x23f233dc6df0dba) (w 0x4240c8469790c2 0x3b407889290f36 0x5d43e38a1b0566 0x1d7419789968d67)) (q (w 0x7da361c5570172 0x7bc26c817903fe 0x1fb43874179856a 0x7de46581f689b3) (w 0x28c236bc291118d 0x97c12e827b03da 0xd961b2813c84f7 0xec20d0c2350341))) (q (q (w 0xf8c222423593e2 0x1cbc03c8720888b 0x240403c898c8db3 0x111622283268ddf) (w 0x1bc639280790e2d 0x142a379c2a91211 0x16d424784b9111e 0x1be61f781f28deb)) (q (w 0xa4c4fd81d30499 0x1cf4152887a8df7 0x2b7c391421d843a 0x1bfe1fd89fc8dfb) (w 0x2b2a166c0170599 0x3a40dc801713a6 0x112c2a1803902d6 0x169427647058922))))) (q (q (q (q (w 0xd9c17d47198b76 0xd9e0dc892109da 0x150c56582890405 0x16e4248844b0a6e) (w 0x5aa2d1c9790b46 0x16c44bc45b98372 0x1dd612087ea8e67 0x126429186cd12a9)) (q (w 0x1dde366824e8a47 0xb8c2278169140d 0x1fdc18b87270992 0x11bc23681b90306) (w 0x15ba3c5c44b1596 0xa9414d83ed09d2 0x4be09781350186 0xce438c850b09d9))) (q (q (w 0xf40dc82e3062e 0x14dc40b81d7140e 0xa6e1e2820283af 0x20aa19cc5370eed) (w 0x281a1f6c2490196 0x122c27a456f8992 0xc5c007890e8eef 0x154c39381dd02d6)) (q (w 0x112c29b8543127e 0x158439c47278922 0x15bc1a087268ac3 0x273a2b7c1b9140e) (w 0x4044ad4727802a 0x1024208898c8f3f 0x2c41880ee8f47 0x1a8e06a86a28f73)))) (q (q (q (w 0x1443978a430d55 0x1f1613786eb04ce 0xf3c2d18ad50add 0x15be248844b0a6e) (w 0x1cea1f2c3e50259 0x3bc1cb856f066e 0x99c137872f0016 0x25744e743378f8a)) (q (w 0x1564497456f85c6 0x3bc1cb85190f12 0x116432083290016 0x8c417780671342) (w 0xe5c1338051066e 0x3c2b743378e5e 0xcdc24889d30b47 0x150c22581fd0a6e))) (q (q (w 0x1cbc133826f0016 0x1e261a1812c866f 0xb641a089750add 0x20bc0ab8553089e) (w 0x61c121854300ee 0x124422585370ae2 0x71c145812c8f8b 0x138c52584bd0746)) (q (w 0xec3a980370682 0x55c2458553089e 0x162c41787c5051e 0xcdc36a8543151e) (w 0x7f4248844b0a6e 0xd0600887748517 0x281c2618a5f116a 0x112c0dc81c309d6)))))))) (q (q (q (q (q (q (q (w 0x247418b8a608747 0x1b56225828909da 0xe8c36a85ad0671 0xcdc2a1849103fa) (w 0x61c14587590a6a 0x9bc37541fd8486 0x1420fec61103fa 0x16ec4b7428b84c6)) (q (w 0x7f60fe8720866f 0x1a7207cc0f90ed5 0x103439343a384e2 0x11c0064727880e) (w 0x1dae118825d04b6 0x1dd625585371279 0x8fe2b4823f1295 0x9c434f85bd12f1))) (q (q (w 0xf341e4869e8f8b 0x9c434f43cd8f8a 0xd0c393812e8f8b 0x3c07489cf062e) (w 0x1e2c13389d3002e 0xf3c29b844b0922 0x1b2c3e085710a86 0x26844d583e8825f)) (q (w 0xf3e4a786410c7e 0x15e22584ff00ad 0xa9407487890add 0x274c2718017001e) (w 0x1f042b880c506ba 0x28c138844b0a6e 0x99c45285430922 0x1f142de8979025e)))) (q (q (q (w 0x9c434d40a3879a 0x1a7c3bf8a72818b 0x28c2b0877b04e2 0x9742af82608147) (w 0xf362768aca825f 0x91c279c29309e5 0x7f42d28978848f 0x2c1e986a9117e)) (q (w 0x28c21b83b7018a 0x13ac36a456184e2 0x16f62488543124e 0x9ac3e082671392) (w 0x1dd236ac0a304e2 0x169427a84ab03ae 0x1a54245837b12da 0x124422585370f82))) (q (q (w 0x28c352826b0996 0x150c14d472784e2 0x1b5424885370f82 0x9c42b0869d0e4e) (w 0x6f41a28a068dab 0x109c48e835f1346 0x1b5427383c50786 0x158434e85430e4e)) (q (w 0x124422585370f82 0x99c051827104d6 0x80c444828886bf 0xa2635284cb0896) (w 0x130c2b3801514bd 0xaa412b85bd0b0a 0x1f042a182890b62 0x1244225853704e2))))) (q (q (q (q (w 0x247212bc0a304d6 0x3a409a4289878a 0x273c1a18289002e 0x112c2d289790a86) (w 0x9ac27482a50922 0x122c133825714e2 0x1a941bd87c10d2a 0x158434e835f0a6e)) (q (w 0x5e05182710d26 0x25e400b800f0511 0x150c13382570b4a 0x122c1bd85610d3a) (w 0x112c3e086950d4a 0xd7c05182710922 0x155c1528642802f 0x132c27186a903fa))) (q (q (w 0x9ac27f824f0bb6 0x1f0434985370896 0x5c24a85bb04ce 0x104a12bc0a304e2) (w 0x137c3a48805084e 0xa2624a85bb086e 0xd7e06780d709e5 0x7f42ab85370c99)) (q (w 0x1f0434986a90512 0x158434e85bb0146 0x9c400b849504ce 0x14d436640a384ae) (w 0x5e00b82570146 0x2b2051c4670aa5 0x8164c784ed040a 0x95e00f801b15c1)))) (q (q (q (w 0x112c3c58a5d139d 0x124422580a28513 0xf0e2b38acc8147 0x372233c3770629) (w 0x125628b823905de 0x23bc46e892d0c89 0x16141f1825689cf 0x15942ce85350132)) (q (w 0xd061a08a5e8133 0x12ce3b784c30965 0x80414282cd0481 0xf9c3ec85851296) (w 0xd741b18acd0ace 0x16bc248844b0a6a 0x90c16283d30966 0x150c00b81050c22))) (q (q (w 0xb641478708850b 0xa14261893f0b0e 0x90c162871301aa 0x4141e985af0c22) (w 0x26d449f4285802e 0x1c4a166c4910896 0x184412182c5145a 0xd921f3c017020a)) (q (w 0x40c4a58241050e 0xb8c008800f074e 0x15fc06183e70aa6 0x1014205845d059a) (w 0x14d42a183d3050a 0x4143088243058a 0x95a008c44b002e 0xce2061c4090822)))))) (q (q (q (q (q (w 0x1ab429a85ad0a46 0x8061e282008207 0x112c2a184991432 0x4408186ad0922) (w 0xa161a082568483 0xcfc0dc876f0799 0xa14261893f140e 0x184412185430482)) (q (w 0x124422580110a6a 0x109c12b42418206 0x281c56584c309da 0x14d430882430a86) (w 0x70c0de84910896 0x150c2138200850b 0x4408184910896 0xb441d2823e8403))) (q (q (w 0x130c051893f02ca 0xa144f4820104ae 0x1ab400885350482 0x9bc2de42018206) (w 0x4141e4881508da 0x12442258543002e 0x80430882430206 0x97a008c7330022)) (q (w 0x28a081c231048e 0x90c2b787190b72 0x112c29b80110c22 0x112c235826f0922) (w 0x8064bc826b0922 0xcdc172880b0ea1 0x442a186e9123a 0x12442258537002e)))) (q (q (q (w 0x806100826f001e 0x150c13784310535 0x13c424885370022 0x75c52b42018402) (w 0x13fc167864f097a 0x16ec271826f054a 0x90c10087510bb6 0x14dc00886d30c22)) (q (w 0x80613584910896 0x1eea102c7bf0409 0x8fe0fe85570fe2 0x113a120c0c911ed) (w 0x14dc308824303ae 0x24220ebc4910896 0x138c25e82a50c9e 0xbdc10242478b76))) (q (q (w 0x150c12382030012 0x124422585370022 0x1c6a101c43103ae 0xa9452042058eee) (w 0x16ec02b84e3097a 0x80c33f837d040a 0x150c21881d70956 0x14dc21b86110486)) (q (w 0x61c13584cb0922 0x1f8c0eb40578d72 0x10c41fc826b03fa 0x15e100818700ae) (w 0x3541fc8431047d 0x5c30882010462 0x1fa4248844b0a6e 0x24644e1405780ae))))) (q (q (q (q (w 0x15bc007891d05ee 0xec2a980a3006e 0x20bc2c58157051e 0x5c00882430a86) (w 0x124422585370c22 0x1c520fec19b04de 0x15e02b81fd0336 0x274c382800f1275)) (q (w 0x1e2c20680a30686 0x90c00b81050512 0x14dc02b80110c22 0x150c13784910896) (w 0x274c25d85a2801f 0x3c452835d03ae 0x14dc225849104de 0x4430882430a86))) (q (q (w 0x16944f6400f80ae 0x15c0078017020a 0x4141e984628147 0x150c02b800f002e) (w 0x28c13780970337 0x112c29b80110a86 0x3c391826b0922 0x1da436d400f80ae)) (q (w 0x15e00b800f0c22 0x17b430381db021d 0x97c0b680b5007e 0xedc308823108b2) (w 0x112c00b800f01ea 0x2b2435f405780ae 0x3d412f816f0b96 0x22ec02b40978462)))) (q (q (q (w 0x15e00b800f01ea 0x19cc27d833305c1 0x514109837f0916 0x13743fc863c8147) (w 0xe74051837b0c1a 0x198422486330efa 0x17242e785c30be2 0x27cc45982b303b6)) (q (w 0x292424580770462 0x1afc06880cb01ea 0x8c453280970366 0x1844007801708b2) (w 0x261c3f4405780ae 0x15c00b800f0c22 0x15c2ee800e80af 0x299404b40118022))) (q (q (w 0x290c38d40578462 0x66c351871a812f 0x4400b800f01ea 0xcb4268400f8c22) (w 0x167a008c4f709f6 0x20e451a4017882a 0x133455e40a38cf2 0x1b843728353016b)) (q (w 0x6ce15080508337 0xbb407a89910db5 0x1d9437041d78dba 0x1e3c36e80f5001e) (w 0x167a0fec4310a9a 0x140c19d835b07c6 0x93c25c888f0a16 0x16ec35786e90936))))))) (q (q (q (q (q (q (w 0x19e441c889c8403 0x2004147861b1212 0x1e3c133805101aa 0x3c2a686af07f2) (w 0x80436f81fd0b76 0x75a0fec6db0936 0x7f400786e10f56 0x1e3a0fec54d0f1e)) (q (w 0x1b842a683b703ae 0x107c36e41d7801e 0x1f4a0ebc1d70403 0x16c40eb86df0552) (w 0x1b840fe86e508fa 0x164415886e9001e 0x1b9400786e1099a 0xfbc4af420383fa))) (q (q (w 0x173c30087b2840b 0x10c444286ea847f 0x1b9400786e10cf6 0x1ada123c1d703fa) (w 0x91c308424f8542 0x91c2a6878e848f 0x160c2aa8202848f 0x14d40cd82a90956)) (q (w 0x1b7c21886eb001e 0x1ba42d881fd03ae 0x91c3748a85048e 0x75e2188a848337) (w 0x1b6a058c22d0161 0x162c02841fd87f2 0x2242101c28f0542 0xa3c152857d09ca)))) (q (q (q (w 0x19e42d4814b045a 0xda41bd837d0dca 0x75c37486af0876 0x75c37481fd0dd6) (w 0x34408841d78dd6 0xa8413a41fd80da 0x75c5234247859e 0x10a42cf41d78dd6)) (q (w 0x13c44468205097e 0x99e3ca8050840b 0x13e2135c34d0875 0x20a142c4d51196) (w 0xbf2143c0af1216 0x22417d80a9009e 0xbf414340a986c2 0x49c09e428786c2))) (q (q (w 0x2bc1c68acf0c9e 0x2a4143804f00aa 0x1abc1b080a3045a 0x153a027c2e5020a) (w 0x1b8402786e505ca 0x8c36e404f83ae 0xe432840558db6 0x115409a8133017e)) (q (w 0x14ec2cf84c30116 0xfe437484290552 0x112c1bd843b07de 0x28c1bd830905b2) (w 0x66c37380230dba 0x2a610289328073 0x21a43f284cb1049 0x10ec1b486f50dd2))))) (q (q (q (q (w 0x1b94116848f0152 0x1b7417b82f90072 0x13c05186af0046 0x66c37382e503ae) (w 0x8c36d40398db6 0x28e217859e809f 0xfb2054c51d1141 0x155c42a82910466)) (q (w 0x8161328666817f 0x1c6c26589c51075 0x2ec2d081471096 0x25c2143c5470d72) (w 0x25ac12b42898d72 0xa1c37e841714ea 0x151c14481470b36 0x1ae41db85a10176))) (q (q (w 0x1ac412b41478046 0x29cc1ea8aa5067a 0x8142db84190546 0xedc2a686fd0cce) (w 0x84415f4205828e 0x1bc38382dd023a 0x123c38d84b10b92 0xd3c265816d08e2)) (q (w 0x23cc3c8898b05ca 0x3e401183bd0782 0x2a72143c8e1016e 0x14453f8a8b147a) (w 0x238407a869b04ca 0x15c4102828701f2 0x3e601181470e42 0x98c07c8ab3009d)))) (q (q (q (w 0xfaa027c0f9009e 0x87c14f40f983a6 0x10644c687a90116 0x1ae41c785b30846) (w 0xbec09c87fa828f 0x23da09cc64f0446 0x16c3e642059422 0x32407280ab0d36)) (q (w 0x90c156831d040a 0x22c54f87170cce 0x1c841c582570e26 0x10dc2128419083e) (w 0x103c21181470e36 0x135428a82688157 0xcc41ba831081cb 0x81614c8050828f))) (q (q (w 0x3a2111c25300a1 0x14fc02840e98486 0x39e073805084a7 0x142070c0e100a1) (w 0x14e4028425184a2 0x99629e805084c7 0x14211dc23b00a1 0x58c0284269853a)) (q (w 0x59e0b3805082c7 0x9d20b4c16900a1 0x90c0b542758486 0x8f611e805082d7) (w 0x23c2143c70300a1 0xb0c02842898486 0xa6e12188fa8533 0x226214ec243155d)))))) (q (q (q (q (q (w 0x90c527429f8486 0x90e12189dc8543 0x142151c4c700a1 0x12dc02841f983f2) (w 0x1461278050855b 0x93e1d985171069 0x1c5a014c029004e 0x652161c71d001e)) (q (w 0x1612162c4890426 0x1820a6c14d0786 0x14ec0a6406181e2 0x2520a6c40f0b6e) (w 0x272c34083850e16 0x46456681c70dba 0x121c2b3856904da 0x14ec26287290b0a))) (q (q (w 0x15340a683d50f42 0x103c2db85870d7a 0x103c2db85870986 0x134c2c040958552) (w 0x5364f28575069a 0x8a416788bd0c9d 0x9fa166c6bd0b7e 0x1f1c4c0897b01e2)) (q (w 0x17b216ec5570eda 0x17404e809f0f4a 0x1760878111028a 0x1c3c017814d0769) (w 0x172c2f7860900ba 0x1ca416e82b50b9a 0x3540c38437059a 0xa4c148828f0462)))) (q (q (q (w 0x20bc04a85e70b16 0x176389826d0d3a 0x17404fc4250db1 0x1c040a2405d8516) (w 0x17d42bc81d109ce 0x26ac31c89b3062a 0xff41fa8557132e 0x20ca0a6c2b3056a)) (q (w 0x12240a6834d037e 0xe241ea886a829b 0x16fc21184191202 0xd1c34e814d0e52) (w 0x17436e854d086e 0x53638980950bce 0xeb433e86710d01 0xc24037806500ea))) (q (q (w 0x1b742df848d061e 0x1ca2166c71300ba 0xd340df82cd1282 0xacc0a680b913e2) (w 0x179c2ab82b1056a 0x179c3ae8713012a 0x1d742f3414d812a 0x45c09842cd812a)) (q (w 0x24041c4840d10d6 0x9d409284230832 0x1af42df82cf0e7a 0x1ca416682b110a2) (w 0x754147805d0a9a 0x155c0a6857b0fca 0x5f2166c0950bce 0x2542f38557029a))))) (q (q (q (q (w 0x19c020825e82fb 0x24a216ec23106be 0xec43cd839b00ca 0xb762ab857b05ba) (w 0xbde1a681bf061d 0xbee12283b10b32 0xbf63cd835f0321 0xbec18ec70f0221)) (q (w 0xb7417e815b048a 0xad415985cb02fa 0x12242ab857b03aa 0xb34256805d0dba) (w 0x179c389814d0fca 0x2542f3875d012a 0x111c392405d813e 0x221c22840958e92))) (q (q (w 0x13e4187851f02da 0x64c16c81570956 0xb14376837f1396 0x1534109807510de) (w 0x5360c3848709e2 0x5f60c9886d061d 0xb160c3854d04e9 0x1c4a166c58b0c21)) (q (w 0xb3c308828f0b16 0xb7639785a50582 0x8c412f8a3d1401 0x166c43f809885f7) (w 0x1cbc3ce856512e2 0x184204cc5b10d7a 0xbf613786dd143e 0xbf404c87c905f5)))) (q (q (q (w 0xb3406a882f03a2 0x1b740ba86110e26 0xaa4007872504de 0xb3615989288133) (w 0x10cc27288051201 0x12a4159872f0856 0xac40f482cf0b96 0x16ec13786dd14ca)) (q (w 0x184411880990e5a 0x56c3878a090412 0x9bc36e800f0e4a 0x240c394849b0c22) (w 0x3c392826f0dba 0x1c9424281750326 0x9bc36e8077001e 0x92c068892485fb))) (q (q (w 0x1f1c51e82cd0566 0x3c407681750462 0x5d417e825e865b 0x1b74118800f0e4a) (w 0x1f2a17ec61104de 0xcb408382dd0412 0x29940ba87c704be 0x184411880990e5a)) (q (w 0x3c39282fd08fe 0xb7613786dd00ee 0x56c563899304e5 0xb743ef824b0522) (w 0x8c4007872502ea 0x9bc36e80990e5a 0x281204cc2fd0c22 0xacc17d42dd81a2))))))))) (q (q (q (q (q (q (q (q (w 0xbee0ad81590f8e 0xbf6155885b0531 0x81611d82050445 0x5d438b848f14f9) (w 0xcb638980f51316 0xcde4c58a550781 0x29f219cc4870e35 0xe74072433b8926)) (q (w 0x51c4d383bd11c2 0x134c07a855700ee 0x1c5c19d86db10d2 0x13c419c85571082) (w 0x125c19b40e58e26 0xcb436d8abb0e2e 0x1c4c07a80e50e36 0xcb64cb889e81cb))) (q (q (w 0xcfc29685010445 0x16d43d0887f0dc6 0x3ba19cc253094e 0x5644b340ef8016) (w 0x26604c83a28677 0x1caa19ec3350969 0x7d43e343418132 0x18b415b41f183e2)) (q (w 0x7c427c41b7836e 0x3ca0fac489041a 0x240219ec1af067a 0x1d2426f842b109e) (w 0xd0e21985a90d7a 0x132c48086bb1125 0x10402488650856 0x1f7c3db80b30f32)))) (q (q (q (w 0x4142d4828f0596 0x120c0ba880f0866 0xd041a383430e4a 0x20da165c26d0dba) (w 0x2344340820900ea 0xd0c39282cb0296 0x1ca413686dd0682 0xb0425482ce8297)) (q (w 0x8a427287290b52 0x10ac48042cb8e52 0x1274284880506b2 0x1ca42d482290596) (w 0x153416082468597 0x1af404a42478b52 0xb2c34e82470dba 0x2561a0814b0e52))) (q (q (w 0x29ea0a5c9ad0d51 0x3d4510880d13ae 0x1742165c0d1048f 0x19dc3d74045808a) (w 0x274432c88290b9a 0x16421a1c575096a 0x10a4051435383e2 0xd0e0ea83428147)) (q (w 0x284a05ac47b0169 0x107c36f80b50956 0x66c37388410aaa 0x3bc374853b0dba) (w 0x5a05ac6db110a 0x16fc4f1841b0712 0xd6620f8054802f 0x66c37384590c56))))) (q (q (q (q (w 0xd760f986e486b7 0x1f9419782790685 0x155c3ae869107f2 0xcbc0f986e8865f) (w 0x2d4372835b0dbe 0x13ea05ac1d70db6 0x7044fd4343938a 0x1b9c0cf83588383)) (q (w 0xd6605a86e1001e 0x39e04380e70269 0x162409981370e21 0x14ec05184c30116) (w 0x19e41fc86e90552 0xdec40880390876 0x1541ac86df07ae 0x3c37386e5033e))) (q (q (w 0x1a5436d80b50dc2 0x123c29d82a68073 0x28e05a86e10072 0x4de36d832f03ad) (w 0x1b7c36d80790401 0x28c37484f1026e 0x1b8400786e70072 0x5c36e4039816a)) (q (w 0x3c37386db00f2 0x5e01c80b50dc2 0x1b7c197835d0dd1 0x75c27886db002e) (w 0x287420f86de802f 0x5c372819f00aa 0x1b8400786e70db6 0x134c50140a3816a)))) (q (q (q (w 0x4de2c4836f0aaa 0x1e9c0e681cb0fad 0x13d427d84d303e2 0xfc415481370956) (w 0x1b7c1bd883f0876 0x1540eb841f11c2 0x1b8400786e70db6 0x74438441378462)) (q (w 0xea41d582bf0f36 0xe641bd843b07ee 0x75c20f81370dbe 0x5c372819f00aa) (w 0x1b8400786e70db6 0x28c374853b016a 0x5c1a38038802f 0xe61bd8580802f))) (q (q (w 0x93a02ac36d09e9 0x113422782d902ae 0x24d41da40a381aa 0x4de06a876a816b) (w 0xc220cfc39b11d9 0x203a100c2db06e6 0x79c42e424f8092 0xb6c4a241e79192)) (q (w 0xed4017815d0732 0xa9e06a831b0762 0x11e3e380470ed9 0x1b9c03c841b0db9) (w 0x1034203859f0336 0xcba0cdc0170db6 0x1b6c1f781d70fce 0x66e0cd86df002e)))))) (q (q (q (q (q (w 0x75e01b833f07c9 0x1b7216dc06707d1 0x10442cf80ef085e 0x66c37480170812) (w 0x174c11140178db6 0x65e1bd81968337 0x13140b380a90b05 0x129c0f0864f04ca)) (q (w 0x996253888f059e 0x782136c26d002d 0x21e218dc01305c6 0xaa441e8257080a) (w 0xd6655f84230b6e 0x1234145c28b002d 0x9940b482e286b7 0x2ac33f42658672))) (q (q (w 0xd4e15a83528157 0x5321aec8bf01dd 0x61c2a684a10a36 0xd3426b8350829b) (w 0xd7e50e869a86a3 0xc4418480250089 0xc261fc881a808b 0x3c607680f10b85)) (q (w 0x203c50780430bd9 0x1ecc2fd860501e2 0xad405c87fe8087 0x1c84005872e86c3) (w 0xe160eb813486df 0x452021c2310085 0x58c00b406b80d6 0x12ac15488cc82c7)))) (q (q (q (w 0xdec1a1438b8a76 0x168435e89710716 0x12241ac82a90e46 0xeec3624343812a) (w 0x9ae13585988717 0x8a1c7c37b1541 0x9bc00b439b8912 0xe8e1aa83ce84df)) (q (w 0xe96206838913c5 0x188a1d3c48510e9 0x203c1b6832b0772 0x170c27981f50c66) (w 0x8c4459815b1512 0xcae148839d073e 0xb40a382150619 0x8bc06d861700de))) (q (q (w 0x1764148832b0f36 0x1234287839f073a 0x8561188a651166 0xdd428c85590c75) (w 0xc34188864105ce 0x1bc3db802d02ea 0xb9c05b85c885cf 0xc842e586170c32)) (q (w 0x22cc246879b045e 0x2452173c23114ca 0x62428c855715b6 0x1864423863f0cd2) (w 0x56c1188a890b96 0x1d241ab85088657 0x16a40d884df0606 0x8c38a4303891e))))) (q (q (q (q (w 0x20144e14357891a 0x137c21383c7091e 0xea636087490b52 0xc0e1d486c10605) (w 0x11bc172816d0b89 0x270a1d4c0f508da 0x78a1d5c42f0852 0x13044b14225844a)) (q (w 0xef601587708763 0x38409843c3808e 0x10b412b40e18246 0x2a42c443c5884e) (w 0xf2602383e88153 0xc9a1e6c49d0f19 0x712193c4150836 0xca418a83830142))) (q (q (w 0x20dc32982e3042e 0xd2c172888b0cd6 0x1c342468883061a 0x8432d80770f56) (w 0xb440a882d9002e 0x118417142e5886e 0x28ba1c1c2d10697 0x3540748709067e)) (q (w 0x94c329803705c6 0x3a616c81050706 0x16fc4458a670c8d 0x3a4349838b0796) (w 0x3a616881510cb6 0xe2c1ac82e50ca9 0x196c074849d091e 0x14dc1a540e985a2)))) (q (q (q (w 0x1e4367865b0936 0xb4407486650ca6 0x2084147819a81d3 0x295c1c542e387f2) (w 0xb8c1da84ab01aa 0x54e0a983f90ec2 0x12e418d833f133d 0xb46168865b0da6)) (q (w 0xa3c06480370709 0x15c41fc8821076a 0x19bc16c865305a2 0x19540f080e981d2) (w 0x155447a808c83c3 0x195432d85b50762 0xde432b81bd03c2 0x12e422a82a102d6))) (q (q (w 0xb5c32d83cd0a76 0x7820dec65501d2 0x107c1d541e1803a 0x2c61c680b08543) (w 0x23fa168c53b0d99 0x138c02942e3855e 0xb9650580ee80a7 0x14ca0f3c1eb03cd)) (q (w 0xbcc1a841eb87f2 0xd2e0ad8a8885e7 0xa217ac48105e9 0x54c365402981a6) (w 0x3606a800c81a7 0x5a0a9c221002d 0x8a400b4221844e 0x8a624e8016844f))))))) (q (q (q (q (q (q (w 0x5a1a8c493002d 0x8ac00b4379892e 0x86610c80168457 0x5a040c081002d) (w 0x69c00b407d80fa 0x5fe0bf8016834f 0x5a0c0c181002d 0x59400b416182c2)) (q (w 0x6660cc801682cb 0x61200bc1a3002d 0x61c0b54185830e 0x20e0c3808282d7) (w 0x9920c3c18704e9 0x13c44e541a38636 0x536278814c84cb 0x78418c85b50345))) (q (q (w 0x68e32d81bd0caa 0x10c432b832f0541 0x860d183190042 0x194a0dec7e50cad) (w 0xcec4fd40218042 0x58c22941e18526 0x7740b5427584a6 0x77629b881708a6)) (q (w 0x6f213ac22904e9 0x24ac3f241bd8362 0xeec1c581bb091e 0x8c3328021029e) (w 0x3a432d83f9091a 0x6ee32981a3020a 0x265425d84fd0889 0x123c1e385bf08a2)))) (q (q (q (w 0xf2c0a781510716 0x19bc03c86650042 0xb5c074865b0376 0x195a0a8c653020a) (w 0x120433581b105ca 0xfe401086650046 0x2ba416986530346 0x1bba0d8c65b02a2)) (q (w 0xc7c0d8866f0042 0x54457483190646 0x544138870c82a3 0x7720d8c18702a3) (w 0x196c0d881bb8936 0x19ba0d8c2d701d2 0x35440d83f9064e 0x53c22884ab0976))) (q (q (w 0x6c411480e90042 0x68c0a8866d0cb6 0x6ec13741b18ca6 0x1ee433741bb8e1a) (w 0x19940a8866d00f2 0x196c0dd86530362 0x19b20d8c2d701d2 0x3c3358151108a)) (q (w 0xb5c074865b04ea 0x114a0ddc1b10e1a 0x196c010849b029e 0x1c3413182d701d2) (w 0x6ee0dd86650362 0xc220eec87d0fc9 0x34c22a84ab02aa 0x3a41298021029e))))) (q (q (q (q (w 0x19bc0d181b105ae 0x194c0a8866d083e 0x34e25583088043 0x12ac33582d30379) (w 0x114c2268483029e 0x3a432d825304ea 0x8c23c81b105ae 0x6ec03c866f07f2)) (q (w 0x860d180210cca 0x39438f40e98ca6 0xedc02788d681cb 0xedc1ac86fc809f) (w 0x444013824a829f 0x3c413d415181a2 0xb5457785ce82ab 0x159c1548a3a8347))) (q (q (w 0x6f60078a4c8377 0x247a02ac4cf00a9 0xd40b542198432 0xc60188082806b) (w 0x235a131c07901c9 0x1b0a13ac3b7053e 0x2aac124429f87e6 0x183c14882330642)) (q (w 0x7ec44a42338bfa 0x212c2cd82cf0186 0xd8c54941fb8552 0xb5651c873885a7) (w 0x9b413883570e6d 0xbc016879a85af 0xb9e10a82e685cb 0x1e6c3ef82910695)))) (q (q (q (w 0xc6e16887a08633 0xb7c4dd431f894e 0x12e44cd831a8647 0x1d144618a08864f) (w 0xd1c154888f0636 0x223c24783268637 0xde40bf8572864f 0xf601e816a8677)) (q (w 0x6c20b5c48f0d69 0xd5e00a801f0036 0x7c00d801501d1 0x106c20a83a5002b) (w 0x5fc02984e08037 0x1f74225837909c6 0x54c0f1401f844e 0x113a029c1610112))) (q (q (w 0x54e29d84c502c2 0x11216bc2d70e45 0x18c2022c0cf075a 0x65c1884363839a) (w 0xed41d980270732 0x65e06b82e50f36 0x5563d981550bf5 0x6721c1c1b50029)) (q (w 0x15d4401419d87b6 0x5202ac45f00aa 0xb941da40938126 0x5521c2c0d50086) (w 0x556417858b0462 0x1a44374197832e 0x9c012879a80d3 0x24421c5c2e50e0e)))))) (q (q (q (q (q (w 0x28740aa43a58b1a 0x1ca41c5826d0d3a 0x10c44d280230e46 0x35406f8a688757) (w 0x254011826d156e 0x37e21883ab09e2 0xbb4136880d0d35 0x37c38b87130757)) (q (w 0x1e41d540df8862 0x10c406f86f100ba 0x136408740df8516 0x14e26280528757) (w 0x461fa85750021 0x113c16c852f0335 0x820cdc25308a2 0x4e00e80130032))) (q (q (w 0x15942a484270705 0xe1200cc6cb0b42 0x1e5c00a401d87f2 0x16842a4853b084e) (w 0x1e402e40218d96 0x69414984568707 0x1ae21c2c7df0f36 0xb5c34f40138026)) (q (w 0xe2c1bd89cc8763 0x204411086808777 0x2ec136869d1172 0x179c39187290b42) (w 0x10c406f801301de 0x7600e869c8177 0x20c41e5c4870d49 0x1c8a1e6c01d0046)))) (q (q (q (w 0xf3434f828914f2 0x116421880bb04da 0x10b400a40bb81be 0x250c2f343cd884e) (w 0x20143fa8369079a 0x137c1bc83030602 0x4c05d82270b52 0x2b640cb40bb81be)) (q (w 0xe0a0cbc6a90ea2 0xea205dc0bb083a 0x2ec14543018896 0x1f408080588177) (w 0x182a02cc2f90302 0x32c40781ed1506 0x29e407a89f301a2 0x1a6c11884310e26))) (q (q (w 0x2ec06f845904da 0x203c0f68a868177 0x29e407a80d10196 0x2ec14540df93e6) (w 0x60621883428177 0xdb403282eb061d 0xbae1b188c083db 0xc0e148855b0d21)) (q (w 0x2bc42e486d70b95 0x9cc07684f28687 0x1c3c4c943a99492 0x6021d4ca490752) (w 0x179a0c0c0bb0736 0xe6c3918181143a 0x10c41c184310176 0x60430e87288303))))) (q (q (q (q (w 0xc220c0c0bb0862 0x64205ac3f9016a 0x8ec21a438380ca 0x4340ab80b48477) (w 0x203a05ac193031e 0x1f7c3eb83bd0316 0x13ec265857502fa 0x4361bd84891076)) (q (w 0x158a0bec1810749 0x1edc07881090bf6 0xb043e189e08213 0x24c427c84ab0996) (w 0x122433f889b0702 0x60405d87150e36 0x149c0fd43cd8b42 0x168415488b90e16))) (q (q (w 0x4c38f83cd0582 0x43421d41fb8302 0xdec11888b30896 0x36c18c410d8e2e) (w 0x1f5a06dc2311166 0x100442382eb0312 0x1c5c2a3810d01b6 0xdec1c583a703ea)) (q (w 0x4140fd84890b1a 0x1c6c0be87130e2a 0x15340c380bb0302 0xf361a3810d8176) (w 0xccc56d839f1405 0x374306816f0abe 0x220c07184fb1026 0x1afc03b850d04e6)))) (q (q (q (w 0x43407a88f306f6 0x1a6c0fd88450912 0x5f43898715079a 0x38e05d81810e36) (w 0x98412f8237036d 0x156c2568a0284e7 0xbac0db839f0946 0xb424a812f01ba)) (q (w 0x23cc1bd860d0622 0x1224139817302ea 0x844139818d0f9a 0x7ec07a80e3041a) (w 0x1c5408683cd0d36 0x1c4c05d871b0b1a 0xb6212818102fa 0x25206ec3470d35))) (q (q (w 0x13c405d84310c3a 0x2b142be40e3805a 0x1e62086c3f91042 0x2bc4514804100ee) (w 0x10424681928083 0x2bc45328a25101e 0xfe451482310606 0x180c4d8822e8083)) (q (w 0x156c32c865f0b9a 0x15ec086881f0a22 0x188414a410d87f2 0x27fc0c7815f0bfe) (w 0xed2086c10d04f2 0x97a08ec11d1026 0x432059c2390166 0x4361fc811d0082)))))))) (q (q (q (q (q (q (w 0xc1c03a81410881 0x18bc2fb81a3025f 0x63c0ca8173056e 0x474410857d03a6) (w 0x57e0d581af07f2 0x18bc06685f7025d 0x1d840b982b70c26 0x7540c781950612)) (q (w 0xfe408e815f03a2 0x10408681ab035e 0x2bc45124041891a 0x3361fc87c70606) (w 0x15da086c23114c9 0x6da08ec57b03aa 0x28a418180cd03d2 0x172a097c3f911b6))) (q (q (w 0x4ec096415f863a 0x105c0b5801482fb 0xe920b5c4df0b4e 0xe9c389418181c6) (w 0x38c05d87170302 0x2ee218802d095e 0x229c3e380470775 0x606387880e81c7)) (q (w 0x73a0c6c7f30f61 0x18c21f836b060e 0xefc08a8029031f 0x4143f9871b0536) (w 0x9b434d4029831a 0x1e6c51887de831b 0x9b40f986a8832b 0xdf41b583ef03d6)))) (q (q (q (w 0xa4278843f087a 0x24e04980ae8347 0x52057c1a30319 0x1b40c741a38852) (w 0x63e06a83bf022a 0x1bca049c9830125 0xa7c38f41ab8b6a 0x19fc1f781390356)) (q (w 0x214c21e836906d6 0x2bc0c78721087e 0xa600980290176 0x52057c0bb1189) (w 0x8ac4c18093070e 0x1e6c0e882968273 0x63e31280450fbe 0x65404e83ad0e0d))) (q (q (w 0x134c15a84f902f6 0x23841fc843915a2 0xad40f88594813b 0x520eac195039f) (w 0x4c435281270292 0x189c0648349013a 0x23840e7818f032a 0x10e41fc86a90552)) (q (w 0x47c1f0409d87de 0x5042f885e90c2a 0x10ec470837d06e6 0x9b404e8af113a2) (w 0x171a04ec029015e 0x4dc2f083b505ca 0x2bc41188047133a 0xc4416f815483d3))))) (q (q (q (q (w 0x10e41fc827b0216 0x556417858b0462 0x7ae57883230769 0x20bc09481d102aa) (w 0x27406a80290b16 0xfe447081d4813b 0x63604e818c82ab 0x1c7c0ca82a90481)) (q (w 0x134c02c829f03ab 0x19fc38d817b1102 0x1c840e788e107de 0x1f409c40598176) (w 0x17b20bdc1d50852 0xb94187870f00c6 0x172c2c7834f0c0e 0x21a437f86c30c1e))) (q (q (w 0x5ec2ab83f30172 0x10e447081cf00b2 0x8c405d872107de 0x38a02cc13f0cfe) (w 0x18e47c82b3099a 0x4e400b82e30c9d 0x4c11084290356 0x14140d3813882f7)) (q (w 0x1b0c25584cb07b2 0x5ec38f87e510d2 0x10ec1b4837b0e36 0x19fc110805913a2) (w 0x274390818d027e 0x1142014c0290176 0x12f40b08225006e 0x2760a9874c80b3)))) (q (q (q (w 0xc9a09cc26d156d 0x4c13686a90b6a 0x219c2788139065e 0x7aa057c029015e) (w 0x2ac40948a3903be 0x7440ab80d5156a 0x4e62c58231106a 0x143c47083531445)) (q (w 0xb941da83b307f2 0x8c441a81d101aa 0x120402141538b16 0x2ec057813902a6) (w 0x14ec04e40af8052 0x1c6c38f877905a2 0x31a04ec0130896 0x5943cd81b10192))) (q (q (w 0x75c09840c782ae 0x1e7c06384530076 0xf5c3208519072a 0x1484092826d0c32) (w 0x1640e3864f04ee 0x155c05c8353054a 0x1c842a6809d0ae2 0x1c6c225833b0176)) (q (w 0x4c11887170a96 0x11e405784870902 0xe2014c4370052 0x17e418a4039912e) (w 0x76401a80a8813b 0x162409a8529006e 0x5dc0c840358a76 0xd3c451403780ca)))))) (q (q (q (q (q (w 0x624404883b09f6 0x6541b187c90316 0xdec0fa87df0f36 0x11a43a58626815f) (w 0x3241d68045006a 0xfdc1f883ef015e 0xfe43ac82a906f6 0x11601480bb0ea6)) (q (w 0x63c32f87470c4d 0xfdc1fc837b08d2 0x244c2178256818f 0x1a2415481318852) (w 0xacc43b80c70ea2 0x5540648137075a 0x1141fc83ef076e 0x238c4b040458052))) (q (q (w 0xe0a063c4f10eb2 0x189c0ac85d102e6 0x4e61fb83f1132e 0x50403280670be5) (w 0x4e41b589230622 0x33c09b83ad10ee 0x31c514815501aa 0xedc1f783f9008a)) (q (w 0x1d4a022c0290176 0x61a063c0bb0fce 0x15343ac88e30636 0x33209cc01309e2) (w 0x4e4086812f0082 0x2ec1db80c709e2 0x5cc3e440419452 0x31e3ef819507d2)))) (q (q (q (w 0x4c4066c42f0185 0x4bc1c7843a825f 0x1d4415480c70192 0x1043f38a3d13a2) (w 0x4c602087e7065e 0x4c15485b51529 0x48c03f80928273 0x29c049407f824e)) (q (w 0x24421482a5025a 0x8b407e807f027a 0x90c34688b70026 0x4dc1588af30272) (w 0x27441db80c70192 0x1041978041147a 0xa4022813109e2 0x116154812e8083))) (q (q (w 0x23400a812506c9 0x4c15484290292 0x924519824a80ff 0x18dc170858e811b) (w 0xc8432e815b1052 0x155c0d780f3067a 0xf12049c3f307f6 0x29e2ce8565036a)) (q (w 0x14a44bb803d102d 0x6e424d84b912aa 0x4c29a85ad12a6 0x14e1578052807b) (w 0x9ba063c54508c5 0x92a091c3ef007a 0x49e0ba823105f6 0xb3c14782fb0fad))))) (q (q (q (q (w 0x186c09380c9043a 0x1634007849b02ea 0x26bc16180130b76 0xbec41a412787de) (w 0x1d0c097c23102ea 0x1cc2098c3f90d52 0x3c098869f025e 0x31c091826f024e)) (q (w 0xad404640c7876e 0x52091c2311412 0x6ec2c384c3085e 0x16c429a83ef0552) (w 0x4c60978714824f 0x4e63a883f90e35 0x4f63a183f90e2d 0x1a6a0a9c00f04aa))) (q (q (w 0x54c13741558f5a 0x95439841538272 0x54c39a826f001e 0x1d4a063c0c7024e) (w 0x49e29a83ef147e 0xaa4347870b119d 0x1d120a9c84d0026 0x6e40e1815302ea)) (q (w 0x3c1f780a7112a 0xfbc01e81270026 0xf613785710f02 0x14d401e8a3f0d55) (w 0x77c390403d87de 0x31c01e8431014f 0xf4218873a807b 0xaf4167403d818e)))) (q (q (w 0x49e3f9874e818f 0x54e266808d0b29 0x1d040a982b50f69 0x1f6a0a9c23101aa) (w 0x13ac1c88699002e 0x8840bf8091040e 0x112c1a880530c9e 0x66401d40538026)) (q (w 0x112c0298121017a 0x1a2c0a9854b06a2 0x15c41f78127027e 0x10a429d858d0e9e) (w 0xf439b871d0d4e 0x252401e81870026 0x1dc2a907de 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,215419098104922177101034045444),(3,1324114371378741267),(4,138554573168781),(5,16979255381),(6,3173222820734786772998),(7,2040039),(8,20771479603947184595571302453842673708),(9,163),(10,14631420108),(11,11074084904),(12,140204713050327),(13,1153054010859249817),(14,4340812026736095661972928126689320),(15,9445818460255831736360),(16,1148557009308278972),(17,66527433515093),(20,968340446848131112),(22,17114726521),(24,684629066171596841),(26,76473265944723368255594537),(27,468430988847120391),(28,5132053810960900509432805461966945),(29,626465367657085406998250102837),(30,75263897380713178826776629),(32,7932644944431133925429),(33,3763518626144817717252),(34,1139542661549686929),(35,4161183751),(38,792725353370058887),(39,1139477233158373463),(40,16778747956),(42,309519165813135866826718683156),(43,4612077863484363448345),(44,1085495066162995240),(46,123709420413014),(47,508963937195270151),(48,22541666254855),(49,314470925970250352033154793497),(51,1787975784867209222),(52,508963937061052421),(53,184665178586120197),(60,123703179010133),(62,79723788034088),(63,1139543211305844886),(64,79723788017704),(65,684622468900487209),(70,4575076286196907098132),(73,21104030011616000391473323672754102313),(74,140202094755926),(75,8854941606371163185177),(76,16711860310),(78,158885470650444),(79,123709420454009),(81,73753182904654534634020889),(83,1144052852273717341),(84,76473561164703737054724260),(85,139103321096208),(87,20605488386034122411009945588610703380),(88,132504909652104),(89,2550308883),(90,332153143341275585517880599836056885665817),(91,712723),(92,69827377405997),(93,2089081),(95,314474553079579449162203340806),(96,172884213875440682694501311267380109197358),(97,139104328851662),(98,16710795288),(99,140750106263727),(102,139104328851671),(105,1067421837673799700),(108,468418346275250181),(109,2535516627412692233128389197840388),(110,5637570584),(111,459414994304696345),(112,120958896726068),(113,279805884713378596774765461529),(114,9298122853296980525081),(115,990895281846394932),(116,9798992004),(119,8322211925),(120,213856689512452),(121,68726724976693),(124,38387859393793699971702821),(127,1117010915222388856),(129,37780887402496352330072068),(132,31433989956032501456756757),(134,68723033874473),(141,65287639629436765950222345),(142,68727664771117),(145,4686031497704425988116),(148,1677885447),(149,11953958580309222031364),(151,4685936912216646557721),(152,67704531835337497744056345),(155,387356301359226901),(156,1135039055009685597),(158,1135033556780458077),(161,4686035995257410584622),(163,4612235519711314026504),(164,16980517069),(165,9297843639466133823521),(166,544997682687844369),(167,16979329111),(168,238718269719232517),(170,1134990675491397656),(174,1315075283132653572),(175,17531121683039033153880068),(177,11073388584),(179,11611185204),(180,11074052148),(181,1148550411634614478),(188,572014334193319983),(190,103364026294412),(192,1787958191674564612),(194,95668719894569),(195,136349642825769),(202,558478243188293652),(203,623994320957377247587296780328),(205,71335183493280218613456948),(206,53882311630898),(207,67076786659347),(208,549493036447866899),(209,14430093516),(210,68723436593172),(211,15637487656),(212,69827176489039),(214,1153060609002537147),(217,1548340),(219,567488191557648428),(222,16710942744),(223,69827377619015),(224,2576175538828874190838386907365422),(226,224855832395801),(227,102266259734690),(235,9298167940975401861268),(237,1769943792292634630),(238,73752813807609391816351836),(240,38388006927186405009727496),(243,572014334193311791),(244,3394588265863916724248),(245,227806658857729833640933883910),(246,508963937799446535),(247,3355828239),(248,7449518127),(249,16980517084),(251,4685968424769251753998),(252,8892402629997194043444),(254,29138736037893),(255,57181517258799),(256,468427693265363014),(257,12684271641),(258,1098981124422664244),(261,1783457341564592145),(266,2535600816101330380950033635024920),(267,68725584339012),(268,936844939492425768),(270,1085488468354941076),(271,1085481871150817420),(273,9002857882567748780084),(274,8892393596405767504012),(275,16174686248),(276,16175145000),(281,14499703821029274386472),(282,309510702520629220342969499668),(285,74357940935341591244529716),(286,14429610036),(287,25691629201840413373153284),(291,572004984116420612),(295,39036219867143),(296,11074183220),(297,2007092),(298,69826572509225),(305,76170628634394954671251481),(306,9150684000998402629649),(307,3489988632),(308,139100906020916),(309,21104029974474172029588672571012120600),(310,1253416),(311,2039848),(314,1139494275454263349),(318,56630687997977),(319,30829748429675369062522886),(320,68725986926624),(321,69823015378970),(322,572019282062999599),(323,604171564735598769665130831893),(324,8264825944947502260245),(325,426024),(326,1022421581635739802),(332,1148513574035144756),(334,9334737104521325355032),(336,14430077024),(337,1017926228882333748),(338,12685000866),(339,27808430148938912588169241),(341,103915527094324),(342,132506654711860),(348,797226204553945230),(349,16980517095),(351,4685981950963712884780),(354,83571004317737),(357,4685864837029550039061),(358,38385719301231086422605830),(361,1153054011597381808),(362,8892371098198235644000),(363,123159664861280),(365,14647129172425581174790),(366,238718270792998917),(370,4630945797),(371,2535600816101330380933540155260952),(375,5839142919),(377,572025879065714767),(378,38388007003779488404922412),(379,572025879132758024),(382,77077138351540447627845684),(383,68725584338970),(384,9076870068535265255449),(385,563003285439995957),(394,224306412503116),(396,37782141835142058941251602),(399,1153060609002889268),(400,68723436593188),(402,2662693),(403,1153060609002889378),(405,11419241675325810089503124262153398717506715459621),(406,38388006954228345953943596),(408,68727664648261),(411,1044962115666501654),(412,139104395493428),(413,9076883578784056729640),(414,13429792697192867651637),(416,14362280022),(417,309512818251381413798393987076),(419,1253428),(421,26296276637646806627688466),(422,69827377635407),(425,69827176079407),(426,69826572378191),(427,119860593524789),(428,2072801),(429,8121032756),(430,69825498636373),(431,684615870421147672),(432,1819524076835168309),(433,508963937866719277),(435,9372026984758473236625),(439,139654957023358),(444,132506789404712),(450,4611924734499090497540),(453,508963939007504389),(455,131951059804241),(456,72543814246061062355009672),(457,38387527064138660698177552),(461,544997683157966889),(464,14647120165776485146642),(465,21104030036377521444715481777010286598),(467,6912925737),(468,2535581000597261729761314337923076),(469,1787958191271911444),(472,123159664394264),(478,3099219650765100589062),(481,25389729846883475479781397),(483,132506655056079),(484,3394583758415998656532),(485,1080947481573662744),(494,1099010816069132484),(495,3542193743102302847003),(500,414377900196921350),(513,2515249074903823188992562502352900),(562,68727060734029),(563,1837518131426869265),(569,1787958190802116614),(570,68725181653069),(591,2147688455),(594,138546787024920),(595,16980090932),(599,140203907670230),(612,1135039063399170220),(621,13503588686185794158670),(631,596758434119235748101247860910),(646,5838807047),(649,1751970078263722028),(656,134702926627003),(658,112713163833498),(672,12819341474),(680,12818833533),(686,29140346839060),(689,88255421988844984502124548),(693,136354543009912),(694,414377898989232148),(709,46733271146521),(713,4686036011752031232052),(725,508967238012370989),(739,216055242866692),(740,218254266122244),(741,217707194990636),(742,213858904293420),(743,222652312633348),(744,224851335888900),(746,9445849990953130721400),(747,572025879132741702),(751,3837197513300155637768),(753,3252503),(754,797194311400996872),(755,16913186940),(757,3318043),(758,10847144909993683369990),(763,3318049),(764,3350817),(767,3252517),(772,3252519),(773,30829305680793252013326340),(775,216057927548972),(776,2039860),(779,222105241501740),(780,224854020571180),(781,77380624486820780615131298),(782,66526292647977),(783,139646432870424),(787,1837521980522930254),(788,168797335660604134706836356310732061687814),(794,3252549),(795,3318085),(797,222657145061452),(799,26643054691),(800,27381252195),(804,83572547723273),(807,12819202210),(825,62126970707985),(835,13745237680136),(840,563017030140862524),(843,2576143351783574328584661903982636),(849,391859900382388246),(857,4685941425711878578201),(863,47831507476500),(865,4686035998008001806389),(867,4685977453961423273988),(868,3837359663229853573145),(872,4132561606655657492524),(875,68725651234869),(876,1144038014772559993),(891,46734747541509),(892,16980516957),(893,572025875709927444),(901,102266460979345),(903,218254736023556),(904,1130522268155822230),(941,6912925778),(942,8523849790),(943,5839167510),(945,544992184458616854),(947,314454301247743588044143378436),(953,16980582641),(961,33854018585810625662386222),(962,10268639272),(963,17114833116),(969,69827377291287),(973,3557064724),(975,1040450275608510599),(976,1153060609002799292),(977,139103053660244),(981,136905372737751),(983,8523571262),(985,10773281374154447331332),(986,69826572509246),(987,468396903785209861),(988,436896998315434009),(990,572025880340824116),(995,4161183782),(996,4094124070),(999,274751466596843564),(1003,4026966052),(1007,4026966036),(1008,508960090381033489),(1010,69827377856604),(1011,7584096348),(1014,29139205824517),(1015,12818227238),(1017,7584096288),(1022,62128917282848),(1024,563000534983155732),(1027,50583239294981),(1028,508960088904769544),(1029,508960088904769561),(1031,3557081110),(1032,62128916733969),(1033,468400752277233669),(1038,140750106255527),(1041,436871705521209361),(1047,46732801245209),(1050,382835108740366361),(1051,544992182982221832),(1057,68725986992160),(1058,56630687637529),(1065,6509764625),(1066,563017031214342189),(1067,563012082338537504),(1069,990895283725566097),(1071,1116994974048518160),(1076,8523849838),(1083,468427692124217361),(1089,468418346275381273),(1090,69827377897575),(1095,139104395600034),(1103,69827377872958),(1107,4160954387),(1108,218254735982601),(1109,53332421550112),(1111,136353871921272),(1113,47832111587335),(1127,9445876983410548113534),(1129,4132331908230449299472),(1130,222657547345936),(1131,139103657705574),(1134,382828510462550021),(1135,123315045791160495952724012),(1136,1040443),(1138,572024229395554336),(1139,161084896190480),(1140,3099287204209620992004),(1141,22542136057876),(1143,22542136057863),(1145,6107619350),(1148,8523726907),(1153,56627600588825),(1154,1139547059999326328),(1156,1153054008510218385),(1158,8154384215269987958924),(1161,990904630581035153),(1163,3320796782121629925382),(1164,120409140920460),(1169,6510207008),(1170,255033179362054345897000714244),(1184,69827176570959),(1187,508963937866604583),(1188,139104395952316),(1190,1144046254868324437),(1191,67076786634805),(1195,9076870068535266394247),(1196,1044956623343747236),(1200,140754468872412),(1204,9335178535359059959996),(1211,1139543212446990500),(1216,572024230469156911),(1217,1085480221950484616),(1218,468400752277356569),(1220,9335178535360133562461),(1227,4685878361574743728172),(1228,5839167513),(1230,10256777048638680662034),(1236,1080925486777049109),(1243,572019281995571222),(1244,1116976830227726456),(1246,3837206520499544596488),(1247,508967238012510256),(1248,436871705521192977),(1251,4169459613796068098093),(1256,6510313551),(1258,69827377725492),(1263,69825901010991),(1272,37782363340203724858834988),(1275,936845489248239751),(1277,69827377856572),(1281,36876001039406278252265522),(1284,56629010014249),(1286,255033179472752825838554259477),(1290,311987186287233942722688786454),(1291,4685981958111477760041),(1293,56628405936150),(1294,68727060832341),(1297,558479892791279660),(1298,2140020493476518051844),(1299,140754468454576),(1300,46732801286149),(1301,218258896773124),(1304,558479892791279653),(1307,120958896726156),(1308,139104396042404),(1310,69822545518633),(1311,140204713083100),(1313,391859900382519321),(1314,76772102775329063059005460),(1324,53331615809553),(1329,508933148923691016),(1334,508950742921715737),(1340,3763527633344072458260),(1344,4685864837029617246226),(1355,139104865665144),(1356,436896995362414609),(1357,1116971880478351369),(1359,69826572509271),(1361,9445579712296412626993),(1363,238713322386694149),(1364,13503588680687564775502),(1366,1842001386330562566),(1372,38387859393796452441759781),(1373,6912925721),(1375,16980517089),(1385,15053106167432971141196),(1390,6912958551),(1398,60480119693319),(1400,50583239565331),(1401,6510313489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2595794 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xfbc01d87870ead 0xfe438e403b807a 0x1cdc01d875500a7 0x2c454d403b807a) (w 0xb7c06c403d80b6 0xee20f803a817b 0x19cc34540d984da 0x23406483ad008a)) (q (w 0x1d3c50482b50462 0x1c7429d8a3f0eae 0x11606c83ef0eaa 0x45c01a84c3115d) (w 0x48601d82a907de 0x16244dc852b0f3d 0x48445784c3006a 0xaa41f780450e82))) (q (q (w 0x1d5429d803b01b2 0x1cdc02987550df2 0x6e2df801a808b 0xec138841f0089) (w 0x7bc4a381f68077 0xec21d4045856a 0x14e39b874f06f6 0x45206cc4310ead)) (q (w 0xec21e403d807a 0x3a41a28a368243 0x1f4040821909de 0x2c4045838d034e) (w 0x1a2c11388af062e 0x1f7c1478121027e 0x1f6353873700a6 0x14c353803d115d)))) (q (q (q (w 0x4cc00b8958807b 0x22c056813b0a4a 0x1a2c457838d0162 0xa3c113803d027e) (w 0xde435387370fbe 0x172a00bc05300fa 0x1c3c01ec2910526 0x5c06a871c80fb)) (q (w 0x71a00bc1870d4e 0x4b40198125044a 0x27dc10f80310106 0x2c41c6808b0976) (w 0xc3a018c013045a 0xb4c48240338096 0xaa425c888f0f42 0x239c3d940818026))) (q (q (w 0x8c406a8151021e 0x3b4403823e821f 0x354094810f0243 0x1cc0908110821f) (w 0x3540948437021e 0x1c74353803b002e 0x4c0e34017830e 0x486009864e821f)) (q (w 0xa92093c0130555 0x4c385412d8026 0x4ee00982988267 0x223a0a8c0130571) (w 0x4c30d41538026 0x586009821c82b7 0xbf20b2c0130a81 0x4c00f41778026))))) (q (q (q (q (w 0x4e0098326803f 0x1cda0bdc213142d 0x5fe345803b15e6 0x2b44dc812d02f9) (w 0xe34045807b043e 0x5fc11688af1306 0x5e20f801700a6 0x15c4091405384de)) (q (w 0x64a03dc00f0d42 0x1cfa056c17103ce 0x1d4a091c00f025e 0x1f9c38d81230862) (w 0x286c16e807c8247 0x1f611887df13be 0x8240ac806514c5 0x17c4167860f0b8e))) (q (q (w 0x28240a082b10566 0xaa43fe817b147a 0x1ec06780d70b62 0x1a6c352800f0d42) (w 0x6435540658246 0x1a8200cc12300ca 0x10c43554065910a 0x64354800f00ca)) (q (w 0xec02981230d4a 0x4c439d4019802e 0x107c00780658e62 0x1ee00b801900a6) (w 0x6403d841f0d3d 0x6600b82710862 0x1a1203dc0170936 0x200409f828f1212)))) (q (q (q (w 0x56c3b9874311d6 0x16ec007871701aa 0x1c7c0ad807e81af 0x1d62091c5bb001e) (w 0x3ac091812f0ee6 0x35c0ba823104be 0x1f603e872081d7 0x15b414789091489)) (q (w 0x3ac03e812f02b6 0x1f62dd80d7001e 0x1f421e81071435 0x2bcc33a407d81ae) (w 0x56c2bd828f1212 0x1aac3b986a90aae 0x1ec2dd800f00fa 0x5c00c80530076))) (q (q (w 0x3c3d580648077 0x1943d5869e80cb 0x14c00c80170076 0x5e00b82710862) (w 0x6607a82311429 0x5c39586a30d4d 0x1cac35380f50e3a 0x14e3c2803b802e)) (q (w 0x19600b8a970ea9 0x1c7203dc2c710b5 0x196032874f143a 0x1cac3ab835d0e39) (w 0x1ec090407d802e 0x35e1d3874080f7 0x1f406b8017095d 0x14c03280170e56)))))) (q (q (q (q (q (w 0x1f61b18a2280cb 0x2a7c1cb85570745 0x3ae047815081af 0x1d3c1ac80d70ea9) (w 0x19439b839705de 0x1d5c38e80170e56 0x35e0328737084a 0x165a091c4250ead)) (q (w 0xe2425d85070996 0xacc096c0650e6e 0x1cac07785bf0aae 0x4be0328737002e) (w 0x142c12c84790325 0xe2402984bb025a 0x4bc10580650e6e 0x1d7c51580750aae))) (q (q (w 0xe5c37b80ef0b7e 0x1cdc02980170e56 0x1cdc0b0856b00ca 0x110c39b405380ca) (w 0x2c4345412d80ca 0x45c09680530ad6 0xec03287370232 0x35c3ab85bf0baa)) (q (w 0xee38e80650e6e 0xec03284250e6d 0xea029c26f0077 0x1f5a032c0170132) (w 0x1ee439d409982ba 0x211438b40d78e42 0x1c4c0628053001e 0x192062c03b002e)))) (q (q (q (w 0x14e06280531486 0xe5c01d875b0379 0x5c0298341018a 0x1724019825e802f) (w 0xad42e5870f1152 0x8c4031837b01c6 0x32c068837b06c6 0xee1658a788067)) (q (w 0x602029c04b0255 0x112032c5cb04fe 0x91a022c23103e2 0x92438987210056) (w 0x316118858b0fae 0xcc00e80450119 0x1c4c243837b01c6 0xa4118803b0e52))) (q (q (w 0x35c397401d802e 0x5c01480c5003a 0xce1cc82be803b 0xb9405e83b306ea) (w 0x162c41a81d10086 0x1c5439d8289090e 0x5c118801d0e6a 0x8c020869c803b)) (q (w 0x741e5869f0d36 0x16ac492401d802e 0x5e41bd8063099a 0x32c3eb802b0902) (w 0x1c6c00b82310492 0x287451840458b16 0x1ca43898063106a 0x5e455d80450052))))) (q (q (q (q (w 0x11600b84810462 0x26fa031c58b0e41 0x5c24081f103fe 0x64014872e818b) (w 0x1d4c1bd806306c6 0x6600b8481008a 0x32c49281d31571 0x8c43eb82490056)) (q (w 0x5e40ca4045802e 0x133447c82310902 0x172c2398885002e 0x1204576823102f2) (w 0x18e00b84cd11f2 0x18c06bc1cd138d 0x13340bc88f9008a 0x8c400c87350e76))) (q (q (w 0x6600b801d0902 0x17fc1c58a230131 0x23e41bd85ab0b96 0x1aac26680c5110a) (w 0x120400c86a50d3e 0x5c1628017003a 0x5c02087208033 0x5c020871a803b)) (q (w 0x2661628016808b 0x18dc2e780530321 0x1b5c2bd8617048a 0x2602029c017091a) (w 0x1a6a062c20d137a 0x1d0a071c0170082 0xb400c411791ae 0x65c38f4019802e)))) (q (q (q (w 0x26400b801906b2 0xd4c05f80648233 0x155c42a849f0fda 0xb940348144817f) (w 0x4a430b80650bee 0xd4c05c8487034a 0x2352032c0170aae 0x182c1b0804b00be)) (q (w 0x32c083880f04ba 0x155c1a9806501a2 0x12e00b8231090e 0x10a02fc0bf0231) (w 0x1c8406a811500da 0x10dc025805f80be 0x272025c1190032 0x2f410b814506da))) (q (q (w 0x119402182e500d2 0x10dc02f804b0e42 0x5c00c8119090e 0x19040ce83fe8087) (w 0x127c0788aad0c96 0x51c02980d50462 0x1c842ab80c510aa 0x23ac08980d50196)) (q (w 0x5c2438437154e 0x6940af404b80ee 0x40c0b982cc80a7 0x32c083880f04ba) (w 0x17e11882dd00a6 0x121c2ab80c510aa 0x162a032c01700ee 0x3540d28a290752))))))) (q (q (q (q (q (q (w 0x6402580650e42 0x1c7a021c0430232 0x3e4126404b86b2 0x1c7a032c0170aba) (w 0xdfc03280d50156 0x121c03185ab01ae 0x10c00c84cd002e 0x1941ac875880cb)) (q (w 0x215403140658032 0x35439040638aae 0x27c40ff801080d3 0xa4c390805507d2) (w 0x69424387df0252 0x1940318069002e 0xb400b40118086 0x107c00c40118022))) (q (q (w 0x15651e805e8087 0x4402180df0e51 0x1b5c32f833c80bf 0x1afc2868057155a) (w 0x1ca404b805e80af 0x237a021c0110086 0xc4438d82e908ea 0x1cc02982e5061a)) (q (w 0x18641d585f7028a 0x8c40bc85cb0c2e 0x1bec0d28481086e 0x2ec3a983590ea2) (w 0x4400c89a9002e 0xd6435440118086 0x407d85ec8087 0x8c41c280538006)))) (q (q (q (w 0x1f7c01e86090bc6 0x10c2ab83530022 0xc3202fc0110032 0x9c28c85ed0772) (w 0xe1431f800105ca 0xf4304879b0462 0x17c2ab83530fbe 0x6402180170796)) (q (w 0x1094355405f8022 0x17e008801900be 0x1a6c2fd8513026d 0x1aac3eb802b02ba) (w 0xca015c0170176 0x18fc34d894f08ca 0x215402f802b007a 0x1aac2ab86a506a6))) (q (q (w 0x4402180170176 0x1e434d402b8032 0x4400c80170056 0x2ec44286aa8033) (w 0x46400886a5002e 0x7b44cb40118032 0x14643b3899d0732 0xf42f1863f033e)) (q (w 0x21543ef879b034a 0x119451e82310aae 0x85419540199452 0xd54086879b034a) (w 0x280a015c017147a 0x2a041cf80f711e6 0x8c44fd87d7095a 0x91417340338aae))))) (q (q (q (q (w 0xd540158033002e 0x5c16280108057 0x1cc401487248023 0xa43894033802e) (w 0x1cb202fc0170e2a 0xb5400b80291472 0x20bc0ab80330022 0x2afc3a1406380be)) (q (w 0x1b602c812080cb 0x162c1478073859e 0xde42df82270096 0x12e031801100ca) (w 0x1cba031c0bb0e89 0x1043974065812a 0x5c05d87210e76 0x25e05d8720812b))) (q (q (w 0x12a04ec0bb0eb1 0x137c180403b8076 0xde401d87590a8e 0x12c1db8275022e) (w 0x10438b403b8022 0x10438f404b802e 0x26401d40ab802e 0x2fe0fe86c68077)) (q (w 0x32e2ab88e509b5 0x3461d083131551 0x198433181db0755 0x136a06bc0cb093e) (w 0x4a40f540f1869a 0x17c06a882f07f2 0x148405140f78172 0xa8419d810f0976)))) (q (q (q (w 0x1f1c22580590562 0x80c0d2812904fe 0x1c8c2a5805f01aa 0x155c05c835301ee) (w 0x4401d803306f2 0x78402a80d68067 0x13c400b848d00ee 0x166019803b0022)) (q (w 0x15447580d50e29 0xec03b81e100b2 0xce00b8033091a 0x4a4167827f0fdd) (w 0x1c5c06a8203034a 0xd4c05c85bf044e 0x59403640558aae 0x1542df8379003e))) (q (q (w 0x264008803b0066 0x13c407a80be8067 0x15a019c0330022 0xa4032405589e2) (w 0x1ca02bc01709e2 0x1cec2df87210406 0x2ec1bc822700ae 0x18c0088099002e)) (q (w 0x37c019c0170066 0xec02a801080b3 0x5a019c03300b2 0x724153403b8052) (w 0x17c1f7812113a2 0xaa41138961059e 0x4401d872d0b6a 0xac406a83c88077)))))) (q (q (q (q (q (w 0xb3c1f7805f0692 0x5241548961002a 0x1c8c2da82270852 0xee008803b0e72) (w 0x156114815b059d 0x2afc38f858b051e 0x89c2df858d08b2 0xee01d80330022)) (q (w 0x27402cc3590129 0x5c01984810076 0x17e1188a0c8077 0x2e402f81fd0709) (w 0x5c118848102f2 0x10e436887e480cb 0x42c172831106e6 0x17c1d580650e1e))) (q (q (w 0x8c424081790b96 0x1b600b88e10172 0x1f94434845b0339 0xba41bb863b0da2) (w 0x514172830d0622 0x17dc1d5870f0216 0x69430b85cb00ca 0x2e4118848102f2)) (q (w 0x135c1ef4065802e 0x1b5c47c8283066a 0x35402f829101e6 0x5e405c806d00ca) (w 0x13c400b84810462 0xee008803b0066 0x15c39d85bf00a9 0x89c22c87df051e)))) (q (q (q (w 0x2ec03480170176 0x5c01980110076 0x261201dc0331576 0x1aca02ac1590aba) (w 0x6da02bc0170902 0x5c504883703fe 0x2740d2805500ee 0x5c02b848100b2)) (q (w 0x25a02ac03b0066 0x15400b805701aa 0xec422803b0066 0x14c0ae40338066) (w 0xf42f185ff0c12 0x1f7c354855706a6 0x443cd81571472 0x5c05d86ab0d42))) (q (q (w 0x1aa201dc0330462 0x1e6c05c81571472 0x1a8401d80330022 0x5c01980bb0d56) (w 0x16fc2a8801e8077 0xec34d80290512 0x4435082bb0d52 0x5c34e80bb0d56)) (q (w 0x3c4185401f8066 0x9c28c85ed0772 0x1431f800105ca 0x8c43cd81a50b96) (w 0x8cc30380070cc2 0xc2a000c55706a6 0x6fc1a682e5004a 0xcdc26d85cb1456))))) (q (q (q (q (w 0x42ab835311c2 0x155c1a982330cc2 0xa74354837909e2 0x7c00880330d42) (w 0x1a841db84ae8003 0x1600f80110066 0x1435580b90001 0xcc00f829d0d52)) (q (w 0x1204071869e8003 0x5c34e80430002 0xf0c12e40058066 0x1e11882b30642) (w 0x120401980e30d39 0xb6a00fc0170002 0x227c02384d713e2 0xa3c167869b0562))) (q (q (w 0x277c0d287df0b96 0x5c01980bb0d56 0x237a012c0110b7e 0x2bb42eb802789ae) (w 0x186434d806705e2 0x277c00884f10b96 0x120401980bb0d56 0x341de4029802e)) (q (w 0xacc190825d008e 0x7c34f80250052 0xcc11380bb0d56 0x411880050022) (w 0x2e40024011802e 0xcc00b80bb0d56 0xbd419640058022 0x2b7417685d705e6)))) (q (q (q (w 0x1a6a008c0170902 0x424080050046 0x5c1628033002e 0x123404986d68003) (w 0xd6439d4005802e 0x29200fc09d0176 0x1c409f82130702 0xa605d836e804b)) (q (w 0x1a5a019c3fb15a5 0x21a417f814106e2 0x17342f7843d0876 0xf613680008077) (w 0xf2029c42102d5 0x107c39c405584aa 0xac403f40578156 0x15c00080fd1412))) (q (q (w 0x12c3984059807a 0x16620f805900bf 0xd5c3f283290da1 0x186421784290066) (w 0x43450481a90566 0x12c2ab803d147a 0x1c5419480268097 0x186420f82a110d2)) (q (w 0x28f40868a090566 0x6c3984027807a 0x13c4000804b004e 0x107c04a402780b2) (w 0x9e013804b876e 0x15420f80450e69 0x11420f805e808b 0xd2013c04b004e)))))))) (q (q (q (q (q (q (q (w 0x23840ca80c90986 0x28f415487a3006b 0x10a42178357007a 0x10438f80bb003a) (w 0xcc41704045802e 0x3440a0800310ee 0x17dc33085190196 0x185c30786350c7e)) (q (w 0x408280050b96 0x8c40138459076e 0x155c0868041147a 0xf405d801d008a) (w 0xcc36b4003802e 0x5042f885f90c1e 0xdec4a0814d0fe6 0x11408685570006))) (q (q (w 0x4082801d147a 0xe00b803d0176 0x1639c801b0ea1 0x9c20f82bb0e69) (w 0xc00080050006 0xaa40618034800b 0x5c01e801f147a 0xc02b800509e2)) (q (w 0x16214842f06ae 0x7b44a78399132d 0xd842e585cf0c7e 0x1c6a00ec0cf0566) (w 0x1a0a00dc7150036 0x7e02d80750162 0x186400f82f711bd 0x434194875d0566)))) (q (q (q (w 0x2ec39d8a3d0e6a 0x6c1508017007a 0x107c00280010006 0x7e20f87148037) (w 0x119400c801d0eb9 0x1cec51e85571452 0x11641db8001020a 0x14086801b003e)) (q (w 0x2ec01e80270006 0xf4246841f002e 0x18a43cd4003802e 0x238405b834b0fae) (w 0x8c400081051166 0x692002c03d147a 0x1e0008105000e 0x23cc1e081bf0d85))) (q (q (w 0xc642e487b704b2 0x1d7400380b70b96 0x8c4459810d147a 0x119c4694019807a) (w 0x1bc40982f70622 0xc6406d839d05ca 0x186431f81a10a32 0x28f411880070b96)) (q (w 0xf408680110aae 0x289a003c001020a 0x4c08b8a090562 0x179c01e85b502a6) (w 0x4600187290006 0xdbc00880230009 0x5c00180bb0bce 0x47c100803a8023))))) (q (q (q (q (w 0xd0c2f5880f0092 0x28f45788617144a 0x1cbc1fc83031452 0x43405d81050e26) (w 0xc00082d70022 0x1c8200dc017007a 0x4400d80230032 0xc05d800105ae)) (q (w 0x5c02e801b802e 0x8c003401d8006 0x4405d86d9003a 0x1e00b80030036) (w 0x7a400683f7015d 0xf408280470f5e 0x1c4c00082d7000e 0xc00b80bb0e5e))) (q (q (w 0x28941278808801b 0x1f5c0ac82cd0236 0x23403e80c9019e 0xdec1e8800d0566) (w 0x28a416b80070462 0x2ec3978a3d0e26 0x400b803d0a9a 0x9ac4a7400d8006)) (q (w 0x1f944428641095a 0x155c1fc83030c32 0x1cbc51e800d021a 0x2ec01e81050e26) (w 0xc00082d7000e 0x64002400d802e 0xb5c006839b0e42 0xc05d803d0002)))) (q (q (q (w 0x174002c007002e 0x179a006c0170006 0x460018437029e 0x4443484cd0055) (w 0x1436c800d0736 0x408280bb000e 0x12340018017007a 0xd1c000c03d002e)) (q (w 0x16000823a8007 0x1a7a003c0010515 0x9a40d6400d8086 0x430840118002) (w 0x660008266802f 0x20dc05681cb0725 0x1dc24681751206 0x158c19282e08037))) (q (q (w 0x284441802f0662 0x5d448188370036 0x42ab8077091a 0x44c3c98108803b) (w 0x403b848d11d6 0x13342e08aa2803f 0x15c42c68557142e 0x2752013c0010366)) (q (w 0x26240cd402b8002 0x14a4253800104a6 0x187a017c4b912ee 0x5543de40358002) (w 0x42528557068e 0x1d8c182843a8077 0x2cc2e385e101f6 0xdc0c883e900de)))))) (q (q (q (q (q (w 0xfbc4e8848d02ea 0xc7c0ab87a10d42 0x1a6c25383390b6a 0x2ec01a803b0006) (w 0x129201bc0010032 0x1fca01dc00106be 0xf631385f90282 0xfbc01e84d30071)) (q (w 0x1a6c05d803504a6 0xec3f38001094e 0x1a9400c848904ca 0x412980370006) (w 0xde1a386a6806b 0xa8a01ac001006a 0x4ec0bb841303ae 0xee000842b024e))) (q (q (w 0xc34d835d0d55 0x401b80350176 0x8a40b1802e806b 0x7c003402f8002) (w 0x1e0a00fc0bb0e42 0xd6c03b801d05ee 0x7c3ae8869056a 0x13c438f83fb07e6)) (q (w 0x400380bb0e42 0x1c8200ec3ef03e6 0x43a00fc0bb0056 0x16d40088167018e) (w 0x46253833902a6 0x7400f40378002 0x100a00ec0370e3e 0x7e47789c114b2)))) (q (q (q (w 0xde0e289230c4d 0xf6018842f0345 0x179c0d980370296 0x7cc00083f9020a) (w 0x1c01a801d07de 0x1d0c1e381a2806f 0x4fc0a580310036 0x4142f381b3087a)) (q (w 0xd4003803709e2 0x164c34840418002 0xd400e80410aae 0x40088001006e) (w 0x40d9803c8023 0xdc30e872e806f 0x1c421813f0d1e 0xde05d81050eb2))) (q (q (w 0x55c009890300c5 0xdc01783390b6a 0x401a801d0022 0x208c40988e88023) (w 0x4e00082131382 0x229c064806b0ba1 0x54416782b100f6 0x39c0748101011e)) (q (w 0x122447780130cfe 0x4e000823d0366 0x1d7447082850181 0xfcc01980130872) (w 0x155c4a083ef07f6 0x275405d87210912 0x10dc38f80e50b82 0x1c6c00380bb0e42))))) (q (q (q (q (w 0x1fcc38d40138002 0x1c444b48014803b 0x40417c83d7085e 0x39c07482530852) (w 0xbe00084a701c2 0x1c5c017804f0e25 0x7409f867f04aa 0x2ec3908105086e)) (q (w 0x4c38d80070912 0x4e01a801107de 0x4400987e70e35 0x52c46e801e8027) (w 0xfdc1f881050d1a 0x13423b401d87f2 0xb3c09083670112 0x23c08082f902a2))) (q (q (w 0x152c00e80e701d2 0x8f412a813d0896 0xfbc1fc81390bce 0x7600081b30176) (w 0x170400e87e70ea1 0x440098007086e 0x7401580350176 0x4400984370b82)) (q (w 0x7600380350176 0x22414380d303c5 0xb3c46782b102ce 0x6cc05d868f04a6) (w 0x5bc3e7402b8002 0x155405a857b023a 0x9dc0928051051a 0xac10481330592)))) (q (q (q (w 0x122442b868f0366 0x1d4c3ac80a70fc2 0x94c2e08007003a 0x2ec0098011086e) (w 0x7a00ec001006a 0xe3c34480bd027e 0x1cfa00fc3f707e2 0x7c04d802f0036)) (q (w 0x2c2b88729091a 0x7e21b810507de 0x3b401c84d3122d 0x29b41d680610222) (w 0xfc41f7807706f6 0xaa400f800104a6 0x22ac0e28314803f 0xce066802e8057))) (q (q (w 0x4fc344801b0e7e 0x12344e886c90056 0x2c08284370e52 0x74003801f0fce) (w 0x2e01a80110026 0x7e3a988110d1d 0xba41d68687122d 0xdec4048a6d007e)) (q (w 0xbc074806300ee 0xfbc1f8801f01ce 0x8f42538105086e 0x405d87530052) (w 0x1c00587530fce 0x2ec01a8013003a 0x25243aa400b8022 0x4638e83ef07f2))))))) (q (q (q (q (q (q (w 0x4e4e882810055 0x4fc3458031115d 0x4144cc872b0026 0x1d3c0d98011000e) (w 0x2c000871d0eaa 0x16d40404011806a 0x46005874f0022 0xfbc09a80850049)) (q (w 0x3fc07582ce8027 0x59c0b4812101d2 0x76000823d0366 0x1ed410882e9132d) (w 0xbc3a08a171016 0xfdc08a813f0d16 0x1c7408283ef07e2 0x129c010875700ee))) (q (q (w 0x7e00084f1086e 0x22bc26184110151 0x52010c00104a6 0x94421789051226) (w 0xed434582d90042 0x10a438e801f1382 0x22ba00fc001094e 0x4c09a868b0116)) (q (w 0x7c06484a707de 0x1d5438e80ef0e56 0x1c1bd843b0002 0x4e0058011006a) (w 0x1d0400e844b03b9 0x94c2c680270b82 0x1a2c2b884f1086e 0xfe41da82d91382)))) (q (q (q (w 0x1c06c80010e3a 0x75c1518120803f 0x39c16789190826 0x3a4345885f010e) (w 0x14c421f879f027e 0xf5c12982050446 0x8f40d98437020a 0x1a2a010c0010896)) (q (w 0x1d04010801d10a6 0x13c42c680270b82 0x3642b8837b086e 0x76003801f0192) (w 0x24264890d0269 0x20c21983908013 0x60c004845502d2 0x86c04884e9040e))) (q (q (w 0xb64225803b0372 0x1d04064868b0582 0x1afc54c8757075e 0x1cac1ae8397108a) (w 0x10dc12981b3003a 0x1c2b884f1020a 0x4c000871d07f2 0x184401a800b0022)) (q (w 0x40d940098002 0x4600080dc8017 0x4e00083590949 0x9a200ec00104a5) (w 0x43e7401f8002 0x9600081f88043 0xab2013c0010285 0x419c40298002))))) (q (q (q (q (w 0xbe00081628057 0x32000c0010211 0x1792006c0090006 0x2c48482cf0c92) (w 0x1aac3ae82b10b7e 0x1eac35380bb0906 0xc34f8175001a 0x1a9a006c0070012)) (q (w 0x3434e8079002e 0x4400480030d3e 0xc600186a4801b 0xc34f400d801a) (w 0x138c08740358012 0x612014c029004a 0xde2378957103a 0xdc01cc4cb10d1))) (q (q (w 0x642df854b0016 0x14c03c86ab0d3a 0x3c225848f0d4e 0x4400980030d42) (w 0x360188035001a 0xac0ab8903005d 0x8dc00082348027 0x612d82610a2e)) (q (w 0x415989f1004d 0x6c41b80ad041e 0x5d4241807705ee 0x1cd40098739000e) (w 0x1c5405d873b001a 0xcfc00a40018012 0x7c2b480050b12 0xf1c2a583dd0052)))) (q (q (q (w 0x3bc39c87230972 0x112c0048715003a 0x1f240e88020800b 0x6144fd819103ca) (w 0x255c23784ab02da 0x152c247844b004a 0x1c24680770072 0x2405d873b000a)) (q (w 0x1cd40008731001a 0x123400340018012 0x1c5400087230046 0x5c39b40018012) (w 0x60048001000b 0x98c02e4013883e 0x5605d86d906b2 0x16fc08283d50ba9))) (q (q (w 0x40098015002e 0x9f439f4015801a 0x1c6c03c874f001e 0x400a80130e52) (w 0xcc3984001801a 0x1534132868304aa 0xd408284f1003a 0x1ce400380010916)) (q (w 0x3600480050012 0x177a009c26f0e6d 0x9c16789f10412 0xacc0e082b10016) (w 0x119406282f70eba 0x153424485c100ee 0x1c542b8858d09e2 0x400685570012)))))) (q (q (q (w 0x12005c035000e 0x2532002c00b0012 0x1439187150b1a 0x4c004800109e2) (w 0x26dc398400b8012 0x2c1cd8737001e 0x1439183b101ea 0x1600080090e2a)) (q (w 0x12001c0030d4d 0x174395400b883e 0x42006c00b000a 0x4003848b0046) (w 0x392001c00d0006 0x266438e400f8046 0xc0068359001e 0x1c245800b000a))) (q (w 0x1cda001c0170002 0x107c002c73b005a 0xc000800909e2 0x1c04f8122800f) (w 0x42788009000a 0x170006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h33 h36 h44 h53 h58 h59 h64 h78 h79 h92 h96 h100 h106 h111 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u50 := (R u114 Z2541 114)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2595794 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),(R Z2353 u14 14),Z3495⟩,⟨Z179,(R u21 Z1462 21),(R u36 Z2655 36),Z3908⟩,⟨(R u79 Z556 79),(R u36 Z1821 36),Z2906,(R Z4082 u106 106)⟩,⟨Z972,Z2031,Z3205,Z972⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1220,(R u111 Z2416 111),Z3601⟩,⟨Z373,(R u96 (R u78 Z1538 78) 96),(R Z2698 u100 100),Z3933⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1896 101),(R u121 Z2934 121),(R Z4123 u106 106)⟩,⟨Z1028,(R Z2086 u33 33),(R u96 Z3294 96),Z1028⟩⟩,⟨⟨(R u1 Z90 1),(R Z1282 u91 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u65 Z440 65),(R u96 (R u79 Z1589 79) 96),Z2794,Z4000⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1937 101),(R u121 Z3026 121),Z4151⟩,⟨(R u85 Z1065 85),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3311,(R u85 Z1065 85)⟩⟩,⟨⟨Z149,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2616 u59 59) u179 179),Z3820⟩,⟨(R u78 Z491 78),(R (R Z1737 u33 33) u50 50),Z2838,Z4027⟩,⟨(R u114 Z922 114),(R u101 Z1997 101),(R u57 Z3124 57),(R u114 Z922 114)⟩,⟨(R u85 Z1112 85),(R (R Z2299 u47 47) u173 173),Z3424,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1182,(R u78 Z2365 78),Z3501⟩,⟨(R u78 Z287 78),(R u85 Z1490 85),Z2665,Z3914⟩,⟨Z567,(R (R (R u36 Z1839 36) u44 44) u164 164),Z2910,Z4094⟩,⟨Z990,Z2051,Z3209,Z990⟩⟩,⟨⟨(R u1 Z39 1),(R u96 Z1226 96),(R u111 (R u79 Z2421 79) 111),Z3608⟩,⟨(R Z400 u80 80),(R u96 (R u78 Z1542 78) 96),(R u101 (R u85 Z2746 85) 101),Z3938⟩,⟨(R u78 Z654 78),Z1905,(R u121 Z2939 121),Z4129⟩,⟨Z1038,Z2122,(R u96 Z3299 96),Z1038⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2511 u33 33) u50 50) u53 53),Z3701⟩,⟨Z459,(R u96 (R u92 Z1637 92) 96),Z2803,Z4009⟩,⟨(R u21 (R u1 Z842 1) 21),Z1958,(R u121 Z3037 121),Z4157⟩,⟨Z1076,Z2255,Z3321,Z1076⟩⟩,⟨⟨(R u36 Z154 36),(R u92 Z1434 92),Z2636,Z3825⟩,⟨(R Z509 u106 106),(R u36 Z1771 36),Z2850,Z4032⟩,⟨(R u114 Z929 114),Z2011,(R u121 Z3138 121),(R u114 Z929 114)⟩,⟨(R u21 Z1131 21),(R u111 (R u101 Z2317 101) 111),Z3443,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1195,(R u78 Z2375 78),Z3519⟩,⟨(R u79 Z334 79),Z1507,(R u114 Z2675 114),Z3920⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2925 57),Z4102⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2058 u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 (R u27 Z1239 27) 57),(R u111 (R u79 Z2427 79) 111),Z3613⟩,⟨(R Z405 u80 80),Z1553,Z2769,Z3983⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 Z1910 37),(R u121 Z2944 121),Z4134⟩,⟨(R u21 Z1049 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u96 Z3303 96),(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u92 Z1328 92),(R u114 Z2590 114),Z3756⟩,⟨Z473,(R u101 (R u65 Z1692 65) 101),Z2813,Z4013⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1971 37),(R u92 Z3098 92),Z4163⟩,⟨(R u21 Z1081 21),(R (R Z2270 u100 100) u106 106),Z3327,(R u21 Z1081 21)⟩⟩,⟨⟨Z158,(R u96 (R u92 Z1439 92) 96),Z2643,Z3871⟩,⟨(R u27 Z520 27),(R u36 Z1775 36),Z2859,Z4040⟩,⟨Z943,Z2020,Z3158,Z943⟩,⟨(R u21 Z1142 21),Z2330,Z3470,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1214,(R u111 (R u79 Z2412 79) 111),Z3525⟩,⟨(R u79 Z346 79),(R u96 Z1527 96),Z2682,Z3927⟩,⟨(R u92 Z611 92),(R u101 Z1890 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4119 u106 106)⟩,⟨(R u92 Z1017 92),(R u57 Z2070 57),(R u111 Z3251 111),(R u92 Z1017 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1251 27) 57),Z2450,Z3661⟩,⟨(R u1 Z420 1),(R u96 (R u79 Z1582 79) 96),(R u114 Z2790 114),(R Z3996 u106 106)⟩,⟨(R u79 Z764 79),(R u101 Z1932 101),(R u121 Z2976 121),Z4139⟩,⟨(R u85 Z1060 85),Z2185,Z3307,(R u85 Z1060 85)⟩⟩,⟨⟨Z139,(R u27 Z1358 27),Z2594,Z3810⟩,⟨(R Z480 u14 14),Z1712,Z2824,Z4021⟩,⟨Z894,(R u111 (R u101 Z1986 101) 111),(R u57 Z3111 57),Z4167⟩,⟨(R u85 Z1107 85),Z2276,Z3412,(R u85 Z1107 85)⟩⟩,⟨⟨Z162,(R u21 Z1449 21),Z2647,Z3900⟩,⟨(R u27 Z532 27),Z1811,(R (R Z2884 u64 64) u184 184),Z4046⟩,⟨(R u27 Z954 27),Z2025,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u27 Z954 27)⟩,⟨(R u85 Z1156 85),Z2341,Z3475,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),(R Z2354 u14 14),Z3496⟩,⟨(R Z191 u100 100),(R Z1470 u157 157),Z2656,Z3909⟩,⟨(R Z562 u91 91),(R u36 Z1822 36),Z2907,Z4084⟩,⟨Z981,Z2035,Z3206,Z981⟩⟩,⟨⟨Z35,(R u96 Z1222 96),(R u111 (R u79 Z2417 79) 111),Z3603⟩,⟨(R Z377 u136 136),(R u96 Z1539 96),(R u101 (R u85 Z2736 85) 101),Z3935⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1898 101),(R u121 Z2935 121),Z4124⟩,⟨(R u92 Z1029 92),(R u121 Z2102 121),Z3296,(R u92 Z1029 92)⟩⟩,⟨⟨(R u1 Z91 1),Z1288,(R u111 Z2462 111),Z3670⟩,⟨(R u65 Z449 65),(R u79 Z1595 79),(R u114 Z2796 114),Z4003⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u101 Z1938 101),(R u121 Z3027 121),Z4152⟩,⟨(R u85 Z1066 85),(R u111 Z2197 111),Z3317,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u96 (R u92 Z1431 92) 96),(R (R Z2618 u59 59) u179 179),Z3821⟩,⟨(R u78 Z496 78),(R (R Z1760 u100 100) u106 106),Z2839,Z4029⟩,⟨(R u114 Z924 114),(R u111 (R u101 Z1998 101) 111),(R Z3129 u53 53),(R u114 Z924 114)⟩,⟨Z1128,(R u111 (R u101 Z2304 101) 111),Z3425,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1188,Z2369,Z3505⟩,⟨(R u78 Z288 78),(R u85 Z1493 85),(R u36 Z2666 36),Z3915⟩,⟨Z570,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2911,Z4096⟩,⟨Z992,Z2052,Z3210,Z992⟩⟩,⟨⟨(R u1 Z43 1),Z1227,(R u111 (R u79 Z2424 79) 111),Z3609⟩,⟨(R Z401 u80 80),(R u78 Z1543 78),Z2753,Z3939⟩,⟨(R u79 Z656 79),(R u37 Z1906 37),(R u121 Z2940 121),Z4130⟩,⟨(R u21 Z1044 21),Z2124,(R u96 Z3300 96),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 (R u114 Z2516 114) 121),Z3742⟩,⟨Z462,(R u96 (R u92 Z1643 92) 96),Z2806,Z4010⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1959 37),(R u121 Z3039 121),Z4159⟩,⟨(R u21 Z1077 21),Z2256,Z3322,(R u21 Z1077 21)⟩⟩,⟨⟨Z155,(R u92 Z1435 92),Z2639,Z3854⟩,⟨Z512,(R u36 Z1772 36),Z2851,Z4033⟩,⟨Z930,(R u36 Z2016 36),(R u121 Z3144 121),Z930⟩,⟨(R u21 Z1133 21),(R u101 Z2320 101),Z3447,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1201,(R Z2376 u106 106),Z3521⟩,⟨(R u79 Z335 79),Z1518,(R u114 Z2677 114),Z3921⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1879 37),(R u57 Z2926 57),(R Z4114 u106 106)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2059 u100 100),(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),(R u111 (R u79 Z2428 79) 111),Z3632⟩,⟨(R u1 Z408 1),(R u27 Z1566 27),(R (R Z2774 u50 50) u53 53),Z3984⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 Z1911 37),(R u121 Z2945 121),Z4136⟩,⟨(R u21 Z1050 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3304,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1339,(R u114 Z2591 114),Z3769⟩,⟨Z474,(R u101 (R u65 Z1698 65) 101),Z2814,Z4014⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1974 37),Z3099,Z4164⟩,⟨(R u21 Z1083 21),(R (R Z2271 u100 100) u106 106),Z3328,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 Z159 36),(R u92 Z1440 92),Z2644,Z3872⟩,⟨Z521,Z1782,Z2863,Z4041⟩,⟨(R u27 Z944 27),(R u36 Z2022 36),Z3168,(R u27 Z944 27)⟩,⟨(R u21 Z1143 21),Z2332,Z3471,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1216 96),(R u111 Z2413 111),Z3545⟩,⟨Z353,(R u96 (R u78 Z1529 78) 96),(R u114 Z2684 114),(R Z3929 u106 106)⟩,⟨(R Z613 u80 80),(R u101 Z1891 101),(R u121 Z2930 121),(R Z4120 u106 106)⟩,⟨(R u92 Z1020 92),(R u57 Z2074 57),Z3259,(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3663⟩,⟨(R u1 Z421 1),(R u96 Z1583 96),(R u114 Z2791 114),Z3997⟩,⟨(R u111 (R u79 Z765 79) 111),(R u101 Z1933 101),(R u121 (R u114 Z2977 114) 121),Z4140⟩,⟨(R u85 Z1061 85),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R u96 Z3308 96),(R u85 Z1061 85)⟩⟩,⟨⟨Z141,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2606,Z3811⟩,⟨(R Z481 u14 14),(R u36 Z1723 36),(R Z2829 u53 53),(R Z4023 u106 106)⟩,⟨Z897,(R u101 Z1987 101),(R u57 Z3112 57),Z897⟩,⟨(R u85 Z1108 85),(R u37 Z2281 37),Z3415,(R u85 Z1108 85)⟩⟩,⟨⟨Z172,(R u21 Z1452 21),Z2652,Z3901⟩,⟨(R Z534 u15 15),(R Z1813 u100 100),(R (R Z2885 u64 64) u184 184),Z4047⟩,⟨(R u27 Z956 27),(R u36 Z2028 36),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u27 Z956 27)⟩,⟨(R u85 Z1159 85),Z2343,Z3488,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1171 85),Z2358,Z3498⟩,⟨Z247,(R u85 Z1478 85),(R u36 Z2657 36),Z3911⟩,⟨Z565,(R u36 Z1825 36),Z2908,Z4086⟩,⟨(R Z983 u91 91),Z2046,Z3207,(R Z983 u91 91)⟩⟩,⟨⟨(R u1 Z37 1),(R u96 Z1223 96),(R u111 (R u79 Z2418 79) 111),Z3604⟩,⟨(R Z379 u136 136),(R u96 (R u78 Z1540 78) 96),(R u101 (R u85 Z2742 85) 101),Z3936⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1901 101),(R u121 Z2936 121),Z4126⟩,⟨(R u92 Z1033 92),(R u121 Z2106 121),(R u96 Z3297 96),(R u92 Z1033 92)⟩⟩,⟨⟨(R u1 Z92 1),Z1305,(R Z2487 u80 80),Z3689⟩,⟨(R u65 Z450 65),(R u79 Z1599 79),(R u114 Z2797 114),Z4004⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1939 101),(R u121 Z3028 121),Z4153⟩,⟨(R u85 Z1068 85),(R u111 Z2201 111),Z3318,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 (R u92 Z1432 92) 96),(R (R Z2619 u59 59) u179 179),Z3823⟩,⟨(R u78 Z497 78),Z1765,Z2841,Z4030⟩,⟨(R u114 Z925 114),(R u111 (R u101 Z1999 101) 111),(R u121 Z3132 121),(R u114 Z925 114)⟩,⟨Z1129,(R u101 Z2311 101),Z3427,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1189,(R u78 Z2370 78),Z3506⟩,⟨(R (R Z326 u5 5) u15 15),Z1496,(R u36 Z2667 36),Z3916⟩,⟨Z576,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2923 57),Z4098⟩,⟨Z995,Z2053,Z3211,Z995⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1228 96),(R u111 Z2425 111),Z3610⟩,⟨(R Z403 u80 80),(R u78 Z1545 78),Z2767,Z3981⟩,⟨(R (R u78 Z718 78) u80 80),(R u37 Z1907 37),(R u121 Z2941 121),Z4131⟩,⟨(R u21 Z1045 21),Z2135,Z3301,(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u114 Z2588 114),Z3746⟩,⟨Z463,(R u96 (R u92 Z1650 92) 96),Z2811,Z4011⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1961 37),Z3052,Z4161⟩,⟨(R u21 Z1078 21),Z2259,Z3323,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u96 (R u92 Z1437 92) 96),Z2641,Z3866⟩,⟨(R u27 Z515 27),(R u36 Z1773 36),Z2856,Z4037⟩,⟨Z936,(R u36 Z2017 36),(R u121 Z3150 121),Z936⟩,⟨(R u21 Z1140 21),(R u101 Z2322 101),Z3449,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1203 u32 32),(R u111 Z2409 111),Z3522⟩,⟨Z336,(R (R Z1521 u14 14) u32 32),Z2678,Z3922⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2927 57),(R Z4115 u106 106)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2064,(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1245 57),(R u111 Z2429 111),Z3635⟩,⟨(R u1 Z411 1),(R u27 Z1571 27),(R (R Z2776 u50 50) u53 53),Z3992⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 Z1913 37),(R u121 Z2973 121),Z4137⟩,⟨(R u21 Z1053 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u96 Z3305 96),(R u21 Z1053 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1353 27),(R u114 Z2592 114),Z3773⟩,⟨Z475,(R u101 (R u65 Z1703 65) 101),Z2815,Z4016⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1983 u47 47) u167 167),Z3105,Z4165⟩,⟨(R u21 Z1085 21),(R (R Z2273 u100 100) u106 106),Z3351,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u92 (R Z1444 u91 91) 92),Z2645,Z3895⟩,⟨(R u27 Z522 27),Z1785,(R (R Z2880 u64 64) u184 184),Z4043⟩,⟨(R u27 Z945 27),(R u36 Z2023 36),Z3178,(R u27 Z945 27)⟩,⟨(R u21 Z1144 21),Z2335,Z3472,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1217 96),(R u111 Z2414 111),Z3546⟩,⟨Z370,Z1533,(R u114 Z2686 114),Z3930⟩,⟨Z618,(R u101 Z1892 101),(R u121 Z2931 121),(R Z4121 u106 106)⟩,⟨Z1022,(R u57 Z2076 57),Z3291,Z1022⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3665⟩,⟨(R Z429 u137 137),(R u96 (R u79 Z1587 79) 96),(R u114 Z2792 114),Z3998⟩,⟨(R (R u79 Z771 79) u80 80),(R u101 Z1934 101),(R u121 Z2979 121),Z4149⟩,⟨(R u85 Z1062 85),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R u96 Z3309 96),(R u85 Z1062 85)⟩⟩,⟨⟨Z146,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2613,Z3816⟩,⟨(R Z484 u14 14),(R u36 Z1725 36),(R Z2832 u53 53),Z4024⟩,⟨(R Z906 u50 50),(R u111 (R u101 Z1995 101) 111),(R u57 Z3117 57),(R Z906 u50 50)⟩,⟨(R u85 Z1109 85),(R u37 Z2284 37),Z3417,(R u85 Z1109 85)⟩⟩,⟨⟨Z173,(R u21 Z1456 21),(R u36 Z2653 36),Z3905⟩,⟨(R u79 Z545 79),(R Z1814 u100 100),Z2888,Z4048⟩,⟨Z959,(R u36 Z2029 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z959⟩,⟨(R u85 Z1166 85),Z2346,Z3489,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1180,(R u78 Z2359 78),Z3500⟩,⟨(R u78 Z284 78),(R u85 Z1484 85),(R u36 Z2664 36),Z3913⟩,⟨Z566,(R u36 Z1831 36),Z2909,Z4090⟩,⟨Z989,Z2047,Z3208,Z989⟩⟩,⟨⟨(R u1 Z38 1),(R u96 Z1225 96),(R u111 Z2420 111),Z3606⟩,⟨Z380,(R u96 Z1541 96),(R u101 (R u85 Z2745 85) 101),Z3937⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z4128⟩,⟨(R u92 Z1035 92),(R Z2112 u106 106),Z3298,(R u92 Z1035 92)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2488,Z3690⟩,⟨Z455,(R u96 (R u92 Z1633 92) 96),(R u114 Z2798 114),Z4008⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1941 101),(R u121 Z3036 121),Z4155⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2220,Z3319,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z153,(R u96 (R u92 Z1433 92) 96),Z2630,Z3824⟩,⟨(R u78 Z502 78),(R u36 Z1770 36),Z2849,Z4031⟩,⟨(R u114 Z927 114),(R u101 Z2000 101),(R u121 Z3137 121),(R u114 Z927 114)⟩,⟨(R u21 Z1130 21),(R u111 (R u101 Z2313 101) 111),Z3430,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1194,(R u78 Z2371 78),Z3517⟩,⟨(R u79 Z331 79),Z1500,(R u114 Z2674 114),Z3917⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2924 57),Z4100⟩,⟨(R (R Z1011 u28 28) u148 148),Z2057,(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),Z1235,(R u111 (R u79 Z2426 79) 111),Z3611⟩,⟨(R Z404 u80 80),(R u78 Z1546 78),Z2768,Z3982⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 Z1908 37),(R u121 Z2943 121),Z4132⟩,⟨(R u21 Z1046 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3302,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u92 Z1325 92),(R u114 Z2589 114),Z3749⟩,⟨Z469,(R u96 (R Z1656 u80 80) 96),Z2812,Z4012⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1970 37),(R u92 Z3096 92),Z4162⟩,⟨(R u21 Z1080 21),Z2268,Z3325,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 (R u92 Z1438 92) 96),Z2642,Z3868⟩,⟨Z516,(R u36 Z1774 36),Z2858,(R Z4039 u106 106)⟩,⟨(R u27 Z941 27),Z2019,Z3155,(R u27 Z941 27)⟩,⟨(R u21 Z1141 21),Z2329,Z3469,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1206 u32 32),(R u111 Z2411 111),Z3524⟩,⟨(R u79 Z343 79),(R (R Z1524 u14 14) u32 32),Z2680,Z3923⟩,⟨(R u92 Z607 92),(R u101 Z1889 101),(R u57 Z2928 57),(R Z4117 u106 106)⟩,⟨Z1016,(R u57 Z2067 57),(R (R (R Z3237 u47 47) u59 59) u191 191),Z1016⟩⟩,⟨⟨(R u65 Z68 65),(R u57 (R u27 Z1248 27) 57),Z2435,Z3639⟩,⟨(R u1 Z415 1),(R (R Z1577 u15 15) u32 32),(R (R Z2778 u50 50) u53 53),(R Z3995 u106 106)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u37 Z1914 37),(R u121 (R u114 Z2974 114) 121),Z4138⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2170,(R u96 Z3306 96),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1355 27),(R u114 Z2593 114),Z3774⟩,⟨Z479,(R u101 (R u65 Z1704 65) 101),Z2823,Z4017⟩,⟨Z883,(R u101 Z1985 101),(R u57 Z3106 57),Z4166⟩,⟨(R u85 Z1103 85),(R (R Z2275 u100 100) u106 106),Z3385,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1447,Z2646,Z3899⟩,⟨(R u27 Z528 27),Z1808,(R (R Z2881 u64 64) u184 184),Z4045⟩,⟨Z946,(R u36 Z2024 36),(R (R (R Z3179 u58 58) u64 64) u190 190),Z946⟩,⟨(R Z1154 u151 151),Z2340,Z3473,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1218,(R u111 (R u79 Z2415 79) 111),Z3598⟩,⟨Z371,(R u78 Z1536 78),(R u114 Z2688 114),Z3931⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u101 Z1894 101),(R u121 Z2932 121),(R Z4122 u106 106)⟩,⟨(R u92 Z1026 92),(R u57 Z2080 57),Z3292,(R u92 Z1026 92)⟩⟩,⟨⟨Z88,(R u121 Z1280 121),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3666⟩,⟨(R u65 Z437 65),(R u96 Z1588 96),Z2793,Z3999⟩,⟨Z795,(R u101 Z1936 101),(R u121 (R u114 Z2981 114) 121),Z4150⟩,⟨(R u85 Z1064 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u96 Z3310 96),(R u85 Z1064 85)⟩⟩,⟨⟨(R u36 Z148 36),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2615 u59 59) u179 179),Z3817⟩,⟨(R u78 Z486 78),(R u36 Z1727 36),Z2837,Z4025⟩,⟨(R Z908 u50 50),(R u101 Z1996 101),(R u57 Z3118 57),(R Z908 u50 50)⟩,⟨(R u85 Z1111 85),(R u37 Z2285 37),Z3422,(R u85 Z1111 85)⟩⟩,⟨⟨Z178,(R u21 Z1461 21),Z2654,(R Z3907 u106 106)⟩,⟨(R u79 Z551 79),(R u36 Z1819 36),Z2889,Z4049⟩,⟨Z969,(R u36 Z2030 36),Z3192,Z969⟩,⟨(R u85 Z1167 85),(R Z2351 u14 14),Z3491,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

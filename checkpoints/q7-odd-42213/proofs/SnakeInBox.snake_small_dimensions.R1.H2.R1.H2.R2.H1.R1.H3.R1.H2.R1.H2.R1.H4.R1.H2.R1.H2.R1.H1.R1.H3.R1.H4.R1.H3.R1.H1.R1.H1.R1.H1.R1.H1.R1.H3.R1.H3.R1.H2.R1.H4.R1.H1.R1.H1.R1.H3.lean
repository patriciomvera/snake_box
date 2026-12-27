import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 131407143297191) (lf 12215091254)) (node (lf 927837190414786694) (lf 1135011022429847708) (lf 137454121795762) (lf 125356540198966)) (node (lf 12819062935) (lf 876635) (lf 3490073) (lf 12819062935)) (node (lf 6789194545579406164104) (lf 118761551708308) (lf 3490135) (lf 6789194545579406164104))) (node (node (lf 9463472261) (lf 34638307680295) (lf 1007723) (lf 12215148598)) (node (lf 3556941829) (lf 565315) (lf 16846119099) (lf 2031811)) (node (lf 29139809902597) (lf 14027432077) (lf 3309867) (lf 29139809902597)) (node (lf 4094009381) (lf 136903762043093) (lf 3359079) (lf 4094009381))) (node (node (lf 11208302727) (lf 855784546461073558) (lf 1135037413930598572) (lf 1335408)) (node (lf 5838659603) (lf 55531042021381) (lf 17248936127) (lf 16644751446)) (node (lf 125906229436549) (lf 13893165199) (lf 3473729) (lf 125906229436549)) (node (lf 12819243183) (lf 1769680) (lf 3391859) (lf 12819243183))) (node (node (lf 92368171745412) (lf 1548349) (lf 1657386792662171696) (lf 138549740404776)) (node (lf 172041) (lf 98531217821735768159698950) (lf 3260675) (lf 2031728)) (node (lf 127004935774343) (lf 14430150867) (lf 3244363) (lf 127004935774343)) (node (lf 97318524493969) (lf 130307766132901) (lf 1335440) (lf 97318524493969)))) (node (node (node (lf 1597573) (lf 1387137825643986964) (lf 1071984270166769830) (lf 14362574934)) (node (lf 936845489248256136) (lf 12819325111) (lf 140754200363224) (lf 16644489270)) (node (lf 1335331) (lf 1794253) (lf 3227941) (lf 1335331)) (node (lf 8560118009301034123400) (lf 1761367) (lf 3277149) (lf 8560118009301034123400))) (node (node (lf 11074117765) (lf 1396146124410372118) (lf 2056427) (lf 14227767331)) (node (lf 10182981059645083369476) (lf 1614019) (lf 1711436586065690716) (lf 125358553464916)) (node (lf 55528894275589) (lf 1062963875027648652) (lf 3424565) (lf 55528894275589)) (node (lf 15906250925) (lf 1794139) (lf 3539303) (lf 15906250925))) (node (node (lf 13355835527) (lf 136901614280873) (lf 62129856897103) (lf 16912769148)) (node (lf 47832446984211) (lf 125907840311429) (lf 17181917374) (lf 15772450916)) (node (lf 30239724216359) (lf 7583965263) (lf 3227973) (lf 30239724216359)) (node (lf 11745419407) (lf 1859683) (lf 3187075) (lf 11745419407))) (node (node (lf 95117487743109) (lf 8389107765) (lf 1007699) (lf 116560312827956)) (node (lf 10537361555) (lf 963883583311200390) (lf 3416479) (lf 10537361555)) (node (lf 6715398561535624495238) (lf 14430134419) (lf 3211601) (lf 6715398561535624495238)) (node (lf 97318323159184) (lf 1044961022799544484) (lf 1597584) (lf 97318323159184)))) (node (node (node (lf 1335443) (lf 103916265447573) (lf 136904835915945) (lf 1278064)) (node (lf 14161191059) (lf 12819292335) (lf 2056315) (lf 14362001475)) (node (lf 811043) (lf 1053962173398220994) (lf 3375401) (lf 811043)) (node (lf 1417379) (lf 1540278906820018198) (lf 3309923) (lf 1417379))) (node (node (lf 13221798021) (lf 105015777091751) (lf 68727060930637) (lf 15301640227)) (node (lf 99516339626117) (lf 1613893) (lf 1711436585126035516) (lf 14227996756)) (node (lf 99517413531813) (lf 7449747535) (lf 3359031) (lf 99517413531813)) (node (lf 12684992653) (lf 16846119067) (lf 3375473) (lf 12684992653))) (node (node (lf 2751537159) (lf 136351858458792) (lf 16040911055) (lf 13087604776)) (node (lf 118209782145171) (lf 1630279) (lf 2105597) (lf 15435915366)) (node (lf 56628540203047) (lf 14027432081) (lf 3375433) (lf 56628540203047)) (node (lf 8781505959783715618958) (lf 8634112179769926238370) (lf 3416479) (lf 8781505959783715618958))) (node (node (lf 112710479093893) (lf 139100906021045) (lf 679987) (lf 12080472116)) (node (lf 120407060603027) (lf 4765294601) (lf 3547567) (lf 120407060603027)) (node (lf 1333091880732508196) (lf 51132995510293) (lf 3424597) (lf 1333091880732508196)) (node (lf 3557187603) (lf 61029808136231) (lf 15436218470) (lf 3557187603)))) (node (node (node (lf 4630585349) (lf 828761849185206420) (lf 136355080077480) (lf 11275624488)) (node (lf 1220629) (lf 516145) (lf 16980599003) (lf 1597547)) (node (lf 1859747) (lf 7315529805) (lf 3506473) (lf 1859747)) (node (lf 1053944579064430754) (lf 118761685926038) (lf 3424613) (lf 1053944579064430754))) (node (node (lf 2617434119) (lf 855785096552530086) (lf 139104127590573) (lf 1925155)) (node (lf 954848892909928580) (lf 6778691653) (lf 140754468946108) (lf 126458199326806)) (node (lf 125906229469349) (lf 14027448519) (lf 3522871) (lf 125906229469349)) (node (lf 1433647) (lf 1567303803656110156) (lf 3482023) (lf 1433647))) (node (node (lf 73733) (lf 16845889723) (lf 1076488969238724782) (lf 126455112319016)) (node (lf 963870385950048390) (lf 5839052807) (lf 3187075) (lf 917611)) (node (lf 100617059377319) (lf 6107603027) (lf 3490121) (lf 100617059377319)) (node (lf 3288703017) (lf 1603336999258325028) (lf 3539325) (lf 3288703017))) (node (node (lf 11745239183) (lf 139100905971869) (lf 2056371) (lf 12214362166)) (node (lf 86321998758028) (lf 180324605132808) (lf 3277077) (lf 86321998758028)) (node (lf 101716168335525) (lf 1531274456545656852) (lf 3359063) (lf 101716168335525)) (node (lf 12550840499) (lf 1612349146650951718) (lf 1277987) (lf 12550840499))))) (node (node (node (node (lf 1106053) (lf 29140480991253) (lf 1071984270166999238) (lf 1278019)) (node (lf 792713258540826760) (lf 1564735) (lf 141303956185273) (lf 126456051843126)) (node (lf 12751945878) (lf 12175328519692063703106) (lf 3522841) (lf 12751945878)) (node (lf 8560118009301034123428) (lf 972894631594852500) (lf 3539287) (lf 8560118009301034123428))) (node (node (lf 10000343173) (lf 34638307581975) (lf 1941739) (lf 1597475)) (node (lf 5704425477) (lf 581699) (lf 2072701) (lf 16912449603)) (node (lf 55528894308389) (lf 15906480325) (lf 3326251) (lf 55528894308389)) (node (lf 7315234853) (lf 16711885015) (lf 3408231) (lf 7315234853))) (node (node (lf 13355786375) (lf 101717107974313) (lf 1067481769849749676) (lf 2031651)) (node (lf 3691175943) (lf 97926681115943859833552900) (lf 16846282943) (lf 138552827412566)) (node (lf 6641602578041397330052) (lf 16040714383) (lf 3522881) (lf 6641602578041397330052)) (node (lf 11879702671) (lf 2097368) (lf 3506547) (lf 11879702671))) (node (node (lf 92368641532038) (lf 8389107771) (lf 1657386792661942320) (lf 100067638165556)) (node (lf 153933104447496) (lf 127008023109831) (lf 3293443) (lf 16912449648)) (node (lf 127005875364007) (lf 14698586323) (lf 3260747) (lf 127005875364007)) (node (lf 97318390276241) (lf 130307497435301) (lf 11275468840) (lf 97318390276241)))) (node (node (node (lf 1204359) (lf 1387141674136010772) (lf 1071983720075411622) (lf 15302099044)) (node (lf 936845489248239752) (lf 12819325111) (lf 140754200363192) (lf 138550679928886)) (node (lf 303139) (lf 1695939) (lf 3309861) (lf 303139)) (node (lf 385069) (lf 52232641372183) (lf 3211615) (lf 385069))) (node (node (lf 13221601413) (lf 1396149973036613654) (lf 1941613) (lf 14228414548)) (node (lf 99516339626131) (lf 1630403) (lf 1711436586065690684) (lf 126458065109076)) (node (lf 88253503491431971867082756) (lf 1695823) (lf 3473717) (lf 88253503491431971867082756)) (node (lf 12684992677) (lf 6376104027) (lf 3211631) (lf 12684992677))) (node (node (lf 11208417415) (lf 101717040857256) (lf 62129856897071) (lf 98967321215016)) (node (lf 47832446984199) (lf 125908377182341) (lf 17181819070) (lf 15301738596)) (node (lf 30239321546759) (lf 7583965261) (lf 3342661) (lf 30239321546759)) (node (lf 16040452263) (lf 6913040483) (lf 3219847) (lf 16040452263))) (node (node (lf 112709673787525) (lf 8389107757) (lf 1007667) (lf 117659824472116)) (node (lf 12550643867) (lf 1035941177349128326) (lf 3449251) (lf 12550643867)) (node (lf 8486285992611741450374) (lf 14698569875) (lf 3342673) (lf 8486285992611741450374)) (node (lf 1466419) (lf 1062975421309026468) (lf 14228258900) (lf 1466419)))) (node (node (node (lf 1597587) (lf 101716973625493) (lf 136904835899561) (lf 2031772)) (node (lf 14161207443) (lf 1564855) (lf 8389615707) (lf 14362894422)) (node (lf 1351843) (lf 1679437) (lf 3408169) (lf 1351843)) (node (lf 1433763) (lf 1540282755446259734) (lf 3342691) (lf 1433763))) (node (node (lf 7231862348606289805445) (lf 105015777091735) (lf 68727060930605) (lf 15302156388)) (node (lf 117108525670533) (lf 5704884293) (lf 139105067180221) (lf 16644735060)) (node (lf 95119098552453) (lf 6375989319) (lf 3408183) (lf 95119098552453)) (node (lf 15906349229) (lf 137453652033690) (lf 3408241) (lf 15906349229))) (node (node (lf 73735) (lf 12819341499) (lf 16040911023) (lf 116559507521576)) (node (lf 12282159239) (lf 5839118407) (lf 2105593) (lf 15435956326)) (node (lf 56628540137479) (lf 114912791199888) (lf 3408201) (lf 56628540137479)) (node (lf 1450033) (lf 1876069) (lf 3441021) (lf 1450033))) (node (node (lf 112711552966797) (lf 139100906021021) (lf 1666398938913718322) (lf 12080513076)) (node (lf 981886983818403986) (lf 5436399625) (lf 3383707) (lf 981886983818403986)) (node (lf 1333088032240467976) (lf 1531274456545771588) (lf 3473749) (lf 1333088032240467976)) (node (lf 3959873587) (lf 1612349146651181126) (lf 1179760) (lf 3959873587)))) (node (node (node (lf 2483200005) (lf 846776247694688404) (lf 893035) (lf 12080021539)) (node (lf 3556941843) (lf 499761) (lf 16980598971) (lf 917571)) (node (lf 1351717) (lf 6241755205) (lf 3522857) (lf 1351717)) (node (lf 1417261) (lf 118761685827734) (lf 3457381) (lf 1417261))) (node (node (lf 4764917767) (lf 855785096552530070) (lf 130307497500845) (lf 1335403)) (node (lf 954862087049461892) (lf 5704818693) (lf 139105000063164) (lf 14362173526)) (node (lf 125905424130181) (lf 16040730831) (lf 3375425) (lf 125905424130181)) (node (lf 3288719399) (lf 1567320846287716428) (lf 3506545) (lf 3288719399))) (node (node (lf 335881) (lf 12550824091) (lf 62129856946257) (lf 11275165736)) (node (lf 188437) (lf 6912794631) (lf 3195139) (lf 2031723)) (node (lf 127005338443943) (lf 5704933395) (lf 3539273) (lf 127005338443943)) (node (lf 62125695672361) (lf 13134568224772871192612) (lf 3383707) (lf 62125695672361))) (node (node (lf 13892722831) (lf 139100905906333) (lf 1859795) (lf 13087719478)) (node (lf 103364630364308) (lf 180325276237832) (lf 3375385) (lf 103364630364308)) (node (lf 128104447402149) (lf 117112149942421) (lf 3408215) (lf 128104447402149)) (node (lf 12148170899) (lf 131407277777095) (lf 1335452) (lf 12148170899))))) (node (node (node (node (lf 1204357) (lf 1387141674136125476) (lf 1071984270166999206) (lf 1597596)) (node (lf 936828446616682632) (lf 4228341815) (lf 141303956054201) (lf 12214689846)) (node (lf 12751945870) (lf 1695949) (lf 3293467) (lf 12751945870)) (node (lf 8560081976655523119240) (lf 117112082825364) (lf 3178845) (lf 8560081976655523119240))) (node (node (lf 11074084997) (lf 1396149973036711974) (lf 1958123) (lf 1335363)) (node (lf 5704687637) (lf 680003) (lf 68727732019293) (lf 16913031292)) (node (lf 55528088969221) (lf 13758931085) (lf 3375413) (lf 55528088969221)) (node (lf 11879686309) (lf 16711885013) (lf 3457383) (lf 11879686309))) (node (node (lf 10134610055) (lf 136901614297269) (lf 1135037413930401964) (lf 2031779)) (node (lf 5838659591) (lf 125908377247941) (lf 17181917422) (lf 126459138850916)) (node (lf 8412490009117514285188) (lf 1071971074416623758) (lf 3547567) (lf 8412490009117514285188)) (node (lf 16040468655) (lf 2097360) (lf 3252619) (lf 16040468655))) (node (node (lf 92368641532036) (lf 68723570860085) (lf 1657386792527724592) (lf 12080144436)) (node (lf 1269787) (lf 127007486173319) (lf 3326211) (lf 16913465468)) (node (lf 127005338427527) (lf 14295916691) (lf 3293515) (lf 127005338427527)) (node (lf 97318457409704) (lf 1062977070778040516) (lf 12080775220) (lf 97318457409704)))) (node (node (node (lf 1335431) (lf 101716973740197) (lf 136904835916005) (lf 15436316774)) (node (lf 82814444134824463330082835) (lf 1564859) (lf 140754200232120) (lf 14227767363)) (node (lf 319523) (lf 1794255) (lf 3227943) (lf 319523)) (node (lf 10994736881380318609442) (lf 1540282755446358086) (lf 3318163) (lf 10994736881380318609442))) (node (node (lf 11074183301) (lf 11437260579116744491030) (lf 68727060930661) (lf 14362001443)) (node (lf 117108525670547) (lf 1728707) (lf 1711436586065559612) (lf 14227955796)) (node (lf 88255274378863047984037892) (lf 5436465223) (lf 3506485) (lf 88255274378863047984037892)) (node (lf 11611185293) (lf 6376087579) (lf 3285391) (lf 11611185293))) (node (node (lf 13355901063) (lf 136351858475188) (lf 62129856700463) (lf 100066832859176)) (node (lf 12282159251) (lf 954875284410613892) (lf 16779165886) (lf 16644866148)) (node (lf 56628540153895) (lf 1513271052884099148) (lf 3211591) (lf 56628540153895)) (node (lf 16040583343) (lf 106993846205060452603936802) (lf 3375485) (lf 16040583343))) (node (node (lf 95118293082253) (lf 68723570810925) (lf 811091) (lf 125356405981236)) (node (lf 14698127515) (lf 1035945575395639430) (lf 3482023) (lf 14698127515)) (node (lf 1384489) (lf 8043744303020015894674) (lf 3375445) (lf 1384489)) (node (lf 3691421747) (lf 1062977070777794724) (lf 14362476630) (lf 3691421747)))) (node (node (node (lf 873787397950718084) (lf 846777897163571364) (lf 128108541542568) (lf 16912711804)) (node (lf 14161240211) (lf 1564847) (lf 8389615675) (lf 15302418532)) (node (lf 1368227) (lf 5436448837) (lf 3424553) (lf 1368227)) (node (lf 1532079) (lf 119311441649815) (lf 3375461) (lf 1532079))) (node (node (lf 1105927) (lf 101717107859607) (lf 68726792429645) (lf 15435874339)) (node (lf 117110136348821) (lf 6778626117) (lf 140754468946156) (lf 138552693194836)) (node (lf 125905692598437) (lf 7449731143) (lf 3473719) (lf 125905692598437)) (node (lf 15906218125) (lf 68725718605909) (lf 3441009) (lf 15906218125))) (node (node (lf 2751537159) (lf 12685107355) (lf 131407143362735) (lf 117659019165736)) (node (lf 14429642887) (lf 6912860231) (lf 17249050873) (lf 16644882534)) (node (lf 88858040197222780681601030) (lf 1728595) (lf 3424585) (lf 88858040197222780681601030)) (node (lf 62125695688745) (lf 1603340847750594628) (lf 3473789) (lf 62125695688745))) (node (node (lf 9731956871) (lf 103915996946589) (lf 2056419) (lf 16644472884)) (node (lf 103914386186389) (lf 5436383241) (lf 3358995) (lf 103914386186389)) (node (lf 1333091880732508168) (lf 1531274456545771540) (lf 3490133) (lf 1333091880732508168)) (node (lf 3691405331) (lf 1612349146651181094) (lf 2031760) (lf 3691405331)))) (node (node (node (lf 4630683653) (lf 846777897163456660) (lf 909419) (lf 12080930868)) (node (lf 5704425491) (lf 175926021685296) (lf 2056411) (lf 1597552)) (node (lf 29140078370853) (lf 14027432133) (lf 3162411) (lf 29140078370853)) (node (lf 3288703013) (lf 118211594469526) (lf 3506533) (lf 3288703013))) (node (node (lf 4765048839) (lf 828762948696850582) (lf 139104127393965) (lf 1925283)) (node (lf 1237015) (lf 6778560517) (lf 140754468831420) (lf 15772336214)) (node (lf 99517413499013) (lf 14027448463) (lf 3408193) (lf 99517413499013)) (node (lf 4228243495) (lf 192420910940238) (lf 3539313) (lf 4228243495))) (node (node (lf 92918464454791) (lf 16845856923) (lf 62129722499121) (lf 11275206696)) (node (lf 1543675913) (lf 56630687948871) (lf 3227907) (lf 2031851)) (node (lf 100616656707719) (lf 6107619411) (lf 3162443) (lf 100616656707719)) (node (lf 7583703085) (lf 1603340847750348836) (lf 1278096) (lf 7583703085))) (node (node (lf 11745222791) (lf 851282596235411612) (lf 1859763) (lf 116560447045686)) (node (lf 103364630315148) (lf 180325276221448) (lf 3408153) (lf 103364630315148)) (node (lf 101716705222821) (lf 119311307415701) (lf 3424599) (lf 101716705222821)) (node (lf 12550856883) (lf 131407277777063) (lf 11275567144) (lf 12550856883))))) (node (node (node (node (lf 1335429) (lf 1387141674136125460) (lf 1044962122311188646) (lf 14228357204)) (node (lf 936845489248256140) (lf 4228309039) (lf 136904835801273) (lf 12214730806)) (node (lf 12751913102) (lf 1679555) (lf 3178789) (lf 12751913102)) (node (lf 8560118005452542083208) (lf 118761551593620) (lf 3244381) (lf 8560118005452542083208))) (node (node (lf 13221568645) (lf 1396149973036711958) (lf 1925347) (lf 1597603)) (node (lf 46732801122309) (lf 811075) (lf 68726792364093) (lf 117661971955796)) (node (lf 55528894341157) (lf 15906480269) (lf 3391797) (lf 55528894341157)) (node (lf 12685025453) (lf 136354006221012) (lf 3506535) (lf 12685025453))) (node (node (lf 11208351879) (lf 136901614297257) (lf 1957999) (lf 16912449571)) (node (lf 5838921751) (lf 117111747289221) (lf 140754267521214) (lf 15301697636)) (node (lf 1368103) (lf 1712209) (lf 3178821) (lf 1368103)) (node (lf 12819226791) (lf 17181638864) (lf 3449251) (lf 12819226791))) (node (node (lf 86321394720901) (lf 4094074925) (lf 1007715) (lf 13087703092)) (node (lf 155037179789339) (lf 127008023044231) (lf 3350935) (lf 155037179789339)) (node (lf 127005875298439) (lf 14698602707) (lf 3342667) (lf 127005875298439)) (node (lf 97318457376912) (lf 1062977070778040484) (lf 12214992950) (lf 97318457376912)))) (node (node (node (lf 1597575) (lf 103916265447589) (lf 128108608659625) (lf 1278059)) (node (lf 10134659219) (lf 12819292335) (lf 136904768684216) (lf 14228676692)) (node (lf 417827) (lf 1794243) (lf 3309863) (lf 417827)) (node (lf 1433773) (lf 1540282755446358038) (lf 3514795) (lf 1433773))) (node (node (lf 13221666949) (lf 105015777091763) (lf 62129722662989) (lf 14362632278)) (node (lf 117110136283283) (lf 1859779) (lf 14020088513050138345532) (lf 15772319828)) (node (lf 88255274414894044026257412) (lf 6376005711) (lf 3522869) (lf 88255274414894044026257412)) (node (lf 15906218149) (lf 14698569883) (lf 3342703) (lf 15906218149))) (node (node (lf 13356032135) (lf 136351858475176) (lf 13503516619794991923246) (lf 11274838056)) (node (lf 14429642899) (lf 1026932878448541828) (lf 17249050873) (lf 138553766936676)) (node (lf 56627600613383) (lf 14027448465) (lf 3342663) (lf 56627600613383)) (node (lf 16040452239) (lf 15504023779) (lf 3391869) (lf 16040452239))) (node (node (lf 112710479126669) (lf 103916399665309) (lf 811059) (lf 126455917625396)) (node (lf 102814874558611) (lf 5436399685) (lf 3514795) (lf 102814874558611)) (node (lf 22542605918217) (lf 1744981) (lf 3391829) (lf 22542605918217)) (node (lf 3959857203) (lf 1892455) (lf 15302000740) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 846777897163571348) (lf 136355080093864) (lf 11274616867)) (node (lf 7748434236364146507923) (lf 516157) (lf 2072827) (lf 15436636262)) (node (lf 1466531) (lf 6241787981) (lf 3457321) (lf 1466531)) (node (lf 1532067) (lf 118761685926086) (lf 3391845) (lf 1532067))) (node (node (lf 2617319431) (lf 105015642742935) (lf 139104127590605) (lf 15436374118)) (node (lf 117110136283269) (lf 5167947781) (lf 1153060609606910140) (lf 125358687682646)) (node (lf 99517145063557) (lf 7449862223) (lf 3506487) (lf 99517145063557)) (node (lf 8707709976289488437388) (lf 68725718556749) (lf 3457393) (lf 8707709976289488437388))) (node (node (lf 2751537157) (lf 16845873339) (lf 16040714415) (lf 125355600674856)) (node (lf 14429905047) (lf 6912925767) (lf 3162371) (lf 138553901154406)) (node (lf 88859811084653856798556166) (lf 5839167571) (lf 3457353) (lf 88859811084653856798556166)) (node (lf 7583703087) (lf 1603340847750594596) (lf 3506557) (lf 7583703087))) (node (node (lf 113809185431687) (lf 139100905971885) (lf 2056403) (lf 138550545711156)) (node (lf 846763051944411276) (lf 180325276237892) (lf 3522835) (lf 846763051944411276)) (node (lf 1333091880732491784) (lf 1531270608053633044) (lf 3539285) (lf 1333091880732491784)) (node (lf 12282405043) (lf 1612345298024710182) (lf 16912613500) (lf 12282405043)))) (node (node (node (lf 4630814725) (lf 1499191) (lf 876643) (lf 12214255651)) (node (lf 46732801122323) (lf 1597507) (lf 2056379) (lf 2031683)) (node (lf 55528357437477) (lf 15906513101) (lf 3244331) (lf 55528357437477)) (node (lf 7315267629) (lf 14564384981) (lf 3539301) (lf 7315267629))) (node (node (lf 10134560903) (lf 855785096552431766) (lf 1135037413930598604) (lf 917539)) (node (lf 3691175955) (lf 55531042086981) (lf 17249034479) (lf 14362214486)) (node (lf 125906229502117) (lf 16040714439) (lf 3440961) (lf 125906229502117)) (node (lf 7449468967) (lf 17248755921) (lf 3359091) (lf 7449468967))) (node (node (lf 92918464454789) (lf 9224227824150620029082) (lf 1657386792662171728) (lf 16644374568)) (node (lf 188425) (lf 56630687883271) (lf 3252619) (lf 16912449643)) (node (lf 127005875314855) (lf 5839151123) (lf 3195211) (lf 127005875314855)) (node (lf 7583703081) (lf 130307766132933) (lf 1179683) (lf 7583703081))) (node (node (lf 13892968591) (lf 1135011022429913260) (lf 1728691) (lf 117659958689846)) (node (lf 10403111055) (lf 876621) (lf 3473689) (lf 10403111055)) (node (lf 101716168319113) (lf 118761551708356) (lf 3473751) (lf 101716168319113)) (node (lf 12282388627) (lf 128108608413863) (lf 12080873524) (lf 12282388627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x872373c2d70719 0x1ba6058813d04ea 0x872375c1f70475 0xe3a376c0b1026e) (w 0x11a41b946ef86ae 0x174c2b986f18952 0x16642cd84eb09da 0x13b621682b907ba)) (q (w 0x714083804d0689 0x17442cb46f38382 0x1bde05282068deb 0x176c2bc46f983da) (w 0x14c237ec5510df7 0x17442e746ff8bb6 0x1c0e23e84048e03 0x13ea382c4770989))) (q (q (w 0x11c41c747078df6 0x12d423b83808e13 0x1c360f682268e17 0xdd2387c4970969) (w 0x1c042d9471186ae 0x1c561e583f28e27 0x1c5e2bc85db0ad9 0x12e238cc5cb0abd)) (q (w 0x1c5c1bb471b892e 0x13cc2df84728e3b 0x1c7e2e385288b7f 0x1c862d285b90afd) (w 0x8fa391c6ff0a49 0xa4c11d47258526 0x1ca62e8856e8e4f 0x1cae27485270411)))) (q (q (q (w 0x12da396c5c70ae1 0x134438d472f892e 0x1cce2ed85cc8e63 0x82239ac1310331) (w 0x176c2d8473783da 0x16342b247398b42 0x15960c683030a42 0x12e239dc1fb042d)) (q (w 0x139c291473d84c2 0xd841c04523831a 0x1d0623783d88e7f 0x6623a1c2790971) (w 0x17442934745834a 0x191435080148e8f 0x15d42c7852c8d43 0x1d2e1bb82090e93))) (q (q (w 0x1d362cd85b90ae5 0x10223a7c3d906ee 0xa2c0cc440982be 0x1d462c785748517) (w 0x122a3a9c4cf0915 0x10ac25e47558492 0x1d662ed85a08eaf 0x11fc11e475b8b2a)) (q (w 0x1d7e23883768ebb 0xeca290c5210319 0x8a2078c36b01e2 0xdae29284f30a62) (w 0x81c279c71f0ba5 0x1d862e385d28e3f 0x144a3b1c4f30959 0x16aa3b2c5270ba2))))) (q (q (q (q (w 0x123a2d5c3030e32 0x171c2be47198496 0x1d9e2e385548afb 0x13723b4c4970989) (w 0x428f876b8b8a 0xfa40d784448edb 0x9dc0cc476f87ca 0x14562e3851484ef)) (q (w 0x158213bc27104ed 0x1dae18180010ed6 0x81239ac7350431 0x7dc10c477183da) (w 0x15bc2e885528ee7 0xece07683b28eeb 0x8923bbc43707cd 0x9ec0cc477983da))) (q (q (w 0x139c272427384e6 0x13960fd809684f7 0xf52273c4710449 0x165c1b9877b88da) (w 0x6622cbc4e90ade 0x86410b82890356 0x12023bec1f70dd6 0x1bec2e6477f83fa)) (q (w 0x1e0e2c785808f03 0x2ac39d47858a6e 0x1e1e09181708e77 0x1be23c4c1fd0331) (w 0x1e36296878b84d2 0x1a1a3c7c269040d 0xe323c8c681085a 0xe84244479386ae)))) (q (q (q (w 0x1e5e24f81988f2b 0x8a23ccc1df02e9 0x10cc255479b8f0a 0x15662c785588f3b) (w 0xbea281c4f10a05 0xae41b9479f80b6 0x1e8e39685d28f43 0x10ac15884a906f2)) (q (w 0xdd23d2c3e707d2 0x174c2ba84ad08d2 0x14a429684eb09de 0x137c26e800089df) (w 0x13ac2b8837489bb 0x12b410385d308e2 0x13ae13484df89de 0x12b2294c0eb0205))) (q (q (w 0x16c17c457184c2 0x1e9e15c866c8aeb 0x1a02275c0a509d5 0x1e2411d47a98572) (w 0x8523c4c11502c6 0x13c428d47ab83ee 0x14e627885388a37 0x1cda3d6c15b0331)) (q (w 0x13c42974737814a 0x1db63b6818c89e3 0x1dca3d7c13f0f55 0x13bc10347b1848a) (w 0x9a405284ef88d6 0x147c0c644eb89d6 0x1ece23383d48a3f 0x6622b0c5610605)))))) (q (q (q (q (q (w 0x1cd23dac27504de 0x1cd6214847904ae 0xbda2dbc5b90b6d 0x11e410d47b78572) (w 0x1eee24e83b28f73 0x1ef629385d109f9 0x1e1a3dfc6f50aa5 0x1bd4289478783be)) (q (w 0x1f0e01682168f83 0x8223e2c1ab042d 0x16e42ab47c7814a 0x1f2605285fe8aaf) (w 0x1eaa3e5c77506ed 0x3ac12f47cd848a 0x1f4602d85e28f9f 0xf9a3e9c2450dd5))) (q (q (w 0x1ca427e47d58872 0x136426b80008faf 0x136602d817289af 0x145a3ecc6fb0a49) (w 0x1c1c1c845178b72 0x1f763cd83908fb7 0x1f1a3efc2930999 0x10a43cb47e189e2)) (q (w 0x1f8e2b882168f2f 0x1f1e085810f0f8d 0xba23f2c497098d 0x1ef410447e78556) (w 0x1fae0f682288fd3 0xfa23f6c0990701 0x95c14047ef8596 0x9a425547f18366)))) (q (q (q (w 0x1fd609181728fe7 0x21a3fbc0e901f5 0x11ac25647f980da 0x13a429385cf040e) (w 0x149e05e810689d3 0x173e1b281ff0901 0x1fee05680e9012d 0x14423fec28d0999)) (q (w 0x14c629887ff8bb6 0x12a2400c0ed01f5 0x96c2404803885a 0x95413f425b84ba) (w 0x97624f87fc84ab 0xe42040c1c90101 0xa02116c22d0f0a 0xce41e247858356))) (q (q (w 0xba602782ab05d2 0x122238fc71f0955 0x1ff61ff82e90746 0xf9a402c2450915) (w 0x20261f488078646 0xdca405c2b1070d 0x203615c84b10f46 0x1ff2407c42b07cd)) (q (w 0x176c2ca47fd89a6 0x204e23783d69023 0x14bc2cc88158412 0x17642e985450b8e) (w 0x205e02d81748a5f 0x20661c8846d07e5 0x123240dc3a50919 0x1e4044481d8746))))) (q (q (q (q (w 0x20861e78406903f 0x1b407e4823881a 0x209e2298198904b 0x16623bac77505f9) (w 0x1d861ee84ab0ec2 0x1f0e0fb87c30f99 0xdd2414c367072d 0x1682415c6ef0e2e)) (q (w 0x10b41fa84ab0e66 0x1c841c847338796 0x168a1fcc3f9105b 0x13c11e482f8ba2) (w 0x46c10e4831809a 0x20d63df82f89067 0xfda41bc1ad01f9 0x1bf417c483988da))) (q (q (w 0x20f61e784049077 0x16d241fc3a3091d 0x1c5c1c848418b8e 0x1c461ab82d70e22) (w 0x11bc2c785a707ed 0x8b61c8822d0b02 0xf522c0c5c70b31 0x10ac25b45998e9a)) (q (w 0x16962dc85a48b4f 0xdda2b7c82f0add 0x16822e3c3570f4e 0x10b425545a18ffe) (w 0x20be22384c48fff 0x1d8615c842d0ec1 0x123a2cdc5b90b35 0x94c3c245b9881a)))) (q (q (q (w 0x15523c2c219042e 0x1e40e845559082 0x12e423c82169083 0xf72421c3770132) (w 0x85c08d84790b4e 0xb4420345a7843a 0x58c11c4845828e 0x20e641c8390908f)) (q (w 0x1afa419c0991065 0x20442bc484985ae 0xb5c15c839107b2 0x7043a245798796) (w 0x204602184068e8b 0xfaa13dc27b0001 0x1e4083484b8352 0xa2e148828a909b))) (q (q (w 0x862427c1950501 0x72c11c48518282 0x125c14884c710a7 0x1bac0e3823c898f) (w 0x1f1410c41c783ee 0x17ce0ef85f28f8b 0x1baa2a1c5450a85 0xf2c1fb48558516)) (q (w 0x71c3be485785ae 0x7dc26382768efb 0x104023808290b3 0x2c00180b890b7) (w 0x217e025823890bb 0xf9a415c3571055 0xa0c26441a98352 0x21862358491044e))))))) (q (q (q (q (q (q (w 0x1e5c0cc828d0991 0x219615c86ce90c7 0x219e01481ad0289 0x219a040c0470101) (w 0x109422c48678226 0xbae15582ea88b3 0xdb21e8c2af07a1 0xaa4166436d855a)) (q (w 0xb3e15482ce859b 0x5aa0b4c11502d1 0xaac176416b822a 0x10fe211843e85db) (w 0x1112221c4230885 0x108c22044458846 0x51608981448847 0x1fc20a1c1130285))) (q (q (w 0x44c3a244418966 0x55608681548e8b 0xb0a0abc10d02ad 0xa8c17042c38542) (w 0x4ae085812a85c3 0xf32227c41d089d 0x42c09643cd883e 0x4be085812e825b)) (q (w 0x206a3e1c2450f85 0x70c37947f189aa 0x138e27180008387 0x226dc4db0001) (w 0x13d4046400189c2 0x23627b808c89c3 0xc0a0c6c51d0319 0x157c18144f58aba)))) (q (q (q (w 0x14762b1830289ef 0xf32181c5670605 0x16441e6455d8b26 0x157e2e08472879b) (w 0x1382239c5c308e5 0x17442af44e18bb6 0x14062c785008abf 0x632046c5450119)) (q (w 0x172427a418d8b92 0x136e2e584da89eb 0x142227bc5cb09ed 0x171428645098b8a) (w 0x15162e285488a1b 0x1472000c5ad0001 0x1634282451d8b5a 0x138e2c684e28a0b))) (q (q (w 0x52185c30b0029 0xaa400a42ad855a 0x152631180148553 0x522b1c6990029) (w 0xaac00a429f853e 0xabe15780148557 0x52183c3070029 0x194400a430f861e)) (q (w 0x163634a80148acf 0x522c7c68f0029 0x1a7400a45918d4a 0x16b634980148b27) (w 0x522e0c67b0029 0x199c00a45c38d2e 0x17262f480148b8b 0xc4200ac6050029))))) (q (q (q (q (w 0x189c18840138026 0x2600483108b97 0x172a007c00f0621 0x4641e843118c7a) (w 0x1526084854887a3 0xa7a2b1c63b0ac5 0x464157429f8c4a 0x1576088855c855f)) (q (w 0x159a1e6c1110799 0x18cc2c645678c32 0x163e315858e8b1b 0x164a2c8c6490b21) (w 0x18bc2d645938c82 0x170631085c08b5b 0x17122e1c6370b85 0x17842e445c58c3a))) (q (q (w 0x562fd80148b93 0x20522e5c789047d 0x10ac1f545d18246 0x178609183dc8bb7) (w 0x17a609187410409 0x18160f881ef0ed9 0x8643e280250289 0x1d1c37a85e88c47)) (q (w 0x3c00986a08bd3 0x812313c6dd0012 0x174c27885811026 0x48c21684ab0bb2) (w 0x18f60af84068c6f 0x12e2328c539044d 0x19ee22186678366 0xe041c3832308ee)))) (q (q (q (w 0xa0410b468f8e16 0x127e23c849f0f8a 0x1a4e09c81fb0431 0x137234ac2d70cdd) (w 0xe3c1c9835f05b2 0x19ee33d84b48d2f 0x119c295859b07ad 0x10b40918637040a)) (q (w 0x85231bc63708d6 0x219c07e4699805a 0x1daa352c21d0d3b 0x81a379c35b06b2) (w 0x1d063a387290ebe 0x123226fc4ef09bd 0x125c26444ef8742 0xb40d781448ebf))) (q (q (w 0x12e423c8215042e 0x2fc26e476b897a 0x7e60fc87ce8f13 0x11823b6c1f30ed9) (w 0x5c240ac41b083a 0xeca434c10d0216 0x140c2de486b86ce 0xda4067809690db)) (q (w 0x7ee05580e903f6 0x2fc437c1f5044d 0x1ca404c8376817f 0x21ce238822690e3) (w 0x12e243ac44708c5 0x1d4083449b8936 0x600084f890ef 0x13e61918031059d)))))) (q (q (q (q (q (w 0x21e602d82b905f9 0x20a43dc14b0451 0x18c243ec07500da 0x21fe085811107ae) (w 0xf523c4c0c30f11 0x12ac36f4881885a 0xb3a441c41b0842 0x3f41c283250056)) (q (w 0x10842544885816a 0x222624a84ac910f 0x222e06780d50d41 0x87410d81f7049d) (w 0x223e00e83dc911b 0x1d7a420c28f1081 0x107c1eb48918526 0x221e20d88869127))) (q (q (w 0x2256086810b02e5 0xafe21a82bf0b2d 0x2252444c2631111 0x1ecc254489780b6) (w 0x2a244cc435062a 0xec1fb40018002 0xccc19b83f28153 0x2a601c80a89137)) (q (w 0xf5244ec46f044d 0x494447489f8796 0x86c23c84b8911f 0x228e21584b49143) (w 0x12aa449c41b1125 0xc415448a58f66 0x4c007858c914f 0x15c0bb48a98012)))) (q (q (q (w 0x1a7444648ab824a 0x229e08988a6915b 0x165a457c0d70481 0xf52458c3150632) (w 0x1bc2459c41b083e 0x16b218cc3150632 0x1af40098009001e 0x22d623a84cc8d7b)) (q (w 0xbe245bc35906e5 0x1f040b948b9857a 0x22f605783809177 0x9143d587c30289) (w 0x22fe15882f8828b 0xf62460c5390b51 0x42c08888950f82 0x231606b87269187))) (q (q (w 0x231e08b81130429 0x232605e82d10739 0x232e05a80b70029 0x3da466c6f507a9) (w 0xaaa467c21b10ce 0x2bc46548d1815e 0x100c0e581689197 0x109c1e848d3880e)) (q (w 0x109e34c821687a3 0x1da434cc1cd08b1 0x1bc07e48d58ebe 0x21d643a84ca91af) (w 0x51246cc079010d 0x211a0a2c24510b2 0x1ed410b4847851e 0x6bc3e648db816a))))) (q (q (q (q (w 0x125c42c8145096e 0xb820a2c245099e 0x10d41ea44b78a9e 0xc8c1674435856a) (w 0xa1c0a882248a9f 0x224010808691bb 0x237e0ac82388043 0x1012470c1a30255)) (q (w 0x238e20187fd8ffa 0x1232472c09306d9 0x134c24648e789aa 0x23ae1b6848091d3) (w 0x23b62bf85b708bd 0x1b9a020c0411021 0xb541f946e78df6 0xf3c1f242d58892))) (q (q (w 0x7344294811881a 0x7dc42f87d290a7 0x23be16b839290bf 0x122a478c04b02d5) (w 0xf2c44048f3881a 0x23d639083f69103 0x132c26488530f2d 0xae43a748f78516)) (q (w 0xe7c39f48f98796 0x1bec3ac88188e7f 0x23ee2cc83769033 0x21423d7c2750f5d) (w 0x34c11e48518162 0x1dee3bd837691fb 0x1db247fc3cb07ad 0x8ac11380bf02a2)))) (q (q (q (w 0x43408782248edb 0x24060638390844b 0x81a481c3cf0901 0x9a431b490583da) (w 0xdfc0178380920f 0xa8415182f89213 0x242c07083769217 0x155c2bd87290542)) (q (w 0xa8c15289010afe 0x243626983c29217 0x41a3a4c749040d 0x86a487c4cb039e) (w 0x6bc0a145718ae2 0xf8e1f18384835f 0xe0a488c283044d 0x244e1b082cb073e))) (q (q (w 0xf0a48ac4970e85 0x246626a8917874a 0x125c48dc2950991 0x13543a1491d89aa) (w 0x2486278859e923f 0x1d7a466c8cd0af5 0x166c1ec4923899e 0x111c1f949258a56)) (q (w 0x11ce3c18472924f 0x1222494c40d0911 0x1341cc492b89a6 0xe8c495492d872e) (w 0x24c606a839c925f 0x2402499c2cd07d1 0x24d617c86fd8dfa 0x8a239ec73d0409)))))))) (q (q (q (q (q (q (q (w 0xf7c2444937818e 0x13221efc70b070e 0x22234cc4c50d32 0x7b42af470b8386) (w 0x24ee0da84449273 0xdda49ec3cf07d1 0xcec26547498e92 0xdfc23b84b4927f)) (q (w 0x1e724a0c31d063e 0x6cc222479d84d6 0x2516486869e9287 0x14fa4a3c3671259) (w 0x242c348453f8ece 0x19e41d2868d0746 0x118a33cc69f128a 0x9a4258490b83be))) (q (q (w 0x25261348204928b 0xe5a3ebc7d701c5 0x6bc1f2494b85d6 0x61a0d7c47b07d2) (w 0xa4c120418782be 0x253e1a383c4929b 0x157a451c8a307a9 0x134438749518406)) (q (w 0x25560af823c92a7 0x1dca4abc1ad0285 0x8a24acc2430272 0x4c2c7495b8e12) (w 0x1abe357800f0012 0x3e20fcc28d03f1 0x5bc17c495d80de 0x12220b7c85705ae)))) (q (q (q (w 0xc40a1495f874a 0xfdc0df815492c3 0xf3c31e415587e6 0xd9405784e492c7) (w 0x31c384822692cb 0x662384c6fb0dfe 0x12e425a81b304a6 0xb4011818092cf)) (q (w 0x1816302820692d3 0x258a4b5c43b07d5 0x21ec0964963881e 0x147c27185090196) (w 0x68c25845098a42 0x73c1a1845892db 0x9b44b68204839f 0x21a24b6c7010e8e))) (q (q (w 0xb5c0ef83f70b42 0x43420686350c7e 0xae41ec496f8222 0x42c087894892e3) (w 0x15e61ab85789293 0x25a244ac5171129 0xae44614969834e 0x103430b863100b6)) (q (w 0x20b41fb48c38822 0xd5c461863505ae 0x207440d862d0c52 0x44408684d3100a) (w 0x17e240ec0bd048a 0x71c31c81090f6a 0x216a416c81d048a 0x6643a28549035a))))) (q (q (q (q (w 0x17e42ef82890156 0x85411e86390212 0x7dc41682170f86 0x20743e98245038e) (w 0x43416b83f68213 0x1f0443f42898222 0x18c40ef842d10d2 0x1526208840d0c2e)) (q (w 0x18c443f842d0c7d 0x44408589708bbf 0x190a3a2c6310c73 0x1d6414441098212) (w 0x20b60b1883c903b 0x1d7a41ec2890c69 0x862112c2250506 0x504166485b88fe))) (q (q (w 0x125c48f85f890d3 0x225429a45f98c86 0x4fc3ea489580b6 0x230e0b6824e8fab) (w 0x24ac2a4c5490c7d 0x25ce1d185f90c8e 0xfdc05e82d10735 0x43437f87590452)) (q (w 0x13624bac111021e 0x25cc31a89750a22 0x187c085810d0746 0x136612486170212) (w 0xe724b9c3230599 0x23a24bac4cd08ee 0x136626c89778746 0x25e6087810d126d)))) (q (q (q (w 0x136431681090c3e 0x15262a4883c92f7 0x152441ec4d30915 0x191c4bd85350b4a) (w 0x152626c862d0bf2 0x8a22fcc517112d 0x92430b80c7112a 0x187c087810d0a92)) (q (w 0x190c26c862d0212 0x136619f87e68213 0x1d1c4a44549880a 0x177a44ac1090c36) (w 0x252430d45df8826 0x144c44b49498212 0x190c1238617112a 0x25ec49b861e92f7))) (q (q (w 0x2254299810f021a 0x24dc1d2848e926f 0x185a49bc6430c52 0x18d42088897912e) (w 0x168c28989370512 0x18e244ac643112a 0x207431a46398eb6 0x1d6e2ef84110b2a)) (q (w 0x25e2247c247091d 0x186c08587370e46 0x1cde44a87238212 0x225c3ad82471079) (w 0x187c4a4852b0a2e 0x1d5a39bc6430e6e 0x6d4221475784c2 0x18e41444443864e)))))) (q (q (q (q (q (w 0x104420986350c62 0x14aa144c2470916 0x185c3e385f98bf2 0x190c391861f0512) (w 0x186a144c1090c36 0x191a31cc1090f8e 0x190c144873709aa 0x1c8e26a895e8513)) (q (w 0x1cdc32382890c52 0x14cc3a3873c8eb7 0x1f1e23b83848e7b 0x10ac13080990976) (w 0x264405481d8562 0x1cae39585129017 0x248a44ac96f0eb5 0x26439548978526))) (q (q (w 0x43431f868f0f0e 0x186c318810b021e 0x225426a83a50212 0xa2431487370c8e) (w 0x21fc40e83d88c7f 0x13c437a8209040a 0x18d442b85a90b46 0x43420984110c62)) (q (w 0x186c088810b021e 0x191c14486290212 0x185a086c75b0e6e 0x436321810d0c7e) (w 0x18b41d083610fd9 0x42c0878209021a 0x4462fc81090c36 0x43431684d30f29)))) (q (q (q (w 0x252449085de8513 0x16a626786470743 0x191c11284970e79 0x13bc123861f0742) (w 0x18b4085810f0b52 0x44430b8289021a 0x1d12084c1090c36 0x42e08486290826)) (q (w 0x42c086892f0c59 0x14ac2cd85f90c2e 0x42431c86288217 0xf32084c6430216) (w 0xa9c2ae410b854e 0x43e193893a821b 0x127a088c24510bd 0xedc15f4225892e))) (q (q (w 0x18c00180648513 0x79c0c781e880c7 0x79e1b288bc80cb 0x22c20f4c4cf0e35) (w 0xc5c44c42a7862e 0xc661db8318857f 0x12f4450847707c5 0xc9e05a82790972)) (q (w 0x12f423b84f90709 0x2d413c87431142 0xf364a883768743 0xdca1f1c44301f9) (w 0x13443b444438eea 0x13be123848a893f 0x215a27cc4990e85 0xc8c25e455d8ade))))) (q (q (q (q (w 0x16a6122848c8adf 0x177e37f86fb12b5 0xb5c07187071201 0xe422fcc0c700b6) (w 0x185e16b835f0182 0x1c4230dc9250411 0xb5c1f9461f818e 0x38a314c3cb07e7)) (q (w 0x1b24454462d818e 0x18d624b84808c63 0x18e627b858b0779 0xf5231fc2d70721) (w 0x10be23682b5085e 0x8a2321c0b711a1 0x1332323c0c903ea 0x109441346c988a6))) (q (q (w 0x1da239bc40b0e57 0x6fc231473d899e 0xe7c1bf41bb8376 0x1bde0f786f68e8b) (w 0x1d6e1a8834f0011 0x12d23b4c4d11121 0xe123bac67b0872 0x42426b478788f6)) (q (w 0x136e08484da89af 0x9ea379c1090de5 0x42426e427b8212 0x138e08484e289bb) (w 0x148a290c1090a41 0x42428f45238212 0x636084818c8a3f 0x159234bc1090d2d)))) (q (q (q (w 0x42400045658212 0x1e2608487888003 0x18123b6c1090ed9 0x42428446058212) (w 0x1426209848e8213 0x1e5620884130d89 0x1fb6271850f02ad 0x101240ec7030479)) (q (w 0x209e1e7815f081e 0x217e35b81230ca9 0xc0a43fc3a311cd 0x11bc1fa489184f6) (w 0x8221fac7590452 0x940c142098246 0x11e425a41898312 0x6d40d980fc912b))) (q (q (w 0x1eb608a87ac836b 0xee241ac83507a9 0x1eaa27ac4f50b0a 0xa2c26648998486) (w 0x22c615988909153 0x89a45ec0b70709 0x102a468c1ed018e 0x10c3f348e7828e)) (q (w 0x249609181769243 0x38a498c2e71261 0x10cc2b24937814a 0x24ee23783f28867) (w 0x23c611c88f10475 0xb322efc0c70bbd 0x10b42304949805e 0xf9c4b083e492b7))))))) (q (q (q (q (q (q (w 0x25be064838e92c3 0x205a4bcc2610435 0x21cc480497b8a36 0x25f61d187e690e7) (w 0x8e23a2c3610e89 0x89a4bfc24303ee 0x134c2624981852e 0x20e2212c4250852)) (q (w 0x12a2214c2df0196 0x132241cc493076a 0x116c31449838526 0x16c0bb49858f6e) (w 0x16be29185ae930f 0x23ea225c44b0ac9 0x262605282b906ae 0x262e0aa84e30a1d))) (q (q (w 0xfca4c6c0a50e81 0x1efc17b43f38e72 0x1e8c3d047bf87aa 0x15543cf47a38952) (w 0x26460918204931f 0xdda4c9c04905d5 0x23841ea49958572 0x7bc10248e187b2)) (q (w 0x29415c874083df 0xae41da88b68e83 0x47c0ec8176916f 0x7fc06687fa83b3) (w 0xb041ec47fb86ca 0x16c17e4997824a 0x147c0a584dc85fb 0x266e0ef84649333)))) (q (q (q (w 0x24024cec1df0539 0xeac254499f85ae 0x31413d49a18926 0x99425549a38182) (w 0x1343f349a5892a 0x9ac0ee829c934f 0x14742c483ba9353 0x109621286dc8777)) (q (w 0x10a228ec0cb09b9 0x314071442982a6 0xcbc231458980a2 0x13443af46dd866e) (w 0x11c0e4816a9357 0x11e4a68293020e 0x245630689150dad 0x22b24d6c3571329))) (q (q (w 0x22dc18148ad84f2 0x26ba4d8c2d3135f 0x26ce16c89af84f6 0x5d24dac7291329) (w 0x52c028822b0532 0x26de24a84aa80a3 0x38a4dcc31705f9 0xd5c1bb839105e2)) (q (w 0x26f63b486769377 0x1f924dfc2d30605 0x1a923f2c453052a 0x7cc29049c184ea) (w 0x271613189b69387 0x224615d82d31121 0x117a4e3c167080d 0x5da4e4c32d066a))))) (q (q (q (q (w 0x26bc086419f833e 0x1da434049af84f6 0x76c0ea851e9397 0xedc1da856083ab) (w 0x7be13281ee939b 0x1a1c21c828b0ebd 0x109424b84b50c82 0xb6444849cf89a2)) (q (w 0xa44ab48918566 0x45c08a823892af 0xb6402a82f893a3 0x274e229849e80ab) (w 0x50a437c0c910dd 0xcbc17b49d58872 0x666212819893af 0x1df22e5c4250b95))) (q (q (w 0x1094139477d884a 0x1ed621287b484e7 0xa2a3b7c4250edd 0x109413b428b884a) (w 0x218e212886284ef 0x215242cc42510b1 0x10940044855884a 0x3e212800e8013)) (q (w 0x236a009c4250025 0x10940a248db884a 0x23de21288f6828b 0x1d6a4b3c42512cd) (w 0x1094454475b884a 0x109621287ac9153 0x4ba2dfc1f30b7d 0x12542df412f8346)))) (q (q (q (w 0x1eb600485c48b7f 0x11924ecc2870a41 0xae445949db85e6 0x27760ef86e29167) (w 0x277e00480130b81 0x275a4f0c0130b21 0x1c5c31f49d78666 0x38444882fa93c7)) (q (w 0x1eb24f2c2a1013a 0x8623d6c013001e 0x159a4f3c1170226 0x6624f4c0090026) (w 0x2a40aa49eb852a 0x556207893c8153 0x24f6004800f13c1 0x278606582d90721))) (q (q (w 0x41a4f6c3cb07b1 0x243a4f7c4cb039e 0xc7c1e2490f852a 0x1b224f8c4b50cf6) (w 0x111c26546c9852a 0x243e487886293e7 0xf7238dc2730e35 0x1ebc4e043dd885a)) (q (w 0x27d605e87269383 0x27de1d583b70c71 0x1c6a4fcc0790105 0x57c0e7471b89a2) (w 0x27ee3928107099a 0x2262096c5070259 0x3c00a49fd8262 0x13224ffc0090026)))))) (q (q (q (q (q (w 0xa543da4a0188f2 0x99c09382049407 0x281601f818084cf 0x277a4f4c00f13d1) (w 0x1b9c2ca49df801e 0x6f60de81568dcf 0x281e08280450205 0x22c2504c25f0331)) (q (w 0x28c13d48b18576 0xa844584a0b813a 0x283618b82f68543 0x283e14585290331) (w 0x1912508c4dd1399 0x284e089861d0f62 0x1f143da828b11bd 0x1a8246fc1f7042e))) (q (q (w 0x215a50ac0d3019a 0x101a50bc63f0e42 0x286620885498a92 0xfe250dc55305f1) (w 0x2f40a3866f0d2a 0x20f439382390822 0x13242658479088e 0x237c33a84d30526)) (q (w 0x1c8431f43f99426 0x1c8633786950e2a 0x10b41e588cd0c7d 0x19bc33687a7119b) (w 0x20f420884130ce6 0x287633a8357017a 0xfe250fc4131079 0x284c46f43f986ae)))) (q (q (q (w 0x56414882389443 0x24c1564a238f6a 0x57c512c3d10902 0x215414581110472) (w 0x1ec43e28137044a 0x7dc4ac88df0c26 0x2641fc48df8132 0x26450988df0f92)) (q (w 0xa2c3da89fc87f3 0x57450a823f051e 0x288405580b10d42 0x288a46fc6130c8a) (w 0x5643cb49fd83ee 0xabc15682390902 0x1f3409880d30516 0x2c405581f713fa))) (q (q (w 0x27f414989d093fb 0x1f34098885493fb 0x71c11e81150f6a 0x237c0fb8a2113fa) (w 0x57c39a8a2490ab 0x25a4145473582b2 0xa2c11c4969846e 0x256439a81f70f8a)) (q (w 0x1ec409b81f7042e 0x1cd414581108e6b 0x1cd60fb8a130f8a 0x25a604789690171) (w 0x25a43e681310515 0x182a4b4c1f70472 0xd5c3068a17143e 0x25a40af8147017a))))) (q (q (q (q (w 0xdbc46f88550e6a 0x25a400380b892d3 0x237c1b78735011e 0xa4c3e9473590aa) (w 0x41239ac8df0e6a 0x225c33b4855839e 0x1c9439a8675143a 0x19b42ae85c691bf)) (q (w 0x57c3378675143e 0x1cd41fc88df028e 0x1576208848a87f3 0x90e12382430ce9) (w 0xfc06c43f987f2 0x237e4f08a0a8e6b 0x25a61a783510c4d 0x1e408283c101da))) (q (q (w 0x27f632287b5052a 0x156437789d70c71 0x16741db83b50df6 0xae41ee84ed0b2a) (w 0x24040e989da942f 0x1bec2db818101c6 0x15cc025803f0a06 0xddc06c85770ada)) (q (w 0x46c10e8099011e 0x10b42fa89fd142e 0xd5c1b783a70dc2 0x2f41c486890cf2) (w 0x1e5c0fc49db8572 0xfe44ed41f98332 0x3be077819893b7 0x41c1ea82831139)))) (q (q (q (w 0x15cc03a85390b36 0x2ac1bb86a10aee 0x27f4376821d0132 0x10b450b85f50236) (w 0xe9c15c83570dc2 0x2276063836f0712 0x240250bc5b70afd 0xccc197833711da)) (q (w 0x276c44e432f8c72 0x22761fc86890cf2 0x184a476c8f51201 0x9e4398489d913a) (w 0x27c24edc6e511eb 0x184a4f8c49709a2 0x278c3d049db93b6 0x22744ed49e386ae))) (q (q (w 0x41c39a8180913b 0x13340e781cb038a 0x1a4c10c84790d92 0x1a820e5c2950272) (w 0x2ac05880f5140e 0x19143da82950396 0x1e0c4dd40f58712 0x14dc39485010397)) (q (w 0xfbc0ab46938a66 0x147c195850d08b2 0x14360fc819b0aca 0x1f40e28a05020d) (w 0xa1c0a384cd0a1a 0x89c1148283050a 0x11e435080350d26 0x1bb404c80ab03d6))))))))) (q (q (q (q (q (q (q (q (w 0x184c07a821d042a 0x19e40b683b7076a 0x1b3409c86450d12 0x3d607a8612838b) (w 0x1b7424984310c71 0xa6414b84ad0962 0x1d4411385b70bae 0x20ac1ba86930ae6)) (q (w 0x87410a809903d6 0xd5c0e286e101ea 0x1b3409c86890cf2 0x22741fc8689018e) (w 0x71602e887c81eb 0x184a286c693044d 0x3d44ed46ed91ea 0x1cd63d9880281eb))) (q (q (w 0x1ece208845311c5 0x1cd20fcc7b503f1 0x15cc3a8859b0bae 0xf9a39ac7a1085a) (w 0xbda401c3e912e6 0x18a41ea887d88b6 0x169c3a68842913b 0x1d3622384048b4f)) (q (w 0x1d4431f80dd06ed 0x20d42ca859d0df6 0x1a0c1e582d707aa 0x1ea441e84110f22) (w 0x183206ec3570d16 0x2442421c4c91406 0x24042c184c90a72 0x210c16b8357018e)))) (q (q (q (w 0x87410c81eb08f2 0x11bc4c0484393ce 0x10b406383d5114a 0x166c2eb899f0da6) (w 0x15cc3a885390df6 0x2641bb85770ada 0x210e15c83571086 0x1bd42ab85a51139)) (q (w 0xb5c31f857b0afe 0x1b5c37180c70796 0x134c1ab82b91086 0x104441e484381ba) (w 0x18c2421c843113b 0xd3c1a88699093a 0x20f420885ef078a 0x3d41fc884309a6))) (q (q (w 0x244650583029087 0x24041bb8a0b1361 0xedc37d875113c2 0xf7427685950b3a) (w 0xd5c06385790da6 0xfe433c889d0572 0x6ec0ab44ed81ea 0x15dc23786509303)) (q (w 0x15e444e86d68ca3 0xfe406e84ed018e 0x376421811b01ea 0xed41a480531221) (w 0xdcc17b82f9076e 0x26a40a9876c89db 0x1f8a116c0c7045a 0xa0c264886108f2))))) (q (q (q (q (w 0x28c2768371045a 0x14e42a182d70132 0x15ec38087290b06 0x31c31f857f0aae) (w 0xa6443a476d86ae 0xaec17a822d0506 0x16dc3b6837701c6 0x150c29c85030e52)) (q (w 0x18fc2c1857b0afe 0x134c41e879505ae 0x1a0436786cb018e 0xfe433c835701ba) (w 0x9e42d340dd81ea 0x26122d3c0990c02 0x15b42b987590aae 0x1a1c2d388fb06ee))) (q (q (w 0x157434183cb05ae 0x169e15c835709aa 0x13542ae84a31229 0x10ac44a82188edb) (w 0x1bd41bb83d50132 0x15e42bd811b0e52 0xf2c16b80c71202 0x3d41ab84d50eda)) (q (w 0x3d41fc85a70572 0x247c30545a781ba 0x3d406e85a7092e 0xf9c017897281bb) (w 0x287c06e45a787d2 0x78c0e240dd81ea 0x716218843281eb 0x104433988cd0cdd)))) (q (q (q (w 0xfe433180c7107a 0x19d433b866d0f4e 0x19d2219c35701ba 0x10ce06e8433143e) (w 0x19ca2ccc59906e5 0x1c8417b83d508b6 0xd5c33687a70796 0x122a390c6950cde)) (q (w 0x1bd42ab87210826 0x31c480857b0afe 0xd5c26a855d0d2a 0x19d421983f90cc6) (w 0x6ec3f640dd81ba 0xd3c07686268377 0xf0407d80fd0642 0x26438e432193fa))) (q (q (w 0x17d419783210dde 0xe241b783a70572 0x10b430980c706ae 0x1cd2190c3b5076e) (w 0xc841ab84338572 0x9241fc86890cf2 0xcc4230432181ba 0xc844ed433188ca)) (q (w 0x37412486cd0dc2 0x1e8438b89e08643 0x19441ec471786ae 0x1bf44eb465186e6) (w 0xd5c31c872185a6 0xdc41da83b70edb 0x1b5420783ec8f2b 0x150c197822d0856)))))) (q (q (q (q (q (w 0xaec44889010b06 0xedc1ab876d0562 0x1a4c05f86e1076a 0x4e406386790f2a) (w 0x1b721f6c2490d12 0x1b842bf85b70532 0xfb431c83331202 0x924344867906ae)) (q (w 0x1fb21f6c3b5076e 0x1ed416b82d90372 0x28c1b8821b09da 0x6ea3cac3570132) (w 0xbc417a8037045a 0x1e54071837700b2 0x8ac05f822703d6 0x284201bc0c706ae))) (q (q (w 0xdc427682d905a6 0x13b61ab809d0146 0x189c1f5847b0f75 0x11941a783510856) (w 0xddc14c82b10bea 0xdc1e0834709da 0xd5c1c4836f074e 0x14e42a186130c8a)) (q (w 0x15ec39485830a06 0x1bbc2bf85b70aae 0x5b41f686e1018e 0x92434481390cf2) (w 0xfb637d88de806f 0x1eec197847b0bb5 0xac415986270752 0x17d4221834f06a2)))) (q (q (q (w 0xf041a3835701c2 0x13b637081390753 0x13b22edc2750435 0xf3c3d244ed8492) (w 0x89c36a846b081e 0x31c27686930e22 0xe241d386130272 0x1b82276c36f0492)) (q (w 0xe241d386790752 0xea6344861306de 0x103c1e7880f0961 0x1d4414b86d50bae) (w 0x13b41d483750e22 0x1a24063867906ae 0xea601b81390492 0x13b60f5846b0ae1))) (q (q (w 0x124c4f283490389 0xa1c14b84ad0962 0x222437084ed044e 0x1ca4380855706e6) (w 0x15ec2bf80990a72 0xea4377882b0b06 0x4e4063867906ae 0xde01b82490d12)) (q (w 0x276a1d4c4570999 0xfe41248321006e 0xb6441d403781ba 0xb4c49a40dd93c2) (w 0xd5c06e8a0b0606 0xdc41da83b701c2 0xfe4331867901bb 0x1645084321806e))))) (q (q (q (q (w 0x2fc07189e10e42 0x14e428186fb0e12 0xae42e385770ada 0xc8433680c706ae) (w 0xdc1fc86630cf2 0x55c0c5812a8643 0x142c287822b0ca2 0x15cc27185390b36)) (q (w 0x278c3d087170aee 0x28c0abc3570572 0x5b40638679013a 0x62e01b83f90cc6) (w 0x2fc071805902ad 0xdd42bb85390a06 0x19e41ab83210316 0xfe4331816d018e))) (q (q (w 0x19da0abc0370cda 0x55e01b815713e2 0xcbc22f8a170ddd 0xf141a38673085a) (w 0x31c1ab83b7076a 0x62e223867509a6 0xd5c15c87350ce5 0x248c26586770316)) (q (w 0x19b40ab828309a6 0x19d41fc86630cf2 0x6ec3394157806e 0x14c17a88b11136) (w 0x140c2d285b701c6 0x224448085830afe 0x31c1ab876d0576 0x143c11689808317)))) (q (q (q (w 0xbc417a84e30ce6 0x38c1bb805900a6 0x14ec27d856d0b62 0x89c237818b0e12) (w 0x37434980bf0456 0xed41db80c706ae 0x62e166876e81bb 0x6ee2f283510eb6)) (q (w 0x13241e28475093a 0x128c06e828309a6 0x9ca06ec67506de 0x1cc4491873d039a) (w 0xbc630e87c9045b 0x248c39e81cd12cd 0x135430e82f5892e 0x104c06e83218cee))) (q (q (w 0xfe433c866302ae 0x37601b867502da 0x51c16888230d29 0x14e437d822b1202) (w 0xcbe06385770ada 0x1dbc23a83cf0d31 0xdc62698351069e 0xac426983c50bca)) (q (w 0xd5c19784a306e6 0x73438d44ed8826 0x13b433b875f093e 0x19d4269861d0f92) (w 0x19d41ab832f06ea 0x55c01b83f90cc6 0x6ec1e240dd81ba 0x104c24e847506de))))))) (q (q (q (q (q (q (w 0x134c264849702ae 0xdc33a80dd0506 0x376228849e806f 0x89a0abc2b90b31) (w 0x15fc29c85a51276 0xf320ddc63f0b06 0x18fc2bc857b0e52 0xcbe1e582b906ae)) (q (w 0x157c1bb820307b1 0x26ba101c7290dea 0xf544e482d9013e 0x16042db839106ee) (w 0x174c2ea86fb0e5a 0x1ffc19781290b9a 0x20341db82b90ec2 0x26ca1e6c357085a))) (q (q (w 0x1d442d983911392 0x16542ce86f50df6 0x23ec1ea809f014e 0x20341db83cd08ce) (w 0x9a421683570572 0x27da04fc0370d3e 0x16dc1c886ef1392 0x81c292852b0df6)) (q (w 0x1a240f589f4814f 0x13c405280c7040e 0x27ea1e6c2690bb2 0x124406386890526) (w 0x27c05e83cd0fe6 0x27e370842d006e 0xe4437789c90c71 0x17342ea86fb0b6e)))) (q (q (q (w 0x11ac05343cd86ae 0x9a41ab83cd0fe6 0x13ac1da83b7014a 0x113423040a7806e) (w 0x18144d181d70606 0x13c42db8129024e 0x3142ec85d50a5e 0x7740eb851e879b)) (q (w 0xb042db846109ba 0x133447d852b088e 0x11ac2488467040e 0xa4c1e687f3136e) (w 0xed405380c1018a 0x93405284eb076e 0x9a434f820106ae 0x1b8404f842d006e))) (q (q (w 0x27e26986e50d9a 0x11bc0f882d51161 0x1694071820700a6 0x15fc28184f1131a) (w 0x1b5431f85830af6 0x29e052869f06ae 0x209c02684510fcd 0xe2405e80a712c6)) (q (w 0x41c0e784cc814f 0x11e4040894c83af 0xcf431384cd06a2 0x41c1e080ed039e) (w 0x6120eec2930206 0x7f40cc81350352 0x114422982411242 0x103c0af88270982))))) (q (q (q (q (w 0x29c0ee8963079e 0xe241b783a70dc2 0xed41348645013e 0x1b9401b84eb0c26) (w 0x1bbc1698638813f 0xed429286fb0722 0xd5c26f8207076e 0x9a40f680a5018e)) (q (w 0x29e34480370d3e 0x1bec28087511375 0x61637c85250a5a 0x27e372809f014d) (w 0x612053c15f1431 0x6a60528185818e 0x1c0a04fc4d3013d 0x57c4aa823f0982))) (q (q (w 0x8a20f8c41103bb 0xed42b242c1828e 0xa3429443cd876e 0xfe61a885f487b3) (w 0x902226c3a70785 0xa4c34444df851e 0xe241b7844c89db 0x29a294c09f089b)) (q (w 0x9a40c240a781a6 0x14be20984ee830b 0xae447d846f0e91 0x157422c4571885a) (w 0xf1423c88530676 0x91c14984c90996 0x1a1a2ccc09f0a52 0x2941ab85710352)))) (q (q (q (w 0x3e22b8c03704d2 0xac3ad802f01da 0x179c1b88351059a 0x1a042098601078a) (w 0x14a404f836f0352 0x16642b8803704d2 0x1576123855c8ae3 0xb5c314887d11f5)) (q (w 0x155c2ae86d70796 0xddc2b685730eb2 0xd5c29786cf10ca 0x1a4c14b88d08b33) (w 0x1a2c06381a98352 0x2942b886e30b32 0x27e294809f006e 0x26d427e452989a2))) (q (q (w 0x166614289d88ae3 0x9ca302c26101f9 0x125c32284b91236 0x19de21c872e8ca3) (w 0x1b2a226c5290899 0xa6c23246958a5e 0x124437a88a28537 0xd5c31f832f0af6)) (q (w 0x228a197c3cb0572 0x80e37a82030922 0x168c3db845b0e29 0xf2c47d82030aa6) (w 0x274c4b3445b8572 0x1a0c24b86e38ebe 0x1c263b487038c42 0x138c2d1850f0151)))))) (q (q (q (q (q (w 0x4a410180c1018a 0x23e415c83cb065e 0x2a616b80a506ae 0x2a434a89cf0d01) (w 0x1802054c16d0d36 0x4a6310891d0e36 0x2a422d89cb0a5e 0x2941ab870905ae)) (q (w 0xdc04f844d0a52 0x2a613984b8813f 0x27c06380a50351 0x1e6c1c7409f806e) (w 0x48c15c874a8353 0x52c16c87dc8407 0x116e26c88d2865f 0x80e101846f0e9d))) (q (q (w 0x14a616881471045 0x14be09182b90405 0x31c02d87d70b8d 0x198a2e3c3d30cc6) (w 0x174234ac66f0bf2 0x218a2e8c20b0eae 0xa5413b86778cee 0x219c3dc47098ebe)) (q (w 0x1c5e3e781988e23 0x662390c7bd01c5 0x27541f4407d80fa 0x12c203472d87ca) (w 0x1cd622984048e5f 0x1c5e12081630e2d 0x1cd23a4c9390ce1 0x1c5a212c199084a)))) (q (q (q (w 0x1cc31347178516 0x1ce07d80fd01da 0x23aa39ac28d13d5 0x1d2e00881170232) (w 0x172a3abc4151255 0x10dc25a45cb8516 0x1db616888d28ec3 0x92a3cac00308b5)) (q (w 0xc7c33d479b8ed2 0x182c319822c8cf7 0x6ba297c3570a5e 0x45c0038903059a) (w 0x125c3b0871b081a 0x10341e788e308a6 0x10343cd848a835f 0x259a297c0a50a5e))) (q (q (w 0x9cc33b47618c66 0xc343a5871a8cef 0x1cf44918699039a 0x1c6e24b838906de) (w 0x1cc43ba825304f9 0x248c34c8305092e 0x9f629784970e36 0x9f42fe86190459)) (q (w 0x12d633d84b484fb 0x9cc0cc843d0979 0x10f60b184de84e7 0x107c40a83f30da1) (w 0xeb407343f3883a 0x9f626a827c81cf 0xeb625189bd0b8d 0x137e25189bd0d29))))) (q (q (q (q (w 0xeb433681af0bfd 0x192c1ab836f09be 0x9f4178827d099e 0x9f64c7890a835f) (w 0x112a178c4531059 0x47410243ad8892 0x137e22887048897 0x6bc30984d10ca1)) (q (w 0x2541d7836c8a5f 0x7f43bf825f012b 0xcbe065832e84bf 0x7c21d7c2a50de5) (w 0x279c3be41f1848e 0x71620d81c48b8f 0xe821d6c41d0759 0x59c47e4327864e))) (q (q (w 0x9e446381448743 0x10343a945ff848a 0x17fe12285ff0ca3 0x4400380b91425) (w 0x17fc100836f028a 0x5160d782450ca2 0x19042ffc2770971 0x17fa328c4cf092e)) (q (w 0x188626784970c42 0x140c316c05b0c59 0x1c0a33dc3770aee 0x26543b04695899e) (w 0x13f4394875f13a6 0x133c24b83570c5a 0x205a34ac3ef0d2a 0x1bec28b89010a52)))) (q (q (q (w 0x77c31684fb09fe 0x238c22986510c42 0xd5c34a840d079e 0x125c48f85fc8c43) (w 0x6bc0a286210ca3 0x131c14988f0828b 0x6bc0fb8245099e 0x133c17a44c7828a)) (q (w 0x128c2fc891485eb 0x194409484cf06ae 0x4a60d78145098e 0xeea0a2c2790ed5) (w 0x25ec2ad43bb8756 0x17e63388036898f 0x27c31d822d0c1d 0x189a094c129045b))) (q (q (w 0x11e4120462188ae 0x1b6c226852e8ca3 0x213450746958252 0x23041fb46f38516) (w 0x16be2d7844e8e07 0x4a609486ed0d29 0x31c476846f0fb9 0xea614a83a88d2b)) (q (w 0xf3c206845111c5 0x135448e85fe8ddb 0x125c48f85fb092e 0x1c4425d41af835e) (w 0xf8e13c83e301fa 0x184c29781290132 0x285408344bb835e 0x189c127828b00fe)))))))) (q (q (q (q (q (q (q (w 0x11e40a08437042e 0x1d0c27c88a1097a 0x19dc33a818f04f2 0x4a404c8613014a) (w 0x134425d81af0c8a 0x4a20d7c22d0253 0x4a60d786db089a 0x6be13b849b0331)) (q (w 0x3c0098009055d 0x1d1c37a85d0845b 0x5dc289824f8246 0x48c35984d500b6) (w 0x197c3918652889b 0x12ee26a83c28937 0x1fc227cc513130d 0x1a2433e852f8496))) (q (q (w 0x22fa2e8c1290ed2 0xd3c1e045fb85a2 0x1c1601683868bff 0x199e24b86670e1d) (w 0x1c4608b81150479 0x172a38dc1630331 0x2cc07e45cb8e22 0x1d6c042471180ce)) (q (w 0x41a07fc0ed01fe 0x674232473180f6 0x7040cc419d8346 0x19f420887228347) (w 0x174409487690d12 0xabc155863c8383 0xa2c09981868ba3 0x34c06685d10466)))) (q (q (q (w 0x3fe03380fe8267 0x1a5c1ae842f0ac1 0x13443714187871e 0x7f4120442f892e) (w 0x2b43fb45d18516 0x1cf620789f08dc7 0x10ba3a1c645085d 0x1cf43a187230c56)) (q (w 0x113435447238252 0x194c358840d03be 0x1d0c26a87f10916 0x1c8c0e0821f0496) (w 0x87c297444d8252 0x113409486690cea 0x92a0e0c1c10e46 0x1d6c167444d8822))) (q (q (w 0x4c154435386a6 0xb2c1628311001e 0xa8c152838c8623 0x48c08e8108854b) (w 0x10440f884ee8213 0xe94494868e83e3 0x14be04c838d89aa 0x87c33c81ed0211)) (q (w 0x70429787428213 0x18ac3f280a88383 0x70430384cf092e 0x212054c7430252) (w 0xd7c4b74027804e 0x133e03a80848383 0x2642297c0cb10f5 0x202c10547239026))))) (q (q (q (q (w 0xb3c1bf45e98bd2 0x1d0e1b183808e7b 0x259a3a5c3630901 0x16843fa4753852a) (w 0x11b438145a190ae 0x101a381c7dd0452 0x11c438142c18582 0x11dc1bf46958d2a)) (q (w 0x1cf6484873c8e07 0xb5c34ac0c70d29 0xa0c4f9475f829a 0x1fa431647619032) (w 0x1cf623b873c8ed7 0x12f425c854f0e05 0x261a2a7c211016e 0x250439e45f38be6))) (q (q (w 0xe941ef44b5896a 0x984215872287bf 0x125c09184b90e1e 0x1c3e16b85748e07) (w 0x1c52391c8c70c39 0x22b216ec44905ba 0x135c2a34715816a 0x61e16981868e7b)) (q (w 0xb0a064c0c90a39 0x6617d82f70032 0xe2e168838b0581 0x1476050809b04f5) (w 0x1dd618f831d07c9 0x9021b1c3630f75 0x16445c477d81a6 0xb5c30b898a8eff)))) (q (q (q (w 0xadc02c82f88f37 0xef431c858b09b6 0xe4c1ae841d066e 0x10a448086791032) (w 0xb5c3ac821f018e 0xe4a15bc6fb0c2e 0x59c3be4187830e 0x10a60af897e866f)) (q (w 0x1df60a082cb07d5 0x1e6e37d87590f35 0x144c3a386f50e05 0x1b8409181df02ee) (w 0x126c4af805b0d9a 0x126e20a84d10252 0x126e24d89190ce9 0xc9e24d83270c25))) (q (q (w 0xe943f8854f0d1d 0xc9e268849b064e 0x2a224dc2010151 0xe943f8838d0a9e) (w 0x184a1c6c32709aa 0xe3419380a90e2a 0xe36206892a864f 0xae430d84710e9d)) (q (w 0x35c1cc454f8246 0x7a642c81e88733 0xeb230dc1491331 0x169447f8629024e) (w 0xe442bd857f0dea 0x12ac4db84690926 0x165421a82d7085a 0x1e2411446298b9a)))))) (q (q (q (q (q (w 0x7b404d80a10c36 0x100c02781688e07 0x1d440e5404f880a 0x134446a41698a02) (w 0x45c08c84808397 0x1d3e15c889e8e2b 0xf3c20581150e35 0x1af409486ae8e37)) (q (w 0xbb61ca82ec8d5f 0x1e2622882e30805 0x1e960a982df0d29 0x1ee60fb8a150481) (w 0x1ef61e7840d0805 0x1b9e1ab86e70e9d 0x1cfa225c26d0895 0x4a433e473f816a))) (q (q (w 0x241c35847cf8cfe 0x1f8e20683e88faf 0x71624a84930389 0x18a23f2c2690539) (w 0x9a440c86298796 0x1da426586b5088e 0xb5c269868d0526 0x1ccc13087aa8fd3)) (q (w 0x1244223814702f6 0xa4c26484cb0472 0x7a420a86b503ee 0x1fa43348245100a) (w 0xfbc26986a90c56 0x7a6417881882f7 0x1ac2399c4d31305 0x16c2d0417b82f6)))) (q (q (q (w 0x19a411d82470ca6 0x19443e98479028e 0x5ec05e82930992 0x1ad20bdc4d30d52) (w 0x8ee10080a90fae 0x7dc11c83fd0995 0xa4c2698805048a 0x194c11d866907fb)) (q (w 0x134c0bd86ab0aba 0x11b44ca417b8d52 0x464203423b8a9e 0xd441e0455d822a) (w 0x45400685488b43 0xc6c50647d38232 0xd041a189748faf 0xce41754343820e))) (q (q (w 0x46408988088fd3 0x1fc61f384450fdb 0x9242e0875f0acd 0x340038011048a) (w 0x44c0c887f08fef 0x29411d47f18232 0xacc21886f08477 0x1f663ec89008567)) (q (w 0xf1a404c3a31219 0xe8c1e144b5896a 0x1ffc389895a901b 0x21c410c471383be) (w 0x241c230861d0b66 0x163432482b9085a 0x121c094835703be 0x1f4c3158567081a))))) (q (q (q (q (w 0x111c48683a51432 0x46408a8113022e 0x18bc00680070022 0x2242e4480f9012) (w 0x102c3f383390682 0x6440c981e500c2 0x203c20284111012 0x3400381150232)) (q (w 0x2d4140480f8022 0x45c0c887230432 0x45e30e81970226 0xe9408b82490ead) (w 0x45e10083d3101e 0x1d5c1d187f70c5d 0x203c2e183d30492 0x65e00680070022))) (q (q (w 0x20f431780370829 0xa06100863b12ee 0x1c8e2e985810e9d 0x45c31581970501) (w 0x18aa08bc80f07a6 0x25dc40d862f013e 0x1d3a0cbc4d30c76 0x9a437c852b0b36)) (q (w 0x3400380110b86 0x31c0f486288503 0x1c541b0862f05ae 0xa042c782690c4a) (w 0x10b40cb82470b82 0x1864269880f0b86 0x440068007120e 0x81c405889e83d3)))) (q (q (q (w 0x17642e984f10b02 0xe940f484910ffe 0x17040f682810b1e 0x203c2e18197048e) (w 0x241c30c8269085a 0x171400680070022 0x1c0088649022e 0xc740454117801a)) (q (w 0x22a0cbc2cd064a 0xfac222810f063e 0x46408985c9032e 0x1840c8819303ca) (w 0x45c31987f10826 0x245c00680070022 0x46648c811789a6 0x18ac094880d0b59))) (q (q (w 0x3408b84d50232 0x253208bc011000e 0xe7c25a411981ae 0x1c08b86a08323) (w 0x1bca08bc00d0022 0xe8c1cb419381ae 0x45c15582ad0d42 0x7a61db82b283cb)) (q (w 0xa0604e80a309c5 0x3da159c05b126d 0xe9447440f780da 0xe944658382863f) (w 0x158c01b858f0707 0x79435e82ad0552 0x45c18783070616 0xab41c144b58402))))))) (q (q (q (q (q (q (w 0x20f21c1c1170552 0x7dc47b4581882a 0x1ebc05c87c48b5b 0x12d42c084d30b5a) (w 0x45c0fb82450706 0x204431843fd87fa 0x18b22c0c42b085a 0xe3a2b8c3570ae2)) (q (w 0xd5c4e680c90c72 0x1e4a064c3b5076e 0x49406482d313ae 0x1bec2ab859b07ba) (w 0x32615c856d0ae6 0xb4c1a486fd0f6d 0xa7c1f6412586ae 0x15450543ed86ae))) (q (q (w 0x49418183ed0aa2 0xedc1da80c906ee 0xd5c14f85630f46 0x10342c682b90b82) (w 0xff415582af11a6 0x16442c084b50ace 0xe0c2c782a90d5e 0xc1c18581e50d7a)) (q (w 0xc0a064c117061e 0xddc1db812507da 0x16542ce875106e6 0x324233849307aa) (w 0x234c206858d0572 0xa7c2b182af0b02 0xd5c25a82ab0552 0x79435785910d7a)))) (q (q (q (w 0x45c1858307061e 0xff42e083830b1e 0x3243af85c28193 0x12d42b383fd0b82) (w 0xc1c18581e50d7a 0x27a064c117061e 0xc2c0f286bd0ac6 0x49608b830f060e)) (q (w 0xa7e0a1844507d5 0x6d41f581ab106d 0xaa415780bb0357 0xc3c18389ff06de) (w 0x18c414f81170616 0xabc0928567120e 0x164406485c50552 0xc2c0f286bd0252))) (q (q (w 0x32608b830f060e 0xdfa092c1a51095 0xab4064858f074a 0x32635081170552) (w 0xb8c24083b10025 0x250c44641a5879e 0xf3c4ac81410efa 0xc2e22083ea853f)) (q (w 0xc3e4b2836504b5 0x59c322828b0f71 0xe0e0a083778d42 0x55a1f6c49d0e95) (w 0x55e254846908ce 0x21fec09b09b5 0x87c33c886f11a2 0xd5c3ec86f88883))))) (q (q (q (q (w 0xe941ef868e8953 0x164029879a87bf 0x136e0a687ea896b 0x1c122b1c1ed0ed5) (w 0xcf404140318062 0x77c3f2433d8116 0x81423587fe8acf 0x167c2cd84f10baa)) (q (w 0x234a2c0c42d11fe 0xb8c1cb458f8e5e 0x1646132861a872f 0x3e607c825501f9) (w 0x1f8a12ac3150585 0x91441f4315879e 0xf3c3fe87bc8b83 0xe8c23b83988b87))) (q (q (w 0xe4a1ccc4d31306 0x31c37d85df108a 0xd441a787ac8b93 0x137e26984de8bbf) (w 0x19aa0c8c4d50321 0x15544cd4625901a 0x18a618e83c48aab 0x412315c1f30c35)) (q (w 0x76c232463b81da 0x1ef417484048d1f 0x1372174c40d079e 0x1332350c05900a6) (w 0x17e432546bd90aa 0x192e1d2890c8bf3 0x19d237ec6690cea 0xebc1b947058642)))) (q (q (q (w 0x1d404347158146 0x1d2e24e86988e5f 0x1d4e24b87530991 0x1d5e37a87011149) (w 0xae01583250599 0x1ca415c842d0ef5 0xd242b2476b8dea 0x205c17e8461037e)) (q (w 0x2841fe477b83be 0x94c0d381a287fb 0x11840a3874c8347 0x111c473474d82ea) (w 0x1e4e0ef890b02ea 0xca23cdc7d101c5 0x1392035c2c700d6 0x13960fb8217046a))) (q (q (w 0x20b40e6c1cd0481 0x136420347a382c6 0x13661b4800b079e 0x7dc1298231042d) (w 0x1bac10788028f5b 0x11dc00283cf04be 0x24e049836906ca 0x24c3d684d90809)) (q (w 0x1f9a049c3cf0122 0x1014120833f01a2 0x120412c800b080e 0x97e1e781f70126) (w 0x1bac109c2130b4d 0x97c27280af011e 0x120412d825704b2 0x24e0fb83cf0126)))))) (q (q (q (q (q (w 0x6cc10d80af0b4d 0x58c0cc813f07ce 0x24c00881f7079e 0x904261848084af) (w 0x7dc047809104b3 0x2461e78257080a 0x4fc1f381b30435 0x66406687a284af)) (q (w 0x44049809104ae 0x662048c1f7079e 0x95c10d844504e2 0xfa41f385a70592) (w 0x4540b382ab0282 0xf3c2028403105a 0x2822049c09103ee 0x114c145809504ee))) (q (q (w 0xf3c3ea8635092e 0xf9a04ac09303ee 0xc24222876f10d2 0xf3c3cb848106da) (w 0x25604a809103ee 0xf3c09f85a704ad 0x25604a811583ee 0x11543d189a7080d)) (q (w 0x7dc1e7809502c6 0x45c32040938126 0xaa2049c093012b 0x50408bc3e90fde) (w 0x101420181670556 0x24c3e98091079e 0x97e064859284b7 0xfa208bc1170282)))) (q (q (q (w 0x120409f825706f6 0x13412084c30516 0xf3c08b8167080e 0x24c3e9809103ee) (w 0x24408b409384b6 0x271a12bc095079e 0x9c4222425b85ce 0x229c164821b07ce)) (q (w 0xaa61e782a9005e 0xfa40a081e50b25 0x58c08a81990552 0x2440fb84070aba) (w 0xf3c049825b04ae 0x1204259844483cb 0xb2410d800906ce 0x5041f483e70b4e))) (q (q (w 0x2440fb81150556 0xb8c1e7825b04ae 0x24ca048c09303ca 0x24400381130fda) (w 0xf3c049825b04ae 0x24e21d828a8123 0x44e048840d0dc1 0x904145813f0bb5)) (q (w 0x2540fb80d10156 0x9d414588ae822b 0xaac0a080b10436 0xffc04a81f7022a) (w 0x184a08ac2e70122 0x45608a8091081a 0x184a0f2c94307d5 0x4a430442578162))))) (q (q (q (q (w 0x7dc3e2828a84b7 0xbc18542a9812a 0xaac0a080b1084e 0x239424082a9011e) (w 0x20c411e87e7061a 0xffc0fb83cf0472 0xbe08a8091012a 0xfac032802b004d)) (q (w 0x9e43da894303a2 0x50412b821b0c26 0xd0418280950556 0x9e02687e70672) (w 0x796107827903c9 0xf3c11980cd004d 0xfec207840d03ee 0xbc08a809107fe))) (q (q (w 0x7dc04883ff129a 0xbe06682aa804f 0x4fc1458241009a 0x41208ac1f70282) (w 0xaac16581e501e6 0xc141868341019a 0x8e4120804d0fce 0x7dc1e78195051e)) (q (w 0x24404a83ff004e 0xc1414f802e81e7 0x904108804d0fce 0x9c20681f70472) (w 0x254079827707fe 0x14fc17c41958122 0x79632f805b053a 0xac40f281df0bf9)))) (q (q (q (w 0x66409f81b307d6 0x1ed40ca828304a6 0x10341e7826101e6 0x24404a82d1081e) (w 0xffc08a40f38226 0x184a089c091012a 0x3cc089821b016a 0x244013840d03ee)) (q (w 0x24c08a83ea81e7 0x259412081a5058a 0x190c48982ab01a2 0x9c07982e706c2) (w 0x2540fb83cf07fe 0x58c0e640278122 0x2540fb81990e36 0x22c2ee4093804e))) (q (q (w 0x114426581e7077e 0x1841f583110526 0x6cc13a81a70362 0xec4049813f0436) (w 0x103c0fb8965061e 0x2bc00580050122 0x1606683cf0b9e 0x9c04a872b0e35)) (q (w 0x86c137861281e7 0x24420681f70706 0x1afa089c0f3000a 0x25aa08ac6550f32) (w 0xa2c19b4163827e 0xb140b18112832b 0x7dc0ca4113879e 0x44c05b8307012a)))))))))) (q (q (q (q (w 0xb140b18005012a 0xfb40074113879e 0x102c08981f708a2 0x58e01383cf02ce) (w 0x86c21c827101e5 0x2dc0a0877d053e 0xf3c089816304be 0x14048840d03ee)) (q (w 0x9bc13a8092800b 0x2ac058825e8127 0x4fc23b871681e7 0x24c074821b012e) (w 0x1034309809503ee 0x4fc1bb40978122 0x44e048840d0282 0x44c10d80930c25))) (q (q (w 0x24420681f7012e 0x184c22987b48127 0x1dcc10d82350816 0x9c04a81f7079e) (w 0x25e0498091081a 0x24c04b81411429 0xfaa049c091081a 0x1184042842b0056)) (q (w 0x3cc223803f008a 0xd1c08d86130816 0x1e4c4c385f5028e 0x13fc28b85b7102e) (w 0x77c1e780bd01c6 0x26432f805b0dc2 0x3cc0b3894c812f 0x7dc04980970c26)))) (q (w 0x9c048840f081a 0x4a432a4005800a 0xa4c50040278ca6 0x59c19483bf129a) (w 0x141e783eb12ae 0x34c007831112c6 0x9184be 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389877416323669033009156),(2,127008962437301),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,85771705958532),(12,99143871148965503710101574),(16,936845489248256133),(19,1139528367697362984),(21,14228693133),(23,7342628389138786730116),(24,118761551339653),(27,761166616981053492),(32,1044962122310688903),(35,1035928531555909782),(39,71939646596776408078729384),(40,11438314421428945076231),(42,1477228511097069575),(49,11275468937),(50,11879645328),(53,8707822583874506072197),(57,9150512905448880054420),(62,837764099563708551),(64,113260906021007),(70,130869245464505973024653331),(72,321264940476955805640701634647651517612164),(74,163),(79,92915846799445),(83,75264155684703895750516887),(84,139103724535895),(95,170428463505427),(100,80273342496881),(110,16980435151),(115,155037515333659),(119,6420241645857810899091),(120,137453651599507),(121,99516339626118),(122,779215654804922503),(123,6936754980772325261457),(124,9297969755651077996684),(127,5792975780109901430917),(132,421967749017621098016838501415330152333316),(133,222108194734179),(134,224307217989731),(135,16913375373),(136,1121500773102297223),(138,10921436354321060249608),(139,574473397570477072627467960454),(140,118209782366374),(146,1031448572636569773),(148,16979255381),(149,10773132750418941878276),(150,14315123785353289572356),(151,10773389486384832880644),(153,574474000741979680196495859848),(161,810742502202318980),(162,77380587534759446472622237),(170,1040457421158686884),(171,14020088505353087189077),(180,1932092074602184724),(181,1035923583082487942),(183,886464203846024866999950450725),(189,9187505485982911357012),(194,4612077878327904739348),(195,59157582676319694354885823030234365956),(196,8560118009301034123397),(197,76170886956420412948971652),(198,1751958533056086060),(200,1139547610224976085),(201,7932924204995788906641),(203,7822306793146197016708),(204,102266259734690),(206,1657386790648389669),(207,10920963408737201324040),(209,105016045478050),(212,28412966863738020437475350),(213,8449626707038511014036),(215,9445872475962495828130),(218,130303739011220),(221,33249260460539738191224854),(222,10847144917140509089798),(224,1540282755446136851),(225,936862533826240647),(226,37783470270965980770877486),(227,828762948898250902),(229,16980426958),(231,16040902799),(234,14610330271413866733609),(235,137454390067350),(236,1333121018059104264),(238,77682044239922806981468310),(243,118761551470739),(244,14021056788619625930829),(247,1387177408666705956),(248,1121523313090568342),(252,815247201609728157),(253,118209647976595),(257,250089580634885928402423152660),(260,11363649242107862130708),(265,70126147164364327542497429),(274,1130504673687732372),(278,124809201172684),(285,1531279404347858985),(289,101717107875892),(295,126039962567257065372590100),(298,11953940565911451246596),(300,72241656596151948914507926),(301,139102583488597),(302,1949883),(303,9798992004),(307,1387164214124494893),(313,77380587431177754084917405),(317,1842008532686258180),(318,508967236401676329),(320,1824004582758588422),(324,1878069770868924493),(325,105015642783906),(333,1657386792527724605),(336,32039855016569794759639046),(338,188022797295683),(339,1878056575655616589),(342,950348591616016516),(343,124804368744580),(345,1261054628465025046),(347,1860166972923895863),(351,14021128846212858519629),(352,767592950577887103354531102742),(353,11953940565911115702276),(358,116561924366468),(359,125358017388676),(362,1612350795918622799),(366,13208377720165559361615),(368,12027736550504854511622),(372,9445854492903893410006),(373,126457663250566),(374,1035947224662728838),(376,1044962122512392367),(378,16980582562),(382,180325276221481),(385,15053020595190753755202),(387,923326993851793540),(392,1031444175731146949),(394,1121523316177797284),(396,14021056788617746849869),(399,16711852216),(400,136901278269492),(403,1139536064345866327),(407,3210102794234831904775),(408,1657386792527716400),(411,1040435979809603719),(414,932341889620869256),(417,118211393077398),(425,8412697197243113504965),(433,14698586269),(437,1391642524783001622),(438,981902380739747986),(440,76171514159231367021887633),(453,6288121451134050686827150770102322),(454,136904701681880),(459,1040450275608510671),(460,16711868599),(464,1040432681274720391),(468,16778911919),(470,279808000370424893023302664236),(471,32039670540121858879045636),(473,137453652033693),(477,37480611545690227966836802),(486,2535563671855448907461402672087084),(488,15436906723),(492,12550643862),(494,13134644792563807584292),(495,1153060609539612820),(497,9335079421529151479956),(505,1035890043883544624),(506,124833028351988749761298454),(508,16644710605),(510,1769950940997263366),(516,8781695141206178586793),(529,138554371768492),(530,70126220951326327857029282),(531,846777897163571333),(532,1040435979809628329),(535,16980435106),(537,4612194980716792684626),(538,1603350193599430733),(542,1040432131183337622),(543,138554371768524),(544,767549121592844646420087619588),(545,3394583760616229994504),(546,138554371571884),(549,11363757328498919055401),(550,9187528014426543669428),(551,1648378493358686254),(556,131407076245678),(557,591805464999363113123472277638),(569,1544801748974714930),(583,1121523865061089449),(589,139103723774005),(591,2072814),(596,3210116313280722427957),(602,1022569605905532871670086565897),(603,15053002578593220976646),(605,16980582616),(611,180872884330534),(615,936828446482432135),(619,1751936540138848260),(621,11437445226701668032534),(622,1787965337157812228),(623,136904701534415),(624,124824616366432827151122451),(625,1823994134176776196),(627,1396161518378606630),(628,15385147558008749203476),(629,68725651447861),(630,16644562998),(631,1153058409375260841),(632,3547445),(633,3121461),(634,32039965719555534293139522),(635,14499618272979467206722),(636,228701640138788),(640,3514649),(641,3547417),(642,3318043),(644,1121522215793647785),(646,26297272802364131995992084),(650,3449129),(651,3481897),(653,3547433),(654,1842008535035191302),(655,1783483730447679532),(656,1819512527466643500),(657,1842030525603495980),(659,12751847447),(660,1121523316176773159),(663,11437373169107428777991),(664,2548009),(668,3547447),(673,3547457),(674,3252549),(676,8560329705974331129990),(679,3726683702385613021204),(682,1481746407060275241),(683,3481929),(684,3514697),(687,1878068121400131634),(688,14610298737421724516418),(689,3209981195944777252884),(690,262470492037476332793191841836),(691,11806479219254102499369),(695,1153060606586691772),(696,3726634162789846163476),(698,180324605132841),(700,3800484190580992409622),(702,3449175),(704,37783101291044111051563044),(708,1261055727171174407),(710,1026900988382969956),(711,70126220951332925597876375),(712,170158797070203461017491916287379673071620),(715,15385071001765033975876),(716,1819512527802261548),(717,3481957),(720,14497194129),(722,3481959),(723,8560320698774942154901),(724,1153058408301519029),(725,13540387581146570522690),(726,9445561728688188653730),(727,33551602663459632861003820),(731,3481969),(732,1121523316177961144),(735,15237573608719084118071),(736,1121523864993980597),(737,1121527164670107877),(738,810728206269186100),(739,828762948898046100),(740,124830151204916428565831735),(741,1040432681274671254),(743,1126024165952250003),(744,6899906536868322492566),(751,981899629812654132),(752,13134568224770857803817),(756,8458527441076799388097268620271652),(761,162737384923172),(764,810695767387177000),(765,180333263233032),(767,14497210513),(770,86321596039229),(779,188023401275411),(781,2150098843603716459575852614696964),(783,3800443658184346230804),(784,1117024113858805935),(785,68915560935102388437680265),(786,1153058405884805172),(787,136354073264332),(788,17181548741),(789,2150098842696874520912291057254404),(790,1261055728110870548),(792,1026940575633997924),(795,4612194980714644938793),(796,3911137635074283503682),(797,120409275211918),(798,8560329705973257527465),(799,1540287703248683030),(803,1396163716931960851),(805,2040021),(808,1130507972356915350),(819,17181941933),(827,9445872502350774812829),(828,1491011),(829,26297272892443271704682516),(839,13577312604387119833129),(841,1400667318572466196),(842,463918595073040422),(843,119998505593084561080893444),(844,140754267455694),(846,8412562066711552172180),(848,218257487446025),(850,68915708522567426263720084),(855,9335034403677772824780),(862,137454390067354),(868,16779108527),(878,1657386791655301168),(881,117110606110867),(883,3984960646214528458837),(884,828761848849604741),(885,855785096552554646),(886,136904701681871),(887,1540282755446382614),(888,114860497212369227316109380),(889,6752283039184582787217),(890,3416421),(891,1387155418501308469),(892,1387155418501275701),(893,3383639),(894,12080283700),(895,3383607),(896,3416445),(897,65969227100266819955277148344132378645),(898,12080611380),(899,2810137),(900,1153060608197173410),(901,62871780360216891752513671),(902,1396149973036736534),(903,1477237308465381417),(904,959370085260206213),(905,37783433377478384651042857),(906,6896281736338326593711902633926662),(908,9187523502580377747624),(910,1544781406935744532),(911,37783433354932895502188564),(912,169876023050248),(913,1715930838569099349),(914,101167352037526),(915,101167352135830),(916,3416405),(918,626467786025566774630070681732),(919,936845489248239751),(920,113812205387921),(921,16779255991),(922,12819202210),(923,69823804902881143901438114),(924,3023207),(925,846777897163399315),(926,1463706163987136516),(927,118211795656861),(928,1878056575655444533),(929,120411020501140),(930,14430150852),(931,3416373),(932,126037158072189611890327607),(933,140752925188302),(934,61150491973822813080957092998769090568),(935,1603340847884836949),(936,3514709),(937,17181941922),(938,1153058409375244457),(939,15385147566807593812028),(940,3383655),(941,119860794368133),(942,950360688727212182),(943,56630687752233),(944,124831036072094796651946006),(945,1391681012522254396),(946,2531625),(947,3449161),(948,2072759),(949,15385147569556373020692),(950,70126220951324128565051463),(951,9298203974172413624516),(952,1387141674270367780),(954,1044961022799651021),(955,9335097462319832735908),(956,1396149973036736550),(957,33618195383736426111474273373955584371317925052457),(959,180326685523973),(960,3121495),(961,3514711),(962,76169374120719644240347284),(963,124808865546388),(964,1044962122311327951),(965,1387177410411552821),(966,1927609365696012341),(967,1387177408264028180),(968,1026920778988101686),(970,591805464999363113123472277637),(971,138000387637410),(973,1261100264304328724),(974,1711436586065731629),(975,180325276237865),(976,1531279404817883218),(978,56630687752199),(979,1026919676791791668),(980,1026920776303419446),(981,846777897297813668),(983,8449437548707872874653),(984,1121496924677243028),(985,1121523315976298665),(986,851279847053607069),(989,14698561693),(991,3984951637365066612804),(992,2924841),(993,1121499673590669445),(994,828761849185280148),(995,138003005079700),(996,98966516178965),(997,1481731012152557588),(998,1121499673590669476),(999,1139528367697477686),(1001,127558852722851),(1002,9335097462319832539309),(1003,180326148710470),(1005,1265559329550417942),(1006,26297162157928486757777430),(1007,16779165879),(1008,1950105371452784676),(1011,117661570228358),(1012,126457864577158),(1017,1711436586065690677),(1018,10920927384338228887560),(1020,7674638263315883761806),(1021,117110270566547),(1023,14020088513050473963580),(1024,120409140994196),(1026,1153058409375260853),(1027,8560320698774472663204),(1028,2040023),(1030,17181909207),(1032,1121526065091354820),(1035,162730942472230),(1036,15237506057473788264470),(1038,71939646596753318401589398),(1039,936845491261546632),(1040,1044962122512515238),(1041,1121523316177813670),(1042,846771848238760081),(1043,1071983720276615337),(1044,120411020517574),(1049,846777897162416149),(1050,3984951637364395507720),(1052,1711436585126027349),(1054,16712007864),(1056,8781474434586324025489),(1059,1040432681274720431),(1060,117655261208647),(1062,104465349918865),(1063,1135011021691650204),(1064,8449437547608159789189),(1065,1076461478293684399),(1069,950360688592978068),(1070,116558702747783),(1071,8412679160296561352741),(1072,1396256630228049942),(1073,140749166706850),(1074,1135032458745126981),(1077,137453652074653),(1078,3023129),(1081,103374594950228149008785430),(1083,104463672156295),(1084,1477236208819634217),(1087,139104932782264),(1088,13134644792563942072388),(1089,208924121587772),(1090,8412674679793524318365),(1091,208915598762076),(1093,136353871487108),(1094,9150431836806961201300),(1095,13134568224769045602309),(1097,195720251220004),(1099,16980582583),(1100,846777347407683748),(1106,114861087508179586625601596),(1108,1126030761008660642),(1109,1333121018260430853),(1113,195720251220053),(1114,15973769406),(1115,1531292599561445461),(1117,1607807609510068232),(1118,959382182505652357),(1121,136351858475049),(1122,118209849516210),(1124,118211593429015),(1127,564557484106178380711255556244),(1128,1396163717401862197),(1131,923341288241266833),(1132,936845491261546636),(1133,64382089111547529435299997),(1134,1396172513025081391),(1136,881501563282706316697627066372),(1137,1121527164670107874),(1143,1540287703718486038),(1144,69520245219352135872135336),(1145,1153058409308528824),(1146,16980025501),(1147,9445561728687987327138),(1152,1540278906820018231),(1153,1126026915805282482),(1154,1387141674270367764),(1155,563012082606710825),(1156,118761551708293),(1157,1657386792661942313),(1158,2040024),(1159,140749032407190),(1160,262470492295739762522475110406),(1169,16980582590),(1170,10920927384338698674184),(1171,1612420065151172678),(1173,16712007896),(1174,118761685926023),(1175,16712007895),(1176,127008023134343),(1178,3210102802482377187336),(1182,1135026966690889852),(1183,140751515803838),(1186,1711436585126035509),(1187,120411020517511),(1188,116561924366485),(1189,8486475169637500305542),(1191,2097233),(1192,126035018141776923609833493),(1193,2072812),(1194,8523224525002509721750),(1195,98967322140813),(1197,13577366650333441073200),(1198,923324245609709713),(1199,140754200363221),(1200,71335183677961894102401192),(1201,1040457421293019305),(1204,136354073288849),(1206,15385147558008279416877),(1208,1603336999258464292),(1211,16711868600),(1212,815249400095998013),(1214,1121515618052923526),(1217,17181917367),(1219,162730942472228),(1220,3984951637365536497717),(1222,1878047778421571637),(1225,126457663250575),(1226,1531279404348096532),(1227,13134536697925339521029),(1229,1657386792527724585),(1230,1441214007326769193),(1232,1711436585126060123),(1234,1711436585125765173),(1236,1441220607819104301),(1237,2072766),(1238,1531279404482338836),(1243,1711436585125773371),(1244,1477231810236153897),(1247,123314344715807602564980802),(1248,55617340025850571317813396),(1249,14905446623357811671084),(1250,208915598770235),(1252,1657386792527716423),(1254,119688268305299409180672066),(1256,104465954168995),(1257,16980435119),(1262,138546787000361),(1263,981897982156128310),(1264,1540278906819895303),(1265,3800484193329906098198),(1268,981897982156013608),(1270,1603338098971279396),(1271,140752924950678),(1272,2072804),(1275,37782843000593885730291778),(1276,792729751416569992),(1285,1842018981268070406),(1288,2535563671855448907461399987404804),(1290,136351724003460),(1292,75264155684703894810968198),(1293,228703116754952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9c128875d0739 0x258c00280d30122 0x24612f81671046 0xa2c0fe82510471) (w 0x114c048843b0332 0xf3c4b188230816 0x97c0078167000a 0xc441f24091812a)) (q (w 0x4d42e881988127 0x25e207815505e2 0xc4404b82510e49 0xb9c0268005074e) (w 0x8bc264411382ce 0xdb4479825908f2 0xe94269840d11c6 0x2540b383cf0226))) (q (q (w 0x97c048804d05ce 0x1acc09486c08123 0x141c682508227 0x13404881670e4a) (w 0xc4404b409184be 0xf9c09a842482ab 0x25c12c832303fa 0xdb4413840f079e)) (q (w 0xb9c026809102aa 0x97c0078167012a 0x25e20685c28123 0x55611381bd0451) (w 0x135c140835b1329 0x14c02c85070a16 0x59e268875282c7 0x13720cac71506f1)))) (q (q (q (w 0x6964e6809d0146 0x13320d8c0e105f5 0x6ce2488467124e 0xbb20dec0eb0209) (w 0x13541ef41cd809a 0x7f604a890e83cb 0x12d2108c2a50d2d 0xa940c3422f80b6)) (q (w 0x107c3a48684830f 0x6d407c42338842 0x2412f41b5821e 0x94e07680e90483) (w 0x12b212bc18f109d 0x18c212cc4930756 0xccc31c427186a2 0x31c37d8901071e))) (q (q (w 0x15c05180e284ef 0xa3e1d184ba84f3 0x95617d825505f1 0xa7e1ab871d0c7d) (w 0x202436186df013d 0x192c35a42a58cc2 0xd442fb42a5854a 0xaae26982a9878a)) (q (w 0x1b7c36783bb0f41 0x21e2164c3570d46 0x98435242e78aaa 0x24d4001876c85db) (w 0xc2e3b782b1059a 0x47c28986f512e1 0x11bc0f9861b03b2 0xb2208fc2270456))))) (q (q (q (q (w 0x21e437782d3054e 0xd5c063805b126a 0x14cc39482b907a6 0x14dc3c185350aae) (w 0x114c3cb42a7854a 0x1324265819b0593 0xb6427182830b32 0x28c04e86d7023e)) (q (w 0x1d7c02d8571126a 0x1b7c15c82a7018e 0x134c15286490d46 0xaac185419b86ae) (w 0x16c36b83cf081a 0x87c152816d0ebe 0x66c367835706de 0x205c298822a8337))) (q (q (w 0x66c40486c2854f 0x1b5a0cdc64b0d6a 0x171c05e8579108e 0x85c30a811b0f6a) (w 0x1b0c32480990f62 0x1b3c19081f7048a 0x51c4ee88168557 0x146c07180bd047a)) (q (w 0xaac4d685770a06 0x1b0c152805b0d9e 0x9141d286b50746 0x66c345832103ee) (w 0xa2c3d7885c8557 0x71c11e816b0b8e 0x7dc32480bd0dd6 0x21042fb41c7800a)))) (q (q (q (w 0x5cc42981d3028e 0x185408d87b502ee 0x38c04c87b1042e 0x18fc37d84fb0a22) (w 0xaac00286d7038e 0x1924190824503ee 0x16c0cd868b02da 0xe8c3618357054a)) (q (w 0xaca0b9c3a50d6a 0x71e1ab863f0e0e 0x134c4c184790e4d 0xd5c3e5870e8557) (w 0x66c155868a8617 0x260c23c80468557 0x71c05e82ab090a 0x66c345816d0dae))) (q (q (w 0x1ad41d186c3054a 0xaa449e42ab874a 0x66c3458983093a 0x5cc15586ed09a6) (w 0x219409182028337 0x5cc052819b0d9e 0xe9436186b506ae 0x1f820b9c2a50746)) (q (w 0x8ec2a7857708de 0xf0a0cdc0a50246 0x9520b9c4d302e6 0x11e439942038e7a) (w 0xa960b986e48477 0xaa624e80ed0d79 0x3e2155c49d0991 0x20441f3802b026a)))))) (q (q (q (q (q (w 0xa82187c3cf036a 0xde41ba835906b6 0xc860fb823c8623 0x1d4427b85d71071) (w 0xebc17089950a9a 0xd2c1a4803907e2 0x118407188ab0aea 0x154c2d98465102e)) (q (w 0x10b40ef84fd0a26 0xe602d82b90ed6 0x1aec34882e18d7e 0xd664cb83ae8673) (w 0x19ac36188f50c11 0xce619c835b8336 0x1ae40a388bb13d9 0x1ed414588470472))) (q (q (w 0x1ec410b87c50236 0xd9e317824503ee 0x10b40f489b70ef5 0x1bd42d985590572) (w 0x1d4445b859b0baa 0x36c08f41e98b3a 0x14e4051809d00b6 0x16c28d81d90b32)) (q (w 0x47e34886bb0502 0x47c33f83670d81 0x66c335805b0572 0x14208fc6090132) (w 0x1b041b3867f0186 0xae404c8609023e 0x14e40cd866b00b6 0x1aec34882e10a36)))) (q (q (q (w 0x2641f1860880a3 0x5b402886c30672 0x1461e9819b0cd6 0x30e236843506b1) (w 0x30c26e89cd0f41 0x21e42ba832d0076 0x1442ad85770b3e 0x1aec348809d0146)) (q (w 0x244201dc35b0572 0x30e1e582db086a 0x1e8208fca0b096d 0xb6e21a83b708da) (w 0x8a429a85170229 0x11bc36083670cfe 0x66c335805b02da 0xf4304803b0132))) (q (q (w 0x15dc45b80c3023e 0xcb435d835b0b3e 0x156c2ba869110f2 0xee15c833900a2) (w 0xec1ea842d0699 0xcb416d84f70ad2 0x167c43c8575116e 0xd6c028855b0aee)) (q (w 0xee15c86bb0d22 0x11942da876710f1 0x1712028c705085a 0x19c03681b901de) (w 0x3ec07e8523006a 0x984131826b09ba 0x223c04e89cd0606 0x165c45b88a50132))))) (q (q (q (q (w 0x1ca437a87010ed6 0x10b433286710c3a 0xf341b940c38e0a 0x16740f4875104c6) (w 0x102c1d783c907aa 0xb4401e8447037e 0x7642ba895b028e 0x154c2d988ab102e)) (q (w 0x16c0ef842d0a26 0x1dac06187c8807b 0xd2c1a485e5007a 0x199433887a700a2) (w 0x1bf40ef870507a6 0x1e9c41a40518cde 0x257c335866905ae 0xf2c1e984d30732))) (q (q (w 0x1c1421682510496 0xfbc0b6841500b6 0x19d2061c3d300a2 0x5b420a80c3107a) (w 0x14602883d307de 0x14433684d311e5 0x198c3af866f0ce6 0x21ca028c16d0496)) (q (w 0x17e2061c6ff0df6 0x192c334405180a2 0x17ec18a405180a2 0x261c0a3811b1046) (w 0x16c3b3851502ea 0x12742ef83c481df 0x14426985e50e66 0x6e642988f080a3)))) (q (q (q (w 0xc3a028c0510c49 0x14820dfc13b0b4e 0x134c02841e98502 0x55e391815680a3) (w 0xb6e0f8839512c5 0xb861ce84010999 0xfda196c29303ad 0xd5423682291192)) (q (w 0xa1c0c6433988e2 0x58e0b1812a86b3 0x19d2186c30d0e95 0xd044c9405180a2) (w 0xd6e01d86a68683 0x3c01f834f0e15 0x128407843678b1a 0x1d431881990b1a))) (q (q (w 0x1b4319807b00f2 0x662078c06700de 0x41c07680e906ce 0x18cc0788105037a) (w 0x1cd4033806f00da 0x1b12078c63300da 0x89402843678ebe 0x7d60fa862a844b)) (q (w 0xdde05980ad04bd 0x28621bdc2651209 0xb40bc80bb0016 0xe9420683cf0b4e) (w 0x2c22d804e82f3 0xb40a180bb031e 0x5e42d3840d079e 0x84c1d2840d079e))))))) (q (q (q (q (q (q (w 0xe9420683cf0712 0x5e41d1867e82f3 0x84e12585b882f3 0xe0e107802b01f9) (w 0xe341d283a30f9d 0xf9c0a089608733 0xc143b78445059a 0x100c0c781650fce)) (q (w 0x13e1e7804f080a 0x10ac1f2838307cd 0x3bc2da84610c02 0x193434383cf03be) (w 0xe941d1804f088e 0xe344798179081a 0x134c479824b0732 0xe8c33e867f013e))) (q (q (w 0x3be1c68685074a 0xb6c053c0a703e1 0x24ba0bcc3cf0a12 0x11ac3f9418f881a) (w 0x92e19f897c83e3 0xc0c583090121 0x238c376824b0016 0x92e1d2840d079e)) (q (w 0xf9216dc0090315 0x13243cb843b0c52 0xaac16d84d3012a 0x134c12584070462) (w 0x1bb417883a5107a 0x3bc1c6840d079e 0x45429482f88463 0x16c4c685130aa6)))) (q (q (q (w 0x252407e41158caa 0x454130856f0c12 0xae35382b10056 0x18243a386050415) (w 0x255c01681770a26 0xac18a872d0236 0xe9435380a500b6 0x135435f865503be)) (q (w 0x63c1c682310152 0x14028840d079e 0xae077817901de 0x11f431e8395014d) (w 0x7742608239005b 0x13bc247815f048e 0xb411f40a78822 0x123c0af82470472))) (q (q (w 0x3ec2ee402d8822 0x4cc157802300be 0x255406980cd0202 0x2540d1824708fa) (w 0xba011c411005a 0x91c04a80230312 0x2074026841102be 0x57c0538409080a)) (q (w 0x322011c411048e 0x19fa016c7110dc6 0xe941d1867d013e 0x24aa011c0230d0a) (w 0x8e011802f8822 0x163a053c80d0cfd 0xb8c1cb839b08f6 0x3ee2d089de81df))))) (q (q (q (q (w 0xf042ba83470aa9 0x3bc07d882905a2 0x1354241868b085a 0x1ea41d185e7014e) (w 0x1a0434380230c9a 0x19fc325867d0056 0x134c4a782e6814f 0x29c09482a5085a)) (q (w 0xac340864b0cfa 0x29e011864d0d0e 0x1dac452809905d9 0xf430086f50e02) (w 0xae43428679085a 0x1934340819b00a2 0x1f3a01ec3490696 0xf434580ef90fe))) (q (q (w 0x3ba01ec36f0056 0x10b417340ef86de 0x1a0401e80ef0d16 0x1a1c011864d0056) (w 0xc7c33e403d814e 0x229201ec0a7007a 0x15cc3a8859b0bae 0x11c4234871e814f)) (q (w 0x29c4ca40ef84d2 0x81a053c42d0572 0x3bc05340fb83e2 0x4062168269014a) (w 0x456080864b0ca5 0xd3c1384133920e 0x134c14983c50556 0x8c01581330bde)))) (q (q (q (w 0xe840794133807a 0x27042d6417983ee 0x91404a84d302f2 0x8c01e813300a2) (w 0x7dc12283a082f3 0x2dc01887b08313 0xe940f381890192 0x181c15c83dc8063)) (q (w 0x5c428986f50c16 0x1e1408d8239028e 0x7dc12284a30f62 0xd5c05340c983be) (w 0x5c6305860902f6 0x35c1cd83ff0641 0x2640b883a30b82 0x5e412280310192))) (q (q (w 0xf43e182610056 0x181c4d6803882e3 0x1ca4301860b0c1e 0x8f40a388170a26) (w 0x2640b880b9011e 0xac0ef80310192 0xf412281f702f2 0xc60bc80230bfa)) (q (w 0xc6018813300a1 0x77c12785131249 0x1a9a05cc4d500b6 0x135405c80a5101a) (w 0x1ada05cc0a900a2 0x2a426a80b9101a 0x2e414780268173 0xc40b980230056)))))) (q (q (q (q (q (w 0x2e612d8606804f 0x9c122887f028a 0x135401e80230056 0x13e2013c03102e6) (w 0x1adc42f824f03be 0x26402881910caa 0xe940f283270b52 0xc40b984d5004e)) (q (w 0x9e011803d0056 0x1afc0cd81910d61 0xc602886cb0152 0x1974365819b00a1) (w 0x1d1c2f440c98d62 0x11dc39941338246 0x22c03a8060828b 0xb3c18e8325010e))) (q (q (w 0x17cc1d2837f1212 0x48c289898703a6 0x3240a2865d0d96 0xe94134813300a2) (w 0x14401881730192 0x97a018c65d0d96 0x1ed43e1873b0742 0x7dc04a8611108e)) (q (w 0x26fa018c031048a 0x9c01840619416 0x8e01e80230056 0x1a9a013c9070d85) (w 0xafc1a6402b82f6 0x1541698a0b0ad6 0x166c2eb857510f2 0xc62b987510aae)))) (q (q (q (w 0x1e3201ec7b501f9 0x326052808782d2 0x1e3a099c1df12b5 0x6c271414583da) (w 0x81c13385990196 0x1de41148647040a 0x87c33c853909e2 0x4d42d3401b83da)) (q (w 0x1c4a065c30f10c6 0x132c26484470922 0x5e614385ae82e3 0x19e411381f50455) (w 0x1144265417b843e 0x10b415c87568313 0x19e41368590831f 0x7761028191843e))) (q (q (w 0x1cda0f2c8070629 0xa54082416582ca 0x1ed407b41e780f2 0x2ac07481e703f2) (w 0x9d413781648157 0x902006c00d0f6a 0x4bc41c400f801e 0x146c2eb8303130e)) (q (w 0x110c2bb87510696 0x137428589cd06e6 0x28c04e8a0b0502 0xb4c16c867b00b6) (w 0x16c10f8679126a 0x21843ce40f786ae 0x146440b861b09a6 0x31c10f86790a6e))))) (q (q (q (q (w 0x1e820b2c1df0046 0xb6426e89cd0062 0x28c04e893505a6 0x1540a584c68063) (w 0xa5c269817080ab 0x14e422081718506 0x268431c41f18046 0x176417e81c1057e)) (q (w 0x7c42ad85830b3e 0x41af893505a6 0x16c216821f0cf2 0x15601181df00aa) (w 0x15444787c11155 0x5e202ac42d03be 0xbf4099817b0692 0x16dc4e2826b1156))) (q (q (w 0x1d5c37f85170aae 0x13f427d84ff0e02 0x31c1f780550c5a 0x15621681df0046) (w 0x4cc05f86dd02f1 0x27140b2818703b2 0x1bfc37d85170b6e 0x13fc28086f50e02)) (q (w 0x31c1f784fd09f6 0x10b40ef805b0046 0x24041778464817f 0x7c41af85830b7a) (w 0x77c10f86790002 0x615e842d0046 0x40a58171054d 0x15415e80bf0c5a)))) (q (q (q (w 0x1aa43568023018e 0xf8c05c400183be 0x248a02ac3890132 0x8c063817b0506) (w 0x1bfc28b81d91156 0x15431684fb09fe 0x60ef800102e6 0x3a02ac35b0d6d)) (q (w 0x272417b400f8026 0x4e2d985530692 0xf3c02787950315 0x10341e781e4809f) (w 0x83416489028173 0xc241b680b9027e 0x116c00587d3009e 0x87c20683cf0492))) (q (q (w 0x83c25e400b8046 0x1aba05fc777086e 0x6bc25c84550932 0x2fc1668315041e) (w 0x116c001800b0faa 0x1f4c1e78023043e 0x12141748249081a 0x103441e8051121a)) (q (w 0x1d52005c90d0746 0xc42b840bf8822 0xd5c10f867900b6 0x278403040318572) (w 0x1bec45b89ad1202 0x13f427d87290512 0x1861ab821f0cf2 0x1e820b2c09d1421)))))))) (q (q (q (q (q (q (q (w 0xb4c1ab89ad034a 0x11bc470417185b2 0x2734219803102aa 0xa0426e850b0a1e) (w 0x31c1f780a3013a 0xb6416982b906ae 0x15cc2cd85770a72 0x8c10f867902e2)) (q (w 0x10b414d80a68063 0x38c179809f0cba 0x15cc2db80310ae2 0xd5c10f867902e2) (w 0xc601180c700c2 0x63c49a81a102c5 0x1bd410f867907ba 0xae42bf85570aea))) (q (q (w 0x15ec39489ad0146 0x1861ab80c70722 0x29e20882491079 0x15d403080510cba) (w 0xc41c8857f0aae 0x8c15c8357018e 0x26408d89788063 0x26b41ed888303d6)) (q (w 0x1ca437a87010abe 0x108420d82b906ae 0xd1c22f4061883e 0x16cc26983c50db2) (w 0xc420d841d00c2 0x20ca018c4a300a2 0x63c3b583dd04c2 0x1952030c2b90dea)))) (q (q (q (w 0x144018803b014e 0xec05f86548063 0xc40b984d50252 0x29c028403180a2) (w 0x157c505810c817f 0x5ec0a581f50d26 0x31c10f8679054e 0xd442f7410d86ae)) (q (w 0xaac0c48631078a 0xfbc3ce810d0506 0x4a415287010d8e 0x17ba086c6cb03be) (w 0x1cd43da8099104a 0x218426486c90d26 0xaec269810d0922 0x14436581df01ee))) (q (q (w 0x8c06386c70c66 0xa9430580bf0cae 0x1a3a086c6b70252 0x261c2cc82ef025e) (w 0x1b2c0ef899d01ee 0x3c407e850b04c2 0x17bc04c82810c16 0x38c13c890113c2)) (q (w 0x13f4289857b0b66 0x195c02d810d0a7a 0x4a41528357017e 0xc435b86c7018e) (w 0x2c011821f0cf2 0x435840319012 0x1ab4028816d00b6 0x601186a90d4e))))) (q (q (q (q (w 0xc400080a70ca5 0xe94028800b1012 0x18bc2174001921a 0x2e00082010152) (w 0xc626a862f0ea5 0x1972005c3a30015 0x8a2053c6cb0336 0x1d1c37f820901b6)) (q (w 0x7b43fa85130a22 0x1c8410440a980b6 0x1224226848c817f 0x41008023043e) (w 0x1722005c4d50016 0x1be429286ff0716 0x2fa078c1ed0952 0x8a202bc0a100ae))) (q (q (w 0x7b429c84f103ba 0x2fe02d80be81ef 0x2c0008201037d 0x205a086c40d079e) (w 0x159c0ef82b30446 0x14b4280852b0a2e 0x9a437c87470a7a 0x1b0c00080230d7e)) (q (w 0x7f2097c00b1012 0x2ec04784d3026a 0x804086830f0b4e 0x103430480010016) (w 0x1a9c1e7812f0caa 0x40435f408f9012 0x4353808f0d6e 0x23e00588090d86)))) (q (q (q (w 0x4013802f0ca9 0x2c04783a50d7e 0xe3435b40279012 0x202404783a5004e) (w 0x12ac2798904804f 0x23e1348000805f 0x84a05dc49304ed 0x804011821f074a)) (q (w 0x39c270410d8002 0x484084821106be 0x148438185050ac6 0x1bec10f86790a3e) (w 0x31c37f82290292 0xb4c27a40e783da 0x151c2df825506ba 0x26c27184d70216))) (q (q (w 0x241409084ad0862 0x7bc24a86f7134a 0x112c29780e704ca 0x1d1c38086ff0aae) (w 0x19e427e84fb09fe 0x42602d81ed043e 0x48637f828511a1 0x138c1c7810b08e5)) (q (w 0xee416c835d04b2 0x12b42a3858504aa 0x1e7c22e81748217 0x42c26b82d90296) (w 0x14442a889a50862 0x99424a81210b9a 0x16c0f6821f0cf2 0x28404d80c70566)))))) (q (q (q (q (q (w 0x952085c1090c5a 0x7542a284dd05b2 0x186c288855102ea 0x16c10f867901ce) (w 0x112c3b289868243 0x482097c1db023a 0x18b405082b30136 0x31c09781090216)) (q (w 0x46c2b1410983da 0x13c35680b9014a 0x424363840d021a 0x8c10f83ef02da) (w 0x401383890016 0x257c06486a8809f 0x31c32b841109a6 0x9c02780010046))) (q (q (w 0x42608686528173 0x134c4af80cb0c0d 0x25400580010402 0x114c084840d079e) (w 0x103413480f1012e 0x8c02780b9079e 0x1492027c0270002 0x3bc482802f0176)) (q (w 0x9da04bc21f0cf2 0x10cc2b683b7076a 0x19e40528357132a 0x6c2de40b9843e) (w 0x28641a3814708be 0x218c22380f5078a 0x17ac47187b309a6 0x8c05c82690c0e)))) (q (q (q (w 0x404a80270712 0x1ab200dc04f085a 0x8c00d808f01e2 0x24aa00dc0270002) (w 0x6e00d808f874a 0x2e432983a50e31 0x41008023043e 0x6c32d804f004e)) (q (w 0x8b41a883c48037 0xecc26984c508a2 0x11ec23a86070bd6 0x6c1e48989011e) (w 0x4013804f085a 0x13c08a80008037 0x221a00dc01b0822 0x224c2cd85d50772))) (q (q (w 0x186c2c382ff0602 0x9940a5809b09ba 0x2a40978057017e 0x6c0cd81230c6e) (w 0x7b410f8679009e 0x40118027018e 0x12bc0c880a88037 0x137416985610756)) (q (w 0x119c236832f0722 0x61c2f083d7056a 0x3dc2c1859f0bb2 0x2fc02b81230136) (w 0x7b410f8679085a 0x6c0b9404f818e 0x2c0b9401b8016 0x6c208865c8017))))) (q (q (q (q (w 0x7b422580e680af 0x137c18e8352811f 0x1d0c1c38381078e 0x1ac404c84d3074a) (w 0x15c36580a7017e 0x40f68411081a 0x9c00d8023018e 0x257c06486b080af)) (q (w 0x9c063805709a6 0x4005801b0046 0x2e12480508003 0x118423283170759) (w 0x8e14283588037 0x405e823b008d 0x11e424381b8804f 0x1ccc26583c506e2))) (q (q (w 0xac432b83c30526 0x4a414f879b135a 0x1ca42c1850309a6 0xd5c01383910af6) (w 0x9e000865905ae 0x9140fb87c511ed 0x9c04c80a500a2 0xc32013c61909a6)) (q (w 0x109c02840578002 0x16405080e2814f 0x5440a981e88153 0x20c02187e88173) (w 0x20e1a0806d0ff2 0x7cc05c83cd0c3d 0x26a40dd82270892 0x160c29c869502a2)))) (q (q (q (w 0x31c16b83570722 0x39404686a08177 0x2e428f810501c6 0x6cc265879d039e) (w 0xa0c142822109a6 0x160c2bf85a50176 0xd5c34a839102a2 0xe9432c865305ae)) (q (w 0x173427d865f0002 0x197432d864f0a76 0x1cfc028408d818e 0x2fe05a80508177) (w 0x41c2d0807504a5 0xf2064c7310206 0x23d4028403d816a 0x32e13a8050816b))) (q (q (w 0x142072c13d00a1 0x85402840e78262 0x3c610c805081df 0x14207ac6e900a1) (w 0x91402840f7842e 0x42e10d80508213 0x142086c21d00a1 0x2bc02840b18162)) (q (w 0x2de05b8050815f 0x14208ac13700a1 0x4e4028411b83ee 0x48e09f80508243) (w 0x942097c14100a1 0x80412641318402 0x4e61008142826f 0x14209ec20104fd))))))) (q (q (q (q (q (q (w 0x1eac028413f841e 0x50e3e680508283 0x1420a9c7b500a1 0x7ec0284155900a) (w 0x5c6311805082c7 0x1420bcc88d00a1 0x236c028417b910a 0x4460888050830f)) (q (w 0x1420c4c8cf00a1 0x22f4028418b90a2 0x64644c8050831f 0x1420cdc1f900a1) (w 0x1c2402841a18e76 0x6be2148050834b 0x14207cc20101f1 0x8041194117822e))) (q (q (w 0x3ce07980508367 0x6d2002c00500a1 0x216c02841b58402 0x2ae0558050837f) (w 0x142006c00d00a1 0xf4028406180c2 0x1acc00086aa807b 0x54c412819a80a3)) (q (w 0x75642984588383 0x189c03a80e9060d 0xaa439881070206 0x76e04a8293142a) (w 0x9a4130869d02f1 0x49c2c041dd8c26 0x1c0407d412784da 0x4a415240fb8e8e)))) (q (q (q (w 0x47608e819e83cb 0x4b20abc42d02ad 0x3940bc40238046 0x394085412d82a6) (w 0x67e091810a82f3 0xf0a0f4c64b0cbd 0x1274435408d811a 0x7c6000865e83df)) (q (w 0xbaa0fac34908bd 0x27a41d18829128e 0x178c1e08351069e 0x7c60f8865f0746) (w 0x193448086fb0119 0x79426982d7004e 0x1964329865506ae 0x7a40f8865f0002))) (q (q (w 0xda4068839c804f 0x3462538378811b 0x1b1a0f4c8ef0d81 0x10fc0db41f19166) (w 0x1ca438086f0836f 0x486090802683ef 0x64207bc47901ed 0x5640a9419181ce)) (q (w 0x90c08d89d10472 0x7ee084831e83f3 0x46c053825711e1 0x11e08d8046814f) (w 0x46c02382430e4d 0x66c0a98178808f 0x5640c8819a82f3 0x90c0fc89d10472))))) (q (q (q (q (w 0xe9a0c8c2930236 0xf0c1e2831d031e 0x115c0bc418f8012 0x13242658477031e) (w 0x1920bcc0b1000e 0x62403f81d101fe 0x394012812f0336 0x9605880070216)) (q (w 0x1d6c2ff81cd0689 0x54c03f81d100ca 0x9600384bf004a 0x941d4812d0335) (w 0xaa40bc80b1000e 0xca408b8422804b 0xf041d382c70f0e 0x1e03880b1000e))) (q (q (w 0xd4418e80630065 0x1c40588417000e 0x1c407e80cb027e 0x42411a80250012) (w 0x2c40c887690236 0x34c066825f0552 0x1e149804701ae 0x4140b880ff0be9)) (q (w 0x62c26581c909a6 0x1c11c81b911e2 0x3340c8825f0162 0x11c08d829301a6) (w 0x42404f80a6800f 0x182430786070c26 0x240fd86128013 0x35c06980cd002a)))) (q (q (q (w 0x11c00382930ed2 0x1c0008612800f 0x124436481c08013 0x111c45a40158ffe) (w 0x146c2db81330e9a 0x16c00a85d90baa 0x774366842d0832 0x25400281df0bea)) (q (w 0x3cc0d780270002 0x5608d8293066e 0xa9400a80010dc1 0x1e00380090ed2) (w 0x15a004c03b0d6d 0x13440d2401589a6 0xce151811e804b 0x3ea008c0110155))) (q (q (w 0x12944a8403b84d2 0xdc1e589e30e9e 0x16942ab816f004e 0xa7c1e981f10afe) (w 0x18fc2bd86f513da 0xde15c81e506ae 0x9a023c1e3004d 0x104c013405781ce)) (q (w 0x196207802680c7 0x9a038c247004d 0x17c013407f83c2 0x17602e802680bf) (w 0x9a04fc115004d 0x56401340a78486 0x2c60ad80268157 0x9a066c161004d)))))) (q (q (q (q (q (w 0x4d401340e582be 0x3ee09d802681cf 0x9a082c17d004d 0x574013410b82fe) (w 0x2e0058026822b 0x9a08bc183004d 0x5b40b540278302 0x4b60b68138823f)) (q (w 0x4c2099c16d0829 0x4841f4413182da 0x4e60728406826b 0xae43a780d10e81) (w 0x34637a8729014a 0x4ee2b6822f1435 0xe7209fc0c7006d 0x17c045415986d2))) (q (q (w 0x1b42034c069008e 0x26e20adc6db0002 0x1a7c36d85650636 0x1d603a811e82bb) (w 0xca408fc06f0c25 0x57e1a883a5058a 0x5dc0a7801f0405 0x15f428a8617102e)) (q (w 0x7e387805b05ae 0x1f7c0ed80b30f8d 0x53e3708461088e 0x53a00fc767003d) (w 0x77c309801f0b6a 0xdbc0af842b0dc2 0x1d7c344869f07a6 0xb143a286c10daa)))) (q (q (q (w 0x7e1d285f5074a 0x17d208fc11f0be9 0xe9408f414f80de 0x57e4b485f4823f) (w 0xb140af811f0651 0x7d208fc309074a 0x2f437941618892 0xd2400c416b8d12)) (q (w 0x1a8413d85610a96 0x3f200cc05900a6 0x12c44a28261017e 0xbec1a4805389ea) (w 0x1a7c36d836f0032 0xdbc0b0805280b3 0x162029c69f0db6 0x16d437d87670c2e))) (q (q (w 0x14e16b80530b62 0x2f406386f30d11 0x151412a801d01c6 0x640b082f90ac2) (w 0x1bec3b385b70c2e 0x17342e985d50a06 0x1b6c1b780530bb2 0x6616b869f0c8a)) (q (w 0x1914480816b0c7d 0x1fc46c401d85ae 0x15ec38087f3007a 0x64249835d003a) (w 0x10ec37286130bea 0x47c2158437021e 0xf4c184831302be 0x7c36086d50c8a))))) (q (q (q (q (w 0xb143a283a50dc2 0xb4416189348033 0x33413d84070a96 0xd541b282ad006a) (w 0x384050809b070a 0x25a00ec36f0132 0x191436d801d04d2 0x17d200ec69f0d82)) (q (w 0x1f9c0218049010a 0x1b9400e86890272 0x10ac21b810f01f6 0x24c3ba813507d2) (w 0xf4c189830500ca 0x761e78309058a 0x6d42e580b31429 0xd4403783290876))) (q (q (w 0x7409886130bea 0xb143a286c10936 0x4b200fc019074a 0xfac19481ad0052) (w 0x1d1c1bd808e806b 0x26431684fd09f6 0x184c1fc8035036a 0x126c372801f0d12)) (q (w 0x741e786c10db6 0xe9416287450032 0xd605f8612803f 0xf61c288c3037d) (w 0x97c02084cf0be9 0xf41b2812f07c2 0x10dc0878035070a 0x7c00283cf003a)))) (q (q (q (w 0xb143a283a50032 0xca41d2814e800b 0xe9430982c5000a 0x161d2830902be) (w 0x3a4075807d04bd 0x208200cc103020e 0x44200ec0e500ca 0x27c02b825f0516)) (q (w 0xb7c3ed8588803f 0x24b44a54035818a 0x10603c8074807b 0xd1c033805f0109) (w 0x73c06a846304be 0xa6426681d7088e 0xcec1e240438506 0x12626881cb093e))) (q (q (w 0x41c01080d504bd 0x3a010c07900fe 0x1cbc044806f00ee 0xd441a7800e80a7) (w 0xe72029c05300b3 0x75c08384770682 0x2514249801a80eb 0x9a4011842d0ffe)) (q (w 0x129c00d4023850a 0x68c013401b876a 0x9cc0074027846e 0x16ac2274077851a) (w 0x1b4023808a80fb 0x10ac15881f6810b 0x1e403f81d08113 0x23e22980b1052a))))))))) (q (q (q (q (q (q (q (w 0x41c32880410101 0xa4c06b832d0686 0x1c9423f82e08083 0x20646280d708f2) (w 0x3a049c43712a5 0x25e23b849d072e 0x1f204dc0cb033d 0x266c19884610632)) (q (w 0xcd4485407d83be 0x28602d834905f6 0x1fe2058c0df02e9 0x1ec19d8735008e) (w 0x25434c84c9098a 0x17402f825e818b 0x17e149808080bb 0x19c03687350031))) (q (q (w 0x18c2454081812a 0x42c0828196819b 0x10ac1f383e501f6 0x122c23a8491005e) (w 0xbe0318001018a 0xf640cc87351099 0xddc1c040c5812a 0x1acc1b0839f125a)) (q (w 0x23402e40d59012 0x64c02380850106 0x19c12f408d812a 0x37e02e833d00a6) (w 0x37c045806f001d 0x136a045c05d12d2 0x14ac37f85170162 0x1b940a6878b0a4a)))) (q (q (q (w 0x1b5402080490d12 0x59a058c6e103be 0x47403e40df812a 0x1b6c02d80a102ba) (w 0x145c1da83ef0d3e 0x1d4429585b70aae 0xa1427885d90a5a 0x1d1c29e8567050e)) (q (w 0x1b8406f86e50f16 0x354058805f0d12 0x1da02fc8090262 0x26ac26880dd13a6) (w 0x12604a81ef0092 0x1a401087970085 0xa0c03a888b019e 0x1b842fa81ef12d2))) (q (q (w 0x20c0ac4021812a 0x2f40e980c50116 0x14f40108227053a 0x14ac3a386ff0b6e) (w 0x1a240f6878b0a4a 0x9a42fa8969011a 0x860f780490dca 0x4e40ff80690121)) (q (w 0x1e2407281190326 0x10e04a83cf00ca 0xf3c05e83950581 0x40c141877880ef) (w 0x22c08b80e9028e 0x1dc062804701ce 0x7b43c585250dfe 0xf040218689026e))))) (q (q (q (q (w 0x842fa806512d2 0x1b9437081010d9a 0x35402f81ef0092 0x8640486131012) (w 0x2412021c07f13f1 0x2543cb405f8ec6 0x1f604a815280ef 0x61a041c0950515)) (q (w 0x25439b408d812a 0x28604a88a88123 0x92058c0950335 0x25433b4025812a) (w 0x33e04a86f2818b 0x70206ac0950e69 0x25417a40dd812a 0x6604a801881bf))) (q (q (w 0x9a00fc095003d 0x1243094027812a 0x25627586b28093 0x168404b83b3001d) (w 0xe7c2fa85ff007a 0x124372809506c2 0x62010c0210c26 0x7144a2403d81aa)) (q (w 0x168c2ec88dd05aa 0x13a427884670a66 0x9a40f6814500be 0x8640480208093) (w 0x189c05680e912b9 0xa407c405f8116 0x6d416583eb0356 0xca2014c37704be)))) (q (q (q (w 0x11c07c842306fa 0x14366804f00be 0x1b0436d862700de 0x16437286e10042) (w 0x4f40d387f8800b 0x9741a282e5005a 0xf04002845100f6 0x1b5437085f500b2)) (q (w 0x126c309868906c6 0xb601086c10daa 0x31404983630c41 0x35426589f10c26) (w 0x18fa027c4d10cce 0x17e1ae82590f02 0x12401d85530fad 0x18e42c5843107fa))) (q (q (w 0x9a4063805f077a 0xb0a01dc2d70f4a 0x49c17c854b0fae 0x8c070851d12da) (w 0x2a448287710532 0x1c042ab85b711a2 0x15fc29c850309e2 0xec0f485830af6)) (q (w 0x1641e080050656 0x1a7c3af82d70bea 0x31c0f6836f0db6 0x1b9413486e10f4a) (w 0xd8c01086c10d12 0x16016804f0c26 0x34c43b402d8ed2 0xa4c01683cf0052)))))) (q (q (q (q (q (w 0x17d430980050ff6 0x285403586268093 0x1dc05080cf08a2 0x23c04580470846) (w 0x16402486cd120e 0x184c3fd83630bea 0xb437280050dc2 0x1e1c01440498daa)) (q (w 0x76c00180b30596 0xfbc30987fb0bea 0xa60168049000a 0x2cc033806901f1) (w 0x184c1b181db00b2 0x17d401486cd120e 0x1241f7802d0dca 0x1a22002c0050dc2))) (q (q (w 0x1b040f280a5010e 0x21b448540298042 0x111c3f3801d0566 0xa414987df066e) (w 0x1b040f281010d9a 0x13b4081401d8042 0xaa2016c0bd018e 0xb4014801d0526)) (q (w 0x12743dd80ed08fe 0x17d41a38969069e 0x184c37083a70782 0x8436080050d66) (w 0x2414063836a800b 0x159200ec1ed029a 0x9b40a885bb02c2 0xedc1da84a704ca)))) (q (q (q (w 0x187c25487dd02d2 0xb5c1ab81ed018e 0xb6031883c8053 0x1774024c0590789) (w 0x13e00284d3002a 0x5ca018c0310d85 0x58202fc00501be 0x512033c2dd0e72)) (q (w 0x206429285510362 0x31c01d83490892 0xd2c161403b85ae 0xbec17c854b024e) (w 0xa64070851d0046 0x1c3405481450ee2 0x13c438085570b6e 0x15ec2bf85390a06))) (q (q (w 0x31c3d283930b06 0x12011c2d704d2 0x6cc01440698c96 0x87c48086790af6) (w 0xa605282d706ae 0x132c23c893f03a9 0x134c4c18293078a 0xa4c4f7406b8002)) (q (w 0x14269802e80df 0x17b408086b7009e 0x1a9c052805f04d2 0x20f2017c02100d2) (w 0x18c017867f00e2 0x1402f81010d6e 0xbe01080690d4e 0x1a34356803b0045))))) (q (q (q (q (w 0xb2011c0010d56 0x8c33e802b00e2 0x17c03480050042 0x6143414023805e) (w 0x1c4035402d814a 0xb6000802d0077 0x134c00a80490bcd 0xb401d8029009f)) (q (w 0xbc02f80050046 0xae44a787be8047 0xa616b842d0796 0x134c00a80490bd9) (w 0xbe0028021005b 0x5401dc0490be1 0x1de000806b89a6 0x134c00a80490bd5))) (q (q (w 0xd24224827c80f7 0xc2c1f980c10542 0x2940ef82d7038e 0xd5c05283b5006a) (w 0xbc03b807b09d6 0x4011805f00d2 0x4ec4d64023800a 0x1b2c1e582b901a2)) (q (w 0x12a43438071019a 0x1a6c00086d31092 0x1a43588269014a 0x134c02f80210d7e) (w 0x1ba017c0050046 0x7434381c7017a 0x29413484d3005e 0x1b4c03486b100be)))) (q (q (q (w 0x8c35f80050002 0x1d8406140058042 0x860558238803b 0x3a011c07f103d) (w 0x1a017c80111ae 0x2ec3094035800a 0x1400580cc80bf 0x37402e802280d3)) (q (w 0x8e00280bf0022 0x3dc06c804d0019 0xa5403c86c9020e 0x1405f801101ba) (w 0x89c0a489c2801b 0x17c360406f8456 0x25a4011405f800a 0x8e30985f506c6))) (q (q (w 0x87c461800d0be9 0xf3c3af86d50712 0x8c02f875f0daa 0x1c34440718c26) (w 0x1e325800500e2 0xf9a038c6ff07e9 0xc203bc3e90112 0x14065403183ca)) (q (w 0x1ee00280ee80f3 0x3d203fc00501e1 0x140864087800a 0x22e00280be8113) (w 0x2da049c005015d 0x140954095800a 0x286002811a812f 0x4ba052c0050245))))))) (q (q (q (q (q (q (w 0x140a040a9800a 0x2b600281428157 0x55203ec00500f9 0x140b140af800a) (w 0x2de00282248167 0x23205dc00502f5 0x140c5408d800a 0x2c600280b0817f)) (q (w 0x92060c0050341 0x140844025800a 0x4600280108187 0x182062c00501e5) (w 0x140054061800a 0x32e00281208017 0x29a04fc005013d 0x1402b40a7800a))) (q (q (w 0x7e002801e80af 0x2d204dc0050135 0x1d7c3534005800a 0x3363af86c0816b) (w 0x1ec062847f1261 0x202437040c58112 0x134c3af8068819f 0x1afc37080010da6)) (q (w 0x21fa034c687019e 0x149c03840cf8016 0x2e605c831080e3 0x34615280310225) (w 0x20404280430161 0x79a021c05d00b2 0x21444580b101fe 0x2cc02e80590086)))) (q (q (q (w 0x184c36085f503de 0x7cc1e680b88087 0x6ec4d482270892 0x1a540a887a503ca) (w 0x160c29c854305ae 0xd5c31f857b0e52 0x70c0584081818e 0x164029800f010a)) (q (w 0x32406c80450c76 0x1742d080810506 0x19e436a85f50022 0x1da007c6db0712) (w 0x1a4c19982d902ca 0x8a40d487dd0a66 0x26c2a481eb028e 0xb342228003002e))) (q (q (w 0xf9c2d383e90646 0x184c00783cf00ca 0xd5c06580690cf2 0xe9c36d812903ca) (w 0x1c35980c70712 0x2c41e400f8086 0xf2007c00f00c6 0xdd200bc0a50152)) (q (w 0x26a406d82630036 0x144c394899d0456 0x145c2a085110dfe 0x77c40b851b0b7a) (w 0x7ac05f401b829a 0x1d405e888b0452 0x1d6419c801b0506 0x77c40b85110dfe))))) (q (q (q (q (w 0xa9435986791186 0x5340038069004a 0x2fa01ec00f0daa 0xa54364801908f2) (w 0x31200cc07d00f2 0x2c200bc019002e 0x2fc04384790d92 0xf446180171116)) (q (w 0x1b5200bc613001e 0x6600b800f019a 0xb3402981250121 0x12c01f863b037a) (w 0x3640228003009a 0x441e780070192 0x26428640038b42 0x1e403d808903d6))) (q (q (w 0xc14180d5014a 0x230c30983a70bea 0x1acc36080c7001e 0xe00380170032) (w 0x139c00d40119012 0x53440b85110dfe 0x73c038401783be 0x5c14184cb088e)) (q (w 0x53405a88170a22 0x940b981df0cf2 0x3c000801109a6 0xec001800700d2) (w 0xc00084d3002a 0xc02786888007 0x25412f4003806a 0x27c03f40078126)))) (q (q (q (w 0xc365400f812a 0x1ca414481948023 0x23423f80ba802f 0x182a00cc00300fa) (w 0x1242f7401b8006 0x6342838096804b 0xf600186cc8077 0x12c424982bf09e9)) (q (w 0xec135879d033a 0x1aca01dc42d138a 0x1a2406380370046 0x173a01bc03d0086) (w 0x8201ec25f016e 0x8605380a10522 0xda003c0070079 0x9c0554037806a))) (q (q (w 0x8e401f808300ae 0x2340038115047a 0x8405380a1001e 0x2c403e8072800f) (w 0x11c03681b6801f 0x2c403e85a100ae 0x1b542fa808f074e 0x8c30983890226)) (q (w 0x8e0018043006e 0x9e011800b063d 0xc01389f10d69 0x1dfc01d83d6806f) (w 0x17342a885950b62 0x19c34a8151003a 0x25dc35380c705ae 0x1aa41e5842d09a6)))))) (q (q (q (q (q (w 0x1aac358867d0d5a 0x2c0008037004e 0x7600186790046 0x8c01880cf02e5) (w 0x4fc35f4027803a 0x2c00086d312ee 0x92008c6870022 0x5600184d3002a)) (q (w 0x96011800b12ed 0x22042ca82b70059 0x154c012806b0572 0x9c005801500c2) (w 0x8c000801d0022 0x134c014867e802b 0x54340868312ee 0x400e80270022))) (q (q (w 0x4600180230016 0x1f405680c1003d 0x4401080230016 0x1c4bb802a802b) (w 0x8c00083d10016 0x1842003c0030022 0x27dc373401d802a 0x1834307860902ae)) (q (w 0xae403080130c06 0x744bb801b085a 0x1c44b8015054a 0x8c000800b0022) (w 0x114c03e802e800f 0xa5445a400b88a2 0x22c005800d0032 0x33436a86130bea)))) (q (q (q (w 0x230c02f83890d12 0x2e01a80070d66 0x4099892f00a9 0x192c00180070016) (w 0x2d433e400d8016 0xe2432580510056 0xc003800b001a 0xca006c36f0017)) (q (w 0x205c2ba814b029a 0x18400985130aa6 0x1b6c34488c30072 0x77c1c482b90d3e) (w 0x1b8400282a5085a 0xc003800b0d9a 0xd0c21e800e8023 0x26414980d70082))) (q (q (w 0xa9400880a10072 0x1b3434f86db000a 0x2c00386e10712 0xf02002c6130006) (w 0x10b41d382e7068e 0x1406886cd0dc2 0xc006800b000e 0x24bc0008132800b)) (q (w 0x360018007000a 0xc00580070012 0x1400083668013 0x3e00380030012) (w 0x24007813f0015 0x7642cc806e8023 0x273400b85330a26 0xb4c16c84e309ba))))) (q (q (q (w 0x15c449a809d0146 0xd5c01882b900b6 0x3c10f8679001a 0x1400880c702b6) (w 0x3e00580070012 0x1434080c31079 0x16c41a40118006 0x2bc3d4879105ae)) (q (w 0x4cc00883cb09a6 0x1400680310002 0xc003800f0012 0x4cc24540098016) (w 0x2434184d30186 0x1c0028001001e 0x6 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h28 h32 h36 h44 h52 h58 h59 h64 h79 h100 h110 h112 h120 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,Z2639,(R Z3945 u14 14)⟩,⟨(R Z349 u69 69),(R Z1550 u96 96),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4057⟩,⟨(R u79 Z762 79),(R u37 Z1885 37),Z3437,(R u79 Z762 79)⟩,⟨Z1036,(R (R Z2166 u110 110) u122 122),Z3722,Z1036⟩⟩,⟨⟨(R u65 Z62 65),Z1352,(R u37 (R u21 Z2720 21) 37),Z3986⟩,⟨(R u12 Z473 12),(R u37 (R u1 Z1666 1) 37),(R u121 Z3150 121),(R Z4098 u60 60)⟩,⟨Z897,(R u101 Z1935 101),Z3524,Z897⟩,⟨(R u21 Z1081 21),Z2252,Z3784,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1393 u123 123),(R Z2801 u120 120),(R Z4010 u120 120)⟩,⟨(R u12 Z516 12),Z1732,(R u127 Z3246 127),(R Z4130 u60 60)⟩,⟨Z929,(R u101 Z1997 101),Z3617,Z929⟩,⟨(R u85 Z1157 85),(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z3835,(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1500,(R (R Z2881 u52 52) u64 64),Z4032⟩,⟨(R u16 (R u12 Z576 12) 16),Z1791,Z3323,(R (R Z4162 u60 60) u120 120)⟩,⟨Z972,(R u121 Z2093 121),Z3665,Z972⟩,⟨Z1214,Z2580,(R Z3899 u8 8),Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1312 u28 28) u58 58),(R Z2645 u123 123),(R Z3951 u14 14)⟩,⟨(R Z404 u80 80),(R u79 Z1591 79),(R (R Z3099 u122 122) u123 123),(R Z4062 u60 60)⟩,⟨Z830,(R u101 Z1891 101),Z3491,Z830⟩,⟨Z1040,Z2170,Z3746,Z1040⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1365 u28 28) u59 59),(R u101 (R u85 Z2746 85) 101),Z3995⟩,⟨(R Z484 u14 14),(R u101 (R u65 Z1692 65) 101),(R (R Z3179 u58 58) u64 64),Z4116⟩,⟨Z903,(R Z1957 u110 110),Z3566,Z903⟩,⟨(R u85 Z1106 85),Z2276,Z3792,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1435,Z2812,Z4014⟩,⟨Z528,Z1757,(R u127 (R (R Z3260 u111 111) u123 123) 127),Z4143⟩,⟨Z941,(R u36 Z2017 36),Z3635,Z941⟩,⟨(R u85 Z1167 85),Z2488,Z3866,(R u85 Z1167 85)⟩⟩,⟨⟨Z285,(R u32 Z1513 32),(R u57 Z2924 57),Z4039⟩,⟨(R u79 Z645 79),(R Z1813 u100 100),Z3331,(R u79 Z645 79)⟩,⟨Z983,(R u121 Z2106 121),Z3690,Z983⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2591 u122 122),(R Z3905 u8 8),(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1326,Z2682,(R (R Z3957 u14 14) u120 120)⟩,⟨(R u65 Z441 65),(R u127 Z1597 127),Z3105,Z4083⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),Z3508,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1061 85),(R (R Z2194 u44 44) u59 59),Z3773,(R u85 Z1061 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1372,Z2767,Z4001⟩,⟨Z502,Z1712,(R (R Z3184 u58 58) u64 64),(R Z4120 u120 120)⟩,⟨Z920,(R u37 Z1961 37),Z3572,Z920⟩,⟨(R u85 Z1110 85),(R u101 Z2322 101),Z3826,(R u85 Z1110 85)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1446 u76 76) u96 96),(R u127 Z2849 127),Z4021⟩,⟨Z554,Z1765,(R u127 (R u112 Z3293 112) 127),Z4148⟩,⟨Z954,(R u112 Z2052 112),Z3652,Z954⟩,⟨Z1180,Z2537,Z3875,Z1180⟩⟩,⟨⟨Z291,Z1533,(R u57 Z2928 57),Z4044⟩,⟨Z651,(R u36 Z1822 36),Z3339,Z651⟩,⟨(R (R Z1011 u28 28) u52 52),Z2135,Z3710,(R (R Z1011 u28 28) u52 52)⟩,⟨(R u57 Z1245 57),Z2613,(R Z3911 u8 8),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1338 u122 122),(R (R Z2699 u100 100) u120 120),Z3982⟩,⟨Z459,(R u32 (R u16 Z1614 16) 32),(R u121 Z3137 121),Z4093⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1908 37),Z3514,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R Z2219 u111 111) u123 123),Z3778,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1389 u123 123),Z2797,Z4006⟩,⟨(R Z507 u76 76),(R u36 Z1726 36),(R (R Z3207 u110 110) u122 122),Z4126⟩,⟨Z924,(R u101 Z1985 101),Z3579,Z924⟩,⟨Z1129,(R (R Z2351 u14 14) u48 48),Z3830,Z1129⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u85 Z1488 85),(R Z2855 u120 120),Z4027⟩,⟨(R Z562 u76 76),(R u36 Z1774 36),Z3318,(R Z4154 u120 120)⟩,⟨Z967,(R u57 Z2070 57),Z3658,Z967⟩,⟨(R u32 Z1193 32),(R (R Z2565 u52 52) u58 58),Z3879,(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z334 79),Z1545,(R u121 Z2941 121),Z4051⟩,⟨(R (R Z719 u80 80) u110 110),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3417,(R (R Z719 u80 80) u110 110)⟩,⟨Z1017,(R (R Z2143 u44 44) u58 58),Z3716,Z1017⟩,⟨(R u121 Z1268 121),(R (R Z2619 u52 52) u59 59),(R Z3941 u14 14),(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1296,(R Z2641 u123 123),(R Z3947 u14 14)⟩,⟨(R Z400 u80 80),Z1553,Z3096,Z4058⟩,⟨(R (R (R u79 Z773 79) u80 80) u111 111),(R u37 (R Z1888 u5 5) 37),Z3439,(R (R (R u79 Z773 79) u80 80) u111 111)⟩,⟨Z1037,(R Z2167 u122 122),Z3724,Z1037⟩⟩,⟨⟨(R u65 Z63 65),Z1358,(R u101 (R u85 Z2736 85) 101),Z3990⟩,⟨(R u12 Z474 12),(R u37 (R u1 Z1672 1) 37),Z3158,Z4099⟩,⟨Z898,(R u101 Z1937 101),Z3525,Z898⟩,⟨(R u21 Z1083 21),(R u112 Z2255 112),Z3786,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1422,(R Z2802 u120 120),(R Z4011 u60 60)⟩,⟨(R u12 Z520 12),Z1737,(R u127 Z3252 127),Z4131⟩,⟨Z930,(R u101 Z2000 101),Z3619,Z930⟩,⟨(R u85 Z1158 85),(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z3840,(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R u32 Z1504 32),(R (R Z2884 u52 52) u64 64),Z4034⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1808,Z3325,(R Z4163 u120 120)⟩,⟨Z980,(R u121 Z2096 121),Z3666,Z980⟩,⟨Z1220,Z2586,(R Z3900 u8 8),Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1314 u28 28) u58 58),(R Z2646 u123 123),(R Z3953 u14 14)⟩,⟨(R Z405 u80 80),(R u127 Z1592 127),(R (R Z3100 u122 122) u123 123),Z4063⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1894 101),Z3495,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1044 21),Z2188,Z3752,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1366 u28 28) u59 59),Z2753,Z3996⟩,⟨Z491,(R u101 (R u65 Z1698 65) 101),(R (R Z3180 u58 58) u64 64),Z4117⟩,⟨Z904,Z1958,Z3568,Z904⟩,⟨(R u85 Z1107 85),(R u37 Z2278 37),Z3820,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1441 u76 76) u96 96),Z2813,Z4017⟩,⟨Z532,Z1758,(R u127 (R (R Z3262 u111 111) u123 123) 127),(R Z4144 u120 120)⟩,⟨Z944,(R u36 Z2023 36),Z3641,Z944⟩,⟨(R u85 Z1168 85),(R u57 Z2490 57),Z3868,(R u85 Z1168 85)⟩⟩,⟨⟨Z286,(R u32 Z1515 32),(R u57 Z2925 57),Z4040⟩,⟨(R u79 Z647 79),(R Z1814 u100 100),Z3333,(R u79 Z647 79)⟩,⟨Z985,(R u121 Z2109 121),Z3696,Z985⟩,⟨Z1235,(R Z2592 u122 122),(R Z3907 u8 8),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1328,Z2688,(R (R Z3958 u14 14) u60 60)⟩,⟨(R u65 Z447 65),(R u127 (R u79 Z1598 79) 127),(R u57 Z3111 57),Z4084⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,Z3509,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1065 85),(R (R Z2195 u44 44) u59 59),Z3774,(R u85 Z1065 85)⟩⟩,⟨⟨Z87,Z1373,Z2768,Z4002⟩,⟨Z503,(R u36 Z1723 36),Z3193,(R Z4121 u60 60)⟩,⟨Z921,(R u37 Z1969 37),Z3574,Z921⟩,⟨(R u85 Z1111 85),(R (R Z2325 u110 110) u111 111),Z3827,(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u85 Z1475 85),(R u127 Z2850 127),Z4023⟩,⟨(R u79 Z555 79),(R u36 Z1770 36),(R u127 (R u112 Z3296 112) 127),(R Z4150 u120 120)⟩,⟨Z956,(R (R Z2060 u100 100) u120 120),Z3653,Z956⟩,⟨Z1182,Z2541,Z3876,Z1182⟩⟩,⟨⟨Z293,Z1536,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4046 u120 120)⟩,⟨(R Z669 u69 69),(R u36 Z1825 36),Z3341,(R Z669 u69 69)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z3712,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 Z1248 57),(R (R Z2615 u52 52) u59 59),(R (R Z3914 u8 8) u120 120),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1339 u122 122),(R u37 (R u21 Z2710 21) 37),Z3983⟩,⟨(R u12 Z462 12),(R u32 (R u16 Z1620 16) 32),(R u121 Z3138 121),(R Z4095 u120 120)⟩,⟨Z883,(R u37 Z1910 37),Z3515,Z883⟩,⟨Z1076,(R (R Z2221 u111 111) u123 123),Z3780,Z1076⟩⟩,⟨⟨(R u1 Z103 1),(R Z1390 u123 123),Z2798,Z4007⟩,⟨(R Z509 u76 76),(R u36 Z1727 36),(R (R Z3209 u110 110) u122 122),Z4127⟩,⟨Z925,(R u101 Z1987 101),Z3614,Z925⟩,⟨(R u21 Z1130 21),(R (R Z2353 u14 14) u48 48),Z3831,(R u21 Z1130 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u85 Z1490 85),Z2862,Z4028⟩,⟨(R u16 (R u12 Z566 12) 16),(R u36 Z1775 36),Z3319,(R Z4156 u60 60)⟩,⟨Z969,(R u57 Z2074 57),Z3660,Z969⟩,⟨Z1195,(R Z2566 u58 58),Z3881,Z1195⟩⟩,⟨⟨(R u79 Z335 79),Z1546,(R u121 Z2942 121),Z4052⟩,⟨(R (R Z720 u80 80) u110 110),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3432,(R (R Z720 u80 80) u110 110)⟩,⟨Z1019,Z2152,Z3718,Z1019⟩,⟨(R u121 Z1271 121),Z2626,(R Z3942 u14 14),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1310 u28 28) u58 58),(R Z2642 u123 123),(R Z3948 u14 14)⟩,⟨(R Z401 u80 80),(R u32 Z1554 32),Z3097,Z4059⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u101 Z1889 101),Z3447,(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1038,(R (R Z2168 u110 110) u122 122),Z3742,Z1038⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1363 u28 28) u59 59),(R u101 (R u85 Z2742 85) 101),Z3991⟩,⟨(R u12 Z475 12),(R u37 (R u1 Z1677 1) 37),Z3166,Z4100⟩,⟨Z899,(R u101 Z1938 101),Z3563,Z899⟩,⟨(R u85 Z1103 85),(R u112 Z2261 112),Z3789,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1424,(R Z2803 u120 120),(R Z4012 u60 60)⟩,⟨(R u12 Z521 12),Z1755,(R u127 (R (R Z3258 u111 111) u123 123) 127),Z4141⟩,⟨Z932,(R Z2009 u111 111),Z3620,Z932⟩,⟨(R u85 Z1159 85),(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z3854,(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z1507,(R (R Z2885 u52 52) u64 64),Z4036⟩,⟨Z618,Z1810,Z3327,(R Z4165 u60 60)⟩,⟨Z981,(R u121 Z2100 121),Z3668,Z981⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2588 u122 122),(R Z3901 u8 8),(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1316,Z2675,(R Z3954 u14 14)⟩,⟨Z429,(R u127 (R u79 Z1595 79) 127),(R (R Z3101 u122 122) u123 123),Z4081⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1895 101),Z3501,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2191 u44 44) u59 59),Z3756,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1367 u59 59),Z2764,Z3997⟩,⟨Z492,(R u101 (R u65 Z1703 65) 101),(R (R Z3181 u58 58) u64 64),Z4118⟩,⟨Z906,(R u37 Z1959 37),Z3569,Z906⟩,⟨(R u85 Z1108 85),(R u37 Z2291 37),Z3823,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1443 u76 76) u96 96),Z2816,Z4018⟩,⟨(R u79 Z550 79),(R Z1760 u100 100),(R u127 (R (R Z3263 u111 111) u123 123) 127),(R Z4145 u60 60)⟩,⟨Z945,(R (R Z2035 u8 8) u48 48),Z3644,Z945⟩,⟨(R u85 Z1170 85),Z2511,Z3873,(R u85 Z1170 85)⟩⟩,⟨⟨Z287,Z1518,(R u57 Z2926 57),Z4042⟩,⟨(R u79 Z648 79),(R Z1815 u100 100),Z3335,(R u79 Z648 79)⟩,⟨Z989,Z2112,Z3707,Z989⟩,⟨(R u57 Z1239 57),(R Z2593 u122 122),(R Z3908 u8 8),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1336 u122 122),(R (R Z2696 u100 100) u120 120),(R Z3959 u14 14)⟩,⟨(R u65 Z450 65),(R u127 (R u79 Z1599 79) 127),(R u57 Z3112 57),Z4088⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),Z3510,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1066 85),Z2205,Z3775,(R u85 Z1066 85)⟩⟩,⟨⟨Z88,Z1375,Z2770,Z4003⟩,⟨Z504,(R u36 Z1724 36),(R (R Z3205 u110 110) u122 122),Z4122⟩,⟨Z922,(R u37 Z1970 37),Z3577,Z922⟩,⟨(R u85 Z1112 85),Z2335,Z3828,(R u85 Z1112 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1481 85),Z2851,Z4024⟩,⟨(R u79 Z556 79),(R u36 Z1771 36),(R u112 Z3302 112),(R Z4151 u60 60)⟩,⟨Z957,Z2064,Z3654,Z957⟩,⟨Z1189,(R (R Z2562 u52 52) u58 58),Z3877,Z1189⟩⟩,⟨⟨(R u79 Z331 79),Z1543,(R u121 Z2939 121),(R Z4047 u60 60)⟩,⟨Z703,(R u36 Z1831 36),Z3401,Z703⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),Z3713,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u57 Z1251 57),(R (R Z2616 u52 52) u59 59),(R (R Z3915 u8 8) u60 60),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1340 u122 122),(R u37 (R u21 Z2716 21) 37),Z3984⟩,⟨(R u12 Z463 12),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u127 (R u121 Z3143 121) 127),(R Z4096 u120 120)⟩,⟨Z894,(R u101 Z1932 101),Z3517,Z894⟩,⟨(R u21 Z1077 21),(R (R Z2222 u111 111) u123 123),Z3782,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1391 u123 123),Z2799,Z4008⟩,⟨Z512,(R u36 Z1728 36),(R (R Z3210 u110 110) u122 122),Z4128⟩,⟨Z926,(R u101 Z1988 101),Z3615,Z926⟩,⟨(R u21 Z1140 21),(R (R (R Z2406 u15 15) u48 48) u63 63),Z3832,(R u21 Z1140 21)⟩⟩,⟨⟨Z173,(R u85 Z1493 85),Z2875,(R Z4030 u120 120)⟩,⟨(R u12 Z567 12),Z1782,Z3321,(R Z4157 u60 60)⟩,⟨Z970,(R u57 Z2076 57),Z3661,Z970⟩,⟨(R u32 Z1197 32),(R (R Z2567 u52 52) u58 58),(R (R Z3896 u8 8) u14 14),(R u32 Z1197 32)⟩⟩,⟨⟨(R u79 Z343 79),(R Z1547 u96 96),(R u121 Z2943 121),Z4054⟩,⟨(R (R Z723 u80 80) u110 110),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3433,(R (R Z723 u80 80) u110 110)⟩,⟨Z1026,Z2158,Z3719,Z1026⟩,⟨(R u121 Z1274 121),Z2627,(R Z3943 u14 14),(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1311 u28 28) u58 58),(R Z2644 u123 123),(R Z3950 u14 14)⟩,⟨(R Z403 u80 80),(R u32 Z1558 32),Z3098,(R Z4061 u120 120)⟩,⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R u101 Z1890 101),Z3488,(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1039,(R (R Z2169 u110 110) u122 122),Z3745,Z1039⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1364 u28 28) u59 59),(R u101 (R u85 Z2745 85) 101),Z3992⟩,⟨Z479,(R u37 (R u1 Z1678 1) 37),Z3178,Z4114⟩,⟨Z901,(R u101 Z1941 101),Z3564,Z901⟩,⟨(R u85 Z1104 85),(R (R Z2273 u76 76) u100 100),Z3791,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1429,Z2806,Z4013⟩,⟨(R u12 Z522 12),Z1756,(R u127 (R Z3259 u123 123) 127),Z4142⟩,⟨Z936,Z2011,Z3632,Z936⟩,⟨(R u85 Z1166 85),(R u112 (R (R Z2487 u80 80) u110 110) 112),Z3861,(R u85 Z1166 85)⟩⟩,⟨⟨Z284,(R u32 Z1511 32),(R u57 Z2923 57),Z4037⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1811,Z3328,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z982,(R u121 Z2102 121),Z3670,Z982⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z2589 u122 122),(R Z3902 u8 8),(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1325,Z2677,(R Z3955 u14 14)⟩,⟨(R u65 Z434 65),(R u79 Z1596 79),(R (R Z3102 u122 122) u123 123),Z4082⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),Z3505,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1060 85),(R (R Z2193 u44 44) u59 59),Z3763,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1368,Z2765,Z3998⟩,⟨Z495,(R u101 (R u65 Z1704 65) 101),(R Z3183 u58 58),Z4119⟩,⟨Z908,(R u37 Z1960 37),Z3570,Z908⟩,⟨(R u85 Z1109 85),(R u101 Z2320 101),Z3825,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1445 u76 76) u96 96),(R Z2832 u63 63),Z4020⟩,⟨(R u79 Z551 79),(R Z1761 u100 100),(R u127 Z3291 127),Z4146⟩,⟨Z946,(R u112 Z2046 112),Z3651,Z946⟩,⟨(R u85 Z1171 85),(R u121 Z2516 121),Z3874,(R u85 Z1171 85)⟩⟩,⟨⟨Z288,Z1532,(R u57 Z2927 57),Z4043⟩,⟨Z650,(R u36 Z1819 36),Z3337,Z650⟩,⟨Z992,Z2117,Z3708,Z992⟩,⟨(R u57 Z1242 57),Z2594,(R Z3910 u8 8),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,(R Z1337 u122 122),(R (R Z2698 u100 100) u120 120),Z3981⟩,⟨Z455,(R u32 (R u16 Z1609 16) 32),(R u127 (R u121 Z3132 121) 127),Z4090⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),Z3512,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1069 85),(R (R Z2217 u111 111) u123 123),Z3776,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1384,Z2796,Z4004⟩,⟨Z505,(R u36 Z1725 36),(R Z3206 u122 122),Z4125⟩,⟨Z923,(R u37 Z1972 37),Z3578,Z923⟩,⟨Z1128,Z2346,Z3829,Z1128⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1482 85),(R u127 Z2852 127),Z4026⟩,⟨(R u79 Z557 79),(R u36 Z1773 36),Z3317,Z4152⟩,⟨Z959,(R u57 Z2067 57),Z3656,Z959⟩,⟨(R u32 Z1191 32),(R (R Z2563 u52 52) u58 58),Z3878,(R u32 Z1191 32)⟩⟩,⟨⟨Z333,Z1544,(R u121 Z2940 121),Z4048⟩,⟨(R Z718 u80 80),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3410,(R Z718 u80 80)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2141 u44 44) u58 58),Z3715,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u121 Z1265 121),(R (R Z2618 u52 52) u59 59),(R Z3916 u8 8),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1341,(R u37 (R u21 Z2719 21) 37),Z3985⟩,⟨Z469,Z1659,(R u127 (R u121 Z3144 121) 127),(R Z4097 u60 60)⟩,⟨Z896,(R u101 Z1934 101),Z3521,Z896⟩,⟨(R u21 Z1080 21),(R u112 Z2250 112),Z3783,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1392 u123 123),(R Z2800 u120 120),(R Z4009 u120 120)⟩,⟨(R u12 Z515 12),Z1729,(R u127 Z3239 127),(R Z4129 u120 120)⟩,⟨Z927,(R u101 Z1996 101),Z3616,Z927⟩,⟨(R u21 Z1142 21),(R u112 Z2478 112),Z3833,(R u21 Z1142 21)⟩⟩,⟨⟨Z179,Z1496,(R (R Z2880 u52 52) u64 64),(R Z4031 u60 60)⟩,⟨(R u16 (R u12 Z570 12) 16),Z1785,Z3322,Z4158⟩,⟨Z971,(R u57 Z2080 57),Z3663,Z971⟩,⟨(R u32 Z1200 32),Z2579,(R Z3898 u8 8),(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z346 79),(R Z1548 u96 96),(R u121 Z2944 121),Z4055⟩,⟨(R u79 Z761 79),(R u37 Z1876 37),Z3436,(R u79 Z761 79)⟩,⟨Z1029,(R (R Z2164 u110 110) u122 122),Z3721,Z1029⟩,⟨(R u121 Z1277 121),Z2630,(R Z3944 u14 14),(R u121 Z1277 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

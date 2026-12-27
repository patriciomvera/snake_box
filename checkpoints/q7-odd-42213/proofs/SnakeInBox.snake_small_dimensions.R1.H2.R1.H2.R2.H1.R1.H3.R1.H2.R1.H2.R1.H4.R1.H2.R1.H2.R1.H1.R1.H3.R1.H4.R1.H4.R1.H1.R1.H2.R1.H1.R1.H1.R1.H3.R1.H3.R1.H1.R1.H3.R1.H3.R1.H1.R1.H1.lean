import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2754684 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148170899) (lf 14832853147) (lf 141304359002353)) (node (lf 97316511015053) (lf 1432213954964701238) (lf 53332622835744) (lf 3244337)) (node (lf 55528894308389) (lf 5369266184) (lf 139104396091621) (lf 1376296)) (node (lf 1532079) (lf 1080987069898653840) (lf 2023603) (lf 1532079))) (node (node (lf 13221568645) (lf 9002839869819446395028) (lf 15101305051) (lf 3260675)) (node (lf 7748434236364146507923) (lf 140200551833775) (lf 59930162274341) (lf 3227973)) (node (lf 1026915284316102788) (lf 14832771277) (lf 69826572574767) (lf 131952670539816)) (node (lf 3288719399) (lf 46734814781461) (lf 17114783927) (lf 3288719399))) (node (node (lf 13355835527) (lf 7010591510958326464662) (lf 53332690034775) (lf 3211543)) (node (lf 1252030384766599174) (lf 6778560517) (lf 56631493189671) (lf 3178845)) (node (lf 100616656707719) (lf 7449731087) (lf 1144046262788145326) (lf 139650191573046)) (node (lf 16040583343) (lf 52232641470535) (lf 17114816699) (lf 16040583343))) (node (node (lf 13758505101) (lf 4228341787) (lf 140202833862863) (lf 3227941)) (node (lf 14832328845) (lf 56630687883271) (lf 132506789404841) (lf 3244399)) (node (lf 26391030824968) (lf 6510223437) (lf 9445818463007429755056) (lf 139653010145376)) (node (lf 132503030833321) (lf 9076798002144061472918) (lf 1139548161054703836) (lf 132503030833321)))) (node (node (node (lf 1106053) (lf 1482805) (lf 53332555817045) (lf 17249067249)) (node (lf 936845489248239752) (lf 1564859) (lf 1153045214564942032) (lf 3277107)) (node (lf 55528894275589) (lf 1695949) (lf 139104396091565) (lf 1753174)) (node (lf 4094042157) (lf 5704933395) (lf 1859795) (lf 4094042157))) (node (node (lf 13221666949) (lf 34638307680295) (lf 123709890928845) (lf 3350935)) (node (lf 1243022085866012676) (lf 12752191664) (lf 59380406452260) (lf 3227975)) (node (lf 56628003282983) (lf 13758931085) (lf 13503584177088541343790) (lf 117659824472116)) (node (lf 3154436111) (lf 46734747664404) (lf 2056315) (lf 3154436111))) (node (node (lf 7305658333200028598407) (lf 9076653869361651826838) (lf 69825498701903) (lf 3326231)) (node (lf 118209782145171) (lf 125908377247941) (lf 56631426072614) (lf 3318163)) (node (lf 127005338427527) (lf 16040730831) (lf 62129856716849) (lf 131955623329876)) (node (lf 62125695688745) (lf 51682885648454) (lf 68727732019293) (lf 62125695688745))) (node (node (lf 1216014783430647814) (lf 16845856923) (lf 17114587355) (lf 3211559)) (node (lf 14765162636) (lf 127007486173319) (lf 1941613) (lf 3252619)) (node (lf 128105521225897) (lf 6510223377) (lf 811091) (lf 139653278580836)) (node (lf 16174686377) (lf 15034163414) (lf 69827243532351) (lf 16174686377)))) (node (node (node (lf 2483101701) (lf 32988906012708) (lf 68725987057749) (lf 17249050849)) (node (lf 3422724115) (lf 17114325175) (lf 6913040483) (lf 3326269)) (node (lf 125905692598437) (lf 5436448837) (lf 1080994217999302828) (lf 1966192)) (node (lf 7315365933) (lf 12470404365078758055954) (lf 16980549861) (lf 7315365933))) (node (node (lf 4764803079) (lf 34088551858214) (lf 15101305037) (lf 3293453)) (node (lf 117110136283283) (lf 140750240546992) (lf 9003074085041039229092) (lf 3195211)) (node (lf 56628540203047) (lf 5436465223) (lf 132507192058031) (lf 131953475846196)) (node (lf 4058562945784431820814) (lf 121510330671253) (lf 8523833435) (lf 4058562945784431820814))) (node (node (lf 2751537159) (lf 12416639145) (lf 12913288357932669026382) (lf 3326235)) (node (lf 118209782145159) (lf 1630279) (lf 9076870068535266394310) (lf 3309923)) (node (lf 1384489) (lf 16040845519) (lf 508967238280806448) (lf 126458199326806)) (node (lf 62125695639569) (lf 122610110881991) (lf 68727664902236) (lf 62125695639569))) (node (node (lf 11745222791) (lf 1423171021246464044) (lf 9371954918371161194702) (lf 3326247)) (node (lf 122058542629006) (lf 126458200121478) (lf 68727060930637) (lf 3342715)) (node (lf 8560118009301034123400) (lf 132506252353743) (lf 2023669) (lf 139654083887216)) (node (lf 3691421747) (lf 6241869907) (lf 69827176415294) (lf 3691421747)))) (node (node (node (lf 4630683653) (lf 101716973625493) (lf 12839492374438441861196) (lf 3187075)) (node (lf 5570224147) (lf 12819325111) (lf 1876069) (lf 3326271)) (node (lf 99517413499013) (lf 7315497029) (lf 69826572574823) (lf 117659019165736)) (node (lf 11611185293) (lf 14698602707) (lf 16443547829) (lf 11611185293))) (node (node (lf 11208302727) (lf 101717107957927) (lf 16980353237) (lf 3227925)) (node (lf 117110136283269) (lf 6778626117) (lf 9003074085041038983332) (lf 3342667)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 140203773452495) (lf 125356540198966)) (node (lf 16040468655) (lf 9002984002601856041108) (lf 17114833147) (lf 16040468655))) (node (node (lf 92368171745412) (lf 4228358203) (lf 15101321435) (lf 3293473)) (node (lf 1269907) (lf 6912925767) (lf 9076870068535266164902) (lf 3309933)) (node (lf 26940786647049) (lf 1712209) (lf 132507057660081) (lf 125359358771296)) (node (lf 132503030849705) (lf 9076798002144061571270) (lf 9445872513900345131228) (lf 132503030849705))) (node (node (lf 1187857) (lf 1564735) (lf 53332689952801) (lf 3260715)) (node (lf 1351717) (lf 5436383241) (lf 68726792429613) (lf 123154966773776)) (node (lf 483375) (lf 123709085556881) (lf 2007219) (lf 483375)) (node (lf 3691405331) (lf 8255168603) (lf 9445881521099733975230) (lf 3691405331))))) (node (node (node (node (lf 155653) (lf 12550856883) (lf 14967070875) (lf 141304359002337)) (node (lf 792713258540826760) (lf 1432213954964701230) (lf 53332488618016) (lf 3260721)) (node (lf 55528088969221) (lf 647245) (lf 132507057823949) (lf 1474612)) (node (lf 12483674284) (lf 1728595) (lf 2056419) (lf 12483674284))) (node (node (lf 11074117765) (lf 1098977826827436180) (lf 139103053766869) (lf 3293443)) (node (lf 1220629) (lf 17114325175) (lf 59380406698052) (lf 3293509)) (node (lf 1368103) (lf 15906513101) (lf 69826438291535) (lf 139649252048936)) (node (lf 4228259887) (lf 51132995510293) (lf 16577781975) (lf 4228259887))) (node (node (lf 11208417415) (lf 9076653869361651925158) (lf 69825498701915) (lf 3227927)) (node (lf 1252047976952643590) (lf 55531042086981) (lf 61029808136231) (lf 3277149)) (node (lf 127005875314855) (lf 4058707078566841466894) (lf 1974385) (lf 117661971955796)) (node (lf 16040452239) (lf 52232641470487) (lf 16846119099) (lf 16040452239))) (node (node (lf 11610988677) (lf 8254906427) (lf 15101321423) (lf 3260709)) (node (lf 10335977612) (lf 12027736550504854511622) (lf 132506789388457) (lf 3285391)) (node (lf 101716705222821) (lf 7583965261) (lf 1007715) (lf 126459138850916)) (node (lf 11879686289) (lf 9076798001593970114710) (lf 1153060609204256988) (lf 11879686289)))) (node (node (node (lf 9798992004) (lf 33538661834773) (lf 68725987057755) (lf 17249067233)) (node (lf 1204243) (lf 17114325179) (lf 1153045214564909264) (lf 3178813)) (node (lf 10773348923201055662084) (lf 1794255) (lf 139104127590605) (lf 1835104)) (node (lf 7315267629) (lf 6107619411) (lf 1859763) (lf 7315267629))) (node (node (lf 13221798021) (lf 34638307680279) (lf 139103322218709) (lf 3178761)) (node (lf 1243039678052057092) (lf 140750240546992) (lf 130307766132933) (lf 3293511)) (node (lf 30239321546759) (lf 15906611405) (lf 13503584176538181550126) (lf 123157382692916)) (node (lf 7449468967) (lf 50583239688212) (lf 8523849851) (lf 7449468967))) (node (node (lf 1122313) (lf 9076653868811560468630) (lf 69825364451415) (lf 3162395)) (node (lf 12282159239) (lf 125908377182341) (lf 60480052314150) (lf 3342687)) (node (lf 127005875298439) (lf 14966972615) (lf 62129722499121) (lf 138552693194836)) (node (lf 62125695688721) (lf 51682885648406) (lf 68727732019261) (lf 62125695688721))) (node (node (lf 9731956871) (lf 1126004372998078618) (lf 14967038159) (lf 3227943)) (node (lf 104463940632718) (lf 127008023044231) (lf 68727060930661) (lf 3187075)) (node (lf 6789194545579406164104) (lf 7583965201) (lf 811059) (lf 138553901154406)) (node (lf 16174686353) (lf 15034163412) (lf 69826438225983) (lf 16174686353)))) (node (node (node (lf 4630585349) (lf 32988906012692) (lf 68725987057741) (lf 17248952545)) (node (lf 5570207763) (lf 1564847) (lf 194620404039779) (lf 3211583)) (node (lf 99517145063557) (lf 6241787981) (lf 1135039063399170220) (lf 2064508)) (node (lf 3984766962290204639244) (lf 14430150867) (lf 16980549845) (lf 3984766962290204639244))) (node (node (lf 2617434119) (lf 34088551858198) (lf 16980386013) (lf 3244303)) (node (lf 12147925125) (lf 17181376688) (lf 8707908163813707907236) (lf 3244363)) (node (lf 56628003266567) (lf 6376005711) (lf 140203907735759) (lf 138550545711156)) (node (lf 11879702695) (lf 9003002018649834406084) (lf 8523833403) (lf 11879702695))) (node (node (lf 2751537157) (lf 12416622761) (lf 12913288357382577635406) (lf 3178785)) (node (lf 155035032051730) (lf 5839118407) (lf 9076870068535266394278) (lf 3342691)) (node (lf 26940786663461) (lf 14966972559) (lf 62129789599792) (lf 131955757547606)) (node (lf 11215841098488869093392) (lf 119311441649815) (lf 68727664902204) (lf 11215841098488869093392))) (node (node (lf 13892706439) (lf 1423205656064114740) (lf 1843297) (lf 3162411)) (node (lf 122058542596238) (lf 5436399685) (lf 68727060930605) (lf 1179664)) (node (lf 8560118009301034107016) (lf 123709085573265) (lf 2056437) (lf 139654889193596)) (node (lf 3959857203) (lf 8255152219) (lf 69826371108926) (lf 3959857203)))) (node (node (node (lf 4630814725) (lf 828761849185206420) (lf 12839492372788973043788) (lf 3195139)) (node (lf 3025491222364862709779) (lf 140200551866551) (lf 59930162520133) (lf 3350935)) (node (lf 125906229502117) (lf 7315628109) (lf 62129856897103) (lf 123156577386536)) (node (lf 15906218149) (lf 14430134419) (lf 16443416757) (lf 15906218149))) (node (node (lf 13355786375) (lf 105015777091735) (lf 16980353229) (lf 3277077)) (node (lf 1237015) (lf 5167947781) (lf 1892455) (lf 3178833)) (node (lf 10847144912193109417990) (lf 5302181903) (lf 140203773452463) (lf 126456051843126)) (node (lf 12819226791) (lf 9003002017000365523092) (lf 16980599003) (lf 12819226791))) (node (node (lf 1207006484530044932) (lf 4094124083) (lf 123710025162959) (lf 3326241)) (node (lf 1532059) (lf 5839052807) (lf 9076870067985174806694) (lf 3342701)) (node (lf 26391030841380) (lf 6510223439) (lf 9445818464107210014928) (lf 126458870415456)) (node (lf 11879702673) (lf 8191327264458147414166) (lf 1153060609606975724) (lf 11879702673))) (node (node (lf 26940249612297) (lf 69823216705591) (lf 53332555735073) (lf 3309867)) (node (lf 29140078370853) (lf 5369282628) (lf 13429734148748914294828) (lf 125353990062096)) (node (lf 163831125229612) (lf 132506252353681) (lf 2056439) (lf 163831125229612)) (node (lf 11289668611578937106450) (lf 6376087579) (lf 9445881521099197104318) (lf 11289668611578937106450))))) (node (node (node (node (lf 155655) (lf 12282388627) (lf 9224371956933029675162) (lf 17249067261)) (node (lf 936845489248256140) (lf 1432213954964668462) (lf 1013431976714764496) (lf 3326257)) (node (lf 29140078338053) (lf 745551) (lf 132507057823917) (lf 1490998)) (node (lf 1417261) (lf 5839167571) (lf 2056403) (lf 1417261))) (node (node (lf 13221601413) (lf 1098979476296204436) (lf 14832853205) (lf 3318163)) (node (lf 46732801122323) (lf 17114325167) (lf 59380406698020) (lf 3162439)) (node (lf 30239724216359) (lf 14832738501) (lf 69826438291503) (lf 100067638165556)) (node (lf 7449485359) (lf 50583239802948) (lf 16577781943) (lf 7449485359))) (node (node (lf 13355901063) (lf 9076653869361651925142) (lf 53332690001999) (lf 3277079)) (node (lf 12282159251) (lf 55531042021381) (lf 60480052543558) (lf 3342685)) (node (lf 127004935774343) (lf 14027448519) (lf 62129856946257) (lf 125358553464916)) (node (lf 1450033) (lf 47834326425623) (lf 1144052860663316666) (lf 1450033))) (node (node (lf 13758472325) (lf 4501284810151336230938) (lf 17114603743) (lf 3309861)) (node (lf 14765211796) (lf 127008023109831) (lf 131957033582760) (lf 3309935)) (node (lf 101716168319113) (lf 62128917192781) (lf 1007699) (lf 131956697071716)) (node (lf 16174686381) (lf 123709622509781) (lf 2089087) (lf 16174686381)))) (node (node (node (lf 1089541) (lf 29140480991253) (lf 68725718605909) (lf 141304224686305)) (node (lf 1543675923) (lf 12819292335) (lf 1153045214430691536) (lf 3244349)) (node (lf 10773348927599370608644) (lf 14631420108) (lf 139104127590573) (lf 1867876)) (node (lf 4094009381) (lf 5839151123) (lf 1728691) (lf 4094009381))) (node (node (lf 1543577607) (lf 30239992635415) (lf 15101305045) (lf 3211529)) (node (lf 12147925139) (lf 17181425848) (lf 130307497435301) (lf 3342663)) (node (lf 56628540153895) (lf 15906480269) (lf 140203907735783) (lf 125356405981236)) (node (lf 4228243471) (lf 121510599237829) (lf 8389615707) (lf 4228243471))) (node (node (lf 22541129293831) (lf 12416639157) (lf 69825364418639) (lf 3195163)) (node (lf 14429642887) (lf 116561924366468) (lf 128108608413863) (lf 3162467)) (node (lf 819750800968704134) (lf 16040714439) (lf 62129789829200) (lf 139652204838996)) (node (lf 26941055115281) (lf 47834259308566) (lf 68727731888189) (lf 26941055115281))) (node (node (lf 11745239183) (lf 68723570860085) (lf 17114587351) (lf 3260711)) (node (lf 122056126677134) (lf 117661570228358) (lf 62129722662989) (lf 3219847)) (node (lf 8560118009301034123428) (lf 62128917192721) (lf 679987) (lf 139653412798566)) (node (lf 8855234388183685070992) (lf 1794139) (lf 69827176546398) (lf 8855234388183685070992)))) (node (node (node (lf 1409392645) (lf 29140413874196) (lf 68725718556749) (lf 1157564759124345056)) (node (lf 1812127763) (lf 17114325167) (lf 15504023779) (lf 3244351)) (node (lf 125906229469349) (lf 7315529805) (lf 1135037413527748780) (lf 2080894)) (node (lf 11879686309) (lf 14698586323) (lf 16980549813) (lf 11879686309))) (node (node (lf 4764917767) (lf 30239925518358) (lf 139103053717709) (lf 3293455)) (node (lf 14295408773) (lf 1613893) (lf 9003056068993060733092) (lf 3260747)) (node (lf 56628540137479) (lf 7449747535) (lf 140203907735727) (lf 139650057355316)) (node (lf 12819243183) (lf 8117540287063797563540) (lf 8255135803) (lf 12819243183))) (node (node (lf 2751602697) (lf 101717040857256) (lf 123710025195735) (lf 3211553)) (node (lf 155037179535378) (lf 6912860231) (lf 8781695141208057757862) (lf 3178861)) (node (lf 22542605918217) (lf 16040714383) (lf 62129655382064) (lf 138552827412566)) (node (lf 11216124826914795126800) (lf 135804250415255) (lf 68727664771132) (lf 11216124826914795126800))) (node (node (lf 13892968591) (lf 1423205656064114732) (lf 53332690051153) (lf 3195179)) (node (lf 19327623184) (lf 4765294601) (lf 62129722466349) (lf 116557896908816)) (node (lf 385069) (lf 132505178595473) (lf 2007267) (lf 385069)) (node (lf 3557187603) (lf 6241869851) (lf 9445881521099734106334) (lf 3557187603)))) (node (node (node (lf 10000343173) (lf 1098979476296319140) (lf 123709890978005) (lf 3227907)) (node (lf 12013723795) (lf 17114325179) (lf 59930162520101) (lf 3178821)) (node (lf 125906229436549) (lf 6241755149) (lf 62129856897071) (lf 125355600674856)) (node (lf 15906218125) (lf 1744981) (lf 17114783975) (lf 15906218125))) (node (node (lf 10134610055) (lf 101717107859607) (lf 9298167940976811344076) (lf 3293461)) (node (lf 47832446984211) (lf 6778691653) (lf 61029808365639) (lf 3211601)) (node (lf 100617059377319) (lf 7449862223) (lf 131407143362735) (lf 131953610063926)) (node (lf 11745419407) (lf 9003002018649834291348) (lf 16980598971) (lf 11745419407))) (node (node (lf 9731940485) (lf 8254890043) (lf 140202833862871) (lf 3178789)) (node (lf 1794203) (lf 6912794631) (lf 132506789404901) (lf 3162479)) (node (lf 22542538801160) (lf 7583965263) (lf 9445818464107210014896) (lf 131956428636256)) (node (lf 16174686383) (lf 9076798002144061571222) (lf 1153060609606975708) (lf 16174686383))) (node (node (lf 2951623176328392572936) (lf 69823216672815) (lf 53332622934096) (lf 3326251)) (node (lf 55528357437477) (lf 4698177544) (lf 13429788193594314162220) (lf 138548129792016)) (node (lf 1433773) (lf 1080987069898670284) (lf 2023651) (lf 1433773)) (node (lf 12282405043) (lf 4501428942933745877018) (lf 9445881518900173848766) (lf 12282405043))))) (node (node (node (node (lf 141838207991812) (lf 837769598330101906) (lf 1810525) (lf 141304358904033)) (node (lf 936845489248256136) (lf 12819325111) (lf 1153045214564942040) (lf 3162419)) (node (lf 55528894341157) (lf 181425459019852) (lf 139104396091597) (lf 1736788)) (node (lf 3288703013) (lf 6107603027) (lf 2056371) (lf 3288703013))) (node (node (lf 11074183301) (lf 1499191) (lf 16980353243) (lf 3326211)) (node (lf 46732801122309) (lf 17248493745) (lf 55531914428452) (lf 3211591)) (node (lf 25841275035655) (lf 15906480325) (lf 13503521126143398363182) (lf 116560312827956)) (node (lf 4228243495) (lf 50583239802900) (lf 16577650871) (lf 4228243495))) (node (node (lf 13356032135) (lf 9076626847213796245654) (lf 69825498701911) (lf 3293463)) (node (lf 14429642899) (lf 11953940565911115702276) (lf 60480052543526) (lf 3211615)) (node (lf 127005875364007) (lf 14966989007) (lf 62129856946225) (lf 126458065109076)) (node (lf 26941189333009) (lf 52232641372183) (lf 2072701) (lf 26941189333009))) (node (node (lf 918828891648401540) (lf 12550824091) (lf 14967070935) (lf 3326245)) (node (lf 14765211788) (lf 118211393151111) (lf 131957033566376) (lf 3342703)) (node (lf 128105521160357) (lf 7584096337) (lf 1007667) (lf 138553766936676)) (node (lf 11879653521) (lf 14564376788) (lf 69827243663455) (lf 11879653521)))) (node (node (node (lf 1409359877) (lf 33538661720085) (lf 53332555767885) (lf 17249050865)) (node (lf 1812111379) (lf 1564855) (lf 1859683) (lf 3309885)) (node (lf 99517413531813) (lf 1679437) (lf 139104127393965) (lf 1884262)) (node (lf 7315234853) (lf 6107586579) (lf 9224480056518695862450) (lf 7315234853))) (node (node (lf 2617319431) (lf 34638307581975) (lf 139103322218701) (lf 3260685)) (node (lf 14295408787) (lf 17181425840) (lf 9003074085041039229124) (lf 3162443)) (node (lf 56627600613383) (lf 1695823) (lf 132507192058063) (lf 126455917625396)) (node (lf 7449600047) (lf 119311307415701) (lf 8389615675) (lf 7449600047))) (node (node (lf 1140924423) (lf 101717107974313) (lf 12913153249393756520526) (lf 3277083)) (node (lf 14429905047) (lf 125358017388676) (lf 131407143297191) (lf 3228003)) (node (lf 1035923583082487942) (lf 13893165199) (lf 62129789829168) (lf 125358687682646)) (node (lf 62125695672361) (lf 51682885550102) (lf 68726792364093) (lf 62125695672361))) (node (node (lf 13892722831) (lf 68723570810925) (lf 17114587343) (lf 3309863)) (node (lf 122058542629014) (lf 126457663250566) (lf 62129722662957) (lf 3309947)) (node (lf 8560118005452542083208) (lf 101553901350691461298487312) (lf 67076786634802) (lf 138554572243056)) (node (lf 1466419) (lf 6376104027) (lf 69827176546366) (lf 1466419)))) (node (node (node (lf 2483200005) (lf 32988905898004) (lf 12839366271999406669900) (lf 3162371)) (node (lf 3422740499) (lf 2089151) (lf 15436906723) (lf 3277119)) (node (lf 125905424130181) (lf 6241755205) (lf 1957999) (lf 116559507521576)) (node (lf 15906250925) (lf 14295916691) (lf 16443547861) (lf 15906250925))) (node (node (lf 4765048839) (lf 34088551759894) (lf 14832804045) (lf 3178773)) (node (lf 14295670933) (lf 5704884293) (lf 9003074083391570215076) (lf 3293515)) (node (lf 10846928735012546469894) (lf 6375989319) (lf 132507191861423) (lf 123157516910646)) (node (lf 11879702671) (lf 9003002018649834406036) (lf 13946306041455445753914) (lf 11879702671))) (node (node (lf 9740061023700435124228) (lf 1531963) (lf 140202833862875) (lf 3244321)) (node (lf 155037179789339) (lf 5302181895) (lf 9076843046387410583718) (lf 3244397)) (node (lf 26940786663433) (lf 8781650092566125265038) (lf 132507192107185) (lf 139652339056726)) (node (lf 11879702697) (lf 122609976533143) (lf 68726725247036) (lf 11879702697))) (node (node (lf 927837190414786694) (lf 1423205656064065580) (lf 53332690051105) (lf 3244331)) (node (lf 19328139297) (lf 5436399625) (lf 68726792429645) (lf 117657408552976)) (node (lf 483373) (lf 132506252353741) (lf 2007251) (lf 483373)) (node (lf 3959873587) (lf 6376087635) (lf 9445881521099734106302) (lf 3959873587)))) (node (node (node (lf 11074084997) (lf 1098979476296319124) (lf 139103322218715) (lf 3252619)) (node (lf 12013756563) (lf 12819292335) (lf 55531981545509) (lf 3195205)) (node (lf 810742502202318980) (lf 14027432133) (lf 69826572574799) (lf 126455112319016)) (node (lf 1062946280693858444) (lf 51132995624981) (lf 17114783959) (lf 1062946280693858444))) (node (node (lf 11208351879) (lf 100617327796375) (lf 1826911) (lf 3326229)) (node (lf 47832446984199) (lf 5704818693) (lf 61029808365607) (lf 3162451)) (node (lf 127005338443943) (lf 6375989263) (lf 1080995317645164718) (lf 138550679928886)) (node (lf 16040452263) (lf 1761367) (lf 17114816731) (lf 16040452263))) (node (node (lf 11611021453) (lf 4228341811) (lf 15101321431) (lf 3195173)) (node (lf 14698373275) (lf 56630687948871) (lf 128108608659625) (lf 3211631)) (node (lf 26391030841352) (lf 62128917192783) (lf 9445818464106941382832) (lf 138553498501216)) (node (lf 11879686313) (lf 9076770979996205891734) (lf 1153060609606910172) (lf 11879686313))) (node (node (lf 2951695242168969052172) (lf 1432179320012849198) (lf 53332622934048) (lf 3178801)) (node (lf 29139809902597) (lf 5369282568) (lf 13429788191944442740780) (lf 139647641436176)) (node (lf 1532077) (lf 1080987069898670224) (lf 2023635) (lf 1532077)) (node (lf 12550840499) (lf 14967087323) (lf 9408965512754617893054) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf223bac2d90791 0x9223bbc2df088a 0x892120c2410b02 0x46410dc21b0af2) (w 0x44c10d42498166 0x16ac2f847798166 0x1df61c283ca8ef7 0xe923bfc19901c5)) (q (w 0x60a3c0c5d10aca 0x17c214ac28b052a 0xca403347838aca 0x178c2b985de8f0b) (w 0x13242b582348bbf 0x1e1e16c83ce8bc7 0x12ce25985750971 0x5ec13e81250461))) (q (q (w 0x187c32e86770216 0x1c30b861d0c32 0x16042c584d28973 0x1e2e28c85ee8f13) (w 0xed23c6c56d0795 0xeda1dac3bd0aee 0x7c411943bd8b0a 0x1e461c283a68f1f)) (q (w 0x17523c9c59f07b9 0x15fc1f047958b56 0x1b8c33643db87b6 0xa24149818287c3) (w 0x1e5e24884c48cdb 0x1e662dc86050bb9 0x17723cdc6ed0d61 0x16543cc479d8b72)))) (q (q (q (w 0x1e86301879c8f3f 0x129a3d1c2a30481 0xa8c12247a58ad2 0x94438047a78b42) (w 0x9123d5c7050f53 0x16ac2f647ad8b4e 0x1ec60f882148f5f 0xf243d9c5650bd9)) (q (w 0x1ede12987008f6b 0x176a3dcc5ab0bdd 0x1bb432647bb8b72 0x1ef632080c08c9b) (w 0x60a3dfc6410185 0x3c3d847c183be 0x6a411847c38022 0x7a415941a9835a))) (q (q (w 0x1f1e28085de8f8b 0x176a312c6250c8d 0x154a323c5790b0e 0x1b2435b47c98a32) (w 0x1f2e0bd83070cf6 0xcee19d83410f69 0x17721a0c1e90555 0x18a433e47b58b2a)) (q (w 0xe4c1db467d82f6 0x1f3e2d082448f9b 0x1f4614781410481 0x3ca3e9c3850751) (w 0x15ac25347d5852e 0x1f662de81828faf 0xeda321c6e90c85 0x19223edc4390b26))))) (q (q (q (q (w 0x6540c146498c52 0x10ec28385de8fbb 0x1f8606c80a08fbf 0x60a3f1c0af040a) (w 0x13ac386429b8536 0x1f9e20887128fcb 0x177a3f4c28f0489 0x16c42f847eb89d2)) (q (w 0x19ee33d817a8fdb 0x1fbe2c9842b0f41 0x1ed23f8c5190be5 0x7a42af47f38866) (w 0x124428c84c48feb 0x1f5623287d48fef 0x3ac1a5840308e1 0x170c2c7447181e6))) (q (q (w 0xc1c3cd86de8ff3 0x16e42fa47fb8a4e 0x1ffe02a86f28ffb 0x19dc400c6e90c39) (w 0x20043594803800e 0x842400c307000e 0x1ba4359480583e2 0x20262b184a4900f)) (q (w 0x1012405c4470791 0x12c2406c0dd084e 0x7c4118480f8a16 0x189e31486269023) (w 0xe94314c5690945 0x2056080815a9027 0xf2240bc2030305 0x16ac2e84819870a)))) (q (q (q (w 0x207608084a69037 0x120a40fc2870559 0x65c2ad482186ce 0x17040c148238abe) (w 0x209e15e83a4904b 0x187630f861d000d 0x187e0dd81b30555 0x6ee0dd81b3055d)) (q (w 0x15742af83230a29 0x20a606d80ee8a2b 0x1cb23fcc3990ff1 0xaf439c482b857a) (w 0x20be18c85d0905b 0x20c60a388170489 0x60a419c1fd0439 0x9e42f74835827e))) (q (q (w 0x20de0e285470552 0x39a41cc36705fd 0x200c0bd40e781b6 0x20ee1b382fa9007) (w 0x8c233bc67702f5 0x15942e8483d8ad6 0x158c251483f874e 0x1ace35983069083)) (q (w 0x210e1d285650ba9 0x1012422c5870445 0x16fc234884781ba 0x27e04f82069093) (w 0x17c2425c50d0961 0x103c1d2484d8ace 0x186430b8006909f 0x186606c80ee8c2f)))))) (q (q (q (q (q (w 0xaa2428c28f0551 0x2ec1e74853838a 0x215e101826a90ab 0x8d242cc5b90bed) (w 0x15b411a485b83e2 0x217e16584b490bb 0x17fa430c4eb0ba1 0x36407248638546)) (q (w 0x219e2b385d490cb 0xed2325c6eb0c95 0x111c39148698596 0x2bc3f0486b8e32) (w 0x1f8e1cb87e28fc3 0x20c043806106f9 0x21e06e80e48107 0x163a436c39307b9))) (q (q (w 0x174a134c26904ce 0x1b1a437c4f304de 0x114c3cdc3070f36 0x1de0de807688a7) (w 0xee2438c2b50769 0x15ac25248738726 0x15a42624875842a 0x87243cc3cd10ef)) (q (w 0x65c2ed8587032a 0x21ee28c85ec832b 0xf6243ec53b0305 0x11742fc487f88b6) (w 0x17e2440c5a70522 0xad425b488388ca 0x221e24884c6910b 0x87234fc6ed0d3d)))) (q (q (q (w 0x5fe0bf81ff0242 0x1502444c0f90435 0x664074488b869a 0x148c29287ca911b) (w 0x22462b484c8911f 0x7940ee881f0305 0xbdc2a9481f8566 0xacc0f2866c9127)) (q (w 0x117c2454895855a 0xdc422d848a912f 0x226e27585d29133 0x145c44ec2d109b5) (w 0x228627584a8913f 0x154451c36b0601 0xacc0f1866c914b 0xb6426448a7855a))) (q (q (w 0x145c26248a98922 0x22b644883cc9157 0x1844457c4330bb9 0x22ce14381829163) (w 0x90a135c0db04d5 0x21b245ac5a10522 0x7c10d486d87ca 0x28c44448b7803a)) (q (w 0x220630588809113 0xf2245cc0db01c9 0x22ee16c88919122 0x1d1a45ec5010bb5) (w 0xf3245fc7490a32 0x18443f948c185b2 0x1f760da87dc8fe7 0xacc10f822503fe))))) (q (q (q (q (w 0x230e28c87ae844b 0x872462c4db09c9 0x1232463c5750b16 0x189c00348c98646) (w 0x13742d184d68c4f 0x15418048cb892a 0x233e13c82ac919b 0x91a468c36b0aa9)) (q (w 0x74437f48d38296 0xb6426548d58ee2 0x236603680f291af 0x88214dc2a10535) (w 0x1f22150c599023a 0x9e412047c986d6 0x14642a748db8246 0x237e28b85fe91bb))) (q (q (w 0x1322470c02301d1 0x16a42f048e38922 0x74438848e589d2 0x20942fb48e78de6) (w 0x1d940e886fa91d3 0x23b61b586f291d7 0x2092477c49509a1 0x14d62fe85f90a6a)) (q (w 0x201e18388070d41 0x1764478c583096d 0x60c14e85f891e7 0x89415648f5904a) (w 0x17ec2bd85fc844b 0x17f615e87668bf7 0x23de01181990241 0x1da3c2c0250f09)))) (q (q (q (w 0x99c04f4077807e 0x99e06587d0813f 0x212a3e8c591101d 0x165c42f480f8b22) (w 0x217e2c888f29097 0xcea418c5a51061 0x188c003433b889a 0x186e30d80068c47)) (q (w 0x5ea003c621000d 0x19d40bd46218ce6 0x5ee33c817a8ce7 0x7ea33ac68903f5) (w 0x1abc18341fb8d0e 0x1a1e35883068cf3 0xc1a344c6b5060d 0x1ae418346af8d6e))) (q (q (w 0xe4635f8390860f 0x124a358c6cf0925 0x1b4424946b58da6 0x124e36684928d6f) (w 0x16da35cc6f10b6d 0x1bac35245b78dde 0x1afe37586dc8d4b 0x7ea310c6eb0c41)) (q (w 0x1bac33c41fb8dd6 0xe4637583908cf3 0x197a249c6eb0925 0x1bb430d465f8dda) (w 0x19ce37686728c37 0x18e2343c6ed0d0d 0x1ba433046398dd2 0x19ae374866a8cc3))))))) (q (q (q (q (q (q (w 0x1aa2350c6e90d41 0x1ba435846a98dd2 0x198e37186628d63 0x1a0a317c6e30c5d) (w 0x1b8c00346838dc6 0x5ee371817a800f 0x18c2344c6e30d11 0x1b2431a46318d92)) (q (w 0x18f6364863c8c6b 0x1a8a32cc6c90cb1 0x1b2435546a38d92 0x188e36486228d57) (w 0x1a62357c6c90d5d 0x1a6c33346998d36 0x194634d86508ccf 0x18fa338c69b0ce1))) (q (q (w 0x1a6c348463f8d36 0x196e34d865a8d23 0x99a342c69b0d09 0x16540ca426784a2) (w 0x1a6e4188240832b 0x21d2364c56b0429 0x40425446cd8202 0x4043eb82108d9f)) (q (w 0x7d40f988028da3 0x1b4e10b821301fe 0x50c36ec5a509ad 0x140c1bb855a8dc7) (w 0x1bae0f882128dd3 0x1cba376c29b0f9d 0xb6c30e46ef85b2 0x1bc61e583cf071a)))) (q (q (q (w 0x1f3e39885190e5d 0xab2418c1130441 0x4041084875852e 0x76c0f188b291e7) (w 0xeea459c2b3055a 0x159c47948f9856a 0x9c10e48fb9136 0x6d40c1817f03fe)) (q (w 0x89415982ad032a 0x12942b185d082ff 0xe241c38800844b 0x23fe1b3830091fb) (w 0x129a480c3650905 0x28c2b4821b01f2 0x1f62481c3ab074a 0x1f662ef85dd032e))) (q (q (w 0x5fa482c5b90bf1 0x66c090417f8b2a 0x161c10e821f004e 0x60a483c5df0bba) (w 0xaa2484c1e303b6 0x4b4263490b84f2 0x1fb2486c4910a32 0xd94183490f8886)) (q (w 0x16c41fe435f86be 0x25604a80d49223 0x9aa489c58507bd 0x24242de891583fe) (w 0x1adc2b74917855e 0x119c1cc880c9233 0x31c050480d8b76 0x2b406c82010736))))) (q (q (q (q (w 0x1abc36c84fe8143 0x24760fc82329237 0x7f412680cf0fd1 0x126c2b747e98b4e) (w 0x248606a8264923f 0x11fa491c4090749 0x56a492c4090886 0x167c48249278276)) (q (w 0x24ae20387ea9253 0xa0614081790509 0xa1614782970e81 0x8ca496c24d1065) (w 0x1ac079492f8ada 0x11b414b89289263 0x1b0420d49338c0a 0x10e42f0441b8cf2))) (q (q (w 0x24de09684c8926b 0x10e449cc0b7076d 0x23942f6493b8b2a 0x8c249ec54d11cb) (w 0x4ac11a493f8ace 0x250e30289049283 0xaba4a2c4e90a99 0x3344984947852e)) (q (w 0x252612688509263 0x15324a5c3eb07b5 0x13ac251494d8a32 0x25462d5889a929f) (w 0x254e310868b04e1 0x25562eb85d104ba 0xacc15482910c29 0x67e195819e92af)))) (q (q (q (w 0x2566141817b0d2d 0xd9c2a9495b84b2 0xca401282ce92bb 0x2dc07483bb12bf) (w 0x7dc2b749618b36 0x25962d785d492c7 0x17ba4b3c59f0bfd 0x17ca4b4c1a3034a)) (q (w 0x1eea4b5c1a3034a 0x18244a3496d8c0a 0x19e436a84fc92df 0x25ce0c5831512e3) (w 0x68c0d0893f12d1 0x19fe310867e927f 0x64254497583aa 0x1aee33c86ba92ef))) (q (q (w 0x87a4bcc18b09f9 0x24124bdc1fd049a 0x15ac264497d8546 0x68c0d0823692ff) (w 0x260e0d182309303 0x175a4c2c4910add 0xb0c40949878312 0x21042e8498989ee)) (q (w 0x13224c5c4f70622 0x684443498d806a 0x1244252498f834a 0x264e2ca897a9323) (w 0x25e24c6c0331319 0x11b43b94995862a 0x266613c8230932f 0x157a4cdc2630505)))))) (q (q (q (q (q (w 0x1244251499d8a5a 0x25de0818976933f 0x268612685951065 0x268e18b831b0951) (w 0xe7c1f880930721 0xfc62c385dc8723 0x1b6a4d2c5950446 0x17c24bcc9790cfa)) (q (w 0x183c3b849a78b66 0x18243b949a98c0a 0x128a4d4c9a90ede 0x166c3a549ab8636) (w 0x9943488276935b 0x26be248898c84ef 0x12a24d8c3930775 0xcd42f649b389f2))) (q (q (w 0x174a4dac4490902 0x15ba4dbc4f90312 0x174a4dcc5c9093a 0xd6c17f48419082) (w 0x26f6015800a9377 0x26da4dfc5cf0951 0x572404c4f91012 0x62c4c349b7802e)) (q (w 0x26b62ca89ac930f 0xeea4e0c35b0901 0x17c24e1c393016e 0x3e425449c584f2) (w 0x27262d985ee938f 0x272e2ca85090f75 0xdd407680e10109 0x334035830d08d6)))) (q (q (q (w 0xc4418a878081c3 0x14d40f282ae81db 0x13ea1bac609052e 0x6444e6c6af0db2) (w 0x27463738526939f 0x272a4e9c5ad0ba9 0x2dc4bd49d58c02 0x160c2ff49d78b36)) (q (w 0x276e1c983e293b3 0x17824eec3870749 0xa5429a49df8b7a 0xa5447445358c12) (w 0x23a630481e503ba 0x2124f0c1eb055d 0x16f42ed49e380ba 0x60c28485da93cb))) (q (q (w 0x112422186ae93cf 0x112422186b293d3 0x248e1c3892293d7 0x153a3d3c0cf0f4d) (w 0x13ac2aa49ed8a56 0x7940ee818293df 0x272e4e5829483cb 0x204e20884eb1025)) (q (w 0x14fa4f8c0dd01c5 0x24a649487fd0382 0x88a4f9c39b0015 0xcdc24043b18762) (w 0x128a4fac35b05f6 0xb3a4fbc2b909ee 0x4d411a49f9864e 0xcd419884c493f7))))) (q (q (q (q (w 0x17fc28b84c693fb 0x27fe2ea85a90ac6 0xbb2500c34d05dd 0xf5e022834b07ae) (w 0x153a501c0bb0481 0x168442c4a0589d6 0x282628085d8940f 0x240a505c28f0559)) (q (w 0x16944694a0d857a 0xaf4275884091a7 0x167429688e8941f 0x284627484a291d3) (w 0x207a509c60510b1 0xd9c2404a158c1e 0x28661b68554942f 0xf7c1ee834b05dd))) (q (q (w 0x146c16a84c49437 0x287e0dc81ec943b 0xaa2510c2d905f5 0x48c4484a2383c6) (w 0x1e1c13c80bb0482 0x141408d84b09123 0x289e1b3847c944b 0x2a514c4950961)) (q (w 0x10e43cc4a2b815a 0x28be0e2854e945b 0xd0a518c51f0bd9 0x147c169833b8676) (w 0x28ce48482a88687 0x177a3e6c3e50f99 0x2cc1504a358856 0x28de31483a88543)))) (q (q (q (w 0x28aa51cc2bd0755 0xfdc1d34a2b8166 0x9e43dc43f787de 0x94c3e24a3b8a2e) (w 0x28fe2d5856e947b 0x29061d98029076d 0x86c10f82011379 0x290e05b89bd8776)) (q (w 0x1222522c1f10add 0x14b42fa437b86f6 0x11842fd45f58b3a 0xf7a524c533148f) (w 0x94c10d4a4b8b46 0x12b41dd4a4d822a 0x294623285fa949f 0x14cc529c46f0bf5))) (q (q (w 0x24d62c989348a67 0x295628685910f75 0x295e1ee834b07bd 0x29661ec804507b9) (w 0x296e06682e707b5 0xf7a52ec0cd07c5 0x141c16740438086 0xb9c1f143df8a02)) (q (w 0x28262c88a0885cf 0x2962039c07301e5 0x177a52fc57b0b0a 0x14643dc48c99192) (w 0x298e232848894c3 0x2792532c397076d 0x18442ee49e58a02 0x22f62c888bc94cf)))))))) (q (q (q (q (q (q (q (w 0x2a516c5931459 0x16142ec4a6994b2 0x164c18f83230766 0x29b632180c294d7) (w 0x1572537c5b91179 0x1572538c5610692 0xbbc1ec45378a6e 0x29d620883a494e7)) (q (w 0x1f1a440c5b91101 0x169c1254a778c1a 0x140430085d894f3 0x218a53dc5910b72) (w 0x164c1d948638b42 0x50c1234a7d8856 0xa7614e891494ff 0xf6c1ee82eb13e5))) (q (q (w 0x6e42a049158b46 0x4540ff821c93e7 0x1f060eb87c09503 0x1342541c5a50485) (w 0xfbc1834a858b3a 0x9f43e54a878636 0xac08f4a8984f6 0x1b8e24a86e29517)) (q (w 0x177a546c60b10e9 0x277c0c14a8f8c1e 0x294053862693bf 0x210e20888429523) (w 0x2a1a503c29b140d 0x84c2e980170c4e 0x1752549c2110baa 0xbcc23e4a9584de)))) (q (q (q (w 0x1b8e26f86e2952f 0x2a662ba85830bb5 0x160c157826b0f81 0x25040854a9b8b16) (w 0x19dc3118661017e 0x63c2eb4a9d8cf6 0x70c1aa853e953f 0x9bc54f82109543)) (q (w 0x8d401b83cc953f 0x2e44184aa3817e 0x13ac11248318b36 0x1ece3d983ca954b) (w 0x176e21785110bb5 0x2162553c1c5055d 0xbea42cc52d0b3a 0x10fc2fd4aa98632))) (q (q (w 0xc9c1664aab8a2e 0x17fc2c283e2955b 0x16ac22385ec955f 0x2ace2ce85f89563) (w 0x1456304852d0a29 0x2a0612985991501 0x2ad6196819d0a21 0xeea55bc4390bb9)) (q (w 0x28c4384ab98b0a 0xd1e1a3848c90e3 0x3ca55dc5b10add 0x80c1354abd8196) (w 0xf3c44f87b2957f 0x90412180bb0b16 0xb3244fc4470b4a 0x9e45534ac18056))))) (q (q (q (q (w 0x14242968a06954f 0x232621788c8940f 0x3a41da859712bd 0x17142c7495f876e) (w 0x10fc50b45c581ba 0x26562a589949587 0x216252ac60514a9 0x183c3ef48598c02)) (q (w 0x270e2cd89c2958b 0x2792535c32114d5 0x165453349e58b22 0x29be3008a6e94cf) (w 0x26224b9c54b12e5 0x167c4944989882a 0x241e2ca89069253 0x26f24e5c6091395))) (q (q (w 0x184445949bd8b36 0x290e2cd8a429167 0x20224f3c59513cd 0x11341a14809830e) (w 0xe04184837e8687 0x13542be84d886ff 0x1356189898a8703 0xd0a076c41501d9)) (q (w 0x4043d8434386ba 0x262e08789a089b3 0x2b1e204840f060d 0x293a564c4911039) (w 0x17742ef89a50b0a 0x27e2527c0b70872 0x177c2c283bb0056 0x10e405b87b5134a)))) (q (q (q (w 0x24ac3674acb8b26 0x2ad4074492b904e 0x15ba566c5df156b 0x42410a4acf8d6a) (w 0x2b4e30187fc95a3 0x177a56ac12d0469 0xd6417f4327864e 0x2b061928ac095af)) (q (w 0x25f256cc3e7090d 0x96c118497d8b42 0x20f42634adb84b2 0x131241ec1a50346) (w 0x2b7e2488add85b2 0xf2417d838311f1 0x16e43028ab295c3 0x2b8e2b483a69567))) (q (q (w 0x2b9634386c708a1 0x15a415c84ed0945 0x2f40fc823495cf 0x105441783a495d3) (w 0x2bb60d5852a95d7 0x2bbe30b86370151 0xdba578c1870219 0x2532579c1cf039a)) (q (w 0x21f426d4af589d6 0xd1c243487d8b3a 0x2bde208847c868f 0x2be605e80bf15dd) (w 0x2bee2cf845d07c5 0x2bf61bb84310911 0x2bfe14782510481 0x2c060d081ab0aa5)))))) (q (q (q (q (q (w 0x220a518c5651461 0x62c48d4883852e 0x30a581c54d0aa6 0x2c1611982310066) (w 0x2c1e2d8844b0bd9 0x2c26225844d0f95 0xde61bc83730619 0x2c2e240831308fd)) (q (w 0x4e2586c35b0f95 0x134a587c6230cde 0x2c4624a814309be 0x15ec2c3813d048d) (w 0x19924efc5e113be 0x4da589c10b0c46 0xc3209bc6770cd6 0xbea58ac43b084e))) (q (q (w 0x2a58bc35b05a6 0x87445b82018402 0x1c043db8340916f 0xffc1a8830c8683) (w 0x1e7c19585351426 0x27544e5859512da 0x1c2409688a88a6b 0x14d42d0859f0e0a)) (q (w 0x272c42c83410e1e 0x181445e870d0c0a 0x15ac26343418b72 0x28ba29ac12d046a) (w 0xabc388885989d2 0x16544b686050a2e 0x11bc18643418682 0x18141a085fb07fe)))) (q (q (q (w 0x16544b6879f0656 0x9f44084341852e 0x3241ee48a98262 0xc9a1cdc39b0b4e) (w 0x40410a4327864a 0x23b647687109397 0x105a4eac19d01d1 0x2c4a509c6790d82)) (q (w 0x28be1088213002e 0x1532589c197055d 0x2c6628f85ed0666 0xaf41d4820f0951) (w 0x4cc29284ca9637 0x1acc54886b105b6 0xf22099c7cb060e 0x1ad258ec44d05a6))) (q (q (w 0x2c7e16c82db1522 0x8423dec61b0f79 0x93c4194b21820e 0x2c8e0468aee9067) (w 0x2c9622284410d65 0x205a593c1a50a4d 0x2ca612086ed027a 0x29fa595c2b71001)) (q (w 0x93c4184a7f8b4a 0x20c6091889c849f 0x2c4244ec4330bbd 0x111c3bd4b118b4a) (w 0x2cbe01d82ec965b 0x1342598c4dd09a5 0x2972599c4d3008e 0xbb426d4a5d85d6))))) (q (q (q (q (w 0x2cde25f8230966b 0x57a59cc12d0461 0x7c459c4b3b825a 0x2cf627987ca9673) (w 0x215259fc26d0cf5 0xb3242ac24b05a2 0x2a2c2574b418052 0xe342b74a8b8962)) (q (w 0x2d162f4856e9687 0xf325a3c0bd0795 0xe4c5204b498f7a 0x2b725a5c42b0b26) (w 0x1e2e28c878b0ac6 0xbea5a6c20f0755 0x12924fec2d513fa 0x9025a7c18d0322))) (q (q (w 0x15e41214b51819e 0x1ab631386ac96a7 0x1efa564c2bd1591 0x2fc45647bf8c36) (w 0x4b445d48ad85c2 0x2d5e330867696ab 0x2d662d6840d0ba1 0x25fe096897f0461)) (q (w 0x2d6e2b885810439 0x280a5aec0a50f79 0x11c0214a0384f2 0x2d7e33e86e68087) (w 0x26425b0c51d0f95 0x174a5b1c4eb0202 0x188c3374b658b56 0xd9c223847c96cf)))) (q (q (q (w 0x13bc27687ca96d3 0x10602082ee96d7 0xf6a5b6c2bd0751 0xa3c1574b6f87ca) (w 0x28362088a0c96e3 0xadc15f88fd074d 0x2dd60f9821096e7 0xaf44eec40d13b9)) (q (w 0xe2c22583c896ef 0x1aec1b74b7985b2 0x81406287e08d77 0xb1425340c5872e) (w 0xb8447147e18206 0x54c4c842e1825e 0x221e28c88dd110e 0x1742471c1f90add))) (q (q (w 0x69c0af4b7b882a 0x19dc095861c96fb 0x2e0630585fa96ff 0x2e0e2d683ef0ba1) (w 0x2e162cf82970bfd 0x2e1e2d7826d0ba5 0x1f2a5c4c5210ced 0x2d44af4b8b8312)) (q (w 0x154c0c5854c971b 0x1a243618418971f 0x120a361c3170d13 0x98406b4b91881e) (w 0x2e4e339866881af 0x13c42e883130a99 0xccc19b82fa972b 0x2e66067886c972f))))))) (q (q (q (q (q (q (w 0x2e625c9cb930271 0x17ac1e44b998b4e 0xe145754b9b8ad2 0x2e7e15f8626973b) (w 0x21a25d0c6111139 0x940744869816a 0x2e960c382109747 0x1dd25d3c40716d1)) (q (w 0xaf43684ba98f06 0x2eb62b184c69757 0x9d25d7c51910f6 0x2d525d8c6210d16) (w 0x102c5864bb3887e 0x2ed62088826961b 0x2ede20983610905 0x18725dcc1af0aa5))) (q (q (w 0x4d44564bbb817e 0x69c0d784c6977b 0x2c140038644977f 0x2f0e20885d49783) (w 0x40415e86c91039 0x2f160c885548d93 0x18723d2c2bd0f49 0xccc2a94bc7814e)) (q (w 0xd45914bc9867a 0xe143be83c91797 0x3c0818160979b 0x2f3e19b83cc8207) (w 0x26ae16189ab0749 0x1eba5e8c3f30add 0x16743fe4bd38672 0xe145b64bd58a5a)))) (q (q (q (w 0x26ac2b185ee97af 0x2f663738307164e 0x1b7c2b589ab0d0d 0x27242d9852704ca) (w 0x2f64328867d01aa 0x26ae20689d281ab 0xc1a06ac0d515c9 0xb0c1d24bd996ee)) (q (w 0x5840d0813a97b7 0x16e43f94bdd82ba 0x2f7e19b86788fe7 0x241a5f0c03702b9) (w 0x10cc56c4be38c22 0xa5c5594be58c22 0x17842d485ec9567 0x2fa62d785d297cf))) (q (q (w 0x4340af81750275 0x2f725f5cbdd15e2 0x9925f6c3070ce2 0x16dc2b74bef812a) (w 0x19a43328bea8b6f 0xc1a5f8c61b0c46 0x2bc40af4bf3856e 0x155c50f4af182ba)) (q (w 0xabc2fd8917032e 0xa5c2ca860512da 0xe922abc7690ece 0x36c075491797e6) (w 0x2fd63088ad8943f 0x2fde3d783390f95 0x11342d58b9d060d 0x13145ee4bf98896))))) (q (q (q (q (w 0x1f2c339833d0cd2 0x13160ae81610342 0x15ec3ec81bb0495 0x164430885dd055e) (w 0x1dec0d78bf697f7 0x182c56c4bf78f5e 0xc1c34c827e97fb 0x1c4a5ffc339035e)) (q (w 0x1c0c38587150fe6 0x300636183a68fe7 0x2faa601c1f70cf5 0x19e4359865d0cd6) (w 0x145c0dd84da980b 0x60c43d85ed0e1e 0x177c3e3850d0e22 0x15ec2c185a90b7a))) (q (q (w 0xf241688a670c22 0x8b45784a67870a 0x19c45f54c078ade 0x302624986b50cba) (w 0x30242b783f31809 0x301a602cbf1012e 0xc1c35a866507e6 0x301405e86270c46)) (q (w 0xe1416982f505b2 0x2822602c035062e 0xafc6024c078b72 0x30161c283c90efa) (w 0x302e15f82d31001 0xe141d38c050751 0x13fc2a64bd797ae 0x18441594c05839e)))) (q (q (q (w 0xb7c09487ca981b 0x304630087b4981f 0x2512609c25d0add 0x1c5260ac3310672) (w 0xd0638187130682 0x236e5d788db0fe1 0x60a60bc14b09ad 0x914146c287051a)) (q (w 0x269427489c69833 0x30142a949a58bbe 0x3c4db49c78672 0x3c00b8160936f) (w 0x16e46088710980b 0x26943864c118e2a 0x26963858a670c22 0xce4261822f17d9))) (q (q (w 0x105420687af0ef6 0x26940ae80350e26 0x28c5e6800f002e 0x1df45eb83a3080e) (w 0x26961c283c90412 0xe141e480350f79 0x264c3824a678efa 0x2fb60e386769327)) (q (w 0xe941e480191795 0x2f5c5e5c3850efa 0x26964d282091837 0x85a5aec0a716b9) (w 0xc1a60ec0fb0312 0x17cc2f883390b62 0x30860c58160983f 0x12e4605827b0fd9)))))) (q (q (q (q (q (w 0x2f43d8810101f6 0x1df41e4803503e2 0xe141d383a9062e 0x308e43d8bdc8fdb) (w 0x12a4368819104e9 0x302c58f8aba984b 0x2941c282bd056e 0x6415e8bf0984f)) (q (w 0x30a64d2870297e3 0x1b3410b819109f9 0x16441f84c2b8202 0xa3c38683f197f6) (w 0x2ec0fa82150202 0x19a46114c2d8c22 0x68453b86730e22 0x1c342b381f30312))) (q (q (w 0x85410b816102ba 0x299c07f82c50026 0xf2401a8705185a 0xe9c20383a90efa) (w 0x3fc3f64a77870a 0x29de53b87ed8f62 0x161c2d489c517f5 0x271630885910bba)) (q (w 0x40425483a3104d 0x10cc38289c50e1a 0xab24e2cba109d2 0x271411382550cda) (w 0x28c5d0843313aa 0x1df41c280bb14ee 0xb645ee49c58c22 0xaf44954a7785ea)))) (q (q (q (w 0x269e13d89a697f7 0x308e0f880fb0971 0x269661489a51389 0x1c2a4e2c1011845) (w 0x9b45fb49a5934a 0x7d41098713081a 0xe9c1d483170792 0x1ebc13a4bf7870a)) (q (w 0x19ac3458bdd0986 0x68460e86770c42 0x85c0ae816103e6 0xd407f8013042a) (w 0xe141d4877d0792 0x85407d8bf69847 0x2d746118a6703ea 0x1df41c283c9006a))) (q (q (w 0x9bc13e867697ef 0x1ac0244c2d8ef6 0x3a406c805d0016 0xe9437e840701ca) (w 0x12c09182f500aa 0x9d40c4816102b6 0x269c4e28211185a 0x28c053861d0d1a)) (q (w 0x2fdc0f880bd0fda 0xb4401a89a51852 0xe143be80bb0792 0x12e4c987028093) (w 0x1a1c1f0877717b9 0x2f721f0c6410c8a 0x57433b8c0f0cd6 0x103c1f080c08dfb))))) (q (q (q (q (w 0x6400b83a51246 0xf2401a8bcd001e 0xf863be808d070a 0x1abc0e786e5164d) (w 0x307c19c85b30cfa 0x4b420785f30be2 0xe94491896b045e 0x6400b8c0502ba)) (q (w 0x2f5c1f08bcd001e 0x1241c283c90efa 0x16cc12c85f087c3 0x2b1c34882748eef) (w 0x84c16987770822 0x3fc07d8a6703ea 0x25ae1c283a70792 0x8540fa8c2314cd))) (q (q (w 0xf2401a8b5d12d6 0x56a4b5c77d070a 0x264e11782750312 0xce4293840f16d1) (w 0x20442f98c1f024a 0x84461689931672 0x1b9c34689a7138a 0x1fb40538a910c3a)) (q (w 0xf844b581f1017a 0x1df41c283c9006a 0x301c39e40498092 0x177a1f0c741105a) (w 0x1da43b18765140e 0x1dc43d0875c8fdb 0x1fb42c8885f0a02 0x15421f0c2b507c2)))) (q (q (q (w 0x1e860e4815f0356 0x137429684951509 0xdc41bb830c8fdb 0x26a41f0871290bf) (w 0x13fc0f986770f42 0x1adc1f9840d0ade 0x1b6c16c8c0b05e6 0x189c30e862305ea)) (q (w 0x3e407f810101f6 0xf8618b8407070a 0xea430d866914ed 0x1df41c283c9006a) (w 0x1a2c206827492d7 0x30740d086210dfa 0x25ac009815d02c2 0xf8410a821703e6))) (q (q (w 0xd41d383a9062e 0xf863be83850792 0x106436082d30cf1 0xb64249496b862e) (w 0x10342b782750d16 0x1ada4c9c38507e6 0xb4c16c89a58d5e 0x1734533c56f140f)) (q (w 0x57a542c31712d6 0x4ec03e854d03aa 0x1a407b84ff0a56 0x1b5c370867100b6) (w 0x18c431a86590d02 0xbcc35b86b10d6a 0x15bc0bc82d905ea 0xc141f9840d1326))))))))) (q (q (q (q (q (q (q (q (w 0x18c618b8385150a 0xb4c50386af0b6d 0x40407d86308b6f 0xc0fa82150426) (w 0xd41d383a907c2 0x2f5c3be83850792 0x72433b43e18092 0x10343594631839e)) (q (w 0x7345f64635882a 0x1a062198758839b 0x4ea370c26d16e9 0x26160bc825d130a) (w 0x264e16c82f517e1 0xf825bac07d03a9 0xe141e4803516ba 0x2343de4bed8efa))) (q (q (w 0xe141e4803517e3 0x15340ea4bf78efa 0x12760ac849d00fa 0xb6418386710275) (w 0x1fcc20a840d05a6 0x30140ae83a50342 0x2fdc0078019002e 0xf2401a83e10092)) (q (w 0xf865f6877d070a 0xc5c60586b717a1 0x1ec41d383a90202 0x2f4616c838503e2) (w 0x2fb640881550601 0xfcc5fbc25d0d71 0x2b6c318815a980f 0x3076092815a981f)))) (q (q (q (w 0x308e05380ff0f61 0x2f46611862317a1 0x1ae4189826317d9 0x1b141d183f30832) (w 0x20440d1815e87e7 0xc1c2da8a9d024a 0xfcc1d282f5056e 0xb4c0f8838501f6)) (q (w 0x62417a816087e7 0x9746038275074a 0x7c41c283f30422 0x18d42d6891684bb) (w 0x7c458f856f04ba 0x976169868d070a 0xc021f9c89302c1 0x14ac1f98157132a))) (q (q (w 0x309427e817915b6 0x1b3c31a89a30322 0x40415e88271756 0xe1416982d904ba) (w 0x1a3431386e70db6 0x2fc5e88c230c3a 0x6b4034425d817a 0x6b618c85d680d3)) (q (w 0x17421f9c2630add 0x2f345eb45b58ace 0x1df41c283c904ba 0x298a346c04907c2) (w 0x9743f948938c16 0xf84024877d0792 0x2bcc33e4917870a 0x1a1c2b786bd0b5e))))) (q (q (q (q (w 0x18d420686b1060e 0xb4c1808313122e 0x49400c83a5180a 0x3c0ae822d025a) (w 0x9745eb868d002e 0xf843be80490792 0xfd413b4917870a 0x13f44bc89730db6)) (q (w 0x2fba13bc54b0316 0x2f642e787cb0ca2 0xb4c180827716ee 0x158c0c58385074a) (w 0x245c3f089771346 0xe94092822f045a 0x6400b8c0502ba 0x9745eb868d001e))) (q (q (w 0xe141f0877d0792 0x2a5c1d2422d8092 0x16dc609821284bb 0xe145038c0b03ea) (w 0x2b1c54883a904ef 0xb4c1c28409081e 0xf2401a825d07c3 0x9721fac3850efa)) (q (w 0xe141e483f50822 0x1cc21fac22d0092 0x1cd4396873314f6 0x10441fa83408d1b) (w 0x1a3248bc049045a 0x306a4b9c9a90f6a 0x3d21fac91707ea 0x13f4240855303a2)))) (q (q (q (w 0x1b4419883390322 0x103c1d18ac70d9e 0x187432b8a910db6 0xd45b680a7014a) (w 0x209c1c283c90efa 0x2ed41c2822d07ea 0xcc61fa822d070a 0x12619880490681)) (q (w 0x1241fac4111795 0x1261988bd7045a 0x14342d0829b1209 0x16e450485d90e7a) (w 0x18043ae422d8b22 0xb6c13b43318c06 0x1d94300897c84ef 0x180438846038e72))) (q (q (w 0xbfa116c603045a 0xb6c6054917805a 0x26561e68979856e 0x2f82531c3591199) (w 0x25f439e4a7b8062 0xe141988bfa952f 0x25f45ea873a95e7 0xb0c592861d05c2)) (q (w 0x10fc1c286011256 0x2940538af30e22 0xcc016815c85c3 0x2f6a300ca7b079a) (w 0x1c32495c3071346 0x29bc54b497d8f8e 0x1c54389843f0c06 0x183c4be46039352)))))) (q (q (q (q (q (w 0x101c389871114df 0x2a6425b4a7b874e 0xc1c548860101f2 0x25f434085910a02) (w 0xe9415b82b5070a 0xe14307897d080e 0x113453d87130e22 0xe1430184470896)) (q (w 0x30ac30e86d68c07 0x8544d182c503ea 0x1a0608083a70752 0x1a0438a82e10e25) (w 0x12430181010c02 0x113449542e1870a 0x1a0454882e10896 0xe1430181010c02))) (q (q (w 0xc642aa42e18092 0x250a301c35f060e 0x1ce4340c5a10522 0x181430887609257) (w 0x29ee302871492fb 0x145c4b68859055d 0x216630282850bf6 0x10fc38a892b0b22)) (q (w 0xb8617080490e26 0x24ae1ce8be50e15 0x124223843f077e 0x189a170c71305c2) (w 0x8541628a8703ea 0x4041d383a90d9a 0x2a5e19b8b4892db 0x8544b682c503ea)))) (q (q (q (w 0x25b608083850752 0x268c1f78b250831 0x187436282bd074a 0x25b405380a51522) (w 0xe1417081010c02 0x2f430b42e18092 0x10644b586c1079a 0x2f404d496b862e)) (q (w 0x2a6605e83cc8137 0x111c592861d04ee 0xea41fb831712d6 0x7c45518c23074e) (w 0x6bc2944277870a 0x1adc0968b390996 0xc141fc856f163e 0x25ae373838503e2))) (q (q (w 0x1ad42b782630d71 0x98e0f888110996 0x1ad41088bf70add 0xbfc131812d02aa) (w 0x114419b8333067a 0x12d2131c6cb03e2 0x25f42fd87690b22 0x1dcc5c0875e8d73)) (q (w 0x2b6c10880f90d72 0x9e428b851d0506 0x4b459c84e50996 0x2c7c24786b70976) (w 0xfe44b5856f0a86 0x188c548843f04c6 0xad405280070d2e 0x2fca35cc38503e2))))) (q (q (q (q (w 0x2a4435c844b089a 0x2a441c282628d73 0x4b42f48ace84c7 0xbea3afc2350466) (w 0xc4c131875f078e 0x1ae41d283ef0832 0x12413b8a910d8a 0xe140f88aa31846)) (q (w 0xadc1d2426385c2 0x98c2228b25158e 0x9dc0528a910c3a 0x7c45518c230092) (w 0x1d6a131c2e1070a 0x15c42ce85dd0866 0x106213bc5b90bf2 0xe1441389a307de))) (q (q (w 0x106654886c50202 0x11145928ac717b5 0x294548861d0832 0x2a8c13181010f62) (w 0xe1417081f11846 0x2f2427d42638092 0x7d46058b4885c3 0x223c2654419870a)) (q (w 0x1ac4363812908a2 0x1ae635986870f96 0x1ad4265815505fd 0x5640aa81b08d8b) (w 0x1a6433e828105fe 0xcfc19e844d0d8a 0x2a142b786b90666 0x84c07d826d0b9a)))) (q (q (q (w 0x10542088419042a 0xe141d483f7074e 0x7240e3836e8833 0x1af409382ff02be) (w 0x1a1c3e582db00a2 0xccc48b83cc824f 0x49c1b7c337038f 0x1af630080fb03e6)) (q (w 0x9b454281c7024d 0x180407d86bd0426 0xe9c20a84110832 0x49e1c283a907ee) (w 0x9bc0d086fd0989 0x5740b0856b03e6 0x3fc0098215042e 0xfdc20a81270002))) (q (q (w 0x49e1c283a70752 0x19a43de8a770799 0xe1410686010c36 0x18d20e3c0a5014e) (w 0xe14300861d152e 0xe9420cc0a5014e 0x49c1c2820d038e 0x2c7c1fc856e838f)) (q (w 0x29c3de83cd12f2 0x2cc2106c385014a 0x13162ce84950a5a 0x1af62d082910bf1) (w 0x71e09381c70419 0x6b41c2836f15c9 0x180410787951356 0x49c1c283a3038e))))))) (q (q (q (q (q (q (w 0x13ea106c04904c6 0xb6c02886d91072 0x11042eb83190d5e 0x3ec107820d088a) (w 0x49c1d181c70c02 0x71e1c2804904c6 0x30619b80c10799 0x2a4400383070c8a)) (q (w 0x1e05280a7070a 0x83616d805105f9 0x1a140c2811241 0xe941f78415041a) (w 0x98c0248127038e 0x10644134127870a 0x49c080860112da 0x49e1318049070a))) (q (q (w 0xccc19e86270d89 0x15bc1e686b9017a 0x3ec13685cd150a 0xfdc1098411082a) (w 0x308c1d383a90f62 0x71e1c281f11546 0x18d220cc12d0995 0x29430e83a3172e)) (q (w 0xe140f88aa3038e 0x83c60745cd9846 0x15bc35a89ab025a 0x187431183f912d6) (w 0x2a445fc8c23014a 0xe140f88aa3038e 0x73460e867a8c8b 0x175c07a820f04da)))) (q (q (q (w 0xc4418c8483153e 0x1b2c0f8830708a2 0x56417085d68d73 0xc0c0f8821101f6) (w 0x20440d1815a85c3 0x83c137867b024a 0x1ad42b785af05c2 0xccc19e82ff0832)) (q (w 0xe9432286b9066e 0x1b6c5fc86530b9a 0x2a4430b86230c3a 0x98c02481c7014a) (w 0xe140f88aa31846 0x68c40841c7824e 0x188c33d8125102a 0x844052826d04de))) (q (q (w 0x2a8c0e381010f62 0x98c09381f11846 0xbd45f54127870a 0x1c2a0d1c3cd1182) (w 0x146448c41c795b2 0x63c0b042638bce 0x2bc401983cc85c3 0x199416d85cd80a2)) (q (w 0x179e000836f0d5e 0xe141d483f71801 0x11341a046458092 0x191609380490c8a) (w 0x168458182a311bd 0x1cd4392868d0b72 0x1c5442c822c8d1b 0x11d4207868d0b2a))))) (q (q (q (q (w 0x10fc1c283a7080e 0x111c3898441088a 0x8b609380490c8a 0x234332866f0345) (w 0x1ef44c983cc8347 0x68c322c019070a 0x6415b85e70d5e 0x160c25741a3870a)) (q (w 0x1c4c051804a8d1b 0x1062116c22d024e 0x17ec39786ef0a2e 0x16e444182970b3a) (w 0x281c5a246b98c22 0x2f40fc83cd0466 0x1cd422683070c4e 0x1cac2f382bf0d72))) (q (q (w 0xea418b83f7087e 0x1e72362c385074e 0x12ba198c3310b2a 0x125428086ef89ba) (w 0xcc43b4876d0ee2 0xddc24443318b2a 0x1db605e891c8dfb 0x1db23cec79f0e29)) (q (w 0x2e7c3dec1f9168a 0x57242cc3850d6e 0x2ba4313801b0026 0x237c096885891bf) (w 0x179c357830710b3 0x1b143ce844d070a 0xea418b840707ee 0x1b163898385074e)))) (q (q (q (w 0x1cd439784c50e61 0x3c180479d8e5a 0xf340188af0922f 0x197c30d80bf0256) (w 0x15ac4cc85fa9233 0x4b420c84c90a2e 0x248657c83cc923b 0x167456985390619)) (q (w 0x1c54385842f0e1e 0x1542198c79d0662 0x19dc198863105c2 0x7dc091812515da) (w 0x1ad432e856f15e2 0xbd4313861d0c2e 0xfb41fc82db05e6 0x246436386df08a2))) (q (q (w 0xb8615a843f070a 0xb843b6827904ed 0x1c544be8019087e 0x24841c283c71182) (w 0xc32170c019070a 0x1ae43cf841f085e 0x1c54170832f0e16 0x125437742e1887e)) (q (w 0x1adc15b86ae85e7 0x112c1c289790f7a 0xcc636282e1089a 0x9e43b689171231) (w 0x114418986c704ee 0x1c544be843f15ca 0x1b1417083a507de 0x171c1c2822d0092)))))) (q (q (q (q (q (w 0xb845cb8151024e 0x8b402481270d8a 0xa0a13bc1510b8e 0x7dc00786990f42) (w 0x2bbc18d83130d96 0x2b942288237046a 0x2ba44568337078e 0x25cc13b812d123a)) (q (w 0x16e41d2840707de 0xe144be871505c2 0x171c11686c5087e 0x9de0a88049024e) (w 0x2be4170c313122d 0xbea1f6c5c70d12 0xfb41e644518626 0x113422581270d8a))) (q (q (w 0x8b41d2804904ee 0xfb61c281510b8e 0x83434482e115dd 0xe9413b844d0896) (w 0x171c11686c5070a 0xb860a88049024e 0xc040ab81550325 0xc4c348867d04e6)) (q (w 0x49413d831d0636 0x2ba43b686890ebe 0x49c36282e10122 0xe9413b844d0896) (w 0xf1c1c285c7045a 0x64e0a8804907da 0x64c00c83311241 0x49c11686c5070a)))) (q (q (q (w 0x64e0a880490b8e 0x22b4139c9b715dd 0x1b140c9812d15d2 0x171c11681270092) (w 0x64577419382a2 0x265213bc151024e 0x8b41c28277017e 0x1240c984410b8e)) (q (w 0x2acc397427782a2 0x266c2b742e18e6a 0x281c1f985b68663 0x2443b683cd056e) (w 0x8b41c28277017a 0x64c22084470b8e 0x106213bc1510092 0x1f1c3b843ed85b2))) (q (q (w 0x2c0c2ab879f1352 0x26dc05443f38b8e 0xfcc170455195d2 0x1544170c12d15da) (w 0x1abc33c86e50c6e 0xe942038475081e 0x10fc093838504ee 0x111c22285c7045a)) (q (w 0x54402481930882 0x1b9417088de84ef 0x103c35785e7158e 0xe9c1d4840708ea) (w 0x10fc093838504ee 0x111c22285c7045a 0x54402481930882 0x244198876c8327))))) (q (q (q (q (w 0x6446f8627024a 0x2c9435885e70d32 0x11042238445060e 0x49c0248385056e) (w 0x111409381a302a2 0x9de0a880490882 0x1c4a086c18f0219 0x64c1c2827714ea)) (q (w 0x15bc12d867484ef 0x43432e86630926 0x68c1fc8b831356 0x18040028019045a) (w 0x544024812706de 0xbd4604410d870a 0x23404883cd0ade 0x54409383850c8a))) (q (q (w 0x1240d183f90032 0x68e0868151024e 0x4340d18bf1179d 0xe140a880190092) (w 0x68e1268704821b 0x19e433183370b99 0x405486370c76 0x28fc57242e1800a)) (q (w 0xf340488337140e 0x30217acbf115de 0x19a433786870c4a 0xc007801717ba) (w 0x1552060c2e105ea 0xb862a6852b0392 0xe941f784150181 0x49c1c2822d021a)))) (q (q (q (w 0x30613b81510092 0x43605f82db0799 0x9642ea42f5870a 0x15bc35a86990506) (w 0x2a22141cae507f2 0x112c3ca881b0322 0x2ba43b681250506 0xcdc17a8aef0122)) (q (w 0x1241c28af9079a 0x30413b8151024e 0x64c38980190746 0x10543f94283856e) (w 0x2c9a17ac3ef15ca 0x301458485ef039e 0x15bc57781f70452 0x4ac09286e50f7a))) (q (q (w 0x18fc2a886af0d62 0x2fe42d584150c6a 0x1241f78127070a 0x12417a871302a2) (w 0x9dc0c98151024e 0xe140608283074a 0xccc14182fa8183 0x54402480c1066e)) (q (w 0x8a62d789628183 0x1c342cc897b0e09 0x184c44a42778e06 0x54409382768507) (w 0x49c13942778146 0x4b457488ad02a2 0x1e42060c2770182 0x182c0e342738822)))))))) (q (q (q (q (q (q (q (w 0xefc1ce870b0e2a 0x9cc0a88049087e 0x3041c283a7080e 0x9020c9c1930e26) (w 0x56c00581230196 0x24b40e280ad01f2 0xa3c4a482a112f6 0x1c1438681fd0b32)) (q (w 0x216213bc7030346 0xe145fc86af0bce 0x124226844b024e 0xea413b841502a2) (w 0x30409383850f22 0x8b213bc1510326 0x64c22382770d8a 0x54409380490182))) (q (q (w 0xf3419b8ae48183 0x8b61c288268327 0x75449342778182 0xbd61f78ae48543) (w 0x16c07b817916e9 0x18bc341865703f6 0x18dc31d86391372 0xb4054860102be)) (q (w 0xf340468bf10066 0xbd419b8333067e 0xa020fdc4eb09f2 0x19ac32686730d2a) (w 0x12440d08bdd0cd2 0x40c3f089b70ad6 0xc000800f002e 0x21042e484f903f6)))) (q (q (q (w 0x105402483ef070a 0x54409380c10822 0x64a0fdc2770746 0x1241f78385011a) (w 0x54413b8411082a 0xcc016815e8327 0x3dc1e68179093a 0xcfc19e805b04e2)) (q (w 0x1a3c32b83370666 0x18e433c862f0d06 0x2bbc31b863b0c7a 0x12a407e81930152) (w 0x7ec2e789770946 0x105402483ef070a 0x54409380c10822 0x1ee202dc2770746))) (q (q (w 0x56c0c9c1ab034e 0x15415085ab12d2 0x226c27c89b917ba 0x15520fdc5ab1082) (w 0xc02140c15f05ee 0x149c14081590a92 0x5e412c89850bde 0x173c25480fd04e2)) (q (w 0xf342b7849103f6 0x16ac002808d0122 0x2f72048c6af0dca 0x3c00b87e10922) (w 0x1a1404880a90002 0x2fe4338863f0d22 0xfbc1c2805b089a 0x49c06084150092))))) (q (q (q (q (w 0x16e13b83a302a2 0x2db2048c5c9123d 0x16e060838500b6 0x2b920acc2bd0181) (w 0x3f44d941fb9512 0xf3419b82bd03f6 0x26241c280bd0eda 0xfbc20880c100b6)) (q (w 0x352140c1510092 0x544024838503f6 0x356060805b1312 0x196403ec0f700f9) (w 0x752150c67b12ea 0x192c341865300fa 0xa8413280950c9e 0xccc19f83cd045e))) (q (q (w 0x26dc09280d5066e 0x2bbc00780150206 0x13ac2e7856b0922 0x129c30085c909f2) (w 0xfbc20881270952 0x9dc14081510092 0x16c1c281590752 0x2f7c31b40158182)) (q (w 0x5c57c80a9079a 0xa040ac83a9002a 0x1241c2827707de 0x16c4c48151024e) (w 0x111c1a040158182 0x5440248015024e 0x5600a871280b7 0x545fa805b0e15)))) (q (q (q (w 0x101c21f83bf073a 0x560a8804904ee 0x2a3438540498e02 0x2a8a02dc7b70e2a) (w 0x256548807d83e2 0x1c32060c6130f89 0xe9c0518049149a 0x25ba06ac22d070a)) (q (w 0x209455f410383d2 0x255c0eb81df0f82 0x2543014127852e 0xaa409381c50e0a) (w 0xe1453a84730092 0x49e3888713052e 0x9b407a81cb0cf5 0x188c51786030cae))) (q (q (w 0x1f454f8a910c3a 0x208409387ab03e2 0x29c05281030e22 0xe14389870314ea) (w 0x11142208049002a 0x12d42b888f4824f 0x75c0b4816303be 0xa5c43a82af1536)) (q (w 0xe9415a870b0c16 0xe1402487150e1a 0x35438a8127087e 0xbfa06ac791045a) (w 0x72c07a4127809e 0x1caa0acc6570cee 0xaa20b1c39d17ca 0x7fc33681698f82)))))) (q (q (q (q (q (w 0x72e10d821f021e 0x1c441b281c50aa5 0x40c5928517055e 0x1f414b861d0bf6) (w 0xd0438280a7014a 0x1af402485c7070a 0x1e4421f86050b72 0x10fc1df892b01aa)) (q (w 0x176a06ac71501aa 0x1f043ec8a810b7a 0x303451e81d7032a 0xa1c3e041038b2a) (w 0x2520cac2b3055a 0x159c1084095870a 0x8b6260813883ab 0x1c4a13bc00f11fd))) (q (q (w 0x35420884070f3e 0xa0400a805a8503 0x1044385405b8e06 0x7840c1428181aa) (w 0x35c04d41d983b2 0xea400d861d0eda 0x1f40f88095042a 0x1c4a04dc651070a)) (q (w 0x26c382843f0d02 0x11142078b25158e 0x1c2c02d80d507de 0x36c0c1405b8502) (w 0x35e07480e500be 0x2ff20f0c2670015 0x101c21f83bf073a 0x15ba02dc05b01aa)))) (q (q (q (w 0x45441940d5845a 0x16c38a422d8b32 0x656128819480b7 0x5a2133c3170751) (w 0x944392416981b6 0x77c154428184a6 0x2ec3d582911652 0x12400a877d0e0a)) (q (w 0xaf41f042a180b6 0xe1412e42f58fa6 0xe145e583a684bb 0xe8c13b8b228663) (w 0x9dc4bc87d284ef 0x102420887131822 0x2f43818331080e 0xa841e4877d017e))) (q (q (w 0x2b1a13bc05b070a 0x104417a809505a6 0x2fc1e4827704ba 0x16c1c282a10efa) (w 0xf2401a8b5c84bb 0x97612e870a84ef 0x3bc06d87c1055d 0x182c05d829708ca)) (q (w 0x12412e805b0efa 0x14742a9405b8e2a 0xa860fe8a7e84bb 0x4e217ac8b90305) (w 0x2ba43b68331834e 0xd9622383f4867f 0xd9438985950395 0x5405187030f6e))))) (q (q (q (q (w 0x12920e5c05b0092 0x277c24880f909d2 0x1c342ca89a11316 0x8b415087130e1e) (w 0x111c3be80bb0e0a 0x72c1d3840704e6 0x124140805b070a 0x2f44bc422d8e06)) (q (w 0xe9c204822d04e7 0x1df440581cb0752 0x72e02d8385088e 0x3e443083a31141) (w 0x28c526821b0e1a 0x16ac38580c10e22 0x16c0e58049045b 0xa8633681688503))) (q (q (w 0xd9610d80e5021e 0xe141d384070092 0x3c401e80ee86df 0x5aa01ec2a10cda) (w 0x51426d82e9165e 0x17bc39d816b8a2e 0x2d6c154827914c2 0xf408781df118e)) (q (w 0x1cdc00580c10e7a 0x7842d5843f077e 0x16c02480ad0166 0x78614081cb06de) (w 0x29842f7816b0e1d 0x77c54488c716b6 0x2c01e8185021e 0x1c443bc8365015a)))) (q (q (q (w 0xefc0f0870b0182 0x112c21f81cb0092 0x101c2d58b9d089a 0x16c1c28281074e) (w 0x2b62c58242807b 0x1eda01ec03d0e05 0xf601e8703002a 0x1c4c060c6110205)) (q (w 0x72c01e81038e16 0x58c399416b8092 0x72c1df816b02c7 0x3520b5c03d087e) (w 0x8cc11a85e904fa 0x5ac129816281ab 0x1241df843f007a 0x94c116403d8396))) (q (q (w 0x94c0e5810300b6 0x12f435b41638092 0x2fa412f80910ade 0x2462d585ed0eee) (w 0xe141e48bff0bd9 0xce4357809104e6 0x10341d483c90bda 0x1dec3c8877d082a)) (q (w 0x24602d83850b56 0x12412981cb0205 0xf601e81630122 0x1c0a048c6110329) (w 0x20d4269403d807a 0x58e0ef866c8207 0xbf20b5c1ab0271 0x72e15f83a9001e))))))) (q (q (q (q (q (q (w 0x1c320f0c2bf1655 0x17ba116c70f0dc6 0xb417e425f8a42 0x299a139c2db079a) (w 0xa061c285ab081a 0x17c2150c6b51575 0x184438943658ac6 0x1c2c0038415090e)) (q (w 0xf41c282730752 0x16c2258447087e 0xe741df83e7080e 0x71e1ce81c684e7) (w 0x9ce1c282730749 0x71a1b7c18f0421 0x12220e3c7110c1a 0x207a1f0c60d06e2))) (q (q (w 0x20a40c143f38c26 0x5a407743f5851a 0x4ce24d813282d3 0x111c226844b0d85) (w 0x7d414043f980b6 0x15ba140c2bd12f2 0x2a54105826d0266 0x4ce3ca87911036)) (q (w 0xf3405d828f02d1 0x2e74225843f0502 0xf413983850b56 0x1134225813300b6) (w 0x16c2d58b9d04e6 0x4ce1288385007a 0x5a609983f904e5 0xf34242802d15ad)))) (q (q (q (w 0xefc1ce897907ce 0x9cc2258007070a 0x1e443898433014a 0x111c0b481330e16) (w 0x1e01e843f00b6 0x145c28c8b110e1d 0xc4418c870d0a9a 0x10cc0e380070586)) (q (w 0x1c2c139843f077e 0x4cc389805b088e 0x18d2003c0490e0a 0xe9405280a70c3a) (w 0x9dc1d441338752 0x1c01e83850efa 0x14042c8868c82d3 0x9fa0e3ca0909c6))) (q (q (w 0x8b2105c6730d26 0xe141e482d105b2 0x1c140038169057a 0x4cc2068280800f) (w 0xe1458e85ab173a 0x1e00380488267 0x15bc35a8b1b1641 0x17a413d8673150e)) (q (w 0x8cc3348671034e 0xf1c16c80d5046a 0x12622681f1070a 0x189c0f08451060d) (w 0x1241e681cb017a 0x1c1c2807d002a 0x16c226844b007a 0x13bc08384a88093))))) (q (q (q (q (w 0x15bc29386770d6a 0x16c4583827d04f6 0x1b9c0f88689183e 0x20440b585f281ab) (w 0x1fc0c48ba482d3 0x9f413d80690cee 0xc74180805702d2 0x19a407b80d50626)) (q (w 0x186c31986570c56 0x29c04a861d0c2e 0x2c740f880150752 0x206402d813305b2) (w 0x1df405e838500fa 0xa8200ac007007a 0xafc15e81e10c4e 0x16c58e82d9002a))) (q (q (w 0x20641c2807d03e2 0x1c01e877d017a 0x102404d86b2802b 0x2c7400a8ac7081e) (w 0x1c01e805b070a 0x11340f040158092 0x1f41d2805b0896 0xe1400a83a7014a)) (q (w 0x2062024c03d000e 0xe941d38049184e 0xe1403e81f1002a 0x1e003803d00b6) (w 0x134a00ac1e5055d 0x6444a9403d9116 0x16e088880e8093 0xa72034c53109a5)))) (q (q (q (w 0xf8203ec183104a 0xc8c244407f88c6 0x26e18a82fa812b 0x60a06ac60d1411) (w 0xa455640f78a1a 0x131a014c4b50962 0x2cf2099c51d0262 0x10c4186416989e2)) (q (w 0x2c3a0e5c42102d7 0x1674569422d9602 0xb643fb42738a72 0xa0629c82ec84ef) (w 0xa760798aa10bfd 0xa862b8857d0969 0xb0e20a840d0f95 0x2cba189c1a712b5))) (q (q (w 0xa7c1254319869a 0xc761bb848c853f 0x154a1c2c1351005 0x2d5c085436d86da) (w 0xfe60eb87d887cf 0x14044f281d914e1 0x6345d8442189c6 0x12161b482fe8863)) (q (w 0x58e15981630559 0x1f62249c0ff1389 0xd1424441b5836a 0x2ec46d434b8696) (w 0xda4466449d8796 0xa5652a8294897b 0x24122a4c0551071 0x15462dc85f706a2)))))) (q (q (q (q (q (w 0x1b322abc66d055d 0x142433645678fd6 0x16de0e184708b63 0x2a0a01ec03d09ad) (w 0x7f40a1898b051a 0x16dc26b45cd84a6 0x80c11c87890306 0x16de4c5828c8473)) (q (w 0x7921fcc3f9055d 0x109c2ee45db93ca 0x14262848182884f 0xe02202c0df0809) (w 0x28a22f3c5170246 0x674071460189ba 0x180e146869a833b 0x180c146858b0471))) (q (q (w 0x3de2de80f68473 0x10ee285843b0bb1 0x17662ec85831515 0x177a09dcb670275) (w 0x177a07bc5dd01ee 0x51c14f46038a1e 0x189628685de853f 0x3da315c0511071)) (q (w 0x146c5b0462f8866 0x18fe07d82108c67 0x2cd214fc5a5053d 0x1d603a80710386) (w 0x2d2a0e1c1fd049d 0x1664527424f87ca 0x192e30588828c8b 0x30221dc5910875)))) (q (q (q (w 0x164407b40c184a6 0x94e2c8862e81ef 0x20f203ac1bd00e9 0x1419f462f8262) (w 0xcfe3028194800b 0x12b44de800913f1 0x161c2f0858d0776 0x86c2ca8439043e)) (q (w 0x191456544ad816e 0x58e30881628c8b 0x1342327c433120d 0x14c4004345868a) (w 0x16f4284465186c6 0x92a284c5dd0bbe 0xfd2331c57b0b0e 0xbf21fac28d11b2))) (q (q (w 0x3ba328c2fb0ca2 0x9e42f9467581ba 0xe042c585170496 0xf2c16880bb09ae) (w 0x1a0e22385a51016 0x1a1630685011139 0x1a262c185750bb9 0xc32346c5bb0bb9)) (q (w 0x1f6a349c423086a 0x154234ac0af072e 0x1a0438a46998522 0x177a340c43f088e) (w 0x76c3ec46b78872 0x77415741db855e 0x1b343b241dd8a12 0x1b3438646b98e62))))) (q (q (q (q (w 0x1c042ef87c709d2 0x14340a381828d87 0x1b3413c870d0496 0x16a42de84e90be2) (w 0x1c042ee85df0b0e 0x10e436146c58b4a 0x164c5d386c48d87 0x1c1c36187110d02)) (q (w 0x1a6434946c5800e 0x169436287150f32 0x1a6600387070b26 0x1b1600384390e0d) (w 0x2f9c34581af0c41 0x13bc3bb8275109a 0x1b3410b821509d2 0x8e2363c5c70202))) (q (q (w 0x24d41d9850d0956 0x52c12586630b1a 0x169414787e30016 0x1c341f488690b26) (w 0x1c0423983bf0d8e 0x1a0400387070b26 0x1b1438a87030176 0x1a6430786050e22)) (q (w 0x8e638287030176 0xabc28b81c512b9 0x8f411d871109b6 0x1c1c50586c30d32) (w 0x8ee24a85a5000e 0x1ddc0d786f10ced 0x181438a87b30f06 0x3fc080870d0476)))) (q (q (w 0xb4410a821301f6 0x8e41e583cf0f1a 0x1c0c38087050d02 0x17405a80e88473) (w 0x118c03780f28477 0x142c16484b6847b 0x6d415946998b26 0xace30881b5855a)) (q (w 0x51c29e834b09b5 0x14342858183061a 0x16f42dd86cd0e1a 0x28d434485dd09d2) (w 0x18442d287010e06 0x1c1c385842b0b26 0x51e11c8705000e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10847144930335655264275),(3,712789),(10,140753663148218),(20,73753035317191154599231637),(30,628947897750361596845895303334),(32,126457663250575),(33,9076770979996205637767),(36,490925898380771374),(37,139098153467956),(45,9335097462319832473769),(52,74357830281905344559308966),(57,999912929481638023),(58,9076838540038198648975),(59,113260906021007),(62,140199880671404),(63,1139543211977179343),(65,72543814246061062355009672),(67,14765744276),(72,139103321907369),(74,9445800442560935329997),(77,59928551669828),(79,100067639189659),(80,14429888659),(86,9076820505846466666662),(96,139103321890985),(98,14295687315),(106,9335178533710396661980),(107,120957957210257),(112,596753900130835802982527934599),(115,14765482124),(118,68725181653069),(123,1153060608197492910),(129,609138438975003871658716266665),(134,47834259185671),(147,43985162870791),(153,508963389318815791),(155,17531416839961858464342022),(157,30829600855720029130375172),(163,76473081297127646855348244),(172,14610330245024983646241),(177,139103321915561),(180,37783101318059662709833774),(181,123709890969806),(189,220455974060076),(191,9445872501801690243240),(201,69827377356839),(202,17181368489),(206,130303738986644),(207,8154384215271867187340),(209,12416622646),(212,30239925592079),(214,563000536124137532),(218,1153060609204125880),(221,17181302951),(225,959367338091946117),(227,77380587593330983257538729),(229,15101305038),(230,1783457341564592145),(234,67623992074276),(236,132503634845865),(237,9445872510600199258257),(238,9445872510601608790206),(240,3320796782121629925382),(242,16174760113),(253,237713202851774116047855476780),(256,99517815898244),(261,283758665985802284),(262,47833319546887),(269,101167217803412),(274,563009333827960868),(276,563003834994483255),(278,279805279438555332391464910852),(285,120960574431365),(286,1013423728363749521),(288,855785096552431766),(292,101167217877125),(295,1139534415213011077),(297,1153060608197533870),(302,508963388110798895),(303,572024230469156911),(305,1000293939306824141793743487026),(307,418881500093194260),(308,9076897086833086128283),(309,137451705688242),(313,9408979015306290381007),(315,572019281996062807),(320,9408915964910768808070),(321,16175079608),(322,12818825270),(326,12819292332),(330,140204712960191),(333,140200551833772),(334,631424986976148929156377723030),(335,1040432131183337622),(336,1112516666678870180),(345,1139544861244620984),(353,37782363340203724858834988),(368,906210194089666827543739220009),(371,74357129229057803783684231),(377,9003096605238333579460),(378,120957957406868),(387,224306412503116),(393,567488191758958631),(396,131406002446473),(398,9445818456959310561485),(403,140754468577477),(408,10847144917140509089798),(413,38387453479846891496267846),(415,140204712583337),(416,8456732724),(417,69826572378191),(418,74357719601440902302277839),(419,1153045214430691535),(431,1837530776884428881),(434,69825632911422),(438,508967237542346769),(439,490925348289396781),(442,140204243296478),(444,123709689569425),(445,9445818456959444811921),(447,131956429430928),(448,1071984270166769830),(450,255033179546521786635035754500),(456,1751951388109856789),(461,999917878961954963),(472,73752629416747993952305316),(474,990910679573102740),(478,9261364524272049627284),(491,14966907031),(493,999917878962077846),(495,1139543212782297220),(496,9335137992517187502287),(499,30225285519868054475153412),(502,495452589698506793),(504,633901773121827542677816008854),(505,132506252148919),(506,999899734134145169),(507,52232909922324),(508,9445872510600199258281),(514,9224371956933029675195),(524,495452588557656105),(525,4575211414528975290444),(528,9445872508951535935657),(531,1153060609606975707),(536,558479892791279653),(541,1153060609606852813),(552,51132458647620),(553,4649007398023202455628),(568,76775054650753708889129102),(578,53331011706888),(585,314454301432251563378183651334),(590,455617247499249268558897274962),(598,139102516609205),(601,1062977070777794724),(604,21103522817663573781386730943262277636),(606,53330877685777),(610,1148550411634647206),(618,68726255394893),(620,454893802491289620),(644,9445872510601608790190),(650,631425591254555267487008948396),(665,1153061708514320574),(666,495452587550908438),(667,77380144848956864486310063),(676,508960088904769553),(680,9445881522749001294014),(683,17181311148),(691,77380587498685011130130452),(728,139104396091583),(730,68726725247027),(731,1139515721367593129),(738,5152356035465265054677792481231003),(742,1139537711600148649),(748,42540427918933106160482617329886527656),(749,1153060609002873009),(751,140754468831452),(753,463909248217432086),(755,1044962120431427623),(762,9445881521099398504670),(765,1153061708313116862),(766,1135032458745126981),(768,9003096605238333579428),(769,1153060607593390253),(779,213856219611140),(780,122058542596243),(781,216055242866692),(782,218254266122244),(783,140749837820071),(784,213858904293420),(785,222652312633348),(786,1153060608197492909),(787,224851335888900),(788,59380406575172),(789,508960088904769543),(791,56628540219439),(792,1783487578738401321),(793,34156250045217882449068076),(794,1783494178157273166),(796,3252501),(798,3318037),(799,270245118056177705),(801,3252503),(802,140754468642997),(803,140754468831411),(804,3350807),(805,140204511772897),(806,3219739),(807,77380587534781986662424744),(808,279801652587444636142385905670),(812,3318049),(813,3350817),(815,3219749),(816,3252517),(817,1130507972356915350),(819,3350821),(821,3252519),(822,1564844),(824,3350823),(825,216057927548972),(826,122060489080982),(827,217707194990636),(828,213861052039244),(829,222105241501740),(830,224854020571180),(831,167679415926828),(832,1139511317549015127),(833,574474000446755190729370951762),(834,139104396026081),(835,216060075294796),(836,140754468757724),(838,1153060609204125915),(840,3350845),(841,139103053717710),(842,139102718173331),(844,9335083949870810767524),(845,8523251547150365327510),(847,3219781),(848,3252549),(849,3318085),(850,3187015),(852,3252551),(853,3318087),(854,179771359150084),(855,222657145061452),(856,218259904036963),(857,217709342736460),(858,224307217989731),(859,140754468831445),(860,72543961702884874863845396),(861,33853465129440271045066768),(862,1153061709118423223),(863,3187055),(868,454910295165706260),(870,486444288650321940),(871,486444289657053225),(872,454900949786730537),(873,18135842856281025699545094),(878,8560329705973257527462),(880,68723436593188),(884,77380144857964065217847501),(885,32989040254996),(886,9408668240540568223894),(888,1787980734951243780),(894,9445818456959444811981),(950,47832917008403),(954,56631157776466),(955,69825297096763),(957,69827377741886),(959,95118830026900),(960,563009333223923780),(961,69825297276990),(962,108313439240333),(963,56631157776406),(964,1071984270166614182),(965,572019281995948094),(967,34088551882774),(969,9408839395470833500310),(970,69827377725500),(971,60480052568134),(972,140204713083100),(973,192970331111500),(977,1148519072331514006),(978,55531042136100),(979,1148536114828992690),(980,12416639016),(981,12415582248),(982,7932955736791659724950),(983,69827377872990),(984,30240126828564),(985,572017632124526614),(986,1153060609606779061),(987,12416622632),(988,69827377872958),(989,1153061709319930092),(991,387322213545590788),(992,12483698857),(993,30240126607365),(995,1153060609002873052),(996,572019281995628561),(997,3320765255823988736044),(998,9003024538847128756372),(999,8855473082259450224692),(1000,9335097462319832735908),(1002,140202833264782),(1003,55529901023268),(1005,1139529467276443796),(1006,105015844151461),(1007,140754468872397),(1010,125352715100269),(1011,138544975421525),(1012,14429905077),(1014,1148550411634647238),(1015,140204712927445),(1016,572019281996005438),(1018,9445818464106941382825),(1020,74357940935341591244529842),(1021,33854018585810625662386222),(1022,9445881522749001547998),(1023,9664012297),(1026,32989040255012),(1027,178676679950412),(1028,68726255132717),(1029,572010484829143110),(1030,16980336855),(1032,34088551882790),(1033,4612194980717128228932),(1034,454892702644117542),(1035,100617327853740),(1037,69827377856604),(1038,454917442998018089),(1041,9445818464106941382829),(1042,140204578291884),(1045,1026919676791791668),(1046,1026920776303419446),(1047,563017029805252677),(1048,9076870067985173766183),(1050,1040433780048076967),(1051,6788973843355584536625),(1052,62128917102600),(1053,62128917102660),(1055,563009333223923732),(1057,563003285440069692),(1058,1130537659036631188),(1059,1126021967399051474),(1060,140202498285778),(1061,8560320698775009263749),(1063,436895898602676292),(1064,12349530288),(1065,12752191537),(1066,609126650398519927660924878935),(1067,1126004372998119578),(1069,30240126844950),(1070,45633423851542),(1071,132506252427473),(1072,563017031214735452),(1073,1148555359906676919),(1074,14765162643),(1075,68725651243059),(1076,1031445275444158597),(1077,9371909852130196578344),(1078,9076811516241478590614),(1079,563017031214342189),(1080,990910679572062229),(1081,9002984003701568995476),(1083,60480052420678),(1084,495452589698629654),(1085,572024230469492830),(1086,77077544414117043620905126),(1087,74357239914028594649227462),(1088,1148557008301646007),(1090,9003074083391569952837),(1091,4685981960860659916841),(1092,101167216762901),(1093,1144046262788087982),(1094,120957890240660),(1095,38387490413869084560539692),(1096,55617339674526364237086783),(1097,140202833838288),(1098,17181843640),(1099,1153045214162247888),(1100,9445818456959042117839),(1103,571985728915503451014106456151),(1104,563012082606833700),(1105,62126970511368),(1106,62126970707985),(1107,17181376657),(1108,572013781216305199),(1109,131398552535110),(1111,1153060609606975713),(1112,139105000128737),(1113,1139534413132390545),(1114,1148519072331612326),(1115,9002839869818506649734),(1116,14765482132),(1117,56631157776422),(1118,1153060609606951141),(1119,8855473099851636269140),(1120,56630687973398),(1121,572025879736934494),(1122,609139043659283615057878253734),(1124,1153060607929024717),(1125,8892371100950437871782),(1126,43985028849681),(1127,17181376575),(1128,62129655119889),(1129,8523224525002509566087),(1130,9372026932528314458153),(1131,60480052453414),(1133,55617339886213690410459230),(1134,572019282331623472),(1136,120957353230469),(1137,549493036112338963),(1138,76473561092595009954095198),(1139,131951059410985),(1140,140203907670193),(1141,8855464055267173736489),(1142,16107307089),(1143,9076870068535266418886),(1144,9261364533069014925476),(1145,454896551270432809),(1147,125355601207437),(1148,9003002017000365129797),(1149,4612194980714644938793),(1150,3136320334185749331972),(1151,62128917086216),(1152,508960090381459488),(1153,6789217026189180969028),(1156,12483698833),(1157,12349472831),(1158,4685981958111746252841),(1159,69825498669118),(1160,4685896383670841393178),(1161,9261373529272213880982),(1162,8523395679932774531204),(1165,37480722248671019093557292),(1166,77380661294669605875671081),(1169,53332421550148),(1170,572010485097603104),(1172,633902378470248625024578281678),(1175,45633893752854),(1176,999917327528108167),(1177,17114833111),(1178,139105000063189),(1179,463924642386993193),(1180,9003002018649834406069),(1181,1139529467276443829),(1182,626471412470538323193282412624),(1183,69822679752751),(1184,247725470047715335),(1185,1148557009710989502),(1186,130299712094288),(1187,17181958320),(1189,8265141262350884061334),(1190,572019282331623504),(1191,563012082607079492),(1192,572025879736918076),(1193,274751466596843564),(1194,4612172457768168833068),(1196,567488191557648428),(1197,567488191758975020),(1198,62129789739056),(1199,990910679573217428),(1200,1026941675615436981),(1202,68725651243067),(1203,9408965508355497582782),(1204,69827176046639),(1207,17114734768),(1208,37480832969667857997201452),(1210,4132331908230449299472),(1211,486444287844851717),(1215,463909248687333417),(1216,30239858483222),(1217,247725470584791078),(1219,68725651152941),(1220,68726255427661),(1222,56631425687559),(1223,56631627227183),(1224,59380540940324),(1227,1135029716073300092),(1228,105007051849766),(1230,77380661380308928101482672),(1231,59380540940356),(1232,139100503318692),(1233,55531578957860),(1234,3763586205431351590988),(1235,69825297080375),(1236,141295700902000),(1237,68725584339004),(1238,134702322122836),(1239,56631627014151),(1240,9003002018100078477460),(1242,572024229395554336),(1243,22542538678277),(1245,53331616120840),(1247,4612140933121606918180),(1248,53332622827552),(1249,990910129817288885),(1251,7383104139014794921884396546482217),(1252,69826370846779),(1253,454892702778335252),(1254,33853944789827131569438764),(1255,33853944789827131569438781),(1256,15053047628335000698926),(1257,68725651497020),(1258,130306893258900),(1259,14295687349),(1260,9408947493957323702462),(1261,9076798001594171441302),(1262,68725584339012),(1264,140753663148177),(1265,936845489248256133),(1266,1153060609002873019),(1267,77380587633869974691815598),(1268,1824027674583752780),(1269,1783495277937418316),(1270,906210194089666827543604756526),(1271,563012082606932016),(1272,14698053772),(1273,1144046262788145329),(1274,53331616104480),(1275,68726255534157),(1276,130307430326404),(1277,463901001544548359),(1278,56631426146372),(1279,5172623582532897679568312717508646),(1280,131407076188294),(1281,828762947890700311),(1282,563012083211083824),(1284,9445872513900143747292),(1286,6789217039383924580437),(1287,563012082606972988),(1288,130298906689604),(1289,3542193746401240399948),(1290,139104395657399),(1291,62128917299232),(1292,508966138030718993),(1293,74357424381469331744276614),(1294,62129319985231),(1295,104466155225230),(1296,56630687957060),(1297,104465954087057),(1298,73753367372096930460377261),(1299,62128917299292),(1301,12147925126),(1302,17114833109),(1303,247606143699950350403966746630),(1304,572019281391935567),(1305,104466088394897),(1306,1153060608667295957),(1307,486444290798026772),(1308,55531511914516),(1309,131404458352765),(1312,9003002018649834406021),(1313,8117526774613903057030),(1314,549493036112338997),(1315,9445881514501254799550),(1316,9445881516150522241214),(1317,8523368657784919343254),(1320,1153061708313141438),(1321,1153061708312993982),(1323,9076770979996205965462),(1324,9076798002144061571207),(1325,999917878962151559),(1326,9076838537839242788999),(1327,1130525566757953671),(1328,572025879736934462),(1329,114903528841233),(1330,9003002018649833898131),(1332,74357129233564152391417988),(1333,9445872495206566863053),(1334,1787976332609732614),(1335,139104395952228),(1337,609136020754362200886062203014),(1340,7932955736241568268438),(1341,17249050750),(1342,9335065929974743187652),(1345,8523251547150365376678),(1348,38386715538020300621275180),(1350,17114603704),(1351,139104396083420),(1352,1842018980395655174),(1353,2535603286540910613948541442342918),(1354,563017029805056045),(1356,391858252256043027),(1358,16617114660564635238629881849370001412),(1359,563000534513369133),(1360,131957436235919),(1362,563012082607030308),(1363,17180385329),(1364,59928753053766),(1365,1153061705090981983),(1367,631423777755100336306609701014),(1368,572025879535558743),(1370,1080994217999433876),(1371,1153060609606975701),(1372,9261364524271848161428),(1374,999903583162974343),(1376,121510263562405),(1377,122603130593312),(1378,16980517069),(1379,1837521980522930254),(1380,463926292661051433),(1382,9445872508401713119380),(1384,454892702778163205),(1386,463901001544704022),(1388,9445746397716005175508),(1389,33539064520742),(1390,60480052543575),(1391,60480052568151),(1392,604181237950323938583386914886),(1393,54432000286740),(1395,62129185644621),(1396,47832447107091),(1397,563017029335531597),(1399,234198726703366148),(1402,4686036006804967432272),(1403,563003286044188752),(1405,9408852905719624155286),(1406,1153054010859307213),(1407,100616656699542),(1408,62127776063527),(1409,307043285955912527111399260236),(1410,10256777048639016419346),(1411,69826371084375),(1412,38386900045993434027507756),(1413,53332622811168),(1414,309514329703929954547395837996),(1415,30829305680793252013326340),(1417,140753394712749),(1418,16980353230),(1419,53332153065540),(1420,572024230469533775),(1425,234199826416320516),(1426,1783478785128718412),(1430,572025878663061566),(1433,9076870068535266394247),(1435,4095641109555126394930),(1436,463904850171043881),(1437,463901001410486280),(1439,14905532195049400811564),(1440,116561924366485),(1441,549493036447842323),(1443,423386199232012307),(1446,3394583752918373408805),(1447,55531914371117),(1448,968378385838825638),(1449,9076901570639759335590),(1450,463922444504588329),(1452,68726725238869),(1455,201764276387884),(1457,4612194981816908029993),(1458,69827377856572),(1460,572019281593335895),(1461,34156176249234388490338350),(1462,55531042127892),(1463,8302034750498370273430),(1464,17181368496),(1465,3394583758416468148230),(1467,68726255476821),(1468,69825901322327),(1469,563017030879060045),(1470,283753167957860360),(1471,143617668984422448746939432964),(1473,68726725271643),(1474,1148555359906676951),(1475,68726724976693),(1476,14610393325660497461292),(1477,27203708975711765798461486),(1478,990910679573217413),(1479,62129789599789),(1480,436895898468458528),(1481,30829748429675369062522886),(1482,563017031214809165),(1483,6375989316),(1484,1013431976379195575),(1485,4685972948712528855103),(1488,16980476129),(1489,120959500714117),(1492,572013783833829438),(1494,67627347927078),(1495,572019281996005414),(1496,558479892791279660),(1497,1004359347591372841),(1499,68725986926624),(1500,508950742586228783),(1501,14647106637931078631428),(1502,56630687752199),(1503,56631426015279),(1504,25994192765705135744663556),(1505,563017030140862524),(1506,508950742452011053),(1507,14647097629632178044934),(1508,62128782958640),(1513,572025878461669447),(1521,76472970819353781642633384),(1523,76473561164703732423573598),(1528,243207025671061508),(1533,77380586962747861326274601),(1537,1819484489450373164),(1546,130299711840327),(1547,74357498236005667501957255),(1548,9076626847213796294806),(1552,490917101146767368),(1553,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754684,get4 s2754684 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754684 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145c1c0878910a9 0x15943c185ed04f2 0x8e62d284470d06 0x42456882c10fad) (w 0xe2c57386b28583 0x2bfa1a5c3cb0de2 0x16c40ee43818176 0x84a0eec4390d6e)) (q (w 0x162c54145b183e6 0xb4428b827909b6 0xf2c1e787b30f06 0x24438586810b4a) (w 0xcfc38a82510286 0x51c38281430702 0x946057800a828f 0x2c3a19fc0af10c9))) (q (q (w 0xcc0d5870d15a2 0x8cc3b685ef0a1a 0xfe413c866d1022 0x177c12a85a902a2) (w 0x7c411381b50bba 0x1c0c00387070b26 0x184421587990e2a 0x1c38385930976)) (q (w 0x16c0814381828e 0x17b44fc84ab0a2e 0x16a42de8a410766 0x177c344857b0b0a) (w 0x1fd2081c5930bba 0x1c441ac852f09c2 0x10d45b4847d061a 0xfa408184070846)))) (q (q (q (w 0x111c0038707077e 0x101c0da41038e16 0x229c379836908fa 0x89c223810304aa) (w 0x1c2c00387070b26 0x1a4a081c1470702 0xfe614b87990aa2 0x164c08187150b3a)) (q (w 0x6c2081c0070e0e 0x6a449f85211602 0x9d4345862104fa 0x10d6223877706ce) (w 0x2fc11a8037079d 0x1c4421a8714806f 0x634081860f0c0a 0xe0438587b10dd6))) (q (q (w 0x51c38181f10b8e 0x51e31285d88207 0xc321c0c593156d 0xb2426b84d3069a) (w 0x16f42dd83bb106a 0x12542c9857b0b0a 0xc3221ac42b09be 0x50c11c46258592)) (q (w 0x143421a423989c2 0x10d65d085dd159a 0x27543c2828d03b5 0x1a74163468381d2) (w 0x17743418ab88d17 0x28c21c86111742 0x16ec1ca88468d07 0x3ec54e46c38872))))) (q (q (q (q (w 0x184421a46c58202 0x7c436244358872 0x10d412a82b28d8b 0x1b1e2dc8380886b) (w 0xdac09346cb8ec2 0x112c1c583ca824f 0x1a0e2c986828dc7 0x10d2372c0070e0e)) (q (w 0x28c372842b0b26 0x1c2c00387070206 0x18de31b80aa886b 0x1a3418646e58c2e) (w 0x18342c9848906ee 0x28d2346c42b00fe 0x1a3422c830d0a0e 0x1c1c346c42b00fe))) (q (q (w 0x1c2c21a860d000e 0x154c27a8b88886b 0x1acc31883630aaa 0x1b9400b821089eb) (w 0x23400786e48423 0xe0c15a83cb11fe 0x2b841db83b505b6 0xd9c1f48b69080e)) (q (w 0x11cc38380a3077e 0xe345a3460d888e 0x10d430687108ddf 0x40c38385930e2a) (w 0xa7c06b460d800e 0xf2c25e80bb0de6 0xed42c68383056a 0x1c38384390fb6)))) (q (q (q (w 0xefc1f484470146 0x40c11c870108e6 0x16141ef89348473 0x10e43ed800d076a) (w 0xfa438380a30dca 0x1bbc2398007077e 0x1c140f88447006e 0x40c21a860d0472)) (q (w 0xf2a11cc7030e2a 0xf7e3728bf1071a 0x10d613e81251021 0x1c1c2c9860507f1) (w 0xfe611c859d000e 0x98a306c0bf1281 0x272411985f10786 0x124c311827b0b66))) (q (q (w 0x23e2131c1f10c1a 0x21c410b44938146 0x2742378c1010da2 0x84437547258cfa) (w 0x164c0ee421183e2 0x29f2397c60f03bb 0x28c56642cf859e 0x1cee27488848e67)) (q (w 0x2b3239ec5910c01 0x7c4479475f8872 0x1de60f88ad48ec3 0x1df62bf858d0485) (w 0x12da249c4930d9d 0x191439a43b18762 0x71c2dd86248e6b 0xad436741c79412)))))) (q (q (q (q (q (w 0x1e3622b85f48f0b 0x1ed42dd807f0619 0x1fe2158a350a0e 0x60a283c2970a65) (w 0x16f402d81d90a6e 0x16e27185010b06 0xb3a0eccadf0e1d 0xb3e21585931482)) (q (w 0x2b7202dc05b038d 0x10fc28b87750ad2 0x14ce28b8a52838f 0x159a29bcaab10f1) (w 0x28d2399c7650e66 0xba426d47918a16 0x2f8a0a4c53d0292 0x29ac24642e9849a))) (q (q (w 0x164c2ee8585059e 0x10ec18642cf8856 0x10ee3128a7d0b0a 0x19ea139c46104e5) (w 0x13a435b479d84f6 0x1c0a3cfc1011322 0x65c4a347a1816e 0x1eec3cc832b0a22)) (q (w 0x191411c41978b26 0x17742d4887b0e3e 0x21ac39187210b26 0x65e21c83bf032e) (w 0xcae2c984930acd 0x1da427485850e6a 0x164c3cc85df0bba 0x1d8a249c1970872)))) (q (q (q (w 0x1f3c19586b910f6 0xc9c1dd80a30206 0x17b413c8b130a22 0x177c27484470be2) (w 0x164c2ee85a90b0a 0x77424981970c8a 0x1bbc37241038872 0x714299854e832f)) (q (w 0x1e642748693128e 0x1c8439182950f76 0x286437f43278b26 0x19b40ed877111aa) (w 0x10e42ef84e90a1a 0x77419386c70b26 0x159424e41038206 0x15943ba432790f6))) (q (q (w 0x2a9c2f8449390f6 0x177427485a90aaa 0xd9c5b484070bbe 0x2eba24ec593088e) (w 0x12743884533825a 0x1762081c10303ba 0x12ec46e84e909ca 0x40c365449d8b26)) (q (w 0x127455385ee8bb3 0x16a41fc875b0a32 0x164c2ef85dd0a1a 0x17640ee81030eba) (w 0x127628c853483bb 0x161419581dd0eb1 0x19141c084e90e56 0x40c38d84390d6e))))) (q (q (q (q (w 0x23dc42289348207 0x77605b80e9156a 0xcae239860f0205 0x17662398a7b0205) (w 0x77235cc32b0e21 0x221a0eec4390b26 0x8e4387851911ca 0x18142c9843903ba)) (q (w 0x40c38085d90d72 0x776386832b08e6 0x29ea2ecc06b1579 0x40c0ee86c7888e) (w 0x28c36641dd88e6 0x18144358a168d97 0x40c3078721077e 0x8bc3d946ff88e6))) (q (q (w 0x17b40d785268e37 0xbec02982c68e3f 0x246a390c3671072 0xb64170852b02ea) (w 0x1a1c34e86df0e42 0x14ae1b38b030cf2 0xcac24083670e21 0x110429589a88657)) (q (w 0x171c1958447088a 0x12642398103000e 0x2c2a195c6ff03ba 0x11cc081832b0d8e) (w 0x187432b80f48657 0x83447f88a500a6 0xe2c1c6841b062e 0x12cc24a84e48837)))) (q (q (q (w 0xad427480f9096e 0x154466855502c2 0x194c07a452b83a2 0x12ac49a46c78cf2) (w 0x15fc2c283b509a2 0x24f449d80b70a2e 0x164c387849507f2 0x124c20d83c905a2)) (q (w 0x11f420387150686 0x1c041b380070b8e 0xefc1f481030c0a 0x111c38a441b88e6) (w 0x40c30286b90836 0x40e239832b03ba 0xd2a0eec0bb0f0d 0x2f45dd432b85a6))) (q (q (w 0xbec00982c68697 0x1a84592441b85fe 0xbc42e44ab8836 0xe3454c402f821a) (w 0x4c02b862d0c36 0xb645de82fb05fe 0x18b62c184da80af 0x12b638187b70959)) (q (w 0x2ebc28c871b0fe1 0x8e4387872f0e22 0x28b438a84470412 0x1ae60818151095a) (w 0x902193c3270e21 0x1c3c005814103ba 0x17342db81c30162 0x1eac34087030096))))))) (q (q (q (q (q (q (w 0x1ae4382810302a2 0x1c3c50a83268097 0x1c5402582090472 0x5443d58681145a) (w 0x12e35c87050206 0x1c3a081c2d10995 0xc7c25741c387f2 0x1ada0eec37d0646)) (q (w 0x12c38542398c1e 0xd644a281468097 0x124c28c843f0912 0x1c4413b870c828f) (w 0x1cc213bca2d0e2a 0x9dc0e1431f8e66 0x51c38a42778e5e 0x28b421585930e22))) (q (q (w 0xc9e3c8830c828f 0x139413b81470385 0x12c308804b0e5e 0x51e02586110c8a) (w 0x92a13bc3951091 0x183c346437d8196 0x14640ec45b78096 0x1c343888a2d0e2a)) (q (w 0x24bc46041d98b6e 0x2e605c800a8b6f 0x16e215805b01a9 0x132a06aca2d0e29) (w 0x16a2e6c879045e 0xb642e6405b8c1e 0x16c06a87110a32 0x1a060a381d90096)))) (q (q (q (w 0x54434087ab02c5 0x1c420b1c1470096 0x12c02d81630f16 0x1c3c06a81d9028e) (w 0x356143885680b7 0x16a0a3c32b079d 0x52c1be405b87f2 0x58e04686e48297)) (q (w 0x12c308864500b5 0x133c1a6853e8097 0x161433183e3037e 0x16e2d085f90bf6) (w 0x10f20ecc2bd1025 0xf941ec42878802 0x14bc477432b8726 0x10060928b7e86fb))) (q (q (w 0x14fe30e86350dc9 0x1442322c48f0961 0x203456c45118b22 0x192a340c6c3083e) (w 0x28dc396468d8b3e 0x11c12546b79056 0x184422a86808d73 0x1c9c00387288d87)) (q (w 0x1c6e2b88b528dff 0x1a02390c4570d79 0x1c384472388b2 0x1c5a396c6c30e57) (w 0x100c0ca80e50d96 0x164439686810e8a 0xe042ee84e90dfe 0x107c3da86c31742))))) (q (q (q (q (w 0x2e82201c6110b76 0x4044c8868189d2 0xfe437f86c38e8e 0x12c1df86110f6a) (w 0x654126817e8d97 0x1bfe025872682ff 0x1c5c3a284330d95 0x1b2e30881950096)) (q (w 0x18443658591115d 0x46c14682ac8d97 0x1bd2156c9a1049a 0x176c48487490f92) (w 0x17bc13c82af038a 0x1d343428747117e 0x184415683f90096 0x1b2c2de85b90b52))) (q (q (w 0x1c5c3618744855b 0x5fc37f83f9032a 0x5fe0258611055a 0x187c121857b1161) (w 0xa3415585db03da 0x26840fe86110236 0x934327824d1166 0x65630885c7135a)) (q (w 0x7b630883e5059d 0x1c643a786830acd 0x184421581ed0e52 0xc3422d83e083db) (w 0x3a455a824d865a 0x18442b380a31742 0x1c5c39384330e8a 0x5fc0ca81ed0e86)))) (q (q (q (w 0x14ac37a41958806 0x12243a4835906e6 0x116c38b859107c2 0xc342858ba083db) (w 0x100c308843303da 0x7b60ca817f0e86 0x10ec22d839b14d1 0x169c1c983e5049e)) (q (w 0xdcc29586f6849f 0xf84244875306b2 0x118c38c842b0b22 0xc9c3088403049e) (w 0x100c308819503da 0x267a0bfc09102fe 0x1cac0bf4195857a 0xb4428b88c483db))) (q (q (w 0xea42748628849f 0xaae38e82bd0bbe 0xdcc37d88eb11a1 0x116c1f08489063e) (w 0x23743b142ad8c22 0xf440e289f309a2 0x139c1468489055e 0x143c19188c9063e)) (q (w 0x1da4156830d0fbe 0x13a434485a70806 0x10cc17482ab1742 0x5fc04881ed1102) (w 0x159c35b42ad8c22 0x5fc30882ab055a 0x13a4048843305d2 0x93456640919742)))))) (q (q (q (q (q (w 0x2e8404880a301d2 0x7b420186110866 0xa3406783f08123 0x18445d0850d03da) (w 0x1bda048c4330122 0x136a0bfc75311a2 0x16241ec41ed8b12 0x9362c884b50542)) (q (w 0x17ca150c57b1225 0x9da155c4490a3e 0xf4c1784277884a 0x13cc2758a2e855b) (w 0xba614787ac859f 0x11e3f680470989 0xf7a178c26f0c7d 0x102c1834197832e))) (q (q (w 0x166c05b87cc863f 0x16042c683d8816f 0xcb61b5852a864f 0xe6e33e86db09fd) (w 0x5a21efc4470925 0x15321f8c5af0b5a 0x15a45b643f98c66 0x26440c5815a8807)) (q (w 0x140439e443b81fa 0x114618b84508927 0x1316275854b0835 0x2f02227c79b089d) (w 0x152e0f880a5014e 0x2aba2b3c3370f95 0x3cc2cf834f06aa 0x16260528bc686ab)))) (q (q (q (w 0x4d609a82dd0995 0x2942edc389074d 0x298450188788c3f 0x9ec31046298a32) (w 0x74e33f81d28c67 0x1e0231fc27b1391 0x20fa327c2b709e2 0x1174436467f8822)) (q (w 0x1a1619084868d07 0x253a35bc4e91035 0x1b0e15e8b6d0ad2 0x228205bc42d016d) (w 0x283c2b48b6d041e 0x92a365c2bd129e 0x1bd62d380cf051e 0x193a1fac0cf07e9))) (q (q (w 0x6fc2a0464f882a 0x21820dfc4d709a2 0xf941d945418b56 0x1bde02f80e28767) (w 0x21bc137810703a9 0x275444684b683ab 0x13440a184e68dff 0x110423e44db89b6)) (q (w 0x15941e6471786ce 0x2f2428f87ae8e33 0x1c9e43388f28e3b 0x1aba394c7a50749) (w 0xb941be472d85a6 0x4ce099816886fb 0xf62398c8171831 0xd462d184d106a2))))) (q (q (q (q (w 0x1cce21b84250619 0x1cd62d182e510fd 0x1e3a18ec4290639 0x125436e473d84f2) (w 0x1d0e13684008dbb 0x1892188c311058d 0x2c41db474988ce 0x26721cbc59b072e)) (q (w 0x1074186475d8c0e 0x334063800a8ec7 0x3240054781922a 0x115442f478b81a2) (w 0x18a222ac487091a 0x102243c4cb0246 0xc743b14041869e 0xc761f284551132))) (q (q (w 0x7dc200434f8c26 0xdd6236837488ab 0x18a613d827d12a5 0x15523b1c3670a99) (w 0x9a42e241cf839e 0xdd62cf837484d3 0xbca1bec5a306f9 0xf8a281c6250a06)) (q (w 0x17822e2c0cf0b4e 0x33c07743ad875a 0x1fb402382ec8f23 0x1e66350841a808f) (w 0x15423cdc98d13f5 0x181414ac59f052a 0x163411f83e28aa3 0x1e960fb8264847f)))) (q (q (q (w 0x213a3d6ca230d35 0x13741be47b3856e 0x17c638f85f086fb 0xd6c2f6833905f5) (w 0xc4171471f8892 0x11f2171c2fb0602 0x292a3ddc44906b6 0x32412347bd85d6)) (q (w 0x9423e2c5a7040a 0x6342544251816a 0x18421b80e88f93 0x21603580848f9b) (w 0x26c2073c0e71211 0xb9a3e7c5970596 0x15407a42e7819a 0x9419482cc8fa7))) (q (q (w 0x17fc2c38242804b 0xe3432843298b42 0xa2450f47d78716 0x1dc07547d99212) (w 0x92e10180db0496 0x17c43bb81af16bd 0x16ac2258b070ef6 0x1d2c00387548eef)) (q (w 0x166408d82228e97 0x1f862cc8a248fbf 0x1f8e2d282eb182d 0x234a0a5c5a50295) (w 0x1cac38347eb81a2 0x165c31284ae8fdb 0x1f7610187dc8fe3 0x122058c0b10171)))))))) (q (q (q (q (q (q (q (w 0x2e62ea804984b2 0x14041798ac10925 0x474100821e8927 0x432100c21b0b32) (w 0x167c341410d8ada 0x11fc58684808d07 0xcc411a47f39616 0x22ac2ff43318466)) (q (w 0x26a3fac5a90ac6 0x1144311881b0576 0x26e292888f0cf6 0xf0c0fb8b370451) (w 0x1db42db844b0136 0xaee5de82d90ef6 0x1bbc3ba838b0135 0x2ef415d827b0bd6))) (q (q (w 0xc54554409b85b2 0x1eba15dc4511036 0x1db63bd85b7835e 0x141a3fbc0e70111) (w 0x11415645078c12 0x200622f8b98855b 0xba2390c5bf0e41 0x183c28442e9819e)) (q (w 0xace21982b28a13 0xd421aac46f06a9 0xa3c3c8435185ca 0x1ca615e87288f23) (w 0x136a1d8c5990761 0x54419644db8b4a 0x170c06f80d4865b 0x181c2df878c81ab)))) (q (q (q (w 0x1e362748b6481bf 0x160c41281b309a5 0x26942b741b38b3a 0x2d940c788049007) (w 0x105c40d480f84de 0x105e33c86c102d2 0x2e42360c0070e89 0x260c0ad481386c2)) (q (w 0x96c12c8232902f 0x140447888bc84b7 0x296240cc5910c1e 0x299240fc59f08ba) (w 0x1a1444b40af815e 0x12c3a3468588be 0xfdc2274821800e 0x20864108750904f))) (q (q (w 0x1eba414c33717a5 0x132a199c3350666 0x19d219ac1a7035e 0x101c074446988d2) (w 0x19d629d88248997 0x11c22f1c12d0bc5 0x1d40e082ed008a 0x189a03ac88b069a)) (q (w 0xb401741c181fe 0x111c4488ba8805b 0x2dcc1d5402f85b2 0x20ae1c3891088e3) (w 0x1aea419c4391385 0x2c1241ac40d082a 0xe241838a890c92 0x1db2324c56d070e))))) (q (q (q (q (w 0x1354180483d888e 0xb4c4dd44d58572 0xc24185843c907f 0xc1c27d8b588617) (w 0x2e440d48418db6 0x165c30040b98b56 0x1c863058720908b 0x16a423c01d01d1)) (q (w 0x133c2ff405b819e 0x15e42f0484987c6 0x1ade20386b6909b 0x104c23e83150ba1) (w 0x563078014862b 0x1eba427c8530aa5 0x9ec3d2485593d2 0x13cc0e747a58b66))) (q (q (w 0x2166283804690af 0x5a221dc12d0875 0x62c0e9485d8886 0x205a0e9c54d0aa6) (w 0x2ae41c04817824a 0xc5c417485f8b26 0x125426e87e0862f 0x78e0f182ae8fc3)) (q (w 0x16fe2ce85bf0bf1 0x1b02086c10d0c19 0x109404346c18096 0x1e0c5188a88810f) (w 0x1e0e1b38af6884b 0x6c222ac1f908a9 0x6a429281310c5e 0x24fc0d8482f84fa)))) (q (q (q (w 0x219613689648363 0xed2393c4070e4d 0xed620385cf0f0a 0xe12316c62d0bfd) (w 0x7c43c78235034e 0xe1623585c4834f 0x3ae077835301d5 0x1232077c1f51685)) (q (w 0x1c0a1a9c48b07fe 0x275c38143ff8fd2 0x1fa65c387ca8f0b 0x26c2433c9e70e05) (w 0x63c10b486b8b2e 0x7920c7c26f16ca 0x1b043a7486d9172 0x21c6105877a8d83))) (q (q (w 0x12c2164c2c90a25 0x3ca0cec77f033a 0x115c2df4513808a 0x16fe19f800a88af) (w 0x28c1da423b8476 0x89608082250d9a 0x1bc21dac9a31425 0x11ac1f146cd8e4e)) (q (w 0x5ac24646f185ca 0xa1c071416b86a6 0x2fc16d83ce850f 0xd4e2368780817f) (w 0x152a1e7c86f0fd1 0x7c411982310066 0x8cc22a8236891b 0x1c9e29c8a4688ab)))))) (q (q (q (q (q (w 0x1c943fd83fb04c9 0x9bc3a14265867a 0x1d0e481870287f7 0x1dfe2dd84230bc1) (w 0x3c603682a501e1 0x3c607886f700f9 0xaf436188891141 0x135c03a84d2854b)) (q (w 0x115427985b480eb 0x147c0b444558466 0x1a2e33c868a8b6b 0xdbe137836f0ba5) (w 0xe661cc84670809 0x10162ef85110bb9 0x119e27584f10835 0x9ae0ff828904d5))) (q (q (w 0xa5c23680c70c31 0x14464c08bb88513 0xee62b985850771 0x11f22e9c7b70e05) (w 0x105a30cc3330892 0x18fc5ca844d04fa 0x16ac58387af0f72 0x2f0c4e7881a8def)) (q (w 0x110c2d584110576 0xa4c00a47b78892 0x17c23f4c5090302 0xd6c23a86870dbe) (w 0x2de05b870290eb 0x165c280862505e5 0x21ee22289c085e7 0x23c243fc56d06dd)))) (q (q (q (w 0x165c28148818ae6 0x14844b485528a07 0x105c1b388569107 0xd8c18048858f96) (w 0x25c1e64889862e 0x187419a87d71006 0x2e5450282f705f2 0x25a412f888309ea)) (q (w 0x1441a185ab0a42 0x1ad407742f980a6 0x73c4a9867d0d9e 0xc5c5ca83630a32) (w 0x2d9427a88850c3a 0xd0c2d582f902d2 0x9fa0e7c05300a2 0x19dc0bd834b0d2e))) (q (q (w 0x1db41e582f710ae 0xe2c22583c90ef6 0x1c0a0e7c053039e 0x43c38141198232) (w 0x81e1048206821f 0x1c0a10ec21d0e05 0x92438142218442 0x87e10f87028493)) (q (w 0x1c0a111c2230e05 0x2cc381421b8436 0x86610c87028167 0x1c0a13fc5950e05) (w 0x166438142f98b36 0x44e08987028797 0x1c0a0fec1fd0e05 0x45438141ff83fe))))) (q (q (q (q (w 0x46e08d8702822b 0x95208ec11d0e05 0x82408f42558412 0x27e104809e823f) (w 0x1c0a050c0a10e05 0x258438144f59386 0x166651587028b2b 0x1c0a2cdc7b50e05)) (q (w 0x22dc38146979486 0x1ed650687028edb 0x1c0a0d1c1a30e05 0x304381407d80fa) (w 0xec61d887028183 0x1c0a0e1c2090385 0x1f7c3814209872e 0x2c60588702872f))) (q (q (w 0x1c0a100c2010e05 0x1fc38147d79066 0x1f7e3f0870280ff 0x1c0a078c0f10e05) (w 0x24e438142a5854a 0x9ae13587028fc3 0xe461c880930c6d 0x113a0b0c1d102c1)) (q (w 0x16ac2f7877b067a 0x48c12784b28c6f 0x13a42a982ff0aea 0xcb40af82b501f2) (w 0x228c0b088d106d6 0x5442a181d100aa 0x57c41882fe82c3 0x9644b48b8a849f)))) (q (q (q (w 0x2d9458c854f1706 0x16ac5ca87af0f72 0x23241a3830c86d7 0x167c4ed454f8c22) (w 0x1bde55886f68e07 0x2d92418ca890f71 0x3ec137815b0316 0x161c5a082228317)) (q (w 0x1f1c45e8819064a 0x213240cc3cb0c1e 0x3ec61048338b0e 0xaf44df8728909b) (w 0xc6e18d84fa910b 0x2042445c88310b9 0xf9a0d5c1ab035e 0x2a7c2eb85af09d6))) (q (q (w 0x6ac2a941af8baa 0x7fc43e488d8392 0x2e1c080831a90fb 0x25ba18dc1770dc2) (w 0x72412e489191d2 0xe561ca830c84bb 0x276235cc0450d71 0x21dc1e4457d8afa)) (q (w 0xf26222851b05be 0x189a43bc6071491 0x46411148978062 0x27a42db890e9133) (w 0x1b5436c89cd0c42 0x13ee2e784fb0f76 0x13ea2dbc1ab0bdd 0x206c18a82590322))))))) (q (q (q (q (q (q (w 0x16ac3bd8bc30822 0x1f2c16189d289f7 0x17405980e88c43 0x1b561ae854c80bb) (w 0x226e11387ab0481 0xb8a44ec38911c5 0x2c045d648a38d4e 0xbea452c5191106)) (q (w 0x2bba455c2b706c2 0xe240078623167e 0xadc1b08aeb0602 0xb740c88471139a) (w 0x10445e187b71036 0x22b62d584430892 0x6864b481a11759 0x22be40880330f1d))) (q (q (w 0xa1e0128325050d 0xe2401880a70d59 0x22ac1d588ff05c6 0xc961b382b70f66) (w 0x9aa356c58908e1 0x1a1c45148ab8b7a 0x158c50885e09147 0x6443e448b18b52)) (q (w 0x22ce5a687288f93 0x129c4b885630e3d 0x21d417144a78952 0x65425186a70ac6) (w 0x21d620789710d0e 0xb5c27e85890dad 0xd6c2b182fb0946 0x13f620788750e3e)))) (q (q (q (w 0xd1e308842b068d 0xd1c1f2804b0e11 0xace2bb82b2868f 0x1c3c2d182e507c5) (w 0x1e3c05d82b31672 0x1fb422d8611119e 0x89c12a8701068e 0xaf4340899e8567)) (q (w 0xa54387870d0d03 0x1fb4383861104e6 0xd644a64273868e 0x108424484e90e22) (w 0x1a0438684331742 0xacc3f6845b0c22 0xd1c38382730e2a 0x134429e825284e7))) (q (q (w 0x94e386849509be 0x2ad425180a30805 0x2e841f084e9052b 0x94c24c82bd0866) (w 0x9cc38785a305ca 0x116c38386110566 0xc32129c3470fda 0x94c3088ac50e46)) (q (w 0x1f04301855684e7 0x1c8c2de8255061a 0x184411385dd036a 0x6d62c9842b04a6) (w 0xa5638682bd0529 0x10bc2ef84e90a16 0x6d438382730c22 0x13a428682948567))))) (q (q (q (q (w 0x107c2dd85df080a 0x184438382b3061a 0x6d60da827304a6 0x117c21780950bbd) (w 0x20841a48344812b 0x1d5c23188870912 0x1d3c273830d0ea6 0x1fbc28686030096)) (q (w 0x15ec51a84e90d12 0x153c1f280c10e02 0x6d4215859b0b76 0x12c0bf42538c22) (w 0x19b415781db038a 0x9fc2a783e504a6 0x166c2dd8a3509d2 0x1fc0da86110856))) (q (q (w 0x1fe38381b50c22 0xc0419682bd0e19 0x9fc38886f311da 0x6d4060417f8ffe) (w 0x16ec04a830c8183 0x18440da84330b36 0x12241b9817e812b 0x1fc30881b50866)) (q (w 0x25422d80c10e02 0x10cc04a845b07c2 0x1f6a03fc07f0e56 0x9f42db40958b0a) (w 0x14ac2b881608183 0x1aec3cc417f82a2 0x113419d41b58d66 0x1c1a129c3330a46)))) (q (q (q (w 0x1e0c3834273800e 0xace44286d0852b 0x225a19dc2bb13d1 0xd1618082fb001e) (w 0xbec007803115dd 0x239c1b643478602 0x1e721a4c7110de6 0x19ea1b6c27d101e)) (q (w 0xa0426b4373970e 0xa1c074428189a6 0xf8609687fa850f 0x87a0b9c1730e01) (w 0x1c02201c5750b16 0x18643244115822a 0x15cc2c3821e880b 0x11341998ae0883f))) (q (q (w 0x234427587588843 0x121a215c1d102c2 0x1c02217c51905b2 0xf14328416f82de) (w 0x1a7442d835d0622 0x1b1430b83fb111a 0x7c430680ff0202 0xc46136838b071a)) (q (w 0x64444872d05f9 0x205c372867b00a6 0x84413683110f62 0x18342b2838d0716) (w 0x1aba188c1f105e2 0xb4c1b1856f0b5a 0xbf418088a10d6a 0x14c4db8019025a)))))) (q (q (q (q (q (w 0x1abc1b182e08867 0xd8e2d585ad0b96 0x13ac4308b830769 0xcdc1b1856f0d6a) (w 0xd2c37783cd1182 0x19f437384330c3a 0x201437086770cf6 0xbc430687b1102e)) (q (w 0xfc44f6436383e2 0x1b9c0a9856f0b56 0x19dc33e8ae90d62 0x40407f81f10d8a) (w 0x8542b58b4e876b 0x1b421e6c4311762 0xaf4364839f1166 0xcf4392439f97f6))) (q (q (w 0x10ce1b38af487e3 0x58a22dc4f11299 0x121e4578163802e 0x1782210c2d30841) (w 0x22bc23844d19102 0xbe4111452b891a 0x28c01282868a9f 0x140411c42878756)) (q (w 0x155e21c885e8473 0x296a1ccc5c30731 0x160411f457188d6 0xc261848502847f) (w 0x124a281c2f90fc1 0x29c56844938b22 0x6860d281a08aeb 0xa020d2c5210b69)))) (q (q (q (w 0xa6412542818b3a 0xa662ce88488497 0x1dfa2c0c4111069 0xb7c129459b84fe) (w 0xb7e07f86c484a7 0x1dda262c4f10989 0x8943664305860a 0x77e0ef8700844b)) (q (w 0x1c02087c10f0e01 0x79c38041d783ae 0x7a60f4870083cf 0x1c02271c4e30e01) (w 0x138438044df89be 0x44e089870089c3 0x1c020b3c1670e01 0x4fc380413d827a))) (q (q (w 0x5160a28700827f 0x1c020a1c1430e01 0x45c38041118222 0x5960b28700822f) (w 0x1c020a0c1410e01 0x5c4380416d82da 0x5360a8814c82e3 0x4820a7c151029d)) (q (w 0x54408f412182a2 0x139e0a884e6823f 0x162272c15109c9 0x54412a405982a2) (w 0x95600386f682a3 0x5fa196c5430659 0x21345b2417f8a86 0x11b438145ad84de))))) (q (q (q (q (w 0x12bc0cd811e8b6b 0x7a40b8419b896a 0x135e0a184d68b6f 0x17c22dec0930dc9) (w 0xaf415945c393d2 0x210c1078a388567 0x172e15e84110e52 0x12ca26bc5a509ad)) (q (w 0x50c44d45dd8f1a 0x18363d488508c07 0x18460f487a90561 0x86a25bc597096d) (w 0x18662e986178f42 0x7c0b287c50015 0x5963d485b6803f 0x16de0a187a90f45))) (q (q (w 0x161c2b980b31131 0x109e2dd84268c93 0x112423a88830f95 0x1ca22ddc5ab0826) (w 0x22d2265c1010996 0xeca328c1430f52 0x11434d43b38726 0x135c14687a905da)) (q (w 0x184c271856085db 0x1ac0a7456183d2 0x21607380848d03 0x17e2344c51b0da9) (w 0x47a33ac5fb0cea 0x7402c40238046 0x1c4c0258706803b 0x84c00b810a80b3)))) (q (q (q (w 0x19cc13681f30dc2 0x45c0b6411f8cbe 0x10e0218a1a8cbf 0x107620e84290619) (w 0x902112c4eb0449 0x1c12068c14101a2 0x26644b340918122 0x106449b85170ad6)) (q (w 0x45c4254141825a 0x21ca214c4df092a 0x104079469b8596 0x1f740b846bb87b6) (w 0x60a123c241048e 0xa6c1018241027a 0x1a24359413d8dda 0x26c2e687b88537))) (q (q (w 0x75c0c1409b85b2 0x50c27081708d8b 0x1b360f382a882e3 0x6600d80190f61) (w 0x13ac0ea8b8712b1 0xd8e188836283ab 0x1ec4375826d05bd 0x16c613685b085bf)) (q (w 0x13c437081c1060d 0x1a8416341c182d2 0x7043598001041a 0x17420e0c4eb09e2) (w 0x51a228c4f108a2 0x91c0b746d58696 0x1ebc5df856682df 0x124444785ef0f2e))))))))) (q (q (q (q (q (q (q (q (w 0x41c25242478b56 0x166c3f844a589f2 0x1f1c24984dd06fa 0x252a2b3c501092a) (w 0x34236bc2ef0e06 0x2472376c2910f52 0x1f1a37bc2d91766 0x4fc03444938926)) (q (w 0x207c539406989c2 0x1ba209fc59f08ba 0x208c0d946e989ba 0x60a0d9c52d0eba) (w 0xabc2e0853b03be 0x4fa29dc5f90bf6 0xf9419585fb069a 0x23f209fc45d0726))) (q (q (w 0x15d4522879b13fa 0x1c340f882bd0922 0xcae383870f0e0a 0x1a021f6c3ed0e1d) (w 0x1414422457580da 0x7a415745058222 0x143408884b08d03 0xa8c14e41118b22)) (q (w 0x1b5a380c5a108da 0xf6c2c6834d0d72 0x11b415183dd10c6 0xa8c02d46d78b42) (w 0xe8c1a2405b88da 0x6245e24703814a 0x297c50083d88313 0x167c2fc85fb0b0a)))) (q (q (q (w 0xd54234830c87b3 0x104415a828688d3 0x1c8e2b1879a850f 0x287434485cf15c5) (w 0x16140208afa8d13 0x167c22e829d01e6 0xb3c14d472d819a 0x26ac37580a50b12)) (q (w 0x1c8c5e1429b83e2 0x1c4a14dc1f10536 0x161c36b42cf9266 0x1c143d482e9019e) (w 0x75c03e472387d6 0x174c14b82a903be 0xfdc34481328e9f 0x4ce208867f15c6))) (q (q (w 0x1efc4ad81ab0269 0x294053848d034e 0x193c14d826d0266 0x104454f8711052a) (w 0x17943a7870b03e2 0xb3c391870f077e 0xa5c23683d88267 0x4ce099860907d6)) (q (w 0x1b1214dc0910e25 0xabc2e0867f83be 0x182c2fcc2970bf2 0x4ce099845d0b3e) (w 0x2094362c51712cd 0x7140ef81d712ba 0x1f0c47f47238552 0x173c1fc47538032))))) (q (q (q (q (w 0x1c1a1fcc40b0826 0x182c02d41338266 0x1c1c099872a80b7 0xa7605d829c8267) (w 0xf9a287c50f0619 0x1bac3d885b104de 0x1d5e209890087cf 0xa443d4814316a1)) (q (w 0x8b23aec1330e0a 0x176c116c75306ce 0x176e40888af0a96 0x13a42b986c50a99) (w 0x137c08b84b3096a 0x1c341438353092a 0x10fc2ed827907d6 0x12ec0ec878306ce))) (q (q (w 0x10442e383bf0266 0x1c2c167875d0e22 0x76609988910e56 0xa1e38886cb0e19) (w 0x1674305845d0bf1 0x4ce09981d90e56 0x4541e580290435 0x8820ecc49509be)) (q (w 0x1a4014818303fe 0x12543ef81150796 0x4cc3a7402989c2 0x7662e981d88267) (w 0x1872093c2db024d 0x285a110c66b000a 0x27ba259cbb7164a 0x19940c6810b02b2)))) (q (q (q (w 0x188c3d886eb0b62 0xf9a0cbc6ef032e 0x1e3c055851103aa 0x18e4335834b000a) (w 0x4ce09987068a23 0xa0401d804502dd 0x167424a84df0dba 0xa5c29d403b8286)) (q (w 0x116305859d08ca 0x1c220b7c2dd0c55 0x265a140c0071266 0x1e4a29dc43f0f06) (w 0xfac06786d70b0a 0xa042f2853b0e0a 0x198c2ba80768bb7 0x33c380835501e6))) (q (q (w 0x1c2ed870880ef 0x161416881408aeb 0xfac2cf83dd07b6 0x2ec09985e50a76) (w 0x15d409982810ef2 0x1d4c3df41418e1e 0x1c29dc77902de 0x1d2c3a884110c3e)) (q (w 0x4cc00385750282 0x50638587110502 0x2a3203bc2a300ed 0x16c0a0428182a2) (w 0x5060a081330502 0x1caa0a7c1bd029d 0x7240ad41418282 0xbfa0dec31312b6)))))) (q (q (q (q (q (w 0xb5e1ae805105ae 0x2f0a189c18912b5 0x19da1aec26d0b5e 0x15d630f861d10ca) (w 0xa663d1858d0531 0x16342ff84cf0de9 0x33c1ed83dd0b0a 0x11b42ce83eb0e0a)) (q (w 0x5060a085e5050a 0x6ac142c1c912b9 0x187c200881112b2 0xb3c208835d05e2) (w 0x50461181f10bca 0x1b220a0c70b0266 0x1c42265c4cb0146 0x161c14c41418282))) (q (q (w 0xa0214cc7a7019e 0x1cac099814100b6 0x14d413c86c480b7 0xd020a0c12d046e) (w 0xd0602d82818bca 0x5062cf829d0281 0xa7602d83ff0e09 0x27fc56d818912a5)) (q (w 0x4b41b3825d052e 0xa74208859f0e1e 0x11b4099805b0682 0x277439d8b58853b) (w 0x2e5c39d854c899f 0x4742678453067a 0x179432783eb06a6 0x11f41e58495077e)))) (q (q (q (w 0xd04208805b053a 0x16bc0e48952853b 0x21844f785d701fa 0xa7438684eb154a) (w 0x4cc02d83410822 0xffc39b429d86ce 0x2cc4708222899f 0x2c1f58a588baf)) (q (w 0x47443087588bb7 0x2cc2eb8223080e 0x16142c385a90bb6 0xa5c0a080a10ae6) (w 0x16c3ad84cf0b3e 0x50614e83410266 0x3a4153819f0619 0x18c059824913e2))) (q (q (w 0x1b403e40638232 0x24244a389e300c6 0x36c185843d0642 0x1be4078805d01ba) (w 0xfac1a9842b0166 0x16c2e3859f0266 0x11b41a0829d0282 0x1b6028815c80c7)) (q (w 0x1f2059c2970ce9 0x17ec0dc800b0c92 0x1a3414b89470e5a 0x117402d860b0142) (w 0x1664100407d80c6 0x4660ff87f881e3 0x74446881610fc9 0xbac0668afa8267))))) (q (q (q (q (w 0x1a342c286490016 0x167c30580b30142 0x16c031807d08ba 0x16e383872b0e22) (w 0x8dc11a81f712b1 0xfe01f814e80c7 0x16c00383750e11 0x7e4046823480fb)) (q (w 0x53e02881e08283 0x17420b0c1f105e1 0xc320cfc5d50322 0x14b430380df0dd2) (w 0x1f603e870681bf 0x1cf20f0c29714a1 0x167c1ec83dd0176 0x2a0fcc07d0726))) (q (q (w 0x181449442018142 0x1bac2d883f88493 0x15bc248870c853b 0xa74051839110d6) (w 0x20ec3fa82b510de 0x1f41ce859f077e 0x101c1b3875303e2 0x10428982ee853b)) (q (w 0x6bc20389b08617 0x20142cb82cb0146 0x754189870d07ce 0x216c3c7800b0262) (w 0x2ec0668131818e 0xd9c14b830b0b6a 0x1c2c38781f10ea6 0x1f42f287050e22)))) (q (q (q (w 0x59c39141af859e 0x13a438684af1102 0xad42e888610ae6 0x1fd414e89670afa) (w 0x167c168834d1076 0x2ec0984167852e 0xd9c17381670b6a 0x1c44385870f0ea6)) (q (w 0xb3c0d7870503e2 0x1f41c9859f0bca 0x182c0fc87048263 0x4c603e813107ca) (w 0x1bb41c982ef0b89 0xee20b3c07d0262 0x914156878b016a 0x20ec4b382b50b0e))) (q (q (w 0x17142cf82d1069a 0xa441c9870b02ce 0x1f409887110f52 0x59c305813e82cf) (w 0x167c03e81310522 0x19407441318e9e 0x2c18680b502cf 0xf8c04e8206835f)) (q (w 0x125c145834d0b1e 0x164c30289430ffa 0xe4c2cf85b90aa2 0x9e4091862c813b) (w 0xf8c05d878f10b6 0xe4c2cf853905ca 0xa240d741d580fa 0x75452e873304ee))))))) (q (q (q (q (q (q (w 0x6be1c9859f0e0a 0xa620eac07d0262 0x75409882910f52 0x514175887c83ab) (w 0x1a5c087821f0806 0xe4c30b87a10e66 0x2e120fcc5d305f2 0x1e840fc841f0a72)) (q (w 0x7542e9813100fa 0x2d43e7413186ea 0x5dc4e68b8683ab 0x1c4c04e824883f3) (w 0xc4c369409d80fa 0x5bc1b38141111a 0x1c3c29d812d1672 0xefc38281610e22))) (q (q (w 0xc2a103c1310bca 0x2ec13c83e306aa 0x1cdc3ad87791672 0xe4c2cf809d040e) (w 0x1a6a04ec13100fa 0x6bc04e42078b2e 0x19142b7409d80fa 0x3e407f85bd09d2)) (q (w 0x16c42d781f3170e 0x10dc0b341af8dc2 0x31423482510016 0xa4403b80cf14ba) (w 0x1f404e83930b3e 0xa0403bc3750262 0xa5c05d8468813b 0x17943d087cd00c6)))) (q (q (q (w 0x167c09986f300fa 0xd9c12e812d10ae 0x27d445140638262 0xfbc20384f5056a) (w 0xefc3ab8a170906 0x13c4163416786ce 0x3417082e309d6 0x1a7c35286bf065e)) (q (w 0x1954329830d0016 0x3d4050827714ba 0x17941df87a10f9a 0x1bcc1b38393073a) (w 0x59c387859f0266 0x1f4098870500c6 0xdd403b809d0e22 0x36385807707fe))) (q (q (w 0x115c39386850619 0x1e3c13c860b027e 0x2ec1f2859f0e0a 0x2dc03e800d0d06) (w 0x1f4400800d00fa 0x21aa006c46d001a 0x2a544e640638c4a 0x203438940779036)) (q (w 0x1c441b384830822 0x16cc195409d8e0e 0x7145b584990c1a 0x22944ae87631606) (w 0x1c541b3870f0a32 0x45c1264131801a 0xad415e870d09be 0x12ec172878105c6))))) (q (q (q (q (w 0x1c4c4f586a90262 0x10fc1f78411081e 0x1c541f58a170906 0x341df83670e0e) (w 0xc34388832f08e6 0x18343a0409d813a 0x1b6c333810b0f62 0xe8c2a68b8f09fe)) (q (w 0xcf40e282bf057a 0xefc2298bc913ea 0x120c2088409061e 0x1d3450b800d06ce) (w 0x1f4209fc09d001a 0x1c3401384df092a 0xb8c03282bd01d2 0x1c4c09884bb0f02))) (q (q (w 0x11cc1df841107d6 0x101c2218449087e 0x27ac35483670906 0x274187813f142e) (w 0x12fc44e40278e0e 0x9e013871080cb 0x4e204ec00d0e29 0x18fc58288af00ca)) (q (w 0x2a240bc85b315b6 0x1ec4375818d04ea 0x120c381841103e2 0x1964098925060e) (w 0x4c6389860f055d 0x11d4295827906da 0x7a4306870500ca 0x27a4321866b0d1e)))) (q (q (q (w 0x9c1df844913d6 0x1baa032c09d1026 0x128a09fc7b10862 0x1c3413c82bd06ca) (w 0x2a3c3e389e109d2 0x160437987130c1e 0x11fc1b4835b080e 0x9c2a180650902)) (q (w 0x2782013c707013a 0x172c03b40658c1e 0x1de22184490b56 0x1bac3d8818d04e9) (w 0x23fa0b3c6910e06 0x74c09f807b0746 0xaac28f827d0aa6 0x11dc4d3841108f6))) (q (q (w 0x9f40d585f2848b 0x23fa126c13f0493 0x74c544807b056e 0x9ec13e8b8f0aa6) (w 0xaf41d0880283a7 0x2a441a28135056e 0x1aac171427583e2 0x172c1b688ad056e)) (q (w 0x1de13e87bb00ee 0x77c0eb80cf0e61 0x1c142d3828f0552 0x2b1418641df8f56) (w 0x914072871101ba 0x4fc56380a3065e 0x77c4d3824902ce 0x11ec23b84110e26)))))) (q (q (q (q (q (w 0x17ac0e94245880e 0xd9c23e84430a56 0x1dc09841d38f76 0x1eec23c852b04f2) (w 0x34c41540778e22 0x3d432a864d0d0e 0x11f44d3836906c2 0x74c38881e900ee)) (q (w 0x91430f87bb03be 0x9e01383bf013a 0x1de13c85eb109d 0x11dc20889a70499) (w 0x1ad424f82e281a7 0x19c42b782150d56 0x4e404c808d0cde 0x16cc31f8519045a))) (q (q (w 0x1c1a098cb0103e2 0x11ac1fa4027804e 0xe9438183a88273 0xb5402988fd060e) (w 0x248c17d8301061e 0x12bc01582b5059a 0x10241fe402b8962 0x16cc4e482610886)) (q (w 0xafc1cd891b11fa 0x131c0ab8301056e 0x13a4015848f143a 0x9744ae8763171e) (w 0xd9c24c816f0a32 0x1644013870f0057 0x203409c830c83a7 0x1bd209cc50b0a1a)))) (q (q (q (w 0x74c38840438086 0x74e04e802709ca 0x15e41f580cf0085 0x1dbc2d3802b0aee) (w 0x11cc0e9873f0ed6 0xae04e802709ca 0x16ac1b3888b0f05 0x206c3dd87110087)) (q (w 0xac0e9c41106ba 0x2b24386402b813a 0xae013802b0e1e 0x1b1a10ac8e50ec5) (w 0x120c23e83250886 0x8b61b384bb0f76 0x35c030801d0111 0xa7c266830d03ba))) (q (q (w 0xa8433187bd14ae 0x178415385850b0e 0x168c09c87ad03b6 0xa3c4068591092a) (w 0x33c23984070de6 0xfac116836702fe 0xac1df84730e0a 0x9c04e836702fe)) (q (w 0x740e98712803b 0x2b1a00ec711013a 0x1ca438185630e3e 0x22608086c9103a) (w 0x57a0eec739105a 0x1544ae82d10bce 0x1c320e8c1d10a92 0x11ac18680610996))))) (q (q (q (q (w 0xb9428785e0845b 0xf6c1fa85850aee 0x20342d1822d07ba 0xb44315422d880e) (w 0x10fc4f583db0d5a 0x8b43dd832508fa 0x33c1df83670976 0x77423983eb0de6)) (q (w 0x139c0e8809d06ce 0xae013802b003a 0x74c3b385fd0111 0x27401383670056) (w 0x644253402b803a 0x268c25489230da2 0x172c08082bd0e52 0x274013802b0eca))) (q (q (w 0x8c268401d803a 0x3a42c180250dfe 0xbfa011c5910bc2 0x1ca2012c2fb029e) (w 0x4bc0ae402b8202 0x1f24368408980a2 0x104415e86c909fa 0x29bc389412f8812)) (q (w 0x150c2038411025e 0x1bcc1478064829f 0x940c8c3690e26 0x33c1ed82d10f6e) (w 0x187c2a1843f0886 0x11f2012c02b0f76 0xac01284fb0322 0x27438283eb029e)))) (q (q (q (w 0x150c1df802708e6 0xce448d401d803a 0x54c41c895d0aaa 0x4fc0c48adb02aa) (w 0xd9c44686eb0f62 0x20ec60a8ac6804b 0x28c1d187030046 0x10242038769004a)) (q (w 0x10443b98367081e 0x123427781bc8047 0xaf426c86cf0ec2 0xefc3b880230202) (w 0x8e013801d001a 0x2ce445788fd1005 0x34c2d9827b136a 0x104461181f1027e))) (q (q (w 0x34e21a840f0812 0x59c36d89c7158d 0x103c20883671076 0x12341d1827b0e22) (w 0x2a220a7c3bf01a6 0x12342b184ef0e3e 0x1364097881d0d9e 0xefc011814f057a)) (q (w 0x103c204801d004e 0xe7c3e387688047 0x53e2a187731352 0x3ec313812b00d9) (w 0x103c2048a89158e 0x1442c4865680db 0xd6c4fa830101ea 0x12341d184bd00da)))))))) (q (q (q (q (q (q (q (w 0x308c09780d3014a 0x10440118543029e 0x9c00683bf080e 0xadc0124023803a) (w 0x11f401583ab07ee 0x14ec192402586ce 0x9424685eb1606 0x110c3dd802b0c3e)) (q (w 0x10a012c36708fa 0x1eec012881b10ca 0x11c40958ada804b 0xc1a021c6eb027e) (w 0x110c2f585e904ea 0x1c42036c7bb08fa 0x961df809d004a 0x15d41fd803510b5))) (q (q (w 0x1e5440784fb0f6e 0x544f286fa806b 0x1b2032c60f00ca 0x1b625e8369056e) (w 0x9e403680650e25 0x187c1df8043091a 0x27421a87bb0056 0xac30f8c23006a)) (q (w 0x942a1809d086a 0x7600e80270046 0x1c7a011c5210509 0x3fc4e686a3058e) (w 0xc6c37088f30db2 0x5dc0f98b8704da 0x9620584130b56 0xae0f781230de9)))) (q (q (q (w 0x1d2201ac4df0961 0xf4c1ab404388d6 0x6e41bf846b01e6 0xabc0ed830d036e) (w 0x3dc2ef82930a16 0x1f9c3834065884e 0x27655085fa80db 0x2a069c293055d)) (q (w 0x26c207bc2510f9e 0x3ee128800b1746 0x2a00dc01b058d 0xe4c2d18a5d0852) (w 0x4be2d18a5c8257 0xb9400589f30cbd 0x135c3f187c509a6 0x137c2d384950286))) (q (q (w 0x6a458081b0827f 0x31c1f1414f84fa 0x9b4137867682a7 0x59e191883282ab) (w 0x204037873301cd 0xadc4e6406f8fb2 0xe9c1d585d1070e 0x163401f8a788103)) (q (w 0xfd201fc0410b8a 0xfc079404188be 0xa3c073c0cf007f 0x4a40d0815e82ef) (w 0x64605a82068253 0x110c4f4835f08b5 0x6a6292820a8343 0xbb204fc09f04d1))))) (q (q (q (q (w 0xf4269817d0a7a 0x125426f85a50286 0x5f62b983bc807b 0xd201dc7a90075) (w 0xd627484950b2e 0x50c27080ad09ad 0x92a056c5a50f52 0x7ac0f280db01d6)) (q (w 0xaba075c2af051e 0x146c40341b18c26 0x6de2aa855308ce 0x25bc283873310d9) (w 0x119414b809c8373 0x298204ec0bb0faa 0x21da0dec5190b9a 0x165c03241d1852e))) (q (q (w 0x67416440658872 0x125404f84b50962 0x1943b585a309be 0x1961c982270b2e) (w 0x28c032875f0ecd 0x61c0458a2e80cb 0x20ec2aa812b0062 0xad4274804311fe)) (q (w 0xfa2045c4b50962 0x3e40f8821300ca 0x2541c04065900a 0xeda04ac0a30eaa) (w 0x12542cb83510d26 0x1c3c386871309be 0x28c03280950726 0x22a032c1f10426)))) (q (q (q (w 0x1c341b384df092a 0x7c4388870f0e16 0x18542c9880501f2 0x15fc0a280748117) (w 0x125434a87db0016 0x1d4436084df0852 0x28c30a808b07d2 0x2d9203ac1f10426)) (q (w 0x1c3c38a870d006a 0x3e403a8065006b 0xd402c4065900a 0x201407c839d00ca) (w 0x23c3d28b9280cb 0xc406086e50282 0xad447f883b1162 0x164c1c984390776))) (q (q (w 0x254402c87130e12 0x1c2c38a8065020e 0x84c00b80a30e22 0xc61ce81f1100a) (w 0xcfc031814901ed 0x137c088843905ea 0x1962d18087092a 0x10dc03381e7055d)) (q (w 0x67407280e30cda 0x168c0328615013e 0x125421484df0726 0x16417140678b2e) (w 0x1d8c290851f02aa 0x198427482b50d4a 0x42c25884b50cba 0x137c1b3818901f2)))))) (q (q (q (q (q (w 0x1d6387870d092a 0x16438980650e11 0xe343844065873a 0x1ac403380ab0ade) (w 0x16ac06081550c72 0x1d43d880a300ca 0x7c4113870d0b2e 0x1d4c38a870f073a)) (q (w 0x53a032c70b0e22 0x1aba033c1f10356 0x19ec209840b1632 0x16ac136854109d6) (w 0xaac457813080eb 0x2ec412c825b15b6 0x194033807500b2 0x1c2c38a83670312))) (q (q (w 0xc61ce80310e22 0x1c1c003801d0e11 0x2572018c0310e16 0x2f9a032c1ab0c5e) (w 0x1c4c4f484390b26 0x2014085895109da 0x684461406789d2 0x1d4c5d8806680eb)) (q (w 0x19dc330867b0a9a 0x1d431f8367171e 0x18fc013867b0cfa 0x14640328709171e) (w 0x1c2c38a83df06ce 0x17b2018c0310e22 0x4fa032c51f0892 0x8fa01ec03d0f52)))) (q (q (q (w 0x90421f81230206 0xa3c17480cf11b6 0x33c38440678a32 0x1eac1478603113e) (w 0x1c140a187150e16 0x19a045c70f0062 0xf7c38487050f56 0x1c4438587150116)) (q (w 0x59c37a40318062 0x20c0308039010a 0x3ec235806b061a 0x164c147806f007e) (w 0x314067880d0872 0xa3c419814a807f 0x18621c823b0272 0x229a01fc4bb007d))) (q (q (w 0x2df412f406782a2 0x74383406f8392 0x8ec23582e6803b 0x1bcc4068439061a) (w 0x3e424a817f0d32 0xd9c26c87b10e1a 0x741c9870f0b46 0x1c1438981c30e12)) (q (w 0x8cc13c8a328107 0x1b9406b808d0302 0xad447f80510ffe 0x20c05184391362) (w 0x1c2400e8593073a 0x7c40a887130386 0x1bca041c7050ea6 0x1c441b3817f00c2))))) (q (q (q (q (w 0x186018870b003a 0x272c10b81f30799 0x8c030870d0202 0x1c2c38987110e2a) (w 0xe140df40858062 0x20ec40e82d1091e 0x26c4273870d056a 0x214051843900c2)) (q (w 0x1c4c2c985a30e22 0xc4385801d0726 0x1c4c0e187090106 0x1c3c38880310e16) (w 0x1b84275801a80c3 0x1aa433d83cf05c6 0x110c22384110d42 0x285c24189eb13d2))) (q (q (w 0x6e2d58367176e 0x1bcc4f7817f0e19 0x20e388836711ce 0x195448482570ce5) (w 0x19c03c80f516e2 0x1854032801b0106 0x1842e385ab10de 0xc438587150046)) (q (w 0x242c59c401b8e22 0x25740e2870502a2 0xfc00e40618a32 0xd2403083df0e12) (w 0x1c2c38a801b0a32 0xfe38987110062 0x27a42cb81af0cf5 0x10cc22d88c30e1a)))) (q (q (q (w 0x1c2400e839d007e 0x14641ef84e5171e 0x8c00d84bb02de 0x1c44385871506ce) (w 0x9441db401b8062 0x194406585790b1a 0x14dc3c340318b6e 0x1d4c288403f85b2)) (q (w 0xfa42f280310e0a 0x101c5db8b250e1e 0x1c441b38483142e 0xe74006870900b2) (w 0xc6385801b00b6 0x2a7c27881590aa9 0x65c23b8b2510ca 0x144432b80f5024e))) (q (q (w 0x1861b381f10ea6 0x145c26d83d70651 0x1c342c584eb0a9a 0x50c01d86510c06) (w 0xa5c03087050f56 0x1c2c38883670bca 0x1c2402d839d00b2 0xc4387801b001a)) (q (w 0x7bc0a587048063 0x2c07788030422 0x21a405785cf0b92 0xb6c1e086df05c2) (w 0x12ac34384070d62 0x21ec24184b30882 0x1c3c1b38bb7142e 0x164112870d0b2e))))))) (q (q (q (q (q (w 0x102c38b403b873a 0xb84278868680c3 0x19e32986bf0caa 0x19c18182d30835) (w 0xea033c6550d3e 0x1674099829701ea 0x18411280670e1e 0x34384836700b2)) (q (w 0xfa401885e5073a 0x3402d870b0e22 0x20241b940318036 0x1a2c350898f098a) (w 0x4c35986af036e 0x15c09b401385fe 0x1ec264803302ae 0x158c38c851d130e))) (q (q (w 0x1144432854d0aaa 0x4c20984f10eae 0xf2416c8a2105fe 0xd9c02c80610062) (w 0xe74388870b0e12 0x4e00d805b001a 0x2c1bc88470fed 0xaa4101867e8037)) (q (w 0x50c3d4828f0486 0x182c0f040318b4a 0xa8c2ec823a8067 0x2a01dc42d08ca) (w 0xfc43dc4057825e 0x1e6105805b8ef6 0x223c3e583350f71 0x94c5bc82bb031e)))) (q (q (q (w 0x5da03dc5b105b2 0x1fc389408388be 0x1e02045c29b010b 0x10b41f28393171a) (w 0x30c198408f88be 0x1b2c1f380030002 0x1c3c009808f0e0e 0x19ac32181f10e12)) (q (w 0x30438886eb02aa 0x256009808b0b56 0x1c1c20383e51481 0x1c34143878b0a82) (w 0xf4301871b0efa 0x1c143d5828f0286 0xf62f2808b0e22 0x4c3878709012a))) (q (q (w 0xcc41e282fc812b 0x400c80110ade 0x1ec40f883e70d62 0x27e37581550cd6) (w 0xd2c0a385eb0465 0x3040aa809f0582 0x16ac0f882550dd6 0xc60188704815f)) (q (w 0x1c3c3888095015e 0x1c5204ac0130116 0x1c3c04a8045808a 0x18cc24640958026) (w 0xd408587070cba 0x1c5440280f9002e 0x109200bc709001a 0xe1c1d087cb172e))))) (q (w 0x1ac43838a450c9e 0x5c1368155011e 0xf4060886f012a 0x1c542d587110e1e) (w 0x4c0458709001a 0x1b2c0478706802f 0x22c384870f002e 0xbc7110026))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,712789),(6,2089175),(9,16107962421),(10,139104395706554),(11,1080919991433732136),(12,37936842579973),(13,68010194902580316127461510),(14,118211727859765),(15,64986515060305552884154408),(17,572019281592967209),(18,2576175538527085525350891032846377),(19,968390474627194920),(20,609139345632466079587206856744),(21,118209781325863),(22,47832446869511),(23,6789226047682825166935),(24,15502589992),(25,17114710241),(26,628937921307962720864266846248),(27,423386197420032007),(29,1148541614333288593),(31,9445881488104787468310),(32,1013428125940678801),(33,1031446924644491461),(34,127008693534760),(35,9408924972111030304974),(36,490926998093725742),(37,16980287575),(43,8523395679382683140228),(44,8322211924),(45,314474553042879620747771625516),(46,120956010930228),(48,563012082338586711),(49,69219120722232883017269396),(50,572024230469443663),(51,393387354037119481925294734447443802980393),(52,9076883578784056729640),(54,138552692973661),(55,4686022496002326732808),(57,999912929481638023),(58,123325376035417760293773409),(59,6788973838406574014527),(60,314474553042879618548479934508),(61,4686036001306335158292),(62,2089172),(63,16980385847),(64,2535603291679657148182740796276756),(65,1035951623783243817),(66,15100510263),(67,14698586260),(68,56627600588807),(69,1843324),(71,127008694264021),(72,16980385846),(74,1080919989219033108),(77,4686036001306335174700),(78,9445881515601102118935),(79,20771662140680950387602844635439104020),(80,14429610036),(86,8892371083906329796648),(88,117107988676660),(89,9445881518899704086700),(91,123709488275508),(92,4686035995257410584622),(95,51682885427207),(96,572024226576769071),(98,14295687315),(104,7932955736791659372584),(105,17181311151),(106,14698373303),(111,9408924972111030395086),(112,596753900130835802982527934599),(115,8486502191233922162729),(117,9445840983751526899862),(118,68725181653069),(120,125906430509108),(134,47832447131655),(135,95118829191208),(137,90718635196456),(138,125905154768936),(139,125905155432488),(140,74357940935341591244529716),(141,125905692565556),(142,125905155432500),(143,118781573913544846685339688),(144,1026915284114505769),(148,572013780679335944),(151,1040453574143393927),(153,1107954235393515537),(154,60480052191239),(157,30829600855720029130375172),(158,9408668240540165390376),(160,30239120072723),(161,127005875298344),(162,127004801294376),(166,819750800901324841),(168,101717039816745),(169,9076798001593970114707),(170,1783494176009527342),(176,562980193548214313),(177,378322711207911430),(178,8892375579258008961064),(180,37783101318059662709833774),(181,1153045214162190542),(182,8560118009300832780328),(183,508963389251592199),(184,72846303856306410151280680),(185,8560118009300698333224),(189,220455974060076),(190,1130524467246309524),(197,4686035973815725793318),(200,1031443076353794181),(201,69827377356839),(202,59380540940373),(205,604184865318429929678664278057),(207,68727664771117),(209,12415582260),(210,38388006967750691788636218),(211,255033179546553311831286497284),(212,38387490413854239945572396),(214,563000536124137532),(216,132506252198064),(217,633902378396466153429483135184),(218,2271877492634384626566694634569744),(220,140203907522708),(221,17181302951),(222,38388006967746292265566263),(224,170159961016915195970731495582821633040402),(225,139095066730549),(227,131406605639767),(229,15101305038),(230,1783457341564592145),(231,314474553079705566995408035849),(232,140203907621071),(234,1031445275377049733),(235,11879702568),(236,1040457422231470120),(239,14428848168),(241,140750240456849),(242,16174760113),(244,16174686248),(246,9076870067984168173734),(252,309518863434048459936100737077),(253,237713202851774116047855476780),(254,12282388532),(255,12550823988),(256,118206493655092),(260,990910679572701236),(262,47833319546887),(266,626471412470538323193282437214),(268,101715899752500),(269,101166076821556),(270,1098979476094877748),(271,1098979476094746676),(272,119989651124386389173518340),(273,1098976176620339252),(276,563003834994483255),(284,139104396026069),(286,1013423728363749521),(291,314474552710833739215743172652),(295,609138438938087785239549386760),(297,572025879065714767),(298,4686036006805437079607),(301,33539064520726),(305,21103786592985056144139077716493352964),(306,166076406500958993480489496562583478845484),(307,418881500093194260),(309,16778747956),(313,1736791),(319,16980549684),(321,16175079608),(326,12819292332),(330,954831848063377502),(338,6788964831207721967668),(345,4612140928722553610276),(349,69827377602630),(352,55528894136325),(353,37782363340203724858834988),(363,62127708905479),(367,309511305987302251089151295506),(369,12027736550504988786756),(371,9076798001593970188423),(376,562979093835259945),(377,76473450461726245939486926),(380,16443416628),(386,314474553042879636692636508204),(387,224306412503116),(388,8892371100950639321293),(392,309519165185860998826551582761),(394,563017030140936269),(395,68727664648261),(396,131406002446473),(398,1153054010859249877),(399,15053106167432971141196),(403,999917878962077875),(406,1099004210743418897),(408,88859811125191751070040070),(409,69827377635407),(410,56629546967087),(413,14942434725583399936070),(417,69826572378191),(419,360325357074817042),(423,132506252402901),(433,2535581003922767081488068093747236),(437,572025879736991852),(438,14905541237433698803765),(439,563017027187785773),(444,123709689569425),(445,9445818456959444811921),(446,1085494519158989007),(458,117112150016204),(459,1031422182813761588),(460,120960977658043),(470,76473782561670216090820805),(472,584376917884796161216939851828),(473,9003024538847128756420),(474,11419241672601058750221562253872293520290963857445),(485,16443547700),(493,999917878962077846),(496,2271904725501417417611586207817767),(499,309515234996215998633901981700),(502,1035888393273663529),(505,132506252148919),(507,52232909922324),(511,14429904948),(512,17531453724441157293981700),(514,21104029974474172029588672571012210732),(523,21104030014089462360109902238228889646),(524,495452588557656105),(525,11953940565911384195142),(526,123709890928846),(528,604181237950323956727878967375),(535,55617339782629799469310039),(538,571987392802971689),(541,463926290647719977),(551,3542202753600629358668),(552,563017031214538822),(554,309519165370229344977742381060),(568,414377900196921350),(578,53331011706888),(579,25389729855899471699959829),(582,3173222820734921252885),(585,9445872508951670333652),(590,4685981958108659130390),(594,563005485335617581),(597,247617327813474943094565208134),(598,139102515527720),(603,8707894651364685938852),(604,21103522817663573781386730943262277636),(606,53330877685777),(618,68726255362056),(624,132506789404712),(625,132506789388328),(626,131957033582633),(634,990910129817288756),(637,38388006963241044042039381),(641,990910679573217332),(642,8892371100950303449128),(644,1139544862318362798),(650,631425591254555267487008948396),(665,4685981958111276490793),(666,495452587550908438),(671,37782363308647188701167620),(672,572025879736918108),(677,25995041347460474903633926),(679,959364588171853876),(683,1153060607123554452),(688,8892393618949245894696),(691,77380587593332083373301812),(696,118761685901447),(708,1787975784867209222),(714,1026941675615436852),(716,10000318516),(717,1139540462795399220),(726,4686035973815725793288),(728,68723436593172),(733,2576175538829316989266697464004652),(735,120960574341252),(737,8215282099975579702837564225994828),(738,999917328870719671),(745,12415565864),(747,1098999267303923764),(750,70126147029229946549542972),(753,463909248217456662),(760,110621398517234025747955790),(762,9445881521099398504670),(768,9003096605238333579428),(774,12282363944),(776,1153054008510177320),(780,117108994637864),(781,216055242866692),(782,218254266122244),(784,309510702373046261654355296300),(785,222652312633348),(786,1031444175731146949),(788,4685756755037546512428),(792,1783487578738401321),(794,1783494178157273166),(795,38388006891177951707627582),(796,3252501),(798,3318037),(799,69826370822199),(801,3252503),(803,140754468831411),(804,138000320208948),(805,140204511772897),(807,68727060734029),(812,3318049),(813,3350817),(817,1130507972356915350),(821,3252519),(822,1564844),(825,216057927548972),(827,217707194990636),(828,213861052039244),(829,222105241501740),(830,224854020571180),(832,140753663148072),(835,216060075294796),(836,37783101291035316233674772),(840,3350845),(852,3252551),(854,14647129172425581174790),(855,222657145061452),(856,218259904036963),(859,130306959990909),(860,9076694405056833142919),(861,8486502191785355755670),(862,1153061709118423223),(865,563012082606972948),(869,563012082606972981),(870,104465953857576),(874,119990057015827849198100484),(880,68723436593188),(881,69825095983126),(882,378313914779222020),(885,32989040254996),(887,51682885427219),(888,9076838533990616522902),(891,9445881440274957656105),(894,9445818456959444811981),(910,572025879736737840),(911,572024229395554372),(912,140202833830071),(914,33854018585804027250196524),(917,1753173),(919,16980517077),(921,14832804046),(922,8523409190731657134287),(929,6788856733270719103028),(945,62129789829217),(950,9002839860470845849652),(954,56631157776466),(957,69827377741886),(960,1040453574210543748),(962,14295687220),(964,1071984270166614182),(968,122060220588186),(970,69827377725500),(973,463924641380319239),(975,77380587467160916471488553),(976,14295408692),(980,12416639016),(981,12415582248),(983,69827377872990),(984,30240126828564),(985,53332018872397),(986,6788964824610383765556),(988,69827377872958),(989,69825498677327),(991,387322213545590788),(995,1153060609002873052),(996,55529901105197),(997,3320765255823988736044),(998,117111746887825),(999,8449599695888791535749),(1001,158332426133513),(1003,1139528917520515124),(1007,1085494519158644788),(1009,8560329705974398378119),(1012,139104597450972),(1013,8523364137141049639047),(1016,71335183677961896652873934),(1017,37782510954677715259981856),(1021,33854018585810625662386222),(1023,9664012297),(1025,302088200883787143912926838834),(1026,32989040255012),(1029,572010484829143110),(1030,16980336855),(1031,572025875844210733),(1032,34088551882790),(1034,454892702644117542),(1036,9335137994715539210292),(1037,69827377856604),(1043,29017724939481407440912404),(1044,69827377619015),(1047,572013781216280623),(1048,314474552969038610054706028588),(1049,139104060407987),(1051,6788973843355584536625),(1053,62128917102660),(1054,572025878663061551),(1055,53332153065480),(1056,1010196855121254340687550840876),(1065,12752191537),(1066,14942434725584272367692),(1067,563012081197359145),(1068,1148550411634647254),(1069,30240126844950),(1070,2576175538829759720132764454305838),(1072,563017031214735452),(1074,68725651234869),(1075,77380587633869974691758132),(1078,132505916547220),(1079,563017031214342189),(1080,38388006882153158119112748),(1084,495452589698629654),(1087,563017029201076269),(1090,563005484463267876),(1092,563017031214538760),(1096,17114734823),(1097,140202833838288),(1098,17181843640),(1102,549493036313665555),(1105,30830929201459865328386116),(1106,572019281995890735),(1108,572013781216305199),(1109,16980074548),(1111,34088551882759),(1112,9335151500560645791812),(1117,56631157776422),(1118,1153060609606951141),(1121,572025879736934494),(1125,8892371100950437871782),(1131,60480052453414),(1134,572019282331623472),(1142,16107307089),(1149,4612194980714644938793),(1156,12483698833),(1158,4685981958111746252841),(1159,69825498669118),(1169,53332421550148),(1176,999917327528108167),(1179,463924642386993193),(1183,69822679752751),(1192,572025879736918076),(1194,4612172457768168833068),(1199,990910679573217428),(1204,69827176046639),(1207,17114734768),(1210,4132331908230449299472),(1211,486444287844851717),(1215,463909248687333417),(1220,68726255427661),(1233,55531578957860),(1235,69825297080375),(1239,56631627014151),(1240,9003002018100078477460),(1242,572024229395554336),(1243,22542538678277),(1254,33853944789827131569438764),(1264,140753663148177),(1271,563012082606932016),(1275,68726255534157),(1292,508966138030718993),(1296,56630687957060),(1299,62128917299292),(1309,131404458352765),(1326,9076838537839242788999),(1328,572025879736934462),(1329,114903528841233),(1334,1787976332609732614),(1345,8523251547150365376678),(1348,38386715538020300621275180),(1353,2535603286540910613948541442342918),(1359,563000534513369133),(1365,1153061705090981983),(1368,572025879535558743),(1377,122603130593312),(1378,16980517069),(1379,1837521980522930254),(1389,33539064520742),(1390,60480052543575),(1395,62129185644621),(1396,47832447107091),(1397,563017029335531597),(1406,1153054010859307213),(1409,307043285955912527111399260236),(1410,10256777048639016419346),(1412,38386900045993434027507756),(1415,30829305680793252013326340),(1417,140753394712749),(1418,16980353230),(1419,53332153065540),(1420,572024230469533775),(1425,234199826416320516),(1430,572025878663061566),(1433,9076870068535266394247),(1436,463904850171043881),(1437,463901001410486280),(1450,463922444504588329),(1452,68726725238869),(1457,4612194981816908029993),(1458,69827377856572),(1463,8302034750498370273430),(1464,17181368496),(1467,68726255476821),(1468,69825901322327),(1469,563017030879060045),(1473,68726725271643),(1475,68726724976693),(1479,62129789599789),(1481,30829748429675369062522886),(1482,563017031214809165),(1485,4685972948712528855103),(1499,68725986926624),(1502,56630687752199),(1528,243207025671061508),(1537,1819484489450373164),(1548,9076626847213796294806),(1553,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754684 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xd640280f90069 0x3c1c58889082d 0x18e435880ab0ade 0x1401a826d02aa) (w 0x254239811f0cd2 0xd0c2f280070e0e 0x3040f8871110de 0x4c04585ab002e)) (q (w 0x6458486d4800b 0x83c0aa84a91346 0x2544275854104da 0x21bc04a80c1000a) (w 0x5c009808b0b56 0x11438780310e22 0x4a002c70f0026 0x64400540178116))) (q (q (w 0xf9435d80cd018e 0x209c34486ea8063 0x19dc01887070b12 0x7c4417863f026a) (w 0x2e5425d801308e6 0x16ac43788c3087e 0x13ac3868a6104f2 0x3438a851906d6)) (q (w 0x77c018c7110e12 0xd60028709002e 0x6f438287ab085d 0x1c44003805905b2) (w 0xfa01ec035000a 0x4c3058297013a 0x1c5401a80050976 0x23c3874005807a)))) (q (q (q (w 0xe1c16b8a88806b 0x22742b784b9160a 0x16c40aa86430d62 0x16ac43786eb0f62) (w 0x1b2c327843503e2 0x83c310403d9846 0x100402882d702ba 0x12341b6827b0c46)) (q (w 0x193c611803d014a 0x4c21a80350e0e 0x3438a85ab10de 0x1c440028709002e) (w 0x1ac0e5801a806b 0x8f406e80d900be 0x117c3c8804101e6 0xd4382828f019e))) (q (q (w 0x168c00b81330de6 0x1438880130e12 0xc441da401b8e1e 0xd0c0b087b10b62) (w 0x1b8c4014035886a 0x98c1c680bd007b 0x2d9440284f101fe 0xd8a020c5ab03e2)) (q (w 0x23ec0204045841e 0xd61a18035008a 0xac4020c9090de5 0x192c30581330b82) (w 0xd438a859d052e 0x1c44239870502a2 0x4c003870f000a 0xd600d81c30e26))))) (q (q (q (q (w 0x22240378b0910e1 0x17e2d5886f039e 0x14fc5f8838d0079 0x125425b82b5041a) (w 0x3fc27484f10e1a 0x2e1c43288fb01f2 0x9b40f985b10dc2 0x1c441a185ab00be)) (q (w 0x70c389870f000a 0x89c00d80070e0e 0x1074449403d806a 0xcc390853906f2) (w 0x4cc379803d0e2a 0x1438880350b4a 0x1c1c0e187130e1e 0x6e009801b000e))) (q (q (w 0xa3c461843f01cd 0xc400687050e2a 0x12ec00287110e12 0x2a4a018c0170036) (w 0x15a416f8775008a 0xcd4574851b0ac6 0x43409683ed126e 0x4c23981f11672)) (q (w 0x1c00b84bb000a 0x6c01882d90e22 0xcd404681c0806b 0x1464530836b10f2) (w 0x1c1a18b7900f6 0xec009403d85b2 0x1c1c2cb832d0de6 0x1c545b1870d000e)))) (q (q (q (w 0x6c00b8031007a 0xd43828711000a 0x1f8c2c587ea800b 0x1ea40b2816d003e) (w 0x4e0a184e103d2 0xe6400bc3090619 0x141403487330306 0x1a0200dc37d092a)) (q (w 0xa3c075401f84f2 0x149c22188308063 0x16ac5db89b50be2 0x6e2d1801a806b) (w 0xee13784f916c9 0x66c021812f0b7d 0x13742cb873303aa 0xf61c9837d092a))) (q (q (w 0x184c2af8a3b0361 0xddc043830c808b 0x1832022c04506e2 0x25ba02fc00503d2) (w 0x91a035c00503d2 0x1cbc389406f871e 0xae42e1407b800a 0x16ac24283011052)) (q (w 0x1c7c171408f86d2 0x187404c856f093e 0xda4047804f0662 0x1c3401a82c101ea) (w 0x19ac35486590dce 0x55433d867d0036 0x1ec2d885ab0182 0x1ec437581f10a86)))))) (q (q (q (q (q (w 0x4c382800d0e2a 0x1ee002870f0e12 0x1ec04ac34f0e15 0x16a03dc0050e12) (w 0x16ac06082af04f2 0x1c2c04586130b62 0x7a42a1807b004e 0x4c00687150e0a)) (q (w 0x16e002870f0e12 0x1ee375818d0f61 0x14009870500b6 0x142202dc7090e1e) (w 0x140403487f10846 0x168c270837d092a 0x1cbc00240698b26 0x1c4c045870b003a))) (q (q (w 0x2ac5c981408133 0x3d4047800f009e 0x18f432c86e7006a 0x992027c67b0cfa) (w 0x269c432826d0826 0x1c34027827b0c7e 0x7c402d85430036 0x1c5404c85ab0182)) (q (w 0x1c240098705001a 0x2541ce80050e1e 0x22ba00dc0050e12 0x7e0028613003e) (w 0x2c3c311836d1021 0x1c2c05280a7003e 0x30400d8707004e 0x1c1402d80990b56)))) (q (q (q (w 0x1c24009800d0e2a 0x124a00dc0050e1e 0x155a00fc60f00d2 0x41c40287c9056a) (w 0x7c385870d003a 0x203c389808b0c1e 0x4c382800d0e2a 0x1c24387801b000a)) (q (w 0x7ea009c05b0146 0x22bc26a844d088e 0xc14110802d017e 0x1bac04f81090cee) (w 0x16ac06087b10b62 0x1b9400c8b168037 0x1bbc4d380370e4a 0x7c400384471562))) (q (q (w 0x1c2a00fc5ab0182 0x6c051801f008a 0x1c4c38784e10a86 0x1c1c00281e90386) (w 0x1e2200dc013000e 0x5c454180ad0632 0x1c143d58143051e 0x6c00fc1e909c2)) (q (w 0x4c002870f077e 0x157458985148037 0x14b442c8609052e 0xefc0f481c309c2) (w 0x9e00980050e1e 0x9c38a880f0035 0xefc3878005003e 0x4e00981c30e26))))) (q (q (q (q (w 0x215200dc0990e11 0xc0442d84c306c2 0x4400fc0c305fa 0x4600180010032) (w 0x27dc2b7806f0c45 0x441f384910f36 0x16c4339867b0c82 0x16ac45481f10f62)) (q (w 0x64007801e8023 0xcec3d740038006 0x24c2b784bf0982 0x3e0f885ab0282) (w 0x3c05580010005 0x22a40bd867b0c76 0x1b8424382328003 0x2001c1f104f6))) (q (q (w 0x4400186730c82 0x1c54454801d073a 0x60098709001a 0x22bc29182c30d59) (w 0xabc38382790f72 0x22a42d88677069e 0x14309800d0e2a 0x3e1a780048007)) (q (w 0x26bc15d85231081 0x16240d382dd026a 0x3c38380a5014e 0x142a186770cfa) (w 0x4600687151152 0x8cc457854b02c5 0xc008827b0dc2 0x3438a80010e16)))) (q (q (q (w 0x6c00281e90e12 0x1c12000c01303e2 0x3062000c00100be 0xe2d380c9040a) (w 0x1772008c4910949 0x138c08b81730042 0xc00580110e1a 0x1c143d5828f01a2)) (q (w 0x7a400d826f101e 0x3438a8013000a 0x600081850e12 0xbc38586130c21) (w 0x26c38287ab051e 0x40038059000a 0x1ac38a40038026 0xd642b040038006))) (q (q (w 0x1a74017841b0e16 0x1c143d5870d09d2 0xaec5bc8b650cf2 0x14129880f0076) (w 0x164001826f05b2 0x660008013000e 0x14fc56e833d0ee9 0xdbc08285630aca)) (q (w 0x1ec40280bd153e 0x7e13781f1177a 0x7c38287ab0279 0x182414b803f0176) (w 0xc0c280190e2a 0x4c0038059000a 0x6b417d40018002 0x202a001c3610826))))))) (q (q (q (q (q (q (w 0xbca009c5ab10fe 0xf4002401986fa 0x7e000870f003a 0xd407a8055011d) (w 0x19cc33d86550dbe 0x8608086e1086a 0x16ac4b481931029 0x404370802100f2)) (q (w 0x142a1801f0e1a 0x264000800d0e2a 0x89c0a88894803f 0x5aa010c001000a) (w 0xddc57e88cb07a2 0x3540af830d0246 0x7140f581e50ffe 0x84382828f055e))) (q (q (w 0x1c3c000870d06fa 0x7c38580050c26 0x3c1598706804f 0x26400080270202) (w 0x12007c01f0e16 0x7e384801d0472 0x7400f879f0e19 0x14045860f0e16)) (q (w 0x1c4c384800f0002 0x7ac3ff8b3a803f 0x54413c82a9038a 0x3c00282271672) (w 0x2192013c7090002 0x6a43bd4025804a 0x1c54073843f0f5e 0x1c1414784bb001a)))) (q (q (q (w 0x142a18027004a 0x1c5400f800f0002 0xe7404a8709001a 0x1c1200fc709000a) (w 0x1c2c30980210106 0x4002801f003a 0x3e384800f0976 0xbc40c5802b0e09)) (q (w 0x1c54007801b02c2 0x3e0008709001a 0x19cc41f86550fa5 0x2ac401287f30e4a) (w 0x6e003883d088e 0x21b406580b50015 0x10b40628b710062 0x184c00780070e0e))) (q (q (w 0x8438285a5000a 0x6c38586130e1e 0x4007800700b2 0x1200dc0050a86) (w 0x14c09d401d9122 0x5840c581f500a2 0x6c1b781750b5a 0x16400e87150b56)) (q (w 0x1c3c000800f000e 0x760e880468037 0x1c41e80250cf5 0x15409487ca803f) (w 0x8615d81b503f2 0x8408086e1048d 0x94c15d86af003e 0x7e16c800716f2))))) (q (q (q (q (w 0x8646b8aab1175 0x198c35e81c70bed 0x48c09687050b42 0xa5c01f80bb0042) (w 0x400780050c12 0x1540da40218036 0x7c00885ad0026 0x1c5bc82530576)) (q (w 0x8438a401185b2 0x1c02c801b0022 0x142a18001001e 0x10c173800a8003) (w 0x161c986250f9e 0x243c0d285bb1035 0x1d32007c7b90ef6 0x104c18f401180fa))) (q (q (w 0x6e0d985f48027 0x7e414833305f5 0x37c1b884610035 0x1f34186401b8c0e) (w 0x408c4021810e 0x408a8618804b 0x10b443682ae804f 0xa5c0f180b28057)) (q (w 0x1c4a016c60b08ca 0x62017c001095a 0x6600085010b36 0xe4c165804300ad) (w 0x171435c82008063 0x169c1c982cb0086 0x1f5c00081fd051a 0xd600081fd072e)))) (q (q (q (w 0x57433689e10ffd 0x160c1d880f90236 0x183c3e388bd0c8e 0x140400c870f025a) (w 0x15ec1d640198002 0x123c1ed83e3095e 0x2ec21f82d109d2 0x14cc20c8763098e)) (q (w 0x13940968519093a 0x1c541c983cb0e1e 0x400c8711001a 0xc40218152806f) (w 0xe4c15a883b05a2 0xdc3eb803b8b46 0x6600080190e22 0x6438287a10069))) (q (q (w 0x6601787130002 0x64017c08b0e15 0x66389804b0e12 0x60a01ac5a30de1) (w 0x9ac079800b00e2 0x153c2bd866d023a 0x2ec0f783e3072e 0x8dc118843f05a2)) (q (w 0x641c9877b12fe 0x409680a10f42 0x2c1ea8072806f 0x144af80630086) (w 0x2e420384f503aa 0xe4c00c827904fa 0x43d080870142 0x1c3c1be8016800b)))))) (q (q (q (q (q (w 0x1e840438005006e 0x29b433b40058002 0x8c429282dd012e 0x4b43dc897f046e) (w 0x160028708806f 0x110c05d8b6f0e15 0x20a42b58a89046a 0x131c21f84f305a2)) (q (w 0x14cc1b58419172a 0x16ac0968a610a32 0x26c401a8732807b 0x297411980b10176) (w 0x1dec007843f03ee 0x3e00085a30726 0x4c40d885d144d 0x215c007827b0cfa))) (q (q (w 0xd9c011803b00ca 0xf438785ab0796 0xc2007c0010032 0x1cd420e83b30412) (w 0x1c3c007870b07ca 0xe4c0028711007a 0x400c83cb0e12 0x25fc5cd84c8800b)) (q (w 0x1c3c1f682d9025a 0x102c21087fa801f 0xc5405c87a1080e 0x111c596883d1562) (w 0xaa009c0010b56 0xae00086130f42 0x122415a8a630de5 0xe5420e83bb06f6)))) (q (q (q (w 0x122435b855a8063 0x107437e8030806b 0xdc429780348063 0x116400b40318062) (w 0xebc245401788c6 0xabc30084b50ab2 0xa0c00b80310432 0x19b4009870b0c26)) (q (w 0x12ec24a87df09ba 0x641e58543001e 0x102007c001000a 0x5a40e280db1432) (w 0x101c20582af01ca 0x269c13c80b90f42 0x2cb441e80650c2a 0x17942e38473088e))) (q (q (w 0x4e00087110b56 0x200a00bc51904a9 0x105c0fb82330786 0x73a018c44b0b56) (w 0x22245b283c704b6 0x1dec01884f108a2 0x14841a180170b56 0x1ac4318403184aa)) (q (w 0x8bc115815f0ade 0x222420b838b0dc6 0x1484018827b039e 0x4c00b834304aa) (w 0x9c002800f0e22 0x642d5839d0932 0xc02485d0800b 0x14a436f86870826))))) (q (q (q (q (w 0x25fc49b83350ac6 0xb6446b84450882 0xe000812d16aa 0x150c00188590e1d) (w 0xe38a800d0e12 0x24dc2558563062d 0xd9c16c8b551442 0x101c0be85fe801f)) (q (w 0x84241846f0a72 0xa5c2ce87a101ea 0x3c38780670002 0xd9c030832d0de6) (w 0x1c2c1f480030e22 0x641ce83cb0932 0x1438a800d0e12 0x1c3a001c001004e))) (q (q (w 0x1c2400e86070dee 0xfb428b8032801f 0x5e00687090976 0x8dc11981251805) (w 0x1c3c2ce802c8033 0x1c4419686f3002e 0x340138003001e 0x400283cb0e2a)) (q (w 0x1600086188007 0x1c12007c0010345 0x43c240038006 0xd1a001c003002f) (w 0x3b457582b70712 0x762218081139a 0x5cc0b680390ed9 0x138c08a83cb03d2)))) (q (q (q (w 0x72010c0010ba6 0x13ec3dd881b033e 0x1c4c2d5870700da 0x7600080030932) (w 0x178c2f582f708f9 0x19040618535046e 0x11c402981410c36 0x1eec096808902ba)) (q (w 0x3e43e3870f080e 0x1c1c40c860f0ace 0xc03e8715003a 0x438280210a86) (w 0x26dc0a087be803b 0x4b424e8471004f 0x20ca016c7bb02de 0x8742b88713162a))) (q (q (w 0x19ec27480f100ea 0x153431f8b8f0cfa 0xd9c3878519114a 0x4542e983eb03b2) (w 0x1c5438284730796 0x1c2400e871100fa 0x2c0a018c0010006 0x1464299844908ea)) (q (w 0x5a40fb88028067 0xb43dd8443080a 0x193c14a881b10ae 0x1264389806d0b56) (w 0xc383802306ce 0x3d456187808047 0x1c3c3848ac70cb6 0x112428f8214806b)))))))) (q (q (q (q (q (q (w 0x103c019805d006a 0xf2c24c84070812 0xc383807d0e2a 0xce00085c70de6) (w 0x88c58a82e5064d 0x4004859900ba 0x1c3c21f8781023a 0x8c019802d144e)) (q (w 0xc41f5832d0de6 0x1c5400e87070e22 0x11cc00183cb00fa 0x2600087090e0a) (w 0x2400ec00304e5 0x60c0eb82a88013 0x445540238cda 0xc60018706805b))) (q (q (w 0x86a019c001043d 0x43d040358002 0xee00080a88073 0x9fa01ec00104e1) (w 0x417c403f8002 0x10e00083ca8083 0x174a022c00103fd 0x405040478002)) (q (w 0x13e00087428093 0x219a02ac0010b29 0x459140578002 0x16e00087b480b3) (w 0x255202fc001016d 0x431440618002 0x19600080b880c7 0x140a033c0010fbd)))) (q (q (q (w 0x41ff40698002 0x1be000859880d7 0x172038c0010549 0x4089405d8002) (w 0x1d6000810e80e7 0x192203cc0010a9d 0x40ec407b8002 0xa600080288103)) (q (w 0xba000c0010bad 0x10340cf402f8012 0x7dc5758637006e 0x16ac09682310ada) (w 0x1ffc0e2815e806f 0x9e430989e1055e 0xefc03e8715006e 0x4b4018802f0006))) (q (q (w 0x1cac01080090e16 0x1c2a010c7110062 0x11c014402f8012 0x6ec0a640298006) (w 0xc3201bc4d31666 0x60c21f802515fa 0xdc28b85310f5e 0x168c01486130b46)) (q (w 0x1c38a870906fa 0x125403384dd0036 0xc402180850e1e 0x6e388802f0042) (w 0xa0a010c267074d 0x1fec3d74025808e 0xa620a840d089e 0x113a00dc01b0e09))))) (q (q (q (q (w 0xfdc19b85690042 0x14642998419098e 0xde042802e8043 0x150c36688ed00ed) (w 0x1ebc0238a6104f2 0x6c01b870f0a32 0xb0a033c0030102 0x16ac03288370e3a)) (q (w 0x147c413407789e6 0x9a040c7b90ef6 0x146424e8021026a 0x24018870f025a) (w 0x86033801b077e 0x2e0c2a28547049d 0x1ee43bd86370a2e 0x1152013c5ab1112))) (q (q (w 0xfbc028805300b2 0x1dec0408637004e 0x17400540278c9e 0x24c40328049080e) (w 0x117c013827904fa 0xcb42d183bf0de6 0x10c01084950062 0xdc01780670012)) (q (w 0x2600e87090036 0x2400dc07d0e29 0x1c22001c7050006 0xe001801d00d6) (w 0x265bb89890c6d 0x1d401980450045 0x1040238039000a 0x2c0398034800b)))) (q (q (q (w 0x160028706803b 0xca00ec06f0039 0x152010c0410072 0x8e00183930872) (w 0xf40bc83e115b5 0x243c2f783070d22 0x21843dd806309ee 0x101c3ca881b033e)) (q (w 0x8c38985ab00aa 0x8e001870d0726 0x8c013c06b0e09 0x8e38580050e0e) (w 0x65428c88370aa5 0x1c44353836705c6 0x22c438f87e90d0e 0x248c0278407081e))) (q (q (w 0xaf402d8713007e 0xc02380230e1a 0x13430e402f8e16 0x57449f8975039a) (w 0x2274114840102b6 0xe9416284a10936 0x206c430819f080a 0x1c4c03685ab1312)) (q (w 0xc6001870d073a 0x384336807b0015 0x1fa400a80d300ae 0x12401f860f158a) (w 0x2e0168909101a 0x85200acae70f65 0xcbc224851f162a 0x24341b380151146)))))) (q (q (q (q (q (w 0x248c379800b0e22 0xfc38682bd097a 0x2e01380030062 0x56161843b0051) (w 0x8c017800b0e15 0x12c389400b8e12 0x66403c40238016 0x10843ba87fa804f)) (q (w 0x10401c80690706 0x194203840b07d2 0x2ac441e877b062a 0x8c2d58447077e) (w 0xa600582730016 0x150c00b80130e09 0x4e00580290046 0x1c2c00982730015))) (q (q (w 0x4e001870c8017 0x2a00bc05f0015 0x17c3834023804a 0x2c27b881b082a) (w 0x2a2400a819e804b 0x2ddc00f827d04f6 0xc7438382bd0012 0x1c242398023004a)) (q (w 0x16ac38886130026 0xfca004c00b0116 0x1c440048705001e 0x163401340098016) (w 0xac07480550cda 0x3e001842d0072 0x15200ac4f716f5 0x3c005401f8b1a)))) (q (q (q (w 0x2600480070e0e 0x403c81990241 0xc01c804101d2 0x82000c0550b1a) (w 0x3e001842d003e 0x2a004c0090e21 0x1c4c048871300fe 0x1dc3a2401f8016)) (q (w 0xdac31f827d002e 0x2428c8a610e72 0x5e001801f008e 0x5c275885311b9) (w 0x245308279008e 0x12400e4017803e 0x17c3a3401d808e 0x86004800b00e2))) (q (q (w 0x4bc0a282eb03d9 0x168c005845f003a 0x13ac010836b0a2e 0x5c02380130012) (w 0x23400c4017803e 0x25dc07e803b1512 0x1abc31c86c3110a 0x1c1c00a8b590c6a)) (q (w 0x2c64005870500be 0x15044a885ab09d6 0x2400f80170026 0x1c1a00ac70900d6) (w 0x2c0038047001e 0x4383400b802a 0x15042038015000e 0x4c0018009003e))))) (q (q (q (w 0x10b400040078016 0x1c38a40098006 0x141ce807c8017 0xe40dc40058016) (w 0x140018000801f 0x44007800a8003 0x12007c711000e 0x2004c0110012)) (q (w 0x72442b8061080e 0x3c275836713de 0x1c34008804b0e26 0x2c00687090e16) (w 0x240028003000e 0x1c00d839d000e 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h94 h96 h100 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754684 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1271 121),(R u101 Z2311 101),Z3292⟩,⟨Z382,(R (R Z1576 u15 15) u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3547⟩,⟨Z898,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2790,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u85 Z1066 85),(R Z2063 u100 100),(R u121 Z2938 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1338,(R u78 Z2359 78),Z3323⟩,⟨Z455,Z1597,Z2560,Z3635⟩,⟨(R Z932 u81 81),(R u101 Z1933 101),Z2815,Z4030⟩,⟨(R u21 Z1130 21),Z2126,(R u121 Z3038 121),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1388,Z2383,Z3424⟩,⟨(R (R Z533 u12 12) u15 15),(R u36 Z1728 36),Z2610,Z3742⟩,⟨Z970,(R u37 Z1974 37),(R Z2856 u117 117),Z4064⟩,⟨(R u85 Z1170 85),Z2181,(R u121 Z3144 121),(R u85 Z1170 85)⟩⟩,⟨⟨(R u78 Z288 78),(R u21 Z1461 21),Z2416,Z3491⟩,⟨(R u78 Z706 78),Z1785,Z2680,Z3821⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2022 36),Z2911,Z4140⟩,⟨Z1221,Z2221,(R Z3209 u94 94),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1288,Z2330,(R u96 Z3299 96)⟩,⟨(R Z405 u80 80),(R u96 (R u79 Z1582 79) 96),(R Z2485 u80 80),Z3559⟩,⟨Z903,(R u101 Z1889 101),Z2794,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u21 Z1078 21),(R u57 Z2074 57),(R u121 Z2942 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1352,Z2366,Z3328⟩,⟨(R (R Z480 u12 12) u14 14),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3645⟩,⟨Z943,(R u101 Z1938 101),(R Z2830 u53 53),Z4040⟩,⟨(R u21 Z1141 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105,(R u21 Z1141 21)⟩⟩,⟨⟨Z139,Z1392,Z2390,Z3430⟩,⟨Z554,Z1755,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3756⟩,⟨Z981,(R u101 Z1987 101),Z2869,Z4120⟩,⟨Z1189,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3166,Z1189⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u85 Z1493 85),(R u79 Z2424 79),Z3500⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),Z1810,Z2753,Z3854⟩,⟨Z1033,(R u36 Z2029 36),(R u57 Z2926 57),Z4147⟩,⟨(R u96 Z1226 96),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3227,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2341,(R u96 Z3306 96)⟩,⟨(R u1 Z414 1),(R u96 Z1586 96),(R u57 Z2490 57),Z3604⟩,⟨Z922,(R u37 Z1906 37),(R Z2802 u117 117),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u21 Z1085 21),(R Z2086 u33 33),(R u121 Z2977 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2370 78),Z3378⟩,⟨Z495,(R u96 (R Z1657 u80 80) 96),Z2589,Z3663⟩,⟨Z954,(R u37 Z1959 37),Z2839,Z4046⟩,⟨(R Z1154 u151 151),Z2161,(R u57 Z3117 57),(R Z1154 u151 151)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 Z1425 96),(R Z2406 u15 15),Z3449⟩,⟨Z558,Z1765,Z2641,Z3773⟩,⟨Z989,(R u101 Z1998 101),(R (R Z2882 u52 52) u184 184),Z4126⟩,⟨Z1201,Z2201,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1201⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1521 u14 14) u32 32),Z2429,Z3506⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1815 u97 97) u100 100),Z2767,Z3872⟩,⟨Z1040,Z2045,(R u121 Z2930 121),Z4164⟩,⟨(R u57 Z1239 57),(R u37 Z2281 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1328,(R Z2353 u14 14),Z3318⟩,⟨(R u1 Z421 1),(R u79 Z1591 79),Z2541,Z3612⟩,⟨Z926,(R u37 Z1911 37),Z2811,Z4024⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),(R u121 Z2981 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1369,(R u78 Z2374 78),Z3415⟩,⟨Z505,(R u36 Z1724 36),Z2593,Z3670⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),Z2849,Z4057⟩,⟨(R u85 Z1159 85),Z2167,(R u121 Z3132 121),(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1449 21),(R u79 Z2412 79),Z3473⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1773 36),Z2645,Z3816⟩,⟨Z1001,Z2011,Z2901,Z4133⟩,⟨Z1215,Z2217,Z3205,Z1215⟩⟩,⟨⟨Z353,Z1553,Z2444,Z3522⟩,⟨Z883,(R u36 Z1831 36),Z2771,Z3909⟩,⟨(R u21 Z1050 21),Z2052,(R u121 Z2934 121),(R u21 Z1050 21)⟩,⟨(R u57 Z1251 57),(R u37 Z2290 37),Z3260,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z1274 121),(R u101 Z2317 101),Z3293⟩,⟨(R Z400 u80 80),(R (R Z1577 u15 15) u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3548⟩,⟨Z899,(R u37 Z1873 37),Z2791,(R (R Z3923 u12 12) u76 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2064,(R u121 Z2939 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1339 u94 94),Z2361,Z3325⟩,⟨Z459,(R u79 Z1598 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3639⟩,⟨Z936,(R u101 Z1934 101),Z2823,Z4033⟩,⟨(R u21 Z1131 21),Z2135,(R u121 Z3039 121),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1389,Z2385,Z3425⟩,⟨(R (R Z534 u12 12) u15 15),Z1729,Z2613,Z3746⟩,⟨Z971,(R Z1983 u167 167),Z2859,Z4114⟩,⟨(R u85 Z1171 85),Z2183,(R u121 Z3150 121),(R u85 Z1171 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u21 Z1462 21),(R u79 Z2417 79),Z3493⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R Z1791 u33 33),Z2686,Z3823⟩,⟨Z1026,(R u36 Z2023 36),(R u57 Z2923 57),Z4141⟩,⟨(R u96 Z1222 96),Z2222,(R Z3210 u94 94),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1294,Z2332,(R u96 Z3300 96)⟩,⟨Z406,(R u96 Z1583 96),(R Z2486 u80 80),Z3598⟩,⟨(R Z906 u17 17),(R u101 Z1895 101),Z2796,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u21 Z1080 21),(R u57 Z2076 57),(R u121 Z2943 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1353,Z2367,Z3351⟩,⟨(R (R Z481 u12 12) u14 14),(R u96 (R Z1654 u94 94) 96),Z2579,Z3649⟩,⟨Z944,(R u101 Z1939 101),(R Z2832 u53 53),Z4041⟩,⟨(R u21 Z1142 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3106 57),(R u21 Z1142 21)⟩⟩,⟨⟨Z141,Z1393,Z2394,Z3441⟩,⟨(R u79 Z555 79),Z1758,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3757⟩,⟨Z982,(R u101 Z1995 101),Z2875,Z4122⟩,⟨Z1192,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3167,Z1192⟩⟩,⟨⟨(R u79 Z331 79),(R Z1496 u94 94),(R u79 Z2426 79),Z3501⟩,⟨(R (R u79 Z771 79) u80 80),Z1811,Z2764,Z3866⟩,⟨Z1036,(R u36 Z2030 36),(R u57 Z2927 57),Z4152⟩,⟨(R u96 Z1228 96),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3231,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2343,(R u96 Z3310 96)⟩,⟨(R u1 Z415 1),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3608⟩,⟨Z923,(R u37 Z1907 37),(R Z2803 u117 117),(R (R Z3938 u12 12) u76 76)⟩,⟨(R Z1102 u150 150),(R u121 Z2093 121),(R u121 Z2978 121),(R Z1102 u150 150)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u78 Z2371 78),Z3385⟩,⟨(R u78 Z502 78),(R u96 (R (R Z1658 u80 80) u94 94) 96),Z2590,Z3665⟩,⟨Z955,(R u37 Z1960 37),Z2840,Z4048⟩,⟨(R u85 Z1156 85),Z2164,(R u57 Z3118 57),(R u85 Z1156 85)⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1431 96),(R Z2408 u15 15),Z3469⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u36 Z1770 36),Z2642,Z3774⟩,⟨Z990,(R u101 Z1999 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4129⟩,⟨(R Z1203 u32 32),Z2205,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z1203 u32 32)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1523 u14 14) u32 32),Z2435,Z3517⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z1819 36),Z2768,(R (R Z3895 u12 12) u76 76)⟩,⟨Z1041,Z2046,(R u121 Z2931 121),Z4167⟩,⟨(R u57 Z1242 57),(R u37 Z2284 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1335 u94 94),(R Z2354 u14 14),Z3319⟩,⟨(R Z429 u137 137),Z1592,Z2547,Z3613⟩,⟨Z927,(R u37 Z1913 37),Z2812,Z4025⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),(R u121 Z2982 121),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1373,(R u78 Z2375 78),Z3417⟩,⟨Z512,(R u36 Z1725 36),Z2594,Z3689⟩,⟨(R Z962 u17 17),(R u37 Z1971 37),Z2850,Z4058⟩,⟨(R u85 Z1166 85),Z2168,(R u121 Z3137 121),(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u21 Z1452 21),Z2413,Z3475⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1774 36),Z2646,Z3817⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u36 Z2016 36),Z2906,Z4134⟩,⟨(R u96 Z1216 96),Z2218,(R Z3206 u94 94),(R u96 Z1216 96)⟩⟩,⟨⟨Z370,Z1566,Z2450,Z3524⟩,⟨Z894,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2776 u53 53),Z3910⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2057,(R u121 Z2935 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1256 u17 17),(R u37 Z2291 37),Z3261,(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1277 121),Z2325,(R u96 Z3294 96)⟩,⟨(R Z403 u80 80),(R (R Z1578 u15 15) u32 32),(R Z2483 u80 80),Z3551⟩,⟨Z900,(R u37 Z1879 37),Z2792,(R (R Z3924 u12 12) u76 76)⟩,⟨Z1076,(R u57 Z2067 57),(R u121 Z2940 121),Z1076⟩⟩,⟨⟨(R u65 Z68 65),(R Z1340 u94 94),(R u78 Z2362 78),Z3326⟩,⟨Z469,(R u79 Z1599 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3642⟩,⟨Z941,(R u101 Z1936 101),Z2824,Z4034⟩,⟨(R u21 Z1133 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3040 121),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1390,Z2387,Z3427⟩,⟨(R u79 Z550 79),Z1732,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3749⟩,⟨Z972,(R u101 Z1985 101),Z2862,Z4116⟩,⟨Z1182,Z2185,(R Z3155 u117 117),Z1182⟩⟩,⟨⟨(R u78 Z291 78),(R Z1470 u157 157),(R u79 Z2418 79),Z3495⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z1808,(R (R Z2698 u100 100) u124 124),Z3824⟩,⟨Z1029,Z2025,(R u57 Z2924 57),Z4144⟩,⟨(R u96 Z1223 96),Z2250,Z3211,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨Z35,Z1296,Z2335,Z3304⟩,⟨(R u1 Z408 1),(R u96 Z1584 96),(R Z2487 u80 80),Z3601⟩,⟨(R Z908 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2797,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u21 Z1081 21),(R u57 Z2080 57),(R u121 Z2944 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1355,(R u78 Z2368 78),Z3352⟩,⟨(R u78 Z491 78),(R u96 (R (R Z1655 u80 80) u94 94) 96),Z2586,Z3651⟩,⟨Z945,(R u101 Z1941 101),Z2837,Z4042⟩,⟨(R u21 Z1143 21),Z2154,(R u57 Z3111 57),(R u21 Z1143 21)⟩⟩,⟨⟨Z147,(R u96 Z1421 96),Z2399,Z3443⟩,⟨(R u79 Z556 79),(R (R Z1760 u97 97) u100 100),Z2630,Z3765⟩,⟨(R Z983 u81 81),(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4123⟩,⟨Z1194,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3168,Z1194⟩⟩,⟨⟨(R u79 Z334 79),Z1507,(R u79 Z2427 79),Z3503⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1813 u97 97) u100 100),Z2765,Z3868⟩,⟨Z1037,Z2031,(R u57 Z2928 57),Z4153⟩,⟨Z1231,Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191),Z1231⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2346,(R Z3311 u124 124)⟩,⟨(R u1 Z417 1),(R u96 Z1588 96),(R u121 Z2516 121),Z3609⟩,⟨Z924,(R u37 Z1908 37),(R Z2804 u117 117),(R (R Z3939 u12 12) u76 76)⟩,⟨(R u85 Z1103 85),(R u121 Z2096 121),(R u121 Z2979 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2372,Z3388⟩,⟨(R u78 Z503 78),Z1712,Z2591,Z3666⟩,⟨Z956,(R u37 Z1961 37),Z2841,Z4049⟩,⟨(R u85 Z1157 85),Z2165,(R u57 Z3124 57),(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1444 u76 76) u124 124),Z2409,Z3470⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1771 36),Z2643,Z3810⟩,⟨Z992,(R u101 Z2000 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4131⟩,⟨(R Z1206 u32 32),Z2206,(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z1206 u32 32)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z1524 u14 14) u32 32),Z2437,Z3519⟩,⟨(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32),(R u36 Z1822 36),Z2769,Z3907⟩,⟨(R u21 Z1044 21),Z2047,(R u121 Z2932 121),(R u21 Z1044 21)⟩,⟨(R u57 Z1245 57),(R u37 Z2285 37),Z3258,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1336 u94 94),Z2356,Z3321⟩,⟨(R u65 Z446 65),(R u79 Z1595 79),Z2548,Z3632⟩,⟨Z929,(R u37 Z1914 37),Z2813,Z4026⟩,⟨(R u85 Z1112 85),Z2117,(R u121 Z3036 121),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1375,Z2376,Z3418⟩,⟨Z528,(R u36 Z1726 36),Z2606,Z3690⟩,⟨Z967,(R u37 Z1972 37),Z2851,Z4061⟩,⟨(R u85 Z1167 85),Z2169,(R u121 Z3138 121),(R u85 Z1167 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1456 21),Z2414,Z3488⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1775 36),Z2674,Z3818⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u36 Z2017 36),Z2907,Z4137⟩,⟨(R u96 Z1217 96),Z2219,(R Z3207 u94 94),(R u96 Z1217 96)⟩⟩,⟨⟨(R Z375 u136 136),Z1571,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3525⟩,⟨Z896,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2777 u53 53),Z3916⟩,⟨(R u85 Z1060 85),(R Z2058 u100 100),(R u121 Z2936 121),(R u85 Z1060 85)⟩,⟨(R u121 Z1265 121),(R Z2299 u173 173),Z3262,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1282 u81 81),Z2329,Z3298⟩,⟨(R Z404 u80 80),(R u96 Z1580 96),(R Z2484 u80 80),Z3553⟩,⟨Z901,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2793,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u21 Z1077 21),(R u57 Z2070 57),(R u121 Z2941 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1341,(R u78 Z2365 78),Z3327⟩,⟨Z479,(R u96 Z1650 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3644⟩,⟨Z942,(R u101 Z1937 101),(R Z2829 u53 53),Z4039⟩,⟨(R u21 Z1140 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3041 121),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1391,Z2388,Z3428⟩,⟨(R u79 Z551 79),(R Z1737 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3752⟩,⟨Z980,(R u101 Z1986 101),Z2863,Z4117⟩,⟨Z1188,Z2188,Z3158,Z1188⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1490 85),(R u79 Z2421 79),Z3496⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z1809,(R (R Z2699 u100 100) u124 124),Z3825⟩,⟨Z1030,(R u36 Z2028 36),(R u57 Z2925 57),Z4146⟩,⟨(R u96 Z1225 96),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3225,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1305,Z2340,(R u96 Z3305 96)⟩,⟨(R u1 Z411 1),(R u96 (R u79 Z1585 79) 96),Z2488,Z3603⟩,⟨Z920,Z1905,Z2799,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u21 Z1083 21),(R u57 Z2083 57),(R u121 Z2945 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1358,Z2369,Z3376⟩,⟨(R u78 Z492 78),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2588,Z3661⟩,⟨Z946,Z1958,Z2838,Z4043⟩,⟨(R u21 Z1144 21),Z2158,(R u57 Z3112 57),(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z148 36),Z1422,(R Z2404 u15 15),Z3446⟩,⟨(R u79 Z557 79),(R (R Z1761 u97 97) u100 100),Z2639,Z3769⟩,⟨(R Z985 u81 81),(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4125⟩,⟨Z1195,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3178,Z1195⟩⟩,⟨⟨(R u79 Z335 79),Z1518,(R u79 Z2428 79),Z3505⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z1814 u97 97) u100 100),Z2766,Z3871⟩,⟨Z1039,Z2035,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4163⟩,⟨Z1235,(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2351 u14 14),Z3317⟩,⟨(R u1 Z420 1),(R u96 (R u79 Z1589 79) 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3610⟩,⟨Z925,(R u37 Z1910 37),Z2806,Z4023⟩,⟨(R u85 Z1106 85),(R u121 Z2100 121),(R u121 Z2980 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3412⟩,⟨(R u78 Z504 78),(R u36 Z1723 36),Z2592,Z3668⟩,⟨(R Z957 u17 17),(R u37 Z1969 37),Z2842,Z4056⟩,⟨(R u85 Z1158 85),Z2166,(R Z3129 u53 53),(R u85 Z1158 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1447,Z2411,Z3471⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1772 36),Z2644,Z3813⟩,⟨Z995,Z2009,Z2889,Z4132⟩,⟨(R u96 Z1213 96),Z2214,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u96 Z1213 96)⟩⟩,⟨⟨(R Z349 u69 69),(R (R Z1526 u14 14) u32 32),Z2439,Z3521⟩,⟨(R (R (R (R Z800 u12 12) u14 14) u15 15) u32 32),(R u36 Z1825 36),Z2770,Z3908⟩,⟨(R u21 Z1046 21),Z2051,(R u121 Z2933 121),(R u21 Z1046 21)⟩,⟨(R u57 Z1248 57),(R u37 Z2287 37),Z3259,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1337 u94 94),Z2358,Z3322⟩,⟨(R u65 Z449 65),(R u79 Z1596 79),Z2551,Z3633⟩,⟨(R Z930 u81 81),(R u101 Z1932 101),Z2814,Z4027⟩,⟨(R Z1128 u94 94),Z2124,(R u121 Z3037 121),(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z126 65),Z1381,Z2382,Z3420⟩,⟨Z532,(R u36 Z1727 36),Z2607,Z3697⟩,⟨Z969,(R u37 Z1973 37),(R Z2855 u117 117),Z4063⟩,⟨(R u85 Z1168 85),Z2170,(R u121 Z3143 121),(R u85 Z1168 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u21 Z1458 21),(R u79 Z2415 79),Z3489⟩,⟨(R u78 Z654 78),Z1782,Z2677,Z3820⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2019,Z2910,Z4139⟩,⟨(R u96 Z1219 96),Z2220,(R Z3208 u94 94),(R u96 Z1219 96)⟩⟩,⟨⟨(R Z377 u136 136),(R (R Z1574 u15 15) u32 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3545⟩,⟨Z897,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2778 u53 53),Z3917⟩,⟨(R u85 Z1062 85),(R Z2062 u100 100),(R u121 Z2937 121),(R u85 Z1062 85)⟩,⟨(R u121 Z1268 121),(R u101 Z2304 101),Z3263,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

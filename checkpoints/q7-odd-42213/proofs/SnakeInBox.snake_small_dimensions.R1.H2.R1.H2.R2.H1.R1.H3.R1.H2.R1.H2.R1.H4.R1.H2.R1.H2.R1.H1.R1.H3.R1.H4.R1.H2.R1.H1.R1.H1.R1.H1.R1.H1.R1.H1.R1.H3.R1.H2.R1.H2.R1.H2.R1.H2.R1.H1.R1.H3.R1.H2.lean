import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2696055 : Store4 := (node (node (node (node (node (lf 57349) (lf 385069) (lf 14027448463) (lf 68726792364093)) (node (lf 92368641532038) (lf 132503030849705) (lf 6241869907) (lf 3178813)) (node (lf 118209782145171) (lf 136901614297257) (lf 128108608413863) (lf 1597598)) (node (lf 55528357404677) (lf 1459221259950268420) (lf 132507192058063) (lf 131953610063926))) (node (node (lf 1409359877) (lf 4094042157) (lf 101553901350691461298487312) (lf 8188182590)) (node (lf 113810124955783) (lf 12282405043) (lf 745559) (lf 3211601)) (node (lf 12550660251) (lf 16845889723) (lf 136904835899561) (lf 1597475)) (node (lf 1368103) (lf 118211393151111) (lf 132507192107217) (lf 15772336214))) (node (node (lf 7231862348606289805445) (lf 1433647) (lf 1794259) (lf 3318163)) (node (lf 1543675923) (lf 103916265447603) (lf 6913040483) (lf 3342691)) (node (lf 105014166282395) (lf 12685058221) (lf 68727060930661) (lf 16912449571)) (node (lf 127004935774343) (lf 1486246157188972620) (lf 811091) (lf 138553766936676))) (node (node (lf 13356032135) (lf 8781505959783715618958) (lf 5839151127) (lf 3326245)) (node (lf 12147925139) (lf 30239925518358) (lf 130307497435301) (lf 100065222246416)) (node (lf 303139) (lf 105015844126878) (lf 139104127590605) (lf 117659824472116)) (node (lf 97318121824421) (lf 7315628109) (lf 140754200363224) (lf 97318121824421)))) (node (node (node (lf 1106053) (lf 1433773) (lf 1071971074416623758) (lf 68726725247036)) (node (lf 112709673787525) (lf 132503030833297) (lf 137453652033690) (lf 3293509)) (node (lf 118209782145159) (lf 136351858475176) (lf 1071984270166999206) (lf 15436333158)) (node (lf 88255274414894044026257412) (lf 15369543813) (lf 1080995317913796814) (lf 15033983072))) (node (node (lf 2483200005) (lf 7315365933) (lf 132506252353741) (lf 141303956250849)) (node (lf 1187857) (lf 12282388627) (lf 6510321745) (lf 3227987)) (node (lf 981886983952621714) (lf 1548349) (lf 1117024664621465768) (lf 15033172003)) (node (lf 56628540153895) (lf 963883583311200390) (lf 132507057660081) (lf 125359358771296))) (node (node (lf 4764803079) (lf 4228243495) (lf 14698569875) (lf 3178773)) (node (lf 5570224147) (lf 103916265447573) (lf 1876069) (lf 3211631)) (node (lf 105014032031887) (lf 1135011022429913260) (lf 68727060930605) (lf 13087604776)) (node (lf 6715398561535624495238) (lf 1925325) (lf 2056419) (lf 136354877866086))) (node (node (lf 73735) (lf 3288719377) (lf 118761685926086) (lf 3309863)) (node (lf 12147925125) (lf 101717107957911) (lf 1062975421309026468) (lf 125353990062096)) (node (lf 1351843) (lf 507964) (lf 8855504637150434525356) (lf 12080472116)) (node (lf 101716168335497) (lf 15906480325) (lf 1153058409375531192) (lf 101716168335497)))) (node (node (node (lf 1204359) (lf 1433763) (lf 62128917192783) (lf 1153060609606910140)) (node (lf 13758734477) (lf 1080961229026328720) (lf 1567305453124927564) (lf 3293511)) (node (lf 1476558856) (lf 8254890043) (lf 132506789404901) (lf 16644292728)) (node (lf 99517145063557) (lf 6912860231) (lf 62129856946225) (lf 1925315))) (node (node (lf 10000343173) (lf 15906250925) (lf 1080987069898670284) (lf 141303889133792)) (node (lf 97317584773257) (lf 33538661834789) (lf 141302345375905) (lf 3277149)) (node (lf 12684845197) (lf 4094074925) (lf 909419) (lf 15435874339)) (node (lf 88858040197222780681601030) (lf 5436383241) (lf 9445818464107210014896) (lf 131956428636256))) (node (node (lf 9597689991) (lf 12819243183) (lf 14564237461) (lf 3227927)) (node (lf 10403111059) (lf 846777897163571348) (lf 59380406698020) (lf 3252619)) (node (lf 855771900802187406) (lf 4228309039) (lf 110016382146554406048989228) (lf 126455112319016)) (node (lf 26940786663461) (lf 1794243) (lf 1859763) (lf 16643981419))) (node (node (lf 73733) (lf 3288702993) (lf 118211594469526) (lf 3244331)) (node (lf 3691175943) (lf 105015642742935) (lf 56631493189671) (lf 131951059927056)) (node (lf 1351717) (lf 1614019) (lf 7584211047) (lf 138550545711156)) (node (lf 101716705222793) (lf 1695823) (lf 8389615675) (lf 101716705222793)))) (node (node (node (lf 1597587) (lf 1925307) (lf 53331750395921) (lf 1007727)) (node (lf 96217938927759) (lf 3557187603) (lf 794715) (lf 3244363)) (node (lf 163848) (lf 12685107379) (lf 132506789404841) (lf 12080021539)) (node (lf 125906229436549) (lf 56630687948871) (lf 62129789829168) (lf 123159664394326))) (node (node (lf 13221601413) (lf 12684992653) (lf 6107619411) (lf 3227907)) (node (lf 7674638256168252850316) (lf 32988906012708) (lf 140752589553824) (lf 3244383)) (node (lf 103364831690900) (lf 11658900734477227950124) (lf 1958123) (lf 1925283)) (node (lf 96218610196615) (lf 5369282568) (lf 9445818463007429755056) (lf 15301697636))) (node (node (lf 11208351879) (lf 11745419407) (lf 14094467220) (lf 3293467)) (node (lf 3556941829) (lf 1499191) (lf 59380406452260) (lf 9663963152)) (node (lf 15100813471) (lf 4228309039) (lf 132507057823949) (lf 136350717116456)) (node (lf 26391030841380) (lf 6241787981) (lf 141303956185305) (lf 136355548954736))) (node (node (lf 335881) (lf 62125695639569) (lf 16711950553) (lf 3178801)) (node (lf 47832446984199) (lf 855785096552431766) (lf 56631426072614) (lf 1335454)) (node (lf 55528894308389) (lf 1613893) (lf 7584210991) (lf 125356540198966)) (node (lf 8560118009301034123428) (lf 647239) (lf 16980598971) (lf 8560118009301034123428))))) (node (node (node (node (lf 155653) (lf 483373) (lf 16040714439) (lf 68727664902236)) (node (lf 92368641532036) (lf 132503030849681) (lf 745555) (lf 3350935)) (node (lf 100615985488007) (lf 136901614280873) (lf 127008828350631) (lf 14362591318)) (node (lf 55528894275589) (lf 15369609413) (lf 132507192058031) (lf 136351656640566))) (node (node (lf 2483101701) (lf 7315267629) (lf 132506252353743) (lf 141304224751857)) (node (lf 113811198828687) (lf 12550840499) (lf 712783) (lf 3244369)) (node (lf 14698143899) (lf 12550824091) (lf 136905372803241) (lf 1597603)) (node (lf 30239724216359) (lf 127007486173319) (lf 132507192107185) (lf 131955757547606))) (node (node (lf 1105927) (lf 3288719399) (lf 1728659) (lf 3326211)) (node (lf 3422724115) (lf 101716973740181) (lf 13060772241828668530722) (lf 3178861)) (node (lf 105014166282391) (lf 139100905971885) (lf 62129722662989) (lf 16912769148)) (node (lf 127005875364007) (lf 1695949) (lf 811059) (lf 15435915366))) (node (node (lf 7305658333200028598407) (lf 1450033) (lf 5839052823) (lf 3162407)) (node (lf 12147925125) (lf 34088551759894) (lf 1062977070778040516) (lf 13087408144)) (node (lf 319523) (lf 4228358193) (lf 139104127590573) (lf 123157382692916)) (node (lf 101716168335525) (lf 3984911095072614285324) (lf 140754200363192) (lf 101716168335525)))) (node (node (node (lf 1204357) (lf 1417379) (lf 1712209) (lf 141304224768237)) (node (lf 11611021453) (lf 132503030800529) (lf 68725987057755) (lf 3342661)) (node (lf 963857191810515078) (lf 136351858458792) (lf 1044962122311188646) (lf 1294443)) (node (lf 99517413531813) (lf 1026932878448541828) (lf 1080995317913600174) (lf 15302418532))) (node (node (lf 4630683653) (lf 11879686309) (lf 123709085556881) (lf 141304157634800)) (node (lf 360297316978098184) (lf 12550824083) (lf 6510313552) (lf 3277139)) (node (lf 10805797013) (lf 4094124085) (lf 1117024664621449384) (lf 15033720928)) (node (lf 56627600613383) (lf 1035941177349128326) (lf 141303419314353) (lf 126458870415456))) (node (node (lf 2617434119) (lf 7449468967) (lf 14564352197) (lf 3227925)) (node (lf 3025491222364862709779) (lf 101716973625493) (lf 55531981545509) (lf 3244399)) (node (lf 7010483411371519295630) (lf 1564735) (lf 62129722466349) (lf 117659019165736)) (node (lf 8486322024707362447522) (lf 1695939) (lf 2056403) (lf 138553901154406))) (node (node (lf 2751537159) (lf 7583703087) (lf 118761685926038) (lf 3326247)) (node (lf 1237015) (lf 105015777091751) (lf 1062977070777794724) (lf 126453501706256)) (node (lf 1368227) (lf 4161241136) (lf 9298240007368015970476) (lf 15772057652)) (node (lf 101716705222821) (lf 13758931085) (lf 2056315) (lf 101716705222821)))) (node (node (node (lf 1335431) (lf 1532079) (lf 6510223437) (lf 140754468946108)) (node (lf 918828891648401540) (lf 1466419) (lf 1567320846489067610) (lf 3342663)) (node (lf 180244) (lf 4228341811) (lf 136904835916005) (lf 16912728188)) (node (lf 125906229469349) (lf 6912925767) (lf 62129856716849) (lf 16107724912))) (node (node (lf 11074084997) (lf 12684992677) (lf 1008921229322190992) (lf 3162371)) (node (lf 6493974569610265067656) (lf 33538661834773) (lf 140752589619408) (lf 3293533)) (node (lf 12684894357) (lf 8389107765) (lf 876643) (lf 15436374118)) (node (lf 88859811084653856798556166) (lf 5369282628) (lf 8892402629997261095088) (lf 136354475212896))) (node (node (lf 10134560903) (lf 11879702671) (lf 14497235140) (lf 3277079)) (node (lf 7748434236364146507923) (lf 828761849185206420) (lf 486444291670442020) (lf 3187075)) (node (lf 855771900802154638) (lf 516151) (lf 110016824881924623630434348) (lf 11275165736)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 1728691) (lf 16644923512))) (node (node (lf 2751602697) (lf 7583703085) (lf 15101272279) (lf 3260715)) (node (lf 5838659591) (lf 855785096552530086) (lf 61029808136231) (lf 136349106503696)) (node (lf 29140078370853) (lf 1630403) (lf 62129856897103) (lf 13087719478)) (node (lf 128105521225897) (lf 5436465223) (lf 1007707) (lf 128105521225897)))) (node (node (node (lf 873787397950718084) (lf 1053944579064430754) (lf 7584096337) (lf 8255299647)) (node (lf 113810124972175) (lf 3959873587) (lf 6510272591) (lf 3260747)) (node (lf 1269787) (lf 12685107355) (lf 136904835915945) (lf 12080930868)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 62129789599792) (lf 125358687682646))) (node (node (lf 11074183301) (lf 15906349229) (lf 5839151123) (lf 3252619)) (node (lf 7674638256168252850312) (lf 32988906012692) (lf 1153045214162190496) (lf 3293535)) (node (lf 103364831690892) (lf 12685107381) (lf 1925347) (lf 16107044899)) (node (lf 127005338443943) (lf 5369266184) (lf 1007715) (lf 15772450916))) (node (node (lf 13355835527) (lf 16040452263) (lf 14497120404) (lf 3178789)) (node (lf 1243022085866012676) (lf 34638307581975) (lf 130307766132933) (lf 10939924496)) (node (lf 123705863954577) (lf 105015911309471) (lf 132507057823917) (lf 138549740404776)) (node (lf 22542538801160) (lf 7315529805) (lf 141303956185273) (lf 138554572243056))) (node (node (lf 92918464454791) (lf 7583703057) (lf 136354476007638) (lf 3211569)) (node (lf 10256777044238822162438) (lf 855784546461073558) (lf 60480052314150) (lf 11275583528)) (node (lf 55528088969221) (lf 6778626117) (lf 7449927759) (lf 126456051843126)) (node (lf 8560081976655523119240) (lf 909391) (lf 16846119099) (lf 8560081976655523119240))))) (node (node (node (node (lf 155655) (lf 876603) (lf 13893165199) (lf 68727664902204)) (node (lf 1155085) (lf 97318390276241) (lf 1007707) (lf 3178821)) (node (lf 118208171532423) (lf 101717040857256) (lf 131407143297191) (lf 15033679968)) (node (lf 88253503491431971867082756) (lf 13758931077) (lf 132507191861423) (lf 138550679928886))) (node (node (lf 4630585349) (lf 4094009381) (lf 123709085573265) (lf 141304224751841)) (node (lf 927837190414786694) (lf 12148170899) (lf 1576312652178309198) (lf 3293521)) (node (lf 14698111123) (lf 16845856923) (lf 1080992019110461608) (lf 14362001443)) (node (lf 56628003282983) (lf 127008023044231) (lf 141303419363505) (lf 136353804124246))) (node (node (lf 1543577607) (lf 4228259887) (lf 14698602707) (lf 3350935)) (node (lf 5570207763) (lf 103915996995749) (lf 15504023779) (lf 3309933)) (node (lf 87421577519247) (lf 16980091061) (lf 62129722662957) (lf 98967321215016)) (node (lf 127005338427527) (lf 1679555) (lf 679987) (lf 15772467302))) (node (node (lf 1122313) (lf 3288719401) (lf 47834259308566) (lf 3211559)) (node (lf 1220741) (lf 105015777091763) (lf 1062977070778040484) (lf 117657408552976)) (node (lf 417827) (lf 4161241136) (lf 130307497500845) (lf 125356405981236)) (node (lf 101716705222823) (lf 14027432133) (lf 140754200232120) (lf 101716705222823)))) (node (node (node (lf 1335429) (lf 1532077) (lf 6510223439) (lf 141304224653501)) (node (lf 13758505101) (lf 797232803100295312) (lf 68725987057741) (lf 3211591)) (node (lf 963870385950048390) (lf 4228358203) (lf 1071984270166769830) (lf 1925278)) (node (lf 95119098552453) (lf 1630279) (lf 1076488969238724782) (lf 15436636262))) (node (node (lf 4630814725) (lf 12685025453) (lf 132505178579089) (lf 141304157634784)) (node (lf 360314359609655304) (lf 6863008549520194945170) (lf 141302345441489) (lf 3342675)) (node (lf 12684894363) (lf 8389107771) (lf 1925227) (lf 15301640227)) (node (lf 56628540203047) (lf 4765294601) (lf 132506789224625) (lf 15033262176))) (node (node (lf 4764917767) (lf 7449600047) (lf 14564352149) (lf 3277077)) (node (lf 10134659219) (lf 103915996881045) (lf 59930162274341) (lf 3285391)) (node (lf 720663361889681550) (lf 4228341815) (lf 68726792429645) (lf 123156577386536)) (node (lf 8486285992611741450374) (lf 1794255) (lf 2056371) (lf 16107044971))) (node (node (lf 1140924421) (lf 3288703017) (lf 972895731106496662) (lf 3162411)) (node (lf 3691175955) (lf 105015777091735) (lf 1892455) (lf 9664552976)) (node (lf 1466531) (lf 507952) (lf 9298226494919463764140) (lf 131953475846196)) (node (lf 101716168319113) (lf 15906480269) (lf 1024123) (lf 101716168319113)))) (node (node (node (lf 1597575) (lf 1925295) (lf 7583965261) (lf 139105000063164)) (node (lf 1216014783430647814) (lf 3691421747) (lf 1567320846287716428) (lf 3162443)) (node (lf 1476558856) (lf 8254906427) (lf 128108608659625) (lf 11274616867)) (node (lf 125905424130181) (lf 5839052807) (lf 62129722499121) (lf 16644595832))) (node (node (lf 13221568645) (lf 11611185293) (lf 1080978823360118928) (lf 3187075)) (node (lf 7674566190327676371080) (lf 29140480991253) (lf 123709555343520) (lf 3342685)) (node (lf 846764701211852940) (lf 8389107757) (lf 1007723) (lf 1925155)) (node (lf 88859811120685952352403462) (lf 43985163288584) (lf 9445818464107209818288) (lf 138553498501216))) (node (node (lf 11208302727) (lf 16040468655) (lf 14497235092) (lf 3293463)) (node (lf 1220629) (lf 846776247694688404) (lf 55531914428452) (lf 3219847)) (node (lf 855771350710796430) (lf 516143) (lf 110016824868412175078228012) (lf 15771959336)) (node (lf 26940786663433) (lf 1679437) (lf 137454121795762) (lf 16912449643))) (node (node (lf 139273) (lf 3288670225) (lf 16711885015) (lf 3309867)) (node (lf 5838921751) (lf 855785096552530070) (lf 60480052543558) (lf 138548129792016)) (node (lf 55528357437477) (lf 1728707) (lf 62129856897071) (lf 117659958689846)) (node (lf 128105521160329) (lf 663631) (lf 1007675) (lf 128105521160329)))) (node (node (node (lf 1089541) (lf 1417261) (lf 6510223377) (lf 1007679)) (node (lf 113811198713999) (lf 3691405331) (lf 794711) (lf 3293515)) (node (lf 155037179789339) (lf 16845873339) (lf 136905372803301) (lf 12214255651)) (node (lf 8412490009117514285188) (lf 12027736550504854511622) (lf 62129655382064) (lf 126458199326806))) (node (node (lf 13221666949) (lf 15906218125) (lf 1522266157846519826) (lf 3260675)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 1153045214162190496) (lf 3318163)) (node (lf 103364428988556) (lf 139100906021045) (lf 2056427) (lf 16107462768)) (node (lf 100616656707719) (lf 876621) (lf 1007699) (lf 131956697071716))) (node (node (lf 11208417415) (lf 16040583343) (lf 1761367) (lf 3227941)) (node (lf 12147925139) (lf 34088551858214) (lf 130307766132901) (lf 92368640737296)) (node (lf 15100813457) (lf 105015642808479) (lf 139104396091597) (lf 100067638165556)) (node (lf 26391030841352) (lf 6241755205) (lf 141303956054201) (lf 138555109113976))) (node (node (lf 92918464454789) (lf 91882494582086001678942224) (lf 1794139) (lf 3162419)) (node (lf 100615985488019) (lf 101717107974313) (lf 128108608643271) (lf 12080889908)) (node (lf 29140078338053) (lf 5167947781) (lf 7449927727) (lf 12214689846)) (node (lf 8560118005452542083208) (lf 14027448519) (lf 1135045110511911098) (lf 8560118005452542083208))))) (node (node (node (node (lf 1161947396767268868) (lf 10994736881380318609442) (lf 16040714383) (lf 68727664771132)) (node (lf 9731940485) (lf 132503030833321) (lf 16846119067) (lf 3227973)) (node (lf 118209782210711) (lf 136351858475188) (lf 1071984270166999238) (lf 15302115428)) (node (lf 88255274378863047984037892) (lf 125907840311429) (lf 131407143362735) (lf 14362894422))) (node (node (lf 1409392645) (lf 7315234853) (lf 132505178595473) (lf 141304224686305)) (node (lf 927837191354310790) (lf 12550856883) (lf 1843297) (lf 3162451)) (node (lf 102815008776339) (lf 9224227824150620029082) (lf 1117020816129425576) (lf 14362632278)) (node (lf 30239321546759) (lf 1035945575865442498) (lf 132507057856721) (lf 138552827412566))) (node (node (lf 2617319431) (lf 7449485359) (lf 14430134419) (lf 3244303)) (node (lf 3422740499) (lf 103916265447589) (lf 8634112179769926238370) (lf 3342701)) (node (lf 105014032031895) (lf 16980091053) (lf 68727060930637) (lf 100066832859176)) (node (lf 127005875298439) (lf 1794253) (lf 67076786634802) (lf 131956831289446))) (node (node (lf 2751537159) (lf 62125695688745) (lf 119311441649815) (lf 3227943)) (node (lf 1482901) (lf 101717107957927) (lf 1044961022799544484) (lf 123154966773776)) (node (lf 811043) (lf 4161241136) (lf 139104127393965) (lf 126455917625396)) (node (lf 128104984289447) (lf 15906513101) (lf 136904768684216) (lf 128104984289447)))) (node (node (node (lf 1597573) (lf 1925293) (lf 7583965263) (lf 140754468946156)) (node (lf 11610988677) (lf 1080961229026328744) (lf 12839492374438441861196) (lf 3227975)) (node (lf 1543675913) (lf 4094124083) (lf 1071983720075411622) (lf 16107421808)) (node (lf 125905692598437) (lf 5839118407) (lf 1974385) (lf 1597547))) (node (node (lf 9463472261) (lf 11879686285) (lf 132506252353681) (lf 141304157569248)) (node (lf 97316510998665) (lf 1482805) (lf 141302345441441) (lf 3178845)) (node (lf 12684845205) (lf 68723570860085) (lf 893035) (lf 15302156388)) (node (lf 56628540137479) (lf 5436399625) (lf 9445818464107210014928) (lf 15772418144))) (node (node (lf 4765048839) (lf 11879702695) (lf 14161584277) (lf 3326229)) (node (lf 12013707411) (lf 846777897163571364) (lf 59380406698052) (lf 3342703)) (node (lf 855771900802187414) (lf 516155) (lf 68726792429613) (lf 125355600674856)) (node (lf 1384489) (lf 1925327) (lf 1859795) (lf 16108052592))) (node (node (lf 2751537157) (lf 62125695672361) (lf 118761685827734) (lf 3195179)) (node (lf 5838659603) (lf 101717107859607) (lf 61029808365607) (lf 15771762704)) (node (lf 1859747) (lf 491568) (lf 1957999) (lf 136351522422836)) (node (lf 128105521160357) (lf 1062963875027648652) (lf 8389615707) (lf 128105521160357)))) (node (node (node (lf 1335443) (lf 1532067) (lf 62128917192781) (lf 140754468831420)) (node (lf 87420906365063) (lf 3959857203) (lf 6510305367) (lf 3195211)) (node (lf 180232) (lf 12819341499) (lf 136905372803303) (lf 11275624488)) (node (lf 125906229502117) (lf 6912794631) (lf 62129789829200) (lf 16913031292))) (node (node (lf 11074117765) (lf 15906218149) (lf 1728595) (lf 3195139)) (node (lf 7674638247921714299016) (lf 33538661720085) (lf 140752589619360) (lf 3211615)) (node (lf 87971266199692) (lf 68723570810925) (lf 1941739) (lf 1335403)) (node (lf 100617059377319) (lf 4698177544) (lf 9445818464106941382832) (lf 126459138850916))) (node (node (lf 13355786375) (lf 12819226791) (lf 118761350267028) (lf 3326231)) (node (lf 3556941843) (lf 846777897163456660) (lf 486444291670442020) (lf 10604380176)) (node (lf 10805829777) (lf 4228341815) (lf 139104396091621) (lf 131952670539816)) (node (lf 26940786647049) (lf 5436448837) (lf 2039929) (lf 16913358972))) (node (node (lf 2751602697) (lf 7583703081) (lf 136904298930391) (lf 3326251)) (node (lf 47832446984211) (lf 828762948696850582) (lf 60480052543526) (lf 1294371)) (node (lf 29139809902597) (lf 1859779) (lf 7584211023) (lf 123157516910646)) (node (lf 6789194545579406164104) (lf 7449747535) (lf 16980599003) (lf 6789194545579406164104)))) (node (node (node (lf 872488965) (lf 3288703013) (lf 7583965201) (lf 909375)) (node (lf 96217938911367) (lf 92484965266054652776169490) (lf 794703) (lf 3342667)) (node (lf 10671579283) (lf 12819325083) (lf 132506789388457) (lf 12215148598)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 141303419363565) (lf 14362173526))) (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 1761491) (lf 3293443)) (node (lf 1204243) (lf 32988905898004) (lf 1859683) (lf 3309923)) (node (lf 103364831641740) (lf 16980091067) (lf 1941613) (lf 16644333688)) (node (lf 127005875314855) (lf 876635) (lf 1007667) (lf 136354743648356))) (node (node (lf 13355901063) (lf 16040452239) (lf 5839151175) (lf 3309861)) (node (lf 1220755) (lf 34088551858198) (lf 128108474179749) (lf 98965710602256)) (node (lf 1335331) (lf 105015844192430) (lf 139104396091565) (lf 13087703092)) (node (lf 26391030824968) (lf 7315497029) (lf 136904835801273) (lf 26391030824968))) (node (node (lf 92368171745412) (lf 97318524493969) (lf 761947) (lf 3227955)) (node (lf 118208171532435) (lf 136901614297269) (lf 131407277777095) (lf 12215107638)) (node (lf 55528894341157) (lf 6778560517) (lf 110620845065368920025317422) (lf 15772074038)) (node (lf 8560118009301034123400) (lf 16040730831) (lf 2072701) (lf 8560118009301034123400))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbd23efc3290c29 0x64416b47e18542 0x17c20447e381c6 0x94412a812902a6) (w 0xfac04947e58426 0xd640d182dc8fcf 0x196c3388187040e 0x18cc31c86350c76)) (q (w 0x17442844359800e 0x1fae2b886208fd3 0x11542ab803d0715 0x11042fb860f08a6) (w 0x1fbe2df82de8fdb 0x115401e80df0035 0x172c22a47f188a6 0xb7a3fac60f0fe7))) (q (q (w 0x130427a47f7852a 0x1fee36a86968ff3 0xaf23fec55709c5 0x17b431047ff8042) (w 0x64c3dd821a9003 0x86a401c1690316 0xa5415e48058316 0x20260118021100f)) (q (w 0x185a405c35306d9 0x190432a480d8aae 0x19d435e869c8c83 0xbda32ac2070782) (w 0xa94168480f837a 0x38400d481181c2 0x20561a582f49027 0x19da40bc3290c25)))) (q (q (q (w 0x115233bc2070c8a 0x170c26a4819887e 0x20761a286129037 0x195a328c6d10ca1) (w 0x1e5400d46578c8a 0x157430b47958e7e 0x208608f801a903f 0xb42411c1bf0a19)) (q (w 0x6dc17c4825868a 0x20961508824904f 0xc0c2f1482981ce 0x20b629f86169057) (w 0x1222417c5d305ed 0x19d410348318bee 0x1be4380801a8ceb 0x5b417b871e8e03))) (q (q (w 0x3a4409483382d6 0x20de1a98368906b 0x181a41cc2950575 0x17b4302483b8bda) (w 0x1fc241fc53f107b 0xd4c16e47f1887e 0x210e2fd85d49083 0x21161e087fb0d91)) (q (w 0x1fc41d448478afe 0x2126030816b06e6 0x1c33886d10c71 0x139c11b856a9097) (w 0xd0c10d484d89c6 0x2014169484f867a 0x21461c4884c900b 0x1342429c2950571))))) (q (q (q (q (w 0xa8416948558b76 0x1226091848890af 0x187c30a832906d5 0xaac2fc85d490b3) (w 0x217614a82dc90b7 0x217e19f83470435 0xd7a430c17909a9 0x218e0a9814d063e)) (q (w 0x34a321c6450c85 0x8cc10d4645854a 0x1f8416982d106b6 0xa9c2ea48658542) (w 0x21a6153821a90cf 0x180a412c0e31049 0xd4c42e486b8bda 0x21be2fb85d490db))) (q (q (w 0x1e02438c17909b1 0x12aa439c7790a82 0x3d417148758836 0x16dc11885ae90ef) (w 0x21ee23a85e090f3 0xdba43ec1570175 0xbfc3b0887f8666 0x16dc13181e50392)) (q (w 0x21b43b0488182d6 0x5ac3ba81c90606 0x9dc0ee48838342 0x1d2c443c079110b) (w 0x22043d18883037e 0x106c1dc48818342 0x1e8c444c0791107 0x22362db888b8e96)))) (q (q (q (w 0xff4440824f0376 0x1841c683730752 0x1812440c5010a0a 0x2246199888f8a92) (w 0x1812440c49d1101 0x21ec44048938b22 0x9dc43f48818a02 0x225e03c83b8912b)) (q (w 0x178a44cc0eb022d 0x1a440c8810a02 0x34a31cc63b0c72 0x102c2db463b890e) (w 0x2276090814e9137 0x210a44fc49d0e05 0x1e41db48a1888a 0x229607581129147))) (q (q (w 0x204a453c3df0c05 0x21a417a48138076 0xb3a454c16b0386 0xa9400d48ab8542) (w 0x86a3f1c2d10fc6 0xd2c31048ad8376 0x212e4258206915f 0x81a458c2ff10ad)) (q (w 0x1a641e046718ce2 0xd0419d821a8d33 0x22d618187e31167 0x14f42e6831d1009) (w 0x7242fc8866900b 0x21e412781e50436 0xb5243cc16b0b6e 0xd1445bc81d0b9a)))))) (q (q (q (q (q (w 0x22ee01d82d09173 0xb4245ec03300fd 0x98c1b648bf8466 0xbfc45548c186a6) (w 0x1e403a86dc9187 0x231e17f87e0918b 0x1a464c56309c9 0x76a319c6350c66)) (q (w 0x204c168463580f2 0xa8417f88b31186 0x1e408c48138386 0x204e0b588129197) (w 0x22d60b588b50391 0xf4a466c0f1022d 0xdcc1d448cf8246 0xff41cf888c91a3))) (q (q (w 0x21ec468488d871a 0x1414030888d11a7 0x93c0dd849d0a02 0x172c42f861291ab) (w 0xff41d4487990f2 0x1c0a46bc3730b6e 0x202c13d86e510fa 0x23443ba840507fa)) (q (w 0x178424e806108ea 0x178c0f481e5037e 0x235c3d141e98a02 0x1840f281e910f6) (w 0x127428085e30a0a 0x222443c87a283d3 0x1d2c46887a107fa 0x235424e81e908ea)))) (q (q (q (w 0x1414030816b071a 0x14042f185e10a06 0x21e614a82e083d3 0x6843b0886d0ee9) (w 0x35422a487d893a 0x1fc623a87f09113 0x2356030816b06e6 0xe34445487d90fa)) (q (w 0x236621f846a91af 0x14042f382ef11ae 0x11d444548d7837e 0x127443e81bf11ae) (w 0x1e8243ec623071a 0x21f40f448d7893a 0x236e369865a90fb 0x6ec181884f0fc5))) (q (q (w 0x11d440c47e382d6 0x237e1b983a911bb 0xe7c445c49d1115 0x18441a838d11be) (w 0x235a46fc37302d6 0x1f8c470c5e708ea 0x21f441a88df0606 0x5ac1b981e90c46)) (q (w 0x22d20f4c50100c2 0x179c23a83a9079e 0x14040df81bb0606 0xdcc0b58061106a) (w 0x21f624e874a8fc7 0xea41e681e90bf9 0x139a45ac06106e6 0x16cc44548df8712))))) (q (q (q (q (w 0x110c00d88df0ada 0xb0416388b50baa 0x140c2828501071a 0x8240f487e302d6) (w 0xff41e1824f0426 0x18410a83730752 0x15b42d9862e8583 0xa9400d88df1117)) (q (w 0xf0c41a84a705a6 0x178c1b983a907fa 0x6c0cc888a916b 0xff41e185d50886) (w 0xb142f183730752 0x85412782c1116a 0x140c0f484a70412 0x5ac03085010a0a))) (q (q (w 0xf3410981e90bfa 0x18410a83730752 0x4b609681548583 0x5ac1b987f10581) (w 0x127444642c180c2 0xea428285010bba 0x6a162c06106e6 0x110c16a8503807e)) (q (w 0x20d422a845b0ba6 0xa9428184588fe3 0xb1416882d70ba6 0x5ac03088350fe2) (w 0xb0412787e306e6 0x1e408b42c191aa 0xea41e78812858b 0x72417f85e708ea)))) (q (q (q (w 0x5ac1b987e30582 0x462160c50100c2 0x5e40ed43a981b2 0x1f8e24e87a68a07) (w 0x4e23f8c06111a1 0x12743ba4813823e 0x222e04580b8906b 0x1fc63f884751091)) (q (w 0x4fc09c80871041 0xa2405c482188a2 0x22361c4845a9093 0x22d646a81e90fc5) (w 0xaec46ac0d508b1 0x16cc29f860491c7 0x7a4317850104c6 0xccc28283fd094e))) (q (q (w 0xccc1b788b50bda 0x1e428148b5916a 0x110c15485d491cb 0x37c08f80d291cf) (w 0x23ae22182a911d3 0x22d4476c49d0ec1 0x1f8a160c39f0582 0x7a41cf82c11102)) (q (w 0xa4c16941e98fe2 0x1fc609181388583 0xc8e19283230ba9 0xc961e087fb0d6d) (w 0x1b5a18dc31b0691 0xbfc2f146b784f6 0x53c20288ce8ff7 0x1392440c37302a6))))))) (q (q (q (q (q (q (w 0x116a45ac4e707d2 0x10fc22b48cf86f2 0x23c62e184d091df 0x11d42f348f3857a) (w 0x23de03c81dc91eb 0x23e623285c109e9 0x2ea47dc4790bc9 0x83414748fd8132)) (q (w 0xd8247fc25106c2 0x142a480c209041a 0x24162898903898a 0x241e00580090215) (w 0x22ee15088bb1185 0x81c0c488db0cd9 0x2426222846891b7 0x242e26785bb0c05))) (q (q (w 0x13da486c37909d1 0x18417b490f8982 0x100c2c5491180be 0x15ec2be86549227) (w 0x245e2628508922b 0x13da48cc571121d 0x15c427a491b8ae2 0x247e2b88598923b)) (q (w 0x1812490c5bb09e9 0xe3428749238a82 0x249e28985e6924b 0x24a603b841f0775) (w 0xbca495c09904c1 0x484193492d8386 0x236623988d8925f 0x1842498c1210271)))) (q (q (q (w 0xe4c3d149338aae 0x24de02b850a926b 0xeea49cc5d1059d 0xf9c25e493b86f2) (w 0x190e3218006927b 0x24fe26285110a15 0xbda4a0c0770775 0xe4c27d4943838e)) (q (w 0x251e04c8152928b 0xb4a1b0c31706c1 0x96c17949498332 0x1f8412b82f69297) (w 0x15c42cd494d8542 0x25341b0494f883e 0x22fc16943618fc2 0x9dc13a86f0917f))) (q (q (w 0xbe412c815292a3 0x107c2ce495386ba 0x255e21780bc92ab 0x13e24acc037027d) (w 0x25761c9895b8982 0xb444a6886506c1 0x16405943618542 0x174179495f80aa)) (q (w 0x258e262850692c3 0x259630785c909d1 0x259e01b82350339 0x259a3f3c0390fcd) (w 0x5ac0e5496782d2 0xab60b682ac8397 0x16322fec53d0bf9 0x14e42c4458d8a72))))) (q (q (q (q (w 0xe9e1b983a68b13 0x131a1d5c3730755 0xdc41c544c786ee 0x7260b581c88717) (w 0x162a0e6c16b0399 0x14dc2b4458b8a72 0x15ae29b856a8ad3 0x6722b6c5370ad9)) (q (w 0x5a40cd419d82d2 0x67e0b4819e8337 0x1552489c5391225 0x14bc2a945558a5e) (w 0x154629785508aa7 0x6d20d8c1630361 0x58c0d941b582c6 0xa7e0b2829e8367))) (q (q (w 0x15fa0c2c1610309 0x14cc261457f8a62 0x61e0b081868987 0x22ea0c4c1610311) (w 0x189447d48bb85fe 0x22060ac888092d3 0x24523f6c3d10fd9 0x94c3f249158a62)) (q (w 0x1f964a6886484a7 0xd62410c3711041 0x18fc003435982c2 0x18de31b80068c7f) (w 0x81a003c63d000d 0x19bc103463d8cda 0x81e33982068cdb 0xa7a337c67f053d)))) (q (q (q (w 0x1a541e0429f8cfa 0x19f634b83c08ce7 0xf0233fc69b0781 0x1a7c1e046958d3a) (w 0x1a5e354843c8783 0x10f234dc6ab0879 0x1a9c21e469d8d5a 0x1a7e36084c2887b)) (q (w 0x198a261c6bf0985 0x1b4c31e46638da6 0xa7e369829e8c7b 0x10f2339c6d30ce5) (w 0x1b5431b443d8da6 0x19b636a866c8c6f 0x192a33ec6d50cf9 0x1b4432e464b8da2))) (q (q (w 0x199e36886668cbb 0x1a3a343c6d10d0d 0x1b44337468f8da2 0x1a5e36886968cdf) (w 0x81a003c6cd000d 0x1b3433f42078d9a 0x196635e86588cff 0x1a42344c6bd0d11)) (q (w 0x1af435246918d7a 0x1a9e35e86b28d4b 0x18fa354c6bd0d75 0x1af434a463f8d7a) (w 0x198634186608d2b 0x193a335c6830cd5 0x1e4400d464f8d06 0xf2e1e5801a8d07)))))) (q (q (q (q (q (w 0x6a1bac3750035 0x1c8400d437186e2 0x1ab63c7801a8d57 0x6a1b9c3730035) (w 0xf1400d437786ee 0xf461e8801a878b 0x6a359c7490035 0x1e5c00d46bb8f16)) (q (w 0x1afe3c9801a8d7b 0x6a360c7870035 0x1e3400d46cd8ee6 0x1b4e3c4801a8da3) (w 0x6a36ac75f0035 0x641e9401b8dc6 0x1b8e39183d28033 0xf4a007c00f07a5))) (q (q (w 0x1ce43714015802a 0x1a0e39c868287a7 0x1aaa263c16f098d 0x1cdc35646ab82be) (w 0xdde0b783768d5b 0x130a34fc1670d3d 0x1c5c35944c382ce 0x1aee39786ba8d67)) (q (w 0x1afa35ec7430d79 0x1c9c36046bf8e7a 0x1b3638f86cc8d83 0x1b4a368c7330da1) (w 0x1c6c36a46d38e56 0x6e36d801a8dab 0x1fb236dc8a905f1 0x4412946e3878e)))) (q (q (q (w 0x1c860ab882084a7 0x13a2391c17911e5 0x206c15c47398a7e 0xa5c425474982f2) (w 0xaec0bb875f8532 0x643ca4773857e 0x1e1e3e9800f002a 0x142a3c4c8f10571)) (q (w 0x8ec309478b837e 0xfa42e5878d8ad2 0x1e3e3fa845508b6 0x25523c8c2510521) (w 0x19523c9c27b0a82 0x1354297822307be 0xe4c3b3479789a2 0x1db42b887668fdb))) (q (q (w 0x219613d836c9043 0x183a454c19105a5 0x114c1f4878d8f1a 0x25560df850891e7) (w 0x11624b5c1790571 0x15bc310496d86f2 0x25be2e485eb0a1e 0xb3a4b8c23d0179)) (q (w 0x259c09f49738076 0x25de20d83ba92eb 0x17924bcc2370ad1 0x6ac425497b88ea) (w 0x3b431c497d834a 0x26062c5850e92ff 0x104620884170781 0x171a20bc5430781))))) (q (q (q (q (w 0x173430a461b8c36 0x26162e5846c9307 0xce24c3c61f0b35 0xdba19cc63d0d02) (w 0x14c42cc468184ee 0x5840ec49898a5e 0x1114244498b82c6 0x3fc069498d8bee)) (q (w 0x47c152898f888e 0x1c329499181ba 0x15524cac0fb1327 0x190a4cbc6950d8a) (w 0xb7a4ccc06f00ce 0x19dc321829b01da 0x5ec0ba81a70346 0xb7a4cdc1df03ba))) (q (q (w 0x267e076899d853a 0x26664cf89991335 0x184a4cdc5c505bd 0x25c0a949a18bf2) (w 0x1e003864c9347 0x125633986af0929 0x1e40ef464d88fe 0x11524d3c171134b)) (q (w 0x3a422a49a981ce 0x2476260891c9357 0x26b60ef84cd0b39 0x26be03c841b0776) (w 0x2ca4d8c5bf05b9 0x165a4d9c0970116 0x1cb24dac52f0a62 0x26de0b0816709a2)))) (q (q (q (w 0x25fa4dcc3fb0b2d 0x36c08a497f81e2 0x26f61bc88d49377 0x1e420d83bb0232) (w 0x14d430287d4937f 0x17b449149c18a5e 0xfac01c838a9387 0x2716073813f08b2)) (q (w 0x181a4e3c5350c05 0x10fc4df49c98be2 0xb542e989c4937f 0x26ba4b3c13f12ce) (w 0x272e3cd89af84ee 0x150443549bf937e 0x3fc0828794939b 0x9141238620939f))) (q (q (w 0xb54150830893a3 0x12c0ed49d385ae 0x154a4eac067022e 0xf6c2a9c6730d86) (w 0x154a4ebc52f0446 0x276611185538a5e 0x91412189b113a1 0x276e01584d89363)) (q (w 0x13642e181d105b9 0xd7449549dd899e 0x277e01581189257 0x3ec29986570781) (w 0x19da32bc9d509a2 0x9941b483c1069e 0x70c42749e18efa 0x5ac32a852d0f86)))))))) (q (q (q (q (q (q (q (w 0x187c1a782fb121e 0xa8413283690696 0x7444e9832913c2 0x26dc32b8171043e) (w 0x275c06a80c101d6 0x1e42098119022e 0x12641fa89bf039e 0x213e29984d08caf)) (q (w 0x274c32181710782 0xda44ee832906fe 0x30407889b706a6 0x46408b89d701aa) (w 0x73c32b80790826 0x195e24c83f5137e 0x136407d837f1325 0x45c08c80c113aa))) (q (q (w 0x19bc338499380f2 0x195c25543138626 0x27862bf86208caf 0x13e4364834f0bea) (w 0x132c33e865503a2 0xe3445184131326 0x1f543c2810708e2 0x275c389843f0e82)) (q (w 0x4624c9c26d04ca 0x1e41bf864901b6 0x267c4ee83d70ce6 0x12644eb899306a6) (w 0x264e3ea83f5055e 0x1af24eec5c309f1 0x264a4f1c1090202 0x195e4df84ab0cae)))) (q (q (q (w 0x264e122824305c5 0x36a4e3c52f138d 0x19524f2c0fb0002 0x18842b785b50e76) (w 0x98c1b1832d0c5a 0x8842f689d10bfe 0x58c0b081da93cf 0x14fc2a689e693d3)) (q (w 0x17b441d84990c06 0x102c4e389bf094e 0x18224f3c4ab07ea 0xcb44e449eb8442) (w 0x15341eb890a93db 0x1e00380da9217 0x274a32bc9e70cad 0x13427c49ef82e2))) (q (q (w 0x91c121890e93e3 0x27d626084d093e7 0x27de1fc83fb09e9 0x190a4efc06f13bd) (w 0x5ec08c81170182 0x12c4f849f983ae 0x27ee26084ce93e3 0x13624edc17b13b5)) (q (w 0x274a4fec3dd07c2 0xf844ec49ff868a 0x265402683b893b3 0x5ec08b81190182) (w 0x2782500c4a903ae 0x195433e834f0d92 0x13444fa85bb0a66 0xc2416049e193fa))))) (q (q (q (q (w 0x46416c884101aa 0x5c40eb81d11402 0x127c4ec89b713c2 0x195c4df81cf08fe) (w 0x27a2160c26d04ca 0xf8426749e980f2 0x280e26089f09403 0x183a502c43f08b1)) (q (w 0x14bc4274a078a7e 0x153c1108604909f 0x14cc14f85c69413 0x192421e8673040a) (w 0x30400380db01e2 0x75c0bd81170232 0xa7e1a78368840b 0x213c4f086550c02))) (q (q (w 0x1234157849f040a 0x17b450489d10916 0x10fc073896c840b 0x19260b0816709aa) (w 0x1a4b6c40d0771 0xfc1b849e18182 0x283620e83ba9417 0x28262a788551411)) (q (w 0x195c16086490409 0x6a407d4205937e 0x1a3c014839d03b6 0x13406089e10ca6) (w 0x45c08c867f0d32 0x1e41dd83b7081a 0x122c0738a0506f2 0x1cb43dc82af091a)))) (q (q (q (w 0x70c17d42c1840a 0x194e07086ba8c93 0x10fc1a281571389 0x195e13a86e90e0e) (w 0x1f02507c0671199 0xb0610282c10cae 0x104c1db89df0701 0x10fc238838d00f2)) (q (w 0x284607582c48caf 0x3040c489d50c85 0x198408b811913be 0xe343458079076e) (w 0xabc50884710cae 0x76a32bc43f0e5a 0x9b432b49d58052 0x5435d46578956))) (q (q (w 0x27aa4efc00f0032 0xb0432b49eb8446 0xde45024205840a 0x5ec03781de8583) (w 0x28461aa836c8caf 0x45c08c804b13c1 0x1af24c5c98b03ba 0x3540894a1381d2)) (q (w 0xbec0d081dc942b 0x195c03c898a942f 0xbea50cc205055e 0x3544f74a1b838e) (w 0x11624f7c11903be 0x274a50ec43f01ce 0x5a4505497592ea 0x262e32b898a9417)))))) (q (q (q (q (q (w 0x27ba50fc10705f5 0xe3423749ef839e 0x14bc29984ce9443 0x28962fa86209447) (w 0x289e04d84270171 0x1022457c56f115d 0x26c2138581073e 0x3ac0d082fa8813)) (q (w 0x76411288da9453 0x27bc17d806f0342 0x1de438382a1020e 0xd2c186835306aa) (w 0xabc1b7832906da 0x286439687b9040a 0x1a543628550840b 0x236e367857e8d8b))) (q (q (w 0x12a44f3849913ad 0xfcc4f0865713b6 0xde41db83bb009a 0x45c08c80d508b6) (w 0xabc253847b00f2 0x8143cd8725137e 0x26fe196829e840b 0x279e132826d0ce9)) (q (w 0x14224f7c0e713fd 0x1b024ffc5830386 0x1e8400c800f002a 0x259e07389669433) (w 0xdb2515c4a90775 0x1e45154a2d86a2 0x19542a686029457 0x12641b6826504da)))) (q (q (q (w 0x27b41a985ed093e 0xe3421f8470945f 0x28ce2fc86149463 0xf0251ac37f076d) (w 0x96c10d4a3786f6 0x17242fc850b0a0e 0x28e630b86130abe 0x115251dc0870171)) (q (w 0x22ec0ce4a3d81c2 0x143251fc2ff1156 0xde41db4a418b06 0x11d444c846a9487) (w 0x29161028079087e 0xe2a523c0151415 0x126434a4a49801e 0x28ac5174a4b893e))) (q (q (w 0x283c4fc81da9457 0x99451649999332 0x28b624c869893f3 0xdec4bf8a2f893e) (w 0x29361a982e306fe 0x2934527c4130775 0x29344cc83c0949b 0x26661a9849f0932)) (q (w 0xdec517897f022d 0xe744514a4d86fe 0x293c24f8a2f0d1e 0x26640d38a4d0352) (w 0x294620c84aa949f 0x294e0b68169059d 0x11c252ac5cd05a5 0x29660758a57871a))))) (q (q (q (q (w 0xf4a52dc0e106e5 0xddc1b9816d10de 0x141c12d81c894bb 0x14ec2634a5f8a16) (w 0x25ce4b982d0898f 0x1faa530c1a91231 0x7442cc4a638bda 0xdd2532c4d1121e)) (q (w 0x23409f4a67888e 0xa0c04c80b894d3 0x24b61ae892c94d7 0x29b607388b305a1) (w 0x29be073889906c1 0x1c9c3d0820505fe 0x28aa538ca4500f2 0x1c945388775149a))) (q (q (w 0x29143cd80790f3e 0x1e7c3928a4e9457 0x1fec3ba879b00f2 0x81451587a70c46) (w 0x1e845374a2b948a 0x1dd417f80790e4e 0x2662526c205148a 0x145c3ce8a4d0352)) (q (w 0x1e7c39282051456 0x816522879b00f2 0x8143d182771315 0x29143cd82af00f2) (w 0x262e04b80b2840b 0x2666260857114c9 0x2832515c3ff0b15 0xfe41d94a0d80ea)))) (q (q (q (w 0x1d3c17e8778948b 0x19863308184949b 0x45a522c40d1489 0x39c16a4a4f80d2) (w 0x29be4f9836c94cb 0x29c61bd854d099d 0xe72539c3e90715 0x29d61dd83b300d2)) (q (w 0xb7253bc06503f5 0xb8253cc351035a 0x18fc4bf8a7b835e 0x13d253ec6750ce2) (w 0xdba1fbc3f707e6 0x89c0c24a7f84e2 0x2a0e253862c9503 0x1812542c5bd0c0d))) (q (q (w 0x100c1d54a878666 0x3440944a8989fe 0x2a3619085fc9517 0x165a547c0eb05f1) (w 0x18942f24a918ae2 0x2a562a085989527 0x183a54bc6270c1d 0x136c3c64a998aae)) (q (w 0x2a761fe88d09537 0x24da54fc53f09d5 0xe4427a405580aa 0x137c0ce49378ae6) (w 0x22fc0ce4aa1807e 0x22c05e4aa385a6 0x2a9e2208458954b 0x2aa62ad819709c9))))))) (q (q (q (q (q (q (w 0x2aae28381e90a11 0x178a556c4c509c9 0x13142714aaf8a3a 0x9744a54ab18a26) (w 0x3f408186b29297 0x2ad621f846c9567 0x231a55bc1c71209 0x2aba4b0c2a112c2)) (q (w 0x13145554aaf8c46 0x144c2f14ab98a26 0x2af623988189577 0x2ad24a4c0e31291) (w 0x123443a4ab58212 0xcd44f5836e957f 0x2b0607a846493d7 0xb7a561c4c50ba9))) (q (q (w 0xf422a4ac586a6 0xa94505403d88a6 0x2b1e22c82d705a2 0x54a449c8930c41) (w 0x57425a4ac984be 0x189c21784b89597 0x2b3e0518152959b 0x1162568c2370335)) (q (w 0x11d42354ad389c2 0x2b5e13a836c95ab 0x178256cc5170bc1 0x17c2354adb8a26) (w 0x10fc23a8add88d2 0x19414581fa95bf 0x2b8e082847095c3 0x12da572c55709c9)))) (q (q (q (w 0xa545624ae782b2 0x2bae16384e495d3 0x1782576c0f505c1 0x2bbe3fa845b09b6) (w 0x2bc62ab855d0715 0xb52579c075022d 0x2b7257ac2d103de 0x24f430b4af78b96)) (q (w 0x2be62218454927b 0x139a57dc23d0ad5 0xd4c1b34afd898a 0x114c2e5860e95ff) (w 0x223a580c3e507ce 0x56425a488f866a 0x2c1607a8ae89607 0x2c1e13d841f0b35))) (q (q (w 0x179a584c23b0ad5 0x9dc2cd4b0b8a36 0x2c3e19982b8961b 0x2f2588c45105a5) (w 0x2032589c42d011a 0x6844204b15868a 0x2c662c285b0962f 0xbea58dc3ab08d1)) (q (w 0x11142354b1d8696 0x139c56884e2963f 0x2c860df81fc95a3 0x178a591c6271019) (w 0x6fc17b4b258c46 0xd2c1318366964f 0x2cae28b8b249653 0x66a596c6670369))))) (q (q (q (q (w 0x1a943344b2f846a 0x2cce17e82d09663 0x2cd617e819310ad 0xda259bc45109cd) (w 0xe945334b398666 0x4da533c46f08d6 0x9542c54b3b811a 0x160c14085b0967b)) (q (w 0x7fa59fc61710be 0xf025a0c1bb0502 0x17825a1c3e108fe 0xfc0cd4b4588f2) (w 0x2d262718233168f 0x203430785c909ca 0x6c25a5c6230aae 0x2d3627a84f90496))) (q (q (w 0x133a5a7c4c50f15 0x39c1694b518a82 0x2d5615082ff16a7 0x28ce10d885f1465) (w 0x2d5e22180e10c89 0x2d660bc83330aa9 0x86a418c4451061 0x184c307823b062e)) (q (w 0x1f3c39e885e96b7 0x33c16182ac96bb 0x1d7e3af82ba96bf 0x7ea5b0c3370c0d) (w 0x2d8e03e818d050a 0x2d3a2b2c56509d1 0x89c3044b4f8a2a 0x13e25b2c3370572)))) (q (q (q (w 0x5945874b678726 0x21025b4c71902c2 0x8125b5c16502c6 0x40c37b4b6d893a) (w 0x38c3554b6f8d56 0x2dce23c892696e3 0xda25bac9e90e29 0x57c4594b778696)) (q (w 0x9dc1b64b798e6a 0x59c0b18b6696f7 0x2df62a084d096cf 0x147c39d891b0e61) (w 0x58c4f487150a2a 0x3a44544b7f82ce 0x253440282d09153 0xbf4150810101c2))) (q (q (w 0x203e084880e900b 0x175445488050d56 0x1cc42638b670e4a 0x1c5439d82fd0a32) (w 0x27a44db84370a82 0x17b45bf85c70e5a 0xa840b3815f02ca 0x20144148740900b)) (q (w 0xbf4414480585fa 0x20164028b749053 0x2dc25bfc0650231 0xa8417b81bd01ba) (w 0xc40fe4b8185fa 0x20141788b6f0322 0x2dc2178c0cd05fa 0x33417882f300ba)))))) (q (q (q (q (q (w 0xbc617e82a11702 0xbe407e81030d55 0x6445bc81b706ba 0xbf415082d105a6) (w 0x1bda178c6f705e2 0x70c48b4805820e 0x2dbe29f84d0922f 0x1c72178c2f116e9)) (q (w 0xb4a178c2f116d6 0x643554b6b8ba6 0x23225b8c00f002a 0xf7c1d94b75832e) (w 0x2e0633f869a96f3 0x2bb60b2816315d9 0x246e0b381631235 0x29025c1c41d0955))) (q (q (w 0x100c4684a418376 0x2da25c3c509170b 0x2e1c3c54b6985e2 0x2e2e18085e69713) (w 0x15a2416c3291059 0xaf25c6c3ed047a 0xbc438c816102ca 0x2e463128b44971f)) (q (w 0x233a5c9c5cb08b1 0xca415c48cf81aa 0x2e5e13f88fc972b 0x264355810302a5) (w 0x9ec1ae86d9010e 0x189c11e873b0436 0x187440b861506da 0x4fc39a815f0bd6)))) (q (q (q (w 0x56409c8121023e 0xae41948b8f01aa 0x5940b082f10e32 0x1c541d18b4e902f) (w 0x2d9c03c80150e62 0xe41f5838b0d56 0x10dc2308459022e 0x59c39a88170b8e)) (q (w 0x47c09f8aed0e3a 0x1d040ac81390246 0xae419480d516d2 0x1c645c7816502c2) (w 0x127439486f705e2 0x1bde153892e8d57 0x5840b288890579 0x11d421f82f10e32))) (q (q (w 0x222240bc6ab0e4a 0x2dc2576c475087e 0x16141f28b678e6a 0x66c14085b10b72) (w 0x217c27284e3007e 0x20342e485f7068e 0x1cd40af85571532 0x5945ca4b7185e2)) (q (w 0x2e66178871902c2 0x2d9c1cf85870a0d 0x185c2b185610436 0x17dc48d87311732) (w 0x1cd40af85c90bf2 0x2dc439d86ab0e4a 0x57c5cc861282bf 0x11641bc84d682bf))))) (q (q (q (q (w 0x5845c780d5087e 0x14fc355872502ce 0x57c3968b990c2e 0x157421485b882bf) (w 0x135428a872c8e6b 0x28141bc89e90e2a 0x59c0b08b8f01aa 0x57e0af86ab0e4a)) (q (w 0x57c398891b0e75 0x203429f89b682bf 0x59415c83290c2e 0xbc438c815f02c2) (w 0x2d3a0afcb690e82 0xe0c38e8b67073e 0x185450288410bee 0x1c940b281630aae))) (q (q (w 0x11cc316473b8d56 0x205c355872502be 0x2d9c21385b28e83 0x185427b85f70ade) (w 0x155c1c1828b0e62 0x1cb436c851f0e76 0x28141bc84d5141a 0xca40b381630e82)) (q (w 0x59415e80d50572 0x1c54239872902c2 0x1c94178871913d2 0x1c9423986310d56) (w 0x11ac0af88170d56 0x57e3558725087e 0x57c42088050e39 0x1aac392816502c6)))) (q (q (q (w 0x5861f68afa82bf 0x2b520b1c2ff12c1 0x14645a04165887e 0xbc60ae8b3a82cf) (w 0x29021f6c52f1685 0x16544eb46ab8a32 0x94e1e682528db3 0x2d6238ac52f132d)) (q (w 0x87c5044719844a 0x1c9628c8b3e8e3b 0x20604080090105 0x2d2a041c4431479) (w 0xf6448547298a3a 0x1cc626088608e5b 0x185c45b85cb15a5 0x1cee07383450c26))) (q (q (w 0x29ca3a0c019148d 0x185c2e58459007e 0x39c1a2881d116e 0x205e5c6813e900b) (w 0x27c442548b78c2e 0xae4122830d0182 0x217417081d9057a 0x212e0af81a9052a)) (q (w 0x212c0ec82210571 0xa543ff81a9052a 0x212e0c182bc8fff 0x242e0d5806703b5) (w 0x207248dc3010bc5 0x148c592481d8bee 0x265e1f4861692c3 0x226a4dbc2ff0bc9))))))))) (q (q (q (q (q (q (q (q (w 0x3bc232489b8ade 0x27a61c989d78876 0xb72504c5231235 0x182251ec30d061e) (w 0xe4c27a46098a82 0x452523c4c11483 0x1eec4ef4ad581ea 0x157c1a1861693bf)) (q (w 0x2cee02381b095f7 0x296a59fc39308c9 0x87c0c44a5b81d2 0x2d0624e87a48313) (w 0x97c2c283a700c5 0x106c20e86f0874f 0x150442a89229687 0x2d2e01583ba90ab))) (q (q (w 0x166a5acc4290971 0x114a5b3c2430496 0x120c34d4b6988e6 0x2cce1508b328d37) (w 0x5325b8c3350c0d 0x1fbc3104b8d82b6 0x12842518654971f 0x10940074b9982be)) (q (w 0x173c22c4b9b8856 0x24560af8914973b 0x25f23b9c15f0ee5 0x57c3cb497d82be) (w 0x18ce0af86328f2f 0x190a31bc15f0c6d 0x57c31c464382be 0x18fe0af863e8c73)))) (q (q (q (w 0x19da33ac15f0ce9 0x57c338467782be 0x18f60af863c8ce3 0x81a336c15f0cd9) (w 0x57c4ca420782be 0x19560af8654932b 0x279a189c15f0625 0x57c19c49e782be)) (q (w 0x1e0af80068673 0x25fa4f0c15f13c1 0x57c53e497f82be 0x57e0af875e94fb) (w 0x2e2a3afc0df0d65 0x188c5044b9f8a42 0x18fc33481b29413 0x19fe33f86b09743))) (q (q (w 0x6c2358c63f0ce9 0x3044f8863f0cd2 0x2e9628d8b8a9747 0x14225d3c7e905ed) (w 0x2ea626281bf0a2a 0x2eae3cd81790e95 0x4f25d6c41d0de9 0x2c01d80370252)) (q (w 0x61c31f865e975f 0x19c433381b08cbf 0x2ece23b8a929763 0x1b4a5dac41b0b35) (w 0x1ebc00c800f002a 0x2ee632183c0976f 0x2eee223810108d5 0x2ef60ff803303f1))))) (q (q (q (q (w 0x4fa5dfc5cd0c1d 0x22b25e0c23d0476 0x2f0e28688ad82d6 0x2f1633986af0921) (w 0xae415d80290cbd 0x15dc1fa85968cbf 0x8c10f815e978f 0x44c08c82bf01e6)) (q (w 0x2f2e17e88aa9793 0x2f360e083a50a15 0x2f3e24d84970d31 0x21a25e8c2470afd) (w 0xc0417c82f5036e 0x22a617e88a890d3 0x24925e9c0e908b1 0x3d416f4bd58342))) (q (q (w 0x18425ecc29517af 0x143a5edc5370a7a 0x2f5447b4bdd8342 0x2f5629d8539112e) (w 0x77a5efc05711a1 0x1842834be182f2 0x2f8e29d85390a12 0x14e40e389110a1d)) (q (w 0xe945714be58a76 0x2f9e468850e95c7 0x2a525f4cbdb0fad 0x5c44864a958ae2) (w 0x2fae083870c921b 0x2fb656f843f1635 0x13ea5f7c5490ca9 0x6a40ee4bf18ae2)))) (q (q (q (w 0x1dfc5f582f897e7 0x2fde1c983b297eb 0x14f45fcc43f0ba9 0x2ff61508bfb8a76) (w 0x141a5ffc38d0a19 0x1d52600c53b0a72 0x6840df8c0391ee 0x301629d85390a12)) (q (w 0x1e40ef890d076d 0x1d5429d85370a56 0x301e30a87d6921b 0x302617085c51581) (w 0x302e29b853d0c1d 0x2d1e2728b4709c5 0x303629d8537041e 0x1752607c0c50b8d))) (q (q (w 0x14ec29e8c11886e 0x7241318c049827 0x14ec284821517c6 0x202c3bf4c158a72) (w 0x306660687ba982f 0x98c1028be10ed5 0x56c3864c1b8f76 0x306c3d78c1d8976)) (q (w 0x16ac146875500f2 0xa3c60a85110b5a 0x307e22e8215041e 0x11cc3d780791835) (w 0x30542888755183e 0x117410a820f051e 0x12840778bb89837 0x10c23283f506f6)))))) (q (q (q (q (q (w 0xa8460988971146 0x143c3b5838d11a2 0x7740ef81a102f2 0xf3c29c80790cae) (w 0x1d54131853b0a5a 0x14443dd8c1b0f42 0x854107828f182a 0xca41998be8982b)) (q (w 0x98c60a8c1697d3 0x1f5c1948bda982b 0x167430f854106d6 0x1f3c318841b0b36) (w 0x146c28a85190f76 0xdae3d78c1504c6 0xdac28481bf182d 0x3054131853b0a72))) (q (q (w 0x1eec40184e486d7 0x14ec29b8219042a 0x14ec29c89549007 0x266e4cd8ac092ab) (w 0xccc6034bdb81ea 0x306e1b38329180f 0xca429b853d180d 0x2da621f8b68980f)) (q (w 0x11aa60fc43f0079 0x2fac3bf4c21905e 0x11cc6104c239182 0x7cc0df836b1846) (w 0x3054460877f12aa 0xd2c60d876a86d7 0x17c5f282f90542 0x143c0f9836b11a2)))) (q (q (q (w 0x23043bf81bf12aa 0x14dc1e785390a7a 0xdae60a82630a76 0x2f963f585bb1481) (w 0xa2c3e78c158ae2 0x306e1b587c50dde 0x15c4610c39311f1 0x30961b587c51847)) (q (w 0x35416881eb05a9 0x7ae19480f50226 0x309e1318c0706dd 0x1a0a614c8a505f5) (w 0xa841794c2b8322 0x2ca457f877f05fa 0x2ca6613876b04c6 0x2cfa616c46305c5))) (q (q (w 0xbdc6098c2f81d6 0xdac3e282fd0542 0xa40c24c318f42 0x7ac1498bd69867) (w 0x1e845948c310efe 0x1dfc1a98c270ed6 0x7ae613876b1862 0x2ca6112822909a1)) (q (w 0xa844078c2b03f9 0xa8417b810105fa 0x1dac460877f05fa 0xbda0fec1eb184e) (w 0x7c460b82a117d6 0x309c3b581eb03fa 0xcc433b41eb84c6 0x21fc3eb41f18656))))) (q (q (q (q (w 0x83c14782630c46 0x28ba0fec76b042a 0x2f843dd4bd78c72 0xbfc3b58c0d00f2) (w 0x98c60b875504c6 0x108426083f697d7 0x18e427586a30f76 0x5c4016837907ae)) (q (w 0x7740ef83b70356 0x14dc03c89e9112e 0xdac3e2839304c6 0x1a8c23987a08d47) (w 0x2b7458d4c278f5e 0x30ae1b583cf087e 0x309c61586a30f41 0xa34054828f0b1e))) (q (q (w 0x7ac3aa8215041e 0x6a44ee88408d47 0x304014899493bb 0x77c08b81190356) (w 0x2fce03c8bf303ba 0xdac3e2875508ba 0x77a0f5c26303d6 0x7ac46b4c2782ee)) (q (w 0x197433841eb8d46 0x177c60e46a3830a 0xa3c2d685ab051a 0x23ec0f58215041e) (w 0x854107828f0b56 0x12743d745ad83d6 0x2f822d6c5ad183b 0xbfc3b58c2b80f2)))) (q (q (q (w 0x16ac3aa897b04c6 0x83c147851d0f76 0x16b43d081eb042a 0x1eba2d6c263182e) (w 0x2a543eb8bb3176a 0x14843dd81f304c6 0x16b429187cf0ae2 0x30c61b587c503d6)) (q (w 0x2fd61a5835317e9 0x15c42908a470f75 0x7ac2d685230f9e 0x1e822d6c36b0f8a) (w 0x2fe22d6c5ad1862 0x1f5c199876b0542 0x14ec29e85271266 0x16ac460877f06d6))) (q (q (w 0x7ac10a820f051e 0x16b413183670652 0xbec150830a9267 0xd2c5fa870d020e) (w 0x23043bf85ad1266 0x7cc5fa836c8b5b 0x16b60f582630b5a 0x24ce17d834b06d9)) (q (w 0x1f141318c13185e 0x2fe62d687a106d6 0x1e82609c34b151d 0x2a414785ad1836) (w 0xa4610782150522 0x2fe4460c8c10efd 0xd4c61689dc97f3 0x187c27d49dd8352))))))) (q (q (q (q (q (q (w 0xde41c983b703a6 0x5c40bc87bb09d2 0x1dac5f482b906ce 0x16ac4ee877f0542) (w 0x8541078755051e 0x7ac131853b0a6e 0x16b43d0836b0f8a 0xdba0e9cbf90526)) (q (w 0x29c45cc4bf984c6 0x2ca430887d7065a 0x291c2be8bf90652 0x16ac28f87bb0982) (w 0x1f1429b852d0a7a 0x74c2d687a106d6 0x2a3c3bf461183d6 0xa441a58353184a))) (q (q (w 0x16b43d086110f9e 0x74e0f581d303e6 0x7340e580611569 0x79c0f084e483d7) (w 0x7860e9853b0a6e 0x5c417588ab0ed5 0x1640a98329180e 0x72c0ad836703b2)) (q (w 0x1ebc3aa828d039a 0x78438680eb0c3e 0x1eec2e08b3f093a 0xe4c4ae84f909f6) (w 0x6841318215041e 0x1661b587c503a6 0x10fc1e781bd1635 0xdac0e9847303d6)))) (q (q (q (w 0x1643d088c1042a 0x16bc42c862c80b3 0x15c43e7828b0866 0x79c0f087bb121e) (w 0xf3c1e485390a7a 0x74c0d082630a6e 0xdac3e280590bae 0x74c0d082631806)) (q (w 0xa3633b86ce80b3 0x1952148c6270c2d 0xadc1b742eb8aea 0x79c0f288f48aeb) (w 0x79602c87d303a6 0x6841b5895d0f89 0x1e840f087bb03a6 0x23843d741e183ca))) (q (q (w 0xa3c2d5862903cb 0x1643e98215041e 0xbfc0fe41e783c2 0x72c02c87d303ce) (w 0xdac0e9821503c2 0x7845f585e28397 0x72e0e580590fa6 0x1e820f3c47503d5)) (q (w 0x14743dd81e712ba 0xa3c0d087c50396 0x74c10a81e1041e 0x16602c87d306d6) (w 0x72e29d853709c9 0x1f3c0e9c2771349 0x14dc29c80590b62 0x1d543fd876b02f2))))) (q (q (q (q (w 0x1fec1808c190602 0x14245f181c883c3 0x7f660587d683cf 0x14ec10a853903cd) (w 0x2f6443d87a083cf 0xc0c3b5877f06a6 0x298c3e2436b83c2 0x7f41a9836b03ce)) (q (w 0x14e402c85b10f9e 0x178c0f0877f0a6e 0x7843128c1c83c3 0x7f447a87a083fb) (w 0x7f45f687a086d7 0x1ebc555836b0bba 0x14ec29c81e10c4a 0x6a443641fd879e))) (q (q (w 0x16ae1a98a6286d7 0x2d342d6c63f0cd1 0x179c23c81e48b5f 0x8645af845483cb) (w 0x184608381648433 0x1e8421f85d50432 0x177429e870d093a 0x8660f0853b03ca)) (q (w 0x1d543e282771529 0x1f5c17f830303ce 0x18a43e781e503fa 0x1f4e0f082190f5e) (w 0x248a3fdc5ab0f89 0x17b43e9876b0666 0x18a43e781fd0fae 0x1f4e0f082190f5e)))) (q (q (q (w 0xc0c3bf81e70ff5 0x7940fe87d705fe 0x8643d786290f9e 0x14243fd41e783c2) (w 0x303418081e30efe 0x1f4c3dd81cb03ce 0x8643d786290f9e 0x7840fe87d703ca)) (q (w 0xafa0e5c53b0a72 0xd2c53141e182e2 0x79e1c9891c83cb 0x15c4523897b0f41) (w 0x14843dd85230f9e 0x7f60e5851b0f8a 0x12743d083cf17d9 0x18943d785d90433))) (q (q (w 0x72c3aa851b03fa 0x6845fa8a6283fb 0x1f5c523890f0f42 0x1eec3e7857103fa) (w 0x146c29085230f8a 0x1eba0fec1cb0eaa 0x1f4e4bd88d711f6 0x1f3c3e986291839)) (q (w 0x175414982b88ff7 0x1dac1998179087e 0x7f429d853d040a 0x188c3eb86290f5e) (w 0x1f3c28e87bb0fa6 0x1f4e3fd87a10396 0x1daa3fdc5410b39 0x77c264817916da)))))) (q (q (q (q (q (w 0x13a242cc27700f2 0x5c442c87bb1276 0x14ec29b807903be 0x1f4c20d81fd04ee) (w 0x23065d7819c90b3 0x235e2a285430ca9 0x17660e585d91815 0x28fc5cc89f90efd)) (q (w 0xdbc194832d066a 0x22543fd876b082a 0x83c54987fb8fae 0x1ebc3e982770a5a) (w 0x1eec0fe81cf10b2 0xca451f8c1691c3 0x1f5c44a876b06de 0x83c47087a11766))) (q (q (w 0x21643d787d304ee 0x1fea470c1fd039e 0x238423b87a10bb2 0x1f4c13b852d041e) (w 0x7f40e788590f5e 0x226417c420f8f76 0x2a4c3eb8a630696 0x2fc40d081a90efe)) (q (w 0x1e442c87af0726 0x144c3e287d303fa 0x2fd22ecc1cb041e 0x2ecc3eb8a6303d6) (w 0x1f4c10a85d90f42 0x7f40e788590f5e 0x72c10785130f8a 0x7ae42c87af08f2)))) (q (q (q (w 0x302a0fec40b0969 0x83e0f581cb0bb6 0x145c0f585df0431 0xdba10cc1cb0f9e) (w 0x1dfc17f876b17d2 0x10bc37782751016 0x16d43aa82190f5e 0x14dc29c87cf0a46)) (q (w 0x72c0f585db00b2 0x1f142d5877e8433 0x7ac0e5851b0602 0x72e10787d70432) (w 0x22543b582ff182d 0x9dc10787d703d6 0x72e10c81cb0eaa 0x2df20f5c05b0755))) (q (q (w 0x11ba107c4c102f2 0x3ac07a87a108e6 0x1766038897e8433 0x66a3e9c46f0f41) (w 0x14b451747fb8076 0x45414e8c0e90b3 0xeec1bf897f0c72 0x45406485c691c3)) (q (w 0xdfc31c80d70532 0x2a0426749f98776 0x238403883ad09aa 0x17b41cb88590cba) (w 0x2ee21d6c4c114e2 0xa5c15c485981ae 0x28fe01589e091c3 0x2a06321868b0701))))) (q (q (q (q (w 0x2a0e0e585ff1505 0xee41c683930fa5 0x2f3405288628fa7 0x1dfc07a87a10e1a) (w 0x3ac3e987c512aa 0x10bc3778075022e 0x16cc20584b1095a 0x14dc1e782150a72)) (q (w 0x27e2052c0590a76 0x9f403a81171406 0x2744338866d0cf6 0x130429689bf06de) (w 0x17b419986050a9e 0x12c623984b4842b 0x45c1d48a030c7d 0x171c210829900ea))) (q (q (w 0x195433a84810d4a 0x14b44df836f13a2 0xccc302854f0982 0x20ec10a83f70bda) (w 0x12062608a710666 0x864352cbfd0efd 0x86608b83b9071a 0x15f438ec71d0d61)) (q (w 0xd4c400836d133e 0x1a943e9c9bf0a5a 0x1dac10c807100d2 0x1f4c3328b4c8433) (w 0xee403880690c6e 0x8643d0839313d2 0x2ee210cc4c1039e 0x743e946a58942)))) (q (q (q (w 0x2ff422b877f0716 0x280c1e48473087e 0x46406a87bb022e 0x2cc45a649f98ed6) (w 0x1a41d787d30842 0xfdc538807100ea 0xdfc5d147d38982 0x291c07a83b70afa)) (q (w 0x27e43d0839312ba 0x1ebc3e981170232 0x120410c87bb0982 0x146428f87c50f76) (w 0x1f3c3d781cf014a 0xa406086b0814b 0x46419a804f06aa 0xdb40ef89bf022e))) (q (q (w 0x1bbc13a836f11ee 0x14b4205842f112e 0x18f4361448180f2 0x88c2a889d10fa7) (w 0x20ec302836f07c2 0x27e64df85ed0a5a 0xac40084f3076d 0x76c0ef897d06c6)) (q (w 0xcd43b589d302e2 0x3544fc83290666 0x26fc08b81190182 0x1d5403c81cb0a5a) (w 0xa644ca49f98992 0x13b44fc8526951f 0x1d5424085b30396 0x14e43e780590f5e)))))))) (q (q (q (q (q (q (q (w 0x18fc4f349f98a6e 0x140c1d4836f0096 0x45c060852d0666 0x1a549c0790232) (w 0x225c1dd804d06fe 0x23da54ac0c100f2 0x143c34881a113ce 0x14b429c845d073a)) (q (w 0x2c6e1c687c50a76 0x5d60ba826d03bd 0xfcc58d84630f41 0x11cc4774b1b809a) (w 0x1e84079800691df 0x228c1bc837f11de 0x3545498a951636 0x26fc08b81190182))) (q (q (w 0x16cc3e285110f76 0x14e43e780590902 0x1d544fc80790a6e 0x29654187af014a) (w 0x110c15480fd11d1 0x6ac1cd895a91d3 0x14e424085b491df 0x1a62240c0590a6e)) (q (w 0x12ac245848d07f2 0xac31c84810f5e 0x45c08c804d0182 0x14b444b80790776) (w 0x14dc29c85b50816 0x85410c448180b2 0x1eec28c87c50816 0x16d424087550a3e)))) (q (q (q (w 0x14dc29c80590b62 0xeb41d942198f9e 0x2ff450e877f06f2 0x85424e876b0f42) (w 0x1f143dd82190f5e 0x12043aa85190a3e 0x2942d885b50816 0x1f3c02c85370a72)) (q (w 0xd3c3ef8368814b 0x12aa10ac5370a7a 0x86620983bb07ba 0x14b452589e717e5) (w 0x1e410c849d042a 0x1f5c31387af0eaa 0x140a10ac7cf014a 0x276c3b586390096))) (q (q (w 0x12745178553040a 0x1e42968499093e 0x1eec0ba87bb0182 0x45c10a87c50a22) (w 0x1d5403c82190232 0x2943eb86270f5e 0xac5eb42158f9e 0x102c44b83bb009a)) (q (w 0x30410c82150b66 0x1ebc03c81170232 0x14dc29685390c4e 0x2943eb87cf00b2) (w 0x2943eb8c0b0eaa 0xdfc01484d4842b 0x46450180c10c72 0x2d321d6c4c1022e))))) (q (q (q (q (w 0x199c075897f14ae 0x276e1a286148903 0x120408980d70ed6 0x1c40348639087e) (w 0x14b429e8a2f075a 0x12743d084c10a6e 0xdec50084aa875b 0x2fec3d044818826)) (q (w 0x12041d649f98526 0xae21d6c7d70982 0x5c4603849d13f2 0x147c40184e50ed6) (w 0x200e29d85370f76 0x1c403486370cf5 0x8841dc89f984fa 0xda44cf838d1362))) (q (q (w 0xd4c60080a906da 0x16cc3bf840b0866 0xeb43e2851912aa 0xf3c1e485391006) (w 0x1ebc0e780590a6e 0xf263e787d70c4e 0xde41c98b690f41 0x1bbc03a83bb0772)) (q (w 0x1eba1e7c40b085e 0x1f143dd83cf075a 0x16c42da85190a3e 0x29410a81cf0792) (w 0x16429b85390f9e 0x2961a78a2480b3 0x14dc29e89db1819 0x14dc29e89da842b)))) (q (q (q (w 0x24344928528875b 0x1dac0bc87bb042a 0x1e40d081df075a 0x163c29d853911ee) (w 0x1643aa82770396 0xf2620584b8842b 0x30121e7c5710b36 0x150448f87c50a56)) (q (w 0x72c02c858f0992 0x31c06181128a73 0x171a189c52d0626 0x14ec29e869f1822) (w 0xa8429c8313079e 0x1dac3bf867702b2 0xccc1a983550e1a 0x223c1b7836d137e))) (q (q (w 0x8543eb862b0bda 0x1ebc2c7852d04ee 0x8560e580590eaa 0x166a189c1a90c69) (w 0x2f121e7c3f50aee 0x1e41dd453987b2 0xeb61d6876a8a77 0x12aa2dac24903b9)) (q (w 0x2f543e246ef87c2 0x106c02c859b0ae2 0x1d5410a827700b2 0x9dc2ce421580b2) (w 0x17bc23f86028eab 0x3bc07986428f9f 0x243624686549007 0x1f82492c5790ce1)))))) (q (q (q (q (q (w 0x41c46c495585fa 0x28060a480b293b7 0xcd4541c27306cd 0x2a561ca86389527) (w 0x35c31c80f3149d 0xca42968bc901b2 0xeb429e85370c2a 0xd3c1b782730ce2)) (q (w 0xca402c852d06aa 0xda429e85370c2a 0x14dc29e86150652 0x2b7434143ad8fae) (w 0x20dc3bf46839776 0x185460f83290d06 0xeb43d08473087e 0x1ebc3eb85370a7a))) (q (q (w 0x1240238c08875b 0x18c4307468381ea 0x1642c785370a7a 0x1f5c1d684a70396) (w 0x1eec0b88854875b 0x2ccc59a82d30652 0xeb410a82fd0542 0x19b4332453780b2)) (q (w 0x1eee0d9829b0a7b 0xb8c16f8579009e 0x223c5ed8a631002 0x73c29685ed06a6) (w 0x1f5e02c83ad042a 0x1f5a29bc0e70a6d 0x1dac29b877f01ea 0x151c5e245378f42)))) (q (q (q (w 0x128c250883b0c0a 0x1643d0852d0bda 0x14de29b83ad0666 0x151c30183d90b2d) (w 0x215623984b68faf 0x1ebc2ff858f0c56 0x72c02c83ad0a6e 0x14de29e81b28397)) (q (w 0x1ebc0e581590e19 0x25540f287c48397 0xbf41508107164e 0x79602c83ad042a) (w 0x223c43a89bf1219 0xeb42f680590a5a 0x15e40e5849f0932 0x7943bf83530c42))) (q (q (w 0x17b424e87a10e1a 0x79602c83ad0396 0x8561aa834f0ce9 0x22443eb853d9496) (w 0xeb429685ed0c3e 0x7943b581cb00b2 0xeb40f2876b1672 0x72e49087ea80b3)) (q (w 0x22320f2c5f50fd5 0x68427d43ad81ca 0x684171452d85f2 0x1dae2dd84f68e1b) (w 0x29423bfc48b0ca9 0x93427b47a1891a 0x74415c47af8492 0x76a0e8c36710ba))))) (q (q (q (q (w 0x1f160bc84c10ffe 0x8523ffc19f03f5 0xe6c232488d8c7e 0xf02486c8030c86) (w 0x189c45c49218942 0x25d61a289749173 0x1812527c1590df5 0x90c0da4a518a9e)) (q (w 0x76a58dc1db03be 0x3cc0338465009e 0x2c563138b149663 0x1f322f8c5f10c09) (w 0xd4c3104b5f8b2e 0x76c0c481dc96db 0x2df627982e28313 0xe543214baf971e))) (q (q (w 0x14d45434bbb8782 0x5fc15f4bc98a5e 0xcd45284bd58662 0x17c619685f094a3) (w 0x19c25ebc2771311 0xc442e34b2d965a 0x2fa60e3850a97c7 0x77a4eac02113a9)) (q (w 0x171a5f5c0210052 0x2c6a5f8c5350a66 0xcc415f4bf38cca 0x2fe611181de97eb) (w 0x5e414a817306b1 0x2fee04b806286b3 0x9be13782670ce1 0x2592470c32f11c1)))) (q (q (q (w 0x155c406832903c2 0x2cbe01b8b2e83c3 0x2ff60b6816b05e5 0xeda600c2990c85) (w 0x1db2035c39500d6 0x138a601c7630c4e 0x189c3c04c058b92 0x14442714c078eee)) (q (w 0x3de07b899c9817 0x86a4cec4c51815 0x164428421b80b2 0x1b6e02c86da90a3) (w 0x217a3f2c0590fc9 0x164459485f80b2 0x213602c884c9167 0xd82440c0591101))) (q (q (w 0x164007436180b2 0x5602c8014801f 0x28e200cc0590031 0x1645244a3980b2) (w 0x29b602c8a6c9493 0x1c925adc05916b5 0x164519472580b2 0x2e6e02c8b9a9467)) (q (w 0x21a23a0c0590e81 0x1645e1486980b2 0x16602c88ac9787 0x2f8a456c3d90765) (w 0x3c36a4be38536 0x303608182f89817 0x2002607c3510ce9 0x1b32608c24b0492))))))) (q (q (q (q (q (q (w 0x25d260bc00f0032 0x160c4954c1982b2 0x1e0260dc1c30506 0x1af260ec6e1159a) (w 0x543684c258032 0x302a616c00f0032 0x1392605c019002a 0x30be28f818f0ab6)) (q (w 0x30c60b6816905a5 0x30d600780190d65 0x10261bc9f11699 0x16fc15c4041810e) (w 0x2bf628a8afc9873 0x309600780151849 0xae432f821f06cd 0xcac19886749877))) (q (q (w 0x30fe07e86ba987b 0xda2620c4c109a9 0x150426c4c43865a 0x2bf60c98afc988b) (w 0x51442f827f0165 0x5160438137027e 0x1fb2623c0990165 0x86a624c38d169e)) (q (w 0x86a625c281050e 0x4e40458c4d8242 0x2f2a627c85f027e 0xd6c10d4c518326) (w 0x13045a64c5386ba 0x6e404f8062969b 0x315e5e0861498ab 0xae262cc2330c2d)))) (q (q (q (w 0x30d262dc33102fe 0x5460b4c35802a 0x31761508b26982f 0xd4462fc26b06d9) (w 0x217c498821a98c3 0x30360de8c0c9263 0x1b4a631c53f099d 0x1eaa632c0fd0206)) (q (w 0x22cc16a4c678726 0x31ae31584b898d3 0xeda636c5790c41 0x31be1ca8465008a) (w 0x31c65e5818b18a5 0x31c2639c35d104d 0xf641dd4c71868a 0x2d3c4898ba898eb))) (q (q (w 0x31e611382b898ef 0x854310859106cd 0x17b419986051122 0x31f610a880098f7) (w 0x31fe3108bd106cd 0x320631384230971 0x2276629889d0435 0xd9a296c34b0a59)) (q (w 0x15e42cc4c8393a2 0x314c42f8c56990b 0x17242e882fb06ba 0x244c1ae8ac898af) (w 0x1cca643c78b0a12 0x3012644c16d164e 0x301654c851f0aae 0x6840df84f70f85))))) (q (q (q (q (w 0x1e52645c5330a62 0x142a646c10301fa 0x323e28d8b87970e 0x18fa648c9130a11) (w 0x18943094c9381e6 0x325e5ef81fe992b 0x244c201821b050e 0x146c3f4878b04ba)) (q (w 0xbdc15385d105f2 0x326e28d85e29933 0x1bca64ec18f1191 0x160c2844c9f80ea) (w 0x26ce03d89b29943 0x1392651c6271531 0x86a652c5570a3e 0x18a42f44ca78ac6))) (q (q (w 0x15bc2844ca98a46 0x3212656c6211957 0x15e45d04caf93a2 0x86a658c62100e2) (w 0x62c10d4cb38482 0x32d616882d70546 0x10c31f4cb79166 0xa144d94cb98da6)) (q (w 0x2fbe2a38bee9367 0x1b3265dc0dd0da5 0x1546474cbd81ba 0x33060918786997f) (w 0x1c42661c33b05a9 0x1646504cc582b2 0xd546414cc78436 0x33261358c849907)))) (q (q (q (w 0x332e07980690229 0x3262666c56f0a19 0xde454f4ccf837e 0x33460df8c8e953f) (w 0x21a2669c69518f5 0x24441b9486998a6 0x3f408186bc99ab 0x33660b0813e99af)) (q (w 0x154266dc5210bcd 0x108c3c347d38fa6 0x337e13d836e99bb 0x31dc670c35d05f5) (w 0x108c5ef4ce3837e 0x9c45cc4ce58b6e 0x339e290891a84e3 0x326a674c123026d))) (q (q (w 0x5ac0fc4c9b8602 0xe346664ceb82d2 0x33b62e48c9c999b 0x33be30a85610f0d) (w 0xaec15e8331030d 0xa1413f821a830f 0x33ce139836e99e3 0x303a67ac85f116d)) (q (w 0xca409f434d869a 0xa9c650821a981f 0x33de62982fb0ba2 0xeca67cc41d0771) (w 0xc046674cfb872a 0x1aac42f8a38999f 0x33f613d894e9473 0x33fe0b48ca50e79)))))) (q (q (q (q (q (w 0x1ea21acc17706b1 0x2342680c7ab1576 0x101c4314d0380b6 0x2e1452f4d058b0e) (w 0x341e4898ab6970b 0x1c8e15f882d0e45 0x142a416c92f0435 0x3244285492f80ba)) (q (w 0x342e04d80b49a13 0x20b617d81c31059 0xb9c3f48ac90435 0x15a430a4ac9854e) (w 0x343e07581549a1b 0x86a416cc531059 0x27fc30b8d118abe 0x344e30985c90bf2))) (q (q (w 0x234247ec28311f9 0x143467b8d158206 0x217c0ac81c31902 0x1bde37b821a9a2f) (w 0x66a68cc22b0b71 0x34642724d1b8012 0x8ac2724d19968e 0x17dc30a4d1d968e)) (q (w 0x33360d08ccc9a3f 0x17242fc89ff0435 0xd1c2c18d169a43 0x314c0a94d1790be) (w 0x349668b8d129a47 0x1922556c5111559 0x22c6854d2798a6 0x55c515821b0b16)))) (q (q (q (w 0x34a662986da9a17 0x2b266948c531591 0x1952695c63f1879 0x17e46534d2d8482) (w 0x158c62986f6994f 0x17245a346f78c2a 0xf6c38a4d2f8c1e 0x34c603381168e2b)) (q (w 0x185a699c3e70f19 0x329e42f8613194e 0x2c32699cd330c1d 0x159c30b4d358e2a) (w 0x338269bc85f0436 0xde40354ce18386 0x158c62c88c89a73 0x34ee11984e898b3))) (q (q (w 0xbaa69ec26b1879 0x5cc15c42eb8ae6 0x329c5648d269a7f 0x28ca564c4c518b2) (w 0x19d2324cc530c92 0x97c5f34d2782e6 0x22a26a0c0a3013e 0x11cc60f48a98542)) (q (w 0x317617e8c5c983f 0x12c239ac6270e69 0x5bc67f4d4382b2 0x2fb623a8bec99ff) (w 0x32d265bcc31196d 0x30c43f24cb594a6 0x2fbe2978bee8fcb 0xbaa46bc52f11ad))))) (q (q (q (q (w 0x9646a042eb8a62 0xd86618836084b3 0x5121d3c583074d 0x146451c4145801a) (w 0x30c61a288109473 0x1384563800914e5 0x173430a85d308b2 0xd1407382d705a2)) (q (w 0x1cee39d8804958f 0xe9a402c1571365 0x217c37b43a784b6 0x26ce0b78c568def) (w 0x2ada0a2c1570289 0x1e456a4c579222 0x1c5638a859a9a83 0x34426a2cc5305e5))) (q (q (w 0x217c30986170bf2 0x17e464e821a9a23 0x4626a3c6f70b92 0xca464a4d4980ea) (w 0x321e0df8c86992b 0x33026a5c5cd05f5 0x15840a9814f0146 0x6dc1ae8d4b0c2a)) (q (w 0x1cfc19481591a8e 0x330646587588147 0x22726a6c2290b31 0x2e624a3cc53128e) (w 0xaf26a7cb0d082a 0x1cc08b417782ee 0x354e21284b89aa3 0x1faa6aac1590971)))) (q (q (q (w 0x188c56c4d578ed6 0x9cc13586769ab3 0x35761a28cb49ab7 0x2ab26afc58711a1) (w 0x1c925a4c4c51692 0x189c2c78cff0aae 0xd144d0821a8e4b 0x358600c87009343)) (q (w 0x160c0b38bdf1785 0x172430941678426 0x358e12e8c769787 0x80e101832b0cbd) (w 0x2b126b2c0eb15d1 0x1d326b3c2d50526 0x2d146604d699196 0x306c6884d699ad2))) (q (q (w 0x1eca6b5c7050dce 0x12746b486230c4e 0x1c8e0bc87229ad3 0x33066b485171981) (w 0x57a6b4c2990579 0x35b65ea82bf0306 0x21f26b7c21506d1 0x2e443d84d7188ba)) (q (w 0x2e443d44d738fb2 0x2e443a64d758f7e 0x24f41c54d778eb2 0x172c0ae80e508a6) (w 0x189423c8329192a 0x1d436e836f127b 0x1a46b64c958232 0x9ec36e893d0232)))))))))) (q (q (q (q (q (w 0x1d3c3a98c9504d6 0x1d5c23c86250f1e 0x127446587590e9a 0x32564658744927b) (w 0x1dda49eccc1127a 0x2d245914cc1893a 0x142a6bcc5110aae 0x245c2c38d291a2a)) (q (w 0x13146538c590386 0x35ee21284b49a2b 0x1d642898d711aed 0x2be249ec93d1196) (w 0xec22d4af981be 0x35fe1c488df1afb 0x360622e88cb10f9 0xbda6c1c32b13cd))) (q (q (w 0x1d1a6c2c16d02d6 0x70c10d4d879196 0x354e0ad8d529b13 0xbd41a588650dba) (w 0x17342fb8757186a 0x185c309855f0ace 0xda45df88149b17 0x34a46c583290476)) (q (w 0x361446586fb0e9a 0x20562eb830b01d6 0x34f61b48d3d06d9 0x1c431f4d8b842a) (w 0x189c10e87571b16 0x1d4c37d874d1a52 0x360408c88151196 0x3ac6c280f301de)))) (q (q (q (w 0x325449e85d70616 0x217a40ac1131b0e 0x3614694493d925a 0x21c072813e9a53) (w 0x361604d81529b03 0x361e2b0838309d1 0x13b41808c891931 0x17c3c54c89837e)) (q (w 0x7ea668c51b19a2 0x94410d4d8d967a 0x31945b18c5284a3 0x2bcc37387050e56) (w 0x334407585d105e6 0x1cac28d83011932 0x6fc22e849d0f66 0x12743b14c99902a))) (q (q (w 0x36461358d6c9b1f 0x326a64ccc991981 0x33844894c9b8c4a 0x2f0c2e685090f16) (w 0x1e326c9c1bf0c26 0x12e42e484c50856 0x337c379815b190e 0x143a6cacd930652)) (q (w 0x1e1c6aa8a2b07fa 0x352c6708c530ace 0x2f0c30b85cd0bee 0x34926cbc73f0c26) (w 0x366664d873f08ba 0x365664d8d950fb1 0x11625c4c1bf1711 0x1e346cdc38501ca))))) (q (q (q (w 0x2e242e485cf098a 0x36646ca8103191a 0x22da6cacc9b08ba 0x365c646815901ca) (w 0x10542cb4d978e22 0x56c39f89469b33 0x21c03e80b29b3b 0x9fc04c8d9d191a)) (q (w 0x1bcc0ad885f068e 0x1f646cb832919be 0x1c446ca85190a2a 0x365664d873f037e) (w 0x2407289b31711 0x35243794d97837e 0x17242e8882d100a 0x8243ff482d8e7e))) (w 0x1541d18913167a 0x1e5441685090f16 0x28c0ac88eb1b2e 0x51cc9b037e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,234198726703366148),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(30,14497235077),(32,7231862348606625349765),(42,1044962122310688903),(44,1040433780048076967),(53,47833319546887),(64,11275468937),(65,14496997523),(81,1551065097871824529667449552472644085953624703594727448596),(82,901179),(123,47832917008403),(150,7010614016860560212110),(162,626448742861025877538550907013),(175,262461424171356899302904479748),(176,138554573168781),(177,1121500773102297223),(178,16711868566),(179,4888635188481643205669913334481065),(186,55528357437448),(187,238718270792957957),(194,10773132750418941878276),(195,88255274419400942389723140),(196,88255274414892394825711620),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(216,10846928735012546469894),(217,10847144907794660253702),(218,10847144912193109417990),(228,819750800968704134),(229,508967237945180222),(230,1035923583082487942),(232,2287666511357753573417),(233,7583637540),(240,77380587593330981645754388),(242,62129319690299),(243,62129320009815),(244,1121523314164293729),(245,126457663250575),(248,1842030525804879918),(254,123709554950225),(257,30225322444884697820577798),(258,1026920227353051177),(259,1806001728584532012),(263,4612194981816908029993),(266,222108462866476),(268,6510190600),(269,102266259734690),(296,860289795288826018),(297,62871780369240584889786503),(300,8523413693229088104591),(311,14610330271413866733609),(312,32039744295561959397769233),(326,1652879341253935148),(328,1139543212715417788),(335,491579),(342,837769598330101906),(352,14429618245),(354,335894),(373,34156250045217882449068076),(376,1013422626436186257),(393,56628540153892),(397,1135011022027194523),(401,124258908332187),(402,1580821749363753036),(412,37480611392548597437677612),(422,1819512527802261548),(428,262460819782265591832420433926),(432,828762948898046100),(437,56628540252201),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(453,125358017388676),(467,72846599139315178533879943),(468,3556835333),(469,126457663250566),(470,15369699461),(480,1837526928123871308),(482,923326993851793540),(484,140752589160529),(485,932334193106534532),(487,7583948848),(488,986377388634980484),(489,119860593524899),(502,224307687694414),(507,56631426162767),(516,8892371093253319286929),(520,15053052129185513554001),(523,123314603055803474457083982),(542,1751949738842415122),(576,55531914666061),(580,137453652033695),(586,4575269962973801201740),(600,123709488234656),(609,222108194734179),(611,15436906723),(641,454892702174330888),(662,55617339886204343890264127),(667,262474118076930293647676858374),(668,3911142140323983663182),(669,5369266217),(670,477434891916009516),(680,13429734148748914294828),(681,37480832969667857997201452),(682,13429788191944442740780),(690,8449626711987856973988),(692,1080994217999302828),(693,1135039063399170220),(694,1135037413527748780),(698,29140279664661),(703,13503521126143398363182),(708,131957436235982),(709,131957436039342),(710,131407076245678),(725,68727060881463),(726,162179173105668),(727,255045269358156281734655688708),(730,283753167957860360),(748,218256749289481),(760,8389492795),(766,138555311210682),(772,563012082607030332),(776,136903627563167),(781,499953440211329074),(793,213856219611140),(794,2751774756),(795,216055242866692),(796,218254266122244),(797,75868175800576053846638739),(798,1751958533056086060),(799,222652312633348),(800,3318039),(801,224851335888900),(802,7748447747163028619411),(804,5132034007244633709559522042044566),(805,3252501),(806,558504634151977036),(807,3350805),(808,3252503),(809,8412530531066719535204),(810,32039854985043497118449708),(811,55528558764037),(812,3318043),(814,3252517),(815,247606143699950350403966746630),(816,15089670863666976956420),(817,3186983),(819,3252519),(821,3350823),(822,1769972931565568044),(823,14646976032994075500562),(824,1783483730447679532),(825,1751958535203831884),(826,1819512527466643500),(827,1842030525603495980),(830,1769972933713313868),(831,1571814550109012044),(832,7583793193),(833,47832446869511),(835,3252549),(836,3318085),(839,3252551),(840,3318087),(842,1824016129241759820),(843,1787978535861379090),(844,1783483732595425356),(845,219908097597458),(846,1837518131762454546),(847,224307217989731),(849,262460819671553603842240454660),(850,32039744304579052176457732),(851,3318109),(852,3318111),(853,1085494517078286505),(854,80273342496875),(856,32038674249289996760563716),(857,756685010740740136),(859,86871083196465),(861,1026900988382969956),(862,1134987379439861884),(863,1080944183911415920),(864,963850593599782998),(866,277331515939669833294834925612),(870,819735405523927094),(872,1035908187637710950),(873,1008886589873487968),(874,810728206269186100),(876,4575283472122811891761),(877,8523251547150365327510),(881,1153060609002791128),(887,59929893929037),(891,76473782494087081736028319),(896,86871217586308),(902,91813382119446),(906,2515298598551167508531403343396908),(908,110016271317446433922424869),(910,2535563674272304291895293711007748),(912,65591494578024475350147206),(913,9445872431973909471252),(914,9335137995816192188585),(916,9335174030110768922792),(918,68726255394893),(920,463926291520200745),(922,9335137996365679403184),(924,1031448572636463213),(925,17181941941),(928,981897982156251301),(932,454900949786730537),(938,62129655382057),(943,756686660008181800),(949,67627347927078),(953,262461424171356899304313880582),(959,2535563673064669874986708757757996),(963,1117012568181407864),(964,486444289120182308),(965,8560329705973257527465),(966,9445872513900076630220),(967,9445872508401713086612),(968,1080968925809049744),(969,68727060865041),(970,1116972980930379896),(971,250093509938992619872183500836),(976,68725986926609),(983,56631426015279),(989,2150187974379703077300932383662086),(994,32040334703960659788636198),(999,8389492827),(1001,277331515939669825596911108140),(1003,563017031214809165),(1007,139105000063037),(1008,855785096552554646),(1009,138552827412577),(1010,6789226077373397647508),(1011,108313439240333),(1012,1071984270166614182),(1013,67077793439806),(1014,1035926876180766772),(1015,67624126308374),(1016,986391683225870484),(1017,16846094484),(1018,1153060608667222164),(1019,34088551882774),(1020,60480052568134),(1021,810742502202318997),(1022,9335137996365948010692),(1024,8389509182),(1025,224855966539780),(1026,779215654939140231),(1027,30240126828564),(1028,30240126607365),(1029,450608),(1030,1153060609002873020),(1031,7932928714643804070023),(1032,103366442524819),(1033,846764701547397267),(1034,76473081297127646855348244),(1035,8855504633849214926996),(1036,14497276052),(1037,55529901023268),(1038,140754468692149),(1039,1153060609002676412),(1040,1080990366486618164),(1041,8781695141206178586793),(1042,1139511873076895877),(1043,7010591510958125162646),(1044,139100503318697),(1045,1153058409375244457),(1047,950360688727212182),(1048,139102919516314),(1049,101166009729078),(1050,117659958779958),(1051,491575),(1052,32989040254996),(1053,8389361724),(1054,8389492796),(1055,15905824828),(1056,3691397158),(1057,1017933926403367090),(1058,1652879343401680972),(1059,277332120402588647808677019694),(1060,72845455256526777146785932),(1061,454892702778163205),(1062,76171182117838041390874820),(1063,7181475876),(1064,76171182117838041390874757),(1065,32989040255012),(1066,140752589611168),(1067,828762948898160788),(1068,262470492037476325643882905604),(1069,1139534964633067667),(1070,34088551882790),(1071,139100905914530),(1072,454917442998018089),(1073,6715398557137041014926),(1074,7583809553),(1075,1126024165750956215),(1076,75262384554053699334561942),(1077,8389492828),(1078,3691421734),(1079,1139534965237235890),(1080,486444289657053225),(1081,8855464076159572877366),(1082,7584096348),(1083,47832917008422),(1084,30240126844950),(1085,140754200363223),(1086,117659019255848),(1087,8389042224),(1088,8301953676907440758934),(1089,62128917102600),(1090,62125158744072),(1091,7583637542),(1092,14497234965),(1093,7674638263316085088398),(1094,3910993494593413103620),(1095,68727664943149),(1096,563017031214342189),(1097,4612235519708495314993),(1098,68727060471849),(1099,5369282601),(1100,1237000),(1101,9445818460804647608401),(1102,55314776489015142755066006),(1103,14362591329),(1104,1017933926738911410),(1105,4698177577),(1106,1237012),(1107,563017029805252677),(1108,100617462030469),(1109,846777897297813668),(1110,51132458647620),(1111,16040583290),(1112,1121496924677243028),(1113,103915996954786),(1114,1044961022799618212),(1115,77380587588826831726575764),(1116,9335137992514435580052),(1117,1121499673590669445),(1118,92370050818182),(1119,828761849185280148),(1120,564566551308115938458780082334),(1121,1121499673590669476),(1122,11275468809),(1123,1121500773102297238),(1124,9335097462319832473764),(1125,335892),(1126,3691053063),(1127,14496079893),(1128,117661570228358),(1129,9445854489603680559238),(1130,14094467093),(1131,34156176249234388490338350),(1132,15101255830),(1133,15053047628335000698926),(1134,16711868564),(1135,1044961022799282309),(1136,68723436593188),(1137,945863677914292274),(1138,55528894308390),(1139,137454121574547),(1140,12282224787),(1141,100615985479827),(1142,117659824562228),(1143,463926292795170823),(1144,59380406312996),(1145,633901773896658357116426977490),(1146,136904768676024),(1147,3221561382),(1148,495452589698629654),(1149,140754200305848),(1150,72845455265533977341075592),(1151,1080968925809016990),(1152,12819210398),(1153,1044962122512515238),(1154,1121523316177813670),(1155,117658348609669),(1156,120411020517574),(1157,56627600588807),(1158,15089900570890291265540),(1159,60480052568102),(1160,896317493198864519),(1161,131957435981998),(1162,4095641104608263618604),(1163,8781695141208258961583),(1164,62129320009766),(1165,1153058409375260841),(1166,62129320009798),(1167,62129655570480),(1168,1837526927922544716),(1169,563017031214735420),(1170,14610330274165867102252),(1171,1121523316177961144),(1172,62126970707985),(1173,71937838568131166416920721),(1174,8523224525002509770911),(1175,8560329705973257265287),(1176,76470978332271153312424084),(1177,824256599484973104),(1178,1080981565830127687),(1179,62129319985231),(1180,1022420481855627428),(1181,13221101576),(1182,626467482318183186744703467679),(1183,1085494519158849702),(1184,43985028849681),(1185,8523224525002509566087),(1186,60480052453414),(1187,55314702657001752064344209),(1188,1031425481885761669),(1189,1076461478293684399),(1190,828762948898250902),(1191,62129319575569),(1192,131951059410985),(1193,6789226074074929946774),(1194,855784546662424726),(1195,72846082459336082153635976),(1196,846767450393575557),(1197,56631627399206),(1198,56631627538470),(1199,6494006103054195196039),(1200,1139547611097137321),(1201,1071984270167023814),(1202,9445872506202756776100),(1203,1026924081281564832),(1204,139104932864184),(1205,454896551270432809),(1206,53331616120840),(1207,1130530513351917630),(1208,71636529450430094686429320),(1209,846777897163571333),(1210,76473708702606087356154004),(1211,62128917086216),(1212,1080994217999302821),(1213,140754200223928),(1214,262474420308376188456381071364),(1215,218256749289476),(1216,72544072590566583067590822),(1217,139104060145843),(1218,1130522268155822230),(1219,62127776194608),(1220,7584178224),(1221,53198639737299335484866695),(1222,139102919516319),(1223,7932901679850289528979),(1224,118209647992979),(1225,30239858483222),(1226,3173083187703512612868),(1227,1153060606586691772),(1228,508966138433806377),(1229,391851654649405462),(1230,1085497268072390852),(1231,4161200147),(1232,9445872475962495828130),(1233,7010483411371250819207),(1234,3221561380),(1235,11073355817),(1236,14497235125),(1237,118761350144133),(1238,34155881006742070077235208),(1239,62129185759273),(1240,3691388975),(1241,626466273170921565792062587028),(1242,7584178256),(1243,1153058408301519029),(1244,62129655382095),(1245,10182836927964131688452),(1246,14093426709),(1247,1024059),(1248,16912310332),(1249,68727060865084),(1250,1026936176379338912),(1251,8389484636),(1252,68725651243067),(1253,8412679130060730056745),(1254,68727060865116),(1255,9150553421901131186296),(1256,8187682863),(1257,9150431836806961201300),(1258,22542538678277),(1259,5839044627),(1260,37480832969669508069965873),(1261,123709488029855),(1262,56630687752233),(1263,1026940575633997924),(1264,234199826416320516),(1265,9298127387684947132540),(1266,688378080897308045903734677522),(1267,1819512527466668073),(1268,6912925715),(1269,8389361709),(1270,8389361723),(1271,1139547057314660516),(1272,56631425687559),(1273,56631627227183),(1274,59380540940324),(1275,6913015887),(1276,277313379838514095941117673481),(1277,59380540940356),(1278,55531578957860),(1279,8892375605650314944687),(1280,472946293646752569844844036232),(1281,56631627014151),(1282,14430011540),(1283,140754468946029),(1284,1139547611097129129),(1285,108312969494662),(1286,6510116881),(1287,3691323399),(1288,393263),(1289,9297974246605583335548),(1290,1220630),(1291,57430728741749063760027656),(1292,981902380337037398),(1293,8523251546600273789063),(1294,14430011573),(1295,7932955736241568268447),(1296,118761685434439),(1297,7181475908),(1298,7382483003),(1299,72845418376549429549342860),(1300,855784546460033047),(1301,131957436063918),(1302,1783483733065187404),(1303,217710416633932),(1304,14429634631),(1305,1139540459775164578),(1306,55530034888709),(1307,15053020601238873030725),(1308,77380587593332081292550306),(1309,7674638256168252850309),(1310,33539064520742),(1311,310776963134562310),(1312,60480052543575),(1313,13221019656),(1314,6510207044),(1315,60480052568151),(1316,1026940575633998021),(1317,222658218958924),(1318,8412548563055132721192),(1319,123706333732904),(1320,68727664844845),(1321,103366442524835),(1322,1130504673687797908),(1323,118211594076231),(1324,118211593429015),(1325,896315842521899142),(1326,626461136084909589234153734276),(1327,70126220951332925597876358),(1328,508963389520142377),(1329,68727060881470),(1330,103366241173668),(1331,8523368657781697724548),(1332,923341288442593425),(1333,72845455265533977341075596),(1334,828761849185288354),(1335,56631627333679),(1336,68726255534157),(1337,130307430326404),(1338,12027736550504988786756),(1339,8560081976655523119113),(1340,56628540227631),(1341,463901001544548359),(1342,2150190451166623604740542028726276),(1343,4026900497),(1344,3689691126247949647876),(1345,62126568210477),(1346,68725651431484),(1347,68727664902197),(1348,131407277514886),(1349,981886983952621719),(1350,138555311210687),(1351,25993897608793307228454916),(1352,62129655570512),(1353,68727060545581),(1354,1787976885586771972),(1355,1139548160853377249),(1356,1153060609606951141),(1357,633901773896658357116762423493),(1358,117661771554950),(1359,1044961018638082117),(1360,1049447026616762533),(1361,68915560935102388437680260),(1362,7674638263316085088392),(1363,14698446996),(1364,8892375604550803300525),(1365,9187550532977523703905),(1366,1085497268072390820),(1367,1139547611097505976),(1368,1121526065091354820),(1369,6752265023136403062824),(1370,972895730301067399),(1371,9187519006128649724039),(1372,1121527164602982497),(1373,1153058409308528824),(1374,15101255828),(1375,68727060832333),(1376,47834259308599),(1377,1126026915805282482),(1378,3691397142),(1379,16980050101),(1380,42540427889221033949471310533543321750),(1381,123709555343505),(1382,1139543211976687761),(1383,7637807826662960914582),(1384,70126147164355531113824388),(1385,1067479019862401172),(1386,47832446959624),(1387,4161085457),(1388,1153058409979633880),(1389,1153058409308528856),(1390,118761685926023),(1391,16711868551),(1392,72846340682231216505757705),(1393,1040449725516734599),(1394,9335137996365948010660),(1395,140752589619359),(1396,3691421718),(1397,71335183677961894706487477),(1398,16711868437),(1399,9445872513349582520468),(1400,1139543212782297220),(1401,180241),(1402,8597029514596345782420),(1403,138003206561927),(1404,1769619),(1405,1153060609002479789),(1406,1040457421158785193),(1407,4026982448),(1408,1153060607324987597),(1409,123709555343519),(1410,5838921781),(1411,7584202769),(1412,1135039063399170237),(1413,1121523315305283753),(1414,62129789599785),(1415,68723033915428),(1416,8006774238283755307172),(1417,8892253978219376681096),(1418,1139543212245655733),(1419,11207630898),(1420,77380144848956864486310063),(1421,88859811120683203371794438),(1422,824256599484973119),(1423,120411020517526),(1424,70126220762173494038659208),(1425,1139543212245655740),(1426,1139547611097530552),(1427,8523224525002509721750),(1428,55531914371117),(1429,1139547611097522360),(1430,262474118076966323544475885574),(1431,98967322140813),(1432,391858250309730311),(1433,846777347407683732),(1434,1031424932129874068),(1435,8560320698775277699221),(1436,8389115957),(1437,10846928735012546469897),(1438,131957436039345),(1439,56630687973398),(1440,136353804124257),(1441,131951059804241),(1442,140754200363233),(1443,71335183677961894102401192),(1444,596758434119240263244606505128),(1445,43981874462725),(1446,88859848225856477404135430),(1447,1040457421293019305),(1448,563012082607079492),(1449,101167217918116),(1450,136901480063140),(1451,99516138307731),(1452,1153054010859167904),(1453,9445872513896787853474),(1454,1139542659805069424),(1455,1080924390957080656),(1456,563017029805056045),(1457,8560068465856640852101),(1458,563000534513369133),(1459,62127776063527),(1460,15101255876),(1461,950360688592978068),(1462,8188182583),(1463,130298906689572),(1464,68727664771117),(1465,1121523316178034872),(1466,9335097462319832539309),(1467,1564732),(1468,59928753053766),(1469,7583809577),(1470,4095641094161963606038),(1471,1122324),(1472,32039855021076143770533906),(1473,6510313489),(1474,591805464999363113123472277638),(1475,8560329705974331129990),(1476,70126220951341721758015622),(1477,1121523865061089449),(1478,8301750990182512992398),(1479,60477300727830),(1480,139104932921569),(1481,16845930644),(1482,103907406004260),(1483,62870599741582824055120008),(1484,3911101598579340722220),(1485,1013429776952729733),(1486,15235317908),(1487,1121522215793647785),(1488,30829305680793252013326340),(1489,2089330841746017833618149363326980),(1490,1121523315305275561),(1491,71939646596753318401589398),(1492,1071983720276615337),(1493,8412679160296561352741),(1494,1134986279256858705),(1495,463909798443147286),(1496,262460819745340580137078677510),(1497,1139547610023649464),(1498,62129789739056),(1499,1008926177124515936),(1500,32039854985043494433767428),(1501,262470492369526738817648836612),(1502,8560118009301034123397),(1503,140754468831411),(1504,130303739035796),(1505,140754468757692),(1506,3911142140323983638604),(1507,7584186447),(1508,8389484597),(1509,846777347407683748),(1510,8560329705974398263431),(1511,1783483733065261132),(1512,13503521126143398363185),(1513,115461875736709),(1514,55528894341140),(1515,7584178217),(1516,47832917008437),(1517,47833453936695),(1518,1071983720075411495),(1519,117661570228361),(1520,454892702644117512),(1521,441397847553171511),(1522,508967237945319486),(1523,71939609680763667063554182),(1524,8560329705973257527431),(1525,26391030702085),(1526,136904634458318),(1527,37783101318059662709833774),(1528,7181320242),(1529,118478493701241618152095750),(1530,29140078329876),(1531,56630687957060),(1532,490917101146767368),(1533,59847953106111429574983815),(1534,104465954168995),(1535,1071984270166507591),(1536,1842001388075270148),(1537,9482765963555997745204),(1538,9445872508951535845545),(1539,9482765964655509372982),(1540,391851654179504150),(1541,981897982156111924),(1542,7010591510957722427527),(1543,87970863480893),(1544,8388993063),(1545,828762947890700311),(1546,62129319895102),(1547,981897982156128310),(1548,626472621691947233152580444308),(1549,8892371075658985758865),(1550,76472859945201565226680336),(1551,15101255813),(1552,60480052453398),(1553,62129319895062),(1554,1135026966690889852),(1555,238717171281231877),(1556,855784546461073428),(1557,55528894365737),(1558,1035947774888738918),(1559,1085493419445690537),(1560,139100570427539),(1561,10773132750418941878293),(1562,981897982156013608),(1563,88859848212345678522023959),(1564,67623992074276),(1565,247606748421128088847904817158),(1566,1819512527668027438),(1567,68915523942520203527618660),(1568,56631627382820),(1569,8389115963),(1570,563012082606833700),(1571,53199193144132843315757192),(1572,69217755492009345446109236),(1573,1085469776657326242),(1574,783720904035393691),(1575,76470978287234057459892369),(1576,1031427681043259561),(1577,860288145685758111),(1578,59848285192545700758487175),(1579,75264155698198201958285447),(1580,9445872504003733766317),(1581,55528894382125),(1582,1040432131384615062),(1583,7583809583),(1584,7583752239),(1585,130298906689604),(1586,8264965591174996852832),(1587,1035951066040688711),(1588,6678523091085048430740),(1589,9298276037813698429088),(1590,67077793103919),(1591,47834259292167),(1592,76471605571119701302722719),(1593,6789226074075533926550),(1594,51132458631176),(1595,8855477612800871088297),(1596,490925348289396781),(1597,1819522976518586421),(1598,1819522976317259820),(1599,110621214004751793209720892),(1600,1139543211977072800),(1601,8187772975),(1602,62129655119919),(1603,4868352778878434153512696338964630),(1604,9187518997881305768086),(1605,100616656707691),(1606,9150409306713055330424),(1607,75264155684703894810968198),(1608,72544109506583723806933158),(1609,1824005679384510468),(1610,98967321214996),(1611,574468863360720706075104714918),(1612,626467483609437222865138532372),(1613,9335174024612942373033),(1614,9335097462319832473769),(1615,136349106503689),(1616,8892375605650314879142),(1617,1139548160853319905),(1618,9335137994716478775460),(1619,1153060608197116066),(1620,9187564039927108141225),(1621,1044962122310926447),(1622,8560329705971109543998),(1623,67077793480751),(1624,2474733776924278264267302577971206),(1625,102266125434927),(1626,6936804533563708219540),(1627,828761848916811924),(1628,122412004034924345624248324),(1629,8264956578477043122272),(1630,6715430076285440786486),(1631,616564265785070718620582330505),(1632,123157516836918),(1633,842272648067317908),(1634,136354542657656),(1635,596757225156504618829234905250),(1636,7584186415),(1637,5838635015),(1638,1044962114592628775),(1639,75264155630643656852258966),(1640,75264155684703895750516887),(1641,37783101304548863827869749),(1642,60150848751903525773131908),(1643,9297983259302731743356),(1644,9298240007364928602260),(1645,1121522215793655977),(1646,74962293160180313788874872),(1647,7583793169),(1648,8523220018653901873302),(1649,594281042772498319145079922838),(1650,5192893617573409751571212092702857),(1651,1153058409173934249),(1652,986376289995882636),(1653,1044936280432255139),(1654,9335183032362221281449),(1655,626473226892744838157574832248),(1656,837766848812695697),(1657,7583793197),(1658,633901773527669397807661580436),(1659,4888635188480499354405059534512278),(1660,53331011706888),(1661,47834125074439),(1662,7584145425),(1663,1139536611148849264),(1664,77380439942792452984569952),(1665,117661570228367),(1666,72241841050081336164081814),(1667,616566683931880379303698219143),(1668,8855482117502895767718),(1669,594283459037677016870997336200),(1670,76473782543651418662207660),(1671,855771350710730775),(1672,1153060609002422434),(1673,633901773564580931691416576162),(1674,42540427889221033949610934218163241119),(1675,42041724001886446529652969362645336223),(1676,5192893616968946859784893688610984),(1677,810742502202318983),(1678,71335183677961894102442152),(1679,139104060399804),(1680,626473528865958842727098843298),(1681,55314702657001752064344206),(1682,42540427911504256962039215207054852255),(1683,122105418752059091603234853),(1684,8523224525002106986646),(1685,32038784961280735921094660),(1686,52894415723250505335914540),(1687,633901773380113489854272471208),(1688,2751643655),(1689,9445872513900076630225),(1690,2515298598551167508531403343364137),(1691,9445872489157440684194),(1692,108307734142983),(1693,8707894651363545030829),(1694,1819516378978697269),(1695,270245118056177705),(1696,47832447131668),(1697,123709488234655),(1698,55617340012339222545711263),(1699,626467786025373107750727598239),(1700,163857),(1701,1130507972356915350),(1702,508967235126427693),(1703,279807698249636933112437243945),(1704,2751643665),(1705,1153045213557809297),(1706,140752589553823),(1707,508967237945114662),(1708,1139547611097522392),(1709,1842034377115516977),(1710,9334881263145949929620),(1711,8818584116408188526726),(1712,8043708269821393158276),(1713,72544367761002404471300265),(1714,10133889077),(1715,6936791013417231507478),(1716,29139474219027),(1717,5192923329041010067399989592326160),(1718,32040260732335680246677510),(1719,222108462841900),(1720,92365487005736),(1721,9335133492759004840032),(1722,9335097461762962522208),(1723,9335097428777613656104),(1724,76473450461726246408978600),(1725,1013428677307007121),(1726,118760410488965),(1727,1044961022799708293),(1728,103364831617157),(1729,14905446626656480796713),(1730,7637807818416556523665),(1731,1139536614974398628),(1732,8523233532201361793186),(1733,1819516378978623532),(1734,594283460734921590689112555656),(1735,123157382619188),(1736,279806489139228277807650078726),(1737,42540427909028376883301804427674116246),(1738,633901773195614498630279299159),(1739,42041541457718994101585850994229690501),(1740,62129789829197),(1741,14094540933),(1742,614086268315184976775888380024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696055,get4 s2696055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e543ffc805128d 0x1cfc4758d97105b 0x205c3ef4d9782b6 0x2e2407285c9098a) (w 0x28c0818c8d02b2 0x11746cb40a39936 0x189c3ec8cdf0de6 0x234428647df9936)) (q (w 0x12b41e18b970b16 0x131430a803d0ad2 0x2d8c03e85c90b9e 0x1f7c0818c8d1712) (w 0x28c66f86f302b6 0x189c3ec81bf08ba 0xca43ef40a39936 0x2e5c42f45698146))) (q (q (w 0x1f42e7803d095a 0x15a40818c8d1712 0xca466f86f302b6 0x1f6439f845d0146) (w 0x32ca051cc9b0c4e 0x4fc61e8121011e 0x74072863f0272 0x35243ff86f28ad3)) (q (w 0x3cc2b487950e7e 0x56439f87d101de 0x352a2b4cc9b11d6 0x4fc30a808f18a6) (w 0x44a3efc0e5102e 0x1f7c41645698ad2 0x326c39f81bf11d6 0x1bcc0ad85150c4e)))) (q (q (q (w 0x189c3ec856919be 0xe45c945699936 0x39440b813f0c2a 0x15a4646803982b2) (w 0x15a664d85150c4e 0x337c37983471b39 0x189c3ec85690652 0x3940a247df9936)) (q (w 0x1f7c646807d105b 0x15a41948cdf0de6 0x189c3ec876f0146 0x326c6ca87111936) (w 0x1e0c28d8b908147 0x28e40a8c990146 0x344c5e180131711 0x29da3efc45d0ad3))) (q (q (w 0x29de1b7811904c6 0x29da5b1c72b1ad5 0x6fc53bc2bf02e2 0x1f7e3ef83291b1e) (w 0x244c12e88a51a95 0x184c5e185090f16 0xca453b4c99837e 0x32660df8c991937)) (q (w 0x363a659c2730429 0x14223efc7df1932 0x17242f58d4b115e 0x22be67b855f0c2a) (w 0x1c1439581bf114a 0x363c0df8c9b093a 0x326e03e81449933 0x35ae262819511bd))))) (q (q (q (q (w 0x1f7c2eb8c990c61 0x244a3efc8150146 0x14243c5825d0ad2 0x6fc3098bc31a96) (w 0x18542e48c868ad3 0x98c0fd819f046e 0x338c1a5803906da 0x32660ac81bf05f6)) (q (w 0x1e2c0b884031b19 0xa4c2e887e9057a 0x19464c8d8d837e 0x164424983e29933) (w 0x1284012801f0b26 0x1a9c31f86211732 0xaf46c5826b0b7e 0x32640b8870f0e16))) (q (q (w 0xd2c1b6826303f6 0x15a43138d8d05f6 0x29dc19483310656 0x3ac07780f300ca) (w 0x17fc22e81130232 0x2e6200fc1bf094e 0x31b426a84d107be 0xf8e2df85c30562)) (q (w 0x332425184a1082d 0x212c40186390ce2 0x3bc5ea832b07c6 0x36441b3441781e6) (w 0x1bb420bc0f3082e 0x1e2a249c6e90de2 0x2c822b4c37706e6 0x15a41768c53031a)))) (q (q (q (w 0x2ea2176c10301fa 0x189c69245939ac6 0x4bc22c4a778e36 0x97c440814b07d2) (w 0x174c3f48bbf0f16 0x217c6298ce10ba2 0x364c0df8159068e 0x201436f4c998e36)) (q (w 0x314c01c88650daa 0x6fc17d8ce30696 0x338e475876d0e36 0x338c6b1c5d1190d) (w 0x358c3244ce382b2 0x564671860d068e 0x29dc4528c990e36 0x7c37e801f08ba))) (q (q (w 0xaf414b83e2803f 0x7c40a43e3857e 0x34dc1c5401f8fbe 0x2d6c2e58453007a) (w 0x183617d8ce106b6 0x17342e988f3177d 0x183424e872a8c93 0x22942eb86310c92)) (q (w 0x28dc1d9460d837e 0x118c23f849b1006 0x46420d887500e2 0x1c2c38787070226) (w 0x117423d860d0e0a 0x280409d460d8bae 0x7cc0fa885f0116 0xbec17b8ce118a6)))))) (q (q (q (q (q (w 0xe8c00a4649837e 0x184c69b85f712de 0x13f403147df90be 0x113409d85d50292) (w 0x56430a8817047a 0xe8c0488014889b 0x17dc305896f047e 0x18fc21b80ca89fb)) (q (w 0x30f4229811b0562 0x33241c5813b1ada 0x113429f8567047a 0x8c3ef84fd0c2a) (w 0x124c02183e3022a 0x1bc4374801b0dda 0x23ac42f86490072 0xd6c670851502b2))) (q (q (w 0xbdc0fa81f303de 0xd2c6a48c53043a 0x46e28c81bf05f6 0x45425680b90925) (w 0x4ec03284530292 0x159c11e81f70716 0xd2c1728c530462 0x251a0a4c1590ba6)) (q (w 0x7be0ac84ad12e2 0x28402d82591301 0x7d40f781530036 0x11740a482f903e6) (w 0xaa42e88519037e 0x1454539845302b2 0x184c01c8d490ba6 0xaf419481710c2a)))) (q (q (q (w 0x46c14985cd0576 0x44a08dc5150a32 0xbec1a58149882e 0x5b439b873d0e5e) (w 0x145428c81bf0236 0x324a08dc815114a 0x7be425811301de 0x8540f782931851)) (q (w 0x1c1c5ea81490696 0x6fc08d870b0e1e 0x46e40a85150a32 0x1c6c01c87ff0da9) (w 0x2ca0a4c8eb02b6 0x2640a581f50262 0x217c1ae882704fe 0x1c6c28a85190292))) (q (q (w 0x194416413182b6 0x40c07e81150daa 0xdba098c13101d6 0x1b7a0a4c3691966) (w 0x46c37e8d490262 0x145428c860d102a 0x7e051801f102a 0x12841e085431b31)) (q (w 0x212c1bf881a8147 0x15e4051411b8306 0xa640bf864302be 0xe2a098c2bb057e) (w 0x105c60e414b87ca 0x1b8431f815b042a 0x1bfc3be8d490236 0x7be5ea80f301de))))) (q (q (q (q (w 0x1de20f9c02509a9 0x37c36641ef83de 0x5241008c3c83eb 0x7de31f81499b16) (w 0x3bc3be811900e2 0x1c943c0811301e6 0x33043ae811303de 0x2fea00fc815003e)) (q (w 0xa5c15d41ef80f6 0x3dc6588ad48463 0x1fbc5ed839505c6 0x2ffc5ed423d81ea) (w 0x1c3407a8b8f0ade 0x113628c83e381ea 0x2c141a9823d0eda 0x8f600f81cf09da))) (q (q (w 0x1d12249c0df0da9 0x7c11e8b051a82 0x8f606f8812803f 0xdba27ecc911209) (w 0x159e19882bf043e 0xc12306c3311071 0x34142c546498a36 0x136415b83688e1b)) (q (w 0x13661bc86170a7e 0xff421a8b9b0715 0xca41b447df87ca 0x172c22c84d91027) (w 0x204c30944d981aa 0x19dc05144d989b2 0x11641bc80a39446 0x2e6240ac4a30b96)))) (q (q (q (w 0xf9c25c81590e16 0x2054307878d07aa 0x13641aa861f069e 0x33ea40ac4c901aa) (w 0x85432a863f06f6 0x102c1208369069e 0x22dc25c832916ba 0x20543e6870f02b2)) (q (w 0x35c06c80d518b6 0x205626484a30942 0x206e0b581bb1a21 0x20b62e485eb1959) (w 0x16840fd8bdf0a19 0x146425c8c810b52 0x4c62587348b43 0x11642c088d11492))) (q (q (w 0x17e42fb85090a16 0x16a628c85c90b96 0x86c0fd858319c9 0x56437c8a391896) (w 0xae40b885a1067e 0x184c30783290476 0x205428c881b0b52 0x168626480d508ba)) (q (w 0x16452483ff0a1d 0x12e41a383e50fbe 0x29fc0514735916e 0x5640ae870f0dae) (w 0x132425183550e6a 0x116426c861f06f2 0x17242e585f90bee 0x9c41b740a381aa))))))) (q (q (q (q (q (q (w 0x5640ae870b0dae 0xf5425c84d906aa 0x1324051878d1a66 0x16a45b7860e8147) (w 0xacc15a80a31036 0x11742d085c3052e 0x1162051c4c901aa 0x17242e585f70e6a)) (q (w 0x12e445b8d33067e 0xace383815904e3 0xff426cc01511a1 0x116402c83830a16) (w 0x13142e585f90bee 0x17c64345a18a2a 0x14542628b4f1712 0x1cd63c0870f0b53))) (q (q (w 0x16439a8cab0b2d 0x184c307853f067e 0x316425c840b0b42 0x136219fc515098a) (w 0xe0c28585090806 0x17e42fb845900b2 0x136628a84c50b96 0x5741b786b70e1d)) (q (w 0x1364309832902b2 0x131428a8c59067e 0x349438342b38566 0x1c9419fc7790e5e) (w 0x35422e82b30a32 0x28e00f80a3003e 0xace22e847b0f1d 0x33dc2db81031539)))) (q (q (q (w 0x34441a382810b06 0x6fc28c8d131472 0x364c0968ac88b43 0x31dc2c98c6504be) (w 0xacc28a8d6b1752 0x1ddc39587050b42 0x7c06a845d0146 0xdbc4a886fa8147)) (q (w 0xca425c815902ba 0x1bea096c6131a66 0x22dc29f815910e2 0x24f437d42b38c2e) (w 0xca43a487470e2e 0x56467a42b38566 0x1de43978707125a 0x173422c83790566))) (q (q (w 0x1b5a096c12d0b96 0x57437d870f1252 0x24b465342b382b2 0x14ec35bc7170e8e) (w 0x1c9429d86fa8e4b 0xde415984b90816 0xace2e585cd08b2 0x19c42cb824116b9)) (q (w 0x5cc2e385f50c32 0xe0458d83bd056a 0x18e434286650986 0xe5431986370c7e) (w 0x1adc392889700f2 0x36427685d3086e 0x1d1a261c4c901ae 0x1c9429d816d1a2a))))) (q (q (q (q (w 0x130c22c837909b6 0x183c29f861308ba 0x12e420580d50566 0x187c2cc44c382b2) (w 0x1c3c13b83670c33 0xca429f84c30df6 0x35415986130c1e 0x2b32096c0d5025a)) (q (w 0x292422c42b382b6 0x1d1a261c5cb0bee 0x1e2235bc7171a2e 0xcfc35b872582f2) (w 0x183c194853f0b4e 0x320425c84c30c26 0x2b3219fc15916b2 0x9d40ef44c382ba))) (q (q (w 0x1cd60bc86b780f2 0xcfc37d87070dae 0x117409684c31af2 0x4b6185801f01aa) (w 0xf4c00a801906e1 0x116219fc3890706 0x292400c84c386ea 0x1e261e98015001e)) (q (w 0x2f9a3c6c1c31a21 0x34a464085d10206 0x70c1048159125a 0x319441747df8b06) (w 0x11543c783ad0342 0x1ec413b847b11ee 0x36403381f6902b 0x35440a406781ae)))) (q (q (q (w 0x226469448158e9a 0x34445b1820900e6 0x1d343958705102a 0x28c185812d0eee) (w 0x28e24e801f08ba 0x1e32096c157116d 0x2e743c5478d82d6 0xeec1dc8379071a)) (q (w 0xedc1bc8b9c902b 0x190c02183951712 0x117440a84150782 0x36407981f6902b) (w 0xdec5dd481b81ae 0x18fa45bc3bb0772 0x23ce0a4811700d2 0x24430a838b1725))) (q (q (w 0x24c401c8817027e 0x165a048c15910be 0x14c43dc8a230762 0x1a431f81490a5e) (w 0x1ee415a884e9253 0x45c230881b17e2 0x24f606b80d91252 0x40c07e81450d7d)) (q (w 0x19403a86f1128e 0x9640a941458e7a 0x25be08b80eb1366 0x244104835d028a) (w 0x6fc06a893d0e7a 0x51622e81590b52 0x36440d8929022d 0x24f6385892981ae)))))) (q (q (q (q (q (w 0x20540fbc06903ed 0x36406a893d0a2a 0xbe240ac70b01ae 0x2054387493d80be) (w 0x5160a284a10946 0x205606b80d911e5 0x5143be87811036 0x51600f80a30c62)) (q (w 0xd541a7861f1a9d 0x77c15b817306ce 0x142a479c27700ce 0x17443f481031abe) (w 0x25c60e1892d12a6 0x2840e3810300c5 0xcfc1b880810746 0x8f422c808f0116))) (q (q (w 0x24c42e585f7027e 0xdc2031c6f710be 0x40c22c80818712 0x24b44a985d30552) (w 0xadc1b3406380c6 0x9dc033834b03be 0x23e39b871717fa 0x18c29589710121)) (q (w 0x23c39e406382b2 0x1c3c38588f2811f 0x117404780630df6 0xc2c00f863101aa) (w 0x2e641ef8598811f 0x85431f806b0c3e 0x5cc1b38355069e 0x9dc03381df056e)))) (q (q (q (w 0x23c3be87810e8e 0x28c00f80d701b2 0x40c4574067828a 0x173c6508b8910be) (w 0x6fc28c847b08aa 0x22bc1a38cf680d7 0x1aa047c1bf0a32 0x2c6a035c72b08ba)) (q (w 0x1bdc33287a902f2 0x10dc637892d0c6e 0x11541bc85cb0ba6 0x117423d807908b6) (w 0xc2c3a6872b09da 0x189c603870500d6 0x36406a80670b1e 0x1274051801f01ae))) (q (q (w 0x1ae31b8bf280cf 0x9c2051c6850701 0x51622e81590b52 0x514031c30b00c5) (w 0x1c6c00f80d508ba 0x51603386fd0eba 0x34442d0830b0fbd 0x1d7438d845d028a)) (q (w 0x19c6c780670dfa 0x9c60798d30828b 0x10ac0918a4908b5 0x2e5c0a884ad084a) (w 0x19403a86df0132 0x2441ae896f02b2 0x1c6c0df81590b52 0x18c37e845d01aa))))) (q (q (q (q (w 0x7c06a845d0c62 0x19c37e875d0e36 0x12746014063828a 0x19c0a280630b1e) (w 0x19e220848880c7 0x33746aa40918bee 0xac01484d2828b 0xa6c5d0876511ae)) (q (w 0x31b425085150b86 0xe5416f82e301ee 0x13b45ed83e30946 0x73c07a83530fde) (w 0x2fac0d3800682a3 0x1d1413b82e301ee 0xd4c07a876d02a2 0x69e1a9844c82a3))) (q (q (w 0x1e436481750cd9 0xa6c0d187650afe 0xb8c5c784a30a22 0x69c3a283e305be) (w 0x1da41a981510b1e 0x3d400f84ed160a 0xd4176406380c6 0x323c2e88b9d05e6)) (q (w 0x6fc3828c650206 0x1ddc3958c890602 0x127428d8b9108ba 0x546031801f01aa) (w 0x189423c8adb0f1d 0x134e2ba81de834f 0xb143d6881b003d 0x3540d387b10e9a)))) (q (q (q (w 0x14ae0a88063003e 0x2e74307837918c5 0x8244ff8d21097e 0x1cac3948d111aea) (w 0x188c28b8479060a 0x3542958d591656 0x54400f80630bae 0x8f465c4151893a)) (q (w 0x1eb41948c3d1b02 0x2c140a8452b82ae 0x11e46ac81a682a3 0x7c06a8d8f034f) (w 0x279a00fc15100c6 0x18e1b78369069e 0x134a0a8c0f50dfd 0x24922bac07904ee))) (q (q (w 0x10542ce859b0a96 0x313a137c69904de 0x9ec36e45a182ae 0x25443ab45a984ee) (w 0x24043c846c98b52 0x1f7e04b80b48f23 0x1fbe1f283ff0029 0x183c3d4853f0e49)) (q (w 0x26f43a448af9532 0x5e426848f38e46 0x1d2446782be924b 0x236e33b88da919f) (w 0x11524b7c38b08a5 0x110422949718882 0xa540d482e09303 0x279e2888b489367)))))))) (q (q (q (q (q (q (q (w 0x10743754a018aae 0x28de07a89b29447 0x352c1498b950c25 0x17dc19f4a3985f6) (w 0x2a62524ca99180a 0x2ac42c0833f0bee 0x22ba53bc5571572 0x21c2457c8f30b96)) (q (w 0x172c29f845906f2 0x21c619486130c2e 0x22be39180d5115e 0x2a5a54ecccb02bd) (w 0x25ac2e585c316de 0x354438817911e6 0x226c44b48718e46 0x149c3b387ed148e))) (q (q (w 0x114a293c7650e8a 0x3540f0489b8b96 0x1fec22c41e188b2 0x6a44ae47fb89d2) (w 0x5ec1bf84d49593 0x312c58c821a89ab 0x155c2e485f9193a 0x46c54e4acd8a3e)) (q (w 0x1e2254ec2bf02fe 0x2c6637187f50aba 0x29224b7c03d12dd 0x3d46044a49959a) (w 0x2b3258dc1a9159b 0x24d622e81a9126a 0x161c0e283a30a1d 0x1ca42e48aea959b)))) (q (q (q (w 0x155c54c8aaf101a 0x172c4b74aeb8a3a 0x184c539889a9693 0xb240748b5b8c2e) (w 0x2d8e21184b296bb 0x169c2594b199632 0x169c09986168b4f 0x2c622d3c4b71632)) (q (w 0x169c2f04b1988f2 0x25444d245a788f2 0x2dbe06a811892a3 0x2c663a780791632) (w 0x2e566998b011691 0x2bba5ddc51d1721 0x136c44d4aef88f2 0xdd226dc6170c26))) (q (q (w 0x136c5c84bbf87a6 0x2ca42a944db88f2 0x1cc44b589f506f6 0x4525f3c4c102f2) (w 0x3d408b4bf381aa 0x268657d89a097ff 0x1d323e2c1a90f89 0x30045f34afb9ae2)) (q (w 0x1d325f3c4a10782 0x1ea2457c49d115e 0x1d8a457c8af093a 0x9941b64c018e76) (w 0x22bc24e8c0084cb 0x9961aa8264915f 0xb364b282cd08b1 0x228a141c2830435))))) (q (q (q (q (w 0x300e1bc89658726 0x28043d58c0583c2 0x172c24e874d055e 0x127460088af1532) (w 0x1ddc63282fa9403 0x2032603c34b06a6 0xafa457c8af1402 0x226c3094a0181aa)) (q (w 0x294e529871a9137 0x247c29f85291a5d 0x281a604c5d709da 0x1c9647987250b96) (w 0x1ea400f8c090f55 0x1cec1a387630e4a 0x22bc3d882770652 0x1eaa392c49d0e9a))) (q (q (w 0x9dc29f891f003e 0x1274157874d0f62 0x1cec30b8763115e 0xd32392c725093a) (w 0x22be1b7836904e6 0x200a40bc8170c29 0x1bc1d448f380de 0x15cc1cc87f8940f)) (q (w 0x15ce5eb87cc8733 0x14a24bac0e712e9 0x5c427484eb098a 0x16740ef83790a7e) (w 0x1de13c80771282 0xdd24a0c6330d09 0x291c3e14c09802a 0x14c45af4c1d8a62)))) (q (q (q (w 0x941c04b5f8a5e 0x4fa614c3b90766 0xf8424a4085810a 0x35c3214c4b8b2e) (w 0x312c2554c4f81b2 0x170422f84f49897 0xea40c181f298df 0x321e6298c0c83e7)) (q (w 0x357261fcc0d187d 0xbf40db81bd0ca6 0x1f143b146539152 0x1eac3a687770f52) (w 0x2b243b247c58f5a 0x2b263a2875d0ece 0x1de2648cb050e8d 0x324443887b7146e))) (q (q (w 0x12743e286271592 0x1d344ee87768f8b 0x1cea51bc49d0f56 0x1f1451b8ac98c4e) (w 0x3246640833e8f8b 0x185c649c329106d 0x1d7264cc5570c4e 0x32643a3877b180a)) (q (w 0x155c54b85cb0c4e 0x1dea602ca370f8a 0xde441b874712ca 0xca42e58c05059a) (w 0x28dc3138617152e 0x2f9a166c7c50aae 0x23bc3d6837f0946 0x1cc40bc89f507be)))))) (q (q (q (q (q (w 0x1f1624e858f0bfe 0x10841c08275184d 0x19f434c86a10d0e 0x12841db83b907ae) (w 0xe4c03c84218946 0x1f143d6858f0d43 0x1f1624e874d0ec6 0xde451bc0e708b5)) (q (w 0x11ec03c83b717cf 0x1d342eb845d0726 0x12743d587c5093a 0xca430f83688f8b) (w 0x1bea602c74f148e 0x157c2e682f318a6 0x68460286170c26 0x1c5c3a8874f12ba))) (q (q (w 0xb342eb830b0c4e 0x1ee43504c058f8a 0x189c2c7849d10e2 0xd9c1a7897c8d43) (w 0x5d4451826306fe 0x149c03c89e912b6 0x1a843b487ed0eca 0x1f1460286270bae)) (q (w 0x21c43db41758652 0x3512613c6270ece 0x149c37e821b049e 0x17342fc86a10e36) (w 0x5d430b86130abe 0xc2c3138c05184e 0x5d63e282cd0bae 0x320403a815b0db9)))) (q (q (q (w 0x7841bc833f076e 0x1d443a286fb0726 0x328c2fb85cb0c4e 0x93e69d87fa83c3) (w 0x1c24166c1591901 0x784127833f1806 0x328c2e485cb0bee 0x1f140ba85571646)) (q (w 0xdfc1fb86a482eb 0xf5c26088ef183a 0x189c39d817483c3 0x18c439241758f8a) (w 0x1d3a127c5d702ea 0x149e0ba875703ce 0xe020f0c1e10f79 0xb4321868b03ce))) (q (q (w 0x9dc0ee81df0356 0x259444b83d703c2 0x149c1c9807913d2 0x10843b641e182ea) (w 0x200c34544218726 0x166c1ed867c8a4f 0x6c41398665123e 0xd3c1aa83531762)) (q (w 0x12842dd804b0fd6 0x15c452088f909f6 0xe4c3a987570946 0x6ac0168a808d43) (w 0x225c47b81df082a 0xe4c4f4807912ca 0x254408189468e4b 0x8d401b817106ea))))) (q (q (q (q (w 0x8f409f89d308b2 0x10841a280e702b2 0x1e0403c896506f2 0x12742eb873d0e1e) (w 0x1a844ee85730992 0x108413b87248843 0x5d40f084c90d42 0x39c60c41e1849e)) (q (w 0x77c38481790ece 0x9dc2eb87b700f2 0x93c0f087510f8e 0x2a7c29d424f82ea) (w 0xd545cc44218eaa 0x5cc1b6834f0ae7 0x1d4413b87c30ece 0x5c4210841513de))) (q (q (w 0x9dc127807903be 0x14a40f087510f8e 0xbea0bac1750bae 0x187c52341e18206) (w 0x199414c8636849f 0x1ebc30e81b10b8e 0xecc1ed85528843 0x87c48f452993f6)) (q (w 0x235c139891e8c3b 0x243c250839b1762 0xd3c2b8891d0732 0x2ebc5ed46a186aa) (w 0x1f1607a83530e4b 0x10845d880d917a9 0x243c3fc8c6f0736 0xd541a784c10c3e)))) (q (q (q (w 0x209c0708d5c8fd7 0x22a46068c650da6 0x16b461b47fb85fa 0xf421b8b3f1406) (w 0x16b61c984c1003a 0xbec294821d18a5 0x115422d85d306f2 0x46c29586e68a53)) (q (w 0x14a406a8d49153a 0x12840d085ad18ca 0x291c4ae857d0af6 0x117423d839313d2) (w 0x1c1439587ad0bae 0x73c2ff87c50eee 0x1fea294c49d0b1e 0x1d8a295c72b18e2))) (q (q (w 0x1f143bb852b0a52 0x14a624e87a90e0a 0x1d46a48ba3022d 0x171c23081128b5b) (w 0x1e5c2f582b1056e 0x27cc194832b0c26 0x1284260836d06d2 0x93e12786270946)) (q (w 0xeda230c0711469 0x1d46a485ad0056 0x25742be82b30dbe 0x130437e87ed148e) (w 0x73c12786270e76 0x93e0ba85290f8a 0x2d640488c8113bd 0x189c127870702b2))))))) (q (q (q (q (q (q (w 0x16ba127c1750a52 0x1faa294c39313d2 0x10822d6c7c50f9a 0x213c1cd818308be) (w 0x15c4350891d121e 0x108626087c50b5a 0x16b621d80ef0195 0xe6c4ad8047022d)) (q (w 0x15f452345af81e6 0xac408e85ac8d43 0x1e5c32c863f056e 0xdb41b4832b187a) (w 0x16bc3e684c103e6 0x108425084a30d42 0x1db20f9c1e7039e 0x79c158c7811052))) (q (q (w 0x25120f9c7c503e6 0x1ee41b782731762 0xd3c3de85710f8a 0x10860e7832906aa) (w 0xafc08c802302bd 0x14fc48f836304e6 0xd5440b861501aa 0x1aec0de81031a96)) (q (w 0x1ee42108039047a 0x5643e287790f7a 0x93c0f987a90e0e 0x10861a5849d02ea) (w 0xe6e079839b11f1 0x15c41cd842117c9 0x93c0ba81f30f7a 0x31c461f82f88843)))) (q (q (q (w 0x1d9452688a90ca6 0x1cbc38387790842 0x73c12787c503e6 0x292465141f382ea) (w 0x93e313858f19fe 0x9cc33e854b123d 0x12c0d88bb10cca 0xe4c25188f909f6)) (q (w 0xd541a785710942 0x10862b88a410a66 0x29040f684bf1949 0x209c130856f074e) (w 0x351c140835d013e 0x7b60de845d0a3e 0x1ec41d3c4211829 0xeb43698c6503da))) (q (q (w 0x175c22e847b15f2 0x12743bb872b039e 0x7b624e87c50e0a 0x1086382852b0eed) (w 0x1bc2101c2970405 0x2ec41988a7f128e 0xe6c27d80eb0406 0x1f344f4839311f2)) (q (w 0x90410487810e7a 0x30ec1988bb08a57 0x26f41db454b8406 0x13e42a58069022a) (w 0x171421b85c10afa 0x2c1459f88f90c3e 0x352a2a5c9e90726 0x68437b86210696))))) (q (q (q (q (w 0x290427d852b0b76 0x1e0439e83930992 0x3640be8bf48a57 0xe4c27c85291762) (w 0xdf403883b682fb 0xcc461e89150c7e 0x187c0be85c31876 0x80c250852b0afa)) (q (w 0x5642a580eb01e6 0x27a41d387cd0e1e 0x5f658284c90726 0x9cc1988c79123d) (w 0x9ac38a8cc88407 0x73c0be452b8402 0x5d40f981ed049e 0x1f141d382b082fb))) (q (q (w 0x7b412781cf02fa 0x1e220bec17503e6 0x189c06a809116b2 0x2e5a0f6c1591902) (w 0x4543758065085e 0x1ccc68881ed1a92 0x30b20f6c62702b2 0x352c54b855d0122)) (q (w 0x6dc1ae81ed01d6 0x1ccc3138d111902 0x24a43e341ed82b2 0x2c143bd87c303da) (w 0x5d424e87ab0e12 0x1a409841f382fa 0x128c0f9811b022a 0x1dec3e181ed0f8e)))) (q (q (q (w 0x12743d58709160a 0x4c60be87b702ea 0x7cc6a487ff0dd5 0xe411e86d10206) (w 0x56439981310652 0x1c24582877b03da 0x5f40ba849d0f56 0x2f5408d888c8073)) (q (w 0x3cc077881b082e 0x1f0c0f687c70072 0x1edc3848b050ef6 0x5f40ba849d0f56) (w 0x205c2e589c48073 0xd14073811b82b2 0x321c36841319592 0x35745e580e10316))) (q (q (w 0x22a417e8c73068a 0x1ccc07580f50ef6 0xe4098876683db 0x12740be87ab0e12) (w 0x1f1c3e188148073 0x10942c44131849e 0x26413f8b9704c2 0x1b420f9c1b706ba)) (q (w 0xac66c0821b100a 0x1bdc42f85f9047a 0x454375806503e6 0x93c39981311a92) (w 0x8244a3413182b2 0xac20f9c1590e66 0x7cc37b885f0bf2 0x206c4758d490dd6)))))) (q (q (q (q (q (w 0x1ccc3e1813101d6 0x1dec0ac824f0f8e 0x12743d58175160a 0x4c60be87090072) (w 0xd140738d670ef5 0x1d9c0c981ed1052 0x5d401c87090262 0x4c600f803982fa)) (q (w 0x55c0b886b70dcd 0x7c382897513de 0x127401c85d70e9a 0xd4c226863082eb) (w 0x4c4414873b0eee 0x5d424e80390bae 0x5f61a983e282eb 0x7b630a897905a9))) (q (q (w 0x7ce0988ac902e9 0xac637d8ab319c1 0x2f405c80511179 0x1cec257897480a3) (w 0xe9e0ba81310bae 0x7b60f683e90c29 0x116c2e585d3068a 0x7cc1d3813108aa)) (q (w 0x7821d3c13101ce 0x5a44f741e1838e 0x85c10989a0882f 0x5bc5c4871e889b) (w 0x9cc2bf44af8026 0x19ac57f866d0d9e 0x2bd40d983290cca 0xa4c14d85310496)))) (q (q (q (w 0xb7c5c784a3009e 0x5f41a98bdb05c6 0x4c401c84ed01ea 0x1bfa2a5c3a7039e) (w 0x152c1a28b330236 0x7cc1d3813102ea 0x185208dc13101ce 0x5d62e685d315a6)) (q (w 0x18540f9c4e105a9 0x1854270845a874f 0x11542e5834513de 0x46c2eb845d08f6) (w 0x138609880e70262 0x1454098817d0841 0xe408d849d09c2 0x274c0ba82d08843))) (q (q (w 0x13861c484e882eb 0x4c21d3c345074d 0xc240ba854b868a 0x46c09885d705b2) (w 0x13860cc84e082eb 0x15763a382a10561 0x2acc4738a1b06e9 0x1bec2fc835b10ce)) (q (w 0x1d1c2ae82a10436 0x157601c811b098a 0xbec11e81030d7d 0x1c3c1508c5302b6) (w 0x76c13b81a10f02 0x15744a8807903be 0x274c0b881970332 0x175c0ba854b1646))))) (q (q (q (q (w 0x39c08d84210262 0x4c42eb84170262 0x105e12a81fa82eb 0x16410d80550fd2) (w 0x108615282a306e2 0x108422e84d9074d 0x3274098819315fa 0x13140ba85151ad6)) (q (w 0x4c407380390236 0x4c40be84ae8263 0x46c0ba851508ba 0x27743a640398072) (w 0x19e208dc49d0f56 0x28e2098c27d0c7a 0x1cac688835d1132 0x1e44ae81a102f2))) (q (q (w 0x14940f38d7282eb 0x1ddc3828175074f 0x12743d587a90e9a 0xe9a08dc11b0072) (w 0x1eac3d487b30c46 0x363c01c811b093a 0xe42d387588237 0x21c458c41758c4e)) (q (w 0x21c43df43a78c4e 0xe43138175074e 0x129c6bb41758236 0x5e413b81de874f) (w 0x1e401c87bf0fb2 0xe9e01c83a7168a 0x1efc210c1e70fb1 0x5d429283a70c4a)))) (q (q (q (w 0x14920bac11b0072 0x1f243128b910b4e 0x5d608d803902ea 0x2d8c60584290965) (w 0x11e45c885250dc6 0x46c0ba876f0c4a 0x5d639d811b8072 0x188c1d3c49d0f65)) (q (w 0x5d2257c03902ea 0x2b1a257c4af0c62 0x2c6c24e877705fe 0x46c1c984af15f6) (w 0x12be24e87aa8237 0x10843e4411b8236 0x5d431286270f7e 0x7c08dc0390236))) (q (q (w 0x306c2d041758e76 0x1366157801e8843 0x5d21d3c039074d 0x25da2a5c3a70c46) (w 0x157620d8277135a 0x7b22bfc3530e8d 0x26a422d85cb0ba6 0x39c56383450bba)) (q (w 0x152c08d801f03db 0x7a0bac3a702ea 0x11e44b481a716ba 0x69e0ba811b0c4a) (w 0x69c01c8cc512e9 0x46e08d801f02ea 0x60c336832b0571 0x316c0d98ba10cca))))))))) (q (q (q (q (q (q (q (q (w 0x217407b82df01f2 0xbf40fc40f9852a 0xe9e49287b882eb 0x152e3e6841b16bd) (w 0x169e21f847308d1 0x4522d6c0d51579 0x41c38545af81d6 0x194e2c089628b83)) (q (w 0x68403c836303b9 0xa844aa82fb0ea6 0x170446c46a18696 0x1ab237bc77d0f3e) (w 0x17523f5c1010212 0x13142888b751a42 0x1cdc27a854b0f86 0x295c15085330a62))) (q (q (w 0x1fee2e087ad087e 0x1fae17e88250fd5 0xbdc3e181a1121d 0x1d4c17e87eb164e) (w 0x14c43fd87b9040a 0x1fae3cf87ad0542 0x170440086a11381 0x1e7c29887eb0faa)) (q (w 0x14cc29884f48b83 0x1f0c047854a8d43 0x2a1c1c687d50d42 0x322c17d85d308e2) (w 0x18841a587370a5e 0x1c2c08385310a6a 0x354502408f8f5a 0xde43fdc8cb0fd7)))) (q (q (q (w 0x1d4c5188079076e 0x1da43858107011e 0x1df43cf86f70b82 0x17063118a76811f) (w 0x1f6a37bc5310ff1 0x15423ffc7b50c52 0xa2410d481587be 0x119c48888d09037)) (q (w 0x142428582f70b02 0x209e0d6890e904b 0xf1c1e686e30869 0x20a617785088dc7) (w 0x12dc259815d0dc5 0x45c52c83b88dc7 0x1c414a8a8e90cf 0x44c08c82bb008a))) (q (q (w 0x5b40b785d490e3 0x226603082fa911b 0x77a454c0390e4d 0x5e403c85030486) (w 0x139411a8b46917b 0x143c0b58d8891d7 0x173c2874911898a 0xff400a83aa924b)) (q (w 0xf4c1b88b689253 0x10ac5cd80150032 0x424080837092a3 0x45c010811292ab) (w 0x6060c084d092b7 0x134619a832d1731 0x25764f589ed0ce1 0x141a4b1c9890f99))))) (q (q (q (q (w 0x34fa4bac4c50a26 0x12427c4979866e 0x26265018117008e 0xdb24d0c0e71579) (w 0x11c35849939326 0xb8c4ad81170536 0x11e4cf899305be 0x264e1b9837508d1)) (q (w 0x1da4d6c62915b1 0x1b1c2aa4077883e 0x144c27345558cee 0x1b6c12e8ba6937b) (w 0x1f9236dc2090386 0x45c08c80eb01aa 0xc0428d8b208fcb 0x2ef41438c5293df))) (q (q (w 0x28c623b8ca89437 0x1d2a51ac56d0b65 0x5bc2854a39840a 0xe43b04a4982d6) (w 0x29de28e8ad094b3 0x143a540c5710da1 0x13f2547c16f02d6 0x155c55644fd8a26)) (q (w 0x2a7e21f888c952f 0x5bc0b58013170d 0x22b61ee88ac9567 0x16562a085951851) (w 0x1292564c3e11789 0xd4c5c74325864a 0x5bc0b484e495a3 0xfdc1c883b295a7)))) (q (q (q (w 0x2c662b084e895eb 0x13a258dc44507a5 0x2c860b781690aae 0xeaa591c3f90ca9) (w 0xf345f64b5f87fa 0x298c60988f896c7 0xccc5294b878ae2 0x5a445a4a538652)) (q (w 0x2e5e272856b02de 0x123430089b90ca9 0x11fc1b487371886 0x18061b6826b04e6) (w 0x32f408985d90231 0x1c6c16a8bcb01aa 0x5b434a8699187a 0x1cdc0b48013001a))) (q (q (w 0x2a3c54045d98652 0x22b4625838d0ade 0x1c5c300849f0bb2 0x11fc1b6827704d6) (w 0x3400b836910ea 0x176620d87370026 0x143c1cf8b1b14b9 0x5ac009800d002e)) (q (w 0x5b45a9460182de 0x287c37c49b982d2 0x5b400b83530d9a 0xd2c0b58013001a) (w 0x3424e86c114bb 0x17662ec8013002e 0x5bc0b4820b172d 0x24ee49d8a048417)))))) (q (q (q (q (q (w 0x17f2540ca650e35 0x85c5f6888d079a 0xd5c512488d887e 0x60c478884a951f) (w 0x5ac2c78d089097 0x2992478c21102de 0x248c0b4816d0652 0x2c6e44a871b0bda)) (q (w 0x265c5a9c1330979 0x180446e8b69172a 0x2a2458d87430c4a 0x1aec478851b0d66) (w 0x1764395847709fa 0x163c0b5816f0422 0x1806009800d002e 0x169a478c1590df1))) (q (q (w 0x18062ec872b0c02 0x29242ed8a531245 0x189448987430bda 0x176439582110b1e) (w 0x294c47884b694a7 0x176439584fd0d76 0x163c0b5816f0422 0x11e4009800d002e)) (q (w 0x1caa529c5d90e56 0x1c6a544c5d908f2 0x23c425d4b1b9372 0x22545448b1b0bb6) (w 0xff40d386b30e86 0x143c289851b11a2 0x18043938a530a12 0x1764395816f02d6)))) (q (q (q (w 0x69e009800d002e 0xbfc3598a610d99 0x69c3688b1b0606 0xabc009800d002e) (w 0x180619989c28977 0x5c3a184bb0daa 0x2a0225dc013001a 0x5a40b683290666)) (q (w 0x56c2ed84b691e3 0x1b3400d86f917fa 0x298c2d5894f0696 0x1484359827708f2) (w 0x1d0c25d872f0416 0x1b442ec872b0b1e 0x4c0068017034e 0x82e09984b6834f))) (q (q (w 0x189457784bb89b6 0x1cac0d38a5388f2 0x4cc5ad4a818bb2 0x2a263c78b95097a) (w 0x1894006858f1502 0x17643958479034e 0x17644d0872a834f 0x1ccc386850e9503)) (q (w 0x5ac5608b3f071a 0x3d4086821102de 0x4c00687270d9a 0x1a9c248410d802e) (w 0x223c302834d0a8e 0x16f421c8a8505be 0x3d437c810d0b8a 0x6c0ae87370d9a))))) (q (q (q (q (w 0x39c16a832919be 0x1d0c0b4816d0b1e 0x1e5454087270072 0x4c0068017034e) (w 0x1a086c5d90e56 0x10dc21d84591a72 0x143c5158c6a8e1b 0x2cfc2328733071a)) (q (w 0x1e408a8beb0e1a 0xd9c1a582fb01d6 0x43417e86b304ee 0xabc108816f02d6) (w 0x26e466f801b02ba 0x163c07382d50652 0x1c9c01c816902da 0x5c0d387951502))) (q (q (w 0x17643958013001a 0xd4c4498afe821b 0x1284248470d8bda 0x18142a387338d4e) (w 0x20ec39b8c7b0bda 0xe43a183330bb2 0x69c3ca810d0daa 0x1cde0098017001a)) (q (w 0x1b42449c4731511 0x2974185859314c6 0x1b34083883305f6 0x248c386872f0df2) (w 0x5ac0b685ed0666 0x1b542c787370d82 0x5c00681a7021a 0x10ac25841a78026)))) (q (q (q (w 0x26340ac8d8507a6 0x2ba443280eb0036 0x844366835f06a6 0x1b042ec872b042e) (w 0x1d0c08686d50e6e 0x4c00b800d034e 0x1b042ec872b13b6 0x4c00b800d0e6e)) (q (w 0x4c00b800d0e02 0x69e0838946821b 0x11c210bc47708d1 0x9cc023835f81d6) (w 0xdcc356835306da 0x11c21e9c10d06ea 0xdcc3808593820e 0xf4c366810d06ea))) (q (q (w 0x141c12d858a87a7 0x11d422b45d98a16 0x1cbe39c89de88af 0x2edc39bc47908a5) (w 0x28641ba8371093a 0xf441e283cb07a6 0x16fc3034739821a 0x1cbc54348338576)) (q (w 0xafc2df81711246 0x2902397c3330576 0x1cbc36a49b98ae2 0xddc22c80d501ce) (w 0xe435e837506e2 0xf141e583d31432 0x1ce43ca810d07a2 0x16f62de84648e5f))))))) (q (q (q (q (q (q (w 0xe7c2ea84870031 0x28fc08c4739898a 0x144458449df822e 0x66427089d309ce) (w 0x2a062628b350712 0x11642e5844119dd 0x2a1600f82cb058e 0x2a265ab84430645)) (q (w 0x24442c3833f1509 0x1cfc2fc85f70436 0x142c26e8614950b 0x2a144738795038e) (w 0xb1c0cb8199098a 0x18da26ec1930612 0x27cc1b2463781ae 0x1a8a1b2c4c10f5e))) (q (q (w 0xc543cb81d7043e 0xc1b2836f06d2 0x17b419c40038982 0x1ebc53741d78622) (w 0x2ca40eb83118982 0x171c5f884850006 0x45c08980d70186 0x2bbc3c740038982)) (q (w 0x2a6c2f041d788f2 0x116c3fa85cb07d2 0x1a4294431588aa 0x1234255436580e2) (w 0x194a351c4130a53 0x9dc5da478f873e 0x29be01f8d7c8feb 0x100605e84010165)))) (q (q (q (w 0x1474542c55909c5 0x2bbe2a089f49537 0x115a594c43f08ad 0x115e21f803f0076) (w 0x45a59ac40308dd 0x297a5adc0690096 0xe7c234492f925e 0x8a4111836e972f)) (q (w 0x233603488cc9747 0x2ebe06680d10269 0x4fa5e5c295161d 0xe0218dc1370636) (w 0x2d4c30b4bd587ae 0xf9460f8a7308aa 0x2d4e21f8b6912de 0x2f9621186290965))) (q (q (w 0xafa4dec4c51379 0x19d25f6c221043e 0xe0c22d4bf59496 0x10ac2128c0a97fb) (w 0x29e12f80a69807 0xdca12fc62315d5 0x11a437e80ff007a 0x11d438d8add02ca)) (q (w 0x301624e8761087e 0x2e9a2c6ca270b19 0x1b6e23386db1226 0x299c08280ff1325) (w 0x11a41c683b89327 0x1db441087f494cf 0x30361a9875c9043 0x20863a2858f1041))))) (q (q (q (q (w 0x306621184291815 0x46c23c8b530ec1 0x30143b18625039e 0x224a5a9c4c90ee2) (w 0x12ca449c625183e 0x2e442918c1b972a 0x13245a9874508f2 0x30143b187710c4a)) (q (w 0x300c67e86de96a7 0x2eec3b686e30966 0x1d8c3b8862508f2 0x2d4e5a98765180a) (w 0x11dc6ac8adb1125 0x2d4c3b3801f0ec2 0x1dc460287630c4a 0x2eee0ae84b696a7))) (q (q (w 0x2e1e27d81a1170d 0x30165f784910c05 0xeda0f5c40503d5 0x87c4fa4c1d872e) (w 0x2ad2613c545123e 0x14742f04c37874a 0x312e20d8596987f 0x11aa635c1231815)) (q (w 0x31be21f8455019a 0x18e2053c407014d 0x532638c07100d2 0x10fc2344c87812e) (w 0x2ac013811888d3 0x11d4234402780da 0x2ae2a0875480db 0x9ac33886871851)))) (q (q (q (w 0x1da44f682eb0b36 0x151c2a4847d0816 0x15c463e42eb8a82 0x151c17583910d2a) (w 0x2a4423e87690a92 0xf3421842eb8816 0x15262c78469878e 0x2d8c3b087ed0765)) (q (w 0x26041bc84ed0816 0x19822a4c54908f2 0x167401683c104e6 0x27ec53889370156) (w 0x1d94260854113ea 0x2ae23e840b0ed2 0x1d84239862b1775 0x17fc205837917ee))) (q (q (w 0xf1c2c783cd086a 0x1a44a045498a92 0x22b41dc8c29004a 0x1d843f689e917ee) (w 0x13242a4845308e6 0x13b4220840b0156 0xf1c1e6843105d6 0x15c40e540258b1e)) (q (w 0x185429f85968157 0x11cc4188455025e 0x1104205857108d2 0x1dbc52c85f70b1e) (w 0x96012877116a6 0x1b52097c9f114f5 0x14443c740ff81fe 0x69e0ab81a68397)))))) (q (q (q (q (q (w 0xbae26285151799 0x31624180c51701 0x11ba234c3a508d9 0xbda2a4c6fd020a) (w 0x124a330c2a90202 0x3341b9449381ca 0x23740368adf02ca 0x41407f478f807a)) (q (w 0x49e093898e81ff 0x1f7a4a0c1570df9 0x1bf42a4815700ae 0x283436f88190926) (w 0x114c1bc83e507d6 0x1bf22a4c43f0ec6 0x352436f8c031a86 0x20641e3854901aa))) (q (q (w 0xe842448c0a8a93 0x1bf4082846f15ee 0x152440c843f0926 0x3154626814c8a93) (w 0x55c0828097100a 0x28146498720900b 0x164c3ae85490e36 0x1c6c4028493087e)) (q (w 0x283436f86fd100b 0xecc1c683bb00ca 0x11cc3b1853b0e8a 0x6fc0fd48198a92) (w 0xb0440c498f8a32 0xe84635814c9033 0x124c4028105012e 0x1d436f81571032)))) (q (q (q (w 0x325408c86fd00ca 0x21c03280b4900b 0x55c07580ff022a 0x28ec535881a816b) (w 0x4841d086d5010e 0x2d40a68471023e 0x55c21f871b0136 0x55c05a814c81ff)) (q (w 0x86c0458ce8816b 0x2d404b80990926 0x302c09184890bf6 0x10fc38d815701fe) (w 0x1b7c20d876d0816 0x11cc3b18805083a 0xdc4c740b58a92 0x25c04d86d50756))) (q (q (w 0x3fe14580bd0176 0xdb205ac0b50df9 0x11c41b88058442 0x1d7440dc3531033) (w 0x3ac23386fd0b26 0x27c62a4843f0ed2 0x54c0a7809b18d5 0x22c6078368829f)) (q (w 0xd2c4cf875d034e 0x1a4003871b029e 0x2bcc36f895b022e 0x1bf405a80d513e2) (w 0x53e57986df1282 0xee4325840d1459 0x1da4000804d01b6 0xeda000c0c1021e))))) (q (q (q (q (w 0x86400089df14ae 0x2d44f8814f021e 0x15242398763087e 0x1b541c28a048003) (w 0x2340ab8137023e 0xe9437e80b58926 0x33c4410414f8002 0x53421681210eda)) (q (w 0x1bf40ab87df0166 0x53c1d5805b00ae 0x11cc3b1871b08ce 0x404683c30a92) (w 0x11c408280b4829b 0x421f814d0dfa 0x3541608a0c8003 0x436f80750232))) (q (q (w 0x62a484730ec6 0x1e3a05ac3891409 0x2b5a0a6c43f08ea 0x9742c5414f86a6) (w 0x27cc4c486b08a93 0x145464e46b18982 0x36431b478f898a 0xc5c11682508c6f)) (q (w 0x202640483a884a3 0x2c340ee856f17b9 0x1f3c5e2482184ee 0xff451a494190d6) (w 0xa0435581670786 0x23d455585d114da 0xfba4efc3030a46 0x210a044c3850112)))) (q (q (q (w 0xbbc32243ef8892 0xbea224c2a105a2 0x70c48b864584ba 0x245e08088d09087) (w 0x142c28482fb0806 0x110c2ea83210022 0x11224f8c4c50542 0xc8c18e89f101c2)) (q (w 0xa8426284430baa 0x27c606e82d48893 0x86c0cb84e50476 0x5c15084c50386) (w 0x156c2a449f38892 0xbdc10d82cb09ca 0xa84066884305f6 0x142c2018449002e))) (q (q (w 0x28b626289f30a12 0x65c272823b05a9 0x86c48b8842946b 0x14242018a2d146a) (w 0x5c22489f30a16 0x112615084c50022 0x5a40868a970e79 0x2a1400a49178e86)) (q (w 0xc842ea8441067e 0x1414468805f05f6 0x27fc554821b0542 0xc862c08ab3098a) (w 0x5c40cc86350d65 0xdc2282c1c70342 0x14124f9c4e711be 0x142c0e389f3169e)))))))) (q (q (q (q (q (q (w 0x2acc26284490642 0xdcc0cc89f28643 0x13142848507038e 0x1afa282cab30892) (w 0x27cc0cc8a2d8e5e 0x17c421891294af 0x131452b81c70a16 0x141455984490542)) (q (w 0x18d2190c5050642 0x1acc1b9893f0342 0x295c0b881930332 0x1416262844913e6) (w 0xde445181750d65 0x139c28485a3071a 0x43439e8ad31492 0x1414006816902d6))) (q (q (w 0x2fa20bac4c50892 0xc840ba8449874a 0x43439e4175898a 0xc86222886e821b) (w 0x66400783871631 0x18d658484e88a0b 0x119239ec8c5022d 0x1a2c33988030872)) (q (w 0x2f5420a840f0d0a 0x228c4d28897005a 0xd1431a486f84ee 0x48c5c64635858e) (w 0x2926451874a93e7 0xbec02f80fd06e5 0xa840cc819718a6 0x338407585bc94d7)))) (q (q (q (w 0x14fc19488b30c0a 0x39c53584e905aa 0xde415084c50e1e 0xe3401c87db076e) (w 0x1d5c086850100f2 0x144428987d90a2a 0x5d428887a302ea 0xd9c13b86fa94f7)) (q (w 0x1bea542c34b06ba 0x1454264896310de 0x5d453d8511071a 0xdcc1c4863492c7) (w 0x984131896301fa 0x17c46883c3080a 0x131454282f305f6 0x140427f85150542))) (q (q (w 0x29ec0ba8511021a 0x144408688b30652 0x29ac532426182ea 0x145413b82a10df6) (w 0x5d4288810d0a02 0x116227fc26114f6 0x10dc26fc2d509be 0x3ac02f846514b6)) (q (w 0x434130838d0542 0xa8449981750a22 0x98627f81750a02 0x6d4002804b1375) (w 0x198c32785990496 0x13a4342868b0a7e 0x225c0b8802d17aa 0x1e41bc88f7134a))))) (q (q (q (q (w 0x9843a58a4904ee 0x131427684c905b2 0x5d41c68515055e 0xe0c22c400594f6) (w 0xdcc0808b570e72 0xe9421f8a5b016a 0x144408682a1000a 0x404238400582ea)) (q (w 0x1afa016c43f000a 0x424238426187a6 0x13fe07480b487a7 0xf4c27f802d04c1) (w 0x140ba8511087e 0x65c1a182d4805b 0x24440e1864484c3 0x144408682a10436))) (q (q (w 0x17f21e9c00502ea 0x2a2424383d304c2 0x239c07082a116ae 0x252c4884487898a) (w 0x204445f831d0436 0x5d4288810d0542 0x131447380e1000a 0x12e4205853a89ff)) (q (w 0x20c1bc847b02ba 0x384221862b08b2 0x17dc6c380188a03 0xa8428082b08c6b) (w 0x43418e821b0016 0x43410d85870c6a 0x1cf400282ef0a1e 0x1454016848701d6)))) (q (q (q (w 0xc740ba85110a26 0x13fc16384c511ce 0x8e451580b68a03 0x1fc2808209045a) (w 0xbbc28780a70016 0x4400284c509fe 0x121c07580fd0e7a 0x137c0ba85110a2a)) (q (w 0x3840ba84430542 0x17f41e6858a814f 0x65c1a082d4816f 0x1e4158422d8542) (w 0x57425c840b0776 0x2a041bc847b0e7a 0x3ac1e3845908aa 0x14541e9821b0bfa))) (q (q (w 0xa842ea802d021a 0x144c288862b098a 0xc7426f42b182ea 0xa842ea81750562) (w 0x1162116c22d098a 0x244410d8587067e 0x8b42fb85f904c2 0x140ba8511021a)) (q (w 0x8b626282a10baa 0x355454582f10e79 0x2c241f3845b08f6 0x3022158c0eb0c56) (w 0x13a415885051b0e 0x110419f810d058e 0x1bec0e9870e8563 0x5c40cc83750206)))))) (q (q (q (q (w 0x252c2c382b105aa 0x131448883d30436 0x43428a85130542 0xb400281750a22) (w 0x31a2158c22d014e 0x1e413b81df02e2 0xb1e08686fb0e1e 0x5d428a85110542)) (q (w 0x1e8a178c2b10426 0x330a1e3c74b110a 0xa840f083750332 0x1444086822d014e) (w 0x84c2c5422d82ea 0x137e0cb8564890f 0xac41788c530459 0x137c0ba8511021a))) (q (q (w 0xf4a116c4c50706 0x71c2878487114a 0x8b406a80e9078a 0x140ba8511021a) (w 0xe0c26f83c3014e 0x57425c422d898a 0x219424e86f50f6a 0x20043ed862b0f4e)) (q (w 0x199c0da83c685e3 0x1e8c13780790a56 0x17cc17880390e96 0x200405286210a6a) (w 0x13741a28a64836b 0x1e9400282a1158e 0xbc60ba8513005a 0x6d417888010fb9)))) (q (w 0xd2c2a483f107fe 0x145427684c905b2 0x143c2b780430a22 0xb400284c5038e) (w 0x2c1750a26 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429880372),(1,3800484187831743463443),(2,8523427191384123547783),(3,234198726703366148),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,139103724535895),(18,8080615255570534686772),(19,43981606076421),(28,16979533911),(30,14497235077),(32,7231862348606625349765),(35,477415649053081622),(40,62870636630570120693031052),(42,1044962122310688903),(44,1040433780048076967),(49,222108462841897),(51,16779010207),(53,252556090025577527100190015492),(54,16711868614),(59,74962256284679070644772881),(64,1031432627436011654),(65,14496997523),(66,103364831641613),(68,1062963875027230853),(71,7181353014),(72,16980336799),(81,1747451636101980164),(82,901179),(83,1040457420286369939),(85,62129319755838),(90,125908510998661),(91,9298289548613519884462),(98,3911097098829346471957),(123,47832917008403),(124,2150187988283678240506117204852776),(127,2687522944420476831173403335987167012286693428),(134,1966243),(141,139103523110999),(147,7932942222692631871635),(150,633901773527669405504041549969),(151,463924641380319239),(152,277330607474187983474303238160),(162,633900262407274881061804564600),(164,222108932980789),(165,125358352932996),(166,16711868578),(167,3691323409),(168,100066162040855),(175,262461424171356899302904479748),(176,138554573168781),(177,1121500773102297223),(178,16711868566),(179,4888635188481643205669913334481065),(186,1044962122512392373),(187,238718270792957957),(190,127558851682359),(192,486444291670253573),(194,10773132750418941878276),(195,88255274419400942389723140),(196,88255274414892394825711620),(205,810742502202318980),(206,1026915284316102788),(207,1026919682631049348),(211,7932924204995788923025),(216,10846928735012546469894),(217,10847144907794660253702),(228,819750800968704134),(229,1085494519158989007),(230,1035923583082487942),(232,2287666511357753573417),(233,7583637540),(235,9445872513350320791700),(240,8523251546600273862791),(242,62129319690299),(243,62129320009815),(244,1121523314164293729),(245,15436669071),(246,9482766001497739919541),(247,59848063818106017361830023),(248,1842030525804879918),(249,71637304308265030409142420),(250,819737054791368758),(251,4169441571357126107140),(254,123709554950225),(257,508963386298875949),(258,1026920227353051177),(259,1806001728584532012),(261,1153045214162034837),(263,4612194981816908029993),(266,222108462866476),(267,1121520016703504582),(268,6510190600),(269,102266259734690),(278,1040457421762781365),(280,32989308690452),(286,103364831731859),(295,1139543212245655721),(296,105016045478050),(297,62871780369240584889786503),(300,8523413693229088104591),(303,1139547611097505960),(304,9335083925129450070164),(306,385065),(311,119687825583439990414065705),(312,5838807047),(321,8892168410377017901201),(326,1652879341253935148),(328,1139543212715417788),(335,491579),(342,837769598330101906),(344,69823915529300741966889108),(345,1139543211976679569),(352,14429618245),(354,335894),(355,72542227699968835799203988),(358,1139543211977072799),(373,1040457422433755271),(374,4706091014078297540169694620868744),(392,6913040431),(393,56628540153892),(394,9445872513350320717972),(397,9297969755651279323276),(400,1139534965237276850),(401,124258908332187),(402,3911142138674447761484),(412,37480611392548597437677612),(415,125908712800453),(422,1819512527802261548),(428,262460819782265591832420433926),(431,118211594469399),(432,828762948898046100),(434,3800470679780029956105),(437,56628540252201),(440,887298196832829572),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(453,125358017388676),(460,508963389520404559),(461,60480052453383),(467,8412201745201760739369),(468,3556835333),(469,126457663250566),(470,15369699461),(480,1837526928123871308),(482,923326993851793540),(484,140752589160529),(485,932334193106534532),(487,7583948848),(488,986377388634980484),(497,1044962112981942327),(502,224307687694414),(503,1017933924859789459),(507,56631426162767),(512,7637744768020833730696),(516,8892371093253319286929),(520,15053052129185513554001),(523,72241877799447149084442760),(528,626470506182254210363467923601),(542,1751949738842415122),(548,8560329705974398378119),(550,1153060609002528949),(555,136903627415685),(560,6778568709),(564,8523368657784918950023),(576,55531914666061),(579,131957436039355),(580,137453652033695),(585,98966046818356),(586,4575269962973801201740),(599,126458870415447),(600,123709488234656),(605,77380587629359780612210837),(609,7231853341407437701252),(611,15436906723),(616,4612163447821745758254),(617,238717171281338376),(618,55531914207237),(620,139103723774005),(621,9445872513349582594236),(624,1062975421308903557),(638,75264487748623469882228902),(641,454892702174330888),(659,178676478173188),(660,68725986951245),(662,55617339886204343890264127),(667,262474118076930293647676858374),(668,3911142140323983663182),(669,5369266217),(670,477434891916009516),(676,131957436039359),(677,16107004001),(680,13429734148748914294828),(681,37480832969667857997201452),(682,307042076882518952194490089516),(686,508962289739964424),(691,3557138452),(692,574474000446768720772995268740),(693,1135039063399170220),(694,1135037413527748780),(697,3911101598579676364844),(698,62125964075029),(703,100066832932904),(708,131957436235982),(709,131957436039342),(710,4888652519338559649412119413268620),(713,968389381894627487),(714,97927603583770076916531249),(720,9334836216703308955793),(723,15101255878),(724,92368641335345),(725,68727060881463),(726,15101255701),(727,10133602312),(730,283753167957860360),(734,67625804152854),(736,9335174030110903541857),(748,8855482117502896029894),(760,8389492795),(766,138555311210682),(768,68727060865077),(772,563012082607030332),(774,30240126902292),(776,136903627563167),(780,62129655242800),(781,499953440211329074),(782,508966138433347621),(793,213856219611140),(795,216057591799814),(796,218254266122244),(797,75868175800576053846638739),(798,1751958533056086060),(799,222652312633348),(800,3318039),(801,224851335888900),(804,9187528014426543669428),(805,3252501),(806,558504634151977036),(807,3350805),(808,3252503),(809,8892375605650516467910),(810,32039854985043497118449708),(811,55528558764037),(812,3318043),(814,3252517),(815,247606143699950350403966746630),(816,968375087236694163),(819,3252519),(821,3350823),(822,1769972931565568044),(823,14646976032994075500562),(824,1783483730447679532),(825,1751958535203831884),(826,1819512527466643500),(827,1842030525603495980),(830,1769972933713313868),(831,1571814550109012044),(832,7583793193),(833,47832446869511),(835,3252549),(836,3318085),(839,3252551),(840,3318087),(842,1824016129241759820),(843,1787978535861379090),(844,1783483732595425356),(845,219908097597458),(846,1837518131762454546),(847,224307217989731),(848,7181492294),(849,8389402701),(850,32039744304579052176457732),(851,3318109),(852,3318111),(853,1085494517078286505),(854,80273342496875),(856,262474421894859233588567752708),(857,756685010740740136),(859,2751758353),(861,1026900988382969956),(862,1134987379439861884),(864,963850593599782998),(866,277331515939669833294834925612),(868,131952670801969),(870,819735405523927094),(872,1035908187637710950),(873,1008886589873487968),(874,810728206269186100),(876,4575283472122811891761),(877,4868352778878102256251051928117414),(881,1153060607929049304),(887,59929893929037),(891,58830785126470),(896,86871217586308),(902,68727060529207),(906,2515298598551167508531403343396908),(908,110016271317446433922424869),(910,2535563674272304291895293711007748),(912,65591494578024475350147206),(913,9445872431973909471252),(914,463918594536169494),(916,9335174030110768922792),(918,68726255394893),(919,80273342496881),(920,463926291520200745),(921,1824010631885021260),(922,55528894308369),(923,136904298873028),(925,17181941941),(928,981897982156251301),(932,454900949786730537),(938,62129655382057),(943,756686660008181800),(949,67627347927078),(953,262461424171356899304313880582),(959,2535563673064669874986708757757996),(963,1117012568181407864),(964,1026940575633997972),(965,8560329705973257527465),(966,9445872508951669956775),(967,1139537714687090857),(968,1080968925808935056),(969,68727060865041),(970,1116972980930379896),(971,250093509938992619872183500836),(976,68725986926609),(983,56631426015279),(989,2150187974379703077300932383662086),(994,6912925751),(999,8389492827),(1001,277331515939669825596911108140),(1003,563017031214809165),(1007,62870046294216368882516103),(1008,855785096552554646),(1009,138552827412577),(1010,828762948898119688),(1011,108313439240333),(1012,1071984270166614182),(1013,14430011413),(1014,1035926876180766772),(1015,1076480171736342663),(1016,986391683225870484),(1017,16846094484),(1018,62129789739049),(1019,34088551882774),(1020,60480052568134),(1021,14430011433),(1022,9335137996365948010692),(1023,9482761497890326970464),(1024,8389509182),(1025,224855966539780),(1026,4161249325),(1027,30240126828564),(1028,3691421701),(1029,450608),(1030,1153060609002873020),(1031,7932928714643804070023),(1032,103366442524819),(1033,1548350),(1034,13429734148748914237484),(1035,76473782543651417588236436),(1036,58278277472278),(1037,7113990166),(1038,140754468692149),(1039,1153060609002676412),(1040,69823804902841005551984648),(1041,8781695141206178586793),(1042,4888635188482085977067278801715366),(1043,495452590638030895),(1044,71939646596776408280129687),(1045,1153058409375244457),(1046,1130531065322324030),(1047,950360688727212182),(1048,139102919516314),(1049,563000534983155732),(1050,117659958779958),(1051,491575),(1052,32989040254996),(1053,8389361724),(1054,8389492796),(1055,15905824828),(1056,3691397158),(1057,70126220964835477874401430),(1058,1652879343401680972),(1059,277332120402588647808677019694),(1060,72845455256526777146785932),(1061,486444288650149893),(1062,76171182117838041390874820),(1063,7181475876),(1064,76171182117838041390874757),(1065,32989040255012),(1066,140752589611168),(1067,828762948898160788),(1068,262470492037476325643882905604),(1069,1139534964633067667),(1070,34088551882790),(1071,139100905914530),(1072,454917442998018089),(1073,6715398557137041014926),(1074,7583809553),(1075,118211593502728),(1076,75262384554053699334561942),(1077,8389492828),(1078,3691421734),(1079,4169441597200280371241),(1080,47283026960404),(1081,8855464076159572877366),(1082,7584096348),(1083,47832917008422),(1084,30240126844950),(1085,140754200363223),(1086,117659019255848),(1087,8389042224),(1088,8301953676907440758934),(1089,62128917102600),(1091,7583637542),(1092,14497234965),(1093,7674638263316085088398),(1094,1135044010731823267),(1095,68727664943149),(1096,563017031214342189),(1097,9335174029560946368727),(1098,68727060471849),(1099,5369282601),(1100,7342659925882862485639),(1101,1153060607324881084),(1102,55314776489015142755066006),(1103,14362591329),(1104,1017933926738911410),(1105,4698177577),(1106,1237012),(1107,563017029805252677),(1108,139102583545977),(1109,846777897297813668),(1110,6241755206),(1111,1819516378978680887),(1112,1121496924677243028),(1113,103915996954786),(1114,1044961022799618212),(1115,2150185509079053746882772503429124),(1116,9335137992514435580052),(1117,1121499673590669445),(1118,55528894357545),(1119,828761849185280148),(1120,564566551308115938458780082334),(1121,1121499673590669476),(1122,11275468809),(1123,1121500773102297238),(1124,9335097462319832473764),(1125,335892),(1126,450567),(1127,7969448336393796657188),(1128,117661570228358),(1129,9445854489603680559238),(1130,14094467093),(1131,34156176249234388490338350),(1132,15101255830),(1133,277332120402588641210264829996),(1134,16711868564),(1135,1044961022799282309),(1136,68723436593188),(1137,945863677914292274),(1138,55528894308390),(1139,137454121574547),(1140,12282224787),(1141,71335183677961894102368397),(1142,117659824562228),(1143,463926292795170823),(1144,10939768893),(1145,1842020079101992969),(1146,136904768676024),(1147,3221561382),(1148,495452589698629654),(1149,140754200305848),(1150,72845455265533977341075592),(1151,1080968925809016990),(1152,12819210398),(1153,1044962122512515238),(1154,1121523316177813670),(1155,117658348609669),(1156,120411020517574),(1157,56627600588807),(1158,15089900570890291265540),(1159,60480052568102),(1161,131957435981998),(1162,4095641104608263618604),(1163,127008962273404),(1164,62129320009766),(1165,1153058409375260841),(1166,62129320009798),(1167,62129655570480),(1168,1837526927922544716),(1169,563017031214735420),(1170,1071983719068778662),(1171,1121523316177961144),(1172,1035947775090065607),(1173,71937838568131166416920721),(1174,8523224525002509770911),(1175,70126220951332925597876375),(1176,76470978332271153312424084),(1178,8854941615169538023465),(1179,62129319985231),(1180,1022420481855627428),(1181,118207432753160),(1182,7342659926432953974919),(1183,1085494519158849702),(1184,4612172465467703279692),(1185,8523224525002509566087),(1186,60480052453414),(1187,55314702657001752064344209),(1188,1031425481885761669),(1190,828762948898250902),(1191,62129319575569),(1192,8302016736099592421521),(1193,6789226074074929946774),(1194,7932987261437885997188),(1195,72846082459336082153635976),(1196,846767450393575557),(1197,180229),(1198,1783494179029745710),(1199,6494006103054195196039),(1200,1139547611097137321),(1202,56630687858729),(1203,1026924081281564832),(1204,139104932864184),(1205,454896551270432809),(1206,53331616120840),(1207,125358822801612),(1208,14698610836),(1209,846777897163571333),(1210,1121527164602982598),(1211,62128917086216),(1212,562979093835259945),(1213,140754200223928),(1214,262474420308376188456381071364),(1215,218256749289476),(1216,14698610884),(1217,139104060145843),(1218,1130522268155822230),(1219,62127776194608),(1220,56631627628551),(1221,53198639737299335484866695),(1222,139102919516319),(1223,72846303851798961763680392),(1224,118209647992979),(1225,8523368657781697798276),(1226,3173083187703512612868),(1227,1153060606586691772),(1228,508966138433806377),(1229,391851654649405462),(1230,1085497268072390852),(1231,4161200147),(1232,15101255861),(1233,7010483411371250819207),(1234,3221561380),(1235,11073355817),(1236,14497235125),(1237,118761350144133),(1238,1121528813870391512),(1239,62129185759273),(1240,3691388975),(1241,463901001746030614),(1242,7584178256),(1243,1153058408301519029),(1244,62129319985239),(1245,10182836927964131688452),(1246,1121523316177797284),(1247,1024059),(1248,16912310332),(1249,68727060865084),(1250,1026936176379338912),(1251,8389484636),(1252,68725651243067),(1253,8412679130060730056745),(1254,68727060865116),(1255,9150553421901131186296),(1256,8187682863),(1257,9150431836806961201300),(1258,22542538678277),(1259,5839044627),(1260,37480832969669508069965873),(1261,123709488029855),(1262,56630687752233),(1263,343046002966324820440256761756661417525345),(1264,234199826416320516),(1265,9298127387684947132540),(1266,688378080897308045903734677522),(1267,72846488535441619373424808),(1268,6912925715),(1269,8389361709),(1270,8389361723),(1271,9187518980837935972488),(1272,846776247694688403),(1273,8302021208908934291598),(1274,59380540940324),(1275,6913015887),(1276,277313379838514095941117673481),(1277,59380540940356),(1278,55531578957860),(1279,8892375605650314944687),(1280,81917643235364),(1281,56631627014151),(1282,14430011540),(1283,3557105669),(1284,1139547611097129129),(1285,108312969494662),(1286,6510116881),(1287,3691323399),(1288,393263),(1289,9297974246605583335548),(1290,1220630),(1291,57430728741749063760027656),(1292,981902380337037398),(1293,40047699364997350205752611991805223045),(1294,14430011573),(1295,7932955736241568268447),(1296,118761685434439),(1297,1035907085978312785),(1298,7382483003),(1299,72845418376549429549342860),(1300,855784546460033047),(1301,131957436063918),(1302,131951194325124),(1303,217710416633932),(1304,9187564039927041032361),(1305,1139540459775164578),(1306,70126147164347284642439316),(1307,14497120437),(1308,8412679167448890220630),(1309,7674638256168252850309),(1310,33539064520742),(1311,310776963134562310),(1312,60480052543575),(1313,13221019656),(1314,6510207044),(1315,60480052568151),(1317,222658218958924),(1318,8412548563055132721192),(1319,123706333732904),(1320,68727664844845),(1321,139104932896993),(1322,1130504673687797908),(1323,594281345004146879235148103814),(1324,1139528365549494324),(1326,14429741119),(1327,70126220951332925597876358),(1328,508963389520142377),(1329,68727060881470),(1331,972895731105529864),(1332,923341288442593425),(1334,828761849185288354),(1335,14496866437),(1336,68726255534157),(1337,130307430326404),(1338,12027736550504988786756),(1339,616566985794377865346520776836),(1340,56628540227631),(1342,2150190451166623604740542028726276),(1343,4026900497),(1344,5111781308203622105816592549052549),(1345,62126568210477),(1347,68727664902197),(1350,138555311210687),(1351,7382458423),(1352,62129655570512),(1353,68727060545581),(1354,1787976885586771972),(1355,1139543212379906212),(1356,1153060609606951141),(1357,9187564042126802657476),(1358,32040260853936718946353172),(1359,16778977443),(1360,1049447026616762533),(1361,68915560935102388437680260),(1362,7674638263316085088392),(1363,14698446996),(1364,8892375604550803300525),(1365,9187550532977523703905),(1366,1085497268072390820),(1367,1139547611097505976),(1368,1121526065091354820),(1369,127558852722851),(1370,972895730301067399),(1371,9187519006128649724039),(1372,1121527164602982497),(1373,1153058409308528824),(1374,15101255828),(1375,68727060832333),(1376,47834259308599),(1377,1126026915805282482),(1378,3691397142),(1379,16980050101),(1380,4021867642411983519822),(1381,123709555343505),(1382,1040455772629491847),(1383,7637807826662960914582),(1384,7382425622),(1385,129757943210147),(1386,47832446959624),(1388,1153058409979633880),(1389,1153058409308528856),(1390,118761685926023),(1392,72846340682231216505757705),(1393,1040449725516734599),(1394,9335137996365948010660),(1395,140752589619359),(1396,3691421718),(1397,9445872513350387933352),(1398,16711868437),(1399,563012082741321764),(1400,1139543212782297220),(1401,180241),(1402,56631426146372),(1404,1769619),(1405,123156577312808),(1406,1040457421158785193),(1407,4026982448),(1408,1153060607324987597),(1409,123709555343519),(1410,5838921781),(1411,7584202769),(1412,1135039063399170237),(1413,1121523315305283753),(1414,62129789599785),(1415,68723033915428),(1416,8006774238283755307172),(1417,8892253978219376681096),(1418,1139543212245655733),(1419,11207630898),(1421,12349366324),(1422,824256599484973119),(1423,120411020517526),(1424,1139543212245418147),(1425,32039854976033549084639276),(1426,1139547611097530552),(1427,8523224525002509721750),(1428,136903627669652),(1429,1139547611097522360),(1430,262474118076966323544475885574),(1431,98967322140813),(1432,391858250309730311),(1433,846777347407683732),(1434,1076479072627450006),(1435,8560320698775277699221),(1436,8389115957),(1437,10846928735012546469897),(1438,131957436039345),(1439,56630687973398),(1440,136353804124257),(1441,131951059804241),(1442,140754200363233),(1443,71335183677961894102401192),(1444,138004011876556),(1445,43981874462725),(1446,88859848225856477404135430),(1447,1040457421293019305),(1448,563012082607079492),(1449,136901278269492),(1450,136901480063140),(1452,1153054010859167904),(1453,319495),(1454,77380587534777038927208597),(1455,126457864577158),(1456,563017029805056045),(1458,563000534513369133),(1459,62127776063527),(1460,15101255876),(1461,950360688592978068),(1462,8188182583),(1463,1220616),(1464,68727664771117),(1465,1121523316178034872),(1466,9335097462319832539309),(1467,1564732),(1468,59928753053766),(1469,7583809577),(1470,4095641094161963606038),(1471,1122324),(1473,6510313489),(1474,591805464999363113123472277638),(1475,455617247425462296112953745478),(1476,70126220951341721758015622),(1477,1121523865061089449),(1479,60477300727830),(1480,139104932921569),(1481,16845930644),(1482,9445872508401713086673),(1483,1040450275608510671),(1484,3911101598579340722220),(1485,1013429776952729733),(1486,15235317908),(1487,1121522215793647785),(1488,30829305680793252013326340),(1489,892973),(1490,1121523315305275561),(1491,71939646596753318401589398),(1492,1071983720276615337),(1493,8412679160296561352741),(1494,1134986279256858705),(1495,846764701010518156),(1496,262460819745340580137078677510),(1497,1139547610023649464),(1498,62129789739056),(1499,1008926177124515936),(1500,32039854985043494433767428),(1501,140752589619345),(1502,8560118009301034123397),(1503,65894242622850078675615876),(1504,130303739035796),(1505,140754468757692),(1506,3911142140323983638604),(1507,7584186447),(1508,8389484597),(1509,68723168157732),(1510,8560329705974398263431),(1511,1783483733065261132),(1512,13503521126143398363185),(1513,115461875736709),(1514,1459221260285812740),(1515,7584178217),(1516,47832917008437),(1517,47833453936695),(1519,117661570228361),(1520,454892702644117512),(1521,441397847553171511),(1522,1121528813467664591),(1523,14496997445),(1525,26391030702085),(1526,29140346839060),(1527,37783101318059662709833774),(1528,7181320242),(1529,9999400968),(1530,3911146634575614427180),(1532,490917101146767368),(1533,59847953106111429574983815),(1534,125908578574484),(1535,5838921736),(1536,1153060607860932660),(1537,8302016732799110881332),(1538,57823953419935822212335729882928988206),(1539,67706413686994432560988223),(1541,981897982156111924),(1542,100067638239284),(1544,8388993063),(1545,828762947890700311),(1546,62129319895102),(1547,981897982156128310),(1548,8892344073304956895284),(1549,9445872508401713160408),(1550,56629412298759),(1551,15101255813),(1552,60480052453398),(1553,62129319895062),(1554,1135026966690889852),(1555,62129320009773),(1556,1459221260218761286),(1557,55528894365737),(1558,1035947774888738918),(1559,1085493419445690537),(1560,139100570427539),(1561,10773132750418941878293),(1562,981897982156013608),(1563,1040450275608289415),(1564,67623992074276),(1565,247606748421128088847904817158),(1566,1819512527668027438),(1567,1153058409979617496),(1568,56631627382820),(1569,8389115963),(1570,563012082606833700),(1571,53199193144132843315757192),(1572,69217755492009345446109236),(1573,62129789829217),(1575,224853684822022),(1576,1031427681043259561),(1577,860288145685758111),(1579,75264155698198201958285447),(1580,9445872504003733766317),(1581,55528894382125),(1582,1040432131384615062),(1583,7583809583),(1584,7583752239),(1585,130298906689604),(1586,8264965591174996852832),(1587,1035951066040688711),(1590,67077793103919),(1591,14497276051),(1592,26642366473),(1593,6789226074075533926550),(1594,51132458631176),(1595,8855477612800871088297),(1596,490925348289396781),(1597,1819522976518586421),(1599,110621214004751793209720892),(1600,1139543211977072800),(1601,8187772975),(1602,62129655119919),(1603,5903674260600271282311),(1604,9187518997881305768086),(1606,9150409306713055330424),(1607,75264155684703894810968198),(1608,76473450452716847661359264),(1609,1548343),(1611,574468863360720706075104714918),(1613,76470793806277572941717637),(1614,9335097462319832473769),(1615,136349106503689),(1616,8892375605650314879142),(1618,9335137994716478775460),(1620,9187564039927108141225),(1623,67077793480751),(1626,6936804533563708219540),(1627,828761848916811924),(1629,8264956578477043122272),(1631,616564265785070718620582330505),(1632,123157516836918),(1635,596757225156504618829234905250),(1636,7584186415),(1638,1044962114592628775),(1639,75264155630643656852258966),(1640,75264155684703895750516887),(1641,37783101304548863827869749),(1642,60150848751903525773131908),(1643,9297983259302731743356),(1644,9298240007364928602260),(1645,1121522215793655977),(1647,7583793169),(1648,8523220018653901873302),(1651,1153058409173934249),(1652,986376289995882636),(1653,1044936280432255139),(1654,9335183032362221281449),(1657,7583793197),(1659,4888635188480499354405059534512278),(1660,53331011706888),(1662,7584145425),(1664,77380439942792452984569952),(1665,117661570228367),(1667,616566683931880379303698219143),(1668,8855482117502895767718),(1669,594283459037677016870997336200),(1670,76473782543651418662207660),(1671,855771350710730775),(1672,1153060609002422434),(1676,5192893616968946859784893688610984),(1677,810742502202318983),(1678,71335183677961894102442152),(1679,139104060399804),(1681,55314702657001752064344206),(1683,122105418752059091603234853),(1685,32038784961280735921094660),(1686,52894415723250505335914540),(1690,2515298598551167508531403343364137),(1694,1819516378978697269),(1696,47832447131668),(1697,123709488234655),(1700,163857),(1701,1130507972356915350),(1702,508967235126427693),(1704,2751643665),(1705,1153045213557809297),(1707,508967237945114662),(1708,1139547611097522392),(1709,1842034377115516977),(1712,8043708269821393158276),(1714,10133889077),(1716,29139474219027),(1717,1044962122512277637),(1718,32040260732335680246677510),(1719,222108462841900),(1725,1013428677307007121),(1727,1044961022799708293),(1728,103364831617157),(1729,14905446626656480796713),(1730,7637807818416556523665),(1735,123157382619188),(1741,14094540933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bec163807917e5 0x84c07382b0805b 0x1454288802d0412 0xbec07581e102ea) (w 0x1615081c7000a 0xb542b1833d0561 0x3a40cc84e11502 0x13141168005145a)) (q (w 0x5d428985110542 0x38c5164005814e 0x29e08386fa805b 0x138a016c0dd0059) (w 0x11fc4234175867e 0x1884123859107f6 0xf842ff89c106ce 0xccc41d85ed150e))) (q (q (w 0xb7c0ea87ba836b 0x22b4231804905c6 0x8b61ec83dd0776 0x181463f83e11089) (w 0x181c23f85ed1076 0xac640083fb0bda 0xc92163c8f106d1 0x1672178c3cf082a)) (q (w 0x2fbc20a886b045a 0x223c386832d09a2 0xfec25083530af2 0x26c4146422d8bda) (w 0x92c43b428d97a2 0xac4196833511b6 0xfec1a98769045a 0x29643b887610eba)))) (q (q (q (w 0xd9c1118604845b 0xf6c5bc43c7866a 0x4321e9c8ad10d6 0x14546b543d99642) (w 0x124e073849289bb 0x3612093c2ab024d 0x189426d44df82b6 0x1386288865289b7)) (q (w 0x75a27fc44515b9 0x10944a841d78c4a 0x141629785548a03 0x251a287c53111b5) (w 0x131427e452b82ae 0x15560868d0a89fb 0x35a20b3c20902cd 0x1e41b2456581ae))) (q (q (w 0x16464e3895c86cb 0x1dd203bc1cf00ed 0x8cc09f459d95fe 0xc6a119cb2f0636) (w 0xc6a0b0c1611782 0xcd453f46358fce 0x194e0078a2c8c8b 0x1542331c123023e)) (q (w 0x3012342c86b16c2 0x1afe33986af0bda 0x1ce62f7847f0c0d 0xd4c4058273008d) (w 0x1cf61a2813e808f 0xc3e187830d05bd 0x13823ddc9dd0f55 0x131454d80150746))))) (q (q (q (q (w 0x1f9e1818b0a89c3 0x1894422c479096d 0x12c246dc15d110b 0xe43ce815d0a02) (w 0x12c44c687088963 0x18943e480390f3a 0x1f22258c4731776 0x12c43ce803911b6)) (q (w 0xe444287c88963 0x4cc26d45018f3a 0x30b42118b9503ae 0x189458085010dc6) (w 0x1e7401c87c908f2 0x14060ac870889b7 0x11e431284db097a 0x136e3ce80390f92))) (q (q (w 0x1dea280c501096d 0x11bc083886506a6 0x263425a8c2d07fa 0x12c4375870902b2) (w 0x140431387c709b6 0x2c0c1f28b688963 0x12c626d84b10e12 0x12c6258847309b5)) (q (w 0x136e1c48b9d09cd 0x30bc10d4501832a 0xa3a371c5d1054e 0x1d6a147c20d0426) (w 0x93427d48858072 0x2f541db42498492 0x11e45c548db8772 0x1e9c3ad80f50f0a)))) (q (q (q (w 0x1f6c0f387c09223 0x146c29085230f96 0x24463d3875b1222 0x1f2c2b88c210f4d) (w 0x11e465487db1616 0x1fe2488c9110eb6 0x1f6c2b88217071a 0x2c2c3e5843f1462)) (q (w 0x11dc2f385210f82 0x53210bc75b1222 0x9ec40549118e86 0x251e44481129267) (w 0x1e9c1818b050ee1 0x85c18087851222 0x56c0fe42178eb6 0x1c4c07a8af30dea))) (q (q (w 0x7f45f3853a83fb 0x2f643b841fd842e 0x7f623c835303fa 0x1e9a4a5c0eb02c9) (w 0x7f63a181fd029a 0x22c44a8ca6f1545 0x1e140e782ff0542 0x257610b847903fa)) (q (w 0x9dc4ae8be10ee1 0x35410b87c100f2 0x116c1bc886092bb 0x26dc3e587710982) (w 0x129c3ed87ff135a 0x11e40fe8785042e 0x21864ae80d50f82 0x218643088cb042d)))))) (q (q (q (q (q (w 0x1f844aec34b1829 0x24443d3871319ae 0xa8400289490f96 0x7f43c2886105fe) (w 0x28c64ae82f492c7 0x292604b895d02a5 0x56c51882a90d7a 0x249c3e5894f0dea)) (q (w 0x85c23c886104ee 0x28c60fe878519ae 0x253c37a815b1345 0x66c45a856a9347) (w 0x144c27e8209168e 0xb9c35e89a30f96 0x73c2e882a905ca 0x258c10b82770b1e))) (q (q (w 0x1e144308a3119ae 0x71c27e42e583fa 0x268a45ac5131086 0x1af445a87cb12ba) (w 0x9dc2c782e511d2 0x1e1466b821710c2 0x11e443083ad03fa 0x24443d341fd8e26)) (q (w 0xbfc1b041fd83fa 0xb9646885d8842f 0x7f43ed87ff187d 0x7f6253847910c2) (w 0x1ffe2e7851314bd 0x54a412c1bf1049 0x974468886180be 0x966489840304b2)))) (q (q (q (w 0x179a45ac8d114bd 0xa8417b491185fe 0x258e4048d2a92bb 0x2e84365827717a1) (w 0x11c2365c0f112fe 0x7435e83a5124a 0x127c0d0856f0d96 0xce44c88a3d014a)) (q (w 0x1f541108353133e 0x1dc438980eb0f96 0x1e9c40d80f112c6 0xd4c4cf88370faa) (w 0x1b2e24e880b1362 0x2f4420888ad0955 0x19f434886cf073a 0x6cc33286690cd6))) (q (q (w 0xce451e80a5093e 0x258c1108499093a 0x202c4d8881b01e2 0x13b441b8353133e) (w 0x2fbc24686028cd3 0xcb424f828d0caa 0x19a4146c5ed1002 0xd4c24c89b109da)) (q (w 0x19a641b880b0442 0xd4c24c89b10519 0x7bc375428d8442 0x2f44616827b0742) (w 0x1b4433e86cf07aa 0x6cc00e86650cd6 0x29424f81a11742 0x1b2c19c898d147a))))) (q (q (q (q (w 0x1d9c3a88991051a 0x126424e879d0e12 0x3c44b180eb0442 0x267c40589b11036) (w 0x6ce334883706a6 0x462146c1590e05 0x14a21d0c11311e6 0x126c24b83c10822)) (q (w 0xeae1d589088823 0x2962294c5ed111d 0x1dc45a9876f0002 0x1cb43e786548cd7) (w 0x17c45e38755190a 0x19ac2a087690a52 0x363c3b0452984ee 0x200c4dd46cb8002))) (q (q (w 0x275c327c9210c9e 0xeea367c76907a6 0x25b21bdc37b0e5a 0x2dcc3b2438f871e) (w 0x73c182876d0a52 0x12743b189dd0ece 0x18a45a2472d8eba 0x1cb4484c51711e7)) (q (w 0x27743b3849d0ec6 0x19dc208472d8eba 0x2d4c62f8c431526 0x110460149218ed2) (w 0x57423c8455096a 0x3541b6827b0dbe 0x3d449087630226 0x24141c549218eba)))) (q (q (q (w 0x260402f805d0ece 0x10ac60189f3004a 0x25c0048479096a 0x124c4b88c02804b) (w 0x9623c8025096a 0x1763f6891d0ec9 0x2e2c5d285210ece 0x24945bd8744924b)) (q (w 0x3032490c4791242 0x11e402e85211716 0x303202ec7671242 0x11e402e8921174a) (w 0x23ac0ae805080bb 0x1b7c20584e51a3a 0x1664583859b0a7e 0x1d14294876504ee))) (q (q (w 0x1b7c0ad802480a3 0x1743a28277129e 0x2202012c7670dfa 0x71c17788d10786) (w 0x1442b789750a12 0x14a43b28513098a 0x1cb41a5845d0e8a 0x1d9401286fd124e)) (q (w 0x11e402e87450a52 0x2b9c37e40259242 0x176144828280a3 0x1db4314847900a1) (w 0x43b04025804a 0x23b2012c02500a3 0x9436542838002 0x1b2e3178ada804b))))))) (q (q (q (q (q (q (w 0x106c55c856f1619 0x23b65d1883c8e5b 0x1a541ea80671815 0x188410e86fd042a) (w 0x15bc2c0821b0942 0x174415387e91942 0x17b43b4871b0b9a 0x1dc40df85190946)) (q (w 0x7845c4471b803e 0x14242b786210696 0x24860df851908ba 0x180c0c283dd09ad) (w 0x1b5432e854d003a 0x7843388b9901fa 0xd2c1a7835505f6 0x135e2f68a510ed2))) (q (q (w 0x6344c780650d9d 0x7c3b884a3003a 0x2ee2301c76d050e 0x1da402183d308c2) (w 0xe343b2801f0ee2 0x18d401a80fe8d9f 0x306436a84590c06 0x56424488e90926)) (q (w 0x208c1c689d70d9e 0x12fc26b86210ade 0x73c49085c90b9e 0x1bf438d81bf0a32) (w 0x1db425187650942 0x3fe00f87710bda 0x1bf407f84c51241 0x1c6c00f87710bda)))) (q (q (q (w 0xac45140ff8eda 0x9c408b846313c2 0x2122249c0791196 0x124c3a244d78116) (w 0x250207fc76301fe 0x40c0f7838d07a6 0x5644748d810daa 0x15043c983290dbe)) (q (w 0x128c3b187691246 0x29432a41ef8bda 0x15bc12083d30942 0x1d945d48c771892) (w 0x6fc44786fd03de 0x128c2c785ed0ed2 0x127407f801f0ee2 0xe341e4882083df))) (q (q (w 0x21bc31586fd02b2 0x9400f858f0ed2 0x14a43b284c500f2 0x3fc3b181ef0e8a) (w 0x171a028c051093a 0x2f145b840c38186 0xd543f683d31732 0x29425086210946)) (q (w 0x1dc42f687610ed2 0x943b7800114b2 0x20ea07fc051094e 0x7be25084d1178a) (w 0x1da43f6849387a6 0x1dbc52c8771094e 0x15f40008761004a 0x3fc02887670af6))))) (q (q (q (q (w 0xeca028c2830ec6 0x91c27d40ff8952 0xa0e124836d0486 0x86a294cced0c29) (w 0x2df45ed4603954a 0x296407a87711002 0x1d74012876f0ec2 0x1d9c1a9800100a2)) (q (w 0x331a31ac0510eba 0x1b3e26285fb185e 0x13b440080010459 0x1d7433583530c6a) (w 0x6012876f00a2 0x229a012c5fb064d 0x384509405187ba 0x8b60768a7c81c3))) (q (q (w 0x1a137c63904dd 0x1444554432793aa 0x2cdc16b4635898a 0xca4042466b9272) (w 0x46406a8cdf015a 0x2ea042c27b00ea 0x25ba056c42504a6 0x28b2129c43f08e6)) (q (w 0x37c51646d588d2 0x168c68e46df81ca 0x201c08781da8b47 0xd5c07680f106b2) (w 0xd5e0d4885d1366 0x1f6a1acc80912fd 0x40451646fd8072 0x89c15f471b8212)))) (q (q (q (w 0x1c123a2c337107a 0xe43ce475d98ca 0x1d8e01c87988ec3 0x2a1a3b2c0390f35) (w 0x63c272853f0bda 0x144c2628c9d0f0a 0x1d9e49383030002 0x26f427283830ad5)) (q (w 0x11523b4c513098a 0x5c43b6c4411402 0x249c18180010666 0x14fc543476f8f0a) (w 0x17b43b781750ee3 0x100c18180010f0a 0x249c0f18509120a 0x1cba3b7c4c50a26))) (q (q (w 0x7c3ba8bcd15f2 0xc0c28984c50ede 0x1dbe26e8781124e 0x237439780cf0ba9) (w 0x7c3ba8bcd087e 0x1dbc27287690c16 0x2b6c28984c509ba 0x1e043b389270606)) (q (w 0x1b341d28834819f 0x110448285d50556 0x5d426e81e30d9e 0x2aac2cf858109ca) (w 0x33c3148cc70eee 0x1c7c28984c50ece 0x1da2067c92715b6 0x101c44546cf8336)))))) (q (q (q (q (q (w 0x1d9e1048a2b0b16 0x1dbe0678305124d 0x2b34050892f10c5 0x1b342208c170746) (w 0x2ff41d68af908aa 0x1ddc37f815901ce 0x1d1c28984c50e5a 0x2863b78781019e)) (q (w 0x1dd405086291981 0x24bc23440a195b6 0x31bc36643ad874a 0x144c067843f075a) (w 0x115c46f40cf898a 0x28428984c5019e 0x28423c87768143 0x28423a8775093a))) (q (q (w 0x33e06c88588143 0x1dd21d6c1570465 0x30f4031476f88ea 0x11d43f1406384ca) (w 0x1e9a3f6cadb0fc7 0x2be4505849d0892 0x167c27184e50fc6 0x144c2628aab0fda)) (q (w 0x33ac37188248fc7 0x27fc1808ce70b4a 0x2ada2d2c4c50a26 0x2c3a371c1c7127a) (w 0x5c400280010526 0x334068813c8fdb 0x20861a58b3881a3 0x315c1b880d105ea)))) (q (q (q (w 0x279c475803f0fda 0x167c2ee84e309ca 0x144c2628aab0b4a 0x239a3f6c0050002) (w 0x1d04228844b0c76 0x23ac50583e501a2 0x160427285b913ce 0x2aac00285a50b46)) (q (w 0x62068c513098a 0x156410d808107de 0x16044ff80d10ab6 0x20628984c51556) (w 0x2adc02f8b7705f5 0x41998081038e 0x1752040c7ed000a 0x3c10d85fb0882))) (q (q (w 0x2ac453b8a9b0ab6 0x16942c089ff0102 0x1428984c51556 0x2cc0ab87028103) (w 0x112402a805b093a 0x23ac50583e50866 0x156c27184e50b72 0xa9c173821b120a)) (q (w 0x1fb455d80810552 0x168c2c089ff094e 0x144c2628aab0b4a 0x11d45594081800a) (w 0x2063f185130102 0x110403c8b6f08a9 0x11aa068c74b02ea 0x11244aa8a0b088e))))) (q (q (q (q (w 0x5a401f849d01a2 0x2b6c2cf84e309ca 0x2aac2c08081173e 0x1d2a040c513098a) (w 0x13146bf40d18e5a 0x35c32f43ef8a26 0xfbc51645a38576 0x1b2a1f7c4c511ce)) (q (w 0x322231dc081094e 0x2dc473465f99a2 0x1b3c1068209098a 0x341c51646cb800a) (w 0x197c36782090d96 0x144c2628aab000a 0x15ac5a346cb8102 0x18ec23a86ca8ad7))) (q (q (w 0xb9423a863a8d97 0x20428984c50786 0x131442886cb0012 0x20636580810a26) (w 0x2e7c5a786db0cbd 0x144c2628301037e 0x28b2365c0d10c77 0x2d1c30588e71afe)) (q (w 0x10fc5cb858b0412 0x18ec23a887b0892 0x1b3e2628513000a 0x20400f86cb0f45) (w 0x131455586cf000a 0x170405080810a26 0x2b0a040c0a10102 0x112450582a9088e)))) (q (q (q (w 0x2e7a224c513098a 0x2417245a58b4a 0x213411b819b0786 0x144c2628ab1137a) (w 0x8dc22b819a85cb 0x1b2e0028ab1137a 0xc8448982090ad5 0xbbc482839f001e)) (q (w 0x144c262892705d2 0x1c12174c71b000a 0xba441442ef88ee 0x41c1c382ef124e) (w 0x1b2c28984c50e36 0x1b2c58f833e85d3 0x144c283839f05d2 0x221c3d842ef898a))) (q (q (w 0x68417784770e9a 0xbbe28984c50a12 0x112410489131309 0x144c26284e5168e) (w 0x2c7c5db4321800a 0x17641048912870f 0xfa41c386250ad6 0x11d456d8b350642)) (q (w 0x131436582e905de 0x28404080050a26 0x2dc55b83ee85d3 0xbbe104820d1226) (w 0x144c26286250ad6 0x18ba190cadb000a 0xc821c3c799003e 0xbbc5a3432187d2)))))))) (q (q (q (q (q (q (q (w 0x13141c386250642 0xbbe002851315b6 0xb92190c5bf150d 0x18943cc4449800a) (w 0x17f41f746cb803e 0xf0c1e6856b041a 0x142428381c711a2 0x2b6c365844905de)) (q (w 0xbbe0028513098a 0x15ac561820d0bf9 0xb941e183cd0896 0xb9c28984c511a6) (w 0x13b423c862f1a02 0x141c00282ef0992 0x13142898509038e 0x11260fe87b487df))) (q (q (w 0x2d1c2b583e905c9 0x144c26289130412 0x2dc22585d485cb 0xf0c426856b041a) (w 0x142c2ec81c305ce 0x11e43178d0105ca 0x131426484ed07de 0xba400282ef0a26)) (q (w 0x1e6205bc0a10102 0x2dc00f81c388f2 0x20400282e905de 0xeb421940b78142) (w 0x16c42728d190b02 0xdc2106c4c51a3a 0xa9c19181c701a6 0x34e4ff821b19ee)))) (q (q (q (w 0x4f436981410dc5 0x8342ee88e90466 0x156c27289e711d6 0x112c1c48c6501a6) (w 0x1c14395838308a2 0x14289825f098a 0x1dc455840d388f2 0x1400085ed01a6)) (q (w 0x2d1a069c25f0892 0x1400084c50ee2 0xe8c3b68014827b 0xe0c57c86d3156e) (w 0x138c2728171007e 0x13142f6813d0ab6 0x144c12f84490666 0x34c4d680050002))) (q (q (w 0xfe04080a1016e 0xfc5d485a50c75 0x119c32f403f8142 0xbcc17c85d10f16) (w 0x146c5c581bf0602 0x146c23a8b8a8103 0x7c5da87a28143 0x343205bc62f070e)) (q (w 0x18bc05b82cf0456 0x434128847904c6 0x1e2c2e485d10142 0x9742a483c31226) (w 0xc045c580810ade 0x28628d803f1236 0x86c0cf83171969 0x15a407e80cd1202))))) (q (q (q (q (w 0x2ef40fc81ff00a6 0x2c9c0df810d0142 0x974489878b0ba2 0xc0428d803f0102) (w 0x2c40578bae80a7 0x334599819f13de 0x241c08587911202 0x286040810d04a2)) (q (w 0x3354018802f0269 0x3f40a3814305da 0x119c08682510142 0xc045c5808100be) (w 0x11e4317402f8a36 0x24040cf83011862 0x2ef40fc837301fa 0x6fc180810d005e))) (q (q (w 0x146c5c580811236 0x208c5d387e900be 0xfc18081bf00a6 0x18bc415402f8a36) (w 0x8f439740538a36 0xccc30440a19b02 0x2c606c884a815f 0x20ac2f68a870001)) (q (w 0x1e142a0851b0c5e 0xfc01787790f02 0x7c0f6882a816f 0x522066c03f0a36) (w 0x3343b740d39496 0x4d623c802f016e 0x2dc066814d0ee9 0x1de205bc02f021a)))) (q (q (q (w 0x18943c280010c02 0x146c58585e10606 0xbc09a8781007e 0xca44e1402f816e) (w 0x1de437f815912ce 0xc144d78777016f 0x1e0401787470ef2 0xb244cb40cd807e)) (q (w 0x18940eb825316d2 0xc143ba82050eee 0xfc01787470236 0x11a2066c0cd0f0a) (w 0x15743bc4135820a 0x1d1c03c8781007e 0x209ec777005e 0x1d1c3c08895016e))) (q (q (w 0x4f44b48785005e 0x19da05bc03f019a 0xc8415d40cd866a 0x1c1c23c8b02827b) (w 0x1cdc01e838b07ca 0x1554284414188f2 0x33841ad85db00aa 0x71c08181e1105e)) (q (w 0x12d20a1c5cf0ba6 0x12dc0a186bb1736 0x1ba40ac847915f2 0x5043838cdf0882) (w 0x2dc01f86010666 0x2d5407389508283 0x415082ff08f2 0xbc05b803f0282)))))) (q (q (q (q (q (w 0x1d2c391879a8283 0x26dc06a80011126 0x189423c81d70236 0x2dc01f814103fa) (w 0x224c3d14141805e 0x5e44674143803e 0x7f423c8333028f 0x1d5c3de80010286)) (q (w 0x28b408189428287 0x24b445988bb1022 0xa84086870f033f 0x67a0a1c14305fe) (w 0x67e15082ff021a 0xbc01f81410285 0x1c6c36a4141816e 0x11d421f8af9007a))) (q (q (w 0x10fc23a803c8287 0x8ae24e87a2841b 0x50405b87b10286 0x9dc61587c08467) (w 0x7c4e54251912a 0x8cc128c00104a2 0x94e01f80b705fe 0x442172c38f116d)) (q (w 0x106c17280ef01ae 0x2bc24585410162 0x31c424d86988223 0x200c20842e581ae) (w 0xb942a080b10226 0x2bc55f848b0222 0x1d2c00f875b015f 0xfc12987530e9e)))) (q (q (q (w 0xbfc0008233005e 0x2c605b8143016e 0x44620d807914cd 0x2dc01780a702c9) (w 0x5961028000814f 0x29c119843f0221 0xabc12880a788ea 0x1e9a088c03f0466)) (q (w 0x46c3a54253912a 0x1d2c3a980ae85cb 0x8cc05382e50eb6 0xbc01f81110e9e) (w 0xa840738aa2815f 0xd840cf810a8223 0x444005800901d2 0x2c405380af0002))) (q (q (w 0x29e05b802f007e 0x1d32057c19f0e09 0x2dc0578001112a 0x5040538233005e) (w 0x7c0a18798805f 0x2dc057802f0f6a 0x1c12017c141014e 0x1ea2053c7770c22)) (q (w 0x26c44540af8e6a 0x22418d8bb70512 0x2ea058c157010e 0x1543ef8cf7045e) (w 0x1b4c63281c7012e 0x14fc38281570162 0x116454384430882 0xde42df80d5173a))))) (q (q (q (q (w 0x1cac3a4896b057e 0x2bc3738179055e 0x46c22483330a2e 0x1e6401787770f52) (w 0x2c60e7803f014e 0xde45db80d5154d 0x1d24213842d057e 0x46c22483330162)) (q (w 0x29c3cc80af0dce 0x1ea40bc81cf005e 0x145c47a40a7807e 0x286c63240af8602) (w 0x2bc66780810e0a 0xc040df872b0a2e 0xbc3bb80a70e9a 0x2be3ae8776814f))) (q (q (w 0x22ec459892d0e09 0xbfc150872b015e 0x2be3bb80a70002 0xd844a180e31975) (w 0x405782a105fe 0x4fa053c777014e 0x242401740af9166 0x2c624e80a7814e)) (q (w 0x115205bc58313bd 0xf421f813503ea 0x1dd423a843f0dfe 0x2d6c03540b18162) (w 0x35c06c80790a06 0xe7c286410b8232 0x5e408541118b02 0x1844383410b80f2)))) (q (q (q (w 0x13b410280010216 0x50605380b1007e 0x115447480e506e5 0x30dc37d810708da) (w 0x50438b8475087e 0x42c0b241418162 0x13b40a0879b0e96 0x15a201fc0a7007e)) (q (w 0x3f408180811436 0x145c3938ccf0e06 0x2c40df8301005e 0xbc28b830111ea) (w 0x29c24e803f0162 0xfe1998748805f 0x3282040c6250bc1 0x8ec2b640a78376))) (q (q (w 0x50615289f08163 0x114a0a1c59f09c9 0x19aa0cfc43f08ea 0x90c07c41c78326) (w 0x2be4072872e81f3 0xaac56141f591ba 0x105c284422f8bf2 0xc12119c0590436)) (q (w 0x75c4b48adb16ba 0x26b401782d90c4a 0xa540e842a588f2 0xaae5ca84bc83a3) (w 0x18ba172c9d50c7d 0x193425542e78b3e 0xbb60d184d085d3 0xbbe1a986c906d9))))))) (q (q (q (q (q (q (w 0x141a18bc00f177d 0x116c2e784410fde 0x2b4c102431b88aa 0x2acc284845d0b3e) (w 0xdcc0f4851715b2 0x1b4c3598377145a 0x228c3a641e98fce 0xc8624e8a38840b)) (q (w 0x116c1bc8389040a 0x7a44d580e9087e 0x7a604187e7071a 0x1ea43d889c30891) (w 0x145c2ed83150642 0xb545b58a5f0652 0x174c2e7843f0ffe 0xb644d580e914de))) (q (q (w 0xc560f487e7005e 0xddc516851714bd 0xbc16c81e9062a 0x28da0f4c0830fce) (w 0x144c0f480090716 0x23dc17689c2862b 0x1ec408d82770892 0x1eb43a687990f52)) (q (w 0xc842898517005e 0x1f9c21f831507aa 0x2a8a176c9a90a26 0xc5607384550ba6) (w 0xe2c1f580550fbd 0x115422d831b0b9e 0x1b9c00480e702ae 0x1e6407a87051aa2)))) (q (q (q (w 0x7a43f3802f0e9a 0x1b43f3832105da 0x139430582e680ab 0x115416182cb1586) (w 0xb0e26285e70bc2 0xb9e2c0833f09c1 0x7ce2e9844f03e5 0xc6e22d82cb1379)) (q (w 0x18bc19e81f30c29 0xc6c2278a350436 0x172c2e9844105ce 0x25d448281c50586) (w 0x179c2f08055098a 0x1560f4801305da 0x716493833f0635 0xde41028ac11471))) (q (q (w 0xe941d18441038a 0x10dc02a838d03d2 0x26a451b802f0fce 0x1154165876880ab) (w 0xcfc27e84410412 0x131452b83a300c2 0xc6c4d6810d0106 0x2062898081124e)) (q (w 0xffc25a815d05dd 0x144c04085d912ea 0x26b43f3802f098a 0x15bc5b6408180aa) (w 0x176c2ec80610a12 0xf0c1f284b3005e 0x115422d85cf0716 0x17b404089ad01ce))))) (q (q (q (q (w 0x129c3f382a50892 0x2ffa0e2c00900aa 0x71400041e980f2 0xb54649802e838b) (w 0x26ac0748a6f0ba6 0x26b404181c5145a 0x2daa02ac00100aa 0x20e4d580e914de)) (q (w 0x1f9c0408055062a 0x5432940558002 0x3a651c87988103 0x1e8a040c0190101) (w 0x10d20e2c0e90e5a 0x243318137010e 0x8162f9832483e7 0xba152c3fb0649))) (q (q (w 0x1d32161c5ed16da 0xbc23a879903d2 0x2c420f4c05508f2 0x2bf40c98cc70632) (w 0x71e2628635038e 0x1cac165c8b30001 0x32d2176c05508f2 0xc0c05382ed01ce)) (q (w 0x16ca053c0010a2e 0x59c1e183fd0162 0xbb435582810b06 0x29c2e880e705a2) (w 0x17fc0f48303038e 0x145c23a872b0002 0x29e02a84790f62 0x188c1818aeb0235)))) (q (q (q (w 0x1ec405384491656 0x11e423a87990002 0x177439d40a780aa 0x2b1c02a80010163) (w 0x14c00041678002 0x29c2c7805508f2 0x270c680405382ce 0x11242c784ed0c5e)) (q (w 0x29c02a847902ce 0x77e0b881de838f 0x39c0e3832905ae 0x14c3a6807904ee) (w 0x29c02a84790002 0x71e2b782c280a7 0x174447b81a10a12 0xca40e9817105aa))) (q (q (w 0x1d3407382770bbe 0x112405380530606 0x402a847902ce 0x14c181874d0d02) (w 0x1540008479014e 0x142c12c850880a7 0x59e24e8052814f 0x92058c0b1158d)) (q (w 0x86c22082a30646 0x2e142c182e71166 0x28e426286351572 0xbc16c84750e4e) (w 0x145c02980550002 0x11d40e2402582ce 0x14c25380550002 0x71423a874a838b)))))) (q (q (q (q (q (w 0x960b38055004a 0x25841048211016d 0x14c01280010606 0x59e0738cb6816f) (w 0x940008303016e 0x64c0a18ab8816f 0x44158053098a 0x9405b81438a36)) (q (w 0x7161a2862e816f 0x18bc1d28c311459 0x2ef428581ff17be 0x32dc0dd82550b0e) (w 0x71416841e981ce 0x7a42e880e7038b 0x44158303094e 0x14c05b80250a36))) (q (q (w 0x846073800083d3 0x71655585d1038a 0xc0c02984a703d2 0x9428d80011056) (w 0x22fc4ef4025816e 0x2aac10885d102de 0xc0c4b0851b00a6 0x59a05bc1430002)) (q (w 0x418180b70b06 0x71412e8166816f 0x146c181882b016e 0x9402984a70002) (w 0x2de00a8316804b 0x71c55c847501d1 0x9425380550002 0x11d43d3402580a6)))) (q (q (q (w 0x4058802500aa 0x96029849d00aa 0x343a029c57717dd 0x217417087030696) (w 0x75429b4055852a 0x202c08c83311362 0xd4c42083690656 0x2ba401740b1852a)) (q (w 0x1c41d440e9804a 0x34441208ba10287 0x2cac3118305039e 0x9415782d909da) (w 0x92c5da4167805e 0x94429b416f8486 0xda4198832b02de 0xd4c42081670f46))) (q (q (w 0x13b407480ed01e2 0xbc3cf8727052a 0x70c01282af003e 0x3a601282af003e) (w 0x7220b3c3dd14e9 0x161c48281e31a36 0xabc01782d90806 0x137445a41c3804a)) (q (w 0x2b0a0e2c4c50012 0x28620e3c4410bee 0xab40e381750ac2 0x442c58213038f) (w 0x7140cd81e3191e 0xb6455d8c590386 0x94157801f005e 0x325a0e1c513098a))))) (q (q (q (q (w 0x162c59e85d904b6 0x756221822e838b 0x241410d81c10796 0x6540e284030b0e) (w 0x1774396874b0f1e 0x144c26287270386 0x1e642e087a31572 0xabc00f80e908f2)) (q (w 0xc8c02a41c3804a 0x161c482821b0342 0x1c9c0178403080e 0x7c23c87991572) (w 0x144c4648025055e 0x70c4de844b098a 0x7c068405581d2 0x8ca068c025055e))) (q (q (w 0x3442438059197e 0x1e8c0e188c900aa 0x11e43cc8ab90b82 0x1c9c07484c50a26) (w 0x11d401282af003e 0x166195853680ab 0x346012886d005d 0xb642f086490bc9)) (q (w 0x15401282af005e 0xaec0b7805881d3 0x1e7c3d1860d1196 0x116c0cf80d500b3) (w 0x7c017829509da 0x9402a8d59055e 0x1641d2806c82df 0x18542e5845501aa)))) (q (q (q (w 0x28b4021816f14e6 0x7c017829509da 0x2be40128d59055e 0x16626480d100aa) (w 0x1d2c036c5751195 0x173c21f8c8f0f46 0xabc00f8009007a 0x2602a8d59004a)) (q (w 0xbc0048c9300b1 0x1c12004c0d10342 0x1ec421f81f5026a 0x2407486250d96) (w 0x1546ac8025055e 0x137463786d28013 0x1ea4493830505d6 0xb6407486250d96))) (q (q (w 0x15401282af005e 0x354452846880b3 0x35643de88dd03ea 0x7c3cd843f00aa) (w 0x71a068c025055e 0x162c46882130022 0x1b02074c4c50bb2 0x342410d81c103aa)) (q (w 0xbc16c80e90b0e 0x43401282af003e 0x144c26280551ab2 0x28b200fc4dd0f1e) (w 0x137400f82eb18de 0x3444938ab9060a 0xabc01782d900b2 0x2402a8d59004a))))))))) (q (q (q (q (q (q (q (q (w 0x1af409a87128013 0x11d4004845501be 0xaea00fc20d087e 0xbc14a833315da) (w 0xba00fc025003e 0x1e9c0128333106e 0x20da004c01f0012 0x19cc051401f8666)) (q (w 0xbc582802480ab 0x12444e340098012 0xbe24e8448804b 0x16619b8c790c09) (w 0x33e2051c3030001 0x17f2068c6dd118a 0x25cc00040df863a 0x1c406c811481d3))) (q (q (w 0x287415e8000821b 0xecc61483790996 0x171c21f8593071a 0x106c25584950bda) (w 0x1a1c37d8499093e 0x1d1c63880c70192 0x28bc08c807112fe 0x5be43e81130ea6)) (q (w 0x30d435980e519d1 0x2f4059842d012e 0x5bc3ab8289144e 0x55c3a381a70116) (w 0x31c4462897f017e 0x464089806500e2 0x28bc37d887d0e2e 0x258c000416f8ea6)))) (q (q (q (w 0x206c56389b101e2 0x15fc405899f106e 0x175c3a987470612 0x2ec51d807e833f) (w 0x2cc02b8b5e8383 0x2ce0f5808b1116 0x70e6c0823d0d65 0x1a540e2c8ed0429)) (q (w 0xda424f847f092a 0x1bec0ab81c30652 0xe3445680d10ea6 0x25c43041c3874a) (w 0xff420281c0838f 0xd2c13181c711a2 0x3fa0e0cb3910fe 0x4073845b06f2))) (q (q (w 0x221437d81570382 0x129c0e1874b08f6 0xe34004875901a2 0x46401580da81ff) (w 0x2f3c3258c71076e 0x33a43c440db93ae 0x2f4c0e1c0b5070a 0x264421f86b3010e)) (q (w 0x36c3a5839f074a 0x12ac209875301ce 0xe34068815701fe 0x70c50240db8002) (w 0x180a0e1c157010e 0x1fc09388fd00ba 0x70c0ab87170d66 0x176205839f074a))))) (q (q (q (q (w 0x49e3a581c11109 0xe9402e80e50ebd 0x3440ab80db024e 0x12ac43a8757071a) (w 0x1bec004875901fe 0xc24104852a80bb 0x39c56384670b42 0x67a06dc43f1352)) (q (w 0x11542d0846712a6 0x36c185843f02ae 0x61a07fc5d70e2e 0x19944bf80c7169a) (w 0x19b4338863f0cb6 0x1a41958c3d0c7a 0x159c438828300e2 0x406a81190226))) (q (q (w 0x1c5c3a980db01fe 0x34402e87510bae 0x1d2c3ad86fb071a 0x280c40a40c7910a) (w 0x19dc31c87cf0d8e 0x27b44f585910caa 0x103401580c10952 0x46408b82190836)) (q (w 0x36e14183b70772 0x1f3c36380030aa1 0x195433b8c710906 0x27ac2c8840d0826) (w 0x43c43a84ab13da 0xd2c59c80008007 0x11ec2338153143a 0xecc1bc845b02ae)))) (q (q (q (w 0x129c06a80030952 0x1bec06885d703d6 0x1d4406380db0506 0xe3a9838d00ba) (w 0xc1c688ad02dd 0x1b1c5a6855081a3 0x19dc333897f0f9e 0x164420684130caa)) (q (w 0x21d425589ed13d6 0xa0c001811301a2 0x31c06d806900e2 0x1d4c1c6805d0ea2) (w 0x1764d080008007 0x1d1a063c3330421 0x34607580f5042e 0x54a06dc8c70001))) (q (q (w 0x207fc1550256 0x39c05741279176 0xf4c4eb86a4815f 0x15e44e8859a81cf) (w 0xa5c4e185a28257 0x5562f68891065e 0xa6406b811d0195 0x18e432c84a108be)) (q (w 0x4ac0aa86710cea 0x17b444880e7075e 0xdb2065c4a300d2 0xe43ea40e7930e) (w 0x556113891e823b 0xdbc543821f1871 0xeea0b7c3311746 0x20e0c051082a)))))) (q (q (q (q (q (w 0x62c00041c78682 0x75616780008317 0x20f4c2d30001 0xb4400041f58fc2) (w 0x85e17f8000841b 0x2117c2d50001 0x38c000423385ae 0x37606e800081c7)) (q (w 0x2128c2c90001 0xbf400041918322 0x966150800084ab 0x212dc2a30001) (w 0x64c000425d8676 0x65e0cb80008327 0xc2a0ccc1990001 0xabc18242a1855e))) (q (q (w 0xab615783068547 0xd220cdc2af0335 0xd1400042bd855e 0xb261a180008587) (w 0x2167c82b0001 0x230c00042d19156 0xb56458800085a7 0x216bc3610001)) (q (w 0x26a400042e1929a 0xbae4c8800085cf 0x2176ca1d0001 0x271400042ef93a6) (w 0xbfe536800085fb 0x20b1c1630001 0x25240004303949a 0xc1e1578728860b)))) (q (q (q (w 0x2185c8570001 0x20740004315962a 0xc6639d8000862f 0x218dcbd30001) (w 0x3174000431d9172 0xc8e40880008643 0x2192cc510001 0x2dd4000433b958e)) (q (w 0xd066188000867b 0x21a1c9670001 0x1f940004345889a 0xd864db80008693) (w 0x20f6c1ed0001 0x2aa40004005800a 0x9861308000870f 0x582016c02d0001))) (q (q (w 0x1cf40004161855e 0xe3e4ae8000855f 0x21d6ca550001 0x244400043af96d6) (w 0xfbe33580008787 0x20a0c1410001 0x18d400040e181c2 0x20e041800087fb)) (q (w 0x2068c0d10001 0xa943104001815e 0xfe41dc40af8bda 0x175c03b42a587ea) (w 0x3f436043ff8b1e 0x101638184038206 0x21d20bbc0d902ed 0x12646258543092a))))) (q (q (q (q (w 0x11e460d4407893e 0x1e7c26484070f32 0x16ac3d385710b1e 0x1aa40d68674880f) (w 0x2a3c1018485094a 0x1e7c42e893716da 0x6b61a98571052a 0x6b442e84f10155)) (q (w 0xdf44bb41ad86a6 0x2a3c53e865500e2 0x126424f8295133e 0x31845da82730ae2) (w 0x3582101c3530ae2 0x8ba1bec015001e 0x33212ec25b04ba 0x5fc57740cd865a))) (q (q (w 0x105e2b88ad082ff 0x1b0c31f84610aa1 0x245431e86750f9e 0x13cc0d7829b07a6) (w 0x20042be82e305be 0x1ce456441af933e 0x2d62216c83b107a 0x1ae4252443382b2)) (q (w 0x10d62e384830d2e 0xa4460f8af116d1 0x1e9c4ed87848523 0x11363da844b8e26) (w 0x3a2227c00502c9 0x115612c82550586 0x9a22fc17317f1 0x190c13e80950832)))) (q (q (q (w 0x1a7433c8647145e 0xbf2013c43d0d2e 0xb0c10888170b96 0x18c485863e812b) (w 0x46420cc0d901ae 0xf842a8443d80f2 0x1b1c1998607150e 0x5cc13289bf0cee)) (q (w 0x265221ec5ed087a 0xb141d480d71406 0xdac21e80790232 0x94e2ff879f04a6) (w 0x2ed221ec49f0ca9 0x93442e446784f6 0x110405b424d8496 0x17c44c40b78886))) (q (q (w 0x156c0cb84ea80bf 0x110e108845a8883 0xe861d08271189d 0x48410d824109a1) (w 0x12743a681590272 0x1c5c3a9839307a6 0x31c17781970df6 0x221419983290bae)) (q (w 0x5f43a344698e9e 0x10b2236c0050a22 0x128c3a98a4708d2 0x11a630f8885093a) (w 0x1274251857d0925 0x1d4c23488010726 0x11b41a14469910a 0x1d4444283290666))))))) (q (q (q (q (q (q (w 0x1d4c0ac842d08d2 0x1d3425186fb110a 0x7141b4446d893a 0x11cc21f8946838b) (w 0x56c25a448781d6 0xecc462840b0df6 0xe342298379076e 0x121c239843f08de)) (q (w 0x11bc236874a88df 0x90429b887688db 0x86c02187470afe 0x8d409086b3000a) (w 0x8f41778343006e 0x31c199813f0272 0x1c5c3a98329065a 0x223c37d842d0ea2))) (q (q (w 0x1d4c2f684a308d2 0x221452784a70bae 0x11b43ab846f0e96 0x190a1a1cafb006f) (w 0x65c11744698092 0x88c4df843c88db 0x320c1b7848d0916 0x17b4199883b150e)) (q (w 0xdc3a68753087b 0x86c12080cc88df 0x1a540908235038a 0x123409c813f0782) (w 0x27441b644878932 0xf6c32a849386aa 0x121c43584ab16e2 0x1d4c2f689bf0932)))) (q (q (q (w 0x1d342eb82ef0e2e 0xfc42378211006e 0x122c34a4487986a 0xca441d81c5091a) (w 0x1d4c61a83f1090e 0x1b721f8c0370e9a 0x98c05c8487941a 0x4194836f013e)) (q (w 0xfac1f282fd0d66 0xbb41bc8383070a 0x1d3421f871707e2 0x1d2c23782eb006e) (w 0xde450640018686 0x1d2c01b874d05da 0x40ab86dd0686 0x121c3a6400188de))) (q (q (w 0x4146434385806e 0xe140ab81c30d66 0xf340918aa706f2 0xd0c3a582eb0002) (w 0x637d846f0422 0xc37d8593033d 0x1d6c01b874d087e 0x61a1874b0002)) (q (w 0x532001c43f10cd 0xde00087590e2e 0x128c1aa8bef0c09 0x1d2c05286210942) (w 0x1d442b885ed006e 0x41600087590012 0x114c091c3790769 0x10a446280b70726))))) (q (q (q (q (w 0x12dc259815b0816 0x1d2c004875117ca 0x1d643148479006e 0x4143ab819f8002) (w 0x10dc0688b3e820b 0x414063833305ce 0xdc3a580090ea2 0x31e000875908f2)) (q (w 0x56c2d4894f0db9 0x18940cf84b70eae 0x243a880c703fa 0x1bec000875908f2) (w 0x601b874b15f6 0x30fa01bc2170675 0x13c5d840c788f2 0x86c0cb82d281a3))) (q (q (w 0x41610b82e10586 0x4fa042c41f0109 0x1daa0cfc08701c6 0xd0e2b8812b16ce) (w 0x1daa1c2c80506d1 0x1fda1dac9d10486 0x8ba1e6c85d0096 0x9146b643e581aa)) (q (w 0x3102122c36906de 0xb0c30b43eb82e2 0x56c04a43f18c4e 0x24cc3728703012b) (w 0x25437944378f46 0xe407a8af30e22 0xc643138625086e 0x148c20387a2812b)))) (q (q (q (w 0x189423c879d0bc2 0x2c143cd87a50012 0x17d453e4407812a 0x60c1a9899f086a) (w 0x316c2538c4115ea 0xa5453c84c10f3e 0x18fc61e83688307 0xd4c21ac79f133e)) (q (w 0x4bc53c818306fe 0x1d9404a82950982 0x33243d1412f880e 0x1854309853f0c4e) (w 0x14dc1268b6d0bd6 0xcac1a9886d079a 0x1e7c14a8c5b0652 0x90c1e684348307))) (q (q (w 0x364436859d06a6 0xb6409781830576 0x101c3b28295039e 0x2562038039012a) (w 0x226c30989971691 0x25a41518318825f 0xb6408d87a50c4a 0x2f8419d4183812a)) (q (w 0xacc372424d80f2 0x93413b82750f46 0xc2400087650e06 0xb6404a81830bae) (w 0x308a126c0950236 0x18fc031427581ea 0x3940e142a3940e 0x1f5c05285728387)))))) (q (q (q (q (q (w 0x17b4447857114c6 0x101e2b88d568567 0x11a221ac3250001 0x861dd83b30042) (w 0x18ca21bc3530369 0x60a234c0ed01e2 0x11be0e7825f0bae 0x11bc000824f0129)) (q (w 0x4bc1948146812b 0x1e6c4b48479042e 0x28240008b910a3a 0x25631180950eea) (w 0xa8a0a3c04d1329 0x35c1838bab1216 0x73c004879d0f3e 0x97c0b243079196))) (q (q (w 0x2543cc81cf060e 0x97e3118318812b 0xb3e2918623059d 0x450488370ee9) (w 0x35c0894307812a 0x30f4338863f12fe 0xcac1988d110482 0xb3c46683070286)) (q (w 0x1dd431187270f3e 0x25604a80011412 0x243ce85710fe9 0x50e04a87a30002) (w 0x9dc004891f0f39 0xb3e00080950f46 0xb3c29f820b0c2d 0x189404a81d708f2)))) (q (q (q (w 0xcea0a1c1430f32 0x80a105c1430146 0x1e8c004879d0f3e 0x1b92167c20b012a) (w 0x100c0728c9b15e6 0x1dd41808c7301d6 0x1c9c381885f059e 0xc044b442cf8286)) (q (w 0x1e640d68775060f 0x2543d18143059e 0xb3e10580090f3a 0x21a2237c5630a51) (w 0x1402243c727114a 0x21a4243840301aa 0x1e7c10187750e4e 0x243ce87030416))) (q (q (w 0x50c29080950f46 0x50c167852108de 0x312c2a180d28407 0x1e7c101879b0ae2) (w 0x243ce80950f46 0xc1c3cc42038416 0x80c0d687750286 0x1e8c004879d0416)) (q (w 0x9343ba4095812a 0x50c409880c8287 0x50e313877506a6 0x232c06a8c911725) (w 0x93c54c80010bee 0x3320d6c28d0c4e 0x1a541e081c50926 0x7162f687a10932))))) (q (q (q (q (w 0x2101c5d10419 0x336c00041938326 0x1b9c13c894e8417 0x2172127c7b10f56) (w 0xc3451240f981f2 0xd3c136867684f3 0x9940f8836906de 0xa361fd850e83e3)) (q (w 0x31b2167c5bf16da 0xf6c282430786aa 0xd541b1891f0b36 0xd8e2b88407121e) (w 0x11be20d85411521 0x202243c0090f39 0xcec3894493873e 0x129631488fa8937))) (q (q (w 0x7ba259c08d0fbd 0x17b4310857d0af6 0xfc62af83f0896f 0xbea25ec17105dd) (w 0x4a418f828f12be 0xabc09d80dd005a 0x12f2094c2c304b2 0x9dc46589a501aa)) (q (w 0x11dc24d82550002 0x57438982c31af6 0x95447f80ba851f 0x1c0402d805700be) (w 0x49423884ad0936 0x20c418b8445163e 0x5740cf871b04b2 0x203a02bc7130586)))) (q (q (q (w 0xabc094802d04aa 0xa3c02b837d011a 0x9640ae819f0e36 0xb638982c30b1e) (w 0x203c22a83410e01 0x28a202bc25904aa 0xdb408b81dd0696 0x9ec02b800100e6)) (q (w 0x1c4c12c802d0dae 0x115438d8320805b 0x15e22e844f0002 0x7d40d0834b080d) (w 0x163c22a871b071e 0xd2c38d81f480b7 0x9dc194836d01d2 0x1c2402d80010d02))) (q (q (w 0x15e2c7825900ae 0xc340ec822506c5 0xf9202dc27706da 0x3ac38d81130332) (w 0xd2c02d81a105f6 0x1c24340832906da 0x413b8165089e 0xb4382805704aa)) (q (w 0x163c389825908ba 0xe401b8710805b 0xb6389802d0e06 0x5943818bb30e09) (w 0x282455780010236 0xd144604037842e 0xc541f88317063a 0x15e06a86270586)))))))) (q (q (q (q (q (q (w 0x98c2d985851465 0x2a8429d89a50816 0x5c41768379067e 0x1be41618d1f05de) (w 0x1c0c2ab80d50002 0x59413087110072 0x96406a80570e0a 0xdc38880010072)) (q (w 0xb438780011196 0x216c10d40578e26 0xb44192818b098e 0x111c17083210586) (w 0x203c22a87010202 0xe4381805704aa 0xb438780370e22 0xb612c87130df2))) (q (q (w 0x32a01bc0390ee9 0x147c3fe405780e2 0x14fc478883c80b7 0x2b9435e837115a6) (w 0x1ce5058377145a 0xde4451838d0b4d 0x28b4039851f0002 0xdc46a186f880e7)) (q (w 0x1c7a039c0730296 0x46c0c1873f1412 0x128c21640cb8072 0x4a625388f1024b) (w 0x67e36889650001 0x32c35e86ad0251 0xdc403986c10706 0x14440cf40cb945a)))) (q (q (q (w 0x4a61bc8a2d0a3e 0x31a065c0cb0715 0x32c51680c78c52 0x4a441f8ad2833f) (w 0xdc401c86bd11e2 0x4a40cf873e8253 0x32c1b880730d82 0x32e398816480e7)) (q (w 0x1bba094c4990aa5 0x1cbc4fb812907b6 0x27ec62082270982 0x1b4c35d83790da2) (w 0x2744423419f80e6 0x29741b686210932 0xe2c2f5849f07aa 0x1cbc0cf84ed153e))) (q (q (w 0x1cc36986c10d5a 0x2b841db419f86e2 0xe3400d88a30002 0xddc516850b141a) (w 0xdc40b58a0b06f2 0x5920fac0730da6 0x7d428c8001007e 0x67c35d8379145a)) (q (w 0x19f201fc0730da6 0xdbc13e867b0e72 0x1ab4397831111e2 0x1534620822706e2) (w 0x28342608af513f6 0x1b4c35d86d106f2 0xfc36880cb00e6 0x1cc3698379033e))))) (q (q (q (q (w 0x1274369403f8d76 0xfc0cfc0730197 0x896004888c807f 0x2b94112819f0d81) (w 0xfc28e83771416 0x7d20cfca2d06e2 0x7d601f8a2d0a22 0x3646388c1d0c85)) (q (w 0xf0434c822f01ae 0x20f4246848b0652 0x14fc06a849f10d6 0x1b4c0fa86d102da) (w 0xde4505837100e6 0x2c7416342258d5a 0x5b416280eb0612 0x67c000837102d6))) (q (q (w 0xdc40b68a0b03d2 0x122c2f78684851f 0x36432186c70782 0xe5c209828f01ae) (w 0x4451853b0722 0x1b441128ad30a3e 0x1cbc51680d503ea 0x1cc36983790d5a)) (q (w 0x7d61b8803f0992 0x147c1458b7f03f5 0x6c0b588cb0002 0x282c1bc8a2d141a) (w 0x1cc369803f06e2 0x164c184407383ea 0x30415181e90df2 0xe5c46582c501aa)))) (q (q (q (w 0x421f88a3071a 0x245c65288a90da2 0x1ab451680730e86 0x5b4505837906ee) (w 0x67c3ca803f06e2 0x1ce00087fb007f 0xfc1ec811b0d81 0x2da2039c6bd00e6)) (q (w 0x2e8c094411b807e 0x133c1d882e88253 0x13044fb84810252 0xa2c0fd85190da2) (w 0x352408c801b00ca 0x5ac0b4872f145a 0x1cc356811b0da6 0x1af401f83d90d76))) (q (q (w 0x1b4a00dc03f0fd6 0x2824366849d0306 0x6c36088a90e7e 0xfc1ec8a2d00e6) (w 0x11e4065401b8d7a 0xfc01c878708a6 0xf141e883cb06ea 0xbb2039c6bd0036)) (q (w 0x1cc360811b807e 0x232c20c86d08253 0x13a4000899d02e2 0x1ab4516805b0aae) (w 0x30f202dc03f06ee 0x130418884811496 0x14643c586cc82d7 0x9140b58c2d0162)))))) (q (q (q (q (w 0x4640898001008a 0x1ab402d86bb1196 0xf141e8837306ee 0x1b045b486d3145a) (w 0xf2c09488d500e6 0xfc35e801b06ea 0x11608384028037 0x1f4a02dc1ed0631)) (q (w 0x15f441340738a5e 0x4a629786c48163 0x2b2050c1570141 0x91c1da409d813a) (w 0x14e2bc8052815b 0x320a09ec3330279 0x151c2ca416b8bda 0x60e260898882db))) (q (q (w 0x20cfc5230001 0xa1c00041ed850a 0x6360c6800083eb 0x20c5c18b0001) (w 0x147c00042258a42 0x91e28a8000848b 0x2142c5190001 0xa2c00042878602)) (q (w 0xa0614080008517 0x213fc27f0001 0x1ec000407d80fa 0x6460c8800080f7) (w 0x212ac2550001 0x6e400041b7836e 0x6ee0dd80008373 0x20dfc1bf0001)))) (q (q (q (w 0x654000418f831e 0x78e0f18000832b 0x20dec1bd0001 0x7e400040a38146) (w 0x7fe0ff800083f3 0x722000c1fb0001 0x73c0e641c9839e 0x6760e7819c839b)) (q (w 0xc220cdc1cf0335 0x73c29241fb839e 0x1fe0e7807e851f 0x1da0e7c1cf0541) (w 0x117c41e40778b1e 0x64c27342a1866e 0x139c11b819a855f 0x6fc285419b89c6))) (q (w 0x67c0f185e2846f 0x32a163c795145a 0x23d436082c70c52 0x28b43ca819f03c6) (w 0x197 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8560081975006121230376),(1,14429061128),(2,127008962437172),(3,234198726703366148),(4,2040039),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496892),(15,8389058613),(16,1842016232623218706),(18,12839496884085584511052),(19,10231693532856356475221746885868447193069672087558),(22,100615918157876),(23,138555176222807),(27,1139528365683712054),(28,16979533911),(30,14497235077),(31,108311694327940),(32,7231862348606625349765),(34,824246153117728854),(35,62129520959510),(40,68727664648261),(41,4612194986215491715130),(42,32040223973969267557703684),(43,309519165886850767932715352073),(44,563017027187785773),(45,1139547611030388788),(46,15101255732),(47,896320791733747847),(49,222108462784553),(51,16779010207),(53,252556090025577527100190015492),(54,7583735849),(57,33853944789819433645621292),(59,1117018609252900881),(61,79723788034088),(62,79723788017704),(63,75325540171817),(64,131956026753228),(65,118759604920372),(66,10738343953),(68,1062963875027230853),(71,7181353014),(72,16980336799),(74,139104932773974),(78,557135586046667267725002342535),(80,846764150851944561),(81,136901613223976),(82,901179),(83,594281345077933873672196718751),(85,62129319755838),(86,6912614447),(87,37782843005095836157313086),(88,56631627276335),(89,8486398587000874860689),(90,125908510998661),(91,14161658060),(97,549493036112060435),(98,3911097098829346471957),(99,136905372770529),(101,50478741052054313930522664),(102,1842040974185308206),(103,32039854985043496782700550),(104,262464748901864310168371920935),(105,508965038519320629),(109,1121500773102043188),(110,10000425012),(111,138555311210685),(112,1134989028707237940),(113,10000310324),(115,7583957040),(116,846777896961876020),(123,47832917008403),(124,2150187988283678240506117204877352),(127,855771350442352782),(130,626472923960119985670934675508),(133,459422690953306153),(134,3556950021),(136,8892375605649576943782),(141,968354193227153460),(142,68177841971287),(145,108307264618504),(146,563008233980747836),(147,1121499673590276148),(148,33853944789827131569438764),(149,67077793251375),(150,633901773527669405504041549969),(151,1153060608130351292),(152,277330607474187983474303238160),(154,8523368657784919023751),(158,68726724927508),(160,103365100068916),(161,9335137992516650319958),(162,633900262407274881061804564600),(163,3173159765939943784452),(164,222108932980789),(165,125358352932996),(166,16711868578),(167,3691323409),(168,100066162040855),(170,508963385963290661),(175,262461424171356899302904479748),(176,9298240007363049455669),(177,1121500773101920308),(178,1026874047126208553),(179,98531217853265364201881677),(181,8389099567),(182,11954053171846933168177),(183,8389042221),(186,8707908163813708087502),(187,29140413915141),(190,127558851682359),(191,4612194981816908029997),(192,486444291670253573),(193,6913040391),(194,10773132750418941878276),(195,88255274419400942389723140),(196,88255274414892394825711620),(197,95118829191208),(198,95118829854760),(199,125905692565544),(200,90718635196456),(201,125905154768936),(202,125905155432488),(203,125905692565556),(204,125905155432500),(205,70126147164355527891656745),(206,1026915284114505769),(207,136905372803112),(211,7932924204995788923025),(214,9335137994716412035158),(215,309518863655467926818268741654),(216,10846928735012546469894),(217,477437642104299560),(218,68726322348085),(219,100617059360808),(220,96218475716648),(221,127005338427432),(222,100616522227752),(223,127005875298344),(224,563017031214538760),(225,968387180253814917),(226,563008234047782929),(227,12684992564),(228,819750800901324841),(229,1085494519158989007),(230,1035923583015108649),(231,136351857418281),(232,279256165937225769),(233,7583637540),(234,846777896962129972),(235,1139547611030364308),(239,90712930852872),(240,8523251546600273862791),(242,62129319690299),(243,62129320009815),(244,828760198978109492),(245,15436669071),(246,97318390079528),(247,37782843005094186353000494),(248,224857241853993),(249,594274392832034776989878616197),(250,132503030833192),(251,4169441571357126107140),(252,8560118009300832780328),(253,136351858475049),(254,138555177050236),(255,8560118009300832550952),(257,1022420481855356980),(258,4538376476475381104716),(259,1806001728584532012),(261,1121522215793655848),(262,846777896961998900),(263,4612194981816908029993),(264,1220660),(266,222108462866476),(267,136901614297140),(268,6510190600),(269,102266259734690),(274,136904835899432),(277,131955757547617),(278,2150190451166623604740542028767236),(279,846774597487591476),(280,32989308690452),(281,846777896022474804),(283,8560329705973257527336),(286,103364831731859),(290,132506789388328),(291,128108608659496),(292,56629546967087),(294,1139536065151549495),(295,8855473106449846763561),(296,103916265185332),(297,7895769470131730030633),(298,101717106917416),(300,12282388532),(301,12550823988),(302,102815344263220),(303,139104932995124),(304,9335083923479846879284),(306,385065),(311,2292174755704676153160292714463236),(312,5838807047),(314,62129319895095),(316,7382474811),(319,97318524297256),(320,132503030849576),(321,6912786479),(322,132506789404712),(323,136901614297128),(325,132503030603816),(326,4132570628148563394604),(327,1080992019110461481),(328,1139543211977138364),(335,491579),(336,562979093499682824),(337,477410700311019526),(338,647176),(341,77380587588826834210062496),(342,136351858475061),(343,8560320698773867495464),(344,4612190479866615283772),(345,563012082942664791),(350,1135011022429847605),(352,14429618245),(353,16980090932),(354,335894),(356,139100905906228),(357,103915527094324),(358,1139543211977072799),(359,33853686346239672020484140),(360,846777897297674292),(361,1121499673590530100),(362,1121496923536261172),(363,828762946817654836),(368,828762948495392820),(370,14942047368181589360646),(371,14497234996),(373,118208171499572),(374,14430011444),(376,34156065546251948633235504),(382,1026936176379166772),(383,828760199649312820),(385,8412548518521824772136),(386,1031425481684066356),(387,8188207151),(389,828762947757178932),(391,33539064520726),(392,6913040431),(393,56628540153892),(394,1139543212245655604),(395,140754468692020),(396,17181941812),(397,115461875343412),(401,103366442246196),(403,1918646052142645919750),(412,37480611392548597437677612),(413,16980049972),(414,9335097462319832473652),(415,125908712800453),(417,62129319837743),(420,828762947420848136),(422,1819512527802261548),(427,477438189041524777),(428,218256749535255),(431,118211594469399),(432,1153058408301518900),(434,463924643527835657),(437,56628540252201),(441,896305396087570564),(442,950348591616016516),(443,124804368744580),(445,68726255362056),(450,507949),(451,8892375604550803234868),(453,125358017388676),(455,828762947891413044),(460,508963389520404559),(461,60480052453383),(464,224855966785577),(467,8412201745201760739369),(468,3556835333),(469,8486488680986473775238),(470,1130504672546816052),(471,950360687451996212),(480,1837526928123871308),(481,1121523865061089332),(483,68727664525357),(484,140752589160529),(486,34088551882759),(487,7583948848),(488,986377388634980484),(489,8389238854),(497,1044962112981942327),(501,90716622331972),(502,224307687694414),(503,70126147123818736689381428),(507,56631426162767),(510,1085494519158644788),(511,1031390842704961553),(512,7637744768020833730696),(514,963870935705747542),(516,8892371093253319286929),(520,15053106176229936734295),(523,62129319632918),(528,626470506182254210363467923601),(537,1153054010859167903),(538,1031427681042202664),(539,68726322290741),(542,68726591070261),(544,8892375604548789968948),(545,14497120308),(548,138555176222816),(549,1135030809477693494),(550,1134975282261442614),(555,136903627415685),(559,490921499461754888),(560,6778568709),(563,62129789739025),(564,213858702778372),(566,8449455560357066211380),(567,563012082741321825),(579,136903559790678),(580,137453652033695),(585,8855477606755704864967),(586,4575269962973801201740),(594,136905372737720),(599,126458870415447),(600,139103657795686),(601,62871706505694299286470791),(603,37782843036624332150898750),(605,77380587629359780612210837),(609,7231853341407437701252),(616,4612163447821745758254),(617,238717171281338376),(618,55531914207237),(619,8892267487368991350926),(620,139103723774005),(621,1044961018638401669),(623,8301967182756440096913),(639,120411020517511),(647,33854018585804027250196524),(659,178676478173188),(661,6752283039184717004945),(662,55617339886204343890264127),(667,262474118076930293647676858374),(668,3911142140323983663182),(669,5369266217),(670,477434891916009516),(677,16107004001),(690,3557064723),(691,3557138452),(708,131957436235982),(710,4888652519338559649412119413268620),(713,968389381894627487),(720,9334836216703308955793),(723,15101255878),(725,68727060881463),(726,15101255701),(727,10133602312),(730,283753167957860360),(734,67625804152854),(760,8389492795),(766,138555311210682),(780,62129655242800),(781,499953440211329074),(782,508966138433347621),(793,213856219611140),(795,216057591799814),(796,218254266122244),(798,1751958533056086060),(799,222652312633348),(800,3318039),(801,224851335888900),(802,8388976657),(805,3252501),(807,262469585343111614122044751876),(808,3252503),(810,32039854985043497118449708),(811,55528558764037),(814,3252517),(816,968375087236694163),(819,3252519),(820,1040389794548867112),(822,1769972931565568044),(823,14646976032994075500562),(824,1783483730447679532),(826,1819512527466643500),(827,1842030525603495980),(831,1571814550109012044),(832,7583793193),(833,47832446869511),(836,3318085),(839,3252551),(840,3318087),(842,1824016129241759820),(844,1783483732595425356),(845,219908097597458),(846,1837518131762454546),(847,224307217989731),(848,7181492294),(849,8389402701),(851,3318109),(854,80273342496875),(856,262474421894859233588567752708),(859,2751758353),(861,1026900988382969956),(862,1134987379439861884),(863,2535581006945413698952211494027310),(864,963850593599782998),(870,819735405523927094),(872,1035908187637710950),(873,1008886589873487968),(876,4575283472122811891761),(879,16107348102),(891,58830785126470),(894,1080932088410931287),(896,86871217586308),(902,68727060529207),(906,2515298598551167508531403343396908),(908,110016271317446433922424869),(909,1080982120351064196),(910,2535563674272304291895293711007748),(912,65591494578024475350147206),(914,463918594536169494),(919,80273342496881),(921,1824010631885021260),(924,8389353532),(930,68723033874452),(938,62129655382057),(944,1139537163924217958),(945,1139533865389334624),(946,1139536064412590180),(947,8855513612460160712849),(949,67627347927078),(953,262461424171356899304313880582),(959,2535563673064669874986708757757996),(963,1117012568181407864),(966,9445872508951669956775),(969,68727060865041),(970,1116972980930379896),(971,250093509938992619872183500836),(983,56631426015279),(989,8486511133005321789481),(994,6912925751),(1003,563017031214809165),(1012,1071984270166614182),(1016,986391683225870484),(1017,16846094484),(1020,60480052568134),(1024,8389509182),(1025,224855966539780),(1027,30240126828564),(1028,3691421701),(1029,450608),(1036,58278277472278),(1039,1153060609002676412),(1040,12818817077),(1046,1130531065322324030),(1049,563000534983155732),(1051,491575),(1052,32989040254996),(1053,8389361724),(1054,8389492796),(1056,3691397158),(1057,70126220964835477874401430),(1058,140754200305824),(1063,7181475876),(1065,32989040255012),(1066,140752589611168),(1071,139100905914530),(1074,7583809553),(1075,118211593502728),(1077,8389492828),(1078,3691421734),(1080,47283026960404),(1081,8855464076159572877366),(1082,7584096348),(1084,30240126844950),(1087,8389042224),(1088,8301953676907440758934),(1089,62128917102600),(1092,14497234965),(1095,68727664943149),(1096,563017031214342189),(1098,68727060471849),(1099,5369282601),(1102,55314776489015142755066006),(1103,14362591329),(1104,1017933926738911410),(1105,4698177577),(1106,1237012),(1110,6241755206),(1111,1819516378978680887),(1115,2150185509079053746882772503429124),(1118,55528894357545),(1125,335892),(1126,450567),(1128,117661570228358),(1130,14094467093),(1131,34156176249234388490338350),(1132,15101255830),(1133,1459221259547115524),(1135,1044961022799282309),(1136,68723436593188),(1137,945863677914292274),(1138,55528894308390),(1140,12282224787),(1143,463926292795170823),(1145,136905372795105),(1146,136904768676024),(1148,495452589698629654),(1150,72845455265533977341075592),(1153,1044962122512515238),(1158,15089900570890291265540),(1159,60480052568102),(1162,4095641104608263618604),(1164,62129320009766),(1166,62129320009798),(1167,62129655570480),(1169,563017031214735420),(1172,1035947775090065607),(1173,71937838568131166416920721),(1176,76470978332271153312424084),(1177,7583752209),(1178,8854941615169538023465),(1181,118207432753160),(1183,1085494519158849702),(1186,60480052453414),(1189,16711868439),(1191,62129319575569),(1195,72846082459336082153635976),(1196,846767450393575557),(1197,180229),(1202,56630687858729),(1204,139104932864184),(1205,454896551270432809),(1208,14698610836),(1211,62128917086216),(1212,562979093835259945),(1213,140754200223928),(1214,262474420308376188456381071364),(1217,139104060145843),(1221,53198639737299335484866695),(1222,139102919516319),(1225,8523368657781697798276),(1226,3173083187703512612868),(1228,508966138433806377),(1229,391851654649405462),(1230,1085497268072390852),(1231,4161200147),(1234,3221561380),(1235,11073355817),(1240,3691388975),(1242,7584178256),(1244,62129319985239),(1247,1024059),(1248,16912310332),(1249,68727060865084),(1252,68725651243067),(1254,68727060865116),(1255,9150553421901131186296),(1256,8187682863),(1258,22542538678277),(1260,37480832969669508069965873),(1261,123709488029855),(1262,56630687752233),(1264,234199826416320516),(1265,9298127387684947132540),(1266,688378080897308045903734677522),(1268,6912925715),(1270,8389361723),(1273,8302021208908934291598),(1274,59380540940324),(1275,6913015887),(1276,277313379838514095941117673481),(1277,59380540940356),(1278,55531578957860),(1282,14430011540),(1283,3557105669),(1286,6510116881),(1287,3691323399),(1288,393263),(1290,1220630),(1291,57430728741749063760027656),(1295,7932955736241568268447),(1296,118761685434439),(1297,1035907085978312785),(1302,131951194325124),(1303,217710416633932),(1305,1139540459775164578),(1310,33539064520742),(1311,310776963134562310),(1312,60480052543575),(1313,13221019656),(1314,6510207044),(1315,60480052568151),(1316,396188872907327687760867549271),(1317,222658218958924),(1320,68727664844845),(1321,139104932896993),(1328,508963389520142377),(1329,68727060881470),(1332,923341288442593425),(1336,68726255534157),(1338,12027736550504988786756),(1340,56628540227631),(1342,2150190451166623604740542028726276),(1343,4026900497),(1345,62126568210477),(1347,68727664902197),(1350,138555311210687),(1351,7382458423),(1353,68727060545581),(1354,1787976885586771972),(1355,1139543212379906212),(1356,1153060609606951141),(1358,32040260853936718946353172),(1363,14698446996),(1366,1085497268072390820),(1369,127558852722851),(1370,972895730301067399),(1374,15101255828),(1375,68727060832333),(1378,3691397142),(1380,4021867642411983519822),(1381,123709555343505),(1382,1040455772629491847),(1383,7637807826662960914582),(1384,7382425622),(1386,47832446959624),(1390,118761685926023),(1393,1040449725516734599),(1394,9335137996365948010660),(1396,3691421718),(1401,180241),(1404,1769619),(1407,4026982448),(1409,123709555343519),(1410,5838921781),(1411,7584202769),(1412,1135039063399170237),(1414,62129789599785),(1415,68723033915428),(1417,8892253978219376681096),(1419,11207630898),(1421,12349366324),(1425,32039854976033549084639276),(1426,1139547611097530552),(1428,136903627669652),(1430,262474118076966323544475885574),(1432,391858250309730311),(1437,10846928735012546469897),(1439,56630687973398),(1440,136353804124257),(1441,131951059804241),(1442,140754200363233),(1445,43981874462725),(1448,563012082607079492),(1453,319495),(1458,563000534513369133),(1459,62127776063527),(1460,15101255876),(1462,8188182583),(1464,68727664771117),(1467,1564732),(1469,7583809577),(1470,4095641094161963606038),(1473,6510313489),(1475,455617247425462296112953745478),(1479,60477300727830),(1480,139104932921569),(1483,1040450275608510671),(1484,3911101598579340722220),(1486,15235317908),(1488,30829305680793252013326340),(1489,892973),(1494,1134986279256858705),(1496,262460819745340580137078677510),(1498,62129789739056),(1500,32039854985043494433767428),(1501,140752589619345),(1504,130303739035796),(1505,140754468757692),(1506,3911142140323983638604),(1507,7584186447),(1508,8389484597),(1509,68723168157732),(1515,7584178217),(1517,47833453936695),(1520,454892702644117512),(1521,441397847553171511),(1525,26391030702085),(1526,29140346839060),(1528,7181320242),(1530,3911146634575614427180),(1533,59847953106111429574983815),(1536,1153060607860932660),(1539,67706413686994432560988223),(1544,8388993063),(1545,828762947890700311),(1551,15101255813),(1553,62129319895062),(1554,1135026966690889852),(1555,62129320009773),(1561,10773132750418941878293),(1563,1040450275608289415),(1565,247606748421128088847904817158),(1566,1819512527668027438),(1568,56631627382820),(1569,8389115963),(1570,563012082606833700),(1571,53199193144132843315757192),(1573,62129789829217),(1575,224853684822022),(1577,860288145685758111),(1584,7583752239),(1585,130298906689604),(1586,8264965591174996852832),(1587,1035951066040688711),(1590,67077793103919),(1592,26642366473),(1594,51132458631176),(1597,1819522976518586421),(1600,1139543211977072800),(1606,9150409306713055330424),(1609,1548343),(1615,136349106503689),(1616,8892375605650314879142),(1623,67077793480751),(1632,123157516836918),(1638,1044962114592628775),(1641,37783101304548863827869749),(1642,60150848751903525773131908),(1643,9297983259302731743356),(1644,9298240007364928602260),(1647,7583793169),(1652,986376289995882636),(1657,7583793197),(1659,4888635188480499354405059534512278),(1662,7584145425),(1665,117661570228367),(1668,8855482117502895767718),(1672,1153060609002422434),(1681,55314702657001752064344206),(1683,122105418752059091603234853),(1686,52894415723250505335914540),(1690,2515298598551167508531403343364137),(1694,1819516378978697269),(1696,47832447131668),(1697,123709488234655),(1700,163857),(1701,1130507972356915350),(1702,508967235126427693),(1704,2751643665),(1705,1153045213557809297),(1709,1842034377115516977),(1714,10133889077),(1718,32040260732335680246677510),(1719,222108462841900),(1728,103364831617157),(1729,14905446626656480796713),(1741,14094540933)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x238a0f1c8d5057d 0x13a429f86050b7e 0xaba0f1c1e302e2 0x12c38e42c7848a) (w 0x239445e8be111c2 0x10f2025c07902f2 0x1c02174c01b0d5a 0x35441c86cd13b6)) (q (w 0x1b4c239803f08b6 0xbbe00d833305d2 0x35ba180c3331065 0x12dc0da43098c8a) (w 0x20ec41e83e1042a 0x914271431d8666 0x89c11186bb134a 0xf84399831d14a2))) (q (q (w 0x17b441d883d0a7e 0xfc51686ad0666 0x1b04253801b06ee 0xba4369422385de) (w 0x28c2f442238446 0x11e431489dd033e 0x88c516849d0da6 0x32a174c0090da2)) (q (w 0xbcc10982d3039a 0x175454685fd01be 0x85c58d837507a2 0xddc17486cd04b2) (w 0x1e54004801b0bfe 0x84459440cb8446 0x1e5406586c1007e 0x274409840cb8446)))) (q (q (q (w 0xa6c12582ce81bf 0x8ca098c2df05c6 0x88c08d42138422 0x8dc55983728237) (w 0x28b4142811b06ee 0xb3c0be86cc859f 0x46c3608a2d050a 0x3d430f899a859f)) (q (w 0xb7e2608a410726 0xd941dc83f70c9d 0x27a4538846105be 0x130411186ad0726) (w 0x1b0400d82cf0da2 0xb9433a42cf8236 0x9944df8a51165a 0x9c4465811701de))) (q (q (w 0x17b408d86c10d5a 0x13b416780790036 0x128426a8bb885bf 0x130447789e90946) (w 0x1e41bd82df0da2 0x46c360801b0d5a 0x4c216fc6bb059e 0x17b41a98b6d14a2)) (q (w 0xb7c07a89dd0263 0x1b0400d872f059e 0x45a167c6bb0236 0x1e413888cb147e) (w 0xb1c00286d112ca 0xfc1bb8223059e 0xb7e08d86c1145a 0x144427381690985))))) (q (q (q (q (w 0x27746a086d101aa 0xb3c16382df0d9a 0xddc111811b0d82 0x255a01fca2d007e) (w 0x46e043828b02ba 0x13c1c9810d1741 0x6fc1428000821b 0x1af2167c28b02d3)) (q (w 0x25c03e82df91d2 0xb960ad80bd0172 0x4da005c00b00fd 0x2c00d80310242) (w 0x26410d809702b6 0x8ec044400b8e86 0x96418d822f016e 0x25f4598806a8037))) (q (q (w 0x5e42e28299052e 0xca43e0896b11ca 0x1e9c3ea823f09d2 0x2e7400d8bc1043a) (w 0x7401980350062 0xb7c05e806505b2 0x25c05e82e50016 0x2e0ad80b90136)) (q (w 0x195200dc2450b65 0x123424f84a90256 0xa0410d40318bda 0x10fc6cd403383ea) (w 0x15641c184ea80ff 0x26634588da8113 0x2de379827b10fd 0x116205cc3290425)))) (q (q (q (w 0x10e42e3412b875e 0x118c03c80568427 0x334c2f683d30382 0xe4389870b0942) (w 0xcc454140578946 0x5e40e987b08477 0x124026811483a7 0x13140ca88de8093)) (q (w 0x2884055427b848e 0xb7e1258536852f 0xb9666a8ab50195 0xba6071845705a9) (w 0x198417a82570399 0x86a12bc2a90202 0x16ac3d542a9836e 0x1c5448f42ef8012))) (q (q (w 0x14b4055431b8ae2 0x64c185431d8ae2 0x29e407c8c3a8617 0x7441e6836701ee) (w 0x7fa07cc351052a 0x8c20e8c1bf050a 0xfe423241ff865e 0x6fc12389028463)) (q (w 0xc860cf8b24863f 0x1ea40ca822509b5 0x243d580e503ce 0xc72192c3210f62) (w 0xc761c9870518ca 0xc7219bc07b1315 0x1eac19087b1064a 0x15f4400431d8012)))))) (q (q (q (q (q (w 0xa1c18e432186aa 0xc964f48c70863b 0x18843fc87af1645 0xd062f684c1122a) (w 0x32821a2c33f1409 0x16c21a8c2850376 0xd4414084bf18c6 0x219a1b1c2850b06)) (q (w 0x1bd4222836580ea 0x102c214842f184a 0x1f2c4ee878486cf 0x54007803e86e3) (w 0x13fc1d5400f8032 0x63c2ad8aac802b 0x22c0f6823e8033 0x63c2724373831e))) (q (q (w 0x62c168418f8ac6 0xdde31f8d3c86eb 0x9540de8109071d 0x95416483748213) (w 0xdd66ad83c08593 0x1f521bbc99f06ed 0x159c116437b9792 0xdf625887ca845b)) (q (w 0x5760ae81590dad 0x9321c1c09b001d 0xd64089438f835a 0xdce2b1837286b3) (w 0x100411f83e70861 0x2f211fc08b017a 0x2f60ab808b03da 0xda21d5c3e91611)))) (q (q (q (w 0x8ba1d8c36d1b06 0x11b21dac0e312b2 0x96c45041c7838e 0x43c32d8188878b) (w 0x2b520c4c9d508d2 0x1a021e5c06f17d6 0xcbc4e443d1866a 0x9b419a836e865f)) (q (w 0x29e4116811287b3 0x1d44fc422d852a 0x1ec03e8a2c87cb 0x4dc08f822287cf) (w 0x2c4c046807b00fa 0x23419b41378516 0x70e0e1800f007e 0x202441c832b0459))) (q (q (w 0x64c12280008447 0x70e0ab81c28003 0x5c0068013007d 0x4e6a18712801b) (w 0x278a00bc0e50169 0x38416b81e90322 0x2d6084825504b2 0x8b603c84d31195)) (q (w 0x3b431f834d0761 0x8b41628a0f04da 0x164a076c29502ee 0x69c0ab80b38166) (w 0x312c1f080d282ef 0x18e40608186869b 0x2c4c1c180ba8763 0x109c007438382ae))))) (q (q (q (q (w 0xe0e1458b130706 0x14d42988b6d011d 0x342b181a687d3 0x26c26b8d2287e3) (w 0x340ab8107084e 0x73403085928137 0x173417a82f706ba 0x7c41e040618b96)) (q (w 0x1ca0e6c4990826 0xaa20f8c97912d6 0xbd417c821d054e 0xe0e0ab83828553) (w 0x46437083f780ca 0xfdc37944019a92 0xfa1fbcd490232 0x17240c740bf817e))) (q (q (w 0x1efc2ab86151466 0x45a0c7c00d10be 0x24a41afcc9f06be 0x1e1c2c2801b084e) (w 0x63c1408711131a 0x27ec3df82450aae 0x12541ea83dd07c2 0x17fc3e4849f0932)) (q (w 0x125200dc43f0fa2 0xe7c1af418f893e 0x1c444c687870812 0x6c24c818f07aa) (w 0x6e21f87d10bfe 0x23a4145809b0385 0xe7431b868c8387 0x1bcc0bb871086bf)))) (q (q (q (w 0x15c45da846704c6 0x165a0bbc00d0f92 0x1f242b8818f07c2 0x4b2201c41b0fa2) (w 0xda413d86f30652 0x11c407589cf15e6 0x2b8c04086df073e 0x63c1ea8711131a)) (q (w 0x10fc3e885ff06a6 0x20600d84a70c62 0x63a096c4930b25 0x4b43e885ff07aa) (w 0x2043c18711131a 0x1f6421f85ff0806 0x53200dc4990036 0x53400d4081801a))) (q (q (w 0x6f45fd401b801a 0x2d6c27c412d80f6 0x10740918a04829b 0x3fc0ab86f3193e) (w 0xe340f5882102a6 0x7c3c1810708e2 0x281207fc711087e 0x3940c68169006a)) (q (w 0x33dc0fa8ae30196 0x1e0c0df88e9020e 0x10fc07f8285003e 0xd63ee800d0e22) (w 0x1fc3c340cb8036 0x2b8c033839f007e 0x23a421f8d4b0b26 0x139207fc1bf020e))))))) (q (q (q (q (q (q (w 0x2ddc07f4123848e 0x1c4400f878302ee 0x32c3ec843f0666 0x178a00dc01b0fba) (w 0x6a065c287044a 0xaa410a401b8102 0xbd207fc00d0696 0x34629821b054e)) (q (w 0x1f44525806282a7 0x5de00d848d0102 0x127c24a83dd0a75 0x1f4400d84990952) (w 0xa8a00dc08102ee 0x359414b417796b6 0xd1c1b9418d86a6 0xfc01d823e83d7))) (q (q (w 0x4ec19b811f07ce 0xd1c10481570b42 0xee006808b03da 0x46004801104ad) (w 0x55c22280b3034d 0x10ac00740b3801a 0x4cc42a411f884a 0x4ee55e82910c4e)) (q (w 0x2be401f81350e21 0x1ecc239843f183e 0x1c4209ac01b0102 0x6343c141ed93b6) (w 0x1f6409a87c903da 0x6c3d984730276 0x543c341358102 0x1c446a184290846)))) (q (q (q (w 0x6c3d9847309da 0xf44c940158102 0x10fc00a87c90e22 0x20400d87b308e6) (w 0x2eec05b4015801a 0x11cc00a87d90c56 0x4d43ee801b0f66 0x320400740158102)) (q (w 0x6e31381590866 0x311a01ec8431a11 0xe5c06740b784fe 0x9ec01f40cf8722) (w 0xdda09ac43f15c6 0x6361a98ae901e2 0x543d988750fb1 0x3401d81a683db))) (q (q (w 0x104c69685a08077 0x12ac24f86f30932 0xcac00687d11706 0xfdc06a88370662) (w 0x1c4400f87dd131a 0x70a11fc7b3002a 0x2e0c37941c3931a 0x1c4401a87830386)) (q (w 0x7b411f87b3002a 0x12ac20681cc806b 0xd43d987d1002a 0xd6006821a802b) (w 0x1c820e6c00d0595 0x3417f41ed801a 0x8fe0068c528437 0x33da12bc00d1139))))) (q (q (q (q (w 0x346884297801a 0xaa60068930854f 0x1682165c00d0a55 0x3421042ff801a) (w 0x69e00681a6866f 0xb92082c00d0209 0x3401942e5801a 0x2af456e86de801b)) (q (w 0xce00a843f08e6 0x1e0a1b9c13b0029 0x1c444ed8377803e 0xcc1b987dd002a) (w 0x69405681dc802b 0x69611285e08067 0x1c2200ac0810029 0xdce3d5877b13b6))) (q (q (w 0x1c121c8c2870415 0xa24165439f820e 0x126432a40b38166 0xfde244833e87bb) (w 0x100e1c98571170d 0x11fc251867f091d 0x1f4424e8393115a 0x1f7426c87c90f4a)) (q (w 0x2a1a203c0150f4a 0x11fc24e8bc507c2 0x543d285ed0fa2 0x543d284a3080e) (w 0xe240ca8040880f 0xf9c0818c8d0dbe 0x7ac165419591d2 0x253c3798195832a)))) (q (q (q (w 0x1e0c2b880a506ea 0x1f64251871104ea 0x1e943ee84d90f92 0x247a0f5c7d1002a) (w 0x1e413b831b08be 0x1f7426c87c90946 0x1f640f580150f4a 0x6543c141eb8f7e)) (q (w 0x33f4379871104ea 0x1e943ec84d90f92 0x7ac20a8b0d002a 0x13643e485710f7e) (w 0x543d287d90fba 0x13643e48571148e 0x1f6400a87a50fba 0x65600a87a50942))) (q (q (w 0x65419984071075 0x48e2628122832b 0x13140df82470a11 0x545a087b283d7) (w 0x244219814486eb 0x1c440ca83750c4e 0x5161bb80918fba 0x1fc42fd82390579)) (q (w 0x2b3a033c06719d2 0x8746b7423986ba 0x19c3c3823904ae 0x200c31f83c107aa) (w 0x35406b80eb01e6 0x1f4408c81170752 0xdd40ac83330bfe 0x128c2508091028a)))))) (q (q (q (q (q (w 0x95a048c0150f4a 0x10bc05e88fd191a 0x2440328c9f0236 0xdd40ac8195028a) (w 0x2b2430240bd8e22 0x24208dc5ed1076 0x24638880bd00f2 0x85205ec1bf052d)) (q (w 0x1dda0a2c36914fe 0x34d448f419584ea 0x8e613b85710942 0x12ba04ac0950f4d) (w 0xc740ca42578012 0x24404a8257093a 0x24404a802f002a 0x127404a4195802a))) (q (q (w 0xa5e048801504af 0x2540048c230f55 0x28215ec091002a 0x55c16583471492) (w 0x112400487ab049e 0x3ac07a87770e0a 0x5404a8297057a 0x1ec20cac1950122)) (q (w 0x65400a8095093a 0x4cc15541958122 0x11e431281a5025e 0x189425d413383ae) (w 0x245c8828f08f2 0x6540fe813303ae 0x32c3cd41338122 0x16ac237862f0eea)))) (q (q (q (w 0x243ce81330bfe 0xfa065c0150122 0x127406541958206 0x1ddc14384028197) (w 0x543cc813305de 0x24400480cb0f56 0x1ec400a822a8197 0x4ca065c0cb034b)) (q (w 0x694065822b912a 0x696246877e8197 0x2400a85ab0f39 0x93e58281330122) (w 0x24641aa834f01a1 0x1e6c0bf891d14c6 0x1e7c3ce87750722 0x5fe0488009002a))) (q (q (w 0x1dec1c889c30f6d 0xa3e19984790012 0x4943dc83910ef9 0xa3c1c984a7123a) (w 0x11e4127833302fe 0x8ac09980910196 0x12d42058b0c82ff 0x129c092422b8ae2)) (q (w 0x543d187cd0666 0x32e09980cb02fe 0x1a541b488a501fd 0x127c199848d0916) (w 0xe0a092c3331076 0x55c03e808719d2 0x10c36083090dca 0x122c34a83c1189e))))) (q (q (q (q (w 0x23a419980cb091a 0x49406a849f0e06 0x25400f8775050e 0x20ec00a879f0122) (w 0x24400a80950666 0x4944798798824b 0x5404880cb033e 0x24129879c824b)) (q (w 0x540488095024a 0x49614385e2802b 0x2b92099cb050029 0x520bfca990b92) (w 0x52099c1331982 0x67c5a2424f893a 0x4cc04880cb04a7 0x244065819f024a))) (q (q (w 0xbc00f8cc0824b 0x32c09286230c52 0xba00fc091002a 0x5406581250c46) (w 0x19c1c1402f8122 0x45c373806502ae 0x44c06a870515e6 0x18fc07f836880cf)) (q (w 0xccc08c807101ff 0x4cc06c80fe8267 0x19c07580ef01e6 0x18a4311824f0f5a) (w 0xa1c00a80cb024a 0xbc1998091003e 0xbe0ac8844803f 0x93c3d586290e12)))) (q (q (q (w 0x19e04880cb0012 0xb1407780f30545 0x22c2c685b081ff 0x49610482890ab6) (w 0x7e00a80ff003d 0x1eb437b80c70f71 0x32c1c9849d003e 0x5603380150122)) (q (w 0xba00fc15b1089 0x13c46d402f8c52 0x26c41e6853680cf 0xd4c43683e91016) (w 0x20dc198832b093a 0x2d9c24282f08123 0xcac29b83071362 0x21b41e6823b06d2))) (q (q (w 0x1ec43d68353160a 0x30f441b40918122 0x35c063c8cd0c7e 0x152c1118a7901b2) (w 0x89c30e40cb852a 0xaec01480d714fa 0x3532099c29510a6 0x17ac30942278442)) (q (w 0x16ac5b686310f6a 0x29e454781330652 0x32c3d887ad0ae2 0x5404882950bae) (w 0x1a402483b88123 0x127c34881668093 0x21d424e814901a6 0x2d0c1b240cb8836)))))))) (q (q (q (q (q (q (q (w 0x1e8c21f803b0de2 0x34e3ed870f0072 0x152c0658781087a 0x21d2065c091002a) (w 0x1e02099c571069a 0x152c21e813301a6 0x32e04880cb002a 0x3524069c03b0dcd)) (q (w 0x24ea099c7050eee 0x36406b863f00d2 0x543b1813301aa 0x4cc20f80d28267) (w 0x1d8c3bb87b10e0a 0x1d9c0d340d3802a 0x91c26281eb014e 0x98c37387a902ae))) (q (q (w 0xccc43f8cdf1386 0x52438280d30f6a 0x1ddc3d881bf0f5a 0x1d8a053c0cb0122) (w 0x29c3d5403b8076 0xec37340a78196 0x1ec43828571160e 0x1f5c248403b802a)) (q (w 0xccc41d85ed0e72 0x524353803b0f6a 0x29c3d885710f5a 0xee04880cb0eee) (w 0x21d410c8499031d 0x10fc2c9409180f2 0x136026835e814f 0x28141bc88a3148a)))) (q (q (q (w 0x1e8c46582c501aa 0x78a065c0150072 0xfc0ed8389056e 0x10fc4ca804316b6) (w 0x35c503807908ba 0x10f43ed40d39196 0x152c11682770196 0x152c04840cb8076)) (q (w 0x24601d854b087a 0xde445183971329 0xb1406a80d7140a 0x1e8c1ab8a071196) (w 0x4ce00a854b0072 0x4cc3ed854b0879 0x24601d80cb0122 0x228c29d83f30099))) (q (q (w 0x45c06a8a0506f2 0x1d8c01c80791196 0x1ed401d804d802a 0x18430740cb8122) (w 0x175c1f88631039e 0x1c1400b871b002a 0x1ddc1ff86e709da 0xd5c0e987a90ec6)) (q (w 0x1ed406580150f5a 0x18601d80910f62 0x131438288e901a5 0x232c06b804b0f52) (w 0x1e408b8a070f5a 0x84a065c7770f56 0x1ac34f83c1056a 0x1e6425182710742))))) (q (q (q (q (w 0x35c02584370196 0x70450388cb022e 0x12e3d680790bda 0x1a2431f806703b5) (w 0xcbc3038675056e 0x99c2da8c6c80cf 0x12e02587b080d7 0x33c5e283f5112d)) (q (w 0x232c06b806708fe 0x83c2f68079140e 0x22440e0806b0096 0x1ec43d680610bda) (w 0xee01d80790122 0x8653a80210d25 0x632025c7610f95 0xe9405f40619012))) (q (q (w 0x1a40388373132a 0x307c06a81190226 0x1842d384a7157a 0x1ae61b86de80cf) (w 0x2af2033c0670075 0x12cc007406b80d6 0x27cc1d18091823e 0xca40508097025a)) (q (w 0x564089887101d6 0x10c04386c0817f 0x35c17f863f016e 0xf9c05f80d501b2) (w 0x1b94030877511d2 0x5243818159010a 0xec03387a70f3a 0x228c0758a2080cf)))) (q (q (q (w 0x2da406a8379022a 0x2de03c8473157a 0x19e1f4806d00cd 0x5b433b83f907d9) (w 0x26fc0b5883b0d12 0xccc63d8a8710fe 0x19c036c5ed1122 0x19e03385ff06f6)) (q (w 0x6c414c890f0761 0x1974333835918e2 0x1a403882790ce2 0x15c408c811310e2) (w 0x21c2065c5ad017f 0x15c406582270b5a 0x103c20a82048197 0x32c067c343060e))) (q (q (w 0x1c40af40cb894e 0xafa069c11900d2 0x1622099cbed02aa 0x6dc49580eb09be) (w 0xbfc08b827f06ba 0x19c406a80d718e2 0x129c06784ed017e 0x2fc1138cf2817f)) (q (w 0x2c1c38187750dca 0x32c3d38061014a 0x18603385710076 0x2fe27a80d109ed) (w 0x182065c2270265 0x6ac27d406180da 0x15c406540d1872e 0x247c20a87188197)))))) (q (q (q (q (q (w 0x3ec2b28277161a 0x19d433b86410d8e 0x454065877304f2 0x15c4068835700f2) (w 0x269207dc4a7019e 0x18fc13b80a51a4e 0x33c07d80d901ae 0xec2b880d1094e)) (q (w 0x1c2a030c06100ce 0x1e7c4da840b1a86 0xf2030c03b00c2 0x9ec262824719ae) (w 0x16fc1838a9d0f82 0x6fc08e82bb0526 0x24201ec01500ae 0x28466b809713e6))) (q (q (w 0xf9c01e83291b02 0x1bd40ae88e91aa6 0x2c143c2862b1a92 0x1174025803b0bae) (w 0x54030803900ae 0x8e45d8403d9196 0x16ec15d830704f2 0x32c4a2839b0b86)) (q (w 0x15c40f384a31372 0x18408e803d0f8a 0x1ccc63d403d802a 0x4f418085471792) (w 0xefc0124067894e 0x19c01e4025877a 0x27ca01ec0610076 0xc7c66b81751a06)))) (q (q (q (w 0x19e13d84c5048e 0x24606b80d903ed 0x1d5204bc3c9116d 0x1f0402a806707be) (w 0x12841e480970776 0x1e1437a8d530122 0x2c14042862b02c2 0x175c01c804b02b2)) (q (w 0x35c06c80d508ba 0x15c251811d007a 0x19e00a80610076 0x23e4627810f0131) (w 0xe4c2b881e70736 0xf406c806100ce 0x1a6454a83b680cf 0x10c319405580aa))) (q (q (w 0xca435786ed0142 0x26d44e08025083e 0x35c06c805700da 0xec25380150bfe) (w 0x96030803d00ce 0x1de201ec52711b5 0xf202bc77b0246 0x3ac46c403d821e)) (q (w 0x1aa030c03b15d2 0x1f1c030878108e6 0x2a72030c0250076 0x5c409187bd02d6) (w 0x1f1c09e82bf0a7e 0xe43ed83330f9a 0x13341db4067802a 0x1a40918a870f7a))))) (q (q (q (q (w 0x4345d081610b7a 0x21e407c817102b2 0x1f1c07a8bcb0e1e 0x1f3401c87db0666) (w 0x19c06b80d901aa 0x9403087a3002a 0x78446840678076 0x1ef41498d53063e)) (q (w 0xc242a780590de2 0xd2c1f08733042a 0x20ec41e862b0e1e 0x129c2eb85ed036a) (w 0xe43ed83330f8e 0x1e0400a87a30f9a 0x94030803b00ce 0x8541f0873280b3))) (q (q (w 0x6d441d82a1107a 0x1f6c02c80790666 0x129c03087a30072 0x943e680150076) (w 0x263408f8d4280b3 0x16b46a486f10e1e 0x186012803b0f46 0x18ac387815910a9)) (q (w 0xec2eb87a300c2 0x2002030c015004a 0x1d1448a86550492 0xe4c25184a107a6) (w 0x2d941a0406783fe 0x2f1402a85c5065e 0xf0406c8325121a 0x12841e980670d32)))) (q (q (q (w 0x1f6c4f483930946 0xec25380610072 0x5402c80250f9a 0xee0d987aa804b) (w 0xa02ac41d10cd 0x2a43da87a7175a 0x6cc373400380ea 0xa2c58b81f880b3)) (q (w 0x201c0b88d4900b2 0x2e8202cc285052a 0x2104466880b1362 0x4dc0074061852a) (w 0x35c030406b931a 0xec156805901b2 0xee00a80250bae 0x16637f898d0801))) (q (q (w 0x1bfc0ab840900d5 0x28141bc8a0d0dc2 0x1e143bd805901aa 0x9401d87770eea) (w 0x2e5c1b380128077 0x94239843f0522 0x1661c787a68027 0x1641be8c930025)) (q (w 0x6a009c0250076 0x4ec3c2401b931a 0x9401d80130eea 0x1bac51183648027) (w 0x1eac3e587090386 0x2f436b403b887e 0x5c40b482cf03ea 0x1c407589950aca))))))) (q (q (q (q (q (q (w 0x464089806500d2 0x18614282d91a92 0x1ae08b8147076d 0x104c0358c71145d) (w 0x23541bc8a450042 0xb6403080d901ae 0x1fc603882c8043 0x157c00789830c2a)) (q (w 0x41c05e898d068e 0x44421f80210e0a 0x8601d8285037e 0x22c09b8ce9001d) (w 0x41c05e815701aa 0xc37a871300c2 0xa140df81110042 0xe00980250076))) (q (q (w 0xcdc1bc8a0d0dc9 0x1c0c03080d508b6 0x1e6402580250f4e 0x4c2eb800308f6) (w 0x4ec0124003802a 0xc16c84a7089a 0x1246b640138026 0xde4205832911aa)) (q (w 0xd8c2db85cf1786 0x904140858306a2 0x6b4313879b054e 0xdf414280130f4e) (w 0xe1f480250006 0x2f2009cb050f09 0x2c043808b19ae 0x86142842f0516)))) (q (q (q (w 0x5141b682691879 0x2f431f821d042a 0xea406b80eb01e6 0xa1403a8d4915e6) (w 0xec01086f48077 0x12743da80130e26 0x1174025811d0072 0xe00a8003004a)) (q (w 0x1f0c00180ed0ef5 0x35c1c0806a8027 0x281c10c80218d12 0x1f0c03c80631196) (w 0x15940bb403b8992 0x1edc024c8e502f2 0xc00982d90076 0xdf43d540138f86))) (q (q (w 0x24fa009c0130077 0x76c45181a1071a 0x2a5c4ce817106f2 0xe9a030c0790aae) (w 0x1de2036c52f0a66 0xc03680ed0092 0x86408580208093 0x1e403188cb140e)) (q (w 0xb64012806100da 0x940308049009a 0x1c0a010c0130006 0x98c2c186e51256) (w 0x2f84153878d0d6e 0x1643cd877502f2 0x8431380b7035a 0xc03c80250026))))) (q (q (q (q (w 0x10c05381c88027 0x1a3c2c18713073a 0x104c34c893f0a0e 0x14ec23e838d07e6) (w 0x66c1bc833f1146 0x72c2628511002e 0x1ed43e587d5004a 0x5e00180130f4e)) (q (w 0x863ea80ed0f09 0xb6408540438006 0xc00b87c10086 0xb6422540178026) (w 0xc00980170042 0xc08e80fe8027 0x10dc001c0150026 0x23c21e87768027))) (q (q (w 0x10f200bc0030026 0xeca010c2d9011e 0x16e4266838d0816 0x7d4587823700e6) (w 0x2f414985d1043a 0x14fc1f08107143e 0x2a1c41d834b0e0a 0xccc0da8355069e)) (q (w 0x1e6414281bf0c5a 0x175c00b80210f56 0x17b42ff80250b1e 0x772010c0150006) (w 0x10e2f689d11822 0xbd41f0829303e1 0x2a1c0e7883b0696 0x41c19981b5069e)))) (q (q (q (w 0x10c2f685d70e0a 0xc21e801500f2 0x10f43cc80250b1e 0x8400b82d9011e) (w 0x2bcc37040178006 0x350c46c842f01d6 0x4c3ba80250dfe 0x31c42d74013802e)) (q (w 0x19c4149829905f6 0xd3c44487450576 0x11cc0df81b50696 0xb642538373087e) (w 0xb64047833302d6 0x9ec02280bc8043 0x1242024c2850032 0x294433b86b50e72))) (q (q (w 0x6d41a780490f36 0xf84010879d0e06 0xccc543883b02d6 0x9400982d9011e) (w 0x5c25380030bda 0xd3c0858072802f 0x2a1c0da883b07c2 0x10c00982d90666)) (q (w 0x163c00b80790542 0x4e00185ed004a 0x6d4399816f0429 0xccc41d83e11792) (w 0x2f2421e85ed150e 0x152001c0030026 0xfa4111401380ea 0x243c30d836c802f)))))) (q (q (q (q (q (w 0x19ec0c3827d0982 0x19c43368bb10cba 0x10e0568a108043 0xcac14c80c90041) (w 0x35241f480d3132a 0x1a42b38113002e 0x163c021811900e2 0x236a00bc003004a)) (q (w 0x18fc63883970306 0x13da010c6710d12 0x29e406340498c3e 0x13606b80d9052a) (w 0x1a2431f839711b5 0x8541f286b100ab 0xda41b78355069e 0x18e06b80d900c3))) (q (q (w 0x10c010c0210ce9 0xfa403180438656 0x122031c0d701b2 0x265433281171676) (w 0x12606b80d90c6e 0x170c02483970299 0xe141b7821f0572 0xcc410083e9009a)) (q (w 0x163c001801700c6 0x26fc0104017804a 0xe43da40218642 0xde01b87848093) (w 0x335c01f88810259 0x22c043808d047e 0x23a4145842f0016 0xdc01c87130dea)))) (q (q (q (w 0x19c6a4849d0092 0xe4c35087c508ba 0x10c030400b802a 0x171401e8b3e802b) (w 0xdbc10f82b913ea 0x27a400a83311746 0x2c1c986a101b2 0xc01280170b1e)) (q (w 0x15200ac8cb0017 0x1e44be867511ca 0xa7a00bc0d701b2 0x9b44d240258656) (w 0x23c012801702e6 0x5403c836b0066 0xf0200ac00b0006 0x25941eb84a10742))) (q (q (w 0xe4c350889707ea 0xe001800b002a 0x2e62005c0e5007d 0x20ec0b5834f07c2) (w 0x1e8a00ac2b1107a 0xc44354017835a 0x96400849900a6 0xce028854d13f5)) (q (w 0x2aa021c4a11789 0x29a4007404d88c6 0x128448a40538fe2 0x18c418c4055948e) (w 0x18e0018061894e 0x19e00182c30c29 0x290a034c5d700c5 0xb1c1f28a8f09e6))))) (q (q (q (q (w 0x17444d883391082 0x202c1c2899f0526 0x1f541b48329045e 0xc0c983530b1e) (w 0xd400183c480db 0x72c1a882c7067e 0x1c600184c507fa 0x1c43e5821100d9)) (q (w 0x1f2a036c0030f4e 0xd40ab8053159a 0x96c37a8313007e 0x53c0b881970332) (w 0xbac119820d0406 0x7ec06a83690652 0xd4c389806d1196 0xc3d385d705b2))) (q (q (w 0x26c059834480db 0x1bd40018107000a 0x232c00980d5005a 0x10fc0368785016a) (w 0xce2009c0030f4e 0xd4c41b81b303ca 0x2d43c2406d8006 0x9dc139826b00da)) (q (w 0x4c3ed841b01ce 0x127400187d50f4e 0x1ed402e87a68027 0x12a009c0030026) (w 0x117412287c507c6 0x5f2039c01306a6 0x1f6c20b804b048e 0x4c07a845d00e6)))) (q (q (q (w 0xdc4288817c80e7 0x1fe03982d90026 0x15dc187804f04dd 0x12845ed899f05c6) (w 0x3d41a98ad115fe 0x1f6c042c2770796 0x4c3ea807300fe 0x44c0de8c1280e7)) (q (w 0xca406a80e106d2 0xdc12a84350616 0xc009845d00e6 0x45c015803c80ff) (w 0x1e44b288cb0726 0x14025807f007b 0x4c22e8073006e 0x19a009c0030992))) (q (q (w 0x155c1228ae50b92 0x1fe001819300e7 0x21e00186311801 0xc2eb806900ba) (w 0x2034c01300fe 0xc14081b900f6 0x11ec2e782e68003 0x64c0a1824515ca)) (q (w 0x4c01c85d700d2 0x8ba03dc00305b2 0x84416182e70ba6 0x129c23d807f8006) (w 0x27c05d408b8bae 0x1fc1f384ad04fe 0xbfc0ac823d0142 0x1b9410882c30632))))))))) (q (q (q (q (q (q (q (q (w 0xc01c87a31266 0x64c381808b0f32 0x4c03d80030072 0xb0c21a407b80d2) (w 0x1a403d80370117 0xcea034c0030026 0xb642eb807b83f6 0xbac01f408d8006)) (q (w 0x10fc1c4859300be 0x17e0018259047e 0xc12c826105da 0xc03d4091805a) (w 0x175c46580d50122 0x246001801300d2 0x19a04bc2d900f5 0x1a446580d50fe6))) (q (q (w 0x24423d80130aae 0x110a033c4a70bae 0x11ec03c897706f2 0x19c3d184a70bae) (w 0x4c01c809100d2 0x25c03440678006 0x26600180130bae 0x84416189a7045d)) (q (w 0x26401b82590006 0x19c3cc801704ee 0x4c01c80690122 0x28c10540138006) (w 0x252c17140178006 0x1f2c23a80170352 0xd4c00987dd0012 0xba400882e480cf)))) (q (q (q (w 0x19c3c28259042e 0x4c3ee8475002e 0x1cc3ec40678006 0x5a034c0030326) (w 0x1a6034807388ea 0x182048c0030631 0x19c03980690b1e 0x1eca030c0030026)) (q (w 0x4c039806100ba 0x25c03340618006 0x1c42030c00300c2 0x84417681c700be) (w 0x4c030878304b2 0x11d4173405f8006 0x17e001843f00be 0x5fa030c08b0f05))) (q (q (w 0xc0c98627048a 0x1f2413a806080cf 0x18600180670fb2 0x14c15483e70139) (w 0x1fc11e81ed0272 0x844001815b0586 0x3d457987110de6 0x91c3c182af067a)) (q (w 0x19c03084c5000a 0x17c3d2849d0f66 0xc0c980130fba 0x4c02f8b4080c3) (w 0x19c18a87b280cf 0x19e00180130fba 0x166418d82290d01 0x143e485710942))))) (q (q (q (q (w 0xc25182770992 0x1f7402f87a500f6 0x4c03080670fb2 0x114422040138006) (w 0x112402f825680c3 0x28c19d40678026 0x1a600180670026 0x412039c00304bd)) (q (w 0xc1463280db06b6 0x1ddc3828259042e 0x1a424e87ab13ba 0x294c02f80950012) (w 0x4e00180670026 0x139a02fc57116d9 0x17fc12381230756 0x19e00181930026))) (q (q (w 0x37a034c11f1595 0xdb41e381c51886 0x10203dc5ed06a6 0x401f838900fa) (w 0x9740ab8125006a 0x9140c9821105d6 0x1ec00940018006 0x2d2a020c49f07d2)) (q (w 0x1d46a480210816 0x400686e70b6e 0x267c2b7821104ba 0xd4c5b68705078e) (w 0x17b40c985ff0c5a 0x9143d684ed0026 0x3602087b10006 0x1e64020c49f00f5)))) (q (q (q (w 0x36009800d0f3e 0x3403887c30365 0x1d43e681b280eb 0x1c43d84075801a) (w 0x1d600680750f56 0x1d43cf81b30f31 0x16ac0d9400d801a 0x163c009854b00eb)) (q (w 0x50409a870480f7 0x16ac3d584c500ce 0x163c009819300f6 0x1d43cc407b8006) (w 0x34009807b0f3e 0x1f140be87aa801b 0x3424e87b1048a 0x1a5406688ae80f7))) (q (q (w 0x10ec5f882310822 0x256c3418007053a 0x44c6308abf022e 0x4c00180f5092e) (w 0x11a03ec07b001a 0x1f400687ad01ea 0x17441c3400d80f6 0x2a409f822f0126)) (q (w 0x8406f8329003a 0x2244df880b06d2 0x17b41e38193048a 0x8440098353133e) (w 0x17438181590006 0x8ba010c00307d2 0xb74023c2930422 0xca4196850f0496)))))) (q (q (q (q (q (w 0xfa40c980210562 0x2db41fd8353078e 0x8600180130bda 0xc010805d0f45) (w 0xe5416f400d801a 0xf1c17185310536 0xd4c5b68ac51336 0x8607a85ed0f8a)) (q (w 0x171a006c00d0026 0x81c34f869b008e 0x31b4194832d019a 0x1c344478a63133e) (w 0x13242f683e906a6 0x11e00180130326 0x1314091806719b1 0x8440c980130bfe))) (q (q (w 0x8402340678006 0x143a006c00d0026 0xb6c4008c43054a 0x45c0c481a90346) (w 0xc1ec80791196 0x2bfa023c0130992 0x26940b880030172 0xb640fd804704ee)) (q (w 0x14463a400d801a 0x14429d4047978a 0x21ac5b8812907b6 0xc193407b8bda) (w 0xb8c0c4811880fb 0xc1a980790352 0xf4c4df865480ff 0xe4c14184a30942)))) (q (q (q (w 0x223c24580308113 0x2018c5ed10ea 0xc43c0400180e2 0x1bfc0e286e10002) (w 0x17fc31689bf093e 0x343ba87770efa 0x60068cc10026 0xf6413289bf07b9)) (q (w 0x1e4152877d0d46 0x3400987770002 0xc02e87748003 0x46a018c00d0002) (w 0x1c62508089066a 0x160c19487e9045d 0x14fc01a883d0376 0x13243bd80570032))) (q (q (w 0x64c108825d0026 0x1e040388003048a 0x1dea00cc0130efa 0x642c782b300ce) (w 0x1df425186ff02b2 0x340188013094e 0x11c03d40198002 0x128c25085ed00f2)) (q (w 0x129c3be84c9008f 0x4aa02bc58f0026 0x5c41d683af07ee 0x18ac37f89a51aa6) (w 0x642ff827703f6 0x1e0400082110026 0x1dc3708003001a 0x400c80570f02))))) (q (q (q (q (w 0xc2a000c00d0062 0x6600182550422 0x304325865113c9 0x9944df81170ce2) (w 0x1e404788cb07b2 0x6400980318006 0x2cb202bc00d0002 0x1f45f58243137e)) (q (w 0x3bc00187c3000e 0x9c41ec8117007a 0x132400280791196 0x4006801900ae) (w 0x204000c0030026 0x1e00b8000800b 0x243ce84c900fd 0x143ba80070002))) (q (q (w 0x89464983ee801b 0x343ba81930146 0x1fc00180050002 0x132400287750f3a) (w 0x266a002c0010012 0x3d41a9849d18ce 0x1c23c80050012 0x1c23c8cc10002)) (q (w 0xb9a003c001000a 0x25c4034400d8006 0x1eac6a886eb0422 0x3d4000800913ba) (w 0x1eea00bc003093a 0x2424e801708f2 0x5e00380050002 0x1bfc24e802f0eed)))) (q (q (q (w 0xf60008017000a 0x1403c83931105 0x4004877b000e 0x1600b803d0f02) (w 0x11e437f81590455 0xf43c080050eee 0x2400380170ef6 0x101416b40058002)) (q (w 0x23d424e80030422 0x85c12c83050a3a 0x1e0018001000a 0x4c2ff862f06c1) (w 0x140008007094e 0x77c16a40138006 0x9dc00bc8cb01aa 0x1e400984750f46))) (q (q (w 0x1400c8001000e 0xc00b40078006 0x1e24e80068027 0x36c16b8061047d) (w 0x12941e1870518ca 0x85c12c83050a3a 0xc00380050002 0x1e41a4870e800f)) (q (w 0x4a00bc003042e 0x1c00b827700f2 0x600280190002 0x15c402f81a90ed5) (w 0x1e00181d4800b 0x832009c00303d1 0xc11740178006 0xf600182328033))))))) (q (q (q (q (q (q (w 0x37202bc0030421 0xc128405f8006 0x19e00180e280c3 0x962034c0030309) (w 0xc16140718006 0x1ee00182d080ef 0x36a03fc00305a5 0xc0e640818006)) (q (w 0x22e00181268113 0xbaa049c00305c1 0xc33740978006 0x26e00182fc8133) (w 0x278204ec0030671 0xc0b2409f8006 0x29e001821a8143 0xc0a054c00302c5))) (q (q (w 0xc07440ab8006 0x2ce0018316815b 0x17205ac00305ad 0xc02d405d8006) (w 0x2de001832280b7 0xeba05cc00305d9 0xc19d40bb8006 0x31e0018216817b)) (q (w 0x28a041c0030105 0xc01640a38006 0x3260018190805b 0x62a065c00304a9) (w 0xc16440cf8006 0x34e0018c3281a3 0xba206bc0030211 0xc1da40d98006)))) (q (q (q (w 0xcb419a828c8007 0x6206dc2b11002 0xd4c05740dd82e2 0x38622487dc815f) (w 0x1bfa071c4870f49 0x190a072c3e90082 0x2a3c34e84f308c2 0x130404e8a3d17c6)) (q (w 0x12644d8899f0e12 0x3c41b683690442 0x1c1c1a9870b1032 0x1bfc38586690002) (w 0x1c1400080a101ca 0x27dc0628be281cb 0x27408c82190982 0x1043e083e50366))) (q (q (w 0x267c4d883e90442 0xd4c050836d06d2 0x283437440c58002 0x1b6425540e98002) (w 0x13bc07484cf13b2 0x28f4547849f0366 0xfa424c8221013a 0x28440583691362)) (q (w 0x55c000837906a6 0x10fc03b80b90136 0x31606280010bfe 0x71406f853d06d9) (w 0x1a8c4df8a51093e 0x283437040df8bda 0x2e404d837902ae 0x1e14000843f00ee))))) (q (q (q (q (w 0x3143bc877d01be 0x2fd205cc0010142 0x2e407240c58d46 0x405080268173) (w 0x2f8c26081b2804f 0x88404e849f004e 0x267c4d8849901e2 0x1041b6881906d2)) (q (w 0x1dd43cd879f06a6 0x9e00080a10172 0x310401f8ae30075 0x27c014802b003a) (w 0x2341f28119012e 0x26c44cf843f0f6a 0x3c41b683690442 0x1ea41a987ad1032))) (q (q (w 0xa4620402b8002 0x13541f2837f0232 0xfec31f850f0982 0xac4df88010cea) (w 0x20644d8822101e2 0x267c3d6836d06d2 0x1e6400087a906a6 0x39401387770f66)) (q (w 0x2dc056803e804f 0x1c1c06f802c8053 0x416c808f0142 0xee4df80c48057) (w 0xf2005c05f0015 0xda4067832900ae 0x24c17a81530696 0x41c05080cb007b)))) (q (q (q (w 0xae00080710056 0x4e03380c90025 0xa2015c02b004d 0x8fc17c81bd00ee) (w 0xa6065807101a2 0x11401480df0f4d 0x28406580130e06 0x23c038802b0f36)) (q (w 0xae000802705b2 0xfc02f81010169 0x1c406580d70026 0x82417f86e68083) (w 0x640b8819d0d6e 0x17e00080d50652 0x76c0b880770031 0x17c1b48c070342))) (q (q (w 0x232c03c80d500e2 0xb04035405f8e0a 0x35416c805f003a 0x232c03c81170182) (w 0xc4226401d8f32 0xac3cc8041003a 0x9200ec02705b2 0x962a08a930be2)) (q (w 0x1e12013c07500d9 0xfa401380630076 0x106c073827304d6 0x400e858f0142) (w 0x248c194809a804f 0x21c3da81570bda 0x10fc43287050dce 0x1ea43bb879906a6)))))) (q (q (q (q (q (w 0x400e858f004e 0x40508040804f 0xe7c1a58a168057 0x1c4015836d00f2) (w 0x9c02082770082 0xd540d2402b803a 0x273444789bf093e 0xa43d385ed004a)) (q (w 0x32c0098703008a 0xac3cd87990142 0x9c16c8071011e 0xd200ec001003a) (w 0x43834025819e 0xf040668368804f 0x23d2014ca710162 0x74015c19f0146))) (q (q (w 0x126424f8028806b 0x38c26080950f3e 0x42eb83530f36 0x8fc0404029803a) (w 0x1fc04580cf008a 0x6dc1ae82f28077 0x1c4381803b0112 0x28c01a80290eea)) (q (w 0x6f40054029803a 0x11401e400b85ee 0x25ea01ac0710026 0x16ac071403b8146) (w 0x227a020c0950bae 0x1e8c0208775006a 0xa431780a30076 0xac3cc4029803a)))) (q (q (q (w 0x18bc4bd402b803a 0x28c01487990056 0x7405180bd003a 0x4015c0a10053) (w 0xee06c82e4806b 0x6a423580eb05c5 0x4401d404186a6 0x1043bb8071018e)) (q (w 0x1eac2eb843f08ea 0xa400e8009006a 0x4401587988023 0x7624e80118002) (w 0x32c0db835d05f1 0xae37e87d88053 0x43df87650f81 0xee2c7805a806b))) (q (q (w 0x4402480730f65 0x743d8801d0f6a 0x1243d987b50076 0xee000801d0022) (w 0x2b444cd8b7d0261 0x11607a804186a6 0x4008801d0f52 0x4c632803c8093)) (q (w 0x7403887050196 0x171c21c8796807b 0x18fc04c817b0cae 0x10ec061811280b7) (w 0x1304251805b01de 0x994338867504e2 0x1eb43d485ed14a2 0x4008801d137e))))) (q (q (q (q (w 0x17e07782c480b7 0x18e03e806f0231 0x16c596805f0c7e 0xf413282710cea) (w 0x29440248777137e 0xec2f687ad0f52 0x1260008011003a 0x2e038800b0169)) (q (w 0x1445a885c31589 0x3d4250830f0d7e 0x32bc4e18bc70f5a 0x1ea402480110a82) (w 0x401d85ed003a 0x7641388b2c80a3 0x16c1e885f102e2 0x1c401e801904ee))) (q (q (w 0x15c19480510eee 0x1eb400889c3195e 0xec02485410bda 0x46000801d0f52) (w 0x1e6c008801b0e0d 0x43e080010f7a 0x28c4ee87788037 0x244b487b7018e)) (q (w 0x1f0400d845d006a 0x4200dc0010022 0x1743cd401d80ba 0x143a01dc0010022) (w 0x128c12584f30536 0x2db41e382e3158a 0x17b41a980f517b6 0xa201ec01b0076)))) (q (q (q (w 0x4c05388e9032a 0x1de4055802980e2 0xf402380498002 0x443dc84a70e0e) (w 0x6e000801b0076 0xee00e80590021 0x18fc00c837f07d5 0xca42e386750526)) (q (w 0x1ce424180f113da 0xcc05781af08fe 0x4425384c10642 0xf1c4cf879f00ae) (w 0xf600d85ed06a6 0xd4c06d89d11015 0xec01e879f0bda 0xb34381403b803a))) (q (q (w 0x1dc059881f001e 0x743d380110c4e 0x19413181d0801f 0xbdc075811706da) (w 0x32c0df82f30696 0x32c014403d80e2 0x3c3818031008f 0x3e00e803b0eea)) (q (w 0x3e007801d0f45 0x54400d80410dfd 0xe43894031801e 0x5f2018c00f0062) (w 0x2f6c279804b050a 0x3d41a98b8f05c6 0x3a01cc45d006e 0x7ba01dc01b008a)))))))) (q (q (q (q (q (q (w 0x4425380330642 0x10600d85ed001e 0x48400c83510049 0x26c09c85d30b9e) (w 0x10400a877b0652 0x4402b81590946 0x6c2f68a51001e 0x9601d80010efa)) (q (w 0x32c018800f0072 0xe4014802c8083 0xc845cc4039801e 0xf44df87090066) (w 0x17b452880310e16 0x9401ec01b001e 0x10401c803d0052 0xe63138090804b))) (q (q (w 0xd4c00780f50e49 0xb8c6668800807b 0xf43e482851336 0x1f7401ec35301ea) (w 0x1e0c008800f0072 0x382020c0250196 0xf400884a70072 0x5a01cc00f004a)) (q (w 0x1c4201ec32900ae 0xe43c180298052 0x1182012c0250082 0x1e408b809f08c6) (w 0x3c00d82711196 0x6c0198b988073 0x18e2020c00f0bda 0xcc02a404580c6)))) (q (q (q (w 0x14600d800f0bda 0x19c4596805f0089 0xca406e404584e2 0x15c02289c1109e) (w 0x1c413289bf00a2 0x6c2f68a510bfe 0x27b2028c03b001e 0xcc25180410086)) (q (w 0x294400884a70642 0x1df4007801b0bda 0x174c04d40338076 0x15c00a8329002e) (w 0x17b4528801102b2 0x43be801b001e 0x14401881fb0066 0xe401240158076))) (q (q (w 0x6411a819c8037 0x402b813f0006 0x94a00cc5d30007 0x96008801b0c52) (w 0x3544375801f0e11 0x18a400480f513ba 0xbc37f401f8022 0x4400d800f003e)) (q (w 0x31c252401f804a 0x6e00f801b0022 0xec38780470f01 0x3c3ec802b002a) (w 0x18409740158036 0x2449a87c6803f 0x3e007801b002a 0x116c041814b1605))))) (q (q (q (q (w 0x3c051870f00ae 0x6c00a801108f2 0x40c387400f8002 0x4c0058af9007e) (w 0x31c038801108f2 0x5400d800f0f02 0x16002800b8072 0x1eda007c0010499)) (q (w 0x160008779000a 0xc4461380a5017d 0x4e00585710982 0x74008800f0f4d) (w 0x8c0698118802b 0x18f44fe865b00d2 0x15dc19683350caa 0x21ac41e847f0af2))) (q (q (w 0x15041a9879f1002 0x743cd800b002a 0x3c00840158002 0x1d5423f8538801f) (w 0x1e9c2a083cf139a 0x1dd400a8277001e 0x1e6c0058011094e 0x3e000801d0f3e)) (q (w 0xda41948a15002d 0xbcc17b834b01d6 0x1e6c009879d037e 0x1c416c801d0f3e) (w 0x56000800f0196 0x1c0c19481590005 0x3c038801106de 0x2c00a8277003a)))) (q (q (q (w 0x2b441a9804c801f 0x560058571001e 0x128405288d71331 0x47418880130732) (w 0x2c2b885d7006a 0x4e007845d002a 0x60200ac4a3001d 0xa6c29b8ba111ae)) (q (w 0xb8c02785790b86 0x2f6c2508ad1158a 0x3dc009811d01ea 0x117401a800b002a) (w 0x2141a985d7001e 0x56005800f023a 0x1c067823f0059 0xbcc1a583690652))) (q (q (w 0xdc03880cb037e 0x1174009804b002a 0x18641b64007801e 0x4e003800b04ee) (w 0x4c2a285431731 0x9dc340836d061a 0xd4005811d04ca 0x1c2eb800f08ba)) (q (w 0x1c010800e800f 0x4e005835316f6 0x1e4c3708d5300a5 0xca402b86ff02b2) (w 0x4c3bc8873107a 0x2c2c7862b0022 0x42eb80070bfe 0xb6402487068027)))))) (q (q (w 0x134200ac0010026 0x17b4657884f13fa 0x2c00780070a82 0x5c0b8807a802f) (w 0x1504435883d0652 0x1c00580cb002a 0xacc02240158026 0xdbc196826517ae)) (w 0xb6400a827707a2 0x1c007800b0026 0x1efc0048004800f 0x2c001000e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,103366039699497),(2,12214632489),(3,121),(4,2040039),(5,112),(6,1769682),(7,86),(8,224),(12,116011094507561),(15,9445872501803837759637),(19,1294436),(20,1116993874939543592),(30,12349489213),(31,9798992004),(35,12282224680),(43,149),(56,1499315),(64,136901949841558),(69,136901815623813),(77,125358419968160),(81,16711622696),(84,136901949841543),(93,116010826104980),(94,2072760),(99,16711622839),(101,12416639016),(112,138546787582048),(143,123709689569425),(235,1139547611030364308),(243,62129320009815),(249,594274392832034776989878616197),(253,136351858475049),(254,138555177050236),(294,1139536065151549495),(453,125358017388676),(832,7583793193),(1164,62129320009766),(1167,62129655570480),(1204,139104932864184),(1249,68727060865084),(1328,508963389520142377),(1329,68727060881470),(1363,14698446996),(1401,180241),(1570,563012082606833700),(1705,1153045213557809297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x28c4b48a6303f9 0x241a987b7000a 0x2c00887bf0ef2 0x1e0a002c001000e) (w 0x3c22e80a3049a 0x2f40008011000e 0x3c0f3800a8027 0x2a9c0f9838a802b)) (q (w 0x354c25c811f0856 0x1c440ac8af30de6 0x1c2c7801100ae 0x400780f50016) (w 0x28c007c7830c56 0x2c00380130b1e 0x4c2c7800e802f 0x3112007c00b000e))) (q (q (w 0x116c05d837902e2 0x11e40058057001a 0x5c007801b8022 0x44253801301c2) (w 0x7a007c005000e 0x7ec23c81d70c4a 0x4008800b0b1e 0x62009c00f017a)) (q (w 0x1c24006832902b2 0x3840058a611386 0x11e400484a7000e 0x247c3bd400d8022) (w 0x142a08009001a 0x129c003801301c2 0x44007800b04ee 0x174c0ac809a801b)))) (q (q (q (w 0x1c444e18329007a 0x4c070800d03f6 0x442538005001e 0x1600080070016) (w 0x1406580070051 0x3e1948680801b 0x2c38881590006 0x340028071000e)) (q (w 0x25a407040038022 0x31c0038011094e 0x1c22003c0050006 0xc0048027002a) (w 0x340238004801b 0xfc007808a801b 0x68448c870701fa 0xd2c04080a905e6))) (q (w 0xc063807114c6 0x14003800d0016 0x31c00d400b8002 0x2400587b7000a) (w 0x80070006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h12 h14 h15 h16 h28 h32 h33 h36 h44 h47 h52 h58 h59 h63 h64 h78 h96 h100 h106 h110 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1044 21),(R u101 Z1988 101),Z3178⟩,⟨(R (R Z192 u76 76) u100 100),Z1215,(R u37 Z2281 37),Z3598⟩,⟨Z554,Z1429,Z2630,(R Z3968 u15 15)⟩,⟨Z902,(R (R Z1737 u33 33) u42 42),Z2838,Z4061⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1078 21),Z2035,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z344,(R u121 Z1265 121),(R u63 (R u47 Z2394 47) 63),Z3690⟩,⟨(R u78 Z647 78),(R u85 Z1488 85),Z2688,Z3990⟩,⟨Z936,Z1809,Z2888,Z4128⟩⟩,⟨⟨Z87,Z1129,(R u121 (R u106 Z2096 106) 121),Z3326⟩,⟨(R u1 Z408 1),Z1315,(R u57 Z2490 57),Z3774⟩,⟨Z753,(R u78 Z1543 78),Z2764,Z4013⟩,⟨Z972,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2926 57),Z4146⟩⟩,⟨⟨(R u65 Z130 65),Z1180,(R u47 Z2183 47),Z3496⟩,⟨(R u106 Z495 106),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2586,Z3902⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1603 u96 96) u127 127),Z2796,Z4040⟩,⟨Z1016,(R u37 Z1913 37),(R (R Z3099 u122 122) u123 123),Z1016⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1060 85),(R Z2009 u111 111),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z286,Z1224,(R (R Z2325 u110 110) u111 111),Z3639⟩,⟨Z558,(R (R Z1445 u76 76) u96 96),(R Z2642 u123 123),(R Z3974 u15 15)⟩,⟨Z908,(R u106 Z1758 106),(R Z2853 u127 127),Z4086⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1085 21),Z2051,Z3307⟩,⟨Z353,(R u121 Z1277 121),(R u47 Z2437 47),Z3701⟩,⟨(R Z670 u69 69),Z1500,(R Z2698 u100 100),Z3999⟩,⟨Z945,(R Z1813 u100 100),Z2901,Z4133⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1140 21),(R u121 Z2109 121),Z3412⟩,⟨(R u1 Z421 1),Z1326,Z2541,Z3820⟩,⟨Z764,(R Z1548 u96 96),Z2768,Z4021⟩,⟨Z983,(R u101 Z1892 101),(R u121 Z2939 121),Z4151⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u32 Z1190 32),(R (R Z2217 u111 111) u123 123),Z3505⟩,⟨(R u106 Z505 106),Z1370,(R Z2592 u122 122),Z3910⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2802,Z4044⟩,⟨Z1023,(R u101 Z1937 101),(R Z3104 u122 122),Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1065 85),Z2019,(R Z3206 u122 122)⟩,⟨(R u78 Z293 78),(R Z1232 u96 96),(R (R Z2351 u14 14) u42 42),Z3649⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R u21 Z1456 21),Z2674,(R Z3978 u15 15)⟩,⟨Z923,(R u36 Z1771 36),Z2863,Z4094⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1106 85),(R Z2058 u100 100),(R (R Z3315 u96 96) u127 127)⟩,⟨Z396,Z1293,Z2481,Z3746⟩,⟨(R u78 Z705 78),(R u32 Z1511 32),(R u37 (R u21 Z2716 21) 37),Z4003⟩,⟨Z957,(R u36 Z1831 36),Z2907,Z4137⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1157 85),(R u106 Z2158 106),Z3425⟩,⟨(R u65 Z443 65),(R Z1337 u122 122),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3854⟩,⟨(R Z774 u111 111),(R u32 Z1558 32),Z2776,Z4027⟩,⟨Z990,(R u101 Z1898 101),(R u121 Z2943 121),Z4156⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u32 Z1196 32),(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨(R u12 Z520 12),Z1384,Z2610,Z3914⟩,⟨Z883,(R u101 (R u65 Z1692 65) 101),(R u63 Z2811 63),Z4048⟩,⟨Z1032,Z1958,(R u57 Z3112 57),Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1073 85),Z2026,(R u63 (R u47 Z3225 47) 63)⟩,⟨Z334,(R u57 Z1245 57),(R u63 (R u47 Z2385 47) 63),Z3665⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u85 Z1478 85),Z2680,Z3983⟩,⟨Z929,Z1782,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4124⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1110 85),(R u57 Z2076 57),Z3321⟩,⟨Z403,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2485 u110 110) u111 111),Z3753⟩,⟨(R (R u78 Z720 78) u110 110),(R Z1525 u14 14),(R u101 (R u85 Z2742 85) 101),Z4008⟩,⟨Z968,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2911,Z4142⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1167 85),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3447⟩,⟨(R u12 Z473 12),Z1341,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3898⟩,⟨(R u78 Z807 78),(R u63 Z1571 63),Z2791,Z4031⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1907 37),Z3095,Z4162⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1201,(R u106 Z2261 106),Z3545⟩,⟨Z532,(R Z1392 u123 123),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3962 u15 15)⟩,⟨Z898,Z1712,(R u63 Z2815 63),Z4057⟩,⟨Z1037,(R u47 (R u37 Z1969 37) 47),(R u121 Z3138 121),Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1046 21),(R u101 Z1996 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z193 u76 76) u100 100),Z1218,(R u47 (R u37 Z2287 37) 47),Z3613⟩,⟨Z555,Z1435,Z2636,(R Z3971 u15 15)⟩,⟨Z903,(R u106 Z1755 106),Z2839,Z4062⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1080 21),Z2045,Z3301⟩,⟨Z346,(R u121 Z1268 121),(R u63 (R u47 Z2399 47) 63),Z3691⟩,⟨(R u78 Z648 78),(R u85 Z1490 85),Z2691,Z3992⟩,⟨Z941,Z1810,Z2889,Z4129⟩⟩,⟨⟨Z88,(R u21 Z1130 21),(R u121 (R u106 Z2100 106) 121),Z3327⟩,⟨(R u1 Z414 1),Z1317,(R Z2511 u33 33),Z3810⟩,⟨Z756,Z1544,Z2765,Z4014⟩,⟨Z980,(R u101 Z1889 101),(R u57 Z2927 57),Z4148⟩⟩,⟨⟨Z139,Z1182,(R u47 Z2188 47),Z3498⟩,⟨(R u78 Z502 78),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2588 u122 122),Z3905⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 Z1608 32),Z2797,Z4041⟩,⟨Z1017,(R Z1931 u166 166),(R (R Z3100 u122 122) u123 123),Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1061 85),Z2011,Z3186⟩,⟨(R u78 Z287 78),Z1227,Z2332,Z3641⟩,⟨(R Z560 u76 76),(R (R Z1446 u76 76) u96 96),(R Z2644 u123 123),(R Z3975 u15 15)⟩,⟨Z920,(R Z1761 u100 100),(R Z2856 u127 127),Z4088⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1103 85),Z2052,(R (R Z3312 u96 96) u127 127)⟩,⟨(R (R Z375 u16 16) u136 136),(R u121 Z1280 121),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3703⟩,⟨(R u78 Z698 78),(R u32 Z1501 32),(R Z2699 u100 100),Z4000⟩,⟨Z946,(R Z1814 u100 100),Z2903,Z4134⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),(R u106 Z2145 106),Z3415⟩,⟨(R Z429 u137 137),Z1328,Z2551,Z3821⟩,⟨Z771,Z1553,Z2769,Z4024⟩,⟨Z984,(R u101 Z1894 101),(R u121 Z2940 121),Z4152⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1191 32),(R (R Z2219 u111 111) u123 123),Z3506⟩,⟨Z512,Z1372,(R Z2593 u122 122),Z3911⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2803,Z4045⟩,⟨Z1026,(R u101 Z1938 101),Z3105,Z1026⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1066 85),(R u36 Z2022 36),(R (R Z3207 u110 110) u122 122)⟩,⟨(R Z296 u69 69),Z1235,(R (R Z2352 u14 14) u42 42),Z3651⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u21 Z1458 21),Z2675,(R Z3979 u15 15)⟩,⟨Z924,(R u36 Z1773 36),Z2869,Z4096⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1107 85),(R Z2059 u100 100),Z3317⟩,⟨Z400,Z1294,(R (R Z2482 u110 110) u111 111),Z3747⟩,⟨(R u78 Z709 78),(R u32 Z1513 32),(R u37 (R u21 Z2719 21) 37),Z4004⟩,⟨Z959,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2908,Z4138⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1158 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3427⟩,⟨Z455,(R Z1338 u122 122),(R (R Z2564 u52 52) u178 178),Z3866⟩,⟨(R Z775 u111 111),(R u63 (R u32 Z1560 32) 63),Z2777,Z4028⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z4157⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1197 32),(R u106 Z2250 106),Z3522⟩,⟨(R u12 Z521 12),(R Z1389 u123 123),Z2613,Z3915⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),Z2812,Z4052⟩,⟨Z1033,(R u37 Z1959 37),(R u63 (R u57 Z3117 57) 63),Z1033⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 (R Z1075 u69 69) 85),(R u36 Z2028 36),(R u63 Z3226 63)⟩,⟨Z335,(R u57 Z1248 57),(R u47 Z2387 47),Z3666⟩,⟨Z618,(R u85 Z1481 85),Z2682,Z3984⟩,⟨Z930,Z1785,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4125⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1111 85),(R u57 Z2080 57),Z3322⟩,⟨Z404,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2486 u111 111),Z3755⟩,⟨(R (R u78 Z721 78) u110 110),(R u78 Z1532 78),(R u101 (R u85 Z2745 85) 101),Z4009⟩,⟨Z969,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z2923 57),Z4143⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1168 85),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3488⟩,⟨(R (R Z484 u14 14) u42 42),Z1358,Z2579,Z3899⟩,⟨Z812,Z1591,Z2792,Z4032⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z3096,Z4163⟩⟩,⟨⟨Z173,(R u32 Z1202 32),(R (R Z2274 u76 76) u100 100),Z3546⟩,⟨(R Z538 u15 15),(R Z1393 u123 123),(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3963 u15 15)⟩,⟨Z899,(R u36 Z1724 36),(R u63 Z2823 63),Z4058⟩,⟨Z1038,(R u47 (R u37 Z1972 37) 47),(R u121 Z3150 121),Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1057 21),(R u101 Z1997 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z247,Z1220,(R u47 (R u37 Z2290 37) 47),Z3632⟩,⟨Z556,(R (R Z1441 u76 76) u96 96),Z2639,(R Z3972 u15 15)⟩,⟨Z904,(R u106 Z1756 106),Z2842,Z4063⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1081 21),Z2046,Z3302⟩,⟨(R Z349 u69 69),(R u121 Z1271 121),(R u47 (R Z2404 u15 15) 47),Z3694⟩,⟨(R u78 Z651 78),(R u85 Z1493 85),(R Z2696 u100 100),Z3997⟩,⟨Z943,Z1811,Z2894,Z4130⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1131 21),(R u121 Z2102 121),Z3328⟩,⟨(R u1 Z415 1),Z1319,(R u121 Z2516 121),Z3816⟩,⟨Z761,(R u78 Z1545 78),Z2766,Z4017⟩,⟨Z981,(R u101 Z1890 101),(R u57 Z2928 57),Z4149⟩⟩,⟨⟨Z141,(R u32 Z1187 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3500⟩,⟨(R u106 (R u78 Z503 78) 106),Z1368,(R Z2589 u122 122),Z3908⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2798,Z4042⟩,⟨Z1020,(R u101 Z1932 101),(R (R Z3101 u122 122) u123 123),Z1020⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1062 85),(R u36 Z2016 36),Z3199⟩,⟨(R u78 Z288 78),(R Z1229 u96 96),Z2343,Z3644⟩,⟨(R Z562 u76 76),(R u21 Z1449 21),(R Z2645 u123 123),(R Z3976 u15 15)⟩,⟨Z921,Z1765,(R Z2858 u127 127),Z4090⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1104 85),Z2053,(R (R Z3313 u96 96) u127 127)⟩,⟨(R (R Z379 u16 16) u136 136),Z1282,Z2478,Z3706⟩,⟨(R u78 Z700 78),(R u32 Z1504 32),Z2700,Z4001⟩,⟨Z954,(R u36 Z1822 36),Z2904,Z4135⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1144 21),(R u106 Z2147 106),Z3417⟩,⟨(R u65 Z434 65),Z1331,Z2560,Z3823⟩,⟨(R Z772 u111 111),(R u32 Z1554 32),Z2770,Z4025⟩,⟨Z985,(R u101 Z1895 101),(R u121 Z2941 121),Z4154⟩⟩,⟨⟨(R u12 Z152 12),(R u32 Z1193 32),(R Z2220 u123 123),Z3517⟩,⟨(R u12 Z515 12),Z1373,Z2594,Z3912⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2804,Z4046⟩,⟨Z1029,(R u101 Z1941 101),(R u63 (R u57 Z3106 57) 63),Z1029⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1068 85),(R u36 Z2023 36),(R (R Z3209 u110 110) u122 122)⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1239 57),(R (R Z2354 u14 14) u42 42),Z3661⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u21 Z1462 21),Z2677,Z3981⟩,⟨Z925,(R u36 Z1774 36),Z2875,Z4098⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1108 85),(R Z2060 u100 100),Z3318⟩,⟨Z401,Z1296,(R (R Z2483 u110 110) u111 111),Z3749⟩,⟨(R u78 Z718 78),(R u32 Z1515 32),(R u37 (R u21 Z2720 21) 37),Z4006⟩,⟨Z962,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2909,Z4139⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1159 85),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3428⟩,⟨Z459,(R Z1339 u122 122),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3868⟩,⟨(R Z776 u111 111),(R u63 (R u32 Z1562 32) 63),Z2778,Z4029⟩,⟨Z995,Z1905,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4158⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u32 Z1199 32),(R u106 Z2252 106),Z3524⟩,⟨(R u12 Z522 12),(R Z1390 u123 123),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3916⟩,⟨Z896,(R u101 (R u65 Z1703 65) 101),Z2813,Z4055⟩,⟨Z1035,(R u47 (R u37 Z1960 37) 47),(R u63 (R u57 Z3118 57) 63),Z1035⟩⟩⟩,⟨⟨⟨Z35,Z1076,(R u36 Z2029 36),(R u63 (R u47 Z3227 47) 63)⟩,⟨Z336,(R u57 Z1251 57),(R u63 (R u47 Z2388 47) 63),Z3668⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1482 85),Z2684,Z3985⟩,⟨Z932,(R Z1791 u33 33),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4126⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1112 85),(R (R Z2086 u33 33) u42 42),Z3323⟩,⟨Z405,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2487 u110 110),Z3756⟩,⟨(R (R u78 Z722 78) u110 110),Z1533,(R u101 (R u85 Z2746 85) 101),Z4010⟩,⟨Z970,(R u37 Z1876 37),(R u57 Z2924 57),Z4144⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),Z2170,Z3491⟩,⟨(R u78 Z491 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2580,Z3900⟩,⟨(R u78 Z818 78),Z1596,Z2793,Z4034⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1910 37),Z3097,Z4165⟩⟩,⟨⟨Z179,Z1205,Z2276,Z3553⟩,⟨Z550,Z1422,Z2623,(R Z3964 u15 15)⟩,⟨Z900,(R u36 Z1725 36),(R u63 Z2824 63),Z4059⟩,⟨Z1039,(R u101 Z1985 101),(R Z3155 u127 127),Z1039⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u21 (R Z1059 u5 5) 21),(R u101 Z2000 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z284 78),Z1221,(R u101 Z2322 101),Z3635⟩,⟨Z557,(R (R Z1443 u76 76) u96 96),(R Z2641 u123 123),(R Z3973 u15 15)⟩,⟨Z906,Z1757,Z2851,Z4084⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1083 21),Z2047,Z3304⟩,⟨(R Z352 u69 69),(R u121 Z1274 121),Z2435,Z3697⟩,⟨Z656,Z1496,(R Z2697 u100 100),Z3998⟩,⟨Z944,(R Z1812 u100 100),Z2897,Z4131⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1133 21),(R u121 Z2106 121),Z3385⟩,⟨(R u1 Z420 1),Z1325,Z2537,Z3817⟩,⟨Z762,(R u78 Z1546 78),Z2767,Z4018⟩,⟨Z982,(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4150⟩⟩,⟨⟨(R u12 Z149 12),Z1189,Z2205,Z3501⟩,⟨(R u106 (R u78 Z504 78) 106),Z1369,(R Z2591 u122 122),Z3909⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2799,Z4043⟩,⟨Z1022,(R u101 Z1934 101),(R (R Z3102 u122 122) u123 123),Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1064 85),(R u36 Z2017 36),(R (R Z3205 u110 110) u122 122)⟩,⟨(R u78 Z290 78),(R Z1230 u96 96),(R Z2350 u42 42),Z3645⟩,⟨(R u12 Z567 12),(R u21 Z1452 21),(R Z2646 u123 123),(R Z3977 u15 15)⟩,⟨Z922,(R u36 Z1770 36),Z2859,Z4093⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1105 85),Z2057,(R (R Z3314 u96 96) u127 127)⟩,⟨Z391,Z1288,Z2480,Z3742⟩,⟨(R u78 Z703 78),Z1507,(R u37 (R u21 Z2710 21) 37),Z4002⟩,⟨Z956,(R u36 Z1825 36),Z2906,Z4136⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1156 85),(R u106 Z2152 106),Z3420⟩,⟨(R u65 Z440 65),(R Z1336 u122 122),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3825⟩,⟨(R Z773 u111 111),(R u63 (R u32 Z1557 32) 63),Z2771,Z4026⟩,⟨Z989,(R u101 Z1896 101),(R u121 Z2942 121),Z4155⟩⟩,⟨⟨(R u12 Z155 12),Z1195,(R (R Z2221 u111 111) u123 123),Z3519⟩,⟨(R u12 Z516 12),Z1375,Z2607,Z3913⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2806,Z4047⟩,⟨Z1030,(R Z1957 u110 110),(R u57 Z3111 57),Z1030⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1069 85),Z2025,(R (R Z3210 u110 110) u122 122)⟩,⟨Z331,(R u57 Z1242 57),(R u47 Z2383 47),Z3663⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u85 Z1475 85),Z2678,Z3982⟩,⟨Z927,(R u36 Z1775 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4100⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1109 85),Z2064,Z3319⟩,⟨Z402,Z1305,(R (R Z2484 u110 110) u111 111),Z3752⟩,⟨(R (R u78 Z719 78) u110 110),Z1518,(R u101 (R u85 Z2736 85) 101),Z4007⟩,⟨Z967,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2910,Z4141⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1166 85),(R (R u106 Z2167 106) u122 122),Z3430⟩,⟨(R u12 Z462 12),(R Z1340 u122 122),(R (R Z2566 u58 58) u178 178),(R Z3897 u15 15)⟩,⟨(R u78 Z805 78),(R u63 Z1566 63),Z2790,Z4030⟩,⟨Z1001,(R u37 Z1906 37),Z3052,Z4159⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1200 32),Z2255,Z3525⟩,⟨Z528,(R Z1391 u123 123),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3961 u15 15)⟩,⟨Z897,(R u101 (R u65 Z1704 65) 101),(R u63 Z2814 63),Z4056⟩,⟨Z1036,(R u37 Z1961 37),(R u121 Z3137 121),Z1036⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u21 Z1077 21),(R u36 Z2030 36),(R u63 (R u47 Z3231 47) 63)⟩,⟨Z343,Z1256,(R u63 (R u47 Z2390 47) 63),Z3670⟩,⟨(R u78 Z645 78),(R u85 Z1487 85),Z2686,Z3986⟩,⟨Z934,Z1808,Z2887,Z4127⟩⟩,⟨⟨(R u65 Z71 65),Z1128,(R u121 (R u106 Z2093 106) 121),Z3325⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2488,Z3773⟩,⟨(R (R u78 Z723 78) u110 110),(R u78 Z1536 78),Z2753,Z4012⟩,⟨Z971,(R u37 Z1885 37),(R u57 Z2925 57),Z4145⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),(R u47 Z2181 47),Z3495⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2583,Z3901⟩,⟨Z830,(R (R Z1601 u96 96) u127 127),Z2794,Z4037⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z3098,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1214,(R u47 (R u37 Z2278 37) 47),Z3557⟩,⟨Z551,Z1424,Z2626,(R Z3965 u15 15)⟩,⟨Z901,(R u36 Z1728 36),Z2829,Z4060⟩,⟨Z1040,(R u101 Z1987 101),Z3158,Z1040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

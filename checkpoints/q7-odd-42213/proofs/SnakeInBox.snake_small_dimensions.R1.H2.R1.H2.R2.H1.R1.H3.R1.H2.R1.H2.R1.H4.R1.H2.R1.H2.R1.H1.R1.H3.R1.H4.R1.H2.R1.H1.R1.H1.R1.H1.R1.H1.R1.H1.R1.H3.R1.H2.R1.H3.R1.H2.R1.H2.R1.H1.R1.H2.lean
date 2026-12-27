import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2685111 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436333158) (lf 57349) (lf 57349)) (lf 125906229502117) (lf 876623) (lf 7584211047)) (node (node (lf 2751537157) (lf 15033172035) (lf 2751537157) (lf 2751537157)) (lf 1532079) (lf 7583965201) (lf 16712130775)) (node (lf 7748434236364146507923) (lf 8855234388183685070992) (lf 4501428942933745877018) (lf 3211543)) (node (lf 155035032051730) (lf 4228341815) (lf 9003074085041039229124) (lf 3211615))) (node (node (node (lf 873787397950718084) (lf 14362632278) (lf 873787397950718084) (lf 873787397950718084)) (lf 88859811120685952352403462) (lf 7315529805) (lf 62129856946257)) (node (node (lf 1207006484530044932) (lf 14362173526) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11611185293) (lf 745555) (lf 1007675)) (node (lf 12147925125) (lf 29140480991253) (lf 1810637) (lf 3309861)) (node (lf 10335977612) (lf 17181425840) (lf 128108608413863) (lf 3244399))) (node (node (node (lf 11074183301) (lf 13087604776) (lf 11074183301) (lf 11074183301)) (lf 26940786663433) (lf 5436465223) (lf 9445818464107209818288)) (node (node (lf 927828394321764486) (lf 15772467302) (lf 927828394321764486) (lf 927828394321764486)) (lf 11879702671) (lf 52232641372183) (lf 8188182590)) (node (lf 87421443301511) (lf 34638307581975) (lf 122609976598687) (lf 3260721)) (node (lf 53328528744465) (lf 6778560517) (lf 136904835899561) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957384) (lf 16040845519) (lf 2023635)) (node (lf 936845489248256136) (lf 11216124826914795126800) (lf 136904298930391) (lf 3195139)) (node (lf 18143619768341) (lf 4094124059) (lf 1153045214564909264) (lf 3162439)) (node (lf 55528357437477) (lf 118211393151111) (lf 62129722662989) (lf 123155503644696)))) (node (node (node (node (lf 286727) (lf 16644292728) (lf 286727) (lf 286727)) (lf 8412490009117514285188) (lf 1679555) (lf 7584210991)) (node (node (lf 2751668233) (lf 15435874371) (lf 2751668233) (lf 2751668233)) (lf 1053944579064430754) (lf 132505178595473) (lf 16577650871)) (node (lf 3556941843) (lf 3557187603) (lf 14967070875) (lf 3195163)) (node (lf 12550660251) (lf 12819325087) (lf 9003074083391570215076) (lf 3342687))) (node (node (node (lf 4630585349) (lf 15435874339) (lf 4630585349) (lf 4630585349)) (lf 100616656707719) (lf 6241755149) (lf 62129789829200)) (node (node (lf 13758505101) (lf 125359358771296) (lf 13758505101) (lf 13758505101)) (lf 1433647) (lf 14430134419) (lf 17248919773)) (node (lf 47830433718291) (lf 29140413874196) (lf 53332690001999) (lf 3227943)) (node (lf 14765162636) (lf 581699) (lf 8781695141208057757862) (lf 3252619))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 26391030841352) (lf 7449731143) (lf 1007667)) (node (node (lf 26940249612297) (lf 16108052592) (lf 26940249612297) (lf 26940249612297)) (lf 16040452263) (lf 51682885550102) (lf 17249018097)) (node (lf 118207768879239) (lf 34088551759894) (lf 53332690051153) (lf 3309875)) (node (lf 1335331) (lf 125357547602052) (lf 1117024664621465768) (lf 15771762704))) (node (node (node (lf 13356032135) (lf 12214362166) (lf 13356032135) (lf 13356032135)) (lf 483373) (lf 1712209) (lf 2056371)) (node (lf 1812111379) (lf 11879702673) (lf 136354476007638) (lf 3285391)) (node (lf 17593863946260) (lf 8254906427) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 55528894341157) (lf 1035941177349128326) (lf 13429734148749316948012) (lf 15771828248)))) (node (node (node (node (lf 1204357) (lf 12080930868) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 1794255) (lf 110620845065368920025317422)) (node (node (lf 92919001325703) (lf 1925315) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 132506252353681) (lf 9445854497302812360920)) (node (lf 3556941829) (lf 12282405043) (lf 6510321741) (lf 3178785)) (node (lf 14698373275) (lf 105015911309471) (lf 61029808365607) (lf 3309923))) (node (node (node (lf 4630814725) (lf 1335403) (lf 4630814725) (lf 4630814725)) (lf 127005338427527) (lf 14832738501) (lf 141303419363565)) (node (node (lf 1216014783430647814) (lf 131956428636256) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 4228243495) (lf 5570600981) (lf 140754267504860)) (node (lf 47832446984211) (lf 134152566751380) (lf 6376054863) (lf 3162411)) (node (lf 105014032031887) (lf 1630403) (lf 132506789404901) (lf 10604380176))) (node (node (node (lf 2617434119) (lf 136350717116456) (lf 2617434119) (lf 2617434119)) (lf 128104984289447) (lf 4058707078566841466894) (lf 67076786634802)) (node (lf 2951695242168969035784) (lf 8781505959783715618958) (lf 119311441649815) (lf 2105585)) (node (lf 118209782145171) (lf 855784546461073558) (lf 53332622934096) (lf 3309885)) (node (lf 811043) (lf 5302181895) (lf 909419) (lf 10200834072))) (node (node (node (lf 1140924423) (lf 125356540198966) (lf 1140924423) (lf 1140924423)) (lf 483363) (lf 53331750412305) (lf 9224480056518695862450)) (node (lf 5570224147) (lf 97318390276241) (lf 1794139) (lf 3178761)) (node (lf 119307280490633) (lf 16845889723) (lf 59930162520101) (lf 3260747)) (node (lf 88255274414894044026257412) (lf 5436399625) (lf 132507057823917) (lf 1335454)))) (node (node (node (node (lf 1335431) (lf 1597475) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 1053962173398220994) (lf 131407143362735)) (node (node (lf 92919001391241) (lf 16644595832) (lf 92919001391241) (lf 92919001391241)) (lf 3984766962290204639244) (lf 1080987069898670224) (lf 1153058410315186392)) (node (lf 12147925139) (lf 12282388627) (lf 1810651) (lf 3326241)) (node (lf 981886983952621714) (lf 1556656) (lf 60480052543526) (lf 3244397))) (node (node (node (lf 13221568645) (lf 16644333688) (lf 13221568645) (lf 13221568645)) (lf 8486322024707295297670) (lf 14832738445) (lf 141303419314353)) (node (node (lf 113810124972175) (lf 15772450916) (lf 113810124972175) (lf 113810124972175)) (lf 7449600047) (lf 5503483924) (lf 8255299647)) (node (lf 10256777044238822162438) (lf 1499191) (lf 123710025162959) (lf 3309867)) (node (lf 999886538786652302) (lf 630853) (lf 132506789404841) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 117659824472116) (lf 10134560903) (lf 10134560903)) (lf 128104984289417) (lf 14027448463) (lf 2007251)) (node (lf 792713258540826760) (lf 62125695672361) (lf 9076798002144061571222) (lf 17249018081)) (node (lf 118209782145159) (lf 1107989974220062870) (lf 141302345441489) (lf 3244351)) (node (lf 1859747) (lf 56630687948871) (lf 1958123) (lf 100065759117336))) (node (node (node (lf 13745036271621) (lf 131953610063926) (lf 13745036271621) (lf 13745036271621)) (lf 1417379) (lf 62128917192781) (lf 2007269)) (node (lf 12013707411) (lf 132503030833297) (lf 6241869851) (lf 3244303)) (node (lf 972861642219094152) (lf 173726931304500) (lf 59380406698020) (lf 3244381)) (node (lf 99517145063557) (lf 5369282568) (lf 15906676909) (lf 1597598))))) (node (node (node (node (node (lf 155653) (lf 1294443) (lf 155653) (lf 155653)) (lf 125905692565637) (lf 876635) (lf 62129856897103)) (node (node (lf 22541666230281) (lf 15033983072) (lf 22541666230281) (lf 22541666230281)) (lf 1925295) (lf 62128917192721) (lf 16712130743)) (node (lf 1220629) (lf 1466419) (lf 14967087323) (lf 3227927)) (node (lf 155037179535378) (lf 4228309039) (lf 9003074085041039229092) (lf 3277151))) (node (node (node (lf 1089541) (lf 15033720928) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 6241755205) (lf 62129856946225)) (node (node (lf 9731940485) (lf 15772336214) (lf 9731940485) (lf 9731940485)) (lf 15906218149) (lf 679955) (lf 2056411)) (node (lf 810731505810817156) (lf 33538661720085) (lf 1826911) (lf 3326245)) (node (lf 120956615032972) (lf 2097328) (lf 131407143297191) (lf 3285391))) (node (node (node (lf 13221666949) (lf 117659019165736) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 6376005711) (lf 9445818463007429755056)) (node (node (lf 927837190414786694) (lf 131956831289446) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 51682885648454) (lf 8188051518)) (node (lf 100615985504407) (lf 34088551858214) (lf 1008928926708973774) (lf 3309873)) (node (lf 158331889188880) (lf 6778626117) (lf 136905372803241) (lf 125353990062096))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 1044931881915941000) (lf 14966972559) (lf 2023603)) (node (lf 936845489248239752) (lf 11879702697) (lf 123709622509721) (lf 3227907)) (node (lf 13745439023113) (lf 8254890043) (lf 1153045214430691536) (lf 3211591)) (node (lf 29139809902597) (lf 127007486173319) (lf 62129722662957) (lf 125354526933016)))) (node (node (node (node (lf 286739) (lf 11274616867) (lf 286739) (lf 286739)) (lf 8412526040113556504708) (lf 1794253) (lf 7449927759)) (node (node (lf 79790579942186610048679940) (lf 15436636262) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417261) (lf 132506252353741) (lf 2039929)) (node (lf 29138736029701) (lf 3959873587) (lf 9224371956933029675162) (lf 3244315)) (node (lf 14698143899) (lf 12819292335) (lf 9003074085041038983332) (lf 3162467))) (node (node (node (lf 2483134469) (lf 15436374118) (lf 2483134469) (lf 2483134469)) (lf 127005875314855) (lf 14027432133) (lf 62129789829168)) (node (node (lf 13758472325) (lf 126458870415456) (lf 13758472325) (lf 13758472325)) (lf 3288719399) (lf 14698569875) (lf 1153058959936815324)) (node (lf 30238247673863) (lf 32988905898004) (lf 6510338135) (lf 3260711)) (node (lf 87421577519247) (lf 680003) (lf 9076843046387410583718) (lf 3187075))) (node (node (node (lf 1543577607) (lf 11275165736) (lf 1543577607) (lf 1543577607)) (lf 26391030824968) (lf 5302181903) (lf 811091)) (node (node (lf 2951623176328392572936) (lf 16643981419) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 12819226767) (lf 122610110881991) (lf 17249018081)) (node (lf 118209782161559) (lf 100617327796375) (lf 53332690051105) (lf 3178813)) (node (lf 303139) (lf 1630279) (lf 1117024664621449384) (lf 131951059927056))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 385059) (lf 6510223439) (lf 1859795)) (node (lf 3422724115) (lf 16174686383) (lf 123159866687640) (lf 3293443)) (node (lf 13745371906056) (lf 3959840795) (lf 15504023779) (lf 3162443)) (node (lf 55528894275589) (lf 1035945575395639430) (lf 13429720636300764741676) (lf 131951596797976)))) (node (node (node (node (lf 1335429) (lf 12214255651) (lf 1335429) (lf 1335429)) (lf 30239321546759) (lf 1925327) (lf 132507192058063)) (node (node (lf 84122371432581) (lf 16107044931) (lf 84122371432581) (lf 84122371432581)) (lf 4094009381) (lf 1080987069898670284) (lf 1153058410315284712)) (node (lf 10182836929063844724740) (lf 12550840499) (lf 1567305453124927564) (lf 3211553)) (node (lf 102815008776339) (lf 105015642808479) (lf 56631493189671) (lf 3342691))) (node (node (node (lf 9463472261) (lf 1925283) (lf 9463472261) (lf 9463472261)) (lf 127005875298439) (lf 15906480325) (lf 141303419363561)) (node (node (lf 87420906365063) (lf 136354475212896) (lf 87420906365063) (lf 87420906365063)) (lf 3154436111) (lf 6241689621) (lf 137455329968348)) (node (lf 47832446984199) (lf 1098977826827436180) (lf 12913153249393756520526) (lf 3195179)) (node (lf 122606218076303) (lf 1728707) (lf 136904835916005) (lf 10939924496))) (node (node (node (lf 4764917767) (lf 100067638165556) (lf 4764917767) (lf 4764917767)) (lf 97318121808009) (lf 14027448519) (lf 2023669)) (node (lf 97316511015053) (lf 1450033) (lf 135804250415255) (lf 2105569)) (node (lf 100615985488007) (lf 1107989974220161190) (lf 53332622934048) (lf 3326269)) (node (lf 1351843) (lf 6912925767) (lf 876643) (lf 10939990040))) (node (node (node (lf 22541666164743) (lf 126456051843126) (lf 22541666164743) (lf 22541666164743)) (lf 876603) (lf 62127843434513) (lf 2040053)) (node (lf 3025491222364862709779) (lf 132503030833321) (lf 6376104027) (lf 3211529)) (node (lf 84122707067016) (lf 12550824091) (lf 55531981545509) (lf 3293515)) (node (lf 99517413531813) (lf 5436383241) (lf 16175177933) (lf 11275583528)))) (node (node (node (node (lf 1597575) (lf 1335363) (lf 1597575) (lf 1597575)) (lf 56628540137479) (lf 1679437) (lf 1080995317913796782)) (node (node (lf 756683911430455428) (lf 123159664394326) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686309) (lf 1080987069898653840) (lf 1153058410180968664)) (node (lf 10268876933) (lf 12550824083) (lf 15101305037) (lf 3178789)) (node (lf 10403094669) (lf 17181425840) (lf 56631426072614) (lf 3309933))) (node (node (node (lf 10000375941) (lf 98967321215016) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 15906480269) (lf 9445818464107210014928)) (node (node (lf 113811198713999) (lf 131956697071716) (lf 113811198713999) (lf 113811198713999)) (lf 4058562945784431820814) (lf 6174572564) (lf 8255168575)) (node (lf 87421443301523) (lf 34638307680295) (lf 123710025162911) (lf 3326251)) (node (lf 999903581552459926) (lf 6778626117) (lf 136904835915945) (lf 9664225296))) (node (node (node (lf 11208302727) (lf 123157382692916) (lf 11208302727) (lf 11208302727)) (lf 792726454291169416) (lf 14966972615) (lf 2007219)) (node (lf 936828446616682632) (lf 62125695639569) (lf 9076770979996205891734) (lf 17248952545)) (node (lf 6715326495144419672198) (lf 9076653868811560468630) (lf 1013431976714764496) (lf 3277119)) (node (lf 1351717) (lf 56630687883271) (lf 1925347) (lf 10201096216))) (node (node (node (lf 1140924421) (lf 136351656640566) (lf 1140924421) (lf 1140924421)) (lf 1532077) (lf 53331750395921) (lf 2007221)) (node (lf 14161191059) (lf 11879653521) (lf 6376087635) (lf 3260687)) (node (lf 118757524684936) (lf 173726931304492) (lf 55531914428452) (lf 3277149)) (node (lf 125906229469349) (lf 5369266184) (lf 15906480301) (lf 14362591318))))) (node (node (node (node (node (lf 548869) (lf 1925278) (lf 548869) (lf 548869)) (lf 125906229436549) (lf 12175328519692063703106) (lf 62129856897071)) (node (node (lf 1677860873) (lf 15301640259) (lf 1677860873) (lf 1677860873)) (lf 1532067) (lf 132506252353743) (lf 16577781975)) (node (lf 29138736029715) (lf 3691421747) (lf 14832853147) (lf 3277079)) (node (lf 155037179789339) (lf 1432179320012849198) (lf 8707908163813707907236) (lf 3293535))) (node (node (node (lf 1409359877) (lf 15301640227) (lf 1409359877) (lf 1409359877)) (lf 96218610196615) (lf 7315497029) (lf 62129856716849)) (node (node (lf 95117487743109) (lf 131955757547606) (lf 95117487743109) (lf 95117487743109)) (lf 15906218125) (lf 5839151123) (lf 2056379)) (node (lf 1237015) (lf 32988906012708) (lf 53332690034775) (lf 3162407)) (node (lf 14765211796) (lf 1597507) (lf 9076870068535266394310) (lf 3309935))) (node (node (node (lf 13221798021) (lf 123156577386536) (lf 13221798021) (lf 13221798021)) (lf 26391030841380) (lf 7449747535) (lf 1007715)) (node (node (lf 927837191354310790) (lf 136354877866086) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 51682885648406) (lf 7382745150)) (node (lf 118208171548823) (lf 34088551858198) (lf 1008928926708908190) (lf 3326257)) (node (lf 158336117121048) (lf 6778560517) (lf 1117024664621465828) (lf 126453501706256))) (node (node (node (lf 11208417415) (lf 131953475846196) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 16040714383) (lf 2056419)) (node (lf 1204243) (lf 97318524493969) (lf 136903762043033) (lf 3252619)) (node (lf 18143619768329) (lf 4228341811) (lf 1859683) (lf 3227975)) (node (lf 55528894308389) (lf 127008023044231) (lf 62129722466349) (lf 126454038577176)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275624488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 1925325) (lf 7449927727)) (node (node (lf 84122371432583) (lf 1925187) (lf 84122371432583) (lf 84122371432583)) (lf 3288703013) (lf 123709085556881) (lf 136905641238745)) (node (lf 1677893637) (lf 3691405331) (lf 1810525) (lf 3277083)) (node (lf 12550627475) (lf 12819292319) (lf 1892455) (lf 3195235))) (node (node (node (lf 2483200005) (lf 876579) (lf 2483200005) (lf 2483200005)) (lf 127004935774343) (lf 14832771277) (lf 62129789599792)) (node (node (lf 13758734477) (lf 15033262176) (lf 13758734477) (lf 13758734477)) (lf 4228259887) (lf 6241804357) (lf 140754267570412)) (node (lf 47830433718279) (lf 99517749035156) (lf 6510338127) (lf 3309863)) (node (lf 105014032031895) (lf 811075) (lf 9076870068535266164902) (lf 3219847))) (node (node (node (lf 2617319431) (lf 15771959336) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 7449862223) (lf 811059)) (node (node (lf 2951695233922430500872) (lf 16644923512) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 16040583343) (lf 135804653084887) (lf 2105593)) (node (lf 100615985488019) (lf 105015642742935) (lf 53332689952801) (lf 3244349)) (node (lf 319523) (lf 5839118407) (lf 1925227) (lf 136349106503696))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 483375) (lf 7583965263) (lf 1859763)) (node (lf 5570207763) (lf 132503030849681) (lf 136354006220952) (lf 3326211)) (node (lf 17593863946248) (lf 4501284810151336230938) (lf 1876069) (lf 3195211)) (node (lf 88253503491431971867082756) (lf 5436399685) (lf 16175177957) (lf 136349643374616)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (lf 56628540153895) (lf 1794243) (lf 132507192058031)) (node (node (lf 92918464454789) (lf 16107724912) (lf 92918464454789) (lf 92918464454789)) (lf 7315234853) (lf 1008921229322190992) (lf 1153058410315284696)) (node (lf 10268876947) (lf 12148170899) (lf 15101305051) (lf 3244321)) (node (lf 120407194820755) (lf 860289795624386718) (lf 61029808136231) (lf 3178861))) (node (node (node (lf 10000343173) (lf 16107044899) (lf 10000343173) (lf 10000343173)) (lf 6715398561535624495238) (lf 13758931085) (lf 132507057856721)) (node (node (lf 113809185431687) (lf 126459138850916) (lf 113809185431687) (lf 113809185431687)) (lf 7449468967) (lf 6174687300) (lf 140753864851676)) (node (lf 10256632912558071889926) (lf 1098977826827436180) (lf 123710025195735) (lf 3244331)) (node (lf 122608365592731) (lf 1859779) (lf 128108608659625) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 128104984289445) (lf 14966989007) (lf 2056437)) (node (lf 97316511015049) (lf 26941189333009) (lf 9076798002144061571270) (lf 141303956250849)) (node (lf 118208171532423) (lf 1107989974220161174) (lf 53332622835744) (lf 3162431)) (node (lf 1368227) (lf 5839052807) (lf 1007723) (lf 92369177608216))) (node (node (node (lf 1677795335) (lf 12214689846) (lf 1677795335) (lf 1677795335)) (lf 10994736881380318609442) (lf 6510223437) (lf 16712114405)) (node (lf 10134659219) (lf 11879686289) (lf 6241869907) (lf 3178765)) (node (lf 972861642219094152) (lf 16845856923) (lf 59930162274341) (lf 3342667)) (node (lf 95119098552453) (lf 5369282628) (lf 16175177901) (lf 12080889908)))) (node (node (node (node (lf 1335443) (lf 1597603) (lf 1335443) (lf 1335443)) (lf 88858040197222780681601030) (lf 5436448837) (lf 1080995317913600174)) (node (node (lf 756688309476966532) (lf 125358687682646) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879686285) (lf 1728595) (lf 2056315)) (node (lf 12147957909) (lf 6863008549520194945170) (lf 15101305037) (lf 3195173)) (node (lf 14832328853) (lf 2097342) (lf 60480052314150) (lf 3342701))) (node (node (node (lf 11074117765) (lf 100066832859176) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 8707854109071898083468) (lf 9445818464107210014896)) (node (node (lf 96217938911367) (lf 136354743648356) (lf 96217938911367) (lf 96217938911367)) (lf 11879702695) (lf 1761367) (lf 7449862207)) (node (lf 100615582834835) (lf 34638307680279) (lf 123710025097375) (lf 3178801)) (node (lf 999903581552459918) (lf 827461) (lf 136905372803301) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 125356405981236) (lf 13355786375) (lf 13355786375)) (lf 1044931881915957412) (lf 16040714439) (lf 2056439)) (node (lf 7674638247921714299016) (lf 11215841098488869093392) (lf 9076798002144061472918) (lf 3162371)) (node (lf 7895918115861830975622) (lf 4228358203) (lf 1153045214564942040) (lf 3326271)) (node (lf 29140078370853) (lf 98531217821735768159698950) (lf 2056427) (lf 13087473688))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 1925293) (lf 7584096337) (lf 16443547829)) (node (lf 10403111059) (lf 16174686377) (lf 8255168603) (lf 3178773)) (node (lf 118757524668552) (lf 173726931255340) (lf 59380406452260) (lf 3293533)) (node (lf 125905424130181) (lf 647245) (lf 8855504637150434525356) (lf 15033679968))))) (node (node (node (node (node (lf 155655) (lf 16107421808) (lf 155655) (lf 155655)) (lf 6641602578041397330052) (lf 1695949) (lf 7584211023)) (node (node (lf 2751602697) (lf 15302418532) (lf 2751602697) (lf 2751602697)) (lf 1925307) (lf 123709085573265) (lf 16577781943)) (node (lf 1677893651) (lf 3959857203) (lf 14967070931) (lf 3326231)) (node (lf 10671579283) (lf 12819325111) (lf 9003056068993060733092) (lf 3318163))) (node (node (node (lf 2483101701) (lf 15302156388) (lf 2483101701) (lf 2483101701)) (lf 127005338443943) (lf 7315628109) (lf 62129722499121)) (node (node (lf 11611021453) (lf 136353804124246) (lf 11611021453) (lf 11611021453)) (lf 1062946280693858444) (lf 14698602707) (lf 16846119099)) (node (lf 30238247673875) (lf 32988906012692) (lf 6510338139) (lf 3211559)) (node (lf 14765211788) (lf 565315) (lf 9076870068535266394278) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 125355600674856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 22542538801160) (lf 6375989319) (lf 1007699)) (node (node (lf 1187857) (lf 16107044971) (lf 1187857) (lf 1187857)) (lf 11745419407) (lf 47834259308566) (lf 67077592039486)) (node (lf 100615582834823) (lf 30239925518358) (lf 1843297) (lf 3277107)) (node (lf 158336117121040) (lf 112163408068740) (lf 1080992019110461608) (lf 9664552976))) (node (node (node (lf 13355901063) (lf 136351522422836) (lf 13355901063) (lf 13355901063)) (lf 368675) (lf 8781650092566125265038) (lf 2056403)) (node (lf 1543675923) (lf 132503030849705) (lf 136904298930329) (lf 3260675)) (node (lf 18143619751945) (lf 4228341787) (lf 6913040483) (lf 3293511)) (node (lf 55528088969221) (lf 963883583311200390) (lf 13429734148749317144652) (lf 10201423896)))) (node (node (node (node (lf 1106053) (lf 12080021539) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 1695939) (lf 7449731119)) (node (node (lf 92918464454791) (lf 1597547) (lf 92918464454791) (lf 92918464454791)) (lf 4094042157) (lf 132505178579089) (lf 141303956185305)) (node (lf 3556974613) (lf 92484965266054652776169490) (lf 6510321755) (lf 3326235)) (node (lf 14698111123) (lf 12819226783) (lf 61029808365639) (lf 3228003))) (node (node (node (lf 4630683653) (lf 1925155) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 15906513101) (lf 62129655382064)) (node (node (lf 918828891648401540) (lf 15772418144) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 6241804309) (lf 140754267570396)) (node (lf 47832447000599) (lf 134152566751396) (lf 6376087639) (lf 3326247)) (node (lf 122606218076311) (lf 1614019) (lf 9076870067985174806694) (lf 83572547584016))) (node (node (node (lf 4764803079) (lf 131952670539816) (lf 4764803079) (lf 4764803079)) (lf 97318121824393) (lf 7449731087) (lf 679987)) (node (node (lf 2951695242168969052172) (lf 136355548954736) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 16040452239) (lf 122610110881943) (lf 17248952545)) (node (lf 118208171532435) (lf 135801968320663) (lf 53332555735073) (lf 3277117)) (node (lf 417827) (lf 6912860231) (lf 893035) (lf 10604445720))) (node (node (node (lf 13745036271623) (lf 123157516910646) (lf 13745036271623) (lf 13745036271623)) (lf 876591) (lf 62128917192783) (lf 1728691)) (node (lf 3422740499) (lf 11879686313) (lf 136354476007576) (lf 3350935)) (node (lf 17593863929864) (lf 12819325083) (lf 59930162520133) (lf 3244363)) (node (lf 88255274378863047984037892) (lf 4765294601) (lf 132507057823949) (lf 1294371)))) (node (node (node (node (lf 1204359) (lf 548899) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 1925339) (lf 132507191861423)) (node (node (lf 92919001325701) (lf 16643981379) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 1080978823360118928) (lf 1121531563521933528)) (node (lf 99516071190675) (lf 12550856883) (lf 15101305051) (lf 3293473)) (node (lf 120409073901723) (lf 17248542897) (lf 60480052543558) (lf 3195245))) (node (node (node (lf 11074084997) (lf 16107462768) (lf 11074084997) (lf 11074084997)) (lf 8486285992611741450374) (lf 15906611405) (lf 132507057660081)) (node (node (lf 96217938927759) (lf 15301697636) (lf 96217938927759) (lf 96217938927759)) (lf 4228243471) (lf 6174687252) (lf 8255299679)) (node (lf 10256777027746147745798) (lf 134152566636692) (lf 123710025195679) (lf 3260715)) (node (lf 855771350710796430) (lf 1613893) (lf 136905372803303) (lf 98965710602256))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (lf 128104447385737) (lf 16040730831) (lf 2007267)) (node (lf 114910844559497) (lf 62125695688745) (lf 8191327264458147414166) (lf 17249018097)) (node (lf 118209782210711) (lf 1107986125593821334) (lf 53332488618016) (lf 3211583)) (node (lf 1466531) (lf 6912794631) (lf 1941739) (lf 98966247473176))) (node (node (node (lf 2751537159) (lf 15772074038) (lf 2751537159) (lf 2751537159)) (lf 1433773) (lf 7583965261) (lf 16712114357)) (node (lf 10403094675) (lf 16174686381) (lf 8255152219) (lf 3211535)) (node (lf 118757524684948) (lf 1126004372998078618) (lf 59380406698052) (lf 3178845)) (node (lf 125905692598437) (lf 4698177544) (lf 15906676941) (lf 12215107638)))) (node (node (node (node (lf 1597587) (lf 14362001443) (lf 1597587) (lf 1597587)) (lf 88859811084653856798556166) (lf 6241787981) (lf 1974385)) (node (node (lf 1155085) (lf 126458199326806) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 712787) (lf 1007707)) (node (lf 99516071190661) (lf 1482805) (lf 1843421) (lf 3227941)) (node (lf 14832328845) (lf 17181425840) (lf 135805324288167) (lf 3211631))) (node (node (node (lf 13221601413) (lf 11274838056) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 1695823) (lf 8892402629997261095088)) (node (node (lf 113810124955783) (lf 15435915366) (lf 113810124955783) (lf 113810124955783)) (lf 12819243183) (lf 52232641470487) (lf 8188182622)) (node (lf 118207768879251) (lf 30239992635415) (lf 122610245099679) (lf 3211569)) (node (lf 999903581552427150) (lf 565253) (lf 132506789388457) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 126455917625396) (lf 10134610055) (lf 10134610055)) (lf 1044928033423917192) (lf 13893165199) (lf 2023651)) (node (lf 936845489248256140) (lf 11216124826914795126824) (lf 9076798001593970114710) (lf 3187075)) (node (lf 1253401) (lf 4094124083) (lf 1153045214564942032) (lf 3350935)) (node (lf 24741763391493) (lf 127008023109831) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 1677795333) (lf 14362894422) (lf 1677795333) (lf 1677795333)) (lf 1433763) (lf 6510223377) (lf 16712130791)) (node (lf 12013756563) (lf 16174686353) (lf 6376087579) (lf 3162391)) (node (lf 1269787) (lf 1564735) (lf 130307766132901) (lf 3342685)) (node (lf 99517413499013) (lf 745551) (lf 1957999) (lf 15302115428))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x130a468c3d30985 0xd62469c3d90a52 0x5a21a8c3510cc6 0x196c19b4359821e) (w 0xc441aa432d865a 0x4840fc832c91ab 0x236624f84c491af 0x1ac246dc6470d85)) (q (w 0xc9a358c6b50caa 0x237618286b5821e 0x162a46fc3d30991 0xd0a2c2c5850cae) (w 0x7bc13a8383041e 0x1b7c372871b0e6a 0x162e00686dd0dc6 0x169a167c2cf0185))) (q (q (w 0x5a2470c6630cda 0x180436048e3825e 0x239e324834491cb 0xd12474c64f0989) (w 0x127c25b48eb860a 0x4ec0a0802091db 0x135c33084dc91df 0x13763d1872a89af)) (q (w 0x1cae43285ed10b9 0x23c61c4838f0511 0x1a6634d86530d31 0x15ea34dc7ad0ed9) (w 0x17b42c048f38c96 0x23de344835491eb 0x1a5247cc0250651 0x14ec26c48fb8ce6)))) (q (q (q (w 0x23fe32386be91fb 0x127c25c49018986 0x1ba637486fa9207 0x1c2237dc6a506ed) (w 0x1c0409a47098f5a 0x241e3318330920b 0x5ca484c701026d 0xbbc144490b823a)) (q (w 0x243e1828328921b 0xd0a488c027004a 0xe8a489c2b70566 0x2b40d3491585fa) (w 0x24662ef86b2922f 0x17b4358491b8a1a 0x247e33486ac923b 0x180431649218cb6))) (q (q (w 0x1ce43c387729247 0x1a52492c275080a 0x19cc43349278d02 0xc5419849298cf6) (w 0x112c22789009257 0x113e33d86ae8897 0x1cea480c50d0d5d 0x136a39dc2750dde)) (q (w 0x8a41a8492d8cb2 0xc641aa492f871a 0x24ce326857a9263 0x1c0a49ac6a50511) (w 0x180436247038f52 0x1c1e3778706926f 0x8249cc29b0511 0x1ac244cc8391132))))) (q (q (q (q (w 0x18a249dc5210be6 0x75412f493d8c02 0x177c358493f83a6 0xe2414f82889283) (w 0x14ec26b4943871e 0x251e34f86c2928b 0x2526330866f06ad 0x142a4a5c6490d85)) (q (w 0x14ec3f9494d8d46 0x254632784b8929f 0x113a39cc73904e9 0x196c35549538a3e) (w 0x12ac0c7850a92ab 0x1fc43fc8020831f 0x5140a4813f0957 0x21fc47787fa8ff3))) (q (q (w 0xd5a477c7f91042 0x75c40a89578d12 0x19ec198495983aa 0x1b40be495b8622) (w 0xb1415e839892bb 0x258608d817c92bf 0x150a4b1c19b01b1 0x6dc22d85098a12)) (q (w 0x1a9c3384965837e 0x25a629584c292cf 0xfd24b5c64f064d 0x21c3d7496d876e) (w 0x25c63d486e292df 0x1dba4b9c00d0e6a 0x25c6202800d12e2 0xc924bac031048d)))) (q (q (q (w 0xef425a4977860a 0x62c28c850a92f3 0x25f62fb858292f7 0xd0a4bfc64d0685) (w 0x7942bd4981860a 0x1bb637786ec9307 0x12d4377c64b0aed 0x261e1de83f4930b)) (q (w 0x1f3a4c4c3110661 0x55c3e7498b871a 0x24ae08c892a931b 0x1b0a4c7c11912b5) (w 0x9124c8c37f0d3a 0xc5c144499383ca 0x265e090895a932b 0x266625b80e90301))) (q (q (w 0x19c24cdc47d0aa1 0x19dc349499d8d46 0x26860f2857c933f 0x16844d1c67f0d25) (w 0xe1c1ce49a58d9a 0x26924d4c289134f 0x193c25a49a58ce6 0x26b624f84c29357)) (q (w 0x13224d7c47d0aad 0x26ce29589b1825e 0xe724dac08907f1 0x18ba4dbc2ef11e2) (w 0x120c2aa49b988fa 0x26f61de84ba9377 0xe8c43189b70fe9 0x26fe4de8870936f)))))) (q (q (q (q (q (w 0x324e0c10f1379 0x1602371c6e50dc6 0x13ac34c46e58cea 0x271615e839a9387) (w 0x193c25b49c7858a 0x83412349c98652 0x1ffa4e6c0891397 0x19d434949cf871a)) (q (w 0x274e1de83f693a3 0x13aa4eac1890375 0x20c0b649d78a8e 0x259e253896693b3) (w 0x21724edc08907ed 0xef443849dd877a 0x8bc4ca835493bf 0x40c25d49e183aa))) (q (q (w 0x2796188832e93c7 0x1b024f3c2270511 0x188c1cc89e986fe 0x11f41fc49eb85a6) (w 0x69a4f7c08913db 0x43c48749f18312 0x25ce4b9827493e7 0xfd24fac20113c9)) (q (w 0x1cd413a49f788fa 0x1dbe3b784048e6b 0xcd24fcc47d130d 0x27f622789fb8cd2) (w 0xcc24ffc9510651 0x43c1944a018082 0x3fe07f831c9407 0x362502c0a7054d)))) (q (q (q (w 0x28c0d44a078366 0x282e18183349413 0x283604480850f69 0x12d2507c5f90b05) (w 0x1b740064a118a22 0x22412346dd8dbe 0x284e17f83a28dbf 0xcc250ac38d0731)) (q (w 0x2240b74a178206 0x286e16983989433 0x280a50ec12f098d 0x5b250fc1cb039e) (w 0x1d5c1c24a218256 0x10143b687ad1447 0x289e18b8376944b 0xd1a1f3c3b107cd))) (q (q (w 0x11f42aa4a29860a 0x131c32783469457 0x28be044816c945b 0x5ba516c12f1459) (w 0xf2c4f64a318216 0x28d60f282469467 0x37a51bc37f0731 0x14ac4214a39814e)) (q (w 0x28f60c381009477 0x36407080a90925 0x290604980da947f 0xd1a521c12502e5) (w 0x1b41fc4a45824a 0xdd41b98670948f 0x2926036817286eb 0x1a6c3c04a4b824a))))) (q (q (q (q (w 0x28c520469b880a 0x293616380c29483 0x1afa527c1870371 0x10cc2c14a518c12) (w 0x2956229855a94a7 0x15e252bc5df0c55 0x92252cc3290c9a 0xf7c2754a5b8112)) (q (w 0x1ab42bf832e94bb 0x1a5432e866314bf 0x249a530c6770d32 0xa6c197492789c2) (w 0x298e14f86ad0cd2 0x1a4a532c6010d7d 0x299e33f85b70daa 0x19fc2d9856b0b55))) (q (q (w 0x249e36c892694d3 0x28044f24a6b8cee 0x12a426d4a018622 0x12e2536c68902a2) (w 0x1622537c3bd11e6 0x18042ce4a71876e 0x159c2cc4a7387a6 0xc4c104832e94eb)) (q (w 0x1a41ab4a7784f6 0x76c1964a7980ce 0x29f622e861c94f7 0x166a53fc2a10351) (w 0x15ac2d34a818c96 0x2a1610a859c9507 0x165a543c6010b31 0xbac4d44a898c02)))) (q (q (q (w 0x18aa4d4c3a305ee 0x19142cb4a8b8c02 0x2a3e1f684b4951b 0x23c2548c5df0d59) (w 0x2a4e1ce83a305ee 0x2a5624f89dd0971 0x256254bc53b0ac1 0x14e42b04a998296)) (q (w 0x14742b14a9b890a 0x145c2ae4a9d8916 0x8da550c535153f 0xd540ea82bd028e) (w 0xf2c2d74aa386a6 0x16841ab4aa58bfe 0x4941ab4aa789b6 0xd40bb4aa9841a))) (q (q (w 0x19d434b4aab82f6 0x2abe33f85b3155b 0xfea558c11d0659 0x2ad60438ab38902) (w 0xe741d182f511e1 0x2ae63348330956f 0x14340818abb8d5e 0x15f255ec4b50972)) (q (w 0xcc40ed86691522 0x2a042634a91866e 0x2b0628f86ae957f 0xe1c1444ac38da6) (w 0x2b1e0c48376958b 0x2b2601a80370659 0x8d253dc10314f5 0xb16162834d00ca))))))) (q (q (q (q (q (q (w 0x131a565c5ed0d59 0x40c1964acd87a6 0x2b463698952959f 0x16aa49cc2bf1271) (w 0xc4c49c4ad380ba 0xcde1d18331066e 0xcba56ac5af0b91 0x16ba56bc6570cda)) (q (w 0x10bc2b14ad98d0a 0x1bb6376800c95b7 0x15ac2d886850b55 0x2b7e14f858895bb) (w 0xe72570c08707f5 0x27141a94ae386fe 0x50c40249c58716 0x2b9e119835695cb))) (q (q (w 0xcca574c0b7037d 0x248a575c67d040a 0x1a1c46a49238902 0x8341bf835095db) (w 0xd4416381be95df 0xaf41a84af18726 0x2bd62b3859a95e7 0x1a743594af787a6)) (q (w 0x18406c4af98bbe 0xb6c3e14afb80b6 0x23c41d04afd9176 0x2c06032835295ff) (w 0x2a62581c4810f5d 0xa7c3564a998672 0x2c1e2b585a4960b 0x2bce1c58af30741)))) (q (q (q (w 0xd42584c5ff0b5d 0xbdc1d14b0b871a 0x2c3e3328588961b 0xcdc33485d70d59) (w 0x82219bc39d0662 0xb3a588c03d0542 0x18452642cf88ca 0xb160ea82c4949b)) (q (w 0xc72588c1d31621 0x176430d431d83ae 0xfa61d883e88c37 0xf221e3c3af078d) (w 0x75411a43c9875e 0x8e60ea8238846b 0xfaa11bc1d5046d 0x176430e43eb8762))) (q (q (w 0x17f62eb85fc8c3b 0x81a104c1d30411 0x74c105420783a6 0x2c4e33b89e48417) (w 0x3fa58ac68311a9 0x1a0c4cf40ff86e6 0x24e60e9893886e7 0xcc253ec5d914f9)) (q (w 0x173c2f34b17823a 0x17ae2e785ea8bcf 0x8722f4c5cf0bd1 0x734110421d839a) (w 0x87e0e6821e8443 0xf72187c1cf061d 0x72c0f643dd8752 0x18462e8861083db))))) (q (q (q (q (w 0x7ba2b4c5d30ad1 0x72c0f841ef8396 0x24be0a9892e83e3 0x283a58cc67912f9) (w 0x1a1c4f04a0f8cf2 0xa161428a7693c3 0x2af2225c5310895 0x19ec5484a778cf6)) (q (w 0x162e0e5858a9523 0x32375c6eb0019 0x1b9c00646e18dc2 0x1b9e3988274801b) (w 0x9d2398c73304e9 0x1d1c18742758e6e 0xc3e3a4830e8e67 0x101239bc76b0809))) (q (q (w 0x1dc420247478eda 0x1dae3b984048e93 0x15a2202c7750809 0x1e4c2b4476d8f1e) (w 0x1dce3c685688ee3 0x15a23bac7910ad1 0x1eac3aa45698f16 0x1bfe3d586fe8eab)) (q (w 0x1d82392c7ab0e49 0x1eac37347618f56 0x1cde3d587368dcf 0x1c722b4c7ab0ad1) (w 0x1eb43cb471d8f5a 0x1b863d686e08f17 0x1d1a398c7ad0e61 0x1eb43b947478f5a)))) (q (q (q (w 0x1c7e3d4871e8ee7 0x1d92394c7a90e51 0x1ea43b647658f52 0x1d063d187408edb) (w 0x9d2006c7a30019 0x1e8c3a442758f46 0x1c5e3c387168e93 0x1df23b3c7870ecd)) (q (w 0x1e1c3c2477d8f0e 0x1bae3c386ea8f0b 0x1d723b5c7870ed5 0x1d7c391475d8ebe) (w 0x1c3e3af870e8e47 0x1d4a397c75f0e5d 0x1d7c38c47538ebe 0x1d163af87448e33))) (q (q (w 0x823afc8910041 0xecc010440f881e 0xebe1d780208767 0x823c3c8190041) (w 0xe94010478d911e 0xec61d88020874b 0x821dac3b50041 0x105401044098812)) (q (w 0x1e3e4208020882b 0x823c8c8870041 0x21fc0104793912a 0x1e8e43580208f2f) (w 0x823d4c88b0041 0x220c01047ab8fba 0x1f7642b80208f5b 0x1062010c7bd0041)))))) (q (q (q (q (q (w 0x207420c401f803e 0x5600a84188f7b 0x1ef200dc01b0831 0x20cc3af44199066) (w 0x3fe0eb80fe8ebf 0x1e323c3c1c90f0d 0x206c1d2478d9062 0xed60ec83b4874b)) (q (w 0x1dc23dec6771401 0x7443ba477183a2 0x15a60e885688eeb 0x1db23b9c1d10ee5) (w 0x20343c7476d83a2 0x1e4641387908f1f 0x1e5a3c9c8370f25 0x20543d147979042))) (q (q (w 0x1ea641587a88f47 0x1eb23d5c7d30f55 0x20443ee47ad9046 0x863d980208fbb) (w 0xd423d9c67b14c5 0x79452c481993c2 0x21064998324903b 0xc1c4b9485783ca)) (q (w 0xcac19381e30612 0x6c00f889890d7 0x92a43fc8cd002a 0x1a1c2d54883810e) (w 0xc9a445c22b110f 0x1094492488f860a 0x15e42bd85cf0522 0x22561e9885e9123)))) (q (q (q (w 0x132425283d50dc5 0x180442f49e1898a 0x12043174a0190ca 0x298e0f2832494b3) (w 0xe7417482f51589 0x2bec1ab4abd8746 0x1b02562c68902b2 0x1a742d78b1b8bfe)) (q (w 0xc0c1a24b1d8cca 0xafc16580d8963f 0x2c8e020832e9643 0xa24142c2850626) (w 0xe8c1ce87b3057e 0x2c440d44b25866e 0x25c2594c32d164f 0xfea595c4a30942))) (q (q (w 0x2cbe0448b2d88fa 0x192c19681db0af5 0x2cc625d84b50206 0x2cce21b82a30bf9) (w 0x198c35686af065e 0x148c26f4b358cba 0x25464a88326966f 0x1ac4357829f1269)) (q (w 0x2c9633d8b24926b 0xcc402082a30411 0x1ac43578669065e 0x76c10682449673) (w 0x2cee18889e506a6 0xa1618982850661 0x2cf617a82e90511 0x2c44125806d01c5))))) (q (q (q (q (w 0x1b8a59fc23b03b6 0x8542cc4b41824e 0x1ce25a1c5670c02 0xd041c0824503c2) (w 0x149c4a34b458706 0x11bc23c8404968f 0x14b42f084049693 0x2d1c5a485550c5e)) (q (w 0x49c37686eb168a 0x5bc0b4807d00e6 0x2d2e34f8500968b 0x2d362a7854d1692) (w 0x18b42b886b90ca1 0x3a40768b4d0c5e 0xe0439d87390dd6 0x83c19a8303068a))) (q (q (w 0x76c0f081e70426 0x59c0b0824b0492 0xd040b540e98206 0xc3407940ed8492) (w 0x101437584f509f2 0x1f403981650aa2 0x3b435e873b0e72 0x1a7c35f44f58702)) (q (w 0x15343128b4909f3 0x17f433486b2969b 0x2c4405380a9066a 0x18a25a7c67b0352) (w 0x1af43b58b518bc2 0x2d342a8852d0a4e 0x2d361c0873b0e72 0x8f4361852d1121)))) (q (q (q (w 0xd24324864d0616 0x14345a68b47068a 0x8ec0818161169e 0x2d4e16c82d70c3e) (w 0x1b125aac66709b5 0xd225abc54d0c4a 0x13e25acc16b0482 0x13e63128b490a4e)) (q (w 0x18ba5adc21514e9 0x2b1a48dc5571236 0x2d7e3528b5d8626 0x9225b0c39f167a) (w 0x25c25b1c16d0682 0xc2c4b94b65824e 0x18b435e855496cf 0x2dae59584b696d3))) (q (q (w 0x2db62a7846f08f2 0x178c2f0860709e9 0x1cc5b6862f0c5a 0xe0c07480ed00fa) (w 0x1a7c4cc850081d3 0x1cec3868b490942 0x59c5b644f584ea 0x19424ccc07d00e6)) (q (w 0x2cac37586b90eea 0x84c19d81070c56 0x3b40168295042a 0x13d44cc824b0492) (w 0x153c2a6846f08f2 0x1aa19dc3810706 0x5541f282890462 0x1e44145806d0166)))))))) (q (q (q (q (q (q (q (w 0x48408c873b01da 0x2d3c20286a50206 0x1434288850f0d66 0x181c35e88b50aa2) (w 0x18bc31685df0c02 0x22e43ff87c30676 0x187c11d80e9104e 0xe041c181c10cf6)) (q (w 0x173c2e8862a8677 0x7340e582449333 0x40c2868b4e96db 0xe9c3dd84b9096a) (w 0x2db419d87bb8756 0x70430f823b1332 0x84c08389728677 0x92407681e103ce))) (q (q (w 0x129c4bd40ed8496 0x4020f0c6a30a7e 0xc544bdc4a9029e 0x10125a7c119030e) (w 0x2cf43e64b6f8a1e 0x2cf25b8c839119a 0x2dce3dc8877102a 0x2dcc59dc6891675)) (q (w 0xa141cc833b16e7 0xdfc33d823b0382 0x143c2938b4a8677 0x1b8c385876f0302) (w 0x43408380731656 0xe041c18b4501da 0x11e4237899916da 0x2245b140ed96d2)))) (q (q (q (w 0x3438241818676 0x41c0288b458272 0x5bc0b68249021a 0xa145b94b4b96da) (w 0x2da42418a370476 0xcec0c0837f0cf6 0xcee0b083448303 0x236c3248b63896e)) (q (w 0x2da62a7854d0d86 0x40c0b08b1f0669 0x79c2f08970963f 0x1dac3cd85ea96e7) (w 0x2dde21284ba96eb 0x49c5b98b750a22 0xa541098b1f02d6 0x19ec125824903b6))) (q (q (w 0x152c25b4b1f96da 0xd14324864f0d86 0x181c58f816502ce 0x26645b4862f0c5a) (w 0x187c11d87bb168e 0x59c5b54b1f8382 0x1bb25b5c07d00e6 0x5b408681070256)) (q (w 0x41c0b44b7382de 0x1cc3764b79824e 0x2dce5bc8b7300fa 0x1554288852d0809) (w 0x2dcc5bdcb490aae 0x40c4fd86b296fb 0x12e40ed85df0a1a 0x22142bd8577096a))))) (q (q (q (q (w 0x2df41d583a7075a 0x19ec5b68b471332 0x2e06186834496ff 0x2c7c5bf4b83824e) (w 0x152c4d5836c963f 0x1a8400386c30306 0x1d4c39d822106fa 0x15d4202870f0e5e)) (q (w 0xdf614a8b470bc2 0x1ffc438838d1675 0x92c1be82489357 0x1a84361854b16d6) (w 0x17842f184050e76 0x180430386091356 0x2d1c23e862f0c5a 0xd521bec67b063e))) (q (q (w 0x2dae0ab8b3b871a 0xdf25bfc6890622 0x7045b689990f76 0x19421bec61f0476) (w 0x18bc31686b70ade 0x3c425c89ab0aaa 0x41c0b480ef08fa 0x2d2c03e80730dda)) (q (w 0xdf433d8b4716f6 0x12e21bec181163e 0xc44198856f8206 0xdf41d583a710d2) (w 0x26645b6867b163e 0x3a407641818302 0x82414d839881d3 0xc444f283310082)))) (q (q (q (w 0x8ec1bf80e910da 0x1fea074c89d10fa 0xa6c076c399071a 0x279419880410412) (w 0x3a458f886d0622 0x8ec5b689990302 0x143c25a40e98cf6 0x143c29385528303)) (q (w 0x914554816886fb 0x26ae286894090d3 0xcd2554c5730ca1 0x1aba58fc10303b6) (w 0xa6c1044b4b8d4a 0x76c081886896f7 0x1a2418889e50662 0x2e16044824a90d3))) (q (q (w 0x2e1e2a0853f10fd 0x18ba5c4c5671511 0x2d345ab4b8b8aea 0x2be435f4b8d8a9e) (w 0x181c5c7c62915f3 0x1444287854b080a 0xe045a6873b0a1a 0x19241a14b4d971a)) (q (w 0x1a8428889249723 0x1b1436185510c0e 0x5941234b93968e 0x7340e781cb068e) (w 0x18a42a686be972b 0x2e5e2e785d50ba2 0x2245ccc3bd07f5 0xb6416b8b8d1737)))))) (q (q (q (q (q (w 0x8ec30f82db0f76 0x13d25c6cb97172a 0x153c5ab854d0702 0x17ac303862889eb) (w 0x1e74288850f080a 0x2e7e1098346973b 0x41c0b0864f0dc6 0x109425d84b5021a)) (q (w 0x14b435e876b0c52 0x1cd45ce85510a4e 0x2e541c0873b0e72 0x84c5b34b9d972e) (w 0x2d641a48345021a 0x13bc26c4b599706 0xd0c10a88b50d0a 0x58425b864f093a))) (q (q (w 0x148c2a58b59024a 0x2e3427a8b9d1726 0xb5c2a3815f172e 0x187c16d87bb05b2) (w 0x12da5b3cb950476 0x18a25c6c6b30a1a 0x1a841c24b9d8bbe 0x13e42a686bf0eba)) (q (w 0x36227cc62516ae 0x2b142554b57814e 0x27944cb898f1622 0x19ec3fb87b10622) (w 0x2b165bf8870931f 0xb5c5cb84f91735 0xb4c16d898f158a 0xb6c3dd8b670476)))) (q (q (q (w 0x2caa27cc23b0c3e 0x12dc25d83c3078a 0x2d642a5852d0256 0x13d45a68b531726) (w 0x1eec16c82d70cf6 0x21b411d861f05b6 0x228444e87bf01da 0xb6c16984f9103e)) (q (w 0x277c59744f581d2 0x11e42ab44f9942a 0x8ec27c898e969b 0x194227cc2db05a6) (w 0xd0c2bd86bb095a 0x73c0e581d1104a 0x1744314498f839a 0x263c5be8b538b9e))) (q (q (w 0x263e1be85570aaa 0x72c0e885791049 0xcf4258865096cf 0x15dc121816d02de) (w 0x174c45b86c10af2 0x189c5b38b7d0baa 0xcf61be898f0c4a 0xb6c30f823b0f76)) (q (w 0x13e627a80e909f2 0xcf416980ed10d9 0x13d407484f910fa 0x3b60958b4081d3) (w 0xf7219ec47d1735 0xb4c1d144f58426 0x1eee08386e289f3 0xe7a4c7cac50ffd))))) (q (q (q (q (w 0x150426b4b4186fe 0x53c0aa889896fb 0x1cfc1c08730972f 0xa442e782e116b2) (w 0xab415786c096b3 0xeac1d384b49743 0x2e545bf88129747 0xabc3624ba58fde)) (q (w 0x191c5b14ba7855a 0x17fc3204b638c92 0x5b402882469753 0x1e2c39f4bab80e6) (w 0x10843c5c2e10bd2 0xef44c24bad8522 0x7045d38bad175f 0x17a25d8cb9b0a9a))) (q (q (w 0x10845d9c7370f2a 0x25e25dac5cf0522 0x2e8c5da8bb78942 0x2ebc2ab85530886) (w 0x2eca5d8c0e91762 0x17d457f4bb38b9e 0x2ee61488bb2976b 0xab41558b911741)) (q (w 0xb84373873c9723 0xc2c1c083429777 0x5b41208346977b 0x2f06017816e977f) (w 0x2f0e1d483a713b5 0x1012505c1db1415 0x15e409c85d30e0e 0x174c2bc4bc59756)))) (q (q (q (w 0x2f263a28404978f 0x2f2e15682ab0691 0x91a5e6c35f0ca1 0x166a5e7c1cd0396) (w 0x4ac5df4bd180a6 0x2eec39f830b0dc2 0x4340b74bd385c2 0x159c2bc4bd580fa)) (q (w 0x2f66226859697af 0x1f45e04bdb888e 0x2f460288bd09783 0x90c3268bad0af1) (w 0x2f2e0b68bbf1796 0x9ae1358bad16cd 0x1b7a5eec5670aed 0x19ec4f24bdf8442))) (q (q (w 0x2b3e567816e97c3 0x2b3a5f1c6d110f1 0x2eca5f2c1db0486 0x22442bc8269084e) (w 0x108c213857c9123 0x1eee3dd876e97cf 0x9a45f4c3850d81 0x1e945d082e10c22)) (q (w 0x1dac322875b0e8a 0x15e42e98749080a 0x2f945f38bb917ae 0x1d1629684f30a96) (w 0x2f823adc6d11125 0x2ee45e24be583b6 0x5bc0738be517ce 0x14b43a2808302da))))))) (q (q (q (q (q (q (w 0x1e2a3a2c54b09e6 0x1a241a9478b8522 0x1b0c1bf89cd0622 0x2f9c3c585790c8a) (w 0x2e9c07481c117ca 0x1e9c3978bde939b 0x191435f84450c22 0x2f945d58bd70af2)) (q (w 0x2f162aa8ba7175a 0x22425efc083159d 0xdfc5a386c30c8a 0x76c123820d06b6) (w 0x5b45e7812517be 0x15545e2808308e2 0xc443a28ba7139a 0x1d6c5d88be30d12))) (q (q (w 0x49c370489181d2 0x5b439f89cd8256 0xa3412181e705c2 0x2d945df4bc58396) (w 0x15f432685d31782 0x2f9c5dc8b670af2 0x10a40504b659756 0x1bdc37a80b10196)) (q (w 0x4ac09386e10dba 0x90c0f38bc502da 0x14b45b281cb051a 0x32e2a5854909e6) (w 0x19342598b590aed 0x8f4121816b068e 0x79c170873f139a 0xf741fc46f7851a)))) (q (q (q (w 0x1d9e30887a50ece 0x84c3b3844907f1 0x91a3b3c3470482 0x1afc3b381650682) (w 0x15e432686450d86 0x1bdc5f3878b17ae 0x2e440e0854f172a 0x1e8422286108def)) (q (w 0x19145e086e30d7e 0x15e42be8bab024e 0x9ac5e28bcb17ae 0x155423f8b91175a) (w 0x22445c880cb0dee 0x9ae5d880e90eb6 0x1ac237bc5f511e1 0x205443c87f7176a))) (q (q (w 0x1434169874510ee 0x1d145c880ca8e8b 0x1a745a086c28197 0x1434169867b0d5e) (w 0x1d9e33486ae8e8b 0x1d123c5c67b13f9 0x9ac5d880e90196 0x1d164a085768197)) (q (w 0x9ac06583a7075a 0x1afa065cbb10a1a 0x2f3a135c5d50ba2 0x1a8436148918112) (w 0x27f62138576939b 0x2d6628785110809 0x5b4093812b0dda 0x2d9e2ef86aa96cb))))) (q (q (q (q (w 0x14b42aa84450d7d 0x2eb62e78bc6972b 0xfea5d8c045075d 0x17d41044bb588fe) (w 0x2eac58f816e9773 0x41c50c4b1f80e6 0x2f544428825168a 0xc4433d8b1f145e)) (q (w 0x1cc5104b1f90e2 0x113c34e8b949757 0x2c7c5b984050da2 0x209445b85110a1e) (w 0x2d8258fc50d110a 0x1bde36886b10dee 0x2c7c0e087ff0f86 0x22ec45c88270a1a))) (q (q (w 0x91a58fc0e90196 0x6c3c84bbf805a 0x23c25e0c015003e 0x11ec5e9839f0516) (w 0x2e44368837d080a 0x22dc45c88270ffe 0x2de45b985570886 0x154c4c78825110a)) (q (w 0x263e5ea82d31176 0x2f225bcc41d0969 0xfec22682e10772 0x1b045a386c30516) (w 0xdfc4788b6916c6 0x2e44368839f0112 0x263c0e087ff158a 0x22dc44288bb163e)))) (q (q (q (w 0xb4c06588271172 0x1f412540cb81d2 0x1a2446a42e183ce 0xcb40ed824a931f) (w 0x32c044816f0206 0x2d8e1bf86c2963f 0x2c7e58f854f1735 0x135a5d8c1d31761)) (q (w 0x10844c24bc58a46 0xf2c5e24421883a 0x1445954bc5824a 0x9245d184b50b9e) (w 0x1084235898502da 0x72c0b7810d07f6 0x32c04483bd0496 0x1544b84bc7963e))) (q (q (w 0x1284251842108d6 0x92425a8b9b07ee 0x2e8c2e783bd0112 0x15da5e4c3bd130a) (w 0x1b025e5c5cf0ba6 0x67c06f4bd38d42 0x6c2a084890372 0x37a5efc1550166)) (q (w 0x119a5f2c0b90912 0x2e4244861307be 0xb845e44beb8a82 0x32c58f8bc7174a) (w 0xbac57f87fe85c3 0x1abc2fa86a50512 0x1b4445c88270d62 0xa9a58fc67b1176)))))) (q (q (q (q (q (w 0x2cfc47880a70bea 0x11ec3e182ff073e 0x149c3ff8b73080a 0x155c2a984690886) (w 0x21a44388b1f0a1a 0x22e4413867b0da2 0x22ec4428825116e 0xf743b2876e90d3)) (q (w 0xfec1fc83b9163f 0x2cfe2a6852d0a4e 0x1f0c45c88270ded 0x22ec43487ff0382) (w 0x2da41bf8b608def 0x143459f85510da2 0x92410a82130dee 0x1ffc3e18ac50112))) (q (q (w 0x221445d88690382 0xb8441388b9116e 0x12d2065c0e90196 0x14c5a28b2b16ca) (w 0xef4235847507ee 0x5bc0738bd51736 0x1e5a170c08902da 0x228c00f80150036)) (q (w 0x21f440f82e08def 0xb86065889d1142 0x2ea2434c38b0735 0x1a7437b86c10912) (w 0x1ac435685210a32 0x2d841bf88f10bea 0x1efc17f867b0da2 0x208417081c10ff6)))) (q (q (q (w 0x3a406588a51146 0x3a625084b48197 0xb86290851910fd 0x135a244c6a50d65) (w 0xfda562cb97170e 0x159c2bd4b3f8782 0x272e0ed89ca96cb 0x2d6a5b4c2eb073d)) (q (w 0xe7a5b9c3490d7a 0xb241444ba585fe 0x199435285ab0b4a 0x2ea635886af0bea) (w 0x1ab25e3c0a301bd 0x1ef41044bc98d4a 0x1ab25f6c67713ca 0x2fc61448bef8bea))) (q (q (w 0x1e8a479c8f30969 0x149c3b54bf38036 0x149c3b74bf58a5a 0x12840c04bf78a5a) (w 0x2fe622984928303 0x11ee288847b0aad 0xbae17b82eb0511 0xcba5fdc47f0aa9)) (q (w 0x2b3a5fec1d703a6 0xbac1d14acf83b6 0x23045678b6497ff 0x2ff404483bd17fe) (w 0x2b3c45c8bfe959f 0x16dc11d828517fa 0x1a0433b86d70d26 0x1d8c1ee4acf8196))))) (q (q (q (q (w 0x30061e584de97ff 0xef45984c03824a 0x301e36680ca980b 0x143460289af1175) (w 0x19dc603823b1672 0x1ab2567cacf0196 0x1ec2599c6691666 0xbfc3e44c099426)) (q (w 0x2ff41d18a931817 0x2c92604c1c11812 0x1f2a606c23b100a 0x1f0a607c8c9156e) (w 0x303c19e88b9156e 0x301c6048bfd181a 0x32c33b8acf0382 0x75c4ce8418959f))) (q (q (w 0x8d2603c3b50762 0x30262d585a50592 0xeca591cb230661 0x2a40d44c0d8952) (w 0xbb405b80de9823 0x304e05980d885db 0x30562a3815f09d5 0x1a0c60bc4eb0d29)) (q (w 0x2c8c5dc832e9833 0x2ee632e86630d5a 0x151c0af86d7182e 0x32c56786770476) (w 0x306e22b861c982f 0x1a5260ec76907b9 0x305c3668b35182a 0x32e0658677159e)))) (q (q (q (w 0x1552567c0851769 0x2ed623583f5088e 0xd1a60ac3cb09a9 0x1bac0768c178436) (w 0x165a60fc7390e6a 0xfd2222c4450882 0xa540f64c218796 0xf1408684ba9847)) (q (w 0x309e07e8198984b 0x30a634084e50d29 0x2fea615c6d70d31 0xb2c0614c2d8382) (w 0x23ea165c1bb0372 0x19ec19b48fb8d96 0x23ea617c6d3066f 0x30ce2738c318d06))) (q (q (w 0xc0261ac5ed0d55 0xe341ce4c37853e 0xe8c61b86b09873 0x2b9e3438ae6986f) (w 0xfa261dc14b02ed 0x51447e4c3d80ba 0x16c56948fd89c6 0x30fe51d884495a7)) (q (w 0x26a2620c5df0aed 0x1b3434a4c438da2 0x46c0d446958ce6 0x52c4a484da988b) (w 0xe744a186ac988f 0x148c2a849438746 0x180c1e785969893 0x2ee65dc8b349897))))))))) (q (q (q (q (q (q (q (q (w 0x31360bb805902f9 0x1aca627c03902f9 0xa7c3594c518bf2 0x315617a839898a7) (w 0x834540ca8111a1 0x237c1bf812506a2 0x17c4100858298af 0x16944d285a698b3)) (q (w 0x31762b5858298b7 0x234262fc5bd0d25 0x24c0b94c61893e 0x15ac3724c638236) (w 0x54c3c74c658b66 0x4643c74c67829a 0x1a0c5808b1498d3 0x1b2462f4b018622))) (q (q (w 0x31ae032823698bf 0xd4c07a80650f1d 0x15ac62d4c6d86aa 0x1a4a637c67f0b66) (w 0x1afa638c67f0b66 0xa545d94c738c0e 0x4a409686ec98eb 0x31de3b7840513c2)) (q (w 0x181c1e6844b08a1 0x114659e83a28897 0x15ea63cc71f0edd 0x31f62b38c7b877a) (w 0x1fca63fcb3d0731 0x2145594c81871a 0xd4403081be9907 0x321e0908aea990b)))) (q (q (q (w 0x31a2644c6ef0971 0x13ec25b4c698242 0x73c1a14c8b89e6 0x43c25c4c8d839a) (w 0x19c2647c3a70756 0x2582648c6750ad6 0x1b343574c93812e 0xe9c1d489f6992b)) (q (w 0x17b42bb8884992f 0x32661d683a70bbe 0x1b3c248c4910abd 0x32760fd832c9937) (w 0xfda52ac53914a9 0xea42634c9f80da 0x9342d34ca18756 0x2e8e2868ba29947))) (q (q (w 0x81a652c68509b5 0x290c2634ca78546 0x12e408183a910fa 0x1ac2521c3ab074e) (w 0x325c449875b1932 0x1b452184e31102 0x1d6e1d383a907ee 0xe9c1d4895d07ed)) (q (w 0xeac2b78ba30eb6 0x2f0c41f475b874e 0xeb41d3857a92bb 0x2572442c88503b6) (w 0x1f6c1968885193a 0xe9c1d5856f0eb6 0x1d6c64787da910b 0x2216442885512bb))))) (q (q (q (q (w 0x5d2521c5f70d65 0x2e8e08d81a90066 0x15824a9c6cb12a5 0x116c26d4561890e) (w 0x2640b9445b89b2 0x326633f8690991f 0x1942654c6770661 0x16cc64c4cab860a)) (q (w 0x135403384d89933 0x5541f084d6995b 0x32c63408694995f 0x169411884610c39) (w 0x55426f4cb38b56 0x138436a8690996b 0x17b42c14cb78d02 0x32ee1e385869973))) (q (q (w 0x19426d4cbd9632 0xeb41d48a88997f 0x3306048817a9513 0x26ea661c08502d9) (w 0xf8426f49bb8382 0x331e4788398998b 0x1ac261ac6791869 0x1b4c2ae4adb95b6)) (q (w 0x2f262f68bc89993 0x2532665c56b0b0d 0x1b4c3574ccd8a6a 0x334633c8aca999f) (w 0x32b2669c4810c59 0x16ec34b4cd5894e 0x2226544888899af 0x267a66cc0a901c5)))) (q (q (q (w 0x115c31e4cdb8dae 0x19d462f4cdd8c86 0x337e25384d898bf 0x23d2670c4690abd) (w 0x40c0b948f58cf2 0x3396367891c99c7 0xd42673c68906b5 0x14345b34ce996c6)) (q (w 0x16dc6154b678aee 0x19cc364869299d7 0x33be03483e899db 0xd5a544ca891125) (w 0x1746234cf18456 0x33b2679c68900b6 0x14343594cf58b6e 0x7ec08b833299ef))) (q (q (w 0xa841034cf98cfa 0x64e0c983768543 0x2f0e3ad8bc30fb5 0xd1a50bc311142d) (w 0xf946064cfb91d2 0x303634284d709b2 0xcba67ec2c30c39 0x243267fc1fb0626)) (q (w 0x1a1c1a9490d85c6 0x340e24f84c69a03 0x169c2d4868507cd 0x109c27984049a0b) (w 0xe041c189249a0f 0x342e02282069a13 0x872686c6c91239 0x343e2cb859b056a)))))) (q (q (q (q (q (w 0xdea688c56b1115 0xae41ae82750e9e 0xfe40b285548e9f 0x345636886b09a27) (w 0x1bb2244c4890511 0x1eaa68bc1090222 0x1fa400a801b003e 0x14542538ccc9a33)) (q (w 0x4bc4748344999b 0x17c0a180c091d3 0x96a02fca4d06a2 0xcda060c041006a) (w 0x118c26f4d1b8d9a 0x5da68ec0c307be 0x138c26b4d1f89d2 0x16d46884d218296))) (q (q (w 0x195c33286ac9a23 0x4cc5cf81ee9a47 0x1ce439a86eb0e3e 0xd1c02a84c6973f) (w 0x14ac46c4d258266 0x34a624f8acc9a4f 0x1fba695c3930fdd 0x1e1a696c78702a6)) (q (w 0xf4c2cd4d2f8242 0x2c5a698c1d1039a 0x2a1c4144d338622 0x19f46994d35906a) (w 0x34e663d88249a6f 0x34de0e881cb1a6e 0x202c2da85bf1a69 0x34e40e881cd1122)))) (q (q (q (w 0x34dc3e881d10396 0x7440e58c7a9a6b 0x34ca69dc8251a73 0x50c3f74d338cf6) (w 0x8a408c8d2e9a7b 0x97a69fc31106ae 0x34b669681f9006a 0xd3607a8d35069a)) (q (w 0xd341a980651a5d 0xd361888d3f01ea 0x34d407a834f1a59 0x194c197434f869a) (w 0xd42696c311069a 0x1e1a695c2231a56 0xd441bb822901ee 0x34ac14487ef0722))) (q (q (w 0xd3c696804103e6 0x20bc0e4834d0cba 0x2a0a1a6c95b0622 0x177c2bc434f845e) (w 0x34ae69888289507 0x1f4247fc8ff0989 0xd344058d371122 0x2246041816e869b)) (q (w 0xcda679ccf302f5 0xd1a696c6d3023a 0x2f3a697c1cf039a 0x34bc4094d3580da) (w 0x146c2fe86ac9a6f 0x35061008a0e9a7f 0x15426a1c2d3073d 0x24326a2c6b30a1a))))) (q (q (q (q (w 0x20bc0e4839916be 0x202c50d8b6c96bf 0x32341bf87ef16be 0xf1a1a6c34d1026) (w 0x148c5324b5f8866 0x34ae2d98d2a96db 0x2a1e0e881cd150d 0x7341a38a4b179d)) (q (w 0x49426f4a4b839e 0x33fe33e8cfe979f 0xf9a6a3c4a10ca1 0x5ca6a4c5a708ba) (w 0x35360a38d4b8122 0xd5c04b83190f0d 0x1a1c1158d4d02e6 0x12f41f58d3d0f0f))) (q (q (w 0x16e413043eb9a9a 0x91c4054d4f85fa 0x7340b9878700da 0x34ac41247878396) (w 0x35462958c609a57 0x203a6a9c6830d2d 0x243250fc34d143e 0x30d469d49a7934e)) (q (w 0x4d447f4d3b8d9e 0x1bfc39b86070a62 0x13dc21185130eee 0x2425b84b9121e) (w 0x20b440b81cb0016 0x147c69d88350a8e 0x73c328869d143e 0x127c1a6880f03a2)))) (q (q (q (w 0x10ec15285fc902f 0x1ac40d48679105b 0x205c08186d30d5e 0x194434e851f1a76) (w 0x74624f81d1039e 0xfac4148d111049 0x5ca1f5cd311a72 0x49468f48179a7a)) (q (w 0x7341f58813068e 0x205a1f5c4bd039e 0x202c52588131a6a 0x13a40ba43eb87d6) (w 0x20962888b4c902f 0x74450f83eb0fa1 0x72c0e7832883a3 0x744081834d101e))) (q (q (w 0x74469c8d2a83a3 0x19744a187ee87d7 0x20bc0e483eb0d26 0x74436681d10ce6) (w 0xfae1e989b083a3 0x19423f7c4550ac5 0xe4c0df49438d3e 0xd3e343834e9363)) (q (w 0x292e213841f0c5d 0x23fa5a6c317158d 0x49433684c9154a 0x14ac343835106a6) (w 0x34ae14f85fc954b 0x34da698c4f90489 0x74440f81250296 0x34d602283c6903f))))))) (q (q (q (q (q (q (w 0x160c2c08d378a42 0x334433286790d62 0x2b6e28d8ada9a73 0x20bc0e489a70745) (w 0x204c5718c8c8393 0x73469841c98392 0x72440541cd8396 0x4dc69741c9839a)) (q (w 0x260e8800b0012 0x20a400487871025 0xdec3a58a870dfe 0x1f4440f827104ce) (w 0x20d419283290206 0xd3440781cb039e 0x2650f81c90da2 0x1dd2005c75b0fb5))) (q (q (w 0xeb43b641c9875a 0x7361d687708397 0x1dca0e7c3ad0ad1 0x1b4449d41d1875a) (w 0x9c633f8c5a84cf 0x2f221a6c67d13e9 0x19fc64845698cf2 0x1d6e33b8c948dff)) (q (w 0x341a3b6c67b199d 0x1a2462347718b9e 0x1dd63298b348ee7 0x2ee23c3c5cf16e9) (w 0x20dc60747d18ca6 0x202e33d8b388fb7 0x2af2407c043189d 0x1a1468e48138da6)))) (q (q (q (w 0x20a632e8b1c903f 0x2fc2417c687154d 0x14c422548358cf6 0x126c20384988897) (w 0x16a432f85ac8933 0x16a618a8cf88937 0x2342210c41f0841 0x11b422545ad8a56)) (q (w 0x269e0f2890e8897 0x12d250fc1f317c1 0x1dc5958d1716de 0xfd41fb847508d6) (w 0x260a543c0090222 0x147c48e4aa78ace 0x25be044896e963b 0x26ae4bc89ab1341))) (q (q (w 0x1ac459ac82d0351 0x39c5e889729673 0xca419282ad06ba 0xc144c08347048a) (w 0xc924b9c009042a 0xc144b98245051e 0x221418288f9042a 0x8541238b5b0ba2)) (q (w 0x73432848f98ace 0x2d6e0f5832892e7 0x1a4a5b7c49f12f1 0x8541a34b758d06) (w 0x2f2609788d89773 0x2fc63518519089d 0x34e2607c5c319d9 0x1ac2623c6c90bda))))) (q (q (q (q (w 0x11a41fc44338866 0x316e044816a989f 0x345c5ac4c8d825e 0x324600489790972) (w 0xd0a64ac4ed0ab9 0x1662676c35d06be 0x25fe15782ad12fe 0x2f0267cc12f02d5)) (q (w 0x1442ce4bc19172 0x7241ea8601098e 0x112c202876b0dda 0x2ce2683c0090c96) (w 0x192c25b4d1d8a3e 0x34c6026821c9a5f 0x130c09483d912e1 0x15da4b8c00911b2))) (q (q (w 0xeee32583bb0bc2 0x4c469cc30d068d 0x1b7437e81129a77 0xa340f84d3d8012) (w 0x4fc08b81769aab 0x35660978cfa9aaf 0x356e23e847f0f95 0x35760a0813b0f59)) (q (w 0x357e32d865319e1 0x15ec2bb82950bd1 0x7c0104d618c96 0x358e3e4801b002a) (w 0x34f23f7c7ef0ab9 0x359609781310266 0x157a6b3c51f0d65 0x18b26b4c48b0a3a)))) (q (q (q (w 0x31ca6b5c2ab056a 0x43c40e4c738c8e 0x18b414887869adb 0x14409b4d6f8c52) (w 0x135a6b8c3450686 0x1afa6b9c06500d2 0x1b026bac69f0a5e 0x14c44924d7791ce)) (q (w 0x1ad26bcc0090a5e 0x121c00a4d7b860e 0x107c2a94d7d891a 0x245c94d7f8aaa) (w 0x21ae004886a9727 0x3236ec0090db9 0x24370400d8012 0x2cae0048b2a8dc3))) (q (q (w 0x1b8a376c0090dd9 0x2437546e38012 0x1ce600487388dd7 0x1cd239dc0090e75) (w 0x2437347358012 0x1cc600487308dcf 0x278213ac00904e9 0x245a249e18012)) (q (w 0x24960048924968b 0x1eea5ddc0091775 0x2407647bb8012 0x307e0048c1e81db) (w 0x1d3a63bc00918ed 0x24684474f8012 0x345e0048d169a13 0x21ca004c009173d)))))) (q (q (q (q (q (w 0x2e7e6a986970cfe 0x36063f280990f89 0x360e08a811b1131 0x87a6c2c1250989) (w 0x1ce26c3c6eb0e5a 0x1b8c3d04d898dd6 0x25a422483d50c22 0x23841ab47a191a2)) (q (w 0x8ac2da85a69b17 0x7944214d8d8ad6 0x26412d4d8f913a 0x19a411183569b23) (w 0x364e35984890cba 0x1a941ab82230511 0x1c826cac65d0cd2 0x8726cbc1ef0dd6))) (q (q (w 0x23ea6ccc7350e52 0x11f43164d9b89c2 0x5400d87ac9b3b 0x10126cfc8af003e) (w 0x146468c4da18dda 0xc543d54da38a42 0x16626d2c32f1592 0x13626d3c3470c9a)) (q (w 0x36a6254868902a2 0xca2219c4310865 0x19a44aa4dab83ca 0x2c0e58187ea92ab) (w 0x6a26d6c4e30ac5 0x7544f342a5854a 0x19840a5835493cf 0xb46cb4daf8cde)))) (q (q (q (w 0x3626d8c325064e 0x36ce0498b3d014a 0x18a26dac29f073d 0x36de30386bf0886) (w 0xef425c83230af9 0x36ee1e684c29b73 0x345c0e64dbd8a62 0x24126dfc3d307aa)) (q (w 0x7a419249058dc2 0x8b41f285aa9b83 0x39c69e4dc38d0a 0x14a4292876e9b8b) (w 0x371e15786108a4b 0xd441aa82231329 0xee46d049958d06 0x203e40783c69b93))) (q (q (w 0xd12678c68719e1 0x37361828dcb825e 0x21dc6e7c38d1009 0x9c434686ac9ba3) (w 0x176c2eb85d90bba 0x374e0f2824a8d1b 0xe5c3464dd58112 0x1ac2346c67f0d2a)) (q (w 0x8ac2d74dd78a3e 0x177433c86ac9bb3 0x34d42c14ddb8bae 0x10346efc5811bbb) (w 0x169a6f0c5db0bae 0x2f042e58993041a 0xb4c3568ddb0ca6 0x104c20685d90bba))))) (q (q (q (q (w 0xe5c2ed85d7082e 0x2f026f1c68d109a 0x21c31d85b11732 0xbfc6b1849508fe) (w 0x175c2ec884d1bc6 0x10342098d9f072e 0x2cac6484495882e 0x1c403d84490bc2)) (q (w 0xfec4c38d9d0c5e 0xef423f888d0b9a 0x1ec6ed88b880f7 0xbec17e8d631192) (w 0x367c1cb82d3092a 0x1ee20b840d0826 0x232224ac6871b19 0x11fc23e87c905fe))) (q (q (w 0x2e661db8c208c77 0x175c358851f00f5 0x372c43b407b872e 0x308619789e50606) (w 0x126c04482551099 0x287408183cb02d6 0xc0c327820d0662 0x176409783450692)) (q (w 0x9546514c219842 0x1692648c5db0bb2 0x1764651c5a700d2 0x29e42d74dcb8bb6) (w 0x378e2ed85d90466 0x5ec24f8a1d1a31 0xf9402e80671146 0x105c209840d0796)))) (q (q (q (w 0x1bdc496832e9bcb 0xd24122812f03b6 0xb14426817b1a32 0x16bc106825100b6) (w 0x10342ec82d31bca 0xdfc2ed84170826 0xb166f188771b96 0x9140ed867b065d)) (q (w 0xb4c1068251109a 0x242c276492d90c6 0x16bc1f2805d00ce 0x17646e582c5125a) (w 0x1d7a162c8630bb6 0x2c8c198867101f6 0x1fa2496c5db0bba 0x19ec4964de3823a))) (q (q (w 0x1a3403d8863058a 0x228c6108de2858b 0x1a1c342833110ee 0x218c1bf82c50ca6) (w 0xf9465a407b80f6 0x177432d86ac858b 0x1ee03d85d7072e 0x2c8a346c21515ed)) (q (w 0xd5a496c6530cc6 0x19ec3564af78296 0xe5c610c5d70bba 0xc1410a8342996b) (w 0x37960f28bc09bc7 0x37461bf8de31ba1 0x23226f3c8eb10ed 0xbec17e8d631246)))))))) (q (q (q (q (q (q (q (w 0x104c20682d31bd3 0x3d40be4deb882e 0x51c3af4ded82f6 0x37444604def827a) (w 0x36726e8c863109a 0x37a46e84df18c02 0x105c209840d05a6 0x1ee65a807b1182)) (q (w 0x2f0465ac1e51391 0x10343588ddb0a1a 0x37462eb84170826 0x29c26f4c2150491) (w 0x92c1fd8a7183b6 0x20126f9c5db0bae 0xfdc1e986f702ae 0x162443b83b706a2))) (q (q (w 0x9240ed820d042a 0x105c209840d0496 0xb4c04385db0bae 0xbfc6b1884d00f6) (w 0x37d620684170826 0x4946fbc10f02d5 0x8541a988769bf3 0x21c1248dfb841a)) (q (w 0x358c6fa86530cb6 0x104c20682d305fe 0x37d6426807b082e 0x180431683f10b39) (w 0x196c6fd82491192 0x213403d82d30ca6 0x1d7a6fec8b91bea 0x37b66f6817b0292)))) (q (q (q (w 0x37fe2c6868b0b91 0x203e347880f0fd1 0x16246ff88cd14b6 0x103412281db0b06) (w 0x233642685db0bae 0x10342e48089101d 0x22468c480f909a 0x203c2c180451bde)) (q (w 0x175c20b8413081a 0x21dc1a8858d0bb6 0x203e106884d042a 0x1fa40be80411bdd) (w 0x16242e480890d1e 0x175c036880f0b02 0x21dc1a8858d0bb6 0x203e106884d042a))) (q (q (w 0x160c2c686cd0b91 0x2334407824b03b6 0x176c2eb82d31bfa 0x213445c8df500f6) (w 0x233603d839c901f 0x8546ac480f901e 0x37f60a288049beb 0x37a446480871815)) (q (w 0x218c4c788771686 0xb4c6fe83bd1306 0x203c426856700f6 0x32c6ea88629817) (w 0x15b41698c0b1a32 0x104c20b86f7109a 0x37ea605c80f081a 0x21da6eac6890622))))) (q (q (q (q (w 0x7944318dd51bd2 0x21326eac24b0492 0x269c4314dfb8112 0x52c081811f10ee) (w 0x138c0bd817d1bda 0x21340368dfb0fd2 0x302c4578dd5101e 0x1bdc426807b05a6)) (q (w 0x203c2068413082e 0x218c0878dd09817 0x198c58b4dd19842 0x37b604182489bab) (w 0xc445518653162d 0x163403d868d10ee 0x1a36605884d101e 0xc4446a8c6b06a5))) (q (q (w 0x2f8449682089547 0x1ec141827d1546 0x24b6407856d0b1a 0x8546fa812f16e5) (w 0x1a3468c892d10ee 0x213420b8413081a 0x1fa2346c80f1816 0x8341a88dfb15ca)) (q (w 0x1ec16982450496 0x218c426880f03ca 0x854122492d8d1a 0x218c0f2892d10ee) (w 0x213440782d30d1a 0xf4c1fa468d9bd6 0x24b633f8694901f 0xe72551c68d1182)))) (q (q (q (w 0x2a8e03d8aa30d1e 0x9c25b9c4e10d31 0x23042ed85d91546 0xbec3e44aa38d1a) (w 0x26d41fc884d010a 0x31ae52d884c9817 0x31aa6f5c3bd1781 0x37ca635c20d04a2)) (q (w 0x18ec6054df38112 0x176434285af0796 0x37d634688c10bb6 0xbec6b184811815) (w 0x37ee20b8413081a 0x2241258a7107ed 0x21342ed85d70b96 0x34041e5865b1bf6))) (q (q (w 0x176c2ec82d30b5e 0x233403d86391192 0x104c20b8d191546 0x1a344608687081a) (w 0x105c68c82d318d6 0x32a538c40d0826 0x1acc6cf850d11da 0x104c20685dd0da6)) (q (w 0xf1a635c5d7082e 0xcb42c48dff8086 0x176c2eb840d0cfa 0x1c546fa81c69c03) (w 0x33e40b780ed0dee 0x218c0f1810f02d6 0xc04063888d1c02 0x8342e5828304fa)))))) (q (q (q (q (q (w 0x29c443b863914b6 0x2334044824b03b6 0x104c20b8d191546 0x29c642682d3081a) (w 0x228c6cf852b1859 0xf2c2d786850da6 0xbec1288dfb1ac6 0x176431c88c914e2)) (q (w 0x105c68c88cd0bb6 0x1a34460840d0826 0x218c0978a288c73 0x1a1443b832f1146) (w 0x83412686530cc6 0xf2c24d85a51116 0x358c46484811816 0x176c2ec82fb05fa))) (q (q (w 0x346434688c10c72 0x222e2068413082e 0xcbc2c18de510c5 0x76c2d388e10ca6) (w 0x224124824b041a 0x1764169888b109a 0x105c68c85db0bae 0x1a34460840d0826)) (q (w 0x76c2c146398c72 0x16043298c909117 0x29c62ed85d70b0a 0x374a551c6d90739) (w 0x16c45e08c0b810e 0x324620b8413081a 0x22e46f2c6530b05 0x8340ed81e50b4e)))) (q (q (q (w 0x21c6fac2490496 0xbfc6b185d705a6 0x1a3446082fd109a 0x103420984170bb6) (w 0x17646fa4dfb8bb2 0x16026fac5db0bae 0x9f4685c5831a16 0x3792700c5db0bae)) (q (w 0xf2c24d85a5049a 0x29c41db848107ea 0x23042ed85d70bb2 0x104c17d8d630d1a) (w 0x2d6a126c40d082e 0x1ce437581730206 0x228c69d81330702 0xd0c44685cd0d0a))) (q (q (w 0x29c61828347024a 0x29c42d283cb130d 0x21dc18283430572 0x2304106822b049e) (w 0x18e42ec85db0d1a 0x120431785e30c5a 0x2f0416982fb1ac6 0x105c6fd88c9049a)) (q (w 0x97a127c413081a 0x341402e800f0416 0x176413e824f0936 0x1a3446085db0826) (w 0x37ec464831f049a 0x52c68188a2849b 0xf2c11a8355024a 0x194c32d85a51b96))))) (q (q (q (q (w 0x264c0ed88b90b06 0x175c141820d048a 0x93e2ec85db109a 0x104c0b980671a09) (w 0x17642ed849b00da 0x21dc5e089a70206 0x169c32986871c02 0x9344268df5049e)) (q (w 0x104c20685d905a6 0x230403d85db082e 0x93618f86390d1a 0x1cd407881cb0ca1) (w 0x1dc1c183810b16 0xd1c1a181dd03c6 0x93e18282450492 0xb4c17f8c911ac5))) (q (q (w 0x230420b8413081a 0x36746cf4c918d1a 0x93c37b86b909c6 0xe040bd858b1a76) (w 0x78c03681250096 0x264c1a3834303ba 0x104c20682450492 0xc1444685cd082e)) (q (w 0x14ac31d8d44849f 0x104c20685dd1b3e 0x194c36985d7082e 0x104c2ec83e70b5e) (w 0x50446688c10bb6 0x40c0b981451146 0x2324127823f121e 0x201403682d30d1a)))) (q (q (q (w 0x18e4126884d1922 0x233635d86508c77 0x51445184a5098a 0xe0439a88050396) (w 0x340e2e68125068a 0x3cc291817f0375 0x4c425284c5100a 0x16bc5198d9e82ff)) (q (w 0x5fc37b868509c6 0x104c20685d90212 0x230403d85db082e 0x92c0f281dd1a06) (w 0x3244464824f041e 0x18e418282d3049a 0xc14681817b0d1a 0x3244464824f041e))) (q (q (w 0x7740f2868d0c72 0x5fe12682d30496 0xf743b783b907ed 0x181c32884bf09f6) (w 0x2f4c35083450d86 0x162c0e487690702 0x12fe37186eb0dda 0x5fc04680930ebd)) (q (w 0x7740f184bf01ca 0x84c31d824b03ca 0x22342e682d3049e 0xc0446483050d1a) (w 0x9f4126884d1922 0xd420bfc6390506 0x1ec0bf887715ca 0x46c0b9417f8c72))))))) (q (q (q (q (q (q (w 0x37bc49844bf95ca 0x12fc31c44fb8ebe 0x834426824900da 0x167c11984fb05a6) (w 0x93434688c102fe 0x232225fc07b0c72 0x12fc43b8c91049e 0xb4c426817f041a)) (q (w 0x5fe12686390d1a 0xfd408185750651 0x16bc09283cb02e6 0x176c2ec8a71068e) (w 0x1d3c1a2424f860a 0xc940818173024a 0x131225fc305121e 0x228c252852f0262))) (q (q (w 0x1c9c34286e10e8e 0x1c41e5821f0b5e 0x7ac2ba83fb07ea 0x1824303824f097e) (w 0x22342ed85cd0bb2 0x178c2f084811182 0x964128823b0c72 0x358c240862f0c5a)) (q (w 0xbf446482d305f6 0x9340bf85b51782 0x2304209840d082e 0x51c1f3424f8d1a) (w 0x1a1c1a885af0296 0x5fc128824f10ee 0x176c20985d9049a 0x18e434688c100f6)))) (q (q (q (w 0x1a1c57288d482ff 0x18e434688c100f6 0x1d7a126c17f10c6 0x6fa127c117023e) (w 0x12fe033825980c6 0x6fc06180d51215 0x18e403d84130506 0x2aac6ab83b08187)) (q (w 0x20cc0a280c30996 0x30e20983e70c72 0x2014061817f10c5 0x148c25f88048187) (w 0x228c1e5807b135a 0x1a3446080c307ca 0x30e032823480f7 0x22e206ac6531ba9))) (q (q (w 0x47443144bf877a 0x16c0b9863902fe 0x1694128823500ca 0x93443180d50b5e) (w 0x176c14185d902fe 0x1ec34688c10c72 0x5fe48284c680f7 0x3762126c94b0685)) (q (w 0x167e2ed85d90d0e 0x12ea31cc14306a1 0xb40f6463b8646 0x20ce0a281728d1b) (w 0x2342498c15706a1 0xec0d24a3391b6 0x196c1a94a71834e 0x324610a899295cb))))) (q (q (q (q (w 0x2a9a681c6ed0ed1 0x1b844844d05877a 0x2a061e98a809213 0x2afe1ed8133157d) (w 0x1cd26a2c1150ebd 0x52c1a84d578e3e 0x194c331832e9b97 0x376608489049bab)) (q (w 0x249265fc069197d 0x7945eb4de58c0a 0x37d603d83a29bdf 0x43c6fdc3bd0971) (w 0x240e1de89029c03 0x266a701c47d0c51 0x12f42754e058a56 0x382623e893c9c0f))) (q (q (w 0x29ca705c07b0741 0xe344984e0d842a 0x383e2ca8d9c9263 0x38462f185e11249) (w 0x384e0a28aab1819 0x1cd270ac06307d1 0xe341cf4e1781da 0x386e0ed89f29c33)) (q (w 0xe6270ec12702d1 0x308c2bb4e1f80f6 0x2ef45dd4c238af6 0x388636888c8977b) (w 0x388e296860b0d7d 0x25426face211be9 0x1e52712c10f077a 0xc245a24e278dce)))) (q (q (q (w 0x794087832a9c53 0x38b6083816a9c57 0xf142bd4e2f8252 0xf6c57a41e783ce) (w 0x14c420243db842e 0x5a407786e295eb 0xdf40878a030ede 0x38c644685cd17aa)) (q (w 0x11d41fd84230aad 0x38d607681689c67 0x359a71bc10f12a1 0x38e62eb85dd0cf6) (w 0x71a6e8c6d31ba1 0x92a71dc4050e32 0xc343284e3d82ce 0x21dc5bf88629c7f))) (q (q (w 0x390e10a86de9c83 0x1fa44268dd1115d 0x3916303862c9ba3 0x2241fd4e478886) (w 0x38e671c88629c93 0x249433d8d7b10c5 0x1544286850f0d66 0x17342ee86090c42)) (q (w 0x178c3f4888d0bae 0x38f2725cdf50bc2 0x191c25a84b70aea 0x38f631686bf0a9e) (w 0x37d471e86071c95 0x35ec4924e4b8fd2 0x18b4065860910c6 0x1534293852d0a56)))))) (q (q (q (q (q (w 0x15b42f185e11c96 0x37d43f4888d0b9a 0x39364cd8df49c97 0x1434726854d1be5) (w 0x392c45c86790d66 0x392e3f485d70bba 0x37d2727c2b10491 0x38ac4314e519456)) (q (w 0x15b4728852b0196 0x177448d4e2b8fd2 0x38ac45c867908fa 0x2e4a48dcdf51c96) (w 0x38f430486210e9e 0xa5c6fa888d0b9a 0x32d23a7c7e91236 0x14ac0658863021e))) (q (q (w 0x15b43f4874f0a96 0x5bc0398e308e9f 0x32c431810f03ca 0x1d3c728852d0a56) (w 0x37d43f4856d0bc2 0x1e1c23c8df28e9f 0x143472685270a5a 0x1d3c45c86790d66)) (q (w 0x175c2ee891b052e 0x1d3e6fa87e9111a 0x22342e68a371725 0x246e6e88df500f6) (w 0x2f4c431835d1af5 0x14b429589250196 0x178444685cd0a4e 0x32d66fa87e90ada)))) (q (q (q (w 0x37ce39a82130dc5 0x256c43b8381068e 0x193c32388630d82 0x584083810f021a) (w 0x152c25d84b50206 0x155a715c88d0b9a 0x35bc2128e2b084e 0x246c293852d196a)) (q (w 0xb5c16c86230c4e 0x1fa46e8888d0e9e 0x2362311cdf5109a 0x32c33d8c6b02c2) (w 0x15b46b688631842 0x32c6b688628c4f 0x246e4dc8df48e9f 0x1afc34f86a11249))) (q (q (w 0x173423c846f0c4a 0x19e4359446f911a 0x1544313850d1172 0x175c2ee846f0aaa) (w 0x246c16c82d70fd2 0x15b43a7446f9bea 0x16bc4e585888c4f 0x26d472483cb076e)) (q (w 0x180446086850112 0x176c2eb85d90c52 0x39023a7cdf50fd2 0x2f4c1ae83811af6) (w 0x1d3c23c8625124a 0x201431388b90cf2 0x149c296852b1146 0x246c16b82d908de))))) (q (q (q (q (w 0x37d43f4888d0b9a 0x11be4268dd10c46 0x188e094812d0dd9 0x189e1bf86d31c15) (w 0x12dc3a7c50d0d61 0x3084431810f11b6 0x1fa42eb86270da6 0x19c1f34627915e)) (q (w 0x104c115859f06a2 0x26e61bf8e1e9237 0x13244e5c47d1a25 0x1fa4237859f0796) (w 0x2c2a635cdf50c4e 0x16644028125041a 0x2994300864511fe 0x32d66fa8c6b1182))) (q (q (w 0x36341e589f91171 0x167e23785d90b3e 0x18a24fccdf50c4e 0x2d24689c62d0522) (w 0x1546cc821d0e5e 0x1a842cc85970562 0x299430086450d3e 0x228c34489f91182)) (q (w 0x8ec44685cd196a 0x37d4313833908de 0x35b65e487e8996b 0x12e41498c731249) (w 0xef40878e25121e 0x19e433d88b910c6 0x1434288850f0d66 0xe0c1c0847d0aa2)))) (q (q (q (w 0x22342eb85cd0bba 0x37466fa86270fd2 0x21da705c5111249 0x230265accb51ba2) (w 0x35b443b8c6b126e 0x31ae6fa8cb51146 0x37d449b89f91181 0x167c6fa49f9996a)) (q (w 0x31ac34489f88b3f 0x16bc1e589ca93f3 0x239c10688c10d0a 0x1764361824d126e) (w 0x37d431387e90bb6 0x32d463589f910ee 0x239e0878e388c4f 0x1d263a4877b0a25))) (q (q (w 0x108c3a4477b8a62 0x14344de88b89397 0x175c36986b11bb6 0x239e3f488af11ce) (w 0x1b8a4fcc5110aad 0x5b4083810d009e 0x149409788e3143a 0x189c44685cd093e)) (q (w 0x30042ce48e38fd2 0x18041aa820d0cde 0x23040ab838d1616 0x228c344859f100a) (w 0x37d431385230a56 0x300629586268b3f 0x55406c819f0371 0x235c3af80b3011e)))))))))) (q (q (q (w 0x177433d8b4f0d66 0x148c237807b0bae 0x3b41a2446f8c4e 0x22342e68bf71a12) (w 0x31ae313852d0fd2 0x176c2eb86790b11 0x22e41e18c6a996b 0xa4c1db8031196a)) (q (w 0xc1464584bb03b6 0x218c08788dd121e 0x1f2460088a308de 0x189c0e0854b100a) (w 0x239c2cf88770fd2 0x120c23787c89803 0x1acc2868557100a 0x37d42eb85dd0cf6))) (w 0x8df 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1182075622925584638699248678375628351238979588),(5,548888),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(47,7600914342913118437519),(61,1925297),(96,792726454291046533),(97,819750800968704151),(101,8412530502476195242009),(106,16577372313),(116,6174761028),(118,14647012062339038109700),(127,100067639189659),(191,1764772678842775185929809761976324),(192,6510305348),(199,1126021967399051411),(201,9224227823600260079763),(228,222108194734179),(229,218259904036963),(230,224307217989731),(231,213861857525859),(232,216060880781411),(240,14698602655),(243,55531914207237),(246,10773132750418941878276),(247,10773348923201055662084),(248,10773348927599370608644),(259,810742502202318980),(260,1026915284316102788),(261,1026919682631049348),(270,10846928735012546469894),(271,10847144907794660253702),(272,10847144912193109417990),(282,819750800968704134),(283,1035923583082487942),(284,1035927981531652230),(294,51681207705638),(295,1058445428503257222),(300,8191250689517163823239),(307,1974477),(309,876638),(312,1121527164670107874),(314,1806001728584532012),(322,1099003665954807976),(336,810740302977540228),(338,130306893258900),(354,74357461301979076927676551),(357,67102983763327300746215558),(359,131401304367238),(368,136354274590840),(373,1085496165540438178),(374,8892267488468435869836),(391,14905230450026009223186),(398,837769598330101906),(406,12148048020),(411,140749636386964),(413,2287643990609495269397),(414,508962289739964441),(422,125906363785389),(423,8781695141208258961583),(424,104465886920854),(428,29139205824534),(441,1153058409375260853),(442,9076897086833086128283),(446,6510305312),(466,80273342496835),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,62129185644621),(483,13691822212),(484,15302434948),(493,463926292795170823),(494,12027736550504854511622),(499,117661570228358),(500,126457663250566),(501,463922444504588313),(514,15053020595190753755202),(516,923326993851793540),(519,932334193106534532),(522,986377388634980484),(524,119860593524899),(528,6778658893),(537,17181548741),(546,56631426162767),(549,7584014415),(551,140754267373749),(552,1153050159950872721),(557,9076770979996205965462),(567,8670938088079377571872),(573,53331481591825),(580,73753182913658441327542434),(584,9445818456959444811921),(586,1071983720276615337),(588,131956429430928),(589,1071984270166769830),(597,86871217586308),(607,15772450885),(619,999917878962077846),(622,3285287),(634,807167736395659412763515887655),(636,2097201),(637,74357608731798882516779140),(644,1008928926440472731),(658,119687567288493311217205314),(688,9445746397715736682641),(692,140753663467707),(695,9999892548),(706,1062977070777794724),(709,144296340263207871467024375518977994047492),(719,129204898431073),(724,1031423831812808851),(726,56631359103058),(755,1639371844329701452),(756,1639371844329504812),(757,1639370194458083372),(766,1080994217999302828),(776,13503521126143398363182),(781,131957436235950),(782,131957436039342),(785,15089828501747556081668),(787,15771828318),(796,855784545655709849),(797,414368553207504933),(838,10773132750418941878293),(842,16712122584),(844,140754200363224),(845,12950091770787864870978),(856,17181802716),(858,32988906012697),(878,1751936540138848260),(879,22542538801177),(880,1769950938648330244),(881,1787965337157812228),(882,9187541525778134745284),(883,1751958533056086060),(884,3285263),(885,1823994134176776196),(886,1842008532686258180),(887,59380406575172),(891,981902380337037398),(893,104466155454618),(895,9224493560170953719986),(897,3252503),(899,3350807),(900,3219739),(903,3350811),(907,3318049),(908,3350817),(910,3219749),(911,3252517),(913,3350821),(914,3186983),(916,3252519),(917,1067452075250319412),(919,3350823),(920,1769972931565568044),(921,14757656497436332810258),(922,1783483730447679532),(923,14352044320389790793794),(924,1819512527466643500),(925,1842030525603495980),(928,3285297),(930,1153042457664700484),(931,14499618272979467206722),(932,32040076413534073967444034),(935,17181802589),(937,3350845),(938,3187007),(941,137455665381557),(942,3350847),(943,129202415255684),(944,3187015),(946,3252551),(947,140753864720563),(949,14942340130748496445506),(950,137454054768821),(951,14610298737421724516418),(952,15053034108739421585474),(953,7969961822626344386713),(954,1153057310400872629),(957,262472306053471627632829890626),(958,3318109),(962,3318111),(963,32946918338680239438708780),(965,1153042463033950356),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(969,1080944183911415920),(971,963850593599782998),(976,18611443528643608144297874386730500100),(977,819735405523927094),(980,1035908187637710950),(981,684627416702812184),(982,1008886589873487968),(985,140749636509869),(989,2150158270771006118223683948429316),(990,136901480063109),(1000,1153057309595181224),(1005,1153053456673406992),(1006,810728206269186100),(1015,1153045214430691535),(1020,118207768879236),(1029,1153046863697846440),(1031,56630687957060),(1033,1053966020145070225),(1035,74961665921306473675260040),(1036,8634116662475879710870),(1038,486444288650321940),(1039,571993285661066193087746924678),(1042,62128917159968),(1044,1130530513351917630),(1046,131957302001805),(1047,576949881743031782161245421718),(1049,968361341327933576),(1050,633900866870225203179308826786),(1056,454900949786730532),(1067,454900949786730537),(1076,140749770719407),(1077,2150098844208105591415721020260358),(1087,1117012568181407864),(1089,26391030824977),(1090,67),(1091,8560329705973257527462),(1092,15435964483),(1093,9003074085041039228965),(1095,32989040254996),(1096,184665178586120209),(1098,1035926876180766772),(1100,1116972980930379896),(1126,441404995788070962),(1128,56631157776466),(1129,463924093772251215),(1130,1107989974220185750),(1131,12148088965),(1132,6308945942),(1133,6308913214),(1134,32989040255001),(1135,56631157776406),(1136,1071984270166614182),(1137,71030000149454869429149728),(1138,67077793439806),(1139,15771828320),(1140,423386197889835033),(1141,34088551882774),(1142,6174728212),(1143,84122774044758),(1144,1053947327709200543),(1145,55531511775268),(1146,1085495068914892996),(1147,968378385771675798),(1148,3800484172986658922532),(1149,136905708282072),(1150,9076811512392851906713),(1151,60479448473622),(1152,140754267570269),(1153,6778707988),(1154,19949268380100378662846468),(1155,135806062076052),(1156,25994340200031293565616132),(1157,99516071198856),(1158,1053944579265732770),(1159,30240126828564),(1160,30240126607365),(1161,30239925592079),(1162,17181843625),(1163,120960037789850),(1164,137455329837165),(1165,8671010163817908199593),(1166,140753663467740),(1167,140753864851635),(1168,17181802675),(1169,62129319575569),(1170,262470492037476332793191841836),(1171,136905574064343),(1172,16442654772),(1173,16376045715),(1174,16711999704),(1175,100616656642183),(1176,118209782268063),(1177,55529901023268),(1178,77380255520407508405829794),(1179,62129319952446),(1180,1053947328648847525),(1181,17181843661),(1182,62129655570512),(1183,127554691555464),(1184,17181671533),(1185,53882177339442),(1186,8302007728899599098006),(1187,6308978750),(1188,116010759012502),(1189,6308741171),(1190,999920078253867162),(1191,1013432526134640680),(1192,37387422310420),(1193,137455665422517),(1194,140753327849651),(1195,968374537145335958),(1196,118208439959606),(1197,12282405012),(1198,548917),(1199,1433767),(1200,118757524570245),(1201,6493952053811352813704),(1202,67707742001203571594543246),(1203,74357940935341591244529842),(1204,53332153090118),(1205,45633759518740),(1206,13221101638),(1207,83572547723273),(1208,144296839291692997547825043323624452308996),(1209,15053092659383337893938),(1210,310770916827136005),(1211,32989040255012),(1212,6778749010),(1213,7932901679850289528979),(1214,9003056068993060806820),(1215,463901001477644326),(1216,34088551882790),(1217,454917442998018089),(1218,59380406648900),(1219,6778650694),(1220,134152700993684),(1221,105015642619928),(1222,968374535400382488),(1223,968378385771700374),(1224,16845889630),(1225,454892702644117542),(1226,616564868735153834017265303702),(1227,12282404997),(1228,7584178224),(1229,62128917299292),(1230,9076897086833690296498),(1231,1153058410315186357),(1232,486444289657053225),(1233,1153058410180968679),(1234,136904701436071),(1235,454893802491289620),(1236,1153054011462967458),(1237,9445187874386195423273),(1238,6308945990),(1239,62128917282848),(1240,8191178623676788686990),(1241,436896997308817433),(1242,43985163067417),(1243,1153020471996071988),(1244,1925183),(1245,508960090515251217),(1246,6778748948),(1247,1026920776773058580),(1248,55531511652377),(1249,9445854489604888641688),(1250,1153056756819443887),(1251,17181302951),(1252,50581091942420),(1253,32040076413534073967386690),(1254,6308741179),(1255,125357144858724),(1256,1153058410315186405),(1257,6778568712),(1258,999903583431549078),(1259,119311374155873),(1260,184665178586136593),(1261,38487470710809),(1262,125356405727284),(1263,125356539945014),(1264,14647138180723541983236),(1265,9999974468),(1266,134152700993700),(1267,8634116660276118233255),(1268,12818792558),(1269,67077793488945),(1270,62128917102600),(1271,508960088904769561),(1272,120958829715596),(1273,30240126828569),(1274,1099004215442186413),(1275,62128917102660),(1276,53331683287072),(1277,1130537659036631188),(1278,454917444675936324),(1279,37386952409108),(1280,1080990366486618164),(1281,29140413874201),(1282,1062946280693858449),(1283,67404108413587084887031944),(1284,120956212355205),(1285,1098977824813244453),(1286,92368640614409),(1287,1044961022799356068),(1288,53331817504836),(1289,17181843601),(1290,12282364063),(1291,134152700993557),(1292,22542136057876),(1293,1556529),(1294,391858252256043033),(1295,100617462063273),(1296,247715573369208839),(1297,1765445692438265902),(1298,2150158270771006118244577152778286),(1299,1126004372998119578),(1300,30240126844950),(1301,62128917299232),(1302,391851654179504153),(1303,22542136057878),(1304,238708374114467845),(1305,56631157776446),(1306,454892702174330888),(1307,1441855),(1308,936845491127328910),(1309,963862685744357416),(1310,7748434239112925577363),(1311,72543814246061062355009672),(1312,936832844864536709),(1313,1126034062630944973),(1314,83016819294246),(1315,9194569798),(1316,84122707066889),(1317,62128648724528),(1318,113260906021007),(1319,999886538518192270),(1320,67077793366063),(1321,73753035317191154129739940),(1322,8302025743849005637831),(1323,130299712094256),(1324,62129655119889),(1325,26391030841369),(1326,8523404687681248616600),(1327,77380476926379539509452978),(1328,1153058409174204597),(1329,454896551270432809),(1330,67077793439838),(1331,1121530463808970977),(1332,1121523316177813670),(1333,136904298913973),(1334,972895730301067411),(1335,6778290196),(1336,14765211781),(1337,62129319895078),(1338,60480052568102),(1339,140749635731524),(1340,1107994922022486151),(1341,12147007509),(1342,131957435981998),(1343,120957890240660),(1344,56631157776422),(1345,130298906689572),(1346,495452588557656105),(1347,262472607362476724417540202517),(1348,16106971203),(1349,62129655570480),(1350,67627347927110),(1351,50583038468167),(1352,1153021020342100036),(1353,1153054011462795423),(1354,1026919676925870100),(1355,9445746394417134698655),(1356,118209782243481),(1357,9445818456959042117839),(1358,1153054010859258061),(1359,1153045214564933848),(1360,1153045214363582679),(1361,16711950526),(1362,8523251546599468048471),(1363,463926291520200745),(1364,4501460462632102674469),(1365,118757524684933),(1366,1121531562716602584),(1367,136904701681880),(1368,12148048025),(1369,62126970511368),(1370,62126970707985),(1371,1153050158340235409),(1372,138005085331604),(1373,1153055659790868628),(1374,1153050159749546129),(1375,463918594066268167),(1376,140754267570401),(1377,16779215073),(1378,614083549412826601206813065336),(1379,1126004372998078623),(1380,12147826821),(1381,1153058959936856293),(1382,56630687973398),(1383,53330877554705),(1384,16779059381),(1385,9076843046387410083975),(1386,5030646720749273548753976197185702),(1387,15235195044),(1388,8781690634858913120422),(1389,140752589619405),(1390,8892371100950437871782),(1391,73752924623199418436657316),(1392,43985028849681),(1393,2097215),(1394,1108020211259728038),(1395,1040432131183132807),(1396,8191210148874180280465),(1397,1031423832416747653),(1398,1040435979809628310),(1399,100615380787239),(1400,999899734335545494),(1401,140749770711190),(1402,123314344738327250707513410),(1403,9076766458802244731033),(1404,1098999262740324446),(1405,792725353370058887),(1406,8855464055267173736489),(1407,9445786904820662419615),(1408,1121500773102297223),(1409,1080947483116970008),(1410,1153058959936331949),(1411,9076870068535266418886),(1412,9076838540037124833391),(1413,100616455315606),(1414,17181843629),(1415,9261364533069014925476),(1416,125355601207437),(1417,136901480063140),(1418,1121500773102297238),(1419,134152566751385),(1420,1044961022799618212),(1421,16040017982),(1422,140753663467745),(1423,2150187984959095415146879673450502),(1424,860283745827127432),(1425,134152566751365),(1426,9445786933408568770722),(1427,1026941672595169428),(1428,1026941673467609236),(1429,32039596730626465721270276),(1430,62128917086216),(1431,508960088770551833),(1432,99512581062724),(1433,77380255547433507169394853),(1434,1080994217999433876),(1435,9076766473646993752159),(1436,1153053461304803476),(1437,1107986125593763990),(1438,1053944579265675409),(1439,55530034888709),(1440,17181311039),(1441,508963389520142377),(1442,25994340335139282386731012),(1443,6510305342),(1444,123314603042287727034376258),(1445,140753864720571),(1446,1126004372998119583),(1447,118209647992979),(1448,508967237811044429),(1449,7584178256),(1450,9261373529272213880982),(1451,792728651904958600),(1452,15053020599040051101762),(1453,454892702778163205),(1454,1126004372998103199),(1455,15906414724),(1456,77379886387346209126998161),(1457,12818792542),(1458,56631627382820),(1459,77380476926306962950037572),(1460,140753663148207),(1461,1108003718115508383),(1462,122603734704231),(1463,6778749015),(1464,1116994974048518160),(1465,1153058409375604951),(1466,1153058410180968631),(1467,59929558360084),(1468,50583038468173),(1469,1026918033095172228),(1470,7969961827575153287318),(1471,118209782390943),(1472,34088551628819),(1473,34088551653395),(1474,26391030824985),(1475,9150589481488032718968),(1476,62129320009798),(1477,4169419068205819101221),(1478,1126034063099576340),(1479,9003001962018072412240),(1480,3691388975),(1481,2292174757820886732389191126466604),(1482,67076719501344),(1483,9150553421901131186296),(1484,13356277840),(1485,55530706247705),(1486,130299712094288),(1487,9187577554574280278070),(1488,8187682863),(1489,990910675546194053),(1490,140753663148177),(1491,6308634671),(1492,42540285942067391829864661129314746530),(1493,247720521641435143),(1494,7181475876),(1495,7248584796),(1496,108312969494662),(1497,33853944744784538091667500),(1498,53331616104480),(1499,6778749019),(1500,463901001544704022),(1501,33853833920188962826453008),(1502,277330607363507519032045912080),(1503,184668476852469765),(1504,1026940575633997924),(1505,548905),(1506,972895723387936791),(1507,936845489248256133),(1508,51682885427225),(1509,7181475908),(1510,549493036112388155),(1511,9076798001593970114583),(1512,56631425687559),(1513,7382483003),(1514,22542136057861),(1515,59380540940324),(1516,463924644064911430),(1517,56631426277455),(1518,59380540940356),(1519,40047740004103236916432252929966219399),(1520,12282405028),(1521,141299458900022),(1522,8892262985418564313228),(1523,55531578957860),(1524,11732678730510846312494),(1525,8892371093253319286929),(1526,9187505470039859232936),(1527,1153058959936856237),(1528,17181663413),(1529,579421832443704358700487573558),(1530,14942340134597927993410),(1531,14610298741271156064322),(1532,1080987069898653895),(1533,53332622442513),(1534,16376045731),(1535,14462706768234515324934),(1536,15771828257),(1537,9076798001593969074199),(1538,12147531868),(1539,4990076940713688697035309785858180),(1540,609136625549358428175966994566),(1541,454892702644117521),(1542,69823657410009289765077124),(1543,136905708413097),(1544,120960037585041),(1545,6493970066010503446663),(1546,9076798002144061571143),(1547,463901001544548359),(1548,77380440032886443281408152),(1549,131957436063918),(1550,15053002578593220976646),(1551,144296838723706290810476723457673614475268),(1552,17181794485),(1553,88255311515560969450618884),(1554,55531511422981),(1555,981886983952621719),(1556,1153058410180829337),(1557,136905372795096),(1558,53332622385169),(1559,123707206156436),(1560,136904298922167),(1561,136904298651801),(1562,1153058959735431388),(1563,9445813950607816720528),(1564,17181368479),(1565,972895729294188692),(1566,126457663250569),(1567,1008923975550230568),(1568,130298906689604),(1569,132506856120482),(1570,120956547858565),(1571,136905372795109),(1572,122602056810576),(1573,62129319985231),(1574,118757524668551),(1575,14026326024),(1576,1126034062630944941),(1577,1126034062026612909),(1578,12752101521),(1579,6751972253422200602687),(1580,73753367372096930460377261),(1581,22541666271252),(1582,9003074085041173471396),(1583,136905708413157),(1584,6912983127),(1585,84122707042437),(1586,1121526065091354820),(1587,6752265023136403062824),(1588,815243901531111464),(1589,4766742619949857187123010197618692),(1590,609123930057148854216512536616),(1591,136905171460325),(1592,1153058410180960485),(1593,62128715882575),(1594,33853944744784538091667493),(1595,2150168177918503742550628370685956),(1596,10810269458237556883522),(1597,6778798116),(1598,6913040420),(1599,1053946778892910737),(1600,105015642751016),(1601,62126970576913),(1602,8191210153272226791559),(1603,125906229543045),(1604,59380406452244),(1605,6376087572),(1606,391843406902665236),(1607,761192459732680849),(1608,3800484172986658979881),(1609,118758598451333),(1610,77380403053828803833544856),(1611,7584096323),(1612,9445854496202428293336),(1613,1085491220154384529),(1614,125906229469332),(1615,9194487876),(1616,5839020054),(1617,9076870068535266394247),(1618,8523368657784919343254),(1619,1067452079008948356),(1620,136901345820820),(1621,549493036112338997),(1622,9076798002144061571207),(1623,8191327264457945768071),(1624,16711876823),(1625,609139043437913678975786860679),(1626,129207985799332),(1627,9187577559523157352663),(1628,9003096603039176081572),(1629,73753035317191154062360708),(1630,9003056068993060470916),(1631,9076770979996205637767),(1632,972870438513459335),(1633,17593863946257),(1634,74357129229057803783684231),(1635,1053939081371992223),(1636,123709958095064),(1637,9003056070092773687460),(1638,123709756727450),(1639,137455329878236),(1640,140754267545829),(1641,62129789337617),(1642,9076798003793396162695),(1643,9187586568371612352681),(1644,936861434247258248),(1645,1121531563320606901),(1646,9445818463007429746864),(1647,9076798003793396162710),(1648,1153045214564941905),(1649,84122706968597),(1650,132506520920284),(1651,7932955736241568268438),(1652,824250001341235294),(1653,136905372786904),(1654,33539064520742),(1655,126457663250599),(1656,1040432131183288470),(1657,7969961814377993781383),(1658,136905708413159),(1659,137455329968221),(1660,391843405828882440),(1661,423386197419933718),(1662,131957436039345),(1663,125906632220841),(1664,1040435979809603750),(1665,1472713363241877508),(1666,56631627259945),(1667,18777495623497855873748518408166719492),(1668,262470492037476332793527459884),(1669,604186074354943536044875022504),(1670,136905372770524),(1671,88859848212345678522023942),(1672,1040457421293019305),(1673,62129789599789),(1674,16175169756),(1675,1842008535035191302),(1676,981897982155882520),(1677,136901345689748),(1678,1153053461304844436),(1679,9150593984534481649812),(1680,8302034750497363517593),(1681,17181802723),(1682,391858251249369095),(1683,6510272534),(1684,6912925718),(1685,1080994217999302833),(1686,123707206156441),(1687,6644531220),(1688,10846928735012546469897),(1689,12282405017),(1690,13691822245),(1691,14832672933),(1692,30239120080915),(1693,47832447107091),(1694,19949194593122984313012228),(1695,633900866980932712312027717804),(1696,1044961022799421613),(1697,17181425713),(1698,1058430035071910020),(1699,67076786708530),(1700,609136625549358436973200851078),(1701,761192459732680839),(1702,824251650810216583),(1703,1085494515132055688),(1704,6913007703),(1705,1121530463204868279),(1706,10773348927599706152964),(1707,1319612968828518444),(1708,423386197419933721),(1709,131951059804241),(1710,8264857501485405077600),(1711,1103508914581086358),(1712,13429734144349726933060),(1713,981897982155816976),(1714,26296571794562482562048004),(1715,137455329968353),(1716,1153054010859307213),(1717,62127776063527),(1719,279807698028289527123580387394),(1720,84023517582450822507331602),(1721,999917878961823879),(1722,7382720599),(1723,60477300727830),(1724,262472003526792244406432153644),(1725,32989308690457),(1726,8634089656273022886021),(1727,53332622811168),(1728,8486263457566811160592),(1729,1116976830227726456),(1730,83019436843090),(1731,252559716987521837668862312452),(1732,262463237744553761983627837444),(1733,74357719601440899416244374),(1734,9076870067985376010409),(1735,8412679160296561352741),(1736,6494015113553259995281),(1737,4949492321719828122034421774958742),(1738,75868729081297777934483606),(1739,247607956756593339174915981316),(1740,262460819745340580137078677510),(1741,136905708282071),(1742,62129789739056),(1743,1008926177124515936),(1744,262470492037476332790507159556),(1745,121509860540440),(1746,73751153456520973482246168),(1747,495452587550883862),(1748,999917878961954963),(1749,454892702778335252),(1750,9445746396616157954201),(1751,968389931113570457),(1752,2028404386586195586886435954900998),(1753,579412159819473165674924327045),(1754,140753394712749),(1755,67077793480783),(1756,486444290596642869),(1757,51682885648463),(1758,5839142991),(1759,30226798337544528532512789),(1760,454896551270432813),(1761,8560329705974398263431),(1762,19949194593124084025966596),(1763,13503521126143398363185),(1764,262470492037444807593115566084),(1765,968378385771577497),(1766,391847256133115929),(1767,15772147895),(1769,454892702644117512),(1770,16577372324),(1771,17181802721),(1772,163424407639697964630605348868),(1774,73753182904656193365049541),(1775,9003074085041039229132),(1776,134156191072485),(1777,463904850171043881),(1778,18777597050402363529304283675741339692),(1779,1058445972151377942),(1780,463901001410486280),(1781,1026940575633997893),(1782,216195324652494865),(1783,486445391383273513),(1784,62129319977008),(1785,17613609726801645310645872814238875652),(1786,1925232),(1787,29138736037896),(1788,83016684871688),(1789,6778667028),(1790,129207045922967),(1791,13691822229),(1792,55530840563737),(1793,62129789829217),(1794,62128917282903),(1795,123159866179671),(1796,62129655570529),(1797,2150175606465544500002193808932908),(1798,508963388580618281),(1799,4169428084751056896039),(1800,2292182188181463838263381710028846),(1801,69823657410009289765150873),(1802,126457663250575),(1803,2150098843603716468584700197396484),(1804,140749770719391),(1805,90713400713241),(1806,247715573369307155),(1807,1925310),(1808,17248903280),(1809,67077122302031),(1810,55529364168729),(1811,1643872141999194156),(1812,212945636025596127444004290564),(1814,13745371897864),(1815,47830433685512),(1817,53331481591816),(1818,119988322814685248619708420),(1819,37387422310425),(1821,262472305868936625203332784144),(1823,549493036112338963),(1825,463901000940683289),(1826,62127776325680),(1827,62128782958640),(1828,43985028849689),(1831,283753167957860360)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2685111,get4 s2685111 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2685111 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc149802718d5 0x237448783051916 0x228c2378863021e 0x21dc600882511c6) (w 0x239c3f486270b3e 0xd9c0c2446f9bea 0x189e49788048b3f 0x1fa6221844707e9)) (q (w 0x92409980270dc5 0xad41a48d3b048a 0x1d1c3cf86111b8e 0x238e44685cd0ede) (w 0x11ba473cdfd08dd 0xefc3764c01823a 0x35b636d83a298d7 0xd6a6e8c11508dd))) (q (q (w 0x37443af4ddb8d0e 0x1b4c6eb4dd18122 0x22be45785d71baf 0x2c5a6fac28d0649) (w 0x38ae188846f0cf6 0x38c6359850d1c09 0x22bc2eb85dd0cf6 0x23243688c209c73)) (q (w 0x19142cc4c219c72 0x38f63008a651c73 0x246c1068a811181 0x18e623784bd0c72) (w 0x8dc3438c6309f5 0x6fc1a8805f00c2 0x104c141838d0286 0x1d2c1bd405f88de)))) (q (q (q (w 0xd0446c491b8dce 0x246c0ee82d9048a 0x218c457852b0b9a 0x2a061c183811842) (w 0x2439a813113c1 0xc9401681e503ba 0x14ac44685cd111e 0xe0c1c08305115e)) (q (w 0x2a04710839e8013 0x218c03d837f0012 0x177471840099842 0x15424f0c8af0bae) (w 0x11d40f188b917ce 0x232447187a10b62 0x126c2d7865313c2 0x230409883cb0892))) (q (q (w 0xd14106820f12d2 0x236c3628b471bc6 0x21dc18280091302 0x22342ed85d900be) (w 0x105c20985470a86 0x218c457852b097a 0x26402884d1842 0x22bc295838d0c71)) (q (w 0xf2c32985ae8a87 0x8344b488c113c2 0xdfc4c088db126e 0x21dc2ed85d91c3e) (w 0x308443180090a86 0x18f22a1c8af0a56 0x234436888c10b72 0x150c46489b911b6))))) (q (q (q (q (w 0x14ac03d85d70bb2 0x264028009115e 0x150e15882b90b31 0x18e66b8800d0e09) (w 0xc9402880e7005a 0xc1444788eb1302 0x5cc01c83c68f43 0x22e201cc46f081a)) (q (w 0x27b41de88c90b62 0x16bc2d383cb07ee 0x83410a88c10d0a 0x228c45785db0bb2) (w 0x93c0b9440d8012 0x1b434285af07ca 0x83410a840d1182 0x26e42ed85d9049a))) (q (q (w 0x228c715887708de 0x5141ca424f8012 0xa1c141824f11c7 0x387c23780091146) (w 0xfea127c84d1c56 0x1d7c23f85a9097e 0x25c04c80910f92 0x242c457846f00da)) (q (w 0x93c47184bf88de 0xa1c1418e1f1c56 0x93e00488a308de 0xf2c2d889ed1191) (w 0x1a142d785a71172 0x83446081e5047e 0xc144c08de3064a 0x228c45785db0bb2)))) (q (q (q (w 0xe465a48e38012 0x40c0ed81e51172 0x26e44a58327064a 0x27861278863109a) (w 0x27840a588e310ed 0x24451846f109a 0x238e12788631372 0xd44114811b09f5)) (q (w 0x27866e7868908de 0x8a427d809702e5 0x373c237868906a2 0x1e8443b44fb93c2) (w 0x228c0af888d09f6 0x93c43189b90012 0x379a27dc46f11c6 0x11bc27d81250296))) (q (q (w 0x218c4dc80091146 0x12745c6424f849e 0x13ee2eb85dd0cb2 0x143408883bf0975) (w 0x61c38081a50dc2 0x57c4468805026e 0x21da2eec0e508de 0x824206867d1312)) (q (w 0x5cc0368037048e 0xcb40ed884d04fa 0x12fc13ecc0108de 0x52c1ca8e1e897f) (w 0xa1c14184bf028a 0xa0e00488a308de 0x13ec3af83e509bd 0x11bc081811b022a)))))) (q (q (q (q (q (w 0x137c25984fa850f 0x11f41e5855107f6 0xa1c0b9806d13da 0x1b4446489371182) (w 0xe8c1bf838d0a8a 0x105c20986890732 0x228c2a3846f00f6 0x1b9a143c8af0012)) (q (w 0x17341bd874b0706 0x104e14b862e872b 0x232423e839505b2 0xdfc1cf835d0da2) (w 0x93e457824f00f6 0x2a1c25983f30aa1 0x1a142d7890f0796 0x83420688c1047e))) (q (q (w 0x176412789811bc6 0x228c44685db0b9a 0x22bc14388770012 0x266a127c28310c6) (w 0x93c42643958a1a 0x93e00488a311ce 0x243c0ed8dd104b5 0x11bc03d81030182)) (q (w 0x2442ee875e882f 0x14420b8173012e 0xdfc4c08345041a 0xc14237807b0732) (w 0x218c004828710ee 0xd12127c24f0506 0xc14092807b146e 0x11bc127814b10ee)))) (q (q (q (w 0xa0c43180091146 0x11bc08d8d44849f 0xa1e02e84de8507 0x17e291805f1009) (w 0x8fc19481090c71 0x2604109840d0102 0x11bc0af888d06fe 0x213470f83050012)) (q (w 0x17c43b827d10c6 0x8344c0405f849e 0x76c1cc825b06fe 0x2443138877121e) (w 0x11bc03d81030506 0x378412b858880f7 0xef426f88b90ca6 0x12a41fc83fb0796))) (q (q (w 0x2443e4875f08fe 0x5cc03680970132 0x12fc431807b0072 0x2445185db0bae) (w 0x11bc457824f0a46 0x244518dfd00be 0x444371400988de 0x17e0ed890e8073)) (q (w 0x1ee039812d02d5 0x3712127c0550491 0x2364261825780a6 0xdda13ec00b093e) (w 0x7c0c386a70722 0x2dc05c878f0512 0x2440683110166 0xdae1b585008507))))) (q (q (q (q (w 0xdde1e189fd0969 0x175413987330ca1 0x2eb411f8a74881b 0xf645ec44178ba2) (w 0x1b8c206876f12e2 0x93a237c49f001a 0x188c37684c700e6 0x10362e9840c849f)) (q (w 0x10845e584f30f75 0x2e6c1de897907aa 0x12fe223810d093e 0x154c220850f0edd) (w 0x127c2aa84c31afe 0x1736297840489f7 0x252a2ebc3c30969 0x13dc328830f06ca))) (q (q (w 0x4a418f84b70bb3 0x176e24f856711b2 0x13dc2bd8a0b0ca1 0xc3a2eec1030966) (w 0xdae4a1864906d6 0x127c18f867b0bba 0xddc375846f0bb6 0xc7c24f856703ce)) (q (w 0x176e46c812d0252 0xe140b28ba71c9d 0x1afc36285550d42 0xd9418745dd8a26) (w 0x92c15582208c4f 0x11242ee4733848e 0x2d64288850f0882 0x1dfc46c849f0986)))) (q (q (q (w 0x19a4568886f12f2 0x40c33d833517c2 0x3420687570c46 0x1ccc0ed849f063e) (w 0x4a408686e10e4e 0x4b42ed890302c6 0x105c71d45db91b2 0x5a404184470a96)) (q (w 0x11bc0948e2f098e 0x176c18f84b71916 0x159c1bb81e707b6 0x14bc2374417893e) (w 0x79c1bb8417020e 0xc7c24f856707b6 0x188c5ac41e78bb6 0x12dc2a5852902d2))) (q (q (w 0x1cc0b543db893e 0x11be02a8246882f 0x1ce0968073098e 0x131c39381630e65) (w 0x127c03984bf0dc2 0x21ba2eec107021a 0xcd43348ad10a56 0x17723abc67b12b6)) (q (w 0x176c0f3890314f6 0x12e453d857a83cf 0x240a1d6c3a7075a 0x236424f8a1d097e) (w 0x127c1d681e7025e 0x2d643b6884483cf 0x12e428683c50c46 0x212c41f849f096e))))))) (q (q (q (q (q (q (w 0x1fcc1c688d50cba 0xf6450b883d024a 0x235432986871092 0x130c09287f3071a) (w 0x79c41e849f11b2 0xe346338c84875b 0x2ca40908c690fe6 0x1434291883d0ada)) (q (w 0x79c1d6849f096e 0xf66369880a875b 0x20f41d6810312b5 0x147c64a43ad83ce) (w 0x12f461f84bf8da6 0xeb409788d90a46 0x79e0af868b03ce 0x9a60f88269061d))) (q (q (w 0x1c8427b87330ca2 0x2241e68c770e4e 0x188c37086eb039a 0xea40968129025e) (w 0x1afa1d6c4230986 0x177635985db8d3a 0xeb23afc6cf1639 0x4a4097800d081a)) (q (w 0xeb626183a9025a 0x12dc25c83d3077e 0x236424f84c3063e 0x92413282208f43) (w 0x1f263998d5503e2 0x1c9c375872118c2 0x127c26183a90dc2 0x1e840868163063e)))) (q (q (q (w 0x4b4094812f03ce 0x1b4c3fe47a191b2 0xeb2402ca150746 0x10121d6c4c307a6) (w 0x3420689b50886 0x4a409783a70c46 0x14c439b440d8982 0x201428988750eee)) (q (w 0x2f5412582d30a96 0x4bc20680290062 0x1ec3d08c8b063e 0x12dc25c8423074e) (w 0x18a4463407b893e 0x1ee03d8c5a881b 0x1b4c12588f11a85 0x21bc0e981db0402))) (q (q (w 0x256c3ab88710fee 0x1e840f3852b0012 0x1ec0b1812f0206 0x1bb46aa80728eaf) (w 0x1b02039c723049e 0x93e12386a10b2a 0x1bac39387210f91 0xee4202484d8dc2)) (q (w 0x107c3bf851290c7 0x1cc25984f31c92 0xc7c08681071942 0x1d7c4634877893e) (w 0x174445b88ad1ade 0xfb43afc52f080a 0x111c43b84b50772 0x41c6508073098e))))) (q (q (q (q (w 0x1ce24f831f021a 0x92243bc55b1159 0x1ca446c2471aaa 0x1e8403d87570a56) (w 0xa0c4d8407383ce 0x8040c480a90512 0x203419a81a50352 0x1ee00483110cfa)) (q (w 0xa0e26383ef02d5 0xf6c2a5802902dd 0xf6e24f84b9096e 0xa243abc189036d) (w 0xd3463482bd00c2 0x26241c68a1506a2 0x494097883d0fe6 0xd36004867d101a))) (q (q (w 0xa0e24f82830971 0x1cc0f38847069a 0x7341b58404869b 0x12cc1e983b9079a) (w 0x20fc375884b063e 0x10121b5c49f0986 0xfec0e6841f0bb2 0xdac25a83d3079a)) (q (w 0x212c18f849f0986 0x2ba1b5c83f0dd6 0x6a4102820100f6 0x19f420d851f066a) (w 0x148c3f988450622 0xfe422185cc80f7 0x40c423884b00f6 0x4941b584c1107e)))) (q (q (q (w 0x2de42ab407b907a 0x13ec294852516b2 0x58c31186e300f6 0x127c097812d02c2) (w 0x4340f3884b107e 0x1ee039834d020e 0xfb41ea86ed0ebd 0x111c083810d107e)) (q (w 0x1ec46c849f098e 0xdae039834d03ce 0xcd40c382050f1d 0x12469283030fe6) (w 0x13cc0d284050dda 0x20fc1b584b50a1a 0x111c083810d1096 0x1ec46c849f098e))) (q (q (w 0xd340818989107a 0x1cc0f388470cfa 0x1b4c64a41e78772 0x21140f384b50a1a) (w 0x57c24f84bd0d16 0x1cc03d88d90a46 0x1cc03d88d91476 0xacc0664073897a)) (q (w 0xc1c39c82d50492 0x71c20184f70ca2 0x1ccc0ee85130142 0x5bc1e983ed0392) (w 0x4bc48183ad07de 0x1c4c311877f0dd6 0x1b7437a86e10e4e 0x4b426183a90252)))))) (q (q (q (q (q (w 0x12dc25c842311b2 0x2a2c395407b893e 0x2ba050c5df0f92 0x2ce417f82eb0026) (w 0x62421d80a10ada 0xe7c0d281a905a6 0x1b4c28f8dd71b6a 0x1fd4429838d10b6)) (q (w 0x40c08781630012 0x1bac393872100f6 0x4b4094812f0dc2 0x127c26183a911b2) (w 0x286369839a80f7 0x214c3fa885b071a 0x1df4201851283cf 0xdec3a587510dce))) (q (q (w 0x280c1958307051e 0x1cca159c2d303ce 0xaac15942d58b2a 0x108c01882470496) (w 0x43403e84b70972 0x127c46c812f00f6 0x21dc202407b80e6 0x26d427684690886)) (q (w 0x57c25e84c10c46 0x322c14183a70a46 0x12dc25c84230a1a 0xace03d868b093e) (w 0x216a1a6c52f15e9 0xacc087836b897e 0x1a2c0af8073097a 0x79a159c07b0a46)))) (q (q (q (w 0xc412582d319f2 0x1cc24f810d0972 0x1cca0f3c2b300fa 0x1cc422687270b2e) (w 0x91c12582ab124a 0xe346ed88be8b9b 0x174443a88030b2e 0x1934183828f0b9a)) (q (w 0x79c501832b0606 0x1304123824b041a 0x5ac2118031024a 0x12dc25c8c8b19f2) (w 0x14000810d00fa 0x1624f807b0566 0x12e446c83bd0759 0xb5203dc49f096e))) (q (q (w 0xea42028d6f0e5e 0x11245c741e7848e 0xe7c368886503ce 0x92c33c82d3071a) (w 0xf14018854f10ba 0x144403d807d17aa 0x12dc25c850d0a1e 0x2184096849f0986)) (q (w 0x23643fa812f10a6 0x21840b084fa80f7 0x4b403d810d0dc6 0x127c26183a90252) (w 0xf34202407b91b2 0x246a03ec3a90c46 0x92c183828f0556 0x280c0f3c32b048e))))) (q (q (q (q (w 0xfbc135807d0062 0x12dc25c850f0a22 0x2364261807b021e 0x1cc002852b093e) (w 0x14700883a800b 0x125a03dc073093e 0x158c3f78adb0bda 0x13b46eb80c70da6)) (q (w 0x12f43708713038e 0x4a4286883f02be 0xace4238845025a 0x197449a89c706b5) (w 0x19e436986af073e 0x280c18182d58012 0x211c0b782b30062 0x1fcc1c6807b07de))) (q (q (w 0x130c092812f107a 0x12e4286880d11b2 0x127c41d810f096e 0x14422868b00e6) (w 0xace087890280f7 0x1a1c3c7806106b5 0x19346878849030e 0x8c0188a030606)) (q (w 0x49441f872f0c46 0x1fcc097883d025a 0xe340dd81bf15ea 0x4bc260883d0fe6) (w 0x148c6458283024a 0x108c425883f00f6 0x20ec08784b70972 0x1ee039849f000a)))) (q (q (q (w 0x252c22482b91449 0x280c32483070d7e 0x130c097807d0062 0x1ec1ed850f11b2) (w 0x43c25b84b90846 0x1441d883f1096 0x2ca2039c49f00e6 0x1ca43e4407b823a)) (q (w 0x1f639b876f0e36 0xeb6328833f1119 0x73438d872f0f91 0x13dc03e41cf839e) (w 0x213407781cf0ca2 0x1c8427b83ac80fb 0xf346d041cf839a 0x17ac31443ad877e))) (q (q (w 0xf3403e43db85b2 0x14c211849f077e 0x127c2618c6107de 0x1bac0e7407d91b2) (w 0x127c1df83ad0dda 0x14c09883d307de 0x127c261807d0846 0x1b4c1d1407d91b2)) (q (w 0x1cc005807c839f 0x240c24f84b70972 0xe74352893880fb 0x9ac03e44f7865e) (w 0x13ee1b1865080fb 0x173671e8aef126d 0xe722ecc2330b55 0xd5237ac6af1322)))))))) (q (q (q (q (q (q (q (w 0x1d7e32e869d16c6 0xe1c1c581d50511 0x1e86004835506ae 0xf6e22483db0c59) (w 0x92a43bc025177d 0x1942451c025005a 0x21ba457c5d50ba6 0x2c2445548b9839e)) (q (w 0x1b4c331866d0d8a 0xd0410a8a770662 0xf2c33d895b1172 0x22e6106849f0986) (w 0x22e2460c67d1311 0xb4451824705a6 0x40c039827d004a 0xc7c46c807d0966))) (q (q (w 0x110422486289173 0x1b4c5fe83369193 0x238e4ad867b10de 0x12d4261802f04ad) (w 0x1cc005849f11b2 0x95e45c831f00fa 0x2c45cc1111bb1 0x112434f840491cf)) (q (w 0x24124b8c6c50d86 0x127c26180530016 0xe044a3499191b2 0x7940ee858b075a) (w 0x14c1828131121e 0x12e421188d90986 0x37624d8c49f096e 0x236424f84c300a6)))) (q (q (q (w 0x36fc4a149b98222 0x127c1de83b9075a 0xef442649e18212 0x13e4451484d805e) (w 0x1f442d86d304fa 0x371212bc07304ae 0xa5c2f44a0b8016 0x285e0f2881d0656)) (q (w 0xb5616a86790ecd 0x243c3b3c1e31361 0x22ec41389a89363 0x1e82512c00910e2) (w 0x1abc43c865d0cd2 0x289433c8ce50bf2 0x1ffa512c6d30d62 0x29ee4388a779872))) (q (q (w 0x1b0c0e5835d0e69 0x1abc34e865114a2 0x28941e98a7b0cf2 0xca419381e503ba) (w 0x236409289910612 0x12dc28686d30986 0x882528c26b093e 0x1cc4512872714ca)) (q (w 0x1924183828f0556 0xca4195824b048e 0x29440f183c50052 0x130c029812504d6) (w 0x12dc28684b911b2 0x22bc3b34221893e 0x127c1108305121e 0x310c45d42218016))))) (q (q (q (q (w 0x1d9e0048871104e 0x2412512c51f1449 0x882528c0530222 0x26aa4dcc00b1372) (w 0x2c4f049ab877a 0x29ee24f8305115e 0x162a4e6c3811399 0x2e922c5c30503ba)) (q (w 0x1ffc2fe87c311e2 0x1a743578679104e 0x144c32880870836 0xd0410a8947039a) (w 0xa2c147824b048a 0x162c192837b0d62 0x29ec25a850d139a 0x26e418288af1356))) (q (q (w 0x345c371877f0e9a 0x1b4c11081110212 0x130c02980730016 0x2412b88d9093e) (w 0xca418489908443 0x127c25c81e5078a 0x26e62fc8588928f 0xf4c455856b1032)) (q (w 0x4940ed87fd071a 0x12e41db84c311b2 0x22a433c886f093e 0x252a4a3c009128e) (w 0xca41f7824715de 0x130c092886f128e 0x26c424f84b911b2 0x26424a3c8ad0016)))) (q (q (q (w 0x29ee4a381090222 0x205a2c5c1e50b15 0xdec147824b00da 0xc144e6858b064a) (w 0x424371874d14f6 0x1f844a381030222 0x1a2c12b8221115a 0x494039800b097a)) (q (w 0x236424f84c300a6 0xa40f383288443 0x79e24f84b903c6 0x1cca12bc0b300d5) (w 0x1c143a384dd11a6 0x60428881350e02 0x94017802d096a 0x14c135800b04fa))) (q (q (w 0x2364073849f0986 0xb643d28dc6902f 0x1124350873b0ed6 0x144436286c312e2) (w 0x6045d38341042a 0xb44518247096a 0x205c13e8025005e 0x2364039800b00fa)) (q (w 0x884135849f0986 0x1a841ae86c280fb 0x2d643a9837a84fb 0xf3413e826b0f4b) (w 0x7744c88309064e 0x12dc261800b03c6 0x79c4c84817893e 0x9ac40b83290612)))))) (q (q (q (q (q (w 0x130c029800b1172 0x9120f3c8d9093e 0x205e1a0837b051e 0x112430885111c09) (w 0x26043628971041e 0x162c19288171bc6 0x1b8c3d3874d139a 0x4c44d881111a2e)) (q (w 0x2c03e81e7060a 0x130c029826b00e6 0x1f611088d9093e 0x144c3bb83cd0e6d) (w 0x1dac0e441e78846 0x205e0e486508443 0x228e16c82d70e69 0x213245cc51f1151))) (q (q (w 0x243a426c3d307de 0x2c2469c11103c6 0xda432842b7856e 0x147c45649478686) (w 0xee41ea83ac9323 0x11be027846e9363 0x131c028804b048d 0x1a8c6b1446f88de)) (q (w 0x157c3e18485186a 0x175a53dc6cf1936 0x1d9a540c40517ce 0x2bbe3688a87923a) (w 0x201c57ac6d31871 0x2bbc4588b1d90f2 0x3452577c4b70a1a 0x348c2c44b298bda)))) (q (q (q (w 0x345c23781db16f3 0x264433c85ed080a 0x2c24f8a871172 0x143425a83b9076e) (w 0x22e624f86d1150e 0x21e440381431449 0x2bbc45c87eb1162 0x127c295852f0a62)) (q (w 0x285c37187989173 0xca45f383c50612 0x285e0f284b70972 0x345c29785311501) (w 0x2eb42378a17144b 0x2c24f88b903ca 0x18ba45cc07d00e6 0x292c3a44a17884a))) (q (q (w 0xa8601e82a09497 0x292e72384f31495 0x285e5a48a170809 0x2fa2540c4250f0d) (w 0x9cc13785d10eaa 0x144c3a487770baa 0x2a1e03b83f88eab 0x17444568ce10c51)) (q (w 0x108c3aa4aef8b9e 0x14c424f84b70972 0x1cc005852b0a5e 0x1a846bc4b4980fa) (w 0xc84124865105ae 0x11bc03b805103ba 0x10144d88d17098e 0x14c4297849f1a0e))))) (q (q (q (q (w 0x2e361dc81090222 0x22b44c886d315dd 0x1ff40a18d1e95df 0x1f825dfc3a30da6) (w 0x28c5f94bd9897e 0x6a4243818b030e 0x1ee4369855f034a 0xb6c5df886f0fee)) (q (w 0x1d54525841b05a6 0x2f645c684b50a1a 0x1a2c5a4810315de 0x1cc005849f097a) (w 0x14c4297852b0a46 0x1d5600488b900fa 0xf143b883090dd9 0x12dc25c881d0652))) (q (q (w 0x111c0bf48b983ca 0xca445c83c50612 0x794005849f0972 0x7945d6846f144a) (w 0x1cc005849f0eaa 0x4c436e417f80fa 0x144c0f38777098e 0x4c407943c58846)) (q (w 0x322c29583c48eab 0x22bc46984b70972 0xf1624f83051a4a 0x8546f186bd0b39) (w 0x14bc29888628eef 0x345c24f8305115e 0x1aec4b948638016 0x22e61a38345042a)))) (q (q (q (w 0x107c45c84c107e9 0x218c25a84f30a26 0x1f41e28d170efe 0x5fc24f83051a4a) (w 0x1f429580730016 0x2f9c2798512878b 0x12d41e1834c90c7 0x127c18288af10c6)) (q (w 0x2c68b877f03ca 0x14945ac85d6869b 0x345c371834d0a52 0xf140f2890f0212) (w 0xc1446988af1a4a 0x1cc005849f02fe 0x12c1fc417f80fa 0x131a1a6c4c70886))) (q (q (w 0x1c1422383c5826a 0x127c68b800d080a 0x3608481110016 0x14961ea807707ed) (w 0x131c56683ef0f91 0x175e37680ef0a53 0x1cca3e4cc950fc1 0x2c3b5872d049e)) (q (w 0x2c3a38701078a 0xc4014830f0c4e 0x1c8439685d70006 0x322c005876b080a) (w 0x127c25b84b90846 0xa426e87328007 0x4d448287050062 0x1134263859701de))))))) (q (q (q (q (q (q (w 0x19340058003088e 0x9a2001c49f0972 0x110c54341358e42 0x11bc09a876b088e) (w 0x108c00180070002 0x127c25b84b91916 0x2f8442d40038016 0x14ac03e413590de)) (q (w 0x1f40398002849f 0x34cc43a400382fe 0x5fc03988610fce 0x1b3c43240038006) (w 0x180440b426990b6 0x2c3bd430f8d6e 0x322c00188af00e6 0x12dc25c842300fa))) (q (q (w 0x111c1a64003893e 0x223402884c6869b 0x1dac39083d500ee 0xa1a6c001069a) (w 0x14a2001c07d0a56 0xf1607387210e5a 0x127c482884d098d 0x1dac1e2802f0016)) (q (w 0x127c01783b9069a 0x1b3c43c43c58016 0x21841e2446f90de 0x29321e2c10311c6) (w 0x6fc1d080d708b2 0x1b4c0b9855f06a2 0x214c3fa838d0286 0x1434471885b0fae)))) (q (q (q (w 0x148c24f83c5096a 0x1cc298852f0206 0x14ac001817f00fa 0x21843bd400380fa) (w 0x12dc25c84231916 0x160206bc00b093e 0x122c2af43c58b62 0x4c45c044dd94f6)) (q (w 0x175e18688cd0a53 0x189e24f81c918d6 0x1bb40188029048d 0x85431347059a76) (w 0xd343b584050e0a 0xd36298800b093e 0x1b4c3b684f7039d 0xd3445788ad0606))) (q (q (w 0x143464580d70cf6 0x127c25b84b90846 0x941fd40d78012 0x13de2fc8206869b) (w 0xf12313c2130dd9 0x219433c83c58ad6 0x1c1642e885f0e56 0x23c2144c0090511)) (q (w 0x2440c477b8012 0x20660048a92902f 0x24e2426c0091351 0x2455b48638012) (w 0x23c60048afe919b 0x2c9200ac0090029 0x2455e49398012 0x26a60048b6092e7))))) (q (q (q (q (w 0x2cf249ac0091269 0x2400d4a258012 0x7e004801e8037 0x20d253dc0091751) (w 0x245ef48358012 0xbae00482ea950f 0x31fa549c0091885 0x244094ab78012)) (q (w 0x114600484509027 0x1222486c0091219 0x246be44898012 0x2bbe0048cc6957b) (w 0x364a4cac0091329 0x246d94aff8012 0x279e00489e6964b 0x22b2004c0091b29))) (q (q (w 0x1daa59ec831185e 0x26c42eb81c90772 0x2c24f8705167a 0x14c429783b70206) (w 0x375c4518a569693 0x175c35e83810396 0x216c43089b10a52 0x18aa52bc52f093e)) (q (w 0x1cd4451876b0bca 0x1af41c081c90396 0x34ec29485d7041e 0x2d2452b8b3d1362) (w 0x14bc081800b093e 0xd320e4c0d70a62 0x1d246b2834d883e 0xfd22ebc00b10c2)))) (q (q (q (w 0x2cf43a485e5883e 0x40c00584c70bae 0x14bc002817f01ae 0xc25a807d0a62) (w 0x34f22ebc49f0476 0x2c2928749069a 0x12d4298852f069b 0x35c0818b3d093e)) (q (w 0x1403e817f0006 0x8fc14c45258476 0x1cec1bc83fb0482 0x10a4213841f0ea6) (w 0x1d2445c820f0702 0x14940758d3b0a52 0x35c081800b167a 0x14c4297800502fe))) (q (q (w 0x130424f8003096a 0x3ae11d807d0bae 0x90426e8a4b10c9 0xd341fd8ae11a76) (w 0x2184369855f08d2 0x12d428680eb10b6 0x35c291800b093e 0x14bc002817f0006)) (q (w 0x3ae11d807d0a62 0xbc0e48d65098d 0x35c005849f01d6 0x1f4002817f0006) (w 0x21dc69e40eb8476 0x3ac10a8d3b157e 0x2c0bf807d01ae 0xe11d8003000a)))))) (q (q (q (q (q (w 0xa06bc30b128d 0xe11d807d0a56 0x13ea075c00b1a79 0x8ec12741c98616) (w 0x91414a81f0849f 0xa6633e8b1683e3 0x1f721bcc6db1099 0x2dbc00144dd802a)) (q (w 0x1f8403d885a8a4b 0x21361de8bca8baf 0x2dea45ccbfd1271 0x21bc09a88050082) (w 0x1fd24a3c8e307b2 0x251c42d885315ea 0x8ec03e817f0a56 0x149428680030ada))) (q (q (w 0x140bf85d6928f 0xc292850d0ada 0x15b41ec823b049e 0x8ec292850d0006) (w 0x1d2411f8be694af 0xfec54a834d1a76 0x1b4c2af846913ba 0x2c0bf8a5710b6)) (q (w 0x14342b68523000a 0xc4a3852509e6 0x8ec03e8531049e 0x5400f87a2800b) (w 0x7c00d87a880fb 0x2134002417f802a 0x1cc3ea40038006 0x43c25b40058006)))) (q (q (q (w 0xd361828d24849f 0x2c3447845259a2e 0x1372478c6db05fa 0x160a26ec01f0036) (w 0x251e2df81f70be2 0xe6252bc12502ed 0x2afe3bd8a95921a 0x2bd600a801f0f1d)) (q (w 0x24d467f86a51a7d 0x245417187b3121a 0x2432586c67b039e 0x2cf61d1839d070e) (w 0x1f62483c653120d 0x1fd25a4c853021e 0x14925b0c7cf021e 0x16d46654525893e))) (q (q (w 0x2e062c9821e96f7 0x2e363f0810f10b5 0x2ea62df85ed0b09 0x2eb60eb81d30665) (w 0x2efe3f5810f10c9 0x21745ecc10f0fc5 0x19f40fd8b7a97bf 0x45408d87ac97d3)) (q (w 0xb9c179828897e7 0x14a42cf875485cf 0xca425c80310dc6 0x127c1a683050a4a) (w 0x4bc14142f38e1e 0x14a60c482888507 0x167e0d481a5014e 0x1942387c71b03dd))))) (q (q (q (q (w 0x7ec4f24b819702 0x7cc3d04c018cfa 0xa22610c32d120e 0x12e21c8c3930722) (w 0x62454a43938846 0x30fe32d8ac6985f 0x310e261805311cd 0x1eaa633c1870349)) (q (w 0x1ffa635c1190242 0x34444544c7f92f2 0xc646784c859156 0x2bd600d8af4992b) (w 0xa2203ec01b00f9 0x18143164ca1870e 0x331e1888cf0996b 0x332e2748a5711b1))) (q (q (w 0x1a2c25e85470a56 0xac410f4ce1800a 0x1408e8ce09a1f 0x3384696884499c3) (w 0xc40680051076 0x188c220840499c3 0x4342aa837d1afe 0x5861d4852b02c2)) (q (w 0xcb418981f3157d 0x1f3c692c67b0662 0x40c0b087d30fae 0x25a429588d919c2) (w 0x76c5414161893e 0x2f8450f8aff0ace 0x1f4c3f287e30cf6 0x31dc3ec8c01198e)))) (q (q (q (w 0x23640928dbd077e 0x108c4b483a90a56 0x12dc287850d0972 0x287e670849f02c2) (w 0x287c3eb81291361 0x25a41d4852b11b2 0x58425b850f0972 0x4c44d84a1f893e)) (q (w 0x12e425b850f143e 0x23644b483a902c2 0x2afa0b0c49f0a56 0x287e0d283a98312) (w 0xe6421c82fb015d 0xea43bd8a1f0342 0xea425f87fc8753 0x74c0f981f90a46))) (q (q (w 0x2c321d4c103065a 0x1f843e984398da6 0x287c14188e2943f 0x243407b86fa9507) (w 0xc4440281f90f5a 0x21bc09a892f071a 0x10e209ac8230ffa 0x74c5f046fb902a)) (q (w 0x4d437d8439100b 0x1a2c1d481359506 0xa0c6708161097a 0x33840b083a9143e) (w 0x12f41b584bd0d16 0xa0e29181610d16 0xd1c35d83831701 0x40c471436b868a))))))))) (q (q (q (q (q (q (q (q (w 0x1bee5e48a1e8753 0x338414181610752 0x33840b081348753 0x19ec55d41358752) (w 0x238e3698b3c8753 0x58467086fb0269 0x238c42941358506 0x204442d87d71792)) (q (w 0x33840b08283026a 0x347c6ae87fc826b 0xcb40e981f90872 0x474295868b097a) (w 0x5ca0b0c13519c2 0x1dea141c0910282 0x1bee1ce83a305de 0x2a0e3fa8a1f8da6))) (q (q (w 0x14ac0b0881110b6 0xe2c650416199c2 0x1a2c25e8cca9577 0xcb40e98439157f) (w 0x2bfe670813502c2 0x10e633d8bfd0871 0x2bfe09a811d15fd 0x58455f88111505)) (q (w 0x2afe57f8ce1026a 0x217439585bf0c79 0x13a40bd463d90ca 0x46c08a87dd0122) (w 0x1a2c25e88d9024a 0x58455f8ce1026a 0x2bfc4088a8315fe 0xad410f413599c2)))) (q (q (q (w 0x12e401283f682c3 0x147c6334a83877e 0x2bfe1df8dc8957f 0x1bb2586c72f043d) (w 0x2bfa5c0c107021a 0x1f8a650c129025a 0x1b02663c7e51a22 0x12c1fb4ccb8c12)) (q (w 0x1ee2670c3d5098e 0x87453a4d2d8902 0x250e0e68942843b 0x1a1c6888a7d1b19) (w 0xb4c525880694eb 0x76c12f825b0b72 0x8ac68887ff17ce 0x1b40b981431002))) (q (q (w 0x131c56683fb0796 0x40c00688e7083e 0x4d424f8ce10972 0x57c005852f0a56) (w 0x208c54988b09497 0x12e46648b8c9a67 0x148c09a831f093e 0x12f4276850d0a56)) (q (w 0x43c3e44d3b8d16 0x21bc40a8a1e8f93 0x34ec52587f70a56 0x1f22525c49f096a) (w 0x1f2608787eb0d9e 0x121636784850abd 0x107c69dca4907f5 0x12d40818ce1001a))))) (q (q (q (q (w 0x20f43f981430972 0x127c5258073000a 0x1629781350006 0x27561c889d50511) (w 0x2b341e58d111001 0x14ac4e54a4b898e 0x33861d385310a5e 0x1b3c2af4d3d800a)) (q (w 0x1e4a6a1c51f1a7f 0x25c6a68d43157e 0x1f0c53a8d809a87 0x187c683848117a2) (w 0x131c1fc84691a86 0x345c64789b100da 0x23b4081810919c6 0x57c1d38135093e))) (q (q (w 0xee41df814315e2 0x148c1dc8405077a 0x14c40028d3d074e 0x4945254c8f8a5e) (w 0x157c36788069497 0xfe43d884690902 0x26c428f806d0132 0x4d4476810919c6)) (q (w 0x323c63f8a4b074e 0x14bc291849f1a7a 0x24bc5f94a4b800a 0x50c34584bd1a3e) (w 0x292e2958a4b0ffa 0x2ea40518d2d10f1 0x25c0fe83f9008e 0x12426387a30096)))) (q (q (q (w 0x127c57f89b113be 0xe9c1db85310a5e 0x4d455f8109000a 0x21bc69e88ed0206) (w 0x11e52587f70a56 0x131c2ad804b189d 0x127c25e89b109da 0x14bc00683a70d16)) (q (w 0x23b428f8109000a 0x34f424f824f0fc2 0x4d4291852b008e 0x180424a87e4801b) (w 0x10945ef86290bfe 0x1f2400683c3083a 0x1a2c25e88ed0a3e 0x1f840028523063e))) (q (q (w 0x4d469e824f0a56 0x93a006c047093e 0x11c00687d91396 0x14bc2958135093e) (w 0x3600283a70a62 0x213c2408a090f69 0xfe4234855f0d9e 0x124263878f0096)) (q (w 0x147c55f8aff1362 0x338425b81030212 0xe9c00688450fe6 0x14ac2978531000a) (w 0x4d4001849f0a46 0x360ea88e2800b 0x130c087810914a1 0x127c4ae88d90972)))))) (q (q (q (q (q (w 0x33a2023c005026a 0xe9c0f3800d0d3e 0x127c26181250a8e 0x36023800511b2) (w 0x2443c88d110f51 0x24140728aab02f6 0xf4c274812502be 0x1a2c25e83bf077a)) (q (w 0xf2c0068047074e 0x236424f84c300a6 0x1b4448a41e7800a 0x143c63b8cc68f93) (w 0x36f41e583d3190a 0xefc1de849f0986 0x340f38423074e 0x1bd2006c005008e))) (q (q (w 0x19e428680050da6 0x79e006804713be 0x3945d18cc10f45 0x13a428784c31362) (w 0x23640f3812510de 0x14345849f097a 0x3402383a70a1a 0xae4183838481cb)) (q (w 0x25c40e687590ca2 0x188c371869f1aea 0xefc1de89b107a6 0x4b409483a7093e) (w 0x130c46c80470846 0x4d400680e50fb2 0x2362006c005093e 0x12dc12780051886)))) (q (q (q (w 0x3609a800d093e 0x1b4c5498af3186d 0x49441e880d1026 0x14001800d11b2) (w 0x239c25b40e58a1a 0x1cc09a80e503cf 0x236424f84c300a6 0x7ba072c005001a)) (q (w 0xca419384238526 0x26c45ac83090e46 0x127c6de83bf077a 0x286a311c4b30a1e) (w 0x11a3acc62d06fe 0x14261883f0c46 0x4d424f80e5108a 0x4d40f38003001a))) (q (q (w 0x127c261805300e6 0x16002800d11b2 0x19440e68db91b81 0x1aec1c087310ee2) (w 0xd14393872f0562 0x13041e9836b068e 0x14c44428305093e 0x2bfc2f28404801b)) (q (w 0x131c54181310dda 0x127c1a68003001a 0x14bc09a8005110a 0x7a42be400d8a62) (w 0x184439a81cd0bc6 0x35d41c183810ca2 0xc143a489710d3e 0x1b12023c7a7110a))))) (q (q (q (q (w 0x37d2039c98102c2 0xadc39a80cf051e 0x22c03983830702 0x11c20f842907f6) (w 0x1c543788727038a 0x1b8c36e86e10df2 0xc25c81110a4a 0x26b41e98dbd060a)) (q (w 0x2364098849f069a 0x11e0028885026a 0xef457f86ed1285 0xf4c0238073877e) (w 0x127c1a683051b7a 0x236409889ad110a 0x1dba023c005026a 0x2d64288850f05e6))) (q (q (w 0x221424f8dbd008e 0x3400281351792 0x14bc2988afe801b 0x22141a684b5008f) (w 0x127c00684b70212 0x26b2067c135000a 0x12d425b80cf13c2 0x127c1a68305001a)) (q (w 0x160028135110a 0x2662006c2eb073d 0x22b447888c71436 0x1b04401852b06fe) (w 0x17442ea88310d7e 0xe00180051096 0x8341158599117d 0x32a2002c5d30ba2)))) (q (q (q (w 0x53444c40cf8622 0x35242d540e582a6 0x29f42d341358b76 0x71636c8b3c82c3) (w 0x20220e6c4eb0d29 0x31f43d441e781ca 0xe443c883530456 0xade0ed868302a6)) (q (w 0x79a179c5650b55 0x30820f3c00311ae 0x7cc55d434d8622 0xd5c1a88dd506d7) (w 0xd3408c88990452 0xc41c88d703ce 0xadc0ae41e78622 0xc4425e8abb1602))) (q (q (w 0x4745898c0103e6 0x2c4a15bc1210232 0x2ff415b8b1506d6 0x33e0f38677019e) (w 0x24920f3c6cb1581 0x1b3459e42b78516 0xc06788671022 0xd362dd89a2819f)) (q (w 0x22621b5c1f7141d 0x169a214c13b0282 0x40c48144c78c2a 0x202400188391a4a) (w 0x10bc2af45258006 0x188e5868b588bcb 0xa0c0b980971131 0x22ca378c5a9023a))))))) (q (q (q (q (q (q (w 0x1bc43f646f99a4e 0x1bc6092812f1012 0x147c19786690ed9 0x22f40fd88bd0cfa) (w 0x180454647a78006 0x17b42df858291af 0xd14181832e91cf 0x240e2fc828891e3)) (q (w 0x1be600187a70df1 0x1be23d3ca0f0511 0x21ec29288bd0de2 0x1e9a292c0cf0006) (w 0x98c15e8cff15ae 0x4ec3d146f184be 0x1e4409d87fe8df3 0xa0e14187fe8f4f))) (q (q (w 0x12e247dc4e711f5 0x1b34548490593be 0x169a48ac525077a 0x47448a49438bfe) (w 0xc541418790922b 0x4740fc8677162e 0xa0e2928ab1122a 0x1bc60fd893f0de1)) (q (w 0x25c04883b51979 0x17040fd85a90de2 0xa0e29286770506 0x34a22d4c3d31439) (w 0x40c54846f1825e 0xef424f86cb0972 0x170e2e18c2a922b 0x234443985bb173d)))) (q (q (q (w 0x2454275886f0a56 0x245633b849f097a 0x349a49fc67f19ad 0x22ac3f28971825e) (w 0x1fac23e880e935b 0xf4c50e83bd0fc2 0x13ac2e1893f135a 0x127c25e89150872)) (q (w 0xa0c2928677019e 0x40c55c8952901f 0x2b3445a49158cee 0x4bc33b86cb069a) (w 0x14ac46f4953893e 0x13ac454893f116a 0x21c43f1812f12a6 0x19dc06784bd101e))) (q (q (w 0x2d7a407c2830a4a 0x237e2c385830086 0x237c32f86d9133d 0x7ec2e08677193a) (w 0x198c46f833292a7 0x254c27549ad8cbe 0x17040fd89ad0d2e 0x149433b84bd101e)) (q (w 0x7cc14442838506 0x1496198832d0626 0x1b343ad865d0d25 0x8642cc46978cee) (w 0x1dec1ce46058c0a 0x82a407c2ef0eb7 0x98414d8135001e 0x254e32b865304be))))) (q (q (q (q (w 0x17044328b8910b9 0x217c27386990b86 0x19cc365834d112a 0x170c50e87d68b87) (w 0x127c365834d112a 0x219c33980cf10a6 0xd32067c0030506 0x318442f85c38d9a)) (q (w 0xc43386730a56 0x33e14180cf10b6 0x2ba141cb670969 0x35ac6c34699890e) (w 0x278628f855c912b 0x283e64e8ad711bd 0x137250ec1fb1ba9 0x1dea525c5150a36))) (q (q (w 0x2946356839d0bf2 0x194425c83210af5 0x2a0e03a816a8643 0x4d2546c5ff0935) (w 0xe444ca41358456 0x194c32f8586932b 0x1be60a086f8957f 0x8e2560c06d19c5)) (q (w 0xbbc1cc4239857a 0x26561c6899515e7 0x2432586caff0971 0x17045564b13862e) (w 0x15ce2b984b8955b 0x2c562f586a11c4d 0x2d641d68d170971 0x2c24f85110a1e)))) (q (q (q (w 0x120c2ab43ad879a 0x203c40443cd8382 0x158a407c8390746 0x1a0c09a4b5f8916) (w 0x170433a8b74826b 0x4d4569895296cf 0xd3432b86830456 0x274209acb670b76)) (q (w 0x20ac0e249538b82 0x20ac37d880093a3 0x139c64f817a96eb 0x4d609a89d089cf) (w 0x27460e981d504b9 0xc140978ae30689 0x2e7e10d8d889713 0x22ca546c3cb1519))) (q (q (w 0x10a25d4c0030da6 0x1b459644299926 0x2f7e001842902f6 0x1fb436888cf1012) (w 0x151c27483bd0006 0xfda5d4c4bd1752 0x94c5774c21804e 0xedc2c085870bf2)) (q (w 0x20e42148bdf02f6 0xc36888cf0cf2 0x23142b585b51012 0x1b4c45984e90b5a) (w 0x22f425e87ed093e 0x12da129c0031752 0xa22214c4b91396 0x355c0f749cb816e)))))) (q (q (q (q (q (w 0x1b4c29588b29753 0x2c32615c00317bf 0x289a586c129093e 0xbbc4868c2f0012) (w 0x21ec404838d0732 0x30ac46c8125025e 0x26001883904a6 0x2ce2129c51f0abd)) (q (w 0xb9c66e4c2b85fa 0xb9e2df85ed0ad2 0x260048003101d 0x19b418b84c70511) (w 0x203e343839106b6 0xd74617c2931235 0x17d455d839a9887 0x2c360968b0c989f))) (q (q (w 0x69a63bc47f07f1 0x1b340044c7d830e 0x21cc61988aa98ff 0x321623b87489867) (w 0x159c190869d0505 0x161a141c49f077a 0x239c41b432183b6 0x35445ba48e783a6)) (q (w 0x2dd63398c7f069a 0x79c1d186a51219 0x1f4c3f0890d8ce6 0x1ff2647cc7f16ea) (w 0x79a486c6fb121a 0x208c649c8fb0cba 0x31fc5ba8673121a 0x25c4439490d991e)))) (q (q (q (w 0x151c60c834d1aa2 0x2dd625e867302be 0x24340678c7f1711 0x306660c886e9713) (w 0x323e3fb8b670ffd 0x2d9e40a8b67104d 0x323e3398283191d 0x1bec339828316cd)) (q (w 0x31fc0678b89191e 0xd3409a88728507 0x12f4339815f1832 0x2dd418f8b890506) (w 0x4d60678c7f121a 0x139a141c1e30b15 0xf4c69483bd024a 0x19cc52887f289cf))) (q (q (w 0x211447d865d101a 0x240648088ec8b17 0x2114273858b108d 0x1ddc26144e78faa) (w 0x1dde15f89348b17 0xf4c6a8858b09cd 0x324a273c135093e 0x31c4454458b8ce6)) (q (w 0x31c43f2490d9156 0x37ec486858b0fc6 0x12d25b3c673093e 0xef42db8b390a1a) (w 0x22ac48689a30ada 0x40c339849f0b16 0x268c2d98b3896eb 0x2e343f2851f14ce))))) (q (q (q (q (w 0x19cc5b3810316ea 0x26c42614b67863e 0x4c425b84b90a1e 0x14ac46c849f0a56) (w 0x2d6403984b48987 0x14ac182849f1b76 0x2c0998d170212 0x4ce169824a80e7)) (q (w 0x14ac261807311b1 0x1ce273800b16ce 0x204c4b78b0307f5 0x16dc3f184eb077a) (w 0x1a543e987e50b66 0x139e34186730d26 0x12f434189d70d29 0x317c58183f89363))) (q (q (w 0xf4c4b78d050fc6 0x139c4d887e11026 0x1f4c3ea87d90d06 0x1a0c43944e7897a) (w 0x2ce24d1c6931346 0x21cc2db8879072a 0xe562b686731346 0x26c62db882b1525)) (q (w 0x275e59c850d16dd 0x268c2b683951362 0xe5629581030ce6 0x26c643985b310e1) (w 0x16245b3c3b70969 0x24d42fc850d1a46 0x29dc2d9882b1576 0xafc4d8838710c6)))) (q (q (q (w 0x268c1ca83a3073a 0xe5624f80730ce6 0x24342d985b713ad 0x40c2c583951156) (w 0x1cc09a84e71346 0x11fc57043958ce6 0x23b428686f48b17 0x22d237ac6730a56)) (q (w 0x22a24d8c5b70b7a 0x19fc2d988fb1bf6 0x268c1ca86f51866 0x1cc2738673093e) (w 0x2b2c43c4395826a 0x19cc32e868310e2 0xe566a883948deb 0x197434181e710dd))) (q (q (w 0xe343fe49a38ce6 0x23ec53bc86f073a 0x1cc27383951346 0x21c4f64073826a) (w 0x1f4c19b87d6872b 0x268e4eb885c89cf 0xea41968b331951 0x2a424d1c6731346)) (q (w 0x16dc4d8885f077a 0x127c4b4885a9363 0x2eb449c49d787a6 0x1a4c4d189b113ae) (w 0x247a4d1c8fb0ce6 0x19cc1968ca90afe 0x217c2d6885a923f 0x268c2d9891f1363)))))))) (q (q (q (q (q (q (w 0x23ec3398693093e 0x268e5b7885c923f 0x268c2b68a730e55 0x217c429850d042a) (w 0x241c35686af1076 0x1a0c33f865d0ce6 0x1dea273c4e7123e 0x73c483c39d0f66)) (q (w 0x13ac3e987cf123f 0x29ce25e869513af 0x29cc3e889d714c1 0x24d24ebc4bd0fae) (w 0x19cc40889a30a1a 0xe7415f86731172 0xc4c52f4a738746 0x2ff43d982890d4a))) (q (q (w 0x29cc2d989b114bf 0x127c1ce83a3057e 0x26c647d86730d26 0x1fd24d1c7d11345) (w 0x268c08e881114a2 0x197433986af0a1a 0x4d427389d71362 0x2762039c6cd00e6)) (q (w 0x176c35744e78382 0x14ac24f824f0a1a 0x57c25e81cc849f 0x22422edc54700e6) (w 0x180412748918382 0x1f0c46687fe849f 0x19cc45c49a3904e 0x2f2448248b98d9a)))) (q (q (q (w 0x34d24d8c10f093e 0x343463285830a36 0x32324ebc56b0bda 0x127c48289d9821e) (w 0x13ac4eb8a73821e 0x16dc0af8673097a 0x17b444589f293af 0x20f415988470ad6)) (q (w 0x19cc2db869113ae 0x1ca445146918d9a 0x280c18387330496 0x23640968bc90b1a) (w 0xedc25c488b8112 0x21e444581db0b0e 0x127c4d8856b1792 0x1a463398691021e))) (q (q (w 0x14bc0448b0d1bed 0x221408786910a62 0x1a442d98a728d23 0xe0c1498ba88d23) (w 0x37344f9807f0702 0x4bc46e82b31bee 0x1ffa159c691107a 0x43c24f8c391bf6)) (q (w 0x19cc15986930b66 0x11c63042b38d9a 0x2b34096812907ee 0x276443983d30112) (w 0x11e44282b3093e 0x11c42485a91079 0x2002023c2b3093e 0x1a4624f88d11872))))) (q (q (q (q (w 0x2bfa445c10f18b5 0x13041fb89b1874e 0x14bc445812d0252 0xacc04486910a62) (w 0x1fca094c6cd008e 0x1b3402381291872 0x299c0818d1c808f 0xe7a094c6cd0ce6)) (q (w 0x271c2d382c3059a 0x375c35285f90512 0x15ac4cf881103ce 0x1b3433981290b66) (w 0x4b664688528253 0x2ff44cf85b31271 0x1b343398129025a 0x217c2d488528253))) (q (q (w 0x297a159c49f122a 0x73e0e7839d071e 0x20043fb8e0d100d 0x267c49c8c5f039e) (w 0x4a4159812d17fa 0x57c33984bd039a 0x1fca094c0470d9a 0x21144cf8939039e)) (q (w 0x19cc094883b101a 0x1fd2094c0470d9a 0x15fc6eb412d9872 0x1a4c0968be11172) (w 0x4a40e686cd0ce6 0x4d425e85db008e 0x21e2023c07302be 0x37ec37a4129849e)))) (q (q (q (w 0x25c443981290c3e 0x1cc339849f021e 0x11c341867f0d9a 0x217c1f588528253) (w 0x23343dc412d8a56 0x21e43fb89bb039b 0x2ff43e88cd11792 0x19743668673025a)) (q (w 0x4d429586830cfe 0x4a6094804700e6 0x1cc339810f1201 0x1ce023865d0d9a) (w 0x79a096c6cd0fa1 0x4b442d81cf8ce6 0x29443fe412d8cba 0x73c36686731046))) (q (q (w 0x11c09a865d025a 0x2072023c0730252 0x2c444fd40739282 0xe741bf86c68253) (w 0x14ac36685d10baa 0x2b3445f412d808e 0x4d66fd88b70b66 0x1b34339849f0d26)) (q (w 0x73e47d87e7021e 0x4bc43a8c391005 0x79e47d87e70d9a 0x4d408189910751) (w 0x79c366849f133e 0x73c4304135915a 0x4b445681e7026a 0x1d6c401412d808e)))))) (q (q (q (w 0x1ab46ea82a31062 0x19cc24f8cab10c2 0x197436685d30baa 0x11c096868310ea) (w 0xe7c56382ea808f 0x4d63bd8808825b 0x377a0e7c0bd0511 0x19e42f685b104ce)) (q (w 0x1b412541e78ad6 0x40c1d1817d05a6 0x151c274849f1bf6 0x2442881e5097a) (w 0x24e4433424f8006 0x2441c87ed049e 0x93e2b680470006 0x2ce40d2836f05d5))) (q (q (w 0x40c1d1851f073a 0x15b412788b31bf6 0x11c0018839093e 0x16242868b66849f) (w 0xafc2fc829b126a 0x20e41ce83a30eb6 0x22f424f88090cf2 0xc45e856b0006)) (w 0x11c00188c5049e 0x49f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,991319),(2,100616656707691),(4,16644382807),(5,548888),(6,1153054008510202018),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(28,14647012061239258005510),(35,2039895),(47,90713400713236),(57,9445723813186206244884),(61,1026941673467609241),(62,981897982156128310),(80,15101051056),(96,792726454291046533),(97,819750800968704151),(101,8412530502476195242009),(103,11342110772),(106,16577372313),(107,441397847418920998),(114,9150409306713055330424),(116,6174761028),(117,1918569481602930360324),(118,14647012062339038109700),(127,100067639189659),(148,75869098218846183092289677),(150,77380476912845097704636575),(153,97309530816520),(154,1116997722492387448),(176,609139043437913678974176051366),(191,1035947774888738918),(192,6510305348),(199,1126021967399051411),(201,9224227823600260079763),(226,1121520014555685026),(228,441397847553171511),(229,218259904036963),(230,9445552709942584459280),(231,6862963503626974257287),(232,216060880781411),(240,14698602655),(243,16175128805),(246,10773132750418941878276),(247,10773348923201055662084),(248,722989929860829607499663720452),(259,810742502202318980),(260,1026915284316102788),(261,1026919682631049348),(270,727941992360327176379422801926),(271,10847144907794660253702),(272,262474119626695511910847709250),(282,819750800968704134),(283,1035923583082487942),(284,1035927981732978822),(294,51681207705638),(295,140744334172184),(297,140752589668560),(299,59847953106111429574983815),(300,8191250689517163823239),(307,1974477),(308,1157524067797696564),(309,876638),(312,1121527164670107874),(314,1806001728584532012),(318,6308732987),(321,2150098843603716500108249126813702),(322,1099003665954807976),(323,74357129229057799958372487),(324,102266259734690),(332,125906229543065),(336,98967322140813),(338,130306893258900),(347,428359293447726618612752400430),(354,74357461301979076927676551),(357,67102983763327300746215558),(359,131401304367238),(362,633894519419313367821810155670),(368,136354274590840),(371,9445818459157461016738),(373,132503634845858),(374,8892267488468435869836),(377,9076843046385531273315),(391,122105677245192745599516722),(398,837769598330101906),(400,9003056068993060732965),(406,12148048020),(411,140749636386964),(413,2287643990609495269397),(414,508962289739964441),(422,1153058410180960425),(423,8781695141208258961583),(424,104465886920854),(428,29139205824534),(437,1044961022799356073),(441,1153058409375260853),(442,9076897086833086128283),(443,55531914543181),(444,132506252140706),(446,6510305312),(456,860288145685758111),(457,51132794249236),(458,508960088904769553),(466,80273342496835),(470,2150175606465433788005405052518406),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,62129185644621),(482,9003096605238333579460),(483,13691822212),(484,15302434948),(486,508960090381033489),(492,1026944424864030888),(493,901254504443870099548657999913),(494,12027736550504854511622),(499,117661570228358),(500,126457663250566),(514,15053020595190753755202),(516,923326993851793540),(518,1080924390957080656),(519,932334193106534532),(521,508950742452011053),(522,986377388634980484),(523,184661330094096391),(524,119860593524899),(528,6778658893),(529,10773348932546904498180),(532,32040076400018877038739476),(537,17181548741),(540,15100977321),(546,56631426162767),(549,7584014415),(551,140754267373749),(552,140749971931281),(557,9076770979996205965462),(567,1157525167309324342),(573,53331481591825),(578,1085491220154384591),(580,9003074078440278032546),(584,9445818456959444811921),(586,1071983720276615337),(588,131956429430928),(589,1071984270166769830),(597,86871217586308),(607,1117016417545928856),(609,3911146640623465324564),(611,74357830281905344559308966),(619,999917878962077846),(622,981897982156111924),(627,436871705521209361),(634,807167736395659412763515887655),(635,8744788114220317450372),(636,2097201),(637,441397847553171506),(644,1008928926440472731),(658,9002826355171669590164),(660,783720904035393691),(673,56631426015279),(688,9445746397715736682641),(692,140753663467707),(695,9999892548),(697,454917993693224980),(706,1062977070777794724),(709,53330877685777),(719,8117351107838478549137),(726,56631359103058),(737,136905574113449),(742,824241202765029470),(747,68917036850263168278495256),(748,74357498236005667501957255),(750,1099008066215329886),(754,9445800442560935329997),(755,1639371844329701452),(756,1639371844329504812),(757,1639370194458083372),(766,1080994217999302828),(770,508963389318815791),(776,13503521126143398363182),(781,131957436235950),(782,131957436039342),(785,17614339990118185811017837992636375046),(787,123615100273534084885659652),(796,1744450652739608897723787269685252),(797,414368553207504933),(798,633897237842002364170351968308),(838,10773132750418941878293),(842,16712122584),(843,136904768716981),(844,68009789024702986265403524),(845,12950091770787864870978),(856,17181802716),(858,32988906012697),(878,1751936540138848260),(879,22542538801177),(880,1769950938648330244),(881,1787965337157812228),(882,9187541525778134745284),(883,1751958533056086060),(884,3285263),(885,1823994134176776196),(886,1842008532686258180),(887,59380406575172),(888,56630687752217),(891,981902380337037398),(892,6715330999293802741814),(893,140748831080607),(895,9224493560170953719986),(897,3252503),(898,7231934386406568001588),(899,3350807),(900,3219739),(903,14315123785353289572356),(907,3318049),(908,3350817),(910,3219749),(911,3252517),(913,3350821),(914,3186983),(916,3252519),(917,1067452075250319412),(919,3350823),(920,1769972931565568044),(921,88859811120683203371794438),(922,1783483730447679532),(923,14352044320389790793794),(924,1819512527466643500),(925,1842030525603495980),(928,3285297),(930,1153042457664700484),(931,14499618272979467206722),(932,32040076413534073967444034),(935,17181802589),(937,3350845),(938,26297162090371741957390355),(939,855786744209129614),(940,62129789599807),(942,3350847),(943,1130504123730542686),(944,3187015),(946,3252551),(947,125351842578486),(949,14942340130748496445506),(950,137454054768821),(951,14610298737421724516418),(952,15053034108739421585474),(953,7969961822626344386713),(954,1153057310400872629),(955,9445831965007467126946),(957,105014904504479),(958,3318109),(962,3318111),(963,32946918338680239438708780),(965,1153042463033950356),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(969,1080944183911415920),(971,963850593599782998),(976,1107986125593870486),(977,819735405523927094),(978,262472608211071987804990292012),(979,8412404431376664789092),(980,1035908187637710950),(981,684627416702812184),(982,1008886589873487968),(985,140749636509869),(989,2150158270771006118223683948429316),(990,136901480063109),(996,1974441),(1005,1153053456673406992),(1006,810728206269186100),(1012,6375989316),(1015,1153045214430691535),(1020,118207768879236),(1026,12282405027),(1029,1153046863697846440),(1031,4888635188480499354405059534512278),(1033,123707340374161),(1035,1040435979809554582),(1036,140753662918815),(1038,486444288650321940),(1039,571993285661066193087746924678),(1042,62128917159968),(1044,1130530513351917630),(1046,131957302001805),(1047,576949881743031782161245421718),(1049,968361341327933576),(1050,77380476912842898882805922),(1056,454900949786730532),(1062,876645),(1067,454900949786730537),(1073,105015844151461),(1076,140749770719407),(1077,2150098844208105591415721020260358),(1083,22542538678277),(1087,1117012568181407864),(1089,26391030824977),(1090,67),(1091,8560329705973257527462),(1092,15435964483),(1093,29139809804310),(1094,88255274414892394825711620),(1095,32989040254996),(1096,436871705521192977),(1098,2292164849161604518157858751168516),(1100,1116972980930379896),(1105,14610330271413866733609),(1111,7181320242),(1120,125906363785364),(1124,62129655373895),(1126,140748361293969),(1128,56631157776466),(1129,30240126869509),(1130,1107989974220185750),(1131,67627549253702),(1132,6308945942),(1133,6308913214),(1134,32989040255001),(1135,9003056068993060470933),(1136,1071984270166614182),(1137,123707340431522),(1138,67077793439806),(1139,9003042556541085704304),(1140,423386197889835033),(1141,34088551882774),(1142,6174728212),(1143,84122774044758),(1144,9002826349666929926166),(1145,55531511775268),(1146,1085495068914892996),(1147,968378385771675798),(1148,3800484172986658922532),(1150,9076811512392851906713),(1151,60479448473622),(1153,1067479018251862178),(1154,1026920776101969940),(1155,1153021022288756895),(1156,25994340200031293565616132),(1157,99516071198856),(1158,77380440032886435764535392),(1159,30240126828564),(1160,30240126607365),(1161,30239925592079),(1163,120960037789850),(1164,137455329837165),(1165,477415099498610732),(1166,140753663467740),(1167,1153045211813003423),(1168,17181802675),(1169,62129319575569),(1170,262470492037476332793191841836),(1171,136905574064343),(1172,16442654772),(1173,16376045715),(1174,16711999704),(1175,100616656642183),(1176,118209782268063),(1177,55529901023268),(1178,9445831965006527578274),(1179,62129319952446),(1181,17181843661),(1182,62129655570512),(1183,1121530463137759401),(1184,17181671533),(1185,9076843046387410321519),(1186,8302007728899599098006),(1187,9003096601389706879145),(1188,116010759012502),(1189,6308741171),(1190,999920078253867162),(1191,1013432526134640680),(1192,37387422310420),(1193,1153058410315161769),(1194,140753327849651),(1195,968374537145335958),(1196,118208439959606),(1197,12282405012),(1198,548917),(1199,1433767),(1200,118757524570245),(1201,6493952053811352813704),(1202,67707742001203571594543246),(1203,74357940935341591244529842),(1204,53332153090118),(1205,45633759518740),(1206,13221101638),(1207,83572547723273),(1209,140749770604689),(1210,310770916827136005),(1211,32989040255012),(1212,6778749010),(1213,7932901679850289528979),(1214,9003056068993060806820),(1215,463901001477644326),(1216,34088551882790),(1217,454917442998018089),(1218,59380406648900),(1219,6778650694),(1220,134152700993684),(1221,105015642619928),(1222,968374535400382488),(1223,968378385771700374),(1225,454892702644117542),(1226,9187302800358770991254),(1227,12282404997),(1228,7584178224),(1229,62128917299292),(1230,9076897086833690296498),(1231,1153058410315186357),(1232,486444289657053225),(1233,140752789995536),(1234,136904701436071),(1235,454893802491289620),(1236,9445588749185166074001),(1237,1152977035447410729),(1238,9113790578280315134116),(1239,62128917282848),(1240,3911115110478472429574),(1241,436896997308817433),(1242,43985163067417),(1243,1153020471996071988),(1244,9003042556542897725604),(1245,508960090515251217),(1246,6778748948),(1247,1026920776773058580),(1248,55531511652377),(1249,9445854489604888641688),(1250,1153056756819443887),(1251,17181302951),(1252,50581091942420),(1253,6862963503626974273679),(1254,6308716599),(1255,125357144858724),(1256,127555161366691),(1257,6778568712),(1258,67102135280663800927477910),(1261,38487470710809),(1262,125356405727284),(1263,125356539945014),(1264,140752589668568),(1265,9999974468),(1266,134152700993700),(1267,1040433780048076967),(1268,12818792558),(1269,67077793488945),(1270,62128917102600),(1271,508960088904769561),(1272,120958829715596),(1273,30240126828569),(1274,1099004215442186413),(1275,62128917102660),(1276,53331683287072),(1278,454917444675936324),(1279,37386952409108),(1280,1080990366486618164),(1281,29140413874201),(1282,1062946280693858449),(1283,67404108413587084887031944),(1284,120956212355205),(1285,1918569482702643314692),(1286,92368640614409),(1287,9003056068990040613028),(1288,53331817504836),(1289,17181843601),(1290,12282364063),(1291,8275502924778873322417430557376560),(1292,22542136057876),(1293,1556529),(1294,135805055443113),(1295,123706400850079),(1296,247715573369208839),(1297,1765445692438265902),(1298,102266460979345),(1299,1126004372998119578),(1300,30240126844950),(1301,62128917299232),(1302,391851654179504153),(1303,22542136057878),(1304,238708374114467845),(1305,56631157776446),(1306,454892702174330888),(1307,1441855),(1308,936845491127328910),(1309,963862685744357416),(1310,7748434239112925577363),(1311,72543814246061062355009672),(1312,936832844864536709),(1313,1126034062630944973),(1314,83016819294246),(1315,9194569798),(1316,84122707066889),(1317,1013431426019131444),(1318,113260906021007),(1319,999886538518192270),(1320,9445858999801920897183),(1321,73753035317191154129739940),(1322,8302025743849005637831),(1323,118757524668439),(1324,62129655119889),(1325,26391030841369),(1326,8523404687681248616600),(1328,1153058409174204597),(1329,454896551270432809),(1330,67077793439838),(1332,1121523316177813670),(1333,136904298913973),(1334,972895730301067411),(1335,6778290196),(1336,14765211781),(1338,8855477612800871088297),(1339,140752521527350),(1340,1107994922022486151),(1341,5192905998787523407723776267829410),(1342,131957435981998),(1343,120957890240660),(1344,32946918338680238968946732),(1345,13745371906055),(1346,495452588557656105),(1347,4888607949871806898032869779841159),(1348,16106971203),(1349,62129655570480),(1350,1044962118283944007),(1351,50583038468167),(1353,16174735522),(1354,104466088272034),(1355,9445746394417134698655),(1356,118209782243481),(1357,9445818456959042117839),(1358,1153054010859258061),(1359,1153045214564933848),(1360,1153045214363582679),(1361,16711950526),(1362,8523251546599468048471),(1363,463926291520200745),(1364,4501460462632102674469),(1365,118757524684933),(1366,1121531562515169449),(1367,136904701681880),(1368,12148048025),(1369,62126970511368),(1370,62126970707985),(1371,104466088214673),(1372,138005085331604),(1373,105015642783906),(1374,1013429776952729733),(1375,1112516666678870180),(1376,84122706026505),(1377,16779215073),(1378,614083549412826601206813065336),(1379,1126004372998078623),(1380,12147826821),(1383,53330877554705),(1384,16779059381),(1385,9076843046387410083975),(1386,5030646720749273548753976197185702),(1387,15235195044),(1388,8781690634858913120422),(1389,140752589619405),(1390,8892371100950437871782),(1391,73752924623199418436657316),(1392,43985028849681),(1393,2097215),(1394,1108020211259728038),(1395,1040432131183132807),(1396,8191210148874180280465),(1397,1031423832416747653),(1398,1040435979809628310),(1399,96768567296159),(1400,999899734335545494),(1401,12752101545),(1402,981897982156013608),(1403,9076766458802244731033),(1404,1098999262740324446),(1405,792725353370058887),(1406,8855464055267173736489),(1408,1121500773102297223),(1409,1080947483116970008),(1410,1153058959936331949),(1411,9076870068535266418886),(1412,9076838540037124833391),(1413,100616455315606),(1415,9261364533069014925476),(1416,125355601207437),(1417,824257149979140258),(1418,37178490820794456987779116),(1419,134152566751385),(1420,1044961022799618212),(1421,16040017982),(1422,131956495745078),(1423,2150187984959095415146879673450502),(1424,860283745827127432),(1425,134152566751365),(1426,56221433915197022134190213),(1427,1026941672595169428),(1428,16175112412),(1429,32039596730626465721270276),(1430,62128917086216),(1431,508960088770551833),(1432,99512581062724),(1434,1080994217999433876),(1435,9076766473646993752159),(1436,1153053461304803476),(1437,1107986125593763990),(1438,140749770662050),(1439,55530034888709),(1440,17181311039),(1441,508963389520142377),(1442,25994340335139282386731012),(1443,6510305342),(1444,819754098428919829),(1445,140753864720571),(1446,1126004372998119583),(1447,118209647992979),(1448,508967237811044429),(1449,7584178256),(1450,9261373529272213880982),(1451,792728651904958600),(1452,15053020599040051101762),(1453,454892702778163205),(1454,1126004372998103199),(1455,9445818456959310561485),(1456,98966650945557),(1457,12818792542),(1458,56631627382820),(1460,140753663148207),(1461,1108003718115508383),(1462,122603734704231),(1463,6778749015),(1464,1116994974048518160),(1465,1153058409375604951),(1467,59929558360084),(1468,9445831973806110441636),(1469,9003051565391419875492),(1470,7969961827575153287318),(1471,118209782390943),(1472,1842008533156143110),(1473,34088551653395),(1474,26391030824985),(1475,9150589481488032718968),(1477,4169419068205819101221),(1478,1008905282778824725),(1479,9003001962018072412240),(1480,3691388975),(1481,2292174757820886732389191126466604),(1482,67076719501344),(1483,9150553421901131186296),(1484,13356277840),(1485,55530706247705),(1486,130299712094288),(1487,17614360195764928077432756408097587204),(1488,8187682863),(1489,990910675546194053),(1490,140753663148177),(1491,6308634671),(1493,247720521641435143),(1494,134152566628500),(1495,7248584796),(1496,108312969494662),(1497,33853944744784538091667500),(1498,53331616104480),(1499,6778749019),(1500,463901001544704022),(1501,33853833920188962826453008),(1502,277330607363507519032045912080),(1503,1080962876816883733),(1504,1026940575633997924),(1505,548905),(1506,972895723387936791),(1507,936845489248256133),(1508,51682885427225),(1509,7181475908),(1510,549493036112388155),(1511,9076798001593970114583),(1512,56631425687559),(1513,7382483003),(1514,22542136057861),(1515,59380540940324),(1516,1026904284635504661),(1517,56631426277455),(1518,59380540940356),(1519,1157561451729903703),(1520,12282405028),(1521,141299458900022),(1522,8892262985418564313228),(1523,55531578957860),(1524,1040457421158785193),(1525,8892371093253319286929),(1526,9187505470039859232936),(1527,1153058959936856237),(1528,17181663413),(1529,1008890439170834528),(1530,14942340134597927993410),(1531,14610298741271156064322),(1532,1080987069898653895),(1533,53332622442513),(1534,16376045731),(1535,14462706768234515324934),(1536,125906363785385),(1537,9076798001593969074199),(1538,12147531868),(1539,4990076940713688697035309785858180),(1540,609136625549358428175966994566),(1541,454892702644117521),(1542,69823657410009289765077124),(1543,136905708413097),(1544,120960037585041),(1545,6493970066010503446663),(1546,9076798002144061571143),(1547,463901001544548359),(1549,131957436063918),(1550,15053002578593220976646),(1551,144296838723706290810476723457673614475268),(1552,38487470678021),(1553,88255311515560969450618884),(1554,55531511422981),(1555,981886983952621719),(1556,1153058410180829337),(1557,9445759907412489609364),(1558,53332622385169),(1559,477415099498610725),(1560,136904298922167),(1562,1153058959735431388),(1563,9445813950607816720528),(1564,17181368479),(1565,972895729294188692),(1566,126457663250569),(1567,1126034609769242783),(1568,130298906689604),(1569,477416199211565093),(1570,120956547858565),(1571,136905372795109),(1572,122602056810576),(1573,62129319985231),(1574,118757524668551),(1575,9445818463553896972450),(1576,1126034062630944941),(1577,1126034062026612909),(1578,12752101521),(1579,6751972253422200602687),(1580,73753367372096930460377261),(1582,9003074085041173471396),(1583,136905708413157),(1585,84122707042437),(1586,1121526065091354820),(1587,120956950577299),(1588,815243901531111464),(1589,815235105438089240),(1590,609123930057148854216512536616),(1591,136905171460325),(1592,1153058410180960485),(1593,62128715882575),(1594,33853944744784538091667493),(1595,53331011706888),(1596,10810269458237556883522),(1597,6778798116),(1598,120956950569100),(1600,105015642751016),(1601,62126970576913),(1602,279806488954909476201370861634),(1603,125906229543045),(1604,59380406452244),(1605,6376087572),(1606,391843406902665236),(1608,3800484172986658979881),(1610,1040432130579153043),(1611,7584096323),(1612,9445854496202428293336),(1613,1085491220154384529),(1616,262470492369526734969022652439),(1617,9076870068535266394247),(1618,8523368657784919343254),(1619,1067452079008948356),(1621,549493036112338997),(1622,9076798002144061571207),(1623,8191327264457945768071),(1624,16711876823),(1625,609139043437913678975786860679),(1626,508963388110798895),(1627,9187577559523157352663),(1628,9003096603039176081572),(1629,73753035317191154062360708),(1631,9076770979996205637767),(1633,17593863946257),(1634,74357129229057803783684231),(1636,123709958095064),(1637,67077793103919),(1638,123709756727450),(1639,137455329878236),(1640,140754267545829),(1641,62129789337617),(1642,9076798003793396162695),(1644,936861434247258248),(1645,1121531563320606901),(1647,9076798003793396162710),(1649,84122706968597),(1650,132506520920284),(1651,7932955736241568268438),(1653,136905372786904),(1654,33539064520742),(1655,126457663250599),(1656,1040432131183288470),(1657,7969961814377993781383),(1658,136905708413159),(1659,137455329968221),(1660,391843405828882440),(1661,423386197419933718),(1662,131957436039345),(1664,1040435979809603750),(1665,1472713363241877508),(1666,56631627259945),(1668,262470492037476332793527459884),(1669,604186074354943536044875022504),(1670,136905372770524),(1671,10847144917140509089798),(1672,1040457421293019305),(1673,62129789599789),(1674,16175169756),(1675,1842008535035191302),(1676,981897982155882520),(1677,136901345689748),(1680,8302034750497363517593),(1681,17181802723),(1682,815244452159545492),(1683,6510272534),(1685,1080994217999302833),(1687,6644531220),(1688,10846928735012546469897),(1689,123157584150624),(1691,14832672933),(1692,30239120080915),(1693,689133216292536388),(1695,1085491220154384592),(1696,1044961022799421613),(1699,67076786708530),(1701,761192459732680839),(1703,1085494515132055688),(1705,1121530463204868279),(1706,10773348927599706152964),(1708,423386197419933721),(1709,131951059804241),(1711,1103508914581086358),(1712,13429734144349726933060),(1713,981897982155816976),(1715,137455329968353),(1716,1153054010859307213),(1717,62127776063527),(1718,16175079600),(1719,279807698028289527123580387394),(1720,84023517582450822507331602),(1721,999917878961823879),(1723,60477300727830),(1725,32989308690457),(1729,1116976830227726456),(1730,83019436843090),(1731,252559716987521837668862312452),(1733,74357719601440899416244374),(1735,8412679160296561352741),(1736,6494015113553259995281),(1739,247607956756593339174915981316),(1740,262460819745340580137078677510),(1741,136905708282071),(1742,62129789739056),(1743,1008926177124515936),(1744,262470492037476332790507159556),(1745,121509860540440),(1746,73751153456520973482246168),(1747,495452587550883862),(1748,999917878961954963),(1749,454892702778335252),(1750,9445746396616157954201),(1751,968389931113570457),(1752,2028404386586195586886435954900998),(1754,140753394712749),(1755,67077793480783),(1761,8560329705974398263431),(1765,968378385771577497),(1766,391847256133115929),(1769,454892702644117512),(1770,16577372324),(1771,1933537),(1774,73753182904656193365049541),(1775,9003074085041039229132),(1777,463904850171043881),(1778,18777597050402363529304283675741339692),(1780,463901001410486280),(1781,1026940575633997893),(1782,216195324652494865),(1783,486445391383273513),(1784,62129319977008),(1785,17613609726801645310645872814238875652),(1787,29138736037896),(1788,83016684871688),(1789,6778667028),(1791,13691822229),(1792,55530840563737),(1793,62129789829217),(1794,62128917282903),(1795,123159866179671),(1796,62129655570529),(1797,2150175606465544500002193808932908),(1799,4169428084751056896039),(1800,2292182188181463838263381710028846),(1801,69823657410009289765150873),(1802,126457663250575),(1803,2150098843603716468584700197396484),(1804,140749770719391),(1805,90713400713241),(1806,247715573369307155),(1809,67077122302031),(1810,55529364168729),(1811,1643872141999194156),(1812,212945636025596127444004290564),(1814,13745371897864),(1817,53331481591816),(1818,119988322814685248619708420),(1819,37387422310425),(1820,67627347927078),(1822,62129319952422),(1823,549493036112338963),(1825,463901000940683289),(1826,62127776325680),(1827,62128782958640),(1828,43985028849689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2685111 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ea159c50d00f5 0xef4596806d1b0a 0x4c443d42bf893e 0xf5409283ad102e) (w 0x231424f8969098a 0x2cb2098c0470006 0x2dc42c48087076e 0x19e413d85f90536)) (q (w 0x2442883970262 0x231415f88bd0ad6 0x22cc25e84e91c0a 0x2f7c36888cf0da6) (w 0x11c00187ed049e 0x23640818a568263 0x202215fc87b0986 0xe6415f836f871a))) (q (q (w 0x2f7c3f6800b0262 0x1b4c27480031166 0x4c602384bd049e 0xace2b682b316dd) (w 0x24ac62682051131 0x22f4001811d1562 0x4c449488670566 0x1fb412786d309d2)) (q (w 0x11c25e80030012 0x160427b85868263 0x19e465c424f8cf2 0x4c400188ca8567) (w 0x20644044131808e 0x20e409a42bf9072 0xedc2c288bc826b 0x1ac428684b516de)))) (q (q (q (w 0x172409a829b053e 0x127c1ce83a3057e 0x214209ac23b0b1a 0x4c409a80098012) (w 0x16b44594135808e 0x11c24f81350da6 0xe7a098c0030262 0x5842d5413586de)) (q (w 0x37341b7887a82c3 0x4d215fc39d06fe 0x4d65f082090f66 0x2bb21b7c38916b9) (w 0x22f2072c38d01ca 0x108c46e43a98cf2 0xafc43343ad93e6 0xafe00180470262))) (q (q (w 0x2364596844b1941 0x24476850f0112 0x2f7c46788b3021e 0x11c465889710ce) (w 0xafc36986d10262 0x12fc45942bf8006 0x12f45e485230a56 0xf56098804702be)) (q (w 0xe721f5c56905d5 0x2f8441c82011576 0x21ec1888b23026a 0xafc33d823b07aa) (w 0x7ec5074135808e 0x11c09a800887ab 0x2c8c07288088013 0x23145e4887b0622))))) (q (q (q (q (w 0x2f7c33d849f11a2 0xafc09880470012 0x146435740098006 0x3962fa8288808f) (w 0xa22098c6871b15 0x8345464135969a 0x17fc106849a857f 0x127e2de8c468897)) (q (w 0x205a25fc5b118b9 0x11c42aa44c18722 0x130e352890288e3 0x1acc2fc83910269) (w 0x1aac3328d0a826b 0x1abc26186b089ef 0x93e1e3824e8987 0x17e4358452f801e))) (q (q (w 0x16a603b89ec8a63 0x37922d6c51f0985 0x46c50445db8c06 0x1a4603b82488c07) (w 0x1be2363c6811b35 0x19d464c46f58286 0x1d6e0ec88e68df3 0x1d523e8c3ab1655)) (q (w 0x2eb42924755861a 0x130e33c84c29173 0x2c922d6c6790b59 0x14ec70948e78026) (w 0x23ee32989ac91db 0xf52480c5cf1c21 0x17442ed43d58cfa 0x240e10c897e8bb7)))) (q (q (q (w 0x2f4a3afc6690ebd 0x79447c49158702 0x24a633c8a5091f3 0x285a09ac6790269) (w 0x19ec49543a7874e 0x1d6e33c875a9273 0x23b23aac4a50ea9 0x45463348ed89c6)) (q (w 0xe9e4cc83a692d3 0x2eca4b8c67f19e9 0x147c405497f88ea 0x1ac24ccc6cb1323) (w 0x114c2d249ad8afe 0x11dc0408da093af 0x27ee4d884b893b3 0x1abc35886a501c9))) (q (q (w 0x1ab469583a281cb 0x283e14b862a9413 0x27561c88ae913a9 0x27661fa89d907ed) (w 0xca250bc18b0375 0x19ec1424a5183c6 0x297e593878a94af 0x1a660d486990abd)) (q (w 0x359a52fc51f14bd 0x19ec59a81a90252 0x4a652f86cf0a3e 0xd52367c42b078d) (w 0x142a52fc65f0cda 0x2d2c1444a67832e 0x7c2554a738cf6 0x199432b86ae951b)))))) (q (q (q (q (q (w 0x29d61668a749523 0x1aba565c3090651 0x30e43e74acd8d46 0xe7c174893495d3) (w 0x24d65b480e485d3 0x73640a81cd0fed 0x2bfe26085f50d65 0x2c360eb81d506ad)) (q (w 0x6fa260c6870982 0x11540704b258172 0x18ba593c0b9037e 0xe8a595c295051a) (w 0x1b4c3bbc39d0eee 0x125653a84949667 0x7ac5ad83c11265 0x13fc38481849267))) (q (q (w 0x12943aa8727098a 0x1fc1ae8d87043e 0x33e444782b100ea 0x22141828dcd068e) (w 0x12946c344ff825e 0x23a467d84c50706 0x6f2252c12f110a 0x115c22a82d10a52)) (q (w 0x132602a84c8898b 0x238227bc53109ed 0x1292294c9550c6a 0x12960978cfb0992) (w 0x22a2264c6730b85 0x2cca298c24b03ca 0x83c4c045c38a3e 0x4f464a47098706)))) (q (q (q (w 0x16bc232806a8eab 0x2cc06d446587c6 0x23a655d881691c3 0x298a53ac679097d) (w 0x11543204b4b860a 0x2d361828bb888ab 0x2c9c0db8509037d 0xf4c5164509816e)) (q (w 0x40c59c4a2d842a 0x2d7645d8b2780e6 0x186411883e30b5d 0x37606e87b48463) (w 0x2c2a1f1cdb50bf9 0x191c4684b678286 0x85471e48d194ca 0x2dbe5fe881096d3))) (q (q (w 0x2dd630082151b4d 0x2cb25c4c27b156d 0x18421e0c0810782 0x205a5d4c6bf0572) (w 0x17225c4c38d1712 0x76c2c485850ad6 0x18bc12583b70bbe 0x2eb616d808715c2)) (q (w 0x2f7e39b87110385 0x8260cc6d1109d 0x640e981d51b22 0x1032619c01d0026) (w 0x1672206c5cf0ba2 0x10ac2c04c478796 0x2d744324c5b885e 0x31761468a8a96bb))))) (q (q (q (q (w 0xfda59fc07f167d 0xe1c5134c6180fe 0x234629588d0870f 0x1032513c6e70e79) (w 0x31ea206c8c708fa 0x148400a4c6783ca 0xf7c20681e115fe 0x1e3432d86691062)) (q (w 0xd5418c835100d2 0x6fa57fc14b0d12 0x2bfc6778c7f88be 0x137c27188ad1006) (w 0x19bc1a8852309b2 0x9ac0a5868906aa 0x21d42e885d513d2 0x174c2e8859895ff))) (q (q (w 0x324e0ab8802991f 0x2c1a618c4e11861 0x1d743c44b078c26 0x9cc2008533070a) (w 0x1b04135840304de 0x9be2a385d10baa 0xdfc401815706a9 0x1a242e885d50d82)) (q (w 0x137a139c8a10622 0x17442cb4401893a 0x1458544038ba6 0x2862002c80302ae) (w 0x26d42a68c95821e 0x13bc26b4c9984d6 0x212c64c83cb193b 0x148c4018157000a)))) (q (q (q (w 0x22b43f3868b04d6 0x2bfc137827310c2 0x212a002c8751142 0x2ada64cc861192a) (w 0x1f1c1c68355062e 0x324c64c81c11006 0x26523e3c6891062 0x1f1c401883102ae)) (q (w 0x25ac25b47c79196 0x9cc00287c692d7 0x2bfc3f3826f115a 0x1b8a002c8751142) (w 0x83c6f9426f8216 0x136c2a083e884e7 0x3b41a347c789b2 0xc14082810b04e6))) (q (q (w 0x2bfe32a8c3e932b 0x169c2d280690469 0x324e33c85fc987f 0x300e0b68c0307f1) (w 0x38a264cc0c501b1 0xc9c025807f060a 0x217264fc16902de 0x19c2644c9dd1912)) (q (w 0x1ac2650c1d703b2 0x28941cf4ca98bea 0xb3c2948ce69973 0xfa465c8497149a) (w 0x55c0df84df00c6 0x102c2088197071a 0x313a167c4a70d12 0x3c64c452985d6))))))) (q (q (q (q (q (q (w 0x289409180350716 0x2cd41f185fd014e 0x1abc33c8529092e 0xb3c0c78dd70322) (w 0x1a8c227840b0822 0x157c54f84e3199a 0x63e29a85150da6 0x2ce40d48c9b015d)) (q (w 0x4c65081230cf2 0x102c0c78279003a 0x1a243518515089e 0x14d454f84e3094e) (w 0x2442c418f8da6 0x14a63298ae4859f 0x208254fc009114d 0xa7c55d8ae58012))) (q (q (w 0x63c6eb83a3073a 0x177c6eb418f8da6 0xd4c32e8ac2989f 0xe6c1f58301138e) (w 0xc4436982011576 0xc06402881317c2 0x14e424248059322 0x2b0e1de8bdc9323)) (q (w 0x238c4ac81570fe1 0x117432048e38672 0x238c4108b3c92b3 0x2162471c0090da6) (w 0x24081810f12b6 0x1b4c33d880492b7 0x20c0b5480591c6 0xba416a87bf024a)))) (q (q (q (w 0x19e42fc8abb0a3e 0x210c410881d113a 0x20146eb85df10b2 0x238c00487df12b6) (w 0x17fc56a48058da6 0x177c377481d8796 0x211c1de86b10972 0x1f0c57e8a5892b7)) (q (w 0x12142af8b5d090e 0x22d256ac6d30a72 0xb4c67e85a51516 0x2aec2af839f0996) (w 0x10bc56d8b5d0b96 0x2b545e0893b0bf6 0x30c4344818f104e 0x256c6eb85df1522))) (q (q (w 0x238c402851f07b2 0x1cc644493b8da6 0xf64369895b1276 0x375c2ef88e30a3e) (w 0x346408784dc80e7 0x6a459c843b1322 0xf646eb80730206 0x238c0c786d30a3e)) (q (w 0x55c6134073900a 0x2aec09182d5034a 0x63c20c801f002a 0x17dc4718301100a) (w 0x1abc3528dd70bf2 0x2ba16ac6790da6 0x309c0d381a50076 0x121c22984df02ae))))) (q (q (q (q (w 0x1a9416a85390abe 0x1abc2fb85f90cce 0x1a240c786d31bae 0x147c0398679100a) (w 0x1ce29d84aa8077 0x1fbc2b18adb092d 0x63e4098a930da6 0x1efa16ac0090ded)) (q (w 0xc0600488a514b2 0x2554355865d1389 0x14a416983010bbe 0x30dc1c589c70742) (w 0x2cf4409818f09c6 0x63e01d86d31526 0xec0c78a9915c9 0x19ac26a403b8a3e))) (q (q (w 0x63e33c8587157e 0xc06229801b07d1 0x358c2f68deb15c1 0x1ac456d849715ea) (w 0xe8623486d30fde 0x36b21ecc6731851 0x138c2ae85350742 0x6c54643a18da6)) (q (w 0x14ec1d0848d157a 0x36b42ae87ef0a6a 0xe8628f86d309c6 0xe8a294c5390ac1) (w 0x2b6a2b0c6d305f6 0x36b22b1c6d309c6 0xe8c17e84970a3e 0xe842b086d30ac6)))) (q (q (q (w 0xe8428f87ee8743 0x27821d0c6d309c6 0x19745aa45618a76 0x136c28385448ac7) (w 0x181c36246ab89ae 0x2162409c52d100b 0x2c4c1ab40cf819e 0x23de1c688f691c7)) (q (w 0x1f420c9c6a50325 0x12ec25b804b0052 0x1352025c16902de 0x135249dc6630cde) (w 0x21b24aac3b10766 0x12045d6495b8012 0x1cec3ce85ea938b 0x11e623c8b508bd7))) (q (q (w 0x4c254cc5b30b0d 0x9dc1178817059a 0x57607a815c8263 0x20ea55fc4810f81) (w 0x37ea56ac9dd1c92 0x2bf66338ae18c96 0x2c4e0ea81d90b55 0x19d42c38ca70dc9)) (q (w 0x1b1c57246e58b7a 0x274617e89d0967b 0x40c08788b91021 0x18043d448b984fe) (w 0x7640ea8ad896a3 0x29d62f68a7495b3 0xfd234dc69b0a65 0x1062222c445079e)))))) (q (q (q (q (q (w 0x17b42c44b55894e 0x2d760ec81d30cf2 0xc1408481110c71 0x2f762518d708c73) (w 0x1b8a01cc1090071 0xfd4084811107ae 0x15445fa83b90976 0x1cd439c873b16b2)) (q (w 0x1f4a613c8311036 0x1672618c47f1a76 0x30c261bc21b07ae 0x12da633c4bb0206) (w 0x26c464cc1090946 0x1af42938c3718ce 0x319e23f88310aa2 0x40c44782930651))) (q (q (w 0x309c633850d0352 0xe0c01080af08fe 0x15040df80b90702 0x64009801d04f2) (w 0x285a13cc37f060a 0xdfc13c84190a7e 0x12842a1892484f3 0x1066418881b0c96)) (q (w 0xa4c20c87a5096d 0x206c447832906ba 0x8220cc3051062 0x14342598c311822) (w 0x40c00c8013003a 0x2a463380208a87 0x4c00e85210352 0x106408185430032)))) (q (q (q (w 0x1f4c47782790836 0x6400e80130f2e 0x117c1f442798fe2 0x14ec0df854389ae) (w 0x208a3d2c01909c6 0x16341bf87a504f2 0x6400e87970fe2 0x9e63e9801311de)) (q (w 0x11fc41b8e0f07f1 0xe6441182d305fa 0x5ec036858d0f4a 0x31dc41147a58fa6) (w 0x135c1e583e914aa 0x16340ce87a5036a 0x1f4c0bd806d0032 0xb2c22f81b8833b))) (q (q (w 0x273461347a589ae 0x148c29d882308fe 0x223c19482930f4a 0x1e5c10c8305033a) (w 0x843e988ef0fe2 0x676009801d0032 0xb4c17e8df1106d 0x138c0b8882304b6)) (q (w 0x1e5c0ea81d3033a 0x64009801d0fa6 0x1c6c0e486e6833b 0xee41de81ef0fa2) (w 0xca46188293077e 0x11fc1fc8593111e 0x5cc271806d1046 0x20c4010819d02ee))))) (q (q (q (q (w 0x203410c821b060a 0x4c3e988ef0f2e 0x30ca0cec01d0032 0x18e40ce80c705f6) (w 0x378c4c0880d0436 0x243e9881b04f2 0x154429184d4833b 0x9e62918c148393)) (q (w 0x12aa2c9c45307d1 0xe3425546f58dea 0x64009801d0f4b 0x295437a835094ab) (w 0x4c00e819d0f46 0x6763e981d50032 0x1bd6408867b16dd 0x1914711419d833a))) (q (q (w 0x67430583cf0b2e 0x241d08796833b 0x4c00e819d1046 0x25f20cec7d30032) (w 0x301a4bec1d903a6 0x29562d783df16aa 0x14ac41587970d0a 0x4c00e85ff0c02)) (q (w 0x19cc0ec81d50032 0x4c00e8a5496ab 0x29560ec81d50032 0x339c603c1570955) (w 0x6400981d7003a 0x23443d44c1583aa 0x4c0eb801d1a02 0x305441081d50032)))) (q (q (q (w 0x4c00e87a30f4a 0xc44c47a58032 0xf2c4b68588982b 0x295456c896d8bee) (w 0x18042ff882b0d0a 0x15442868679171e 0x1e5c23e81d903a6 0x6400e80130012)) (q (w 0x17fc56c882a984f 0x2602618cb8f0c02 0x1ea468b85950832 0x17fc22485af080a) (w 0x75400c8013003a 0xf2c418881b03b2 0x1cfc4c182dc8833 0x1afc5c887310c8a))) (q (q (w 0x36742f180c9139a 0x19ec3ee84190c52 0xf2c0278c310ca6 0x261c288850f165a) (w 0x243cb8831077a 0x1e442a8850d1456 0x64009801d184e 0xb7220cc47d0f4a)) (q (w 0x254c4064a27944e 0x1394557882a92a7 0x10ca557c7d3033a 0xe0c48044338d9a) (w 0x309e36086290702 0x1e42618c10f15f9 0x64009801d1736 0x2ce428684ba9867)))))))) (q (q (q (q (q (q (q (w 0x20345fe88b90246 0x1b341ec87ab1866 0x1e5c3c883bd0ce6 0x14ac00c801d0026) (w 0x22e620c847d0c3e 0x128c1dd80251b41 0x20c440d8979137a 0x13c20c87e90302)) (q (w 0x1e441de83fb130e 0x11f400c8013003a 0x1fc3dd8e3497fb 0x1dbc3b283dd033a) (w 0x13c5fe854b0a22 0x6044c387e907f6 0xef445c88990006 0x64009801d0f22))) (q (q (w 0x1e9423e88311036 0xc3c6b748b98832 0x1a04044895297fb 0x29524a9caaf0d9a) (w 0x1a144b6c5af12da 0x35bc2ff86011056 0x2433c87970a5a 0x4c00e84f30a22)) (q (w 0x7640ea81d30032 0x15b420c847d1036 0x74c4b64aaf9172 0x2d4433c81d903aa) (w 0x11f440d8d6f0bfe 0x4c3cb88b90ada 0x2ffa4b6c019003a 0x59c01286e1033a)))) (q (q (q (w 0x12d425d804f0946 0x206c4b683b907ea 0x11f455785570006 0x25b620c85270a5a) (w 0x59c3148b771add 0x1ea40ce852d0c02 0x206c293896d0d0a 0x155c45c856d0832)) (q (w 0xc3cb847d155e 0x226400c801d0026 0x25b600c8013003a 0x22e44b6895315c9) (w 0x8ec1d68b6e92a7 0x2b643d485c9033a 0x1dbc6b7871f0bfe 0x111c33c85270b0e))) (q (q (w 0xedc1dc83bf0796 0x74c30f83fb07f2 0x11f4418881b03b2 0x22e42b684190f4a) (w 0x4c004879712a6 0xf1a3d2c019003a 0x10ce00987a50866 0x17dc5aa85df1c05)) (q (w 0x74c21984190b12 0x22e43d281d90cea 0x43c19a88108833 0x75e0e981d70206) (w 0x43c0eb867b1021 0x10ce18f86f483af 0x1e9620c8b3d1045 0x3052216c42d0ab9))))) (q (q (q (q (w 0x4c00e80190f4a 0x208c1d087d28abb 0x4c2ae87970832 0x1d123d2c019003a) (w 0x37ec25d864b0a1a 0x4c3ee810f077a 0xf1a3a2c01d0032 0x19e435885890a36)) (q (w 0x18a452a8b509037 0x1abc2348c1b0cba 0x177c2fb851f0abe 0x9fc0ec81d31036) (w 0x209c33c87f10a76 0x4c2ae87970e8a 0x208c2198019003a 0x208c369861f0832))) (q (q (w 0xd6a0ecc7a50832 0x9fe3448157071a 0x135220cc15713a9 0x1ea22aec68109c2) (w 0x17fc300820d0b5e 0x55c3d18d770692 0xec41da84df024a 0x25123a2c1d90766)) (q (w 0x28aa3d2c4e3028a 0x23bc26f47f18a46 0x206e25e83b30762 0xda41488c4b1249) (w 0x299431482b10c8a 0xda63008e3d0c5a 0x1e3c2e586791389 0x6dc0c48a950c3e)))) (q (q (q (w 0x1c640e180c7149a 0x181c2d285af080a 0x1ea450d862d0bfe 0x1544288850f06d2) (w 0x367c2a2847d1456 0xed427184e5099e 0x103c1d883a50f1a 0xdfc0ec8409082a)) (q (w 0xda2267c52302be 0xe943c685110a1e 0x367c23e855108fa 0x1a143d484ab0f4a) (w 0x103c1d983b109b6 0x1fe40ec8409082a 0x1e9426684ce8f4b 0x312c5ac44cd8a46))) (q (q (w 0x11f453285510c8a 0x12ec56083fa899f 0x14b45fa8b590772 0xa4439c873b099e) (w 0xe0c3008d9d0c52 0x1e8c3d4847d0702 0x138c34486851b3e 0x1fe426684d709be)) (q (w 0xecc1d883a50f1a 0x7642048415081e 0x8ec1e682dc899b 0x1cec2e4873f0ee2) (w 0x177c14885810e62 0x367461386291782 0x1e341da861f08fa 0x103c1d78415074a)))))) (q (q (q (q (q (w 0x1ea430081d90812 0x2492267c52d0a4e 0x1e96314862d0522 0xe0c1c08653099d) (w 0x1eac34487a30d76 0x1fe63408685099a 0x26d41fc808505b9 0x342439884470e7e)) (q (w 0x18a431684270522 0x13cc30083830702 0x11dc236869a9063 0x1e3a418c4f31062) (w 0xfb43ee8a850a4a 0x322c0748103021e 0x11b401080b70d36 0xe943c684770902))) (q (q (w 0x149625581d9097a 0x22e6083810d0dd5 0x322c6978c4b0a65 0xa4439c87851172) (w 0x20c429286290c5a 0x134c3fc81bf186e 0xdfc25e83a50f1a 0x1eac1c183810ca6)) (q (w 0x1a143d48601099a 0x148c34487a30956 0x5ac1f7859689a7 0x1f721f7c4bb1a5e) (w 0xfbc081810f1a4a 0x2dd4418878f07df 0x12f41d2878d099e 0x1eac1c183810ca6)))) (q (q (q (w 0x1ea43008681099a 0x1a243d184ab0d0a 0x134c26b81250d76 0x133e29181d90762) (w 0x10e43ee810f0851 0x10541d2878d1b3e 0x1542214c409081e 0x11f43148369084e)) (q (w 0x191c34f8c4b0852 0x2da4532878f0c8a 0x1e8c3d48601099e 0xe943c686890d0a) (w 0xda626687ab03b2 0x30b41e6852d0ee1 0x39244ba80ec899f 0xb745ba82150112))) (q (q (w 0x1cc439d873f099e 0x367431482910e6a 0x10a2267c60108fa 0x1914323869f1896) (w 0x1e3c1f7883114ca 0x14ec26f812516ea 0x1e3430084cf1b3e 0x12f41d983b1074a)) (q (w 0x7642048415081e 0xe0426687ab06d2 0x16ba1f7c4ab0706 0xd1c106839f19fa) (w 0x1b4c21c87dd060a 0x103c1d8861f076a 0x84c446442983b2 0x1c4c38e86e109a7))))) (q (q (q (q (w 0x1f7433e89c5038e 0x5b40878107021a 0x172c044856d02d6 0x494214878f1812) (w 0x187c6cf853b09be 0xecc1d883a5076a 0x7642048415081e 0x1eac345836906fe)) (q (w 0x41e2558339099a 0x151c25984ef0391 0x13bc26d41c982d6 0x7641d983b1024a) (w 0x11f459681c90a8e 0xda40ec83b30762 0x72626687ab0112 0x40c08788c10fb9))) (q (q (w 0x49403984de8853 0x1e8c214816b00e7 0x2240e48d9f020e 0x16cc2da88990f1e) (w 0x105420783b30762 0x13343d581d90812 0xb2430e410786d2 0x172a0e4c5ab0b4a)) (q (w 0x228a164c53b0aba 0x269c12282d9132a 0x367c06587dd03ca 0x1e3c1c084ab0592) (w 0x1e3411782270f46 0xecc2048415074a 0x1e4426687ab097a 0x103c1b481c9020e)))) (q (q (q (w 0x187c1da81d90762 0x9441cc4245841a 0xda40e4837f046a 0xed40ec83b1081e) (w 0x172a122c2450c3e 0x103c1b481c9020e 0x187c1da81d90762 0xe6a128c2450456)) (q (w 0x2fb4197829b0d9a 0x1f72164c6770622 0x94404482c9146a 0x834122822b0f1e) (w 0x1e4426687ab06fe 0x103c1b481c9020e 0x187c1da81d90762 0x16bc67e8a36820f))) (q (q (w 0xec42078369020e 0x41e30f83b503b2 0xec122c3ef0f45 0x1ea2128c1070f52) (w 0x137c6038107048a 0x7641b483b30762 0x83449882448593 0xb2429185451c7a)) (q (w 0x764207841504a2 0x82083c1070f52 0x2cec18b89bb156e 0x148c2a287ab071a) (w 0x301c26d84df09ca 0x1a041d983b10a8e 0x9160ec8415081e 0x1eac61881c50f1d))))))) (q (q (q (q (q (q (w 0x19d43ee814b0f22 0x13844938a6b09b6 0xecc1d882451b3e 0x7642048415081e) (w 0xf640ad41c58d02 0x1b64270853b09b6 0x7641d983b10aba 0x2332122c1c50d02)) (q (w 0x1eac61680210d9a 0x9146cf8cb109ca 0x76420a8409081e 0x103c12285450043) (w 0x56a122c1d9082a 0x137c4aa84e50042 0x1a041d983b1048a 0xe8a010c1d9038a))) (q (q (w 0x1b34352839d10c6 0xecc1da8671065e 0x9160ec86770d02 0x187c36689291411) (w 0x764204867703b2 0x23ac3ee82450cd2 0x148c26f84ab024a 0x1a040e287a30042)) (q (w 0x41c0ec83b30762 0x7163a284aa8043 0x148c26f874502b5 0xec432e869d0d86) (w 0x2b4408381d90766 0x1d12122c03b0742 0x180425587a90d0a 0x41c36186c10a46)))) (q (q (q (w 0x76c4808bd684a3 0x1e3c50e8dd50f22 0xd0c3d48219042a 0x2dfc3a287a30d0a) (w 0x204c1d285230956 0x1a843248107168e 0x10241228d9f04a2 0x9160ec8415081e)) (q (w 0x834188824d0f45 0x17fc34285af0ce2 0x91449b86c50f52 0xec41da82510d3a) (w 0x76433d81070766 0x135c0af84ee848b 0x1b043248345024a 0x148c1d886890f46))) (q (q (w 0x1ea40ec8601126e 0x151c01081070d0a 0x9361498e0a8043 0x18e4487888f096e) (w 0x12f41d2878d0042 0x181434f864717a6 0x9143ee89810436 0x1b043228597088e)) (q (w 0x180449b86890f46 0x8608386850f52 0x1eac5c1810f13f5 0x111c0108d9f0742) (w 0x1a7c4c085970436 0x1b043ee86450c8e 0x1ea43008245126e 0x1e3434486850f46))))) (q (q (q (q (w 0x7642048415081e 0x1cc1a24021820e 0xec3d14073860a 0x7641d983b100e6) (w 0x9143ee8021020e 0x8408381c480e7 0x280c1268326838b 0x252c35084b70c12)) (q (w 0x148c36188db0d8a 0xe943c6810f038a 0x2d1c40982450fba 0x102420780731b3e) (w 0x71608381d9082a 0x182440b828b1725 0x1b141c6847d0f52 0x137c2918545126e))) (q (q (w 0xec41d2878d0296 0x103c6cf81070766 0x9360ec84150812 0x24dc3628b090f51) (w 0x83409284df0a46 0x1e8c1828981068a 0x1cc0e28d19049a 0x10541da82450fba)) (q (w 0xecc204840f0762 0xb54010810703b2 0x7642078409082a 0xa9453f85888043) (w 0x41e14d8ade80e7 0x16bc2d2822b0b95 0x9163358270838b 0x2cb4464804f163d)))) (q (q (q (w 0x1444287847d130e 0x51c3cb424d877a 0x2343cb4251827a 0x19ec55c42a58126) (w 0xda61ef8b068593 0xfbe071845901b1 0x337a214c68318bd 0x9dc30e44cd8a7e)) (q (w 0x1e8418b82888a4b 0x9be082826e8a8b 0x23aa2aec0751441 0x15ac443471386fe) (w 0x3d407e81a08e8b 0x1416282819881fb 0x1b411f8a4502e9 0x1e162368c848ee3))) (q (q (w 0x2a623fcc53519bd 0x95a418c6750ad6 0x2cc4b28509057a 0xa3c146832a8a13) (w 0xea633983a89133 0x228e02080f90761 0x1fd2464c13f09b5 0x30a416749458a76)) (q (w 0x13724a9c6d90ce6 0x234442f49658a32 0x204436689b692db 0x26560ab87f492eb) (w 0x26de2aa882517ed 0x30340aa814f12a9 0x2cb403b83dc92ab 0x25924fdc47d130e)))))) (q (q (q (q (q (w 0x184c30a80e50a42 0x310469149659022 0x21744ee82710aca 0x1b342db849f12ca) (w 0x2b543eb42718ce6 0x216433986cd1852 0x219423e89750012 0x1b34638827112cb)) (q (w 0x28045ce42718ce6 0x127c432847d04e2 0x1a744f4839c943b 0x127c5008a1d0d5a) (w 0x9c633986cd04e2 0x162c3db449f92ca 0x1b244ba883b1426 0x9c613889dd093e))) (q (q (w 0x137224fcd611bf5 0x2a8454d8a4b16be 0x1384365856092cb 0xb3c138885b0fea) (w 0x158622f8e1484e3 0x178c545828d17ad 0x27a603f83fa92eb 0x18ba50ec2db1bd9)) (q (w 0x1a0c5b54a2185b2 0x204440c87f4946b 0x291633a8c70946f 0xda252ac31b0201) (w 0x1a2426f43698d0a 0x1d43714a7f82ae 0xc42c4a9580fe 0x6ea557c4e31533)))) (q (q (q (w 0x13bc66f4ab982ae 0x2b662f883c49583 0x2ecc2f4860f1c4d 0x204c30489008c1f) (w 0x15dc2bd82950c1e 0xb3c55789648c1f 0x305a4b2c27110ce 0x150426e4adf97a2)) (q (w 0x1b441f54ae58a7e 0x148c4ca84d687d7 0x19bc1a584de932b 0x13541e585968697) (w 0x205a583c49d0c96 0x99c4324b0998aa 0x28461dc8a1096a3 0x34521b4c5b106d1))) (q (q (w 0x14b423585510a1a 0x177c30f88551766 0x7b409b8bb896ab 0x1c84380885307ba) (w 0x1bac3708a7f0ed2 0x13c1e587f50dda 0xfec1fa802d0a46 0x127425184bb0aa2)) (q (w 0xddc28884210c9e 0x15dc14a8b5507fa 0xb3c25e885518f6 0x2ea436143778302) (w 0xf741fa854907fb 0x1d943cf8113000e 0x1cdc3b787470dfa 0x1afc22483f4800f))))) (q (q (q (q (w 0xfda089c52d08d6 0x1d94000802507ba 0x37ec089876f000e 0x192c2b38a1112f2) (w 0x27740c083770c8a 0xb3c25e886110aa 0x2382003c85d0c3e 0x57c0034377811a)) (q (w 0x216c13489648dfb 0x5b2134c61f0dfa 0xfec37ec0530a9e 0x44c3dd807507ee) (w 0x32242bb810d0c8a 0x604430885516aa 0x14444ee87d710ba 0xfec2a486be91c3))) (q (q (w 0x1eec3cf80750c22 0x43432281130e8e 0x21546448ac30aee 0x277442e818110c2) (w 0x13c1ee46118a22 0x15424b2c3f507f6 0x370a5aac52d08d6 0x1f425afc56b0b6a)) (q (w 0x31ec0138b6b8226 0x2cb421386470c96 0x218464489bd1bf6 0x12d25b7c9dd10ba) (w 0x24925bbc10d0fa2 0x25d43028479122a 0x12d2302c6010ace 0x6a42868b551362)))) (q (q (q (w 0x1dec5a38b83015a 0x48c42981bf06fe 0x1374337849d04fe 0x5c4308cd509b2) (w 0x20446b9815f0092 0x135c03183e1001e 0x25d61f28ca480c7 0x3640df80a70ef5)) (q (w 0xc640a883569727 0xa4c2be4b9d8d12 0x6ae0d580d89753 0x24bc1158c7f07d1) (w 0x330a497cb0b071a 0x18146b74b0b8382 0x2194500847d1026 0x2d1c42f886110aa))) (q (q (w 0x27c64f88a248c0b 0x18725dcc4990879 0x16d41b54bd7859a 0x10d41e3436b8ad6) (w 0x5140bd403f807e 0x116c61e84da97db 0x42c013890e88b7 0xe243ab4c079462)) (q (w 0x8344a14757944a 0x1afa4a1c2490c56 0x29340db4b15962a 0x305e506816a949b) (w 0x8bc1a782cd06b5 0x3ec4c4435b8d0e 0x5441f340fb8cfa 0x262407a8aec9837))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c07d867106e2 0x3ee33e83110ad6 0xa2410081190669 0x7433e8311045e) (w 0x3d41ab422f81f6 0xdc6343822f0622 0x309e33e82010669 0x309c1448c1b06b5)) (q (w 0x221c2d3845d06e2 0x5c00e80fb045e 0x3ee188856b0d0e 0x8be10288df15d5) (w 0x29d441b435b8cfa 0xec21b8c1d303b2 0x754119822f845e 0x15ac34385a70b4a))) (q (q (w 0x75607d867d0622 0x1a1c1198a79110d 0x305222ec3110ad6 0x7242c0863106e6) (w 0xec42078797075e 0x19f42b5868708ba 0x15ac1ad81d501f6 0x31620eac3710622)) (q (w 0x843c9435b8cfa 0x1a1c1f285d886e7 0x10c5d8833488bb 0x1eaa021c67d075e) (w 0x1afc291881b0dbe 0xecc338869d0f1e 0x10c2c381db040a 0x1694589820d0bfe)))) (q (q (q (w 0xc4434385ab1a22 0x75422e80fb0cfa 0xc4411740438ad6 0x15ac22e80fb0cfa) (w 0x32ea021c1d50086 0x10c00981d312fa 0x20da021c67d0ad6 0x129c4ce40fb83b2)) (q (w 0x8be2308bd683ab 0xcd633e89f51575 0xd4c02185b101f6 0xd4e18886870466) (w 0x2bb22ecc14715cd 0x10c2d880fb066a 0x3d459183728c63 0xc4446083530c62))) (q (q (w 0x10e02185b10cfa 0x1fca07ac12106e5 0x46407a435382ae 0x18c600487de81eb) (w 0x26e236fc0091085 0x219a3c9c67d0402 0x2a644334837955e 0x10ec21a8c64910f)) (q (w 0x230618b8862886b 0x29d248fc6d3123d 0x25f62f683c51a6e 0x81419883150041) (w 0xd1a4cec32d0cfa 0x37ea4dcc3451a1e 0x1c8436e88b90946 0x27d603a807f0e36))))) (q (q (q (q (w 0x1d1c5c084a10971 0x12ea53cc7630ed2 0x147c2ad4a9996ee 0x2abc3fc8abc955f) (w 0x20444a28837181a 0x6240de47f98d16 0x7660ec875a928b 0x2a7a3adcb5d01f5)) (q (w 0x1b341ec4aaf8ce6 0x27464e880fa87b3 0x228a128c14b04a1 0x10cc68d41d383a6) (w 0x228e13d88e68867 0x23da473c6831675 0xe240c948f782ae 0x232625488c88327))) (q (q (w 0xb9a41bc953106d 0x173c2f541d983b2 0x17ae342895485cf 0x2ae20a3c14719e5) (w 0x50c5c44953871a 0x23ce1de88f292ab 0x13da49ac6d11269 0x2c3447144f78cf2)) (q (w 0x71634381c491c7 0x29ea40dc5231035 0x11642624a7b9626 0x18e60058638898b) (w 0x30fa4e2c23b1389 0x18fe31f85a7057a 0xdca28bc5171a7d 0x62c0c38ab9802a)))) (q (q (q (w 0x22bc110865095d7 0x5b40958b808443 0x11d44fc48af82de 0x1bb45c08e1c93f3) (w 0x2bb6457807f00ea 0x2c4e1af835d0689 0x3342591c11f0659 0x19e436885ed161e)) (q (w 0x2d7651688aa9677 0x2dde3bd80a7034d 0x8140fd86cf0c7d 0xf1425f856b0d0a) (w 0x32da25fc67d0b62 0x10b454b4b898b7a 0x12340bf442d8a76 0x2a5e0f08800891b))) (q (q (w 0x1232606c68910e5 0x14ec400448d890e 0x306e645869a982b 0x147c3698c150abd) (w 0x186a613c009113e 0xf840df8467059a 0x123461342cd82aa 0x1236004889f152e)) (q (w 0x305430dc009113d 0x22d24f0c6d313c2 0x320c1c783bd0986 0x230c52c82d30142) (w 0x177c217817f090a 0x147c41585591bae 0x138c3f2848d0f8a 0x200430d81e113c2)))))) (q (q (q (q (q (w 0x3054369851f0abe 0x251c144417f8c36 0x6a2246c66d062e 0x29e41ee45598a1a) (w 0xa14431832c928f 0x23fa4f0caa30746 0x1b5c40c48ff8b2a 0x14ac62b8a3294f3)) (q (w 0x25fc2ab43d387a6 0x128c4d8497f975e 0x28ce25d84b70942 0x1f424abc31112ad) (w 0xef425d8dfb084e 0x13b42b68998884f 0x57c2758c3110b2 0x1b644f044ed8476))) (q (q (w 0x143447949998cee 0x2b6c37b49e183b6 0x2b4436986a30fde 0x30c442c851f09da) (w 0x21642b680cb1136 0x2e0460e44ed9862 0x34243838d708def 0x193c25084a3080a)) (q (w 0x109c32381128e0f 0x40c64487ef9bf6 0x1b403b814b02e6 0x39241e08b2d0fae) (w 0xec42d847d077a 0x2a5e167856d10c2 0x2614081850d1671 0xef430f856d1912)))) (q (q (q (w 0x1fba568cc4f0da6 0xbca3f7c3bd10c2 0x8fc42f857b0d0a 0xd1a179c20d042a) (w 0xef42bd864d1416 0x35c2ed89fa9673 0x11243b787d10eca 0x2ce412185711b3a)) (q (w 0x21842f085e30fde 0xf040c084bd10aa 0xf2c17980771736 0x216c596847d07ea) (w 0x2a5c42983bd15a2 0x187c2b685cb059e 0x93206bc23b04e2 0x216c06b89851586))) (q (q (w 0x12f442a886115a2 0x2e2206bc3bd059e 0x35c43242438cea 0xf06576840485e7) (w 0x2442c89310fe9 0x196c56c45db8456 0x1fd40ab827f101e 0xf2c04483f7076e)) (q (w 0x16c441d88110e8a 0x13bc536474590ba 0x29d44be8bb119ca 0x163413886790e0a) (w 0x15ac2d8845d0c3e 0x57c3a285a310ba 0xb644ca8b148b47 0x18a41e583b905ae))))) (q (q (q (q (w 0x11f44f78b2d1b3a 0x57c430885b09de 0xec3a2c08904e2 0x21642ff85a310ca) (w 0x168e2ed883b0012 0x1544446872316b1 0xefc2d78995041a 0x27bc59686070796)) (q (w 0x216c277874508fa 0x215443088650076 0x20ec044856b0d0e 0x2442c885d0b46) (w 0x1d160af82710bb6 0x83412381db14e9 0x2243a285b10b4e 0x1a1c42e856b0b46))) (q (q (w 0x25e22d1c5db1076 0x1d946b083dd0dfa 0x6043b5876f0f36 0x216a37ec4210882) (w 0x276c37e87458076 0x35c4ee8ad50112 0x176c41d85a30ada 0x163442a88610012)) (q (w 0xf7c29c8d208b47 0x217413482f28bb7 0x27143fc87b684d3 0x9c443382cf10ca) (w 0x292c1348ce50cf2 0x1a1c167814b0bb6 0x9a642d85a30fae 0x1d8c106871d03e1)))) (q (q (q (w 0x1dc1e583dd0b5e 0x163459683f50102 0x25543fa41f188fa 0x20444ee858b0f6e) (w 0xbce2d182690fae 0x14342edc67918a1 0x207a37ec75f0aa2 0xd440df823312aa)) (q (w 0x148c3fa838d1b5e 0x20440a588e904ee 0x219238ec5a30fae 0x1c7437e847d1526) (w 0xbcc443814b11d2 0x9a42d187d71022 0x4c4246426984e2 0x357c40885b9000e))) (q (q (w 0x1f5c167814b19e2 0x4c6134883b0b46 0xf2c0e2822f09bd 0x125423e885d130e) (w 0x2524336813110ca 0xb3c0a58cf106a2 0x168c3eb82710d0e 0x4c6134883b0456)) (q (w 0x1f7404b80c102f1 0x52c3b988e307ca 0x20ec11587550d0e 0x4c442d883704d2) (w 0x9c444385a30fae 0x4c632d86b28183 0x3672006c6d10019 0x219450081799436))))))) (q (q (q (q (q (q (w 0x20444a98189001a 0x8be06087f5071a 0x148c5728a2b16a1 0x8be3fa82cf045e) (w 0x8da134cdaf09dd 0x2bc426f8061125e 0x6fc3448daf06a2 0x150a179c157071a)) (q (w 0xbcc3eb84ef00c6 0x151c0608271037e 0x18e0ab8689071a 0x2b942a8847d16a1) (w 0xb3c3fa80630a46 0x1256060896c891b 0x125442c81570b99 0x152c060885f0fea))) (q (q (w 0x2b92060c22f091a 0x2194167806304ce 0x2e12031c7f50182 0xee472440c185a6) (w 0x123650d862c845f 0x28da031c0630e89 0x11d411744958da2 0xf741df84d2845f)) (q (w 0x70c4f780891c92 0x1c7c3b287110c02 0x21845fb87371ade 0xc06b885310aa) (w 0x11f42a8852716aa 0x134e138886700c6 0x1f5c081806d1065 0xee411784bb165a)))) (q (q (q (w 0x1f5a269c7f509a6 0x2e141508207188a 0x177c14a83b70b12 0xa2c16c8a2103e2) (w 0x181c342856b124a 0x2e3c42f85ff0c12 0x143c2a58b69139a 0x2714269850d0a22)) (q (w 0x214c42a88610cf2 0x35c42e8003110e 0x11f4138886700c6 0x216c41d849510ca) (w 0xa863278bdc83e3 0x1b8c10980771119 0x18c42988550e3e 0x150e1dc858a89a7))) (q (q (w 0x41df83dd13b1 0xa84110830d09a6 0x2bb430086bd0d6e 0x1c0c3b28b591ade) (w 0x27e42ab89b70a5a 0x11f40f88a2b06fa 0x35c429885510c2 0x216c24a88650006)) (q (w 0x9c443380631076 0x16945cc85808003 0x17fc50086850ad6 0x1b043238a1081af) (w 0x19e406b8d6f03e3 0x11f45a388550ada 0x59c38343dd90ca 0x17844bc85e3165a))))) (q (q (q (q (w 0x218442e89dd137a 0x12f4031885310aa 0x219423e855716aa 0x28040f8860489a7) (w 0x214c26983dd0b6a 0x216c5aa800100c6 0xcec4bf41f18bbe 0x23cc4bc82950c9e)) (q (w 0x215442e8007137a 0xcee30f806310a6 0x17fc36882fd0c79 0x187c00086470d82) (w 0x2d1c0f8833b0ada 0x179a269c85b16aa 0x134c50887370f2a 0x7c430f833b0ada))) (q (q (w 0x2d1c5aa885510c2 0x2f444d841f190b6 0xc344d8433b81ce 0xcec1a483450436) (w 0x19e438285810aca 0x217439583b70b7e 0x21844bc84b7096a 0x187c000806310a6)) (q (w 0x11d401287d08677 0x217a1a4c3f507ee 0x8341e5859515ba 0x28cc5d7834910ba) (w 0xd1436080511362 0x193c32384a30686 0x2d1c5aa88610676 0x7c4031885310b6)))) (q (q (q (w 0xd0c18181d48677 0x17dc1ef820d09ba 0x19e41ee85a50b4e 0x2174342856b0b6a) (w 0x18a45d785ff1402 0x7c419d886508fa 0x2d54000806310a6 0x32416e41f190b6)) (q (w 0x1cc41dc873f165a 0x18a4148890105ce 0x154429386bd1b3a 0xcee5aa847d0aae) (w 0x204443286d10df5 0x2154430833b0002 0xe0c1c080010476 0x216c03188530fea))) (q (q (w 0x99447041f183e2 0x17b4003815f0c22 0x143468a861f0bbe 0x1bda003c85b03e2) (w 0x308c3f786450226 0x93411d89f500fe 0x13c4308855097a 0x219423e8987165a)) (q (w 0x216c00081f1000e 0x216c6718b6e849b 0x1f5c3fa8265828a 0x2cb4036804f049a) (w 0x17144ee89870b1a 0x219423e827110ba 0xb9a138c85b000e 0x245431483830522)))))) (q (q (q (q (q (w 0xcee50086050c5a 0x1444138856d0b6a 0x18c429800103e2 0x216c003886508fa) (w 0x214c2c6833a84e3 0xcee432847d00c6 0xb9c06b82911b39 0x15b4432847d0bbe)) (q (w 0x214c1c183810cf2 0xf7c26e434980c6 0x17fc06b85a50bee 0x1fd40f083490c52) (w 0x1a1433c886508fa 0x15b419d885f0ad6 0x2dec0e981a481af 0x13741db81d50322))) (q (q (w 0xf2c1ef89e707ea 0x17dc2ff85a50b4e 0x35c40983dd1ade 0x1a145af856b06d6) (w 0x15b433c833b10be 0x1434287851110aa 0x219423e800103e2 0x35e138885b000e)) (q (w 0x1814409858d163d 0x18c429885510c2 0x133c12641d390ca 0xe041c182650fae) (w 0x1fd4036804f03a6 0x21744ee8987165a 0x1c432847d01ae 0x12f40f885110a1e)))) (q (q (q (w 0x18c429885510c2 0x33c000400790b6 0xf2c2004001800e 0x2a0a003c9871bf6) (w 0x33e51980638256 0x18a43168291144d 0x11a427c862e81af 0x177c3fa853b0abe)) (q (w 0xb3c28f86d31bae 0x624a88650002 0xe720e9c7d10971 0xa1417541f18d9a) (w 0xe8c17e867b07d6 0x15ac2d8835a849b 0xc2c1c0836c84cb 0x5043d342718d42))) (q (q (w 0xa2428487908283 0x209c0db8189030e 0x2f02167c0a70282 0x2f02175c5370a7a) (w 0x382185c5410a7e 0x1e4402c8065098a 0xe64069875680cb 0xe4429188d9024a)) (q (w 0xc2c44e80a7104e 0x22745e488710152 0x34e29180a90616 0xb3c0c3808d0f21) (w 0x2a418582eb036e 0x28c06987e30282 0x141c08a8a54859f 0x6cc5e082890f22))))) (q (q (q (q (w 0x209c05c80b70166 0x1f8c0a080a9014e 0xb3a069c0a301a6 0x29c41380d30ef6) (w 0x28940328bc081a7 0x25140df818b030e 0x34c05180a9037a 0x19641380a70ef6)) (q (w 0x1e44353831b158d 0x2dc0598bc10512 0x209c3bd80650172 0x19605180a9014e) (w 0x209c5e0851916ed 0xa9a069c0b9030e 0x289421b88711c36 0x1dec1c48b77071a))) (q (q (w 0x5060008065104e 0x45408c87e301a6 0x61c03281a1030e 0x6f6004889c81a7) (w 0x1f8c0a081b90616 0x34c0d081150232 0x19407e818700ca 0x236c6398d0881a7)) (q (w 0x2e42908bc08283 0x69c0dd81b70a06 0x1940c380d301fa 0x3f609181a881a7) (w 0x209c04689f1147d 0x14842a080b300ca 0x3f429d830b0c3e 0x2274185852100ca)))) (q (q (q (w 0x34c3c8831f0012 0x123c2f9843c81a7 0x14841e480d31176 0x194004889d0616) (w 0xbd43bd894481a7 0x25d41b940fd944a 0xbae46b8a64859f 0x1a543668a610ee9)) (q (w 0xcc408b83728677 0xd6e47388068693 0xdae4588d271149 0x201a1adc12506b5) (w 0x20c5dd436d91ee 0x173c148870919da 0x37bc6488b4b048e 0x4b21c4c21503ca))) (q (q (w 0x2fda096c65b0caa 0x58c12343dd81da 0x49c0958283121e 0x8544c08b4d0702) (w 0x86448182ba8803 0x8661c189130c1a 0xaea21bcc0701d9 0xac461742bb9722)) (q (w 0x10f61a383451626 0x23ac1a382b1173d 0x118c0db4495860a 0x5441b944638376) (w 0x43c4e444c582b2 0x134e41a8000899f 0x16c42f683eb0c85 0x7fc59144dd8da2)))))))) (q (q (q (q (q (q (w 0x141e00487fa89f3 0x226a284cb1b0c81 0xc44e45378012 0x168e3988a228a7b) (w 0x34322e7c61d187d 0x19c0df460592fa 0x181633a86048c23 0x18f619381051b61)) (q (w 0x2912321c4e51aa5 0x138455046958d9a 0x2d2448246a78d96 0x1b2e43889df0dde) (w 0x256c493833d10dd 0x1a54438883d0ce6 0x21b219ec8790992 0xcf43ec800907b2))) (q (q (w 0x1bbe0aa8974867b 0x2b9c01046fd8f46 0xc4408f811704a2 0x1c1e01d833c8e0b) (w 0x1b7c44e8c310c61 0x3ec47688068e3b 0xdcc0a98ae68e57 0xc4433b87bd1256)) (q (w 0xd2408f89888e8b 0x1fac33b83110bb2 0x213c06588b08693 0xd6c1b543498692) (w 0xd261a484bd0622 0xb3a1adc1e511e5 0xc6441742cf898a 0x1faa1b5c4c5059e)))) (q (q (q (w 0x244528c3107b2 0xcf438383490002 0x132442786951176 0x155413c83f88693) (w 0x1b3461c42798112 0x176619e84c90fe6 0x19fc46489a51739 0x8411989488eab)) (q (w 0x1d545558233859e 0xcf41a484e50296 0x8cc254836a859f 0x19a4582839a8467) (w 0x19cc3668a35071a 0xb3c3e781570982 0x26ec4d142cf867a 0x15040e4868f1862))) (q (q (w 0xd444d2834b0a46 0x28d41c680010cda 0x3d21b5c67f16fe 0x19dc188833115ce) (w 0x17641678c310002 0xd241b587ff067a 0xcf42ec8695059e 0x32c000436b925a)) (q (w 0x1ef461880008eab 0xb3c19e836b098a 0xdac0ab87ff0bb2 0x82167c33d0d2a) (w 0x5f4626813d0126 0x220c3df413d82ee 0x1b341d1897305a6 0xb3c07d81e50012))))) (q (q (q (q (w 0xb3c34a81bd067a 0x6f616784c90dbe 0x1ef41988c8118d9 0xdae18886770cfe) (w 0xcc438284ed0fbd 0x2444e83110cee 0xb3c0de800106d6 0xd2419e84c90d2a)) (q (w 0xb3e3a287fc837b 0x8ca1b5cc311151 0x13940a586431556 0x2444d8c310fc2) (w 0x442288a90ce6 0x1a541a4833d059e 0x6f62648707037a 0x1ffc119cc310fe5))) (q (q (w 0xcf666d8000859f 0x126a0dec9710379 0x336a1a4c61307be 0x139633f849b8b6e) (w 0x187460484070a5d 0x18e2297c56b14fa 0x1b845ff45d980a2 0xd142ec83428c87)) (q (w 0xc6c37f45d9860a 0x5143fe46ff8d4a 0x1b5c40c87fc8e0b 0x14342eb47079046) (w 0x1d160a28b7c8baf 0x1efa3b9cb310001 0x2c5c22880011816 0x148450486690d4a)))) (q (q (q (w 0x20841d182d30eee 0x25c436f8a45113a 0x132433986cd0012 0x20643fd477587b2) (w 0x202a3cdc8a50dae 0x2c9c00047a78d9a 0x15b426487d50f4e 0x1f523d3c7750d9a)) (q (w 0x23dbc50d06b6 0x14343db87bd980a 0x1e9e3ba84c90f4e 0xce433f86190a5d) (w 0x368c297c5b3037a 0x132433f86cd133e 0x1e9c3f18c6f0b66 0x16cc34b47b78eea))) (q (q (w 0x1a8c00a824e8d2f 0x13dc29786af0bee 0x15ac33a84c90d9a 0x1f8c34b8c6f0b66) (w 0x13de3db87750f4e 0x39454889a5098d 0x16dc33f867314f6 0x1dd427b87d30dae)) (q (w 0x25f41ad87e281cb 0x4072850d0ce6 0x19fc27b85b719b6 0x3963ba84c90faa) (w 0x227bca531061 0x3434292411d823a 0x2ae2292c6751a16 0x13b444e46978036)))))) (q (q (q (q (q (w 0x1a5e00f869689db 0x1dd65fb88050edd 0x23d3c69f0d35 0x433f849b0676) (w 0x16cc2b584f68677 0x19fc366899e8937 0x2ad43e044f78002 0x1a3c422828508a2)) (q (w 0x15b407d86770b76 0x1394458833b077a 0x24322ddc4f70002 0x19dc2c685bb0d9a) (w 0x218c47845bb8002 0x2a8c1d1828506fe 0x3940de889d025e 0x291433b834d14d6))) (q (q (w 0x40c4cc47b78db2 0xd3407281bd191a 0x16ec36c8a450cee 0x320c3da47d78002) (w 0x1f5c427828508a2 0x19dc1a687b7077a 0x1b6452284e501f6 0xa1607280010b76)) (q (w 0x291414284ed1085 0x16ec36c8a6b069a 0xa16000867701ca 0xa1407286950195) (w 0x241c1d140cb8002 0xcec27b868f0fe6 0x32c00084e501f6 0x3940af8e070992)))) (q (q (q (w 0x32e14285470676 0x2f54142cb811c69 0x154219dc8851756 0x132438e434d8a5a) (w 0x32c072815f0012 0x15ac6ee8c6488a3 0x1a5422844e58b66 0x17e44f38a6889ef)) (q (w 0x2534272824f0996 0x15ac27b86730816 0x4407f866f0b66 0xce4065831f063a) (w 0x10d40d1440b837a 0xc7407c840b0d2e 0x32c18f833901fe 0x132429240f9837a))) (q (q (w 0x3e40ea86970bee 0x31bc065831f0cfe 0x13dc2d9856b0ce6 0x1464290869681f3) (w 0x3e630280f90347 0x6f419c867f0b9d 0xc7614085b30ad6 0x72426581a30a15)) (q (w 0x19cc33f84a706ea 0x3e435285b30ad6 0x1bfa1bac4f70c0a 0x31940fe83af0952) (w 0xdd434b85f70936 0x19cc07c831d16be 0x3e6302837109ee 0x29742d284c90a5d))))) (q (q (w 0x19fc072815f09c2 0xc7c30285b30ad6 0x3e627b80f90196 0xc2c4e380c309bd) (w 0x29741a48613048a 0x1ffc13381e11782 0x57c0de83390cfe 0x3e427b84e101ca)) (w 0x30e26486c90b6e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,991319),(2,7181353014),(3,74357129229024811320737812),(4,87),(5,548888),(6,132503903355042),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,80273342496881),(28,1787965339506745350),(29,1843383),(31,1613965),(33,127008962437301),(35,140754267570395),(37,32039928772019790211653652),(47,90713400713236),(49,30238247649287),(50,1026908135946821732),(57,73752924623212613851259028),(61,1026941673467609241),(62,981897982156128310),(80,15101051056),(96,97309530816537),(97,1121528813870325860),(101,16711999540),(103,3911124117676787703828),(105,68916999682042801622384693),(106,16577372313),(107,279807698249605407915045617680),(110,515036255277526834930159779856),(114,16711999512),(116,6174761028),(117,1918569481602930360324),(118,14647012062339038109700),(122,131953543258246),(124,136904701681881),(125,1966243),(126,8191151594932198842510),(127,100067639189659),(131,9003042556542897758381),(137,67076719501380),(142,10268876852),(148,1026944422246678676),(150,9445836480151899357343),(152,137454792966323),(153,97309530816520),(154,75566313325592617407496351),(158,7969817682696907923569),(160,2292174756914044807241926277783596),(163,972895729294188679),(174,7895918115861831000198),(176,74357793388417197140197542),(188,104461188841569),(191,15436882022),(192,6510305348),(199,574473397422916649530787659940),(201,102816283877523),(206,10939588632),(209,16107937998),(213,53198602825800088426741896),(222,16711999542),(226,614090803816416130059610931383),(228,74357793388417197140459718),(229,218259904036963),(230,140749702610960),(231,6862963503626974257287),(232,216060880781411),(233,32039412254174128237494276),(234,9076897086833690337458),(235,10938949653),(236,1153054011127619753),(240,14698602655),(243,16175128805),(246,10773132750418941878276),(247,10773348923201055662084),(248,2039998),(259,810742502202318980),(260,1026915284316102788),(261,1026919682631049348),(268,56628540227631),(270,727941992360327176379422801926),(271,10847144907794660253702),(272,2474706541639984282934696663859250),(279,53331481665561),(280,9076838540037728886919),(281,756691605595267097),(282,819750800968704134),(283,1035923583082487942),(284,1035927981732978822),(289,1121528813736173783),(294,140753663074466),(295,70126147164359929160335492),(296,824242854582845526),(297,140752589668560),(299,59847953106111429574983815),(300,8191250689517163823239),(306,1085494519158710445),(307,1974477),(308,74961665934851361511817399),(309,876638),(311,14647012061239526465542),(312,32989308706842),(313,2150098843603716459575852614696964),(314,1806001728584532012),(316,4990007617582793082260203461935129),(318,6308732987),(319,968374537145335967),(321,2150098843603716500108249126813702),(322,1012754940458255750116103208964),(323,74357129229057799958372487),(324,102266259734690),(332,125906229543065),(336,10256777060184358314008),(338,7895895594564756512854),(345,1085495068914892964),(347,428359293447726618612752400430),(349,4058562949632722518030),(351,1044962114592628775),(354,74357461301979076927676551),(356,16845807764),(357,67102983763327300746215558),(358,4868347824397788202099940827185287),(359,1026913084620840985),(362,119861130412236),(368,136354274590840),(371,4021840609816753848364),(372,9445831965007399895185),(373,62129319952454),(374,8892267488468435869836),(377,8486502191233452204185),(384,1035947775090065607),(391,122105677245192745599516722),(400,9003056068993060732965),(406,12148048020),(410,1031429330310701218),(411,140749636386964),(413,15091224611585800798233),(414,1121531563320606772),(421,74357129229051205103542439),(422,53332488618063),(423,8781695141208258961583),(424,104465886920854),(425,968374536474124328),(428,29139205824534),(429,55531511652393),(436,1085494519158989007),(437,8412724156708201766937),(438,1080982120351285360),(439,137451504312479),(441,131951194325124),(443,7674561691126296838279),(444,132506252140706),(446,6510305312),(451,137451504328858),(452,33853723433382603550695449),(456,860288145685758111),(457,51132794249236),(458,508960088904769553),(464,15101255833),(466,80273342496835),(467,123314603001751481291939888),(468,16442654820),(470,88255274428409790911946756),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,62129185644621),(480,262470492037476332792990400537),(482,9003096605238333579460),(483,13691822212),(484,15302434948),(486,508960090381033489),(489,100612226949207),(490,127558718234793),(492,16711868569),(493,901254504443870099548657999913),(494,2150175607069490846926199471661060),(497,9445813959957289730238),(499,117661570228358),(500,126457663250566),(501,132506520527010),(503,932341889620869256),(510,13503566162689428013134),(512,32040334546334672830668825),(513,7181492294),(514,15053020595190753755202),(516,923326993851793540),(518,16107004001),(519,932334193106534532),(521,508950742452011053),(522,986377388634980484),(523,184661330094096391),(524,67103315912816914985115793),(528,6778658893),(529,10773348932546904498180),(531,32947139749148716095815684),(532,136905372770487),(534,9445746394417134674079),(537,16711590036),(539,119988322814696793961603095),(540,15100977321),(542,3910984493443620053014),(546,56631426146372),(549,1044962120431427623),(551,140754267373749),(552,136904701673686),(554,77380144857966263838302384),(557,74357424381469331744276617),(558,8560329705974398378119),(561,932349587141902486),(562,609136323133350497794323972231),(567,1157525167309324342),(568,436900846203306001),(572,508967237811183693),(573,53331481591825),(578,1085491220154384591),(580,9003074078440278032546),(582,104461188841552),(584,9445818456959444811921),(586,17614360195764928077464281604348329988),(588,131956429430928),(591,13429734144349257105428),(594,30831076779902308186267652),(597,86871217586308),(607,596759038729724023150615118005),(608,1040432130780553366),(609,1153047413453602978),(610,1080982120351064196),(611,74357830281905344559308966),(612,16711999657),(614,9076784491345179041942),(615,50581091942425),(617,77380476912842898412945460),(619,999917878962077846),(622,1085494519158931618),(627,436871705521209361),(630,1026938368556343321),(634,807167736395659412763515887655),(635,16711999702),(636,99517413400709),(637,441397847553171506),(639,30830818381368988665061396),(642,995397782834733202),(643,1753246),(644,77380144848943668265959486),(651,1085491220154376400),(660,9445746394417134690449),(664,68917036291753589344641032),(667,15034138720),(670,125358687854692),(673,53331481665553),(674,9076622338665963864214),(684,9933258845),(686,30238717452295),(688,15436669071),(689,1130522268155822230),(692,140753663467707),(695,9999892548),(697,454917993693224980),(706,1062977070777794724),(709,53330877685777),(713,126457864577158),(719,8117351107838478549137),(721,3910993502292410744876),(724,508960088904769543),(726,1153047413789147298),(737,16376406178),(742,824241202765029470),(747,68917036616036405035302936),(748,3173119234095066578965),(749,137454323204269),(750,1099008066215329886),(754,9445800442560935329997),(755,1639371844329701452),(756,1639371844329504812),(757,69823657410009289765150852),(766,1080994217999302828),(769,120956547899525),(775,151102985232606863449344830394791119798330),(776,8191250689517163757703),(781,15436791910),(782,131957436039342),(785,17614339990118185811017837992636375046),(787,123615100273534084885659652),(792,14362542104),(796,25994192765706785414881286),(797,414368553207504933),(798,2028404386586195586886435954958342),(799,40878649520431437027892218338399928488),(801,252565762797351157964002607108),(838,10773132750418941878293),(840,26391030841351),(842,16711999717),(843,131956026753228),(844,5192853998656006538015836929687684),(845,262472306053458114634320543810),(851,136904298946775),(853,609134207144267341509550129302),(856,17181802716),(858,32988906012697),(867,16711950551),(869,8412535051709984899126),(871,14027366532),(878,1751936540138848260),(879,14362673192),(880,1769950938648330244),(881,1787965337157812228),(882,616566985794377865346520776836),(883,1751958533056086060),(884,3285263),(885,1823994134176776196),(886,1842008532686258180),(887,8523368657784919023751),(888,56630687752217),(890,1335348),(891,252565762797351157964472492038),(892,1153058409308528856),(893,140748831080607),(894,4685771473528018408750400775684150),(897,3252503),(898,1008924524299870304),(899,136905372729440),(900,30240126918697),(903,14315123785353289572356),(905,105007051874326),(907,3318049),(908,3350817),(911,3252517),(913,3350821),(914,3186983),(916,3252519),(917,8855477610603995144304),(919,3350823),(920,1769972931565568044),(921,88859811120683203371794438),(922,1783483730447679532),(923,14352044320389790793794),(924,1819512527466643500),(925,1842030525603495980),(928,3285297),(930,7969961827575153287321),(931,14499618272979467206722),(932,32040076413534073967444034),(935,17181802589),(937,3350845),(938,8412152194057900466201),(939,6530877072654057218190),(940,62129789599807),(941,15369535651),(942,3350847),(943,138000991436894),(944,3187015),(946,3252551),(947,125351842578486),(949,14942340130748496445506),(950,137454054768821),(951,14610298737421724516418),(952,534836343844368509610429292553),(953,55531511775284),(954,980482667179571933267695779902),(955,140753864720546),(957,105014904504479),(958,3318109),(962,34156065546253598169112642),(963,32946918338680239438708780),(965,1153042463033950356),(966,80273342496875),(967,756685010740740136),(968,1026900988382969956),(969,1031448572636602541),(971,963850593599782998),(973,1121513965831979094),(976,1107986125593870486),(977,819735405523927094),(978,18777576767988830499785230709481226286),(979,304565289740626086699383488578),(980,1035908187637710950),(981,684627416702812184),(982,1008886589873487968),(985,140749636509869),(989,2150158270771006118223683948429316),(990,6778748980),(995,609136020532996765649718132870),(996,1974441),(1000,3911083585281550499844),(1005,1153053456673406992),(1012,6375989316),(1016,122603130593312),(1033,62128917176382),(1035,1040435979809554582),(1036,140753662918815),(1037,609131485068645592466734481503),(1038,5030646720749089049756153724919879),(1039,571993285661066193087746924678),(1042,62128917159968),(1044,1130530513351917630),(1046,131957302001805),(1049,968361341327933576),(1056,454900949786730532),(1062,876645),(1067,454900949786730537),(1076,140749770719407),(1077,2150098844208105591415721020260358),(1083,22542538678277),(1087,1117012568181407864),(1090,67),(1092,15435964483),(1093,29139809804310),(1094,88255274414892394825711620),(1095,32989040254996),(1096,436871705521192977),(1098,2292164849161604518157858751168516),(1100,29140346839060),(1105,779206857906569349),(1111,15089733920108537126920),(1116,1823994134646661126),(1120,860288146155643045),(1126,140748361293969),(1128,62129319977047),(1129,30240126869509),(1130,1107989974220185750),(1134,32989040255001),(1135,9003056068993060470933),(1138,67077793439806),(1140,1040432130780577942),(1141,34088551882774),(1142,8523409190178344132761),(1143,84122774044758),(1145,6778748964),(1146,1085495068914892996),(1147,118209782366367),(1148,463926290647785513),(1149,1112516666678747300),(1150,9076811512392851906713),(1151,3800452665382661316630),(1152,279807395833728110513388732462),(1156,25994340200031293565616132),(1157,99516071198856),(1159,30240126828564),(1160,30240126607365),(1161,30239925592079),(1162,7382458423),(1163,120960037789850),(1164,137455329837165),(1165,477415099498610732),(1166,140753663467740),(1167,123707206156447),(1168,17181802675),(1169,62129319575569),(1170,262470492037476332793191841836),(1172,1153058958929576095),(1177,55528894136325),(1178,1099010814995054754),(1179,62129319952446),(1180,1482899),(1181,999917878962077875),(1182,62129655570512),(1183,1121530463137759401),(1184,17181671533),(1185,4990047236500343860770863308939272),(1187,17614339962878971401151470885121761286),(1188,116010759012502),(1189,6308741171),(1191,1013432526134640680),(1192,37387422310420),(1194,8523220009856735060113),(1195,968374537346662550),(1196,77380144848943670346965168),(1197,14362787894),(1198,548917),(1199,1433767),(1200,118757524570245),(1201,6493952053811352813704),(1202,12027736550504988786756),(1203,74357940935341591244529842),(1204,120956950618259),(1205,50581561843732),(1207,83572547723273),(1209,140749770604689),(1211,32989040255012),(1212,6778749010),(1213,7932901679850289528979),(1214,1099010815733571805),(1216,34088551882790),(1217,454917442998018089),(1218,59380406648900),(1219,6778650694),(1220,134152700993684),(1221,105015642619928),(1222,968374535400382488),(1223,968378385771700374),(1224,1085491220020125903),(1225,454892702644117542),(1227,12282404997),(1229,62128917299292),(1230,1031423830403367025),(1232,486444289657053225),(1233,140752789995536),(1235,454893802491289620),(1236,9445588749185166074001),(1237,1152977035447410729),(1238,1153049613081215141),(1239,62128917282848),(1240,3911115110478472429574),(1241,436896997308817433),(1242,43985163067417),(1244,88859811125191751070040070),(1245,508960090515251217),(1246,6778748948),(1247,1026920776773058580),(1248,55531511652377),(1249,9445854489604888641688),(1250,74962403908204791326908433),(1251,17181302951),(1252,50581091942420),(1253,6862963503626974273679),(1254,6308716599),(1255,125357144858724),(1256,15570641059),(1257,6778568712),(1258,67102135271651103913197713),(1259,74357719601440902302277839),(1261,38487470710809),(1263,125356539945014),(1264,14832410725),(1265,9999974468),(1266,134152700993700),(1268,43985028718597),(1269,67077793488945),(1270,62128917102600),(1271,508960088904769561),(1272,8117364618637360636044),(1273,30240126828569),(1274,1319610220586147849),(1275,62128917102660),(1276,6510190624),(1278,454917444675936324),(1279,37386952409108),(1281,29140413874201),(1282,1062946280693858449),(1283,67404108413587084887031944),(1285,1918569482702643314692),(1286,92368640614409),(1287,508967235126427693),(1288,6510231629),(1289,17181843601),(1290,12282364063),(1291,999919526551478422),(1292,22542136057876),(1294,508929300431577105),(1295,123706400850079),(1298,102266460979345),(1300,30240126844950),(1301,62128917299232),(1302,463918594066292761),(1303,22542136057878),(1304,238708374114467845),(1305,477432143270805510),(1308,936845491127328910),(1309,963862685744357416),(1310,7748434239112925577363),(1311,72543814246061062355009672),(1312,936832844864536709),(1313,1126034062630944973),(1315,9194569798),(1316,84122707066889),(1318,62266690225089971408257168),(1319,999886538518192270),(1320,238718270792957957),(1322,7748474768760792842387),(1323,125356876406952),(1324,62129655119889),(1325,26391030841369),(1327,124807321936022),(1329,454896551270432809),(1330,67077793439838),(1331,75566055071195379099197599),(1333,136904298913973),(1335,6778290196),(1336,14765211781),(1337,9445723857174792601762),(1338,132506655170724),(1339,140752521527350),(1340,136905372221599),(1343,8191322758108935544991),(1344,32946918338680238968946732),(1346,495452588557656105),(1347,4888607949871806898032869779841159),(1348,16106971203),(1349,62129655570480),(1350,8043708269821393158276),(1351,50583038468167),(1352,17181728988),(1353,16174735522),(1354,1787965337627672585),(1356,32039928772019792627572742),(1357,9445818456959042117839),(1358,1153054010859258061),(1359,16644751480),(1360,1153045214363582679),(1362,8523251546599468048471),(1363,463926291520200745),(1364,4501460462632102674469),(1365,118757524684933),(1366,1121531562515169449),(1367,16443424888),(1368,12148048025),(1369,62126970511368),(1370,62126970707985),(1371,104466088214673),(1373,105015642783906),(1374,1013429776952729733),(1375,1008885488952279121),(1376,614092616688596180594318311574),(1377,7248601189),(1378,614083549412826601206813065336),(1380,12147826821),(1381,29139474219027),(1382,140753864720603),(1383,53330877554705),(1385,9076843046387410083975),(1387,15235195044),(1389,140752589619405),(1390,8892371100950437871782),(1391,463924641380319239),(1392,6778806292),(1393,2097215),(1396,140749770522648),(1397,8855365009064680710278),(1398,1842008535169499161),(1399,96768567296159),(1400,999899734335545494),(1401,12752101545),(1402,981897982156013608),(1403,9076766458802244731033),(1404,1098999262740324446),(1405,792725353370058887),(1406,55528894308372),(1407,134702926618783),(1408,1121500773102297223),(1409,1080947483116970008),(1411,74357129233564145680179283),(1412,1040435979809374353),(1413,53327991848977),(1414,135252212474006),(1415,9261364533069014925476),(1416,125355601207437),(1419,134152566751385),(1420,1044961022799618212),(1422,131956495745078),(1424,860283745827127432),(1425,99516809420933),(1426,8191286718314182787217),(1428,16175112412),(1429,62127776047141),(1430,62128917086216),(1431,508960088770551833),(1433,134155519885474),(1434,1080994217999433876),(1435,9076766473646993752159),(1437,132506520682660),(1438,16711950499),(1439,55530035027973),(1440,17181311039),(1441,508963389520142377),(1442,25994340335139282386731012),(1443,6510305342),(1445,454896551404675113),(1446,463901001746030614),(1447,118209647992979),(1449,7584178256),(1450,6510313551),(1451,792728651904958600),(1452,15053020599040051101762),(1453,454892702778163205),(1454,69521499201579596099428377),(1456,98966650945557),(1457,12818792542),(1458,56631627382820),(1459,100616455315609),(1460,508963389050380329),(1461,302089409698894765603246096388),(1462,122603734704231),(1464,1116994974048518160),(1465,1153058409375604951),(1466,508963386433019926),(1467,8117427669032143896721),(1468,9445831973806110441636),(1471,118209782390943),(1472,1842008533156143110),(1473,34088551653395),(1474,26391030824985),(1475,9150589481488032718968),(1477,4169419068205819101221),(1478,1008905282778824725),(1481,549698576156233120434648891528),(1482,67076719501344),(1483,9150553421901131186296),(1485,55530706247705),(1486,118209782268051),(1488,8187682863),(1489,990910675546194053),(1490,140753663148177),(1491,6308634671),(1492,486444289657118765),(1493,247720521641435143),(1494,5030641768988784073043443722821649),(1495,7248584796),(1496,108312969494662),(1497,33853944744784538091667500),(1498,53331616104480),(1499,6778749019),(1500,594282553745472044725884289164),(1501,33853833920188962826453008),(1502,277330607363507519032045912080),(1503,1080962876816883733),(1504,1026940575633997924),(1505,548905),(1506,972895723387936791),(1507,936845489248256133),(1509,7181475908),(1510,549493036112388155),(1511,9076798001593970114583),(1512,56631425687559),(1513,7382483003),(1515,131957436039359),(1516,1026904284635504661),(1517,56631426277455),(1519,262470492037476332791513939984),(1520,12282405028),(1521,141299458900022),(1522,8892262985418564313228),(1523,55531578957860),(1524,1040457421158785193),(1525,8892371093253319286929),(1526,972895727683575944),(1527,1153058959936856237),(1528,17181663413),(1529,1008890439170834528),(1530,14942340134597927993410),(1531,14610298741271156064322),(1532,1080987069898653895),(1533,53332622442513),(1534,549915082318153215070005964219520893075506),(1536,125906363785385),(1537,609133602644441458769033109512),(1539,247727118711201797),(1542,1112515566226948150),(1543,136905708413097),(1544,120960037585041),(1545,6493970066010503446663),(1547,756683903913345044),(1548,141298519375912),(1549,262472306053440095837630251028),(1551,144296838723706290810476723457673614475268),(1552,38487470678021),(1553,88255311515560969450618884),(1554,55531511422981),(1557,9445759907412489609364),(1558,53332622385169),(1559,477415099498610725),(1560,55528894308377),(1562,1153058959735431388),(1563,60480052191239),(1564,17181368479),(1565,972895729294188692),(1568,130298906689604),(1569,477416199211565093),(1571,109408789782566),(1572,122602056810576),(1573,62129319985231),(1574,118757524668551),(1575,1843309),(1576,1126034062630944941),(1577,1126034062026612909),(1581,9003056068993060839629),(1582,508966138433347621),(1583,136905708413157),(1584,38487470579717),(1585,84122707042437),(1588,815243901531111464),(1589,815235105438089240),(1594,33853944744784538091667493),(1595,53331011706888),(1596,10810269458237556883522),(1597,6778798116),(1598,120956950569100),(1600,105015642751016),(1601,62126970576913),(1603,125906229543045),(1605,6376087572),(1607,7181492262),(1609,1103513866007576748),(1610,29139809861657),(1611,7584096323),(1612,6174449683),(1614,74961665957369358775943318),(1615,25994340362177373765050388),(1617,9076870068535266394247),(1620,140753663393965),(1621,549493036112338997),(1622,9076798002144061571207),(1623,8191327264457945768071),(1624,16711876823),(1625,609139043437913678975786860679),(1626,508963388110798895),(1631,9076770979996205637767),(1634,74357129229057803783684231),(1636,123709958095064),(1637,67077793103919),(1638,123709756727450),(1639,137455329878236),(1640,140754267545829),(1641,62129789337617),(1644,936861434247258248),(1649,84122706968597),(1650,132506520920284),(1651,7932955736241568268438),(1653,136905372786904),(1654,33539064520742),(1655,126457663250599),(1659,137455329968221),(1662,131957436039345),(1665,1472713363241877508),(1666,56631627259945),(1668,262470492037476332793527459884),(1673,62129789599789),(1674,16175169756),(1675,1842008535035191302),(1676,981897982155882520),(1682,815244452159545492),(1687,6644531220),(1688,10846928735012546469897),(1689,123157584150624),(1692,30239120080915),(1695,1085491220154384592),(1696,1044961022799421613),(1699,67076786708530),(1701,761192459732680839),(1703,1085494515132055688),(1706,10773348927599706152964),(1708,423386197419933721),(1709,131951059804241),(1716,1153054010859307213),(1717,62127776063527),(1718,16175079600),(1719,279807698028289527123580387394),(1720,84023517582450822507331602),(1725,32989308690457),(1729,1116976830227726456),(1731,252559716987521837668862312452),(1735,8412679160296561352741),(1739,247607956756593339174915981316),(1740,262460819745340580137078677510),(1742,62129789739056),(1743,1008926177124515936),(1745,121509860540440),(1746,73751153456520973482246168),(1748,999917878961954963),(1749,454892702778335252),(1750,9445746396616157954201),(1751,968389931113570457),(1755,67077793480783),(1765,968378385771577497),(1766,391847256133115929),(1769,454892702644117512),(1770,16577372324),(1771,1933537),(1775,9003074085041039229132),(1777,463904850171043881),(1780,463901001410486280),(1784,62129319977008),(1787,29138736037896),(1788,83016684871688),(1789,6778667028),(1791,13691822229),(1792,55530840563737),(1793,62129789829217),(1796,62129655570529),(1803,2150098843603716468584700197396484),(1804,140749770719391),(1809,67077122302031),(1810,55529364168729),(1814,13745371897864),(1817,53331481591816),(1819,37387422310425),(1820,67627347927078),(1822,62129319952422),(1823,549493036112338963),(1825,463901000940683289),(1826,62127776325680),(1827,62128782958640),(1828,43985028849689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2685111 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed4122c1c102dd 0x99c57a8beb141a 0x30c618823303c2 0x32c072810f09ee) (w 0x30c442240c38992 0x132406182339152 0x13dc27080e50196 0x10dc3ba40c381f2)) (q (w 0x143c288888506b2 0x28c2185c10f137a 0x178c314431d80fe 0xd263b787350c0e) (w 0xc741a480ed06b1 0x143c18583810706 0x43c44289bd0a22 0x30bc712430b88fa))) (q (q (w 0xfea18ec3810706 0x11f418e834502ca 0xc1408783290616 0x212c4278847077a) (w 0xc760e089a28617 0x32c07c8c310d9a 0xc2c044816f01ca 0x3e406184c9021e)) (q (w 0x30e0de80e50196 0x21121a4cc31109d 0x30c4548c310992 0x13dc27080e50196) (w 0x7745c240c381f2 0x27341bd40f985b2 0x222c076874d17ee 0xefc1dc80f9110a)))) (q (q (q (w 0x30c445b88dd165e 0x6f4065893f0616 0x3940618ceb0ce6 0x24fc1a440f98d2a) (w 0x39406580f91176 0x1a540618ceb0ce6 0x135c0928c1681f3 0x1a5c1ef85390a52)) (q (w 0xb3a0decaa1021e 0x114411981bd085a 0x32c49f86cd0df2 0x30c675867301ca) (w 0x14ec44e40c381f2 0x248c3da40cb8ffe 0xe8c466884f05a6 0x30c424880d14f2))) (q (q (w 0x31da072c6d90fe6 0x299a07cc7b5141a 0x1aba0dec4a70a7e 0x213a119c6b11926) (w 0x29e2167c8491c12 0x28341fd430b901a 0xdc654e8af48693 0x7c2185c30b0fe5)) (q (w 0x212430086c106fe 0xdd6185884f0186 0x19cc35685df059d 0x30c07288450d9a) (w 0x3961ba869d0616 0x2d542a885271add 0x5140bb42cf88fa 0xdd617f8cd88617))))) (q (q (q (q (w 0x210a205c9f10731 0x78457a442d8006 0x187c60c874f0be6 0x192c2b98a02886b) (w 0x154221bc10f0c9a 0x12c42bb8621095e 0x2f844228001064e 0x1b0c1b286510076)) (q (w 0xc940ed86a104fa 0x342413e8307107a 0x18842a8850f1202 0x1b0c35f86090c0e) (w 0x178c2f0884b107e 0x1a7c35c860e88a3 0x2ac3c7449b8d42 0x1243f98aeb030e))) (q (q (w 0x249439c843f0dd6 0x69424d862d174e 0x7ac08181090352 0x20fc19283270aea) (w 0x178c2f0861f1096 0x1144350869f0c92 0x18b224dc5510a1a 0x246c264c609174e)) (q (w 0x1a842f1884b0936 0x2112228c47d08a2 0x11462ef84511bae 0x11f4291800717f9) (w 0x4945fa85270a5a 0x1a2454a80ef01e2 0x5bc03f80ed107a 0x5a441f884b17ee)))) (q (q (q (w 0x2b0457a40ef9476 0xbe45f280e3091e 0x106405380ef109e 0x494076883d0d12) (w 0x5a4036807f141a 0x57c2a3880d02de 0x1fcc51d868b0a46 0x3be425883f17ee)) (q (w 0x5a60708bc70139 0x28e406c805d0b25 0x5a217cc561014e 0x6da0b4c5610b26) (w 0xc043f9877b0316 0x17403380e1091e 0x3e417f82f902d2 0xf2c0af880d0ac2))) (q (q (w 0x6fc0338168836f 0x3e46ce856105a6 0xbac3f9852302be 0x165c32286c106fe) (w 0x6dc42786010796 0x1043c741699092 0x16240d481a701ee 0x19e457a85f70152)) (q (w 0x11f42a8850d03c2 0x12dc2a580ee81ef 0x14b420287d11702 0x211c2b580f70a4e) (w 0xedc1dc83bf00ea 0x11f41fa83f9130e 0x1fcc001884301f2 0x394428883f1096)))))) (q (q (q (q (q (w 0x213c0f3884681df 0x11d42a48a9881ef 0xef44e983f500ea 0x3de425852d01ee) (w 0x11d43e887bb1bf5 0x6041fa807508d6 0x3e61de8b3f13a6 0x10d42a8846909b9)) (q (w 0x213c07b80f9108e 0x1fcc1ef83e501de 0x212c41f80031086 0x21441e58169101a) (w 0x1e7c1fe40ef81ca 0x3de23585490e8e 0x2bd207cc10f0095 0x6de28181698a82))) (q (q (w 0x2c3a175c3150001 0x2e8431643158caa 0x1b4465443fd8c12 0x126e14a8a8a886b) (w 0xbd451c81b116ed 0x16d41ea44cb8ef6 0x7fe0ff800087ab 0x20f9c1f30001)) (q (w 0xcbc00044dd962e 0xcce1998000865f 0x2272c8d50001 0xcb400043318662) (w 0x48e18f8122865b 0x2090c1210001 0x45c00041198232 0x47e08f8000822f)))) (q (q (q (w 0x227bc67b0001 0x7e400045038cfa 0xc46188800083f3 0x2189c3130001) (w 0x80400041fb83f6 0x81610280008403 0x82a103c31f040d 0x113c000420b863e)) (q (w 0x142e4f28000889f 0x3fa292c9970001 0x2b2400040ff863e 0x14be3d980008a53) (w 0x22b9cad70001 0xcdc0004593969e 0x16ce4d48000866f 0x22dbc98f0001))) (q (q (w 0x2dfc00045bb9312 0x18163c580008b9f 0x2307cb010001 0x1db4000461398d2) (w 0x19ee64380008cef 0x2219c4330001 0x3694000467d97e2 0x1a3e6ea80008cff)) (q (w 0x2e3203dc07b0001 0xc7c5b04695863e 0xa6614c80008d73 0x2364cc6b0001) (w 0xc7c5df46eb97d2 0x1bfe60080008df3 0x221cc4390001 0x2ac4000471d9a4a))))) (q (q (q (q (w 0x1d3e47d80008e9b 0x2094c1290001 0x354000476d9a82 0x1dd649c800081ab) (w 0x23c5ca570001 0xc7c372479f94e6 0x1ece48580008dcb 0x23dbca6b0001)) (q (w 0xcd400042c98592 0x1f5e48f8000866b 0x207ac0f50001 0x1e4c00047dd933a) (w 0x10e02180008f27 0x225fc4bf0001 0x2c8c00047ef92ae 0x93612680008feb))) (q (q (w 0x93a27cc4f90001 0x994000424f863e 0xc7e18f86ca84cb 0x21b7c36f0001) (w 0x193c501400187aa 0xa401383d58972 0x1b2e16d824a8053 0x1dda20bc12b082d)) (q (w 0xe8a3fcc6d309ee 0x363c6fd81031856 0xef42bb857d0c96 0x177c41087f90a7a) (w 0x1fe628f86d30d62 0x20843fc86790eed 0x41a3fcc51f0da6 0x23a41cc83550cb6)))) (q (q (q (w 0x1612402c56b0d0e 0xfe432b820d103a 0xedc0ed85df0c5a 0x296424089c50492) (w 0xb6c0438ab30d96 0x1b2e11d861f0d16 0x54e0a9814d0f2d 0xc141a387091c2d)) (q (w 0xa0e1c082829017 0x202a407c10b14a1 0x78c0ee89810702 0x227c10a887d1142) (w 0x20843cd480b8186 0x30c721889e8f37 0x1b3437d480b9016 0x208440588430ff6))) (q (q (w 0x202e41085c28df7 0x20763458811955e 0x209e00d80151519 0x10c43348dff0665) (w 0x1b4448e8cd11676 0xc4610482f8a06 0x223c4878293183e 0x18342e88305110a)) (q (w 0x332418c10f0d42 0x71c16f84bb083e 0xc4013802b0162 0x1d043748719180e) (w 0x1e043c187890dc2 0x128434d85330526 0x1b0c46e810f1406 0x16542c888310ca2))))))) (q (q (q (q (q (q (w 0x26046e68de30436 0x18042e88305110a 0x1f62015c60d0c16 0xec1d0883d14b6) (w 0x9ec2a240b18ff2 0x92404387c1156e 0x211434481571046 0x2c444d87fd10de)) (q (w 0x2bcc2a240b18012 0x1ff4437868902ae 0x1ee2066c8231136 0xbf417d887919a6) (w 0x33401d86d3073e 0xac415c80090162 0xdfc1548383055a 0x1f444d88c608163))) (q (q (w 0x1284251846d08ee 0x5ec08a82a4819b 0x2dc45ab421b82ee 0x1022152c27b0f9a) (w 0x2062154c11b022a 0x46c12842ad8da2 0xac60ed8c7a84a3 0x226a16fc79b114d)) (q (w 0x227c16f88111be2 0xe8c16988a70186 0x260216fc8a70d9a 0x18b415ac2b50572) (w 0x13a462642b985ae 0xbac19682050f2e 0x140c345811d09ba 0x380220fc2df0ff2)))) (q (q (q (w 0xb5c65a46e98fa2 0x1e0e0e087be8e83 0x35644d988ff0949 0x4be085852b025e) (w 0x246a252c4c50b6d 0x27543da44c584fa 0x1e2602786ec8b6f 0x5a20ffc1ff0665)) (q (w 0x148c60141698a7e 0x3944284797985a 0x211448c8e088f37 0x19e4532869d199e) (w 0x21444c8842c9047 0x2ca4427483181ca 0x2bd2411c823106b 0x19e459948378bee))) (q (q (w 0x1a74667483b901a 0x28c09081a890a7 0x5a42b18a4290ab 0x21543c785eb02aa) (w 0x216633c880d0b26 0x1acc0d381af0ac5 0x19e40b485f70152 0x6be389840a82d3)) (q (w 0x4940ab80a3107a 0x21640b484d70bd6 0x26ec07787b50fe6 0x10b441d884509de) (w 0x30c428880d109e 0x2ca43ea88231092 0x1a74303822082d3 0x25da389c6b30bba))))) (q (q (q (q (w 0xad4492828f051a 0x177c314862f0c0e 0x28442a8850f0e26 0xe844e6884508fa) (w 0x2144216883f1096 0x1c4e18288490186 0x504487829312a1 0x154428884ad095e)) (q (w 0x1c4c42284a108fa 0x15b441f884b0742 0x2ca4427842d02d2 0x208c42480c310a2) (w 0x8c40e447138cf2 0x1acc1f282890afe 0xb243ee83130402 0x203408e84dd0e9a))) (q (q (w 0x10b434281690ad6 0x30c4288b29109e 0x1c4c33c88231092 0x23a43af8c508393) (w 0x19e40e4883d0296 0x21444068169085a 0x5a641188490186 0x35bc2ef841b1bbd)) (q (w 0x14b4427847d0c52 0x15b441f8b290a4e 0x179a0e4c67902d2 0x1e1c3ca82911b3a) (w 0x1141e3841b0e6e 0x15b42ef85810b06 0x15ac2ff81c88bcf 0x17ac4b484ee8393)))) (q (q (q (w 0x16042c180451762 0x328c33c8523101a 0x7240b487f30ad6 0x1c4e06186850a8e) (w 0x1af41a783431079 0x6f470183030512 0x2bd442781d50d46 0x177c2fc85f70bda)) (q (w 0xf7c10687f30e26 0x19e40e485a50b4e 0x1a142b58169101a 0x2bd43518cce837b) (w 0xf7c0de88450bee 0x726342856b0b4a 0xfdc240806d01b9 0xaf4163884f07ea))) (q (q (w 0x169c65182350c7e 0xf5206ec5a50796 0x36a427187d5021e 0x2ec436780dd0086) (w 0xedc01f81db008a 0x148c0e485810b06 0x328c0de884502d2 0x10e33c86850ad6)) (q (w 0x8c39b870f099d 0x110c23b87851132 0x17dc314862b049e 0x15b441f884b0bbe) (w 0xf5206ec10f1916 0x16042c183b703b6 0x37606e81c9821e 0x213c06e83a10fa9)))))) (q (q (q (q (q (w 0x21142b5816919ca 0x19e402185ff037a 0x1a8c30c883681bb 0x1b4c667879f0d62) (w 0x21142b5880d0eda 0x37433c8043037a 0x2340a481728087 0x135c13484de81bb)) (q (w 0x148c64083510b42 0xec0dec6850186 0x8d6021816906a6 0x37dc08182050c09) (w 0x1a8c55e8a0d182e 0x148c3698ccf0abe 0x2162127c67902d2 0x2c2c3da80a3035e))) (q (q (w 0x93c42284ef01de 0x8d441e80c3101a 0x5543c787d50fe6 0x4943f98145029e) (w 0x7446a38746829f 0xd14028821f0e4e 0x1b4c4d641af8686 0x149c08188450666)) (q (w 0x74633c81691916 0x3d2127c6790661 0x40c25c89b10092 0x1b0422681d1049e) (w 0xc0c324864f061a 0x10c2d881691096 0x28ca0e8c235107a 0x11f42968d6b0c46)))) (q (q (q (w 0x17dc1ef8af484d3 0x1b4c66786b11052 0x93c0818269108a 0x5a441f884b03aa) (w 0x213c342856b0b1a 0x14410686790b62 0x20f40e88343068a 0x1e3a0e8c043046a)) (q (w 0x15fc1f284ef0fea 0x19dc35984df09b2 0x744334866f05d6 0x1a1406181690a46) (w 0x53e33c814f0086 0x9a40e8c10f0bb1 0x106c0d7424f9302 0x332c1ef844d15ea))) (q (q (w 0x214c35188290d82 0x8341278845199e 0xc14475898100a2 0x20fc4258679029e) (w 0x163425e81690ada 0x20f402185b1109e 0x1b4c1ce414f846a 0x93e2518e3e835f)) (q (w 0x6be0a7837f035d 0xee4134c76312c9 0x36741488d6f0e62 0x11f4293852d1c06) (w 0xe0c1c081af108a 0x8d441e814f0d7a 0x163402185b1109e 0x5a42b6883f1096))))) (q (q (q (q (w 0xf5c0454043897a 0xfd40b380250192 0x27e437984bb165a 0x35bc39885110772) (w 0x14b47018d9d0522 0x20fc425847d0a4e 0x1cc2045c8490c02 0x1e0431686290522)) (q (w 0x53e34d853308ee 0x53a0d7c4e30ab5 0x180425e883f1096 0x2a2c16980a0829f) (w 0x43c28185810bbe 0x165c0d785650faa 0x1724291846907da 0x3a41db8c8b0c3e))) (q (q (w 0x13f4360837f09e6 0x10c424860102d2 0x1b041bf848d0143 0x2114300814f09fa) (w 0x21242b681690116 0xe4079408b8086 0x1c341a08503030a 0x1cd46cc86e30b02)) (q (w 0x13436085df04ea 0x192c2b286290522 0xedc1df864d0c8a 0x11b4723859d07f2) (w 0xffc22387e917b6 0x20fc42585c90116 0x2124300861f02d2 0x2f4a045c0e50086)))) (q (q (q (w 0x1f52074c8490c02 0x1fcc2e782f30d6a 0xe041ae8365107a 0x38e2074c52301d2) (w 0x11f40a7c3fd1ad6 0x53a0c2c8490c02 0x28434d414f8c02 0x212c0a7844308ee)) (q (w 0x211442484bd107e 0x10c074808b030a 0xfd2021c0e502d2 0x20d2045c3b908ea) (w 0x14c51440438086 0x2e841558e388143 0x1e6c021842c81d3 0x5a610283328087))) (q (q (w 0x184c0c2c0491465 0x137a0d7c84b0206 0x8d634484a902a2 0x7bc25083b918f1) (w 0x133c25b84bb0062 0x1444754275821e 0x147c02140519302 0x137c0a287d48557)) (q (w 0x197c33582750796 0x36742f382910116 0x17243008629059e 0x210c41f884b1092) (w 0x149c29186790012 0x14342b685510fe6 0x211430f847d0086 0x44468142918556)))))))) (q (q (q (q (q (q (q (w 0x2cb44b284a3009e 0xee4508808b0976 0x55c0de42bd88fa 0x16bc1068981107a) (w 0xb3c2ff86bd0b4a 0x15ac1ef8685057a 0x1fcc07282910b1a 0x15b441f847d0aa2)) (q (w 0x210c15588450a1a 0x148457a843f0012 0x16da0dec0430a32 0xecc1fc820300e2) (w 0x162402483d7107a 0x12dc1db80390bb2 0x1274254815f096a 0x203426b84df09de))) (q (q (w 0x21242f68679107e 0x210c0de884f06d2 0x14642908af50012 0x14342a887f30a46) (w 0x80e15588450086 0x1ed44e480710071 0x67c2c480db03b6 0xfe40dc83b700da)) (q (w 0xf2c229845f07ea 0x17b433c883f0406 0x148457a81bd109e 0x15443f985230a32) (w 0xaac42280430a1a 0x34c41508caa80e3 0xf2c07783f90b36 0x1c4335856509be)))) (q (q (q (w 0x6f442783691092 0x148457a80091086 0x2fd439685230a32 0x15444258bf70e06) (w 0x211441f80430a1a 0xe451940718556 0x1a240ab807081b7 0x2fdc06d8051107a)) (q (w 0x2bd421f883f1096 0x2442185190a42 0x10c28685510fe6 0x20f2038c2ab108a) (w 0xf2c2ca8a7f1302 0x1c4508808b093a 0x148c35e86b70fe6 0xaac422850d0aa2))) (q (q (w 0x213c1b488490c1a 0x14642908af5037a 0x1c600488430086 0x29040a28a4f0f1d) (w 0x2e43ea8049033f 0x2fdc3f980f901b6 0x20fc42585230a9a 0x1ed423a8469087e)) (q (w 0x67c3ea40f988fe 0x2e423380ef07c2 0x11fc3da87f30a82 0x210c2ff807108d2) (w 0x14642908af50012 0x1c615588450086 0x19143238a8f0b2d 0x2fda07cc0f90d7e))))) (q (q (q (q (w 0x284425b83d70072 0x67e32286470b2e 0x51423181890019 0xf5c519810f0faa) (w 0x2bd421f880d1096 0x14343f985190a42 0x2fdc02680da8407 0x80c04583f90b3a)) (q (w 0x15440cf86c106fe 0x20fc425807101f2 0x10fc15588450a1a 0x6f442783691092) (w 0x10c28c852115ea 0x1c607280091086 0x160414482310b91 0x19b418987dd078e))) (q (q (w 0x1b4435482050402 0xcb414c80d51832 0x6bc33c880d066e 0xaac4228b5500e2) (w 0x14642908af50a1a 0x3bc49d40f98086 0x32bc3c782050666 0x13bc3f98593036e)) (q (w 0x19e400488430faa 0x21145aa8071035e 0x148457a850d0556 0x39407c80430a32) (w 0x12ec20e804a8087 0x1c64f183328097 0x18043238b6d160d 0x3be352836e81cb)))) (q (q (q (w 0x1e1207cc74704d1 0x76c196419f88fa 0x1e241fa41af8206 0x211423e8b2d16b2) (w 0x43c08487d50742 0x36dc6fd802d035e 0x2ebc2be86450c96 0xef441f884b0aee)) (q (w 0x109a0d7c043108e 0x11442968bf70072 0x20fc4258571004e 0x6de02188470bc2) (w 0xe432281130edd 0x212c0db89ff0af6 0x13c0c085e1107e 0xef423e83f5165a))) (q (q (w 0x1f520dbc043108e 0x44c6fd807b0dee 0x23cc322864b0a1a 0x12f441f857b16ca) (w 0x6f60218847077a 0x308c4fa874d0fa9 0x6f40ed8571004e 0x2cb41fa804f036e)) (q (w 0x177c6eb884508fa 0x211c1de883f035e 0x44449941af8086 0xfec02786dc836f) (w 0x7b4210808b0e36 0x6f601684a31766 0x2d544798979052e 0x15f20f6c181130a)))))) (q (q (q (q (q (w 0x2d645d987230d1a 0x310435942038a22 0x2ea2134c69d0c8a 0x1e5424f4291852e) (w 0x9a408987370406 0xa440c0850d0a22 0x7b425d420389ee 0x18ec47941ed8406)) (q (w 0x2ecc32281128407 0x15da150c57d0af6 0x191c32581131766 0x144415083230972) (w 0x60414881ed0406 0x191407b896483db 0x1d1c56185770ec6 0x1e62155c5111766))) (q (q (w 0x15dc1e885e90072 0x44c235864507ea 0x1252167c5110556 0x259409b883d04e2) (w 0x1da43808a7f0306 0x345c37087f30e16 0xf2c02785230072 0x108404583fb0aa2)) (q (w 0x2d544bc8bb3093a 0x21040f482cf130a 0x6dc71b89510212 0x60425e883f1096) (w 0x25e2045c043108e 0x26145aa84bb037a 0x9a408941838302 0x6040c1850d0556)))) (q (q (q (w 0x3dc07c418389ee 0x191428880f78226 0x6045618577175e 0x60e14a8182836f) (w 0x23cc5f3864501ed 0x6dc0c1857b16ca 0x212c0c081ed0116 0x211c1de84bd107e)) (q (w 0xdc2045c1af0086 0x11044e940f79536 0x2a8407b418387f6 0x21140d7884f0db6) (w 0x253c6b440f78116 0x21140d7884f0db6 0x11a41a441b78116 0x2bd429a85170922))) (q (q (w 0x10c42383bd1062 0x1f540d7884f0db6 0x22c42280f709c6 0x22c422851f036e) (w 0x8045bc40438dbe 0x1d6c3bd84f70bf2 0x1fe2045c3eb073e 0x6be40880f78012)) (q (w 0x6f61d081b78012 0x9c63e986590b85 0x1f9434283df09bd 0x23ac09282711bc6) (w 0x18c429c86d315c6 0x2b0a138c1bd0086 0x11a449e42ab989e 0x7642af85df0fd6))))) (q (q (q (q (w 0xaac3f1851f1bae 0x9c431885390da6 0x18642d641d9837a 0x1f8c2b585b50b4a) (w 0x40c57042ab8fa6 0x177c179cb350aee 0xef428f8dd7090a 0x1a141ef82ab0ada)) (q (w 0x1b4c13881d90fca 0x7660de86310a72 0x28b40218a1f0a0d 0x2a7c0ec8b3d0df6) (w 0x1b1c41c85c284e3 0x227a138c3a904e2 0xaae00480c30d8e 0x1b4c26f86671251))) (q (q (w 0x49444543238a72 0x287c0ec80430646 0x231434283df1012 0xaac54f8839117a) (w 0x287c404427184e2 0x9c461880431072 0x1b1c40e427183b2 0x9c613882ab8012)) (q (w 0x1d6a191c6790b85 0xc8c1a2c013078e 0x27f43744323880e 0x10dc0f582031796) (w 0xefc6c341eb877a 0x320c304802b047a 0x18a431789811706 0x121c2ef837f0f86)))) (q (q (q (w 0x1ac445d83e308d2 0x33c28684850abe 0x243c03181eb116e 0x1b4c2a38885064e) (w 0x14e40878407060a 0x3dc21f81d90646 0x3fc0ea402b84e2 0xab440440cf999a)) (q (w 0x75615580ff9072 0x1ffc1de84370aed 0x9c642688b683b3 0x1ac467285df03b1) (w 0x145441342ab8da6 0x1e42155c02b0556 0x6c1db83bd1676 0x145425d8015003e))) (q (q (w 0x18dc1d143238a1a 0x14ec19186b10abe 0x43c4f981db0556 0x1f92155c02b0da6) (w 0x2b0c32989c7098e 0x2a4435786350512 0x375c69f81910bbe 0x1a8c21a8c350fc6)) (q (w 0x346428a8535199a 0xac36982ab0fa6 0x6460ea826701ee 0x7540c883a101ed) (w 0x17404a841481ef 0x6b40d884df01b2 0x2894253882d07c6 0x3ee0ca80fb032e))))))) (q (q (q (q (q (q (w 0x6463f183bd05e5 0x146c35885df0bee 0x6420cac0f70da6 0x1ac411985df0bf2) (w 0x65434b85150d46 0x64607b802b0da6 0x78411985f903b1 0x1ac42ef86970d46)) (q (w 0x65608784bb0a1a 0x10bc065c0cb0abd 0xac0ca81978bee 0x177c2bb84bd01ee) (w 0x1b4c25d850d0d62 0x64408784b90c96 0x8cc14f83a2832b 0x1a5c28a86a30d62))) (q (q (w 0x6b607b802b0da6 0x6b428d81970d61 0x1ac20cbc4bd0da6 0x125a0d6c51b0bca) (w 0x1ac42af865301f6 0x1a5c28a8ccd159a 0x3ee369853b035a 0x6520d6c56d03b1)) (q (w 0x10c07d81ad0aea 0x27cc0cb856d1b56 0x3dc0158305021e 0xae0de81b70322) (w 0x20bc0458205078d 0x3ee22b89d68117 0x1f8a0c8c1f90659 0x2c0c1fd89c5077a)))) (q (q (q (w 0x25bc27b87eb0f5e 0x65e0158438832b 0x15dc302864b0add 0x2f0400a83bd0412) (w 0x1a8c67284350be6 0x1b4c35885df089e 0x251c60d8b68835b 0x105c724846d019a)) (q (w 0x192c2bb87e31176 0x32a066c8850972 0x242a380cd077a 0x9c4217841b0bbe) (w 0x6f40d686970bee 0x147c358844f0d46 0x65c021802b0da6 0x32c08181288197))) (q (q (w 0x1ac40d686970bee 0xac28f844f0d46 0x17f2065c1970da6 0xa8c29c8407090a) (w 0x3341028698819b 0x1ac408186050546 0x101c369802b0a3e 0x305a066c0cb0a72)) (q (w 0x121c2298195179e 0x19740de87b70abe 0xac28f844f0cce 0x14e40cb80430da6) (w 0x14e424280cd0196 0x24405851f0196 0x7aa015c02b09ee 0xef471289f3088a))))) (q (q (q (q (w 0x32e182856715be 0x662066c82d034d 0x3660d380d90166 0x1a2c5d686530d95) (w 0x1bfc02141298476 0xfd40128788832b 0x4ac36e402587f6 0x1344dc412b824e)) (q (w 0x1c940958a291bee 0x21b2026c3ad0e36 0xc1402641978006 0x6662318a4c809b) (w 0xb7a0d6c0090f7d 0x278403d41b78d16 0x208408e871d0e9a 0x6f63fd841f113a))) (q (q (w 0x10a0eac7f91135 0x1b2c45441d984c6 0x22a42eb87bc83d7 0x57c1968191040a) (w 0x14a40be4209823e 0x6f408f820909c6 0x8262c987fc823f 0xcc2119c6d1066d)) (q (w 0x8243d6426389ee 0x47e0de811f0742 0xcc2104c3350949 0x4ca14fc6570cda) (w 0x10c196839903b6 0x4740b9806d0122 0x2443d941338292 0xac445442ab8292)))) (q (q (q (w 0xc0c32682990e9a 0xaac02182150686 0x18cc458429986fe 0x16bc16982db0746) (w 0x1b402d8ad30496 0x5cc14f81db0f82 0x52408e874d01ba 0xa6445583e50d0a)) (q (w 0x119467e424b8266 0x353c2b9825b0b5e 0x76c537429f845a 0x5cc4548103053e) (w 0x92c02180910002 0xa64455868507ca 0x10a099c1330292 0x16c3d9424b83f6))) (q (q (w 0x524099886f0fde 0x3132099c1bd023e 0x47c09984e3023a 0x674415411f837a) (w 0x52c23e88788267 0xa1c04d419d82e6 0x51441985410a52 0x2c440d181a10a0a)) (q (w 0x35403d82330cde 0x4743ba84dd0e9a 0x1bd427b81bd0f16 0x6a42fb80ae80f7) (w 0x148c2a8850d0d66 0x5240b9805d09be 0x8141008d5b06e6 0x35411982c90cde)))))) (q (q (q (q (q (w 0x4743ba84dd0e9a 0x6f403d86f509ee 0x1b44126407b823e 0x45c17582628137) (w 0xe645908288815f 0x289429484f9007a 0x1d3406e831306e6 0x1ec04d811d09ba)) (q (w 0x2bc37a84f7037a 0x26a06ac7c900f7 0x5246a5409b8dea 0x474057819106e6) (w 0x1ee0de807b01aa 0x1ea057c3bd0b15 0x2ab4021407b8012 0x246048804281ab))) (q (q (w 0x228c07184590189 0x316049827705ea 0x45e28e848b1b59 0x1a2c00483d905bd) (w 0x47e12f8042823b 0x2f4a0c8c1210665 0x80c42b41bd86ba 0x26ac1de8afd095e)) (q (w 0x10a119c0430407 0x14fc6cf424d95fa 0xbdc153425f8a82 0xa1e0588cca84c7) (w 0xa660c381190349 0x24ec2f5812102d1 0xfe42a883cb0a46 0x140c00080430112)))) (q (q (q (w 0x28cc5e8888a8003 0x34bc1498c4b04ea 0x43c267896b137a 0x2f440b5429f910a) (w 0xee43b78a33152a 0x12ec6458c4b0946 0x1e8a155cd2f096e 0x135c1998155040a)) (q (w 0x59c1fc83cb1276 0xfea158c5030206 0xac60b382b113be 0x148c14f85930556) (w 0x22142ab87f70aa2 0xc436847d10ea 0xaae08782b0853f 0x1d40008df909b1))) (q (q (w 0x12dc5198871093a 0x17ac00882ab137a 0x1fdc2a8852316aa 0x1a1443a88150aae) (w 0xa7c439800310da 0xc1c48d400188fa 0x76c1958a03052e 0x1acc34e831507fa)) (q (w 0x21d41db89df0cf2 0x2daa008c5df021e 0x2cb4323807500fe 0xd8c5e6429f8972) (w 0x1dbc49281cb1af6 0x181c30086091132 0x12b40088e030c5e 0x2214087829f077a))))) (q (q (q (q (w 0x1444286847d10ea 0x15444640118a1e 0x10c04489ef0e66 0xef41df86eb1aaa) (w 0x1d944b283b713be 0x1dbc43987230e5e 0x18bc303860116b2 0x11f443a88851c06)) (q (w 0xaae28785110006 0x7ec10286fd0b91 0xedc4ef83150b02 0x13dc35986670cca) (w 0x7ec2ef82aa83f7 0x21ec001886d0c3e 0x2ed43dd41fb8a1a 0xa7c03a807f02ce))) (q (q (w 0x1fdc2c981fb165a 0x4288850f0022 0x21d4442815f09de 0x21ec001886d0a8e) (w 0x2cc3ab8b928003 0x205430187a3011a 0x69a008c14512d2 0x1aca0fdc0a9036a)) (q (w 0x7ec205429f862a 0x20542a0807d0152 0x464ad801103c2 0x1f6290851900f9) (w 0x1f603e80110fed 0x17640fdc0511465 0xac62df88f48557 0x215c0c08291059d)))) (q (q (q (w 0x79412683bd11e6 0x10c3c683a50042 0xec01587a2849b 0x4cc2dc89d08593) (w 0xd142188d148267 0xebc1e483730bda 0xbce3e4837285bf 0x57c03d81330465)) (q (w 0x1b4416f875b0f22 0x2bf43aa413386e6 0x7b471241d783ae 0x1eac0eb86f5077a) (w 0x1e3401080090266 0xb7c3ad8791074a 0x1622010c2c90f5a 0xed41b985ed00be))) (q (q (w 0x10f446e405f85be 0x55c3d18305121e 0x102420a82d5024a 0x12ac0878021081e) (w 0x32c3c841338f1a 0x1a143d187a900be 0x4cc26d86530d12 0x105416a83b30762)) (q (w 0x43c010840f0812 0x1a2c2a3815f09de 0x3440d8b6280bf 0x1b445f7865d0d3a) (w 0x102420a82d506e6 0x81c13d8021081e 0xac433c85ed0b12 0x346416f83b506e6))))))))) (q (q (q (q (q (q (q (q (w 0x103c204841500be 0x24126405f8042 0x17e179805f0f22 0x17e02f82c90f59) (w 0x10a099c2b10dc9 0xf643d58c31181e 0x21fc34081330f22 0xb7c1da837300be)) (q (w 0x103c204841505aa 0x74010405f8042 0x4ce18d81928043 0x54a0c9c541195d) (w 0x14ec12f415382ae 0x7b6331834a83af 0xdd2119c6f50fad 0x19e44be424d891e))) (q (q (w 0x9ee586854484bf 0x712062c00f0189 0x4445ad41c58186 0x3a615780e88563) (w 0xa2157c0bf0599 0x2c4844029821a 0xb360878638821b 0x10a0a0c3ab0281)) (q (w 0xbc402142ef85de 0x7d60fa804285e3 0x10a0f9c1f30085 0xbec02142e385c6) (w 0xbd617e804285e7 0x10a17bc5c10085 0x16d402142fb8b7e 0xc0e2dc804285fb)))) (q (q (q (w 0x10a172c2e50085 0x264021425584aa 0x25e04b80428133 0x10a04ac0950085) (w 0x7e4021408f811e 0x88e111804283f3 0x10a112c2250085 0x8b40214227844e)) (q (w 0x8ae1158042845b 0x10a0fbc1f70085 0x8a402141fd83fa 0x97612e80428453) (w 0x10a12dc25b0085 0x8ec11b404384c2 0x81e11d8206846f 0x1722130c23b0b95))) (q (q (w 0x8ec2e343158476 0x27611d809c8637 0x362045c3450115 0x187c4e24017802e) (w 0x4a630f812881b3 0xe8a11dc05f00f5 0xdcc191c6d105ea 0x8ec3d580090eaa)) (q (w 0xac3d6423b80be 0x29fc255423b8476 0x103c20a82d50762 0x1e8c01083b30812) (w 0x54c3af43318476 0x2419885230956 0x105416a86890ce2 0x13dc1888409081e))))) (q (q (q (q (w 0xecc1da823b0f46 0x56a11dc05f0042 0x197426d88690116 0x15a466884ef0512) (w 0x1b4403d82c907d6 0x105416a83b30762 0x1e4c0108409081e 0xb7c2f685810b7a)) (q (w 0xdcc02f84f7076a 0xcd427240218476 0x22e3bd812c80bf 0x161c2c082a3040d) (w 0x1a1c11585aa825b 0x8ee36a8b7282b7 0xe8a151c22b06a1 0x82164c2f50dae))) (q (q (w 0x2bda16ac097173a 0x4ac21e42df8d12 0x195409081fe8663 0x1a8c02341ff8cd2) (w 0x15542968b58808f 0x4743f243378aae 0x156447943438186 0xb6c6e9434583ca)) (q (w 0xbcc0714349810e 0xf9c03388168697 0x37a033c15b1576 0x81a02bc0e300ae) (w 0xd404e403d807a 0x51c08a802082b7 0x51e0a58c3b1556 0xd3e114815906a1)))) (q (q (q (w 0x2b2a1a9c03b0fb1 0x14c0b54363820a 0x63452a404f809e 0xd962a08b24831b) (w 0xdbe26b8561037d 0xb521b8c46108a9 0x8e408f42d58456 0x2304021423983b2)) (q (w 0x821bac35106ae 0x6fc0c38189039e 0xc45941cf8376 0xb8c14443a5823a) (w 0x29605280c48757 0xbe018802f121d 0x29c062c08f1825 0xdd61ba811e875f))) (q (q (w 0x25621d8c25f1239 0x111463a43b588a6 0xf462b38ac316ca 0x7621eac3bf1b2d) (w 0x89402d828903e6 0xc0c11384c687b3 0xf8e27b86ac87c3 0xf9e48e8941063d)) (q (w 0x821f6c2ef0511 0x5600a801f0036 0x32ac56f84450fa1 0xc141de85670562) (w 0x1f9c3f287d90fc6 0x7e1ec825c8037 0x2a6c55081170029 0x29c17882a6822f)))))) (q (q (q (q (q (w 0x7dc2c142b183ee 0x821ecc6790bf2 0x142a04bc091012e 0x43ec43f783e6) (w 0xffe345886f10f2 0x56611481590fdd 0xfba1fbc4f707ed 0xe9444d4407814e)) (q (w 0x4242598024874b 0x102e14784128813 0x9c250819f07f5 0xbc48784bb0972) (w 0x1712013c8850222 0x44612d80430496 0x67e1d683310e35 0x1ee21d6c18107a1))) (q (q (w 0xef41d6407d80fa 0xf46125874c875b 0x38405480b50d2d 0x22140cf40b580ae) (w 0x67e4f988dd060a 0x2cb21d5c2ef0755 0xac2207c02f1222 0x17ec00a42b18bf2)) (q (w 0xedc33680708827 0x1c628185850b06 0x7400980190041 0x6609f80208027) (w 0x7608f80690471 0xe62034c0031135 0x10bc249411f85e6 0x29c07183ef054e)))) (q (q (q (w 0x10561d287e08473 0x8ac0a582d506e9 0xb5617e856b08ba 0x2214207847d1129) (w 0x5f409d809686eb 0x140c46f832c8277 0x5f62b582fd0496 0x109e05382f101c5)) (q (w 0x8b4047815504ad 0x85c348425787ca 0x10be1eb85a8885b 0x2d34217840f0219) (w 0xb1e1638236886f 0x10e60d18bf30b3d 0xd161a2810315f9 0x282c69c4441814e))) (q (q (w 0x13bc65640eb81d6 0x1b2c4ef444386e6 0x1dc1234445956a 0x113e2b988de889b) (w 0x259a228c0f50fb9 0x98415f44538626 0x1b2c52d89b50c5a 0xafe34582db0902)) (q (w 0x28120b4c0f502d1 0x223222ac2010bf2 0x21dc09581630e36 0x18603082c682c7) (w 0xd1a163c07b0fb1 0x1f8a073c30d01ce 0x554662430d80f6 0x23c04a837288af))))) (q (q (q (q (w 0x33bc02e811086e7 0x18441f4405d87d2 0x1441ba41118ac2 0x201a1bacb831302) (w 0x1c6b743e983c2 0x1804344814b0812 0x20043fb8b59104a 0x155c27881e10a5a)) (q (w 0xfa4515852308fa 0x24543d2445d881a 0x20044128601029e 0x117e515847d0a5a) (w 0x11741f484f103c2 0x32ac3fb445d881a 0x1ffc0e586b705aa 0x259425683bd1ade))) (q (q (w 0x12f42888bf70eca 0x14b423e86850b1a 0x285c26582ca88eb 0x11d40a2818b058a) (w 0x155c291850d081a 0x13c4208847d1456 0xfa40098685094e 0x7843e742cb88ba)) (q (w 0x151c20884930596 0xf2c11a42cb8016 0x8d6036809707f2 0x35bc344814b000d) (w 0x200422f86010fee 0x28ac28884f30a46 0x11f42ab8b590812 0x1d5c4b181b887d3)))) (q (q (q (w 0x8415780bf0932 0x25a404b88330236 0x151c1f481450823 0x10342868523087e) (w 0x4c515847d0aae 0x11842d7445d8016 0xb7c4a4866d09be 0xf7c342814b0456)) (q (w 0x169417e887088bf 0x19ac2ff86b71956 0x137c6b781cb093a 0x10245fb8145000e) (w 0x11f419b851108ea 0x13cc29186850b1a 0x117c5158557081a 0x10fc005845d07be))) (q (q (w 0x1a8400d41cb88fa 0xb4c480856d142a 0x53c6ce8e031ade 0x11f400587e50c02) (w 0xbf40fe818e8037 0x25941db83bd0fc6 0x6c2c683df0bd6 0x14443e78bf70eca)) (q (w 0x28ac2ab852309e6 0x11f40e587e709de 0x2c2a384bd0d16 0x10420c7c013087e) (w 0x148c2a385570a1a 0x72e0098807028a 0x26459284270ef5 0x5140e584691ab6))))))) (q (q (q (q (q (q (w 0x72e0098523100e 0xabc05c8a410041 0x6320fec54112d2 0x1046254813f022a) (w 0x11a46ad81fd100d 0x72c2a985550a1a 0x37ec1df84228397 0x10244b2890f111e)) (q (w 0x29041d941fd8aae 0x11a46ad82570172 0x137c24e84a903fa 0x12f42918807028a) (w 0x1d943b58721080a 0x10fc1be89f90ede 0xf7c342858d118e 0x95e009845f10f2))) (q (q (w 0x29c01084110511 0x38407186030176 0x356c04c82f3016a 0x154c2aa850d08d2) (w 0x63c3f581cb04ae 0xb2c00a80130016 0x1ba40f78362816b 0xa403a840b152a)) (q (w 0x5bc64f8bf70e46 0x11f40878825066e 0x2ee515852d192e 0x2d4070c40d097a) (w 0x2a542118362831f 0x14b45fb86e90e3e 0x74a0e5c0750052 0x72c2aa846b07e6)))) (q (q (q (w 0x5bc64f802900ea 0x224c37c89f90053 0x10340af84bd031e 0x11d41f440b5816a) (w 0x155c51585270a5a 0x8746b7418f88fa 0xd3a0e5c601029e 0x72c43981d3871a)) (q (w 0x7ba10ec04908fa 0x243c3e8840b1bf6 0x12410e840f111e 0x11f420d88330552) (w 0x8760098969012e 0x5cc37680490551 0x12b46b7830f0612 0x1a144b28007077e))) (q (q (w 0x25a404b821d0b1a 0x148c25e818f028a 0x1ca438f8bf50a1a 0x155c2048bf70eca) (w 0x106c293840508fa 0x4c0058a2b0a5a 0xbf42b58b18800f 0xef40d487e30082)) (q (w 0x16342f589650156 0x1c27787cf0036 0x148c2a384bd0d16 0x155c28685270a5a) (w 0x10345fb876508fa 0x2d420d8a2b0016 0x164412740078026 0x6f409b86a119da))))) (q (q (q (q (w 0x223c21e829306f6 0x74c43c8305121e 0x12f441982a90092 0x1d4440388c70fd6) (w 0xb5443c401b8026 0x12b41de81fd1176 0x6c46189650d0a 0x14342048969012e)) (q (w 0x2fd43f584bd0aae 0x201c1be852d080a 0x2fdc3b2871f0e06 0x6e20d88c70016) (w 0x356c04c80a90695 0x6e3f5801b08d2 0xa240d38189100d 0x2a407182e505e2))) (q (q (w 0x11a46ad850d0132 0x1fac00d85550aa6 0x1e00980b5000e 0x1be4014401b81c2) (w 0x57c206801b1126 0x2d420d84bd000e 0x6e08d8020800f 0xe6a014c14b02e5)) (q (w 0x2d61bf80ab8da2 0xc8c00340e18556 0x243c617888e800f 0x63e3688ba4826f) (w 0xa9a0e9c0130559 0x2bbc05681fd8bf6 0x443dc421d8026 0x8408d80288023)))) (q (q (q (w 0xd3c1aa8319012e 0x124010424f8d12 0x40c08a811b1466 0x182415b8aba84af) (w 0x1b1435088071026 0x52c127837f0d86 0x9ac288850f0fee 0xa9e00980070a96)) (q (w 0x15ac17e85ff1945 0x1a141de89df1ade 0x1240e5887312ca 0x45400d41cb897a) (w 0xaa60c380968037 0x72a156c833034a 0x2d643b7872f0eca 0x1d620e5c5110a1e))) (q (q (w 0x72c15bc8130c0e 0x143443c82ad0036 0x6c1c6824e8037 0x153c00582a7028a) (w 0x6e003854b04d6 0x223c487829306f5 0x201a0e5c7530812 0x27340e58b59056e)) (q (w 0x2cb2127c54f0a96 0x35c09b80c90966 0x204c30383830c5a 0xa9e2a589cd0a9e) (w 0xade1c182b50d89 0xab408182cb826e 0x2c00d89cd049e 0x1c2a5826b0a1a)))))) (q (q (q (q (q (w 0x8d4014401b8646 0x40433184de8053 0xfe425481870796 0x20cc0a2806d012e) (w 0x148c2a680290fee 0x356c04c819c8053 0x95c01485510646 0xa65aa84bd000a)) (q (w 0x342406483b91659 0xe0c689862d01ae 0xaa40dd40c98702 0x32440381451066) (w 0x149c155837f0d7a 0x2c25e85230a9a 0x62080cb5504ae 0x38c0b980dd0146))) (q (q (w 0x11a46ad809905e6 0x95c01481010aa2 0x12c4110401996aa 0x9461b83b9077a) (w 0x62012c3051a2e 0xc8c20640198646 0x66003801b0032 0xbbc171898d04f5)) (q (w 0x1f64344898b0732 0x62c13380148037 0xa9c0d287eb0f9e 0x4dc5ac8103087e) (w 0x6c4e682b70396 0x2c286854f0a96 0x1af406440298fce 0x11f42a885270556)))) (q (q (q (w 0x382064cb550016 0xbd43f58b550fce 0xa400d80c90fd6 0x1c25e80190fce) (w 0xdfc35e848c8033 0x12ec01786e08037 0x1446b881d10e02 0xa664c83050016)) (q (w 0x35ea064c2f31429 0x252c19340dd84fa 0x1d7449283850816 0x143c4ae810f16b2) (w 0x38626480dd0a22 0x132406b80e38c0e 0xa4c13a40d781ba 0x3241ff40dd937a))) (q (q (w 0xf9a080c8070f96 0x35c0808a9317c6 0x151c286854f0a96 0x70425e800502be) (w 0x35e00980070032 0x2d5426780dd12d5 0x43c25e800501ae 0x67a06bc01912ba)) (q (w 0x5941fd83bf077a 0x2374182854f087a 0x26f41ea40dd93e6 0x4064ae8c990976) (w 0x4042a5826b01b9 0x23744f980630526 0x64087800701ae 0x152c4e682ca800f))))) (q (q (q (q (w 0xe0430083748033 0xfc2c240d7922a 0x3762f881f704c6 0xa22080cbe30761) (w 0x6240cc418b95fe 0xbcc17181610512 0x15ac1ec8aef0ef6 0x150420c41998026)) (q (w 0x12d420484b8833b 0xf3c04087d1080a 0x6041fa83fb0836 0x8da0cfc3b7078e) (w 0xe2c1cb80a715f6 0x19b452f87a106ae 0x19ac1908362834b 0xedc1df84db168a))) (q (q (w 0x1140cf42358796 0x1402022c5830b02 0x2f4c1b385270a1e 0xb9c3c387d10d42) (w 0x9041fd83b9077e 0x1142b28c4b0b32 0x36747018d130bbe 0x2f0c21786010e82)) (q (w 0x27fa022c47d0ada 0x2c6460881db0206 0x4b41db83c70a42 0x318c0d2819f8cf2) (w 0x4c344814b12e6 0x39240298234834b 0x1f940ab888b13de 0x1a240d2880109de)))) (q (q (q (w 0x36402287c510e6 0x2f0c2a3868b08fa 0x19e425e8005000e 0x46c01b8172808b) (w 0x162c1db812d0b0e 0x19e40a581a50f96 0x7840ce8696825b 0x201c0cec5f70bf2)) (q (w 0x1fac44881c90f96 0x4c33c812d0df2 0x69665f87c6825b 0x21e4096866d06d9) (w 0x1a2c0038315008a 0x4b6009819c808b 0x21cc43889df154d 0x8d64e78398833b))) (q (q (w 0x8d211bc1bd1235 0x18046828d9d05a6 0x40c0a58a48846b 0xef457e87e5165a) (w 0x8d611a88b51862 0x8d44618d051175 0x1160038045033a 0x2f7a11acaf91c05)) (q (w 0xdfc2ab82bd168e 0x10fc2a08b250a1a 0x1fdc03e8011028a 0x1a2c1ff80010f72) (w 0x140038bc30a8e 0x11f4022858d097a 0xaf42938bde8023 0x16345aa85570aa2)))))))) (q (q (q (q (q (q (w 0x16840cf407d88fa 0x148c3d880a509be 0x19a43af88f706ae 0x143447485db0cce) (w 0x2f0c0af814b00fa 0x4434284bd000a 0x15ac003847d0252 0x1f3a052c013008a)) (q (w 0x67e09281571116 0x222c4f7805301b5 0x154415e807d17ee 0x10fc070405396aa) (w 0x28641e5854b0d56 0x151c3e786b913de 0x1f623e84bd000a 0x8d2120c38d1611))) (q (q (w 0x43c50c854b01c6 0x143403e82410f5e 0x1433c819f0d0a 0x14c23e8129097a) (w 0x1a2c00880a509de 0x12f40028bc30a8e 0x11f409480450b1a 0xedc2c54011800e)) (q (w 0xe344aa88050f96 0x14e009814b100e 0x1f2c403819f0481 0x14c37c87eb1122) (w 0x1140088879000e 0x19140898b588023 0x2bf44c188f30812 0x14e43889df03ca)))) (q (q (q (w 0x2963d884410ffd 0xe643e1829d0689 0x4c052838d12aa 0xf2c2258248814b) (w 0xb6c1ca80871b3a 0x52c05288e8810f 0x196c62940a58026 0x23dc071c3990cd2)) (q (w 0x4a6009838d11d2 0x27c40698035140d 0x2a41a281a9034e 0x34e0098541002a) (w 0x19641ef84130d65 0x136426b84190cce 0x4c0f0868501a6 0x1ebc61887c281a7))) (q (q (w 0x1434069807c849f 0xf2c2d4407d8d0a 0x148c5fb84d701b6 0x1f45aa82bd0aa2) (w 0x12f4002847d0b1a 0x294277824f033e 0x1423e80530a8e 0x9840438bc3097a)) (q (w 0x1c022868b0022 0x215c14b82a0808b 0x23cc5f3857d0302 0x11445d81e5077a) (w 0x4600880071786 0x187c5f183eb0745 0x1d9a022c19d0026 0x187c0808be30406))))) (q (q (q (q (w 0x1160088007008a 0xfc039803d053d 0x19e435981a90cca 0x14e0098a92807b) (w 0x91a039c1dd06f5 0x4203ec077042e 0xca2008c04500a6 0x215a022c32700e6)) (q (w 0xef457e82cf0522 0x11243c340738a1e 0x8f44f68d9d0c5e 0x4dc2058ced047e) (w 0x11f415c888f121e 0x1443e88220810f 0x1a841c08b951bc6 0x234c18281370032))) (q (q (w 0x6638485110a1e 0x72c3ce83db16b1 0x296288847d13ee 0x304434b8541037d) (w 0x2dc37c80d3828a 0x201c3e581e10b3e 0xdfc1c0858b014a 0x6408181d10966)) (q (w 0x296009850d097a 0x19142f181131a11 0x1cc4c189a103a2 0x103405283bd134e) (w 0x440038bc3097a 0x1132052c5110a1e 0x2d640ee86ed0426 0x36e288850f1a12)))) (q (q (q (w 0x70c03b80390e29 0x36c2358bb507f6 0x4240e884b30b16 0x234c0398019021e) (w 0x6459482708033 0x12f428680a50c3e 0x6600880071786 0x12ec64583b9010d)) (q (w 0xe623e855106b6 0x1af46b784370579 0x326401c810f03a2 0x15442938b5506b6) (w 0x84c676403988fa 0x1ce44781371466 0x1af435d80250809 0x965aa85510a4e))) (q (q (w 0x7842cf80b701a5 0xd940d140778026 0x9203bc14500ee 0x1dc6ad87cb0a86) (w 0x40c0e886f906fe 0x201c5aa8c9900e6 0x2f0c20680390e12 0x15a43e14039897a)) (q (w 0x4c368818f001a 0x11fc1dc8024814b 0x7441bf80a50b16 0xd6c64c84bd00e6) (w 0x2d2012c70916aa 0x174413886c107d6 0x6401c80250baa 0x4c00880071786)))))) (q (q (q (q (w 0x540c484628023 0x4c0f08267001a 0x182416b8d9c8033 0xc9c6218328804b) (w 0x2960a5898c80e7 0x3b205ac6690261 0x43c182835916b6 0x36e5fd87cc81a7)) (q (w 0x1a4a080c1451011 0x52098c67505ee 0xc5c1aa418f8836 0x67600983910512) (w 0x15ac2d885ed0391 0x840208238833f 0x69c062818706e6 0x29c17882770b3e))) (q (q (w 0x17dc00a40418026 0x10d43bd89348397 0xe0c03942178026 0x1dda110c3051bc6) (w 0x8e600986cd0ce6 0x15040df84d108cd 0x5416082c30932 0xe3c2fb839f05d2)) (q (w 0x4c02384c30d62 0x30c18d8692808f 0x8f636686730d02 0x1b3428680130eed) (w 0xed426f423f8ce6 0x9ae1c7839e84af 0x9ee3bd8b87039d 0xa2206dc1c101b5)))) (q (w 0x19a418b82230bb6 0xe340ab88f706a2 0x2bb45ac42238026 0x225c46585550a5a) (w 0x2bba148c8cf08fa 0x7043e682b105e6 0x22cc3f688090522 0x148c013047e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9150404777821036003353),(1,991319),(2,7181353014),(3,968340446848131112),(4,87),(5,548888),(6,132503903355042),(8,118205620953141),(9,163),(10,14631420108),(11,544759510605717826923995922567),(12,1085485720448262294),(13,62128782966847),(14,70126183936238790938525736),(15,574460399773021121163970379816),(16,9798992004),(18,62128916914217),(19,508965035700559877),(20,3394588253219063242776),(21,1843255),(23,37936842579973),(28,72543481713729190670802985),(29,1843383),(30,8707894648061787807785),(31,1613965),(32,72543814309109808810303528),(33,1044931881714384936),(34,11658603492503238025236),(35,5192901045817997688695433933283487),(37,32039928785531688605392916),(38,252569993594925886657697882116),(39,39034340671495),(40,34088551882759),(41,1974455),(43,936845489248239751),(46,614090803521155618943298601000),(47,9076829509195954044980),(48,126455045546025),(49,30238247649287),(50,1026908135946821732),(51,4706091024657542326575001849053224),(52,123159664599136),(56,8707908163809546305588),(57,3910993499543363239956),(59,72543482132600796233236625),(61,1253428),(62,56627600588807),(67,153825244147689483557184847866939320901652),(69,9445836480150691397791),(71,79723788034088),(72,84121834545192),(74,79723788017704),(75,84122438541352),(76,84122371432488),(77,1974324),(78,684622468900487209),(80,319785813670150151),(82,118209782145048),(85,16174792880),(87,55531847098385),(88,66526896447535),(90,15839494323),(93,279806488991771418807681417241),(96,97309530816537),(97,2040039),(98,6493970066010503438376),(100,100615985438760),(101,463926290647785497),(102,1080994217999433882),(103,609140252142345339273855025205),(105,119989614136322650452262937),(106,1121531562515169320),(107,34155733338206191980183577),(108,9150684064770681020433),(109,74958714018885525089493009),(110,1085495068914458664),(112,18777495616068704591410658815875915801),(113,120959031206061),(114,9076770979989695553619),(115,30239120072723),(116,6912614447),(117,16624648652234798334525444),(118,14647012062339038109700),(119,12550660148),(122,131951395651636),(123,132506251092021),(124,2150187984959095424155178775380034),(125,9076843046387410673871),(126,8191151594932198842510),(127,16644972664),(128,1117010915356762232),(131,9003042556542897758381),(134,3172948079714691497988),(136,8486502186286723874975),(137,67076719501380),(139,9445818456959042117785),(140,10000425012),(142,2039961),(143,12751872040),(144,10000310324),(145,684629066775560245),(148,8523386672181616566422),(149,14351864157159685283844),(150,72544293965011213259890833),(151,29319661106850702196678677),(152,1153058410315161640),(153,12550660243),(154,75566313325592617407496351),(155,3910970982644939341844),(157,7969709596306052382760),(158,7969817682696907923569),(160,279806488881108985259024113708),(163,118761685704857),(167,62129319837743),(169,824246153117728854),(172,968374534258720808),(173,684629066171596841),(174,7895918115861831000198),(176,74357793388417197140197542),(177,2028404385075001378344305879605269),(180,73753330465069940438245428),(188,104461188841569),(190,127008961364008),(191,15436882022),(192,6510305348),(193,55530639360008),(194,608044229985943572),(197,9039760375715936354463),(198,945858736152543379),(199,14631419981),(200,1098976176620216372),(201,972895730904850567),(202,125906362728488),(203,117659958976566),(204,609139043437913680620758941736),(206,9076622338665963839638),(207,9003096602489418850329),(209,16107937998),(210,609136020532996765650255077526),(213,53198602825800088426741896),(214,14362476560),(215,15101247574),(219,16711860310),(222,7382474811),(226,72544330867513709645316279),(228,73753182904656193363812377),(229,130307497607374),(230,140749702610960),(231,67102393526068135846920324),(232,387343656505745429),(233,1974431),(234,117655865131094),(235,1004420928095117408),(236,1044931881580167208),(240,14698602655),(243,16175128805),(245,609134203638926542061781196817),(246,8191322751510859112615),(247,10773348923201055662084),(248,2039998),(249,95118829191208),(250,95118829854760),(251,125905692565544),(252,90718635196456),(253,32039928772012095173992468),(254,923334692245373068),(255,138000320208948),(256,125905692565556),(257,140744266784809),(258,125905155432500),(259,774709854475821097),(260,72543998754038045528326196),(261,1026915284114505781),(267,134156593627295),(268,56628540227631),(269,7969957294285490626646),(270,112711754350751),(271,10847144907794660253702),(272,3911173644628170973204),(273,8449599695886778359848),(274,96218475716648),(275,127005338427432),(276,100616522227752),(277,127005875298344),(278,127004801294376),(279,53331481665561),(280,9076838540037728886919),(281,15100796980),(282,9003001962018072436830),(283,495454237221044268),(284,2040028),(285,1121528813937500375),(286,1121528263913168937),(287,2039901),(288,1040432129908064401),(289,1121528813736173783),(290,436862909092601864),(293,125905154768936),(294,132504909652104),(295,8412399923923310157840),(296,824242854582984790),(297,140752589668560),(298,128104984256552),(299,42540285934638239994079430685012394134),(300,8191250689517163823239),(301,792724804889280552),(302,1044931881714614312),(303,132506655170781),(304,1117024664621449257),(305,1085497264179544204),(306,1085494519158644788),(307,1974477),(308,1098999263612674116),(309,140749300949151),(311,14647012061239526465542),(312,1867883),(313,2150098843603716459575852614696964),(314,2150183033803105981472073587163161),(316,4990007617582793082260203461935129),(317,5030569957584070188635129813958776),(318,6308732987),(319,968374537145335967),(321,2150098845114873774626535595196422),(322,1012754940458255750116103208964),(323,549505682576769071),(324,102266259734690),(328,594280438124981427614010236968),(332,120956950569012),(335,9003074083391167561892),(337,1040435979809374248),(338,9150364261369926058000),(342,8117535753773530644520),(343,594280740282933130139152932999),(345,1085495068914892964),(346,61026586763311),(349,4058562949632722518030),(351,609139043400524732734734802961),(354,74357461301979076927676551),(355,100059182432280),(356,16712081448),(358,3173119234095066554374),(367,968374537145335961),(368,136354274590840),(369,11879702568),(373,12013690932),(374,8892267488468435869836),(375,11879686184),(377,11879456808),(378,16174686248),(379,136904835899432),(380,1035937327514755217),(381,132506789388328),(382,128108608659496),(384,1035947775090065607),(385,132506789404712),(389,972895727683575956),(390,125351036878872),(392,12282388532),(393,12550823988),(398,9445759841436422119449),(399,8412535036313868877877),(401,1974312),(406,11007066164),(407,134152365310004),(408,7890119799058355069677603091849220),(409,1098976176620339252),(410,1031429330310545460),(413,15091224611585800798233),(414,1121531563320606772),(417,16710942744),(418,76972592373801),(420,508962286787174417),(422,53332488618063),(424,104465886920854),(425,123705259114520),(429,55531511652393),(433,29139474259987),(434,7933032301282249064593),(436,1085494519158989007),(437,8412724156708201766937),(439,69521425955105634350522518),(440,9445818463006825767088),(441,1080944184649654312),(442,279805280065843718887833927705),(443,7674561691126296838279),(444,132506252140706),(446,6510305312),(451,137451504328858),(452,33853723433382603550695449),(456,860288145685758111),(457,51132794249236),(464,15101255833),(466,123159664861280),(467,123314603001751481291939888),(468,16442654820),(469,102266460979240),(470,4132534598804406108226),(471,6494033124102203564072),(472,140753663484133),(473,950348591616016516),(474,9445818463005751959728),(477,62129185644621),(480,262470492037476332792990400537),(482,9003096605238333579460),(483,13691822212),(484,15302434948),(486,508960090381033489),(488,125904349462568),(489,100612226949207),(494,2150175607069490846926199471661060),(496,9076883578784056729640),(497,140754267504692),(499,77380144776871778965700661),(501,132506520527010),(502,837766849148239912),(503,932341889620869256),(507,100616924201000),(510,67077793251375),(511,8855446061762875433014),(512,32040334546334672830668825),(513,7181492294),(514,15053020595190753755202),(515,932341891499958408),(517,62127776178221),(518,16107004001),(519,508960087898234885),(522,123159664394264),(523,247720521171632135),(527,1031441972680376372),(528,6778658893),(532,136905372770487),(534,56628070391815),(535,508963389251592199),(537,16711319604),(538,16175038637),(540,39881383643382584597480321965255344224),(542,3910984493443620053014),(545,41211057936373817265146019183718449284),(546,74355653066140205464231953),(551,9003056068988899598388),(552,1080989813643812916),(553,74357940935341591244529716),(554,1031421083302109236),(555,74357129229057803783757959),(557,74357424381469331744276617),(559,8523364149785433153576),(562,609136323133350497794323972231),(567,1157525167309324342),(568,436900846203306001),(572,508967237811183693),(573,53331481591825),(580,9003074078440278032546),(588,131956429430928),(589,508963385963290661),(607,596759038729724023150615117876),(608,1040432130780553366),(610,477433241641795628),(612,62128715857967),(614,9076784491345179041942),(617,77380476912842898412945460),(619,999917878962077846),(627,436871705521209361),(630,1026938368556343321),(634,807167736395659412763515887655),(635,2007092),(637,441397847553171506),(639,30830818381368988665061396),(641,16443547700),(643,1753246),(644,77380144848943668265959486),(645,134152700854324),(658,12282011700),(663,140749368041524),(664,68917036291753589344641032),(667,15034138720),(670,125358687854692),(686,30238717452295),(688,15436669071),(689,1130522268155822230),(692,140753663467707),(697,15235055668),(709,53330877685777),(713,118208171499572),(719,8117351107838478549137),(721,3910993502292410744876),(729,9445588738739604168756),(733,134152700723252),(742,824241202765029470),(743,118209782210612),(749,137454323204269),(750,1099008066215329886),(757,69823657410009289765150852),(775,1121500773101920308),(781,15436791910),(782,131957436039342),(787,123615100273534084885659652),(798,2028404386586195586886435954958342),(801,252565762797351157964002607108),(829,125906027847732),(830,17181663284),(831,73750526213171025289838616),(839,16577232948),(842,1008889885857587221),(843,131956026753228),(845,262472306053458114634320543810),(851,136904298946775),(868,684629065969598488),(869,9076829475107804356625),(880,1769950938648330244),(881,1787965337157812228),(883,1751958533056086060),(886,1842008532686258180),(887,8523368657784919023751),(888,56630687752217),(892,1080947480969256981),(897,3252503),(898,1008924524299870304),(899,136905372729440),(900,30240126918697),(907,3318049),(908,3350817),(911,3252517),(917,8855477610603995144304),(922,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(928,508963388110790697),(930,7969961827575153287321),(931,14499618272979467206722),(932,32040076413534073967444034),(935,1112516666678607924),(937,3350845),(938,8412152194057900466201),(939,6530877072654057218190),(944,3187015),(946,3252551),(949,14942340130748496445506),(951,14610298737421724516418),(952,534836343844368509610429292553),(953,55531511775284),(954,1204276),(955,140753864720546),(957,105014904504479),(958,3318109),(961,7895855035226115022873),(963,32946918338680239438708780),(969,1031448572636536884),(971,4990005140187388196233125818408968),(976,1107986125593870486),(979,304565289740626086699383488578),(989,2150158270771006118223683948429316),(990,6778748980),(1000,3911083585281550499844),(1005,1153053456673406992),(1016,122603130593312),(1020,123709420413014),(1031,238718270792998917),(1033,62128917176382),(1035,1040435979809554582),(1036,140753662918815),(1039,571993285661066193087746924678),(1042,62128917159968),(1046,131957302001805),(1047,132506520420404),(1049,968361341327933576),(1066,120956010930228),(1077,2150098844208105591415721020260358),(1083,22542538678277),(1087,1117012568181407864),(1090,67),(1092,15435964483),(1093,29139809804310),(1094,88255274414892394825711620),(1095,32989040254996),(1096,436871705521192977),(1100,29140346839060),(1111,15089733920108537126920),(1116,1823994134646661126),(1126,140748361293969),(1128,62129319977047),(1129,30240126869509),(1134,32989040255001),(1138,67077793439806),(1140,1040432130780577942),(1142,8523409190178344132761),(1143,84122774044758),(1147,118209782366367),(1148,463926290647785513),(1150,9076811512392851906713),(1159,30240126828564),(1161,30239925592079),(1162,7382458423),(1163,120960037789850),(1165,477415099498610732),(1166,140753663467740),(1168,17181802675),(1170,262470492037476332793191841836),(1179,62129319952446),(1181,999917878962077875),(1185,4990047236500343860770863308939272),(1189,6308741171),(1194,8523220009856735060113),(1198,548917),(1199,1433767),(1200,118757524570245),(1202,12027736550504988786756),(1205,50581561843732),(1209,140749770604689),(1211,32989040255012),(1213,7932901679850289528979),(1218,59380406648900),(1221,105015642619928),(1225,454892702644117542),(1229,62128917299292),(1235,454893802491289620),(1239,62128917282848),(1240,3911115110478472429574),(1242,43985163067417),(1245,508960090515251217),(1246,6778748948),(1247,1026920776773058580),(1248,55531511652377),(1249,9445854489604888641688),(1253,6862963503626974273679),(1254,6308716599),(1261,38487470710809),(1268,43985028718597),(1269,67077793488945),(1270,62128917102600),(1271,508960088904769561),(1272,8117364618637360636044),(1273,30240126828569),(1281,29140413874201),(1287,508967235126427693),(1288,6510231629),(1289,17181843601),(1290,12282364063),(1292,22542136057876),(1294,508929300431577105),(1298,102266460979345),(1301,62128917299232),(1303,22542136057878),(1305,477432143270805510),(1308,936845491127328910),(1310,7748434239112925577363),(1311,72543814246061062355009672),(1313,1126034062630944973),(1315,9194569798),(1325,26391030841369),(1329,454896551270432809),(1330,67077793439838),(1336,14765211781),(1338,132506655170724),(1339,140752521527350),(1343,8191322758108935544991),(1344,32946918338680238968946732),(1346,495452588557656105),(1347,4888607949871806898032869779841159),(1348,16106971203),(1354,1787965337627672585),(1359,16644751480),(1362,8523251546599468048471),(1364,4501460462632102674469),(1369,62126970511368),(1370,62126970707985),(1371,104466088214673),(1375,1008885488952279121),(1377,7248601189),(1378,614083549412826601206813065336),(1383,53330877554705),(1389,140752589619405),(1390,8892371100950437871782),(1396,140749770522648),(1399,96768567296159),(1400,999899734335545494),(1406,55528894308372),(1407,134702926618783),(1413,53327991848977),(1422,131956495745078),(1426,8191286718314182787217),(1428,16175112412),(1429,62127776047141),(1430,62128917086216),(1435,9076766473646993752159),(1440,17181311039),(1441,508963389520142377),(1442,25994340335139282386731012),(1443,6510305342),(1445,454896551404675113),(1446,463901001746030614),(1449,7584178256),(1450,6510313551),(1452,15053020599040051101762),(1453,454892702778163205),(1454,69521499201579596099428377),(1457,12818792542),(1459,100616455315609),(1460,508963389050380329),(1464,1116994974048518160),(1465,1153058409375604951),(1466,508963386433019926),(1472,1842008533156143110),(1473,34088551653395),(1474,26391030824985),(1475,9150589481488032718968),(1477,4169419068205819101221),(1482,67076719501344),(1483,9150553421901131186296),(1485,55530706247705),(1486,118209782268051),(1489,990910675546194053),(1490,140753663148177),(1493,247720521641435143),(1499,6778749019),(1500,594282553745472044725884289164),(1501,33853833920188962826453008),(1502,277330607363507519032045912080),(1505,548905),(1506,972895723387936791),(1512,56631425687559),(1515,131957436039359),(1516,1026904284635504661),(1522,8892262985418564313228),(1525,8892371093253319286929),(1526,972895727683575944),(1529,1008890439170834528),(1531,14610298741271156064322),(1532,1080987069898653895),(1542,1112515566226948150),(1544,120960037585041),(1549,262472306053440095837630251028),(1551,144296838723706290810476723457673614475268),(1554,55531511422981),(1559,477415099498610725),(1560,55528894308377),(1563,60480052191239),(1564,17181368479),(1571,109408789782566),(1572,122602056810576),(1575,1843309),(1581,9003056068993060839629),(1582,508966138433347621),(1583,136905708413157),(1598,120956950569100),(1601,62126970576913),(1605,6376087572),(1607,7181492262),(1610,29139809861657),(1611,7584096323),(1612,6174449683),(1614,74961665957369358775943318),(1622,9076798002144061571207),(1624,16711876823),(1625,609139043437913678975786860679),(1636,123709958095064),(1640,140754267545829),(1649,84122706968597),(1651,7932955736241568268438),(1654,33539064520742),(1655,126457663250599),(1659,137455329968221),(1666,56631627259945),(1668,262470492037476332793527459884),(1673,62129789599789),(1689,123157584150624),(1709,131951059804241),(1717,62127776063527),(1718,16175079600),(1719,279807698028289527123580387394),(1725,32989308690457),(1729,1116976830227726456),(1742,62129789739056),(1745,121509860540440),(1751,968389931113570457),(1765,968378385771577497),(1777,463904850171043881),(1780,463901001410486280),(1784,62129319977008),(1787,29138736037896),(1789,6778667028),(1793,62129789829217),(1804,140749770719391),(1809,67077122302031),(1814,13745371897864),(1817,53331481591816),(1822,62129319952422),(1825,463901000940683289),(1826,62127776325680),(1828,43985028849689)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2685111 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4443d82231011 0x1aca111c23f0a1a 0x1a940c48aff019a 0x152c0698bf6819b) (w 0x22f428888971196 0x143c68486c481a7 0x291c51f42918a22 0x1804148843f079e)) (q (w 0x2a463e429185e6 0x186451f887f06e6 0xa44462822705a2 0x3340f48289016e) (w 0x1434020877b0652 0xc1445e88971196 0xbcc45988cf08fa 0x15540e080130f9a))) (q (q (w 0x20240f080d308fa 0x34e45988cf021e 0x28540668af107d9 0x148c404838d02ae) (w 0x28ac46741e98026 0x202406487cc844f 0x21ec0f482270382 0x326459850d01a6)) (q (w 0xe3450a80cd0755 0x88c06440cd8026 0x2d62064c23f0fda 0x152c2968bf70676) (w 0x28c09140d38a22 0xa0409989f10b3e 0x4ce0098ab70732 0x6c409180350549)))) (q (q (q (w 0x167c05381a7030e 0x1f34099838f0ef6 0x143440480d31376 0x4c3f688971196) (w 0x152c50c87ec81a7 0x22cc06487ed021e 0x9040d24123847e 0x1acc13f866709de)) (q (w 0x20240ab812d016a 0x26ec3e686890cf2 0x69645987ed119e 0x48c0d28afd1179) (w 0x233c06480d310f6 0x22cc3f6810f0a1a 0x22c10b40c9847e 0x2024045c013086a))) (q (q (w 0x143406480d38da2 0x4c40c40c9847e 0x69634282c48247 0x1f320d8c25914fd) (w 0xec43d40db81b6 0x158426f41e98056 0xbbc40b42238372 0x89e50a838d02ae)) (q (w 0x27a211fc1e90191 0x4c1bc4259877e 0x14e456d801484ff 0x1b6427086a71992) (w 0x326064850d047e 0xbf434281450331 0x8fe06488090333 0x8741778397039d))))) (q (q (q (q (w 0x7840a282af002a 0xb8c24442818026 0x19e42fb821d05de 0x66c062421d8026) (w 0x116424c81b901fa 0x8745c3887f0502 0x7840a286790eee 0x3160098d830236)) (q (w 0x122410ec5f7170d 0x2bbc3bd82e3039e 0xab408d80c503ee 0x19e4064850d028a) (w 0x8fe11f88090026 0x74021829b0415 0x7626f845719de 0x1772105c6670cba))) (q (q (w 0x1804359820b0a46 0x1040568bb88417 0x1dec171818a8503 0x745c3828115de) (w 0x177c10586530cb2 0x360c0b883c90aee 0x51406682ad0236 0x171428683bd119e)) (q (w 0x22f446285670192 0x7611f88090026 0x69441681b3034d 0x199432b866b0d66) (w 0x2fc05e861d0b5e 0x5c411683e500d6 0x14340a282ad1b06 0x7440486850192)))) (q (q (q (w 0x2446c1401d847e 0x1ae4048bed0616 0x5e200ec0c9003a 0x2f63008de306fe) (w 0x372c334895f0269 0x2f443d838d11ee 0x143400e80c9119e 0xa7a05ec0131166)) (q (w 0x41c10381cf043a 0x1f32066c0130cf2 0xf1c2158377156a 0xe6406683b7007e) (w 0x233c2b581450a1a 0x3360648d830236 0x6945c381b5122d 0x3343bd85db0cce))) (q (q (w 0x4c064850d1b06 0x17dc2fc827a819b 0x20cc0d4803d0066 0x4c06481450a1a) (w 0x7405e88c5019a 0xe3c2cf40339012 0xca43e6810300ee 0x233c28683050692)) (q (w 0x2f600980c903ca 0x51405e812910f5 0x341446280c90a1a 0x7401988bd1012) (w 0x45a00ec50d01a6 0x72019c4e30db6 0x23b200ec0c90742 0x33640480bd8026)))))) (q (q (q (q (q (w 0x76064811d0039 0xe0c4898d6b0575 0x28c04a83ee8193 0x2e40df8b9701a7) (w 0xd40d5410785e6 0x135c0d481a7172e 0x41c43f81110152 0x1043bd8c4905e6)) (q (w 0x7842ab81c10f9a 0x233c23e801d1012 0x1fb427780131166 0x2fe42778ac4806b) (w 0x1dec1528a39012a 0x1f3417980b9020e 0x11f42a085570382 0x22cc467801d1012))) (q (q (w 0xd429082e10fda 0x6244e540358026 0x41c5388095147e 0x4c3bd82f30bd6) (w 0x26bc0e087cd0082 0x1544291803509de 0x1fb4467880908fa 0x34a020c01d1166)) (q (w 0xb840e087cd05e6 0x13bc02089af0bd6 0x202423e85510a46 0x1fb445988cf003a) (w 0x67201ac013006a 0x28540ab82ef05c6 0x74c01a40418d12 0xf7c0e540359012)))) (q (q (q (w 0x1a142b584d50b12 0x1141ae88e5118a 0x154420285230ea6 0x225c465801d16aa) (w 0x76c1d488bd08fa 0x12841db83b91406 0x12ec3278647093a 0x13bc618896b096e)) (q (w 0x74087880903c2 0x1fb401a88b3119e 0x25600988cc808b 0xdc0c482630511) (w 0xbb40ad809d0342 0x123c05485ef00ae 0xde00982ff049a 0x2f9434284cd0029))) (q (q (w 0xe643bd80a705f2 0x49401b8b8709ae 0x20243e682ff1116 0x30c445e8c950382) (w 0x22cc022803509de 0xfe201ac0130fda 0xdc426a403780aa 0xb8432e8667076a)) (q (w 0x17b41f5891d19a2 0x7a401a40458026 0x19bc0308ce6806b 0x207a02ac56114fe) (w 0xa2202bc1bf0362 0x4c3bd40618026 0x34e00985b2813b 0xeca083c0131449))))) (q (q (q (q (w 0x4c26941118026 0x4d60098ab6822f 0x2bba0adc0130911 0x4c1c841798026) (w 0x67600989728317 0x23a20d2c0130b3d 0x4c4aa41a78026 0x6c600985ea8357)) (q (w 0x27c20d9c0130669 0x4c3ab41b58026 0x79600983ea8397 0x3f2006c0130019) (w 0x4c02f40fd8026 0x73e00981ce80bf 0x822033c01300cd 0x4c00f41e98026))) (q (q (w 0x4e0098438803f 0x6fa103c6db0245 0x40401a405580aa 0x12a40c382228413) (w 0x66c1f7420b828a 0x2fc24c81b90396 0x20cc05fcd83055e 0x5142a0820b012e)) (q (w 0xb8c0bc419b806a 0x3142fb81f702b6 0xd4170887f055a 0x25a062c67903c2) (w 0x19840a28833147a 0x5c405f415b8cc6 0x5142a0819b02b6 0x40c4de40bf806a)))) (q (q (q (w 0x31415688bd0337 0xd400e80bf05c2 0xbbc04e839c817f 0x2fc40440c58746) (w 0x37c205fc03500d6 0x4d43e641f785b6 0x148c0dd818903ee 0x21ec6f1855106fe)) (q (w 0x22cc104847d003a 0x312402a41bb919e 0x11f400e81bb071a 0x22cc46280bf0412) (w 0x360a02ac809119e 0x2fe4658103030a 0x5ec0bb8115012d 0x1ae0358034822b))) (q (q (w 0x21fc32e866704ad 0x7942f68cd1170e 0x5de368826703c2 0x1aa02ac0ff00a9) (w 0x3fe01a805509c6 0x20240a2853b06dd 0x51c43d8de306fe 0x3fc01a805509c6)) (q (w 0x8b42324055918a 0x12a404b88331b06 0x21fc1ef84df0cd6 0xd402a8685170e) (w 0x14840cd82ac81ff 0x7840cc88bd01fe 0x202401a8055003a 0x10a07fc0350202))))))) (q (q (q (q (q (q (w 0x10e0b88d83045a 0x6840dc80ad170d 0x19b41f08061103e 0x634404818712f6) (w 0x25c04880990952 0xbd4021868502e6 0xd402a830300d6 0x10e07f80350202)) (q (w 0x21fa035c34d017d 0x162426f85f707be 0x148c0ed83b7093a 0x154419484bb096e) (w 0x15ac1828685003a 0x11f40e8867900aa 0xd6c45e4091897a 0x3672048c01d0122))) (q (q (w 0xb6c23e85510d7a 0x7403580770f9a 0x2441bf803508fa 0x2e1a035c8cf03c2) (w 0x4a409a80570a42 0x13046d7831704ee 0x1ac43d838d11ee 0x51401a88b300aa)) (q (w 0x15e02180351012 0x22f45f580af0f99 0x99c0f0817710fe 0x22cc01a814500aa) (w 0x10e40480570086 0xd402180cd00a9 0x3144e087ce806b 0x1b3409880c50ffe)))) (q (q (q (w 0x10e01a801d0d02 0x252020c041100d 0x1cc6f140558d9a 0x1543e24057860a) (w 0x1ee202ac0c31002 0x1b3461c86cd012a 0x1fdc0ce87b080d7 0x35ba035c6cd00d6)) (q (w 0xee432384a11c46 0x15430084bb096e 0x30c618847d1112 0x1f6202ac10f1122) (w 0x2e407e407795d2 0x1f8c023839f0346 0x1f3c3d7837f0a46 0x7dc6f185511a0a))) (q (q (w 0x1f94366807708fa 0x138402a86730186 0x8440748248808f 0x704200806a80ab) (w 0x224c463808902de 0x1fac37c80c31186 0x15c53b4047808e 0x1d0408788ad0d9a)) (q (w 0x15e27080c31156 0x1b34110819d10dd 0x1f04455810f115a 0x30c3f080570902) (w 0x10c02384e11162 0xd200ec035003a 0x26f200ec01d1962 0x47400e40438d2a))))) (q (q (q (q (w 0xd4164801d806a 0xd0c61888b4808f 0x22dc20040578186 0x2f6418e8a1880d7) (w 0x284c12740778fc6 0x100203bc077015e 0x317c03b4091910a 0x7436b80470d02)) (q (w 0x22140354077806a 0x1ae30f80570712 0xdac618827f10e1 0x1f8a035c5bd00d6) (w 0x16f402b806b1a0a 0x22b4048886e80af 0x30c12184291156 0x246618887080d7))) (q (q (w 0x1ae035823b06d5 0x15c0358b730fc1 0x7401a86d700ee 0x7601a811d008e) (w 0x18640334035953e 0x8ac0b085a704ee 0x11e2b582fd0d0e 0x44202bc2ef00c1)) (q (w 0xd52033c08d0126 0x69c343838d01c6 0x1de205891a80d7 0xd42035c14300d5) (w 0x4743f5408d8452 0x25609d81148127 0x7401a8009036d 0x1b8c01b8346803b)))) (q (q (q (w 0xe0c39a80ed152a 0xc1406b847d06ea 0x42c23e840b110a 0x4bc27f4035820a) (w 0x9b410f8cec806f 0x1d2c370837b0e4e 0x221421e812b024e 0xca45ad80af8526)) (q (w 0x32205fc30500c6 0xd40398305056a 0x2294450847d06ea 0x740038305006e) (w 0x12840a0403591ba 0x6c425c84770a46 0x134011802f04b2 0x2fc44d82930ffa))) (q (q (w 0x22b400188dd1406 0xd445886951156 0x1a2c2778885060a 0x443ef4023803a) (w 0x7401187e10006 0xbe04282448047 0xd60768e3317ed 0x229406b8c2f1405)) (q (w 0x86437888dd000e 0xde00e840d060a 0x41460f829518b9 0xc144bb8327005a) (w 0x86409b40c9910a 0x9bc3008915060a 0xc1410c88850e6a 0x3363008915186e)))))) (q (q (q (q (q (w 0x33406bc28f141d 0x180410c89150192 0xc1401b88b1115a 0x1c3ef40378046) (w 0xdc3f587e111a2 0x4e2011c01d0046 0x14ac0b583f9009e 0xc9c184894b152a)) (q (w 0xde381847d192e 0x2cb40e082dd074d 0xdc0828a951c66 0x1cf45a388130ed6) (w 0x1ce439d86e70b46 0x18ba01bcc970e6a 0x2d142ba8b0b05ba 0x1d8c39f847d12ca))) (q (q (w 0x35ec01b40c98dc2 0x181c29686be81c7 0x18f423c840481ff 0x414192802d0dda) (w 0x15d4540402d864e 0xc940168075165a 0x380c293852d0c92 0x38c30484c907fa)) (q (w 0x2272071c47d192e 0x1c44f886d008e 0x178c2bc4047803a 0xc943268009008e) (w 0x38e23e80e31656 0xc603f80311659 0x5ac59680f11551 0xb745c5896480ff)))) (q (q (q (w 0x1dac3b787430eca 0x1fc0b280f30776 0x325c06480bb0382 0xc4303860908fa) (w 0x13c1fc407f8652 0x1fc023404f80ea 0xd741af8361168e 0x102c004891b0d42)) (q (w 0x182423e804f01c6 0x1c6c3b08964808f 0x1fe3c381ef084a 0x1fc23c857501f1) (w 0x14b432483290062 0x246c26483fd0a4e 0x11f42058c970012 0x38c02381bd1c06))) (q (q (w 0x89c4034047821e 0x230c43c8009114a 0x11e2068023008e 0x1d61eb807507f1) (w 0x299471185270059 0x53c01b86a1060e 0x11f403a86011a26 0x18040a78d13046e)) (q (w 0x104452402d88fa 0x1034016887907a6 0xb601180471512 0x22ac29b82270ff9) (w 0xde016802310de 0x148c1068c4703d9 0x23dc0ab85cd06a2 0x1ff4020c601071a))))) (q (q (q (q (w 0xdc4588537008f 0xb6011802d10de 0xa8c55280a50fbd 0x1f6411587e11316) (w 0xb43f28023005a 0x1f6402087ce806f 0x1f8401b88d10fbe 0x8e011802d0fd6)) (q (w 0x2f0c51780351455 0x152c01c402d8112 0xd6206840f005a 0xd44e6810f026d) (w 0x190a01ac40d004a 0x14b400d80511706 0x6941c781328037 0x273428681370206))) (q (q (w 0x1fec3df801b1336 0x11f44f78003006a 0xb40e08bc3004a 0x8c00e840d081e) (w 0x600e868b0002 0x7200dc1571939 0x152c26240118022 0xd8c64c832703ba)) (q (w 0x9640278b450612 0x2f0c004810f1116 0x325419c802508fa 0x60008023081a) (w 0x9600480111149 0x3844cd40018002 0x10044f783cf08fa 0x6f453140359786)))) (q (q (q (w 0x149c4928787060e 0x380c6898425006a 0x1d045968bc30c02 0x27bc1e7808908fa) (w 0x940118001081a 0xee42368c1a8003 0x6c1e589db136a 0x22b45e1868b0a46)) (q (w 0x6e00e85370012 0x234c46e833113e5 0x21ba012cbc3060a 0x71c38880250482) (w 0x22b444581250ffa 0x14dc34282bf0f82 0x7464a88b11156 0x1772012c0010046))) (q (q (w 0x14343fe812d0036 0x13bc072810f096e 0x22a433c86cb0f82 0x18044378c310d12) (w 0x1a2c29b80250802 0x22b445880231786 0x115a000c01d0002 0x443ef401b8a82)) (q (w 0x600087e10012 0x2372011c6851819 0x9c087804d017e 0x316c07d8014804b) (w 0x19e42b582fd019e 0xec627831e804f 0x5429c8252806b 0x9c0e480cf0bee)))))))) (q (q (q (q (q (q (q (w 0xd433c856b05fa 0x8c369803b10e6 0x6bc4ae8001004a 0xac00240258002) (w 0x1b4c22281cc804f 0x401580230076 0x9c01281af003a 0x1e9c49b40238002)) (q (w 0x2c4143846d08ee 0x126c1954025829e 0x168c36040359132 0x8dc1938649060e) (w 0x151c0128601019a 0xd2012c10f003a 0x180401280d7021e 0x960118a890002))) (q (q (w 0x16641f883411bed 0x145a984030d82 0x942ea85d10ba6 0x8e00e80030046) (w 0x72012c2e300ad 0xac58e40358006 0xd4a011c0230002 0x601180010056)) (q (w 0x7045ad8a751151 0xc14042816f015e 0x243c0ed8063111e 0x70423f87968047) (w 0x22ac003889e806f 0x1c3df4039803a 0x2272026c01d0f82 0x7400380bf14ea)))) (q (q (q (w 0x10c2868434809f 0x29d45d288a9013a 0x402787fd0da2 0x76c026810f0072) (w 0x43c46e89f30046 0x21b2011c0010072 0x74011886f000e 0x26fa021c02b0047)) (q (w 0x43c1f3850d04be 0x151c021887308de 0x8e000861f0046 0x8e01180530001) (w 0x9c021c0071159 0x8e00e80231142 0x8a026c679033d 0x4444f40238012))) (q (q (w 0x13c0bf88aa809f 0x8341e58adc809f 0x76c1db824713b6 0x19e42f68a75078a) (w 0x441b540578112 0x13c011800100ae 0x18c02684ec80c7 0x13602780230002)) (q (w 0x15c07b803b0121 0x4027804d035e 0x1fda011c0090046 0x21401b404d840e) (w 0x13e003801c806f 0x32c5aa828b04e9 0x22c1cf850d013a 0x8c00086d105ea))))) (q (q (q (q (w 0x43c0fd4057910a 0xe7c286843f06fe 0x784133808b002a 0x15c44d86d105ea) (w 0x1c3fe40578002 0x15e00e80570ff6 0xbc368819d0f7d 0x4003810f032e)) (q (w 0x3862031c057003a 0x1b443fe886f05ea 0x15e000805700c6 0x7402b80431141) (w 0x417a8d6c8087 0x1002021c0350086 0x246a02bc215191e 0xcac18380e91132))) (q (q (w 0x18e0f1880f170a 0x8dc48d858f09f5 0xd8c078832703ba 0x5ac0318b450612) (w 0x1545e18057000a 0xc9a031c3d70112 0x2f445dd864d04fa 0x13144354075885a)) (q (w 0x22645c2407580ea 0x153403a407f83ba 0x28640178063136a 0x15c002807f02d6) (w 0xbe04480551786 0x21ac193864d17a1 0x182c60d827c80eb 0x1d401782371236)))) (q (q (q (w 0x1fc02b800500aa 0x10745e1808902d6 0x187c03189db136a 0x43c02180230002) (w 0xa4c4874005806a 0xc643d04023911e 0x1f3a017c68902a2 0x1b6c00280010246)) (q (w 0x1f7c00080110fc2 0x342000c035000a 0x20c0e082db0906 0x9e01388ac800b) (w 0x2da45a68bc51509 0x25c4b080208087 0x15e08a813f0292 0x2031c1d50039))) (q (q (w 0x18c000872b0066 0x1d401988c280eb 0x1ff2019c0630002 0xce01988b103a6) (w 0x15a03ac7f90039 0x18c000807f89c6 0xf940fa8020810b 0x25c17781c504b6)) (q (w 0x2e740d3866d17ae 0x52c22f82df1b96 0x502045c0010456 0x12741dd84a1166e) (w 0x2fcc0118dfb07ca 0x1a1445680010206 0x26455987c08047 0x8c0b9409180da)))))) (q (q (q (q (q (w 0x1c1400040238002 0xef404880230133 0x22ac454808b10de 0xcc30f8063010a) (w 0x15c00040238002 0x403f80748067 0x1ff406e817880af 0x22ac17e88b105ea)) (q (w 0x1ff2031c0570046 0x22ac031861f0332 0x40118057074a 0x15e00e80030047) (w 0x45404a811b11dd 0xc031c5070002 0x15c2a3868b09d2 0x15c003801d0b1a))) (q (q (w 0x18a02bc01d0b1a 0xd43fc868b09d2 0xce0198035803a 0x82a027c04f0069) (w 0x56c04b852103ae 0x4dc0818ce3055a 0x4456803500ae 0x22c430089150ffa)) (q (w 0x138c04c87fd03a6 0xc1410c80010066 0x13c01a84bd0046 0x13c03f886e8047) (w 0x8e01a80010046 0xe419180471161 0x1c0118057097a 0xd401984e3003a)))) (q (q (q (w 0x180402180078002 0xce00887fc8047 0x6201ac0010742 0x40a28de306fe) (w 0x444554019800e 0x41d080190073 0x444584019806a 0x8e00080230742)) (q (w 0x401183a10071 0x138c01940238032 0x4a019c0010046 0x1f0459280b70166) (w 0x19e429180d9037e 0x4445888a91c7a 0x8546f188f906fe 0x138c00e80070d16))) (q (q (w 0xe2009c001028a 0xcc009800109c6 0x21ba009c0190046 0x400983a10022) (w 0x661ef87448027 0xe8445881e71151 0xce36882028047 0x41d080231162)) (q (w 0x8e0088013000e 0x1f0401e82db0a61 0x6a4608806d0876 0x273409b810302ea) (w 0x68c5d181b10a46 0x12f400380270e12 0x441d080230c3e 0x5142668019002a))))) (q (q (q (q (w 0x4c3428001006a 0x2fcc08380168033 0xf435280a902e2 0x1b2c2fb86b30f82) (w 0xe8400e80070cf2 0x187c0d180150002 0x2ad405487c0804f 0x9c45483bd068a)) (q (w 0x41d08007002a 0x27407e8406804f 0xe659280b900ce 0x36455a83bd1151) (w 0x196425480390f82 0x9c1ef854109be 0x74003868b03c2 0xd40a280130d0a))) (q (q (w 0x4400083a10046 0x8e3fb80198032 0x8c00880bd10dd 0x4e00080130032) (w 0x6ac1ad81eb0f81 0x104455806b0a1a 0x36bc47e80111a66 0x740038035071a)) (q (w 0x4600080130d12 0xec430d8b411bc5 0x4400386d103ca 0x4c019853c8027) (w 0x740cb8007114a 0x4e00e80030022 0xa41668511010d 0x57c0058051168e)))) (q (q (q (w 0xe940098197000e 0x4400e88a10002 0x9cc05089ec8033 0x25dc0ee82830ee2) (w 0x1cc03b81030212 0x11f427480190702 0x4c182815f0016 0x1c2446988a1074a)) (q (w 0x74003868b032e 0x1da00cc0110002 0x269c0e8838108fa 0xe9400980191696) (w 0x65c38488a10002 0xc00e80070022 0x7400887f9003a 0x14c009c01d0006))) (q (q (w 0x8e00881ae8033 0x74003868b01b1 0x4433c8019114a 0x4f4128821a804f) (w 0x6b427480010022 0x229400e868b004e 0x9e00880130032 0x264c283820d16cd)) (q (w 0x4c008800705b6 0x6241c340018002 0x141c1c681350d4a 0x9c29e8001035a) (w 0x4c00e8019114a 0x7400180230022 0x114a003c07b0003 0xf745b440118002))))))) (q (q (q (q (q (q (w 0x1f7a009c88516ea 0xf4200cc001083e 0xa345de401d8002 0x390c6f48055191e) (w 0x4a011c089042a 0x1c2009ce430062 0x1994000850319ee 0x19fa013c5ed0566)) (q (w 0xbd40ec825d00b6 0xbec1258503003a 0x204075401d8002 0x85403e82471466) (w 0x1a742868e230002 0x76c1f1891d0fca 0x1f9c41786d10762 0xb1c00e85ed000e))) (q (q (w 0x1ec3ef401d8002 0x39c08640298002 0x8545ba8a3310ee 0x2d2018cb55085e) (w 0x114419781931b46 0x180431485df0f9e 0x13bc0be847d0fca 0x1fac2a385030496)) (q (w 0x40038029003a 0x14b42a48d6e8067 0x6c201ac60116d2 0x1c643e781c30fe2) (w 0x1f943f3802916b2 0x14b430382348073 0x144401a88550072 0x140c2b6850d0a1e)))) (q (q (q (w 0x24ea01ac0010f5e 0x215419981a307be 0x814000800f0d92 0x1f9429187cf0362) (w 0x1ebc01a80311336 0x1fac01984ef01b2 0x140c00e80070fce 0xa41638547110a)) (q (w 0x1ec3f640318002 0xcc00180308067 0x92c01340318002 0x11c2013c00105f6) (w 0x224407687bb17ee 0x2ca2019cbab09ce 0x63c20240358a1a 0x12c3208b810c2e))) (q (q (w 0x155c5d58b9508d2 0xc0426a403986fa 0x141c3d88523091e 0xdfc1c786c30a12) (w 0x199c32e81c1073e 0x1b441f186a30d3a 0xdc011403d8002 0xf401c88a1117e)) (q (w 0x1974333869d0d46 0x15a41f184ef00c2 0x79436882010762 0x9c01a85ed105e) (w 0x187c0af85470012 0x9e0008031110a 0x15a4030826b0fed 0x20bc0f286d10402))))) (q (q (q (q (w 0x52013c001004e 0x13bc1b285631486 0xf940e58455013a 0x2cc28181e102aa) (w 0x414c88550042 0xde00080ee806b 0x16422d878302dd 0x96c277806d06e6)) (q (w 0x151c00f822505fa 0x3d4000824b02be 0x176c00fc06105c6 0x19a433782eb0626) (w 0xcb4197868f0206 0x92c00485030a1a 0x1e4c00f40398002 0xbac18984bb076e))) (q (q (w 0x1a3c2b981030cde 0x140c01c832d065e 0x7e000824b0012 0x1f2c12c81c10065) (w 0x231c288850f1ab6 0xd401188c28067 0x22944038033018e 0x151c0af850d0012)) (q (w 0x8d430389b08067 0x105c0b5854b024e 0x392412c84b3005a 0x143c286808908fa) (w 0xcc20680010a06 0xce1be83c0805b 0xf7c0d8893b02d1 0x1840d185410462)))) (q (q (q (w 0x11542b580350d0a 0x1f2c01181071186 0x13bc11780330382 0x22944038b55006e) (w 0x57c2a38503118e 0x7a011c0010012 0xe60188027045e 0x1c7c3b284f51119)) (q (w 0x2d54009825917ee 0x22423e899b13da 0x8c004856d0072 0xc4013801f005a) (w 0x9c2068001110a 0xc40af83fe8027 0x4e0098547004e 0x2a7c36884ef0089))) (q (q (w 0x233c018815f0a8e 0x644221401f8026 0x140c32f866d0cd6 0x12011c0010b26) (w 0x1628681a9013e 0x17406d80a90369 0x136c2918b8705c2 0x11440aa8cad0326)) (q (w 0x229c2a3815f09de 0x187c0be868f0012 0x92c281832f0cde 0x7c01888090002) (w 0x1aa442a40278026 0x6fc0118b970b12 0xa7a011c0010a06 0x8c5c385f70a42)))))) (q (q (q (q (q (w 0x5e2011c0010a06 0x22443e68b7108aa 0xb60008809006e 0x2e5c04e8b8706dd) (w 0x28c05380a9006a 0x143400281a90f9a 0x229c01681031012 0x151c0af84ef0012)) (q (w 0x14845fc893a800b 0x15440d480df0a46 0x34c05b8023007e 0x2dc422a809d00c2) (w 0x19bc13c81c10f9a 0x13bc28183330cc6 0x401b854702be 0x2e5c62481ce8047))) (q (q (w 0x8c1008205013a 0x20240168103000a 0x11f430f8009114e 0x7c01880270002) (w 0x7404940058026 0x113c1964013800a 0x1b5c34089c2803b 0x151c2de8001067a)) (q (w 0x7e009815f000a 0x224400081030865 0x1b3409888070fb6 0x7c00481b70d02) (w 0x72009c0050026 0x92c17b80010a06 0x1b341d1401d8002 0x27200fcdf105a6)))) (q (q (q (w 0x1b340f883a30a5e 0x7c40080238002 0x1600980050186 0xcca009c001065d) (w 0x4196401f8002 0xb600084f6804f 0xc42018c0010a05 0x418940398002)) (q (w 0xfe0008204807b 0x15ca020c0010a49 0x42c940438002 0x11e0008772808b) (w 0x16ea025c0010a15 0x408b404f8002 0x14e000875480a3 0x19ea02ac0010c1d))) (q (q (w 0x433e40578002 0x16e000868e80b3 0x1dd202ec0010e9d 0x40d940638002) (w 0x1ae000823280cf 0x12fa036c0010f25 0x404d40718002 0x1d6000826480e7)) (q (w 0x1ef203bc0010231 0x42e7407b8002 0x1fe00080f480fb 0x20ba040c0010241) (w 0x412540858002 0x17e000805e810f 0x7ca045c00103f1 0x40ca40918002))))) (q (q (q (q (w 0x25600081e88127 0x56204bc00107ed 0x40ff40998002 0x27e000817c8137) (w 0xb1a050c0010619 0x422840a38002 0x60008162814b 0x29e00280070fc1)) (q (w 0x1d4038861500c1 0x1c601580a680c3 0x21a03ac393096d 0x22c404281db1c86) (w 0x52038c00500e2 0x1a9400886b30862 0xda434283c500c2 0xc4004889b0bda))) (q (q (w 0x1c4455856b000a 0x82008c0051162 0xac00840618102 0x7e01f801e8023) (w 0x1443c804d10dd 0x2afc31440118022 0xa7c04e85df026a 0x12dc1db850d00da)) (q (w 0x18043fe80e50972 0x27c00e88ab09de 0x16c0098103007a 0xc40438043004e) (w 0x29c0af80050022 0x192c03a869a803b 0x2a142cc8c8b088e 0x2dd4000860116d2)))) (q (q (q (w 0x1fc00f4001842a 0x15040c981b11276 0xc401a81a307be 0x1f0400088ab0ffa) (w 0x15b434584ef01b2 0x22b430f88850062 0x44053815f097a 0x1ff2000c005003a)) (q (w 0x1400088b30046 0x4600280690003 0x21c275805d01a9 0xe9400888b305ee) (w 0x2d72008c001000a 0x4400188b30186 0x14000889b082a 0x4600387ec8003))) (q (q (w 0x3912000c02b0001 0x157445c401d88da 0x7e38b81c71432 0x8e16c82d70e71) (w 0x71c328833f02d9 0x1f443b787150d3e 0x2cac0ef84770dc6 0x296c109820f0e72)) (q (w 0x224011801d170a 0x49c716401d803e 0xe0018010803f 0x21bc008c06b0fed) (w 0x24c000c0050002 0x53402b8020800b 0x1f400387ce806b 0xe00080030032))))))))) (q (q (q (q (q (q (w 0x30200cc0570129 0xc4025839903b6 0x400280670006 0xe400c88a48007) (w 0x29400080030852 0xc03380550852 0x57402740058002 0x15400284bd000e)) (q (w 0xc341805f00ce 0x17c01a80010062 0xe403380550d06 0x11c2000c0010006) (w 0x152c01940038a5a 0x82002c52d0a22 0x23200cc0630082 0x10400c818b02a6))) (q (q (w 0xbd40554019812e 0x8404580268063 0xbc010403380fe 0xbe04c80910116) (w 0x2b0c30089eb0c59 0x1fac3b1847d12ca 0x9a408982170e8e 0x604023850d0a22)) (q (w 0x1f9c3e783bd005a 0x444280070142 0x20940018d6e806b 0x704241860106fa) (w 0xe600087c3116a 0x22bc03780790509 0x11ec0018b5917ee 0x22140e083cd1376)))) (q (q (q (w 0x47c1348b628007 0x1ec42868005005a 0x200c1de8acf008e 0xf600088850ffe) (w 0x5e179808f002d 0x445d803900ca 0xfe1d688c28073 0x3fc0b387d11bf5)) (q (w 0x2cb400282590aaa 0xef403d847d04d2 0xb44428039007e 0x1240398271006e) (w 0x9540bc40058002 0x1acc0098cb30bf6 0x1bbc2b1866f0cd6 0x1434283e50362))) (q (q (w 0x64c0d180150836 0x1cc019800f02aa 0x16016804503c2 0x2442fa89210025) (w 0xb43688031013a 0x13bc002803c801f 0x1f3a002c007006a 0x182009c0a300fa)) (q (w 0x264017802700ee 0x3c1ff40278fee 0x1c002802700fa 0x1f040548016800b) (w 0x64c641850d002a 0xcc27783bd00f6 0x22a402281e1006e 0x3c45880070fc2))))) (q (q (q (q (w 0x1600080050ffa 0x2a1c04e809b0041 0x85c006826b00a2 0x11401686d104ce) (w 0x5e01b810703c2 0x8d2013c3bb1421 0x10fc29686071b46 0x2d0c23e802701f2)) (q (w 0x6043d780170fd6 0x2c3e783bd0b16 0x14c05080070fce 0x2612005c001005a) (w 0x4a00bc3c30bc2 0x400380530016 0x26c00d80208017 0x274028865d0cce))) (q (q (w 0x11401b800d071e 0x99c02c80150ffa 0x2e6a006c8b10da2 0x1c3f088a90842) (w 0x11cc31640138002 0xcec48a81c70046 0x1de43be86070e32 0x5628987490efe)) (q (w 0x188400e85651285 0x2e6c15f801f0c4a 0x273435f82610112 0x4c00a869f09e6) (w 0x2d0c45586850c3e 0x22b400387e1001a 0x4e00088a91102 0x20c50e801f0c4d)))) (q (q (q (w 0x1dbc38c833b038e 0xef40c14015880a 0x22a400387e10112 0x2edc00a401b8002) (w 0x4c61280170036 0x1f844568881001a 0x2c00088a9000e 0x1f43fe400d800a)) (q (w 0x14005800d10de 0xc1d787be800b 0x2294019802502f2 0x3143688063006e) (w 0x226c02988a10ff6 0xe00080050052 0xc43680190ff5 0x14014889b00a6))) (q (q (w 0x3c40440038002 0x2b404881fc800b 0x64c012869702f2 0x13bc404803703c2) (w 0x18c0028033000e 0x1fb40298003114e 0x400380031166 0x1ec00087fe8007)) (q (w 0x312002c2390a1a 0x1600180050d9a 0x284c1de858b0f5d 0x1c3f587e30dae) (w 0x1400080530002 0x1c1c45840078006 0x8f2003c0070006 0x14003861f0002)))))) (q (w 0x2400181b70006 0x4008802b0003 0x10076 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h14 h15 h28 h36 h42 h44 h52 h58 h59 h62 h63 h64 h78 h80 h92 h94 h96 h100 h106 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2685111 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3974 u15 15),(R u1 Z3 1),(R u1 Z3 1)⟩,Z927,(R u37 Z1880 37),(R u63 Z2811 63)⟩,⟨⟨(R u36 Z157 36),Z4085,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1066 85),(R u36 Z2030 36),(R u121 Z3028 121)⟩,⟨Z455,Z1231,(R Z2299 u173 173),Z3424⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u63 Z1566 63),Z2588,Z3752⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3998,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z962,(R u37 Z1908 37),Z2862⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4127,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1108 85),(R u57 (R u42 Z2070 42) 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z502 78),Z1296,(R u126 (R u78 Z2375 78) 126),Z3495⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2630,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,(R u37 Z1959 37),Z2909⟩,⟨⟨(R Z348 u69 69),Z4149,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1158 85),Z2188,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z543,Z1358,Z2426,Z3548⟩,⟨Z795,(R u36 Z1728 36),Z2688,Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1040 u92 92),(R u101 Z1998 101),(R u121 Z2937 121)⟩,⟨(R Z404 u80 80),(R Z1206 u32 32),Z2255,Z3319⟩,⟨Z566,(R u21 Z1455 21),(R Z2486 u80 80),Z3642⟩,⟨Z896,Z1809,Z2765,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3978 u15 15),(R u1 Z10 1),(R u1 Z10 1)⟩,Z932,(R u101 Z1890 101),(R u63 Z2815 63)⟩,⟨⟨(R u36 Z161 36),Z4089,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R u121 Z3041 121)⟩,⟨(R u42 Z469 42),(R u57 Z1245 57),(R u101 Z2317 101),Z3443⟩,⟨(R u78 Z647 78),(R u96 Z1582 96),Z2592,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4003,(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u37 Z1914 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z288 78),Z4133,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1129,(R u121 Z2106 121),(R u126 Z3198 126)⟩,⟨Z516,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2387,Z3501⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u37 (R u1 Z1672 1) 37),Z2643,Z3854⟩⟩,⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨Z370,Z4155,Z370,Z370⟩,(R u85 Z1168 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u126 Z3301 126)⟩,⟨Z547,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2437,Z3560⟩,⟨Z830,(R (R Z1762 u100 100) u106 106),(R Z2698 u100 100),Z3913⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4051,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1046 21),Z2011,(R u121 Z2941 121)⟩,⟨(R u1 Z411 1),(R u96 Z1216 96),(R (R Z2270 u100 100) u106 106),Z3324⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1462 21),Z2511,Z3651⟩,⟨Z901,(R Z1814 u100 100),(R Z2777 u62 62),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3984,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u101 Z1895 101),Z2829⟩,⟨⟨Z175,Z4094,Z175,Z175⟩,(R u21 Z1080 21),Z2057,Z3099⟩,⟨(R u42 Z479 42),(R u121 Z1265 121),(R u42 Z2340 42),Z3469⟩,⟨(R u78 Z654 78),Z1591,Z2607,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R u1 Z45 1),(R u1 Z45 1)⟩,Z981,(R u101 Z1936 101),Z2887⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4137,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1140 21),(R u42 Z2126 42),(R u126 (R Z3208 u94 94) 126)⟩,⟨Z528,(R (R Z1337 u92 92) u94 94),(R u63 Z2399 63),Z3517⟩,⟨Z764,(R u101 (R u65 Z1698 65) 101),Z2674,(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4031,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1022,(R Z1983 u167 167),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z379 u136 136),Z1180,Z2205,(R u126 (R u96 Z3305 96) 126)⟩,⟨Z554,(R Z1388 u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3603⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1772 36),(R u37 (R u21 Z2716 21) 37),Z3920⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4057,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1053 21),Z2020,(R u121 Z2945 121)⟩,⟨(R u1 Z421 1),Z1220,Z2276,Z3351⟩,⟨Z606,(R u85 Z1488 85),Z2548,Z3666⟩,⟨Z908,(R u36 Z1825 36),Z2792,(R Z3962 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3990,(R u65 Z26 65),(R u65 Z26 65)⟩,Z954,(R u101 (R Z1904 u69 69) 101),Z2851⟩,⟨⟨Z184,Z4098,Z184,Z184⟩,(R Z1102 u150 150),(R Z2062 u100 100),(R Z3103 u92 92)⟩,⟨(R u78 Z491 78),(R u121 Z1277 121),(R u126 (R u78 Z2365 78) 126),Z3475⟩,⟨(R Z670 u69 69),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4012,(R u65 Z65 65),(R u65 Z65 65)⟩,Z988,(R u101 Z1940 101),Z2903⟩,⟨⟨Z335,Z4143,Z335,Z335⟩,(R u21 Z1144 21),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u63 Z3226 63)⟩,⟨(R Z538 u15 15),Z1341,Z2413,Z3524⟩,⟨(R Z772 u80 80),(R u42 (R u36 Z1723 36) 42),Z2680,Z3902⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4040,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1034,(R u101 Z1988 101),(R u121 Z2933 121)⟩,⟨(R Z400 u80 80),Z1195,Z2219,(R u96 Z3309 96)⟩,⟨Z558,(R Z1392 u92 92),Z2478,Z3609⟩,⟨(R u85 (R u65 Z875 65) 85),Z1782,(R u101 (R u85 Z2742 85) 101),Z3924⟩⟩,⟨⟨⟨Z152,Z4061,Z152,Z152⟩,(R u85 Z1061 85),Z2025,(R u126 (R u121 Z2977 121) 126)⟩,⟨(R u65 Z440 65),Z1224,(R u37 Z2285 37),Z3385⟩,⟨(R Z615 u92 92),(R (R (R Z1523 u14 14) u32 32) u62 62),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3745⟩,⟨Z923,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u126 Z2797 126),(R Z3968 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3975 u15 15),(R u1 Z5 1),(R u1 Z5 1)⟩,Z928,(R u37 Z1885 37),Z2812⟩,⟨⟨Z158,Z4086,Z158,Z158⟩,(R u85 Z1068 85),Z2031,(R u121 Z3029 121)⟩,⟨Z459,Z1235,(R u101 Z2304 101),Z3425⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u63 Z1571 63),Z2589,Z3754⟩⟩,⟨⟨⟨Z35,Z4000,Z35,Z35⟩,Z967,(R u37 Z1910 37),Z2863⟩,⟨⟨(R u78 Z284 78),Z4128,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1109 85),(R u57 (R u42 Z2074 42) 57),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R Z509 u106 106),Z1305,Z2382,Z3496⟩,⟨(R (R u78 Z719 78) u80 80),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),Z2639,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4024,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,(R u37 Z1960 37),Z2911⟩,⟨⟨(R Z349 u69 69),Z4150,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨Z544,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2429 u127 127),Z3550⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u42 Z1729 42),Z2691,Z3910⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1041 u92 92),(R u101 Z1999 101),(R u121 Z2938 121)⟩,⟨(R Z405 u80 80),(R u96 Z1213 96),Z2256,Z3321⟩,⟨Z567,(R u21 Z1456 21),(R Z2487 u80 80),Z3644⟩,⟨Z897,Z1810,Z2766,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3981,(R u1 Z15 1),(R u1 Z15 1)⟩,Z934,(R u101 Z1891 101),(R u63 Z2823 63)⟩,⟨⟨Z162,Z4090,Z162,Z162⟩,Z1076,Z2051,Z3052⟩,⟨Z473,(R u57 Z1248 57),Z2325,Z3445⟩,⟨(R u78 Z648 78),(R u96 Z1584 96),Z2593,Z3765⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4004,(R u1 Z41 1),(R u1 Z41 1)⟩,Z971,(R u101 Z1932 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z291 78),Z4134,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R u126 Z3205 126)⟩,⟨Z520,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u63 Z2388 63),Z3503⟩,⟨Z761,(R u37 (R u1 Z1677 1) 37),Z2644,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4028,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨⟨(R Z375 u136 136),Z4156,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1169 85),Z2201,(R u126 Z3302 126)⟩,⟨Z548,Z1381,Z2439,Z3598⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R Z2699 u100 100),Z3914⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,(R u21 Z1049 21),(R u36 Z2016 36),(R u121 Z2942 121)⟩,⟨(R u1 Z414 1),(R u96 Z1217 96),(R (R Z2271 u100 100) u106 106),Z3325⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1464 21),(R u121 Z2516 121),Z3661⟩,⟨Z903,(R Z1815 u100 100),(R Z2778 u62 62),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3985,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u101 Z1896 101),Z2838⟩,⟨⟨Z178,Z4095,Z178,Z178⟩,(R u21 Z1081 21),(R Z2058 u100 100),(R Z3100 u92 92)⟩,⟨(R Z480 u14 14),(R u121 Z1268 121),(R (R Z2353 u14 14) u62 62),Z3470⟩,⟨Z656,Z1596,Z2610,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R u65 Z62 65),(R u65 Z62 65)⟩,Z982,(R u101 Z1937 101),Z2890⟩,⟨⟨Z331,Z4138,Z331,Z331⟩,(R u21 Z1141 21),(R u42 Z2135 42),(R u126 (R Z3209 u94 94) 126)⟩,⟨Z532,(R Z1338 u92 92),(R Z2404 u15 15),Z3519⟩,⟨Z765,(R u101 (R u65 Z1703 65) 101),Z2675,Z3899⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1027,(R u101 Z1985 101),(R u121 Z2930 121)⟩,⟨Z382,Z1182,Z2206,(R u126 (R u96 Z3306 96) 126)⟩,⟨Z555,(R Z1389 u92 92),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3604⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1773 36),(R u37 (R u21 Z2719 21) 37),Z3921⟩⟩,⟨⟨⟨Z149,Z4058,Z149,Z149⟩,(R u21 Z1057 21),Z2021,(R u126 (R u121 Z2973 121) 126)⟩,⟨(R Z429 u137 137),Z1221,(R u37 Z2278 37),Z3352⟩,⟨(R (R Z612 u80 80) u92 92),(R u85 Z1490 85),Z2551,Z3668⟩,⟨Z920,(R u36 Z1831 36),(R u126 Z2793 126),(R Z3963 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3991,(R u65 Z27 65),(R u65 Z27 65)⟩,Z956,Z1905,(R Z2854 u127 127)⟩,⟨⟨(R Z190 u100 100),Z4124,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1103 85),(R Z2063 u100 100),(R Z3104 u92 92)⟩,⟨(R u78 Z496 78),(R u121 Z1280 121),(R u126 Z2369 126),Z3488⟩,⟨(R u78 Z702 78),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4017,(R u65 Z66 65),(R u65 Z66 65)⟩,Z989,(R u101 Z1941 101),Z2906⟩,⟨⟨Z336,Z4144,Z336,Z336⟩,(R Z1154 u151 151),(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u63 Z3227 63)⟩,⟨Z539,Z1352,Z2415,Z3525⟩,⟨(R Z773 u80 80),(R u36 Z1724 36),Z2682,Z3904⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4041,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1036 u92 92),(R u101 Z1995 101),(R u121 Z2934 121)⟩,⟨(R Z401 u80 80),Z1201,Z2220,(R u96 Z3310 96)⟩,⟨Z559,Z1393,(R Z2483 u80 80),Z3610⟩,⟨Z883,Z1785,(R u101 (R u85 Z2745 85) 101),Z3926⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4062,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u85 Z1062 85),Z2026,(R u126 (R u121 Z2979 121) 126)⟩,⟨(R u65 Z441 65),(R u96 Z1225 96),(R u37 Z2287 37),Z3386⟩,⟨(R (R Z616 u80 80) u92 92),(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3746⟩,⟨Z924,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u126 Z2799 126),(R Z3971 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3976 u15 15),(R u1 Z7 1),(R u1 Z7 1)⟩,Z929,(R u37 (R Z1888 u5 5) 37),Z2813⟩,⟨⟨(R u36 Z159 36),Z4087,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1069 85),Z2045,(R u121 Z3039 121)⟩,⟨Z462,(R u57 Z1239 57),(R u101 Z2311 101),Z3427⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1574 u15 15) u32 32),Z2590,Z3755⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4001,(R u1 Z37 1),(R u1 Z37 1)⟩,Z968,(R u37 Z1911 37),Z2869⟩,⟨⟨Z285,Z4129,Z285,Z285⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z512,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2383,Z3498⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z1659,Z2641,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4025,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨(R Z352 u69 69),Z4151,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨Z545,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2432 u127 127),Z3551⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u42 Z1732 42),(R Z2694 u100 100),Z3911⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R u101 Z2000 101),(R u121 Z2939 121)⟩,⟨Z406,Z1214,Z2259,Z3322⟩,⟨Z570,(R u21 Z1458 21),Z2488,Z3645⟩,⟨Z898,Z1811,Z2769,Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R u101 Z1892 101),(R u63 Z2824 63)⟩,⟨⟨Z172,Z4092,Z172,Z172⟩,(R u21 Z1077 21),Z2052,Z3092⟩,⟨(R u42 Z474 42),(R u57 Z1251 57),Z2329,Z3446⟩,⟨(R u78 Z650 78),(R u96 Z1585 96),Z2594,Z3767⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4005,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,(R u101 Z1933 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z293 78),Z4135,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1131 21),(R u42 Z2122 42),(R u126 (R Z3206 u94 94) 126)⟩,⟨Z521,(R (R Z1335 u92 92) u94 94),(R u63 Z2390 63),Z3505⟩,⟨Z762,(R u37 (R u1 Z1678 1) 37),Z2645,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4029,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨⟨(R Z376 u136 136),Z4157,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1170 85),Z2202,(R u126 (R u96 Z3303 96) 126)⟩,⟨Z550,Z1384,Z2444,Z3601⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1770 36),Z2700,Z3915⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R u21 Z1050 21),(R u36 Z2017 36),(R u121 Z2943 121)⟩,⟨(R u1 Z415 1),Z1218,(R (R Z2273 u100 100) u106 106),Z3327⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1470 u157 157),Z2541,Z3663⟩,⟨Z904,(R u36 Z1819 36),(R u126 Z2790 126),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u101 Z1898 101),Z2839⟩,⟨⟨Z179,Z4096,Z179,Z179⟩,(R u21 Z1083 21),(R Z2059 u100 100),(R Z3101 u92 92)⟩,⟨(R u78 Z486 78),(R u121 Z1271 121),(R u126 Z2358 126),Z3471⟩,⟨Z657,(R Z1605 u127 127),Z2613,Z3810⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4009,(R u65 Z63 65),(R u65 Z63 65)⟩,Z983,(R u101 Z1938 101),Z2897⟩,⟨⟨Z333,Z4141,Z333,Z333⟩,(R u21 Z1142 21),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u126 (R Z3210 u94 94) 126)⟩,⟨(R Z533 u15 15),(R Z1339 u94 94),Z2409,Z3521⟩,⟨Z766,(R u101 (R u65 Z1704 65) 101),Z2677,Z3900⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1028,(R u101 Z1986 101),(R u121 Z2931 121)⟩,⟨Z385,Z1188,Z2217,Z3307⟩,⟨Z556,(R Z1390 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3606⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37),Z3922⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4059,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u36 Z2022 36),(R u121 Z2974 121)⟩,⟨(R u65 Z434 65),(R u96 Z1222 96),(R u37 Z2281 37),Z3372⟩,⟨(R Z613 u80 80),(R u85 Z1493 85),Z2560,Z3670⟩,⟨Z921,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u126 Z2794 126),(R Z3964 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,Z957,(R u37 Z1906 37),(R Z2856 u127 127)⟩,⟨⟨(R Z191 u100 100),Z4125,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1105 85),Z2064,Z3105⟩,⟨(R u78 Z497 78),Z1282,(R u78 Z2370 78),Z3489⟩,⟨(R u78 Z704 78),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4018,(R u65 Z67 65),(R u65 Z67 65)⟩,Z990,Z1957,Z2907⟩,⟨⟨Z343,Z4145,Z343,Z343⟩,(R u85 Z1156 85),Z2170,(R u63 Z3231 63)⟩,⟨Z541,Z1353,Z2417,Z3545⟩,⟨(R Z774 u80 80),(R u42 (R u36 Z1726 36) 42),Z2684,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4042,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1037 u92 92),(R u101 Z1996 101),(R u121 Z2935 121)⟩,⟨Z402,(R Z1203 u32 32),Z2221,Z3317⟩,⟨Z560,(R u21 Z1449 21),(R Z2484 u80 80),Z3612⟩,⟨Z894,Z1791,(R u101 (R u85 Z2746 85) 101),Z3927⟩⟩,⟨⟨⟨Z155,Z4083,Z155,Z155⟩,(R u85 Z1064 85),(R u36 Z2028 36),(R u121 Z2981 121)⟩,⟨(R u65 Z443 65),(R u96 Z1226 96),(R u37 Z2290 37),Z3412⟩,⟨(R (R Z617 u80 80) u92 92),(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3747⟩,⟨Z925,(R u37 Z1873 37),Z2802,(R Z3972 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3977 u15 15),(R u1 Z9 1),(R u1 Z9 1)⟩,Z930,(R u101 Z1889 101),(R u63 Z2814 63)⟩,⟨⟨(R u36 Z160 36),Z4088,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1073 85),Z2046,(R u121 Z3040 121)⟩,⟨(R u42 Z463 42),(R u57 Z1242 57),(R u101 Z2313 101),Z3430⟩,⟨(R u78 Z645 78),(R u96 Z1580 96),Z2591,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u37 Z1913 37),Z2875⟩,⟨⟨(R u78 Z287 78),Z4130,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1128 u94 94),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨Z515,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u63 Z2385 63),Z3500⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u37 (R u1 Z1666 1) 37),Z2642,Z3825⟩⟩,⟨⟨⟨Z87,Z4026,Z87,Z87⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z353,Z4154,Z353,Z353⟩,(R u85 Z1167 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R u63 (R Z3237 u59 59) 63) u191 191)⟩,⟨Z546,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2435,Z3559⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R (R Z1760 u100 100) u106 106),(R Z2696 u100 100),Z3912⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4047,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1045 21),Z2009,(R u121 Z2940 121)⟩,⟨(R u1 Z408 1),Z1215,Z2268,Z3323⟩,⟨Z576,(R u21 Z1461 21),(R u57 Z2490 57),Z3649⟩,⟨Z899,(R Z1813 u100 100),(R Z2774 u62 62),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,Z941,(R u101 Z1894 101),(R u63 Z2826 63)⟩,⟨⟨Z173,Z4093,Z173,Z173⟩,(R u21 Z1078 21),Z2053,Z3095⟩,⟨(R u42 Z475 42),Z1256,(R u42 Z2330 42),Z3449⟩,⟨(R u78 Z651 78),(R u96 Z1587 96),Z2606,Z3769⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,(R u101 Z1934 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z296 u69 69),Z4136,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),(R u42 Z2124 42),(R u126 (R Z3207 u94 94) 126)⟩,⟨Z522,(R (R Z1336 u92 92) u94 94),(R u63 Z2394 63),Z3506⟩,⟨Z763,(R u101 (R u65 Z1692 65) 101),Z2646,Z3895⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4030,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1021,(R u37 Z1974 37),(R u57 Z2928 57)⟩,⟨⟨(R Z377 u136 136),Z4162,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1171 85),Z2203,(R u126 Z3304 126)⟩,⟨Z551,Z1387,Z2450,Z3602⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1771 36),(R u37 (R u21 Z2710 21) 37),(R Z3919 u15 15)⟩⟩,⟨⟨⟨Z146,Z4056,Z146,Z146⟩,(R u21 Z1052 21),Z2019,(R u121 Z2944 121)⟩,⟨(R u1 Z420 1),(R u96 Z1219 96),(R (R Z2275 u100 100) u106 106),Z3328⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1487 85),Z2547,Z3665⟩,⟨Z906,(R u36 Z1822 36),Z2791,(R Z3961 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3989,(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,(R u101 Z1901 101),Z2842⟩,⟨⟨Z181,Z4097,Z181,Z181⟩,(R u21 Z1085 21),(R Z2060 u100 100),(R Z3102 u92 92)⟩,⟨Z488,(R u121 Z1274 121),(R u78 Z2359 78),Z3473⟩,⟨Z660,(R u96 Z1641 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3811⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,Z985,(R u101 Z1939 101),Z2901⟩,⟨⟨Z334,Z4142,Z334,Z334⟩,(R u21 Z1143 21),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u63 Z3225 63)⟩,⟨(R Z534 u15 15),(R (R Z1340 u92 92) u94 94),Z2412,Z3522⟩,⟨(R Z771 u80 80),Z1712,Z2678,Z3901⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4037,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1031,(R u101 Z1987 101),(R u121 Z2932 121)⟩,⟨Z398,Z1189,Z2218,(R u96 Z3308 96)⟩,⟨Z557,(R Z1391 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1775 36),(R u101 (R u85 Z2736 85) 101),Z3923⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4060,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1060 85),(R u36 Z2023 36),(R u121 Z2976 121)⟩,⟨(R u65 Z437 65),(R u96 Z1223 96),(R u37 Z2284 37),Z3384⟩,⟨(R (R Z614 u80 80) u92 92),(R Z1496 u94 94),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3742⟩,⟨Z922,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u126 Z2796 126),(R Z3965 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3997,(R u65 Z32 65),(R u65 Z32 65)⟩,Z959,(R u37 Z1907 37),Z2859⟩,⟨⟨Z247,Z4126,Z247,Z247⟩,(R u85 Z1106 85),(R u57 (R u42 Z2067 42) 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z499,Z1288,(R u126 (R u78 Z2371 78) 126),Z3491⟩,⟨(R u78 Z706 78),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2629,Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4020,(R u65 Z68 65),(R u65 Z68 65)⟩,Z992,Z1958,Z2908⟩,⟨⟨Z344,Z4148,Z344,Z344⟩,(R u85 Z1157 85),Z2183,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z542,Z1355,Z2421,Z3546⟩,⟨(R Z775 u80 80),(R u42 (R u36 Z1727 36) 42),Z2686,Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4043,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1039 u92 92),(R u101 Z1997 101),(R u121 Z2936 121)⟩,⟨(R Z403 u80 80),(R Z1204 u32 32),Z2222,Z3318⟩,⟨Z565,(R u21 Z1452 21),(R Z2485 u80 80),Z3613⟩,⟨Z895,Z1808,Z2753,Z3930⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4084,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1065 85),(R u36 Z2029 36),(R u121 Z3027 121)⟩,⟨(R u65 Z449 65),(R u96 Z1228 96),(R u37 Z2291 37),Z3422⟩,⟨Z618,Z1553,Z2580,Z3749⟩,⟨Z926,(R u37 Z1879 37),Z2806,(R Z3973 u15 15)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

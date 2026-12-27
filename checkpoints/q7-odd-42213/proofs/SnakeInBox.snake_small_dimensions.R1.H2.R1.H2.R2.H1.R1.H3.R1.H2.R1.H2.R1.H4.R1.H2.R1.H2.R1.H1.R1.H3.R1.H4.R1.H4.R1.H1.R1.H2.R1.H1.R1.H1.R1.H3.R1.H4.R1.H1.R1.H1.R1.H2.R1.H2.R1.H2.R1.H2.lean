import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2754273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650057355316) (lf 57349) (lf 57349)) (lf 127004935774343) (lf 5436448837) (lf 110621361574202983892762670)) (node (lf 92918464454789) (lf 4228259887) (lf 1744981) (lf 69827243663423)) (node (lf 99516071190675) (lf 3355754518) (lf 6510321749) (lf 3244331)) (node (lf 14832607381) (lf 15369609413) (lf 59930162520133) (lf 10939924496))) (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 128104984289447) (lf 1695823) (lf 1007699)) (node (lf 1216014783430647814) (lf 16040583343) (lf 9003002018649834406036) (lf 3162371)) (node (lf 1237015) (lf 16845873339) (lf 69825498701911) (lf 3326271)) (node (lf 53328528744465) (lf 15503843527) (lf 61029808365607) (lf 13087473688))) (node (node (node (lf 7231862348606289805445) (lf 15772467302) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 876603) (lf 16040845519) (lf 2056403)) (node (lf 97316511015053) (lf 11879686289) (lf 9076770979996205891734) (lf 3293455)) (node (lf 963853893275631750) (lf 1432213954964701230) (lf 140202699612375) (lf 3260747)) (node (lf 29139809902597) (lf 15638143175) (lf 15638257833) (lf 14228414548))) (node (node (lf 13355901063) (lf 4094009381) (lf 123709085556881) (lf 8523833435)) (node (lf 10403094675) (lf 32988906012692) (lf 8255152219) (lf 3293473)) (node (lf 972878684850667656) (lf 104466222612656) (lf 53332488618016) (lf 3342687)) (node (lf 125906229436549) (lf 745549) (lf 893005) (lf 116559507521576)))) (node (node (node (node (lf 286727) (lf 15302418532) (lf 286727) (lf 286727)) (lf 1035923583015338118) (lf 7315497029) (lf 1144045712696983758)) (node (lf 11342520453) (lf 7449468967) (lf 51132995510293) (lf 69827176546366)) (node (lf 117110136283283) (lf 101716973658265) (lf 123709890978005) (lf 3178801)) (node (lf 120958896783500) (lf 15369543813) (lf 59380406698020) (lf 116557896908816))) (node (node (node (lf 2483134469) (lf 15772336214) (lf 2483134469) (lf 2483134469)) (lf 6789194545579406164104) (lf 6375989319) (lf 679987)) (node (lf 11745239183) (lf 26941189333009) (lf 1761367) (lf 3252619)) (node (lf 47830433718279) (lf 4094074925) (lf 12913153249393756520526) (lf 3227973)) (node (lf 1335331) (lf 15503777927) (lf 60480052543526) (lf 125354526933016))) (node (node (lf 4764803079) (lf 1532077) (lf 1712209) (lf 1728691)) (node (lf 936845489248256140) (lf 434227) (lf 14564384981) (lf 3211543)) (node (lf 18143619768329) (lf 17114325167) (lf 14967038159) (lf 3211601)) (node (lf 55528894275589) (lf 14027366537) (lf 893035) (lf 15033720928))) (node (node (lf 22541666164743) (lf 12685025453) (lf 5839167571) (lf 16846119099)) (node (lf 1220629) (lf 6936804533563976614036) (lf 14967087323) (lf 3227941)) (node (lf 155037179535378) (lf 140750240546992) (lf 123709890961617) (lf 3309923)) (node (lf 1368103) (lf 1486246157188972620) (lf 130307497500845) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 17047249022) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 15906513101) (lf 7449976881)) (node (lf 11342651529) (lf 11879702695) (lf 50583239688212) (lf 9445881521099734106334)) (node (lf 99516071190661) (lf 4228358203) (lf 15101305045) (lf 3277117)) (node (lf 12819062927) (lf 125908377182341) (lf 9003074085041039229124) (lf 126453501706256))) (node (node (node (lf 10000343173) (lf 15033262176) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123400) (lf 6375989263) (lf 2007267)) (node (lf 1187857) (lf 3288703017) (lf 51682885648406) (lf 3326211)) (node (lf 10256777027746147745798) (lf 12685107381) (lf 140202833862875) (lf 3211591)) (node (lf 811043) (lf 127008023044231) (lf 9076870068535266394310) (lf 139648178307096))) (node (node (lf 4765048839) (lf 1925295) (lf 53331750395921) (lf 16443416757)) (node (lf 1543675923) (lf 417811) (lf 14564384921) (lf 3244315)) (node (lf 17593863946248) (lf 12819341497) (lf 1843297) (lf 3227987)) (node (lf 99517413531813) (lf 15638143113) (lf 1941739) (lf 15436374118))) (node (node (lf 9739988966106397196292) (lf 11611185293) (lf 5839151123) (lf 7315628093)) (node (lf 29138736029701) (lf 9002857884217955877012) (lf 14967070931) (lf 3162407)) (node (lf 1794203) (lf 1728707) (lf 1153045214564942032) (lf 3285391)) (node (lf 6912548903) (lf 1925325) (lf 8523735143) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 126458065109076) (lf 1597575) (lf 1597575)) (lf 26391030841352) (lf 15906611405) (lf 7382859824)) (node (lf 11611021453) (lf 12819226791) (lf 134704738771093) (lf 9445881518900173848766)) (node (lf 14295408773) (lf 8254906427) (lf 1826911) (lf 3211583)) (node (lf 122056126677134) (lf 56630687883271) (lf 9003074083391570215076) (lf 10200834072))) (node (node (node (lf 13221601413) (lf 15301697636) (lf 13221601413) (lf 13221601413)) (lf 876589) (lf 14027448463) (lf 2023651)) (node (lf 2951623176328392572936) (lf 11879702697) (lf 135804250415255) (lf 3293449)) (node (lf 14429659287) (lf 12685058221) (lf 15101321431) (lf 3342663)) (node (lf 1859747) (lf 13356277897) (lf 9076870068535266164902) (lf 12080930868))) (node (node (lf 10134610055) (lf 1417261) (lf 14027448465) (lf 2056315)) (node (lf 3422740499) (lf 837768498751226002) (lf 15101272217) (lf 3178785)) (node (lf 828746454143238280) (lf 12685090993) (lf 53332555735073) (lf 3342685)) (node (lf 125905424130181) (lf 1044953874094915720) (lf 1941613) (lf 17046683683))) (node (node (lf 9731907719) (lf 15906218125) (lf 14295916691) (lf 67077457805372)) (node (lf 10182836929063844724740) (lf 3422871575) (lf 53332555817045) (lf 3309863)) (node (lf 14832328853) (lf 55531042021381) (lf 6913040483) (lf 3187075)) (node (lf 6912532487) (lf 1794243) (lf 8523735087) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 14228676692) (lf 155653) (lf 155653)) (lf 127005338427527) (lf 6241787981) (lf 140203773452495)) (node (lf 9731907717) (lf 7449485359) (lf 51132995625029) (lf 69827243532351)) (node (lf 117108257235091) (lf 4161060886) (lf 6510321741) (lf 3260715)) (node (lf 103364428988556) (lf 13758931077) (lf 55531981545509) (lf 92368640737296))) (node (node (node (lf 1409359877) (lf 125358687682646) (lf 1409359877) (lf 1409359877)) (lf 101716705222821) (lf 5436465223) (lf 1007667)) (node (lf 9731956871) (lf 16040452239) (lf 9002984002601856041108) (lf 3187075)) (node (lf 1677910035) (lf 9224227824150620029082) (lf 69825498701903) (lf 3350935)) (node (lf 158331889188880) (lf 13893165191) (lf 56631493189671) (lf 116558433779736))) (node (node (node (lf 1105927) (lf 139653412798566) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 14966972559) (lf 2056371)) (node (lf 114910844559503) (lf 11879653521) (lf 9076798002144061472918) (lf 3178773)) (node (lf 1253401) (lf 1564859) (lf 14967070935) (lf 3293515)) (node (lf 55528894308389) (lf 14564253833) (lf 15638241449) (lf 14362001443))) (node (node (lf 7305658333200028598407) (lf 7315234853) (lf 15101206673) (lf 8523833403)) (node (lf 12013707411) (lf 29140413874196) (lf 6376087635) (lf 3326241)) (node (lf 972878684850651272) (lf 1153025970829459632) (lf 123710025212121) (lf 3162467)) (node (lf 6641602578041397330052) (lf 745551) (lf 892973) (lf 117659019165736)))) (node (node (node (node (lf 286739) (lf 15436636262) (lf 286739) (lf 286739)) (lf 1384489) (lf 7315628109) (lf 1076488969238724782)) (node (lf 92919001391241) (lf 4228243471) (lf 50583239802948) (lf 69827176415294)) (node (lf 10268876933) (lf 12416524441) (lf 15101305051) (lf 3211569)) (node (lf 120958896734348) (lf 125908377247941) (lf 55531914428452) (lf 117657408552976))) (node (node (node (lf 2483200005) (lf 139652339056726) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123428) (lf 7449731143) (lf 67076786634802)) (node (lf 13892722831) (lf 3288719401) (lf 52232641470535) (lf 3260675)) (node (lf 5838675991) (lf 1423171021246464044) (lf 12913288357932669026382) (lf 3293509)) (node (lf 303139) (lf 127008023109831) (lf 56631426072614) (lf 126454038577176))) (node (node (lf 2617368583) (lf 1925293) (lf 6510223439) (lf 9224480056518695862450)) (node (lf 936845489248256136) (lf 3959857203) (lf 119311441764505) (lf 3277079)) (node (lf 18143619751945) (lf 2089151) (lf 17114587351) (lf 3244369)) (node (lf 88253503491431971867082756) (lf 15638143173) (lf 909419) (lf 15301640227))) (node (node (lf 22541129293829) (lf 11879686285) (lf 6107603027) (lf 8255283293)) (node (lf 29138736029715) (lf 9002857885867424759972) (lf 14832853203) (lf 3260709)) (node (lf 155037179789339) (lf 140750106329264) (lf 141302345474265) (lf 3342691)) (node (lf 3154452519) (lf 1695949) (lf 130307833233580) (lf 11275165736)))) (node (node (node (node (lf 1335429) (lf 117661971955796) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 14027432077) (lf 7449747505)) (node (lf 1155085) (lf 12819243183) (lf 121510330785941) (lf 9445881521099734106302)) (node (lf 117108257235077) (lf 4094124083) (lf 15101305037) (lf 3309885)) (node (lf 14966546575) (lf 1630279) (lf 9003074085041039229092) (lf 9664552976))) (node (node (node (lf 11074084997) (lf 15772418144) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034107016) (lf 14027448519) (lf 2007251)) (node (lf 26940249612297) (lf 3288702993) (lf 47834259308566) (lf 3350935)) (node (lf 10268893331) (lf 12685058221) (lf 15101321435) (lf 3227975)) (node (lf 1351843) (lf 8486466157489704943750) (lf 9076870068535266394278) (lf 11274616867))) (node (node (lf 10134560903) (lf 1532067) (lf 6510223377) (lf 17114783975)) (node (lf 1812111379) (lf 12550840499) (lf 15101272277) (lf 3277083)) (node (lf 17593863929864) (lf 12819341489) (lf 53332690051153) (lf 3277139)) (node (lf 125905692598437) (lf 1044953874766020804) (lf 1958123) (lf 1925155))) (node (node (lf 9740061023700435124228) (lf 15906218149) (lf 12470404365078758055954) (lf 8188166236)) (node (lf 46730922074117) (lf 9002857885867424645268) (lf 14967070875) (lf 3211559)) (node (lf 14698111123) (lf 1859779) (lf 1153045214564909264) (lf 3309935)) (node (lf 56627600613383) (lf 1695939) (lf 7449927759) (lf 116560312827956)))) (node (node (node (node (lf 1335443) (lf 14227955796) (lf 1335443) (lf 1335443)) (lf 26391030824968) (lf 14832738445) (lf 7382630448)) (node (lf 13758505101) (lf 11745419407) (lf 134705007206549) (lf 9408965512754617893054)) (node (lf 14295670933) (lf 4501284810151336230938) (lf 53332690034775) (lf 3244351)) (node (lf 122058542629014) (lf 1468220762757849094) (lf 9003074085041038983332) (lf 10939990040))) (node (node (node (lf 11074183301) (lf 15772450916) (lf 11074183301) (lf 11074183301)) (lf 385059) (lf 14966972615) (lf 2023635)) (node (lf 2951695233922430500872) (lf 97318524493969) (lf 9076798002144061571270) (lf 3326217)) (node (lf 118207768879239) (lf 1564735) (lf 140202833862863) (lf 3162443)) (node (lf 1351717) (lf 14564335815) (lf 9076870067985174806694) (lf 1597475))) (node (node (lf 11208351879) (lf 3288703013) (lf 123709085573265) (lf 1040507)) (node (lf 5570224147) (lf 1482805) (lf 1794139) (lf 3211553)) (node (lf 972861642219094152) (lf 17248526521) (lf 53332622934096) (lf 3211615)) (node (lf 99517413499013) (lf 1044953874766020744) (lf 893029) (lf 17046986878))) (node (node (lf 92919001325703) (lf 8707709976289488437388) (lf 14698602707) (lf 7248511036)) (node (lf 10182981044251920580612) (lf 4228177943) (lf 6510321755) (lf 3326247)) (node (lf 12684845197) (lf 1459212463857246212) (lf 13060772241828668530722) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 7449731119) (lf 126455917625396))))) (node (node (node (node (node (lf 286725) (lf 14362894422) (lf 286725) (lf 286725)) (lf 783718705347707014) (lf 7315529805) (lf 140203773452463)) (node (lf 92919001325701) (lf 4228243495) (lf 51132995624981) (lf 69826438225983)) (node (lf 12147925139) (lf 12416622761) (lf 6241820749) (lf 3309867)) (node (lf 120956615032972) (lf 15369674949) (lf 59930162274341) (lf 98965710602256))) (node (node (node (lf 2483101701) (lf 126458199326806) (lf 2483101701) (lf 2483101701)) (lf 128104984289445) (lf 6376005711) (lf 811091)) (node (lf 96216999387271) (lf 8781505959783715618958) (lf 9003002017000365523092) (lf 3195139)) (node (lf 47830433718291) (lf 1548349) (lf 69825364451415) (lf 3178821)) (node (lf 158336117121048) (lf 15503909063) (lf 61029808136231) (lf 117657945423896))) (node (node (node (lf 1543577607) (lf 17046683755) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 16040714383) (lf 1859795)) (node (lf 792713258540826760) (lf 797232803100295312) (lf 9076798001593970114710) (lf 3227925)) (node (lf 18143619768341) (lf 17114325179) (lf 17114587355) (lf 3342667)) (node (lf 55528088969221) (lf 15637995657) (lf 128108541542568) (lf 14362632278))) (node (node (lf 1122313) (lf 7315365933) (lf 1008921229322190992) (lf 17114816731)) (node (lf 10403111059) (lf 32988905898004) (lf 8255168603) (lf 3178789)) (node (lf 1269787) (lf 140750240579768) (lf 141302345490649) (lf 3195235)) (node (lf 8412490009117514285188) (lf 876623) (lf 7315693645) (lf 123156577386536)))) (node (node (node (node (lf 1161947396767268868) (lf 1597547) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 26940786663461) (lf 14027432133) (lf 1144045712696787118)) (node (lf 10268844169) (lf 7449600047) (lf 50583239802900) (lf 69826371108926)) (node (lf 12147957909) (lf 101716906541208) (lf 14832853205) (lf 3178813)) (node (lf 10403111055) (lf 117111747289221) (lf 59380406452260) (lf 123154966773776))) (node (node (node (lf 4630683653) (lf 125359358771296) (lf 4630683653) (lf 4630683653)) (lf 8560081976655523119240) (lf 5302181903) (lf 2023669)) (node (lf 11745222791) (lf 3288719377) (lf 52232641372183) (lf 3293443)) (node (lf 5838659603) (lf 12685107381) (lf 12913288357382577635406) (lf 3342661)) (node (lf 319523) (lf 118211393151111) (lf 60480052314150) (lf 10201423896))) (node (node (lf 2617434119) (lf 1433763) (lf 5436465169) (lf 16443547861)) (node (lf 936845489248239752) (lf 3557187603) (lf 15101272279) (lf 3293463)) (node (lf 17593863946260) (lf 17114325179) (lf 17114587343) (lf 3342673)) (node (lf 88255274378863047984037892) (lf 14564237449) (lf 876643) (lf 15302156388))) (node (node (lf 22541666164741) (lf 15906250925) (lf 5704933395) (lf 8255283261)) (node (lf 46730922074131) (lf 9002857885867424759956) (lf 16846135515) (lf 3309861)) (node (lf 1269907) (lf 1614019) (lf 1013431976714764496) (lf 3211631)) (node (lf 56628003282983) (lf 1679555) (lf 130307833036972) (lf 15771959336)))) (node (node (node (node (lf 1597573) (lf 123159530176596) (lf 1597573) (lf 1597573)) (lf 26391030841380) (lf 14832738501) (lf 7315529777)) (node (lf 1207006484530044932) (lf 11879702671) (lf 134705007239381) (lf 9445881521099733975230)) (node (lf 117110136316053) (lf 8254890043) (lf 14832804045) (lf 3326269)) (node (lf 14966513807) (lf 56630687948871) (lf 8707908163813707907236) (lf 15771762704))) (node (node (node (lf 13221568645) (lf 139653010145376) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 14966989007) (lf 2007219)) (node (lf 44532435656713) (lf 3288670225) (lf 51682885550102) (lf 3178761)) (node (lf 118207768879251) (lf 1548469) (lf 123710025162959) (lf 3260743)) (node (lf 1368227) (lf 14027382981) (lf 8781695141208057757862) (lf 11275624488))) (node (node (lf 11208302727) (lf 1925307) (lf 12396644407632502292496) (lf 17114783959)) (node (lf 3422724115) (lf 12148170899) (lf 123709622493337) (lf 3293467)) (node (lf 101715094446217) (lf 12819308721) (lf 53332690051105) (lf 3178845)) (node (lf 99517145063557) (lf 972891882010476680) (lf 1925347) (lf 1335403))) (node (node (lf 84122371432583) (lf 12684992653) (lf 14430150867) (lf 8188166204)) (node (lf 46732801155093) (lf 4228276263) (lf 9224371956933029675162) (lf 3227943)) (node (lf 10403094669) (lf 1613893) (lf 1153045214430691536) (lf 3342703)) (node (lf 3154436103) (lf 1794255) (lf 7449927727) (lf 117659824472116)))) (node (node (node (node (lf 1597587) (lf 15772319828) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 15906480269) (lf 7248412720)) (node (lf 13758472325) (lf 16040452263) (lf 9003002018649834406084) (lf 17249067233)) (node (lf 117110136283269) (lf 12819341499) (lf 69825498701915) (lf 3277119)) (node (lf 122058542629006) (lf 1468229558850871302) (lf 1892455) (lf 92369177608216))) (node (node (node (lf 13221666949) (lf 139653278580836) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 16040714439) (lf 2023603)) (node (lf 2951695242168969052172) (lf 11879702673) (lf 8191327264458147414166) (lf 3178765)) (node (lf 14429642899) (lf 8523341883) (lf 15101321423) (lf 3195211)) (node (lf 29140078370853) (lf 15638077639) (lf 15638257893) (lf 1597603))) (node (node (lf 13355835527) (lf 4094042157) (lf 15101206733) (lf 1007707)) (node (lf 3025491222364862709779) (lf 33538661720085) (lf 6376104027) (lf 3244321)) (node (lf 972878684850667668) (lf 17248526513) (lf 53332622934048) (lf 3277151)) (node (lf 125906229502117) (lf 1044953874766004360) (lf 7315693645) (lf 98967321215016))) (node (node (lf 10268778631) (lf 1433647) (lf 14430134419) (lf 2089087)) (node (lf 10182981059645083369476) (lf 4161159206) (lf 6241869909) (lf 3162411)) (node (lf 14832328845) (lf 1459221259950268420) (lf 15504023779) (lf 83572547584016)) (node (lf 96218610196615) (lf 1053962173398220994) (lf 69826438291535) (lf 12080472116))))) (node (node (node (node (node (lf 155655) (lf 15033983072) (lf 155655) (lf 155655)) (lf 1035920284480454790) (lf 6241755205) (lf 131407143362735)) (node (lf 10268778629) (lf 3154436111) (lf 46734814781461) (lf 69827176546398)) (node (lf 14295408787) (lf 12416622745) (lf 12839366271999406669900) (lf 3326251)) (node (lf 120958896783508) (lf 14295801989) (lf 59380406698052) (lf 13087408144))) (node (node (node (lf 4630585349) (lf 14362173526) (lf 4630585349) (lf 4630585349)) (lf 128105521225897) (lf 7449747535) (lf 811059)) (node (lf 113809185431687) (lf 1450033) (lf 9003002018649834291348) (lf 3227907)) (node (lf 1677910023) (lf 4094124085) (lf 69825364418639) (lf 3195205)) (node (lf 158336117121040) (lf 14430036103) (lf 60480052543558) (lf 123155503644696))) (node (node (node (lf 2617319431) (lf 17047576702) (lf 2617319431) (lf 2617319431)) (lf 1417379) (lf 8781650092566125265038) (lf 1859763)) (node (lf 936828446616682632) (lf 1466419) (lf 123709622509781) (lf 3326229)) (node (lf 13745439023113) (lf 1564847) (lf 140202699579599) (lf 3178833)) (node (lf 55528894341157) (lf 14564335813) (lf 1925227) (lf 15033172003))) (node (node (lf 13745036271623) (lf 11879686309) (lf 1728595) (lf 17114816699)) (node (lf 7748434236364146507923) (lf 101716973625493) (lf 4501428942933745877018) (lf 3195173)) (node (lf 155035032051730) (lf 140750240579760) (lf 141302345490641) (lf 3228003)) (node (lf 8412526040113556504708) (lf 876635) (lf 7315693613) (lf 125355600674856)))) (node (node (node (node (lf 1106053) (lf 1925315) (lf 1106053) (lf 1106053)) (lf 22542605918217) (lf 14832771277) (lf 7449976913)) (node (lf 11342585993) (lf 4058562945784431820814) (lf 46734747664404) (lf 141304358985967)) (node (lf 14295441557) (lf 1531963) (lf 123709890928845) (lf 3244349)) (node (lf 14966546583) (lf 125907840311429) (lf 128108474179749) (lf 125353990062096))) (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 8560118005452542083208) (lf 7449862223) (lf 2056437)) (node (lf 927837190414786694) (lf 26941055115281) (lf 51682885648454) (lf 3318163)) (node (lf 5838659591) (lf 1548475) (lf 123710025195735) (lf 3162439)) (node (lf 417827) (lf 127007486173319) (lf 135805189808295) (lf 15771828248))) (node (node (lf 4764917767) (lf 1532079) (lf 6510223437) (lf 16443547829)) (node (lf 1204243) (lf 483379) (lf 123709622509721) (lf 3326231)) (node (lf 13745371906056) (lf 17114325167) (lf 9371954918371161194702) (lf 3162451)) (node (lf 88255274414894044026257412) (lf 15638143185) (lf 1007723) (lf 15435874339))) (node (node (lf 22541666230281) (lf 12684992677) (lf 6107619411) (lf 8255152189)) (node (lf 46732801122323) (lf 9002839869819446395028) (lf 14832853147) (lf 3326245)) (node (lf 1532059) (lf 1630403) (lf 1153045214564942040) (lf 3260783)) (node (lf 2751782919) (lf 1794253) (lf 1957999) (lf 139649252048936)))) (node (node (node (node (lf 1335431) (lf 125358553464916) (lf 1335431) (lf 1335431)) (lf 22542538801160) (lf 13758931085) (lf 7382859856)) (node (lf 9731940485) (lf 16040468655) (lf 121510599237781) (lf 9445881521099197104318)) (node (lf 12147925125) (lf 4228341787) (lf 1008927827197329612) (lf 3162431)) (node (lf 104463940632718) (lf 56630151012359) (lf 9003056068993060733092) (lf 139647641436176))) (node (node (node (lf 11074117765) (lf 126459138850916) (lf 11074117765) (lf 11074117765)) (lf 483373) (lf 16040730831) (lf 2056439)) (node (lf 44533509529617) (lf 11215841098488869093392) (lf 119311441649815) (lf 3211529)) (node (lf 10268893319) (lf 1548461) (lf 140202833862871) (lf 3293511)) (node (lf 1466531) (lf 14564253893) (lf 9076843046387410583718) (lf 12080021539))) (node (node (lf 13355786375) (lf 1053944579064430754) (lf 15101206735) (lf 16577781975)) (node (lf 1812127763) (lf 12550824083) (lf 14564368537) (lf 3326235)) (node (lf 119309428007061) (lf 17248542897) (lf 53332689952801) (lf 3293533)) (node (lf 125906229469349) (lf 1044949476048404616) (lf 2056427) (lf 1925283))) (node (node (lf 92918464454791) (lf 15906349229) (lf 14698586323) (lf 8188035132)) (node (lf 46732801122309) (lf 4228276247) (lf 1810525) (lf 3260711)) (node (lf 12684845205) (lf 55531042086981) (lf 1859683) (lf 3252619)) (node (lf 6912598055) (lf 1925327) (lf 8523735119) (lf 123157382692916)))) (node (node (node (node (lf 873787397950718084) (lf 139652204838996) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824393) (lf 8707854109071898083468) (lf 1007715)) (node (lf 918828891648401540) (lf 12819226767) (lf 8117540287063797563540) (lf 17249059040)) (node (lf 7822230218758660702340) (lf 12685107379) (lf 53332690001999) (lf 3309887)) (node (lf 122058542596238) (lf 14430101703) (lf 61029808365639) (lf 98966247473176))) (node (node (node (lf 13221798021) (lf 15435915366) (lf 13221798021) (lf 13221798021)) (lf 483363) (lf 13893165199) (lf 2056419)) (node (lf 2951695242168969035784) (lf 11879686313) (lf 9076798002144061571222) (lf 3244301)) (node (lf 14429642887) (lf 8523341871) (lf 17114603743) (lf 3244363)) (node (lf 55528357437477) (lf 14027382921) (lf 128108608659625) (lf 14227767331))) (node (node (lf 11208417415) (lf 7315267629) (lf 14027432081) (lf 1007675)) (node (lf 10134659219) (lf 32988906012708) (lf 6241869907) (lf 3277089)) (node (lf 7969822186296669536392) (lf 17248493745) (lf 53332622835744) (lf 3318163)) (node (lf 125905692565637) (lf 647245) (lf 7315693613) (lf 13087604776))) (node (node (lf 11342520455) (lf 3288719399) (lf 14698569875) (lf 69827243663455)) (node (lf 10268876947) (lf 4161159190) (lf 53332555767885) (lf 3195179)) (node (lf 12684796045) (lf 14295867589) (lf 1876069) (lf 9663963152)) (node (lf 127005338443943) (lf 1679437) (lf 69826438291503) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21261ca851f095d 0xbca425c0f50299 0x754174c2e90c6a 0x196c34542f3822e) (w 0x213e23484b0909b 0x214613782710305 0x214e33986210915 0xd161a2834904ad)) (q (w 0xf5a42ac6210d15 0x1a742ba48578b82 0x216e20b809e90b3 0xb2442ec0f505c1) (w 0x218618382ec90bf 0x151c25d4863866a 0x189c18048658caa 0x18c42cd48678b56))) (q (q (w 0x7ac17e45958b2a 0x734121833f0b37 0x1a8c35486e50e02 0x21a600686a10d4e) (w 0x532435c2a3015d 0x1904348486d8256 0x188c17f486f8c76 0x14f429983fc90e3)) (q (w 0x21d631484b090e7 0x127e2538633093d 0xbfa253c6410941 0x11a424648778592) (w 0x21ee32a84be90f3 0x196c33b487d8272 0x5b4082818290ff 0x4cc09b801e9103)))) (q (q (q (w 0x12f431d84c29107 0x130e29a839f097b 0x1bda442c3870945 0xd1c12b46f78ee2) (w 0x15e42d348878686 0x1f7418581609113 0x223626b87f29117 0x1cf2447c469095d)) (q (w 0x1a742b748918ef6 0x205244ac53f1127 0x208244bc4d909ae 0x164244cc4d909a2) (w 0xe942db489b8b86 0x227e1d284c0913b 0xb8a450c65b0d0d 0x14e425f48a38592))) (q (q (w 0x229e3108686914b 0x22a618383050f39 0x20d2455c37f0939 0x196c34448ad89b2) (w 0x75c41d8256915f 0x12f2458c1b303a2 0x18f417648b3874e 0x22de3648130916b)) (q (w 0x95a45cc10d02b1 0xa1c17e48bb857e 0xdfc24f42878516 0x1abe35786cc917b) (w 0x1b36183830b0fb9 0x1d0a45fc5f10c35 0x90c1f487050ebe 0x42416a82ec9183))))) (q (q (q (q (w 0x23161d3801e9187 0xda2463c1d105d1 0x1acc38348c98696 0x18cc26047078486) (w 0x233623a84a09197 0x67a467c469091d 0x189c2c548d18696 0x21f62a5887c91a7)) (q (w 0x2356086810f0fe5 0x235e1ec840d07b5 0x1302367c6b30d9d 0x41c24f48d9874e) (w 0x231246dc37f0a2a 0x15e42c548c586de 0x6cc0da822e91bb 0x238629788b291bf))) (q (q (w 0x1a2a471c5390979 0x18a424748e58cc2 0x1c16382824291cf 0x1a32474c53f0ae5) (w 0x80411848eb8be2 0x5cc27a48ed8b82 0x17c42d3417388fe 0x14fc468447f8af2)) (q (w 0x23be086816291a3 0x4e43e288051105 0x200c3e0888291e3 0x23ce28a88bc9107) (w 0x58a47ac08d02b5 0x13cc2a748f78216 0x67c0cb843b09e7 0x23ee1c2859691f3)))) (q (q (q (w 0x1c0447ec7770d4d 0x9cc2f648ff801a 0x1cfa480c5910b2e 0x23f61f4800d11fa) (w 0x1cfa481c2c905bd 0x187c2c449058eee 0x242629084ae920f 0x1ac2485c2c905f9)) (q (w 0x18942c346b18d66 0x3940a046b38916 0x243e0e18214921b 0x34e24680d302cd) (w 0x123a488c65b0ce5 0x6ec17149138c4a 0x245e3338256922b 0x19d248cc12b0969))) (q (q (w 0xcdc443491b8bc6 0x157a48ec36b06d2 0x1764339491f88a6 0x1aa4353800c9243) (w 0xb8c314848c8d4f 0x248e0b7819a8d53 0x542492c3250ced 0x1024339492780de)) (q (w 0x24ae0ff82569253 0x228a496c16f0311 0x23fc121492f81ea 0x24c631182e091ff) (w 0xbf2380c7010485 0x188433949338c4e 0x187c2c34935891a 0x1cfe39f83e8926f)))))) (q (q (q (q (q (w 0x24e619c832d04ad 0x122c49dc6210ced 0x24fe0b884f4927b 0x54a4a0c6650a8a) (w 0x17a42c9494380ca 0x251e13782ec928b 0x1a2a4a4c0f505c5 0x1a84006494b8c46)) (q (w 0x5b40cd46a18d46 0x253619283608d47 0x1484447494f854e 0x245e2eb891692a3) (w 0x254e0d581af1291 0x255633285450d35 0x5424abc06f0f15 0x3a40a64959824e))) (q (q (w 0xb24180495b8242 0x257e314830092bb 0xe442cb49618966 0x25962ed867292c7) (w 0x61a4b3c0f102a5 0x264064496982da 0x25b6311867692d7 0x1fba4b7c4190939)) (q (w 0x67a4b8c7e30a42 0x1a6a486c19d121a 0x5c40c34973869a 0x25de0b6819692eb) (w 0x12fa4bcc0e90919 0xca433a497b88ea 0x22443ad497d8bc6 0x14b6296889187d2)))) (q (q (q (w 0x2ba4b9c66712e5 0x2440b1429b8536 0x260609084b292ff 0x15b24c1c5f90d0d) (w 0xdd424f49858a72 0x262601983dc930f 0xb8c4c5c6270b11 0x263e31285a6931b)) (q (w 0xaf449c49918966 0xd124c9c36906ca 0x26561b2836b0582 0x1a1a4cbc0a90195) (w 0x2640c549998be2 0x267630282569337 0x267e23d852f0975 0x26861b5826705d1))) (q (q (w 0x268e197833704ad 0x16a24d2c53f0d29 0x1dec39349a78af2 0x26a60dd82e88e4f) (w 0x16a24d5c6250b55 0x187c2d349ad8be2 0x26c622e8574935f 0x21ce3f887ff10e5)) (q (w 0x23da4d9c5390ae5 0x176c33a49b5810e 0x26e62f78690936f 0x5724ddc5db0b19) (w 0x127a4dec1610062 0xa441b449bf89ee 0x27061998939110e 0xd941b582c1110d))))) (q (q (q (q (w 0x271605482a49387 0x24e44e08887057a 0x16da4e0c9c30666 0x169a4e3c1e90726) (w 0x26ac25949c98bde 0x272e0b783229357 0x9ea4e6c37507a9 0x131c4bd49219242)) (q (w 0xc401982e892f7 0xa6402f82048063 0x273e02b85b68533 0x21324e8c1150945) (w 0x17c445049d38a32 0x16ec31f869293ab 0x191c17549d78ca6 0x194c2db49d98c62))) (q (q (w 0x27764ec859293b7 0x277e318864705dd 0x27424f0c6570b75 0x324f1c65108ea) (w 0x14dc25e46b18d62 0x279e05180ca93cb 0x27a632781e105dd 0xbba4f5c3a907b5)) (q (w 0x17c430c4947928e 0x26a619289a893db 0x62a4f7c5ef0d35 0x15e42d549f1806e) (w 0x27d615a877c93e7 0x1e224fbc0ab088d 0x16c06249f9856a 0xa5c48b49fb80aa)))) (q (q (q (w 0x58c01a84a293fb 0x27fe31d862d0226 0x24161f489050e51 0x176c2f08a0186fa) (w 0x95c1a686949407 0x18dc34c4a05922e 0x9c40f246978d2e 0x11144354699806e)) (q (w 0x216e01c885a90d7 0xa6214dc05b0535 0x6cc34c4299836a 0x81e0da82068d33) (w 0x182216cc1b705b1 0xdbc1d946098ba6 0x182e2e9860a8767 0x812261c4cd0985))) (q (q (w 0x6d41044205836a 0x18362e9860c8413 0x17aa2f6c5d10bd9 0x6cc0f245eb8ba2) (w 0x78e0d981e283cb 0x278a0f3c1b303cd 0x43443149e38996 0x7ee0d681fa90c7)) (q (w 0x18020e5c1ab0395 0x17342bd46018b96 0x7360d581cc8af7 0x23ba0e7c1ab039d) (w 0x1fc47648ef860e 0x23ee32688fa91db 0x27424b1c64d12c5 0x172450149d18ca2))))))) (q (q (q (q (q (q (w 0x21a60d588689407 0x32356c6ad0019 0x1aac00646a58d4a 0x1aae37e8242801b) (w 0x90a37ec6ff0485 0x1cec1f442438e06 0x1c0e39e83e88dff 0xfa239dc74107d1)) (q (w 0x1d141f4473d8e86 0x1d063a8847287d3 0x11ca3a1c75308e5 0x1d9c2bd44738e9e) (w 0x1d3e3b5857a8e8b 0x15ea3a8c7650af5 0x1d8c2bd47538ed2 0x1c5e3bc87168af7))) (q (q (w 0x1cba378c7790de1 0x1de4355472f8ef2 0x1bfe3bc86fe8d57 0x15ea239c77908e5) (w 0x1dec373457b8ef2 0x1a963bd86a48dcf 0x1c0a37ec77b0df9 0x1dec3a847038ef6)) (q (w 0x1b163bb86c48ea3 0x1bd2374c7770dd1 0x1ddc39446f58eee 0x1cce3bb87328e53) (w 0x1d123a0c7770e81 0x1dc437547458eee 0x1d8e3b8876e8dd7 0x3239ac7710e69)))) (q (q (q (w 0x1dc4121400d8ee2 0x1cee3b8873a8487 0x1b0235cc75f0d71 0x1d7c36a46c18ebe) (w 0x1b863af86e08dab 0x1cda395c75f0e55 0x1d7c3ab47378ebe 0x1ab63af86ac8eaf)) (q (w 0x1c8239ec75f0e79 0x1c8c37747218e46 0x1b5e39186d68ddf 0x1aea37dc7230df5) (w 0x1c8c36346bb8e46 0x1c5639187148d8f 0x7a371c7230dc5 0xfcc00f4723901e))) (q (q (w 0xdc61b8801e87e7 0x7a1b6c36d003d 0x203400f475f8f76 0xdbe1b7801e8ecb) (w 0x7a1b9c373003d 0xfe400f43ed87da 0x1d9e3ef801e87f3 0x7a3b4c809003d)) (q (w 0x204400f476b9006 0x1dc6402801e8edf 0x7a3bbc80b003d 0x201c00f47798f42) (w 0x1e863f8801e8ef7 0xff200fc787003d 0x1ef41fe401d803a 0x5600a83fc8f0f))))) (q (q (q (q (w 0x1e1a00cc01907f9 0x1f5c39143fd8fae 0x1d7e0d4875e8e47 0xdca3b2c7d50ec9) (w 0x6c43a743738372 0x1d4e0d887528e9f 0x1d422bdc1b10af5 0x6c43a247518362)) (q (w 0x1d9e3da87668e8b 0x1daa3b4c7cd0ed1 0x1f6c3b7476b8f82 0x1dc63e287708edf) (w 0x1de23bbc7d10eed 0x1f243bd47798f36 0x1e1e3dc87a08ef7 0x263200fc781003d))) (q (q (w 0x17642cc47818386 0x16323ddc67b0f43 0x234c16f47bd8386 0x99c0f347df8386) (w 0x8042e088ed045e 0x200e16482e08fe3 0x201608181130ecd 0x86a403c5f10ff5)) (q (w 0x9a44fe480980de 0xd9434a880b8d2e 0x19542a5834b06d2 0x202615a8808901b) (w 0xda2407c1c305bd 0x117c06643498692 0x188c40748118136 0xb1c17f48d3936e)))) (q (q (q (w 0x281e01d82ea93fb 0x62a504c72506f5 0x19ca505c2e90d32 0x23f2506c5890c3e) (w 0xbfa507c46d08d6 0x113c2b0498b9316 0x284e18888c09423 0x189417481bb0b15)) (q (w 0x2856248848b01d2 0x19da50bc8e705c1 0x7cc47f4a199262 0x17bc30c4a1b83da) (w 0x6ec0f48214943b 0xb0415e8256943f 0x288e09186a69443 0x16a2512c33b06c1))) (q (q (w 0x289e2bc85f103e2 0x2392514c3a50b75 0x113c1f448e58a3a 0xbec0a74a2b8896) (w 0x35c0b44a2d8432 0x53c108830281af 0x28c60f889a6945f 0x862519c2d31395)) (q (w 0x28a251ac15105f6 0x7a410685890aee 0x28e616788fe946f 0x28ee10b82fd038a) (w 0x195c2f78611146d 0x28de40b81f11032 0x189c51d82130b11 0xc0c17e81270246)))))) (q (q (q (q (q (w 0x1efc40b8611146e 0x28de15882ab1036 0x112c2278a0f0919 0x34c2734a3b8ab2) (w 0x28ac235866101a7 0x28f612187070da6 0x1b4034814b1475 0x29063a9862a947f)) (q (w 0x186450786ad0d02 0x7c40f782f501da 0x864516802b04c6 0x113c51e8a3f0436) (w 0xcfc2ac85570896 0x172c30c4681867a 0x6ac10a4a2d8b92 0x4f40734a3d835a))) (q (q (w 0x5b416a8a4388fa 0x25c3b48a45820a 0x12340a282fe948f 0x155c34588550c46) (w 0x27f41784a498ab2 0x23f2525c0e9028a 0x1ac22eec1c50bba 0x54407980ed024e)) (q (w 0x3b40a648fd82a6 0x1a43584a4d8246 0x23f652688fd00da 0x48c526c2d105fd) (w 0x29462c0862a949f 0x122a529c42f07d1 0x14742ae4a5589f2 0xbc2484a5789f2)))) (q (q (q (w 0x7bc5258a3b14b3 0x28fc10d82190376 0x18a417f4a3b8ab2 0x29762a5869a94b7) (w 0x284252fc0a3033d 0x13242504a6189fe 0x99c0f24a638236 0x16240e2837a94cb)) (q (w 0x7c42d54a678b0e 0x1a5a535c57914d3 0x46c2504a6d8696 0x29c61cf886494df) (w 0x332539c44b0ac1 0x188c17e4a75812e 0x185c2ab868694ef 0x29ee0f7830094f3))) (q (q (w 0xeec1e18a470199 0x7bc51c43bb874e 0x28bc18182ff01e6 0xeec2624a2f949e) (w 0x643b743bb897e 0x33251cc847002a 0x29fe04b8a7d8106 0x12324f3c07913cd)) (q (w 0xd2c1b34a8189ee 0x2a1622c80cc9507 0x2a1e04b8083002a 0x185a544c13f14bd) (w 0x1f2a545c5c90b96 0x2a360d581b10b12 0x288a547c42f0c2d 0x2a461808a23824e))))) (q (q (q (q (w 0xbdc16880fd029d 0x1b1410b81c51522 0x11d426484be9523 0x2a562f886169527) (w 0x2442459c13f1165 0x176c2c34a978a02 0x19cc30886889533 0x22ba54dc5010cb6)) (q (w 0xd9c19d8a9b146e 0x154433e869f054e 0x2a7628085609537 0x2a7e2e485cf0ce9) (w 0x205c550c65b136d 0x2a6e19a8a9a9547 0xcaa54bc5db152d 0x2a9e3558aa58e1a))) (q (q (w 0x1c1c5154aa9862a 0x19cc2b0865d062a 0x14045064aab8cf6 0x6ac3e58aad8bb6) (w 0xc040a2848c955f 0x83433986230c42 0x2ac62808aad0bb6 0x7bc07980ed0d4d)) (q (w 0x197c180848d0e02 0x2a9a559c6230c42 0x2acc33b8aa78622 0x106413d4a2f945e) (w 0x5408b818b03b6 0x5bc3b48a4704ae 0x28c05580a902e2 0x20ec3e6819f0336)))) (q (q (q (w 0x4845174ab5948a 0x152c1a58ab51072 0x1404558878f107a 0xaac15a82a705b6) (w 0x28aa517caaf0562 0x19cc2e78ab18cba 0x23f428085610c2a 0x28be19a8aaf145e)) (q (w 0x8343808a9105f9 0x188c18a8a918426 0x2abe33d8673141a 0x1a6c32c8aa7136d) (w 0x156430b85ef146e 0xaac2a5834b155e 0x176c40d87bf0562 0x1622553c655102e))) (q (q (w 0x188c30f865f1522 0x28dc2178a129523 0xac4155855f0c2e 0x1a9a509c81b0f7e) (w 0x7bc2c68153005a 0x293c17e820d0422 0x1cfc38382cf0622 0x26dc509844b1456)) (q (w 0x2aac28184fb1522 0x206c40f85db154e 0xb6c51788170f7e 0x284e54d82b10556) (w 0xc54517c6ff1549 0x19cc225844f0cba 0x176c0df861d0cf6 0x28de2808a2d155a)))))))) (q (q (q (q (q (q (q (w 0xbfc23381210775 0xc3c1678a210c56 0x1cf432b87050ea6 0x146428e8685106e) (w 0x156c2f885f90bee 0x20ec3e68a2d0c36 0xeec3408a488777 0x196c33985e10bc6)) (q (w 0x1e3c2808a2d147a 0xeee16d8a370342 0xbc40c680330189 0x1da452381170306) (w 0x18bc3218ab5027e 0x1f344b9869b1442 0x195419a8a451076 0x1c72340c34b0a96))) (q (q (w 0x292618883410486 0x1da452380e90081 0x4fc1e583d1029e 0x16dc26284bb0242) (w 0xe9452286310c66 0x29245598676948f 0x178c5238a3b05f6 0x19540d0878f0a02)) (q (w 0x86c0dd883d0a96 0x7c441b81eb03d2 0x186451e8a3f0432 0x20f434085ef0c36) (w 0x28dc3c783350776 0xeee51682db0342 0xfa430d842f0abd 0xdf2340ca2d1456)))) (q (q (q (w 0x11ac246848b01e6 0x28dc47e872d0d02 0xeec2808561089e 0xeee5098a3d05b6) (w 0x187c32e890514cd 0xc44426860091fb 0x8540df832b047a 0x195c1d285bb03d2)) (q (w 0x299c2bb85791032 0x1c0c38a87250eda 0x13ec2a98a2b0dfe 0x17bc47e89b70ce6) (w 0x187430c844b089e 0xb6c1dd88170bb6 0x2aa21ddca13145a 0x241633d86730b9e))) (q (q (w 0x284e23a865114c5 0x284a51dc33b06cd 0x2a344828a3f89ee 0xb6c15582b10bb6) (w 0x298e2e78672948f 0x145454388b30ed1 0xa9c50984c90a1a 0x156c28c8a451076)) (q (w 0xaac16d89050c2a 0xad43c787cb0562 0x28fe1dd8a47147e 0xdea46cc13f11b1) (w 0x291e10d858d00da 0x1c1c543c3111099 0x8f41954a918c02 0x15e452381bf1522))))) (q (q (q (q (w 0x1c54392876d14ce 0x154c34086ff0e06 0x26dc33984fb0ab2 0x1864225844f11fa) (w 0x28b451e85db0c3a 0x1c56167862a8d03 0x6447ec5490979 0xe1c3b4813f074e)) (q (w 0x1284251850d0a2a 0x291441d84750992 0x19da523c6510236 0x195434d4a678cbe) (w 0x28fc3408a469523 0xeee16d83bb0902 0xf1c1e680a50195 0x128425282570ee2))) (q (q (w 0xbc432482d305aa 0x62c34c80970132 0x204c328811b066a 0x1e2c48284f70a02) (w 0xa9c15a82ab0562 0x1f14414820b05b6 0x29641185db0f86 0x208c0528a370d01)) (q (w 0x16a2052c2db0776 0x1a220f6c5f503da 0x1a321ddc2810506 0x54a1e3c2810506) (w 0x221c1b343cd81d2 0x9fc53b83ba8d03 0xb42c64a378502 0x1d1e37f8746947f)))) (q (q (q (w 0x291e313820d05f9 0x29de32b83a50975 0xb41bd86b10e59 0x1a8436180fc9537) (w 0x2aa62e68588954f 0x2aae140827f0605 0xbf2557c3130c55 0x17245314ab38502)) (q (w 0x2ad62bc862a94c7 0x2ade0d681ab042d 0x1aca55cc25d0cf5 0x19ca55dc5e506ee) (w 0x17942008abd926e 0x2b0602785aa957f 0x2b0e03680f302a5 0x283a562c5790b11))) (q (q (w 0x2b1e246849106ee 0x2b26214842f0b4d 0x2e2560c04d1581 0x10041bd40b9812a) (w 0x1f6c42386809597 0x2b3619d82fc8d03 0x161a18cc3190681 0x71451f4acf8af2)) (q (w 0x101c205858c947f 0x173c2e5868695a3 0x2b5630f868695a7 0x2a6a56bc6630d15) (w 0xcd41744ad98912 0x2b76205858695b7 0x2b0256fc3a50b61 0x11d42524ae18af2)))))) (q (q (q (q (q (w 0x157c213868695c7 0x17245544ae58a46 0x179c12e86749553 0x24de49b867495cf) (w 0xdb2574c0d1154d 0x241c5734aeb807e 0x12143154aed8bce 0x2566034895895df)) (q (w 0x1da2578c02b042d 0x2bce00a801d0032 0x86a55cc25f1571 0x227a57ac1c500da) (w 0x129257bc4750992 0x6cc5754af98236 0x2bee28c84bc95d7 0x2bf620084050d65))) (q (q (w 0x2bee090839315f5 0xbfa57fc5230d15 0x17342c34b018622 0x198c3444b038b92) (w 0x2c1e00e836e960b 0x214e200840510a5 0x19da584c5010ab9 0x643b84b0b8cba)) (q (w 0x2c36414801d002a 0x122a587c63f0d35 0x11d453b4b1188d6 0x1ce41cd4a778992) (w 0x4841c984bc9627 0x2c5e1d283da962b 0x2baa58cc0970191 0x147439e4b1b8032)))) (q (q (q (w 0x147439f4b1d8a46 0x11ac52a4b1f8a46 0x211c00e8a3894ab 0x2c862a5881e9473) (w 0x1872591c6010c31 0xa8449c4b258bb6 0x264e4e189c11326 0xbaa228c4510ac1)) (q (w 0x13124e0c1b70366 0x1e22593c1210726 0x2ca63e0881d1326 0x2c1a595c3351381) (w 0x60a583c39f074e 0xdba596c2f10d32 0x19743394b2f8212 0x2cce0b881829663))) (q (q (w 0x12ea59ac3a50979 0x81259bc39f0a92 0x2ce62db85b1053a 0x2cee1ed803507a5) (w 0xbb259ec1090945 0x7c410a4a07940e 0xa86150860a967f 0x29e25a0c47d06e1)) (q (w 0x62a53cc65b0bb6 0x19241784b438136 0x5f40634b458d32 0x2d2621b860c968f) (w 0xc025a5c6ef0395 0x157a5a6c1ad035e 0x1441cd4b4f9592 0x2d4e0fc830096a3))))) (q (q (q (q (w 0x1c1438086ad1446 0x109c21185a696ab 0x7e42d54b4f969e 0x150425d4397872e) (w 0x2d6609e876896af 0x2d6e1bc80f30921 0x187c34d85ef0b51 0xbb25aec6770cb2)) (q (w 0x115c2b94b5f821a 0x66414f80ae96c3 0xfd42998b638336 0x2d9e21d83b296cb) (w 0x1d9a5b4c5db0c31 0x5740b0810100fa 0x21c088816296d7 0xd1419989a096db))) (q (q (w 0x4dc3b349a18d3a 0x176c49b4b6f8266 0x133c09c88a496e3 0x2dd62ec859496e7) (w 0x213a4e7c055139d 0x114c30e4b778242 0x2dee03e837096f3 0x5825bec4530ac1)) (q (w 0x4cc3b34b7f826e 0x2e0e14b82c49703 0x163e01f858f03c9 0x2e160ae805302c5) (w 0xdf25c3c44907ad 0x7925c4c6a10e4a 0x3a443c4947928e 0x2e3632882ec9717)))) (q (q (q (w 0x1d9a492c92506c1 0x12c25c7c0ff0216 0x4ac2584b9188ce 0x2e5607a848c9727) (w 0x12725cbc5f70d0d 0xa5c4d14b9988ea 0x24741a583650d2e 0x2e7651083609737)) (q (w 0x12725cfc1bb1419 0x23325d0c4d3070a 0x112430d48cd898e 0x1374271848c9747) (w 0x6b40d782fc974b 0x2ea609584b2974f 0x2baa5d5c08511ed 0x2eb617482ed05aa))) (q (q (w 0x67a5d7c2c90c55 0x127a5d8c6970546 0x67a5d9c119070e 0xe842d849819302) (w 0x56a5dac6530c06 0x132c43e4bb789ae 0x195c56f4bb988ea 0x2ef610e85b29777)) (q (w 0x5725dfc53b0d2d 0xe142514bc189ae 0x9cc0f14bc38c9a 0x2f1e185815c978b) (w 0x58a5e4c09102bd 0x195c44f4bcb810e 0x75c18282e8913f 0x2f3e2de8b38979b))))))) (q (q (q (q (q (q (w 0x1a5a5e8c33505e1 0x15f447d4bd38a7e 0x2f5e1c2859497ab 0x229617f81211149) (w 0x2f6625084150945 0x15b25edc33b06d1 0x143c24f4bdd89ee 0x12ec03084be97bf)) (q (w 0xeb61d684bc97c3 0x18325f1c66d0b0d 0x16dc2d882030882 0x2f9609f84c48407) (w 0xa8634882a10d29 0x247a5f3c3850b21 0x7a41814be98342 0x2fb626c856e97d7))) (q (q (w 0x2fbe29c84cd1165 0xf525f8c45d0ad9 0x22ba5f9c45d0702 0xcd45e64bf58be2) (w 0x2fe619a818697ef 0x233a5fdc53f0ae1 0x1bc0a94bfd81d2 0x30061c2849e97ff)) (q (w 0x238400c4c03822a 0x11e425048e18986 0xeb609d83ac980b 0x4ec1d38bf311c1) (w 0x9e42f648e180fa 0x301e23c8bc297e7 0x1a5a604c53d0ad9 0xf52605c435086e)))) (q (q (q (w 0x73c10d4c0d810e 0x3046289856c981f 0x572609c47d113d 0x26c0664c15821a) (w 0x30660dd8594982f 0x122a601c4d71805 0xea42d84c1b8a02 0x307e0908300983b)) (q (w 0x12fa5ccc3851731 0x150c25f4c2188f6 0x2f142c84c2388f6 0x2f1631986450b2e) (w 0x301a48ac0e91229 0x1f40b04c078206 0x45432882ee984b 0x30a632782ee984f))) (q (q (w 0x1364615c09102c1 0x30be29b8690985b 0x21b2618c27103c5 0x21d41804c3381ea) (w 0x28ce1a68a32986b 0x12f425f83b11681 0x42c3b54b418cae 0xa5c3064c3781fe)) (q (w 0x75c16982ea9873 0x22ee15c88ba9877 0x16c261ec4690965 0x13741f44c3f8ca6) (w 0x195c57b4c418816 0xcf419f88c095ef 0x311601f81e29887 0x20324fbc45913ed))))) (q (q (q (q (w 0x3dc358480d8d3a 0x140449e4c4781de 0x6400e8778927b 0x62624c7af002a) (w 0xbfa625c45708ba 0x95a626c12b10ea 0x1ac46204c4f863a 0x19dc17086750056)) (q (w 0x19345cc4c5185be 0x195423d8b569733 0x314e09b815a96af 0x58a62ac3290ced) (w 0x200a62bc09109ae 0x17a42cc4c598912 0xd9c4e588ba8bd3 0x22aa62dc6470c7e))) (q (q (w 0x29ec0e64c5d8a1e 0x1c0435686e9025e 0x98c33d4c5f8e0a 0xa8c222860a98c3) (w 0xca463082de8547 0xc0402884b298c3 0x108c1ce4c63825e 0x319e16a875e98cb)) (q (w 0x1622634c3930969 0x176c5464c6b8bb6 0xad451e4a8d8f96 0x31be2ed8a0c98db) (w 0x31c634d85190961 0x1d7a639c8a70961 0x1d7e00a8019003a 0x2f0a63ac12b1699)))) (q (q (q (w 0x2e9a63bc4750992 0x170c4ee4c798676 0x31d43cc49dd83ae 0x2b7e2be8ade98f7) (w 0x28f463ec2a706c1 0x320628c869698ff 0x320e34d86410989 0x1d7a642c641097d)) (q (w 0x1d7e3e985430a92 0x6c40d784690c55 0x32261998344990f 0x26b60d881ad1359) (w 0x322e32d85210d0d 0x21e25c3c065170d 0x2440ac4c8d8a02 0x85a648c121191f))) (q (q (w 0x156c3e34c9380ca 0xbac0188c66992b 0x8cc10081ff1272 0xc143e981a90456) (w 0xe0415f85ec8457 0x75c2c985970456 0x1704546864f0afa 0x67c2a58b488457)) (q (w 0xcec153877f0196 0x16c5d38a3d18da 0x2ce414e805f139e 0x15f42de85b70b62) (w 0x1ecc1d28657151a 0x300c63d422b8456 0xe1448085910832 0x2d26546864f0fa6)))))) (q (q (q (q (q (w 0xf0c048807d1671 0xc1c086815d02b2 0x4ac3ec87990ca6 0x321c180865b0242) (w 0x6b42de8b490f7e 0x15f411587c3035e 0xcb461d422b951a 0xd821e1c3050c9e)) (q (w 0xc1463c8b49866a 0x1f4c0d483c31176 0x32c209875e9807 0x1dfc054819f018a) (w 0x2adc153806500de 0x31fc0908939147a 0x1f0c3e981a9169a 0x6a660187b318ea))) (q (q (w 0x2adc03281211171 0x1d7e60187b3169a 0x1d7c3cc8c790351 0x1c844d683408353) (w 0x16ac215839b0e72 0x240d68ba70b52 0x31d411f823b0362 0x1f3c0d483070f32)) (q (w 0x19ca004ca8d0456 0x13dc51e85a90c22 0x16f425287b30f9e 0x2a3432683850b86) (w 0x6c43158467035a 0x1edc0d782e301d2 0x6a63df81ab0012 0x16ac30784ab0ab5)))) (q (q (q (w 0x16442be87cf0b52 0x176c3e5864d070a 0x144433987c70bb2 0x8ae0d881ad09ee) (w 0x1d7e32683850949 0x119c0d4822b151a 0xb8c07481b10c56 0x1edc0d581af0f7e)) (q (w 0xd045d341a98012 0x31d407d86c30e2e 0x2c00281af05c6 0x1edc11f823b0356) (w 0x2e0d4865b0012 0x32520d4c4110b21 0xd9c2d5869d095a 0x187430b82a70c02))) (q (q (w 0x1f6411d81b1035a 0x1d8c1be83df10a6 0x162438c871d0e4e 0x19bc33683410916) (w 0x321c16f865b064a 0x6c40d58005035e 0x243db823f0476 0x1619d800b08d2)) (q (w 0x2e048830b02b1 0x6b41808005174d 0x254c3db4005835e 0x13644bf41ad8012) (w 0x8ae07489868363 0x2eda11dc30b06c9 0xaec4cb423f80ca 0x1c5e29b856e8577))))) (q (q (q (q (w 0x1c9e185808502c5 0x1f0a3b1c1351825 0x1efa3bfc0050272 0x134444f47c792a6) (w 0x13243e387988f97 0x1edc00287c309a2 0x3a445147c78012 0x1dfc0748bc68f9f)) (q (w 0x6ac0d687991146 0x1f4e00487b70f8e 0x1f1c3eccbc31519 0x1f0c3e987bf08ea) (w 0x6ac17180e9000a 0x1f4e00487b7035e 0x1943e3877f02b5 0x1ecc17180e9156e))) (q (q (w 0x243db81af0fa6 0x11d43ec477f8356 0x1dfc3cc81ad0f7e 0x6ac0d782e301d2) (w 0x1edc3e380050f86 0x10745f940058012 0x6ae2648b988013 0x1d8a0d6c4d7180d)) (q (w 0x19345d041af89a2 0x1dfe2e48c408ec7 0x2aea3ccc64f1875 0x134447047b38a0a) (w 0x1efe32789dc8f6f 0x2bb23e1c00f0fe1 0x6e462d47c784b6 0x16d431c85b88fa7)))) (q (q (q (w 0x16e603f87c28b6b 0x2afa3e1c40315f9 0x141442947d98806 0x1f4e2ea87d28fe3) (w 0xfa2429c1c31145 0x2c6a470c4f909fe 0x2b0447f4953803a 0xb7c140831101a2)) (q (w 0x242c180821505c6 0x23fe00281f10592 0x23fc10a825d05bd 0xb8a47fc1f10592) (w 0x23fe16488ff0046 0x15e40f8897f842e 0x261e51885cb0386 0x85c51885cb11fd))) (q (q (w 0x18aa47fc57903e2 0x72417149978e9e 0x7cc0348216935b 0x28f60028b8893bb) (w 0x12ca546c1f10601 0x2d5255bc471024a 0xc0417f81f70622 0xc4c17e4abf800a)) (q (w 0x24cc2d44aed8622 0x53a499c2830502 0x20ec5794afd8256 0x2c6e1848b5e95e7) (w 0x54c0a880d11535 0x4942584b4d800a 0x1c0c3ad852a96bf 0x2cbe08e8b2e9713))))))))) (q (q (q (q (q (q (q (q (w 0x2e6632a847b0989 0x2e861f484fd0915 0x2e9e00286b1147a 0x2fce09682d10601) (w 0x24a628289290915 0x1435086c301f1 0x301e1848c8e9807 0x572609c25b039d)) (q (w 0x30d261dc1350202 0x251c6134c418256 0x2b6a4a3c1150ca2 0x316e183811503aa) (w 0x562633c4d502c5 0x2b12636c307022a 0x181434d4c758bb6 0x31ee09b815898f3))) (q (q (w 0x241e2ed8907136d 0x31fe183811515b5 0xb542518b8506d9 0x45432882ed0c92) (w 0x6cc26b8c5b060e 0x267262dc33518fe 0x267632985bb0ba6 0x6400a801d003d)) (q (w 0x4bc6014c7f8f2a 0x156a643c12b025a 0x186a64ac4df09c6 0x2e5a64bc27f0512) (w 0x14ec2b84b978c42 0xd2c4d24c9988ae 0x1e0424487bc934b 0x326e0e185db141a)))) (q (q (q (w 0x313a64ec4e30e85 0x6140c3829f04ea 0x4c213ac19b0332 0x4c617f82fd009a) (w 0xa7e02980570979 0x4429c813d1681 0x177c46040118036 0x142c585890812)) (q (w 0x195c1d2899e989f 0x19842928686933f 0x32864388688993f 0x1ac4651c7390739) (w 0xac41558242994b 0x69c10c82cf0dbe 0x1444ac806918c6 0x3b465280051752))) (q (q (w 0x142348ba901e6 0x329e540856c994b 0x1429285271181 0x2176165885c9953) (w 0x18c631886450949 0x32ae2af84030ab9 0x177250dc0051435 0x1435045dd800a)) (q (w 0x36002800c8d43 0x283a352c0050d49 0x143584a0f800a 0x1a9e00286a68d63) (w 0x1c12356c0050d59 0x143834705800a 0x1c0600287008e0f 0x1bf2355c0050d55))))) (q (q (q (q (w 0x1412146fd800a 0x2b1e0028ac68487 0x2302482c0051209 0x1456c48c1800a) (w 0x2a9e0028aa695b3 0x2a6a574c00515d1 0x145244a9b800a 0x288e0028a229493)) (q (w 0x310a5aac00516a9 0x146284c43800a 0x311e0028c4698a3 0x7ea002c00518bd) (w 0x209262fc6ad0df2 0x2b7a5eac82317aa 0x1ab43824adf8b7a 0x1ad635086b4995b))) (q (q (w 0x1ab43764caf80e6 0x643bd4cb1839a 0x32ce419801d002a 0x24ea65ac6b107d1) (w 0x32de280849105ba 0x32e618086270b51 0xcfc4854cbb83e2 0x70c1714cbd83ee)) (q (w 0x176c2cc87a8997f 0x330632386350bb2 0x1974661c5e51181 0x331633b867b0cbe) (w 0x9de13c82770315 0x16d4495c1b51255 0x1bfc3aa8506998f 0xb840158cb09993)))) (q (q (q (w 0xc1c5b64cb185be 0x22bc144890a9997 0x141427e8c431182 0x185a666c329064e) (w 0x333e2fb8687084a 0x300a668c4d111e9 0x146c39f4cd381a2 0x10442b64cd58a3e)) (q (w 0x135c24f4cd78832 0x336e1c3811319b3 0x337631f86470645 0xb2466fc12b05fd) (w 0x2eec43c882899c3 0x17542e985c119c7 0x1fb40e186a899cb 0x27c0c14ce599ca))) (q (q (w 0x574391808d01ca 0x1ebc4da8b8502c6 0xfc412580e901ea 0x33a61a5884699cf) (w 0x13dc2b78519109a 0x339c1ab833b19ca 0x15d2675c35506a6 0x339c1ab84631502)) (q (w 0x16ca1abc35506a6 0x16542c8821d0c5a 0xd5c162848f06ea 0x339c5dd882908d2) (w 0x9442e9824b0b7a 0xd4c1aa85d50ba2 0x1eba1abcceb1076 0x3a407a812102ba)))))) (q (q (q (q (q (w 0x1232540c879109e 0x16f46714ceb8a02 0x339c2808ce51076 0xfc42e983571966) (w 0xd542ea83fb07ee 0x16f45f3435786a6 0x2f9e2ea85d10c9a 0x211c671c5211099)) (q (w 0x2bda672c33b0696 0x2c3416482ff0242 0xd5c40e833b19ca 0xfec1f883f71966) (w 0xcec16488a499db 0x16ea452c6330c5a 0x4840b085b3078a 0x338417f81e90f5e))) (q (q (w 0x229441482c91216 0xcec2ea85d30c5a 0x33be087815c914b 0x338417f87af0242) (w 0xb62678c33b0592 0x12fa16cc2550022 0x192a4e9c84713a6 0x2c3432b847505b2)) (q (w 0xfc42eb88a519e2 0xb6c2ea83fb07ee 0xd5c40e835519da 0xd5e5f3883a85b3) (w 0x16c410e83b70b29 0x17542e885d30b66 0x8741db85b4914b 0x229431685930b22)))) (q (q (q (w 0x22962ea85d10ba6 0x1ebc67284d91065 0x174c5dd882919c2 0x1c92676c33b0baa) (w 0x122456582890d56 0x163430e8619004e 0x2834487821b0f02 0x176c4698329064e)) (q (w 0x33c65798acb8386 0xfc43f68ced0b7a 0x33b62e383fb07ee 0x20cc26c8ce11891) (w 0x17045dd882919ca 0xfc42e982a719da 0xcec2ea83fb07ee 0xb1c66f42d985b2))) (q (q (w 0x189c6354ce585d6 0x2f9c17f81bb15e6 0x1944414812b19ca 0xfc41fb83fb1892) (w 0x1ffc19d83550992 0x31ae26b835305b2 0xbb45d6864913a1 0x27463288115170a)) (q (w 0x17542e982251779 0x2eb42c78c1c975b 0x192416a84a315d6 0x92c17482ed0c7a) (w 0x163e32885d50ba6 0x2bae2ea85d31839 0xd4c635811b0b1d 0x2ef616c87ff06aa))))) (q (q (q (q (w 0x11a4635cba91891 0x15c030882902c2 0xfdc1f883930762 0xbaa672c81d07f6) (w 0x4ac0dd8b0d1196 0x5846248303042a 0x88402a82990fda 0xa9c67285bb03d2)) (q (w 0xfec1fb83f10ba6 0x232e575833b0baa 0x1614672c32b0ce9 0x1c3c579848f037e) (w 0xba4353864f01d2 0xb440dd802505d6 0x8643118629059e 0x8843f682fd042a))) (q (q (w 0xfdc1f882a703d2 0x16ea676c7ff07f6 0x232c6768cf38782 0x17542e9804315d6) (w 0x232e40e87ff0676 0x48409581610f5d 0xf141d28829187a 0x8841024ced8726)) (q (w 0x9442e98ced0b76 0x23bc6354ced8baa 0x87c5dd882908d2 0x16cc2d882050726) (w 0x175412885d319da 0x1ffc5de881d06aa 0xfdc1f883fb05b2 0x23be67985b2843f)))) (q (q (q (w 0x1eba635c5d50ba6 0x11a45d48ced821a 0x16c41c98bbb1052 0x81410e822105d2) (w 0x9442e9821f18d6 0x2ef4465881d0baa 0xb643ff835506a6 0x1cfc399839c843f)) (q (w 0x24a46268ba51197 0x4ac4578c3d0856 0x196c234859d0b8e 0x1c8c0218ced18d7) (w 0x20a442380e9020a 0x195c3298a0705da 0xd5419d821f0c5a 0x207416c87ff06a6))) (q (q (w 0x2eb40f2421f977a 0x31ac6244ced8496 0x33b417480e9021a 0x24a439f87450afe) (w 0xfc423485250c56 0x16742e383fb07ee 0x1a242178043001e 0x2f92635c84d0cb6)) (q (w 0x14646358b0d0762 0xfec1fb83f1109a 0x20741aa8ce90676 0x1ffc32482c7177a) (w 0x87c31e835305b2 0xbf40f488ee977b 0x18f419d85d50ba6 0x274a635c21f058e))))))) (q (q (q (q (q (q (w 0xcec17f81210696 0x1924163863d18d6 0x81447749d3843e 0x4441748163175a) (w 0x274c4148cdf0f5e 0xb545de87230062 0x1ffc10f863d058e 0x175412885d305b2)) (q (w 0x87e1a983550676 0xb66316863d140d 0x8621a9c1f105f9 0xb241a948ef83e2) (w 0x58406f816286a7 0x281e0d08b7c93a7 0xcec1a58bf5108d 0x164210fc21f1082))) (q (q (w 0x17445bec3850c9a 0x3d40a74bbd8baa 0x140465b848a98d7 0x123416e8676996f) (w 0x32dc500846b0cba 0x14642ad844f0896 0x32cc34f85010d36 0x1d245d2870299d3)) (q (w 0x18945d3845501de 0x1a1c2f084250092 0x196c30d85ad0b52 0x1a7442385f113da) (w 0x174c2eb8ce90aa2 0x171c1fd83f707e2 0x207410a82190382 0x193c32681f10ffe)))) (q (q (q (w 0x1fb410f82a70c5a 0x92c41d82c50162 0x4ec3914ce984a2 0x2c4a676c9d302c2) (w 0x16a42d586b10be6 0x1a4247862508da 0x233c5868ced1892 0x1941fd83f707e2)) (q (w 0x339c17487fe9627 0xe2440e8b1301d2 0xdd43f683850796 0x6ec01285930b32) (w 0x17542e882150432 0x7c43f643cb8fda 0x1d1e3a384549627 0xa9c6748b130795))) (q (q (w 0xf2e1af835d1076 0x20a2589c5d317a5 0x195428c85631502 0x1ffc42386930d2e) (w 0x13dc33b83350cb6 0xc9440e85d30bae 0xb4500456386ca 0x21e464f848b1503)) (q (w 0x339e2f885c708d2 0x339c674c4cd1619 0x10942b9857109ee 0x1a1c2f084490a32) (w 0x17c432d89ed0c36 0xfdc1f88b13108e 0x310a673c81d07f6 0x178c2258ced8a3a))))) (q (q (q (q (w 0x27b430d86870bc2 0x171c2f8865b17ea 0x122c0168ba699eb 0x7c45f9812f089e) (w 0x156c234884910f2 0x195428c8829109e 0x33d442386930d2e 0x20746738cb30a02)) (q (w 0xfc42e985d7054e 0x87c2e383fb07ee 0x16621e5c3cb0fda 0x17542e88ce7870a) (w 0x134c2b94cf58c9a 0x33d40dd8b3e99ef 0x1fb441d82a70796 0x2cfe2f188c08797))) (q (q (w 0x1ffc183810d05dd 0xa9c10a81bb0386 0x33ee1c989f299f3 0x7c46208cf90f5d) (w 0x18f432a85191052 0x1fb434986970c5a 0xf2c2eb85d3043e 0x70c17587fe99f3)) (q (w 0x18f40f882150376 0x7c46204cfd8c5a 0x14640868c4919ff 0xfc41fb8cfd0d36) (w 0x1ffc17482a707f6 0x2b140dd835d0386 0x174c10f85db0fda 0x33e41af83cb0bae)))) (q (q (q (w 0xe4c26883da99fb 0x8642d587af00ca 0x33f458681f1014a 0x18740e184490ffe) (w 0x16742e28579158a 0x1a7465985db0afe 0x33e41fd83f107ee 0x33e615387ed0796)) (q (w 0xbaa67ec06f0431 0x1a141814d01866a 0x211c51383ca9a07 0x12421e5c7ed19f2) (w 0x207442f80f5199a 0x20ec2ca88fb06ea 0x27b430d844d0bb6 0x17542e885c70be2))) (q (q (w 0x12d42d2861899f3 0x2bcc09585db186a 0x195428c85931052 0x211c34986970c5a) (w 0xc1462487ff19f2 0xc2c1af82270446 0x17442e985d7054e 0xb0c63f821f0baa)) (q (w 0xf2c1f883fb07ee 0x20cc34e8bd299f3 0x174c2ed861d08a6 0xfdc1618c7f054e) (w 0x87c1e583f107f6 0x341e2ed8b789a0b 0x3426316863d10c5 0x17440eb85c30b25)))))) (q (q (q (q (q (w 0x170c5de4d0b8baa 0x343e427881d1a1b 0x32c422985e30c39 0x8ec29f83251966) (w 0x4ac096812f0f5e 0x342c3ff82c91a1e 0x18b432a85191052 0xfdc1f886930d2e)) (q (w 0x174c41d820b07f6 0x32c43ff4d0b8bae 0x20744608c5b059e 0x4bc28084fb0ce2) (w 0x171c687855b025a 0xfdc659883b0416 0x200a688c3fb07e2 0x3a43ff8d13864e))) (q (q (w 0x2bc03d81591636 0x2c6e1fb8251033e 0x7343ff832705bd 0x4dc391802105b2) (w 0x18f41678b1b0266 0x1a6c46086e90c5a 0x344428c851b19aa 0x17842f185f50be6)) (q (w 0x82c2e3861d0c36 0x32cc22985d70ba6 0xfdc63f8d0b0d3a 0x297258dc3f107f6) (w 0x174c2eb8a5d8caa 0x344458d88289a23 0x534074875e9637 0x18ec32a88290256)))) (q (q (q (w 0x20742af85190d36 0x6842b084f70a02 0x32cc2298b1b1892 0xa9c685835d0d3a) (w 0xfec1fb82c318fe 0x87c67c83cb07e2 0x341441d85d70ba6 0x3416229861a9637)) (q (w 0x342e0d880e91005 0x170c5de85630ae1 0x1124229883b1066 0x27b430d85190bb6) (w 0x211c32d85f11332 0xb0c63f8cf91636 0xf2c1f883fb07ee 0x1c8a2b1c2a7043e))) (q (q (w 0x5841ee8061007a 0x6c426c83db13a6 0x112441d85c30122 0x1a7c4f6861b0bb6) (w 0xf2c15388470be2 0xf62b18b1b19f2 0x19c4500802f05c9 0x1d6c2948879119e)) (q (w 0x1ffc07a8ba50e06 0x170c5de87bf103a 0x176c2f0844d1076 0x15444cc89ed0c36) (w 0x17c42e885c70d3e 0x20ea226c8470cb6 0x31223dfc5db1a1a 0x158c1ae803d089a))))) (q (q (q (q (w 0xb0c63f8cf91636 0xfdc1f882a70796 0x2e8c2b9403d87f6 0x18a428c82ff0d0a) (w 0xf2e0958ba9096a 0x2432226c6530d25 0x94410282c3015e 0x67a2b1c21f07ee)) (q (w 0x158c4e9c05b00be 0x7a458dcc350a32 0x4ac1e583930b6a 0x17545dd8829054e) (w 0xf4420844d108e 0x31242eb85d3043e 0x2e8e1f883f707f6 0x7a467cc3930b69))) (q (q (w 0x14840958c35096a 0x2eec4148ba31966 0xfdc1fd8c490baa 0x2104226884707e2) (w 0x175c2e9821f007a 0x207426988329747 0x4ac25a8c3d0a42 0xe4c5dd88291a1b)) (q (w 0x87c22688470baa 0xf442085d70ba6 0x20a40958b1a9a2b 0x16d42d881e90cae) (w 0x21042ea8ba31a2a 0x31242e9821f007a 0x2c6e1f883f707f6 0x30d4102851913a5)))) (q (q (q (w 0x87c12881e90442 0x33f43f64ba38256 0xcd463f8365060a 0xfec1fb83f10146) (w 0x1b42028cb498ff 0x86430c861b00d2 0x31fc05782c30fda 0xc0434282c90ffe)) (q (w 0x9441538bf30606 0x149c09585c707ee 0x210422688470a4a 0x175c2e9821f007a) (w 0x20746528ac698ff 0x1b42de84d315e6 0x171c1fd83f707e2 0xbba68ac5511082))) (q (q (w 0x18f431682f106b2 0x3ac19e800486b3 0xb2467081c3037a 0x3a401583590ffe) (w 0x345410d8afd0376 0x15c40f781eb09ee 0x2c416180c30fda 0x113442385c7054e)) (q (w 0x174c10f803d1082 0x134c40e4d178bae 0xb1268dc0f51a33 0x17043f64d1d844a) (w 0x346c1718afd041e 0x15c268dc8410592 0x1ffc1ac8179079e 0x31fc68b8d1d1a36)))))))) (q (q (q (q (q (q (q (w 0x1464293819b033e 0xfec62482510496 0x113442383f107ee 0x174c10f803d1082) (w 0x34621accb1b0bae 0x15c263fc12b109e 0x50402983cf168e 0x12a468b819d01ca)) (q (w 0x31fc1ac85270a32 0xfdc1fd8c491636 0x2104226884707e2 0x175c2e9821f007a) (w 0x2d1e2e082c486b3 0x1dfa68bc2510496 0x9468a86190d62 0x86410a868500d2))) (q (q (w 0xd643f68bf30606 0x149c68b80b10586 0x4ac5d185bb18fe 0x113442385d5054e) (w 0x174c10f803d1082 0xfec6248b1b0bae 0xfec67483f107ee 0x1ffa1acc3f107ee)) (q (w 0x14644878c41014a 0x16c2de819f15e6 0x8843f6820500be 0xfc412882a703d2) (w 0x210410f83fb07ee 0x1ac4651405b807a 0x11c45cb8af51747 0x12c402887ed15e6)))) (q (q (q (w 0x34342e085bd186a 0x195c414812b0a42 0xd64659805b0b76 0x113442385d5054e) (w 0x174c10f803d1082 0xfec6248b1b0bae 0x2c6c1e083f107ee 0x31fe27b891086b3)) (q (w 0x2e5c63f85dd189d 0xcf4312846f08e2 0x3134258805103d6 0x20a409583cb1882) (w 0x15cc2ba85190a72 0x2d1c3f68af308c6 0x92c15385c10b7a 0xfec1fb83f104a2))) (q (q (w 0x210422688470b8e 0x175c2e9821f007a 0xfdc1fd8c491636 0x28a21acc35907e2) (w 0x17542e983cb8cae 0x1a922bac03d1082 0x1fb4579873115ea 0x10ac2e085bd073a)) (q (w 0x30d4639847100a2 0x4ac29084b1096a 0x32cc02d85751052 0x113442382a706b2) (w 0x174c10f803d1082 0xfdc1fd8c490bae 0x1d1a02dcb1b07e2 0xd662e384fd0a02))))) (q (q (q (q (w 0x18642bac427126a 0x17762ed87b30c3a 0x2bca2bac7c30ae9 0xfdc1f883fb0bba) (w 0x177408d881c8bbb 0x70c3ff82e901d2 0xfc41fd8af30376 0x18f42dd474787ee)) (q (w 0x1c8c0f283a905d6 0x174c1258109023a 0x33ca3e1c6510baa 0x1f0c176858f0c7a) (w 0x16f42ea85d30ca2 0x163c56587fe8b1f 0x2bcc3f685c7054e 0xfdc1f883fb0b7a))) (q (q (w 0x121c5d488288b1f 0x16ec50a8393074a 0x79450582d909ee 0x1ffc2ee80e905d2) (w 0x7a42c7881d125e 0x16f45798747042a 0xd742ea85d3054e 0x312401e884106be)) (q (w 0x1fb41f883f707f6 0x94412582c50162 0xf442085c100b6 0xbfc3428b68858b) (w 0x2bcc25a84b30c52 0x4ac61e881d177a 0x16d43298393108e 0x2eec41482a70b66)))) (q (q (q (w 0x21042e985d5058a 0xfdc1fd8c49007a 0x70c3ff42d987e2 0x2bcc0f282eb042a) (w 0xfdc1fd824b054e 0x16c1af835d07e2 0x3c31e862d03d2 0x1fb416c8251040a)) (q (w 0xdd45fe82ec890f 0x164c2c8881d03c6 0x814007848717ce 0x944125862d0c7a) (w 0x16c1af835d0ba2 0x17541628bbb1052 0xb6401e88410ba6 0x121e575820480b7))) (q (q (w 0xb1412882d900b6 0x2ea202dc03d1082 0x4ac16cc3010c52 0x16c40f483930b1f) (w 0x17545dd88290b66 0x14642b145dd8ba6 0x4ac0f48201186a 0xfdc1fd8c4900b6)) (q (w 0xb145dd882907e2 0xf442085d30baa 0x2bc28c890c8ac7 0x16d41c983a9096a) (w 0x4ac16182510ac6 0x2eec414821f00b6 0x21042e985d5058a 0xfdc1fd8c49007a)))))) (q (q (q (q (q (w 0x2f9c40e405b87e2 0x16443168bac858b 0x158e2ea85d10b2a 0xdd424780e902c5) (w 0xc2c04888a50ac6 0x210402d8be7103a 0x18b42c94563807a 0x6ec0e185b31076)) (q (w 0x174c10c821b03d2 0x16423a3c5d50ba2 0x92c3e1c593188a 0x2072452c5d50ba2) (w 0x2f9c2b1882908d2 0x21042ea85d31776 0x30f440e4563807a 0xec0ac8c570242))) (q (q (w 0x16d4117839303ce 0x24418582db0496 0x174c2ea8bbb1052 0x384085872283cf) (w 0xc04090819702b2 0x2bc0f381e90592 0xc2c2b180910b72 0x16c10f82510586)) (q (w 0xb6c1fb803d1082 0x164c316848681c3 0x85448781bb1076 0x1fb42e8825103d2) (w 0x229467841e78baa 0x1fb40f385b30c5a 0xfc42e982a701c2 0x17542e383fb07ee)))) (q (q (q (w 0x38616d803d1082 0x2b2a0f3c0ef1039 0x18aa243c7ed0b8e 0x16f441d456388e2) (w 0xf41538841090e 0x1a0c31545b981c2 0x24360858158914b 0x16e250ac12d0961)) (q (w 0xf442080e10b82 0x223c62d881c81c3 0x2bac28c8393040a 0x194c34d8c3f0b66) (w 0x175412885d30bae 0x11a428c89808b73 0x316c14d881d111e 0x2bac1c982050586))) (q (q (w 0x1ffc12885b30b62 0x174c1fb85d501c2 0x16c10f803d1082 0x18402e819e9303) (w 0x404099815c9453 0x136466587231597 0x3402575c3071452 0x9444e98205043a)) (q (w 0x3843ff8307043e 0x87631e862d00b6 0x135c4ff8c5b128d 0x32cc4a8881d17ce) (w 0x8742da839315d6 0xfc41fb83fb060e 0x1ffc2dc88470ba6 0xf4420805b01c2))))) (q (q (q (q (w 0x8764c0863d043e 0xfc65b68acb06dd 0xfc426c854f0439 0x16cc32986571052) (w 0xfec1fb87d70ba6 0xc1c01e88410baa 0x2604414421d80b6 0x210410e85af074a)) (q (w 0xf041f8421d807a 0x16c3eb8307043a 0x87407087fe843b 0x223c28c8a28843b) (w 0xec44148393043e 0x87e01e8841043a 0x16c0708c6d0ffd 0x207410e806100ae))) (q (q (w 0x4343ff421d843e 0x1540ac805b01c2 0x16c4110820500be 0x1ffc1838d090b76) (w 0x175412885d301c2 0x87401e884100b6 0x16e507848a807b 0x2ea2070c94b05f9)) (q (w 0x22e210ec12b14b6 0x12b4181421f8122 0xc2410f422193e6 0x9841328588843f) (w 0x175c32a8c2e87e3 0x154c30e43fb8ba6 0xb2c1668a1a8a9f 0x16e635288b68b5f)))) (q (q (q (w 0x26aa038c6b500e1 0x1c0235ac399025e 0x13f433948b78dd2 0x88467f49478cba) (w 0x4e425e422183e2 0x18b431e82ea9297 0x260626884bc92a3 0x12ea4d5c0e91749)) (q (w 0x1c1c3ba49ff8a72 0x296e2fa88c08eeb 0x2302565c65b0ce9 0xcd41b54aeb850a) (w 0x2d1e18888c09637 0x285a5d6c5210ab5 0x177c6614a1781ea 0x3c40758b54977b))) (q (q (w 0x30be0dd859897fb 0x78a61fca230e01 0x148448c4c458076 0x31b627d855a9233) (w 0x33e06780a30e45 0x1232661c0eb1969 0xb2c16f4ce9941e 0x148c2fe868699e3)) (q (w 0x14e4263856c99e7 0x13f45884d018a22 0x34362d282169a13 0x1a406580cf0d61) (w 0x33e01e806500da 0x49468ac0ed029d 0x7141bc858a9a2f 0x7cc1cc89f29a33))))))) (q (q (q (q (q (q (w 0x3476511814c9a37 0x2b7a68fc4cd1309 0x34864148adf8cae 0x86c691c06f034d) (w 0xfa446086e3037e 0x34963d785c709fa 0x137c6808b931051 0xc44692881d1992)) (q (w 0x26dc66785c7109a 0x18642fc865b0ce6 0x176c30e87d90892 0x34963f687af1066) (w 0x15d6037814b0ae9 0x345c693c1ef0d61 0x15d410c84cd1052 0x13742b683e91992))) (q (q (w 0x11243ec8d250a32 0x171c57a86190c3a 0x176c33984f7199e 0x1ebc3f688330cb6) (w 0x1c1437081a68aeb 0x2134692c3111a2f 0xad432d89b70b8e 0x1fb42ba82b10556)) (q (w 0x34ae37181a69a53 0x34be2e38d2d87d2 0x101c5688a471531 0x333c30b86851a5e) (w 0x176c33984dd056a 0xc444574a478cb6 0x1f643098d2f9182 0xac469484dd148e)))) (q (q (q (w 0x26dc2e385750556 0x196c2ed8673199e 0x13f462145758fda 0x196c33b8a478b8e) (w 0x59a698c5f71a53 0x11ac24684e701da 0x19c438288c10daa 0x2f9c40e8d310622)) (q (w 0x171c30e85e30bc2 0x1a1c2fb85f9109a 0xd62699c7af0cb6 0x2304130821b00de) (w 0xd6620185c709fa 0x19cc33a8311058a 0x17e42fb8d330c1e 0x1fb432d884d0d0e))) (q (q (w 0x21042ba883b0f5e 0x233c0a5821a9a67 0x164c41483750376 0x174c2de8bbb0b22) (w 0x2f9c40e85d50ba2 0x2304193885c9777 0x193c3ff80f5174a 0x17e42fb881d1776)) (q (w 0x186c5f385e30bc2 0x21763d785c70c3a 0x178c3078a47115d 0x109432d887f0cea) (w 0x3d46074a478fe2 0x2e94372802d0296 0x171c46086ab1622 0x1a40a58ce89777))))) (q (q (q (q (w 0x2eec142821900da 0xc4430c85e30ce2 0x2eee3d785c70d0a 0x1d6c31584690a51) (w 0x1c0c1898c0f8ea6 0x19cc26e83590e7a 0x2eec45785f90c1e 0x196c2e387f1148e)) (q (w 0x20ec420885d084a 0x210469982c50f5e 0x33a62ba883b0fda 0x291e2128bbb148d) (w 0x3343a68037019d 0x194037879508aa 0x207467a81bb0436 0x17842248425148e))) (q (q (w 0x27b44cc861b17ea 0x196c01e8ce90be2 0x15d441d87af0fda 0x13f42828b46819f) (w 0x17dc30886730cea 0x196c2e3884d0d0e 0x19d4695877e948f 0x2d1e523865b10fe)) (q (w 0x34b25ddc5c71a49 0x22bc308867309ba 0x196c2e38b471776 0xaac1588a47056a) (w 0x174c2938d2099d3 0x349628286729a43 0x34846748d2b8bc2 0xaac41d865b148e)))) (q (q (q (w 0x210416288410562 0x2eec5a342c59076 0x2d1e15882ab056a 0x10a4674c1f10b59) (w 0x2fd42f88b471a5b 0x33225a3c65b1332 0x171c43f8d3389ba 0x7c41cd85ac9a6b)) (q (w 0xc443838ca90e72 0x6ec4ee85c71a6a 0x207467a8d2d0fda 0x2fd430b85e1168e) (w 0x196c16285f11332 0xaac2ba883b0f5e 0xb163f680cf0562 0x18544578bbb0ce9))) (q (q (w 0xaac15882c50c26 0x1fb432d80cf056a 0x1a1c698884c819f 0x1b5406942c58cb6) (w 0xc44460870508d6 0x171c2f182c50ce2 0x1a1c2fb85f9109a 0xc441ac40d38cb6)) (q (w 0x1ebc33986750c3a 0xb142f080d2858b 0x213434385f90bee 0x11a438a40d38cb6) (w 0x23043a9875b0a52 0x21fc26e873d0e06 0xcaa162c65b0b8e 0x1aac5d2870d01ea)))))) (q (q (q (q (w 0x1ab22bac5c71182 0x18ac076875312b2 0x184e56184e3174a 0x184c39e8703181d) (w 0x196c2e385750626 0x178c2f885f9058a 0x1ebc30e861b0bb6 0x1bc22a42c581a6)) (q (w 0x22bc2f18d288c27 0xcfc2ba46d58c1e 0x183c45786d50622 0x14a236ac7af0bc6) (w 0xd643ad831319be 0x13742fc86850e06 0x1b5433986750c32 0x1ebc32d85c7058a))) (q (q (w 0x17dc30d42c581a6 0x34ac1624359884a 0x34e32d80d306b2 0xcaa162c5db06ad) (w 0x171c355870d090e 0x46c269849e890f 0xca42c687ff06ea 0xd5c3f68487037e)) (q (w 0xb1433a8c7f0622 0x266434388410bf2 0xd5e40e865b109a 0x17c4162c2c51081) (w 0x1b562e38d32890f 0x1c1c3a686131469 0x6ec67a46138b8e 0xc443098285042a)))) (q (q (q (w 0x22bc30d86d510fe 0x178c2f0883b090e 0xd5c1ac881d0bb6 0x1ebc41980cf01a6) (w 0x100c66446138fda 0x184c339861d09ba 0x171c069835706b2 0x33c3f688330cb6)) (q (w 0x34a4188857481a7 0x122c0768a3c86af 0x18940f984f7194e 0x16b42318d1f099a) (w 0x348441488410b4e 0x22bc1ab85270852 0x176c30885e11076 0x291c28c82b50f2a))) (w 0x7ce3d782b10556 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614299400529598587940015374877212676),(4,1941645),(5,92919001432212),(6,220453289377796),(8,1040455223477985427),(10,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(24,846777897163235461),(30,1925297),(45,262471096758649569837196558340),(56,885524789128048197636),(82,8412530502476195242009),(92,5435883867156147364742822828769284),(103,8670726402952294826017),(105,8670726402952294826032),(107,155037179535383),(112,69825297104934),(152,10256777048638680662034),(185,1126021967399051411),(212,73753035317191154398240964),(213,125908847091925),(214,125908376821907),(215,127008022667411),(216,1013411082570768532),(229,10773132750418941878276),(230,10773348923201055662084),(231,10773348927599370608644),(241,810742502202318980),(242,1026915284316102788),(243,1058462464221552659),(246,56631425884201),(249,4766923375819688080041031439294468),(253,10847144907794660253702),(257,628947897455209185317934907527),(258,95668787273862),(259,126455112851590),(260,126455515504774),(270,47833453936665),(271,99517144965270),(272,3800484190579448946713),(277,990910679572062229),(285,1153025970829336729),(287,959350843336982537),(289,1806001728584532012),(314,70730351792705522560581780),(315,130306893258900),(323,3355828239),(332,105014636109975),(333,113260906021007),(335,999917878961578119),(336,77380661420849021262217422),(337,16040902799),(349,936844941103079560),(354,129206911344742),(364,391851653038546966),(372,846777897163456660),(377,846777897163497605),(396,1432213958991274030),(418,1148546560659128482),(420,1153061704688861359),(425,56629010014249),(427,39048648477435867544616620505518407705),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(459,56631426146311),(470,8191327264457945718919),(473,1035945575865442438),(477,69827176046639),(481,125906632220841),(483,69825296998447),(485,1071983720075550886),(486,81915763957768),(500,1837526928123871308),(502,923326993851793540),(504,55531914371117),(505,932334193106534532),(508,986377388634980484),(509,1153061708111814871),(510,119860593524899),(550,9445881521099197178046),(552,436899746557460497),(569,14351972260597132320786),(575,69825901404230),(579,1058463018944159853),(591,990910679573102740),(595,9261364524272049627284),(606,999917878962077846),(609,123709488226454),(633,9371954918370892693659),(662,38085074455495893823635532),(679,486442092446064688),(689,549493036447842323),(701,213861857525859),(711,47833453740057),(714,1062977070777794724),(717,34088216289321),(727,262474420123940274566078980100),(730,1071984270166769830),(732,3172948079714691497988),(750,1108014716520554521),(756,73752924623204367514050724),(757,15906668716),(758,15906472108),(768,13503584176538181550126),(772,139654017630414),(773,131407076245678),(774,139654017433774),(792,1022438075987951764),(832,9445876983410548113534),(843,1153061708313116862),(844,125355601207437),(848,213856219611140),(849,122058542596243),(850,216055242866692),(851,218254266122244),(852,414377898519330836),(853,1751958533056086060),(854,222652312633348),(855,3318039),(856,224851335888900),(857,486444291267928132),(858,56630687612935),(860,3318025),(861,3350793),(864,3318031),(866,3252501),(867,3350805),(870,101715093651496),(871,3350807),(875,3350811),(880,3318049),(881,3350817),(883,3219749),(884,3252517),(885,3285285),(887,3350821),(888,3186983),(890,3252519),(891,3285287),(893,3350823),(894,1769972931565568044),(895,1751958535203831884),(896,1783483730447679532),(897,1769972933713313868),(898,1819512527466643500),(899,1842030525603495980),(906,67076786634811),(907,9445881507354093748439),(912,3350847),(913,129202415255684),(915,972870438513442949),(916,3252549),(917,3318085),(919,3187015),(921,3252551),(922,3285319),(923,3318087),(925,1806001730732277836),(926,1824016129241759820),(927,1783483732595425356),(928,14647120165776485146642),(929,14757800630218742456338),(930,218259904036963),(931,71032952231970319448219656),(935,224307217989731),(936,216060880781411),(937,222108194734179),(939,3318109),(943,1031445275242807444),(945,1031448024491663570),(946,80273342496875),(947,756685010740740136),(948,1026900988382969956),(949,954843394345042004),(951,1143994578694602878),(952,963850593599782998),(954,1652879341253935148),(955,1035908187637710950),(956,684627416702812184),(957,1008886589873487968),(959,1837528577726980174),(960,486444288650321940),(963,810728206269186100),(972,8449455565305607004329),(976,9003042556542897651821),(985,6778691661),(987,8634107674520225783943),(989,73752924623199417563578428),(990,486444289657053225),(991,129206911836269),(993,604186074354943536044875022504),(995,6778396717),(997,1040449725516685462),(999,9999654948),(1001,1153046311928823977),(1004,6778658893),(1007,454900949786730537),(1016,5704917069),(1025,4026966036),(1026,7859069664260307075112),(1027,1035926878865449012),(1028,22542404493329),(1029,633902378396380561943999946914),(1030,1148541614467514530),(1031,454896551270432809),(1032,112711754195080),(1060,463924093772251215),(1061,382835107532316694),(1062,8523595838),(1063,51682885672982),(1064,95118830026900),(1065,55528894308372),(1066,69825297276990),(1067,8523332619641111781512),(1068,1148541614803321040),(1069,108313439240333),(1070,39050758179822829162167666693732900897),(1071,46733271146521),(1072,9002857884217955786900),(1073,134152566751385),(1074,9408812373322977894598),(1075,56629546762262),(1076,21103644616109065685745928690177458180),(1077,131401304367238),(1078,47830903496724),(1079,1153061708313116883),(1080,8254898198),(1081,1013432525396541492),(1082,51682885394454),(1083,4161183766),(1084,50583374045204),(1085,9408839395470833500310),(1086,1148536666665402521),(1087,8523579452),(1088,103366240919692),(1089,954847243776589908),(1090,9002984002601855647877),(1091,128655679652002),(1092,60480052568134),(1093,65288635776189726359715880),(1094,977380085454241844),(1095,51682885673030),(1096,1580821749363753036),(1097,1148541614937571544),(1098,140202833838296),(1099,119307280056404),(1100,119307280056406),(1101,9003074083391570215081),(1102,9076843046387410722982),(1103,1040450275608510614),(1104,8523726942),(1105,3557064724),(1106,4685914399718014181426),(1107,69826371108947),(1108,101716972601368),(1109,9003002018649834406093),(1110,1144033612632408160),(1111,8523726910),(1112,6863004042621361627236),(1113,122060287959175),(1114,9113790554088039424148),(1115,1319612968828518444),(1116,828761847507370120),(1117,1053944579265732770),(1118,990910679573176468),(1119,69825901232176),(1120,32039854985043497118449708),(1121,9002970478057333629075),(1122,968383332164452484),(1123,6936804533563641110676),(1124,140754602623152),(1125,32040297760945562395926534),(1126,9003024538847128756372),(1127,47834460618772),(1128,140202833264782),(1129,55529364168745),(1130,84122639433780),(1131,1044953874564694152),(1132,1108004270019068039),(1133,118761551667347),(1134,56631627382820),(1135,1044936279962443912),(1136,15053020599040051159118),(1137,1013428677844189334),(1138,69825498669118),(1139,46733808001044),(1140,1153061707440652496),(1141,69825901346878),(1142,1040432680804884615),(1143,56628070391816),(1144,84122774044758),(1145,118761551667348),(1146,972861642219094161),(1147,972878684850552965),(1148,76775054650753708889129102),(1149,1044961022799683748),(1150,972895730905170070),(1151,463926290513469476),(1152,73753109117679898526843076),(1153,4026966052),(1154,486439340780929068),(1155,6778486820),(1156,572010484829143110),(1157,4161183782),(1158,828746454143139973),(1159,454892702644117542),(1160,8523710556),(1161,54431530385428),(1162,90719708946482),(1163,1148555905367113890),(1164,572010484829044761),(1165,8187772973),(1166,1153050159816769698),(1167,53332622442513),(1168,56826007555014421858173020),(1169,122058542899350),(1170,855785096082309212),(1171,184665178586136593),(1172,67075914219597),(1173,8634116660276118233255),(1174,120958897053836),(1175,46732801245209),(1176,67623992074260),(1177,56628137549862),(1178,59379802611732),(1179,59380406452284),(1180,1053946228801650850),(1181,6174695484),(1182,53332018757692),(1183,1126021967399051474),(1184,140202498285778),(1185,75318694191124),(1186,73753035317191154129543332),(1187,7248502869),(1188,382835108740366361),(1189,999917878962077849),(1190,104465954111549),(1191,104465953169457),(1192,1112492474403037348),(1193,8634058124478226407589),(1194,1148553160883396798),(1195,7895855029175781105673),(1196,22542136057863),(1197,83023127379993),(1198,3557081110),(1199,5570347030),(1200,47833453740054),(1201,8560320698775009263749),(1202,8188108892),(1203,238708374114467845),(1204,120958896734355),(1205,936845491127328910),(1206,6174507059),(1207,73753219726077949579468996),(1208,9371909852130196578344),(1209,1148553160883421371),(1210,120960977436820),(1211,104463672172686),(1212,81919790981202),(1213,9076811516241478590614),(1214,8187715629),(1215,32040334690448760589565988),(1216,999917328065044630),(1217,69827176415279),(1218,1013430876934693072),(1219,56631627259945),(1220,8560262142083107954821),(1221,486444289254260758),(1222,486444288650280980),(1223,60480052420678),(1224,495452589698629654),(1225,9445786909219312910481),(1226,77380661348759538299584657),(1227,15053092659383337893938),(1228,69827176489054),(1229,990895283725566097),(1230,631419243840446821342454792354),(1231,1040455223679320279),(1232,631420150497886517870617444500),(1233,128655545450658),(1234,1153061709118619873),(1235,60480052568102),(1236,828761847171096613),(1237,81919992356949),(1238,454892702778163205),(1239,67627347927110),(1240,1153045214430691533),(1241,1153045214162247888),(1242,118759605084293),(1243,8188108860),(1244,9445881521099733975151),(1245,6778552356),(1246,972878684850667653),(1247,972894630654935133),(1248,1098981675520925859),(1249,9445786911418537492625),(1250,8781505959783715618961),(1251,9076843046387409543207),(1252,131398552535110),(1253,1126004373065261234),(1254,972891882009985093),(1255,9076843046387410083975),(1256,7969952809929598738585),(1257,122058542735495),(1258,8523669598),(1259,77380661366797577248817318),(1260,1022420481855627428),(1261,9408884439714182512806),(1263,1022418282630906004),(1264,8781690634858913120422),(1265,968391031027835033),(1266,9408852906269715513494),(1267,114361021636743),(1268,8449437547608159715461),(1269,8560329700476370092167),(1270,69826236964912),(1271,9408965512753543889007),(1272,990895283188695173),(1273,56631627399206),(1274,684626311486185496),(1275,1071978770998018193),(1276,954842291477291049),(1277,792725353370058887),(1278,12012994582),(1279,9076811512942943682758),(1280,32040223973969267557703684),(1281,490941842641690628),(1282,633902378211967181993612247202),(1283,53332488167441),(1284,1747442840008957956),(1285,68916889132204192324452500),(1286,59380406648868),(1287,32039670540121858879045636),(1288,53332488593440),(1289,120960709206197),(1290,51682885648403),(1291,382843355748802585),(1292,50581561843732),(1293,262474420308376188456381071364),(1294,16039903280),(1295,91820294275113),(1296,1053944579265675409),(1297,218254736023556),(1298,103366442483775),(1299,69825901404201),(1300,122059146903687),(1301,1837526928593731665),(1302,876592),(1303,262470492037476330044412821548),(1304,60480052568105),(1305,1148555356550946997),(1307,8523227183),(1308,1144034165945630846),(1309,140750106263615),(1310,3689691126247949647876),(1311,486444287844851717),(1312,14905518706793661481010),(1313,968371786755506323),(1314,14429888659),(1315,71029077798739283745816620),(1316,4649056922774018572332),(1317,604171565363247440830805516309),(1318,4160929811),(1319,4160954387),(1320,4501496501875354673202),(1321,15053043121986124595276),(1322,53332421550148),(1323,572010485097603104),(1324,414377897445457925),(1325,274854729056008854737420501036),(1326,1148555359906619582),(1327,999903580948406407),(1328,53332018831392),(1329,876636),(1330,1026918033095172228),(1331,6174507067),(1332,56631426072617),(1333,56631627399209),(1334,140754603065566),(1335,9003002018649834406069),(1336,1148536666665402575),(1337,53332488609824),(1338,936845489248206981),(1339,127008492937429),(1340,572017632594370593),(1341,27490542338055),(1342,936845489248239749),(1343,114361021636741),(1344,32040223973969267557703701),(1345,140754602655920),(1346,932341889620869256),(1347,69825297096763),(1348,999917327528108167),(1349,876624),(1350,56628204609558),(1351,59380003897423),(1352,9408965508355497582782),(1353,1108007568553975958),(1354,69826236964944),(1355,69825767153749),(1356,6778798148),(1357,3099395315889445421062),(1358,53332018855968),(1359,876604),(1360,8523653180),(1361,1026937271796531260),(1362,1747430194417139756),(1363,3099287203109908037636),(1364,7181475876),(1365,3288719382),(1366,55531847458852),(1367,549493036112388155),(1368,1837536275046604881),(1369,27491079413798),(1370,549495786166698034),(1371,47833453633555),(1372,6174416941),(1373,55531511914573),(1374,59380406648900),(1375,2150190452073133474977632701530116),(1376,56631425687559),(1377,382828510462550021),(1378,59380540940324),(1379,262473817100029646078455365636),(1380,56631426277455),(1381,8523710524),(1382,12818202662),(1383,59380540940356),(1384,55531578957860),(1385,8523702366),(1386,69826371149918),(1387,69825297104955),(1388,3431436709216217350150),(1389,101167217803412),(1390,454917444675936324),(1391,130857387729111),(1392,56631627014151),(1393,9003002018100078477460),(1394,572024229395554336),(1395,67076987691053),(1396,3099287204209620992004),(1397,262470492037476331143924383783),(1398,4094124070),(1399,4501446957881608257557),(1400,184668476852469765),(1401,1026940575633997924),(1402,454889953395154949),(1403,127008023158934),(1404,9003002017000365523125),(1405,972895723387936791),(1406,47830433693704),(1407,572024229395554366),(1408,33539064479766),(1409,7181475908),(1410,69826370846779),(1411,70730204196258027511496836),(1412,53332622876704),(1413,6174761020),(1414,981902380337037398),(1415,9408947493957323702462),(1416,50583642480708),(1417,1153061708111814846),(1418,999917878961037335),(1419,8560329700476840444040),(1420,936845489248256133),(1421,140749837869232),(1422,14942434715138039472204),(1423,14610393321811267543116),(1424,1004420928631717972),(1425,110621361560689984376537134),(1426,6778650672),(1427,9076798001593969074199),(1428,9445687830027510120464),(1429,134152768102563),(1430,604183654879774629128886763668),(1431,7859209291242790887558),(1432,7248511067),(1433,120409140920460),(1434,1040453574210543766),(1435,1108004270019068111),(1436,74357498236005667501834374),(1437,1044953874766020741),(1438,73752444949314404689027219),(1439,32947139699609123953262638),(1440,69823657410009289765077124),(1441,990904630581035153),(1442,604183655728356383366185123981),(1444,104465954152624),(1445,15089670863666976956420),(1446,25390246427772384673071110),(1447,463924644199129120),(1448,1468220762757849127),(1449,56628204453895),(1450,2150190451166439119284305637031940),(1451,1148538315999994054),(1452,8412683654553561759844),(1453,454914145603756037),(1454,631423777164660349180062433318),(1455,423386199231766547),(1456,1153045214564909263),(1457,8191282194922742087814),(1458,8302021206160155213958),(1459,1035950524204638342),(1460,7382802480),(1461,534845714237464595241421013032),(1462,972878686729740421),(1463,756688860172288040),(1464,6778552380),(1465,1108009217821393049),(1466,1044961020786016365),(1467,83019436843093),(1468,59380137852945),(1469,7785255666367503343748),(1470,1062977070778040533),(1471,972878684850552967),(1472,6198795142531518595112),(1473,1076457629264707728),(1474,972878684850651271),(1475,1044943978355105801),(1476,38085074460002242498510924),(1477,81919790997589),(1478,7859159753297432559764),(1479,756688860038086696),(1480,116004785676310),(1481,51682885648409),(1482,414377900465627161),(1483,69825297277007),(1484,9408839397120100843670),(1485,9445881512302030028962),(1486,70729171056982813226320017),(1487,90716957876316),(1488,123314344693286855783317572),(1489,3763487110841554223108),(1490,52232909922324),(1491,2150183031687633425154900374896644),(1492,47834259308569),(1493,972878685924434053),(1494,572010485164728400),(1495,67076786634805),(1496,9445881505702812704918),(1497,120960776315013),(1498,1148545463832297679),(1499,959350843336982664),(1500,140202162692249),(1502,32947139749155317058322478),(1503,9445881514501254799550),(1504,959367885968556180),(1505,1031443076219551892),(1506,70126147096801536703266948),(1507,972870438513459348),(1508,7969822195092963901588),(1509,972878684850651269),(1510,1031427680908943508),(1511,74357461333510320827990150),(1512,1098977826827436180),(1513,1153061708313141438),(1514,70125593703468927250366550),(1515,1062977070777933988),(1516,9002984002601856114836),(1517,140749837828159),(1518,1013431976446263389),(1519,8302007727800557535380),(1520,9076798002144061571207),(1521,553998286080999485),(1522,9076798001593970114695),(1523,129208120287445),(1524,53332622385169),(1525,11207688214),(1526,1153045214564941977),(1527,15101255815),(1528,1013431976714764493),(1529,5838782483),(1530,8523669566),(1531,125906229469332),(1532,120958427021460),(1533,1153061707440685264),(1534,2150190451166549817764247190577173),(1535,184665178586120209),(1536,1031445275444158612),(1537,1918569481602930360324),(1538,9003002018649833898131),(1539,815244451555491988),(1540,1013430876934635727),(1541,1153061706366836926),(1542,7969930297429825101957),(1544,1013431976446263501),(1545,10773348927599706152964),(1546,972878686729740438),(1547,936861434247258248),(1548,1062977070777794597),(1549,53332018872388),(1550,9076870068535266394247),(1551,10133848102),(1552,9076798003793396162710),(1553,1108005919353659542),(1554,972878684850667655),(1555,7859141737249454194841),(1556,8449437547608159846548),(1557,972878685924434070),(1558,1013411082570768534),(1559,9003074083391570214949),(1560,810740302977540228),(1561,391859900382445593),(1562,51682885287958),(1563,954847243642388564),(1564,139654017433777),(1565,7969961814929628668051),(1566,47834460635158),(1567,32038674249289997230465028),(1568,51682885287961),(1569,38387305887874955239481388),(1570,810742502202318997),(1571,1842018980395655174),(1572,981897982155882520),(1573,1053966022494265479),(1574,51682885484569),(1575,262473817321413092963657302052),(1576,2474716443648698470507902916509702),(1577,972861642084778119),(1578,67076383744045),(1579,959367887042322580),(1580,418881499220639797),(1581,117110136447129),(1582,9003024536647971258573),(1583,30829305680793252013326340),(1584,50581092057133),(1585,47834259144711),(1586,1468229559052197894),(1587,8301994201055266766984),(1588,109407715909654),(1589,382835107062530056),(1590,53332622925904),(1591,6778748964),(1592,631424986976139899957829845014),(1593,572017632124526614),(1594,6913040420),(1595,125908511531156),(1596,77078245480481981489201327),(1597,828746454008922247),(1598,104466222612529),(1599,14832099436),(1600,1153061708312854623),(1601,631423777755100336306609701014),(1602,9261373532570816012438),(1603,391841756427231236),(1604,9408893424920721531042),(1605,69826371133527),(1606,53332153114644),(1607,828755250437603476),(1608,828755250437586967),(1609,75319298277412),(1610,53332421533776),(1611,5369094183),(1612,1153061707440685263),(1613,55531041890345),(1614,14757823148216879308818),(1615,69826371084375),(1616,69826370846742),(1617,1837524728295251974),(1618,17614339987640492602026112976752386064),(1619,68010268680583492544380948),(1620,314468810017979606455237853228),(1621,53332622811168),(1622,32038674249289996760563716),(1623,1475820599486753849348),(1624,247606143699950350403966746630),(1625,1008926177124515936),(1626,32039854985043494433767428),(1627,436895897662955557),(1628,60480052051990),(1629,60480052076566),(1630,69825901010991),(1631,454892702778335252),(1632,7231929911397598470168),(1633,2150158270771006059676888792612868),(1634,32040260876464613157617708),(1635,589330189420618157237992784041),(1636,32040076413534074370113612),(1637,118759403757701),(1638,38387305901389602546491445),(1639,69827176529999),(1640,968358042591723665),(1641,1918569482702643314692),(1642,14610298741271156154444),(1643,1067476821644869837),(1644,990909029164458132),(1645,120960574496901),(1646,1022421581635739802),(1648,47832916992025),(1649,69825498636350),(1650,11658891753116496461868),(1651,9003074083391570354340),(1652,60480052314153),(1653,53332018872340),(1654,314468810091802612647814750252),(1655,972894629849669782),(1656,32989308690468),(1657,572024229798355023),(1658,129207985938596),(1659,1153045214564884688),(1660,1071984270166507591),(1661,109408320004134),(1662,216195324652494865),(1663,463922444504473625),(1664,123709488275664),(1665,572018181947047958),(1666,60479649480721),(1667,55531847155729),(1668,6107603012),(1669,8301863588419735093301),(1670,4095641094160554164232),(1671,8671001131873198596118),(1672,140203504885950),(1673,3959857172),(1674,382819713698390024),(1675,32040076255883895471611920),(1676,454917444138770437),(1677,463926292795170823),(1678,1787946645930016772),(1679,123709823836368),(1680,8671010172060016828495),(1681,10625756954563132465161),(1682,67077457748045),(1683,1841994790200295428),(1685,8187977805),(1687,2576138398512259912545276040429612)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754273,get4 s2754273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fd42948ca510d9 0x141438183570eb6 0x7cc667867309ba 0x196c2e38ac3148e) (w 0xad415882ab0f5e 0x137462141f39066 0x178415885c710fe 0x34c3088687115e)) (q (w 0xcaa1abc7ed0cb6 0x1aac386830d05b6 0xc94188836106b3 0xaac01e85c706ae) (w 0x1844457833b0562 0xf321abc7ed01a6 0x131c2d68bc30422 0x3484414884108ea))) (q (q (w 0x1a1c1ab85270852 0x196c2ed86111076 0x7cc40e87af1066 0xd5e3f680cf01a6) (w 0x196c33a831106b1 0x213419d83610b8e 0xc9415882ab007a 0xd663f6865b0cea)) (q (w 0x134c1e6c4630ad9 0xd5c63f83590a32 0xad43ca81f3103a 0x20cc3f680cf01a6) (w 0x12340798a00819f 0x1a1c31086610916 0x156c227844b0c1e 0x2102069c7af0b8e)))) (q (q (q (w 0x7bc35341f38be2 0xcf458243578e02 0x15d653b884086b3 0x186c2b0885d03e5) (w 0x183c51d88ae83e7 0x19f434f803d03e6 0x21fc192883b0aa2 0x7ce2ed850101a6)) (q (w 0x7cc15586111a5d 0x21fc069851d0a46 0x178c2ed85c70a02 0x266416240d38bc2) (w 0x310c45741f38cb6 0x17842f185c7090e 0x20740f985230a3a 0x28ec42640d381a6))) (q (q (w 0x154433e869f007a 0x196c0698675064a 0x185c2f8857483e7 0x146429085531052) (w 0x19cc280881d03e6 0x1fb4067865b01a6 0x34e095884e819f 0x2c4a0f9c69d07f5)) (q (w 0x30d2162c69d0696 0x1134420448783e2 0x313461a833b03e2 0x1a741fd88290256) (w 0x1ebc3f685d30bae 0x21022bac0cf108e 0x20ca309c30303e2 0x1a7434b45758aea))))) (q (q (q (q (w 0x211c2e9833b0dab 0x20cc2ba8519019e 0x197426e86728e9b 0x194c09586128f2b) (w 0xfec34888290c27 0x174c2eb874d0d3a 0x15d428c80cf108e 0xfee41987ed0f5e)) (q (w 0x28aa2baccf51075 0x1d362ae855f09f6 0x7a40f8899d1081 0x4ac25a8c350726) (w 0x175412a87d70496 0x1fb43d780cf108e 0x49409486b090bb 0x1ffc328864a93bb))) (q (q (w 0x28ee1a58d10946b 0x33c423885d1052 0xa34131870490bb 0xb3c51585a90c3a) (w 0xc0435686b10c4e 0x1b4034821517e6 0x146c09588ef03e2 0x195432988291082)) (q (w 0x174c2eb833b0d36 0x1ebc06788470b8e 0x217428c83fb0fda 0xd2c309869a948f) (w 0x184e28c85d30bae 0x1954582c34b0d35 0x291c3098b139052 0x174c2eb885d0a32)))) (q (q (q (w 0x1fb43d780cf108e 0x197c1938674948f 0x19dc28188c0968f 0x7c41808623059e) (w 0x1a6c32988410256 0x146c3098a490676 0x171c2e985d70a3e 0x14645898519108e)) (q (w 0x291c15582b110ba 0x1fb4067884707f6 0x33e3d785d30bae 0x7ea1fdc74908a9) (w 0x9744604613809a 0x21042e085b48e93 0x7a406785d31332 0xbc55f485d8c42))) (q (q (w 0x2a642c4861904ba 0x169441d85db136e 0x211c4ce88411a1e 0x1884312847110ba) (w 0x12c443a81e90726 0x92c0958c35096a 0x17542e382550fae 0x310a42ec7af019e)) (q (w 0x141427e8a478bc6 0x196c2e3887f0cea 0x11ac2f083e8957f 0xca424686730e0e) (w 0xc143ff80f5199a 0x171c55f832506c2 0x1ebc19d80cf007a 0x2afe19e833f0cb6)))))) (q (q (q (q (q (w 0x28d22eec5c10bb9 0x48417f82c70592 0x17542eb847512f6 0x22c43278598946b) (w 0x7cc4234bbb9076 0x303e12f861683e7 0x1772652c1bb125d 0x337e42085dd8cae)) (q (w 0x177642085dd1051 0x337a48dc3251235 0x20a43d780cf13aa 0x29744234cf590ba) (w 0x174c2eb833b19ea 0x211a52ec85d1052 0x20a452e884d1476 0x102c30b485d90ba))) (q (q (w 0x134c2b64a3b8806 0xb6267ac44914bb 0xb660958049008e 0x2c442ed83751775) (w 0x95412884dd0f2a 0x217406785d50ba2 0xcec2ed898a9777 0xba41b081bb1162)) (q (w 0x9440748305066a 0x4ac067803d04aa 0xc5c0b5498b8f5e 0x1ac452782d101ba) (w 0x9c0b5c3e90dae 0x21e457e850505b2 0x2ea4214898b119e 0x11a442e85c70256)))) (q (q (q (w 0x1ffc3d788291776 0x343e37e86f29317 0xcec621891b06c1 0x344632d803d0b8e) (w 0xc0c2fc805103f5 0x344410e8bf5115e 0x82c2e383e90df6 0x149429387af019e)) (q (w 0xcec4fe46fb90ba 0xc9408d836105da 0x196c37d85e10cea 0x1ebc0958651007a) (w 0x29b237dc0cf060a 0x174c37d88470d3a 0x1bee419885d0a32 0x22c619289b71161))) (q (q (w 0x1ffc4c586fb1039 0x100c30b46fb9052 0x310a201c5e10ce6 0x262e342840312fa) (w 0x171c32d85270a4a 0x27f63d78ce110ba 0xcec4fe86d5108d 0x217428c85d319c2)) (q (w 0x1bec3d788291066 0x1d6c69587028dab 0xcec34485f70a52 0x171c5dd833506c2) (w 0x33c182885d007a 0x6ac41d46fb8cb6 0xc9443f89b709ee 0x196c01e833b06c2))))) (q (q (q (q (w 0x28d432b884093fb 0x20744fe8a3597ea 0x12a442e85190df6 0x20cc36a80cf060a) (w 0x1bee36a883303e6 0x7324fec5db0c2d 0x1b942ed867114b2 0xcfc55f86ab199e)) (q (w 0x196c067820b0b8e 0x2afe68781fa94b3 0x2fd417f804d0bf2 0xc9c52c890b0d12) (w 0x217c49780f50652 0x33c10587af0b8e 0x185a52cc2c90cb6 0x29643ff47bf8f7e))) (q (q (w 0x1a143df46fb8df6 0x28d4224885d019e 0x207426385110ada 0x20cc42e85190df6) (w 0x20cc36a81f30daa 0xc1419a836283e7 0x1a7c067803d0676 0x337a1b1c5510cfa)) (q (w 0x1484414836317ea 0x1ebc0f9885d019e 0x1b562aa892486c7 0x3a417688b105dd) (w 0x95412886d5029a 0x18f431687af007a 0x211c18285d70d36 0x174c42e851906c6)))) (q (q (q (w 0x185a36ac0cf03e6 0x1c843818a2b0bc2 0x1bee2d283410e32 0x197c1808ba9050a) (w 0x210436a86230c42 0x175c19d869b0ca6 0x211c28c85c70ba6 0x4ac28d851f06c6)) (q (w 0x1efe3d7885d03e6 0x1efc438834b0da9 0xd8c42387af0256 0x175c1b188471626) (w 0xd8e42e85190ba6 0x196c28e85231315 0x314236ac85d0b8e 0x25f4524880301d6))) (q (q (w 0x7e4142851f0b8e 0x20a409582c90602 0x1a6c32988410caa 0x175c42e85190676) (w 0x1ffc36a88470ba6 0x1efe0f987af06c6 0x1c0c37e850318c1 0x1efc32f83410e32)) (q (w 0x147c28d8301050a 0x195441482c90256 0xcec36a88470d36 0x14642e385d30bae) (w 0x1ffc3d781f310ba 0x2fd42ee46d586c6 0x1b5442e80cf0a42 0x2c4a067c7af03e6))))))) (q (q (q (q (q (q (w 0x1b54067884719c2 0x174c2eb83630ffe 0x33e42e85190f5e 0x2d220f9c4691251) (w 0x33c183803d0676 0x177608680ce86c7 0xc1c36ac4d902b9 0x26da3d7c5dd019e)) (q (w 0x20ec2e38c4f1352 0x189c167828913d2 0xbfc1818723058e 0x1ebc0908133026e) (w 0x1a2421785250bba 0xc1c32d8363109a 0xa7c3914363819e 0xa7e0678161137a))) (q (q (w 0x133c61d85390272 0x33c18383631052 0x177626c80ce86c7 0xd4a1e5c3cb1081) (w 0x1ab44348753067a 0x11a4077862b18c6 0x70c01582c90b8e 0x1ebc600881c8f5f)) (q (w 0x13dc32d81c31076 0x21439147af81d2 0x2f1c5c281630266 0x17743d787ed0616) (w 0x19d416f80e904c6 0x196c06786771006 0x1ebe1b187ff0592 0x1943828a370435)))) (q (q (q (w 0x3bc07b815b0d5a 0x33c2e380e905ba 0x149c096884e8f7f 0x214c0178ccd10d2) (w 0x171c4518879119e 0x11a463183270652 0xa14180485d8592 0x1ab4090870505fe)) (q (w 0x217407780f70f7e 0xb242e3846918c6 0x314a42ec3270652 0xe442d872300ea) (w 0x127c0c3818b02da 0x33c1258511021e 0x1a241448ca88073 0xd8419d884d1216))) (q (q (w 0x7cc42e87ed0616 0xc9c2ee8039103a 0x171c3d783250652 0x1ffc32d80cf007a) (w 0x4e4067403986c6 0x15b41df815a8bbb 0x19dc40184f701d2 0x1ebe06784cf097a)) (q (w 0x1efc0ad81ef1925 0x1efe06780e905ba 0x21041a9833b1451 0x42c07f8b410e46) (w 0x177425e80cf0fae 0xf141dc859490bb 0x6ec0e1883b0773 0x25ea1e2c4bd0ba2))))) (q (q (q (q (w 0x1efc420881d0cae 0xf1410b88a303e2 0x133c42e815b00ca 0xd8c3ff85dd019e) (w 0x57407f829e878b 0xc9c1e287ed0616 0x14e42ee87af0652 0x196c01c8829099e)) (q (w 0x20cc06783630ffe 0xa7e288849e8073 0x20ca1b1c3090361 0xe601c8847058a) (w 0x154401e869f1635 0xb1606783070072 0x17c44cc861f0b51 0x145f381e6878b))) (q (q (w 0xac0e181bd1076 0xb242e3880305be 0xc9434f836683cf 0xcec01c8551007a) (w 0x140f88bf28ba3 0xac0e181bd1082 0x171c40182df03ce 0x174419f833d0592)) (q (w 0x79e42382c50ffe 0x16f441d81c3189d 0xe4c21585b50b8e 0x242430f86631082) (w 0x1a2c1a981e903d6 0x242c42a868d11ca 0x211c29085d303ce 0x1fb416287ff0072)))) (q (q (q (w 0xf434f836883cf 0x33c18580390aa2 0x21042e082308ba3 0xcec48588eb03d2) (w 0xc2c423803d0ba2 0x211c29080cf0122 0x79c16287ff0072 0xb16042890c83cf)) (q (w 0x7a417d8c691339 0x175412a87d70496 0x1146281845084ab 0x2d222e8c28d0c35) (w 0x33c183803d0696 0x21023d7c7ff03ce 0x1a9a12ac1f104aa 0x114c03847bf825e))) (q (q (w 0xe406781430c36 0x50c28080fa8faf 0x19da419c039019e 0x1b0c419855b1562) (w 0x30d409786a10d62 0x20ce01c85c717e6 0x83442085bd0e8d 0x20ec41981f1041e)) (q (w 0x200c16f88d30382 0x1f5a3a3c7af0592 0x4bc10c82150382 0x2fcc61a82ab051a) (w 0x19f42e382551492 0x86a12ac1e70f5e 0x68c0e082b500d6 0x1bf438286db0d5a)))))) (q (q (q (q (q (w 0xbf4097812d03d6 0xc9c194825505fe 0x33c0a185c70e8e 0x31423ebc7af0592) (w 0x187c14688479492 0xc0425685ab0b5a 0xd4c0f886b517e6 0x1a6c63086531082)) (q (w 0x1f5c28c851f0aaa 0x19f42e385d30bae 0xe40f387af0592 0x9542cd87068faf) (w 0x112c1f483270652 0x157c655874709f6 0x1ebc16485c70aba 0x25f442342558072))) (q (q (w 0x16ac2d6861f051a 0x1ad45f98301095a 0x194c420835303e2 0x95428c851f0d36) (w 0x174c2eb834b0fae 0x1fb4164867d0b8e 0x9560f380390f5e 0x20cc0f480910451)) (q (w 0x954067830b007a 0xb8416f802b0376 0xc2c4a687af0592 0x79c067803d0696) (w 0x7e435a459b84aa 0x1ba466281cc8e8f 0x171c46087010a06 0x1bbc3bf47d78072)))) (q (q (q (w 0x26dc33a8677039a 0xa1414685a89067 0x187c32f87d7108f 0x146c28f820b1066) (w 0x146434d86531082 0xb7c01585d30bae 0x166c1b0832505c2 0xc2c0f3834b007a)) (q (w 0xb2401c8255019e 0x153c630485d8f5e 0x1f5a2a7c26304b6 0x217432f82fd03ee) (w 0xb7c015854f1066 0x194c192884105c2 0xd2c185869b06c2 0x166c28c851f0a36))) (q (q (w 0x1ebc16482550416 0xf42e985d703ce 0x57a0f3c039019e 0x4e466842558226) (w 0x4c400686ca8a9f 0x134068802b001b 0x200c43b890b05be 0xf45a4459b8592)) (q (w 0x1c8a2ebc0cf060e 0x1f404380af12ee 0x9442688cd102b6 0x20a4365c0cf07ee) (w 0x1774074833b03ce 0xcec2eb87ff1006 0x5722ebc1e71052 0x43406784d1060e))))) (q (q (q (q (w 0x4e40f38829019e 0x1ebe06781e71052 0x175c0f381430b35 0x166e06787af0ffe) (w 0x174c0f481f10795 0x13445e343cb8baa 0x175604281588ba7 0x156c1ba844907a9)) (q (w 0x1c8c1d38501196e 0x79c41484d101fe 0xf419d836102aa 0x1ffc01c859b064a) (w 0xf2c48580cf0f5e 0xb8c08581e71052 0x1ebc3ff82c901d2 0xcec3654039819e))) (q (q (w 0x79c41483cb1216 0xe63d787ff0072 0x15d22ebc2650c39 0x3a4089885303c6) (w 0x1fb43ff80cf0496 0x70c2bc897e8497 0xf2c1258bc31076 0x11d42e387cb1082)) (q (w 0x20a401c881d0996 0x1ffc3f680cf03ce 0x79c41485dd0f5e 0x92e2688c2a8073) (w 0x79c067830b1052 0xbfa2e3c0390aeb 0x166c192803d144a 0xb2409080390616)))) (q (q (q (w 0x1ebc3ff80cf0b8e 0x189c2d588408073 0x12f417e8393074a 0x20a406784d10796) (w 0xf601c851903ce 0x2bc1e5c10b11e9 0x94426888b30e46 0x79c41480cf07ee)) (q (w 0x67c0b680390a32 0xe601c85190336 0x1fb401c833b0079 0x79c41481390aea) (w 0x3dc3534039819e 0x1a4094814e807b 0x79e0288218819f 0x186a128c39d0092))) (q (q (w 0x334a1fbc42f084a 0x213c2578575809e 0xbc10d459b88d2 0x1ac41cc84b28b8f) (w 0x178430e45dd93ba 0x2c42391c7f10d97 0xfa41be87af89ba 0x2b7424547d78e5a)) (q (w 0xdf45d047ed86ee 0x138431547ff8e5a 0x207621588a089c3 0x1ca414c527095e) (w 0x1a40f348338d76 0x79e4ee86b10966 0x19d241dc4fd1615 0x172c65a48418bce)))))))) (q (q (q (q (q (q (q (w 0x21760f88a3117e6 0x1cc41078aa90e05 0x21745d1839d17e6 0x2e94203837905b2) (w 0x10a4246848f15fa 0x4ac42784691752 0x3cc2148ba29163 0x312c43548cf81da)) (q (w 0x15c434b817108c6 0x14fc34e88d10336 0x10a437f48eb8072 0x5344ee88e0921b) (w 0x11a424685550a3e 0x25de034814e924b 0x12cc4bdc051042d 0xd024bfc12900d2))) (q (q (w 0x1a14167898b8e32 0x28c418086a5051a 0x213c0f88d1b0442 0x22c407680f30256) (w 0x1bf4654898a8443 0x8640df82810fda 0x25fc1818627059e 0x233c0f78c6300d2)) (q (w 0x11a45d488b10442 0x19ca110c12b109e 0x17242e78b030912 0x5aa467c8b10442) (w 0x2e94203837905b2 0x10a4246848f15fa 0x4ac42784691752 0x245c4e5825682d7)))) (q (q (q (w 0x269c0fb870504b2 0xd9c34b82970bde 0xb1c167834b0d3a 0x14943f2862b0fde) (w 0xfa4356851b09ca 0x15e42ee83990fda 0x2ea421487b50fd6 0x4ac427851908d2)) (q (w 0xa9c5b447ed8072 0x1a7434b83670bde 0x310c1f888409317 0x14044b248418a4a) (w 0x1fbc4c587e5137b 0x189c181833b1082 0x2e8c63180510c46 0x14642348ba90852))) (q (q (w 0x5ac07980ed0fda 0x1ecc095884f0fd6 0x28f23f6c8cf066a 0x197c33a48cf824a) (w 0x35e06b831a9317 0x1ca43a584550c2d 0x28041be85c90b96 0x10a4036806f0aaa)) (q (w 0x4ac259814f029a 0x12342478ba5080e 0x27a606987ed08d2 0x79c3588c1312fd) (w 0xf843eb41e78dde 0x98412e821a944b 0x94251ac65f0656 0x1bac1cc897f1826))))) (q (q (q (q (w 0x1ce438687110d42 0x97430e46eb83ce 0x90411c8ce48e23 0x1bac28283e90b9e) (w 0x12cc21484dd0efe 0x3b423482db03ce 0x2444295423981e6 0x10a41be83e10812)) (q (w 0x79c3b0872d0966 0x8e4234848b05b6 0x86211cc0f301da 0x24123bfc2171826) (w 0x25fe30e82ab1572 0x19cc33d814b1469 0x1bac20084090ac2 0x79c39684b306fa))) (q (q (w 0x8e4280848b05b6 0x3b409584b30852 0x11a406989e901e6 0x101c51e42398fda) (w 0x27a60138a3c8dd7 0x53c21480271401 0x9c0a94a358966 0x123c24689250aaa)) (q (w 0x4ac51a492588d2 0x1fac3f680d3174a 0x11a4246848f080e 0x5bc0cb4a598472) (w 0x213c5d28a349563 0x11a4246848f080e 0x2f3a581c12b15bb 0x1fa43f7857d0ca6)))) (q (q (q (w 0x280402183990a4a 0xe4c3f387eb147a 0x12cc07680f30852 0x1fb4095884f08d2) (w 0x1d9a585c23914b2 0xb1c178816d03c2 0xfa4358804318c6 0x122c27b84dd17f2)) (q (w 0x3b407987eb1616 0x213c23484b30852 0x296407483350256 0x8e43f687e70c9e) (w 0x1d6c54a852a9617 0x2c4e21486a51746 0x2ce432989110fdd 0xe643f4857d0b7a))) (q (q (w 0x102458983930086 0x3b407984890802 0x4ac42784690966 0x8e452c87ed0fce) (w 0x122a589cb0b07c2 0x11a45858b130a0a 0xdf42aa848a9617 0x1ca4353804902a2)) (q (w 0xd02589c46919aa 0x1c64389832b046a 0x318c58dc6a50d5a 0x19ec311865f10e2) (w 0x13fc245840903e6 0x12cc58585211626 0x3cc076812b109e 0x1fb411c87eb14b2)))))) (q (q (q (q (q (w 0xb9211cc46905b6 0x233c51a47ed8ce2 0x18aa51ac0cf0ffa 0x27a42e785cd059a) (w 0x233a52cc14f15ba 0x33c51a8a59019e 0x12342478407174a 0x34c11c88b108d2)) (q (w 0x8863fe82209163 0x7cc1f44a3581ea 0x296629285270cb6 0x1ff4512c3e31449) (w 0x122c27b88ea95bb 0x20040908129119e 0xfa421485270966 0x14aa467c7fd08d2))) (q (q (w 0x1fdc56e88cf07be 0x2964400834b0ec2 0x3b43fe8a3503ce 0x8e423488b101ea) (w 0x1b457e48b181a6 0x25fa458c8b101e6 0x238424584010812 0x3b411081e707d2)) (q (w 0x11a43fe892501e6 0x8e4069851b0a3e 0x155461941e79162 0x34c0f380f5091a) (w 0x5aa0f3c4691162 0x8e43ee80f50fd6 0x3d43f58b0303ce 0x88611c81e70fba)))) (q (q (q (w 0x1ccc06c8ab50739 0x10ac1f4873f0d62 0x8e602788a10cb6 0x22c6211842b13f9) (w 0x233e0cf82a30d35 0x23aa492c42b0c2d 0x25fe3d888eb8696 0xcd450549fd8f4e)) (q (w 0x225251ac307021a 0x28d43fb880109b2 0x88427e823913fa 0x13dc257884f0242) (w 0xde42bf848d080e 0x2e8a11cc469091e 0x173431580d910ba 0x8e42e783e507ce))) (q (q (w 0x1234247840706f2 0x213c23484af009e 0x8e60968a3c81b3 0x9c0178d0d1195) (w 0x13f4450842b1402 0x11a4257804f080e 0x4843d3897f109e 0x123427b848f109e)) (q (w 0xbc10b43e588d2 0x21764f481f1147a 0xdf24bfc4d911e9 0xe7255ac6ed0e56) (w 0x2804399802f1a1a 0x13c450842b0e7e 0x2b764278469095e 0xda2585c8ad1829))))) (q (q (q (q (w 0x2c2c34e836b1912 0x276a585c039060e 0x20d441785bd0afa 0x28d43278b2b1616) (w 0x11a42578393060e 0x1fdc475880093b7 0xa9c0f489db93b6 0x28f4017821b042e)) (q (w 0x48456e812d10ba 0x12bc027840709ee 0x217627e884f08d2 0xf9442e812d13d1) (w 0x123424784070442 0x213c23484af009e 0xb1c43143e581b2 0x1ff441c862b0c9e))) (q (q (w 0x21762e785cd0f5a 0x11a411080d907ca 0xf9601385c681b3 0x3622e3c4231249) (w 0x366234848d0a02 0x86a492c02315e1 0x18aa4f4c0230056 0x213256ec5cf0b9a)) (q (w 0x8c015821705f6 0x213c06c82210b36 0xaa6154870095e3 0x122c257802d0ae9) (w 0x8842bac469109e 0x19841f44b0b81b2 0x1a2e346868b0856 0x4b445181c31479)))) (q (q (q (w 0x101c42784af009e 0x2c4e234848d091e 0x2c4c5a4c1c11145 0x2e8630a821a9627) (w 0x86c5ddc0bd00e1 0x2b5e19e8ad6979f 0x70c16481bd10d1 0x30ce26c816097cf)) (q (w 0x2134194833f0e01 0x31a60518062989f 0x2b5c5f38c4f05bd 0x4b458980f70d4e) (w 0x13c5788ad30592 0x2bc6234884f095e 0x15ea589c73d0ea5 0xdf45008725072a))) (q (q (w 0x3226203866f0c56 0x324e15882ab0e01 0x32ae28284fd0e7d 0x85a154c2af0551) (w 0x1c04154827f00e2 0xc9c678427f8d4e 0x2eee5dd8218855f 0x32de50d827f0429)) (q (w 0x12243de86710fbd 0x337e336862a998b 0x123a672c1eb0e01 0x852375c48d0dd6) (w 0x3dc5a44cf183d6 0x11a442986ea9693 0xa2c0504d0d9692 0x197c6728bba8143))))))) (q (q (q (q (q (q (w 0xf7c216862b012a 0x2b745d18c650ea6 0x1afc35887390d5a 0x102433d428b8d4e) (w 0x1a9c6558ba70916 0x343e140870099cb 0x18ac106865f1216 0x33941ca87530516)) (q (w 0xb2456e81bd05ba 0x339635686a708d2 0xca413f8cb70515 0x69467282df064e) (w 0x1b7423482c915ba 0x9fc5e7428b8d4e 0x25419381a5085a 0xb7c6308ba318ca))) (q (q (w 0x70c66288ff0f66 0x1afc36e8d0d0516 0x2d2435886a70e72 0x88423482c915ba) (w 0x2692145c12f025a 0xa3c380442d8ca6 0x23fe16782f705f2 0x19ca216c69d0859)) (q (w 0x8842cd4bcf8c46 0x11a4257828b01b2 0x276c4fe459b909e 0x27a415381210442) (w 0x8c10b81f103d2 0xb424584f70056 0x12bc14580d90b36 0xa2e2348af1109e)))) (q (q (q (w 0x311c21184010ffd 0x122c531855b01ee 0x12bc0278501091a 0x166e1458469109e) (w 0x2c2a3ffc5010515 0x325a2cdc7ff0b36 0x9fc39c890f18ca 0x1ac43568cb70e0a)) (q (w 0xde413282cd0596 0x123c3c082e305ca 0x68a165c1c31552 0x10ac2af861b056a) (w 0x1b7462388e10846 0xb2c07b80ef0d4e 0x11a4257884f009e 0x2b123ffc1c31552))) (q (q (w 0x114c63280711742 0x3dc0e187ff0ab6 0xb2c623873901de 0x13c110828b0b36) (w 0xb2e4278469095e 0x15d22cdc30705d1 0xa2c11087ff8a02 0x25ea06cc2cb01b2)) (q (w 0x11410b428b8092 0xa2e14584b3009a 0x30c2165c4090c39 0xb2c1f4497b806e) (w 0x286c2d442cb9456 0x27f609680dc93b7 0x11a41648add1449 0x7c434189969437))))) (q (q (q (q (w 0x19ea4cbc30105fe 0x8e42594a2585ba 0x2e9417085051912 0x2b745a4848d091e) (w 0x8e623482c918c6 0x7ac48582811775 0xb240de8095000a 0xb7a578c6a10d7a)) (q (w 0x18ac32f8af10cde 0x10bc0d28ce90e9e 0x32ac21484250862 0x311c56e85010a0a) (w 0x3bc35086d90d4e 0x11a41648c630472 0x2d2450d4af19692 0xb246318239188e))) (q (q (w 0x33c43824a1b88d2 0x68c16e83270552 0x10242b08c610cf6 0xb241f4852b0802) (w 0xf7c1be42a98ec2 0x2bc42458a1b0552 0x1a9c3968a590db2 0x3bc62386a10d5a)) (q (w 0x2d2406c82210472 0x11a41648c6315ba 0x243c140890a8473 0x1ab438282a983d6) (w 0xb7c07783270652 0x318c11c81c31146 0x11a41648b4915ba 0x19fc2f88a408473)))) (q (q (q (w 0x243e39586ec8803 0x1140268ab50efd 0x280400084290966 0x4b45264a1b8002) (w 0x229616888a51483 0x85c1ce82f90965 0x18ac358802f004e 0x149c2348753114a)) (q (w 0xbc01382168ea7 0xd92526cbf30d62 0x2ad601c83071342 0x2bc60f780490efd) (w 0x1cbc585c1f10739 0x1bbc3928af1149a 0xf841f387d706fa 0x1cbe2ec8c2e87cf))) (q (q (w 0x95a1a2c0390689 0xe444342578072 0x221e01c891c8faf 0x240248ec0391271) (w 0xe44d149018072 0x268e01c89c29273 0x524e1c0391409 0xe44ca40158072)) (q (w 0x281601c8a20932b 0x7200cc0390031 0xe44d0401d8072 0x264e01c89929343) (w 0x1eda510c039160d 0xe45ce47b78072 0x2c1e01c8b9a95e3 0x312a45dc0391175)))))) (q (q (q (q (q (w 0xe413a4b9b8072 0x254e01c895284eb 0x24aa5cec039198d 0x249460140398072) (w 0x1ad60f88bf30d6a 0x3e218cc3190c55 0x18aa495cbf3124a 0xc645204ba185ea)) (q (w 0x293435881eb01aa 0x286c18cc721005a 0x147c1f48cd50e8a 0x12ca617c51b0a42) (w 0x318c64383191946 0x11a40f986230c3e 0x364290851f0472 0x11a4617802d0416))) (q (q (w 0x298c105823901b2 0x98c0e74c2f8912 0x11a46178c1a9863 0x134022877e985f) (w 0xa2c60982510966 0x312e21488ca9827 0x4bc50d83e70965 0x82c11c80d908d2)) (q (w 0x3196618821487cf 0x1c841a083110ced 0x2e24272862b0e9e 0x24441328c42996f) (w 0x7ac65b852510fe 0x300c06a8bf31482 0x321c259842907ce 0x79c11c80d908d2)))) (q (q (q (w 0xb42448c2f0416 0xc6206ac48914c6 0x1b9c3a887351826 0x14ac3ad875d0ec2) (w 0xf842048911005a 0x36423480d507be 0x1224617820b0472 0xda414b891c81ab)) (q (w 0xa5e34e8307156a 0xf8626e85051711 0xb3c4f482b11951 0x7ac452862b1806) (w 0x1b1c495874503de 0x296432d85051956 0x3640f3823908d2 0x82c06c83e10416))) (q (q (w 0x11a406a848b185e 0x1b5c06b870687cf 0x19ac338862b0e9e 0xbe417d82b10c2e) (w 0x321c4f4892503d6 0x10bc24584dd0472 0x10a4259842501aa 0x11a410580d907ce)) (q (w 0x35e32f871481ab 0x79c234885d01a9 0x1ad206ac20b0472 0x35410581e70472) (w 0x1a5c151819e81ab 0x268414b869685f3 0x7c43a943e78d3a 0x86a295ca4d0e66))))) (q (q (q (q (w 0xbc19a834b18fa 0x57403286eb115a 0x434183848f02b2 0x10a42598121025a) (w 0x123c11c8a1b1712 0x323428280d9174a 0x3541058469091a 0x211434e8b068d6b)) (q (w 0x36428c86b51062 0x28d43278b2b191a 0x82c234848d09ee 0x26e235ac0d5060e) (w 0x2404332861b0c72 0x118c1e78c4913ea 0x15bc2248c9908ba 0x1ea434e864f0ae2))) (q (q (w 0x79c35a87a70f62 0x323410580d90a32 0x123c1ba848d09ee 0x1e1a35ac0d508d2) (w 0x1a745f646d7802a 0x1ad43fb879f1002 0x11a4646848d09ee 0x36428c81e70472)) (q (w 0x14aa35ac0d50416 0x2964655873d1436 0x149c292823908d2 0x141432d820b01b2) (w 0x11a443c848f10ba 0x1ad406a823903ce 0x26a433d40d58416 0xcaa295c5db141a)))) (q (q (q (w 0x11410c46b587e2 0x1c563358a508dcf 0x2aa239ac6ab1549 0x43419a82e90376) (w 0x160418886788ea3 0x149439083190682 0x7c44658ca309ca 0x1c5f98a4103d6)) (q (w 0x354245848d0f66 0x82c06c842908d2 0x6fc68782188633 0xa2c02482cf0606) (w 0x300c3628c6303de 0x321c259831901f2 0x11a4246848b06f2 0x35410581e70472))) (q (q (w 0x19e66218b888633 0x2fcc25981f11895 0x1ecc2348007025a 0x82c06c84dd01aa) (w 0x35c13f88fe8e43 0x1a9c2c085e70e2a 0x10c421784b30c2e 0x1a9c6558429084a)) (q (w 0x79c06c84690516 0xde418c87210416 0x188c33a427f81aa 0x2eec14082fd0e2b) (w 0x109421881eb034a 0x32ac38080950d6a 0x1a9c35f86dd0e1e 0x8e428087b301b2))))))))) (q (q (q (q (q (q (q (q (w 0xc64390820b03ce 0x35c2c281bf06f2 0x11a406a827f0b06 0xc0c2148678812b) (w 0x25409781ef0966 0x1ecc234827f037e 0xc6426e850101aa 0x26ec04ac20b01b2)) (q (w 0x243436141a581aa 0xac64380f90966 0x1c8404a848f034a 0x364234831909ba) (w 0x1ecc10581e70472 0xc1c3a8409581aa 0x79c04a87ad0ffa 0x25606a820b0472))) (q (q (w 0x35604a82210f39 0xf4a06cc08f07a9 0x9840e540f98b82 0x6962ed8aad0cf6) (w 0xda41b2832d1175 0x1ec20f3c34b0d3a 0x1f9211cc801172a 0x318a13fc7b507ce)) (q (w 0x28940d242818592 0x311a0d2c5db155a 0x1ba40d243198502 0x122c1bc837719aa) (w 0x69643c809508d2 0x1e545c48425151d 0x122c1bb832d8bb6 0x9fa0d2c1a508d2)))) (q (q (q (w 0x9fe04a846912f2 0xdac218c3330689 0xd141b246b586d2 0x1ad415c82bf123a) (w 0x1afe5308a008d6b 0x185c55c82831209 0xb45008a030e46 0xbbc660867a8e43)) (q (w 0x2f340eb864f064a 0x155c39047518f52 0x147c16d87218d7e 0x11a460d802d0a36) (w 0x694234848d0ea7 0x1d865fb882c8ebb 0x1ad43e6864f1655 0x3a418287610d3a))) (q (q (w 0x1d4618287508d6b 0x3523b0c65f0e69 0x2fdc41e46b58d6a 0x3540d286b501d2) (w 0x2cfa35ac8790eba 0x19ec13e865f0812 0x1d7619289390cee 0xc9c0d182ad0e09)) (q (w 0x1ab465882cb0dba 0xa046308c470d4e 0x3bc165c6bf0592 0x11a43cf8c1b01ee) (w 0x1c8460d485d812a 0x146c42e80f301ea 0x270a42ec4690a3e 0x88c15f85970c5a))))) (q (q (q (q (w 0xd9c3e982b9044e 0x2c1c6308cb1064a 0x25416482810696 0x1e9c34e879f0f36) (w 0x8e43d4848b06ea 0x1e7c077846901aa 0x69435a885d0a32 0x1b5e00c86d68fa7)) (q (w 0x2dd430c48a5803a 0x88e15382270446 0x89e192883b0eb9 0xd941b582bf0689) (w 0xd9c2f782228ebb 0x89c3ae834b0d2e 0x122c5d483750852 0x1fdc3fc87b90d3a))) (q (q (w 0x146442e87d301ea 0x1ad411c80d5034a 0x1c82111c87908d2 0xc1c13f851f0a36) (w 0x122c016851905b6 0x2802113c469091a 0xb2a11cc02d0e46 0x122c016851f0a36)) (q (w 0x254234848d01de 0xa9c3918a3c84ff 0x32c41a5832506ce 0x1a74164828118c2) (w 0x1f74077827f0fca 0x1234245802d044e 0x69404a84690fde 0x1f32113c2230286)))) (q (q (q (w 0x9fe0db81b31852 0xc9424583750f75 0x75c3278bcd13be 0xf9c2348753105a) (w 0x146418580e904fe 0x18f44358c708597 0x6741918121026e 0x22ec48b816f0336)) (q (w 0xd8415c82c3057e 0x68a191c34b0616 0x230437183e7855a 0x2ae432f840907d2) (w 0x1afc11c86770cf6 0x1ad6234848b005a 0x8e435a834b129d 0x11a428f851b0916))) (q (q (w 0x88c113830b0286 0x6c43fb46b5834a 0x324425946bf8616 0x13942048b890852) (w 0xc2c24586770cf6 0x11a428c8323064a 0x88c11380e90d6a 0xc941a5836489cb)) (q (w 0xb241408c611962 0x3bc27287c90d3a 0x11a416586b50d7e 0x89c18581a5012a) (w 0x221a165c0e90446 0x146c34f8239054e 0x1f6c18585510a3e 0x69411182270916)))))) (q (q (q (q (q (w 0x20d20d2c4690596 0x3a416581a50362 0x21e411182270616 0x1b741f38700834b) (w 0x89e45d83608447 0x743b342398fae 0x22ec1b442cb802a 0x18b445a43e7868a)) (q (w 0x1fec07685dc89cb 0xc6235ac4690f3e 0x25c020431988d2 0x1c8631182de8d7f) (w 0x7ea391c4d9178d 0x3d43fb47538b46 0x1c8433b47bb8f4e 0x21764568c2a8fa7))) (q (q (w 0x95c329834d05f1 0xd3c5d842f99386 0x194c1a78c78915b 0x23fe2f78696916b) (w 0x69217cc8ad05f1 0x11a45d4490d8a02 0x19144a08c489257 0x170c2ca85930702)) (q (w 0x1ea42ec864f03ae 0x11a45d4832d0c2e 0x109421080d509ee 0x13745c48429085e) (w 0x1652196c1a50a0a 0x2434196494f8b86 0x24341f081a4865b 0x268660387e487c3)))) (q (q (q (w 0x56c5cd80870ecd 0x5b40b884d90ada 0x2543da89a984ea 0x30f409084f70a32) (w 0x4344d083630852 0x10a461e8121012a 0xcb448681a507c2 0x24ac21483e0865b)) (q (w 0x2436196879f06c7 0x1d74197833707cd 0x6c43ee43e78d3a 0x69428087f7012a) (w 0x3fc09b87868ebb 0x1e1c03d8c330216 0x1d74495c0ff0216 0x1fdc48680950fba))) (q (q (w 0xcb619681a50a02 0xcb23aec7230fb9 0xcb648680950d9a 0x542486c0a90189) (w 0xd8c3d349a180ce 0x1dea4dcc1a50a02 0x5b40bb80ad0baa 0xd2c0cd819f1272)) (q (w 0x10a425983230242 0x1464234830b07c2 0x26e43e480950fca 0x2c0a0bbc1a50a02) (w 0x5bc12b416b82d6 0xf8626c83cc8647 0x176c40180ef1961 0x185c30d867104be))))) (q (q (q (q (w 0x15c434b84490bde 0x13dc04a869d0696 0xcb416484690502 0x5de0bb8519034a) (w 0x2172196c7530c55 0x10a425985718242 0x1374234830b1712 0x140428280950fde)) (q (w 0x5dc1b187b1034a 0x696203848e82ef 0x1d42113c16f044d 0x306c07483750a56) (w 0x1e7c4548501191a 0xd8e06a809508d2 0x68e2ad84530345 0x3dc35386dd1612))) (q (q (w 0x272a2eac469091a 0x14042ea47518c6a 0xd8c140884f025a 0x12321b1c0d308d2) (w 0xd8a2bac4690aea 0x50c2ba436382ee 0x21e40748c8e8bab 0xa5614a80ae8ea7)) (q (w 0x1a9c36e81a30ab9 0x11a4246848b005a 0x4b409785010286 0x68e0bb8363109e) (w 0xd8e42781210ea5 0x2b60fe80ad00c5 0x1de20fec41107ad 0x139a3a9c105022e)))) (q (q (q (w 0x22c4655477b8cba 0xf5a42ec3790d4e 0x5b420883ed00fe 0x2413b81850bda) (w 0x66a13bc5c30b2a 0xb540b682f10862 0x2432385928863 0x2b448e818b05e2)) (q (w 0x75c32785c300fe 0x193c0eb84310ef2 0x8401589bb0f52 0x1e6c074848919a6) (w 0x13dc29f81210f3e 0x1fc5cd83d6815b 0x9dc32287531282 0x193c0eb80210b2e))) (q (q (w 0x21743d486eb0b86 0x13dc056848f06ea 0x1e7c3cd80d50aea 0x1e9c427812f025a) (w 0x12bc1c981a301a6 0x1f92056c17708d2 0x43436a421f843e 0x14fc4d442778242)) (q (w 0x9dc18487b5021a 0x213c0908095043e 0x1e1a10fc5d509ee 0x9d4042807b02da) (w 0x30ca042c7b902b2 0x3fc085878700f6 0x2543ae4085810a 0x21742e187f884eb))))))) (q (q (q (q (q (q (w 0x55c247837507b2 0x21413a80e902aa 0x1f743fb812d0a7e 0x13c2ea84f7043e) (w 0x213c09084af0726 0x5dc056809508d2 0x34c3d340858346 0x3222056c1a302ee)) (q (w 0x19bc27e862b0b06 0x123424784af005e 0x3a40aac8a305c2 0xc2c5bb82c9191e) (w 0x2b404a87e508d2 0x2b604281a302ee 0x24e40b788bb06cd 0xd2c29f819b115a))) (q (q (w 0x1e6c427869d0242 0x354056817701a6 0x62c289801882af 0x95c502826b015e) (w 0x24e40b7817106ce 0x22b40cd8697088a 0x1a7429f834b11a2 0x213c09087230f6a)) (q (w 0x55c0748177012a 0xb240aa40ad815a 0x2b4042817708d2 0x2b600c82ca810b) (w 0x2140bb80d30f61 0x55e280836282ab 0x68e2a88571109d 0xc2c0bb81571069)))) (q (q (q (w 0x21404a87ef02aa 0x5dc0aa830b0346 0x21604280950fde 0x1ffa0aac5f50c35) (w 0x2e020abc2210a42 0x13640ae8b6d170a 0x35407481570fca 0x27a0abc0950fba)) (q (w 0x28d4174818b03ba 0xf8422e810d066a 0x11a424684f7194e 0x57606a84d916da) (w 0x1464427812116d5 0x1f9426c8b6d02ba 0x1f7406a8157191a 0xa140fd4157812a))) (q (q (w 0x5de5f98a4102bb 0x25406a86cd02ad 0x2abc19540d5810a 0x21fc1be85e70b02) (w 0x55e32d848b1222 0x26ea0d1c9dd14b1 0x1ea40dd89650912 0xcd40748bcd05d2)) (q (w 0x89c0c3421f8cb6 0xcec420827f066a 0x189c0ab830309ee 0x3cc3588c6300a2) (w 0x87c0958ba901da 0x296407480d508d2 0x1bfc392873d0e26 0x149432d81f30a4e))))) (q (q (q (q (w 0x1640cd4221810a 0x5bc11c4227833a 0x2fe417481d10473 0x1f5c113426b866a) (w 0x23b43d542278472 0x96415f8c4317ea 0x9ac0828779044e 0x5ac3cd833505e6)) (q (w 0x149c292851901aa 0x123427b865b03e6 0x88604284690442 0x246c135c239030d) (w 0x13dc1818c4304b2 0x1ac4259805102ae 0x3a407680f30346 0x29643dc80d508d2))) (q (q (w 0x1bfc392873d0e26 0x149432d81f30a4e 0x5ac11080850f3e 0x520d1c2210f3e) (w 0x2e743c38607013a 0x5bc0b8816d04ae 0x246c3dc818b030e 0x170427b8c4304b2)) (q (w 0x10c02881570606 0x3cc1c986b10d6a 0x4ac5d480e901da 0x1c94182879f02d6) (w 0x1cf437f8a590e26 0x11a432d81f30346 0x214293852501aa 0x106c161809e813b)))) (q (q (q (w 0x1f5c135818306c2 0x7440ea81578472 0x5ae19a82e90366 0xc04341833f0659) (w 0xcec0cf41a385fe 0x214069821e83e7 0x87e06a809d060a 0xbdc315859f1195)) (q (w 0x12bc343804f0856 0x21e4427850509fa 0x214234865b109a 0x87e04e821f0443) (w 0x27410f80d30f3d 0x170c45d8232813b 0x5aa10fc1d70786 0x27436680d5021a))) (q (q (w 0x1ec63d416b812a 0x25436681b084eb 0x148404e80d50fee 0x1f5a13bc16b010a) (w 0x8ec1b5827f857e 0x1fdc49582768477 0x354042852102d6 0x5ae04e80950d9a)) (q (w 0x2543668b77191d 0x27606a809d02d6 0x5ac04e80e90441 0x3b407986b0813b) (w 0x5ae2fc868881ab 0x1862110c26305bd 0x1a9c65542778bf2 0x123c24580ef01ee)))))) (q (q (q (q (q (w 0xbde13081cc8597 0xcec63e430985c2 0x18ac2d1839c865b 0xbfc37c86830e6e) (w 0x149c25681a30602 0x196c6668c508347 0xcfc34543638592 0x98435886a70e02)) (q (w 0x31641718a87005e 0xd8a20dc489080e 0x149c0d184b3025a 0xa041648085012a) (w 0xb2a0d1c09d08d2 0x11a414088a10856 0x213c096841b111e 0xa0416481a3111e))) (q (q (w 0x68e04e808508d2 0x123418c8a590109 0xb2e04e84690346 0x213443f833d189d) (w 0x3bc07b86a70596 0x11a414081a3091a 0x28b2042c09d010a 0xc1454f832518fa)) (q (w 0x172c2e786890676 0x1ff404a80850fd6 0x79c418409d810a 0x1f542e486730a02) (w 0x1ff404a87eb0b9e 0xc14042809d108a 0x21404a87eb0ffa 0x173c2348bae812b)))) (q (q (q (w 0x21604a80850b9a 0x10204ac37507ad 0x1cd204ec5950012 0xb2e14681a384ca) (w 0x67218cc51913dd 0x14c0a043638546 0xbcc46381568837 0x245c51942f3866a)) (q (w 0x17c44d7443184ae 0x15c603d8b7e88d3 0x9da2bac1330ed1 0x96c30c459f8776) (w 0xb4c0e882568bab 0x16a2323c2ed05d2 0x1ad62fa868b83ee 0x1e1a36ac5e1167d))) (q (q (w 0x144c00e47238266 0x109c30c47538a16 0x1d4c36b475d8c3a 0x17bc2da46d78a16) (w 0x7641c485948fff 0x4cc3b748418b86 0x7a4180485d826e 0x141427e88c0911f)) (q (w 0x22c62c1848e9153 0xc04463c2851491 0x248a48dcce111db 0x5c40c2434d869a) (w 0xdae49c836a9247 0x1232495c3291491 0xe5465a49a98cde 0x7e465643998732))))) (q (q (q (q (w 0x1ffe1c987fe935f 0x62a45bc8b70399 0x18f407349b9864a 0x27be0dd859693bf) (w 0x9fe443827f06c9 0x249a50dc1c117cd 0x28141b349278342 0x29360d08bfe9467)) (q (w 0x165a528c07d02b1 0x16da52cc38903c2 0x22ec1184a8f80be 0x24446f4aaf91be) (w 0x2aba46fc79b0616 0xe618580910072 0x217a557c2cd0dd5 0x164a17bc92f05ee))) (q (q (w 0x1ffa3e1c7c304ce 0x23d43c747ff83d2 0x2cae03481509607 0x296a59fca310ff5) (w 0x6f416f4a5b8be6 0x2dd60878c3696d7 0x2e624cfc4cd133d 0x101c56c4b778a82)) (q (w 0x269634e89a495b3 0x27f252cc64f14b1 0xc1410f49fd85a2 0x10c648e8430843f) (w 0xe20f3c30503cd 0x270432340398b82 0x2ad634e8ab48c8f 0x1b52179c30505e5)))) (q (q (q (w 0x17245de46d58b92 0x296e2e58a5a9703 0x5da499c1f71265 0x5c1134177800e) (w 0x2c6e1888b1a844f 0x27f25c2ca0f174d 0xc2c11d49fd88e2 0xdd41c983d28477)) (q (w 0x2e560f788ca9713 0x2e6622e84570029 0x27de2a6860313ed 0x66a3bac7750c01) (w 0x7041714b9d82e2 0x2ec62f88ce8974f 0xdba5ddc4571811 0xdf45884bbd8752))) (q (q (w 0x1c8e09b8722979b 0xb8a215c42b1195 0x116c2b64be7859a 0x2fde01d849e97db) (w 0x62a5ffc28d0d55 0x67a601c0970232 0x16f447d4c078156 0x10d40654c098afa)) (q (w 0x1872609c0ab033e 0x95a12dc26304b6 0x7644b14c1b8526 0x1245d14c298afa) (w 0x162e013858a9857 0x32842f78cf90439 0x2fae0958beb0256 0x1bf2617c47118bd)))))))) (q (q (q (q (q (q (w 0x317c379847115ba 0xb64130831103f6 0x2bf44018285004a 0xb244518ce10602) (w 0x1ffc6394c338256 0x30de48c8c350fff 0x25a261ec1070f0d 0xcfc6174969820e)) (q (w 0x4ac6268c350962 0x14840958c36985f 0xa94191819c986f 0x1ea2625c437086a) (w 0x14425a4c4f9812 0x3166097830118a3 0x1292600c4d31801 0x741b64b919722))) (q (q (w 0xe441c583fd0032 0x2cae0948b2a98e3 0x1263cc1ef154d 0x30ba63dc1c3037a) (w 0x30be0958c3518a2 0x25ae1aa896b0fad 0x72628c2c918f5 0x147c6154c7b82e6)) (q (w 0x12c2615c4b10966 0x14962928c7d88de 0x1b0e35086c301f5 0x321e361802b05bd) (w 0x313e0dd81c3189d 0x242a50ac4711429 0x31a644c33f03d6 0x10dc00c4c8d8146)))) (q (q (q (w 0xa143834c8f881a 0x2fcc5208a15132e 0x214c50d8471025a 0x228c40182610592) (w 0x29ee0978a7a9437 0x100250dc2c91436 0xc2c13a4c918d5a 0x1f7c11582e484eb)) (q (w 0x321c401422b8386 0xb2454647df8592 0x67a64cc12b190f 0x2a4609819709e6) (w 0x304e095892689e7 0x6e41fe84770c95 0x223c2db464b836e 0x328e1ba87bc911f))) (q (q (w 0x31162cc8c450949 0x163a430c11510c1 0xcec47f458f83e2 0x23fe095821d1322) (w 0x12d2653c3fd06e1 0x23fe09588ff0a32 0x2302656c33d0e09 0x11e45bd4cb58512)) (q (w 0x135c66d84a102b6 0x2b1410689a6996f 0x1292660c9ed0be2 0x2fcc3614cc5821e) (w 0xb2453d8c9903e2 0x331e0f88803124a 0x3312669ca150d85 0xad430e4cc5870a))))) (q (q (q (q (w 0x7c41e24ce588a6 0x27064e087b8878b 0x73a678c4d71785 0x1c0410a86e9004a) (w 0x33e62fa81f111de 0x7a4681cd031881 0x343e2f88cba9a1b 0x279e53f89e70ecd)) (q (w 0x27425a2cb450315 0x1b44ee4d11860e 0x17cc1ca88889a37 0x1ac423884b29a43) (w 0x13c4654d2993ba 0x127a695c4af0962 0xe14696c4d7021e 0x117c22c8a389a5f))) (q (q (w 0x33661c28cd89a63 0x315a699c5f1193d 0x170c1ee4d3591aa 0x34de1c284d70122) (w 0x1efa5e4c4d71791 0x12b444747bf825a 0x18fc2dd44ad8726 0x3c407586b0911f)) (q (w 0x200408d82f29a73 0x1cdc37c4d3b8fb6 0x259c0e4858a9a7b 0x34fe2e188fa8b17) (w 0x350601280270b19 0x6b41c28bbd07b1 0x6cc61484d70122 0x541b84bbd9812)))) (q (q (q (w 0x6cc0dc8d3e9853 0x35160898bc49a87 0x25026a3c12b1a1d 0x43c3d44d4988ee) (w 0xf7402b83d29a97 0x353e28c83c49a9b 0x2e8665086831741 0x2d7a6a8c11d0ef1)) (q (w 0xbec2d64b5f88e2 0x1a1425a4d539322 0x4ac10e89911aab 0x355e1ff88ca9323) (w 0x1b0a6acc2c306c1 0xe442cc4d5b81a2 0x46c3af439183c2 0x357e35587089abb))) (q (q (w 0x103c2b484ef0a2d 0x15a6066818b0306 0x358629b84cd0975 0x13dc28081ab1035) (w 0x70c5544d6394c6 0x17042db4aa99072 0x21c12a4d65874a 0x359e280867684ab)) (q (w 0x17362e685cb0b51 0xd5a6b4c6330975 0x351424e435783d6 0x14f45f64d45893e) (w 0x276e52d89da97db 0xd5c6b5ca230601 0x35b616480eb01e2 0x272a3a8c62f0ea1)))))) (q (q (q (q (q (w 0x2c1a6b7c6370c7a 0x18e44804b078a7e 0x19544d24d718c5a 0x1fcc04287f49ae7) (w 0x35de042876a9aeb 0x14d4266839f0975 0x133429a8b609af3 0x12ec32285ba96c3)) (q (w 0x18b46b44d7b8cae 0x35f609c81609ad3 0x27fa6bfc6551ac1 0x35224ffc4cd0cae) (w 0xe144a74d498a1a 0x178c2ed8cb0929f 0x544011814c9b03 0x54c0228ac69b07))) (q (q (w 0x1e12563cb5b029a 0x152414a4d85811a 0x2daa14ac19b032e 0x13ec1f44b6b8652) (w 0x1140138a0e9b0f 0x5340a98491091a 0x11c02485aa9b13 0x2332570cae102a2)) (q (w 0x12ea466c6510236 0x12ea6c5c63d0c92 0x1de26c6c36f06e2 0x278e3b880a513c6) (w 0x2e4627b85531721 0x19744388aeb0601 0x19cc5e782610cbe 0x112c5c8867b141a)))) (q (q (q (w 0x1d843394aeb8fb2 0x2d1425247618cf6 0xac419a876109ee 0x2bac30b861d0506) (w 0x194416d820b0eca 0x1b524f1c9e30ed2 0x185a575c65f0cba 0x24e41b24b4594b6)) (q (w 0x6d40dc85b69723 0x363e3e28657074a 0x36462a385411149 0x8526c9c50b07f9) (w 0x36560df8ac504be 0x27860dc81b513c1 0x364a6cbc4cf0ae5 0x102c6644d938a26))) (q (q (w 0x224644885289b33 0x19ea4f0c3a513c1 0x62a6cdc49f09ee 0x2143e04d9d8a22) (w 0xdd42c28d9a9b3f 0x36862a483fc9b37 0x325f8c51317e1 0x3616480ef01ee)) (q (w 0x195421f84451905 0x11b40984c83833e 0xf6077803c9b47 0x26026d2c46d0919) (w 0x1e6c2a4819f087e 0x150c5ce4da78676 0x369e19d8da707fa 0x189423588471181))))) (q (q (w 0xc441308ceb0faa 0x211e164880305c6 0x1d9c03282b511dd 0x33442e9815b003e) (w 0xffc42380e909a2 0x5c00d87711b4e 0x211e3cd801311e2 0x2bc4bf817907c1)) (q (w 0x67c0cd84bd087e 0x93400b84cf0a72 0x5e442387c882f3 0x5c00d87710676) (w 0x5e63cd801311e2 0x12f45b1843f0331 0x7c3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614299400529598587940015374877212676),(4,1941645),(5,92919001432212),(6,25995041347459373445849094),(8,1040455223477985427),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,846777897163235461),(28,1040433780048076953),(30,1787975784867209222),(45,262471096758649569837196558340),(56,885524789128048197636),(66,712789),(74,1044949476047913029),(78,70126147029229947958919301),(80,1216014784571498502),(82,8412530502476195242009),(86,981897982156013608),(92,5435883867156147364742822828769284),(103,391835709247488007),(105,51682885672985),(106,1842018978516606982),(107,6577340475),(108,7969930297429825233041),(112,69825297104934),(124,8523368653935823323305),(152,10256777048638680662034),(170,56630217932847),(171,56826302698418751839305860),(174,10847144917140509089798),(181,69827176153135),(185,1126021967399051411),(187,1324114371378741267),(188,403599585820111875849914327064),(209,4021867623168180912174),(210,418881500093194260),(212,73753035317191154398240964),(213,125908847091925),(214,125908376821907),(215,127008022667411),(216,1013411082570768532),(229,10773132750418941878276),(230,10773348923201055662084),(231,10773348927599370608644),(241,810742502202318980),(242,1026915284316102788),(243,1148541612185690274),(246,56631425884201),(249,122055858176063),(253,10847144907794660253702),(254,8744801638765108428936),(257,628947897455209185317934907527),(258,95668787273862),(259,126455112851590),(260,126455515504774),(270,47833453936665),(271,1031423831812882568),(272,490925348289396781),(273,119687567112827634096283672),(275,8191201146623600435335),(277,66498890031566697129222185),(284,6936804528615570292891),(285,1153024870042583193),(287,959350843336982537),(289,1806001728584532012),(293,968375086297063574),(296,12027736546106338050089),(298,7969952807728494854277),(299,102266259734690),(301,5369077797),(309,66497856883333220179132564),(314,92919001415815),(315,69826236514351),(319,1153024871049273506),(320,47834259169287),(323,3355828239),(325,391858250309730311),(330,64986773364256134277496966),(331,631421661655156530906915872916),(332,105014636109975),(333,113260906021007),(335,1013428677709955220),(336,77380661420849021262217422),(337,16040902799),(340,55528894357545),(343,3959857188),(349,936844941103079560),(354,828755250437603461),(357,33551713361930227492012084),(364,47830433603591),(372,846777897163456660),(377,99517145038996),(379,88255274563517779733061636),(380,9445881505701604638870),(388,722987208043732520057752944644),(396,9408965512751395758175),(401,95669055668379),(406,103366441558065),(418,140200551743650),(420,1153061704688861359),(422,140202632241302),(425,56629010014249),(427,32038674240281149647765508),(428,8523726907),(433,1076486769678467226),(437,1153022671489188002),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(456,73753182891143744342892677),(459,56631426146311),(460,262474421489161483201370275844),(470,8191327264457945718919),(473,1035945575865442438),(476,1062975419496824969),(477,69827176046639),(481,125906632220841),(482,69825901346857),(483,69825296998447),(485,972861642219069573),(486,1013431976714764433),(496,67103352950410354069995654),(498,37936372719621),(499,1148541612387016866),(500,1837526928123871308),(502,923326993851793540),(504,55531914371117),(505,932334193106534532),(507,6375989296),(508,986377388634980484),(509,14462679743887972073488),(510,119860593524899),(512,122106193754026809466961970),(513,8188182605),(525,963853893275631753),(533,33551602663466231138934790),(534,140204511650017),(536,1148517422460141730),(550,9445881521099197178046),(552,53331481591825),(564,69827243597894),(569,14351972260597132320786),(575,69825901404230),(579,463922444504473622),(591,990910679573102740),(595,9261364524272049627284),(598,609136625549358371544742027314),(606,999917878962077846),(609,123709488226454),(624,441403896880578610),(626,1112492474403037332),(633,5152286701149666042906178862850184),(658,69825095983126),(661,828761847171424348),(662,38085074455495893823635532),(679,118207768854673),(689,549493036447842323),(692,537330057055063101275280343176),(696,972878685924434055),(698,8412404431376664789092),(701,213861857525859),(709,3726683684792017559557),(711,463918595072925721),(714,1062977070777794724),(717,846776246755074196),(719,69827176529967),(727,262474420123940274566078980100),(730,1071984270166769830),(732,3172948079714691497988),(739,7248404551),(742,7181492262),(744,43984693362735),(745,968366838886088852),(746,60480387653669),(747,43984559145005),(750,123616465476733266517180420),(756,73752924623204367514050724),(757,15906668716),(758,15906472108),(768,13503584176538181550126),(772,139654017630414),(773,131407076245678),(774,139654017433774),(777,10847144907794660253719),(792,1022438075987951764),(803,73751411801025943365296276),(805,75566940622994009411387555),(828,262472306053458110236139708460),(832,9445876983410548113534),(837,60480052543535),(843,1153061708313116862),(844,125355601207437),(848,213856219611140),(849,122058542596243),(850,216055242866692),(851,218254266122244),(852,414377898519330836),(853,1751958533056086060),(854,222652312633348),(855,3318039),(856,224851335888900),(857,486444291267928132),(858,6913015855),(860,3318025),(861,3350793),(863,7231862348606625349765),(864,3318031),(865,3099161102320341663748),(866,3252501),(867,3350805),(869,5369339952),(870,101715093651496),(871,3350807),(874,490941842641600558),(875,8302030241950336450612),(880,3318049),(881,3350817),(883,216195324652478471),(884,3252517),(885,30226281806164425760096260),(887,3350821),(888,3186983),(890,3252519),(891,3285287),(893,171519927288425512468309148223924378910759),(894,1769972931565568044),(895,1751958535203831884),(896,1783483730447679532),(897,1769972933713313868),(898,1819512527466643500),(899,1842030525603495980),(904,59378997108781),(906,7248248883),(907,9445881507354093748439),(912,67623992074276),(913,810732055700734004),(915,972870438513442949),(916,3252549),(917,3318085),(919,9003042556542897201189),(921,3252551),(922,3910984495093021786156),(923,3318087),(925,1806001730732277836),(926,1824016129241759820),(927,1783483732595425356),(928,14647120165776485146642),(929,14757800630218742456338),(930,218259904036963),(931,6912925703),(932,262470492037476330044412796974),(934,1837526928593764384),(935,224307217989731),(936,134702926627003),(937,123709890871443),(939,3318109),(942,7248404528),(943,1031445275242807444),(944,3984974152062789337132),(945,1031448024491663570),(946,80273342496875),(947,756685010740740136),(948,1026900988382969956),(949,954843394345042004),(951,1143994578694602878),(952,963850593599782998),(954,311994441502579288907440308268),(955,1035908187637710950),(956,684627416702812184),(957,423388948615282714),(959,88255274414892394825711620),(960,486444288650321940),(963,810728206269186100),(970,7248535643),(972,8449455565305607004329),(976,9003042556542897651821),(983,52232909922372),(985,6778691661),(987,1031448024155627655),(989,8264952076524132671509),(990,486444289657053225),(991,218258896773124),(993,604186074354943536044875063464),(995,6778396717),(997,1040449725516685462),(999,9999654948),(1001,50581561843748),(1003,12819202210),(1004,6778658893),(1007,3099323249499515797510),(1014,490943490231140372),(1016,5704917069),(1023,574473998380395573308752715798),(1025,4026966036),(1026,7859069664260307075112),(1027,1035926878865449012),(1028,22542404493329),(1029,633902378396380561943999946914),(1030,1148541614467514530),(1031,454896551270432809),(1032,112711754195080),(1038,69825297244231),(1044,69824827506767),(1049,15089616805076205092868),(1053,6107603004),(1056,129757741392005),(1060,463924093772251215),(1061,382835107532316694),(1062,8523595838),(1063,51682885672982),(1064,95118830026900),(1065,55528894308372),(1066,69825297276990),(1067,8523332619641111781512),(1068,1148541614803321040),(1069,108313439240333),(1070,1143998428126150782),(1071,46733271146521),(1072,9002970478057132277913),(1073,134152566751385),(1074,9408812373322977894598),(1075,56629546762262),(1076,21103644616109065685745928690177458180),(1077,131401304367238),(1078,47830903496724),(1079,1153061708313116883),(1080,8254898198),(1081,1013432525396541492),(1082,51682885394454),(1083,4161183766),(1084,50583374045204),(1085,9408839395470833500310),(1086,1148536666665402521),(1087,8523579452),(1088,103366240919692),(1089,954847243776589908),(1090,9002984002601855647877),(1091,140749837828258),(1092,60480052568134),(1093,65288635776189726359715880),(1094,977380085454241844),(1095,9261373541367915528358),(1096,32040076422541273759072332),(1097,1148541614937571544),(1098,140202833838296),(1099,119307280056404),(1100,119307280056406),(1101,9003074083391570215081),(1102,9076843046387410722982),(1103,1040450275608510614),(1104,8523726942),(1105,3557064724),(1106,981897982156111924),(1107,69826371108947),(1108,32039965697034236278980652),(1109,9003002018649834406093),(1110,1153061707238989974),(1111,8523726910),(1112,3726688205987186515988),(1113,122060287959175),(1114,1148555359436914863),(1115,262473513614020486333089488900),(1116,828761847507370120),(1117,102266461036706),(1118,990910679573176468),(1119,69825901232176),(1120,32039854985043497118449708),(1121,9002970478057333629075),(1122,968383332164452484),(1123,4649056922774018555943),(1124,140754602623152),(1125,32040297760945562395926534),(1126,1013430876867567797),(1127,77078245480481431733387414),(1128,140202833264782),(1129,55529364168745),(1130,84122639433780),(1131,1044953874564694152),(1132,1108004270019068039),(1133,118761551667347),(1134,56631627382820),(1135,127554691555352),(1136,15053020599040051159118),(1137,1013428677844189334),(1138,69825498669118),(1139,46733808001044),(1140,1153061707440652496),(1141,140202833838230),(1142,38085074311364760412979222),(1143,56628070391816),(1144,84122774044758),(1145,118761551667348),(1146,972861642219094161),(1147,972878684850552965),(1148,76775054650753708889129102),(1149,1044961022799683748),(1150,972895730905170070),(1151,9445881440274957778969),(1152,9003056068993060798660),(1153,4026966052),(1154,486439340780929068),(1155,6778486820),(1156,572010484829143110),(1157,4161183782),(1158,792729751416569992),(1159,2662693),(1160,8523710556),(1161,54431530385428),(1162,90719708946482),(1163,1148555905367113890),(1164,572010484829044761),(1165,2555846079644826292149080385855510),(1166,103915996954786),(1167,53332622442513),(1168,56826007555014421858173020),(1169,120960977109132),(1170,22542538678277),(1171,436871705521209361),(1172,67075914219597),(1173,4649056922774018629678),(1174,120958897053836),(1175,46732801245209),(1176,67623992074260),(1177,6912614447),(1178,59379802611732),(1179,59380406452284),(1180,12685000866),(1181,6174695484),(1182,53332018757692),(1183,1126021967399051474),(1184,140202498285778),(1185,75318694191124),(1186,73753035317191154129543332),(1187,7248502869),(1188,382835108740366361),(1189,999917878962077849),(1190,104465954111549),(1191,1062975420436390052),(1192,1112492474403037348),(1193,981897982156251301),(1194,1148553160883396798),(1195,7895855029175781105673),(1196,22542136057863),(1197,83023127379993),(1198,3557081110),(1199,5570347030),(1200,47833453740054),(1201,8560320698775009263749),(1202,8188108892),(1203,238708374114467845),(1204,120960574783635),(1205,7674705823907699630222),(1206,6174507059),(1207,73753219726077949579468996),(1208,9371909852130196578344),(1209,1148553160883421371),(1210,120960977436820),(1211,184661330094096391),(1212,81919790981202),(1213,98967322140813),(1214,8187715629),(1215,1013394038865428625),(1216,999917328065044630),(1217,69827176415279),(1218,1013430876934693072),(1219,56631627259945),(1220,8560262142083107954821),(1221,7248248891),(1222,486444288650280980),(1223,60480052420678),(1224,572013783363928089),(1225,1153022671824634001),(1226,9445881487010712273041),(1227,1010197459141419770583825326102),(1228,69827176489054),(1229,990895283725566097),(1230,631419243840446821342454792354),(1231,127008694296791),(1232,144128933447737351),(1233,1153024871049216145),(1234,140204511772897),(1235,60480052568102),(1236,553989488914178068),(1237,81919992356949),(1238,454892702778163205),(1239,262474420308385197304903254020),(1240,1153045214430691533),(1241,1153045214162247888),(1242,118759605084293),(1243,8188108860),(1244,120956212314173),(1245,6778552356),(1246,67076988084309),(1247,972894630654935133),(1248,1098981675520778292),(1249,77380661402821424854696098),(1250,8781505959783715618961),(1251,9076843046387409543207),(1252,131398552535110),(1253,1126004373065261234),(1254,972891882009985093),(1255,9076843046387410083975),(1256,7969952809929598738585),(1257,122058542735495),(1258,8523669598),(1259,77380661366797577248817318),(1260,1022420481855627428),(1261,17614360275002762773071305326503018500),(1262,1842020078028251140),(1263,9113637413006729183379),(1264,130857387614371),(1265,2542574905778865057049024881947894127677218838),(1266,9408852906269715513494),(1267,7674638260566366494760),(1268,26391030702085),(1269,8560329700476370092167),(1270,69826236964912),(1271,9003056068993060732965),(1272,990895283188695173),(1273,56631627399206),(1274,684626311486185496),(1275,1148544912465641617),(1276,954842291477291049),(1277,792725353370058887),(1278,47830500802579),(1279,1040455223410835654),(1280,32040223973969267557703684),(1281,490941842641690628),(1282,102266460979345),(1283,53332488167441),(1284,1747442840008957956),(1285,68916889132204192324452500),(1286,59380406648868),(1287,32039670540121858879045636),(1288,53332488593440),(1289,120960709206197),(1290,6308945939),(1291,382843355748802585),(1292,50581561843732),(1293,38387305874353159697408020),(1294,16039903280),(1295,91820294275113),(1296,8043748802220791185540),(1297,218254736023556),(1298,486439340847964181),(1299,69825901404201),(1300,122059146903687),(1301,1837526928593731665),(1302,876592),(1303,262470492037476330044412821548),(1304,60480052568105),(1305,9445588753035067408529),(1306,1026941673467609241),(1307,8523227183),(1308,1144034165945630846),(1309,7382736973),(1310,3689691126247949647876),(1311,486444287844851717),(1312,5838979091),(1313,968371786755506323),(1314,14429888659),(1315,38387416640403588738809919),(1316,4649056922774018572332),(1317,604171565363247440830805516309),(1318,436871705521192977),(1319,4160954387),(1320,828746454143238279),(1321,15053043121986124595276),(1322,53332421550148),(1323,572010485097603104),(1324,1044961022799421573),(1325,4095641104608263618604),(1326,1013431976714739920),(1327,999903580948406407),(1328,53332018831392),(1329,876636),(1330,1026918033095172228),(1331,6174507067),(1332,56631426072617),(1333,56631627399209),(1334,140754603065566),(1335,9003002018649834406069),(1336,1148536666665402575),(1337,53332488609824),(1338,936845489248206981),(1339,127008492937429),(1340,572017632594370593),(1341,47832111587335),(1342,936845489248239749),(1343,114361021636741),(1344,32040223973969267557703701),(1345,140754602655920),(1346,932341889620869256),(1347,69825297096763),(1348,999917327528108167),(1349,876624),(1350,56628204609558),(1351,74357498236005667501695111),(1352,9408965508355497582782),(1353,1108007568553975958),(1354,69826236964944),(1355,69825767153749),(1356,6778798148),(1357,3099395315889445421062),(1358,53332018855968),(1359,876604),(1360,8523653180),(1361,1026937271796531260),(1362,1747430194417139756),(1363,3099287203109908037636),(1364,125351506649129),(1365,3288719382),(1366,55531847458852),(1367,247613700556247612757293187076),(1368,104466155225230),(1369,27491079413798),(1370,77077322882042025806602388),(1371,47833453633555),(1372,6174416941),(1373,55531511914573),(1374,59380406648900),(1375,262474118076930293647676858374),(1376,56631425687559),(1377,382828510462550021),(1378,59380540940324),(1379,262473817100029646079260827668),(1380,56631426277455),(1381,8523710524),(1382,12818202662),(1383,59380540940356),(1384,55531578957860),(1385,8523702366),(1386,69826371149918),(1387,8523595835),(1388,418872699906048006),(1389,101167217803412),(1390,7181320242),(1391,130857387729111),(1392,3800484196624749502471),(1393,9003002018100078477460),(1394,572024229395554336),(1395,67076987691053),(1396,3099287204209620992004),(1397,67627280613422),(1398,4094124070),(1399,4501446957881608257557),(1400,7010609527006506008721),(1401,1026940575633997924),(1402,454889953395154949),(1403,127008023158934),(1404,9003002017000365523125),(1405,972895723387936791),(1406,47830433693704),(1407,572024229395554366),(1408,33539064479766),(1409,68916741400606921777250320),(1410,1148555360443678942),(1411,1153061707440390306),(1412,53332622876704),(1413,12027628455864977121286),(1414,981902380337037398),(1415,9408947493957323702462),(1416,50583642480708),(1417,32040297805993104481304652),(1418,999917878961037335),(1419,8560329700476840444040),(1420,936845489248256133),(1421,38083487882362272186679300),(1422,14942434715138039472204),(1423,14610393321811267543116),(1424,1004420928631717972),(1425,110621361560689984376537134),(1426,6778650672),(1427,9076798001593969074199),(1428,9445687830027510120464),(1429,391835709717291015),(1430,604183654879774629128886763668),(1431,7859209291242790887558),(1432,7248511067),(1433,120409140920460),(1434,1040453574210543766),(1435,1108004270019068111),(1436,74357498236005667501834374),(1437,1044953874766020741),(1438,73752444949314404689027219),(1439,8486312982319238381609),(1440,69823657410009289765077124),(1441,990904630581035153),(1442,32644797564242123913904172),(1443,7248240693),(1444,46732801286149),(1445,15089670863666976956420),(1446,25390246427772384673071110),(1447,463924644199129120),(1448,1468220762757849127),(1449,56628204453895),(1450,2150190451166439119284305637031940),(1451,1148538315999994054),(1452,8412683654553561759844),(1453,454914145603756037),(1454,631423777164660349180062433318),(1455,51682885181459),(1456,140752589611215),(1458,8302021206160155213958),(1459,1035950524204638342),(1460,7382802480),(1461,29140413947945),(1462,972878686729740421),(1463,756688860172288040),(1464,6778552380),(1465,1108009217821393049),(1466,84122639843412),(1467,1148538315932745878),(1468,59380137852945),(1469,7785255666367503343748),(1470,1062977070778040533),(1471,972878684850552967),(1472,4021845121114304888878),(1473,1076457629264707728),(1474,262473514610288799092190527492),(1475,1044943978355105801),(1476,1044953874764980293),(1477,81919790997589),(1478,7859159753297432559764),(1479,756688860038086696),(1480,1153025970560942242),(1481,51682885648409),(1482,262474119257666047147430453287),(1483,69825297277007),(1484,123709689569413),(1485,123709689569415),(1486,122060489080982),(1487,90716957876316),(1488,38387453497865688186150934),(1489,3763487110841554223108),(1490,52232909922324),(1491,238718270792957957),(1492,47834259308569),(1493,972878685924434053),(1494,572010485164728400),(1495,67076786634805),(1496,69825901150249),(1497,120960776315013),(1498,1148545463832297679),(1499,959350843336982664),(1500,140202162692249),(1501,123709823844559),(1502,8560329707623531487385),(1503,9445881514501254799550),(1504,959367885968556180),(1505,1031443076219551892),(1506,70126147096801536703266948),(1507,972870438513459348),(1508,7859141730650706591892),(1509,972878684850651269),(1510,97926681151980904263548932),(1511,7248511027),(1512,1098977826827436180),(1513,1153061708313141438),(1514,70125593703468927250366550),(1515,1062977070777933988),(1516,9002984002601856114836),(1517,140749837828159),(1518,1013431976446263389),(1519,8302007727800557535380),(1520,9076798002144061571207),(1521,553998286080999485),(1522,9076798001593970114695),(1523,29139474219027),(1524,53332622385169),(1525,8560329651539981877273),(1526,1013430876934627473),(1527,15101255815),(1528,123709958062285),(1529,5838782483),(1530,8523669566),(1531,8117540287062857785477),(1532,120958427021460),(1533,1153061707440685264),(1534,2150190451166549817764247190577173),(1535,14352066847183013888044),(1536,1031448024491663508),(1537,990909028627521669),(1538,9003002018649833898131),(1539,999912929481638033),(1540,127008962683044),(1541,1153061706366836926),(1542,7969930297429825101957),(1543,60478508638253),(1544,1013431976446263501),(1545,436896995362414609),(1546,972878686729740438),(1547,936861434247258248),(1548,1062977070777794597),(1549,860289795288826018),(1550,9076870068535266394247),(1551,10133848102),(1552,9076798003793396162710),(1553,1108005919353659542),(1554,972878684850667655),(1555,7859141737249454194841),(1556,65894242622850079749456006),(1557,252569087675446006927650267140),(1558,1013411082570768534),(1559,38387158331941709458644996),(1560,10773389486384832880644),(1561,3763527633344072458260),(1562,51682885287958),(1563,8560329651540653170713),(1564,139654017433777),(1565,7969961814929628668051),(1566,7859123705255805616180),(1567,32038674249289997230465028),(1568,51682885287961),(1569,38387305887874955239481388),(1570,332154806985943009991273135773549839351976),(1571,1842018980395655174),(1572,981897982155882520),(1573,517521505343009488080813179022),(1574,51682885484569),(1575,69823325080296518278488088),(1576,2150150837085292667578302660231172),(1577,972861642084778119),(1578,67076383744045),(1579,959367887042322580),(1580,51682885386247),(1581,117110136447129),(1582,9003024536647971258573),(1583,30829305680793252013326340),(1584,50581092057133),(1585,47834259144711),(1586,722989929860829607499663720452),(1587,8301994201055266766984),(1588,7305658333200229924999),(1589,382835107062530056),(1590,53332622925904),(1591,6778748964),(1592,1031444175731146949),(1593,572017632124526614),(1594,6913040420),(1595,125908511531156),(1596,25389360857959905070563332),(1597,9224371956932157210771),(1598,51683154124822),(1599,14832099436),(1600,1153061708312854623),(1601,9408839394920540651670),(1602,9261373532570816012438),(1603,56628405936150),(1604,69822545518633),(1605,69826371133527),(1606,936828446482432135),(1607,1076480171736342663),(1608,2576140872579134239324721144446980),(1609,1783483730447704105),(1610,53332421533776),(1611,5369094183),(1612,463918593932075033),(1613,55531041890345),(1614,14757823148216879308818),(1615,69826371084375),(1616,69826370846742),(1617,887268506998317097),(1618,90715413979161),(1619,65894242622850078675615876),(1620,314468810017979606455237853228),(1621,1783483732796809294),(1622,14905541226988338266156),(1623,1475820599486753849348),(1624,247606143699950350403966746630),(1625,1008926177124515936),(1626,274854728576339464524724011047),(1627,73752592523240603200438420),(1628,60480052051990),(1629,60480052076566),(1630,69825901010991),(1631,454892702778335252),(1632,572016533216993321),(1633,2150158270771006059676888792612868),(1634,9003042553245503996057),(1635,3800421138535264198697),(1636,32040076413534074370113612),(1637,118759403757701),(1638,38387305901389602546491445),(1639,69827176529999),(1641,28412966872728175315566596),(1642,14610298741271156154444),(1643,1067476821644869837),(1644,1031445275242340500),(1645,120960574496901),(1646,1022421581635739802),(1647,490946240956571698),(1648,47832916992025),(1649,69825498636350),(1650,59380137795601),(1651,9003074083391570354340),(1652,60480052314153),(1653,53332018872340),(1654,314468810091802612647814750252),(1655,972894629849669782),(1656,1031441426750316692),(1657,572024229798355023),(1658,1013431976714739793),(1659,1153045214564884688),(1660,2251609940427193382805235577487401),(1661,109408320004134),(1662,216195324652494865),(1663,463922444504473625),(1664,123709488275664),(1665,4685972942112170385430),(1666,60479649480721),(1667,55531847155729),(1668,6107603012),(1669,8301863588419735093301),(1670,6161784538800400310294),(1671,69825900912662),(1672,972894630118334617),(1673,3959857172),(1674,382819713698390024),(1675,32040076255883895471611920),(1676,454917444138770437),(1677,15089828488003660734473),(1678,1787946645930016772),(1679,123709823836368),(1680,56631627538511),(1681,10625756954563132465161),(1682,67077457748045),(1683,1841994790200295428),(1684,15089828503946579197956),(1685,262474119405294048980687765580),(1686,120960574849177),(1687,125908847075481),(1688,1144034166146474110),(1689,69825901322327),(1690,7859141730650706051124),(1691,1031441426616230041),(1692,1842001386330562566),(1693,1144031414682894388),(1694,2679079),(1695,1031448573777354916),(1696,59380405968901),(1697,125908376952995),(1698,40546159957511018193840255936633307289),(1699,572013783363690521),(1700,17114554581),(1701,1026937823028871192),(1702,1044953874766004359),(1703,122604070166569),(1704,64381978300462753186365464),(1705,495452589698629695),(1706,4685972942114318180374),(1707,61961359424410016878747654),(1708,855787295642820753),(1709,3099161103420054618116),(1710,1031445275242807477),(1711,1373656164356964396),(1712,9408947486809692717254),(1713,125908510662753),(1714,9076838540038265708710),(1715,67076719550524),(1716,1103503968993730758),(1717,1787956542407122948),(1718,982956429866872753465600450581),(1719,135802438254779),(1720,1112516666678935748),(1721,140204511600855),(1722,117661972725812),(1723,954843394345042007),(1724,1108009217821393103),(1725,71939609662750368669941926),(1726,972895729361297544),(1727,1148541614467727558),(1728,32945442432505760882769926),(1729,17593863946245),(1730,810732054760554512),(1731,15053020599040051101772),(1732,262471096758649569834780794900),(1733,999917878962077875),(1734,609133602681357510002217107588),(1735,127558852304982),(1736,9408843898519966613556),(1737,123709890871459),(1738,463926289976598566),(1739,9445746397715669581977),(1740,32947139726638968994431054),(1741,65289853238753650522161189),(1742,1013427026764398732),(1743,14228414551),(1744,1004422578101125283),(1745,84023517686049007905161240),(1746,50583239294995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed4423c30b0495 0x4c3cd88f10ee2 0x5e41a9801b002e 0x2d8e2a18da082f3) (w 0x33463cd84cb19dd 0x16626d0c3931761 0x15245b18c7112de 0x1d9c6d084bd0a86)) (q (w 0x6cc3268cd10616 0x1f6c26584750372 0x6c009879b1772 0xc2c677496f802e) (w 0x1da44c387b516c7 0x4c3cd84cb12de 0x5e43b580170036 0x4c00d877111e2))) (q (q (w 0x1e6a0bcc79b002e 0x261c3da84d716c6 0x5c5ba496f8f36 0x7044998c5096c7) (w 0x85c4778bf315da 0x1d9c11f81f1198e 0x25bc3e68b631a86 0x1f5400b80130036)) (q (w 0x1ed211fc4810f36 0xc045b181f118ae 0x8fc09084810592 0x1d9a4b7c79b02f2) (w 0x6c4b7830b151a 0x48416480170026 0x367c3cd8179047e 0xc2c62b417982f2)))) (q (q (q (w 0x1da44c387b512df 0x5c009801b18ee 0x6c3b58b630f36 0x2a363cd80170026) (w 0x182c1fe84ed0d21 0x143c22b83fc8d23 0x31c62b785730a12 0x14c41fe850f1361)) (q (w 0x14ee34e8c710a76 0x309c3e0808511e1 0x1e6c18381b70366 0x134460a49b18026) (w 0x309c3e080850ee2 0x4c0db81b3060e 0x26c43cd80170036 0x24ea60ac7b91363))) (q (q (w 0x3a44e0848d064a 0x24ee49d848c98e3 0x6cc0db8c7105dd 0x18cc43e42ef8f72) (w 0x5e460a42ef85de 0x1a46207869082f3 0x228260ac24b0f69 0x31c60bc85230bfa)) (q (w 0x2143b884d105dd 0x1ee461387c10a02 0x31c43b781b3036e 0x1e6c00980170036) (w 0x1404225855a85df 0x8fa546c179151a 0xe543b584b50242 0x6c54687c5010a))))) (q (q (q (q (w 0x8fe0bc80170026 0x33a43b888f11829 0x8fc217851f0852 0x5c00d82ef02f2) (w 0x2b52177c79b0026 0x7c467485a90852 0x348447845fd8bfa 0x237c61685c30ed2)) (q (w 0x1f240bc85fd0f6a 0x6c009879b05de 0x1a442b948df802e 0x1dc432a85370ade) (w 0x1a7429d87c1010a 0x93426c88df0ede 0x1f240bc84210b3a 0x6c009879b05de))) (q (q (w 0x17f40bc42ef802e 0x1e6c177830b0ece 0x17f600b801b0026 0x13444f2823f0f91) (w 0xe4c1ca84290ee2 0xc0409085fd0ede 0x7c418387870592 0x1e6c177830b0ece)) (q (w 0x5e400d80170026 0x8fc2f985ac847f 0xc2c3b381f102f2 0x5c00d879b05de) (w 0x14dc6cb41798026 0x357c15b423f8d3a 0x187430b82ef8506 0x169a2fec5db064e)))) (q (q (q (w 0x34b2348c5a916a2 0x1dac506837509ee 0x1d9c64d81c30f7a 0x91c0bc87d10072) (w 0x5c00982530f36 0x363a46fc5db0036 0x6cc2de8c091b3e 0x166c46f8786951b)) (q (w 0x1da407481b3064a 0x5e43e8879b151a 0x237e00b80130036 0x1f0456ac5010a55) (w 0x234c3dc8307184e 0x1d9c546876911be 0x1e6c0bc87d10072 0x94c0d981b7048e))) (q (q (w 0x3a400b801b0026 0x1dac3288bd091bf 0x6dc00d80a5010a 0x2d460d980170026) (w 0x2d443da830515b5 0x15fc46f80e90366 0x33542584adb8f72 0x1ca43e289dd182b)) (q (w 0x127c1bd84c90e5a 0x13dc28183750c4a 0x1f54506858d0b12 0x5c00d80130ed6) (w 0x1ca40948c1493bb 0x2b64264837b0f8a 0x19ec6cd86210a06 0x277416e8937136e)))))) (q (q (q (q (q (w 0x3d407880eb0ed6 0x4c3ea85db15b6 0x237c07480170036 0x2b6e27d8b3093bb) (w 0x119c42485dd07d2 0x17b41ff84190ebe 0x1f143bb85990bb2 0x31dc604864d070a)) (q (w 0x3d407880eb0ed6 0x5c009801b048e 0x3a43ea81b90366 0x6dc3278bd08bbb) (w 0x17743dc88498366 0x3a446f89dd0f9a 0xdd43d086728bbb 0x140424684910c42))) (q (q (w 0x237e0dc81b30f43 0x237c3b5811b1091 0x5c00d80130c9e 0x19bc17048498bba) (w 0x32643e248df8c46 0x16642f684190356 0x34fc1c287770ece 0x6cc1238c090c9a)) (q (w 0x4c42487870372 0xfda4eec0170036 0x1ca43b3855b1926 0x28041be85c30896) (w 0x11ac1ba802f0b2a 0x6cc354848d0922 0x176450c83270faa 0x1f0428089350bc2)))) (q (q (q (w 0x1f34424878713ba 0x5c00d80130bba 0x277654687d09093 0x21263e6884902f2) (w 0x1f04598c5011269 0x1e043dc8307184e 0x5e43e880390ece 0x6dc00d82470f36)) (q (w 0x94c0d980170026 0x1dac08d8b5084a7 0x6c00980a5010a 0x1d9c3c087b9002e) (w 0x21242ed82530afe 0x5c00d80130bba 0x2f4635a870496a3 0x200c2bc81c7064e))) (q (q (w 0x17043c387771146 0x1ae4114822d060a 0x6cc00f80730586 0x21242ee87d5036a) (w 0x82c00b801b0026 0x53235cc06516a2 0x48c00386b90342 0x177442485db04a6)) (q (w 0x176c1298123029e 0x1f42003c5dd1092 0x12411689f30b82 0x7c65782c3008e) (w 0x5340a781a100ca 0x6cc00b80130036 0x294a4f9c20b036a 0x281c2af861709f6))))) (q (q (q (q (w 0x1ac435c845308a2 0x27cc3ea80450292 0x176c1298b51000e 0x2f4235cc5dd1092) (w 0x2d1c4518579038e 0xc142e087870eee 0x49c114822d0d5a 0x68400f808f0586)) (q (w 0x6cc4f986b902a6 0x176c12987d5036a 0x6c00985dd1092 0x1e0038b51002e) (w 0xc143c382c91359 0x7c04782c30452 0x1c6a081530342 0x21242ed825316a2))) (q (q (w 0x5c009801b0bba 0x192a003c1b50366 0x98462142298c82 0xe946b0860c84a7) (w 0x18b46bc824d13c2 0x35cc3ed45dd8c66 0x176c4b289110cb2 0x1f6a325c0070f92)) (q (w 0xe9434e87771762 0x14e425e89b30726 0x48400f84cd08c6 0x1f240a9814d00de) (w 0x5c00d8013000e 0x21261d289fe8d73 0x3a449d84f71a3d 0x24ee0d981b705e2)))) (q (q (q (w 0x26dc42c865b0fb5 0x193c6bc87691b26 0x118c49d862d0c66 0x5c00d8013099a) (w 0x1f0400387c9066a 0x133434e87169277 0x196c27b87178fb6 0x1f242ed89b70cf6)) (q (w 0x23bc4ee49b3800e 0xc143b3806f056a 0x26cc3e6864f1382 0xb6c19a893b003e) (w 0x24ee00b801b0026 0x278615889330e69 0x5241308cf91971 0x2bb44f088ef042a))) (q (q (w 0x277416d87d503e2 0x15fc18287670d72 0x6cc0db82f101d2 0x24ec192864f1382) (w 0x5c00d801305b6 0x27542ee87d093bb 0x333c381875b0a52 0x19bc27e8d730fb6)) (q (w 0xba431780e9126a 0xb6c3ea81b31382 0x1ecc2ed83250952 0x5c00d80130ed2) (w 0x21322eec0070f92 0x69c294880904a6 0x333c38186db0eb6 0x1c5c129c0070faa))))))) (q (q (q (q (q (q (w 0x1ecc25480070f92 0x13f433784f70d72 0x1a9a35cc5db126a 0x333c1298cab12b2) (w 0x35cc33784fd0fb6 0x3b4178862f0c96 0x1d9c35c80e901e6 0x6dc3d985dd060a)) (q (w 0x1c3e487d50366 0x1da42ed83250952 0x277400b80130036 0x23320dbc7c11276) (w 0x1c3e481b70a22 0xdfc11441b79362 0x134c24f84a11776 0x94e3ab85068453))) (q (q (w 0x194408d85110451 0x6dc3e280850ed6 0x1f2400b80130036 0x134c2504229800e) (w 0x46c28882290c76 0x1f14042876b0ca2 0x4c00387c9036e 0x339a0dbc0170036)) (q (w 0x19d43e685d90c9a 0x196c0dc81b3136e 0x4c042876b0fb6 0xff2114c0170036) (w 0x127c20b885b17da 0x61c3cd817109aa 0x1c040748d6d0316 0x1f541238c891436)))) (q (q (q (w 0x22c42d44178a22 0x1354633818b093e 0x1444123830b16c6 0x5c00d80130ed6) (w 0x32a434284028117 0x30cc19f80f1185e 0x1ed4045877919c2 0x1f6c32d87d5082e)) (q (w 0xca419280850ed6 0x6dc3c38229064e 0x1f24009801b002e 0x33d430d408b800e) (w 0x100c28c8ca90776 0x144404585f113aa 0x1dac1148329064e 0x1f543ed865b010a))) (q (q (w 0x6dc3c380070f92 0x22e00b801b0026 0x1f24114c4d30a75 0x2fea045c08b000e) (w 0x22c6cf42478d3a 0x1d9c64d87688117 0x6e40da8d65151a 0x1dc432a81b70f0e)) (q (w 0x5c00d80130116 0x1a5c5b0860a836b 0x1a7429b824d0696 0x22c3b880070f92) (w 0x6d400b801b0026 0x1c3e482290f82 0x8a623a8b72836b 0x335c60883b50b31))))) (q (q (q (q (w 0x308431983ab07fa 0x6cc4788b73097a 0x1dc432b84cf0372 0x14e400b801b0026) (w 0x6c00980170ee2 0x9366678ccc8373 0x176c4d983ab92ca 0x8a43e081b90ed2)) (q (w 0x5e43e886570cb6 0x1c3e487d50f36 0x22c3b881b70f0e 0x6c00981b50fb6) (w 0x176c1d54179802e 0x4c0db87870faa 0x1f6c32d80170036 0x19c412641b9836a))) (q (q (w 0x6dc3c387d50453 0x196c00b801b0026 0x53a126c1b50fb6 0x21a40938301008e) (w 0x1234248846d005e 0x3d419381b9049a 0xb243ea885f125e 0x1e1c3ed865b12fa)) (q (w 0x6c00981b5036e 0x11d43b141b7802e 0x4c04587710a22 0x1c3e480170036) (w 0x17c453b87d08373 0x6e43b485db0c2e 0x1dac68084490a72 0x5e400387c9036e)))) (q (q (q (w 0x4c04587710fb6 0x1e0da80170036 0x176400489b90ce9 0x7a42dd87768027) (w 0x328418185ef0be2 0xdbc1b984c50242 0x238a00bc00706e2 0x1dda045c4cf0272)) (q (w 0x5e00b8bf50cae 0x35fa0bccd7f1965 0x6d6003837106de 0x19ca0dbc4c90ed5) (w 0x118c06c41b98bc2 0xf14423876681b3 0xdbc26086570eee 0x134409c800706e2))) (q (q (w 0xdbc09c89810a32 0x1894245424d800e 0x310c39b84090d22 0x185c30d825f0e0a) (w 0xeae2f8833f067a 0x1e1c12b83351add 0x362446080f504b2 0x2a41d5844f0aae)) (q (w 0x1d94503801f033e 0x146419d80070952 0x148c28e87770972 0xcf419f84c90ed6) (w 0xff612687790cae 0x185c30d825f1181 0x1dac1fe855309fe 0x1d9428e85230992)))))) (q (q (q (q (q (w 0x1ddc2f8833f067a 0x3cc35643fd8cae 0x1334659441781da 0xfb41fc83f307fa) (w 0xbcc3c343fd800e 0x10a45c044b981ea 0x11243b4861708fe 0xdb41ec83d50b86)) (q (w 0x14ee2f8800706de 0x3a425184b90ed5 0x1d9c29d8065029e 0x1c1b8836d1a1e) (w 0x1c1b784bd0242 0x189c4cb44b98a32 0x1cdc2e186910ece 0x2bcc38287070b22))) (q (q (w 0x19cc4b285d90bc6 0x12e41f184e309ba 0x1a0c1fe84bd0242 0xdb43b283730a32) (w 0xfe41f984a906de 0xcf4316800707da 0x17c41268779067e 0x1dda1fec6570eee)) (q (w 0xff61fe865713aa 0x16dc2d8829d0c19 0xac46b68c928973 0x1e1c0e18853042a) (w 0xcf44ff8cb3014a 0xfe43b281ff0ece 0x1de4254837107da 0x12e42de8769049a)))) (q (q (q (w 0xdbc1f9867d07fa 0x7fe0f48373000e 0xff425c85c10409 0x1c1b783f30cfa) (w 0x32a0ffc1ff06e6 0x12e229dc3cf07a2 0x19f41fe85b18b82 0xdcc003836f07e6)) (q (w 0xc344a6880e8bbb 0x30e419d85dd0ece 0x1da416d81ff0b76 0x19f41fe84b90b7a) (w 0xdcc003836f07e6 0x1d9a0ffc24d0592 0x1e1c25480a50b82 0x19f425c85bd03fe))) (q (q (w 0x1de41fe837306de 0x7fe00383f3049a 0xdc40ff88491965 0x1c1f683f907e6) (w 0x12ec28c88a083ff 0xdc41b785dd899a 0x1ddc2f883fd000e 0x97c621460b83fe)) (q (w 0x186c26e840b0a46 0x17c4503891f0c2e 0x264c00f84530342 0x9343bc8765060a) (w 0x182c65981ff0eee 0x1c1fc83ed07e6 0x4846a784c4849b 0xff41b8836f1a1e))))) (q (q (q (q (w 0x1ddc1268767000e 0x19f434f424d83fe 0x2592126c24d0c16 0x33cc676425f8cb6) (w 0x196c4be88a10806 0x9343c385f10eca 0x1a42126c1ff0eee 0x32ca305c73f0e66)) (q (w 0xdc41b7824d0bba 0x1c1f683f907e6 0x7fc3bb85f107fa 0x213428c801683ff) (w 0x152c3b7401783fe 0x132425d41ff802e 0x1c1b8836f03fe 0x93600b876f0caa))) (q (q (w 0x25642808a731709 0x3b43c3821f0ece 0x9343b58a611096 0x5446c1814d00ca) (w 0x7fc26281210eca 0x1954003837106de 0x87e2bf80170ede 0x6340b78a050a75)) (q (w 0x193c19a8901030e 0x3184476418d800e 0xb24126c85f10ee 0x11b40348a3c87fb) (w 0x12443b385e100da 0x170c49a814f091a 0x193c0c6890101d2 0x140428b83fd0f0e)))) (q (q (q (w 0xdb43b283730902 0x15442bf81210976 0xfb41fc81a1003e 0xdbc0ff84c5043e) (w 0x1dbc32a800706e2 0x7fc25d81b7002e 0x1954003837106de 0x31220c6c0170ede)) (q (w 0xfcc254818d11e2 0x7fc26283ed07f2 0x1954003837106de 0xfb40bc80170ede) (w 0xdc41b783f907e6 0x5e600b876f000e 0x63600b81b50edd 0xba405283050ecd))) (q (q (w 0xb7407483250f0e 0x2ab449a867b0376 0x176c264876b0a02 0x12a43bc818d1966) (w 0x12ec1f683f907e6 0x1c1b8836f03fe 0x1da400b876f0caa 0x7fc25d84d102f2)) (q (w 0x1954003837106de 0x60a00bc0170ede 0x2dd45e141798132 0x3a44df418d8ed6) (w 0x176c0e18781141a 0x2143b5818d0ed2 0x5c586837106da 0x1c1fc83ed07e6)))))))) (q (q (q (q (q (q (q (w 0x1dac2888762831b 0x5c5868371010a 0x1c1fc83ed07e6 0x3a4269829e836b) (w 0xdb464d87810ed6 0x1c0da87690bb6 0x1dac26b818c836b 0xfcc00b8b0d010a)) (q (w 0x63600383f907da 0x193407488530ed1 0xdc41b6849d093e 0x5c58680850ed6) (w 0x1c1fc83ed07e6 0x16f464c8776836f 0x126c4298af31202 0x2143b5837301d2))) (q (q (w 0x6343bc81b706da 0xfb41f98017161a 0x28320ffc00707f2 0x2f0c3b485db0386) (w 0xdc40db84f703fe 0x5c58680850ed6 0x1c1fc83ed07e6 0x1c040f68776836f)) (q (w 0xa2c48086a70b7a 0x188457980f101d6 0x283463082e30c3e 0x13dc24a8bcf0ce6) (w 0x1dac1b6876506e6 0x6dc0c68779010a 0xfcc00b8b0d168e 0x7fe00383f907da)))) (q (q (q (w 0x3ac312828b1535 0x214c5068589080e 0x7fc3af87691376 0x2c34042876b06e2) (w 0xfe40c68779002e 0x7fe00383ed07e6 0x9b450380cd003d 0xf3c1e885ed0012)) (q (w 0x1d7c47d859909ee 0x6ec0e18af30c9a 0x32cc1b8836d06e6 0x2c34042876b036a) (w 0xfe41f683f3002e 0x6dc0c68779000e 0xf3c1e880cc843f 0x24040f1827104ce))) (q (q (w 0x176c579864d0b32 0x20240ff801f0bb2 0xb6c1b68373043e 0x2c34042876b0416) (w 0x6dc0c68779002e 0x1c1f683f307f2 0x26413380cc83ff 0x33210fcc450b32)) (q (w 0x87c2f6800904da 0x2bcc48083cf07a2 0x125c5268853003e 0x6dc0ff80e90932) (w 0x2143b5818d0ef2 0xdcc10581b51966 0x5c586837106da 0x1c1f683f307f2))))) (q (q (q (q (w 0x170c480418d85b6 0x6de1b9864d036b 0x11940d0894307ad 0x1f1c17741ff803e) (w 0xf5c22486170c3a 0x1d940ff80b1011e 0x32cc3b3836f06da 0xfb41f985db168e)) (q (w 0x32ba0ffc00707f2 0x54c0a68ae1024a 0x2924401421f8af2 0x1a7c33e8ce10d6a) (w 0x33404c87d706ce 0x1d9415d82c31272 0x1ddc56281c70af2 0x6343b381ff0b82))) (q (q (w 0xfcc00b8b0d0bb6 0x7fe00383f907da 0xacc145c51f1181 0x18742af84fb055a) (w 0x6842298a0708a2 0x140c27d828a8577 0x18742b0855f0506 0x3ac10f428b8c2e)) (q (w 0x2b842c58b4d195e 0x215c3bb8579159e 0xdbc1b68449089e 0x2d1c15d801f011e) (w 0x1d9400b8b0d0bb6 0x1c1f683f307f2 0xa2a10fc18d0ece 0x1d9410f861d0f8e)))) (q (q (q (w 0x5c58685db168e 0x1c1fc83ed07e6 0xca40e38720843f 0x17f416f428b92fa) (w 0x28342c485590c4e 0x12c2177c28b0bb6 0x188446f8555028a 0xf462ed89b70cf6)) (q (w 0xb740ffc44903fd 0xa2c17783d10bfa 0xaec00f808f043e 0x32cc3bc85db168e) (w 0x2c343b284d309ae 0xfb41f983f9002e 0x12040c68767000e 0x17f404781fe85df))) (q (q (w 0x1d9465982bb003e 0x176c5a3818d0ece 0xfcc00b8b0d0516 0x7fe00383f907da) (w 0x2dc07c89ed0eed 0x1c1b7836d0892 0x17c42d88776816f 0x26943b780b70c2e)) (q (w 0x36400f83f306e6 0x21b4003836d06de 0x176c0c6876703fe 0xfb41f98017161a) (w 0x26da05bc00707f2 0x2de07480b71262 0x18bc05b8d2d1891 0xbbc24e849f0c5a)))))) (q (q (q (q (q (w 0xdc41b681b70ed2 0x1c1f683f307f2 0x312205bc18d0ece 0x19ec16e81ff12de) (w 0x1da42ed8511141a 0xfcc1fc864d0936 0x6343b3800707da 0xf4206cc0b709ee)) (q (w 0x2c34659821f03fe 0xfe41f683f3002e 0x23c23241b7800e 0x1da20ffc3d307b2) (w 0x43c3bc85c3036e 0xfcc1b7836d03fe 0x6343b3800707da 0x128c28880e90902))) (q (q (w 0x36405b837106da 0x6d457940b7800e 0xdcc06c80b705de 0xfb41f983f906da) (w 0x2de0c68767000e 0x5c05b8d771619 0x1c1f983ed07f2 0x194427b8af8816f)) (q (w 0x185c5ff86e481b3 0x4ac22481cb05fe 0x187c54c83d7005e 0x25945e7831504c2) (w 0x1da42ed8a0d0cf6 0x1944105836f1202 0x364503801f011e 0x1de42698cb306e2)))) (q (q (q (w 0x1d94042876b09ae 0xdcc1b680b70f0e 0xfcc1fc8017161a 0x1aaa00fc00707da) (w 0xfc40e586e50d6a 0x15e433d865f005e 0x176c5068965159e 0x170c2e087690eee)) (q (w 0x82c1b880d9003e 0x2c341b680850ed6 0xfe41f683f3002e 0x2dc3c38765000e) (w 0x63608d84a2803f 0x2143b58651003e 0x5c586837106da 0x1c1f683f307f2))) (q (q (w 0x1b5200fc0b70f0e 0x146c1678bcf0bea 0x31041ca83011972 0x32cc3bc858f0256) (w 0x7c40c684d309ae 0xdcc48085bd0eee 0x2143b5801f0ece 0x5c58680b70f0e)) (q (w 0xdb41f983ed06e2 0x278a0dac00707f2 0x1da42ed811b0256 0x1d9c2698cb3036a) (w 0x1dac26b8779003e 0x2c3405b8787010a 0xdb41f983ed002e 0x1dac0c6800707f2))))) (q (q (q (q (w 0x2c341b8836d010a 0xfb41f983f9002e 0x7e05b8787000e 0x7c04280d90ed5) (w 0x5c586837106da 0x1c1f683f307f2 0x35da00fc0b70f0e 0x5c586801f0ca2)) (q (w 0x1c1fc83ed07e6 0x12ba00bc0b70f0e 0xa7a00fc46f0f2a 0xa0c3b040b789aa) (w 0x19b430b861d1572 0x63629a8be081b3 0x12ca0dac52f17c1 0x117c1eb41b78c42))) (q (q (w 0x6a60d489008397 0xcc1eb41ff87a6 0x1644139841103c6 0x17dc450421f9202) (w 0x4545c6428387ee 0xaee07586a4853f 0xbbe5208ce1154d 0x203a18ac0791919)) (q (w 0x140c2b0437392da 0xff601f8bf687a3 0x12565e183851789 0x26da24bc8ed10ed) (w 0x1ca41bd44998c46 0x4f409f876e8937 0x162e08d88008a77 0x207c63b81bb0f9e)))) (q (q (q (w 0x17765478b388b63 0x17f628a850d0029 0xff428785090029 0xff628883fc8c97) (w 0x6ec44f88dd1085 0x14ec1ba883d08ea 0x207c2d884c9007e 0x14ee3288b3c807f)) (q (w 0x127c341c4f718dd 0x6ec341849c8d73 0x3a44c6468388ea 0x194440085db0d72) (w 0x20f401f81bb0d06 0x207c264881f0b62 0x34ec1948902807f 0xbfc18088c70376))) (q (q (w 0x37c07281828b63 0x46c15c86468d07 0x207c182865106c2 0xcd40e887db0fae) (w 0x14ee23c853a83a3 0xc0448182851255 0x74440082c919c2 0x20ac09581bb108a)) (q (w 0xc9c1ab41d1807e 0x2dac07580f10c8f 0xb2418088a31206 0x6ec42288010d73) (w 0xf5a36dc7ef0256 0x1a0238bc3a900f2 0x3004390c69f066a 0xcd40c5869904e2))))))) (q (q (q (q (q (q (w 0x176c0ee883c8eaf 0x13dc28887610e42 0xac416d88450eae 0x86c07482a71556) (w 0x1b6c3f7812b15fa 0x7c461547218376 0x27f410a883508ce 0x5941538c010ebe)) (q (w 0x62c0c387570d32 0x1fbc03681bb0256 0x1d5e19a811b0296 0x16440f885bd1085) (w 0x28141c28cdd042a 0x1a64004817d054e 0x264c06380cb12d6 0x34c451c869f0156))) (q (q (w 0x1d5c28685110a2a 0x1e5c32887db066a 0x6ec36d87ef1012 0x11523abc72100ca) (w 0x186430d85e119aa 0x1ccc3b9874b0c02 0x84421482510e6e 0x2fcc14284b303e2)) (q (w 0x2a9c1778b5f08e2 0x53403680690256 0xb6c40487210eae 0x4ac0e887ef0db6) (w 0x20ac40f81bb108a 0x1f43b741d1807e 0x115601d872684a3 0x240a36dc8ed05fd)))) (q (q (q (w 0x211409082c90b62 0x16c662d88010376 0x2144481832502ad 0x1dbc0dd87db02da) (w 0x16c4162815900f6 0xc2c62d8801021e 0x1ee0e887b1103e 0x78c428816d04a1)) (q (w 0xc1c5e0425185b6 0x1ec45db82511002 0x94640f807b03a2 0x2fcc52081eb1491) (w 0xb7c5b58a7b0d86 0xc1c40088a30592 0x944010803302b2 0x7443d881bb108a))) (q (q (w 0xfc415807b0fde 0x1ec4087881e8067 0x2dac36d403f83a2 0x211409082c91206) (w 0x94603d87ef0376 0xcd4162c69f06c9 0xc1c3ed81db0fae 0x944400885d0f62)) (q (w 0xfc01981d10f62 0x200419a8d108067 0x1ec4019881f09aa 0x9bc6ce403f83a2) (w 0xff416d897b03c6 0xcc01f810f09aa 0x207c0e887b100f6 0x83c60f815a8067))))) (q (q (q (q (w 0x14bc610403f80ca 0x74630f8be280f7 0x31a205bc10f016d 0x28c47c84f30522) (w 0x9be2888a5c84a3 0x13021fecb1d0e09 0xe7c00a44f3826a 0x103c45245b19442)) (q (w 0x12d2390c4e9086a 0x1d2e0958c41138e 0x22921c5c38b17bd 0x56a230c46108b6) (w 0x1741d947578216 0x2c7c33089988767 0x198639887330e06 0x182e5308b4f0c15))) (q (q (w 0x2d0409f813d1b19 0x1dae26987f28ec3 0x32e425585a31741 0x1dbe16783568957) (w 0x33f21a4c34906d5 0xcfc39a436b856a 0x19843484773867a 0x1a460b888a48cc3)) (q (w 0x1fda3bbc9650ff1 0xb5c073479b847e 0x129608384a48f83 0x21ea24ec5150939) (w 0x2143f947c79b22 0x133c26a8d748f93 0xf261e4849e8f9f 0x229236bc4570dad)))) (q (q (q (w 0x1c8a3e8c457133e 0x67c3178641110a 0x2004329834b0d36 0x2234087855b0a42) (w 0x1e142b081a10f3e 0x10e422b84590fee 0x13dc22488a5086e 0x29dc3fa8481081e)) (q (w 0x1fe23eac50d0e42 0xc342ec85db1082 0x17bc06183610c2e 0x22d434d819d1272) (w 0x30e22487b90696 0x12e432d857d0eed 0x4fc00b80c31002 0x13bc27684f7027a))) (q (q (w 0x12ec1e784d1098a 0x195c39083a509d6 0x1f4428b83f508ca 0x1f543f980850fea) (w 0xd5c18040c3881e 0x1fe21e7c62908da 0x24442ec85910bb6 0x3084400862d0c72)) (q (w 0x13ac09c84d10f8e 0x1ee42d883b5077a 0x252c207872109ee 0xeaa232c72109a2) (w 0x1a6a1d5cbf50a46 0x19541a5836386c6 0x12e41d588008973 0x13b4277850d0fe6)))))) (q (q (q (q (q (w 0x1e1422c88a509b6 0x11243fe855b140e 0x12a4207872109ee 0x30c3fd84650f3e) (w 0xeac36b87f68757 0x21bc43243ab881e 0x14c50280c488cb 0x50c0d081410f0a)) (q (w 0x2c6c33b44eb8f72 0xc0c1808bf30c46 0x26d2276c6cd03e2 0x1c8c01084ed09ae) (w 0x1fd43a384eb0f3e 0x5bc0be81210fee 0xd2c0cf819d01ca 0x1fdc45285610872))) (q (q (w 0x13dc22485110a1a 0x2143f9840f0e42 0x1fec33e83ab0fea 0x14443fb40c38186) (w 0x1fcc0618801175a 0x11241d587f5010a 0x10cc23240c389ee 0x23543cf417d886e)) (q (w 0x11962bc8a988757 0x2d4a275cd490fe5 0x152445244ed9582 0x4f43c346d78a86) (w 0x17bc56f88068e43 0x25604a848a8f8f 0x15f42de829d0b6d 0x18243068657074a)))) (q (q (q (w 0x182603e83d4853b 0x182a306c08716f5 0x1b5c25e460b94ae 0x40c3c347d58272) (w 0x12f445987208fb7 0x19cc16588a0901f 0x196c426887f0622 0x211e0408a748597)) (q (w 0x92a424cd350fe5 0x212404287f50276 0x30c2b7424b8616 0x3cc02d484b8ae6) (w 0x4fc1a58a5e80b7 0x21460d087850a96 0x19341c284790949 0x1b5c1bf849c894b))) (q (q (w 0xe9c26084bd0c5a 0x127609f84750992 0x13cc3ea862d17b1 0x1fe42bc85ab0726) (w 0x1fec0d6810303e2 0x21c3e587dd0f0e 0x132c23a849d0122 0x1a7442544c18272)) (q (w 0x7ca3eac53709e7 0x189c3c382fd00ba 0x56c2d581130206 0x212e1c9888b03e2) (w 0x120442bc8d502b5 0x130626581390982 0x1b5a265c1191879 0x143c452485d8a2a))))) (q (q (q (q (w 0x1c8609f872090cb 0x1b5a2c6c2610b19 0x277a36bc85d117a 0x1c842d884bf09de) (w 0x12741c38787101e 0x203e36b84750f72 0x18b425f83870e41 0x1b5c23a880f0942)) (q (w 0xc0c1678cb4901f 0x147462188af05fe 0x179416585230596 0x21fc488812104ca) (w 0x193427b84bf0ff2 0x203c251849f0c5a 0x1b5c23a87fd0fee 0x3941fc44a38a22))) (q (q (w 0x11d42d8838709ea 0x35a425f8be107f3 0x128424f862d0c5e 0x1b5c23a87b90946) (w 0x127c1c687208947 0x2f6436b862d097e 0x128c28a84750946 0xe3424e84ca871b)) (q (w 0x128e286893e871b 0x1a4236bc50d1245 0x1a460cf819b0156 0x62c0c880c30191) (w 0x281404c83370306 0x1ee434883430fae 0x203e05180c88323 0xaf450289391259)))) (q (q (q (w 0xe36264838c90bb 0x22d43fc85ef167d 0x1f74317864d0d36 0x31401a808115c6) (w 0x24e40b680a90f0e 0xd2c2a5818b030a 0xe3440087b90caa 0x131c3ea40358996)) (q (w 0xd2434c38d1002 0x200442887b910ba 0x1e7c43487f7071a 0x1c840c840358982) (w 0x152c01a809b012e 0x21a43fb88510996 0xe3440084c10f3e 0x21a43fb81a10f0a))) (q (q (w 0xa8201ac4c10f3e 0xdfc1fc41918cca 0x132c250849f0c5e 0x1324549849d0976) (w 0x200432a84750f72 0xe34400854b071a 0x142443242a189ee 0xaee07882ba87f3)) (q (w 0xc7618e82691835 0x259c07880251145 0x132e22f8314893b 0x219650283431561) (w 0xdb2437c02706f5 0x5a1b6c59712c6 0xdb6327836d03c2 0x17a632781dd0bd1))))))))) (q (q (q (q (q (q (q (q (w 0x21ee0828117002d 0x222e3d180850f49 0x1f8445ac0850fc5 0x11ac27e877a919b) (w 0x40c08983f28ef7 0x142428780ac8207 0x238e0848d5087e7 0x68a12ac4d704a9)) (q (w 0x19cc33b81a38622 0x310425882850c42 0x2582476c12b189a 0x572024c049008e) (w 0x1fe247cc39d1a7a 0xc1c1b049239532 0xbb416a80169257 0x24b6174864f03c2))) (q (q (w 0xc0c6c1805105dd 0x24c6095821d10da 0x24ee17f815d0601 0x1a6a02dc05b0921) (w 0x24fe32c861f1392 0x250e426828d1141 0x230a4a5c16f0339 0x45447148c38ca2)) (q (w 0x2186328886091c7 0x2ef24b0c64d1989 0x193c1c849678b86 0x25ae2698c5c8723) (w 0x5f20dac47b0369 0x11dc251417d8a8e 0x25b62a68c828947 0x1f423b0c6570ec1)))) (q (q (q (w 0x17240d147d188ba 0x23e602888f88347 0x2f9a17cc00705f1 0x19346a2496f81d6) (w 0x10e621c8c4a9303 0x22f206cca8b01b1 0x298c540498d820e 0x16ca4cbc48b091a)) (q (w 0x194c31f89170522 0x26ce00a80169363 0x18aa4dac17102da 0x240a4dfcadd1626) (w 0x27061948acb04c6 0x1d5436a85071221 0x332448847558dfe 0x197426e8676938f))) (q (q (w 0x277604288169393 0x156a4efcab30429 0x2c024f0c8a10c1e 0x16f444e49e38626) (w 0x166a44ec6570afa 0x26c26541118222 0x24e404c818893e7 0x30124fec3470fae)) (q (w 0x3cc0a749ff820e 0x2e944484a2180da 0x2076214881c9473 0x2282529c4070371) (w 0x28ba52ec427084a 0x19cc4f182650bc2 0xa342d64a2f8cee 0x15145ce4a5f850a))))) (q (q (q (q (w 0x12b625684b294eb 0x61a540c605122d 0x21c3ab4a8d936a 0x2a3e2888bb28eaf) (w 0x16c2433c1f110cd 0x142c27a4ab197e2 0x14243b144f582e2 0x1694639450988ee)) (q (w 0x4e42688b349567 0x121a560c54b1573 0x72a243c12b0a42 0x5c41b141cb8702) (w 0x11402443638cca 0x150c2ee84c48093 0x87a56ec47b0cae 0x19342be8c09070a))) (q (q (w 0xe040fe8590843f 0x9462a6825083fb 0x2b8609d84d11849 0xfa462186cf0261) (w 0x1b3e314846b08da 0x2b8e0a68d1b02a5 0x146c1f48a2b07a1 0x215a1e8c74d0a3e)) (q (w 0x1fcc27b8cdb0e46 0x58a3a6c7dd0122 0xfc45654857821e 0x13ec16545e78bce) (w 0x14844a14af98a42 0x2a4c4ad8c769287 0x252c5028b1892b7 0x229434880ab0e42)))) (q (q (q (w 0x14343c2854b0696 0xd40d080c30a2a 0x2004260879f0f72 0x24fc3bb4035871a) (w 0x1e7c150834b12b6 0x132425d83930982 0xe34400865508ea 0x20042a58a770ff6)) (q (w 0x186a01ac035071a 0x1f0a18cc55b0632 0x1d4466e84b90b7a 0x199c34a835d02de) (w 0x164435435d8caa 0x35bc0ce819b12e6 0x20040b7832f0696 0x6842af85190a42))) (q (q (w 0x1663fa878508a6 0x16f42be864d0f85 0x2da430c87f90bb2 0x287c2d944b9854e) (w 0x1a462de857d1812 0x1ac436380fd019d 0x2b6c57a861d1456 0x1fe2067c7fd0bb6)) (q (w 0x14645af80cf0d22 0x199c1a286530d36 0x2146ba82490f72 0x27a435840fd8fea) (w 0x15645158b2b15c6 0x1b541658b5f0c3a 0x17e42fb8af90a42 0x12e42f780fd1002)))))) (q (q (q (q (q (w 0x16416187dd1aea 0xa9c3fa87fd061e 0x27a455340598f3e 0x2145268129024a) (w 0x28143ee8785124e 0x1ee43cf80591176 0x248a02cc2a70fea 0x34b466c862506ea)) (q (w 0x13dc27d88d51a56 0x3f6225844f0ffa 0x19cc310865d1a55 0x1874227844b01fa) (w 0x258207ec0850ffa 0x30c22f88a508ee 0xe1404683d508b2 0x92627987f68253))) (q (q (w 0x74425cc6ff1411 0x259433d81c50cba 0x347a279c5db141a 0x13dc28087f70fa2) (w 0x1872348c4811aea 0xaac37f8b69084e 0x197c19587350e1a 0x28344b2867b037e)) (q (w 0x1ff43d989470d22 0x2da2348c7fb0bb6 0x1ca43558c930bf6 0x197c0e8837b0e4a) (w 0x259433d81bf038a 0x7461ef85db141a 0x7141098aa702a5 0x2b8c396886e8bf7)))) (q (q (q (w 0x1b1e5958a9b169a 0x18942fd83f7095d 0x2adc36385871376 0x74415087f51656) (w 0x176c3fe83df0b8e 0x17ec30e41d18fe6 0x7c35883e90fb2 0x1a442ed87fd156e)) (q (w 0x187200fcb2b038a 0x1e5410987030fb2 0x1cc40928b5f02a2 0x2cac00f839d1746) (w 0x1a440e885db0ffa 0x14dc3fb401f838a 0xe3453b80351002 0x2d7c3ca88ca8427))) (q (q (w 0x26ec56886c7156e 0x744595801f141a 0x84c3fa85db0ffa 0x7e3fd86910fe6) (w 0x74601a88690fed 0x1ff439a83111899 0x12ba109c1d10fea 0x26dc46086210b8e)) (q (w 0x140c2aa82131316 0x1ff415582b1120a 0x7443fa85db15b6 0x84e34887f3003e) (w 0x1874067855716bd 0x7443fa85db0426 0x7e34887f3003e 0x13cc66484df1725))))) (q (q (q (q (w 0x2da430e87d9084e 0x1fd400f85db0ffa 0x33e34887f303a2 0x26920e8c30d1329) (w 0x74419289b70cb2 0x7463dc86530d3a 0x84e5508a870e69 0xac43c281d11002)) (q (w 0x1ff406782b50556 0x7c3fb87fb0416 0x118c13740cf8f3e 0x1e1428c87f70fe6) (w 0x7c34881d1856a 0x13ca150c0cf0f3e 0x18741fb87d91992 0x7c06787950542))) (q (q (w 0x176c3fe879f0d22 0x15b463f8800803f 0x33e3fb84d50492 0x1464067855309e5) (w 0x112400f85db0ffa 0x21427940cf8fb2 0xdd44dd42a18fb2 0x2a1c39a80b7037e)) (q (w 0x21644008aa104ee 0x1fdc26a82a109ee 0x109c22480cf01fa 0x2146ba8b690c3a) (w 0x7c2ed87fd0952 0x1fdc3e78984816f 0x13043f984f70a02 0x33e00f80b70fea)))) (q (q (q (w 0x114c3598d851399 0x20041d284d10f36 0x1fec2ed80cf04be 0x2dc3fa84c10fe6) (w 0x176c30e8449003e 0x324c3df8300816f 0x2f3c0e2820d0cbe 0x176c3fe8a0d12ca)) (q (w 0x1fcc26087f5016e 0x366a067c01f0d22 0x19bc2c38589111a 0x23542ed87f30c3e) (w 0x9de00f8691019e 0xbf430281e91389 0x2a1a150c7b9068a 0x95c15088010a42))) (q (q (w 0xc3c18883130132 0x26dc19287350316 0x1ff43dc88d504ee 0xac415582a70ff6) (w 0x1fd405b82b50f0a 0x7c34887f30982 0x118213bc0cf09ee 0xa8642c88930a62)) (q (w 0xa8440081d10425 0x13dc13b87f709aa 0x1e1434887f3019e 0x2dc15a82ab0562) (w 0xa8205bc7fd003e 0x34b43f940cf8f9e 0x13dc06787f70a02 0x289c4008acf06ea))))))) (q (q (q (q (q (q (w 0xf62067c0b70bb6 0x22346c2820d19f6 0x296c1bb87d90c3a 0x33c4b2865d0cbe) (w 0x167410585c50162 0x6fc56783750afe 0x2dc51885db158a 0x1f5402b8b66819f)) (q (w 0x1f3c12483d307ba 0x2de430e87f70892 0x20040678785056a 0x17145678a2706ea) (w 0x16742ed820b0afe 0x2b6c51540cf816e 0x140c48241d18bb6 0x12e432f89bc8427))) (q (q (w 0x1a7429b8a6c8493 0x2b6c12488c084ef 0x176c3fe82130bb6 0xd2c6408cfe8427) (w 0x1fdc34e82770fea 0x7142f785f30426 0x2b140f68a31037e 0x176c5678a271002)) (q (w 0x33c3cf80b70af2 0x33e20b8704816f 0x7161f583f50a2d 0x196c48881a30ced) (w 0x25ac3258bc483db 0xe142de890107d6 0x1fe4326857d1812 0x134c2ce87dd003e)))) (q (q (q (w 0x84e30282a4803f 0x1640f18a7d0f09 0x1fdc13984111012 0x164448081bb12f6) (w 0x1f741c28c09003e 0x1e7c6ba864d0afa 0x164420c8900803f 0x193426b83851302)) (q (w 0x201c64540599aea 0x156c20286728493 0x9543ed42778a06 0x11e43af42559792) (w 0xd164db87f88543 0x31406380c310b9 0x2c9c2d540c78f72 0x18a423386250602))) (q (q (w 0x10163148da286ef 0x228419f840307f9 0x140432d89110bc6 0x1ff43e388af06b2) (w 0x2dc3fc8d750fe6 0x30c21fec7dd0fee 0x2c44012837d121e 0xfdc2968219042a)) (q (w 0x99452482ab03d6 0x2dc3fe86770ce6 0x324a230c501010a 0xb41fb837d0e52) (w 0x197c246848b132e 0x132a279c6210cba 0x165459c88a512f6 0xe942de857d15ba))))) (q (q (q (q (w 0xad467487850ff6 0x1fe421083f70852 0xc32265c7dd016e 0x2e941b080e90a9e) (w 0x20043fe852d0696 0xa9c15a87850a2f 0x28122a7c7dd010a 0x1e141a5851706ba)) (q (w 0x132c2a7861b08a6 0x1fe404287b906ea 0xc9428c88010caa 0x13cc33985d90cee) (w 0x1f7428087fd016e 0x7c444e87fa86bb 0x184437344cb83d2 0x122c016835d147a))) (q (q (w 0xc0c31482d1091a 0x13cc339846105fa 0x1fe426585010ffa 0x19ea1aec7dd016e) (w 0x118633980d981b2 0x13ce28087f10bc2 0x251c3398621132d 0x1bfc3958bcc8a2f)) (q (w 0x9461886e50dda 0x145c30a8219042a 0x13cc1ae855b0896 0x1fe43fe85010996) (w 0x35d41fe87dd016e 0x1c0a1aec7f70fe6 0x1b5438c86730a06 0x188c16785f50682)))) (q (q (q (w 0xc0465c83030a36 0x4ac0f883951882 0x87e2de821e87fb 0x1ff41c983fd0ff6) (w 0x1f7401a87f50ff2 0x1fec2de801e87fb 0x1fe43cf83fd0b1e 0xff63ee80350fea)) (q (w 0x1662de857d00b1 0x120432288d51785 0x187439782148997 0x212a279c453056a) (w 0x48431284af0a32 0x4a41c9886714d2 0x132c27987851b0a 0x223402c87fb03e2))) (q (q (w 0x1fe4326838507fa 0xd43fa87dd0902 0x1f743fb835d016e 0x16f402c801e8253) (w 0x1fd405b87f90492 0x1fdc09487dd071a 0x30dc3cf401f86ba 0x8cc22a872280b3)) (q (w 0xc2c446809102c2 0x1fd4240801f00b2 0x3f2094c7f7071a 0x259c15387f90bb6) (w 0x167429080590252 0x1fd43fb82490b82 0x1f2402cc01f071a 0x4a619f81ec81fb)))))) (q (q (q (q (q (w 0x1f1c3fc42498a02 0x924457835d84be 0x1fcc28080fd0fea 0x2b2a02cc7f700b2) (w 0x3f636a8c430e22 0x1fdc225851f0ab5 0x92428088488493 0x9263fb801f0616)) (q (w 0xd042be89e30689 0x1704329871b0e96 0x188449d87fb0dea 0x21d41428051072a) (w 0x313462084b50962 0x147c124879f0256 0x164400801f0416 0xadc30d42498fee))) (q (q (w 0xd0447682370ab2 0x5746c185a50342 0x1c2437c871f0d62 0x9dc37f873d07d2) (w 0xa14028862108de 0x313450a84b50962 0x7c10587fd186a 0x1e7c095824900b2)) (q (w 0x2bac315415d8fee 0x16942d182850c2e 0x5dc5f982d1156e 0x1be40248aa708e2) (w 0x24c40a8814d1b06 0x140c2aa85530e7a 0x7c10587fd0a02 0x146c3cf812b0492)))) (q (q (q (w 0x3621a2c7f702ba 0x21c4180828515d6 0x9243fe8a2f0c46 0x57428d879f0256) (w 0x1ca06cc3450fee 0x5446c186bb0092 0x281c06c85571456 0x1ff40ae851b068a)) (q (w 0x1e7c095801f0416 0x22343a640d98fee 0x1fdc280801f0416 0x2e2c3f9415d81b2) (w 0x1b340ae825502b2 0x7c048824b0416 0x44c62b415d81b2 0x1b340ae87230f92))) (q (q (w 0x36606c801f0416 0x174a0aec6a30f0d 0x21f409c846712f2 0x134402c8801003e) (w 0x13043f987f70a02 0x572124c0d90fea 0xb0c423815d8e42 0x214422487850696)) (q (w 0x2c242a5855b0342 0x1fdc01a87f30a02 0x1fd402c8801003e 0x956124879f01b2) (w 0x1fec31483a50129 0x5440238cb90602 0x1fe45c285c3024e 0x23c22485db0c1e))))) (q (q (q (q (w 0x3cc00f8a070f0a 0x2a742128d8901da 0x29843fe850104aa 0x1fd43fb80350fe6) (w 0x2d2a04ac79f01b2 0x187c55681d107e2 0x254339867b0a2e 0x2a742128d8901e6)) (q (w 0x7c10587fd14c2 0x1fcc280879f04aa 0x1fdc06c87f5006a 0x1fcc2808460812b) (w 0x155c06c87f5006a 0x7463fb8255012a 0x146406c815d0fe9 0xc8c0c4415d84aa))) (q (q (w 0x31c054893904f6 0x76442380970186 0x176c3fc815d0102 0x21441a581d10bb2) (w 0x281c3c282c3012a 0x164400801f0f72 0xd43f985010f3e 0x9243fb80d90fea)) (q (w 0x4e41a5896c803f 0x1663e7801e806b 0x2063fa808509d5 0x117404084571149) (w 0x144442c4081803e 0x7c3fa80850fe6 0x2143f984d30102 0x206400801f0fea)))) (q (q (q (w 0x20204ac3f50321 0x2043ea801f099a 0x2ac2040c801003e 0x2f741ae40c3899a) (w 0x20400f84cd0fa2 0x2f1a063c01f0a72 0x16405b87dd11aa 0x1fe446a838a816f)) (q (w 0x4ac3cf8059016e 0x1d5423784b10242 0x14644398ad707fe 0x17dc2fc85510ffa) (w 0x1fd400f80850fe6 0x87a02cc081018e 0x36604287f30496 0x1e1c0898727043d))) (q (q (w 0x2143f980d9035a 0x16d206cc0c70fea 0x4ac68685ef0b7a 0x31c3fa80d90f3e) (w 0x4ac68140d98102 0x1fcc26980d88227 0x31c3fa801f010a 0x7c042876a81b3)) (q (w 0x4ac05b879e82bb 0x2b9c39a89e30242 0x5742b684490c3a 0x2a842ed896509ee) (w 0x1ff402c80d90ff2 0x21404085f90cb6 0x16600f80c70fea 0x2cec12f85bd0ff1)))))))) (q (q (q (q (w 0x1f4468f876109ee 0x20400f87b9099a 0x36627e81ec818f 0x146424080c71ae9) (w 0x31e02c80811142 0x327c29385e3138d 0x1fcc1c687f51952 0xcfc45080c702bb)) (q (w 0x1644578403067a 0x196c00f85510ffa 0x1ff40ae40598102 0x100c063c01f0aa2) (w 0x22bc19f833d0cb6 0x57604088071142 0x366040833f01b1 0xadc0a780b30299))) (q (q (w 0x1bf4382870b082e 0x16b42f182fb03f2 0x207466783f719d2 0x22c3cf80d91122) (w 0x57424080851aea 0x100c19e833f1142 0x1643fd8807115e 0x196c00f85510ffa)) (q (w 0xeac24f40598102 0x15b41de83b517d6 0x20426983a107f2 0x35d400f808500b2) (w 0x20442685190fea 0x1fe206cc059074a 0x119c3cf8763016e 0x12d425781210256)))) (q (q (q (w 0x1fd46ba83f9010a 0xe4c00f83a50742 0x20406c868500b2 0x20406388a0816f) (w 0x12041d28d74818f 0x100c19e833f018e 0x20432d80b7115e 0x1c8403d40b780b2)) (q (w 0xed44208d710b62 0x1fd426683bd08ba 0x187c2ec86891aa6 0x11fc2d386170ff2) (w 0x7c3dc8ce90fba 0x201c3fd80590726 0x31e22480b70102 0x31c68f84f703d9))) (q (q (w 0x1fd400f85ad03ee 0x169c30f86891aa6 0x1fec40380590726 0x2c3200fc081016e) (w 0x226c1ec84110866 0xe143268d370b86 0x2060f589de80b3 0x7a05bc42d1049)) (w 0x1f1449c40c78786 0x6d40c6801881b3 0x6364928aa682bb 0x64619982c106cd))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614299400529598587940015374877212676),(3,163),(4,1941645),(5,92919001432212),(6,25995041347459373445849094),(8,1040455223477985427),(9,130306893054074),(10,119860593524869),(11,9798992004),(12,119860593524871),(14,119860593524883),(15,1474612),(24,846777897163235461),(25,139649050722388),(26,140202162643097),(28,1040433780048076953),(30,1787975784867209222),(31,65287639629436765950222345),(36,5838544903),(44,38053735743720789158238102198087123030),(45,262471096758649569837196713990),(56,885524789128048197636),(61,9076811514592278274198),(64,27490945146916),(66,712789),(69,123709488152729),(74,9445881518899636977883),(78,70126147029229947958919301),(80,1216014784571498502),(82,8412530502476195242009),(86,981897982156013608),(91,9408965501208134205526),(92,5435883867156147364742822828769284),(97,8302034752147771941026),(99,125906632122420),(103,262468980142196931472677576710),(105,51682885672985),(106,1842018978516606982),(107,6577340475),(108,117660429172822),(112,69825297104934),(124,8523368653935823323305),(126,2576128490155873416163086091894830),(129,7859245309593845407878),(136,846776246755074181),(137,572018181410177049),(148,69825162895412),(152,10256777048638680662034),(170,56630217932847),(171,56826302698418751839305860),(174,74357239914028594649202823),(181,69827176153135),(185,1126021967399051411),(187,1324114371378741267),(188,846771848037433489),(190,9445881502405955821775),(198,25389360857959355314749446),(200,1153025970359607441),(209,490926998093725742),(210,418881500093194260),(212,9003056068993060839620),(213,125908847091925),(214,125908376821907),(215,127008022667411),(216,1013411082570768532),(218,9076811514592278274183),(219,67625804152854),(220,8188035149),(226,123160135106767),(229,8560320687229130383496),(230,10773348923201055662084),(231,10773348927599370608644),(241,810742502202318980),(242,1026915284316102788),(243,1148541612185690274),(246,572007734439215150),(249,122055858176063),(253,10847144907794660253702),(254,73753035317191154129748104),(255,73753035317191154867945668),(257,628947897455209185317934907527),(258,95668787273862),(259,126455112851590),(260,126455515504774),(265,77077544251975361669415054),(270,47833453936665),(271,8523427203479758078120),(272,490925348289396781),(273,119687567112827634096283672),(275,8191201146623600435335),(276,38387896255751154924232757),(277,66498890031566697129222185),(284,6936804528615570292891),(285,1153024870042583193),(287,1148541614467711129),(289,1806001728584532012),(291,140202833838288),(294,311992929828719361619006791702),(296,37222907389220164499669913059026075783),(297,14942295096402295554124),(299,102266259734690),(301,5369077797),(303,8523653212),(309,66497856883333220179132564),(311,123709958037712),(314,92919001415815),(315,67076719624269),(319,1153024871049273506),(320,47834259169287),(321,8523472944),(323,3355828239),(325,6778429485),(330,64986773364256134277496966),(331,631421661655156530906915872916),(332,105014636109975),(333,113260906021007),(334,1144045712361316558),(335,7859159753297432559769),(336,1031445275242299539),(337,16040902799),(340,55528894357545),(343,3959857188),(349,1769943792292634630),(354,1144037463406641336),(357,572015433101312052),(364,47830433603591),(372,846777897163456660),(375,26297235908859489956184068),(377,99517145038996),(379,88255274563517779733061636),(380,1153061707238965398),(388,722987208043732520057752944644),(394,114358941220999),(396,631424986975923676048760897584),(398,105016045478050),(401,95669055668379),(406,103366441558065),(420,1153061704688861346),(422,140202632241302),(425,56629010014249),(427,32038674240281149647765508),(428,8523726907),(433,9408947489558941622462),(437,22542538711057),(438,574473397570477072627467960454),(439,896305396087570564),(440,950348591616016516),(441,454914143926263849),(443,9076798001586788524070),(456,8707894651364685815941),(459,56631426146311),(460,262474421489161483201370275844),(470,8191327264457945718919),(473,1035945575865442447),(476,1062975419496824969),(477,69827176046639),(482,69825901346857),(483,69825296998447),(484,8117540287063730061449),(485,972861642219069573),(486,1013431976714764433),(487,262468981064588178354757353476),(488,1837526928593707040),(496,67103352950410354069995654),(498,37936372719621),(499,1148541612387016866),(500,1837526928123871308),(502,923326993851793540),(504,55531914371117),(505,8302030245798761267240),(507,6375989296),(509,14462679743887972073488),(512,122106193754026809466961970),(513,8188182605),(514,10256777061285279285272),(523,1824004580007124998),(525,963853893275631753),(533,33551602663466231138934790),(536,1148517422460141730),(540,63174011882691587900489890),(550,9445881521099197178046),(552,53331481591825),(562,6913040452),(564,69827243597894),(569,14351972260597132320786),(575,69825901404230),(579,4685936918815998025753),(586,574473397201542190603923783812),(587,38085074302353163111727126),(588,6778486835),(589,1787975236655292420),(590,29139205824517),(591,990910679573102740),(593,137453853434069),(594,125908847075475),(595,9261364524272049627284),(597,38387453520383686658809878),(598,4990047236500343779694527425953814),(604,32039855012066195602448388),(606,999917878962077846),(609,123709488226454),(624,441403896880578610),(626,1112492474403037332),(630,56631425908743),(634,1126023616800710866),(644,125909182669013),(658,69825095983126),(661,828761847171424348),(662,38085074455495893823635532),(669,972894630655205523),(689,549493036447842323),(692,537330057055063101275280343176),(696,972878685924434055),(698,8412404431376664789092),(701,213861857525859),(709,1144031413340717108),(710,486444289657118765),(711,463918595072925721),(714,1062977070777794724),(717,846776246755074196),(719,69827176529967),(727,262474420123940274566078980100),(728,981902929958592674),(730,1071984270166769830),(732,3172948079714691497988),(739,7248404551),(742,7181492262),(744,43984693362735),(746,60480387653669),(747,43984559145005),(750,74357498236005667501834391),(755,69825767161901),(756,8449626711987857039533),(757,15906668716),(758,15906472108),(766,121510330744965),(768,13503584176538181550126),(772,7969930297429825101959),(773,2576138398512739617974731586314272),(774,950348592085876873),(777,10847144907794660253719),(792,1022438075987951764),(803,262461726402802794112951140356),(816,2576138398512739617974731586256972),(828,262472306053458110236139708460),(832,9445876983410548113534),(833,103364227653772),(837,60480052543535),(843,1153061708313116862),(844,125355601207437),(848,213856219611140),(849,122058542596243),(850,216055242866692),(851,218254266122244),(852,414377898519330836),(853,1751958533056086060),(854,222652312633348),(855,3318039),(856,224851335888900),(858,6913015855),(860,3910948456949080072214),(863,7231862348606625349765),(864,3318031),(865,3099161102320341663748),(866,3252501),(869,5369339952),(871,2576128488947132086508292533485592),(874,490941842641600558),(875,120410818642060),(877,4649056921673768730646),(880,3318049),(881,3350817),(883,216195324652478471),(884,3252517),(885,30226281806164425760096260),(887,3350821),(888,3186983),(890,3252519),(891,3285287),(893,171519927288425512468309148223924378910759),(894,1769972931565568044),(895,1751958535203831884),(896,1783483730447679532),(897,1769972933713313868),(898,1819512527466643500),(899,1842030525603495980),(906,7248248883),(907,8560329696077518348423),(916,3252549),(917,3318085),(921,3252551),(922,3910984495093021786156),(923,3318087),(925,1806001730732277836),(926,1824016129241759820),(927,1783483732595425356),(928,14647120165776485146642),(929,14757800630218742456338),(930,218259904036963),(931,6912925703),(932,262470492037476330044412796974),(935,224307217989731),(936,134702926627003),(937,123709890871443),(938,2576128491969631107489202193252398),(939,118757524684933),(942,7248404528),(943,1031445275242807444),(944,8523395679932774629508),(945,1031448024491663570),(946,80273342496875),(947,756685010740740136),(948,1026900988382969956),(951,32038415985864117714042884),(952,963850593599782998),(953,4685950410921437724716),(954,311994441502579288907440308268),(956,684627416702812184),(957,51683154108442),(959,88255274414892394825711620),(960,486444288650321940),(970,7248535643),(972,8449455565305607004329),(976,73752924623181820881182740),(983,52232909922372),(985,6778691661),(987,1031448024155627655),(989,8264952076524132671509),(990,486444289657053225),(991,218258896773124),(992,7748474768760792842387),(993,604186074354943536044875063464),(997,1040449725516685462),(1001,50581561843748),(1003,12819202210),(1007,3099323249499515797510),(1014,490943490231140372),(1023,574473998380395573308752715798),(1025,4026966036),(1026,7859069664260307075112),(1028,22542404493329),(1029,633902378396380561943999946914),(1030,1148541614467514530),(1031,936845489248239751),(1032,112711754195080),(1038,8523472967),(1044,69824827506767),(1049,15089616805076205092868),(1053,6107603004),(1056,129757741392005),(1062,8523595838),(1063,51682885672982),(1065,55528894308372),(1066,69825297276990),(1067,972894629849669768),(1068,1148541614803321040),(1069,108313439240333),(1070,990889235673391244),(1071,46733271146521),(1072,959370086871089305),(1073,134152566751385),(1074,797226204553945230),(1075,56629546786838),(1077,131401304367238),(1078,47830903496724),(1080,8254898198),(1082,51682885394454),(1083,4161183766),(1084,50583374045204),(1085,12147925126),(1087,8523579452),(1088,103366240919692),(1089,954847243776589908),(1090,9002984002601855647877),(1091,140749837828258),(1092,60480052568134),(1093,117661972496408),(1095,9261373541367915528358),(1096,32040076422541273759072332),(1097,1148541614937571544),(1098,140202833838296),(1099,119307280056404),(1100,119307280056406),(1101,9003074083391570215081),(1102,127008962699430),(1103,1040450275608510614),(1104,8523726942),(1105,3557064724),(1107,69826371108947),(1108,32039965697034236278980652),(1109,9003002018649834406093),(1110,1153061707238989974),(1111,8523726910),(1112,3726688205987186515988),(1113,122060287959175),(1114,117659019157544),(1115,262473513614020486333089488900),(1116,828761847507370120),(1117,102266461036706),(1118,990910679573176468),(1119,69825901232176),(1120,32039854985043497118449708),(1121,959370087072440467),(1122,968383332164452484),(1123,4649056922774018555943),(1124,140754602623152),(1125,32040297760945562395926534),(1126,117661972627496),(1127,77078245480481431733387414),(1128,140202833264782),(1129,55529364168745),(1131,1044953874564694152),(1132,1108004270019068039),(1133,118761551667347),(1134,56631627382820),(1135,67626206666772),(1136,15053020599040051159118),(1137,959366236432547864),(1138,69825498669118),(1139,46733808001044),(1140,1153061707440652496),(1141,140202833838230),(1143,56628070391816),(1144,84122774044758),(1145,118761551667348),(1146,972861642219094161),(1147,972878684850552965),(1148,3763487110844574400551),(1149,1044961022799683748),(1150,972895730905170070),(1151,9445881440274957778969),(1152,9003056068993060798660),(1153,4026966052),(1154,486439340780929068),(1155,6778486820),(1156,572010484829143110),(1157,4161183782),(1158,792729751416569992),(1160,8523710556),(1161,54431530385428),(1162,90719708946482),(1163,1148555905367113890),(1164,572010484829044761),(1165,2555846079644826292149080385855510),(1166,103915996954786),(1167,53332622442513),(1168,56826007555014421858173020),(1170,22542538678277),(1171,436871705521209361),(1172,67075914219597),(1173,855787295441551513),(1174,8449455563656137965702),(1175,46732801245209),(1176,391859351230611481),(1177,6912614447),(1178,59379802611732),(1179,59380406452284),(1180,12685000866),(1181,10847144909993683369990),(1182,53332018757692),(1184,140202498285778),(1185,69825498636335),(1186,73753035317191154129543332),(1187,7248502869),(1188,382835108740366361),(1189,122058542899342),(1190,104465954111549),(1191,1062975420436390052),(1192,1112492474403037348),(1193,981897982156251301),(1194,1148553160883396798),(1195,7895855029175781105673),(1196,22542136057863),(1198,3557081110),(1199,5570347030),(1201,8560320698775009263749),(1202,8188108892),(1204,120960574783635),(1206,1148536116372553878),(1207,29139474259987),(1208,9371909852130196578344),(1209,1148553160883421371),(1210,120960977436820),(1211,184661330094096391),(1213,98967322140813),(1214,8187715629),(1215,1013394038865428625),(1217,69827176415279),(1219,56631627259945),(1220,8560262142083107954821),(1221,7248248891),(1222,990910679573176467),(1223,60480052420678),(1224,572013783363928089),(1225,1153022671824634001),(1227,30226540096645993136242764),(1228,69827176489054),(1229,990895283725566097),(1230,631419243840446821342454792354),(1231,127008694296791),(1232,144128933447737351),(1233,1153024871049216145),(1234,140204511772897),(1235,60480052568102),(1236,553989488914178068),(1237,81919992356949),(1238,454892702778163205),(1239,262474420308385197304903254020),(1240,631425288912419899384035377314),(1241,981897982155833478),(1242,113263389139078),(1243,8188108860),(1244,120956212314173),(1245,6778552356),(1247,302088200883787143912926838834),(1248,8523259949),(1249,77380661402821424854696098),(1252,6376087612),(1253,1126004373065261234),(1255,9076843046387410083975),(1256,7969952809929598738585),(1257,122058542735495),(1258,8523669598),(1259,77380661366797577248817318),(1260,1022420481855627428),(1261,17614360275002762773071305326503018500),(1262,125358553464919),(1264,572017082570096732),(1265,4094124054),(1266,9408852906269715513494),(1267,7674638260566366494760),(1268,26391030702085),(1269,8560329700476370092167),(1270,69826236964912),(1271,9003056068993060732965),(1272,990895283188695173),(1273,13758505095),(1274,684626311486185496),(1275,1148544912465641617),(1276,954842291477291049),(1277,792725353370058887),(1278,990896932254859409),(1279,1098999269854716051),(1280,32040223973969267557703684),(1281,490941842641690628),(1282,102266460979345),(1283,53332488167441),(1285,68916889132204192324452500),(1286,59380406648868),(1287,32039670540121858879045636),(1288,53332488593440),(1289,120960709206197),(1290,6308945939),(1291,382843355748802585),(1292,50581561843732),(1293,38387305874353159697408020),(1294,16039903280),(1296,382828509992763397),(1297,218254736023556),(1298,486439340847964181),(1300,122059146903687),(1301,1837526928593731665),(1302,876592),(1303,36876148622370465229733910),(1305,9445588753035067408529),(1306,1026941673467609241),(1307,8523227183),(1308,262472306053440099686055247892),(1309,7382736973),(1310,3689691126247949647876),(1311,486444287844851717),(1312,5838979091),(1313,968371786755506323),(1314,14429888659),(1315,38387416640403588738809919),(1316,4649056922774018572332),(1317,604171565363247440830805516309),(1318,436871705521192977),(1319,4160954387),(1320,828746454143238279),(1321,8187912261),(1322,53332421550148),(1323,572010485097603104),(1324,1044961022799421573),(1325,4095641104608263618604),(1326,8523489359),(1327,56629546967087),(1328,53332018831392),(1329,876636),(1330,1026918033095172228),(1331,6174507067),(1332,56631426072617),(1333,56631627399209),(1335,9003002018649834406069),(1336,1148536666665402575),(1337,53332488609824),(1338,140202430939286),(1339,127008492937429),(1340,572017632594370593),(1341,47832111587335),(1343,114361021636741),(1344,9408970012505484394658),(1345,140754602655920),(1346,932341889620869256),(1348,999917327528108167),(1349,876624),(1350,8117495246118244745350),(1351,123709555384453),(1352,9408965508355497582782),(1353,1108007568553975958),(1354,69826236964944),(1355,69825767153749),(1356,6778798148),(1357,3099395315889445421062),(1358,53332018855968),(1359,876604),(1360,8523653180),(1361,1026937271796531260),(1362,1747430194417139756),(1363,3099287203109908037636),(1364,125351506649129),(1365,3288719382),(1366,55531847458852),(1367,247613700556247612757293187076),(1369,38387195225429858958237718),(1370,77077322882042025806602388),(1371,47833453633555),(1372,127008492937369),(1373,55531511914573),(1374,59380406648900),(1375,262474118076930293647676858374),(1376,140203236450457),(1377,382828510462550021),(1378,59380540940324),(1379,262473817100029646079260827668),(1380,56631426277455),(1381,8523710524),(1382,12818202662),(1383,59380540940356),(1384,55531578957860),(1385,8523702366),(1386,6789217052028308299861),(1387,8523595835),(1388,418872699906048006),(1389,7248552027),(1391,130857387729111),(1392,118209849270407),(1393,15089828488004130512916),(1394,572024229395554336),(1396,3099287204209620992004),(1398,4094124070),(1399,4501446957881608257557),(1400,7010609527006506008721),(1401,1026940575633997924),(1403,127008023158934),(1405,972895723387936791),(1406,47830433693704),(1407,572024229395554366),(1409,68916741400606921777250320),(1410,1148555360443678942),(1411,1153061707440390306),(1413,12027628455864977121286),(1414,981902380337037398),(1415,9408947493957323702462),(1418,999917878961037335),(1419,8560329700476840444040),(1422,14942434715138039472204),(1423,14610393321811267543116),(1424,1004420928631717972),(1425,110621361560689984376537134),(1426,6778650672),(1428,9445687830027510120464),(1429,391835709717291015),(1430,604183654879774629128886763668),(1431,7859209291242790887558),(1432,59380138156052),(1433,120409140920460),(1435,1108004270019068111),(1436,74357498236005667501834374),(1437,1044953874766020741),(1440,69823657410009289765077124),(1441,990904630581035153),(1442,32644797564242123913904172),(1443,7248240693),(1444,46732801286149),(1450,2150190451166439119284305637031940),(1451,1148538315999994054),(1452,8412683654553561759844),(1453,454914145603756037),(1454,631423777164660349180062433318),(1455,51682885181459),(1458,8302021206160155213958),(1460,7382802480),(1461,29140413947945),(1462,972878686729740421),(1463,756688860172288040),(1464,6778552380),(1466,84122639843412),(1467,1148538315932745878),(1468,59380137852945),(1470,1062977070778040533),(1471,972878684850552967),(1472,4021845121114304888878),(1473,1076457629264707728),(1474,262473514610288799092190527492),(1475,1044943978355105801),(1476,1044953874764980293),(1479,756688860038086696),(1480,1153025970560942242),(1482,262474119257666047147430453287),(1483,69825297277007),(1484,123709689569413),(1485,123709689569415),(1486,122060489080982),(1487,90716957876316),(1490,52232909922324),(1491,238718270792957957),(1492,47834259308569),(1493,972878685924434053),(1495,67076786634805),(1497,120960776315013),(1498,1148545463832297679),(1500,140202162692249),(1501,123709823844559),(1503,9445881514501254799550),(1505,1031443076219551892),(1509,972878684850651269),(1511,7248511027),(1513,1153061708313141438),(1514,70125593703468927250366550),(1515,1062977070777933988),(1517,140749837828159),(1520,9076798002144061571207),(1522,9076798001593970114695),(1524,53332622385169),(1525,8560329651539981877273),(1527,15101255815),(1528,123709958062285),(1529,5838782483),(1530,8523669566),(1532,120958427021460),(1534,2150190451166549817764247190577173),(1536,1031448024491663508),(1537,990909028627521669),(1539,999912929481638033),(1540,127008962683044),(1541,1153061706366836926),(1542,7969930297429825101957),(1543,60478508638253),(1544,1013431976446263501),(1545,436896995362414609),(1547,936861434247258248),(1548,1062977070777794597),(1550,9076870068535266394247),(1553,1108005919353659542),(1556,65894242622850079749456006),(1559,38387158331941709458644996),(1561,3763527633344072458260),(1562,51682885287958),(1565,7969961814929628668051),(1567,32038674249289997230465028),(1568,51682885287961),(1569,38387305887874955239481388),(1571,1842018980395655174),(1574,51682885484569),(1575,69823325080296518278488088),(1576,2150150837085292667578302660231172),(1577,972861642084778119),(1578,67076383744045),(1579,959367887042322580),(1580,51682885386247),(1581,117110136447129),(1583,30829305680793252013326340),(1584,50581092057133),(1585,47834259144711),(1586,722989929860829607499663720452),(1587,8301994201055266766984),(1588,7305658333200229924999),(1589,382835107062530056),(1590,53332622925904),(1591,6778748964),(1593,572017632124526614),(1594,6913040420),(1595,125908511531156),(1596,25389360857959905070563332),(1597,9224371956932157210771),(1598,51683154124822),(1602,9261373532570816012438),(1603,56628405936150),(1604,69822545518633),(1605,69826371133527),(1607,1076480171736342663),(1608,2576140872579134239324721144446980),(1610,53332421533776),(1611,5369094183),(1612,463918593932075033),(1614,14757823148216879308818),(1615,69826371084375),(1616,69826370846742),(1617,887268506998317097),(1618,90715413979161),(1619,65894242622850078675615876),(1621,1783483732796809294),(1622,14905541226988338266156),(1623,1475820599486753849348),(1624,247606143699950350403966746630),(1627,73752592523240603200438420),(1628,60480052051990),(1629,60480052076566),(1630,69825901010991),(1631,454892702778335252),(1632,572016533216993321),(1633,2150158270771006059676888792612868),(1636,32040076413534074370113612),(1637,118759403757701),(1639,69827176529999),(1641,28412966872728175315566596),(1642,14610298741271156154444),(1645,120960574496901),(1646,1022421581635739802),(1647,490946240956571698),(1648,47832916992025),(1649,69825498636350),(1650,59380137795601),(1652,60480052314153),(1653,53332018872340),(1656,1031441426750316692),(1657,572024229798355023),(1659,1153045214564884688),(1664,123709488275664),(1666,60479649480721),(1667,55531847155729),(1668,6107603012),(1669,8301863588419735093301),(1671,69825900912662),(1673,3959857172),(1674,382819713698390024),(1675,32040076255883895471611920),(1676,454917444138770437),(1678,1787946645930016772),(1679,123709823836368),(1681,10625756954563132465161),(1682,67077457748045),(1683,1841994790200295428),(1684,15089828503946579197956),(1686,120960574849177),(1687,125908847075481),(1689,69825901322327),(1691,1031441426616230041),(1692,1842001386330562566),(1696,59380405968901),(1699,572013783363690521),(1700,17114554581),(1701,1026937823028871192),(1702,1044953874766004359),(1706,4685972942114318180374),(1707,61961359424410016878747654),(1708,855787295642820753),(1709,3099161103420054618116),(1710,1031445275242807477),(1713,125908510662753),(1715,67076719550524),(1716,1103503968993730758),(1717,1787956542407122948),(1718,982956429866872753465600450581),(1719,135802438254779),(1721,140204511600855),(1724,1108009217821393103),(1725,71939609662750368669941926),(1726,972895729361297544),(1727,1148541614467727558),(1728,32945442432505760882769926),(1729,17593863946245),(1731,15053020599040051101772),(1732,262471096758649569834780794900),(1733,999917878962077875),(1738,463926289976598566),(1740,32947139726638968994431054),(1746,50583239294995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74632986650d29 0x2432124cc5919a5 0x15d2125c93910ba 0x9443b44255826e) (w 0x5c40b6825715e6 0x1f340cb819f02de 0x94604d809904aa 0x39a199c7cd0fad)) (q (w 0x95c3b48477063e 0x2ac05480a315e6 0x95a18fc7cd032e 0x2a457984a30642) (w 0x2643e680ab032a 0x7a462041958136 0x24e41978a05054a 0x352441e43218f9a))) (q (q (w 0x17bc2208c8b15e6 0x35242a68af2865f 0x14641978320868b 0x6540ce82550f52) (w 0x26404b817f063e 0x2bca190c09b02f6 0x2d62197c5330a7a 0x20b41908823027e)) (q (w 0xc7c0ca819d065e 0x5fc04b809b0132 0x150c579417b82f6 0x1f5c0bd417f8a92) (w 0x25d20bdc0990f9a 0x16ec41b41958a1a 0xb0c3f38205090e 0x23c596830c863f)))) (q (q (q (w 0xb5c18f80cb06c2 0x93c411882d0ed2 0x1f9a18fc7a919ba 0x16ec1618837090e) (w 0xc7c029805f0196 0x33740cb82550f52 0x20b40b787511ade 0x31043d4431f9046)) (q (w 0x1da40b6819704aa 0x32c15281e900aa 0x208c18f8257140a 0x110421a843b107a) (w 0x14641a2832f02fe 0x65457980ab012e 0x2643eb809b02f6 0x10e4065431f8f9a))) (q (q (w 0xc863b4805300be 0x6740cf8a0502da 0x2ac3eb831f1296 0x2643e6819515e6) (w 0xc7e0bd80970136 0xd9c1a2832f0d3d 0x1da4051819d02f6 0xc7c0ba8097020e)) (q (w 0x286c3f3417b8136 0x5ec50282c3061e 0xd140bf883d1046 0x26c3e68839033a) (w 0x46c00f817501d2 0xc7c08387690146 0x2643e687d7012e 0x5fc069882282eb))))) (q (q (q (q (w 0x5d440b85190136 0x5b403a876881a7 0x5fc197819704a2 0x34c3d482550136) (w 0x3fc3e04075812e 0x2bcc12b876909e2 0x2ac05480a30326 0x95404d80990f9a)) (q (w 0x34e04b80d30f52 0x264069833300e9 0x28141908af280eb 0x252c0cf817102da) (w 0x1d404b809b033a 0x1d63e680990fae 0x19a4069c2d71395 0x2bcc12b89390ed2))) (q (q (w 0x1d405580a90146 0x26c04c87cd0fae 0x6ec4904075812e 0xd2c41e865b125e) (w 0x1d427b81810582 0x41400f80ff0f52 0x23020bac107102e 0x2134344842f02d6)) (q (w 0xccc0ba89fc82f7 0x9ea0bac16d0f9a 0x24e45028419194a 0x1f343eb834313fa) (w 0x60a0c0c01f00ea 0x1f3405481751272 0x2bca0bac16d00ea 0x13a4064840f086a)))) (q (q (q (w 0x1f340c18185063a 0x5fc04288228327 0x6020bfc8170332 0x5fc20780c90526) (w 0x1ea44fe881700ea 0x64c08380ff020a 0x1d43e681750332 0xd1c49c417582da)) (q (w 0x1d43e681750d06 0x13a42078af282eb 0x32406f8435030a 0x2a415e819d032e) (w 0x5b403a87cd1272 0x21e441140c982ea 0x37c2a5869e81bf 0x278449a40df86ce))) (q (q (w 0x21545cb8c4282ff 0x199c0bf883c8303 0x20b406f8a051396 0x146405588170ea6) (w 0x13dc074810701c6 0x6240c1819b032e 0x5b40ba80c90d06 0x252a064c0750f9a)) (q (w 0x37e50282c10fae 0x1dba071c4691331 0x1f45bf417585a2 0x4ce099801682ff) (w 0x150404a417f82fe 0x4640838016830b 0x46608c88848327 0x13d20cccbef002d)))))) (q (q (q (q (q (w 0x95631782518a66 0x270442682771885 0x18f452142938cb6 0x4f4083816d1526) (w 0x18b459b85fc85af 0xb5c00b81191766 0x46626484751166 0x17fc0fb8933051d)) (q (w 0x2312147c33f050e 0x5ce332854102e6 0x1c7c0788d130681 0xe5413b873d0732) (w 0x2d7c25a862108de 0xc040fb8ce10962 0x299a16bc2c90256 0x70c35c431d864e))) (q (q (w 0xc86288856e863f 0x127a197c4f706e5 0xcce27b86711946 0x28f21a2c88f0d35) (w 0x102401785850086 0x24d4248801708da 0x3fc08588a319d6 0x5a07fc50101d2)) (q (w 0x13440d783a50c12 0xc0414289ae868f 0x5a1aec2c910ee 0xdce3ab815b00fa) (w 0x22f21c5c5111775 0x2b8400b438d8a1e 0x4ca1d5cb6d1876 0x166c0ea800b04ea)))) (q (q (q (w 0xc1c26883aa8017 0x9d65398ac68267 0xeae0cd8443032d 0xf721dac2cd0ac5) (w 0x176449a43c38b8a 0xff607a86a887f3 0x20ac216c085103d 0x11061ba8c188873)) (q (w 0x23021c6c4d30719 0x98c1724443968e 0x11561948acb04c7 0x12320edc1db0221) (w 0x102454d4461914e 0x11be0788cc288d3 0x128e17080eb1961 0x15f41d2838903fd))) (q (q (w 0xe3e1c7801483ff 0x2082260c53103a1 0x25a400b44cb810a 0x3a419944e99806) (w 0xcce0e18a0d0f02 0x5a275c9831181 0x8aa278cbb313fe 0x1ac41e8422b865e)) (q (w 0x296052801e865f 0x26ec1bdca5306f5 0x144c285801489e7 0xb5408482f089eb) (w 0x14c628d8c7c8a2f 0xf6a299c5db1579 0x153e1ec85b5191e 0x110a2b1c54b0ec1))))) (q (q (q (q (w 0x134006444392fa 0x3616482ff05fa 0xc0a2b7c13b002d 0x2efa0bac2ff02ea) (w 0xf2c43545758c06 0x4e42b1819f001e 0xf2e2b78b40801f 0x2d022b1c3290c8d)) (q (w 0x23f21e5c3cb026a 0x3dc2b1456f8272 0xe844fb456381de 0x16ae4e789ea8743) (w 0xd3e054834f0339 0xd3c218891d02f1 0x10c20bcc10502da 0x174e1a781830132))) (q (q (w 0x30a22fdcb991675 0x17fe22e84571736 0x153a304c015194d 0x26ca029c05300be) (w 0x1d4c285854f8032 0x742a7463d8a26 0x191e28d8c6c8a9f 0x2f3a00cc0190c11)) (q (w 0x182617f81750bc6 0x3472325c5f70da9 0x19764ac8ac301aa 0x153a334ca3d00b5) (w 0x288c43b466f88ba 0xca411086748d07 0x1a466b687008443 0x1aa61648b6b1006)))) (q (q (q (w 0x19ea359c5391045 0x1ae649b82e10912 0x27fa2e3c5c71111 0x126435c46bb8a22) (w 0x11e42ff44998bb6 0x140469787e08d73 0x195404a46c789ee 0x1b3619a801e812b)) (q (w 0xcd416983431395 0x106e20d80ca8687 0x23ca384c9d1003d 0x17ac20f470d821e) (w 0x107e28a837f0356 0x7c16381210499 0x152c1a189cb069a 0x245c20f87e10a02))) (q (q (w 0xb0450289390696 0x1e0c04d80cd057a 0x1ed43f5844908a6 0x140418c424d8fde) (w 0xd2c48b841f0fc2 0x33415382bd0582 0xaf632a87b50136 0x13240d58a770785)) (q (w 0x157c3f0851906fe 0x281c0d084f70a02 0x1d9a15ec2bd0f06 0x13245d9898d17c2) (w 0x157c3f0851908ea 0x1e0c50381a10a02 0x93415e840f08be 0x127a126c7ef0caa))))))) (q (q (q (q (q (q (w 0x1f84074837f0992 0x68427b850102a6 0x4f435142bd940e 0x1d9c160c34b0a96) (w 0xaf43c180790106 0x9363f7824d00ca 0xc9419a885f003d 0x62c43d830c857b)) (q (w 0x1e0c04b885d06c2 0x71428082bd140e 0x4fc3b381190fc2 0x1ed41a5896d0582) (w 0x2b42a381430aa2 0x178c24b885e8787 0x33ac49a801f0c52 0x25c0c180e910f6))) (q (q (w 0x67415e876710d6 0x13dc1608121027e 0x29d40b8869b0fc2 0x15041a58d491282) (w 0x9341e1847b0cca 0x9363f786550fd6 0x1a6c46784d1001d 0xd2c09c86550f6a)) (q (w 0x1fbc126879d0a96 0x3413e8a48801f 0x6ec0ef88a304ae 0x17643b3838f0b32) (w 0x7c51482650fce 0x13146b389650ce6 0x1904321865910c6 0x1404007862f0c7e)))) (q (q (q (w 0xb043f08b9d069a 0x2ee42a580350272 0x12a43da87eb0696 0x9343ce87ef0caa) (w 0x7c6ae87e6801f 0x19dc27b8d81136e 0x24ea01ac9e31316 0x1c7438186f7072a)) (q (w 0x9dc01a83410e32 0x144142862108ce 0x30d443a84b10fc2 0x1fac4278531096a) (w 0xd600787e3142a 0x2b43b3816d0755 0x56c479875700fa 0x1f82126c10f09ae))) (q (q (w 0x1e74126838f810a 0xf0e090812b14ea 0xf0c43a803505fd 0x1fbc00787e30696) (w 0x24c42aa8a2e806b 0x1fac3f088610f3a 0xb1c438851b0a3e 0x21dc00f833505fe)) (q (w 0x1bec47c42c7810a 0x197c0db8301050a 0x147c28d82c70c46 0x3c3f187eb006a) (w 0xc041648a2e836f 0x19cc1328a49050a 0x174219ac7eb0cee 0x12c05c441f9556))))) (q (q (q (q (w 0x24ec15b80010092 0x8dc167861b0602 0x12620f83410c02 0x11c455b85a301ad) (w 0x1b1c3ce8d830d4e 0xb3c4db83010fce 0x1d1c20f834113c6 0x1c643b686bd0092)) (q (w 0x1c0c37f86f50e16 0x140c2a9855519aa 0x147c28d82c7066a 0x1fac00787e3006a) (w 0x1f8c1a583c3036e 0x301a007c7ef001e 0x302c31e40358a9a 0x14fc34e8573112a))) (q (q (w 0x134c3f040498696 0x12426687e3010a 0x3e3f7800f0fca 0x1260fb81f9019d) (w 0x12e1cf84d10add 0x124205cc39f0add 0x148c2ad40cf8b0a 0x39c3b341b794ba)) (q (w 0x18cc31a807d02e2 0xdfc65b815b015a 0x336c696810f16de 0x27a073c7b509ae) (w 0xfbc0ca86d7066e 0x2b428680e6813f 0xade26b810f11e6 0x12d443a8c591195)))) (q (q (q (w 0xcec12681210a62 0x25c44ea884d04ee 0xfd421080b90fc6 0x196c33e87eb056e) (w 0xc3205cc4d7001e 0x1f9c4d18c770236 0x19dc12f8783064a 0x1a7c32d87b5140e)) (q (w 0x1e74007867d0aa2 0x333c149424d8172 0x284c2ed8519003e 0x13ec0d587e70232) (w 0x196c3f5824d09ee 0x14421541ab801e 0x322c4ea82770a62 0x25c40958c411232))) (q (q (w 0x196c33e87eb0fc6 0x2e43ce81ab001e 0x6ae664825e8173 0x134c3b186b90ad9) (w 0xc944b4424d8a12 0x176c4888acb09ee 0x1aea15bc00f0fce 0x134c3b382b70c9a)) (q (w 0x134c54780b90fca 0x1f9215bc0b90fca 0xade15b80b917de 0x2b423b82550941) (w 0x20141c684d307e6 0x134c1c580b90fca 0x2eea12ac0b90fca 0xe143f3853309ee)))))) (q (q (q (q (q (w 0x115c1d183d506ea 0x1f405c87e509a6 0xfcc073425584aa 0x39e05c87e504aa) (w 0x17c44cc84ab1321 0xcfc3aa42558256 0x22bc1ac84030a4e 0xb1e32d8c9f1142)) (q (w 0x1cdc1ce8d550439 0x17dc08981fb0df2 0x196c12a82c70bf2 0x1a1410e43358256) (w 0x44c0008051185e 0x1e7412a82c7066a 0x2e415b87e301ce 0x120400787eb0cb6))) (q (q (w 0x189445889488173 0x1622073c0f50c4e 0x186a15bc5df0baa 0x265a19ac5f9078e) (w 0x1f8419bc5010806 0x148c30f86250172 0x17c407185a70a3a 0x3c1c987e908fe)) (q (w 0x2e41d288cc81c7 0x3d46c440e381c6 0x28ac22988328717 0x46e08d801e873b) (w 0x7a086c10d003d 0xeec30d42d585aa 0xc1c00f43c38bf2 0x8fc34e817c860f)))) (q (q (q (w 0xce619c801e82fb 0x7a1e3c863003d 0xbb400f42eb85d6 0x45608a801e85db) (w 0x7a178c2f1003d 0x220400f42e985d2 0x47e16d811e87df 0x7a08bc117003d)) (q (w 0x40400f4105820a 0x426084801e8203 0x7a08ec11d003d 0x194400f42e785ce) (w 0xfd6327801e87e7 0x7a182c305003d 0xb4c00f41d583aa 0xcc6198801e85a7))) (q (q (w 0x7a0ebc1d7003d 0x78400f41dd83ba 0xc3616d830c83c3 0x7a0f1c2db03c5) (w 0xc400f442b923a 0x11fe4ec801e8063 0x7a255ca45003d 0x2ca400f45419496)) (q (w 0x17464c9801e8adf 0x7a2eaca0b003d 0x1e6400f45df97f2 0x180662d801e8bd7) (w 0x7a319cb2f003d 0x254400f464f9996 0x199655a801e8ca3 0x7a351ca35003d))))) (q (q (q (q (w 0xb6c3dd452b8a56 0xa5e14b801e8d73 0x7a218c431003d 0x139400f41e783ce) (w 0xbce179801e89cb 0x7a35dc2db0f85 0xe4400f46bd94b2 0x166e2cd801e8723)) (q (w 0x7a363c8b9003d 0x14ec00f429f853e 0x1b5e461801e8a77 0x7a37bc2db12f5) (w 0xdb400f46f99256 0x17a62f4801e86db 0x7a37dc8e3003d 0x24b400f46ff90f6))) (q (q (w 0x87e16d821e8e17 0x7a088c111003d 0x4cc00f400b8016 0x6460c8801e8267) (w 0x7a28bc517003d 0xb6c24a41db83b6 0x125656a801e85b7 0x7a0bcc179003d)) (q (w 0x29bc00f45d38ba6 0x7e1a1801e8e23 0xd0e1bc88e71359 0x25da38dc2b50435) (w 0x167c2214721824e 0x196c2ed8ccf128e 0xc2c08681b08887 0x1aac2f883588363)))) (q (q (q (w 0x73431586e50af6 0x2a8413e80f7090a 0x24e440189030cee 0x270432d82c9064a) (w 0x196c41382288e47 0x2eac2b5826a8e4f 0xd8447882bf0216 0x48443b833b06ca)) (q (w 0x15c2085c30b0f8a 0x65c0cd80af0aca 0x22ec15c816f0756 0x8ec18583611ab2) (w 0x5ee5d2817a815f 0x2bc19d884d001a 0x270432d8143104e 0x1f141f384390216))) (q (q (w 0x178440981b10616 0x342c19387271222 0xc2c1f384390e46 0x1f14409820b0362) (w 0x1ecc22140af904e 0x2fd40938abe8217 0x196c43b890b02d6 0x2d445f893a8363)) (q (w 0x53c0d380670166 0x8a42484067829a 0x19c511802f0167 0x1aac38086d90dea) (w 0x154432d81b1067e 0xb2407a820b104e 0x24bc42f8329064e 0x19e40980af0f4a)))))))) (q (q (q (q (q (q (q (w 0x2d6090853f05f1 0xd2c1b382bf092e 0xca403384390d3a 0x209c164885f064a) (w 0x19e05787a51026 0x209c44889ab05e5 0x10bc31489290f8a 0x1544344884d05fe)) (q (w 0x79c21c865b1026 0xbca0d8c7c500ce 0x216c1ee422981d2 0x6242b38565044a) (w 0x1d440b7822705d6 0x1bfc45d82bf05a6 0x9fc27b83611ab2 0xcec0f682bd05e6))) (q (q (w 0x53c0328305067e 0x79c21c81b10452 0x1e9440987c500ce 0x11fc2cc41b1815e) (w 0x17641ba83f503ae 0x97c48884911046 0x21342178890844b 0x3e211dc65b0d12)) (q (w 0x1594412885b00ba 0x27b40c481970ace 0x96412e8239044e 0x9fc09086710ee6) (w 0x356427b82f30dfe 0x13f4282823b0676 0xaf42a88827044a 0x1f140f384390452)))) (q (q (q (w 0x2bc3d281b11026 0x208c4db8067060a 0xcec1b088bb018e 0x89427e85050476) (w 0x10e432d8229057a 0x1e9403381e7060a 0x1f144138551015e 0x20240d3405d9026)) (q (w 0x4dc38540678cba 0x1e9408686c70d46 0x98410d806500ce 0x1b541f486df0cea) (w 0xa0c6218cab0e76 0x209c2a88361054e 0x13dc32d805d0fc6 0xcfc19d850509fa))) (q (q (w 0x2be40986cd067a 0x1b7c33a826100cd 0x32ac39d86d507d2 0x141427e865b1886) (w 0x254a033c33d067e 0x164c1c082e712ea 0xfd42de857d0b22 0x17642ed88251046)) (q (w 0x17dc40e8ccf19d2 0x196c41380670842 0x2bc18387a509ee 0x1743f185510d9a) (w 0x12145d740679026 0x33a4338874f1006 0x207422185f7199e 0x19c4e088a90e0e))))) (q (q (q (q (w 0x1f8c413833f067a 0x204c282865b00ba 0x154427e85050476 0x1dca033c813104e) (w 0x19dc4888265104e 0xc02057c65b00ce 0xb242b1803d008a 0x1244013837c807b)) (q (w 0x9e32d8677007a 0x70416e837d0921 0x228c2b18216807b 0x3e6511814e818f) (w 0x2bc013803d018d 0xcf435587010e4a 0x19dc1328827067e 0x97c02e87e30cb6))) (q (q (w 0x204c03389110bc2 0xc9c2b1817a804f 0x2134132865b1216 0x2be4138734807b) (w 0x283c64840c784ca 0x5ee2fb89e901a2 0x2e940c4c3e51405 0x2bb40f7817b0922)) (q (w 0xf406389e30626 0x21340b586110bee 0x97c2f080270d12 0x196c03386771222) (w 0x1743f18813104e 0x16640ee80b4804f 0xf634e83f50afa 0xdd401e85db1045)))) (q (q (q (w 0xf62ec80270872 0x18bc321826705e1 0x14fc4d28a8305f2 0x194c01e849101d2) (w 0x241409081f1104a 0x8f419389e315da 0x1743f18813046e 0xc9401384390d3a)) (q (w 0x7ac13280af007b 0x288a033c05d0fc6 0x123445184050382 0x1c0440980670ac6) (w 0x1f8c0f587050d5e 0xf4132882700ba 0x19c43b873480cf 0x1743f1882703d6))) (q (q (w 0xcaa033c265007a 0x1e9409384170e26 0x18a424680e90cca 0x19c48582fd0606) (w 0x10e440987c504ca 0xf601e8325004e 0x196417e81f1016d 0x1f8c01e8673179e)) (q (w 0xf6013843900ba 0x1992033c12111d5 0x19c21c40af821a 0x2de01e84f7004e) (w 0x2884358875d07d1 0xb4439a87a504ba 0x21dc17f89e3015e 0x209c0f781eb016e)))))) (q (q (q (q (q (w 0x10e402e87e30f8a 0x141427e8325004e 0x2de409803d0ce2 0x13dc05b80670605) (w 0xf60138439007a 0x1a5c03384450c79 0x1a7429f834b033e 0x19e09080270872)) (q (w 0x197c06b84850ced 0x7bc35883570e9e 0x3dc0778b6b11a6 0xb2448583531006) (w 0x28842f18174816f 0x19d436680af0f4a 0xf405b806710e2 0x1f8c40987c5104e))) (q (q (w 0xf6013843900ba 0x53c0a686dd1a45 0x288423684850d4e 0x1c1c18b80dc80cf) (w 0x18ac3a786b101aa 0x19d44db85e300ce 0x287422640679442 0x209403386590cd6)) (q (w 0x7bc0f8828505ea 0x19e153833b104e 0x1a82063c9b718c9 0x31c10c86e500d2) (w 0xc0431182d10cea 0x1e941538a2100ce 0x154436680af06ce 0x1743f188130f8a)))) (q (q (q (w 0xcec01384390d3a 0x178c3824067807a 0x113414b87a5082e 0x7c414280e9104a) (w 0x197c180848d03de 0x19ec31186590c42 0x1f1441380670cee 0x1a7402e87e31026)) (q (w 0xf419d80270872 0x19dc3a78aee80cf 0x7bc0f8865f188e 0x2dac469830106ae) (w 0xb2440180f701de 0x1f8c409882700ce 0x26a45d7406780ba 0x228c3a281c1079e))) (q (q (w 0xca42b1870110a6 0xf044d840af83e2 0x17bc42c869313ae 0x187430c82590892) (w 0x209c27b86710e6a 0x1f1432982a70622 0xf419d832506ce 0x31e01384390d3a)) (q (w 0x283407684271709 0x98449a861d0c32 0x2884063873504ca 0xffc05783070f4a) (w 0x20942ba84c1161a 0x7a40f781f1050a 0x1743f18813104e 0xd9c15383650622))))) (q (q (q (q (w 0xf419d8067064a 0x2be01384390d3a 0x1a413086a11549 0x1e945108219042a) (w 0xc0416482d1060e 0xd941b382a7015e 0x204c03383250622 0x10e434e805d0fc6)) (q (w 0x19e01e833b004e 0x2d410c819112ad 0x19c17d805d0fc6 0xc1c3d28367054e) (w 0x1a7401e833b06ca 0x2be36680270872 0xd3443589391465 0x14fc4688697115a))) (q (q (w 0x48434e87c50086 0xaf41868364816b 0x226444a40c78286 0x3bc06d848d09ee) (w 0x19c06387a50aa2 0x1a7401e833b015e 0x204c02e80270872 0x3545a485b881ab)) (q (w 0x19c05780b5018e 0x10e434e803d0676 0x204c02e87e3004e 0x143428a854e804f) (w 0xc046448c3e807b 0x3c45d3405d8592 0x242c19e805c80cf 0x2d5202ec1c1037a)))) (q (q (q (w 0x1e540d540af86b2 0x2d632d85db199e 0x1e5418883bb0e91 0x22bc5658ccf0c32) (w 0x31e32d84031142 0x19ba06acb710f51 0x13dc5cf40dd88ae 0x241a0b5c5d505d2)) (q (w 0x5ae2ed816b064a 0x251c4548abb1181 0x133458b417b8bb6 0xb4c19882f08323) (w 0x6ae2558198832f 0x15cc06e899f0129 0x19145e140958a6e 0xf7402b863306da))) (q (q (w 0xd1a02bc53b07a6 0x1a6a0d8c3a5181a 0x180c2e08d7b0532 0x191432084bd176a) (w 0x6f61d286570976 0x79e2e9834f0855 0x29c2112c1c718e9 0xfb2113c4750992)) (q (w 0x3402114cbb3020e 0x2ecc0cc423988ba 0x72083c107099a 0xe1c00b8c7b0a5e) (w 0x5746bc862f093e 0x11d408384a10c5a 0x7628884cd0472 0x1a1461a87ff0969))))))) (q (q (q (q (q (q (w 0x1704083c12b17d6 0x66664582c682bb 0x189456880b50961 0x278c39a85e704c2) (w 0x205c551831f04be 0x41c2fc812b0b7a 0x206c0cc815d0fc2 0x2d632d82551032)) (q (w 0x9dc29888cb1231 0x1f840f780b50a42 0x6642fb811302ba 0x95440c812b1036) (w 0x57640980b58cb6 0x16e211cc29d15bd 0x18a4236830109da 0x8fc2078892847b))) (q (q (w 0x4ec0ad423f8a6e 0x1b3a03ec07d09a2 0x4ee24684910812 0x208212ac0690435) (w 0x9662408501004e 0x1934176864919e1 0x4563668307022a 0xb6c2de8c871049)) (q (w 0x57c02c81210fc6 0x33c432284770c1a 0x2f2c08a87c5035a 0x57e312823c80b3) (w 0x8f6144828d1215 0x55e3e280ff02ad 0x9ae62b8915129d 0x210413581571025)))) (q (q (q (w 0x2de42ec85db1046 0x2c9441141578592 0x1e2c22981570bd6 0xb0c15f88bb1042) (w 0xd941b0869d054e 0x20ac3e2834b01b2 0x318432f835c81b3 0x9646b380ef01ee)) (q (w 0x315c0ac88130242 0x1b34164880301d2 0x209c01c8091104a 0x22da01cc821064a) (w 0x318433d865f0bb6 0x1a7401c41578cee 0x93c15c836906c2 0x20ac1a580d9048a))) (q (q (w 0x18d44e58a048073 0xd9435d878b0d1e 0x186c49c85d908a6 0x16cc2f786050c32) (w 0x209432985bd0afa 0x4844ae81e903e2 0x1f8c1a587c502b2 0x17641dc40d9854e)) (q (w 0x194c2de857d0b6e 0x7a441281bb16f2 0x864477821b0f16 0x3fc06c8065011a) (w 0x120401388210fc6 0x36601c882b054e 0x916121871d0681 0x359c05b827d0cbe))))) (q (q (q (q (w 0x3641b083251272 0x209c24080271042 0x2dac415834b0f8a 0x2de01c87e30592) (w 0x366155823d0c35 0x204c08784d700b1 0x13ca02cc823016e 0x1c1430f82590e56)) (q (w 0xabc2c48a3f141a 0x70c65f85db0102 0x1f8c4138b6b00b2 0x267202cc2c90072) (w 0x15f403082ed05a6 0x208a030c70b07ea 0x564412806102d6 0x85403281e903e2))) (q (q (w 0xa9c0dd82670436 0x1f141a583610b36 0x16408686cd0fc6 0xbb201cc0391056) (w 0x29443b8405985aa 0xb542cd81e111e2 0xfd408683c70d9a 0x2374075846880c3)) (q (w 0x15e44a485891146 0x43c67840b78592 0x166413c8040849f 0xa94191404183be) (w 0x1f5c0b1819d06be 0x2424417419d89ae 0x25740f88cf7104a 0x56a0efc47508ce)))) (q (q (q (w 0x166401981df0242 0x191402084810bda 0x6741c980b90c9a 0x18ec3208b05040e) (w 0xdbc32686450082 0x10ec21f83a30206 0x16f41f583d5087a 0x183469b84d707ba)) (q (w 0x6760038385035a 0x1040ce85ed0721 0xfac1d1810306de 0x135c1ea86450c9a) (w 0xe140d680070c1a 0x40c28a80188207 0xe1469681ad08ee 0x147434d882a8207))) (q (q (w 0x1b5427387d70a36 0x18740b28c970cda 0x2e415a8183042a 0x321a0b2c7d3064a) (w 0x5941b987910242 0x6ec26b82af0172 0x168466f41658dee 0xca430e861b0b5e)) (q (w 0x1e3415a87d3042a 0x5943f2882f1062 0x17b42cc81bb0042 0x119c320863b0082) (w 0x124c27b84490c1a 0x10dc21080070bfe 0xe14322843508b2 0x64219821f0c9a)))))) (q (q (q (q (q (w 0x40c0d68477081e 0x314c1b8404188ea 0x183426b84930082 0x552020c1ad000e) (w 0x10469641558556 0x10cc00c4041870a 0x170c44d83d90822 0x191426b83850c9a)) (q (w 0x6b4003860d08ee 0x93c08a80410206 0x11e423b80188083 0x40e1d483d68033) (w 0x310448c8ab3185d 0x45607885210256 0x15340b2c639161d 0x6b627b8630833b))) (q (q (w 0x77e2af845119a9 0x34e2103c52113a9 0x12ba10fcae31656 0x147c2f98395131e) (w 0x9ae6c1832e849f 0x153a13cc52118e5 0x17c4639427f88b2 0x77417842838a42)) (q (w 0xa3633e800e8513 0x2d0a14bc23d0d11 0x28ac30b42998a2a 0xaf64ea800e854b) (w 0xb1e04b81170315 0x177410181f301c1 0xa7422281e91672 0x195c56f889d074a)))) (q (q (q (w 0x2e42de857d119a 0x2ce2070c00f0cfa 0x267c26680dd0b56 0xe9432b85bd0afa) (w 0xaf407087e883e7 0x24442018a4681c3 0x196c457851d0a46 0x1f8428087eb001e)) (q (w 0x7cc2f787e50172 0xff2101c0e115be 0x3215ec0f50fda 0xef435e400d81ea) (w 0x12ec3ce876710be 0x2d9431b8139027a 0x2b44da847b04a2 0x15dc5f78bf11a3e))) (q (q (w 0x1f8421084290b4e 0x146426683cd0172 0x80c3f485f101c2 0x17c406386711122) (w 0x140428284dd0fca 0x1f8425480e10fd6 0xb6e10187e90172 0x2e72024c0490919)) (q (w 0x1894024879d0272 0x14a421485ad0b4e 0x146468f80dd09b6 0xcec05c87e10952) (w 0x1f943f586fd0eb6 0xc4419f8705163a 0x1fac2f8840317ea 0x244432d867704ca))))) (q (q (q (q (w 0x80c3f480e105b6 0x109460783f68093 0x22d4024800e81c3 0xe3a024c0b90fc2) (w 0x7d439a42038172 0x7d609389e30606 0x136485804d10ed 0xcda16dc62318c1)) (q (w 0x33cc330851d0c4a 0x2b7c3f485f113aa 0x196c488829d0bc2 0x15fc3f587e3038a) (w 0x19f42a8804909ee 0x21405c87e1001e 0x1dca0e2c0b90fc2 0x244443f88af0bc6))) (q (q (w 0x17c402484f70fd6 0x80c3f181f30fd2 0xbd600781c50fca 0x124289850b0159) (w 0x118217cc1c50fca 0x24442f885e11472 0x1fa427b87eb001e 0x1f8417a80f503e6)) (q (w 0x1084024879d0172 0x1f8c0e287e505f2 0xe2460641f38406 0x115c26181350ece) (w 0x144c28582f90b62 0x1f8c26681f30f6e 0x1240e287e50406 0xdd429940498f6a)))) (q (q (q (w 0x4d43b3808707aa 0x115c2618535075a 0x144c28580ad0b62 0x1243f387b509ee) (w 0xefc68f408789a2 0x2e3c09c815b0116 0x21e5f7808709a2 0x1f940248a970fcd)) (q (w 0x3c05c87e1010e 0x185c2178702801f 0x1cc1ce86b70abe 0x9d40228d4109f2) (w 0x1ce530814d02a6 0x21e2bc85f10c15 0x157c346844b1885 0xadc5308a570fd6))) (q (q (w 0x2e43f080490fce 0xa3451b87ee815b 0x288c6218ca0826b 0x1243f387eb16b6) (w 0x186a0e2c0b90fc2 0x23040e28553026a 0x2b42918b1f06b2 0x1243f387eb056e)) (q (w 0x298414687ef14ae 0x3c3ce80b90fc2 0xbf430982fe815b 0x179c4604135859e) (w 0x12a40438685026a 0x1bcc2fc80490fce 0x1fac05685f70e06 0xa343f78a5714c2))))))))) (q (q (q (q (q (q (q (q (w 0x1ca09ac0b90fc2 0x157c30785870912 0x2b409a891f0aba 0x1f8402487e70fd6) (w 0x2b6007879d0172 0x183c03980f31ad5 0x1cfc313891f0abe 0x298452b861f15ca)) (q (w 0x195c2f785bb03d2 0x1fa4056857701c6 0x1fbc007879d010e 0x1243f384a9051a) (w 0x1ce3f580b90fc2 0x7a4039868505f9 0x195c07185ef0b76 0xa343f780870fd2))) (q (q (w 0x15dc31387eb0952 0x1f8402487e7015a 0x279c3c140738172 0x185c15382b30892) (w 0x310c19f8b810c32 0x1cc34483590956 0x2b430f80e715ca 0x1f9c3f58a5714c2)) (q (w 0x1f8414687ef0092 0x3e007879d0172 0x3c0248a790fcd 0x2442039c28d0fde) (w 0x3c2ac80878c1e 0x2b614687ef00e6 0x1f8405685010ab5 0x15544b240ad8172)))) (q (q (q (w 0x3c03980ad0cfe 0xa343f780490fce 0x1f9c27b825e801f 0x37468f40738092) (w 0x1fa4071c99f015b 0x1cc2ed80c70be2 0x1fbc02487e70fd6 0x3e00787e5051a)) (q (w 0x1632024c0f70685 0x19c4248407384ca 0x2e400788cc826b 0x2e60428026801f) (w 0x16b20e2c30b001d 0xcfc14b41f3962a 0x9d648b83188407 0x1afc2ca80e907f1))) (q (q (w 0x3412146c3890106 0x1a7a14bc77d13ea 0xb041b3819b0a72 0x49c35042b382da) (w 0x11c49d42b78246 0x1bc415b895d18d6 0x32b217ac2f70dca 0x35fa17bc33f1382)) (q (w 0xb2417a42f9874a 0xc1c33e80388617 0x208c12c825e8623 0x20aa12cc30700c2) (w 0x135c38443118622 0x204c183887f064a 0x1a8a189c31104b2 0x1804183806109ee))))) (q (q (q (q (w 0xc4c18882591026 0x8ce119800e80c3 0x3a12cc6cd05d1 0x4cc03041d783ae) (w 0x4ce19c81da80c3 0x1e244fc8d07102d 0xc4e2688d7c83b7 0x4420dbc1b70d9d)) (q (w 0x40402c411183c2 0x40609b8a5080b3 0xc5e1838137802e 0x21440a8ce3103d) (w 0xfd453283610676 0x18418b86d700b2 0x16600583070b36 0x4cc3eb83070589))) (q (q (w 0x1662cd81b300b2 0x4ce317864305d9 0x6cc18382f302d5 0xa7c2cd89dd0376) (w 0x18418382ed07ea 0x60c0c7815880c3 0xc60f286990062 0x99c0188111026d)) (q (w 0xd2c34d800b0df2 0x166c183813309ca 0x2e0a018c06105aa 0xd2c37c8af104ce) (w 0x166c0d983070016 0x2e018806105a6 0x40426c864f002d 0x16403082d5060e)))) (q (q (q (w 0x2e08686cd0016 0x3a018c5270cf1 0x49c6574059845e 0x1860a681530246) (w 0x334277840f0029 0xd7c0c58183150a 0x5f200ac09706b6 0x178454a40cd899e)) (q (w 0x4460158d5a8203 0x11944214133809a 0x112c1cd4137907a 0x5f61f9851682d7) (w 0x1c420c1c6550309 0x151c0de418587e6 0x2562668094831f 0x2c1a0d9c4cf047d))) (q (q (w 0x1c12641bd8d3a 0x8fe00383ca845f 0x6c2126c5cb0ee9 0x1c1b641b189a2) (w 0x6e00d817884cf 0xd8a0bcc5f90c95 0x16f40ff429f8a8a 0xb160e08c5083ff)) (q (w 0x8aa07fc0ff0219 0xafc007410d8666 0xae615c800e8457 0x3a15fc2c3001d) (w 0x170c00742c38b7e 0xbce2e0800e85db 0x3a182c305001d 0x244007408f811e)))))) (q (q (q (q (q (w 0x1de03b800e8123 0x3a03fc07f001d 0x80400741d583aa 0x74e0e9800e8403) (w 0x3a0ecc1d9001d 0x8c400740898112 0x3e116800e8463 0x792102c20b0409)) (q (w 0x82c0f141e58416 0x8b610585c483c7 0xaca105c20b0619 0x2140cc42b3827a) (w 0x164413981e28333 0x8f434541e38b2e 0x70c15e8780860f 0x161409a8a16861b))) (q (q (w 0xc7a09ac0f5057a 0x166215ec853028a 0x176459843178c9a 0x27a463c82188647) (w 0x326064878e865f 0x3c40a7802505c5 0xcce3148aae8663 0xcde247840706f9)) (q (w 0x1ab21a1c3f305e1 0x12fa1a3c4171b4a 0x23021a6c4c5076e 0x140c29185530786) (w 0xe2404e434f8cb6 0x14e4409409d83b2 0x1a5c540869486b3 0x107401b859886b7)))) (q (q (q (w 0x96608d8258806f 0x4ac5d485a312b9 0xb3c20043638c4a 0xc5e318831686d3) (w 0x5a086c5db0219 0xa7421b85ab1676 0x195c56f85bd0afa 0x17f45d9429d874a)) (q (w 0x2d5c286817286db 0x58a0b9c22706da 0x4340878091038a 0x20520b1c041105a) (w 0xdbe07480f518ee 0x17bc3138acd1521 0xe1e0f88ce914d2 0xe3e1d482010b69))) (q (q (w 0xb0c2be81d912c5 0x71404881608723 0x2c26b816282c3 0xb44514163902a) (w 0x2d1c122402f805e 0xb121cec5db0516 0xb164518803064e 0xe8e25984290961)) (q (w 0x20620b1c08502c5 0x24418943ab9976 0x6cc2a74313838a 0x8ac12b41838306) (w 0x1a5c1b386670c0a 0x74c4a241b38d2a 0x199c2a7860504ae 0x1a540e886970c5e))))) (q (q (q (q (w 0x153a0e8c57d000e 0xc820e9c5750982 0x8ca190c53f09a6 0x2082136c26d04e6) (w 0x9742eb427382c6 0xeb6214888884bb 0xede4b68a750a9d 0x13b21dcc4df09c1)) (q (w 0x29c2a743bb8c3e 0x29e40780cb0136 0xa9c11582b904e9 0xae421840cb86c2) (w 0x1b341a583610456 0x124213ac007060a 0x1c40643bd805e 0xf0e2f78a90877f))) (q (q (w 0x13ec28186711689 0xae41a58b90878f 0xd260e2869d0692 0x7321e5c121119d) (w 0x1b94470842f075a 0xadc3588a0717d2 0x1274022812300c2 0x98407a8153029a)) (q (w 0x28f20a6c85f125e 0x153a1d6c4ed005e 0xf9e53a83cf806a 0x30a1f6c0e91661) (w 0x23c1e683db0a16 0xf36266800708c6 0x3a04ec09d002d 0xc4c01c43f983d2)))) (q (q (q (w 0x10060e2867d010a 0x6ec481834b1299 0xa8c4b944058466 0x8ac15c82571296) (w 0x1c1a5854b080a 0xb0400b44098caa 0x107603f8089082f 0x3a204c2ed0812)) (q (w 0x23140cf81d90536 0xe041eb83dd096e 0x5a1eec2ed0a9e 0x25b41eb813f0712) (w 0x152c17683dd073e 0x240c08f89b8873f 0x103c2ca81bb03b2 0x47e20684110826))) (q (q (w 0x7641c4862f0b2d 0x10dc00b869b02ca 0x47c1db854f027e 0x47e2a582ed0caa) (w 0xafc53f80a7002d 0xae41af89c287bb 0x47c1ee839f0456 0xd2c2a582c1053e)) (q (w 0x100400384090caa 0x176c598411f883a 0x2ab416e8b3086bf 0xe7e3d484990bb6) (w 0x68459881350f1d 0x114c545413581ea 0x3d40a6849d00c2 0x9fe22f827e829b))))))) (q (q (q (q (q (q (w 0x53409a808f07ba 0xd2c160829f073e 0x3d41af41358caa 0x4d609a87ab106e) (w 0x176c0bd85f30b8d 0x39c1f886b5064e 0x1ae43d3882d1006 0x47c09a8831105e)) (q (w 0x189435a411f8802 0x7a44858ceb1492 0x1e2c15f808f001e 0x53413081bb0342) (w 0x209407a885f125e 0x19f404287a5104e 0x2d5209ac11f0802 0x2924527814d864e))) (q (q (w 0x39c02483f10d6a 0x209c412882310be 0x4d417680850f4a 0x19f408f82c90996) (w 0x25401340498802 0x126024869d010a 0x280c30f83971479 0x20ec33d86770bc2)) (q (w 0x8ca08fc501127a 0x9d209ac2bf011e 0x23c20240498092 0x18620bdc2ed057e) (w 0x19c45aa8a5b1266 0xabc16f80f10652 0xa7e16488a312de 0x1564229849d00c1)))) (q (q (q (w 0x200c6898329078e 0x128c0fc85ac80c3 0x14b42f980e10852 0xeda1afc2c917d2) (w 0x62a1cbc09b0696 0x257409083970496 0xafc047800f03d2 0x3a416e835f0f12)) (q (w 0x140c14f81bb00c2 0x1c33e84f709f6 0xbb4254857f1036 0x822125c0491032) (w 0x48413e819f0146 0x7a4485895d1492 0x6ec590800f0696 0x206c33e88031146))) (q (q (w 0x3e04782bf0092 0x318433b83bb0945 0x72c1db42098592 0x16b448583930676) (w 0xd7411e81f70242 0x3ac104832716aa 0x1e24047800f01e2 0x1e8c1258a0718c2)) (q (w 0xbb42bf881b0626 0x12440c82c9102a 0x296c27d8318801f 0x178c2f0830f1ade) (w 0x245c49c82570c36 0xae42298b790696 0x10143c482a70456 0x1c04881c502f6))))) (q (q (q (q (w 0x72e024881905da 0x1842aa80eb04d5 0x822030c12b0e8e 0xa140308c611492) (w 0xb5c0958ce10602 0x206c33e81cb0f46 0x12440c82c90afe 0x12440a800f1026)) (q (w 0x1860038348801f 0x228c6898329116d 0x28ec66441cb9006 0x31840a6424b8772) (w 0x72c075824b0412 0xcc414283950b4a 0x338447f83630602 0x1e8c04a88130256))) (q (q (w 0x206440d82c900c2 0x3c34e85510afe 0xe7417f400f8092 0xbc5a387010f7e) (w 0x204c54c85db0516 0xb2440d867d0626 0x3c40b85790d6a 0x2d52030c0491032)) (q (w 0x176c1ce8b47149e 0x71c0e4814d8592 0xb2435a84ed016e 0x205c2bc881b0cfa) (w 0x206403087a3001e 0x140c508400f8092 0x19ec19280ca8093 0x3e007827480c3)))) (q (q (q (w 0x153a05bc2730f4d 0x13445ab818f11ae 0x32e1d282f30122 0x17ec23e805306e1) (w 0x267c1d282f913ca 0x8420b41c7899a 0x82601782f48393 0x5c14d81d90519)) (q (w 0x15f45da82c1033e 0x152c44e820105e6 0xc0417e81210676 0xb24280889d03d2) (w 0x12442ed82088497 0xb2428080f51662 0x1674125839f0413 0x722125c00f0196))) (q (q (w 0x15fc44e82f50402 0x2eba0e4c2c90b3a 0x24d454c88df0906 0x72441685db01ce) (w 0x32c12587a70d72 0x34c00b40e7801e 0xea448b82571272 0x16dc11582b903b2)) (q (w 0x15f4329823100b2 0x714042803880b3 0x21410487a48073 0x1ae4619882081a7) (w 0x39c01c80d30f4e 0xe6007859d0cfa 0x71a073c0f51661 0x2e40e3c00705e6)))))) (q (q (q (q (q (w 0x5a01cc00f0072 0x9d2044c07f0112 0x4fc63440398072 0x1de1d8820100ee) (w 0x3a0e3c1c7001d 0x88c59240cb8196 0x344c3768261039a 0x334c35688a31006)) (q (w 0xe740e541c9942a 0x5dc43b80fb083e 0x5de36286f50f7e 0x33542aa85e100c1) (w 0x18462c81c880c3 0xb2433e817703be 0x16440b406188a6 0x3a45ba89ad0402))) (q (q (w 0x184010888302b2 0x206c329859d0696 0x1c16481c50286 0xe4048800f05e6) (w 0x25740978a9a80b3 0x283456889bb17e6 0x6ec0f485db1146 0x5ec09a8231102e)) (q (w 0x71402c8789057e 0xe4048800f05e6 0xe440a80cb1026 0x3a4021809c80b3) (w 0x19c440b81cb0946 0x38430b82ad0bb6 0x13ec296842f07ee 0x114c5038be908a2)))) (q (q (q (w 0x12a4164881b0342 0x257401d83f88087 0x153c49c81211666 0x31422f80a9076e) (w 0xe8400b809714fe 0xd2c17982bf00ee 0x10a030c2c10112 0x1843c481a1093a)) (q (w 0x19f417982c10112 0x1643d1800f000e 0x231a021c039102a 0x18842aa867718aa) (w 0xb641408c5902a2 0x3ac4ae828518be 0x30cc0958ce101e2 0x1e8c16480431026))) (q (q (w 0x3c2ce867d00b2 0x10e01c88151036 0x2694464880b0365 0x1a74329853f0696) (w 0x10c0078007038a 0x1860e3804280b3 0x205c2ba82c303a1 0x12d428c839d0d3a)) (q (w 0x25741428c5f00a2 0x4ac19d80f101d6 0x1844098ce11866 0x167433e80590f46) (w 0x10c40d800f0ca6 0x1242007c2750072 0x20201cc2e30882 0x2d746758a4905ba))))) (q (q (q (q (w 0xe1a021c50116d6 0x12fc25e86410726 0xddc02140598caa 0x173432a82c90cfa) (w 0x152c1a9833b03e2 0x13446424043801e 0xd2c32a8139119e 0x178451e40618a96)) (q (w 0x1c842488da500ef 0x3d4073806710a6 0x10c28080610f56 0x3692021c2c9001e) (w 0x7040af409781de 0x2760f888a319d6 0x47c0278a5f1491 0x21404e80f70b72))) (q (q (w 0xd4c1648b6b130e 0x2762808097190e 0x19c09380770921 0x25c04e80f501ce) (w 0x209c2808987190e 0x2141648043104a 0xe6a021c00f0cfa 0x55452f87390846)) (q (w 0x48c0938a490d62 0x1843d3885f00ce 0xb241a98c8716d6 0x20c441780850996) (w 0x10e007867d0086 0x186066869d0305 0x1de643812100b1 0x18404ec20b077d)))) (q (q (q (w 0x10c05c8043001e 0x292415582148087 0x2b040214061918e 0x32e10788a2818b) (w 0x359a066c25d1491 0x1b9a070c3270cbe 0x257412285b90556 0x186a077c3571216)) (q (w 0xe2a07bc219170e 0x114c02280710292 0x36410c844b089e 0x242c4ae82450556) (w 0x2dac531809706ae 0xb2433e850101c2 0xeda022c00f1692 0x81407b805f0702))) (q (q (w 0x16f42f7860503d2 0xa9c1d28adf113a 0xc94416834b06c2 0x1e9c35c885f10a6) (w 0x3c062820b008a 0x31404e40458086 0x3ba022c045001e 0x3841648b4916d6)) (q (w 0x19f40a18501012e 0x2140228821104e 0x16f401c405f801e 0x33ac2ec88230c52) (w 0x3d428080e710a6 0x10c410805f0f4a 0x2e4022800f010a 0xcec1e14039808a)))))))) (q (q (q (q (q (q (w 0x10e0f883031976 0x10a022c0390015 0x2f9202fc6550796 0x5204ec017118a) (w 0xb4437540158106 0x1a40a4814b0602 0x1a60f888ef00da 0x227430289d30409)) (q (w 0x3161a5808395be 0x269c6ca865f14b5 0x3be5318a0112ca 0x344027814700e1) (w 0x185465d8ce911de 0x249407789470c1e 0x7c41bb8ceb0916 0x13e229844f0a02))) (q (q (w 0x2564076857f0cd1 0x1eac0528d891586 0x10942278a63009e 0x1954254855d0ac2) (w 0x184448240d18a02 0x51415582b11976 0x7c41bb8ceb00d2 0x1894564852c81df)) (q (w 0x2cc46758ba50bc2 0x18c1cb89fa81ef 0x231409f80790146 0x2bc45418015002e) (w 0x12ac0f3816f140a 0x112c02740638d9a 0x2bb412e8734809f 0x13c0aa834b16ba)))) (q (q (q (w 0x298c32a87ab03e2 0x1404077404f8a02 0x3be25480a50afe 0x119c51e80210139) (w 0x369424887210bc2 0x4d62808b3119d6 0x4d40acc0e900c5 0x12a4052857f000e)) (q (w 0xd2c25581a10f22 0x344027865501de 0x152c0078039008a 0x13e0768b84808b) (w 0x2cc424886150311 0x112c675846b0a02 0x3b6560804481a3 0x181414b8a890409))) (q (q (w 0xd2c44e8adf0bde 0x3be007804501da 0x6fc32f82ab0e69 0x31bc4b28b250cf6) (w 0x298c07787a90bb6 0x3c01c80ed0a02 0x3440ac877c81df 0x1c1a580ef08a6)) (q (w 0x3b601c80ed001e 0x3b405280c50089 0x152c01c800f0952 0x45c4f882f0808b) (w 0x276003809c818b 0x13dc0f089651059 0x27408b80c505e2 0x18bc32086430cb2))))) (q (q (q (q (w 0x1b341a5805f0956 0x3c01c882f0caa 0x3be55c80ed808a 0x20b45b485ef0689) (w 0x1bc10c81e9113a 0x45e1d28655056a 0x1bfc09f89f3076d 0x45c3c6806380c6)) (q (w 0xd2c3d38039000e 0x3c02280ed01de 0x19046bf40458a96 0x14dc43380430726) (w 0x10e29b80590242 0x1661fa83390511 0x252076c34b06b5 0x1c2a022c0450d3a))) (q (q (w 0xe0c2a740958dfe 0x63c0d8823f16ae 0x252077c4d1074a 0x112c02740958d9a) (w 0x2b0c2ae856101ee 0x15fc33e8a6112b2 0x14040078085014a 0x1a40a4895e822f)) (q (w 0x3da034c1f111de 0x18442ad8cbb028a 0xaac15889050c2a 0x15fc280811700d2) (w 0x209418887a5014a 0x208441380390cfa 0x1a60078085008a 0x2a74225804f01a1)))) (q (q (q (w 0x13e53089591586 0x1bfc00b82d500b1 0x16dc30283a90862 0x16f435e86530b66) (w 0x6ec3d040598afa 0x3de10c82150296 0xdd410b814b0921 0x17642c985910376)) (q (w 0x3dc15582b1120a 0x13c2de805903d2 0x15fc1fa857d0a02 0x1a418887a5014a) (w 0xe4003867d1042 0x1140078085104e 0x76a01cc0450172 0x2d5c0ff854f08be))) (q (q (w 0xe940c7823f1ad2 0x134403b881901de 0x205433e800b1642 0x4a022c00f0072) (w 0x165c2c8803b0832 0xd34262809d0782 0x18fc3208659076e 0x1dc02f81210c5e)) (q (w 0x2c8432a8819190e 0x3c160834b0cfa 0x19f459080830072 0x4e01c800f0696) (w 0x25640918a9b0f79 0xc7c2ed88530092 0x206c0098817057a 0x205402287a3001e)))))) (q (q (q (q (w 0x18c3c440138072 0x2c840038a4d0077 0x1e8c009834b0cfa 0xe40078815008a) (w 0x51c372877e8093 0xea02cc925056e 0x7c40248059124e 0x2c842bf80071032)) (q (w 0x4c052834b0cfa 0x205402287a30952 0x153a01dc039001e 0x4fc02a8b7703fa) (w 0x15f43018605040a 0xe9456f889d0b7a 0x4c05283f50076 0x3c40a80450f46))) (q (q (w 0xd9a009c4a90072 0x19046b9403b8d9a 0x1334021881905f2 0x4e00780390026) (w 0x200a021c21f07a1 0x334096806b0d86 0x29ec1a98c8711de 0x44416240458592)) (q (w 0x7a45f9895d042a 0x194c2be85bd0b66 0x206c33e80451032 0x17bc06c82c914f6) (w 0x4c409800f0c36 0x27e40ed84530072 0xe440a81430f12 0x1b0c1624045801e)))) (w 0x24c2c914f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17614299400529598587940015374877212676),(3,163),(4,1941645),(5,1253428),(6,387356301359226901),(7,17114497064),(8,1040455223477985427),(9,17114521812),(10,1157526818993086597),(11,9798992004),(12,117112150016204),(13,1148539960636350516),(14,15101255893),(15,16778747956),(19,123709421158486),(23,4630945797),(24,2576128491969815601956484855357484),(25,139649050722388),(26,1148531717184864401),(27,73752924623204367513788549),(28,17114497109),(29,140750240481332),(30,14832804046),(31,65287639629436765950222345),(32,15369674905),(33,32040113279980280173821977),(34,9408848400466903695413),(36,2150150844943310495073391423406084),(37,14430101657),(38,4161183751),(39,32040224005498310890881049),(41,70126220915314025257164935),(43,574473397201542205998965735476),(44,30225064136417872282050581),(45,262471096758649569837196713990),(46,38387305721221425511309337),(48,38085074311364760010301476),(51,238718270792998917),(56,885524789128048197636),(57,55529901105197),(58,125354057506916),(61,9076811514592278274198),(62,118207768854663),(63,9195020328),(64,27490945146916),(66,712789),(67,69826438201425),(68,9799016488),(69,123709488152729),(71,9731907624),(72,10268778536),(74,125906430509108),(75,50583239565331),(79,986405426315788420),(80,1216014784571498502),(82,8412152194057900466201),(83,8043717261626612711559),(86,123709823860951),(87,21103725760616361179331863404202835972),(89,314473646127077422996446945300),(90,954832945830068249),(91,123159664394264),(92,123709421158485),(97,8302034752147771941026),(98,9003002003254322176052),(99,69826371223658),(100,125354191388688),(101,238713322856415241),(103,4021845122214286106644),(104,436895898535272468),(105,64683139619001562560897064),(106,1026904282488078360),(107,6577340475),(108,43984022265897),(110,15101280465),(111,999896434928132238),(112,53332018683957),(113,127008694304983),(115,486442091774648345),(118,77380661402826375878246562),(123,40546099102817387700373426126262116377),(124,1787942797303676932),(126,2576128490155873416163086091894830),(127,84122639540309),(128,69825901232205),(129,8560329696077518274695),(130,10000425012),(131,8560329651541592694809),(132,117107988783156),(133,572015433571016757),(134,972894624278814761),(136,3099219650765100589062),(137,572018181410177049),(138,38386973832957083273863189),(140,14899929301),(141,14295408692),(142,117107988668468),(143,31133529640787340284805124),(148,69825162895412),(152,10256777048638680662034),(153,25389729846883475479781397),(155,1144040764491153476),(157,21103705478203434309998731612249063444),(166,2555846084482005310131294825553924),(170,56630217924649),(171,2150163217090148449205513728860164),(174,963886877013344281),(176,118757524684840),(177,123155570753623),(178,1148548762098712766),(181,12027714032506918985734),(185,9408825884671951413410),(186,3910988990995329368068),(188,572018182886998074),(190,959370085729984564),(191,972878684850675844),(192,38387305905895951288598572),(194,990910679573217332),(198,25389360857959355314749446),(200,8560329705424642769032),(201,14295408774),(202,120410818969748),(203,1098981124422664244),(204,69826371207255),(206,1148548762098589886),(209,490926998093725742),(210,418881500093194260),(212,9003056068993060839620),(213,123709487611956),(214,1022434226556010589),(215,127008022667411),(218,9076811514592278274183),(219,21103644608691702647850617573237686296),(220,8188035149),(222,140202833543330),(226,12416393256),(229,32040223807318486742630404),(230,10773348923201055662084),(231,10773348927599370608644),(233,9445881510652964077758),(234,90718635196456),(235,125905154768936),(236,125905155432488),(238,125905692565556),(240,125905155432500),(241,604184865318429929678664278057),(242,1026915284114505769),(243,77077212084469148891095092),(246,572007734439215150),(249,67103352950386161659199511),(250,32038821890800980639031303),(253,10847144907794660253702),(257,69827176079407),(258,95668719894569),(259,69825901371479),(261,101715026550825),(265,77077544251975361669415054),(270,47833453936665),(272,67073766473773),(274,56631627259949),(275,140202162692303),(276,66498890031623878579757190),(277,11879686184),(278,128108541542441),(279,1031448024625938645),(281,8560118009300698333224),(284,1144041314314805454),(285,38387305914903150744666174),(286,7449518127),(289,1806001728584532012),(290,4649056922773817245740),(291,140202833838288),(292,28412966872742469168177156),(294,38085258954455229361668140),(295,56631359103055),(296,137454054760658),(297,14942295096402295554124),(298,216195324518277127),(299,102266259734690),(300,117110337732660),(301,5369077797),(302,5369208877),(303,8523653212),(305,490925348289355796),(307,70126147164364874680680500),(309,262472607989503870795010686982),(310,8744801627218558124072),(311,123709958037712),(313,123159664861280),(314,17113186344),(315,67076719624269),(316,572017632325853206),(319,14631444625),(320,47834259169287),(321,572013784035155990),(323,3355828239),(325,6778429485),(327,69825900986415),(329,38387305919408949663744053),(330,64986773364256134277496966),(331,5608458777233694466072),(332,959379433189441681),(334,9371986446866953461906),(335,262474421599855458441301884953),(336,1031445275242299539),(337,16040902799),(338,15053038619486747107418),(340,55528894357545),(343,3959857188),(345,968378386107203731),(348,11879702568),(349,1769943792292634630),(351,11879456808),(354,32039744191972570361397266),(355,990895281846394932),(357,572015433101312052),(361,12550823988),(363,311992930234601796978616999961),(364,47830433603591),(365,67626139557933),(371,101715899752500),(372,846777896022474804),(373,9002857885867223318580),(374,15638241320),(375,26297235908859489956184068),(376,9002857882567748780084),(377,15638257704),(379,1819524075560099893),(386,12415565864),(387,56631425933359),(388,722987208043732520057752944644),(389,30831298131822893934518276),(390,3726625137997465722900),(393,14429659176),(394,114358941220999),(395,71335072956957909446852756),(398,6174498869),(399,3911164636328599166998),(400,140754602959061),(401,130298638147604),(406,103366441558065),(407,25389360889486201973784584),(408,238718269719232517),(409,30226281675577079130800132),(410,69825297252399),(411,97926681156481205154250756),(417,7859159749997756579892),(419,14942277077601376845828),(423,314468810091802620895091441708),(425,56629010014249),(427,32038674240281149647765508),(428,1013432525932642388),(433,463925193283641369),(436,122106193754026809466961979),(437,22542538711057),(438,118761551675525),(439,69219268282609242130817045),(441,972861642219094162),(445,1459233355115044868),(454,123709353992340),(455,1071984270166253608),(456,1040457422299242536),(460,262474421489161483201370275844),(462,4649056943664873775150),(464,140203236384913),(465,47834259382294),(469,8486457097506173296662),(470,255045874854182852314047856658),(473,1035945575865442447),(474,549493036447866899),(476,53882311630898),(478,414377898519199749),(482,69825901346857),(484,8117540287063730061449),(486,8560302682177610588200),(487,9408821374473576038545),(496,67103352950410354069995654),(498,37936372719621),(499,1148530067917422737),(500,1837526928123871308),(502,81920864821333),(503,103363959160884),(505,16443416628),(506,16443547700),(509,14462679743887972073488),(510,414377898519330841),(513,8188182605),(525,529901207450701262485959352462),(534,139652204838999),(540,139652339761278),(554,69822545502228),(562,6913040452),(567,262470492037476325644151463942),(569,14351972260597132320786),(575,1022420481855488052),(579,4685936918815998025753),(586,6789068407401813286964),(589,1787975236655292420),(590,29139205824517),(594,125908847075475),(595,9261364524272049627284),(597,14429610036),(598,4990047236500343779694527425953814),(604,32039855012066195602448388),(606,999917878962077846),(609,123709488226454),(613,123159664394325),(628,990909028627521670),(629,2576168109073350389668759342628908),(630,56631425908743),(632,1098999269854716038),(634,123709890871429),(644,125909182669013),(658,69825095983126),(661,828743702075375668),(664,53332421566486),(672,604171564735598769665130831893),(679,14631420108),(692,537330057055063101275280343176),(695,9445687830021000298512),(701,213861857525859),(709,1144031413340717108),(711,463918595072925721),(714,1062977070777794724),(719,69827176529967),(728,981902929958592674),(742,7181492262),(744,1153022670549426228),(751,120956615032884),(755,69825767161901),(756,8449626711987856973876),(765,8560302679978654875781),(772,3911124108879755132932),(774,950348592085876873),(803,53332421566544),(808,1112492474402897972),(814,15091224628078475214873),(832,9445876983410548113534),(833,1787963140483522564),(840,262460819708447091989726568469),(848,213856219611140),(850,216055242866692),(851,218254266122244),(852,32038748090314436808876057),(853,1751958533056086060),(854,222652312633348),(856,224851335888900),(857,1026944425064693846),(858,6913015855),(864,3318031),(866,3252501),(869,5369339952),(870,1548340),(874,490941842641600558),(875,959370087072161844),(877,4649056921673768730646),(880,3318049),(881,3350817),(884,3252517),(887,3350821),(890,3252519),(893,959348643239198744),(894,1769972931565568044),(895,10000318516),(896,1783483730447679532),(897,1769972933713313868),(898,1819512527466643500),(899,1842030525603495980),(902,118761551667353),(906,7248248883),(907,8560329696077518348423),(909,22542404427784),(912,22541666254855),(916,3252549),(917,3318085),(921,3252551),(922,3910984495093021786156),(923,3318087),(925,1806001730732277836),(926,1824016129241759820),(927,1783483732595425356),(928,14647120165776485146642),(929,14757800630218742456338),(930,218259904036963),(931,6912925703),(935,224307217989731),(938,2576128491969631107489202193252398),(942,7248404528),(943,1031445275242807444),(944,8523395679932774629508),(946,80273342496875),(953,4685950410921437724716),(956,684627416702812184),(957,51683154108442),(960,486444288650321940),(983,52232909922372),(985,6778691661),(991,218258896773124),(997,1040449725516685462),(1001,50581561843748),(1003,12819202210),(1007,3099323249499515797510),(1025,4026966036),(1028,22542404493329),(1032,112711754195080),(1038,8523472967),(1044,69824827506767),(1062,8523595838),(1065,55528894308372),(1067,972894629849669768),(1070,990889235673391244),(1071,46733271146521),(1074,797226204553945230),(1078,47830903496724),(1082,51682885394454),(1083,4161183766),(1087,8523579452),(1089,954847243776589908),(1091,140749837828258),(1093,117661972496408),(1096,32040076422541273759072332),(1099,119307280056404),(1102,127008962699430),(1103,1040450275608510614),(1104,8523726942),(1105,3557064724),(1109,9003002018649834406093),(1111,8523726910),(1113,122060287959175),(1120,32039854985043497118449708),(1122,968383332164452484),(1123,4649056922774018555943),(1125,32040297760945562395926534),(1129,55529364168745),(1131,1044953874564694152),(1132,1108004270019068039),(1133,118761551667347),(1138,69825498669118),(1140,1153061707440652496),(1143,56628070391816),(1145,118761551667348),(1146,972861642219094161),(1147,972878684850552965),(1148,3763487110844574400551),(1149,1044961022799683748),(1152,9003056068993060798660),(1153,4026966052),(1155,6778486820),(1157,4161183782),(1160,8523710556),(1161,54431530385428),(1164,572010484829044761),(1165,2555846079644826292149080385855510),(1170,22542538678277),(1171,436871705521209361),(1175,46732801245209),(1177,6912614447),(1178,59379802611732),(1179,59380406452284),(1180,12685000866),(1185,69825498636335),(1187,7248502869),(1188,382835108740366361),(1194,1148553160883396798),(1196,22542136057863),(1198,3557081110),(1201,8560320698775009263749),(1204,120960574783635),(1214,8187715629),(1215,1013394038865428625),(1219,56631627259945),(1220,8560262142083107954821),(1228,69827176489054),(1229,990895283725566097),(1231,127008694296791),(1232,144128933447737351),(1233,1153024871049216145),(1238,454892702778163205),(1243,8188108860),(1245,6778552356),(1247,302088200883787143912926838834),(1248,8523259949),(1252,6376087612),(1258,8523669598),(1261,17614360275002762773071305326503018500),(1265,4094124054),(1268,26391030702085),(1271,9003056068993060732965),(1273,13758505095),(1274,684626311486185496),(1276,954842291477291049),(1280,32040223973969267557703684),(1282,102266460979345),(1283,53332488167441),(1286,59380406648868),(1290,6308945939),(1292,50581561843732),(1297,218254736023556),(1298,486439340847964181),(1301,1837526928593731665),(1302,876592),(1311,486444287844851717),(1312,5838979091),(1316,4649056922774018572332),(1318,436871705521192977),(1319,4160954387),(1321,8187912261),(1322,53332421550148),(1325,4095641104608263618604),(1329,876636),(1333,56631627399209),(1339,127008492937429),(1341,47832111587335),(1343,114361021636741),(1345,140754602655920),(1349,876624),(1350,8117495246118244745350),(1356,6778798148),(1359,876604),(1360,8523653180),(1363,3099287203109908037636),(1364,125351506649129),(1371,47833453633555),(1375,262474118076930293647676858374),(1378,59380540940324),(1381,8523710524),(1383,59380540940356),(1385,8523702366),(1387,8523595835),(1388,418872699906048006),(1389,7248552027),(1391,130857387729111),(1396,3099287204209620992004),(1400,7010609527006506008721),(1403,127008023158934),(1405,972895723387936791),(1406,47830433693704),(1407,572024229395554366),(1409,68916741400606921777250320),(1413,12027628455864977121286),(1422,14942434715138039472204),(1425,110621361560689984376537134),(1426,6778650672),(1429,391835709717291015),(1432,59380138156052),(1443,7248240693),(1444,46732801286149),(1450,2150190451166439119284305637031940),(1453,454914145603756037),(1455,51682885181459),(1460,7382802480),(1461,29140413947945),(1468,59380137852945),(1470,1062977070778040533),(1476,1044953874764980293),(1482,262474119257666047147430453287),(1483,69825297277007),(1490,52232909922324),(1495,67076786634805),(1497,120960776315013),(1498,1148545463832297679),(1501,123709823844559),(1513,1153061708313141438),(1514,70125593703468927250366550),(1515,1062977070777933988),(1517,140749837828159),(1524,53332622385169),(1527,15101255815),(1528,123709958062285),(1529,5838782483),(1530,8523669566),(1534,2150190451166549817764247190577173),(1536,1031448024491663508),(1540,127008962683044),(1544,1013431976446263501),(1545,436896995362414609),(1547,936861434247258248),(1550,9076870068535266394247),(1553,1108005919353659542),(1559,38387158331941709458644996),(1561,3763527633344072458260),(1562,51682885287958),(1568,51682885287961),(1569,38387305887874955239481388),(1574,51682885484569),(1575,69823325080296518278488088),(1578,67076383744045),(1580,51682885386247),(1583,30829305680793252013326340),(1584,50581092057133),(1585,47834259144711),(1587,8301994201055266766984),(1591,6778748964),(1595,125908511531156),(1603,56628405936150),(1604,69822545518633),(1605,69826371133527),(1610,53332421533776),(1612,463918593932075033),(1614,14757823148216879308818),(1623,1475820599486753849348),(1628,60480052051990),(1629,60480052076566),(1630,69825901010991),(1631,454892702778335252),(1632,572016533216993321),(1639,69827176529999),(1646,1022421581635739802),(1648,47832916992025),(1649,69825498636350),(1650,59380137795601),(1652,60480052314153),(1653,53332018872340),(1668,6107603012),(1671,69825900912662),(1673,3959857172),(1674,382819713698390024),(1675,32040076255883895471611920),(1676,454917444138770437),(1679,123709823836368),(1682,67077457748045),(1683,1841994790200295428),(1684,15089828503946579197956),(1689,69825901322327),(1692,1842001386330562566),(1699,572013783363690521),(1700,17114554581),(1701,1026937823028871192),(1702,1044953874766004359),(1707,61961359424410016878747654),(1713,125908510662753),(1718,982956429866872753465600450581),(1729,17593863946245),(1731,15053020599040051101772),(1733,999917878962077875),(1740,32947139726638968994431054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2754273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85402ac1c100e1 0x321c0f888ef025a 0x204202fc2c914f6 0x30742a782050522) (w 0x15f42de89550b66 0x2c9430d88170bde 0x12b2031c3a10ca6 0x16f40968a1508e2)) (q (w 0x70440b80490afa 0x1a6164881b0386 0x27a44638a4106ad 0x228c48182af042a) (w 0x86203bc2c916d6 0x1a40f58bf300e2 0x206432980770382 0x29ec40d867d00be))) (q (q (w 0x4c409800f0592 0x704024405f8072 0x321c122812d055e 0x1261648b6b06a6) (w 0xf9c47a809b0ad1 0xc9452488770242 0x1a4451890301d2 0xaac02488190ca6)) (q (w 0x19f4046805f054e 0x11405882c916d6 0x4c40981430696 0x11601c800f1036) (w 0x2bc449c80a90425 0x2dac122830f140a 0x20643c481e903d6 0x3264609833b12ba)))) (q (q (q (w 0x1e8c1058ce10256 0x1c33e82c9008a 0x2054409800f1036 0x79a022c0130072) (w 0x2a024c54502e2 0x15540dc405f808a 0x1b413583990c46 0x163c6208bf30602)) (q (w 0x14c40f8874711de 0x83c5f940698256 0x4ac595815104d6 0x147c6ab854e80e3) (w 0x3a450a8ab70092 0x7bc1078afd065e 0xe840958531000e 0x206c0348819008a))) (q (q (w 0x17c3d18c130f12 0x3c40a80131026 0x19403140778072 0x1dc62082190aae) (w 0x206460987890696 0x17c3d1807100d2 0x206c0098813102a 0x34a2038c00f0072)) (q (w 0x112c2278a2b1196 0x954032806d00c6 0x1a440c80710436 0x206c1a5812b0a62) (w 0x17c3d18c130f12 0x3c40a80131026 0xb3c12240638072 0x5a032c3030602))))) (q (q (q (q (w 0x153c04d89f307de 0xd9c1b083a1002a 0x2bf407486cd0092 0x1940f882111032) (w 0x18c15382ab0562 0x4ac60987890696 0x2054022805f0f46 0x3c40d80070cfa)) (q (w 0x5601c80131026 0x186c224889711d1 0x1a741a58bd30bde 0xe400a85510f46) (w 0x50c10581bc808b 0x3c00a8007008a 0x2574090897e808b 0x200c48180e9041a))) (q (q (w 0x27e41538a83064a 0xe400780450d3a 0x2f6c6704049802a 0x1a7402487a30416) (w 0x204c00a8045054e 0x11600780390026 0x11401c800b0f45 0x1b44f48afc8093)) (q (w 0x3b420a85e880bf 0x194c0e9857d048e 0x186c1d588170892 0x14fc5e985ef16d2) (w 0x1a740958045000e 0x3c00988130092 0x18e19d80150072 0x178c0f8876d1645)))) (q (q (q (w 0x10a402886a5046a 0x313452781750606 0x19f402f8063043a 0x204c095800f1036) (w 0x14602480390026 0x1a74022833b0075 0xee00a8051054e 0x5d41678d171b05)) (q (w 0xad4158803b05fe 0x12409580510556 0x204c00a85511036 0x3e00780390026) (w 0x4e356871f0681 0x5628080cf1661 0x19ca01cc2c916d5 0x1ea201dc67704ca))) (q (q (w 0x3e438040458016 0x231446d85b08093 0x89c264836d02e6 0x14626484bb000e) (w 0x142031ca2312b9 0x152c00784750caa 0x103c11483c880a3 0x2bdc1ec83d300a6)) (q (w 0x1c1bf84c9074a 0x124401786a480a7 0x134098800d0d92 0x1652006c0970592) (w 0x942038c38903b2 0x1de23d807b0c6e 0x1e8a03dc5011031 0xab430d40838a02)))))) (q (q (q (q (q (w 0x26e280881e811b 0x27619383290e01 0xf442e40a99446 0x1c43280c10156) (w 0x336611854e8183 0x1f5a067c00704ad 0x1c44340ed800e 0x3e6003893881df)) (q (w 0x281208bc0071345 0x1c3b04131800e 0x5260038864826b 0x30a0a5c0070c19) (w 0x1c06f40c3800e 0x56600385d081bf 0xd92003c00700ad 0x15e077822b01da))) (q (q (w 0x4020afc1270735 0x40628e8b1d1456 0x148427d850309d5 0xb2448d41718cb6) (w 0x18bc25341738256 0x5ee1da8b5482ef 0xd5a0c1c1a11341 0x62661a8a1515ae)) (q (w 0x3bc02b82b901f1 0x3be26b885680af 0x3b607683511335 0xe620c7c69d0641) (w 0x4ac48c83310a62 0x6c62908b5f0592 0x3720d9ca251419 0x27bc16f41b984a2)))) (q (q (q (w 0x30ca0dec6270aee 0x2afc0314115822a 0x333c39e40638e02 0x176c382850309f6) (w 0x71e32d832704be 0x21dc0b48a230da1 0x2b5c19e831b0a3a 0x3ac481802b0cc6)) (q (w 0x27520b4c2c905c2 0x325423941018202 0x734372857b0c56 0x17dc29186868393) (w 0x74e34f805683a3 0x1a0a0ecc1690d51 0xc746308701048a 0x344c02441db8592))) (q (q (w 0x77e38a82e08093 0x20920f3c1310ef9 0x7220fec84300a2 0x21fc07880eb0ab2) (w 0xb2432d88031206 0x322c41841c99382 0x366418e41ff8b96 0x2afc17e4201968e)) (q (w 0x14441a42059492 0xc9c0b442099042 0x82e1648bfc82d3 0x84e41380511089) (w 0x85e194826303bd 0xd4c47789330489 0xabc09982fe8437 0x2ea099c2c9067a))))) (q (q (q (q (w 0x23205dc60f0c22 0x1274657408d88a6 0x11f4044421d82a6 0x37429c84bb07b6) (w 0xbcc32b84cd133e 0x3740c8421f874a 0x208a0c8c2f3133e 0x5a111c83d00a2)) (q (w 0x153a113c391094a 0x8a62a4854311e6 0x124427f85550301 0xbc24e8a55091e) (w 0x153a0c0c0f50616 0x29dc2a4854300a6 0x2ed4301819c80a7 0x8ae1798052833b))) (q (q (w 0x240c118c1bb17a9 0x8fe0dd8c08846b 0x68415a8453017d 0x32c57e40bf80de) (w 0x10e2065c12b12ba 0xc244a44247801e 0xcda125c0f50666 0x1a84395834701b6)) (q (w 0x3d412586e50dda 0x92e1b7882c81b7 0x14441a801d103d 0x5c03c80a684ab) (w 0x9fc098807994fe 0x325404388a0814f 0x18ac3a08c9d09f6 0x1ba40e687450006)))) (q (q (q (w 0x344c04e8243038e 0x200c45182c908aa 0x209a043c65b0406 0x257212bc83f0456) (w 0x18c0248a23008e 0x986401809d1a26 0x98e2408257010d 0x115404381c70301)) (q (w 0x21e32d82031006 0x6062e480e71035 0x2442043c263010e 0x21344728179069e) (w 0x2a840e44179915e 0x154434f8367064a 0x8a408c41c78cfa 0xafc0e341c98992))) (q (q (w 0x13419d81830f16 0x49c4ae804702a2 0x270412b80630392 0x3c432d820302d2) (w 0x8a604380e901ea 0x11c15f81c702a1 0x60c19d895d0f12 0x604031804d024e)) (q (w 0x27040b482030452 0x21c07880f50cb6 0xef406d4047822a 0x14c40f809b002a) (w 0x49c45182f300a2 0x8f435882a4810f 0x2f542ed89ad15b6 0xbcc10980d31026))))))) (q (q (q (q (q (q (w 0x6ec164804703fa 0x48c10280871146 0x200c10b86db024e 0xb2410981fd1a26) (w 0x14c40f4087808e 0x18a029c2f300a2 0x8c2069c245009a 0xc9c157865f136e)) (q (w 0xca4145823481b7 0x114c15680bc822b 0x62c3c580930342 0x9f414380f90532) (w 0x84c06d811501a6 0xd2c0ce854f007a 0x35240fe82f30592 0x3c402988131056))) (q (q (w 0x7f404380e901ea 0x298c0ed4053808e 0xb6462c81510aaa 0x3ac4ae828518be) (w 0x30cc670812b01e2 0x9fc60b40878592 0x14a047c2bf011e 0x207a023c047010e)) (q (w 0x35242a74053801e 0x4043824087833a 0x2704164828f0e0e 0x22cc3b2409382d2) (w 0xc9428c8bb312d2 0x2b4c0c084c909ee 0x24c4138a63153e 0x153c04787968127)))) (q (q (q (w 0x14642a4854317d2 0x23205ec0510232 0x127410e8b55047a 0xf3a069c2170592) (w 0x34c0d0878b011e 0x2f4415834b1a92 0x48409381230426 0x200c10b8d130db6)) (q (w 0x2f604982130592 0x88c2ec82ed16f9 0x24cc2bb85790c32 0x1ac2069c307047a) (w 0x96c30f8a2b09da 0x2f5a06dc2c90442 0x2d1c11185d905da 0x6ec06d820b029a))) (q (q (w 0x76c28184fb053e 0x3ac078821301a6 0xeb205ec093017a 0x25c24886250bc2) (w 0x33ac073892f002a 0x3c40f809b01ea 0x11c1648093017a 0x148413b81b0802b)) (q (w 0x24e2a8865b03fe 0x173c12083b50025 0x140c237886c8027 0xb5c0ed851f0aaa) (w 0x14c41b18ce10026 0x7dc0fc82c90662 0x4e049812b12ba 0x3152049c5031b0d))))) (q (q (q (q (w 0x4c00a40bd85b6 0x80c1304015808e 0x1274023c2170cb6 0x20840c7882a81a7) (w 0x4d206dc25500a6 0xe9429c80f98bf6 0x20d4415899f099a 0xbcc06d8481001e)) (q (w 0x54069811583fa 0x28405d891081a7 0x32741f184df1142 0x18ac0d3890b0e82) (w 0x1b0437086f503f6 0x401280290e9e 0x1c1438082430006 0x80c02389ad0e0e))) (q (q (w 0x85c32d82c91146 0x11c01780b31a26 0x5408a865b1006 0x7440c400381a6) (w 0x4414e4025904a 0x208411588148023 0xd6407c4047905e 0x744cf83a5099a)) (q (w 0x64128854e8143 0x134c1c68bbb02ee 0x28440980198a22 0x54023802505e6) (w 0xe00180e901ea 0xbec2d6881d0735 0xbdc00083310e6e 0x2fd4164828f0396)))) (q (q (q (w 0x62f880c70bb6 0x12f4012c0770185 0xb2442f86db0242 0x20d441584cd0a72) (w 0x406d8481001e 0x32f40574001842e 0x7412540478592 0x17c44be80468143)) (q (w 0x407580f10cb6 0x3d406d8003002a 0x600a80030002 0xbcc001c1070331) (w 0x5dc0dc4047905e 0x244427b84d30ada 0x149c63186d508ce 0x30bc29280630a32))) (q (q (w 0x4ac101833d02ba 0x25f425482c919c2 0x3d407480470cb6 0x540008c3301e2) (w 0x178412986ec808f 0x5cc4818675039a 0x318c26f862112fa 0xa1462f839d03b6)) (q (w 0xb24670812b12ba 0x3ac07880f5008e 0x11e00a80011866 0x270419e833102f5) (w 0x33840958363197a 0x200a031c65b0592 0x802057c21702e6 0x1d641a0850707be)))))) (q (q (q (q (q (w 0x3d415d8d390e32 0x7dc0ed83b9015e 0xd8c198895d03f2 0x18c1648ce10256) (w 0x600a8001008e 0x347c023c4491515 0x3d449a84f700c7 0x1724413801d1036)) (q (w 0x1464023856c815f 0x21145318ad309ee 0x21440d84d3031e 0x540008831015e) (w 0x14c07480188003 0x26642de8824802b 0x9bc27885191a9a 0x142432680dd0a22))) (q (q (w 0x196c0868823070a 0x11e00e800109a6 0x7a40f8889d1031 0x32fc171881700ba) (w 0x8ea059c2c91036 0x102c56b833d1392 0x196c56586a90cee 0x34e6b6809c8177)) (q (w 0x80c05980bb064e 0x196c40d88131382 0x83c02e40b38aa2 0x24bc05780498092) (w 0x3d410b8b490406 0x4023865b0166 0x3224024892e808f 0x17607a82171692)))) (q (q (q (w 0x13dc0dd85d9062d 0x2be18e82af168e 0x19c18f80a911a5 0x5a406940a98592) (w 0x12445140b383b2 0xb2403389c11912 0x2cc05088208093 0x270464480a90092)) (q (w 0x20c46b188268143 0xc32050c0a11552 0x17440a40a981ea 0x35b4024405d9062) (w 0x1740b481810e02 0x40508c891382 0x26240f14047808e 0x126604857d0b7a))) (q (q (w 0x32244e0833d0d21 0x2aa202ecce10196 0x2b4c27b8519045e 0x2d202ec05d14c6) (w 0x2e5c41440a1810a 0x17405040b38a4e 0x62202ec001008e 0x338409581990d0a)) (q (w 0x25f40ff80cb01e2 0x4023805d0cb6 0x11c07a8014808f 0x130c03b854e802b) (w 0xb2440186db0242 0x10e4266853917e2 0x85c06d8481001e 0x15440238213002a))))) (q (q (q (q (w 0x176203849a802b 0x26ec04e81b301e2 0x70c15485db10a6 0x276c0fe407791a6) (w 0x13ec31382cd1812 0xb840dd81c10bc2 0x85c68981df1432 0x86205ac21305ca)) (q (w 0xd5c155895d028e 0x3c407580af0d52 0xe410980b501d2 0x5ac67440b5870a) (w 0x7f439c823d01b2 0x288c60486b10e02 0x1b6c03381bb0246 0x84c16488a30e42))) (q (q (w 0x1841ab890a80cf 0x19c07880eb05ba 0x1dc11180b5064e 0x19e01c82130902) (w 0x16f4355815503f9 0xdf42ca80d10e4a 0x88c0dd81c106ea 0xc7424885d90bc2)) (q (w 0x3d407380a907fa 0x19c007881f0136 0x84c00a82090072 0x20f200ac0470002) (w 0x3a40654067831e 0x43403385111802 0x214029800109a6 0x10b2033c047002a)))) (q (q (q (w 0x9fc03c40a9801e 0x240c11f882e80f3 0x2a441681731932 0x4c42140b58072) (w 0x2d4019883d1812 0x4e054848100ee 0x1f4c0a2855510e9 0x30205dc2e505be)) (q (w 0x9fc03c83150282 0x3243c78d4900ea 0x2bc1ab895c80eb 0x32c07480eb028a) (w 0x2ec0e08075070a 0xe425480430342 0x120403b80b50026 0x5402380670152))) (q (q (w 0x28ac36540138002 0xe40b9404387d2 0x400a80470026 0x1e4c6a480788027) (w 0x13dc22982a7094a 0x21145458a2d1552 0x2a4009883114c6 0x4023801500ce)) (q (w 0x5b409e83e08003 0x4c03880168027 0x176c3d482ed079a 0x2fbc3d680c70bb2) (w 0x1eac2f88539099a 0x1e9402887b1043e 0x18b445540138002 0x150c46c803d0a9e)))))))) (q (q (q (q (q (q (q (w 0x72408c81930a92 0x1dea00ac4c908ea 0x1b543698b1d02ce 0x25c12185e10e0a) (w 0x2704488820303a2 0x1eb432d850101c2 0x11e3d8803d8002 0x1e9400a87a300a2)) (q (w 0x4e00080130f4e 0x3742878d4d044d 0xe14284864d1202 0x12a444584d30afa) (w 0x19e00082f30026 0x17bc00c838f0325 0x176c0c787b1018e 0x1eb417980670f52))) (q (q (w 0x400984a91116 0x2704201803080cf 0x196c2f889d51a66 0xc600087ad17ea) (w 0x1ec4254818f1115 0x1e9c03387ab0062 0x40a033c0010026 0x6a420c822700fe)) (q (w 0xe1432685911202 0xa4a038c2f30afa 0x43d685210166 0x8f4046877c80ef) (w 0x21c6a48205011e 0x167416482f30f5a 0x403387b10696 0xa0408883a280f3)))) (q (q (q (w 0xb431085030972 0x240c4db867b01aa 0x176c56d87ad1006 0x1e2043c0010f52) (w 0xb243d686db025e 0x1dc04380010026 0x176c1458b4715b6 0x424080710f52)) (q (w 0x1e8a038c01300ce 0x4038800f008e 0x1efc36d404780ce 0x21c35a802f013a) (w 0x15fc2bc822508ca 0x410380850f5a 0x6b40ab402f8592 0x6ec01586b511f6))) (q (q (w 0x200c48181bd01d2 0xe1417682c90f5a 0x19c01787a90c9a 0x11c3d580850f46) (w 0xeca038c0010026 0x6a448083d707d6 0xa8c0b681650112 0x1de176819f0336)) (q (w 0x1e652d808d1181 0x1df403c84530c8d 0x15342a783ff011e 0x1b6c6a4812100ee) (w 0x81c3d8834b0952 0x19340388329064e 0x1ea404287a3070a 0x1eac12782c9005e))))) (q (q (q (q (w 0x1eb40098067008e 0x1eb408540138002 0x1334008402f8002 0x321c57d8ce88023) (w 0x1eac2f88047878a 0x1e8c01787a90022 0x14400e84cd0f62 0x4600087a70026)) (q (w 0x37432683850091 0x134c08687a90a12 0x1e9c008888b0026 0x63c3d8402f8002) (w 0xbc3d580310093 0x1e9c00887a51116 0xf43d140118002 0x1443d88011002a))) (q (q (w 0xbe00087a50002 0x2743c08a3f00b9 0x176c4dd82a918de 0x21400087ad11a6) (w 0x2ba018c013005e 0x1e8c1c28d1301d2 0xf6000802f010a 0x2de42fa86470da9)) (q (w 0x27d43be829708a6 0x106401b818a80bb 0x1934480859103c6 0x1ea42de857d070a) (w 0x240c01880e9064a 0x2143d18c4f1146 0xc6000802f0026 0x8f4040808d00a9)))) (q (q (q (w 0x2fcc01e821b048a 0x7c410383530f52 0x29ec01887ab130e 0x4401780390592) (w 0x600087ad0026 0x714087809118cd 0x41398001004e 0x4418980008023)) (q (w 0x7140bf81608023 0x71404884d911ee 0x46008800102c6 0x50c16f811105c1) (w 0xb2409780138002 0x40a18248805f 0xb2417082df0056 0x2440e280ee8057))) (q (q (w 0x15440e940318002 0x71400781d2806f 0x4401885510002 0x4e402580cc8023) (w 0x14e4012403189a2 0x17c40238010804b 0x153c47a809e807b 0x1344386836d021e)) (q (w 0x11e000804b0272 0xcec0b682950565 0xc9447a807d06e6 0x1ec43f80ff001a) (w 0xf441780471032 0x4e426884a90286 0xfc030400d8002 0xc7408f80ff0436)))))) (q (q (q (q (q (w 0x2d2404d8097017a 0xb241118041103e 0x20d44218353130e 0x1344254800d108a) (w 0x3602880110002 0x214c4168ceb102d 0x3a42338af70022 0x52c46b85bd02b6)) (q (w 0x13440d781390f96 0x432b8031074a 0x94045400d801a 0x409c84d1001a) (w 0x50c0998d12801b 0x43441140258002 0x4400084d70082 0x1340094031801a))) (q (q (w 0xa4a009c2c910ee 0xbec29884b5103a 0x1c0416286a7124a 0x14840ff8025142a) (w 0x154401c8c8919c6 0xf600882c914f6 0x1c6c26b80411605 0x70416280e90046)) (q (w 0x1b6c3df8121025a 0x4401c82c9013a 0x12040188001007a 0xc7428189be8047) (w 0x914238851f0cbe 0x1f7c0158c870a62 0x50c011802f0026 0xb2453d80390002)))) (q (q (q (w 0x1204018803d0022 0x114c5f980548027 0x3640f580810432 0x29ec00081430556) (w 0x2b62011c0110592 0x26ec637839d1482 0x8c00981c310a6 0xf400882c914f6)) (q (w 0x2aa2009c4810062 0x4400080130082 0x1046a580188027 0x1354008810d0286) (w 0x4c000800d04e6 0x17840db8bae8027 0x1c1c48881010e9e 0x1404070810b0e0a))) (q (q (w 0x20ac64480390cb6 0x440a188271026 0x4c0008273001e 0xf440f4023801a) (w 0x41398023010a 0x8e0068013001e 0xae0068013004e 0x1efc1da8c870e89)) (q (w 0x440e08005005f 0x27e2002c7010592 0x844f4888312fe 0x4401580850002) (w 0x8e07480130046 0x228c011802f01f5 0x196c0008143000a 0xe401287010d8a))))) (q (q (q (q (w 0x322401580851036 0x34009800f0872 0x8c1bd40018022 0x40e188531376) (w 0x196c01287010e52 0xac042881b0072 0x4c00784391912 0x153a000c00d0022)) (q (w 0x31da002c1950532 0x6a4003400d8236 0xfd41c284d30b7a 0x962003c0010afa) (w 0x40064011860a 0x4e15c80ce801b 0x8e00081d70021 0x1e92012c47f0b25))) (q (q (w 0x1c3d5402b801a 0x4005802a805f 0x5bc5bc81e68057 0xd9c0c386d5054e) (w 0x46c36684f709f6 0x1a7c56b833b03da 0x1484671894303a2 0x2c32d867d0aa2)) (q (w 0x17c40cc40318002 0x436680048073 0x1e9c01c802e807b 0x2c3d6802b0062) (w 0x7844b1402b8002 0x1bbc0e7402f8002 0x85411b804300d6 0xad402e864711de)))) (q (q (q (w 0x7c43d680b108a6 0x106a01cc001049e 0x2ac01a80df0036 0x352401e827f0a9a) (w 0x6e000834b0236 0x1e9401c80358efa 0x1de201cc7b100a2 0x1df438b86fb0542)) (q (w 0x24042ec841919ca 0x16f401781a90b22 0xe1401c87ab0afa 0x1e9c01183f50afe) (w 0x12400080410056 0x15a015c02b0082 0x4008402f860a 0x246447c8c408023))) (q (q (w 0x2cc290828319c6 0x46c00c40398256 0x2adc1d18b0a807f 0x1ccc353847117e6) (w 0x1cc40af40418256 0x207431386fd0602 0x31c2d685a90bc6 0x2fd42f8833d067e)) (q (w 0x34413882503e2 0x1442c58c768087 0x6c3c540478002 0x7c41b580471056) (w 0x10e0a1804303fa 0x56419282e70009 0xfac2ec878b1596 0x6ec48085911012))))))) (q (q (q (q (q (q (w 0x1c60485bd0d3e 0x10c2be83f5070a 0x433e802b0046 0x4243af4005801a) (w 0x1e2c38b826708f2 0x6a440480510832 0x6ec01989010b22 0x141c28c090b7a)) (q (w 0x12041fa80430afa 0x1600080230056 0x2642238607019d 0x116c055816f075e) (w 0x177c274818b0a7a 0x46c3668511007a 0x9dc5ca400d8002 0x246429081ff0226))) (q (q (w 0x196c095855104f2 0x401f882e807b 0x7fc2de8002807f 0x2cc01e803f000e) (w 0x8c6a3812b0a4a 0x192001c02b000a 0x17342fa80690562 0x1e09581f11976)) (q (w 0x50c421801b0f21 0x10640c5403f8952 0x16f42c889010012 0x46c2be83f5070a) (w 0xfc004c6cd0002 0x140118c13000e 0x1e00080030056 0x1b7201fc0010319)))) (q (q (q (w 0x53c03681a70082 0x2fcc1b5803f10da 0xfe09581f10e8e 0x106421818f105d) (w 0xfc02080010011 0xac00280070902 0x2a9a001c0230006 0x293459581250052)) (q (w 0x68449380bf1012 0x14440c240058002 0x2c3d840078002 0x2c3d240098002) (w 0x400540238002 0xa600780368017 0xb4500812911c9 0x178409d81b70916))) (q (q (w 0x196c48881d10076 0x3c004857f0106 0x400187a30f5a 0x9b4012402b8016) (w 0x75c11983f504d2 0x2143d140258002 0xac001802d8016 0x418280288057)) (q (w 0x27a457440298006 0x415a8a4d124e 0x1ac40368152806f 0xcec0768a4f01d2) (w 0x4fc051814906ce 0x1e242b782c7002e 0x12ac3668959006e 0xcd407e40378002))))) (q (q (q (q (w 0x15542ac884d15ae 0x140c27d8093006e 0x196c0e8881b09ee 0xda201bc00f103e) (w 0x293c45781790e86 0x147458e873b1886 0x244401d82cb0bc2 0x196c25481d1006e)) (q (w 0x15442bf815d0d3e 0xa440d800f103e 0xde01580010006 0xbe34f8001005d) (w 0x1cfc02d83e50d4d 0x2bfc0fa85e10c22 0x1dcc52788e5115e 0x196c43f89110076))) (q (q (w 0xac01b850114c6 0x9ea020c0010052 0x77404c85410646 0xfd41b386810676) (w 0x1b34001800f0f2e 0x7ac39a40438002 0x196407b86770076 0xc3c0b7801f19ba)) (q (w 0x10c153813106aa 0x13c3cb86cd022e 0x104422809b140e 0xfd42bf869f0052) (w 0xac00780370aa2 0x4a00fc0010006 0x1fc1698233004a 0xfd4366809505d6)))) (q (q (q (w 0x418282ed03ae 0x961ba8d088027 0xba2014c00105e1 0x408d402b8002) (w 0x106000811c806f 0xfca021c0010655 0x41fa40478002 0x12e00081e08093)) (q (w 0x1b32026c0010955 0x4052404f8002 0x15e00085de80ab 0x14aa02dc0010ca1) (w 0x439a405d8002 0x1a6000877280cf 0x68a035c0010dad 0x4165406d8002))) (q (q (w 0x1de000817c80e3 0x41203cc0010929 0x437f407b8002 0x1fe000819680fb) (w 0xc12040c0010355 0x40ea40878002 0x23600082748117 0xcba047c0010685)) (q (w 0x402240918002 0x24e00080c4808b 0x1232000c00100b1 0x172c11d4059834a) (w 0x944484095915e 0x7c00587a6804b 0x189402c8890812f 0x33a42d48ba50852)))))) (q (q (q (q (q (w 0x343c00085f1078a 0x100c012400183e2 0xfac21089011142 0x2b7c11c85bd0bde) (w 0x15f432d867d0092 0x25c0098001105e 0xc40a88310952 0x2054265801f0afe)) (q (w 0x3452009c01f0006 0x2c3d140258246 0x32e204bc00300b3 0x944061409983e6) (w 0xa432186491b16 0x13c040807d0096 0x13345f785390092 0x25a024c0130053))) (q (q (w 0x2e4024800302ba 0x4e02480130006 0x20aa024c08502b9 0x58c104404b801e) (w 0x3c3d840978f4e 0xa400788348137 0x91c001801f0026 0x2052001c0130006)) (q (w 0x22c0154013802a 0x7a014c017003f 0xa200bc0170082 0x19f4017401f80fa) (w 0x5e03580168053 0x2c02a80150f45 0x4e00980030052 0x2c240808304bd)))) (q (q (q (w 0x560018055008a 0x160438780d70085 0x5d427187af1446 0xec034884d0476) (w 0x196c43f8b5b0ce6 0x20241fd402f8f66 0x333c0df825d0e06 0x2542ed8aa100d2)) (q (w 0x1ecc32d802f09fa 0x20b4418800b0f4e 0x349a00ac003002a 0x69c037836b004a) (w 0xfa439f86e30cba 0xde44898d18804b 0x4c00a8028805f 0x208402a80288027))) (q (q (w 0x4e00180130046 0xc200ac195014d 0xf2011c0130072 0x1c40cc84fb0bee) (w 0xc24385211072 0x18942f381708053 0x12c44888ccf0b96 0x176c32d85211142)) (q (w 0x8c671833d0052 0x8e00980310256 0x4c01180a10059 0x294c03980668047) (w 0x14944f180298eaa 0x120425480b70256 0x167c5508ccf1062 0x8c41680130bb6))))) (q (q (q (q (w 0x2052016c0030cb6 0x4c011802d010a 0x6601b80188027 0x8e0098085102e) (w 0x792016c5e51a49 0x62c049808f04e2 0xc60018037008e 0x21c027804d003d)) (q (w 0x26201cc01317de 0x7c428c8817098e 0x15442f883c50002 0xc00980451072) (w 0x182419f806c8003 0x8427b887f1222 0x12f409a8121015a 0x13344cf83a50d66))) (q (q (w 0x441b80131072 0x1eaa000c0390006 0x3304009800b01c6 0x412f84f70bb6) (w 0x3cc017403b8072 0xb60168947004a 0x4c00e80e31031 0x4c2a8802c803b)) (q (w 0x7432d85db199e 0x97c27b85db1982 0x18c01c80010076 0x4c000825f09ee) (w 0x5c179838e8003 0x134c0034017810e 0x5c003c0310c92 0xc942f785f1104a)))) (q (q (q (w 0x244456580c709ee 0x176c4138013004e 0x600180011046 0x16200bc0030046) (w 0x400980850032 0x2142a88028803b 0x196c2cf8ccf0026 0xcb2011c0010bb6)) (q (w 0x172c5168689010e 0x278c01140278cb6 0x176c565812b0a4a 0x7401380238002) (w 0x5c2ed8acb064a 0x2140038058803b 0x2a8419280010026 0x1e4a013c25f09ee))) (q (q (w 0x28b441f82b5001a 0x12a400980490046 0x5c01385db1982 0x1a000c001003a) (w 0x42003c04f0a22 0x3600080530066 0x342ed83ed00f1 0xc0008087107a)) (q (w 0x16c0da80dc8023 0x2b141ba81bb07aa 0x6441d381fd026e 0x176c0438089003e) (w 0xc02784cd107a 0x227c42140138002 0x6ec02b8ac501ca 0x1ec02e802b09ee))))))))) (q (q (q (q (w 0x21c027801308fa 0x4266883d0bb6 0x120404282470006 0x40088835001a) (w 0x189c36d400d811a 0x176c49b8a9900e6 0x400440118002 0xc02a82088013)) (q (w 0xd2009c001001a 0x176c04b8ce50016 0x114029800900a2 0x260008003001a) (w 0x2b3c535822d1711 0x5e001800d0b3a 0x402980190011 0x1fc03b80148013))) (q (q (w 0x143cb8037009e 0x14c0238033106a 0x3400080090026 0x20b40028074802b) (w 0x4c254814300a6 0x400680030012 0x17c22784b8800b 0x342ed8b250eba)) (q (w 0x18451f82ee8033 0x8441068afd120e 0xac4155806503de 0x14c42ed80110032) (w 0x66000800d0256 0x249c00c801b0f25 0x4ac254814300a6 0x66000800d0012)))) (q (q (q (w 0x244126847101ad 0x440f581bf0b06 0x202457e8b690eba 0x4ac03782b506d6) (w 0x4600680010bb6 0xfc008801b0f19 0x50c02980191062 0x1400480130952)) (q (w 0x16000800d002a 0x4002800700a5 0x1e2408005801a 0x20f2004c4f51519) (w 0x40018007001e 0xdac23187968023 0x12c26681f1002e 0x26c04285db0026))) (q (q (w 0x1c00680010022 0x9200ac0050016 0x1f401080090842 0x14e45f780811822) (w 0x54421899f01ba 0x13342ed8947009e 0x12c02a80130f66 0x26c0088845010a)) (w 0x2c0008005001a 0x1c00780070006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h14 h15 h27 h28 h32 h33 h44 h52 h56 h58 h59 h60 h62 h64 h78 h79 h80 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2754273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4049,(R u1 Z3 1),(R u1 Z3 1)⟩,Z972,(R u37 Z1906 37),Z2832⟩,⟨Z179,(R u21 Z1131 21),Z2117,Z3226⟩,⟨Z488,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u62 Z2341 62),Z3521⟩,⟨(R u78 Z716 78),(R u100 Z1750 100),Z2547,Z3899⟩⟩,⟨⟨⟨Z35,Z4124,Z35,Z35⟩,Z1022,Z1958,(R u57 Z2924 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u85 Z1170 85),Z2166,Z3317⟩,⟨Z512,(R u85 Z1482 85),Z2388,Z3612⟩,⟨Z795,(R u100 Z1797 100),Z2607,Z3927⟩⟩,⟨⟨⟨Z87,Z4149,Z87,Z87⟩,(R u21 Z1057 21),(R u101 Z1998 101),(R u121 Z2940 121)⟩,⟨Z382,(R u96 Z1222 96),Z2220,Z3388⟩,⟨(R Z562 u91 91),(R (R Z1577 u15 15) u32 32),Z2420,Z3666⟩,⟨Z897,(R u100 Z1852 100),(R u100 Z2683 100),Z3996⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1081 21),Z2052,(R u57 Z3117 57)⟩,⟨(R u65 Z437 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3473⟩,⟨(R Z616 u80 80),(R u96 (R Z1653 u80 80) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3757⟩,⟨Z929,(R u37 Z1875 37),(R u62 (R u56 Z2767 56) 62),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4088,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z988 u91 91),(R u37 Z1911 37),(R Z2853 u120 120)⟩,⟨(R u100 Z183 100),(R u21 Z1142 21),Z2135,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z495,Z1434,Z2356,Z3545⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1754 100),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3907⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4128,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1036,(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨(R u79 Z334 79),Z1188,Z2170,Z3322⟩,⟨Z521,(R u62 Z1518 62),(R Z2404 u15 15),Z3635⟩,⟨Z830,(R u100 Z1801 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3932⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1062 85),Z2011,(R u121 Z2944 121)⟩,⟨(R Z403 u80 80),(R u57 (R u27 Z1239 27) 57),(R u100 Z2251 100),Z3424⟩,⟨Z570,(R u96 Z1588 96),(R u79 Z2426 79),Z3690⟩,⟨Z903,(R u100 Z1857 100),(R u37 (R u21 Z2710 21) 37),Z4000⟩⟩,⟨⟨Z149,(R u85 Z1104 85),(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨Z459,Z1335,(R u101 Z2304 101),Z3491⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 (R Z1657 u80 80) 96),Z2472,Z3773⟩,⟨Z936,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2798,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,Z995,(R u101 Z1934 101),(R u56 Z2863 56)⟩,⟨(R u100 Z187 100),(R u85 Z1156 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3258⟩,⟨Z499,(R u21 Z1449 21),(R u78 Z2368 78),Z3602⟩,⟨(R u79 Z764 79),Z1758,Z2588,Z3911⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4135,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1040,(R u37 Z1973 37),(R u121 Z2932 121)⟩,⟨Z353,(R u56 Z1195 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z534 u15 15),(R u78 Z1532 78),Z2411,Z3644⟩,⟨(R u21 (R u1 Z849 1) 21),Z1811,Z2641,Z3939⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1068 85),Z2026,(R u121 Z2982 121)⟩,⟨(R u1 Z408 1),(R u57 (R u27 Z1251 27) 57),(R u100 Z2258 100),Z3445⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 Z1633 96),Z2435,Z3701⟩,⟨Z920,(R u100 Z1864 100),(R u101 (R u85 Z2736 85) 101),Z4004⟩⟩,⟨⟨(R Z163 u36 36),(R u85 Z1108 85),(R u57 Z2080 57),(R u62 Z3178 62)⟩,⟨Z473,Z1339,(R u101 Z2313 101),Z3498⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1703 65) 101),(R Z2485 u80 80),Z3823⟩,⟨(R u27 Z945 27),(R u101 Z1892 101),(R u56 Z2811 56),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4117,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨(R u78 Z287 78),(R u85 Z1166 85),Z2159,Z3262⟩,⟨(R u78 Z503 78),(R u21 Z1462 21),Z2382,Z3608⟩,⟨(R (R u79 Z772 79) u80 80),Z1785,Z2592,Z3920⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1048 21),(R u101 Z1988 101),(R u121 Z2936 121)⟩,⟨(R Z375 u136 136),(R u96 Z1213 96),Z2206,Z3357⟩,⟨(R u79 Z545 79),(R u78 Z1543 78),(R u79 Z2415 79),Z3651⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1848 100),Z2645,Z3984⟩⟩,⟨⟨(R u65 Z125 65),Z1076,(R u100 Z2044 100),Z3105⟩,⟨(R u1 Z420 1),(R Z1282 u91 91),(R u100 Z2267 100),Z3469⟩,⟨(R Z612 u80 80),(R u96 Z1643 96),Z2450,Z3749⟩,⟨Z925,(R u100 Z1868 100),Z2753,Z4015⟩⟩,⟨⟨(R u100 Z174 100),(R u85 Z1112 85),(R u121 Z2100 121),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R Z480 u14 14),(R u27 Z1355 27),Z2330,Z3505⟩,⟨(R u78 Z704 78),Z1732,(R u57 Z2490 57),Z3866⟩,⟨(R u27 Z956 27),(R u101 Z1898 101),(R u56 Z2815 56),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4082,(R u1 Z5 1),(R u1 Z5 1)⟩,Z981,(R u37 Z1907 37),Z2849⟩,⟨(R u100 Z180 100),(R u21 Z1133 21),Z2122,Z3227⟩,⟨Z489,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u62 Z2343 62),Z3522⟩,⟨(R (R u78 Z718 78) u80 80),(R u100 Z1751 100),Z2551,Z3900⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4125,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1026,(R u37 Z1959 37),(R u57 Z2925 57)⟩,⟨(R u79 Z331 79),(R u85 Z1171 85),Z2167,Z3318⟩,⟨(R u27 Z515 27),Z1496,Z2390,Z3613⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u100 Z1798 100),Z2610,Z3929⟩⟩,⟨⟨⟨Z88,Z4153,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨Z389,(R u96 Z1225 96),Z2221,Z3412⟩,⟨Z565,(R u96 (R u79 Z1582 79) 96),(R u79 Z2421 79),Z3668⟩,⟨Z898,(R u100 Z1853 100),(R u100 Z2689 100),Z3997⟩⟩,⟨⟨Z139,(R u21 Z1083 21),(R u100 Z2055 100),(R u57 Z3118 57)⟩,⟨(R u65 Z440 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3475⟩,⟨(R Z617 u80 80),(R u96 Z1654 96),Z2462,Z3765⟩,⟨Z930,(R u37 Z1879 37),(R u62 (R u56 Z2768 56) 62),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4090,(R u1 Z15 1),(R u1 Z15 1)⟩,Z989,(R u37 Z1913 37),(R Z2855 u120 120)⟩,⟨Z184,(R u21 Z1143 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z496 78),(R u96 Z1437 96),(R u78 Z2359 78),Z3546⟩,⟨(R (R u78 Z723 78) u80 80),Z1755,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3908⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1037,(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z335 79),(R u56 Z1189 56),Z2181,Z3323⟩,⟨(R u27 Z522 27),(R (R Z1521 u14 14) u32 32),(R Z2406 u15 15),Z3639⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3933⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1064 85),(R u56 Z2019 56),(R u121 Z2945 121)⟩,⟨(R Z404 u80 80),(R u57 Z1242 57),Z2253,Z3427⟩,⟨Z576,(R u96 (R u79 Z1589 79) 96),(R u79 Z2427 79),Z3691⟩,⟨Z904,(R u100 Z1858 100),(R u37 (R u21 Z2716 21) 37),Z4001⟩⟩,⟨⟨Z153,(R u85 Z1105 85),(R u57 Z2070 57),(R u62 Z3166 62)⟩,⟨Z462,Z1336,(R u101 Z2307 101),Z3493⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R Z1658 u80 80) 96),Z2473,Z3774⟩,⟨(R u27 Z941 27),(R u101 Z1889 101),(R (R Z2801 u120 120) u126 126),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R u101 Z1935 101),(R u56 Z2869 56)⟩,⟨Z247,(R u85 Z1157 85),Z2150,Z3259⟩,⟨Z500,(R u21 Z1452 21),(R u78 Z2370 78),Z3603⟩,⟨(R u79 Z765 79),Z1765,Z2589,Z3912⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4136,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1041,(R u101 Z1985 101),(R u121 Z2933 121)⟩,⟨Z370,(R u56 Z1198 56),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u79 Z539 79),(R u96 Z1537 96),(R u79 Z2412 79),Z3645⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,Z2642,Z3981⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1069 85),(R u56 Z2031 56),(R u121 Z3036 121)⟩,⟨(R u1 Z411 1),(R u121 Z1268 121),(R u100 Z2260 100),Z3446⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1634 96),Z2437,Z3703⟩,⟨Z922,(R u100 Z1865 100),(R u101 (R u85 Z2742 85) 101),Z4006⟩⟩,⟨⟨(R Z164 u36 36),(R u85 Z1109 85),(R Z2086 u33 33),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z474,Z1340,(R u101 Z2317 101),Z3500⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1704 65) 101),(R Z2486 u80 80),Z3824⟩,⟨Z946,(R u101 Z1894 101),(R u56 Z2812 56),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4118,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u78 Z288 78),(R u85 Z1167 85),Z2162,Z3263⟩,⟨(R u78 Z504 78),(R Z1470 u157 157),Z2383,Z3609⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z1787 u33 33) u36 36),Z2593,Z3921⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4143,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1049 21),(R u101 Z1995 101),(R u121 Z2937 121)⟩,⟨(R Z376 u136 136),Z1214,Z2217,Z3359⟩,⟨Z547,Z1553,Z2416,Z3661⟩,⟨Z883,(R u100 Z1849 100),Z2646,Z3990⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1077 21),Z2046,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u1 Z421 1),Z1288,Z2276,Z3470⟩,⟨(R Z613 u80 80),(R u96 Z1645 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩,⟨Z926,(R u100 Z1869 100),(R u62 (R u56 Z2764 56) 62),Z4016⟩⟩,⟨⟨Z175,Z1128,(R u121 Z2102 121),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z481 u14 14),(R u27 Z1358 27),(R u62 Z2332 62),Z3506⟩,⟨(R u78 Z705 78),(R (R Z1734 u33 33) u36 36),(R Z2511 u33 33),Z3868⟩,⟨Z959,(R u101 Z1901 101),(R u56 Z2816 56),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z983 u91 91),(R u37 Z1908 37),Z2850⟩,⟨Z181,(R u21 Z1140 21),Z2124,Z3231⟩,⟨(R u78 Z491 78),(R u96 Z1431 96),(R u62 Z2346 62),Z3524⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z1752 100),Z2560,Z3901⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4126,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u37 Z1960 37),(R u57 Z2926 57)⟩,⟨Z332,Z1180,Z2168,Z3319⟩,⟨Z516,Z1500,Z2394,Z3632⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u100 Z1799 100),Z2613,Z3930⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4160,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨(R Z400 u80 80),(R Z1231 u120 120),Z2222,Z3415⟩,⟨Z566,(R u96 Z1583 96),(R u79 Z2424 79),Z3670⟩,⟨Z899,(R u100 Z1854 100),(R (R Z2695 u120 120) u124 124),Z3998⟩⟩,⟨⟨Z141,(R u21 Z1085 21),(R Z2061 u120 120),(R u121 Z3143 121)⟩,⟨(R u65 Z443 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3488⟩,⟨Z618,(R u96 (R Z1655 u80 80) 96),Z2467,Z3767⟩,⟨Z932,(R u37 Z1880 37),(R u62 Z2770 62),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4093,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z990,(R u101 Z1932 101),(R Z2856 u120 120)⟩,⟨(R u100 Z185 100),(R u21 Z1144 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z497 78),(R (R Z1444 u91 91) u124 124),(R u78 Z2362 78),Z3598⟩,⟨(R u79 Z761 79),Z1756,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3909⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4133,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1038,(R u37 Z1971 37),(R u121 Z2930 121)⟩,⟨(R u79 Z343 79),(R u56 Z1192 56),Z2188,Z3325⟩,⟨(R u27 Z528 27),(R u96 Z1527 96),(R Z2408 u15 15),Z3641⟩,⟨(R u21 (R u1 Z842 1) 21),Z1809,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3934⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1065 85),(R u56 Z2021 56),(R u121 Z2980 121)⟩,⟨(R Z405 u80 80),(R u57 Z1245 57),(R u100 Z2254 100),Z3428⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1595 79),(R u79 Z2428 79),Z3696⟩,⟨Z906,(R u100 Z1859 100),(R u37 (R u21 Z2719 21) 37),Z4002⟩⟩,⟨⟨Z155,(R u85 Z1106 85),(R u57 Z2074 57),(R u62 Z3167 62)⟩,⟨Z463,Z1337,(R u101 Z2310 101),Z3495⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1692 65) 101),(R Z2483 u80 80),Z3820⟩,⟨Z943,(R u101 Z1890 101),(R (R Z2803 u120 120) u126 126),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u56 Z2875 56)⟩,⟨(R (R Z272 u5 5) u14 14),(R u85 Z1158 85),Z2155,Z3260⟩,⟨Z501,(R u21 Z1456 21),(R u78 Z2373 78),Z3604⟩,⟨(R u79 Z768 79),Z1782,Z2590,Z3913⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u101 Z1986 101),(R u121 Z2934 121)⟩,⟨Z371,(R u56 Z1201 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3351⟩,⟨Z542,(R u96 (R u78 Z1538 78) 96),Z2413,Z3647⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1845 100),Z2643,Z3982⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1073 85),(R Z2033 u36 36),(R u121 Z3037 121)⟩,⟨(R u1 Z414 1),(R u121 Z1271 121),Z2262,Z3447⟩,⟨Z605,(R u96 Z1637 96),Z2439,Z3742⟩,⟨Z923,(R u100 Z1866 100),(R u101 (R u85 Z2745 85) 101),Z4007⟩⟩,⟨⟨Z172,(R u85 Z1110 85),(R u121 Z2093 121),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z475,(R u27 Z1352 27),Z2325,Z3501⟩,⟨(R u78 Z702 78),Z1712,(R Z2487 u80 80),Z3825⟩,⟨(R u27 Z953 27),(R u101 Z1895 101),(R u56 Z2813 56),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4119,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,(R u101 Z1941 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u78 Z291 78),(R u85 Z1168 85),Z2164,(R u96 Z3300 96)⟩,⟨Z505,(R u85 Z1475 85),Z2385,Z3610⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1788 u33 33) u36 36),Z2594,Z3922⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4147,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),(R u101 Z1996 101),(R u121 Z2938 121)⟩,⟨(R Z377 u136 136),(R u96 Z1216 96),Z2218,Z3372⟩,⟨(R u79 Z551 79),(R u27 Z1566 27),(R u79 Z2417 79),Z3663⟩,⟨Z894,(R u100 Z1850 100),(R u100 Z2676 100),Z3992⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1078 21),(R u100 Z2048 100),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z429 u137 137),Z1305,(R u37 Z2278 37),Z3471⟩,⟨(R Z614 u80 80),(R u96 Z1647 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3754⟩,⟨Z927,(R u100 Z1870 100),(R u56 Z2765 56),Z4017⟩⟩,⟨⟨(R u100 Z176 100),Z1129,(R u121 Z2106 121),Z3211⟩,⟨(R Z484 u14 14),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u62 Z2335 62),Z3517⟩,⟨(R u78 Z706 78),(R (R Z1735 u33 33) u36 36),(R u121 Z2516 121),Z3895⟩,⟨Z968,(R u101 (R Z1904 u69 69) 101),Z2823,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4086,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z986 u91 91),(R u37 Z1910 37),Z2851⟩,⟨(R u100 Z182 100),(R u21 Z1141 21),Z2126,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z492 78),(R u96 Z1432 96),(R Z2351 u14 14),Z3525⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1753 100),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3905⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4127,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1033,(R u37 Z1961 37),(R u57 Z2927 57)⟩,⟨Z333,Z1182,Z2169,Z3321⟩,⟨(R u27 Z520 27),(R u62 Z1507 62),Z2399,Z3633⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u100 Z1800 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3931⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4161,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1061 85),Z2009,(R u121 Z2943 121)⟩,⟨(R Z401 u80 80),Z1235,Z2250,Z3420⟩,⟨Z567,(R u96 (R u79 Z1587 79) 96),Z2425,Z3689⟩,⟨Z901,(R u100 Z1855 100),Z2700,Z3999⟩⟩,⟨⟨Z146,(R u85 Z1103 85),Z2064,(R u121 Z3144 121)⟩,⟨Z455,Z1328,(R Z2299 u173 173),Z3489⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 (R Z1656 u80 80) 96),Z2469,Z3769⟩,⟨Z934,(R u37 Z1885 37),(R u62 Z2771 62),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4094,(R u65 Z19 65),(R u65 Z19 65)⟩,Z992,(R u101 Z1933 101),(R u56 Z2862 56)⟩,⟨(R u100 Z186 100),(R Z1154 u151 151),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3239⟩,⟨(R u78 Z498 78),Z1447,Z2366,Z3601⟩,⟨(R u79 Z763 79),Z1757,Z2583,Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1039,(R u37 Z1972 37),(R u121 Z2931 121)⟩,⟨(R Z349 u69 69),Z1194,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3326⟩,⟨(R u27 Z532 27),(R u96 (R u78 Z1529 78) 96),Z2409,Z3642⟩,⟨(R u21 (R u1 Z847 1) 21),Z1810,Z2640,Z3935⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1066 85),(R u56 Z2025 56),(R u121 Z2981 121)⟩,⟨Z406,(R u57 (R u27 Z1248 27) 57),Z2256,Z3430⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2429,Z3697⟩,⟨Z908,(R u100 Z1861 100),(R u37 (R u21 Z2720 21) 37),Z4003⟩⟩,⟨⟨Z158,(R u85 Z1107 85),(R u57 Z2076 57),(R u62 Z3168 62)⟩,⟨Z469,Z1338,(R u101 Z2311 101),Z3496⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 (R u65 Z1698 65) 101),(R Z2484 u80 80),Z3822⟩,⟨(R u27 Z944 27),(R u101 Z1891 101),Z2806,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u78 Z284 78),(R u85 Z1159 85),Z2156,Z3261⟩,⟨(R u78 Z502 78),(R u21 Z1461 21),(R Z2376 u126 126),Z3606⟩,⟨(R (R u79 Z771 79) u80 80),Z1784,Z2591,Z3917⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4141,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1046 21),(R u101 Z1987 101),(R u121 Z2935 121)⟩,⟨Z373,(R Z1203 u32 32),Z2205,Z3352⟩,⟨(R u79 Z543 79),(R u96 (R u78 Z1540 78) 96),Z2414,Z3649⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1846 100),Z2644,Z3983⟩⟩,⟨⟨(R u65 Z118 65),(R u85 (R Z1075 u69 69) 85),(R u100 Z2042 100),(R u121 Z3039 121)⟩,⟨(R u1 Z417 1),(R u121 Z1280 121),(R u100 Z2264 100),Z3449⟩,⟨Z607,(R u96 Z1641 96),Z2444,Z3747⟩,⟨Z924,(R u100 Z1867 100),(R u101 (R u85 Z2746 85) 101),Z4008⟩⟩,⟨⟨Z173,(R u85 Z1111 85),(R u121 Z2096 121),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z479,(R u27 Z1353 27),Z2329,Z3503⟩,⟨(R u78 Z703 78),Z1729,Z2488,Z3854⟩,⟨(R u27 Z954 27),(R u101 Z1896 101),(R u56 Z2814 56),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4123,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1021,Z1957,(R u57 Z2923 57)⟩,⟨(R Z296 u69 69),(R u85 Z1169 85),Z2165,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨Z509,(R u85 Z1478 85),Z2387,Z3611⟩,⟨(R (R u79 Z775 79) u80 80),(R u100 Z1796 100),Z2606,Z3923⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1053 21),(R u101 Z1997 101),(R u121 Z2939 121)⟩,⟨(R Z379 u136 136),(R u96 Z1219 96),Z2219,Z3375⟩,⟨(R u79 Z556 79),(R u27 Z1571 27),(R u79 Z2418 79),Z3665⟩,⟨Z896,(R u100 Z1851 100),Z2677,Z3995⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1080 21),(R u100 Z2050 100),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z434 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3472⟩,⟨Z615,(R u96 Z1650 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩,⟨Z928,(R u37 Z1873 37),(R u56 Z2766 56),Z4021⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1130 21),(R u121 Z2109 121),Z3225⟩,⟨(R u78 Z486 78),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2340,Z3519⟩,⟨(R u78 Z714 78),(R u100 Z1749 100),Z2541,Z3898⟩,⟨Z969,Z1905,Z2824,Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

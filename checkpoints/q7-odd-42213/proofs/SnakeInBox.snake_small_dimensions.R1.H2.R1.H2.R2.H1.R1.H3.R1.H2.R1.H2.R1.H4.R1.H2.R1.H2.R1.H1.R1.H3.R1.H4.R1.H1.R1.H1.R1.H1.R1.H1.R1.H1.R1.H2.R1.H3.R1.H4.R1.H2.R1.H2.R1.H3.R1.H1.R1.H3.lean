import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2730722 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751783057) (lf 69825364451415) (lf 16643981347)) (node (lf 13892968591) (lf 1548349) (lf 893035) (lf 125359358771296)) (node (lf 12819112091) (lf 1614019) (lf 8523833403) (lf 12819112091)) (node (lf 26940786647049) (lf 53331750395921) (lf 3260715) (lf 26940786647049))) (node (node (lf 13221601413) (lf 1482931) (lf 14967038159) (lf 105565196386356)) (node (lf 12013723795) (lf 12953559221) (lf 16980484269) (lf 138553901154406)) (node (lf 6510092321) (lf 118211393151111) (lf 140754468946108) (lf 6510092321)) (node (lf 10994736881380318609442) (lf 1728659) (lf 3260747) (lf 10994736881380318609442))) (node (node (lf 7305658333200028598407) (lf 846777897163571348) (lf 1153045214162190496) (lf 125357211287616)) (node (lf 1252047976952643590) (lf 12953575611) (lf 140203773452463) (lf 1252047976952643590)) (node (lf 29140078370853) (lf 1695939) (lf 141304359002337) (lf 29140078370853)) (node (lf 15906250925) (lf 47834259308566) (lf 3244399) (lf 15906250925))) (node (node (lf 9731940485) (lf 16711622837) (lf 131407143297191) (lf 1597547)) (node (lf 1532059) (lf 35738289143856) (lf 1859795) (lf 1532059)) (node (lf 1026919682631073957) (lf 7449747535) (lf 9482770506747171569856) (lf 1026919682631073957)) (node (lf 12819226791) (lf 6376104027) (lf 126453501706256) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 97318390276241) (lf 140202833862875) (lf 105564391079976)) (node (lf 2951695242168969035784) (lf 35738221977645) (lf 1941739) (lf 136354475212896)) (node (lf 10403111055) (lf 1613893) (lf 17114816731) (lf 10403111055)) (node (lf 101716168319113) (lf 14027448465) (lf 3211569) (lf 101716168319113))) (node (node (lf 7231862348606289805445) (lf 1466515) (lf 1843297) (lf 123157382692916)) (node (lf 3556941843) (lf 16980123837) (lf 9298226494919463764140) (lf 16912449643)) (node (lf 1843361) (lf 963883583311200390) (lf 69827176546398) (lf 1843361)) (node (lf 1532079) (lf 14564352197) (lf 3178845) (lf 1532079))) (node (node (lf 73735) (lf 12416606375) (lf 1876069) (lf 136352327729216)) (node (lf 1237127) (lf 17114341567) (lf 140753462198448) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 1053962173398220994) (lf 17249067201) (lf 88255274378863047984037892)) (node (lf 12684992653) (lf 122609976533143) (lf 3252619) (lf 12684992653))) (node (node (lf 13758505101) (lf 136902151184565) (lf 130857387475110) (lf 16912449603)) (node (lf 10805797013) (lf 106115691323553) (lf 2039929) (lf 10805797013)) (node (lf 1368103) (lf 7449862223) (lf 3293443) (lf 1368103)) (node (lf 16040452239) (lf 16846119067) (lf 139647641436176) (lf 16040452239)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 15101321431) (lf 123156577386536)) (node (lf 7674638256168252850312) (lf 11658630518499585720364) (lf 1941613) (lf 15301697636)) (node (lf 999887088542466190) (lf 1026932878448541828) (lf 2072701) (lf 999887088542466190)) (node (lf 792726454291169416) (lf 15101206673) (lf 3211583) (lf 792726454291169416))) (node (node (lf 10134560903) (lf 32988906012708) (lf 53332622934048) (lf 15772057652)) (node (lf 12147925139) (lf 16980091053) (lf 13503516619794991923246) (lf 138555109113976)) (node (lf 12953329809) (lf 663561) (lf 141304358985919) (lf 12953329809)) (node (lf 3288703013) (lf 14497235092) (lf 3211615) (lf 3288703013))) (node (node (lf 139273) (lf 12819161239) (lf 130307497435301) (lf 14362894422)) (node (lf 2214780949) (lf 1564859) (lf 140753327751344) (lf 2214780949)) (node (lf 99517145063557) (lf 7315628109) (lf 141304224751809) (lf 99517145063557)) (node (lf 1433647) (lf 999917878962077846) (lf 92368640737296) (lf 1433647))) (node (node (lf 918828891648401540) (lf 4228341811) (lf 6913040425) (lf 123159664394326)) (node (lf 12684796045) (lf 9445602264933595480224) (lf 140754200232120) (lf 12684796045)) (node (lf 11342766215) (lf 14966972615) (lf 3277079) (lf 11342766215)) (node (lf 35737416605737) (lf 1567305453124927564) (lf 548899) (lf 35737416605737)))) (node (node (node (lf 10000343173) (lf 7084346957107568115856) (lf 140202699612375) (lf 15771959336)) (node (lf 5570207763) (lf 139101174472891) (lf 16980484325) (lf 139653278580836)) (node (lf 999903581216882830) (lf 5839052807) (lf 68727664771132) (lf 999903581216882830)) (node (lf 368675) (lf 5839151123) (lf 3350935) (lf 368675))) (node (node (lf 13355835527) (lf 103916265447589) (lf 1153045214564909264) (lf 12885450816)) (node (lf 12147925125) (lf 69823350956079) (lf 17114718415) (lf 12147925125)) (node (lf 319523) (lf 1695949) (lf 1153061708313116862) (lf 319523)) (node (lf 7315234853) (lf 1761367) (lf 3195245) (lf 7315234853))) (node (node (lf 92368171745412) (lf 104465954029718) (lf 1062975421309026468) (lf 15302418532)) (node (lf 1476558856) (lf 17114325167) (lf 67076786634802) (lf 1476558856)) (node (lf 125906229502117) (lf 13758931085) (lf 17249018081) (lf 125906229502117)) (node (lf 4228243471) (lf 136904298930391) (lf 13087408144) (lf 4228243471))) (node (node (lf 11745239183) (lf 16845889723) (lf 991333) (lf 15772336214)) (node (lf 103364831690892) (lf 565315) (lf 8523849851) (lf 103364831690892)) (node (lf 15503581351) (lf 8781650092566125265038) (lf 3260711) (lf 15503581351)) (node (lf 11215908654132681342992) (lf 69825498701915) (lf 15301640227) (lf 11215908654132681342992))))) (node (node (node (node (lf 1106053) (lf 12953460911) (lf 69825364418639) (lf 16912449571)) (node (lf 927837190414786694) (lf 35738222026805) (lf 909419) (lf 126458870415456)) (node (lf 14966595739) (lf 1630403) (lf 17114833147) (lf 14966595739)) (node (lf 216195324652584968) (lf 6510223377) (lf 3309867) (lf 216195324652584968))) (node (node (lf 11074183301) (lf 12550840499) (lf 17114587351) (lf 12080144436)) (node (lf 14161207443) (lf 139101174472885) (lf 15906480301) (lf 139653412798566)) (node (lf 53330676293649) (lf 127007486173319) (lf 139105000063164) (lf 53330676293649)) (node (lf 1433773) (lf 14698602707) (lf 3293515) (lf 1433773))) (node (node (lf 1122313) (lf 828761849185206420) (lf 106993846205060452603936802) (lf 126456722931776)) (node (lf 1237139) (lf 140200686117051) (lf 17248936173) (lf 1237139)) (node (lf 55528894308389) (lf 1794255) (lf 141304359002305) (lf 55528894308389)) (node (lf 12684992677) (lf 51682885550102) (lf 3285391) (lf 12684992677))) (node (node (lf 95117487743109) (lf 12953526441) (lf 130857387704518) (lf 1925315)) (node (lf 1794203) (lf 35738289143840) (lf 1859763) (lf 1794203)) (node (lf 1026915284316102788) (lf 5436465167) (lf 3227907) (lf 1026915284316102788)) (node (lf 11745419407) (lf 6376087635) (lf 15771762704) (lf 11745419407)))) (node (node (node (lf 1597575) (lf 11879686313) (lf 15101321435) (lf 11274838056)) (node (lf 6493974569610265067656) (lf 68723839311925) (lf 1958123) (lf 138553498501216)) (node (lf 14966546583) (lf 15369609413) (lf 17114816699) (lf 14966546583)) (node (lf 101716705222793) (lf 15101206733) (lf 3178813) (lf 101716705222793))) (node (node (lf 1105927) (lf 12550824083) (lf 53332690051105) (lf 125356405981236)) (node (lf 3556941829) (lf 12685058221) (lf 1957999) (lf 16913358972)) (node (lf 12953329809) (lf 1035941177349128326) (lf 69827176546366) (lf 12953329809)) (node (lf 1925295) (lf 14161584277) (lf 3277149) (lf 1925295))) (node (node (lf 2751537157) (lf 12819308711) (lf 59930162520101) (lf 138551351017536)) (node (lf 14429642887) (lf 12953575599) (lf 130857723101360) (lf 14429642887)) (node (lf 99517413531813) (lf 1679437) (lf 141304358772929) (lf 99517413531813)) (node (lf 15906349229) (lf 999917878962176198) (lf 3187075) (lf 15906349229))) (node (node (lf 11610988677) (lf 1116998273120764072) (lf 1071983720075411622) (lf 16913031292)) (node (lf 10403094669) (lf 7121298999747529801888) (lf 141303956054201) (lf 10403094669)) (node (lf 10847144907794593103878) (lf 14027448519) (lf 3326211) (lf 10847144907794593103878)) (node (lf 8781505959783715618958) (lf 1126021967331868826) (lf 11274616867) (lf 8781505959783715618958)))) (node (node (node (lf 1409359877) (lf 12953460905) (lf 140202833862863) (lf 125355600674856)) (node (lf 7674638256168252833928) (lf 11658900736126696767532) (lf 68726792429645) (lf 15772450916)) (node (lf 999903581619568790) (lf 1630279) (lf 68727732019293) (lf 999903581619568790)) (node (lf 828755251310133384) (lf 1008921229322190992) (lf 3277119) (lf 828755251310133384))) (node (node (lf 11208302727) (lf 32988906012692) (lf 53332622835744) (lf 136351522422836)) (node (lf 12147925125) (lf 9298023808194401697964) (lf 17114718439) (lf 139654620758136)) (node (lf 15100813457) (lf 43985163288584) (lf 1153061709118554334) (lf 15100813457)) (node (lf 4094042157) (lf 118761350267028) (lf 3318163) (lf 4094042157))) (node (node (lf 335881) (lf 104465954128038) (lf 129757741859012) (lf 15033172035)) (node (lf 1543675913) (lf 17114325179) (lf 1007699) (lf 1543675913)) (node (lf 125906229469349) (lf 14027432133) (lf 17249050849) (lf 125906229469349)) (node (lf 4228259887) (lf 999917328870719638) (lf 98965710602256) (lf 4228259887))) (node (node (lf 1216014783430647814) (lf 12819341499) (lf 991335) (lf 125358687682646)) (node (lf 846764701211852940) (lf 9445602264933327044768) (lf 16711876792) (lf 846764701211852940)) (node (lf 15503532199) (lf 16040714439) (lf 3195173) (lf 15503532199)) (node (lf 35737416605713) (lf 1567320846287716428) (lf 1597475) (lf 35737416605713)))) (node (node (node (lf 11074084997) (lf 1466419) (lf 14967070935) (lf 136350717116456)) (node (lf 10134659219) (lf 12685107381) (lf 15906676941) (lf 15435915366)) (node (lf 1318945) (lf 56630687948871) (lf 68726725247036) (lf 1318945)) (node (lf 483373) (lf 12470404365078690807826) (lf 3162443) (lf 483373))) (node (node (lf 11208417415) (lf 101716973625493) (lf 1013431976446263456) (lf 13087801408)) (node (lf 1237015) (lf 1432179870104240174) (lf 17114718383) (lf 1237015)) (node (lf 417827) (lf 1679555) (lf 1148555359906676926) (lf 417827)) (node (lf 7315365933) (lf 52232641470487) (lf 3244397) (lf 7315365933))) (node (node (lf 92368641532038) (lf 104465551376534) (lf 129757741613220) (lf 15435874371)) (node (lf 2147663880) (lf 2089151) (lf 2056419) (lf 2147663880)) (node (lf 125905692565637) (lf 1062963875027648652) (lf 17249018049) (lf 125905692565637)) (node (lf 7449600047) (lf 16711950553) (lf 117657408552976) (lf 7449600047))) (node (node (lf 13892722831) (lf 12550824091) (lf 8120999977) (lf 136353804124246)) (node (lf 103364428988556) (lf 581699) (lf 8389615707) (lf 103364428988556)) (node (lf 15503515783) (lf 1712209) (lf 3162411) (lf 15503515783)) (node (lf 106114751783081) (lf 53332690001999) (lf 15435874339) (lf 106114751783081))))) (node (node (node (node (lf 1204357) (lf 11879702673) (lf 12913288357932669026382) (lf 17046683683)) (node (lf 44533509398537) (lf 68723839311931) (lf 876643) (lf 15033262176)) (node (lf 12819112087) (lf 1728707) (lf 16980599003) (lf 12819112087)) (node (lf 97318121824421) (lf 15101206735) (lf 3326251) (lf 97318121824421))) (node (node (lf 13221666949) (lf 12148170899) (lf 17114587343) (lf 13087703092)) (node (lf 7748434236364146507923) (lf 12953559213) (lf 139104127590605) (lf 16643981419)) (node (lf 1319057) (lf 127008023044231) (lf 140754468831420) (lf 1319057)) (node (lf 1532077) (lf 14430134419) (lf 3342667) (lf 1532077))) (node (node (lf 1140924423) (lf 846776247694688404) (lf 15504023779) (lf 12885778496)) (node (lf 14429642899) (lf 12953575599) (lf 16040960177) (lf 14429642899)) (node (lf 55528894341157) (lf 1925327) (lf 17249067257) (lf 55528894341157)) (node (lf 11611185293) (lf 122610110881991) (lf 3309935) (lf 11611185293))) (node (node (lf 112709673787525) (lf 16711688377) (lf 130857387704486) (lf 16643981379)) (node (lf 14698111123) (lf 35738289045536) (lf 1728691) (lf 14698111123)) (node (lf 1026919682362613892) (lf 6375989319) (lf 3252619) (lf 1026919682362613892)) (node (lf 16040452263) (lf 16846151899) (lf 136349106503696) (lf 16040452263)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 123710025162959) (lf 13087604776)) (node (lf 7674566190327676371080) (lf 68723839311917) (lf 1925347) (lf 139653010145376)) (node (lf 12819062927) (lf 13758931077) (lf 16846119099) (lf 12819062927)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 3309885) (lf 6789194545579406164104))) (node (node (lf 4764803079) (lf 1482805) (lf 53332689952801) (lf 126455917625396)) (node (lf 12147925139) (lf 139100905971885) (lf 69826438291535) (lf 17046683755)) (node (lf 15100813457) (lf 663623) (lf 69827176415294) (lf 15100813457)) (node (lf 128655344124076) (lf 14564237461) (lf 3293533) (lf 128655344124076))) (node (node (lf 73733) (lf 12416508055) (lf 486444291670442020) (lf 139650862661696)) (node (lf 1761431) (lf 140200686117039) (lf 1153052362329948336) (lf 1761431)) (node (lf 95119098552453) (lf 6241787981) (lf 17249050873) (lf 95119098552453)) (node (lf 15906218125) (lf 999917878962176150) (lf 3219847) (lf 15906218125))) (node (node (lf 13758472325) (lf 1531963) (lf 8121016421) (lf 17046683715)) (node (lf 12684845197) (lf 9445602264933595545776) (lf 17181909208) (lf 12684845197)) (node (lf 11745435815) (lf 14966989007) (lf 3350935) (lf 11745435815)) (node (lf 1450033) (lf 68725987057755) (lf 12080021539) (lf 1450033)))) (node (node (node (lf 2483200005) (lf 11879653521) (lf 15101321423) (lf 126455112319016)) (node (lf 1204243) (lf 106115557187765) (lf 68726792429613) (lf 136354743648356)) (node (lf 999903581619568782) (lf 5839118407) (lf 68727664902236) (lf 999903581619568782)) (node (lf 828759099802173576) (lf 1728595) (lf 3309887) (lf 828759099802173576))) (node (node (lf 13355786375) (lf 29140413874196) (lf 53332488618016) (lf 138550545711156)) (node (lf 1220741) (lf 1564735) (lf 16040911055) (lf 139654889193596)) (node (lf 15101075617) (lf 745551) (lf 1153061709118554302) (lf 15101075617)) (node (lf 7315267629) (lf 14094467220) (lf 3309923) (lf 7315267629))) (node (node (lf 92918464454791) (lf 104465954128022) (lf 129757741858980) (lf 15033983072)) (node (lf 2214780937) (lf 17114325179) (lf 1007667) (lf 2214780937)) (node (lf 125905424130181) (lf 15906513101) (lf 17249050817) (lf 125905424130181)) (node (lf 7449485359) (lf 15101272279) (lf 105562780467216) (lf 7449485359))) (node (node (lf 9731956871) (lf 12685107355) (lf 8121016361) (lf 126458199326806)) (node (lf 87971266199692) (lf 9445602263833815416992) (lf 140754200232120) (lf 87971266199692)) (node (lf 127004935774343) (lf 13893165199) (lf 3227941) (lf 127004935774343)) (node (lf 35737416572945) (lf 1826911) (lf 14362001443) (lf 35737416572945)))) (node (node (node (lf 13221568645) (lf 3959857203) (lf 17114587355) (lf 138549740404776)) (node (lf 12013707411) (lf 16980091067) (lf 15906676909) (lf 15772467302)) (node (lf 4362346513) (lf 56630687883271) (lf 140754468946156) (lf 4362346513)) (node (lf 385059) (lf 1761491) (lf 3195211) (lf 385059))) (node (node (lf 13355901063) (lf 103915996881045) (lf 1153045214564909216) (lf 117660629778496)) (node (lf 5838659603) (lf 1432213954964701230) (lf 16040714415) (lf 5838659603)) (node (lf 811043) (lf 1794253) (lf 141304359002361) (lf 811043)) (node (lf 11879686309) (lf 51682885648454) (lf 3309933) (lf 11879686309))) (node (node (lf 92368641532036) (lf 12953526453) (lf 1892455) (lf 15436636262)) (node (lf 2147647496) (lf 17114325167) (lf 2056403) (lf 2147647496)) (node (lf 125906229436549) (lf 1695823) (lf 141303956119745) (lf 125906229436549)) (node (lf 11879702695) (lf 136354476007638) (lf 123154966773776) (lf 11879702695))) (node (node (lf 11745222791) (lf 16845856923) (lf 827433) (lf 138552827412566)) (node (lf 103364831641740) (lf 680003) (lf 8389615675) (lf 103364831641740)) (node (lf 1035923583082487942) (lf 6510223439) (lf 3195179) (lf 1035923583082487942)) (node (lf 97318524493969) (lf 69825498701911) (lf 876579) (lf 97318524493969))))) (node (node (node (node (lf 1597573) (lf 106114751766697) (lf 123710025195735) (lf 98967321215016)) (node (lf 1771031555610981269512) (lf 68723570860085) (lf 1007723) (lf 15772418144)) (node (lf 14966595735) (lf 1859779) (lf 16980598971) (lf 14966595735)) (node (lf 101716168335525) (lf 123709085573265) (lf 3178801) (lf 101716168335525))) (node (node (lf 13221798021) (lf 1532083) (lf 9371954918371161194702) (lf 117659824472116)) (node (lf 1220629) (lf 139101174472877) (lf 139104127590573) (lf 16644923512)) (node (lf 1581217) (lf 1035945575865442498) (lf 2089087) (lf 1581217)) (node (lf 1925293) (lf 14698569875) (lf 3277139) (lf 1925293))) (node (node (lf 2751537159) (lf 846777897163456660) (lf 1053968771944571074) (lf 15772155968)) (node (lf 14429642899) (lf 1581247) (lf 140753462198480) (lf 14429642899)) (node (lf 55528894275589) (lf 1794243) (lf 17249067233) (lf 55528894275589)) (node (lf 15906218149) (lf 119311441649815) (lf 3342703) (lf 15906218149))) (node (node (lf 11611021453) (lf 16711622825) (lf 127008761233574) (lf 16644595832)) (node (lf 14698373275) (lf 35738154827808) (lf 137454121795762) (lf 14698373275)) (node (lf 1026919682631049348) (lf 7449731143) (lf 3260675) (lf 1026919682631049348)) (node (lf 16040583343) (lf 14967070875) (lf 138548129792016) (lf 16040583343)))) (node (node (node (lf 106662426886276) (lf 12953460909) (lf 140202833862871) (lf 117659019165736)) (node (lf 7674638256168252850316) (lf 68723570810925) (lf 2056427) (lf 126459138850916)) (node (lf 855771900466610318) (lf 15369543813) (lf 9372081034554964132026) (lf 855771900466610318)) (node (lf 828759099802173604) (lf 14027432081) (lf 3162431) (lf 828759099802173604))) (node (node (lf 2582715319200744800263) (lf 33538661834773) (lf 53332622934096) (lf 12080472116)) (node (lf 1220755) (lf 16980091061) (lf 69826438291503) (lf 17047576702)) (node (lf 15101075617) (lf 5436399625) (lf 69826371108926) (lf 15101075617)) (node (lf 1417261) (lf 14497235140) (lf 3342685) (lf 1417261))) (node (node (lf 2751602697) (lf 12819259559) (lf 125909316706469) (lf 14362001475)) (node (lf 14429642887) (lf 17114341567) (lf 140753461969072) (lf 14429642887)) (node (lf 125905692598437) (lf 7315529805) (lf 141304224751841) (lf 125905692598437)) (node (lf 8707709976289488437388) (lf 972895731106496662) (lf 9663963152) (lf 8707709976289488437388))) (node (node (lf 13758734477) (lf 4228358203) (lf 843877) (lf 17047249022)) (node (lf 12684894357) (lf 9445602264933595545760) (lf 17181909176) (lf 12684894357)) (node (lf 127005338443943) (lf 16040730831) (lf 3293455) (lf 127005338443943)) (node (lf 35737416622121) (lf 68725987057741) (lf 12885426211) (lf 35737416622121)))) (node (node (node (lf 9463472261) (lf 12953460881) (lf 17114603743) (lf 11275165736)) (node (lf 1543675923) (lf 12953559227) (lf 13429720636300764741676) (lf 138553766936676)) (node (lf 999903581619536014) (lf 6912925767) (lf 68727664902204) (lf 999903581619536014)) (node (lf 828759099802157192) (lf 6107619411) (lf 3326271) (lf 828759099802157192))) (node (node (lf 11208351879) (lf 32988905898004) (lf 123710025113761) (lf 139650057355316)) (node (lf 1482901) (lf 69823350956091) (lf 16040911023) (lf 1482901)) (node (lf 303139) (lf 12175328519692063703106) (lf 1153061709118423230) (lf 303139)) (node (lf 4094009381) (lf 14497120404) (lf 3178861) (lf 4094009381))) (node (node (lf 92918464454789) (lf 101167016493206) (lf 125909249589412) (lf 15301640259)) (node (lf 2147663892) (lf 1564847) (lf 679987) (lf 2147663892)) (node (lf 99517413499013) (lf 15906480325) (lf 141304224555201) (lf 99517413499013)) (node (lf 4228243495) (lf 16711885015) (lf 9664225296) (lf 4228243495))) (node (node (lf 96216999387271) (lf 16845873339) (lf 843817) (lf 14362173526)) (node (lf 103364831690900) (lf 1597507) (lf 2056315) (lf 103364831690900)) (node (lf 11745419399) (lf 14966972559) (lf 3309861) (lf 11745419399)) (node (lf 11215841098488869093392) (lf 53332690034775) (lf 15033172003) (lf 11215841098488869093392)))) (node (node (node (lf 11074117765) (lf 3557187603) (lf 140202699579599) (lf 139649252048936)) (node (lf 14161191059) (lf 106115557138605) (lf 16980484301) (lf 136354877866086)) (node (lf 6509830161) (lf 127008023109831) (lf 1153060609606910140) (lf 6509830161)) (node (lf 483363) (lf 1794259) (lf 3244363) (lf 483363))) (node (node (lf 13356032135) (lf 846777897163571364) (lf 1153045214564843680) (lf 123158187999296)) (node (lf 5838659591) (lf 12953575611) (lf 140203773452495) (lf 5838659591)) (node (lf 1351717) (lf 1925325) (lf 17249067261) (lf 1351717)) (node (lf 12685025453) (lf 51682885648406) (lf 3211631) (lf 12685025453))) (node (node (lf 1155085) (lf 12416622761) (lf 127008828350631) (lf 1925187)) (node (lf 1269907) (lf 1581121) (lf 2056371) (lf 1269907)) (node (lf 810742502202318980) (lf 5436465223) (lf 17248821441) (lf 810742502202318980)) (node (lf 12819243183) (lf 1794139) (lf 125353990062096) (lf 12819243183))) (node (node (lf 13892706439) (lf 9224227824150620029082) (lf 991273) (lf 139652339056726)) (node (lf 10805797015) (lf 811075) (lf 8523833435) (lf 10805797015)) (node (lf 1384489) (lf 6510223437) (lf 3244331) (lf 1384489)) (node (lf 11879702697) (lf 69825498701903) (lf 1925155) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xef235bc3170779 0x91a18dc31b07f6 0x1ae605981570556 0x14b235dc22104a9) (w 0xb340d646bd89f2 0x134c29642c38586 0x1afe1ac8070859b 0x10c2360c3170785)) (q (w 0x138c23246c387de 0x1b1e02880da8d8b 0x1b2620a840b0691 0x3a365c4d7077d) (w 0xebc1d88025015e 0x1b3e26e83b08d9b 0x15e2368c5030a39 0x153c31f45798b86))) (q (q (w 0x157432546d38aa2 0x6b2369c6d30d16 0x1482160c2c10596 0x192236ac5030a86) (w 0x167236bc689025e 0xb740d646d98b9a 0x1b6e16d825885bb 0x114a36ec2db04a9)) (q (w 0x1b7432646df8932 0x1b8e26985288dc3 0x6b2372c14b0359 0x126429246e7840e) (w 0x160c2d985a28dd3 0x6b2375c1a1066e 0x95a376c48b0976 0x89412046ef82e2)))) (q (q (q (w 0xad412a46f18162 0x6842b685848de7 0x1bd61ce83b08b0b 0x1bde163817104b1) (w 0x6b237cc2af0a41 0x6f40d646fb8a0e 0x199e333800e8dfb 0x90237fc49f0a49)) (q (w 0x1c0e05b8701855e 0x6b2382c16d04b1 0x13fc29642d385a6 0x160e2c181a08e0f) (w 0x1c261d380e507d5 0x1c2e250820b09a1 0x1c02386c2cd077d 0x50c11b47018442))) (q (q (w 0x1c4627c85188e1f 0xf9c21347138516 0x45c08783710e2b 0x1c6628684e68e2f) (w 0x146238dc0a7046d 0x135c119471d89aa 0x1c861fe83bc8e3f 0x16fa391c54d09d9)) (q (w 0x16fe25883370db2 0xe7436646d98572 0x1b3601f83030652 0x10ca392c54509d9) (w 0x17242b147278246 0x1c5a394c0010afe 0x49408b47178236 0x1cb624885168e57))))) (q (q (q (q (w 0x90a372c6e50485 0x38c1f5472f8442 0xa7415881ac8e63 0x15ae2b6856a853b) (w 0x6b22b6c2250149 0x90c12082d10386 0x3a399c2210d76 0x89c2734735815a)) (q (w 0x14b239cc50d0e6f 0x89c0d6473b89ee 0x1c0605987008e7b 0x10c239fc3130e41) (w 0x126c22947418242 0xdac25183488e87 0x1d1618184cf0992 0x1d1e26781c1098d))) (q (q (w 0x1d2629c83c509d9 0xca23a5c3d709d9 0x1d36181853906e2 0xee43a6824b09dd) (w 0x1d223a6c461007e 0x142c0d647498496 0x1d1c29981dd0e9f 0xca41b58371099e)) (q (w 0x1d3427787490cf2 0x1d26230803f0606 0x1c5a3a6c28b05cd 0x49408947178852) (w 0x1d4e14082308ea3 0xb023aac41b0799 0x1d5e17a82f3054a 0xa5c1774759824e)))) (q (q (q (w 0x36a3adc1ad0582 0x13e428a475d8176 0x15942b180008ebf 0x1d861c984c68acb) (w 0x2923b1c26509dd 0x48406e43e987d2 0x133c1aa84a88ecb 0x38408947678992)) (q (w 0x1dae1d187188ed3 0x35a3b6c5850b8d 0x1cf412a476f8176 0x88411f477182f2) (w 0x89c13c84e68ee7 0x1dd60bc81ad0ee2 0x14aa3bbc16f0359 0x38407c4779856a))) (q (q (w 0x1ca639481a08ef7 0x10d23bec2610e5d 0x156c326477f8706 0x15fe2bf81a08f03) (w 0x6b23c1c59f066d 0xa6c0d64295852a 0x9dc372429b8556 0x1ad2372c48f09be)) (q (w 0x1cda3c2c5450a9a 0x1d1c0ee81ad0a0e 0x10743984737899e 0x126422a47878a12) (w 0x1e2e01182408f13 0x9023c6c01b00b1 0x19c0e7478f8386 0x1e460908432839f)))))) (q (q (q (q (q (w 0x17423c9c2610ee5 0x1e5e029879580a2 0x11523ccc2610d75 0x1534277479b894e) (w 0x1e7e16382ea8f3b 0x1cd23d0c29b0481 0xa6c3c982410046 0x139a39ac22104c2)) (q (w 0x5e439a40a38146 0x1e8e1fe852c8e6b 0x14ea3d2c0bb0785 0x123c3a747a785b6) (w 0x1ea607183488e9f 0x14d23d5c22704fd 0x99431e47ad8a06 0x1ec618183288f5f))) (q (q (w 0x1db23d9c29d0a41 0x14b40ed84b1056e 0x13743d9476d8a52 0xd1439bc36b0e6e) (w 0xfc1dc83030652 0x1ed61ca87208f67 0x11840bc845f0f65 0x1ec433c87368f67)) (q (w 0xfc0bc87b307ae 0x1534276845f08c2 0x1ece18784568e6f 0x1cd23dbc05301b5) (w 0x13cc1eb8329068a 0x1cd601f830304c2 0x3723dcc3fd0861 0xa2c39647bb8156)))) (q (q (q (w 0x1efe06f80f68f7b 0x23a3e0c03f0f61 0x1c7411947c380ce 0x1f1610d82328e3b) (w 0x1b363e083d70d99 0x1ac3e3c211011d 0xb4406f81ad001e 0x494395806b8222)) (q (w 0x2ec21983830baa 0xdd41b5837101b6 0xfc181832900a6 0x5cc304864702f2) (w 0x1f2631e864d07fa 0x1f223e5c3830865 0x1ac38b47c98ab6 0x46c323803f0606))) (q (q (w 0x6b2035c11f0baa 0x3c07080610f8e 0x1ac12880c3022a 0x1b341ba836b06e2) (w 0x1f2408d811f0baa 0x191c0bc803f0606 0x1b32035c5450ab6 0x1ae0358717863e)) (q (w 0x179c393c3830e4d 0x1ed427347c98e56 0x1f2412782d10a1e 0x19f41fe86ab0626) (w 0x1ed618783b6849f 0x1e1406d80bb049d 0xdd41b880530a8a 0x1ac090845f0686))))) (q (q (q (q (w 0x1b3439b81730c3a 0x14c06e424f8e2e 0x45c09285e888bf 0xb8c17382b503ea) (w 0x24400b800e8d9b 0x1b3409280c3011e 0xb9c0fa85e903da 0x5e090828b0c3e)) (q (w 0xb9c0f6872d0995 0x5c27c81210516 0x11841b8836b06ea 0x15141278303007e) (w 0x183c1fe861e802f 0xe8411484e6849f 0x1cb61cb87208d9b 0x1f2605780df0149))) (q (q (w 0x3c3e6c3a10452 0x17242b180010022 0x1ee41f783370b3e 0x2ec05e80bf0e5a) (w 0x14c2a2863701b6 0x17b4311862f0c0e 0x48400b86270c6a 0x1cdc01f83030626)) (q (w 0x1ac18f835d0e6a 0x1ae16a853a802f 0x182200bc173002d 0x1cac10c456382e6) (w 0x92c12684cf0e8e 0x13bc133817904ca 0xdc41b58375002e 0x1c5c194401788c2)))) (q (q (q (w 0x5e01f80170606 0xf32125c0e301ed 0x9ec2734329873a 0x7d4173427b84fa) (w 0x9d613a82b284fb 0x20a035c50b00d5 0xa7c14a459f83c6 0xa7e02785dc852b)) (q (w 0x13b238bc26109dd 0x1d24346872b87b6 0xdd43d44735802e 0xc0c36481170226) (w 0x5c2ac868c8e6f 0xe741d947498e6a 0x1cd42a287488f53 0x133c1aa84c88e6b))) (q (q (w 0x1f3e1eb84f28e93 0x147c26f81bd047d 0x1e404847d18382 0x13c61ed84f08fa7) (w 0x1e4a3eac44508cd 0xf2a3c5c2210f16 0x6b23ebc3a3080e 0x8fa14bc297054a)) (q (w 0x1f660d2822302c6 0x1f6e01e803f04ad 0x1f7625684af0dd5 0x1d6a3efc44508c9) (w 0x1d5e3ab820f0406 0x1b223adc2030529 0xb02364c6250c62 0x1f8617782f5041e))))))) (q (q (q (q (q (q (w 0x7aa3f1c2b50d79 0x5e412947e580f2 0x1fa6070827e8fcf 0x3da194c3d50651) (w 0x126428f47eb81c2 0x1fbe18b83c08fdb 0x119a37ec1df0df9 0x88c37e47f1806a)) (q (w 0x1fce17a8241048e 0x14ca3fac4db0a69 0x15ac00047f78966 0xbcc16282948ad7) (w 0x1e408b429585ea 0xb4e16c82d28ff3 0x94a3fdc15d0485 0x78412b47fd83ca))) (q (q (w 0x90a0f0c2210d76 0x103c1e6478f8f1e 0x20061c880928fff 0x1cca401c01f01f9) (w 0x1d3c29a473383c2 0xcc01b808a900b 0x27e04f84e6900f 0x202609782c105e5)) (q (w 0x6b2405c03b04a5 0x118a406c2a70532 0x13e4295480f888a 0x14dc25d874e9023) (w 0x1ac16e88138a72 0x1d6c3f042dd8966 0x122428f4295852a 0xbbc12087f309be)))) (q (q (q (w 0x7140b1475b8546 0x8435f47f3803e 0xde01b859e8d7f 0xc9a287c48f0a1d) (w 0xc0c19543278606 0x111e18384468657 0x12a2188c3010621 0x120424b44a98912)) (q (w 0x4e609c816a892f 0x12c20b5c2fd0735 0x1214221439b8906 0x52609b81488887) (w 0x1e2a258c0c90ded 0xab43e8459f84c2 0x1d160d387448def 0x1f7239bc1290e6d))) (q (q (w 0x15a4000478b8906 0x62b380008ad3 0x6822b3c57b0341 0x16040d0457b8afa) (w 0x15f62cd83368343 0xcda2c0c59d066d 0x168c19b459b8b42 0xcde2d283368b3b)) (q (w 0x110a0b5c5a702d5 0x172c2c744438b6a 0x159e2e585668b1f 0x15ca2bec5cb0af9) (w 0x17342dc45738b9a 0x15ee2e6857a8b43 0x15d22c0c5cd0b01 0x170c00045758b92))))) (q (q (q (q (w 0x6862e181a08003 0x15ba2cdc5c30b35 0x16cc2d6456f8b66 0x15a62d985688b47) (w 0x165a2cec5b30b39 0x198c00745978b32 0xd061a0800e8b33 0x3a182c305001d)) (q (w 0x17cc00743018602 0x169e330800e8b4b 0x3a17bc2f7001d 0xc1c00743038606) (w 0xcee19d800e860f 0x3a1a3c347001d 0x196400745ad8c1a 0x16d631d800e8b67))) (q (q (w 0x3a2dcc66b001d 0x194400745c38cde 0x172e32e800e8b93 0x3a2e6c655001d) (w 0x176400745f38c4a 0x360068348801f 0xd22003c0070691 0x98c258400b8016)) (q (w 0x110e09e84428693 0x1ca2258c77104b1 0x58a2ecc21f043a 0x1836121878f0036) (w 0x1c005800d0ccd 0x5cc23346258d4e 0x194616982548c77 0x132232ac3170c59)))) (q (q (q (w 0xc642b246598966 0x19761df83c30732 0x1a62330c1510485 0xe1421c466388f2) (w 0x18aa337c4130cd7 0x11e434b472988f2 0x12740b7874e8ee3 0x12cc32c853508ca)) (q (w 0x5cc23247d1888a 0x111440ac4b30fbb 0xb1616282f2902f 0x88c40cc023047d) (w 0x1bdc0ef81ad0fb2 0x1bde3ad82f505de 0x1bea3adc7f301f9 0x70629285210382))) (q (q (w 0x1bda37dc5030a6d 0x71c0b146f78546 0x137c11f82410046 0x6b23ecc5250a42) (w 0x1c1a106c20d0402 0x88c3f4470787f2 0x106c1d187308447 0x314052481b8a0a)) (q (w 0x2b406f8225074a 0x3040008570903b 0x30612e87728003 0x17522b8c4190c49) (w 0x2dc1d8481f824a 0x108420d86249043 0x2c00685b49047 0x2c2e14825800e)))))) (q (q (q (q (q (w 0x1aa2413c6af000e 0x20a624084870a2e 0x3ca148c58b0521 0xec2415c08b0212) (w 0x84188482d814e 0x20c62438514905f 0x199a419c4fd0a31 0x14aa41ac0c50196)) (q (w 0x37241bc1d303aa 0x8841224839814e 0x1bee16d86fa9077 0x974120483d8a7e) (w 0xb5c3f2483f8442 0x210606683d28fcb 0x146a418c4811061 0xa1441948438366))) (q (q (w 0x112e22584d8908b 0x140c16d84230a6d 0x212625984ce908f 0x212e12e82a30ee5) (w 0x20ea426c0cd04b5 0x137c290484f855e 0x120c2944851848a 0x14042964853890e)) (q (w 0x15543264855856e 0x152435a48578a7e 0xed242cc8570c96 0xd84294485b873a) (w 0xb8a1b0c3ff0866 0x144c225485d856e 0x217e01383008897 0x14ea421c1b51085)))) (q (q (q (w 0x14fc29048618966 0x219609380fc90c7 0xe74433c0b70769 0x1d6e3ad883a90d3) (w 0x2092435c2b50a59 0x17041cd48258c8e 0x1ec1c4808e8b83 0x1de6255877890db)) (q (w 0xe2425a831f06f1 0xbc21bcc42100f6 0xb3c0938813041e 0x16f424b486f8a92) (w 0x171c1cd45bd8b3a 0x2176142885c90e3 0x21ce0f781f10b05 0xb92427c0b7109d))) (q (q (w 0x5e423248758572 0x2c2e44877896e 0x21e633c800d000e 0x1d6a41fc0b7107d) (w 0x164c15e487b816e 0x21fe26d853a90fb 0x11fc440c47d0d29 0x15f42d483f29107)) (q (w 0x221e42a86ea910b 0x148a444c2d10359 0xb0c409488b8a0e 0xb0c402488d8a92) (w 0x20162a4820f0406 0x145241fc2a1107d 0x1414312488f869e 0x224e3ae83d29123))))) (q (q (q (q (w 0x225610b812b05e1 0x6b244bc4ab0a51 0x141c233846303ca 0x149429084a109b6) (w 0x226e030808e9133 0x1ec1c481250119 0x227e283851e913b 0x217a450c4b708d1)) (q (w 0x1c18848a38016 0x14cc26d8464914b 0x118a453c5450966 0x5c454c53309b6) (w 0x229e2a288a70966 0x22ae1ff83f90b39 0x22b61ff83f90f05 0x209a457c37d0865))) (q (q (w 0xec2413c6af001a 0x2092458c39d07ae 0x1b72459c41b0842 0xdcc29d48b5819a) (w 0xe061c08434916f 0x83e10782030359 0x220c45cc0b71161 0x22f6102808e9177)) (q (w 0x111a45fc0b10605 0x20641204447891a 0x23061d283049033 0x1b42461c4f90a51) (w 0x1e404748c5893e 0xb5c3f348c7840a 0x1e8605b87a08fcf 0x19e405b875d0e65)))) (q (q (q (w 0x984029863d0242 0x22a45dc8831176 0x9a427748c980ea 0x22ec2ad88831176) (w 0x97c30948839106 0x232e02480da9177 0xc42466c28d05cd 0x10c0c848cf86ae)) (q (w 0x1d403085b491a3 0x12a2469c0910126 0x12a61ab83110d72 0xf2a46ac1f305cd) (w 0x1cd423248d78832 0x145a39ac52708c6 0xf243d848d98516 0x143a1e4c03d06e2))) (q (q (w 0x1f2a298c53104f2 0x154c28e48db823e 0x237e24c851c91bb 0xdac3d848e18a0a) (w 0x239624e82c291c7 0x1fc2402c4b31009 0x128429247f18066 0x794230817c91cf)) (q (w 0x150c3d648e9807e 0xf341b8832a91d7 0x11cc30a48ed879e 0x23c62aa860891df) (w 0x1152479c39f0769 0x119247ac49d02b2 0x115200bc463002e 0x151427748f7888a)))))))) (q (q (q (q (q (q (q (w 0x23ee222845291f3 0x16b23fec1e70ff9 0xf3a47ec0c30192 0x5ec3ea48ff873a) (w 0x88440587989203 0x240e22280169017 0x197405e80bf0ad5 0x1bd2482c783066e)) (q (w 0xafc37e490787aa 0x242e0ee817c9213 0x1fea484c9090ee5 0x33c47f490d8166) (w 0x41c08580f4921f 0xfb41fb8430820f 0xa3442182e68217 0xccc02885d69087))) (q (q (w 0xbe417d837b0722 0x175e22284e685f3 0x961d780250761 0x14e2488c5590871) (w 0xaa429049138976 0x245e1c8843e922b 0xbec39049198aa6 0xe1421d491b85fa)) (q (w 0x12e42098538923b 0x3400382f68827 0x24860e3815e923f 0x14e2491c2a90a49) (w 0x372492c4b9084a 0xdc41e7492780a2 0xf5c1e64929879a 0x24b648d86529257)))) (q (q (q (w 0x1ffa497c135087d 0xf41e647ff8196 0xe741eb89318796 0x24d601a83ce9267) (w 0x13b249bc0cb07a5 0x24ee1ec89398ab2 0x10f249ec38b0881 0x12cc39a493f8252)) (q (w 0x250611c84548e6b 0x250e24c849f0621 0x13424a2c417087d 0x13c06e49478426) (w 0x252e41c83b09293 0xec24a6c40f0871 0x2c48f494f8742 0x227e24c889e923f))) (q (q (w 0xc0a48fc65f123d 0x137428e49519262 0xd561a98355075e 0x24c24a9c1290875) (w 0xa2c11849558746 0x2566034809292af 0xabc374495b871e 0x257e25e84c892bb)) (q (w 0x1d524b0c32b0795 0xe8c1e647558746 0x115c490845292c7 0x64a4b2c4e11243) (w 0x127422d496782e6 0x25ae2a986e892d3 0x14724b6c21b04b5 0x25be28184990a7e))))) (q (q (q (q (w 0x13c24b8c17304ad 0x1f1412a44f18ab2 0x25ce1a984ca8f8b 0xf724bac1c502bd) (w 0x11cc32d49778852 0x45a4bdc17312f3 0xdcc3d880390252 0x11cc32d846508ce)) (q (w 0x25ec1fa825b09c6 0x25f624e845492f7 0x11cc32d897f888a 0xb5c16881ad029e) (w 0x194c23f860b12f6 0xef4274865f12ee 0xbec17e83c10176 0x11e432b49778c9e))) (q (q (w 0x96a4bbc97712f7 0x97c120498185b6 0x247c28686cc9307 0x53c185885f035a) (w 0x261632f845508a6 0x126c0d68739123d 0xc9425b8985093a 0x11143ea8465063e)) (q (w 0x25ec0b9839d0cbe 0x25dc4bc847f0c16 0x97c0a9872e8cbf 0x1ce614582e28e5f) (w 0x2302111c2d50445 0xb561e883cd064a 0xcda1e8c1fb0dcd 0x11a2373c35107c2)))) (q (q (q (w 0x9c0af48c18966 0x25de22981c3123f 0x1ba428e84db08aa 0x18ea4bcc54d0932) (w 0x2dc121497b888a 0x14924c2c22104c2 0x222a4c3c2a90aaa 0x632445c1ad053a)) (q (w 0x8ca4c4c0230032 0xe8c46b45d98bb2 0xc7c1bb83d291af 0x4ec4ab40838106) (w 0x17fc399498b826e 0x262e4c585ec931b 0x263239dc73b0a45 0x37406d80a70176))) (q (q (w 0x2636090805304c2 0xc424c7c3fd077d 0x1cbc0ff84a912e6 0xed4013898d0bd6) (w 0x1e8405b89850ffa 0xe5413082210bfe 0x9843ce44a9931e 0x2ec3f1879892e7)) (q (w 0xff44b986030952 0x90404d85a48953 0x12a444147e38b3e 0x25ce06485a48953) (w 0x16942238279013d 0x52c0b88173035a 0x169204fc2210bfe 0x26c064898d8166)))))) (q (q (q (q (q (w 0x26462ac8716931f 0x17dc3dbc1210f6d 0xb8a4c9c0bb1322 0x8841298995856a) (w 0x28a4cbc28104c2 0x5cc2d286e5088e 0x5444cb803b02da 0x4844c985eb0e5e)) (q (w 0x1df412089910bee 0x28e1108261131e 0x1f8c05182a10bdd 0x111e13082210076) (w 0x88422382c704a5 0x28e05185ef04c2 0x784223c5ff0535 0x27a372c0a304c2))) (q (q (w 0x564444409f82a6 0x884372823f0bfe 0x28c3cc826103c2 0x17dc25486048e5f) (w 0x13bc39785590a8a 0x8fc12b809f0bd6 0x88437282410b3e 0x28c3cc826103c2)) (q (w 0x12a42ad85ee8953 0xbd408d845e8e5f 0x12a42f789090e5e 0x8fc053809f0bd6) (w 0x95c372859f0482 0x17fc051879903c2 0x198204fc2610442 0x33c37740a38172)))) (q (q (q (w 0x12a61108702847f 0x2632330c0cd04ad 0x88412b8171015a 0x640c946e584be) (w 0x97c128897302a2 0xec4c642518136 0x1b9404d825104a6 0x96201dc25f0442)) (q (w 0x25ca128c16d05ae 0x5b416b82590186 0x9041218151088e 0xee01d825f0442) (w 0x17aa223c1790fbd 0x27c300803b08fe 0x27e37183be8077 0x1c005800d0b49))) (q (q (w 0x1b9625987ac8dc7 0x14a20b5c59b02d5 0x2282377c4f907fa 0xdcc3d8470382de) (w 0x49c3ab472f88ca 0x262a3d6c55b0bfe 0x1eb42f747df8076 0x1fc43d847ad8fbe)) (q (w 0x84c2328195096a 0x17ac222817312f6 0x11e423f85fb0bf2 0x1f7c2f783b908e6) (w 0x18023d6c7ad0c02 0x9942f587e388fe 0x1f7c2f787ad04c6 0x1f4447286588f5b))))) (q (q (q (q (w 0x17e42f788050a92 0x11e43ef85fb0bd6 0x19662ff847308fe 0x8d23e8c26709e5) (w 0xec2f681370276 0x228614085209113 0xec23e89790bf1 0x180c27782670bd6)) (q (w 0x13741da48e58f5a 0x180c2a688e49213 0x7f43e948e58f5a 0x25ce1b684408fa7) (w 0x4ec1cb84ff09b1 0xd341f9498b827a 0x1d061fe874087e7 0x3242fd8737101d))) (q (q (w 0xd6418885a508e6 0xed415a84ab0042 0x134c1ca82cd0a52 0x1cde47286010bfe) (w 0x228627b85531141 0x3f409e873709b2 0x180c09480f701be 0x8c414080a70f5a)) (q (w 0x17b4444813b026e 0x228411847378076 0x4ec09b803b0bda 0x17ac191897a9143) (w 0x11cc029800b0bf6 0x841ac83110b4a 0xe541dd83b501b6 0x4f42ff88a109b2)))) (q (q (q (w 0x3dc07180df01fa 0x29c3d686030252 0x4ec09b82310502 0x180401d85ed1112) (w 0x45a450c73711ca 0x6b4064807705ae 0x173c03080670b4a 0x1cdc1fa88a1023a)) (q (w 0x3f407b80df01c2 0xa043a085f70252 0x4ec44480a70462 0xec2f681370bfe) (w 0x137441783b491cb 0x148437486ff01fa 0x8d411880a70502 0x17b409b813b025e))) (q (q (w 0x1eb430185570076 0x163c15d82cc905f 0xa4c068858b077e 0xff444482310862) (w 0x23942f7882f0bee 0x6740cc81370276 0xec2f687ad033e 0x34415d870c91cb)) (q (w 0x163c2d183f30866 0x664149858b0b1a 0xff43d6819f033a 0xd7c26987208333) (w 0x16a42be819d86c2 0x48421983f3069a 0x22244c582310332 0x17c409b813b07fa))))))) (q (q (q (q (q (q (w 0xec2f687ad0bfa 0x24642e7419991ca 0x22841fa811b023a 0x17dc41785ef0e6e) (w 0x6663d686030332 0x10ca0cfc2270fd1 0xa04431429386f6 0x66430285030462)) (q (w 0x1eb430181370276 0xb9a0ccc03b0bda 0x20b411a435f8242 0xec2f681370276) (w 0x6642fa83d7073a 0x16362ff86e28b17 0x132426884bd06a6 0x114c013815f03fe))) (q (q (w 0x1414158829d08aa 0x126446f86e909b6 0x1d4a2e7c03b0bfe 0xec2f681370276) (w 0xed4184844c8be3 0x4dc44480a7073a 0x12440cc85f5027a 0x173c2fc85f10a4a)) (q (w 0x127c1c584d0827b 0x4f609e8602889b 0x4f22e7c2a90dfd 0x98c17a413d8fbe) (w 0x17c609e85ef0426 0x17c22fbc58b0fc5 0x17bc2fb85eb024e 0x4dc1188281027a)))) (q (q (q (w 0x4f609d803b0bda 0x4f432c853f0c05 0x25ea2f7c58b0c02 0x1414185858d063e) (w 0x17d424c852310b6 0x6c2d2458d8332 0x95c0ca818f0452 0x25ec0b98325078e)) (q (w 0x84c0cc85f504c6 0x17e42f7858d0ac2 0xa0423984790bf6 0x17d41ea80a70462) (w 0x11fc2f582350332 0x4ec2c58601027a 0xec401d85ed026e 0x29c0cc85f5073a))) (q (q (w 0xbfc221403b9112 0x4ee130880a826f 0x1b9209ec39d1255 0x15542e741998a7e) (w 0x162e2a3866e8887 0xa522c6c4810dcd 0x494469429584ba 0x16c001805c8b4b)) (q (w 0x11d423d868e8007 0x17600688a280b7 0x13741da8027119d 0xabc37c88510a4a) (w 0x11fc47745cf816e 0x17b62a389168bd7 0x14922f7c26709dd 0x14c06c45f186ae))))) (q (q (q (q (w 0xe6405e83c08beb 0x150c29b45f7862e 0x2f41df45f98a06 0x16042d884048bf7) (w 0x22fa202c66d0d5a 0xff436040b98172 0x12f419380408b03 0x25cc21e404183d2)) (q (w 0x16c61c5843e864f 0x17f6163826304b1 0x260a2ffc3d5075d 0x47446a46018442) (w 0x104406282d48c07 0x10042944005800a 0x100c375460589fe 0x1a32cc03b0802))) (q (q (w 0x1bea337c38d070e 0x13841da45418a82 0x10cc1a684308dc7 0x1b9601d876c869b) (w 0x15aa373c03b0f15 0xec2b2456b8076 0x15a601d85688acb 0x16122c1c03b0b05)) (q (w 0xec2bf45858076 0x159e01d85668aff 0x6822bdc03b0af5 0xec32e41a18076) (w 0x601d80008cbb 0x1baa37cc03b110d 0xec43946eb8076 0x1c3601d89048df7)))) (q (q (q (w 0x1baa01dc03b0bb1 0x15342f745d986fa 0xfcc2cd85aa8e6f 0x166e22287dc87e7) (w 0x16ae0e381bd0995 0x15de0a485690aed 0x34003800b0b99 0x15ac19b47538d0e)) (q (w 0xe9406383cc8edb 0x3ec08180fc8f17 0x65400d818e8207 0x1f7e26f851c8f5b) (w 0x7360e681cb01f9 0x1f8e2be85a907e1 0x8c411980150aed 0x100c18a83bc8aef))) (q (q (w 0x6860d0887c8fd3 0x119a405c25f0ee5 0x1e0a0bac175064a 0x1cf2416c3fb07ee) (w 0x96412a873d82da 0x1cf4328482f84ce 0xb4c29d465184b2 0x28e12f80a28e7b)) (q (w 0x214626d84e304fd 0x11fc431c2130c31 0x21f601a87b090e7 0x122c232803f08c5) (w 0xc9449b4887891a 0x122c10b87609113 0xcfe2448345067e 0xcfa3b0c47510c5)))))) (q (q (q (q (q (w 0x247c13484f507b6 0x69c2ad845308aa 0x1a9a134c48d0912 0x2582134c2690ec2) (w 0x1a4a19fc933073a 0x11c430c426984d2 0x13d2134c21304d2 0x15741ec84f584ca)) (q (w 0x221c00b87b10d0e 0x12341a2848b08c6 0x1a9a134c2690d3a 0x21c2134c26910e6) (w 0xc4c3d243458b0a 0x157623583d984b6 0x114a3b0c5230d55 0x69c431c455123e))) (q (q (w 0x131a438c48d0912 0x5c34385590722 0x131e24684890916 0x1234247839509cd) (w 0x221e23f861890e7 0x9a410c84c70d4e 0x1f720d3c1ab034e 0xb920d5c48d0916)) (q (w 0xa2c3b044c78242 0x17fe1ce85fe8ec3 0x69a3eec39d0049 0x4742f141a78356) (w 0xb9c1348647042a 0x122424787608bc7 0x154c29247618502 0x7b43b085e29143)))) (q (q (q (w 0x1662134c2690c8e 0x2ec3f7459982a2 0x97c110825710e6 0x178e33c81a70d3a) (w 0x18c23b0c3970779 0x64a2f1c2690bc6 0x97c110823f0b32 0x97c1108257018e)) (q (w 0x16662f182690c62 0x16640c582210cc1 0x62e13486310bc6 0x1a1a134c2cd0d6d) (w 0xff43c845998ab2 0x69c23b869c8bc7 0x62e0c586618c32 0x9aa35bc28b046d))) (q (q (w 0x11523c8c2590442 0x62c2468489030a 0x62e01f832a830b 0x1a4c0d3846f0d39) (w 0x145a0c2c661030a 0x122c26441a789f2 0x156c330c1850912 0x228e2a6866090e7)) (q (w 0xa4a45fc5450cc1 0x19e409084cb07fa 0x122c1ed87cf0d0e 0x21cc32381850912) (w 0xa4e45f84f30d5e 0x178c357468784c2 0x61445f84cb06f6 0x21cc32384890916))))) (q (q (q (q (w 0x12261f686e6830b 0x99c30c81430461 0x19e41ce84e70436 0x1a1c318828b030a) (w 0x191c3558293091e 0x61643988a3091a 0x1a4c343826710e1 0x19842cc8293030a)) (q (w 0xa4e01c832a830b 0x8ca245c02302bd 0x6ac443448d8502 0x1a9a0d5c1850d4e) (w 0x6ac34e818508e6 0x6ae054876c830b 0x14a2247c21d0461 0x10ea2ccc3ff095a))) (q (q (w 0xef22f1c41107aa 0x186618b83970802 0x1ce2318c5670b6d 0x30c3e44647856a) (w 0x15aa330c3a10452 0x145a33cc0bd017e 0x1aea343c4fd050e 0xf43d8469384be)) (q (w 0x1a9e09087388d3b 0x160a355c26305e5 0x1aaa357c2b9056e 0x155c49146ab858e) (w 0x1ce605a87b48dcf 0x3621c0c3ef0701 0x1502023c047017e 0xc741e04541882e)))) (q (q (q (w 0x230a3b6c6790ad6 0x100c1de87b586ce 0x21c620b85ec8f93 0x145a439c2db0331) (w 0xb3c2fc4887892a 0x228e27e85168bf3 0x191245fc6dd0c6d 0x234e240848711b2)) (q (w 0x204a46ac2a905e1 0x8da409c86f054a 0x1b9a0a2c289028a 0x165c15d486f8932) (w 0x221e14688868b2f 0x119a472c4e304b5 0x21ac12a48ef82f6 0x121426c490589ee))) (q (q (w 0xa2411b4485890e 0x13fc19b41418282 0x14bc296836709ff 0x1404137852c922f) (w 0x2466259880e8a03 0x123a09bc59d026d 0x152c4a2448f850e 0x154c2aa863e8a97)) (q (w 0x24ae00f89749247 0x24de22284b308c9 0x251629f85530d19 0x114a4b9c5530c51) (w 0x614161497589b6 0x6b60c281ac8587 0x12c2160c1850581 0x6143ba44b1830a))))))))) (q (q (q (q (q (q (q (q (w 0x1cce0c287328eeb 0x1d9a3acc1850eb1 0x61414e4767830a 0xa6e0c2829a853b) (w 0x1f8214bc185052d 0x61416e47e1830a 0xa560c2829485bb 0xb4a37ec1850df9)) (q (w 0x61440442d3830a 0x20360c2880c9013 0x1bda003c185000d 0x6140e046f7830a) (w 0x8360c2820c8383 0x32005c1850015 0x61444c400d830a 0x22360c2888c9133))) (q (q (w 0x1e82452c1851149 0x61410747a1830a 0x20160c28804841f 0xf423abc1850ead) (w 0x61444543d1830a 0x19be0c2866e9117 0x20ba02ec18500b9 0x61439e482f830a)) (q (w 0x1dde0c287768e7b 0x18da0c2c1850ca1 0x1f82328c6210bf2 0x17ca3f0c55f0542) (w 0x32412c4983800e 0xa462b382909317 0x8143f2c4b70fc9 0x1284291498d82f2)))) (q (q (q (w 0x3400585ca931f 0x49c40f4991800e 0x1aae10986aa903f 0x260e006800b1305) (w 0x25a24c9c14f12f9 0x342d64969829e 0xafc1e84997800e 0xb124ccc2f505de)) (q (w 0x266414c880d07a2 0x89c07f827e858b 0x8c20c2c185035a 0xa242c1427f89aa) (w 0x9fc28c49998506 0x267614486ea9337 0x42414e81fd0115 0x7f603080f501fa))) (q (q (w 0x36a4cfc0790115 0x82c0d64045808a 0x3840d649a183fe 0x3f407b80671347) (w 0x54c40549a5853a 0xb5c16881ac9017 0x98c09a82c4934f 0x7ec10381849353)) (q (w 0x1b420c2c2c905da 0x10943a941fb8942 0x82c26446d1883a 0x2c4cb47538966) (w 0x26ae1108970932f 0x94a4d6c17304a5 0x5c44c549af89c6 0x26a62ab89a89363))))) (q (q (q (q (w 0x26ce06180c90b99 0xe6a4dac1b105cd 0x6e4118439b83b6 0x154c1c2843e936f) (w 0x1d5e2af87569373 0x1da64d387690359 0x1d5a4ddc83705c1 0x12644ba47578252)) (q (w 0x59c0c7497591be 0x83c17849bd8f5a 0x3240618666937f 0x1cbe39784669383) (w 0x1c124e1c1bb0521 0x21f40ca47058582 0x79c1b981ad0416 0x138c12c86c50c76))) (q (q (w 0x1e6a43ec257044e 0x12dc232479b829e 0x6b43a78222938b 0x1dfe091877e8447) (w 0x26e24e3c4150c49 0x107431249c9882a 0x273608f85e49397 0x1b1a4e7c55311bd)) (q (w 0x11143c449d1823a 0x272e21289ca93a7 0xa5c15284bb0ecd 0x1d9e0b9887c8977) (w 0x36243ec2b91375 0x199a4ddc0bf0092 0x5cc39749d581be 0x275e4d3882e8e5f)))) (q (q (q (w 0x16e24ecc77f0bc9 0x125a4edc0c30192 0xb5c12d46318c62 0x277e064872e93bb) (w 0x269a4f0c0e301e9 0x154c34449e3829a 0x279e2aa864893cb 0x6b24f4c7b108d5)) (q (w 0x27b629289eb8942 0x89c4f7c9c50359 0x27c64d3825b09c6 0x98c16285030309) (w 0x27ce1338766830b 0x1c0e381829d1131 0x22a44cc29d0a41 0x225c00b49f5824a))) (q (q (w 0x27e60ef81c093ef 0x9624a4c11f1291 0x3fc07d49fb83ca 0x1f40d649fd81fa) (w 0x184423d868093ff 0x130626088ea9403 0x23ae315847b0c0d 0x1302501c15313a5)) (q (w 0xb0e40682a70586 0x1306131816d1379 0xb04176889f041d 0x12d441242ed82b2) (w 0x17c43f684c90a0a 0x218c22981c3037a 0x190c24c844508aa 0x5fc23d84750c82)))))) (q (q (q (q (q (w 0x1d4e25087528be3 0x209a3f6c4730c85 0x27b244fc4b3096a 0x148426d850710ee) (w 0x5e439f8468937b 0x6fc264473f896e 0x1a744f849ed8942 0x4a40bc89c908d2)) (q (w 0x1abc1724a05853a 0x39c1f54a078df6 0x28260cf81ac87d7 0x1342505c21f0469) (w 0x28364318455037a 0x283e43181bd08a9 0xa7415884b71409 0x28464d38116940b))) (q (q (w 0x27de26d84f713ed 0x12c2509c1290881 0x269c5044a15934e 0x1472504c523094e) (w 0x10744cb4a17894a 0x286e090845e9433 0x277250ec21d0dd5 0x70c22c49dd82f2)) (q (w 0x2886034835a943f 0x20403e81e913d1 0x28e11080a283d3 0x26aa3eec3d50fb9) (w 0x154c22649ab84be 0x21c60968870889b 0xcfa2f1c1290bc5 0xa6c111433f87ae)))) (q (q (q (w 0xb1613182c48447 0x1020f1c1e303d1 0x137c4824041896e 0x204e167881283d3) (w 0x245a0c2c5430309 0x152425d454385f6 0x1b9642986e48977 0x1022e7c95d0b9d)) (q (w 0x1524409404183ca 0x150e429854283cb 0x282225dc2a90975 0x4940fe4813853a) (w 0x24163ed890083fb 0x27aa3ecc2af0fb1 0xa7429085250a0e 0x141c3cd81ac922f))) (q (q (w 0x249a409c81309b6 0x137c12d495d823a 0x271e20589c693d7 0x25ec3b383730d39) (w 0x117c30d459b8b36 0x269c3fc87688d3b 0x1fe607181128ecf 0x10fa504c7ef0d45)) (q (w 0x271c21f4a23870e 0x11b430a4a258252 0x1a0a02dc05b0c26 0x184a513c61108ea) (w 0x28ae23f8a2988f2 0xb4c25089ed0a3d 0x187a4f6c1990966 0x102c21e4a2d88fe))))) (q (q (q (q (w 0x28c62718254945f 0x25de222897711ed 0x14fc0cc875305a5 0x1d4e239868e8333) (w 0x12ac12d82b50a5d 0x2ec233846909c6 0xff439083bf0626 0x28ce06485c28a5f)) (q (w 0x1d4a51ac4730c59 0x136c290475388f2 0x66c1418576946f 0x48422f861e9473) (w 0x1cfe39f89169477 0x1b62246c48d1379 0x1b66166852906c2 0x135c2468a1b0c0d))) (q (q (w 0x12364398a3b0e7e 0x12342a68a1b0c35 0x1cfe2a9872a891b 0x1a7251dc45f0c21) (w 0x26f234eca3b0e56 0x263448b4a05940a 0x281451dc5dd131b 0xee434e8a3d823a)) (q (w 0x1a742a689e48d3b 0x51c01d448d891a 0xefa01dc145046e 0x1abc1714145817e) (w 0x1a5439f86808d3b 0x186c39f861093cb 0x12644bb896a8e7f 0x1d8e2a88762947f)))) (q (q (q (w 0x26324a7c0af129d 0x1d8c08f85d50a9a 0xff4328498d88be 0x12344c6465187ea) (w 0x1cac132863e931b 0x263428886d309de 0x17e412746d3891a 0x1d8c30445f987ea)) (q (w 0x1b52369c48d0da6 0x85c46a46d58586 0x47c2f28763858e 0x235630d845f0236) (w 0x23524c6c023076d 0x1b4c24686490aaa 0x186c51f8880891b 0xbc410081c091ab))) (q (q (w 0x123446a86889483 0x60411b448d8da6 0xff40f4418185ce 0x14840e5851c83d3) (w 0x28540fd861f03d2 0x9ac22f80d70176 0x7ee24684e905be 0xdf4197872d0e19)) (q (w 0x10cc36a861f009a 0x18242fc80dd069a 0xee422f860b0c2e 0x4842f841fb83f6) (w 0x245c10182f0865f 0xcbc16385f18552 0x1d8c2e8432f8236 0x48408d832f0c12))))))) (q (q (q (q (q (q (w 0x7ee24681fb023e 0x95415884df131d 0xcbe274826b0962 0x131c2b482830df5) (w 0x22fc356866d05c6 0xad426f81e90dc2 0xa744c744c785b6 0x15a434e45f9942a)) (q (w 0x18bc31186210c6e 0xa04369c53f0466 0x86c26f84a10a46 0x1e8a36ac1af04aa) (w 0xb8c369885909aa 0x131c25085230502 0x28540d786d5056a 0x12c02381fb0a22))) (q (q (w 0x35c05d80bd01ba 0x11e24684e904d6 0x28540d184df0bf1 0x7a60f485f8898f) (w 0x68c26386dd0c3e 0x11c06b80bb142a 0x155424684e904d6 0x7a4326404783f6)) (q (w 0x285419781a305b6 0x17d20f4c4e904d6 0x155409081e90176 0x23c402381fb091a) (w 0x11e023812103f6 0x8cc160817912d9 0x7a614082a7101a 0x1dd20f7c1ef10e9)))) (q (q (q (w 0x137426f82570942 0xb8c3ef86f283f7 0x285447382810396 0x9ac05d845f0c12) (w 0xa0c50344c789d2 0x194c0a081810ad2 0x25142a989230d0a 0x37405f80bd0096)) (q (w 0x154c3084141898e 0x123402384c70282 0x50422f86068283 0x7ec290414181ae) (w 0xa720c0c525146e 0x8cc10d825702f2 0x13a413581810502 0x22c26d87f083f7))) (q (q (w 0x4342fc82110b9a 0x68c07e80f9016a 0xcbc3e680670562 0x13a413585dd142a) (w 0x248c08d811d0aa6 0x2ec0a0804703f6 0x154c0c041fb891a 0x18a40c0ca150562)) (q (w 0x9ac02380bb03f6 0x3f20fdc48d09d2 0x17d2141c061016a 0x19bc04641fb83f6) (w 0x10c07a80e30212 0x23f406c8061016a 0x4742e881810176 0x11c0fd86090c22))))) (q (q (q (q (w 0x46c24684e904d6 0xdb404841098282 0x27aa0a0c07b022e 0xbc429081c102f2) (w 0x7a416385550303 0x11c31481090176 0x4ac14f80dc8383 0x18442fa81c10236)) (q (w 0x602023c0470212 0x70605d82c703d2 0x2ec16382a90301 0x1e520c0c5f50aae) (w 0xb1c15485571482 0x60430381c101b2 0x424023812f0aae 0xbbc4fc82f4808f))) (q (q (w 0x60628887848213 0x15a40a384990d29 0x12840d681d11332 0x89c29182350466) (w 0x1a9412d89eb0436 0x1cea0a3c6490cca 0x269c35983fd0942 0x2fc0a382b505b6)) (q (w 0x35c0b980bb017a 0x11c39b86490242 0x7064ca825a828f 0x7ee119821b0ede) (w 0x9cc14fc1df0359 0x277c0df84e304a6 0x5cc13389f3031e 0x4840b981fa85df)))) (q (q (q (w 0x8dc09f82ef0c92 0x11c1dc81470502 0x51c39b8688828f 0x1cdc3194147808e) (w 0x17ba0a3c047028e 0xe1444841fb8a9e 0x82c385851d089a 0x5cc4de89f10396)) (q (w 0x35a177c0bb03f6 0x192421483b9147a 0x51c2a981fb05de 0x15442f74147808e) (w 0x7442f818c83f7 0xf444c483dd0766 0x30c4e084e5044e 0xd2416385fd04a6))) (q (q (w 0x63a0c6c17304c6 0xba4160851f038e 0x98c4b8825909be 0x632174c2c502e6) (w 0x20320c6c1fb0772 0x84c2cd82a70982 0x6342ab8263137a 0x51e02381470772)) (q (w 0x8cc1b082b91339 0x135c2698397059a 0xff42978855069a 0x3740f688d0831b) (w 0x47451d41fb85ce 0x8dc09f81fb0242 0x1dbc4f842ef82e6 0xff4219837b0e16)))))) (q (q (q (q (q (w 0xbbc31486370242 0x14ba177c19902e6 0x188431f864d0e3e 0x6644de828105de) (w 0x204c331419982e6 0xbbe0b989f10346 0x214c29782fd0319 0x2ec177418d87fa)) (q (w 0x5cc090818d01ae 0x27ac3bc8464831b 0x128429184db09ee 0x7f42ee42ef93e2) (w 0x36405a811d0086 0xbbc05d89b301ae 0x6344a2818d02e6 0x8543f2418d8a7e))) (q (q (w 0x48408e85dd053a 0xa0411b813f03f6 0x1b620c6c173031a 0xd3429784d3072e) (w 0x18a431b812107fa 0x14fc0c6862f0c46 0x1eca0c6c17308ba 0x6620fdc44502aa)) (q (w 0x51e0238147031a 0x12ac23486c507b1 0x134c1668529056a 0x215c0c6c3fd0a5e) (w 0x6640a3863f02e6 0xc0c31d4147808e 0x154c5024199860e 0xc420a3c1470772)))) (q (q (q (w 0x7a417441fd86a6 0xb1408d80d70176 0xb0c0c241e98aaa 0x18a40c68636830b) (w 0x6144d4817303d2 0x632023c047028e 0x874119414782e6 0xad44d7846a830b)) (q (w 0x27c16683130956 0x17ca0f4c3bf0786 0x2bc3df42c3815e 0xa244da823685d3) (w 0x133c06488e285eb 0xac40ff84b713e2 0x5cc4de8703122e 0x13dc44b855c865f))) (q (q (w 0x13dc43584db09be 0xf661dc832e87a3 0x137428288a50769 0x2c0068300889b) (w 0xed2235c30f0616 0x2294006848d860a 0x245a260c00b000e 0x3244f444c782f2)) (q (w 0x1f9c50a89c909c6 0x12dc0bc81a30252 0x9ac1dc8917099f 0x4743ae8a1489a7) (w 0x245c51d81a3009e 0x9ac26986110c7e 0x134e0a383d987b2 0x148405d82b11429))))) (q (q (q (q (w 0xb8a0f4c3d103d2 0x131c0f4451f8242 0xf741d841e987fa 0x7a22a8c4e50a5f) (w 0x7a61ec84d304d6 0xef21ecc0c30331 0x170217dc2fb05fa 0xf0c04f865d06ce)) (q (w 0x134e01e825886cf 0x1cbc14e80c905dd 0xf741d884e1138a 0xac44f8455d82e6) (w 0x1572177c17305de 0x11fc344455d8772 0x29c2a9855d0c22 0x148a0f4c1e9008e))) (q (q (w 0x2714232829d0986 0x150a2aec4dd09c2 0x19e412a834d056a 0x1c841df80bb01a2) (w 0xbec1d884e5072a 0x2ac05383b907ba 0x51c13583fd0852 0x26e20f4c04703d2)) (q (w 0xec41fa83dd0252 0x148422684dd07a2 0xaa426384430dd2 0x11c05381e90772) (w 0x1afc1608a408887 0x113615480fd039a 0x7a60f485550885 0x245c197826b099d)))) (q (q (q (w 0x154412944438772 0x131c19782d704d6 0x29c1dc8443122e 0x2fc46544cf808e) (w 0x154623f86068a87 0x18cc2678973028e 0x113448444cf83d2 0x155c09a86e70a42)) (q (w 0x76c166444d8552 0x27e1b3809f077e 0xf42166c0a70899 0x19441548521098e) (w 0xb7c2aa82cd0c52 0x7a602381e9099e 0x14141b3c39f0e61 0xa64107880887a3))) (q (q (w 0x155c0978109054e 0xa6639b81e88213 0x1cfc4bc847d13c9 0xa6614c81e909d2) (w 0x6344fb81791131 0x7a414c854d07fa 0xb8c15b86fa83d3 0x140c4f6429985ce)) (q (w 0x29c2268442854f 0x110e0f48047128a 0x251422182a70d19 0x1574297444383d2) (w 0x17e2197c173065e 0x2ec26e84e50fce 0x14c1ee80db0762 0x187c326826b0242)))))))) (q (q (q (q (q (q (q (w 0x29c2218429065e 0x7a443983b9008e 0xb1c09385f0865f 0xcbe19784438aaa) (w 0x1b8c013801d12cd 0x30c4ef80c90b86 0x1a62226c26713e6 0x187c4bc84c788fa)) (q (w 0x29c19783b9089a 0xa9a023c1e9008e 0x11e19780470a7a 0xc44010801d0119) (w 0x10041cb83be83d3 0xcbe09289a4854f 0xeba046c0750119 0xe7c1d743bf8622))) (q (q (w 0x133e2728252889b 0x5040878715022d 0x1442f2414180f2 0x25d4282846a8a07) (w 0x2384235453d91be 0x126448188fb096a 0x17061c589968abb 0x122e22c848b0769)) (q (w 0x2492204c4090fed 0x257c0d642cf859e 0x136c283879b1342 0x102c39845f18932) (w 0x1946282839f0bf3 0x14f21dfc025077d 0x136c4a045f18be2 0x237c3ce86e912f2)))) (q (q (q (w 0x13741df466f8932 0xaa42928521093e 0xefe00583048553 0x253c39c84dd142e) (w 0x45a290c46b075e 0x8140d646bf8072 0x12e02587ba8da7 0x1d6a0cec19d0865)) (q (w 0x28a236ac0b7055e 0xff40ce46d988f6 0x5ec0ab85b2833b 0x37c12d89dd035a) (w 0x3ec08080ff01c2 0x1b5441d82210fe6 0x16c02380b7055e 0x184188405b8db2))) (q (q (w 0x1b664b283ae81ff 0x148a1cdc39b0a51 0x14a6157882109ba 0x1d820a0c2050281) (w 0x10cc1a683f3065a 0x11a196c19d0862 0xee42f583dd0a52 0x16c214849909d2)) (q (w 0xfce2aa894680b7 0x14a605580a90ad5 0xefa254c25f0951 0x1eec2b443bf800e) (w 0x1b9e0618a328dc3 0x190a374c9a71361 0x1d4c24c8473130e 0x1bee23c86408de7))))) (q (q (q (q (w 0x28c4d580c907b1 0xf6602d86f3008e 0xcb2379c4730d45 0xff4429891b07fa) (w 0x14444b786f30242 0x12a4023875307b2 0x154c2e7405b80b6 0xf664e4846a865b)) (q (w 0x122a254c1250da9 0x4bc304448b943e 0x1c0e1cf87868dab 0xed2385c0c904b5) (w 0xc741e1470d816a 0xe642fd431d817e 0x17ee37485c28733 0x17c62a985f1139d))) (q (q (w 0x17aa374c21d1471 0x11cc02d86831352 0x11cc2a086828e3f 0x150623986a300b6) (w 0xfd41e885b10981 0x154c05380ab013e 0x1f4a396c1291392 0x3642f080430722)) (q (w 0x190c32d872d12ba 0x1cb62a98129122e 0x237424f86511321 0xb5c39680bb13d6) (w 0x154c48b89c902da 0x16c34185eb0252 0x1506239871f0a82 0x1a0c2a0832d0c59)))) (q (q (q (w 0x17ac2f8805b08e6 0x150602d84730d06 0x1eaa328c40b1321 0x1f0423242bf857e) (w 0x11c2a0471f88c6 0x1cc623c86808e5b 0xcb4396405b80b6 0x5ec385405b80b6)) (q (w 0x148c22883b6865b 0xec426e82af109e 0x16c27483b907ba 0x114639680b70e5a) (w 0x173c02d8a3f0a81 0x17c4228855308a2 0x279a02dc05b08a2 0x159c2c344518a9a))) (q (q (w 0x11bc309454183ee 0x161e23786948acf 0x1852385c4770acd 0x1c2e385868f08fa) (w 0x10cc1c184a90bc9 0x12a635983fd0242 0x173c396c0470e15 0x1cfe11680468e77)) (q (w 0x16c254475b8e16 0x14fc228875b0c66 0x114602d86890e76 0x11a254c12101b5) (w 0x1c2c228854d0b9e 0x11442a9873a88a3 0x118c3a281ac8e17 0x136c284850b10ee)))))) (q (q (q (q (q (w 0x152425988050a6a 0x11fc30b42c98592 0x1c9229ac8170a17 0x19dc356873b87ae) (w 0x1a9429a86908eb7 0x14d6356869b0eb6 0x14d43ad84790d49 0x1cec23986a48a6b)) (q (w 0x14d629a86770d5a 0x1d6e1ce83d50795 0x203a3aec7fd0999 0x157c4974761896a) (w 0x1dd606683288ec7 0x1a4e15a86930a15 0x1a6a3bcc7750ced 0x1de23c3c17308e6))) (q (q (w 0x169a3bcc6770822 0x9523cac0c7019e 0x121c29582b5019a 0x2ec399479b8906) (w 0x185c501869a8f47 0x22e4352847f08e6 0x97c38087948f57 0x25c4237869a8e03)) (q (w 0x220c30b825f0e02 0x1a1411087ab0d22 0x9843cd47018cee 0x1a4c40847958442) (w 0x1aa406687950d4a 0x1a4e33b84830e02 0x1aa423982ef0d35 0x1e1c2fe864511b2)))) (q (q (q (w 0x142c06684870902 0x19dc3bc86930c5e 0x33409e42ef8a6a 0x1572285c3f5090f) (w 0x142c429455d8a9a 0x19dc29a82ef0d4a 0x142e2ac868a85df 0x6b221dc40b0875)) (q (w 0x157c35545358422 0xf1c3ed87b08bfb 0x11942338257096a 0x1a4e01f825a8c8b) (w 0x1aae2ab85051229 0x1cb4162825d0ded 0x4bc2ab82c510de 0xa8c2ab82ec858b))) (q (q (w 0x9743ec825d1096 0xf5415442a38aae 0x11ec33d42a98aae 0x994154860f0ce6) (w 0x2542084c2c50212 0x1484206875b0f16 0xaa61ce83d50fba 0x14c06e811b1371)) (q (w 0xaa416684150c1e 0x122a166c5570d56 0x147429284db09ba 0xb342358879094a) (w 0x155c15181090552 0x4264d482c50d56 0xa8e22a81c510c5 0x118a154c407127d))))) (q (q (q (q (w 0xc02162c4bf063e 0x35a166c0cf018e 0x2332009c0db0026 0x129609082ed83e2) (w 0x12fe42188450afd 0x148648c803f126d 0x1d041a683ed066d 0xaf427c836107fa)) (q (w 0x4842c2857b0b22 0xc0c18283ca857b 0x5c25586ee8a4b 0x13d62ad84f48aaf) (w 0x1cca13ec11d04f9 0x36c06e80bb014e 0x17f609785fc8d57 0x1eb437bc20b134d))) (q (q (w 0xe5c1f083bc8e03 0x1cb61a887e2877b 0xca23bcc2b50d4d 0x3344c04329881e) (w 0x1e2e4ae800e8f0f 0x15a41cb84010289 0x168c05580a907e2 0x168e163825a828b)) (q (w 0xeca3cac0cd0ecd 0xeec21943b387ae 0x1e6e20389308777 0xe1e1c3838d104d) (w 0x5440a586e713ad 0x19323d5c6b30c6e 0x1a32150c1210542 0xa8611c82a109e2)))) (q (q (q (w 0xa8402987a301b5 0x187c3598239047a 0x8f637382568473 0x2dc13082210481) (w 0xdfc1f784348543 0x1d8618f87608f47 0x18dc3d582390541 0x156439542398d66)) (q (w 0x1cae013898c8543 0x3f4092827d0bd1 0x156c32687ab8516 0xeae30f83ab09da) (w 0x29c3b284f50c99 0x1ad436c83ab0762 0x70c0e2805312f2 0x8b4395816502be))) (q (q (w 0x1acc150868d0c3e 0xb1c51884528757 0x1d9432646d984ca 0x57c0e386e70db2) (w 0x29c01183ad02ca 0x14c150868d045a 0x1b8c22941658c3e 0x38c44f46d9838e)) (q (w 0x1a3423b86a3002e 0x1b64227830b01f6 0x8b40af81c3038a 0x1b6630f81650542) (w 0x1c13e889d0bd1 0x1b8c1cf84530936 0x1cae145830f076a 0x7c39589790d69))))))) (q (q (q (q (q (q (w 0x59411686d90036 0x1eaa36cc61f0c9a 0x11440b086b50386 0x8b432686d90fe6) (w 0x187c1eb867f0542 0x156c277416582ca 0x59436cc26508a3 0x94a0b2c6b30756)) (q (w 0xf0a11ec23d13c6 0x1e042f743ab87f6 0xeca395c6b302ca 0xf5c3e843b3873a) (w 0x5c410d823c8f03 0x1f3414585c30462 0x4fc13381810d6a 0xa044fe41818dce))) (q (q (w 0x94c0b98a08847b 0x8f4118821b09ae 0x99c4d3882f0176 0x60400f814d0046) (w 0x17bc09f87810cfe 0x1acc11c81650e56 0x11140ba861e82cb 0x170a0c0c6f308fe)) (q (w 0x11fc0c0861f02aa 0x139c1f288268303 0x243c227830b0642 0x8e61ce83af1262) (w 0x8f6067803f0b45 0x6f40e288070b45 0xc86067802302be 0x4c41908263047d)))) (q (q (q (w 0xf4c1fa88db0bd2 0xf54346823d847a 0x2bc2e180cf0472 0x8c1ce828b0c9a) (w 0x33c11e423f8c6e 0x74424c888a847b 0x1340a785650afe 0xbd422f80dd0c3e)) (q (w 0x1a3411e864d0242 0x170c015823907aa 0x87c1ce866d0d5a 0x8c11f86b5043a) (w 0x18dc11b82350436 0x2dc057813f014e 0x1daa11ec6f50473 0x118c3bb889f0456))) (q (q (w 0x137c052422b8faa 0x174072c70901ca 0x53c11583c5063e 0x1bcc0c0847f0c3e) (w 0x8e41ce844f0616 0x216a0c0c23d02ca 0x198c06681810472 0x6d4173418182ca)) (q (w 0x207c415422b8376 0x2ec06d804f0bd2 0x13c08d80fc809f 0x13e30f8161037a) (w 0xf44d680a10b85 0x53c131897b0582 0x56c0a6804e8143 0x160c07081d1035a))))) (q (q (q (q (w 0x7c011856901e6 0x46c33686ad0022 0xa3c10e821f01ae 0xf040168043046e) (w 0x16c35a823509ae 0x18dc05d80d9027e 0x13e16f86e70cfe 0x29c373801f10c9)) (q (w 0x163428b404f809e 0x1db435140f39336 0xd940798877043e 0x1b2c37182970782) (w 0x8c11884d509ae 0x4fc3368011004e 0x2ec33f805b0d6a 0x20fc02782810c6e))) (q (q (w 0x3ca0adc1650302 0x2ac1e0876d06ca 0x135426b821f0d96 0x2843518231046e) (w 0x70c0ad816702be 0x20fc31b804f0502 0x1ad409f866d0176 0x5940c0867f00b6)) (q (w 0x84c093879e809f 0x1c1414b40a184c6 0x28613180a10386 0x1b8c28b849108a5) (w 0x58448f84d5014e 0xa040e18231046e 0x4fc02d86b50c6e 0x57c01180fc81e7)))) (q (q (q (w 0x157c178415b9256 0x187c4a4868d058e 0xdb41c384268463 0x45c087808f07ce) (w 0x8c42f482c700ea 0x29c01180af0b86 0x49c0ad81bd10ca 0x19fc050892b01e6)) (q (w 0x97416386ba8047 0x6040b2804f0046 0xf8418a84048047 0x2c42fd404f8782) (w 0x1b9c39940a184be 0x54431b80a104be 0x7da050c6370296 0x15a42c480bf008a))) (q (q (w 0xb8c0e985830af6 0x13c365404585ce 0x114027c12101a2 0x87411b899b0156) (w 0x187c050828b043e 0x1ad409f866d0d5a 0x135c326867f00b6 0x1ad424a849308f6)) (q (w 0x8c0c0867f00b6 0x11fc0b240a182ca 0x13e26b804e81e7 0xb9c17181d30341) (w 0x266c1a8804f0456 0x18dc145821d046e 0x1a64079861f02a6 0x1ad409f86ad0142)))))) (q (q (q (q (q (w 0x19340c0867f00b6 0x28b2027c1650046 0xa0431b80b70c02 0x1354027851711b2) (w 0x60433f805b0d6a 0x13e0b280230c9a 0x5443d086e704a1 0x18dc1108a2d04be)) (q (w 0x1ad409f804f12ae 0x19fc011864d00b6 0x3f2011c1650302 0x258a027c0f504ea) (w 0xe1448840a1880e 0x56e222845681e7 0x21220b2c41b08d5 0xc2c1db41818a8e))) (q (q (w 0x87e3ce8634837b 0x1c2c118c54d0cdd 0x87c13386350473 0x8f61c788c6843f) (w 0xb5406580c50a49 0x9d61eb8626847f 0x87e31a8723043e 0x14c09088391161)) (q (w 0xc86192890e85ab 0xbc21c3c7f5002d 0x108c0f243c1852e 0xf9e132863283cb) (w 0xf9e1f384510c65 0x2741e683e509cd 0x11141ce83b10136 0x11ac24d88fa813b)))) (q (q (q (w 0x2743b08983080b 0x181c0ba81fb0be6 0x113e51a847f088a 0x1ca2249c11f01b9) (w 0x106c072444f889e 0x3961ce83ad08d6 0xe7407280af0769 0x7ec2f980c50ec2)) (q (w 0x111423f860702ea 0x3962278729146a 0x7ee46b89550655 0x113e02680490ac9) (w 0x15fe06681270225 0x168e48c85210f61 0x4422fdc5490fed 0xe741e5411180ea))) (q (q (w 0x18061b583cb87ae 0x19be20d84211305 0x14b235dc06d06b5 0x4943ca439b8736) (w 0xffc1be842e8d97 0xf8c04c816a8de7 0x8a406382568133 0xf8e029894a82d7)) (q (w 0x32c09289350119 0x2bc18885f306b2 0xdec01288b1075e 0xe7446d84330ba6) (w 0x13a41f386210242 0x1d2c2ac862907ea 0x1bd405a82c28623 0xc0a161c3111266))))) (q (q (q (q (w 0xf2c499813d0136 0xc44185866e8623 0xb0c01288b1075e 0x3341e642c3873a) (w 0x1bac14682ba86b3 0x14b446181db0a02 0xf2e2ce859509f2 0xb0c072c0e50c65)) (q (w 0x14062af893c8587 0x18444d88c70a69 0x165608f86c68a6b 0x39616183d701c9) (w 0x23a161c83910b5 0xa5c3bd466f80ea 0x216a100c201041a 0x14fc462420d861e))) (q (q (w 0x1bb6376873c8d8f 0xa7a1e2c3c50a75 0x96a139c273037e 0x5cc36284690792) (w 0x96c01b810e853f 0x22da01bc22701c2 0xd6a1e4c7b106e2 0x1c62032c30d00ca)) (q (w 0x9342b643a7874e 0x96a126c2210482 0x79e0bc844703ce 0x96c1b980c70f61) (w 0x9e4004846708ca 0x111411083a109ce 0x24058824c8013 0xe84273827b04ee)))) (q (q (q (w 0x6b2004c221088a 0x24222817911ea 0x6b411d897c8163 0x88404d81e704ae) (w 0x79e22280b10012 0x56422a81cb0489 0x2405881e713de 0x2a004c221088a)) (q (w 0x139c1cf846b0e86 0x1ec401e825b04f2 0x23d40d6822108c2 0x2c625a844510ee) (w 0x16b40f3c47f0ccd 0xc0211dc17b02ba 0x8ea126c4570f66 0x9344bd84c30e2e))) (q (q (w 0x24058846702f6 0x93442f8453088a 0x1114058846702f6 0x57412640b18012) (w 0x1194231817b0606 0x2c60588009088a 0x118c261871703cd 0x217c2d6830308a6)) (q (w 0x24126815302ba 0xc944774009888a 0x1114058800902bb 0x2c623584528013) (w 0x14b20f3c79104b5 0x16dc2be881106d2 0xf842df423b892e 0x14b429581d506d2)))))))))) (q (q (q (q (q (w 0xd44288882905c2 0xa2c38884f911b2 0x93611386fc83ab 0x146c0e9834f0dd5) (w 0x210c42282e705c6 0xb8613789c284f3 0xd3e19c833d084d 0x1762213c1330bd9)) (q (w 0xd34218843307da 0x1af40ed88c2888f 0xb3e2a482ce88c7 0x1dd228dc4170da1) (w 0xe8c3cd456d8822 0x15fe163857e8bb3 0xb822f6c36d0c01 0x120c1a242e18902))) (q (q (w 0x18060928766868b 0x8021d5c3150755 0xbec32e42018262 0x1b460548a0a8cbb) (w 0xf2a25fc831097d 0x20c413c43cb90a6 0x1bd623986a084f3 0x24ac02781c301f9)) (q (w 0xa5c07382be809f 0x142420440e78a1a 0x11d435041c38a8e 0x10261468602857f) (w 0x136c3a781dd08c9 0x121409b84d888eb 0xcdc200839a826f 0x1462242c4ff0b8e)))) (q (q (q (w 0x3e21f0c4fb07c2 0x104421e44fb80ce 0x171e1c888bc89ff 0xf6c19386510879) (w 0x19d402d869f0a9e 0x180c21b893e8c07 0x1a7c1ed854f06aa 0x153c509867500b6)) (q (w 0x19d402d869f07b6 0x10de206866a86ab 0x206c1c589b91321 0x10442a9843f06aa) (w 0x1ed21aac3550252 0x264c0d6436586ca 0x148a21fc4e3044e 0xdbc29e454f853a))) (q (q (w 0x12641f985550992 0xdbe2f582130ea6 0x1cca1f9c05b0c39 0x142c276453d84c2) (w 0x27a285c42907b6 0x5cc32245558d82 0x151425983868c07 0x142420e8536870f)) (q (w 0xe8c20d8840883b 0x77e0ef82188a6f 0xf1210cc22104ad 0xf5c1f143c591d2) (w 0x19461fe84628c8b 0xeda335c93d0d91 0x84436946c9861a 0x1564094866a8da7))))) (q (q (q (w 0x15641ed893f07b6 0x167435786bc8cd7 0x18bc3a083ed06c2 0x221c1fe86c30c46) (w 0x19ac314812109f2 0x87c27483e70c42 0x1bf623e86068d87 0x129437547058fa2)) (q (w 0xff4090843306fe 0x18bc252c721072e 0xadc09081ef0c46 0x240c31685990d7a) (w 0x189c1fe88c30956 0x18ac392863709f2 0x18843e886070e0a 0x87c07284e907ce))) (q (w 0x240c32a866b0c52 0x18dc1fe88c30956 0x87c382862b0e4a 0x394313866b0c52) (w 0xe0b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3173137230899041058820),(1,11275468937),(2,1040455223477985427),(3,119860593524869),(4,15504023733),(5,119860593524871),(6,119860593524883),(7,657604719426961424),(9,2147663877),(11,1121527164602957921),(17,17047003262),(18,14497235077),(27,7600914345112611504272),(29,2150185501824687082370019671310342),(32,8818507533770757832839),(34,144294180267732053650733324581469654499332),(35,139103724535895),(37,29139809861637),(39,76169410996186245452005524),(45,16979533911),(46,981897982156251301),(50,1062963875027230853),(53,140203706269883),(65,571993285661066193087746924678),(70,7674566190327542120583),(76,262472003489930288054682533909),(78,8523427206779501207699),(79,38387158331941711203450884),(80,1013430327178879126),(81,12148088965),(88,1062975421309206734),(92,109413554888838),(96,106115490029732),(114,14429880372),(115,120409476784302),(121,1121520017173315791),(127,1026932878448140429),(129,122608164176012),(131,122605681148044),(132,16980385985),(133,563003285842878496),(136,8191075029339883053191),(155,2474706541639984282934696663859250),(156,1324114368627269638),(157,136901949825159),(158,136904097587350),(160,5152286701149666038394332898271368),(162,8214690355266556165292224770646037),(163,1040424431178752087),(164,10773348923201055662084),(173,127008962543780),(174,127008761372807),(178,1031446924644434117),(181,118209849376915),(186,1040455773166313607),(192,1148544913673683120),(194,32989308690452),(197,126457663250599),(198,1040422781911310423),(204,1040424432454123652),(206,572010484829118496),(207,137451705696443),(208,4649056922773817245740),(211,69827377856572),(213,2150158270771006118239077111218180),(214,12483674284),(222,125908578574484),(224,6567788570246478528544),(225,140203236532443),(230,130303739035796),(231,8707709976289488437393),(234,38388006918186353922916405),(239,7084410009151618744464),(240,101167217893526),(241,1040455773099253903),(242,17114521793),(243,9150449856153273024662),(244,68916446482411162749247630),(247,571992889958408224),(253,77077507502626044578029774),(254,125358352932996),(256,106114751537292),(262,125908510998661),(263,12953534641),(268,101167217819798),(271,136901278269492),(273,140199880671404),(277,59927746158624),(280,139104932896936),(284,139104932397143),(285,172884214057994753364200401150315172708396),(286,923334141616988300),(287,1040453574210543748),(293,120409141018772),(294,105015374389413),(295,9371909852130196578344),(296,101166815191190),(308,572013783833829438),(313,12819341489),(314,1121515616307167284),(316,2535529008627506978150144409042976),(317,124258908332187),(318,35738154770449),(319,67623992074276),(321,103364831617157),(328,32038895677780574549164076),(329,126457663250575),(330,140750441848992),(331,12953559214),(332,122106193731489567527477280),(333,12685058222),(334,16980091054),(335,1071983719874019497),(336,2040033),(337,8707894651362471116941),(339,69825095983126),(340,1153045214363582679),(350,20771337609743961784390301584445521964),(351,1135033558257049641),(352,12953575596),(353,118210653585416),(354,1148544913740849359),(356,17114652865),(358,118210721669252),(359,17114456257),(361,17114325164),(362,1121514511225331753),(366,1153061707843354796),(368,4021678473083544305710),(372,12617777299),(374,562985690569449504),(375,876630),(378,292763115857379348),(379,80273342496835),(380,15101206595),(381,6308945987),(384,108311694327940),(385,109411205955716),(386,116008275722372),(387,124804368744580),(392,1121518367435563140),(397,463924093772251215),(398,56631157776391),(400,127008090284167),(403,1153045214162182304),(404,140202833797270),(405,126457663250566),(406,127006345150599),(407,139099899068561),(411,15053020595190753755202),(413,112709740839044),(415,1121522765952377038),(416,113809252466820),(418,4095636594410358423596),(419,120406322233476),(420,12953395335),(422,53332622811168),(423,1144037465621446861),(426,139103657795686),(428,122060287959250),(431,53330676514864),(432,572024229395554336),(434,69827377619015),(435,16779034843),(439,139103657533561),(444,127008023109777),(448,563003284902903825),(451,1148554809680838753),(460,6308945939),(461,13503588686185123004494),(467,1017933924859789459),(469,53332153065494),(473,136903627669652),(477,3579060209102335770647),(478,51133398310982),(479,981900731069595794),(480,9445602264932790157472),(482,631424985906125165845961572519),(484,9408965495159814340742),(485,314474552378742799696000467005),(488,16980361435),(492,9335083949321390432416),(496,68725852823612),(497,118761348997152),(499,106114952658996),(500,75868175800576053846638739),(501,1126021967331868859),(505,756672915240050728),(514,1040457422635385037),(516,68723839180817),(521,1153061707440578750),(526,140754602909886),(531,140202833854609),(539,1153045214162247887),(541,1013430327178821792),(543,125906095292585),(545,2072769),(547,2535563673064706714421764238442528),(549,37782953708079925550268453),(550,14698610884),(551,218257487446025),(552,16711688376),(559,2751725588),(561,69827377741871),(565,125908712800453),(570,9408970011955728621740),(578,1010197459362812227416389943362),(579,16711925975),(580,21104030009139818081447655068085469228),(581,584376917884746612275928268968),(582,882786900624064644),(583,68723436593188),(585,53327656263688),(587,1639370194458083372),(594,1416267478904393592026082797603550005943451689),(596,53330676203528),(600,1040435979876663446),(605,1148543262258602160),(607,14610384306913283522592),(608,1026940575633997972),(611,139653278580777),(615,116011228922022),(617,896320791800758407),(632,16711950520),(634,16711876801),(637,846771848440135825),(639,1153045214162247840),(640,1013428677173059744),(641,136349106503689),(645,138555177050236),(647,1144052860663316666),(653,140202699489376),(655,53330676531260),(656,140203236565127),(658,8191327264453851922564),(660,1842008535035191302),(663,1117015867253211284),(664,1157563659545428159),(666,7674683292164526555269),(667,14698602694),(670,136901345591444),(672,32038674262801896899411984),(673,5838733319),(677,1148541613997826208),(679,139105000063150),(680,98967321780276),(682,4685896380920384110596),(683,75264155684656063101804631),(686,1139547610426417249),(689,1040437078246555688),(690,1787965337157812228),(691,125355600699432),(692,1823994134176776196),(693,1842008532686258180),(694,1843415),(695,3318031),(696,77078171589914098054824056),(697,3219749),(698,3252517),(699,2028404386586195586886435954900998),(700,3285287),(701,1769972931565568044),(702,14352044320389790793794),(703,122060220670106),(704,572013784035155990),(705,1819512527466643500),(706,1842030525603495980),(707,136354743648359),(709,140202833805519),(710,15053034108739421585474),(711,3187007),(714,6509740049),(715,1842007436194955310),(716,572024229798355023),(717,1040457422366769321),(718,14942340130748496445506),(719,136901815607429),(720,3219821),(721,1148544913942167758),(722,62871226962398830050476096),(723,80273342496875),(725,130855843766437),(726,756685010740740136),(728,1153045214564819104),(729,1026900988382969956),(730,864771401797632064),(732,1134987379439861884),(734,269902968788186869195566759980),(735,274854729019115366590001463342),(736,8302016732800855900200),(737,1143994578694602878),(739,8301823051074750234764),(740,963850593599782998),(741,1035908187637710950),(742,1008886589873487968),(743,17181941941),(747,1126026915805282482),(748,1013430327178879111),(753,15101255888),(757,15436415097),(758,136903627776207),(759,17181909161),(760,139103590686889),(761,810728206269186100),(762,2751643668),(763,6912925715),(764,137454054760658),(765,1148555359436914881),(766,15101075625),(767,15101255876),(768,122057334636689),(769,8523413694878959681705),(770,69826371084375),(774,68915560935102388437680265),(780,69825901322327),(786,1117012568181407864),(792,32947139744644019507281964),(797,127008761233577),(802,1121514518808436768),(803,860256252667011104),(808,572025878663061551),(810,1035926876180766772),(812,2576128491667288936085707345477676),(814,1787980734951243780),(815,14563614787),(816,147),(817,139653278580857),(819,1116972980930379896),(821,136904298627124),(823,7674638256168252833927),(828,1842020080779714564),(835,68726724976693),(841,896320791397974151),(846,122106193731489567527501856),(851,563003284097843253),(853,101167216721928),(855,14905541226988472623148),(859,562985691106279444),(860,101167217877125),(861,1062963875027648645),(862,69827377741886),(863,8191250689517230932103),(864,56631157776406),(865,9187289266466050465844),(866,130857387319462),(867,17114833101),(868,118761014329477),(869,122060220498065),(870,16779067539),(871,16846094484),(872,3557064723),(873,12483698833),(874,1013402285940146216),(875,1116981226327769152),(876,2040001),(877,140200081932438),(878,140200082030742),(879,139103590695108),(880,122406174444907307244519430),(881,15235317908),(882,38387896237737305700835372),(883,139648111247486),(884,247607957531442167461206704134),(885,262470492037476332793191841836),(886,1148555358832640172),(887,572025879535558743),(888,103366442524819),(889,69825498677327),(890,138553901154425),(891,12819243177),(892,21103644601263457654040081686669410348),(893,125357211459648),(894,98967321616436),(895,140754468577468),(896,860288695240278149),(897,2089179),(898,136903694647348),(899,69825498669118),(901,139103523110999),(902,14094467205),(903,454896551270359060),(904,69827377725500),(905,572025878327337013),(906,9371954918370892693659),(907,17181909173),(909,81917643235364),(910,563000534983155732),(911,1071983720075542734),(912,572010484829143110),(915,53332622712849),(916,125356406153268),(918,32947139726638968994381890),(919,1040455773099204742),(920,125359358943328),(921,101167217688724),(922,140204444541154),(923,16980582569),(924,15369699461),(925,17114800343),(926,1148555359906676908),(927,139103723774005),(928,572010485164728385),(929,125909249663172),(930,9445804942310728138925),(931,140753461969069),(932,140753461944496),(933,17181909207),(934,562985691106377760),(935,140204578291884),(936,999903581216882833),(937,15436906617),(938,120411020517526),(939,15101075640),(940,140750441873584),(941,123709958054086),(942,77379960255388947599196335),(943,69827377856604),(944,127008962699471),(945,123709957996737),(946,53330676187144),(948,999894786331902102),(951,10133700628),(952,138553766936697),(953,103366442524836),(956,860256254814593077),(958,136901345706132),(959,53332488495121),(960,16711868585),(961,14610298737421724516418),(962,141303955308668),(963,140202162405542),(964,139103590695076),(965,5387097861545668386836),(966,92370050818182),(967,828761849185280148),(969,136901815607460),(971,11275468809),(972,136901949825174),(976,101167217918126),(977,68725986926624),(978,83019436843078),(979,140204511707358),(980,118761685811348),(983,1121513967375269952),(984,117661570228358),(985,125909249327237),(987,53330676359190),(988,572010485164728352),(989,29139205685253),(990,1067421839351357493),(993,7674638263316085088398),(994,7010591492808464834580),(995,7674624745369370738828),(996,572025877991931983),(997,53332622442513),(999,16711868600),(1000,16711876777),(1002,127008962560166),(1003,1013430327178879174),(1006,15101255813),(1007,140754468831411),(1008,1013416031379955872),(1009,32040076413534073967444034),(1011,127005942497455),(1012,69824827506767),(1013,103366643679380),(1014,126456723087424),(1015,56630687973398),(1016,127008760733831),(1019,1153061709118496990),(1020,999919526551486614),(1021,8449437547608159715461),(1023,9408852906269715611783),(1024,8301827554674377588872),(1025,846767450393575557),(1029,125906699329705),(1032,69827377872958),(1034,140203236540585),(1036,846777897163571333),(1037,16980336855),(1038,14429888659),(1039,10805051408),(1040,14497235125),(1041,1117015317564457080),(1042,981897982156210240),(1046,119687567288493311217205314),(1049,68725651243067),(1050,1117010915222388856),(1051,69827176046639),(1053,103366241058964),(1054,17114833118),(1055,1581237),(1056,122060220809414),(1058,68725651284027),(1059,140754603188439),(1062,118210252128422),(1064,1022421581635739802),(1069,14430011540),(1070,572025876515348512),(1071,108312969494662),(1072,1148555359436914878),(1073,8707894651362471149736),(1075,14094467253),(1076,14430011573),(1078,932341890627543180),(1080,17114603665),(1082,571992890025566240),(1083,15503999151),(1085,1026924081281564832),(1086,572024227247915055),(1087,1148548762098712766),(1088,136354743648297),(1089,1026920227353051177),(1090,37480611536681379444654146),(1091,563017030409134125),(1092,1040453574143393927),(1093,139104060031148),(1094,140202632290476),(1095,563017029805285453),(1097,8191322758108934307848),(1098,1153027620231151761),(1101,7674638256168252850309),(1104,139104060448956),(1105,68726724984891),(1107,1148554809681100897),(1108,9445881514501657575622),(1109,122408425186410819356295234),(1110,119688342092277903713206338),(1111,53332622827552),(1112,16711868564),(1113,1004420928095387712),(1114,140202162454706),(1117,1026922432013565992),(1120,140203236311206),(1121,69827377872990),(1123,936844940499099788),(1124,6493974569610130817159),(1127,130307430326404),(1129,105561505751093),(1132,563017030878896181),(1133,6510329873),(1134,139105000063201),(1135,140754468946149),(1138,124807321796758),(1141,1026919682362253364),(1142,8486475169637499846790),(1145,14698446996),(1147,129757876101284),(1148,17114800312),(1149,129757876101316),(1150,92369111253032),(1151,118761685827734),(1152,127008962560135),(1154,1040457420353454215),(1155,15101255828),(1156,16845930644),(1157,1035925232349929606),(1158,1031425481885761669),(1161,1153061707239112879),(1163,17181941934),(1164,140203236565190),(1166,1013431976446255264),(1168,8449626707038980866180),(1170,140754602811582),(1171,2147647505),(1172,972895731106570390),(1174,123153825849411),(1179,140203236565158),(1180,16711950552),(1181,16711950551),(1182,1153045214162165920),(1185,139104127328388),(1190,9445881507353825304784),(1191,1769619),(1193,123709958062288),(1195,562985691106394148),(1196,7674768869354546274440),(1197,923334691372802184),(1198,4362240017),(1200,69521425955105635693084806),(1204,125907236135081),(1205,139103590686908),(1211,8707903660211597377704),(1215,127008962355364),(1216,140199679279254),(1217,981897982156111924),(1218,16711590052),(1221,104465954029703),(1224,1035947774888738918),(1227,981897982156013608),(1228,14905446628856040955950),(1231,6494042131851214160008),(1233,11678351515),(1235,1564844),(1239,124807321944230),(1241,123155436830816),(1243,490925348289396781),(1245,5838635015),(1247,9445602264933595562144),(1248,136349576364152),(1250,127008761045158),(1251,1117016417612955768),(1253,1148554259388268664),(1254,1116971880478941217),(1256,4362256401),(1257,139103724937380),(1258,1116977928732704888),(1259,136900741767318),(1260,9150233644883486933057),(1261,138548599619708),(1262,127005539819670),(1263,1040455773099204759),(1264,120407261872268),(1269,138001461330070),(1272,127005137092758),(1273,1121523315170943126),(1274,792713258540826760),(1277,1076464776895651990),(1279,102266125279367),(1280,1026943871618064480),(1286,77379960349987631531458728),(1287,8707894651362471190696),(1288,999893686014886030),(1290,127005942448278),(1292,9408843893572164190248),(1293,53330676359188),(1294,2150158270771006118239079124811820),(1296,1062963875027648657),(1297,9445746397715132317841),(1298,9445849982155896750200),(1299,1035951070872805472),(1301,15302197369),(1303,1153045214363582624),(1304,124807321944214),(1306,126455917781044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730722,get4 s2730722 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730722 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18da384c37b0e8d 0x87c31387350aae 0x155e072866b0c52 0xfd416987090865) (w 0x151445384b3070e 0x18a409086c30c6e 0x13a41f386210cd6 0x111407286270c56)) (q (w 0x113c06d45578aae 0x1c261fd88ae8d87 0x155c316846f0c55 0x17bc23b86068e33) (w 0xadc25247238a8a 0x7bc219837d04d2 0x87c311862f0c0e 0x13a41f386210242))) (q (q (w 0x87e335862907fa 0xc3c0b886610be5 0x275c21f896904ae 0xff43d2826704a2) (w 0x18dc10f866b0c52 0x155c31686550e46 0x87e38282750e32 0xf2c128c22b034d)) (q (w 0x10c41a682bd07da 0x217432883610d7a 0x9d61fe84f90242 0x17141fe84f90735) (w 0x188c31783610b3a 0xfbc1f684f908ba 0xff421880470c6a 0x1d7c1708518857b)))) (q (q (q (w 0x60c30342e189f2 0xd242bc80d50272 0x6dc2c983c30056 0xaec1b285f30366) (w 0x9bc1e582830522 0x1884311862f0502 0x6ce33086bd0236 0x6e40da81390305)) (q (w 0x16442c9857b0af2 0x23dc47541398576 0x87c3198183027e 0x11ec24b41838c0e) (w 0x6320dbc5890b42 0x6dc0fc818302d2 0x2fc06a81390336 0x69c24883650786))) (q (q (w 0xb841f683ef0366 0x47c2e986510d7a 0x9d415e845d07fa 0x11c31a862f0c46) (w 0x51c303821f0c66 0xb841f683ef0b7e 0x9d437786510d7a 0x1174311862f07fa)) (q (w 0x35631b80470c6a 0x4e610f85510c65 0x5cc0b4c6c504b5 0x12ac1e180bb0272) (w 0x1af44618365056a 0x4e620180470c6a 0x16741a583671305 0xfd42fe86210d5e))))) (q (q (q (q (w 0x230c302852b035e 0x271425584b5035a 0x137c27182270d8a 0x4e427c86230c5e) (w 0x4e6023863502e6 0x14ac15a832d0e5d 0x5cc1dc84650956 0x87c39486328307)) (q (w 0x6cc22281828367 0x4e4023863509f2 0x60e03387c68273 0x1c440d9c72d034d) (w 0x18a409c8550836f 0x18dc06a821f0c66 0x354072862681ab 0x4e638a810e81ab))) (q (q (w 0x136c16d829f0a75 0x1bf406a88150966 0x12742d5845483f3 0x5e41e4836b0e9e) (w 0x24dc29089190b46 0x7e431580d5088a 0x14ea0fcc0d50966 0x7e213ac3d308c2)) (q (w 0x35606a82db01ca 0x35410f8a350c65 0x39613c843481ab 0x7e61f7888f085d) (w 0x16fa10fc4df0789 0xdd4149427987da 0x45407688c68507 0x10e2076c079024a)))) (q (q (q (w 0xb2c14b41158aa6 0xa4e32f86648523 0x209214fc41f0ae1 0x131450742bd880a) (w 0xcb614388328597 0x267a1a4c1350879 0x43a1e2c17d1216 0x3521bbc11306ee)) (q (w 0xa5406a425d84ba 0xcc0188258852b 0x10be41f80d487cf 0x1de0bb807703d5) (w 0x8da230c5910575 0x129614781a70372 0x80c10782970fd5 0x16c33a4203824e))) (q (q (w 0x12261f78488898b 0x6aa230c57b08c1 0x49402741ab8156 0x7bc4cc82988a43) (w 0x2a429dc5690533 0x150c50d85518156 0x1aa433483d70cfa 0x13b430e85578242)) (q (w 0x1ad400480d50bde 0x286a2b8c4450e6a 0x2c41cf83b1014e 0x1cd435a84b50aae) (w 0x111400b85710986 0x15c630e800901aa 0x1f4421fc43f0c05 0x111443b857104ce)))))) (q (q (q (q (q (w 0x21dc133843e8ae3 0x134c480443f888a 0x86c4ab44d382f6 0x15e609f800901aa) (w 0xc04061877904a9 0x11540138579120a 0x5c26184eb08a6 0x15e600480d5088a)) (q (w 0xeb41d483e90d99 0x217c1a980c300ba 0xb2c25a845509a2 0x111400b8009087e) (w 0xe9e1d3800c80bb 0x6b41d3830f0601 0x21dc02e849d0936 0x1762228017096a))) (q (q (w 0x5ec480803d0381 0x354090828b00ba 0x236202ec5790012 0x56c248802309f2) (w 0x111439a805d11f6 0x27d202ec00901aa 0xd4c1c987f10072 0x115426882a310be)) (q (w 0x6b43ea849d08a6 0x17411482270492 0x21dc214857909de 0x5c21f82cb096a) (w 0x1762b88009088a 0x56e1cf871b0761 0x183c058839f07c5 0xf9428741c18242)))) (q (q (q (w 0x8a41d285d7079a 0x7040ae82cd10be 0x9c0d280230dde 0x130c229845510c6) (w 0x15c402e87d109da 0x12ac0048735096a 0x15da02ec445002e 0x27ca0d2c2330152)) (q (w 0x157402e41c193be 0x926377863c80bb 0x922165c43f0fa1 0x192c00b84ab07ae) (w 0x111439a864d0aba 0x57404e885e8493 0x114c22a86ef0f5e 0x92427684f30986))) (q (q (w 0x12ac2ae82bd0c96 0x5c39a864d096a 0x5e36c805d088a 0x1a2a02ec4d511b1) (w 0x14841c9409d8a16 0x132422a8a0d096a 0xc02124c445141e 0x89c13d817b014a)) (q (w 0x29643b81ad13e2 0x3ec2e6810109a5 0x9242758661009e 0x127422a89770546) (w 0xea418789b3014a 0x8c4222830b075a 0x2961ed80090db2 0x13e405287bd11f5))))) (q (q (q (q (w 0x3541ed863f0d1a 0x111439a86d90012 0x218a052c231013a 0x35431f84450f7a) (w 0x56c00542498012 0x253c2e689010646 0x115409f80270616 0x13e4124849d08a6)) (q (w 0xa2c22287350d1a 0x1b64118809d0c7e 0x29449c800901aa 0x70200bc2cb002e) (w 0x964271863b078e 0x1f440b9826704a6 0x56e4dd803a814b 0x8ca0e0c28d0b09))) (q (q (w 0xeac3c1405d80ba 0x34e05480d3089e 0x262a124c88301a9 0x11f4340427b858e) (w 0x1c044d9428d802e 0x5cc3c089f3014a 0xa36146861104ce 0x1c2d8806d020d)) (q (w 0xa32151c5f90252 0xae401d428d8542 0x1a9a165c28b05c6 0x2ac05485690d5e) (w 0x221c09085430596 0x183c23e86728597 0x1c5c00b8047059b 0x155c06a40478bde)))) (q (q (q (w 0x11c32585ef0c3a 0x9943a584ed0e2e 0xe1a191c28d09de 0xc8c35a838785b6) (w 0x11e146874b008e 0xf5c2f780170599 0xe1c146432389da 0x123c1b08344870f)) (q (w 0x7bc0a186ef110e 0x50e06a84f90242 0xa621d2c59d0531 0x36c50d80970dc2) (w 0x50c2a186570d22 0x25e02980d50242 0x25c0a1c47d0c81 0x11c191801708ba))) (q (q (w 0xa3438b84ef04ca 0x184c1658608874f 0x17bc00b86170c16 0x994023832309f2) (w 0xa3438b80d509de 0x131c30f4047874e 0xe1c02385ef002e 0x12d418f8468808f)) (q (w 0x8843f387a084cb 0x11c2ad81428647 0x51c31e4143802e 0x1824133828d0f9e) (w 0x50e023855b0286 0xec433080b50605 0xe7419080cd079e 0xb3600b82cd07ae))))))) (q (q (q (q (q (q (w 0x32405287010331 0x5cc13389f30186 0x66616682670f9e 0x1872166c28d028e) (w 0x5c34b82cd08fa 0x184a181c0470a9a 0x182c27c86170596 0x5c22e8097059a)) (q (w 0x66411683030286 0x9841914097851a 0x16b204bc09701aa 0x11f430f41438cc2) (w 0x25c00b86990fa2 0x131a0ccc0470a8a 0x11c2a28097002e 0x63c37b80a4802f))) (q (q (w 0x5cc0cc84eb0046 0x151404b80170c3e 0xf5c1d74017808e 0x1a04bc39d008f) (w 0x40407d40a58d92 0xec207dc06f01fa 0x29c4ae4101873e 0xa3614d80d48333)) (q (w 0x175a14dc04d0f75 0x145a165c39f0a0a 0x16d2166c28f136e 0x265a181c0c50196) (w 0xf141294321870a 0x23f44d3878d00c2 0x1df4399878f0192 0xc8e0928221002e)))) (q (q (q (w 0xe1e1d1841b07d5 0x16b213bc2770a1d 0xc9c4cb43a3804a 0xb7c36a8a2f0a02) (w 0xea623583ae874f 0xeae098821712b1 0x17aa1e2c86701a9 0x109450c43c78592)) (q (w 0xfa640c80d487cb 0xfae02680ab01b1 0x187c36c83c70c35 0x27841528070878f) (w 0x1c619e81270496 0x265c2d680b513c1 0x24c045838f00ea 0x1b2c033821110da))) (q (q (w 0x113c3cb8095024a 0x93c1fa80dd0086 0x185c30588ad0a4e 0x17ac3b08a2a887f) (w 0x24444d80588987 0x94612886ae898f 0x83418689e10981 0x1306092806110b6)) (q (w 0x134e145827f11b1 0x35226ac1210c11 0x182414580b7816e 0x4561c5811489d7) (w 0x8cc10d818b04b5 0x33447f82e3056a 0x18741458339002e 0xec405386d90c12))))) (q (q (q (q (w 0x182409083d7073a 0xe74410418b8db2 0x62e0c583d701aa 0x1744191c2610645) (w 0x13b605b80d511b6 0x93a279c0bb0a79 0x9840c584ed11f2 0xc2c2b344ed81aa)) (q (w 0xe563f78395076a 0x1e0c33c844f0f75 0xd2c30b860b066e 0xc6c1be83ba8a17) (w 0x182409083950a16 0x5c30a85f70db2 0x1b6430481210216 0xdf6305844e8637))) (q (q (w 0x174403481250119 0x20b4219837b010a 0xd2c30b860b06fa 0xb9c042c043017a) (w 0x1b64304828b0242 0x2bc2d680d701ba 0x48418d80a7016a 0x187427686d90c12)) (q (w 0x1c720c5c18b0c1e 0x106c4cb431b8516 0x3341ce813d1252 0x1e6406a437d8316) (w 0xad42a2841c872b 0x13ac304812105c6 0x3a408b43bb8db2 0x1fc16d80e98232)))) (q (q (q (w 0x109405a80af0b5a 0x1bba03fc3bb132e 0xadc17a81198912 0x187c05b86a70f72) (w 0x183c06b80bb00fe 0x29c00b86150c16 0x1fe36c86090242 0x1fc1bec3d706f9)) (q (w 0x135203fc61d0316 0x10744cb43bb8db2 0x10640fd4425924a 0x10844cb41fb8686) (w 0x89611280d48913 0x185406a84f30d81 0x36a26ac3f5002e 0xcda069c0d701a6))) (q (q (w 0x2ac2b584eb8e12 0x34c05e85430eca 0x484085843107de 0x113c384878289db) (w 0xfbc06980bd09da 0x182c090810b0862 0x1b6430483f50c2e 0xbd450e82328a17)) (q (w 0xbd617182e703a6 0x135228bc3ed0861 0x183c03f861d0a16 0x191c29c44d586fa) (w 0x1c0c4cb85450972 0x23f2285c6d90c12 0x1ec1c486011136 0x7b40f985d1024a)))))) (q (q (q (q (q (w 0x167435781af05ce 0xfb430b860b06ba 0x1b64304826907de 0x1d420f6c0170c2a) (w 0x13b406987970176 0xad40f6899701c6 0x142c30f824f04d2 0x1b6430486170c16)) (q (w 0x5c30a83ef07da 0xc8c3cb41ed8c1e 0x7ce06a84f301b6 0xdf426a818b03da) (w 0x7ca0f6c61d00fe 0x1b6430481ed0516 0x1fe1dd861d00fe 0x265c381824f0861))) (q (q (w 0x7ce2a2892483db 0x7b43dc861f05b6 0x183c03f83bb0316 0x167c06a407f86fa) (w 0x19403a85ac8317 0xacc0df81cb0f86 0xcbc06f80e1052e 0x19603480f501fa)) (q (w 0x38407c8273021d 0x23404780310da6 0x2d405785ad00ea 0xc603488c700ca) (w 0x1fe2032c2db0839 0x4d405d82c70816 0x1d8c2d88320811f 0x15520dfc1350abe)))) (q (q (q (w 0xf1c30581bf07ea 0x23640d8827e83db 0x6c6144822b05ce 0x352115c2ab01a9) (w 0x52c06a415782ae 0x90e12180d48297 0x352127c6b901a9 0x98406a42418482)) (q (w 0x91612280d484c3 0x352123c24701a9 0x2b406a40b38166 0x5460a880d4815b) (w 0x35212fc25f01a9 0x54c06a42218442 0x5660ac80d482a7 0x57a135c22d04d5))) (q (q (w 0x8b40b3415f845a 0x586116816082cf 0x35213fc22d0565 0xab406a4289855e) (w 0xab63b980d48557 0x352157c79301a9 0x1df406a42b38e66 0xc8e38b80d48643)) (q (w 0x3521ddc78f01a9 0x1fec06a41e183c2 0x13b641080d489ab 0x352279c81d01a9) (w 0x21a406a450b8c1a 0x30606080d48a43 0x35229ec83b01a9 0x4ec06a45558f42))))) (q (q (q (q (w 0x155e45d80d48277 0x3522aec90d01a9 0x173c06a4567930a 0x2e605c80d48ae3) (w 0x352051c0a301a9 0x1bc406a42238446 0x15e640580d48aef 0x352245c22d0915)) (q (w 0x1aac06a459190f6 0x167e3f080d48b27 0x3522d0c22d1241 0x8b402740098012) (w 0x35610c80d4809f 0x1722018c22d0061 0x166a10cc0c90186 0x8b6307867304c6))) (q (q (w 0x11cc23f84790cea 0x114416f87ae8b37 0xf541ce83a888a3 0x70614281c08753) (w 0x14ca142c1290b61 0x17fa20cc5090832 0x142645087dd1286 0x3442b2834d0f05)) (q (w 0xaf432045338156 0xaf600b864908f2 0x125a263c391098d 0xa2c28c88d906a2) (w 0x111e45584468b57 0x18f22e7c3610dd5 0x4bc2cf459b8b36 0xe841cf83be8b3f)))) (q (q (q (w 0xefe01e8692873f 0x109202ec28b00b9 0x4a420b85470b62 0x55c29e442585b6) (w 0x2d436e826b051a 0x21843a785ad09be 0x79c330817902f6 0x14f629383c705b6)) (q (w 0x35c3a680850b59 0x29c05b80b501ba 0x186a042c3f30242 0x9ac50a45d38bd6) (w 0x40c1ad828d0396 0x5ec2d6806d061a 0xdec04285d302f2 0xf9430786610866))) (q (q (w 0x79c30d83f50846 0x1094308812105b6 0x21629383c70c12 0x14f430a846d0c35) (w 0x69410d82548397 0x182c135828b0362 0x69629383c70c12 0x68445187090b79)) (q (w 0xf960e9860b0c2e 0x6bc20486010ba1 0x217408c87b8884b 0xfbc1f683e48233) (w 0x74c08c81a1108a 0x185c090835f05c6 0x182208cc3f30c16 0x2430a8119085e)))))))) (q (q (q (q (q (q (q (w 0x11742f541198c26 0xa2c004859087cb 0xf9430a83f30502 0x94612882e288db) (w 0x1c7a1d3c55f074d 0x265a29eca2b088a 0x10144cb4591927a 0x130e2f58a2b0986)) (q (w 0x941d8809b0a49 0x130c05085d9080e 0x104a04dc3d5073a 0x4a448e40a18a8e) (w 0x28bc2c84413882a 0x18542028a2a8a4b 0x104e209899707ca 0xe4408081990ba1))) (q (q (w 0x182409484130876 0xeb40274101874e 0x124409488f711f6 0xfcc02d81a70012) (w 0x28ac2f5809b0c1e 0x1d1c0ef404f8202 0xdac05084270302 0x24642d184b306e2)) (q (w 0x28ac027861f0a8e 0x4a4236809b0bd6 0x13e04d860f0c12 0x44a080c3eb03d9) (w 0x92c07180b511fa 0xdc10741998816 0x6fc44a82f1082a 0x66408080bb0abe)))) (q (q (q (w 0x4bc04d860f085e 0x406140804f058e 0xb7c0ccc5970909 0xc5430b860b078e) (w 0xf843f141bf862e 0x14641a881be83bf 0xf1c08081a709f2 0x26c307804f07e6)) (q (w 0x182c30b81de837f 0x13e428c83510852 0x51411941ed878e 0xe6c2af82950b8a) (w 0x7b41e384290c16 0x14641a886d504e2 0xf1c08081a709f2 0xc5402782df07e6))) (q (q (w 0x7b604d860f062e 0x7b40df81df08c5 0x13e428c8351062a 0xfcc1e38101034e) (w 0x182c214809b0c1e 0x1f8a0dfc04f0c2e 0x10a430586170806 0x163c2d441df878e)) (q (w 0x77c23183f10576 0xb7c21481a706a2 0x40428c81bf077a 0xfcc02783c709f2) (w 0x13320f6c09b0c1e 0x83c047835d0b82 0xf0c13684ab0fc6 0x157c0ef81ed1186))))) (q (q (q (q (w 0xd4424881bf077a 0x4040d384f90a32 0x26c30783f3078e 0x13c30b860b0852) (w 0x1af41f081de811f 0x69c28c8351011e 0x13c1e384f90202 0x13e04d860f07e6)) (q (w 0x66417082870a31 0xb7c18b85bf07da 0x1944377860b0c2e 0xff427c81f90d7a) (w 0x13c30883f306ca 0x1d041f28278811f 0x185c1b2808f0c12 0x7e432886ef0c16))) (q (q (w 0x13e4027861107fa 0x6742df408f87e6 0x182c30b812107ca 0xff40fc86510dde) (w 0x8ca04dc3f309f2 0x1852080c3cb0a66 0x4041ae85990a7a 0x2fc04d8609085e)) (q (w 0x1c841e184d7072e 0x12ac1cc81f9011e 0x185c37784f907fa 0x18441f983b90c16) (w 0x484384408f809e 0x184404783c70c12 0x564111409b809e 0x2dc1468101848a)))) (q (q (q (w 0x69430981770442 0x2140e585ad03ce 0x19e400882db0cc2 0x21630580bb017e) (w 0x4c06d802d0ad5 0xfb419b80850786 0x185c1cc8431069a 0x187c1f984e90c16)) (q (w 0x23c1e386090242 0xb604d804f0c22 0x6a437684dd0a5d 0xfd41dc84e90446) (w 0x23c30f804f005a 0x8ac0ab824482b3 0x4020abc22102b2 0x184c08c81770502))) (q (q (w 0x16b421281cb03ce 0x13a4110815711fa 0x35c05383f507e6 0x187c16d86090242) (w 0x23c1e3802d0cc2 0x228a080c04f0c22 0x15ac0d084bf0b1a 0x1d3405481d30aca)) (q (w 0x404353828b0362 0x26c1f9860b0c2e 0x12400980d7005a 0xf1c304812101b6) (w 0x4e0278611011e 0x4c04287a3066d 0x48404d802d07ee 0x23c30f83c70c12)))))) (q (q (q (q (q (w 0xfcc274860b0c2e 0x231a009c04f0c22 0xe3c018402d80d2 0xf3410f81e68063) (w 0x108c06688b51082 0x182413586a7056a 0x1844274861f078e 0x4c307839d009e)) (q (w 0x6d442e85ce810b 0x21f417383ef07da 0xa2c38888d90242 0x19c041408f89f2) (w 0x45c07e80390506 0x49c1e98769014e 0x230c06683f5087e 0xa5c1f782b503b6))) (q (q (w 0x11e411d403983a2 0xfbc19b85850072 0xfb430584f906c2 0xac0a140838c2e) (w 0x2a4309856b041a 0x129424a80a70156 0xfbc1f683370106 0x183c1ce81a70a32)) (q (w 0x182c04786090026 0x184427c83610c2e 0x4da041c085009e 0x264257822f08f2) (w 0xe435e852b087e 0xd84307860b0c2e 0x11e424b403989f2 0x1bac2db80390ebe)))) (q (q (q (w 0xe7430586170afa 0x13e41b080130c1e 0xe6147804f0c22 0xe204dc3f90a2d) (w 0x1824041809b0f46 0x13c3088085011e 0x122201cc6170c16 0x130c30740838836)) (q (w 0x38c2bf41018026 0xc404181010233 0x46c08f85d10063 0x1824009860f0072) (w 0x13c3088085011e 0x183a01cc6170c16 0x174409380130062 0xc6027861111b6))) (q (q (w 0x2642ba844b0291 0x2ac01883ff115a 0x123c28c823307de 0x66c14388a3043a) (w 0x185c04786090072 0x4c02786110c16 0x14da018c08509f2 0x1e5c1c183330626)) (q (w 0x1844009860f0ba2 0x32c0884039809e 0xe409284c10b5a 0x106c07188f30612) (w 0x183c27981010686 0xc601880b70026 0xc430e881b0201 0xe8a009c0130c1e))))) (q (q (q (q (w 0xe741e780cb018a 0xc6009861b07ae 0x13dc29682b5077d 0xd5c2a687df0a3a) (w 0x20c30f832b075e 0xe741fa84230842 0x186c00b803107ae 0xf5c1ce83590026)) (q (w 0x186a018c0130c36 0x18442088013090e 0x4c30d803106fa 0xe618483328063) (w 0x1e5c1cf8317075e 0x10e4096837b0716 0x5c30a80f3087a 0x15641ed80310c1e))) (q (q (w 0x1fa027c0130c36 0x183c02786110472 0x13e009861b0062 0x1c2c00982310c35) (w 0x1492018c0310c1e 0xf6c02784150252 0x186c018807f0c22 0x1fc30885590026)) (q (w 0x4e009861b0062 0xc603080b301f9 0x13e3eb85d90655 0x19ea03fc4151445) (w 0x5c4c840838d82 0x11ac24540858c4a 0x11f40ba80128133 0x15c02a86668197)))) (q (q (q (w 0x2d426040f38026 0x4462bc80128203 0x4b600b84770ce9 0x4a09bc54d0ae1) (w 0x55e09681438e6e 0x2620acc4510c79 0x4742ed857100fe 0x237c26d84dd0a0a)) (q (w 0x42431e85530be2 0xf64484407f8932 0x4c282845f014e 0x1fc2a985f111be) (w 0x21d203fc96b0252 0xcdc12881c1106e 0x48c1c0809b0b3a 0x65c009409989f2))) (q (q (w 0x48e10980128213 0x4a0a9c1530025 0x136c2fd41758326 0x19c20c9c41f058a) (w 0xfd421189810f4a 0x12cc234831309c6 0xcec05a852e832f 0x108c28d84e10cc2)) (q (w 0x1e9c00b819702f6 0x27520cbc4b309b6 0x66608b811300ea 0x19ca0cdc3690689) (w 0xa3203fc47900fe 0x97c110825302da 0xce019808c833b 0x1f9c16b819d0bd5))))))) (q (q (q (q (q (q (w 0x88405b85550482 0x69609085dc833b 0x69e11081e10aa9 0x1e40ee850b0115) (w 0x269c12985550146 0x2cc26a824f00c2 0x48411081a71366 0x22e08d811d034a)) (q (w 0x3240b681dd098d 0x88416b825300f2 0x28c11085548147 0x1792051c11b0116) (w 0x674051811d09e2 0x232045c1a70116 0xf9c4e3808d80d2 0x1d40c189a70c02))) (q (q (w 0x8ac01840758722 0x199a051c1990c02 0x231c14680310066 0x96c05189c700d2) (w 0x3e2019c3910442 0xa340338183021a 0x28e1c882d7134e 0x28c01889c10065)) (q (w 0x171c03489c68063 0xa34019c0ed00f2 0x2b407b40ed8722 0x28c076803101be) (w 0xc0424640318bca 0x97c23f80128147 0x98408d80310116 0x289a018c11d0116)))) (q (q (q (w 0xc43448a010012 0x22c130825f0242 0x22e2a986fe8063 0x152a076c5471299) (w 0x1e0400940f7825e 0xd8404d86f881f3 0x4360a380128137 0xd1c02d81370c49)) (q (w 0x4de2dc833b0682 0x4dc39b85a10e15 0xc04183805b0c4a 0x16e419d83470682) (w 0xc0418386de826f 0x66623c85b2828f 0x17240238667028e 0xc042dc8305026e))) (q (q (w 0x4de2868386808f 0x6920a3c0cd0431 0x5c19f419d823a 0x29605a80a4834b) (w 0xeaa0d3c3390809 0x120431841b5871e 0x41e05a8106837f 0x21f201bc2d1006d)) (q (w 0x81c00941c189f2 0x76e10480128397 0x4a0eec20b0025 0x52c009414d829a) (w 0x77e13380128297 0x4a0f3c2630025 0x7fc00941ed842a 0x15e02b801283ff))))) (q (q (q (q (w 0x4a02ac0550025 0x97c009415182a2 0x5b60b68012840f 0x4a0b7c16f0025) (w 0x53c009417382e6 0x5560aa8012829f 0x4a0c3c1870025 0x5c400941898312)) (q (w 0x63e0c7801282e3 0x4a0cac1950025 0x5fc0be40138322 0x58e0bf816282fb) (w 0x5820afc17f02bd 0x5fc001416182fe 0x1660bf80588007 0x14820bfc17f04d5))) (q (q (w 0x2c422b81c702be 0xd041a38301060e 0x8260a984568323 0x86c0a381e704a9) (w 0xb041da80a7046a 0x4fc0e383b9060a 0x2c4180820908ae 0x82e1a38341060e)) (q (w 0x4fc10584d30b69 0xd1c05884570922 0xc0410480470682 0x119a0c8c191060e) (w 0x71c0af420982e6 0x13ba0e3c45308ae 0xf12105c667030e 0x1d92109c3050602)))) (q (q (q (w 0xed43c180a7089e 0x1ee437783ef095a 0x48408582130da2 0x17342da85c3042b) (w 0x82c2ac855b0a8a 0xbdc0c387cf0b92 0x4fc18080470b4e 0xd041a38085060a)) (q (w 0x1722042c6670676 0x172c2da85c3042a 0x5c2ad85450f9e 0x11c18085a705ee) (w 0x61e2e68305027e 0xb9c0e9848f0341 0x169c0b381af0a3e 0x4fc02381210516))) (q (q (w 0x6441ee83ae82cf 0x1734182830102ce 0xc0404b41678a4e 0x82c23c86668417) (w 0x82c0c885b28417 0xbac0b682968323 0x79c06682c704b2 0x59c22b81988417)) (q (w 0xd220b3c08f0b86 0xe7c1d741998822 0xc0409a8501064e 0xe443c542158abe) (w 0xc041db80a70882 0xec18e86e48433 0x7043e48659037e 0x4a410c85470b86)))))) (q (q (q (q (q (w 0x144c1a884d7043a 0x17411982370372 0xa2c1db80a70636 0x169c17b82150b6a) (w 0x6442e480470602 0x7040ad81be8077 0x3c10e88710b86 0x8cc11b81b906a2)) (q (w 0xa2c18d805d12ba 0x172402385a705ee 0x79c179400f8322 0x71c091415b8246) (w 0x8dc09f84568373 0x16cc0dc82f10502 0xc1c18082c708f2 0x3c2da812f0abe))) (q (q (w 0x3e01d83db0cce 0x3e00780a70145 0xee08e84090d39 0xc041ee8305075d) (w 0x28e00784e90322 0x16d405186d90ccd 0x4be23785b28147 0x115c09741b9838e)) (q (w 0xc1c18084ef030e 0x77c00b85cb001e 0xc0400b85cb0372 0x59c333412f860e) (w 0x169c17b80a3025e 0x17341838301008e 0x28e191800f801e 0x6a4157817d0109)))) (q (q (q (w 0x14c4287827704a6 0x1514182834709ce 0xc1c11082610146 0x199c00b80470a22) (w 0x20dc2a04047801e 0x28e0078212810b 0x2422097c3a10769 0x4cc40040218042)) (q (w 0x59e03081ed0267 0x7b40c3c1730025 0x1dc43ea86f48373 0x5c40bd82be838f) (w 0x7740a7801282f7 0xf401a801393e2 0x1dc437a81c708fe 0x334009417b82f6))) (q (q (w 0x6240b581908027 0x25fc4f8401b8036 0x1ec400980cd0036 0x11fc222846506e6) (w 0x4e3b886f5038e 0x18c0ed80570125 0x18e0b880a28037 0x77c51882590d9a)) (q (w 0x4e0bd801282d7 0x5ee0ee81ff0359 0x6461ce830d0e19 0x71e24d830b08b5) (w 0x84e05386b70c91 0x126c091855f09a1 0x80433742158716 0x7c0af842e8403))))) (q (q (q (q (w 0x3ac42889be82bf 0x1164371813501e2 0x1bc2af82c102be 0xc2c10a838b06b6) (w 0xc2c510406f8936 0x1ca075c49b071a 0x15bc09780470056 0xa2c2c180b700da)) (q (w 0x76404586b10812 0x9f4172828104de 0xd8c0fa811d0d4a 0xd6c02f80870112) (w 0x4740fa838b0936 0xc2c02980eb0bca 0x17e1ed806f0c92 0x54c46e82130d61))) (q (q (w 0x116c26d86e3027e 0xcf419c849b0162 0x17c03783db0616 0x1be05a89c080bf) (w 0x52200cc01900b1 0x8742478233002a 0x562b9857b050e 0x1ce05a80af0145)) (q (w 0x422043c0b50621 0x5543d9408983da 0xc3c3d4408b888a 0x2361c7808c81d7) (w 0xe74476803511fd 0x9340ca4035802e 0x6b2078c25904ae 0x27fc023412f82da)))) (q (q (q (w 0x44c08b80df01c2 0x57e143818482ab 0x23220c2c1730fa9 0x76c033819580aa) (w 0x4943308601008e 0x84e02b808883eb 0x1f1210ac4730d05 0x5bc4e242198176)) (q (w 0x12740ee84d082df 0x103c3ff8960843b 0x6043a38474843f 0xdcc10f41818966) (w 0xe741ea875b0a72 0x4d42d8421f881e 0x4d609a83c08447 0x3400580070145))) (q (q (w 0x2e1ea8198800f 0x13fa006c1e70ead 0x53c4bf419987aa 0x96c05a82a28457) (w 0x136c27184e1001e 0x7ac0f1808100fa 0x198409a84b702f2 0x53c22a4081858e)) (q (w 0x5340314135894e 0x52c156406381e2 0x5e60a8824281e3 0x81c0b880cf01a9) (w 0x81c15580f0819f 0x5242ba85ba81ab 0x107400340f18b56 0x1a050c5470142))))))))) (q (q (q (q (q (q (q (q (w 0x14fc423414980f6 0x57c0df805c83c7 0x13f4078848e80bb 0xe0402e80ab0342) (w 0x74c00a858903ee 0x4840d8835f05c6 0x1b143c340158516 0x1a02ec4b302e6)) (q (w 0x136c0c082c50716 0x70c2a3840f0fee 0x10640c9800681e3 0x24a0c0c4b30a92) (w 0x64e092806703b6 0x152425987490301 0x5ec3a241818246 0x105c03582dd1152))) (q (q (w 0x1ae2a381c30966 0x68c16c89fb0e79 0x1b6c27282748343 0x74e45a80cd09be) (w 0x76e05988030489 0x1452050c2850141 0x2820ddc5190376 0x3a050c54705b6)) (q (w 0x15402b80f501be 0x3e0f6895b00d2 0x1c05180690329 0x73a0cac1250202) (w 0x71c25c8393052e 0x12740a7821d0992 0x68c2a481230ea6 0x2d4106414f911a)))) (q (q (q (w 0x53c00a87ec838f 0x149c37a821508f2 0x561dc82ef107a 0x21fc15a86a7032d) (w 0x24dc23280130df6 0x54259818102e6 0x2e41e94015907a 0x5e205cc39d0566)) (q (w 0x2e406380a30166 0x541108207019e 0x3c4082821e802b 0x542a383290332) (w 0x6840e9817c802b 0x22d436d84df007e 0xfe16d80cd1082 0x56211847f0029))) (q (q (w 0x24205cc1731181 0x246092895b0292 0x256c0488389000d 0x4d444540c783da) (w 0x60c2108a1081e3 0x494066838900f6 0xdfc21683a4820b 0x89c097414987f2)) (q (w 0x4be12a8259035e 0x18403382d302a9 0x31e09280c6829f 0x3c624c844501e1) (w 0x148c44584db0269 0x4d614e86950932 0x55641e86c7053d 0x5e644283ff115d))))) (q (q (q (q (w 0xde418f85031125 0xd2c40d88230c4a 0x199435281788303 0x7b4082819482f3) (w 0x1f2c2f241958cc2 0x132a0d0c195032f 0x18941e984bd06d6 0x7fc40d80cd1046)) (q (w 0x11bc34a81350932 0x206c31241cf873a 0x73c34f817304ca 0xce40e741d38696) (w 0xad442684e30162 0x4d424c816d0e0e 0x554359846f0d2a 0x136c2a740b187be))) (q (q (w 0x27c405181a30196 0x69c41a86950cc2 0x994312849f0322 0xf7c058869f02e6) (w 0x55435981d302f2 0x2c60a181210a22 0x140c1c1803910b5 0x45c07481250bca)) (q (w 0x210418982830073 0xe7421182db019a 0x176359805d0d66 0x4841fa841b0341) (w 0xa0c3bc80388197 0x33406583d30626 0x140c1614039873a 0x128c2688353071e)))) (q (q (q (w 0x1de442640cb9046 0x61c00e885a81d3 0x222402380b5029a 0x3344f881dd0196) (w 0xe409081730cc2 0x149c01cc561073a 0x1ac421482df00ba 0x77c47c405d8162)) (q (w 0x17607c805c8163 0x32e15a812f0d5d 0x89c12a412f85c6 0xfa0a1c9a7035a) (w 0x5fc1ce803f8846 0x7c4223417985be 0x2174173829903de 0xa2c09081790d66))) (q (q (w 0xfbc16a86650d4a 0x10840b2417980ba 0x29c463832e82cb 0x3740928069071e) (w 0x61e0298121032e 0x5e435883f51046 0x61c00341a180ba 0x206c090819706f2)) (q (w 0xffc0c08884830f 0x20f4359818707f2 0x1a9402e869f0342 0x1ac41ce81210cca) (w 0x11dc02e418182f2 0x15343a541818302 0x5c0bc86a1030f 0x11c402e41a18302)))))) (q (q (q (q (q (w 0x59404b405d8342 0x6040c38697090e 0x1a0202ec05d02f2 0x29c387893b02ca) (w 0xa2c24380971162 0x61c04bc09d01f2 0x3bc0cc417980ba 0x3be48385090aa6)) (q (w 0xe2c1c2804f0c49 0x1a241ea845d0bc6 0x8fa027c17900ba 0x13c34f8411004a) (w 0x17434483d5073a 0x154051402582f2 0xaa421b8006809f 0x7ea02ac553022a))) (q (q (w 0x162c1c580070386 0x11dc07c405d81da 0x3b600b84f50c86 0x3b208ac11f124d) (w 0x1922076c3d7004a 0x47c0cb41798886 0x9407681788303 0xba41488112832f)) (q (w 0x31609380c501be 0xe74444808b0145 0x44e093820a81bf 0x4c6152813109f5) (w 0x19240ccc1230225 0x14a406e41a1804a 0x71c05180530056 0x3143528665066e)))) (q (q (q (w 0xfd421583ff1102 0xfb41f780250c92 0x73e35f88408387 0x49c1c780690401) (w 0x6060c085e480d3 0x73c41181d380d2 0x20d4093839d058e 0x59442d41dd838e)) (q (w 0x77402380af018a 0x64431240af838e 0x15fc08b80e306ea 0xe7416380cd1082) (w 0xb1c0e740c5824e 0xe7406288350146 0x3160128649024e 0x584014823d0005))) (q (q (w 0xc340818297054a 0xe09380b500da 0x208c00181d30145 0x6840e180af018a) (w 0x9432481970d62 0xe33080ed0d12 0xa602181b50a05 0x192400181e50d65)) (q (w 0xea2001c0ed004a 0x12c2036c407081a 0x44c16380cd0396 0x46431240af83ce) (w 0x157c1118763070a 0x104400180250c92 0xe001893b0006 0x1c41a814f10d9))))) (q (q (q (q (w 0x494048800f00ae 0xfd41bd81ed0e06 0x1dfc21884350bca 0x652012c1210006) (w 0x3b64ec80c59036 0x149c07680390d61 0xe634486490006 0x1aca076c0030635)) (q (w 0x1ac407680a7004a 0x192401c86b303c6 0x208a012c1990d12 0x40402381cf00d2) (w 0x198408280cd058e 0x10d201cc127073a 0xe42f240478006 0x192402383830073))) (q (q (w 0x11c08f8038808f 0x52201cc6890c92 0x1acc21884350de6 0x1994352800302aa) (w 0xfc35940478242 0xc02386b10e26 0xe416f817f073a 0x1a012c0250d12)) (q (w 0x2a01cc1050eaa 0x2e32480250abe 0xfe1ea806d00a9 0xf5402e87110d65) (w 0x2c14580250006 0x3bc012400b8d62 0x59409e400b8016 0xf5c07583b30606)))) (q (q (q (w 0x1ec0f483b2804b 0x22cc0d280870bda 0x15607c800a808f 0x23202ec6d90015) (w 0x17544768047006a 0x5c08d811f019a 0x1541f183d7073a 0x2c1eb839d00ba)) (q (w 0xd40468038808f 0x47c06685d511da 0xf5c1ce80170236 0x117c0538024806b) (w 0x1540058047006a 0x24ec31f402580ba 0x96005805d004a 0xd635187130d41))) (q (q (w 0x2a01cc7130139 0xe743224047830e 0x94090800b01f2 0xc023803880ab) (w 0xe02a80250016 0x1a3407780970015 0x1cec02a80250006 0x1b0c41640038016)) (q (w 0x14a43b2400b8856 0xfec4168337089e 0x1192012c1210216 0x268a01cc44502e6) (w 0x2704333837700ee 0xe2403d81831136 0x1a7c1fe8082808f 0x289202ac0030cf6))))))) (q (q (q (q (q (q (w 0x20a02ec339070a 0x1b6001876307ea 0x1c44f0802106cd 0x1b41c589c70c4a) (w 0x17428180d9014e 0xe4403640218abe 0x1a2436b869f0042 0x86359864900aa)) (q (w 0x273202ac38b01ed 0x29433380db00d2 0x1a241ee86610052 0xb3c032862500aa) (w 0xc32480210a92 0xa6055809e8043 0x79c0b989af0411 0x19241e183130bea))) (q (q (w 0xc33d86b307fa 0x199435983fd0052 0xb1c001867b08ba 0x192416486490042) (w 0x1bc01b40298042 0x85c107820300ba 0xde2af80030102 0x8401486890dae)) (q (w 0xa5c17540218c92 0x9640b68029824e 0xb1c05d812303ce 0x180202ac6490042) (w 0xa5c15280790272 0x12ac10b8895008e 0x1acc1fe86ef0302 0x49c33d8429058e)))) (q (q (q (w 0x1a424985e480db 0x107405286250cce 0xb1c330806d059e 0x14c001842907ba) (w 0x6f425d82f080df 0xb3c20e86250406 0x29c093866100da 0x10a41ee82c700de)) (q (w 0x1a4333406d8006 0x6b2034c0a50c4a 0x4c4087807901ce 0x1984023806901c6) (w 0x60425582170256 0x152435983fd0dde 0x1540bc86b100da 0x19ec01082c70176))) (q (q (w 0xc21483dd0c92 0x11e1fe88da8043 0x56c01b84770d3d 0x8434486d70abe) (w 0x63a010c649058e 0x1e2201bc1e702e6 0x964020818911ca 0xb5c0b6807d03d6)) (q (w 0x1ce409a89c10146 0x1132020c94f0892 0x244049895b01fe 0x10cc092837b01e6) (w 0x1064a780410302 0xa7428382d1033d 0xff402081ff02f6 0x20f2020c1210cf6))))) (q (q (q (q (w 0x15635986c71396 0x19e2020c6b10082 0xfbc19b80d30536 0x48427c87b90b32) (w 0x10c063850280d3 0x8435987030952 0x1e8c012406d8d12 0x19ec3528665004b)) (q (w 0x1be01081210006 0x604038c0f3018d 0x1b405f80bd00de 0x1a435987030cc2) (w 0x1a9433280410216 0x84344812107ba 0x106001867b0d3e 0x1a6001810d0cf5))) (q (q (w 0x1b141df84db0791 0x5cc16d88c108ca 0x1a4359806d8966 0x10634480410006) (w 0xdfc19b852908bd 0xff42a184330c32 0x1a7c02a81210e12 0x1a9433286b10e7e)) (q (w 0x1a2400180210cf6 0x2f403740558082 0x19ec34487b7017e 0x10401080550006) (w 0xdfc0d5876480d3 0x1c2403485430866 0x19ec35286650216 0x10402981210006)))) (q (q (q (w 0x106010868900aa 0x1564e383d10c49 0x15449e805f0b0d 0x1a7c2a9812900ba) (w 0xc33d86b10e7e 0x72413f40558082 0xd9c4f0824b0a1a 0x29c330807100bb)) (q (w 0x7d202fc02105be 0x189200dc6010036 0x3d400e80e30d76 0x4cc00c8059039a) (w 0x8443e1806700f6 0x17c00789c68033 0x2a42b4803b0bca 0x150c06e80a70156))) (q (q (w 0xa2c28886a50cca 0x8402a80410252 0x59a007c0030cf6 0x15606189c101e6) (w 0x3ca00dc1290035 0x6c4e3895b0cc2 0x17941c881ed00aa 0x4a4010800f023a)) (q (w 0x105c050400f8082 0x10400786b30037 0x150c2a880dc801f 0xe44094801880b3) (w 0x271c016817c8033 0x269c3008a1504b2 0xe4409480750032 0x36405380f4805b)))))) (q (q (q (q (q (w 0x18446381ad01c2 0x2ec06489c10032 0x4742f28391005a 0x1a94332812900b2) (w 0x5fc02080030cf6 0x3e01082df001e 0x3c359801b0081 0x1542058600801f)) (q (w 0x14c02180c70326 0x10400785030722 0x660b989f0801f 0x19f2010c2d70281) (w 0x324051402d82ae 0x3c00181588083 0xb8c3b780ca80ab 0xa2c1f783ed0b3a))) (q (q (w 0x1c4427c81210b32 0x278406340598516 0x49402fc05700c2 0xac2e4803b0bb6) (w 0xfb42ce83370a52 0x1664330828b07de 0x77c02c80a709f2 0x5c33a802d00aa)) (q (w 0xc3278677001e 0xb402a828b0e22 0x19c2016c00f0006 0xc007802d0542) (w 0xb4058867e805b 0x3c096800f0006 0x77c277402d8006 0x31c2ea403b801e)))) (q (q (q (w 0x50a02ac04300a2 0x7b4084802100c6 0x13e02b804e8043 0x17c05140218042) (w 0x175440f80210192 0x10401040578cc2 0x175402b881f016a 0xc0ef80470cc2)) (q (w 0x18fc016864d001e 0x3c01d85450ab6 0x13aa023c00f0542 0x198401040578a52) (w 0x45405d85e7024a 0x9a202cc12101ae 0x2ac2b480bb0196 0xff409085430152))) (q (q (w 0x1aa433480590b02 0x5c001809d0d42 0x15642a68545008e 0x3c0ef802d0076) (w 0x137c008816a80b3 0x2f406582550ad2 0xfbc15a80d30176 0x1ee435385170a86)) (q (w 0x196c34d868307fa 0x35a008c1df002e 0x7408440618432 0xed40bd81ad029a) (w 0x1394113816d02d6 0x2ec12a825909be 0xad403080a70b02 0x4414581df0d4e))))) (q (q (q (q (w 0x11c01d855900b2 0x31a00ec02d001e 0x1774021812500ba 0xb7c1fa89d101b6) (w 0xc5c1e180d7014e 0x18e2b4812e80c3 0x19e14580dd009a 0x2fc03380ab00c5)) (q (w 0x1a1403080bb017a 0x1534008801d0ca6 0x77c016803b0ab2 0x164023828b001e) (w 0x26cc05a805e8023 0x46c0ce86610042 0x44090800303be 0x3c01d85590a8a))) (q (q (w 0x16542f44011808e 0x137c0b5801d8426 0xad401181df04aa 0x156434687850d4e) (w 0x3c01d85450022 0x8c00e4021808e 0x743738020803b 0x15640ef80110d1a)) (q (w 0x76007803b0a8a 0x17a2010c1210049 0x1d9408a80430112 0x10c41f780570046) (w 0x7405e80bf0042 0x1a3435681210216 0x77c00887850cda 0x11c01d85450ab2)))) (q (q (q (w 0x1d0a008c02d001e 0x3a00ec00708d6 0x3c00b86430db2 0x14d403b80a28043) (w 0x38c003836d097a 0x1e4300810f069e 0x1c9c2f08125040a 0x68c0d489a70cc2)) (q (w 0x15343db89170176 0xff421485270006 0x5c01680110042 0x2f429d4003801e) (w 0xfbc1f6804b01a6 0x150c00186a1006a 0x196c29380110242 0xb400780170d36))) (q (q (w 0xa8434140038042 0xe00780170006 0xc012c4770021 0x4423b80208007) (w 0x1d9405386e28043 0x7cc032801d08d6 0x1a8c2a2802105b6 0x3c00b868f0006)) (q (w 0x4423e801100a6 0x6c341401d804a 0xc00780170d46 0xe0088477003a) (w 0x190a007c4c50d41 0x2042008c5e112ba 0x7623086bd0336 0x19d2010c4790005)))))))) (q (q (q (q (q (q (w 0x27aa012c6a3002a 0xac42a7800701f6 0xb60d180cd1036 0x3742f480430371) (w 0xac0004035822a 0x28c05580a90b2a 0x31433080110bc2 0x1d4c341836f038e)) (q (w 0xd5433a865b0006 0x1a008c0030dea 0x5bc0d68137034e 0xae3b084450456) (w 0x8a40ae885f11f5 0xb2c222849913a6 0x177a01dc2bd0df6 0x28c09f808b0372))) (q (q (w 0xc9400080950da2 0xfd41e683d30cbe 0x13419880bb0866 0x37406b80430092) (w 0x25741ce84790242 0x21dc07840018006 0x1263408047888a 0x1c00c849f0059)) (q (w 0x4053881b019a 0x4c132803b0092 0xc23c8173015e 0x11c33940018022) (w 0xc23c80010cfa 0x141c0bd40018022 0x233c0fe88dd09a2 0x154c2ff87dd007e)))) (q (q (q (w 0x1406f401380fe 0x19f43b883d50822 0x4400080030026 0x1ec401e80188003) (w 0x8ac01c8185096a 0x1dc400183b9001e 0x6001800100b6 0x136c16d83bf0791)) (q (w 0x1605c84650d8a 0x2007c47f0005 0x27a000c00308fe 0x664321401187d6) (w 0xac32040138cea 0x8b431e402b815e 0x23c00984790056 0x18e2009c00305de))) (q (q (w 0x5cc057821b01d2 0xbfc32d864f09b2 0x4e27c801305fa 0x6bc015c479037d) (w 0x1c441a880cd0032 0x75415c82b711b2 0x19c4057863f0516 0x13e400986530d06)) (q (w 0x4e00780030002 0x4c2b6859b0005 0x704252802a805b 0x1c4427c88d906a2) (w 0x62015c0030516 0xee115808b028e 0xfc419a83e10dc9 0x19cc44385850b5e))))) (q (q (q (q (w 0x19d40ea82b70076 0x7041a8856d0c9e 0xb414588d90e22 0x10a400084f905de) (w 0x4e001847f0026 0x76252815f0039 0xa40b684cf0761 0xb609181e7058e)) (q (w 0x190c31f85630319 0x79c0e88028807b 0x1bbc3424029858e 0x29c016403f8906) (w 0xf40918029003a 0xc27483dd007e 0x7600983b90002 0x2ec00c822b0df5))) (q (q (w 0x7b42d240198006 0x10c02885d50722 0x190c330801901b2 0x1cb41964019801a) (w 0xd1440840298d0e 0x6cc0dd402d88c2 0x100c014802d051e 0x5a2014c4f90802)) (q (w 0x4425582b50176 0xba008c8c30d7a 0xcdc29483190cf2 0x1c0eb81d90696) (w 0x2ac25584b51022 0x1c01c86fa800f 0x100c014805d00aa 0x4a400883f50802)))) (q (q (q (w 0x158c31c8019014e 0x10a400688d30c86 0xc0008511003a 0x1e001847f0026) (w 0x26ca006c15f0055 0x221c4f886810116 0x1a0c3578173035e 0x234c0ea808f028a)) (q (w 0xa2c388835105be 0x3449684f911b2 0xa9c3f481b6801b 0x6c416680d109ae) (w 0xadc01581450d5e 0xd4416f88d303aa 0x13e446c828b0e22 0xbec1fa89528023))) (q (q (w 0x10a4008829305f2 0x3c00184e9001a 0x1e0008013000e 0x12006c0150cc5) (w 0xec006867f0966 0x11fc001802502e6 0xda002c003000e 0x193409186a30046)) (q (w 0x15240f38758801b 0xee403686430246 0x36003800d000a 0x2a433c800b0cb9) (w 0xcdc07287830156 0x1c243d182f50017 0x196c34181210216 0x3e16f88d30516)))))) (q (q (q (q (q (w 0x1c243d1800b0069 0x1a34090810b0046 0xb7c469828b0cda 0x4007806d001e) (w 0x3400283b9000e 0x3e00d86a28017 0x1ba2008c04f0371 0x2a405f80450042)) (q (w 0x4744e884090f76 0x442f4805112ba 0xa2c33680230cc2 0xb7c469800b001e) (w 0x1c002800d0002 0x1c005800f00d6 0xc239800308fe 0x414485228003))) (q (q (w 0x13b427282448007 0x1600080b70512 0x405b86cf0005 0x89405682428007) (w 0x9cc1f340078002 0x5c4103818f02ea 0x1c051800b8002 0x44411082070aba)) (q (w 0x167a006c00102a6 0x32007c00104ba 0x2c333400d88fe 0x81c08880070aba) (w 0x4006822102a6 0x34004869f08ee 0x10415940078002 0x157400080b70cc2)))) (q (q (q (w 0x400382610442 0x260008242800f 0x912005c00104b9 0x4123400d8002) (w 0x4e00080b68023 0x88200ac0010165 0x415740198002 0x7600083948037)) (q (w 0xa32010c0010565 0x419040258002 0xae000818a8053 0x782016c0010775) (w 0x4060402f8002 0xde0008248806b 0x4ea01cc0010aa9 0x42ab403b8002))) (q (q (w 0x10600083e8807b 0x164a021c0010acd 0x42bb40458002 0x126000842e808f) (w 0x542025c00104c1 0x4018404d8002 0x13e00082068063 0x352028c0010295)) (q (w 0x406740558002 0x600081da80af 0x1aba01dc2b50075 0x21417282b9088e) (w 0x217444383610132 0x28a02cc4f90f46 0x82020c0470082 0xdc027805700e6))))) (q (w 0x4c0084047819a 0xad417180510502 0x13c01782550286 0xc400c80cd006e) (w 0x1340044011800e 0xa740204015802a 0x269c12c816d02e2 0xbe027801900aa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,103366039699589),(1,16980476120),(2,16980312228),(3,229),(4,101167016476820),(5,1581241),(6,103366039732372),(7,1843393),(8,118204010250305),(9,149),(10,101167016222760),(11,2040039),(12,179),(13,16711647396),(14,16711663766),(16,12349259924),(17,17047003262),(18,1548462),(20,16711450772),(21,16711647365),(22,101167016550548),(23,16979771432),(24,532513),(25,5030594717594445920247897218228344),(26,12953551012),(27,125350835830825),(28,12349489326),(29,16711213119),(30,125356741525544),(31,1008876143908839511),(33,2039972),(34,12348293128),(35,125358754766934),(36,193),(37,2039993),(39,1515560),(40,11611185192),(44,2576175536713844387886040254578720),(45,16979533911),(57,1220742),(77,1416267481563032150045984118791972550156320800),(131,122605681082501),(163,10134519894),(177,1026915284114505769),(182,11745419304),(184,11208286248),(239,16711622696),(252,563017030140936269),(254,125358352932996),(255,11879702568),(317,106115221471367),(318,35738154770449),(331,12953559214),(336,2040033),(374,562985690569449504),(375,876630),(808,572025878663061551),(876,2040001),(920,125359358943328),(942,77379960255388947599196335),(1088,136354743648297),(1127,130307430326404),(1161,1153061707239112879),(1174,123153825849411),(1235,1564844),(1241,123155436830816),(1248,136349576364152),(1261,138548599619708),(1262,127005539819670)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730722 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x51c01780590cf9 0x19cc01b804f002a 0xbbc00c80110c9e 0x1cc2008c0070062) (w 0x460088689000e 0x4431f80470c79 0x9c0b14011800e 0x460248010804f)) (q (w 0x1440a389a70039 0x94a00ec01b0056 0x94015c16d05ae 0x440ef8019003a) (w 0x95c0b88072803b 0xdc00e40418042 0x12c0084037800e 0x14c0188044808f))) (q (q (w 0xdc31f8047003a 0x102008c0110db2 0x6402d801513b6 0x2704017401d809e) (w 0x1ac40278019002a 0x1d7200ec011003a 0xf741db88cf03fa 0x54009803903fe)) (q (w 0x13c00c80110772 0x742888561000e 0xac01c401d8a4e 0x740ef802b8032) (w 0xedc2508026803b 0xe0038003000a 0x1c358847b0d2d 0x4c1ee8002800b)))) (q (q (q (w 0x7400883b9000a 0x1944176809a8007 0xfc1fe84f903f2 0x160908011125a) (w 0x14320847b0c91 0xe0038003003a 0x112002c02d02c5 0x74090804b00a6)) (q (w 0x11bc32140118006 0xc00b80110c82 0x102001c049000e 0x13c008c0151366) (w 0x5623f80030032 0x12c00c80030021 0x1a2400b868308e2 0x1c0018681002a))) (q (q (w 0x1c01e802a8007 0xa84001401188fe 0x4600380110d2a 0x4200ac04f0055) (w 0x58a008c01508f6 0x3f4000800d038a 0x22000c0070026 0xca002c007000a)) (q (w 0xb5c13e85e50722 0x4a40008281004a 0x5400786490032 0xc15080110006) (w 0x244c00f81068003 0xe4002802105b2 0x642a280430026 0x92001c0150096))))) (q (q (w 0x11cc00686a313ba 0x37406d80a70176 0x401880530032 0xec1714005802a) (w 0x6c014828100e6 0x401880050d66 0x1cc0bb827a800b 0x2c01a8009052e)) (w 0x8c00c80050c9a 0x11fc00a40018002 0x1c4408014800b 0x80050006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h15 h28 h36 h44 h52 h58 h59 h64 h76 h78 h79 h81 h91 h100 h106 h110 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2730722 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1216,Z2394,Z4011⟩,⟨(R u79 Z346 79),Z1500,(R u37 (R u21 Z2710 21) 37),Z4133⟩,⟨(R u79 Z753 79),(R u101 (R u65 Z1692 65) 101),(R u57 Z3118 57),(R u79 Z753 79)⟩,⟨Z1001,Z2026,Z3522,Z1001⟩⟩,⟨⟨(R u65 Z68 65),(R u121 (R u91 Z1265 91) 121),(R u79 Z2426 79),Z4035⟩,⟨(R u65 Z446 65),(R u78 Z1538 78),(R u120 Z2794 120),Z4152⟩,⟨(R u12 Z796 12),Z1809,(R (R Z3207 u110 110) u122 122),(R u12 Z796 12)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 (R u106 Z2100 106) 121),Z3666,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z139,(R Z1337 u122 122),(R Z2487 u110 110),Z4071⟩,⟨(R (R Z538 u15 15) u27 27),(R u79 Z1582 79),Z2850,(R (R Z538 u15 15) u27 27)⟩,⟨Z894,(R u101 Z1894 101),Z3293,Z894⟩,⟨(R u85 Z1106 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3821,(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u91 Z1424 91),Z2639,Z4093⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2942 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z931 u81 81),(R u37 Z1961 37),Z3313,(R Z931 u81 81)⟩,⟨(R u85 Z1166 85),(R u37 Z2278 37),Z3911,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1220,Z2411,Z4019⟩,⟨(R Z379 u136 136),Z1511,(R u101 (R u85 Z2736 85) 101),Z4138⟩,⟨(R u79 Z761 79),Z1712,(R u121 Z3143 121),(R u79 Z761 79)⟩,⟨Z1029,(R u120 Z2047 120),Z3546,Z1029⟩⟩,⟨⟨Z87,(R u121 (R u91 Z1277 91) 121),Z2435,Z4041⟩,⟨(R u12 Z462 12),(R u78 Z1542 78),Z2804,Z4158⟩,⟨(R u79 (R u78 Z807 78) 79),(R Z1813 u100 100),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1066 85),(R u106 Z2145 106),Z3742,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u91 Z1369 91),Z2541,Z4076⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 Z1586 91),(R u120 (R Z2907 u116 116) 120),(R u91 (R u79 Z555 79) 91)⟩,⟨Z906,(R u101 (R Z1904 u69 69) 101),(R u120 Z3299 120),Z906⟩,⟨(R u85 Z1110 85),Z2214,Z3854,(R u85 Z1110 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1433,(R (R Z2645 u116 116) u123 123),Z4099⟩,⟨(R u78 Z698 78),Z1640,Z3052,(R u78 Z698 78)⟩,⟨Z936,(R u37 Z1972 37),Z3325,Z936⟩,⟨(R u85 Z1171 85),(R u101 Z2322 101),Z3917,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1224 120),(R u79 Z2415 79),Z4025⟩,⟨Z404,(R Z1521 u14 14),Z2753,Z4142⟩,⟨(R u79 Z772 79),(R Z1761 u100 100),Z3158,(R u79 Z772 79)⟩,⟨(R Z1038 u116 116),(R u120 Z2057 120),Z3608,(R Z1038 u116 116)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4045⟩,⟨(R u106 Z495 106),(R u78 Z1546 78),(R Z2829 u56 56),Z4165⟩,⟨(R u78 Z817 78),(R u52 (R u36 Z1837 36) 52),Z3241,(R u78 Z817 78)⟩,⟨(R u21 Z1077 21),(R (R (R u106 Z2166 106) u110 110) u122 122),Z3752,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u91 Z1384 91),Z2586,Z4084⟩,⟨(R u12 Z566 12),(R u91 (R u79 Z1591 79) 91),(R u120 (R Z2911 u116 116) 120),(R u12 Z566 12)⟩,⟨Z923,(R u37 Z1913 37),Z3303,Z923⟩,⟨Z1129,(R Z2221 u123 123),Z3900,Z1129⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1458 21),(R u52 Z2651 52),Z4124⟩,⟨(R u78 Z714 78),Z1656,(R (R Z3101 u122 122) u123 123),(R u78 Z714 78)⟩,⟨(R u91 Z970 91),(R u101 Z1995 101),Z3427,(R u91 Z970 91)⟩,⟨Z1193,(R (R Z2351 u14 14) u42 42),Z3989,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1229,Z2420,Z4029⟩,⟨(R u1 Z415 1),Z1530,(R u120 Z2790 120),Z4147⟩,⟨(R u79 Z776 79),(R u36 Z1774 36),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z776 79)⟩,⟨(R u21 Z1045 21),(R u57 Z2080 57),Z3613,(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1325,(R Z2482 u110 110),Z4065⟩,⟨(R u106 Z505 106),Z1562,(R u120 Z2840 120),(R u106 Z505 106)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),(R Z3262 u123 123),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1083 21),Z2170,Z3811,(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R u91 Z1392 91) u123 123),(R Z2592 u122 122),Z4088⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u91 Z1597 91),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z927,(R u101 Z1938 101),(R u120 Z3307 120),Z927⟩,⟨(R u21 Z1143 21),Z2255,Z3905,(R u21 Z1143 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1488 85),(R u52 (R u36 Z2661 36) 52),Z4128⟩,⟨(R (R u78 Z721 78) u110 110),(R u37 (R u1 Z1666 1) 37),(R u57 Z3106 57),(R (R u78 Z721 78) u110 110)⟩,⟨(R u91 Z980 91),Z2009,Z3503,(R u91 Z980 91)⟩,⟨(R Z1206 u56 56),Z2385,Z4001,(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1217 120),Z2399,Z4013⟩,⟨(R Z349 u69 69),Z1501,(R u37 (R u21 Z2716 21) 37),Z4134⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1698 65) 101),(R u121 Z3132 121),(R u79 Z754 79)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u36 Z2029 36),Z3524,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1268 121),(R u79 Z2427 79),Z4036⟩,⟨(R u65 Z447 65),Z1539,(R u120 Z2795 120),Z4153⟩,⟨Z797,Z1810,(R (R Z3209 u110 110) u122 122),Z797⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),Z3668,(R u85 Z1060 85)⟩⟩,⟨⟨Z141,(R Z1338 u122 122),Z2511,Z4072⟩,⟨(R u91 (R u79 Z550 79) 91),Z1583,(R u120 Z2887 120),(R u91 (R u79 Z550 79) 91)⟩,⟨Z898,(R u101 Z1895 101),Z3294,Z898⟩,⟨(R u85 Z1107 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3823,(R u85 Z1107 85)⟩⟩,⟨⟨Z285,(R u91 Z1425 91),(R (R Z2641 u116 116) u123 123),Z4094⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2943 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z932 u81 81),(R u37 Z1962 37),Z3321,(R Z932 u81 81)⟩,⟨(R u85 Z1167 85),(R u37 Z2287 37),Z3913,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1221 120),(R u79 Z2412 79),Z4020⟩,⟨Z400,Z1513,(R u101 (R u85 Z2742 85) 101),Z4139⟩,⟨(R u79 Z763 79),(R u106 Z1755 106),(R u121 Z3144 121),(R u79 Z763 79)⟩,⟨Z1032,(R u120 Z2051 120),Z3598,Z1032⟩⟩,⟨⟨Z88,(R u121 Z1280 121),Z2439,Z4042⟩,⟨(R u12 Z473 12),(R u78 Z1543 78),Z2806,Z4159⟩,⟨(R u79 Z811 79),(R Z1814 u100 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u79 Z811 79)⟩,⟨(R u85 Z1068 85),(R u106 Z2152 106),Z3746,(R u85 Z1068 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u91 Z1372 91),Z2548,Z4077⟩,⟨(R u79 Z556 79),(R u79 Z1587 79),(R u120 (R Z2908 u116 116) 120),(R u79 Z556 79)⟩,⟨Z920,Z1905,Z3300,Z920⟩,⟨(R u85 Z1111 85),(R Z2217 u123 123),Z3866,(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z290 78),(R Z1446 u76 76),(R Z2646 u123 123),Z4100⟩,⟨(R u78 Z702 78),Z1653,Z3097,(R u78 Z702 78)⟩,⟨(R Z962 u27 27),(R u101 Z1985 101),Z3327,(R Z962 u27 27)⟩,⟨Z1180,(R Z2325 u110 110),Z3981,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1226 120),Z2416,Z4026⟩,⟨Z405,(R Z1524 u14 14),Z2770,Z4143⟩,⟨(R u79 Z773 79),Z1765,Z3166,(R u79 Z773 79)⟩,⟨(R Z1039 u116 116),(R Z2059 u100 100),Z3610,(R Z1039 u116 116)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4047⟩,⟨(R u78 Z502 78),Z1548,(R u120 Z2837 120),Z4166⟩,⟨(R u78 Z818 78),(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z3258 u123 123),(R u78 Z818 78)⟩,⟨(R u21 Z1078 21),(R (R u106 Z2167 106) u122 122),Z3756,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R u91 Z1389 91) u123 123),(R (R Z2588 u116 116) u122 122),Z4085⟩,⟨(R u12 Z567 12),(R u91 Z1592 91),(R u57 Z2924 57),(R u12 Z567 12)⟩,⟨Z924,(R u101 Z1932 101),(R u120 Z3304 120),Z924⟩,⟨(R u21 Z1131 21),(R Z2222 u123 123),Z3901,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u85 Z1475 85),(R u52 (R u36 Z2655 36) 52),Z4125⟩,⟨(R u78 Z718 78),Z1657,(R (R (R Z3102 u116 116) u122 122) u123 123),(R u78 Z718 78)⟩,⟨(R u91 Z971 91),(R u101 Z1996 101),Z3489,(R u91 Z971 91)⟩,⟨Z1196,(R (R Z2354 u14 14) u42 42),Z3990,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1235,(R u79 Z2421 79),Z4031⟩,⟨(R u65 Z434 65),(R u78 Z1532 78),(R u120 Z2791 120),Z4148⟩,⟨Z777,Z1782,(R (R (R Z3184 u58 58) u64 64) u190 190),Z777⟩,⟨(R u21 Z1046 21),(R Z2086 u42 42),Z3661,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1328,(R Z2483 u110 110),Z4066⟩,⟨Z512,(R (R Z1574 u15 15) u27 27),(R u120 Z2841 120),Z512⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),(R Z3263 u123 123),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1085 21),Z2183,Z3813,(R u21 Z1085 21)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R u91 Z1393 91) u123 123),(R (R Z2593 u116 116) u122 122),Z4089⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1598 79) 91),(R u121 Z2939 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z928,(R Z1957 u110 110),(R u120 Z3308 120),Z928⟩,⟨(R u21 Z1144 21),(R u106 Z2261 106),Z3908,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1490 85),(R u52 Z2662 52),Z4130⟩,⟨(R (R u78 Z722 78) u110 110),(R u37 (R u1 Z1672 1) 37),(R u57 Z3111 57),(R (R u78 Z722 78) u110 110)⟩,⟨(R u91 Z982 91),Z2011,Z3517,(R u91 Z982 91)⟩,⟨Z1213,Z2387,Z4003,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z1218 120),(R Z2406 u15 15),Z4015⟩,⟨Z372,Z1504,(R u37 (R u21 Z2719 21) 37),Z4135⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1703 65) 101),(R u121 Z3137 121),(R u79 Z756 79)⟩,⟨Z1016,(R u120 Z2045 120),Z3525,Z1016⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1271 121),(R u79 Z2428 79),Z4037⟩,⟨Z455,(R u78 Z1540 78),Z2796,Z4156⟩,⟨(R u79 (R u78 Z805 78) 79),Z1811,(R (R Z3210 u110 110) u122 122),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1062 85),(R u121 Z2106 121),Z3670,(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z146 12),(R Z1339 u122 122),(R u121 Z2516 121),Z4073⟩,⟨(R u79 Z551 79),(R u91 Z1584 91),(R u120 Z2889 120),(R u79 Z551 79)⟩,⟨Z901,(R u101 Z1896 101),(R u120 Z3295 120),Z901⟩,⟨(R u85 Z1108 85),Z2201,Z3824,(R u85 Z1108 85)⟩⟩,⟨⟨Z286,(R u91 Z1427 91),(R (R Z2642 u116 116) u123 123),Z4097⟩,⟨(R u78 Z651 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2944 121),(R u78 Z651 78)⟩,⟨(R Z933 u81 81),(R u37 Z1969 37),Z3322,(R Z933 u81 81)⟩,⟨(R u85 Z1168 85),(R u101 Z2316 101),Z3915,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2413,Z4021⟩,⟨Z401,Z1515,(R u101 (R u85 Z2745 85) 101),Z4140⟩,⟨(R u79 Z764 79),(R u106 Z1756 106),(R u121 Z3150 121),(R u79 Z764 79)⟩,⟨Z1036,Z2052,Z3603,Z1036⟩⟩,⟨⟨(R u1 Z92 1),Z1288,Z2444,Z4043⟩,⟨(R u78 Z491 78),Z1544,Z2823,Z4160⟩,⟨(R u79 Z812 79),(R u52 (R u36 Z1824 36) 52),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z812 79)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u106 Z2158 106),Z3747,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u91 Z1375 91),(R (R Z2566 u58 58) u178 178),Z4078⟩,⟨(R u91 (R u79 Z557 79) 91),Z1588,(R u120 Z2909 120),(R u91 (R u79 Z557 79) 91)⟩,⟨Z921,(R u37 Z1907 37),(R u120 Z3301 120),Z921⟩,⟨(R u85 Z1112 85),(R Z2219 u123 123),Z3868,(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z291 78),Z1447,(R u52 Z2649 52),Z4101⟩,⟨(R u78 Z705 78),Z1654,(R (R (R Z3099 u116 116) u122 122) u123 123),(R u78 Z705 78)⟩,⟨(R u91 Z967 91),(R u101 Z1986 101),Z3328,(R u91 Z967 91)⟩,⟨Z1182,Z2332,Z3983,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1227 120),(R u79 Z2417 79),Z4027⟩,⟨Z406,Z1527,Z2771,Z4145⟩,⟨(R u79 Z774 79),(R u36 Z1770 36),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z774 79)⟩,⟨(R Z1040 u116 116),Z2064,Z3611,(R Z1040 u116 116)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4048⟩,⟨(R u106 (R u78 Z503 78) 106),Z1553,(R u120 Z2838 120),Z4167⟩,⟨(R u78 Z819 78),(R u37 Z1879 37),(R Z3259 u123 123),(R u78 Z819 78)⟩,⟨(R u21 Z1080 21),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3773,(R u21 Z1080 21)⟩⟩,⟨⟨Z173,(R (R u91 Z1390 91) u123 123),(R (R Z2589 u116 116) u122 122),Z4086⟩,⟨(R u12 Z570 12),(R u79 Z1595 79),(R u57 Z2925 57),(R u12 Z570 12)⟩,⟨Z925,(R u101 Z1934 101),(R u120 Z3305 120),Z925⟩,⟨(R u21 Z1133 21),(R u106 Z2250 106),Z3903,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1481 85),(R u52 Z2656 52),Z4126⟩,⟨(R (R u78 Z719 78) u110 110),Z1658,(R (R Z3104 u116 116) u122 122),(R (R u78 Z719 78) u110 110)⟩,⟨Z972,(R u101 Z1997 101),Z3491,Z972⟩,⟨Z1199,Z2382,Z3997,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1242 57),(R u79 Z2424 79),Z4032⟩,⟨(R u65 Z440 65),(R u78 Z1536 78),(R u120 Z2792 120),Z4149⟩,⟨(R u12 Z794 12),Z1785,(R (R Z3205 u110 110) u122 122),(R u12 Z794 12)⟩,⟨(R u21 Z1049 21),(R u121 (R u106 Z2093 106) 121),Z3663,(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1331,(R Z2484 u110 110),Z4069⟩,⟨(R u12 Z516 12),(R (R Z1579 u15 15) u27 27),(R u120 Z2842 120),(R u12 Z516 12)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),Z3291,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1103 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3816,(R u85 Z1103 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R u91 Z1421 91),Z2594,Z4090⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u79 Z1599 79),(R u121 Z2940 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z929,Z1958,Z3309,Z929⟩,⟨(R u85 Z1156 85),(R (R Z2274 u76 76) u100 100),Z3909,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u85 Z1493 85),(R u52 (R u36 Z2663 36) 52),Z4131⟩,⟨(R (R u78 Z723 78) u110 110),(R u37 (R u1 Z1677 1) 37),(R u57 Z3112 57),(R (R u78 Z723 78) u110 110)⟩,⟨(R Z985 u81 81),(R u36 Z2016 36),Z3519,(R Z985 u81 81)⟩,⟨Z1214,Z2388,Z4005,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1219,Z2409,Z4017⟩,⟨(R Z374 u136 136),Z1507,(R u37 (R u21 Z2720 21) 37),Z4136⟩,⟨(R u79 Z757 79),(R u101 (R u65 Z1704 65) 101),(R u121 Z3138 121),(R u79 Z757 79)⟩,⟨Z1017,Z2046,Z3545,Z1017⟩⟩,⟨⟨(R u65 Z71 65),(R u121 (R u91 Z1274 91) 121),Z2429,Z4040⟩,⟨Z459,Z1541,Z2797,Z4157⟩,⟨(R u79 (R u78 Z806 78) 79),(R Z1812 u100 100),Z3211,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1064 85),(R u121 Z2109 121),Z3703,(R u85 Z1064 85)⟩⟩,⟨⟨(R u12 Z149 12),(R Z1340 u122 122),(R Z2537 u81 81),Z4074⟩,⟨(R u91 Z554 91),(R u91 (R u79 Z1585 79) 91),(R u120 (R Z2906 u116 116) 120),(R u91 Z554 91)⟩,⟨Z903,(R u101 Z1898 101),(R u120 Z3298 120),Z903⟩,⟨(R u85 Z1109 85),Z2205,Z3825,(R u85 Z1109 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u91 Z1429 91),(R (R Z2644 u116 116) u123 123),Z4098⟩,⟨(R u78 Z654 78),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u78 Z654 78)⟩,⟨(R Z934 u81 81),(R u37 Z1970 37),Z3323,(R Z934 u81 81)⟩,⟨(R u85 Z1170 85),(R u101 Z2317 101),Z3916,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1223 120),Z2414,Z4024⟩,⟨Z403,Z1518,(R u101 (R u85 Z2746 85) 101),Z4141⟩,⟨(R u79 Z771 79),(R u106 Z1758 106),Z3155,(R u79 Z771 79)⟩,⟨(R Z1037 u116 116),(R u120 Z2053 120),Z3606,(R Z1037 u116 116)⟩⟩,⟨⟨(R Z113 u131 131),Z1294,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4044⟩,⟨(R u106 (R u78 Z492 78) 106),(R u78 Z1545 78),Z2824,Z4161⟩,⟨(R u79 Z813 79),(R u36 Z1825 36),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z813 79)⟩,⟨Z1076,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3749,Z1076⟩⟩,⟨⟨(R u12 Z158 12),(R u91 Z1378 91),Z2577,Z4083⟩,⟨(R u91 Z558 91),(R u79 Z1589 79),(R u120 (R Z2910 u116 116) 120),(R u91 Z558 91)⟩,⟨Z922,(R u37 Z1908 37),Z3302,Z922⟩,⟨Z1128,(R Z2220 u123 123),Z3898,Z1128⟩⟩,⟨⟨(R u78 Z293 78),(R u21 Z1449 21),(R u52 (R u36 Z2650 36) 52),Z4102⟩,⟨(R u78 Z709 78),Z1655,(R (R (R Z3100 u116 116) u122 122) u123 123),(R u78 Z709 78)⟩,⟨Z969,(R u101 Z1987 101),Z3388,Z969⟩,⟨Z1187,Z2343,Z3987,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1228 120),(R u79 Z2418 79),Z4028⟩,⟨(R u1 Z408 1),(R u78 Z1529 78),(R Z2776 u56 56),Z4146⟩,⟨(R u79 Z775 79),(R u36 Z1773 36),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u79 Z775 79)⟩,⟨(R Z1041 u116 116),(R u57 Z2076 57),Z3612,(R Z1041 u116 116)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2470,Z4049⟩,⟨(R u106 (R u78 Z504 78) 106),Z1557,(R u120 Z2839 120),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R Z3260 u123 123),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1081 21),(R (R (R u106 Z2169 106) u110 110) u122 122),Z3810,(R u21 Z1081 21)⟩⟩,⟨⟨Z179,(R (R u91 Z1391 91) u123 123),(R (R Z2591 u116 116) u122 122),Z4087⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u91 (R u79 Z1596 79) 91),(R u57 Z2928 57),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨Z926,(R u101 Z1937 101),Z3306,Z926⟩,⟨(R u21 Z1140 21),(R u106 Z2252 106),Z3904,(R u21 Z1140 21)⟩⟩,⟨⟨Z332,(R u85 Z1482 85),(R u52 (R u36 Z2657 36) 52),Z4127⟩,⟨(R (R u78 Z720 78) u110 110),Z1659,Z3105,(R (R u78 Z720 78) u110 110)⟩,⟨(R u91 Z979 91),(R u101 Z1999 101),Z3495,(R u91 Z979 91)⟩,⟨(R Z1205 u56 56),Z2383,Z3999,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1245 57),Z2425,Z4033⟩,⟨(R u65 Z441 65),Z1537,(R u120 Z2793 120),Z4151⟩,⟨(R u12 Z795 12),Z1808,(R Z3206 u122 122),(R u12 Z795 12)⟩,⟨(R u21 Z1053 21),(R u121 (R u106 Z2096 106) 121),Z3665,(R u21 Z1053 21)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1336 u122 122),(R Z2485 u110 110),Z4070⟩,⟨(R u12 Z521 12),(R u91 Z1580 91),Z2849,(R u12 Z521 12)⟩,⟨Z883,(R u101 Z1892 101),(R u120 Z3292 120),Z883⟩,⟨(R u85 Z1104 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3820,(R u85 Z1104 85)⟩⟩,⟨⟨Z247,(R u91 Z1422 91),Z2636,Z4092⟩,⟨(R u79 (R u78 Z645 78) 79),Z1606,(R u121 Z2941 121),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),(R u120 Z3310 120),(R Z930 u81 81)⟩,⟨(R u85 Z1157 85),Z2276,Z3910,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1496,(R u52 (R u36 Z2667 36) 52),Z4132⟩,⟨(R u79 Z751 79),(R u37 (R u1 Z1678 1) 37),(R u57 Z3117 57),(R u79 Z751 79)⟩,⟨Z989,(R u36 Z2022 36),Z3521,Z989⟩,⟨(R u120 Z1215 120),Z2390,Z4006,(R u120 Z1215 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

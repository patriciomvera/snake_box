import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2610774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683755) (lf 57349) (lf 57349)) (lf 8560118009301034123400) (lf 663631) (lf 68727731888189)) (node (lf 95117487743109) (lf 97318457376912) (lf 136354006204568) (lf 3277079)) (node (lf 7822230218758660702340) (lf 8389107765) (lf 13060772241828601151522) (lf 3219847)) (node (lf 10805780625) (lf 963883583311200390) (lf 8523735143) (lf 126455112319016))) (node (node (lf 2483101701) (lf 7315267629) (lf 6107619411) (lf 1139548160517701820)) (node (lf 26940249612297) (lf 33538661720085) (lf 1810525) (lf 3195179)) (node (lf 119307817394313) (lf 1564859) (lf 495453140528185382) (lf 139647641436176)) (node (lf 95119098552453) (lf 1695949) (lf 7449747505) (lf 139650057355316))) (node (node (lf 2617319431) (lf 4228259887) (lf 117112149942421) (lf 140204578824415)) (node (lf 10403094675) (lf 12752191666) (lf 14832804045) (lf 3342661)) (node (lf 14832378011) (lf 1597507) (lf 8121032807) (lf 11274616867)) (node (lf 11745435815) (lf 7315628109) (lf 2056419) (lf 17046683715))) (node (node (lf 1677795333) (lf 3288719401) (lf 51682885550102) (lf 3227907)) (node (lf 10268876947) (lf 4228358203) (lf 14967070935) (lf 3293535)) (node (lf 14966841499) (lf 14295801989) (lf 1007723) (lf 876579)) (node (lf 468400752277372936) (lf 7449731143) (lf 2056315) (lf 139652339056726)))) (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (lf 876603) (lf 6510223437) (lf 68727664771132)) (node (lf 112711552835717) (lf 3557187603) (lf 8255152219) (lf 3178789)) (node (lf 1252047976952643590) (lf 12685107381) (lf 15906414757) (lf 10939924496)) (node (lf 417827) (lf 4765294601) (lf 8523735087) (lf 138549740404776))) (node (node (lf 4630814725) (lf 11879686309) (lf 14295916691) (lf 69827243663423)) (node (lf 6493974569610265067656) (lf 32988905898004) (lf 53332555767885) (lf 3326251)) (node (lf 972878685320454292) (lf 17114325167) (lf 128108608413863) (lf 98966247473176)) (node (lf 11342749829) (lf 1695939) (lf 60480388137008) (lf 14362894422))) (node (node (lf 4765048839) (lf 7449600047) (lf 990910679573217476) (lf 1153061709118554302)) (node (lf 945853788618653843) (lf 12416622761) (lf 1826911) (lf 3342663)) (node (lf 14832328845) (lf 811075) (lf 8121032745) (lf 548899)) (node (lf 15503532199) (lf 14027432077) (lf 1859763) (lf 126458065109076))) (node (node (lf 2751602697) (lf 3288703017) (lf 999917878962176198) (lf 3318163)) (node (lf 14295408787) (lf 12819341499) (lf 17114587351) (lf 3195235)) (node (lf 999903581619568782) (lf 6912860231) (lf 2056427) (lf 16643981347)) (node (lf 101716705222823) (lf 4058707078566841466894) (lf 8523833435) (lf 16643981408)))) (node (node (node (lf 1204359) (lf 1925293) (lf 6510223377) (lf 139105067180253)) (node (lf 96216999387271) (lf 12148170899) (lf 14967087323) (lf 3309861)) (node (lf 18143619768329) (lf 139100905971885) (lf 129757540286628) (lf 13087408144)) (node (lf 1466531) (lf 57179302821896) (lf 140203773452495) (lf 116560312827956))) (node (node (lf 11074117765) (lf 11611185293) (lf 8043744303020015894674) (lf 69827176415294)) (node (lf 7674638256168252850312) (lf 846777897163571348) (lf 105181121531399715726983244) (lf 3277117)) (node (lf 1269907) (lf 4228358177) (lf 1071984270166999206) (lf 117657945423896)) (node (lf 12148056197) (lf 1925339) (lf 59380607877168) (lf 15436636262))) (node (node (lf 13355835527) (lf 12819226791) (lf 990910679573102740) (lf 141304359002361)) (node (lf 46732801122323) (lf 16711622825) (lf 69825498701911) (lf 3260747)) (node (lf 990879889287708812) (lf 1859779) (lf 15638257833) (lf 14227767331)) (node (lf 127005338427527) (lf 15906611405) (lf 141303956185305) (lf 138552693194836))) (node (node (lf 92918464454791) (lf 3288670225) (lf 122060220809414) (lf 3326217)) (node (lf 14295441557) (lf 12550824091) (lf 53332690051105) (lf 3195245)) (node (lf 2214797329) (lf 56630687948871) (lf 7315497005) (lf 17046683683)) (node (lf 101716168319113) (lf 14027448463) (lf 16980599003) (lf 15772467302)))) (node (node (node (lf 1597587) (lf 1053944579064430754) (lf 1728595) (lf 139104127525053)) (node (lf 11745222791) (lf 1482805) (lf 14967070875) (lf 3260711)) (node (lf 17593863946248) (lf 1564735) (lf 61029808136231) (lf 126453501706256)) (node (lf 29139809902597) (lf 745549) (lf 1076488969238724782) (lf 12080472116))) (node (node (lf 13221798021) (lf 15906218125) (lf 50583239802900) (lf 141304358985919)) (node (lf 3422724115) (lf 12416606375) (lf 139103053766869) (lf 3350935)) (node (lf 14698111123) (lf 4161241136) (lf 1908841) (lf 15771828248)) (node (lf 56628003282983) (lf 6241787981) (lf 811091) (lf 16643981379))) (node (node (lf 22541666164743) (lf 16040583343) (lf 52232641372183) (lf 3162371)) (node (lf 46732801122309) (lf 136901614280857) (lf 12913153249393756520526) (lf 3277149)) (node (lf 14966595727) (lf 11953868503918561476612) (lf 1925227) (lf 786467)) (node (lf 26940786663433) (lf 5436465223) (lf 140754200363224) (lf 14362173526))) (node (node (lf 92919001325701) (lf 97318524493969) (lf 136903762026649) (lf 3293461)) (node (lf 12147925125) (lf 4094124085) (lf 53332622934048) (lf 3285391)) (node (lf 1297089471455625232) (lf 118211393151111) (lf 15906480301) (lf 13087604776)) (node (lf 6789194545579406164104) (lf 16040845519) (lf 16846119099) (lf 16643981419))))) (node (node (node (node (node (lf 155653) (lf 17047576702) (lf 155653) (lf 155653)) (lf 8560118009301034107016) (lf 6510223439) (lf 68726792364093)) (node (lf 112709673787525) (lf 97318323159184) (lf 1794139) (lf 3293463)) (node (lf 47830433718291) (lf 8389107757) (lf 1892579) (lf 3309947)) (node (lf 1335331) (lf 1035941177349128326) (lf 7449927759) (lf 11275165736))) (node (node (lf 4630585349) (lf 4094009381) (lf 5839151123) (lf 1153060608667254972)) (node (lf 44533509398537) (lf 32988906012708) (lf 53332555817045) (lf 3244331)) (node (lf 119309428007049) (lf 17114325179) (lf 495452590436827174) (lf 10200834072)) (node (lf 11611218085) (lf 1679555) (lf 7315726385) (lf 14227767363))) (node (node (lf 4764803079) (lf 7449485359) (lf 121510599237829) (lf 140204578824383)) (node (lf 12013707411) (lf 12349489318) (lf 16980353237) (lf 3211591)) (node (lf 10403094669) (lf 565315) (lf 66527500754985) (lf 11275624488)) (node (lf 96218610196615) (lf 14027432133) (lf 2056403) (lf 17047249022))) (node (node (lf 2751537157) (lf 3288719401) (lf 122610110882003) (lf 3252619)) (node (lf 99516071190675) (lf 4094124083) (lf 17114587355) (lf 3318163)) (node (lf 104464343318670) (lf 954875284410613892) (lf 1941739) (lf 1925155)) (node (lf 468400752277356552) (lf 5302181903) (lf 8523849851) (lf 15435874400)))) (node (node (node (lf 1204357) (lf 10994736881380318609442) (lf 794705) (lf 68726725247036)) (node (lf 13758734477) (lf 11289668610479358230546) (lf 6376087635) (lf 3195173)) (node (lf 1253401) (lf 139100906021045) (lf 129757943185604) (lf 92368640737296)) (node (lf 811043) (lf 5436383241) (lf 69826438291535) (lf 139649252048936))) (node (node (lf 10000343173) (lf 12685025453) (lf 14698602707) (lf 69826438225983)) (node (lf 7674566190327676371080) (lf 103916265447589) (lf 68725987057749) (lf 3227955)) (node (lf 972878684850651272) (lf 2089151) (lf 127008828350631) (lf 10201096216)) (node (lf 99517413499013) (lf 1794255) (lf 495455339618631728) (lf 786499))) (node (node (lf 11208302727) (lf 11879702695) (lf 990910679573217428) (lf 1153061709118423230)) (node (lf 1220629) (lf 12416622745) (lf 53332690034775) (lf 3162443)) (node (lf 14832607387) (lf 1614019) (lf 860201) (lf 1597475)) (node (lf 127004935774343) (lf 14832738501) (lf 1728691) (lf 14227955796))) (node (node (lf 2751668233) (lf 3288703017) (lf 122060287959250) (lf 3326211)) (node (lf 117110136283283) (lf 12685107355) (lf 17114587343) (lf 3228003)) (node (lf 122058542678158) (lf 6912925767) (lf 1941613) (lf 16644333688)) (node (lf 128104984289447) (lf 14027448519) (lf 8523833403) (lf 16912449632)))) (node (node (node (lf 1335431) (lf 1433763) (lf 14027440332) (lf 139105067180221)) (node (lf 113809185431687) (lf 1532083) (lf 14832853203) (lf 3326245)) (node (lf 18143619751945) (lf 16980091061) (lf 129757942939812) (lf 116557896908816)) (node (lf 1859747) (lf 57179973926920) (lf 140203773452463) (lf 117659824472116))) (node (node (lf 13221601413) (lf 15906218149) (lf 1744981) (lf 69826371108926)) (node (lf 7674638256168252833928) (lf 828761849185206420) (lf 12839366271999406669900) (lf 3211583)) (node (lf 1532059) (lf 4228259873) (lf 1044962122311188646) (lf 10201333784)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 1007715) (lf 1925187))) (node (node (lf 13356032135) (lf 11745419407) (lf 1761367) (lf 17249059068)) (node (lf 29138736029701) (lf 16711622809) (lf 69825498701903) (lf 3293515)) (node (lf 990895282853200020) (lf 1613893) (lf 136904835915945) (lf 14228414548)) (node (lf 15503515783) (lf 15906480269) (lf 141303956185273) (lf 139652204838996))) (node (node (lf 92919001325703) (lf 401449) (lf 136903762043093) (lf 3178773)) (node (lf 99516071190661) (lf 16845856923) (lf 53332689952801) (lf 3309933)) (node (lf 53328528744465) (lf 56630687883271) (lf 13429788191944845393964) (lf 17046986878)) (node (lf 128104447385737) (lf 14966972615) (lf 16980598971) (lf 136354877866086)))) (node (node (node (lf 873787397950718084) (lf 1417261) (lf 5839167571) (lf 1153060609606910172)) (node (lf 13892706439) (lf 33538661834789) (lf 14698569883) (lf 3309863)) (node (lf 17593863929864) (lf 8523341883) (lf 495453140528414790) (lf 15771762704)) (node (lf 10773096719422698307588) (lf 745551) (lf 1144045712696787118) (lf 15772057652))) (node (node (lf 7231862348606289805445) (lf 8707709976289488437388) (lf 46734747664404) (lf 141304358887647)) (node (lf 3422740499) (lf 12819308711) (lf 14832853205) (lf 3178821)) (node (lf 14698373275) (lf 4161241120) (lf 8121032807) (lf 136349643374616)) (node (lf 56627600613383) (lf 7315529805) (lf 811059) (lf 16644595832))) (node (node (lf 1677795335) (lf 16040452239) (lf 51682885648454) (lf 3187075)) (node (lf 10182836929063844724740) (lf 136901614182553) (lf 12913288357932669026382) (lf 3293533)) (node (lf 14966841505) (lf 14295867589) (lf 893035) (lf 1335392)) (node (lf 216195324652584968) (lf 6376005711) (lf 140754200363192) (lf 15772336214))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 136354006221012) (lf 3326229)) (node (lf 14295408773) (lf 8389107771) (lf 53332622835744) (lf 3342703)) (node (lf 1319065) (lf 127007486173319) (lf 139104127393965) (lf 116559507521576)) (node (lf 8560118009301034123428) (lf 16040714383) (lf 9372081034554964132026) (lf 16644923512))))) (node (node (node (node (node (lf 155655) (lf 138555109113976) (lf 155655) (lf 155655)) (lf 385069) (lf 6510223437) (lf 68727664902236)) (node (lf 11611021453) (lf 1466419) (lf 6376104027) (lf 3211553)) (node (lf 47830433718279) (lf 68723570810925) (lf 15906709669) (lf 83572547584016)) (node (lf 303139) (lf 1035945575395639430) (lf 7449927727) (lf 15771959336))) (node (node (lf 2483200005) (lf 7315234853) (lf 14430150867) (lf 2089087)) (node (lf 97316511015049) (lf 32988906012692) (lf 68725987057755) (lf 3260715)) (node (lf 828750302635262088) (lf 17114325179) (lf 131407277777095) (lf 10939990040)) (node (lf 99517145063557) (lf 1794253) (lf 7315529777) (lf 14228676692))) (node (node (lf 2617434119) (lf 4228243495) (lf 121510599237781) (lf 140203773386943)) (node (lf 14161191059) (lf 12752191654) (lf 16980353229) (lf 3227975)) (node (lf 12684845205) (lf 581699) (lf 7047274537) (lf 12080021539)) (node (lf 127005338443943) (lf 14832771277) (lf 2056371) (lf 117661971955796))) (node (node (lf 22541666230281) (lf 3288719377) (lf 119311441748167) (lf 3260675)) (node (lf 117108257235091) (lf 8254890043) (lf 140202699579599) (lf 3342687)) (node (lf 122056529363086) (lf 1630279) (lf 1958123) (lf 1335403)) (node (lf 97318121824421) (lf 7449862223) (lf 8389615707) (lf 876640)))) (node (node (node (lf 1335429) (lf 1433773) (lf 6510223377) (lf 141304224768237)) (node (lf 918828891648401540) (lf 1482931) (lf 8255168603) (lf 3227941)) (node (lf 18143619768341) (lf 16980091067) (lf 129757943185572) (lf 98965710602256)) (node (lf 1351843) (lf 57179973926980) (lf 69826438291503) (lf 12080144436))) (node (node (lf 11074084997) (lf 15906250925) (lf 14430134419) (lf 69827176546398)) (node (lf 7674638247921714299016) (lf 101716973625493) (lf 68725987057741) (lf 3277107)) (node (lf 972878685320454280) (lf 17114325167) (lf 131407143297191) (lf 13087473688)) (node (lf 12148121765) (lf 1925327) (lf 60480387940400) (lf 1597536))) (node (node (lf 13355786375) (lf 12819243183) (lf 972894631594852500) (lf 1153061708313116862)) (node (lf 29138736029715) (lf 16711622837) (lf 69825498701915) (lf 3195211)) (node (lf 12684894357) (lf 1630403) (lf 8121032745) (lf 1335363)) (node (lf 11745419399) (lf 15906480325) (lf 137454121795762) (lf 15772319828))) (node (node (lf 79790579942186610048679940) (lf 3288702993) (lf 118761685926086) (lf 3350935)) (node (lf 10268876933) (lf 16845873339) (lf 1144036915530088654) (lf 3309923)) (node (lf 122058542629006) (lf 5839052807) (lf 8389501005) (lf 16912449571)) (node (lf 128104447402121) (lf 14966989007) (lf 114248139091603012690067514) (lf 17046683744)))) (node (node (node (lf 1597575) (lf 1532079) (lf 14027440272) (lf 141304224653533)) (node (lf 11745239183) (lf 1466515) (lf 14832853147) (lf 3211559)) (node (lf 17593863946260) (lf 16980091053) (lf 1892455) (lf 117657408552976)) (node (lf 1351717) (lf 57179973910536) (lf 131407143362735) (lf 12080382004))) (node (node (lf 11074183301) (lf 12684992653) (lf 51132995510293) (lf 141304358985967)) (node (lf 1204243) (lf 846776247694688404) (lf 12839492374438441861196) (lf 3277119)) (node (lf 1794203) (lf 4094042145) (lf 1071984270166769830) (lf 126454038577176)) (node (lf 1368103) (lf 1679437) (lf 1007699) (lf 1597547))) (node (node (lf 891803995215036551) (lf 16040452263) (lf 52232641470535) (lf 17249059064)) (node (lf 46730922074117) (lf 101716973658265) (lf 69825364451415) (lf 3342667)) (node (lf 990895282853200012) (lf 5704884293) (lf 16712016041) (lf 14362001443)) (node (lf 8486285992611741450374) (lf 8707854109071898083468) (lf 141303956054201) (lf 14362083414))) (node (node (lf 84122371432581) (lf 3288670225) (lf 119311441764505) (lf 3227925)) (node (lf 117108257235077) (lf 9224227824150620029082) (lf 53332555735073) (lf 3342701)) (node (lf 6509830169) (lf 98531217821735768159698950) (lf 16980484301) (lf 98967321215016)) (node (lf 128105521225897) (lf 16040714439) (lf 17114816731) (lf 138553901154406)))) (node (node (node (lf 1089541) (lf 3288703013) (lf 6107603027) (lf 1153060609606910140)) (node (lf 13892968591) (lf 33538661834773) (lf 16846119067) (lf 3326247)) (node (lf 119307280490633) (lf 8523341871) (lf 495453140528414758) (lf 136349106503696)) (node (lf 10773132750418740527108) (lf 876635) (lf 7449976913) (lf 136351522422836))) (node (node (lf 1105927) (lf 1433647) (lf 50583239688212) (lf 141304358887615)) (node (lf 5570224147) (lf 12819259559) (lf 16980353243) (lf 3227973)) (node (lf 10805797013) (lf 4161142816) (lf 860263) (lf 138548666662936)) (node (lf 10846892702916925472774) (lf 6241755205) (lf 679987) (lf 16912449603))) (node (node (lf 2751537159) (lf 8781505959783715618958) (lf 51682885648406) (lf 3195139)) (node (lf 10182981044251920580612) (lf 1116994424494424216) (lf 12913288357382577635406) (lf 3342685)) (node (lf 12819062927) (lf 117111747289221) (lf 909419) (lf 15435874339)) (node (lf 468400752277372964) (lf 7449747535) (lf 140754200232120) (lf 136353804124246))) (node (node (lf 756688309476966532) (lf 97318457409704) (lf 119311374647448) (lf 3211543)) (node (lf 14295670933) (lf 68723570860085) (lf 53332488618016) (lf 3252619)) (node (lf 1319057) (lf 127008023044231) (lf 1135037413930401964) (lf 117659019165736)) (node (lf 8560081976655523119240) (lf 1712209) (lf 2072701) (lf 16912449643))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139654620758136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 663629) (lf 68727664902204)) (node (lf 13758505101) (lf 3959857203) (lf 6241869907) (lf 3326241)) (node (lf 1252013892092182534) (lf 11658900734477227950124) (lf 15637979301) (lf 9663963152)) (node (lf 319523) (lf 5436399685) (lf 8523735119) (lf 136350717116456))) (node (node (lf 4630683653) (lf 7315365933) (lf 14698586323) (lf 69827243663455)) (node (lf 114910844559503) (lf 29140413874196) (lf 68725718605909) (lf 3309867)) (node (lf 972865490711117960) (lf 1564847) (lf 131407277777063) (lf 92369177608216)) (node (lf 12148088997) (lf 1925325) (lf 60480388137040) (lf 14362001475))) (node (node (lf 4764917767) (lf 7449468967) (lf 119311307415701) (lf 1153061709118554334)) (node (lf 14161240211) (lf 12752142502) (lf 1135028616763703500) (lf 3293511)) (node (lf 14832328853) (lf 680003) (lf 991337) (lf 12080930868)) (node (lf 11342766215) (lf 15906513101) (lf 1859795) (lf 14227865684))) (node (node (lf 1677860873) (lf 401455) (lf 122610110881991) (lf 3293443)) (node (lf 12147925139) (lf 4228341811) (lf 14967038159) (lf 3162467)) (node (lf 122058542678170) (lf 5839118407) (lf 1925347) (lf 1925283)) (node (lf 101716168335525) (lf 7449731087) (lf 8389615675) (lf 1925216)))) (node (node (node (lf 1597573) (lf 1532077) (lf 663569) (lf 141304224768221)) (node (lf 9731956871) (lf 12550840499) (lf 4501428942933745877018) (lf 3260709)) (node (lf 13745439023113) (lf 12685058221) (lf 127558517031076) (lf 9664225296)) (node (lf 1368227) (lf 43985163288584) (lf 110621361574202983892762670) (lf 13087703092))) (node (node (lf 13221568645) (lf 12684992677) (lf 14698569875) (lf 69827176546366)) (node (lf 7674638256168252850316) (lf 846777897163571364) (lf 68725718556749) (lf 3309875)) (node (lf 7969822190145161560200) (lf 4228358193) (lf 1071984270166999238) (lf 116558433779736)) (node (lf 11611185285) (lf 1794243) (lf 60480119504944) (lf 15435874371))) (node (node (lf 11208351879) (lf 16040468655) (lf 990909030104334484) (lf 1148555359906676926)) (node (lf 46730922074131) (lf 12416524441) (lf 53332690001999) (lf 3244363)) (node (lf 846764701211852940) (lf 1728707) (lf 16712016103) (lf 1597603)) (node (lf 15503581351) (lf 13758931085) (lf 2039929) (lf 136353669906516))) (node (node (lf 84122371432583) (lf 401453) (lf 122060287959238) (lf 3211529)) (node (lf 12147957909) (lf 16845889723) (lf 53332690051153) (lf 3342691)) (node (lf 1318945) (lf 6912794631) (lf 8389500973) (lf 16912769148)) (node (lf 101716705222821) (lf 16040730831) (lf 17114833147) (lf 15435915366)))) (node (node (node (lf 1335443) (lf 1925295) (lf 14027423888) (lf 141304224653501)) (node (lf 13892722831) (lf 12550824083) (lf 16846151899) (lf 3227943)) (node (lf 13745371906056) (lf 1135011022429913260) (lf 61029808365607) (lf 9664462864)) (node (lf 29140078370853) (lf 647245) (lf 140203773255855) (lf 126455917625396))) (node (node (lf 13221666949) (lf 15906349229) (lf 50583239802948) (lf 141304358985951)) (node (lf 1543675923) (lf 846777897163456660) (lf 12839492372788973043788) (lf 3326271)) (node (lf 12550627475) (lf 34088887386144) (lf 1071983720075411622) (lf 10201423896)) (node (lf 25841275035655) (lf 5436448837) (lf 1007667) (lf 1925315))) (node (node (lf 1122313) (lf 12819226767) (lf 52232641470487) (lf 17249042680)) (node (lf 46732801155093) (lf 136901614280873) (lf 69825364418639) (lf 3178845)) (node (lf 990895282853150860) (lf 5704818693) (lf 136355080093864) (lf 14362632278)) (node (lf 1384489) (lf 1695823) (lf 136904835801273) (lf 126458199326806))) (node (node (lf 92918464454789) (lf 401425) (lf 136903762043033) (lf 3277077)) (node (lf 117110136316053) (lf 1548349) (lf 53332622934096) (lf 3211631)) (node (lf 6509830161) (lf 127008023109831) (lf 16980484269) (lf 11274838056)) (node (lf 128104984289417) (lf 13893165199) (lf 17114816699) (lf 139653412798566)))) (node (node (node (lf 1409359877) (lf 4094042157) (lf 5704933395) (lf 1153060609606779068)) (node (lf 927837190414786694) (lf 29140480991253) (lf 9224371956933029675162) (lf 3162411)) (node (lf 119309428007061) (lf 1432213954964701230) (lf 468430992672604198) (lf 138548129792016)) (node (lf 99517413531813) (lf 12175328519692063703106) (lf 7449976881) (lf 138550545711156))) (node (node (lf 1543577607) (lf 3288719399) (lf 119311307530437) (lf 141304358756543)) (node (lf 3422773267) (lf 104465954128038) (lf 139103053717709) (lf 3293509)) (node (lf 12684894363) (lf 4026925088) (lf 7047274537) (lf 139648178307096)) (node (lf 10847144907794593103878) (lf 7315497029) (lf 67076786634802) (lf 16913031292))) (node (node (lf 22541666164741) (lf 1450033) (lf 47834259308566) (lf 3219847)) (node (lf 10182981059645083369476) (lf 1531963) (lf 140202699612375) (lf 3211615)) (node (lf 14966546575) (lf 13758931077) (lf 876643) (lf 15436374118)) (node (lf 468396903785332744) (lf 6375989319) (lf 136904768684216) (lf 138552827412566))) (node (node (lf 9731940485) (lf 97318457409680) (lf 136354006220952) (lf 3227927)) (node (lf 117110136283269) (lf 4094074925) (lf 1859683) (lf 3187075)) (node (lf 10805780625) (lf 1035945575865442498) (lf 1957999) (lf 11275075624)) (node (lf 8560118005452542083208) (lf 6510223439) (lf 68727732019261) (lf 16913358972))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x116a2f6c5610bd9 0x133c22d480b86d6 0x130c310480d86e2 0x204606b8114901f) (w 0x3e40d5830f056d 0x205614682c09027 0x205e07c81a5056d 0x117240cc5e30c61)) (q (w 0x3bc0d9481b8836 0x8c40a7481d81da 0x16d421b481f845e 0x16d431848218c0a) (w 0x209606b82a49047 0x1a413c36b08c1 0x27a414c05900be 0x1724298482b84b6))) (q (q (w 0x20be2c0862e905b 0x462418c1a70569 0x16f422e483380ce 0x20de2e1844a906b) (w 0x10e241cc5ef0c35 0x3cc00d483b8836 0x1be434c483d81c6 0x20fe32888388d33)) (q (w 0x21063ce879f0f42 0x187a421c7010d99 0xb643c348458bde 0x19442ec484785aa) (w 0x212e29d85ae9093 0xb02426c32b0589 0x16d4316484f8656 0x1e72429c45b10a3)))) (q (q (q (w 0x211e423877505b6 0x213a42ac5ef0c39 0x5ec0964857851a 0x216e33e810690b3) (w 0x59242ec17b02c5 0x15ac310485f82f6 0x1a0a431c4a110c3 0x1b8c36946698cd2)) (q (w 0x1a0e105839f0d4e 0xac2432c1c70585 0x3ac00d48678522 0xf8c1f3885290d3) (w 0xf9e0cf82b687c7 0x187a435c3190581 0x1aa2436c4a105ee 0xb12354c20b0cda))) (q (q (w 0xa54160486f838e 0x21ce189861e90e3 0xcf243ac5f30431 0x13a423548778632) (w 0x21ee0bd812690f3 0x1e4233fc6fd0cfd 0x112a43ec0ef01e2 0xb3c3ba487f8986)) (q (w 0x8a410c48818596 0x1dac3dd801a9107 0x221616787828f77 0xac2443c41b0875) (w 0x70416248898626 0xc8e19182189117 0x176a446c5cb089d 0x172c236488f8ca2))))) (q (q (q (q (w 0x224e2b586229123 0xb0a44ac5e90c61 0x17c424f48978b96 0x226e25e83b29133) (w 0x82a44ec5bd0875 0x160431946a78d4e 0x10bc09c849e913f 0x2286411845c885f)) (q (w 0x228e0c781910585 0x143a444c28d1111 0x21a2452c037006a 0xf2c285486981fe) (w 0x9cc19e48a787a2 0x22ae2b5850c9153 0x1822456c07f0151 0x178c30448af8942))) (q (q (w 0xf0c1e3850a9163 0xb3439448b38826 0xd6c22448b585a6 0x22e618088b0916f) (w 0x13b245dc0ed025d 0x5ac0b183f30932 0x1734307844a917b 0x23062fc85cc917f)) (q (w 0x230e212849708d5 0x116a462c3010c11 0x6540ee48c789a2 0x232e25084f69193) (w 0x13ea466c3530719 0xaec32648cf82ee 0x234e2f7864691a3 0x1c1246ac16f09f5)))) (q (q (q (w 0x1bf433048d780d2 0x236e00386a311b3 0x23762b583530a15 0x1b2c32d86bb06b1) (w 0x8cc2be48df873e 0x80a470c50b0a1e 0x238e2be822d0466 0x16c2472c3110431)) (q (w 0x23a628588e78ad6 0x2392475c4a1089d 0x14a447448e58616 0x233439382730a56) (w 0x102c0e487270a96 0x236436748e986ca 0x181a46cc39f000e 0x12b427b48ed8ad6))) (q (q (w 0x197432f885a91df 0xbcc2fd465f800e 0x23ce2e2864e91e3 0x238247ac3010c0d) (w 0x1bf436748f786c2 0x23ee14682b291f3 0x143247ec41b118d 0x4d424f48ff845a)) (q (w 0x4d425e849e9203 0x24162ba850c9207 0x241e14b85f30b99 0x242618683150431) (w 0xf5244dc4c51135 0x86400d857b006e 0x4d409980c10766 0x226c484815702aa)))))) (q (q (q (q (q (w 0x6c2f8842e9217 0x242c043807f0766 0x69c286490d9136 0x244601a823a921f) (w 0x17cc06082190036 0x29c310815702aa 0x243420983c70792 0x63c129809f1212)) (q (w 0x19b433540a79136 0x19b614880c88cd7 0x862455c8ab0c09 0xacc1588321045e) (w 0x244e146890d902a 0x173248ac0e70035 0x10ac2fc89178526 0x6c07388668bf3))) (q (q (w 0xa4c10c4817902e 0x24662f1860490cf 0x143a48dc40b09ed 0x17c42e6491d832a) (w 0xecc2bd8218923f 0x188c30f85f10be6 0x1762490c89b1212 0xd4c287492388fa)) (q (w 0x249e2ba83b2924b 0xa9a494c8b50bb5 0x102c27d492b832a 0x24be139833e925b) (w 0x13e2498c5e10c11 0xd341c0493382ea 0x24de20584fc926b 0x24e632684670bb1)))) (q (q (q (w 0xcea49dc4730bb1 0x24fe180893d82ea 0x24e62ed82bb1271 0x23424a0c3010675) (w 0x24e42ed838107e6 0x14a42968053069a 0x24e61f9838091a3 0xcfa4a1c5f70431)) (q (w 0x251e0ba89458602 0x152c4a4c27303c1 0x1df44a6c06b1297 0x6d44a8c1c9129f) (w 0x2556205839292a7 0x256603589578a96 0x15bc303495b86ca 0x257e0be870e92bb))) (q (q (w 0x116c20c88f10b99 0xeac1d683f302da 0x17f41b2834d0702 0xaec15c838107ee) (w 0x14ac029834d09a2 0x152c0f048f192a6 0x25864a6878a92a7 0x23c60e481b511e2)) (q (w 0x252a4b1c17d02cd 0x1dec4b2c06b036a 0x24ec4b4c1c912cf 0x2344474852911e2) (w 0x25ae20884fa91e3 0x23c647885290bb5 0x25b63318661000d 0xaa42db81951155))))) (q (q (q (q (w 0x14a42558301054a 0x22ae47480d70a56 0x16f421c496f91e2 0x5d408d4971854e) (w 0xe9410785fa92e7 0xd8c2e6879b0366 0x142c01c82b9059a 0x178c302856b0a1a)) (q (w 0x1e824bac5fd031e 0x12ac2198975059a 0x25de099816692eb 0x176423e846512e9) (w 0x25bc219852b069a 0x14a446888f10392 0x2302478c5290bb6 0xefc30248c18856))) (q (q (w 0x245601a891492df 0x63c0e788670581 0x25e614682ae92eb 0x17324bdc40d0e19) (w 0x8644ba829305de 0x8624bec1cf031e 0xc64317497f838a 0x236e46d820a9303)) (q (w 0x25e24c1c06b0725 0xb3447d4985835a 0x26260ba8936930f 0x25c24c5c40d09f9) (w 0x654492498d81ae 0x249606b898d087a 0x35c4c6c5b70549 0x1dd44c7c8c50602)))) (q (q (q (w 0x264e255898e9323 0x23a44cac4ab1311 0x2666205838c932f 0xe42351c6a30415) (w 0x1b3c1cf499b80d6 0xc3c1848218933b 0x26862da8608933f 0x17cc48b49a3886e)) (q (w 0x171415a49a58432 0x138c48049a790e6 0x10b448349a98bea 0x6a40d1801b0432) (w 0xaac11781b2920f 0xe41b183cb0c46 0x79c219818f0a16 0x17c415c85cc83cf))) (q (q (w 0x79c2b185750766 0x176423285db069a 0x79e1bb852b0a52 0x24b24d5c0d70235) (w 0x5d423589ad8992 0x26be0f385d511d2 0x10b400d80390a15 0x14c0c7834d135e)) (q (w 0x249a4d7c52b0a52 0x158c30685cd0856 0x14ac1a682b9135e 0x1f20f3c1e706ee) (w 0x10544854927805a 0x8a43c2834d0152 0x9dc19e490b8462 0xc640be870b135f))))))) (q (q (q (q (q (q (w 0xd3400d82950582 0x26c4053890a9363 0x1e140e7897d035e 0x6d40c78175129a) (w 0x177c232892708ce 0x14ac474837703ce 0x29e1a680530a52 0x142a0f3c22f0561)) (q (w 0x241c1d3856306c6 0x14a4029818f069a 0x6a40e284330a56 0x35c15340a7814e) (w 0x242e306850c920f 0x24141d949278b9a 0x57e0af80a89363 0x55a4d9c17509f5))) (q (q (w 0xb344bc49b580fe 0x26e62bb8620936f 0x242c1a687851136 0x24842ef846512fa) (w 0x73c484834d06ee 0x63c3c285290a56 0x26c244dc1b5129a 0x249c3c2834d0856)) (q (w 0x73c44d89210572 0x14ac1bb818f069a 0x6d44a687850a52 0x29e0e480a711d2) (w 0x226e03580670e15 0x1432485c2cd1029 0xd4c21d49218aee 0x26c62db8630924f)))) (q (q (q (w 0x1a4ddc4a9086d 0x205a32cc65b0cb2 0x25643c4465b85ae 0xd944cb80a70392) (w 0x245415840a791d2 0xa34166899f136e 0x1984414811a902f 0x19861cf86cf0cc6)) (q (w 0x23a40e489650f11 0x12ac06b883a8cc7 0xa34166884e8d9f 0x24562b489429053) (w 0x1dd24a1c4ab09f1 0x7244148997929a 0x73c40b49bd836a 0x26f440187a1102f))) (q (q (w 0x231c029818f069a 0x241a4dec41b06ca 0x193a4dfc1850312 0x26f24e0c5f509c6) (w 0xd3440b49bd8d9e 0x1e4c3ed8053031e 0x29c33189bd1156 0x63c40b48ab91d2)) (q (w 0x14ac2948924902f 0x26f60e48960924b 0xa2422d84cf0cc1 0x10ec1a9891d120e) (w 0x1dc43e081c90f16 0x194429585291002 0x106c49284a30952 0x231c1b280d702ea))))) (q (q (q (q (w 0x6d44a883650836 0x6d40e489968cc3 0x25841b288c6923b 0x63c1a683130cb6) (w 0x198448e8053036a 0x23a405388ab0ca2 0x1f6c40b465b8836 0xd34330891d0cb6)) (q (w 0x23a405388ab00a6 0x19862f786488cb7 0x10cc053865b1245 0x34c08d40a78a52) (w 0x22ae268892c8cb7 0x2584474891d82ea 0xaec33088e9036a 0x72429685290bb6))) (q (q (w 0x2496239894e9247 0x6d449181c912ce 0x14a42ec80a711d2 0x23a405389689247) (w 0x2586250844a92a3 0x6d44a749678196 0x25a6212846a929f 0x72449281c9129e)) (q (w 0x24960da84c909a2 0x245a4a7c1751259 0x253a4e1c2190c1a 0x26f44748951124a) (w 0x248c32888e9036a 0x10a40d8801a9247 0xd8428749258b9a 0x271e09f816c938b)))) (q (q (q (w 0xeb410c82ed1249 0xac411784730702 0xb3414689870bbe 0x63c1a68869039e) (w 0x21a6295852900a6 0xd3402987cd102d 0x2512053c869014e 0xcac327481784e6)) (q (w 0x23b2492c4c910d3 0x14c49a48ed8602 0x272e09881529393 0xcfa4e6c3190675) (w 0x21405749cf84ee 0xa942db860893a3 0x7960f2850c93a7 0x113a4eac2850581))) (q (q (w 0xd8422849d786c2 0x198e491866293b3 0xecc27c84a1116d 0x173426485691186) (w 0x10942ef82b908d6 0x14a41a6837708e6 0x23a40ba89510a56 0x18dc24b84ec9187)) (q (w 0x3040b6463787e6 0xd3422580370036 0x22ba4edc053031e 0x276c22448af8602) (w 0x22be2ef82bb115e 0xb0410786390bf5 0x17142e1856912fa 0x14ac45785d50c73)))))) (q (q (q (q (q (w 0xeac31b85e10b86 0x198c46189c907ee 0x18de294892312a2 0x177c2e6843f11c1) (w 0x194c32782bb057a 0x22be065844e8cc7 0x14ac29486370cc5 0xeb44a889230a5a)) (q (w 0x1e2a31bc3f30742 0x1732331c77d09a2 0x13e24a8c429052a 0x4c4064497d89a2) (w 0x10a414a80e91393 0x6d431b899693b7 0x193a053c0a711d2 0x7240534637864a))) (q (q (w 0xb444a68788814f 0x6d405388f10bb6 0x29e49188e90a52 0x23a61a6893b0701) (w 0x29c1a688c30701 0xb4c2ef40a780a6 0x14a4478c4791187 0x21c2094923814e)) (q (w 0x6044cbc0a90162 0x277e16980a693bb 0x194420d88c70f41 0xd943c8879f0f26) (w 0x277c2ef84771246 0x2052491c0a70a52 0xac4117821905d2 0x20f414681cf130e)))) (q (q (q (w 0x11dc1c083ad1246 0xd340c789df0bbe 0x24a4053852900a6 0x20f6053810b0a52) (w 0x14a4491c4770bbd 0xe32494c0a705a6 0xd4c47049df8a96 0x14a4295836513be)) (q (w 0x2aa4efc1c90f12 0x102c4ef49e180ea 0x14c1a683810742 0x10c44e149df9252) (w 0xe4005850d1242 0x10c42e649c386c6 0x6cc149800b13c7 0x143c30685770432))) (q (q (w 0x63c4ef89c30a16 0xeac1d081cf0532 0x24a4029834d0702 0x14a441e81c90a56) (w 0x29c16985290bb6 0x24a623c85de907b 0x20f41d689230701 0x14c1a682d31252)) (q (w 0x4a241ec0a70a52 0xaf44f1492382f6 0x5ec42f88bd0262 0xaf61fb8639069a) (w 0xaf231cc17b02d5 0x11dc1c083ab07e6 0xd3416989290bbe 0x29c295852900a6))))) (q (q (q (q (w 0x24a215ec83d0bfa 0xbc42e6483d85b6 0xc1430342f185e6 0x15c09242f38ade) (w 0xe7c42186de9387 0x278226ec4dd1087 0xbac18b49df80fe 0x278e0a8822b13c3)) (q (w 0x27a31bc5f70c6d 0x12ac49b49e584a6 0x27a6138833e93cf 0x213a4f5c4ab09f9) (w 0xb4c296832b11e6 0xd3449c82bd014e 0x11dc46142bd80a6 0x29c29482bd1273))) (q (q (w 0x27b60bb84fc857b 0x182a4f7c1b10565 0xb4c2ed49f18ad6 0xaf4053852913e7) (w 0xaf623c85d8814f 0xaa24fac2cd0bb5 0x26f439f49f7832a 0x14a40da89f311a2)) (q (w 0x254e035895291a3 0x26f628783cd0a19 0x11424fcc0a70fd9 0x1ac0f049fb86a6) (w 0x1c5c20785b093fb 0x14342b5822d015a 0xbc01982190072 0xfdc470863706c6)))) (q (q (q (w 0x152c1d083f307d6 0x24a42ef84770702 0xd340c782d3039e 0x14b4295852900a6) (w 0x29c13986510fce 0x1cca1c0c8d113f2 0x6d41c0852b929a 0x7243bf4381814e)) (q (w 0xb021c0c0a70702 0x11cc2ef463785a6 0x25362dc851a91a3 0x103c1c949f988be) (w 0x28062c0862c93ff 0x153c501c5030a65 0x281e0428156940b 0x11b2504c5930431))) (q (q (w 0x153c2ed4a0b885a 0x283e1a98510941b 0x166a508c0530585 0x8c40ab4a1387ea) (w 0x162c2c68682942b 0x28662dc851e942f 0x75250dc5030a61 0x172c44b82c104a2)) (q (w 0x287e0da851c943b 0x1482510c04b0259 0x16cc28d4a238afe 0x289e2f1862c944b) (w 0x14da514c5070899 0xac0944a2b86ca 0x12842284a2d825a 0x28c62a785de945f)))))))) (q (q (q (q (q (q (q (w 0x28ce034840f0729 0xafa51ac3650a65 0x4cc17a4a37839e 0x28ee09981529473) (w 0x1ffa51ec56b0a21 0x16043e44a3f8c3a 0x220e12688829483 0x5aa521c04d0a65)) (q (w 0x3dc2264a458992 0x29262c08a26948f 0xe52525c5030a6d 0x17241594a4d86a6) (w 0x19ae3358006949f 0xe52528c22d0a21 0x74c1614a5380d2 0x295e1b5845e94ab))) (q (q (w 0x5aa52cc36b0a41 0xca41914a5b812a 0x297612a82be8647 0xa3440a82510585) (w 0x103c2c085ae94bf 0x79e0f382b294c3 0x6d4531c3190589 0x299e2c085a894cb)) (q (w 0xafa534c57f0c9d 0x94c0b54a6b8632 0x2052536c327058a 0x8a413e4a6f8646) (w 0x244e52f891294e3 0x1132539c5030a5d 0x178c3174a75805e 0xe7c47c86bc94ef)))) (q (q (q (w 0x29e62e0851091f3 0x245410c83250c95 0x20ae1fd882a94f7 0x17ea4f2c04f13c9) (w 0x15942cc45fb8ad2 0xdfe1a6837e8b33 0x10c21c1c34d0705 0xd2c1b14431869e)) (q (w 0x7560c781d486c7 0x166a1c2c34d0709 0x158c2be459b8aca 0x6ce0c681b28afb) (w 0x220a53ec2cb10ad 0x15945094883831a 0x15ce2ad85729427 0x6fa0dec1870379))) (q (q (w 0x62414541bf830e 0x20760c6881c8517 0xdd21acc34306b1 0x15742c74375868a) (w 0x14062af85008b1f 0x6720cdc1850335 0x6044ef419d830a 0x238e2b188e293bf)) (q (w 0x285a1f1c4d707c5 0x14f45304a178aba 0x199e333800694c3 0x1a32ec65d000d) (w 0x1a7c10540078cca 0x1a7e350820a8ccb 0xa2a105c6a50415 0x1ab414546a18d56))))) (q (q (q (q (w 0xa2e357828a8d4b 0xe7a355c6cb073d 0x1b441cf46ad8d9a 0x1b2e369839e8d5f) (w 0x14021cfc6d5073d 0x1bbc28046cd8dd6 0x1b4e37485008da3 0x140236ac6ed0a01)) (q (w 0x1c0c2f645018dce 0x199637f86648bdb 0x1402355c6ff0d55 0x1c0434545018dfe) (w 0x1b9e38086f08d17 0x1a7a32ec7010cb9 0x1c04356469f8e02 0x1b4e38086d28d5b))) (q (q (w 0x1a3233ac6fd0ce9 0x1bf434b468d8dfa 0x1af637e86bc8d2f 0x1a82362c6fd0d89) (w 0x1bf436646a18dfa 0x1a3e37c868e8d9b 0x82a003c6f9000d 0x1be4357420b8df2)) (q (w 0x19e637186788d5f 0x1b1a35fc6e30d7d 0x1b8c36d46c78dc6 0x1b8637186e08db7) (w 0x1b2a333c6e30ccd 0x1ae435b46cb8dc6 0x1a4e35c86928d6f 0x19c234ec6b90d39)))) (q (q (q (w 0x1ae433d46718d72 0x1a1e35c86868cf7 0x6a35cc7b70035 0xd3c00d43a98752) (w 0xd2e1a5801a869f 0x6a371c74b0035 0xd0400d46e98f6a 0xd361a6801a8683)) (q (w 0x6a1a8c3510035 0xebc00d43a38746 0x1bae3bc801a875f 0x6a376c7a50035) (w 0x1f0c00d46ef8f7e 0x1be63d4801a8de3 0x6a37ec7b10035 0x1eb400d46ff8e5a))) (q (q (w 0x1c0e3c7801a8e03 0xeca00dc7110035 0x1d3c1d940198032 0x3e00783b28e23) (w 0x1c4200ac0150765 0x1d9c35c43b38ece 0x1b8e0c186e28d73 0xd02374c7650dd1)) (q (w 0x64c1a843418e9a 0x1b460c586d086a3 0x140236ac18b0da9 0x62c36945018316) (w 0x1b360c586cc8da7 0x1bb2375c7430dd5 0x1dbc37746ed8ea6 0x1bc63b986f08ddf)))))) (q (q (q (q (q (w 0x1bf237cc7570df1 0x1c9437f46fd8ebe 0x1c063ad87008dff 0x6a381c7470e05) (w 0x25d4162401b8e12 0x1c462a58a328e13 0x236a396c5bb054d 0x6643a5c289050e)) (q (w 0x1eea3a7c2a9054a 0x1fec00780150032 0x1de60e485328ecf 0x9fa3c7c2370c3d) (w 0xa4415947a5849a 0xc8c16047a9834e 0x1ec61b587968f5b 0x1184211836d12d9))) (q (q (w 0x16043cb47b588ba 0x1efe0d282b28f6f 0x113a3e1c1c90a61 0x95c054497586a6) (w 0xd41574a33849a 0x107c20e88d894ff 0x2a06205839491b3 0x21d244ec89d0549)) (q (w 0x21d6311861f045a 0x2a0e0dc81bb11b5 0x772542c5ef0c95 0x2252543c195036a) (w 0x10241cf4895899a 0x170c23644038806 0x13f443185b09513 0x2a2e1478a3890c7)))) (q (q (q (w 0x2a362ad855d0b51 0x2a3e0c3818503b9 0x17c4270842b1205 0xa4421680c89207) (w 0x1a02548c0e70262 0x15ca549c109000e 0x10ea379c6cb0de6 0x128c21b4a958196)) (q (w 0x128c26684f8952f 0x2a6e2748a849533 0xad254ec4df0ecd 0x93c5384a9f832a) (w 0xc1c10586b09543 0x1ac60038676860f 0x130c551c0fd0895 0x2a9e1e8861e954b))) (q (q (w 0x2aa627384e10ecd 0x1a0a555c07f0165 0x13dc2c385eb0952 0x2ab644a86330c62) (w 0x200c00780150de1 0x2ac62b585a6955f 0x2a2559c5810a35 0x2ade0478ab5810a)) (q (w 0x169a55cc40909f9 0x169a55dc55b0aba 0x1ac08c4abd87ca 0x2b062c085a6957f) (w 0x156c2b086070ff9 0x2b16065844a9587 0x1822563c5610c09 0x90c3174ac98bce))))) (q (q (q (q (w 0xd0c21b4acb8482 0x90c3194acd868e 0xa3415a4acf8482 0x2b4e0ca81de95a3) (w 0x2b1a56ac32b1509 0x6140ef4ac78ab6 0x87c3054ad7830e 0x2b6e17d8ac895b3)) (q (w 0x147a358c6b101bd 0x35408d4add808e 0xf9428d4adf80be 0x2b760228adc95c3) (w 0x2022571c4e90c95 0x15743164ae589d2 0x17ac3184ae78ac2 0x10942274ae98636))) (q (q (w 0x13ec1ee862c95d7 0xc6c19d4aed89a6 0x1ac605b86b095df 0x46a578c0390695) (w 0x10341ca4af380d6 0x2bde0e782c695eb 0x192a56cc22115b1 0x3fc3774af98cae)) (q (w 0x2bf60e982c695f7 0x2bfe21280fd089d 0x2bc2580c3190c61 0x13242374af1831a) (w 0x17ac3174b0386ca 0x2c1e0da82c6960b 0x20861db83bb1041 0x182246dc30311b5)))) (q (q (q (w 0xbec5774b098bca 0x98413486a695df 0x3f41898ad09617 0x2c3e18e833c961b) (w 0x6400780150df1 0x1ad418f4b118fb6 0x2c4e21284708d6b 0x86258ac41d086d)) (q (w 0x12f43b34b178642 0x17cc3104b19898a 0x2c762bf862c9637 0x208a58fc36508dd) (w 0x1fc0574b218632 0x2c961a983909647 0x1b2a0dbc1b703c1 0x2672593c4d3099a))) (q (q (w 0x2a5a594c4d3099a 0x645574a97883a 0x13a43e94aaf9006 0x1094239844a9657) (w 0x2cbe3288854965b 0x104a598c0cb1111 0x6341574b3387d6 0x17141594b358322)) (q (w 0x2ce61b28470966f 0xcfa59dc37d08d9 0x139c2344b3d8606 0x2d064518a1c967f) (w 0x55a53fca7f0561 0x9642cc4b43898a 0x2d1e54288d3168b 0xd3a553caa7165d))))))) (q (q (q (q (q (q (w 0x21c0ab4b49885a 0x2d3604a80ae9697 0x2a2486c0fd1219 0xfbc2cd4b4f811e) (w 0x2bd60338af496a3 0xffc1c683df09f5 0x2d5607e82b496a7 0x193a570c36915c1)) (q (w 0x15c0fe4b5789d2 0xf741ec851a96b3 0xd141a1838c96b7 0x2d7e136833e96bb) (w 0x14c25b0c1c1057d 0x2d8e312852f0702 0x19225b2c4770bb9 0x1341c14b678b32))) (q (q (w 0x290e0258a4296d3 0x2dae161804b0255 0x14c12a852d03a9 0x2dbe44b846c96db) (w 0x2dc623583f30705 0x2dd62168b7388da 0x2dde037817f0259 0x2de62c183690a35)) (q (w 0x1e024f8c2f713e1 0x20ac3274b7b8a82 0x16242f5868296fb 0x116c319863107c2) (w 0x2e06213844e96ff 0x202a5bec5c516f9 0xb140da8b839432 0xdac2a088190632)))) (q (q (q (w 0x2e1e284844e970b 0xac42e285cb0c42 0x29ce2bf8a729713 0x2e2e29780a70a61) (w 0x23f25c6c3270c6d 0x106c4054b8f86d6 0x3b403a81249723 0x153c281850a9727)) (q (w 0x29725cbc56b172b 0x3fc4f74a5d84b2 0x2e6e212846c9733 0x28125cec0e70dd5) (w 0x140c5c54b9f83a6 0x35c21c4ba18a9e 0x2e962c3862c9747 0x1ed408181050cd5))) (q (q (w 0xfa23dac99d073e 0xf8e2c3836707c6 0x26da1f4c36b0725 0x92c0ea49b7835a) (w 0x27fe03389fe974f 0x2a25d4c30f1309 0x3e45ce4bab8456 0x129426584f8973b)) (q (w 0x2ebe2568936975b 0x2ec61818ad9067d 0x2ece242848b0871 0x2ed62bf831914ed) (w 0xd0c1a380d70875 0x2ee628185cc976f 0x112a5ddc5e30b7d 0x22ea5dec449006e))))) (q (q (q (q (w 0x12ac56648bb80f2 0x2f062bf8ba0977f 0x2f0e326825b02d5 0xd0c1a285471331) (w 0x2f1e04e816a978b 0x2f261a38345118d 0x2f2e212847510f1 0x2f361a3834508bd)) (q (w 0xd145e7c54d0721 0x2f4e02b8bd18686 0x8cc0d94bd58eee 0x2f4e5e9812697af) (w 0x18825ecc68d0335 0xfcc2364bdb8aea 0x11cc2354bdd88d6 0x2f860b7815697bf))) (q (q (w 0x2f8e0bf807b0249 0x11325f2c6511509 0xea5f3c44b0796 0x9c419e4be98362) (w 0x2fb62a785d897d7 0x2fbe1a183451331 0x146a5f8c37908dd 0x10945ef4bf38a7a)) (q (w 0x2fd655987c097bf 0x6ca5fbc3630a1d 0x2d143254bf98af2 0x32c1524b458c8e) (w 0x2ff6078812697f7 0x21fa5ffc37908e1 0x109423a8c0181e2 0xd1c54a81269807)))) (q (q (q (w 0x5ec5fe4a958686 0x301e04d816a980b 0x1dda604c5c308d5 0x160453b4c0b97a2) (w 0x303e214834e981b 0x15f2608c4290895 0x140c2874c138472 0xd0c1a28390982b)) (q (w 0xfb41f7864c982f 0x2576181895c9833 0x306e13b840f0b5d 0x11aa60ec2370af9) (w 0x154c2ef4c1f8856 0x308e2aa85d89843 0x16041a4834517e5 0x309616d8b6497e7))) (q (q (w 0x15fc613c2730b5d 0x30ae18082a29853 0x18ca616c3471015 0x132427d4c2f8992) (w 0x1cc03c83409863 0x30d625584369867 0x30de21584e108d5 0x78261cc319058d)) (q (w 0x6043874c3b836a 0xd0c1a2838d081a 0xb141498882987b 0xb3c0ff82010586) (w 0x15343d787770392 0x2a5261fc7b30a82 0x3c42264a95987a 0x1e8a621c4251883)))))) (q (q (q (q (q (w 0x1ee461f8c43152a 0xd0254ac7ab1186 0xa54025850f005a 0x310e16082c50b92) (w 0xb0a605c2cf1815 0x7246198c45852a 0x15042a687af0eee 0x2a5402b8c171867)) (q (w 0x15c60588c30f72 0x2a5646187b9152a 0x171c2878bd70a15 0x1ee41678bd49817) (w 0x32c43d4bd585a6 0x311e1a183470876 0x2f546238c410f45 0x302c07a887a9893))) (q (q (w 0x2f5462387a31892 0x24aa5eac2cb059e 0x1724095850f0196 0xcac4278c43050a) (w 0xd1c1a288c70f82 0x2f5654a87a717aa 0x116c2688a7d0f81 0xd1c1a28bd50f1a)) (q (w 0x2a563d58a950f4e 0x30b25eac1c903fd 0x19443d587c109a2 0x172c5b58a1c985b) (w 0x3c43a6844d1887 0x1ef45df87aa988f 0x22a2616c5dd185a 0x4b4162816f0632)))) (q (q (q (w 0xfcc1c1804d00a6 0x22a63bb846d08d6 0xb04237863f17e9 0x22a450e85cb1422) (w 0x311c3d18c2d0f4e 0x155451885dd0f5e 0x14e41a4874d068a 0x2f143d548a9952a)) (q (w 0x22a45fac7b9152b 0x30b647386209153 0x172c623c32b058d 0x1c3c0bf8bfc9893) (w 0x1ddc5e8805700d2 0x22a416987b9059e 0x312e0bb833e97fb 0x10ec065817b17a5))) (q (q (w 0xd0c1a38bfd0f46 0xb4c3dc82cf0eee 0xc8c38448a99152 0x143a5e9c7b30e9a) (w 0x153c5ca8bd30466 0x140c54a87b905a6 0x1eac5e487a697a7 0x2f4c3e088a908ee)) (q (w 0x22a45e287b89153 0x2f2606581249153 0x1eaa5e9cc33187d 0xd1455948a99152) (w 0x2fbc3d54ab38692 0x1eac29e8bee97fb 0x1772454c8a90f5e 0x11e42ee4bef8ca2))))) (q (q (q (q (w 0x30fe0e482c29867 0x2dba626c0f70565 0x2fd25b7c04b009a 0x3c40944c4f85a6) (w 0x2fd4628c47902f6 0x97c19c4bf5989e 0x2f4e29c8bd298a7 0x1dda62ac31915f9)) (q (w 0xbc01c854b17aa 0x96410c4c578a72 0x68c16182c50526 0x31663d9874d0392) (w 0x143462c854b0eed 0x140c62b8363079a 0x1eac29e87af1742 0x2fd44548bfd0a72))) (q (q (w 0x32c61e81249153 0xd1c60b80570876 0x2f4c5fa87a30686 0x22a63d588a90f72) (w 0x6ca5e9c697037d 0x15345fe4bf58462 0x22a662788a897fb 0x14c460bca130a65)) (q (w 0xb240d388fa987b 0x23ce4798c46989f 0x5400780190dd9 0xc945454c578f9a) (w 0x11ac1be8b489517 0x3b43764b4988de 0x93c2cd4c5981c2 0x317620d845e98b7)))) (q (q (q (w 0x317e1e08485073d 0x6f2630c0390365 0x318e28d851f048e 0xe32632c5030ef1) (w 0x15b42038605077a 0xe4c08884fa98cf 0xb3407e82b28223 0x14f45bc4c69851a)) (q (w 0x8644848b1a96f3 0x34406c866a9637 0xcb43288ae298d7 0x12ac4d14ae38bde) (w 0x5400c86fe98db 0x19b2637c739001e 0x1982638c42901d6 0xba410c4c738646))) (q (q (w 0x187c30d823718eb 0x1d2e3a582a498ef 0x4a263cc3050c11 0xa432f4c7b88f6) (w 0x10d415282a90512 0x68413d81fc8cbf 0x15e42884c7d80ee 0x31962a88c6498ff)) (q (w 0x1662640c2250c15 0xa8a641c25b07f6 0xc5a640c3051902 0x147a642c20d042a) (w 0x6246154c8786d6 0x76c3a04c89830a 0x323664487449917 0x216a647c2d31245))))))))) (q (q (q (q (q (q (q (q (w 0x152c56b4c918d5a 0x1c1c02b8be30e82 0x13ec0b78177024a 0x11dc3aa840b09a2) (w 0x1d02649c0cb0baa 0x9dc139870700f6 0x325e0658c8e992b 0xb6c6454c939926)) (q (w 0x1b8a64cc185030e 0x322c03980790f52 0x325464c8c890e8a 0x32c0c2818700ae) (w 0x324c3b886510eda 0x1d440b789e69913 0x279e2ea8479024a 0x279c09582d91919))) (q (q (w 0x1dc4328876d1912 0x4ae3ac80cb1926 0x2c5a4f3c17b025d 0x1ac56b4b17835a) (w 0x32260ba8abe95af 0x297c3b18183133d 0x60c58b4c8b859a 0xa3464582af0ec6)) (q (w 0xabe48582cd14be 0x2c5e0c58187190d 0x61c643c5810a39 0x11e45234c8b8316) (w 0x60c0778912948f 0x1d72649c2cb0ec6 0x2b5c3a08551190e 0x1c8c29c818b030e)))) (q (q (q (w 0x3fc3df4c879926 0x325656b87228f7f 0x14e416482cb0e82 0x2a3e1398a8e9933) (w 0x326464388570ee1 0x32662bf8c72990f 0xc8410c822b14fd 0x1b8c0d2802b0406)) (q (w 0x297c40a81c701ce 0xa343b181830586 0x321e62782c9190e 0x1d0250dc1cf1435) (w 0xabc3b48c870a9a 0x326e58b875c855f 0x3252428c85108b9 0xabc64387411926))) (q (q (w 0x321e2a48a8e855f 0x1b8a649c5cb0565 0x325600780150032 0x176a64ec1b106c5) (w 0x6b44904c9f8aaa 0x328e17b86209943 0x16c419f84a10ad6 0x10440bb8ca589fa)) (q (w 0xefc1c64ca784ee 0x2d9616c8b649953 0xd8a655c5550bbd 0x170c2384cad879a) (w 0x2a3c3a04caf8c9e 0x32c62648a00951f 0x326e29c854f1935 0x32ce2f184d10c59))))) (q (q (q (q (w 0x20ea65ac17b0249 0xe1c27b4cb78956 0x32ee1fa89349973 0x1cc0924cbd8a62) (w 0x1e414a86e2997f 0x72465f81250586 0xe1665f8453070a 0x2c5a371cc650eb9)) (q (w 0x15340ef4b178a82 0x32361578c8c9983 0x1de2661c57f0b4d 0x2c5c3ae4cc5997a) (w 0x332616885de998f 0x332e15789bf0e89 0x1b8a666c9bf0e45 0x1da41c2cb17070a))) (q (q (w 0x2c5e02b8cc08dc7 0x1d040928185030e 0x49a371c7690dc6 0x1c8c219845308f6) (w 0x332c0c28187162e 0x2ae258bc7410ed2 0xb3c58b4ab98952 0x1b8e66587230dc6)) (q (w 0x1d140c28189054d 0x1b8c0658b17855e 0x1b8e665872302f6 0x3332667c2d1193d) (w 0x1d1437185db05a6 0x33363718c9b055e 0x26fc153812b0e45 0xabc3a281850312)))) (q (q (q (w 0x334623e8cc88257 0x1b8e371812b1999 0x2562666c4c30c3d 0x152c56b4cd386d6) (w 0x1c8c168874115af 0x1b8c3a885db057a 0x19444558770857b 0x5d4646876d057a)) (q (w 0x23c439142bd8eb2 0x326c3718751057a 0x326e17b82a2857b 0x1c8a666c5ef1999) (w 0x2c5c065838502f6 0x1c8c16782bd0ed2 0x33562f485be870b 0x335e0c581890842))) (q (q (w 0x1d0266cc3b9096d 0xaf43b48385190e 0x24ce2688932870b 0x1d62645c53b1915) (w 0x231a66dc3851266 0x1aac57683d90b6a 0x13ec66c83b90dae 0x1d242688cd702ea)) (q (w 0xe143718c8d0ec2 0x28e21c2c75919b6 0x164c10c87498526 0x140c0e485510a62) (w 0x1d863b181830646 0x335e26483fd09f5 0x1d042bb8761198d 0xa8c17b880f190e)))))) (q (q (q (q (q (w 0x6241c287710bde 0x1db43718751030a 0x1d1415e8769191a 0xd4c5ca42bd855e) (w 0x32343b643858876 0x1d542398cc88dc7 0x155456b8741057a 0x30023b0cad70e82)) (q (w 0xaf43aa8473084a 0x1d8637187610e46 0x1d4256bc4ab13a5 0x1d42095c7610256) (w 0x2a3a3b0c7611996 0x14e415e8755184a 0x2a3e3b087230256 0x1c8c23b812b0bb1))) (q (q (w 0xaf43aa8a8f0ec2 0x1d863b18c948257 0x2a3e0958c8b0ed1 0x1d02612c0cb054d) (w 0x4a402b82cf1982 0x2c5c0658187024e 0x5ec0958769030a 0x322e262861a962f)) (q (w 0x15ac2bb8c990b4d 0x32563b1818310aa 0x131464cc03906c5 0x188c286850b1983) (w 0x286c23289a4998f 0x15dc2d3857f0a5e 0x1d742818cc70ad6 0x60c64a8771151e)))) (q (q (q (w 0xbdc3ac840b0ec6 0x4ac3b485470546 0x2c5c23a81850312 0xabc3a282bd0eaa) (w 0x130c4df8750934b 0x326a58bc2af0e8a 0xabc3a281850312 0xddc2ca852e992b)) (q (w 0x15dc2ba82190ec2 0x2a3c3ae8c950c46 0x17bc2f985f10ee2 0x1d543b181830b82) (w 0x26943918b17057a 0x60c64a861e8307 0x60e4d28723162e 0x321c3b447638aa2))) (q (q (w 0x1d8e3b187410256 0xf4426f84e50ec1 0x15fc30f88550c8e 0x61c151851d05ee) (w 0x1d140c581850312 0x1d540c18539055e 0x2a3c3b885ef057a 0x60e3b687630eba)) (q (w 0x60a0c3c5e10c95 0x17ec2e64183991a 0x151c3b4418b826a 0x132459c475d8256) (w 0x5d41a984fb071a 0x32c37184c315d6 0x1d544df8751084a 0x6140c482a7057a))))) (q (q (q (q (w 0x1d6420582af0e8a 0xb3c09242bd8eba 0x6043aac07b0ea3 0x17bc3a08ca70e0e) (w 0xa9c0658655190e 0x1da40c281890a8e 0x1c8c15787450256 0x1b8c15e87590306)) (q (w 0x60e454872a8257 0x1b320c2c3490da9 0xd2436841898692 0xaf61a48500855f) (w 0x304a280c3490da5 0x2edc0c146cd87a6 0x1b4e2ad8c5e8da3 0x2dd236ac2cf197d))) (q (q (w 0x17bc55346e38022 0x1bce2ad86f28e0f 0xf8a391c17117d5 0x83414143e389ae) (w 0xe8420a42818502 0x19443834283882e 0x105e2578820882b 0xf8a383c4d11015)) (q (w 0x12a41cf43e38802 0x170c5c3472b8946 0x130c30f8623134e 0x2dea3a0c0fd0626) (w 0x1ac46b47458a9a 0x6ec02c81de8eb3 0x1d8616885da8ebb 0x45a3b1c0eb0f51)))) (q (q (q (w 0x40c22f476980d6 0x146a3b6c36b0846 0x10644ba477186d6 0x17323d4c45b071a) (w 0x11429048218bde 0x22a62dc843890ab 0x1e7c39e8a7d1011 0x25d6081845c91af)) (q (w 0x269603981c703fd 0x269e35686df09b5 0x11c24dfc7c11002 0x25bc21b4a8f8856) (w 0x9c46d496f895e 0x4ac21c84370c12 0x196433980da91b7 0x8740ce4aa78256))) (q (q (w 0x2dd62c9864e962f 0x282629b85651411 0x13da469c65111a5 0xd5c46c4b7b8956) (w 0x180c2b68439087a 0x122c27b4b878256 0x91c2d74487890e 0x884379448b847e)) (q (w 0x20c25dbc5a70b5e 0xc0c3044831851a 0x2d7e0b88b5e9827 0x54c12b823518e9) (w 0x8d60b3885f02a2 0x11ba12bc05308dd 0x13543164c5f809a 0x135c3414c758bd2))))))) (q (q (q (q (q (q (w 0x2092643c12b09aa 0x15dc30d4825850e 0x32562e3844e991b 0x326e27d83b909f1) (w 0x2ab250bc12b142d 0x4ac3a74aad8256 0x2a0e0958a828e9f 0x1a32cc12b0cb1)) (q (w 0x4ac32e40078256 0x236609588d88cbb 0x25b2335c12b0cd5 0x4ac333496d8256) (w 0x1a9e09586a68ccf 0x1a8a354c12b0d51 0x4ac33246a38256 0x1a7e095869e8ccb))) (q (q (w 0x2a4a105c12b0415 0x4ac3414a938256 0x2c2e0958b0a8d07 0x1ac2183c12b060d) (w 0x4ac5bf46b18256 0x1ed609587b496ff 0x1d2a32fc12b0cbd 0x4ac635474b8256)) (q (w 0x31ae1ff86828257 0x1f72663c5551991 0x1cc2665c73b08ea 0x332e665847308f2) (w 0x336603981c70401 0x336e3e284770e5d 0x337607080ed0f75 0x1b6266fc2cf0e79)))) (q (q (q (w 0x199c3534ce18d5e 0x173c6658cda99c7 0x339641682c299b7 0x140c0e485510a61) (w 0x17140e082c299cf 0x1a42674c6211636 0x33b60cd8ceb8cce 0x33be0c0807b0259)) (q (w 0x33c635186970379 0x13e2679c40b0b5d 0x18ca67ac4cb0946 0x1cc0964cf789a2) (w 0x1c0245dc8bb0f76 0x1f9c00c800f002a 0x33ee335839e99f3 0x33f626284bd18dd))) (q (q (w 0x33fe1ff83670719 0x186a680c42d08d5 0x8dc0ab4d038b8a 0x63c4bf4d058472) (w 0x341e62f812692ff 0x342635586d70965 0xa8c152802519d9 0x342e0d7851299db)) (q (w 0x161c31683db0b4d 0x343e1b3845a9a1b 0x197442d4d1189ae 0x82e10586b490b7) (w 0x14ca35ac2c912f1 0x2a9a689c1cb06fa 0x132c4ce4d15816e 0x7044334d17899e))))) (q (q (q (q (w 0xb4416282c110cf 0xb1443387ac9a33 0x3cc16589ee90cf 0x3476191864e9a37) (w 0x1efa68fc35519f5 0x6d451547bf8592 0x348e0e485369a43 0xe9c2858c990a19)) (q (w 0x14da64cc5670ac6 0x188c3ff4d25836a 0x349e2b184a10956 0x24d2694c4d11031) (w 0x14c2974d2b809a 0x31435c4d2d8a62 0x15a453f82b10b9a 0x3bc39c4d2f8ace))) (q (q (w 0x34ce0c4899c9a63 0x14da69ac37d08e1 0x6545074d37926a 0x159c2b181e3072a) (w 0x34ee06b81169a73 0x148269ec8d11931 0x15bc3414b1f963e 0x35061b5838c9a7f)) (q (w 0x142c69e83530fb6 0x350e2b385630aaa 0x159c2b484250b99 0x1ac5264d45851a) (w 0x35260358d389a8f 0x142a6a5c80f0ffd 0x844630c50d18c2 0x1f326a6c5670ac6)))) (q (q (q (w 0x108c2df4d4f81a2 0x354e0c485be9aa3 0x1ae26aac0ed0249 0x14431c4d5790e2) (w 0x356e02786389ab3 0x2fea6aec0ef0249 0x15a44924d5f8b7a 0x84413e4d618aca)) (q (w 0x193a6b2c2171ac7 0x158c487487790ee 0x15943e1490f8ace 0x3e41a647c38ace) (w 0x35a644b846a9acf 0x35946b5c56519cd 0x35be40c87fe9adb 0x348e2b385651a45))) (q (q (w 0x15a432a8c0d147d 0x35b43f885cf0ac6 0x16cc3b84d6d8c4a 0xb126b8c581105e) (w 0xc046a54d73859e 0x352e2b1856905ee 0x7bc1518285057d 0xce418c850d032a)) (q (w 0x35d612f85670ac6 0x35d66ba8d4b1931 0x1e6a5abcb571005 0x20426bacd75121e) (w 0xc0419c4d7782ea 0x35ee14682c29af3 0x35f617c82ff0d51 0xcf26bfc8231015)))))) (q (q (q (q (q (w 0x34f43ed4d8182ea 0x8446ba827c9a7b 0x19ac3644d75842e 0x360e18186828d93) (w 0x19225c1c36b1705 0x361619585650ad2 0xcf26c3c0e10d71 0x3845f14d8984be)) (q (w 0x58c31f885e9b17 0x23c05581250286 0x36360768be28287 0x104c6c581430d72) (w 0xe9c0b781750e72 0x26b43274143875a 0x362418c85650ad2 0x9f40fb81f50286))) (q (q (w 0x3614108821704fe 0x1a3435141439aea 0x1794253860483ef 0x50e0a187e684ff) (w 0x35926c4c89708e1 0x78a6c7cd750aaa 0xc0451f4d9180d6 0x28fe2b1856905ee)) (q (w 0x2da62368b69024d 0x200c6c78d6d0ff5 0x298c19c82f70286 0x35d412f8d6503ea) (w 0x3596068885a8287 0x35b60ea80531735 0x11c26bac05308d9 0x7ac0f24d8f89d2)))) (q (q (q (w 0x50e0a185670ac6 0xa8a0f2c0530705 0x5d469841eb832a 0x364e150833e9a63) (w 0x358a6b6c4731ad9 0x35320a1c2170286 0x36564fa8d6385a2 0x176a6cbc5e30c0d)) (q (w 0x4442304d959b2a 0x446205836b0a7a 0x35326ccc9291931 0xb666cc82db05b2) (w 0x5d432888ab1005 0x36543f382d90e72 0xb346b14d3d9a7a 0x260a69ecd3d1ac7))) (q (q (w 0x1f6c2058d9986d6 0x14fc16c873911a2 0x1fc448787851932 0x1f9c2b3856516c6) (w 0x14f46a18d4c85b3 0x2d8c3f882d90816 0xb663f385670aca 0xb6469e86531b29)) (q (w 0x129450b42d99ac6 0x326618c8c0c921f 0x287269ec2e10d05 0x35a4235846f00a6) (w 0x102c26884f69a87 0x358e06b889c9a9b 0x365616c85550f09 0x9cc16c85391a91))))) (q (q (q (q (w 0x11426cdc40b1b2a 0x132443b48cd919a 0x9cc2b28569125a 0x28840ea48779b2a) (w 0xcac324884d0ba2 0xb6410b85650ad2 0x21dc0b78d9503ae 0xb642a78d9b0e72)) (q (w 0x28862c08cf290ef 0x9cc16c85390fe2 0x153c43b88031b2a 0x253a43bc7e705b2) (w 0xb4443b4d958992 0x36760ba833e9b37 0xb343cd8a3f0fce 0x366c3c282730ba6))) (q (q (w 0xb6639c82d910ee 0xce251fc0510705 0xb4c16c4d9b84e6 0x129427b42d990ee) (w 0x2e162688b8490ef 0xa8a6cfc0cd19f5 0x162c3164da1850e 0xc643274da389a6)) (q (w 0x369e01386b09b4b 0x2c523e1c7c30fe1 0xa245494da9894e 0xe541de84fc9b57) (w 0xc6c5824dad880a 0x36c605c81149b5f 0xe526d9cbb30d05 0x9140f04db580d6)))) (q (q (q (w 0x179424286049b6f 0x206c086883a9b73 0x1f9c2058d489b77 0x1fec39c87850a92) (w 0x12942014d4985b2 0x19aa6dec4f909f6 0x112a6dfc103020a 0xbf43034dc188fe)) (q (w 0x12b43414dc38bce 0x1e141398d489b8b 0x1fc41b28d229a93 0x14e429d87c29a47) (w 0x371e2c486a28f87 0x372625082f70c45 0xb126e5c2c91029 0x30fc1c14dcd8392))) (q (q (w 0xc0c13783389b9f 0x374e20184fa9ba3 0x169a6b5cd6b1a91 0x221a6eac5af0442) (w 0x253c39c4dd786a6 0x328c19f4dd98fce 0x328e2b1856904de 0x200a6edc6570c91)) (q (w 0x1b6425a4d859b0a 0x1b6626b86af8d5e 0x4626eec3c10b4d 0x1aba6efc10500b6) (w 0x99c3534de1877a 0x34ba6f1cb0504de 0x34be164828d10ca 0x35862688d611005)))))))) (q (q (q (q (q (q (q (w 0x34be6a483131a5d 0xbdc13388250d4d 0x349c65185af164e 0x156425084ef0952) (w 0x1ce40ba8dd90f66 0x209616c86250caa 0x25c4204802911b1 0x209427e8439087a)) (q (w 0x1ecc2ac84d30b02 0xfc6ec8d6b0fe2 0x1e6c06b81150236 0x209639c81751a5e) (w 0x200a4b8c2670d05 0x15942b4882510d2 0x1442412cdd90992 0x1ffa651c5670ac6))) (q (q (w 0x3762412c7e7104a 0x1f6a693c7e71ac2 0x20943e68d271a8a 0x1954261861a9a4f) (w 0x352c19d83190c9e 0x13242b185650ad2 0x1ce40ba82d91bb2 0x20943e68d270f36)) (q (w 0x1fec2a387ff0fce 0x32c627482585b2 0x34be1dc85b09a4f 0x15b430283b90b4d) (w 0x379664c87f09ad7 0x379e1ed83df0719 0xa3461f8de51b95 0x35264128d490592)))) (q (q (q (w 0x379640186570c99 0x352440186570c8d 0x376426485650ad2 0x352616c88250bfa) (w 0x37a618e831b0d4d 0xbcc6b58deb964e 0x1ecc2ac85e30c56 0xc646f288251bb2)) (q (w 0x17f46ec84c90aca 0x1e6c16c88250fce 0x35243cd893f1a92 0x151c41287390fce) (w 0x5aa39cc2d90ff6 0x2894417482593ca 0xb2c40a4d498b02 0xc6440a4dd98e72))) (q (q (w 0x25ba6f2c7390596 0x3bc39c496f8836 0x20be2f5882e9bdb 0xce418c8b0703c1) (w 0xaa40cb874e9bdf 0x37ce01784509be3 0x27626fac3e1073d 0x1bc43d49d981f6)) (q (w 0xb140da85209bef 0x37966f2833c9bf3 0x376444483191add 0x9cc1658de51a62) (w 0x13443f388030e72 0x35be3c287e71006 0x1fc46ec83191afd 0x1ce416a828d187e))))) (q (q (q (q (w 0x1f9c40184d11ade 0x13e46e4833e85ab 0x2ab26b7c7e70ac6 0xbfc3e68b7f0812) (w 0x225419c85891a96 0x1ecc2ac88230c66 0x2aaa5bfc7e709a2 0x4c420986b900ea)) (q (w 0x35bc0bb871b011e 0x1ce40a183ad074e 0x2aae0b3816b0fce 0x129417985871b89) (w 0x178c1808cb31162 0xc6418e8aab0ffe 0x1564139865516fe 0xec41d684ed0f66))) (q (q (w 0x2ba416a879b08a6 0x1f9c40184d105b2 0x5ec39c42d58f0a 0x147216ac2d50763) (w 0x16045008aab8b66 0x6d45c187f096ff 0x1ce41678d731b9a 0x231c4058d228fe3)) (q (w 0x13443f883191046 0xb5640182d50fce 0x1fc6351867501b9 0x3c46518dd70f99) (w 0x1ce410880cb103a 0x1fc4a886b8903b 0x49c059808f08f6 0x207469c805713ba)))) (q (q (q (w 0x114c0a185670ad2 0x104c3c282d90e72 0x5dc38d83ad074e 0x3584139840b125a) (w 0x159e3f387850762 0x355c6538d8d0e35 0x15a41958d73038e 0x1f9c39c8567059e)) (q (w 0x361416c865705aa 0x355216ac2d50c4a 0x11ec096456780f2 0x914124851c903b) (w 0x1d454886b89947 0x34c4092871b0096 0x1f9c39c816f02ee 0x34c644487fe9a47))) (q (q (w 0xb0c18c8d230675 0x1ce414682cb102a 0xe7a6a5c2d50fb6 0xf0415785bf090e) (w 0x16c42c085870c52 0x15642058cf309ee 0x25b2243c7e70f66 0x6d40ee819900ba)) (q (w 0xa1414482c71bde 0x156435486a3090e 0x2ba413983190f66 0x121e18e8d4b0f36) (w 0xa8c0ee8285160d 0x65c2438b569aab 0x15942b482731aaa 0x1e6c18c82d50fb6)))))) (q (q (q (q (q (w 0x5bc49644879a96 0x1ae40658079024a 0xa1414a81c7054a 0x1e1416782c1058a) (w 0x1e6c39c87e7090e 0x353a243c3191a96 0x174093896d08ea 0x32c39c87b300ae)) (q (w 0x1e142438d9a96af 0x1ae414288649a9f 0x362c06580ed054a 0xcec0bb871b17c6) (w 0x358639c82cf0fce 0x352c3cd84871a9e 0x352e2558608890f 0x13e425580ef1a61))) (q (q (w 0xb2c3e682c31a46 0x1f9c39c8d45051a 0x34c616a87db0f36 0x15a431084a11235) (w 0x1ffc3f382f70ac6 0x121e69884870602 0x7e42b1c2851255 0x50c16781c710ca)) (q (w 0x38435c873900e6 0x1ffe39c80cb01da 0x10b4495c2951391 0x351611385b09a63) (w 0xcec17b8ded0561 0x205416183191a46 0x1f6c39c828d0596 0x353e3cd8d2385aa)))) (q (q (q (w 0xd4c69c8b571139 0x6540cb803b0d46 0xcc45abc3331aaa 0x2cc25083fd09fa) (w 0x1d4076807f02ae 0x85c35c809f003a 0x1ce40a18559075a 0x59c098831d0636)) (q (w 0x193c40183b102d6 0xb543ed84c90632 0x1f9c24385650ad2 0x35562e584709a73) (w 0x1ce46ad8d59058e 0x121c16a87db0992 0xcfc13486829ab3 0x1ecc2ac84f10952))) (q (q (w 0x13f23d9c7e7090e 0x2cc1fe87b316ae 0x1d4076807f05ee 0x1ae404f8d39003a) (w 0x59c0b581311ab2 0x134c18d831d0762 0xc643278803099a 0xeb410b85650ad2)) (q (w 0x132439c81430ab2 0xb543ed87e7090e 0x1ce40768d86813f 0x1d420980b2842f) (w 0x50c1d683a700fe 0x34c435c873902f6 0x85e16a87db042e 0x27722acc17717d5))))) (q (q (q (q (w 0xeb410b806f011e 0x156438d87390286 0x1f9c3c28d4f013e 0x11d42648968813f) (w 0x121c39c82d50fb6 0x85e68383828287 0x27e04f81430f99 0x50e20684a109f9)) (q (w 0x23438d815702ee 0x844092807900f6 0x2363f38739074e 0x358418c86d51aad) (w 0x494046807905ee 0x1ce416787ff0762 0x236691879b013e 0x1e1204fc47512d1))) (q (q (w 0xb643fd808d0a9a 0x1fec3e1808c8423 0x25b2046c21105b2 0x41408b421181b2) (w 0x1240f042d580b2 0xf941ed85ae85b3 0x116c0238d14874f 0xeb60c1841b1036)) (q (w 0x1a9a1d8c3df08bd 0x199c12282e10446 0xcf419f81e103c6 0x121e086810f020a) (w 0x36fc335837308bd 0x15a62428b148acb 0xdcc0f0803f18b9 0x1a942df46b98376)))) (q (q (q (w 0x12d238dc5610412 0x116c6df8bb30dba 0x10ec1de834308be 0xb6239cc41b0872) (w 0x36fc335845f00b2 0x1c6e2af871a85b3 0x26723c2c4a71611 0x326c27c83d90946)) (q (w 0x1e6e20d84fb08b6 0x6fa173c2e70515 0x1ece0ef81e3047e 0x1ce436b83df0d55) (w 0x10ec1de8bb3096a 0x1caa39cc41b0872 0x13c426781151b7e 0x45a3e1c41b0872))) (q (q (w 0x1f366df866b00b2 0x117c3edc04903bd 0x169a3f3c10500b2 0x81c14547fb8b1e) (w 0x1ecc2df87ff833a 0x1ed434a86910912 0x199c157806b06ce 0x4140818dbf0cba)) (q (w 0x1c6c1de845b068a 0xd140828103000e 0xdac1ab880388b6 0x20241468c4692d3) (w 0x2d5e2f38606962b 0xa6421c89690875 0x25a640d841b08b6 0x7845f5c205037d))))))) (q (q (q (q (q (q (w 0x31763d98b17033a 0x814111831f066d 0xcde58b819d040e 0x1a54348836b18b9) (w 0x354087865d0cce 0x40c14c89691a47 0x116c1a2881b020a 0xdac40149698836)) (q (w 0xf6c1cf480388b6 0x36fc003871b1306 0x34e622c81030686 0xb8c58285170b7d) (w 0x2c162c08bb68a2f 0xa46a7c27303c5 0xef469c8d578046 0xa6421d8bb305aa))) (q (q (w 0x1da44b4841b0872 0x43c21a83908ed3 0x145c19d4d5988b2 0x2c2c0ef831b0bd6) (w 0x145e26d8487162e 0x35663b48d5912d1 0x34e426a83371a9d 0x197433386910d66)) (q (w 0x145a19bc299020a 0x1c38d86df021a 0x1a54333869118ba 0xa64082810f0cba) (w 0xe5c1cc83b709fa 0x106c6ac8437066e 0x43406780d512d2 0x13f219bc769021e)))) (q (q (q (w 0x145e3958437076e 0x1da40878bd1066d 0x19ac58b87e6866f 0x18ba16cc69305b2) (w 0x16fa38dc5eb0a32 0x1a4462e45ed8bda 0x1f9e32e86670d2a 0x117c035836b06da)) (q (w 0x106c06a80cf179a 0xa643b4833712d3 0x77c58b81e0866f 0x2f36661864c8ed3) (w 0x5d45e8c3370efd 0x10ec22d83890236 0xe2408b4cc38836 0x8c08d4d3988be))) (q (q (w 0x10e43e184f11ab3 0x1dfc3e1c41b0876 0xcdc3c187771986 0x106c69c843a9987) (w 0x133c28b8d169a73 0x36fc4b6877f0f36 0x1ddc20d8105021a 0x330c06780d50f06)) (q (w 0x9dc2d8479b866e 0x19ac28b839e9ab7 0x5d426581190086 0x3543c1877717a2) (w 0x117c1ef8cc3019e 0xcdc3cd881b0836 0x27f41228338866f 0xa1c14d86a71616))))) (q (q (q (q (w 0x12d41ce84890b7e 0x199c0c287cd0dba 0x1a541b587b3032e 0x41408183890cba) (w 0x200c1de845b068a 0x106c40d843b0872 0x156c2b088f4873b 0xe7425387b50a2f)) (q (w 0xd1440d880306ce 0x10e421d83bd08b6 0x106c21d8d570836 0x121e1398486873b) (w 0xe7406b80d50f32 0x116c1a2881b0206 0x1a0a1cec3370836 0xd145138ae707c2))) (q (q (w 0xf6c3f2839e8dbb 0xd0c22c8dbf1306 0x10ec1de8bb31a72 0xe761ce841b0872) (w 0x121a3cdc6670515 0x33c4b487990f1a 0x25bc1cf448781ae 0x1f3626a84d70bc6)) (q (w 0xe761ce8337090d 0x106c06a83570875 0x200c40d439d873a 0x121e20d84390876) (w 0x348c243817515bd 0xd1440d81050206 0x25ca243c41b08b6 0x35c21d88038712)))) (q (q (q (w 0x121e20d845b090e 0xedc4b4c17509f9 0xb641cf872b086e 0x1e643e180d5019e) (w 0x132c267841b0f1a 0xb661ce8337090e 0x16fc14282dd109d 0x1f0c2b0855f1002)) (q (w 0x134416c86d101ae 0xcdc20d839d090e 0x37d216cc5cf0216 0x37a431886330912) (w 0x92436e439d8cce 0x1dfa243ca271032 0x200c22d46dd85b2 0x35c21d86dd0f86))) (q (q (w 0xb643ba87770f06 0x198219bc41b066e 0x317236ec593065a 0x1aac4ce86890d2e) (w 0x2f4634e8c5c9007 0xd9c1c4836b1005 0x3bc16588889007 0xabc3448bd09987)) (q (w 0xdac2df8bd1857a 0x60c42d80bb0712 0x200a691c45b008e 0xef40c18d230912) (w 0x106c40d845b008e 0xb2c161480386ae 0x358633481069a47 0x35be122819d03b9)))))) (q (q (q (q (q (w 0x33ea6c2c2fb16ad 0x10ea6c3c35706ce 0xcdc20d84391006 0x362e1398a8c9007) (w 0x363617b82cb0561 0x362c4014dc581de 0xe76335839c9007 0x16fa5e9cbd30d45)) (q (w 0x330c3fe42e585ca 0x227a6e4c7370f32 0x14ca6e6cb7f14ca 0x2c041604dd783a6) (w 0x940f14dd98bc2 0xb2c39e4de5803e 0x35866b08b0a9bdb 0x216c02380b71bca))) (q (q (w 0xcdc0c18ae715d2 0x116c0238803016e 0x1526f7c81b0836 0x348a6fac08f00de) (w 0x330c3994dfb851a 0x15842af85be9bfb 0x3806661873e9bff 0x106c22d804710b5)) (q (w 0xaa2701c1831036 0x26c2702c19705fe 0xa9c15481e3065e 0x3592703c0230052) (w 0x38260c18d6581b2 0x38141de8e070739 0x17a41cf4e078876 0x382e319863107c2)))) (q (q (q (w 0x216a706c22103c5 0x38460238e0f8306 0x98419786a91c15 0x17a41f086ae9c17) (w 0x782709c6310c66 0x1a5c1c4836b037e 0x382c709831d0d46 0x9c3f34e0b95d2)) (q (w 0x38562c486328fcf 0x385e1c4836b0f65 0x386602380d910b5 0x386e06880d91c05) (w 0x206c22d80471c15 0x106c21c843b077a 0x121a705c2a515ce 0xa9470584a705fa))) (q (q (w 0x6640cb8e030512 0x10ec1de845b0306 0x381a243c41b0872 0x121c703c2a70512) (w 0x116c023818315ce 0x359420d84391036 0x106c22d80470306 0x121e19b8def1036)) (q (w 0x18c2705c08f00a9 0x18ca70ec5eb05c2 0x2b3c0f08de9048e 0x2b9c36586830712) (w 0xd9c70e84a90946 0x65c7018289054a 0x10ec22d81830332 0x10e4703841b0872))))) (q (q (q (q (w 0x116c0238ae70306 0x60c6b2881b0836 0x206c20d845b008e 0x121e24383371bde) (w 0x98c0f082470b55 0x60c0cc885a848f 0x78a567c0470b57 0xa1c70880231ac2)) (q (w 0x10ec0238acf054e 0x2b3e40d841b08b6 0xe241c3848b03c1 0xd9c3554d6184c2) (w 0x12d61de84b50dae 0x16fc351836b0311 0xc0425a84891ac2 0x65c0c1841b05f2))) (q (q (w 0xd9c1b58d328913 0x34cc36585ec9a67 0x6142df45ed86ce 0xa9c24482a49ac3) (w 0x10e421d8acf0512 0x1ff2244c41b08b6 0x1222567cac30602 0x122619b88031b16)) (q (w 0x359613582630d45 0x26726f7c3c10ae5 0x3682701c4af094e 0xe243f34da185fa) (w 0x2dc70c47e786d6 0x384622d81831c0f 0x386624483371c35 0xeb470dc2731bc9)))) (q (q (q (w 0x387e05b8e0e875b 0x12241d6c3370759 0x186428844899c32 0x38661df860a8c33) (w 0xa6c17c8dff0bd9 0x78c27b84a30cbe 0x60c1c4838706aa 0xa6e20d845b008e)) (q (w 0x10ec0958d8b0e55 0x11c0c1829b086e 0x106c22d83671036 0x32e665c84368537) (w 0xa242f682e50549 0x10ec20d8d331b0e 0x128c254872b0256 0xa6a172c3670836))) (q (q (w 0x12ac65c429b84e6 0xcdc20d845b0536 0x200a14dc489090e 0x27da14dc29b075a) (w 0xfc1c943ad85ee 0xd541b68d86890f 0x5ac1fd864e8913 0x1f6e02187da8bdb)) (q (w 0x117c022803f03bd 0x9c40bc47db8fb6 0xa846f483390676 0x13bc3574803832e) (w 0x38141de86f30b62 0x362c21c843b1766 0x16c24fbc273074e 0x361e1db8cb9877e)))))))))) (q (q (q (q (q (w 0x34be35783c11a5d 0x2fd2710cad50fd9 0x11442d4bf58062 0xe2c1c381e108be) (w 0x16a448488609c47 0x5ac2bf8c830b26 0x17bc195817b0c9e 0x23439987ed0eb6)) (q (w 0x5ac1fd8cf890c3 0xcac0bd84c50c9e 0x218430787330fda 0x9cc26484831c42) (w 0x1b7c6c386ac8c1f 0xe9c0c1860f09b6 0x1214697460f84e6 0xe2c61d4861874e))) (q (q (w 0x15fc32785c5058e 0xb1a61dc5b10b52 0x17042e28511150e 0x15fc7118c26950f) (w 0x30ec2b58a870c9e 0xcac1a982730306 0x218421b860f1012 0x9cc26481830836)) (q (w 0xe7a307c0d101b2 0x1bca543c4031972 0xcfc27985b1077e 0x4ac3ed81970542) (w 0x9cc1d38d8b150e 0x2a1e265841b13ee 0x4ac19f82a10fb5 0x2a1c21b872b09e2)))) (q (q (q (w 0x27dc13983a71b16 0xbfc19c4a878836 0x16c431583bf0de6 0x30ee13983a7184e) (w 0x1a1c09588030fb5 0x30ec1db839f0d96 0x2184307843709aa 0x362c1d389f7150e)) (q (w 0xcdc0c1841b04e6 0x63c15f460f8536 0x1741c948038322 0x2a1e1d3839e93ef) (w 0x38143a7866b04c2 0xa9414482a90332 0x17458581b69877 0x309a0dbc6cb0d06))) (q (q (w 0x6dc65cc3db07ca 0xa9456182871876 0x6de2fe83011c0a 0x6e426d8a170a41) (w 0x1ab434181890dbe 0x12bc0db4189933a 0x106c0c184391766 0x216c70b845e836f)) (q (w 0xa7c3ed865d0d2a 0x60c06880d90836 0x380c42d83b0942f 0x36420d87db12da) (w 0x2b0c61dc18301a2 0xa7c14e8a17086e 0xa760db841b0bfa 0x1e1430583bf150d))))) (q (q (q (q (w 0x37fc1808adb1616 0x60c09586670836 0x10d414e80d101b2 0x121c22f4a17836e) (w 0x269c543c3df07b6 0x106c6ff81831a5f 0xa8445887851c32 0xa7421a8a170fb6)) (q (w 0xa6c30781b70836 0x1744ab4d87866e 0x285c6c3836d1c2f 0x285e19b829b0c1e) (w 0x361e1ef810708bd 0x4ac003839f0d02 0x34406c81830836 0xdb402e8390800f))) (q (q (w 0xce46f484da9c33 0x1b2c35686df04e6 0x388625784850956 0x106c6ff81831972) (w 0x10dc61d81970542 0x6dc14e8dff142e 0x106c307829b066e 0x295c1c48c5c836f)) (q (w 0x19ac05d829d88be 0x136c38d845e8c1f 0x1ab436f867d020e 0x60c365869b0f66) (w 0x13c419d46df83be 0xa2c17382e30dbe 0x183c00180290046 0x1b2c1cf86910d36)))) (w 0x10ec1de8bb30306 0x145c41b0872 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,17614197995917986568899581444951810054),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(70,235),(79,122060220833945),(83,1121523314164293729),(136,463924094242054169),(149,15089819494550180372486),(161,121502544691217),(175,67404108418090684514402440),(193,548888),(194,27112816739),(195,1153061707239112827),(196,9683608120835325389195587526904504544927605424169),(197,76776087722471079198212251),(205,1315075283132653572),(206,1315079681447600132),(217,810742502202318980),(219,50779349004302458756177961),(222,1324083581899038726),(223,1324114368627269638),(234,1035923583082487942),(242,126457663250599),(243,828761849185280148),(245,90713736257586),(251,1319612968828518444),(261,4649056922773817245740),(264,119989023840511190087385094),(267,4665503919507254193342528932225172),(282,579423041885843644115089301652),(291,3984965138266129244168),(299,999917878961823879),(319,68726725238869),(320,11879645328),(321,1712272),(325,1182081068773109366956970169034868817230200838),(333,50779349004306307181355049),(334,400220582430455807594424094547598318288900),(343,27381252195),(350,26106183779),(362,391835709247488007),(364,50779349004302458756079641),(370,171522918112263258247004662220743783129094),(376,124258908332187),(377,68727664451629),(387,37480611392548597437677612),(401,1148546560659128482),(411,6198651001501764984857),(416,80273342496835),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,1459212463857246212),(433,116561924366468),(442,12027736550504854511622),(447,126458200178887),(448,1121523314164293758),(449,126457663250566),(450,9187541525218714075156),(462,172881056573557672137484684199246769995780),(463,15053020595190753755202),(465,923326993851793540),(467,57180980633648),(468,932334193106534532),(470,103914922221588),(471,986377388634980484),(472,427889798859579414),(473,119860593524899),(497,8523538511),(499,6936804533563641110676),(500,468430991934488584),(513,15053020599039849799746),(522,1148557009912176828),(523,68725181653069),(535,1126021967399051411),(536,981902380739747986),(579,468418346409451527),(580,262470492369558261266127536146),(581,57179973738535),(602,2515281263158786803708347927797826),(622,311992929939422362203222278210),(640,26374619235),(651,8389484597),(661,83569326497830),(684,53330475032593),(689,98417364082708),(690,1012666085185398941849200246788),(691,828755250907390085),(692,52232909922372),(697,1639378441399271468),(702,138554371571884),(711,13503584176538181550126),(716,131407076245678),(717,139654017433774),(725,16019779909554262643982342),(758,9408965499558397722784),(764,124259512541371),(765,1144052860663316666),(775,37362914211282476140557507059009077004983234248708),(780,9335070436322008604836),(795,136901949800601),(796,122058542620814),(812,1751936540138848260),(813,238708374114467845),(814,1769950938648330244),(815,1886474563802689492889026456379398),(816,1153061709319880894),(817,9371909852130196578344),(818,1751958533056086060),(819,1823994134176776196),(820,3318039),(821,1842008532686258180),(822,945855437886095507),(824,3350793),(826,3252501),(828,3318037),(829,3350805),(831,3252503),(833,262470492037476332793191841836),(835,3350817),(837,3219749),(838,3252517),(839,3285285),(841,3350821),(843,3252519),(844,3285287),(846,3350823),(847,1769972931565568044),(848,1787960941393371154),(849,1783483730447679532),(850,1801471740275482642),(851,1819512527466643500),(852,1842030525603495980),(853,14352044320389790793794),(854,14499618272979467206722),(855,307041169819187842248950251586),(856,25389877416324768745963524),(858,103366241099940),(859,3350847),(860,31435871731119442756968455),(862,3252549),(863,3318085),(866,3252551),(867,3318087),(868,1472713363241877508),(869,14942340130748496445506),(870,16913375373),(871,4612122915425703338009),(872,5704802357),(873,15053034108739421585474),(874,761196308224704647),(876,21104009714348698342952134173939826754),(877,3318109),(878,1153061709319823535),(880,3318111),(881,126458334470291),(883,3219821),(884,80273342496875),(885,756685010740740136),(886,954843394345042004),(887,1134987379439861884),(888,1143994578694602878),(889,37480722203628425615786028),(892,963850593599782998),(894,1035908187637710950),(895,684627416702812184),(896,80273342496864),(897,810728206269186100),(899,572013784035156050),(900,1053969319149895852),(904,4563738641),(913,34087612129297),(917,123314344747336099095494722),(918,54429382639636),(924,20605184107797385848199119145862856708),(928,140754468642997),(930,126455112474729),(932,137451705696443),(933,2150098844208105591415719610859524),(935,2150098844208105591415721020260358),(936,761196308224704648),(938,761196308224704657),(940,83572547723273),(942,3837386660635610390535),(944,140754200363177),(945,959367887847760019),(947,1117012568181407864),(948,88255421988844984502124548),(950,56630687506451),(952,495453140528414807),(956,1044962122311188649),(962,68725584339004),(967,9445872513899875238061),(973,19949416080169151068422148),(978,105015240130704),(980,544757998046166471821327204422),(982,9408893421071692562594),(984,1035926876180766772),(985,88859885123832280323784710),(986,2150168177918503742550628370685956),(987,1035926878865449012),(989,1116972980930379896),(991,959366238378991749),(993,262472608284899506942170570772),(998,1010197460063806521014512951362),(1005,3837314625581896466439),(1011,17281728690647766027193154035127566342),(1016,2150143409444798691863075154444292),(1021,906210193905181372408134221870),(1023,122112280913831813676417028),(1025,12752191651),(1029,56631157776466),(1030,463924093772251215),(1031,1139548160517644476),(1032,382835107532316694),(1033,101167217877125),(1034,12752191669),(1035,68723033841696),(1036,69827377741886),(1037,51682885672982),(1038,74961296977434843330846856),(1039,779213455983067284),(1040,1148557008368713906),(1041,69825297276990),(1042,8191282214715092369552),(1043,56631157776406),(1044,17114800309),(1045,131401304367238),(1046,1071984270166614182),(1047,69825901084731),(1048,103366241099924),(1049,17593863946257),(1050,51682885394454),(1051,1130524467246309524),(1052,1153061709319864540),(1053,50583374045204),(1054,1121523864859648153),(1055,1148557009912430812),(1056,71334740735372763992096820),(1057,12950091770787864870978),(1058,1153061709319733436),(1059,833250051756556328),(1060,1148557009912398040),(1061,544996034964226096),(1062,17114267814),(1063,17114267826),(1064,572017632124526614),(1065,572017632124526662),(1066,4058752127206894526471),(1067,17114267829),(1068,118759605084296),(1069,2435078316766309433348),(1070,104463940657294),(1071,122056126701710),(1072,307041170114349260976970809392),(1073,626473224678572532830096982048),(1074,101167016517767),(1075,77077654932444201771933858),(1076,140204511707358),(1077,12349489215),(1078,1153060609605738557),(1079,104465954054279),(1080,12752191635),(1081,1153060609606779061),(1082,633901773306272447823716139170),(1083,563003286044237904),(1084,140202229817554),(1085,118757524668552),(1086,84122639433780),(1087,1139529467276443796),(1088,101715093651496),(1089,1053947328648847525),(1090,101715094102056),(1091,47834460618772),(1092,139100570427540),(1093,104465954103465),(1094,990909029164671124),(1095,1148557009912398008),(1096,118761685827763),(1097,1153060607593250925),(1098,69825498669118),(1099,14161477798),(1100,9335052421375286984858),(1101,92368640614409),(1102,382843355748802580),(1103,69825901346878),(1104,572008835561537558),(1105,1507491),(1106,127558516646021),(1107,127558517235917),(1108,54432000286740),(1109,69825498636320),(1110,6493974569610265034885),(1111,990909030104334357),(1112,69827377725500),(1113,127558517137614),(1114,136901613223960),(1115,990910679573217485),(1116,69827377725493),(1117,614083548268970821758739431544),(1118,9371909869178868465806),(1119,636377653089677302541762052244),(1120,1017933926738911410),(1121,136904768684185),(1122,68727664771125),(1123,572010484829143110),(1124,743151116342337574),(1125,121502545199184),(1126,66498890031592538605486150),(1127,53332622835729),(1128,1121523864994226360),(1129,1148557009912447198),(1130,88517196365904),(1131,1134976383651840024),(1132,262468981064678267941168398340),(1133,170161456337568176345753891790966115942406),(1134,127558516318277),(1135,262470492258846274375257702404),(1136,9298212983020935807172),(1137,76171071437359852419358856),(1138,9335106447525834768546),(1139,130299107868720),(1140,77380439978837199902269574),(1141,959382182505381981),(1142,130300517498933),(1143,563003286044147789),(1144,136904768659609),(1145,1148548761762906278),(1146,68727664902197),(1147,76170960756907506736398469),(1148,11990861078954968186946),(1149,101167217803412),(1150,572010484829167686),(1151,1044959370243580068),(1152,1126021967399051474),(1153,16980336855),(1154,1139538264241840292),(1155,382835108740366361),(1156,1139539361270186146),(1157,16711663797),(1158,70730019589193056174588066),(1159,21104030009139818081447655068085469228),(1160,71333560125763488272449669),(1161,1053943480022483092),(1162,1148555905367113890),(1163,137454121795771),(1164,69827377856604),(1165,6510329948),(1166,69825498636313),(1167,1139534965237235890),(1168,1139538264241578148),(1169,118759605084308),(1170,140204511707231),(1171,108307600261140),(1172,1121523864859771033),(1173,14094074003),(1174,6510329888),(1175,4026867744),(1176,137997098647612),(1177,572010485164728345),(1178,117661570228358),(1179,6510313504),(1180,136904768675993),(1181,1153058409375523029),(1182,53330475188249),(1183,563003283896442905),(1184,68723637919776),(1185,563003286044188704),(1186,68723033899040),(1187,563003283292422169),(1188,57177356419080),(1189,2751774728),(1190,495453140528291910),(1191,6510329881),(1192,137454121820307),(1193,26391030841369),(1194,57181114777608),(1195,53331011903496),(1196,53331011903513),(1197,109407916859417),(1198,8389607469),(1199,10805075984),(1200,972894631594459229),(1201,122058542629009),(1202,11207516185),(1203,972894631594008597),(1204,53332488618009),(1205,53332622442513),(1206,1787965337157812228),(1207,563017029469773901),(1208,262470492037476332793191866412),(1209,53327991832584),(1210,423386199231766547),(1211,122058542899360),(1212,103366442524836),(1213,810727104274112564),(1214,572010485164728352),(1215,8634116660276118233255),(1216,105011884277870),(1217,468418346409599001),(1218,103366442524845),(1219,136901345706132),(1220,6510313497),(1221,53332488224785),(1222,67623992074260),(1223,563000536660877337),(1224,54407860551667615931891737),(1225,563003285439946777),(1226,68725986992153),(1227,7600851279873414643848),(1228,57181114777668),(1229,468412848717242393),(1230,14610298737421724516418),(1231,1053946228801650850),(1232,68725651431484),(1233,563000536661000252),(1234,8560118005452407775367),(1235,311992929976338370547801489474),(1236,140202498285778),(1237,382835107532316680),(1238,14966071328),(1239,4161011729),(1240,69825297104947),(1241,53332622835737),(1242,8117414157133011886213),(1243,136901815607469),(1244,1139548159443697837),(1245,436895898602676292),(1246,127558517104804),(1247,76771438557433324471173196),(1248,140203706245310),(1249,828750302635261961),(1250,1044959372659425413),(1251,999903583565783182),(1252,115460667506835),(1253,990895282853150867),(1254,12818284576),(1255,4026794001),(1256,7674638263316085088398),(1257,563000534983155732),(1258,12752191539),(1259,990909030103941253),(1260,120960776315013),(1261,1745043),(1262,7600851276025123946632),(1263,936832844864536709),(1264,1135011022027194523),(1265,623988277693590468266422337676),(1266,113260906021007),(1267,972878684850651272),(1268,32988100558865),(1269,563003285440167968),(1270,53332488618001),(1271,828761849185075333),(1272,130304812490844),(1273,140754200363161),(1274,140754200363189),(1275,468418346409598983),(1276,4058752127208035762198),(1277,990910679572709445),(1278,468400752277372953),(1279,57179302469649),(1280,69827176489054),(1281,127558852591782),(1282,136904701427878),(1283,8117414164280642797713),(1284,631419243840446821342454792354),(1285,118761685827731),(1286,140754200355000),(1287,129757540024389),(1288,109413756452999),(1289,139654017376430),(1290,8117414164280978440340),(1292,468430991665971238),(1293,130857454854319),(1294,8486452634594114289798),(1295,752161617890566242),(1296,572014334193705008),(1297,1076417492458979366),(1298,554003234286264390),(1299,69827377872990),(1300,8597155632980245651604),(1301,1071983720075149383),(1302,972878685320454277),(1303,972894630654935133),(1304,136904701575352),(1305,7047444454062500708488),(1306,1044962122310926407),(1307,1040435979876712623),(1308,1126004373065261234),(1309,990895284665188500),(1310,124257968619629),(1311,126457663250575),(1312,1035944471051493460),(1313,1044962122310688903),(1314,104464343220319),(1315,9187437930889862357145),(1316,69827377815646),(1317,130857387475110),(1318,108308875313160),(1319,1022418282630906004),(1320,1017921279804940452),(1321,468418346275381265),(1322,127005942497415),(1323,56630687973398),(1324,495453140528324646),(1325,999903582626250897),(1326,131403989008559),(1327,12349513903),(1328,69825900970001),(1329,12349390911),(1330,12348547111),(1331,572016533284118576),(1332,1148555358832672879),(1333,101167016493119),(1334,122058140147872),(1335,9408893421071893889186),(1336,97318457376933),(1337,127558852591727),(1338,7969952822021810364549),(1339,69827377872958),(1340,138004548583588),(1341,77380661348778229326250146),(1342,17114243225),(1343,846777897163571333),(1344,57181114761224),(1345,2150190453584585897409895756611588),(1346,1153061709319749822),(1347,3837350657130446315527),(1348,138003206561990),(1349,1148555356550946997),(1350,7181500464),(1351,122060489285830),(1352,14429888659),(1353,3173137230899041058820),(1354,991299),(1355,53332421550148),(1356,572010485097603104),(1357,1153061709319692478),(1358,77078171589914098054824056),(1359,846776247694557221),(1360,131403519164581),(1361,990910679573217461),(1362,1139529467276443829),(1363,19949194593122984313012228),(1364,1117015317564457080),(1365,554003234286264358),(1366,21103644608692307073844409395480739884),(1367,1144034165945630846),(1368,130299510718544),(1369,69825968529475),(1370,6494033124651959435400),(1371,6494033124651959386247),(1372,53332018831392),(1373,7181500496),(1374,486445940736655439),(1375,22542136057878),(1376,572016533284118608),(1377,16912310332),(1378,990910679573217301),(1379,8389484636),(1380,68725651243067),(1381,69827176046639),(1382,6174711875),(1383,16912310325),(1384,103366241058964),(1385,743151115872550920),(1386,140754603188446),(1387,4612122914324513988628),(1388,68725651152941),(1389,8389361723),(1390,468430992672219143),(1391,382828510462550021),(1392,468430992672809039),(1393,1148557009912258735),(1394,1135029716073300092),(1395,8523702366),(1396,8523595835),(1397,990910129817288852),(1398,572024229395554336),(1399,69827377455136),(1400,108312969494662),(1401,22542136057876),(1402,468427692124086289),(1403,127006345150639),(1404,9408974522153566978238),(1405,76170185763930494244798588),(1406,127006345150599),(1407,990910129817288885),(1408,105011884277854),(1409,118761684983879),(1410,2576173060229376662776970769694786),(1411,12752142375),(1412,68725651497020),(1413,1819512527466668073),(1414,139102516584612),(1415,69822209974304),(1416,981902380337037398),(1417,122060220833990),(1418,1135006623040782460),(1419,1315079681783144452),(1420,1139547059999326328),(1421,76473266007791356970631330),(1422,131400163344478),(1423,67103352950386161726840870),(1424,105011884048467),(1425,7674638256168252850309),(1426,108308875231240),(1427,122408425186410819356295234),(1428,119688342092277903713206338),(1429,1004420928631717972),(1430,1121517267924459668),(1431,1148557009912430780),(1432,139100570427413),(1433,14027423943),(1434,103366442524835),(1435,1130504673687797908),(1436,122060220809287),(1437,1040450275608510599),(1438,68722698330144),(1439,972895731106570438),(1440,1035943925121351814),(1441,9334975842585475711116),(1442,9445881521098660233422),(1443,9445881522747927675086),(1444,8523395679932774629508),(1445,8117490733720645304465),(1446,7674638264415596716172),(1447,6493974569610130817159),(1448,139654017458350),(1449,468427692862636064),(1450,959370086871089316),(1451,68726724984891),(1452,8560081976655523119113),(1453,468430992672694351),(1454,6979977283),(1455,32988368936977),(1456,855785096216961193),(1457,9408961004756541432034),(1458,1153058408234393753),(1459,77380661420840223558320302),(1460,569517707998579937306322608276),(1461,7969822200040766210183),(1462,131404995559591),(1463,972895729361166471),(1464,8486475169637500248198),(1465,1035946675981140102),(1466,9408965504507206680751),(1467,972878684850626695),(1468,6913015887),(1469,563003286044188752),(1470,77077212210583682084364422),(1471,572014334193680422),(1472,990912328840544404),(1473,468430992404308006),(1474,55615273738284145050394711),(1475,2535571103424693533490597085741062),(1476,626464158657640977000998150292),(1477,9187550532977523703905),(1478,136901144469657),(1479,572013784035156053),(1480,56631157776469),(1481,828750302635237509),(1482,136905037242564),(1483,136904701411437),(1484,959367887847833733),(1485,118761685950662),(1486,815243901531111464),(1487,136904701427847),(1488,136905171460193),(1489,414377900465627161),(1490,69827176415311),(1491,1035925232349929606),(1492,12349513901),(1493,57128128270896396512624776),(1494,563003285842878496),(1495,68725986926624),(1496,68725651120160),(1497,52232909922324),(1498,131404458352765),(1499,307042379040141845761037533250),(1500,137454457340082),(1501,572025878730129458),(1502,990910679573217413),(1503,68725986992195),(1504,136904700715105),(1505,9445881505702812704928),(1506,8120967235),(1507,999912929481842848),(1508,828750302635163669),(1509,140202162692249),(1510,77380661294717437182017616),(1511,544974042382540808),(1512,257522359432448806538612621316),(1513,32040297616812779986280454),(1514,8560329682881567031432),(1515,1067452079008948356),(1516,1787953244006555652),(1517,1139548159443837116),(1518,118761685926095),(1519,136904097587413),(1520,990895282047778849),(1521,828755250437587089),(1522,1148557009912316094),(1523,972894631594926228),(1524,7231938909799955103877),(1525,1324114368560160774),(1526,140754200355032),(1527,1148557009912266936),(1528,999917878962151559),(1529,8523669571),(1530,98967322140813),(1531,8560307180278941778052),(1532,8744680027829260558468),(1533,81917643235378),(1534,8120721449),(1535,999917328870793351),(1536,1139529467276443801),(1537,139102651064473),(1538,118761551241352),(1539,999912929481719943),(1540,138003609223383),(1541,8560239617486827618436),(1542,69827377815614),(1543,959382729979379844),(1544,990910679572709523),(1545,68727664771117),(1546,127558852575396),(1547,76775608134158308070506662),(1548,1153061706366836926),(1549,7382827025),(1550,138554371571901),(1551,122060489294039),(1552,1121523315305283753),(1553,140754200232105),(1554,81917173448740),(1555,60480119504937),(1556,131398619496489),(1557,68723033915428),(1558,76473782453557429170470960),(1559,122604070223934),(1560,122602056712224),(1561,1153058408100200601),(1562,563003285440184388),(1563,14698610903),(1564,11946737727),(1566,9371990951566763212966),(1567,127005942497449),(1568,972894631594852505),(1569,569517707850888870235747852436),(1570,12349390995),(1571,17114218662),(1572,17114488998),(1573,53330340872209),(1574,7859141737249454194841),(1575,12148088980),(1576,136903493353625),(1577,11878776892),(1578,127005539491903),(1579,981901280825409620),(1580,954847243642388564),(1581,139654017433777),(1583,999917878961578119),(1584,8707908162161353261224),(1585,88859885128367218314510342),(1586,15503769769),(1587,563017030610559046),(1588,136903493329060),(1589,2150175605558518084890695901233196),(1590,563003285440069692),(1591,981897982155882520),(1592,117110136324243),(1593,77380661434355422365843618),(1594,69826371084375),(1595,633901773896631326170330546338),(1596,563017029805056045),(1597,74961296977434843330846868),(1598,8560068465856640852101),(1599,1017926228882333860),(1600,563000534513369133),(1601,16040902799),(1602,138551150149807),(1603,2576128491667288936085707345477676),(1604,53329065615382),(1605,1153060609606910157),(1606,1153060609606779053),(1607,136903694426260),(1608,2150158270771006118223134326931462),(1609,950360688592978068),(1610,1022438075987951764),(1611,136903694426133),(1612,105011884302439),(1613,53332622811168),(1614,954875284410507429),(1615,140754199969961),(1616,1139538264241643693),(1617,468430992672546863),(1618,76473781931089843005554720),(1619,1139548151658323985),(1620,490949539357368390),(1621,136903694680233),(1622,130306356584580),(1623,9408911456363406213310),(1624,122604070322279),(1625,572025879535558743),(1626,101165338624136),(1627,563003285574426644),(1628,57180980633641),(1629,131406002446470),(1630,70126220951341722831732870),(1631,6789163015433339699335),(1632,1139532215988297893),(1633,16980025497),(1634,70126220951341720818466950),(1635,16711876777),(1636,136904768684201),(1637,977398225181523992),(1638,1153061709319676092),(1639,17181909161),(1640,9187523501482879295640),(1641,463924093771915289),(1642,572011034853392434),(1643,122609573044256),(1644,8560118009301034016903),(1645,1121515609998917656),(1646,1116976830227726456),(1647,1135008822265348120),(1648,12876304794493026664514),(1649,262463237744553761983627837444),(1650,1071984270166655142),(1651,15973802153),(1652,5132034008152693178374542444535970),(1653,1319590975911280644),(1654,163426221028544491710826299398),(1655,972878685924434065),(1656,32038674249289998237229062),(1657,60480119644208),(1658,436899197473169440),(1659,572017632325853246),(1660,119860593524832),(1661,262470492037476332790507159556),(1662,1139532215585275928),(1663,468427693399597124),(1664,122060287959187),(1665,1153060608667254963),(1666,1067474069577007252),(1667,67103352950413652806238343),(1668,262472305979671137239970709570),(1669,1062977068563013765),(1670,572024230133956687),(1671,51682885648463),(1672,69824827506767),(1673,8560329705974398263431),(1674,19949194593124084025966596),(1675,119687567288493311217205314),(1676,9187532495485310148770),(1677,99517748945029),(1678,77078245444454833737531554),(1679,2150158272886700103058918511525892),(1680,1071983720074371111),(1681,99517749051545),(1682,1071983720075411495),(1683,12148088853),(1684,572025878663061566),(1685,117661570228361),(1686,1071984270166999175),(1687,171519927308705447703482316331417936084999),(1688,14429618323),(1689,32040187080486067940941890),(1690,1040453574143393927),(1691,71939609680763667063554182),(1692,391859898503315476),(1693,382835107062530056),(1694,2150158270771006118244577354039340),(1695,2535571103424878000936832075251758),(1696,468430991934488644),(1697,69521425955105633947943074),(1698,468418345805676589),(1699,887266306565677081),(1700,572014334193483838),(1701,563017030140862524),(1702,69825498677335),(1703,57177356402696),(1704,549493036447842323),(1705,1787996129121157170),(1706,122060220711091),(1707,57179235491845),(1708,310765968152494085),(1709,59380607877137),(1710,828761847977156744),(1711,81919186796597),(1712,1819521326512750642),(1713,382843355748802585),(1714,1783483730447704105),(1715,7342619381939397869702),(1716,999917878961963174),(1717,563017031013433421),(1718,75264118741675602070536359),(1719,5922721114836959459402475278508036),(1720,572014334193623102),(1721,104464947396761),(1722,972895731106242695),(1723,436895896656093206),(1724,68723637919792),(1725,12349513894),(1726,1842030525804879918),(1727,572013783833829438),(1728,53330475089945),(1729,2535563670948496279326199804018734),(1730,8389492795),(1731,688323377040990087714038759430),(1732,999917328065298598),(1733,7181500457),(1734,815249399357800509),(1735,140202162667718),(1736,468400752277356569),(1737,238717171012993045),(1738,14966071321),(1739,69827377856572),(1740,3837386685927330750489),(1741,4161241129),(1742,53330340872217),(1743,17614096554156082120614521895129235460),(1744,68723436593188),(1745,572024229798355023),(1746,1148555359906676799),(1747,25389988159855548839403526),(1748,68725584339012),(1749,25994340330651076257693700),(1750,468427692728123400),(1751,8523726907),(1752,229701174859841555),(1753,17614197983535865760865219207527497748),(1754,468418346275381273),(1755,3837206520499544596488),(1756,68726725271643),(1757,3468402264857574121497),(1758,123315045764145496331927584),(1759,15089828501747556081668),(1760,74961518347386873374245012),(1761,68726724976693),(1762,99517748944957),(1763,14610393324560650289196),(1764,68176901996568),(1765,12752167081),(1766,828732157404700766),(1767,7600954875861198512262),(1768,8389115949),(1769,123314344747336649186754592),(1770,60480119504941),(1771,1044962122311188615),(1772,1130504673486168158),(1773,9408974522153567109310),(1774,495453139857178701),(1775,47830903496711),(1776,307041169819187842248950194242),(1777,14905541229190247333937),(1778,468400752277233669),(1779,57180980633668),(1780,1819524075560099884),(1781,314468810091802611547632033836),(1782,1135008823070654488),(1783,1639378441399410732),(1784,262463237818372264576912883718),(1785,8117540287059636330629),(1786,891803995953307783),(1787,972861642084851847),(1788,7010591470821185478726),(1789,12148064409),(1790,139100368404504),(1791,7181320242),(1792,1144053405720756248),(1793,119688268305299409180672066),(1794,29140078370836),(1795,25692293401736050794225685),(1796,3136185196506557620230),(1797,891803995416363143),(1798,4021858607171692167176),(1799,108099036648620036),(1800,232759024658543926704322306069),(1801,21104009714348698306058638328865505342),(1802,69825297104943),(1803,53331011903495),(1804,468422194566078471),(1805,57177356279813),(1806,69825297096763),(1807,108099036849946628),(1808,20771337604794015717013025674131505193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610774,get4 s2610774 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610774 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa401186990f65 0x2ec083885b0d02 0xf7c1f2845f0a36 0x10ec2dd81830516) (w 0x1a443ff428b8836 0xf7c1ed89f685cf 0x43ed82e70d96 0x2ecc1de828b000a)) (q (w 0x60c20d84390876 0xa2e0db829b066e 0xa2c0db83371b91 0x32e41de89a68517) (w 0x16046b042e78306 0x1b6417346818c4e 0xa2c6ff83370306 0x10ec1de829b1766))) (q (q (w 0x1a42145c41b0872 0x11422f42e78d7e 0xdb434cc05d0ed2 0x454386cb0d22) (w 0x1b7e1958a688db3 0x1e8438dc5ef176e 0x1ffe17b88628ed3 0x38042f782731949)) (q (w 0x13c4254876913ef 0x60c20d843909de 0x235c26584cf0992 0xa6c19b828b09a2) (w 0x634537428b836e 0x37b414688fb03ce 0x1da6046879f1012 0x2dc348869b0539)))) (q (q (q (w 0x216c3f3845e853b 0x1f9e01381830836 0x32c3b48dfd0f29 0x285e53e87328ed3) (w 0x1b64365829d0fcd 0x60c20d802706aa 0xa744308436853b 0x6543ed4c3b84e6)) (q (w 0xb2c05c879b11f6 0x60c10487371bfe 0x317614e82098196 0x60c20d8d8b1875) (w 0xcdc3b484d709aa 0x1da614581b70536 0x309c277829d086d 0x17bc195864f0afe))) (q (q (w 0x132420d87a10f32 0x30ee26584d1099e 0x132c267841b18b9 0x13c44fb4c5d804e) (w 0x106c62e843709de 0x134446b8c3b09a2 0xa6c19b828b0ed2 0x15dc0d9428b836e)) (q (w 0x235e13985b08ed3 0x23da10cc08d0431 0x23438448f7811a 0x244e04689128e13) (w 0x267a484c08d1211 0x234470499f811a 0x220e046888291c3 0x2392191c08d0645))))) (q (q (q (q (w 0x23453d48e5811a 0x29be0468a6e93ef 0x3a3d6c08d0f59 0x23443a400f811a) (w 0x56046801490eb 0x243200cc08d0031 0x23463b490d811a 0x30ee0468c7294f7)) (q (w 0x8d258dc08d1635 0x23468c4235811a 0x31ce0468ce898bb 0x25fa63bc08d1a39) (w 0x234433497f811a 0x16c4121858e811b 0x60c55348678b4e 0x75c2fe828a994b))) (q (q (w 0x346656387fc99d3 0x67268ec1250e7d 0xb8c3524d61844a 0x1a2434782bd0b7e) (w 0x12346dc87851ac2 0xa2c16c8ac7053a 0x1f6c0028027086a 0x75c14d81b7150e)) (q (w 0xe245e842bd8836 0x2dc05c845f0b7e 0x6dc16c841b0fce 0xa74246802703ae) (w 0x75c16c81b70536 0x8243cc46a5857a 0x1a9470f83b08413 0x9c104829b057a)))) (q (q (q (w 0x106c0eb82d9036e 0x1a3c1ef8698857b 0x82433986770d56 0x60c002800101b6) (w 0x34cc5dd89a6800b 0x2a9c22f80b907be 0x361a05cc1831c3e 0x1a5434d86ad0cd2)) (q (w 0xc00f80250f66 0xe00281830172 0x2c5a05ccd6103b9 0x19dc3ed86b90d1e) (w 0x6dc20d80db154e 0x36e0eb82d90306 0x1fb2334c25f03b9 0x1c0a33bc795142e))) (q (q (w 0xb6414e468f801e 0xa6c26584cf036e 0x75c2558ce91a32 0x295a14ec41b186a) (w 0x9c15e80db016e 0x269a06dc41b086e 0x106c68a845f07be 0xa7416c8183036e)) (q (w 0x12bc0eb829b090a 0x121425780051c36 0x6dc14d841b01b6 0x363206dc1d705b2) (w 0x1e646ff8ac3050a 0xb6420d80db0e6e 0x32c0eb8ce9036e 0xaf66a986a281b7)))))) (q (q (q (q (q (w 0xc0028d1514ad 0x135414e85e312de 0x60c06d841b036e 0x386c0eb829b05b2) (w 0x29dc1978de48007 0xc2ae82091586 0x33a40db82d90836 0x5e2001c0db03ae)) (q (w 0x32e44d3400580d2 0xa6c5d982d90306 0xc21c84af196e 0x10ea06dc1d70836) (w 0x82620d80031aae 0x62617d83030311 0x89419f800503c5 0x624710860704d2))) (q (q (w 0x1a1c30785bf1a66 0x178c3e686930d3a 0x1b6410480db09ae 0x10ec16c8183036e) (w 0x12bc65b829b1766 0x75c20d80030872 0x2b0c1428dc48007 0xc39b87991bfe)) (q (w 0x33a40db82d90836 0xe0eb828b03ae 0x1600183370e4d 0x36e3d08ba30e7d) (w 0x62600c80150d1d 0x192a046c32b0119 0x6de195884f0b8a 0x213c5f18b7d02d5)))) (q (q (q (w 0x136a104c6d50656 0x1baa145c3970732 0x159214dc00f0032 0x106c3948797019e) (w 0x2b6c5d886a6853b 0xe66164800485b3 0x15ac2db81eb0a25 0x195a26dc60b0c12)) (q (w 0x2b74631460f8b9e 0x1a3e03f803a8d0f 0x345c1518c8117b1 0x182c30483bf0b6e) (w 0x1a663c487750602 0xb6419f82410675 0x5ec10442d98602 0x1ae6180860a8d4b))) (q (q (w 0x1b6630784c9036d 0x464335804308bd 0x106c0ba80cf1b7e 0x1f6e2db82a28f67) (w 0x1ca21ccc2cb0731 0xe7a3f3c73d118a 0x2b344b487b3076e 0x20ec20d8437004e)) (q (w 0x1b64627878a942f 0x20ec06580030732 0x2f8c0bb8720950f 0x1cfc40487a105b2) (w 0x132c50b80cb0db2 0x9c5438699099e 0x106c21b8acd1076 0x183c0c342d98006))))) (q (q (q (q (w 0x132439f87e70656 0x2a1c26784cb142e 0x1b2c1df86b8830f 0x1b6416c88090f42) (w 0x2a1c34c8187059e 0x20ec21b8acd004e 0xc20d84cf0996 0xb662a88c14830f)) (q (w 0x183e17c82ff0d4d 0x1a6647d81ad0f59 0x32c00187430f16 0x313c1cc828d1076) (w 0x1e5236cc83b0196 0x1cd2543c73301ae 0x65428d85130aa2 0x15ac15183df07ca))) (q (q (w 0x16cc35c8301134e 0x61c3f387290b6e 0x106c21b8353159a 0xe4a553c0050db2) (w 0xf7c1ed845f021e 0x2b340c38aa7134e 0xa2a553c83b0836 0x319414e828b8dca)) (q (w 0x36fc145429d86ca 0x1ae4394829d08be 0x2b340c38aa7077e 0x20ec20d8437004e) (w 0x1e5a145c0050db2 0xd9422c8c6514ae 0x914290429d8836 0x99c2ce8185067a)))) (q (q (q (w 0x1e6c46d83930b7e 0x43408781050cce 0x33c06b829d08be 0xa2c2468db90fce) (w 0x9c56d8acd000a 0x1b6441d841b086e 0xa2e3ed8608830b 0xefc3c28d2f000d)) (q (w 0x1dd414ec6b90602 0x1b640c2810b159a 0x61c41d841b086e 0x1a943d0448d8006) (w 0x20ec06586d90992 0xa740c2848d059e 0x10dc56681850216 0x1fac0c3841b1076))) (q (q (w 0x132c50b4185830e 0x2cc421c4187899e 0xa760c2841b0732 0x12360c8818d0565) (w 0x2f0a36ccc8302d5 0xcb45ba46e5865a 0x2a9e1968908942f 0x1c1258bc6e513ed)) (q (w 0x5bc0be84fd0822 0x8640458c6e8823 0x55c0a98133026a 0x285c2c8890919fa) (w 0x104436c87250bde 0x17bc264832b0c9e 0x1c32208c83b0196 0x5fc0b786d99316))))))) (q (q (q (q (q (q (w 0x2cc63ba88810412 0x2424007807f1685 0x31ec16787430dd6 0x2d0e1fd825b1056) (w 0xf400a83b5000d 0x10cc09881351686 0x193c1fd80cb08a6 0x1324195816702d6)) (q (w 0x2cc40bd84cb0bde 0x61c41d80cb0822 0x61e26480030b9e 0x1a92208ca871075) (w 0xbfc34146a5859e 0xc352877e9663 0x104441d80cb0992 0x61614e8185030e))) (q (q (w 0x61e167817b18f5 0x1e2c06d84390196 0x114c219829d030a 0x36e00185cf0836) (w 0x1ad20c2c0d50f65 0x1046189829d834e 0xcea3d9c39910ad 0x69c16c4b7585f6)) (q (w 0x29be5d48a6e96fb 0xca4191899f07cd 0x12ac25789a687cf 0x9dc4304bbb890a) (w 0x2f4604a80a89787 0x1f0a5ecc485134d 0x7246414c15830a 0x1ca46b9816b186b)))) (q (q (q (w 0x9dc386817d182a 0x17bc327857f0b5e 0x13bc395879f0656 0x36c26484cf0956) (w 0x1ecc00187750f1a 0x2f665ec80da98c7 0x32e61b28c650f61 0x192c674c32914f5)) (q (w 0x1ecc63187949a2b 0x146c0e487e28f67 0xa9414285bb188e 0x2eec1ef83e50602) (w 0x1eac3d98299150e 0x36c25580030efe 0x38407687009777 0x34be63287e298c7))) (q (q (w 0x1a94195886f18c5 0x12ac3bf8bbb059e 0x2eee06d84c90006 0x35c38dc71b0e79) (w 0x12a426784ef0992 0x1ecc06d86d1090a 0x13243e1871a9aa7 0x12a46a986d1099e)) (q (w 0x1ecc06d848509de 0xaa419a88608e37 0x1ce401180290236 0x1eac20d843b0e73) (w 0x36c38d8733150e 0x1c6e5dd87b30532 0xc7a104c2090f11 0xcfc2d782e10492))))) (q (q (q (q (w 0x8223d9c277135e 0x826085878919be 0x54c04281330431 0x1bba3e1c90902ae) (w 0x824437829501da 0x337c0bd832b109e 0x1c2a104c10b0f12 0x4c409a8b43011e)) (q (w 0x8d40b5864f0f66 0x173c3a1817b0656 0x2eec10486a50bde 0x60c267872b0d6e) (w 0x128427784f10216 0x10cc229800301b6 0x1c2a5a1c4c90e36 0xcac0b5808f0f66))) (q (q (w 0x193a3d9c17b0dd6 0xcac426816b186a 0x30d616785ef02f6 0x2d0c07080ed0f66) (w 0x1adc27884ef0412 0x60c267872b0006 0x2eec38d80db0216 0x320c31c42098992)) (q (w 0x2d0e2648c348f67 0x1fac001877f0e36 0x66a104cbbb0412 0x181c32c82250d12) (w 0xa9415485b70052 0x35c08281031ac6 0x319439a471b8006 0x30d6243865e9777)))) (q (q (q (w 0x354e19383210431 0x14840da82c51752 0xf7c1f28c3f0fee 0x2f646abc28d0ee6) (w 0xc3c587a10732 0x36c25584af0f82 0x31943fb4d878412 0x2f6438d83b09b1b)) (q (w 0x12bc25587c10836 0x361c104830101b6 0x379c61a845e8763 0xec44d383df07b6) (w 0x121420d8d870602 0x36c25584af0f82 0x305439543b18412 0xef421d471b899e))) (q (q (w 0x22246ab80cb0d5e 0x1e2c06d84850836 0xec440487c10006 0x1cfc38d83990412) (w 0x2f6606d82090f82 0x1f0438d83b10e71 0x35c21d820901b6 0x1cfc5ec87a10836)) (q (w 0x1cc40e40db8412 0x5ec07680e10de2 0x173c2298433030e 0xc3c580db059e) (w 0x36ec42d40db8412 0x116c27c8027008e 0x20ec05b8437159a 0x10ea0c3c41b1036)))))) (q (q (q (q (q (w 0x106c0c28dbf1ab2 0x1ca4208873c830b 0xf643954209800a 0x5d40c2c18509f6) (w 0x206c22d83450412 0x36c20d81870956 0x32dc4c98e088413 0x206c20d845b008e)) (q (w 0x11c704883a8763 0xb9440d841b08b6 0x106c22d80470da2 0x36c10483b11036) (w 0x5d40c28ba28763 0x206c368845b0762 0x61606d841b0412 0x372a104c4ab05c9))) (q (q (w 0x1dbc3cf80ef07ce 0x1dd2172c8810f12 0xc544dc43b19986 0x10443a3808d07cf) (w 0x67c35a471b8bde 0xb9438d83b08e73 0x26402a42e59102 0x341431041c38386)) (q (w 0x128425582e48763 0xc0c280db030e 0x1c6e2758b6685cb 0x21340db85c50392) (w 0x82240ec32b109e 0x106c22d881b008e 0x60c06d818705ca 0x25aa0c2c1850216)))) (q (q (q (w 0x32c63d418782ee 0x8bc311420982f6 0x2b36098823485cb 0x2d9e07380f90dfd) (w 0x2f6627184eb19f1 0x34ba60ac7b108b5 0x106c22d836506d6 0x614001877f01b6)) (q (w 0x30d60858e08830b 0xa9421d82890911 0xc0461a87850836 0x30d62bd86208f0b) (w 0x306a63dc4e319f1 0x60c3c24d578afe 0xa6a3c2c0470216 0xdac6c6429b802a))) (q (q (w 0x16142d74d5986ca 0xc6ac878a9b0f 0x36c0c2841b08b6 0x6161468c3e81b7) (w 0x28ee4848a3b0431 0x363661f85c90ef1 0x326c6df83d9073d 0x43406a84fb1532)) (q (w 0xafa6dcc34509a2 0xc640b54dbb8b92 0x37260da8b7e9b8b 0x244a6fec2f50431) (w 0x1407780030e86 0x347e1ab8d1e9bff 0x1400188811bfd 0x267c6a98b609bff))))) (q (q (q (q (w 0x33c06a866a96c3 0x23946a9888a9c03 0x1c9439e883103ce 0x22243fa4e1b851a) (w 0x313c6ff4889830a 0xa341cc88649c43 0x41468f4e2396ce 0x13547118d390206)) (q (w 0x32c21d834309ae 0x37fc71080db0836 0x388e2c4862e9a73 0xe42566c0171599) (w 0x38961b6845f007e 0x35ca713c3271115 0x67c6a94e299aa6 0x3882715c8e50d6a))) (q (q (w 0x34e669c8e2181de 0xc7433f8e0311b5 0x2ba42f18819020e 0x106c22d8047068a) (w 0x36fa083c0db1036 0x41c253839f01aa 0x116c1a285e312de 0x106c21d80b7086e)) (q (w 0x2222083c0db1036 0x106c1cc843b0196 0x1cd41cc81849113 0xdac0838888830b) (w 0x36c20d8d1108b6 0x1e6c1578cd4820f 0x40c1ab84891b7e 0x37fc1b58185020e)))) (q (q (q (w 0x116c023834515d2 0x36c69c881b0836 0x13443ca41079c42 0x1eda0c2c0db020e) (w 0x339a1ccc57f19ce 0x1dd2244cc651426 0x106c22d81071972 0x1b2083c003030a)) (q (w 0xee433783951786 0x364003865d095e 0x389421d80d701a2 0x41c001841b0da2) (w 0x10dc06d84d509a2 0x32c65a40078836 0x1e6e11282a2830b 0x2226317859f0671))) (q (q (w 0xc0430382f31bd2 0x25dc10c48db8bc6 0xc646fc4bc39aa6 0x33565658338996b) (w 0x178c4b786cb11b5 0xd0c26b84d5020e 0x37824b7c0db000e 0x13441a184d709aa)) (q (w 0x82441d4d3981b6 0x10cc167896f1a72 0x25be00385cf08a6 0xaa411280290335) (w 0x16a26fcc3010c0e 0x10d46fc4dff8b12 0x178c1a187cd0d26 0xc06d8107000e)))))))) (q (q (q (q (q (q (q (w 0x1f345d187e68f9b 0x178c2fe896f0532 0x1f3620d810701b6 0x1e3e68d39000d) (w 0x1c20d8ba30e65 0x41c06d84d112de 0x354c48483b0800f 0x17042e482c7064e)) (q (w 0x1344003877e8763 0x380a003c0db0006 0x10dc06880d912da 0x1a346fc47cd8876) (w 0x1f342f184351c06 0x116c0238a2707c2 0x338a1f0c41b0da2 0x31e470e80d101b2))) (q (q (w 0x9241f088b10872 0x206c22d8a27008e 0x106c2f188190da2 0x1c08380db0006) (w 0x64461f875e87c3 0x116c06b8e068f9b 0x106c368881b0876 0xaf23f3c007020e)) (q (w 0x197c42d82ff0512 0x384c25a831d0bd2 0x11c1de83430836 0xaf61b5835715d2) (w 0x12d615482250b61 0x46c1ce83310666 0xe2470982bd0206 0xd0c06d8357070e)))) (q (q (q (w 0x116c02383bd086a 0x41c003881b0836 0xa240cd82a6857b 0x197c42d869305fe) (w 0x41c00182bd0e56 0x206c02384350686 0x116c06d8d1106ae 0xf8415ec0070836)) (q (w 0x2eea1cec10b0fce 0xdac69784a30f6a 0x106c22d8d1106ca 0x1f9c1de834306ae) (w 0x36e06d8007073a 0x2e8c0038e111035 0x41c06d841b0872 0xaf4704843a81b7))) (q (q (w 0x1419b81070f0a 0x206c20d845b008e 0x10e2002c00701b6 0xcdc08380051c12) (w 0x206c20d845b008e 0x66a002c00701b6 0x1e15382a50446 0x1fba06dc3b90719)) (q (w 0x15740da81c90a3a 0x1f9400241078abe 0xcde6238800857b 0x41c14282bd09a2) (w 0x15842df80030f06 0xaf6002855f0836 0x41c15e862d066d 0x158420d85bf050a))))) (q (q (q (q (w 0x143c1855f0aba 0x261c3b540038006 0x2d82002c18d0e8e 0x41e14682b103ce) (w 0x1e5c65c87b70a41 0x14ca15ec1b50392 0xe762a98337997a 0x32c00281070f29)) (q (w 0x32aa1dcc4d10006 0xea1f0c45308fa 0xf8232fc5130d9a 0x1e8435283e18866) (w 0x1408380030f3a 0x32c1dc84c90006 0x2f8c467870c800b 0xee612c8a12820f))) (q (q (w 0x36e422d46a5858a 0x41a3c2c41b1036 0x1e540658be312f6 0x14693879d07c2) (w 0x267c39c40058006 0x35ea083c3271aa6 0x39c07c87bb038e 0x29a21f0c003189e)) (q (w 0x106c52b47398992 0xb0c0c781068f6b 0x41e1f0828d1216 0x2b521f0c6511089) (w 0x5ec36a47e78ca2 0x20b41dc87788dab 0xb0c2e482c50aa6 0x206e64c82c48773)))) (q (q (q (w 0x1e52422c32714f5 0x18941dc8797171e 0x216e00181070f3a 0x41c42d884d0f41) (w 0x216c08382bc90b7 0x216e2558438857b 0x1d843ca86510f3e 0xc3ce841b0aaa)) (q (w 0x41c00282bd0f42 0x41e0d18920800b 0x1416882c90f39 0x245454540058006) (w 0x5dc4c542bd8432 0x25ee271876692df 0x2ada4c5c8b1100d 0x16045124a7b80e2))) (q (q (w 0x2ade2bb82189517 0x2d8603c80730ddd 0x2e8e2878cad0a19 0x32b25ddc90506c5) (w 0x31e6287850d006e 0xadc147819f0431 0x9ec53d4c998562 0x32ae2b68d3e94f7)) (q (w 0x12ac656c41b086d 0x16c41ee85a89973 0x32f618482b487bb 0x193a671c30f0569) (w 0x1d9c2758d118b2e 0x2382693c5cb1352 0xd945394d2f86c6 0x34e62c8876694e7)))))) (q (q (q (q (q (w 0x33524bdc4eb12f5 0x99c6ff4cd5863a 0x36e60e483b89a7f 0x193a6fcc5911269) (w 0x7f26ffc16b1906 0x1eea703c1a311fe 0x306c38e4e118262 0x2272709c055011e)) (q (w 0x21547044e218052 0x31766a98c5c90ab 0x1c72704cd1f0875 0x5ec093807b12de) (w 0x1fa4229843308f6 0x1cec4e980cb0006 0x1fa44c983010956 0x38b60028003100a))) (q (q (w 0x20b2717c4ab1171 0x72461f82c50c7a 0x38ce508834c9c63 0x159a718c5531c61) (w 0x1e4471456782f6 0x143c286834b079a 0x213c4d285c9052a 0x194c451808d0346)) (q (w 0x11f471682d10aaa 0x155466484530866 0x161c34148e39c5a 0x12bc25386829c6b) (w 0x38e62aa8cd09c6f 0x25da71dc0030fd1 0x83440e4325864a 0x273a40ec2cf011a)))) (q (q (q (w 0xc9c163497782e2 0x38f60e48489139f 0x238e71688e3199d 0x18da716c13502a1) (w 0x202c3fa4e3f8656 0x68c13d81f89c83 0xb12714c07b1c52 0x390e673848904b2)) (q (w 0x106c40587f30392 0xc3f484d10c4a 0x213c14a88ba9c8b 0x11ec722880702f6) (w 0xc39d84530866 0x39162f48a009177 0x17040834e4789aa 0x31ce3108c731c93))) (q (q (w 0x1d9a4d7c177135d 0x22ea725c6210aea 0x22ee001873b059e 0x393613d82790431) (w 0xcc43548cf51ba5 0x378421c4cf585fe 0x106c7044dd38876 0x13546e94de18206)) (q (w 0x20440024dd389ae 0x204671d88bb02ea 0x20446f0c1051bc1 0x1ee471d84cf0996) (w 0x1445d80d70006 0x382619785ae9023 0x106c08d838908b5 0x106c06b81750876))))) (q (q (q (q (w 0x22ec4088e3b1c9f 0xbdc0ab4811800a 0x134456a88069177 0x287c1614e3b8992) (w 0x160449085c909fe 0x36e462e87e30346 0x1fb43ad82d10aaa 0x287e40888e30ca2)) (q (w 0x144c63984c506c5 0x68c2bb8567062a 0x10cc39f8c5d0aaa 0x134432882d10ee6) (w 0x20440028d771ca3 0x133c6f08a1f11c6 0x134432887c10996 0x204450f8e5101ae))) (q (q (w 0xe4a6bbc00511c6 0xb446dc4de1881a 0x39460d189a49b73 0x11f43838c210e69) (w 0x233c38c4c2188a6 0x36e46bb8a1f17c6 0x204416888e30ca2 0x4b42e88e509ca7)) (q (w 0x394c07086fd00e6 0x31740bd85670816 0x287c32887cd1b72 0x202c40888e305a2) (w 0xb446108d770836 0x287c408841b0866 0x2f8c46787208f9b 0x102c16d8d770196)))) (q (q (q (w 0x20444718651143e 0x15542bb8c72919f 0x317441d83150942 0x1cfc16d8773119e) (w 0x204447186510f9a 0x233e2198e388f9b 0x1f3408588e388a6 0x101c35747cd9022)) (q (w 0x287e13b8a608d5f 0x30863e68ccf1021 0x187a639c3350b61 0x15544474ccf9212) (w 0x21b643682a49aef 0x33f42bb84eb13ed 0x17bc484861f0c3a 0x2c745c54e398e4a))) (q (q (w 0x394650687e2963b 0x294a729c0511269 0xfe45424e55881a 0x202a542c5ef0c92) (w 0x1c1c3ca4e578992 0x171c4e44e598f2e 0x142a4e4c3510b92 0x4c42bb892115e2)) (q (w 0xfec1fc885f1786 0x396e281854f0b2a 0x166c49a82551409 0x1a945cf4e5b9cb6) (w 0x2812352ce5b03a6 0x347a72dc365036a 0x95416243438686 0x34ee0358d3a9a3f))))))) (q (q (q (q (q (q (w 0x26166a988e51309 0x297c6a988e5136d 0x1fba4dbc2cd1216 0x28e410c4e5d8e0e) (w 0xa1453589b09473 0x397e11781b294d7 0x1a0a730c25b1179 0x1da42874e638b12)) (q (w 0x15243c547698a16 0x399e2c985309ccb 0x286a734c5490e4d 0x73c51c4e6b849e) (w 0x39842994a39858e 0xa4c15c882d0432 0x31843068a391cc3 0x25fc7334e6d8a06))) (q (q (w 0x6d43344e678432 0x39be25e861e8cd3 0x127a51ccd531471 0x1d2410c449f8276) (w 0x3184114850c8e93 0x17c425e86209ce3 0x1764169847c9ce7 0xb4c2ee45d98bb6)) (q (w 0x2bde6a98af69ceb 0x2c762e085e11639 0x2b5273bc5990cc1 0x354c3844e798992) (w 0x354c2e48e609cf7 0xb4c0964e619cf6 0x1940b8811a9cfb 0x39fe169812880cb)))) (q (q (q (w 0x2ada71ac5891c69 0x24245974ab78be6 0xcb4740c9f70aee 0x2f6456a4e8397ca) (w 0x15dc6a987489d0b 0x15d464547498c42 0x3a1e271829a9917 0x3a2630d85c118c1)) (q (w 0x1d3a745c53f14cd 0xc7467a4e8d863a 0x33d617c86d109a2 0x462747c3bb0de5) (w 0x5d4579405980b2 0x3a4e6148ba09d23 0x198274ac40b0a96 0x1fdc3af8b2f154e))) (q (q (w 0x16bc2b5857f1722 0x102c1398e950b62 0x239c5974aa78a96 0xc542bb8b2e9d2f) (w 0x17662a785d89d33 0x176274dcc2911a5 0x217a2ecc4530866 0x12c04d8d1d028e)) (q (w 0x13141618aaf03aa 0x18743118e730b8a 0xb4c5368bc30aee 0x1cfc0bd87730992) (w 0x347453689089a3b 0x256439f817b05a6 0x13243b987f706d6 0x102c2a584c91d36))))) (q (q (q (q (w 0x39ba553caa70bb2 0x16442c9829b1212 0x17bc3a18ba11916 0x39ce14386829a3b) (w 0x106c68e880b0f01 0x34742648e829a3b 0x2a9e55387430f16 0xd8c6054d1d8fda)) (q (w 0x153c0c8800d1772 0x24247378cf89d07 0x16442f78c8b1d06 0x153c2818b630b26) (w 0x3a0e68e8aa70866 0x242430f8ab70c45 0x39de5428e76956f 0x234c5a285971d01))) (q (q (w 0x1d6c3f1880b0992 0x3a0c68e85ef0836 0x15ac46b4aa7954e 0x1c1c74887349a3b) (w 0x152c68e861a9d03 0x3a0c2e28b8c9d07 0x1c1c250875f156e 0x106c740883b0816)) (q (w 0x374c4054b8d8bb2 0x1f942ec8dd38fc6 0x2a9c2fe8b8d0f56 0x15ec3114b8d8836) (w 0x273a740c9090432 0x2eec3b44e9d839e 0x1da25ddc00d031a 0xb944904e9f86c6)))) (q (q (q (w 0x6d44a942e58aee 0x4ac1b688c69d43 0x12a425183e3073e 0x35c0c1841b1a9a) (w 0x3a8e2a58273151a 0x152c06b88550f69 0x1f8c3dac58106d6 0x2e3455385d91d46)) (q (w 0x2e3631585ae90ab 0x1dfa752c60f0671 0x106c2ec87810e0e 0x1fda2eccaa710aa) (w 0xd941b581b5140a 0x2156139895912a6 0x2a9e3288e930fd9 0xe342d883550de5))) (q (q (w 0xb4c5368bc30436 0x132426784cb02f6 0x2a9c3fb836b1722 0x1f043b988550e7e) (w 0x17f420582730a96 0x1a9242ac6510fda 0x1a9622982d302f6 0x33ca553cde90671)) (q (w 0x3a9e1398e938a96 0x183c70286cb154d 0x15742c485870d96 0x20ec25484a31d4e) (w 0x46a553c2730da2 0x1854018803517c2 0x2e5428787690c2e 0x153c035843b06a6)))))) (q (q (q (q (q (w 0x15ac1c24be18a06 0x9cc2a5841b0b52 0x2f0c0d78920870b 0x22f409882510752) (w 0x14c3ad817b10be 0x14c49a83f707e6 0x3aa62bf852f0a62 0x140c5f08733070a)) (q (w 0x2a9c32884530a9e 0x18da1c2c41b10aa 0x2f866a982190526 0x1eac3f283851ba5) (w 0x21542fe841b154e 0x1bcc10d8c60870b 0x309c2d484070ad6 0x17f4553c2730a96))) (q (q (w 0x374e1f180d70306 0x15fc297836508b5 0x140c20d8dd31d57 0x374c7558c749ba7) (w 0x202c3f1854f0a06 0x2a9a6e9cea30836 0x60c2fe854f0a06 0x374c26a83e301ae)) (q (w 0x3aa42ec8855070a 0x1ed43f1854f0a06 0x21541c28ea3150e 0xe162ec865108a6) (w 0x1dfc5d087430d49 0x1ed6133860e8d4b 0x1c9c38386a50f01 0x19443c5841b123a)))) (q (q (q (w 0xe161c285d90efe 0x164c3a389091d2d 0x3a6a2ecc2731742 0x1e842a58c150992) (w 0x152c2ec46a58816 0x106c352840b0f42 0x17661c287750f2a 0x2e84352c57f19e5)) (q (w 0x152c72c827310ab 0x1dd42ec87950836 0x164c50d4385870a 0x25ec2c888688bb3) (w 0x17bc25e84c50ece 0x185c18a8c60954f 0x374e1958dfe982b 0x2bda72cc1970545))) (q (q (w 0x140c1728ab71cc2 0x26d607689b495ef 0x285a730c33109f1 0x18842ba874912f6) (w 0x3a5e55385ef0ed6 0x2421d81b3141d 0x14dc30b83f3126a 0x164c0e7864f0cc2)) (q (w 0x3a5c18a89090646 0x140c2f7876b08a6 0xe1440383850836 0x13240bd8dd2941f) (w 0x17bc7488b910e76 0x201c50787e90fe6 0x18ca507c3850f0e 0x33d425484a31cc6))))) (q (q (q (q (w 0xbfc1f184d11076 0x17146ec4cf585f2 0x283c67a87e89bb3 0xe143ce87f90f72) (w 0x31c24d843099eb 0x3a0c2e28e9c818f 0x20ec32a84a1156e 0x1fa4312876b0816)) (q (w 0x126e1c28787141e 0xa4c48b80c705e9 0x3a0e02e81e085eb 0x1b2c6cd8e051bd1) (w 0x202c26a843b06aa 0xf8c67a849b0fe6 0x1ee43fc841b141e 0x126e1c287870f3a))) (q (q (w 0xa0226ac06f0f75 0x144093825d0302 0xfcc49a8d2b08f6 0x164c0e7864f1412) (w 0xc5418689090646 0x10cc2818e970bde 0x1cec065876b08a6 0x1e7424d880701ae)) (q (w 0x132436f4a0f870a 0x1fa42a58b9119e6 0x283c3f985ef04e6 0x283e1c28787100e) (w 0x27404c825b1a6d 0x31660788c5899eb 0x1efa547c4df151d 0xa3468d47bf851a)))) (q (q (q (w 0x34ae167886e9a37 0x33624d2c2cf1349 0x15246c54cd9859e 0xd1e1a388d89a6f) (w 0x23246cc53b14cd 0x267c15e408d859e 0x299e1688e30857b 0x244a59acb351931)) (q (w 0xd24699448d891a 0x34ce1648e1a9933 0x32aa6c5c2cf1c51 0x94c67a4cab8ab6) (w 0x8d60bd823499eb 0x2182693c5c51a4d 0x130c5c44861951a 0x2e2618980fd056e))) (q (q (w 0x326253dc17d14f5 0x3845664c998abe 0x349e1968d26959b 0xec23a4c9090e91) (w 0x156c5c343b18326 0x386e0d68d52970f 0xb0c485818f1309 0xe1414682cd14be)) (q (w 0x101c0318cfa870b 0x33ee74785ae930b 0x3342714c20d0e91 0x862718c4530866) (w 0x1d242e085f3020e 0x14f46dc87f69d1f 0xb446bb88011842 0x19c08d4e97870a))))))))) (q (q (q (q (q (q (q (q (w 0x8347474e9b82e2 0x155441d84a118ba 0x14f43128db90ebe 0x1f946dc8e5c9077) (w 0x189420d883b1842 0xb1a41dc3851d2e 0x2a9c7474db98b8a 0x2a9e29c876b0bb2)) (q (w 0x2a9c72ec53d0fe5 0x2a9e3fc8811100e 0x1fa455384d11c9d 0x20ec39d849b0f3a) (w 0x140c0838e7a954f 0x2a9c3b582cf1cba 0x1fe424d88110a72 0xf8c341449b9076))) (q (q (w 0x1fa4748873a9023 0x330c24d4aa79076 0x1e1c208849a9c9f 0x104641d8e4f154e) (w 0x2f0a24dc2270b51 0xe4241dcd5314b6 0x26162a5838d130a 0x1cea553c13502cd)) (q (w 0x13443fc84110f0a 0x1044751879c8f0b 0x201c3c28cc30f0e 0x283a1c2c3850fd2) (w 0x1e161c286251052 0x1cec1468965188d 0x1e1c1c28625141e 0xcb468848298f0a)))) (q (q (q (w 0xa3434c496589d6 0x49a34cc76b0596 0x1a644144d1180ea 0x189450784110196) (w 0x2d8a1c2c785070a 0x1a66281854f0b22 0x1e16139854b03c5 0xe12414c2931c99)) (q (w 0x32fc1ce48e391c6 0x114c281817b0392 0xe1447182db0196 0x27240834a0f8822) (w 0x1d7c36a8c5d0ace 0xb6c20880cb141e 0x238e29e838511c6 0x30843f284d115cd))) (q (q (w 0x272429c88e29393 0x1aa2471ce97070a 0x2cd24e4c26f04ce 0x114c1044a0f91ca) (w 0x82606b873b0866 0x35c39d82cf0709 0x82447184110f3a 0x313c47184110f3a)) (q (w 0x8261c284110196 0x1f8a1c2c5951269 0x1cd2208c77f0a86 0x1dfa471c7270a86) (w 0xcc44c64b358a92 0x30861e18362931b 0x824627c5470005 0x32fe2e482c08413))))) (q (q (q (q (w 0x393e50d82590e11 0x15fc16383190c65 0xd9429985350b92 0x32fa29ac4d1118e) (w 0x15043cb4e5d859e 0x3a8e2e0861e9d2f 0x3aa62e482931ccd 0x3a3a755c2590911)) (q (w 0x1c9467e873f0bb2 0x3ab66328ce707ea 0x1052757c289054d 0x1d6c36e8e851212) (w 0x1040df4e858ca2 0x256472d89528083 0x153c57b4e5b84e6 0x354c73687089d63))) (q (q (w 0x36440ca89211cdb 0x153c281845305ee 0x39b2759c75b02de 0x65428689210c2e) (w 0x130c7588eb30552 0x152c2a785030eb6 0x9cc57987c702de 0x3a4474284530412)) (q (w 0x39b621389168c2f 0x185c742ce910fd1 0x114c33184fa8c2f 0x12fc14d4eb382ea) (w 0x39b414d4eb58972 0x186c17285750432 0x176434c86511d6a 0x1dfc2058eb30bde)))) (q (q (q (w 0x1e1c3a1877b0a9e 0x185e28182090c2e 0x1e743ba8e5b0f29 0x152c35246178c2e) (w 0x1c9c74a87329cdb 0x21fa30bc6170e76 0x24da759c0e90852 0xd42284eb78942)) (q (w 0x376275cc361138a 0x39e43c54ebb89a2 0x3af649984f91cf3 0x1e3e2f7878f1071) (w 0x1e3c3c58ebb1919 0x1d0c73d8ebd0942 0x185c2e782dd15e6 0x3af63358402991b))) (q (q (w 0x3af2646c1751919 0x13f402f81030996 0xb5408d811509f2 0x130c10487a30f96) (w 0x17143a44ebd8942 0xb04760c20d1d7f 0x173c16e88030e12 0x3b0e17b892e9007)) (q (w 0xb042e285770c42 0x3b1e19586549d8b 0x323475e8e7b1d8a 0x185c2e782dd1146) (w 0x824261877a9d7b 0x1d0c7608e7a9d8b 0x3b0442786549d83 0xb7475e8ec50b9e)))))) (q (q (q (q (q (w 0x5d430b85cf191a 0x186c11b8e7a991b 0x128432a87250c3e 0x1cfc2688ebb09f2) (w 0x15dc3844ebb8b9e 0xcf417b8319101e 0x3aec2f78273067e 0x3aee104872f0e4e)) (q (w 0x1bfc0e98ebf0585 0xc544ed815701f6 0x1c1410680850986 0x3aec0b781771cf6) (w 0xb74104872f0e4a 0x73c10c4ebb8b9e 0x185c6468eba9d7b 0x2c3e1308b0e991b))) (q (q (w 0x1ed619d87b50679 0x73c55b4ebb9bd2 0x130c1068ab69d7f 0xb743e388a31cf6) (w 0x3b1c4014ec18b9e 0x3b043e385cf0986 0x185e30b8209191a 0x55a401c8a31cf5)) (q (w 0x5aa646c07f01f6 0xd6c2884e7b812e 0x154c6684ec18aea 0x334610484530f9e) (w 0xee2762c5530ec1 0x3b260e482d114ce 0x201a71dcec51c75 0x30fc18c82d10c62)))) (q (q (q (w 0x17842e281c91b72 0x30fe30f8e3b0bde 0x25ec32789a91a71 0x195269cc57b0caa) (w 0x34e410c8ec11a4e 0xa4c31082a7032a 0x36e414285c90b96 0x724763876b058e)) (q (w 0x285c3a44d27987e 0x349a71dc4c91a73 0x33442618c3f1d92 0x12fc3b34c3f8c2e) (w 0x27341634cd18972 0x7240ba82a5050a 0x93612682189a4f 0x185c61f82f71a4d))) (q (q (w 0xb4444783b8987f 0x72461f87e90aa6 0x22ac3d043b98c2e 0x154c1688175111e) (w 0x185c1dc879d0f2a 0x1de474e8a128773 0x187c75185c50a62 0x3312693c1c9187f)) (q (w 0xc745984cc58392 0x108441182a515da 0x2ba464d85bd0b6a 0x13e2598c4d10a6a) (w 0x311c264828510da 0x2cc43e985ef15aa 0x1f2c3c887c702ea 0x2d62436c2090f46))))) (q (q (q (q (w 0x2cc619f811b04be 0x33340e484c3187d 0x24225acc1c910da 0x5d43ad8c3f9d3a) (w 0xaa414281951662 0x7245ac82f7054a 0x2d6627181889663 0x20e2751c26f1bd1)) (q (w 0x138c0c484bf0aea 0x24743d08ad509d6 0x7244368b310f2a 0xa4c0838e6690db) (w 0x72462381910b92 0x140c0d489c495ab 0x173c56a86549663 0xee630b83b910da))) (q (q (w 0xc642bf882d058d 0x14d42da88230c5a 0x3aac673453589a2 0xcec751833e90db) (w 0x185c2a883b895ab 0x2b54102860e8773 0x3a8e3338ad59d76 0x3aae1918293058d)) (q (w 0x3aee0e485510a69 0x30b617b83351859 0x3ab2763c2870549 0x185c3998ebb0aa2) (w 0x28ac22d43b98772 0x185e31988230afe 0x272a515c0e90e05 0x87419f4ead81d2)))) (q (q (q (w 0x235a75dc2ff0552 0x130c6674ecb8816 0x14da766c6dd199f 0x151c2d34ecf8b2a) (w 0x349c4e38af69da3 0x339c244886d04b6 0x13243ad84c30aa2 0x36e2436c62508a6)) (q (w 0x214a4e3c5e11602 0x319467383650afe 0x9c40f1485390da 0x187c18a880290db) (w 0x5400c834a95ef 0xece1b0835b0766 0x27f443f81b5112d 0x32c59a827308fe))) (q (q (w 0x214c16e877f0fd2 0x8243e383b908a6 0x2c060e4853490a7 0x214a57bc9c715ed) (w 0x4347514853923a 0x349e06680d3020a 0x19521c2c3850a65 0x27ea429c8530c4a)) (q (w 0x1ac2a58a8108fe 0x3a8e48e879493f7 0x1d8202cc10500b1 0x214c764c5531d92) (w 0x1d6c0b78eb09da7 0x364e6c981e29d63 0x10642e38a3508bd 0x73c53685d510fe))))))) (q (q (q (q (q (q (w 0x5c475887170f86 0x114c035811902de 0x132406584c30eb6 0x118251ac54f0c4a) (w 0x153c51a885114e6 0x1eac69383b890a3 0xee43bf88510fca 0x22aa428ced310a6)) (q (w 0x130c3a44a35821a 0x14d458e818f039e 0x214442984d10a9e 0x214610487c68a6b) (w 0x1dec4288a351911 0x3b4c1dc85350412 0x21467378c568a6b 0x3a8a429c54b1b69))) (q (q (w 0xc6c58545358a6a 0xb7251ac33f0676 0x172c1608c470392 0x29ce23f887f0656) (w 0xee406584530fda 0x2c7610487c70a6a 0x219a62bc5ef1d99 0x117449b86f70da6)) (q (w 0x43c089865d0cd6 0xd4c5408cff1c4a 0x11fc43f84510832 0x32c22985470816) (w 0x1f0426180cd01a6 0xee429a8515100e 0x114c5394867963a 0x219e1dc88670196)))) (q (q (q (w 0x9e404a832d04b9 0x5f43e18593038a 0x32261398d9294e7 0x1c4a693c57b0431) (w 0x132453988691aae 0x5d44c4892d0942 0x355e2a385ef0ea6 0xd641df82470ff5)) (q (w 0x196432e86bb0dee 0x25646da836706da 0x151c6ab877b00d6 0x1f4c3d185150816) (w 0x33406980cb0412 0x14d410488670f9e 0x3222123cb1d0772 0xefe2a5806b02ea))) (q (q (w 0x91c3f68ec90f16 0x315a3fdc5350772 0x13ac46948678eb6 0xefc3a14b1d8b22) (w 0x4c0c78193073a 0x1944433845318ae 0xe7612383b90ff6 0x2c74484841510a1)) (q (w 0x19442f787530dba 0x14d4104839d0fa6 0x12fc0c44247848e 0x1dd4539870c873b) (w 0x17bc2a389fb194e 0x1e7426187470f2a 0x1e441dc80cb08a6 0x91c29a87a10412))))) (q (q (q (q (w 0x138c2ba8188877f 0x17f4420878f13ee 0xe723fdc7a10e8e 0x1b743fd839d8972) (w 0x1e8432885cf163a 0x14d41238791077e 0xefe39982478412 0x60c32c867301b9)) (q (w 0x16bc2b88dc68a6b 0x26746b284070b62 0x2dc00f85348ce7 0x10641a9845d1502) (w 0x1ea4225845106da 0x102c23f8d4d0942 0x1cbc06584530a8e 0x1cfc1df84d10e76))) (q (q (w 0xefe12382090772 0x2c0236ec17d0f85 0x252a3e1c7330aa6 0x17423087fb808a) (w 0x108c22e436d86da 0x3792428c5351c3e 0xdb442848678a96 0x27ee139886709a2)) (q (w 0x1ccc3e187270412 0x91c1dc83bf0e7e 0x109c4b283b2877f 0x130c43f84510dba) (w 0x151c23f8ca70e0a 0x824397872508a6 0x32c39d87330bde 0xee612383bf0772)))) (q (q (q (w 0xefc328872518ad 0x91c104872f0772 0xee61fe88d6848f 0x1f0e7028e8d0671) (w 0x1c2a43fc0f1048d 0x36e2539c27304ee 0x2c0630f8ab7064e 0x14dc09a83f909d9)) (q (w 0x33d445e885d02d6 0x2c0418a89091aa6 0x2c7675f8b018762 0x1d6c22984c302f6) (w 0x21fe43f82470caa 0xdec29b83fb00a9 0x39407a87009913 0x359604780aa9aaf))) (q (q (w 0x23c2562c5c31589 0x21fe123887f0a9e 0x187c4e3818f1d7d 0x2bda4e3c4d10986) (w 0x2c0257bc97f059e 0x1d0c58e4b01839e 0x271c186831515ee 0x130c07884d108a6)) (q (w 0x16e422d430d8caa 0x2bde21385cc938f 0x30ca58ec5ef19d1 0x110c2894c3385b6) (w 0x371e2a88e6699d3 0x1e0270fc4791ce9 0x202a712c54b0a7a 0x1a44364e6f8842)))))) (q (q (q (q (q (w 0x3a366f2885090db 0x1ea2758c5c30c39 0x315c3c0840b06d6 0x1d0c3c5872701e2) (w 0x2f362b58bcc98af 0x1bcc34182490b51 0x2e962db8ba49d7f 0x3b3650085b51015)) (q (w 0x24bc4558e791259 0x13245e64e7985ee 0x1e2c62b8839163a 0x2c7626187430816) (w 0x13441868ecd0f01 0x1c9c2a38b1d0c4a 0x15fc330430d8b9e 0x2c7641c856b0b52))) (q (q (w 0x8f41b68e8d1be1 0x82458e8773156e 0x130c1398a8d0306 0x9cc2a483390632) (w 0x2c762618b1c979b 0xce418c8bcd0f42 0x18e25e6c2730a92 0x1c842618ab7012a)) (q (w 0x309c2bf864d0ee6 0x5d45e684c909e6 0x152419c831902ee 0x1cfa5e6c2f704e6) (w 0xc640ba8bcd163a 0xbdc13985490672 0x27ec3e14b1d8e82 0x1344139818306da)))) (q (q (q (w 0x152458e8a8d0412 0x5bc0ba830d04e6 0x1eda1b6c2f71cf2 0x24242618cf31602) (w 0x114c1b6874710fa 0x152458e86250412 0x5bc0ba830d04e6 0x1cd21b6c7411cf2)) (q (w 0x1d041df82dd1b9a 0x2c7431284d106da 0x5bc0ba830d0a92 0x1e2a1b6c5cf1cf2) (w 0x92410543bf999a 0x188c2b58eca8f87 0xdb41df84c313f7 0x5d418643bf8a8e))) (q (q (w 0x27ea186c8ab02de 0xefc18684c30a92 0x3dc227430d86da 0x16a42bf8c3a86db) (w 0x1d6c41c878f0ad6 0x1dfc3f68273166a 0x3a221dfc4c3061a 0x145446c856b0aae)) (q (w 0xc5443f87e30b9e 0x9cc1df86250e82 0x1f8a41cc30d0efe 0x130c41c48ab90fe) (w 0x244e16589129073 0x236445549fb81ee 0x9cc1df86250ad6 0x130c3a086230efe))))) (q (q (q (q (w 0x104a186c839061a 0x338425b43bf8786 0x22ae03781249073 0x200202fc05f1b7d) (w 0x140c2ab4a8d95ce 0x15ac0ca85110a26 0x294c2d881e306a6 0x296a529c27500d2)) (q (w 0x18e252dc6dd065a 0x285c3c04b01812e 0x1c2c1b580f10dba 0xef446b838d0e86) (w 0x2c7625085ef0782 0x2c7441c855d176d 0x8242fe840b09fa 0x133c265810b0306))) (q (q (w 0x17bc653892d0992 0x2c7618685cf0caa 0x2140658a171475 0xdac05481150f02) (w 0x16c41c6825f08b2 0x36b41e083bd00ae 0x102c3758839011e 0x11fc75989d91312)) (q (w 0x130c653870b02fa 0x1e0c39386630bde 0x114c2fe87770e86 0x132458e85cf0412) (w 0x2c7649684cb099e 0x100c10286b7063d 0x2f3620482e11d7e 0x257c40785771075)))) (q (q (q (w 0x329c5e6874d0e1e 0xcf417b85ef10c6 0x9cc69b892f0caa 0x134426784cb163a) (w 0x173c2fe892d0992 0x1d4607470f861a 0x92c1d989dd089e 0x28244b284e303a2)) (q (w 0xdac3c08503142e 0x17bc20587a906ca 0x83410a80950caa 0x1c2c26180f10dba) (w 0x5dc18685cf0e86 0x17432c495f8e1e 0x116c1c980230846 0x12dc1b38cff0dae))) (q (q (w 0x81c18f46d79072 0x1bec37386b71bde 0x924405858f0dee 0x1b5c19c839b0842) (w 0x235c25083c1185a 0x17f42058cf309ee 0x9cc0ba81830412 0x81e32a86250bde)) (q (w 0x257c69b830d0b9e 0x1cdc103439b8e1e 0xc342e7839b0e4e 0x1c2a103c70f02ea) (w 0x3c4261874314b6 0xce42bf8da48737 0xe6c1398c27185a 0x19542f784c90986)))))))) (q (q (q (q (q (q (q (w 0x5bc0bb820709e6 0xe6e18685cf0e1e 0x1cfc2f786df184d 0x1344279839b0e4e) (w 0x1c3c0ba82070992 0xe6e165848c840f 0x492103c547040d 0x1c622c7c0f10302)) (q (w 0x1ec2c746b797c6 0xb3c63286b68b1f 0x3c43d4836506d6 0x5dc20584f70942) (w 0xd6235bc207125a 0x1b5e1c9838d0046 0x1b7e36b86bd1a2d 0x1ada373c38d077a))) (q (q (w 0x13f237bc2071686 0x82420586e78dce 0x3564400810b0306 0x1adc10386f709a2) (w 0x5dc2c787208df7 0x134410386f7059e 0x66a2c7c6fb0d6e 0x108441c46b7804a)) (q (w 0x169c1e088388def 0x34c066866a8df7 0x1bee37d84fc8e1f 0x2e224afc0eb0dfd) (w 0xdac3734a5b8592 0x115428d46e78816 0x1b9c39a4b1d8b72 0x1cdc0c18209048e)))) (q (q (q (w 0x257a5a1c58f125a 0xb243df8d3310de 0x134439f832b1686 0x163c10385fd125a) (w 0x1ea46168d5e92bf 0x2d0e205836b1016 0xa94151802510a1 0x130c2f78b42979b)) (q (w 0x1ca4123873512be 0xcc45e64b438b1e 0x11844508373179b 0x2b745e648a1906a) (w 0x22842de85b91046 0x1cd45a1873f1016 0x257c10482470e52 0x17bc6e948238b1e))) (q (q (w 0x208c26484d10e7e 0x257c0b78a5b048e 0x1a1a411c58f040e 0x11646df80210e5a) (w 0x1bea22cc1150236 0x1162396c4cb099e 0x3342b244598d3a 0x1cb222cc45901a6)) (q (w 0x2c7422c84cb0806 0x15fc2f7892488b3 0x75c411892d08b2 0x11662fe8209040e) (w 0x11642ae855f0ee1 0x82440086e688b3 0x1166496845909a2 0xcac28d85ef14d1))))) (q (q (q (q (w 0xd161a283490f82 0x193c2bf840b0e59 0x1e843cc832b0bde 0x8242fe834508b2) (w 0xd1649684d10992 0x193c2bf840b0df5 0x1ebc3fb832b0bde 0x133c26583450fde)) (q (w 0x91c49684c909a2 0x296c2c782090bfa 0x81e4118175040e 0x81a1a2c2470e69) (w 0x130c51d42078a8e 0x1cd21a4c0f102f6 0x326c41c44598a76 0x163e2a087f68acb))) (q (q (w 0xa8a373c36b1335 0x16e42118add0b56 0x16ae40588270b7a 0x1cb6103875b13f5) (w 0x16ac0b784c91ba5 0x126467c45ab867e 0x1d240a98dd312ca 0x18840bd857501e2)) (q (w 0x17bc3ad85ab05ee 0x81c39987e304e6 0x36ec28745ab8986 0x6d41a981950656) (w 0x254c37382dd03c6 0x1e542d5810b00d6 0xc3432a877f04e6 0x173c2ab82070fc6)))) (q (q (q (w 0x81c33b45ab8a8e 0x185428946778532 0x78c1a9819508a2 0x1ac07e86e708fe) (w 0x18942d586770216 0xc343bf82730caa 0x151c10384530fc6 0x112a2d5c5cf0aae)) (q (w 0x109c4d4467781e2 0x1d244b28c7a9047 0x1bfa450c5ef0eb6 0x3ac507492581fe) (w 0x1efc43787011116 0x38aa3dfc75b0592 0x1efe3ad87bf064e 0x25d2445c0270721))) (q (q (w 0xdcc4fc495f8846 0xd843804373820a 0x68c2bb89510a22 0x17bc3ad808d1cba) (w 0x1ccc3f6832b1a56 0x362a4bac5ab040e 0x306c2908717036a 0x1d6c399836b0b02)) (q (w 0x25d64ba85ab040e 0x9bc356857111b1 0x1140de8cf10d2a 0xdac1f189f90a42) (w 0xc7418d858118ea 0x15c62a08974837b 0x16043b8855f0379 0xcac52241bd9ae2)))))) (q (q (q (q (q (w 0x1c5c405808f02fa 0x25d63b88c1b0b72 0x17240fa81ef1209 0x21a4163825d1142) (w 0xcac3a48099109a 0x1c040e389750afe 0x114c23f8eb313b2 0x17bc3ad810b0b9e)) (q (w 0x6f204cc2070986 0x1fb410387ab03ae 0x15c42a082070132 0x1e6c46c40998b56) (w 0x34fa0dec26f05fe 0x7be102826719f6 0x26604c82070fc5 0x2d3a0fac31d0671))) (q (q (w 0xd6c227420580de 0x3a7445085cb0ae3 0x17bc3ad8749142e 0x3c404c820710fe) (w 0x16ae04c82470986 0x1424228472d8e5a 0x130c1898b0d101e 0x11fc14688bf0b86)) (q (w 0x140c2e784530e5a 0x3f42d5830d0132 0x1d6c1a4430d8b56 0x21fc7338215040e) (w 0x41c103875b048e 0x1efc04c85030aa2 0x144204cc207061a 0x22344f7420786c2)))) (q (q (q (w 0x6c4103430d86c2 0xd266a982c6840f 0xc6c3414509851a 0x1cb61fa85988b57) (w 0x36e423882550a5a 0x1e6e325864d0b86 0x53c1e28495098d 0x2aea24ac0b302ae)) (q (w 0x299c3b047bf8816 0x18f42ed47618aa6 0x1ff2416c82d058a 0x28c243fc651102e) (w 0x1f92450c47705a6 0x1e0c45087371cb6 0x1f2a450c8010ec2 0x223c46887fd1326))) (q (q (w 0x228645087d8917f 0x151c55d840b0fc9 0x1fbc45087f912eb 0x26a60f282c49143) (w 0xd946b481b50a45 0x27ee3b28a6e93f3 0x18fc2bb89090c39 0xb1423883230652)) (q (w 0x14741b281b5112e 0x2b3c2f7853b0a36 0x15743b289fb0f32 0x1f6445088010abe) (w 0x1efc29c88be93f7 0x215c3cc48bf9002 0x27ec3fc87e5117e 0x1ba245fc8010fb2))))) (q (q (q (q (w 0x137c00a800f0032 0x3a641918be5150a 0x5d443f87651916 0x27ee4c987fd0bde) (w 0x1f2c49d85390f7d 0x1e640ba887f13f6 0x21fe16882cd0f06 0x27ee3fc85410f7d)) (q (w 0x22843ec880110fe 0x21fe3f28737117e 0xb4c4428d370ff1 0x27ec23b8bee917f) (w 0x27ee3f28801117e 0x157c2ae89f908dd 0x12ac68c49f989d2 0x1f944fc84750f96))) (q (q (w 0x21fc45f89fb0ffa 0x21fe3ec88011142 0x7243c1854d0f7d 0xfdc31c48a1858a) (w 0x11c43f288a103ca 0xb042e582c50992 0x15844c08625151a 0x5dc4f448a18aba)) (q (w 0x228469b8884917f 0x35a418c8c2e910b 0x28c43f748a1858a 0x15742af85390a3a) (w 0x6d423b82d31186 0x157416984771142 0x260444287f89303 0x26061bb846e910b)))) (q (q (q (w 0x143c035854d15a5 0x1fbc0e485290f06 0x172c16381b50a46 0x1574237846b06ca) (w 0xcbc0f045238abe 0x1e0c0da806b0a9a 0xc641468dcb058e 0x157e1d98448865f)) (q (w 0x15742b0886b0c5d 0x27a62a387be90d7 0xb0c51885551ad9 0xb3423988d114be) (w 0x27a43fc49f9851a 0x2c9429149e993f2 0x1e0c2e3836500d6 0xc64164846b08de))) (q (q (w 0x2a34317886b0992 0x15843fc84810a8e 0x27a414686250aba 0x1d944db87e50e6e) (w 0xb3443545238fb2 0xcbc56149b7851a 0x1ff44db87f914ee 0xcbe39b855d0a46)) (q (w 0x11bc23884250901 0x1094239846c8a47 0x1e0c06b8af28abb 0x15743e581750f32) (w 0xb44435455d8ff2 0x1fbc2a9877890d7 0x172c23884c91402 0x15742b0886b0b92))))))) (q (q (w 0x12ac48d455d8ff2 0x389c2aa8e8e8ef3 0x25643c1486b85a2 0x1ff449b84a110d6) (w 0x13245ef87cb1326 0x2b9c1b287990eca 0x25d43fc855d02ea 0x221439b87e5065e)) (w 0x14d2197c7d910fe 0x14d60c1896d1c06 0x15765ad83db138d 0x21ae23684e70705)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66527433515093),(2,761165517469425716),(3,10773137257317103992836),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(32,1324114368627269641),(44,391835709717291015),(47,123615875086324775648419849),(50,22541666254865),(70,1148512474322190489),(76,139102516093015),(79,122060220833945),(83,1121523314164293729),(92,722989930008403560089340133380),(99,117661972979867),(109,468425493705179204),(131,1139538264241578153),(136,463924094242054169),(149,15089819494550180372486),(161,121502544691217),(175,67404108418090684514402440),(193,548888),(194,101165338525717),(195,6510329873),(196,981897982156111924),(197,76776087722471079198212251),(205,1315075283132653572),(206,1315079681447600132),(217,810742502202318980),(219,140754602934456),(222,4686017986905543950381),(223,1324114368627269638),(225,891808944829300871),(234,1035923583082487942),(242,126457663250599),(243,828761849185280148),(245,90713736257586),(247,314474250737646763389399613487),(250,69823015288879),(251,1319612968828518444),(258,6493974574008512905351),(259,1062973771169046661),(260,16979255381),(261,4649056922773817245740),(264,119989023840511190087385094),(267,4665503919507254193342528932225172),(268,102266259734690),(282,8191345249715840295060),(291,1139537711398584407),(294,860289795288826018),(299,999917878961823879),(319,68726725238869),(320,11879645328),(321,1712272),(325,563000534983155748),(333,981897982156013608),(334,12617949353),(343,27381252195),(350,1148517422460141730),(362,391835709247488007),(364,127006747730084),(370,9445872504003532390573),(371,2662693),(376,124258908332187),(377,68727664451629),(378,75566202618122521378521275),(387,37480611392548597437677612),(390,8117526760320050299013),(401,140200551743650),(402,140202632241312),(407,876630),(411,8560329705974331129990),(416,80273342496835),(417,32039855016569794759639046),(418,9334863232799689334808),(419,32039670540121858879045636),(420,97868078956706),(421,887298196832829572),(422,896305396087570564),(423,950348591616016516),(424,124804368744580),(428,1459212463857246212),(433,116561924366468),(438,8117526774614708363417),(441,4058752127208035393543),(442,12027736550504854511622),(447,126458200178887),(448,1121523314164293758),(449,126457663250566),(450,591805464999363113123002499206),(460,810740850182971444),(461,12147957908),(462,9335047913926496256052),(463,15053020595190753755202),(465,923326993851793540),(467,57180980633648),(468,932334193106534532),(470,103914922221588),(471,986377388634980484),(472,9335074939369866657940),(473,119861063303365),(476,114906213711913),(479,14027440325),(494,59380607868976),(496,1148557009912299708),(497,8523538511),(499,139104999932077),(500,468430991934488584),(513,15053020599039849799746),(520,1035920281392980064),(522,1148557009912176828),(523,68725181653069),(535,1126021967399051411),(536,981902380739747986),(556,1035911485299957784),(579,468418346409451527),(580,139653480300713),(581,57179973738535),(582,12349513876),(586,5111692163522885444530095497773192),(589,495453137709432877),(591,9224371956933029675195),(602,31435023059277269992579092),(618,74959046177398833338679416),(621,8560172024453847810101),(622,311992929939422362203222278210),(640,26374619235),(644,99517346398370),(651,8389484597),(657,1117014767808594072),(661,83569326497830),(666,2535563671855190409825249164050436),(684,53330475032593),(686,3837386685927398170694),(687,8117549295912521187534),(689,98417364082708),(690,20605184110272963916698432820180697120),(691,101166412406917),(692,52232909922372),(696,990909030104408212),(697,1639378441399271468),(702,138554371571884),(711,1144040757646008425),(716,131407076245678),(717,139654017433774),(725,2576128490155799620174094440710188),(748,140203303690415),(758,9408965499558397722784),(764,124259512541371),(765,1144052860663316666),(775,1819512527668027438),(779,69823804758733514997424190),(780,9335070436322008604836),(795,136901949800601),(796,122058542620814),(812,1751936540138848260),(813,238708374114467845),(814,1769950938648330244),(815,76170886807767536089759877),(816,1153061709319880894),(817,9371909852130196578344),(818,1751958533056086060),(819,1823994134176776196),(820,797228950245154852),(821,1842008532686258180),(822,945855437886095507),(824,3350793),(825,8032148671856411522394792449753129),(826,3252501),(827,990910679573217433),(828,3318037),(829,3350805),(831,3252503),(832,14905541229739265114162),(833,262470492037476332793191841836),(835,88859885128367218314510359),(837,3219749),(838,3252517),(839,7231862348606625349765),(841,3350821),(843,3252519),(844,140204444541135),(846,3350823),(847,1769972931565568044),(848,1787960941393371154),(849,1783483730447679532),(850,131398619635760),(851,1819512527466643500),(852,1842030525603495980),(853,14352044320389790793794),(854,14499618272979467206722),(855,307041169819187842249151594562),(856,25389877416324768745963524),(858,103366241099940),(859,1315075283132653589),(860,68726725247029),(862,3252549),(863,3318085),(866,3252551),(867,3318087),(868,1472713363241877508),(869,14942340130748496445506),(870,16913375373),(871,4612122915425703338009),(872,5704802357),(873,15053034108739421585474),(874,92919001415815),(875,11953958580309893677126),(876,6641476438214268321824),(877,3318109),(878,9335043388883439091857),(879,17614380554937997909390970015904743490),(880,3318111),(881,126458334470291),(882,1153061707238989984),(883,3837386685926525444121),(884,80273342496875),(885,756685010740740136),(886,954843394345042004),(887,1134987379439861884),(888,1143994578694602878),(889,37480722203628425615786028),(891,2515281262251871051044695214489666),(892,963850593599782998),(893,168798333027920459306106574603203146956832),(894,1035908187637710950),(895,684627416702812184),(896,80273342496864),(897,810728206269186100),(899,572013784035156050),(900,127006345199788),(903,15089733919008555704326),(904,4563738641),(909,77380661420840224699170990),(913,34087612129297),(917,123314344747336099095494722),(918,131407076188334),(924,1148555356684542047),(928,140754468642997),(930,126455112474729),(932,1139548159443583138),(933,2150098844208105591415719610859524),(935,2150098844208105591415721020260358),(936,761196308224704648),(938,761196308224704657),(940,83572547723273),(942,3837386660635610390535),(944,140204444541097),(945,959367887847760019),(947,1117012568181407864),(948,76473118397796776538341508),(950,56630687506451),(952,495453140528414807),(956,68725987065941),(962,2751758344),(967,1153061709319733421),(973,1153061707239317694),(978,105015240130704),(980,544757998046166471821327204422),(982,1148519071996018850),(984,1035926876180766772),(985,1076486769678467225),(986,1819512527735136288),(987,1035926878865449012),(989,1116972980930379896),(991,7181500513),(993,4649079464411789738028),(998,9482387620504831451221),(1005,67623992074276),(1011,140204713124062),(1016,2150143409444798691863075154444292),(1021,22541531938823),(1023,626473221579487993902376812576),(1025,15503655084),(1029,56631157776466),(1030,463924093772251215),(1031,1139548160517644476),(1032,2576128490156131661567420877094956),(1033,101167217877125),(1034,12752191669),(1035,68723033841696),(1036,69827377741886),(1037,828753599425126503),(1038,1153061703682113689),(1039,779213455983067284),(1040,1148557008368713906),(1041,140202498285781),(1042,8191282214715092369552),(1043,56631157776406),(1044,806241651421102225),(1045,131401304367238),(1046,77078208523943436736684198),(1047,69825901084731),(1048,103366241099924),(1049,17593863946257),(1050,51682885394454),(1051,1130524467246309524),(1052,307041169708493863709275947074),(1053,999893686149185681),(1054,1121523864859648153),(1055,1148557009912430812),(1056,71334740735372763992096820),(1057,12950091770787864870978),(1058,9445872513898734149794),(1059,833250051756556328),(1060,1148557009912398040),(1061,544996034964226096),(1062,17114267814),(1063,17114267826),(1064,28412966872728175315566596),(1065,43985028849689),(1066,1121523307788378160),(1067,17114267829),(1068,118759605084296),(1069,563003285440184340),(1070,104463940657294),(1071,122056126701710),(1072,37480537763218633274179632),(1073,626473224678572532830096982048),(1074,101167016517767),(1075,26391030702085),(1076,140204511707358),(1077,8486506695384983289990),(1078,57177356402705),(1079,104465954054279),(1080,12752191635),(1081,1153060609606779061),(1082,77380587498732848208527522),(1083,563003286044237904),(1084,140202229817554),(1085,118757524668552),(1086,84122639433780),(1088,101715093651496),(1089,105015844151461),(1091,47834460618772),(1092,572024230200721468),(1093,468412845562855429),(1094,990909029164671124),(1095,1148557009912398008),(1096,118761685827763),(1097,1153060607593250925),(1098,69825498669118),(1099,14161477798),(1100,9335052421375286984858),(1101,92368640614409),(1102,382843355748802580),(1103,69825901346878),(1104,7969961814928621822062),(1105,1507491),(1106,127558516646021),(1107,127558517235917),(1108,54432000286740),(1109,6789122479188067098759),(1110,6493974569610265034885),(1111,990909030104334357),(1112,69827377725500),(1113,127558517137614),(1114,136901613223960),(1115,990910679573217485),(1116,69827377725493),(1117,990879888884990013),(1118,9371909869178868465806),(1119,53330340814865),(1120,1017933926738911410),(1121,136904768684185),(1122,68727664771125),(1123,572010484829143110),(1124,743151116342337574),(1125,121502545199184),(1126,66498890031592538605486150),(1127,1121513966302068821),(1128,1121523864994226360),(1129,1148557009912447198),(1130,88517196365904),(1131,59380607877161),(1132,572023680378134576),(1133,1819524076835520565),(1134,127558516318277),(1135,262470492258846274375257702404),(1136,1135034664614461636),(1137,8486258962214796730392),(1138,1139514621721690274),(1139,130299107868720),(1140,77380439978837199902269574),(1141,959382182505381981),(1142,130300517498933),(1143,563003286044147789),(1144,136904768659609),(1145,1148548761762906278),(1146,68727664902197),(1147,9298203972522273767557),(1148,11990861078954968186946),(1149,101167217803412),(1150,572010484829167686),(1151,1044959370243580068),(1152,1126021967399051474),(1153,16980336855),(1154,1139538264241840292),(1155,382835108740366361),(1156,139100905914530),(1157,16711663797),(1158,7859141737249454276770),(1159,21104030009139818081447655068085469228),(1160,71333560125763488272449669),(1161,99516675203220),(1162,1148555905367113890),(1163,137454121795771),(1164,69827377856604),(1165,6510329948),(1166,69825498636313),(1167,1139534965237235890),(1168,1139538264241578148),(1169,118759605084308),(1170,64381978300462753186365464),(1171,108307600261140),(1172,1121523864859771033),(1173,14094074003),(1174,6510329888),(1175,4026867744),(1176,137997098647612),(1177,572010485164728345),(1178,117661570228358),(1179,6510313504),(1180,136904768675993),(1181,1153058409375523029),(1182,53330475188249),(1183,563003283896442905),(1184,68723637919776),(1185,563003286044188704),(1186,68723033899040),(1187,563003283292422169),(1188,57177356419080),(1189,2751774728),(1190,495453140528291910),(1191,6510329881),(1192,137454121820307),(1193,26391030841369),(1194,57181114777608),(1195,53331011903496),(1196,53331011903513),(1197,109407916859417),(1198,8389607469),(1199,51682885181459),(1200,972894631594459229),(1201,122058542629009),(1202,140204511453359),(1203,972894631594008597),(1204,53332488618009),(1205,53332622442513),(1206,1787965337157812228),(1207,6510313489),(1208,262470492037476332793191866412),(1209,53327991832584),(1211,4026736657),(1212,103366442524836),(1213,1148554259388268664),(1214,572010485164728352),(1215,1040433780048076967),(1216,1040453574210543823),(1217,468418346409599001),(1218,2150158270770784766324540019195910),(1219,136901345706132),(1220,6510313497),(1221,9372062950879570657340),(1222,553977392339886100),(1223,563000536660877337),(1224,54407860551667615931891737),(1225,563003285439946777),(1226,68725986992153),(1227,7600851279873414643848),(1228,57181114777668),(1229,468412848717242393),(1230,14610298737421724516418),(1231,103915996954786),(1232,68725651431484),(1233,563000536661000252),(1234,1044928033289609351),(1235,311992929976338370547801489474),(1236,1035941177349095608),(1237,382835107532316680),(1238,14966071328),(1239,6510067729),(1240,69825297104947),(1241,53332622835737),(1242,8117414157133347430533),(1244,1139548159443697837),(1245,436895898602676292),(1246,127558517104804),(1247,76771438557433324471173196),(1248,140203706245310),(1249,828750302635261961),(1250,1044959372659425413),(1252,224857241894961),(1253,990895282853150867),(1254,12818284576),(1255,11946811558),(1256,7674638263316085088398),(1257,563000534983155732),(1258,12752191539),(1259,990909030103941253),(1260,120960776315013),(1261,1745043),(1262,7600851276025123946632),(1263,936832844864536709),(1264,1135011022027194523),(1265,623988277693590468266422337676),(1266,113260906021007),(1267,972878684850651272),(1269,563003285440167968),(1270,53332488618001),(1271,828761849185075333),(1272,130304812490844),(1273,140754200363161),(1274,140754200363189),(1275,9445881505701738938530),(1278,468400752277372953),(1279,57179302469649),(1280,69827176489054),(1281,127558852591782),(1282,136904701427878),(1283,8117414164280642797713),(1284,631419243840446821342454792354),(1285,118761685827731),(1286,140754200355000),(1288,109413756452999),(1289,139654017376430),(1290,8117414164280978440340),(1291,1148555359436914863),(1292,468430991665971238),(1293,130857454854319),(1294,8486452634594114289798),(1295,8523669521),(1296,572014334193705008),(1297,1076417492458979366),(1298,554003234286264390),(1299,69827377872990),(1300,8597155632980245651604),(1301,7859123705255805616180),(1302,972878685320454277),(1303,972894630654935133),(1304,136904701575352),(1305,7047444454062500708488),(1306,14905541226988136898592),(1307,1040435979876712623),(1308,9224412471734738190498),(1309,76472675441738631538278548),(1310,124257968619629),(1311,126457663250575),(1312,1035944471051493460),(1313,1044962122310688903),(1315,9187437930889862357145),(1316,69827377815646),(1317,130857387475110),(1318,108308875313160),(1319,1022418282630906004),(1320,1017921279804940452),(1321,9150341722477309534225),(1322,127005942497415),(1323,56630687973398),(1324,495453140528324646),(1326,131403989008559),(1327,12349513903),(1328,69825900970001),(1329,12349390911),(1330,12348547111),(1333,828753599424872499),(1334,122058140147872),(1336,97318457376933),(1337,11275468849),(1338,7969952822021810364549),(1339,69827377872958),(1340,138004548583588),(1341,95119098388615),(1342,17114243225),(1343,846777897163571333),(1344,57181114761224),(1345,2150190453584585897409895756611588),(1346,1153061709319626942),(1347,810731502253547541),(1348,138003206561990),(1349,572024779621326918),(1350,17046528094),(1351,140202431144134),(1352,14429888659),(1353,3173137230899041058820),(1354,991299),(1355,53332421550148),(1356,572010485097603104),(1357,1153061709319692478),(1358,77078171589914098054824056),(1359,846776247694557221),(1360,131403519164581),(1361,990910679573217461),(1362,1139529467276443829),(1363,122060489080992),(1364,1117015317564457080),(1365,554003234286264358),(1366,21103644608692307073844409395480739884),(1367,1144034165945630846),(1368,130299510718544),(1369,69825968529475),(1370,6494033124651959435400),(1371,1153060607593136290),(1372,53332018831392),(1374,486445940736655439),(1375,22542136057878),(1376,572016533284118608),(1378,1130524467246309397),(1379,8389484636),(1380,68725651243067),(1381,69827176046639),(1382,999920074293977235),(1383,16912310325),(1384,103366241058964),(1386,1819524075560017952),(1387,4612122914324513988628),(1388,68725651152941),(1389,8389361723),(1390,468430992672219143),(1391,382828510462550021),(1392,468430992672809039),(1393,1148557009912258735),(1394,1135029716073300092),(1395,8523702366),(1396,8523595835),(1397,990910129817288852),(1398,572024229395554336),(1399,69827377455136),(1400,108312969494662),(1401,22542136057876),(1402,468427692124086289),(1403,1126024166355148978),(1404,9408974522153566978238),(1405,76170185763930494244798588),(1406,127006345150599),(1407,990910129817288885),(1408,999912929481662609),(1409,118761684983879),(1410,2576173060229376662776970769694786),(1411,12752142375),(1412,68725651497020),(1413,1819512527466668073),(1415,69822142816288),(1416,981902380337037398),(1417,122060220833990),(1418,1135006623040782460),(1419,9445881505701604638880),(1420,1139547059999326328),(1421,9335115471767049961634),(1423,67103352950386161726840870),(1424,105011884048467),(1425,7674638256168252850309),(1427,122408425186410819356295234),(1428,119688342092277903713206338),(1429,1004420928631717972),(1430,1121517267924459668),(1431,1148557009912430780),(1432,1044962121438535813),(1433,14027423943),(1434,92367097765984),(1435,1130504673687797908),(1436,122060220809287),(1437,1040450275608510599),(1438,68722698330144),(1439,972895731106570438),(1440,1035943925121351814),(1442,9445881521098660233422),(1443,9445881522747927675086),(1444,8523395679932774629508),(1445,8117490733720645304465),(1446,7674638264415596716172),(1447,6493974569610130817159),(1448,139654017458350),(1449,468427692862636064),(1450,959370086871089316),(1451,68726724984891),(1452,9408843893572164288564),(1454,6979977283),(1455,32988368936977),(1456,9297920205609078169724),(1457,9408961004756541432034),(1458,1153058408234393753),(1459,815235105438089240),(1460,569517707998579937306322608276),(1461,7969822200040766210183),(1462,131404995559591),(1463,972895729361166471),(1464,8486475169637500248198),(1465,1035946675981140102),(1466,68723637968928),(1467,972878684850626695),(1468,6913015887),(1469,563003286044188752),(1470,127006747828393),(1471,572014334193680422),(1472,990912328840544404),(1473,468430992404308006),(1474,55615273738284145050394711),(1475,309517956186227376959327993862),(1476,139102516609205),(1477,9187550532977523703905),(1478,4685941421315644186672),(1479,572013784035156053),(1480,56631157776469),(1481,828750302635237509),(1482,136905037242564),(1483,136904701411437),(1484,959367887847833733),(1485,118761685950662),(1486,815243901531111464),(1487,136904701427847),(1488,136905171460193),(1489,1044959372592316548),(1490,69825297244211),(1491,1035925232349929606),(1492,12349513901),(1493,57128128270896396512624776),(1494,563003285842878496),(1495,68725986926624),(1496,68725651120160),(1497,52232909922324),(1498,131404458352765),(1499,307042379040141845761037533250),(1500,137454457340082),(1501,76473118397805572631363747),(1502,990910679573217413),(1503,68725986992195),(1504,136904700715105),(1505,999894786331918496),(1506,8120967235),(1507,999912929481842848),(1508,828750302635163669),(1509,140202162692249),(1511,544974042382540808),(1512,6494042131851214160008),(1513,32040297616812779986280454),(1514,8560329682881567031432),(1515,1067452079008948356),(1516,140202699489376),(1517,1139548159443837116),(1518,118761685926095),(1519,136904097587413),(1520,1121491976270921881),(1522,1148557009912316094),(1523,972894631594926228),(1524,7231938909799955103877),(1525,1324114368560160774),(1526,140754200355032),(1527,1148557009912266936),(1528,999917878962151559),(1529,8523669571),(1530,98967322140813),(1531,8560307180278941778052),(1532,8744680027829260558468),(1533,81917643235378),(1534,8120721449),(1535,999917328870793351),(1536,1139529467276443801),(1537,139102651064473),(1538,118761551241352),(1539,999912929481719943),(1540,138003609223383),(1541,8560239617486827618436),(1542,69827377815614),(1544,990910679572709523),(1545,68727664771117),(1546,77682819007700592556933288),(1547,76775608134158308070506662),(1548,1153061706366836926),(1549,7382827025),(1550,138554371571901),(1551,122060489294039),(1552,116562259910788),(1553,140754200232105),(1554,81917173448740),(1555,60480119504937),(1556,131398619496489),(1557,68723033915428),(1558,76473782453511248071335969),(1560,122602056712224),(1561,1153058408100077721),(1562,9335178522163913654445),(1563,14698610903),(1564,11946737727),(1565,9445881522748464136354),(1566,9371990951566763212966),(1567,1139537712002777250),(1568,972894631594852505),(1569,569517707850888870235747852436),(1570,12349390995),(1571,17114218662),(1572,17114488998),(1573,53330340872209),(1574,7859141737249454194841),(1575,8120885333),(1576,136903493353625),(1577,11878776892),(1578,127005539491903),(1580,84122639843412),(1581,139654017433777),(1582,136900741767330),(1583,999917878961578119),(1584,8707908162161353261224),(1585,84122639843424),(1586,15503769769),(1587,563017030610559046),(1588,136903493329060),(1589,2150175605558518084890695901233196),(1590,563003285440069692),(1591,981897982155882520),(1592,117110136324243),(1593,486445939729866785),(1595,9408965508355497230498),(1596,1044959372592316565),(1598,8560068465856640852101),(1599,1017926228882333860),(1600,563000534513369133),(1601,16040902799),(1602,138551150149807),(1603,2576128491667288936085707345477676),(1604,8523413689380193239175),(1605,140754468946125),(1606,8117526762517664243845),(1607,136903694426260),(1608,2150158270771006118223134326931462),(1609,950360688592978068),(1610,1022438075987951764),(1611,136903694426133),(1612,445905846972022855),(1613,53332622811168),(1614,954875284410507429),(1615,140754199969961),(1616,1139538264241643693),(1617,468430992672546863),(1618,1918569481602930360324),(1619,1139548151658323985),(1620,490949539357368390),(1621,37782953658532082238308398),(1622,50583374045252),(1623,9408911456363406213310),(1624,122604070322279),(1625,572025879535558743),(1626,6788897272265643180095),(1627,563003285574426644),(1628,563003285574426692),(1629,131406002446470),(1630,842272648067317908),(1631,15235268792),(1632,1139532215988297893),(1633,16980025497),(1634,8560329705974331154566),(1635,16711876777),(1636,136904768684201),(1637,977398225181523992),(1639,9445872513898264248482),(1640,9335169515514951745656),(1641,463924093771915289),(1642,69827176136751),(1643,122609573044256),(1644,1044931881915850887),(1645,1121515609998917656),(1646,1116976830227726456),(1647,1135008822265348120),(1648,12876304794493026664514),(1649,815249400700108948),(1650,1071984270166655142),(1651,15973802153),(1652,8707908159415057555620),(1653,1319590975911280644),(1654,163426221028544491710826299398),(1655,972878685924434065),(1656,32038674249289998237229062),(1657,60480119644208),(1658,1040455773099253903),(1659,572017632325853246),(1660,119860593524832),(1661,2515291170608515828862765410680876),(1662,1139532215585275928),(1664,122060287959187),(1665,1153060608667254963),(1666,1067474069577007252),(1667,67103352950413652806238343),(1668,262472305979671137239970709570),(1669,1062977068563013765),(1670,572024230133956687),(1671,51682885648463),(1672,7969714099905478402181),(1673,8560329705974398263431),(1674,77380661434362018630697122),(1675,119687567288493311217205314),(1677,12147957893),(1678,130299107868713),(1679,131404391710895),(1680,1071983720074371111),(1681,99517749051545),(1682,1071983720075411495),(1683,9335119967121145446562),(1684,572025878663061566),(1685,104464947290247),(1686,1071984270166999175),(1687,9298203972522206658692),(1688,14429618323),(1690,1040453574143393927),(1692,77078356178960822256238754),(1693,382835108136296470),(1694,2150158270771006118244577354039340),(1695,69826236973103),(1696,468430991934488644),(1697,69521425955105633947943074),(1698,468418345805676589),(1699,887266306565677081),(1700,572014334193483838),(1701,563017030140862524),(1702,69825498677335),(1703,57177356402696),(1704,549493036447842323),(1705,12819202210),(1706,122060220711091),(1707,959350843269759072),(1709,59380607877137),(1710,828761847977156744),(1712,1315111018065862660),(1713,382843355748802585),(1714,7674566190327542120583),(1715,7342619381939397869702),(1716,999917878961963174),(1717,563017031013433421),(1719,5922721114836959459402475278508036),(1720,572014334193623102),(1721,104464947396761),(1722,972895731106242695),(1723,1148557009912004777),(1724,68723637919792),(1725,12349513894),(1726,1842030525804879918),(1727,572013783833829438),(1728,53330475089945),(1729,2535563670948496279326199804018734),(1730,8389492795),(1731,468430991464464431),(1732,999917328065298598),(1734,1044962120432025769),(1735,140202162667718),(1736,468400752277356569),(1737,31434026881047496004640776),(1738,14966071321),(1739,69827377856572),(1740,3837386685927330750489),(1741,4161241129),(1742,53330340872217),(1743,17614096554156082120614521895129235460),(1744,68723436593188),(1745,572024229798355023),(1747,25389988159855548839403526),(1748,68725584339012),(1749,25994340330651076257693700),(1750,468427692728123400),(1751,8523726907),(1752,229701174859841555),(1753,17614197983535865760865219207527497748),(1754,468418346275381273),(1755,3837206520499544596488),(1756,16845881510),(1758,123315045764145496331927584),(1759,15089828501747556081668),(1760,74961518347386873374245012),(1761,68726724976693),(1762,122056529264703),(1763,77077544414110445611589794),(1764,752170963739402334),(1765,12752167081),(1766,828732157404700766),(1767,7600954875861198512262),(1768,8389115949),(1769,1148555359369805984),(1770,60480119504941),(1771,1044962122311188615),(1772,138001058357342),(1773,9408974522153567109310),(1774,495453139857178701),(1775,47830903496711),(1776,468427692258238472),(1777,14905541229190247333937),(1778,468400752277233669),(1779,57180980633668),(1780,1819524075560099884),(1781,314468810091802611547632033836),(1782,1135008823070654488),(1783,1639378441399410732),(1785,8117540287059636330629),(1786,891803995953307783),(1787,972861642084851847),(1788,9408915964910768808070),(1789,12148064409),(1790,619027450555899340452879679642),(1791,9408965503957450866848),(1792,15089819494548301324294),(1794,29140078370836),(1795,8560307158836116242568),(1796,495453138984624189),(1797,891803995416363143),(1798,4021858607171692167176),(1799,108099036648620036),(1800,1116977928732704888),(1801,614078107438551136740095934568),(1802,69825297104943),(1803,53331011903495),(1804,468422194566078471),(1805,105015508508834),(1806,69825297096763),(1807,140754200207513),(1808,3136216737647807332357),(1809,69827176153135),(1810,15436415081),(1811,12349464745),(1812,1139548159443574946),(1814,990912325283381388),(1815,572025878663045173),(1816,9187523476739840467029),(1817,7342632901535245418628),(1818,314470321581096005162735452204),(1819,2535563671855448907461402672087084),(1820,9445881522744169005080),(1821,77078356178960822121545823),(1822,139653480333481),(1823,140204444106905),(1824,9298194909239939096658),(1825,1144041311294529702),(1826,69825901346907),(1827,69825901322327),(1828,1139548710004695209),(1829,626473226892704305760928497784),(1830,837766848812695697),(1831,1044962119492427948),(1832,1153058406153371744),(1833,117661570228367),(1834,468427692124217361),(1835,122602459422802),(1836,270245118056177705),(1839,851279296895164548),(1840,436900847075975229),(1841,2576140874392338483305826174320684),(1842,1144006672785547369),(1843,631419546256495266526410383522),(1844,756688308402987032),(1845,127558852419759),(1846,131398149472297),(1847,56631157809239),(1848,8707908162161353302184),(1849,2150158270771006118239079124811820),(1850,140754200232089),(1851,9445881522747927412910),(1853,999912929481719953),(1854,1121515065209725064),(1855,1121515065209725076),(1856,77380587498742194661343394),(1857,468400752277372935),(1858,1116958681037217812),(1859,9408843893572164190248),(1861,572016533216559145),(1864,53329065615380),(1865,60479649480745),(1866,136904700600361),(1867,1035926878462746676),(1869,1677885457),(1870,15503605935),(1871,626467785914823264191076696196),(1872,91812442480665),(1873,810717757753950233),(1874,14905446627206236602414),(1875,7382769705),(1876,77077581330112742876848290),(1877,1148520720860758178),(1878,990909028627644563),(1879,29139474219027),(1880,1153060608667181244),(1881,139102718173331),(1882,9335047913926496157736),(1883,14831853600),(1884,8560307184677793996933),(1885,29140078297108),(1886,1040433780048060578),(1888,1139534964834541732),(1889,12683911200),(1890,140754200354985),(1891,32989308690452),(1892,16711999657),(1893,59380608016425),(1894,69825901346903),(1895,8523413689382341042342),(1896,66527836340304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610774 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230a43fc17b1cf9 0x1bb414a82c303da 0xb4443f807900e6 0x21fe59c839283db) (w 0xa9401f80611b55 0x1732442c1150236 0xb1a4bac1910326 0x8243c949b780a6)) (q (w 0x82437649c78f22 0x63c75e49e98132 0x11a24fcc5030a6e 0x18ca4fdc50f0b8e) (w 0x131a507c4d30b0e 0x208a522c5f50bde 0x14f46a048238976 0x16441bb852e94b7))) (q (q (w 0x29a62b78cec94cf 0x29be08c801f0229 0x1a8a55dc2691679 0xb02561cbb115b6) (w 0x7a66a982c703d2 0x1952569c48509b9 0x2c3631186210bde 0x6a4287802f03f9)) (q (w 0x2c961828e58963b 0xadc28884a113e1 0x6c41b0830d149e 0x326c252839e861b) (w 0x178c57684d11266 0x1aa434f86b3063e 0xa54064431f82ea 0x11a24f8c42d0d67)))) (q (q (q (w 0x103c5294b3d8b96 0x1aa437a857294a7 0xbdc43e82b09687 0x13447664b5b8532) (w 0x2f8e2a7850e979b 0x3b24607ce950ef5 0x8347274c2f8f8e 0x179c2f28caa98af)) (q (w 0x31ee6a187c498eb 0x18cc18c8dc90589 0x134463d4ccd8a7e 0x1f4c5208ccd0992) (w 0x1d4c3e88bef0f8e 0x1dec61787c905a6 0x194c73a4c7b83da 0x31ee63d86250bfa))) (q (q (w 0x1a4096817f0e25 0x21340da894b00ae 0x7b43bd8c7b0fa6 0x13245c141ed85a6) (w 0x9cc749857f0c9e 0x252e29e8bcd0fa6 0x1e40d088ff0405 0x2340e385d10dda)) (q (w 0xa544a5877b103a 0x38fc19585c50b92 0x1f4c1698753036a 0x30bc3e48cdb179a) (w 0x21340f687c70216 0x336c5e687d305a6 0x1f1c0858c2f0f92 0x154c66441ed83da))))) (q (q (q (q (w 0x46c065848c8ba3 0xb442a98bd48ea7 0x16dc4768512903b 0xc0415482a5032a) (w 0x82404c87c68a27 0x63c0c9853291db 0x139426f818891ff 0x1e4c04c89c69297)) (q (w 0x30be2c086fc97ab 0x31ee0c9818f0a6d 0x33263b582d31145 0x1baa666c6511ced) (w 0x33243924cff84e6 0x346616588a29993 0x25d2699c2cf1145 0x33cc3ad4d37884a))) (q (q (w 0x63403d81fd04be 0x151c60d801b031e 0x6e009800d002e 0x1bac1398e930eb5) (w 0x4c00b800d0036 0x64c0c785310afe 0x63c0c88c388037 0x6e00d875e9a83)) (q (w 0x64c0c78013066d 0x1d1c43e82b4866f 0x6340c882f70602 0x36e1de80da9a87) (w 0x1b5a6acc5510e85 0xf0468445a58b4a 0x34de2f78d369abf 0x1baa6b6cc210a21)))) (q (q (q (w 0xd4c2a885111a3a 0x6343ad840b071a 0x1d7c63d83650326 0x5c009801b0a72) (w 0x210c26c4d1d801a 0x102c6138d589087 0x34742bf85390eb6 0x15f200dc75f0036)) (q (w 0x102c4d3475f86b6 0xf9435586bb0dae 0x179406d877108b6 0x182c2d985b50bc6) (w 0xdac3b2874d0c0e 0x27a43b785410006 0x347600680170026 0x182422d84ef0eb5))) (q (q (w 0xe3428d85b30b72 0x34742b5851106a6 0xc0c9818d1a86 0x4c4f4876f0a82) (w 0x16741b5800d002e 0x15ac2888353071a 0xdac0c9818d1a3a 0x1dbc2a080031a86)) (q (w 0x5c664801b13d2 0x34763928013001a 0x11d4212886b013d 0x4c00b800d0dda) (w 0x5c37c801b0a2a 0x1d1a435c013001a 0x144268cc7251a32 0x155c5dd4d438aea)))))) (q (q (q (q (q (w 0x162c4214bbb8326 0x206471784af094e 0x1dbc18088b114ee 0x1d3462387731776) (w 0x10cc28a85cf0eca 0x63c16383190532 0x34cc435801b0322 0x6462628bda8037)) (q (w 0x5ac1fb83fb195d 0x846068821090d7 0x332468e801b1a31 0x107c21c401b8e4a) (w 0x2eee2aa87428e4b 0x10e25edc3eb0705 0x6344de4caf9342 0x309c5dd49bd8326))) (q (q (w 0x2eee2bf85390816 0x33260c9818d1479 0x346632b85ef0c9d 0x2af43414d1d8c9a) (w 0x2dd42568603157b 0x5d419d87650e9a 0x3604133826f090a 0x1ad43a34d338036)) (q (w 0x1d340c686cb0c1e 0x332235ac2f70eca 0xf946f385a706a6 0x30bc3b94cc98816) (w 0xd9469b857f18f6 0x12a406d86ed0df6 0x27a437c8cc90d6a 0x99c3a18d330ede)))) (q (q (q (w 0x26242428d8104e6 0x5c2a3833b125a 0x1d943a68013001a 0x1ad600d81750816) (w 0xb4437dccff19e5 0x3400b853d1146 0x1f9c3b9474d8026 0x143a3b2c4c909a2)) (q (w 0xd8c0c9818d1776 0x234c69b8b470742 0x1be426487730ca2 0x5c35a876b0eca) (w 0x1d323f3c013001a 0x1dac37e87e70b02 0x4c00b800d0d6a 0xd944ac86ea8e9b))) (q (q (w 0x5c29885370aa6 0x64c0c78013001a 0x154c37d41938036 0x4c00680170a72) (w 0x212423289748df7 0x1bec47f8a130bde 0x1be43a681930afe 0x4c00680170eca)) (q (w 0x13ec35a876b0426 0x64e00d81750816 0x64c3b7893f0035 0x84c63487468427) (w 0x24dc25586ed031a 0x64c3b7801b02ea 0x1dac0098017001a 0x2baa009cd410d6a))))) (q (q (q (q (w 0xecc2884193949a 0x1a045db42138ad6 0x28f430244658a8e 0x4e009875a8d03) (w 0x1b2c1378ea50e05 0x12842548aad10e6 0x18c427b85890bc2 0x1bbc44a8a0f0c66)) (q (w 0x1954376840b1032 0x13a423a84770de2 0x1ba4238846d0992 0x33e41a7834d0682) (w 0x4c1d783a30752 0xebc67c817518de 0x1ad600983a30752 0x1bee6818c3f0c45))) (q (q (w 0x16042b586ef0dfa 0x33cc2d884a10956 0x1954205854709ee 0x11d423b86ed0f76) (w 0x132467c817518de 0xebc378847108da 0xd3c1d183a9069a 0x363c35a83330026)) (q (w 0x1ad6009834f069a 0x24ea3a6c4a11311 0x26b423847658ca2 0x4c1a7834d0edf) (w 0xe8c1d483af19f2 0x199a35ac6b50026 0x166a3f3c0cf01aa 0x21ce299852f04aa)))) (q (q (q (w 0x21ca4bac4730899 0xd444704a3d8a9e 0x15f42884a4d8696 0x2d1e5be86ea955b) (w 0x28ba5bec085029d 0x29b40ea4a2f8196 0x152c5a386fc9777 0x2d1e009834b0a7a)) (q (w 0x155400983a31499 0x30be2aa88e0949b 0x1bb416b8b891499 0x2c445a38299000a) (w 0xebc1d183a90d6a 0x29744fc42d78026 0x3f448681e7042a 0x4c1a6828d059a))) (q (q (w 0x29741f486fc94bb 0x1bfc0358cf90816 0x2c441a7834b148e 0xebc1d183a90d6a) (w 0xb5c3758b470026 0x291e4ac86fe87d3 0x106c38386f114fa 0xea435a8b1106d6)) (q (w 0x33e400983af0746 0x1bb416b86eb0dfa 0xea41d183af07d2 0x2f042d342d78026) (w 0xb5c5cb8cf90816 0xe8c1d78b470696 0x2ab216bc0130752 0x8bc50a43e98366))))))) (q (q (q (q (q (q (w 0x23ca50acd050a22 0x8342cc81d50656 0xd44470855507d2 0x1bc428a82d70696) (w 0x82440584c90e0e 0xea435a8b110836 0x1c0400983af0746 0x1bf42a788e087d3)) (q (w 0x8241a5835107d2 0xe8c1d486b51622 0x29421f4c013075e 0x17f461745998452) (w 0x4c1d1834b06a2 0x91c2a9883c8e03 0x1c1c6bb86f0907b 0x1bb441e86fd19f2))) (q (q (w 0x1ad458882d707d2 0x4c1d783a30752 0x1c0638086ef05a2 0x5d4413845709f5) (w 0x30cc5a286ff0992 0x2f3437885ef0ca2 0x20f437e87010816 0xb5c1f486ed149a)) (q (w 0xe8c1d486b51622 0xebc67c8013075e 0x115e00983a30752 0x1bc45e68a3d0df9) (w 0x1ad4588834d06a2 0xebc1d183a919f2 0x11e462047018026 0x153c37e836b148e)))) (q (q (q (w 0xd2c1a885fd11c2 0x1ad45888cf9069e 0xfa437684570dd6 0x4c1d783a90746) (w 0xdac70f8a468e0f 0x19443b4854f0dfa 0x33e438087070dde 0xfa437684570dd6)) (q (w 0x2c441a5835105ae 0xebc1d183a90d6a 0x1d3422442d78026 0xd3c1a58cf908fe) (w 0x2c442a380030dda 0xebc1d183a90d6a 0x1bfc16b87bb0026 0x115e2528cf887d3))) (q (q (w 0x1c0620584cb09ed 0x27a4377845719f2 0xe8c1d486b51622 0xb5c3dd8013075e) (w 0x98c24581dc88af 0x154417186eb1956 0x115464c86fd0b7e 0x1af40ca86d706d6)) (q (w 0x133c68b88e10a22 0x181427b856b0ada 0xd0437483510c12 0x1bbc2a380030696) (w 0xea435a8b1113d2 0x1eec00983af0746 0xb8e205845705ae 0xb8c2508c59089d))))) (q (q (q (q (w 0xc376834f0696 0xea435a8b110a8e 0x1eec00983af0746 0xea467c83e905ae) (w 0xb8e00983af0746 0x182c2b581eb0a21 0xb8c2db834b06a2 0xb5c3dd89e90dde)) (q (w 0xe8c1d486b51622 0x1bbc1808013075e 0x2c4416b87bb13d2 0xebc1d183a90d6a) (w 0x17fc63941eb8026 0x14440d682bc88ab 0x182c2b58c75047a 0x13f427b84cf08aa))) (q (q (w 0x7ac3818cf90816 0x151c1a5834106a2 0x1bbc17185e30de2 0x2c4416b87bb13d2) (w 0xebc1d183a90d6a 0x1bb447581eb8026 0xb5c3dd85470006 0xe8c1d486b51622)) (q (w 0x4c1a5834f075e 0x18041b6870317f6 0xb8c2db81eb0942 0x1bbc00186ed07d2) (w 0xb5c3dd89e90a8e 0xe8c1a786b51622 0x4c1d7834b0752 0xb5e2da845e83d7)))) (q (q (q (w 0xddc2e6849d0031 0x369c08d42e38a06 0x307456843418232 0xd4628181b1040e) (w 0x113c2e184271c95 0x1f3c15682ab19a2 0xbc21b6c209048e 0xdb21d7cc710852)) (q (w 0x8644fc85950766 0xfa63b585f30be2 0xdb430e85910ca9 0x14dc29985070a0a) (w 0xfa44a887bb03a6 0xaac0d681b10a06 0xfa63b5850886db 0x17d457b445583a6))) (q (q (w 0x1a6c5f5819c88af 0x40c32c86670d12 0x46c08c8045004a 0x152c03589fd03c6) (w 0x161c513450784e6 0x38543534509874e 0x1bc37c45ff9bd2 0x1e437c460180ea)) (q (w 0x12ac40446e980e6 0x1c1e3b98c5c8dfb 0x1e123b4c4ad09f9 0x1e2c035878b032a) (w 0x1514373476b8e7e 0x2cc1f880a88dcf 0x23c46218a2887e3 0x1e1623c8a310ee6)))))) (q (q (q (q (q (w 0x1e123ddc17f0e41 0x35e23c2c2d301e2 0x1e143b5483d84e6 0x133c230476b900e) (w 0x23ae21289748f0b 0x109401c803512e9 0x25d6260844891e7 0x139c1d949e98766)) (q (w 0x201c0d18706947b 0xaa2383c7d30ed6 0x1dae180828b12ce 0x259e3d081a70f15) (w 0x2e6a523c0fd0fa5 0x12ec3788aaf06f2 0x111622280e90982 0x2ada526c3010f41))) (q (q (w 0x25b4351823d0caa 0x5d475d811b00c2 0x1dcc378803d0fda 0xa242e787c11002) (w 0x11145268809050e 0x1e8415482a7006a 0x3a439f81950196 0x3c438387d3148e)) (q (w 0x10343dd42a78fa6 0x1284093816f09fa 0xa9c21284750896 0x2a02222c7ed0fa6) (w 0x109423a844d06a6 0x15c3f687d3054e 0xfcc1d94445888a 0x1eee5a4846d0922)))) (q (q (q (w 0x112c01c84450b1e 0x1c1c3b98475089a 0x111615387d3084a 0x11a22c7c4250f75) (w 0x11ba3ddc52f07f2 0xe42523c3f507f2 0xd944cc4a4d9672 0x10943f6835308e2)) (q (w 0x36543f64a518fa6 0x2946222873f14a2 0x10bc09c85c50191 0x1c1c2a38a50885f) (w 0x16c022811894a3 0x29443a68aea94bb 0x1fb4222873f054e 0x1ac43f42a78fa6))) (q (q (w 0x130425d800e888b 0xe1c618887e94a3 0x88419f43898712 0x12144df4aad844e) (w 0x43441a845f07be 0x6546c8483582ea 0x1c1c2a68273137f 0x20d62de883495ef)) (q (w 0xcfc19d82410415 0xa2c1e08835155a 0x1e8418082870552 0x200457b878b034e) (w 0x1f4c04c8809032a 0x20d638382a70fc2 0x1a8c35081031b61 0x26fa350c261066a))))) (q (q (q (q (w 0x1e2c35089bf8a9a 0xbec3d080fd1062 0x181c47a82f70606 0x202440085b7106a) (w 0xa9c3f087d30132 0x15346c846a18e0e 0x1a8461589669063 0x1f4c04c8809032a)) (q (w 0x20d638382a70fc2 0x15340358b0703bd 0x30ac3d0828d106a 0x26440481950d42) (w 0x1c1c15387e10fa6 0x1e843b981ad1aa6 0x20240ca86a11856 0x1c1c15387e10132))) (q (q (w 0x15346a741df8fa6 0x15c0ca807b0f16 0x9c42a681e28d43 0x1e823b9c0570f16) (w 0x1d8e21487630ed6 0x13ec25084c91599 0x4843f6840d09fa 0x7c403986f10ec6)) (q (w 0xb435087210ee6 0x1f8404c8809032a 0x1a860bd8acc83e3 0x13f427d84a10992) (w 0x1bc23b1c7ed081a 0x1b5607887630daa 0x9b413287f10551 0x30ac19f82870512)))) (q (q (q (w 0x740d287a10602 0x20240ca88010daa 0x1f8404c81df0e7e 0x69638387d3054e) (w 0x69439081810ea1 0x77c39f81f101e2 0x6963e98707054e 0x3c409282cb17e9)) (q (w 0x8bc155831684cb 0x9940a8815705d6 0x3adc132c0f1024a 0x7c40d2817b0fda) (w 0x1f8404c81df0e7e 0x69638387d3054e 0x8bc18b82ab0619 0x20240a8815705d6))) (q (q (w 0x7c601880f102de 0x235c24584cb1955 0x9cc1fe81dd09ee 0x1c8404b8e650156) (w 0x1fb4557817707ae 0x128426084bb15b6 0x1f04016803103e2 0x20243c5816f032a)) (q (w 0x28cc0b541f18132 0x2ac05483ed14e2 0x19a405842eb812e 0x1bc41f983ed00aa) (w 0x2fd40a48c7110be 0x2abc04b854d05d6 0x5dc26084bb0e42 0x5bc0ca87ed04ca)))))))) (q (q (q (q (q (q (q (w 0x1f840f880990f16 0x207c63881b28293 0x1c8403786f10262 0x3c40f881490ee6) (w 0x1f840ef873f032a 0x5bc38387d3054e 0x27840ab4149834a 0x5bc3a841f182a2)) (q (w 0x5dc3f6426581e2 0x524132807b0e42 0x77c39f87d3034a 0x267429a8b088293) (w 0x6964b68401080e 0x144a0efc3b706b1 0x140c5f1426586a6 0xbae27083b2854f))) (q (q (w 0x1a3a186c4bb0895 0x11e409443b786c2 0x1faa334c2d30a6b 0x105c27e468f97de) (w 0x1a140bc46d58956 0x42c45a47078d3e 0xe741958a848ec7 0x2a145ac439d8ca2)) (q (w 0x1e3c2ba832317ca 0x1d1c2e7839d1082 0xe763cf86510c4a 0x1dae19586511535) (w 0x624272859711a5 0x2cbc6458909097a 0x18943a385cf1082 0xe744e386510bde)))) (q (q (q (w 0x9644fb47738f3e 0x15dc4a58be511a6 0x271c32887470aea 0xe763b9879f073a) (w 0x6d41b28891058d 0x24a23b9c51d0a36 0x2f343cb82470a9e 0x114c4e3839d0f42)) (q (w 0x2f343d047f18f3e 0x1d8c123481f873a 0x1fc43cf881f0f2e 0x18cc2648bde8fe3) (w 0x1fc43c9839d0f42 0x14541ce87a10f6e 0xb444378b72903f 0x11cc212881f0632))) (q (q (w 0x207e28a87f10f26 0x5d449b84a10e91 0x172c5b984770e52 0x21bc71382c10b8a) (w 0x1e7c3a3831905a2 0x20d628a87f10f26 0x2c9c29e8de319e5 0x1e342c086330952)) (q (w 0xe743d088350f32 0x207e49b881f0f22 0x1c3423b82db19dd 0x207c0ba81770e52) (w 0x1e5a3f8c7f10f26 0x2cfa40fc7f11d8a 0x284c672483586ee 0x17540e48d8d18ae))))) (q (q (q (q (w 0x1fc43cb839d0aa6 0x1fc43cb85d1103e 0x17462058c268aa7 0x1fc63cb85450f6e) (w 0x1dd42a58bc10b5d 0x1dd4139840b0aa6 0x1fc43d0481f8aa6 0x207c2a98775073a)) (q (w 0x154e3f88774873b 0x1c321cec39d0f29 0x2fb43cb481f9836 0x22461fb8a3e9083) (w 0x234e2058b7b0739 0xbaa494c37d1735 0x234c3c842eb89ce 0x252e3db8cb291a7))) (q (q (w 0x16c24b3c1350311 0x289a135c54b04d6 0xbc40c549e18afe 0x11ac24b85cc8317) (w 0x163c22640c38186 0x140c21280c30896 0xecc270842e8187 0x10be21284470886)) (q (w 0x2ef2061c00b0185 0x30c49487030976 0x622061c4250e8e 0x20d421280c313d2) (w 0x5d41c440c3884a 0x1dd44ac806b1502 0x1ca43ca8547084a 0x166a1c4c0c308ea)))) (q (q (q (w 0x14bc0e283f909d2 0x154428184670a66 0xed44608188888f 0x1aec4bf86d7052e) (w 0x16c2bf86590a62 0x1e341c98ed100c2 0x2d420585470866 0x15ac16c81a306ca)) (q (w 0x11c41bb842f0a16 0x1ca43ca8447084a 0x344c598870308ea 0xe242a885030186) (w 0xa5e1d9844c8187 0xe26030805b12d9 0x292a217c9ed0e19 0x3062223c1e1036a))) (q (q (w 0x23c0b2444d8656 0x163e23b8c1e892f 0x62232cc17d02d1 0x11c241ac4e109ce) (w 0xd9428d48c18832 0x11a620c85b908d2 0x6741ab80250875 0x26ee1aa89ba92ff)) (q (w 0xe341ca804306e9 0x20ee0be883a93d3 0x27b626983ff09ed 0x27de28185511a25) (w 0x37ca519c0f514e9 0x20d42354a3f81ea 0x292e2608475084a 0xd4c23683650721)))))) (q (q (q (q (q (w 0x292c43e842508a2 0x15c23a84330a8e 0x23ac24883b29497 0x13438180e5165a) (w 0x2f7c519846d17ba 0x11d42128a4b0f3a 0x10cc43e887a91d7 0xe72475c47511d6)) (q (w 0x2f7c26488411492 0x17f431286529083 0x28aa420c841073a 0xbac5ef4a2b81f6) (w 0x292e061879c9467 0x34f253ac4c30f3d 0x30342b684cd0482 0x89c3db8a4919e6))) (q (q (w 0x27b453a88b11232 0x1e643c680c30f2e 0x1284420879d0a8e 0x89e212844b0f2a) (w 0x289c1248e1d1b05 0x22da420c5e30c62 0x240245bc4c1084a 0xde40c489018976)) (q (w 0x28ac41a846f1812 0x89e45b8227084a 0xe3445bc3651625 0x89c239879d0a8e) (w 0x1c0c0d0803a94eb 0x276c53d80851456 0x38b253dc7471076 0xfac5894a9b8976)))) (q (q (q (w 0x2a6c0c480970156 0x19c386817d00ae 0x2c4a54dc8eb0e52 0x594098870306f2) (w 0x1c3403f817d012e 0x2abe475872900ce 0x2abc0c484bb15d5 0x29d653a83531536)) (q (w 0x23c1bc896702c9 0x5f453a8a2b1626 0x23ac39480670e1a 0x1e54475872912e6) (w 0x20ca53ac7950816 0x25c4b3417382e6 0x24f2419c16b02ce 0x20ec22180851176))) (q (q (w 0x1d1c419831914f6 0x46402b8abf0eea 0x32c0b9870d02ea 0x23ac39482270f2a) (w 0x5cc386817d14ea 0x5ce47587290f2a 0x110e1c981df0721 0x2bd41c980470681)) (q (w 0x22544ce48bb881a 0x5f441983ff0632 0x11c06f83930cea 0x43c3cc878d0002) (w 0xd045264967816e 0x36b445d870d12ce 0x29d40b9810f021a 0x1ca421284330f1a))))) (q (q (q (q (w 0x1e743ca854711d6 0x292a0b9c22708e6 0x154a1a0c22708e6 0x2a40b281331c9a) (w 0xe0c028804d02fa 0xe843ca87470682 0x5ce5898173010e 0x1c34033840d10fd)) (q (w 0x23ac394842502e6 0x11cc3ce87950a8e 0x23c0574173844e 0x26cc2058794844f) (w 0x1ca43ca81730992 0xd84575417391d6 0x22ee14183d48683 0x1e524b3c63f0589))) (q (q (w 0x26ce47587291b2a 0x20e2525c5ef1a29 0x18842b585a707ca 0x1e3418c893d05ee) (w 0x17bc1da84a10f32 0x1e7c49684850816 0x5f40a28166949b 0x2b4c6f3835315d6)) (q (w 0x15fc2d3856b161a 0x24b43868a4d0c9e 0x1e643c6840b194e 0x26cc250843308a6) (w 0x5cc3d085ef076a 0x151c47587290f3e 0x1e540ba839d0f3a 0x2a2526c8eb0e52)))) (q (q (q (w 0x39340618c8302fa 0x1d1c325864d0bee 0x21c035877500ae 0x102c43f80670e1a) (w 0x1e842a384251366 0x30e475872902e6 0x374430182671579 0xc6449e833d16ea)) (q (w 0x1294205892d0186 0x1e343ca865702ea 0x29342fe83b50f32 0x23ac394879d0a8e) (w 0x1e82061c9b317be 0x195a526c1731046 0x36c32388390bfa 0x1214238836507ea))) (q (q (w 0x1e343ca8175125a 0x1e8421284330f32 0x23ac394854702e6 0xf5c4d98bdf0f3a) (w 0x26ce0618a4d0312 0x12940ba84dd1259 0x1e7c3ca83d7095a 0x26cc2fa85ef0312)) (q (w 0x1e8422987990f1a 0x30c475872902e6 0x26ce5ef879c8187 0x166a526c4670c9d) (w 0x15440834a7584b2 0xf3c1b141078a06 0xb6c39e4a7b8066 0xf642ae4a9b8f12))))))) (q (q (q (q (q (q (w 0xba4115824c87b3 0x10842118984849b 0x25742db8b248abb 0x16841b28446930b) (w 0x1ac2a58db50722 0x7842bf8d24888f 0xf522d0c273184e 0x1e8a041c35d0106)) (q (w 0xb1a557c7bd0132 0x73c50d8abd84b2 0x140c65d8532959b 0xac2569c42d0022) (w 0xba614682e90576 0xbd440a82ab1745 0x10a42e1800b0a06 0x2b4c29842f5885a))) (q (q (w 0x140c06282f505d2 0xbd617782c685d3 0x3ac40a82ad18f1 0x173417882ef0cda) (w 0xba6146850305d2 0x143411b80e70569 0x140c0e78219035a 0xbc61748017051a)) (q (w 0xb1c2e6864314e9 0x14cc1fa828d018a 0x31628182f10a62 0x6b428682370569) (w 0xbc4566821885e3 0x140c00b82e9018a 0x2b342cd4017851a 0x74c299853106f6)))) (q (q (q (w 0x1be2062c503051a 0x5c06286ed0412 0xba62a68002818b 0x201a376c1751285) (w 0xe1450d4ad385d2 0x31e415a88e5039e 0x140c06280090362 0xc2c10c40c5851a)) (q (w 0xd7c17882b50afa 0x6c4287850d18f2 0x286c0c781d3069a 0xa3428185310a5e) (w 0x23946fe418f802e 0x17bc2c98323018e 0x140c65080c51042 0x1432062c18f051a))) (q (q (w 0xe942be88e1193a 0x140c48a85cd0862 0x31e0628017051a 0x140c0d68c7905e1) (w 0x74c60b4385851a 0x21ca0c7c18f0a06 0x140c0c7834d0752 0x31e1c280c7002e)) (q (w 0x143c286835f0af9 0x31428180c70362 0x4c1468acd070a 0x143c4e2834a818b) (w 0x74c1a681b1018f 0x5c28185310a5e 0x7aa0c7c0c5066e 0x31e0638af78362))))) (q (q (q (q (w 0x6b417884410a1d 0x284c32183230b9a 0x74c2998acd058e 0x5c1468503018e) (w 0x3160c780c5066e 0x31e2818017018d 0x31a0c7c06b179d 0xdf46eb40c78026)) (q (w 0x1434185857c85e3 0xdc578835f056a 0x1ad219bc5030696 0x86419b850f0362) (w 0x14cc47f81cf070a 0xbc40638017051a 0x15f219bc503018a 0x3c21585cd0c26))) (q (q (w 0x143463c835f056a 0xe141a681b10a1e 0xbc40638017051a 0x31419b83770a06) (w 0x6344de8bf6802f 0xbc40638017001a 0x1442006c503018a 0xab44f840179c36)) (q (w 0x31e215891e818b 0x6c4007835f1a85 0xab60c78732831b 0xe2431885691339) (w 0xab43bb87270f16 0xe441c684010816 0x1cec4cd8786855b 0x5c05a8353055a)))) (q (q (q (w 0xed42ba83190bc2 0xb2c16385cd1042 0x1ad4622842d0032 0xa3428180c7031a) (w 0x4c2a8854f0a72 0xdf4006852906ca 0x5e229832f06ee 0x338a156c0f90075)) (q (w 0x17ec1918337835a 0x19b416385cd026e 0xa34281842d01ce 0xc3c1a441378026) (w 0xd340d880f9056a 0x14a4009828d026e 0x5c1d2837d001a 0xd2e60e8510826f))) (q (q (w 0x6c44f78a7f006e 0xa342818c451c66 0xe1600685290026 0x4c220c30f1aa5) (w 0x144401b82b5058e 0x14a414685030362 0x3142884037801a 0x1ad41b1842d05c6)) (q (w 0xdf41468503006e 0xde00b8137070a 0x307415a80e71acd 0xa3409b80370a0a) (w 0x5c1be800d0026 0xb2c62286b4802f 0xb9c0ef40379a36 0x260c0148223033a)))))) (q (q (q (q (q (w 0x9cc0c783391062 0xa3414c82c70632 0x5c3bd872f0f9e 0x153c29c837d006e) (w 0x3429483650aa2 0x36fc210845e802f 0x100435d86c10d56 0x260c01481df080e)) (q (w 0xde139818f1062 0x1e8c3e583650e5e 0x1dec3e78d230f8a 0x15442a78539051a) (w 0x31600b800d0a52 0x4de00685291af5 0x77e15583130695 0xc3be8d910e61))) (q (q (w 0x39c0ef82b48557 0x4449a83a106c6 0x25643f441df8016 0x15442a7873b0f0e) (w 0x342948dfb06ca 0x8b411c80ac85c7 0x1c544c18d5307fa 0xc3be87311d36)) (q (w 0x32c163836505c6 0x3e41a68051009a 0x5c062813703be 0x14e42a885291bf6) (w 0x340098503051a 0x1cc40c787dc8473 0x311c2fd42e38efa 0x173417782e30412)))) (q (q (q (w 0xd4c1b183a50862 0xd9407c82390a22 0x31409b81df058e 0x15442948dfb002e) (w 0x140c146800d0a9e 0x5c22082b4802f 0x3429482c70026 0xa341638e1b051a)) (q (w 0x5e00680130a52 0x31614681ad0691 0x34294828d139d 0x2d5209bc013133e) (w 0x4c294828d018a 0x5e09b8017001a 0x113c25f84e90bf5 0x31624e842506b6))) (q (q (w 0x127406284e70031 0x5c63883af08e2 0x140c14684250b9a 0x18441e88c1c818b) (w 0xd040d88207056a 0xfe43208a74826f 0x74c2388537058e 0x4de07f813683bf)) (q (w 0x4dc35a80eb0189 0x140c21285cd03be 0xad2062c017051a 0x2af209bc1ad0622) (w 0xa3410c89f9039e 0xcdc0efc0170026 0x140c075828d075e 0x17ec1d5859a8473))))) (q (q (q (q (w 0xb9e146833685c7 0xa342e682f503bd 0x2bdc15a42ef8a06 0x149c0e989f905da) (w 0x5c00682e705de 0x140c14685cd0472 0xbb625f862085cf 0x31fa177c9490ef9)) (q (w 0xc8c57e42f5835a 0x74c29b83378b36 0xe8400b8013051a 0xd6c17a81df042a) (w 0x6c465e43498a06 0xb9c0ef8349069e 0xbd411c8013051a 0xcda173c50306b6))) (q (q (w 0x77c009828d042a 0x3fc1d181d30a6e 0x8e400b801305ce 0x140c1ad82f50742) (w 0xb9e1918a74842b 0xcde00a845714e9 0x1e2c613840b0fd9 0x1f7c67b87ea8693)) (q (w 0xbba1a5c34914ee 0x1ac0f78697037e 0x2643be87a70ce6 0x18bc2b085e90696) (w 0x6fe1a48a771b5e 0x2e241b688e516a9 0x1f740098017051a 0x7be006854f018a)))) (q (q (q (w 0x201c0f78a771009 0xcdc1eb8591037e 0xa3428a831904b2 0xf410a85510a72) (w 0x140c0e985370afe 0x342a780c5002e 0x520dfc28d15fa 0x29da0f7c59108ae)) (q (w 0x1cfc04c873d18aa 0x153c0df873b0e62 0x7bc2bf80c5001a 0x85400b81d30a6e) (w 0x2952062c503051a 0x31614680c50596 0xad42bb830b03bd 0x3fc0d8820706a2))) (q (q (w 0x140c10a80c503d6 0x7aa062c239051a 0x29540f541bf81f2 0x8562408a0a840f) (w 0x14dc1638259133d 0x254c0ca81b5056a 0xa3410a87310556 0x140c1cd82730006)) (q (w 0x4c2a8854f0a72 0x8e60628017001a 0xa3468d82cb040d 0x14dc17382c6840f) (w 0x7ac02b81b51912 0x6c40d681e303ba 0x14e41468503032a 0x96600b800d0026))))))))) (q (q (q (q (q (q (q (q (w 0xaae184830f03bd 0x8e412c82e7856a 0x85211cc273051a 0x34009854f1226) (w 0x376a12cc0c5002e 0xc8c2fb82c70a4e 0x4c2a7828d03be 0x2ed41634309801a)) (q (w 0xc240e9878b0a6e 0xad40d881ad03d6 0x5c14685030556 0x15443be82590f12) (w 0x8e400685390006 0x36440ca82e68473 0x9cc24682cb0e5e 0x14e414682390ef6))) (q (q (w 0x8e60068551018a 0x15fc18c8a770fa5 0x6d429b82c7188e 0x9cc3e8872f12a6) (w 0x1bcc5d9863284b3 0xce41128b87162a 0xb1c2bf83190b52 0x6d420084070a6e)) (q (w 0x254c6c885a1008a 0x9cc146806b022e 0x10045c3422597fa 0xc6461385a90672) (w 0x74c29b82c70afe 0x89439e8b67007a 0x9cc065828d17fa 0x81a112c28d04b2)))) (q (q (q (w 0x1064493420781c6 0x190c14d85cd05ea 0x1e2c54783090b22 0xb1c2bf831914ee) (w 0x1df45ce81d30a6e 0x8943bd87890006 0x5c29c828d0a06 0x32c0068551018a)) (q (w 0x6fa112c239040e 0x81c24641bf81ce 0x170c51c42078596 0x4c415a80c9035a) (w 0x8e6009828d0556 0x6c40d6845503d5 0xb9c12cc00d0a9e 0x8e6112828d0472))) (q (q (w 0xe8405783630b31 0xfa42cd8b51010a 0x74c0478537188e 0x1c7474e80f9037e) (w 0x32c08d8e9b02de 0x81c39d806b0472 0xa3428182250f0e 0x5c00685510a9e)) (q (w 0x32c74240af818a 0x81c39d85510f0e 0x962112c00d0a9e 0x17cc15a85cd085a) (w 0x89409b81df0616 0x8243ee828d0a06 0x153c05780c50f9e 0x82439841df801a))))) (q (q (q (q (w 0xc4c54f42258e5e 0x8e606582731062 0x9663bd82090ef9 0x1f1428381750f8d) (w 0x1f52155c5150f46 0x82411c8af302ea 0xa3414c82250556 0x81c10a823984b2)) (q (w 0x154400b80c503be 0x856057800d0a9e 0x74c29b8a75058d 0x8e4063818d03d6) (w 0x5c06281df040e 0xa34057800d0aa2 0xad2155c2150a06 0x23940f581b1037e))) (q (q (w 0x291c29b81cf03a6 0x8e400982ab0902 0x5c06281df040e 0x2bc006854f0aa2) (w 0x6fe10a8503051a 0x74c29b8645058d 0x31c272818d03d6 0x3140ef82070472)) (q (w 0x2bc0068551002e 0x6fc10a8503051a 0x31c240846e818f 0x2bc0ef82070472) (w 0x153c2a88017018a 0x397c30c400d801a 0x18f4525861d0796 0x5e2ba85ef0c8a)))) (q (q (q (w 0x10c47608e5f05d9 0x41c00b853706fa 0x140c41082c70646 0x15d42f781d3001a) (w 0x2be176847a802f 0x1434760854f08f5 0x2ba062c5750a06 0x371a063c5ef082a)) (q (w 0x3140638e5f045e 0x15d4006850306fa 0x2bc31d8470818b 0x282418a85ef0c3a) (w 0xa4c0628a050a6e 0x74c28180170b96 0xb1200bc0150aea 0x1094238864505ba))) (q (q (w 0x74c29b8a0508fe 0x2be632800d0a06 0x3162e68643058d 0x1dfa063c4c10029) (w 0x37d41414107984e 0x2fd405780c707aa 0x5400683b30a22 0x7ac0e9850318ca)) (q (w 0xb740918e12815f 0x9cc6bc8319058a 0x1e1c29b857f0a72 0x2014281853318ca) (w 0x340e98a050f3a 0x1df441e87de818f 0xc6432284710f26 0x6fe0e982c5112e)))))) (q (q (q (q (q (w 0xa7c53481a5184d 0xa2c305802501a2 0x1c5a012c301195e 0x306c01284ab1c16) (w 0x960858a95007a 0x6963c485d10fd5 0x943ba85d10f29 0xcbc0df8123034a)) (q (w 0x14dc2bf85390006 0x281428185330902 0x340f581d318ca 0x306c6fa8712804b) (w 0x2bc0638481004a 0x14e45028013002e 0x140c29b857f0a66 0x2bf2012c1eb03a6))) (q (q (w 0x15e410c83230526 0x140c29b8593004a 0x4c0f5801503a6 0x2be1d9850a804b) (w 0x68c063ceab0431 0x48e2a882d90bb2 0x6961538bd71729 0x11fc23e8ec90766)) (q (w 0x7ac012837d001a 0x13044ee88ba837f 0x2fd40d982290af2 0x1440268015001a) (w 0x6fc1d981eb004a 0x81e6dc8dda83bf 0x143c2bc85250646 0xecc23c81df0a22)))) (q (q (q (w 0x5c00a81d30a06 0x6fc0f580250026 0x153c4168a10802f 0x1e1a0efc1d305a6) (w 0x11ea10ac5470a96 0x6fc0ef837d002e 0x269200bc1eb004a 0x962a8808d0346)) (q (w 0x7ac00981bf002e 0x1e740018792802f 0x309443d42298f22 0x74c0268c47050a) (w 0xdf40ef82150452 0x4c012800d032a 0x5c2bc8503015e 0x15e428681eb002a))) (q (q (w 0x31c28181eb002a 0x7ac0e980130bb2 0x29ec61080aa818f 0x15d4760817f0a22) (w 0x86412e82810cae 0x36e416386490526 0x3428181b30646 0x77c028804d002a)) (q (w 0x7ac0e98013004a 0x1f7211cc0c70a4a 0x1d22140c7cf0412 0xa0e10680130796) (w 0x144472f84c50c41 0x9400685030506 0x5411c85790026 0x195c0f581d31b72))))) (q (q (q (q (w 0x74c0ef8db90c92 0xcac0f580c70a4a 0x31e0e9884c804b 0x3406381a505b9) (w 0x1cbc4ac87c6818f 0x152c72a41a58ef6 0x8e63ba87950e1a 0x1cf43828301117d)) (q (w 0x10ec06b8a870e4e 0x6960d2841b0472 0x1cc43ef89930fa9 0x2b40d287c50f26) (w 0x2fb42a786511ce2 0xd4c006850305ba 0x21341e783cd0786 0x5c00a81d3018e))) (q (q (w 0x144026837d06ca 0x25d2028c02503d6 0x15e45ca40c78b96 0xb1c719832305ba) (w 0x3402883b3018e 0x5c00a81d30026 0x48a00bc02503d6 0x68c73340258766)) (q (w 0x3141e682930a1a 0x339c2a885030246 0xdf400b80250862 0x7ac00a81d30026) (w 0x2bc5fc82a6802f 0x962a785030766 0x1461e983cf1729 0x2b2057c75912ad)))) (q (q (q (w 0x2be39380af1542 0xb1c162828d05b9 0x178c44488f48247 0x3d41d441a58602) (w 0xa4c441423981ca 0xa7e07589248507 0x182c12083bb0d05 0x2ec456d833f0676)) (q (w 0x13ec2528c6a8557 0x282a16ccc9b09f2 0x1682173c8651b9e 0xd9428c87970a06) (w 0x27f40358393184e 0x14643cb42ed84e6 0x1e5217ac57f088e 0xe1c17a430992b2))) (q (q (w 0xbb217ac5a90b62 0x33cc3ca42ed8b3a 0xc2417a82ed0617 0x1ca42a3827313fa) (w 0xe9c203884285db 0x1e643198cf30b5e 0x151c2f484530f1a 0x102c465861e85eb)) (q (w 0xce417b87950caa 0x173c31282f50c4e 0xbd62f1879f0bc2 0x151c17a86290615) (w 0x10045a185a685eb 0x377421b430b872e 0xc2c3418355080e 0x9bc13387750732))))))) (q (q (q (q (q (q (w 0x178c2f482f504e6 0x1e343cc85b50bd6 0x32a217ac1730f22 0xc2e06d89190776) (w 0xcde40c8249144d 0x163a1a4c13302d1 0x3f4515434b89c2 0xa7e07b829e86a3)) (q (w 0x24021b6c1811369 0x13147404385884e 0xe66275886a872f 0xeda1d1c55b1685) (w 0xddc3dd43a981f6 0xede0098b16875f 0x6421e7c53d1ae1 0xd9c3c241918bde))) (q (q (w 0xfa60668eae87ab 0x2b0a20acbdd16d1 0x168c2d24441958e 0x11565738840888f) (w 0x294a155cac70555 0x388c353445783ae 0x1cf406b879e893b 0xd4c21a84da8a0b)) (q (w 0x8bc0ab44db8602 0x7c2283cbf503e2 0x2d7a292c6cd1a0a 0x4c19145698606) (w 0x4400480168b1f 0xe842818c65198a 0x3c0f545a1874a 0x17462a687888b4b)))) (q (q (q (w 0x17ae2a6800d0ee9 0xd361a6834f08d9 0x17ce2f284850c11 0x7c40ab822f0075) (w 0x14aa1e2c3c50786 0x12563bf84950302 0x1f22295c0e91821 0x169a308c2090132)) (q (w 0x2ecc42146138746 0x187e64a850e8c33 0x203a313c1a906c2 0x2643bd46299212) (w 0x92429046438f12 0x22940924645848a 0x1bbc293882b00ea 0x171414a81d510d2))) (q (q (w 0x21344278a6d009e 0x2024195816b197e 0xa293c2d302f6 0x149e29388050ba2) (w 0x1746271817b154d 0x2d84092810b19bd 0x1bba336c1670262 0x59c09880ed1a56)) (q (w 0xf445ca466d8cda 0x5ac18c83ce8ce7 0xb3424643cf811e 0x1ad649a88728d2f) (w 0x201231bc2950c6d 0x38c37746cd989e 0x138c32540f381e6 0x141474847598bea))))) (q (q (q (q (w 0x132429347858e7a 0x203e70286f28f77 0x256439e87bb1015 0x106c2a787f506d6) (w 0x20863f587890d9a 0x20842a78bcd0fe9 0x1e12410c6cd0fd6 0x189432989f513e6)) (q (w 0x20843c487eb0d9a 0x6d450187f48f0b 0x25644a9836506d6 0x1e243f5882104e6) (w 0x20ae16685de9043 0x149a410c8210e79 0x20245068ba10c76 0x208436682d30fd6))) (q (q (w 0x106c3dd8e410f0a 0x327a293c8210f0a 0x1ff43e681d71536 0x1fd23c2c5270d9a) (w 0x75c54d853d141a 0x18ec0bd866c8f77 0x14f43fa8ba10c7a 0x149c3dd86530fd6)) (q (w 0x19b639e87850d9a 0x1e1629385550d99 0x42c2938e310d99 0x1bba293c66d0f0a) (w 0x11c2336c07500de 0x37b2366c42b09c2 0x121441c46ef8216 0x1eee0bf88aa8f0b)))) (q (q (q (w 0x10e420e841f0685 0x12c6bd47cd887a 0x1232377c6ef1aba 0x42c37780f31bda) (w 0x130c57f40f382f6 0x20865b68a4c8ddf 0x76a416c0cb15e5 0x3604122806b12fe)) (q (w 0x1f9c34886a71616 0x1e343cc8bb100b2 0x2b6c20d843902ea 0x1e4c4e387910a4e) (w 0x45402f811a83b7 0xe7c201876880bf 0x36f426784cb0d23 0xcde26883368ed3))) (q (q (w 0x1ce627b87390b5d 0x32423d4c87d0f51 0x2b743d483d9080a 0x11842dc84210846) (w 0x42c3c687991016 0x32421ecc36b0f22 0xdac2a0830b0b16 0x76a185c4230842)) (q (w 0x27aa0edc4330956 0x30c3c8442382ea 0xd74228458b8956 0x1ca416d85668b73) (w 0x1e523d4c79502ea 0xe723d4c7a9126e 0x1ea42c5c7950b16 0x34041f982e68f53)))))) (q (q (q (q (q (w 0xb9e43287031416 0x194c6ba896708d5 0x172c14a8c2303d6 0xe742fe82d105ce) (w 0x162c49b42e78f52 0x1ea617b814e87e7 0x5cc26488d30f29 0x10ba420c4e90f42)) (q (w 0x11ac371834f00ea 0x317c3ca858b0e8e 0x162c4c487291082 0x1e52217c7950816) (w 0x5bc73e43f387e6 0xfce2a7842f07e6 0xfcc217c9890e51 0x10da1f9c7950b16))) (q (q (w 0x210423584190b16 0x21ea432c8eb0f22 0x143c605802d006a 0x11ac2e3886506a6) (w 0x1ca41f9884105ce 0x141c1e884c690cb 0x171c215850f0a16 0xe841d584c68a0f)) (q (w 0x141c0be86d8898f 0x10e421b80cb06a6 0x26cc3c8846b0832 0x21041f9886502ea) (w 0x1e542fe858b05ce 0x13f2173c5cf073a 0x1e540ba8309070e 0x1144065811a8613)))) (q (q (q (w 0x1e441a983090942 0xb9c035839d03b6 0x1dd20edc79502ea 0x1dd20edc1db198e) (w 0x102c0ed8cc710a6 0x5fc73e41db8f2a 0x331c3ba80690e1a 0xc2602b81db0e52)) (q (w 0xe4a0edc1db1169 0x1e54184840b0a7a 0x76c51887b10f2e 0x1e520edc2e70f26) (w 0x39b432742e790aa 0x132471f832b0b8a 0x152c17387971016 0x1e4420d879504e6))) (q (q (w 0x76c23b879308f2 0x1e5426888d285cf 0x76c23b879308f2 0xe763b087a08613) (w 0x1dd4002853d0f2e 0x1e4418487a105ce 0x76c23b84790f26 0xe7474a8774800b)) (q (w 0x1e82173c7950c4a 0x1e4c17383099d46 0x162c4c442e78e52 0xb9e3ca872905ce) (w 0xb9a1cec3ff09f5 0x377c33542e7800a 0xd44313870287e7 0x155443784a113b6))))) (q (q (q (q (w 0x1e54205877512d2 0x10de43386b086a3 0x1e544ac832b06a1 0x1e544ac877505a2) (w 0x1ec423e83090e52 0x1439481db08a6 0x1421741db85ce 0x76c3c9858b0f2a)) (q (w 0x76e5568d96800b 0x326c18f84a508aa 0xcdc576881909f2 0x13442f1817515de) (w 0x1e7c3c6879905cf 0xc263d0810b048e 0x365a18fc54d1305 0x1e521a8c8b11abe))) (q (q (w 0x2c7438143098612 0x27dc71e824f052a 0x140c67384890aa2 0xc2618487930392) (w 0xc243ba82ed0f39 0x2062176c10b000a 0x37a424e43099cc2 0x1e642b68309164e)) (q (w 0x304c56d8d4b0f1a 0x178c3c884ab1232 0x2e2184c7950f42 0x14dc36181b50d16) (w 0x18c02e836506ea 0x102c28a8a81071a 0x123c05f85be8173 0x140432e8b270e56)))) (q (q (q (w 0x1a5434d869d0d5a 0x77402e8041068e 0xd5c288819503c6 0x15ac05c835306aa) (w 0x235c2c3857f0b12 0xbd4139840b184e 0x2f5410485030bd6 0x75c28a878d0f32)) (q (w 0x1e743ca87a10f22 0xc243cf4041800a 0x12b440840418082 0xb6419888b1094a) (w 0x13445748819066e 0x2f543cf85e312ba 0x1e5402088eb0f26 0x143ce878d0f32))) (q (q (w 0x10617687290f42 0xbb439488811c85 0x10602087750392 0xb1a05cc1a303f9) (w 0x7a205fc703052a 0x31f403b81fd1d52 0x15443a380bf0352 0x15fc60d870d13ee)) (q (w 0xcac0e4804119ce 0x151c3ce40bf8082 0x393405c41e9800a 0x306c1498ea90e1a) (w 0x33142bf8a4303de 0x140c67385510b42 0x7a405f82290e8e 0x2e600280410392)))))))) (q (q (q (q (q (q (w 0x2fe1d98c7f0311 0x62610c8915122d 0x2e400285eb0f39 0x172c05f818883d3) (w 0xafc41185930b22 0xd940da81950a6e 0x1d1c01b89fd1062 0x140c020878d0f32)) (q (w 0x7a4114800305ba 0x2e43c9877504e6 0xde002879d0e52 0xe4422f80631c1d) (w 0xd4c05a8e190aba 0xf5c47b88e10e06 0xd940e989350742 0x1e343cc852f0a62))) (q (q (w 0x17ac11485030eea 0x1e743c98bd50172 0x14a410341e9800a 0x143ce81e917aa) (w 0x7a601b810b0082 0x2fc0f7c2731191 0x10a44a881890bea 0x17ac11487750e06)) (q (w 0x1e743a380410172 0x74c0e781b5000a 0x81e28181e90a6e 0x17d448a81af017d) (w 0x2f5432b40bf8e8e 0x73c10380bf0c92 0x17ac11481e90a6e 0x140c00280b90f3a)))) (q (q (q (w 0x128434040bf8082 0x178448a844f035e 0xd84275864f0b86 0x33ac0ce41af8e8e) (w 0x7740f0806300ba 0x10a40c4821b04e6 0x8e40d78703016a 0x6d40e781d3017e)) (q (w 0x1e343a381e90a6e 0x2f543cf87750082 0x17ac11480370a06 0xde00280b90f3a) (w 0x1dd41398e930f29 0xde01b857f0172 0x18e238852d0c9d 0x15fc2748d190f35))) (q (q (w 0x1042a6840b184e 0x1e7405c8775006e 0x1041958795000a 0xc542bb8b0c806f) (w 0x6d46b985528083 0x143ce853b0a42 0x2e601b87b70f2e 0x172c16087f11101)) (q (w 0x1e7a05fc03708e2 0x280452485e11916 0x189432a84c9106a 0x1e5c3ce853b0452) (w 0x6be0028433006e 0x86c67989bb12e1 0xc646a98895141e 0x1e643a380bf1182))))) (q (q (q (q (w 0x14ec11487950f1a 0x1e5c3db8daf0866 0x6bc002879d006e 0x352418c80b8817f) (w 0x14ec3ca80bf06ca 0x1401b87970f3a 0x5fc2bf881e8173 0x195c2f78dd310d2)) (q (w 0x1e8419584e90f36 0x1e7429d82290172 0x10cc01b8797000a 0x2fe0768d108173) (w 0x329c3868e291075 0x1284264846b0b86 0x5d44c48481125a 0x8a405c87290e8e))) (q (q (w 0x10cc3ce80371d2e 0x2e63cf8795000a 0xcac27486570f35 0x37a45938794835f) (w 0x178c606895d1ad6 0x6bc3d087b71492 0x3a5c11480b90bfa 0x1e5c3c687990866)) (q (w 0x2e6002879d006e 0x1e7c3c9894b0f29 0x1e743c8817317aa 0x7a601b80b9000a) (w 0x2e0c46380450615 0x1e5c74b87b1104e 0x1e643c682e7006e 0x2f543cf879309a2)))) (q (q (q (w 0x1e7405c879102e6 0x1e4c2688a27000a 0x1e440b98bd50f3e 0x5ce002879d0172) (w 0xd4c41984c1089d 0x102c27b838d0992 0x5ec195896f0e1a 0x1ec4002879d1d2e)) (q (w 0x23ac3c9803710fa 0x1e440f487a10e52 0x13bc1c641e98172 0x113c1ec8353040f) (w 0x3a5c3d881e90942 0x1e4c01b879710fa 0x1e7405c879111d6 0x13f20f4c729000a))) (q (q (w 0x30c4c442298556 0x7a405c87910f26 0xe2468b40c38f2a 0x262420584ad0726) (w 0xdac3b6879f0473 0x150449680c30132 0x1e643ca81e902ea 0x1e5c002879d0f1a)) (q (w 0x30e05c8791006e 0xcf411f82430a41 0x6d451141e98c8a 0x1e842648c4710d2) (w 0x15041b581731016 0x172c2e180370f2e 0x30c21287930832 0x1e743ca80b90f22)))))) (w 0x5800a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66527433515093),(2,1474612),(3,10773137257317103992836),(6,1892533),(7,119860593524869),(9,163),(10,119860593524871),(11,77077544378092645520654468),(12,119860593524883),(13,1335320),(18,5050891985501732191076794517225604),(32,139104865714349),(40,136904701485197),(44,391835709717291015),(47,123615875086324776118198292),(49,631424986422665533904655990951),(50,22541666254865),(65,71334740884036637108084869),(70,1148512474322190489),(76,139102516093015),(79,122060220833945),(83,1121523314164293729),(87,325344506112160958454547081653755910340632),(95,972865490711093381),(98,9408915962161721131174),(99,972894631259308211),(109,57180846399558),(121,138550613057660),(131,756665217517879376),(136,463924094242054169),(145,1116997172468170904),(149,15089819494550180372486),(155,1139510223473844372),(161,121502544691217),(164,139649050722388),(175,67404108418090684514402440),(193,548888),(194,101165338525717),(195,6510329873),(196,9408857406568056324258),(197,9372081020809457844379),(198,9335070434673412186245),(199,544974042382540825),(200,140204712763580),(201,66498853138104391186382856),(205,1315075283132653572),(206,1315079681447600132),(210,69827377479733),(215,140204646006999),(217,810742502202318980),(219,140754602934456),(222,4686017986905543950381),(223,631419243545384495549795942532),(225,891808944829300871),(234,1035923583082487942),(237,572025876179689504),(239,9408961000906035503239),(242,126457663250599),(243,828761849185280148),(244,468430990793367584),(245,9798992004),(246,136903425990740),(247,90716688949286),(248,76170444013856571874508940),(250,69823015288879),(251,1319612968828518444),(258,6493974574008512905351),(259,3837359668728485691460),(260,16979255381),(261,4649056922773817245740),(264,14647097636781151133702),(265,8338910223147298226285),(266,16644374633),(267,4665503919507254193342528932225172),(268,102266259734690),(274,1139528367697231896),(275,7674638256168252833927),(276,309514329667076999896671682592),(282,8191345249715840295060),(284,20771337627078145718944901321753567250),(291,1139537711398584407),(294,105016045478050),(299,999917878961823879),(300,1139528367697362984),(306,1044903837657636884),(309,59378996977705),(319,68726725238869),(320,1139547059529613432),(321,105015374389413),(325,563000534983155748),(331,8043753310768959438996),(333,981897982156013608),(334,12617949353),(335,959366236432547864),(339,136904701411492),(342,7231938918596048126085),(343,27381252195),(350,1148517422460141730),(362,391835709247488007),(363,67625804152854),(364,2535563673064706714421764238442528),(369,9372081034555299414190),(370,9445872504003532390573),(372,66526292647977),(373,122609976647877),(375,7895963125465462652936),(376,1044962122311327879),(377,68727664451629),(387,37480611392548597437677612),(390,986407079945846932),(399,544979540074897433),(401,140200551743650),(402,140202632241312),(407,876630),(411,572025878663061551),(416,990910129816895621),(417,32039855016569794759639046),(418,9334863232799689334808),(419,32039670540121858879045636),(420,999903583431557262),(421,136903896260761),(422,7969961802832651796612),(423,950348591616016516),(424,2576175536713659888930002244747324),(428,1459212463857246212),(433,116561924366468),(438,990895282383364229),(441,4058752127208035393543),(447,126458200178887),(448,1121523314164293758),(449,126457663250566),(450,137453853434069),(452,1787965337627672585),(459,9445872489157440684194),(460,1148536116372553888),(461,12147957908),(462,53332622827552),(463,15053020595190753755202),(465,4575283464424686731308),(467,57180980633648),(468,959356890315292805),(470,103914922221588),(471,70126220951342823417462991),(472,9335074939369866657940),(473,119861063303365),(475,1153061707238965408),(476,114906213711913),(479,14027440325),(482,5111684741020732039563209436364933),(487,67101286599811677779976279),(490,53332153065494),(494,59380607868976),(496,1148557009912299708),(497,8523538511),(499,139104999932077),(500,29139474259987),(504,7637744768020833730696),(505,123615875086319827846053892),(513,15053020599039849799746),(520,1035920281392980064),(522,69521204589670399416148116),(523,68725181653069),(529,563003285440167961),(536,981902380739747986),(539,207993875794645106553874718726),(544,1783494178089844768),(545,11953958580309222031364),(546,67103316034376716024881177),(547,11953981098307762044977),(550,140754602827983),(555,136346421501969),(556,1035911485299957784),(562,4504923414151070052793703688295791746085306418),(564,67103352950386161726840915),(579,468418346409451527),(581,57179973738535),(582,12349513876),(586,343039854211723082602401361896331794972710),(587,999887088542425223),(589,495453137709432877),(591,9224371956933029675195),(602,31435023059277269992579092),(611,138553297895631),(618,74959046177398833338679416),(621,8559852246888528388117),(622,311992929939422362203222278210),(642,9297969744653746610197),(644,572025879132758064),(649,1044942874078519316),(651,8389484597),(657,1117014767808594072),(658,9298226487219660783764),(659,138546787311701),(661,120960776315027),(666,9187437916593795047572),(684,53330475032593),(687,8117549295912521187534),(689,98417364082708),(690,20605184110272963916698432820180697120),(691,101166412406917),(692,68722496839697),(696,990909030104408212),(697,1639378441399271468),(702,138554371571884),(711,17114325164),(716,124257968726189),(717,139654017433774),(722,981897982155833478),(725,2576128490155799620174094440710188),(732,8117540287063461625989),(744,140202430939289),(748,140203303690415),(758,9408965499558397722784),(761,68725852823612),(764,124259512541371),(765,1144052860663316666),(767,14905541226990418739244),(768,7895895594564756512854),(775,1819512527668027438),(776,1139537157682937943),(777,307042379040096807564398149676),(779,69823804758733514997424190),(780,2150173131189781296628164591108116),(783,8560280159230396498068),(788,9335178530960543432866),(795,136901949595795),(796,122058542620814),(801,6198664521646495924264),(812,999903581216841870),(813,238708374114467845),(814,1769950938648330244),(815,76170886807767536089759877),(816,1153061709319880894),(817,9371909852130196578344),(818,1751958533056086060),(819,1823994134176776196),(820,1121513415942283412),(821,1842008532686258180),(822,9297848144166682435708),(824,3350793),(825,1121523315641000132),(826,3252501),(827,990910679573217433),(828,3318037),(829,3350805),(831,3252503),(833,262470492037476332793191841836),(835,88859885128367218314510359),(837,3219749),(838,3252517),(839,9408960992658691424352),(840,1010196854899879903752933097504),(841,3350821),(843,16711590036),(844,140204444541135),(847,1769972931565568044),(848,122060555886739),(849,1783483730447679532),(850,131398619635760),(851,1819512527466643500),(852,1842030525603495980),(853,14352044320389790793794),(855,307041169819187842249151594562),(856,25389877416324768745963524),(857,115459056894099),(858,76775349875234926925299846),(859,1315075283132653589),(860,68726725247029),(862,3252549),(863,3318085),(866,3252551),(867,3318087),(868,1472713363241877508),(869,14942340130748496445506),(870,14698602694),(871,4612122915425703338009),(872,5704802357),(873,15053034108739421585474),(874,563003285440143392),(875,11953958580309893677126),(877,3318109),(878,9335043388883439091857),(879,17614380554937997909390970015904743490),(880,3318111),(881,126458334470291),(882,1153061707238989984),(883,463918594938707993),(884,7895967656007152246870),(885,756685010740740136),(886,563003286044188697),(887,1139528917520515253),(888,1143994578694602878),(889,37480722203628425615786028),(891,2515281262251871051044695214489666),(892,963850593599782998),(893,9445872506202891190434),(894,9372080965826292457557),(895,684627416702812184),(896,53332488708183),(899,262472304688200871703444914192),(900,127006345199788),(903,15089733919008555704326),(904,4563738641),(909,77380661420840224699170990),(913,34087612129297),(914,50583239294995),(917,123314344747336099095494722),(918,131407076188334),(924,631424984909501030225337253936),(928,140754468642997),(930,126455112474729),(932,1139548159443583138),(933,2150098844208105591415719610859524),(934,14831853593),(935,2150098844208105591415721020260358),(936,761196308224704648),(937,828761839386173448),(938,761196308224704657),(940,140754602909886),(942,3837386660635610390535),(943,1135037412521058476),(945,136901614051380),(946,9408979025202364735701),(947,1117012568181407864),(948,123315045764145495862165536),(949,140204713124055),(950,56630687506451),(951,968389381893922848),(952,495453140528414807),(953,65289927214886079861416034),(956,68725987065941),(962,307041169782294350802996265026),(967,1153061709319733421),(973,1153061707239317694),(978,105015240130704),(980,720660612707876925),(982,1148519071996018850),(985,1076486769678467225),(986,1819512527735136288),(989,828746454008995975),(991,7181500513),(993,4649079464411789738028),(998,3911124121526621863942),(1005,67623992074276),(1011,14942245541958624911366),(1021,22541531938823),(1023,626473221579487993902376812576),(1025,15503655084),(1029,56631157776466),(1030,463924093772251215),(1031,2515288688985080321183901410467860),(1033,101167217877125),(1034,12752191669),(1035,68723033841696),(1036,69827377741886),(1037,828753599425126503),(1038,1121523312151003272),(1040,631424985906125165845961572519),(1041,17114554581),(1042,8191282214715092369552),(1044,806241651421102225),(1045,136904768684213),(1046,81916367994905),(1047,69825901084731),(1048,544961945942655001),(1051,1130524467246309524),(1052,307041169708493863709275947074),(1053,122057334734993),(1054,68723637919785),(1055,1148557009912430812),(1057,262472306053458114634320543810),(1058,9445872513898734149794),(1059,833250051756556328),(1060,1148557009912398040),(1061,544996034964226096),(1062,17114267814),(1063,17114267826),(1064,28412966872728175315566596),(1065,43985028849689),(1067,17114267829),(1068,118759605084296),(1069,563003285440184340),(1070,104463940657294),(1071,122056126701710),(1072,37480537763218633274179632),(1073,626473224678572532830096982048),(1076,140204511707358),(1078,57177356402705),(1080,12752191635),(1081,9371990951566763475142),(1082,77380587498732848208527522),(1083,563003286044237904),(1084,140202229817554),(1087,8191322758102626467848),(1088,101715093651496),(1090,25994340362177373765050388),(1091,47834460618772),(1093,468412845562855429),(1094,990909029164671124),(1095,1148557009912398008),(1096,15436669071),(1097,1153060607593250925),(1099,14161477798),(1100,9335052421375286984858),(1101,92368640614409),(1102,382843355748802580),(1103,69825901346878),(1104,7969961814928621822062),(1105,1507491),(1107,127558517235917),(1108,54432000286740),(1109,6789122479188067098759),(1110,6493974569610265034885),(1111,990909030104334357),(1112,69827377725500),(1113,127558517137614),(1115,122060220833863),(1116,69827377725493),(1118,9371909869178868465806),(1119,53330340814865),(1121,136904768684185),(1122,68727664771125),(1126,66498890031592538605486150),(1127,1121513966302068821),(1128,1121523864994226360),(1130,88517196365904),(1131,59380607877161),(1132,572023680378134576),(1133,1819524076835520565),(1134,127558516318277),(1135,262470492258846274375257702404),(1136,1135034664614461636),(1137,8486258962214796730392),(1138,1139514621721690274),(1139,130299107868720),(1140,77380439978837199902269574),(1142,139096341872727),(1143,563003286044147789),(1144,136904768659609),(1145,1121514519010779269),(1146,68727664902197),(1147,9298203972522273767557),(1148,11990861078954968186946),(1149,101167217803412),(1150,572010484829167686),(1153,16980336855),(1154,1139538264241840292),(1155,382835108740366361),(1156,139100905914530),(1157,16711663797),(1158,7859141737249454276770),(1159,21104030009139818081447655068085469228),(1160,71333560125763488272449669),(1162,1148555905367113890),(1163,137454121795771),(1164,69827377856604),(1165,6510329948),(1166,69825498636313),(1168,1139538264241578148),(1169,118759605084308),(1172,1040450275608535175),(1173,14094074003),(1174,6510329888),(1175,4026867744),(1176,137997098647612),(1177,572010485164728345),(1178,117661570228358),(1179,6510313504),(1180,136904768675993),(1181,1153058409375523029),(1182,53330475188249),(1183,563003283896442905),(1184,68723637919776),(1185,563003286044188704),(1186,68723033899040),(1187,563003283292422169),(1190,495453140528291910),(1191,6510329881),(1192,137454121820307),(1193,26391030841369),(1194,57181114777608),(1196,53331011903513),(1197,109407916859417),(1198,8389607469),(1199,51682885181459),(1200,972894631594459229),(1201,122058542629009),(1202,140204511453359),(1205,53332622442513),(1206,1787965337157812228),(1207,6510313489),(1209,53327991832584),(1211,4026736657),(1212,103366442524836),(1213,1148554259388268664),(1214,572010485164728352),(1216,1040453574210543823),(1218,68723033874473),(1219,136901345706132),(1220,6510313497),(1221,9372062950879570657340),(1222,553977392339886100),(1223,563000536660877337),(1224,54407860551667615931891737),(1225,563003285439946777),(1226,68725986992153),(1227,7600851279873414643848),(1228,57181114777668),(1230,14610298737421724516418),(1231,103915996954786),(1232,68725651431484),(1233,563000536661000252),(1235,311992929976338370547801489474),(1236,1035941177349095608),(1237,382835107532316680),(1238,14966071328),(1239,6510067729),(1240,69825297104947),(1243,109414159106183),(1244,1139548159443697837),(1245,53332018872397),(1247,743160462191173657),(1248,140203706245310),(1249,828750302635261961),(1250,1044959372659425413),(1252,224857241894961),(1253,990895282853150867),(1254,12818284576),(1255,11946811558),(1256,7674638263316085088398),(1257,563000534983155732),(1258,12752191539),(1259,990909030103941253),(1260,120960776315013),(1261,1745043),(1262,7600851276025123946632),(1263,936832844864536709),(1264,131400163369054),(1265,623988277693590468266422337676),(1266,113260906021007),(1267,972878684850651272),(1268,98531291680774055686422596),(1269,563003285440167968),(1270,69825498677327),(1277,70125888864912949475049636),(1278,468400752277372953),(1279,57179302469649),(1280,69827176489054),(1281,127558852591782),(1283,8117414164280642797713),(1286,140754200355000),(1287,69825498570814),(1288,109413756452999),(1289,139654017376430),(1290,8338919220998489505940),(1291,1148555359436914863),(1292,468430991665971238),(1293,130857454854319),(1294,8486452634594114289798),(1295,8523669521),(1296,572014334193705008),(1298,554003234286264390),(1299,69827377872990),(1300,8597155632980245651604),(1302,972878685320454277),(1303,972894630654484501),(1304,136904701575352),(1305,136903627808965),(1306,14905541226988136898592),(1307,1040435979876712623),(1309,76472675441738631538278548),(1310,1004422578101199045),(1311,8117540287059971874949),(1312,1035944471051493460),(1313,1044962122310688903),(1314,1148555908521558220),(1315,131406136795343),(1316,69827377815646),(1317,9445881522747390787746),(1319,1022418282630906004),(1320,121510330744965),(1323,56630687973398),(1324,495453140528324646),(1325,56630687957060),(1326,21442624430087),(1327,12349513903),(1328,69825900970001),(1329,12349390911),(1330,12348547111),(1331,9408884439714182652111),(1332,2535571091334512887541831674511366),(1333,828753599424872499),(1334,122058140147872),(1335,17593863946245),(1336,97318457376933),(1337,11275468849),(1338,139654017433791),(1339,69827377872958),(1340,138004548583588),(1341,14228693133),(1342,17114243225),(1344,57181114761224),(1345,2150190453584585897409895756611588),(1346,1153061709319626942),(1347,810731502253547541),(1348,138003206561990),(1349,572024779621326918),(1350,17046528094),(1352,14429888659),(1353,3173137230899041058820),(1355,53332421550148),(1356,572010485097603104),(1357,9298280511169976664088),(1358,77078171589914098054824056),(1361,990910679573217461),(1362,1139529467276443829),(1363,122060489080992),(1364,1117015317564457080),(1365,554003234286264358),(1366,7315234848),(1367,558512880086581315),(1368,130299510718544),(1369,69825968529475),(1370,6494033124651959435400),(1371,1153060607593136290),(1372,53332018831392),(1373,68722496970784),(1375,22542136057878),(1376,572016533284118608),(1378,1130524467246309397),(1380,68725651243067),(1381,69827176046639),(1382,127558852427951),(1383,16912310325),(1384,103366241058964),(1385,9372062951427111821353),(1386,1819524075560017952),(1387,4612122914324513988628),(1388,68725651152941),(1389,8389361723),(1391,382828510462550021),(1392,468430992672809039),(1393,1148557009912258735),(1394,1135029716073300092),(1396,8523595835),(1397,990910129817288852),(1398,572024229395554336),(1399,69827377455136),(1400,108312969494662),(1401,22542136057876),(1402,468427692124086289),(1404,9408974522153566978238),(1405,76170185763930494244798588),(1406,127006345150599),(1407,990910129817288885),(1408,999912929481662609),(1409,118761684983879),(1410,2576173060229376662776970769694786),(1411,12752142375),(1414,1139547061006074044),(1415,69822142816288),(1417,122060220833990),(1420,1139547059999326328),(1421,9335115471767049961634),(1423,67103352950386161726840870),(1424,105011884048467),(1425,7674638256168252850309),(1426,562979093835259945),(1427,122408425186410819356295234),(1428,119688342092277903713206338),(1429,1004420928631717972),(1430,1121517267924459668),(1431,1148557009912430780),(1433,14027423943),(1434,92367097765984),(1435,1130504673687797908),(1436,122060220809287),(1437,1040450275608510599),(1438,999917878962077875),(1440,1035943925121351814),(1442,9445881521098660233422),(1444,8523395679932774629508),(1445,8117490733720645304465),(1446,7674638264415596716172),(1447,6493974569610130817159),(1448,139654017458350),(1449,468427692862636064),(1451,68726724984891),(1453,6789217068524472270909),(1454,6979977283),(1457,9408961004756541432034),(1458,1153058408234393753),(1459,815235105438089240),(1461,7969822200040766210183),(1462,131404995559591),(1463,972895729361166471),(1464,8486475169637500248198),(1465,1035946675981140102),(1467,972878684850626695),(1468,6913015887),(1470,6936754982421592703121),(1471,572014334193680422),(1472,990912328840544404),(1474,55615273738284145050394711),(1476,139102516609205),(1477,9187550532977523703905),(1478,4685941421315644186672),(1479,572013784035156053),(1480,56631157776469),(1481,828750302635237509),(1482,136905037242564),(1484,959367887847833733),(1485,118761685950662),(1486,815243901531111464),(1487,136904701427847),(1490,69825297244211),(1491,1035925232349929606),(1492,12349513901),(1493,57128128270896396512624776),(1494,563003285842878496),(1495,68725986926624),(1497,52232909922324),(1499,307042379040141845761037533250),(1500,137454457340082),(1501,69521425810964606207918214),(1503,68725986992195),(1505,999894786331918496),(1506,8120967235),(1507,999912929481842848),(1508,828750302635163669),(1509,140202162692249),(1510,69825901371479),(1512,6494042131851214160008),(1513,32040297616812779986280454),(1516,140202699489376),(1517,126457864577158),(1518,118761685926095),(1519,136904097587413),(1520,1121491976270921881),(1523,972894631594926228),(1524,7231938909799955103877),(1526,140754200355032),(1528,999917878962151559),(1529,8523669571),(1530,98967322140813),(1534,8120721449),(1535,999917328870793351),(1536,1139529467276443801),(1537,139102651064473),(1538,118761551241352),(1539,999912929481719943),(1540,138003609223383),(1542,69827377815614),(1543,9187518996780786917460),(1545,68727664771117),(1546,77682819007700592556933288),(1549,7382827025),(1555,60480119504937),(1556,131398619496489),(1557,68723033915428),(1558,76473782453511248071335969),(1560,122602056712224),(1562,9335178522163913654445),(1563,14698610903),(1564,11946737727),(1565,9445881522748464136354),(1566,9371990951566763212966),(1570,12349390995),(1571,17114218662),(1572,17114488998),(1573,53330340872209),(1574,7859141737249454194841),(1575,8120885333),(1576,136903493353625),(1577,11878776892),(1579,127558852477103),(1580,84122639843412),(1581,139654017433777),(1582,136900741767330),(1583,999917878961578119),(1584,8707908162161353261224),(1585,84122639843424),(1587,563017030610559046),(1590,563003285440069692),(1591,981897982155882520),(1594,4612240021110173220910),(1595,9408965508355497230498),(1600,563000534513369133),(1601,16040902799),(1602,138551150149807),(1603,2576128491667288936085707345477676),(1605,140754468946125),(1606,8117526762517664243845),(1607,136903694426260),(1609,950360688592978068),(1610,1022438075987951764),(1611,136903694426133),(1613,53332622811168),(1617,468430992672546863),(1618,1918569481602930360324),(1619,1139548151658323985),(1621,37782953658532082238308398),(1622,50583374045252),(1624,122604070322279),(1625,572025879535558743),(1626,6788897272265643180095),(1627,563003285574426644),(1628,563003285574426692),(1631,15235268792),(1632,1139532215988297893),(1633,16980025497),(1635,16711876777),(1637,977398225181523992),(1638,9408979025202230313134),(1639,9445872513898264248482),(1641,463924093771915289),(1642,69827176136751),(1643,122609573044256),(1644,1044931881915850887),(1645,1121515609998917656),(1646,1116976830227726456),(1648,12876304794493026664514),(1651,15973802153),(1652,8707908159415057555620),(1654,163426221028544491710826299398),(1656,32038674249289998237229062),(1657,60480119644208),(1658,1040455773099253903),(1660,119860593524832),(1661,2515291170608515828862765410680876),(1662,1139532215585275928),(1664,122060287959187),(1665,1153060608667254963),(1666,1067474069577007252),(1667,67103352950413652806238343),(1668,262472305979671137239970709570),(1669,1062977068563013765),(1670,572024230133956687),(1671,51682885648463),(1672,7969714099905478402181),(1675,119687567288493311217205314),(1677,12147957893),(1678,1148554260395049150),(1679,131404391710895),(1680,1071983720074371111),(1683,9335119967121145446562),(1684,572025878663061566),(1685,104464947290247),(1686,1071984270166999175),(1687,9298203972522206658692),(1688,14429618323),(1690,1040453574143393927),(1692,77078356178960822256238754),(1693,382835108136296470),(1695,69826236973103),(1698,468418345805676589),(1699,887266306565677081),(1700,572014334193483838),(1701,563017030140862524),(1702,69825498677335),(1704,549493036447842323),(1705,12819202210),(1706,122060220711091),(1707,959350843269759072),(1709,59380607877137),(1712,1315111018065862660),(1713,382843355748802585),(1714,7674566190327542120583),(1716,999917878961963174),(1717,563017031013433421),(1718,8707881132868953735300),(1719,5922721114836959459402475278508036),(1722,972895731106242695),(1724,68723637919792),(1725,12349513894),(1726,1842030525804879918),(1727,572013783833829438),(1728,53330475089945),(1730,8389492795),(1731,468430991464464431),(1732,999917328065298598),(1737,31434026881047496004640776),(1739,69827377856572),(1740,3837386685927330750489),(1741,4161241129),(1742,53330340872217),(1743,17614096554156082120614521895129235460),(1744,68723436593188),(1745,572024229798355023),(1747,25389988159855548839403526),(1748,68725584339012),(1751,8523726907),(1753,17614197983535865760865219207527497748),(1754,468418346275381273),(1755,3837206520499544596488),(1756,16845881510),(1759,15089828501747556081668),(1760,74961518347386873374245012),(1761,68726724976693),(1762,122056529264703),(1765,12752167081),(1766,828732157404700766),(1769,1148555359369805984),(1770,60480119504941),(1772,138001058357342),(1773,9408974522153567109310),(1774,495453139857178701),(1775,47830903496711),(1776,468427692258238472),(1778,468400752277233669),(1779,57180980633668),(1780,1819524075560099884),(1781,314468810091802611547632033836),(1783,1639378441399410732),(1787,972861642084851847),(1788,9408915964910768808070),(1791,9408965503957450866848),(1792,15089819494548301324294),(1794,29140078370836),(1795,8560307158836116242568),(1796,495453138984624189),(1797,891803995416363143),(1798,4021858607171692167176),(1800,1116977928732704888),(1803,53331011903495),(1804,468422194566078471),(1808,3136216737647807332357),(1809,69827176153135),(1810,15436415081),(1811,12349464745),(1815,572025878663045173),(1817,7342632901535245418628),(1818,314470321581096005162735452204),(1819,2535563671855448907461402672087084),(1820,9445881522744169005080),(1821,77078356178960822121545823),(1826,69825901346907),(1827,69825901322327),(1828,1139548710004695209),(1830,837766848812695697),(1832,1153058406153371744),(1833,117661570228367),(1834,468427692124217361),(1835,122602459422802),(1841,2576140874392338483305826174320684),(1844,756688308402987032),(1845,127558852419759),(1847,56631157809239),(1849,2150158270771006118239079124811820),(1850,140754200232089),(1851,9445881522747927412910),(1853,999912929481719953),(1854,1121515065209725064),(1855,1121515065209725076),(1857,468400752277372935),(1859,9408843893572164190248),(1861,572016533216559145),(1864,53329065615380),(1865,60479649480745),(1866,136904700600361),(1869,1677885457),(1870,15503605935),(1871,626467785914823264191076696196),(1872,91812442480665),(1875,7382769705),(1878,990909028627644563),(1880,1153060608667181244),(1881,139102718173331),(1882,9335047913926496157736),(1883,14831853600),(1884,8560307184677793996933),(1885,29140078297108),(1889,12683911200),(1891,32989308690452),(1892,16711999657),(1893,59380608016425),(1894,69825901346903),(1895,8523413689382341042342),(1896,66527836340304)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610774 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa01bc5c51041 0x392431040b98ade 0x5ce03083948187 0x8fe303821f0b51) (w 0x2bea121c3470875 0x17d4325426b81d6 0xb9e2728a9c8557 0x2802176c00d0009)) (q (w 0xb2c62642f59516 0x149c3e84309851a 0x3a40f5430b8fbe 0x35c56b434781f6) (w 0xf6617e8ac886eb 0xa217c41910b5 0x2e9c5e844558e8a 0xa246a8445f83aa))) (q (q (w 0x123e02582c48913 0x1f1a24ec0f30e79 0x1f5a280c7d50006 0x23b43ea45078c22) (w 0x14b6256890e8a53 0x14322a9c5e311e9 0x153c28182a70ebe 0xfec4e8455d8366)) (q (w 0x162e1068b510b36 0x367a2d0c30118d9 0x5d44d545bf81a6 0x183c51a45eb80d6) (w 0x11dc1854611961e 0xb12313c8c311e2 0x32cc39f464583a6 0x7b4397468188f2)))) (q (q (q (w 0xd84497877a8d37 0x1ab674a877c8d3b 0x3ae447b83610ce5 0x303c339c54f0a06) (w 0x340028993198e 0x144c98c0e8d87 0x33467646d9801a 0x208c00b4703854a)) (q (w 0x1b644a881eb173e 0x2e2c31a8cc70d86 0x194c34c854f0a06 0x19cc0f5401797da) (w 0x1e2231ac50312a2 0x331c00b86c39d2a 0x1b6626d89a2802f 0x140c5c5857f1d4d))) (q (q (w 0x153c46180170e4e 0x3a9c3934017998e 0x2e2c2bf84790e1b 0x1ca600b854f0a06) (w 0xb4c0ef86531419 0x5c5cf872908fa 0xb0431e865283bf 0x140c5c582d3141a)) (q (w 0x31ba394c2950a9e 0x1a042fa8699004a 0x1ca423e873112a2 0x15fc00681df03d6) (w 0x5c2a785031716 0x1a06313873c83bf 0x77e764854f03be 0x17d434c80250031))))) (q (q (q (q (w 0x834281895105c6 0x96006855d041e 0x213427185d50555 0x284c0df82ab8656) (w 0x7ac0e98b9f06f6 0x11f42ae820d004a 0x3476481df0216 0x5c2a785031716)) (q (w 0x77e2be8c60837f 0x31432080a708e1 0x173469783a10b36 0x7ac14a842d159a) (w 0x2e2c0df847305e2 0x29e00b854f0a06 0x31616085d50c95 0x245419185cb08c6))) (q (q (w 0x153c28185d90312 0xdee4a386c2837f 0xd9405680af14e6 0x166c4398c5b04b6) (w 0x4c5c58477037e 0xe844598051002e 0x2e542bc85030a9e 0xd7c15381a9005a)) (q (w 0x2be0068005014e 0x1c14231c3011895 0x6a4539837b0d02 0x11e40068005054e) (w 0x15e443981890862 0x14cc0e7835f172a 0x153c00483a1126a 0x2bc1d280130a06)))) (q (q (q (w 0xdee00b80a70016 0x2cc05681590189 0xc8c53885cb06f6 0x21cc0e78189122a) (w 0xb405789350a66 0x2e5415385790352 0xe84028835f1166 0x5c009854f0a06)) (q (w 0x18a00bc0a70012 0x5fc23e82ab0856 0xcac27180b30bea 0xfec459800f0b36) (w 0x1462a785031716 0x2b2057c3ef0825 0x140c5c580af00a2 0x264c34e40518a9e))) (q (q (w 0x1c340ba86c30602 0xbc40e8b8b0afe 0x140c00b88e115e2 0x29c004800b0a9e) (w 0x7b2062c00d000a 0xd4c06286270b42 0x1400b88e111ee 0x29c2a78503001a)) (q (w 0x29e2ec8188802f 0x144539840b0b59 0x2fd40168a7100a3 0x15fc5ca82a70ad6) (w 0x3b240068e9f1716 0x316281854f002e 0x24842b5827d00a1 0x2bc401780330a1a)))))) (q (q (q (q (q (w 0x11c474f842d018a 0x73c1d08a4707f2 0x2e2c2bf853310e6 0xbc40068ec9002e) (w 0x3a028c54f0a06 0x31842ba8e9f1206 0x1441bb8a13041a 0x5c2a785031716)) (q (w 0x962028c00d1d92 0x8bc59740c59d2a 0x21240df89210aee 0x140c76480c500a2) (w 0x14600b80130a9e 0x7aa062cec90d59 0x183430a89511d72 0xebc2cd820d18c2))) (q (q (w 0x11cc49d82f1084a 0x140c2a7800d1d92 0x5c12380c482b3 0x1d940ac40c5801a) (w 0x2e2c02888f1018a 0x5e00b854f0a06 0x1ad2028c4e3154d 0x8cc0d983a10012)) (q (w 0x140c5ca82a711c2 0x154c3f540c58a9e 0x2e542b580050fda 0x3a6c38b4159801a) (w 0x22cc06b80ad04fb 0x286c12d87330f8e 0x10ac48b82191cd6 0x140c2ba800f0be2)))) (q (q (q (w 0x2fd400289390026 0x8cc0d9802d11e6 0x153c153800d172a 0x172c163425b86ee) (w 0x624191838106f7 0x96c0ac86250bb2 0x8cc009854f0a06 0x11ba0accb95054e)) (q (w 0x14bc0df8bed0c76 0x1920dfc5030a9e 0x1ccc3e3871701ae 0x2d441fd80ad0efe) (w 0x73c53881bf10e6 0xb40ac85330a5e 0x2fd411981b311e6 0x142818b95054e))) (q (q (w 0x153c49c8013001a 0xd947508532815b 0x9cc035854b0722 0x153c281877f0e66) (w 0x153c49c80ad06a6 0x91c32940ad802e 0x153c4618bed0faa 0x35c4434159801a)) (q (w 0xcfc0b78050837f 0xc040df87c70766 0x1dfc39987d504e6 0x212434c863d0fd6) (w 0x142a788c302b2 0x3120accbed001a 0x19cc1d28431014e 0x4c2a7850311c2))))) (q (q (q (q (w 0x2e5411981b30016 0x1f52053c2a7001a 0x2c697425b848e 0x17ec2e686350862) (w 0xe841d581df041e 0x2d8c0e982b9126a 0xd4c0ac85310a5e 0x230c518825b014e)) (q (w 0x2e006854f0a06 0x77c5dc820f0bf5 0x3141d083ab087e 0x11f42a7850311d2) (w 0x14543298e510572 0x74c297800d0016 0x29e281854f0a62 0x31840ef83cd0189))) (q (q (w 0x153c2818a13041a 0x1f1c21f85cc818b 0xd4c10781bf05c6 0xae41d088e103be) (w 0x3142998873039e 0x29c39986531ca2 0x2c2a785030a2a 0x7aa053c00d000a)) (q (w 0x1f1c1ad88f7004a 0x153c2818353037e 0x16a2012c00d000a 0x945ca856b0a96) (w 0x1dfc139857f173e 0x6cc0048934804b 0x345ca82a70466 0xaac1d940c58d32)))) (q (q (q (w 0x945b680c508fa 0x2d8c34c800b0e66 0x2b42a78503014e 0x5c05687d5002e) (w 0x23842bc87088017 0x140c5b1863d172a 0xb4c50686530a9e 0x29e43881ea804b)) (q (w 0x8dc24a87110e2d 0xbc0ef850d045a 0x29ec053835f0072 0x14cc0da802506a6) (w 0x18f43228c63126a 0x1dfc329869916c6 0x2c16988f1141a 0x2b4006854f0a06))) (q (q (w 0x8243ea400b802e 0x96c47881ed004b 0x342a780ad0016 0x7aa005cec9002e) (w 0xfca006cc8d1d5a 0x2b5200bc0d3019a 0xf24057402f964e 0x2b618186a8814f)) (q (w 0x2672057c01700bd 0x334087838907aa 0x17e02f8768818b 0x12320acc99f02ad) (w 0x1b3c29341bf81fa 0x105c34141df8412 0x82465b85268467 0xa9e078873e84b7))))))) (q (q (q (q (q (q (w 0x49c05f806f069d 0x7c404b8baa8557 0x109423984488573 0x3c52885b885c7) (w 0xd3e04b8ab4801f 0x274a1afc2771895 0xe0625583010db2 0x1f1a1d2c2ff1c69)) (q (w 0x109c1864025804a 0xebe3c284fa861b 0x5a21e4c6511495 0x2df21e6c095065a) (w 0x4c41e682bd133e 0x542d240e781ce 0x161c65540198032 0x12f42628018879b))) (q (q (w 0xfee1c4865a87e7 0x105e25c84bf0031 0x2e4a218c9930f89 0x8b4685443f82fa) (w 0x1c2c44d8de0892b 0x10ac270849e8973 0x13245ef8662893f 0xdd61ba84f90ef6)) (q (w 0x292225fc56d0dad 0x130417144e3964e 0x13dc2668bb68a9f 0x1e022a9c40b13da) (w 0xd022aec00b179a 0x5c08a457981f6 0x13ac743457d9b7e 0x168627585ec8b37)))) (q (q (q (w 0x39ea2d2c47f17cd 0x34c08b45ad89d6 0xed414d45b980c2 0xd9436b45ed8d06) (w 0x12ac3bd842508e2 0x151c20584fd08ca 0x2c9c26684d30992 0xe2405d80bd0d7a)) (q (w 0x1ddc3c18b290236 0x2f63128663022a 0x1f60588b2300f9 0x2744054804d17b5) (w 0x1f2232c891010a 0x1df22fdc89117b6 0x1baa30ac77b0006 0x37a2313cc8d1d5a))) (q (q (w 0x22bc3a541db83b6 0x16c57f800504de 0xe341c9835300c2 0x24f4120892d09de) (w 0x5f431382f7067e 0x12e40ba87830eee 0x10941be83650942 0x2a440c686ea8c6b)) (q (w 0xeb4586418d9206 0x15d4281800b0a22 0xd4c5a98242875b 0x46c030805b075a) (w 0xa6c0c6800501ae 0x12ac3c489030a06 0xddc1be86350ef6 0x36c25081750f06))))) (q (q (q (q (w 0x335c0b5418d86ca 0x90e047804d0162 0x24d41f583f700f9 0x251418c825f0486) (w 0x1f60ba810b127e 0x10641a9820708b5 0x1407e8aa308a2 0x190c3bd817d00fa)) (q (w 0x6343be847f0006 0x1e1c25c810b0942 0xd0203ec3650016 0x1f44c4418d94a2) (w 0x1b74106883a80fb 0x1b72103c4c301fa 0xb74261817d14da 0x42c2e78743040e))) (q (q (w 0xbe41bc85ec8487 0x3a475d88850dd6 0x1412180cb01f6 0x1d0c3c18777040e) (w 0x240c1b284b902ea 0x380405e43ad8efa 0x1dec55c839f09ba 0x5d43c18777075a)) (q (w 0xc32143ad8992 0x1a2405d800687d7 0xbe430786650cce 0x22140f4806100b6) (w 0x32c08d81151d76 0x1ddc1038243000a 0x1e040ba87430f06 0x1e241b284b900fa)))) (q (q (q (w 0x166423240bb87d6 0x379c19184ff06a6 0xeb43c5816b15c2 0x22443a18bb3017a) (w 0x2ae425c817d07d6 0x1f43c0817503d2 0xd9426480bb0ef6 0xde414d42078f12)) (q (w 0x1e2c0d881910dd6 0x2a441898b2915a2 0x35c067800512da 0x240c10380cb01aa) (w 0x5d455c83eb0efa 0x1e0c26480bb0ef6 0x166205dc7890eee 0x147c41d835309fe))) (q (q (w 0x16c52e85fb0722 0x1d0c0be80bb007a 0x1f43c081750216 0x24b426483650972) (w 0x24fc00240bb82ea 0x11fc0b58aff0632 0x1dec1a9845102fa 0x128427784ab071a)) (q (w 0x224408580cb1312 0x1f405d84b90b9e 0x119205dc4c906ca 0xc64191833d04be) (w 0x5f405e816b0f16 0x1f4448874301b6 0x2ec26483650972 0x5d4496898902ea)))))) (q (q (q (q (q (w 0xc043ed88f480fb 0x2f607e80048177 0x1dec23b89950e4d 0x1dec4ca8788819f) (w 0xc0464b89d28323 0x18943298b65000a 0x2d02103c7890956 0x11ac6b4846f00a6)) (q (w 0x1bac0bd8a2c8487 0xe4462f88588723 0xe4643c842d09d2 0x274c0bd80cb042d) (w 0x11bc1c888470602 0x173c103878b09d2 0x1dec25583a10016 0x6443938789019e))) (q (q (w 0x10940788be6819f 0x2f7a0c8c0cf08e6 0x6443938175135a 0x1a5c00240cf819e) (w 0x15c2103c0bd0323 0xe4652b82178832 0xe7c4ce83fb1b7d 0xeb61da87830eee)) (q (w 0xe441d682171019 0x1e043b684c102ea 0x133c1ce42178016 0x5d45d682168723) (w 0xeb63bb8388842f 0x1c2c043817d1ac9 0x345c27d83fd0146 0xed43c18777075a)))) (q (q (q (w 0x5d419f80570206 0x1bac08a811b0602 0x85c06580fb01d2 0xd6c22840a382ea) (w 0x11e407882178982 0x81c3be80a30e4e 0x39fa051c0cf0f12 0x175c42643ad82de)) (q (w 0xc044e98c6d09b6 0xdac47e878b0956 0x7541f5c00b0f02 0x1bac098814f190a) (w 0x5dc385808702de 0x28c3bd800b0532 0xfee067877d0f12 0x5bc1fd82d31155))) (q (q (w 0xfee1d681770e16 0x2403a845f07d5 0x1df400583ad07f6 0x1e24051877b019e) (w 0x5dc385808702de 0x2ac1e18be8875b 0x1d440982bd012a 0x39a1f5c0870e86)) (q (w 0x1e2c1f586eb1cae 0x1e043a1836b11fa 0x39e3dd841b0016 0x1c2c1d68005108e) (w 0x1df42e7816f02ee 0xeb6051877b019e 0xf41698bbb1099 0xc044e9817b0422))))) (q (q (q (q (w 0xfae255800b0eee 0x39a1fdc4ab12dd 0x211c1fd870b02fe 0x345c1f580050b9e) (w 0xed426487830eee 0xdac27c88fd0f16 0x1e24255800b0f02 0x1df4051877b075a)) (q (w 0x1a5c4c840e7819e 0x12ac07383ad8e4e 0x39e051877b0f12 0x121f5c25b0ef9) (w 0xc044e943fb81de 0x3be077800507fb 0x1dec07380cb07d5 0x3ba051c0cf0146))) (q (q (w 0x33e06587890956 0x33e06780f10ef5 0x39e5ee84e10535 0x139c23783791739) (w 0x264c0028c370536 0x33c39380a30f12 0x10940738bde81df 0x39e077877b0146)) (q (w 0x1dea077c90b0009 0x117e06583eb1046 0x4f60b6813d02d5 0x3a4375809b0656) (w 0x117c14d84eb01f6 0x26e06583eb0ef6 0x3aec22fc52d1965 0x2f449f897d0636)))) (q (q (q (w 0xfac3bd809b0f16 0x2c3c087770efa 0x11c204dc1750196 0x284437684c9085e) (w 0xa346bd8a5f03aa 0x26c065800b059a 0x1c9c3bd84ab1322 0x1c9c04d80e708e6)) (q (w 0x26e3c480a3019e 0x1052067c56d0c15 0x11dc37180e78556 0x5dc0ba870b0e4e) (w 0xfae005874302de 0x1c2a20ac17f1a21 0x2fc4375841512de 0xd2c14d86e309ce))) (q (q (w 0x26c3c484ab0016 0xeb43bd84770146 0x1dec04d87890956 0xeb6273829a8697) (w 0x28c5ef842f8922 0xd2e04d834b165a 0x1e2a148c2910009 0x12e618084eb1162)) (q (w 0x5d439388470a69 0x12e427c84db82de 0x1e2425084910536 0x132404d80a30b9e) (w 0x12e62e784da8923 0x31608a80c50231 0x34c3358391073d 0x3140818ddf12e6)))))))) (q (q (q (q (q (q (q (w 0x5d45d684f9095a 0xe241c8899c89b7 0x12b4062810309b6 0x1c9c0ba8bad09f2) (w 0x13243c1877708f2 0x36fc0698eba8a5b 0x12942568683073e 0xdd449f831b063a)) (q (w 0x1e0c3bb84eb0f16 0xdd60ba83d70602 0x2eb427c84ad0189 0x1e0c3bb817506ea) (w 0xb4c5b540c58992 0x3aec73982a486eb 0x166619d833f0482 0x13e22ebc7830eee))) (q (q (w 0xc042eb85ed894a 0x175e2648c9b0992 0x1baa2fdc4ad09f1 0x19ec06e801d06ea) (w 0x175c05b85fb073e 0x1e0c3bb845d0bda 0xf5c2e584330992 0x106421480c50e4e)) (q (w 0x1c2a20cc77d0896 0x10640b781770556 0x10a414d80c50e4e 0x644296844b084e) (w 0x28c3c487430922 0x3161a5877d0136 0x1e042cd8b8f0f15 0x28c062877b0016)))) (q (q (q (w 0x2332062c34b0efa 0xdac255877b0942 0x15f220cc00b0f02 0x1c9c00b897300c2) (w 0x3894205841908f2 0xe7c255877b0016 0x1e0c2568777094a 0x106618c8940802f)) (q (w 0x208c14d83d7002d 0x1c2a00bc4ab0ef6 0xcfc13684279076 0xf5c3658de90436) (w 0x12943a187830eee 0x2c3c08d7f095a 0x136c4b1889a84db 0xc3409a84790e4e))) (q (q (w 0x35fc18c826d0536 0x1ddc00b878b0cc6 0x1e04255877b0f06 0x28c0c8877d0016) (w 0x1e2404d834b018a 0x5c1808190802f 0x2a200bc7890136 0xcc15c419193c6)) (q (w 0x1bac313829b147e 0x1a846fb8451061a 0x1c2c393829908f2 0x5bc0bb81750972) (w 0x1284255877b002e 0x1e2404d80c50146 0x28fc0198190802f 0x114431382990dd6))))) (q (q (q (q (w 0x37dc0b784b90d42 0x5d439380c508f2 0xce04d81770e16 0xea20c8c14b10bd) (w 0x1bac03a80a914e2 0x2140c8814f0262 0x25c0198df7041a 0x1c9c04d8479018a)) (q (w 0x5dc385816f02ea 0x86449889648067 0x1e2c01983230692 0x5c3a183011162) (w 0x5bc3c480c5012e 0x4a2019c1770e16 0x173c23c8033108e 0x5d4393816f0136))) (q (q (w 0x1bac16987ba8067 0x5dc38581750e4e 0x32b41a98be88323 0xdb4054822b03e2) (w 0x1a840c8807500fe 0x25c019877b098e 0x26c1a5877d018a 0x5dc385816f002e)) (q (w 0x2a2019c1750e4e 0x2f820b4c169049a 0xd4c65c41918e86 0x2540c8822f0076) (w 0x1d403f814f02d2 0x1df409a870b0e86 0x124c35986ea829f 0x53c0b28235011e)))) (q (q (q (w 0x1c2c0b787430ef6 0x4d40ba872702ee 0x11e4186414f8536 0x1c9c019829b029e) (w 0x26c051878902ea 0x5c49b80c50696 0xce0bd8668802f 0x56204dc2d30485)) (q (w 0x23c37540a381fa 0x8ac11b89d10106 0x1b740988133062e 0x21c3a1815102ae) (w 0x31619587588107 0x3f62c48acb0b5d 0xbcc17e82870e05 0x2e3419e414f8bc6))) (q (q (w 0x23d410e87da82b3 0x5a617f8aad067e 0x120c8c30f0009 0x67c00241ab8356) (w 0x8be1598004833f 0x1211ac8150009 0xb3400242378562 0x3de07b80048487)) (q (w 0x12126c2b50009 0xa64080426d856e 0x3e607c80048203 0x12071c0e30009) (w 0x3fc00240eb81d6 0xac6164800481ff 0x12159c2cb0009 0xa3c002428d851a)))))) (q (q (q (q (q (w 0x69e0d38004851f 0x120d6c1ad0009 0xa6416e41b18362 0x6ce14c81b2856b) (w 0x1215bc3130009 0x25e400242b98622 0xb2e24680048593 0x12166c99f0009)) (q (w 0x29f400242dd930e 0x79e0f38004861f 0x12188c8e50009 0x2a940024313949e) (w 0xdb65488004862f 0x1222ecaff0009 0x2434002448d95a2 0x124e42b80048923))) (q (q (w 0x1225ccb9d0009 0xa6464244db9752 0x15f647d80048a5b 0x122ebc7410009) (w 0x372c00245fb9a36 0x189e66180048c1f 0x1231ac299150d 0xaf4002463d96ce)) (q (w 0xa7614e8004857b 0xd12320cb890009 0xa6460a43458532 0x196e3a980048c8b) (w 0x91a334cb5b0009 0xa640f842478532 0x141614c850483e3 0x12156c2ad0009)))) (q (q (q (w 0xa641e24137826e 0xa7e14f8004878b 0x1492339cb990009 0x35ec00245258532) (w 0x3ce07980048d03 0x1234bcb370009 0x324c00246998dde 0xc2618480048d3b)) (q (w 0x12356c82b0009 0x6fc002449d893a 0xe6e1cd8004837f 0x12135c26b0009) (w 0xa6404140058146 0x10ec2de89068107 0x1f22010c0230042 0xaa2051c7cf0016))) (q (q (w 0x115a14cc0d91c42 0xe4a2dec5470b9e 0xaa2359c1e11a42 0x130400c46b5832e) (w 0x132444f46c38976 0x1b6604b88ac8d9f 0x1bb605182090fad 0xa3e2fb828f0b99)) (q (w 0x17361668a070579 0x3582056c2fb0159 0x33a0fbc56f03ee 0xacc11a40cf895a) (w 0x1bbe00d834c8bef 0x3832293c2090a4d 0x354c0b14709832e 0x2c9c16c470d8eae))))) (q (q (q (q (w 0x1c461398d9c85b3 0xb2a394caed0d05 0x9dc679474187f6 0x1d2e66387dc8e8f) (w 0x71c161882903f1 0x1d5c3a880e10df2 0x1d4e21f818100f6 0xa4c726855519b1)) (q (w 0x38437c81c70586 0x1d5c3a981a90ea2 0x1f7416d807b0302 0x381c3d28cd88ea7) (w 0x34ac16185c90aaa 0x47407086f9038e 0x5ec3a8475f85b6 0x1f743a587530ebe))) (q (q (w 0x70448489ca8ea3 0x1ba409082950586 0x12ac3ef875f0ea2 0xb6c3ea87570942) (w 0x42c3ee874b19b6 0x10340bb84fd0ea6 0x159c3ea87530e2a 0x2cba090c7dd05b6)) (q (w 0x30ec2bb892f05ee 0x160461345678ca2 0x1f5c3a5c40b0dd3 0x4843be87d50016) (w 0x24ac37c47518fba 0x2c3ab88ab143a 0xb4c21f817b0242 0xcac33046f98fba)))) (q (q (q (w 0x95466647538ca2 0xb4c005832b109a 0x1f743a887e10ea6 0x336c0788e7e8ea3) (w 0x1f5408584ab0f8a 0x1d4e3ee87df02f6 0x1c541fe80cb0df1 0x1f7c1808753117e)) (q (w 0x4843be87d50ea2 0x1f7400587d70a8a 0x1d02090c1210efa 0x4863ee81210ec6) (w 0x361a1cdc3fb0735 0x167451246f984c6 0x116a2cec60b0c12 0x133c2c18371129a))) (q (q (w 0x213c15a80bc86e3 0x16962e185c50b4a 0xc040b489d50e05 0x182e3938777056a) (w 0x1d0c10d8569084d 0x2bbc22f897c884f 0x15a637285cc88bf 0x1284539865702fa)) (q (w 0x117c3c5820b15b6 0x367419d8241017a 0x1ddc3a1878302ea 0x10cc32180990b9e) (w 0x190a22fc2ed0f02 0x76c19d45cd8a4e 0x190e48e877e83b7 0x1b963bf81750721))))))) (q (q (q (q (q (q (w 0x1d0612681ad0579 0x73414680bd059a 0x276c37581230c16 0x4146df801d0656) (w 0x182e08587770e86 0x4643a8c0430cd5 0xe7c305846114de 0x257c27c8c9b094a)) (q (w 0x17342e787770f06 0x1dfc32181750f16 0x12846e044618dca 0x2be42e185e10c12) (w 0x173c0d8824d05ee 0x264229810b0b9a 0x1e2c230832b0992 0x9323a9c28d0c86))) (q (q (w 0xbdc3a041ad835a 0x109c091845f039a 0x1d0c14687530dd6 0x132408585cd0b9e) (w 0xcac0ba81150196 0x190c23089db0f16 0x1b4c5ab44278efe 0x25b4335820b0882)) (q (w 0x5a44a280cd0482 0x1e0c213893f0602 0x118437285cd0eee 0x46402d8a6f022a) (w 0x109e3bf864302ea 0x132c213860b0d21 0x1e2c0ba86e508c2 0x173c3bb87830c86)))) (q (q (q (w 0x1e2a213c77f0b9a 0x28dc3c087ad170a 0x3dc0f38d530922 0xa343a185cd0efe) (w 0x79e21387271102 0xedc18c8c5313a1 0x113404b817b0b5a 0xc0439380190b36)) (q (w 0xf121dbc70b0b9a 0x1baa1e2c08700ea 0x4c404183c5040a 0x5440f8852d0456) (w 0xedc260808702ae 0x5ec07881e70e16 0x195c41184270e4e 0x118a041c0990b9e))) (q (q (w 0x1dfc2e6808304ee 0x12941e6408383ce 0xc044588ae911ea 0x198c65985e3066e) (w 0x114c3bb80830f16 0x20e0f3877f0b9a 0x79e0418bcb0ef9 0x11c423580370245)) (q (w 0x24fc18c84e9109e 0x1e2c0f38727056a 0x1df4212877f0b9e 0x2bbc39440378106) (w 0xcfc25684a50442 0x22c447a817519aa 0x17b2091c5e30602 0x13841d641e7899a))))) (q (q (q (q (w 0x1ddc3c18122840b 0x2582091c0370efe 0x1c9c23a80f1084a 0x2314041877d0246) (w 0x6fa01bc0370bc6 0x6fe01b81238566 0x2b219bc4c11695 0x8c40ed8219047a)) (q (w 0x55c1cf86cb0266 0x79c25084ad02a6 0xc745658d8082a7 0x13f460983bb0d06) (w 0x2bbc0f381531232 0x1ddc3a187830bc6 0x26243bf415382ea 0x2bc41918c0683cf))) (q (q (w 0x12840ab845d0462 0x12340a9878b03ce 0x6fc393877f0e86 0x81401b836d017a) (w 0xa6c1eb80830efa 0x1d0c191816a82a7 0x274041877d040a 0x1294365409d8536)) (q (w 0x22c40ed84ad03cf 0x644166809d0f16 0xa6c1eb815305ee 0xdc3bb87430f06) (w 0x1dfc0df872702ea 0x13041ad845c813b 0x20c3be8037013a 0xd4c2a38af4813b)))) (q (q (q (w 0x20c3be877f08ba 0x2740be870b0286 0x6fc3938175006e 0xd94366409d8efe) (w 0x1c2c44d840d071e 0x50e3bf80830efa 0x5f40c684970dd5 0x4d45c083530286)) (q (w 0x2741d584bb09c2 0x1c9c041877d06da 0xde01b80bd037e 0x10942a3807d0edd) (w 0x1e24601872702ea 0x1dfc041877d006e 0x139c75a855e806f 0x1e1c239842509c2))) (q (q (w 0xdc3c38bdf006e 0x20c1a5877e8107 0x1e2a041c0370f0e 0x5c26183c90aba) (w 0x1df401b87870e86 0x166a04ec77f0106 0x1e2c2f786511916 0x1e1c00587811d9a)) (q (w 0x1df404e84c9006e 0x5c3bf40838106 0xdc3c38083013b 0x33c40de828c806f) (w 0x16dc18c8049058e 0x18cc17a81b5048a 0x14ec5bf8ae91402 0x1c9a024c5810f06)))))) (q (q (q (q (q (w 0x1dcc23b877f129e 0x28042d980490f0e 0x1df42c086330632 0x12601b877b0a4e) (w 0x122041c2f91d8d 0x12628a8e251492 0x1066ff80410645 0x13dc25587890bde)) (q (w 0x1d0c0b784e90816 0x145422a877d0b9e 0x1243c580370ef6 0x15d414d4143925a) (w 0x96441f84e509be 0x50c3c380170792 0x1243c580370e86 0x35c74d40498efe))) (q (q (w 0x35c1328d628287 0x3e40ab41538602 0x1de43bf40f980fe 0x340a0dec0370ef6) (w 0x20ec74e84e90caa 0x2c58683151212 0x15d4102883a837f 0x61c38581bf0aee)) (q (w 0x6f43c487430efe 0x2c3c382150c2a 0x12601b80490f02 0x4ee215813b1131) (w 0xdc3bd838105d9 0x151c67941bd8f12 0xd8c1da86f30442 0x15ac285850d0072)))) (q (q (q (w 0x8162058ed083b7 0x1ddc2fe84cd03b6 0x140c0058787006e 0x15fc02484d3037a) (w 0x2c3432283108463 0x85420585a70ad6 0x8c43c585931496 0x12426487430afe)) (q (w 0x8c60de800b0a06 0x2bc45a486a10901 0x1d0c285850d0072 0x1242818d2d0992) (w 0xe601b800b0462 0x17c424f8a1b0431 0xe42bb85750536 0x6f4118852f06ee))) (q (q (w 0x169a01cc5030e86 0xe43bf41bd8802 0x1e242f78d388073 0x8c602484c90e86) (w 0x195c132c32b0f35 0x12426482310bfa 0x1c2a118c00b0f16 0x73c41d8db9194e)) (q (w 0x1e2455b820d064e 0x1d0c3bf86551c5e 0xe429c80490992 0x189400580370ef6) (w 0x14da01cc2ed0462 0x9bc679423184a2 0x26e23b809a85eb 0x1e0c354872b1311))))) (q (q (q (q (w 0xbd401b877b0eee 0x160429e809b0e4e 0xdbc036409b8f02 0xe34089801f0142) (w 0x2ae4337843d1502 0x2edc34f84a906aa 0x8146798cab0442 0x1334269809b0f0e)) (q (w 0x1dec3bb87830816 0x160429e84c9006e 0xe4024877f0f02 0xc6c41787808143) (w 0x14f41338cf28227 0x122c55542218b02 0x8843c042f581fa 0xbd62c082f48697))) (q (q (w 0x44c050834b0efd 0x10141c640a18072 0x12a426e411386aa 0xe021b1c4a30697) (w 0x1dec00b87890aae 0x7c652438f806e 0x10f420f842306de 0x26ec2028113072a)) (q (w 0x15a21d5c4ab06aa 0x13f4393816f07f6 0xe3c20589890cae 0x5c255896f0e16) (w 0x12426487430f12 0x1dec050878b0072 0x5bc020438f806e 0xf2420585ef09fa)))) (q (q (q (w 0x2843c58039071e 0xd8c3a180490992 0x114c02487770f06 0x10601b877b0142) (w 0x379c2d384ff11b9 0xf24712855716f2 0xe43c084c90e86 0x1241f280a10f16)) (q (w 0x2202050c04107fe 0x182406581250602 0xe4c2d988a900ae 0x5bc0ba87270a36) (w 0x12ac3c3854109fa 0xffc0508789002e 0x1dec02083e507be 0xe43c08049006e))) (q (q (w 0x313c3be40398efe 0x10601b877b0072 0x1043c382590139 0x1f3201cc0370072) (w 0x1e0c06584b9007a 0x29da020c0370ef6 0x1266f486a70b1a 0xe9a04ec4db1aa5)) (q (w 0x1aac1ff84f704ce 0x14e40cd86890cca 0x179c1c0828b1376 0xc046a585b50bca) (w 0x3202050c3fd01b2 0xc046a580a10b6e 0x1dec3bb87830143 0x1dfc01c84a1006e))))))))) (q (q (q (q (q (q (q (q (w 0x1221b1c2ed04b3 0x178c60983ab09c6 0x1de43bd404995b6 0x229c522438f806e) (w 0x195c2ab8b450b82 0x1243c5838f0992 0x1e0c1b187810e8a 0xe426384a10eee)) (q (w 0x1e1c01b877b04b2 0x5e3bf85fd002e 0x5bc04b832b02d5 0x12844b784fd0e16) (w 0x131414d840b09ca 0x1e243bf8039097a 0x1dec00b85270efa 0x36bc04d4049806e))) (q (q (w 0x2c3c085810442 0x13dc26485270efa 0x12f4262829b07ae 0xe425080170f12) (w 0x1dfc01b877b0816 0x2ce204dc0490f16 0x154c0ed81130b8e 0x1e042ab85811da2)) (q (w 0x1324293877d0eee 0x128400b84f7099a 0x1243c5840b0072 0x1dec3bf8787042a) (w 0x36436441db806e 0x2a044f4841f0086 0xd544dd8113087a 0x15dc75841138816)))) (q (q (q (w 0x2f0c23886551212 0x154c2bf8537039e 0x145428183770226 0x5bc04d821503b6) (w 0x102c27b84fd0992 0x1dfc25087770e86 0xdc3bd85270efa 0xa6c1eb80490f16)) (q (w 0x1e2401c84bd098a 0x8443e6409b802e 0x1f41bb874483b7 0x1bac0d8824d167a) (w 0x12041b6842f17e2 0xadc293877d0e4e 0x1e1c4f6809b0082 0x1e2c01b877b0efe))) (q (q (w 0x131414d84a10092 0x5c3c48039097a 0x26c00b87890c4e 0xfec1f589368083) (w 0x26c3bf80390942 0x1dec00b85270efa 0xe200bc041006e 0x5c39381751d6e)) (q (w 0x32c423440178efe 0x1b201bc5810b6a 0x26743378de7030e 0x10c06882110cba) (w 0x2a5c54084a9071a 0xf5c00c40398816 0x1262a68e828083 0x306a03ec5750031))))) (q (q (q (q (w 0x3ec0c6409b8b02 0x85640b873c831b 0x321a110c2ed08b1 0x29246b58daf063a) (w 0x178c4ae8581181a 0xa6e176873484b3 0x1cdc0c1822104b2 0x892110c73d0e7e)) (q (w 0x88622982210132 0x175a1b1c1cd139d 0x5a1c7c5cf0caa 0x69414d43ab99ce) (w 0xa6e18c8a770b02 0x1cfa14ec29d002d 0x1d4214dc29b0656 0x7e1ca838d003e))) (q (q (w 0x2c40284ab0145 0x8243f043958a2a 0x37e429943ad8fa6 0x82438a43b78a62) (w 0x69c00b43c58e26 0x1d5c3528566834f 0x9cc00587d70a7e 0x4843988175002e)) (q (w 0x160475343df8b9e 0x1f5c1ef87e107d7 0xf7e3ea80170016 0x2a143ac8c8b0031) (w 0x389a1ffc6510bde 0xf7c3ab890905a2 0x173c09088ce881b 0x30e2bb80c2883f)))) (q (q (q (w 0x108e1ef875718b9 0x15dc0d18ce90185 0x10342aa8cc70846 0x30e1ef841f0f8a) (w 0x30c3ee81750a51 0x277404a8ab687bf 0x1a840e181ea881b 0x1fc1f68b33156e)) (q (w 0xe8404b80a90162 0x5c12f807b081a 0x1f542058ecb0b62 0x151c2b5816f0eae) (w 0xf7c11280c30fba 0x103c6ad41c38866 0xf7c0e1871487bf 0x30c3ee856b0a8e))) (q (q (w 0x151c76585288387 0x5a1f6c0c30fba 0x35c11283ed0eaa 0xf7c38a84330196) (w 0x1f740b7856b0a8e 0x102c35743df8186 0xcd4616841d07ba 0xf7c44e843d0876)) (q (w 0x15ac3d387d90bfa 0x1f740e185470c1a 0x2ecc31843df8186 0xbfc1ee86830bd2) (w 0x34fc19a833105f2 0x339c58382ee87db 0x15fc1c583190a0e 0x16a42d8833911b2)))))) (q (q (q (q (q (w 0x1f742a382a5050a 0x36cc4d842ef8186 0x3434177833304de 0xfb415285b7050e) (w 0x1e9c3ec87e11a7e 0xd5406187dd0a8e 0x236046801685df 0x1f540ba8ecb044a)) (q (w 0x15dc219875705de 0x15ac06187dd0a8e 0x3b2c04642ef87be 0x1f742a387570faa) (w 0x35c11286550186 0x15ac0e1857705de 0x5a046c0c30866 0xa4411741c38406))) (q (q (w 0x290467940e381c6 0x9d453042038fa6 0x8be3f687e30e2e 0xa13ac69b0f9d) (w 0x1cc00b42918a76 0x11dc00586e280e7 0x39f42478d5685df 0x5a1efc4791cfe)) (q (w 0x7fc00b43ed8aaa 0x139c2708cf883ff 0xc6c13486a8881b 0x2c3c6be833b067e) (w 0x108e0478e10883f 0xe8a213c31d1c45 0x15b456043a38776 0x14f42a387f2885f)))) (q (q (q (w 0x113619580ee8883 0x5ac106808f03a9 0x115619584e91076 0x169400282551bb5) (w 0x1cbc04c84598982 0x21c22a87310006 0xb1c02885ad18de 0x238c195801b051a)) (q (w 0x113424982b10e76 0x5bc0bb830f0e0a 0x1f1a22ec30f0e66 0x1044043800308b2) (w 0x1fa467c87d50a52 0x3bc2d6860f08aa 0x1c5c1958c4700a2 0x42c0b7828d0eb6))) (q (q (w 0xbb422e817502e2 0x886110873080a3 0x276451809d0469 0x104638281750e2d) (w 0x11560b881770e65 0xf2c11d80a50559 0x31bc0ab81ab07a2 0x644042863d0dfe)) (q (w 0x20ec0278097026a 0xb1c1b6816b02ce 0xcc440c40a5851a 0x178c2508609026b) (w 0x1cbc09a8d4a8357 0xd8c37f41358bc6 0x6ac09a8005031a 0x13842738c6f010e))))) (q (q (q (q (w 0x1ccc20880a50992 0x5bc146829b08aa 0x8841b6873f0036 0xe6c04e82430e76) (w 0x2a2461a400580a2 0x5842408219136e 0x1bfc0aa83630266 0x33f463780f9010e)) (q (w 0xadc1b6828d09ce 0xee44e840f99206 0x2c342b5822d1cd2 0x1cec00b815502ba) (w 0x4da099c085056e 0x33f404b8165028e 0x3e441d80a50266 0x5bc14684550822))) (q (q (w 0xe3c110801b0562 0x1cec0288005093a 0x1604e82430736 0x160400dc2ed0fc5) (w 0x103404b8dc4814b 0x178426283f30c5e 0xadc294861d161a 0x321c42140f98fd2)) (q (w 0x142418e83310be6 0x1fac2b78a77144e 0x36bc08383bb01f2 0x10440b7856b014a) (w 0x1f943d5839b02e2 0x1fb459a82730caa 0x5d412187e900a2 0x2741588017000a)))) (q (q (q (w 0x29446c801a814b 0x1fb4158801704e6 0x27412187e900a2 0xeb2002c00502ea) (w 0x139400c40518132 0x99c309409d89be 0x137417c83a707ca 0x13ec75d8885005e)) (q (w 0x35c001840b02ea 0x29e431040a58a8e 0x41e2938aae81f3 0x1bb2099c4e717e1) (w 0x115420841358a0e 0x2fe0c080be828f 0x1be2007c0fb001d 0x2c57c415d8a7e))) (q (q (w 0x5c6180866882cb 0x3472006c17d0019 0x16241e641ab8016 0x7de2ad81f68443) (w 0xaaa116c5e319a9 0x15b422342ab8302 0x8606a8020855b 0x5a16dc2db002d)) (q (w 0x68400b427b84f6 0x67e0cf80168343 0x5a198c551002d 0x9e400b42d185a2) (w 0x1ee03d801684f3 0x5a03cc079002d 0x1c400b407780ee 0xb3e167801680e3))))))) (q (q (q (q (q (q (w 0x5a158c2b1002d 0x71400b41c18382 0x72e0e58016838b 0x5a0e4c1c9002d) (w 0x6a400b41a38346 0x7ce0f980168353 0x5a0e3c1c7002d 0x7e400b41fb83f6)) (q (w 0x806100801683f3 0x75200bc1fd002d 0x75c0d941d583ae 0x7f60eb85568367) (w 0x2c4a0ebc1d70569 0xb6c2ef42b589d2 0xf5c3e6438f88ee 0xf6c2f982288773))) (q (q (w 0x462114c4f909fa 0x1402c8af31b4e 0x31140f543bb80d6 0xb0a1e5c2cf00f2) (w 0xa2400343cd859e 0x2092003c68b0cba 0xa26623832b0732 0x20413d80770165)) (q (w 0xcb42c981aa87a3 0x1f9c392866687b7 0x111e04a86588823 0x13f427d84d30e55) (w 0x13bc07e868288ab 0x3f62f184ad09a6 0x5ac2e1889108e1 0x11660bd84e91bfe)))) (q (q (q (w 0x10941ae80fb089d 0x117e04781d488bb 0xae016802b0c3d 0x6f2016c6c10885) (w 0x9e45a641bd8b06 0x118e0e382c488c3 0x295a234c0310365 0x1442245c36b1432)) (q (w 0x264397448d992a 0x26409a44918e7a 0x185a24bc453048e 0xb1416183190b92) (w 0x1adc152449f8392 0x12e617e82871b42 0x7aa25dc68b0d3e 0x2f744d444c781c2))) (q (q (w 0x131a26fc4251736 0x28b4096812916de 0x24140d18b1a89c3 0x11c08b44e38aea) (w 0x13a414440438086 0xb1431f85dc822f 0x11ac169846d03ca 0x7520f2cbdd0016)) (q (w 0xfb4194863f04ae 0x39d449c82c30582 0xe3a12bc00b05a6 0xc641ef428987da) (w 0xc04497883d02de 0xdd40f5438f8fd2 0x5a1bac5cb0852 0x2dc45cd401784be))))) (q (q (q (q (w 0x140c0d489c487bf 0xd6c2a744e58662 0x6d458f44ef881a 0x16046e688a10992) (w 0x227c5818d488a37 0xc241ba8a288a5b 0x2e6a07bc6ad01ee 0x23cc16e43099c66)) (q (w 0x10941ef40ff81fe 0xf7e0268b9a85bb 0x7521e5c1c90795 0xa5462282c104a2) (w 0x14be29f8b7e84a3 0x318a07bc5fb01ed 0x5ec094812d00e6 0xa0c100453b85b6))) (q (q (w 0x862100c2c50586 0xc8c14982c50382 0x71c0f542838f5a 0x153e427884d052a) (w 0xfb42ed455185b6 0xb6c2a886530aa7 0x14ec23c8453004a 0x14ee0e08be0804b)) (q (w 0x296a2a8c1a90049 0x125438b8353081e 0x1f8c1f681c304f6 0x14ec0ff44958016) (w 0xb6c3ad83ed092a 0x962a8802500f2 0x942e7838f0d1d 0xb4c249438f88f2)))) (q (q (q (w 0xa942478bc8892b 0xb04162828503aa 0x20f4497831902de 0x318c4e1448f8602) (w 0xb140da81cd03c2 0x5bc139848f0652 0x149c24a8301125e 0x2c3f185450f8e)) (q (w 0x3da247c02505a6 0xb4c2478479071e 0xdd64ec837481ef 0x33ec745438f8896) (w 0x3522247c5810a8a 0xb4c24ac581196a 0x15141b580f70fda 0x9600587e3004a))) (q (q (w 0x1fac3f287ab04b1 0x114c01287e90a52 0x3de01287e90a82 0x69229dc1a70af9) (w 0x1f8c0e482cf14c6 0x72416786808aa3 0x3dc2a880f70fc6 0x1fa422985290fd6)) (q (w 0x3dc00d4551804a 0x14442a681ee8aab 0x1f1a0f7c50306c2 0x23d42b581ef05d2) (w 0xc6416381b50bc6 0x1fac2a88555034a 0x943f484530a52 0x15420f7c0f70fc6)))))) (q (q (q (q (q (w 0x155e01287e905d2 0x355c214818b0191 0x7bc0f585570f8e 0xc6457e86250a06) (w 0x3dc3f18555034a 0x1fa422985290fd6 0x122406e40c9804a 0x66433c82af05d2)) (q (w 0x30ac1528de90d52 0x8b40648285164a 0x155418081a50636 0x178c08587e50aa2) (w 0x943f485290fd6 0x8da064c0f708a6 0xfec16682b3051a 0x49206ec23d0eb6))) (q (q (w 0xa5463181eb00f2 0xc64162884f038e 0x99c4a2833902de 0x78207bc301059e) (w 0x594641418b8a9a 0x2f642fa89c102d6 0x786287835b0766 0x13fc281851d0fc5)) (q (w 0x1a438b85ad03c2 0x14a42a680030f8e 0x1fb401287e908a6 0x15240ee41e18192) (w 0x25140b781e1032a 0xc0419c83190316 0x1fa422985290fd6 0x31410941e1804a)))) (q (q (q (w 0x1f8c28186570b52 0x1a438b85ad14b2 0xc0ee87c7032a 0x9240c581e10a72) (w 0xce40b78319048a 0xc0407b8261128a 0x114c29487eb01ba 0x3243f680250fd2)) (q (w 0x37617e8ec680d3 0x6d40e4848b0fc5 0x7cc07181ea81ef 0x1c1a071c07300f2) (w 0x2614034810b0fca 0x152422b8301125e 0x943f485290fd6 0xecc246418b88a6))) (q (q (w 0x15ac07880c50b5a 0x5bc32b80c90fda 0x20f418c8301125e 0xba43e384570e2e) (w 0x152422985290fd6 0x12840ca80250fd2 0x101c2f28d08818b 0x31446b860707ba)) (q (w 0x152413987e50f56 0x14a43f5830105d2 0x31622980250fd2 0x182463a83a71a1d) (w 0x78618089a10d72 0x7840628da10315 0x1a43d582730a92 0x1fa422985290fd6))))) (q (q (q (q (w 0x82c6bc40c5804a 0x62e05d856f1b42 0x7860e483311405 0xab43b883650fc6) (w 0x1fa429487eb0006 0x168c2cf8453004a 0x15bc35486c10316 0x30ac05d8da10b76)) (q (w 0x1fac03480c90fca 0x943f484530a52 0x167c2d986068177 0x3dc1b58a590d0e) (w 0x14e419881b50fc6 0x1fac16781c303f2 0x114c01287e90a52 0x9dc38b807b04be))) (q (q (w 0x1f9410e84bb0d2a 0x14a43f5830100d2 0x65401287e908a6 0x192a034c0c50176) (w 0x8342e281c90e36 0xb3c14182c1058a 0x3140348d790632 0x1fac06487ed0eb6)) (q (w 0x114c3f485290cae 0x6441364069804a 0x7ea05dc1a71102 0x93c12a81f901c6) (w 0x2ec19182190c92 0x1a7434b8313051e 0x1fb43ad81a71102 0x1fa429486570192)))) (q (q (q (w 0x1a41fd802508a6 0xa340b8892e8177 0xba4062c0050566 0x14a43f580690176) (w 0x9601284530fd2 0x1a61b5853d0929 0x2d3a05dc3ed111d 0x9ec04280c980e2)) (q (w 0x2ec03487ec81c7 0x7fa034c00b0fc6 0xb4403440bb8402 0x3de1c1852280d3) (w 0x2a20e1c09508bd 0x212c12f80b1014e 0x374a0f7c57f1906 0x9ec11d41f389d2))) (q (q (w 0x14320fdc1a3010a 0x7aa0d1c5770346 0x7ca039c07300f2 0x5ec2e786570bde) (w 0x4b414a80728403 0x11ec0bd82cf109e 0xb22100c5cf0402 0x2ecc052419f833e)) (q (w 0xfd44db80f6814b 0x11ac434846f0b96 0x17bc109c4e90656 0x173c32b85cf0902) (w 0x35c052421d8402 0x1e9c3e2892d1572 0x36c41c40a582ea 0x26241b584cb046f)))))))) (q (q (q (q (q (q (w 0x8240838371125a 0x1efc0ba85fd014a 0x14a4052c2250a0e 0x173c32b8547043a) (w 0x71c34041078402 0xae40cf42018562 0xc4414e419f8562 0x67c2c782bf0382)) (q (w 0x195c08382b1051a 0x39da083c0130b9e 0xb3c195884d0382 0x13a40db419f820e) (w 0x28210ec107059e 0x132446a40a18956 0xe4c02b81b7025a 0x1f243e2836b0816))) (q (q (w 0x151c08581830142 0x6de1858517059e 0x6dc012c0250fa9 0x173c0cf821d08f6) (w 0x9920cfc30f020e 0x41e08381b789d2 0x1f12052c5470149 0x8e2050c7a70142)) (q (w 0xdac088c1110eda 0xc3d1872f0f92 0x1efc052830b0142 0x151c08385010a8e) (w 0x27241cf40a1833e 0x2841588492814b 0xe621a80388143 0x7e0688435003d)))) (q (q (q (w 0x8a2083c21f1a89 0x4b20cfc3010956 0x84a10ec2cf00f6 0x141a114c4e91812) (w 0x47469842398a82 0x24c00c411d80e6 0x24e11380b1010e 0x2962058c38b0875)) (q (w 0x165c03e4227836a 0x50409f8749161a 0x17bc27488691206 0x15fc3a3407d82da) (w 0x2cac0be88690e26 0x16b400c423d8c4a 0x7ea127c17f0ba2 0x167c1b941fb8aee))) (q (q (w 0xf945588b0c84cb 0x9b625084a309ba 0x9fc1ee82330b61 0x1f8c14887d48467) (w 0x13ec13684fc84ff 0x104a136c5cf1572 0x2cc1f8823b078e 0x94399423b810a)) (q (w 0xb3c1e580ba851f 0xcc428182f10392 0xabe1f987488523 0xae61c0873d0bde) (w 0xcc42ec8a670522 0xafe05080130a06 0x28415f82910e65 0x33cc0ca8016857f))))) (q (q (q (q (w 0xfc02b810907d2 0x1b4401080070cfa 0x114c08d8115007e 0xcc4298857f01ae) (w 0x5d405085030392 0x163c1bd8188800f 0xcc42ec85030346 0x151c00340178392)) (q (w 0x1c0a987ea800f 0x2840098331002e 0xb3c15c4007857e 0xedc2c88a430176) (w 0x140c19885d90a62 0x38ea0a9c28f0392 0x17bc4c4892d0942 0x4c0ba89930616))) (q (q (w 0x62462787d48313 0x284009800702a6 0x54e17680a0800f 0x9ec0594007800e) (w 0x382a059c17d010a 0x72e1be81cb00e2 0x1f440508013002d 0x9ec1a742b9800e)) (q (w 0xb262fe81ae857f 0x213215cc2b90b9e 0xbc605081c9059e 0x1f140508515092e) (w 0x3162050c0070572 0x12e435443138192 0x1da40b482670d26 0x99e18081751b3a)))) (q (q (q (w 0xc2c13382f10e5d 0x1f2c15c87c50142 0x1e00387c70f46 0x1af4362835913d1) (w 0x2ea050c40b133a 0xcc450183b7009a 0x54a05dc1c90a06 0x9e412e4007800e)) (q (w 0x164c0e2832d012a 0xca468f8c7682a7 0x1cb46aa42b9841a 0x122178c2c10c9e) (w 0x844702434f8376 0x7ca1b9c6f3133a 0x8a21bdc5ef02f6 0x8a62e7837b0902))) (q (q (w 0xdca178c2b905e1 0x1ce42c184a30952 0x102c749834f0b62 0x1e9c11c832b04e6) (w 0x17f42f7832f0fae 0x8a43ea8209000e 0x173c0d742098412 0x1f5c651820a8473)) (q (w 0x179c2a482e9107a 0x18240cb85610b66 0xc2c25583010516 0x82400386250472) (w 0xa2c0db827e8517 0x8262e782090cae 0xbc213fc36f1c2d 0x70c4f2428b8b8a)))))) (q (q (q (q (q (w 0x7cc1cc816b1b72 0x15ac58642f18656 0x173c0d5857f0b52 0xf6c2c882ae869f) (w 0x17bc104801310d2 0xd3c2c883f2855f 0xd3e19581ab8356 0x18ec2d489091125)) (q (w 0x2d2a1b9c57f0b26 0x13a4157437b8302 0xe0e6938620855f 0x18e42685cb00c5) (w 0xabe2e782af035d 0x18a1ccc3f31a71 0xe62031c84f0b8a 0xe662f7832b0b42))) (q (q (w 0x15c3868145024d 0x1acc310820d012a 0x2341e285030e92 0x11ec205892d030e) (w 0x5ec13980130b9e 0xdcc17487d50a92 0x16841f983990992 0x17bc10480130656)) (q (w 0x1c2a4817b04e6 0x102c39c408d855e 0x20f430483190bc2 0x1f5425582730602) (w 0xc2c00382e90a92 0x822046c2af011a 0x23439887d50312 0x23600382e9055e)))) (q (q (q (w 0x8e20c4c1910359 0x64604682ed0452 0x36d20d6c3190bed 0x102c4c48e91086a) (w 0x1c2a482e90faa 0x9cc19e81ad0e62 0x23400382e9000a 0xc540d5408d8322)) (q (w 0xc64595883b1bfe 0x24bc6cd871302de 0x1f1c0098625117e 0x2342a485ef04e6) (w 0x8f46ff4191800e 0x17bc31283191656 0x23400385490fa2 0xcf40b781f28357))) (q (q (w 0x17bc00382730356 0xd3a0d5c08d0fa2 0x64417b81ab1656 0x1f4413987c70c4a) (w 0x646003808d0a92 0x6ae17b840b10c5 0x6462e782c90321 0x6b640583710ded)) (q (w 0x15c0d98d6d0155 0x1d24359820d19ea 0x6b43e480130a06 0x1c4c0b780bf010e) (w 0x13ac0c3892d0032 0x128443489c10992 0x1ce42bf856b0782 0x11ec2058e9311ae))))) (w 0x15243d187cb0b9e 0xcac0c887c50f8e 0x23413987d10bde 0x1ad800e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66527433515093),(2,426017),(3,140201960611880),(5,2040039),(6,990909028627521670),(7,981903480318443653),(9,163),(10,119860593524871),(11,1148557008703864872),(12,14631420108),(13,6845890612),(15,1012666387638228292889223798805),(16,382835107062423557),(18,14362550368),(21,8560280159230396276869),(22,15053011584692426702852),(23,314468810091802611547631951904),(25,136903493099668),(27,7969961783588379484243),(28,144297005506047126508446570638239695282180),(32,14631403599),(33,39034340671495),(36,544961945942671367),(40,9372085517806377836631),(44,391835709717291015),(47,2535563673064448459995385516204052),(49,9408879931166014554296),(50,22541666254865),(52,1139547601365557288),(56,79723788034088),(57,84122438541352),(59,79723788017704),(60,84121834528808),(61,84122371432488),(62,5172640921552646499379768269742222),(65,3959857172),(70,140201960611925),(73,65894131807253458274287751),(76,139102516093015),(77,69825968529425),(78,140202699579596),(79,122060220833945),(80,144297005607469079558914489713892654596100),(81,116556286443604),(82,32039854985043497655418929),(83,16040730765),(86,1842040974185308206),(87,123615875086331373792002073),(88,382851053739212809),(89,936843839980765224),(92,68724845813801),(93,1148544912935288872),(94,14295408692),(95,118757524643973),(97,139104932773974),(98,689119468101992489),(99,972894631259308211),(100,6493974569610130808872),(103,68725986926652),(109,57180846399558),(110,68723436593172),(113,779210706197209128),(115,4665489063922595751812887204741265),(117,117107988783156),(119,16711663668),(121,138548733771828),(123,74961887318298243827433606),(124,9335115471768526487716),(126,172884213733463817585113272509252885757996),(127,1121514519010517044),(128,7822104116319625445429),(131,57179973853229),(136,2535563675180659079768225043988505),(137,17282032991171654906570473737214771253),(139,1148536114426151056),(142,977399326908162088),(144,117658012811350),(145,14295441460),(149,15089819494550180372486),(153,118761685901447),(154,1139537163924963430),(155,1139508573870653492),(157,9335052421375287025851),(158,122058542588046),(161,46732801155089),(163,10201727009),(164,139649050722388),(167,314474551345585506233505488902),(169,1148544910317723688),(172,4685941421315644063776),(174,56630217924649),(175,67404108418090684514402440),(178,9408974522152426127550),(180,68723033874464),(184,6789203543979815764029),(185,468418346275250181),(193,548888),(194,101165338525717),(195,6510329873),(196,97868145918004),(197,38085775481289947172159524),(198,118211795861637),(199,544974042382540825),(200,140202162684025),(201,66498853138104391186382856),(205,1315075283132653572),(206,1315079681447600132),(207,4612122914324916641824),(208,95118829854760),(209,1139538264241578024),(210,69827377479733),(211,11073388584),(212,11074052136),(213,76473781931089841730486304),(214,9408794324833835884597),(215,140204646006999),(216,11074052148),(217,774709854475821097),(219,17181958359),(222,59380608065615),(223,76473265994280560839901329),(224,11745419304),(225,1035919733248090153),(226,127005338427432),(227,11208286248),(228,15503515688),(229,1040449721154461736),(234,1035923583015108649),(235,1116994422614433833),(237,982956431121395484359301439494),(239,436896998315434009),(240,15503769640),(242,9408960992660772503705),(243,1002769214664167623752805875778),(244,468430990793367584),(245,9798992004),(246,136903425990740),(247,591804857916650812887263928400),(248,76170443977821176980406325),(250,69823015288879),(251,37782953514402599168942084),(252,6789194543930004275240),(253,1139514071428767784),(254,136355080093737),(255,8560118003803140194344),(256,9060122664),(257,76775276002623161105023024),(258,66527836340321),(259,16711852084),(261,4649056922773817245740),(264,14647097636781151133702),(265,77078245489488630585680024),(266,9297843589432784191512),(267,118761551667348),(268,102266259734690),(270,972865490711093288),(272,38388006958742391747002426),(274,1139528367697231896),(275,752161617890566231),(278,69827377463343),(279,1144040758853763113),(280,8781690634857772212399),(281,20771378196851228430582132252265005100),(282,12752191540),(283,2515281265576638442935957479538754),(285,56826007555014423200538760),(287,4612235518062315241517),(289,16711622708),(291,1139537709519003701),(294,846774597487591476),(295,1148530067917447313),(296,1035929079231070249),(299,9408960992660772241561),(300,38388006936221645703667778),(301,53332153114644),(306,32947065971184570260987911),(307,309517049934625056152585830425),(309,9298118361792853803060),(310,2821300180891843740777983648417370476399575072),(314,116556286296088),(316,97318524297256),(317,97318390079528),(318,79171279855636),(319,56631358726151),(320,1139547059529613432),(321,1148519071593283624),(324,136903627317288),(325,631418941461494528488978669730),(326,1466420),(327,14362083352),(328,127008022667304),(331,8043753310768959438996),(332,46733271146501),(333,105013562023960),(334,12616892456),(335,959348643239198744),(339,1144031413340717080),(341,65289779514856343071768721),(342,11954053169646232191025),(344,12415565864),(345,12416393268),(346,140202162692294),(347,16980090932),(348,9408965499556854096034),(350,1148513574035144756),(351,7637731257221951586344),(357,12349243444),(358,103915527094324),(359,12416393256),(360,16711622696),(362,391835709247488007),(363,67625804152854),(364,551278538441917069414191843611657147613216),(365,136901614051368),(366,1035946675981164678),(369,1121517267924459716),(370,9445872504003532390573),(371,9408956492909435781240),(372,66526292647977),(373,122609976647877),(374,1892404),(375,136903627317395),(376,9408875427566386937897),(377,68727664451629),(378,572014334193565743),(387,37480611392548597437677612),(388,534855084593230300673674985604),(390,120411020501140),(391,17114013748),(392,1139514621251829812),(393,435803256506613244555069915176),(395,1139529467276443700),(399,544979540074897433),(401,140200551743650),(402,140202632241312),(407,876630),(408,15638257704),(411,7859236316688711581841),(416,990910129816895621),(417,32039855016569794759639046),(418,9334737104521325355032),(419,14295408774),(420,999903583431557262),(421,20937491109219495116379289342525947970),(422,7969961802832651796612),(424,2576175536713659888930002244747324),(428,1459212463857246212),(431,6510051345),(433,11946811527),(438,14429610036),(440,468430992605634639),(442,75263749811297729989779604),(445,8117490733720175542417),(447,126458200178887),(448,1044903839536947253),(449,626473225859619067144766341282),(450,137453853434069),(452,1787965337627672585),(455,9187469459386929455252),(456,53332153065504),(458,9298199461219823001693),(459,9445872489157440684194),(461,1253428),(462,53332622827552),(463,15053020595190753755202),(465,4575283467173465800748),(466,2576140874392338474293129025896501),(467,57180980633648),(468,959356890315292805),(469,15973802024),(470,1144053407936053374),(471,20605184110272661353157096541172285472),(472,9335074939369866657940),(473,119861063303365),(476,7637429478659494936582),(477,26297235940407229416808473),(479,14027440325),(484,9408979025201693687970),(486,97867676196904),(487,67101286599811677779976279),(488,7674624745369370665000),(490,53332153065494),(492,68725651234869),(493,140203236507823),(495,972895731307323527),(496,1148557009912299708),(497,8523538511),(499,139104999932077),(500,29139474259987),(501,69825901371433),(502,16712015912),(504,7637744768020833730696),(505,16980353230),(509,10268876852),(510,68725651185684),(511,140204713124030),(513,15053020599039849799746),(518,122609976574048),(520,122407133819733020384477188),(522,972861642084851845),(523,139103053717710),(524,105011749494816),(527,15090008667724762652704),(529,9150283198226370691192),(531,8523825199),(535,4686036001857164935245),(536,64685353331873199203721241),(539,207993875794645106553874718726),(543,101165338599557),(544,16644882537),(545,11953958580309222031364),(546,67103316034376716024881177),(547,999903582626201745),(550,17114800180),(554,1010197459362789708318875598880),(555,136346421501969),(556,1148544363246633113),(558,990910129817362565),(560,7674633752568625463336),(561,104465953775656),(562,8486398587000874860689),(564,774709855079800873),(579,468418346409451527),(582,8707854111820072910996),(583,2576173059926665538476502904307753),(584,5608368711287790272536),(585,17114267700),(587,9334737114967692730421),(589,495453137709432877),(590,138546787024920),(591,8523224494210546327592),(602,31435023059277269992579092),(607,97927603565752930164932678),(611,84122639843460),(618,74959046177398833338679416),(621,12349448244),(622,311992929939422362203222278210),(623,8486475169637701501112),(624,972895729361354905),(625,626467785914859293537448771624),(626,127007888285736),(631,1121518917191901280),(642,9297843628468399939605),(643,1139537163924217958),(644,572025879132758064),(649,1044942874078519316),(651,8389484597),(653,7969961814926004387943),(658,9298226487218318508085),(659,8322211925),(660,139102583201888),(661,120960776315027),(662,7969961783588379484222),(663,572013783833452582),(666,9187437916593795047572),(669,101165002293288),(679,140200081653800),(681,140754199969832),(684,53330475032593),(687,8117549295912521187534),(689,98417364082708),(690,20605184110272963916698432820180697120),(696,990909030104408212),(697,1639378441399271468),(700,120960709206149),(709,9372022446524028158097),(711,17114325164),(716,2150158270771006118242927549612052),(718,37782769249645837886734396),(720,1148555357826039968),(725,2576128490155799620174094440710188),(726,1148531717184946321),(732,29138736037893),(734,8120508433),(735,2150158270771006118239077379776518),(748,140203303690415),(757,436895896656224281),(761,68725852823612),(763,12751937588),(764,124259512541371),(767,14905541226990418739244),(768,7895895594564756512854),(776,14905541226987667136544),(780,2150173131189781296628164591108116),(787,16979796020),(788,9335178530960543432866),(794,684599925623136277),(795,136901949595795),(796,122058542620814),(800,139102516609076),(813,828690920886181896),(815,76170886807767536089759877),(816,1153061709319880894),(819,1823994134176776196),(822,9297848144166682435708),(824,3350793),(825,959367887646138420),(826,3252501),(827,990910679573217433),(829,3350805),(831,3252503),(833,262470492037476332793191841836),(838,3252517),(841,3350821),(844,1139528917520515124),(845,136903425425432),(847,1769972931565568044),(848,122060555886739),(849,1783483730447679532),(850,131398619635760),(851,1819512527466643500),(852,1842030525603495980),(853,14352044320389790793794),(856,25389877416324768745963524),(857,589329282504320495348472946696),(858,270245117720600596),(862,3252549),(863,3318085),(865,14832804046),(866,3252551),(867,3318087),(869,14942340130748496445506),(871,122604070166590),(873,15053034108739421585474),(874,563003285440143392),(875,11953958580309893677126),(876,7637744768020833697925),(877,3318109),(878,9335043388883439091857),(879,17614380554937997909390970015904743490),(880,3318111),(883,463918594938707993),(884,572014334193565737),(887,7969961794035753451544),(888,1143994578694602878),(893,9445872506202891190434),(894,9372080965826292457557),(896,53332488708183),(897,163426221028544491710826356742),(900,4021858611570007154696),(903,15089733919008555704326),(904,53330340814873),(913,34087612129297),(917,123314344747336099095494722),(931,60480119644177),(932,1139548159443583138),(933,572014334193705001),(934,14831853593),(935,2150098844208105591415721020260358),(942,3837386660635610390535),(947,1117012568181407864),(948,123315045764145495862165536),(949,140204713124055),(950,56630687506451),(956,68725987065941),(967,1153061709319733421),(980,720660612707876925),(985,1076486769678467225),(986,1819512527735136288),(989,828746454008995975),(991,7181500513),(993,4649079464411789738028),(998,3911124121526621863942),(1011,14942245541958624911366),(1021,22541531938823),(1023,626473221579487993902376812576),(1025,15503655084),(1029,56631157776466),(1030,463924093772251215),(1031,2515288688985080321183901410467860),(1037,828753599425126503),(1041,17114554581),(1046,81916367994905),(1048,544961945942655001),(1051,1130524467246309524),(1052,307041169708493863709275947074),(1053,122057334734993),(1054,68723637919785),(1055,1148557009912430812),(1057,262472306053458114634320543810),(1058,9445872513898734149794),(1061,544996034964226096),(1062,17114267814),(1063,17114267826),(1064,28412966872728175315566596),(1065,43985028849689),(1068,118759605084296),(1070,104463940657294),(1071,122056126701710),(1072,37480537763218633274179632),(1076,140204511707358),(1078,57177356402705),(1082,77380587498732848208527522),(1083,563003286044237904),(1087,8191322758102626467848),(1090,25994340362177373765050388),(1093,468412845562855429),(1094,990909029164671124),(1095,1148557009912398008),(1096,15436669071),(1099,14161477798),(1100,9335052421375286984858),(1103,69825901346878),(1112,69827377725500),(1113,127558517137614),(1115,122060220833863),(1116,69827377725493),(1118,9371909869178868465806),(1119,53330340814865),(1128,1121523864994226360),(1131,59380607877161),(1133,1819524076835520565),(1135,262470492258846274375257702404),(1139,130299107868720),(1142,139096341872727),(1143,563003286044147789),(1146,68727664902197),(1148,11990861078954968186946),(1153,16980336855),(1154,1139538264241840292),(1156,139100905914530),(1160,71333560125763488272449669),(1165,6510329948),(1166,69825498636313),(1169,118759605084308),(1172,1040450275608535175),(1173,14094074003),(1174,6510329888),(1175,4026867744),(1177,572010485164728345),(1179,6510313504),(1180,136904768675993),(1183,563003283896442905),(1185,563003286044188704),(1186,68723033899040),(1193,26391030841369),(1194,57181114777608),(1196,53331011903513),(1197,109407916859417),(1198,8389607469),(1202,140204511453359),(1205,53332622442513),(1207,6510313489),(1209,53327991832584),(1211,4026736657),(1213,1148554259388268664),(1216,1040453574210543823),(1218,68723033874473),(1220,6510313497),(1221,9372062950879570657340),(1222,553977392339886100),(1223,563000536660877337),(1225,563003285439946777),(1227,7600851279873414643848),(1228,57181114777668),(1235,311992929976338370547801489474),(1239,6510067729),(1240,69825297104947),(1243,109414159106183),(1244,1139548159443697837),(1247,743160462191173657),(1254,12818284576),(1256,7674638263316085088398),(1257,563000534983155732),(1259,990909030103941253),(1260,120960776315013),(1261,1745043),(1262,7600851276025123946632),(1263,936832844864536709),(1264,131400163369054),(1267,972878684850651272),(1268,98531291680774055686422596),(1269,563003285440167968),(1270,69825498677327),(1277,70125888864912949475049636),(1278,468400752277372953),(1279,57179302469649),(1280,69827176489054),(1287,69825498570814),(1290,8338919220998489505940),(1291,1148555359436914863),(1295,8523669521),(1296,572014334193705008),(1299,69827377872990),(1303,972894630654484501),(1305,136903627808965),(1309,76472675441738631538278548),(1310,1004422578101199045),(1312,1035944471051493460),(1316,69827377815646),(1323,56630687973398),(1325,56630687957060),(1326,21442624430087),(1328,69825900970001),(1329,12349390911),(1330,12348547111),(1331,9408884439714182652111),(1332,2535571091334512887541831674511366),(1333,828753599424872499),(1334,122058140147872),(1338,139654017433791),(1341,14228693133),(1344,57181114761224),(1345,2150190453584585897409895756611588),(1350,17046528094),(1353,3173137230899041058820),(1356,572010485097603104),(1357,9298280511169976664088),(1364,1117015317564457080),(1369,69825968529475),(1371,1153060607593136290),(1372,53332018831392),(1373,68722496970784),(1375,22542136057878),(1376,572016533284118608),(1378,1130524467246309397),(1383,16912310325),(1385,9372062951427111821353),(1386,1819524075560017952),(1388,68725651152941),(1389,8389361723),(1391,382828510462550021),(1393,1148557009912258735),(1394,1135029716073300092),(1396,8523595835),(1397,990910129817288852),(1399,69827377455136),(1401,22542136057876),(1406,127006345150599),(1408,999912929481662609),(1410,2576173060229376662776970769694786),(1411,12752142375),(1414,1139547061006074044),(1415,69822142816288),(1420,1139547059999326328),(1421,9335115471767049961634),(1424,105011884048467),(1427,122408425186410819356295234),(1428,119688342092277903713206338),(1429,1004420928631717972),(1430,1121517267924459668),(1433,14027423943),(1437,1040450275608510599),(1442,9445881521098660233422),(1444,8523395679932774629508),(1454,6979977283),(1465,1035946675981140102),(1467,972878684850626695),(1468,6913015887),(1480,56631157776469),(1485,118761685950662),(1490,69825297244211),(1494,563003285842878496),(1495,68725986926624),(1499,307042379040141845761037533250),(1503,68725986992195),(1506,8120967235),(1507,999912929481842848),(1510,69825901371479),(1512,6494042131851214160008),(1513,32040297616812779986280454),(1516,140202699489376),(1518,118761685926095),(1519,136904097587413),(1529,8523669571),(1534,8120721449),(1535,999917328870793351),(1536,1139529467276443801),(1537,139102651064473),(1538,118761551241352),(1542,69827377815614),(1545,68727664771117),(1549,7382827025),(1555,60480119504937),(1556,131398619496489),(1560,122602056712224),(1563,14698610903),(1564,11946737727),(1566,9371990951566763212966),(1571,17114218662),(1572,17114488998),(1576,136903493353625),(1579,127558852477103),(1580,84122639843412),(1585,84122639843424),(1587,563017030610559046),(1591,981897982155882520),(1601,16040902799),(1603,2576128491667288936085707345477676),(1605,140754468946125),(1607,136903694426260),(1619,1139548151658323985),(1621,37782953658532082238308398),(1622,50583374045252),(1625,572025879535558743),(1631,15235268792),(1632,1139532215988297893),(1637,977398225181523992),(1639,9445872513898264248482),(1641,463924093771915289),(1645,1121515609998917656),(1646,1116976830227726456),(1648,12876304794493026664514),(1656,32038674249289998237229062),(1657,60480119644208),(1664,122060287959187),(1665,1153060608667254963),(1666,1067474069577007252),(1667,67103352950413652806238343),(1668,262472305979671137239970709570),(1675,119687567288493311217205314),(1684,572025878663061566),(1688,14429618323),(1690,1040453574143393927),(1693,382835108136296470),(1699,887266306565677081),(1702,69825498677335),(1705,12819202210),(1714,7674566190327542120583),(1717,563017031013433421),(1719,5922721114836959459402475278508036),(1722,972895731106242695),(1726,1842030525804879918),(1728,53330475089945),(1730,8389492795),(1732,999917328065298598),(1737,31434026881047496004640776),(1739,69827377856572),(1740,3837386685927330750489),(1741,4161241129),(1742,53330340872217),(1744,68723436593188),(1745,572024229798355023),(1748,68725584339012),(1751,8523726907),(1755,3837206520499544596488),(1756,16845881510),(1759,15089828501747556081668),(1761,68726724976693),(1766,828732157404700766),(1769,1148555359369805984),(1770,60480119504941),(1772,138001058357342),(1774,495453139857178701),(1775,47830903496711),(1778,468400752277233669),(1779,57180980633668),(1781,314468810091802611547632033836),(1783,1639378441399410732),(1787,972861642084851847),(1791,9408965503957450866848),(1794,29140078370836),(1796,495453138984624189),(1797,891803995416363143),(1804,468422194566078471),(1809,69827176153135),(1815,572025878663045173),(1819,2535563671855448907461402672087084),(1820,9445881522744169005080),(1826,69825901346907),(1827,69825901322327),(1833,117661570228367),(1834,468427692124217361),(1841,2576140874392338483305826174320684),(1847,56631157809239),(1861,572016533216559145),(1864,53329065615380),(1865,60479649480745),(1869,1677885457),(1881,139102718173331),(1889,12683911200),(1894,69825901346903),(1895,8523413689382341042342)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2610774 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21420f9c2f90f85 0x66406e81b50092 0x62c10584c91b72 0x15fc124864d0c92) (w 0x261413986251d26 0x1f2c2e78657107a 0x6443e280070f8e 0x17f4046832b0216)) (q (w 0x10242b9418b835a 0x125c124815d0b52 0xbe43e886f50416 0x36744a280af05fe) (w 0x1f2c1398d8102ea 0x62c39785490f46 0x1c0c887c50f8e 0xc3c057c08d0c4a))) (q (q (w 0x17bc0d58d9c8317 0x1cbc0ba85490fa2 0x1f1c00382730316 0x37946b741ab811a) (w 0x17c1818693015a 0x36040ba8d9d0ed2 0x1cbc0d5854904e6 0x1f143e380af0316)) (q (w 0x1c3e587a30322 0x37943a74007811a 0x14497405f8002 0xcf2046c9850606) (w 0x6a057c83d000a 0xf5c341401b8a86 0x24245ff800c8317 0x130c2f7842512ca)))) (q (q (q (w 0xccc352864c8323 0x9ec4e841ab8632 0x191c04b83ef0646 0x6b60098b450c96) (w 0x1de038807703d5 0x137a0f7c17d03dd 0x1f2104c475059e 0xcac2388dff1122)) (q (w 0x1c21285cf0bde 0x13a42e781af0026 0x7ac04380c880fb 0x222a0c6c18d0032) (w 0x46408d86b1116e 0x632114c0070866 0x1dc36c423982fa 0x4c14582c0847b))) (q (q (w 0xabe0d483a88517 0x7ac1a980e915d5 0x11c41b2837d1332 0x5c03e40e9884a) (w 0x5e2e781af0026 0x11c203ec3af09f9 0x9ac16542c986ee 0x1c42135c2010562)) (q (w 0x102c22243038602 0x5f423284708617 0x18c0ea434f9076 0x21342e280530572) (w 0x18e1958471109e 0x10942e7809f03ae 0xae60098007002e 0x9cc00287ff125d))))) (q (q (q (q (w 0x153424e85ef0816 0x153400384250616 0x1b02185c2b9002e 0x422180df0cf6) (w 0x2afc11480b7116e 0x30a4326422995e6 0x15342e786570816 0x17f404f829b002e)) (q (w 0x8a2185c30b000e 0x15340038433000a 0x5c5fe801700d6 0x2a4a114c2b90616) (w 0x27f46f280b714ba 0x141398af30232 0x1ccc035801b0f56 0x5c15c8007013e))) (q (q (w 0x5e274822908a6 0x7aa00dc0f106f5 0xecc575422981ea 0x9145418bd28573) (w 0xcf46f282e10446 0x9cc49789fd1062 0xba122caf30a9a 0x240c3e888091572)) (q (w 0xc2e3df8017125a 0xc6c45880fd1259 0xcec3e987cb04de 0xc2c180819f067e) (w 0x67e0c18483002e 0x9be1bc81c71b11 0xc2e07080ed0de1 0xf5c229834b0fa5)))) (q (q (q (w 0xba1a5c017090a 0x13f43df834b0952 0xba1b9c92d0816 0x2904102c2050782) (w 0x1efc1a5837306f3 0x102c0c1892d09fa 0x11c41fc85368697 0x7241e688970b92)) (q (w 0xd2e1a58377059e 0x102c0c18b050e69 0x27ea1b9c0170e7e 0x27a41a983310352) (w 0xdcc28a83771692 0x12ac2548b290d8a 0x24b427e84c9090a 0x1cbc39b873f0902))) (q (q (w 0x114c2e7840b0696 0x4c1eb8183002e 0x2b520cfc19f0032 0x240c00c434b8d96) (w 0x128c26e880907ae 0x24dc4968ab913d6 0x114c3e087d30816 0xfa21b9c7bf002e)) (q (w 0x8408383890336 0x46c4428b290d26 0x102c06b8ab908aa 0x53a010c92d178a) (w 0xbcc07e887f00b6 0x10ac48187d10bc6 0x12142648bc50816 0x114c0108937125a)))))) (q (q (q (q (q (w 0x24dc5e2837881fb 0x41e2298021125a 0x132407e80191302 0x173c0858481125a) (w 0x3f60cf83730f7e 0xb3c536890904d9 0x1324400845302f6 0x102c27e84ab1012)) (q (w 0x1cfc4968013002e 0x53e0c180170fa6 0x53c49687bf005d 0x53e0c180fd076a) (w 0x2c6c19885030345 0x265c2ba80951122 0xe9c390825f02fa 0x202402b806708de))) (q (q (w 0x35c4f5811b09ba 0xe8400b84530fa6 0x42c24080fd076a 0x2f1420587bf0b9e) (w 0x24dc24284a10992 0x66e009814f125a 0x14545a4801d0141 0x66c083802109a6)) (q (w 0x24b449b84c9090a 0x3f41da8453178a 0x1efc2e7810b0902 0x49200ec013029e) (w 0x9ec2324021859e 0x118c0e380551aa6 0x8418581cb011e 0x156009807b059e)))) (q (q (q (w 0xbdc19a88e70c45 0x5dc02a87208143 0x15600b873f02de 0xe40e48a6b0549) (w 0x29425a85fe81fb 0x118a083c6cb0142 0x53e00982cf108a 0x1ec21f84c70041)) (q (w 0x3f438c419b859e 0x66c0508dcd0532 0x13d40c1816f029e 0x173c32a82cf1bb2) (w 0x128400b84f1151a 0x72c3fa40fd82ee 0x3f438f8dcd0336 0x38bc0bb816f059e))) (q (q (w 0x3b401040fd89e2 0xb0414a807303d6 0x7aa0a7c2cf08c6 0x38407687cd007a) (w 0x47409440ed8196 0x5bc07682cf0042 0x114c19780fd13da 0xa945d2810681db)) (q (w 0x195405082990072 0x38bc39e81830b9e 0x12a425184f50942 0xcbc00b84f115d2) (w 0x2cca01cc0ed08a6 0x83410780b3072e 0x340441d846f00ee 0x195420584f70992))))) (q (q (q (q (w 0xe400980170b9e 0x3b424081470e7a 0x7402a85cf1c5e 0x8201cc01d02ea) (w 0x1ec042827b0626 0x5bc0bb87131aa6 0x1cbc0b7814f0026 0x740ba8039003a)) (q (w 0x18b44c68632803b 0x762a3801c8073 0xd4c0ee85190719 0x156286850b032a) (w 0xc54050c4e71075 0x170430d861d07e6 0x1954404856b00aa 0x9cc1c088d7184e))) (q (q (w 0x102c3fb85cf03fa 0x4c00b85bd0e42 0x22cc4ef4055803a 0x20ec0d9809509ce) (w 0x330400982e5156e 0x1c642b5850d0a16 0x115c3a588d70e6a 0x195400e81fd0816)) (q (w 0x111a076c5cf002e 0x24240a584e7064e 0x240c30d861d0032 0x1d2c46b87190ad6) (w 0x1954645840b08ae 0x170400985cf002e 0x742f5801d01da 0x28400c40ed80aa)))) (q (q (q (w 0x4c2ba85771206 0x3b43a587f48143 0x1547178055003a 0xfcc02e83b880ab) (w 0x15fc0df86b30942 0x9cc46b8c270ad6 0x1c8428180130816 0x3b600b85cf08ae)) (q (w 0x49458082bb0a6d 0xfcc02b84e706ee 0x15ac2bf81bf0d66 0x102c13988d7184e) (w 0x3b406580130302 0x173c22b87210a06 0x6541f440ed802e 0xd5c05085111526))) (q (q (w 0x2564429804706a6 0x1c84076873f1a76 0xcbc5fe85cf08ae 0x140c00b840b08a6) (w 0x309c3e1883c808f 0x12ac05c83d901db 0x114c197801d1012 0x7402380170816)) (q (w 0x30e44d8404780aa 0x9cc35940fd850a 0x2edc0ed857f00ba 0x13dc08984cd1652) (w 0x102c281851513da 0x12a400f880e820f 0x161c083872b0946 0x38bc2058c2711ae))))))) (q (q (q (q (q (q (w 0x114c197801d17fa 0x187200fc04700aa 0x1d1a023c5c3062a 0x1560c385590c56) (w 0x11c2089c0130df5 0xc9c029c1d500a6 0x376416082c30992 0x1caa0a5c5c30b8a)) (q (w 0x66e26984f1083e 0x1014279841f073d 0x11a407c419f899a 0x55c2e08a7b142a) (w 0x79c46d40f98c42 0xf042c381130fa2 0x235c61387c90ad6 0x173c32a840b0e96))) (q (q (w 0x2ff425087d30f96 0x55e00b801f003a 0x76e2c482631d25 0x79e2f783e70505) (w 0x83e40382890e7d 0x1cea0f3c01303cd 0x79c136c2d1059e 0xf8418a828283cf)) (q (w 0x84c0e4884c8513 0x4c2f782890902 0x11ac0e48c488513 0xb4424084e90426) (w 0x79c08585ef0512 0x4020f3c4a10866 0x15ec0aa80c11222 0xc9c6a989090dba)))) (q (q (q (w 0x306009808702fa 0xa4c0e089090705 0x30416082c50b8a 0x97c05283d70032) (w 0x240c3908d810026 0x12842198083135e 0x42c3e084a90946 0x7043a440c181ae)) (q (w 0x128416082c50b8a 0x83c06083190026 0x3060f3880705a2 0x19442f78c8b0139) (w 0xcbc060409d8792 0x2b9414540c188a6 0xe5416888090656 0x12ac21980c1100a))) (q (q (w 0x4065f987ae8183 0x5d40f3ca0f0695 0x161c2d3420f8202 0x188410d856b0d06) (w 0xa4c0e089090432 0xc6416082c50b8a 0x84e009831d0636 0x102c0058101041e)) (q (w 0x33cc10d8e628513 0x283c10780a51006 0xa243dc82130106 0x102c229832f01ae) (w 0x12a425181e6841f 0x1c6423b821c83cf 0x227c10ec00b0e6a 0x79c0b7817709e2))))) (q (q (q (q (w 0x84c0c18453065e 0xcbc25484a30942 0x79e0c1840b08a6 0x5ec0a78327156d) (w 0x79c39d86550427 0x12a425184a1041e 0x79e00980c10c4a 0x83e205802f09f5)) (q (w 0xb4413687b902ea 0x114c19784a903ce 0x15ec02041e78182 0x242410d86210d06) (w 0x171414981c10432 0xc6c18e82c1058a 0x84a020c0130632 0xe9431942138026))) (q (q (w 0x102136c0830676 0x4c04e40419206 0xbbc03988588513 0x128c017826c852b) (w 0x1ec42c426d8952 0x1714310429985b6 0x285c27187668577 0x299c2f784e91206)) (q (w 0x62172c0130a06 0x176427182190bf2 0x4c2818a670346 0x128417288068617) (w 0xc4e0f384410a72 0x240c3b38db91915 0xddc53a86250caa 0x2adc0e285330a62)))) (q (q (q (w 0x128418986250caa 0x79c22085030a72 0x4ec00c43138026 0x86432a82e714ce) (w 0x140c0d18ab709c6 0x4c3a4413b8026 0xdce29e87f68697 0x10406b832f04d9)) (q (w 0x128429e87af0e6a 0x114c19784a90946 0xb4449c888f06e6 0x79c189800b0a72) (w 0x5d429e821c8083 0xc4c020816f02ee 0x134c1ce404183ce 0xb243b341e79072))) (q (q (w 0x8761da89031552 0x8e2136c96b0e39 0x1d1c679871d04be 0x13a441180f70022) (w 0x1f3c60187f30b06 0x15d431440f787ae 0x13a441183db0032 0xf5c3e785ef01ee)) (q (w 0xb9422040f78026 0x128441c80f70a72 0x1043dc87f90bfa 0xb9c45b80da81ef) (w 0x1f3c40380f7076a 0xc2c22040f78082 0x201c25080f70a72 0x244038899681ef)))))) (q (q (q (q (q (w 0x18a41a3814d04f2 0xe842ba82b9161a 0x24600987cf0bde 0x24417381910031) (w 0x300c39d817504da 0x121440380130f9e 0x10425080f70906 0x97c1a7871c8123)) (q (w 0x18cc67987470992 0x3de00987f30b02 0x53625b86db15a9 0x1fe43f985811bba) (w 0x79a0c8c40b02ea 0x1ee43fc85fd043a 0x1cec0488175084a 0x64402087cf1806))) (q (q (w 0x1f3c601873b0bfa 0x13ea0c8c0910082 0x5d42058191099a 0x1043e78c030e76) (w 0x119c44c40918122 0x7ac22582b90272 0x14cc1bb837d068e 0x1394281813b038a)) (q (w 0x109404885390882 0x24602084a10f9e 0x276009809d0fa5 0x37740a684cd1c89) (w 0xa6209cc40b0f96 0x5d4389872f19b6 0x4e209dc45302ee 0x27452080a30bfa)))) (q (q (q (w 0x24409d800b0942 0x240c51e41398082 0x24409c82e317be 0x14f405141398942) (w 0x53629e87348277 0x14e409d82d111a1 0x10602080910272 0x1c603881c71c15)) (q (w 0x24639d8ccb0ced 0x1d9a09cc42508a6 0xb2415c413b88ba 0x208c2128d35068e) (w 0xfd415c419189d2 0x13a441182b5027a 0x1064274864d1906 0x64609c81750322))) (q (q (w 0x117438e81cb03d5 0x7aa0e2caa906be 0x34d41c283770276 0x10946dc81c508e2) (w 0x4ee4e681c913b6 0x280418d84d30149 0x1fcc22080f71b3a 0x64440385e30276)) (q (w 0x1ee43fc813902ea 0x195c3e784250602 0x201425584ad094a 0xb8a07bc0410942) (w 0x4ee25081399466 0xa2a0c8c4ab1655 0x71600582d10656 0x4ec25587d30322))))) (q (q (q (q (w 0xb442a9419181ee 0x87631281e78ca6 0x64602080f70322 0x2a6c39e84770529) (w 0x5d410780c08473 0x12a43fe87bd0472 0x3dc09d81910fa2 0xa4c16040418082)) (q (w 0x3060098d530432 0x109400984e900c5 0xb62031c10b03ae 0xcfc3088b0f04d2) (w 0x5d4031880715de 0x2443dc87f90602 0x18e3e7842508a6 0x1cd2048c3030081))) (q (q (w 0x4e413a40f781e2 0x12ac25680630122 0xcda031c0410942 0xbdc136817d105a) (w 0x13240ba8aa90e22 0x351c57540918082 0x34d42a583470816 0x12843f98091084a)) (q (w 0x364c74840918082 0x646035817504e6 0x24604880410a8a 0x10404885eb0f9d) (w 0x201460187ce8123 0x83e048873b00c6 0x8e60098575037d 0x18e41bb85950461)))) (q (q (q (w 0x25411c8aa90ece 0x4c28189030dba 0x24244dc82188463 0x4c2f783db064a) (w 0x8e40cd88068473 0x1ee43fc84a10992 0x13a411c419b900a 0x382c0e88ab70caa)) (q (w 0x8c466e837d00de 0x66c49681770e3a 0x201402084a102f6 0x83c048873b00c6) (w 0x11620cdc7f30026 0x1d2c40341d1865a 0xc8c48489b8841f 0x4c2f7845903a2))) (q (q (w 0x18c40284a1041e 0x14fc28a80910e76 0x39a048c19b0082 0xbbc38c80e78302) (w 0x10d439a8e5508ee 0x2c2a580cb01ae 0xb4c270419b8026 0x1cd40e8c17b08ee)) (q (w 0x4e4051819b1d22 0x24400580410942 0x14fc3a5809c8147 0x2cb43e880cb165a) (w 0x18c02084a10196 0x1cf204ec0a30122 0x3a4434d419b9d22 0x244020809d0276)))))))) (q (q (q (q (q (q (q (w 0x6043368126813b 0x32c1778e550e3e 0x10d4282853f08ee 0x395407387208277) (w 0x14fc065800b05de 0xa2439f801308ee 0x4ec21a80d70942 0x172c0f240e787d6)) (q (w 0x20240cd847704ae 0xa2439f413b81ce 0x39c09d81d11d22 0x10404e83eb0942) (w 0x106051809100c6 0x10425081390f8d 0x28468182c680c7 0x25dc19c87170632))) (q (q (w 0x188c2b58e8a8123 0x14bc0da809105ee 0x20ec38b409184e6 0x17f44308090813b) (w 0x14fc13987330f56 0x24600587e30942 0x2dcc18a80090365 0x172c15d85d3120a)) (q (w 0xb1c05082c50b92 0xce438b8319081a 0x132429781b512ee 0x2600587e304e6) (w 0x35f437a8def1d15 0x14bc0dc800905fe 0x1f942fe84a10992 0x2600587e304e6)))) (q (q (q (w 0x11ac18a85c31371 0x2413e80131076 0x1882004c7330942 0xce438b82f70142) (w 0xb142e283190e46 0x132429781b50586 0xb0a051c2730e66 0x1d2415d85c300a6)) (q (w 0x5f441d8a6d062a 0x1c5c009800b0142 0x242ea80a30286 0x128439986350122) (w 0x1fb2004c00b0fc6 0x128400480538512 0xfb416885de8013 0x28e18a81fa8123))) (q (q (w 0x4c40b183190d9d 0x9e404a899700ee 0x103427385751636 0x50c38b80a302fa) (w 0x272073c0130e66 0x39c00987330286 0x1ccc0a187170146 0x2c3f184a10012)) (q (w 0x7ac01a823a8013 0x554064813100ee 0xc54106817d0dba 0xd6009808504f6) (w 0x744250800900a5 0x942004c04100c6 0x210a008c00b0022 0x114c29f8a49074e))))) (q (q (q (q (w 0x2c3f187ab0fca 0xbc2029c2730fd6 0x14c3f6808589d2 0x19438b800b02fa) (w 0x712029c7330c6a 0x14c10e87ed09d2 0x243f584af094e 0x260e8804100c6)) (q (w 0xb140d181c10181 0x243f44053997e 0x9e45e840098082 0x1fd425587c88083) (w 0x19618286b480c7 0x16fa04ec6fd0fa5 0xd62060c36906de 0xd5c0b940298052))) (q (q (w 0x39e20486828193 0x1fa409cc0091311 0x242443a413b8e76 0x20ec273818d04f2) (w 0x5f42618903006a 0x22e440240358026 0x5ce00484fc82ab 0xb320c6c0130431)) (q (w 0x4c188419b8026 0x6ce0098d528347 0xe5a0e2c0130579 0x4c55b41e58026) (w 0x8360098a3a83f7 0x333a107c0131075 0x4c36e42198026 0x8ee009834c8463)))) (q (q (q (w 0xaaa128c0130c51 0x4c1e442578026 0x6fe00981be84db 0xa0a13ac0130611) (w 0x105c2af40138026 0x9f62128bdd186e 0x217a141c0e500e5 0x10b409884711122)) (q (w 0x337403980208263 0x2c64554826f0262 0xc84167821303ca 0x4ec0bd814f064e) (w 0x1954403800902aa 0x1fcc29e88070e96 0x38403941318fd2 0x1162070c12d0252))) (q (q (w 0x4c6098813b0656 0x139c2388047041d 0x28408983f306ee 0x1314195824e808f) (w 0x28402381bf0caa 0x4c43f4896f0e3a 0x262a098c13b0012 0x4c44028301035e)) (q (w 0x262439741318012 0x6cc16880528277 0x51c0aac0a307da 0x6be0988009126e) (w 0x1ccc0a181550e2d 0x4c40d784730f8e 0x50c0f381308287 0x5564c787ea8287)))))) (q (q (q (q (q (w 0x152c005874b0e69 0x26241f58734835f 0x57434141bf8016 0x40420589d305fa) (w 0x178c6d1842f0e6e 0x2924560856f099a 0x842080c7350816 0x10bc594810104fe)) (q (w 0x1ba43f141019492 0x16d4500415d8016 0x114c30c41e58872 0x574203840103ca) (w 0x35c3f287ab0a96 0x1f8c23987c70e66 0x14820aec00b037e 0x10f43e683870376))) (q (q (w 0x17ac3e941bb8802 0x50c0ae873f0fda 0x50e09884730012 0x6b20aec40b02e5) (w 0x17bc328814709d2 0xe020b9c16f0016 0x5cc39e81ad87da 0x114c09c8cdb02ba)) (q (w 0x55209cc1430262 0x55639987c70ed6 0x4c423980090272 0x2b8c71c41398286) (w 0x2120aec9890ca2 0x26240b9c21502de 0x4e40aa800b02ba 0x4c400484730286)))) (q (q (q (w 0x50e09880910273 0x4ea0aac4e917bd 0x256c5cd413b8bd6 0x37ac606413b8276) (w 0x10bc560856f1492 0x1cdc0c1854b0e7e 0x1cf4205800b0e6a 0x5560aa813b04fa)) (q (w 0x1cfa0aec13b035d 0x57609d815d0ed6 0x1cd439b81830201 0x5cc39f41018816) (w 0x1cbc0ae873d0202 0x50c2a5813b02aa 0x4e4098800b0012 0x4e64c787c68203))) (q (q (w 0x4c408084ef17bd 0x16040dd8c268277 0x1f1c31a87e50fda 0x24005854b0fc6) (w 0x4ec09881430202 0x1fac09d81388287 0x4c400487330ed6 0x4c40e881430202)) (q (w 0x2c9c201842e8013 0x264c3fa4101899a 0x89c40d41318f92 0x70c0b541398b02) (w 0x135c67084b08277 0xdac76680db090a 0x149c3fc87b9179a 0x91c3f984410fba))))) (q (q (q (q (w 0x201c00487dd100a 0x5561e088f48287 0x1b2c684817515a9 0x5562f1815482bb) (w 0x144450a803103e1 0xd1c0f5852506c2 0x57425287e88063 0x1cec3fc87b902aa)) (q (w 0x1fa20aac8070286 0x50c39d81551326 0x161c26b8a2682ab 0x1f74403814302aa) (w 0x28c10741438012 0x294530871d0147 0x135c26485811b5e 0x201412387f31d9a))) (q (q (w 0x1fe440380090fba 0x1c2474540a58f72 0x1ee40358273091e 0x1cec766844109ae) (w 0x1f7440282470fe6 0x29640380a50012 0x2942038c270145 0x3b3422084c90b02)) (q (w 0x91c3f98a1f0e3a 0x243ee8807100a 0x201412387f31c8e 0x28e00487dd100e) (w 0xc042f181430c11 0x1b0a051c8070146 0x31c62340a58b22 0x20dc57e8346818f)))) (q (q (q (w 0x1324195864b0b8a 0x55638781148287 0x1f3c250814309f5 0x24dc0ba840b1326) (w 0x195c0ba80a308fe 0x243ee8247100a 0x8da051c7f30e76 0x1ee427d84cb099e)) (q (w 0x110421981750ff2 0x1f741b5840b0a2a 0x5520a1c9890012 0xf541c9839f00b6) (w 0x5561b58175175a 0xe7c1c4870f12e5 0x5d45d684cf1a2e 0x41408184fb02bb))) (q (q (w 0x102c0a18baf02aa 0x243ee87f90f72 0x50e28a844102ea 0x28c0a181df0f9d) (w 0x1fa439d80090fba 0x22f41fb8e528147 0x12fc2c188f88287 0x1f3a0b9c5b10b5e)) (q (w 0x1cc09241af8ef2 0x6ee1a18cac824b 0x5ac0b380bf0845 0x6e361801a82cf) (w 0x1fcc26882cf093d 0x13b20b5c7dd179a 0xec442e84991d9e 0x50c0e78095041e))))))) (q (q (q (q (q (q (w 0x5dc0d9820d0e3a 0x130c089892d1a0a 0x2f343f9865509a2 0x3c43ee880702f6) (w 0x70e13980ae837f 0x70c18d88ef0d05 0xbcc51388770b12 0xa020e1c40b0bc6)) (q (w 0xf8c0e18805037e 0x28c3fc87b902d6 0x243ee880709a2 0x396072822882d7) (w 0xb3c0bd89db0249 0x74c705412581e2 0x50c590845a837f 0x1d426a414386ca))) (q (q (w 0x73e261823080eb 0xfc401d835d0825 0x9ec1e880810342 0x17143d988688103) (w 0x21340e4832b0582 0xd7401d41d1859e 0x2e4404487cf01ea 0x1fcc0e884c912f6)) (q (w 0x4c0e480790342 0xee167884d0a9e 0x3c436185710ecd 0x8ac0af40799046) (w 0x130400d815103e2 0x6e043817b01e2 0x1f740b5803b0145 0x8e46e9403b8012)))) (q (q (q (w 0x17bc26184c902f6 0x311c1e1888c8113 0x2774043824b0156 0x168404a8075049e) (w 0x1c740e789db0656 0x224496816f02ee 0xa0426185ef01e2 0x226004816b0146)) (q (w 0x59c2e1807908f5 0x6a03cc5ad0c96 0x6bc05189db00ea 0x93c2d680790992) (w 0x5bc0bb871d0656 0x201432b8301125e 0x5ac051803b0112 0x394097403b8012))) (q (q (w 0xa0c096407596ee 0x2261b281e080f3 0x202201dc03b0fd1 0x2c3ef87f5179a) (w 0x1c845e687168147 0x1d2055c7150e32 0x5fc03d82db08f2 0x1d63e9873f0e42)) (q (w 0xd4203dc1210e61 0x1f7a07ac3e31c8e 0x30c413640c38186 0x2c205891d0fee) (w 0x1cc4f3412182ea 0xb6c23c8eb300e7 0x130c090873501ee 0x48600587e30fea))))) (q (q (q (q (w 0x1604319831900a5 0x1a416883ed09a2 0xd1c11840538242 0x7fc05581c1038e) (w 0xe4c261805700ce 0x149c005814907da 0x14f41b582d100a6 0xec00480c30242)) (q (w 0x1e3c00940698816 0xb4426180690ca2 0x163c1ff40138076 0x4c3f686510f1e) (w 0xec06184c300a6 0x29c12e40138012 0x63413c80410126 0x23c0be858f0692))) (q (q (w 0x7c2029c17d01c6 0x1a607d807f0102 0x213c07d85cb13ad 0x2f3440482d10a9e) (w 0x1fac00480c30242 0x1fac3a680130076 0x1a8403940138026 0x1cfc15382db08f2)) (q (w 0x14d2039c4c304da 0x58c0a3814505b6 0xf1c1e98c8308c2 0x13ac2c780190cc2) (w 0xf840b7800b1046 0x864261878f107e 0x13ec03a85ef0ca2 0x2f3403984c9030e)))) (q (q (q (w 0x30c09085270816 0x24009828f0076 0x1cf454d8c5080e7 0x4e01d801300e6) (w 0x24743fb8ec307c1 0x334c261800b02ea 0x4c01d80090186 0x1cc66987f480e7)) (q (w 0x2401d80c30016 0xf3c00640738026 0x13240be820f062a 0x1f8c3128ecd045e) (w 0xcac1ff400d8986 0x1fac005800d0fda 0xec00480c300e6 0x3dc019400d8026))) (q (q (w 0xce01d800b0e6a 0xa9c23c83751801 0x1ce261803b0e7e 0x20fa03ac0f1191d) (w 0x2f34205807311ce 0x30c26180330a7e 0xa3c00982730076 0x1d2009c009001a)) (q (w 0x34009873d08f2 0x11f4048400d8076 0xec00680138216 0x4d43e38cd30012) (w 0x149c00687d10016 0xce004803b0186 0x1f4401981ed0449 0xec0618527001a)))))) (q (q (q (q (q (w 0xb6c491400d8012 0xd84015865e8067 0x872015c0fb0352 0x1ce01d800d0bfa) (w 0x1d603b82af0a9d 0xc044ed89770e2a 0x3403982d10fc2 0x1c62039c03b0012)) (q (w 0xb444ed897700ea 0xc0401d800b0fee 0x1d603984d1001a 0x554081810502b9) (w 0x102c5d7851716ba 0x1d40ba800d0a7a 0x1dc034407380e6 0x17f40be89db0a9e))) (q (q (w 0x1a601d82d1001a 0x1ce0ba80731259 0xaa03ac53d0271 0x269c1eb854f0d86) (w 0x17cc3f687e50f56 0xb4403a85fd07da 0x2c3f180090faa 0x1cc00683010076)) (q (w 0x6411e854e8057 0x1c5c41189db02fa 0xed419f825f04ee 0xb4403a87ed0056) (w 0x243ea800d0602 0xec00580730fc6 0x1041a4818c8057 0x3ec040807f012e)))) (q (q (q (w 0xcac034854f0d86 0x276c03a80770fda 0xac0b7814705a2 0x1f8c006810b0992) (w 0x243ea803b0016 0x32fc287402b80e6 0xb441f681a906c2 0x3b343f6832b0a9e)) (q (w 0x2c3f1802b05a2 0xec03980090faa 0xac181800c8057 0x1ce2b688d680d3) (w 0xe9c07a89a7080e 0x10cc18082730be6 0x1f8c29f87e50f56 0x14fc6cc40758016))) (q (q (w 0x39bc684859c8127 0xc040498401080e 0x1eac219836b00ea 0x2c3f1853f0fca) (w 0x3400480690faa 0xca015c02b0076 0x2c39a80f708f2 0x33c1b586de8067)) (q (w 0x1a60c1840b0602 0xcc28b853d0866 0x2403d828f0076 0x1aaa03ac00d0056) (w 0x24e36b86bb06e2 0x21dc1b587370306 0x1cd448d84ad0816 0x1d4219800b029a))))) (q (q (q (q (w 0x34004828f00f6 0x25e015803b08f2 0x1b04011867100d9 0xf44cc86d70726) (w 0x102c21989d903d6 0x1284256835f0a56 0xcc48d836b0a7a 0x3403d803b0602)) (q (w 0x1d4004802b051e 0x1cc36f4033812e 0x5ca036c36b0816 0x246c256836b0816) (w 0x102c0c1806d10ee 0x1cd4039c73704e6 0x10cc01d800b08f2 0xac147800d00f6))) (q (q (w 0x1cd203ac0330012 0x2c07b800b191e 0x24039807a812f 0xe3a039c00d0a96) (w 0x60c036891b0942 0x145c04b807301e2 0x3403d854b00ea 0x2414780330076)) (q (w 0x1f52015c4330056 0x4c43f140338862 0xac009803a80db 0x6e43a740138012) (w 0x35c16a895300ca 0x9cc3d587e50f8e 0xcc036801319a6 0x17f401d800b0012)))) (q (q (q (w 0x4e00683010056 0xec00581ad0f91 0x4c147800d0056 0x14f403440338012) (w 0x21dc256809280cb 0x14f40c180651236 0x295a032c40b06d6 0xe7c12d812b090e)) (q (w 0x202c1aa84cb099e 0x19420d84ab195a 0x14f41b5840b0a2e 0x1ec147800d0306) (w 0xce01980090026 0x24ac19381d5112d 0x10fc3dd81eb0c6e 0x22fc065871905a6))) (q (q (w 0x17f4031873507fa 0xec00583010056 0x7b4039400b801a 0xae005803b0056) (w 0x132c0dd803f0ff5 0x202c4068a5701a2 0xac20d84ab07fa 0x3428b800900f6)) (q (w 0x4c14780330016 0x321c50040098012 0x1d3a005c5e3095e 0x36fc016400d845a) (w 0xae10f849a8027 0x18b2016c1011491 0xe4a019c58709a6 0x27a201dc05b0086))))))))) (q (q (q (q (q (q (q (q (w 0xbc26986c7077a 0x24744968ad5005f 0x245e2840b1312 0x242a387bf02ea) (w 0x742bc80e8807f 0x151c40482470fc2 0x2449684c90942 0x7ac1a380808087)) (q (w 0x276c0be820f00ee 0x1f8439084251a6a 0xc04133809d12ee 0x24b426480430bfa) (w 0x20043e081751312 0xe4a01fc03f0fee 0x24b2021c36f00b6 0x242c08989040a))) (q (q (w 0x15043df8ab302ea 0x1443f040638012 0xd64ed803480a3 0x109443f80670e42) (w 0x24b4264840b003a 0x144404800902ea 0xab2028c0091012 0x1c3c0608d850d82)) (q (w 0x33c44282410416 0x264c49f8267128a 0x1214028830102d2 0x19540ba8989125a) (w 0x18c3e0840b0086 0x173c01f85410f7e 0x1040fd403f8012 0x7ac208807f0942)))) (q (q (q (w 0x72c0be80b50f8e 0x15c0308a93006a 0xec08d81150e2e 0x64a01dc7ab1d36) (w 0x1f1c33384c300b6 0x32c06b80d3019a 0x14a42a387ab0076 0x1074058403b8012)) (q (w 0xd43e380d70236 0x101c20786cb0e2e 0x1eac3f2803b0802 0xee12380090a52) (w 0xeac264858b041d 0x1c5c2cf817d144e 0x25144bb8d9704be 0x2b5401d87eb0602))) (q (q (w 0x173c32a87ed0fca 0x14a201dc03f0012 0x2782020c009008e 0x1aa428483ab0da6) (w 0x8b4179831b0666 0x22c42f181a51b2e 0x51c02087eb0602 0x173c3f186550076)) (q (w 0x1fb42a387ab0fca 0x382201dc009007e 0x46c21d88850716 0x1f1c01b852d01ae) (w 0x23b429480350902 0x160460d87170b9e 0x10600487ab0a8e 0x17cc6b580d70965))))) (q (q (q (q (w 0x178c12c8a49110a 0x1043f583011162 0x1eac3f28ad50db6 0x1062c080090a8e) (w 0x10e419988610071 0x1f1c01b852d01ae 0x1fac29480350902 0x160400487ab0b9e)) (q (w 0x1b8428484d8806f 0x292446d85f30666 0xdc1808c0d04b2 0x306c32a87170082) (w 0x1eac2a3803b0b02 0x173c01f87ed0fca 0x134401740378012 0x102c4968ad509fa))) (q (q (w 0x1cc401a801c805f 0xe63998009048e 0x8b417980330b55 0x178c0d284ad094a) (w 0xe439e83011162 0x1cd432a802f028e 0x1ccc39b81830b9e 0x2401b873f0a8e)) (q (w 0xb401a873c805f 0x195435386a90e0a 0x375400e8daf0e8e 0x2f342c082f50e62) (w 0x1ccc39f840b005e 0xdc0c185470e6e 0x2bf2016c0090b9e 0x7c3e9402f8b96)))) (q (q (q (w 0x15340c840358012 0x11a01bc009005a 0x16f438b80398caa 0x14a401685cf0fc6) (w 0xee00480370fd6 0x19540eb814b0c35 0x130c00485cf0142 0x14a42de87170a2a)) (q (w 0x1fb43f5803b0012 0x146a01fc02d006e 0xec01f848103ae 0x15342e787eb0a52) (w 0x2401b87ed005a 0xfe53289fc8077 0x173c0eb8273034a 0x388a020c0090a9a))) (q (q (w 0xea028c2631b6e 0xb401b87ed0082 0x16f401c8704806f 0x2401680370b9e) (w 0xd1439880370e7a 0xe601b87350e7a 0x1a9c4f480291b41 0x134425586bd0d8a)) (q (w 0x24b427e8b29164e 0x70a014c40b175e 0x2ff418088b109e2 0xee00485e30066) (w 0x178c17980330052 0x1cdc5fe854d0072 0xb4399873f03b6 0x1cfc3a580370012)))))) (q (q (q (q (q (w 0x24016854d0e66 0xd1c0e74029806e 0x1dc411815300a6 0x128438a84c90a56) (w 0x5d44c48ca7125a 0x17bc04c85070392 0x240038547002e 0x1f404480da805b)) (q (w 0x2f142a389370722 0x1f7c0ba80090816 0x1c219802d0fea 0x173c014801708fe) (w 0xb600485470f7e 0x379c00c8353018d 0x13740e4882307ae 0x2400b86250fae))) (q (q (w 0x5c23f800704ce 0x1efc5e285cf0052 0x12944968baf0a8e 0xb60168009126e) (w 0x5940298347106d 0x5d401640339046 0xde28387f4805b 0xe65798a2f126d)) (q (w 0x10606e8a2f07b1 0x1144224802f068d 0xd4c0ba8038805f 0x11fc00380399502) (w 0x1ac2e78029002e 0xb6004802d0a9a 0xdac1b880db00f9 0x24dc2058bc50a82)))) (q (q (q (w 0x7bc43440538012 0x1c5475980770a2a 0x14c3ef85ef194e 0x1c219892d0992) (w 0x173c014801708fe 0xb42a0840b0f7e 0x1c0a029c1750012 0x6f46ea85bb0c06)) (q (w 0x129426e858316f2 0x1efc5d7892d126e 0x242a0840b0086 0x442021c7a702ea) (w 0xdac0048541178a 0x5c31280530086 0xb42a087bf0052 0x1ac01c40438012))) (q (q (w 0xb402180090a82 0xa400b847f000e 0xefa016c0090b9e 0x1040c680b3057e) (w 0x276c0be807705be 0x90438b820b02a6 0x25140b489770676 0x1f9400386250602)) (q (w 0x2400b85290fd6 0x29401940398fc6 0xf0c6b240338c9a 0xbe043802f03d6) (w 0x13ac5ec86c3001e 0x276c19580770066 0x72432b81471046 0x11fc003803902de))))) (q (q (q (q (w 0xa400b85290b9e 0xe601687e30012 0x2bcc02c80cd0489 0x5c3ea87ab0fca) (w 0x100418f40438012 0x75c01f405386ce 0x173c01c8273107a 0x5c29487eb0a8e)) (q (w 0xe6004802d0052 0xa1c6c2826514d1 0x5a40f4833b0416 0x1f943128301128a) (w 0x1db429487eb0f56 0x151c00b87d506d6 0x1c40f5403f8012 0xcac2d6837f001e))) (q (q (w 0xfc0b7882313b6 0x14542e7847f000e 0x151c1b589ff0e2e 0xa400b87d50072) (w 0x237a01fc02d0012 0x15e2dc8a570842 0x101c02b810d0a25 0x1b9c029831f06a6)) (q (w 0xdac01f804303fa 0x14a43f580390a2a 0xb43f287ab0faa 0xa400b80070866) (w 0x192a016c0090b9e 0x195c2cc8319158a 0x128436583010f6a 0xe4427e84c90996)))) (q (q (q (w 0x173c23f8baf125a 0x1ccc20587370306 0x1c21984910132 0xb400480170e62) (w 0xbc00c40398052 0xcc27586c3001e 0xa6c0e489db00ee 0x5bc0a386571046)) (q (w 0x2642e7847f0072 0x1cc400384330922 0x1cd40048029002e 0x1294380402f805a) (w 0x13ac1d980408067 0x8540d580ed1046 0xbc05c883d0cae 0x1cdc2e7847f0c4a))) (q (q (w 0x124404c87330816 0x5c39880070866 0x2401685470052 0xe4c01188de805f) (w 0x1140ec8cf08047 0xb5c2c28ad90a3e 0xf642d385b10b66 0x8c256856d18ce)) (q (w 0xdc41b58a5b0726 0x102c2488033005e 0x151c39b87330e62 0x5c219802d0306) (w 0x8e0048029000e 0x4a014c2ff03e5 0x5c3eb4013821e 0x7c3f0402d8fee))))))) (q (q (q (q (q (q (w 0x2400387d30fda 0x202400b87de805f 0x2400f87c88067 0x2400f87d08073) (w 0x1f5400b87ec807f 0x24cc1c885648083 0xb1a021c4d102ea 0x2ffc0f540458366)) (q (w 0x10941d9834105d6 0x130c495890315d6 0xbdc15d4053884a 0x16e00383ac80af) (w 0x1232030c0070fa5 0x370c25081950ad6 0x32031c3d91b42 0xb3c070400d8602))) (q (q (w 0x16d421340658046 0x72462b8c3c80cf 0xb3c05d4069859e 0x9414887e280db) (w 0xcc403440718046 0x4a2034c06d0a06 0x8a036c02300f2 0x494011406980d2)) (q (w 0x1d6070802280e7 0x1c4039801d00d1 0x1d2034c0090a2a 0x1cc2e7817b08f6) (w 0x1ce0048023059e 0x1b4104815b013d 0x24034801d08ea 0x760398023059e)))) (q (q (q (w 0x71c1e6856303f1 0xb3c010818518c6 0x8a010c02302f6 0x1c5a034c073023a) (w 0x1a4010827b0136 0x5ec0a780650366 0x8600e80710046 0x114c004801d0081)) (q (w 0x1c2010c02100e6 0x84004801d0a82 0xb741ef8c04803b 0x3c37740218046) (w 0x30dc14b400f93b6 0x2f74010892901ca 0x8ea010c023084a 0x1c4c05f8df71a62))) (q (q (w 0x7c011815712de 0x44c10140418012 0x2a432a83c704be 0xfc04384c51aca) (w 0x23c037800d0032 0x1c4c702803d0266 0x1044b780cb18b2 0x7c61b817b02ae)) (q (w 0x42c0c185cf0042 0x114c1978023002e 0x52010c009003a 0x3a00ac7cd07ae) (w 0x30dc21283df17ba 0x5843d48338801f 0x1141638c390116 0x1c5c23682710b96))))) (q (q (q (q (w 0x341c026804b0032 0x30dc00e81331bee 0x106011817b024e 0x1054025c5bd0e2d) (w 0x2400e892b0476 0x95c025404d8046 0x8c020804d085a 0x1060108009003a)) (q (w 0x12e00e826103e9 0x14b415280571871 0x35d426487e301fa 0x13142ba846b1676) (w 0x381401e800d0fd6 0x114c197810b0306 0x30dc0998019003a 0xd8c1a5404d8046))) (q (q (w 0x131402685c30b96 0x4cc00680190fd6 0x42c0c18c63007a 0x8c61b8453065e) (w 0x10400e80cb1c0a 0x3c01740218042 0x8c085817b024e 0xd2007c02108a6)) (q (w 0x8c004801701e2 0x5c01087ed001e 0x67c27c400f8012 0x8c085818309fa) (w 0x80a010c01d13da 0xcd401f8655008e 0x1c4c00b85cf0602 0xbc0ab802112de)))) (q (q (q (w 0x11d400f8453065e 0xd6004800f0046 0x19541b780470071 0x17401f86bf0886) (w 0x1d3c45886a70332 0x381401a804b0552 0x60c00b85cf0106 0x55c4b787130216)) (q (w 0x74229832f005e 0x8c0078475003e 0x1d2c5e9401f8012 0x7740f1805d03b6) (w 0xbfc17c83350542 0xd6229832f003a 0x9cc6cd862b19e5 0x8400f80351236))) (q (q (w 0x11d4017832f02ae 0x7400784530046 0x2f1c106401f8012 0x15dc20680190366) (w 0x240c00e80f90aea 0xd5420e818a8043 0x131421e84390032 0x1fac48180210942)) (q (w 0x42c0c182f70602 0x1f1c229832f0046 0xbc587892f0033 0x74702808308a6) (w 0x12840338438806b 0xc0400c87eb0042 0x2c1a00cc7c705ee 0x9c419c80490632)))))) (q (q (q (q (q (w 0x1a7c142868502f2 0x6402582a50e9e 0x60c0418e05006a 0x114c017832f0216) (w 0x8c0bd8009003a 0x2a0c02387e28033 0x1c5c32a827303ba 0xbe415087eb10da)) (q (w 0x60c2e7830105fe 0x7419780170216 0x36406884530012 0x3c23a801f0f8e) (w 0x24bc00e40218046 0x1a142de8178806b 0x2400e810b0d3e 0xe60118453065e))) (q (q (w 0x12c01c831b1b35 0x114c0178035003a 0xa140da8044806b 0x65c13482a303ba) (w 0x6401080350436 0x3c00f801d08ea 0x12f400a40198046 0x5601e84a1098a)) (q (w 0xb142e281cd0695 0x19540fd40218582 0x1fac00a8021064e 0x318c702803d001a) (w 0x1f1c00c80cb023e 0x3c23a802f003e 0x42c0c185cf065e 0x5c229801d0046)))) (q (q (q (w 0x2400e854d0012 0xc6c2528220801b 0x34a465988b11b2e 0xc04011810b0306) (w 0x562b58112801f 0x1d2c46b8655006e 0x2400e86250b9e 0x34012840b0986)) (q (w 0x6600687df0046 0x265c227824b1891 0x16b404a860106b6 0x94419489db049e) (w 0x3c420588d70ad6 0x329c38a81810986 0x1f7c00c87e10bde 0x8c0068025003a))) (q (q (w 0x44a00cc00d0f8a 0x4d42b581070942 0x60c205874b11ae 0x1c2e786550216) (w 0x94004805b003a 0x1f7c00c84330fb2 0x1f8200cc023001a 0x7e00387c51c5e)) (q (w 0x16b40d5801b049d 0x1f84300883d0656 0x5ec01d871513b6 0xc0432b892f0b7a) (w 0x1f64004801d0b9e 0x3401280190bfa 0x24012801f0046 0x6600680190046))))) (q (q (q (q (w 0x156402a80290e8d 0x74567871f117e 0x7e011800d004a 0x128428181bf0061) (w 0x13446a68143006e 0x19b40c088090e96 0x34012801d13b6 0x2400c8099003e)) (q (w 0x6c32640218046 0x604195824f0b5a 0x276c33680210046 0x195c00f8cf30afe) (w 0x342e78023004a 0x9cc00480190132 0x3864428401b803a 0x18c02f84f106a6))) (q (q (w 0x3b4124808315b6 0x60c078840b19e6 0x2b3c00780030216 0x20f404c898504e6) (w 0x8c0068025125e 0xc0400e80090032 0x5446b401b8036 0x80c6a6840b0942)) (q (w 0x942e7865504e6 0x3400e80070fa6 0x64001801b0fa2 0x9200ac0230012) (w 0x1f4c0068023001e 0x64001801b000e 0x242a680150012 0x3cc3138003803a)))) (q (q (q (w 0x9cc13540098006 0x151c205892d02b2 0x2439e81750066 0x391c021400d8006) (w 0x114c01b87bd0ffa 0x2439e843305da 0x124a007c003001a 0xeec0c740158006)) (q (w 0xdc1b580150562 0x1cf43de843305da 0x202400684530012 0x363f58003001e) (w 0xdac08c80270025 0x3e03586e715e6 0x14ec33980eb03d5 0xc14682b10402))) (q (q (w 0xc5c2e5824c8027 0x11fc00180bd056e 0x704531833a802b 0xa7417b81a3000a) (w 0x66001800d0562 0x11c44db836d03d5 0x6cc212836105d6 0x4dc34c8003051a)) (q (w 0xc05e80528037 0x26fc126401d801a 0xa3400180bd056e 0x6400e873104e6) (w 0xc00680990012 0x3fc0088274801b 0x11cc048828d0486 0x46001800d100a)))))))) (q (q (q (q (w 0xa3400880bd0035 0x2400a40118006 0x340d388050022 0x10dc55f40158006) (w 0x1ac3dc811b1bbe 0x10cc001827302ea 0x443ee80090e76 0x343f48015001a)) (q (w 0x4431280a28013 0x22006c0090fd6 0x2022008c003089a 0x1902006c011001a) (w 0x3400480030486 0xc1cd87308013 0xb140e3829e801b 0x24158853b0536))) (q (q (w 0x1cca008c1250006 0xacc39a873f0e96 0x3400880170a9a 0x48a00ac00305da) (w 0xa6c11a40178006 0xc0048015002e 0xc21980c4802b 0x2b449740198012)) (q (w 0x2ebc0f48bad073e 0xc34637800507ae 0x153400480bd042e 0x6439a836b0e6e) (w 0xc17681830022 0x44147801908fe 0x422008c01508a6 0x19d433f80df0002)))) (q (q (q (w 0x2bbc08c86a3016e 0x145798abb161e 0x6001806b065e 0x2dc54140158866) (w 0x4644a98de505f6 0x9cc0468af3125e 0x1ac00a802d000a 0x4c176800917fa)) (q (w 0x56001832f0022 0x3c08187ef0489 0x1ac00280590232 0x10cc00a800317fa) (w 0xc008801305da 0x1cea007c0130a9a 0x201a008c00f002e 0x9cc32b8a21036e))) (q (w 0x4c2a280090bfa 0x1f743f482ed0fe6 0x2552004c003001e 0x44009854500d6) (w 0xbb43f9800906d6 0x3c3f48003001e 0x4c003040e 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,4686035991960284897305),(1,53),(2,426017),(3,17114497145),(4,213),(5,172884213733461340495813698186902864511020),(6,14362001432),(21,60480119349293),(22,1035897191648772182),(40,4686022491054524407816),(48,116556689252436),(66,1148544363246387241),(87,68723637878825),(100,468421095859625989),(115,2150175605558518093897895155974188),(119,16711663668),(139,1148536114426151056),(157,69521425837985653746442281),(158,122058542588046),(184,6789203543979815764029),(193,548888),(196,97868145918004),(205,12685000756),(206,1315079681447600132),(216,11074052148),(217,1564844),(224,11745419304),(226,140199410892852),(234,1035923583015108649),(245,9798992004),(251,37782953514402599168942084),(261,4649056922773817245740),(281,20771378196851228430582132252265005100),(287,4612235518062315241517),(289,16711622708),(294,846774597487591476),(300,38388006936221645703667778),(326,1466420),(334,12616892456),(344,12415565864),(345,12416393268),(357,12349243444),(372,66526292647977),(374,1892404),(387,37480611392548597437677612),(391,17114013748),(407,876630),(421,139104999932078),(433,11946811527),(438,14429610036),(465,4575283467173465800748),(509,10268876852),(621,12349448244),(644,572025879132758064),(659,8322211925),(763,12751937588),(813,828690920886181896),(838,3252517),(845,136903425425432),(849,1783483730447679532),(851,1819512527466643500),(874,563003285440143392),(942,3837386660635610390535),(1011,14942245541958624911366),(1061,544996034964226096),(1076,140204511707358),(1175,4026867744),(1185,563003286044188704),(1193,26391030841369),(1198,8389607469),(1254,12818284576),(1299,69827377872990),(1356,572010485097603104),(1373,68722496970784),(1385,9372062951427111821353),(1391,382828510462550021),(1399,69827377455136),(1401,22542136057876),(1411,12752142375),(1415,69822142816288),(1427,122408425186410819356295234),(1503,68725986992195),(1545,68727664771117),(1571,17114218662),(1601,16040902799),(1603,2576128491667288936085707345477676),(1621,37782953658532082238308398),(1641,463924093771915289),(1728,53330475089945),(1748,68725584339012),(1751,8523726907),(1819,2535563671855448907461402672087084),(1861,572016533216559145),(1864,53329065615380),(1865,60479649480745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2610774 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x932007c00306d9 0xc14640118006 0x56001819c8027 0x3ba00bc0030361) (w 0xc16540198006 0x76001819a8037 0xc1a00fc003061d 0xc26d40218006)) (q (w 0x9600181c48047 0xbb2013c0030cb5 0xc15940298006 0xc60018242805f) (w 0x7da019c00307f5 0xc00240358006 0xde00182b0800b 0x62201cc0030539))) (q (q (w 0xc2fb403b8006 0x38dc655823e8007 0x32421e8da90802 0x1f3a01ec35701aa) (w 0x1c3f0403f80c2 0x1c39f40418fba 0xf401a40078e76 0x78c0288daf1d16)) (q (w 0x9cc2c0806b0a96 0x321c51340358bc6 0x7201ec6050ada 0xcec18c82c50382) (w 0x1401b803905ee 0x3a2c01583a2803b 0x24bc5878daf1096 0x7429f8273000a)))) (q (q (q (w 0x1f3c01f802b8b02 0xde01480090f92 0x1f1c74880cb0035 0x7401b80310d36) (w 0x5c44e640378012 0x14009802f0006 0x114c0004039806e 0x1cbc00e8037007e)) (q (w 0x9a000c0090072 0x74018806b000a 0x600480010d36 0xc6c229832f0041) (w 0xb1c0da81dd0446 0xcfc587833d0632 0x9cc00280130a92 0x3a4c3f44021803a))) (q (q (w 0x1fcc2c0801d04e6 0x772010c0290042 0xcfc0098223160e 0x9cc2a4833d0632) (w 0x254a013c01d000a 0x9c01bc20b0372 0xc641708003000e 0x24016833f067a)) (q (w 0x114c19780050052 0x9e010801d04e6 0x9540b681410695 0x13a404288691906) (w 0xa4009832b188e 0x8440385ef003a 0x6a010c027100a 0x1cca00dc02f0066))))) (q (q (q (q (w 0xc6465580031532 0x152405785090466 0x114c197818304e6 0x45878aef1576) (w 0x2bca001c01d000a 0x1f8c2a6875d0fce 0x9e00e80290f56 0x2efc36a8b271285)) (q (w 0xc56f8015004e 0x2c3c35186a70d1a 0xcbc0028abb15de 0xe00e800108a6) (w 0x24bc19e82fb006d 0x6c0038abb04e6 0xa40048003005a 0x114c1978005003a))) (q (q (w 0x5f409d40038042 0x134c26680e6800f 0x12ac4a185af1826 0xc6c2f187b90fd2) (w 0x160429f833d063a 0xcbc002801d04e6 0x1fcc010800108a6 0x4ea000c0290006)) (q (w 0x5f41958c4709d2 0xa400982710e3a 0xc0008807003a 0x1fa400d873b1b02) (w 0x4f401d40158006 0x4c0ea8025009e 0x4200dc01d0052 0x4f40b68017027e)))) (q (q (q (w 0x6c1b1825303d6 0x4c6238117001e 0x311c274800709d2 0xa400980150632) (w 0xc0008807003a 0x6401181b28003 0x600080038062 0x2401f8ad30039)) (q (w 0x10401a802a800f 0xcbc3d387d70fba 0xa4004800d0f8a 0xaa000c01d0002) (w 0xfc00e853f04b2 0x1f2c3d187c90f9e 0x2600080290012 0xc6c4ae800b0079))) (q (q (w 0x16042f1833d063a 0x1ee42938273000a 0x2417487f30ff2 0x1600e80290002) (w 0x1cec0148cd30fe5 0xba40028007003e 0x1fa40008009003a 0x74000800905d2)) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h32 h36 h44 h56 h58 h59 h64 h75 h78 h79 h91 h96 h100 h112 h114 h120 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2610774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4160,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1040,(R u56 (R u36 Z2017 36) 56),Z3168⟩,⟨Z285,(R (R Z1233 u96 96) u120 120),(R (R Z2275 u100 100) u112 112),Z3427⟩,⟨Z509,(R u32 Z1513 32),(R Z2511 u50 50),Z3868⟩,⟨(R u78 Z814 78),(R Z1813 u100 100),(R u56 Z2811 56),Z4027⟩⟩,⟨⟨(R u1 Z38 1),(R u21 Z1080 21),(R u57 Z2076 57),(R Z3209 u122 122)⟩,⟨Z370,Z1305,Z2329,Z3519⟩,⟨Z609,(R u91 (R u79 Z1591 79) 91),(R (R Z2619 u59 59) u179 179),Z3917⟩,⟨Z921,(R u101 Z1889 101),(R u56 Z2869 56),Z4049⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1131 21),Z2152,Z3251⟩,⟨(R u65 Z437 65),(R (R u91 (R Z1390 u75 75) 91) u123 123),(R u78 Z2373 78),Z3641⟩,⟨(R u78 Z701 78),Z1659,(R u36 Z2655 36),Z3981⟩,⟨(R u91 Z967 91),(R u37 Z1913 37),(R u121 Z2939 121),Z4101⟩⟩,⟨⟨(R u36 Z156 36),(R u32 Z1187 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨(R u78 Z486 78),(R u21 Z1449 21),(R u79 Z2421 79),Z3755⟩,⟨(R u79 Z766 79),(R u114 Z1758 114),(R u37 (R u21 Z2720 21) 37),Z4005⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1970 37),Z3105,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4167,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1057 21),(R u56 Z2025 56),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z292,(R u57 Z1245 57),(R u37 Z2284 37),Z3488⟩,⟨(R (R Z538 u15 15) u27 27),(R u78 Z1532 78),(R u114 Z2586 114),Z3899⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),(R u56 Z2815 56),Z4032⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1103 85),(R u121 Z2100 121),Z3226⟩,⟨Z400,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3525⟩,⟨(R Z614 u75 75),(R u91 Z1597 91),Z2630,Z3923⟩,⟨(R u114 Z925 114),(R u101 Z1894 101),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1144 21),(R Z2164 u122 122),(R Z3259 u123 123)⟩,⟨(R Z455 u75 75),(R u91 Z1422 91),Z2382,Z3651⟩,⟨(R u78 Z706 78),(R u37 (R u1 Z1678 1) 37),(R u56 Z2665 56),Z3989⟩,⟨(R u91 Z971 91),(R u101 Z1935 101),(R u121 Z2943 121),Z4117⟩⟩,⟨⟨(R u36 Z160 36),(R u32 Z1193 32),(R Z2217 u123 123),Z3326⟩,⟨(R u78 Z492 78),(R u85 Z1475 85),(R u79 Z2427 79),Z3767⟩,⟨(R u79 Z774 79),(R u36 Z1771 36),(R u101 (R u85 Z2746 85) 101),Z4011⟩,⟨Z1020,(R Z1983 u167 167),(R u57 Z3117 57),(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1064 85),(R u56 Z2031 56),Z3192⟩,⟨Z332,(R u121 Z1271 121),(R u101 Z2304 101),Z3495⟩,⟨Z570,Z1544,(R (R u114 Z2592 114) u122 122),Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2849,Z4039⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1108 85),Z2112,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z404,(R Z1337 u122 122),Z2350,Z3602⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1609 32),(R Z2642 u123 123),Z3930⟩,⟨(R u114 Z929 114),(R u101 Z1901 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1166 85),(R Z2169 u122 122),Z3291⟩,⟨Z469,(R u91 Z1429 91),Z2388,Z3666⟩,⟨(R u78 Z719 78),(R u101 (R u65 Z1704 65) 101),(R u114 Z2677 114),Z3995⟩,⟨Z981,(R u101 Z1939 101),Z3095,Z4122⟩⟩,⟨⟨Z173,(R u32 Z1199 32),(R (R Z2222 u75 75) u123 123),Z3359⟩,⟨(R u78 Z498 78),(R u85 Z1490 85),Z2439,Z3811⟩,⟨(R u32 Z794 32),Z1782,(R u56 Z2769 56),Z4015⟩,⟨Z1029,(R u101 Z1988 101),(R u121 Z3137 121),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 (R Z1075 u69 69) 85),Z2064,Z3204⟩,⟨(R u79 Z343 79),Z1288,(R u101 Z2317 101),Z3503⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1553,Z2613,Z3911⟩,⟨Z897,(R u37 Z1875 37),(R Z2855 u120 120),Z4044⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1112 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3241⟩,⟨(R u1 Z414 1),(R u91 Z1369 91),Z2361,Z3613⟩,⟨(R u78 Z651 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2647,Z3935⟩,⟨Z943,(R u37 Z1907 37),(R u57 Z2926 57),Z4097⟩⟩,⟨⟨Z149,(R u85 Z1170 85),Z2188,Z3317⟩,⟨Z479,Z1436,(R Z2404 u15 15),Z3746⟩,⟨(R u79 Z759 79),(R Z1737 u50 50),Z2700,(R Z3999 u112 112)⟩,⟨Z995,(R u37 Z1959 37),(R (R Z3099 u122 122) u123 123),Z4127⟩⟩,⟨⟨Z181,Z1214,Z2265,Z3418⟩,⟨(R u78 Z502 78),(R u32 Z1501 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823⟩,⟨(R (R Z799 u14 14) u15 15),Z1809,(R u114 Z2798 114),Z4021⟩,⟨Z1036,(R u101 Z1998 101),(R u121 Z3150 121),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4161,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1041,(R u56 Z2019 56),Z3178⟩,⟨Z286,(R (R Z1234 u96 96) u120 120),Z2276,Z3428⟩,⟨Z516,(R u32 Z1515 32),(R u121 (R u114 Z2516 114) 121),Z3871⟩,⟨Z830,(R Z1814 u100 100),(R u56 Z2812 56),Z4028⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1081 21),(R u57 Z2080 57),(R Z3210 u122 122)⟩,⟨Z372,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2330,Z3521⟩,⟨Z611,(R u91 Z1592 91),(R (R Z2620 u59 59) u179 179),Z3920⟩,⟨(R u114 Z922 114),(R u101 Z1890 101),(R u56 Z2872 56),Z4081⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1133 21),Z2154,Z3252⟩,⟨(R u65 Z440 65),(R (R u91 (R Z1391 u75 75) 91) u123 123),(R u78 Z2374 78),Z3644⟩,⟨(R u78 Z702 78),(R u37 (R u1 Z1666 1) 37),Z2656,Z3982⟩,⟨Z968,(R u101 Z1932 101),(R u121 Z2940 121),Z4102⟩⟩,⟨⟨(R u36 Z157 36),(R u56 Z1189 56),Z2197,Z3322⟩,⟨Z488,(R u21 Z1452 21),(R u79 Z2424 79),Z3756⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1760 u100 100),(R u101 (R u85 Z2736 85) 101),Z4006⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1971 37),(R u57 Z3106 57),(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 (R Z1059 u5 5) 21),(R u56 (R u36 Z2028 36) 56),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z293 78),(R Z1256 u27 27),(R u37 Z2287 37),Z3489⟩,⟨Z565,Z1533,(R (R u114 Z2588 114) u122 122),Z3900⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1831 36),Z2823,Z4033⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1104 85),(R u121 Z2102 121),Z3231⟩,⟨Z401,Z1325,Z2341,Z3557⟩,⟨(R Z615 u75 75),(R u91 (R u79 Z1598 79) 91),Z2636,Z3926⟩,⟨Z926,(R u101 Z1895 101),(R (R u56 Z2882 56) u184 184),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1156 85),(R Z2166 u122 122),(R Z3260 u123 123)⟩,⟨Z459,(R u91 Z1423 91),Z2383,Z3661⟩,⟨(R u78 Z707 78),(R u101 (R u65 Z1692 65) 101),(R u56 (R u36 Z2666 36) 56),Z3990⟩,⟨Z972,(R u101 Z1936 101),(R u121 Z2944 121),Z4118⟩⟩,⟨⟨(R u36 Z161 36),(R u56 Z1195 56),(R (R Z2219 u75 75) u123 123),Z3327⟩,⟨Z495,(R u85 Z1481 85),(R u79 Z2428 79),Z3769⟩,⟨(R u79 (R Z775 u75 75) 79),(R u36 Z1773 36),Z2753,Z4012⟩,⟨Z1022,(R u101 Z1985 101),(R u57 Z3118 57),(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1065 85),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3193⟩,⟨Z333,(R u121 (R u91 Z1274 91) 121),(R u101 Z2307 101),Z3496⟩,⟨Z576,(R u78 Z1545 78),(R (R u114 Z2593 114) u122 122),Z3907⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2850,Z4040⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1109 85),Z2117,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z405,(R Z1338 u122 122),(R Z2351 u14 14),Z3608⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1614 32),(R Z2644 u123 123),(R Z3931 u112 112)⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4092⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),Z2170,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨Z473,(R u91 Z1430 91),Z2390,Z3668⟩,⟨(R u78 Z720 78),Z1712,Z2682,Z3996⟩,⟨(R u91 Z982 91),(R u101 Z1941 101),Z3096,Z4123⟩⟩,⟨⟨Z175,(R u56 (R u32 Z1200 32) 56),Z2252,Z3412⟩,⟨Z499,(R u85 Z1493 85),Z2444,Z3816⟩,⟨Z795,Z1785,(R Z2778 u50 50),Z4016⟩,⟨Z1031,(R u101 Z1995 101),(R u121 Z3138 121),Z4151⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1076,(R u57 Z2067 57),(R Z3205 u122 122)⟩,⟨(R u79 Z344 79),Z1293,(R u101 Z2320 101),Z3505⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1557 32),(R (R Z2615 u59 59) u179 179),Z3913⟩,⟨(R Z906 u50 50),(R u37 Z1879 37),(R Z2856 u120 120),Z4045⟩⟩,⟨⟨Z87,Z1128,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3245⟩,⟨(R u1 Z420 1),(R u91 Z1372 91),(R u78 Z2362 78),Z3632⟩,⟨(R u78 Z654 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u56 Z2652 56),Z3937⟩,⟨Z946,(R u37 Z1908 37),(R u57 Z2927 57),Z4098⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1171 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3318⟩,⟨(R Z480 u14 14),Z1440,(R Z2406 u15 15),Z3747⟩,⟨(R u79 Z760 79),(R u114 Z1755 114),(R u37 (R u21 Z2710 21) 37),(R Z4000 u112 112)⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1960 37),(R (R Z3100 u122 122) u123 123),Z4128⟩⟩,⟨⟨Z184,Z1220,(R (R Z2270 u100 100) u112 112),Z3420⟩,⟨(R u78 Z503 78),(R u32 Z1504 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u79 (R u78 Z804 78) 79),Z1810,Z2799,Z4023⟩,⟨Z1037,(R u101 Z2000 101),Z3155,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4165,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u36 Z2022 36),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z287 78),Z1235,(R u37 Z2278 37),Z3470⟩,⟨Z521,Z1518,(R u114 Z2580 114),Z3895⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1815 u100 100),(R u56 Z2813 56),Z4029⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1083 21),(R u121 Z2093 121),Z3211⟩,⟨Z385,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3522⟩,⟨(R Z612 u75 75),(R u79 Z1595 79),Z2626,Z3921⟩,⟨Z923,(R u101 Z1891 101),(R u56 Z2875 56),Z4082⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1140 21),Z2156,Z3257⟩,⟨(R u65 Z441 65),(R (R u91 (R Z1392 u75 75) 91) u123 123),(R u78 Z2375 78),Z3645⟩,⟨(R u78 Z703 78),(R u37 (R u1 Z1672 1) 37),(R u36 Z2657 36),Z3983⟩,⟨Z969,(R u101 Z1933 101),(R u121 Z2941 121),Z4114⟩⟩,⟨⟨Z158,(R u32 Z1190 32),Z2198,Z3323⟩,⟨Z489,(R u21 Z1456 21),Z2425,Z3757⟩,⟨(R u79 (R Z772 u75 75) 79),Z1765,(R u101 (R u85 Z2742 85) 101),Z4007⟩,⟨Z1016,(R u37 Z1972 37),(R u57 Z3111 57),(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1060 85),(R u36 Z2029 36),Z3186⟩,⟨(R Z296 u69 69),(R u121 (R u91 Z1265 91) 121),(R u37 Z2290 37),Z3491⟩,⟨Z566,(R u78 Z1536 78),(R (R u114 Z2589 114) u122 122),Z3901⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2824,Z4036⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1106 85),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z402,Z1328,Z2343,Z3559⟩,⟨(R Z616 u75 75),(R u79 Z1599 79),Z2639,Z3927⟩,⟨(R u114 Z927 114),(R u101 Z1896 101),(R (R (R u56 Z2883 56) u64 64) u184 184),(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1157 85),(R Z2167 u122 122),(R Z3262 u123 123)⟩,⟨Z462,(R u91 Z1424 91),Z2385,Z3663⟩,⟨(R u78 Z709 78),(R u101 (R u65 Z1698 65) 101),(R u36 Z2667 36),Z3991⟩,⟨(R u91 Z979 91),(R u101 Z1937 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4119⟩⟩,⟨⟨Z162,(R u32 Z1196 32),(R (R Z2220 u75 75) u123 123),Z3328⟩,⟨(R u78 Z496 78),(R u85 Z1482 85),(R Z2429 u112 112),Z3773⟩,⟨(R u79 (R Z776 u75 75) 79),(R u36 Z1774 36),(R u56 Z2767 56),Z4013⟩,⟨Z1025,(R u101 Z1986 101),Z3129,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1066 85),(R (R (R Z2062 u100 100) u112 112) u120 120),Z3198⟩,⟨(R u79 Z334 79),(R u121 (R u91 Z1277 91) 121),(R u101 Z2311 101),Z3500⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1546 78),Z2594,Z3908⟩,⟨Z883,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2851,(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1110 85),Z2135,Z3239⟩,⟨Z406,(R Z1339 u122 122),(R Z2353 u14 14),Z3610⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 Z1620 32),(R Z2645 u123 123),Z3933⟩,⟨Z936,Z1905,(R u57 Z2924 57),Z4093⟩⟩,⟨⟨(R Z139 u75 75),(R u85 Z1168 85),Z2181,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨Z474,Z1434,Z2394,Z3670⟩,⟨(R u78 Z721 78),(R u36 Z1723 36),(R u114 Z2688 114),Z3997⟩,⟨Z985,Z1957,Z3097,(R Z4124 u112 112)⟩⟩,⟨⟨Z178,(R u56 Z1201 56),Z2253,Z3415⟩,⟨Z500,Z1496,Z2450,Z3817⟩,⟨(R u32 Z796 32),Z1791,(R u114 Z2796 114),Z4017⟩,⟨Z1033,(R u101 Z1996 101),(R u121 Z3143 121),Z4152⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1077 21),(R u57 Z2070 57),(R Z3206 u122 122)⟩,⟨(R u79 Z346 79),Z1294,(R u101 Z2322 101),Z3506⟩,⟨Z606,(R u32 Z1562 32),(R (R Z2616 u59 59) u179 179),Z3915⟩,⟨(R Z908 u50 50),(R u37 Z1885 37),(R u56 Z2862 56),Z4047⟩⟩,⟨⟨Z88,Z1129,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3246⟩,⟨(R u1 Z421 1),(R u91 Z1378 91),(R u78 Z2365 78),Z3635⟩,⟨(R u78 Z698 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u56 (R u36 Z2653 36) 56),Z3938⟩,⟨(R Z957 u27 27),(R u37 Z1910 37),(R u57 Z2928 57),Z4099⟩⟩,⟨⟨(R u36 Z151 36),Z1180,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3319⟩,⟨(R Z481 u14 14),(R Z1446 u96 96),(R Z2408 u15 15),Z3749⟩,⟨(R u79 Z764 79),Z1756,(R u37 (R u21 Z2716 21) 37),Z4003⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1961 37),(R (R Z3101 u122 122) u123 123),Z4130⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1230 u96 96) u120 120),(R (R Z2271 u100 100) u112 112),Z3424⟩,⟨(R u78 Z504 78),Z1507,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u79 (R u78 Z805 78) 79),Z1811,(R Z2803 u120 120),Z4024⟩,⟨Z1038,Z2011,Z3158,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4166,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u56 (R u36 Z2023 36) 56),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z288 78),(R u57 Z1242 57),(R u37 Z2281 37),Z3475⟩,⟨(R (R Z533 u15 15) u27 27),(R Z1525 u14 14),(R u114 Z2583 114),Z3898⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1819 36),(R u56 Z2814 56),Z4031⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1085 21),(R u121 Z2096 121),Z3225⟩,⟨Z389,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2335,Z3524⟩,⟨(R Z613 u75 75),(R u91 (R u79 Z1596 79) 91),Z2627,Z3922⟩,⟨(R u114 Z924 114),(R u101 Z1892 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4083⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1142 21),Z2158,(R Z3258 u123 123)⟩,⟨(R u65 Z450 65),(R (R u91 (R Z1393 u75 75) 91) u123 123),(R Z2376 u112 112),Z3649⟩,⟨(R u78 Z704 78),(R u37 (R u1 Z1677 1) 37),(R u56 (R u36 Z2664 36) 56),Z3984⟩,⟨(R u91 Z970 91),(R u101 Z1934 101),(R u121 Z2942 121),(R Z4115 u112 112)⟩⟩,⟨⟨(R u36 Z159 36),(R u56 (R u32 Z1191 32) 56),Z2201,Z3325⟩,⟨(R u78 Z491 78),(R u21 Z1458 21),(R u79 Z2426 79),Z3765⟩,⟨(R u79 (R Z773 u75 75) 79),(R u36 Z1770 36),(R u101 (R u85 Z2745 85) 101),Z4008⟩,⟨Z1017,(R u37 Z1974 37),(R u57 Z3112 57),(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1062 85),(R u56 (R u36 Z2030 36) 56),Z3187⟩,⟨(R u79 Z331 79),(R u121 Z1268 121),(R Z2299 u173 173),Z3493⟩,⟨Z567,(R u78 Z1543 78),(R (R u114 Z2591 114) u122 122),Z3904⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2832,Z4037⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1107 85),(R u121 Z2109 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z403,(R Z1336 u122 122),Z2346,Z3560⟩,⟨Z617,(R u32 Z1608 32),(R Z2641 u123 123),Z3929⟩,⟨(R u114 Z928 114),(R u101 Z1898 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4089⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1159 85),(R Z2168 u122 122),(R Z3263 u123 123)⟩,⟨Z463,(R u91 Z1428 91),Z2387,Z3665⟩,⟨(R u78 Z718 78),(R u101 (R u65 Z1703 65) 101),(R u114 Z2675 114),Z3992⟩,⟨(R u91 Z980 91),(R u101 Z1938 101),Z3052,Z4121⟩⟩,⟨⟨Z172,(R u56 (R u32 Z1197 32) 56),(R (R Z2221 u75 75) u123 123),Z3352⟩,⟨(R u78 Z497 78),(R u85 Z1488 85),Z2437,Z3774⟩,⟨Z777,(R u36 Z1775 36),(R u56 Z2768 56),Z4014⟩,⟨Z1026,(R u101 Z1987 101),(R u121 Z3132 121),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1068 85),(R (R (R Z2063 u100 100) u112 112) u120 120),Z3199⟩,⟨(R u79 Z335 79),(R u121 Z1280 121),(R u101 Z2316 101),Z3501⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1548 u96 96),Z2607,(R Z3909 u112 112)⟩,⟨Z894,(R u37 Z1873 37),Z2852,Z4043⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1111 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3240⟩,⟨(R u1 Z408 1),(R Z1340 u122 122),(R Z2354 u14 14),Z3612⟩,⟨(R u78 Z650 78),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R Z2646 u123 123),Z3934⟩,⟨Z942,(R u37 Z1906 37),(R u57 Z2925 57),Z4094⟩⟩,⟨⟨Z141,(R u85 Z1169 85),Z2183,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨Z475,Z1435,Z2399,Z3742⟩,⟨(R u78 Z723 78),(R u36 Z1727 36),(R (R Z2698 u100 100) u120 120),Z3998⟩,⟨Z989,Z1958,Z3098,Z4126⟩⟩,⟨⟨Z179,(R u56 (R u32 Z1202 32) 56),Z2259,Z3417⟩,⟨Z501,Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u32 Z797 32),Z1808,(R u114 Z2797 114),Z4020⟩,⟨Z1034,(R u101 Z1997 101),(R u121 Z3144 121),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1078 21),(R u57 Z2074 57),(R Z3207 u122 122)⟩,⟨(R Z349 u69 69),Z1296,Z2325,Z3517⟩,⟨Z607,(R (R Z1579 u15 15) u27 27),(R (R Z2618 u59 59) u179 179),Z3916⟩,⟨Z920,(R u37 (R Z1888 u5 5) 37),(R u56 Z2863 56),Z4048⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1130 21),Z2145,Z3247⟩,⟨(R u1 Z423 1),(R (R u91 Z1389 91) u123 123),Z2372,Z3639⟩,⟨(R u78 Z700 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u56 Z2654 56),Z3939⟩,⟨(R Z962 u27 27),(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4100⟩⟩,⟨⟨Z155,Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3320⟩,⟨(R Z484 u14 14),Z1447,Z2420,Z3752⟩,⟨(R u79 Z765 79),(R u114 Z1757 114),(R u37 (R u21 Z2719 21) 37),Z4004⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1969 37),(R (R Z3102 u122 122) u123 123),Z4131⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1232 u96 96) u120 120),(R (R Z2274 u100 100) u112 112),Z3425⟩,⟨Z505,(R u32 Z1511 32),Z2488,Z3866⟩,⟨(R u79 Z808 79),(R Z1812 u100 100),Z2806,(R Z4025 u112 112)⟩,⟨Z1039,(R u36 Z2016 36),Z3167,Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

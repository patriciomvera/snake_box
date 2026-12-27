import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (node (lf 1161947396767268868) (lf 14362632278) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 7315234829) (lf 123709085556881) (lf 8389615707)) (node (node (lf 112711552966797) (lf 138552827412566) (lf 112711552966797) (lf 112711552966797)) (lf 846777897163571364) (lf 1135030266232520860) (lf 3514795)) (node (lf 86322065875085) (lf 103915996946589) (lf 1603340847750348836) (lf 3473729)) (node (lf 56628540153895) (lf 5436399685) (lf 13503516619794991923246) (lf 3482023))) (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 7449468967) (lf 22817685572) (lf 208915598770236)) (node (node (lf 1204243) (lf 15772467302) (lf 1204243) (lf 1204243)) (lf 105015777091735) (lf 140202833862875) (lf 3490077)) (node (lf 999903581619568790) (lf 69823216672815) (lf 131407143526599) (lf 3342667)) (node (lf 6715398561535624495238) (lf 1695939) (lf 16040960177) (lf 3416479))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 3288670225) (lf 999917878962176198) (lf 14093884496544365527102)) (node (lf 3691175943) (lf 136351858458792) (lf 193520556818512) (lf 3522857)) (node (lf 1466531) (lf 21475328048) (lf 15638241449) (lf 3211615)) (node (lf 97318121824393) (lf 15906480325) (lf 1153051262549885104) (lf 123154966773776))) (node (node (node (lf 2751602697) (lf 139650191573046) (lf 2751602697) (lf 2751602697)) (lf 12282405043) (lf 16846135515) (lf 141304224751841)) (node (lf 18790662152) (lf 1548349) (lf 123709622460577) (lf 3424565)) (node (lf 99517145063557) (lf 125357547602052) (lf 13429720636300764741676) (lf 3506533)) (node (lf 1532077) (lf 14027448463) (lf 3080313) (lf 125354795368476)))) (node (node (node (node (lf 1597573) (lf 15302156388) (lf 1597573) (lf 1597573)) (lf 12684992677) (lf 1728595) (lf 17114833147)) (node (node (lf 13892722831) (lf 15033262176) (lf 13892722831) (lf 13892722831)) (lf 846777897163456660) (lf 1826911) (lf 3244301)) (node (lf 6936696433977169445004) (lf 851282596235411612) (lf 1062975421309026468) (lf 3227975)) (node (lf 88858040197222780681601030) (lf 180325276237892) (lf 16040911023) (lf 3252619))) (node (node (node (lf 11074117765) (lf 123156577386536) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 52232641470535) (lf 1153060609606910172)) (node (node (lf 10403094675) (lf 16643981419) (lf 10403094675) (lf 10403094675)) (lf 855785096552530086) (lf 15101321431) (lf 3309861)) (node (lf 10805813393) (lf 17114325179) (lf 1071984270166999238) (lf 3375445)) (node (lf 1384489) (lf 1053962173398220994) (lf 17248936113) (lf 3359103))) (node (node (node (lf 11208417415) (lf 136351522422836) (lf 11208417415) (lf 11208417415)) (lf 97318390276241) (lf 999917328870719638) (lf 1153061709118554334)) (node (lf 47832446984199) (lf 8254890043) (lf 193520556818512) (lf 3260715)) (node (lf 55528357437477) (lf 1859779) (lf 1925227) (lf 3342687)) (node (lf 101716168319113) (lf 15906480269) (lf 811091) (lf 15771762704))) (node (node (node (lf 92918464454791) (lf 15436636262) (lf 92918464454791) (lf 92918464454791)) (lf 12282388627) (lf 14698569883) (lf 3162371)) (node (lf 10537361555) (lf 4094074925) (lf 9445746397716005191840) (lf 3359031)) (node (lf 125906229502117) (lf 6912925767) (lf 15906676909) (lf 3424615)) (node (lf 1532067) (lf 16040845519) (lf 3080313) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 1335403) (lf 1335443) (lf 1335443)) (lf 15906218125) (lf 6107619411) (lf 17114816699)) (node (node (lf 44533509398541) (lf 139653010145376) (lf 44533509398541) (lf 44533509398541)) (lf 34638307581975) (lf 69825498701911) (lf 3424537)) (node (lf 8117414155484147122316) (lf 1135011022027194524) (lf 61029808136231) (lf 3457353)) (node (lf 127005338443943) (lf 180325276221448) (lf 140203773452495) (lf 3449251))) (node (node (node (lf 13221798021) (lf 15771959336) (lf 13221798021) (lf 13221798021)) (lf 11745419407) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 14161240211) (lf 17046683755) (lf 14161240211) (lf 14161240211)) (lf 855784546461073558) (lf 140202699612375) (lf 3227943)) (node (lf 123156108116112) (lf 17114325167) (lf 1071983720075411622) (lf 3490133)) (node (lf 1333091880732508196) (lf 5436448781) (lf 17248886993) (lf 3506559))) (node (node (node (lf 1122313) (lf 117659958689846) (lf 1122313) (lf 1122313)) (lf 797232803100295312) (lf 16644833497) (lf 1148555359906676926)) (node (lf 118209782145171) (lf 12819341499) (lf 123710025179297) (lf 3178801)) (node (lf 55528894341157) (lf 5167947781) (lf 1007723) (lf 3473761)) (node (lf 8560081976655523119240) (lf 6376005711) (lf 2056419) (lf 10469269532))) (node (node (node (lf 1155085) (lf 16913031292) (lf 1155085) (lf 1155085)) (lf 1387141674136125476) (lf 123709890977949) (lf 3252619)) (node (lf 14698111123) (lf 8389107757) (lf 1859683) (lf 3506487)) (node (lf 8412526040113757855906) (lf 56630687883271) (lf 139104127590605) (lf 3178861)) (node (lf 3288703013) (lf 6510223439) (lf 136904835801273) (lf 11275624488)))) (node (node (node (node (lf 872488965) (lf 16912449571) (lf 872488965) (lf 872488965)) (lf 4228259887) (lf 14698569875) (lf 208915598884972)) (node (node (lf 7674638247921714299016) (lf 136354743648356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396149973036613654) (lf 12913153249393756520526) (lf 3244315)) (node (lf 12819112087) (lf 4228309039) (lf 1612349146650951718) (lf 3195211)) (node (lf 100617059360903) (lf 1695949) (lf 9372022478413690945710) (lf 3187075))) (node (node (node (lf 4764803079) (lf 100067638165556) (lf 4764803079) (lf 4764803079)) (lf 1450033) (lf 122610110881991) (lf 1720444884832075870)) (node (node (lf 85771907383428) (lf 139654889193596) (lf 85771907383428) (lf 85771907383428)) (lf 136901614280873) (lf 14967038159) (lf 3408169)) (node (lf 417827) (lf 175926021685296) (lf 16712016103) (lf 3424599)) (node (lf 97318121824421) (lf 14027432133) (lf 1153052362330144944) (lf 98965710602256))) (node (node (node (lf 1140924421) (lf 12214689846) (lf 1140924421) (lf 1140924421)) (lf 3557187603) (lf 6107586587) (lf 17249067257)) (node (lf 118209782145159) (lf 16845889723) (lf 123709890961569) (lf 3326257)) (node (lf 88255274414894044026257412) (lf 6778626117) (lf 2056427) (lf 3375461)) (node (lf 483375) (lf 7449862223) (lf 1859763) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 101716973740197) (lf 139103322218653) (lf 3350935)) (node (lf 156134677913612) (lf 95509714816837451367415836) (lf 1876069) (lf 3350935)) (node (lf 1368103) (lf 127007486173319) (lf 9298226494919463764140) (lf 3211631)) (node (lf 4094009381) (lf 12396644407632502292496) (lf 136904768684216) (lf 12215148598))))) (node (node (node (node (node (lf 1106053) (lf 15033172003) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 14027432081) (lf 8389615675)) (node (node (lf 918828892453707908) (lf 139652339056726) (lf 918828892453707908) (lf 918828892453707908)) (lf 846777897163571348) (lf 9298167940976811278492) (lf 3547567)) (node (lf 103914386186389) (lf 139100905971885) (lf 1062977070778040516) (lf 3506497)) (node (lf 56627600613383) (lf 4765294601) (lf 13503584176538449985582) (lf 3359091))) (node (node (node (lf 10000343173) (lf 100066832859176) (lf 10000343173) (lf 10000343173)) (lf 4228243471) (lf 22817685572) (lf 139105067049149)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 101717107859607) (lf 15101321435) (lf 3522845)) (node (lf 999903581619568782) (lf 11732696719070832541742) (lf 131407143526567) (lf 3391821)) (node (lf 8486322024707362447522) (lf 1794255) (lf 16040927441) (lf 3441021))) (node (node (node (lf 13355786375) (lf 126455917625396) (lf 13355786375) (lf 13355786375)) (lf 11215841098488869093392) (lf 999917878962176150) (lf 141304358985967)) (node (lf 5838659591) (lf 1531963) (lf 193520556818512) (lf 3162411)) (node (lf 1859747) (lf 1614019) (lf 136904835899561) (lf 3277151)) (node (lf 128104984289447) (lf 13758931085) (lf 1007715) (lf 125353990062096))) (node (node (node (lf 139273) (lf 14362894422) (lf 139273) (lf 139273)) (lf 12550840499) (lf 14832853147) (lf 17249050849)) (node (lf 18790662152) (lf 4094124085) (lf 141302345375905) (lf 3473717)) (node (lf 125906229469349) (lf 1630279) (lf 13429788191944845393964) (lf 3539301)) (node (lf 1925293) (lf 14966972615) (lf 3080313) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 15435874339) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 712787) (lf 16980599003)) (node (node (lf 11745222791) (lf 15772418144) (lf 11745222791) (lf 11745222791)) (lf 1499191) (lf 53332690034775) (lf 3277079)) (node (lf 8117288054694580748428) (lf 1135011022429913260) (lf 1062977070777794724) (lf 3375433)) (node (lf 88859811084653856798556166) (lf 1477224662940811272) (lf 17114718415) (lf 3375481))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 52232641372183) (lf 1153060609606910140)) (node (node (lf 14161191059) (lf 16644923512) (lf 14161191059) (lf 14161191059)) (lf 855785096552530070) (lf 140202833862863) (lf 3326245)) (node (lf 15100813469) (lf 12819292335) (lf 1071984270166999206) (lf 3391829)) (node (lf 22542605918217) (lf 1679437) (lf 15906709713) (lf 3383707))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 11879686313) (lf 136904298930391) (lf 1153061709118554302)) (node (lf 10256777044238822162438) (lf 4228341811) (lf 23623114832) (lf 3309867)) (node (lf 29139809902597) (lf 1613893) (lf 893035) (lf 3375457)) (node (lf 128105521225897) (lf 8707854109071898083468) (lf 811059) (lf 136349106503696))) (node (node (node (lf 92918464454789) (lf 1597547) (lf 92918464454789) (lf 92918464454789)) (lf 12550824083) (lf 16846119067) (lf 3187075)) (node (lf 12550643867) (lf 4094074909) (lf 9445746397716005126304) (lf 3408183)) (node (lf 125905692565637) (lf 5839052807) (lf 16980484301) (lf 3457383)) (node (lf 1925307) (lf 16040714383) (lf 141303956185305) (lf 138548935098396)))) (node (node (node (node (lf 1597587) (lf 1925283) (lf 1597587) (lf 1597587)) (lf 8707709976289488437388) (lf 5839151123) (lf 16846119099)) (node (node (lf 114908697059465) (lf 126459138850916) (lf 114908697059465) (lf 114908697059465)) (lf 1396149973036711974) (lf 69825498701903) (lf 3473689)) (node (lf 8117414157133615890572) (lf 1564735) (lf 1612349146651181126) (lf 3490121)) (node (lf 100616656707719) (lf 647245) (lf 140203773452463) (lf 3473785))) (node (node (node (lf 1105927) (lf 136350717116456) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 7748434236364146507923) (lf 17047576702) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101717107974313) (lf 14967070935) (lf 3309863)) (node (lf 1335331) (lf 1144019321196298414) (lf 15638257893) (lf 3539285)) (node (lf 1333088032240467976) (lf 7315497029) (lf 17248886961) (lf 3539327))) (node (node (node (lf 2751537159) (lf 123157516910646) (lf 2751537159) (lf 2751537159)) (lf 1466419) (lf 1794139) (lf 141304359002361)) (node (lf 12282159239) (lf 12685107355) (lf 141302345490641) (lf 3211569)) (node (lf 55528894275589) (lf 827461) (lf 1941739) (lf 3490145)) (node (lf 8560118005452542083208) (lf 7449747535) (lf 2056403) (lf 10940022812))) (node (node (node (lf 9887797121270329483268) (lf 17047249022) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 169328817643570) (lf 139103053766813) (lf 3260675)) (node (lf 14698373275) (lf 8389107741) (lf 6913040483) (lf 3522871)) (node (lf 8412490009117514285188) (lf 12027736550504854511622) (lf 139104127590573) (lf 3244397)) (node (lf 4094042157) (lf 6510223437) (lf 140754200363224) (lf 12080021539)))) (node (node (node (node (lf 2483101701) (lf 16912769148) (lf 2483101701) (lf 2483101701)) (lf 7449485359) (lf 981902380672499858) (lf 1711436586065690684)) (node (node (lf 7674638256168252850316) (lf 138553766936676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11437260579116744491030) (lf 12913288357932669026382) (lf 3277083)) (node (lf 12819062935) (lf 8523341879) (lf 13208364209366475784230) (lf 3244363)) (node (lf 127005875364007) (lf 1679555) (lf 16040960233) (lf 3219847))) (node (node (node (lf 2617434119) (lf 13087703092) (lf 2617434119) (lf 2617434119)) (lf 3288719401) (lf 119311441649815) (lf 1720444884832075838)) (node (lf 1237015) (lf 101717040857256) (lf 17114587351) (lf 3424553)) (node (lf 811043) (lf 21475344444) (lf 15638257833) (lf 3473751)) (node (lf 101716168335525) (lf 14832771277) (lf 1071986469257216176) (lf 100065222246416))) (node (node (node (lf 2751537157) (lf 15772074038) (lf 2751537157) (lf 2751537157)) (lf 3959873587) (lf 8255135771) (lf 141304358969569)) (node (lf 18790662152) (lf 12550824091) (lf 141302345474257) (lf 3227955)) (node (lf 99517413531813) (lf 6778560517) (lf 1941613) (lf 3391845)) (node (lf 10994736881380318609442) (lf 14027448519) (lf 1728691) (lf 13087506460))) (node (node (node (lf 112710479126669) (lf 14362173526) (lf 112710479126669) (lf 112710479126669)) (lf 103916265447589) (lf 139103053652125) (lf 3416479)) (node (lf 88521223397525) (lf 103916399665309) (lf 1603340847750594628) (lf 3375425)) (node (lf 30239724216359) (lf 127008023044231) (lf 1957999) (lf 3285391)) (node (lf 3020201997) (lf 15101206735) (lf 1153058409375531192) (lf 1597475))))) (node (node (node (node (node (lf 1204357) (lf 15033720928) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 15101206673) (lf 8523833435)) (node (node (lf 9731956871) (lf 125359358771296) (lf 9731956871) (lf 9731956871)) (lf 828761849185206420) (lf 1135028616763637916) (lf 3383707)) (node (lf 88521223348365) (lf 139100905971869) (lf 1062977070778040484) (lf 3522881)) (node (lf 56628540203047) (lf 5436399625) (lf 17114718439) (lf 3391859))) (node (node (node (lf 11074084997) (lf 13087604776) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 2785348) (lf 141304224522429)) (node (node (lf 5570224147) (lf 138553901154406) (lf 5570224147) (lf 5570224147)) (lf 105015642841255) (lf 123710025162959) (lf 3178789)) (node (lf 999903581619536014) (lf 12819325111) (lf 127008828350631) (lf 3178833)) (node (lf 8486285992611741450374) (lf 1925327) (lf 16040927409) (lf 3506557))) (node (node (node (lf 11208351879) (lf 12080472116) (lf 11208351879) (lf 11208351879)) (lf 11879702697) (lf 972895731106496662) (lf 141304358887615)) (node (lf 5838921751) (lf 4228358203) (lf 23623114846) (lf 3195179)) (node (lf 1351717) (lf 1630403) (lf 16712016041) (lf 3293535)) (node (lf 101716168335497) (lf 15906611405) (lf 1007699) (lf 126453501706256))) (node (node (node (lf 2751602697) (lf 15033983072) (lf 2751602697) (lf 2751602697)) (lf 12148170899) (lf 14967070931) (lf 17249018081)) (node (lf 2293768) (lf 4094124061) (lf 9445746397716005191888) (lf 3506485)) (node (lf 125905424130181) (lf 5839118407) (lf 16980484325) (lf 3359079)) (node (lf 1532079) (lf 16040714439) (lf 3080313) (lf 10469859356)))) (node (node (node (node (lf 1335431) (lf 15436374118) (lf 1335431) (lf 1335431)) (lf 15906218149) (lf 745555) (lf 16980598971)) (node (node (lf 927837190414786694) (lf 136354475212896) (lf 927837190414786694) (lf 927837190414786694)) (lf 34638307680295) (lf 69825498701915) (lf 3375385)) (node (lf 8117414157133615939732) (lf 1135011022429913244) (lf 1892455) (lf 3408201)) (node (lf 100617059377319) (lf 180324605132808) (lf 17114718383) (lf 3408249))) (node (node (node (lf 11074183301) (lf 126455112319016) (lf 11074183301) (lf 11074183301)) (lf 16040468655) (lf 1540282755446358086) (lf 1153060609606779068)) (node (node (lf 14161207443) (lf 16912449643) (lf 14161207443) (lf 14161207443)) (lf 828762948696850582) (lf 15101321423) (lf 3162407)) (node (lf 15100813457) (lf 140200551833775) (lf 1044962122311188646) (lf 3424597)) (node (lf 26940786663433) (lf 5436448837) (lf 17248919761) (lf 3408255))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 11879686289) (lf 15034163414) (lf 1153061709118423230)) (node (lf 12282159251) (lf 4228341787) (lf 123710025212121) (lf 3326251)) (node (lf 55528894308389) (lf 630853) (lf 909419) (lf 3408225)) (node (lf 6789194545579406164104) (lf 1695823) (lf 679987) (lf 138548129792016))) (node (node (node (lf 79174032212100) (lf 1925315) (lf 79174032212100) (lf 79174032212100)) (lf 6863008549520194945170) (lf 9224371956933029675162) (lf 3195139)) (node (lf 14698127515) (lf 8389107765) (lf 9445746397715736690848) (lf 3424567)) (node (lf 125906229436549) (lf 6912794631) (lf 16980484269) (lf 3506535)) (node (lf 1053944579064430754) (lf 8781650092566125265038) (lf 141303956185273) (lf 139648446742556)))) (node (node (node (node (lf 873787397950718084) (lf 16643981347) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 14698602707) (lf 9372081034554964132026)) (node (node (lf 114909770817679) (lf 15301697636) (lf 114909770817679) (lf 114909770817679)) (lf 1396149973036711958) (lf 69825364451415) (lf 3490073)) (node (lf 10805797015) (lf 4228341815) (lf 1612349146651181094) (lf 3539273)) (node (lf 127005875314855) (lf 745549) (lf 131407143362735) (lf 3506553))) (node (node (node (lf 1543577607) (lf 138549740404776) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 119311441748167) (lf 69827243663423)) (node (node (lf 99516339626131) (lf 138555109113976) (lf 99516339626131) (lf 99516339626131)) (lf 136901614297269) (lf 17114587355) (lf 3326247)) (node (lf 303139) (lf 4228358193) (lf 136904835916005) (lf 3359063)) (node (lf 1333091880732508168) (lf 7315496973) (lf 17248690353) (lf 10939924496))) (node (node (node (lf 73735) (lf 125356540198966) (lf 73735) (lf 73735)) (lf 3691421747) (lf 6376087635) (lf 17249067261)) (node (lf 14429642887) (lf 16845873339) (lf 123709890961617) (lf 3244337)) (node (lf 88253503491431971867082756) (lf 565253) (lf 1958123) (lf 3514795)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 2056371) (lf 92369446043676))) (node (node (node (lf 86321394720901) (lf 123159664394326) (lf 86321394720901) (lf 86321394720901)) (lf 169328347856932) (lf 139103322218701) (lf 3293443)) (node (lf 1286173) (lf 33538661785629) (lf 15504023779) (lf 3277117)) (node (lf 8412526037914533249156) (lf 127008023109831) (lf 130307497500845) (lf 3309933)) (node (lf 3288702989) (lf 53331750395921) (lf 140754200363192) (lf 12080930868)))) (node (node (node (node (lf 4630585349) (lf 17046683683) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 22817685572) (lf 208915598884924)) (node (node (lf 7674638256168252850312) (lf 139653278580836) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101717107957927) (lf 12913288357382577635406) (lf 3391773)) (node (lf 12819062927) (lf 8523341871) (lf 131407277777095) (lf 3260747)) (node (lf 127005338427527) (lf 1794253) (lf 17248936173) (lf 3375485))) (node (node (node (lf 4764917767) (lf 117659824472116) (lf 4764917767) (lf 4764917767)) (lf 3288703017) (lf 118211661586583) (lf 1720444884831944766)) (node (lf 3691175955) (lf 136351858475188) (lf 17114587343) (lf 3457321)) (node (lf 1351843) (lf 175926021685296) (lf 136904835915945) (lf 3490135)) (node (lf 128104447402149) (lf 15906513101) (lf 1153052362329948336) (lf 13087408144))) (node (node (node (lf 73733) (lf 136351656640566) (lf 73733) (lf 73733)) (lf 3691405331) (lf 14967087323) (lf 17249067233)) (node (lf 18790662152) (lf 16845856923) (lf 123709890896033) (lf 3375413)) (node (lf 95119098552453) (lf 125907840311429) (lf 68726792429645) (lf 3424613)) (node (lf 1433773) (lf 14966989007) (lf 137454121795762) (lf 117658213859356))) (node (node (node (lf 112711552868493) (lf 15772336214) (lf 112711552868493) (lf 112711552868493)) (lf 101716973625493) (lf 1135030266232520908) (lf 3449251)) (node (lf 103914654638235) (lf 139100906021045) (lf 1603340847750594596) (lf 3408193)) (node (lf 56628003282983) (lf 963883583311200390) (lf 69826438291535) (lf 3309935)) (node (lf 7315234853) (lf 14027448465) (lf 2056315) (lf 1597603))))) (node (node (node (node (node (lf 1335429) (lf 15301640227) (lf 1335429) (lf 1335429)) (lf 15906250925) (lf 1008921229322190992) (lf 8523833403)) (node (node (lf 11745239183) (lf 126458870415456) (lf 11745239183) (lf 11745239183)) (lf 846776247694688404) (lf 1135030266232406172) (lf 3178765)) (node (lf 103914654638229) (lf 139100905906333) (lf 1044961022799544484) (lf 3547567)) (node (lf 56628540137479) (lf 5436383241) (lf 16040911055) (lf 3506547))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 91277957943850287122137102) (lf 1761367) (lf 139104127525053)) (node (node (lf 10134659219) (lf 139653412798566) (lf 10134659219) (lf 10134659219)) (lf 105015642742935) (lf 140202833862871) (lf 3227941)) (node (lf 999903581216882830) (lf 140200551866551) (lf 131407143297191) (lf 3342673)) (node (lf 8486322024707295297670) (lf 1794243) (lf 17248936145) (lf 3539325))) (node (node (node (lf 13355835527) (lf 15772057652) (lf 13355835527) (lf 13355835527)) (lf 11879702673) (lf 999917878962077846) (lf 141304358756543)) (node (lf 47832446984211) (lf 4094124083) (lf 193520556818512) (lf 3244331)) (node (lf 29140078370853) (lf 1728707) (lf 1117020816129425576) (lf 3318163)) (node (lf 101716705222821) (lf 14832738445) (lf 1007667) (lf 9664552976))) (node (node (node (lf 335881) (lf 15302418532) (lf 335881) (lf 335881)) (lf 12550856883) (lf 16846151899) (lf 1157564759124410592)) (node (lf 1270064576834265106) (lf 8389107771) (lf 8302034753247350751392) (lf 3522869)) (node (lf 99517413499013) (lf 6912860231) (lf 15906676941) (lf 3408231)) (node (lf 1925295) (lf 13893165199) (lf 3080313) (lf 15771861020)))) (node (node (node (node (lf 1597575) (lf 1925155) (lf 1597575) (lf 1597575)) (lf 15906349229) (lf 679955) (lf 17114816731)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 30239992635415) (lf 53332690001999) (lf 3408153)) (node (lf 8117414157133615939724) (lf 1135011022429847708) (lf 61029808365607) (lf 3424585)) (node (lf 96218610196615) (lf 180325276237832) (lf 16040714415) (lf 3424633))) (node (node (node (lf 13221666949) (lf 11275165736) (lf 13221666949) (lf 13221666949)) (lf 12819226791) (lf 1540282755446358038) (lf 1139548160517701820)) (node (node (lf 12013756563) (lf 16913358972) (lf 12013756563) (lf 12013756563)) (lf 855785096552431766) (lf 17114603743) (lf 3211559)) (node (lf 123705863938193) (lf 17114325175) (lf 1071984270166769830) (lf 3473749)) (node (lf 10920688686960707141640) (lf 7315529805) (lf 17248919729) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 13087719478) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653521) (lf 16644776150) (lf 1153061708313116862)) (node (lf 14429642899) (lf 8254873627) (lf 141302345490649) (lf 3457327)) (node (lf 55528088969221) (lf 6778626117) (lf 876643) (lf 3440993)) (node (lf 8560118009301034123428) (lf 5436465223) (lf 1666398938913718322) (lf 139647641436176))) (node (node (node (lf 92368171745412) (lf 16644595832) (lf 92368171745412) (lf 92368171745412)) (lf 1482805) (lf 139103322218715) (lf 3227907)) (node (lf 12550627475) (lf 4094009373) (lf 9445746396616225063072) (lf 3473719)) (node (lf 6641602578041397330052) (lf 56630687948871) (lf 15906480301) (lf 3539303)) (node (lf 1417261) (lf 1712209) (lf 141303956054201) (lf 11274616867)))) (node (node (node (node (lf 1089541) (lf 16644333688) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 14430134419) (lf 2072701)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146124410372118) (lf 69825364418639) (lf 3522841)) (node (lf 10805764239) (lf 8523341883) (lf 1612345298024710182) (lf 3162443)) (node (lf 127004935774343) (lf 1486246157188972620) (lf 140203773255855) (lf 3539321))) (node (node (node (lf 2617319431) (lf 139649252048936) (lf 2617319431) (lf 2617319431)) (lf 8781505959783715618958) (lf 119311441748119) (lf 69826438225983)) (node (node (lf 99516339626117) (lf 139654620758136) (lf 99516339626117) (lf 99516339626117)) (lf 136901614297257) (lf 140202699579599) (lf 3375401)) (node (lf 319523) (lf 175926021685296) (lf 128108608659625) (lf 3408215)) (node (lf 1333091880732491784) (lf 12249124497688531337228) (lf 1153052362330144976) (lf 92368640737296))) (node (node (node (lf 2751537159) (lf 126456051843126) (lf 2751537159) (lf 2751537159)) (lf 3959857203) (lf 6376087579) (lf 141304359002337)) (node (lf 14429905047) (lf 12819325083) (lf 141302345474265) (lf 3309873)) (node (lf 88255274378863047984037892) (lf 6778560517) (lf 1925347) (lf 3539297)) (node (lf 8560118009301034107016) (lf 7449731143) (lf 1859795) (lf 98966515908636))) (node (node (node (lf 112709673787525) (lf 125358687682646) (lf 112709673787525) (lf 112709673787525)) (lf 169328817643556) (lf 123709890863261) (lf 3326211)) (node (lf 156134677913626) (lf 68723570810909) (lf 8634112179769926238370) (lf 3277119)) (node (lf 8412526040113556504708) (lf 118211393151111) (lf 139104127393965) (lf 3342701)) (node (lf 7315267629) (lf 6510223377) (lf 140754200232120) (lf 12214255651)))) (node (node (node (node (lf 4630814725) (lf 17046986878) (lf 4630814725) (lf 4630814725)) (lf 3154436111) (lf 2785362) (lf 1711436586065690684)) (node (node (lf 7674638256168252833928) (lf 15435915366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015777091751) (lf 123710025195735) (lf 3440925)) (node (lf 999887088542466190) (lf 69823216705591) (lf 128108608413863) (lf 3293515)) (node (lf 127005875298439) (lf 1925325) (lf 16040960209) (lf 3391869))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 3288702993) (lf 122609976533143) (lf 1720444884026638398)) (node (lf 5838659603) (lf 136351858475176) (lf 1843297) (lf 3506473)) (node (lf 1368227) (lf 21475344432) (lf 16712016101) (lf 3539287)) (node (lf 101716705222823) (lf 14832738501) (lf 1153052362061512880) (lf 117657408552976))) (node (node (node (lf 2751537157) (lf 138550679928886) (lf 2751537157) (lf 2751537157)) (lf 92484965266054652776169490) (lf 14832853203) (lf 17249050873)) (node (lf 2293782) (lf 9224227824150620029082) (lf 141302345441489) (lf 3391797)) (node (lf 125905692598437) (lf 112163408068740) (lf 68726792429613) (lf 3457381)) (node (lf 1417379) (lf 16040730831) (lf 2039929) (lf 123155772080156))) (node (node (node (lf 95118293049477) (lf 136353804124246) (lf 95118293049477) (lf 95118293049477)) (lf 103915996881045) (lf 1008927827197264028) (lf 3482023)) (node (lf 121506840682651) (lf 139100906021021) (lf 1603336999258325028) (lf 3440961)) (node (lf 30239321546759) (lf 1035941177349128326) (lf 69826438291503) (lf 3342703)) (node (lf 7315365933) (lf 15101206733) (lf 8523849851) (lf 14362001443))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3a45dc3690859 0xa2245ec6910f22 0x22fe05b81670602 0xa22460c2610555) (w 0x18f2461c0b702c2 0x102c21748c58bfe 0x18642e2841c918f 0x232e2e2863c9193)) (q (w 0x10ca466c7a10eb5 0x38c34686850e6a 0x234612a8272919f 0x1cd2469c4b70881) (w 0x235e38588d58f56 0x1a3446cc7ab0dd1 0x95406f829511b7 0x237e3d0879e91bb))) (q (q (w 0x131430c88e18e9a 0x442472c55d11c7 0x14aa473c3c3077e 0x31406f48e98bb2) (w 0x23b62e9864891d7 0xa52477c8d50d19 0x1bc4478c63d0b8e 0x1cf433e86810f5e)) (q (w 0x128c1d448f38e72 0x173421748f5895a 0x23e6304862891ef 0x1ea247dc40b083d) (w 0x23fe3ce88fd8f56 0x69a480c2eb04e5 0x23e2481c22f053e 0x212c42688f98ca6)))) (q (q (q (w 0x159442049059092 0x13cc28949079096 0x1a763d0869c9213 0x17943d487ab0f15) (w 0x1cd43d587289217 0x1b843c8869e921b 0x24463d086fc921f 0x18b2489c79b0e31)) (q (w 0x1eac3a549158c12 0x132448cc7a9122f 0x247648684209237 0x1e0e34287830b9d) (w 0x1b8248fc33103d9 0x1e0439d49218f22 0x236436e49238ed6 0x249e19782ae924b))) (q (q (w 0xaaa494c5c909fd 0x1e84395492b865e 0x140a497c74d125b 0x245c39a49318aca) (w 0x24ce3aa8752922f 0x244436f49358e06 0x39a49cc337126f 0x1cb2167c45b059e)) (q (w 0x108c34f845b8f22 0x12a4221469f81f2 0x24f62e286389277 0x18aa49fc7a10e99) (w 0x225c0f649418c12 0x250e09e815b02c6 0x13a4a2c31b0c79 0x1eac37d4947832e))))) (q (q (q (q (w 0x252e32b89149293 0x1bea4a6c7ab0f39 0xcfc149894f91b2 0x254e0ad81ec92a3) (w 0x87e111821f0525 0x9d2111c6e90525 0x1594318495584aa 0x1a8634086a092af)) (q (w 0x1d4c2f286810f29 0x1b2c3a3871e92b3 0x7b24adc1db072e 0xa0a4aec5550b1a) (w 0x56c144495f84ca 0x258e170862c92c3 0x1b360ed86790d99 0x259636f87a10f19))) (q (q (w 0x25a64aa89678bca 0x13fa4b5c74d0995 0xc14316496d8b96 0x25c6189833e92df) (w 0x24d62648935067d 0x1b7a4b9c20303d9 0x21bc00a49758f42 0x15ac318486f902e)) (q (w 0x1b924bcc47b12ef 0x9d44bdc7310eaa 0x1e04397497d8842 0x2606210897f8ebe) (w 0x24bc265498389fe 0x261e0c682ae930b 0x1ea2193c32703d9 0x262619f89499292)))) (q (q (q (w 0x1cc24c2c9850849 0xae42fa498b8eaa 0x263e2ad8630931b 0x1bfc4c8c7910f1d) (w 0xcfc4cac5e31327 0x2666496878c932f 0x102c4cdc5e50842 0x267e2548446933b)) (q (w 0x18f24d0c7ab0ec9 0x15942db49a38c0a 0x269e2ed82ac934b 0x13924d4c60b08d9) (w 0x173421049ab88ea 0x1b2e36581da935b 0x25ba4d7c19703a9 0x3b408f49b188f2))) (q (q (w 0x26d61f285989367 0x10ba4dbc9990bc1 0xab43fc49b99196 0xcea4ddc13f0282) (w 0x1ba414b49bd929e 0x24843d149bf8d0a 0x27063c887a29243 0xd024e1c9210c39)) (q (w 0xc6c14949c58472 0xc6c4de8292938f 0x2446488879e937b 0x1e8435c49c98676) (w 0x1bfa4e6c6df1397 0x17724e7c6bb0f22 0x173413949d18c26 0x1ce63c8873893a7)))))) (q (q (q (q (q (w 0x1c3a4eac42d0f5e 0x27663a789d78f22 0x277626489db871e 0x1bb24efc6090c91) (w 0xa4c4f0c7af0f22 0x1e2433749e38c7a 0x279e00086c713cb 0x1aea4f4c30303d9)) (q (w 0xbf44f446bb8f22 0x44f2871a93d3 0xb6430a49e5872e 0x27ae13485dd0556) (w 0x177405982dd0c29 0x1e7c30e49ed84ca 0x238430e49ef8cf6 0xa124f8c4cb11c3))) (q (q (w 0x170c27e495392a6 0x27d6130828493e7 0x1c324fbc4910859 0x88a4fcc72b0f42) (w 0x27ee38582238d0a 0x11b24fec31b12a1 0xcf24ffc0ed08e6 0xc6c19f4a0185c2)) (q (w 0x28162e582929407 0x7b2503c2550525 0x13fa504c2ff060e 0x246431e4a0b829a) (w 0x47c16b8332941b 0x19e433b4a0f824a 0x19e613280b28cef 0xe5c34387990e2d)))) (q (q (q (w 0x28462d781d68d0f 0x284e15c81630a0a 0x98c2ee82d50501 0x28560eb824b03da) (w 0x285e20e85cd0525 0x107450cc5c909f5 0x1d6e33d872b0eb6 0xa0c192820903d9)) (q (w 0x286e13088c1050a 0x177250ec0b50029 0x160431d4a1f84ce 0x124c376867d0f5e) (w 0x1312510c9e30526 0x23543ce4a238e9a 0x289e3aa873c944b 0x2d44af4a298de2))) (q (q (w 0x28ae13381ec92bf 0x1cd4342874b0989 0x17fc30c4a2d885a 0x28c618d8a06945f) (w 0x17ca519c60b0bb9 0x24fc36f4a35889a 0xbb4468493f8996 0x28e649784c4946f)) (q (w 0x28ee2f984390899 0x187251ec51f097e 0x24dc19d4a3f9392 0x15bc1d4493784e6) (w 0xd142df85b907b6 0x290e213844c9483 0x6840f681bf1481 0x183c308822f0bea))))) (q (q (q (q (w 0x28f4324864f0ab2 0x149c28f804d027e 0x238647084c4947b 0x12fc14f8a3b0c9d) (w 0x16fc10385b69477 0x28f451d85f4840f 0x192251dc5270a3e 0x10e42f94a3d8872)) (q (w 0x81c2bc4a458c9e 0xf8c1be4a478b6e 0x8a40df81a09493 0x2936524864e9497) (w 0x186a527c61103d9 0xbb41a08a519222 0x2956514829694a7 0x295e06282550866))) (q (q (w 0x29661be83db0b7d 0x1afc389c7550e25 0x297634780e494b7 0x1a0c34b4a5f8cf6) (w 0x392530c0e50d2f 0x298e37f867d0d22 0x12cc2214a658682 0x29a6033838e94cf)) (q (w 0x1092535c0bb01c5 0x156c2dc4a6d86a6 0x29c61a9841c94df 0x1d34539c3ef0995) (w 0x18643cf867b0b7e 0x6fc4268a6f0bfe 0x149c28f85f50572 0x29d622d87a294df)))) (q (q (q (w 0x156c1a58619084a 0x107a53bc5050a0e 0x1cc453cc61d0b8a 0x1b9433e86810f46) (w 0xbb446886e18dc2 0x262c536473194de 0x215453ec7a514f7 0x17fc1768a770c3a)) (q (w 0x17d40dd873110c2 0x147c53781950a4a 0x29be53688548e63 0x19be338866f0001) (w 0x5140a68a771139 0x1b8413982770b8e 0x1cb420f467185da 0x9cc3d185cd0cfa))) (q (q (w 0xe2a53fc6e10c3a 0x20da540c42513f2 0x1cc4292851f0ce2 0x24344fb46719476) (w 0x2a162058a83883e 0x10940d989cb0e55 0x184c0f649cb86a6 0x16e41de85690752)) (q (w 0x173420f4a878b7e 0x2a2e1768a7e9513 0x16da338c6710bfe 0x156c1c48a8d87de) (w 0x19f438687a30c32 0x1094395872d0cf6 0x51453b882b06a6 0x185423580b2951f))))))) (q (q (q (q (q (q (w 0x177400a81e51523 0x9e413e816d0342 0x4fc4188821056a 0x177454880149527) (w 0x79413c827d02da 0x68415d8a9183ce 0x2a562fa8617027e 0x19fc11c86bd035d)) (q (w 0x211c0728693150e 0x66c14e82b50bba 0xdd45498067152a 0x17d422684350876) (w 0x12fc1a28a770be6 0x147c0268179027e 0x1cc430b85250a4e 0x2a1e2ff86711476))) (q (q (w 0x208442080671395 0xef42bc4a93856a 0x2a5611485b90b7e 0x2a4c0d081dd03ce) (w 0x5e409f8a870bea 0x185c293851f009a 0x2a1e3388a3b0e62 0x16fc1a583ef1501)) (q (w 0x22741148a910a0e 0x10ec15a89cb0342 0x17cc2fa844d086a 0x2a1c41b884d00ce) (w 0x4fc25f8363068a 0x149c28f804d02f2 0x28ec39886170a4a 0x19c07249cb8ce2)))) (q (q (q (w 0x29da549c837150f 0x19ec3478a930bfe 0x141c1a584250e56 0x2a660338a5c952f) (w 0xad40d081dd1529 0x2a5609f8841112e 0x2a6454985ff151d 0x1094395867b0d1e)) (q (w 0x2a5c2fa8a9506a6 0x1341b189cb028a 0x185c29285270a3e 0x19c63388a3b0e62) (w 0x16fa398c34b1191 0x3ac09049cb87de 0x1ba43968a169477 0x1e743d186850cfa))) (q (q (w 0x2a3e1dc835e942f 0x156c28285bb02da 0xd2c50b8a958c32 0x1ba405d8298952f) (w 0x1e7420a86851522 0x156c2b386190752 0xc6c54b85030a0e 0x79c2ff86330c2e)) (q (w 0x2a443478a6a952f 0xea43cf84150cf6 0x141c2ad85670c32 0x17fc31986170a06) (w 0x10242214a6b83ce 0x131420e80bb0912 0x1a3c3a6872d01c6 0x1e7c3d1867b0cfa))))) (q (q (q (q (w 0x29ac1a58a951523 0xaec54b882300ce 0x17fc0bc813f0342 0x2a3e0188a8e94d7) (w 0x274254ac5050b76 0x7b41d48a97882a 0x2a6e2a985690ace 0xa7454d8a950a05)) (q (w 0x29ae09f8a6b0336 0xad4101803102dd 0x16bc0d085050a06 0x17bc09f8a6b0452) (w 0x2a76033838c94d7 0x1e8c30e82ed1042 0x1cb433d867d0e1a 0x210254fc41d0e56))) (q (q (w 0x1d3c2624aa186a6 0x110c33e84891547 0x2a7c1c684090e1e 0x208455082a300ce) (w 0x2a9654583630576 0x19f42dd874f14e5 0xe3430c870f0ab6 0x2a461b180671522)) (q (w 0xb9c553c6cd0efd 0xc6c4de8a2105e2 0x17fc3f7882f1046 0xfbc2ad85ba9443) (w 0x1e8c554c4cb0c32 0x1cb433d867d0e9a 0x2ec06f4aab8e56 0x1a14221868d155b)))) (q (q (q (w 0xa4c4f186e90912 0x10242e68a6f0636 0x1d2c3ce8aa8955f 0x1de43cd866c9563) (w 0x124c2a685810002 0x251431d81390182 0x2152559c2930532 0x2abc20f4ab586a6)) (q (w 0xad40d082291556 0x4fc1a28a6b154a 0x149c28f804d02f2 0x17bc1ba85ff0a4a) (w 0x141c5504a6b8ce2 0xa4c2e6841d0696 0x2ac418d86850dd2 0x6ec0df88391556))) (q (q (w 0x2a2c53581950572 0x1494293851f02f2 0xecc30c4a6b8bfe 0x2abe555841e954b) (w 0x2ade14985cd0bfe 0x2ae633d872b083d 0x2adc11c833f0dfa 0x2ade0bc82930b9a)) (q (w 0x2ac455dc239067d 0xd4c2b04ab18df6 0xe5c38b866b0ee2 0x152c1d9848d0926) (w 0x187430c84c505e2 0x19ec340879f0ea6 0x17fc19f86fd0e06 0x1e7c3a98aa8957b)))))) (q (q (q (q (q (w 0x1bf4381867b0d02 0x2d403387d49553 0xa0401680e5002a 0x65455fc2610506) (w 0x140c560caa1156a 0x132c3a7867d0d22 0xd2c09f85bb07de 0x2b0609f8ac09587)) (q (w 0x2afc00a895f0fb1 0x208255fc16302da 0x20e40ca83870366 0x2b042838145157e) (w 0x1a3c35c874d0996 0x156c30c879f0cf6 0xcec17082f31586 0x2adc55e82391552))) (q (q (w 0x4fc55886850dd2 0x17fc545834b02f2 0x66c51582aa9553 0x6cc4114ab7827e) (w 0x2adc41c8163070e 0x19ec35c874d0996 0x10ec0a286190f3e 0x17e428385530ab6)) (q (w 0x147c0bc85030ad2 0x17e255ec34b0a4a 0x2a8455a88c10876 0x2aa4189831b157a) (w 0x147c02683451516 0x2aa62ff85250a4e 0x2ad40ca83531055 0x2adc1528a9a957b)))) (q (q (q (w 0x154c2b4813f0336 0x2afe5558424854b 0x6e454a4ac18b5e 0x2a5656085030a0a) (w 0x2a540d08229157d 0x147c026813f068a 0x2a562ff85250a4e 0xd7c1ce839f13d5)) (q (w 0x140c2828031002a 0x2a54152c2a513d7 0xd142fc843b086a 0x149428f804d027e) (w 0x2aa4319861706ea 0x2b0e0188360952b 0x1d3c33e870f0711 0x16ec1f78ac58996))) (q (q (w 0x156416c81ec958f 0x5c413085dd1182 0x98414041718406 0xbb41fb87b89593) (w 0x1cb433e87a30c3a 0x8145648985084a 0xb642ee472d849a 0x7b455b82671597)) (q (w 0x211a55bc19b027e 0x15642ee8a8b04c2 0x2b1c0b8872d156e 0x4fc1b1843b086a) (w 0x65429285270a3e 0x1a0c36041718336 0x8e438a81b50d83 0x20840338a91071a))))) (q (q (q (q (w 0x1a0c379472d86c6 0xe3418d89fa9523 0x17340b880671072 0xd8c54f872d1042) (w 0x2aa4293851f02f2 0x1cb62ff8a8b152a 0x19ec11c86fd067d 0x173420e872b1556)) (q (w 0x2ac434286e90526 0x1cb40ca88390636 0x2aa4293851f02f2 0x2852396c5ff1516) (w 0x70609f81b90382 0x27ee26589d90715 0x70642d81c1157d 0xa0420e81b91555))) (q (q (w 0xb8414982530b9a 0x285c342861d0dd2 0x6440e0831b1562 0xe2a0e0c5ff02f2) (w 0x1d3c33e870f00ce 0xfbc2e684cb1442 0x8a455585bb083a 0x5c40e081a1042a)) (q (w 0xd8c39685f9086a 0x1340bc813f0a1a 0x17fc29285270a3e 0x7b20b8ca951552) (w 0x2b040b841c18322 0x149c28f8a6b1552 0x27aa0b8c5ff0ce2 0xd142fc843b086a)))) (q (q (q (w 0x1b9e34186e68e1f 0x1862396c9e703b5 0x5a456449e78ab6 0x9c1e0835e93d7) (w 0x58c50985050a0e 0x68415a870e942b 0xe742ee861503ca 0x541af841704ca)) (q (w 0xd1428185050062 0x27d2387c04d027e 0x27642654a17856a 0xe7c32c870e93b3) (w 0x1414018816306be 0x2a4a387c3450a06 0x1e7c33d868f0cb2 0x9942ee85fd0c32))) (q (q (w 0xd140b68015082e 0x28862ad804d027e 0x19c3e783f713f5 0x19642d688370132) (w 0x285c0d082310452 0xd7c013802f0056 0x2884283834b0782 0xd8c1a2870f142a)) (q (w 0x1c3e30b804d027e 0x171c370c6e104e5 0x20844fdca8b05da 0x29ae32c884c9443) (w 0x147c0b8870f13f6 0x76a387c6710a4a 0x29d420f46c78d8e 0x1862549c6191517)))))))) (q (q (q (q (q (q (q (w 0x1e7454ac41f0b8a 0x170c27d4a9f8e52 0x16ec555855b1553 0x3940338837049e) (w 0x19fc3e7868f0ebe 0x1cbc1f783f70cf6 0xd4c21289850e56 0x149c28f8659113a)) (q (w 0x1c6e38d83969557 0x1c3c33881711555 0xc0417d81ec82e3 0x2aae48886208e1f) (w 0x254a55bc6591165 0x254e2ac85d505aa 0x1e7c20e85c50c39 0x2b1255fc67b0e56))) (q (q (w 0xd4c4c24ac186a6 0x22e2566c89b158f 0x17ca567c6590cbe 0x2b3251ec609147a) (w 0x6840df8a3d1396 0x17d4522829f045e 0x287a4e5c04d027e 0x6fc0f681a10c1a)) (q (w 0x4fc2df82070452 0x10d456083ef159b 0x22cc44e85f30bea 0xd8c56789cb1172) (w 0x175414349cb809a 0x392560c30512de 0x1c44568c67f0d26 0x12d4076846c95a7)))) (q (q (q (w 0x1440724ad58c1e 0x149c28f89ca95af 0x15d428249cb8a4a 0x18440dd83a903da) (w 0xa7c32481a10c1e 0x17d45228439045e 0x13409f83450be6 0x147c45788b9159e)) (q (w 0x2b661ba85250a4e 0x1a3a56dc5650a09 0x140a56ec6df0f42 0x2b6c5668565151e) (w 0x17d451e84351166 0x272c56c8acf0be6 0x149c28f804d068a 0x233438649cb8a4a))) (q (q (w 0x2a3e4d68274947b 0x1ae256cc7130711 0xb41414adf919a 0x2b8e104828295c3) (w 0x1b7c13a89c71071 0x1d34342867b0dd2 0x177412984cb0e96 0x15b41f781ed0c1a)) (q (w 0x6fc2dc85bf0aa6 0x197c2f985f5086a 0x18ea36fc179027e 0x86c572c4210b8a) (w 0x1b440ab824306a6 0x4334866b0d4a 0x39419f801b00c6 0x1a3437d87290f5e))))) (q (q (q (q (w 0x30405e86850cfa 0x237417486e90dda 0xc6c12a89bd138e 0x2af233ec1350352) (w 0x16e41f789850aca 0x17d421a81bf159a 0x19f442d865f0be6 0x1b7c0d4804d02f2)) (q (w 0x5c44e581950322 0x19f628f85270a4a 0xfbc2b28aa11309 0x10d40df8acd0b72) (w 0x211c32f85f30bea 0x149c28f804d0cfa 0x197c4c6467d8a4a 0x1c4233ec51f0cfa))) (q (q (w 0x1bb634986df8f02 0x84a057c0af04d9 0x27e421049bd80f2 0x271c2e38944957b) (w 0x1a14573c6e90f52 0x2bae15a8ac895d3 0xb7a576c6ff067d 0x18c3db4aef81d6)) (q (w 0x22f42654af180ce 0x230257ac0e515e7 0x15cc2824af7856a 0x2bee1a5842095f3) (w 0x1bcc26586830ead 0x18c2341c253138e 0x2b341dd8a41040a 0xea40f68577009a)))) (q (q (q (w 0x17742ac860b0c1a 0x4fc1a285ef053a 0x1bce32f85f48aef 0x149c28f84430aee) (w 0x15de0cd83750a4a 0x10d457ec65f0be5 0x10e421d857695ff 0x15de28f8aff15fa)) (q (w 0x2c063418ab51501 0x2c0403386831045 0x15941d4860b0bba 0x2b342dc83ef0ad6) (w 0x5e41b183450bde 0x8a40f383750a4e 0x1bcc026813f0342 0x5c44e5867d0aee))) (q (q (w 0x18f22bbc51f0a4a 0x1a0e4e3867d8b8e 0xa64566c8db01c5 0x2bf2581c0bb1603) (w 0x147c57f851f0aee 0x3c405489ec8aef 0x49c00b8015082e 0x854118822f1566)) (q (w 0x9742e38633027e 0x5e414c80bb138e 0x24b434740f18636 0x39457fc42113db) (w 0x1072583c05d160b 0x1bf4584c67b0e56 0x2c1c559821b067e 0x68450a889b06a6)))))) (q (q (q (q (q (w 0x974425863b01e2 0x281c24485c70b9a 0x1ba43d48ae7138e 0x22bc0bc813f0a1a) (w 0x2559c85f0636 0x226a334c66b0cd2 0x19c1a98835142a 0x95442580e50842)) (q (w 0x19c0d9466b8b9a 0x212c50a8835160f 0x226c283814504ea 0xd14212834b06a6) (w 0x1b74394866b02f2 0x2acc342868d0d6e 0x149428f804d068a 0x16fa335c9cb10be))) (q (q (w 0x1d2c19f823914e6 0x68250ac31b0df6 0x1224425898d01e2 0x1ba43d48ae7140e) (w 0xc6c3358a150d0a 0x4fc286834510be 0x149c28f804d02f2 0x3c64e588af0a4a)) (q (w 0x140a335c3631539 0xd2c1a9889b1536 0x1a4c33f87110cd6 0x4fc1a2829d01ca) (w 0x4fc152429d80ce 0xd4c5698a9c854b 0x10ec21a82a51136 0x20d4033829d0bf2)))) (q (q (q (w 0xd1407881950336 0x149428f804d06c6 0x15dc4e5863306ea 0x2ae434740f182e2) (w 0x1a1434680e282e3 0x314218829d8e6a 0x17d418d8ace854b 0x19c41a457790be)) (q (w 0x1bc414c85770572 0x314218873d0d02 0x147c0bc836310be 0xb450e45778816) (w 0xad43878aeb0506 0x2b42ee466b84c2 0x1ba622685f88cff 0x147c25f8711856a))) (q (q (w 0x15dc15247a981e2 0x102c1b187a910be 0x1b72152c0f11102 0x3144aa843111aa) (w 0x1e0435e45778816 0x193a4e5c6930f53 0x27dc24488b9159e 0x28562938363085a)) (q (w 0x1cd4342868d150d 0x65414f8835142a 0x102c1b1857710be 0x285647784308aef) (w 0x102c50ec0c511d6 0x2a6e33d8a9894e7 0xd2c2108ab38e56 0x20d40a6889b0a0e))))) (q (q (q (q (w 0xd8c539885f032a 0x51420585250a3e 0x2204152884b0aee 0x147c25f86e901e2) (w 0x295421842a581e2 0x295606282550aef 0x1942573c0bb0865 0x1b9c13a4b0b865e)) (q (w 0x152c0ff895a961b 0x96c18c86190c3a 0x122c1d681390b8e 0x132c14b8299091e) (w 0x1e74378841d098a 0x1a1434087290e96 0x31421887350e7a 0xc4c57b46818816))) (q (q (w 0x1bf406f833b0176 0x107c395867b0d1e 0x98415a892a8d0b 0x293e2ac8a4e961f) (w 0x19ac3f682f30d09 0x22cc42688610336 0xd8c1a286810cb2 0x102c0268179027e)) (q (w 0x1a164f680de8d03 0x2a143404b11883e 0x4e413a468186c6 0x27ec3404b13826a) (w 0x271c46c8ab08d03 0x1ba2558c8830636 0x20f428f84bf0572 0xa94338868113f6)))) (q (q (q (w 0x17345574b1581e2 0x19645584aaf8b8e 0x19ec2448a229563 0x107c441872b0ca2) (w 0x2ac42e285fd0bfe 0x6841178229155e 0x5e409f8851162a 0x1a04293851f009a)) (q (w 0x288e07882a50ce2 0x2bdc18982f30675 0x1a3c37e80df0176 0x1714179861c955f) (w 0x19ec395879f083e 0x66c33587dd155e 0x13409f83451446 0x1a044fd883d10fa))) (q (q (w 0xa9607882a50ce2 0xea2335c0c101c5 0x1e44348467181da 0x1a4606f86ff0d03) (w 0x39421283870995 0xa9632f82a49447 0x292a557c6090c95 0xa9451a4a4b827e)) (q (w 0x3c625f80f10a3e 0x2a9a152c34506f9 0x18f41128581062e 0x1740724aa78c72) (w 0x2c5625f844c9563 0x95414b4b17884e 0x10c42e682969633 0x2c7603380e29637))))))) (q (q (q (q (q (q (w 0x2c7e2ff831b147d 0x1862590c68d01c9 0x186a33dc67b0f3e 0x5340d94b2385da) (w 0x2c9e02682a4964b 0x2ca613985c70c39 0x2cae21989170991 0x26a376c6ed01c5)) (q (w 0x3fc0924b2d849a 0x19c53140ff824e 0x2cc605d8124965f 0x20da3cfca9b0f3d) (w 0x2c9254dc8270922 0x296e0338a9d14b6 0x7b4592c3290ca1 0x29843ab4b33949e))) (q (q (w 0x1e943728b28966b 0x2cde3d586b69653 0x1b8259cc65f0b7d 0xb6c2ee46e185ee) (w 0x10fc52442dd85ba 0x1d4c265443f868a 0x1d4e381875507ee 0x1d02524c2410682)) (q (w 0x1274489c3971226 0xb4e169830a9677 0x232185c6111649 0x9041a04b258462) (w 0xa6c5148430967b 0x28a6104830e8537 0xc3618681e10621 0x1244188c5ff1289)))) (q (q (q (w 0x29165228a4c967f 0xd1409f81a1045e 0x102c52a4a4d809a 0x183c5208a4e94ab) (w 0x2d0e09f8b418ab2 0x2d0c5a2c4af0c91 0x147c5258a4d0322 0x20fa5a3c04d0a4e)) (q (w 0x2d1c429887514ae 0x5e45a186490912 0x26340268a4b06c6 0x149c0788a4d0322) (w 0x2d043244a578a3e 0x64452b813f0976 0x147c0268a4b149a 0xa7c5224a4d8a4e))) (q (q (w 0x147c0268345149a 0x291628f85f50a4e 0x17cc2258a551105 0x112c52c4a4d86c6) (w 0x26340d085f30452 0xd1409f8a4d109a 0x5e4026889110c2 0x147c29380f1148a)) (q (w 0x295615a85f4949b 0x1caa52bc35314b5 0xd2c5824a5994be 0x9dc4e681ae94b7) (w 0xbb452d8507028a 0x16dc11c85651172 0x6be41b80670b7e 0x227235ecad10d79))))) (q (q (q (q (w 0x102c1ed8a57035e 0x17cc225888306fa 0x65441b8a55109a 0x5e45228891149a) (w 0x147c026834506c6 0x6be07885270a4a 0x49409083e70ce1 0x22421bec34511ea)) (q (w 0x14960d780f10cca 0x141c338c3c10a09 0x1a46348834091eb 0x6be0d786590a49) (w 0x1d62292c2f30681 0xbdc53f47ab8f56 0x9d42e584fc939b 0x23ec53a861c948b))) (q (q (w 0x16e252bc2f7149b 0x113252dc5bf077a 0x19c0da4a5f86ea 0x2b46220883c94ff) (w 0x10c4582c5c90a25 0x2d0e22585f69683 0x1eba5a3c0870139 0x19942fa4b498f22)) (q (w 0x14b25a6c5391697 0x2d4629a8b4f89ea 0x1d725a9c9f90721 0x2b845754b559382) (w 0x127c2204ae184c2 0x105c2224b57882a 0x3444374b5981a2 0x2d76486841e96b7)))) (q (q (q (w 0x12bc3264b5f918e 0x3760b880dc96c3 0x18720b8c94d0ec9 0x2a2e2ff894d9516) (w 0x2d8e28c89230861 0x144a5b2c7a10ecd 0x134156417182e2 0x28f41c64b678096)) (q (w 0x15f42bf895a96d3 0x2db62e4851696d7 0x14aa46bc8d70719 0x8bc0d24b6f89ea) (w 0x2dc62ed89a70556 0xda447d890d0861 0x1db428b490d8816 0xa6c39e85cb0eaa))) (q (q (w 0x29d430f429b8862 0x1d725b9c4230e7b 0x25fc27d475d8f22 0x2d265a4876896eb) (w 0x1caa3b5c7810ed5 0x2a84210472b96ca 0x13b25bbc40b16cb 0x12942764b798952)) (q (w 0x11dc2774b7b87f6 0x1d9659b876496fb 0x14062808b550c3d 0x2cde0bc80bb0559) (w 0x17e23afc7810ebd 0xb445144b7f8a6a 0xaaa514c2850506 0x1e3a5c0c3130176)))))) (q (q (q (q (q (w 0x178430e878f9382 0x10c25c1c5ff1383 0x23543c54b8596da 0x2e261b18516970f) (w 0x102c2f08b87085d 0x2e3648588c49717 0x26662f08999083d 0x1cd25c7c5650c55)) (q (w 0xd4c21884ff0f56 0x25ca39ac4f306d2 0x174432547ab8456 0x2e462ec828092e7) (w 0x25c9c5d90509 0x129c22346778cee 0x13d4299852c972b 0x2e660cf82ac972f))) (q (q (w 0x2e6e20583690535 0x4925cec7670a29 0x21404e4b9f810e 0xc9e19683269743) (w 0xa125d1c1e5061d 0x8cc1544ba582da 0x1824196864b174f 0x230411782ac9753)) (q (w 0x18340f68bab84c2 0x2ebe2798514975b 0x110a571cae30509 0x2af41c64bb1894e) (w 0x2ed616a85dc9767 0xaa2382c7070e09 0xc9c4604bb78626 0x2eee202809e9773)))) (q (q (q (w 0x145a5dec0290225 0x2f061b48bbf89e6 0x286a5e1c5fd0c5d 0x17fc30e4a1b9756) (w 0x2f1e04483ec978b 0x2f261308ba913d1 0x17725e5c40b1515 0xc05c4bcd8156)) (q (w 0xaa25e8c00b179f 0x1e443b44bd38092 0x1e4627a85288ed3 0x14c25afc40b16bd) (w 0x17fc31d4bd58af6 0x217c17987d897af 0x19342c68a4e97b3 0xbcc3f14bdb8c9e))) (q (q (w 0x247c5ed4bdd914a 0x142248fc5850616 0x2f863148bdf8ba2 0x293c0f683290c99) (w 0x2f961a9889a97c7 0x68a592c0451649 0x50413641a3827e 0x18562ac861484db)) (q (w 0xdfa2ccc5550b31 0xd2427b437f868a 0x106e1a3841a89ef 0xd821afc34306bd) (w 0x4fc0d043618686 0x69e09f81a68343 0x15e20d2c13f0349 0x4f40b945798aa6))))) (q (q (q (q (w 0x5be09e816e82e7 0x5da0bac13d02e9 0x4fc4814177827a 0x26d62aa89b49207) (w 0x2ba561c3431585 0x4f43d540af85b6 0x158e2a5856285b7 0x6222b0c54b0ac1)) (q (w 0x4dc0c54189826e 0x97e09c825e8317 0x160a0aac13502a9 0x15342c045838a9a) (w 0x55e09a81568b03 0x2b820acc13502b1 0x78c52047ab856a 0xdf6095837c9483))) (q (q (w 0x2570c54d16d5 0x19b400046758cea 0x633980008cdb 0x76a339c6c303b5) (w 0x1b240ed46c38d8a 0x89e367822683b7 0xe5a12fc6db04bd 0x1c641cb46c58e2e)) (q (w 0x1b3e38e83968d93 0xe5a36dc71f072d 0x1c8c1db43978e42 0x1c5e3c285ce876f) (w 0xeda2e7c7870b9d 0x1e8438b43b78f42 0x89e3c082268e2f 0x1a8a34ac7550d29)))) (q (q (q (w 0x1e6435646a38e0e 0x19ce3cc86728d5b 0x19b2362c7990d89 0x1e6c361466d8f36) (w 0x1b263cd86c88d87 0x1ac2353c7890d4d 0x1e2438446b18f12 0x97e3c4825e8e0f)) (q (w 0x76a000c77b0001 0x1dec36741db8ef6 0x1c263a387448d9f 0x1b6a33ac7470ce9) (w 0x1be435546db8e8e 0x1ad637c86b48d57 0x5236cc6f90db1 0xe8400a46f990da))) (q (q (w 0xd1e1a380148743 0x521a1c3430029 0x21ac00a47198ff6 0xd161a280148e3b) (w 0x521a4c3490029 0xe9c00a439b8736 0x1c7e4128014874f 0x52390c8670029)) (q (w 0x21cc00a472390e2 0x1d1e43180148e8b 0x523aac84f0029 0x219400a477b90d2) (w 0x1e1641d80148f03 0x523c3c7bd0029 0x4c1d440158fb6 0x1e263fe83a88027))))))))) (q (q (q (q (q (q (q (q (w 0xea2004c0090751 0x204c3c4400f801e 0x1be640986f88753 0x2ba27bc14309ed) (w 0x4cc38c40af8282 0x1c76408871c8e33 0x1c7a1a4c1430691 0x2024390471f8fe2)) (q (w 0x1c8e40d87228e43 0x1d1a3a2c81f0e89 0x1fe43aa47479002 0x1dee406877a8eab) (w 0x1e123c0c8050f01 0x1ed43c347858fea 0x563e980148f0f 0x29123c4c5431425))) (q (q (w 0x156c2844799829a 0x1e864ca83408f37 0x1ef60a6896d04e1 0x1f4e17582ed0fd5) (w 0x1f6e12c82570e59 0x1fee13b82730296 0x1ef64ba88cd0f79 0x24007801310dd)) (q (w 0x65429647fd9156 0x1ecc54882949027 0x18341258308904b 0x159431886290b82) (w 0x28a4154483b8a82 0x159c1ff85b6909f 0x2b8c187828290c7 0x178c4b2827290cb)))) (q (q (q (w 0xaaa434c25510cf 0x264c19d486b864e 0xda4421486d8bca 0x104c1b5866e90e3) (w 0x2272439c42f0866 0x584142496d86a6 0xbcc3eb499384c2 0x14ec474499585da)) (q (w 0x23cc4634a138b0a 0x2dae0ca852a948b 0x181c4a24be78b0a 0x2fae25d89de97d3) (w 0x18625f6c02d0501 0x233446f84fd0b86 0x103c20689e497df 0x2fc64f6842493cb))) (q (q (w 0x27641c84bf381ca 0x2fd60a284fe93b3 0x11225fbc92d0849 0x26b41394bf98912) (w 0x1cb25fdc975125a 0x1932396c17d0306 0x8340b94bfd8c12 0x17541408283005a)) (q (w 0x19ba5ffc6310c5a 0x12344d14c01817a 0x18d631a87169347 0x6000868b0195) (w 0x27fa065c26315dd 0x1a2e30584b3082a 0x99420b80cf0165 0x37a4ffc0b501d2))))) (q (q (q (q (w 0x14c33b4c03817a 0x301660180e500b6 0x268c603c9190989 0x97414a4c09891a) (w 0x1e4a606c0bd1817 0x12342624c0f8f52 0x304e25d8bfc9823 0x24b447e88cb083d)) (q (w 0x3056262874d0e96 0x18b260bc5cd0529 0x76c37a4c198c1a 0x60428b42f985f2) (w 0x306e1e2862c8deb 0xa4a60ec075013d 0xd4c1c84c1f8b8e 0x1d12611c0671843))) (q (q (w 0x30964598009001e 0x201a03bc077013d 0x3046004c2789fa 0x30a647e868c9803) (w 0x22b2478c8fd11e1 0x30ae2a585510c36 0x2cea616c5510c31 0x2e0c617c61d0c02)) (q (w 0x30ce301861c9863 0x18ea5adc0d916b5 0xafa61ac2190436 0x30de144828704c2) (w 0x158a61cc32f17f9 0x29c261dc6c50ee2 0x152c61d4c3d881a 0x30fe0a281b29877)))) (q (q (q (w 0x86410b8c1f1869 0x1c963628724983f 0x2a1a620c65513bd 0x17a43cb8c438d2e) (w 0x311e32a8bfc988b 0x97e165825f0d8d 0x4fc2aa823313d1 0x31262e585168597)) (q (w 0x312e06c80d10e45 0x313610c82170531 0x1c5a616c54b1859 0x4d40d94c4f89e6) (w 0x7cc3104c51826e 0x1d6a62ac55f18a7 0x2cea62bc55d06b2 0xf446168c59987a))) (q (q (w 0x30ce1738c3298b7 0x314262dcc5b0995 0x2aa430c4c5d80ce 0x145a554c55d075a) (w 0x85c5d74c5f807a 0x16c0724c618436 0x31963af879298c7 0x319e27985e709fa)) (q (w 0x107c212835913c9 0xf541ec851298d3 0x317e01d8c5e98d7 0x38c636c6970f2d) (w 0x12ec3264c6f8bce 0x31ce304832f18e3 0x22e236ac66f0da9 0x16142df4c758976)))))) (q (q (q (q (q (w 0x31e627984fa98ef 0x31ee2a8854d0c71 0x31f618b86070c79 0xcea636cc6d0bd1) (w 0xf4c31c4c7f85c2 0x186a640c4930992 0xcea641c55f03e6 0x12ec4304c85862e)) (q (w 0x32260188342990f 0x320a645c3f70721 0x14c33549f393e6 0x320e052841e8cd7) (w 0x24009800f0e41 0x323e2b08618991b 0x1942629c1f718a5 0x16c0db4c918b0a))) (q (q (w 0x1ea40da414f829e 0x272c0db4c938d26 0x1c4c3ca4c9581ca 0x32662c2852e992f) (w 0x18f264dc5c31901 0x4f46444c9d8626 0x327e06b82b09913 0x17a4650ca610f2d)) (q (w 0xeb41d7875a9947 0x329e2fe8650994b 0x13ea654c4930c79 0x18ea655c54b0a9e) (w 0x162c4ef46078c0e 0x32be3b58792995b 0x15b44a04cb18bce 0x26a65ac3031967)))) (q (q (q (w 0xfb265bc08907fa 0x2241fe858706ea 0x195448a43ed8972 0xeb41d788c8922b) (w 0x1b6c3ba85609193 0x32ee3bf85809973 0x32f603c856d0425 0x321265fc8bd01c5)) (q (w 0x8f43654c8585ce 0x66c2954cc18476 0x195465a4cc38b12 0x240078746998b) (w 0x3212663c87d0026 0x23f431e4cc98e0a 0x310c3ab4ccb8df6 0xc8e37b8322999b))) (q (q (w 0x321237bcccd0989 0x6d2666cc331222 0xe42667c33f139e 0xd4c5f94ad395a6) (w 0x2264669c06719a3 0xc646674cd5988a 0x29843d94cd782f6 0x33662e8865094c3)) (q (w 0x195465a83270c99 0x1c1419d4cdb8c12 0x276e4ed84ca99bb 0xcea0c1c1830a2d) (w 0xd8c5d94cdf94c6 0xd4c22184470812 0x332c19d4ce188a2 0x2cd659a84c89997))))) (q (q (q (q (w 0x107263ecc7d12b5 0x1bfc19d4ce3881a 0xc940f64ce58d02 0x33a647e863e99cf) (w 0x33ae23d84730ff9 0x18ba676c69718c5 0x23644784cef8c1a 0x27ca478c33f0df6)) (q (w 0x23344f9c1f703e2 0xd5c1c64cf191be 0x33d60c081b299e7 0x26267bc4090839) (w 0x7b208bc09f022e 0x183429685290466 0x18c4316856d0ba2 0x27264e48bc499f3))) (q (q (w 0x231267dc60d0c55 0xf442624cfd980e 0x277c11a8be299ff 0x303265accb517fa) (w 0x19bc60288db91b6 0x5ca602c71b072e 0x5ce15a8ac90f56 0x10ec680c5890a5d)) (q (w 0xcfa681c5390bf2 0xb845754a6394c6 0x1bfc0d9833b028a 0x39434986810f52) (w 0xab40bc8af70626 0x6ca682c261056a 0x34260728d079396 0x7b44f4856d0c55)))) (q (q (q (w 0x341606b8d049a17 0x1402686c34b0719 0x14060a482f10abe 0x2fca687c9290839) (w 0x33540338d05156a 0x34462ff88e09a0b 0x14aa689c00f1911 0x19642c286490ba2)) (q (w 0x17442944d158a72 0x16140788d178c92 0x345632c85391a2a 0x2a1a68cca910edd) (w 0x347635f8d1b8d2a 0x28fa68fc33117b5 0x2e242244a3f85e6 0xcea690c9a11713))) (q (q (w 0x123436d4a5194a2 0x8ec66b4d238926 0x124c246871a99af 0x19bc46d80e29a4b) (w 0x88c35b48db9802 0x22cc0098c248447 0x1cbc36f8a9c984b 0x56468380e29a4f)) (q (w 0x2fca683c6a71802 0x1b1c6838d2986aa 0x227432c8bdb03de 0x2024189831b062a) (w 0x6ca683c807112a 0x1b1c0ac825b0446 0x22543348c010d4a 0x34a406080bd100e))))))) (q (q (q (q (q (q (w 0x341c5808ccf047a 0x1d2a111c26f19ae 0x277426483d719d2 0x236c6028d2507e2) (w 0x2fcc6048355069a 0x236e18d8807112a 0x5fc4498d15113a 0x335466882230302)) (q (w 0x30163c187288447 0x88e68280670445 0x2364341c8fd0d05 0x12ec44e4b219642) (w 0x341e3d9863e99af 0x2c8266bccd119ad 0x236a590c4890636 0x335c590817f19a2))) (q (q (w 0x197c182897891b7 0x341446d82229643 0x1a5406d422380ce 0x236e06b892a81b7) (w 0x236a66bc6531281 0x272c0714d0584c2 0x1d6a694c1b51397 0xf943284d2b8ab6)) (q (w 0x34be1fa84ca9a5b 0x34c60a0813d0501 0x2ec699c3630891 0x11242eb852c9a6b) (w 0x1bec46c82949a6f 0x2aae55583409a73 0x682488c9110681 0x34ee29685290466)))) (q (q (q (w 0x13da576c68115d9 0xc6c47844f78aae 0x10f44dd8b7091e3 0x24bc20f443d8516) (w 0xa0a69ec4c51377 0x23f431d4bed97da 0x350660d8cd69a7f 0x18e26a1c417068d)) (q (w 0x18e248cc4c51232 0xca43254d458bfe 0x9341238a4f03da 0x35260338b349a8f) (w 0x17ca523c58b148d 0x21c04d4d4b8cb2 0xcc43254d4d848e 0x334c43b4d4f8b1a))) (q (q (w 0x16fa111c2231aa3 0x18c6454d479a8e 0xe241ea84c89917 0x20ac15988549aa7) (w 0x355e1f98c589aab 0x356626584c507e2 0x26f40f64d5b9266 0x13dc2ee826304f2)) (q (w 0x16342c286430e1e 0x1aac0aa42798b76 0x7e427d839706ae 0x2fbc31085c30c02) (w 0x2fbe46f88cd0c32 0x3926a9c3f11aa5 0x356c3ca4d5d870e 0x20cc2f4878d125a))))) (q (q (q (q (w 0xacc1118633105e 0x21643198d589ab7 0x1e54499878d125a 0x199c6ad885d0bd2) (w 0x35661118d55097e 0x1e826adc3d11675 0x25642624d5f85e2 0x25664ac84ca9ac3)) (q (w 0x27c04280750ef5 0x358e09489ff013a 0xf443e28c3117ba 0x237c61684c50996) (w 0x38a6b2c5e90f1a 0x318419f4d67870a 0x13ea6b4c31918c3 0x37a6b5c34f0aba))) (q (q (w 0x30cc61686c71802 0xbc41a04d6d91be 0x1746b64cf199e2 0xd5c6004d6d99e2) (w 0x1b1c6b6839101c6 0x2aa44968c5a9adf 0x132c26288cd11be 0x17a43c687951266)) (q (w 0x10346ad4c5b8c66 0x356e1a9892d083a 0x1b1c3538ab102a9 0x96c27f861d03f2) (w 0x262c2e7875f0f46 0x180422a872f08b6 0x1d9c59d8c591ad2 0xfc46ad86fd0d1e)))) (q (q (q (w 0x9bc26584c507e6 0x1d322e7c4f306a6 0xd4c2e78d7197ee 0x316c40a88a91146) (w 0x199c31982230a76 0x356414582bf097e 0x1f243da8b328b9f 0x16ec125824f048a)) (q (w 0x9e44ff83468f6b 0x1f145ee806900d6 0x16142aa8d65101a 0x131424487b50b52) (w 0x1e5449984cb07de 0xa3c6b342798bd2 0x2ebc27987170a26 0x30c43da857b04f2))) (q (q (w 0x2cec2ad860108aa 0x18cc111826f17de 0x1e2c4d087970d2e 0x237c55483ef185a) (w 0x13141e88489119a 0x1e5449984cb07ee 0x1fa213cc5e90f1a 0xbcc18982df01d6)) (q (w 0x7b45278a1305c2 0x9140df8341067e 0x22ac40b82390496 0x2cce4968a6c9427) (w 0x21c1988191046d 0xfb43fe856f03da 0x16ec3e584530616 0xfdc1f884891676)))))) (q (q (q (q (q (w 0x132c26283ef07e6 0x2ccc37e874d1426 0x205c31988a30b0a 0x35ba11bc8ab1152) (w 0x26844eb8cf11ad2 0x1d2c3a787050d2e 0x237c61984cb0eae 0x35ac4548d5a9427)) (q (w 0x392678c4f3119a 0x26843828d691ada 0x13143ab874b0d2e 0x22a440a8a1319e2) (w 0x145c14780e29427 0x1d7427d8381070e 0x18643ce87a30f06 0x2ec6704cf189e6))) (q (q (w 0x15ec289838501c6 0x1154678855b0f6a 0xfc42448b3b0c02 0x13141f783f307ee) (w 0x1a3c3a687670996 0x22a411b84f31426 0x12fc333863304f2 0x173c6ac828b057e)) (q (w 0x31345588c00846f 0x1dcc3398319132e 0x18740ff85610ee2 0xfc459d86010c32) (w 0x30cc26584c507e6 0x2a4434b88df1266 0x17943cb878d0f2a 0x8dc44c8895100e)))) (q (q (q (w 0x356425f86670c66 0x9e61b98388846f 0xe2a2e7cc6b0991 0x15744ad438b86c6) (w 0xd04310831918aa 0x180c38288df0676 0x23843ab874d0c02 0x33fc2654773898a)) (q (w 0x17943ca89331427 0x33c648181d099c3 0x33fe18c81850525 0x19d46008187052d) (w 0x144a6acc6cb0d8e 0x173c6adc3d3079e 0x132c6ab84c48b9f 0x24b4417863319c2))) (q (q (w 0x17943ca89330f1a 0x20cc25f86671056 0x156c5f74d578446 0x30b41f783f70f6a) (w 0x161446688df1552 0x1dea3dac4890a76 0x93c4ff8d6300d2 0x357427f4bef8f8a)) (q (w 0x1c5c1298281028a 0xb844618bef09e6 0x2cec618860108aa 0x1e5c34b83ef185a) (w 0x1e3446688df1552 0x131426583f70bca 0x2aa62f287951266 0x2aa25f7c7790b05))))) (q (q (q (q (w 0x1e34319826f0f6a 0x1e5449984c50996 0x1ed61118ce10bca 0x230c39080691741) (w 0x93c094861d05c2 0x2cec4ff87c30c02 0x13141f783f307ee 0x1e5446f89330996)) (q (w 0x225467085e50f1a 0x26a3dac6330f6a 0x2e82554c09d0042 0x230c668886f00a2) (w 0x18744ff812905c2 0x2cec22d86010f46 0x2fdc3a684c518b2 0xfc43e5824f06a6))) (q (q (w 0x18cc1f783f307ee 0x226456388991152 0x14ec2c285ba958f 0x1ed63da8ac69743) (w 0xaa211fc23f0681 0x156c3104ac7831a 0x1a5c6ae8abe9863 0x25642f487970f1a)) (q (w 0x316662d87e105e6 0x316e25f8d050ccd 0x18743d386a301ed 0x18cc59d860108ae) (w 0x1dcc3f482f31152 0xfcc1f88c5b10ba 0xbcc44c88a9102a 0x355c3da8c590fd2)))) (q (q (q (w 0x1dce25f8667046e 0x90c62dc06301c9 0x315410c86c30da6 0x237c1a0833b1866) (w 0x1d5c3a687050d2e 0x315617988a9102a 0x1fa462a87730995 0x1ed41118c591132)) (q (w 0x12fc33382371aae 0x1dce2588440846f 0x1ed649688df14f1 0x2f9a62ac1fd02a9) (w 0x1e342f24be78a76 0x33861ad842498b3 0x19446abc57b0a29 0x358e30e85fd0b86))) (q (q (w 0x14aa6b2c5c51381 0x18cc29481af835e 0x35b61f2837e9ad3 0x12c21f451d8a3a) (w 0x121c1ce8480887f 0x121e1fb84c88903 0x26c04e80210105 0x35be18d833a8107)) (q (w 0x17da6b9c6610bed 0x102c4cc4d758cb6 0x35e633186289aef 0x31626bdc5650c51) (w 0x35fe1a98d7d97ee 0x2dce2e185c916e5 0x187c27d85c51301 0x1474324498196e6)))))))) (q (q (q (q (q (q (q (w 0x36061a9838c96e7 0x18fa6c1c36913b9 0x245c2174bd597aa 0x197c2fb4917898a) (w 0x361e07882ac9b0b 0xdfa6c4c9a70889 0x105c222844307c6 0x363603c809e9b17)) (q (w 0x22ea6c7c8e90551 0x5a42824b6d96da 0x23544634d918ad2 0x365629c85f49b27) (w 0x365e29480f10a55 0x17d26ccc4f50a09 0x367632c8d9b8a7e 0x367e29a84f50a05))) (q (q (w 0x1c7a5d3c235174d 0x1c7a6d0c0cd01a6 0x2f4c57b4da3816a 0x197c6cd4bd384c2) (w 0x369e4d08bc09b4b 0x13126d4c0490349 0x13d46cb4a0d941a 0x14d42fa4dab8a6a)) (q (w 0x36be0fe8c3a9b5b 0x5546d8c6a70e35 0x36d649185169b67 0x36de27983531305) (w 0x2d0646a89a11681 0x18ea6dcc2290349 0x2dd42104dbb9692 0x27ae18089ea96eb)))) (q (q (q (w 0x368a6dec0b71749 0x104448b4da3816e 0x314c1a04dbf8916 0x18ea6e0c2f118a7) (w 0x107a6e1c5ff1216 0x4e41494dc588aa 0x3142184dc7826e 0x2e1e5c385e49b93)) (q (w 0x1e2a632cc650bc1 0xa546e5c5e511b2 0x373e27a85dc9b9b 0x2c7a6e8cbf101bd) (w 0x1a5c06f4dd385e6 0x124418d88f29bab 0x376624884c49baf 0x193a6edc97b04e5))) (q (q (w 0x4b42734ddd8b1a 0x378620284ea9bbf 0xbcc4e44de38cc6 0x2e1e5c384309bcb) (w 0xe326f3c5850c91 0x193a6f4c5e5192e 0x37b62c58deb8956 0x5ba6f7c3f713b1)) (q (w 0x12f43274df1841a 0x32c42894df38b16 0x37de0338bf29beb 0x2d826a7c6091a9d) (w 0x37e633086090662 0x37ee22183e30889 0x243e139890f01ed 0x2ff249dc44b1275))))) (q (q (q (q (w 0x2fdc37e4dfd8ca6 0x13fa6ffc31b0676 0xcea700c6e30ebe 0x92c52d4d399a72) (w 0x289c3d883109c07 0x1db43898a9c9c0b 0x382629c85f29c0f 0x17ca705c31b0c75)) (q (w 0x1aec53f4e0d8a6a 0x17ca707c33f0dfe 0x4b42764e118cb6 0x110402584429c27) (w 0x3541bb84469c2b 0x38664bc835e9c2f 0x386e22586650be5 0x13a270ec35f0a0d))) (q (q (w 0xc6c14a4e1f8256 0x1412711c2551c43 0x31414b4e2584f6 0x38a63b78a911c4f) (w 0x3732715c06301c5 0x174c70a4dcd8b8e 0x33ee2b28cfa9c5b 0x141a717c22b0b79)) (q (w 0x127c4d44e3189ea 0x376e6ed84209353 0x2402719c31b0671 0xbdc1394e3584aa) (w 0x38e638b86ea9c6f 0x139e23b812b09cd 0x384a71dc0c51c45 0x105470a4e3d895e)))) (q (q (q (w 0x390629e85f89c7f 0x341a721c2ed04e1 0x246c31f4d079522 0x100c03d809e9c8b) (w 0x39264f680e09c8f 0x16e2725c30512ad 0x353a726c5c107be 0xb844364d4f8caa)) (q (w 0x32d632a8cb49c9f 0x16fa728c58f0b71 0x10545334e538b16 0x395620a844294cf) (w 0x37c62838df10a05 0x176c72bc32f0561 0x396e4b882b09cb3 0x18a272ec66312ad))) (q (q (w 0x397e30485650caa 0x17d2730c6530bed 0x1341bf4e638cb2 0x399e0ca82ac9ccb) (w 0x2aba734c5390de5 0x12ac6564e6b8af6 0x82e105816e995b 0x27d2736c2b30505)) (q (w 0xcea737c2b302c6 0xfec5234e7185da 0x32a523c65d0732 0x293c38780cb8652) (w 0x39ce126824703da 0x111c221837b1a85 0xdec04289469a87 0x162412285b8928f)))))) (q (q (q (q (q (w 0x75273ac6311412 0x2e1a73bc191048a 0x6ac1c64b878816 0x238a73ccbc106d2) (w 0xc40b748e38bfe 0x39f628182091cf7 0x255c31485d10a0a 0x62273fc65f0aca)) (q (w 0x3a0628985170442 0x2462741c4f51025 0x28246774e858bfe 0x194c6384cef83da) (w 0x26a2638c6090662 0x2aba4d4c46f082a 0x23dc14a4e87864e 0x3a2646a88d9018a))) (q (q (w 0x18a410782d103d9 0x8c0e64e8b8c5a 0x1f6c13941cd805a 0x1dce20a87728fb7) (w 0x1ac0ae824903a1 0x3a0e29b8e8282bb 0x3a3618d84911371 0x201c747c35309fd)) (q (w 0x4d409c8e429d23 0x31b663680de9c87 0x200c749c6651685 0x1cd620587349d2b) (w 0x342274bc49116bd 0x4dc2a287ef00ce 0x1ea46284d09826a 0x3a6e07286931d33)))) (q (q (q (w 0xbcc4704e9d80ce 0xad468486f29d3f 0x2bdc1898cfc9a13 0x342440c8e970176) (w 0x3a861118e978922 0x2f32751c0d30e31 0x1c6427b8bcd85b2 0x56c0c9819503da)) (q (w 0x3a96130880f0266 0x1c62673c16919cd 0x3a9e05380d3016e 0x732672cce501bd) (w 0x1ed43474ea9840a 0x3a9c3e882f301be 0x1f4605d8d091032 0x272e03389cb18a1))) (q (q (w 0x272a753c5450fde 0x1a0456b49cb8176 0xcec16d86ff03aa 0x203c154831305a2) (w 0x2b5e17082b504c2 0x1c644a984f70cfd 0x2b5c024818d032a 0x272c3f78e6f02c2)) (q (w 0x285c1418ea70266 0x98415a80bb0fa2 0x20745e587fe8cff 0x20723e8c65b0896) (w 0x19fc1308e971256 0x122469049cb856a 0x20745e28c150f3a 0x200c4e587ff0cb2))))) (q (q (q (q (w 0x15142fc85f50fa2 0x206409d81370156 0x1c3c51482e10626 0x4cc5d5880f15ee) (w 0xab40ca880b1a12 0x1f4615a82610cfe 0x1c64011854503ad 0x28a415681930fa2)) (q (w 0x81468482610e1e 0x2bdc16881ed0412 0xad433f8bab0266 0x3a743f747d1901e) (w 0x272a3e8c7d11397 0x58c75241bd837a 0x1841208a6295af 0x274082809894c7))) (q (q (w 0x203c0998ce68133 0x2eac13087d10502 0x41633f8af7056a 0x19644018ea11039) (w 0x6f42fa81050cca 0xa041568ad70fde 0x9843e882830f56 0x19fc57b82b51756)) (q (w 0x6f65fb8736820b 0x4ec09b83690a2d 0x31742a087ee8cff 0x233474887970d82) (w 0x4ec09a85e10f1a 0x31723e8c105102a 0x2b5e2f187970d82 0xc4c4cb4bcb8fde)))) (q (q (q (w 0x41456b881499cf 0x178c657851495af 0x7b427b8aca995f 0x203c099815b02c6) (w 0x34860288ca29a13 0x7b4140820503ae 0x4cc0558d09064a 0x23045d587d1101e)) (q (w 0xacc13082ad032a 0x2fb2684c105102a 0x75c19281ed040a 0x342438c81610046) (w 0xab45d588c10326 0x1f44130880f0266 0x8c0e947d18566 0x2ec6364d0982c2))) (q (q (w 0x41440a87d11d23 0x3a5e19582ae8fa3 0x2f1440c4e9d831a 0x237c407813313d2) (w 0x3347514ea185c2 0x3a840c6832b055e 0x1e34141828502c2 0x1f4415982610bca)) (q (w 0x1c62082c105102a 0x24ac06680d31326 0xacc1308105103a 0x66c5b741058fa2) (w 0x1f4633f880a8e33 0x1fba49ec93d085d 0x392082c10515ae 0x372c4e34ad780c2))))))) (q (q (q (q (q (q (w 0x129c5fe4b6f903a 0x271c6e3881d0626 0x2052750c139026e 0x4dc330865716de) (w 0x2dbe08287f70272 0x3a8414b80c50ffd 0x2dbc6e58139026e 0xd7a750c1050fee)) (q (w 0x3a6c3f74ea382da 0x20545b785f50572 0xae43f780671d42 0x3a8440a8b6f0bea) (w 0x156c2b98c269d37 0x37e44f48be319ae 0x4e44e3881d095e 0x2dbc09d880f0266))) (q (q (w 0x1ae44668ea1102a 0x19c0d986b711b2 0x4143fb8135026e 0x289c2058dc8984f) (w 0x1ffc5e083690eda 0x14f45a188071016 0x309c3f782b90a86 0x2dbc75088151d36)) (q (w 0x2dbe08287f7026e 0x17d2613c5430be9 0x39aa6fcc2b90a8a 0x371c28a881d0626) (w 0x1adc46c89a1138e 0x4dc40580670366 0x1fbc09d81350272 0x39ae08287f71bf2)))) (q (q (q (w 0x3a660338e990ddd 0x2f8c74dc16915f1 0x271c40e84bb0b26 0x88c27a8dab1d32) (w 0x4cc09c81370ffe 0x200c6fc87ef101e 0x39ac08287f716de 0x1bc434a8b1c901f)) (q (w 0x4dc40780c5052e 0x1fbc08287f70272 0x1ea4583480f9bf2 0x31414b8e6b8dde) (w 0x1fbc09a8139026e 0x3a8608287f71bf2 0x2dbc401853f0445 0x3a844078df90fde))) (q (q (w 0x2dbe0d482be901f 0x3a866e383131825 0x271a752c585155d 0x1ffa753c139026e) (w 0xa5c40e80c51d42 0x372c09c8137138e 0x203c40a81050fee 0x251e0348946901f)) (q (w 0x2052750c655101d 0x23643c585e90cbe 0x4e409b89c7101e 0x3a8440e81050fee) (w 0xcfc4a78dc6901f 0x3a8629c8e1a929f 0x2ec40e83631729 0x268414b89c70a2e))))) (q (q (q (q (w 0x4ec09c813711b2 0x3aac35b8b069d57 0x4dc2258ea11016 0x1fbc08287f7026a) (w 0x39ac4e34eab8572 0x4dc2f98659103a 0x88c29f81350272 0x1fbc7558803084e)) (q (w 0x39ae08287f70572 0x20742bd84890c9d 0x271c28a84c50626 0x23644d089331b8e) (w 0x19c62886b70d7e 0x4e409b8e6b0bde 0x1fbc08287f70276 0x314675588030572))) (q (q (w 0x271c18d89e10c75 0x1fdc09c81370bfe 0x39ae4078819020a 0x15ec73585851039) (w 0x88c628880b1b56 0xae43f78eab1006 0xf041af4c51884e 0x19442e984489d57)) (q (w 0x3abe2e984429d5b 0x17d411185450fdd 0x31442138d9d0cb2 0x35d62258d749d63) (w 0x31446ba8eb11005 0x14fc11187ee9d63 0x314421385f90a8a 0x16f42f585ba9d67)))) (q (q (q (w 0x186411c83ef0ab6 0x17fc759894f0996 0x2064735857b0636 0x24cc37588df101e) (w 0x3ac440e89c70de2 0x4dc09c81050fee 0x2fe24a7cc511d2a 0x4dc7134bf986c6)) (q (w 0x4143fb8c518272 0x1f42735c94f0ffe 0x196c2fa47d18a72 0x1dac3e88b4a9d2b) (w 0x253c3ff8e6b0dde 0x31474c82968fa3 0x4dc3e882b90fde 0x1ffc08287f70272))) (q (q (w 0x38a433f47d1929e 0x4e409b85391016 0x253c3ff81050fee 0x17fc24886389697) (w 0x1fbc32c898c9c53 0x38c7468067103a 0x2a4434a8a270f66 0x2d2c0628c510de2)) (q (w 0x253c3ff87d11006 0x186a3e8c1050fee 0x372c628494f8ac2 0x4143fb87d1102a) (w 0x161428a880a9697 0x4dc32e864f0af6 0x34cc28d4dcb8276 0x372a699c57b0ba6)))))) (q (q (q (q (q (w 0x372e5a587ff0976 0x6442828569149d 0x2f2c29985d102c6 0x174411b85330a56) (w 0x4cc2c286510c9e 0x1ffc25d880f1032 0xc4c6e588031696 0x2a44753881d1b8e)) (q (w 0x4143fb87d1102a 0x4ce3cb878b1342 0x4dc3278d330c99 0x4dc6ab480f8276) (w 0x174c5c44bcb8276 0x12ec09d8bcb0ca2 0x371c1898b4b0ffe 0x4e409b82970176))) (q (q (w 0x1fdc5488ea7103a 0x1e5c3c589a1020a 0x414099880a820b 0x4163e888150bca) (w 0x132a099c56706bd 0x644680413b87ee 0x2d2e05d84488fa3 0x14ac5c4c3e50549)) (q (w 0x1fcc4ba8e429797 0x390c3f94d01820a 0x1ae462e4d33820a 0xadc3f78d011aaf) (w 0x34043c685e5102a 0x371c71387f69b8f 0x34043758139026e 0x31666808c589b8f)))) (q (q (q (w 0x15ec0ca83131b1d 0x38a43fb87ef0676 0x20741768c511aae 0x2d342fa88030cb2) (w 0x1fcc33f880b0a72 0x1d9c37586fd020a 0x20546e38d010f5a 0x16146b4467f98b2)) (q (w 0x34063738d3298b3 0x3142699c2b70bf1 0x1fcc09a8955124a 0x259c5894925820a) (w 0x205640a81050fe6 0x272a4b3c44d1a65 0x17d449287f7056e 0x19fe33f88190cbe))) (q (q (w 0x1d945e049258a7e 0x201c29c880b18ba 0x1d9633f8137124a 0x202c5e08b0d0edd) (w 0x4dc2a1853d100e 0x4143f981350272 0x1d943f741358cfe 0x132209ac815026a)) (q (w 0x19646ca413987de 0x1d9668087a68cff 0x3162403c97b083d 0x1d9430e49258a72) (w 0x206440e82ed0bfe 0x4143f9865f0cb2 0x281c189880e8ecb 0x2ec25d8d151016))))) (q (q (q (q (w 0x1a5451880df103a 0x1b7437288d91342 0x17d415b8b130fee 0x151470d88030eca) (w 0x1ffc08287f3026e 0x346c3724135826a 0x1fcc58981350fde 0xf7c2cc4105820a)) (q (w 0xd7a09ac5b90b82 0xffc2e041378062 0x41440a47658ad6 0x1fbe2ad85b6820b) (w 0x3a923f9c2b517a5 0xacc4c947f78caa 0x200e06a89468fff 0x1f42405c53b1ced))) (q (q (w 0x2c6c547d18a76 0x20563048d40901f 0x39d240cc3a5148d 0x194c40a481d8a76) (w 0x251e29f8e7e902b 0x43e1df83c3021d 0x392a4c9c4f31415 0x4c68949cb88f2)) (q (w 0x179c5fd878c9417 0x2c4e12a8b0c948f 0x2c4c3b1838309fd 0x13cc0c085170366) (w 0x2f4e0a982749627 0xd4c5a9cb530839 0x195c4ef4c518816 0x317632e8de098b3)))) (q (q (q (w 0x1702680c2b70be9 0x35062b68d13849a 0x107c6abc97b04ed 0x25ba6c5c62b05c2) (w 0x1bca4b7c60b08e6 0x13dc2ee4d8f8a8a 0x1cae3958bc09b2b 0x1b7c3af8e7909fd)) (q (w 0x29c4394872f1342 0x18c26e3c4f30816 0xad42fb4dcb8782 0x3844778dc89bc3) (w 0x23be062806706d2 0x10c2713c3bf026d 0xda4714c413017e 0x392e2a28d009c87))) (q (q (w 0x13a2700ce0104e9 0xcbc3264e6b889e 0x39de062890c9ceb 0x39e62e385cd1299) (w 0x1b5608286d50485 0xb1e16282c70525 0x864502ca050a29 0xda42894e7f8436)) (q (w 0x38274cc4f31d1b 0x225c6464ea5818a 0x3a9e30485dc991b 0x3ac62b683030c61) (w 0x126a759c0bf085d 0x10c275ac6c90e82 0x10542244eb786d2 0x24b4552841c9d73)))))))))) (q (q (q (q (w 0x1a940ac4ebb91be 0x190e32185dc9d7b 0x158a75fc5930ca1 0x172427f84fb03fa) (w 0x3b0632989de8ac7 0x1122761c4790c5d 0x11dc2754ec5894e 0x23343cc4ec787fe)) (q (w 0x39b61308e6c8f33 0x111a764c2f10c39 0x350a765c049009a 0x4400284a9019e) (w 0x37366e6863a9d9b 0x41424a849712b5 0x179456c87949d9f 0x3b4612b827295b3))) (q (q (w 0x1e32769c6571871 0x2a9a76ac5e50eb6 0x4145704aa7820a 0x1fee08287fa95c3) (w 0x19a2396c1050e59 0x4143364669820a 0x279608289e48cdb 0x19ba33bc1050ced)) (q (w 0x41433a466f820a 0x1b2e08286ca8ceb 0x1b1a366c1050d99 0x41433946c7820a) (w 0x1b0e08286c28ce7 0x21ca0edc10503b5 0x4146344873820a 0x6082800098d3)))) (w 0x256a63ec10518f9 0x41412f495b820a 0x4bf 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3173083187703512612868),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(59,62871706577752443080212613),(65,515044718053547161499015979150),(76,62870636581021727692275848),(87,100067639189659),(101,9408965480865357799581),(109,28789882888),(110,5503107080),(120,1121523314164293729),(127,8191349768708831756430),(130,35),(135,7564052382712339865754),(139,7674638251220450508936),(153,130307497435268),(154,77380624464302782478155950),(155,13691822245),(156,193528073035870),(157,23623114769),(167,1333121018260430853),(170,10773132750418941878276),(171,10773348923201055662084),(172,10773348927599370608644),(174,8560068465856640852101),(183,810742502202318980),(184,1715931938080702534),(185,75264044833085625088704680),(186,1026919682362613892),(187,1026919682631049348),(193,13208332681418425835527),(196,10846928735012546469894),(197,10847144907794660253702),(208,819750800968704134),(209,1035927981531660455),(210,1035923583082487942),(211,1035927981531652230),(215,75264413966151874183225470),(222,2809924),(224,70730683680981960566825122),(230,6789194545579406041221),(237,1806001728584532012),(259,1153052362061512877),(261,810740302977540228),(271,1396146124410445839),(273,1026920227353051177),(275,128452426897000134244352014),(283,5213203264880092630391047202807894),(287,175925887344657),(303,262462330902642123870004674578),(310,837769598330101906),(316,812187196989031197201966596102),(333,255041945254946268964603609110),(334,23018520584),(338,117661570228358),(355,1396149423549374502),(357,1139542110049312935),(359,155039394127890),(361,1135011022027194523),(365,1053947328648847525),(366,124258908332187),(380,2515281252579394438835855339831324),(389,140203706269883),(390,138551150149788),(392,1720444885033271351),(401,14757962747159199006766),(403,9408893424920318804130),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(431,13691822212),(432,15302434948),(446,70730462401132714161053846),(447,126457663250566),(453,1477290084553752584),(459,1837526928123871308),(461,923326993851793540),(464,932334193106534532),(467,986377388634980484),(468,119860593524899),(475,15385070990219155111948),(502,127008023109777),(525,119861130453138),(542,569517405619501529370367164550),(543,14966907031),(557,3449173),(576,138553499295900),(579,193520556818449),(627,8302034751047790600349),(635,15436906723),(640,4612235513111828078633),(654,131407277514886),(658,175930249445405),(688,1639370194458083372),(689,110025384225213620800815172),(699,26297162157928486757777430),(700,1135037413527748780),(704,1648378493358686254),(705,1648386740299874350),(716,1144045712428351662),(743,13209454080476299665487),(771,1720444884026376251),(778,1144052860663316666),(794,126035202667773253900558386),(801,9482775003198496850098),(820,213856219611140),(821,153935319212039),(822,216055242866692),(823,218254266122244),(824,8560320698774472663204),(825,1751958533056086060),(826,222652312633348),(827,224851335888900),(828,7748447747163028619411),(829,229256563998828),(830,1720444882952634419),(831,140204444541112),(832,3449113),(833,124833028428544996094173222),(834,2793494),(835,1211526579919372364),(837,139102919516317),(840,4026925078),(842,3514649),(843,3547417),(846,3416349),(847,369332556866494476),(848,3514653),(849,3547421),(851,3252517),(853,3350821),(854,3186983),(856,3252519),(858,3350823),(861,3449129),(862,2433032),(864,3547433),(865,1769972931565568044),(866,1751958535203831884),(867,1783483730447679532),(868,1769972933713313868),(869,1819512527466643500),(870,1842030525603495980),(871,1806001730732277836),(874,121332028120386467543837097988),(876,3350833),(877,1824016129241759820),(879,3481929),(880,68723033915421),(883,3547445),(884,1121523865598214328),(886,22078996488),(889,139104932921528),(890,13208332681418425950249),(891,6510329897),(892,129202415255684),(898,3547457),(899,3252551),(900,3318111),(903,8633927506343123763357),(904,9187523506980571766965),(905,3514697),(907,1878068121400131634),(908,8781695141208258961583),(909,1783483732595425356),(910,80273342496875),(911,756685010740740136),(912,1026900988382969956),(913,1134987379439861884),(914,1517771354580566092),(917,1535784104560877606),(918,262474420308376188456381071364),(920,1711554788598980716),(922,463926292795129878),(924,3449175),(926,1535796200598241340),(930,1143994578694602878),(931,963850593599782998),(937,21542739985),(938,819735405523927094),(941,229255422976068),(942,3449189),(943,3481957),(946,9445872504003465158832),(948,3449191),(949,3481959),(953,1148538315999994054),(957,1035908187637710950),(960,1008886589873487968),(961,1860053722890649650),(962,810728206269186100),(963,657604719426961424),(964,77682671420237203461447816),(967,3121529),(968,1071984270167023814),(972,15385971725539402489897),(973,1031448572636463213),(975,3121193),(976,8120664112),(980,3481897),(981,1121499673590669445),(986,27985420348),(990,15385039458423552778281),(1000,127006881996969),(1001,138548934582325),(1005,6247244619348885847475057240096772),(1015,1153052362061512813),(1017,1121500773102297223),(1019,140204712976574),(1021,762603102947862041928107630598),(1022,1117012568181407864),(1023,824258248953725061),(1025,1040449722765156487),(1027,2531410),(1029,1040432680737775752),(1031,1035946675980648595),(1033,8560329705973257527465),(1034,1148557009912176828),(1036,9408974512256620175567),(1038,5192923327529963504891684208263325),(1042,1724912745834758166),(1053,633901773121805018081938186396),(1063,623977397139857511869121265812),(1073,9445804950009323200717),(1074,76169189653278907144831124),(1075,66524480446514),(1076,66524480462901),(1077,631420148985217471730276384918),(1078,8120680508),(1079,1116972980930379896),(1080,1035926876180766772),(1081,14648255077280829849604),(1117,1540287703718486098),(1118,2892057),(1119,828761848849604741),(1120,855785096552554646),(1121,6936804533563372576901),(1122,1720444885033271358),(1123,188022797295638),(1124,1711554783766782029),(1125,1720444882952806462),(1126,3416421),(1127,423386198426435592),(1128,169328817659957),(1129,9408812373322977894598),(1130,3383639),(1131,188570942341128),(1132,3383607),(1133,1148536114828992690),(1134,34088551882774),(1135,3416445),(1136,563017030140936252),(1137,572025879401341022),(1138,4612235513113774637133),(1139,7564052382712138514580),(1140,1071984270166614182),(1141,18791194679),(1142,1153061708313116883),(1143,463918595878346793),(1144,572008833413939222),(1145,12655038443398636167190),(1146,1044961022799618212),(1147,1540282755446104086),(1148,1148557009912430812),(1149,2785367),(1150,3383679),(1151,3137917),(1152,169328347856925),(1153,1035932930072174726),(1154,71334740735372763992096820),(1155,1067452076055625780),(1156,1612349146651205702),(1157,3137657),(1158,6912925718),(1159,270245118056046618),(1160,25568968752),(1161,1580821749363753036),(1162,140204712886460),(1163,436900846740586518),(1164,572024230268117086),(1165,210562987049040),(1166,23019012164),(1167,77380661348783180349800610),(1168,3121461),(1169,2941271),(1170,140204444541154),(1171,1148519072331514006),(1172,1603336998251692068),(1173,1148519072331612310),(1174,3416405),(1175,2892117),(1176,1139538264443338948),(1177,3514721),(1178,436900846270660656),(1179,34088887427122),(1180,169878707732528),(1181,1121520016703504534),(1182,115465033918161135642271766),(1183,20737433680),(1184,1153061709319864508),(1185,6863004042621361627236),(1186,1720444884831944759),(1187,9335174023513095176360),(1188,3137857),(1189,1148557008301686972),(1190,68727664689212),(1191,940944446718709452740841930796),(1192,279253416822571046),(1193,621503028255454755554388623508),(1194,169328482099236),(1195,1153060608197492924),(1196,8120967248),(1197,32039854985043497118449708),(1198,1148549309102653602),(1199,846777897163399315),(1200,6936804533563641110676),(1201,1153060609606778941),(1202,3088693),(1203,9187523506980571766953),(1204,66524144902180),(1205,27918082128),(1206,139653278580805),(1207,1153060607526084765),(1208,21476401200),(1209,1153061708313157822),(1210,3416373),(1211,1153060607593390268),(1212,1153060606586618013),(1213,2793781),(1214,369332556396904484),(1215,2924885),(1216,14020088505353086992444),(1217,454917443937665060),(1218,6510215236),(1219,7010591510958125162646),(1220,25703202864),(1221,3514709),(1222,1153058409375244457),(1223,1153060607593250925),(1224,3449209),(1225,13134545706772720951337),(1226,98966516506685),(1227,8120680496),(1228,991314),(1229,8120844356),(1230,8120885316),(1231,1013428677844189334),(1232,3383655),(1233,1720444883154198590),(1234,9445872507302470000848),(1235,950360688727212182),(1236,1139534415481462938),(1237,77380587521269540660576461),(1238,22817570867),(1239,70126220762169645747732615),(1240,9445872513899069612189),(1241,8191340745016902598798),(1242,1144045712428294318),(1243,2793593),(1244,115465033918152339079282710),(1245,2891858),(1246,71333560125763489279221905),(1247,1860016886029533206),(1248,68727665008700),(1249,169882936098876),(1250,21476286524),(1251,1396185707164614694),(1252,69827377479740),(1253,9445872502354197520541),(1254,68727664451613),(1255,2629929),(1256,1017933926403367090),(1257,169330361204789),(1258,1724930340168548422),(1259,3449161),(1260,53331683213320),(1261,53331683229704),(1262,436900846270726152),(1263,1153061709319880926),(1264,3137847),(1265,38387896201690914952200230),(1266,3911083585281550499844),(1267,208923115102330),(1268,9335106447525834768546),(1269,8449437548707872874653),(1270,2793753),(1271,229256563998780),(1272,563017030140821564),(1273,14021128846212858257453),(1274,828762948898160788),(1275,12618144956902162448454),(1276,2793801),(1277,1024053),(1278,571987392601653286),(1279,118209647976595),(1280,175934544527408),(1281,175930383720496),(1282,108210298332287599078989862),(1283,1396149973036736550),(1284,9335106447525364908189),(1285,8634058124478226407589),(1286,572024229395677246),(1287,76774980719648480066453646),(1288,77682228711867142764789896),(1289,23623114831),(1290,1265559329550417942),(1291,1121496924677243028),(1292,1603340847750471748),(1293,70728949673533180319285396),(1294,47834259308599),(1295,1126024165750956215),(1296,98967321813032),(1297,193536865796193),(1298,3121495),(1299,3514711),(1300,76169374120719644240347284),(1301,8633900483645847994530),(1302,436900846740586566),(1303,208915733127276),(1304,1396185707164639270),(1305,1139534965237235890),(1306,1153058409375596758),(1307,169333179736117),(1308,22884917342),(1309,8191210155471317213334),(1310,2924873),(1311,68727664525341),(1312,77380034150470326601253037),(1313,15034163287),(1314,4685896380920115945494),(1315,66525017374773),(1316,53330340814865),(1317,833265998501306502),(1318,68727664730172),(1319,1148555905367113890),(1320,563017030878871612),(1321,563017030878797872),(1322,1153058409375260853),(1323,563017029469511709),(1324,2793480),(1325,1153052362061488304),(1326,3407880),(1327,1040454673789214919),(1328,3137544),(1329,4161085457),(1330,4026925064),(1331,120411020517526),(1332,180325276237865),(1333,1157562005512503348),(1334,2785381),(1335,186932279033910),(1336,22817841234),(1337,5839044663),(1338,3121493),(1339,8560320698771720609914),(1340,208930027315260),(1341,3514469),(1342,3121253),(1343,162730942472230),(1344,43985163288584),(1345,572010484829143110),(1346,69825498636358),(1347,2293801),(1348,2785331),(1349,69827377643580),(1350,1153052362330144849),(1351,1531393202660483108),(1352,3547447),(1353,68727664902226),(1354,208930027315308),(1355,1017933926738911410),(1356,3407913),(1357,9371909852130196578344),(1358,180324605132841),(1359,27649876076),(1360,125356405727284),(1361,28186517598),(1362,1711436586065436741),(1363,945824577910286286126261583916),(1364,7674638256168252850309),(1365,68726724984880),(1366,2293911),(1367,1153061709319880894),(1368,2293765),(1369,2793513),(1370,125356539945014),(1371,141303956201598),(1372,3416146),(1373,21476286526),(1374,22079488068),(1375,229256563556412),(1376,77380587498728999045275796),(1377,15302434981),(1378,53331683229764),(1379,7010591510958326538409),(1380,846777897297813668),(1381,1017928977325973682),(1382,20871036936),(1383,141303955308668),(1384,67103352927916547201744948),(1385,5369266184),(1386,1148538865957093533),(1387,18790817809),(1388,66525822763076),(1389,1139538264443338916),(1390,2531609),(1391,2924841),(1392,38387490413869084560539692),(1393,828761849185280148),(1394,14094843766013774299198),(1395,1540314091997552710),(1396,1860056471401062438),(1397,1121499673590669476),(1398,18858098736),(1399,9224227824150620029085),(1400,11275468809),(1401,18858385488),(1402,6510215176),(1403,1121500773102297238),(1404,9335097462319832473764),(1405,22818627666),(1406,139104932921560),(1407,18858262596),(1408,279253416017051656),(1409,680077632284704776),(1410,1612349146651058246),(1411,162730472685604),(1412,27985068100),(1413,1148555359906676919),(1414,238047824592932),(1415,1148554806459539606),(1416,671766),(1417,886454532439467932373360123940),(1418,14564376673),(1419,14563418199),(1420,1396146124611698710),(1421,103374594950228148538884118),(1422,18790817814),(1423,69827377463351),(1424,1139547608681193629),(1425,1711436586065690677),(1426,113260906021007),(1427,117661570228391),(1428,235303877443637),(1429,3579091736498750930966),(1430,7674624745369370738828),(1431,2629673),(1432,999903581619470359),(1433,3416165),(1434,53332622835720),(1435,828762948695810071),(1436,9335174028461703037104),(1437,38085074455495893823635532),(1438,175925887311889),(1439,14093884498192760496183),(1440,15237506057473788264470),(1441,1153058408905760952),(1442,1153061709118554337),(1443,7674638264415596716168),(1444,3137895),(1445,999917328870719511),(1446,136904701649080),(1447,1044962122512515238),(1448,1121523316177813670),(1449,45085346005000),(1450,3121509),(1451,1013430327178879174),(1452,972895730301067411),(1453,9150553435095270719608),(1454,2809938),(1455,6308945942),(1456,1153061709118447806),(1457,33249260460539738727956502),(1458,1531349229711802420),(1459,896317493198864519),(1460,196267523735560),(1461,8781695141208057634985),(1462,108211478892378172974219302),(1463,136351858475049),(1464,569516195697485668369336287366),(1465,77380661420841873899577478),(1466,486444291670556740),(1467,1531349229711843380),(1468,9445746394417134698656),(1469,9445746394417134690464),(1470,77379554463061318959366301),(1471,1121523316177961144),(1472,828762948696006679),(1473,69827377963068),(1474,108211478892374323542409238),(1475,66526292525078),(1476,131406002446470),(1477,66526762426390),(1478,572025880273731646),(1479,1153060609606852796),(1480,1022420481855627428),(1481,1022418282630906004),(1482,9408852906269715513494),(1483,127008962560166),(1484,8523224525002509566087),(1485,3800421126440300625942),(1486,1873557925038669862),(1487,8191210148874247389329),(1488,9408902454111483855017),(1489,1135011021691650204),(1490,8449437547608159715461),(1491,1076461478293684399),(1492,77380661434325732129390767),(1493,828762948898250902),(1494,5132071146352543551689834926194838),(1495,1612349146651205670),(1496,9408852906269715611798),(1497,45084674916360),(1498,1017928977191755954),(1499,828762948696850495),(1500,631420148985217473379543826582),(1501,8301827554674377588872),(1502,66497856797758229383905413),(1503,1612345298226036774),(1504,1612345298226176038),(1505,1139540462862303355),(1506,208915733127228),(1507,8781650092566125265041),(1508,5192928284428055190603983178080418),(1509,70126220951341722831732870),(1510,8338788611661828890771),(1511,85771907383431),(1512,10470203527),(1513,1387164214124494853),(1514,945856013818933400168695578686),(1515,1720444885033402430),(1516,1135007172124975158),(1517,9445881505702812680354),(1518,1135033560404377661),(1519,1130533264211607716),(1520,77380587570812985120686244),(1521,77380661348778229326250146),(1522,138553766936645),(1523,1148544913740587177),(1524,1720444882952609847),(1525,1153061709319880919),(1526,846777897163571333),(1527,1765480330611507246),(1528,2302020),(1529,557064),(1530,1603372183831986244),(1531,3416132),(1532,968389378672681031),(1533,229252738285621),(1534,1153061709319749822),(1535,633901773084911518939671339176),(1536,1787959290917740548),(1537,18790932499),(1538,1535794549719973938),(1539,25703489630),(1540,69825498669118),(1541,1396149973036482579),(1542,170428463505427),(1543,3088681),(1544,193522570109019),(1545,1153061709319692478),(1546,69825498693694),(1547,1396161518378606614),(1548,1153060607593251003),(1549,9445872513899875115196),(1550,62870636594536924620849285),(1551,14094708658021262041135),(1552,180326685605896),(1553,180326685605929),(1554,1144034165945630846),(1555,1153058409173942441),(1556,3137817),(1557,208924121587772),(1558,25502392427),(1559,7707627648060377677519267037806652),(1560,208923115102268),(1561,25502392379),(1562,1720444884831576111),(1563,9150431836806961201300),(1564,1153061709319749815),(1565,4575283472122610548780),(1566,22817841243),(1567,1333156202162733064),(1568,140204713033950),(1569,3547177),(1570,991273),(1571,140204712902846),(1572,1612345296145506342),(1573,9298127387684947132540),(1574,1396146124343336982),(1575,15385134053259932745778),(1576,55531176329224),(1577,1711543788650332205),(1578,10773389459995748507652),(1579,229256563826765),(1580,1148557009174143198),(1581,2293777),(1582,9408852909568585629841),(1583,1612345298024325127),(1584,13209309965288424849455),(1585,18790817797),(1586,2924665),(1587,544994935452770340),(1588,12544263407213568114692),(1589,1612345298024915023),(1590,991254),(1591,8120352776),(1592,1148557009912258735),(1593,1153061709319692471),(1594,1135029716073300092),(1595,9445881511203122577584),(1596,1603340847884836932),(1597,210015244607582),(1598,7748194937404919201578057411706924),(1599,21476384830),(1600,14094897809210108289103),(1601,22817202195),(1602,175930384293947),(1603,1004420926618452022),(1604,108312969494662),(1605,180326417072145),(1606,1026940575633997924),(1607,114861382656092462492778540),(1608,1148555359436914878),(1609,1265537886321950728),(1610,26391030824968),(1611,3088713),(1612,1148545463832068262),(1613,14094897809208564785231),(1614,1720480069539807326),(1615,968378385771675814),(1616,3088392),(1617,991240),(1618,229254953050189),(1619,1148548761762906235),(1620,14093884496543492988990),(1621,195720251220036),(1622,1153061709319774415),(1623,544996034964373542),(1624,2941049),(1625,1153061709319471277),(1626,9408979016955356160162),(1627,932341890627543180),(1628,32947139744651717431099436),(1629,1837529677708247086),(1630,76471494859125663271723153),(1631,23689609224),(1632,14905446625006944854050),(1633,1044962122311065775),(1634,140204712566957),(1635,981902380337037398),(1636,238052791263291),(1637,572024229194088508),(1638,8523849787),(1639,279249567927812104),(1640,827400),(1641,827433),(1642,16644866089),(1643,1148557009912430780),(1644,1148548762098712766),(1645,77078356106898277798420642),(1646,29058646076),(1647,4161241096),(1648,22817841157),(1649,22817759300),(1650,4161241110),(1651,12818784304),(1652,1860056472475123774),(1653,9335169515514481582200),(1654,29058473989),(1655,626468995135826796303411855517),(1656,4706088538198292787914485678538886),(1657,1477236207812411397),(1658,10920936392636995239944),(1659,22818742340),(1660,5192923326925426808108076729073826),(1661,1153060608197230779),(1662,572025878663118910),(1663,1396172513025081391),(1664,1153058409375260841),(1665,75264155635147806638129303),(1666,1148536114828992693),(1667,1400689310483333182),(1668,70124486754712069675851909),(1669,633901773896631307477961785506),(1670,180333127974920),(1671,1603468391099170852),(1672,572025878663118908),(1673,9445795942808658747537),(1674,1148554809681100897),(1675,77380661366798129219485894),(1676,2941239),(1677,3514409),(1678,2433065),(1679,9445881505701806047394),(1680,1122425),(1681,14942434715138039472204),(1682,14610393321811267543116),(1683,187471430713385),(1684,216195324652470280),(1685,229264080019524),(1686,9408965499558397796542),(1687,193520556679185),(1688,103366442524835),(1689,1121523865061089449),(1690,999917328869679127),(1691,70126220933327874010955926),(1692,279256165937201174),(1693,70126220951332925597876358),(1694,6510329938),(1695,1860056473280561214),(1696,9445872504002324045969),(1697,69823657410009289765077124),(1698,1720444885033402462),(1699,633902377916819282314099179665),(1700,53332622835753),(1701,140204444549336),(1702,936844940499099788),(1703,17114833071),(1704,125358687567913),(1705,1585447395251576900),(1706,8412548563055132721192),(1707,187470759501860),(1708,421967749342139651675154547735692981714948),(1709,1612345298024800335),(1710,18791145541),(1711,68727597301805),(1712,8120967262),(1713,7708202091532975303930775779901478),(1714,68727597588540),(1715,153937064288278),(1716,9408961004756541432034),(1717,1603350193599430733),(1718,131407076188294),(1719,175930383761463),(1720,2891844),(1721,1139547610023657656),(1722,1148554809278390456),(1723,991319),(1724,1139548160517742812),(1725,1153060609606852828),(1726,991300),(1727,991333),(1728,180326685523976),(1729,3800466180030908203016),(1730,139104932790456),(1731,616563962372835026019701407841),(1732,65289927250955564112724118),(1733,77380587633867218932375588),(1734,62870636653085369849487496),(1735,139104932528297),(1736,1044961022799421613),(1737,227055460081686),(1738,1126026365982359730),(1739,9187550532977523703905),(1740,1062977070912282788),(1741,140754200338616),(1742,140204444524728),(1743,1121526065091354820),(1744,824251100920053800),(1745,6678478045741919027240),(1746,139104932896952),(1747,1860043277731553318),(1748,1035923583082487959),(1749,1121527164602982497),(1750,1153058409308528824),(1751,4575283472122610548773),(1752,1319612970976264268),(1753,2150158270771006055183735801028612),(1754,1544791303614152742),(1755,56631627497508),(1756,1035925232349929606),(1757,1616862093402554430),(1758,8449437547608159789189),(1759,53332421566486),(1760,208928685137965),(1761,572025880273862718),(1762,22817792091),(1763,463926292795392041),(1764,1540278906820018231),(1765,9445872497405053149372),(1766,115457101791187840623108118),(1767,1126026915805282482),(1768,557078),(1769,69827377422365),(1770,3547158),(1771,12655038445049581330454),(1772,193522570109015),(1773,369332556866691122),(1774,1153061707239112879),(1775,8302034753247350751377),(1776,1153058408301519029),(1777,9335065933273747423377),(1778,69827377479709),(1779,1153061709118496990),(1780,66525151657992),(1781,9445881514501254799550),(1782,1153061707440578750),(1783,53330877489160),(1784,70126147164355531113824388),(1785,140754602811582),(1786,544996034964373574),(1787,557097),(1788,140754199945385),(1789,972895731106570390),(1790,1148557009912316094),(1791,69823552258103),(1792,3726683693039764258852),(1793,9445804950007712161961),(1794,1544804499565822007),(1795,197367035363369),(1796,140754200355032),(1797,1720444884832075831),(1798,1153058409308528856),(1799,34088082022438),(1800,1148554809748234456),(1801,9445746397715736690833),(1802,999917878962176135),(1803,999917878962151559),(1804,9445872484759528251524),(1805,136904768757975),(1806,8560320698774405283972),(1807,9445746397716005191837),(1808,1396185707164614678),(1809,1396185707164639254),(1810,71335183677961894706487477),(1811,14832672933),(1812,188022327394323),(1813,18790662161),(1814,1130525566757953671),(1815,9445804952206936891567),(1816,1044962122512498852),(1817,1441221703773904944),(1818,169328482099229),(1819,1387177408264028189),(1820,1400686560898859058),(1821,1396185709312139317),(1822,9445881507353825247377),(1823,999919528296767623),(1824,1121523315305283753),(1825,188023401275411),(1826,4685968444013859700798),(1827,7563957791726800871560),(1828,22884302856),(1829,140754199961769),(1830,1153051262549876912),(1831,12684566590),(1832,9445795942808591663279),(1833,9445881511201579065520),(1834,999919528296767638),(1835,1148518522240155798),(1836,1148533915738488982),(1837,11806740463773598007344),(1838,1139536614907412668),(1839,140204712960220),(1840,1148557009912266936),(1841,140204444549304),(1842,126457663250599),(1843,8523224525002509721750),(1844,139104932913336),(1845,77380403053828803833544864),(1846,846777347407683732),(1847,1031424932129874068),(1848,175930249560117),(1849,77077654891907956163715217),(1850,1153061709118423223),(1851,6912925751),(1852,8389099571),(1853,887308094182588581),(1854,584377824689863841435209760933),(1855,108210298300736012535848998),(1856,886453927976544622506294968326),(1857,1040457421293019305),(1858,572025879535558750),(1859,633902378470239620021729198242),(1860,1860038328989499447),(1861,633901773896631326170330546338),(1862,1612349146651181143),(1863,195719848542244),(1864,1237113),(1865,136904298913976),(1866,1148554809748234424),(1867,828762948495523990),(1868,1612349146651205719),(1869,9335097462319832539309),(1870,828762948495548566),(1871,563017030140936221),(1872,136904701649111),(1873,1031436478075805861),(1874,153937466810376),(1875,1148557008368713906),(1876,57128534157826009028796549),(1877,15906414724),(1878,77077802650529023699435670),(1879,1130525566757953686),(1880,1153060607593193645),(1881,1540282755446358035),(1882,38085074460002242498510924),(1883,1540287703248683030),(1884,999919528229519510),(1885,1878069772278186061),(1886,14315123789751604518916),(1887,9408965504507206680751),(1888,1148557009912447198),(1889,9335178530961348853917),(1890,9408852905719624155286),(1891,9445746397714998100125),(1892,208915598884909),(1893,999917878961823879),(1894,1040455223477985427),(1895,314468810017979606455237853228),(1896,169328817692725),(1897,1148557008301703351),(1898,66527702065220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe2660c1051981 0x41460042f9820a 0x35660828d589803 0x1702082c1050fb5) (w 0x34ca3edc23907de 0x197c7254ed78a86 0x19d4359818a9db3 0x3b7633a86ca9db7)) (q (w 0x14aa76fc8e90559 0x3b8627a81950a6e 0x16ea771c5cb0a35 0x33743d94ee58b32) (w 0x55c33a86a899bb 0x3ba6725885e9dcf 0x62636386b10311 0x3bae4308ec110bd))) (q (q (w 0x3052776c44b1ae5 0x3145af4eef8922 0x2400787809de3 0xe5a779c88b0026) (w 0xc546604ef58cee 0x110a77bc33b0682 0x372a77cc41701a2 0x182c23f4dcb877e)) (q (w 0x256a77dc62b0c62 0x188430186010aba 0x940e74efd9382 0x17543144eff83aa) (w 0x295c2e386e09e03 0x70609f81c08dc3 0xc2252bcb6909f5 0xc8a0f2c1dd03ca)))) (q (q (q (w 0xacc564432383b6 0x65c1bd852c96d3 0x123c245871a9e07 0x160610d85809e0b) (w 0xaac515c18d1455 0x21aa783c2b7055e 0x1942435c2af1456 0xd3477a4a2b864e)) (q (w 0x95406282949e13 0x154c2ac862a9e17 0x140c09b85049e1b 0x3c3e2ab8553073e) (w 0xa92788c1790a55 0x142c44b4f138086 0x3c5e299852a9e2b 0x3c66295804d0a51))) (q (q (w 0x14c278dc5570aaa 0x155c2aa819f16ce 0x177405586f89e3b 0x155c2ac8bed0506) (w 0x179c60781b49e3f 0x3c3678688ae981f 0x18ea790c181140d 0x172c7464f2395c2)) (q (w 0xaa46d482aa9e4b 0x371e1a98dc69b53 0x3c9e2ab85550a51 0x20c4607c067181d) (w 0x15542958179032a 0xd8c5734f298aae 0xbc1af4ae78562 0x141473d85029e57))))) (q (q (q (q (w 0x155c2a981e31cf7 0x199420285b69e5b 0x15546cb8f2f9116 0x1772798c5570aa6) (w 0x155c2ac8f338812 0x22ac11c8f289e6b 0x6840f182511e62 0x155c29581e71e36)) (q (w 0xc6c4cb4f298aaa 0xd4c78a4f3190b6 0x23c278ac5530696 0x10ca478c491018a) (w 0x303a79bc4911bae 0x12a47094c0f82f2 0x1c4c1a98a9c9c27 0x20c41b185e90f2a))) (q (q (w 0x14e44558533112e 0x303c2984f399e52 0x8e42ab85551e72 0x3ca429c88ab1062) (w 0xb841768f0c981f 0x3ca61e88ef49e1b 0x141279cc53b181d 0x7ac0f388971286)) (q (w 0x2daa4a1c5570aa6 0x3cc45b5c5570aaa 0x3ce46cb88ab1166 0x222c11c85570aaa) (w 0x2a443414f31981e 0x1794341c7970f16 0x3cc467386509e77 0x222c79c8d971156)))) (q (q (q (w 0x8e42ab85550ab2 0x3cf660b8dc89e63 0x23543cb8a91018a 0x3b0c3f34f3f8f16) (w 0xb8417682eb115e 0x22ca761c3390fcf 0x1564189831b0ca2 0x8e44cb4f418aaa)) (q (w 0x112c1524f419e82 0x14a40df85f91e87 0x22ac29e852b1e36 0x155c1d285551e82) (w 0x110a78dcf31181e 0x35c42d4f41934e 0x1f9c5fd4f459e36 0x211c2f083530f1a))) (q (q (w 0x15647a28e6704c2 0x225c0e58f310aa6 0x14f445585551dc2 0x303c78d885b16d6) (w 0x211c3828ec28fcf 0xabc13087970626 0xa940258f1d0bc2 0x14f40e588ab0fce)) (q (w 0x216c0ca8b6b0a62 0x15542ac8f311e36 0x8e42ab8553074a 0x191c78647e7981e) (w 0x211c31e88b30672 0x399c15782610626 0x1f9c2448c0f0472 0x3b0c062885a9d87)))))) (q (q (q (q (q (w 0x23f421684330b8a 0x1e5c3c5870511aa 0x14f40e588ab0bc2 0x10fc1b18489181e) (w 0xdec43e804d0fce 0x155c2aa804d0a56 0x3c6e25d87e69d87 0x3c6c459831b1e75)) (q (w 0x14ac0bc87e70912 0x22aa78dc5550aae 0x6fc78d8f1d8bf2 0x155c2aa8f390a56) (w 0x3c6e3f38439181e 0x72c4558ce7055d 0x216c0ca8b6b0a7a 0x10fc76182a51e36))) (q (q (w 0x1f9c6078239074a 0x155479c852e8fcf 0x339c0e1852899cf 0x1f9c60785570aaa) (w 0x303e11c8a028fcf 0x225a673c7970e0a 0x3c6e7878ec39afe 0x17843cb87051389)) (q (w 0x3cc62158298938b 0x23aa79cc0bb1d6d 0x17843cb8f3b8d2e 0x7e40ff84fc9e8b) (w 0x3d1e06288dc89fb 0x216c42384bb10fa 0x2abc680898d0626 0x3d262aa8ec10ca6)))) (q (q (q (w 0x24cc7a5c4890989 0xc4c17683390e06 0x26343258649108e 0x22bc11c85550ab2) (w 0x22ac7a6c6591e92 0x196c5a24f4f9e36 0x15542ac8f4f1116 0x34025a2cf1b1156)) (q (w 0x3d3e78d88ab0cca 0xd4c1c486651519 0x1b7c78588471286 0x372439f873b1522) (w 0xda47a7885b0636 0x1554225887d0816 0x22cc78d88ab0aa6 0x250e3f388a1168a))) (q (q (w 0x2a36645824f0f91 0xcfc37f89d706a6 0x225a7a7c31b0472 0x222c7a78f519e1e) (w 0x1bfc4eb8a8c9e9f 0x3d4e06b82ae951b 0xd4c546833f0626 0x8e42268f0f112e)) (q (w 0x22cc7a7885b056e 0x222c78d88ab168a 0xba436649439286 0x19944454a8d85c6) (w 0x3d5e5e98d589eab 0x2f40c288d912ea 0x1bec37e82e305d2 0xcfc49b88dd13fa))))) (q (q (q (q (w 0x1f9c45082390a92 0x1414423889704aa 0x154c2fc81c70572 0x34cc42d831b0aae) (w 0x22ac5a288b31286 0x39e460241c79e36 0x88a4a1c2f3083e 0x17cc332888b11e2)) (q (w 0x20c414582390576 0x1cb2478cf0f0bf2 0x53c0d8825704b2 0x157c4ba86bb04e2) (w 0xd0452986fd0dfe 0x225c2ff82ed029a 0x152432f8f2d115e 0x20c43f388a10472))) (q (q (w 0x216c15a85f3108e 0x53e0e385f911e2 0x325235dc66f1a49 0x3cb40338897029a) (w 0x20c411c82b5108e 0x60418d8e0e91e3 0x228411c88f110b6 0x360a478c8310fce)) (q (w 0x1ef43864b458922 0x308c1a9884705da 0x1bcc44b8223115e 0x1f9c4508b451e1e) (w 0x27ec42347bd80ce 0x290c7878223168b 0xfbc2db865f115e 0x23c42a985550f7a)))) (q (q (q (w 0x71c0a78831097e 0x9442a985551e5e 0x53e0f381e3038e 0x2a440c08c49138d) (w 0x1ef63c589a10f2e 0xb9c478c2f112b5 0x264e1a98992980b 0x71c624cc451061)) (q (w 0x53e0a788ab1b07 0x39e618980bb0561 0x1554202865d0b6d 0xda45b64f1b8aa6) (w 0x2db425d887c96db 0xdc40648b8496db 0x216c0c08b6c8193 0x23543f388a10912))) (q (q (w 0x24d25b6c32f1342 0x16dc189848907de 0x22ac32c864b0c92 0x22cc78d888b1b06) (w 0x78c0e38251029e 0x154c0f385550ab2 0x2db437d414f8472 0x19241898239067e)) (q (w 0x71e2aa85590c96 0x25c42aa85590c95 0x8e42f487970e0a 0x24d42a288aa926b) (w 0x16cc0a781c71062 0x180430c41c7829e 0x2db617687a0926b 0x264a5c2c32f16c1))))))) (q (q (q (q (q (q (w 0x5340db86b9119a 0x360e66988969327 0x3c6e0a7853f1062 0x1f9c45082391325) (w 0x264e033853f112e 0x3c6a4cfc0bb133d 0x216a78dc14f0a8a 0x3cb6189831b1ea6)) (q (w 0x3cbe06b89a70891 0x17a40e38ce71165 0x2b82673cf1b1156 0xb9c6e18ebb1b8a) (w 0x102431588af0bfe 0x1f9c45085530ab2 0x71c4598f1b1156 0x3d4e0fc82e1125a))) (q (q (w 0x3d4c7acc067036d 0xbb442382610bba 0x151c5c788af171a 0x216c3f385570ab2) (w 0x20c4360878d19ce 0xce4170814f0b66 0x22cc78d88ab0472 0x151e3cb8705038e)) (q (w 0xac47a9c2610581 0x151c1898f2d01ae 0x216c0e388b31e36 0x3cb419f454799ce) (w 0x1e5c38285470396 0x71c459814f0472 0x72e78d88ab0bc6 0x8e479a8f391cb5)))) (q (q (q (w 0x1e5c38287e71142 0x21f42f4878b11aa 0x151e78d88ab0396 0x1792673c44f09d9) (w 0x22ac45083691e7e 0x1f9c0e58f1b10fa 0x22cc2a3885b0636 0x2a447984547838e)) (q (w 0xc6c3cb87bd0d06 0x3c3413946838302 0x1b9c42d8261108e 0x16cc2f487970d06) (w 0x1f9c450814f1062 0x71c4598f1b1156 0x151c12981cb10fa 0x3c6c4e288aa8d07))) (q (q (w 0x216c7678310938b 0x22bc13082e71ad6 0x3c3427e862b108e 0x3a642bf89c505c2) (w 0x16cc2a0889709e6 0x22842a985490ab2 0x151c0e5887d0fce 0x26843c688cd0d06)) (q (w 0x53c2f4878b11fa 0x71c4598f1b1156 0x71e366877e829f 0xc0a2835f0a11) (w 0x70c41881a50362 0x155c2a9839f03ce 0x1b040a781790472 0x3c3c3f385e70f2e))))) (q (q (q (q (w 0x13f6599878c8397 0xc3a0e5c1cb1d85 0x2ac37c80b71db2 0x9845758a170bba) (w 0x79c2ac81e3034e 0x6e43f3855703d6 0x151e0a781cb1156 0xc00583050171)) (q (w 0x12ec08f45598a8e 0x2c7c06288b310fa 0xc3c08381030d22 0x7ac0f18559115e) (w 0x216c02280490472 0xb840a785470326 0x21f40628b9a8207 0x5e43f388a11686))) (q (q (w 0x22ac74a88b30636 0x216c0df81c30396 0x19940a785470326 0x2542083c1cb1156) (w 0x64c42d81790472 0x40c14082530a8e 0x40e0a781bf0372 0x40c18d8f4d1165)) (q (w 0x222c2a3819310b6 0x22ac0a781c3020e 0x27f455b41038396 0x64c42d81790472) (w 0xa144c682530a8e 0x70c0dc81bf0206 0x40e0e588ab029e 0x6fc0e585f51155)))) (q (q (q (w 0x22ba083c14f0386 0x40c42389fb1db2 0x3d3c42d81cb1156 0x22ac0a781c30896) (w 0x27ec45741b98396 0x6e44598f4903d7 0x53c0e181cb1156 0x22ca0dcc103108e)) (q (w 0x24b47a4874d1bb2 0x70c4fd841f115e 0x211c0e588ab029e 0x6e443e840b0206) (w 0x41c0e588ab1eaa 0x70c0e58f1c8207 0x40e081814f037e 0x20c40e589931155))) (q (q (w 0x3c544c241078206 0x16dc1f784051116 0x5bc12885530aaa 0x79c0d2800304de) (w 0x78c08187e7029e 0x197c0f54107820e 0x41e0e588ab020e 0x20c40bc82391c1d)) (q (w 0x211c0d187f30626 0x6940e588ab020e 0x1f9c0a781e70206 0x154c2aa85b90207) (w 0x23dc412863e820f 0x1244062831b1bae 0x68e32f8106829f 0x1aca0dcc659020d)))))) (q (q (q (q (q (w 0x3c8a0e1ce810cea 0x1fcc78f41cb9812 0xc4c18d885b04c2 0x2f146e082e10396) (w 0x1c1446f8c5711fa 0x132c3ab874d0e96 0x228466685bb07de 0x155c2a985551b2e)) (q (w 0x22bc45985ff0206 0x41c7aa81b90346 0x68c0f541cb9ea2 0x278a0e5c1cb108e) (w 0x375c79b88f70a22 0x31418d814f0922 0x78e67f8d58829f 0x216c418814f0445))) (q (q (w 0x17fc0e582b50572 0x365c45081a3115e 0x6e445985570aaa 0x68c45784f9168a) (w 0x41e0838f551ea2 0xe220a7c14504ed 0x20c20d1c4fb147a 0x14fc6c181070a8a)) (q (w 0x23dc4124107820e 0xc6c062831111e6 0x72e53a8a708373 0x53413841eb8c32) (w 0xd044e781b6861f 0x1566023837e8a8f 0x13ea2d9c44710f9 0xa4a341c4ff18aa)))) (q (q (q (w 0x15f431c469184b6 0x8dc43e46f98926 0x22aa11bc617020e 0x20c23f3c10712b2) (w 0xfbc3f34825950e 0x40c2a985550b76 0x27cc2e78efc8fcf 0x15242a0889709e6)) (q (w 0x26843c688df119a 0x8643ca89330f16 0x1c1417683410676 0x41c45585e50f2e) (w 0x17943cb8697104a 0x1312479c1071156 0x160c3bc86c90916 0x8dc5e08e990442))) (q (q (w 0x225c2798d6b0b9e 0x199c31985490a82 0x1e344668617097e 0x1e54499878b1342) (w 0x211c08388ab0bca 0x1a5c3f388f3104a 0x41c45585e50f2e 0x1de61f78958846f)) (q (w 0x22ac08185531742 0x8dc4508c49020e 0x22ac30b84bf0cce 0xda42d94237820e) (w 0x283a2d9c38f06c6 0x31443e8f03011a 0x16cc4508b6b10b6 0x1f2403180e30176))))) (q (q (q (q (w 0x134c27184df080a 0x79c2aa85bb07de 0x40c2ab8553074a 0xd4c5fd408d8cba) (w 0x134e2af8db283cf 0x137e0838d7f1155 0xda420884950859 0x150426f889689c7)) (q (w 0x1e5c34b808d09bf 0x222c2f287950e26 0x22aa046c1071156 0x155e03381071946) (w 0x20c22d9c6730ee1 0x96400047e78aae 0x211e3968516904b 0x6da43ec6751981))) (q (q (w 0xfe20a4c149047a 0x2343f341b78e4a 0x137c418408d846e 0x155408185b90aae) (w 0x132a046c08d0aa6 0x2794538423787e6 0x17402a854909bf 0x300406f454981ca)) (q (w 0x173c11b85488aaf 0x24b43cb869709e6 0x24cc3c589a10f1a 0x41c45585e90f2a) (w 0x225c2a08f0e8a93 0x15433686d28e4b 0xe3c418c24300ba 0x30341b18c1f03e6)))) (q (q (q (w 0x3c9c047833f0676 0x216c1f784070636 0x228429d8b6b0b76 0x23f438987250a92) (w 0x1e2c3ca87051522 0xe7c2aa85e90f2e 0x6a40818553074a 0x198c44586551166)) (q (w 0xe7e08388ab115e 0x10143e480631841 0x132c44543a587de 0x1e543898933074a) (w 0x15041f788970bce 0x1f9c1cf85b90b7a 0x40c2a98555011a 0x181a046c1071156))) (q (q (w 0x320c0004103862e 0x19d21cfc035020f 0x19c1c843a580b6 0x1b1c0bf866e8a93) (w 0x2fc061867682ff 0x155617086308aa7 0xa92392c2b31181 0xc6c43647c98096)) (q (w 0xe401b8b1a8fcf 0x1b0c357485b818a 0x225e189833a9117 0x1b2a445c88b0315) (w 0x348c450c31d062e 0x22be59281249157 0x1fea459c40b1d75 0x30ea479c277028e)))))))) (q (q (q (q (q (q (q (w 0x170c28a48f79822 0x264e18c833e92a3 0x1452064c1870191 0xd7a4e2c21d044a) (w 0xd4c49449cf804e 0x2a24480492994e2 0x27ce373892d13c7 0x14e02980c301c1)) (q (w 0x2ff24fec4af1da5 0xdc42184a3d8cae 0x69253ac5530cee 0xcbc09280450462) (w 0x107255bc12b1cae 0x11e45604b2586b2 0x12bc55b4ac18cc6 0x2d0e1eb8d44956f))) (q (q (w 0x29c2059c0b50165 0x2dae4968b458816 0x2e6e197865d0c9d 0x29c25d0c55f0c35) (w 0x24b447d4c21925a 0x272e33189ca9893 0x180e3b88603129d 0x1084218838301c1)) (q (w 0x144414c494f8816 0x3336495884c98ab 0x125c2ff88b3072d 0x3b242b048b3892a) (w 0xba40a882769b07 0x2e861788ba09b67 0x383e2c98331155d 0x3bd2147c28f0f05)))) (q (q (q (w 0x2eb272dc35506ca 0x67c2964bad811a 0x17f464e82aa9d87 0x15442a78782993b) (w 0x51c17482768f07 0x3bd62b985089da7 0x1e42027c085009d 0x22b277ec5330b0a)) (q (w 0x1f82786cc2b05da 0x2f82787c88508f2 0x198c0a7c2e1029e 0x255a78ac5651cba) (w 0x396a0a7c565029e 0x82a72dc34d06d6 0x4fc15440298052 0xbd413b420b8282))) (q (q (w 0x161478b42f5828e 0x15c1c64f1789ea 0x198c41f436b86d6 0x3c762e885029e37) (w 0x316278fc66310a5 0x14cc2814f238b26 0x31e0638c0a9e4f 0x241c605c4f51e4d)) (q (w 0x7b2793c8411086 0x23450d41ed811a 0x28260468a089437 0xdf2387c08d0e1d) (w 0x23448f437d811a 0xb6e04682da923f 0x27a2193c08d064d 0x2345f149e9811a))))) (q (q (q (q (w 0x2f260468bc897c7 0x225dcc08d1771 0x2340074009811a 0x4e0468012801f) (w 0x32d266dc08d19b5 0x23467c4cb5811a 0x342e0468d0a99f3 0x3a2a6a3c08d1a8d)) (q (w 0x2347434e8b811a 0x2076046881c9d0f 0x33ba739c08d1ce5 0x2345054cef811a) (w 0x3c1e0468f069417 0x702515c08d1455 0x23443541c1811a 0x21ae1d684ca811b))) (q (q (w 0x2032796cc2d1159 0x4fc404881f1e2e 0x3cd600487849e63 0x1b2a79bc0d3055d) (w 0xd4c6554f398632 0x2400987549e93 0x3d3e00987229e9b 0x24009800f0ef5)) (q (w 0x3d562e886489ea3 0x4c79ac00f1e69 0x3d762b485049eb7 0xa127afc54102be) (w 0x142a7b0c141027a 0x15040af8f638ad2 0x236197808c9ecb 0x3d9e00480130e3d)))) (q (q (q (w 0x27a46eec3311bb9 0x3dae19881ec9ed3 0x19427b6c3bd0c51 0x25762ea826312ba) (w 0x10c27b7cc5f1d01 0x171c1384f718072 0x38c629b8e309ee7 0x3d3e004800f1e9d)) (q (w 0x3dd617182e90d95 0x27a27bbc2f30fa9 0x15942854f798b1a 0x3df627984fe9ef7) (w 0x3afa7b4cf69171d 0x11cc7794ebf8662 0x15b44bc86311eff 0x1f7c193858b1412))) (q (q (w 0x3e061968655100a 0x2582718c1631c61 0x258619683270e1e 0x2eba7c1c0bb1255) (w 0x92c0f64cb19962 0x27f44114f85848a 0x58c5b44f87906a 0xcac19281ec9f13)) (q (w 0x2e2e0628b8a9f17 0x18c27c6c15b16d1 0x8e44b84f8f8412 0x3d9e0078f6692e3) (w 0x399a7c8c00f1e99 0x38c44b64f9384c2 0x5142834f958696 0x3e6610e818a9f2f)))))) (q (q (q (q (q (w 0x7b27cdc1950551 0x3e2c4c34f9d85be 0x3e861818f9f93d2 0x210448385410b71) (w 0x3c261aa8f089f47 0x3e9606680d30f01 0x198c7d3c3fb09d5 0x3e2c51d81ec9f53)) (q (w 0x3eae61a83389477 0x3eb60a08e671019 0x35ec2a085651e39 0x3ebe0fc81569e3b) (w 0x3c227d8c27504e6 0x23f47054fb3892e 0x65428a889e9f6b 0x3ede2a7854d02f2))) (q (q (w 0x1cf620f82f70e79 0x213a736c70f1cd9 0x285c40b484f84c2 0x2b1a7dcc13d0fea) (w 0xa0c571870f1f16 0x3344374ac784c2 0x248c5e04fbb81a6 0x2f2c29649239d6e)) (q (w 0xe327dec53d1797 0x21c45b14fbf8e1a 0x14f405d81791086 0x15ec74a8ccd0552) (w 0xcbc326864f0baa 0x2b1c424884d0cb6 0x6347364b639f72 0x98445b89610552)))) (q (q (q (w 0x1cd45a688a692c3 0xaa405d832d113a 0x514387818d1756 0x39bc4b08a170506) (w 0x3a524b0cd7704c2 0x35dc5b14e6d8a86 0x150c2fc4b638816 0x248c22688411d2b)) (q (w 0x5e40ca8843084e 0x102c66682a90176 0x35dc424884d065e 0x19643264b6396c6) (w 0x21341978b630baa 0x35dc7dc8ac71092 0x3ee45634b638912 0xcac1544ac79aee))) (q (q (w 0x258448b8890999b 0x2eac15480bb065a 0x102c141870f031a 0x2b41a3496184c2) (w 0x17e27e0c4f70bba 0x3e327e1c44d0a8a 0x3e361958f8b0e1e 0x21bc0c98fbb055e)) (q (w 0x205c56380b5016e 0x26ec6ec4fc59aee 0x17fc4a149bb8816 0xa0c5718f9e9287) (w 0x228c2798943116a 0x205c1308fbb1f26 0x102c3ff8e6f1132 0x25324a1cd770fd2))))) (q (q (q (q (w 0x7324a6c5ff05e6 0x27a417e818d1f0a 0x205c1308fbb17da 0x35dc205894d116a) (w 0x2eb44c38f9c839b 0x2e40ad80a91f16 0x7347d08bed16d2 0x253445a881704c2)) (q (w 0x250c6bb840b0fd2 0x1ffc7dd40a99f8a 0x736130892b1aee 0x12244d087a51ac5) (w 0x107c5af87291316 0xb844f488b50fff 0x2fb46bb88170816 0x5e40c681951146))) (q (q (w 0x29c05c832f0552 0x24ac6bb82610176 0x2a445b8fc5039a 0xaa2054c2611aee) (w 0x984387818d1f1a 0x156c2848720839b 0x108430d834b06a6 0x3adc39b892d11be)) (q (w 0x1e045a6880d0816 0x50c00685ff1dde 0x73410583131036 0x2ec170830504fe) (w 0x1dea4a1c0b7016a 0x1c8415481951b6e 0x51420580d31f16 0x3e24698815b04c2)))) (q (q (q (w 0x2d405b894315d6 0x3e324a1c0a9158e 0x250c57b82ad027e 0x25824a1c0a904c2) (w 0x25866bb8fb916c6 0xaa42ee818d149d 0x3e2c3a28349068e 0x734575815b01a6)) (q (w 0x73605b80b504c2 0x73440f832f0415 0x2bac0ad8bb8839b 0x4fc0c9870f0e8a) (w 0x2dc0e68bab055a 0x9844a18961016a 0x297c15241cd8152 0x82e2fc852f0cc2))) (q (q (w 0x250e1308ae31f15 0x6340ca89531f81 0x250c3f982a912a7 0x39bc50b828302c2) (w 0x3e2a4a1c0a904c2 0x1f824b0c2a71d52 0x261e3f180bb1246 0x150c2858a1114a9)) (q (w 0x261e205894d130e 0x26ec44786651dd1 0x6340ca89e9130e 0xbc4b082a902f2) (w 0x2e43d581610046 0x9841458943014e 0x3d824a1c1cd0152 0x250c00880070172))))))) (q (q (q (q (q (q (w 0x19947254943839a 0x253477787df130f 0x261c4474a118816 0x1772508ca111376) (w 0x56c27b80ab175a 0x1eac5758f890172 0x4fc50d8a1113d2 0x2bdc5d582ad0626)) (q (w 0x2a413089431f26 0xd1c2ee4943839a 0x36dc4534a118692 0x17d25b1c89d158f) (w 0x2e9c5b1853d0416 0xaa4427832713d2 0xa0c737840b084e 0x285c0a2826115c6))) (q (q (w 0x9841418e6f12a6 0x2b1a105ca1702c2 0xb6c44e81d50a7a 0x64c01f82d1064e) (w 0x2b8c0a2820b0fe6 0x3ee47378a170506 0x82e1308d770816 0xb6e05389610171)) (q (w 0x2bac3a2815b064d 0x98415482db0f56 0x24343bd42db814e 0x254e48688a6909f) (w 0x10c403983650d0d 0x18841da86010402 0x23543d280f90c3a 0x1ca44c580630d46)))) (q (q (q (w 0x1f8c20f80dd0e66 0xb8420587ff0816 0x37448688a481bb 0x27a4427801712a6) (w 0x6340bc80a70176 0x82c16d82a7032a 0x37605481cd1286 0x65406e87ab109d)) (q (w 0x82c05380bb05b6 0x37605481cd1286 0x2e2153c0a7179d 0x29c15380dd000e) (w 0x250c0e680a90416 0xa0c4f48a2881bb 0x145410d81da8417 0x30cc16785c30d36))) (q (q (w 0x1e9419e80f70c3a 0x262c38286a31342 0x229c20f87330e52 0xc4c20587ed1172) (w 0x2fc4a942a783de 0x27a40f6832f054e 0x5e47c982e105a2 0x2bdc5d582ad027e)) (q (w 0x2f343a242a784c2 0x56c27b808d03da 0xa9c3d58aeb1f12 0xab409f81930416) (w 0x3747c98af71756 0x98405481cd1286 0x37603f81088153 0x7362a282451dfd))))) (q (q (q (q (w 0x1132105c987107d 0x3c4c0ea42a78cc2 0x8d41f281ed0496 0xabc29e88e91026) (w 0xb3e15682670bb2 0x2dda16dc9271099 0x29da343c8410e56 0x268428b85c309e2)) (q (w 0x194c425841f0e52 0x1a1c2a1815f1a02 0x35dc424840b10e2 0x26ec10546879086) (w 0xb6c0bc86868417 0x1fd448680bb011a 0x35dc424820b109a 0x213433f80a91086))) (q (q (w 0x35dc05488490416 0x2a629e85f4811b 0x2122105c15f15f1 0x35dc04682b70566) (w 0x6f60de8eb6811b 0x1baa16dc0630f95 0x231a343c40b1612 0x14aa3ffc4911c0a)) (q (w 0x11c43fe484f8b12 0x13a476383fb1287 0x3924210495389da 0x1ffe06287fe92c3) (w 0x32e0f68a4f0195 0x10844c3c9ed11d5 0x359c2654a298816 0x1cdc3a680c51b92)))) (q (q (q (w 0x2b1e1a98bf70d1e 0x107a571cdb51b91 0x2d8e2058987930e 0x3ea25b4c4ad0ff9) (w 0x163c2de4b77895a 0x2f364f48627048a 0x35dc5e7cb6310b9 0x359e25a87fc9ac7)) (q (w 0x36d62488dd7118d 0x358a6ecc3531451 0x198c6bd4d63811a 0x15942a085049c0b) (w 0x3ba611581249d53 0x1872777c3bf06bd 0x19942fd41cb8396 0x1c3c0654f138a8a))) (q (q (w 0x3e3675585048197 0x15ec2954f938a0e 0x24bc5384f9d8c76 0x358c3328df89f3f) (w 0x3e860bc81d29bf3 0x358c2138df91f85 0x14140178eaa9ac7 0x61c14d4df98a0e)) (q (w 0xc74462429b86e2 0x98c0ad81ec9d57 0x3ee638782830512 0x3ada6dac0c51b69) (w 0x235e421887111ae 0x1cd449181451f41 0x11dc00947358816 0x2d34421492388e2)))))) (q (q (q (q (q (w 0x3142a287351f43 0x35dc424808d1072 0x2d3446b47359ac6 0x31441f873500a2) (w 0x2104550808d1072 0x102c6b18d771092 0x20e42058841158e 0x22ca39acd63011a)) (q (w 0xa6c02e87370cee 0x102c42188d71d6e 0x6e434380c7018a 0x23441c8b4d0636) (w 0x35dc4248e6d109a 0x2a4460646879ac6 0x3adc14d873f1e12 0x1a1c7d080c50816))) (q (q (w 0xc6c0dc8497092a 0x213404688391096 0x1cd46bb88491cda 0x1cd42a186e91ac6) (w 0x358c6bb8849084e 0x358c6bb88491b1e 0x1a1e57680e28537 0x1942374c2b9179d)) (q (w 0x23437447358b2e 0x378a14dcd770536 0x18245b046e9825e 0x2345b188389167) (w 0x347c5f1408d8536 0x235e1fd8bcc8537 0x3162563c5431319 0x14dc6fc4aed8b22)))) (q (q (q (w 0x2f361b488a309ea 0x359a4a1c4771285 0x248c79a4bcf897a 0x18c3dc492388e2) (w 0x7b40e0884e9a3f 0xa526b1c5d10c1a 0x1cec548876b1e4a 0x3d6a6b3ceb70e7e)) (q (w 0x6f2736c46f08ea 0x3eaa0dec3530816 0x1540704f25863a 0x3e862bd852e9e6b) (w 0x10827d5c195059d 0x3d1a342cbe50d0a 0x27ec0464f478636 0x3f0e6bb88b51f83))) (q (q (w 0x235434a898b129d 0x253e46886dd0dca 0xaaa7dec1951f79 0x3e2c7834897912e) (w 0x3f161898d3e9e0f 0x253a00fc01f17f5 0x19947e1494f818a 0x6545e088a29f8f)) (q (w 0x27ec45a4fc982f2 0xabc32288e89f97 0x2eba322c1951cce 0xd4c5ba4dbb9b76) (w 0x191629e864496eb 0x1a127e6c97b1201 0x1a167e0840b0176 0x102c1a9891d1175))))) (q (q (q (q (w 0x22e47d58491114a 0x223c44d881b084e 0x3f0c15b8fc71f82 0x10ac28b46858d0a) (w 0x3f0c32c8684923b 0x3f3e4c3885e8d0b 0x1a167e0840b0d0a 0x1a142a18a431a65)) (q (w 0x1c8a342cfc71f86 0x33fa7e3c0cd01a6 0x1a147e74fd19522 0x1582342c40b1f82) (w 0xffc1af45b38b66 0x3f4e7e6841e9f9f 0x13ba7eac32b0561 0x1ff44a18fd787fe))) (q (q (w 0x254e4a984a3095a 0x217a7dec0d31f79 0x1a147e08e4b16c6 0x150c68046859f86) (w 0x387e2578e1e9f83 0x2a2403c40b100d 0x19fc43040a9856e 0x1ac47824fc390ae)) (q (w 0x4f409f81ce9e0b 0x3e861b18fa09fb3 0x1a3c39b8f7101c1 0x3a0c4514f718186) (w 0x3f6e2188eb706c6 0x35dc34286631119 0x3f7e610868e9fbb 0x3f742488655116d)))) (q (q (q (w 0x23ea7f0cd770d0a 0x28e67ee8fe11472 0x3f7623784750ff9 0xc4c73385d917a9) (w 0xd8c1b482af1146 0x268447e842d1f92 0xd4c210872911aa 0x3ce25eac8b70816)) (q (w 0x17447544f39862a 0x3f4c3f44fc99c0a 0x15cc4a04fe188f2 0x28247c28e509fc7) (w 0x3e1472642ff85fe 0x15042b282ff19f6 0x4ac227895285ff 0x35dc4468a39084e))) (q (q (w 0xffc22784ee92a7 0x2ddc25187fd09df 0xfec6734e4d9cd6 0x11bc23a87fd095a) (w 0x2972673c4271c9a 0xbac1a98bfb00c6 0x339c09687cb1c9b 0x2344468a390d0a)) (q (w 0x339e6bb89530fd2 0x1764133884f03d9 0x34f2735cf8b0562 0x26ec45b8c390912) (w 0x28e4342840b1fcb 0x339e6bb885d19ce 0x37c34688d51fb5 0x282a7edc8990816))))))))) (q (q (q (q (q (q (q (q (w 0x3c7430583fb07fe 0x9bc7028fc91076 0x223434288991472 0x35dc0468ce712a6) (w 0x39c33786989417 0x39407c80f70032 0x95c39986970d46 0x30c5058fe1083e)) (q (w 0x102c24a8fdb017e 0x1fa404682eb19ce 0x1a144fe88b712a6 0x666bb885d111a) (w 0x3e400d81fb1dcd 0x1b9c35180e504ee 0x30c20f87330d2e 0x102c00c8b5f017e))) (q (q (w 0x2341758ce70352 0x666bb89530fd2 0x12242488c39116d 0x21747f2801883f7) (w 0x28e43428d770816 0x1a1200cc40b130e 0x3eaa4a9c0190cbe 0x282467c4987856e)) (q (w 0x151468088569417 0x30e629e85f29473 0x11bc2c380851e99 0x378c59c809d0eca) (w 0x18c3dd812d049e 0xe241c683ef00a2 0x37c05f842b1e12 0x2ae4347870d1ee2)))) (q (q (q (w 0x151451c8d0110a6 0x254c34280190816 0x339e24a84970912 0x3a042e584f31f61) (w 0x17433a86a90d66 0x1b9c4d086df071a 0x108439987290e5e 0x243405f80c31e12)) (q (w 0x6a42058ce706d2 0x3d1c24a8497011a 0x11e45054ce7811a 0xe0c038869e9417) (w 0x4b41278405013e 0x39402880630f76 0x1f4450587d905d6 0x1a3c39b842d06c6))) (q (q (w 0x340442987f91572 0x3bc420585451472 0xda45ae842c80e3 0x102c67380710d3f) (w 0x254c00c8685011a 0x109c2a28a3480e3 0x1c425f801912a6 0x282e15b85f680e3)) (q (w 0x2a445389fd110d 0x11bc23a8f909473 0x16447918e8b1573 0x3bac42b860917fa) (w 0x185c43087f910a6 0x339e2448a3916bb 0x19d43b386b31edd 0x54c58480bf0186))))) (q (q (q (q (w 0x36dc1a984f3037a 0x2ae2359c3690816 0x21844298e5f195a 0x6a43598ed910aa) (w 0x644a9807119ce 0x2d7255cc08d0d0a 0x28e44308853095e 0x642058ab90d3e)) (q (w 0x1c603889530d0a 0x17cc15b853d10ad 0x12fc213844d0bee 0x21542a185f28d0b) (w 0x1a142268a0b0d66 0x6a42138071097e 0x2d8c4a98019011a 0x3dbc1f98f0480e3))) (q (q (w 0x1cdc3b383891176 0x3aa2342cc210e1a 0xc1af4953827a 0x5341a9897c9417) (w 0xf8c1ed84ea9473 0x13067cf84c09573 0x2c2629c853f1125 0x2ff2673c53f10a9)) (q (w 0x33e6304864b07d2 0xab2740cb891a75 0x260a754c1a5014e 0x231a51cca390b96) (w 0x5e45a84ee7853a 0xd4c51c4eeb86c6 0xa7475b4a39829a 0x3c162378f669de3)))) (q (q (q (w 0x18b440a845d1f21 0x15ec6cb4f4d8c12 0x3eae37382769f3f 0xcc44f48fe317c5) (w 0x2dd444a4fdb97fa 0x3f8e08a811096eb 0x1ff2045c08b03d9 0x1242964fe588ba)) (q (w 0x3fa62c9852a9fcf 0x1bbc3d4876b1625 0xeec2e04b13829a 0x3fae2b289571df6) (w 0x3fb64aa8faf11a1 0xfbc7f7c24f0b81 0x3fce05d81269fe3 0x3fa60f681c11fd1))) (q (q (w 0x30927fac56b0b81 0x7b27fbc5850b0e 0x330c3188ff98ada 0x3fee31685d10c1a) (w 0x3ff62b682050b71 0xa925a3c247168d 0x2ddc2978e6b01a6 0x3ffe504812b0336)) (q (w 0x3a1a589cb131e41 0x400650483070b1a 0x1932801c58f0b6d 0x3a1c193858b1fca) (w 0x2504316856d0ad6 0x3f9632a8609102e 0x39ec28282030b81 0x39ec1018504a00b)))))) (q (q (q (q (q (w 0x3e860bc8fa0a00f 0x28e27b5c3291ed5 0xd8c0d14a398816 0x3264804c3ef0ab6) (w 0x8ac1178b390b72 0x13c47fe82d103da 0x14e449285850fee 0x330c0f6500b8cbe)) (q (w 0x403e2e8860d201b 0x40460338a5911f5 0x282418385891ffd 0x10b40618fb29fff) (w 0x10c672d840b0862 0x140c2828dcb026d 0x159432f8b8f0ba2 0xfac04b4dcb8a7e))) (q (q (w 0xd7c01580270012 0x81412881450a16 0x7942db85c11b16 0x11bc23c84d509b2) (w 0x102c2138a3508ea 0x197c29f85f30aca 0x25e4a38dcb0c46 0x1a12128cf8b0249)) (q (w 0x20b41b481bd09e6 0x109c25f8a350a72 0xd4c417865f0816 0x22459846858516) (w 0x81c3db80df1f16 0x3d9c3ea85871c9a 0x11e426a84d9099a 0x2cc63f8847508de)))) (q (q (q (w 0x122419b821b0c81 0x4140968de31142 0x9640a987b70cea 0x376c13b8e4d0b8e) (w 0x3fec7ff82e10faa 0x1fc441784271662 0x36cc39488fd0e0a 0x3e1c41b8f710dce)) (q (w 0xa2c30b87330d2e 0x102c1a98421125a 0x1acc41685390be6 0x197c14586851052) (w 0xcdc6ec8822866f 0x25c41543379042 0x25e8088821066e 0x8240188e191fd5))) (q (q (w 0x39ec2818505200e 0xcde2b2853309ea 0x15944a08a85116d 0xda44468a391132) (w 0x7ec51646419146 0x228c1b4888d0816 0x20cc51c8899066e 0x21720fdc0971092)) (q (w 0x190417081fb129e 0x20cc51c8899066e 0x22da0fdc0971092 0x22340fd86551376) (w 0x15fc74641fb812e 0x14cc1b588a30ff6 0x51428485050696 0x268436f82f504ee))))) (q (q (q (q (w 0x1ccc394872f0dce 0x172c3f482eb083e 0x17447f08479116e 0x102c5c789571282) (w 0x28e444c85651152 0x201c78a42f58cc6 0x1b9c47943378696 0x10845d9873300ae)) (q (w 0x228c1b4840b066e 0x8542e88e7b0a66 0x11e41838a091af6 0x22642b288171152) (w 0xbd417086631472 0x25c424883303f6 0xdae2998d98866f 0xdac4518369108d))) (q (q (w 0x5140a3814b1342 0x96412b8d8b0e52 0x3f84311841f0b96 0x22642b288a90816) (w 0x51e17a86631472 0x145c5d9805f0e59 0x1d9c2e5825904ae 0x228c5fd8ddb06d2)) (q (w 0x8245f0836b0696 0x35ec306830903de 0x1594454840b028e 0xb843318a391132) (w 0x7ec19b884905ea 0x3dd202fc0971066 0x11ec31440978cea 0x95c4ad41478ae2)))) (q (q (q (w 0x7ee16883088297 0x3f5212bc5fd12c5 0x19c53242f58336 0x188e0bc8a7e866f) (w 0x19062b98f8f15f1 0x11a605884690835 0x1a161338a1f05be 0x3ae2359c93904e5)) (q (w 0x195c656472d8962 0x1d9633187648ff7 0x32d2403c14312a5 0x185c79348478976) (w 0x191615b864491e7 0x400249ccf611f71 0x3d8450d494f8caa 0x258e0c28e7e92a7))) (q (q (w 0x235a50dc5d51939 0x31ec55348d78cc6 0x25760a0895c9473 0x17c532c2b51cd1) (w 0x2ff47918e8a950b 0x2be60338ea4954f 0x25b421087330d2e 0x372a598c8610816)) (q (w 0xd8c5a885290596 0x2be434688d51b92 0x218459884f50a6a 0x113470442cb8816) (w 0x402c7a64b31884e 0x215455a8b5d0ff6 0x12fc329850d0ff2 0x3b9c2448de696bb))))))) (q (q (q (q (q (q (w 0x2d743048067018a 0x2492598c6531662 0xb2c5988b5d89ea 0x252c40a8f048597) (w 0x16442c9844d13d2 0x14d427a8e0d1ad2 0x1fc43298dd91056 0x2a141658823106e)) (q (w 0x2eaa165c05f084e 0xcbc6d445938176 0x98415a86531752 0x1ca40d58da69297) (w 0x25b45388db71766 0x6ae1b4840b113a 0x20dc0d582b51b49 0xb2c02f894b114e))) (q (q (w 0x20dc47788608357 0x342a4a5c40b114e 0x339c2f943298652 0x109c25f844d1b8e) (w 0x2cc66e38854950b 0x2a1442984af1fb6 0x2d8c42b87f90ca6 0x102c3958a70950b)) (q (w 0x252e542894a8e57 0x20b4542ce771045 0x17c16581ab1296 0xb2e0b48f8a8357) (w 0x252e182847917fd 0x2e40ee800b1d51 0xad43d5828302e6 0x2c242f9417384c2)))) (q (q (q (w 0x24b446a8a711176 0x1244072868f0d1a 0xad46c24ba98816 0x109c2268ba910a6) (w 0x164c4b04ba98cbe 0x2c24406835313d2 0xad4734865f14aa 0xab409f89e88b27)) (q (w 0x164c77880bb1756 0x39a46d2894b02e6 0x197c20582b504c2 0x215452c8a708b27) (w 0x9ec1b5480d80ce 0x20344b0c5651b96 0x2ad45d9480d9cd2 0x2f861a58bf29767))) (q (q (w 0x14fc13d8c9d8a16 0x2ecc6d285651b96 0x164c406885706d2 0x164e033840b1752) (w 0x396c44a8b51113d 0x37240bc842106c6 0x23545388299018e 0x1a3424a892d11b2)) (q (w 0x2be44778ee70d1e 0x19c2c9831b018a 0x299441140c78816 0x29c44154593818e) (w 0x22ec39b892d1b4a 0xaa2406c40b0922 0x5cc0bc83031f16 0x1fc4415894b0e56))))) (q (q (q (q (w 0x19844168261056a 0x20b440688291b4a 0x31c41182b50b26 0x37644b0882a82e7) (w 0x164e0b980c71cd2 0x20b41b48a7302e5 0x17c0d580c70b26 0x236422808c818f)) (q (w 0x18b4318860d1ff1 0xd7c28541739412 0x164e42c80708357 0x3984406c8b100e1) (w 0x153c5ba48ef856e 0x3f044a5c0710a96 0x164c477844d0cc2 0x1c22c9c40b084e))) (q (q (w 0x29c4397875f1956 0x164a477c40b06a6 0x2254038459396c6 0x164e2c980c692c3) (w 0x34ca532c4051fdd 0x1c442c8d01054e 0x150c4a54b75884e 0x3d1c046494b8816)) (q (w 0x31c2c9894b16ea 0x2b1c15385f88b27 0x23bc4b042a78572 0x164c4a58427054e) (w 0x175415840c7818e 0x164e2518b68854f 0x31c454801900bd 0x1ca405d8d9280bf)))) (q (q (q (w 0x23be2058a7117aa 0x403c7c5868503d9 0x13d417a8e9b13d2 0x228c29982f584c2) (w 0x29c445d88991297 0x1a3c346892d11aa 0x102c213806701ca 0x124442e805f102e)) (q (w 0x12445af80bb018e 0x258606388b7111a 0x58c7378bcd1505 0x124420588ef1132) (w 0x17c15980c7116e 0x217444689611066 0x2a1c41948ef818e 0x66454801892c3))) (q (q (w 0x1ccc34b8961018e 0x2a0e063840b14e2 0x10bc45d80bb1295 0x252e40b840b084e) (w 0xda472184310719 0x3eec17a4b5f80ce 0x228c1b5816d0a66 0x1b7c4a5849516be)) (q (w 0x2584346869311aa 0x205c45484271066 0x159442e88b700be 0xbd60638a831132) (w 0x3e247e488d71fb9 0x226417a881702c6 0x31c42e805f1506 0x2e7c51d42f591de)))))) (q (q (q (q (q (w 0xc6c52248d79f16 0x31c17a88b7018a 0x30342188a2891df 0x23ac34688d911aa) (w 0xc6c45488ef092a 0xbd606388b705ea 0x3a1a218cd190a2d 0x195440b8fe51ef2)) (q (w 0xca43fb48ef998a 0xca632a86091c1e 0x102c194869f1145 0x31c02f82f5102e) (w 0x1cac7b488989297 0x12246f388a30302 0x195430488171296 0x17c17a88ef10ba))) (q (q (w 0x64419405f818e 0x250200cc0c700be 0x26fc346405f9836 0xbd62c781ec818f) (w 0x31457185cb0aed 0x1a1e03086868e57 0x1cd625e83310e69 0x13d429a85911ad1)) (q (w 0x252e4f0829891df 0x1bea4b0cee9141d 0x33fa4dfc33f1d12 0x28a618d857f1a0e) (w 0x207251dc65f1c11 0x3ff43154a458ad6 0x1fdc2c283270ada 0xd7a541c6090caa)))) (q (q (q (w 0x35dc00c4ae38772 0x2d7e2ec82aa8033 0x2da627a8e7d06d5 0x2dd67c28a411fd1) (w 0x18fa5cfc0f308d9 0x17642bd82b10626 0xd8c05d852d0a5e 0x235447e89f7085e)) (q (w 0x34c3a2442f8922 0x3941c189f69753 0x1e5c3c5869711aa 0x267620585e5133a) (w 0x27de4f48c1903d9 0x50c40f85850a55 0x241a44bb3827e 0x18b25e6c00f0026))) (q (q (w 0x19c4104bd58ba2 0x54c0824c1981ca 0x1e6260dcdb304ee 0x228419d479992ea) (w 0x22f645e80de9957 0x32b60a0813f0559 0x49265ac31d132d 0x259a256c4ad0112)) (q (w 0x3eb416749678a7a 0xb3e0ca850d056e 0x73c77f820d02ed 0x339e11581ec82ef) (w 0x235447e857b1279 0x13241b1874b0a5e 0xcea49ec4911656 0x9cc12980df1cf2))))) (q (q (q (q (w 0x23a45734d0185d6 0x18e4189857b0a5e 0x124421785c51196 0x3a2a217c8fd11aa) (w 0x204a465c5d10286 0x306a573c349068a 0xbbc3654d079eea 0x12bc5534d6985ca)) (q (w 0x1b0a553c6090cae 0x3b6c35784130f06 0x216c0fc82c50316 0x3a94468821d0036) (w 0x1b9c46a8f0b052e 0x1e5c3c58a910d2e 0x31412a89690bca 0x9dc0f88340843b))) (q (q (w 0x17f47ce42c585d2 0x4b46f147838ba2 0x36160ca842e90b7 0x388c6eb89e11371) (w 0x25e24dcc4910636 0x1b3465d494f929e 0xc3e12a830e93c3 0x2da62b2853316d1)) (q (w 0x2e3a65dc2eb0fb1 0x1a3c0714d8b8ba2 0x36661fb87ba9b27 0x10c2376c6ed071d) (w 0x10c62bb82970b92 0x10c22bbc68d01bd 0x16f2218c72b0b9a 0x12846f3472b87d2)))) (q (q (q (w 0x36ce1fe87c09b4f 0x82c7c28e5103d9 0x15042b285d10c1a 0xda406284309b6f) (w 0x174471244318302 0x35ec6d28957128e 0xaea6ebc53f0aca 0xea41a34ddb8516)) (q (w 0x2bb62558aec9bc7 0x20a4fbceb113ed 0x3bda041c1dd048e 0x8ec19f4e0f9ad2) (w 0x383e70783191c33 0x3862712c4f30b9d 0xda454e4e19863a 0x396e12381ec9c9b))) (q (q (w 0x22c2698cd310fe9 0x21c0414c7b98f6 0x39861f884c88107 0x39be177823d0681) (w 0x227a73ec3f3072d 0x341a73fc8b10fee 0x227a683c67519fe 0x2fba743c54d1d32)) (q (w 0x3a645e086c90442 0x1f6c3d046c99d0e 0x2fbe175886c9783 0x10a62e484290a25) (w 0xd025d4c0cd1751 0x2e3c17084cb0fb6 0x1c1432a86090aca 0x1f6e3ca89330f2e)))))))) (q (q (q (q (q (q (q (w 0x140a09cc1390b7d 0x1eda743c3bd0772 0x4b42754e8d98b6 0x33ce02e8cf29d33) (w 0x3aca752cc5b0f71 0x390c0e14ea98826 0x1741c641c386d2 0x3ad43a0866d06a2)) (q (w 0x10442a683d90936 0x3246e48b410866 0x390c1b489a1018a 0x2ac433640c991aa) (w 0x30c60d43518d5e 0x14a4593852a8867 0x19b61e0862e8937 0x70a357c31310d9))) (q (q (w 0x1b423a0c8d51342 0xa52558c2430ce6 0x10a62e684291a32 0x2512593c31712b5) (w 0x1c1447e833b04ae 0x95e18d87570e96 0x251641b831b1045 0x13aa5a0ce7f1e59)) (q (w 0xcbc5a04d19825e 0x22c42f4878d11be 0x19142fa4b4190b2 0x352a322c53d056e) (w 0x17344c14e7f8a72 0x260e0a683531c02 0x20bc4c18b5d1129 0x22c442c854f0c8a)))) (q (q (q (w 0x2d762258e108c8b 0x191642c80d70c89 0x191442282b50cfd 0x1916458887b10b2) (w 0x227c3228b411151 0x1e3e3c785e28c8b 0x269a5a0c0d71761 0x35c42c4437886e)) (q (w 0x22b2758c87b134f 0x1f945648a3f0606 0x23044f581690626 0x2ee62a888111772) (w 0x17943c688df1645 0x3ace2a8854b115a 0x191c2b98a090c55 0x1124193832d0fca))) (q (q (w 0x5e421b82af1a02 0x2684289851506c6 0x1e2c38286970dce 0x3acc30485e50f2e) (w 0x15344088bb9108a 0x249a21bc8b10a9e 0x5344d0882f1f6e 0x152c2f38c670f16)) (q (w 0x5e4658464790b2 0x191c4228261055a 0x15347588437112a 0x21ec458864510b2) (w 0xd8c0bc8d88886f 0x1e2c4d085130a2a 0x35c2a7854d0bca 0x191443d8859086e))))) (q (q (q (q (w 0x191e4bf8c78886f 0x21644fd8ed91159 0x260c6ce889492ff 0x22c42a7897f105e) (w 0x25fc682884492ff 0x21ec42c84371152 0xc1c66b44379162 0x4c38e497f8ae6)) (q (w 0x12c45dcc00f0012 0x25fc1938dfd19f2 0x24b44f187e5028e 0x2254072868f12ea) (w 0x153c408898300ce 0x27ec45686090cb2 0xadc15a882f108a 0x319e591884492ff))) (q (q (w 0x17943c688df1e59 0x22c421b897f1152 0x2252658c85910f6 0xe0432a8c79171e) (w 0x2334304854b12b2 0x153c2a685130f1a 0x22a42f2878b1342 0x22c44bf8cb105c2)) (q (w 0x191421b885910f6 0xc4c7a58c469b13 0x24cc6588d8910da 0x25fc45485e50f2a) (w 0x10dc42c887b1162 0x3c004871c90db 0x32c64c1889492ff 0x3954745847512fd)))) (q (q (q (w 0x2ff430488111df2 0x3964762497f894e 0x144c28a836302f2 0x22a42f3878b1342) (w 0x21642a7854d0896 0xcb44bf4d899112 0x316432b8bfd07ca 0x22a2196cb95094e)) (q (w 0x153c2a682b51bea 0x21140b88b2292ff 0xd8c19688ad12fe 0x15442a58d89172a) (w 0x2164444854f0a9a 0x21ec21b886d134e 0x21120b8c6451162 0x1534657432d85da))) (q (q (w 0x32c442244378a9e 0x3941cf80de8c8b 0x1e5c3c68697125a 0x1914417439f8bca) (w 0x3b6457e8de10a7e 0x2fca322c6630a9e 0xe7c436c35500ba 0x1364322839f9152)) (q (w 0x316c3e3464590b2 0x17943cb8697025a 0x1914272844b1152 0x19161fd866310f6) (w 0x19145bd844b073d 0x1e421cfc87b0cc6 0x188c15846458b0e 0x3e2413080d7105e)))))) (q (q (q (q (q (w 0x22545918335108a 0x154430d82e11e92 0x23f431d83130a96 0x1e2c36088cd11be) (w 0x15442f087970f1a 0x1e4645686238a9a 0x1f1e7a48b551855 0x13b4272812b0909)) (q (w 0xe8c1cc83fb0cca 0xe7c3c888a90896 0xe7e42c887b02e2 0x1e463d1875d1e91) (w 0x1f1c17087ab0659 0x1e44633432d915a 0x3647658f41056a 0x15442a5832d0e3a))) (q (q (w 0xcb6456844b1df2 0xc4c31d88ff1645 0x176c15a82b1108a 0x3647658e151e82) (w 0x15342a8854b0e3a 0x17b427247919df2 0x142428383c5077a 0xad44228277028a)) (q (w 0x3d045bf8e64877b 0xef23e3c44b088e 0x2c8c17687a70dce 0xd743e382b5108a) (w 0x24ec72a85d71772 0xcb444a879101ae 0x22b42a8854b0896 0x141c0338c3e865b)))) (q (q (q (w 0x227c0ca851f105e 0x176c15881790a36 0x1534223844306c6 0xcd40da43bd8a9e) (w 0xac4417817900ce 0x146e18982610e4a 0x5c442c862310f5 0x5c419688a9115a)) (q (w 0xcb61cf885910f6 0x2ee228fc37f0891 0x27da311c46f08ea 0xc4c158819b0cc6) (w 0x17943c588fd0c76 0x9842a685511022 0x1e2c7e282b08e4b 0x227c21b85e502f2))) (q (q (w 0x9842a685510e4a 0xaaa21bc62301ae 0xb0433185651e02 0x152c0d48799112a) (w 0x2392c8450bbe 0x37c0728355006a 0x94c38b840f084a 0x15443c6892d0a9e)) (q (w 0x1c5e2f287970d2e 0x20bc38b8fb70561 0x23f431d83130e4a 0x17943c6878b1342) (w 0x15342a8843701ae 0x188c42c887b02e2 0x2ee221bc39f065a 0x39542e987179eda))))) (q (q (q (q (w 0x105438b47258886 0x19c37647178ba6 0x2ec38b844106c6 0x139441783ef0e4a) (w 0x3bb42258661056e 0xcb431184371152 0x12a443d8859073e 0x35c155432d90f6)) (q (w 0x18ec21bc313073f 0xef2311c54d0aa2 0x175c1b180671a1a 0xacc2218447105e) (w 0x18ec31184890626 0x268447e871318f6 0x1e5c3c587950d82 0x154445484510bca))) (q (q (w 0xef613086330a9a 0x2eac4f482cb15d5 0x20441de82b515ee 0xd4c6e842cb81ae) (w 0x188a38bc0bb077b 0x227c0bc8baf1692 0xacc38b8e67055a 0xb2c44a8223105e)) (q (w 0x21ec44482610a9a 0x188c47e8a9e8597 0x188e130854b056a 0x1b0446f851b1855) (w 0x17946e187970f1a 0x22b406b86231152 0xb2e43d854d0596 0x144a28dc40f0001)))) (q (q (q (w 0x110a311c54f0a9a 0x3edc15885db08a2 0x18ec18989a10bbe 0x35c244854d0aa2) (w 0x17943c588fd18f6 0x114422347178c66 0x1c5c622882e8e4b 0x21640b8887b065a)) (q (w 0x1e464e9841e8e2f 0x372c4ba892d05c2 0x260c07288950d1e 0x153c76c882f00ce) (w 0x21144fd88ad108a 0xcb416587171152 0x5fa0b8c85902e2 0x156c591417f82f6))) (q (q (w 0xcb6332888e8597 0x1582039c3b500e5 0x2d9c15243b38766 0x14b415685870876) (w 0x6146dd43b58a56 0x1340d0454f8642 0x187a38bc52b0a52 0x1e6617b82731242)) (q (w 0x21fc4d481151ca9 0x1f1e23784e90032 0x11bc31485ab15f9 0x11bc27287c70c16) (w 0x1f1e0318ca28b57 0x45472a88118f7e 0x13a409685ab0032 0x26a4408493b88de))))))) (q (q (q (q (w 0x4b42d580191276 0x31e22d5c46f09d2 0x34d41c7481198ca 0x1e5434b871301c6) (w 0x954412493b8f2e 0x328c433803500ba 0x8d4199482598da 0x5040a185dc8667)) (q (w 0x269e02682b092ff 0x20024e9c0191079 0xd4c63c4a9f8032 0x2ee61f285bc9693) (w 0x331a615caf11945 0x175c2204c3f8032 0xf6c007837e98cb 0x32be24f85aa98cf))) (q (q (w 0x1092658c067197d 0x1d5c34b80e5003a 0x14a265fc74d125a 0xd0a686c59106ea) (w 0x151a6c4c0d901a2 0x3b3a2a3c23d05e2 0x37a6ddc2f105ce 0x30cc3634df58d02)) (q (w 0x129c51e4e599b82 0x39401a8c68947b 0x742634cce101be 0x3ac60b28507004e) (w 0x3ace27a85350a51 0x3ad677e804d1e2d 0x27926b1c53b1ac5 0x109420f8035003a)))) (q (q (q (w 0x23c275cc0df01ca 0x23c646f8abf1866 0x307a762c0371db9 0xd1c2204ecb9216) (w 0x19947044ee7868a 0x3bc600c88509dd3 0x351277bc5350a0d 0x196c5c24f059f3e)) (q (w 0x3adc22a86c89e17 0x233446a89a11ad6 0x1bb4347868d07a2 0x13cc28688cf01c6) (w 0x1514699445586d2 0x3bfc1258f8a8ddb 0x1db43898cf2919f 0x112c789476d9ede))) (w 0x1e27 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3173083187703512612868),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,2072663),(15,1878034033519403013),(20,98967322140813),(39,7305658333200229924999),(41,153937466695687),(47,9445881522749269713084),(56,11342266455),(57,9887945740058032709636),(59,62871706577752443080212613),(65,7674764365205163180177),(69,837764099563708551),(70,98967388610612),(75,32038784961280735921094660),(76,62870636581021727692275848),(84,1153058409308151977),(87,100067639189659),(89,63475284052849770200481939),(99,1265541735216627734),(100,124833692506833000094949431),(101,9408654724793481052317),(109,28789882888),(110,56825896815999337094086789),(120,1121523314164293729),(127,8191349768708831756430),(129,210015244632123),(130,762603102947862041928107343876),(131,12544173309378806464516),(135,7564052382712339865754),(139,7674638251220450508936),(153,130307497435268),(154,77380624464302782478155950),(155,13691822245),(156,106394917931037373139525726),(157,23623114769),(163,9445872513899338244253),(164,1333121018059104264),(165,262470492037476325645896499244),(167,93096733982828800314474549),(170,10773132750418941878276),(171,10773348923201055662084),(172,10773348927599370608644),(174,8560068465856640852101),(183,810742502202318980),(184,7181353014),(185,9445872497402972487837),(186,1026919682362613892),(187,586853704731351957705168593062),(191,262460819782225059435908317188),(193,13208332681418425835527),(196,262460819745340580137078677510),(197,10847144907794660253702),(208,819750800968704134),(209,3984951637365066612804),(210,1035923583082487942),(211,1035927981531652230),(213,8707908163812231250052),(215,75264413966151874183225470),(219,32040076400018327283007504),(220,572025878461734967),(222,56631627538454),(224,1040433780048076967),(225,7261949420227625020639152361750532),(227,1652879341253935148),(229,563017030409273404),(230,9187307307257403064453),(237,1806001728584532012),(241,6287809451552326257156648318681092),(242,103915929854108),(243,229254952878133),(245,563017030879191122),(246,102266259734690),(253,860291444757594268),(259,1153052362061512877),(261,9335097462319832473769),(270,4464571480832150511656),(271,1396146124410445839),(273,1026920227353051177),(275,128452426897000134244352014),(283,23623114829),(287,175925887344657),(296,67102135271651103980306574),(299,106697149453488424485634103),(303,262462330902642123870004674578),(310,837769598330101906),(316,812187196989031197201966596102),(327,124826092322162294569361431),(333,1153061707238965410),(334,23018520584),(338,117661570228358),(339,1130507972356915350),(354,175942530408493),(355,1396149423549374502),(357,1711498158918287413),(359,9187518997881305768086),(361,1135011022027194523),(365,136349106503689),(366,124258908332187),(378,1076474122878681250),(380,307041168527758110209454997532),(383,77380587539275689678356637),(389,140203706269883),(390,138551150149788),(391,11363649245956488470569),(392,1720444885033271351),(401,38085074311363111413989420),(403,1148522920622260386),(404,1148557008704020642),(406,1157563659410440288),(409,1144045709810942134),(411,4026925097),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(424,162196755726342),(431,13691822212),(432,15302434948),(437,129757876101284),(446,8301953676907440742550),(447,126457663250566),(453,1477290084553752584),(459,1837526928123871308),(461,923326993851793540),(463,968378385838825650),(464,932334193106534532),(466,1823980390281453574),(467,986377388634980484),(468,119860593524899),(473,1639370194458026028),(474,574474002033404895991241785510),(475,15385070990219155111948),(478,827414),(502,127008023109777),(525,119861130453138),(532,272377941987911969985345806358),(535,1022608598670481767612419940439),(536,56630687752233),(537,762603104460648186056806875159),(539,968375087236792383),(542,569517405619501529370367164550),(543,14966907031),(554,38085775467805539186163720),(557,3449173),(564,14363025563),(576,138553499295900),(579,193520556818449),(589,8781695141208057888974),(598,8301967182756507205777),(608,454916894987272272),(617,170159296342097310289177305547835472912388),(623,102762605831893554693193732),(625,1540300898462031959),(627,8302034751047790600349),(631,77380403053827703919190176),(635,15436906723),(638,3088485),(640,4612235513111828078633),(653,3173213809135472132100),(654,131407277514886),(655,69521425950599287017750662),(658,175930249445405),(675,562974695184695304),(676,180325276221481),(679,38387896273771052065546287),(681,224855966539780),(682,1153060608667254845),(683,218271849046020),(684,126457663250575),(688,1639370194458083372),(689,110025384225213620800815172),(699,3375126),(700,1135037413527748780),(704,1648378493358686257),(705,1648386740299874350),(713,1117016417612955768),(716,1144045712428351662),(725,9445872500154973249752),(729,32947139744644019507281964),(743,13209454080476299665487),(769,960756323050454903268911308844),(771,1720444884026376251),(778,1144052860663316666),(785,196819762864198),(794,126035202667773253900558386),(800,77380587552798587014054061),(801,9482775003198496850098),(802,1044962122512588998),(803,1535786853474279492),(820,213856219611140),(821,153935319212039),(822,9335178522163913728188),(823,218254266122244),(824,8560320698774472663204),(825,1751958533056086060),(826,222652312633348),(827,224851335888900),(828,7748447747163028619411),(829,229256563998828),(830,1720444882952634419),(831,140204444541112),(832,3449113),(833,881501563282706316697627066372),(834,75566202618110426616389815),(835,279249567927681041),(837,139102919516317),(840,1396149973305188390),(842,3514649),(843,3547417),(846,3416349),(847,56631157776466),(848,3514653),(849,3547421),(851,3252517),(853,3350821),(854,3186983),(855,12818784316),(856,3252519),(857,279256165802983472),(858,3350823),(861,314468810091802611544410341380),(862,2433032),(864,3547433),(865,1769972931565568044),(866,1751958535203831884),(867,1783483730447679532),(868,7261672128610333088752618955194444),(869,1819512527466643500),(870,1842030525603495980),(871,1806001730732277836),(874,121332028120386467543837097988),(876,3350833),(877,1824016129241759820),(879,3481929),(880,68725315641373),(883,3547445),(884,9335065933273747398801),(886,136903694672041),(889,139104932921528),(890,13208332681418425950249),(891,6510329897),(892,14093884496543895789647),(898,3547457),(899,3252551),(900,3318111),(903,851279847053607069),(904,9187523506980571766965),(905,3514697),(907,71939646596776408078729384),(908,8781695141208258961583),(909,1783483732595425356),(910,80273342496875),(911,756685010740740136),(912,1026900988382969956),(913,1134987379439861884),(914,9150593988936689303702),(917,9445795937860856701104),(918,1148538315932745878),(920,1711554788598980716),(922,140204511453359),(924,3449175),(926,4612235516961058365469),(928,1022569605905532865072076996612),(930,1143994578694602878),(931,963850593599782998),(937,21542739985),(938,819735405523927094),(941,229255422976068),(942,3449189),(943,3481957),(946,1139538264174731440),(948,3449191),(949,3481959),(950,5963283469650676715366618245554181),(953,1148538315999994054),(956,14026743905),(957,1035908187637710950),(960,1008886589873487968),(961,115461677083684206663426110),(962,810728206269186100),(963,657604719426961424),(964,77682671420237203461447816),(967,3121273),(968,186937646743605),(972,4612235516959112183837),(973,1031448572636463213),(975,3121193),(976,8120664112),(980,3481897),(981,1121499673590669445),(986,27985420348),(990,13909417045359224873001),(995,991249),(996,117661570228375),(1000,127006881996969),(1001,138548934582325),(1005,13909993588585773441121),(1011,69827109027895),(1015,1153052362061512813),(1017,1121500773102297223),(1019,140204712976574),(1021,140204712927439),(1022,1117012568181407864),(1023,572025878663061559),(1025,1040449722765156487),(1027,139103590228131),(1029,1040432680737775752),(1030,139649319157847),(1031,1035946675980648595),(1032,544994935452770372),(1033,8560329705973257527465),(1034,1148557009912176828),(1036,9408974512256620175567),(1038,633901773380108981306104496285),(1042,66526225334325),(1048,14811038588914363713847305),(1053,633901773121805018081938186396),(1059,1148557007630278818),(1063,1044962122311000230),(1069,1139534415682830481),(1073,9445804950009323200717),(1074,76169189653278907144831124),(1075,66524480446514),(1076,66524480462901),(1077,193520556679237),(1078,5),(1079,1116972980930379896),(1080,1035926876180766772),(1081,14648255077280829849604),(1086,32038674262799146375233540),(1093,262474118076930293647676858374),(1099,11806744970122809753660),(1104,1819524075560099884),(1109,38387305919409498479910956),(1111,67102983902946036691419280),(1113,1153061709319774398),(1117,1540287703718486098),(1118,2891798),(1119,828761848849604741),(1120,855785096552554646),(1121,6936804533563372576901),(1122,1720444885033271358),(1123,188022797295638),(1124,1711554783766782029),(1125,9445872501254350430382),(1126,3416421),(1127,574461911225529116873083601029),(1128,169328817659957),(1129,9408812373322977894598),(1130,3383639),(1131,549700692145365843807141281937),(1132,3383607),(1133,1148536114828992690),(1134,34088551882774),(1135,3416445),(1136,563017030140936252),(1137,572025879401341022),(1138,4612235513113774637133),(1139,7564052382712138514580),(1140,1071984270166614182),(1141,18791194679),(1142,1153061708313116883),(1143,1148554809681158351),(1144,1032479775606985216906521772078),(1145,9334935305786890158132),(1146,1044961022799618212),(1147,871548175626963953976181620780),(1148,1148557009912430812),(1149,2785367),(1150,3383679),(1151,3137917),(1152,169328347856925),(1153,1035932930072174726),(1154,71334740735372763992096820),(1155,1067452076055625780),(1156,1612349146651205702),(1157,3137657),(1158,6912925718),(1159,270245118056046618),(1160,25568968752),(1161,1580821749363753036),(1162,140204712886460),(1163,436900846740586518),(1164,572024230268117086),(1165,210562987049040),(1166,108202661326193491427246103),(1167,9445881510652762488994),(1168,3121461),(1169,68010231742057156204273716),(1170,140204444541154),(1171,1148519072331514006),(1172,195735887585316),(1173,1148519072331612310),(1174,3416405),(1175,2892117),(1176,1139538264443338948),(1177,3514721),(1178,208915598770267),(1179,34088887427122),(1180,6789217066326523355284),(1181,13909844948905871671304),(1182,574473999819390235344433184790),(1183,20737433680),(1184,1153061709319864508),(1185,9150598491985956544632),(1186,1144014372185038888),(1187,9335174023513095176360),(1188,3137857),(1189,1724912745834659862),(1190,69827377643549),(1191,77380661434337277001351325),(1192,1612356293946564646),(1193,828762948898046100),(1194,169328482099236),(1195,1153060608197492924),(1196,8120967248),(1197,32039854985043497118449708),(1198,9408839381174900383916),(1199,846777897163399315),(1200,76774980719650129333895310),(1201,13209264929289064030255),(1202,3088693),(1203,9187519003380944396457),(1204,66524144902180),(1205,27918082128),(1206,139653278580805),(1207,1153060607526084765),(1208,21476401329),(1209,1153061708313157822),(1210,3416373),(1211,1153060607593390268),(1212,1153060606586618013),(1213,2793781),(1214,369332556396904484),(1215,16778936483),(1216,14020088505353086992444),(1217,55531914305577),(1218,6510215236),(1219,75264155630643656852258966),(1220,25703202864),(1221,3514709),(1222,1153058409375244457),(1223,1153060607593250925),(1224,3449209),(1225,175925551824943),(1226,98966516506685),(1227,8120680496),(1228,991314),(1229,8120844356),(1230,69827109331031),(1231,1013428677844189207),(1232,3383655),(1233,1720444883154198590),(1234,9445872507302470000848),(1235,7342659925882862485639),(1236,1139534415481462938),(1237,77380587521269540660576461),(1238,22817570867),(1239,70126220762169645747732615),(1240,9445872513899069612189),(1241,8191340745016902598798),(1242,1144045712428294318),(1243,2793593),(1244,4685909891718528278550),(1245,8523620439),(1246,71333560125763489279221905),(1247,423386197889835056),(1248,68727665008700),(1249,169882936098876),(1250,1612345298024652847),(1251,1396185707164614694),(1252,69827377479740),(1253,1139536614907093149),(1254,68727664451613),(1255,13691822217),(1256,1017933926403367090),(1257,139102583685172),(1258,1724930340168548422),(1259,3449161),(1260,53331683213320),(1261,53331683229704),(1262,436900846270726152),(1263,1153061709319880926),(1264,33551602663459632861003820),(1265,186937646686237),(1266,3911083585281550499844),(1267,208923115102330),(1268,1139514621721690274),(1269,8449437548707872874653),(1270,2793753),(1271,229256563998780),(1272,563017030140821564),(1273,238072252243997),(1274,828762948898160788),(1275,9445872497403442348194),(1276,2793801),(1277,1024053),(1278,140204712927415),(1279,118209647976595),(1280,175934544527408),(1281,175930383720496),(1282,108210298332287599078989862),(1283,1396149973036736550),(1284,1139514621251829917),(1285,13691822215),(1286,572024229395677246),(1287,76774980719648480066453646),(1288,9224173766658688598148),(1289,23623114831),(1290,1265559329550417942),(1291,1121496924677243028),(1292,1603340847750471748),(1293,115461676867485035196833886),(1294,47834259308599),(1295,1126024165750956215),(1296,98967321813032),(1297,193536865796193),(1298,3121495),(1299,3514711),(1300,4685936917164583174191),(1301,77078245444448234050519202),(1302,436900846740586566),(1303,208915733127276),(1304,1396185707164639270),(1305,1139534965237235890),(1306,1153058409375596758),(1307,169333179736117),(1308,115457101795687044351639596),(1309,139104932913368),(1310,1148557008301646014),(1311,68727664525341),(1312,77380034150470326601253037),(1313,15034163287),(1314,633901773195591992726770696349),(1315,66525017374773),(1316,53330340814865),(1317,833265998501306502),(1318,68727664730172),(1319,1148555905367113890),(1320,563017030878871612),(1321,563017030878797872),(1322,1153058409375260853),(1323,3984951637364395507720),(1324,2793480),(1325,1153052362061488304),(1326,3407880),(1327,1040454673789214919),(1328,3137544),(1329,4161085457),(1330,9445795942809799565457),(1331,120411020517526),(1332,180325276237865),(1333,1157562005512503348),(1334,2785381),(1335,186932279033910),(1336,22817841234),(1337,5839044663),(1338,123625283092460846325055492),(1339,8560320698771720609914),(1340,208930027315260),(1341,3514469),(1342,3121253),(1343,162730942472230),(1344,43985163288584),(1345,9408979015856448528546),(1346,819747498071089192),(1347,2293801),(1348,2785331),(1349,69827377643580),(1350,1842030525804879918),(1351,1531393202660483108),(1352,3547447),(1353,68727664902226),(1354,208930027315308),(1355,1017933926738911410),(1356,3407913),(1357,9371909852130196578344),(1358,180324605132841),(1359,16980295843),(1360,125356405727284),(1361,28186517598),(1362,1711436586065436741),(1363,9408979015306290364578),(1364,7674638256168252850309),(1365,68726724984880),(1366,2293911),(1367,1153061709319880894),(1368,32038674262801896899411984),(1369,2793513),(1370,125356539945014),(1371,631418941572030871145016434838),(1372,9445746396615621009568),(1373,21476286526),(1374,22079488068),(1375,229256563556412),(1376,9335065910730000933012),(1377,15302434981),(1378,53331683229764),(1379,1153058409173917865),(1380,846777897297813668),(1381,1017928977325973682),(1382,20871036936),(1383,141303955308668),(1384,67103352927916547201744948),(1385,5369266184),(1386,1148538865957093533),(1387,18790817809),(1388,66525822763076),(1389,1139538264443338916),(1390,2531609),(1391,2924841),(1392,38387490413869084560539692),(1393,14027366532),(1394,14094843766013774299198),(1395,574474000446768720772995268740),(1396,1860056471401062438),(1397,1121499673590669476),(1398,1148557008704381135),(1399,9224227824150620029085),(1400,11275468809),(1401,18858385488),(1402,6510215176),(1403,1121500773102297238),(1404,153937466810409),(1405,22818627666),(1406,139104932921560),(1407,18858262596),(1408,279253416017051656),(1409,680077632284704776),(1410,1612349146651058246),(1411,162730472685604),(1412,136904834859108),(1413,1148555359906676919),(1414,238047824592932),(1415,1148554806459539606),(1416,671766),(1417,3800484176835083935785),(1418,14564376673),(1419,14563418199),(1420,1396146124611698710),(1421,103374594950228148538884118),(1422,18790817814),(1423,69827377463351),(1424,1139547608681193629),(1425,1711436586065690677),(1426,186923755389005),(1427,314468809833471633321831546924),(1428,235303877443637),(1429,3579091736498750930966),(1430,7674624745369370738828),(1431,2629673),(1432,8412535009374424711209),(1433,3416165),(1434,53332622835720),(1435,828762948695810071),(1436,9335174028461703037104),(1437,38085074455495893823635532),(1438,175925887311889),(1439,14093884498192760496183),(1440,9408852906269715611831),(1441,14093884498192559104071),(1442,22817841239),(1443,936844940499099784),(1444,195720318345317),(1445,999917328870719511),(1446,136904701649080),(1447,1044962122512515238),(1448,1121523316177813670),(1449,45085346005000),(1450,3121509),(1451,1013430327178879174),(1452,972895730301067411),(1453,9150553435095270719608),(1454,1148554809748234455),(1455,1022421581367271574),(1456,1153061709118447806),(1457,712759),(1458,1531349229711802420),(1459,896317493198864519),(1460,9335092958717722132648),(1461,27985223767),(1462,68727597342768),(1463,136351858475049),(1464,569516195697485668369336287366),(1465,77380661420841873899577478),(1466,348491517697194590451075377167460298203298),(1467,1139534415548506272),(1468,9445746394417134698656),(1469,9445746394417134690464),(1470,77379554463061318959366301),(1471,1121523316177961144),(1472,828762948696006679),(1473,69827377963068),(1474,1153061709118447799),(1475,66526292525078),(1476,131406002446470),(1477,66526762426423),(1478,572025880273731646),(1479,1153060609606852796),(1480,1022420481855627428),(1481,1022418282630906004),(1482,9408852906269715513494),(1483,127008962560166),(1484,8523224525002509566087),(1485,1148548761964495031),(1486,1873557925038669862),(1487,9224371956933029675195),(1488,1711436586065633325),(1489,1135011021691650204),(1490,8449437547608159715461),(1491,1076461478293684399),(1492,1144014920800567422),(1493,828762948898250902),(1494,626473526762809314453939830934),(1495,1612349146651205670),(1496,9408852906269715611798),(1497,127558852305022),(1498,1017928977191755954),(1499,828762948696850495),(1500,9445795929614452318384),(1501,8301827554674377588872),(1502,66497856797758229383905413),(1503,1612345298226036774),(1504,9445795942802819522620),(1505,1139540462862303355),(1506,208915733127228),(1507,8781650092566125265041),(1508,633902378470018916152197423266),(1509,8560329705974331129990),(1510,124809201172684),(1511,1148554259388268664),(1512,10470203527),(1513,1387164214124494853),(1514,1153060608063275196),(1515,1720444885033402430),(1516,1135007172124975158),(1517,9445881505702812680354),(1518,1135033560404377661),(1519,1130533264211607716),(1520,1613832),(1521,9445881505701738938530),(1522,138553766936645),(1523,1148544913740587177),(1524,1720444882952609847),(1525,1153061709319880919),(1526,846777897163571333),(1527,66524614664221),(1528,2302020),(1529,557064),(1530,1603372183831986244),(1531,3416132),(1532,968389378672681031),(1533,229252738285621),(1534,1153061709319749822),(1535,633901773084911518939671339176),(1536,218256749289476),(1537,18790932499),(1538,37782842978067640652111918),(1539,25703489630),(1540,69825498669118),(1541,129757876101316),(1542,170428463505427),(1543,175933739753527),(1544,193522570109019),(1545,1153061709319692478),(1546,69825498693694),(1547,1396161518378606614),(1548,153943708860468),(1549,93091199274966624147718150),(1550,62870636594536924620849285),(1551,14094708658021262041135),(1552,27985223762),(1553,180326685605929),(1554,1144034165945630846),(1555,1153058409173942441),(1556,3137817),(1557,11275468921),(1558,25502392427),(1559,7707627648060377677519267037806652),(1560,208923115102268),(1561,25502392379),(1562,1720444884831576111),(1563,9150431836806961201300),(1564,1153058409308422313),(1565,4575283472122610548780),(1566,22817841243),(1567,1139530566855147724),(1568,140204713033950),(1569,3547177),(1570,991273),(1571,140204712902846),(1572,3416151),(1573,9298127387684947132540),(1574,1396146124343336982),(1575,15385134053259932745778),(1576,55531176329224),(1577,1711543788650332205),(1578,93695846661227923003334678),(1579,229256563826765),(1580,1148557009174143198),(1581,2293777),(1582,9408852909568585629841),(1583,1612345298024325127),(1584,13209309965288424849455),(1585,18790817797),(1586,1022439175701061830),(1587,1035947775090065607),(1588,1531377812048224334),(1589,1612345298024915023),(1590,991254),(1591,8120352776),(1592,1148557009912258735),(1593,1153061709319692471),(1594,1135029716073300092),(1595,9445881511203122577584),(1596,1603340847884836932),(1597,210023767433310),(1598,7748194937404919201578057411706924),(1599,21476384830),(1600,14094897809210108289103),(1601,22817202195),(1602,175930384293947),(1603,1004420926618452022),(1604,108312969494662),(1605,180326417072145),(1606,1026940575633997924),(1607,114861382656092462492778540),(1608,1148555359436914878),(1609,1265537886321950728),(1610,26391030824968),(1611,3088713),(1612,1148545463832068262),(1613,14094897809208564785231),(1614,1062977070777532424),(1615,968378385771675814),(1616,3088392),(1617,991240),(1618,229254953050189),(1619,1148548761762906235),(1620,14093884496543492988990),(1621,14906410433264178659372),(1622,101167352012950),(1623,9445872500154771898583),(1624,23689764886),(1625,1153061709319471277),(1626,69827108929583),(1627,932341890627543180),(1628,32947139744651717431099436),(1629,819740898182479925),(1630,76471494859125663271723153),(1631,2891781),(1632,1819512527466668073),(1633,1044962122311065775),(1634,140204712566957),(1635,981902380337037398),(1636,238052791263291),(1637,572024229194088508),(1638,828762948696924326),(1639,279249567927812104),(1640,827400),(1641,827433),(1642,16644866089),(1643,1148557009912430780),(1644,1148548762098712766),(1645,9408979010355669147810),(1646,25703202876),(1647,4161241096),(1648,22817841157),(1649,22817759300),(1650,4161241110),(1651,860289795288826018),(1652,1860056472475123774),(1653,9335169515514481582200),(1654,29058473989),(1655,76473265944715673285705885),(1656,4706088538198292787914485678538886),(1657,180326685523973),(1658,10920936392636995239944),(1659,22818742340),(1660,1153061709319626942),(1661,1153060608197230779),(1662,572025878663118910),(1663,1396172513025081391),(1664,96725430024628251178475549),(1665,75264155635147806638129303),(1666,1148536114828992693),(1667,422001312409991878118267488898015192727556),(1668,70124486754712069675851909),(1669,77380587633839737786450082),(1670,9408884439714182652111),(1671,1603468391099170852),(1672,572025878663118908),(1673,9445795942808658747537),(1674,1148554809681100897),(1675,77380661366798129219485894),(1676,77379554490089513994657937),(1677,3514409),(1678,2433065),(1679,98965710602249),(1680,1122425),(1681,14942434715138039472204),(1682,14610393321811267543116),(1683,187471430713385),(1684,216195324652470280),(1685,229264080019524),(1686,9408965499558397796542),(1687,193520556679185),(1688,103366442377268),(1689,1121523865061089449),(1690,999917328869679127),(1691,70126220933327874010955926),(1692,279256165937201174),(1693,70126220951332925597876358),(1694,6510329938),(1695,1860056473280561214),(1696,9445872504002324045969),(1697,69823657410009289765077124),(1698,1720444885033402462),(1699,77380661366798127675490449),(1700,53332622835753),(1701,140204444549336),(1702,936844940499099788),(1703,17114833071),(1704,125358687567913),(1705,1585447395251576900),(1706,8412548563055132721192),(1707,187470759501860),(1708,51509735027116656698627264127892078596),(1709,1612345298024800335),(1710,18791145541),(1711,68727597301805),(1712,8120967262),(1713,9335183031808640229538),(1714,68727597588540),(1715,33249260460539738191224854),(1716,1819512527667970077),(1717,1603350193599430733),(1718,131407076188294),(1719,175930383761463),(1720,2891844),(1721,1139547610023657656),(1722,1148554809278390456),(1723,991319),(1724,1139548160517742812),(1725,1153060609606852828),(1726,991300),(1727,991333),(1728,180326685523976),(1729,114861382656092463096954956),(1730,1022608598670481769261687382103),(1731,616563962372835026019701407841),(1732,7932987261437885997188),(1733,1153060608197550268),(1734,62870636653085369849487496),(1735,139104932528297),(1736,1044961022799421613),(1737,27917467656),(1738,1126026365982359730),(1739,9187550532977523703905),(1740,819734303528853558),(1741,140754200338616),(1742,140204444524728),(1743,1121526065091354820),(1744,824251100920053800),(1745,6678478045741919027240),(1746,139104932896952),(1747,9445881521098727366875),(1748,69520245219352135872135336),(1749,1121527164602982497),(1750,1153058409308528824),(1751,4575283472122610548773),(1752,1319612970976264268),(1753,1008921229388414992),(1754,69825498636343),(1755,77380587638366978658607266),(1756,1035925232349929606),(1757,314474552821487180410968842286),(1758,8449437547608159789189),(1759,53332421566486),(1760,208928685137965),(1761,572025880273862718),(1762,22817792091),(1763,56631627538473),(1764,1540278906820018231),(1765,139104932896956),(1766,115457101791187840623108118),(1767,1126026915805282482),(1768,557078),(1769,69827377422365),(1770,3547158),(1771,9445872513349582553256),(1772,6778708023),(1773,101716906541111),(1774,140754602934447),(1775,8302034753247350751377),(1776,1153058408301519029),(1777,65894242622850078675615876),(1778,69827377479709),(1779,1153061709118496990),(1780,66525151657992),(1781,9445881514501254799550),(1782,1153061707440578750),(1783,53330877489160),(1784,70126147164355531113824388),(1785,140754602811582),(1786,3448854),(1787,557097),(1788,1044961022799282325),(1789,972895731106570390),(1790,1148557009912316094),(1791,69823552258103),(1792,3726683693039764258852),(1793,9445804950007712161961),(1794,1139548160047980764),(1795,197367035363369),(1796,140754200355032),(1797,1720444884832075831),(1798,1153058409308528856),(1799,14906410421715883859997),(1800,1148554809748234456),(1801,9445746394417134698641),(1802,999917878962176135),(1803,999917878962151559),(1804,175930383654953),(1805,136904768757975),(1806,8560320698774405283972),(1807,9445881507354093748381),(1808,1396185707164614678),(1809,1396185707164639254),(1810,13209454080476500992079),(1811,14832672933),(1812,188022327394323),(1813,18790662161),(1814,1130525566757953671),(1815,9445804952206936891567),(1816,1040457421158785193),(1817,1441221703773904944),(1818,169328482099229),(1819,1387177408264028189),(1820,1400686560898859058),(1821,1396185709312139317),(1822,9445881507353825247377),(1823,999919528296767623),(1824,1121523315305283753),(1825,188023401275411),(1826,4685968444013859700798),(1827,7563957791726800871560),(1828,22884302856),(1829,140754199961769),(1830,1477237308465381417),(1831,12684566590),(1832,9445795942808591663279),(1833,9445881511201579065520),(1834,999919528296767638),(1835,1148518522240155798),(1836,14611532850166615588910),(1837,837766849014022289),(1838,1139536614907412668),(1839,140204712960220),(1840,193520556818511),(1841,140204444549304),(1842,126457663250599),(1843,8523224525002509721750),(1844,139104932913336),(1845,70126220757663846895992982),(1846,9335065932723052249140),(1847,175924880678941),(1848,175930249560117),(1849,9408654726442077364369),(1850,1153061709118423223),(1851,6912925751),(1852,824256599484260375),(1853,71335183677961894102401192),(1854,15053020599039849799758),(1855,140204444541144),(1856,591805464999363113123472277638),(1857,1040457421293019305),(1858,572025879535558750),(1859,1044961022799651021),(1860,1860038328989499447),(1861,77380587633858430155210914),(1862,153942903357480),(1863,195719848542244),(1864,1237113),(1865,136904298913976),(1866,1121522215793655977),(1867,828762948495523990),(1868,9445746397716005126289),(1869,9335097462319832539309),(1870,828762948495548566),(1871,563017030140936221),(1872,136904701649111),(1873,1031436478075805861),(1874,153943708663860),(1875,1148557008368713906),(1876,188022797295635),(1877,1720444885033271343),(1878,77077802650529023699435670),(1879,1130525566757953686),(1880,70126147164344535259332741),(1881,1121527164602982598),(1882,140203236565127),(1883,1540287703248683030),(1884,1531377812048035916),(1885,1878069772278186061),(1886,14315123789751604518916),(1887,1148555359436914863),(1888,1148557009912447198),(1889,8560329705973257527431),(1890,262460819450183665008215400452),(1891,9445746397714998100125),(1892,208915598884909),(1893,11437553349376742924335),(1894,1040455223477985427),(1895,314468810017979606455237853228),(1896,169328817692725),(1897,169328347815977),(1898,66527702065220),(1899,1121522215793647785),(1900,139104932520105),(1901,30829305680793252013326340),(1902,32038674249289996760563716),(1903,71939646596753318401589398),(1904,1071983720276615337),(1905,13208364209364596580390),(1906,628944875140655635248625090734),(1907,67103352950414751847989380),(1908,136904701649112),(1909,1121523316176773159),(1910,1139547610023649464),(1911,14832672900),(1912,139102583701558),(1913,1008926177124515936),(1914,9335083949869669654692),(1915,9187519006130528878756),(1916,999917878961954963),(1917,77380587570810235267809436),(1918,140203236565190),(1919,8560118009301034123397),(1920,1153060608667254963),(1921,8560329705974398263431),(1922,7748497032860723172618638864425054),(1923,9187302802008508219542),(1924,3911115110478472429574),(1925,1148555360644898999),(1926,208924121587765),(1927,9335079443514820132892),(1928,1071984270166999079),(1929,1121520016703291561),(1931,140203236565158),(1932,1071984270166999175),(1933,1157564204535513140),(1934,9445872502353862099113),(1935,1157564204669730870),(1936,11437445230550093045801),(1938,14094753694022032130095),(1940,262472003637495232341699772420),(1941,13691822229),(1942,25503432811),(1943,8191322751510926254246),(1944,89618654216292),(1945,137454121533523),(1946,18790662151),(1947,855785096552431751),(1948,1819512527802261548),(1949,29058850871),(1950,103374594950228149008785430),(1951,1697904892972613687),(1953,9187491977934352736390),(1954,8120885303),(1956,23891632229),(1957,23624147041),(1959,1135026966690889852),(1960,1035947774888738918),(1961,1116994424695840936),(1962,1153061708313157854),(1963,3457034751262653465545754037217756119296213010),(1964,162730942472228),(1965,981897982156111924),(1966,1044961022799356068),(1967,125909249401001),(1969,1044961020786090148),(1970,125907236135081),(1971,981897982156013608),(1973,140200551743650),(1977,1387176309222187044),(1978,1819512527668027438),(1979,756690507694317608),(1981,1139538264443093156),(1982,1603338098971279396),(1983,76472823227379098217324640),(1984,631425893412187144059192344604),(1985,1148519072331612183),(1986,102266461036706),(1988,1031427681043259561),(1989,105015642783906),(1990,8560320698773935521924),(1992,981897982156128310),(1993,1044961022799282308),(1994,9371986420475519549509),(1995,1044961022799544357),(1996,10847144917140509089798),(1997,8523251547150365376681),(2000,1044962114592628775),(2001,633897237842002364171157274676),(2002,1008906931979452512),(2003,9445746397716005118112),(2004,9335065933273747808416),(2005,238048294379556),(2007,10773348932546904498180),(2008,93098061459254595981475844),(2010,1860056473280561207),(2013,1116993323036344440),(2014,75264155684703895750516887),(2015,228703116754952),(2016,1153058409173934249),(2017,9187307311102807556150),(2019,1135007721545826428),(2021,138555109081141),(2022,187470289715229),(2023,123709085491332),(2024,1950115267191652399),(2025,45083533918237),(2026,824256600089084054),(2027,9445746396616225038496),(2028,1044936280432255139),(2030,9335169517714511872120),(2031,18858418258),(2033,66497856779742181204328588),(2035,8560329705973257265287),(2038,93098061459255695694430212),(2040,9445795942806041272401),(2041,999903581216817175),(2042,9445872504002324308144),(2043,1076487319165960318),(2049,9445795942808659026095),(2050,633896635297792662644333117608),(2052,8744698052668633661508),(2054,70126220951326328595251362),(2055,76473819401112416920371362),(2056,712745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5142e382cb0a15 0xb2e176827704e6 0x3b961cc83b91dc9 0x208278ac223104d) (w 0x29c2791caa10a92 0x3d064c18f278b92 0x3d1e09f81430a59 0x3d3625b84b11eb5)) (q (w 0xdaa6f8c53f1be1 0x10042734f618aca 0x4fc0068bca8803 0x244c24c44e78286) (w 0x2f2e2538c589227 0xe2262cc31b1b99 0x2e3a6adcd5b06ce 0x14226e6c6090caa))) (q (q (w 0x3da60a1813d0aca 0x3ab61f383eb1d59 0x4927b6c37f0e59 0xdb428c4ead9d5a) (w 0x103c20f4519830e 0x174c2c5851e9edf 0xdfa28fc64d0c9e 0x4f447a4f7187b6)) (q (w 0x327c3aa48f58286 0x1c0a080110636 0x3de6189813f001a 0x181a7c3c3a30c29) (w 0x237c54a431f863e 0x181e2f2878d125a 0x395a4cccd651331 0x2ae41524a9581ae)))) (q (q (q (w 0x263e4c784fa9573 0x11026b2c0d711ad 0x9847534f8f8896 0x3e763298c129d4f) (w 0x2be27cfc0790211 0x31ba7d6c40b1fbe 0x38527d9c067018a 0x2dd42944fb7893e)) (q (w 0x14ec2e8860f0c22 0x2dd632e8de70b0a 0x3ee66608f39067d 0x19b27e2c5d71b2d) (w 0x2402336c5d1077e 0x3f264968975135a 0x271627989c518c1 0x318649688cd1a1d))) (q (q (w 0x1c4c6e48cf30385 0x1d643b088d51342 0xab20e1c36909e6 0x1543a04ba99752) (w 0x1a44d7474180ba 0x343e1ba8644935f 0x4d27edc431114d 0x4d60ee8203041a)) (q (w 0x80e29f85670a05 0x2cae24783f11655 0x1540c380c701c5 0x14a41f48440818f) (w 0x33d60338cf49fbf 0x1e827f0cfe71a75 0x31ba7f2c1ff03ee 0xc8a7f3c0550182))))) (q (q (q (q (w 0x3fa61a0833b0432 0x42e08582d30225 0x108417085c9131d 0xb4e49688cd17f6) (w 0x139224fc49f1ca9 0x3bda4c7c3fb0cca 0x173439e4ef789ea 0x27cc3a6473d8b8e)) (q (w 0x6bc7594feb8eae 0x95449b41af89ea 0x31da7f7c31b126f 0x174c5a04c778cba) (w 0x2d0632d8b850896 0x25626c1cd830c31 0x17944244ff99192 0x3ff63a789911ff7))) (q (q (w 0xcbc00080330a3d 0x196468a82bb0516 0x12ec05d84271b3a 0x16cc30c4fff8352) (w 0x3ffc42685ff1c32 0x370461988451082 0xfc401e89e49fff 0xd4c5388c23071a)) (q (w 0x19c58e8c831ffe 0x1a5c4eb8ffd089a 0x1d5c3a78cbf0e0a 0x237c49684bf108a) (w 0x386469186ca9907 0xe641d184829ffb 0x34462488d108907 0x11741ee83bb1eb5)))) (q (q (q (w 0x32c665884c887bb 0x142a7ffc32f1071 0x3e72800c3bf0a7e 0x401e4e98839065e) (w 0x14fc805c2bb0be9 0xc67850138352 0xefc5f9835f00a2 0x82c28584f50696)) (q (w 0x404c4108543184e 0x3d432981fb040a 0x177c48290070516 0x309e4258cd70c66) (w 0x33e425890011eb5 0x274c3298c271bfa 0x212c31985df120a 0x12dc2cb8ec0984f))) (q (q (w 0x51c50484731eb6 0x241466b8c270fae 0x182431987f50bbe 0x309e42589d30ca6) (w 0x37f4760823517c5 0x1fd42b885731e9a 0x33c642589d30ca6 0x3b04168823503d9)) (q (w 0x7ec7ce4dfd9bfa 0x8246fe8f4d08f6 0x274c3fa8cd7184e 0x18cc2ef89051096) (w 0x151415d41fb99e2 0x35cc104cb5d1682 0x241642589d30896 0x2d064258c7113a5)))))) (q (q (q (q (q (w 0x55442184f31d1d 0x2f8c3548d1503de 0x1743af86750976 0x2fcc3978035017a) (w 0x20e45a08a6d1ba2 0x6a442086530fea 0x212c4e981fb1542 0x212c76c8905107e)) (q (w 0x7ec5508df6920b 0x3d6a0fdc9051042 0x109c4e9490588e6 0x151457e4b419096) (w 0xc6c76c8838984f 0x31c60fd884d1096 0x16fc52d83fd1eb5 0x1ec2018d4c99af))) (q (q (w 0x4a42c78f5b19e3 0x12e40448a0e9ae7 0x4a466b8d730b32 0x2a844ec4a0f849e) (w 0x1fd423d8f5b05fe 0x3c24695884085ff 0xb840608dcb0c62 0x124c19d8c0d01c6)) (q (w 0x95c3828a910d2e 0x211426587570e9a 0x197c0fd884d1812 0x95e1fb80631096) (w 0x1c54695c69718b5 0x37f61fb80630722 0x3b061a58f1d1541 0x18c1fb82ff1bfa)))) (q (q (q (w 0x14343458a0f0f72 0x197c76c854503f6 0x283e5a0883d1096 0x95a6b9cd7319ad) (w 0x1a2c03183f705fe 0x212c76c88390cbe 0x95e6388b41107a 0x335c6b98cb70b31)) (q (w 0x1ee4127812900ea 0x33c06a878504ae 0x1514286868b141e 0x2d0441e884b0cbe) (w 0x191c212425783f6 0x3b04420855b05ff 0xff423f883b0b82 0xe6612784bf0732))) (q (q (w 0x3d6a323c4031fe9 0xe6612786470732 0x15944838aa105fd 0x166217fc84b0ab6) (w 0x3bec2dc81e583ca 0x93c32383990746 0x316a1ccc50d097e 0x1ee42ccc3f715e6)) (q (w 0x95c17f83991077 0x7ec425865f0a8a 0xe6606b8e6684af 0x350c06a80cf1dcd) (w 0xfb43238f5a941f 0x212c345883b049e 0xd2c479483b9086 0x35a2579c42514da))))) (q (q (q (q (w 0x8dc2628c1f1a46 0x23f43a6833f0676 0x1ca449687051522 0x20ec3eb8af30e66) (w 0x197c76c88390636 0x211412b88430a7a 0x20f40fd884d1096 0x296457942579682)) (q (w 0x95c41080671096 0x95c55988209077 0x17041ef81e494b3 0x51464a82390b72) (w 0x2a846e5853f0a16 0xbfc52c84250696 0x212c32f883b0a1a 0x95c410806703f6))) (q (q (w 0x13ec56f81b483cb 0x156c278823902f2 0x16dc6cb85bf0a5e 0x11ec48242ff8a72) (w 0x1fd42c3858902e6 0x20ee1f789d889f7 0x18aa17fc65f05fe 0x156c189870518fe)) (q (w 0x2a7452b82b10e2a 0xbfc1b1843b01e2 0x19c80588411542 0x174451d82571042) (w 0x13ec6cb84f10bb2 0x20f40f285390cbe 0x13ec6d5884b1682 0xbfe42581e50cbe)))) (q (q (q (w 0x13ee54887691409 0x241a3b4c0d70575 0x39447ad490589f2 0x11ec3dc8473048e) (w 0x14fc1708a091492 0x20843fa8dcb128e 0x241442581e504ae 0x30ea0f2c84b0cbe)) (q (w 0x2d247128247846e 0x26843a8814919c6 0x1b7c360892d119a 0x241638a870d0e16) (w 0x23342b1c56314e1 0x1dd4072868f125a 0x24bc67149078db6 0xfc41f989071822))) (q (q (w 0x2a8403389051e46 0x210c0fd884d108a 0x210412b882105fe 0x381c28b41e583ca) (w 0xffc7ad41fb89e6 0x2a845f9425787f6 0x309a17fc06709f2 0x79441f884b0896)) (q (w 0x212c4e982ff1042 0x24164e9884a85ff 0x112c483c53f0be5 0x198417f8841120a) (w 0x79642581e5107e 0x2dec763892309d1 0x386a17fc4a90256 0x384c3dc49058a8a))))))) (q (q (q (q (q (q (w 0x208424f824104ae 0x1c1415b80d70a4a 0x2f1458f87a71072 0x213417f87d7132a) (w 0xe32104c1e50412 0x34fc39442ff86da 0x248e02e8390893f 0x5dc3ad81791739)) (q (w 0x16fc2e0857b0ab6 0x25cc6cb417789e6 0x251e23482dc925f 0x28161b18aa11539) (w 0x18ec3d984fb0f5d 0x12242488ad089f7 0x14ac0268ab894af 0x296629a84f51d66))) (q (q (w 0x14a4295804d1495 0x177423586149497 0x10ac070446b85ba 0x1cbc34b86df071a) (w 0x21042058a710e66 0x27b447d442b80ce 0x159c6054ab395f2 0x2b7e45e84ca95a3)) (q (w 0x2bce3b98e3f06fd 0x28ba57cc0cf0f09 0x35c224478f8f1e 0x17402a866e9683) (w 0x13547488446973b 0xf6c1ee8779107e 0x1de441f4c2793a6 0x309e6138e6d18e3)))) (q (q (q (w 0x31fe77e8eb50549 0x379c42689951705 0x136c12b846108e2 0x31c4613884b07ba) (w 0x12c042811e984f 0xd342124c719ee2 0xdb41b38f08992b 0x10941c7840f19af)) (q (w 0x1ee42298063083e 0x1de441f840504ae 0x1e343ca892d0e26 0x210c1f788450bc2) (w 0x23b44694779984e 0x11c44ca8a4c91a7 0x21240f285ff04ae 0x37543d34c278ef2))) (q (q (w 0x8242fb4d3f8c3a 0x2124613883d0413 0x309e26a84db0ef2 0x1ca446a8dc91ffd) (w 0x21c26b9c40b083e 0x11843268d731c12 0x213426a84db07ba 0x1de4424883f184e)) (q (w 0x37560628ffe9ae7 0x35ce41f8d7304ad 0xf7e1ef83db11a5 0x1dcc324851d1c21) (w 0xf7c7ad84611c7e 0x309c4268d73107a 0xf7441f84db09aa 0xf7e3bc88490776))))) (q (q (q (q (w 0x212432485a30be5 0x136e23083dd0ef2 0x14761b18aad0e59 0x168e67f82171dc5) (w 0x168c6fa80c10da9 0x20847258839181a 0x210c28e8a691092 0x20f42038d15011e)) (q (w 0x19242bd8cbf162e 0x2a441dd84bf0746 0x275c3a589a10d2e 0x237c6e0833f0e9e) (w 0x118432683130e9a 0x132c3ab870507ba 0x7941ef84db07de 0x20e2047c7791092))) (q (q (w 0x16e42bd8e0b1c96 0x21342ff8545049e 0xe2c5a0446183ca 0x320c6cd834d0576) (w 0x11844108f2300ce 0x23f44eb86190ab6 0x1d343a5874f11be 0xf741f784cb080e)) (q (w 0x117c1d184bf0776 0x794047884d0bfe 0x11863bc884907be 0x38c31d821b1d89) (w 0x23f419f8c0d0532 0x1d2c3828a910d2e 0xbc417384cb0eae 0xe9c18d8b1f002e)))) (q (q (q (w 0x2ec06b80cf1072 0x21142308e3f1caa 0x17fc1ee83ef0fea 0x21240f2808f109a) (w 0x231a230c77907be 0x16407244db8922 0x49c04a84068a3b 0xc4c26d80bb0242)) (q (w 0x1d2c46a88fd118a 0x118441e8491098e 0x12fc1dd83dd07de 0x213423183a307be) (w 0x1de442481e5011e 0x12fc30b83bb08fa 0x1de442481e507be 0x1d5c34b8c18811f))) (q (q (w 0xecc30c44618996 0x170c27987751d92 0x15402e87410cea 0x1d3446f89db0712) (w 0x2354721874f13ae 0x210c43884cb0e96 0xf7c23081a90713 0xfbc3bc884903ca)) (q (w 0x131c6c28a6a898f 0x132c3a5883908c2 0x21242f583df07de 0x120a230c08f0ef2) (w 0x48207fc3e101fe 0x101c2318127012a 0x231418980ff1eb6 0x2ec32c884d0922)))))) (q (q (q (q (q (w 0x185c1dd83dd163a 0x1d5c34b808f097e 0xfbc265874b11fa 0x1de442481e507be) (w 0xadc7208388812b 0xfbc23080951042 0x1de442481e507be 0x246c59f40959072)) (q (w 0xfbc32c884d0922 0x1de442481e507be 0x11f204ac095011e 0x395207fc3bb0746) (w 0x1d5c34b85ef155a 0x2ec6fa43898996 0x3c8a1f0c4cb0e9e 0x24c6d580f103aa))) (q (q (w 0x16d4094811f18e2 0xe243a789d70b4e 0x112423184070902 0x23c2d884cb07c2) (w 0x3fc7ad845f07de 0x79430b83df097e 0x1de442483bb07ba 0x3aea047c095107a)) (q (w 0x382c14a8ae10b9a 0x2662049c5ff0636 0x211475c409585e6 0x1e3449687970d2e) (w 0x18bc2ce862c81ff 0x12cc25c8f5a8713 0xf7e25d884c87bb 0x101e2c584b71881)))) (q (q (q (w 0x343a230c34d0839 0x2a846be44638a66 0x120e30b81e51092 0x3592263c03d18dd) (w 0x124c73044db8252 0x169e0358c1c8b47 0x16c627a85371e05 0x16d613480d10559)) (q (w 0x16ea2f5cf4d1c29 0x35457c46d58a82 0x1de609489948e5b 0x65429d815d1cd5) (w 0x231e69284c482bb 0x134a469c0850135 0x13fc54e8cf31aa6 0x233436f875718f2))) (q (q (w 0x13cc34786930d2e 0x3a2c11a89de89a7 0x169a535c6090c9a 0x21322d3c24f0252) (w 0x1b9c3c84aad9a96 0x2be63a6892d0eae 0x82e27a85370415 0xae01583c306bd)) (q (w 0x816168820519cd 0xacc29e8d09142d 0x25a21e1c161032a 0xac24b4c0e50036) (w 0x654474852f087e 0x1434364443f8a76 0xa941f18d2c8d93 0x2cfe2e48e00962f))))) (q (q (q (q (w 0x19e220cc41913a1 0x274613082830546 0x66c38c82350561 0x13d45c4852c846b) (w 0xa0a5c4c4170016 0x306613082d1053e 0x1a14460827b1f25 0x105c2e9800509ea)) (q (w 0x2e2429540ad815a 0x13d405580ad1832 0xf9406882a48157 0x2c296852b0562) (w 0x98405585dd05b2 0x9f46fc40ad89ea 0x274405388c11713 0xb7416a82d9015a))) (q (q (w 0x98427a80ab0bba 0x83c6fc82868157 0x7b4056c1690a0a 0x4413084f50336) (w 0x9f47ae49d18156 0x29c11a82ad03da 0x2744055801104c2 0x83c14340a789ea)) (q (w 0x8d2107c1690a0a 0x29c10781ed019a 0x98427a80110156 0x5b46fc8ba4814f) (w 0x7b420d8bb48157 0x37e42b483a3050e 0xc0b68505054a 0xe247778502841f)))) (q (q (q (w 0x8d44f48565201e 0x67c296852b0096 0xe2627a8e9b04c2 0x29c1c480190e8d) (w 0x274609e8f608713 0x35dc44684911d09 0x237c7fc895a976b 0x124c3c682f1125a)) (q (w 0xc5c18e89c1091a 0x21d46e18e850bca 0x17fc5da887b10fe 0x220c6bb88b6976b) (w 0x274440d4bb5976a 0x1654152852c9833 0xa1c4f4819b0e32 0xe24001816d1bf2))) (q (q (w 0x223a1c4c26109ea 0x22d445c8881133a 0xe265da8c190712 0x4fc0cf820f0689) (w 0x13d429585290e32 0x1614107c0a704c2 0x98427a80ac8e33 0x16742cf84e4815b)) (q (w 0x117c1ce835f0a06 0xb642ee841b08ca 0xad4158844f0712 0x67c2968b670096) (w 0x15ec053826109ea 0x35dc437419f841e 0xd0c281859d14aa 0x29c27a819f0e8e)))))))) (q (q (q (q (q (q (q (w 0x2b438c81ed041e 0x119422f84e4833f 0x16742cf85dd0012 0xe2422782d50b0e) (w 0x37e415a835d050e 0x5b405585070a0a 0x13d40f68719033e 0x2b4107857b04c2)) (q (w 0x8d43e4852c8157 0x13d4055819b0b2a 0x2e1a055c20f04c2 0x295440b8dc31cf2) (w 0x3064282859d06c6 0x4fc79888011e8e 0x83c2bd80ab027a 0x98427a850d09f2))) (q (q (w 0x1e5c3608b068157 0x67e38f886f0bce 0x3b0a107c0671bd1 0x161c004423586f6) (w 0x67a1c4c34306ba 0x5140b6859d14aa 0x2a5c1c485070a06 0x5e40cd80ad03da)) (q (w 0x14b474185291e8e 0x2ac11a80a704c2 0x2a5c806419b89ea 0x5b4283835d0012) (w 0x29c13080ad068a 0x66c1ba84f5046a 0x23d470e40a78156 0x13d40538007027a)))) (q (q (q (w 0x2ae20a8a32814f 0xa1a056c2f3066d 0x18ea0cdc1690606 0x3645cc419f9312) (w 0x1c6600c88268713 0x29a3e4c1691de9 0x35dc41e40a78a66 0x6443f49899092)) (q (w 0x2c1e1a98ed49467 0x2e1e1588f53055d 0x256a5dac2410a49 0xcec3108219075e) (w 0x30766e08c330682 0x309e63180530cdd 0x15946058e271ec1 0x31be46f8bc49883))) (q (q (w 0x107a0d7c535035d 0x26dc4bf8c718812 0x101468c497f8c12 0x4f43cd8606936f) (w 0x4bc62e41438286 0x20241a581428c0f 0x25fc40d8d7d1afe 0x300410a86c68287)) (q (w 0xa547cc82968f37 0x19a42078a7092ff 0x317602a805d0d4a 0x320e23c865714d5) (w 0x71e2c08ecb038d 0xbc419c81f70c35 0x8961128d4483ef 0x48a30dcd570841))))) (q (q (q (q (w 0x8040394ce781d6 0x12b609684ac80e7 0x32ca374c4790dd1 0x14cc3224cb38caa) (w 0x342620a8fb68c8b 0x3ab2403c8071b6d 0xdd47ef4d0f897a 0x27862a689e09a33)) (q (w 0x3b9246bc12911ad 0xd9459543c18782 0x31861a98c609657 0x1a1a0aec00702b9) (w 0x30406346878482 0x1d060338740818f 0x3072696cc2d1cb1 0x8a438b4c1d985a))) (q (q (w 0x369a6abc5bb0a56 0x1e326b2c65d0c1e 0x36ec3014d73957e 0x15fc2a686c515c2) (w 0x2f6e1938bda8c07 0xc9a11fc2f1047d 0x12bc5ba41438286 0x293c114852a96eb)) (q (w 0x11c4d942298ba2 0x3e32152c2a5001e 0x26ce27a8e3102c6 0x18725d1c1dd1745) (w 0xfec6464da78c02 0x6443b4db787fe 0x17fc0fb8c8e9bd3 0x1eb446f87b30e0a)))) (q (q (q (w 0x34945ce80e4991f 0x39402e85569beb 0x300c33b45578e36 0x37f6072805d00aa) (w 0x206040856f0795 0x1912703c0c5122d 0x13d4101800f06f2 0x13ee18d84fa86f3)) (q (w 0x337618d8cdd1c15 0x5b40b18ae31aad 0x14cc605836b09ea 0x384e29f8e1a9c23) (w 0x8ac1268cfb03d9 0x198c20285bd040a 0x385615c8e408457 0x5fa02dc05b01c1))) (q (q (w 0x96c2e3828d03ee 0x12a4374417f84ba 0xa3600c887904bb 0x21e270ecb9d0d8d) (w 0x3ea47a84e258032 0x1a3a713c47907fe 0x316c1a98e3f85a6 0x210c70288931c97)) (q (w 0x13ac713860b12de 0x11e414687c50cc6 0x1f161708978851b 0x389409584a90519) (w 0xf561ea8b42851b 0xc6c14a817f0531 0xf4c1e88d4482ff 0x2d0e7af81ec87a7)))))) (q (q (q (q (q (w 0x3e4a713c5d904ce 0x11dc7a74e519d62 0x2fcc4838be49cb3 0x20d432d844b00ce) (w 0x13b2730cb5d0a8a 0xbfa274c4e90776 0x356c38d89e5173a 0x1c217fc40d081e)) (q (w 0x10a46b34e67915a 0x241441a44298636 0x24140388880920b 0x36a482c8ad106a) (w 0x15ec70540db818a 0xa642e381790a56 0x36c37887b1052a 0x31418d84f50a6a))) (q (q (w 0x36c7d6889a81b7 0x24142188067114a 0x359e7d6890481b7 0x2294477c8ef18fd) (w 0x22e421389050862 0x36e6b3889b01b6 0x111a6b3c4a91f1d 0x7ec1b184a91606)) (q (w 0x229444d8be50302 0x24140338e091c26 0x398445c831b0896 0x12fc19680db1102) (w 0x2c0e0b682ba81b7 0x2af62058abd1c99 0x112c44090111209 0x1ccc2e58b0c9cc3)))) (q (q (q (w 0x260e0a68f411306 0x260c0f2832d1bc1 0x241406d885f097e 0x10f206dc89b1cc2) (w 0xad44a9443d96ce 0x36c1968906920b 0x11b206dc4bf1cc2 0xed2236c0ed08e2)) (q (w 0x33b439943b5832a 0x1b7c61149078aa6 0x33b61208cce961b 0x24be32c8585125d) (w 0x398630784b50c99 0x17e273cd0111069 0x399c73c4e83856a 0x11245a08fe09ccf))) (q (q (w 0x219273cc4150966 0x105c33c80ef13fe 0x103c78440ef84ca 0x996212841f081a) (w 0x31b233cc2610559 0x1c147078675017a 0x17a43cb869718c6 0x328c02c824290cb)) (q (w 0x35a433986750da2 0x1c145488a031d96 0xb9417780c1017a 0x17a43f38c6d0f2e) (w 0x25e4b4809680b3 0x31b4060886500b1 0x1ad43bf858080b3 0xb1c0818ca90316))))) (q (q (q (q (w 0x71a432c2f90592 0x17fc6e182e71952 0x1e2c47e87971522 0x21940f9831b0bd2) (w 0x25c0f9878b11fa 0x280c7658c6d0182 0xc6c5488c0d0e0a 0x1f9c2f487970d2e)) (q (w 0xe144c2409780b2 0x21964c584248fcf 0x1092654c3530ec2 0x31144244e8b8e66) (w 0x107c4838b109d37 0x122c247840b072e 0x20e42fe8e74920f 0x3cec42686190cb2))) (q (q (w 0x122424883af1092 0x1e9426284cb0bca 0x24b44c5874d0f1a 0x399c20584610e66) (w 0x20f2230c83d13a6 0x241c2624e7591f6 0x118473a892d0e9a 0x2ab2230c83d108a)) (q (w 0x30cc3d38705190a 0x157c55549079092 0x15e22afc23d05e2 0x3aaa108c2110792) (w 0x112c10443c98922 0x15e62ae81ea8413 0x2aae2bd85ff1c15 0x19946d68aa10855)))) (q (q (q (w 0x21340dc8491107e 0x79421888430cfe 0x10ae0d482bb1072 0x34e6173825b1a71) (w 0x39d646c88d51e79 0xcde0f28995066d 0x3c2a5d3cba71b51 0x93472d4da98baa)) (q (w 0x23480888209cb7 0x3ab6238800e811b 0x8225bec12b16f9 0x826046883d0cca) (w 0x24a761c4891419 0x1d343a58a9111fa 0xdfc3b940938eae 0x1ee23b9c3a31cfe))) (q (q (w 0xf841f783f70b4e 0x12242218a3f0fae 0x21342ff831b141a 0x10540f280030ee6) (w 0x39521f0c209107e 0x17fc18d872d1d86 0x169e104883f03ca 0x169c42685eb0ee5)) (q (w 0xe7620a839d07c2 0x93c19f87530f71 0xf86104883f0472 0x846fd8fe30215) (w 0x39440e885d70046 0x1e6c14c402182ca 0x1e9c0bc81a71522 0x156c2b486190042))))))) (q (q (q (q (q (q (w 0x5c001828b0c2e 0x44408a8dfa8043 0xac79585d70226 0x11f4010850b0a0a) (w 0xe7430b88451eb6 0x241c51f87d702ca 0x17fc4e482f105c2 0x8240f2854507c2)) (q (w 0x142a010c5df0636 0x594010856706ba 0x2b842a740218a8a 0x241c24982f112b6) (w 0x21146048a0d1392 0x7942ef831b0bfe 0x446104883f0a8a 0x44e1f98c5712d5))) (q (q (w 0x210c01088410222 0x86104883f03ca 0xdd42c38fc514ad 0x37f208ac209107e) (w 0x29c423ec7330d2e 0x2ec6e845a78812 0x2a842d384430bd7 0x169e42283971082)) (q (w 0x169c2b3835d1b3d 0x124c08a80090756 0xe746048a0d0912 0x7942ff831b0a8a) (w 0x860108209107e 0x352a08ac5ed16e5 0x17b642685a78a8a 0x1bb441c40218042)))) (q (q (q (w 0x32e454940218042 0xddc00783ab0222 0x124c4218409068e 0x110c407844705e2) (w 0x2c7c5068c091a86 0x21342ff831b0e5a 0x79442287f50b4e 0x1bb441c839d0042)) (q (w 0xf7a010c209107e 0x13143a588fd0622 0x79401084890223 0x1bb441c8209107e) (w 0x824088883e8043 0x34f2088c48903ca 0x20fc06b84450812 0x44441c84890412))) (q (q (w 0x158427c8a048223 0x19cc3b883dd0756 0x1c144eb82e71c32 0x1d5c3a788e103fe) (w 0x20fc42284c511c6 0x122401088210412 0x12ec42685ff0222 0x103469e411183ca)) (q (w 0x3a1417382f115c2 0x29c21cec5ff11c2 0x111c20483631a4e 0xcd469443dd8886) (w 0x1a3c0c08b01157e 0x2ec06b80e31072 0x7940338aa107ba 0x210408880211042))))) (q (q (q (q (w 0xf7629c88430a7e 0x30cc6e08ffd1559 0x1d343d284c5046e 0x1ccc496898b0e0a) (w 0x82441f884507ba 0x107c010882103ca 0x17e43b484430812 0x86010811107ba)) (q (w 0x446104883f08c2 0x79441c87ff0bd9 0x8441e8209107e 0x208437681111042) (w 0x97c62740218222 0x2fc3a683d713c2 0x131451682e7063a 0x157c6888a0d122e))) (q (q (w 0x44624885ff1232 0x31f44ad8cc90f65 0x8f44888ba084bf 0x252470c43d785e2) (w 0xa2c422811087bb 0x794104883f0856 0x38644a483c88223 0x1b1c631866e8793)) (q (w 0x10ae29f8d4a87bf 0x1772230c3ef040d 0x2462057c469015e 0x124429c8d970af6) (w 0x20f4492884d0bfe 0x11a6104883f03ca 0x1d2c29c88fd1e09 0x794104883f098a)))) (q (q (q (w 0x3aec3a682368b4f 0x92c77f87848bdb 0xadc0ca8f070b6a 0x1bb629c87f501ae) (w 0x1eb434b8c570aad 0x211441c8e0b0f66 0x3ff2396c1e50bfe 0x27243d982e70e0a)) (q (w 0xfcc69188a10c76 0x2084033855f13b2 0x15ec39682350dda 0x21141a985391b2e) (w 0x123424981e50bfe 0x157e104883f0b4e 0x323c46f8ec91141 0x1d4e3ba85ff0f5a))) (q (q (w 0xbc426d8a490f71 0x3304450833703de 0x348c3a981030c76 0x7942ff88450fea) (w 0x2084104883f0912 0x39e44eb838a8207 0xd3411b8f5b0e9e 0x82441f83ab07e6)) (q (w 0x1d4c7058838866f 0x19c19b8d230206 0x7942ff88451042 0x36ac2bd85350b4e) (w 0x21042318209107e 0x8dc6fa43378abe 0x2a4434b8933181a 0xc6c70587b30f62)))))) (q (q (q (q (q (w 0x7942ff88451072 0xcda1c5c209107e 0x15ec1c582350dda 0x169c104883f1b56) (w 0x21342af88410a6a 0x73a19bc92508d2 0x21cc127835717ea 0x1ebc38d87b90e72)) (q (w 0x36fc472875907ee 0x12446c2893d118a 0x21341898b2b0bfe 0x261c32c8f9b0176) (w 0x1fd405482b7032a 0x794104883f108a 0x2772234c83d0a72 0x104412f83f106ca))) (q (q (w 0x4441e483d711ca 0x79442285ff0922 0x4460338209107e 0x375419384611961) (w 0x34542c2892f0912 0x2084088884d0cb2 0x82441f87f508d2 0x44641e85391082)) (q (w 0x3a2411c874b0271 0x24bc2448313137e 0x213432c8d150b0a 0x20f408888390ffe) (w 0x14e4104883f03ca 0x4e625d8d148223 0x20fa12fc209107e 0x7942ff8209141a)))) (q (q (q (w 0x23f461a833e86cb 0x1d2c3828c5711e2 0x17fc42287570e9a 0xf8480543c983ca) (w 0x1fd410385bf1f16 0x2d0439643e18626 0xf84230c57b0a42 0x12341e484cb07de)) (q (w 0xc4c1b284890926 0x14e42eb8209107e 0x13d4420825f109a 0x396c23085be87c3) (w 0x132c1f783f70f72 0x124c24683c915de 0xd9417089950912 0x82441f87f51392))) (q (q (w 0x213429c85d70bb2 0x79427a884104be 0x1fbc47144618ba2 0x11244ec848907de) (w 0x2084078852300ce 0x20e405480d7193e 0x20fc1f084610636 0x14e42eb85d90412)) (q (w 0x3c60f2825f109a 0xc6c41c80d716bd 0x11860288bf287c3 0x396c0f68079013e) (w 0x256c3dc82150ef2 0x132c11b83ef07ee 0x124c24683c915de 0xb844ca82e705e2))))) (q (q (q (q (w 0x1fd41f089c906ca 0x1764104883f108a 0x13d4420825f109a 0x280a1f0c5d103ca) (w 0x37f410d86950e06 0x2d02234c8390e5a 0x256c23480d71b0e 0x12341e48237072e)) (q (w 0xb9c17884890926 0xf8418989c906ca 0x20fc42280f10bde 0x842eb85d90412) (w 0x13d4420825f109a 0x13d40888aa103ca 0x3c619b85d909e2 0x18545a083a31cc9))) (q (q (w 0x2b8424f41118ba6 0x3ccc2ff85ed14e2 0x27240f782e70222 0xab41898f8b064a) (w 0x18cc30b80d70556 0x23c43478dfc8223 0x44412fc4691072 0x1224249848d072e)) (q (w 0x2a842268113073a 0x20fc01088450fea 0x79427b88410412 0x97a088c0f11086) (w 0xe5c6fb8821056e 0x44c1ce8493091a 0x79442281111542 0x210c4208209107e)))) (q (q (q (w 0x3fc43dc411181e2 0x1d342ad8c8b0996 0x1cbc49681eb0dbe 0x20fc3008c3d081a) (w 0x17bc2f881e50412 0xd9c56241eb8042 0x37dc410425f87e2 0x2fca0f5c1eb066f)) (q (w 0x1d4426243658fce 0x208454e849d0dbe 0x134c6fe8839056e 0xe5c367874306ca) (w 0x2a84089825f03d6 0x82441f8845084e 0x3c4421884103ca 0x1c2c4d086c883d7))) (q (q (w 0x1a0c20981c28793 0xe346798055173a 0x211438d83c91c9a 0x82441f825f09e6) (w 0xfcc2ae81a28387 0x122c2088a2c8347 0xe5c35581c28793 0x13cc422825f0346)) (q (w 0x82441f81e50792 0x276c3a0874a8347 0x2cac1f884c5018a 0x1b220e1c4f3091e) (w 0x11521f0c73b0ed6 0x154c1f08e43173a 0xd5c0e183970e36 0x21141e481a3069e))))))))) (q (q (q (q (q (q (q (q (w 0x21c4104883f03ca 0x210c42081eb107a 0x93c0bb41a381e2 0xfdc3dc83370a8a) (w 0x2a8432c898507de 0x20fc088884d0346 0x3c442188410412 0x2a745fc84c48223)) (q (w 0x1cbc49686df0e9a 0x5de6e880bb084a 0x15ec0e781790a29 0x5142e085bb0bde) (w 0x1d7c63c84ff0ab6 0x1094394872f1342 0x5dc4108545049e 0x26141f783f70f72))) (q (q (w 0x82441f80211542 0x3c4421884109e6 0x82422681110bb6 0x290c01041118042) (w 0x273c0eb40218412 0x57c7b2824b0782 0xadc06b8e9d1e0e 0x8dc57041778a86)) (q (w 0xc6c6048d390126 0xfcc1a68a808127 0xb9c57086c7173a 0xe2c2bf8093017a) (w 0x2c7c6048a0d05e2 0x17fc0bb88390636 0x20fc42287f5109a 0x44407888430412)))) (q (q (q (w 0x24e0f28021107a 0xee46338ad50619 0x17042248213011e 0x3d9412585d70056) (w 0x2f8c2b48f5f02be 0x1fd405d84bb1bba 0x4442a180f10c2e 0x794010883d0cb2)) (q (w 0x3d941a58dd0811f 0x1fd425d8ddd17c6 0x8441e8659011e 0x344a047c0930222) (w 0x19646ee8be30ad2 0x24e29f87f50976 0x2b82081c1030715 0x18dc4e482e705e2))) (q (q (w 0x21341ce848d0206 0xfcc1fb87b90126 0x208403389db07de 0x210c104883f011e) (w 0x20f408884f901e2 0x992010c1e50042 0x132c3a6808f925a 0x40e1c083648127)) (q (w 0x1ddc1cb85611269 0xdb408180928223 0x2114104883f06ce 0x8607888430042) (w 0x3fea049c4891a29 0x8474d40f18042 0x5de03c8b2c8207 0x272081c1031041))))) (q (q (q (q (w 0x114422241a3825a 0x34dc2eb81c38952 0x846c083630a5a 0x3c9c550868283cb) (w 0x35c0f2805d18ba 0x1e5449688cd0e26 0x6a427c85e50f1a 0x84424853b032a)) (q (w 0x9a456582b083cb 0x1e140f6841701a2 0x7ae3fa816502be 0x370c1898e27193d) (w 0x15ec0f58f611096 0x13d477085b1109e 0x65429d81e51082 0x2134046883d0fea))) (q (q (w 0x2e1a0f2c0211092 0x370c189802101ae 0xe341a588f31096 0x179c03387950e26) (w 0x21242868b4f06c6 0x210429980211042 0x39ec0b5836a83d7 0x3d6c20b85670f0a)) (q (w 0x8d42318e791682 0x351424484f50a66 0x21242f2878b11fa 0x11445ac42098042) (w 0x2da46208c891cba 0x143401088f31ec2 0x210427a8533046a 0xcdc104884a866f)))) (q (q (q (w 0x15ec42081eb0a4e 0x794426808d107a 0x1aac1e9811083d7 0xd547b081591096) (w 0xe340a281f1069a 0xd8c0d981b514d2 0x14cc295852902f2 0x1b0446f88fd0e26)) (q (w 0x1e5c3c6878b0f2a 0x13d40f585e700ce 0x212442688451082 0x7ae01081e51042) (w 0x1c6c38384c706e5 0x308c61e8a9d079e 0x1c4c496835300ce 0x179c3c68c570f2a))) (q (q (w 0x84424850d108a 0x2c1c6718c3a8413 0x2a741e78ca50292 0x8245508f2300ce) (w 0x1e54360892d0e26 0x13e42f387970f1a 0x2340f2882103d6 0x1a0a046c0211092)) (q (w 0x29c402e8c5d0b92 0x10fc328414981ca 0x2f9c2c285d1065e 0x84a046c103011a) (w 0x325407f41e58056 0x1e344968e6d079a 0x156c550881081ff 0x3fc72e86311082)))))) (q (q (q (q (q (w 0x21242f284bf1e36 0xf4475c41eb8042 0x211426284cb1ff2 0x237c49687970d2e) (w 0x17943ca89330f1a 0xcbc623884b1092 0x844c4884d0976 0xa9c73284488413)) (q (w 0x19745b08df30ba6 0xcbc25d8209107e 0x262406b808d109a 0x1f1c42442098042) (w 0x1dc7ad43378042 0xcdc3dc84ad025a 0x64c0df81c50f0a 0xac415582570582))) (q (q (w 0x35c2ed8417082a 0x3a9203bc0211312 0x4b475241c5895a 0x7141bf8047024a) (w 0x1e5c34b80770892 0x35c424808d0bca 0x11e01089890952 0xd2c5508f651041)) (q (w 0x18c4cb838d0482 0x21242f287950e26 0x15a436a40778042 0x360462e8682838b) (w 0x210455084f319e6 0x1b320e2c1a9038a 0xf4c2bf81111866 0x15a4115884b1b86)))) (q (q (q (w 0x83c6c083ad1542 0x714410806714d2 0x1dc3dc8405049a 0x1fd42248363136a) (w 0x237c466892d108a 0x1c4c3c588fd0f1a 0x212442185e50f2a 0x20fc31980211312)) (q (w 0x10f203bc1ef0626 0x712107c5db0582 0xd8c4da820f1f0a 0x95c04688430fea) (w 0x7160108989082a 0x1ee2107cf5f16c9 0x29fc11c82410346 0x3cbc020804502f2))) (q (q (w 0x83c41082c116e2 0x175c20a8257038a 0xcac7c580770812 0x20fc2548047064a) (w 0x24b43cb86c10fea 0x1e54389878d119a 0x35c424808d0bca 0x82431980211312)) (q (w 0x35c7a58442808f 0x1e34496845118e2 0x21242f287951266 0x11c25f80211312) (w 0x7dc24a8602808f 0x1de2be85ff118a 0xbcc046cc1d0995 0x30cc6e08fe88347))))) (q (q (q (q (w 0x8263668110838b 0x83e1f9834d0a91 0x172414b8d350a2d 0x19ca115c5cd0812) (w 0xec13242c18632 0x107c2e68293052a 0x24b43cb8a91108a 0x1e5449985a30f1a)) (q (w 0x11c41c883f0bca 0x20e418d80211092 0x3584424403b808e 0x3ae2192c83f0042) (w 0x1e5c34b878d125a 0x3fe426583d10bca 0x237c4968325108a 0x17943ca89330f1a))) (q (q (w 0xc960108849107e 0x40c24185410fb5 0x20fc2f2803b109a 0xc9442580211092) (w 0xc965b489568077 0x24b427c8aa10849 0x19743fa8be2866f 0x69a1a7c03b094e)) (q (w 0x73c0eb83578082 0xd96125854102be 0xd3c1b283371081 0x40c0238021057a) (w 0x3c6078878d0b1a 0x210c01d84bf0191 0x17943ca87130f16 0x2124023883d1072)))) (q (q (q (w 0x18cc07880c98042 0x32631980c881e3 0x15042ad8b491081 0x95c46685bf0b7a) (w 0x1844307878d1f0a 0x32425386490bca 0xec3fa865d01e2 0x210c08180211092)) (q (w 0x101468f83908193 0x156c2de80f187de 0xec4208aa11692 0xcde2ad8a2e84af) (w 0x13e42a08fa30b72 0x2334421810304ae 0x1e54389878d11be 0x2124064884d0bca))) (q (q (w 0x303c41c42578042 0x30f4088434f808e 0x1d2424c839506cb 0x90c1738e3286e7) (w 0x1f1c1b986d90d9a 0x23140fb857f0afa 0x198c42585ff1b86 0xec25f884504ae)) (q (w 0xc6c42181030352 0x1e3446f892d084e 0x1c141a7878b11fa 0x11c41c85e50f2e) (w 0x32442680211092 0x3cfc5488c5484af 0x212c2f28dc30f2e 0x212441e89d3018a))))))) (q (q (q (q (q (q (w 0xdce02388390042 0x370c4258e4f03d5 0xc6c1b982570af6 0x20e442180c9109a) (w 0x8442480470076 0x7ae18d8ae48193 0x7ac2bd80f10b7d 0x24b447e8713069e)) (q (w 0x1e343c587950e0a 0x179407f8ec10f2e 0x11c01d88390cc6 0x212408180c90a76) (w 0x71c50140f18042 0x7dc4628c3307b2 0x1c1454888df11fa 0x370c3cb878d0f16))) (q (q (w 0x3c442585ff0bca 0x11c41c88450636 0x32428680211092 0x845ba884c8043) (w 0xec3fa81030192 0xee0608f348043 0x1082023cc5d02a9 0xf9c2ac40c993ca)) (q (w 0x3fe33189a481e3 0x1aca081c4ab1f4d 0x331a0aac25505d6 0x331a0e3c46f08ea) (w 0x36420f5c4a10956 0x2e6a12bc4f50a66 0x198c4d5434f8b0a 0xe2e0a2821286e7)))) (q (q (q (w 0xf2a1e4c9fb0041 0x25821e5c4030ad6 0x399c44043e19ce6 0x104e2c281ae8823) (w 0x10f671b8add01c9 0x278221fcc011a49 0x128c236445595c2 0x6144b1822688d3)) (q (w 0x11b6190821f0afe 0x89a241c9691801 0x87c2bf8185183e 0x12c472a421f8642) (w 0xc8617b89c2844f 0x3ca224eca91182d 0x103400e83ad0182 0x37c26580e5081e))) (q (q (w 0x1a5c20f8425098a 0x24cc3c6892d0f2e 0x31a224fc5e50f2a 0x129c5ed44a19426) (w 0x17940308ca08957 0x220a256c8270f7e 0x35dc3ee44c79aee 0x14566bb8cc689a7)) (q (w 0x1486020803f055d 0x21d2291cd0b0041 0x35dc43b45598032 0x2c8c49082768abf) (w 0x17b64fd885e8b4f 0x383415c80210cbe 0x15ec742460396fe 0x218442984911b2e))))) (q (q (q (q (w 0x13d442886590cca 0x184642f8e0d0a6a 0x19942ce8d9710a5 0x3834282853509ea) (w 0x2dfc58184f50a6a 0x3b343aa46378c06 0x1c5c2958853033a 0x184429a84f51b2e)) (q (w 0x208a0cec6370c06 0x140c1a586119bee 0x14d427a819d0b3a 0x383432f86031c1a) (w 0x358c6208d7a833b 0x14d4805820b8416 0x375a301c65f0ff2 0x197c4c686379882))) (q (q (w 0x208a301c5350c06 0x214c22588512022 0x292c2df46ab833a 0x1b560188fce8d67) (w 0x1aaa36cc4e10d65 0x214c225885100e2 0xf220cec19d10b2 0x180c42f8535131a)) (q (w 0x14140b183c88d57 0x365c301885f0b3a 0x1aac29a84f5033a 0x1bb64fc84248d57) (w 0x1cb630183c910bd 0x3e4439dcbe115a1 0x36440f68263152e 0x1fe403385870b12)))) (q (q (q (w 0x14d427a819d1b2e 0x1aae39686ab1046 0x249443084911231 0x13d40ce8d970af6) (w 0x67635588510a6a 0x6742ff841310c1 0x35220cec60310be 0x38647fe895b07e2)) (q (w 0x1aae1718ed08c07 0x3b4c11b8c110c06 0x1a5c4ba87030eae 0x19c072868f0d2a) (w 0x249445c88ad0c07 0x20d4053802109ea 0x1d0e71383b48e5b 0x306439682b71dae))) (q (q (w 0x1cb627a85351986 0x3f042d48fd90e85 0x13d429a8cc3056e 0x106620c80128e87) (w 0x1cb43a8c0a70791 0x119e23386148e5b 0x18da167cfbd059d 0x1cb430ac65f1db2)) (q (w 0x105c6e7472d833a 0x13d411a8c8904d2 0x1d0c76b476b8a6a 0x169e2ff85a68e87) (w 0x1dce330844b195d 0x2c8a3bcc35d0011 0x1414139855b0b8e 0x262c0a286e70f4a)))))) (q (q (q (q (q (w 0x102c210861b0e66 0x198443a461b85da 0x36c44747858032 0x224417685a68f37) (w 0xf9c32247b98042 0x19162388ce70012 0x12143ebc6130d09 0x13642668645061a)) (q (w 0x1fb2266c0a709ea 0x169e01082ed0b4e 0x1e62322c12b0215 0x17f401085a70e7a) (w 0x1334322830d0d0a 0x7b43dc844b1f16 0x4f40a28029005a 0x37c4101855b0ad2))) (q (q (w 0x24940538d9f1dee 0x1e6c27a85351986 0x1b5480240298c2a 0x167c52c402d8a0a) (w 0x199422584d509c2 0x2414f87d6899b 0x2ae418683e90a5a 0x13d408584eb14b2)) (q (w 0x42e00180a70a6a 0x294a270c12b0619 0x1de42c385bf0472 0x8429a85fd0c26) (w 0x3d0c5a8459f814e 0xb7c20d829f0746 0x42c270859f1b9e 0x156c0158b4d0c2a)))) (q (q (q (w 0xc00282671e56 0x251c266856706be 0x1994016856903da 0x14d42738cc3014e) (w 0x373a085c4f50896 0x42214fc61308be 0x106c2428a1f05aa 0x251c08584d9053e)) (q (w 0x3cac1af8267000a 0xb42b4856703da 0x112c332802b09ce 0x13d429a8cc3014e) (w 0x2fec54c40058c2a 0xd2c002882905da 0x1e6c05380210052 0x119c6a140058c2a))) (q (q (w 0x1414018876b1b12 0x14d40f085690a06 0x3bca014c4f5124a 0x7b42b38267152e) (w 0x29c23180291cf6 0x185427a85351986 0xa60028ee9100a 0xb7c23288d70619)) (q (w 0x3e2c0798613143e 0x251c093402d84ce 0xb477983e307ce 0xa8c3828b3d0f82) (w 0x2c8c29585290f4e 0x3e2c2ad85670b3a 0x13d46618e7b03da 0x841768829100a))))) (q (q (q (q (w 0xd2c30d402d814e 0x2dfc01685690a06 0xa443a85ff1c1a 0x1e6c27a89251122) (w 0x29c01085350c2a 0x1cb40ce80051dd2 0x143a18ee0800b 0x10ec1674005833a)) (q (w 0xaa415785d91026 0x14f46998195056e 0xb621980de8053 0x2ad450c8ab50841) (w 0x3aa461340f390aa 0x67623c86308217 0x1b3214fc26f0575 0x643ee42cf85e2))) (q (q (w 0x1c644c1887685bf 0x5344ba827687c7 0x1b8c3af89288837 0x2972219c6e51316) (w 0x1f8220dc0670836 0x88c010445f9306 0x2882233c98308cb 0x260c442448584de)) (q (w 0x2b9a26cc005099b 0x1f0440180d702ba 0x20140f3868f18b6 0xbb40ca85390b6a) (w 0x57676c879b056e 0x261c01488cf1f49 0x2214402853902ba 0x20a415b8195000a)))) (q (q (q (w 0x214a014c85309b2 0xb8469f415d9f4a 0x17fc05d815d0f56 0x2954196867f1122) (w 0x8415a8e690a72 0x27220aec8530052 0x1f7a26cc7ab05c2 0x13643c080b51bca)) (q (w 0x23044a98b990626 0x22440ae8261056a 0x2954734867f065a 0x214c0148021056a) (w 0x260c44e40298a72 0x25ca196c83702bb 0x2fca26cc9250b0a 0x1c415d44e180c6))) (q (q (w 0x641f1407190b2 0x2d34014459f8042 0x167c1e480da8b4f 0x199452a85a7056e) (w 0x386c01480050a72 0x21422cfc5390052 0xa429c8e1b00e2 0x3c9401640718b3e)) (q (w 0x17fc010885905da 0x1c1434b86e711fa 0x21445a287330e52 0x39a47e18f1301b6) (w 0x844c1882300e2 0x167c00288550a1a 0x2634308402d8052 0x167c0028ab5005a)))))))) (q (q (q (q (q (q (w 0xa601485390cca 0x1302016c46710a9 0x9e2038c40b0922 0x349402b86df0e0e) (w 0x13045a9872f0926 0x17fc1a98579083a 0x10cc138405780e2 0x88c010814d05da)) (q (w 0x1c642a85cd0816 0x8411184911471 0x23f43d2861d05da 0x15c394898b07e2) (w 0x17fc2808071083a 0xd4c01488590a1a 0xb202bc00510aa 0x15c4308e7f1486))) (q (q (w 0x15e0028029097e 0x16a44d78d991309 0x1d540cb837b0a5e 0xb845ec88c312be) (w 0x17fc30b83530c3a 0x3f0c4fd8021131a 0x215402b882314fa 0x143429c8029000a)) (q (w 0x208c25f8e41089a 0xf22038c02900ae 0x15c41180710572 0x15c00c885e80af) (w 0xcec16288a080e3 0x1ccc37e86db0dce 0x10947e485a3046e 0x1a2c3ec8cbb1fd6)))) (q (q (q (w 0x536229885910c2 0xd4c0a684b11a29 0x208c15c802110aa 0x1bcc0028029005a) (w 0x217c03888510a72 0x16643dd414d80ae 0x18c59a4271849e 0x191c2e087bb07de)) (q (w 0x3e4213cc56b04e2 0x9e624482790972 0x365c2eb85eb0891 0x9e41a9858706ea) (w 0x21540168823029a 0x197c0388851000a 0x14e4014805710be 0x17041f7898484f3))) (q (q (w 0x9e47c8856b04e2 0xd4c0168823029a 0x15c42f865f00e2 0xa429c800510aa) (w 0x20d202bc0a9005b 0x1f52038c89b1306 0x964244890109b6 0x1d346a08001098a)) (q (w 0x17402a83ef0dce 0x2614399892d0f6e 0x29b46e8859917e6 0x260c3f88353084e) (w 0x2a0c301832c8153 0x5c405488091056 0x8402b8029084e 0x1429c802d14aa))))) (q (q (q (q (w 0x2954010805700e2 0x11340028539005a 0x27ec7048029097e 0x14e40168a550042) (w 0x8417688e080af 0x14ba038c4910bfe 0x259a054c58706ea 0x5360168029097e)) (q (w 0x8d42d48eff0689 0xa429c8d971026 0xb415b85b500ae 0x5346698826846b) (w 0x11920a6c00510ee 0xa4002827193f6 0x10ce06b8af684f3 0x1f52248c9c90626))) (q (q (w 0xb8417982831b46 0xad413083890922 0x9e601682791442 0x34cc1c483490769) (w 0x16d429c82610786 0xa0e01682b7032a 0x8d61cc85d90469 0x53413c82830791)) (q (w 0x9e6176841a829b 0x197c00284671135 0x8d2141c02900ae 0xa0c41a82b7032a) (w 0xb40a6881b1102 0x399c0a6c0570cbe 0x9bc03880570cbe 0x82038c029029a)))) (q (q (q (w 0x53421380710e22 0xb401484bf0a72 0x20dc13c802080e3 0x14e469985f9056a) (w 0x1444e8acf005a 0x53602b865900e2 0xcfc6318c3310f9 0x30c38286970f4a)) (q (w 0x2c44399898b017e 0x102c460831311f6 0x2c4211ac9fb0042 0x9c420582350176) (w 0x1456788b1005a 0x1c4014814d0bde 0x2ea2002c0570cb2 0x27ec01082610786))) (q (q (w 0x17bc0028837032a 0x19640388acf029a 0x220a002c02d00ae 0x239c7514029901a) (w 0x1c3c2818505128e 0x36442c4859d03da 0x2acc41b402d89ea 0xa600288830052)) (q (w 0x25b45688ff7035d 0x197c31b40578696 0x27ec45c832d00e3 0xfb4612414d8352) (w 0x2fcc03187cf0d16 0x9c60c8884e846b 0xbac3f689790469 0x29ec372423585c2)))))) (q (q (q (w 0x22744b6823511a2 0x27ec45c8acf0416 0x53441b8029103e 0x3a84014414d800a) (w 0x2a5c02b8bf2846b 0x36442c481ed04c6 0x13d4033881f00af 0x109c11181af0a6a)) (q (w 0x22440a680210052 0x11840ea4279846a 0x65c1bd852f0b52 0xa0e461895f0e8a) (w 0x73c3a2827f01dd 0x7341228d0306f6 0x1c3c17d81c10fa2 0xa440f82830602))) (q (q (w 0x844c682b91cd2 0x9e441b853d029a 0x8413c88371f2a 0x9c3c440ef829a) (w 0x13d44c689b31c62 0x19c02b41c18a6a 0x14d40d781c1106e 0x84014881f09ea)) (q (w 0x369c0d14057829a 0x2b3c1f882f30347 0x20dc29e898d0996 0x1c143a687a50446) (w 0x29b4399892d1316 0x3bc3f68057113a 0x53401082351122 0x14c029084e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3173083187703512612868),(2,16711999542),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,2072663),(15,1878034033519403013),(16,1474612),(20,139654688727166),(21,1613965),(22,42706297434959697310337973188503511188),(29,18790932487),(35,841829754009663420360179130372),(39,7305658333200229924999),(41,153937466695687),(44,572023680243523613),(45,153934379532293),(47,9445881522749269713084),(56,1139547610426417320),(57,1207024624592855044),(59,520014601475679303397539857311318202220606),(64,8117504253867792375965),(65,7674764365205163180177),(69,837764099563708551),(70,940940827135494306750597283900),(71,229255288569862),(73,1148554809680076895),(74,8389599261),(75,38387859362267956112711720),(76,62870636581021727692275848),(83,127008962437301),(84,1044962121573064870),(85,1139534965237276850),(86,68722698297373),(87,9224389968030521000091),(89,63475284052849770200481939),(99,56628540227591),(100,102762605728309663215173636),(101,9408654724793481052317),(109,138555177050236),(110,56825896815999337094086789),(120,15436669071),(121,13135613129711046983734),(127,9335124485567065891024),(129,9445881507354093674656),(130,762603102947862041928107343876),(131,12544173309378806464516),(133,14648255179535881527337),(135,7564052382712339865754),(136,1010273924621897149057988132908),(137,68726255525965),(138,631424987086797864001653383302),(139,7674638251220450508936),(153,130307497435268),(154,9445877007603427811493),(155,13691822245),(156,1148554809681043553),(157,23623114769),(161,1148522920622260345),(163,9445872513899338244253),(164,107606942992735544608718888),(165,262470492037476325645896499244),(167,93096733982828800314474549),(170,279253417023897629),(171,10773348923201055662084),(172,10773348927599370608644),(174,1144039658133823529),(183,810742502202318980),(184,7181353014),(185,9445872497402972487837),(186,1026919682362613892),(187,7674624745370176069774),(191,63144820938417884861338463624692416516),(193,13208332681418425835527),(196,262460819745340580137078677510),(197,10847144907794660253702),(205,9335083925129450070164),(206,9445872506202488275101),(207,572024230267830320),(208,819750800968704134),(209,940940827135494306749791830045),(210,1035923583082487942),(211,1035927981531652230),(213,8707908163812231250052),(215,1121527164602982526),(219,32040076400018327283007504),(220,572025878461734967),(222,56631627538454),(224,1121523316177674409),(225,9150589481488435691670),(226,114859759347119225349570614),(227,9335065932723589333078),(229,563017030409273404),(230,9187307307257403064453),(237,1806001728584532012),(241,6287809451552326257156648318681092),(242,8707750515283405938852),(243,229254952878133),(245,9408852910117939150934),(246,102266259734690),(251,14020966716627682312237),(253,3800484181234002763814),(257,1121522216464916676),(258,105016045478050),(259,1153052362061512877),(260,7707625166437680026093651579224108),(261,9445872503453977485474),(263,180326417145897),(264,138554371768461),(270,4464571480832150511656),(271,1052364497245899770231578312751),(273,1026920227353051177),(274,14093884498192558972975),(275,1148538315999994006),(276,631425288912419899384035377314),(277,886458768070675109866157563942),(283,23623114829),(287,175930249420817),(291,106390047409563339080712236),(296,67102135271651103980306574),(299,127008962420909),(302,1139534415212552337),(303,56631359037508),(306,186924090900486),(310,837769598330101906),(312,1044962122311000233),(326,1139537164662710374),(327,124826092322162294569361431),(333,1153061707238965410),(334,23018520584),(335,101717040758837),(338,549710062575035626820522451094),(339,1130507972356915350),(352,14352044305545041469484),(354,175942530408493),(355,1396149423549374502),(357,114859317102700197466578997),(359,15089999660526044921902),(361,126039962567322489535889461),(365,136349106503689),(366,124258908332187),(367,139102583488540),(378,1076474122878681250),(380,307041168527758110209454997532),(383,7261914758813403911698705398923268),(389,140203706269883),(390,138551150149788),(391,11363649245956488470569),(392,1720444885033271351),(399,1720444884026351671),(400,1391681012521934877),(401,38085074311363111413989420),(402,77380587548294986983702696),(403,1148522920622260386),(404,1148557008704020642),(409,1144045709810942134),(411,208923115118717),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(423,1148544913673797815),(424,162196755726342),(427,1035927981531652233),(431,13691822212),(432,15302434948),(434,8276164055483045252672902612484140),(437,129757876101284),(441,9335065933273479381197),(444,9187519006129992007815),(446,8301953676907440742550),(447,126457663250566),(453,8707709976289488240677),(459,1837526928123871308),(461,923326993851793540),(462,4686036001307006582860),(463,968378385838825650),(464,932334193106534532),(466,1823980390281453574),(467,986377388634980484),(468,119860593524899),(473,1639370194458026028),(475,15385070990219155111948),(478,827414),(480,76775349870719781284741294),(485,9335043405928150999180),(489,1720444885033164879),(490,1720444885033148487),(491,563017030408970281),(494,210564999929897),(495,693278460674062243941813731334),(496,36889768729767075243389153320981635214),(497,9335079439671092756533),(502,127008023109777),(512,8302034751047588880529),(515,140204712845519),(520,16913186940),(521,1148554809681158270),(524,8338856175002692501651),(532,38387453520383686658678806),(533,140204444524760),(535,1022608598670481767612419940439),(536,56630687752233),(537,1121514517467422901),(539,968375087236792383),(542,562979093835128840),(543,314468810091802611546893508612),(554,314470320990746151607964385324),(557,3449173),(559,1026906480504545308),(561,127008962699471),(562,1026874047126208553),(564,1126023616599310493),(565,9372081020809457844379),(566,1052357243690982082456530075695),(574,27450318903),(576,138553499295900),(577,14647975868945192624151),(578,92367365775400),(579,193520556818449),(589,8781695141208057888974),(590,1950104272545177622),(591,66527567814711),(592,12988039205703572562017),(597,77380661308241984993198242),(598,963862688898687062),(611,139652339056761),(614,1026943866785669161),(617,117658214146076),(620,1153061709051388094),(621,67103315912816914985099409),(623,102762605831893554693193732),(624,557073),(625,1540300898462031959),(627,127558852722851),(628,9445746397715736666272),(631,77380403053827703919190176),(635,15436906723),(637,4686022494356817502246),(638,3088485),(650,981902380337037433),(652,1612349146650828807),(653,3173213809135472132100),(654,18790621189),(655,633902377621617324592161013894),(656,855785096552194183),(657,77380587633839737316589620),(658,175930249445405),(675,562974695184695304),(676,180325276221481),(679,38387896273771052065546287),(681,224855966539780),(682,1153060608667254845),(683,10330654112321108541495),(684,139103255052384),(687,125358687854692),(688,1639370194458083372),(689,110025385198003785904521284),(699,3375126),(700,563017030409273421),(704,1648378493358686257),(705,1648386740299874350),(713,1117016417612955768),(716,794641),(721,193522570109007),(725,9445872500154973249752),(728,1040457422433755271),(729,32947139744644019507281964),(730,968375087236694163),(743,13209454080476299665487),(758,138550679355445),(769,572015433302319145),(771,9408852909568585605265),(785,196819762864198),(794,126035202667773253900558386),(795,9445872513349716844712),(800,77380587552798587014054061),(801,9482775003198496850098),(803,9445872504002122743953),(820,213856219611140),(821,153935319212039),(822,1139535514053419196),(823,218254266122244),(824,8560320698774472663204),(825,1751958533056086060),(826,222652312633348),(827,224851335888900),(828,828762948898177174),(829,229256563998828),(830,1720444882952634419),(831,140204444541112),(832,3449113),(833,881501563282706316697627066372),(835,34087612104721),(837,139102919516317),(840,1396149973305188390),(842,3514649),(843,3547417),(846,3416349),(847,56631157776466),(848,3514653),(849,3547421),(851,3252517),(853,20670013493),(854,3186983),(855,12818784316),(856,3252519),(857,633897239760711477158175252662),(858,3350823),(861,314468810091802611544410341380),(862,2433032),(864,3547433),(865,1769972931565568044),(866,1751958535203831884),(867,1783483730447679532),(868,886403153092134329877170602060),(869,1819512527466643500),(870,1842030525603495980),(871,1806001730732277836),(876,42540123653076979063923668305113956513),(877,1824016129241759820),(879,3481929),(880,68725315641373),(883,3547445),(884,1139534415682314385),(886,2695236),(889,139104932921528),(890,13208332681418425950249),(891,6510329897),(892,14093884496543895789647),(898,3547457),(900,3318111),(903,851279847053607069),(905,3514697),(907,71939646596776408078729384),(908,139102583586856),(909,1783483732595425356),(910,80273342496875),(911,756685010740740136),(912,1026900988382969956),(913,1134987379439861884),(914,9150593988936689303702),(917,9445795937860856701104),(920,1711554788598980716),(922,140204511453359),(924,3449175),(925,127008962617352),(928,15237474529527617470473),(930,1143994578694602878),(931,963850593599782998),(936,127008962437245),(937,122115638559063887429009484),(938,819735405523927094),(941,229255422976068),(942,3449189),(943,3481957),(946,1139538264174731440),(948,968375636791197847),(950,5963283469650676715366618245554181),(953,1139547610023682263),(956,1031444175261311109),(957,1035908187637710950),(960,1008886589873487968),(961,115461677083684206663426110),(962,1157564209166991456),(963,657604719426961424),(967,69827377963116),(968,186937646743605),(972,4612235516959112183837),(973,138555176222816),(975,3121193),(976,8120664112),(980,3481897),(981,1121499673590669445),(986,27985420348),(990,13909417045359224873001),(994,1153060606586363965),(995,991249),(996,9335083949869669720237),(1000,127006881996969),(1001,138548934582325),(1017,1121500773102297223),(1019,140204712976574),(1021,140204712927439),(1022,1117012568181407864),(1023,572025878663061559),(1027,9445872514449094074537),(1029,1040432680737775752),(1032,544994935452770372),(1034,1148557009912176828),(1036,9408974512256620175567),(1038,633901773380108981306104496285),(1042,66526225334325),(1048,14811038588914363713847305),(1053,114905475219464),(1059,1148557007630278818),(1063,1044962122311000230),(1069,1139534415682830481),(1073,9445804950009323200717),(1074,3514436),(1075,66524480446514),(1076,66524480462901),(1077,193520556679237),(1078,5),(1079,1116972980930379896),(1093,262474118076930293647676858374),(1099,11806744970122809753660),(1104,1819524075560099884),(1109,38387305919409498479910956),(1111,67102983902946036691419280),(1113,1153061709319774398),(1117,1540287703718486098),(1118,2891798),(1119,828761848849604741),(1120,855785096552554646),(1121,6936804533563372576901),(1122,1720444885033271358),(1123,14611406643272901992524),(1124,1711554783766782029),(1125,9445872501254350430382),(1126,3416421),(1128,169328817659957),(1129,7674638256168252833927),(1130,3383639),(1131,67102135271651103778979985),(1132,3383607),(1133,1148536114828992690),(1134,34088551882774),(1135,3416445),(1136,563017030140936252),(1137,572025879401341022),(1140,1071984270166614182),(1141,18791194679),(1142,1153061708313116883),(1143,1148554809681158358),(1146,127558718431395),(1147,871548175626963953976181620780),(1148,1148557009912430812),(1149,2785367),(1150,3383679),(1151,3137917),(1152,169328347856925),(1153,1035932930072174726),(1154,1121496924677128340),(1156,1612349146651205702),(1157,3137657),(1158,6912925718),(1159,270245118056046618),(1160,25568968752),(1161,32040076422541273759072332),(1162,140204712886460),(1165,210562987049040),(1166,108202661326193491427246103),(1167,9445881510652762488994),(1169,180325276221445),(1170,140204444541154),(1171,1148519072331514006),(1173,1148519072331612310),(1174,3416405),(1175,9408961001457939103841),(1176,1139538264443338948),(1177,3514721),(1178,208915598770267),(1179,34088887443509),(1180,6789217066326523355284),(1181,13909844948905871671304),(1183,20737433680),(1184,1153061709319864508),(1185,9150598491985956544632),(1186,1144014372185038888),(1187,124259176767643),(1189,1724912745834659862),(1190,69827377643549),(1191,77380661434337277001351325),(1192,1612356293946564646),(1193,828762948898046100),(1194,169328482099236),(1195,1153060608197492924),(1196,8120967248),(1197,32039854985043497118449708),(1198,9408839381174900383916),(1199,846777897163399315),(1201,13209264929289064030255),(1202,3088693),(1204,1261074419808641029),(1206,139653278580805),(1207,1153060607526084765),(1208,21476401329),(1210,3416373),(1211,1153060607593390268),(1212,1153060606586618013),(1213,2793781),(1214,369332556396904484),(1215,767611684168060962188527058950),(1216,14020088505353086992444),(1217,6778429481),(1218,6510215236),(1221,3514709),(1222,1153058409375244457),(1223,9187491980684071469263),(1224,3449209),(1225,175925551824943),(1227,8120680496),(1228,8389599292),(1229,8120844356),(1230,69827109331031),(1231,1013428677844189207),(1232,3383655),(1233,1720444883154198590),(1235,7342659925882862485639),(1236,1139534415481462938),(1238,22817570867),(1239,70126220762169645747806343),(1240,9445872513899069612189),(1243,9445746397716004708497),(1244,4685909891718528278550),(1245,8523620439),(1246,71333560125763489279221905),(1248,68727665008700),(1250,1612464595372122159),(1251,1396185707164614694),(1252,69827377479740),(1253,1139536614907093149),(1254,68727664451613),(1255,13691822217),(1256,139103724937379),(1258,1724930340168548422),(1259,3449161),(1263,1153061709319880926),(1264,4095636594410358423596),(1265,186937646686237),(1266,3911083585281550499844),(1267,208923115102330),(1268,1139514621721690274),(1269,8449437548707872874653),(1270,2793753),(1271,229256563998780),(1272,563017030140821564),(1273,238072252243997),(1274,828762948898160788),(1275,9445872497403442348194),(1277,1024053),(1278,140204712927415),(1279,118209647976595),(1280,175934544527408),(1281,175930383720496),(1283,1396149973036736550),(1284,1139514621251829917),(1285,13691822215),(1286,572024229395677246),(1287,8523395679932774629508),(1288,9224173766658688598148),(1289,23623114831),(1290,1265559329550417942),(1291,1121496924677243028),(1293,115461676867485035196833886),(1294,47834259308599),(1296,98967321813032),(1297,193536865796193),(1298,3121495),(1299,3514711),(1300,4685936917164583174191),(1301,77078245444448234050519202),(1303,208915733127276),(1304,1396185707164639270),(1305,139104865665144),(1306,1153058409375596758),(1307,169333179736117),(1309,139104932913368),(1310,1148557008301646014),(1311,68727664525341),(1312,77380034150470326601253037),(1313,15034163287),(1314,633901773195591992726770696349),(1315,66525017374773),(1318,68727664730172),(1319,1148555905367113890),(1320,563017030878871612),(1322,1153058409375260853),(1324,5192913424614001442187910292619424),(1325,1153052362061488304),(1326,3407880),(1327,1040454673789214919),(1328,3137544),(1329,4161085457),(1330,9445795942809799565457),(1331,120411020517526),(1332,180325276237865),(1333,9445881522747390787746),(1334,2785381),(1335,186932279033910),(1336,22817841234),(1337,5839044663),(1338,123625283092460846325055492),(1339,8560320698771720609914),(1340,208930027315260),(1342,3121253),(1343,162730942472230),(1346,819747498071089192),(1347,2293801),(1348,2785331),(1349,69827377643580),(1350,1842030525804879918),(1351,1531393202660483108),(1352,3547447),(1354,1148536114761842854),(1355,1017933926738911410),(1357,9371909852130196578344),(1358,180324605132841),(1359,16980295843),(1361,28186517598),(1362,1711436586065436741),(1363,9408979015306290364578),(1364,7674638256168252850309),(1365,1720506457818898487),(1367,1153061709319880894),(1368,32038674262801896899411984),(1369,5838921769),(1370,125356539945014),(1371,631418941572030871145016434838),(1373,21476286526),(1374,56630687858729),(1375,229256563556412),(1376,9335065910730000933012),(1377,15302434981),(1379,1153058409173917865),(1380,846777897297813668),(1382,20871036936),(1383,141303955308668),(1385,5369266184),(1387,18790817809),(1388,66525822763076),(1389,1139538264443338916),(1390,2531609),(1391,6510215190),(1392,38387490413869084560539692),(1393,14027366532),(1396,1860056471401062438),(1397,1121499673590669476),(1398,1148557008704381135),(1399,9224227824150620029085),(1400,11275468809),(1401,77077507502626044578029774),(1402,6510215176),(1403,1121500773102297238),(1404,23689920565),(1405,22818627666),(1406,139104932921560),(1407,18858262596),(1408,279253416017051656),(1410,1612349146651058246),(1412,136904834859108),(1413,1148555359906676919),(1414,233652999553065),(1415,1148554806459539606),(1416,671766),(1417,3800484176835083935785),(1418,14564376673),(1419,9408965495159814340742),(1420,1396146124611698710),(1421,103374594950228148538884118),(1422,18790817814),(1423,69827377463351),(1424,1139547608681193629),(1425,1711436586065690677),(1426,186923755389005),(1427,314468809833471633321831546924),(1428,235303877443637),(1431,2629673),(1432,8412535009374424711209),(1433,3416165),(1435,828762948695810071),(1436,9335174028461703037104),(1437,38085074455495893823635532),(1439,3726616139045353701412),(1440,999917328870719671),(1441,8449626701541020082338),(1442,22817841239),(1443,936844940499099784),(1444,195720318345317),(1445,999917328870719511),(1446,136904701649080),(1448,1121523316177813670),(1450,3121509),(1451,1013430327178879174),(1453,9150553435095270719608),(1454,1148554809748234455),(1457,712759),(1459,896317493198864519),(1460,9335092958717722132648),(1461,27985223767),(1462,68727597342768),(1463,136351858475049),(1467,1139534415548506272),(1468,9445746394417134698656),(1469,9445746394417134690464),(1470,9445746394416664912029),(1471,1121523316177961144),(1472,828762948696006679),(1473,69827377963068),(1474,1153061709118447799),(1476,8560320698773130354837),(1477,66526762426423),(1478,572025880273731646),(1479,1153060609606852796),(1480,1022420481855627428),(1481,1022418282630906004),(1482,9408852906269715513494),(1483,127008962560166),(1486,26642366473),(1487,9224371956933029675195),(1488,1711436586065633325),(1489,138551150108828),(1490,8449437547608159715461),(1491,72241804080033096134967464),(1493,828762948898250902),(1494,626473526762809314453939830934),(1495,1612349146651205670),(1496,9408852906269715611798),(1497,127558852305022),(1498,1441220602986995729),(1499,828762948696850495),(1500,9445795929614452318384),(1501,8301827554674377588872),(1502,66497856797758229383905413),(1503,1612345298226036774),(1504,9445795942802819522620),(1505,1139540462862303355),(1506,208915733127228),(1507,8781650092566125265041),(1508,633902378470018916152197423266),(1509,1148557009174143191),(1510,124809201172684),(1511,1148554259388268664),(1512,10470203527),(1513,1387164214124494853),(1514,1153060608063275196),(1515,1720444885033402430),(1516,1135007172124975158),(1517,9445881505702342918306),(1518,1135033560404377661),(1519,1130533264211607716),(1520,1613832),(1521,9445881505701738938530),(1522,138553766936645),(1524,1720444882952609847),(1525,1153061709319880919),(1526,846777897163571333),(1527,66524614664221),(1528,2302020),(1529,557064),(1531,3416132),(1533,229252738285621),(1534,1153061709319749822),(1535,633901773084911518939671339176),(1536,218256749289476),(1537,18790932499),(1538,37782842978067640652111918),(1539,25703489630),(1540,69825498669118),(1541,129757876101316),(1542,170428463505427),(1544,193522570109019),(1545,1153061709319692478),(1546,69825498693694),(1549,93091199274966624147718150),(1551,14094708658021262041135),(1552,27985223762),(1553,180326685605929),(1556,3137817),(1557,11275468921),(1558,25502392427),(1559,7707627648060377677519267037806652),(1560,208923115102268),(1561,25502392379),(1562,1720444884831576111),(1563,9150431836806961201300),(1564,1153058409308422313),(1565,4575283472122610548780),(1566,22817841243),(1567,1139530566855147724),(1568,139103724937437),(1569,3547177),(1570,991273),(1571,140204712902846),(1572,3416151),(1573,9298127387684947132540),(1574,1396146124343336982),(1576,55531176329224),(1577,1711543788650332205),(1578,93695846661227923003334678),(1579,229256563826765),(1580,14093884495994609393686),(1581,2293777),(1583,1612345298024325127),(1584,27985223716),(1585,18790817797),(1586,1022439175701061830),(1589,1612345298024915023),(1590,991254),(1591,229256698241084),(1593,1153061709319692471),(1594,1135029716073300092),(1595,9408884439714115485872),(1596,1603340847884836932),(1597,210023767433310),(1599,1148544913942167758),(1600,14094897809210108289103),(1601,9408979012007553679517),(1602,175930384293947),(1603,1004420926618452022),(1604,108312969494662),(1605,180326417072145),(1606,1026940575633997924),(1608,1148555359436914878),(1609,1265537886321950728),(1611,3088713),(1612,1148545463832068262),(1613,14094897809208564785231),(1614,1062977070777532424),(1615,968378385771675814),(1617,991240),(1618,229254953050189),(1619,1148548761762906235),(1620,2924645),(1621,14906410433264178659372),(1622,101167352012950),(1623,9445872500154771898583),(1625,140204712624301),(1626,69827108929583),(1627,932341890627543180),(1628,32947139744651717431099436),(1630,76471494859125663271723153),(1631,2891781),(1632,1819512527466668073),(1634,140204712566957),(1635,981902380337037398),(1637,572024229194088508),(1638,828762948696924326),(1639,279249567927812104),(1640,827400),(1641,827433),(1642,16644866089),(1643,3911173663870832648210),(1644,1148548762098712766),(1645,9408979010355669147810),(1646,572024230267813943),(1647,4161241096),(1648,22817841157),(1649,22817759300),(1650,4161241110),(1652,1860056472475123774),(1653,9335169515514481582200),(1654,279245719435616264),(1655,76473265944715673285705885),(1656,923334141617086609),(1658,1333122118241820708),(1659,22818742340),(1660,1153061709319626942),(1661,1153060608197230779),(1662,572025878663118910),(1663,1396172513025081391),(1664,96725430024628251178475549),(1666,1148536114828992693),(1667,422001312409991878118267488898015192727556),(1668,1013430327178879111),(1670,9408884439714182652111),(1671,9408807865323961450646),(1673,9445795942808658747537),(1674,1148554809681100897),(1675,77380661366798129219485894),(1676,70126220951342823417462991),(1677,3514409),(1678,2433065),(1680,1122425),(1681,14942434715138039472204),(1682,14610393321811267543116),(1684,216195324652470280),(1685,3547153),(1686,1783634381123854382),(1687,193520556679185),(1688,103366442377268),(1691,70126220933327874010955926),(1693,70126220951332925597876358),(1694,6510329938),(1698,1720444885033402462),(1699,77380661366798127675490449),(1702,936844940499099788),(1703,17114833071),(1704,125358687567913),(1705,1585447395251576900),(1706,8412548563055132721192),(1707,589330793883527979947219402920),(1708,51509735027116656698627264127892078596),(1709,13209345994085242626116),(1710,18791145541),(1711,68727597301805),(1712,8120967262),(1714,140203236532443),(1715,1121520016703504582),(1716,1819512527667970077),(1717,1603350193599430733),(1718,131407076188294),(1719,175930383761463),(1720,2891844),(1721,207266331000892),(1722,1148554809278390456),(1723,991319),(1724,1139548160517742812),(1725,1153060609606852828),(1726,991300),(1727,991333),(1728,180326685523976),(1729,14021164875011286925388),(1733,1153060608197550268),(1734,62870636653085369849487496),(1735,139104932528297),(1737,27917467656),(1738,1126026365982359730),(1739,9187550532977523703905),(1741,140754200338616),(1742,140204444524728),(1743,1121526065091354820),(1744,824251100920053800),(1745,6678478045741919027240),(1746,139104932896952),(1747,208915598630972),(1748,1148554809278128307),(1749,1121527164602982497),(1750,1153058409308528824),(1751,4575283472122610548773),(1752,1319612970976264268),(1753,1008921229388414992),(1754,69825498636343),(1755,1026944424730042468),(1756,1035925232349929606),(1757,314474552821487180410968842286),(1758,8449437547608159789189),(1759,53332421566486),(1760,208928685137965),(1761,572025880273862718),(1762,22817792091),(1763,56631627538473),(1764,1540278906820018231),(1765,139104932896956),(1766,140204712960188),(1767,1126026915805282482),(1768,557078),(1769,69827377422365),(1771,9445872513349582553256),(1772,6778708023),(1773,101716906541111),(1774,140754602934447),(1775,8302034753247350751377),(1776,1153058408301519029),(1777,65894242622850078675615876),(1779,1153061709118496990),(1780,139103523487844),(1781,9445881514501254799550),(1782,1153061707440578750),(1783,53330877489160),(1784,75264081897717705106325636),(1785,140754602811582),(1786,84629493323453657646727186),(1787,557097),(1788,1044961022799282325),(1790,27449819191),(1791,69823552258103),(1792,3726683693039764258852),(1793,9445804950007712161961),(1794,1139548160047980764),(1795,436900846740586551),(1796,140754200355032),(1797,1720444884832075831),(1798,1153058409308528856),(1799,14906410421715883859997),(1800,8781713155606768435381),(1801,136904567431383),(1802,1121523315305259177),(1803,999917878962151559),(1804,175930383654953),(1805,136904768757975),(1806,3910970977696532807689),(1807,9445881507354093748381),(1808,1396185707164614678),(1809,1396185707164639254),(1810,139103657705574),(1812,188022327394323),(1813,18790662161),(1814,1130525566757953671),(1815,9445804952206936891567),(1818,169328482099229),(1819,1387177408264028189),(1820,1400686560898859058),(1821,1396185709312139317),(1822,9445881507353825247377),(1823,84936484700425097595879477),(1825,188023401275411),(1826,4685968444013859700798),(1827,7563957791726800871560),(1828,22884302856),(1829,9445872497398072647697),(1830,1477237308465381417),(1833,9445881511201579065520),(1834,999919528296767638),(1835,1148518522240155798),(1836,76170628665970185546735740),(1837,102266460979345),(1838,1139536614907412668),(1839,140204712960220),(1840,140754602909886),(1841,140204444549304),(1842,126457663250599),(1843,16912449623),(1844,139104932913336),(1845,70126220757663846895992982),(1847,175924880678941),(1848,175930249560117),(1849,9408654726442077364369),(1850,15237402456538739040278),(1851,6912925751),(1853,71335183677961894102401192),(1854,15053020599039849799758),(1856,591805464999363113123472277638),(1857,1121523865061089461),(1858,572025879535558750),(1859,1044961022799651021),(1860,1860038328989499447),(1861,3539012),(1862,153942903357480),(1863,195719848542244),(1864,1237113),(1865,136904298913976),(1866,1121522215793655977),(1867,828762948495523990),(1868,9445746397716005126289),(1871,563017030140936221),(1875,9408979012556504359093),(1877,1720444885033271343),(1878,8302030241950336262279),(1879,1130525566757953686),(1880,70126147164344535259332741),(1881,1121527164602982598),(1882,140203236565127),(1883,1540287703248683030),(1884,1531377812048035916),(1885,1878069772278186061),(1886,14315123789751604518916),(1887,1148555359436914863),(1891,9445746397714998100125),(1892,208915598884909),(1893,11437553349376742924335),(1895,314468810017979606455237853228),(1896,169328817692725),(1900,139104932520105),(1901,30829305680793252013326340),(1902,32038674249289996760563716),(1903,71939646596753318401589398),(1908,136904701649112),(1909,1121523316176773159),(1910,1139547610023649464),(1912,139102583701558),(1913,1008926177124515936),(1915,1121523316177797284),(1916,999917878961954963),(1918,140203236565190),(1920,1153060608667254963),(1921,8560329705974398263431),(1924,3911115110478472429574),(1926,208924121587765),(1927,9335079443514820132892),(1928,1071984270166999079),(1930,8412679167448890220630),(1931,140203236565158),(1932,1071984270166999175),(1935,1157564204669730870),(1936,11437445230550093045801),(1941,13691822229),(1942,25503432811),(1947,855785096552431751),(1948,1819512527802261548),(1951,1697904892972613687),(1954,8120885303),(1956,23891632229),(1959,1135026966690889852),(1960,1035947774888738918),(1962,1153061708313157854),(1963,3457034751262653465545754037217756119296213010),(1964,162730942472228),(1968,139103724937380),(1969,1044961020786090148),(1971,981897982156013608),(1972,139103590449315),(1973,140200551743650),(1974,77077507489113046001041542),(1975,2785299),(1976,126457864577158),(1977,1387176309222187044),(1978,1819512527668027438),(1979,756690507694317608),(1980,118208439771199),(1981,1139538264443093156),(1982,1603338098971279396),(1983,76472823227379098217324640),(1984,631425893412187144059192344604),(1985,1148519072331612183),(1986,102266461036706),(1987,1144052860663226554),(1988,1031427681043259561),(1989,105015642783906),(1991,9187491980683735875782),(1992,981897982156128310),(1995,1044961022799544357),(1999,56825896815999337094086801),(2000,1044962114592628775),(2002,1008906931979452512),(2004,9335065933273747808416),(2005,238048294379556),(2006,55531176124457),(2007,10773348932546904498180),(2008,93098061459254595981475844),(2009,66526292402217),(2010,1860056473280561207),(2012,122113314174698170788184105),(2013,1116993323036344440),(2015,228703116754952),(2019,1135007721545826428),(2020,229252738228253),(2021,138555109081141),(2022,187470289715229),(2024,1950115267191652399),(2025,45083533918237),(2026,824256600089084054),(2027,9445746396616225038496),(2028,1044936280432255139),(2029,9371981886633818906665),(2030,9335169517714511872120),(2032,70126220951332925597876375),(2034,8121065517),(2035,8120623111),(2037,23689863197),(2038,93098061459255695694430212),(2039,69823015346229),(2041,999903581216817175),(2044,14021056788620162900045),(2046,6490685541978626338274667506532393),(2049,9445795942808659026095),(2052,8744698052668633661508),(2053,9445854489602069790888),(2056,712745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x399a02bc59d0a09 0x25d451b80ef8032 0x1406280df0d1e 0x237c3818c52829b) (w 0x8d6178868f0d2a 0x53401082b90cfd 0x12ec507414d8052 0x1acc26a8a5884f3)) (q (w 0x14d427a80050516 0x37aa13fce0d1b5a 0x24c01442838b22 0xcb63388ef68127) (w 0x29aa1c4c4b51a29 0xcc409143998ca6 0x1c3c7cf4123810e 0x2d407481230196))) (q (q (w 0x42403c80ca8663 0x16c0bf41098246 0x1e743468a9100b7 0x372473a873f0df6) (w 0x5fe205831b018a 0x33721dacfb50d19 0x246f143c385e6 0x106e7bb88348793)) (q (w 0xf0e2ff83c30fb9 0x1f72230c37b0a5d 0x3c5443a446785e6 0x2214111882a8923) (w 0x13067248a70896b 0x3bda26acfe1088d 0x3912280c16d0ef2 0x37f46fa839707e2)))) (q (q (q (w 0x8f47fe459f9812 0x1c0c18f863f067e 0xc6c346869511fa 0x2c7405e859e8b4f) (w 0x20a22d3c31b0b4e 0x12443ff88851f5a 0x13522f5c0210822 0xf6448944d598ca)) (q (w 0x315c47e8c3d1c16 0x2a74386870b125a 0xa2c24484d506c6 0x13561a985ff084e) (w 0x2a7461183cf0aad 0x24b462b89d7187a 0x1ecc3d687af0d2e 0x20a41a984d50622))) (q (q (w 0x1356002879b1112 0x23643818c4d067d 0x5c34686951802 0x256c1cb8a0f1bfa) (w 0xb9c24484931a4a 0x302458f8a0d05e2 0x20d44a285ff0226 0x135411187f1105e)) (q (w 0x3ba42f58427096a 0xa2c70a85391476 0x8470486590052 0x5b450744d5800a) (w 0x36ac2ce836b027a 0x1f022f5c4891c12 0x9c05d81170d0e 0x39542d685af0056))))) (q (q (q (q (w 0x5b428085051dee 0x122423184f5141e 0x17ac18d8829100a 0x1470a85391dd2) (w 0x45e70486590052 0x2ec533873b1de5 0x2a4434b88df00b6 0xc443d987ad0e0a)) (q (w 0x1e6c444882900ce 0x1470a8a3b1dd2 0x118c70486590052 0x301c31f405b822e) (w 0x16c6d5857b0636 0x382432c8029022e 0x9f4016405b800a 0x15ec2ce83c306d6))) (q (q (w 0x142fc87ff1b56 0x139c70486590052 0x135402d84110a72 0x21d2016ca3b0042) (w 0x16c016811796c6 0x840028ee909aa 0xa647758dc8805b 0x1ecc3d78a910e72)) (q (w 0x14062831b1c16 0x16c24e87b280b7 0x14062831b1c16 0x43423b8eac80b7) (w 0x16c1e1427d8256 0x3a040f6894704fa 0xa2c2bd85870b12 0xae412b84e7000a)))) (q (q (q (w 0x2e2449280290bfe 0x14d4016844d169a 0x9fa02dc02109ea 0x13d4002828b0db2) (w 0x3bda13ec6650a6a 0xc13d85050266 0x1e6c13e8e8100b6 0x2d3433282b90c6e)) (q (w 0x13d401080050516 0x16e016844d0a6a 0x4ce29a84f50659 0x3bcc17980ed0fbd) (w 0x38442ad856714a2 0xc6c1178231024e 0x297c21d84390bfe 0x3acc0d7852b0e2e))) (q (q (w 0x14d427a80050516 0xb422580210382 0x17fc5308e0a835f 0x6bc2bd89250052) (w 0x19c27a80050f36 0x112c01081c11052 0x16c0e08071005a 0x334c414405b8042)) (q (w 0x22140108e690572 0x6be016844b00b6 0x24942c284bb1ea9 0x2d2c58041c18cb2) (w 0x14bc29481790bae 0x303433583de84fb 0x2a4434b8c851c32 0x9f2196c31b0e0a)))))) (q (q (q (q (q (w 0x382c1b184890af6 0x1c543d98a9d0622 0x17fc18d83d7065a 0x20a403381c10052) (w 0x112c44283531112 0x14e43cd8005005a 0x1bf462b89128383 0x30cc4f0821b1406)) (q (w 0x2e841888e0b07b2 0x1ccc3d387b3187a 0x316c3e043c38bfe 0x257c4618781135e) (w 0x8e417082f30fbe 0x1c1434b833f0676 0x2224213850d0786 0xae433f80290636))) (q (q (w 0x8400285390382 0x1e6c016844b110a 0xb20d7c05b035e 0xf0e0d781c1889a) (w 0x2d321efcdd90009 0x334c41384398572 0x821efc02107be 0x312443b44398872)) (q (w 0x10e441580671b26 0xf0c1ef8877018a 0x16e0d7805b000a 0xc4c18d84d90051) (w 0x12dc4ef41af800a 0x290c01643c38b22 0x18e21efc05b097e 0x4a457880e51852)))) (q (q (q (w 0x11242fe810f0912 0x1c3c2bd85dd05ba 0x2a5c231800f06f2 0x8412b81ed04c6) (w 0xdec7f08dab0b12 0x16c25f802d089a 0x13d429c80050516 0xde42e98aee86f3)) (q (w 0x95c0f682630e1e 0x16c6d585890042 0xd1416e80b286f3 0xde469d84350876) (w 0x7b41318a970a02 0x13d429c80050516 0x1134231802104ae 0x36ac2c484bf005a))) (q (q (w 0xd7c77b40b380b6 0x2cc003813d11ea 0x30d450140b38a72 0x1a3434a88fd0e06) (w 0x124c4ad83971bfa 0x272450682f105ce 0x17fc16ec1131812 0x20bc41a83798636)) (q (w 0x8405982231056 0x2ce1ef800500b6 0x236420e85cd138d 0x1076347868d125a) (w 0x7d460f82c705f1 0xedc47e8a030676 0x1d343a587051522 0xe5c11b83f30eae))))) (q (q (q (q (w 0x18ac2ad841d1bfa 0x2a429481790ba2 0xd4c1e68a5f0b0e 0x20ac7b3882f1812) (w 0x2c844b782230636 0x185c038865f060a 0x8429c844d0166 0x3d402d84bf005a)) (q (w 0x24ba059c00507be 0x16c05980290a72 0x11344ff83488167 0x9c440581cd0086) (w 0x12fc01681910fa2 0x2cc29e80210572 0x65c230404380b6 0x73629e8d970692))) (q (q (w 0x34dc346848919d1 0x754028803f01ca 0x34920eac19706f6 0x3a145f980bd173a) (w 0x1c741a981131ba2 0x16a40ea87210e46 0x2d422681cd0af6 0xb40218939016e)) (q (w 0xae46c7898d097e 0xa4002831b0042 0x16c059853d125e 0x58c02b8daa8087) (w 0x844c6805b09ea 0x2cc02182c78a7a 0x2d40e6844c8087 0x12fc0168021016e)))) (q (q (q (w 0x27fc0e640b380b6 0x2cc5c98161089a 0x16c25f802d1b2e 0x2ce01082b90a7a) (w 0x2d422681d51421 0x3f6413182d9016e 0x16242d483331272 0x196401480b30af6)) (q (w 0xc4c25f802d0516 0x844c682b90086 0x2ce02d80050a7a 0x7360628e890aed) (w 0x840e684bb0921 0x2cc0218313097e 0x12243198413000a 0x11320e6c05b1a2a))) (q (q (w 0x3c1e441d5882a 0x3921dbc41905f3 0x80c087812915e2 0x13d46e781d5076e) (w 0x2cc02d84bf005a 0xb64168802104c6 0x167a087c04305ae 0x88c25a882f0226)) (q (w 0x2a4434b8c0d021e 0x161c1998e0b0f66 0xc4c25f80210af6 0x10c05980050516) (w 0x73401485ff00b6 0x12d441782dc821f 0x17fc0878dab0446 0x1418984bf0042))))))) (q (q (q (q (q (q (w 0x73401480430166 0xedc6e7410f80b6 0x98c16c8a970756 0x36ac2bd83330b4e) (w 0x2204111846309ea 0x10c0108835115a 0xa4002828b0166 0x43e087805b039a)) (q (w 0xfb425c8af104f9 0x88c7b38a5f0b0e 0x2c8431b896f089a 0xb4010810f0cbe) (w 0x14e4189805b097e 0x290c02180b3000a 0xb602d84bf005a 0x10e02d84bf0381))) (q (q (w 0xbcc1f987e50b4d 0x1c14499833b0996 0x17fc70587b30f62 0xd342d340b38636) (w 0x19c05988ad17e6 0x2cc20980288167 0x36ac2bd802d000a 0x109c111807100b6)) (q (w 0x2ce02d80210086 0x106c01485ff19b9 0x1c4492857b106a 0x1c600284f51b56) (w 0x1c6c2628c110125 0xfc402e8c010e9a 0x2fcc6e8892d07e6 0x12d41a98a6d130a)))) (q (q (q (w 0x12fc010800500e2 0x16c016882f084e 0x231a021c0430166 0x1d7c3a68b9d1e92) (w 0x1cbc49680bd07e6 0x29b46e88bf3130a 0x374c44d407186a6 0x363c01480710fc2)) (q (w 0xb400282c70cfe 0x10c01082b900b6 0xa5c1898ff2805b 0x222a021c255140e) (w 0x3941748c1f035a 0x271c19d82e31406 0x24da02dc2550636 0xd440c5409385d6))) (q (q (w 0x5547e482170d1e 0x331c25182a48167 0x5cc5bb856b0fa2 0xb7c23c812b103a) (w 0x303405d80c10166 0xd4c18d8e23138e 0x1e1443a83e31aa2 0x200412a850d162a)) (q (w 0x14016801910ee 0x645368876821f 0x43e08786eb125a 0x113457681c7154d) (w 0x64400810f0052 0x29ac2b881ea821f 0x556330880111f2 0x62e61f860b1c09))))) (q (q (q (q (w 0x19842688a5907d2 0x11320d6c10f089a 0x10a0c5c10f0316 0x7061f383e51e22) (w 0x14a40bc83eb0085 0x1b7446c81c116a2 0x2bc31682e111a2 0x14d427a80050516)) (q (w 0xaea021c02d04de 0x7b42ca852b0322 0x6b40c580430c1a 0x36b440080050516) (w 0x14d427a86610c82 0x9bc00c810f089a 0x1eb43c14043805a 0xd2c1708bfb0636))) (q (q (w 0x367c31886290376 0x10c2b881331cf6 0x1432081550052 0x9bc00c853509ea) (w 0x11343308dad005a 0x10e0878c41021e 0x274432f820b0c6d 0xfb427087c0815f)) (q (w 0x55623d8a44821f 0x2014345810f1de6 0x30405989c6821f 0x3f2446e86eb017a) (w 0x143418d810f0fbe 0xd4c03881a904aa 0xaec32f80430896 0xb413780050516)))) (q (q (q (w 0x16643e140b39cd2 0x1a2c0aa8c8d07da 0x221418d80930fc2 0x197c15d80b31012) (w 0x14137828b1cd2 0xb405780430896 0x39456e8bd28127 0x308437540b380ba)) (q (w 0x3004337897f081e 0x2cfc4be410f8d62 0x388c02a8acc82ab 0x260c12a8c01021e) (w 0x18b47bf87de821f 0x194c17082eb102a 0x2194372418b8c12 0xd4c0c588d1035b))) (q (q (w 0x2bc2258005110a 0x24c01486530786 0xa2057c02d0086 0x2bc02180930272) (w 0x1bf402d40439476 0x106202dc8fd0d2a 0x12cc779409384d6 0x4e64998a22815f)) (q (w 0x24020c5c6951316 0x1412a818b0dca 0x10f43cd418b805a 0xb412a80430316) (w 0x3b6c50341bb800a 0x1cc0ec82cd00c2 0x3e4344869901ce 0xbdc0608c0101ee)))))) (q (q (q (q (q (w 0x1b9435086dd11b2 0x1e6406f82551c6e 0x1714206840f003a 0x1a542868fd3084a) (w 0x95471b86e51316 0x1e6c0dd8005005a 0x120c5c0430316 0x6ee016826f1bb6)) (q (w 0xa41da831b0b3d 0xeac6e786430bfa 0x13d4002809304d6 0x2d0c0508dab0af6) (w 0x6ec781872304e2 0x10c456881b1a32 0x2dfc706853509ea 0xd1c2d881ba8127))) (q (q (w 0x10c40d8093082e 0x6ec5bf409396fe 0x2840b280568143 0x14d46d58e0d0126) (w 0x1c4567405789ea 0x260c41a8c39000a 0x10c44d8043005a 0x2b3c324405780ae)) (q (w 0x14f46cb85d118ea 0x1c40148983106a 0x1401680431136 0x1403880290b0a) (w 0x16a038c0431136 0x1b74372897511b2 0x3ac4293844880b7 0x3d3c2d081d50966)))) (q (q (q (w 0x3bdc099850506be 0x20d402d8955028a 0x237430180bb0182 0x24942c380290636) (w 0x22b425f80050a1a 0x13d402b802d0086 0x15e0388dab0a6a 0x15c02dc9fb0059)) (q (w 0x10c02d879a80af 0x1c60bc8c9880b7 0xa202bc05700b5 0x1994477827f1556) (w 0x1efc09786dd11fa 0x2344372869518b6 0x14021888105da 0x62c02b87dd005a))) (q (q (w 0x15ec31d802880b7 0x10140d785bf18ee 0x171429e8665049e 0x21dc6a88a71104e) (w 0x262c62d87bf00b6 0x1b7437288fd0d2a 0xb4176800511a2 0x16e02180571102)) (q (w 0x3dac15d8e031799 0x24bc32c8389097a 0x249433f85851a2a 0xb413780050516) (w 0x15c02d88751002 0xbb47f7405b8a72 0xb402d80290127 0x15c0218881000a))))) (q (q (q (q (w 0x19fc0a682ba80af 0xb4137828b0c66 0x28602b805b800a 0x1e6c05089b90051) (w 0x15c0628043005a 0x31bc3754043800a 0x1401682ed1c76 0x16c02b80430052)) (q (w 0xae4010400580ae 0xb625488768053 0x10e5fd834b0595 0xb0202bc14514ed) (w 0x36a455b405b862a 0x20b448680050176 0xcac0d240a1800a 0x1c7c13482ab055a))) (q (q (w 0x12cc5cf41339b42 0x211c010414d882a 0x250417088d102cb 0x30cc70e418b8fe2) (w 0x37c07280bd138a 0x156c0fe818b106a 0x1d7c3d28c791d1e 0x1c1434b86e71342)) (q (w 0x1ccc394872f1316 0x20b4279882f084a 0x14fc4158353000a 0x6be5bd8f668317) (w 0x6ee1ad81531c01 0x19242de85fd13cd 0x7365f680208383 0x756212886b1d71)))) (q (q (q (w 0x35dc41341d9905e 0x82e17588248407 0x1e5c34b882f1d71 0xfcc1f8878d125a) (w 0x17a43ca89330996 0x106c58f42239066 0x11d47eb426b8c2e 0x263a138cb7b1ece)) (q (w 0x32dc7b3427d894a 0x20b41b48a1c84ff 0xa5e413840b000a 0x192a152c3ff06e5) (w 0x208a15cc58d1c5e 0x842f98de10316 0x1a0a15dc65913f6 0x233461e8ce11b62))) (q (q (w 0xe2c74742c1925a 0x1cbc0e5875f05c2 0x103403e824d0ade 0x37745f18ce30c02) (w 0x1d3426284891676 0x26141fb87b70582 0x20bc1a984f304be 0x109c002882d0fe2)) (q (w 0x19641d589fb0c66 0x37746898be280fb 0x13143db83ef0912 0x1fc43a6813b0996) (w 0x1584398850a8397 0xa6a160c1ef02d2 0x1ddc160829b8976 0x24b441587f11bfa)))))))) (q (q (q (q (q (q (q (w 0x1b32160c1cb11be 0x170408882391326 0x132c26283ef07a2 0x1a5c11a87030eae) (w 0x237c61982c10d2a 0x159c15a88230396 0x1f44158d9d0a7e 0xeac41789fb0042)) (q (w 0x27ec41a407d8cb2 0xb0649984a08397 0x1ec43a98697125a 0x2b8431d87b30f5a) (w 0x17fc4e482f105ce 0xc4c2198944858f 0xe742468d23058e 0x1f441b81cb0042))) (q (q (w 0x144168835105e 0x2c3c54d407d8756 0x23ac26288230176 0x1ccc34b8a2101be) (w 0x209c47d892d0e9a 0x1f641a807d0597 0x49216ccaf70041 0x146a07dc12701f6)) (q (w 0xb762628d3d197e 0xff43828abb0131 0x105420f8f670e66 0xb7424484490812) (w 0x2f445b38041008a 0x19e45d581a50066 0x2bdc15a82610626 0xb2c21380050516)))) (q (q (q (w 0x9fa04cc0bb1442 0x21408f80ed0202 0x147a080cda30252 0xcec41b83130cb2) (w 0x1420d8bd104d6 0x1edc04c88230176 0x20d403e82cb0b32 0x40404283e084d7)) (q (w 0x4063f88da30252 0x1c0c49686810271 0x40413586fd0dfe 0x1edc04c80bb1442) (w 0x26641a807d0b32 0x122425d839d106d 0xb2c002882d0132 0x32e433d4099906a))) (q (q (w 0xd4c1f8868f046a 0x2b7c06f85c5081a 0x20bc04c8b111ba2 0xfcc4c24099906a) (w 0x26409cc34d0203 0x8d606b89048133 0xcfc60089631a59 0x2a443828cbf117a)) (q (w 0x1d2c4d0874d11be 0x39847b3426b8eae 0x162c7b3427f9be6 0x2cec3db8d4708a6) (w 0x131409d83ef07e2 0x9fc189826b0996 0x18cc15d86590be2 0x109c002882d0fe2))))) (q (q (q (q (w 0x348c163426b905e 0x20dc4a28c09073a 0x9fe4178005105a 0x1964135818b0be9) (w 0x288411a882304fe 0x1f404c8139106a 0xe8c2588af280fb 0x4e625c8f668133)) (q (w 0x864162814b04e5 0x37ca0a5c33b0682 0x1f4165418b8cb2 0x1eac0104235906a) (w 0x9fe1978e6084d7 0xd0459181f11ee5 0x29e20f8c2e91fca 0x3e215dc7330f4e))) (q (q (w 0x82163c2bb0d46 0x59c01042cb8602 0x56e0ad802082cf 0x82136c26f04d9) (w 0xa1401042818502 0xb7645f8020850b 0x8217bc8c10041 0xa1c01042b5856a)) (q (w 0xa261448020850f 0x8205bc0b70041 0x58401040b5816a 0xace159802082c3) (w 0xc22130c2610041 0x98c010430184de 0xbee17d802084c7 0x8217ec2fd0041)))) (q (q (q (w 0x5a4010416382c6 0x5b60b6802082d3 0x5ba15ec26f0579 0x9bc0ba416f84de) (w 0xc26137830c82eb 0x8213dc27b0041 0xc0c0104305860a 0xc364c680208607)) (q (w 0x82195cac90041 0x254c010433395d6 0xdce387802086a3 0x821c4ca170041) (w 0x27a4010438b94aa 0xed65e48020873b 0x821dbcbab0041 0x2e4401043c3974a))) (q (q (w 0xf7e5c980208793 0x821f0c9ff0041 0x331401043e799b6 0xfae61b802087d3) (w 0x821f6cb210041 0x1fcc01044139362 0x10765ff80208833 0x82219cd550041)) (q (w 0x368c01044359a0a 0x10ee4f580208873 0x8221ecdbd0041 0x39cc010445393ea) (w 0x12464e5802088c3 0x8224ec96f0041 0x2b0401044b5975a 0x12f64ae8020896f)))))) (q (q (q (q (q (w 0x82065c0cb0041 0x3e2401044d192be 0x1366563802089ab 0x2da2194c3290041) (w 0x27dc01044e184de 0x14066f0802089cf 0x1da228dc26f1be1 0x9bc805452784de)) (q (w 0x14e675380208a6b 0x820cdc19b0041 0x29c010453d8f92 0x9be1378324814f) (w 0x82192ce110041 0x3a0c01045718cf2 0x95e12b80208aef 0x82198c3310041))) (q (q (w 0x26b45e940218212 0x6c547410986b6 0xf541c7401d803a 0x7c13b43d387a6) (w 0x7e3cb86e70f1a 0x164606980cd0e8d 0x159c2e083b90a15 0x16564858d448773)) (q (w 0xb3a1efc3df0a0d 0x48c1b942cf85ce 0x2d544c040218042 0x4ac763412398f2) (w 0xa4c2e586f48b3f 0x12c432445a19342 0x134c3f445a78c1e 0x1114267844889a7)))) (q (q (q (w 0x25d44968790899f 0x147628e82428b53 0x22022d6cd230989 0xbac17687dd033a) (w 0x22cc441419d85c2 0x13ee0c084fa8b63 0x16e22f5c75f1ef9 0x2c9a2f7caaf040a)) (q (w 0x17c619d8e191cde 0x1f54262848f0345 0x68e41388290836 0x142a025c04b134d) (w 0x142a2f9c56902d2 0x192a300c8df1862 0x400c1ce4611864e 0x24cc0d146158c4a))) (q (q (w 0x1e343ca870511be 0x8d441985e50f2e 0x12fc07a8829106a 0x20d44e682b48347) (w 0x19342ea8ba70bfa 0x12bc1a7865d0c9e 0xcbc38c81a31052 0x68c6bb88328347)) (q (w 0x19746f641a3904e 0x186e5c18836869f 0xdcc14381690195 0xb2c0b382868c4b) (w 0x18b60b4828682cf 0x19cc69182251345 0x168c3b887751972 0x12cc09c42258ac2))))) (q (q (q (q (w 0x17a464b8c8a8273 0x158632f8dd68967 0x282446b8cf10271 0x209c41a87f1060e) (w 0x1f4414413981de 0x102c45d407d9c26 0x20cc2b0807d104e 0x18de4c887390bca)) (q (w 0x20a433284850715 0x20cc4a2853f046a 0x1c646bb80ef118a 0x3a62321c633104e) (w 0x1a5c7468645880a 0x19c625485e50f2e 0x3aec1be8409099d 0x2f14088841b0756))) (q (q (w 0x20d42ff882f0d9a 0x20d42ff86711d92 0x1e3418b831d0626 0x18cc4a280d70bca) (w 0xdf4262882886fb 0x23146a288330afa 0x1d3c27c883500fa 0x18dc3d187af0c86)) (q (w 0x133e31b8aa286fb 0x1347b88db90b79 0x12a406b82b10892 0x18e418989450af6) (w 0x3c042e985fd0c7a 0x133c41486631af2 0x1ebc321837d0aca 0x136319850d0c6e)))) (q (q (q (w 0x1c6432b84a714d5 0x106c4cc437d8fe2 0xffc275812b0c6f 0x20cc253837d106a) (w 0x18dc41a463d9c26 0x3d9c20a893a8c6f 0x2bc4275810307de 0x178431b86070256)) (q (w 0x384c419863d094e 0x20a4081c65d06fa 0x1360268837099e 0x10a081c103106d) (w 0x208a021c8df05da 0x1a7a14bc0a1052e 0x13602688270816 0x11a6307841508d1))) (q (q (w 0x3fc137822d09cd 0x14cc74386630eca 0x288c414422d89ea 0x1a5c4968933045a) (w 0x1e5c3c6879506be 0x3d8460585e50062 0x1441987f10aca 0x20ca116c04d105a)) (q (w 0x2512137c0051ac2 0x23f402188c5014e 0x1e5c3c6878b0dce 0x1441986330bca) (w 0x19744318f66899f 0x118c29985851aca 0x144198d77104e 0x13ac267883689d7))))))) (q (q (q (q (q (q (w 0x8b441a826f1052 0x136026882d0a66 0x37046fe83d10221 0x9be2658237045b) (w 0x133e41b89451b85 0x20d400288330b0a 0x181e41a87510af6 0x20da31bc7511069)) (q (w 0x18f63c78619194e 0x27ec31e855b0649 0x1794117878d11be 0x181c29586370e2e) (w 0x20cc27a804d0912 0x20da303c835000a 0x114450746378b0a 0x1fc428185050062))) (q (q (w 0x12fc02684f50912 0x181e3038565000a 0x13ac41a878f106d 0x14419855b0aca) (w 0x2a3a275c6071052 0x1e5c3c686e7125a 0x2b8c6ab80a70bc2 0x14141a581450062)) (q (w 0x1441984eb0a06 0x1b9c02144eb89ea 0x179431ec7970f1a 0x133e31984ce8c87) (w 0x190e00286431065 0x190c41a84e11cb9 0x3812270c6071052 0x20dc70586438bfa)))) (q (q (q (w 0x17943c588fd06fa 0x20a400288331046 0x29c275857b0c0e 0x133c419437d89c2) (w 0x29c275857b000a 0x18dc1be883509c2 0xdfa1bec53309d6 0x133e2258b571a12)) (q (w 0x370c31d86431069 0x17843c588fd063a 0x20b42bf8e131066 0x85c50044e186fa) (w 0x17f44a885650c5e 0xc746e1863b106a 0x1e2c38289a111fa 0x15fc41985e50f2e))) (q (q (w 0x8d21bec37d105a 0x1384414837d0ac2 0x1f62b0807c86fb 0x216c61544e18446) (w 0x13424484e11052 0x1092275c07d1066 0x1e34496878f0766 0xbc416787770bc2)) (q (w 0xdf427588351706 0x13e4417807d1066 0x30d410b895080fb 0x4e6094813886fb) (w 0x1384414807d0205 0x712081c20300fb 0x262c53987050f4a 0x20bc20d88fb0576))))) (q (q (q (q (w 0x18cc1b4829701de 0x20a4002882d104e 0x1c640818833046a 0x1ec403b41c580fa) (w 0x289c37d879d1d76 0x10a475b8e750e6e 0x17fc18d840b06d2 0x1441680c501de)) (q (w 0x20dc081883309f2 0x13403e8827038a 0x1a3c4ba804280ef 0x26dc1c587b718b6) (w 0x1dc411853f0cca 0x8d441480ef0912 0x209c38c81031066 0x2932021c04d00fa))) (q (q (w 0x20dc2ff80430836 0x209c38c80ef038a 0xe8c267404380fa 0xe2c411404d800a) (w 0x3bc1b486e114e6 0x384c29f8665104e 0x1de002882d0faa 0x1dc41980950fa9)) (q (w 0x39401a826480fb 0x1e3434b892d01be 0x20cc41785e50f2e 0x11bc7b383cd00ee) (w 0x10c03e883508ea 0xce019826480ef 0x1cd430d407d879a 0x98c1f581ed05c2)))) (q (q (q (w 0xf0c0b682dd0baa 0x1f421c81038e3e 0x1fc441782bf07c2 0x121423b84711ece) (w 0x209c0218479106a 0x17843c6892d1aee 0x165c324407d9066 0x2e0c30e88370bfa)) (q (w 0x7163f882e106e6 0xa5e41780330871 0xe8e20b80d10891 0x5b41d180330e3d) (w 0x20bc03e81c507d6 0x237c6bb8827094a 0x17843c6892d052e 0x3d9c1e684851066))) (q (q (w 0x11e441a847708e2 0x1c7a019c04309ae 0x7141f5816d07c2 0x129426b803306ee) (w 0xa5c46f8d77104e 0x20cc2f0878d125a 0x11c47b383cd090a 0x1dc23c883508ee)) (q (w 0x165c51540338086 0x2e0c30e88370bfa 0xfac17083730596 0x1fc477c871f02da) (w 0x40a03ec833090a 0x1fc403e82bf07c2 0xcc70b8833090a 0x1e3449688df052e)))))) (q (q (q (q (q (w 0x35dc41384a50bc2 0x11c47b383cd1066 0x11e441a848508ee 0x385a019c04300ee) (w 0x3e2a03ec4a50896 0x208c15a84190876 0x1fc403e88271cee 0x121423b84711ece)) (q (w 0x20b40218479106a 0x10f4099407d800a 0x20d42428261056a 0x1f4002804308f2) (w 0x144168827150a 0xcc70980770066 0xb9c7fc82248067 0x24b446f88fd1266))) (q (q (w 0x7fc3c6878b0f2a 0x20bc5c1878f0bca 0x185c11a883309f2 0x189203bc0331052) (w 0x1b34411821504c2 0x30cc262811104de 0x237c4998dc1052e 0x1e543828697125a)) (q (w 0xfc41f987970f1a 0x20dc24289590bca 0x120411a883300ee 0x13e43f8882f0c2e) (w 0x1de01988290086 0x15941ce858d0bdd 0x1fc4329853f171e 0x1f603b88350c12)))) (q (q (q (w 0x2e3c2b282b90739 0x24cc26583ef0caa 0x1f441985e50f2a 0x182401988290fe2) (w 0x311a03ec077106a 0x122419d81038626 0x3fac2d484c50dfa 0x101c7b3411185d6)) (q (w 0x4443ea847308f6 0xcc414804300fa 0x1dc0778827106a 0xcc11188288087) (w 0x1edc293813880fb 0x197c6e585350b32 0x20a403e853f1b4a 0x20d407788270066))) (q (q (w 0x25ec0ec413380ee 0x8dc37e868f0296 0x3fac2d485a31822 0x4cc3ea882f05d6) (w 0x10c41b80331052 0x142c1a58dfe8067 0xad4170827b1046 0x159429f8da51b96)) (q (w 0x10c41b803300fa 0x3ae2019c077106a 0x2822021c425075a 0x282465940778572) (w 0x8d403ecd4f0536 0x20ca099c7f10cb2 0xd4c09981399afa 0x4e2099c0331056))))) (q (q (q (q (w 0xcc4158353046a 0x1b143b885628273 0xcc6bf882a8297 0x76611b82fe838b) (w 0xd4c4178ce114e2 0x20cc002882d09e6 0x2684019882b038a 0x1d84499898b0eb2)) (q (w 0x20ac279835309fe 0x20cc002882d0066 0x8dc1cb4223838a 0x1d8434b89331bfa) (w 0x40461d42258ec6 0x30241128b4903fa 0xccc1e68823128a 0xfb4182849d1ece))) (q (q (w 0x197c30b8353105e 0x20b4019882b0272 0x20dc0e28833000a 0x91a080c1450266) (w 0x1d343b385cf1822 0xcc41584f317ee 0x20dc002882d0c2e 0x24cc0ec8420844b)) (q (w 0x1d643b089a11316 0x54c0a882251692 0xd4c41782230202 0xcc41584f30272) (w 0x7144198005105a 0x20ac1a986ed0266 0x11e40e541018066 0x112c7b384a5131e)))) (q (q (q (w 0x4ce0808829009a 0x20ca09cccaf04e1 0xeac0998153838a 0x112415182be8267) (w 0x3d9c2c484a50a62 0x127420e84e70ba6 0x104c182836317aa 0x20d456c866308f2)) (q (w 0x17a43c68c57194a 0xd4c3f880051066 0x40441480331056 0x51425b41c58756) (w 0x24b441a829718c2 0x17a4408878d0aba 0x20a4019882b06a6 0x2dea0e5c3930202))) (q (q (w 0x1342258f670256 0x20b40e588330cca 0x4044148133038a 0x167c0d741338756) (w 0x13433284a90256 0x6be08088290896 0x24b43cb86970291 0xd4c2f4878d119a)) (q (w 0x20ac0d78833038b 0xbfc21041cb8066 0xd4c41781cb0212 0xcc41584f30266) (w 0x1e3449687970dce 0x1e54389878b1342 0x4260d788330bd2 0x20ac1a982ed17f5))))))))) (q (q (q (q (q (q (q (q (w 0x20cc2f4878d0066 0x72c084882d000a 0x198c23c82d28267 0x1e340e58133106a) (w 0x20b400288330bd2 0xcc41583530212 0x1cda080c1011052 0x1db453a410996d6)) (q (w 0x125c2bc83970d6a 0x28441b85ff092a 0x10b475b8e291046 0x20bc1b481091b92) (w 0x20b4279840b01de 0x209c6bb8833000a 0x286019882b0202 0x20a411a82031065))) (q (q (w 0x28608087190142 0x208c54581a3106d 0x64213841b16c6 0x2843ea80ef0816) (w 0x171419089008203 0x2ca44c584230b9a 0x300434480728213 0x3744163806300ba)) (q (w 0x424280882317e6 0x1f5441a841b0246 0xd4c002882d0142 0x209c22580331056) (w 0x2fca084c6650202 0x42409c812d15e2 0x112c019882b06a6 0x4263328101104e)))) (q (q (q (w 0x304441b811102c9 0x2d2474781fd1876 0x24b41f9875f0e9a 0x97c53689850e5e) (w 0x42441482350c2e 0x2843ea87f106a6 0x20b42798101104e 0x54c019882b000a)) (q (w 0x28623a89768067 0x4063fe80051ea1 0x16c2084cf491129 0x363a088c3130636) (w 0xd4c0a441238052 0x37a40e28a328267 0x29aa09cc1a90246 0x220c3fd84af038e))) (q (q (w 0x331a0a9c8010cc2 0x19143238b770946 0xb0c3df8f85025a 0x33fc6068d5918b6) (w 0x21ec16986eb0d1e 0x54427981bb1002 0x68e12a835302aa 0x11e42128fcd0fb9)) (q (w 0x641a981110346 0x143308e250a8a 0x4e412a8de91466 0xd4c33182d28223) (w 0x1f7423c85e70f1a 0x157c12a886705d6 0x44600c81390222 0x354400284311c49))))) (q (q (q (q (w 0x4e608880331466 0x3ecc0888d510065 0x68e08880330272 0x29b41a985eb0e5d) (w 0x1ac034886e835f 0x6647ea41bb8066 0x1354019419981b2 0x72e1738ed0838b)) (q (w 0x271a032c06519d9 0x30433441d982f2 0xdc4bf4203817a 0x1ab41018b1901c2) (w 0x220a01bcfed0d4a 0x27ec45c42238032 0x1a5c3738036844b 0xde2f287971522))) (q (q (w 0x17942e2867b0f19 0x35dc42842359336 0xde12a8036848f 0x18aa137c5cd1621) (w 0x14fc32f85050ba2 0x36946f442718aca 0x6a41458b13053e 0x71c1fd8614852f)) (q (w 0x1594138853f0ac2 0x21e414b81391002 0xafe0d485df000a 0xb0e2ef853f0271) (w 0xbd209cc5df0271 0x185409a80ff19f6 0x71c14b82bf07f6 0xc6c09c85650ac2)))) (q (q (q (w 0xb0c32f88010c66 0x54c00288790352 0x316c53287be81ff 0x67446886e50d2a) (w 0xcc088856509b2 0x3fe32f82c301fe 0xb84088c5a914b9 0xf8c09acdcb00ce)) (q (w 0x3b64019865f0716 0x354209cc0ff10a2 0x3b6401981390a7e 0x119207fc0ff10a2) (w 0x3fc43a853f07c6 0x197c51a41398352 0x4e609c80ff81fe 0x54e03386bd19e9))) (q (q (w 0x9ee6e5827b1b49 0x8dc02e8c01118d 0x1a5449980e501be 0xcc2a280fe852f) (w 0x87c7ab40ff8272 0x1cbc54886e711fa 0x4e612a87330e52 0x33941ac835b087d)) (q (w 0x23441a581ac843f 0x35cc2f241ad8a16 0x2ddc2778cc6857f 0x3fc3318d7b0c16) (w 0x278c2c7839c8587 0x8e4373892d0b7a 0x17943d087970f1a 0x11e40e387dd07f6)))))) (q (q (q (q (q (w 0xb8433185651002 0xb0c17ac0ff10fe 0x3e143b28cc68587 0x4b425688070a82) (w 0xbd46bd860b0c1a 0x21fc33188010586 0x4b425642c381fe 0x14f217ac0ff10fe)) (q (w 0x396c0f6809b0056 0x278c25680830112 0x1e5c3c686e7125a 0x33ec40082f50bca) (w 0x11e43ee85d108ea 0x39740e3880707f6 0x21fc1618663171e 0x1c14046402b81fe))) (q (q (w 0x24cc3c688df0f2e 0x75c01940838f2a 0x26e75d8208811b 0x13120b1c1630065) (w 0x32a0e3c2371676 0x75e5a384611b1a 0xca104ce950065 0x1b9c51b41d383a6)) (q (w 0xd8c0bc8b1a8587 0xbd606285290a56 0x3cfc14c836300e1 0x31417a8cd90626) (w 0x23543cb8a910b0a 0x25c452d40718f16 0x12e405742f58c96 0xc5c11e86cc815f)))) (q (q (q (w 0x3864546833b0682 0xc861ec89e085ff 0xdde2e3867d1c16 0xcec16282190209) (w 0x1e5c01a87050dce 0x17946518c6d0f42 0xf14663439385d6 0x35c17b43a388ba)) (q (w 0xf0e1ca8498875b 0xe8a1e2c3451681 0x19541f3894119f2 0x50e54f8143122a) (w 0x17a050c6630141 0x11cc7c8405f8c12 0x150449843cd88f6 0xf9e47a835e87c7))) (q (q (w 0x10340db43eb8686 0xe341e78c5b0842 0x1a5c49687130a92 0xeac3cb878d0f2a) (w 0xcc033835f0bce 0x384c43783eb0a82 0xd8425f834b0e3a 0xf3e29f83e686bf)) (q (w 0xd7c3a38d77102e 0xd0a1afc3610686 0x7421e7c361079e 0xcc2a0824f1a42) (w 0x322c3c3813f188a 0xd841a18c890696 0xf3c437835f0f02 0x21bc2f087950e26))))) (q (q (q (q (w 0x334c390413f879e 0x1c8c019813f1ed2 0xd7e6bf87208687 0xd86391813f1ed2) (w 0xb8c05e813914d9 0x5447bc8fef11ba 0x4e61a9825502aa 0x2054314847b0601)) (q (w 0x182420383a90ad6 0xc343aa8139103e 0x151476c877b0156 0xd8440b80050cbe) (w 0x5040ef83490e3a 0x4fc7b4872103d2 0x1c8c54f83430e46 0xd1474884448273))) (q (q (w 0x1c8c1d38c3f068e 0x114409c83a10736 0x52a0a0c5df097e 0x1c4c46682371aa6) (w 0x24b467187951266 0x52e2f483530f1a 0x1c840aac35305a5 0x82c00a8479029e)) (q (w 0x1e3433180ef027e 0x1e042f387970dce 0x3dd200ac7230282 0x12ec3a28fef1452) (w 0x2f422486750912 0x2cc06383bd0176 0xcc76c875504aa 0xd1c1a2871d1306)))) (q (q (q (w 0x30fc00a87fd0202 0xe841cd8723074e 0xf8c28d41418272 0x77c0a0872083bf) (w 0x4fc1a480150ffa 0xe841cd8723074e 0x11943c040158272 0x11946b387808283)) (q (w 0xd1c1a281230066 0xe6c39183a7187e 0x5407781390742 0x77e00982f88247) (w 0x7aa09cc0110271 0x184c0a641e9894e 0x7ae06b8590829b 0x32f2057c4a9015d))) (q (q (w 0x197425542f9860e 0xc362a585b28603 0x32e21a1c57f0a9d 0x4419843618a96) (w 0x86e10d837c8663 0x17ba010c1290041 0x189c30a437d8caa 0xef62a280328753)) (q (w 0xca124c2490065 0x56c019424b8496 0xf3e2a1803282b7 0xca1f1c5410065) (w 0x14ec01943e78a6e 0xade15b803287d7 0xca127c24f0065 0x6fc0194245848a))))))) (q (q (q (q (q (q (w 0x1ae0358032837f 0xca034c0690065 0xacc019416182c2 0x6360c680328567) (w 0xca0c7c18f0065 0x65c01941918322 0x6560ca8032832f 0xca0afc15f0065)) (q (w 0x64c01941c98392 0xa601480328327 0xca0e7c1cf0065 0x6a40d0403383a2) (w 0x6960d481a48343 0x5d20b7c1a902dd 0x6a403741758352 0x6a60d4829e80df))) (q (q (w 0x48c437871d093d 0xd1c1a28b4a83a3 0x30fc0e887810952 0x4e41cd83a1074e) (w 0x48c4378c6d0e46 0xe9c1e28c3e83a3 0x4e41a3839b0742 0xa7e0e887550e46)) (q (w 0x7ac23282b31435 0x23f414f8489015e 0x177400c85e50f16 0xe6c1d083a7187e) (w 0x1d5429c874504c2 0x4e41a3834903a2 0x48c4378723002a 0x14240a28cf4802b)))) (q (q (q (w 0xf8c2f387970d82 0x14fc4378c0b0ef6 0xd2409f85650a06 0x2d02057c0150e46) (w 0x48e3aa81eb0386 0x1594281853f015e 0xd1409f8349002a 0xe9c61f8019068e)) (q (w 0x1c8c09c839b0742 0x21bc62283e2802b 0x3e5c67a40af8a7e 0x1e5c360813f0692) (w 0xd1c1a281230bce 0x48e2ef80af084e 0x6845a084890b29 0x14a43a2857b0466))) (q (q (w 0x541a48efd0a5a 0x70e0578347068a 0x48e0e181230ef5 0x27ec0e1c1630a0d) (w 0x2bc00a8349027e 0x1862091c12303a3 0x1d142ff832d0f4e 0x1c741c5829b0eaa)) (q (w 0xcb43aa4233802a 0x186424487a71682 0xd1c1a2871d11c6 0x19643a280150bfe) (w 0x5bc03385470466 0x156c106814503a2 0x384c28185071de6 0x4fc1a4812310de))))) (q (q (q (q (w 0xe841d3839b002a 0x8bc0d040af815e 0x6861f181c28247 0x14a209ec13d0a0d) (w 0xd242c28bb3068a 0x27ec00a41d18e8a 0x7461f581d0841b 0x3efa117c23f1955)) (q (w 0x2ccc1b487290e82 0x2cdc0fd423386a6 0x366c3908353037a 0x10c43aa8261056a) (w 0x1dec1b48665041a 0x3140de423f800a 0xe2c3908755053f 0x199411f83bd0342))) (q (q (w 0x1dec1068349027e 0x36d43a2423f800a 0xa42bb8e630eaa 0x11343c0820d077a) (w 0x15da1b4c23f084e 0x371c3aa87210a7e 0x83422683690862 0x8fc21380050ef6)) (q (w 0x32b41a2423f90de 0x131424480d71682 0x1c841a98bf70e9a 0xa409f83490342) (w 0x8341de8e1b0f02 0xd1611f874710de 0x35c1a28cad068d 0x30441cb8dfd0eaa)))) (q (q (q (w 0x97c5fb868f0e9a 0x1e043a2811306a6 0x68470d8e630e42 0x5438e83bd0052) (w 0x1dec1068349027e 0x21bc11f8747000a 0x2bc29f813c868b 0x1d1c4378349027e)) (q (w 0x3a4c0a0413d847e 0x1d1c106886f056a 0x50609e8345047e 0x7ec1b1844b133d) (w 0x1d1c232878106a6 0x4f4390820d047e 0x1dec0a087550302 0x8fe1a2886f000a))) (q (q (w 0x2c043478335157d 0xd4c11f80e31a52 0x5043aa818100ce 0x1dec1a2813d0e42) (w 0x38e00a886f000a 0x17a4071413d9946 0x8fe61a8ab08283 0x8fc4cb83130759)) (q (w 0x1c742ff8c851742 0xd240d08721002a 0x83415980e3027e 0xd1446d8744868b) (w 0x83403182610566 0x1e5c382813d00ce 0x1e2c47e878d11be 0xd9c36d43458282)))))) (q (q (q (q (q (w 0x24243658d6b187a 0x370461984f3138a 0x7442de877b0af6 0x1c8438e86330cba) (w 0x233449687970e0a 0x1e2c4d0878d11be 0x4b404f82110282 0x1e1c127840500a2)) (q (w 0x68400a861700c6 0xd24106813d00ce 0x2e8411f4211827e 0x1d142ff8a03190a) (w 0x1c741a287550422 0x6843908063002a 0xd24106813d00ce 0x237c3cb8705027e))) (q (q (w 0x5043c588fd0f1a 0x96c1108376827b 0x20a0a0c2950532 0xf443c688df1b4e) (w 0x20e3ca89330996 0x38c1a285df16dd 0x68425087208423 0xd2409f871d0422)) (q (w 0x24b43cb8697041a 0x17943ca89330f1a 0x4fe071813d0f02 0x3582108c35f01c5) (w 0x34c417082218106 0x179409f8211015e 0x38c106813d0f02 0x35dc0714015802a)))) (q (q (q (w 0x502057c0150e8e 0x17fc18d8e0b1742 0x93c0978bba827f 0xfac019412f80ea) (w 0x57c0194141832a 0x16d400a42118496 0x22ba00ac0250392 0x35c72b832f1a1e)) (q (w 0x36c65188b4804b 0x36e096809f00a2 0x328c3cb801b1f55 0x72617585e50726) (w 0x2dc0b34345915a 0xb2c06e41678baa 0x2dc08c8f6b0236 0x4667b7867481bb))) (q (q (w 0x24b43408d5d0849 0xb3419d86fd0dfe 0xec4367869b01ce 0x1314265845707a2) (w 0x7d401a8edc8237 0xd0407282cd0432 0x32fc38286970676 0x22a4051811b0eae)) (q (w 0x39e22c80e68237 0xb364548005113d 0xd1e125824503d9 0x76a1a4c655129d) (w 0x39c30f869b0402 0x3dc07c85c5081e 0x59445a82f3083e 0x22dc14a8319062a))))) (q (q (q (q (w 0x22a440b826f1c42 0x1a3446c88df0d3a 0x23ec43f89751c6a 0x1fa406f868f125a) (w 0x3c00480e281cf 0x13a45bd804d0026 0x76e22586650bbe 0x692100c44b04f9)) (q (w 0x8c037427d810a 0x72e0e586c280df 0x38214ac25904e9 0x9201cc039007a) (w 0xc4c64840258976 0xd7e127808c807b 0x2a4446f88fd027d 0x4fe3cb878d0f16))) (q (q (w 0x38a1b4c24b0119 0x24ac49382690326 0xdde1de8e6284d3 0x3a4075808b01c5) (w 0x9c2045c121024a 0x9d444782e1028a 0x38e12a8a3704e6 0x3b7a074c16308a5)) (q (w 0x3ae1f58585032a 0x8f46608f390d21 0x3e947c582f68243 0x9c6402816102b6) (w 0x73a13ac3bd0de5 0xd7a1c9c2a9040a 0x15fc5eb435f80d6 0x2854029439b863a)))) (q (q (q (w 0x2ee21b8c0c306e2 0x1cac22443a187b6 0xe741dd82b8874f 0x18242b5805f0c52) (w 0x1564402816480bf 0x278c7c042b9911e 0x1b9c4968f2110a6 0x179c3cb878d1522)) (q (w 0x2ff46f38313110e 0x18242ac84b10b4e 0x1e5c4f9878c875b 0x259418743c58bce) (w 0xb8442988850bc6 0x1f7c4bc8349028e 0xae41d68ef3078a 0x15642038609100a))) (q (q (w 0x3e045fe42b9911e 0xd2477984b10b4e 0xc3e3ef8407100a 0x3bcc4bc82e111a1) (w 0x1f7c18788530d16 0x179c3cb86e7080e 0x3f22187c88f0ab2 0x1e34442830f06a6)) (q (w 0x1634504430f8bce 0x278c1f1837d0fbe 0x24b418785651b9a 0x179c3cb878d0dce) (w 0xae644782b9100a 0x4e6003800d0271 0x36ba187c37f0e49 0x13cc5a48f7d1ab6)))))))) (q (q (q (q (q (q (w 0x7b40ad808c86fb 0xe9a020c18f0082 0x644427418f8742 0x4c09e437f87d6) (w 0x11d42378009001e 0x215455a82d28743 0x2b6c3b2813685a7 0xb542e883470a06)) (q (w 0x185c09c89571af6 0x16fa09bc3e30aca 0x14bc27885b92012 0x6442c4837f048a) (w 0xd2c523419187d6 0x53e4ab814f05c2 0x21542ad855503cd 0x24b4466814f01e6))) (q (q (w 0x179c3cb878d0dce 0x53e0c3826481e7 0x5ba16acd8b15b5 0x29c19240318062) (w 0x92c2e0416f8aca 0x24ea1d3c3e30ad2 0x3d3c3e6841500c6 0xfec1f783ff080a)) (q (w 0x15240238390875b 0x338c0fe837d194a 0x2f94630875b19c2 0x11e466892d1136) (w 0x7f61f181630a15 0x8a21c8c1390535 0x8a62c28c77040e 0x226a036c02300d9)))) (q (q (q (w 0xd745ef43c59afe 0x73a0b5c57502d6 0x2405740418082 0x16f2004c013001e) (w 0x832009c3ff0ade 0x8360088007001a 0x84a043c08704f9 0x57c13ec0790492)) (q (w 0x15cc0af850486bb 0xfb60ad832a87b7 0x176c1f2804b061d 0xcbc2218b0b088e) (w 0x3642b8430f8976 0xfb206cc2b30326 0x10d21f2c2b30606 0x2a341cb43ed8566))) (q (q (w 0x1b1c05e866e8827 0x25a406f8cff058a 0x110220ac6ab1fce 0x193c2e98e2d1ada) (w 0x338c1be44198c9a 0x397c42a8ab50837 0x24b442b87d9079a 0x1e2c4d0878d119a)) (q (w 0xf3630b87950e26 0x8862f482ed0441 0x25620a1c3b50285 0x15946e682e11782) (w 0x106a1dac65507c6 0x37cc004441d86a6 0x156c1a581fc8843 0x195463983cc8847))))) (q (q (q (q (w 0x26400483ab080e 0x10821d5c5e9080e 0xb7c1a4832f04fe 0x4e432a83ab1de2) (w 0x1f14434427f8c2e 0xed4084814b0fc2 0x278c32a8617119a 0x1e5c373878d125a)) (q (w 0x101c04c80090bd2 0x13f41da88768213 0x11444f1827f0212 0x1e5c3738d770bbe) (w 0x4262f4878d125a 0x2640a5c05f0011 0x185c09c8655080e 0x195415981428133))) (q (q (w 0x50e1f486170272 0xed411b841d0abd 0x185c084809910f2 0x24b46bb85df08a2) (w 0x1e2c4d0878d119a 0x17a43ca89330e26 0x12ec757830e8133 0x2292084c5df01ae)) (q (w 0x2a443828221082a 0x17a43cb86e70d2e 0x27ec208422184aa 0x3c3411085ed0212) (w 0x1e3446f85df08a2 0x217a084c0990bd2 0x108c42a422187da 0x2cec61e8ce3126a)))) (q (q (q (w 0x237c7fc8d7702e2 0x13141e8878d125a 0x25642f487951266 0x886110863307da) (w 0x173c1a584f10385 0x24b41f18eb91aa6 0x1c4c3c589a10f1a 0x24cc11b87970d2e)) (q (w 0x9fe45685e90f2a 0x9fc44d8be50835 0x233449688a5046e 0x1c4c3c589a10f1a) (w 0x9fe2f487951266 0x35dc6fe8365038d 0x30b43ca89330d2e 0x237c6e0892d1ff2))) (q (q (w 0x17a43cb87050f1a 0xb7e4ac8d6107a2 0xa6c7b5859d0ca1 0x70c0fe85f30ba2) (w 0x9fa0e1c3e30976 0x886319822105be 0xb840e28c3d10ed 0xf440418247038e)) (q (w 0x21ec26284cb05be 0x26408482210822 0x1e343ca892d1266 0x20e3198d770bd2) (w 0x86412181cb0da5 0x1c147388b6d03e2 0x1e3446f87970dce 0xc2410940998bd2)))))) (q (q (w 0x223c32a82b88213 0x22141f1863c838f 0x17843c681c71666 0x70c1a58d7c8397) (w 0x7c66bb8875100a 0x72c0f881331109 0x1e3434b892d119a 0x20e04185e10f2e)) (w 0x195c641814703d1 0x1f6423c82d30c12 0x195c51e831317de 0x99cd7710be)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3173083187703512612868),(2,2040039),(4,14631420108),(7,119860593524871),(9,9445804946159421489325),(10,64986515060305552884154408),(12,2072663),(14,1531393201653489669),(15,207261968801797),(16,631416521395984781813470076980),(18,9408807852129016610960),(20,136901613223976),(21,1139536614907363414),(22,1026944425064693846),(24,887303695665373225),(25,8560081975006121230376),(27,36573769629523772147302404),(28,18791063559),(29,18790932487),(30,1148555359436914751),(32,4705979597358883394684320961953832),(33,1531377812048060494),(35,1032550203727061803389216940084),(37,896320791733747847),(38,136904298946775),(39,7305658333200229924999),(41,153937466695687),(43,8560320698769103339557),(44,572023680243523613),(45,1751958533391704108),(47,9445881522746249461812),(50,34087612235793),(52,79723788034088),(53,79723788017704),(54,81923281068166),(55,81922811281449),(56,113950667383118513629225015),(57,1207024624592855044),(59,5192928284428645698096718912176285),(62,9445881522746920550557),(64,8117504253867792375965),(65,1148544363850047528),(67,1035919733248090153),(69,4503165401215386987791949969260664),(70,8560118009300698333224),(71,229255288569862),(73,69827377422389),(74,8389599261),(75,38387859362267956112711720),(76,4612231012259973103632),(77,567654128889528430427140149752503820730412),(80,139103322087612),(83,127008962437172),(84,1044962121573064870),(85,1139534965237276850),(86,68722698297373),(87,9798992004),(89,55528894382085),(90,86321663205428),(91,86321663090740),(99,56628540227591),(100,102762605728309663215173636),(101,9408623198495906701364),(108,968374534258720808),(109,76170628607400296552956028),(110,77076068386338228367564852),(113,93096475620322620222136373),(115,1116978477548363798),(116,8449437548705657290792),(117,9408879910273145815080),(119,1015895),(120,15436669071),(121,77380587498729545914564661),(125,8191210138977971642510),(127,139104932773974),(128,981897982155620454),(129,140204712902719),(130,762603102947862041928107343876),(131,12544173309378806464516),(132,623993112917222048522187145269),(133,14648255179535881527337),(135,119990573529169358836113412),(136,4026966024),(137,68726255525965),(138,631424987086797864001653383302),(139,123159664394295),(140,222673921687556),(141,74957828471566850140069901),(144,122112945239815046927032358),(145,860287595594170409),(151,8301741978034516303912),(153,69291181851875675207638953736689598517),(154,1139547610290757673),(155,9445872502354197839912),(156,1335420),(157,23623114769),(158,1013428123457339524),(159,113945944534679557234941974),(160,8523220017553651859496),(161,631425892489665254299575681064),(164,107606942992735544608718888),(165,77380661434344425370435636),(166,120960977658043),(167,12544263408313080143911),(169,56628540153892),(170,15385737618081358585909),(171,10773348923201055662084),(172,10773348927599370608644),(173,95118829191208),(174,1144039658133823529),(175,125905692565544),(176,90718635196456),(177,125905154768936),(178,1148557007630123060),(179,1130498624762978356),(180,125905692565556),(181,1130529414310109317),(182,125905155432500),(183,1139541563112464436),(184,7181353014),(185,9445872497402972487837),(186,1026911433608568873),(187,7674624745370176069774),(191,38388006936212297639977001),(193,13208332681418425835527),(196,262460819745340580137078677510),(197,140204444344510),(198,100617059360808),(199,633896634670517785849616531606),(200,9445773393467258994728),(201,100616522227752),(202,127005875298344),(203,127004801294376),(204,968374537145409671),(205,9335083923479846879284),(206,77379960331966627763953717),(207,572024230267830320),(208,1031448572635545640),(209,1139536065151549495),(210,1035923583015108649),(211,1035927981531652230),(212,101717039816745),(213,8707908163812231250052),(214,71335183677927801187917877),(215,6913040420),(219,32040076400018327283007504),(220,572025878461734967),(221,9150242665829321605160),(222,56631627538454),(223,101716705206312),(224,940911810518255801553451876477),(225,77077470577600051758399528),(226,1031427681042202664),(227,9408848352086244196405),(228,66527567454237),(230,846777896961876020),(231,8560118009300832780328),(232,8523053361275547402280),(233,8560118003803140194344),(234,12988039205703572529230),(235,631412290155629643059306758196),(236,1396207702229049394),(237,1121520017173307552),(239,119860929085644),(241,6287809451552326257156648318681092),(242,8707750515283405938852),(243,229254952878133),(244,1148541615004549206),(245,100615448461398),(246,102266259734690),(251,14020966716627682312237),(253,3800484181234002763814),(254,1062975419294580776),(256,1121520017039089871),(257,213858702778372),(258,105016045478050),(259,1153052362061512877),(260,1121522215793655848),(261,66526225276957),(262,1335349),(263,180326417145897),(264,8560320669634796781608),(269,14094924830806597050415),(270,4464571480832150511656),(271,2576128493481046685959167754600503),(273,139654957023358),(274,139654889193525),(275,1148538315999994006),(276,633902378396425620482678194338),(277,886458768070675109866157563942),(278,63144820864140877340302565410347778103),(279,122113314269310600025178129),(281,12581143384563447947318),(282,68727597793348),(283,23623114829),(287,7748194942241065057763209997778960),(290,11879702568),(291,117659958976566),(292,97318390079528),(293,11879686184),(295,11879456808),(296,67102135271651103980306574),(299,127008962355252),(302,1139534415212552337),(303,56631359037508),(304,12282388532),(305,12550823988),(306,186924090900486),(308,77075810226492939042750504),(309,1121499673590276148),(310,837769598262722613),(311,417814),(312,67706635124487806859509800),(314,139104932528168),(316,9408879927867479441540),(317,1139547610291675188),(318,71333560112247742124924968),(320,846777896962129972),(321,9445881510652964102334),(322,828760198978109492),(323,846774597487591476),(324,846777896022474804),(326,1139537164662710374),(327,124826092322162294569361431),(330,169328347742227),(331,1932114066244640823),(333,1153061706769203362),(334,23018520584),(335,56631627538487),(338,1139534415682797773),(339,1130507972356915350),(345,101717106917416),(346,136901614297140),(347,136901614297128),(349,28992053308),(350,136351858475061),(351,68727597465660),(352,15828837793054843510881),(353,238052656472117),(354,175942530408493),(355,68723503505420),(357,103915459944500),(358,8053940326),(359,1842040974185308206),(362,9445872504003733455012),(364,1121500773102043188),(365,136349106503689),(366,828757449729155124),(378,96723511450691433173680333),(379,855785096552300596),(380,9334845229950213267601),(381,103916399468596),(382,139100906020916),(383,15090877874001274118185),(384,9408852905717812002978),(385,139100905906228),(386,139100905775156),(389,140203706269883),(390,4021840609816753848364),(392,1720444885033271351),(399,1720444884026351671),(400,4095636603756207259692),(401,38085074311363111413989420),(402,8781713155606768435252),(403,1148522920622260386),(404,1148557008703864884),(405,846777897297674292),(406,130870906009286561616986153),(408,77077212075463598836686900),(409,1121499673590530100),(411,208923115118717),(417,4686022490508392587311),(418,1134975283938893853),(419,102266460979240),(423,140202833731774),(424,828762946817654836),(427,1035927981531652233),(430,71335072812820728521039912),(431,8560118002702353473576),(432,4021840617514677665836),(436,8560118007651430891560),(437,129757876101284),(440,463918595878232071),(441,851275997957562420),(443,140204444155944),(444,4686036002956542484535),(446,7261984150551761667385009428332612),(447,127008761045032),(452,1121496923536261172),(453,1153058409375260724),(456,1153061706769203324),(457,4705987024999377424435598043922472),(459,1837526928123871308),(460,9408979025201693687970),(461,1720444885033345071),(462,1139514621251829812),(463,968378385838825650),(464,1139534415615680718),(465,8744761115165628940374),(466,1823980390281453574),(467,1153047412648288296),(468,626467785730337810705343070260),(470,113950556671123925709234300),(473,1639370194458026028),(475,828762948495392820),(476,9445777926760680521892),(478,16712015912),(480,76775349870719781284741294),(481,12913153249393488019533),(482,138553766936697),(484,1022420481855488052),(485,9335043405928150999180),(487,136904835899432),(489,14094789722819252576264),(490,1720444885033148487),(491,563017030408970281),(493,9335097462319832473640),(494,210564999929897),(495,70126147029240944149037108),(496,118208037281844),(497,15638241320),(498,1139511322648936488),(499,128108608659496),(501,15638257704),(512,8302034751047588880529),(515,140204712845519),(520,16913186940),(521,32039854985043497319833646),(524,77380661330763833635692734),(533,140204444524760),(535,1022608598670481767612419940439),(536,56630687752233),(537,8412548518521824772136),(538,1148536114828992564),(539,968375087236792383),(541,8449437548707335872564),(542,8449437545957482864692),(554,314470320990746151607964385324),(557,3449173),(559,1026906480504545308),(560,9408636703796895031348),(561,127008962699471),(562,1026874047126208553),(563,963856090553565245),(564,1148541614736203933),(565,9372081020809457844379),(566,1052357243690982082456530075695),(574,27450318903),(577,14647975868945192624151),(579,193520556818449),(584,1139536614906896436),(589,8781695141208057888974),(591,66527567814711),(592,12988039205703572562017),(601,66526963597329),(602,626473526762809309505466318900),(606,9408839381174766108724),(608,55530840309768),(611,139652339056761),(614,1026943866785669161),(616,846777895552704564),(617,136353804419100),(621,67103315912816914985099409),(623,102762605831893554693193732),(625,1540300898462031959),(635,15436906723),(637,4686022494356817502249),(640,1153058408301518900),(650,981902380337037433),(652,1612349146650828807),(654,91888692688094768088285189),(655,633902377621617324592161013894),(656,855785096552194183),(657,77380587633839737316589620),(658,175930249445405),(676,180325276221481),(681,224855966539780),(683,10330654112321108541495),(687,125358687854692),(696,828762947891413044),(700,563017030409273421),(704,1648378493358686257),(705,1648386740299874350),(713,1117016417612955768),(716,794641),(719,1153045214564819101),(720,1022632168001088806074351689766),(721,193522570109007),(723,1153061708313092311),(724,27984887861),(725,9445872500154973249752),(726,14943448036599673921612),(730,968375087236694163),(743,13209454080476299665487),(758,138550679355445),(760,6490685541978368007296442041704477),(761,1044961020786090036),(768,126039077015507370509312060),(769,572015433302319145),(776,77380661420844620061180066),(785,196819762864198),(790,8449455560357066211380),(794,126035202667773253900558386),(800,77380587552798587014054061),(803,9445872504002122743953),(820,213856219611140),(821,153935319212039),(822,1139535514053419196),(823,218254266122244),(825,1751958533056086060),(826,222652312633348),(827,224851335888900),(832,3449113),(833,881501563282706316697627066372),(835,34087612104721),(837,139102919516317),(842,3514649),(843,3547417),(848,3514653),(849,3547421),(851,3252517),(853,20670013493),(855,12818784316),(861,314468810091802611544410341380),(864,3547433),(865,1769972931565568044),(867,1783483730447679532),(868,886403153092134329877170602060),(869,1819512527466643500),(870,1842030525603495980),(877,1824016129241759820),(879,3481929),(883,3547445),(884,1139534415682314385),(886,2695236),(891,6510329897),(892,14093884496543895789647),(898,3547457),(900,3318111),(905,3514697),(924,3449175),(928,15237474529527617470473),(942,3449189),(943,3481957),(953,1139547610023682263),(973,138555176222816),(975,3121193),(980,3481897),(986,27985420348),(990,13909417045359224873001),(995,991249),(1001,138548934582325),(1019,140204712976574),(1021,140204712927439),(1022,1117012568181407864),(1036,9408974512256620175567),(1042,66526225334325),(1048,14811038588914363713847305),(1053,114905475219464),(1063,1044962122311000230),(1069,1139534415682830481),(1076,66524480462901),(1078,5),(1099,11806744970122809753660),(1104,1819524075560099884),(1109,38387305919409498479910956),(1122,1720444885033271358),(1124,1711554783766782029),(1125,9445872501254350430382),(1126,3416421),(1128,169328817659957),(1129,7674638256168252833927),(1130,3383639),(1132,3383607),(1135,3416445),(1136,563017030140936252),(1140,1071984270166614182),(1141,18791194679),(1142,1153061708313116883),(1147,871548175626963953976181620780),(1149,2785367),(1150,3383679),(1151,3137917),(1152,169328347856925),(1153,1035932930072174726),(1158,6912925718),(1159,270245118056046618),(1160,25568968752),(1165,210562987049040),(1166,108202661326193491427246103),(1167,9445881510652762488994),(1169,180325276221445),(1174,3416405),(1177,3514721),(1178,208915598770267),(1183,20737433680),(1185,9150598491985956544632),(1189,1724912745834659862),(1190,69827377643549),(1194,169328482099236),(1197,32039854985043497118449708),(1206,139653278580805),(1210,3416373),(1212,1153060606586618013),(1217,6778429481),(1218,6510215236),(1221,3514709),(1223,9187491980684071469263),(1227,8120680496),(1228,8389599292),(1230,69827109331031),(1232,3383655),(1233,1720444883154198590),(1236,1139534415481462938),(1245,8523620439),(1246,71333560125763489279221905),(1248,68727665008700),(1250,1612464595372122159),(1251,1396185707164614694),(1252,69827377479740),(1255,13691822217),(1258,1724930340168548422),(1259,3449161),(1263,1153061709319880926),(1264,4095636594410358423596),(1266,3911083585281550499844),(1267,208923115102330),(1270,2793753),(1271,229256563998780),(1272,563017030140821564),(1277,1024053),(1278,140204712927415),(1281,175930383720496),(1284,1139514621251829917),(1285,13691822215),(1286,572024229395677246),(1289,23623114831),(1297,193536865796193),(1298,3121495),(1303,208915733127276),(1304,1396185707164639270),(1305,139104865665144),(1307,169333179736117),(1310,1148557008301646014),(1311,68727664525341),(1312,77380034150470326601253037),(1319,1148555905367113890),(1329,4161085457),(1331,120411020517526),(1332,180325276237865),(1333,9445881522747390787746),(1334,2785381),(1335,186932279033910),(1336,22817841234),(1339,8560320698771720609914),(1342,3121253),(1343,162730942472230),(1347,2293801),(1348,2785331),(1352,3547447),(1354,1148536114761842854),(1355,1017933926738911410),(1362,1711436586065436741),(1364,7674638256168252850309),(1368,32038674262801896899411984),(1369,5838921769),(1370,125356539945014),(1374,56630687858729),(1375,229256563556412),(1377,15302434981),(1383,141303955308668),(1385,5369266184),(1387,18790817809),(1389,1139538264443338916),(1390,2531609),(1391,6510215190),(1392,38387490413869084560539692),(1396,1860056471401062438),(1402,6510215176),(1404,23689920565),(1405,22818627666),(1406,139104932921560),(1407,18858262596),(1408,279253416017051656),(1410,1612349146651058246),(1412,136904834859108),(1414,233652999553065),(1416,671766),(1419,9408965495159814340742),(1423,69827377463351),(1426,186923755389005),(1431,2629673),(1432,8412535009374424711209),(1433,3416165),(1436,9335174028461703037104),(1437,38085074455495893823635532),(1440,999917328870719671),(1442,22817841239),(1453,9150553435095270719608),(1454,1148554809748234455),(1457,712759),(1463,136351858475049),(1468,9445746394417134698656),(1470,9445746394416664912029),(1472,828762948696006679),(1473,69827377963068),(1474,1153061709118447799),(1477,66526762426423),(1478,572025880273731646),(1479,1153060609606852796),(1482,9408852906269715513494),(1483,127008962560166),(1486,26642366473),(1488,1711436586065633325),(1489,138551150108828),(1495,1612349146651205670),(1496,9408852906269715611798),(1498,1441220602986995729),(1499,828762948696850495),(1502,66497856797758229383905413),(1503,1612345298226036774),(1505,1139540462862303355),(1506,208915733127228),(1507,8781650092566125265041),(1509,1148557009174143191),(1511,1148554259388268664),(1512,10470203527),(1514,1153060608063275196),(1515,1720444885033402430),(1516,1135007172124975158),(1517,9445881505702342918306),(1518,1135033560404377661),(1519,1130533264211607716),(1520,1613832),(1521,9445881505701738938530),(1522,138553766936645),(1524,1720444882952609847),(1525,1153061709319880919),(1528,2302020),(1529,557064),(1531,3416132),(1533,229252738285621),(1536,218256749289476),(1537,18790932499),(1538,37782842978067640652111918),(1540,69825498669118),(1541,129757876101316),(1542,170428463505427),(1544,193522570109019),(1545,1153061709319692478),(1546,69825498693694),(1549,93091199274966624147718150),(1551,14094708658021262041135),(1552,27985223762),(1556,3137817),(1558,25502392427),(1559,7707627648060377677519267037806652),(1561,25502392379),(1562,1720444884831576111),(1566,22817841243),(1568,139103724937437),(1569,3547177),(1570,991273),(1573,9298127387684947132540),(1576,55531176329224),(1578,93695846661227923003334678),(1580,14093884495994609393686),(1581,2293777),(1583,1612345298024325127),(1585,18790817797),(1589,1612345298024915023),(1590,991254),(1596,1603340847884836932),(1597,210023767433310),(1599,1148544913942167758),(1600,14094897809210108289103),(1602,175930384293947),(1603,1004420926618452022),(1605,180326417072145),(1608,1148555359436914878),(1609,1265537886321950728),(1612,1148545463832068262),(1613,14094897809208564785231),(1614,1062977070777532424),(1615,968378385771675814),(1617,991240),(1620,2924645),(1626,69827108929583),(1631,2891781),(1632,1819512527466668073),(1637,572024229194088508),(1638,828762948696924326),(1639,279249567927812104),(1640,827400),(1641,827433),(1642,16644866089),(1643,3911173663870832648210),(1647,4161241096),(1648,22817841157),(1653,9335169515514481582200),(1655,76473265944715673285705885),(1658,1333122118241820708),(1659,22818742340),(1661,1153060608197230779),(1662,572025878663118910),(1664,96725430024628251178475549),(1667,422001312409991878118267488898015192727556),(1670,9408884439714182652111),(1675,77380661366798129219485894),(1677,3514409),(1678,2433065),(1681,14942434715138039472204),(1682,14610393321811267543116),(1685,3547153),(1687,193520556679185),(1691,70126220933327874010955926),(1702,936844940499099788),(1704,125358687567913),(1708,51509735027116656698627264127892078596),(1709,13209345994085242626116),(1711,68727597301805),(1712,8120967262),(1714,140203236532443),(1716,1819512527667970077),(1717,1603350193599430733),(1719,175930383761463),(1720,2891844),(1722,1148554809278390456),(1723,991319),(1725,1153060609606852828),(1726,991300),(1727,991333),(1728,180326685523976),(1729,14021164875011286925388),(1738,1126026365982359730),(1742,140204444524728),(1746,139104932896952),(1753,1008921229388414992),(1754,69825498636343),(1755,1026944424730042468),(1757,314474552821487180410968842286),(1759,53332421566486),(1760,208928685137965),(1761,572025880273862718),(1762,22817792091),(1763,56631627538473),(1765,139104932896956),(1766,140204712960188),(1768,557078),(1769,69827377422365),(1774,140754602934447),(1775,8302034753247350751377),(1779,1153061709118496990),(1783,53330877489160),(1787,557097),(1788,1044961022799282325),(1790,27449819191),(1791,69823552258103),(1792,3726683693039764258852),(1795,436900846740586551),(1797,1720444884832075831),(1799,14906410421715883859997),(1801,136904567431383),(1804,175930383654953),(1807,9445881507354093748381),(1808,1396185707164614678),(1810,139103657705574),(1813,18790662161),(1818,169328482099229),(1820,1400686560898859058),(1821,1396185709312139317),(1822,9445881507353825247377),(1823,84936484700425097595879477),(1825,188023401275411),(1826,4685968444013859700798),(1827,7563957791726800871560),(1829,9445872497398072647697),(1830,1477237308465381417),(1833,9445881511201579065520),(1834,999919528296767638),(1836,76170628665970185546735740),(1838,1139536614907412668),(1839,140204712960220),(1842,126457663250599),(1845,70126220757663846895992982),(1850,15237402456538739040278),(1854,15053020599039849799758),(1861,3539012),(1865,136904298913976),(1867,828762948495523990),(1871,563017030140936221),(1877,1720444885033271343),(1882,140203236565127),(1884,1531377812048035916),(1885,1878069772278186061),(1886,14315123789751604518916),(1887,1148555359436914863),(1892,208915598884909),(1893,11437553349376742924335),(1895,314468810017979606455237853228),(1910,1139547610023649464),(1912,139102583701558),(1924,3911115110478472429574),(1926,208924121587765),(1927,9335079443514820132892),(1931,140203236565158),(1932,1071984270166999175),(1935,1157564204669730870),(1941,13691822229),(1942,25503432811),(1947,855785096552431751),(1954,8120885303),(1956,23891632229),(1959,1135026966690889852),(1964,162730942472228),(1969,1044961020786090148),(1973,140200551743650),(1974,77077507489113046001041542),(1981,1139538264443093156),(1985,1148519072331612183),(1987,1144052860663226554),(1989,105015642783906),(1991,9187491980683735875782),(2000,1044962114592628775),(2004,9335065933273747808416),(2006,55531176124457),(2007,10773348932546904498180),(2008,93098061459254595981475844),(2012,122113314174698170788184105),(2013,1116993323036344440),(2019,1135007721545826428),(2021,138555109081141),(2024,1950115267191652399),(2029,9371981886633818906665),(2030,9335169517714511872120),(2039,69823015346229),(2044,14021056788620162900045),(2056,712745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753262 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22920a3c3450fd5 0xa343f141cb93fa 0x2210cc8a503e3 0x8340994221854a) (w 0x382099c5e90f1a 0x1a94334805518be 0x9dc2e5825902ae 0x1a5c00f81e704e6)) (q (w 0x1e2c4d087970dce 0xc040f785e90f1a 0xe8200fc1cb041a 0x4ca070ca6b0ff6) (w 0x7e041801f10d2 0xac3c681e70abd 0x35dc00f84110bca 0xe84318401f8106))) (q (q (w 0x4ce32e84070ada 0x240f682d71351 0x101c05081330b1a 0x1f32099ca3d1796) (w 0xe442b4815f04fa 0x1e5c34b83c518b6 0x4cc3e9865d0bd2 0x20c106801f05c2)) (q (w 0x7a45ed82468267 0xac050856d0346 0xb840998411033a 0x20c6bb865d003e) (w 0x11a00fc9fb041a 0x1e3425383ad074e 0x1e54389878b1342 0x197409c829b0bd2)))) (q (q (q (w 0x20c09c8165114a 0x2240044047803e 0x241fd8e528267 0x19741f181630772) (w 0x15a40f281c28273 0x27020abc15b0496 0x1abc32e864d0bfa 0x6760238083094e)) (q (w 0x241fd858b0381 0x129c32e859f08d2 0x70453687e08383 0xbcc14d824b02ae) (w 0x20c32e819d05c2 0x1e3446f892d003e 0x4f2023c0470bca 0x11c0088007001a))) (q (q (w 0x35fc43b40478106 0x10444cc82e1038a 0x4f66bb82470286 0x14520a1c02b0345) (w 0x387c276847107f6 0x12bc32e812b0b3e 0x55c233899882af 0x113c09e81430822)) (q (w 0x177c6bb801f008e 0x1974070401f8106 0x15a40d54047894e 0x1a5c2418c6c8107) (w 0xd72070c5e50f2e 0x1b44121413d8ae6 0x67604a87de82af 0x10920d5c15b06d1))))) (q (q (q (q (w 0x156c0e0c50b0696 0x1c00680ae8397 0x127c42f40078022 0x232006c88f115a) (w 0xd2c300401180a2 0x8362f282bf0f1a 0x24b4250427d85e6 0x5e00b827884ff)) (q (w 0x397a070c0e10d8d 0x19545f542a59882 0x195464389de8573 0x2a5215fc63310be) (w 0x161415f819511d2 0x9fc44742bf87d6 0x237c49982b91e1a 0x1e343ca80370d2e))) (q (q (w 0xafc00b85e50f2e 0x11444fd85850a1a 0x5e00f80070bbe 0xff41d188cb0935) (w 0x1efc12785bf0b72 0x6443ca8933090e 0x122443b85e106a6 0x19543fb89df054a)) (q (w 0x1614077841110ea 0x5c4fd801f07d6 0x6461ff8008802f 0x379c2e882291a1a) (w 0x9fe6b2865d094e 0x18440f4824b0025 0x65429585d10c92 0x4e32e83eb0b0a)))) (q (q (q (w 0x50c3cb82c30821 0x1c13f8d770bca 0x9fc6bb801310a2 0x1c00f83eb002e) (w 0x156c1a582348027 0x13d40b185050a0e 0x17c2d38008802f 0x1f3202fc4070caa)) (q (w 0x312c259816106be 0xacc05380eb17ca 0x3ae1f5888f10be 0x37e40f682630509) (w 0x13d412b816306fe 0x21520f4c3eb000e 0xcaa11ac0171afe 0x3640e881610726))) (q (q (w 0x98415981950b6a 0xfac02f80eb046a 0x7c00386330b0a 0x98c14040eb8026) (w 0x1e4124809e83a3 0xf9c00b409f8252 0x17c145800c802f 0x174475f400d8b0a)) (q (w 0x293c01e423586fe 0x8e41258245067e 0x2cec49a855b0b76 0x3fe41f7848907a2) (w 0x161431984cb1ac2 0x24b43cb870507d6 0x237c79687951266 0x109c01ec5e50f1a)))))) (q (q (q (q (q (w 0x1c006858500be 0x3600f80eb0026 0x111c72a83750011 0x84c648856f01ba) (w 0x56c125807f02ce 0x8d4065827906e6 0x177c228819d0976 0x4c2c2805f111e)) (q (w 0x360068007003e 0x3ae0ca832f0551 0x10420cec2610566 0x3400980070652) (w 0x35dc01e4249803e 0x92400f80070c2e 0x2e2c2448070807b 0x21d42f2819d10a6))) (q (q (w 0x7c00683eb007a 0x354027400d8026 0xf61bd819700d2 0x13e32e87fb0295) (w 0x3c5c09c81bf03d1 0x1c1417a40719aca 0x8a42f2865d0f2e 0x1c440c800907fe)) (q (w 0xfac6b2865d009e 0x4c00f80070b0a 0xd1c520400d801a 0x12bc185891f1a2e) (w 0x19746b283eb0b0a 0x28dc71a82188027 0x13e11881a4803f 0x1c605b8bbd050d)))) (q (q (q (w 0x37e209cc2cb0c59 0x98c54b414b8792 0x5a42b989bc832f 0x114027419d860a) (w 0x36622800c809f 0x188202dc05b1d79 0x6fe46f8abf0766 0x23a0f4c32f10bd)) (q (w 0x3ad4091408f87e2 0x7fc30c41239e2e 0x16ac11041ff9382 0x866253865d0ff6) (w 0xd3c326860f0011 0x1862110c4a70cba 0x16341ce4229861a 0x19d202fcdcd00be))) (q (q (w 0x8f46af42499806 0xa9603188308503 0x12673280490891 0xce0b183e30065) (w 0x9fa154c1c90fb1 0x326213fc00707d6 0x3ebc14a42bf832a 0x349426f86a7173a)) (q (w 0x7602a801d0926 0x13241f883870191 0x4ce099809c8193 0x344588a131d71) (w 0x1e3449687970d2e 0xb0e3ca8933046e 0x188c0b88f49006d 0x111c4128363003a))))) (q (q (q (q (w 0x233437384270912 0x1e34496878b1342 0x2ec3ca8933046e 0x17a43cb869701be) (w 0x32200ecca300ba 0x154161801d18f6 0x3411b8ca300ba 0x1e2c47e878d125a)) (q (w 0x762f487951266 0xde0948e470265 0x12fc2ef84510039 0x15347058170803b) (w 0xff400440c98aa2 0xde1278e47006e 0x942099cc450039 0xff404481770972))) (q (q (w 0x5de003812901ae 0x12341f982ff072d 0x11247848cf684a3 0xe62161c36306da) (w 0x22a169c0070976 0x1c03a80791ed6 0x1c1437382c48117 0xb7e094803685af)) (q (w 0x3943dd82f580a2 0xbd43e542ff98b6 0x3dea17acc5b01ca 0x22641a5814507c6) (w 0x25d40f38bfb04ee 0xc2619d86fd03cf 0x124c1f8857d1c89 0x1ecc64d85ce861f)))) (q (q (q (w 0x1c0a194c7570ede 0x3402195cd6f052e 0xd1638286970dce 0x17d21a4c3bd15f9) (w 0xadc1bb435d879e 0x57c0f2850a86cb 0xaaa0f2c24b0ad2 0x1c7c581ed04ce)) (q (w 0x174c02482a684cf 0x35c0c5864d0a3e 0x62e32c8005065e 0x174456d80310a05) (w 0x197c29f85651af6 0x62e25d818a8063 0xa3444342a78352 0x241ff8b7c851b))) (q (q (w 0x646026819086d3 0x316a018c0310999 0xb843e088d115ba 0x22121c3c9790c8e) (w 0xff42b287c11c96 0x242c78b390b72 0xadc429868b070e 0xc413a83bd048a)) (q (w 0x1c32f817303ba 0x8043b98368870f 0x80632f83870896 0x367209ec3070279) (w 0x17443204307854e 0x15b444286290a7e 0xc632f80311306 0x129c272898f0321))))))) (q (q (q (q (q (q (w 0x220c8c44b0cb6 0x12a4095859f1f52 0x35ec30583698cc6 0xe1e33189831132) (w 0xe4662d825d0f95 0x4dc44c83531c7e 0xcfa1c3c663070e 0x1a40574399965e)) (q (w 0x99c0c682ae8747 0xfc448d86f8855f 0xeb61aa89228757 0xece207840d19ad) (w 0x2bd21dac1930559 0xf163e582db07ee 0x41a1e6c3f31a49 0x41e3a68cbf125a))) (q (q (w 0x1a8407b811b01f1 0xbac0738e350dca 0x8dc45540e78fd2 0x1d5c162833b098a) (w 0x1a5434b89750e06 0x243a08dc2eb0d1e 0x17400082590146 0x46c06f80e5006a)) (q (w 0x122408140a385d6 0x28c2628309116e 0xbac57c88a9084e 0x1fa407389fb116a) (w 0xfcc20940e7911a 0x280c26585a3042e 0x1d5c51889a30676 0x1a5c46c88fd0e06)))) (q (q (q (w 0x40e18d868d0d2a 0x22a4081868b05e9 0x1da08dc9fb116a 0x1ff42b589790806) (w 0x195420386090d16 0xf1445a811b116e 0x1de003888d13f6 0x1ec5f9834b0795)) (q (w 0xdc67587fd00a2 0x35c533812902ee 0x11444fd83c5116a 0x39c03b885d111a) (w 0xfc412888b6806f 0x5dc533800880ef 0x132c6e6807681cf 0x16a4381875705c2))) (q (q (w 0x1a3c34a86971132 0x22a454389830dee 0xdc44689fb116a 0xd5437683ac806f) (w 0x176c02782b080ef 0x7b2027c0f11682 0x1c50440f1800e 0x5de00383728237)) (q (w 0xe720f6c007064d 0x1c5f14217800e 0x596003816484a3 0x1182162c0070a45) (w 0x1c67742f5800e 0xc9e00384b48613 0x32a1b9c0071f15 0x1c73540cb800e))))) (q (q (q (q (w 0x5ce0038172873b 0x3daa1d6c00709b5 0x1c10243c5800e 0x9e60038278840b) (w 0xa6a180c0070601 0x1c010429b800e 0xea600383a88043 0x75a03ec00700f9)) (q (w 0x1c02341d7800e 0xd1e0038346808f 0x70a020c0070081 0x1c1c941c3800e) (w 0x37600380dc8727 0x17a009c0070025 0x93c3e54007800e 0x1a3c1fd8c5b0b82))) (q (q (w 0x159409b81e71fba 0x3f2c1f180370cc6 0x31e202fc7e905d6 0x50434488a300e6) (w 0x217412c8145173a 0x240413b80f9049e 0xb6c02e80631c6a 0x1b9c351875f00a2)) (q (w 0xd4c399872f17e6 0x17c44c82eb14da 0x198c09b405f8fd2 0xdc7e5847900c7) (w 0x2fc41c8407380be 0x22647e5803706a6 0x1a3a02fc05f00e6 0x1ce1758a870b52)))) (q (q (q (w 0xe1a02fc05f0fd2 0x3f2c02f803708f2 0x13e0278124806f 0x1d341f988f718f1) (w 0x24b44c2825f0ebe 0x29b41a981510e5e 0xc3c0a7405f835e 0x41a07cc31b1462)) (q (w 0x24b407c80e500aa 0x1d5c3a68a910d2e 0x356207ccadf0996 0x2a443738c0d0d56) (w 0x35c027410784aa 0x5f410d81b4809f 0x103c1b686ba829f 0x1d5c20f8a690986))) (q (q (w 0x1a4c34b892d0dbe 0x2fcc072834d0d1e 0x60a03bc07700ce 0x268420f82650b92) (w 0x1a3c34683f1125a 0x2fcc07280770702 0x2c1420f407780ce 0x1a3c346892d1342)) (q (w 0x5f65f980e50702 0x1b7c20f83b314d1 0x2b4c3478693125a 0x5f60be818380ce) (w 0x392088c2eb0221 0x22920bec06702fa 0x273a0d7c8a70126 0x57c046850b0782)))))) (q (q (q (q (q (w 0x79e0ee824b0ad2 0x9de0e783570119 0x15a40af82e10359 0x1ccc13241ad83ca) (w 0x22941708dca85d7 0x1445380931fde 0x1d344c58a2286af 0x23442d486e50d1e)) (q (w 0xc3c6fe8e7c86db 0x3e608180f91812 0x40e45c88ad0636 0xdb41708dcb05da) (w 0x9d445242ed86ae 0x1442b82b713f6 0x1a2c34782fe86af 0x218405185a90fb2))) (q (q (w 0x9d46e582b705c2 0x28e21382ed02e2 0x79c1b980d7055d 0x14fc002885f056e) (w 0x109c17680a313f6 0x17142be8e0a8147 0x262c01d841f04ca 0x1b7437288fd0d2a)) (q (w 0x384c443888901c6 0x27ec3cd403b800a 0x214c15b827501c7 0x384c05188910076) (w 0x892051c1350077 0xbb40b880a30c06 0x16da051c03b084e 0x1a3c2c78c5b1b66)))) (q (q (q (w 0x11ec23985a90012 0x159401882e10236 0x1f7c29f865f1b96 0x38c70980670222) (w 0x3052018c03b0146 0x2cc4c2810f079a 0xc6c12a889306a6 0xee18d842701f2)) (q (w 0x28e44f805f1129 0xec42a805f06ad 0xadc30b80050146 0x1b1a01dc03104ea) (w 0x374460087331fa2 0xba417180b314da 0x22741b6825512da 0xec45388b110c2))) (q (q (w 0xc40028275056e 0x24c08181ae8077 0x27ec02f889a8127 0x894002809306ae) (w 0xee01884270076 0x26842368151020d 0x1cbc0598e011522 0x95418d87330e52)) (q (w 0x214c53684f306a6 0x221444888871112 0xd2413a844b056e 0x38c01d8031000a) (w 0x28c301403b8076 0xc430b8037000a 0x180a02fc0370076 0x109c02f809302e2))))) (q (q (q (q (w 0x57401b803b000a 0x17e01b803b0062 0x4443f08f0f0401 0xec01880671306) (w 0xc601b805f01c6 0x8442eb80491205 0xa6c25d8c1307b6 0x1a3c0728051080e)) (q (w 0x146e582e10b52 0xee6ce83bd0cb2 0x9ca024c9fb1149 0xe9c17083ef127e) (w 0x17b414d825503ca 0x19646ce82b70076 0x33c7b6403b877a 0x11fc055826d0016))) (q (q (w 0x92c2b685c10776 0x101c14d807d03c2 0x2a443738d068017 0x2a02fc733017a) (w 0x9d4169800b856e 0x13dc1de84bf0cb2 0x17c6e84093800a 0x22b45f28a6d0166)) (q (w 0x95406389fb1136 0x1241b2805f8bda 0xee002803b0126 0x1cc22f4093860e) (w 0x24c01d865900fa 0x17a01dc0370062 0x24c01d80490316 0xee01b8031000a)))) (q (q (q (w 0xadc42981ad0535 0x384c29f8d9d0cb2 0x2a024cd9d054e 0x1413a82d3008e) (w 0x214a005c3bd0cb2 0x1ccc3738a3706ca 0x1e6c5ae888514da 0x12427b83bd0016)) (q (w 0xf1c084400b800a 0xc007817508ee 0x4542cd858b0b4a 0x2ec45ca85d311da) (w 0x8640d483010542 0x129c5ae84190bee 0x1334225804d0322 0x1401d80490016))) (q (q (w 0xe01b80310cb2 0x2e15180870249 0x22d2007c5931bbd 0xb7c16d40319466) (w 0x6ec16f403780a2 0xc4fd80308077 0x11e0ca839c8063 0x142a024c9d50c71)) (q (w 0x57c2b481a71416 0x20a026c3e30422 0x15ec5eb405f8772 0x1f607f888080e7) (w 0x34c13480cd015d 0x124c1d5408384d2 0xc4fd807c810f 0x1ac1d140038062)))))))) (q (q (q (q (q (q (q (w 0xc4fd80ee8063 0xcec5c080de8007 0x122049c6fd0d1e 0x12624b857d06de) (w 0xd3c2c5820703d9 0x122c24786c88147 0x2ce1b982aa8157 0xe3a063c21d0005)) (q (w 0x1e5c34b80550072 0xa01cc7950e26 0x389445240cd988a 0x5c470588b0819f) (w 0x412069c5510a9a 0x1a5c072805500ba 0xaa400140e38dce 0x40e0e4800281f3))) (q (q (w 0x4160018097110d 0x73a04bc0970f81 0x34ac04b824f03b2 0x1b9c5488955028a) (w 0x95400185e90f2e 0x177c08282bd07d6 0x7443c40978006 0x1efa082c003110e)) (q (w 0x41e00187c1003a 0x1a5c07c868b05fd 0x25c428885f0f2e 0x7c204bc0030bd2) (w 0x3e600188a50416 0xd1a084c1431101 0x73c1d08009029a 0x2844e381790152)))) (q (q (q (w 0xb8454883eb04aa 0x1b9c4aa814511a2 0x43e00185e90f2e 0x1f340bc824f039d) (w 0x5140878c5b138e 0x954373869712aa 0x17a43cb8a9107d6 0x1a2c1b4410f8006)) (q (w 0x7c15e810e8223 0x1e5c37385df0212 0x7e04b80030bd2 0x3c7c0798c4114dd) (w 0x12fc00f885f10ae 0x17a43c6892d012e 0x34453401f8006 0x22440998882812f))) (q (q (w 0x2182079c003001a 0x9743f6410f801a 0x316c08181158f9e 0xc084800d1172) (w 0x3cc08781098d2e 0xc2f48797003e 0x5041258046803f 0x2ec0008295028a)) (q (w 0x31b4028805500ba 0x1e5c373869701ca 0xfac14580030bd2 0x100c56180808237) (w 0x39c09e82f908f6 0x93c1f580d7008e 0x316c10581070fbe 0x1144082801d111e))))) (q (q (q (q (w 0x17a43cb86970bbe 0x33a00ec003003e 0x7600f801d0236 0x1f8401686e90f85) (w 0xc2f4878d02aa 0x1e5c34b8c5b0cc6 0x198c09b80030bd2 0x17a43cb83a1068a)) (q (w 0xfac0ca80a90006 0x226c1a58f62805b 0x541b18d81071a 0xf404f8d3700a2) (w 0xfac25480d7075a 0x316c3e68405032a 0x1e5c34b802d028e 0xc2f487950e26))) (q (q (w 0x5600f801d01f2 0xfbc17080391835 0x16241bf85bf17aa 0x11e40b98215048a) (w 0xd1433188770fba 0x65400a88810056 0x1b9c00e80f907d6 0x7c00185e90f2e)) (q (w 0x5400680d2802b 0xc2f4878b11fa 0x7600688b8802b 0x31c42f8195085d) (w 0x17943c58427019e 0x38ec42f401f8006 0xc2f287971522 0x1e47e38046805b)))) (q (q (q (w 0x101412780db00ea 0x1f1c001403987d6 0xf401c87cc807b 0x7c447802d028e) (w 0x109c06783eb0032 0x2c5a00fc003002a 0x23a42e881e90096 0x217c0ca82bf0a56)) (q (w 0xfac45c8585018e 0x6400f8427019e 0x560018c45002a 0x5200fc00d1121) (w 0xf8c16a401593f6 0x7e417180e0805b 0x954236895511a2 0x26843738a910f26))) (q (q (w 0x1e5c3c588fd0192 0x265a01cc0030bc2 0x90c2798baf0c6a 0x62435386d31f62) (w 0xf600186c70d86 0x11e001821b1969 0xb8c12c80a50079 0x1b9c3c680e30002)) (q (w 0x37c01c8c5b0192 0x1543cb82d70d2e 0x23f40238ca300ba 0xc2f0878b1342) (w 0x12fc0794001802a 0xc0e388908073 0x27f408a8882807b 0xe401e8109021e)))))) (q (q (q (q (q (w 0x17843cb869718b6 0x40018103003a 0xf600688b08073 0x401e80990071) (w 0x17843cb869718b6 0x1aa47d840018006 0x1d0433a85cb09e6 0x37c65180c300ba)) (q (w 0x1e5c373869711d6 0x17843c588d51c86 0x600a80010006 0x2001c4a9009d) (w 0x8dc2d64001819a 0xa0c0518122802b 0x197463f853307f6 0x229414687e28073))) (q (q (w 0x37c01a8ca2808f 0xd62f487970d2e 0x327a025c00d1139 0x34111404f86e6) (w 0x1d600687ec80ab 0x382a03cc0d1015d 0x2241d040818a22 0x2661ba81de8113)) (q (w 0x1c4c3c588fd07a5 0x35a42f8409f8f2a 0x40cb4015802a 0x401482088147) (w 0x304411b8014814b 0x1c0c3ab8329029e 0x1a5c4d088fd0f52 0x39434686930d2a)))) (q (q (q (w 0xbf467d40158fd2 0xa41ae40a98002 0x23642d040c78002 0xcec11b8c04819b) (w 0x1c0c3ab839b1346 0x1a3434a869711fa 0xca043c5ff010e 0x402882db049e)) (q (w 0x34e0bd8a7e819f 0x152206dc3af06c1 0x7fc1b083af154a 0x1482070c5ff145e) (w 0xacc0e781d3040a 0x1702071c0010326 0x17cc126834b1076 0x28ba079c0010ad2))) (q (q (w 0x19b479540f98396 0x32424f4103850e 0x4162f2878b11fa 0xf8c0b185650381) (w 0x3fe411641078002 0x41c45c84cb098a 0x237c49981051162 0x1e543828697125a)) (q (w 0x13e42f287970f1a 0x124c0214105801a 0x24cc26281078996 0x1e343ca8697125a) (w 0x43c084c5e50f2e 0x2182082c10510b2 0x4560068f45133a 0x41608a8c450209))))) (q (q (q (q (w 0xc7c0c08c810b01 0xcec66081210592 0x1df418d80c91406 0x10e1e88042822b) (w 0x358208dc6d70485 0x1e5c34b80c9020e 0x1e2c47e878d125a 0x41e2f287951266)) (q (w 0x1314265848d01b5 0x30442ab40db9902 0x237c4f381c08243 0xfd422a4123925a) (w 0x132c7058c1f047e 0x1bac3a687ad1406 0x302424981230dfa 0xc6c17382f119fa))) (q (q (w 0x42ff8163163e 0x4ce1e48a76824b 0x4961f188a90249 0x4d6000812903ad) (w 0x4d409483310375 0xfbc244813b0f96 0x49445b84cb098a 0x163432841378002)) (q (w 0x159c5e780cb078a 0x48c0f281c10bfa 0x37f43bb81bf05c2 0x1a5c49688df1b82) (w 0x4dc3ab874d0e0a 0x22dc1f1816309f2 0x40a092c001024a 0xc1456d81fd0bb2)))) (q (q (q (w 0xf8c09288b50aca 0x1862081c00102c6 0x1e9c3d980db81b6 0x2c7c178832d0eae) (w 0x409941258bfe 0x30cc6e08fb88267 0x1a5c46f866b0492 0x1d5c3a68cbf0e0a)) (q (w 0xfc04588d2826f 0x47425e403f8252 0x84554843d05ba 0xcc401f806f015e) (w 0x1f2c17a81350252 0x13141f784890276 0x49445b81370996 0x40c5b788a909f2))) (q (q (w 0x86000810510ba 0x236447e87030229 0x484691868d0d2a 0xfe26285a3046e) (w 0x19bc5f4820f1a49 0x303433582491982 0x1a5c47e89d71406 0x1d3c65f87051522)) (q (w 0xc6c01f87570e96 0x22d443f8007116e 0x40c454802101de 0x86000810510ba) (w 0x1dd434788df1b05 0x131411b8d230242 0x388201fc5a30bfe 0x307c3638c0104de))))))) (q (q (q (q (q (q (w 0x1ec417782e51406 0xa5c19587030de2 0x21fa037c8a910da 0x407788b5000e) (w 0x2f454382a48117 0x37c072831903ea 0x1bf4347833b0a4a 0x22c17987b5058e)) (q (w 0x843f4806f116e 0x232010c10510ba 0x15a44de406f8b5e 0x417d81d081bf) (w 0x2dc01383de8207 0xd1c020808d015e 0x40b183e10206 0x2360a582888083))) (q (q (w 0x2b3c456832b05c2 0x58c01480c71b4a 0x2fca081c0010a7e 0x2c0405e80c11e12) (w 0x22944568181061e 0x2f618d8c0900ce 0x2f46e582e119bd 0x2f603380050636)) (q (w 0x22e42b2827b1939 0x37da082c0010a7e 0xa6c2f981158696 0x19c05e8acf020a) (w 0x40c077807d0a7e 0x45428540bd8002 0x159413d80290207 0x14fc05e885f1b4a)))) (q (q (q (w 0x32205ec0010042 0x36d40928c2d11fe 0x2c7c1708132820b 0x4407241158bfe) (w 0xaec3e78697049e 0x1043f682f30b32 0xddc052844d022a 0x14fc25f81630052)) (q (w 0x27b46e240118002 0x8dc1f88b3b01ca 0x22c409b84cb098a 0x19c27c81051fb6) (w 0xa6c5f085f2820b 0x4142158659089a 0x1425f801100ce 0x8405e80010a7e))) (q (q (w 0x9dc12787ba8023 0x1044f88ba307ee 0x11342ff813305c2 0xa41bb85f910c2) (w 0x14fc30b800502c6 0x10600084bf0042 0x84002807710ad 0x37bc3dd407790b2)) (q (w 0xa6c2f980f30696 0x21842158659089a 0x44020806700ee 0x8425f853f017a) (w 0x8dc09040118002 0x1c0c34089330043 0x23c34740418dfe 0x23203bc0e515ea))))) (q (q (q (q (w 0x58c01483cf0002 0x3bc03e408d8002 0x2f600082ca811f 0xb72079c0010509) (w 0x417b41058002 0x4860008286823b 0x982092c0010511 0x413141338002)) (q (w 0x4de00082fc826b 0x5a209dc00102b1 0x40b6413d8002 0x50e00083028283) (w 0xb620a3c0010665 0x41a8414b8002 0x53e0008176829b 0x9aa0a8c0010711))) (q (q (w 0x41c541558002 0x576000821682b3 0xf820afc001076d 0x40b241698002) (w 0x5b600082c482cb 0x10ca0b9c00108c9 0x40e641758002 0x5ee000843482ef)) (q (w 0x10f20c4c0010875 0x4248418b8002 0x69e0008326832f 0x1342065c0010195) (w 0x428041a98002 0x6be0008682835b 0x29a0cdc0010335 0x419240a78002)))) (q (q (q (w 0x6fe00085708377 0x2d20e3c00104ad 0x415a40b58002 0x2de00080b68393) (w 0x17ca0e5c0010751 0x413d41cd8002 0xa60008028839f 0x5820b1c00102c5)) (q (w 0x415941618002 0x56e000815a83a3 0x5ba0a4c0010291 0x40e2416f8002) (w 0x3a600080e8838b 0x6aa0e9c00107c9 0x413841ab8002 0x70e00081c283af))) (q (q (w 0x7f20d0c0010341 0x406c41d98002 0x37600080dc81b3 0x5a0b3c00102cd) (w 0x400340178002 0x676000819c800f 0x1c209cc0010271 0x402d40718002)) (q (w 0x6000803280b7 0x332019c665018d 0x96c04d40cd8302 0xe6c1ea81f70b9a) (w 0x6043de831b138e 0x1e5c54887050bfe 0x1e2c47e878d11be 0x5745e1409b8bc6)))))) (q (q (q (q (q (w 0x31042bd85890c76 0x3c20b7c56502de 0x77e0e381bb0b12 0x370c17382f10641) (w 0x11aa0f0cb83171a 0x1c408680af0162 0xdec078814f026a 0x71c27a8b97109e)) (q (w 0xcdc0dd40718a66 0x370c3c6857b11be 0x702058c31b0bca 0x1e34496816307c6) (w 0x271a086c5650bca 0x4340c081359512 0x1e3449687971522 0x4400688910bca))) (q (q (w 0x58c1f180f8821b 0x24b444484f90136 0x223c2f2878d11be 0x440068891021a) (w 0x6ee5448292821b 0x28c31783bf0011 0x302c0ef81370c1a 0x223c43a856508c6)) (q (w 0x2c427a801101de 0x34448810d110e 0x73c08140098022 0x14fc2b2865f018e) (w 0x2341708b1e8163 0x223c01483771122 0x6ea046c0110162 0x51409140c78e52)))) (q (q (q (w 0x1bac37787a919ea 0x1c040fb82288207 0x1ae43d488df1d76 0x43402b8cf4821b) (w 0x12241b184490bae 0x96c05d8ae9019a 0x271c14c80c70b9a 0x13e427d857f0206)) (q (w 0x14443808d0302 0x2c444785ff0636 0x44004888d0a7e 0x2c65f081cc80af) (w 0x224432c80670536 0x223429f808d00ae 0x4408b80110012 0x24b42be82648013))) (q (q (w 0xb0c2894057830e 0x2ec2e1860518d6 0x15c62c863b0c7e 0x30344d0878d125a) (w 0x1e5c254831b1522 0x109c3c588fd0192 0x68202bc0090bca 0xd8c22485d715f6)) (q (w 0x8ac05d85cb0a2e 0x12a402b8299138e 0x24b43cb8a910636 0x17943c589a10f1a) (w 0xfec0e540578012 0x198c031802d0742 0x72016c3e302c6 0x384c01688b500ae))))) (q (q (q (q (w 0x28c7a7401d8012 0xdfc1b580f10ace 0x229427a81c708c6 0x240168163003a) (w 0x24b446f80f8803b 0x18e2f2878d00af 0xfe43ce828f1c55 0x27942ad8727126a)) (q (w 0xd3478481d90cee 0xe341c7834b06aa 0x61c288850f019e 0x236454801102f2) (w 0x1b2c18687090785 0x992063c1f70c32 0x96c06387a308b6 0x23414c89c70182))) (q (q (w 0xc441cd8bd70afa 0x22a42ff801109f2 0x1bac606870d0d1e 0x384c213806300ae) (w 0x58c1f1801d0012 0x7402b87ad0636 0x1bf2046c16307c6 0xf8c00e808d00ae)) (q (w 0x374c3f4408d82c6 0x60188000819f 0x35f42e3835503c5 0x83461982f10246) (w 0xf41f18163181a 0x1e3446f87971522 0x93c00040318bca 0x5e41488e2b0f9e)))) (q (q (q (w 0x4115841e8003 0x1a5c54881690062 0x26843c6892d0f2e 0x3425485e50f16) (w 0x413e80748003 0x132000c3e302c6 0x92c02f83b9004e 0x58c14d81c31bba)) (q (w 0x22dc32e84a707c6 0x384c286808d0002 0x402000c01d0012 0xdac07885670146) (w 0x13d40e3846306fe 0x25a013c1631146 0x40138063002e 0x384c0b183e3003a))) (q (q (w 0x24b409a40018012 0x17a43cb878d1522 0xd9c13240178302 0x2c0449680cd0182) (w 0x2a1c033868f0d1a 0x384c0c080171152 0x2dc05740178636 0x2e5c038837b003b)) (q (w 0x5146fc80f2804f 0x5e44e381b304a6 0x19c0b4812b004e 0x65c02384f50a66) (w 0x1b04548863301ea 0x11a013c5e50f2e 0x11c472c403180b2 0x5bc02c87eb004e))))))))) (q (q (q (q (q (q (q (q (w 0x23f4064803108c6 0x109c00885e50f16 0x384c5b780170636 0x198c05481de804f) (w 0x9c45188b50aca 0x22da00bce13002e 0x384c00b8c450116 0x78411d80d2802f)) (q (w 0x370c360854d0136 0xc6c27c85e50f2e 0x9e0048001002e 0x8f4060832d05d5) (w 0x19c18d8ccf1602 0x604018c4fb0afa 0x9c45480478bfe 0x247098001002e))) (q (q (w 0x1ecc0398f18809b 0x5040d4832d015e 0x2c7c08a82e105e2 0x228c29984f50636) (w 0x9c45480cf009a 0x400b8e1316de 0x311400040178012 0x60c1c080cc804f)) (q (w 0x1a341aa815300b6 0x1340e388a2809b 0xa6c0f78bf3150e 0x22a445b865d00ce) (w 0x384c0008017004e 0xaa000c00909f2 0xf8c03140178032 0x5c2088c4502c6)))) (q (q (q (w 0x4004800d098e 0x5e00b8410804f 0xae0198b6310fd 0x1360048001004e) (w 0x3c4a18587178d 0x1f2c24484050802 0x1a1c0dc83631146 0x33c0bf80c50862)) (q (w 0xc6c454887f089e 0x17fc43d8030801f 0x21e2018c4310302 0x3c00280311566) (w 0x40138017009a 0xe4451400f8012 0x5e43f88b70862 0x12bc6ee80b104a1))) (q (q (w 0x14fc441803180ce 0xac00b8ab30cca 0x240008027001e 0x2661980c68003) (w 0x4ba007c44b0149 0x15c42f401780d6 0x1e340b183e3005a 0x214c709885d0bca)) (q (w 0x382013c0010022 0x1c4c3c688df072a 0x9a015c5e50f2a 0x214c709885d188a) (w 0x360a013c0010022 0xa74721402d8eee 0x138a01cc6770aa6 0xe41cb802d144a))))) (q (q (q (q (w 0xdc455e8355069a 0x19c20585ff0092 0x1442b88590073 0x91c42f885d0066) (w 0x13e40138ef110a2 0x9e008800110a6 0x217429f80310065 0x9c430800d0cba)) (q (w 0x6008800110a6 0x3bb2008c44d0149 0x1e6c45a40278052 0x10440478a328063) (w 0x7e00f888c8093 0x13643f800d1105 0xf8c0ae818d0725 0x7440b18133116a))) (q (q (w 0x225a02cc001038a 0x31b43cb80bb0e0a 0x71417081330bca 0x52a02dc00103a2) (w 0x79c07882d101ae 0x5641c98659031a 0x4cc02d8059079e 0x7140e88163014e)) (q (w 0x16c02440598002 0x35c133405980b2 0x185c3198667074e 0x58c1f18393031a) (w 0x409981c503a2 0xf441d884571676 0x132c26280f707de 0xb1c15d874d0d46)))) (q (q (q (w 0xb8444687e90f6a 0x109c0b8805b00b2 0xe4c0c6814f0516 0x4cc0e8816307c6) (w 0x76202fc001038a 0x2e4017802300de 0x3c4168814b01a2 0x17c0ac8d9d03ce)) (q (w 0xf8c1c9818d029e 0x7140b180a70266 0x8e00081d101d2 0x73407882d1073d) (w 0x1e8c22d84250696 0xe4c0c682e1178a 0x4cc0e8816307c6 0x1b202fc001038a))) (q (q (w 0xc041d381ab080a 0xf8c02f88b70cba 0x3a406c8023001e 0x16c02c800103a2) (w 0xbc2ad81d8801f 0x262c3d280830c42 0x22344dd88fb116e 0x3a40e282e110fe)) (q (w 0x3c008800103a2 0x2ba008c05900b6 0x3a4099818b016a 0x2e12011c00103a2) (w 0x22dc32e8df90ba2 0x38c01184d3129a 0x58c43f840b07c6 0x40e880e9038a)))))) (q (q (q (q (q (w 0x16c007801100b2 0x3114007c0110066 0x8e096800a8023 0x1a34394874b03a9) (w 0x1846498ad6805f 0x1ec6a683088067 0x4a40ce840308f6 0x406b856501ce)) (q (w 0x56033801480b3 0x8e412080590f95 0xe640074059801e 0x5e468e8a7e80b7) (w 0x16402d8313193e 0x3c0998451002a 0x228c145842702e2 0x22d44468001014e))) (q (q (w 0x1c45b40158022 0x1e00a8011116a 0x63a001c3730005 0x2e3c1d085d307f6) (w 0x562b286631cba 0xa02ccf2b17bd 0x543e58143025a 0x3c05382390482)) (q (w 0x162001c00101ae 0x50c0cd816d0142 0x5e40a2804f03ba 0x1ea40018a7f1eb2) (w 0x15940548a870d26 0x4cc00888b50cc6 0xe00780070002 0x1312003c33503c1)))) (q (q (q (w 0x37a00ac4cb0086 0x9043e583ad027a 0x4400780010472 0x132c4648ae08087) (w 0x1c0c49688df1266 0x10c19f819f0dfa 0x122417082f105ce 0x283460489c90fd2)) (q (w 0x228c00185ff147e 0x444468001014e 0x27c41f98d22809f 0x5c419a8cc111c2) (w 0x3c2ff828b084e 0x2234001804f062e 0x36a02cc0010022 0x1afc46f88fd1266))) (q (q (w 0x16e2ff86b90d6e 0x6c40da801b0275 0x13e436386a700b6 0x2444764401b801e) (w 0x5e402c801b05e2 0xc4c18e8317193e 0x5c4099888d009e 0xc2ff828b084e)) (q (w 0x10a00dc0110002 0xb8417987e90952 0x4400d80031392 0xc343a483c28087) (w 0x3b246198619059e 0x23f446f88c51392 0x1bec37e857f0afa 0x13e4021833f033e))))) (q (q (q (q (w 0x17fc145842702e2 0x405388a30006 0x10e008801b097e 0x3c00080a70045) (w 0xce12080328047 0xaac0bc80230f96 0xc4c06b84a9193e 0x4099801b0086)) (q (w 0xcea00dc011001e 0x3c1798d1b0e06 0x2a5425d800a8047 0x1f2c094817b065e) (w 0x3c05381330482 0x4400d88b70002 0x1a0449980148087 0x1bf437f8703125a))) (q (q (w 0x8c3f48043067e 0x4145842702e2 0x560018011111a 0x8f4191879f1865) (w 0xa2c21381710476 0x5400780030036 0x3ec09c40238002 0x4cc0d280cb008a)) (q (w 0x10e0078001014e 0x49c0a080fd0241 0x66411880af01f6 0x9409881690086) (w 0x40998a9501ae 0x2b43f440258976 0x12ec012800b0252 0xc4c011817b152a)))) (q (q (q (w 0x3c0538133002a 0x6c45b80030002 0x15ec0be40038022 0x9043e584050b7a) (w 0xa2c21381710472 0xc18085690cba 0x44451801b116e 0x2e0078001014e)) (q (w 0xac200ac00f0732 0x29fc0b5817916b6 0xc4c3d482210c9a 0x2c54380150d26) (w 0xc253865d0602 0x22dc000800f0266 0xdca001c0110036 0x6940008bd10312))) (q (q (w 0x52c0a681bf02be 0x3c05380d70017 0xe00080030392 0x5620880550091) (w 0x40e48d9d1105 0xc008887e8037 0x3c053800a8023 0x24a005c0010392)) (q (w 0x5040aa805705c2 0x6c29f800b03d6 0x4cc00881c900fa 0x1fa2000c0030002) (w 0x40440074003929a 0x3b416f40018002 0x3540428069023e 0x1b4428e400b8252))))))) (q (q (q (q (q (q (w 0x31b436386731802 0x307c06481f305ca 0x1a5c47e8a030676 0x1e5c3c587051522) (w 0x584079400f8636 0x41c53688848023 0x42f2878d125a 0x1d342e28c208037)) (q (w 0x1f2a011ca0d098a 0x30a461a40258076 0x32141cb895b1bfa 0xcfc0f985ff0226) (w 0xee18d80410676 0x1a2c01b8def0049 0x124c0b4803b116a 0xc6c60488a90046))) (q (q (w 0x444c835310ba 0x32fc6974025911a 0xb946b4895b0cea 0x305410f8dfe806f) (w 0xd646e840438636 0xb9401b895b0182 0x1a04160403785de 0x1bf437f8703125a)) (q (w 0x19cc01b8156808b 0xbbc022833f183e 0x23f4606804305ca 0x3054249802f11b2) (w 0x5cc60480250fd2 0x22a444c888d0636 0x6e000801b10ba 0xaac057810506e5)))) (q (q (q (w 0x74409980d702d2 0x5c4084402581b2 0x522017c01b0516 0x6544438bbf0706) (w 0x39405d81bf02f2 0x1a5c44281d118da 0x1e34466892d0f2e 0x42f2878b1342)) (q (w 0xbe00d802f188a 0x46a01bc133086d 0xcf41cd8d230122 0x27c437e87ad0762) (w 0x17fc17987b5058e 0x7bc0e988a3116a 0xaac0df8373032a 0x1fa401b8c1501ae))) (q (q (w 0x22340b981d1004a 0xa2c0998171005e 0x21d200dc0010036 0x6e00d887f020e) (w 0xd7a00ec0b50039 0xbe00580af02c2 0x444d831b19f9 0x35c426240238046)) (q (w 0x8e18d80228087 0x1e2024c02510a9 0x740a8814d02c2 0x10a027c02901b2) (w 0x6c0278023156a 0x17346ac40238002 0x23f475d8c0d0736 0x32fc1cb81f31522))))) (q (q (q (q (w 0xcec3ab874d0e96 0xfc6fe8a03190a 0xc6c02085ff010e 0x444a889b1126) (w 0x1a3c3a68020807f 0x861a988ad17ee 0x2fdc3d680c90075 0x1401f83530042)) (q (w 0x6c011848d0926 0x322c01787ba807f 0x2ad40b48bf70e1a 0x13c0118489007e) (w 0x400d83bd0052 0x1f443d83788047 0xbe000801b10ee 0x56c0f583730295))) (q (q (w 0x333201fc14702aa 0x4cc01f814f031a 0xa4011802f10a2 0xc3c01040238036) (w 0x1444d88a50636 0xec3f040218002 0x12342498a3f0fca 0x42ff831b19fa)) (q (w 0x8600d80230042 0x1d7c3a68c1106f9 0x24b41f989a10dbe 0x10944c287290e5e) (w 0x145f2889b114a 0x3e1c732402f8002 0x17740a581bf05a2 0x102406b803f1682)))) (q (q (q (w 0x4cc74f894d0912 0x13dc31988550fc2 0x42ff8029000a 0x1314599874c8077) (w 0x1d7467081ae807f 0xb3c5e287a308b6 0x123469283970d4e 0x1eb41cd40418926)) (q (w 0xd4c2798bf70082 0x10e53e8bc48083 0xfc089804117ba 0xbc0b880050076) (w 0x86011801b0042 0x1f443b84670085 0x400d80230042 0x280c62d823e8043))) (q (q (w 0x2fdc37e868f0f5a 0x17fc58f82e705e2 0x13c429802386a6 0x6c44288751112) (w 0xbcc021402f8002 0x4442802f0fbe 0x9d400d80210f36 0x5cc00dc01b0052)) (q (w 0x334c44240218002 0x400d8021005f 0x7440c68e968037 0x7440c98f368043) (w 0xfe4dd801a8077 0x4fa020c3dd1d55 0xc6c62c8e7518aa 0x1e5c5488885018a)))))) (q (q (q (q (q (w 0xfc2f2878b11fa 0xa62021c0010036 0x236447e8e750102 0x15618d801b018a) (w 0xc4c0bc891d1189 0x4cc05d814b055a 0x15e47e89a10392 0x10e00d804301dd)) (q (w 0x102c4448b251d9d 0x401f88850036 0x102c71c8e2080b3 0x6c06280ef0bfe) (w 0xe6c0c2894a80b7 0x7dc02d825b00b2 0xc6c37d879d0e52 0x221c27980550372))) (q (q (w 0x314021888d000a 0xfc07785ff110a 0x6a021c0010036 0x743ef40559aee) (w 0x5440a380e3129a 0x22340e483bd03ae 0x102c021885300aa 0x16601f801b01de)) (q (w 0x214c27980570379 0x221c00d80ef0086 0x221402a888d000a 0x1b2a021c001007e) (w 0x386463180530232 0x1bec3468729190a 0x222402c83d70086 0x6c07785ff110a)))) (q (q (q (w 0x1f8200dc001007e 0x425f8f0f0222 0x3c1d28e0e807f 0x303401f80351946) (w 0x17a43cb87051522 0x6c18d8895001f 0x1f0a01ac00110ee 0x36dc5bc812d0066)) (q (w 0x9c3b9844b0302 0x21dc33180351132 0x2262019c0010036 0xcc4498005001e) (w 0x21dc44a801b0636 0x2ec059400f8002 0x4cc0ba81d318da 0x444d800f10aa))) (q (q (w 0x7247494033988a 0x215401980359132 0x226c00d8877001e 0x444d80190002) (w 0xe6c1ec8008801f 0x12fc18d83111c16 0x1e5c38285ff112a 0x1e2c47e878d11be)) (q (w 0x4007801b0bca 0x2a4476589968013 0xce2f2831b0f2e 0x240198c3313c1) (w 0x1c143c688df03ee 0xc441ec831b0f2e 0x17943c588fd1c16 0xa2004c00f0bfe))))) (q (q (q (q (w 0x147498893008e 0x225400d80091132 0x260008877001e 0x2543f0804910ed) (w 0xce000800f0012 0x1b3404f802b0059 0xe6c019828100ce 0x1c1446f88fd190a)) (q (w 0x17943cb878d0f16 0x400785ff112a 0x4ec0038f588057 0x386430e86c70d4e) (w 0x32140198c630502 0x1c1401585ff112a 0x237c3cb86c10d2e 0x400785e50f1a))) (q (q (w 0x21dc0048855006a 0x35dc003c0010036 0xa41de85fa8013 0xb65b180068057) (w 0x21540ac80390779 0x6c3328895005a 0x2444c80051126 0x1e000800f000e)) (q (w 0x2600b800b015d 0x16d40d381951b29 0x5dc057841701a2 0x4cc0e880d903a6) (w 0xd4c0a4400b8002 0x233449687970d2e 0x1c007c5e30f1a 0x22404e4017988a)))) (q (q (q (w 0x1014127812d10b6 0x12a4013805105b6 0x12fc018835317e6 0x6c00b800719a6) (w 0x9c07f887e804f 0x5c00d84bf0062 0xd4c16d8bf2804f 0x5a42548008805b)) (q (w 0x5c067801b005a 0x3a2a004c027000e 0xd4c2ff83d7065a 0x1c01380091152) (w 0x334c0154009802e 0x6c004844b0cca 0x334c0124009800e 0x310c0e8402d90ba))) (q (q (w 0x27245e280370f4e 0x217401687e905e6 0x2ed44f786fc805b 0x4b45ec87d90f76) (w 0xac0ed81ad0256 0x12a4016844b0cca 0x185c00b801b0012 0x2600380270bfe)) (q (w 0x19940ac8d510779 0x21ec011402b8002 0x6c0158851000e 0x21fc013800719a6) (w 0x2172004c009002e 0x8e00081d10346 0x39d414c8fa117ad 0x2f5a013c8d911fa)))))))) (q (q (q (q (q (q (w 0x23f473a82990a22 0x8bc121402b91b2 0x36ec36d83390dae 0x1e743948ba1164a) (w 0x1c1a1802b0df6 0x102c2ff831b018a 0x240dc8495092e 0x9c3948b448057)) (q (w 0x22a401588a307d6 0x9e003831b018a 0x242138023116a 0x5c0e8885d0036) (w 0x12fc51980308047 0x9c015c4270036 0x3eea013c009002e 0x74092811d02c2))) (q (q (w 0x447dd402d8076 0xb400e814f0042 0x72008c1330076 0x4140928fbb076a) (w 0x441b9815b017a 0xc013885d0266 0x5c011802b0816 0x4662280038012)) (q (w 0x1a5c39c810b0d8d 0x332c3d987af05ce 0x3bc2ff8041118a 0xd6c57f8c62802f) (w 0x102c06180bf0cea 0xf5c20588a11622 0x1c00480ef0bfe 0x15e40db8c50803b)))) (q (q (q (w 0x5c24b849500ce 0x17fc1eb801d14c6 0x4445480ef0816 0x1c00d84bf0006) (w 0xa42fa40038012 0x6c0018665077a 0x447d680068023 0x2cc442b40218012)) (q (w 0xc00280090042 0x1c2a010c0010022 0x13cc0de8e4d00ae 0x1c1a9800901de) (w 0x1a4c0db8b0c8047 0x3945318497092a 0x8c166801d002e 0x12fc1eb80670af2))) (q (q (w 0x102c00885df000e 0xc00d80ef0bfe 0x562001c0090042 0x12a003c665077a) (w 0x444c80030002 0x21fa007c00f0013 0x3c45a88b702ca 0x3c45a80190006)) (q (w 0x30f46ad85568023 0x26843898d6b06a6 0x1e5434b892d119a 0x178c3cb878d0f16) (w 0x24279810f007a 0xcea008c0030022 0x1a9200bc2e7062a 0x1746e881af0406))))) (q (q (q (q (w 0x21741a98cd11952 0x2600484f30022 0x57419d818d176d 0x744099800b05c2) (w 0x25401280748017 0x220c382800b1172 0x342f28d770f2e 0x132005c0030012)) (q (w 0x2445b81d102f6 0x23ea006c0030016 0x2264279800d0466 0x4004828b0016) (w 0xd0418c8ab08013 0x2e179833b002e 0x111c22182270131 0x324410980dd0ade))) (q (q (w 0x32c1a3816700fe 0x8d41858161029e 0x9fc22884bb04f2 0x21fc00488a30b0a) (w 0x36001800f116e 0xb1c1a081f50015 0x1fa417980450b32 0x7c15c88b5001a)) (q (w 0x2264454827f0b0a 0x22dc00488a310ba 0x4001800f10fe 0x29c423e83968017) (w 0x36fc703848f0226 0x109c00a840b018a 0x22a444c885d0016 0x2e0018001001e)))) (q (q (q (w 0x22dc00480131145 0xc007800b111a 0x22dc07588a28017 0x2c09981d1001e) (w 0x1da004c0030012 0x160c28c8513070a 0x37f426589c50efe 0x1bf4347874d0ece)) (q (w 0x13cc4b6825f17ee 0x218445888a7113a 0x40018009000a 0x2e004802906ee) (w 0x401483771139 0xa7c441400d8006 0x1445388911d26 0x3401483770006))) (q (q (w 0x341bb8860801b 0x2400580030052 0x262c3d28c2e8017 0x13c3f682f314da) (w 0x1d9c26280ab1106 0x44c5fb825f0e9a 0x2c01482751172 0x14453896d1162)) (q (w 0x4001889d0012 0x3e0148376801b 0x22006c009001a 0x34448800b000e) (w 0x1e004800f0006 0x224c43b8f831219 0x5ca004c0010266 0x3354003400b884e)))))) (q (q (w 0x2c003400d8002 0x2ec260400b8002 0x112c7c784470812 0xd8c254800700ce) (w 0x6b4430818103f6 0x2244225866512da 0x14453889d0016 0x3400080070006)) (w 0x17 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,229),(1,127),(2,2040039),(3,40),(4,9408875423166260240484),(5,2080983),(6,248),(23,125359358738473),(50,34087612235793),(185,125350835830825),(200,1148554809278431447),(228,16711622839),(237,1121520017173307552),(524,77380661330763833635692734),(1412,136904834859108),(1454,1148554809748234455),(1457,712759),(1641,827433),(1704,125358687567913),(1722,1148554809278390456),(1763,56631627538473),(1822,9445881507353825247377)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2753262 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x1c2138173005d 0x38f43e1400f8002 0x2154584818100ca 0x4600380010cb6) (w 0x2d740088cd3000d 0x76c26e8d750392 0x1420c83130322 0x3c225865b094e)) (q (w 0x21da005c00d0016 0x334c000800b16c6 0x2c6a8400f800e 0x22008c001000e) (w 0x1442a889d0392 0x4007800d0016 0x1c0088dc70006 0xc66988928007))) (w 0x4003800d000a 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h10 h12 h16 h28 h32 h33 h36 h42 h44 h46 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3998,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u21 Z1086 21),Z2052,(R u57 Z3111 57)⟩,⟨⟨Z293,Z4131,Z293,Z293⟩,(R Z1336 u122 122),(R Z2378 u106 106),Z3337⟩,⟨Z702,Z1543,(R (R Z2567 u52 52) u58 58),Z3617⟩,⟨Z945,(R u36 Z1819 36),(R Z2829 u56 56),Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4017,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1142 21),(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z406,Z4149,Z406,Z406⟩,Z1373,Z2411,Z3456⟩,⟨(R u79 Z773 79),Z1571,Z2632,Z3670⟩,⟨Z983,(R u101 Z1894 101),(R u120 Z2889 120),Z3875⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1199 32),(R Z2217 u123 123),(R Z3237 u59 59)⟩,⟨(R u12 Z520 12),(R (R Z1446 u76 76) u96 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3515⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u120 Z2686 120),Z3752⟩,⟨Z1021,(R u101 Z1937 101),(R u120 Z2911 120),Z3909⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4064,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u121 Z1265 121),(R u101 Z2310 101),Z3302⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1500,Z2479,Z3566⟩,⟨Z923,(R (R Z1762 u100 100) u106 106),(R Z2776 u56 56),Z3782⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1107 85),Z2064,(R u121 Z3132 121)⟩,⟨⟨(R u79 Z335 79),Z4135,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1340 u122 122),Z2382,Z3375⟩,⟨Z718,(R Z1547 u96 96),(R Z2592 u122 122),Z3645⟩,⟨Z957,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 Z2839 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4025,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),Z2181,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z437 65),Z4156,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1389 u123 123),(R u79 Z2415 79),Z3495⟩,⟨(R u79 Z805 79),(R u79 Z1595 79),(R Z2641 u123 123),Z3707⟩,⟨Z989,(R u101 (R Z1904 u69 69) 101),(R u120 Z2894 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1220,(R Z2222 u123 123),(R Z3258 u123 123)⟩,⟨Z532,(R u21 Z1456 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3522⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),Z2700,Z3757⟩,⟨Z1029,(R u101 Z1941 101),(R u57 Z2926 57),Z3913⟩⟩,⟨⟨⟨Z173,Z4090,Z173,Z173⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3317⟩,⟨(R u79 Z645 79),(R u32 Z1511 32),Z2484,Z3572⟩,⟨Z927,(R u36 Z1773 36),(R u120 Z2792 120),Z3787⟩,⟨(R u85 Z1069 85),(R u101 Z1998 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1112 85),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨⟨Z369,Z4140,Z369,Z369⟩,Z1358,Z2388,Z3434⟩,⟨Z722,(R Z1552 u96 96),Z2613,Z3656⟩,⟨Z969,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2849,Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4029,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1167 85),(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4160,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1393 u123 123),Z2420,Z3501⟩,⟨(R (R Z829 u76 76) u96 96),(R u79 Z1599 79),(R Z2646 u123 123),Z3713⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1909 37),(R u120 Z2902 120),Z3885⟩⟩,⟨⟨⟨Z141,Z4055,Z141,Z141⟩,(R Z1229 u96 96),(R (R (R Z2275 u76 76) u100 100) u106 106),(R Z3263 u123 123)⟩,⟨Z554,(R u85 Z1475 85),Z2468,Z3545⟩,⟨Z901,(R u36 Z1725 36),(R u37 (R u21 Z2720 21) 37),Z3761⟩,⟨Z1038,(R u37 Z1960 37),(R u121 Z2939 121),Z3941⟩⟩,⟨⟨⟨Z247,Z4100,Z247,Z247⟩,(R (R Z1310 u28 28) u58 58),Z2359,Z3322⟩,⟨(R u79 Z657 79),(R u32 Z1515 32),Z2488,Z3578⟩,⟨Z931,Z1785,Z2796,Z3810⟩,⟨(R u21 Z1077 21),(R u36 Z2016 36),Z3098,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4013,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1131 21),(R u121 Z2109 121),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z402,Z4145,Z402,Z402⟩,(R (R Z1366 u28 28) u59 59),(R Z2404 u15 15),Z3445⟩,⟨(R u79 Z756 79),(R u32 Z1558 32),(R (R Z2619 u52 52) u59 59),Z3663⟩,⟨Z979,(R u101 Z1889 101),Z2858,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1182,Z2201,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4167,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1435,(R u79 Z2426 79),Z3509⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u120 Z2678 120),Z3719⟩,⟨Z1016,(R u101 Z1932 101),(R u120 Z2907 120),Z3901⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4059,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1245 57),(R u37 Z2294 37),(R u120 Z3295 120)⟩,⟨Z558,(R u85 Z1488 85),Z2474,Z3551⟩,⟨Z908,(R u42 Z1729 42),(R u101 (R u85 Z2746 85) 101),Z3775⟩,⟨(R u21 Z1050 21),(R u37 Z1972 37),(R u121 Z2943 121),Z3945⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,Z1316,Z2371,Z3328⟩,⟨(R (R (R Z697 u10 10) u16 16) u46 46),Z1525,Z2541,Z3613⟩,⟨Z936,Z1810,Z2804,Z3820⟩,⟨(R u21 Z1081 21),(R Z2035 u56 56),(R (R Z3102 u122 122) u123 123),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3999,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u120 Z2053 120),(R u57 Z3112 57)⟩,⟨⟨(R Z298 u69 69),Z4132,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1337 u122 122),Z2379,Z3339⟩,⟨Z703,Z1544,(R Z2588 u122 122),Z3618⟩,⟨Z946,(R u36 Z1822 36),(R Z2830 u56 56),Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1143 21),(R (R (R u42 (R Z2142 u10 10) 42) u46 46) u58 58),Z3194⟩,⟨⟨(R u1 Z417 1),Z4151,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1375,(R u79 Z2412 79),Z3458⟩,⟨(R u79 Z774 79),(R Z1579 u15 15),Z2633,Z3672⟩,⟨Z984,(R u101 Z1895 101),(R u120 Z2891 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4043,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1205 u56 56),(R Z2219 u123 123),Z3239⟩,⟨(R u12 Z521 12),Z1447,(R (R (R Z2457 u16 16) u44 44) u46 46),Z3517⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2688,Z3754⟩,⟨Z1022,(R u101 Z1938 101),(R u57 Z2923 57),Z3910⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4084,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R u121 Z1268 121),(R u101 Z2311 101),(R u120 Z3304 120)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u32 Z1501 32),Z2481,Z3568⟩,⟨Z924,Z1765,(R Z2777 u56 56),Z3783⟩,⟨(R u85 Z1064 85),(R u101 Z1995 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),(R u57 (R u42 Z2067 42) 57),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z343 79),Z4136,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1341,Z2383,Z3427⟩,⟨Z719,(R Z1548 u96 96),(R Z2593 u122 122),Z3652⟩,⟨Z959,(R (R u36 Z1840 36) u44 44),(R u120 Z2840 120),Z3858⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),Z2188,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z441 65),Z4157,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1390 u123 123),Z2416,Z3496⟩,⟨(R u79 Z807 79),(R u79 Z1596 79),(R Z2642 u123 123),Z3708⟩,⟨Z992,Z1905,(R u120 Z2897 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1221 120),Z2255,(R Z3259 u123 123)⟩,⟨(R Z538 u15 15),(R u21 Z1458 21),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3524⟩,⟨Z897,Z1712,(R u37 (R u21 Z2710 21) 37),Z3758⟩,⟨Z1033,Z1957,(R u57 Z2927 57),Z3915⟩⟩,⟨⟨⟨Z179,Z4093,Z179,Z179⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3318⟩,⟨(R u79 Z647 79),(R u32 Z1512 32),Z2485,Z3574⟩,⟨Z928,(R u36 Z1774 36),(R u120 Z2793 120),Z3789⟩,⟨(R u85 Z1073 85),(R u101 Z2000 101),Z3095,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4008,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1128,(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨⟨Z386,Z4141,Z386,Z386⟩,(R (R Z1363 u28 28) u59 59),Z2390,Z3436⟩,⟨Z723,Z1553,(R (R Z2615 u52 52) u59 59),Z3658⟩,⟨Z970,(R u37 Z1873 37),Z2850,Z3862⟩⟩,⟨⟨⟨Z88,Z4031,Z88,Z88⟩,(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨Z455,Z4161,Z455,Z455⟩,Z1422,(R u79 Z2421 79),Z3505⟩,⟨Z830,(R Z1601 u96 96),(R u120 Z2674 120),Z3715⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1911 37),(R u120 Z2903 120),Z3886⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4056,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1235,Z2276,Z3291⟩,⟨(R u79 Z555 79),(R u85 Z1481 85),Z2469,Z3546⟩,⟨Z903,(R u42 (R u36 Z1726 36) 42),(R u101 (R u85 Z2736 85) 101),Z3762⟩,⟨Z1039,(R u37 Z1961 37),(R u121 Z2940 121),Z3942⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4102,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),Z2365,Z3323⟩,⟨(R u79 Z660 79),(R u32 Z1516 32),(R u57 Z2490 57),Z3579⟩,⟨Z932,(R Z1791 u33 33),Z2797,Z3813⟩,⟨(R u21 Z1078 21),(R u36 Z2022 36),(R (R Z3099 u122 122) u123 123),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4014,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1133 21),(R Z2112 u106 106),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z403,Z4146,Z403,Z403⟩,(R Z1367 u59 59),(R Z2406 u15 15),Z3446⟩,⟨(R u79 Z762 79),(R u32 Z1560 32),(R Z2620 u59 59),Z3665⟩,⟨Z980,(R u101 Z1890 101),(R u120 Z2886 120),Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4037,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1187 32),Z2205,(R (R Z3233 u59 59) u64 64)⟩,⟨Z512,(R (R Z1441 u76 76) u96 96),(R u79 Z2427 79),Z3510⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u120 Z2680 120),Z3721⟩,⟨Z1017,(R u101 Z1933 101),(R u120 Z2908 120),Z3902⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4060,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1248 57),(R u37 Z2296 37),Z3296⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R u85 Z1490 85),Z2475,Z3557⟩,⟨Z920,(R u42 Z1732 42),Z2753,Z3776⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u121 Z2944 121),Z3948⟩⟩,⟨⟨⟨Z288,Z4127,Z288,Z288⟩,Z1325,Z2375,Z3331⟩,⟨Z698,Z1532,(R (R Z2562 u52 52) u58 58),Z3614⟩,⟨Z941,Z1811,Z2806,Z3823⟩,⟨(R u21 Z1082 21),(R u120 Z2045 120),(R Z3104 u122 122),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4000,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1104 85),(R u120 Z2057 120),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z331 79),Z4133,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1338 u122 122),(R Z2380 u106 106),Z3341⟩,⟨Z708,Z1545,(R Z2589 u122 122),Z3619⟩,⟨Z954,(R u36 Z1825 36),(R u120 Z2837 120),Z3835⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4021,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u46 46) u58 58),Z3200⟩,⟨⟨(R u1 Z421 1),Z4152,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1378,Z2413,Z3488⟩,⟨(R u79 Z775 79),(R u79 Z1591 79),Z2636,Z3689⟩,⟨Z985,(R u101 Z1896 101),(R u120 Z2892 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4044,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1215 120),(R Z2220 u123 123),Z3246⟩,⟨(R u12 Z522 12),(R u21 Z1449 21),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3519⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R u120 Z2691 120),Z3755⟩,⟨Z1023,(R u101 Z1939 101),(R u57 Z2924 57),Z3911⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4086,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u121 Z1271 121),(R u101 Z2313 101),(R u120 Z3307 120)⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R u32 Z1503 32),Z2482,Z3569⟩,⟨Z925,(R u36 Z1770 36),(R u120 Z2790 120),Z3784⟩,⟨(R u85 Z1066 85),(R u101 Z1996 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1109 85),(R u57 (R u42 Z2070 42) 57),(R u121 Z3138 121)⟩,⟨⟨(R Z349 u69 69),Z4138,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1352,Z2385,Z3432⟩,⟨Z720,(R Z1549 u96 96),Z2594,Z3653⟩,⟨Z967,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 Z2841 120),Z3859⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1159 85),(R (R Z2191 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1391 u123 123),(R u79 Z2417 79),Z3498⟩,⟨(R u79 Z812 79),Z1597,(R Z2644 u123 123),Z3710⟩,⟨Z995,(R u37 Z1906 37),(R u120 Z2899 120),Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1224 120),(R (R (R Z2271 u76 76) u100 100) u106 106),(R Z3260 u123 123)⟩,⟨(R u79 Z550 79),(R u21 Z1461 21),Z2462,Z3525⟩,⟨Z898,(R u42 (R u36 Z1723 36) 42),(R u37 (R u21 Z2716 21) 37),Z3759⟩,⟨Z1036,Z1958,(R u57 Z2928 57),Z3916⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4094,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1282,Z2325,Z3319⟩,⟨(R u79 Z648 79),(R u32 Z1513 32),Z2486,Z3575⟩,⟨Z929,(R u36 Z1775 36),(R u120 Z2794 120),Z3791⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2009,Z3096,Z3960⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4011,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,(R u121 Z2102 121),Z3155⟩,⟨⟨Z388,Z4142,Z388,Z388⟩,(R (R Z1364 u28 28) u59 59),Z2394,Z3437⟩,⟨(R u79 Z751 79),(R u32 Z1554 32),(R (R Z2616 u52 52) u59 59),Z3660⟩,⟨Z971,(R u37 Z1875 37),Z2851,Z3863⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),Z2198,Z3226⟩,⟨⟨Z491,Z4165,Z491,Z491⟩,Z1424,(R u79 Z2424 79),Z3506⟩,⟨(R u21 (R u1 Z836 1) 21),(R u32 Z1608 32),Z2675,Z3716⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1915 37),(R u120 Z2905 120),Z3899⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4057,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,(R u57 Z1239 57),(R u37 Z2287 37),(R u120 Z3292 120)⟩,⟨(R u79 Z556 79),(R u85 Z1482 85),Z2472,Z3547⟩,⟨Z904,(R u42 (R u36 Z1727 36) 42),(R u101 (R u85 Z2742 85) 101),Z3763⟩,⟨Z1040,(R u37 Z1969 37),(R u121 Z2941 121),Z3943⟩⟩,⟨⟨⟨Z284,Z4124,Z284,Z284⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2369,Z3325⟩,⟨Z671,Z1517,(R u121 Z2516 121),Z3602⟩,⟨Z933,Z1808,Z2798,Z3816⟩,⟨(R u21 Z1079 21),Z2026,(R (R Z3100 u122 122) u123 123),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4015,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1140 21),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z404,Z4147,Z404,Z404⟩,Z1369,(R Z2408 u15 15),Z3452⟩,⟨(R u79 Z764 79),(R u32 Z1562 32),Z2626,Z3666⟩,⟨Z981,(R u101 Z1891 101),(R u120 Z2887 120),Z3873⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1193 32),Z2211,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u12 Z515 12),(R (R Z1443 u76 76) u96 96),(R u79 Z2428 79),Z3512⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2682,Z3722⟩,⟨Z1019,(R u101 Z1934 101),(R u120 Z2909 120),Z3905⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4062,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u57 Z1251 57),(R u101 Z2304 101),(R u120 Z3298 120)⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R u85 Z1493 85),Z2476,Z3563⟩,⟨Z921,Z1757,Z2770,Z3778⟩,⟨(R u85 Z1060 85),(R u101 Z1986 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3951⟩⟩,⟨⟨⟨Z289,Z4128,Z289,Z289⟩,Z1328,(R Z2376 u106 106),Z3333⟩,⟨Z700,Z1533,(R (R Z2563 u52 52) u58 58),Z3615⟩,⟨Z943,(R Z1813 u100 100),Z2823,Z3824⟩,⟨(R u21 Z1083 21),(R u120 Z2047 120),Z3105,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4001,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1106 85),(R Z2059 u100 100),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z334 79),Z4134,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1339 u122 122),(R Z2381 u106 106),Z3372⟩,⟨Z709,Z1546,(R Z2591 u122 122),Z3620⟩,⟨Z956,(R u36 Z1831 36),(R u120 Z2838 120),Z3840⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4024,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1154,Z2170,Z3204⟩,⟨⟨(R u65 Z434 65),Z4153,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1384,Z2414,Z3491⟩,⟨(R u79 Z776 79),Z1592,Z2639,Z3696⟩,⟨Z988,(R u101 Z1898 101),(R u120 Z2893 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4045,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1218 120),(R Z2221 u123 123),Z3247⟩,⟨Z528,(R u21 Z1452 21),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3521⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),(R Z2697 u100 100),Z3756⟩,⟨Z1026,(R u101 Z1940 101),(R u57 Z2925 57),Z3912⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4088,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u121 Z1274 121),(R u101 Z2316 101),(R Z3313 u96 96)⟩,⟨(R (R Z644 u5 5) u15 15),(R u32 Z1504 32),Z2483,Z3570⟩,⟨Z926,(R u36 Z1771 36),(R u120 Z2791 120),Z3786⟩,⟨(R u85 Z1068 85),(R u101 Z1997 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1111 85),(R u57 (R u42 Z2074 42) 57),(R u121 Z3143 121)⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,Z1355,Z2387,Z3433⟩,⟨Z721,(R Z1550 u96 96),Z2607,Z3654⟩,⟨Z968,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 Z2842 120),Z3860⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4028,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1166 85),(R (R Z2193 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4159,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1392 u123 123),(R u79 Z2418 79),Z3500⟩,⟨Z818,(R u79 Z1598 79),(R Z2645 u123 123),Z3712⟩,⟨(R Z1010 u28 28),(R u37 Z1908 37),(R u120 Z2900 120),Z3883⟩⟩,⟨⟨⟨Z139,Z4052,Z139,Z139⟩,(R u120 Z1227 120),(R (R (R Z2273 u76 76) u100 100) u106 106),(R Z3262 u123 123)⟩,⟨(R u79 Z551 79),(R u21 Z1467 21),Z2467,Z3540⟩,⟨Z899,(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z3760⟩,⟨Z1037,(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3917⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4098,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1288,Z2358,Z3321⟩,⟨(R u79 Z656 79),(R u32 Z1514 32),Z2487,Z3577⟩,⟨Z930,Z1782,(R u120 Z2795 120),Z3792⟩,⟨Z1076,Z2011,Z3097,Z3981⟩⟩⟩,⟨⟨⟨⟨Z35,Z4012,Z35,Z35⟩,(R u21 Z1130 21),(R u121 Z2106 121),Z3158⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,(R (R Z1365 u28 28) u59 59),Z2399,Z3439⟩,⟨(R u79 Z755 79),(R u32 Z1557 32),(R (R Z2618 u52 52) u59 59),Z3661⟩,⟨Z972,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2852,Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4033,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1180,Z2200,Z3231⟩,⟨⟨Z502,Z4166,Z502,Z502⟩,Z1429,Z2425,Z3508⟩,⟨(R u21 (R u1 Z842 1) 21),(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2677,Z3718⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z1931 u46 46),(R u120 Z2906 120),Z3900⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4058,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u57 Z1242 57),(R u37 Z2291 37),Z3293⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),Z2473,Z3550⟩,⟨Z906,(R u36 Z1728 36),(R u101 (R u85 Z2745 85) 101),Z3764⟩,⟨Z1041,(R u37 Z1970 37),(R u121 Z2942 121),Z3944⟩⟩,⟨⟨⟨Z286,Z4125,Z286,Z286⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2370,Z3327⟩,⟨(R (R (R Z694 u10 10) u16 16) u46 46),Z1519,Z2537,Z3610⟩,⟨Z934,Z1809,Z2799,Z3817⟩,⟨(R u21 Z1080 21),(R u36 Z2029 36),(R (R Z3101 u122 122) u123 123),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1141 21),(R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z405,Z4148,Z405,Z405⟩,Z1372,Z2409,Z3454⟩,⟨(R u79 Z772 79),Z1566,Z2630,Z3668⟩,⟨Z982,(R u101 Z1892 101),(R u120 Z2888 120),Z3874⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1196 32),Z2214,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u12 Z516 12),(R (R Z1445 u76 76) u96 96),Z2435,Z3514⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u120 Z2684 120),Z3724⟩,⟨Z1020,(R u101 Z1936 101),(R u120 Z2910 120),Z3908⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4063,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1256,(R u101 Z2307 101),(R u120 Z3301 120)⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z1496,Z2478,Z3564⟩,⟨Z922,(R (R Z1760 u100 100) u106 106),Z2771,Z3780⟩,⟨(R u85 Z1061 85),(R u101 Z1987 101),Z3052,Z3952⟩⟩,⟨⟨⟨Z290,Z4130,Z290,Z290⟩,Z1331,(R Z2377 u106 106),Z3335⟩,⟨Z701,Z1536,(R (R Z2565 u52 52) u58 58),Z3616⟩,⟨Z944,(R Z1814 u100 100),Z2824,Z3825⟩,⟨(R u21 Z1085 21),(R u120 Z2051 120),(R u57 Z3106 57),Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)

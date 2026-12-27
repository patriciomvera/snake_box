import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2680475 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719377) (lf 135254830153938) (lf 141303889133792)) (node (lf 113810124972175) (lf 12416622761) (lf 14966972575) (lf 3228003)) (node (lf 122056462254222) (lf 6778691653) (lf 1007723) (lf 1884195)) (node (lf 97318121824421) (lf 7449731143) (lf 2023651) (lf 16913031292))) (node (node (lf 873787397950718084) (lf 132503030833321) (lf 8255152219) (lf 3211543)) (node (lf 936845489248239752) (lf 4094124085) (lf 1153045214564942032) (lf 9663963152)) (node (lf 29140078370853) (lf 15503843527) (lf 110016824881924623630434348) (lf 123156577386536)) (node (lf 1417379) (lf 62128917192783) (lf 2039929) (lf 15436906596))) (node (node (lf 1543577607) (lf 12550824083) (lf 68725987057749) (lf 3227943)) (node (lf 152833659912198) (lf 1564735) (lf 1062977070778040484) (lf 1294371)) (node (lf 125906229502117) (lf 1695949) (lf 7449731119) (lf 15772057652)) (node (lf 11879686309) (lf 132506252353681) (lf 16846119099) (lf 16913358972))) (node (node (lf 9731907719) (lf 103366442524836) (lf 16980386013) (lf 3162443)) (node (lf 14698373275) (lf 4161241136) (lf 136904835916005) (lf 11274616867)) (node (lf 100616656707719) (lf 7315628109) (lf 141303419314385) (lf 14228676692)) (node (lf 4228243471) (lf 51132995624981) (lf 1153060608667254972) (lf 4228243471)))) (node (node (node (lf 286739) (lf 62125695672361) (lf 15101272277) (lf 3227907)) (node (lf 927837190414786694) (lf 4228358203) (lf 53332690051105) (lf 3244397)) (node (lf 6509830161) (lf 55531042021381) (lf 2056427) (lf 1335403)) (node (lf 128104984289445) (lf 16040730831) (lf 2056403) (lf 14227955796))) (node (node (lf 4630585349) (lf 1080961229026328744) (lf 4501428942933745877018) (lf 3326231)) (node (lf 3422724115) (lf 8389107765) (lf 13060772240729089523746) (lf 100065222246416)) (node (lf 55528894341157) (lf 1035941177349128326) (lf 132507057823917) (lf 15771959336)) (node (lf 1532079) (lf 53331750395921) (lf 1153058410315186360) (lf 136354743648356))) (node (node (lf 4764917767) (lf 29140480991253) (lf 12839492374438441861196) (lf 3195179)) (node (lf 1769608) (lf 516151) (lf 135805726957799) (lf 12215107638)) (node (lf 8412526040113757855906) (lf 1695939) (lf 131407143362735) (lf 12214362166)) (node (lf 11611185293) (lf 1728595) (lf 68726792364093) (lf 11611185293))) (node (node (lf 11342520453) (lf 30239925518358) (lf 16980353229) (lf 3293515)) (node (lf 14832328845) (lf 1597507) (lf 136904835915945) (lf 12214255651)) (node (lf 127005338427527) (lf 14027432077) (lf 8892402629997261095088) (lf 15302418532)) (node (lf 12819243183) (lf 46734747664404) (lf 7449862207) (lf 12819243183)))) (node (node (node (lf 1204357) (lf 7583703081) (lf 1843417) (lf 3318163)) (node (lf 2951695242168969052168) (lf 12819341499) (lf 53332622934048) (lf 3244399)) (node (lf 319523) (lf 125908377182341) (lf 62129722662957) (lf 16644333688)) (node (lf 8560118009301034123428) (lf 13893165199) (lf 1728691) (lf 138552693194836))) (node (node (lf 9463472261) (lf 3557187603) (lf 14967070875) (lf 3326235)) (node (lf 3422773267) (lf 12685107381) (lf 59930162274341) (lf 123154966773776)) (node (lf 88255274414894044026257412) (lf 43985163288584) (lf 139104127590605) (lf 100067638165556)) (node (lf 1053944579064430754) (lf 62128917192721) (lf 2056315) (lf 16108011632))) (node (node (lf 11208351879) (lf 29140413874196) (lf 139103053766869) (lf 3326251)) (node (lf 14497022088) (lf 105015911309471) (lf 131407143297191) (lf 15033679968)) (node (lf 25841275035655) (lf 1925339) (lf 62129856946257) (lf 125356540198966)) (node (lf 15906218125) (lf 1745107) (lf 563017030879117372) (lf 15906218125))) (node (node (lf 11611021453) (lf 1107989974287311026) (lf 6510338127) (lf 3277139)) (node (lf 14765211788) (lf 811075) (lf 1080992019110461608) (lf 1335363)) (node (lf 1384489) (lf 15906611405) (lf 1007715) (lf 1925187)) (node (lf 16040452263) (lf 118761551708356) (lf 7382745150) (lf 16040452263)))) (node (node (node (lf 1335431) (lf 97318524493969) (lf 16711950553) (lf 3227925)) (node (lf 936828446616682632) (lf 12819325083) (lf 141302345490641) (lf 3252619)) (node (lf 1368227) (lf 1026937276495052932) (lf 68726792429613) (lf 100066832859176)) (node (lf 385069) (lf 1712209) (lf 16712130743) (lf 15772418144))) (node (node (lf 13221601413) (lf 12550840499) (lf 53332555817045) (lf 3227941)) (node (lf 46732801122323) (lf 139100905971885) (lf 59380406452260) (lf 15771762704)) (node (lf 99517145063557) (lf 5369266184) (lf 9298226494919463764140) (lf 123157382692916)) (node (lf 7315267629) (lf 132505178595473) (lf 1007707) (lf 16108052592))) (node (node (lf 1122313) (lf 846777897163571364) (lf 139103322218709) (lf 3211591)) (node (lf 12550660251) (lf 4228358193) (lf 9076843046387410583718) (lf 1925278)) (node (lf 10846928735012479320070) (lf 6241787981) (lf 62129789599792) (lf 131953610063926)) (node (lf 4228259887) (lf 1728659) (lf 1153060609606910172) (lf 4228259887))) (node (node (lf 13758734477) (lf 101717107974313) (lf 15101321423) (lf 3211615)) (node (lf 105014032031887) (lf 1859779) (lf 1925227) (lf 15033172003)) (node (lf 26391030841380) (lf 5436465223) (lf 811059) (lf 16107724912)) (node (lf 8781505959783715618958) (lf 14967054535) (lf 141303956250849) (lf 8781505959783715618958))))) (node (node (node (node (lf 155653) (lf 7583703087) (lf 135254427451590) (lf 3162371)) (node (lf 96217938911367) (lf 16711622837) (lf 1008928926708908190) (lf 3309923)) (node (lf 122058542669978) (lf 5704818693) (lf 1941739) (lf 1884323)) (node (lf 101716705222823) (lf 7449862223) (lf 2023635) (lf 123159530176596))) (node (node (lf 1089541) (lf 132503030833297) (lf 6376087635) (lf 3227927)) (node (lf 1204243) (lf 8389107771) (lf 1153045214564909264) (lf 10939924496)) (node (lf 29139809902597) (lf 13893165191) (lf 110016824868412175078228012) (lf 125355600674856)) (node (lf 1532077) (lf 6510223437) (lf 136905775456441) (lf 15301697636))) (node (node (lf 2617319431) (lf 6863008549520194945170) (lf 68725987057741) (lf 3309863)) (node (lf 152835740327942) (lf 4228341815) (lf 1044961022799544484) (lf 1335454)) (node (lf 125905692565637) (lf 1679555) (lf 13503521126143666798638) (lf 131953475846196)) (node (lf 12685025453) (lf 1080987069898670284) (lf 1135045110511911098) (lf 136355548954736))) (node (node (lf 92918464454791) (lf 1499191) (lf 139103053717709) (lf 3195211)) (node (lf 120409073901723) (lf 4161241120) (lf 128108608659625) (lf 11275624488)) (node (lf 127005875314855) (lf 14027432133) (lf 141303419314353) (lf 15033172035)) (node (lf 7449600047) (lf 51132995510293) (lf 8255299679) (lf 7449600047)))) (node (node (node (lf 548883) (lf 7583703085) (lf 16711885013) (lf 3252619)) (node (lf 1187857) (lf 4094124083) (lf 53332689952801) (lf 3309933)) (node (lf 158336117121040) (lf 125908377247941) (lf 1941613) (lf 1925283)) (node (lf 128104447385737) (lf 14027448463) (lf 2056371) (lf 15772319828))) (node (node (lf 2483200005) (lf 1466419) (lf 14967087323) (lf 3195163)) (node (lf 5570207763) (lf 8389107757) (lf 15504023779) (lf 9664225296)) (node (lf 55528894275589) (lf 4765294601) (lf 139104396091597) (lf 131952670539816)) (node (lf 1925295) (lf 7584096337) (lf 1153058410315055288) (lf 138553766936676))) (node (node (lf 4765048839) (lf 33538661720085) (lf 12839492372788973043788) (lf 3244331)) (node (lf 1769656) (lf 516143) (lf 131407277777095) (lf 1294403)) (node (lf 8412490009117514285188) (lf 1794255) (lf 1080995317913600174) (lf 13087719478)) (node (lf 15906218149) (lf 6107603027) (lf 68727664902236) (lf 15906218149))) (node (node (lf 11342585993) (lf 34088551759894) (lf 9298167940976811344076) (lf 3342667)) (node (lf 14832607387) (lf 565315) (lf 136905372803301) (lf 12215148598)) (node (lf 127005875298439) (lf 14832738501) (lf 9445818464107209818288) (lf 1884227)) (node (lf 16040468655) (lf 50583239688212) (lf 8188182622) (lf 16040468655)))) (node (node (node (lf 1335429) (lf 62125695639569) (lf 2040025) (lf 3326211)) (node (lf 114908697059469) (lf 12685107355) (lf 53332622835744) (lf 3285391)) (node (lf 417827) (lf 1026937276964839618) (lf 68727060930637) (lf 16912449571)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 1126035161941164210) (lf 125359358771296))) (node (node (lf 11074084997) (lf 3959873587) (lf 16846119067) (lf 3211553)) (node (lf 3025491222364862709779) (lf 139100906021045) (lf 59380406698052) (lf 125353990062096)) (node (lf 99517413531813) (lf 43985163288584) (lf 139104127590573) (lf 12080144436)) (node (lf 1417261) (lf 101553901350691461298487312) (lf 1024123) (lf 16644882552))) (node (node (lf 13355835527) (lf 32988905898004) (lf 14832853205) (lf 3178801)) (node (lf 155037179535378) (lf 105015642808479) (lf 9076870068535266394310) (lf 15302115428)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 62129856946225) (lf 15436529718)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 68726725247036) (lf 8707709976289488437388))) (node (node (lf 13758505101) (lf 1107986675685277862) (lf 1576312652513886286) (lf 3178845)) (node (lf 14765490330) (lf 1614019) (lf 1117020816129425576) (lf 1597603)) (node (lf 26940786663461) (lf 15906480269) (lf 1007699) (lf 1597547)) (node (lf 12819226767) (lf 120960574963908) (lf 141304224751857) (lf 12819226767)))) (node (node (node (lf 1597575) (lf 132503030849705) (lf 1794139) (lf 3293461)) (node (lf 7674638247921714299016) (lf 12550824091) (lf 9445746397716005191888) (lf 3187075)) (node (lf 1466531) (lf 1630279) (lf 110016824881924623630630988) (lf 11274838056)) (node (lf 483373) (lf 6510223439) (lf 2023655) (lf 131956428636256))) (node (node (lf 13221798021) (lf 12148170899) (lf 68725987057755) (lf 3309861)) (node (lf 46732801122309) (lf 16980091061) (lf 130307766132901) (lf 131951059927056)) (node (lf 125906229469349) (lf 647245) (lf 1957999) (lf 125356405981236)) (node (lf 4094009381) (lf 132506252353741) (lf 1007675) (lf 16643981419))) (node (node (lf 2751537159) (lf 103366442524850) (lf 15101305045) (lf 3227975)) (node (lf 14698143899) (lf 4228358177) (lf 9076870068535266164902) (lf 16107421808)) (node (lf 100617059377319) (lf 7315529805) (lf 62129655382064) (lf 136351656640566)) (node (lf 7449485359) (lf 14698569875) (lf 1153060609606910140) (lf 7449485359))) (node (node (lf 918828891648401540) (lf 12416639157) (lf 15101321375) (lf 3277151)) (node (lf 122606218076303) (lf 1613893) (lf 893035) (lf 15033720928)) (node (lf 22542538801160) (lf 6376005711) (lf 679987) (lf 16643981379)) (node (lf 1450033) (lf 14967005383) (lf 141304157634800) (lf 1450033))))) (node (node (node (node (lf 155655) (lf 62125695688721) (lf 135254830153926) (lf 3187075)) (node (lf 113810124955783) (lf 16711622825) (lf 1843297) (lf 3342691)) (node (lf 999903581552459918) (lf 6778560517) (lf 1958123) (lf 876579)) (node (lf 128104984289447) (lf 14027448519) (lf 2023603) (lf 125358553464916))) (node (node (lf 1409359877) (lf 132503030800529) (lf 8255168603) (lf 3277079)) (node (lf 1543675923) (lf 68723570860085) (lf 1153045214430691536) (lf 92368640737296)) (node (lf 55528894308389) (lf 127007486173319) (lf 139104396091621) (lf 15436415016)) (node (lf 1925293) (lf 7583965261) (lf 141303956185273) (lf 15772450916))) (node (node (lf 4764803079) (lf 1482805) (lf 68725718556749) (lf 3326247)) (node (lf 14564139145) (lf 516155) (lf 1062975421309026468) (lf 11275583528)) (node (lf 125906229436549) (lf 1794253) (lf 132507192058063) (lf 136351522422836)) (node (lf 15906250925) (lf 1008921229322190992) (lf 2072701) (lf 138554572243056))) (node (node (lf 11342520455) (lf 34088551858214) (lf 14832804045) (lf 3244363)) (node (lf 981886983952621714) (lf 4161142816) (lf 136905372803303) (lf 12080021539)) (node (lf 127004935774343) (lf 14832771277) (lf 9445818464107210014928) (lf 15033983072)) (node (lf 4058562945784431820814) (lf 50583239802948) (lf 8255299647) (lf 4058562945784431820814)))) (node (node (node (lf 9518817198302440767492) (lf 62125695672337) (lf 1777877) (lf 3260675)) (node (lf 44532435656713) (lf 8254890043) (lf 53332555735073) (lf 3342701)) (node (lf 1335331) (lf 117111747289221) (lf 68727060930661) (lf 16107044899)) (node (lf 128105521225897) (lf 14966972615) (lf 1859795) (lf 131955623329876))) (node (node (lf 4630683653) (lf 3691421747) (lf 14832853147) (lf 3277083)) (node (lf 1812127763) (lf 68723570810925) (lf 1876069) (lf 13087408144)) (node (lf 88253503491431971867082756) (lf 5436383241) (lf 139104396091565) (lf 136350717116456)) (node (lf 1532067) (lf 6510223377) (lf 1121531562716496056) (lf 1884267))) (node (node (lf 11208302727) (lf 32988906012708) (lf 139103322218715) (lf 3260715)) (node (lf 14497022088) (lf 4228341815) (lf 128108608413863) (lf 1597598)) (node (lf 1368103) (lf 1925327) (lf 1076488969238724782) (lf 116560447045686)) (node (lf 12684992653) (lf 5704933395) (lf 68727664902204) (lf 12684992653))) (node (node (lf 756683911430455428) (lf 105015777091751) (lf 1826911) (lf 3178833)) (node (lf 14832607373) (lf 581699) (lf 132506789388457) (lf 548899)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 9445818464106941382832) (lf 1884355)) (node (lf 12819226791) (lf 990910679573217476) (lf 8188182590) (lf 12819226791)))) (node (node (node (lf 1597573) (lf 7583703057) (lf 15101272277) (lf 3350935)) (node (lf 114908697043081) (lf 16845873339) (lf 53332488618016) (lf 3309935)) (node (lf 811043) (lf 954875284410613892) (lf 68727060930605) (lf 16912769148)) (node (lf 8560118009301034123400) (lf 16040714383) (lf 16712130791) (lf 15436873824))) (node (node (lf 13221568645) (lf 3691405331) (lf 9224371956933029675162) (lf 3178789)) (node (lf 12013756563) (lf 16980091067) (lf 59380406698020) (lf 15436218384)) (node (lf 95119098552453) (lf 4698177544) (lf 8855504637150434525356) (lf 13087703092)) (node (lf 3288703013) (lf 132506252353743) (lf 8389615707) (lf 16913318012))) (node (node (lf 13356032135) (lf 101716973740197) (lf 16980353243) (lf 3178813)) (node (lf 155037179789339) (lf 105015844192430) (lf 9076870068535266394278) (lf 1884318)) (node (lf 30239724199943) (lf 1679437) (lf 62129789829200) (lf 12214689846)) (node (lf 1433647) (lf 14295916691) (lf 141304224653533) (lf 1433647))) (node (node (lf 11610988677) (lf 1107989974287311014) (lf 15101321435) (lf 3277149)) (node (lf 120958896783500) (lf 1630403) (lf 1117024664621465768) (lf 14227767331)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 1007667) (lf 1925315)) (node (lf 16040583343) (lf 120960776315076) (lf 141304224751841) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 132503030849681) (lf 6376104027) (lf 3326229)) (node (lf 936845489248256140) (lf 9224227824150620029082) (lf 1013431976714764496) (lf 3219847)) (node (lf 1859747) (lf 5302181895) (lf 110016824881924623630630956) (lf 13087604776)) (node (lf 10994736881380318609442) (lf 7583965263) (lf 16577781943) (lf 136354475212896))) (node (node (lf 882795696314450053) (lf 12550856883) (lf 68725718605909) (lf 3326245)) (node (lf 1243022085866012676) (lf 16980091053) (lf 128108474179749) (lf 136349106503696)) (node (lf 125905424130181) (lf 745551) (lf 7584211023) (lf 15436513332)) (node (lf 7315234853) (lf 123709085556881) (lf 16980599003) (lf 16644923512))) (node (node (lf 2751537157) (lf 101167217918116) (lf 139103322218701) (lf 3260743)) (node (lf 12550627475) (lf 4228259873) (lf 9076870067985174806694) (lf 16644292728)) (node (lf 96218610196615) (lf 6241755205) (lf 141303419363565) (lf 138550679928886)) (node (lf 3154436111) (lf 1744981) (lf 1153060609606779068) (lf 3154436111))) (node (node (lf 87420906365063) (lf 12416639145) (lf 123710025097375) (lf 3318163)) (node (lf 122608365592731) (lf 5704884293) (lf 909419) (lf 15301640227)) (node (lf 26391030841352) (lf 7449747535) (lf 67076786634802) (lf 16644595832)) (node (lf 3288719401) (lf 1108007568621060294) (lf 141304157634784) (lf 3288719401))))) (node (node (node (node (lf 548871) (lf 3288703017) (lf 135254830104774) (lf 3195139)) (node (lf 113811198828687) (lf 1116994424628740264) (lf 53332690051153) (lf 3178861)) (node (lf 122058542669966) (lf 55531042086981) (lf 1925347) (lf 1925155)) (node (lf 97318121808009) (lf 14966989007) (lf 2056419) (lf 15436775508))) (node (node (lf 2483101701) (lf 797232803100295312) (lf 6376087579) (lf 3293463)) (node (lf 1812111379) (lf 4094074925) (lf 1859683) (lf 98965710602256)) (node (lf 55528088969221) (lf 15503777927) (lf 132507057823949) (lf 11275165736)) (node (lf 1433763) (lf 62128917192781) (lf 1153058410315186392) (lf 131956697071716))) (node (node (lf 2617434119) (lf 33538661834773) (lf 12839366271999406669900) (lf 3162411)) (node (lf 1507464) (lf 4228309039) (lf 1062977070777794724) (lf 12080889908)) (node (lf 6641602578041397330052) (lf 1925325) (lf 132507192058031) (lf 138550545711156)) (node (lf 12684992677) (lf 1080978823360118928) (lf 68727732019293) (lf 138555109113976))) (node (node (lf 9731907717) (lf 34088551858198) (lf 16980353237) (lf 3260747)) (node (lf 12684845197) (lf 4026925088) (lf 132506789404841) (lf 12080930868)) (node (lf 127005875364007) (lf 15906513101) (lf 9445818464107210014896) (lf 15301640259)) (node (lf 11879702695) (lf 50583239802900) (lf 8255168575) (lf 11879702695)))) (node (node (node (lf 1106053) (lf 3288670225) (lf 16711950553) (lf 3293443)) (node (lf 44533509398537) (lf 4501284810151336230938) (lf 53332622934096) (lf 3211631)) (node (lf 303139) (lf 125907840311429) (lf 62129722662989) (lf 16107462768)) (node (lf 128104984289417) (lf 16040714439) (lf 1859763) (lf 136353669906516))) (node (node (lf 4630814725) (lf 3959857203) (lf 16846151899) (lf 3293467)) (node (lf 5570224147) (lf 11658900734477227950124) (lf 59930162520101) (lf 116557896908816)) (node (lf 88255274378863047984037892) (lf 5369282628) (lf 132507057627309) (lf 138549740404776)) (node (lf 1925307) (lf 7583965201) (lf 1153058409375531192) (lf 1925350))) (node (node (lf 13355786375) (lf 32988906012692) (lf 15101305051) (lf 3309867)) (node (lf 14497022088) (lf 4228309039) (lf 127008828350631) (lf 14228373588)) (node (lf 30239724216359) (lf 1794243) (lf 1974385) (lf 123157516910646)) (node (lf 15906349229) (lf 12470404363979179180050) (lf 68727664771132) (lf 15906349229))) (node (node (lf 9731940485) (lf 855785096552530086) (lf 6510338139) (lf 3211601)) (node (lf 12617728140) (lf 680003) (lf 136905372803241) (lf 1597475)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 9445818463007429755056) (lf 876611)) (node (lf 11745419407) (lf 120960776315090) (lf 8188051518) (lf 11745419407)))) (node (node (node (lf 1204359) (lf 91882494582086001678942224) (lf 16711885013) (lf 3178773)) (node (lf 792713258540826760) (lf 12819325107) (lf 141302345490653) (lf 3342703)) (node (lf 1351843) (lf 1026932878448541828) (lf 68726792429645) (lf 98967321215016)) (node (lf 8560118009301034107016) (lf 8781650092566125265038) (lf 2040055) (lf 15033262176))) (node (node (lf 11074117765) (lf 12282405043) (lf 1810525) (lf 3195173)) (node (lf 115460667555987) (lf 12685058221) (lf 55531914428452) (lf 9664552976)) (node (lf 125905692598437) (lf 5369282568) (lf 9298240007368015970476) (lf 116560312827956)) (node (lf 4094042157) (lf 123709085573265) (lf 8389615675) (lf 16107044971))) (node (node (lf 891803995215036551) (lf 103916265447589) (lf 123709890928845) (lf 3350935)) (node (lf 10671579283) (lf 105015844126878) (lf 8781695141208057757862) (lf 1294443)) (node (lf 10846892702916925472774) (lf 5436448837) (lf 62129789829168) (lf 15772074038)) (node (lf 3288719399) (lf 1794259) (lf 141304224653501) (lf 3288719399))) (node (node (lf 13758472325) (lf 1107989974220161190) (lf 123710025195679) (lf 3342685)) (node (lf 14765490316) (lf 1728707) (lf 1117024664621449384) (lf 14228414548)) (node (lf 26940786663433) (lf 1695823) (lf 811091) (lf 16107044931)) (node (lf 16040452239) (lf 14564352199) (lf 141304224686305) (lf 16040452239)))) (node (node (node (lf 1597587) (lf 97318390276241) (lf 6241869907) (lf 3162391)) (node (lf 936845489248256136) (lf 1548349) (lf 1153045214564942040) (lf 10604380176)) (node (lf 1351717) (lf 1468216364241534982) (lf 110016382146554406048989228) (lf 116559507521576)) (node (lf 1433773) (lf 5436465169) (lf 2023607) (lf 138553498501216))) (node (node (lf 1105927) (lf 12282388627) (lf 53332555767885) (lf 3211559)) (node (lf 1243039678052057092) (lf 1135011022429913260) (lf 1062977070778040516) (lf 138548129792016)) (node (lf 99517413499013) (lf 12175328519692063703106) (lf 7584210991) (lf 12080472116)) (node (lf 7315365933) (lf 132505178579089) (lf 16980598971) (lf 16912449643))) (node (node (lf 2751602697) (lf 103366241173668) (lf 15101305037) (lf 3342663)) (node (lf 14698111123) (lf 4094042145) (lf 132506789404901) (lf 16912728188)) (node (lf 127005338443943) (lf 7315497029) (lf 141303419363537) (lf 14227767363)) (node (lf 7449468967) (lf 51132995625029) (lf 1139548160517701820) (lf 7449468967))) (node (node (lf 96217938927759) (lf 16711622839) (lf 14967070879) (lf 3195235)) (node (lf 104464276209806) (lf 6778626117) (lf 876643) (lf 15302156388)) (node (lf 26391030824968) (lf 6375989319) (lf 2056439) (lf 16912449603)) (node (lf 62125695688745) (lf 122060287918278) (lf 141304157569248) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9d23e4c4670bbd 0x9c2137c26f0b0a 0x16cc2f74275846e 0x71c0e480ee8f97) (w 0x172c2b983e48f9b 0x143418084b88f9f 0x1f4e2b985ee8fa3 0x135203dc36f00f5)) (q (w 0x99a3eac5850b1e 0x1f662f787d78aea 0x1f6e23e847706a5 0xb523eec22d04cd) (w 0x3ba3efc241047e 0x160c20247e181ae 0x149439d43ff87fe 0x1e12202c7430e8e))) (q (q (w 0x1f8e3c687910a4a 0x1cb23f2c69d0cc5 0x12da3f3c2810506 0x149425f47e98aee) (w 0x1fb62d985ea8fd7 0x17b23f7c47b0801 0xa143a247f18b66 0x17ba3f3c7e70e2e)) (q (w 0x1fd62d987f38592 0x18aa3fbc16500ad 0x1884060462b8d3a 0x1fee11682508ff3) (w 0x9923fec027004a 0xb920eec1e103ba 0x14942f047ff8592 0x184630886269003)))) (q (q (q (w 0x19a2313c58b0bb5 0x67419f864f0cfa 0x201611d825a9007 0x19460ce86150ca1) (w 0x9c2403c3d107dd 0x15e425b4809847e 0x203615d85dc9017 0xfba311c6990c45)) (q (w 0x9f4398480f88ce 0x9ec38c48118e2e 0x18a2408c8110502 0x7040d846298c2a) (w 0x1c443be80209027 0x1c9c13e87548efb 0x205e29585e0902b 0xaec12d481988d2))) (q (q (w 0x142c2f0481b846e 0x207e23d83fe903b 0x1592410c5b90bdd 0x164413948238a4a) (w 0x15d42f748258b06 0x20a62de8434904f 0xfa2415c47b0d89 0x193c0ce482d8af6)) (q (w 0x10ac1b583528c9f 0x128c252838d105f 0xf6c06f84349063 0x20d629d85f09067) (w 0x1b3636186cd0041 0x1bac41bc59f04e5 0xb8a41cc1190236 0x8b4127483b8592))))) (q (q (q (q (w 0xb2410882e4907b 0x21062d985ce907f 0x1732421c05901a1 0x20bc1f748458b66) (w 0x10bc2e1482f87e2 0x1002217c1ab0352 0x2102417c3d1105e 0xa0c39848478552)) (q (w 0x9fc3a6484984fe 0x213616482649097 0x93a427c5c10b25 0x1f9434748518af6) (w 0x21562a18853867e 0x215e42685750fe5 0x192c42cc6990c11 0x72c29b485b801a))) (q (q (w 0x156a42ec4bf0986 0x2164332485f8a16 0x93242cc33f001a 0x115421a4861845a) (w 0x14c4260486381b6 0x219e116826490cb 0xad615a82bd0361 0x49425b486981ee)) (q (w 0x40414c82d490d7 0x1854309486d820e 0x185611d80b68c27 0x21be1f285770965) (w 0x96c16881c70361 0x21c611b827504ba 0x1704439c23d0b25 0x4940bc487587ae)))) (q (q (q (w 0x21e611e81b090ef 0x219a43dc5b30b95 0x16f42c9487d8592 0x220609284b890ff) (w 0x220e3a8850d0eb1 0x22160f3818302d9 0xcda443c2a905cd 0x14542e648898756)) (q (w 0x1732446c2a91117 0xc041f5488f8aa6 0x224e18083e49123 0x225616482650af6) (w 0x182630586090019 0x14e2305c2a90b9d 0x14e62b3856d06ce 0x40a2b6c3010669))) (q (q (w 0xf5c427489781b2 0x226e01d81469133 0x1a5a44ec3010e75 0xc043a8489f8ca2) (w 0x228e1af85ca9143 0x4640b3887904e1 0x22960af81b090f3 0x672453c2c10bd9)) (q (w 0xeb424a485b90b6 0x22ae2ba824e9153 0x672456c3ab065d 0x15c4259464b8c96) (w 0x1996332833e915f 0xade15b82b10361 0xf94458c5730b9d 0x22d6180832e9167)))))) (q (q (q (q (q (w 0x22de406858b04bd 0x84443b48b98576 0x22f641682509177 0x96245fc1c704b5) (w 0x90a460c22b053e 0xeac45a40b5816a 0x231603780f69187 0x2132463c5330981)) (q (w 0x10fc1f248c9904e 0x1814301800c9197 0x181606d83528c07 0x227a442c1191109) (w 0x17bc0f18543058a 0x10dc1f7489f8bd6 0x233e18884c2919b 0x1002468c12502f5))) (q (q (w 0x15d42e748d388da 0x235e111809c91ab 0x236611f80d7016d 0x16cc2e848db87aa) (w 0x2376190882e8ba3 0x25c04f80730785 0x16402f86a711bf 0x7bc3a183211112)) (q (w 0x22143a3816d0be6 0x9fc14182850fce 0x15418d85a10232 0x104c2d648e1890a) (w 0x13342ca88e111c7 0x238420985a691c3 0x238a470c4cd0b2a 0x239613f84cd0b2a)))) (q (q (q (w 0xb5a473c0670131 0x16b2474c0d701ba 0xa7c12648eb882e 0xd1421585350bbe) (w 0x8ac05a80ff0906 0x12b412281190b26 0x230c3ac48ed824a 0x121447685b10fe6)) (q (w 0x226c25f48ed88da 0x130a44dc53110ca 0x90c0088147062a 0x226c1a985bd0b26) (w 0x23c602c80c891df 0x23b447787a71112 0x91417a831b07f6 0x7bc0d581a9033e))) (q (q (w 0x15408c816d03da 0x17c46f86b291db 0x12143d3888900b2 0x23bc1eb835291e7) (w 0x230c36d489b9136 0x23cc0f688ed020e 0x6a40d5882f1136 0x7bc17a8245033e)) (q (w 0x154442811902da 0xa142d385f30636 0x212a442c4130b5a 0x534442884b90fa) (w 0x1540b681ab105e 0xbd420985ad050a 0x230c39148858232 0x226c442871f0e56))))) (q (q (q (q (w 0x67c0d481ab105e 0x169c14285f302da 0x46420983210b5a 0x15417a831b0b2a) (w 0x238412284cf099a 0x53443e488591ca 0x239444288e10eba 0x226e02c8336910b)) (q (w 0x41a461c50d0b95 0x211a470c1ef03da 0x23be44288ed8882 0x238a479c7f30d91) (w 0x238447948f584fe 0x464471828502da 0x1fcc3a648e180aa 0xe3417a8413105e))) (q (q (w 0x238e14288ea905f 0x20bc0d5878b02da 0x165408c88e511c2 0x22142d984cd00aa) (w 0xf44200482f91de 0x23963c5841711c3 0x165420b82f511b9 0x104c42585ac91bb)) (q (w 0x20bc23688e511ba 0x13342ca814d11de 0xfec2178592905f 0x6a407f8107016a) (w 0x10be02c80c687f7 0x19e619f87e50cf1 0xafa3f2c06f11cd 0x7bc044484b8526)))) (q (q (q (w 0x239606b810091bb 0x16b2473c20f05cd 0xfec36348ef8506 0xa140b681ef03da) (w 0x171402a811904fe 0x165420988ef0196 0x20bc44284cf099a 0x40c1c8860487f7)) (q (w 0x133e17a87db020e 0x1272302c2fb07e9 0xf441f847db870a 0x162c0e08258905f) (w 0x27a0e0c1c50bb6 0x12ac26c41c580fe 0xff2442c59509c2 0xf6420148f388f2))) (q (q (w 0xbec26248f78b3e 0x23ee1c7854a91f3 0x135247ec1c901ed 0x13406748ff8956) (w 0x240e23d84a29203 0x24161da84790945 0x1372483c50d0b99 0x242e29d89098636)) (q (w 0x24362ca84e10b59 0x7e2487c3af0671 0x11842ee41f980fe 0xa7606c829c9223) (w 0x3ca489c40911c1 0x14942ed491581b2 0x204e0f48812922f 0x137248cc04f09b1))))))) (q (q (q (q (q (q (w 0xd9c252491b8b36 0x184e309800c923b 0x12ac26f859b09b1 0x248602f8338923f) (w 0xb5a491c07f020d 0x7b413949258522 0x2494493c23704ea 0x22fc12e492584ea)) (q (w 0x24a61d7855a917f 0x2492495c5b10bbd 0x8dc12d892710e2 0x1afc10987c490e3) (w 0x24b61318838924b 0x134a497c46d093d 0x161c26249318956 0x1eaa49ac5d91267))) (q (q (w 0x7240a549378602 0xe403d4939806e 0x237602888dc80f7 0x90a49cc1171271) (w 0x14242e142438236 0x1536282854c8b87 0xc4a194c2f50651 0xbcc18a431385e6)) (q (w 0xc5e1798316862b 0x5b218cc2f30631 0x4640b7416d8232 0x152e282854a82df) (w 0x14da29ac5030a69 0x45c0a545378a06 0x51e08b81468297 0x2d20a4c1170291)))) (q (q (q (w 0x103441740b58536 0x204e08b88128537 0x146a47dc50511f5 0x13ec291451b89f6) (w 0x148627d85208a47 0x147228fc4fb0a3d 0x4440ac451d89f6 0x55e088815682b3)) (q (w 0xc7a1e7c2ef079d 0x43c096431f85da 0x150e27e8542825b 0x4ba254c4ff0951) (w 0x43c098412f821e 0x70615c81c08263 0x21e2418c2f31061 0x183c00648798b3a))) (q (q (w 0x181e303800c8c1f 0x672006c60d0019 0x19240ce460d8c8e 0x676326819c8c8f) (w 0xcfa324c661067d 0x199c19f464d8cc6 0x198e334833e8cc3 0xf3a19fc66b067d)) (q (w 0x1a0425443cf8ce2 0x19a634284a88ccf 0x12a2335c67f0951 0x1a6c30f44a98d06) (w 0x183634d860c8c3f 0x18da324c69b0c91 0x1a7430346378d3a 0x191e34e86468c0f))))) (q (q (q (q (w 0x19aa326c69d0c99 0x1a6430c466b8d3a 0x18e634c86388c33 0x196a320c6990c81) (w 0x1a64333465b8d32 0x1976349865c8ccf 0x672006c6930019 0x1a4c330419d8d26)) (q (w 0x186e33e861a8cc3 0x183a317c67d0c5d 0x19f4331460f8cfa 0x18f632b863c8cc7) (w 0x1912318c6570c61 0x195c30e46458cae 0x195e3ba80208c3b 0x821a4c3490041))) (q (q (w 0xbcc01042f785ee 0x19c6377802085e7 0x8233ec7730041 0xbd401042e985d2) (w 0xbe617c802085eb 0x821a1c3430041 0x1c74010434f869e 0x1a063b480208cff)) (q (w 0x82341c7610041 0x1de401046858f02 0x1a663a580208d27 0x8234dc76d0041) (w 0x1cd4010469d8eca 0x8635680208ddf 0xd4a00fc01f06a5 0x541a946ad8de6)))) (q (q (q (w 0x6e00d8352802b 0x195a1a9c70b0d59 0x46c05a46578e16 0x19c60868670816b) (w 0xba233ec7090cf9 0x47417c42e98de2 0x19a608a866885f3 0x19aa254c1150951)) (q (w 0x454333466b822a 0x19fe371867e8ccf 0x1a0a340c6ff0d01 0x1c5434246838dee) (w 0x1a4e38786928d0b 0x1a6a34cc6eb0d31 0x1bec34e469b8e06 0x1ab637386ee8d3b))) (q (q (w 0x9ba010c6a30041 0x15e412846a390f2 0x1bce405824c8ddf 0x8bc42d471d824a) (w 0x94c12781230462 0x6c00f877c8e6b 0x13623a5c7bd002a 0x17723b0c1630b3a)) (q (w 0xb923b2c535039e 0x1d942ec4769842a 0x126e1da849a8ecb 0x9323b6c16309a9) (w 0x241c2ba8773824a 0x1de629d85ec8eeb 0x1e062c385b109ba 0x1ef60f481f3012d)))))) (q (q (q (q (q (w 0x2162405c21105cd 0xce242cc3cd0796 0x47c25b485b8756 0x21e61f2857704c2) (w 0x208249dc82d049d 0xe9c19f482188de 0x162c2ef43a18742 0x24fe2c48402927b)) (q (w 0xabe3068655055d 0x195627d84fd0aad 0x2506088810f02f1 0x16f423f83d710c5) (w 0x250e1ec80b690c7 0x251e06b89458476 0x148a4a4c439067d 0x99a4a5c6630d16))) (q (q (w 0x10e41f2494d846a 0x10e42378490929f 0x207621b881c92a3 0x112a4a9c5bf0bb9) (w 0x1074225c6490ce6 0x16c423685ee92ab 0x11fc3a549578802 0x12c42ad49598902)) (q (w 0x15d4132495b82fe 0x16ec21f880292bb 0x17c42f7848f0a7a 0x10dc1f3495f9042) (w 0x1c404b49618bbe 0xe9c24a496380fa 0x45425a86fc874f 0x17343df4965821e)))) (q (q (q (w 0x241a4b3c4fb0a02 0x1f434249078b66 0xdbc01c831692d3 0x172a1f9c0f707e6) (w 0x8cc2be496b8a02 0x25be24083fe92db 0xfca4b8c5b70b9d 0x3dc49c825f0b22)) (q (w 0x24e6286887a87e7 0x25ce0ec81db0bd9 0x25d617782eb07c9 0x25de0ec81db0be1) (w 0x13ec32486870a41 0x75c4ae897292f3 0x1834329495d83b2 0x19b6324866c92f7))) (q (q (w 0x7e24bec1b90a41 0x13ec4b541f985a6 0x444087817a92d7 0x26060db85d292ff) (w 0x260e28b830710dd 0x12e24b8c2a312e1 0xcda4c2c35d06c2 0x194434649878702)) (q (w 0x17aa4bec4fb12fa 0x17ba4c4c50109fa 0x2636162898b8b76 0x17aa4c7c3610965) (w 0x2646238849306fa 0x15f24c9c2c505c5 0x17324cac5c7095e 0xe6c19b48af915e))))) (q (q (q (q (w 0x266601d82f2932f 0x34a4cdc5c90971 0xf842be462b8c56 0x267e015817a933b) (w 0x5400f801b0d01 0x26060dc89809343 0x26624d1c2cb05c9 0x11b41ff4999822e)) (q (w 0x269e2c88400934b 0x26a61ab835b10dd 0x17ba4d2c31b1349 0x13fc25949ab88e2) (w 0x16ec2f649ad89f6 0x26c61b5803c935f 0x4044d9c0e90139 0x1f400d84810772))) (q (q (w 0x15141908396936b 0x26de24080810772 0x1f3a4dcc14d04ed 0x147a1abc35706b6) (w 0x6fc4ddc6630d16 0x26fe34b8542937b 0xc7c4e0c65b0cc9 0x264e15189929387)) (q (w 0x27160fe82070c9d 0x271e2a3816709a9 0xf924e4c98d1005 0x16fc2ef49cb8796) (w 0xfc41b58316939b 0x16fc2ed49cf87de 0xdac00a831693a3 0x198a4e9c3ef07e2)))) (q (q (q (w 0x19924eac47108de 0x253a4ebc47108de 0x102c1f7494f8796 0xe141e1440b87a2) (w 0xea61d4849493b3 0x13624edc3ad0925 0x1d724eec4070b1a 0xa7c45949df8882)) (q (w 0x21fc1a949e190f2 0x278e17c82f50236 0x5b23ecc2c90fb1 0x279626c84d303e2) (w 0xbda4f3c46901ed 0x1cc07b49e987b2 0x87403f809c93d7 0xcbc1bf849293db))) (q (q (w 0x27c631e812c93df 0x1a6a4f7c39b13dd 0x27c050807d00de 0x145c25949f3928e) (w 0x25d43af49f585fe 0x25ee4bd821693ef 0xcba4fcc31b065d 0x4b24fdc2ed05d6)) (q (w 0xaa42e649fd837a 0x132c1c7832893ff 0x165c20985aa8997 0x4040f980889403) (w 0x14342ab4a038206 0x281e29285d8940b 0xca24f0c30113c1 0x10443f74a09809e)))))))) (q (q (q (q (q (q (q (w 0x246602689189417 0x9ca506c527098d 0x142c25949019202 0x7c4268816e941f) (w 0xeac24944d180aa 0x284e030867e9423 0x100a50ac5f30b55 0xec424a4a17904a)) (q (w 0x10041c683289433 0x165c1ec84031437 0xec25e814a943b 0x14a40a084c08297) (w 0x134c1fd84d4943f 0x288625584c087f7 0x18761cd861d067d 0x12fa511c067018d))) (q (q (w 0x100a512c4e10956 0x12ac1fd4a2787a2 0x16a2514c59509c2 0x17aa2d4c59509c2) (w 0x22fc0a54a2b8a7a 0x28b620488068297 0x28be155898105cd 0x28c620e842307cd)) (q (w 0x28ce088811304c9 0x99a51ac4ab0b25 0xaa43ba4a378592 0x28e603480d08eeb) (w 0xcd251dc44112e9 0x1daa51ec2eb05da 0xcbc1d5877709ca 0x17b251fc2eb05da)))) (q (q (q (w 0x8b42be488f911e 0x290e17882ef1483 0x22b2522c419093d 0x12da523c2eb05da) (w 0xa7c41d4a498496 0x12cc3b34a4b8bbe 0xbc4175850b0a4a 0x293e1cc89fa949b)) (q (w 0x1bc4037807f10d1 0x21c08348698ee2 0xa0409d826094a3 0x304311864a94a7) (w 0x1dbc37687dd0542 0xaba003c00b000e 0x2574003876f0dda 0x2e17182e5036e))) (q (q (w 0xbc4177828d12d9 0x8ac4cc825e851b 0x1d7c2be829b128e 0x1c51d85b30e66) (w 0xbc4177895d0016 0xa3417281b7053e 0x87404b400b85c6 0x1ddc07b8869056a)) (q (w 0x1dfc4fb8a47086e 0x324206875f1476 0x35c174806f00ce 0x1dc437881090d56) (w 0x188c164800a8c47 0x2e3a487630d96 0x1f6a311c3990939 0x16419a47db88f2))))) (q (q (q (q (w 0x1641cc833090d3 0x1b2c23d80c9093a 0xcc620882eb05da 0x21a24b6c0350191) (w 0x2a52ac2eb05da 0x60426a43318662 0x7c00a82e894af 0x296e21b897494b3)) (q (w 0xcc452d845b0ebd 0xe2c083400b8016 0x295406443318946 0x29762cd840294b7) (w 0x297e17882eb10d5 0x15f2530c1cb028d 0xbc41778a638b62 0x3dc01880c894cb))) (q (q (w 0x21a643480c894cf 0x7ec534c2c905c1 0x1762536c09714d7 0xedc2514a6f94ca) (w 0x10041c6840294e3 0x1fbe20787ee94e7 0x31a53ac4630815 0x16542d34a7780d6)) (q (w 0xfbc1b583f094f3 0x29f651d876294f7 0x169a53fc20f05c9 0x29e2540c59509ca) (w 0x115c1fa4a8389c2 0x2a1622f849e88af 0x1b2c23d8a3f0ec5 0x104c005832707fe)))) (q (q (q (w 0x28fe19183fe8d97 0x152a365c6cb0ed5 0x136426981690726 0x103c2fc85a6950f) (w 0x104c2014a898b2e 0x2a2e2c683270b2e 0x103c1ff8a89150d 0x1dfa544c597064e)) (q (w 0x1d7c2f98a8d9476 0x165c20183d10b4e 0x2a4629284c0951f 0xffa547c413151d) (w 0x1d8c5478413150e 0x1dac1938a8b1512 0x1b2e2cb800b0d96 0x1dda543c22d146d))) (q (q (w 0xc8c2034a8b948e 0x6dc00382ae951f 0xb94171895d051a 0x1e164876f0dda) (w 0xa361e8840d101d 0x27ea003c5c5000d 0xa343af8975091a 0x1b2c24285fd000e)) (q (w 0xa343bf40078e92 0x29ec216801a8d97 0x11b41ff83ef0646 0x10341e887710fea) (w 0x16242ee46cb8d96 0x1ccc1168a6e9527 0x1ddc52685e10576 0x1dfc4ba8437148e)))))) (q (q (q (q (q (w 0x2c365875f1476 0x123a003c0070e92 0x24742f0400b8732 0x1d8c2088a5a8d97) (w 0x1dfa003c00712eb 0x129423685f70fea 0xf541f74a4d893a 0x296600d8a5894df)) (q (w 0x29624e8c52513a1 0x11e451f4a598ee2 0x2a5e0e88536952b 0x2932414c4751051) (w 0x10444fb8437149e 0x11e452c4a4d8e92 0x293e527849d08ea 0x1cc355821514d1))) (q (q (w 0x3c4079829f149e 0x104400389f7086e 0x27de52687770e92 0xfd4078836f149d) (w 0x10444fb845b000e 0x293622f849c93ef 0x1562445c2ab1115 0x14da527c215075e)) (q (w 0x113c21a4a99839e 0x2a761eb84009537 0x280254fc4e90b59 0x8442ac4aa1850a) (w 0x2a96154824c9547 0x104c553c2850b59 0x32a554c59709d2 0x1cc0504aab8506)))) (q (q (q (w 0x1bb44bd4aad877e 0x103452d476f8ede 0x19403482e892f7 0x25ec1f2875e955f) (w 0x2ac617582ef086e 0x29f2559c16d09a9 0x25ec3af4a7d93ee 0x3ca53ec77f14fa)) (q (w 0x1dba55acab1000e 0x297c084876f836a 0x75417182e1049a 0x1bc452185bb056a) (w 0x29f44fb87630ee2 0x1d24164854f045a 0x1d8c5458ab5053e 0xaec0794a8b93ee))) (q (q (w 0x1e53e8ab1000e 0x201a545ca8b0e66 0x2a2c3b34ab5881a 0x75c0b9876e9517) (w 0xb2443e810905c2 0x16ec14f824d1496 0x8b45218a650bbe 0x27dc3b180070e66)) (q (w 0x1ddc2928ab10e92 0x1d8c5238a7d1516 0x9fc2d6400793ee 0x1dbe16082768e93) (w 0x291c3bb85251519 0x290e11f827293ef 0x16342618a61097d 0x298642f85de9497))))) (q (q (q (q (w 0x28f24fbc9f70ebd 0x27dc3b14a3d885e 0x296c25f8411081a 0x10443b149f78956) (w 0x137c523c777148e 0x20024fbca5b13ee 0x167c13b4a658bee 0x27de4fb876a94fb)) (q (w 0x1c6a545c1630ed5 0x9ec13e873314be 0x2962558c007151b 0xe341fa842b08ca) (w 0x167c1e884010806 0x120a52cc40d000e 0x206c3994ab78856 0x1c51d8a5f0efe))) (q (q (w 0x2a2c38d4ab98ebe 0x31a545c0071572 0x1c6c139823f155e 0x29640038ab91516) (w 0x1d9c55880070b3e 0x1541944a5993ee 0x2abe154871c9517 0x33a1f6c45907d9)) (q (w 0x295452f871b04fa 0x10444fb8767000e 0x9ca3b1ca590ec6 0x47c12e4a5582c6) (w 0x1d9c17882eb096e 0x1ccc13d823713ee 0x285a3b1c0070ec6 0x27de2cf804d009e)))) (q (q (q (w 0x1272470c59f11c1 0x4ec12e4a5988da 0x1c5468a3c94bf 0x19063208158951b) (w 0xec0e4c1c9028d 0x137c14f84c101ee 0x14943b582e70956 0x296c4fd8a47091a)) (q (w 0xf9421b827d0ec6 0x28ec3bf827b05d6 0x2a343b3897b0ebe 0x1c4ba82ef147a) (w 0xe40a384c0948f 0x28425584df00e2 0x3144fd83990ed6 0x1ddc29281fb0ec6))) (q (q (w 0x1aac51d877f0422 0x9f438d8a47041e 0x1d7c4ba8a8d0ece 0x1c51e827b12f6) (w 0x7c34146ab94b6 0x1d7e3c5801b002a 0xffc200832713d1 0x1f43fb47638b36)) (q (w 0x1cc0784777864e 0x23d24bac45f0fef 0x135247ac59f09d6 0x107419f497b8b36) (w 0x167443949e986c2 0xb34167880290e7 0x28f601d814693f7 0x1304523c4bf038e))))))) (q (q (q (q (q (q (w 0x1d86255876094b7 0x2732546c1090d3d 0x184a558c1b1056a 0x22ca55cc0b90176) (w 0xf5c4144abb8882 0xa440d84829889a 0x17742ec81cf157b 0x2b0620883fe957f)) (q (w 0xafa3b0c4e30ec1 0x2a92561c19f0352 0x32a562c10f0226 0x21343744ac784fe) (w 0x104c0898111158e 0x29dc4bf86e09593 0x2b2e06386a100b2 0x2b36350806b0dc1))) (q (q (w 0x17fa4b2c50b12c9 0x43415b4acf89de 0x8444a04ad18e0e 0x105c1f84ad38dc2) (w 0x2b5e21b884095ab 0x43c56cc301096d 0x137c3804adb822a 0x56c169826e95bb)) (q (w 0x9e411b825b15a2 0x59c47f4ad18d82 0x444217817a95bf 0x9ec56886e1021e) (w 0x44c088884c95a3 0x2b8e2fa8a0095c3 0x2b465688ae10dd1 0x19c2570c4591569)))) (q (q (q (w 0x54572c01b003e 0x142c14f85de95cf 0x12542ad82e7086e 0xec610a83b10212) (w 0xcba3bbc0630eed 0x10dc2474ae986be 0xf3e33083ce95d7 0x2b9a500c2831401)) (q (w 0x2bb6383847f0902 0x29da577c58504b9 0x107c1e74af18502 0x2bce03280c6879f) (w 0x1b9257ac17b0dc1 0x23aa562cad1158a 0x14d2475c59509ca 0xe9a29ac37303a2))) (q (q (w 0x44c12843a7887e 0x2bde56886e5021e 0x44c126829f1221 0x2be656886e5021e) (w 0x7123a4c5990e91 0xe1c2524afb8432 0x2bfe20a80ca95fb 0xa72580c59d15bd)) (q (w 0x58c1944b03847a 0x10dc2054b05871a 0x203e1e8880e960f 0x2c2628682a91089) (w 0x2b92576caed0d81 0x1c1c230847514ce 0x2b9e3838ae695cb 0x2b9240ec29f1039))))) (q (q (q (q (w 0x100423084790d96 0xa7c57c857f0b12 0x2b44372810f049a 0xf8c1e74ae58226) (w 0xcbc2be853d06ba 0x11b418d85eb091e 0x16242d884010806 0x45400481130afe)) (q (w 0x261d587050dda 0xffc064831b1135 0x177421b848f08da 0x2b9437c83ab0012) (w 0x44c128824d053e 0x2656886e5021e 0x32c02c827d15e9 0x1ba408781110192))) (q (q (w 0xf3a376ca33079f 0xc521e7c6ed0592 0x1c1623486ed8076 0x226e2f084c1097e) (w 0xfdc0d885bf10e5 0x155429d84d315be 0x12ac44d850b0a66 0x1c1c086859f0e02)) (q (w 0x1be41d58adb0dfa 0x44c126829f0822 0xf3c20686f5021e 0x226a086cad10dca) (w 0x142c2ed83f78b0e 0x1ba451982d90ab6 0x44c126829f021a 0x1bd456d86fd021e)))) (q (q (q (w 0x104437c83ab081a 0x1c3456886e5079e 0xa7c1fb8916821b 0x1bf40868525049a) (w 0xf3c20686f515b6 0x2b44372810f0226 0x14ac1dd856e821b 0x103456d86f485b3)) (q (w 0x43427186fd0012 0x26380870d15a6 0x176a1e7c45d0d95 0xa7c2c4891712ca) (w 0x43c089824d0802 0xfde0048ad10dca 0xfde1fb859b0e01 0x43456d8add0df9))) (q (q (w 0xfdc20686f50012 0xfde1e084a2821b 0x434004881915d9 0x43c389824d053e) (w 0x2b140898ad10dca 0x2456486008013 0xf8453185de821b 0x45608a8113086e)) (q (w 0x218c040807315cd 0xe64360809f0142 0x7ec16f86a1092a 0x1b844bf817900be) (w 0x1ba437c827d018a 0xa7c08a8111109a 0x1494089810f049a 0x1b9457b8adb0dfa)))))) (q (q (q (q (q (w 0x1bd4208810d15a2 0xeb456546a1881a 0x250456646c1892a 0x1b0416f8109018e) (w 0xa7c08a86f90d42 0x1494089810f049a 0x1b9457b8adb0dfa 0x1bd4208810d15a2)) (q (w 0x2b242fe410d881a 0x26208810d0012 0x8fc2008b0504e5 0x1a433883d911ee) (w 0x167c13e80cd13ee 0x44c088884d0dd2 0x24064410d8012 0x434370897f00b2))) (q (q (w 0x43617884a88013 0x19a2087c2f10ccd 0xbc4335411185e2 0x4561b98a968227) (w 0x1fba178c59507f5 0x165451a43fb8b2e 0x199e2cf8a268953 0x297a334c4fb13d1)) (q (w 0x9f4579466b8502 0x1a8622289828ce3 0x2872360c59f142d 0x13ec4a546cb802e) (w 0x1b962bf87808dc3 0x135e26b858109b5 0x26a226dc23b0cd5 0x11141ab458186b2)))) (q (q (q (w 0x19ae09287fa86af 0x216455c894907c9 0xcd41d1839b00b6 0x1ba600480bb065e) (w 0x1bd621c843f067d 0x1c74449881d1101 0x14d629a80f68df3 0x4ac12846fd8bc2)) (q (w 0x16f422a880c8257 0xfc40a5825c8e03 0xa0c2d585830b0a 0xdac376414b882e) (w 0xfa455c86f48e0f 0x992386c0091126 0xc5a389c2890516 0x268225ec03b097a))) (q (q (w 0xae42f047818f4a 0x198c08642b98a5a 0x111445183e4821b 0x180c30b80bc8fdf) (w 0xeb435d481d8012 0x6f429048738756 0x226e2bb84b70966 0x177a451cafd093d)) (q (w 0x117c25048f788c2 0x123a4a0c3bb122f 0x15624a4c41f0846 0x28aa4a5c1d703be) (w 0x10241f649658ae6 0x15640dc86e087db 0xaac2e744098aaa 0x7cc0e68abc92ff))))) (q (q (q (q (w 0x40c08080f101e6 0x99402380c0839b 0x13c1ff41f384ce 0x268623d87629307) (w 0x200a4d4c01d0022 0x12dc25a835f0a22 0x1f5c2f649e98012 0xef41db801493ef)) (q (w 0x124c1ac8490942f 0x165c2f985a6943b 0x227e004889e9457 0x1cd24afc00912bd) (w 0x2430147358012 0x36004800c8c07 0x2162303c0090c0d 0x2430948598012))) (q (q (w 0x182600486088c27 0x193a307c0090c1d 0x24328464f8012 0x192e004864a8ca3) (w 0x191a306c0090c19 0x240ce46478012 0x272600489c8833b 0x2712401c0091005)) (q (w 0x2415749c58012 0x25f6004897c855f 0x2ae24fdc00913f5 0xbfc25940098012) (w 0x190c0ab42ff9006 0x9f43ae4a338c1e 0x100c1c68ab6946b 0x1f563ea827294bf)))) (q (q (q (w 0x12ac0b184e309a9 0x2a5e1d686be94c7 0x2ae6097860f0c75 0x1a7255ec3ab0ab1) (w 0x1e6400f80150036 0x2b26309833e958b 0xf64565c59f0801 0x2b460928250959b)) (q (w 0x3da569c58b0bb1 0x22920e7c1d1039e 0x9ec49341d18232 0x249e4c180c8914b) (w 0x111e3248673088d 0x19ce3b1832907fd 0x934127802b1571 0x17ac1bd85549573))) (q (q (w 0x4a41264adb8a7a 0x2b7e052881c95bb 0x1272572c1db0a85 0x2b22573c37106ce) (w 0x167452a4ac985fa 0x24260a6890894ab 0x176a576c16309b9 0x1352579c5030a12)) (q (w 0x16745314af5829a 0x11042f087c095ef 0x1e9257cc503086e 0xbec4fc4afd898e) (w 0x1db62ce876c93f3 0x295a582c12502fd 0x62628385050312 0x295e26a805509a5))))))))) (q (q (q (q (q (q (q (q (w 0x1f02585c5070a0a 0x47c47c4b0d95e6 0x141c281817f0672 0x2c4623580f6961f) (w 0x94a589c5151005 0x167c2c94b15824a 0x8dc283850907a2 0x2c6623d86d8962f)) (q (w 0x1f0258dc59d04ed 0x17c58247c98f92 0xd341a384df0f02 0x28f425f4b1d86a2) (w 0x140c0d28b1f8982 0x2e43c54b218a0e 0x202640486569647 0x41a592c053020d))) (q (q (w 0x177c3e04b2780a2 0xc043d24b29886e 0xb8414f825e9657 0x1b6423d849c965b) (w 0x1d0415485cf086e 0x69411482270782 0x1f0413d85b30356 0x140c1e085650bee)) (q (w 0x5b40d282270452 0x141c26a81ab1616 0x210c0be4b2f8a0a 0x141c26a814d165e) (w 0x166c282872903f6 0xc0457e48438822 0x97257ec50305f6 0x2cbe3a0823704f6)))) (q (q (q (w 0x216430983e90172 0xe8c4a7839b067e 0x10343c58afd065e 0x5e402d805d023e) (w 0xc6c3b884f902fa 0x210c3cc872903f6 0x6ac585816d029a 0x166c282850709aa)) (q (w 0x2cc62cd84d29087 0x2aca599c5070a0a 0x6ac282859b064e 0x1e92559cb330a0e) (w 0x9ec3a081251642 0x5f40bc8059019e 0x2ccc421872903f6 0x2acc2ce84d5029a))) (q (q (w 0x2da421c5050a0e 0x8fc53e88e991d2 0x32403382f507b2 0x6ac0d282270e16) (w 0x89e1938843099a 0x2be43a082bb0f81 0x21641f2870d0882 0x16c02e83a30736)) (q (w 0x1e2c1808335065e 0x89c2088799081a 0x1ca43b884f90636 0x210c26f87a50ac6) (w 0x89e0d581a50452 0x5e408f8125165d 0x13740a687a503f6 0x16742838505044e))))) (q (q (q (q (w 0x6ac0d2822909be 0x2c32113c7291086 0x2652386c29f0552 0x8d451b40a98152) (w 0x1be415487c09567 0x11043cc4af98e3a 0x203406487c10822 0x210c2b18509086e)) (q (w 0x22540d581a50452 0x5340bc81250e82 0x141402c859b09ba 0x89c3ab81fb0a0e) (w 0x8a442184df0f4a 0x225639481ab034a 0x1d042c282c91659 0x53408f812509ba))) (q (q (w 0x141444a817d02fe 0x89c3ab81fb0a0e 0x210c26f87a50e52 0x22560d581a50452) (w 0xfa440e8adf1565 0xcd402d805d0ee2 0x89c3ab87290602 0x137c3d288950636)) (q (w 0x210c0d581a50452 0x12dc0ba884c9567 0x2c36180857b0aee 0xcd45868af91565) (w 0x158c18088950636 0x137c3d282270eae 0x6ac0d282291086 0x29ac3ab48958e52)))) (q (q (q (w 0x10342004ab3844e 0x2be62cd846d07a2 0x2bcc3e082c90f96 0x22543c58ab3053e) (w 0x210c2b182270eae 0x89e0d581a50452 0x13540b187ff0ead 0x141411381fb0b36)) (q (w 0x2bf419742298a0e 0x166c0c484d30636 0x141c28282290916 0xc6c45a4189844e) (w 0x141c282859b09ba 0x6143d287b90756 0x1e2c0c484e309ce 0x6163cc822715f2))) (q (q (w 0x10dc28685d90f81 0xeac300848f0ab6 0x138c27387a50f72 0x7ec281850909d2) (w 0x6260c28799044e 0x8a628385050ed9 0x141c282818912f5 0x1db40a688c88edb)) (q (w 0x8a43ab81850592 0x21320c2c189044e 0x60c0c08a691182 0x25ec11381fb029a) (w 0x1f020c0c5070a0a 0xb8414f82a911ee 0x1d040fd85030a12 0x60616481850302)))))) (q (q (q (q (q (w 0x6040c6818f018d 0xf441f64181844e 0x104441284008307 0x16740c68163030a) (w 0x89c0c087570452 0x18fc0dd8646830b 0x16e40ab89e90313 0x11c29e853f0ae2)) (q (w 0x29a44c685f10fe6 0x13e416488c90fb2 0x11b40b881fb0ee2 0x1ee427187a5030a) (w 0x33a1f6c22709ce 0x1d5c114818f031a 0x61411383f90302 0x14142ce8aec8303))) (q (q (w 0xfb426b418d8a0e 0x89c0c687570a0a 0x63c0a68856831f 0x11b4113818d0eae) (w 0x6063d78181030a 0x142414f82a90f91 0xac09641858a06 0x6ec0df84b4831b)) (q (w 0x89e14080c6831f 0x8a615082a70ca1 0x197a005c4370015 0xb5c13b43ed8c26) (w 0x6ac566823f08f6 0x200a16bc59f035e 0x181c3fc44b58556 0x172a3e4c2350edb)))) (q (q (q (w 0x12923fcc5b5087a 0x2824064445988b2 0xa7c12d48438806 0x1354585816c90af) (w 0xbc43cc48958b2a 0x141444a48c18f5e 0xa143d785070356 0xbc43d7489584fe)) (q (w 0x141c20c88c093d3 0x225644a85af0a0a 0x141444a85f51181 0x14144f448c18a0e) (w 0x16543d749e98a0e 0x23bc58487409413 0x17e43dc84191412 0x23043e089e90f32))) (q (q (w 0x2a9c5904895912a 0x282447788950f4a 0x22564f487990832 0x123a460c11f04a5) (w 0x27542f749e98756 0x2a9e03586b89413 0x2ace44a84e50f5d 0x200a576c2d51649)) (q (w 0x32a579c5110a1e 0x10640654afd8826 0x2c2e02983289613 0x1ee4586c21105c1) (w 0x1d04164870d1566 0xa1414187570e52 0x225457e85a504fe 0x225618083e88e1b))))) (q (q (q (q (w 0x12ca559c44113c1 0x21b24fec4b713fa 0x10f44e54b2d8112 0x1a1a599c301165f) (w 0x183c4e24b358c1a 0x19b633683b2966f 0xe8c19c835d0929 0x2cee16289ae9673)) (q (w 0x140c28482bb11ed 0x2cfe2a887f0967b 0x2d061bd853d0ab1 0x2d0e32581530c11) (w 0x172a5a2c2110ab5 0x17325a3c5b5083a 0x2d2640185b7054a 0xb845a5c29f11ed))) (q (q (w 0x2d3e0db8802969b 0xb825a8c16304dd 0x2d561558b538416 0x2d5e33086750891) (w 0xa3a5acc3610aa9 0x18b42dd822f01a6 0x1dc427c86611006 0x18b61ae8b5681a7)) (q (w 0x402330c43f0929 0x13125adc09701d2 0x18fa5aec5070a06 0xd642aa4b5f8c8e) (w 0xcba5b0c5130b96 0x166c3d74b6386fe 0x2d8e1bd8b6296cb 0x193a5afcb5f02ad)))) (q (q (q (w 0x41a5b3c2cb058a 0x2cf43e04b6991ba 0x2dae20880ca967b 0x19c0644b6d84f6) (w 0x128c3b183c716df 0x1c2c2a785fb0f5e 0x1c342e2834d068e 0x1c2e20887f508da)) (q (w 0x16426f8b2b0669 0x5b43c580c909aa 0x1ebc2cd83271226 0x141c0d5850502e2) (w 0x1fd423683ff0636 0x1d5c38587b90822 0x32a385cb3d16da 0x104438587290502))) (q (q (w 0x5344bd87ae8e17 0x14143d284f710ee 0x153c394870d0a0e 0x2cf6478817c92f7) (w 0x8fc1088277029a 0x83c58e87ae96db 0x159c2b583c10d72 0x60428185050bee)) (q (w 0x1ca427387ae96e3 0x14142fb8b710ace 0x1c2c3a081810a06 0x85455380c896e3) (w 0x2db2553cb4b14d2 0x167c20882d704da 0x25ea16bc27d0e52 0x324019803516ba))))))) (q (q (q (q (q (q (w 0x1ca410884110cae 0x11ec5928ac092f7 0x2d345a5c2c10db2 0x1ca410882d712f6) (w 0x1d04281850904fa 0xb5e20880cb0e16 0x2c7402f8b0f09e5 0x13ce3868729041e)) (q (w 0x1ae4279827d16d5 0x159c2b583990782 0x141416b87b90bee 0x1c2c3a081810a06) (w 0x140c2848aa685af 0xa1c06544f38822 0x1d5c386841109e6 0x1ee216bc70b05ae))) (q (q (w 0x1e643e082d716e2 0x53458d87ae85af 0x13ce17082c102fa 0x1eba4bdc0610191) (w 0x2b941704aa796a2 0x83c1704b1b8bda 0x2d2c35c8729163b 0x195c2fd83c104fa)) (q (w 0x2b3424f849d0196 0xafc2088a671632 0x10dc0d281af0b8a 0x1c2c3a082a91082) (w 0xafe16b870d0f32 0x19a40238009088d 0x99c2f68383083a 0xb2443e87f5107a)))) (q (q (q (w 0xd8415f8757045a 0x16cc15485cd1082 0x1d043b884f905ae 0x1c7215fc7990e16) (w 0x9f455342d78602 0x19a603480c6888f 0xafc0848af10d71 0xea622183a88e17)) (q (w 0x1e66170817310cd 0xb8c108870b0e51 0x195a385c7b905c2 0x1340338aa7928e) (w 0x42406386d90d72 0x206c3e04af1857e 0xb0457882e29633 0x8dc13d827504e6))) (q (q (w 0x252419f4b4b8b3e 0x17941b081110afa 0x2af4247855b0a7a 0x13e412681250756) (w 0x18224a4c2bf0ee2 0x5340bc812300b6 0x8ac118827709e6 0x13e4328864b1292)) (q (w 0x844160859f0ee2 0xb2c5a58741131a 0x5e411589b889e7 0x4842794949849a) (w 0xb042cf82111292 0x195a279cb4b0e82 0x9bc11f81610cd2 0x13cc394827d04e2))))) (q (q (q (q (w 0x13ce3dc82c10b3e 0x324304840d1645 0x26e63b8805900b6 0x2c84591c4df0f5d) (w 0x13cc5a6c1250f4a 0x2d463948b4b0e82 0xb741038991113d 0x2d4412689490aea)) (q (w 0x153c160859f09f2 0x2d2c3a082bf09e6 0x111e16084470e52 0x1ee44138b4d0499) (w 0x1d0422382e10422 0x1ae2279c7291696 0xafc171810914ee 0x111e22384f304fa))) (q (q (w 0x1a5c18d899715c9 0x5340bb865109ba 0x166c464898d0be2 0xb2428384f90a0a) (w 0x1ebc0fe8207057e 0xb24385854f05c2 0x9320bbc4470eae 0x8b4170886702e6)) (q (w 0xb240bb874109e7 0x18920bbc4470eae 0xac006c1f3001a 0x219c1268047014a) (w 0x1d04116883d0fba 0x42435c806b044e 0xb2415f877105c6 0x1d5c0bb8729044f)))) (q (q (q (w 0x137c3d24177888e 0xcd444483010f72 0x166c26e84d50636 0x141c282814d0f5e) (w 0x2cac19c4447857e 0x1ae432b83ad09b6 0x164034806b00ca 0x110458c4625857e)) (q (w 0x1e2c1398af10922 0x167c58b823704f6 0x11041574697857e 0xb9424881b703fa) (w 0x1c2e39482bf09f2 0x1bc07b800b0141 0x1b644a3800b8cae 0x166c26e86b9064e))) (q (q (w 0x111c3d7805900be 0x6042838505029a 0x1ca415f8177053e 0x16c02e876c9113) (w 0x8d438582df02fa 0x222413582650e26 0xb2439481770ee2 0x1a5e3a086970eae)) (q (w 0x1ae401a8061154d 0x124408480c90db2 0x103414d8ab5086e 0x1d0415f86970f16) (w 0x21e45598b288d2f 0xc5c14d878b0602 0xafc28183470a12 0x294c13081390f4a)))))) (q (q (q (q (q (w 0x1a5c1408177053e 0xf244b046978e82 0x25f2385c5030a12 0x5340bc88bb03fa) (w 0x1ba421f831b09ba 0x1ebc2bb86ef07ca 0x494180886b0972 0x1dc428384f90a0a)) (q (w 0x2c8c3dc4505857e 0x177c21b848f0756 0xa7c28185091642 0x2d9428246e9857e) (w 0xa9c12286e90f4a 0x1e2c15487c10542 0x1ca434b8177030a 0x9bc0b088088a0b))) (q (q (w 0x8fc47446e984fa 0x1ba40d5865707b2 0x9f433486710b3e 0x19c618183ea8cd3) (w 0x3cc30384370176 0x1b6406080d70c42 0x21b2374c0a30ee2 0x1ae403e805707f2)) (q (w 0xafc0d581090db2 0xe6c0eb88028ddf 0x124c50e82e50872 0xafc3b884f90922) (w 0x324377800a8edb 0x42437486b900d6 0x1f740a680470eda 0x19a43ab82c910ce)))) (q (q (q (w 0xa84153829f0302 0xafc0bb81850f16 0x156a005c5050d2e 0x215c1714177837e) (w 0x9d413982c115e2 0x6162cf823704f6 0x2d72282c9470db1 0x22441f587a505f6)) (q (w 0x99c132804715be 0x1d043b8822b04aa 0x1a5e18087e884ab 0x5143d2876d9126) (w 0x8c12a825f023e 0x140c3a085df086e 0xc9c3d742558a12 0x2c23684070f5f))) (q (q (w 0x207456f894c8fd3 0x1c2c404c3e50606 0x177c21b87710792 0x1fa2385c5090a06) (w 0xfc38587e996ca 0xb2428282550cae 0x17c35c42558e82 0x3dc132806f088e)) (q (w 0x141c28485930456 0x224c0a287a48e17 0x215e2c883c904be 0xb2442b8b650e15) (w 0xd1c1ee835108d6 0x9543e08441090a 0x1ca43a081850eae 0x20241f3470b857e))))) (q (q (q (q (w 0xf243f448098ee2 0x1c2c32b803f1012 0x1f0422082c90a0a 0x1d040c2875704aa) (w 0x11c1324255857e 0x22c42ba87d71012 0x122415d87c10b9e 0xafc005829f05c6)) (q (w 0x111a282c2c90e82 0x17459b442f885e 0x5e4119823500b6 0x47c217826502f6) (w 0xb243b884f904c2 0x6143ab850504aa 0x24ea0c2c7290e82 0x192c17d8b0f1372))) (q (q (w 0x494090803d0f4a 0x95616e8949023e 0x10dc1cc849505b6 0x19c03780f70142) (w 0x6ac32b80890046 0xb140c084f9069a 0x41c08180d70596 0x167c23682c10db2)) (q (w 0x101a223c2bf0016 0x2c94282ca7d0b22 0x167c23686d9164e 0x81c401470b8016) (w 0x13e4244843f05ce 0x1dc615f800b0ee2 0xe643b882550929 0x19c037829f0142)))) (q (q (q (w 0x195c04484470046 0x40c08380d70e16 0x11c416282cb0db2 0xd340d582c108de) (w 0x2c236818109f2 0x236212ac59f057e 0xc4c01e444787b2 0x176c2b08b210292)) (q (w 0x1bc03380a10786 0xd341a38509034a 0xafc24281810a06 0x29fa0a4c4470cae) (w 0x52458845098212 0xd1c223865700de 0x52615f848506a2 0x31c13687af00ad))) (q (q (w 0x524030807d0e16 0x1ae436c824507ba 0x1ca40c282550a12 0x2e40694149857e) (w 0xf241f283e705fa 0xca4203846f08e2 0xafc005846d069a 0xc545ae40d38b3e)) (q (w 0x137c069800f028e 0x1ee416b87a51642 0x1224108820703fa 0x52414f82e305c2) (w 0x2c1a381a504aa 0x91415f83dd0e52 0x10bc43340d3830a 0x34c3ab82870592)))))))) (q (q (q (q (q (q (q (w 0x34e3868185048a 0xf442068b650801 0x2c23680d30f16 0xa0431280c681a7) (w 0x19a4069414981a6 0x13b409e84c0830b 0x29220d2c5070a06 0x95644988910aee)) (q (w 0xf0c0d287a50602 0x1bc07b80a1086e 0x12140c0834d068e 0x2cb4034829f057e) (w 0x11b41a681ab0cae 0x11c14f86e90016 0x1b6416487dd10ce 0x34c0c28757044e))) (q (q (w 0x4ba0c0c1490e82 0x2e41f487fb0602 0x18d40f98003015e 0x75c323860d0c42) (w 0x19406486ef05ca 0x1f74433814d0302 0xb2411682a70542 0x1d040c28757044e)) (q (w 0x34c0b884f90292 0x2bb41a68328815f 0xffc200859b0db2 0x1e2c1e8840d11c2) (w 0x11b40d781ab015e 0x2ec304400b8016 0xc1c4c783e4815f 0x17dc23088b881a7)))) (q (q (q (w 0x606210857c8293 0x11220c2c3810fd9 0xdfc0c241a5867a 0x6ae2b885ec830b) (w 0x17320d7c5b50b9d 0xb043f841d78a32 0x177c2d885ea844f 0xafe2db85cc84db)) (q (w 0x17b2183c5550f6d 0x14044ff433d8592 0xaac0eb434789f6 0xd3613d881a83af) (w 0xafa1a8c83509ad 0x84432a42bf8546 0x1126320864a885f 0x267a27cc16b09b1))) (q (q (w 0xac0bf4503804a 0x9ec3ae4507804a 0x1f403080568c43 0x140427f857c8c4b) (w 0x13ec43d87be8c83 0x48415382528cab 0xe042dc833e8caf 0x5fa334c5f10bde)) (q (w 0x1aac56f46b98372 0x17c2374c0490db3 0xc0437c46ef8a7e 0x1c2e166898a8df3) (w 0x17ba386c07d00ad 0x1992394c5bb0512 0x1e4a3a0c445087a 0xcec0d2475788c2))))) (q (q (q (q (w 0x1dc623086de834b 0x48e05d81230ff5 0x17dc14f88c11269 0x2d5a3c5c52514ca) (w 0xdc0e447a5890e 0x1ce42fb87428393 0x1ee626f84be8f5f 0x1ee23e0c533028d)) (q (w 0x10143a187b98956 0x6c2202c73b0e7a 0x2c41841b18016 0x1a8e00586a28fd3) (w 0xad229cc00b0a71 0x2c15b42b58016 0x2026005885c856f 0x204a267c00b099d))) (q (q (w 0x2c43848138016 0x5600580149037 0x7a00dc00b0035 0x2c4da401f8016) (w 0x20d600589d29063 0x2ac242bc00b157d 0x2c50b485d8016 0x73600581cc90e3)) (q (w 0xcba005c00b03a1 0x1aac40e41d186b2 0x5e40de813086b3 0x207600a86ac8263) (w 0x193a086c10d0af9 0x7c34c4889858e 0x151c0fc48b9802a 0x1a120fcc167043a)))) (q (q (q (w 0x6c34d48c1803e 0x207249ac015003e 0x252600f881d8036 0x13b409b85290981) (w 0x46c08b825c929b 0x5400f867e92c3 0x262e037803c92fb 0x23024c7c5750499)) (q (w 0xb82460c0150036 0x265e1268ab9036a 0x267e15082a70c9d 0x17824dac5330bb5) (w 0x86404b49b9856a 0x285e03f809693a7 0x287610d82210361 0x1c4524c0d90361))) (q (q (w 0x294e15a80f701e6 0xb4616982d10361 0x29de0ae808300ad 0x73253fc1c70bc1) (w 0xa9c56e4aa781ae 0x2afe11f8a549563 0x22e24bec01b12f9 0x24540d848b98036)) (q (w 0x142c25c4915856a 0x2b261818ac895bb 0x17b2316c2eb0c59 0x745534adf8a7e) (w 0x1d8447d8a62954f 0x2bdc39e47618b3a 0x154c1704a638a76 0x17344468b670bda)))))) (q (q (q (q (q (w 0x1282572c5b30552 0x6c2576c5f7076a 0xb8244bc2d1112e 0x14fc2ab4af192e6) (w 0x2c4615a80f6961f 0x135258bc1bb025d 0x17d44884b1991f6 0x2c8609b88c69223)) (q (w 0x1d2a591c54709a9 0x4244544b25889e 0x17dc1e084a49153 0x258e03189628783) (w 0x281a593c2bb04c1 0x7b40d84b298bee 0x2cb629981b09657 0x1a125a5c1e9020d))) (q (q (w 0x14da5a6c06900ca 0x2d4626184c106da 0x17625aec2b704c1 0x1d963b2891d923a) (w 0x2d962f6853b09a9 0x258a54fc595153d 0x144c5894963843e 0x113c22f801e9627)) (q (w 0x28ce4a58a3296db 0x127a404c3151011 0x117c5924b7188c2 0x113c5b6881c964b) (w 0x6c40058b22903b 0x113422e894896e7 0x2bc61658af096eb 0x2862587c203161d)))) (q (q (q (w 0x14f44014a198212 0x111421e880296ef 0x2dee59a851e96f3 0x9da5bec27d018d) (w 0xeec2524b7f85a6 0x2e0e06d80f09703 0x1da24edc10913b5 0xa9c09747698212)) (q (w 0x6c2097c24f04a2 0x22225c2c21f0432 0xa7c07b42c38586 0x237646e82769113) (w 0x2d5a5c3c8fb1451 0x6240ab4b89874a 0x2e2e21f83e68313 0x16a63ca85a90f25))) (q (q (w 0x15241c9839510d9 0x2e3e1d68920971b 0x2e4627284eb0f41 0x51a175c2eb1591) (w 0x1f042614ac9838e 0x2c6426c47c1897e 0xcc623e83309727 0x7125cac52d0361)) (q (w 0x16743ea41c5843a 0x2c0e58181b08fab 0x2e5e2de84550bbd 0x1cf4272841914f1) (w 0x2e6e16881069733 0x16aa510c4df1441 0x1a8a2ccc59904fe 0x9fc0674b9d85a2))))) (q (q (q (q (w 0x2e86307899e973f 0x2dda45dc14f1175 0x16fc5964b778a7e 0x14cc1688b02965b) (w 0x11a42ec4b038bbe 0x53c43e4ba38a62 0x2e9e1178802974b 0xad42ee8b2d0bc1)) (q (w 0x2dfe0b38b7e965b 0x443e0c3150f81 0x14cc53f88c69753 0x2eae2f4855894ff) (w 0x1fca5d6c99f05c1 0x1d9424f85b108da 0x2ebe1088abc8ecb 0x9325d8c203133d))) (q (q (w 0xb6c2484bb38242 0x32402c817e976b 0x2dfe2ce8b7e976f 0x5f2072c43101c9) (w 0x1034470443180b6 0xb662fb82d891c3 0x21624e3c59d138d 0x166c4ee42ef85de)) (q (w 0x10162e2840490b3 0x2bca4eec4fb1625 0x258440d4af389f6 0x2c4e16689ae9037) (w 0x227a176c2ed0cd1 0xaec40246699312 0xbb64c482ec900b 0x2e5244fc2b51605)))) (q (q (q (w 0xad42ee85e10b7e 0x15fc2c582768b7f 0xb4449188969607 0x2e5606d81029247) (w 0x21b25dcc1a910b9 0x17cc5404b4b9696 0x82c10186509777 0x22ae16d88aa977b)) (q (w 0x28825dfc3630629 0x10d2523c4ab148e 0x254c0d840e381c6 0x7d43b044358576) (w 0x66c1508ab88ec3 0x56602181588337 0x137c2928a4714c9 0xad429685de92a7))) (q (q (w 0x2ec4172452d973a 0x41a55ccb6705c6 0x2ec623e8b9d8102 0x6c244fc1d5113d) (w 0x2dfc15a4bc183d2 0x2f161058b669787 0x215e2c3811d10ad 0xb9a3b0c76115ed)) (q (w 0x2ca5e2c2e3178a 0x6644cf4bc78462 0x29820cccab9178a 0x93a530c29f05be) (w 0x139c3a14ab9845e 0x2c6658c8884978b 0xa9c12981b505cd 0x2f2e153883c9793))))))) (q (q (q (q (q (q (w 0x15fc2c385b116c9 0x2f36107817e96cb 0xd4c00d801f05e5 0x27125e7c3110616) (w 0x2f4617382e3058a 0x114622884631291 0x118e12681210c95 0x1aac3018617017d)) (q (w 0x85435240bf814a 0x9f455f42158422 0x2f4e03e8098957f 0x1c725eac0690191) (w 0x19444df46058c0a 0x2a7e1428a9e937f 0x23e25ebc125176d 0x52c2d748f98a16))) (q (q (w 0x16be26f8a468297 0xa0c0a54a478a4a 0xc1425b414b882e 0xc9426e4bd9824e) (w 0x1a92192c54902d2 0x15342b54bdb8136 0xae615c84348a9b 0x2f3221ac1fd05c9)) (q (w 0xb2c21a456b80be 0x87610e81b0886b 0xb0416482770e9d 0x2f762c485da979b) (w 0x284a192c32512f9 0x1840634a1380ce 0x174182885a97bf 0x10be21787b6860b)))) (q (q (q (w 0x150e2f581e30a85 0x13d25f0c5730fa6 0x47c26284c70956 0x156c0bf82fb0a16) (w 0x131e109805f1242 0x2df2490c27b1035 0x13f41834b7d80d6 0xd8c25f430789f6)) (q (w 0x2f961e18be386ce 0xb820cdc22f0335 0x175c52d4be78596 0x85c306865294b7) (w 0x7e60fc8a52842f 0x256c42d46538dba 0x1c624adc3ab0422 0x10b42354be98592))) (q (q (w 0x1edc1d5830697d7 0x2fb62098748860f 0x1cfa5f7c12515b1 0x140427d827b13fe) (w 0x1cfc113827497e3 0x2fc42cf84fd068e 0x11a400a42278f7e 0xc8418388630a5a)) (q (w 0x19f42c5870902ce 0x9c411f826f00aa 0xe4408343478b3e 0x1e5c36b83471516) (w 0x11b420084070822 0x9c42c8826f044e 0x140445389890b3e 0x2374083434789fa))))) (q (q (q (q (w 0x17dc1fb85910662 0xcc62cf84111416 0x15f41f3824705cd 0x1adc1e48109041e) (w 0x5419089b7080e 0x1d407b843708d2 0xad444b816f0cfa 0x140438481ef00a2)) (q (w 0x23843c4859f09fe 0x424473405190c6 0x3dc35b829f048f 0x54234807703f2) (w 0x14c1c8867d0652 0x14453e8591080e 0x218c081810701ae 0xb0436b83310f2e))) (q (q (w 0x26242f6842f08da 0x9ec40a827d0e7e 0x14043848227068e 0x1463aa859f09fa) (w 0x24c2029c46d0be1 0xf2420342278a8a 0xd1e42883e68663 0x1f121fbc14f1685)) (q (w 0x147a27fc79f0bf2 0x1540b6452d86be 0x127a02ac4d509a6 0x7d416a444d889a) (w 0x46c08e85928d6f 0x205623d86cc8daf 0xca2428c59f0805 0x60a453c3850036)))) (q (q (q (w 0x6c00f835305e6 0x60e1de88710ebe 0x113246ec47914e1 0x11ec5b8444d88ea) (w 0x24c62bf893e91cf 0x24fe238853d0be1 0x2eca538c6010bc1 0x16244ab4a8b855a)) (q (w 0x25c425a49578afe 0x8fc05b4b439166 0x17e45404b7187b2 0x16244f184029503) (w 0x118448888a3079e 0x17d42078597053e 0xa1433f87750d0a 0x11621e7c6930d02))) (q (q (w 0x237416b86830306 0xf3c582805f0042 0x84434285f5089a 0x103c142867f0eea) (w 0x15ba0c1c6810d26 0x131a16bc4e70bfa 0x1a3429143cf875e 0x138426144598ca2)) (q (w 0x237613f8afc8adf 0x59c35181f50fa9 0xaa417046a3833e 0x278e4fa88029223) (w 0x2ece5f785771129 0xdbc48c84e1062d 0xfd406480f70d5a 0x160c14f845b14ce)))))) (q (q (q (q (q (w 0x1a0a48cc3d50b1a 0x15c42368ad911c2 0x135429d87790be2 0x167413b82c105f2) (w 0xd4a5f7c11b0232 0x46448d4bf1889e 0x13845a8491b823a 0x6842e287750dfe)) (q (w 0x686387811d022e 0x2d462d982c90ef1 0x7434c827f1071 0x135241cc0190026) (w 0x47408c870316a2 0x19fa5a8c8390b2e 0x1c0c27284e90342 0x68600c8013003a))) (q (q (w 0x684373828312c1 0xa0c59341a196a2 0x243434d4961822e 0x2d4600c8013003a) (w 0x12e42b8850f1411 0xa3437b830110d6 0x22ec3b9899f1413 0x1c0c274867f024a)) (q (w 0x1bec3878b510d02 0x1bc45718a150b5a 0xb2420985970e12 0x644b086ad045a) (w 0x2b8e41c801d0026 0x60c4cf8a090df5 0x12b409288bb0ee6 0x8b416487090de2)))) (q (q (q (w 0x1c3c41c89610d5a 0x6400982850cfe 0x2e1c4424183803a 0x7434d81a70232) (w 0x1a6a41cc0190026 0x20e437d85f51506 0x4c20981830dfe 0x1a6a0c1c01d0032)) (q (w 0x1c5457181831776 0x4c00e84130342 0x138458c41838032 0x60e0c187108343) (w 0x2f6241cc5251441 0x26bc05283f70ae2 0x2a1c3fd8ab10ef2 0x1a6411682c910fa))) (q (q (w 0x4c00e812517de 0x14ec38486f10032 0x46408e859b09aa 0x2b640ba856c9177) (w 0x15c41e8884d0dee 0x2d943bc86d70aea 0x136418d84d50592 0x258608e81190b36)) (q (w 0x258434c827b1259 0x1a0433f88bb0dce 0x13640d388fb1072 0x46408e859b09aa) (w 0x64009801d022e 0x258613e892c9177 0x1e9236bc3d10dad 0x224c069832f16c6))))) (q (q (q (q (w 0x15cc36b86f70602 0x2d943bc84250ae2 0x258434c82c90be2 0x23ec41c86811176) (w 0x1c2437881a7022e 0x135429d84d90636 0x7400987150b36 0x1de608c811d0032)) (q (w 0x9dc3d2c2c90d31 0x46c00e82778582 0x166c45dc0190026 0x117c5f848fb8232) (w 0x135429d87f0935f 0x23ec08c811d0b36 0x1b9a3bcc7030ef2 0x23ee14f82a904be))) (q (q (w 0x1f2a0e8c35d03a1 0x1a0c20683d111a6 0x234e00c801d0026 0x1a0c469828d0e29) (w 0x9dc00c801d0026 0x4c00e81190236 0x46c13b48d38032 0x4c381859b0232)) (q (w 0x1bfa504c01d0032 0xe645df88b5098a 0x156c47c832e95c7 0x19fc38782110756) (w 0x4c00e84e309be 0x1c3e08e81170032 0xb9421a81b71391 0x224c246848705c6)))) (q (q (q (w 0x139c345867f1136 0xe6c2c086930cc6 0x1a04180832f0756 0x4c00e88210e1e) (w 0x1c3e38486f10032 0x11745738ae30939 0x104423d8a9d06a6 0x4c38a870f0df6)) (q (w 0xc6c2cd811d022e 0x1fa247cc3dd0642 0x137c26285fb177e 0x47608e81170026) (w 0x2ccc33cc67908e5 0x1fbc573811d0d02 0x282c54e83c906a6 0x6400e86fb0822))) (q (q (w 0xc842cd87090de2 0x171400986c307ba 0x23ec420411d88da 0x1f2c1c1811d0882) (w 0x1b0c47c85b30fe2 0x234c2d081170236 0x1de4381859b1236 0x9dc3f841179412)) (q (w 0x64009811b003a 0x46e264853b0232 0x64009801d1029 0x9de16489f6823b) (w 0x476208811d07fd 0xd4c32c83550c99 0x41c0248395063e 0x69c34c82d50fae)))))))))) (q (q (q (q (w 0x7438486f1035a 0x2e2a024c0190026 0x196432f864d0012 0x69e38486f1063e) (w 0x84437f891f0d25 0x114025817d11a2 0x9ec33f86ad034e 0xf5c024892d12c2)) (q (w 0x1bdc361870f080e 0x208436b857308e2 0x46437285ed0be2 0x132408d811d0df6) (w 0x14ec3bc84cb0e06 0x64009801d022e 0x6608c88ba8027 0x642f8846d0025))) (q (q (w 0x1de438184c90a76 0x1312009c183022e 0x2ec00640198a62 0x7ca006c22d0172) (w 0x2e4057401d879a 0x2be1e683e68093 0xe4408041178172 0xca208cc3ff1406)) (q (w 0x144c3e7411b870a 0x116c1fa411d85fa 0x6862ca81a08307 0x28b20d3c365093d) (w 0x223c53441ad88b6 0x207a16ac5b30592 0xe5636683538822 0x1ab2264c01305ea)))) (q (q (q (w 0x2034331820b175a 0x16c421b843f12be 0x17c42f7848f0a7e 0x1f2c3428821127e) (w 0x104c30086830756 0x101c201846d081a 0xbdc17a82e90cfa 0xd3c1a18349158a)) (q (w 0x1a6a265c54f0026 0x132426585138b36 0x1b0e2cf87a48997 0x1b5e5698bc30bc1) (w 0x110428586850d36 0xeac247855b086e 0x103420986830c02 0x100c236847b158a))) (w 0xb2434c86cd080e 0xd2417a834f0a9e 0xb7400982f70686 0x265c4cb0d86))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1491011),(4,15089819494550180372486),(5,1040433780048076967),(6,25692108916282016646995974),(9,163),(10,119860593524869),(12,9335083949870273822884),(13,119860593524871),(14,10256772556584730943538),(15,119860593524883),(16,657604719426961424),(36,14647097636781151133702),(40,876598),(41,14966177854),(42,609138438975003871658447847592),(61,108313439240333),(84,309517956776590750106926620691),(87,50583239294995),(90,100067639189659),(95,378315014492176388),(105,454917444139106381),(113,75566055071195379099197599),(114,1004404982089474194),(134,2474716445160298565976895856853042),(135,26643038307),(136,27381235811),(137,26374602851),(138,138554573168781),(139,50583239565331),(140,8191327233668063297670),(141,126457864577158),(142,563012082002993229),(145,382836208453361669),(149,454892702778163205),(150,10773132750418941878276),(151,88255274419400942389723140),(152,722989929860829607499663720452),(163,810742502202318980),(164,1139543211976859812),(165,1153058408100176040),(171,1324083581899038726),(172,1324087980348203017),(182,819750800968704134),(183,1035923583082487942),(187,508950742452011053),(192,441403896880578610),(193,123709555384516),(194,8389255239),(196,262461726587279241499545739270),(198,10773132750418941878293),(199,55531914371117),(204,1819516378978623520),(205,30225580726324976785965062),(206,1806001728584532012),(208,75264487748623469882228902),(210,1567320846489067599),(211,9445746397715736699085),(213,7382786110),(214,1843413),(215,68725651497020),(216,102266259734690),(224,9445872477612233072813),(226,8892267488468435869832),(228,98967322140813),(230,999920074428244122),(231,15906603181),(232,6241755206),(235,68727664844845),(238,30239925592079),(249,1252034784960856082),(252,626470506182420855094754140305),(266,92368641335345),(267,277330607474187983474303238160),(270,8892168410377017901201),(275,74357830281905344760897734),(276,1842030525804879918),(289,837769598330101906),(291,53330340814865),(298,3726656680788855595061),(310,9335115471767988977758),(311,104465954168998),(314,1107989974287311029),(315,7382425622),(326,2072789),(333,1745092),(334,9224227824150620029087),(343,37480611392548597437677612),(346,139100905914530),(347,103915996954786),(348,77380587593326032837787810),(351,8389492795),(353,1819512527802261548),(360,860288145685758111),(362,68727060529207),(363,5111781311226195030889929159082153),(364,9335137996365679403184),(372,80273342496835),(373,32039855016569794759639046),(374,1837520330114523198),(375,32039670540121858879045636),(376,9187550532977523703905),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(383,17946728128607861300258957993254961196),(386,508962289739964421),(387,16107004001),(393,125358554316997),(394,116561924366468),(395,125358017388676),(396,125358554259588),(399,179225630400518),(402,4990044759108813277451255473561640),(404,126457663250566),(408,135254830006355),(414,8188182583),(415,15053020595190753755202),(417,923326993851793540),(419,414377898989232148),(420,932334193106534532),(422,16980041909),(423,986377388634980484),(424,8560329690577946525758),(425,15101116575),(427,68725181653069),(428,234198726703366148),(458,1013418777608503428),(464,123314603042287727034376258),(467,508960089911697440),(468,563003284902903825),(472,1139548152262303761),(480,9335137992517053251729),(487,74962256284679070644772881),(502,1472713363241877508),(505,8412706206640183353512),(507,2150098843603716459575852614696964),(509,136904298872991),(511,14899937478),(514,9334935305787561246772),(516,2515298598550835422096582739853378),(517,16711909589),(535,16107003945),(536,26391030841351),(538,3154452512),(547,12282224787),(548,32038674285319895036256262),(549,307041169708493863709275947074),(550,1153060607929049304),(552,9335047913926496256052),(555,1013428677710028996),(556,307042076882518952194490089516),(561,980480549862111492157183737897),(589,77380144799411771899838671),(596,9224493560170953719986),(602,2535563670948496279326199804018734),(606,128106796458149),(611,614090803484090946724596883473),(612,123704857116804),(613,657599221734449185),(615,1013422079700615327),(616,131404995559591),(619,1071984270166769830),(621,125906229469331),(633,279256165937225769),(636,74357498236005667501957255),(639,9482761497890326970464),(641,22542538678277),(642,9076797992246778978470),(643,26391030702085),(644,53330475032593),(649,135799485022340),(653,13429788193594314358860),(654,13429788193594314358828),(655,13429734148748914294828),(656,13429788193594314162220),(657,13429788191944442740780),(662,13429734148748914237484),(666,1080994217999433916),(667,1135039063399170220),(668,633901471333153050184327233708),(673,13503566162688891011135),(677,131957436039342),(678,633898146602645627224366383278),(693,2751758353),(694,55531042029576),(695,9187519006130528878756),(704,55531042119757),(716,140754200232119),(724,9445854485204156842080),(727,72846488535441619373424808),(735,9445872508950931685538),(737,138555311210682),(744,68726725247036),(769,1751936540138848260),(770,66498890031566697129222185),(771,1769950938648330244),(772,1787965337157812228),(773,68727664771125),(774,1751958533056086060),(775,1823994134176776196),(776,3318039),(777,1842008532686258180),(778,115460868882579),(780,3252501),(781,3318037),(782,83722024154955344087973954),(783,3186967),(784,1135008823070654518),(785,1013431976714764369),(786,891803996355960967),(787,1153060608666992819),(788,3350807),(789,216060074876946),(790,37480611550193828399530053),(791,3318043),(792,3350811),(795,3219749),(796,3252517),(798,3350821),(800,7181320242),(802,3350823),(803,1769972931565568044),(804,14352044320389790793794),(805,1783483730447679532),(806,14499618272979467206722),(807,1819512527466643500),(808,1842030525603495980),(809,5132063720829662184311000338145400),(810,16912310364),(811,29140078370836),(813,3252551),(814,3285319),(816,436895898468458528),(817,14942340130748496445506),(818,14610298737421724516418),(819,118761551610039),(820,549500733499228204),(821,454893802491289620),(822,2271892347914856037619194541916176),(824,50583239294981),(825,8191327259507123339396),(828,32040076422541273222185026),(830,80273342496875),(831,756685010740740136),(832,1026900988382969956),(833,954843394345042004),(834,1134987379439861884),(841,1080944183911415920),(843,55531042136100),(844,819735405523927094),(845,126453636186244),(846,1008886589873487968),(848,68726255427661),(849,1044962119492493487),(853,67),(854,810728206269186100),(859,131404458836150),(860,490917101146767368),(864,972886383512707238),(869,136904634466451),(870,86871217586308),(875,633901773380108981307044020383),(876,234199826416320516),(880,307042076661112988414421516332),(884,319784162389303300),(886,116561924366501),(887,62128715710511),(889,454900949786730532),(890,123314344747336099095494722),(892,77380586962747861326274601),(894,9445872508401713119420),(896,140754468692149),(898,1139532215988297893),(899,121510263562405),(901,6308716599),(902,7305658338148032249991),(905,33539064520742),(910,454900949786730537),(916,6308732987),(922,2150098844208105591415721020260358),(928,119688268305299409180672066),(932,136904768684215),(933,1117012568181407864),(939,1139536064882180192),(943,981901280825409620),(944,8855477612801408032937),(945,1040453574210109572),(946,633901773527669425849100861495),(948,62128917037073),(950,55531511914532),(951,1107986125593821247),(952,123709890478204),(953,454896551270432809),(954,563012082606710825),(955,1040424433326628999),(958,1116972980930379896),(960,1026940575633997924),(965,626470506108656417141298733076),(972,2287666511357753499685),(983,9482765963555997745204),(988,1085497268072390852),(990,860283745827127432),(992,5132024103121443089840328007811204),(996,2435217943748256251908),(997,8389378110),(998,11611185306),(1000,563012082606972964),(1001,6308913214),(1002,8781695141205239062694),(1004,6308683798),(1005,1013430876934627527),(1006,34088551882774),(1007,105015374364819),(1008,103364764524684),(1009,8744711522236567945300),(1010,114358941237381),(1011,101712879058984),(1013,9335137996365948010692),(1014,8389509214),(1015,563017029335531597),(1016,8389509182),(1017,8188051511),(1018,8389378103),(1019,120960037634193),(1020,68726725238869),(1021,30240126828564),(1022,30240126607365),(1023,3691380768),(1024,9445872508951536042172),(1025,262470492037476332793191841836),(1026,139100570427539),(1027,14765719765),(1028,623994323909329235074583462020),(1029,62126433837088),(1031,16980312277),(1032,101708449873960),(1033,105015844151461),(1035,9445872508950931939516),(1036,1153060609002676412),(1037,135252279746741),(1038,8302030241950336450612),(1040,6510305342),(1041,77380587593335931865440464),(1042,116010826260646),(1043,6308741171),(1044,139103322202266),(1045,123710024777768),(1046,46733808001044),(1047,14497259716),(1048,596753900130786247992323219591),(1049,1126021967399051411),(1050,8412697201091874013390),(1051,101167352135846),(1052,1139543212379906212),(1053,4026982432),(1054,32989040254996),(1055,62126098292768),(1056,8389361724),(1057,1108011966667571406),(1058,8389492796),(1059,8389361717),(1060,136901613240372),(1061,1135011022027194523),(1062,3691397158),(1063,9076816018191502762162),(1064,118761350283447),(1065,13540387581146570522690),(1066,277332120402534598015944507438),(1067,9445872501254350430382),(1068,1044962122042753190),(1069,62128917086216),(1070,9335115471767049961634),(1071,130299711848496),(1072,32989040255012),(1073,16980336799),(1074,9335097462319832735908),(1075,34088551882790),(1076,14496088132),(1077,454917442998018089),(1078,999899184512622734),(1079,486444291267928132),(1080,1013429776952729733),(1081,131951059804241),(1082,1108009767845454007),(1083,454892702644117542),(1084,56826302738913760392159300),(1085,8389492828),(1086,3691421734),(1087,9335160511064878760114),(1088,486444289657053225),(1089,8855464076159572877366),(1090,1121523316177813670),(1091,68723033899040),(1092,14765097021),(1093,68727664943149),(1094,563017031214342189),(1096,55531511914516),(1097,55531511914578),(1098,55531042127892),(1099,8191178623127905386655),(1100,1108009767845454002),(1101,110016824881920224040419396),(1102,1026919676791791668),(1103,626473226191728011715559022639),(1104,1026920776303419446),(1105,1153045214430691535),(1106,135252212621487),(1107,1035947775090065607),(1108,6510313489),(1109,553977392339886100),(1110,62128917102660),(1111,563009333827764284),(1112,68725651431484),(1113,563000536661000252),(1114,55531042111558),(1115,9445872497403912167588),(1116,981897982156128310),(1118,382843355278901268),(1119,101167217918125),(1120,1135026966690889852),(1121,563017031214735452),(1122,120958896709765),(1123,9335097462319832473764),(1124,51681207705638),(1125,436895898602676292),(1126,118761551708253),(1127,8560320698775009263749),(1128,454892702174330888),(1130,68725651243059),(1131,8892267487367984693388),(1132,115461003141267),(1133,117110270582931),(1134,2039991),(1135,72543814246061062355009672),(1136,14899912887),(1137,1121531562716471465),(1138,122056462196878),(1139,1153060607929024671),(1140,945860937055060115),(1141,1121528813870293176),(1142,68725986992181),(1143,1121531562716496053),(1144,1769481),(1145,9076811512942608113862),(1146,136905372770487),(1147,1139548160517742780),(1150,120958896939173),(1151,9076870068535266418854),(1152,9076770962951963558023),(1153,1153045214162190495),(1154,1153054010859258063),(1155,68727060865084),(1156,9076870067985173766183),(1157,9076838540034976899143),(1158,1121523316177961144),(1159,62126970511368),(1160,68723637919792),(1161,135255031529685),(1162,9335043388884110295199),(1163,1153045214564843725),(1164,5050891987617463087395333755871284),(1166,77380587633861180880781517),(1167,1085494519158849702),(1168,16510279861),(1169,8191178622027722645649),(1170,9298239956233342033961),(1171,14899937415),(1172,62129655119889),(1173,1139540462862303355),(1175,1153045214430691423),(1176,16846094534),(1177,1130533264211607716),(1178,126458468614348),(1179,1135032458745126981),(1180,68727060865116),(1181,382843355748802580),(1182,1139540462862303411),(1183,62128917176382),(1184,1153054010859307213),(1185,11946639507),(1186,12147966099),(1187,12148007059),(1188,981897982156111924),(1189,62127776063527),(1190,1085493419445690537),(1191,53332421550148),(1192,53332421550112),(1193,626470506182461410585037144232),(1194,307041169782294350802996265026),(1195,16846094398),(1196,1117015316825890936),(1197,508962289739964424),(1198,3691388975),(1199,18777495616068704296262747039990136876),(1201,779215654939140231),(1202,62128715882575),(1203,16912310332),(1204,76168193357942347430658172),(1205,8389484636),(1206,14497128581),(1207,118761148956831),(1208,8389361723),(1209,8187682863),(1210,123708816703633),(1211,6308634671),(1212,307042983687519092713074475052),(1213,14496702599),(1214,981897982156013608),(1215,68727664771117),(1216,68725651152941),(1217,122060287320199),(1218,55531578957860),(1219,61028264697864),(1220,876638),(1221,882795696649994373),(1222,770107),(1223,67623992074276),(1224,67076719501344),(1225,8389091360),(1226,37782953708079925550268453),(1227,2028404387190916764624879892971526),(1228,108312969494662),(1229,4612140933121606918180),(1230,4501446957881608257557),(1231,1819512527668027438),(1232,8523409190728099946628),(1233,3221610528),(1234,14496292935),(1235,135254830153907),(1236,1040455223477526675),(1237,67076719501374),(1238,7181475908),(1239,123709890871459),(1240,8154384208672582598789),(1241,8154397726069541183630),(1242,9445872513899338105005),(1243,1085494517682135185),(1244,9445872506202152616098),(1245,2271899778577775274351287710793772),(1246,2271899778577775274351287710793789),(1247,33854018603818425759678508),(1248,12064648055249806393410),(1249,32039854985043497991028742),(1250,1819512527466668073),(1251,8892375605650314944687),(1252,262471701406026817888745537580),(1253,50583642480708),(1254,1139540462862303419),(1255,1026939476592181380),(1256,9445872508951535780027),(1257,6457121613859492298888),(1258,14942340134597927993410),(1259,14610298741271156064322),(1260,1080987069898653895),(1261,6510329873),(1262,309519165997544756919495245870),(1263,9297978721614351212598),(1264,6789217039383924539477),(1265,20771337619650807530179547996350693420),(1266,609136625549358428175966994566),(1267,139101979771020),(1268,62128917299292),(1269,120960037912721),(1270,8892267488468435869836),(1271,53331616104480),(1272,15089670863666976956420),(1273,69520909288624140967878792),(1274,68726255534157),(1276,13356277840),(1277,262470492037476332793527459884),(1278,88255311515560969450618884),(1279,68727664902197),(1280,17181909173),(1282,563012083211083824),(1283,9445872513900143747292),(1285,135255031431327),(1286,8892375604549394137252),(1287,130298906689604),(1288,62128917299232),(1289,756685011478978600),(1290,9335174032860353593528),(1291,6494042131301458346120),(1292,62128917282833),(1293,9076834030940744900742),(1294,1085469776657326242),(1295,8892375604550803300525),(1296,1085497268072390820),(1297,12349218949),(1298,1121526065091354820),(1299,135254427476166),(1300,1121527164602982497),(1301,1139547611097530584),(1303,68725651120160),(1304,52232909922324),(1305,279798629830038617867136581636),(1306,1135008822265348150),(1307,3691397142),(1308,118759605215365),(1309,68725986992195),(1310,887308094182588581),(1311,122060287893639),(1312,549493036112338997),(1313,1107986675685179539),(1314,1153058408905818332),(1315,76473450461726243993059496),(1316,783720904035393691),(1317,70126147096801536703266948),(1318,1013431976446263501),(1319,7584202769),(1320,999912929481842847),(1321,9335043388883439181969),(1322,1040432681274720425),(1323,9076870068535266394247),(1324,1013430876934635615),(1325,636377653311096785366848798888),(1326,127008090243270),(1327,74357203052068943559278750),(1328,76473782453516195873660961),(1329,8449433043458172248116),(1330,9335137994716412084412),(1331,120960776110213),(1332,4026982448),(1333,11878760503),(1334,5350195369497797820471),(1335,120960776315027),(1336,76473708756679523212951740),(1337,135254427451599),(1338,139104932765901),(1339,7305698876043176247431),(1340,1153058409375654104),(1341,118761551708365),(1342,104465887019174),(1343,77380587552798587014054061),(1344,1121528813870391512),(1345,1153058409308528856),(1346,1153045214564909261),(1347,3691421718),(1348,9187523510829668114567),(1349,562979093835259945),(1350,86871083065377),(1351,1108007568218382471),(1352,9335137996365948010660),(1353,1153060607593439420),(1354,123709555335303),(1355,1134986279256858705),(1356,1135039063399170237),(1357,9224385468831423414426),(1358,135254830178520),(1359,136904701575337),(1360,17181909161),(1361,62129789599785),(1362,68723033915428),(1363,122060555935891),(1364,16711999657),(1365,16711876789),(1366,1085480221950484616),(1367,563005483322351657),(1368,55528894382125),(1369,6789217039383924580437),(1370,1802453),(1371,1008928926910234782),(1372,32989308690452),(1373,563003285440069692),(1374,62129789739056),(1375,127005875314835),(1376,15101313222),(1377,138551150149807),(1378,1008926177124515936),(1379,16711876791),(1380,851279296895164548),(1381,122060287918263),(1382,122060287697043),(1383,9482761497897642754217),(1384,454892702778335252),(1385,1153060608667254963),(1386,136903493566660),(1387,14832083004),(1388,55531914567716),(1389,67077793480783),(1390,130298906443812),(1391,67077793103919),(1392,16980386005),(1394,1819522976518586421),(1395,1067476821644869837),(1396,59928753053766),(1397,121502545199184),(1398,9335137992517187502287),(1399,135802035544228),(1400,8187772975),(1401,279807395833728110513388732462),(1402,9076870068535266394151),(1403,1071983720276615337),(1404,15503892575),(1405,7674633757517367353480),(1406,2039992),(1407,15101239480),(1408,8781695141208258961583),(1409,138001461469350),(1410,454892702644117512),(1411,16711852125),(1412,16711950520),(1413,126457663250575),(1414,62126568210473),(1415,7584186415),(1416,1139531663682060428),(1417,7382458423),(1418,454896551270359060),(1419,10773348932546904498180),(1421,13503566162687817138236),(1422,34088887328785),(1423,71335183677961894102401192),(1424,9335097462319832473769),(1425,74357830281905344559308966),(1426,1117016417478754424),(1427,139100570427556),(1428,9335178533710396661980),(1429,860289794953240738),(1430,9445872502353861918882),(1431,68725584339012),(1432,1071984270166999238),(1433,68726255476821),(1434,1643872141999194156),(1435,262463237744567271133242507268),(1436,53331481591816),(1437,901179),(1438,118750477361190),(1439,563012083143811134),(1440,62128782958640),(1441,20771337597365468786936038550950920238),(1442,62129655382057),(1443,68726725271643),(1444,20771378196846996932004104412875571244),(1445,999899184713949326),(1446,1135000024628928636),(1447,2150158270771006118243477641109550),(1449,62126568210477),(1450,68727060545581),(1451,307041169819187842248950251586),(1452,508967237274173517),(1453,67103537242213454141571208),(1454,828761848916770978),(1455,32038674249289998237229062),(1456,563017031214809165),(1457,6375989316),(1459,222108462866476),(1460,8191282214715092361360),(1461,1843384),(1462,123709890871443),(1463,14496702597),(1464,12282183827),(1465,4990069519723467428909853051265186),(1466,9335065932723052249140),(1467,279808000481105357465559973932),(1468,2535563671855448907461402672087084),(1469,277331515939669825596911108140),(1470,12282306705),(1471,1040432131183337631),(1472,9445818456959310561485),(1473,120960977199244),(1474,837766848812695697),(1476,2515298597341762042045660530327618),(1478,1076487318427582623),(1479,53330877685777),(1480,136905372803172),(1481,74357793388417197140197542),(1482,122060489080991),(1483,139104060399804),(1484,9445854494552757796916),(1485,8191178622027722645646),(1486,999912929481711761),(1487,136903694672008),(1488,262463237855265752722788368388),(1489,1153060609606852813),(1490,30240126918697),(1491,2150158270771006118239079124811820),(1492,5132024103121443089840328007811219),(1493,508958990064410672),(1495,62129789739049),(1496,1013423728363823249),(1497,454910295165706260),(1498,436900847075975229),(1499,118750477361188),(1500,9335115471767922376866),(1501,1139547611097522392),(1502,1842034377115516977),(1503,116562259910788),(1504,860289795288826018),(1506,8597223168829962453044),(1507,3025504733163744821267),(1508,29140078297108),(1509,30240126902292),(1510,9076806988449306116159),(1511,1031444175731146949),(1512,1819512527600820256),(1513,7674561686727914750087),(1514,14496899205),(1515,972833048406392873),(1516,55531914207237),(1517,515036255277526834930159779856),(1518,1153060608667181244),(1519,12349218951),(1520,1648379042577670222),(1521,1044961022799651021),(1522,72544109497576526230200526),(1523,4026925103),(1524,100066832932904),(1525,9298167940976408625307),(1526,16712007863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2680475,get4 s2680475 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2680475 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47221ec43d0b9d 0x2844562411d888a 0xd241a184cb0822 0x100a265c013069e) (w 0x132c00982f705ea 0x101a265c51308da 0x144c361c2f705ea 0x152a265c0130996)) (q (w 0x1b9626c84d303e2 0x23f2378c441091d 0x1bde0e784c5038e 0x1374269816309ed) (w 0x60e20a81828df7 0x1fb220ac4790801 0x99a381cb410a7a 0x12f41f84709814a))) (q (q (w 0x23543b944bd94f6 0x89e19082268e1f 0x1de6050838b012d 0x24423d2c47f1539) (w 0xf4456a47cf8422 0xf4401d8ad48faf 0x10ac1c68bce8fd3 0x166c1e887630806)) (q (w 0xe3c1c983fe871b 0xcbc4d2848e901b 0x11942298014902b 0x166c19088f2903f) (w 0x6fc0dc82e6911f 0x234e1168aa49177 0x212e078884b01ed 0x2a7246ac39d1711)))) (q (q (q (w 0x12ac2b748f388ea 0x23e620988ee8adf 0x125247dc45307dd 0x252247ec44106ae) (w 0x246e215838706ca 0x2072185c30b08ad 0x1cea22bc3bb076a 0x25863a1892d9272)) (q (w 0x26961de83b71291 0x1cf24fbc11b07fd 0x42a501c4191506 0x282a504c6470c66) (w 0x11b43fa4a2d8b22 0x212a571c76315ab 0x2b8c03b830f0dee 0x1b9c479894908be))) (q (q (w 0x279419084ab0e8e 0x12ac54f85951512 0x243442484e10e92 0x280c2fa84190e7a) (w 0x299c21b887a8e93 0x1d1c483850d053e 0x2a0453c87430bea 0x280e3a4873b0832)) (q (w 0x29e63a185f91731 0x1b1a501ca030e79 0x280c2d185891416 0x228c2268949123a) (w 0x1d1c20c85f51612 0x24b22d1c74708c2 0x29e43a485a3086e 0x1a9c1098928923b))))) (q (q (q (q (w 0xf1a494c50d00ce 0xa7c46280f700ee 0x169448384a51146 0x1cec20c892901a2) (w 0x24742d18a030e92 0x13a439e45a38a9e 0x29e450185a30e2e 0x168e272873c89d3)) (q (w 0x14f415182ab16f1 0x24761088a05120e 0x2914494c47b0d8d 0x10dc3a489609407) (w 0x223a4b0c7471406 0x169c27886ad07b2 0x2dd42cb8aa1147e 0x1d2420c8a0312c2))) (q (q (w 0x13a65cc892909d2 0x247439b891907dd 0x143439f873310f6 0x281429f89070e7a) (w 0x1cec2fa87470832 0x2c243f382110e92 0x13a42fc87430b42 0x169c21b85ca8b4f)) (q (w 0x1d0c3a385b30a1a 0x17d43a4873b0bf2 0x11544a444e989d2 0x5c42d087e68b4f) (w 0x1f9e1df89ec8e93 0x1012447c08110d9 0x2aa439e491985f6 0x25861468736923b)))) (q (q (q (w 0x28a444e83ab1029 0xa3439b8aa30a76 0x1d0c1d587470826 0x1cc240ac91d0e2e) (w 0x2ebc38b4a038592 0x16c18f4a05923a 0x19641d588b510b6 0x10fc44e8a458c9a)) (q (w 0x1cec39f87330872 0x14ec29e8a2912c2 0x1d0c3a38815140a 0x2eea40ac91d0e2e) (w 0x1d1c40a891d8826 0x226c44a48158e7a 0x2dd45c0894892c3 0x2522502c44d120a))) (q (q (w 0x1ce21dac3b50776 0x128240ac81509d2 0x167c4894a7995ae 0xe461c88b0a9227) (w 0x2a261d586f11029 0xfda333c3270ccd 0xd40504a9f8466 0xc4e189831906de)) (q (w 0x1552550cbd905dd 0x2a2439b4b0b8756 0x2c661df89489513 0x1cea104c2090ab5) (w 0x3640774b519186 0xfbc1c683f096cb 0x166c113438d87a2 0x2e1e29387b8844f)))))) (q (q (q (q (q (w 0x101a008c0110719 0x2cac26e4b898b3e 0xf9444e873d0a66 0x16342ed87370dce) (w 0x3ac14c85890792 0x10dc0808107080e 0xe2c1c283891236 0xf4420683fc8533)) (q (w 0xa642cd873c8717 0x1a9c1dc84670c02 0x125424285a10212 0x1ce214cc4370732) (w 0x169c363829908c2 0xd9440e429986ca 0x12c41e7873a8b4f 0x17c0bf890f0ab6))) (q (q (w 0x1d0c2d087170426 0x81410689e28963 0x156c2b885b50b6e 0x2cc2102c50d1186) (w 0x81439d84ab09c6 0xddc1cc873f0e66 0xedc35383850712 0x169c1db86a70962)) (q (w 0x1d1c3a184370732 0x166c1c542058532 0xf0c4ec834b08d6 0xa641b2891b040a) (w 0x24c077420588ae 0x210414f86c70202 0x10dc48d8747085a 0xd94235834b078a)))) (q (q (q (w 0xe2a049c2050532 0x246c2298949070a 0x1cf4049859b06ca 0x24c27487448127) (w 0x104c54e42058e72 0x1d1448d820d8b2e 0xf441fe42998126 0x11ac48d84170b2e)) (q (w 0x20542e28205090a 0x25241c280930e8a 0x2cd2049c3650532 0x8164bc85210a82) (w 0x81449f853f15e5 0x81625984b7037a 0xa663a384111409 0xe2e23f84811291))) (q (q (w 0xffa1e2c3530d8d 0x2044a4438b8716 0x41c06c881287fb 0xbf446544578202) (w 0x89e26f82268963 0x17ac2dd82cb0ca1 0x1a3419783810be2 0x25e429084710736)) (q (w 0x17142a7873f0e66 0x184c32f831e8b4f 0xce4197802b008a 0x10fc2c083cd07d6) (w 0x6f42d3833b01a6 0x253c3998ad90966 0x150e2a185ee81a7 0x1418f832f090e))))) (q (q (q (q (w 0x185c32d868f017a 0x169e32486650c9a 0xe6c2f58381065d 0xc7c19a45b788e2) (w 0x169c32d8001004a 0x224c44a85b70cca 0x34c2b885770962 0x1cfc399889d129e)) (q (w 0x2f4a069c73b0a9e 0x11441f745a780c2 0x34c39b83d1081a 0x1ce43d7829888a3) (w 0xa662a785c508a2 0xcbc19c8045063d 0x11c41cd848e88a3 0x128c049849e8c2f))) (q (q (w 0x1ebe1938a5c8127 0xfc240ec59f1485 0xe2c18d833505f6 0x119402c840d07a2) (w 0x32420688070d8e 0x166c200438b881a 0x6ee0dd84b887e3 0x1fb40f187290969)) (q (w 0x252225ac5b30bde 0x402394c47508f2 0x1f44b18a771492 0x230e2298b82900f) (w 0x60a465c1b705c9 0xb24284407b80f6 0x7d60fa854a8307 0x243e25584e31641)))) (q (q (q (w 0xe601c836f0629 0x2f0248dc2850e5d 0x213a0e1c2910386 0x23f4401429187b6) (w 0x1a4e2658692909f 0x13e62ce832709f1 0x21fa361c46d0d85 0xc3c00c487f87ae)) (q (w 0x131200cc145002a 0x7d24b1c145061e 0x167449041f58726 0x28165e784be93c7) (w 0xdbe1b9836f1449 0x2152521c30110dd 0x76c2a98383083a 0x259c17085ef0bda))) (q (q (w 0x16cc4ff83610b8a 0x204a0edc2a91082 0xd6c4014553847a 0xb9c17185d303b2) (w 0x20e22e9ca2f12e2 0x1c1e29287b90e0e 0x173458d836110a5 0x173c20e85b31082)) (q (w 0x1fc43e583830b66 0x214e230849c9027 0x259e5a083a50cf1 0x1cfc2f88abd0ab2) (w 0x21c2517c5b90e66 0x1d8c429887191e6 0x214e37389290822 0x18041d58aeb0bb9))))))) (q (q (q (q (q (q (w 0xa7c35388530e72 0x2bdc38b82e1079e 0x1684517853b0bc6 0x1cec2d8859f0a9e) (w 0x28be39e85b30e8e 0x1fc2ef82930361 0x41c0818b750366 0xe7423d8bb10dc2)) (q (w 0x1a9c39c850b074a 0x2af42ab85590d8e 0x28bc16085e5149e 0x16e42d887330dce) (w 0x15522f2c5b30e8e 0x28be19d839d08b2 0xbf41d28b5907c9 0x1c5c5318a2f1006))) (q (q (w 0x1794108820b0406 0x15cc2dd85b30b72 0xe2c39b87330e7e 0x6e42e643a58e76) (w 0x2ba22f2c2ab05c2 0x28be0e8887b06b6 0x23e2524c1e30fd9 0x11ec4894a5d8b2e)) (q (w 0x83623f820c9227 0x228a22cc4fb08b1 0x13f44df48a38822 0x68625581a0937f) (w 0x210a37dc59d0df5 0x1aac006484394e6 0x12d64c484b4801b 0xf3a2e9c96b0ba5)))) (q (q (q (w 0x71c07b43cf82e2 0x212a531c1c91096 0x15208ac115039e 0x73e2b484d503ce) (w 0x35c2b4c0150d25 0x19040864a7781b6 0x21140de8860821b 0x11042e74641855a)) (q (w 0xbdc428869895d3 0x10742e7485185ea 0xe8c3304aeb8b6a 0x3dc0e3803c8cc3) (w 0x71e1b283631096 0x2c6e23082bb01ed 0xa2e145828904cd 0x51409d8bbf039d))) (q (q (w 0x1ee451084ab0b36 0xc3c3dc4b2189be 0x11ec0d389029657 0x2cc623d86d4834f) (w 0x127259aca310cf1 0xd4a1dbc3b708f2 0x218c24e8935070a 0x24d25a0c4610daa)) (q (w 0x24d65a0847908ea 0xd4c08dc9270235 0x24d459886d5149a 0xdec3f649358822) (w 0x25340d84b3186fa 0x12524a6c58f047a 0x2a5c21b8b418212 0x67c03f884b0d7e))))) (q (q (q (q (w 0x2245c2831296b3 0xd0418681c7061e 0x1d409a803d001e 0x10dc444403d8362) (w 0x42424a82e3038f 0x230404086bf152e 0x1c540d88075007a 0xf4208879e807b)) (q (w 0x3645ca81070592 0x31c14080c9146a 0xf608180d7169a 0x212c22f8b590f3d) (w 0x67c04388c100ee 0xa045ca8107007a 0x40c06b8b4d018e 0x1da448b879e807b))) (q (q (w 0x153203ac7c50bf6 0x14bc50e85fd05ae 0x1d638a81b100ea 0x1d41b2888905c5) (w 0x6c03c8a350592 0x20c0d88b95010a 0x1e7c08480d90e2a 0x31c06482850822)) (q (w 0x1a1403e86bf169a 0x41c08180d7007a 0x1d614185aa807b 0x1b7a03bc47b0dbd) (w 0x246c584408386a6 0x21e5558814810b 0x2c143d542d78832 0x14be49b83388627)))) (q (q (q (w 0x69c48183851181 0x1b7c20c8353041a 0x20e1c28082834f 0x1afc25f805f0625) (w 0x2b9c1de83630b4a 0xfec460858d16d6 0x13fc1088419041a 0x69c24c8085090a)) (q (w 0x20e16b80830dbe 0x2d418c85c30951 0x25d407b83750526 0x1ed408a806d00e6) (w 0x29cc20088c1092e 0x17e40b8868507b2 0x91404183dd010a 0x165c47981a704c6))) (q (q (w 0xc843da40858832 0xa4e20c80c8822b 0x464526811514ed 0x11ec027808500ce) (w 0x106414986df06a6 0x20e0d380830bf2 0x10640418ac70eb9 0x102a041c419010e)) (q (w 0x20e041879108b6 0x25a2042c0db1535 0x1852043c0970fc2 0x230434280d907b6) (w 0x1fc040807d0362 0x45603980710e2a 0x36c079842b0201 0x45404f83b91182)))))) (q (q (q (q (q (w 0x21e36f808700e6 0x7141dc847f1181 0xb0417082110f8a 0x3b403980ff039a) (w 0x1fc14f871501ce 0xa7c15b807f14da 0x3dc08ac6df0e2a 0xe1c5a541a786ca)) (q (w 0x70c07f41cd9182 0x69c0e680db01de 0x168438a80c7050e 0x26404b82630e5e) (w 0x4fc4d840998dbe 0x36406d81b11182 0x1f8407780f70d0a 0xf209fc715056e))) (q (q (w 0x2820d3c0f901f6 0xa7c078836514d6 0x11c00641cd81de 0xb5e3ee88670527) (w 0x10ac3c8803d0582 0x20f40e688c11186 0x69c07780f1053e 0x31c09f8747050e)) (q (w 0x1b7c03e808100fe 0x1e6201ec2630b42 0xadc3a388610592 0x1cbc06b80ef053e) (w 0xf4033806b0d0a 0x1b7c03e807f0e2a 0xd040078808807b 0x4fe25586e513ca)))) (q (q (q (w 0x1b820d3c53b1625 0x18434241cd8cae 0x2af43e2431380ce 0x166c23f840686c7) (w 0x50412f43fb87ae 0xc4c22d8a6e892f 0x1ea24cc4110192 0x3dc1f98591092e)) (q (w 0xb8414f845b07de 0xb2424c86bf041e 0x1044140872f0c42 0x185203dc79f15fe) (w 0x25521eac3d501ae 0xcdc24a8b3906fe 0x1afc54b81090926 0x32402c83d50626))) (q (q (w 0xf743bf87bf0dbe 0xf404c407b80f6 0x1ee206807a807b 0x2d3454b84db0a5d) (w 0x1ec3c8805900d6 0x1e7a04cc281018e 0xa0404c83d596d6 0xf2c1e682ea8133)) (q (w 0x2d021f9c3eb07ce 0x31c18986bf152e 0x1dc4c1445b802e 0x116c3cf8411019e) (w 0x247c492836280ef 0x20da1b1c3810f6a 0xd8c4e1445b846e 0x2a5c5c78337126e))))) (q (q (q (q (w 0x1dfc3df8439087e 0x13c02683d50d7e 0x1dc06380590626 0xfc00b80990e5e) (w 0x268203bc07b0f22 0x1e7c36f87b50822 0x3221b1c7150a12 0x1c3436f43d58822)) (q (w 0x23240a687b5064e 0x21c4ec44978592 0x7b41b4870d022a 0x21b4083809f012e) (w 0x11b436f807d1696 0x1afc189827b092e 0x1cbc00782c906c6 0x1dc31080170132))) (q (q (w 0xd8c35f831307aa 0xb2400780170e5e 0x1de03b80990c42 0x1eac3e2852712c5) (w 0xcdc2b686bf075e 0x2304064805900ce 0xc842008a9d0b1a 0xc6c3da859b0ec6)) (q (w 0x1ec3c8871507fe 0xc4c1d786be810f 0xbac26f80a30f8a 0x15b419a837d0f56) (w 0x4563df8059066e 0x15b426a84ab0f55 0x1642cd853b022a 0x13742c68402822b)))) (q (q (q (w 0x166c06481150636 0x11c0a6853b0f6a 0x1f6446485f10b72 0x1e44043846d0bde) (w 0xf203dc2c900f6 0x251c342831300de 0x1e7c0c186bf0dbe 0x1cbc03b807b0822)) (q (w 0x167c40d403d8132 0xf601e875d0c42 0xf43e384131555 0x1de2ff8a00807b) (w 0xfac44a836105dd 0x27d4550407b8602 0x18a40f940878aee 0xf2c1e6833f13f6))) (q (q (w 0xe2c39b40998af6 0x253c1c08a44822b 0xe2c39b8301116a 0xeac5a28aa30a1e) (w 0x15b2189c7330e7e 0xf1418d836391e2 0x45418987390822 0x45622081148627)) (q (w 0x872186c30d07e9 0x45440a421d8446 0x16b208ac4e90e72 0x20542e285ab159e) (w 0x88e3a484e90b2e 0xda623687f51029 0x7b4272890102dd 0x16442cc82710bfe)))))))) (q (q (q (q (q (q (q (w 0x9fc5f686c10806 0x88c2cb84e90b8a 0x5be1b48731102a 0x3ba1b4c3130e85) (w 0xc6c434437d853e 0x1cdc0b784ad113a 0x1fd4398416f8716 0x1ce4544874311ea)) (q (w 0x20541c5846d09d2 0x1cf20b7c16f0e76 0x1d0c189873b09c2 0x237a1eac2230e2e) (w 0x168c1ea43f59696 0x454449873a87ab 0xf2408a83e4892f 0x1cdc0b785970802))) (q (q (w 0xcc06441158716 0x45417d84c31496 0x10041e4858d092e 0xf540b782230b2e) (w 0x11aa08ac38b0e6e 0x4520b7c3410696 0x147c3fc41158826 0x2112111c68d067e)) (q (w 0x1c446b43d59176 0x126659d8802892f 0x1ab458f81431441 0x2e244a483d90a4e) (w 0x137c27c822707f6 0x11e456043fb8956 0xa641b444a98642 0x214c35342998e76)))) (q (q (q (w 0x254c08a8743079e 0x16742548b750532 0x2cac3b1429982e2 0x252437389290a4e) (w 0x167420888f30952 0x24a42fd809289b7 0xa6408a841109b6 0x2cc433640938e72)) (q (w 0x15b41978b3300be 0x252418d8355113a 0x12a449488f307fe 0xc4c208838b0e6e) (w 0xa643a380930e76 0x1674399873f0e72 0xa665da87ca8127 0xda639d80d306d1))) (q (q (w 0x2a8c50885e905c9 0x126226dc2110756 0x28f44f781b310aa 0x1d0c202883905f6) (w 0x10d4330895109b6 0x1cdc0b887330e7e 0x1c1c0fc4405895a 0x4c20fcc6e70e86)) (q (w 0x137432c814d0c6e 0x17402d831b063e 0x4c61d5885b065e 0x1bd421480b10af9) (w 0x1934089860713aa 0xbbc31f86430c8a 0x5fc0bc805b02b2 0xbf418184c5023e))))) (q (q (q (q (w 0x14fc285813105f6 0x2a8c5a2853d0a76 0x7e41d282110756 0x101408486c70d4e) (w 0x1cfc1b484ad0956 0x1cdc2ce82630e66 0x2c608a87450126 0xeac551853f13b9)) (q (w 0xfec18d8a2e8227 0x11bc08987431376 0x1cfc30b829908da 0x25c457481710e66) (w 0x1104363887b12fe 0x24c25685b30e6e 0x2f2089c0b10e8e 0x1db4449802b079a))) (q (q (w 0xa644eb86191122 0x2ba4089873b0d42 0x2c43a385b30882 0x1cdc04987330e7e) (w 0x24b45e240938716 0x17b429d8af70faa 0x1cdc13784410582 0x98c40885b30716)) (q (w 0x2c6049871702c6 0x139c06986a31299 0x29541c587370dce 0x24c38b82631022) (w 0x1bec0fa84068227 0xeac39d88b50636 0x163c08987430ec2 0x1cdc52a826f104a)))) (q (q (q (w 0x167405887470716 0x58c1318811022a 0x1ab2058c0930e2e 0x204436083271472) (w 0x1c5c0b18abf04c6 0x2c439c84110126 0x174c24a40938e7a 0x123c1ad85ca8163)) (q (w 0x26444941138886 0xd641f541599376 0xf3419c804500ba 0x12c41d182fd145e) (w 0x26ac410873302b2 0x172c0df873f0592 0x16cc39b84410b9e 0x1c5c2a780930e62))) (q (q (w 0x166c26f88fe82b3 0xcf40a6853b0e7a 0x1cc42bd8573109a 0x24641f241f58126) (w 0x34c25681f503f3 0x1cf20fac7370a9e 0x177a14cc747080a 0x1fcc2d8873d148e)) (q (w 0x149421b82990912 0x1cc439b80d303ea 0x56438b87470126 0x25c440141598e72) (w 0x257c17e84890dc2 0x14ec29f81bf0262 0x2af45a2859b0956 0x208417283ab0e7a)))))) (q (q (q (q (q (w 0x8441648a69127e 0x1cdc39887330e7e 0x5643a183130e76 0x4c604987170e72) (w 0x5fa00ec57b0039 0x822014c029005e 0xe2c09841598a2a 0x159c273873c8263)) (q (w 0x22a42fe86a7044a 0x142c2e287390262 0x7d629d811510f6 0x12ac2718af50e25) (w 0x2d4429f89dd0b36 0x14ec0fa87430e7a 0x16cc2e7887b0fe2 0x208430b81310e66))) (q (q (w 0x7d604987310e72 0x12ac26989f9097d 0x82629d873d0b36 0x10242f685730961) (w 0x1cdc39984ad0412 0x1d0c1d588210716 0x224c28880988533 0x1ccc39f873b0a1e)) (q (w 0x185c39b80930e62 0x1cf2189c38b0e86 0xc4c14c835b89c6 0x7d439c86170262) (w 0x34c3a343138a16 0x1a1c30f801c86d3 0x6fc534401d8a3a 0x12b42a7801d0372)))) (q (q (q (w 0x1cc40fa831306d2 0x1ce41c587370126 0x1924343851a803b 0xda4256801d0962) (w 0x1ccc39f83130a9e 0xe2c41086170e6e 0x7e200ec1f50e72 0x153c3a387371126)) (q (w 0xe8c01282ee83f3 0x1cf2189c32f066a 0x1cec0a6831b123e 0xbac1f98a430626) (w 0xf341328267008e 0x1cdc39f81f90af6 0x1ce41c588210c2e 0x740fa80930e62))) (q (q (w 0x994115887e83f3 0x14c4190814d1292 0x138c14c84d309aa 0x1cf439d859b0956) (w 0xeac2aa8a430a76 0x1d1c00e81f90e86 0x4c4049873103ea 0x1ce41c586170e6e)) (q (w 0x740498a02803b 0x243c5dc8b72803b 0x2c620fac59b0956 0x7d439e41f98772) (w 0x1cdc39c84410e8e 0x4c400e84370716 0x11043a380d30dce 0xe2c39c801d0e6e))))) (q (q (q (q (w 0x1d1c29280d283eb 0x13b406943138882 0x11043a3831303ea 0x1ce4098801d0e6e) (w 0x24fc4e140d38716 0x216c02282c903eb 0x1cfc39d889d116a 0x1cdc21c843f0e66)) (q (w 0xe2c0498731003a 0x1ce406987430756 0x2af2189c13106b6 0x142c22c82090372) (w 0xb3425687430756 0xd6e0498731059e 0x134c29883211291 0xd6c2aa853b0412))) (q (q (w 0x1d0c1d586c710c6 0x1cf4255859b0e8e 0xad407080f28413 0xc840af800b1292) (w 0x14c429d84d309aa 0x82449f82990812 0x1cf42cd84ab121e 0x10fc39986e7095a)) (q (w 0x1cdc22087470872 0xe2c098801d086e 0x1ce406987430756 0x1cfc0fa400b8626) (w 0x11416487430e66 0x1cec44e88b510b6 0x34c3a183ab0016 0x1cdc00e843f0872)))) (q (q (q (w 0x1ce404987310716 0x27c03983fc8017 0x7e4112806b0142 0x225418d8330803b) (w 0x2f5435640d3916a 0x28fc00e811901ae 0x117c394844f1292 0x21200ec6c70016)) (q (w 0xed41eb86c712ae 0xb240058929093a 0x7600e80930e62 0x2a070c4110015) (w 0x38400e828716d6 0x200200ec1150126 0x2f541434131948e 0x2a0facb6b0ec6))) (q (q (w 0x38406441f9878a 0x1fe42a8833700b2 0x1214399873f0cf2 0x743a1853d0016) (w 0xe2c39b8a2f0f96 0x1cc416481f90636 0xb243f842098126 0x82610480930e62)) (q (w 0x7e41908b750c45 0x8243a3892901c2 0x138c25f42998016 0xf1c1e783670e2e) (w 0x227425582fb0d4e 0x127418d8299065e 0x1d0c1c587371252 0x4541908b75003a))))))) (q (q (q (q (q (q (w 0x2c104874703f2 0x2d443f401d81c2 0x127400e89a51052 0xa64197889d0956) (w 0x1cdc5ba80e11252 0x1d1c1c5859b0642 0xc6c00580930412 0x208a005c73d03f2)) (q (w 0x105400d401d8bee 0x137c50f409391e6 0xb3414740b58956 0x2482070c5bb0466) (w 0x1ac14341158b06 0x1e020fcc0c90196 0x1e02104c47708fa 0xe5a147c48108fe))) (q (q (w 0x27a04ac04f012a 0x7a404a8057070a 0x7a6039828e812b 0x20cc12080ed0539) (w 0x1e040d886810b82 0x1bfc040807f00fa 0x7a4037807300e2 0x252076c1e9020e)) (q (w 0xb440d886b703da 0x6a443640958dfe 0x25637f82d1012a 0x2543c080db0201) (w 0x1c407681e900e6 0x2544728680812b 0x2da04ac1e900de 0x6c434083db052e)))) (q (q (q (w 0x1fc03e80f90f02 0x1bc07680950102 0x25637f807100e6 0xe0c4018adf1375) (w 0x1eaa05bc7cb0bda 0xa7c15a84371082 0x1bfc03f80ef01e2 0x1e0206dc0d7012a)) (q (w 0x10ac04e8365070e 0x1bfc07780f10386 0x35c04a80db0202 0x2b545b8875081b7) (w 0x1fc15a87ab0206 0x36c37f80d701fe 0x36e04a80d701de 0x11b4076c3ab0de1))) (q (q (w 0x1e4c1de85a681f3 0x36c340809501f2 0x169c1c383c281f3 0x2542a780f90412) (w 0xa3a07cc0db0d02 0x1a0404a85a7077e 0x3e607c87a701b6 0x15c30081e71371)) (q (w 0x177a081c3f90826 0x15c49881e7056a 0x15c19387a080af 0x1bfc03088df0206) (w 0x153c234848100fa 0x11ec06d8681051e 0x3e43d5828f06ce 0x36c34080950b4e))))) (q (q (q (q (w 0xefc295837480af 0x11a418c80570f4e 0x25407c87ab051e 0x242c2ac405787ba) (w 0x8d454f40db865e 0x21623b808481f3 0x19043e5811313f5 0x25740f241038b66)) (q (w 0x55416788668387 0x796026826e82ab 0x24320f4c50b10f5 0x298c2604209850a) (w 0xa5e375838c851f 0x12ac14b87e9119d 0xbc43a7429789c2 0x138425585f90aba))) (q (q (w 0x67c2a580548533 0x13041b682990a6e 0x27941908a830ade 0x165425584e1001e) (w 0xa640d0429d8412 0xa740a28143163e 0x3c4f284d11506 0x8242ca84ab09c2)) (q (w 0x1aa41098556801f 0x3c0f581f70136 0x142c01b80330a76 0x14dc1b387190eb2) (w 0x50c58f8a830532 0x51425584e10412 0x2b0c07b400f853a 0x14dc1b8800f00aa)))) (q (q (q (w 0x50c01b8b1f0532 0x12ac2ca829d028a 0x3e1048a8309c2 0x1a6404dc9a90d91) (w 0x15426a874f02d2 0x1384255859505e2 0x132a02ac00f0412 0x4fc2ff83270136)) (q (w 0xa5c54184e10b2a 0x26e104854f001e 0x212412285af01ed 0x12fc01c831506d6) (w 0x15404d87590aba 0x13842558297001e 0x3e104890d1506 0x203445c836f13cd))) (q (q (w 0x2124122820d14b6 0x82436484ab05e2 0x2a0c48685f50e9e 0x2c7a007c4e1001e) (w 0x2aea02ac54b033e 0x104c007409b8552 0x10d44cf8bd0801f 0x5a62708bec827f)) (q (w 0x2c7a0d0c291003d 0x5a400741f78a6e 0x8f444c8014801f 0x2c7c0d881470a4e) (w 0x826187801482d3 0x662041c0830f3d 0xef4252421393aa 0x8445eb87508523)))))) (q (q (q (q (q (w 0x3c42484130e32 0xa5e57e87591552 0x127214cc2ab0ca1 0xb3623d829d90e2) (w 0xc4e30284370e1d 0xa5a18cc1250ed9 0x1204203429791ba 0x13945f643318642)) (q (w 0xd9614b874f06b7 0x521b4c301155d 0x2a021b7c45f089e 0xd961b282970832) (w 0xc0419c805b010d 0x2c0928aa4810f 0xf943a8857b14ba 0xd94220829709ca))) (q (q (w 0x3c3a8874d0602 0x105c154831286eb 0xc4e1ba800f0ea2 0xa5c189884911d5) (w 0xc0404d431386ea 0x26c47c800a8137 0x13942ca88e30e9a 0x3c3a88365052e)) (q (w 0x1d72007c3130e32 0x3e14b800f123a 0xc4e22a84690ebd 0x135a1b2c81f07dd) (w 0x2a1bac5450642 0xd6c00743859036 0x2fac077400f852e 0xa5e11d825e81df)))) (q (q (q (w 0x3245b7806105ed 0xd961b289ce86b7 0xc3600a881f0619 0x9421c3c88d1691) (w 0xb24543887d0526 0xa9c5bb4293845a 0x21f40a688588717 0x14e0298762872f)) (q (w 0x1c13380f904d5 0xb2400740f984c6 0x1e0c08f87d0874b 0xa0c0a582610b52) (w 0x2aa414f82a90016 0x2c342e2854f0bfe 0x52e5548721074a 0x104c47784f30015))) (q (q (w 0x2aa439083a50b2a 0x52c3cd84e5001e 0xef652e800a876b 0x1e6c27283b50552) (w 0xc7c199414b8296 0x17741b885da8667 0xc842c485a5158a 0x2a741ff84010196)) (q (w 0xdc614f84130b2a 0x14f4579818f05fd 0x17c42b885b90a7e 0xdc4236870b0bde) (w 0x98c00384e10f26 0x2a0c7c00f0f2e 0x165420988ef0cd6 0x543b142ff801e))))) (q (q (q (q (w 0x2c7c2368531153a 0xc8429d819f0be2 0x12ac44284d51726 0x1e0c02482ff0f26) (w 0x192c0a68153051a 0xa84153887d174a 0x104c0c788ef0016 0x1e5c13180070b2a)) (q (w 0x1c8448e879b001e 0x24743cd821105c2 0x2aa40a580830e42 0x1d920a5c3a50026) (w 0x17d45418bbb08c2 0x13ca0c7c00f0832 0x20c00782ff8552 0xdc61d2814b031e))) (q (q (w 0x10641b88a810e55 0x2a1b8caa90296 0x52c20c83711556 0xed6584814a86e3) (w 0x1c8c25584e1051d 0x173c483850b086e 0x2c15485b313fe 0x2c3e780830506)) (q (w 0x20c1b883b50506 0x2aa41d2814b031e 0x52e00a87c08107 0xbfa0c7c3d311f5) (w 0xb243b4428f8592 0x3c0098ae286e3 0x104c5b743b58826 0xd4019856e878b)))) (q (q (q (w 0x1a943ba86b30192 0x2aa420983b5078a 0x1dc00580830212 0xed62e28083090a) (w 0xb2450082ff0015 0x3c1da872b0bfe 0x171404184851552 0x20c2428076876b)) (q (w 0xaa441d40778b8a 0xed400780770016 0x1dc2728a5c80ef 0x3ec56b80f0876b) (w 0xefc0398763013a 0x104c106897d16de 0x53436286a506ea 0x1394009887d05fe))) (q (q (w 0xb840fd82e30212 0xed400582a90106 0x3c5548077074a 0x14ec5d7808280ef) (w 0xbfe209896e813b 0x2aa404e86c5071e 0x27417f86da813b 0x1b4a04ec545071e)) (q (w 0x28a4209832112de 0x1e9a04ec083013a 0x1c8c2098bbb107e 0x2aa403b87ab001e) (w 0x2dbc02b876285ff 0x1b4c17f81090d66 0x15e04184130026 0x1e0402b8a750f09))))))))) (q (q (q (q (q (q (q (q (w 0x15e04e80770f56 0x15217fcbcf0fad 0x1e4429880559776 0x104c52e82ff0ebe) (w 0x12ac04e80771552 0x20c02b8a2909c2 0xdd60c186ae85ff 0x12ac2ca88ef00a9)) (q (w 0xe3e298805589c2 0x17fc5c3830f00a5 0x4c2428aa9071e 0x28a429d800f0592) (w 0x14e2098a830106 0x2974029814b1181 0x12ac27082ff07ba 0x1dc554809d00ae))) (q (q (w 0x14c10686d280a7 0x102c5d4824280af 0x21fc2a585d50352 0xd2c2ca8bbb00aa) (w 0x28a42558053068a 0x2aa400782630106 0x104c54184e114ba 0xe3418a405580ae)) (q (w 0x15742608a250076 0x104c54180550bfe 0x15c25584e11452 0x20c2428053068a) (w 0x83436f40538026 0x15603b85451182 0x15e0928ad90f21 0x15c1b283210805)))) (q (q (q (w 0x154178858d094e 0x2c27284ad0b2a 0x2aa43978053007a 0x15a02ac0770106) (w 0x12b42c684a7106a 0x15e0d58056813b 0x14ec02b83d106c9 0x1394256809d05e2)) (q (w 0x2aa43978053074a 0xd041a280770106 0x1dc01e800b00aa 0x1f141088bb680ab) (w 0xf4005812500aa 0x14c03b8aa90e5e 0x15e180871e80ab 0xa4a03bc9550925))) (q (q (w 0x2aa4395878d024a 0x1545dd8053001e 0x14c1088b04801f 0x27402b8338813b) (w 0x14c55480830756 0x3240058059001e 0x104c02a880f1556 0xdbc5b682f4801f)) (q (w 0x7c00d856880a7 0x20e1c1867880ab 0x277204ec2b70015 0x11c4247414b8a7a) (w 0x115423480548357 0x2d7c0ea8b928487 0x9040d042b7829a 0x9065bc89388343))))) (q (q (q (q (w 0x38a178c00f0e49 0x1022071c3d708fe 0xeac30b848f08de 0xc3e20680ca85ff) (w 0x25f212dc25b0015 0x2cc40d5434186aa 0xd1604286c48357 0x21ea1a5c44d12f9)) (q (w 0x11045178ae9137a 0xd96238846f0b66 0x121c326868f0a85 0xf545b3436f8736) (w 0xaa44c789fe871b 0xe961a986c4871f 0x24144be845d1701 0xefe1ad8842876b))) (q (q (w 0x10ac1e2c48112f9 0x8ee11d800a87a7 0x7645e48ba7049d 0x15620ecc2e305ce) (w 0xb921eac53f12e6 0x6d44c743db9756 0xa9c45d82e713fe 0xfee58d800a87f3)) (q (w 0x2a099c1330015 0x96400542838506 0x97612e800a84b3 0x2a13ac2750015) (w 0x984005425f84be 0xa06140800a84c3 0x2a09cc1390015 0x9ec005427984f2)))) (q (q (q (w 0x8de11b800a84f7 0x2a11cc2390015 0xacc00542b18562 0x4ee09d800a8567) (w 0x2a0a0c1410015 0x9141434145828a 0x51e1228146850f 0x2a12bc2570015)) (q (w 0x70400542bb8576 0xff645f800a8383 0x2a202c9470015 0x22dc005441590f2) (w 0x10664f9800a882f 0x2a214c9450015 0x1c04005442b9402 0x11de4f0800a88b3))) (q (q (w 0x2a23ec8a50015 0xd3400544999566 0x5260a4800a869b 0x2a252cb5d0015) (w 0x2c9c00544d195de 0x136e1228b1e89af 0x291a270c8050015 0xae400544e5848a)) (q (w 0x13a61228ac88573 0x2a0e4c2450391 0x278c00540198032 0x4c6122813089ff) (w 0x2a28ecb210015 0xf4005445b88b6 0x7d612281f4807b 0x2a0b4c24502d1)))))) (q (q (q (q (q (w 0x9140fc4115822a 0xa5e14b800a83f3 0x2a0fbc24503ed 0x1d400540b5816a) (w 0xc24416812a8017 0x1e3c007878680eb 0x17b404187ca8257 0x61419b42458b66)) (q (w 0x16841e743099662 0x242419b452f8a9e 0x2b6c1c3453782fa 0x2d3a2a2c5b30ff2) (w 0x155c5a3828912e6 0x1fb43f8884515b6 0x97a2a6c5b316c2 0xa62158c2390562))) (q (q (w 0x10c430742998546 0x9ec13a43f787ee 0x157600988508aa3 0xab40bc81b91089) (w 0x28b453e45698242 0x11ec0fa456f8b3e 0x2b2a0fac411001e 0x48435c4583822a)) (q (w 0xc044cd876c8b2b 0xfac1af80988b33 0xa9c5af435f87ce 0x147a0cdc19b132e) (w 0xaa42e789ff06c2 0x169621b892e8b47 0x219a12dc2bb04b5 0xb8a0f1c1df03c6)))) (q (q (q (w 0x114309438d871a 0x11bc21d84908b4f 0x275452488208b53 0x1a1c34589bb0c1a) (w 0x147e2e4851f0c2e 0x23321e2c47f0789 0x182c2d5c40d07a2 0x9ec1c245af8b66)) (q (w 0x10144cc43858b3e 0x1fcc23686c5124e 0x16cc420829f04be 0xe1438c8a730b0a) (w 0x233414d818f12fa 0x16bc1e8840d14f6 0x10ee21d86628b5f 0x16be2d7828d0e5d))) (q (q (w 0x2ae22ddc2f10e59 0x6fc28f45c18542 0x110443d81130512 0x44e2d987cb15d2) (w 0x6be4018b79035d 0x6ba144c2cb0ddd 0xae20d7c8450a2a 0xb6400e813103d6)) (q (w 0x12ac26f8be30bee 0x41c1668088803b 0x1b144e384f90ec6 0x1f2c41582c117d2) (w 0x166c26f84ab0dc6 0x2263928411044e 0x1cbc2fb801d0695 0x1b8c11384110112))))) (q (q (q (q (w 0x27b4529401d8e4a 0xe401d831517c6 0x276c3dc86c50d4a 0x44c39785251072) (w 0x1b8c393801d0e42 0x1c7c25584ad0e36 0x1c9426f854f0b5e 0x25f42fd8290803b)) (q (w 0x17142cd800f11e6 0x3b43908411076e 0x1c9400e871f0e56 0x2da42b740898b5e) (w 0x244416086c508f6 0x1fd438c84ff0952 0x3b43908089042a 0x1c7c392801d0e56))) (q (q (w 0x14f408640898b5e 0x4c62ef826d0b62 0x2f2a0f5c1b510c1 0x11c0cd8b5f014a) (w 0x2134144898d0592 0x1c6c393822d0fb2 0x9b600e872b095a 0x294c29883250cfd)) (q (w 0x10144318a71118a 0x276c35286c50576 0x166c25586e3090a 0x1cbc392800f003a) (w 0xd0432642918112 0x23cc26e863f0642 0x14ec29e814d02ae 0x17c446480470b72)))) (q (q (q (w 0x2fa43ec82890fe6 0x9b414887210822 0x12ac38d872704c6 0x1c9400e872b0b36) (w 0x200c14f8b5284db 0x209c3e9853d0262 0x2f8a098c2890be2 0x11ec2b7849d099a)) (q (w 0x25f425582c10d8a 0x166c20888f30952 0x17bc2dc81308523 0x4c414883a48263) (w 0x25f44c683550a62 0x1c9c20884a911e6 0x1cac2cd84ad0e36 0x9b438c80890e5e))) (q (q (w 0x2b4a098c725003a 0x29c415a8b7f0c02 0xf144914291801e 0x1b1414885330a62) (w 0x4c439089db0d4a 0x1c64044872f0dc6 0x76392801d04da 0x1cbc044cbe90fe1)) (q (w 0x23b427f41318a76 0x16bc38f813104db 0x9b439741318e5e 0x1caa136c5af0e3e) (w 0x12fc28e82fb115a 0x9b4476887b0a16 0x12ac09884d30636 0x1c7c39784410b36))))))) (q (q (q (q (q (q (w 0x2af428d426d8b5e 0x192437086870372 0x130401d831506aa 0x6e6256850b097e) (w 0x193432c82fb08a1 0x20e401d831506aa 0x2c2c3958525097e 0x1c6c2e2846f0372)) (q (w 0x9b425585af0e4e 0x5a215cc01d08e2 0x2fa45b384ff0366 0x121c1f285730bda) (w 0xc541aa89d50572 0x20e425f803b05f6 0x1cac11385470a4a 0x11bc23881b91616))) (q (q (w 0x7438d86e30e4e 0x17142d7871f0b36 0x5a6255826d0a76 0x12fc2608aa71331) (w 0x1b142558a5708da 0x6e62cd8169003a 0x17a458082650e31 0x38c585822b0362)) (q (w 0x25f4395887f0b7a 0x142c29985310a4a 0xc840a686c50372 0x9b40b484d309aa) (w 0x166c255801d0dc6 0x21fc115884c81c7 0x166c255853112fa 0x15343fc808282d3)))) (q (q (q (w 0x1c9c0b4872f145e 0x1cac285801d0e36 0x53438c85af0e3e 0x153429f85448107) (w 0x21d44be4169945e 0x1b8c29985310362 0x1cba0dcc59b0956 0x13fc58081b902d2)) (q (w 0x1c6c393872b0106 0x135407185af0e3e 0x12ac26983210636 0x6c2041c50b0b36) (w 0x166c2558b0110ea 0x6e62c5834482d3 0x164c21981050d89 0x5b40f681ef0372))) (q (q (w 0x149c4be83d702d2 0x11b437180830a52 0x295c0718721003a 0x12ac26a84d30642) (w 0x1645ed40838b36 0x1cac1978335075e 0x5b40e781e703de 0x134c18d84d514ae)) (q (w 0x5a42088acc82d3 0xe401d8999177e 0x20c25f84c105f6 0x1c842d7801d08da) (w 0x166c2558a5701c6 0x152c0cf81f68107 0x127c1c48be30abe 0x11b42e28411093a))))) (q (q (q (q (w 0x38c39084ab003a 0x139453241698106 0x155428584da8373 0x12742a58399033e) (w 0x104452786a5076e 0x5a439781b90e56 0x1c84255801d08da 0x5a6041853b01c6)) (q (w 0xc9c33988f30031 0x1b8c20883ff101a 0x74236859b0956 0x5a404180e30e42) (w 0x20c29d808881c7 0x38c397816909fe 0x255c530872e8107 0x17a420881db05c2))) (q (q (w 0x8541d78a4f07b6 0x1d8a044c71b0d4a 0x2242cd8411053a 0x1b8c23684df0e56) (w 0x226041801d09fe 0x248c58183b10d49 0x2cb40cf82d302ce 0x1804476872f0d8a)) (q (w 0x11b437180890e42 0x20c26f872b003a 0x13fc00785af0e3e 0x104415d8a708113) (w 0x644be86730a62 0x21fc26e83270642 0x9ac29d822b029a 0x1b8c13b8a8704ce)))) (q (q (q (w 0x166c255801d08da 0x1c64007808309be 0x105a071c08917d2 0x180415d85e10976) (w 0x23cc190801882d3 0x5a420883ff0ec6 0x12ac00e846d0dc6 0x20c26f800f0b36)) (q (w 0x6e60f684dc82d3 0x142c2d888f70c01 0x7545878adf165a 0x12b44cb819b053e) (w 0x1a342918b0e8337 0x18f41508b5f05fa 0x4bc41e8bcb07d2 0x66c00180a5079a))) (q (q (w 0x5a443e822d008e 0x1b8c393872f01c6 0x137c39584ad0e36 0x3c2d7871f0106) (w 0xe0448be90e32 0x27543908411093d 0x17ec56f82a30c9e 0x4742d982d51116)) (q (w 0x1c9c5f480030b8a 0x1cac00e846d0e36 0x16bc38f808309be 0xe0448719001e) (w 0x127200ec65908a1 0xe8c19740838822 0x232c171408985fa 0x5a60a68a7c81c7)))))) (q (q (q (q (q (w 0x1c92001c0030e49 0x25f436283530642 0x66e001845f089e 0x73e2cf83d9080d) (w 0x79e43380470fb9 0x7de0018437108d 0xfd210acad70005 0x51433f806100fa)) (q (w 0x156c202850b098a 0x125423682df0d8a 0x5bc39583ab01da 0x10dc38f88a90d4a) (w 0x66c00185c50e42 0x7dc27f84ab0b5e 0x10a433f416f842a 0x11ac0a28a57085a))) (q (q (w 0x137c5c384c30262 0xc2e2872102de 0x12ac0fb819b0b5e 0xe41b580ee8263) (w 0x3bc2cd813081df 0xc2e28215053e 0x3be39285af0336 0xf3402280bb07d9)) (q (w 0x2241f5885b08a2 0x4c61d582fd0962 0x180415a853317b9 0x1c640b388971712) (w 0x17a426e814d10ce 0x166c09882ff0a76 0xbc439284ab0642 0xeac247846d0d8a)))) (q (q (q (w 0x12b438d86e30a9e 0x1c7c0cd8721086e 0x11a44be83770b5e 0x3bc397800308aa) (w 0x7de02483f282df 0x5bc39582270e49 0xc22a846912fa 0x28aa0b7c0ef0e5e)) (q (w 0x284c3de42158826 0x41c080886d01d2 0x1a9420283d30102 0x5bc21b88a90d8a) (w 0x11a44be819b0e42 0x3bc397800308aa 0x5bc077872f069a 0x118449c872e8007))) (q (q (w 0x3be0018723086e 0xafc5878adb0481 0x5be28685b31116 0x235200ec64d0039) (w 0x82c521855b0756 0x1241a6419b8a22 0x2fa4022864b112a 0xce4197828912ca)) (q (w 0xe745b18b3b0be2 0x5bc39780570a7a 0x16bc38f80030e46 0x17aa120c7270e36) (w 0x2bcc2dc89cb083a 0x2cec2aa85590406 0x27f405c86128407 0x2b64259802700f6))))) (q (q (q (q (w 0x197c2698637094e 0x1c94228859b0cb2 0x11418d82030a76 0x1c6c3938339065e) (w 0xc39185af0e3e 0x3bc41580828407 0x80c1cc83ab0e42 0x168427b80570482)) (q (w 0xc39185af0a9e 0x1fcc40884d68107 0x16e420e811f0252 0x14440cd8a430972) (w 0x1c9c0b7872f0106 0x16bc38f80570e36 0x1d2041c0030e46 0x20c2dd40758176))) (q (q (w 0xac12589f08107 0x1db44a783eb067e 0x210430b85170a32 0x1c9c397844110f6) (w 0xc39180570e36 0x180a05dc5af0e3e 0x22431a8339008a 0xf344bc812d0b02)) (q (w 0x224c0df80ef8056 0x253c43786170eda 0x18f40c684b882df 0x66e21f86f512f2) (w 0x16c42b88a0f0bbd 0x6ee0df81ba8407 0x19240cd868712c1 0x10dc21f82030b6e)))) (q (q (q (w 0x6ec14f894f0b8a 0x66c0b783ea8337 0x15c42db416f8b8a 0x12e425b89790337) (w 0x16dc4bc84b28483 0x92c1f485730aee 0x5bc12a843f0482 0x5be4a785c50376)) (q (w 0x19642b8836f08a1 0x10fc4bc864d0966 0x1484024868884ab 0x15c419784b3063a) (w 0x10fc12a85b70736 0x2432f845084db 0x16040448339008a 0x9b4437861712f2))) (q (q (w 0x1c9c49d86f30252 0xc391894f0e36 0x224a094c5af0e3e 0x21bc30b83eb01de) (w 0x80c2db40ef929e 0x1714077843704aa 0xdbc00e40ef929e 0x15c421f801d8b6e)) (q (w 0x9564a784b31486 0x72077c1bd01dd 0x12dc3b689850ae2 0x4a415d825501de) (w 0x1c6c393894f02de 0x20c001872300ae 0x2ec2e285af0e3e 0x104422683b4803b)))))))) (q (q (q (q (q (q (w 0x145c05dc72f0bee 0x20c39580030e46 0x2252077c01d0e42 0x11442bb865f0012) (w 0xcbc19c84b3008a 0x1c7c38d80ef0b02 0xc39185af00ae 0x228c4be40098676)) (q (w 0x1cbc2fb846108b2 0x1c8c2d7871f0d42 0x1c84041872b0006 0x260048355003a) (w 0xfa415483cb12f1 0x22c44bc40ef9276 0x25e2094c3cb07c2 0xf944ca857d0842))) (q (q (w 0x3bc12582490252 0xc7c2b640ef837a 0x19644fe8001004e 0xf2c19f864d0c7a) (w 0x15b2094c57715b2 0x342144c33906f2 0x10c20882691022 0x4b431a86030082)) (q (w 0x4a41448059004e 0xf3456c84b3037a 0x1c6c393857b0aee 0x1c8c2d780570e3e) (w 0x2400e87210006 0x186c05480bc81a3 0xf9425989fd0c76 0x524397802b00ae)))) (q (q (q (w 0x225400e8721023e 0x16bc38f80030e46 0x2f2054c0830e56 0x186c40882c70e12) (w 0x18d431d82610c1a 0x22bc15f812d053e 0x15e42b884af03ae 0xac02b87270152)) (q (w 0x1c8408f81490e5e 0x1c8c0688895003a 0x1cac2d7871f0006 0x1405e40a98106) (w 0x1d0430c865b063e 0x17dc15d85e0800b 0x23404782e68253 0x14000831e811b))) (q (q (w 0x11441d9808d0ada 0x1d04326865b0cde 0x2cc41974005965e 0x1664002808d830a) (w 0x12e428581290e5e 0x22541f284370152 0x1c7c38d872701a2 0xc39185af00ae)) (q (w 0x7439080830e56 0x9244ce40058012 0x24ec45984af0b8e 0x1c7c15488af0de6) (w 0xc39185af00ae 0x20c39580bb000a 0x205a001c01d0e42 0xe7c177400588ba))))) (q (q (q (q (w 0x1c1fb864e8013 0x12c2b6401d84c6 0x168426340438086 0x16d421e405782e2) (w 0xcbc01285a68107 0x1141ac408f8672 0x9619c832f004a 0x76a054c0d71285)) (q (w 0x11c36c40bb8592 0x15d42b9884d07d2 0x1d32068c277067a 0x1104095412993be) (w 0x52643d875c825b 0x82600a82091419 0x268a124c07f13a5 0xcfc1c6829912e6))) (q (q (w 0x4241d485a90cc6 0x65c00142698b66 0x4ee09d8002832f 0x26211dc23b04b9) (w 0x1a0a04cc6ab0356 0x19400141ab88ee 0x104c00786ca80cb 0x64e0c9800284bb)) (q (w 0x2b1213bcbb30005 0x1942144c48108fe 0xb8c17382c5040e 0x26fa14ec4350452) (w 0xb1e19e82b98706 0x2b7a166c575104e 0xac05f42ef8596 0x2fe3ee81e70057)))) (q (q (q (w 0xb42178c27b16d5 0x79611b81e507fa 0x129217fca8d0da1 0x31c01984d108fa) (w 0x1a7218fc01304f6 0x31c08a81e511b2 0xbc4368801304f6 0x1b0c3e54325863e)) (q (w 0x11f413a82c111d2 0x4c11b80610b3e 0xf413d8115018e 0x23640104275869a) (w 0x45413a82ff03ca 0x9ec1928109018e 0x79618f82f10026 0x10dc16d8b3f10f5))) (q (q (w 0x9d61cc84a114f2 0x1a62002c5f70009 0x2a9c1438a2317be 0x165c1ad840085e3) (w 0x1c3218fcaa70826 0x41c45c81ed0646 0x1a6403f807300c2 0xaec4628a5301ee)) (q (w 0x1bac553831f05e2 0x3f407842f190c6 0x24cc2ef431f80e6 0xaec20982868647) (w 0x2e1407b8bdf0192 0x1f404b80ff01b2 0x22e418f807300c2 0x25e37588630902)))))) (q (q (q (q (w 0x104c15d8249050d 0x288c5b788c500ce 0xc7c06b8698863f 0x1bac04b8a5301e2) (w 0x218c24088b900e6 0x2bec03988a6812f 0xbc43bb88070492 0x294c0308863012e)) (q (w 0x924529431f8dd6 0xbc434c806b00de 0x1bac18f8097154e 0x11a422a88b8812f) (w 0x92404b86c88493 0xb5c0f383f28493 0xc4e233831285e3 0x167c20380fb0905))) (q (q (w 0xc7e27687ea81f7 0x1c744a781bb04d9 0x49413b83010eda 0xc33e82e90996) (w 0x9de00982f28377 0x1a12179c59f0edd 0x3ec24b4325851a 0x1b0c24783990f9a)) (q (w 0x8407b859f086e 0x51c149856b0d32 0xc08f84e90392 0x1a4c18f8525098a) (w 0xbdc17a827705f2 0x121434283250d06 0x3ee0098349069e 0x1a0419281bb0d05)))) (q (q (q (w 0xb2400641bb81f6 0x2df419c80450d32 0x3bc01085810112 0x6f413686171152) (w 0x954379893b095e 0x132c33e816f129e 0x5c407d86810602 0xc9434182e90376)) (q (w 0x92c1f4400d8d0a 0xb0c25c889b05c6 0x27bc33189790d16 0x2ac4180894f0cc2) (w 0x144c2014021845a 0xbd4006869d0822 0x28fa006c01305ee 0x11ec14440ef8902))) (w 0x14e4d7805281f7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1376296),(2,1139543211977056444),(3,1491011),(4,262468981064691778736762175492),(5,1153058410315055156),(6,657599221734539317),(7,2040039),(8,8523427205130032005267),(9,163),(10,119860593524869),(12,76473007717344430653481012),(13,119860593524871),(14,2150079035656135283372299070357508),(15,119860593524883),(16,20605305827015622301593571747319685152),(18,360325357074817042),(20,37936372719621),(21,378322711207911430),(28,14228693133),(30,16912449588),(33,55531041775623),(36,14647097636781151133702),(40,876598),(41,1013431426019287174),(42,131956026753228),(43,72543998330661192144855057),(50,9195020328),(58,55531041890309),(59,20605184110272661353157096541172285472),(61,269902968825057839341090422788),(65,68725584339004),(66,1126023616599310495),(67,309517050082190010890668589097),(68,53332018831430),(70,8389255236),(71,15089796977652427563026),(73,9076811512942608089223),(74,1026908135946821732),(75,9335043393281284251702),(76,2535563673064633013027608228978732),(77,563005485268770869),(78,103915527094324),(84,11946680467),(87,50583239294995),(88,309514329667076999896671682592),(90,1085494519158644788),(91,170161456398450072011575910210939197538348),(93,68723906371637),(95,3099332257800228478997),(104,4058666539571514605572),(105,9076797938913417756692),(109,609136323133165821067845468208),(112,32989308706842),(113,4161118240),(114,1004404982089474194),(118,563012082338611285),(119,118761148637319),(124,32038821863774984626946052),(125,122609238007904),(129,2535563673064706822519151753879605),(134,302087596051906424127971934258),(135,26643038307),(136,27381235811),(137,309518863655454435263457697858),(138,14161469492),(139,50583239565331),(140,8191327233668063297670),(141,1035949974583124167),(142,68727060734029),(145,382836208453361669),(148,9298113876332685008950),(149,14228062292),(150,954831848533139549),(151,88255274419400942389723140),(152,279803768724205355301694095413),(153,95119098552372),(156,92919806599220),(157,125905154768936),(159,1819512527131058208),(160,125905692565556),(162,125905155432500),(163,774711505958502453),(164,1135007168904003638),(165,309519166071417308204323258414),(170,30240126918663),(171,1324083581899038726),(172,563012081197359145),(180,104465887019047),(182,819750800968704134),(187,508950742452011053),(192,441403896880578610),(193,53330005270545),(194,8389255239),(196,262461726587279241499545739270),(198,10773132750418941878293),(199,14698610901),(201,8560118003803140194344),(203,8560118009300698333224),(204,1819516378978623520),(205,54432335781956),(206,1806001728584532012),(208,9076816011044274528403),(210,1567320846489067599),(211,16039501879),(213,4300326442039347887707576255348788),(214,1843413),(215,20771479608893504033081705863133478958),(216,102266259734690),(220,74357719596934552016642223),(224,9445872477611964604468),(225,4058562949632722518030),(226,8892267488468435869832),(227,9396002877),(230,20605244964928205628136989178802282516),(231,122059079737491),(232,6241755206),(235,68727664844845),(236,2150158270771006118242927549612052),(237,68723906428981),(238,30239925592079),(241,61026586763311),(242,12281348129),(243,34088551882759),(244,15905824860),(245,270246217769164845),(249,1252034784960856082),(250,8523409172036402274357),(251,982956431121395484359301439494),(252,1117011467058683957),(257,9335043396577402855492),(258,1382797305294131241638663877734593204490584122),(260,72846340952475784269037701),(262,16711901343),(265,279806488991811963850456473632),(266,139104932995304),(267,277330607474187983474303238160),(270,1085469776657268881),(273,67793163363561775000773786327532978220),(275,132506655170767),(276,1842030525804879918),(283,12282388532),(284,12550823988),(285,101166076813364),(288,20605305814635012724625206040823431204),(289,139104328851662),(290,37782843005095835486142526),(291,53330340814865),(292,1139523967637397558),(299,103916265316404),(300,846777896962129972),(301,139100570402868),(302,2039955),(303,103366039732276),(304,103366442385460),(308,4612163453319438155793),(311,104465954168998),(314,77379554490037280816373793),(315,108311694327940),(316,101717107875892),(317,12416639028),(320,12416524340),(321,16711622708),(323,1116994424628641845),(325,33539064520726),(326,2072789),(327,68723168157737),(328,5132043912277876361743056367796383),(329,46732935602212),(331,103365100068916),(332,1842040974185308206),(333,1745092),(334,1842030525267910688),(343,37480611392548597437677612),(344,12550701108),(345,139100906020916),(346,139100905914530),(347,334877730596168020177704891170579147972614),(348,4132570624300272697388),(349,16980090932),(351,8389492795),(355,36876369996792554896867372),(358,33852210606713775256354860),(360,860288145685758111),(362,68727060529207),(363,382840056878374933),(364,9335137996365679403184),(372,80273342496835),(373,32039855016569794759639046),(374,1837520330114523198),(375,8188207151),(376,32039928803546089128386613),(377,100617260679231),(378,896305396087570564),(379,950348591616016516),(380,124804368744580),(383,123155906691105),(386,508962289739964421),(387,16107004001),(388,8389255176),(389,1031448024223228109),(390,981903480318443653),(391,1745080),(393,139103053660244),(394,116561924366468),(395,125358017388676),(396,454914145603985449),(401,76473265985273360310304932),(402,959346993972412540),(404,126457663250566),(408,1108012516020707487),(409,12027637466914334244870),(414,8188182583),(415,15053020595190753755202),(417,923326993851793540),(419,414377898989232148),(420,932334193106534532),(422,16980041780),(423,986377388634980484),(424,8560329690577946525758),(425,15101116575),(427,68725181653069),(429,972893528861589649),(431,2211045117894790725774589156491284),(433,118754034491462),(434,2535578531065482733678795216699458),(436,563005484463202345),(440,62128916979729),(442,7822068058931142778921),(446,10335911997),(450,1499188),(451,170161456479584663999728471862468642512942),(453,2292187139941215088357867507892277),(455,68726724927524),(456,15436669071),(458,1013418777608503428),(459,8560329703774233223221),(464,123314603042287727034376258),(467,508960089911697440),(475,1013430876934627473),(478,16712007732),(479,9076834030937523241105),(480,9335137992517053251729),(487,9150666050372171538449),(490,67077793251375),(504,127008492945618),(508,68723033874464),(509,139103321554996),(514,10671513652),(516,2515298598550835422096582739853378),(517,16711909589),(522,56826302378620841930293300),(523,9445872497403912028212),(524,69520909266096796042592308),(533,17181909044),(535,16107003945),(536,26391030841351),(538,3154452512),(541,1002769214664167623752805875778),(547,12282224787),(548,32038674285319895036256262),(549,307041169708493863709275947074),(550,1153060607929049304),(552,179225764675652),(555,999896435129573518),(556,140754468692020),(557,101167352037428),(561,980480549862111492157183737897),(571,6788964824610048221236),(574,135252212572212),(587,1085481871016599694),(588,6788964824610383765556),(589,77380144799411771899838671),(594,828757999954968628),(600,53332018872397),(602,37782400256209871622914109),(606,1049457474729033893),(612,123704857116804),(615,1013422079700615327),(619,139100570288180),(624,139100570148916),(633,279256165937225769),(636,1044962122311065735),(639,15503646772),(641,22542538678277),(642,9076797992246778978470),(643,26391030702085),(644,53330475032593),(649,135799485022340),(654,596759038729724023150413791284),(662,13429734148748914237484),(663,1031390842704961553),(666,1080994217999433916),(667,609138438938087785239549386760),(668,633901471333153050184327233708),(673,1648384541343858766),(678,4612194985665668923458),(680,135252682399796),(681,860288146155643045),(686,972857792854523958),(692,562979093499682854),(693,2751758353),(694,55531042029576),(704,55531042119757),(705,122060287696948),(714,490921499461754888),(721,110016861820450416187842604),(722,1153045214161264733),(725,1744989),(731,67076719501380),(735,9445872508950931685538),(736,3959857172),(744,68726725247036),(754,68727664525357),(772,1787965337157812228),(774,1751958533056086060),(776,3318039),(779,6510313551),(782,83722024154955344087973954),(783,3186967),(786,891803996355960967),(787,1153060608666992819),(788,3350807),(789,216060074876946),(790,37480611550193828399530053),(791,3318043),(792,3350811),(796,3252517),(802,3350823),(803,1769972931565568044),(805,1783483730447679532),(806,14499618272979467206722),(807,1819512527466643500),(808,1842030525603495980),(809,5132063720829662184311000338145400),(810,16912310364),(811,29140078370836),(813,3252551),(814,3285319),(816,53332018831392),(817,14942340130748496445506),(818,14610298737421724516418),(819,1040450275474071687),(820,549500733499228204),(821,454893802491289620),(824,50583239294981),(830,80273342496875),(832,1026900988382969956),(833,954843394345042004),(834,1134987379439861884),(841,131951194325124),(843,55531042136100),(844,819735405523927094),(845,126453636186244),(846,1008886589873487968),(848,68726255427661),(853,67),(865,9076527747678075912287),(870,86871217586308),(875,633901773380108981307044020383),(876,234199826416320516),(880,307042076661112988414421516332),(884,319784162389303300),(886,116561924366501),(890,123314344747336099095494722),(891,1031448574247338157),(892,77380586962747861326274601),(894,9445872508401713119420),(897,68727060684848),(898,1139532215988297893),(899,9335137995816192155860),(901,6308716599),(902,7305658338148032249991),(905,33539064520742),(910,454900949786730537),(922,2150098844208105591415721020260358),(933,1117012568181407864),(939,1139536064882180192),(943,981901280825409620),(945,1040453574210109572),(948,62128917037073),(950,55531511914532),(952,123709890478204),(953,454896551270432809),(956,932341889620869256),(958,1116972980930379896),(965,626470506108656417141298733076),(978,135254628827295),(983,127008090243207),(988,1085497268072390852),(990,860283745827127432),(996,2435217943748256251908),(997,8389378110),(1001,6308913214),(1005,1013430876934627527),(1006,34088551882774),(1007,105015374364819),(1009,8744711522236567945300),(1010,114358941237381),(1011,8892253977669553758348),(1014,8389509214),(1015,563017029335531597),(1016,8389509182),(1017,8188051511),(1018,8389378103),(1019,120960037634193),(1021,30240126828564),(1022,30240126607365),(1023,3691380768),(1024,9445872508951536042172),(1025,262470492037476332793191841836),(1029,62126433837088),(1033,4612190479864199364668),(1036,1153060609002676412),(1038,101167352037523),(1040,6510305342),(1042,116010826260646),(1043,6308741171),(1047,14497259716),(1048,596753900130786247992323219591),(1052,1139543212379906212),(1053,4026982432),(1054,32989040254996),(1056,8389361724),(1057,135255367024850),(1058,8389492796),(1059,8389361717),(1062,3691397158),(1063,170158797699029968320838334887631020982304),(1066,277332120402534598015944507438),(1067,9445872501254350430382),(1068,1044962122042753190),(1069,62128917086216),(1070,9335115471767049961634),(1071,130299711848496),(1072,32989040255012),(1073,16980336799),(1074,9335097462319832735908),(1075,34088551882790),(1077,454917442998018089),(1078,999899184512622734),(1079,486444291267928132),(1081,131951059804241),(1083,454892702644117542),(1085,8389492828),(1086,3691421734),(1088,486444289657053225),(1089,8855464076159572877366),(1091,68723033899040),(1094,563017031214342189),(1095,8191286713917142982801),(1096,55531511914516),(1097,55531511914578),(1098,55531042127892),(1100,1108009767845454002),(1103,626473226191728011715559022639),(1104,1026920776303419446),(1108,6510313489),(1109,553977392339886100),(1114,55531042111558),(1118,382843355278901268),(1122,120958896709765),(1123,9335097462319832473764),(1126,118761551708253),(1127,8560320698775009263749),(1128,454892702174330888),(1129,68723168157732),(1132,115461003141267),(1133,117110270582931),(1134,2039991),(1136,14899912887),(1139,1153060607929024671),(1140,945860937055060115),(1142,68725986992181),(1145,135255031505112),(1147,1139548160517742780),(1150,563003285440143392),(1154,1153054010859258063),(1161,123709353812127),(1162,9335043388884110295199),(1165,1135044007711178792),(1169,8191178622027722645649),(1171,14899937415),(1173,1139540462862303355),(1178,16980426977),(1179,1135032458745126981),(1181,382843355748802580),(1182,1139540462862303411),(1183,62128917176382),(1184,1153054010859307213),(1189,62127776063527),(1191,53332421550148),(1192,53332421550112),(1195,16846094398),(1196,1117015316825890936),(1197,508962289739964424),(1198,3691388975),(1203,279806488954918483400625504304),(1205,8389484636),(1206,14497128581),(1207,118761148956831),(1208,8389361723),(1209,8187682863),(1211,6308634671),(1212,307042983687519092713074475052),(1213,14496702599),(1215,68727664771117),(1216,68725651152941),(1218,55531578957860),(1219,61028264697864),(1220,876638),(1221,882795696649994373),(1222,770107),(1224,67076719501344),(1225,8389091360),(1231,1819512527668027438),(1235,135254830153907),(1236,1040455223477526675),(1237,67076719501374),(1238,7181475908),(1241,8154397726069541183630),(1242,9445872513899338105005),(1243,1085494517682135185),(1245,2271899778577775274351287710793772),(1247,4132570614954423861292),(1248,12064648055249806393410),(1250,1819512527466668073),(1251,8892375605650314944687),(1252,262471701406026817888745537580),(1254,1139540462862303419),(1256,9445872508951535780027),(1258,14942340134597927993410),(1259,14610298741271156064322),(1261,6510329873),(1267,139101979771020),(1268,62128917299292),(1269,120960037912721),(1271,53331616104480),(1275,1035949974583124102),(1279,68727664902197),(1282,71335183677961896652873934),(1283,9445872513900143747292),(1284,32040076255883895471611920),(1285,135255031431327),(1287,130298906689604),(1288,62128917299232),(1290,9335174032860353593528),(1291,6494042131301458346120),(1292,62128917282833),(1293,9076834030940744900742),(1296,1085497268072390820),(1297,12349218949),(1299,135254427476166),(1301,1139547611097530584),(1302,135255031177375),(1304,52232909922324),(1305,279798629830038617867136581636),(1307,3691397142),(1309,68725986992195),(1312,549493036112338997),(1320,999912929481842847),(1321,9335043388883439181969),(1323,9076870068535266394247),(1324,1013430876934635615),(1327,74357203052068943559278750),(1331,120960776110213),(1332,4026982448),(1333,11878760503),(1336,76473708756679523212951740),(1337,135254427451599),(1341,118761551708365),(1342,104465887019174),(1343,77380587552798587014054061),(1346,1153045214564909261),(1347,3691421718),(1349,562979093835259945),(1351,1108007568218382471),(1352,9335137996365948010660),(1353,1153060607593439420),(1354,123709555335303),(1356,1135039063399170237),(1361,62129789599785),(1363,122060555935891),(1366,1085480221950484616),(1370,1802453),(1371,1008928926910234782),(1372,32989308690452),(1373,563003285440069692),(1374,62129789739056),(1378,1008926177124515936),(1381,122060287918263),(1382,122060287697043),(1384,454892702778335252),(1385,1153060608667254963),(1388,55531914567716),(1390,130298906443812),(1392,16980386005),(1394,1819522976518586421),(1395,1067476821644869837),(1397,68725852823612),(1398,9335137992517187502287),(1400,8187772975),(1401,279807395833728110513388732462),(1404,15503892575),(1406,2039992),(1409,138001461469350),(1410,454892702644117512),(1411,16711852125),(1413,62129789829217),(1414,62126568210473),(1416,1139531663682060428),(1417,7382458423),(1418,454896551270359060),(1419,10773348932546904498180),(1422,34088887328785),(1425,74357830281905344559308966),(1426,1117016417478754424),(1428,9335178533710396661980),(1430,9445872502353861918882),(1431,68725584339012),(1433,68726255476821),(1434,262472306053435592238002880532),(1435,262463237744567271133242507268),(1436,53331481591816),(1438,118750477361190),(1441,20771337597365468786936038550950920238),(1442,62129655382057),(1445,999899184713949326),(1449,62126568210477),(1450,68727060545581),(1451,307041169819187842248950251586),(1453,67103537242213454141571208),(1455,32038674249289998237229062),(1458,103366643671180),(1459,222108462866476),(1461,1843384),(1463,14496702597),(1464,12282183827),(1468,2535563671855448907461402672087084),(1469,277331515939669825596911108140),(1471,1040432131183337631),(1476,122059885166775),(1478,1076487318427582623),(1479,53330877685777),(1480,136905372803172),(1483,139104060399804),(1485,8191178622027722645646),(1486,999912929481711761),(1487,136903694672008),(1488,262463237855265752722788368388),(1489,1153060609606852813),(1490,30240126918697),(1497,454910295165706260),(1502,1842034377115516977),(1507,3025504733163744821267),(1508,29140078297108),(1510,9076806988449306116159),(1511,1031444175731146949),(1519,12349218951),(1520,1648379042577670222),(1522,72544109497576526230200526),(1523,4026925103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2680475 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8a0b7c0671315 0x13ec5bd41bb8026 0x95627e88548393 0x52a136c4fb1375) (w 0x16cc578414b8a7e 0xb0e3ef88e88513 0xa03dc4fb00f5 0x13bc0014285850a)) (q (w 0x87e10f8002863f 0xa110c2210005 0x4cc0014135826a 0xce627680028267) (w 0xa19dc4e30005 0x894001434189ce 0x86e10d8002844b 0xa10cc2190005))) (q (q (w 0x1ac0014187830e 0x1a6034800280d7 0xa031c0630005 0x9f400141398272) (w 0x9e613c800284fb 0xa0adc15b0005 0x57c001415d82ba 0x5960b2800282bf)) (q (w 0xa0b1c1630005 0x4f40014137826e 0x62e0c58002827b 0xa0b0c1610005) (w 0x64400142818502 0xe0ca80028323 0x51a0b6c17102d9 0x5c427a414782e2)))) (q (q (q (w 0xd160b884f0832b 0xa1a036c17100d9 0x153c1e7417182e2 0x2de27d80b6850f) (w 0x81202bc54f00ad 0x341a64205935a 0x12c4102400d8d0a 0x1f4c4c685f10ae2)) (q (w 0x81616483010fe6 0x1a6410285130d85 0x1324562894f001a 0xd241a782e90602) (w 0x1a0c34080130686 0x1ee434d400d864a 0x1a1413b86930a4a 0x137c34d400d801a))) (q (q (w 0x165442242058d26 0x11b43f642ad855a 0x14ec0f8816d1712 0xbe42cd84d909a6) (w 0x81417b82f5001a 0x4ec26141f18d36 0xbe413b88ed064b 0x47c1c74343801a)) (q (w 0x1a0c50284c30a16 0x341a4834f0686 0xbe413b8205064a 0x8141a9869c840b) (w 0x7c636682f503e2 0x12fc26181cb028d 0x81602d8b368397 0xc921a1c2770535))))) (q (q (q (q (w 0xd0c0d5434b8672 0xd2c3408281001a 0x6ae349827705f2 0x110413bc3950d39) (w 0x341a186830356 0x920d5c01305ea 0x49c05580bd0c3a 0x1db459988911126)) (q (w 0x2ae35084410602 0x19f417484c90d3a 0x6ac00683430d06 0x2f40f88680817b) (w 0x26c34040bd8026 0xd0c341800d03e2 0xbd413b8013017a 0x25cc10b400d8026))) (q (q (w 0x8cc0ef82cc817b 0x2c20d5c26704d6 0x124424a837b15d6 0xcf40eb81aa8163) (w 0x1f120d5c5b30592 0x207400641f19546 0x9ca10bc27d00d2 0x412119c59f04fa)) (q (w 0x11c437a410580fe 0x200a13bc4950926 0x110c238848707aa 0x86c0d842cd8b66) (w 0x8440bf42218442 0x1db40e3871c85d3 0x1cc0e3c1250602 0x3cc1bb80df003e)))) (q (q (q (w 0x10fc14f82a712f2 0x26c4a78881086e 0xba4006876d0e3a 0x1aac02c806700c2) (w 0x49418084110f3a 0x1f0a033c40d0f1e 0x37e3e387110ca6 0x5c406f854f14e1)) (q (w 0x142c5c786bd018e 0x10dc14f87c70f66 0x1db438e809b1102 0x37e09283010f3a) (w 0x816468820510ed 0x37c0338b8f0d79 0x1e74206878f0602 0xaa441e40678822))) (q (q (w 0x6c00a800c85eb 0xdc0a34015803e 0x6c406e800c803f 0x3201bc16702d6) (w 0xa9c5a940dd80ca 0xf6446c82fe82d7 0xbfe405879a85f3 0x233a1a1ca1b144d)) (q (w 0x4f619d84ab027a 0x8821a5c311105d 0x9f41198003047a 0xc46188829a869f) (w 0xd0a1acc13904c1 0x13c513434387a2 0xdbe01a882e86d7 0xa10bc163042d)))))) (q (q (q (q (q (w 0xe13782730aa6 0x204a139c00f0f29 0x1fea1bcc2c905aa 0x2ae2016c02f005a) (w 0x8ec006402f854a 0xa9603280690316 0x64a1bdc2a31411 0x4cc0cb40038006)) (q (w 0xe260ae804d0362 0xe3609286970df1 0x57e1a0815f1645 0x12fc54882d90dd9) (w 0x281c14a85870442 0xce429280131002 0xa5623c849a8443 0x86c2538a0f0acd))) (q (q (w 0xe3e1a0854702be 0x14721cac03b028d 0x6421cfc52509fe 0x241400a41918712) (w 0x4dc2948a208713 0x14cc09b84c0874b 0x1a6034800c826f 0x58422d43a980ca)) (q (w 0x2ef419f416184f2 0x2e41f1808e84f3 0x2e60db8176811f 0x2c615484410161) (w 0x6020bbc2490d51 0x1a40cb4181883e 0x1294158821b0322 0x4ec140823b0672)))) (q (q (q (w 0x1ac13e80ce80d3 0x1ac17c83a88323 0x92649a87b48437 0x216a17cc0810029) (w 0x97a016c02d0ffa 0xf9a19cc4c10b1e 0xd9c1e143af8496 0x1c4050877903a6)) (q (w 0x9f410b800283a7 0xcec25584f902c6 0xb41d58a328007 0x982016c263000e) (w 0x1304261836d1532 0xd9e255833b0276 0x28212cc23904b1 0x1c32038c071043e))) (q (q (w 0x18e193816500c6 0xe7402d831d066d 0x5e408f82b082cb 0xdb60a681ed0362) (w 0x19c211cc2391131 0x14b42e843b18a0e 0x7221d9c4411576 0xed62e785cd088a)) (q (w 0xbaa1e1c14d0861 0xe6c11143c580b6 0xecc16f88fd092a 0x25c430686510d0e) (w 0x26040fe8a3b0882 0x1c05582238882 0x11042e2865504c6 0x81c15582e68157))))) (q (q (q (q (w 0xf3e1bb88028767 0x2fe17a80bf11a5 0x12521e9c40d0375 0x103453d407780ee) (w 0xa343cf43db87a2 0xe9c10943e18552 0x1e421f6c6cf074f 0x28441f68863074e)) (q (w 0x1f1443186da874f 0x28421d3c307074e 0x82c1628841059a 0xb9c17187890f1a) (w 0x106c1d382a90162 0x10fc109420b8d56 0x28441d58495060e 0x13721d3c6ab0f0e))) (q (q (w 0x20942c784070726 0x166c13e81630466 0xcec3a842338642 0x14ec2f18a4109a6) (w 0x102408783c90b1a 0x23c4eb80d3080e 0xeac2208277087e 0x34e20e846d0b36)) (q (w 0x17a4322815710cd 0x114585865f0a7e 0x74459c836108a2 0xe1a087c3ab06ba) (w 0x16cc08683d50a1a 0x101c1e4810f0896 0xc1c069874d045a 0x284424a846d083a)))) (q (q (q (w 0xe9c2cd83210466 0x34e1d583770d56 0x20f444a8303162d 0x125404784510ff6) (w 0x2043f282f6821b 0x4341cc887300c6 0x1b6c20383c907b2 0x198c31d833f08da)) (q (w 0x254433086650cb6 0xc842cd87b706ee 0x43e00982330eb2 0x534240833b10b1) (w 0x8443e86db0f4e 0x43c08183210f6e 0x25443d882330eb2 0x1aac069878d0f6e))) (q (q (w 0x86105801506ee 0xd5450883070425 0x1d62069c6ab0042 0xc0408687a70006) (w 0x1ec4228859b07be 0x2544238833f092a 0x1aac4eb865b0c72 0x1d62081c3550f6e)) (q (w 0x1c40fd89230ffe 0x21cc03580730142 0x11b436d81030732 0x36436d40718026) (w 0x87c15a81b101ea 0x1cc05087c50432 0x21cc21b844100d6 0x1c424984910732))))))) (q (q (q (q (q (q (w 0x4c01080d30f1a 0xd3c40e83a88043 0x2f2038c34102c6 0xb94100812f0aea) (w 0xa844cf83030602 0x2f240ec845116ce 0x19844a8833f011e 0x275431c865b092a)) (q (w 0x1984355854f13ae 0xcf402840a188e2 0x284069c50109fa 0x36613e80c68143) (w 0x1aa40e2888f02ed 0xbc207ac6c90eba 0x36407a41038592 0x1a7c22386a881eb))) (q (q (w 0x40c07a806b0752 0xeb41cc846d0162 0x1aac050848708e2 0xb92050c02101a6) (w 0x198c4e48b6712ee 0x9342ba85428163 0x2c415382e7036a 0x124c1cd86630d2a)) (q (w 0x2624058c66112a2 0x1aac010854f0142 0x264c13480bc8143 0x2f62d9888707f2) (w 0xb8c4ae82a116bd 0x21f416482e501c6 0x2ce402280d90e9a 0x2a9c1d4844b03a2)))) (q (q (q (w 0x11b43c486ab086e 0x3d6367846f08e2 0x43655682f9013d 0x1abc087c06b044a) (w 0x3d424a88a90732 0x153c05e879110c6 0x1b3c23887890d56 0x1e440e28a5281eb)) (q (w 0x1e242a780bd0d9e 0x10dc357801300d6 0x12441cc83ad0736 0x1aac05080f50926) (w 0xee400a40218042 0x894556810d0143 0xb7c42f85e0817b 0x25c35440f5853e))) (q (q (w 0x1ac06c40978eba 0x78c0c4883c825f 0xb2402385f105ae 0x8b451b829310fa) (w 0x4bc3644189931a 0xea406c41b58d3e 0x167c138823f03a3 0x4bc35a41d984fa)) (q (w 0x20740e841fb82c6 0x25c13e81fb03a3 0x12244c48189036a 0x6264768109086e) (w 0x1ac0408b4b16b5 0x1d743548177012e 0x7ee3ae81770902 0x6d40fd821b01b1))))) (q (q (q (q (w 0x185c08484850206 0x8406988ed0312 0xb3c0f185f08313 0x42409786ae836b) (w 0x384056802c825f 0x28dc43e80470542 0x5ac4a58b5f045a 0x218c05e878d0756)) (q (w 0x11c05f806b0f22 0x21f416486cf0d5e 0x8b43c48109146e 0x624010812f0e9a) (w 0x17ac45585f08043 0x11e09b885c805b 0x1f92056c4811245 0x51c03f848117ca))) (q (q (w 0x4c53f8b2d1246 0x50c18a81ca817f 0x90c23484811246 0x47c2b586bb017e) (w 0x2e7435d412f8026 0xb4402a8b8f0902 0x130c463886505f6 0x1d6436d8863025e)) (q (w 0x2fa097c013090a 0x142c26084bf0e0a 0x2d1436a86b50ea6 0x65409783ab050e) (w 0x12142d086010042 0xb4407589b4817f 0x41c08082d310ae 0x1542408b890722)))) (q (q (q (w 0x16343ac86db10c6 0x4be00985871746 0x3ac24082d30209 0x17642ed8055056a) (w 0x1ad43a9850b10c6 0xeac1438b450daa 0x12142d086011746 0x2fc2c3812f0026)) (q (w 0x12142d086010042 0x218c0568054817f 0x15600985310a66 0x2b647680bf0f69) (w 0x16843d086010719 0x23b43da40bf890a 0x2b601080ad017e 0x2e7426e81ed10d9))) (q (q (w 0x12041908081017f 0x2a8c36481770a76 0x2b401086a90b36 0xbcc41340eb8756) (w 0xf8c0e641058456 0x2d1455180db0a7a 0x59c25584ad0422 0x10dc21c843f165a)) (q (w 0x4c2e283ab0b36 0x16c1088536825f 0x275c20481f70a76 0x185c247813108de) (w 0x4de1d584ab095a 0x12142d08601025d 0x166c02886ab026e 0xeac02b80eb0b8a)))))) (q (q (q (q (q (w 0x15e05684ab0042 0x10e421f808f0399 0x2d1429e81370dea 0x23b41d584ad03e2) (w 0x14401086ab00ae 0x1aea02bc0ad0b36 0x177402a829f048e 0x2dfc1698b0315a6)) (q (w 0x3ae0098b2d02ce 0x4be2c482bd0bb5 0x1aec20380551246 0x90c45484810642) (w 0x168430080eb086e 0x1b6c009859b090a 0x23b43e240eb8042 0x2b402b875901d6))) (q (q (w 0x15c42db86f480af 0x2ecc435876d011e 0x1d4445080eb824a 0x50e00986d6826f) (w 0x11bc2f4816b0dc1 0x50c21b8131091e 0x2a8c369850b0a7a 0x1684300838d168a)) (q (w 0x4dc2e283ab090a 0x15c35580510756 0x3aa056c021015a 0x2b447687ab126e) (w 0x14401086ab0756 0x6fc12040ad80ae 0x261425c894f0e3a 0x26c09283010eda)))) (q (q (q (w 0x8435580ad0f4e 0x784401405780ae 0xa9c19b8a3106fe 0x1984048824b0542) (w 0x15ac02f83ad13b6 0x42410782470a12 0x39c3f380148123 0x1fc49180ff0902)) (q (w 0x218c15a82bd05a6 0x12045cd409b8026 0x4c1dc8081092e 0x4045a589b2815b) (w 0x5dc24083b90102 0x1b243ae86a9012e 0x1aac02888ed0122 0x1bd204bc0570042))) (q (q (w 0x39e2388489053a 0xe8c245829d067d 0x7c19140eb88de 0x3dc2c380390dee) (w 0xe44282401f8bbe 0x167c169810703de 0xcbc1e2833681ff 0x5423489ea8263)) (q (w 0x4de056809b10c6 0x59e3da86d50d6a 0x1acc40185b1113d 0x1a545d986570a86) (w 0x10dc37a8663011e 0x626009843f0872 0x1ee44e380391621 0x4c29584ab09be))))) (q (q (q (q (w 0xc040cd8ad88073 0x5401c86b3024a 0x2634246818906ee 0x59c21b80e70162) (w 0x218c02b80970a9e 0x14404886bf0d3e 0x62647680210d56 0x1c1c11380390029)) (q (w 0x65418c86b2832b 0x1afc34f88630312 0x1aac476809102ce 0x15c04b802100a2) (w 0xe437687b88123 0x2ca01cc8390a4a 0x15d421882eb0186 0x2f84228880303be))) (q (q (w 0x35432b802d0a86 0x23c34a89c50cb2 0x198c32686310c52 0x263421f84390dea) (w 0x14407380b1091a 0x30c06a8bc68167 0x16c308862f0c12 0x193c325830307be)) (q (w 0xe042a0832f066e 0xb60288657005a 0xb2c16d804908c5 0x16dc176831d0aea) (w 0xb41f1808f065e 0x2c44c6848d0166 0x14421c843f01ce 0x5ec08f816e805b)))) (q (q (q (w 0xcac01f804b05ee 0xf241f282fb05d6 0x4c418d8407039e 0x167c236846f01d6) (w 0x1c1c01c403f8026 0x5fc09089c88073 0x7dc218805b02a2 0x26343318665138a)) (q (w 0xcb4090817e8097 0x20844a7866905ba 0x123c1d1804b0b72 0x45c30b803f0162) (w 0x843558091005a 0x25c02b854f00a2 0xfe4f58014805b 0xcda025c0ad0136))) (q (q (w 0x8a417282ed091a 0xa4c279817502e6 0x2e94164887d01ce 0x15e21f86ab060e) (w 0x2c412a848d130d 0x39c14985f102ea 0x2e9406982c910fa 0x8435580570a9e)) (q (w 0x15e21f8439005a 0x15c06986170205 0x79c5d0402d805a 0x34c5d282c909e6) (w 0x1e4421d8ae480af 0x142c1b0853d0286 0xeac5a28aa30f0e 0x12142d0878d0c02)))))))) (q (q (q (q (q (q (q (w 0x1aba047c4370f12 0xc8c17d8b8f026e 0x47c3c287e30f22 0x944568829f0552) (w 0xb401086cf049e 0x2ce403b40918a9e 0x42402f83ad1322 0x1b3c2e281370d5e)) (q (w 0x2c542d1405f8f12 0x1a3402f87910552 0x1e2435582cb0ca2 0x8432b854f005a) (w 0xaa402f879080ef 0x1dc413848905c6 0x10dc0488575045e 0x1aac01686cf011e))) (q (q (w 0x276c35740778042 0x1b3c02f81370bce 0x17e01680210d56 0x17c284804b0d5d) (w 0xb401086cf10c6 0x2a2c3b981c88097 0x140c10281c880bf 0x8c453e814d0ad2)) (q (w 0xb04162805f0456 0x17e2d989ff0552 0x17c3e5848905c5 0x1e4415484430512) (w 0x23c2a780770096 0x1e2401086ab0d9e 0x2af2025c437005a 0x1d3202fc53f03fe)))) (q (q (q (w 0x1552025c02d0096 0x6cc28588030a7a 0x56c15a81b10bbe 0x9c4137858b047a) (w 0x4c16582c50582 0x24fc331819880ef 0x8a2047c43f0872 0x9e42f882e10a7e)) (q (w 0x10fc21c893f0dea 0x104c0c840918912 0x23c084800f0d6a 0x1dc355826300a2) (w 0x167c21f8439086e 0x1aac1d5826300a2 0xad459686fc80ef 0x1b7430081d905a6))) (q (q (w 0x4c242843700ee 0xea45cf407784fa 0x1dc3e1841304ba 0xb8c1c585f080ef) (w 0xea406740978b82 0x104c142809b84ba 0x12243858090815b 0x1d6a047c08f0123)) (q (w 0x1c04780b1815a 0x23c16480b0811f 0x1f0a03bc077060e 0x25a03bc077015a) (w 0xb2421f84390426 0x25e18f8214811f 0xb2423885410be1 0x200c1cd82768163))))) (q (q (q (q (w 0x20f415385c10452 0x1af410082e48167 0x30405183a9017a 0x149425580468183) (w 0x1b72023c0130682 0x218c36e40c18182 0x99c16481550182 0x1bd431482c9045a)) (q (w 0x1dec3dd80b30162 0x10e421f8077012e 0x20ec12582928163 0x218c05e40b18162) (w 0x42435e86dd00d6 0x1dc04b80b10167 0x2c603b80970eb6 0x1ecc038c01300e1))) (q (q (w 0x9f403b80970162 0x43c35e40778162 0x4aa04bc399075a 0x1e3a03bc28d00ee) (w 0x1dc3e384410b56 0x30619d84c08163 0x4b2061cab50f1d 0x26a06ac0b1160e)) (q (w 0x2c406a891b0826 0x102c095407780ee 0x26e21b84410186 0x26c3c7828d0f8d) (w 0xba402c80de8163 0x32061c485024a 0x35c06acbdf1446 0x1cc14880f102e2)))) (q (q (q (w 0x6e2039c0130a62 0x1d2c08383210a92 0x294c03f807312b2 0x4c255859b10c6) (w 0x30c3d486dd00e7 0x10dc1f18b8f0d7a 0x2c404d87c7090a 0x1f0a03fc7c300ee)) (q (w 0x1eec07340c39422 0x1cc35e40df8ef6 0x1b7406f80c30212 0x10dc03f8bb30f52) (w 0x26c3e38077090a 0x5c2039c7b30162 0x2e3c06586bd026e 0xaf40a3407f80ce))) (q (q (w 0x14943dc801f0076 0x1b7403f87a91072 0x10dc1f183dd0f8e 0xee058809b00ee) (w 0x1ee408f82fb1179 0x2ecc3d488390a4a 0x2c404d87c700ee 0xee3d980730076)) (q (w 0x104c12e83bf0d69 0x3c2cb83e3171e 0xb2404840738026 0x1cc46e8753011e) (w 0x1dc21b840b0256 0x3c3d8876b0f5a 0xe5425f407f8076 0x149450385871522)))))) (q (q (q (q (q (w 0x1cc5d987a11722 0x102c09585bf033e 0x10dc3da807f0be6 0xec007809b00ee) (w 0x1ce139803b8026 0xd4c3ed89270651 0x1b54207800f08f6 0x1ce0398437001e)) (q (w 0x11ec4a08aed0029 0x15fc04240778bee 0x3fa03fc3d711e6 0x17ec2ef82b516fe) (w 0x4c56585890b22 0x2140fa811a810b 0x1fc00a83bb15ce 0xd4c24f849d0fb6))) (q (q (w 0x1fe009841108f6 0x10dc01d879d0dba 0x9f4065403b80e6 0x23e10c8a1680e7) (w 0x2463e284410f19 0xc842698393080d 0x252c0e1409b8b36 0x52058c2cf03ba)) (q (w 0x9b2061c46508a6 0xfac2e583cb05fa 0x4c0d840df87ce 0x3c600982b481cf) (w 0xd2204ec0130139 0x4c42e40ff8026 0x41e00982d08207 0x248a084c0131229)))) (q (q (q (w 0x4c529410f8026 0x460098010822f 0xd6a08dc0130439 0x4c0fa412b8026) (w 0x1a60098068825b 0xdb201bc013006d 0x4400640138026 0x1c613e80708023)) (q (w 0x4c642183d90255 0x1944ac80d70231 0x32423281f90752 0x1ce36e8ab500e6) (w 0x39a08cc4111529 0x51e04780f116ca 0x3c410f813503a5 0x1be037808f028e))) (q (q (w 0xcc412187f70e95 0x1bc3be83d901ae 0xb243b486bd00c6 0x1e742cd80d90eb6) (w 0x1d6a031c8630f86 0x1ac10b86bd06e2 0x1b72035c7b300ca 0x1f0c03587b300c6)) (q (w 0x23b43e340638f3a 0x1e74206878f00c6 0x18c03580c880c7 0x1252031c79d0f86) (w 0x2cc431806b812e 0x1e3c01d88ed0f8e 0x1b74031879d081a 0x1e94059806a80df))))) (q (q (q (q (w 0x1e3c47686dd0f8e 0x1ecc2cd803b00e6 0x18e031879d00de 0xf2c17e893f1005) (w 0xd1c1f383eb0542 0xb245d282d70cae 0x1e743dd877b0076 0x1ae206878f0f86)) (q (w 0x1204203812f021d 0x1540a182430642 0x1d6c30080558b36 0x1ea445486bd00d6) (w 0xec3d9879d00ce 0x19c42387c680cf 0x123a033c6dd0076 0xec5b781bb08da))) (q (q (w 0x1ae3d987c30756 0x1f0c0358a190d79 0x18c033879d0076 0x1d6c08f829280cf) (w 0x1ecc3d480391072 0x19e146878f00ce 0x19c031803b0631 0x211a031c28d0f1e)) (q (w 0x18e03187c70076 0x1fc1a983211649 0x18e03186dd0f66 0x18a033c0ef01fd) (w 0x4c435a406b815a 0x165c00782c90ed2 0x23743a9406f8826 0x1e540378073801e)))) (q (q (q (w 0xa3c124406f801e 0x1cc031806b001e 0x1ec2035c06300de 0x1ae031806b001e) (w 0x16b2037c00f0da9 0x104c2cb8285063e 0x29cc53d801a80e7 0x165c00783d10686)) (q (w 0x1e1a03fc20d0826 0x13ac00787a10632 0x1ed203fc07f00e6 0x1fc5158753051e) (w 0x1ce0398413001e 0x285400788470f69 0x104c2cb807304fe 0xec031806b00de))) (q (q (w 0x18e25580c08077 0x1ae2d986570b45 0x1be11681e30161 0x259a039c1e716bd) (w 0xb43c6407f884a 0x1fc0da408f8076 0x1be4ae82ef00de 0x20f405384270c55)) (q (w 0xa84070898d0c7e 0x79c0378b5f02ae 0x8b442682c902d6 0x6bc0b2873480df) (w 0xbc08e85b3111a 0x1fe0108782805f 0x88203bc86300ed 0x5204bc5f70e0e))))))) (q (q (q (q (q (q (w 0xb43c340a788ea 0x9243ca40ad8076 0xec01687908163 0x1a444eb85428167) (w 0x24e049800c8183 0x29a206bc2c905ad 0xaa06cc2a703d6 0xbd443081e701ae)) (q (w 0x35e15482c9150e 0x38657983a10ab5 0x1ce164807310f9 0xe5c0a6846d06a1) (w 0x29f207fc2c910fa 0x12045ce410f820e 0x4d6547800c825f 0x20840a582cd10f5))) (q (q (w 0x520a1c7f10f96 0x11840788295000a 0xa078c5f7089a 0xc2c0d041478b3a) (w 0xf4407387af001a 0x89c208813d074a 0x4f62cd84ab02be 0x10444d483a90191)) (q (w 0x17c41dd8a5882a3 0x23cc029853b002a 0xc9c43e814d09aa 0x25c3ae82c901fe) (w 0x166c2558227027a 0x69c26a40978822 0x21f40f3814d056e 0x1d6409ec2c901b2)))) (q (q (q (w 0x166c25580970f6e 0x2ec09686c8812f 0x1b7a0aac0710d56 0x166c1e88a0b15c2) (w 0xc041c780f082af 0x1d443ae874d0bee 0x3c6038859b0822 0x1416c829f14d5)) (q (w 0x1eac1b18790800b 0xc844798015000a 0x55c07880ff0636 0xd042cd841102aa) (w 0x3c613e8b6a800b 0x55e35580bb0eb2 0x14078812d0db5 0x9c451686d4800b))) (q (q (w 0x2c2096c59f0582 0x1aac13e812d03b6 0x1d4c06b80b0825b 0x16002812d825a) (w 0x2f41f480090d61 0x1e5c36882d710c6 0x1d402c858103ce 0x1fc1808335065e)) (q (w 0x3fc3cf831b051a 0xd0435582c90176 0x1e4c3ca80710e9e 0x1b22002c0050f36) (w 0x4b4004c0f102a2 0x34c355806e80e3 0x742038c00500e2 0x1d3a03ac27d02c6))))) (q (q (q (q (w 0x14355807500de 0x1603887950f2e 0x55a038c57305dd 0xcec0a3809702aa) (w 0x2203ac12d000a 0x166c19d80d3027a 0x1403a854f0956 0x1c1c0234009825a)) (q (w 0x5343cd828d1646 0x35c43e879f00de 0x12ac19d87970d56 0x1e542cd80030e9e) (w 0x332001c009000a 0x1aa2002c27d042e 0x100423689db03f2 0x10341e887af000a))) (q (q (w 0xc01d85a10b36 0x934015824e800b 0x10341e883f08013 0x77c57c85f08057) (w 0x34c00482a100e6 0x1f7406c884d03ce 0x14164822d07ba 0x1d4a002c0030042)) (q (w 0x2600286ab0176 0x210c1d485850151 0xf4420686df0192 0x84004828d000a) (w 0xc3c01040058006 0xe001800504fa 0x32a002c3750e99 0xec00185a102e2)))) (q (q (q (w 0x6940c0862c8013 0xf34057811107d2 0x48c02480570cd6 0x8a432587830cee) (w 0x54c27982a107c2 0x21f45d282c901ae 0x1d3c3cb822d01b2 0x1892010c0030d56)) (q (w 0x7cc051800d064e 0x13cc367899f0c22 0x2e941648a23029a 0x1e24002822d10fa) (w 0x103401680ad0e9a 0x16840b880210012 0x322010c03b0006 0x11e2cf834306d6))) (q (q (w 0x157202bcab707dd 0x1be13188db061a 0x11c33380570f4a 0x167c1e88a7311c2) (w 0x111c2ae40478042 0x22a43578b6f12f6 0xec01682630096 0x84023802d0d9e)) (q (w 0x15e36880478076 0xf441b58a7300dd 0xb82037c59f0f4a 0x2f3403c80fd06fa) (w 0x83c2c8810f14fa 0x13400a86b10806 0x3bc4bd8927009e 0x3242cf87a50006)))))) (q (q (q (q (q (w 0x1e6c26f8208809b 0xcc3c986b10a5e 0xc6c2ae856d16de 0xc539840311b2) (w 0x167c3d282630076 0x1e6a039c0c900b2 0x1e4c29784c309be 0xd40188033038e)) (q (w 0xf64095855d0d62 0x1343ca80730b1a 0x98c064806f0f06 0x11c01d80030042) (w 0x7f45f3403380ae 0x3ac24840358006 0xc30b86ab092a 0x1e1432880e0808f))) (q (q (w 0x23c3c3805500be 0x2cc41081370c02 0x168415482df05b6 0x1abc30b86ab0d9e) (w 0x14402580471152 0x195c2e0802104c6 0xc019840d005a 0x154056404d8076)) (q (w 0x2cc3c281370c02 0x1341298841024a 0x22a435786cf0b42 0xc01082630096) (w 0xec019840d005a 0x23c02f8448809b 0x5e40bf813700b6 0xa8416f824b0166)))) (q (q (q (w 0x14400182a9054e 0x17a455e405784c6 0x23c4f48211161a 0x15c42080b3026e) (w 0x22a43578047009a 0x14401686cf0096 0xcc206802104c6 0x422016c03b0006)) (q (w 0x3ec00a810714a2 0xc00f85310a66 0xf2c1e7401f90c6 0xfac1f3801505fa) (w 0x218c00f843708d2 0x1aac14f82a90f3e 0x2ecc3c9826300a2 0x1e7a023c0030f06))) (q (q (w 0x83c03586b1026e 0x11c17f82e71016 0x14421a829d0d1a 0x2ecc32b85c104c6) (w 0x1e6a025c0030f06 0x10dc01c83e700e2 0x11c3cf801f0f2a 0x2ecc3c9829f0552)) (q (w 0x5a200fc0030f06 0x83c17084310582 0x191c11586330216 0x7c01a824f0e6a) (w 0x1aac2e086570096 0x1b44001826300a2 0x1e4c02a8794803f 0x1ac409b8601071a))))) (q (q (q (q (w 0xaa4125879f0ad6 0xec00180210b42 0xcc206802d0f06 0x16cc1b483b4808f) (w 0x81c35881370f3e 0xb9c40582c5041e 0xc01a82ff05c6 0x2de438183b48097)) (q (w 0xd8412282c505ba 0xda404188451082 0xd400186ab0b66 0x14bc01c879a809b) (w 0x83c58287930f2a 0x124319805b0216 0xc355864b0c8e 0x1e0c13180510076))) (q (q (w 0x1e6c09b86b08073 0xb141708b0d041e 0x144026879f0072 0x12c001803504c6) (w 0x43a01cc7830da2 0x9340bc822b029a 0xe40d98121040e 0x84368801f008e)) (q (w 0xcc0168003081a 0x1aac01a8734803f 0x22010c0030cae 0xfa004c01f0822) (w 0x40a016c411076e 0x6c0d181a906e6 0x5c08c892701ca 0x3dc079802d00da)))) (q (q (q (w 0x1b7a00bc46114ce 0xc14f80170552 0x1044064859f11e6 0x1b7c017806a802f) (w 0x94c09286ab0d9e 0x195c01a860d0d0e 0xc2e0826300a2 0x41410883c28037)) (q (w 0x6943c58b350db6 0x24ec1a382fb05fa 0x171423086cf0da6 0x67409286750036) (w 0x195c129824f0042 0x14424286ab0b82 0x6e001803504c6 0xcd409f81850cc5))) (q (q (w 0xab41b083e3009a 0x1b7c04188451082 0x14424286ab0d9e 0x5c00d805904c6) (w 0x104406481ad0006 0x1b6a00dc01f0012 0x5342978b031652 0x2c140be82c10da6)) (q (w 0xec001820f05c2 0xdc1798b0c8043 0xaf436d823f16e2 0x18401683c10aba) (w 0x8434f8b6f0262 0x98c00b801b08c2 0x32402c859f11e6 0xc00f84110012))))))))) (q (q (q (q (q (q (q (w 0x1e441d7856a802f 0x299c21b84610d7e 0x6e001829f0552 0x127400a83bb0bf5) (w 0xec2d087db093e 0x8623d83530822 0x133c35f82c11639 0x8421b845f1082)) (q (w 0x10442cf88f30006 0x175c042400386a6 0x118403b88e714ce 0x34095801b0006) (w 0x282c0278acd0792 0x5c1a9891308f6 0x3242cf803b0b42 0xe00f84110012))) (q (q (w 0x2f3a004c32112dd 0x1840064017831e 0xc146803c8037 0xa0409d84d6803f) (w 0xc11c40218006 0xbe2cd8330805b 0xce00182b313a1 0x3201ac00300d1)) (q (w 0x11b414f8927052e 0x103446687cb1082 0x27da01bc00307a2 0x12f449385650056) (w 0xdc236853b0a16 0xc443e587f110f6 0x7c1e8840d119a 0x52c3d840378592)))) (q (q (q (w 0x11b423782a307a6 0x1f2c3f8887b1082 0xc441648263000e 0x7c1e8840d119a) (w 0x171424285fd006e 0x6b43ca4037803e 0xf443d780108073 0xdc01c8311081a)) (q (w 0x264c16387f48023 0x19a01bc5b3086a 0x10343648017080a 0x5e001829b0622) (w 0x5c01cc0030709 0xc1de40118022 0xee00884eb002f 0x9741ed80930bfd))) (q (q (w 0x7c2e2803b0016 0x442cb83d10696 0x2e00884130006 0xfbc20280670185) (w 0xce2008c00307a2 0xc140401f8006 0xaec12c80e68077 0x65c0c981c102ba)) (q (w 0xd6201fc00300ca 0x8ec01f800d0576 0x135c01e403f8006 0x11e001803b0276) (w 0x210409482d50121 0x98414f80498b8a 0x4ec02380030016 0x11e00180350076))))) (q (q (q (q (w 0xd7c025c6e901f1 0x185c1d882ab06ca 0xde416487f510f6 0x1e1c22080ab12d6) (w 0x2c01e854f095a 0x12240f4404d8006 0x179429d80370a3a 0x16cc16487f5067a)) (q (w 0x134001854f0016 0x136001803d000e 0x1fbc17e83cd0049 0x11bc06f826d06ae) (w 0x185c2d981130556 0x4a43aa81491082 0x2c256804d0e9a 0xc01e854f000e))) (q (q (w 0x24ac19e404f808e 0x1584062841880ab 0x46c2c286270262 0xaec158833904be) (w 0x71202bc0030a4a 0xaec08b89eb0142 0x120422b405b8006 0x16c23480151062)) (q (w 0x514006807d00c2 0xaec5cb840500ae 0x60c29286d50d6a 0x95c02a40578006) (w 0x1c1c1cf88390a76 0xc005852500ae 0x15e4e680e680ab 0x20e405a854704ae)))) (q (q (q (w 0x14940058707073e 0x434354405b8006 0x10dc2b080c51152 0x24f400f88430ac6) (w 0x97c2c285910c4e 0x16c29282bb172e 0x27a00fc0030d92 0x1841dc848108ae)) (q (w 0x34354817700fa 0x7c08f81450ad6 0xc02a86c9080a 0x135a00fc047009e) (w 0x101406a404f8006 0x60c36a86b500ab 0xaec02b405b8006 0x16c383839f0a8e))) (q (q (w 0x134292804f0282 0x1aa2026c0030016 0xc09488a900aa 0xc27080d480ab) (w 0x47c2b586a900af 0x1343648055009e 0x7e023801f0016 0x21ec3f889710295)) (q (w 0x12c06f404d8882 0x24411183b106ca 0x179415181430f1a 0x16cc3fa80491356) (w 0xf421784ad0592 0x12e001800b000e 0x176c1218589005d 0xb9414f80f50a16)))))) (q (q (q (q (q (w 0x8445868b450f0e 0xb243c686cf0756 0x53406d405b8016 0x12ac2cd82fd0e26) (w 0x2e436a86e1055e 0x844586893f168a 0x12b436d83ab00be 0x18600182c91042)) (q (w 0x2a4c25d809b0029 0xaec538841713d6 0x19600184ab08b2 0x12041908b8d017d) (w 0x166c03282430102 0x180435d87b10956 0x7c0c1804b090a 0x1ba41af4065808e))) (q (q (w 0x10dc044828b0762 0x2e407a86e1055e 0x17141d5805f168a 0xb9402fc0030422) (w 0x1941088b0d127e 0x10bc2e284ad00c2 0x12c02d82c91042 0x11c00f84850c02)) (q (w 0x51409a404b800e 0x97c2bf85890902 0x29c431385db0486 0x16e00182bb080a) (w 0x125416d846f016d 0x3b408e815912e2 0xf409485b30092 0xeac5a2850b00b6)))) (q (q (q (w 0x12c3a687590d92 0x1c00584ad0c02 0xc00f8047090a 0x11e0018260803f) (w 0xc00f828315f9 0x39c2a3839e803f 0x2c01e85f70066 0x97a019c003016a)) (q (w 0xc11b40498006 0x18600181448097 0x272032c0030575 0xc20240678006) (w 0x1ae001841480d3 0x10aa036c003055d 0xc22c406f8006 0x1ce001847680e3))) (q (q (w 0x126203ac0030db1 0xc1a640798006 0x66001801880fb 0xfea03fc0030a39) (w 0xc01e40838006 0x2160018114807b 0x9ea044c0030169 0xc141408f8006)) (q (w 0x25e001825a8127 0xc9204dc0030b05 0xc09d409d8006 0x960018024813f) (w 0x4e2050c00301a1 0xc0f240a38006 0x2b600181328153 0xa92057c00308f9))))) (q (q (q (q (w 0xc1cf40b38006 0x2de0018358816b 0x58205dc0030319 0xc1b340bd8006) (w 0x4e0018012817f 0x1542055c0030155 0x2dbc00d40038006 0x194495401b8192)) (q (w 0x2d4383853b0bda 0x39a05ac00b0a4a 0x544df802d03aa 0x1fc2858527057e) (w 0x1fd42f2853b0706 0x2d401e85b30fe2 0x224113859b0592 0x2c3ca879b0956))) (q (q (w 0xcc058402d803e 0xaac15c4033803e 0x204c3e587f10546 0x7f40a78b3c80ff) (w 0xb243d6808980fe 0x1fc0ea816c816b 0x14ec27e84d514ae 0x822065c0070fe2)) (q (w 0x11ec3d281bb00c2 0x166c11384df0822 0x137c2cd80ca80c3 0x1c16480b50956) (w 0xb401980350822 0x5e408f80488067 0x204c0fe814f053e 0x11a01ac2c900fe)))) (q (q (q (w 0x18c19d803f0bae 0x6ea01fc09f0076 0x104446289eb014e 0x11ec53381ba80c7) (w 0xedc03140a78822 0x19405386da80c7 0x1ec401680a788c2 0xec05f40b58066)) (q (w 0x2fc4d38034817f 0x2d401e87f508da 0x1edc3d884110b36 0xb6003802d0066) (w 0xce2dc841d0bdd 0x1d643a980610d91 0xb6016801f0e9e 0x2e74190801309b9))) (q (q (w 0x155c07d8ac50a76 0x16c28585330a62 0x12ac10880710da2 0x14bc358854f0c02) (w 0x1e54007879d0b36 0x7c01e8021005a 0x8441bd82e48027 0x2d5416a80bf0a5e)) (q (w 0x1e743f887950a7e 0x4c2e285ff00de 0x1e5c016854f0592 0x2c3c34013803e) (w 0x2c2010c03d007e 0x8ac0244035803e 0x13540a6884d00ca 0xc5401180a10a76))))))) (q (q (q (q (q (q (w 0xcec04e886505f6 0x2c01a84ab0b36 0x2e010803d013e 0xb416a829f008d) (w 0x2e005803b013e 0x240dd87a50031 0x662cd84ab08f6 0xa7c208877100c5)) (q (w 0x64297869f161a 0xb2400980350822 0x8601e800b005a 0x8e1ce853d1545) (w 0x8420880190db9 0x4c01a800f007a 0x17401483328033 0x15f411a801d0002))) (q (q (w 0x4445a2814b0846 0xa8c14c82750cbe 0x11b45868b5505ca 0x1f2c38184fd0a7e) (w 0x12b42d087f10bf6 0x1714009854f000e 0x16cc00582110592 0x2daa000c02d0032)) (q (w 0x43d9800b8126 0x249c029401d8026 0x10441a98009093e 0x3c2fd86dd08f6) (w 0x4c2a78001003a 0x601680190b8a 0x2fa009c03b16d5 0x1d4c016854f007e)))) (q (q (q (w 0x2dbc0dd40198002 0x104414386a90ea6 0xb400c86c908f6 0x2c00f80010e9e) (w 0xe4000801f0e9e 0x1b542cd8a728003 0x2ad420683d10186 0xdbc064400b8d9e)) (q (w 0x1d7a008c40d0022 0x194431831313d6 0x145c30480c08033 0x213443d805d046a) (w 0x77c244817d0862 0x1fc4d5803703fa 0x16cc3fa87f10bca 0x144db80190f22))) (q (q (w 0x1e243c280070f0e 0x43a682c90f1a 0x28c06e80c6800b 0x7601d804f00d2) (w 0x1e4402c830904d1 0x35400e80c70d5e 0x1e24002803b00d2 0x1600580070022)) (q (w 0xf6c07d802b0f29 0x2c00287830023 0x2e05b800c800b 0x50a002c0390009) (w 0x7e2868b55057e 0xf442cd8a5f0055 0xc5a010c40d156a 0xa6c1ed840d12da))))) (q (q (q (q (w 0x3a43de40298002 0x204062886d0202 0x15c00d8481025e 0x6403286fd00d2) (w 0x1abc003801f0f22 0x153c36782c90ed2 0x43c287890e9a 0x142a786010052)) (q (w 0x440108794800b 0x1601c80050f06 0x10dc08f8add1279 0xc04035804f012e) (w 0xec369801180ca 0x1e401e40198002 0x4369803b0032 0x1b412a8b128033))) (q (q (w 0x38c33089ef086a 0x17ba00fc2c905c6 0x8621b84890406 0xf343e9848b0049) (w 0x7c01088931122 0xb2401e8065003f 0x8600086d30602 0x11040eb80991125)) (q (w 0x6401086a10b66 0x1b4c36482c91042 0x66000800701a6 0x14e2010c01d0079) (w 0x31c05681870316 0x17f414f853b008e 0x171422088410fe2 0x1400c82c90042)))) (q (q (q (w 0x1ca015c0010076 0x1e9c00e803d0122 0x641ee803b0056 0x152015c001000a) (w 0xac016c03b003a 0xae002801907ba 0x9ac0be804100e9 0x26ac1af814f0a0e)) (q (w 0x25fc2e580ab00fe 0xb2406985b30882 0x26dc4f38014806b 0x1e840328863012a) (w 0x7a00ac0010d66 0xb2441080650602 0x560c1803d002a 0x90c44983c9005d))) (q (q (w 0x1ec403286fd086e 0x1c00a87a70c02 0x1c01a8001007a 0xac002801901a6) (w 0x2040e2886c802b 0x21a00fc3b90902 0x224c25a84350916 0x2104350808d1686)) (q (w 0x7c0bb803d0252 0x1aa400d80d5018a 0x1a44508b8f129e 0x43a8800707ba) (w 0x6401580150eb2 0x18d200ac00501a6 0x6f405d81f30c3e 0x21bc3b6857b079a)))))) (q (q (q (q (q (w 0x6618083e507d6 0xf400dc6a10489 0x1e4c00c8033003a 0x6600082c90f2e) (w 0x114200dcb330035 0x2d5c33d85810cba 0x1fcc19e838308e6 0xb2421b80330406)) (q (w 0x10c03a401d8602 0x15ec0938a3704ca 0x741f283eb0eda 0x6c01e830100ca) (w 0x43c987970592 0x663a786d10032 0x560028007002a 0x1b4c02680110079))) (q (q (w 0x401d82c91042 0x4402680208023 0x92008c2c91042 0x11403d80f9014a) (w 0xc045a280b9116a 0x17c1d5895b060a 0x2c3402682e5007a 0x153c30080110422)) (q (w 0x5449f80d3000e 0x4600282c91042 0x270200ec02d0d91 0x8c5a284510a1e) (w 0x74450894f0756 0x1c1ee80110ea2 0x400280d3002a 0x1e00280070032)))) (q (q (q (w 0x2a008c1b700d9 0x2bc04282c300ce 0x2f413e859f0006 0x1f2c4bb80108017) (w 0xb0417282e3131a 0x2a42cf804b04e2 0xa8c4274011811e 0x5622083b31082)) (q (w 0x11c400a807d0079 0x254421a86ab0022 0x98c028800b0152 0x32002c007000a) (w 0x288c0428bdf0586 0x167c0578003011e 0x2c172820f0d62 0x2a42cf80030582))) (q (q (w 0x24c002c007000a 0x1c57e8004800f 0x12143ab8076800b 0x1e9c00286d30002) (w 0x1e00087ab0002 0x224005c0130009 0x1d9c00282c90822 0x3600080070f46)) (q (w 0x10443e5846d0135 0x167c00182c1000a 0x40068751000e 0x17dc2268388800f) (w 0x17dc20880651032 0x3405387b0801b 0x6a006c03d000a 0x1f22008c005090a))))) (q (q (q (q (w 0x5e442680270082 0x6ac0fe814f02fa 0x3435582c900fe 0x42009c00701a6) (w 0x2cbc19f401181a6 0x194445086a1011a 0x1d3400882cb058a 0x406985b303ae)) (q (w 0xc160807e8023 0x44054859f086a 0x3401486ab0026 0xe003800b01a6) (w 0x23da003c0b3019d 0x1dc4032853512ae 0x1420880030a9e 0xf436480010592))) (q (q (w 0x3240188082801b 0x121420880b10376 0x3401e800508f6 0x1f2c2d28840801b) (w 0x241e34011800a 0x143404586d30f42 0x128c5428b4506f6 0x2c10882e504ea)) (q (w 0x13f429f82ab08da 0x12143f880110f96 0x104416480030a9e 0x17142fd8001000a) (w 0x2600680030a9e 0xa8c1558b790e99 0x21140d6853f0a7a 0x144441887b0a9a)))) (q (w 0x1aac001854f000a 0xe40048001001a 0x5c1a280068013 0x3c001854f0126) (w 0x40028009081e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h14 h15 h28 h32 h36 h44 h51 h52 h58 h59 h63 h64 h74 h75 h76 h78 h80 h96 h100 h107 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2680475 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1190 32),(R u107 (R Z2219 u75 75) 107),(R (R Z3315 u96 96) u127 127)⟩,⟨Z335,(R u76 Z1434 76),(R u107 Z2426 107),Z3769⟩,⟨(R (R Z772 u75 75) u80 80),(R u36 Z1726 36),(R u37 (R u21 Z2720 21) 37),(R Z4003 u51 51)⟩,⟨Z1016,(R u37 Z1970 37),(R u121 Z2936 121),Z4100⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1221,(R u37 Z2284 37),Z3424⟩,⟨(R Z405 u80 80),(R u32 Z1501 32),(R Z2485 u80 80),Z3898⟩,⟨Z894,(R u107 Z1808 107),Z2777,Z4025⟩,⟨(R u85 Z1061 85),Z2019,Z3052,(R Z4141 u51 51)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1280 121),Z2341,Z3501⟩,⟨(R (R (R Z534 u12 12) u15 15) u43 43),Z1553,(R Z2589 u122 122),(R Z3961 u15 15)⟩,⟨Z927,(R u101 Z1889 101),(R u63 Z2826 63),Z4045⟩,⟨(R u85 Z1103 85),Z2057,(R u121 Z3150 121),Z4159⟩⟩,⟨⟨(R u76 Z172 76),(R (R Z1340 u74 74) u122 122),(R u78 Z2371 78),Z3661⟩,⟨(R u78 Z654 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2675,Z3981⟩,⟨Z970,(R u37 Z1913 37),Z2902,Z4082⟩,⟨(R u21 Z1143 21),Z2124,(R Z3210 u122 122),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1195,(R u107 Z2250 107),Z3321⟩,⟨(R Z349 u69 69),(R u21 Z1449 21),Z2439,Z3813⟩,⟨(R u32 Z797 32),Z1732,(R u101 (R u85 Z2746 85) 101),Z4007⟩,⟨Z1028,(R u101 Z1987 101),(R u121 Z2940 121),Z4118⟩⟩,⟨⟨(R u1 Z39 1),(R Z1230 u96 96),(R Z2299 u173 173),Z3430⟩,⟨(R u1 Z414 1),(R u32 Z1513 32),(R Z2511 u51 51),Z3902⟩,⟨Z901,(R Z1814 u100 100),Z2792,Z4029⟩,⟨(R u85 Z1066 85),Z2026,(R Z3100 u122 122),Z4145⟩⟩,⟨⟨(R u1 Z103 1),Z1296,(R Z2353 u14 14),Z3519⟩,⟨(R (R u76 (R (R Z613 u74 74) u75 75) 76) u80 80),(R u63 (R u32 Z1560 32) 63),Z2625,(R Z3965 u15 15)⟩,⟨Z931,(R u101 Z1894 101),Z2851,Z4051⟩,⟨(R u85 Z1108 85),Z2064,Z3178,(R u85 Z1108 85)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2375 78),Z3668⟩,⟨(R u78 Z706 78),Z1659,Z2682,Z3985⟩,⟨Z981,(R u101 Z1935 101),Z2908,Z4088⟩,⟨(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u63 Z3231 63),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1200 32),(R u107 (R u76 Z2256 76) 107),Z3326⟩,⟨(R Z378 u136 136),(R u85 Z1475 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,Z2766,Z4012⟩,⟨Z1037,(R u101 Z1997 101),(R u121 Z2944 121),Z4122⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1245 57),(R u101 Z2317 101),Z3449⟩,⟨(R u1 Z423 1),(R u78 Z1532 78),Z2560,Z3909⟩,⟨Z908,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2796,Z4034⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2031,Z3105,(R Z4150 u51 51)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2361,Z3525⟩,⟨(R (R u76 (R Z617 u74 74) 76) u80 80),Z1591,Z2639,(R Z3972 u15 15)⟩,⟨Z942,(R u101 Z1901 101),Z2862,Z4057⟩,⟨(R u85 Z1112 85),(R u121 (R u107 Z2093 107) 121),(R (R Z3182 u64 64) u190 190),(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1390 u75 75),(R u63 Z2390 63),Z3703⟩,⟨(R (R u78 (R Z719 u74 74) 78) u80 80),(R u37 (R u1 Z1678 1) 37),(R Z2696 u100 100),Z3991⟩,⟨Z989,(R u101 Z1939 101),(R u57 Z2923 57),Z4092⟩,⟨(R u85 Z1168 85),(R (R Z2167 u74 74) u122 122),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1214,(R u76 Z2268 76),Z3415⟩,⟨(R Z401 u80 80),(R u85 Z1487 85),Z2469,Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1762 u100 100),Z2771,Z4018⟩,⟨(R u21 Z1044 21),Z2011,(R u121 Z3029 121),Z4136⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1268 121),Z2330,Z3491⟩,⟨Z469,Z1544,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3913⟩,⟨Z923,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2804,Z4041⟩,⟨(R u21 Z1080 21),Z2047,(R u63 (R u57 Z3117 57) 63),Z4155⟩⟩,⟨⟨Z141,(R Z1336 u122 122),Z2367,Z3644⟩,⟨(R u78 Z647 78),(R u32 Z1608 32),Z2644,(R Z3976 u15 15)⟩,⟨(R Z962 u51 51),(R u37 Z1907 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4061⟩,⟨(R u21 Z1131 21),(R u121 (R u107 Z2106 107) 121),(R Z3205 u122 122),(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z293 78),Z1422,(R u107 Z2413 107),Z3752⟩,⟨Z764,(R u101 (R u65 Z1704 65) 101),Z2700,Z3999⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R u57 Z2927 57),Z4096⟩,⟨Z1180,(R u107 Z2201 107),Z3307,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1191 32),(R u107 (R Z2220 u75 75) 107),Z3317⟩,⟨Z343,(R u76 Z1436 76),(R Z2432 u127 127),Z3773⟩,⟨(R (R Z773 u75 75) u80 80),(R u36 Z1727 36),(R u101 (R u85 Z2736 85) 101),(R Z4004 u51 51)⟩,⟨Z1020,(R u37 Z1972 37),(R u121 Z2937 121),Z4115⟩⟩,⟨⟨Z35,Z1224,(R u37 Z2287 37),Z3425⟩,⟨Z406,(R u32 Z1504 32),(R Z2486 u80 80),Z3899⟩,⟨Z897,(R u107 Z1809 107),Z2778,Z4026⟩,⟨(R u85 Z1062 85),(R u36 Z2022 36),Z3087,Z4142⟩⟩,⟨⟨(R u1 Z91 1),Z1282,Z2343,Z3505⟩,⟨(R (R (R Z537 u12 12) u15 15) u43 43),(R u32 Z1554 32),(R Z2591 u122 122),(R Z3962 u15 15)⟩,⟨Z928,(R u101 Z1890 101),(R Z2829 u51 51),Z4046⟩,⟨(R u85 Z1104 85),(R Z2058 u100 100),(R Z3155 u127 127),Z4162⟩⟩,⟨⟨Z173,Z1341,Z2372,Z3663⟩,⟨Z660,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2677,Z3982⟩,⟨Z971,(R u101 Z1932 101),Z2903,Z4085⟩,⟨(R u21 Z1144 21),Z2135,(R u63 Z3225 63),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u32 Z1197 32),(R u107 Z2252 107),Z3322⟩,⟨Z353,(R u21 Z1452 21),Z2444,Z3816⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1755,Z2753,Z4008⟩,⟨Z1031,(R u101 Z1988 101),(R u121 Z2941 121),Z4119⟩⟩,⟨⟨(R u1 Z43 1),Z1235,(R u101 Z2304 101),Z3443⟩,⟨(R u1 Z415 1),(R u32 Z1515 32),(R u121 Z2516 121),Z3904⟩,⟨Z903,(R u36 Z1822 36),Z2793,Z4030⟩,⟨(R u85 Z1068 85),(R u36 Z2028 36),(R Z3101 u122 122),Z4146⟩⟩,⟨⟨(R u1 Z104 1),Z1305,(R Z2354 u14 14),Z3521⟩,⟨(R (R u76 (R (R Z614 u74 74) u75 75) 76) u80 80),(R u63 (R u32 Z1562 32) 63),Z2626,(R Z3967 u15 15)⟩,⟨Z932,(R u101 Z1895 101),(R Z2856 u127 127),Z4052⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2376,Z3670⟩,⟨(R u78 Z707 78),(R u37 (R u1 Z1666 1) 37),Z2684,Z3986⟩,⟨Z982,(R u101 Z1936 101),Z2909,(R Z4089 u51 51)⟩,⟨(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1201,(R u107 (R u76 Z2259 76) 107),Z3327⟩,⟨Z383,(R u85 Z1481 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1759 u100 100),Z2767,Z4013⟩,⟨Z1039,(R u101 Z1998 101),(R (R u121 Z2945 121) u122 122),Z4133⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1248 57),(R u101 Z2322 101),Z3470⟩,⟨(R Z429 u137 137),Z1533,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3910⟩,⟨Z920,(R (R (R u36 Z1841 36) u52 52) u164 164),Z2797,Z4036⟩,⟨Z1076,Z2035,(R u63 (R u57 Z3106 57) 63),(R Z4151 u51 51)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3545⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1596,Z2641,(R Z3973 u15 15)⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z2863,(R Z4058 u51 51)⟩,⟨Z1128,(R u121 Z2096 121),(R (R (R Z3184 u58 58) u64 64) u190 190),Z1128⟩⟩,⟨⟨(R u78 Z288 78),(R Z1391 u75 75),(R (R Z2404 u15 15) u43 43),Z3742⟩,⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R u101 (R u65 Z1692 65) 101),(R Z2697 u100 100),Z3992⟩,⟨Z990,(R u101 Z1941 101),(R u57 Z2924 57),Z4093⟩,⟨(R u85 Z1169 85),(R (R Z2168 u74 74) u122 122),Z3301,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1215,Z2276,Z3418⟩,⟨Z402,(R u85 Z1490 85),Z2482,Z3866⟩,⟨(R u85 (R u65 Z873 65) 85),Z1765,Z2774,Z4020⟩,⟨(R u21 Z1046 21),(R u36 Z2016 36),(R u121 (R u107 Z3039 107) 121),Z4137⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),Z2332,Z3495⟩,⟨Z479,(R u78 Z1545 78),Z2580,Z3914⟩,⟨Z924,(R u37 Z1873 37),Z2806,Z4042⟩,⟨(R u21 Z1081 21),Z2051,(R u63 (R u57 Z3118 57) 63),Z4156⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1337 u74 74) u122 122),(R u78 Z2368 78),Z3645⟩,⟨(R u78 Z648 78),(R u32 Z1609 32),Z2645,(R Z3977 u15 15)⟩,⟨Z967,(R u37 Z1908 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4062⟩,⟨(R u21 Z1133 21),(R u121 Z2109 121),(R Z3206 u122 122),(R u21 Z1133 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u76 Z1423 76),(R u107 Z2415 107),Z3754⟩,⟨Z765,Z1712,(R u37 (R u21 Z2710 21) 37),Z4000⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R u57 Z2928 57),Z4097⟩,⟨Z1182,(R u107 Z2207 107),(R (R Z3312 u96 96) u127 127),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1192,(R u107 (R Z2221 u75 75) 107),Z3318⟩,⟨Z344,(R u76 Z1440 76),Z2435,Z3774⟩,⟨(R Z774 u80 80),(R u36 Z1728 36),(R u101 (R u85 Z2742 85) 101),Z4005⟩,⟨Z1022,(R u101 Z1985 101),(R u121 Z2938 121),Z4116⟩⟩,⟨⟨(R u1 Z37 1),Z1227,(R u37 Z2290 37),Z3427⟩,⟨(R u1 Z408 1),Z1507,(R Z2487 u80 80),Z3900⟩,⟨Z898,Z1810,Z2790,(R Z4027 u51 51)⟩,⟨(R u85 Z1064 85),(R u36 Z2023 36),Z3096,Z4143⟩⟩,⟨⟨(R u1 Z92 1),Z1288,Z2346,Z3506⟩,⟨(R u76 Z611 76),(R u63 (R u32 Z1557 32) 63),(R Z2592 u122 122),(R Z3963 u15 15)⟩,⟨Z929,(R u101 Z1891 101),Z2838,Z4047⟩,⟨(R u85 Z1106 85),(R Z2059 u100 100),Z3158,Z4163⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2373 78),Z3665⟩,⟨(R Z670 u69 69),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2678,Z3983⟩,⟨Z972,(R u101 Z1933 101),Z2906,Z4086⟩,⟨(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 Z3226 63),(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1198,(R u107 (R u76 Z2253 76) 107),Z3323⟩,⟨Z371,(R u21 Z1456 21),Z2450,Z3817⟩,⟨Z830,Z1756,Z2764,Z4009⟩,⟨Z1033,(R u101 Z1995 101),(R u121 Z2942 121),Z4120⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1239 57),(R u101 Z2311 101),Z3446⟩,⟨(R u1 Z417 1),Z1518,Z2541,Z3905⟩,⟨Z904,(R u36 Z1831 36),Z2794,Z4031⟩,⟨(R u85 Z1069 85),(R u36 Z2029 36),(R Z3102 u122 122),(R Z4148 u51 51)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2358,Z3522⟩,⟨(R u76 (R (R Z615 u74 74) u75 75) 76),(R u63 Z1566 63),Z2630,(R Z3968 u15 15)⟩,⟨Z936,(R u101 Z1896 101),(R Z2858 u127 127),Z4054⟩,⟨(R u85 Z1110 85),(R u57 Z2074 57),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1110 85)⟩⟩,⟨⟨(R Z190 u100 100),Z1372,Z2382,Z3689⟩,⟨(R u78 Z717 78),(R u37 (R u1 Z1672 1) 37),Z2686,Z3989⟩,⟨Z983,(R u101 Z1937 101),Z2910,(R Z4090 u51 51)⟩,⟨(R u85 Z1166 85),(R Z2164 u122 122),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1202 32),(R u76 Z2262 76),Z3328⟩,⟨Z392,(R u85 Z1482 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1760 u100 100),Z2768,Z4014⟩,⟨Z1040,(R u101 Z2000 101),(R u121 Z3027 121),(R Z4134 u51 51)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1251 57),Z2325,Z3488⟩,⟨(R u65 Z449 65),(R u78 Z1536 78),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3911 u51 51)⟩,⟨Z921,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2802,Z4037⟩,⟨(R u21 Z1077 21),Z2045,(R u57 Z3111 57),(R Z4152 u51 51)⟩⟩,⟨⟨(R u65 Z130 65),Z1316,(R u78 Z2365 78),Z3598⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1601 u96 96) u127 127),Z2642,(R (R Z3974 u15 15) u51 51)⟩,⟨Z953,Z1905,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4059⟩,⟨Z1129,(R u121 Z2100 121),Z3198,Z1129⟩⟩,⟨⟨(R u78 Z290 78),(R Z1392 u75 75),(R u107 Z2409 107),Z3746⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 (R u65 Z1698 65) 101),(R Z2698 u100 100),Z3995⟩,⟨Z992,Z1957,(R u57 Z2925 57),Z4094⟩,⟨(R u85 Z1170 85),(R (R Z2169 u74 74) u122 122),Z3302,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1218,(R u37 Z2278 37),Z3420⟩,⟨(R Z403 u80 80),Z1496,(R Z2483 u80 80),Z3868⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1772 36),Z2775,Z4021⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2017 36),(R u121 Z3040 121),Z4138⟩⟩,⟨⟨(R Z87 u74 74),(R u121 Z1274 121),Z2335,Z3496⟩,⟨(R (R Z480 u12 12) u14 14),(R u78 Z1546 78),Z2583,Z3915⟩,⟨Z925,(R u37 Z1879 37),(R u63 Z2814 63),(R Z4043 u51 51)⟩,⟨(R u21 Z1083 21),Z2052,(R u121 Z3137 121),Z4157⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1338 u74 74) u122 122),Z2369,Z3647⟩,⟨(R u78 Z650 78),(R u32 Z1614 32),Z2646,(R Z3978 u15 15)⟩,⟨Z968,(R u37 Z1910 37),Z2887,Z4063⟩,⟨(R u21 Z1141 21),Z2117,(R Z3207 u122 122),(R u21 Z1141 21)⟩⟩,⟨⟨Z331,(R u76 Z1428 76),Z2417,Z3756⟩,⟨Z766,(R u36 Z1723 36),(R u37 (R u21 Z2716 21) 37),Z4001⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4098⟩,⟨(R u32 Z1187 32),(R u107 Z2217 107),(R (R Z3313 u96 96) u127 127),(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1193 32),(R u107 (R Z2222 u75 75) 107),Z3319⟩,⟨Z346,(R Z1442 u96 96),Z2437,Z3810⟩,⟨(R (R Z775 u75 75) u80 80),Z1729,(R u101 (R u85 Z2745 85) 101),Z4006⟩,⟨Z1027,(R u101 Z1986 101),(R u121 Z2939 121),(R Z4117 u51 51)⟩⟩,⟨⟨(R u1 Z38 1),(R Z1229 u96 96),(R u37 Z2291 37),Z3428⟩,⟨(R u1 Z411 1),(R u32 Z1511 32),Z2488,Z3901⟩,⟨Z899,(R u107 Z1811 107),Z2791,Z4028⟩,⟨(R u85 Z1065 85),Z2025,(R Z3099 u122 122),Z4144⟩⟩,⟨⟨(R u1 Z102 1),Z1294,(R Z2351 u14 14),Z3517⟩,⟨(R (R u76 (R (R Z612 u74 74) u75 75) 76) u80 80),(R u32 Z1558 32),(R Z2593 u122 122),(R Z3964 u15 15)⟩,⟨Z930,(R u101 Z1892 101),Z2839,Z4048⟩,⟨(R u85 Z1107 85),(R Z2060 u100 100),Z3166,Z4165⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u78 Z2374 78),Z3666⟩,⟨(R u78 Z705 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2680,Z3984⟩,⟨Z980,(R u101 Z1934 101),Z2907,Z4087⟩,⟨(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u63 Z3227 63),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1199 32),(R u107 Z2255 107),Z3325⟩,⟨Z372,(R Z1470 u157 157),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,Z2765,Z4010⟩,⟨Z1034,(R u101 Z1996 101),(R u121 Z2943 121),Z4121⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1242 57),(R u101 Z2316 101),Z3447⟩,⟨(R u1 Z421 1),(R Z1525 u14 14),Z2548,Z3907⟩,⟨Z906,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2795,Z4032⟩,⟨(R u85 Z1073 85),(R u36 Z2030 36),(R Z3104 u122 122),(R Z4149 u51 51)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2359 78),Z3524⟩,⟨(R (R u76 (R Z616 u75 75) 76) u80 80),(R u63 Z1571 63),Z2636,(R Z3970 u15 15)⟩,⟨Z941,(R u101 Z1898 101),Z2859,Z4056⟩,⟨(R u85 Z1111 85),(R Z2086 u43 43),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1388 u75 75),(R u63 Z2385 63),Z3690⟩,⟨(R (R u78 (R Z718 u74 74) 78) u80 80),(R u37 (R u1 Z1677 1) 37),Z2691,Z3990⟩,⟨Z985,(R u101 Z1938 101),Z2911,Z4091⟩,⟨(R u85 Z1167 85),(R (R Z2166 u74 74) u122 122),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1205,(R u76 Z2265 76),Z3412⟩,⟨(R Z400 u80 80),(R u85 Z1484 85),Z2464,Z3825⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1761 u100 100),Z2770,Z4017⟩,⟨Z1041,Z2009,(R u121 (R u107 Z3028 107) 121),Z4135⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1265 121),Z2329,Z3489⟩,⟨(R (R Z455 u74 74) u75 75),(R u78 Z1543 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3912⟩,⟨Z922,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2803,Z4039⟩,⟨(R u21 Z1078 21),Z2046,(R u57 Z3112 57),Z4154⟩⟩,⟨⟨(R Z139 u75 75),Z1325,Z2366,Z3613⟩,⟨(R u78 Z645 78),(R (R Z1603 u96 96) u127 127),Z2643,(R Z3975 u15 15)⟩,⟨(R Z959 u51 51),(R u37 Z1906 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4060⟩,⟨(R u21 Z1130 21),(R u121 (R u107 Z2102 107) 121),Z3199,(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z291 78),(R Z1393 u75 75),Z2412,Z3749⟩,⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R u101 (R u65 Z1703 65) 101),(R Z2699 u100 100),Z3996⟩,⟨Z995,Z1958,(R u57 Z2926 57),Z4095⟩,⟨(R u85 Z1171 85),(R u107 Z2198 107),Z3304,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1220,(R u37 Z2281 37),Z3422⟩,⟨(R Z404 u80 80),Z1500,(R Z2484 u80 80),(R Z3897 u15 15)⟩,⟨Z883,(R (R Z1791 u43 43) u51 51),Z2776,Z4023⟩,⟨(R u85 Z1060 85),(R u36 Z2018 36),(R u121 (R u107 Z3041 107) 121),Z4139⟩⟩,⟨⟨Z88,(R u121 Z1277 121),Z2340,Z3500⟩,⟨(R (R Z481 u12 12) u14 14),(R Z1548 u96 96),(R Z2588 u122 122),Z3916⟩,⟨Z926,(R u37 (R Z1888 u5 5) 37),(R u63 Z2815 63),Z4044⟩,⟨(R u21 Z1085 21),Z2053,(R u121 Z3138 121),Z4158⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1339 u74 74) u122 122),(R u78 Z2370 78),Z3651⟩,⟨(R u78 Z651 78),(R u32 Z1620 32),Z2674,(R Z3979 u15 15)⟩,⟨Z969,(R u37 Z1911 37),Z2893,Z4081⟩,⟨(R u21 Z1142 21),Z2122,(R Z3209 u122 122),(R u21 Z1142 21)⟩⟩,⟨⟨Z334,(R u76 Z1430 76),(R u107 Z2421 107),Z3767⟩,⟨(R (R Z771 u75 75) u80 80),(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z4002⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R u121 Z2935 121),Z4099⟩,⟨Z1189,(R u107 (R Z2218 u75 75) 107),(R (R Z3314 u96 96) u127 127),Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2612788 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106113677910169) (lf 1745093) (lf 62129454063665)) (node (lf 112710479126669) (lf 8560081976655523119240) (lf 62128917192783) (lf 3187075)) (node (lf 7822122132367603810436) (lf 8855234388183685070992) (lf 15101288605) (lf 3547567)) (node (lf 102815008792731) (lf 139100905971869) (lf 15906709701) (lf 123155503644696))) (node (node (lf 13221568645) (lf 8265006124671490523280) (lf 127008023109831) (lf 2056419)) (node (lf 82209907429036952849072136) (lf 11879686309) (lf 16174948497) (lf 3522833)) (node (lf 84022336846697872777953286) (lf 103366241058964) (lf 1135030266031079580) (lf 3473751)) (node (lf 10478020867438799962132) (lf 69823216705591) (lf 1071984270166999206) (lf 139650057355316))) (node (node (lf 13355786375) (lf 1368103) (lf 1044953874766020744) (lf 208915598770236)) (node (lf 10403111059) (lf 12819226791) (lf 14295802005) (lf 3227941)) (node (lf 118209782145159) (lf 4094124059) (lf 69825364418591) (lf 3178857)) (node (lf 7010483411371519295630) (lf 140200551866527) (lf 68727060930637) (lf 7010483411371519295630))) (node (node (lf 10268778631) (lf 127005875298439) (lf 1679501) (lf 1153061708313116862)) (node (lf 99516071190675) (lf 62126769446929) (lf 119311441764505) (lf 3522869)) (node (lf 119307280507029) (lf 68723839311901) (lf 140202699514015) (lf 3506557)) (node (lf 53330676293663) (lf 1441187618913386528) (lf 132507192058063) (lf 53330676293663)))) (node (node (node (lf 9798992004) (lf 123708011454623) (lf 13758931077) (lf 132507192107217)) (node (lf 1171471) (lf 385069) (lf 12396716465226540220432) (lf 3293443)) (node (lf 17044108140563) (lf 12550840499) (lf 15101239501) (lf 3342663)) (node (lf 120407194820755) (lf 9298023808194401632412) (lf 127558517031076) (lf 105563585773596))) (node (node (lf 13221666949) (lf 1315079681447600132) (lf 15638077639) (lf 1859763)) (node (lf 6493974569610265067656) (lf 12684992677) (lf 14698586323) (lf 3408153)) (node (lf 87421443301511) (lf 170428463505446) (lf 69825498701915) (lf 3375457)) (node (lf 10537361557) (lf 96114251522628260181950494) (lf 1908841) (lf 1736788))) (node (node (lf 13355901063) (lf 56628540203047) (lf 1794253) (lf 17249050813)) (node (lf 1220629) (lf 16040583343) (lf 188022797295686) (lf 3424553)) (node (lf 7896026202252887867526) (lf 12819325083) (lf 123710025162959) (lf 3375473)) (node (lf 8191210140627843072142) (lf 140200551768223) (lf 16175177933) (lf 8191210140627843072142))) (node (node (lf 92919001325701) (lf 1035927981128999046) (lf 14027448519) (lf 141304359002305)) (node (lf 117110136283283) (lf 106114751783057) (lf 15101272277) (lf 3473719)) (node (lf 720660063086346376) (lf 106115557187741) (lf 193520556818512) (lf 3408255)) (node (lf 35736342732817) (lf 106115557105825) (lf 132507191861423) (lf 35736342732817)))) (node (node (node (lf 2483101701) (lf 123708011454621) (lf 56630687883271) (lf 141303419347121)) (node (lf 96217938927759) (lf 1532079) (lf 132506252353743) (lf 3482023)) (node (lf 30238650343447) (lf 12550824083) (lf 15101173917) (lf 3342667)) (node (lf 981886983818403986) (lf 35738356244511) (lf 61029942616135) (lf 116558836432926))) (node (node (lf 1543577607) (lf 99517145063557) (lf 15637979273) (lf 1024053)) (node (lf 7674638256168252850312) (lf 15906349229) (lf 981902380739747986) (lf 3522841)) (node (lf 118207768879239) (lf 105015642841239) (lf 53332690001951) (lf 3490145)) (node (lf 10537312397) (lf 106115691372719) (lf 1908967) (lf 138552827412566))) (node (node (lf 22541666164743) (lf 96218610196615) (lf 5436448837) (lf 210015244632158)) (node (lf 15944596496389) (lf 35737416622121) (lf 1540282755446259734) (lf 3162411)) (node (lf 18143619768341) (lf 35738222026805) (lf 123710025097375) (lf 3539313)) (node (lf 18144022470673) (lf 9371810785588751483038) (lf 16980484301) (lf 18144022470673))) (node (node (lf 11342585993) (lf 10920688686960707141640) (lf 14966972615) (lf 141304224686273)) (node (lf 99516071190661) (lf 97318390276241) (lf 1827035) (lf 3326271)) (node (lf 972865490711134344) (lf 106115557138605) (lf 193520556703776) (lf 3539327)) (node (lf 53328528744465) (lf 1153027620231151792) (lf 140203773255855) (lf 53328528744465)))) (node (node (node (lf 4630814725) (lf 123708011454609) (lf 13893165191) (lf 8892402629997261095088)) (node (lf 113811198828687) (lf 7315267629) (lf 14027432081) (lf 3178761)) (node (lf 47832447000599) (lf 103366241173668) (lf 16980287645) (lf 3424597)) (node (lf 33537319477269) (lf 69823350956087) (lf 1612345848116068390) (lf 138549069316126))) (node (node (lf 4765048839) (lf 12148121765) (lf 1044953874766020804) (lf 16980598971)) (node (lf 1812127763) (lf 11879702695) (lf 14295916693) (lf 3440925)) (node (lf 118209782145171) (lf 100617260679318) (lf 69825364451415) (lf 3408231)) (node (lf 86441664369572614550798358) (lf 140200686117039) (lf 1974505) (lf 1966192))) (node (node (lf 9739988966106397196292) (lf 127004935774343) (lf 14027432133) (lf 141304358887647)) (node (lf 46730922074117) (lf 62126769446957) (lf 972895731106496662) (lf 3309867)) (node (lf 1261021641035644936) (lf 35738221977645) (lf 140202699612319) (lf 3219847)) (node (lf 35736342749209) (lf 1441187619047702576) (lf 69826572574823) (lf 35736342749209))) (node (node (lf 42333143965709) (lf 10920940892388331913224) (lf 14966972559) (lf 1157564759124213952)) (node (lf 117108525670533) (lf 106114751733905) (lf 14967070875) (lf 3440961)) (node (lf 50029859676187) (lf 139101174472877) (lf 17248821409) (lf 123154966773776)) (node (lf 88521357631633) (lf 1153027620096835744) (lf 1144046262788145326) (lf 88521357631633))))) (node (node (node (node (lf 1106053) (lf 123705863954585) (lf 14295801989) (lf 13577312605488510992432)) (node (lf 918828891648401540) (lf 1044928033423917192) (lf 62128917192781) (lf 3195139)) (node (lf 7822230220957885309074) (lf 8855301943827497287824) (lf 16980336853) (lf 3178821)) (node (lf 120407194837147) (lf 139100905906333) (lf 15906709669) (lf 1245208))) (node (node (lf 10000375941) (lf 1351717) (lf 127008023044231) (lf 2056403)) (node (lf 82209907429036952849055752) (lf 12685025453) (lf 132506252353681) (lf 3178773)) (node (lf 87421443301523) (lf 1499191) (lf 1135030265628426396) (lf 3490135)) (node (lf 10478020867438799912972) (lf 69823216705567) (lf 1044962122311188646) (lf 1490998))) (node (node (lf 11208351879) (lf 30239724216359) (lf 1044953874766004360) (lf 17249050875)) (node (lf 14161207443) (lf 11745419407) (lf 972894631594852500) (lf 3309861)) (node (lf 6715326495144419672198) (lf 12819341499) (lf 123710025195735) (lf 3178861)) (node (lf 8191075032088930599054) (lf 105015642808479) (lf 68727060930605) (lf 8191075032088930599054))) (node (node (lf 11342520455) (lf 819750800968704134) (lf 15906480269) (lf 1148555359906676926)) (node (lf 117108257235091) (lf 106114751783081) (lf 15101272279) (lf 3359031)) (node (lf 88520954929289) (lf 33538661785629) (lf 9371954918371161194702) (lf 3539325)) (node (lf 18143888220177) (lf 106115691421857) (lf 132507192058031) (lf 18143888220177)))) (node (node (node (lf 1089541) (lf 88521223381137) (lf 14295801989) (lf 141303419363537)) (node (lf 9961593105864873598982) (lf 163831125229612) (lf 15101206735) (lf 3326211)) (node (lf 30238247673875) (lf 12148170899) (lf 16980386005) (lf 3162443)) (node (lf 120409073901723) (lf 9298023808193998979228) (lf 129757540286628) (lf 116558702215196))) (node (node (lf 13221798021) (lf 99517413531813) (lf 15638143175) (lf 1728691)) (node (lf 7674566190327676371080) (lf 11611185293) (lf 14295916691) (lf 3424537)) (node (lf 100615985504407) (lf 170428463505430) (lf 53332690034719) (lf 3408225)) (node (lf 10537361549) (lf 106115691405495) (lf 62129454243881) (lf 138552693194836))) (node (node (lf 13356032135) (lf 56628540137479) (lf 1794255) (lf 16980484285)) (node (lf 15944596496403) (lf 16040452239) (lf 188022797295638) (lf 3457321)) (node (lf 7896026205551489900678) (lf 16845889723) (lf 140202833862871) (lf 3441009)) (node (lf 8191210140077751713934) (lf 7084410014100092207262) (lf 16175177901) (lf 8191210140077751713934))) (node (node (lf 10268778629) (lf 1035927981531652230) (lf 14966989007) (lf 141304358904001)) (node (lf 86321931657349) (lf 132504104607919) (lf 14564368537) (lf 3506487)) (node (lf 7969714099905612644488) (lf 139101174472891) (lf 193520556818464) (lf 3441023)) (node (lf 53328528777233) (lf 141300197728433) (lf 140203773452495) (lf 53328528777233)))) (node (node (node (lf 4630585349) (lf 106113677861009) (lf 1468229558850871302) (lf 132507057660081)) (node (lf 113810124972175) (lf 12483674284) (lf 123709085573265) (lf 3514795)) (node (lf 47830836387863) (lf 1482805) (lf 16980385949) (lf 3178833)) (node (lf 981886983952621714) (lf 69823350956091) (lf 61029942616103) (lf 117658348077086))) (node (node (lf 4764803079) (lf 12148088997) (lf 14564335753) (lf 696373)) (node (lf 7674638256168252833928) (lf 15906218125) (lf 1744981) (lf 3244315)) (node (lf 118209782161559) (lf 105015642742935) (lf 69825498701903) (lf 3514795)) (node (lf 12684861581) (lf 106115691372703) (lf 15638257833) (lf 139652339056726))) (node (node (lf 13745036271621) (lf 127005338443943) (lf 7315529805) (lf 210015244632126)) (node (lf 29139004497941) (lf 62125695688745) (lf 119311441649815) (lf 3195179)) (node (lf 13745439023113) (lf 35738222026781) (lf 140202833862815) (lf 3252619)) (node (lf 35736342749213) (lf 9371810785588483047582) (lf 16980484269) (lf 35736342749213))) (node (node (lf 11342651529) (lf 10920940892388331929636) (lf 16040714439) (lf 141304224555201)) (node (lf 117108257235077) (lf 106114751766673) (lf 2056411) (lf 3350935)) (node (lf 972865490711117960) (lf 106115557138589) (lf 17248821471) (lf 83572547584016)) (node (lf 53330676293657) (lf 1153027620231151776) (lf 1144046262788341966) (lf 53330676293657)))) (node (node (node (lf 9463472261) (lf 7084274890716363292816) (lf 15503909063) (lf 9445818464107209818288)) (node (lf 927828394321764486) (lf 4094009381) (lf 123709085556881) (lf 3326217)) (node (lf 47832446984211) (lf 103366241173652) (lf 16980222109) (lf 3539285)) (node (lf 33537050976269) (lf 35738356146207) (lf 13208364209916567142438) (lf 139648580960286))) (node (node (lf 9597689991) (lf 11611185285) (lf 972891882010476680) (lf 17114816731)) (node (lf 10134659219) (lf 12819243183) (lf 14564368581) (lf 3490077)) (node (lf 100615985488007) (lf 104465886920854) (lf 52232909938719) (lf 3424615)) (node (lf 88521357615255) (lf 140200686117023) (lf 1908905) (lf 2064508))) (node (node (lf 9740061023700435124228) (lf 100617059360903) (lf 1712333) (lf 1153061709118554334)) (node (lf 46732801155093) (lf 35737416572945) (lf 999917878962077846) (lf 3326251)) (node (lf 1261025489527685128) (lf 35738221977629) (lf 140202699579599) (lf 3375485)) (node (lf 53328528793625) (lf 1441187619047702560) (lf 62129856897071) (lf 53328528793625))) (node (node (lf 9887797121270329483268) (lf 97318121808009) (lf 16040714383) (lf 1157564758318907584)) (node (lf 117110136348821) (lf 132504104607913) (lf 14698569883) (lf 3473729)) (node (lf 10404369013426366930962) (lf 139101174472861) (lf 9445746397715736690848) (lf 1179664)) (node (lf 106113677910173) (lf 1613893) (lf 1144045712428351662) (lf 106113677910173))))) (node (node (node (node (lf 1204357) (lf 106113677910161) (lf 1613957) (lf 13577312605488242360368)) (node (lf 918828892453732493) (lf 1044931881915957384) (lf 53331750395921) (lf 3227907)) (node (lf 7822230220957885309060) (lf 8855301943827363070096) (lf 14698586269) (lf 3162439)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 129757943185604) (lf 139648178307096))) (node (node (lf 11074117765) (lf 29140078370853) (lf 1035945575865442438) (lf 2056371)) (node (lf 97316510998665) (lf 11879686285) (lf 8855446076609906966672) (lf 3211543)) (node (lf 100615582834835) (lf 34638307581975) (lf 1826911) (lf 3539287)) (node (lf 88521223397525) (lf 69823216672815) (lf 1071984270166769830) (lf 1572928))) (node (node (lf 13355835527) (lf 30239321546759) (lf 181425459019852) (lf 16980599021)) (node (lf 14161240211) (lf 16040452263) (lf 1761367) (lf 3227943)) (node (lf 7895918115861830975622) (lf 12685107355) (lf 140202833862875) (lf 3309933)) (node (lf 8191210140627843104918) (lf 140200551833775) (lf 1639378441399271468) (lf 8191210140627843104918))) (node (node (lf 84122371432581) (lf 1035927981531660455) (lf 1695823) (lf 141304359002353)) (node (lf 99516339626131) (lf 97318524493969) (lf 123709622509721) (lf 3408183)) (node (lf 119307280507017) (lf 95509714816837451367415836) (lf 9371954918371161129118) (lf 3359103)) (node (lf 35736342732825) (lf 141300197744817) (lf 140203907735759) (lf 35736342732825)))) (node (node (node (lf 872488965) (lf 106113677893785) (lf 1630279) (lf 141303419363505)) (node (lf 87420906365063) (lf 1433773) (lf 16174948559) (lf 3350935)) (node (lf 47830433718291) (lf 12550856883) (lf 15101239453) (lf 3244363)) (node (lf 981871590655615122) (lf 1564735) (lf 129757942939812) (lf 123155772080156))) (node (node (lf 7231862348606289805445) (lf 95119098552453) (lf 14564253833) (lf 137454121795762)) (node (lf 7674638247921714299016) (lf 15906218149) (lf 14698602707) (lf 3473689)) (node (lf 118208171548823) (lf 170427993604118) (lf 53332690001999) (lf 3440993)) (node (lf 12684861595) (lf 106115691405471) (lf 197919610052710) (lf 139652204838996))) (node (node (lf 7305658333200028598407) (lf 10847144907794660253702) (lf 14631420108) (lf 1153060609606910140)) (node (lf 46730922074131) (lf 8781505959783715618958) (lf 188022327394326) (lf 3506473)) (node (lf 7896026205551422750854) (lf 9224227824150620029082) (lf 123710025162911) (lf 3457393)) (node (lf 1318945) (lf 9371810785588751548590) (lf 139104396091597) (lf 1318945))) (node (node (lf 11342520453) (lf 1384489) (lf 16040730831) (lf 141304358772929)) (node (lf 99516339658901) (lf 132503030849681) (lf 15101272217) (lf 3522871)) (node (lf 972865490711134356) (lf 103916399665309) (lf 1585320401457250336) (lf 3473791)) (node (lf 53330676293661) (lf 141300197728417) (lf 140203773452463) (lf 53330676293661)))) (node (node (node (lf 2483134469) (lf 123705863905425) (lf 14430101703) (lf 9445818464107210014928)) (node (lf 96217938911367) (lf 1417261) (lf 15101206733) (lf 3547567)) (node (lf 30238247673863) (lf 1387141674136010772) (lf 16980287693) (lf 3375445)) (node (lf 1286173) (lf 35738356211759) (lf 1612349146718330950) (lf 123155906297886))) (node (node (lf 2617434119) (lf 11342749829) (lf 15638077577) (lf 17114833147)) (node (lf 1204243) (lf 8707709976289488437388) (lf 186922681532436) (lf 3326235)) (node (lf 100615985488019) (lf 104465887019174) (lf 53332689936415) (lf 3539297)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 16175145191) (lf 1835104))) (node (node (lf 22541666164741) (lf 100616656707719) (lf 5436448781) (lf 210015244501054)) (node (lf 46731190542357) (lf 62126769446959) (lf 999917878962176198) (lf 3244331)) (node (lf 10330320810210796666888) (lf 68723839311931) (lf 140202699612375) (lf 3449251)) (node (lf 53328528793629) (lf 1581121) (lf 1135039063399170220) (lf 53328528793629))) (node (node (lf 6198790635083801870468) (lf 10920940888539839889416) (lf 13893165199) (lf 1157564759124345056)) (node (lf 117110136316053) (lf 132504104607917) (lf 1794203) (lf 3375425)) (node (lf 1269787) (lf 139101174472885) (lf 15101321377) (lf 85771570872336)) (node (lf 53330676293649) (lf 9445602264933595480224) (lf 1144046262788341934) (lf 53330676293649)))) (node (node (node (lf 10000343173) (lf 8264866511433774596240) (lf 14430036103) (lf 9445818464106941382832)) (node (lf 927837190414786694) (lf 7315234853) (lf 16175079633) (lf 3326221)) (node (lf 47832447049751) (lf 99517749035156) (lf 1008926177527169180) (lf 3359063)) (node (lf 85835946946058649289785356) (lf 69823350956079) (lf 1612349146650951718) (lf 1376296))) (node (node (lf 10134560903) (lf 12148056197) (lf 1044949476048404616) (lf 17114816699)) (node (lf 10403094675) (lf 11879702671) (lf 14564368533) (lf 3522845)) (node (lf 118208171532423) (lf 855784546461073558) (lf 69825364418639) (lf 3457383)) (node (lf 105014166282391) (lf 105015911309471) (lf 16175145129) (lf 2080894))) (node (node (lf 84122371432583) (lf 127005875364007) (lf 15906513101) (lf 1153061709118554302)) (node (lf 46731190509573) (lf 62126769446953) (lf 999917328870719638) (lf 3391797)) (node (lf 1261025489527668744) (lf 35738221912093) (lf 122609976598687) (lf 3391869)) (node (lf 35736342749201) (lf 11806208975238779502624) (lf 69826572574799) (lf 35736342749201))) (node (node (lf 86321394720901) (lf 792726454291169416) (lf 8781650092566125265038) (lf 1157563658807279808)) (node (lf 117110136283269) (lf 132504104607889) (lf 15101288661) (lf 3506497)) (node (lf 10404369013426501148690) (lf 103915996946589) (lf 1892579) (lf 85772107743256)) (node (lf 123705863954589) (lf 178125984538628) (lf 1974385) (lf 123705863954589))))) (node (node (node (node (lf 1204359) (lf 123705863954577) (lf 14295867589) (lf 13577312604388730732592)) (node (lf 918828892453707908) (lf 1044931881915941000) (lf 62128917192721) (lf 3252619)) (node (lf 1237015) (lf 12282405043) (lf 16980336797) (lf 3211591)) (node (lf 102815008776339) (lf 9298023808194401697948) (lf 129757943185572) (lf 86871887822876))) (node (node (lf 11074183301) (lf 1315075283132653572) (lf 14564253893) (lf 1859795)) (node (lf 114910844690577) (lf 15906250925) (lf 14430150867) (lf 3375385)) (node (lf 118207768879251) (lf 1396149973036613654) (lf 53332690034775) (lf 3318163)) (node (lf 10805813403) (lf 69823216672799) (lf 1071983720075411622) (lf 139650862661696))) (node (node (lf 11208417415) (lf 56628540153895) (lf 1695949) (lf 17249050861)) (node (lf 7748434236364146507923) (lf 12819226767) (lf 52232641372183) (lf 3375401)) (node (lf 7896026205551489900690) (lf 16845873339) (lf 123710025195679) (lf 3285391)) (node (lf 8191210140627843104910) (lf 140200551833759) (lf 16980517101) (lf 8191210140627843104910))) (node (node (lf 9731907717) (lf 1035923583082487942) (lf 6376005711) (lf 141304359002337)) (node (lf 117108525670547) (lf 132503030849705) (lf 14564384921) (lf 3424567)) (node (lf 88520954912905) (lf 106115557187765) (lf 1843297) (lf 3383707)) (node (lf 53328528777241) (lf 141300197744801) (lf 140203907735727) (lf 53328528777241)))) (node (node (node (lf 1409359877) (lf 106113677893777) (lf 56630687948871) (lf 141303419347153)) (node (lf 113809185431687) (lf 1532077) (lf 14027448465) (lf 3449251)) (node (lf 17044108140551) (lf 12282388627) (lf 16980385997) (lf 3293515)) (node (lf 981886983952629915) (lf 35738356244535) (lf 1892455) (lf 1277980))) (node (node (lf 1105927) (lf 11611218085) (lf 15637995657) (lf 1024085)) (node (lf 7674638256168252850316) (lf 12684992653) (lf 14430134419) (lf 3490073)) (node (lf 100615582834823) (lf 1396149973036613654) (lf 69825498701911) (lf 3473761)) (node (lf 10805813397) (lf 140200686117051) (lf 16175145191) (lf 1753174))) (node (node (lf 1122313) (lf 100617059377319) (lf 1679437) (lf 2089087)) (node (lf 46731190509587) (lf 1450033) (lf 1540282755446259734) (lf 3522857)) (node (lf 1253401) (lf 1548349) (lf 140202833862863) (lf 3482023)) (node (lf 18144022470681) (lf 9371810785588751548574) (lf 139104396091565) (lf 18144022470681))) (node (node (lf 10268844169) (lf 57727649128457) (lf 14027448463) (lf 141304224686305)) (node (lf 117108525703317) (lf 106114751766697) (lf 1008925627905638552) (lf 3277117)) (node (lf 972861642219094152) (lf 139100906021045) (lf 1585320401457250336) (lf 3506559)) (node (lf 35736342700049) (lf 869299194305052832) (lf 131407143362735) (lf 35736342700049)))) (node (node (node (lf 2483200005) (lf 123708011454617) (lf 15503843527) (lf 9445818464107210014896)) (node (lf 113810124955783) (lf 3288703013) (lf 16174948557) (lf 3383707)) (node (lf 47830433718279) (lf 99517816152213) (lf 14295867549) (lf 3391829)) (node (lf 33537051025429) (lf 35738356211743) (lf 1612349146718330918) (lf 1294366))) (node (node (lf 4764917767) (lf 99517413499013) (lf 15638143113) (lf 16980599003)) (node (lf 1543675923) (lf 1433647) (lf 14564368595) (lf 3391773)) (node (lf 118208171532435) (lf 104465887019158) (lf 69825498701855) (lf 3359079)) (node (lf 1302559) (lf 106115691307167) (lf 15638257833) (lf 1884262))) (node (node (lf 22541666230281) (lf 127005875314855) (lf 7315497029) (lf 1720444884026638398)) (node (lf 29138736029701) (lf 35737416605737) (lf 999917878962176150) (lf 3260715)) (node (lf 1261025489527685140) (lf 33539064504349) (lf 122610245099679) (lf 3187075)) (node (lf 18144022437905) (lf 11806208975238779502624) (lf 1957999) (lf 18144022437905))) (node (node (lf 24740957921293) (lf 10920940892388331929608) (lf 16040845519) (lf 1157564759124345024)) (node (lf 99516339626117) (lf 132503030833297) (lf 14967070931) (lf 3408193)) (node (lf 32437673631771) (lf 106115557073053) (lf 15101272225) (lf 86871082516496)) (node (lf 88521357631641) (lf 1153027620231053472) (lf 1080995317645164718) (lf 88521357631641)))) (node (node (node (lf 11074084997) (lf 8265006124671624773776) (lf 15503777927) (lf 9445818463007429755056)) (node (lf 1187857) (lf 7315365933) (lf 15101206673) (lf 3211535)) (node (lf 47832446984199) (lf 846776247694688404) (lf 1135030266031145116) (lf 3424599)) (node (lf 10477894764999764770828) (lf 69823350956063) (lf 1071984270166999238) (lf 1474612))) (node (node (lf 11208302727) (lf 810742502202318980) (lf 1044953874094915720) (lf 2072701)) (node (lf 14161191059) (lf 16040468655) (lf 119311307415701) (lf 3490079)) (node (lf 118209782210711) (lf 4228358203) (lf 52232641437727) (lf 3539303)) (node (lf 87421577519247) (lf 140200551866551) (lf 1941613) (lf 87421577519247))) (node (node (lf 9731907719) (lf 127005338427527) (lf 1941709) (lf 1153061709118423230)) (node (lf 83417800140907063963435012) (lf 62125695639569) (lf 14564384981) (lf 3506485)) (node (lf 88520954929301) (lf 68723839311917) (lf 140202699579551) (lf 3416479)) (node (lf 53328528793617) (lf 1441187619047604256) (lf 140203907735783) (lf 53328528793617))) (node (node (lf 95118293082253) (lf 1044931881915957412) (lf 1712209) (lf 3162371)) (node (lf 6641530511650192507012) (lf 8855301943827497320616) (lf 16980386011) (lf 3522881)) (node (lf 87421711769747) (lf 139100905971885) (lf 15906660517) (lf 86871619387416)) (node (lf 88521357598865) (lf 1679557) (lf 62129722499121) (lf 88521357598865))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1efe207852d0991 0xd6c3e0c5190f1d 0x1aac3aa872c8f87 0x8dc1be83208e5b) (w 0xc1c19b423781ee 0x1f1e1d386548f8b 0xebe1d783b90525 0x13521dcc3730635)) (q (w 0x1d9c38e47c98ab6 0x1a4439e85988f97 0x1d9c37146918e42 0xcac3e6c6a70e43) (w 0x1d723e8c1570f9f 0x18a42d047d38ebe 0x1f5e08c81568fab 0x2b23ecc5d90ca5))) (q (q (w 0x1f6e2268087011e 0x1a9a3eec6230cb5 0x1f8626587df8f96 0x1c7c347876b0ca9) (w 0x1f9608e832a8fc7 0x223f3c7670ec9 0x132a091c1230252 0x4742a081298fc6)) (q (w 0x152420a84da8fd3 0x3f420184c28fd7 0xc3c18681908fdb 0xeb41db82928fdf) (w 0x1e0c27587a8876f 0x1fce27687b48fe3 0x1d7c35b47f58f06 0x1e5c10487a48d6f)))) (q (q (q (w 0x1d7c37b47f78f6a 0x1fee3b387288ff3 0x1ffe2b787fd8eca 0x1e92400c3bb0cbd) (w 0x200e3dd87bd0cd2 0x1c5a402c3c7066d 0x16ec2c248078ebe 0x1fee3fd871c9013)) (q (w 0x95c2d1480b8992 0x203e20d85a2901b 0x1bf4398c7330e61 0x1362409c56f1023) (w 0x1a4c3b748158836 0x206631a864c902f 0x195240dc41d09b5 0x1d9c37a481d8732))) (q (q (w 0x4863528120903f 0xca4352c7210de9 0x208e17782929043 0xca2412c1f70385) (w 0x1a941ef48278dc6 0x1aee34986ba9053 0x111436c87270e1d 0x179c149482b8516)) (q (w 0x20be12a8338905b 0x3a4418c30b0635 0x20d620e80089067 0x12d241bc22b0641) (w 0x67c35c868f0e32 0xa2c34686da833f 0x1b6e183831a8d1f 0x116621f84590881))))) (q (q (q (q (w 0x1b7238cc2a10525 0x139c3d746dd8ebe 0x20e61c0831a8ebf 0x1d9241dc3bf0525) (w 0x207e1ef8765903e 0x1cda41ec5431035 0x171c30a483f8ece 0x1b7c35d819c9083)) (q (w 0x1b641454843862a 0x21163b287d88db3 0x211e34b871d0995 0x212e2b788498e52) (w 0x213609881270011 0x212a41cc3071071 0x1a941ed484b8a5e 0x21460138588909f))) (q (q (w 0x5aa429c4010985 0x1a94193485580de 0x209e34b8826864f 0xca242bc3990651) (w 0x1d72427c399109e 0x1d5437c475d8ff2 0x13e42b148598d92 0x216e0e481c108e2)) (q (w 0x1dfa42ec4010b11 0x1c8c264485f83c2 0x14bc19486eb0d26 0x1d5438f48618732) (w 0x196a431c76b0e3f 0x1d5437348658c6a 0x219e194876b0dcf 0xab42ea48698caa)))) (q (q (q (w 0xa1a435c5850b12 0x21b62ea82a7055a 0x1b22437c37f0525 0x1d2e3a586c98eaa) (w 0x9d2437c36f10dd 0x1cc42b748718032 0x1a5c371832c90e7 0x21d6183831c8d2f)) (q (w 0x161243bc52f0991 0x17442c348798ba2 0xc4431c862c90f7 0x21fe11c831890fb) (w 0xf32440c7fd0ca9 0xd260e481c30692 0x31a1e6c68d0d15 0xaa4149468b8616))) (q (q (w 0x1f1418e831b077a 0xc34316468d860e 0x221639987229107 0xff6340870307f9) (w 0x20c2381c4450e16 0xc34149483181ca 0x15ac40883da910f 0x202e405856a9113)) (q (w 0x15aa445c1f30ad5 0x1c8c266488d8ff6 0x223e19786eb0d26 0x1c8c34986eb0659) (w 0x18f631e82928d27 0x15ba358c6950d61 0x11fc2b84891890e 0x1a1c34280009127)))))) (q (q (q (q (q (w 0xb0415c83f08d0b 0x225602b815a8d0f 0x225e12e8887066d 0x1b3a44cc3070631) (w 0x1a5437646cf8d2a 0x226e12982928ddb 0x226234ac6950dc1 0x1b5414546e18472)) (q (w 0x1c3638684448dab 0xa4a44ec3670525 0x1d3244fc37d06da 0x2286397874d8e9e) (w 0x215a451c5710c0e 0xc6a42bc6f90dce 0x1be41ef48a58552 0x22a63968570914f))) (q (q (w 0x1e22455c5d30b0d 0x56a3c4c1f303ce 0x1aa2456c32f0f9a 0x19fc00048af900e) (w 0xecc1f746818d02 0x22ce34984cc9163 0x1ab4365c74f0d95 0x41fe867e916b)) (q (w 0x1f5c3ef84cc87fb 0x205c328467f8232 0xe343e247238e46 0x18ec2ac8662902f) (w 0x22e608a815a916f 0x1aaa45dc20507dd 0x22f637c86ab8eaa 0x23061ef88bf82ae)))) (q (q (q (w 0x21da461c397065d 0x1972462c52f111a 0x1fe438b48c78c6a 0x1fe615088aa8e2f) (w 0x56a464c40b0b11 0x198a465c3e1117a 0x1fc05748cd878e 0x133c3fd856e919f)) (q (w 0x234620084428ff7 0x234e0ad81070391 0x2356073817f018d 0x2aa46bc8110ae1) (w 0x1d9c36348d980ca 0x1fa2371c6e311b7 0x2f40e147e9874e 0x237e161809c91bb))) (q (q (w 0x2272470c2db07c1 0x8f418e489d86e2 0xe1c147838a91c7 0xc9e19383de870f) (w 0x130a1c5c8bf07c1 0x7941f048bf894e 0xe7c32a48e586c2 0x47444748e78a82)) (q (w 0xfcc2e983ae911f 0x23a631a83750c9a 0x193431282a10631 0x176432848eb854e) (w 0x5dc0bc882a91db 0x5e63aa876a82ef 0x23be00280030289 0xfcc15f82a30601))))) (q (q (q (q (w 0x150c26a48f187ee 0x4e400448f3895a 0x1c7646d871c91eb 0xdde1b483770525) (w 0xce246dc5530cbd 0x2247bc0490096 0xc6c44c80bb004e 0x11cc2fc48f9860e)) (q (w 0x23f62be85a091f7 0xe841d285391055 0x194423384530b86 0x1dac30286030ca6) (w 0x1cec3b387550e92 0x1764123859b0e6e 0x166e01f817088cf 0x3c40b9801f0639))) (q (q (w 0x1cde17583f68b87 0xfdc1fc83b106ed 0x5e60bc873a8eab 0x15ea39dc74f0e79) (w 0x740b6473d8a9a 0x16e430e474f82e2 0xeac149461d893a 0x23fe0c0834c8ecf)) (q (w 0xc82431c8630995 0x167a480c01d003e 0x11c13149038bae 0x1932482c2c10666) (w 0xaec38c49078b8e 0x242602085a28e33 0xc6c19083090e31 0x3d4261490b87f2)))) (q (q (q (w 0x243e3148318921b 0xfda488c6290639 0x129c4864913857e 0x245e2318086922b) (w 0x5da1e6c3cd0001 0x7440d081a300ee 0x5de2a584da80ef 0xf4248cc08d0161)) (q (w 0x16e430f43d18686 0x20ee1e2883a9237 0xcd248ec5d70cb9 0xf1432e891f858a) (w 0xb0419c49218c6a 0x195a160c3070f8a 0xb0414947658eca 0xb041e849238c72))) (q (q (w 0x107c22043d18f8a 0x2296452831c924b 0x53600280030299 0x1bfa493c0f111c5) (w 0xae419d46ff8e02 0x24ae41d87c49253 0x24b62a0886311cd 0xc6c160868d07a1)) (q (w 0xed43e243d1860e 0x24be049847c8d1b 0x24c6183892110dd 0x51e0a58007028d) (w 0x52e00380030201 0xa4a499c0470669 0x167a49ac37906d6 0x24a41fb49378afa))))))) (q (q (q (q (q (q (w 0x8426149298762 0x24ee1d9833a9273 0x198432f85e70c79 0x239c1cf881e927b) (w 0xc1c095880491cf 0xdc417a83f8927f 0xa4c1e0865e9283 0x242c1f949438c7a)) (q (w 0x10c46f490b86ea 0x1fae27187ea91bf 0xee248ac4e11229 0x47446143b981da) (w 0x23ae1bf88ea928b 0x2233c5ab08cd 0x1a0c00046898d12 0x1a0e368828a8003))) (q (q (w 0xa2a368c6d30515 0x1c2c222428b8dae 0x1b5e38784448da7 0x1aba222c7110889) (w 0x1ccc35f46af8e66 0x1af638086bc8d7f 0x1c12350c7010d41 0x1d5c34147018eae)) (q (w 0x1b4e3ab86d28d07 0x1b42000c7590001 0x1d4c36046d18eb2 0x1b163a986c48d83) (w 0x1a22145c7470515 0x1c9c36b46898e4e 0x1bc637986f08daf 0x1a6a35ac6f30d69)))) (q (q (q (w 0x1bcc34e469b8de6 0x1bce44b833a8d3b 0x1f6a382c66911d1 0x16e4468470b8006) (w 0x1014221470f893a 0x22388c5b9093a 0x1f92393c12f024a 0x20ec19b4733872e)) (q (w 0x197c16483ca8e8f 0xc723a9c63510ca 0x1d6618387578462 0x121c13c874b0c0d) (w 0x1d9a3a5c2df00ae 0xfe41f982e905e6 0x1f6e1d883f68ecf 0x1d9e3b3893505d2))) (q (q (w 0xc623f2c4df0985 0x22bc25a4897804e 0x234606a815d115f 0xa4a474c6350cbd) (w 0x1a124a3c2f305d2 0x14a432a49498216 0x120424184449297 0x253e068815c929b)) (q (w 0x23fa295c52b0ad5 0x251c31c89518612 0xb741f0495387ea 0x255e358875092ab) (w 0xc2c2578137018d 0x1dea4acc0e502fe 0x1d142e2495b928e 0x1ff42b547458dae))))) (q (q (q (q (w 0x252e294894b12bb 0x55a4afc10b0655 0x1132084c0cd0212 0x23a423b89618aaa) (w 0xa2c3774963918e 0xeec474428b86ca 0x16621b2c6690abe 0x14dc32b46ef848e)) (q (w 0x106421d4965874e 0x206422f896292cf 0x25a620a87c892c7 0x25ae2ae85570899) (w 0x2ca4b6c2450659 0x23a24b7c07d00ce 0x17c48c49718cd2 0x25ce1dd83f49233))) (q (q (w 0x15c24bac07f0151 0xe8c32a49778906 0x144087815a8747 0x252608a8948821f) (w 0x206a4bcc1110655 0x157426d497b827a 0x25bc48c800892fb 0x4dc09e80089233)) (q (w 0x23d60a088f492ff 0x25ca4c0c6691031 0x1b4c38949738cd6 0x199443244898912) (w 0x260e1e388e88e27 0x25ca4c2c2c510dd 0x3640ae4973840a 0xdd436d498780aa)))) (q (q (q (w 0x262e1ba88989313 0x224c6c41b0b3d 0x14445c498f8056 0x264609f833c9173) (w 0x20624c9c39b07bd 0x23fa4cac37f0b9e 0x1cb40ad49978c72 0xb4416b86d89333)) (q (w 0x265633289949337 0x9da48cc1f91231 0x198a42cc3df10b2 0x1ff440e499d8c42) (w 0x10740a084d8933f 0x1aac37c83da9343 0x22f645e815c9347 0x11323b2c76507bd))) (q (q (w 0x269e28d89a58a0e 0x24f24d4c7210655 0x19824d5c66b075e 0x3ec36d49ad8776) (w 0x178422649af86e6 0x123424b844c9363 0x26d631c864c9367 0xf7a4aec95d0ca9)) (q (w 0x261c34248bd917a 0x1b5a084c10f0212 0xcba087c5330a52 0x209c36345298f9a) (w 0x2046408856a904f 0x26de37586af02a9 0x9dc4dcc8b502b5 0xbd417582929377)))))) (q (q (q (q (q (w 0x26f6312831c85eb 0x5744dfc72d0add 0x270e21184d89383 0x15c24e2c4150899) (w 0x26a437a49c7929a 0x272e07480089393 0x273630388a10ad9 0x26a24e7c4a70fd9)) (q (w 0xb1413149a98732 0x229a4e8c5a30b3e 0x8421c48a78d56 0x1bd41ef40218882) (w 0x130a4d4c3991352 0x225c18d49d381d2 0x275616485f6912f 0xc9a4ebc8e910ca))) (q (q (w 0x21141ef49d9872e 0x10740a084da93b7 0x277e257800893bb 0x15ac3fec7fd0ca1) (w 0x19724f1c5d913c3 0x1d924f2c5e70792 0x27824f3c537073e 0x6ac05549e98a4a)) (q (w 0x27ae1cb832a8357 0x9261ca82490651 0x27b6058801b015d 0xcd229ac5350add) (w 0x155426a49ef849e 0x230e08888c293e3 0x147e29184490a3d 0x2bc058801b010d)))) (q (q (q (w 0x27ce0f6856a8a47 0x15444fac48b0af5 0x70c163809c93ef 0x2762258547038a) (w 0x7161e7829107a5 0x8c23081b1010d 0x6c605580b1054a 0xb1e03580f102e5)) (q (w 0x18121e7c6731215 0xfc48443d38e9a 0x2126424856a9213 0x231a4fcc5d30c99) (w 0x1940b949fb8cd2 0x27fe030800893fb 0x280630288a10ae1 0xfca501c2bf0601))) (q (q (w 0x10f2502c941075e 0x2a2503c3fb08fe 0x247a054c0910572 0x3f4471491f8592) (w 0x282e25384d89413 0x24ce18389330f89 0x99a0bcc1790b2d 0x3dc4714a0d808e)) (q (w 0x28461b8887e941f 0x284e102894707dd 0x19820d0c1750341 0xeac38c4a15857e) (w 0x286615c8266942f 0x1d9a50bca171131 0xdf437047678432 0x287629388489437))))) (q (q (q (q (w 0x287e271849d0af5 0x2342510c1190999 0x22bc0ab48d183ce 0x263a457c0d503ce) (w 0x263e190831b0616 0x55a511c0d302ad 0xe5c1ef4a2583e6 0x19fe06a867e944f)) (q (w 0x1f8a514c0d50969 0x27ca3f1c52f0732 0x179c3304a2b8a5e 0x14c40ea8848945b) (w 0x167a518c11d145f 0xc82519c5eb082e 0x177c32d4a358466 0x28e6202843a946f))) (q (q (w 0x5b251dc2ad047d 0x15843304a3d8402 0xde43264a3f8bca 0x55a520c5d30c6a) (w 0x11c426c47df8fbe 0x1f7c2664a4389ae 0x7cc1cb895c8fbf 0x291e0ff8854948b)) (q (w 0x292637b88071451 0x15aa4e4c9c907b5 0xb6c1ef4a4b83c2 0x25e61d38978949b) (w 0x135a527c3990fb1 0xf7a528c4d50092 0x1baa529c39703c2 0x4f426e4a558d7e)))) (q (q (q (w 0x29662e3858694af 0x275632d89d50cbd 0x56a430c24710c1 0x14bc4764a5b8232) (w 0x100425387e494bb 0x297e20f843e8fcb 0x29560dc8a550655 0x10ea530c54d12f5)) (q (w 0x31a531c49507fe 0x49c070830b095e 0x1fac41e844c94cb 0x26d62e389b4907b) (w 0x1c42533c2bb0c35 0x298c41e471180d6 0x20f60308131083a 0x214a531c2b30ba9))) (q (q (w 0x11b43304a698956 0x100421c4a6b88d6 0x29be1cc832a94db 0x1812538c2b10ba9) (w 0x20fc2cc4a7385ba 0x2056257881494eb 0x241a3ffc7ff0cad 0x185a53bc6350702)) (q (w 0x29b253cc61f08da 0x29b620a848d0b72 0x10ea53dc1ed07b5 0x136c0308a7d88d6) (w 0x1840b54a7f8262 0x2a0e298856a9503 0x1612542c4ad09ad 0x28ec2c24a878c4e)))))))) (q (q (q (q (q (q (q (w 0xf6a51dc6270b12 0x38c5344a8986b6 0x2a3603081709517 0x11242b24a8f825e) (w 0xaae155823e8893 0x2102548c3c70679 0x210624e866f0b72 0xd32549c3070671)) (q (w 0x8cc43a4a95830e 0x12fe25f8588952f 0x254254cc0670875 0x3c400449518782) (w 0x108c4ef4a9b81c2 0xc62211c4db09ae 0x208a54ec2330612 0xac11f482385c6))) (q (q (w 0x20362be880c8057 0x217a497c48f125d 0x3a4345485f83e6 0x2ec46e468b8956) (w 0x122c24a844c91bb 0x2a7e41d88c6892b 0x288a550c1190655 0x6c13e4aa3839e)) (q (w 0x12b44f8401b804a 0x20362d9880c93e3 0x1b0408f896d044d 0x89e36c86d50d12) (w 0x2a96165847b0bed 0x132a553c52f0995 0x2b2554c6eb110a 0x268c0ab4aab88fe)))) (q (q (q (w 0x2ab61d889ee9347 0x22f602b82db1179 0x273a3abc0fd0ead 0x7414149cf89be) (w 0x44c49642318462 0x9540608144925b 0x23f612e88fc8183 0x205e3f388170ca9)) (q (w 0x165a557c05702b9 0x1cee37485978e76 0x132a558c62b0639 0x8e445546938d26) (w 0x177e2ef88c69567 0x22424c6c57d1319 0x17640bc4ab583d6 0x188c26e4ab78fb2))) (q (q (w 0xd9c54e4ab98cc6 0x22741d787369577 0x214a39bca051282 0x76c541494189d6) (w 0x2a0e34b86c6940b 0xa1255ec30d0669 0x1c1c2094abf85f2 0x2b0633289068e0f)) (q (w 0x4643f1c7e3154d 0x205609388149587 0x128e10a84a30af5 0x2982531c46314c5) (w 0x19a45204a6189c6 0x177e33285de9483 0x2052545c4eb1515 0x13a4387481589ce))))) (q (q (q (q (w 0x25ce17e89728e1f 0x29da388c4ed0e21 0x137c5364a778cca 0x20f6273883c94db) (w 0x1cda4f3c1e113cd 0x19cc3b3466b8cd6 0x1d9e0f788bc8e6f 0xc1245ec1fb12a5)) (q (w 0x412181c303051a 0x22f2081c103000a 0x1c43bd410586f6 0x18c00443058f3a) (w 0x8ac4c548bd8f3a 0x2b16333886492a7 0x1332563c2470659 0x1f840ab4ac9821a))) (q (q (w 0x2b2e08684ca8fc3 0x13724e5c0fd1395 0x7dc0c84acd895a 0xcb2567c1c90396) (w 0x1a8c06f4ad18236 0x3c44fe40df8d02 0x49c070816c8d47 0xb4230808493fb)) (q (w 0x14c43d944bb8976 0x14bc3cd4ad38a6e 0x198a3c9cad30f26 0x7ac3c3479b8bda) (w 0x77c3ba4ad38eee 0x37a3bacad303aa 0x2b4e08c811b023e 0x136a56ac3bb11b5)))) (q (q (q (w 0x136a56bc0470096 0x23ca56cc03d0082 0x100c54c48f38836 0x2b6e29c86509533) (w 0x14ee089853b0995 0x1132384c7090825 0x260a24dc49b0926 0x16c44c64add8cce)) (q (w 0x95c2d985a0931b 0xa8430c4adf8afa 0x1a0434c4ae1855a 0x1f8202dc05b0d03) (w 0x2b8e06a86998232 0x2b962e684970c29 0x266a573c3cd0889 0x2ba61ed83e1071e))) (q (q (w 0x135a575c20f07e9 0x1472576c4af0272 0x9fa577c64d0c6e 0x1e1a578c285003e) (w 0x642579c1d703c6 0x4820c8c0c509f6 0x44c3f041218002 0xe1257bc1d915eb)) (q (w 0x2152146c28d0522 0x2dc06f438589ce 0x14b4293870c81bf 0x1d1c127888690ab) (w 0x20ec33148878676 0x2bee159808495f3 0x2bf631086290699 0x1952041c0830369)))))) (q (q (q (q (q (w 0x1b8c13b47938f26 0x2bfe12383288dc7 0x562580c3fb0969 0x99c19a41598d62) (w 0xcd450683369607 0x24cc1838b02941b 0x2c0e02b82769267 0x1612384c3cd0e11)) (q (w 0x1322015c5870056 0x11c2cd4b05881a 0x7cc08c89a88b37 0x2c1e04380aa9353) (w 0x162584c107154d 0x7cc1ef46818d02 0x236e1e388da9617 0x1a22586c81107c1))) (q (q (w 0x4d446a4b0f9172 0x2b1a46ac4ab061e 0x45c1e64ac78232 0x114c2e24b11821a) (w 0x2c564a6856e9627 0x1b6258bc7e711d9 0xfda58cc39d0726 0x90419743f78766)) (q (w 0x2c76079816e9637 0x2b72526c1f51499 0x6641ec4add8aa6 0xf6633388e88333) (w 0x72402182c304cd 0x154c0fe8a91078e 0x262c01381008087 0x15c13c42c39312)))) (q (q (q (w 0x2c8601c8274963f 0xfd2591c01307f9 0x290408286611406 0xeec1b9866914ee) (w 0xd6c18a410583f6 0x246e2e3891a9407 0xff241cc0ed1071 0xff6591824710e2)) (q (w 0xfe2438c4ed148d 0x168a592c3750ce6 0xec41494b2784c2 0x2cae19b8b298756) (w 0x2cb6007801704f1 0xc52592c2171649 0x10e2597c22506b2 0x2cc6276849d0b72))) (q (q (w 0x1952599c3b307e5 0x174c2c54b358742 0x2ce619f8654966f 0x2cee2e385b90b19) (w 0xe461c8839b0da9 0xe6e3cc85130f0d 0x20b20cbc19707ad 0xaa449e88650686)) (q (w 0xaa631a89071676 0x9d23ccc0331641 0x1e6426680350062 0xd622b86068063) (w 0x1112155c0250555 0x25c201ac94d006a 0xd8c18a4457876a 0x16bc2c24799844a))))) (q (q (q (q (w 0x640098274905b 0x8fa00ccad1079a 0x15f44164b218ba6 0x9cc14e8228905b) (w 0x2cf61ca86d8853b 0x208a59fc36b1045 0x2d061fc83f30756 0xdac49a88230fb5)) (q (w 0x27944a147db9682 0x28b61e48a2c93cb 0x1d4a5a1c3c90525 0x174c40c4b458612) (w 0xcd40dd80c0968f 0x221c149830d069a 0x221e03e802c8183 0xd461a883590db1))) (q (q (w 0x28d25a4c5e710dd 0xf244744a358702 0x2d3612882829697 0xaa25a7c3c90cc1) (w 0xf243cd42a98cca 0x2d4611988988f37 0xf1441d889f106d 0x2a8e0898aa2906f)) (q (w 0xef61e183bd0525 0x3021fbcb3f07ed 0xed41f882e305de 0x187c15f886e8183) (w 0x173424b8ae50c9a 0x2b9604a804c85df 0x2259fc45d0879 0x1df45a9c0e501ee)))) (q (q (q (w 0x20be183882e8efb 0x15aa2edc5db0c09 0x2d020a8c52f02a2 0xfde339820907ee) (w 0x2aec2dd8823050d 0x13b45474b558466 0x2a062768a8096af 0x2d6609a813b0011)) (q (w 0x2d6e06680d90799 0x2d043aa82e306ed 0x4ac101816c8eab 0x1e3c06a878282db) (w 0x228645086049683 0x221439881510995 0x2d76393892a82a3 0xc1c4528b2b07a1))) (q (q (w 0xc1c556889c96bf 0x22143b788ec955b 0x22f405d833a96c3 0x8c413f82830576) (w 0x8cc54b826d0b76 0x1eec5a8886f049e 0x2ab65568b508463 0x22aa5b1c62f0461)) (q (w 0x2d8c3cf4b65845e 0x178e2f185a096c7 0x25425b3c5010899 0x288231ec2930c7a) (w 0x78442446918d22 0x48a0f0c11d0a62 0x28c43cb4951858e 0x2dae2a8844c96d3))))))) (q (q (q (q (q (q (w 0x113204ec1890139 0x22ac14941898ab2 0xae44378a9d121e 0x16ec2acc283050e) (w 0x268a5b6c23300e6 0x1e3c5a081e50732 0xd3c1ba83810f4a 0x2d2c4374b6f8f06)) (q (w 0x22f45a64b4b8642 0xc2c01480090526 0x243c18c85891156 0x8cc1368a9d0642) (w 0x26143304a9d8b76 0xb3c13f838d0a4a 0x268c3338ae30716 0x1e3c5a087bd03ca))) (q (q (w 0xdd41c08b6f0f4a 0x1eec2dd8a9d069e 0x1e0c08c82330c5e 0x224c21c49858f46) (w 0x1ac41fd840d0e6a 0x2d0451288af0cfe 0xe043d287890f1e 0x13bc2dd8a9d06ea)) (q (w 0x1e0c08c89850f6a 0x13143d184b316da 0x19fe5b1862f0f76 0x1e26076889f0641) (w 0xdbc1ba8b4b0ea5 0x8cc2ac47538642 0x5660ac87248ab3 0x1fea4c2c8a70fad)))) (q (q (q (w 0x1fee2968481081e 0x268e29881db1091 0x1eda33fc67f0f3d 0x229c0ad4ae38b4a) (w 0x2d2e16a83de914f 0x198a3e8c1e50fa1 0xb044374b4d8be2 0x1d56108875496c7)) (q (w 0x2b125b7c0e10011 0x14445b34b718bd6 0x179c173861c96cf 0x17241ff858c8c3b) (w 0x15142a7844c96e7 0x187443789068a8b 0x15840c4461d8c6a 0x110c23484248313))) (q (q (w 0x2a943314b75887e 0x5fc0044b778392 0x2dee313886a96f3 0x292a33fc6330cfd) (w 0x23dc0044b7d8a62 0x9ae15c826a91ef 0x15c25bfc53115ed 0x2af25c0c1f1090e)) (q (w 0xcf255ec82307ca 0x1fa43cb4b838786 0x2b525c3c7a3170b 0x116c535844d0c76) (w 0xeec2a982090af6 0x2b560ec815694d7 0x103e208840f15cd 0x1cca5c4c6290b4d))))) (q (q (q (q (w 0xb841ef4aa99552 0x24c0584b8b83ea 0x7d44098b8a971b 0x14bc3da4813890e) (w 0x18fc3d288030ce6 0x2e463448b18971f 0x13c206847f0881 0x1cac0ae88770ade)) (q (w 0x1c5440386b10f96 0x13142b384ef0e36 0x11325c9c4b3029e 0x2e5e27f8b958a1e) (w 0x27dc5ccc4ff0899 0x22ca4fbc7f50a1e 0x2cf2459c24b0822 0x80c4fb4b3d871e))) (q (q (w 0x2bda4fbc7b50f06 0x178c1494b9b8a82 0xef419e8629061a 0x14bc4c187bc8bc7) (w 0x2e7629887970a4a 0xbec2e78b2907e1 0x1f6c31a80c0973f 0x45c20887de8183)) (q (w 0x2b560898ad49743 0x14bc08e886312c9 0x25961db83f290c7 0xd225d1c11f1165) (w 0xd262f7847708f6 0x23a22f7ca41075d 0x2e9631a865d08ee 0x1f8244ac1f11129)))) (q (q (q (w 0x2aba5d3c11303b6 0x22443968aaf83e2 0x91c349489183e2 0x5642654ba98232) (w 0x2eae1a7831482b3 0x44c2a081cf0fc1 0x2ebe2988ba6975b 0xf244378b471285)) (q (w 0x14bc424494391d2 0x259610489649763 0x11325d9c5e10b49 0x206422f8bb589e2) (w 0x27ec5d285ed126a 0x2ede52083af11d2 0x1e7a323c6470b09 0x1fe45944bb98c66))) (q (q (w 0x834076890a8ff3 0x23ac1db8b689777 0x2da61ba83f307f2 0x2bbe2c283ff15dd) (w 0x2da451882010f2d 0x2caa5b4cbbb0f1e 0x1e8c18389270e4e 0x2eec57785d316d2)) (q (w 0x16c4319879f06ea 0x1edc2be87830966 0x1fe41fc4aef8ace 0x244c47e47f987e6) (w 0x1fe41bc89351652 0x1fa43d143798afa 0x27dc2d8879706f2 0x1ed410b8bb70f7a)))))) (q (q (q (q (q (w 0x25945c347f98f06 0x2c941f988eb142e 0x85c319879f06ea 0x2edc3de8aef0f6a) (w 0x191a489c7b70f06 0x1840b44647880a 0x20c411b80090246 0x97c572496581da)) (q (w 0xa4c091841f00c2 0x259432383090012 0x15f41ba83b91062 0xae42d2425f8b62) (w 0x181411c85d70602 0x10342df874d0b0e 0x15a446288a30e5e 0x15f404f848703d6))) (q (q (w 0x111c5834647859e 0x2340e4856308d6 0xc6c05e81230012 0xc241a6818b112e) (w 0x256c03782f30c72 0x97c3c786470ef6 0x19c43dc8669098a 0x16c41ba86730f6a)) (q (w 0x77c424464787ca 0xc243d1895b023a 0x1f120efc3b91072 0x28c451787a3020e) (w 0x1e5c0ef878f12cb 0x19cc3da83e50c8e 0x1bb458d87d487cb 0x175c3c787250772)))) (q (q (q (w 0x4744318a310996 0x2ca41db87a30f2e 0xf941f74647871a 0x1f143d143e586ea) (w 0x21243cb8107023a 0x191c1f281cd0402 0x16c455986730f6a 0x19fc319879f0afa)) (q (w 0x18fc40187b70f06 0x1e5a1f2c913171e 0x8041f3878f12ca 0x2c842c447d5841a) (w 0x19cc3fc49138b0a 0x2edc3de47f98f6a 0x1f140af837892cb 0x2acc3d186471312))) (q (q (w 0x16a4297857d16d2 0x57e4b287830ff2 0x1ed412f81df0f2d 0xc2c4ff41df8ce6) (w 0xc8418d8169047a 0x101411e858884bf 0x1fe600984b486f3 0x240e2d489030ca1)) (q (w 0x1cc425a8a070ad1 0x240c3b4876f100e 0x384004841f00c2 0x1e5c091825f0192) (w 0x15f41bc87b51462 0x1f123b4c5a90f6e 0x1e3c3b487a30e4e 0xdd432383ef03be))))) (q (q (q (q (w 0xde455986730f6a 0x77e2d487b70afa 0x77a023c0470b45 0x200c5c787b50faa) (w 0xf9431f815f0ce6 0x1e0c319879f0f6e 0xffc53c844c82bf 0x77e2c2863705ea)) (q (w 0xa1217ac9b505e9 0x18840ef43e59046 0x77e2e38907136a 0x17bc49a85ed13f5) (w 0x18de2f685a087df 0x2d94411889b04fd 0x191e2be8abb0466 0x23b23b4c5b903bd))) (q (q (w 0x27dc5c247d58ee2 0x1e7c3c18b691207 0x1a1c18049fb8c66 0xfc41f9833b0426) (w 0x3c439382391652 0x2852503c9891316 0xfc428e830109e2 0x29042f782170426)) (q (w 0x1ef440c845f0e0a 0x2eec50387a313f6 0x19fc3b486330f3e 0x1ee2382c7830966) (w 0x77e2d485ab03be 0x27ee3ce8b6d1771 0x12d42b4848307f9 0x2c5c36387150e52)))) (q (q (q (w 0x41c08d825f0192 0x2d8443b84cb0822 0x176443187970402 0x6c212fc67f0f3a) (w 0x1e5c3bd83fd811a 0x7340ea81eb08fe 0x242b5856900c2 0x3c4070878f0e52)) (q (w 0x1e8c4c48839162e 0x1e0c319879f04be 0x19cc3da86710f72 0x97c2d589fa84bf) (w 0x19c44018b8f0f72 0x57c31f87830e0a 0x97e4fb879682bf 0x57c2b4c3751771))) (q (q (w 0x68c03c807682bf 0x1ed45d7879680ef 0x4a203cc21103f6 0x15043fb47058a5e) (w 0x1a660e686990a5e 0x242c3d181fb1709 0x218e0648b411312 0x262416180bb0de5)) (q (w 0xfcc03c86990f46 0x1e60af814f0966 0x1ed434cc5130f1d 0xedc3cb8baf175a) (w 0x16c42be8ab300f2 0x57c0a7886302be 0x2594319879f0f6e 0x2ca419a40798f6e))))))))) (q (q (q (q (q (q (q (q (w 0x259654e879c9217 0x1dea03cc56900f1 0x1e5c1c681f11426 0x4643f481291762) (w 0x262418d87a30612 0x46438249fb8192 0x22c41c687a30e0b 0x1dec102895b1426)) (q (w 0x6040c381009163 0xc241a688970636 0x1e5c4588639075a 0x53c2598ba71122) (w 0x2ee444bc9fb030f 0x1ed433887b9171e 0x1e4401815f0ce6 0x191c3cf40798c7e))) (q (q (w 0x191e3ce85b70c66 0x1edc323856900f1 0x191e2e8881880f3 0xcb2458c5131681) (w 0x1ee42ec873b8e76 0x57c08c82470ed2 0x2bd43fb49fb83be 0x2ca40c383f3039a)) (q (w 0x262c3b482390f72 0x61e0af814f10c6 0x15043cb87f71665 0x27ec3d18187173a) (w 0x2ea43d141879772 0xed449089328fef 0x9b43fb8863860e 0x4143cb47f78b1e)))) (q (q (q (w 0x2d0445887b50a62 0x175c39d41058a4a 0x14c43cb83bb0cc2 0x1f5a490c5250232) (w 0x1e5c37581cf0d5e 0x19841c683bb065e 0x144c3c7873b0bae 0x149408289210f6a)) (q (w 0x4640ef814f0fee 0x9b443187a3048e 0x2ee40c387bd0b1e 0x2a743cf410582be) (w 0x416082879d0c66 0x57c5dc889712c9 0x1ee45c7863f1006 0x41433987b50ce2))) (q (q (w 0x127448d407980f2 0x1e62b48078820b 0x18da0afc4171765 0x21e20c3c2931136) (w 0x1e43d241df87fe 0xcbe1e0829280f3 0x197a2b4c5e90c29 0x2a7c41d85e5176a)) (q (w 0x18d440c85cf0b9a 0x6244c145cf8cca 0xac15085868bd3 0xa861e08b428057) (w 0x231a31bc48f0155 0xaf417f47f78bee 0x5c215ec0b30156 0x1b5c58c48638256))))) (q (q (q (q (w 0xf7c4c38b9090f3 0x225e35886ff05ba 0x56608b805102b1 0x2c5238ec71d04e1) (w 0x1440ad489b8d1e 0x225c39f8594918f 0x246e2d5810d098e 0x1fda490c695165d)) (q (w 0x9745c147f7974a 0xb5616a835092cb 0x23f24fdc6cf1659 0x74c34c4a078bda) (w 0x15844d34a138f6a 0x1014428816a942b 0x13e40c9485180d6 0x31427d84b08327))) (q (q (w 0x3161868883069a 0x23ca231c46315f5 0x155456644b189c6 0x1d5e183875689f7) (w 0x2dca479c307124d 0x16d40af49278b72 0x416337810482bf 0x2722dac89f0c79)) (q (w 0xc1c5a2409d800e 0xd262f583488c7b 0x29aa50bc671173d 0x12f425d4a318cda) (w 0x30633480c08977 0x2c8a520c3811061 0x44c4d140338066 0xfec20684389347)))) (q (q (q (w 0x29e634b86a694d7 0x223a2a9c5531285 0xafc149488f872e 0x2a763e787d69287) (w 0x72a55dcb050b3d 0x2b361e381c9034e 0x2daa572c6250679 0x29ac46245478a8e)) (q (w 0x141c4d98a6b896a 0x2abc3bd4aef8b72 0x29ac39a84a10d62 0x2e4c577878f1456) (w 0x1e40f9852f0b72 0xd7444b873494d7 0x1eda577c1f31456 0x604149896513c6))) (q (q (w 0x146c22680930382 0xa5428381f9060e 0xe74577878f0516 0xf843bd838d067e) (w 0xb74448881107be 0x41c0868a6b0f72 0x2e6c0ac87e10f2e 0x13143c184ef03e6)) (q (w 0x2ee418984b30c7e 0x1ef43da852f0f46 0x41c40b44ef80f2 0x7b451588490e52) (w 0x14bc5dc88390f1e 0x1e72408c0790f7a 0x1ed440884ef0462 0x13be3d18bb90c7e)))))) (q (q (q (q (q (w 0x1e0c34cc1e50d31 0xa4c3108ab29023 0xafc43789b5120e 0x4142e385b90c2a) (w 0x13bc3378bb9093a 0xc6411c8922902f 0x312491c307120e 0x21bc1de82930c72)) (q (w 0xc1c2be89651566 0xa7c30140c58b62 0x225c3a6896587c2 0x19443b8876d0dfe) (w 0x3143db85d90b56 0x13143f08107021a 0x205c3dc82dd0966 0x1ef403c8b9b0f2e))) (q (q (w 0x18fc118879d02b2 0x5663c18bb90f46 0x20fc37f874912c9 0x131c48d85950e7e) (w 0x16ac2ec8ba105ba 0x114c14f88788b2b 0x1bf4539860307be 0xe2c35686af0e9a)) (q (w 0x17642d5859502ae 0x14e629c853d05ba 0x16c4062837916b1 0x56429c87b70afa) (w 0x1e745cd87970d32 0x12cc31f84c50462 0x1e8c3de8bb900f2 0x1e0c40b87b909de)))) (q (q (q (w 0x1d3c5478b6e818b 0x13b4095820302da 0x15f42d88aba82b3 0x176437a87b70f96) (w 0xb743b283df0bae 0x1ee431f82310f3a 0x74c3de839f102e 0x1e3c27781590f2e)) (q (w 0x2ee43d180c51072 0x5643cb854100f2 0x13bc3d187bd1772 0x204454e40c5818a) (w 0x4643f187b50732 0x31403c87830f7a 0x3c41fe800882db 0x1bc523849f01c2))) (q (q (w 0x1132118c20309da 0x91c3db815f0a36 0xe6428388690482 0x5b45dc8b6d0f3a) (w 0x1e43de852f018a 0x1e3c4cf8a2a87fb 0x1ef403c852f07fa 0x19bc48143fd818a)) (q (w 0x53c3de83fd0f6a 0x11321fec0c502da 0x1694283851b0692 0x28ac2d8840d0f1e) (w 0x1c7c39887b70992 0x1dac3b78241048e 0x1dec0ff881d10d2 0x14bc3f18813020e))))) (q (q (q (q (w 0x1fa43cb83990f6a 0x2db43ce83fd0f72 0xf54191816d1772 0x13be06287bd00f2) (w 0x107c004809d1729 0x16c42d28851082e 0x9043db85d70afa 0x1f9c19487d90ca6)) (q (w 0x7a41ef86f50e42 0xb741cc82310ef6 0x13b45b6879d0f72 0x2544289878f0406) (w 0x1e5c27784ed0406 0x2ee40b683fd0fd2 0x3163de8079018a 0x19942e78b49153d))) (q (q (w 0x6244f2416d932a 0x16a40f4c2ef132a 0x1e2118c6350cca 0x3140b687a303c2) (w 0x2aa403c43fd9772 0x1e8c1188797023a 0x13be5dc80c502da 0x1b9415488071601)) (q (w 0x28dc3db8247128a 0x8c43cb84ef0a4a 0x1e8c332863500f2 0x8c65dc80c502da) (w 0x199431a85b903d1 0xff4277c79703d3 0xff65dc80c50f72 0x97e08e811904bd)))) (q (q (q (w 0x1c94376873309dd 0x1e41fe825f0996 0x1ee40b687a30cca 0x13ba1fecbb9018a) (w 0x2ee40b687a3023a 0xa8433044ef818a 0x14c439d87970bae 0x2ee40b687a3132a)) (q (w 0x19942928a370f6e 0x2cc229cc0c50c6a 0x1f5c3c184b507f6 0x1bac20688070d5e) (w 0x284c4a2888f0dca 0x14e43da81e90f2e 0x28dc3db824709de 0x1e411883fd0a4a))) (q (q (w 0x5b43d186650c6a 0x5b65dc80c50f72 0x2ee406281e90f71 0x14c430e87b483d3) (w 0x19941fe81e90f2e 0x1e745dc80c50f72 0x191c2f4416d82da 0x24ac437887e83d3)) (q (w 0x2ee43d183070582 0x97a118c107018a 0x2b3a12fc7b50cce 0x62c1a643fd8792) (w 0xa4c0c5c3c10612 0x624226879b10de 0x15f45198ab303be 0x18d42d485ab0f6e))))))) (q (q (q (q (q (q (w 0xc9401982768783 0x1b3c40383df096a 0x15ac39a872b0dfe 0x113c3c781ed1016) (w 0x46c16e8189142a 0x4743cb83c100f2 0xce5dc80c502da 0x21bc149818b0899)) (q (w 0x1e6c5198ab303be 0x62e31a85b10afa 0xe3c1ae8011044d 0xf84124827704e6) (w 0x1bfc37686cf07be 0x91c0f6856b0e6a 0xe3c14d828a864b 0xf7c1f0824904e6))) (q (q (w 0x1cd437f86ed0d9e 0x2092124c2470ad6 0x269c049848f0356 0x7d43bd806f03ee) (w 0x1edc192878f0492 0x18fc1e080330316 0x1e7416e8bb90626 0x4743cb811b020e)) (q (w 0x8c412f81190f06 0xce03c816d018a 0xd208dc38d1499 0x201c3a484b50032) (w 0x1ce441f86ed0d9e 0x1edc12385990e7e 0x14b429383c10316 0x97c0198525098e)))) (q (q (q (w 0x8c408e811f0f2e 0x1e7416e80c51772 0x180a00cc16d00f2 0xea414485c50782) (w 0x1b4c2eb86f10e86 0x14b429388cd088a 0x25dc19f856b0a4a 0x1d3437e87351616)) (q (w 0x1ab435786b10716 0x1e0c3da81f302ae 0x18fc0db893f15ba 0x31431a864f1772) (w 0x1e8c0b6807905ba 0x1e45bf87828067 0x20e4517878e8357 0x1e5c3d18bb90356))) (q (q (w 0x6ae3ce80190066 0x8c603c8af70f05 0x1c9c18c82391255 0x8c4124c8f31262) (w 0x3143338bb9060e 0x20ec4378b468463 0x8c4292865f078a 0x1e5c0d587b50cce)) (q (w 0x18d45dc87a30066 0xce00c879d018a 0x6ae123818b0f6d 0x7b43c78693142a) (w 0x1e40628bb91092 0x8c452987968463 0xb7426587250dfe 0x9ca118c07902da))))) (q (q (q (q (w 0x1edc123825f8b56 0xa6c3c785b50f36 0x25dc415829506ba 0xe3c1ca86cb0e6a) (w 0x26141c586ad0d62 0xc9616e81f3144a 0x1c0c02c81f512ed 0x9cc01a80110d36)) (q (w 0x1d3439884b504ee 0x1ba437588070d96 0x91c19688b30dca 0xc941e0818b0f6e) (w 0x14c429685270f2e 0x18d45dc82310a4a 0x1e43ce82dd018a 0xd6019801902da))) (q (q (w 0x1e5a02cc1e502ad 0x1ac402c89f713d6 0x1e426587250dda 0x144c3c780330032) (w 0x31401a87b50cce 0x1c840d5832c8463 0x1e44fb80590d4e 0x1e3c01980190f3a)) (q (w 0xd43da86670a26 0x8c42928bb9018a 0x1e0c3e78ad48357 0x1b443834325872e) (w 0xd7412282470486 0xf5c4a284cd06a6 0x1c5437f86ed0f96 0x1d4a1d4c3970e36)))) (q (q (q (w 0x10ec2bd858302ce 0x11341fd848b0872 0x206427f850f096a 0x13341eb840d069e) (w 0x1bac39088850dea 0xc943f983a90656 0x1e5c1cb853f1426 0x1e3c11885250356)) (q (w 0xd43da86670a26 0xb7400c80330646 0x3145dc80790f3a 0x2e5a00cc67f02da) (w 0x85425180b108f2 0xb3c16d877b00de 0x5c2019c49d0cde 0x162c21884050e4e))) (q (q (w 0x174c32686211156 0xfcc1d58b290e32 0x153c4fa403587f2 0x3163da8667172e) (w 0x9220b3c2230631 0x59c139416d860e 0x16ac4a286e90d96 0x2e5c5b887b7048e)) (q (w 0x241c2ba87b90c7a 0x1dec16d87970c6a 0x1e8c10b87a5042a 0xa720b3c66702da) (w 0x1b0c39a88a30d9e 0x6ae08c884882db 0x85602b81ef114d 0xa2a0ccc19907bd)))))) (q (q (q (q (q (w 0xf6c16882d71672 0x9c2118c1f31616 0xcf434482411336 0x54e0838153022e) (w 0x54c03c81f31761 0xe3436680cd01b2 0xe643d183070726 0x54437e876f0462)) (q (w 0x1e7c31f852f01aa 0x88c00c807901b6 0x36c3cf83810642 0x6406487831682) (w 0x266c1ee40d58f3a 0x484344839f0746 0x212437f87e7006e 0xd3c39a8729118a))) (q (q (w 0x3740678a2b03da 0x20e4183878f0636 0x14bc00c80c90646 0x1c7201bc14f00f2) (w 0x18641208877059e 0x11941a4815f0826 0x77c3a0844d0e02 0x17f42c7857d0b5a)) (q (w 0x36e4d985b90b8e 0x21842c888670cad 0x41c06d87b7048e 0x14bc1cc8129023e) (w 0x1e8c3f4879703ee 0x36e283807907aa 0x11340af824110d1 0xe64297857d03be)))) (q (q (q (w 0x48628385b900f2 0x1edc123882704e9 0x5c00780db0242 0x53c00c819501be) (w 0xe64094811f0626 0x1e401b87a30a5e 0xd4c4cd8198802f 0x1a2439a88890dfe)) (q (w 0x14bc06e8a2b03da 0x36c00b878e81b7 0x4a400c811f016e 0xdc29787a30732) (w 0x1345bc401780f2 0xaec15c885b0382 0x2ac058807f05fe 0x146c2268093091e))) (q (q (w 0x141c3bd81f700de 0x2c00b87b91026 0x1e5c06d878f01be 0x1fa408380b7023e) (w 0xdc3d183990252 0x3540a78bb90626 0x1ef4297807907aa 0x64262879d0f6a)) (q (w 0x56c027843c802f 0x198c1658acc806f 0x18d450a85b516b2 0x2de4d187971076) (w 0xf2433185f1134d 0x14c418487970526 0x1e8c0d5831b0a4a 0xc8411c823d016e))))) (q (q (q (q (w 0x1e0c5a081f30702 0x1e431a80190192 0x2d3a05bc0171772 0x2e2a06ac5b50312) (w 0x36e0fa848711ae 0x37e2b083c91699 0xd7437f8b3d0331 0x21542b58b0d0e6a)) (q (w 0x4860f686850d12 0x147415d84f10cc1 0x171c2dc82ef0c2e 0x241c43785e714ee) (w 0x4a625986650c6a 0xc1c47988a516b9 0x2ee450a818a82a3 0x27ec39a4153802e))) (q (q (w 0x57e424856b15a6 0x131c5968a750d8d 0xbfa0e0c24715a6 0x2ac058807f057e) (w 0x11fc243877b00de 0x16ac2eb8aa51402 0x8c63dc879d0f6e 0x198c196838d1051)) (q (w 0xf540af81c10462 0x1e5c0fb81950626 0x16ac12382dd03c2 0x57e3dc879d0f6e) (w 0x269c03f80930c6d 0x101411e88868383 0xf2404881c90246 0x1dec03781c10b6a)))) (q (q (q (w 0x18d450a815f03ea 0x1e8c0f0879703ee 0x640648bb902a2 0x7843cb815300f2) (w 0x32405b81510f46 0x5c5dc81290032 0x77c0c4415380f2 0x1e5c2be818b0b62)) (q (w 0x5b20afc07903c2 0x48434489770906 0x7b406780dd05ba 0x1edc12385ab1746) (w 0x1e8c0a9878f02be 0x2dc09487b902a2 0x1e45dc83130f3a 0x1ed400b80190192))) (q (q (w 0x1fdc1a183ca802f 0x14fc38440b7851a 0x132c2668245048e 0x1bd439087cb128a) (w 0x6e2090c34f07ae 0x1c8435f86f5032e 0xcc39981d30dd6 0xe9c08e85410f3a)) (q (w 0x5c45880188067 0x5c2b389f68253 0x19820a9c129029e 0x12442f2861b0576) (w 0x20645cb886f0a9e 0x21bc491415f8b8e 0x1e8c30a8727057e 0x16e40828711093a)))))))) (q (q (q (q (q (q (q (w 0x171c2b387f30066 0x57c3de85130f1e 0x1e5c09480170032 0xce03c8bb902a6) (w 0x1fcc062812102cd 0x1e5c1cb811d0ace 0x1e3c06e80cf03a6 0x3240a885130f46)) (q (w 0x1e5c09480170032 0x1ee416e8bb902a6 0xce03c879d0066 0x23cc18d872716c5) (w 0x1ef43f487a3060e 0x4a400c80c90066 0xce5dc81530f2e 0x98a03cc513002d))) (q (q (w 0x105c23e85a50132 0x274226848b0692 0x151c4388a810012 0x16c41bc81df0246) (w 0x2760ac82030afa 0x1f9c04e87d90f6d 0x1e8c1cc81990dea 0x1e9416e80c902b2)) (q (w 0x19cc33387bd0f3a 0x5c019866f0f72 0x1e43c781291772 0x1c9c1e840798032) (w 0x1e5c3f487a311e6 0x64064812900f2 0xcc33986670f7a 0x28d200bcbb9002e)))) (q (q (q (w 0x2ee400b80190192 0xcc5b68b408067 0x5e00b80191772 0x21ca00cc30d030d) (w 0x4343f04033929a 0x2c64490877080f3 0x1e43b286890ca2 0x14416e81f30a5e)) (q (w 0x2b6c44d405180aa 0x1b743f38735165e 0xe7435486a70d62 0x1443b2815d0726) (w 0x14616e81f30a5e 0x27644184a90899 0x167c14984170c72 0x217415681df11fa))) (q (q (w 0x16c42be84010b0a 0x28cc04e8292819f 0x1443de8635140e 0x171c3dc80cf0bae) (w 0x100442e8585055a 0x1ea42be85b103be 0x1ed2028c7a3002e 0x1ea4028809d8a16)) (q (w 0x1e0c3cf879d002e 0x376450856e80a3 0x55a090c3b51749 0x44c2b781298e5a) (w 0x101c4d841538a62 0x161401586170a06 0x1ee42be85af0b8e 0x23ea015c0170f52))))) (q (q (q (q (w 0x11fc21e80ab0596 0x7c01287fd0ade 0x33c42e89130bae 0x1ef42be85b10802) (w 0x23bc59486f2804b 0x244c2c282ad040a 0x16c4200885d004a 0x15f45db88910ef6)) (q (w 0x1e7400b87a9098a 0xac2fe8b9d0f06 0x33e0f387c08057 0x1e0c00b87a90056) (w 0xab447786f28057 0x8141f389130b0a 0x942d8840110ba 0x5c3d484c50afa))) (q (q (w 0x2e3c448877b0cd2 0xac33887b90f3a 0x1e0c02887a50f46 0x1e0c00b87a9019e) (w 0xae28587a8804b 0x943da8051802e 0x5662f58662804b 0xf1c3d38a890f41)) (q (w 0xb541ef415f871a 0x2aa0b3cb1907b6 0x5b60c181bf0936 0x60e2be85b110b9) (w 0x174c59441878446 0x65e00b87a88317 0x5663de815f02b1 0x7a426487230f79)))) (q (q (q (w 0x2b7c3cb840d0bae 0x2e743d28af7101a 0x66628a844c82bf 0x6433d41b98a06) (w 0x1e5c1de85e3067a 0x1f7c12b81070226 0x16cc4068b65081a 0x57c3d281f30afa)) (q (w 0x61c18a4019804a 0x61e15d829282bf 0x65c00c834f02bd 0x2e7444587a48033) (w 0x1494297815882bf 0x190c0dc856b0f1e 0x7cc56a87970a32 0x1cc437b815f0f4a))) (q (q (w 0x6436f86dd0d5e 0x1e8c3cf87b5032e 0x16dc578401980a2 0xcd45ac830d1046) (w 0x56612b83b31276 0x57e17d8a170c3d 0x121c3bd8305157d 0x212c23f815f0f72)) (q (w 0x9b426280c10f7a 0x1c41f240c184ae 0x3041bd836b043a 0x5643da82570fb6) (w 0xa1424383048183 0x200c55e87b91096 0x9b431f80c10ce2 0x16cc3da825707aa)))))) (q (q (q (q (q (w 0x5643cb811303b6 0x5c3d4850b0f6a 0x6601280190f46 0x1e2a012c2d91631) (w 0x5b2060c50b0a26 0x1b620acc07d03fa 0xf820afc35306ba 0x1b62012c3db004a)) (q (w 0xd420b6c35706c6 0x960b380250512 0x1ed200cc0190f05 0x211a0b3c119144a) (w 0xa5c1f041978232 0x59a0dfc359062a 0x46402c80170182 0xe451040c18032))) (q (q (w 0x6fc36a86c5049a 0x9b42c787b503e6 0x1bf43e586a90dba 0x2a841ca838f0d5e) (w 0x1a9c3908051065a 0xe600c81190182 0x1e92060c52f032d 0x33c0ab40398072)) (q (w 0x5c3d48119019f 0x1a9a0b3c0510f6a 0x1443da81670182 0x79c1c68a9c82cf) (w 0x142c0dc87b5174a 0x200c3de85190f1e 0xe41ea87a902ce 0x6400b81190c7e)))) (q (q (q (w 0x1f0c1f040398f3e 0x1ef42ef87b905ba 0x1bf45508a6f071a 0x289435386af0e42) (w 0x1e9402887b503e6 0x46400b87a90f3a 0x6e201cc0390032 0x2a9c40187bd174a)) (q (w 0x1c843e58aa1071a 0xf5408c863f0d4e 0x1ed406780170f52 0x46400b87a900a2) (w 0x2a9a00cc0390032 0x643cf40398f96 0x1ca42b540198f06 0x6406987c080a3))) (q (q (w 0x1cd200cc0170f52 0x231a051c0a30d42 0x89411340cf822e 0x65e4df815a82cf) (w 0x214a08fc11f12d9 0x171c20085b9150e 0x7062f78ba4837f 0x91c0f4ca7902ad)) (q (w 0x34c3f041fd8232 0xcd2101c11903ce 0x79c0fe42258c56 0x89e08c889483fb) (w 0x1a42118c5611459 0x2ec07f4249848e 0x28fc118832e849b 0x95e0af8ae88463))))) (q (q (q (q (w 0xe54146c2d107bd 0xe74146425784ae 0x2bc1578522851b 0xa761768292852f) (w 0x15aa157c1e70fad 0xb6459e42bb8a5e 0x253a165c3e107b6 0xb5c1f042d180aa)) (q (w 0x189c2c542d586ba 0xbb62978b1685b3 0xbbe20684c7006d 0xb2c0af83951695) (w 0x16ec22142cb8dae 0xc9620084eb00e6 0xb2a195c6691359 0x464511432f92ee))) (q (q (w 0xd462478b8c8693 0xd4e2dd84010879 0xd4a1abc5bb0ab1 0x11a40cc4359960a) (w 0x1cc1928503087e 0x10e20ccc40109d6 0xcf21aec4430082 0xf8c4f743638276)) (q (w 0x133a1bdc62b126a 0x2c7a1d1c1170822 0x9841b143a985be 0x8f4205858a86c7) (w 0xf0633887a4876b 0x13521e4c25b0011 0x2c721e5c54b09c6 0x178449b43d780d6)))) (q (q (q (w 0xf7633389d687b7 0xf960f781d90eed 0xfc21f3c04b0679 0x1a1c19a43f39046) (w 0x2ca41f882f50602 0xc1c1ba86730472 0x1352180c7371316 0x4e459543f9882a)) (q (w 0xb0e18389530586 0xcdc06383ab031d 0x31e18784af0272 0xc3e271857509ad) (w 0x27e21d5c6730fb6 0x2cac1f183ab0c46 0xeae33987db066e 0x1f6c1d5862b061d))) (q (q (w 0xcc41f9430f8ce6 0xd34411430d861a 0x634326818b07e2 0xc3427f83f70eaa) (w 0x6c15a418b8ce6 0xccc3228009045a 0x18e441183f11652 0x31c0a086730316)) (q (w 0x13fc1fb86730eaa 0x11cc166401b861e 0x15dc26a844d08ea 0xdec127850f0aea) (w 0x6c1f183e9126a 0x1d543ed82c30206 0xac25984ff0ce6 0x31e00b87ae8037))))))) (q (q (q (q (q (q (w 0x6e00d81038056 0x62e2a484e307f1 0x6c01583011771 0x24d415b80768037) (w 0x84004418d869e 0x10544ee8aed0043 0x8b62a484e30916 0xade271854913e9)) (q (w 0x24d449481330f5d 0x13b410b8673006a 0x6e01580170036 0xae26a86270b4d) (w 0x19cc10b82b7172d 0x25e437386b8806b 0x2d043c7877b031a 0x1ea43c187a30f2e))) (q (q (w 0x1ef4289850b0036 0x62c226418d8c9a 0x16040c642c389fe 0x86456c843b0882) (w 0x119415b8549039a 0x245308495089a 0xd44e282c30c46 0x143c33984e309fe)) (q (w 0xb0e0018142831b 0x136c26c84f70ac9 0x14cc2ee86568603 0x3643fc815c861b) (w 0x1cac40387350d62 0x56c0078156861f 0x92c2088690801f 0xcc631887ba8497)))) (q (q (q (w 0x2a521bdc54b07b1 0x23221b5c63906d6 0xe221d5c23d1222 0x5120d6c1ad068a) (w 0x152c56241458176 0xe2631a8ac0868b 0x72423a847b1571 0x826104873c87b3)) (q (w 0x2a421f1c63b13a9 0x7bc1f043f1827e 0x14ac4e343f385c2 0x33406c868887ef) (w 0x101e3988b8087f3 0x16a208c6ed0fa9 0xc1c3164413821a 0x10c631787ba882f))) (q (q (w 0x12463d48479802e 0x130a24dc25504f9 0x4bc417449d81e6 0x12d63e986408947) (w 0x794320875d12a9 0x7d447044c786c2 0x13364dc82788993 0x28ea1edc42107b5)) (q (w 0x97a210c8530802 0x155c542425f85ba 0x13be53e84da89db 0x13de239847709b5) (w 0x1132023c04713a1 0x274a291c5170a0a 0x17c21e45398956 0x150c542453d883e))))) (q (q (q (q (w 0x100e201849c8a7f 0x1bea24ec37514e1 0x112c29045438b2e 0x11ac252454f888e) (w 0x155e05d87e4894b 0x5aa1f1c44b07c5 0x23c432e40eb81d6 0x15960de857a8ab3)) (q (w 0x15de12384110659 0x276a07fc00301fd 0x121c4df4583873e 0xfda2c8c1f1112a) (w 0xb7c58143f78d1e 0x5e60bc86528b2b 0xbd2084c1090e19 0x20b217ac2eb126a))) (q (q (w 0x4a42b845978b92 0x11a43ee87c88253 0x19c417a459988da 0x814048829685eb) (w 0x19a40e0429785d2 0x14dc0ed856e8b3f 0x16c416285a28b4b 0x17cc2fc841b0afa)) (q (w 0xf762a583dc8b47 0x11222d3c06b13fd 0xbf45754449888e 0x17942ad87128b5b) (w 0xf6e2d783da8b8b 0x16be031841906a5 0x292a2e7c0f31271 0x3fa2efc5371102)))) (q (q (q (w 0xe6452640ff800e 0x178e1cc8ab68bc3 0x61a2f2c39907bd 0x50a0c3c3430546) (w 0x152c26a8177095e 0x5de20f8b268287 0x8e42c382b11131 0x1b6a2f4c5b10afa)) (q (w 0x30c3e243438686 0x1f1205fc0bf0686 0xd1c1a586db0176 0xc1c2be80bf0c5a) (w 0x9742f48292817f 0x2ec19c40c3817e 0xc7a12ec0c3060e 0xac611c85870562))) (q (q (w 0xa4a1a1c62f0f51 0x168412e82b1123e 0xc1c2be80bf0186 0x242be8176817f) (w 0x2fe2be8379017e 0x2411e88c90011 0x8f4204858a8187 0x2fe2d880be82ef)) (q (w 0xc7a12ec0870579 0x1b82158c23906fe 0xf4215ecb29113a 0xd1e18388a50e8e) (w 0x1ea21a5c239166d 0x18cc3d44409818e 0x130c28280fe8b43 0x3cc00445e98952)))))) (q (q (q (q (q (w 0x13ac1eb40e381c6 0xb44067868481e7 0xc6c185800887af 0x161a2f8c321047a) (w 0x11322f9c5c70b72 0x71a2fcc4fd0a12 0x19a409046178302 0xeae07e83aa8243)) (q (w 0x16621b5c3ad06d5 0xec415e45998ab6 0xec61008862857b 0xf6230dc6710ed1) (w 0x1fd406243d98ac2 0x85616d8214818b 0xe1a0a9c1db02a5 0x74403b40b7816e))) (q (q (w 0x7460f6832e80ef 0x24f21c3c3ff0b2d 0x4545ad45979076 0x6ae0f981aa8c3b) (w 0x18de2d884050b11 0x190e2be85b1101d 0x17920e2c1bd0389 0x178a322c1ef05c2)) (q (w 0x3aa2f1c5ab048e 0xb7c34040eb80d6 0x15da13ac27504e6 0x2ba2bbc1190a5e) (w 0x6140da446188c2 0x21aa0c2c0a5128e 0x19c62c2865788be 0x19fe1ff8b3f0b09)))) (q (q (q (w 0x1a0634288550ad5 0x3d42e7801f1561 0x4c42738a8c8b9f 0x1a1e20c84408d0b) (w 0x27220bcc24702f1 0x247c506435586aa 0xa7617b829c8d1f 0x215217bc39f0bbd)) (q (w 0x7c42e439f87ae 0x29ea2efc6271476 0xe5434146918732 0x1a6612086428d07) (w 0xc6a34dc2b3122d 0x41235cc30b01c2 0x17bc4b842f585ea 0x19ae335879e8d7f))) (q (q (w 0x1e7a362c89d0f3d 0x176406e437586ea 0x243c25f83208da3 0xa842b081c6897f) (w 0xbcc1db86168ac3 0x156c4b04617928e 0x2fe05f879e8da7 0x1b663d884790f55)) (q (w 0x89a370c55507c5 0x1b9608c832d0f9a 0x5aa0ebc1d702a9 0x22075c0eb13fe) (w 0x5ae16389fd0d0a 0x5aa373c4190871 0x5aa100c4e70402 0x263c45f416b89ce))))) (q (q (q (q (w 0x11e2be80468dd3 0x1bc6025803f0875 0xcea379c0490875 0x1e7a37dc03f007a) (w 0x740044701935e 0x133e44684ce8e0f 0x158a384c21311b1 0xc7a2b1c4770ae6)) (q (w 0xf822b9c30b01d2 0x1f4c37e86410532 0xa661af86a90d5e 0x221aac38f06a9) (w 0x1e7a1afc4230262 0x49c21143e18dd2 0x4b44be412786be 0xe9c0ea895c86bf))) (q (q (w 0x242449241d58a6e 0xc6e18d879e8dd3 0x10fa386c62f0f21 0x21a388c41f1212) (w 0x21e05880ab054a 0x2b9a152c5dd0ffd 0x156c43245dd92ee 0x22042d247138bd6)) (q (w 0x2e022d2c537074e 0x13da38acaaf0e5a 0xf741a285990aca 0x4dc26b45658a96) (w 0x12543434137895e 0x91c12f4599889a 0xe3e1c7868284bf 0x23fa341c3730f3d)))) (q (q (q (w 0xdce1b98309075a 0x25021d6c12d1479 0x188c26140ef81de 0xd7e20a835e8d0f) (w 0x2e2230ec61d0889 0x98620f836304c2 0x1e7a1b1c41514fd 0x299c32e40fb81f6)) (q (w 0x3b43cf471b8bce 0x1c763e2879e81db 0x6960e581a50391 0x1e7a185c30b0f3d) (w 0x8ac3cf437d86fa 0xee61dc879e8457 0x1e7a18cc3190f3d 0x8dc3cf431d863a))) (q (q (w 0xd9e1b3879e846f 0x1e7a1b8c3710f3d 0xc7c3cf40f581ea 0xc86190879e863f) (w 0x1e7a07bc0f70f3d 0x3843cf40e581ca 0x3a6074879e81c3 0x1e7a078c0f10f3d)) (q (w 0xc1c3cf40fd81fa 0xc5e18b879e860f 0x1e7a184c3090f3d 0xdbc3cf436d86da) (w 0x8ce119879e86df 0x1e7a11cc2390f3d 0xc4c11f423d847a 0xe061c0879e847f)))))))))) (q (q (q (q (q (w 0x1e7a1bfc37f0f3d 0x227c3cf471f9132 0x1c9643a879e8e47 0x1e7a346c68d0f3d) (w 0x24fc3cf472d9202 0x1cde486879e8e67 0x1e7a39cc9150f3d 0x22943cf473b91d6)) (q (w 0x1d06437879e8e7b 0x1e7a1e8c3d10f3d 0x24ac3cf474f91f2 0xb06160879e8eab) (w 0x1e7a2e1c5c30f3d 0x243c3cf475d91c6 0x1da6488879e8ecb 0x1e7a3b5c9590f3d))) (q (q (w 0x26243cf47598eb2 0x1dde4ca879e8edb 0x1e7a36dc6db0f3d 0xb1c3cf478b8fda) (w 0x1e4650d879e858f 0x1e7a3cdc98f0f3d 0x283c3cf47a194ca 0x1eae54d879e8f4f)) (q (w 0x28ea345c68b0f3d 0x273c3cf47b18626 0x1f2654b879e8f8b 0x1e7a3e6c9fd0f3d) (w 0x272c3cf46a38d46 0x1d5e3ab879e8f9f 0x1e7a3eac9330f3d 0x2a4c3cf47d791e6)))) (q (q (q (w 0x1f6e5af879e8fb3 0x1e7a31ec63d0f3d 0x1df43cf47dd96aa 0x16d62da879e8efb) (w 0x1e7a3efc8310f3d 0xf3c3cf47e196a2 0x1f8e41b879e879f 0x1e7a3c4c7890f3d)) (q (w 0x154c3cf47538ea6 0x1fa6520879e8aa7 0x1e7a0a8c1510f3d 0xde43cf40d581aa) (w 0x2de18980b686f3 0x1e7a00cc3130031 0xed43cf435786ae 0xeae1d5879e876b))) (q (q (w 0x1e7a126c3130499 0x12743cf4417882e 0x128e251879e893b 0x1e7a29cc5390f3d) (w 0xc4c15547ed9066 0xaf615e879e8557 0x1e7a1a3c3470f3d 0x5dc3cf47f3955a)) (q (w 0x30e061879e82ef 0x17a2158c2b10f3d 0x2d4c3cf45e98626 0x3fe18980fe8feb) (w 0x1e7a2f8c5f10f3d 0xd2c3cf47f79412 0x1fe64de879e8697 0x1e7a2efc3130bbd))))) (q (q (q (q (w 0x173c3cf47fd9562 0x5ae0b5879e8b9f 0x1e7a100c2010f3d 0x15cc3cf44bf897e) (w 0x1ae635c879e8ae7 0x1e7a189c3130841 0xdcc3cf44219422 0xba41bb818486e7)) (q (w 0xdde2be8636830b 0x18de1a285eb172d 0x70440c80b70e81 0x2b642cc843b0b02) (w 0x159427f854b0286 0xf74239848b088e 0xb2433384e30a26 0x28e205bc37b068a))) (q (q (w 0x23d422b821b00ce 0x11cc3f58513016e 0xf742b2848b056e 0x152c27183450c6e) (w 0x142c333840906f6 0x2a6400441438f76 0x91c3d141c180be 0x1e9410d885911b6)) (q (w 0x1ee43bd82df039a 0xebc318873c8437 0x10ec02781c10436 0x196c32f8473071a) (w 0x18ac311844d0af6 0x151427e8a69092a 0x16c43db85a90a1a 0x189c43585bb0f3a)))) (w 0x18fc20084e910a6 0x10dc5090286 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(7,1261025489527685125),(11,16979255381),(12,9335092916379678318617),(13,139103321989303),(16,8560262142083242016902),(18,122113314269304000203890720),(21,71939609662750368669941926),(24,103374078517964623246032903),(25,129672347205793216497139744),(26,1139534415212847257),(27,693316547372087957579322564630),(28,1860056471602651158),(33,5172583969358076896419974768468118),(35,8560329690579020873879),(40,226505905651744),(44,10330469431197724491796),(45,1475820599486753849348),(59,703173518581394952883991117841),(60,3468379716618840866835),(65,4138077076589425978151056727736452),(67,515044717463179285298995593348),(78,16980287584),(81,106690655276233193636855816),(84,52896666541324006669254792),(91,631425893449107672498221531288),(95,15503646772),(96,15237582615368918556697),(97,8560307180824805031988),(98,1148557003938594840),(99,16980295765),(103,10330568516987066195975),(106,633902377916684141336640856116),(109,508960088569397265),(110,279807698175895012607363776544),(111,1148555357825917087),(112,84122639949876),(113,117108257235078),(114,86321663205428),(116,117107988783156),(117,65287897924442826694885522),(118,86321931657268),(119,117112082505881),(120,84122639835188),(121,117108257243269),(122,117108257234996),(123,86321663090740),(125,117108525670452),(126,117107988668468),(127,702645114753835061),(129,16980386006),(130,139104395993264),(132,5679297543922090788337194671267865),(135,1824027674583752780),(141,11806776448033617158161),(143,1396163716931985415),(144,1148557007093506231),(145,87421443301508),(147,8523395679932774555780),(148,3579028655863706599444),(155,999917878961758355),(161,1148549861475549308),(162,7895918115861831000198),(163,963870386419859607),(165,954848893111279751),(166,963870386419851397),(168,1148518520562286644),(169,3579060207449779937300),(172,557121078272726585324201902213),(175,1819489987679600669),(179,51509349549918677013035279974718914564),(181,118208238657588),(182,1819487788119474205),(187,1062973770631782452),(188,38387453524891682654838825),(193,15503892644),(194,477898356035339983554323030153),(195,12819341489),(196,140202699489439),(197,123709488251087),(198,76776124611458376238514308),(200,116010960257179),(201,1004404982089474194),(203,29319919473846178935914504),(204,1139538263369130137),(207,25692182568136027200978956),(208,10478448724796764299284),(210,67102393467518591308046478),(213,3579091736497744175129),(214,1135012671898615963),(216,7674566192526900969608),(220,16980287694),(223,1139543211373142164),(224,65289853509022959646417033),(226,9371810785588482941079),(232,7140200496266264110435793509998621),(234,572010482681241629),(235,84625951183758698876117000),(239,139103792021709),(240,436896996973273119),(244,2029313002487754702868),(254,255044967753895180733608304660),(256,968380033428299828),(257,29319919505384022590332953),(260,77379554463065167451660447),(266,2398355975300804952081),(269,77380661375801478974996628),(274,116011228913830),(275,84628386433217748785111057),(277,95119098552372),(278,1044958823038181559),(280,9445881516149313994911),(281,11342749748),(283,95118292983860),(284,11611185204),(286,11074052148),(287,774711505958502453),(292,31435871731111196889522201),(293,3837386685925652897799),(294,5756068781163868618805),(299,122113313990048935858929693),(302,326705636310078312847570544728398237859972),(303,89464680079549716725309476),(304,8781690615065556017287),(309,1035927981732978822),(314,49183728013831020999323606781685448708),(325,37478951172067865758367772),(326,11806488200064071442464),(331,515044718680813029445344657553),(332,1265580219130290208),(334,132503634845841),(336,140200551743647),(338,314470925711982435748956061728),(340,1148557009375445188),(341,92370050850869),(343,84628386433217747979804692),(344,1139508573870653492),(347,1153045214095073440),(349,1585336894333050912),(350,106115691372596),(352,100617059221556),(353,6715326495144419672197),(355,972865490710994996),(357,6490650874821122007319212233850909),(360,10330361346456203501573),(362,11806208965891655467037),(364,129756533653668),(374,15237582624166085664855),(375,5679649156072070306680192903675929),(378,139104395993281),(379,69825498456095),(384,628941247772833425907936116886),(385,1080969475564830864),(386,9194242064),(387,12282388532),(388,12550823988),(389,12013690932),(390,14093884491595690663998),(391,1589817399853654021),(393,70125667490447424199098421),(395,98417364869172),(396,103366039732276),(397,103366039601204),(398,97867541938228),(399,846774597487591476),(400,103365100077108),(402,117111948386457),(403,19647332212727234408218646),(405,9408979019154379514015),(407,58492522465413235592690020433908727837),(408,2064437),(417,1736829),(418,1148557009174143191),(419,864791743836618804),(420,84628017354219986402648089),(421,1139534963693428788),(424,7637744768021773295752),(425,959381083128144008),(426,4611978784842451255318),(427,139099563425844),(428,103371016826867835059552343),(430,1044953874766004359),(431,972895730904850585),(433,7969961827575019020423),(434,1148557007630377119),(435,106115557187636),(437,9334921798841399500947),(438,103916399468596),(439,139100906020916),(440,106115557072948),(441,9224241334397867106356),(442,139101174472756),(443,15503491205),(444,127558516514868),(445,1148557008301646014),(446,103915459944500),(447,139100905906228),(448,139100905775156),(450,7932820611758193541265),(451,16175128781),(452,140204713058492),(453,19647258394216945212899348),(455,1751935993403334700),(456,1783461190794838047),(461,1013396785898700828),(463,46524947481438514168553004791276707858),(465,12618036868861837647879),(468,89464680084040120937947153),(469,127557644099636),(470,7969961819875954598036),(471,140200686117036),(472,7969862735186594308232),(474,1062973771168653364),(475,106115691282591),(476,869292595154722868),(478,105015642783903),(480,141304224686144),(484,824254950284607620),(485,1148541614467727558),(486,224851335888900),(487,9335065917326802190388),(488,9371810781188288839732),(489,15680241429891131244592),(491,983009019209883096316450643986),(492,77076954032733892203765910),(493,132506655056079),(496,65289927318511755197464628),(497,9445881515601102094555),(498,711647910324084761),(499,7342659925882862485639),(503,1148557008704118973),(504,9408807852129016660127),(505,11806425149670160539665),(507,871543943390241411172929896479),(508,1824004580007124998),(510,42373645600374282755757428710665502862),(513,972894631594500229),(515,1932106369058676753),(516,16980295892),(519,31133160660864922755940356),(520,1400689310684733534),(521,215413657016293109397798830084),(523,1126024165750923316),(528,106114818875444),(529,8523395679932774531204),(536,2064469),(546,224306412503116),(548,1144037465621373086),(555,1148557008100139191),(556,1044953874564694152),(560,7674768869354546274446),(561,130302598054029),(563,2576175538829538314154138227048489),(572,712789),(580,4132476041012858945552),(584,1736791),(586,15101280465),(589,6752301057431852613767),(590,8855504620655411175476),(593,824251650810110004),(594,8855446084306689687696),(600,127008694296791),(602,229256563884092),(605,537330358696168155776319291525),(607,8560266648430977515572),(611,37783101313542316703850521),(612,11806353092076122742801),(614,257506036793989633953746829320),(615,3579091736498079531030),(630,986407080079646870),(631,65289927291495658212737160),(635,1076479072627450006),(637,1148538315932745878),(655,138553499222172),(657,14295875741),(660,1265545583842869270),(661,1585320401255530527),(666,12986944721041146249247),(668,972894630654926900),(669,1540281106178498585),(670,8560329696077518348423),(671,1013430327178879126),(673,1445715960505622566),(675,123710025072799),(679,138553499181212),(681,9445881522747591614516),(683,118211795411091),(684,5192928283521582204839591849230480),(688,77076658727186233151406222),(689,9482770499598668218582),(692,77380144848956864553672879),(697,959370085729984564),(699,314470925933356879279032705049),(705,38387564200831633624137759),(712,34155733495824480477560849),(714,89464680084040121072164881),(715,9445881516150320717996),(717,972869339471618183),(719,140204712779969),(720,1736757),(721,1144046262788219086),(722,4685909887870237401113),(723,10268852361),(726,77380144655278989489971345),(727,959381083732123783),(730,9408623198495705374772),(737,7969795168547397214260),(738,1148557009375387855),(743,7969952790684990742580),(749,111225344837137533896097839),(750,7139687984254038376057949189619716),(751,70125556800991177192054837),(752,96718751479049957876768785),(753,4685981958109330333737),(754,11806488200064608370720),(756,66196658576715272812552245),(759,140204712665279),(760,103364026220596),(761,139104396001444),(764,15101239502),(779,549703714644373313368162967694),(781,139104395731132),(782,222854899623069639660422750229),(798,633902378470167539337678536756),(801,15503909030),(802,96718751551107551914565649),(803,1153061709319610556),(811,9298240007367881932996),(821,1148550409083945012),(824,1135039063063806148),(831,1044959372122833032),(832,871539107318109128277006270468),(833,106115556941876),(834,118208238657671),(835,1130522268021588116),(836,222652312633348),(837,959351393092788276),(838,1148524020133707828),(839,8818579599613347905704),(840,96718751479049958212427805),(841,423386197419933718),(842,3547445),(843,227052842434582),(844,15503908903),(845,130302598029444),(846,3350797),(848,3547409),(849,7969714099905276977204),(850,2629943),(853,3449113),(855,3514649),(856,3547417),(858,3350811),(859,3416349),(860,103364361871412),(861,3514653),(862,3547421),(863,140204712902849),(864,3252517),(866,106115557081140),(868,3449129),(869,3481897),(871,3547433),(872,2576145825548512415943817095938080),(873,140202699579596),(874,217707194990636),(875,222657145061452),(876,138552828133500),(877,103366375145524),(878,3416373),(880,9445881515601102069975),(881,11474343214599618478088),(882,29319661106844104992694289),(883,8560262142083846406279),(884,8560329705974465691783),(886,3547447),(887,13208337187766832390185),(888,972891881876021383),(889,7969930296327293436039),(893,104465886683271),(895,3547457),(896,959372835784204340),(897,405366852517666820),(898,4685909891718998056985),(899,81923415285894),(900,62871263752303636082950277),(901,4422080338314117699579800034803847),(902,116558836768798),(903,132506252386440),(904,8560329705974465593479),(905,9445881522747994726607),(906,4169401032363879858193),(907,2793793),(908,105015844151461),(909,77380661420846272885686447),(910,104465886789684),(911,103366375276596),(912,3383607),(913,103915527053364),(914,100616321007668),(915,100615582834820),(918,103363288014900),(920,3514721),(921,1148518520964980788),(923,7969952822025031721012),(924,968391031027605556),(925,1153060604707446836),(926,97868145918004),(928,139100905914420),(930,4575283472122610548780),(931,1148518522240204950),(933,279807093712985176152765308945),(934,3481969),(935,846777345394130996),(937,633902378470167533839113682996),(938,1148518521837371444),(939,959367337286344756),(940,824251650474549300),(942,97866468073524),(943,14563876950),(946,124807187562548),(947,2398355975300804935697),(948,124805576818740),(949,968361341596360756),(950,1139516820878950452),(954,711654512695975969),(955,1148557009375043636),(958,5608481308422950846488),(964,783716505653289012),(965,972894631594336308),(968,100616925061172),(969,115461787683043720836161598),(972,11363433064927097757716),(973,887312490618208308),(976,968358592548855860),(979,97867072053300),(981,84122639843380),(984,8560239617486022017077),(991,1540287703919812687),(992,16980287516),(993,1139527808075669557),(994,118211795263540),(995,1720444882952577055),(996,100616656551988),(997,3383639),(998,7969961801733610037300),(999,117107988676660),(1000,19647332212716788175257620),(1001,3416445),(1002,8486358058452586397748),(1003,100615582687284),(1004,100616455241780),(1005,1144014920733589556),(1006,106114214592564),(1007,103364630306868),(1008,103366375317556),(1009,77076068480920418014887988),(1010,14430150804),(1011,3383679),(1012,139098758209588),(1013,123709488226454),(1014,117110606028852),(1015,981885336094474395),(1016,14563311640),(1017,106115154386996),(1018,86321663098932),(1019,117109934825524),(1020,137999716352052),(1021,34155954870289456265691158),(1022,116009483796532),(1023,38387453493361538668937248),(1024,9445881521098123124895),(1025,141295700901952),(1026,1148518522240098454),(1027,3416405),(1028,129757540286633),(1034,127008022667411),(1037,999917878961684615),(1039,1724914395571945504),(1040,176475777458214),(1045,3320765255823988736044),(1050,118210855846020),(1053,140200551833772),(1054,123709487784071),(1055,3383655),(1056,139104396099809),(1057,148568824309665231264286933004),(1058,1445725306958438462),(1060,436900846740176918),(1061,4685909891720205828118),(1062,118207768879236),(1063,4685765761687045324832),(1065,118761551708308),(1067,1445725303736819750),(1070,127558517170340),(1071,711652310518341665),(1074,1153061709319880926),(1077,9298240004618700030148),(1078,76171182140357687318487176),(1085,1139538264241840292),(1086,1139534964633067667),(1091,59243416400319521383055493),(1097,193528073035808),(1098,10330613552982870114321),(1105,34156139369260888378179616),(1108,154487893917728),(1110,18740379517029239962648584),(1111,3579051193653321211926),(1114,2433305),(1115,1148548761561579679),(1116,10330424401798990340103),(1117,7121298999746992791697),(1118,80273543823400),(1120,19647332181193240051105812),(1121,11437274089914821238809),(1125,19647258394216945212899336),(1126,9408965508355497320607),(1127,62870636653085369849487502),(1128,3579051193653321211912),(1129,5679624391829790533496166651469832),(1130,959367336615452819),(1134,8191075032088595030158),(1135,113260906021007),(1138,11806479192864883712025),(1139,4685864843627156733983),(1140,1153061709319749822),(1142,1720444884228038750),(1146,118209782145156),(1147,896316943107244164),(1154,105014636109975),(1155,1153060609606951100),(1156,1044962122310688903),(1157,869295345343234214),(1164,7674638255619302375569),(1166,1153061709118161007),(1171,16174915748),(1174,572004985794191385),(1175,8781650092015765151889),(1185,131404123218092),(1187,106115355779217),(1188,1787959290313760772),(1189,572010485097414688),(1190,1837530776884428881),(1194,11806425149670160670752),(1195,3023129),(1197,106115355779088),(1199,1396149973036507155),(1201,9445881522746920779964),(1203,7969930302377627287687),(1204,1148536666665402575),(1205,122609976574111),(1207,7674638256169058181253),(1209,9408924951217557463185),(1210,53199119357155448965939336),(1211,1585329197751574560),(1212,1396185707164459033),(1213,999917878961758343),(1215,118208171532420),(1216,1148557009039663292),(1217,9445881522747390484639),(1219,10330559509787811454981),(1222,15973802199),(1224,7932955736241568268447),(1225,11806208967541325561887),(1227,76471568700152851159310493),(1228,1589788262325731336),(1230,1148548762098712766),(1232,972895731106373767),(1233,53332152672281),(1234,139102047010973),(1235,16980230301),(1236,38386973832963681350451225),(1237,1148550411030372524),(1241,16175022289),(1242,1153060609002537147),(1243,11474018942780788867080),(1245,257506036793998641153001570312),(1248,29319919473846178935898120),(1249,8523368657784918950023),(1250,119861197504711),(1254,279807093712985205292776423456),(1256,70126220951332925597876358),(1260,19647073926779507122102294),(1261,38387564200831634563792928),(1263,118211661054084),(1264,572017632325910560),(1265,4685981958111478136864),(1267,4685968444011913281567),(1268,1004372543274754080),(1270,7674638256168252850309),(1272,1148538315999994054),(1273,1585320401457127453),(1276,1153060609606516909),(1279,84122438541444),(1280,34156213156237183216386080),(1281,11363487112520337170452),(1282,1585320400987086873),(1285,972895731307823254),(1292,1035925232349929606),(1294,436899197472735254),(1295,9445818456959444770976),(1298,10330613566177009647636),(1299,11806208971389683367967),(1300,1531270607113789465),(1304,1148541614534697119),(1305,1148545463832297679),(1313,972895731106570390),(1314,38386973864488878741905433),(1316,1445702214193750041),(1319,14093884491596093202487),(1320,999917878962176135),(1321,11806353092075787255839),(1322,28412044404924499362005014),(1323,8191322758108935348359),(1324,1139543212446990500),(1325,10330568524683647590408),(1326,14093884491596093464663),(1327,8560329700475564785799),(1328,123709487833223),(1329,138554573168781),(1332,118761551200403),(1334,132505581297871),(1336,1135039063399170237),(1337,111225344864159681416273961),(1341,11806353092076257116189),(1345,163281168023574),(1349,14295441555),(1361,10330568523584068886553),(1362,131957436235919),(1365,6493907013966452818001),(1367,10330613552982870097937),(1370,12987016787982039621649),(1377,4685909891719199383577),(1379,11437445244293988294681),(1380,1540278906014343187),(1381,1540282755445891091),(1384,1396163716931960851),(1387,999917878961823879),(1388,999917878961578119),(1389,1720444884026613847),(1392,8892402627796626940069),(1393,1071984267951915110),(1394,1130507972356915350),(1398,999917878961954963),(1401,711654505246302225),(1404,9408965508355497320620),(1406,1022421581635739802),(1407,1396172513494884393),(1412,1540314094212227159),(1414,3579091724402780667936),(1415,1002816058657857559997156835332),(1416,1842020078028251140),(1417,1639378441399312428),(1428,106115691372716),(1434,1720444882952609847),(1436,1720444882952626235),(1437,139104395755684),(1438,1819489987813892140),(1440,85772108210197),(1446,9408965499558397722799),(1451,1013410532210974855),(1452,100615985488004),(1456,1544804498760589406),(1459,15101182109),(1466,70126184012817578937352326),(1467,5172633491494854327299237135769750),(1469,9298240004617693397188),(1470,1585320400987365407),(1472,1585329197751148561),(1473,6752310067929776644246),(1483,16980385998),(1484,139103322095820),(1493,1387212592636002324),(1496,572010484828733462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612788,get4 s2612788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed4027825d0ef5 0x18c413c83a90472 0x1be42c586c90446 0x79416e89550b7e) (w 0x19b43d284c706c2 0x16ec3ce821b0af2 0x1ee43c7886b0b52 0x214c2868627092a)) (q (w 0x18fc3c184fd0802 0x50e28484e90286 0x86e184836d063d 0x63a12ec6a51185) (w 0x12c41f1436d89ea 0x152c2bd8a1f092a 0xf7615b8b668753 0x111c31785f90f51))) (q (q (w 0x10e420f80c287c7 0x12c629c857d0b62 0x1f3c061862710a5 0x14e421c84430082) (w 0x18c4183833c8187 0x91c371832c8a8b 0x44c0aa45658232 0xf1c35580c90f2e)) (q (w 0xf7c3de86f90286 0xaf43d281ef13b6 0x15943d18545071a 0x16a425887b70f5e) (w 0x16ec3ce82df0f06 0x13a427e84950186 0x18bc3d484010bfa 0x1fac22640c38c62)))) (q (q (q (w 0xf43bd80c307c6 0x10ec02781c100c2 0x100437886310a72 0x1ea427484fd092a) (w 0x298c16c41438c5e 0x3f401684c305b3 0xf8e29c8009047a 0x1bba14bc2970d89)) (q (w 0x1da42c444b1907e 0xac48286628987 0x136c51985eb0b6e 0x106c26a86270c46) (w 0x15163f287ae8057 0x107421d803d1415 0x18c407487c50012 0x137c28a845b0f76))) (q (q (w 0x25e22b2c4c10f5e 0x10ec088804f136e 0x27143de879708d6 0x1594369896b089a) (w 0x1ebc26f80c90982 0x1514260c1e709e2 0x116c22645458f1e 0x91c427456589e2)) (q (w 0x129c26f89688af3 0x1ac439a856a8af7 0x1e606580788b03 0x1e603c858107ad) (w 0x132c1ebc1070e39 0xf1c4f987290f96 0x6ae31881ab0f46 0xd243bb82310371))))) (q (q (q (q (w 0x1cd44c186b10f46 0x1454332856b0312 0x1e5c0d587bb0812 0x8c60f284c51346) (w 0x13f422685570fd5 0x2b6438345578a12 0x129c20088530876 0x113424a89c50a92)) (q (w 0x155c28484fd09c6 0x155e1ba861a8a93 0xdc423181770109 0xb43b4820d0426) (w 0xb1c03584050642 0x155432d4085847a 0x168c4c642c78c76 0x1d3c1ba843088c7))) (q (q (w 0x1f5438e833504b6 0xc1c05f82bd0fe6 0x256c4ba45998f46 0x1612147c28f0ef6) (w 0x16de1ff85c90b72 0x17262dd82330b19 0x18de2dc89b30885 0x178231dc8210bc1)) (q (w 0x3b418d45e190ae 0x192c2ea46d38702 0x5340de81728c97 0xacc01641bd82de) (w 0x6f2016c23b0b16 0x19da0dec66315f2 0x134211dc67b0a16 0xb7c23342b396c2)))) (q (q (q (w 0x1edc3d1877b0f76 0xaac3de87090f5e 0x189c01685d50b16 0x59c13a4467894e) (w 0xe843638ad1023e 0x5e41768411074a 0x1ed42ec82470a5e 0x1ebc3db87a30f7a)) (q (w 0x1e743dc84670a16 0x2c20685a9029e 0xb431184a7037a 0x106407180090c4e) (w 0x10ec239847108ea 0x110c2dc85b1088e 0x2a2c2d3832509d6 0x15e43d2411f8802))) (q (q (w 0xd3c3db87a30f3a 0xb3414987bd069a 0x7140ff81bb0606 0x3cc0b9814d039a) (w 0x16e43158269023e 0x189c01681bd08ea 0x106423880e30012 0x10ec22185b108e6)) (q (w 0x2a2c2d383250802 0x47e2758623094e 0xd6c4aa82ed0de9 0x14643da878f03da) (w 0x1e943de83310a16 0x1ebc3db879d0f72 0x189c01681bd0b72 0x106423880e30012)))))) (q (q (q (q (q (w 0x10ec22185b108e6 0x2a2c2d383250802 0x5362758623094e 0x1ef43cb85410565) (w 0x1ebc07981070f6e 0x47c0a687b90762 0x16e42538623037a 0x11cc20684430b62)) (q (w 0x38c004802d08e2 0x169c275843b0832 0x3ce20086271516 0x8f41da864b063d) (w 0x38c004802d01e6 0x189c31584470832 0x13ac22185b90876 0x38e2008a8b0b4e))) (q (q (w 0x109402484b902dd 0x10ec22185b1094e 0x38c2d384eb0802 0x116c29040e39516) (w 0x47e234844c81e7 0x47a0a6c2d30bb5 0x16ec404843f08ba 0x12a431384eb0802)) (q (w 0x59e0718a8b0b4e 0x189c21f81df023d 0x1e8c1d38178823f 0x48c39385d90f2e) (w 0x5e61ea816f1006 0x1e8c120812f0099 0x1c843648aff04e6 0x198c37a86f9071a)))) (q (q (q (w 0x1e9411d87c30992 0x1ee416f863f02f2 0x3720bcc6230012 0x1ef206ec5d90a5e) (w 0x5e401680dd037a 0x1dec3c781eb05be 0x1e743da87b90f6e 0x162c11184a70f5e)) (q (w 0x188c28c84b90c4e 0x7ac16f80dc805b 0x1ee43db877b0f1e 0x5e63d7879d0f6a) (w 0x146401688650f7a 0x46c401402d894e 0xbb43de88650cc6 0x181c3a887490dfe))) (q (q (w 0x1ee43db877b05be 0x16fc3d7879d0f6a 0x11bc247846b005a 0x16c421481b908da) (w 0x18fc08f85a90b72 0x188c27584010662 0x125423f85a7094e 0x59c54584a901c6)) (q (w 0x91c08e8326805b 0xe3415087a30f2e 0x21943318af91006 0x1e3c0bc81eb0f7a) (w 0x1ebc31f834b0a32 0x1dec16f87b70f6a 0x1ef208dc79d0f72 0x19f40fa865b01ba))))) (q (q (q (q (w 0x46c07983b90f4a 0x1edc3da87af08fe 0x1e743dc877b05be 0x11ac21f85a90b62) (w 0x1234236848f08d2 0x59c016845b089a 0x129c2d380e3092a 0x188c31586270952)) (q (w 0xb62758a8b0802 0x142424a89670899 0x24030840109fa 0x13ac01684031516) (w 0x46e247896681c7 0x3ca08ec5b114bd 0x136c21d81b909e2 0x13ac098841d06c6))) (q (q (w 0x66419840f380c2 0xb427587370b76 0x6e4198411f8802 0x13ac39b846902cf) (w 0xff20ccc02d0802 0x6ee46682650522 0xd3c1ad89810f49 0x1af43a6814d00ee)) (q (w 0x273439a872f0b7e 0x7ac16f85310ada 0x48c0dd804c80ef 0x1ef431a80770f2e) (w 0x11b4237877b02f2 0x1194247846b0a9e 0x1e3c3ce81670896 0x16a43da87b90f6e)))) (q (q (q (w 0x1cdc23f8199087e 0x18408e88530192 0x2407180f30f5e 0x3bc27584031516) (w 0x13608f8401005a 0x13421d841902cd 0x1cdc545800900c2 0xb427584030802)) (q (w 0x1864ff8442809b 0x1de22685030661 0x184246845b0e6e 0x13ac01684030b72) (w 0xb602684011516 0x10e422d848d00ed 0x1132026c5b90802 0x29b40dc40618a06))) (q (q (w 0x742ef885280ef 0x8fa071c40100da 0x1dc19840ef84f6 0x2b84077861880ef) (w 0x26cc013847316ea 0x6fc2e381b90032 0x16e420083310a06 0x1ebc0168783009a)) (q (w 0x2cec198402780ee 0x1482013c401004e 0x189c03185b70e1e 0x17a442981bf0626) (w 0x1004013800301fe 0x16ba013c5b9005a 0x11343d88009091a 0x1362dc84010956))))))) (q (q (q (q (q (q (w 0x1de226848d0dcd 0x13442980e70011 0x9c28b850500ee 0x18da026c4010b72) (w 0x9c282804d01c6 0x22013c5b90802 0x1414313807706f2 0x16e407d851710a6)) (q (w 0x13620080270a72 0x100401385390011 0x1dc24b835c81c7 0xde4313878a80ef) (w 0x100403b80e281df 0x1de2dc802701de 0x1ed43ce81fd0f45 0x1ebc3c787830f6e))) (q (q (w 0x32427e804d005a 0x18a442988f70afa 0x16e4077800914a2 0x100401384f10a72) (w 0xa12071c0770952 0x12c07185c90c26 0x3bc004835d0082 0x10042dc80270a72)) (q (w 0x3ce29789c081c7 0x70c57987750ef1 0x22a455740ff839a 0x1ed43bd80ff023f) (w 0xf401d88bd0f06 0x13401680e3087e 0x13c442980c909fa 0x128423f84a909ea)))) (q (q (q (w 0x3bc03b800906ba 0x10042dc80270a72 0x3fe08f878281c7 0x47e20e8ad9087d) (w 0x1dec3ce81e701fd 0x3fe3c787830f6a 0x1284071885d0466 0x214c064835d08fe)) (q (w 0x1dc27e84a90012 0x9c29c804d01de 0x9e2dc802d0802 0x10f401f803d0679) (w 0x1de02483e6809b 0x38e2e582390b19 0x199430a847700c1 0x10042e385150552))) (q (q (w 0x37c22640618b72 0x3be2da85170a0a 0x1dc02641238c42 0x1ef20a6c3bd009b) (w 0xe3441d83bd0f26 0x1e94496879682f3 0x20ec59483bd0f7a 0x38c25987f1009a)) (q (w 0x9c26f87af0802 0x6662dc885d0c52 0x1a6a0ddc0630fb9 0x11405680b1041e) (w 0x1dec17e805f087a 0x6ec3ce82470dca 0x13a43da84b30fe2 0x10042c684df0f5e))))) (q (q (q (q (w 0xc0c187b70b72 0x1aa2022c0270f46 0x3241a78a25096a 0x16342df84c3097e) (w 0x1e8c08c80450f4a 0x1ed425987f10332 0x9c26f87af09d2 0x22022c5b90802)) (q (w 0x1f243ab80ad81d2 0x2d645be87968333 0x6b43b0868b0e62 0x242b9834f0c82) (w 0x2d640a241ad8c7e 0xaf438e87250756 0x18a4074831c828b 0x6f41d58008837b))) (q (q (w 0x1162dc885d008a 0x1ef20dec5230975 0x18842b2865b1762 0x137c3d787a30232) (w 0x7c42c6860f0c12 0x1ed425987f10ef6 0x114250848d09d2 0x9c20085b910ba)) (q (w 0xe341eb815a837f 0x1ca435887e70caa 0x7c4297856f0e6a 0x19720e2c7f100ae) (w 0x7143ce41eb9076 0x6b43d241c58936 0x7ac3de81c5028a 0x183c3bd81bd037e)))) (q (q (q (w 0x123421986130c12 0x16fc022847f0942 0x12cc42e858d0c42 0x1ebc27487b5005a) (w 0x16e4071802709be 0x2c2434540458802 0x11411e800909ea 0x15bc39487cb1366)) (q (w 0x11fc250877b03e2 0x1ed429784b30fe2 0x9c26f87af09d2 0x1f5412d890a828b) (w 0x164c13841ad860e 0x6b43d282db04f2 0x1f9c0bc8651028a 0x15bc39a87290d9e))) (q (q (w 0x10042dc80e30a5e 0x1ebc05f87b70446 0x1ed40f8847f09be 0x12843bd805709d2) (w 0x1fc402282330f3a 0x165a0a2c4b3004e 0x1e920d6caf90c16 0x624118821d0cd6)) (q (w 0x14143c781ad0a4a 0xb431081450f7a 0x13a43da84b30fe2 0x1ebc20085b901c6) (w 0x26cc24b84a109be 0x3ec07f4145804e 0xd3c36d40ff8192 0x15c439587d30c82)))))) (q (q (q (q (q (w 0x5142c285bf01fe 0x11fc250877b03e2 0x1ed425987f1005a 0x10042dc802709d2) (w 0x105a07fc0450466 0x268c3cb414589e6 0x5e4026800911aa 0xc1c3d787290fce)) (q (w 0x16d41e4833c82f3 0x1ef41de8b5911aa 0x15ac5be852f0f2e 0x1c043d281f302f2) (w 0x1fc425b81450a42 0x1ebc27487b50966 0x16dc183863f09be 0x38c022823d01fe))) (q (q (w 0x51620085b9004e 0x1f5434782eb0c31 0x5e618380bf057a 0x1a3c19a8a190c31) (w 0xc1c05f8401009a 0x8cc07f81450afe 0x239a026c5b9008a 0x19e43cb861f059e)) (q (w 0x13441d83bd0f7a 0x15fc0bc87a503e6 0x12cc3f880ff028a 0x137c3d784e90f6a) (w 0x18fc20085b901c6 0x13601380450466 0xa843d281e10f2d 0xe3438287bd075e)))) (q (q (q (w 0x106413440ff8fe2 0x26430882cd08fa 0x62422680d51466 0x141407f85850b6e) (w 0x7843cb85b50bce 0x16e407180450466 0x1e8c56187bd0802 0x1fc426f87af009a)) (q (w 0x9c27487b50966 0x10042dc80e30246 0x7843cb8ac30f7a 0x137c3d7804d0f46) (w 0x12cc3f884e90f6a 0x114c2b84099804e 0x1f4c39a882b0c82 0x1aa43588299072a))) (q (q (w 0x3560f9815b115a 0x9bc39f86ff11c9 0x10f420682490b3a 0x175c12380d5009e) (w 0xd542be899d0f6e 0x1ef408c81f3143a 0x1a2206ac3611586 0x22e400782ef1592)) (q (w 0x1bfc35887cb04ae 0x16fc32087630eb6 0x149429680d50b0a 0x2643c781ab06c2) (w 0x2b0c3de81e10f2e 0x3fc3f8811903e6 0x1e8c02282330f3a 0x10042dc80e3009a))))) (q (q (q (q (w 0x13a43da84df0f5e 0x1ef2007c4b3004e 0x38c292852f1356 0x137c3d784010b72) (w 0x26601384e90f6a 0x1cd420686b1006d 0x79c01bc56b099e 0x3563d781190b72)) (q (w 0x1e9404c8119006d 0x1e8c20085b9001e 0x1ed426f87af009a 0x9c25987f109d2) (w 0x9041238ae28247 0x71c2b184710d26 0x5fc28b844d0126 0x16b44b985051232))) (q (q (w 0x76c3bd879705fa 0x1a0c09181cd03e2 0x1e9404c80d50f1e 0x3fc3f88119001e) (w 0x1e8c02282330f3a 0x10042dc80e3009a 0x13a43da84df0f5e 0x224a007c4b3004e)) (q (w 0x2254358873503e2 0x1e7400784a10ef6 0x1e8c08c80450466 0x1ed426f87af009a) (w 0x9c25987f109d2 0x19242b48740801f 0xe4c59c8a7a808b 0xb5403c828d0daa)))) (q (q (q (w 0x1f9c02289070782 0x15ac39a87290dfe 0x1840f387bd0a5e 0x6e428c848d0f1e) (w 0x16142e486210f3a 0x100400787bb0b8e 0x1ed425987f10b72 0x9c26f87af09d2)) (q (w 0x241c50183c0801f 0x1cd434a8bab01a6 0x34c3de852f0ad6 0x1e3c310806103ce) (w 0x14642c28223091a 0x10042e38b3b0372 0x1ed425987f10b72 0x9c26f87af09d2))) (q (q (w 0x44c01b4027801e 0x3c0138330806f 0x1ed4286878e801f 0x1e0c3d281f303ca) (w 0x14343da4027805a 0x214c15582d8808b 0xf8c0d880ab05f2 0x1004001806713da)) (q (w 0x13a4013809d039a 0x24c00784fd092a 0x78c3bd87b50bf2 0x1143c781cf0f2e) (w 0x29a2026c02d0f06 0x21c02f800911ba 0x17e42a38093009a 0x78c3cb877b0a12)))))))) (q (q (q (q (q (q (q (w 0x1254022878f039e 0x1e0c3da84e909fa 0x29a2022c1cd005a 0x70421d404d81ce) (w 0x24c48c861708e2 0x10040268523091e 0x7c43bd8027039a 0x79c3c781db0f2e)) (q (w 0x1860168783008a 0x16c43ce85770f6d 0x1ee4200843d06a6 0x1140168783001e) (w 0x1e603084df0f5e 0x29403c87010f45 0x162c0da87bd0556 0x60457e818908e2))) (q (q (w 0x185c1db85d506d2 0x2464179894705f2 0x145c28c848f0126 0x3c2008523097a) (w 0x7c43bd8027039a 0x79c3c781db0f2e 0x1840168783008a 0x1ef4238807880c3)) (q (w 0xa3c05885610c2e 0x1e8c0bf8027039a 0x148c049848f11aa 0x1dec0f3878f00c2) (w 0x1140ed879703e2 0xfd203cc02d0f06 0x6cc1db85610cea 0x1e40c280af119e)))) (q (q (q (w 0x148c28c848f0126 0x1e3c03080e702fe 0x76c0f3877b0f2e 0x9c022856703e2) (w 0xb43c1800f039a 0x15dc2b087bc804f 0x5fc04987a3119e 0x14c401b404591aa)) (q (w 0x1edc0228797006f 0x1ebc3da886b0afa 0x145c28c84370866 0x6143f2850d0a46) (w 0xc1400480e7009a 0x100404f806700be 0xb43c1800f0f72 0xdc3d74045804e))) (q (q (w 0x39c02687e5086e 0x9c01687830802 0x281201bc50d0f6a 0x1f943d781131332) (w 0x1ed4013802d0f06 0x1c5445e40618a1a 0xdc03080c901f2 0x3c3dc850d0f6a)) (q (w 0x1dec027802d0f06 0x1e62438152806f 0xde3cb8045006d 0x2408f80790f5d) (w 0x13403080c901f2 0x10cc23584350f6a 0x10043cb8037092a 0xb43c1800f0f72))))) (q (q (q (q (w 0x112c022877b009e 0x11ac0d481c2806f 0xb241dd85f480c3 0x270203cc47d034a) (w 0x14942a887b5090e 0x100421c85b100f2 0xb43c1800f0f72 0x106404b80c9004e)) (q (w 0x1e607380f90012 0x1ef41dd81890349 0x1ebc3da848701e6 0x18403c84df09d2) (w 0x3e40048097007a 0x3c3dc80c901ce 0x13c013802d0f06 0xdc22380450ef6))) (q (q (w 0x1ef429787fe80c3 0x175c1c683bb090e 0x143423e81c90f6a 0x16ac36840798f72) (w 0xecc13080878f6e 0x1cd435882270f46 0x1ed43de84870ade 0x14942a8818908ee)) (q (w 0xf445e82df00f2 0x1c00180970832 0x21a03cc4470f72 0x7c3ce818305be) (w 0x1ee4243802700da 0x296c3d14087801e 0x1ac4043800911aa 0x21e243856f0e6a)))) (q (q (q (w 0x15440c487b50f7a 0x1e0c00787b90a4a 0x1dec0278027005a 0x25e3f287af088e) (w 0x1ee43de852f010d 0x1dec0278027001e 0xb43c187e50f5e 0x21ac23d899c810f)) (q (w 0x1d40bf85bb038e 0x3c01684010012 0x2244694099888e 0x1e0c35886a10142) (w 0x22439a8b808113 0x264036879d05be 0x121c04383bb0a32 0x1e404b850d0f6a))) (q (q (w 0xb43c1800f0f72 0x1143bd804f004e 0x1843f287af006e 0x214c28c8b7a806f) (w 0x18401b8433086a 0x148c0078401088e 0x11628c8330806f 0x10042e48a710635)) (q (w 0x29c41904061801e 0x5fc3cb40798afe 0x133408381130d16 0x16ac03c858d0446) (w 0x1edc030879d05ba 0x145c28c886b0afa 0x3c3dc84010616 0x13c013802d0f06)))))) (q (q (q (q (q (w 0x3ec3f287af0f4a 0x1e5a043c437008a 0x46408987a3029a 0x8e400f84cd0012) (w 0xb742d5858d0446 0x1843db879d00f2 0x146443586290afa 0x3c3dc84010a2e)) (q (w 0x13c013802d0f06 0x3ec3f287af0f4a 0x21c2198437008a 0xe3448e87bc80f3) (w 0x121c06d80dd1402 0x1edc0e082dd0ef6 0x16c421a842f0f3a 0x21ac33e80610b52))) (q (q (w 0x146431586270f6a 0x214c34385170a1a 0x1f943d78079009a 0x10043d2804501f6) (w 0x116013800f0f72 0x1ebc0898531032d 0x9c01687830fca 0x1ee42438797009e)) (q (w 0x1ed4107877b001e 0x11401b81fb0422 0xde0228037035e 0x1ef2022c2d302d9) (w 0x15ac292852f0d7e 0x1eec3588735004e 0x13c013815d0c62 0x1e0c01b878f01a6)))) (q (q (q (w 0xfcc182404d805a 0x1343d2835b12aa 0x34c0ae86af0dfa 0xdc3c7804f004e) (w 0x3c3dc802d0f06 0xd3c08c88ca809b 0xb8445e85730f46 0x18c03682330332)) (q (w 0x3c3dc879d060a 0x13c013802d0f06 0x1e620386fc80c3 0x121c0cd80a31701) (w 0xb7403c83f30e2a 0x33c4bb868080f3 0x1bf4355873105a2 0x1fb41a789550df2))) (q (q (w 0x19c02f8009016a 0x1e9403080790ef6 0xdc3c7804f004e 0x3c3dc802d0f06) (w 0x2442304061809a 0x814362829705d2 0xc4300827080f3 0x1b6c11187a3048a)) (q (w 0x28143cb80790ae6 0x14e403a84330ae2 0xdc0278401000a 0x184026800f0f72) (w 0x1a9c3e5802f04da 0x1e0c06786ad0d96 0x1dea018c027005a 0xc400480671702))))) (q (q (q (q (w 0x9c4bb8681005e 0x32c064800f0f72 0x1e0c01b878f01a2 0x29743de4031805a) (w 0x2fc34687b700eb 0x56c08381190f46 0x1cd439486b10fce 0x9c00787b90062)) (q (w 0x1340168783009e 0x17fc13c403180c2 0x16ac11185710c82 0x2fc3dd87b70e4a) (w 0x10b429c40798eda 0xde4484800913a2 0x2b1c3db857d0b62 0x9b402684010f46))) (q (q (w 0xc40ae86a70e42 0x9c0168783009e 0x1fb41a78078810f 0x1fdc37d800901d2) (w 0x1cd404382bd060e 0x1ab435887d30d96 0x9c018815d0d52 0x1ee40168783009e)) (q (w 0xc6030804d001e 0x8cc00480e90985 0x1e742dd81bb00da 0x100402680610062) (w 0x2ec52181668063 0x137c25384010a72 0x13601887af0fca 0x268456c85450f45)))) (q (q (q (w 0x137c00e804d0012 0xc43d787e5094e 0xc601b802d0f06 0x1eea01bc2bd0675) (w 0x13c3dc850b0186 0x1ed42a4800f005a 0xf401f877b0062 0xf600e800900be)) (q (w 0x162c5388631063d 0x7c0a18008809b 0x189c435842f009a 0x142c42987bb0c56) (w 0x1ee4200803d0a12 0xc43da800f09d2 0x1362858330807b 0x13a4200803d0a72))) (q (q (w 0x2122018c0310f6a 0x1c7201ec5310226 0x14bc4f1404f91ea 0x1bc400d83e280c3) (w 0x1ed427484fd092a 0xdc3a387bd00c2 0x2fc21087b70802 0xc1c3fb804f0f5e)) (q (w 0x1ee40138031057a 0x1bcc1f14037801e 0x13a427e84950036 0x6e018800f0802) (w 0x1e5c00d803d0f69 0x13c3d7803716b2 0x1e0c18382bd0fee 0x14f200dc027005a))))))) (q (q (q (q (q (q (w 0x1dec2d8884b08fe 0x14bc2bb85910f6e 0xf62d88046806f 0xb444bb80cb0d01) (w 0x11e3538729055e 0x3ba027c2470d2e 0xc8418d82390c4a 0x13c3c780fb0d06)) (q (w 0xdc3de803d0f6e 0x1ee420084c5028e 0x1e8c0138783001e 0x1f743ce802d0036) (w 0x12401781070062 0x3ec2a284d4806f 0x1ebc3f284a709be 0x1e8c3c18049006e))) (q (q (w 0x2b201bc02d0036 0x13a01ec7e50f8a 0x19c2024c5ab0496 0x1243db857d0b62) (w 0x1fb434183750f1e 0xdc01e87af0292 0x3c3dc8401020e 0x6c3d180270f06)) (q (w 0xc43ee879d005a 0x1fb422f849c806f 0x28cc0dc404f801e 0x1e3c060804680c3) (w 0x21ac03085190f7a 0x24017841f0cfe 0x16c41bc8585009e 0x9c3c184010afa)))) (q (q (q (w 0x1e74016801b0f46 0x3c3dc80310fba 0x37c5028796808f 0xa4c37585230e62) (w 0x18941848239065a 0x3ec341831b0642 0x15dc3de82470232 0x1f743ce80470f6e)) (q (w 0x1e0c00d87a30062 0x13e00787b9005a 0x1edc02780490f1d 0x3c3dc8119008e) (w 0x6c3d180270f06 0xc43ee879d005a 0x3ec2a2881a808f 0x1ebc3f284df007a))) (q (q (w 0xb43c18037008e 0xf8a00dc01b0f46 0x10ec28585f90832 0x100400784fd092a) (w 0x1ed401bc4e90062 0x1cd40e8401b8036 0x90411240478dfa 0x97c13982a10f46)) (q (w 0x1be429786c90f7a 0x268c4aa8b0d0f2e 0x1e743db82dd0b56 0x88c119834f023a) (w 0xc6c39e80090f5e 0x12dc25c87fd0fee 0x100431584ab094e 0xc4013802d0f06))))) (q (q (q (q (w 0x3c3dc80370f6a 0x2012024c01b0f4a 0x14bc3cb87bd16b2 0xc6c1a78b0d0a62) (w 0x103a027c3070fee 0x1cc456885710906 0x1bd437e85270e42 0x91c16e8955161a)) (q (w 0x88c541825e80c3 0x154030834f0642 0x16ac12482471376 0x195a030c11905ba) (w 0x16c451985850372 0x26a43db87bd0afa 0x100402787a300c2 0x6c3d282dd004e))) (q (q (w 0xdc3da800f0f72 0xe7a027c02d0f06 0x1be42e0810d0d56 0x23942638b0d0716) (w 0x46c0dc87bb06c2 0x1c543c780090ef6 0x3ec07e80e9097a 0x9c200804f0192)) (q (w 0x1e0c01b87b50062 0x6c3d282dd005a 0x1e5a027c00f0f72 0x136c4bd810713b2) (w 0x1edc3d184c1048e 0x107408e89a10f1e 0x1f9426f803d01f6 0x100416e804f0f5e)))) (q (q (q (w 0xc4013802d0f06 0x3c3dc80370f6a 0x6e024801b0f4a 0x17241ab845f10d9) (w 0x100400d879d0b76 0x1ed200dc031001e 0x6a01bc01b009a 0x12628c803d8662)) (q (w 0x1e0c3ce858105a1 0x15bc23f8358809b 0x1a9c35887cb0e6a 0x13e01b8031004e) (w 0x1e9417c83b31175 0x68a030c34f06b6 0x18418a86df0d76 0x4400680530ef6))) (q (q (w 0xd240ae87970f46 0x13406b804f1546 0xdc3c180490f1e 0x13601680270036) (w 0x18d43cb86691001 0x1ac4023404f8f7a 0xc52023c2af0d5e 0x1adc36e819d002a)) (q (w 0x440068842802b 0x5d400a86a902ba 0x23341e38aa50396 0xd6c02387a316b2) (w 0x1ee406b800b0f4a 0x64013800f009e 0x149401687830036 0x14c43cb85270a5a)))))) (q (q (q (q (q (w 0x13429787bd0c6a 0xf43e0803d006e 0x105412684ee801b 0x1f9426f81b90a32) (w 0x1004005800d0f5e 0xf400d8031005a 0x18144ab81548017 0x176402b82df020e)) (q (w 0x1edc3ce877b09b6 0x16ec23f848f08d6 0x10fc21d85a90b62 0x6e42bd84150f7a) (w 0x10043f284df0192 0xb43c1800f0f72 0x3601e8031004e 0x23343d280470f45))) (q (q (w 0x1e5c3de86350656 0x11cc26785310a5e 0x180a008c0d3081a 0x1ec2eb81a3008a) (w 0x1d143cb869d125e 0x25dc50284450dae 0x1b743a687350f32 0x1aa435686b10d6e)) (q (w 0x16a438a81570ef6 0x10041a9843d0f3a 0x34c005863f0062 0x14643c78a1d0022) (w 0x643db87fb0372 0xdc01e800d0f5e 0xb43c180270036 0x4a2008c00f0f72)))) (q (q (q (w 0x1e3c069801108fe 0x6c01b80270a32 0x460168783007a 0x45c2094015820e) (w 0x55c0ae895507e6 0x1243c780d306b6 0x2c00d80270f4a 0x343d7802d0f06)) (q (w 0x1a9c37a800f0f72 0x115c15d87bc8063 0x6c01383490f46 0x1ebc0168783007a) (w 0x1ca43538037001a 0xc601e87c10062 0x4643d1845700e9 0x80c298804e808b))) (q (q (w 0xe43de84570f46 0xdc28c878f008a 0x643db800f0f72 0xb43c1803d0036) (w 0xc43f3800d0f5e 0x14643f783368073 0xf1c55281cb0a06 0x640078635119a)) (q (w 0x1e8c00a803d0036 0x4408987970232 0xb43c1800d0f5e 0x2b6c01986fc802b) (w 0x14bc012c5d9004a 0x2c4434480150f7a 0x1e940088117021a 0x9c01887e70072))))) (q (q (q (q (w 0x3c3dc80370016 0x343d780190f6e 0xb43c1803d0036 0x113c3df84448023) (w 0xf3408987970312 0x1edc1d1800b1596 0x1e0c01e801b0032 0xdc00687af005a)) (q (w 0x149426580110a4a 0x5600687af0022 0x14ec3cb85150311 0x1e9401287bd002a) (w 0x1f9c00787b9004e 0x2c5658689079a 0x643db87cb0746 0x44292803d0036))) (q (q (w 0x1e0c01b800d0f5e 0x4840dc400b805a 0x1ee447687bc802b 0x1e8a012c7e70a4a) (w 0x1cd43588349002a 0x9428c878f0ad6 0x3c01b80270016 0xf400d80190f6e)) (q (w 0x343d7802d0f06 0x149402880110a4a 0x2e01380370022 0x3602e813102d1) (w 0x1372007c483021d 0x1a42008c4af0272 0x18e41b940159492 0x143c2f5844c8033)))) (q (q (q (w 0xbd43de8345016e 0x40c0a7832309fe 0x1e0c10b80c48037 0xb43d640258ace) (w 0x1e1401a87b3002e 0x1ea200bc01b004a 0x1e0c063801b805a 0x9401a8782804b)) (q (w 0x188c2ba84d4804b 0x1416140278c9a 0xb6257818a800b 0x1fac1048005031a) (w 0xc8c2e88b990916 0x53c00b864f0ce6 0xdd2002c4e3004a 0x105415b80270b42))) (q (q (w 0x1427185490ce6 0x162858409172e 0x5e18583750635 0x960a0825b1705) (w 0xcda013c7e10f39 0x8cc3ce4031877a 0xd9c1b687a08067 0x1ce43cd80090d06)) (q (w 0xd607a84e1075a 0x4c40b780411415 0xd201bc4e101ea 0x1ebc39c80370816) (w 0x116143879c8073 0xc82023c6250eb9 0x1eea024c0f1047a 0x1ed410b83cf0686))))))))) (q (q (q (q (q (q (q (q (w 0x2201cc03901e2 0x85c272804d8f9a 0x1463418320809f 0x1ebc01c804f0f69) (w 0x1ed410b86848073 0xd201cc7af0072 0xc2c18e404f8b9e 0x3b4028405381c2)) (q (w 0x4cc15e871c80a3 0x186099868c80bb 0x5a006c00d0be1 0xdc1f0401781c2) (w 0x166203ac0f509c2 0x64c041407983aa 0xc2402084dd0892 0x340b482390c56))) (q (q (w 0x1e3c07680510da6 0x24098856700f2 0x1d43d48049002e 0x1e3a006c7970f7a) (w 0x1e5c006820d00f2 0x8043de80750f52 0xd0a006c7af0072 0x1063dd801780ea)) (q (w 0x12627386850099 0x363d7800d0081 0xd2020c00b0685 0xdd43dd8343006e) (w 0xde2708342806b 0x1a8c3bd404d875a 0x1340ea879680a3 0x1eec3c7803501e2)))) (q (q (q (w 0x1e8c00683750d06 0x1ef401c87af00ba 0x13609982c0801b 0x5c202ec0f10109) (w 0x2432f8ad907da 0x213426b8623095e 0x1761b883af00ba 0x5c42cd803b0599)) (q (w 0x1d61f583ed0cb2 0x1ae078806b02dd 0x15641f586590599 0x9a43fc809b0cd6) (w 0x1a400f806502c6 0xc1b883af0d8a 0xb7c1e9406581e2 0x2ad43ce872f0b56))) (q (q (w 0xb143dc827d090e 0x1fe432e85d70bce 0xfb41f4877b047a 0x1ac03281730426) (w 0x157c2ad803501e2 0x1843db805d0a4a 0xebc341878f0d8a 0x11c32e403586e2)) (q (w 0xdc41d7817307da 0x3c436280350bda 0x11c0278342808f 0x11e00183750f76) (w 0x270c03a86230cb9 0x1e84023884d0012 0x1a0c2af8555031e 0x17b41b883af06ce))))) (q (q (q (q (w 0x170a023c6c5006a 0x198c330862507da 0xd42f68047024e 0xdc1b883af0d8a) (w 0x3401c83750f76 0x5c3d740358f5e 0x17bc4b14017806a 0xf5400b87bb1006)) (q (w 0x1ebc00680350c9e 0x18bc01e87a8801b 0x11e400d40178f76 0xa0c3ce400d801a) (w 0xd640a80088037 0x1d5201bc0f7063d 0x1e9c00440398266 0x2201ec13b026a))) (q (q (w 0x3c43ac40478fae 0x4940708346809f 0x128c1ea804f0012 0x1ccc3cb404f8f06) (w 0x4bc092804680bb 0x1e0c0e9805c808f 0x146028800880c3 0x542032c125025e)) (q (w 0x1740ee806502c2 0x1e3a02ec783039a 0xfc0b4806581da 0x17416087d904ce) (w 0x7343c1804f00c2 0x1761e3871c809f 0x13c0f281d90f0e 0x99c1e2871c80c3)))) (q (q (q (w 0x1c7a035c3070672 0x124c04780af0e32 0xdf42808511089a 0x1c7441d83bf00fe) (w 0xc1c02183e500d6 0x10e030804f039a 0x95411b80e50011 0x1c7419c87550fc6)) (q (w 0x10e18380610086 0x7cc021805d0f29 0x1e9a021c04f03b2 0x1e5402ecb59060e) (w 0x17402140618f1a 0xe6c286870c80bb 0x794021806100ba 0x1e3c02781f303b2))) (q (q (w 0x1e02021c04f03ca 0x13e42f879503b2 0x1e5a021c0bf0085 0x2d5a02ec78f03a6) (w 0x1eac1a34061839a 0xf5402e812b00c2 0xf54095834680bb 0xf42030c05d01da)) (q (w 0x17402183d501da 0x1e5c0ee805080d7 0x4bc0928165039a 0x5a2028c06100d6) (w 0x3b40e68051008e 0x192028c7b500ba 0x11c02887db03da 0x1d7400440438086)))))) (q (q (q (q (q (w 0x1463c883bc808f 0x1f439681590369 0x146028871c80bb 0x1863b981f30ef1) (w 0x1960f781f50f01 0x1ae0218051009d 0x1c8c00f80a90669 0xc6c18e807d077a)) (q (w 0x1ac5ac80f70e7a 0xc1c027806500c2 0x27b200fc043039a 0xae45ac8091093e) (w 0x13e18383c3066a 0x1c8c5ac80f700b9 0x7643c1404f809e 0x10c0e6804f0f2e))) (q (q (w 0x1df4023401f803e 0x7743bf813b026a 0x65402183070ee6 0xf41f24047803e) (w 0x7e183801f008e 0x1e5a01ec0430f05 0x7c01e81d900a2 0x1e3c0f28782803f)) (q (w 0x7e021801f007b 0xdaa021c5bd0f39 0x139c1af40478622 0xae2ad802a809f) (w 0x289a028c4e30751 0x199c2a9405d83b2 0x196178879c80c3 0x1e72035c22b0f39)))) (q (q (q (w 0xbe43ce407585c6 0x1ee17d879c80f3 0x1e7203ec5b30f39 0xb9c3ce40838b76) (w 0x21e172879c810b 0x1e72038c0710f39 0x1a43ce407380e6 0x18e031879c80d3)) (q (w 0x1e72044c24f0f39 0x94c3ce409784a2 0x26e12c879c8133 0x1e7204ec22f0f39) (w 0x1b43ce409f846a 0x28e13f879c80db 0x1e72052c27d0f39 0x9b413140a98502))) (q (q (w 0x2b613682668157 0x162205ac26d05fd 0x1cc21f40bb8066 0x37c2da40c189ce) (w 0x30e07b82370ff2 0x31626e842709ad 0x25fc2c683ff12d6 0x2912063c58d080a)) (q (w 0x1a9452940cb8a6e 0x33e1cb82dd15fe 0x2ba068c08d0159 0x8201dc0b30076) (w 0x15f42d1846d0dd2 0x8620d898d0b62 0x82057c2cf0151 0x3c43ae40b3902a))))) (q (q (q (q (w 0x35640f865281a7 0x35e022826b0035 0xca206ec0330e49 0x1c6a06fc2d7167a) (w 0x1734323874108b6 0x1ac02240e38c6a 0x1ae04b803f0526 0x39602180330b19)) (q (w 0x342035c06b0145 0x19415a40a38122 0x161a032c09d00fe 0x11203fc5d3013a) (w 0x2dda04ec2a7055a 0x22068c55f078e 0x214035804500d2 0x10c07687890436))) (q (q (w 0xc7a073c03300a6 0x23c22640e98c56 0xee01d80b10102 0x192040c4810a69) (w 0x101444340658ba6 0x1fd420e8a56811f 0x2c618c83210c56 0x1372057c241015d)) (q (w 0x107409e814b01d2 0xccc0c380a481d3 0x6c02580d6814b 0x1b84323844c8097) (w 0x112077c6690b3e 0xd203cc07900e2 0x106c03e80c1080a 0xdda01ac6430136)))) (q (q (q (w 0x12b443e8009013e 0x77c03f844d0526 0x26404d857d00fa 0x269c28e40998c86) (w 0xfbc35f86470aaa 0x26204dc6690e26 0x1f603e857d1466 0x199407182c70899)) (q (w 0x28c46f40998b8a 0x3441ec81c915ca 0x1034258409f827e 0xf1c04f40a389b6) (w 0xcf416280ac813f 0x180a03bc0770cc6 0x175c3a18a731626 0xb541c6838f0cc6))) (q (q (w 0x422060c2dd07be 0x2064bb80810a56 0x346004883514ad 0xf2a071c7f50be1) (w 0x19c04740f3881a 0x18ac0684067847a 0x3d634180e2811f 0x3e61a284f7172d)) (q (w 0x2aa04dc09b01dd 0x16c42be87110bda 0x2ae1ff898d0c86 0x1c72077c2dd00b9) (w 0x179c3a040fb8266 0x289204cc3890132 0x3f634483f90216 0x289207fc5330549))))))) (q (q (q (q (q (q (w 0x2c3d441038a52 0x2692086c6330213 0x82c1c2410f870e 0x1961c180648227) (w 0x20204fc55f013d 0x1dbc35880818e62 0x13e422641178ee2 0x2208cca4309ae)) (q (w 0x13b42264047808e 0x1fac29f844c8237 0x15c0eb411d89c6 0x48610883dc823f) (w 0x1132028c66d00a1 0x1b445e4123891e 0x49e0488292824b 0x264a095c9490d65))) (q (q (w 0x1264091412f83b2 0x11ec2ae81c88247 0x43a099c98d08c6 0x17c01d410f87b6) (w 0xee091896f0012 0x17ea02fc13f0239 0x8208ec22d057e 0x862718463005a)) (q (w 0x139c096804f0235 0xc0423b898c805b 0x139c00181310846 0x1d4149404f8836) (w 0x4341b789b480eb 0x4c610d82928237 0x239209ac7650b0d 0x3843c1413985ba)))) (q (q (q (w 0xa4042806b0012 0x1d943b4874106de 0xcc2e38a5901ca 0x35a014c10d0086) (w 0x147a034c00900d2 0x4342b3800b01ce 0x1292014c0290f06 0x2b5c2208459014e)) (q (w 0x1a4022801b0096 0xd4041807302d6 0x139c086803300a6 0x1e0c3d780290ace) (w 0xb402780088037 0x15f41c3881506f2 0x20d2014c10d0b72 0x213408c84d90f42))) (q (q (w 0x249c59d8627080a 0xb608684e70be6 0x213408985e10ef5 0x3b4086802d047a) (w 0xa43db82470f7a 0xd608685670132 0xd3c22086b91069 0x87c427806f0942)) (q (w 0x139c1ea8567036e 0x1dea025c10d039a 0x12c3cb81ff0c76 0x1edc0248247006a) (w 0x1ef4014823d0732 0x1043dd8099005a 0x1e8c08685b90ace 0xa63c187af0036))))) (q (q (q (q (w 0x3b40fb876b01d5 0xb6086812d09ce 0x2ac20d89f10899 0x1eda015c7b70056) (w 0x193c05980358bc6 0x7b406040498f72 0x28c3c786f50e92 0x1e5c2af812d005a)) (q (w 0xac31a85ab019e 0x5c31f80490f7a 0x1e0c3d1801b0ebe 0x6e01487b90f5e) (w 0x6c3c1800d0f49 0x27409a401b821a 0x43401980450546 0xb600584908053))) (q (q (w 0xafc098401b8036 0x24bc04983510362 0x1940fc89c50246 0xcc28389a70a36) (w 0x22024c10d00e2 0x43434187df0e5a 0x6608680188097 0x434283876b0075)) (q (w 0x661028019128e 0xc24022802900e9 0x1a0c07a831900c6 0xa608680830066) (w 0x1ec02280630095 0xee08680430066 0x189c06580c70f2d 0x2642e38a590f7a)))) (q (q (q (w 0x10423c87bb0f5e 0xcc021803b0f4a 0x4343dc800b0f52 0x2540d2831a8077) (w 0x85430e87668087 0x18344da4045890a 0x2714049847d053a 0x1dec28d89a71232)) (q (w 0x15c42928533008a 0x1ef41cc894b0ad6 0x7cc00587a90132 0x4341c085071366) (w 0x22e407e80de808b 0x1bfc37686b10bca 0x91c0228735061e 0x7cc3d4810f0f6e))) (q (q (w 0x2643de80cb0f2e 0x1ebc3f4810d0016 0x1ea402084790f76 0x1e8c01d87b90016) (w 0x186a01dc10d0036 0x1e9400b810d0d06 0x31a01dc7b90076 0x1162e385f30c4e)) (q (w 0x1ea4019862f0f76 0x16e456187af0016 0x4aa025c10d0f72 0xd0405c817d00aa) (w 0x67c46888af002a 0x14cc244845508a2 0x252c065856b0ae2 0x561cc876703ce)))))) (q (q (q (q (q (w 0x1ac412b895f161d 0x1cd418786ff0dda 0xe640f3804b002a 0x2c3d480cb0f2e) (w 0x1eec04c87ae802b 0x43400587a908f2 0x1ea400a87bd0c5e 0x155a00ac7b90016)) (q (w 0x1e943dc8017021a 0x2d043c787a3002a 0x1ea400d814f0076 0x25ac02440158016) (w 0xdc068403b8a36 0x4343b586290c4e 0x1dec01d8430806f 0x1ebc06580db0f2e))) (q (q (w 0x2c3d483991586 0x1c5c165403b8f4a 0xc3c00989771452 0x574085811500b6) (w 0xcba009c1f300b2 0x1abc35886fd0e6a 0x3fa009c1f30026 0x2d0406d80130902)) (q (w 0xe644a5803b0f1e 0x1ea40a787a503e6 0x19043dd40138016 0x1d942df834f06ea) (w 0x28a41fd80bb0b1a 0x2e0439588070fa6 0xa43c780790ef6 0x20c019800b0f52)))) (q (q (q (w 0xc140544029821a 0x40c16782e10482 0x7cc08883971182 0x16d45a6844c8077) (w 0x43431a85070542 0x157c01b887b00fe 0x11e43dd87af0702 0x434019800b0f52)) (q (w 0xec3cb862f006f 0x20c019800b0f52 0xa400987bd0f4a 0x25c0544049821a) (w 0x1dec0048293010e 0x36c1bc807f024a 0xc7c1cb86290616 0x1eec01b83810f2e))) (q (q (w 0x434019821b0106 0x1ea402480c90c5e 0x4c3de87a50016 0x6c3d180150052) (w 0x18ac0628588806f 0x43404180330c52 0xde44ef862c8093 0x10b4054404b821a)) (q (w 0x22dc2fb82c5057e 0x174420a89c50542 0x31c26b84dd0ba6 0xcc024804b0c4e) (w 0x1eec03e86350106 0x1ea423c87af0abe 0x10f2024c10d0016 0x101423f844309a6))))) (q (q (q (q (w 0x41c4bf812900da 0x2540e5404b8106 0x1d041b781910542 0xc07480d106fe) (w 0x157c0258049000e 0xcc23c87bb0f5e 0x2c3d4814f1682 0xec3cb862f021a)) (q (w 0x7cc3de80371682 0x20c01487a50026 0x1ea400d814f0066 0x542fe87a30016) (w 0x261c2ee4013821a 0x1aac398895f061a 0x1bf401787210fce 0x252c07186f50df2))) (q (q (w 0x7cc16e83990bca 0x6c00a800b0f52 0x1f1a014c10d0f46 0xbe0ed8537022e) (w 0x1e5c00c87150ef5 0xde00587a9005e 0x2cd435a817b14a9 0x14dc08b894b129a)) (q (w 0x4440ed83a70b4a 0x90c11482708077 0x269c232808b0512 0xfe400086c30d3e) (w 0x1b3c35088b90142 0x121c5c087350d62 0x1dec0f8805705be 0x33401d87970032)))) (q (q (q (w 0xa43d2803701b2 0x11e43dd87af0702 0x543d1800b0f52 0x4340ca801b0026) (w 0x25ac06840018082 0x4342c4837907fe 0xc9c34c87b68033 0x1ebc0888397019e)) (q (w 0x16d2014c2dd03e6 0x8e431582a10086 0x157c09e80b101a2 0x38c00180290f2e) (w 0xe0404d87a50fd2 0x159c23c87bb0f5e 0x17f43d1800b0f52 0x1ef400d8013002a))) (q (q (w 0xa2000c10d0002 0x1abc040402983c2 0x18bc000403783b6 0x1eba000c00b0f52) (w 0x11e43dd83750136 0xa431787bd0f4a 0x2c3d48567005e 0x1c0a014c10d0bfa)) (q (w 0xc34514898712ee 0x1f9c40386ab0e62 0x1bd437b86f90dfa 0x79c1cc85e51296) (w 0xafc555402f85ba 0x16fc33180911146 0xd2c2c582a10526 0x101439680230b52)))))))) (q (q (q (q (w 0xc2c18480d10032 0xc843b283190c56 0x1ebc2af87bb0c6a 0x43400587a908f2) (w 0xc6c003808e8047 0x72a003c10d0be2 0x40405e834d024e 0xa844bf8007062e)) (q (w 0x18d40118239047a 0x11e43d7855f0f76 0x1e086800b0f52 0x41c0e586b70341) (w 0xe2c15080910dee 0xd3c1bf874112aa 0xbc3de855f000e 0x1dec0f387a505ba))) (q (q (w 0x1e3c01487970e2a 0x4c0a780011682 0x1eec00d87a3002a 0x2c3d484790f5e) (w 0x10ac26e4007821a 0x7a408389e909ae 0x16c43db85d9048e 0x18a4315830b0032)) (q (w 0xdd40f38319021a 0x1e5c3d783650f7a 0x1ea45a0878f0052 0x66086814f0016) (w 0x24404680470525 0x17644f085250392 0xedc4bf81330f6e 0x1ef400c8239047a)))) (q (q (w 0x1ebc0038365040a 0x79c2fe84790f76 0xa43cb87150ef6 0x1ea40008b410f1e) (w 0x54009814f0016 0x18bc086801b0f46 0x19a000c00b0f52 0x43418f4007821a)) (w 0x27 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491041),(2,139103321989175),(3,86321596080261),(5,213),(6,12953264180),(7,14942434718986330169425),(8,999917328065290387),(9,103366039732372),(11,252),(15,100609676443681),(16,1144046262251430103),(18,7932924208295196221575),(19,103366374359080),(21,9408812373321097986089),(22,87),(24,824256599887700118),(25,11073388584),(26,8486074293185839292457),(27,129661463554725533196738585),(28,9408807852128613900340),(30,85772108046369),(32,125),(34,9335137996365007978655),(38,968374536943902772),(40,1148541614467588256),(41,90170222338100),(46,11806208971389683359769),(47,1013428127350055071),(48,1148557008301187124),(52,574473698178397806022343311400),(59,42374213537564627163338301114913308713),(65,1908776),(68,100617059360808),(76,1148557009375387700),(79,631421964071191466391366787113),(82,57733181580107307199561768),(86,1035923583015108649),(87,8560027915310200061991),(90,8855301943827497320489),(91,631425893449107672498221531288),(95,15503646772),(97,77076658691156886242238516),(105,97866803617844),(106,4685968426419525910560),(110,100615246479400),(119,96718234826095207435722777),(120,84122639835188),(121,1148541614467727431),(123,86321663090740),(124,9408979012007151460502),(125,968378385771470900),(130,139104395993264),(132,84),(134,53),(141,140754468872379),(142,628945781835020355566958993585),(143,84626320145663420233056273),(144,1153045214094958749),(151,11806208967541325553689),(155,999917878961758355),(156,96718677764131256136867865),(175,1819489987679600669),(187,1062973770631782452),(284,11611185204),(286,11074052148),(302,11843102459536431374361),(325,37478951172067865758367772),(344,1139508573870653492),(350,106115691372596),(352,100617059221556),(362,11806208965891655467037),(379,69825498456095),(386,9194242064),(387,12282388532),(424,7637744768021773295752),(442,139101174472756),(445,1148557008301646014),(456,1783461190794838047),(478,105015642783903),(504,9408807852129016660127),(507,871543943390241411172929896479),(516,16980295892),(536,2064469),(572,712789),(584,1736791),(600,15237479035874883067945),(611,37783101313542316703850521),(637,1148538315932745878),(673,1445715960505622566),(705,38387564200831633624137759),(714,89464680084040121072164881),(754,11806488200064608370720),(798,633902378470167539337678536756),(802,96718751551107551914565649),(856,3547417),(864,3252517),(876,138552828133500),(886,3547447),(895,3547457),(901,4422080338314117699579800034803847),(910,104465886789684),(911,103366375276596),(925,1153060604707446836),(928,139100905914420),(933,279807093712985176152765308945),(935,846777345394130996),(937,633902378470167533839113682996),(949,968361341596360756),(1000,19647332212716788175257620),(1050,118210855846020),(1053,140200551833772),(1054,123709487784071),(1056,139104396099809),(1058,1445725306958438462),(1062,118207768879236),(1114,2433305),(1121,11437274089914821238809),(1126,9408965508355497320607),(1140,1153061709319749822),(1146,118209782145156),(1185,131404123218092),(1194,11806425149670160670752),(1224,7932955736241568268447),(1227,76471568700152851159310493),(1264,572017632325910560),(1267,4685968444011913281567),(1276,1153060609606516909),(1280,34156213156237183216386080),(1304,1148541614534697119),(1319,14093884491596093202487),(1328,123709487833223),(1362,131957436235919),(1398,999917878961954963),(1440,85772108210197),(1483,16980385998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0xc1a00ac10d01e1 0x4341144019821a 0x8e08682388037 0xdd2014c10d0479) (w 0x43438f402f821a 0x10e086871c8077 0x1d02023c10d0e75 0x4343a74049821a)) (q (w 0x13e08682c08097 0xa2a02bc10d0ed5 0x43431e4059821a 0x18e086875280b7) (w 0xaf2030c10d00c1 0x4340bb4065821a 0x1ae08682b080cf 0x3da036c10d017d))) (q (q (w 0x434019406f821a 0x36086800c8067 0xe200fc10d003d 0x4340264039821a) (w 0x14e0868052809b 0x372013c10d004d 0x4340614071821a 0x1d608680d280e7)) (q (w 0x3ea03cc10d0131 0x20f4034407b821a 0x14e01980530106 0x250a034c0010f69) (w 0x46c4208105008e 0x1a402087bb0cde 0x1f620486d8808f 0x206020807f8016)))) (q (q (q (w 0x2163d280050861 0x1e0a023c0470f71 0x11c2fe802100a6 0x2e5a029c0690c9e) (w 0x1dec167820706a2 0xf432285e5060a 0x53c00287a50a26 0x1452787a4807b)) (q (w 0xc1405740878f76 0x1bb4322805d1186 0x1e9404387710dfe 0xf202ec7bb000a) (w 0xe6402e8797108a 0x18bc3dd80050f4a 0x2c04187a90f6e 0x14c0348033008e))) (q (q (w 0x1a43278020807b 0xf601e80470bfa 0xd601e8035008d 0xd43dd80050f49) (w 0x1a4327802100d2 0x1602080470bfa 0x202010c62f00f9 0x544264005800a)) (q (w 0x152c33380f900c6 0xcc3c1843109ca 0x43da800b0f52 0x5600287bd0f5e) (w 0x43da8513002d 0x1e5c08887d0802f 0x199c4748061071a 0x2d043c787bd0862))))) (q (q (q (q (w 0x53c00580050f52 0x152c00a8017010a 0x43da87af0f7a 0x11e400580050f52) (w 0x213200ac00b0f52 0x18407c805b00ea 0x10c42a584e50cce 0x43da800b0f52)) (q (w 0x1ebc00287bd07aa 0x11e43c1800d0f4a 0x3ba006c00b0f52 0x22d408f401784ba) (w 0x8645a0877b0b2a 0x53c33680510242 0xd400b87a4806b 0x113200bc7bd0222))) (q (q (w 0x2428080730a22 0x29842a584e3026e 0x189c07984b0806b 0x4e42df86f50b16) (w 0x101401a878f098e 0x4dc3d280090052 0x5c3cb8a3114c2 0x91c2d580b70f76)) (q (w 0x152c271802b0b1e 0x340a787a90f7a 0x17f400287b5002a 0x840058001008e) (w 0x63d1800b0f52 0x292002c2dd0b05 0x13c19a88f5003a 0x643dd80490112)))) (q (q (q (w 0x403880270066 0x18bc03f81090c5e 0x8c01d400d8212 0xbdc3cb40158092) (w 0x12401d8023077a 0x1ed4000807b009a 0x762dc8044802f 0x2401289970525)) (q (w 0xc2004c01900ae 0x1e5c09f801d0046 0x1ed4000801905ee 0x1ef200ec7b90f76) (w 0x863dc87bb00f2 0x16e408e401d803a 0x40368841020a 0x189c03388348047))) (q (q (w 0x135c26d8aed0ba2 0x409f84e300be 0x8c3dd40258a9a 0x8400e864f0f72) (w 0xb7400f80d4803b 0x403687b70bb2 0x1c3bd4021801a 0xa6c004874b00de)) (q (w 0x1eec02c8295053e 0x403687b70b56 0x2782003c195001a 0x1e3c0af8a01001e) (w 0x1e5c2d5801f000e 0x1ed400b878313ce 0x1edc2ec800d05ba 0xe741c6800100da)))))) (q (q (q (q (w 0x743dd80210726 0x342d58542800f 0xd3c00340098bb2 0x2644120800912aa) (w 0x7c00c8021071a 0xb743da89e70f2e 0x1b43db85d9001a 0x1e5a003c01d0002)) (q (w 0x1eec0038005004a 0x400f806d0f6e 0xe2002c00d003a 0x1e000804d002a) (w 0x1ac416a873507ed 0x32403781570f1e 0x41c47a80290026 0xf7c19f812f0032))) (q (q (w 0x1bf44aa834f05ba 0x400f8109006e 0x1ef40038783003a 0x2600687bb000a) (w 0xa6c00d86c10721 0x90413b827300aa 0x25541c68009067a 0xdc37e86cd07be)) (q (w 0xb74084801f0032 0x403687b70b56 0x1c3c1801d001a 0x263dd80050f7a) (w 0x88403580b50e15 0x111c23681a70202 0x2b42fb8003007e 0xb1427d80110396)))) (q (q (w 0x27c4668077154a 0x4fc1e383f10abe 0x2c3da80090f2e 0xf54006806d0032) (w 0x18d400e85fd0002 0x1eec00287bd000e 0x20ec02489f88007 0xc333837b078a)) (q (w 0x143dd87bd0c6a 0x1ebc084862f0002 0xbc2184003805a 0x19402181410096) (w 0xc00087a50f5e 0x584910212 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h64 h81 h92 h100 h110 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2612788 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z809,(R u114 (R u100 Z1752 100) 114),Z2878⟩,⟨Z288,Z1038,Z2019,Z3318⟩,⟨Z507,Z1231,(R u110 Z2359 110),Z3620⟩,⟨Z647,Z1545,(R u114 Z2579 114),Z3931⟩⟩,⟨⟨(R u65 Z65 65),Z829,Z1808,(R u121 Z2939 121)⟩,⟨Z378,(R u85 Z1103 85),(R u100 Z2056 100),Z3399⟩,⟨Z533,(R (R Z1340 u92 92) u122 122),(R u110 Z2379 110),Z3721⟩,⟨(R Z694 u46 46),Z1566,(R Z2642 u123 123),Z4049⟩⟩,⟨⟨(R u65 Z118 65),Z936,(R u100 Z1869 100),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨(R u65 Z443 65),(R u85 Z1166 85),(R u110 Z2161 110),Z3491⟩,⟨Z558,(R u21 Z1455 21),Z2401,Z3793⟩,⟨Z771,Z1595,Z2767,Z771⟩⟩,⟨⟨(R u100 Z176 100),Z982,(R u110 (R u101 Z1940 101) 110),(R Z3262 u123 123)⟩,⟨Z488,Z1202,Z2253,Z3570⟩,⟨Z595,Z1516,Z2428,Z3878⟩,⟨Z787,(R (R Z1632 u28 28) u64 64),Z2838,Z787⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z813,(R u114 Z1757 114),Z2888⟩,⟨Z300,(R u21 Z1044 21),(R Z2034 u36 36),Z3325⟩,⟨Z513,(R u121 Z1268 121),(R u110 Z2366 110),Z3651⟩,⟨Z657,Z1550,(R (R u114 Z2591 114) u122 122),Z3946⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z908 u17 17) u50 50),(R u100 Z1850 100),(R u121 Z2943 121)⟩,⟨Z400,(R u85 Z1107 85),(R u121 Z2096 121),Z3433⟩,⟨Z543,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2385,Z3758⟩,⟨(R u110 Z704 110),Z1579,Z2647,(R (R Z4121 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z954,(R u101 Z1891 101),(R u110 Z3200 110)⟩,⟨Z459,(R u85 Z1170 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3510⟩,⟨Z562,(R u85 Z1487 85),Z2413,Z3826⟩,⟨Z775,Z1599,(R u114 Z2791 114),Z775⟩⟩,⟨⟨Z181,(R Z986 u81 81),(R u101 Z1985 101),Z3294⟩,⟨Z495,Z1216,(R u100 Z2260 100),Z3577⟩,⟨(R Z612 u92 92),Z1529,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3882⟩,⟨Z791,Z1646,Z2842,Z791⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z819,Z1785,Z2900⟩,⟨Z334,(R u85 Z1066 85),Z2045,Z3335⟩,⟨Z518,(R u121 Z1280 121),(R u110 Z2370 110),Z3670⟩,⟨(R Z669 u69 69),Z1556,Z2600,Z3970⟩⟩,⟨⟨(R u1 Z90 1),Z923,(R u100 Z1860 100),(R u58 (R u57 Z2953 57) 58)⟩,⟨Z404,(R u85 Z1111 85),(R Z2112 u97 97),Z3439⟩,⟨Z547,Z1379,Z2389,Z3762⟩,⟨(R u110 Z715 110),Z1584,(R u114 (R u100 Z2676 100) 114),Z4131⟩⟩,⟨⟨Z149,Z968,(R u37 Z1906 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z470,Z1187,(R (R Z2196 u41 41) u59 59),Z3517⟩,⟨Z566,Z1501,Z2417,Z3832⟩,⟨Z779,Z1603,(R u114 Z2796 114),Z779⟩⟩,⟨⟨(R u100 Z186 100),(R Z1010 u28 28),(R u101 Z1995 101),Z3305⟩,⟨Z499,Z1220,(R u110 (R u101 Z2304 101) 110),Z3612⟩,⟨(R Z616 u92 92),Z1537,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3886⟩,⟨Z795,(R Z1654 u92 92),Z2852,Z795⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z823,(R u100 Z1798 100),Z2908⟩,⟨Z346,(R u21 Z1080 21),(R u100 Z2050 100),Z3351⟩,⟨Z522,(R (R Z1336 u92 92) u122 122),(R u110 Z2374 110),Z3710⟩,⟨Z683,Z1560,(R (R Z2618 u49 49) u59 59),Z3979⟩⟩,⟨⟨(R u1 Z104 1),(R u114 Z927 114),(R u100 Z1865 100),(R u121 Z3138 121)⟩,⟨(R u1 Z417 1),(R u85 Z1156 85),(R u110 Z2150 110),Z3454⟩,⟨Z554,(R (R Z1391 u92 92) u123 123),Z2394,Z3786⟩,⟨Z747,Z1588,(R u114 (R u100 Z2685 100) 114),(R (R Z4162 u60 60) u124 124)⟩⟩,⟨⟨(R Z163 u36 36),Z972,(R u101 Z1932 101),Z3245⟩,⟨Z474,Z1197,(R Z2220 u123 123),Z3524⟩,⟨(R (R Z589 u28 28) u44 44),Z1511,Z2424,Z3868⟩,⟨Z783,(R (R Z1628 u28 28) u64 64),Z2811,Z783⟩⟩,⟨⟨Z262,(R Z1015 u28 28),(R u101 Z1999 101),(R Z3313 u124 124)⟩,⟨Z503,Z1225,(R u101 Z2317 101),Z3616⟩,⟨Z622,Z1541,(R u110 Z2477 110),Z3909⟩,⟨Z805,(R Z1658 u92 92),(R Z2856 u117 117),Z805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z810,(R u100 Z1753 100),(R Z2881 u64 64)⟩,⟨(R Z296 u69 69),(R Z1039 u92 92),Z2025,Z3319⟩,⟨Z508,Z1233,(R u110 Z2361 110),Z3632⟩,⟨Z648,Z1546,(R u114 Z2580 114),(R (R Z3937 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z66 65),Z883,Z1811,(R u121 Z2940 121)⟩,⟨Z379,(R u85 Z1104 85),Z2057,Z3412⟩,⟨Z539,Z1341,(R u110 Z2381 110),Z3722⟩,⟨(R Z697 u46 46),Z1569,(R Z2644 u123 123),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z126 65),Z941,(R u100 Z1870 100),(R u110 Z3187 110)⟩,⟨(R u65 Z447 65),(R u85 Z1167 85),(R Z2167 u122 122),Z3495⟩,⟨Z559,(R u85 Z1475 85),Z2409,Z3810⟩,⟨Z772,Z1596,Z2768,Z772⟩⟩,⟨⟨(R u100 Z177 100),(R Z983 u81 81),(R u101 Z1941 101),(R Z3263 u123 123)⟩,⟨Z489,Z1213,(R u100 Z2254 100),Z3572⟩,⟨Z596,Z1517,Z2429,Z3879⟩,⟨Z788,Z1635,Z2839,Z788⟩⟩⟩,⟨⟨⟨Z35,Z814,(R u114 Z1758 114),Z2893⟩,⟨(R Z326 u5 5),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2042 100),Z3327⟩,⟨Z515,(R u121 Z1271 121),(R u110 Z2367 110),Z3661⟩,⟨Z660,Z1552,(R (R u114 Z2592 114) u122 122),Z3950⟩⟩,⟨⟨(R u65 Z71 65),Z920,(R u100 Z1852 100),(R u121 Z2944 121)⟩,⟨Z401,(R u85 Z1108 85),(R u121 Z2100 121),Z3434⟩,⟨Z544,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2386,Z3759⟩,⟨(R u110 Z706 110),Z1580,Z2654,Z4122⟩⟩,⟨⟨(R u65 Z130 65),Z956,(R u101 Z1895 101),(R u110 Z3204 110)⟩,⟨Z460,(R u85 Z1171 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3512⟩,⟨Z563,(R u85 Z1488 85),Z2414,Z3828⟩,⟨Z776,Z1600,(R u114 Z2792 114),Z776⟩⟩,⟨⟨(R u100 Z182 100),(R Z988 u81 81),(R u101 Z1986 101),Z3299⟩,⟨Z496,Z1217,(R u100 Z2264 100),Z3578⟩,⟨Z613,Z1530,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3883⟩,⟨Z792,Z1647,Z2849,Z792⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z820,(R (R Z1788 u33 33) u36 36),Z2901⟩,⟨Z335,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2046,Z3337⟩,⟨Z519,Z1288,(R u110 Z2371 110),Z3689⟩,⟨(R Z670 u69 69),Z1557,Z2601,Z3971⟩⟩,⟨⟨(R u1 Z92 1),(R u114 Z924 114),(R u100 Z1862 100),(R u58 (R u57 Z2956 57) 58)⟩,⟨Z405,(R u85 Z1112 85),Z2117,Z3445⟩,⟨Z548,Z1384,Z2390,Z3763⟩,⟨(R u110 Z717 110),Z1585,(R u114 Z2677 114),Z4132⟩⟩,⟨⟨Z152,Z969,(R u37 Z1908 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z471,Z1189,Z2205,Z3519⟩,⟨Z567,Z1503,Z2418,Z3854⟩,⟨Z780,Z1604,(R u114 Z2797 114),Z780⟩⟩,⟨⟨(R u100 Z187 100),(R Z1011 u28 28),(R u101 Z1996 101),Z3306⟩,⟨Z500,Z1222,(R u110 (R u101 Z2310 101) 110),Z3613⟩,⟨(R Z617 u92 92),Z1538,(R u110 Z2464 110),Z3895⟩,⟨Z796,(R Z1655 u92 92),(R Z2853 u117 117),Z796⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z824,(R u100 Z1799 100),Z2909⟩,⟨(R Z348 u69 69),(R u21 Z1081 21),Z2052,Z3359⟩,⟨Z528,(R (R Z1337 u92 92) u122 122),(R u110 Z2375 110),Z3715⟩,⟨Z688,Z1561,(R Z2619 u59 59),Z3980⟩⟩,⟨⟨(R u65 Z115 65),(R u114 Z928 114),(R u100 Z1866 100),(R u121 Z3143 121)⟩,⟨(R u65 Z434 65),(R u85 Z1157 85),(R u110 Z2154 110),Z3456⟩,⟨Z555,(R (R Z1392 u92 92) u123 123),Z2395,Z3787⟩,⟨Z751,Z1589,(R u114 (R u100 Z2689 100) 114),(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨(R Z164 u36 36),Z979,(R u110 (R u101 Z1933 101) 110),(R Z3258 u123 123)⟩,⟨Z475,Z1199,(R Z2221 u123 123),Z3525⟩,⟨(R (R Z590 u28 28) u44 44),Z1512,Z2425,Z3873⟩,⟨Z784,(R (R Z1629 u28 28) u64 64),Z2813,Z784⟩⟩,⟨⟨(R Z270 u5 5),Z1027,(R u101 Z2000 101),(R Z3315 u124 124)⟩,⟨Z504,Z1226,(R u101 Z2320 101),Z3617⟩,⟨(R Z643 u5 5),Z1542,Z2486,(R (R Z3915 u60 60) u124 124)⟩,⟨Z806,Z1712,(R Z2858 u117 117),Z806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z811,(R u114 (R u100 Z1754 100) 114),(R Z2884 u64 64)⟩,⟨(R Z297 u69 69),(R Z1040 u92 92),Z2026,Z3321⟩,⟨Z511,Z1234,(R u110 Z2362 110),Z3642⟩,⟨Z650,Z1547,(R (R u114 Z2588 114) u122 122),Z3939⟩⟩,⟨⟨(R u65 Z67 65),Z894,(R Z1817 u97 97),(R u121 Z2941 121)⟩,⟨Z391,(R u85 Z1105 85),Z2061,Z3424⟩,⟨Z541,Z1358,Z2382,Z3724⟩,⟨Z698,Z1571,(R Z2645 u123 123),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z127 65),Z944,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u110 Z3192 110)⟩,⟨(R u65 Z450 65),(R u85 Z1168 85),Z2170,Z3501⟩,⟨Z560,(R u85 Z1481 85),Z2411,Z3816⟩,⟨Z773,Z1597,(R (R Z2778 u50 50) u53 53),Z773⟩⟩,⟨⟨Z178,(R Z984 u81 81),Z1958,Z3292⟩,⟨Z491,Z1214,Z2256,Z3574⟩,⟨Z600,Z1525,Z2432,Z3880⟩,⟨Z789,Z1641,Z2840,Z789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z815,Z1765,Z2894⟩,⟨Z331,(R u85 Z1060 85),(R u100 Z2043 100),Z3328⟩,⟨Z516,(R u121 Z1274 121),(R u110 Z2368 110),Z3665⟩,⟨(R Z666 u69 69),Z1553,(R (R u114 Z2593 114) u122 122),Z3952⟩⟩,⟨⟨Z87,Z921,(R u100 Z1853 100),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z402,(R u85 Z1109 85),(R u121 Z2102 121),Z3436⟩,⟨Z545,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2387,Z3760⟩,⟨(R u110 Z707 110),Z1582,(R (R (R Z2668 u36 36) u50 50) u60 60),Z4123⟩⟩,⟨⟨Z139,(R Z959 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3206 u122 122)⟩,⟨Z463,Z1180,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3514⟩,⟨Z564,Z1496,Z2415,Z3829⟩,⟨Z777,Z1601,Z2793,Z777⟩⟩,⟨⟨(R u100 Z183 100),Z989,(R u101 Z1987 101),Z3300⟩,⟨Z497,Z1218,(R u100 Z2267 100),Z3579⟩,⟨(R Z614 u92 92),Z1532,(R (R Z2459 u46 46) u64 64),Z3884⟩,⟨Z793,Z1648,Z2850,Z793⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z821,(R u100 Z1796 100),Z2906⟩,⟨Z343,Z1076,(R u100 Z2048 100),Z3339⟩,⟨Z520,(R (R Z1309 u25 25) u28 28),(R u110 Z2372 110),Z3707⟩,⟨Z671,Z1558,(R (R Z2615 u49 49) u59 59),Z3972⟩⟩,⟨⟨(R u1 Z102 1),(R u114 Z925 114),(R u100 Z1863 100),(R u121 Z3132 121)⟩,⟨Z406,Z1128,(R (R (R Z2139 u41 41) u44 44) u46 46),Z3449⟩,⟨Z550,(R (R Z1389 u92 92) u123 123),Z2391,Z3764⟩,⟨Z718,Z1586,(R u100 Z2679 100),(R (R Z4138 u60 60) u124 124)⟩⟩,⟨⟨Z155,Z970,(R u37 Z1909 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z472,Z1191,(R Z2217 u123 123),Z3521⟩,⟨(R Z586 u28 28),Z1504,Z2420,Z3861⟩,⟨Z781,Z1606,(R Z2803 u117 117),Z781⟩⟩,⟨⟨Z188,(R Z1013 u28 28),(R u101 Z1997 101),(R Z3311 u124 124)⟩,⟨Z501,Z1223,(R u110 (R u101 Z2311 101) 110),Z3614⟩,⟨Z618,Z1539,(R u110 Z2465 110),Z3896⟩,⟨Z797,Z1656,(R Z2854 u117 117),Z797⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z825,(R u100 Z1800 100),Z2910⟩,⟨(R Z349 u69 69),(R u21 Z1083 21),(R u100 Z2054 100),Z3380⟩,⟨Z531,(R (R Z1338 u92 92) u122 122),(R u110 Z2377 110),Z3716⟩,⟨Z692,Z1562,(R (R Z2620 u49 49) u59 59),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z116 65),(R u114 Z929 114),(R u100 Z1867 100),(R u121 Z3144 121)⟩,⟨(R u65 Z437 65),(R u85 Z1158 85),(R u110 Z2156 110),Z3458⟩,⟨Z556,(R Z1393 u123 123),Z2399,Z3789⟩,⟨Z756,Z1591,(R u100 Z2692 100),(R (R Z4166 u60 60) u124 124)⟩⟩,⟨⟨Z172,Z980,(R u101 Z1934 101),(R Z3259 u123 123)⟩,⟨Z477,Z1200,(R Z2222 u123 123),Z3564⟩,⟨(R (R Z591 u28 28) u44 44),Z1514,Z2426,Z3874⟩,⟨Z785,(R Z1630 u64 64),Z2814,Z785⟩⟩,⟨⟨Z284,(R Z1036 u92 92),Z2009,(R Z3316 u124 124)⟩,⟨Z505,Z1228,(R u110 Z2356 110),Z3618⟩,⟨(R Z644 u5 5),Z1543,(R u121 (R u114 Z2516 114) 121),Z3918⟩,⟨Z807,(R (R (R Z1735 u33 33) u36 36) u50 50),Z2859,Z807⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z812,(R u114 Z1755 114),(R Z2885 u64 64)⟩,⟨(R Z298 u69 69),(R Z1041 u92 92),Z2031,Z3322⟩,⟨Z512,(R u121 Z1265 121),(R u110 Z2365 110),Z3644⟩,⟨Z656,Z1549,(R (R u114 Z2589 114) u122 122),Z3940⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z906 u17 17) u50 50),(R u100 Z1846 100),(R u121 Z2942 121)⟩,⟨Z399,(R u85 Z1106 85),(R u121 Z2093 121),Z3432⟩,⟨Z542,(R (R Z1362 u25 25) u28 28),Z2383,Z3756⟩,⟨(R u110 Z701 110),Z1572,(R Z2646 u123 123),Z4078⟩⟩,⟨⟨(R u65 Z128 65),Z945,(R u101 Z1889 101),(R u110 Z3198 110)⟩,⟨Z455,(R u85 Z1169 85),Z2188,Z3508⟩,⟨Z561,(R u85 Z1482 85),Z2412,Z3823⟩,⟨Z774,Z1598,(R u114 Z2790 114),Z774⟩⟩,⟨⟨(R u100 Z180 100),(R Z985 u81 81),(R u37 Z1960 37),Z3293⟩,⟨Z492,Z1215,(R u100 Z2258 100),Z3575⟩,⟨Z602,Z1527,Z2435,Z3881⟩,⟨Z790,Z1642,Z2841,Z790⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z817,Z1782,Z2899⟩,⟨Z333,(R u85 Z1062 85),(R u100 Z2044 100),Z3333⟩,⟨Z517,(R u121 Z1277 121),(R u110 Z2369 110),Z3668⟩,⟨(R Z668 u69 69),Z1554,Z2594,(R (R Z3958 u60 60) u124 124)⟩⟩,⟨⟨Z88,(R u114 Z922 114),(R u100 Z1854 100),(R u58 (R u57 Z2952 57) 58)⟩,⟨Z403,(R u85 Z1110 85),(R u121 Z2106 121),Z3437⟩,⟨Z546,(R (R Z1366 u28 28) u59 59),Z2388,Z3761⟩,⟨(R u110 Z710 110),Z1583,(R u114 Z2674 114),(R (R Z4130 u60 60) u124 124)⟩⟩,⟨⟨Z141,Z967,Z1905,Z3211⟩,⟨Z466,Z1182,(R (R Z2195 u44 44) u59 59),Z3515⟩,⟨Z565,Z1500,Z2416,Z3830⟩,⟨Z778,Z1602,Z2794,Z778⟩⟩,⟨⟨(R u100 Z185 100),Z1008,(R u101 Z1988 101),Z3304⟩,⟨Z498,Z1219,(R Z2272 u124 124),Z3602⟩,⟨(R Z615 u92 92),Z1533,(R (R Z2460 u44 44) u64 64),Z3885⟩,⟨Z794,(R Z1653 u92 92),Z2851,Z794⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z822,(R u100 Z1797 100),Z2907⟩,⟨Z344,(R u21 Z1077 21),(R u100 Z2049 100),Z3341⟩,⟨Z521,Z1322,(R u110 Z2373 110),Z3708⟩,⟨Z677,Z1559,(R (R Z2616 u49 49) u59 59),(R (R Z3978 u60 60) u124 124)⟩⟩,⟨⟨(R u1 Z103 1),Z926,(R u100 Z1864 100),(R u121 Z3137 121)⟩,⟨(R u1 Z408 1),Z1129,(R u110 Z2144 110),Z3452⟩,⟨Z551,(R (R Z1390 u92 92) u123 123),Z2392,Z3784⟩,⟨Z724,Z1587,(R u100 Z2683 100),(R (R Z4151 u60 60) u124 124)⟩⟩,⟨⟨Z158,Z971,(R u37 Z1911 37),(R (R Z3236 u59 59) u64 64)⟩,⟨Z473,Z1193,(R Z2219 u123 123),Z3522⟩,⟨(R (R Z588 u28 28) u44 44),Z1506,Z2421,Z3866⟩,⟨Z782,(R Z1627 u28 28),Z2806,Z782⟩⟩,⟨⟨Z261,(R Z1014 u28 28),(R u101 Z1998 101),(R Z3312 u124 124)⟩,⟨Z502,Z1224,(R u101 Z2313 101),Z3615⟩,⟨Z621,Z1540,(R u110 Z2474 110),Z3897⟩,⟨Z804,(R Z1657 u92 92),(R Z2855 u117 117),Z804⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z827,(R u100 Z1801 100),Z2911⟩,⟨Z353,(R u21 Z1085 21),(R u100 Z2055 100),Z3384⟩,⟨Z532,(R Z1339 u122 122),(R u110 Z2378 110),Z3719⟩,⟨(R Z693 u46 46),Z1563,(R Z2641 u123 123),(R (R Z4047 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z117 65),(R Z930 u81 81),(R u100 Z1868 100),Z3158⟩,⟨(R u65 Z441 65),(R u85 Z1159 85),Z2158,Z3465⟩,⟨Z557,(R u21 Z1449 21),Z2400,Z3792⟩,⟨Z761,Z1592,Z2753,Z761⟩⟩,⟨⟨(R u100 Z174 100),Z981,(R u110 (R u101 Z1939 101) 110),(R Z3260 u123 123)⟩,⟨Z480,Z1201,(R u100 Z2251 100),Z3569⟩,⟨Z592,Z1515,Z2427,Z3875⟩,⟨Z786,(R (R Z1631 u28 28) u64 64),Z2837,Z786⟩⟩,⟨⟨Z287,(R Z1037 u92 92),Z2011,Z3317⟩,⟨Z506,Z1230,(R u110 Z2358 110),Z3619⟩,⟨Z645,Z1544,(R u114 Z2574 114),Z3919⟩,⟨Z808,(R u114 (R u100 Z1750 100) 114),Z2875,Z808⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2720985 : Store4 := (node (node (node (node (node (lf 155653) (lf 16845856923) (lf 7047258185) (lf 138548666662936)) (node (lf 10403111059) (lf 12101532530700077006856) (lf 17114783975) (lf 10403111059)) (node (lf 85837127663781805736230924) (lf 990909030104334484) (lf 3416479) (lf 85837127663781805736230924)) (node (lf 11879686309) (lf 53332690001951) (lf 3440987) (lf 11879686309))) (node (node (lf 13221568645) (lf 8523341883) (lf 8389500973) (lf 1736788)) (node (lf 99516071190675) (lf 13758931085) (lf 17114816699) (lf 99516071190675)) (node (lf 53328528793625) (lf 14430052505) (lf 3178789) (lf 53328528793625)) (node (lf 11879702671) (lf 9371954918371161194702) (lf 3391845) (lf 11879702671))) (node (node (lf 1122313) (lf 55531042021381) (lf 69826438291503) (lf 136353669906516)) (node (lf 5838675991) (lf 13893165199) (lf 2089087) (lf 5838675991)) (node (lf 12148121765) (lf 14967070875) (lf 3178813) (lf 12148121765)) (node (lf 417811) (lf 13134568226422340206660) (lf 3391859) (lf 417811))) (node (node (lf 13490135177) (lf 12027736546106405347334) (lf 679987) (lf 13490135177)) (node (lf 10268876937) (lf 5839167571) (lf 141304359002361) (lf 10268876937)) (node (lf 96768164659336) (lf 51132995575837) (lf 3293515) (lf 96768164659336)) (node (lf 516119) (lf 128108608413863) (lf 3473789) (lf 516119)))) (node (node (node (lf 9798992004) (lf 68723570810909) (lf 15638257893) (lf 116558702215196)) (node (lf 1220629) (lf 1695949) (lf 25233924200) (lf 1220629)) (node (lf 8117288054694580748428) (lf 1540282755446358086) (lf 3547567) (lf 8117288054694580748428)) (node (lf 15906218149) (lf 69825364418639) (lf 3318163) (lf 15906218149))) (node (node (lf 13221798021) (lf 140200551768223) (lf 139104127590605) (lf 1884262)) (node (lf 99516339658901) (lf 5436465223) (lf 1711436586065690684) (lf 99516339658901)) (node (lf 53328528744465) (lf 16711852233) (lf 3162411) (lf 53328528744465)) (node (lf 16040452263) (lf 53332689952801) (lf 3359079) (lf 16040452263))) (node (node (lf 40133852274697) (lf 125908377247941) (lf 140203773255855) (lf 126458870415456)) (node (lf 87421443301523) (lf 53331750412361) (lf 1720444884026638398) (lf 87421443301523)) (node (lf 15369281669) (lf 53332555817045) (lf 3211591) (lf 15369281669)) (node (lf 102266662445202) (lf 130307497435301) (lf 3375481) (lf 102266662445202))) (node (node (lf 112710479126669) (lf 127008023109831) (lf 2023635) (lf 112710479126669)) (node (lf 87421711769747) (lf 5839151123) (lf 141304291885304) (lf 87421711769747)) (node (lf 127555161325704) (lf 139103053766813) (lf 3391829) (lf 127555161325704)) (node (lf 1396149972701069334) (lf 9076870068535266394310) (lf 3383707) (lf 1396149972701069334)))) (node (node (node (lf 4630585349) (lf 139100906021045) (lf 16712016101) (lf 139648446742556)) (node (lf 46731190542357) (lf 6241787981) (lf 8523849851) (lf 46731190542357)) (node (lf 1302559) (lf 14430134471) (lf 3178773) (lf 1302559)) (node (lf 1433647) (lf 140202833862875) (lf 3473761) (lf 1433647))) (node (node (lf 4764917767) (lf 139650795946142) (lf 138554371571884) (lf 116561655005256)) (node (lf 99516339626117) (lf 5302181903) (lf 141304224768189) (lf 99516339626117)) (node (lf 88521357598865) (lf 15101141145) (lf 3326251) (lf 88521357598865)) (node (lf 1450033) (lf 1585320401457250336) (lf 3506535) (lf 1450033))) (node (node (lf 10268778631) (lf 1630279) (lf 1657385143260479568) (lf 138553766936676)) (node (lf 118208171532435) (lf 6510223437) (lf 141304358887647) (lf 118208171532435)) (node (lf 1368103) (lf 51133398294557) (lf 3408201) (lf 1368103)) (node (lf 4094074901) (lf 1062975421309026468) (lf 3473785) (lf 4094074901))) (node (node (lf 96217938911367) (lf 1035941177416278150) (lf 2056371) (lf 96217938911367)) (node (lf 837756402579759250) (lf 1744981) (lf 3162371) (lf 837756402579759250)) (node (lf 12483674284) (lf 9298167940976811344076) (lf 3539285) (lf 12483674284)) (node (lf 4228358203) (lf 9076870068535266164902) (lf 85771570872336) (lf 4228358203)))) (node (node (node (lf 4630683653) (lf 139100905971869) (lf 8389501029) (lf 138549069316126)) (node (lf 46732801187861) (lf 14027432133) (lf 8523833403) (lf 46732801187861)) (node (lf 8191210140627843104910) (lf 15101255881) (lf 3277083) (lf 8191210140627843104910)) (node (lf 7449468967) (lf 140202699612375) (lf 3228003) (lf 7449468967))) (node (node (lf 13355835527) (lf 55531042054213) (lf 7449927727) (lf 136352864600136)) (node (lf 1237015) (lf 14966989007) (lf 1153060609606910172) (lf 1237015)) (node (lf 1351717) (lf 1008923978503880856) (lf 3506485) (lf 1351717)) (node (lf 97318457409680) (lf 6913040483) (lf 3408241) (lf 97318457409680))) (node (node (lf 10268778629) (lf 47833655336967) (lf 1007715) (lf 139654889193596)) (node (lf 2214797333) (lf 114912858284177) (lf 9445881521099733975230) (lf 2214797333)) (node (lf 15503581351) (lf 68725987057741) (lf 3162443) (lf 15503581351)) (node (lf 103366241173652) (lf 13208364209916567371846) (lf 3375485) (lf 103366241173652))) (node (node (lf 7674566190327676371080) (lf 12101532530700077023300) (lf 1126035161941164210) (lf 7674566190327676371080)) (node (lf 18143888236565) (lf 1531270608053633044) (lf 3252619) (lf 18143888236565)) (node (lf 4094009381) (lf 53332690034775) (lf 3473751) (lf 4094009381)) (node (lf 12685107355) (lf 57731273498697) (lf 116558433779736) (lf 12685107355))))) (node (node (node (node (lf 141838207991812) (lf 9224227824150620029082) (lf 66527500738633) (lf 86871887822876)) (node (lf 12013756563) (lf 13490495625) (lf 17114783959) (lf 12013756563)) (node (lf 121506572230805) (lf 1761367) (lf 3449251) (lf 121506572230805)) (node (lf 12685025453) (lf 69825498701903) (lf 3490139) (lf 12685025453))) (node (node (lf 11074117765) (lf 8523341871) (lf 68726792429645) (lf 1753174)) (node (lf 99516339626131) (lf 15906611405) (lf 2072701) (lf 99516339626131)) (node (lf 53328528793617) (lf 16711868569) (lf 3227941) (lf 53328528793617)) (node (lf 16040468655) (lf 1843297) (lf 3424613) (lf 16040468655))) (node (node (lf 40133852209159) (lf 11953940565911115702276) (lf 140203773452495) (lf 138552693194836)) (node (lf 5838659603) (lf 16040845519) (lf 1720444884832075870) (lf 5838659603)) (node (lf 15369347237) (lf 14698569883) (lf 3350935) (lf 15369347237)) (node (lf 12550840499) (lf 13134568226422340206628) (lf 3424627) (lf 12550840499))) (node (node (lf 9887797121270329483268) (lf 12027736550504854511622) (lf 1666398938913718322) (lf 9887797121270329483268)) (node (lf 720660063086346376) (lf 6107603027) (lf 141304359002337) (lf 720660063086346376)) (node (lf 127555161342116) (lf 68725718556701) (lf 3342667) (lf 127555161342116)) (node (lf 319511) (lf 131407143526599) (lf 3506557) (lf 319511)))) (node (node (node (lf 1089541) (lf 68723570745373) (lf 16712016103) (lf 123155772080156)) (node (lf 46730922074131) (lf 1794255) (lf 17249018089) (lf 46730922074131)) (node (lf 8117414157133615939732) (lf 1540282755446358038) (lf 3383707) (lf 8117414157133615939732)) (node (lf 12684992653) (lf 69825364418591) (lf 3375457) (lf 12684992653))) (node (node (lf 7231862348606289805445) (lf 105015844126878) (lf 139104127590573) (lf 2031736)) (node (lf 117108525703317) (lf 6376005711) (lf 1711436586065559612) (lf 117108525703317)) (node (lf 10625473221738958618640) (lf 14295834777) (lf 3195179) (lf 10625473221738958618640)) (node (lf 12819226767) (lf 1585320401457348688) (lf 3408231) (lf 12819226767))) (node (node (lf 9739988966106397196292) (lf 125908377182341) (lf 131407076245678) (lf 138553498501216)) (node (lf 87421443301511) (lf 5436465225) (lf 141304358985967) (lf 87421443301511)) (node (lf 99517413499013) (lf 68725987057755) (lf 3227975) (lf 99517413499013)) (node (lf 1482805) (lf 1062977070778040516) (lf 3408249) (lf 1482805))) (node (node (lf 918828892453707908) (lf 127008023044231) (lf 2023603) (lf 918828892453707908)) (node (lf 102815008792731) (lf 14295916691) (lf 141304291885280) (lf 102815008792731)) (node (lf 163831125229612) (lf 139103322218701) (lf 3424597) (lf 163831125229612)) (node (lf 434201) (lf 9076870068535266394278) (lf 3408255) (lf 434201)))) (node (node (node (lf 2483134469) (lf 139100906021021) (lf 15638241481) (lf 1294366)) (node (lf 46730922074117) (lf 6241755205) (lf 8389615707) (lf 46730922074117)) (node (lf 7010483411371519295630) (lf 9076798001593970114710) (lf 3227925) (lf 7010483411371519295630)) (node (lf 3288719399) (lf 140202833862871) (lf 3490145) (lf 3288719399))) (node (node (lf 4765048839) (lf 1613893) (lf 1957999) (lf 123158724870216)) (node (lf 117110136348821) (lf 7449862223) (lf 141304224653501) (lf 117110136348821)) (node (lf 123705863954585) (lf 16711950489) (lf 3178801) (lf 123705863954585)) (node (lf 1369121227842879504) (lf 1585320401323032608) (lf 3309933) (lf 1369121227842879504))) (node (node (lf 13490004103) (lf 47834058006599) (lf 1657385143260479536) (lf 139653278580836)) (node (lf 118208171532423) (lf 6510223433) (lf 141304358887615) (lf 118208171532423)) (node (lf 6912598055) (lf 53332555767885) (lf 3424585) (lf 6912598055)) (node (lf 11363464594523139899412) (lf 1062977070777794724) (lf 3506553) (lf 11363464594523139899412))) (node (node (lf 113811198828687) (lf 1646665) (lf 1859795) (lf 113811198828687)) (node (lf 981886983818403986) (lf 51132995510293) (lf 3187075) (lf 981886983818403986)) (node (lf 3288703013) (lf 8265136760400524181660) (lf 3359063) (lf 3288703013)) (node (lf 8254890043) (lf 9076870067985174806694) (lf 1179664) (lf 8254890043)))) (node (node (node (lf 4630814725) (lf 139100905906333) (lf 7315693645) (lf 1474612)) (node (lf 46732801122309) (lf 15906513101) (lf 17114833147) (lf 46732801122309)) (node (lf 8191210140627843072142) (lf 16711950551) (lf 3293467) (lf 8191210140627843072142)) (node (lf 7449600047) (lf 140202699612319) (lf 3309923) (lf 7449600047))) (node (node (lf 11208417415) (lf 46734143692805) (lf 8523735119) (lf 138551887888456)) (node (lf 47830433718291) (lf 16040730831) (lf 1153060609606910140) (lf 47830433718291)) (node (lf 55528894275589) (lf 6376104027) (lf 3506487) (lf 55528894275589)) (node (lf 1466419) (lf 194620404039779) (lf 3457393) (lf 1466419))) (node (node (lf 13490004101) (lf 56630687948871) (lf 1007699) (lf 13490004101)) (node (lf 10330320810210796666888) (lf 114912724066449) (lf 9445881521099197104318) (lf 10330320810210796666888)) (node (lf 15503515783) (lf 53332555702301) (lf 3195211) (lf 15503515783)) (node (lf 99517749035156) (lf 13208364209916567371814) (lf 3391869) (lf 99517749035156))) (node (node (lf 7674638256168252850316) (lf 12101424440460528091144) (lf 17114800375) (lf 7674638256168252850316)) (node (lf 33537051025429) (lf 12544200348022960848916) (lf 3293443) (lf 33537051025429)) (node (lf 3020201997) (lf 69825498701915) (lf 3490135) (lf 3020201997)) (node (lf 16845873339) (lf 8121032807) (lf 125354526933016) (lf 16845873339))))) (node (node (node (node (lf 1106053) (lf 1548349) (lf 8121032777) (lf 98966515908636)) (node (lf 14161240211) (lf 8560226109437932765320) (lf 16577781975) (lf 14161240211)) (node (lf 103914386186381) (lf 52232641470535) (lf 3482023) (lf 103914386186381)) (node (lf 15906250925) (lf 69825498701855) (lf 3277149) (lf 15906250925))) (node (node (lf 13221601413) (lf 8523341855) (lf 68726792429613) (lf 1835104)) (node (lf 117110136283283) (lf 15906480269) (lf 68727732019293) (lf 117110136283283)) (node (lf 53328528777241) (lf 16711950549) (lf 3309861) (lf 53328528777241)) (node (lf 12819226791) (lf 53332690051153) (lf 3457381) (lf 12819226791))) (node (node (lf 40133315338245) (lf 125907840344261) (lf 140203773452463) (lf 139652204838996)) (node (lf 5838725143) (lf 16040714383) (lf 1720444884832075838) (lf 5838725143)) (node (lf 12148056197) (lf 9224371956933029675162) (lf 3547567) (lf 12148056197)) (node (lf 12148170899) (lf 13134550210374361710628) (lf 3506547) (lf 12148170899))) (node (node (lf 86321394720901) (lf 127008023060679) (lf 2056439) (lf 86321394720901)) (node (lf 10404224882845128286226) (lf 5704933395) (lf 141304358969569) (lf 10404224882845128286226)) (node (lf 127554490237064) (lf 105181121517887267174711324) (lf 3359055) (lf 127554490237064)) (node (lf 4228276263) (lf 127008828350631) (lf 3539325) (lf 4228276263)))) (node (node (node (lf 1409359877) (lf 11658617006051033448476) (lf 15638257865) (lf 126454307012636)) (node (lf 46731190509587) (lf 14631420108) (lf 140754200477928) (lf 46731190509587)) (node (lf 8117414155484147122316) (lf 1540278906820018198) (lf 3211529) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 105785658228184424664121374) (lf 3408225) (lf 15906349229))) (node (node (lf 1105927) (lf 139650796044462) (lf 130307497500845) (lf 2064508)) (node (lf 99516071190661) (lf 6375989319) (lf 14020088513050138345532) (lf 99516071190661)) (node (lf 88521357631641) (lf 16711852185) (lf 3244331) (lf 88521357631641)) (node (lf 16040583343) (lf 1585320401457348640) (lf 3424615) (lf 16040583343))) (node (node (lf 84122371432583) (lf 954875284611965060) (lf 139654017433774) (lf 139653010145376)) (node (lf 118208171548823) (lf 6510223439) (lf 141304358985919) (lf 118208171548823)) (node (lf 125906229502117) (lf 53332555816989) (lf 3342663) (lf 125906229502117)) (node (lf 33538661834773) (lf 1062977070778040484) (lf 3424633) (lf 33538661834773))) (node (node (lf 96217938927759) (lf 1035945575865450695) (lf 2056419) (lf 96217938927759)) (node (lf 120407194837147) (lf 14430134419) (lf 141304291852512) (lf 120407194837147)) (node (lf 1532077) (lf 139103053717661) (lf 3473749) (lf 1532077)) (node (lf 991285) (lf 8781695141208057757862) (lf 3441023) (lf 991285)))) (node (node (node (lf 4630618117) (lf 103915996946589) (lf 16712016073) (lf 109961766567966)) (node (lf 46732801155093) (lf 7315497029) (lf 8389615675) (lf 46732801155093)) (node (lf 8191075032088930599054) (lf 16711868629) (lf 3408153) (lf 8191075032088930599054)) (node (lf 4228259887) (lf 140202833862863) (lf 3514795) (lf 4228259887))) (node (node (lf 13355786375) (lf 46734412161093) (lf 8523735143) (lf 125357748158536)) (node (lf 117110136283269) (lf 7449731087) (lf 141304224522429) (lf 117110136283269)) (node (lf 88521223381137) (lf 16711753881) (lf 3211569) (lf 88521223381137)) (node (lf 11879702673) (lf 9445746397716005126304) (lf 3285391) (lf 11879702673))) (node (node (lf 84122371432581) (lf 56630151028807) (lf 1657385142991847472) (lf 138553901154406)) (node (lf 1253401) (lf 5436416017) (lf 9445881521099734106334) (lf 1253401)) (node (lf 6912532487) (lf 68725987057749) (lf 3457353) (lf 6912532487)) (node (lf 103915996881045) (lf 1892455) (lf 3187075) (lf 103915996881045))) (node (node (lf 927837190414786694) (lf 57729259987013) (lf 1859763) (lf 927837190414786694)) (node (lf 981886983952621714) (lf 1531274456545771588) (lf 3195139) (lf 981886983952621714)) (node (lf 4094042157) (lf 9298167940976811278492) (lf 3408215) (lf 4094042157)) (node (lf 94905178124558541550665754) (lf 1908841) (lf 1245208) (lf 94905178124558541550665754)))) (node (node (node (lf 9463472261) (lf 1135011022429847708) (lf 7315693613) (lf 116560312827956)) (node (lf 83417800140907063963435012) (lf 14027432077) (lf 16980598971) (lf 83417800140907063963435012)) (node (lf 1318945) (lf 15101255833) (lf 3522845) (lf 1318945)) (node (lf 11879702695) (lf 140202699579551) (lf 3342691) (lf 11879702695))) (node (node (lf 13356032135) (lf 55530236715013) (lf 8523735087) (lf 139651399532616)) (node (lf 47830836387863) (lf 14966972615) (lf 1153060609606779068) (lf 47830836387863)) (node (lf 1315079681447600132) (lf 8255168603) (lf 3522871) (lf 1315079681447600132)) (node (lf 434227) (lf 15504023779) (lf 3482023) (lf 434227))) (node (node (lf 10268844169) (lf 56630687883271) (lf 1007667) (lf 10268844169)) (node (lf 10268893321) (lf 1008921229322191048) (lf 9445881518900173848766) (lf 10268893321)) (node (lf 126455515504774) (lf 68725987057693) (lf 3244363) (lf 126455515504774)) (node (lf 103366241058964) (lf 13208337187768711561254) (lf 3416479) (lf 103366241058964))) (node (node (lf 7674638256168252850312) (lf 12101532526851584983048) (lf 16712130791) (lf 7674638256168252850312)) (node (lf 33537319477269) (lf 1531274456545656852) (lf 3326211) (lf 33537319477269)) (node (lf 7315234853) (lf 53332690001999) (lf 3539287) (lf 7315234853)) (node (lf 12819325083) (lf 7047274569) (lf 126454038577176) (lf 12819325083))))) (node (node (node (node (lf 1204359) (lf 68723570860061) (lf 136904835916005) (lf 1277980)) (node (lf 7748434236364146507923) (lf 181425459019852) (lf 2039929) (lf 7748434236364146507923)) (node (lf 6936696433977169445004) (lf 52232641372183) (lf 3514795) (lf 6936696433977169445004)) (node (lf 12684992677) (lf 69825364451415) (lf 3211615) (lf 12684992677))) (node (node (lf 13221666949) (lf 140200551866527) (lf 13429788191944442740780) (lf 1867876)) (node (lf 86321931657349) (lf 1695823) (lf 1711436586065690716) (lf 86321931657349)) (node (lf 53328528777233) (lf 15101239449) (lf 3326245) (lf 53328528777233)) (node (lf 11745419407) (lf 53332690051105) (lf 3506533) (lf 11745419407))) (node (node (lf 40133852209157) (lf 125907571875973) (lf 131407143362735) (lf 138552827412566)) (node (lf 5838659591) (lf 1712209) (lf 1720444884831944766) (lf 5838659591)) (node (lf 15369412773) (lf 1810525) (lf 3178821) (lf 15369412773)) (node (lf 12550824083) (lf 13134568226422339960868) (lf 3252619) (lf 12550824083))) (node (node (lf 95118293082253) (lf 127007083520135) (lf 2023651) (lf 95118293082253)) (node (lf 10404369013426501148690) (lf 6107619411) (lf 141304224751841) (lf 10404369013426501148690)) (node (lf 127555161342088) (lf 139103322218715) (lf 3375445) (lf 127555161342088)) (node (lf 4228276247) (lf 131407143297191) (lf 3359103) (lf 4228276247)))) (node (node (node (lf 2483101701) (lf 103916399665309) (lf 136904835899593) (lf 138548935098396)) (node (lf 46732801122323) (lf 5436448837) (lf 2056315) (lf 46732801122323)) (node (lf 8117414157133615890572) (lf 1540282755446259734) (lf 3326221) (lf 8117414157133615890572)) (node (lf 15906218125) (lf 105785658223678075989245982) (lf 3440993) (lf 15906218125))) (node (node (lf 4764803079) (lf 139650796044446) (lf 130307430383788) (lf 2080894)) (node (lf 117110136316053) (lf 7449731143) (lf 1711436585126035516) (lf 117110136316053)) (node (lf 88521357631633) (lf 16711950537) (lf 3309867) (lf 88521357631633)) (node (lf 16040452239) (lf 12986944728738600452128) (lf 3457383) (lf 16040452239))) (node (node (lf 9731907719) (lf 1026937276964839556) (lf 7449976913) (lf 126459138850916)) (node (lf 118207768879239) (lf 53331750395977) (lf 141304358953199) (lf 118207768879239)) (node (lf 125906229436549) (lf 68725718605909) (lf 3375433) (lf 125906229436549)) (node (lf 29140480991253) (lf 1044961022799544484) (lf 3449251) (lf 29140480991253))) (node (node (lf 113810124972175) (lf 963883583378350214) (lf 2056403) (lf 113810124972175)) (node (lf 102814874558611) (lf 981902380739747986) (lf 141304157634784) (lf 102814874558611)) (node (lf 1532079) (lf 139103053652125) (lf 3490133) (lf 1532079)) (node (lf 991257) (lf 9076843046387410583718) (lf 3506559) (lf 991257)))) (node (node (node (lf 2483200005) (lf 139100905971885) (lf 1941613) (lf 123155906297886)) (node (lf 46731190509573) (lf 7315628109) (lf 8523833435) (lf 46731190509573)) (node (lf 8191210140627843104918) (lf 14430150809) (lf 3522841) (lf 8191210140627843104918)) (node (lf 7449485359) (lf 140202833862815) (lf 3539297) (lf 7449485359))) (node (node (lf 11208351879) (lf 55530505183301) (lf 7449927759) (lf 126457259802696)) (node (lf 7822122132367603810436) (lf 100949364644900102929432590) (lf 139104127525053) (lf 7822122132367603810436)) (node (lf 123705863938201) (lf 1117015867253227720) (lf 3424565) (lf 123705863938201)) (node (lf 11879686289) (lf 1859683) (lf 3375473) (lf 11879686289))) (node (node (lf 9731907717) (lf 56630687899719) (lf 1657384043480219696) (lf 139653412798566)) (node (lf 18143619768341) (lf 6510223377) (lf 9445881521099734106302) (lf 18143619768341)) (node (lf 11745419399) (lf 53332555767837) (lf 3490121) (lf 11745419399)) (node (lf 103366241173668) (lf 61029808365639) (lf 3219847) (lf 103366241173668))) (node (node (lf 6493974569610265067656) (lf 40136939708425) (lf 1728691) (lf 6493974569610265067656)) (node (lf 1286173) (lf 1531274456545771540) (lf 3227907) (lf 1286173)) (node (lf 7315267629) (lf 1826911) (lf 3424599) (lf 7315267629)) (node (lf 12819341499) (lf 7047274597) (lf 109961363914776) (lf 12819341499)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 8389501005) (lf 1638472)) (node (lf 86321931657363) (lf 15906480325) (lf 17114816731) (lf 86321931657363)) (node (lf 53328528793629) (lf 16711868617) (lf 3326241) (lf 53328528793629)) (node (lf 12819243183) (lf 140202699514015) (lf 3375461) (lf 12819243183))) (node (node (lf 7305658333200028598407) (lf 55531042086981) (lf 69826438291535) (lf 126458065109076)) (node (lf 47830433718279) (lf 16040714439) (lf 1139548160517701820) (lf 47830433718279)) (node (lf 1315106069726666756) (lf 104576584825608357357961242) (lf 3391803) (lf 1315106069726666756)) (node (lf 483379) (lf 1876069) (lf 3359091) (lf 483379))) (node (node (lf 13490069641) (lf 12027664488512367419398) (lf 811091) (lf 13490069641)) (node (lf 10805780629) (lf 1728595) (lf 9408965512754617893054) (lf 10805780629)) (node (lf 15637733541) (lf 68725718556749) (lf 3260747) (lf 15637733541)) (node (lf 516135) (lf 13208364209916567142438) (lf 3441021) (lf 516135))) (node (node (lf 1812111379) (lf 12101532530700077023240) (lf 16712130775) (lf 1812111379)) (node (lf 85837127663780156267462668) (lf 14295802005) (lf 3350935) (lf 85837127663780156267462668)) (node (lf 7315365933) (lf 69825498701911) (lf 3391835) (lf 7315365933)) (node (lf 12550824091) (lf 8121032805) (lf 136349643374616) (lf 12550824091))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2232dc2570611 0x77232ec25b06fa 0x52e058814b042a 0x197e058814503b9) (w 0x894330c491098d 0x1996170830a8cc7 0x199e253845b05e9 0x140c28285df0ada)) (q (w 0x10041e385a30b4a 0xa12334c4190472 0x17742d04285881a 0x15ca336c5b90cd7) (w 0x19c62a7866f8bd2 0x1634339c5dd0bb5 0x131233bc4a70ceb 0x11bc26a4679886a))) (q (q (w 0x126c25c467b88d2 0x19fe17082f68cfb 0x1a0605080ad0011 0x1764341c5e90bcd) (w 0x32406580088d0b 0xb84062830c8d0f 0x129c33985b88d13 0x138433e468b88a2)) (q (w 0x1a3e27386248d1b 0xee41ec46918c5a 0x1a5619486208d27 0x18c234bc62b0c3e) (w 0x190234cc32d066a 0x18e634c86390656 0x17fc2fb83290bf1 0x17a42e445f78c72)))) (q (q (q (w 0x17a42b345f98bce 0x16fc23146398ae6 0x138431645bf8a16 0x156a34dc62f0d33) (w 0x126c25e469d8bae 0x1a862f4858a8d3f 0x1a8e1d885e78bce 0xeba352c63905f1)) (q (w 0x11521d7c5010b1a 0x1a6c31546a787f6 0x16bc2de85788d53 0x1ab622f83c48d57) (w 0x1634357c5dd0ad1 0x18ac20886268d63 0x187c20986268d67 0x187c19586208d6b))) (q (q (w 0x1a8635085728d6f 0x15a4280858d0765 0x142c2b983088d73 0x1af635083088d77) (w 0x15a235fc5950b25 0x124426143af875e 0x15ae2e7856a8d83 0xc24361c45b0985)) (q (w 0x187c19886248d8b 0x1b2624d84ba8d8f 0x176234fc4e30d3d 0x5040b846cb8bd2) (w 0x181405786088d9b 0x182609681148c0b 0x1b3e2d485e90b6d 0xa1c29785890ac1))))) (q (q (q (q (w 0x7140ec46d182d6 0x29605280088da7 0xac615882b50d89 0xad60b584ff0a61) (w 0x1872298c2190979 0x2ae30280a90156 0x18162d285bd0ad9 0xbf230ec3c505f2)) (q (w 0x16542b746c58d72 0x1b5e270848c8dab 0x4de09b812d0c2d 0x172a36cc5cf0b99) (w 0x17a42d446db8d5e 0x1b7e24b84c68dbb 0x59a297c52f02d5 0x1222370c40d02b6))) (q (q (w 0x173c2ef46e38db6 0x29605a80a48dcb 0x27e053809f0011 0xe82053c29f0861) (w 0x46c08982bd0682 0xe862e785768683 0x1ba618486e78bda 0x163c2a9c5cf0aa5)) (q (w 0x1352376c27f0dd7 0x62421846ef8936 0x5a2378c3cb079e 0x10c4379c1850312) (w 0x436077810c8deb 0xc0237bc21702e1 0x76c0ee8477096a 0x1bde10886f6896b)))) (q (q (q (w 0x12aa33bc6770755 0x76a37cc3b30cea 0x11641e146fb8d9a 0x1bfe1bf83088dfb) (w 0x1c062b485dd0aa1 0x70c0b8470384f2 0x10a621483cc8e0b 0x5c224ec49d08f1)) (q (w 0x8b2109c2130436 0x7f608d811503fa 0x29a10dc4ff09f9 0xf340b483cf030a) (w 0x13aa27ec147045b 0xc440e384790942 0x5c41e781490012 0xe8c37a842d053e))) (q (q (w 0x117c1e0442d807a 0x15a42d082f509ff 0x113c26145a18a02 0x17642f683ab094e) (w 0x15dc28585030b16 0x16542bd45778ae6 0x1b4a29dc53b0e0f 0x1c2e00487098146)) (q (w 0x1244253470d8cbe 0xd5c04c82f68e1f 0x1c4e23e848c8e23 0x19d41d9471587c2) (w 0x1af635e83ac8ceb 0x1c5e31382390c3d 0xeca38cc2e10611 0xf2c313471b85a6)))))) (q (q (q (q (q (w 0x1c7625384170832 0x155a38fc4a102e1 0x142428b45578b2a 0x1c8611c82f48a2f) (w 0xbf4391c56b0bbd 0xf3c20b8233094e 0x116c17b4725879a 0x177c2b787278956)) (q (w 0x14dc29c85030a0e 0x13e427b80028a07 0xbf4380827a89ef 0x13e620c863484f7) (w 0x14f2283c295094d 0x71400445098a12 0x14e60ec865f0a6f 0x13aa29ec15902e1))) (q (q (w 0x932394c4a30746 0x1cb6010872b853e 0x51c27e83cd079e 0x104216472f8946) (w 0xf341e7823304f6 0x71c23c427b84a2 0x240b882ed0942 0xb4c13d81490286)) (q (w 0x187c01e83a309d6 0x71e1aa84a3012a 0x5c400482050219 0x52415182a5095e) (w 0xf3c37884170312 0x186a086c4a30796 0x11f43978159038e 0xbc42fa83e507c2)))) (q (q (q (w 0x9e20e3c71504ca 0x155430f840105a6 0x1c5c17e856d0a0a 0x94404a827b8c4e) (w 0x71c1aa82650bea 0x10b6296816a812b 0x129c282c72305ed 0xbdc22d84a68a5b)) (q (w 0xf02397c5670bb2 0x94413d473188b2 0xa1a13dc35504ca 0x71c13d47338aba) (w 0x8541078170838f 0x14da29cc53904f7 0x14de0ee81d9028a 0x1bea39ac27b0c0d))) (q (q (w 0x14da0fdc47103f6 0xf40ac86fb8e6a 0x1ce622d84aa8e6f 0x14042b485db05ea) (w 0x16ee2de85ba8a03 0x1bac13c473b8b22 0xb4c11c84010766 0x24404487368e7b)) (q (w 0x17d404a81c70c36 0x8e42008278812b 0x1cde3358550838f 0x5040e2849d02e1) (w 0x1cfe0f5861a893b 0xf423e8009093a 0x1cfa24ec15907ca 0x17d4188849d028a))))) (q (q (q (q (w 0x1d0639f85f4893b 0x12c60eb84b108f1 0xd5c1e7873d0c4d 0x52c29b8607004e) (w 0x94430f8171042e 0x52c0b8473d807a 0x2439e81250c0e 0xf425881c50386)) (q (w 0x15562de85548963 0x1cfa041c0830391 0x9941f283110962 0x127423e83e102b2) (w 0xf8423e848d0bea 0x99621583cc8393 0x1452188c1250c0d 0x13c4001449d8d5e))) (q (q (w 0x72431644b189e6 0x4941d64095812a 0x8cc38e41c986ae 0x13c62b485db05ea) (w 0x188a24ec49d05ed 0x24437d44f3812a 0x142c2b382f70112 0x944060830d0ae6)) (q (w 0x56439f82e1007a 0x142c2b9830c8a2b 0x13ca2edc2f70ace 0x17d431683550a2a) (w 0x181c39a870c89e7 0x15cc285858b0392 0x188c170837f0dfe 0x123434d873f02b2)))) (q (q (q (w 0xf8401e847d04a2 0xb8437f41c98946 0x2540e484f28a17 0x72631080958bea) (w 0x13ce0ac86f70a6d 0x7243a08515814a 0x8400441c9807a 0x5a423b81c50602)) (q (w 0x14dc0a0818303b6 0xbac00446fb814a 0x2940ed8479028a 0x14e41ba86fb0e0a) (w 0xca413782890516 0x56429b81fb062a 0x2941f283e108fa 0x18840e483a3007a))) (q (q (w 0x19c03d4095812a 0xc3c35083b080f7 0x7260748086814b 0x186a0fdc22709bd) (w 0x2562fa81eb012a 0x13ca1bac2d30149 0x25401e861b0d02 0x169c1e344f38c5a)) (q (w 0x15403c45398b2a 0x1bee177847880ab 0x1bea386c3230129 0x10ac0b881ff01de) (w 0xeec231848f097e 0xa1c2ae85c70b32 0x474109809f0216 0x181c1a3834906a6))))))) (q (q (q (q (q (q (w 0x1c441d583b10c4e 0x159c2c585c5038e 0x15ec2f485950a9e 0x6f4170850b0ae6) (w 0x18841bf815905a6 0xf5419686230c3e 0x2541f2825108fa 0x9bc153828b09e6)) (q (w 0x1232077c03d0e1a 0x11f4077855d8d36 0x3be04a833507c2 0x43c2bdc18d0861) (w 0x9340148025079a 0x183c08e86f1013e 0x71c38883b10ca2 0x17a42a785670b16))) (q (q (w 0x142c16983710ae6 0xa24145837f05c2 0xcd413786470c76 0x94419686430646) (w 0x25434d803d0746 0x3bc27983e107ca 0xd5c35c8710804b 0x94246402985c2)) (q (w 0x9fa012c3e108fa 0x106425340ef8082 0xdc61918622838f 0x142a279c09506fe) (w 0xdc41aa84910aee 0x9404a825109e6 0x13ce196862086e3 0xdc61b88577812a)))) (q (q (q (w 0x80610081ff08f1 0xeaa321c3350129 0xe0434486478d42 0xdc61b8862e8d73) (w 0x187a378c2d30d71 0x94437886fb866a 0x188c0128355012a 0xa1c34e85868de3)) (q (w 0x19402a438f871e 0x7ee25081fa80ab 0x3a434ec0590011 0x69c03a471d81c6) (w 0x8cc086871680eb 0x178c2b4833505ea 0x181c2ca85dd013e 0xecc01485930b1a))) (q (q (w 0x187a086c2e106aa 0x69408682d30c86 0x2541f283e1007a 0xb4c37d410d804a) (w 0x17742c683b3034f 0x43426f848f09e2 0xf9c1f283e108fa 0xb840128355012a)) (q (w 0x17742ba830c821b 0x46c24780b909e2 0xc32278c2e109be 0x1c7229dc1e90a76) (w 0x21423c409f813e 0x454041809f01e6 0x13340de853b0172 0xa2c16084f1043e))))) (q (q (q (q (w 0x43408e864304de 0xf4128815103f6 0xb841aa81cb07ce 0xf9404a80250c46) (w 0x1bc4309847d07c2 0x190c137409f86e2 0x15dc01e809f057a 0x71a04fc0950646)) (q (w 0x27c30d410d8bc6 0x87e3948024813f 0x53c09c86690c4d 0x46c238868703b6) (w 0x8740d2812d09be 0x53e0fd84a302e2 0x76c0b481c50d39 0x1a040a781870306))) (q (q (w 0xb4c35c86130a6e 0xd5410f86230c3e 0x1a0401283e704a2 0xcd413782c1057a) (w 0x25423e83e1013e 0xcb4310803d0e1a 0xbd2012c715012a 0x25611c84af0e46)) (q (w 0x18bc27280250c49 0x17a42cf409f8e2a 0x19fc39184aa829f 0x61e104809906c6) (w 0xc340d2c45f07b1 0x11c40c081d683f7 0x36a0c0c1850976 0x1cc08c41858112)))) (q (q (q (w 0x87e036807c80e7 0xbda15ec4350985 0x173c2f6437186c6 0x101c1de83ee87c3) (w 0x19c08743e588fa 0x12ee222817087cf 0x168a266c7010501 0xf1c25484f18dca)) (q (w 0x8e435682f88a77 0x199431c82f68aef 0x127624e80da8b27 0x16a2321c71705f1) (w 0x10641ed84a90d96 0x141425545a98772 0x1a06355830c8a0b 0x17742d543df87be))) (q (q (w 0x1ae609c81dc8d3b 0x1b2e21f84410da1 0x9f2378c45f07b9 0x10d42d4470d8ce2) (w 0x95c2ed45a98922 0xe2c33145db85c2 0x1c5633684528cc7 0x1c7617d87230959)) (q (w 0xf022d1c5cf0b45 0xf842d646058c0a 0x16be2de85ae87c3 0x12a22b4c69d0ad1) (w 0x18e417a469d8832 0x8e420c853a8e53 0x106429c856e8a77 0x15be2de85a48a73)))))) (q (q (q (q (q (w 0x17322d2c0a903b9 0x124424484ab0dca 0x1736378830c8b7b 0x16f2372c66f0b91) (w 0x17e424446f186c6 0x1224372830a8bf3 0x80a3a0c2e10e7b 0x1b9c33240eb81d6)) (q (w 0x17e62fc86608e87 0xbda3a2c0890d71 0x15ca36dc4890db6 0xc341e2814f829e) (w 0x15ce1dc82570472 0x3141c587430cc5 0x1b9637284888cc7 0x12041f9846d09ad))) (q (q (w 0x1d1e23a81d68e87 0x76a3a4c2d50501 0x86c001474b88ea 0x135e21984d68437) (w 0xdc23a6c3b907b5 0x1222371c2e10dc6 0x81435c474f8b96 0x1d4612b86288d73)) (q (w 0xf7a373c6e70615 0x2da1efc43504ae 0xbe2002c007000a 0x173c2d640078a72) (w 0x14e604c8370816f 0x13622c9c2e10b25 0x16b638f8171044e 0x119626d846509b9)))) (q (q (q (w 0x20a03ac03700e9 0x14c370408383fe 0x15609a805483ff 0x16a209ac2170301) (w 0xe24158418187ee 0x136e200853a8563 0xa1efc3fd07bd 0x13d400144dd89f6)) (q (w 0x13d6294816a8007 0x7d20b5c52b02d5 0x156414341f58a7e 0x14a62ad828689f7) (w 0xa1a295c55f050d 0x158c143453b8ac2 0xade2b282b6850f 0xcfa29fc57f067d))) (q (q (w 0x160419f45598b06 0x156e2cc83ba867f 0xeea2afc59d0775 0x170423143bb8b36) (w 0x158e2e184628ac3 0xada231c5c508c5 0x17740fa42b78bd2 0x14fe2ee853e83eb)) (q (w 0x158a2b0c5dd0ac1 0x16542ac45638b9e 0x14762a2851c8ab3 0x13ea27ac5d509e9) (w 0x175c00144fb8baa 0x5ae2eb816a8007 0x144a294c5d70a51 0x171c29145138b8e))))) (q (q (q (q (w 0x15162e3854a8a47 0x14aa2a5c5c70ab5 0x162428d452b8b6a 0x13762c484dc8a37) (w 0x149a29dc5890a75 0x150c28745278a86 0x147e2a1851e8a1f 0x15ca27ec41109f9)) (q (w 0x105c1e8454387f2 0x63425e455b895e 0x76a2b9c42f0acb 0x8aa2bfc147038a) (w 0x126c37784d9035a 0xba412c84f68457 0x18d22c0c30b061e 0x12e22c1c3ff080a))) (q (q (w 0x8cc18045738ae6 0xf0c22c84a68b13 0xbf22cac66b0ce6 0xb4c14045998122) (w 0xd5c04886c48b37 0x77409c83c48b3b 0xbf417a808908be 0x13622d4c6af0cd6)) (q (w 0xdec36f45b58936 0xb3416882868b83 0x171623884be8b87 0x1352075c1c301d5) (w 0x21a2e3c43306ee 0x3a40e282ed01a2 0x16cc21340878146 0x179c1d640d18a76)))) (q (q (q (w 0xbb61a4837b0b82 0xeb2213c34905e9 0x17061a485b386f6 0x10ba2e7c4830b69) (w 0xd342d945d58546 0x1ae150806a8b67 0x89611283850991 0xf62150c2a30979)) (q (w 0x1142151c3b9086a 0xb441d94385882e 0x177620c83c08baf 0x8322f4c4910d39) (w 0x7cc106c4f50a82 0x10641aa859483e7 0x12bc0f984a68a83 0x81c24a84aa83e7))) (q (q (w 0x6540cb84c48dbf 0x1d4e0d486f68dc3 0x1d56309839d0c5d 0xf02159c2b307b1) (w 0xa5c1e047578772 0x1d6620b84b8852f 0x1d6e21281750951 0x1d6a3aec7310951)) (q (w 0x131237ec4250dfa 0x1bac140475b8932 0x1bb41d946eb8762 0x1d7e17182f48ddb) (w 0xa3c25384f10781 0x88c29747618846 0x1d9621984c28ec7 0x14ea3b3c46d07d5)))))))) (q (q (q (q (q (q (q (w 0x1cca3b4c38306f6 0x109a3b5c38306f6 0x1384364442785c6 0x1dbe20c84568edb) (w 0x14023b8c47103b5 0x16823b9c5a9040a 0xbda3bac3550832 0x112a3bbc3ad0d62)) (q (w 0x173c3778779835a 0xa86150876c8b9f 0x179e1d685e70985 0x19a23bdc2bb0899) (w 0x1534131477d86aa 0xace12a82b284c7 0x1dfe11b84230781 0xbd2019c03304bd))) (q (q (w 0x116c12fc5a70daa 0xa3c21187610782 0x108c11f8666851f 0x12223b0c6730d5e) (w 0xfaa36cc58f0db2 0x11ec26083e9013e 0x20604080f4813f 0x17aa07ac2d30755)) (q (w 0x19cc34e47818ac2 0x5bc11847838bd6 0xb8436d416f845e 0x8e43b9874e845f) (w 0x116422f871c8463 0x169c36a82fa8db7 0x1b6c25683c108b6 0x12b6335874e85f7)))) (q (q (q (w 0xc2a0f1c1e307b9 0x1b6e1d6858b0cde 0xf0238ec29f085d 0x1b641d8474f882e) (w 0x1e1620284888ee7 0x10143b9c2d30ee5 0xc2c0f084c68f0f 0xbda0f0c66f0d06)) (q (w 0x17642b384ab03a2 0xb841aa849103c2 0x1e26287806283c3 0x95621b825507b1) (w 0x1b4a3c5c2d70765 0x1b641d946d38142 0x1e3627884ae8db3 0xf3a3c7c25107d1))) (q (q (w 0x19d425747918e96 0x8e4394865a8ceb 0xfa401283ea8e53 0x8c62018230804b) (w 0xf2e20383bd0795 0x922ccc2390b31 0x1e4e23e8407077a 0x1e5623e84070919)) (q (w 0x10ec12982b1056d 0xf62158c6830cde 0xee42ee42b78d56 0x4f429187328bbb) (w 0xdce14483728f2f 0x7ea3ccc2390c39 0x9fa0fdc66f0dba 0xf84262454f8a9e))))) (q (q (q (q (w 0xf7e17083de87c3 0xf0a3cdc23905f9 0x1b6a3cec3b907ee 0xd2c1bc879f85ce) (w 0x1e8e060830c8f43 0xbf23d2c3bd08f1 0x46a3d3c09106ae 0x7723d4c465035e)) (q (w 0x1ac43d347ab828e 0x4c402e80e28f4f 0x1ebe21983d88f5b 0x1396272847b0919) (w 0x19b61e0866d08a1 0x1de626a877909b1 0xfd424647b188f6 0x1ed61de83ce8f67))) (q (q (w 0xd161c8849f0689 0xae615c82bb08c9 0x934259802703b9 0xc541e783cd0852) (w 0x1a8c2644391828e 0x1a8e0ad81648993 0x12223dbc3ff0911 0x2842bf44038806)) (q (w 0xf041a387588aff 0x1ee60e785608eb3 0x3aa17fc2ff079d 0x68c22640eb844e) (w 0x51c0e181d68f77 0x1efe24083e88f7b 0x1f0611082230da1 0xf023e1c2190c0d)))) (q (q (q (w 0x188a256c419095a 0x9cc18f869705c2 0xff412a47c58c56 0x23c04d821a84ab) (w 0x14061aa85008f8f 0x6343e4c1f702e1 0x5823e5c4bd0972 0x112a00ec023003a)) (q (w 0x150a011c1af058a 0x1a041ee444b85c2 0x1a0616986ec8a87 0x1bb626f83770e79) (w 0x76a361c6c30615 0xf8c189473d88ee 0x2b40ee43e388f2 0x1f3e2ba87a28f9b))) (q (q (w 0x1f46248837f0985 0x19fa3e9c35d0765 0xd5407a467f86aa 0xfac15f826e81eb) (w 0x16fc2ec869c857f 0x18419b47d58922 0xd4c2eb433781c6 0x87e0da821e8baf)) (q (w 0x1e92012c47d0049 0xfdc15147a588fa 0x1d861af87608547 0x173a150c49b0541) (w 0xdfc0f045cf8906 0x12b61ff84ac83c3 0x1bf22cec1250b39 0xd7c14746fd82e6)))))) (q (q (q (q (q (w 0xac61c482b0851f 0xe421f1c48507c5 0x119c1f843918822 0x138415043ed87da) (w 0xac616582b08543 0xfc61a48353050d 0x18ba3ebc7b905f1 0x1b2c2a547d988f6)) (q (w 0x5fc0cd81f1085a 0x17bc25386610986 0x1c1c33985610a7e 0x30c03f86650aea) (w 0x10b203fc2e10382 0x130c0bf819b03e2 0x19cc2f784a70cc2 0x31c18685750e0e))) (q (q (w 0x144428984b104b2 0x5fc0f887628383 0x19cc2f784a70cc2 0x10b2289c5750e0e) (w 0x16fc2ec84a702fe 0x14fe0f381f10446 0xa1c04e80fb0ab1 0x17ac2f78561039a)) (q (w 0x95c2af853f098e 0x86c289830904a6 0x31c06084f709ba 0x3ec07241c18382) (w 0x7c421d853b067e 0x17bc28d86610986 0x199438383a10a26 0x198c170807f0382)))) (q (q (q (w 0x1fe11a823b0472 0x79c10d855f0b7d 0x198412c82570186 0x19bc34183090616) (w 0x12ac03f82f681cb 0x8ec07285d90ace 0x157a03fc2e10472 0x5fc23182b50832)) (q (w 0x95c0f381f10446 0xc2c33084a70956 0x19bc34185e30612 0x1fc17a85670daa) (w 0x133417a407f85c2 0x3ee27186ee81cb 0xc320c2c5170309 0x70612b82e90176))) (q (q (w 0x73616984190ce9 0xee419fc25707b1 0x9e416f85888743 0x155c2e4866f0612) (w 0x16542c644638ba6 0xe32263c4190e36 0xc321c6c5290b0e 0x106c1e044cd84ae)) (q (w 0xbd226ec45f046e 0x19cc357835f0a0e 0x12c4288809c8a0f 0x12c622283ec813b) (w 0x133e26784cb08f1 0x1e72288c44509bd 0x12ec1f945138f1a 0x138437743f38902))))) (q (q (q (q (w 0xeac35086648977 0x31c04e451b86aa 0x115229fc0c10186 0x3420c9c1930332) (w 0x346228845502ee 0x1f22039c22900e5 0x42408581ab0316 0x1b42084c1170c12)) (q (w 0xf141e18295083a 0x125c1c384c28217 0x6662a682608317 0x6ae1c383890da1) (w 0xeb22a5c4730601 0x1612148c3b10522 0xd243bb45598a56 0xee43cc458586f2))) (q (q (w 0x162610d82868b0f 0x1826164825304f1 0x58a211c4230da1 0x12e200fc167003e) (w 0x63408746cb88e2 0xaac228418f831e 0x1724341843b0986 0xc223b1c5d10b76)) (q (w 0x157a3c6c38904a6 0x157e12b82590f8e 0x12140ad826b07dd 0xdf41bc8732890b) (w 0x1f2611a85888f33 0x9ba05ac0b50601 0xf41f44035806a 0x1514130403d87d6)))) (q (q (q (w 0x3143a043e98e66 0x12441bf807e8fb7 0x1f7616b86d880ff 0xbf233cc4910cf1) (w 0x108436847df8466 0x1f8e12b82788fc3 0xc2a0ccc21b0331 0xd8439947e58186)) (q (w 0x27627b809d06a2 0x1f9e0bc817f0785 0x173236bc47b0dad 0x10b22e6c25d018e) (w 0x75a216c13d0a46 0x15bc1e047e988d6 0x12443c184c48fd7 0xdfc1d54783886a))) (q (q (w 0x1cdc13c47ed85a6 0x1c8c39047378782 0xaf23f8c4a70fdf 0x2dc19f46e98dd2) (w 0xaf437485ed08be 0x9c205bc257086a 0x8e417c40398072 0x8c61aa823084e3)) (q (w 0xcfe1c1843f0985 0x17b611c834f0ebd 0x2ee05d80bf0435 0x114205fc4910579) (w 0xeca374c45502ee 0xab413c475f86a6 0xb8428347f38556 0x1fd605483368a0f))))))) (q (q (q (q (q (q (w 0xaf43fbc45907b5 0x31c27b47f9886a 0x17360aa85cc8ff7 0x16a23fec17f08ad) (w 0x8e435647ff8472 0x200604d84f68d5b 0xa5e11f829705e9 0x153414385ed04c1)) (q (w 0x12fc24784c284c3 0x8ec12985888a9b 0xd441b085888bdb 0xa043634589812e) (w 0x200e31283b5058e 0x201615482af08a1 0x16fa403c235050d 0x8d42f6855f092e))) (q (q (w 0x157e04782e10472 0x1cca215c42b07a1 0xf42404c35f069e 0x201c17a43d1896e) (w 0xa5614a84ae896f 0x201e11a82590bd9 0x1892301c1330c05 0xc32405c62f09c6)) (q (w 0x2342c4480d8186 0x120422280fa8b13 0x203e34f86290dee 0x204624a81bf0b7d) (w 0x38c36380b90999 0x10413f86c69027 0x1ae4257481581c6 0x10ba40bc5950d73)))) (q (q (q (w 0x43c25f82a5031e 0x4b4087c2190936 0x19cc40b418f8152 0xa9620c84890b96) (w 0x186a40bc089045d 0x18e4266481983da 0x205c152862c9037 0x8142ad48179032)) (q (w 0x156e0a387ab0e96 0x1ad420484cd0c51 0x7bc2fa46b58c4e 0x156e2ad8818903b) (w 0x116419e82b30719 0xbd4119855a8567 0x172c33982e10d5e 0x18b431380890912))) (q (q (w 0x17ca19ec22f102e 0x4c608e81310fba 0x1bb40d1875302c1 0x76c37b846b0452) (w 0x2402c814503ba 0xcdc05c80c90196 0x126c24383030262 0x22440c83a30c5e)) (q (w 0x184c11782e105e2 0x156e11481708263 0x207419e83810261 0x11ac0e1822a8263) (w 0x1f7622586c68ddb 0x189c11584810c52 0x76409c81470422 0x184c06286ed03b6))))) (q (q (q (q (w 0x205e31283770266 0x1b2425e81410ba9 0x175624d87ab03ba 0x2e4364c44b0c4d) (w 0x18a408d8139028e 0x11ac24081af03b6 0x207e11485b508ca 0x4e40a386c90c51)) (q (w 0x8ac06281db0902 0x1bdc40f86130dda 0xcc430f85d50422 0x2243128377102e) (w 0x2074317822f1032 0x4c6098833d1016 0xcf60a384130f21 0xc322eac4090f69))) (q (q (w 0x8643d546c984b2 0x202e1dc83c48f23 0x1bb42dac2290b69 0x1eac0ed86f708d6) (w 0x8c08d4817828e 0x5c4240822708ca 0x8a43d444658b5a 0x120411485108b5b)) (q (w 0x11962d684648a23 0x182a364c0c70d91 0x63a301c1370c06 0x1f0c30986070f56) (w 0x22440e862d031f 0xd5c1aa8381068e 0x1d400e47a98262 0x8a403981190342)))) (q (q (q (w 0xac13d810500ca 0x2402c81450cbe 0x4b419b80c90196 0x7630c860f0152) (w 0xae30380a9031d 0xbe4119881d003a 0xb8418182f10f52 0xe8c1a38377090e)) (q (w 0x1abc1ab83550702 0x7609884890b96 0x43a039c02b0c59 0xd7c03940758f22) (w 0x4c419d8347071a 0x2052039c81d003a 0x19bc2ab830d0172 0x2a424485c90ba6))) (q (q (w 0xab4303860305c2 0x207400e80730556 0x416099861280e7 0x12f430985ad0ded) (w 0x2e4316849b09c6 0x41417086e5061a 0xd841c682ad0c4a 0xd1c1bb807306c6)) (q (w 0x207400e81310676 0x41600e862480e7 0x4e4087c419078d 0x63e3d581dd0c4e) (w 0xfcc35a83b70959 0x85439a853d0962 0x944054818f041e 0x51c2ea41a1861a)))))) (q (q (q (q (q (w 0xe3611987170557 0x19bc26686290342 0x12242e585c90cd6 0xd8c198861f05c2) (w 0x20740398105018a 0x4c41b186070262 0xae60cf82b88343 0x76c31381390fb9)) (q (w 0x12b6271880f102e 0x58614682b902c1 0x138c37680df0959 0x4c41a383770c5a) (w 0x18b215cc0c50222 0xd1c30380a900ea 0xd140ab816080eb 0x38423480f10012))) (q (q (w 0x8ac05080ad03aa 0xa6c10886f7095a 0x12e434f86ed076a 0x3dc316849b09c6) (w 0x68406282b900ea 0x20740398111020a 0x74098834706ee 0x4b4309401d8c36)) (q (w 0x18bc0f6801c80e7 0xeb408e8336803b 0x8bc2e980890d7e 0x121c18182f10912) (w 0xda414640758746 0x1d0405c807481e3 0x181c03987f480eb 0xe6c1cf828c820b)))) (q (q (q (w 0x7403a881c8223 0x20643ed802a8263 0xd1c1ab83550c5a 0xae40e8131003a) (w 0xfe0ab8071007d 0x1d02038c01d0e81 0xe343a841318172 0x19bc17a830902c3)) (q (w 0xb842e585c90d5e 0x1b1c24481a184e6 0x14407480088537 0x14fc07181090016) (w 0xbe41b180890c0e 0x18a4407838d0c5a 0x1abc337830904ae 0xd1c17085cb0b92))) (q (q (w 0x184c09983970172 0x42215cc273018a 0xae4244410981d2 0xa6c31280710d8e) (w 0x186c00e802b103a 0x28c0588008803b 0xfe028803e8057 0x7631781ed0039)) (q (w 0xa4405d82a9050d 0x35c04983b10b82 0xf5c1f4407186fe 0x30c0f388070b7e) (w 0xc242618031055e 0x1abc337868305f2 0x172c2e4835f069e 0x17e4244822f0e82))))) (q (q (q (q (w 0x2ee00e82e10922 0x204206bc20302e1 0x86c25b41e78776 0x1c5c0c742038b12) (w 0x204c0f3418f8f56 0x106421080410356 0xddc26084e91006 0x18941c586130266)) (q (w 0x14ec33784a306fe 0x38a0d5c389070e 0x4220f3c0510196 0xe340d541098192) (w 0x2402c88130c52 0xd1c0c881e70212 0x16f425486070e6a 0xcc40c782050de2))) (q (q (w 0x4cc1bb848705c2 0x19cc33586250c26 0x19bc24885cb0a0e 0x12242e985570b92) (w 0x42600e837f0716 0x22405486e30c0d 0x23410141098212 0x164409408d812e)) (q (w 0xe342bf86290012 0x1b2404682f90c86 0x172c2e486af0cde 0x1894198861f05c2) (w 0x25e20b83c6811b 0x14dc3e1808d0911 0x4cc1c4838703ce 0xdfc312838b0c26)))) (q (q (q (w 0x426084862d003a 0x86c31480c30999 0xa1c17c823b071a 0x17241b086af0cde) (w 0xb84244822f0b96 0x9cc00e8389070e 0x181c004802d0d8e 0x22405480a1015a)) (q (w 0x741bf881d0212 0x31408241098c36 0x1d43a083570172 0x121c18182f10c4a) (w 0x4cc3ed861280eb 0x416084881d00ea 0x17414082d50be5 0x155c17980e30082))) (q (q (w 0x1d042e981a10172 0xcc430f80bb0912 0x41440e810900ea 0x14409880e28177) (w 0x1e3404641318a6e 0x184c337835103ce 0x12243ed85c90342 0x4c43e1801d05c2)) (q (w 0xcc430f80bb0c5a 0x42403a83a3020a 0x9cc0b0401d903a 0x19bc36382f90612) (w 0x12242e585c90d5e 0xe8c00e808905c2 0x186c084881d00ea 0x1d611d87c8803b))))))))) (q (q (q (q (q (q (q (q (w 0x23604580930435 0x2ee0ad840902c9 0x19ac35783b9052d 0x4260a387b4820b) (w 0x23c04d84f71011 0x72098c2f905ea 0xafc1f7401d83da 0x104427241338816)) (q (w 0x63e39d845482c3 0xc220d0c6ab0545 0x1c1c35f866500e2 0x1c8c0e3407185c2) (w 0x5fc10641ab8e42 0x129c0f8819b02ff 0xd5433086c10956 0xd40b3419b8922))) (q (q (w 0x11641db87248407 0xa462b482a2845f 0x99214bc40b0e25 0x3f40cd41438286) (w 0x1c1c33985ef0956 0x164c33286db0aea 0x1244170837f06aa 0x66e12887ce81fb)) (q (w 0x3ae0b8871f01d5 0x103428884450ecd 0x1c6214dc1590902 0x7431542a98566) (w 0xb8440d8720855f 0xac4129854e8567 0xafe10c85a48573 0x1a8a132c26502e1)))) (q (q (q (w 0x1d1c13242d5881a 0x5a40ce86f70f7a 0x184209826582ca 0x11ac2da4331828e) (w 0xcde0ee81db0dee 0x1faa1a2c7ef0955 0x1c840d5856d08b2 0xd461b181ab8832)) (q (w 0x108a1b0c333055d 0x6442498495084a 0x81413d8345012a 0x71a1c3c0a903ba) (w 0x133432443898e62 0x12342ec840b0cde 0x38c05c84eb0d3a 0x185c0f3800900b2))) (q (q (w 0xb841a28355026e 0x71423581dd040a 0x130430f80a903b6 0x1fa1c5c6630922) (w 0x81426d407f86aa 0x185c0f380090e12 0x1244054807f026e 0x187c0a281390cc6)) (q (w 0x4de15783610716 0xe2e2058445013d 0x1b742df86890551 0xf04154c59f0cde) (w 0xe2c32483b904ae 0x193420c809506be 0x18221c6c23905c2 0xd5428083870aa2))))) (q (q (q (q (w 0x1d2c1708239071a 0x6ec0ee827b040a 0xabc30f80a903b6 0xe363be8624870f) (w 0x9ec07583810c29 0xedc29f838b0cca 0x1e741e182410c6e 0x177c2b585a305ea)) (q (w 0x3dc17081c70a5a 0xe5e2a0857506aa 0x2430a812d03cd 0x76433281c50702) (w 0x12bc12082050a7e 0x1b542f082f705ea 0x11641e185a70ade 0x13e42a08575072e))) (q (q (w 0xe3431e863306aa 0xe1c09c8141028a 0xb8407b80a9026e 0x4de1b083bf055e) (w 0xd4611c83510c15 0x8e41aa82e10355 0x86a0d5c2e106a2 0xd4632e82870b9a)) (q (w 0xd8409b81ab0c3d 0x1640288008826f 0x1d2c1c5827a8357 0xd5c3f6436183ba) (w 0x4de09b862c870f 0x10441e780a70799 0x7743a582150c4e 0x51c313438d8152)))) (q (q (q (w 0x4dc157838d072f 0x29e0c680a6871b 0x1eac3a583cf079a 0x189c0c6c1470822) (w 0xed639583cc875b 0x13f412b83b707b9 0x59436e864902a2 0xdc402885670176)) (q (w 0xb84319860b0012 0xa6403c43bb8822 0x105c1e9824d00d6 0x8140c184af0372) (w 0x1d1c0048157006e 0x37c27e816902ca 0x104405680a101c2 0xd5417b86d50bc6))) (q (q (w 0x2b419986270776 0xbc41d680890142 0xabc09b838d05c2 0x772035c137072e) (w 0x13f203cc0a904f6 0x159c36e83dd076e 0xccc325835705ee 0x2405d865504ae)) (q (w 0x183c0c68089015a 0x5940a8819d00f2 0x51c2bf81ab02d2 0x1ac31d86510822) (w 0xcd415782e1026e 0x68432d406b855e 0xdfc170862904ae 0x167a05dc6250c3e)))))) (q (q (q (q (q (w 0x1ec41e083770d76 0x15cc25c8289082e 0xddc19b40df89c2 0x31433786170e32) (w 0xd1c39082b30ace 0xee412b84e101be 0x18cc324864d0472 0x4de0ed847105c2)) (q (w 0xd1c1ab80df0c21 0x113c1e040df85c2 0x15bc0d0c3a104f2 0x159c2b686dd0aaa) (w 0xee412b80df0e42 0x37e17082390c52 0x77410883370455 0x187a108c1db08d6))) (q (q (w 0x102c05d813701be 0x76c1998471057e 0x59402881328457 0x37c31e413382b2) (w 0x138409980bb026e 0x11c4199822b091a 0x1d2c0ed86f708d6 0x2ee15f830303ba)) (q (w 0x37e12b829105f1 0x4de1dc82570341 0x3840b2815b0011 0x4dc31440e18816) (w 0x15b436e85550ade 0xb8411c82f90ace 0x28407080890c3e 0x2b631380bb015a)))) (q (q (q (w 0x1c843f9800d0139 0x155c36a871904fa 0x31c2cf85a70cde 0x161c22583c50186) (w 0x8e417083b904ae 0x4e406a8629001b 0xa84217876c813b 0x38612f83c48177)) (q (w 0x1ac056809d0c3d 0xccc3124137855e 0x9361ab87c28457 0x1c8412fc6b10fd9) (w 0xfba126c2e1049a 0x14f40d184470406 0x11d40e1802502e2 0x8ac354824d03b2))) (q (q (w 0x12340a084a3003a 0x4dc30f83030816 0x4de157806b015a 0x187c157847d0139) (w 0xabc03580ad026e 0x18341c38648813b 0xdfc3b241378cae 0x123431286a9004a)) (q (w 0x1a0c2c681370816 0x11641db85670d5e 0x8e42c3861d05f2 0x187c251801d05c2) (w 0x18a209bc3330176 0x187c23e82e10b0e 0x22405481d5026e 0x2b40a08139013a))))) (q (q (q (q (w 0x1bfa04ec2af00d6 0x189a056c7ed0d42 0x51c132409d813a 0x10442bf81ab026f) (w 0xcd403582af013a 0x1e8c300406b855e 0x16c42b087070922 0x2761dc82a30b56)) (q (w 0x27412b87d50c75 0x8140dd86290772 0x37a04ec1dd03b6 0x187c06fc2e10472) (w 0xb8404e41d58c52 0x27404481d4813b 0x58a04ec62700d6 0x17d2101c159036a))) (q (q (w 0x1b2414382f9011a 0xd3c33782b10ad6 0xd142ec85df06be 0x8e417084910d3a) (w 0x774102861f0d22 0x10cc3c7827c849b 0x1f0409e84c5001e 0xd3c2918179076e)) (q (w 0x202434e83c106be 0x124420c810f038e 0x178c15886910472 0x1b5434185550ade) (w 0x8e417c85670ada 0xabc205871305c2 0x1ac12680890c3e 0x27420587130746)))) (q (q (q (w 0xaa204ec627055e 0x106404a83c106be 0x6ec31483b904ae 0xb840ee81db040a) (w 0x18a204ac2390746 0xbe42b6856f0bba 0x8e417080950112 0x15542d781a0812b)) (q (w 0x13342ba85790cd6 0x195406083b904ae 0xb8411c80950c02 0x139431740958c3e) (w 0x2540ddc40b0343 0x194c35984e4812b 0xabc00e809d012a 0x106439b409580d6))) (q (q (w 0x25419c409d85a6 0x256035830305e2 0x15b42b784190eb9 0x8e417c86d50bc6) (w 0x37c32a424d85c2 0x18f206fc24d0cb2 0x11f423d80df03aa 0x76c04487e9040a)) (q (w 0x37e157809508d6 0x13342ba86af0c85 0x18d42fd864f0182 0x76c06f808905c2) (w 0xabc04a846b08fa 0x342fe409580d6 0x1b240468286801b 0xd7c1a7866f0562))))))) (q (q (q (q (q (q (w 0xb8408786690b3e 0xb8400385f50472 0x982003c23900d6 0x1e8c17c808d04a6) (w 0xd7c33786d50d92 0x43c334859f0b4e 0xb8400680c10896 0xabc00381bb0472)) (q (w 0x1a44389400780d6 0x30422586550816 0x1ac15780070c02 0x1e1d180950272) (w 0xa1c404823f01c1 0x22c049808d09ee 0x189c003861e801b 0x1ac18182f10672))) (q (q (w 0x25614b8628800f 0x1ac2fa40df89ce 0x105c36581da8377 0x19ac17c83c10112) (w 0x15d409c83470d5e 0x3043d1844b0566 0x37c1dc82570376 0x8e415782e109ce)) (q (w 0x1ac18182f10672 0x5cc2294007800e 0x189c003861e81bf 0x13f439683cc800f) (w 0x51c20883bd0212 0xf34013872a83ab 0x19e43164027879e 0x17bc1ee81df0c5e)))) (q (q (q (w 0x1e8c2bc87070b5e 0xb842fa862904ae 0x63401383b70c3e 0x7540a3841102c2) (w 0x9c0ed416185e2 0x5820c6c46708d6 0x634246833909ce 0xbc40038411028e)) (q (w 0x1e03582af0606 0x1d6a0b0c2af065e 0x75624c81bf0f02 0x58a126c05305a9) (w 0x9437b87530346 0xa120b1c74b03ba 0x1eec3bd8289049e 0x7fc13383ed0346))) (q (q (w 0x1b320ffc05302b6 0x93e0ec81dd0386 0x3f4316426184f6 0x6ec0b080c10c4a) (w 0x19bc36e835081fb 0x12bc33a85d9051e 0x9961dc835505c2 0xdf4166825b0149)) (q (w 0x16540cd84b084cf 0xd8420c81590272 0x18a4317860704c2 0x48436d419b882a) (w 0x24074811884fb 0x19403481570222 0x6d4036807702ce 0x184c2f9822900be))))) (q (q (q (q (w 0x19608e81210252 0x77401681390019 0x99c13282050a6e 0xb840cd83b90832) (w 0x1943d080930116 0x244303808904c2 0x30420a83550c5e 0x1e5a006c62d0c4e)) (q (w 0xf041e1823f0482 0x71c25784590fce 0x15bc2f186270832 0xdf41bc856d0daa) (w 0xb841aa859305ee 0x584312800d0182 0xabc00381bb01fa 0x10540ff400d8c5a))) (q (q (w 0x62c12d828680cb 0x18a421a82a3020a 0x15d40168065011a 0x30433286270a6e) (w 0x17bc2d881dd028a 0x22404880710f86 0x105436b82e105e2 0x7fc004406586fe)) (q (w 0x181c314865f0e12 0x1b5c17883570f86 0x37c0854069882a 0x54c12d84170da2) (w 0x1fe4151854d0932 0x189c1dc8435057a 0xd4c1a480690f86 0x17bc2c9834706ae)))) (q (q (q (w 0x1c1c33585af0b76 0x30433285750af2 0x1894317837f00ca 0x5840dd800d0dae) (w 0x361578007082a 0x1d2c032c28309f9 0x422038c147067a 0x22e20a83bd00ca)) (q (w 0x24e21c815307b5 0x18b206fc41f0fc1 0x1941e740fd86aa 0x37c25782050e8e) (w 0x1b7440885e30126 0x159c36a837d06f2 0x8bc31482f70b26 0x3f4060862d0116))) (q (q (w 0x1c404485f50c4a 0x105403582e1065e 0x340a382af000e 0x1f0c385860680e3) (w 0x1c2c2f8408b86ae 0x41609281290f86 0x41436d837f0c5d 0x17d4312808b0182)) (q (w 0x14c02d805f065e 0x3403881370dae 0xabc1708007082a 0xbd2003c61b00d6) (w 0x1164086400d8c0a 0x106417a800d0daa 0x1ae1c0827c80b7 0x1e4c1e584330709)))))) (q (q (q (q (q (w 0x22e3ac82f480e3 0xb8439086390d91 0x43622484de8217 0x44636482590e19) (w 0x3ee221848101f5 0x1f5a006c2390019 0x133422585750d5e 0x5861dc823905c2)) (q (w 0x158417c81cf0789 0x137a0c5c6af0cd6 0xf3a0cdc11b0046 0x6ee0a4824708ce) (w 0x1d320e7c23900b5 0xb8439441ff87c2 0x18243388664845f 0x1f1c27b83f10f32))) (q (q (w 0x26e1a9808f0136 0x5a40b2819d02b9 0x155407780e282bb 0x13342ed85790112) (w 0x1e92077c25705c2 0x20c07680e905de 0x132c269812d022e 0xef411640e989a2)) (q (w 0x8fe11582ae845b 0x4443a487010261 0x7ac2fa411185c2 0x8fe11f80070483) (w 0x18b431781e1000d 0x69c28d41e1847e 0x524116815c834f 0x189c38b805a845b)))) (q (q (q (w 0x18b419a848b045a 0x32c064800900b2 0x2e40d383810c26 0x17d4316835505c2) (w 0x1c5c074879280b7 0x10407781110c52 0xcd407182d70c3e 0x1eb430380730be6)) (q (w 0xc0c17880890132 0x184c1aa80070396 0x65436f86d08193 0x181c0f4841f0842) (w 0x3a40a8845108aa 0x189c3c983e50866 0xb4c2ed8629039e 0x6f40e5830305e2))) (q (q (w 0x15b42dd85710a12 0xc3412886d50bc6 0xd5417b85670cde 0x184c06486fb05c2) (w 0x69c1c0837d06f2 0x191c32d40c9800e 0x1c0c09840ef85a6 0xdf41bc830700ea)) (q (w 0x14e4303411185c2 0x16343c986af01d2 0x44407783ab0c52 0xbc416981cf0c4e) (w 0xd540e582e10606 0x31430980c70186 0x17d402d80c90df6 0x784316823f000e))))) (q (q (q (q (w 0x16e00381eb055e 0x12443e8844f0a59 0x16341d5835505c2 0xbdc2b386af0d06) (w 0xada064c35505c2 0x2dc12b865b08b2 0x44621a837f01d3 0x166c1d880450255)) (q (w 0x15b435785550b1a 0x147c3e3821b05f2 0xd4c1a483f10bda 0x94c16982e106ae) (w 0x3261bf80c88257 0xf02098c1290f15 0x8e40b082b3094a 0x13342ba866b0772))) (q (q (w 0xccc2fa415185c2 0x1c0f582af02c3 0x69e208848c832b 0x30c3cc813b09ed) (w 0x544117877f01c2 0x15bc08582390772 0xb841aa87210ada 0x6543128007012a)) (q (w 0xabc2fa83350c3e 0x1fc317409580b6 0x254359848d08f6 0x742fa83350c3e) (w 0x65431282af00b6 0x18b400381cb0e7e 0xa04017827880b7 0x1a3c15740958136)))) (q (q (q (w 0xdfc34d409b80b6 0x26c157805b0946 0x1fb4179809481c3 0x155419a861f05a6) (w 0x26c337858b0af2 0x1c07086650bea 0x1c43144095855e 0x187c32182d30222)) (q (w 0x25417c8233066a 0x15e435785bb0bea 0xabc17086650aea 0x162a038c0e10136) (w 0x1fb405680e50abe 0x187c02082b907e2 0x1cc19a82d701c6 0x1f1c3d686070be6))) (q (q (w 0x26c17080890132 0x31c05c8007037a 0x1c406286130bea 0x4ac3f64095855e) (w 0x1abc337858d0e32 0x16dc22840ad8ace 0x1d421984170562 0x8cc1a487930796)) (q (w 0x2b417c82f70c86 0x9cc16981110c52 0x17d404a86fb05c2 0x1c406280c70186) (w 0x38404d82af000e 0xabc02d84a30d36 0x3a202dc00703d6 0x123c0454071886a)))))))) (q (q (q (q (q (q (q (w 0x22e357866b0316 0xe841bb84330975 0x22c2ba85ab0e32 0x11ec17083b90472) (w 0xb84088408b84ae 0x26e1b780f0812b 0x18ba056c7d9034d 0x25405686270116)) (q (w 0xa5c314800700b6 0x1b9c112408b80b6 0x17d204ac37f018a 0x17d2045c08b0df6) (w 0x7ac04580ad8456 0xb140fe408b800e 0xf92070c4470586 0x6a40d681af0682))) (q (q (w 0x97c17b40e5889a 0x38407240e985c2 0x9bc0d483e481c3 0xd5c07440e5889a) (w 0x1ecc04540e98132 0xb1402a81b881e3 0x3940b481330576 0x37434380cb0292)) (q (w 0x254309807301c2 0x181c26083a30606 0x50c3c98433077a 0x3a42008627077a) (w 0xfd417083350c3e 0xff437d40558116 0x22c02a8629012b 0x9c0b140558bea)))) (q (q (q (w 0x189c3148147077a 0xcd430f840107fa 0x1542ae40dd87ea 0xbc42fa80dd0c36) (w 0x15604583f50946 0x17c10f40dd83d6 0xc4416385f304c2 0xeac0988089023a)) (q (w 0xefc03485930db6 0x1994337858b05c2 0xa0c09b40e186fe 0x184a072c6270212) (w 0xefc070806900d6 0xfd406080e505c2 0xbc419c86290116 0x15406a83a30606))) (q (q (w 0x1d1a02ac0dd0c36 0xa0c1e783d30966 0x189c2468147026e 0x1541fe83f70c3e) (w 0x22c1fa80dd0c36 0x15434d80f080ab 0x1a3c24640558946 0x15604583f500aa)) (q (w 0x17d2034c3fd0c3d 0x11f4314808b012a 0xfdc045409580aa 0x37602a847d0c52) (w 0x14c044810501b5 0x4dc0ed804100be 0x145c0f5861b028e 0x18941bf86650afa))))) (q (q (q (q (w 0x189c034832f0376 0x18a404a80c101ba 0x11ac23d847d0c5e 0x15604583f500aa) (w 0x1752034c44507d5 0x18aa045c2470292 0x1a204ac0551032 0x1a624081710a7a)) (q (w 0x187c0f783310be9 0x2541ff84050c4e 0x15602a862b003a 0x1e7204ac2270ab5) (w 0xd0c17740db8e2a 0x100426e4085810a 0x38613d80ea81bb 0x2da072c2e70b09))) (q (q (w 0xff403840b787fa 0x3a611081d480e3 0x131a06dc3f701b5 0x86438440eb8802) (w 0xf240c4871c81e3 0x11c425f84770602 0x2cc0ee836d03b2 0xfe41d041058432)) (q (w 0x1ae05e806a8213 0x66205ec3ff0549 0x45a085c43b086a 0x8a4086411181da) (w 0xddc288410d873e 0x4ce37b824e8257 0x72209bc3fb0c6d 0x63c1d8413b85d6)))) (q (q (q (w 0x5461a3871a8287 0x58e24d85650cf9 0x5ce0be817308ad 0x1b0a0c4c19f02e1) (w 0xfb433786830866 0x2941d882510b16 0x37439940a586fe 0x62e185858105ce)) (q (w 0x1f920c7c5470485 0x4c09f419585d2 0x4de20281368333 0x18a20cfc4690601) (w 0x3ea0d4c61f07fa 0xd6c1d940fb872a 0x7e408941af859e 0x6e63e1861a8227))) (q (q (w 0x1c20ddc2d30c3d 0xd92038c0b708b6 0x96c34940b78ab2 0xba418641bd886e) (w 0x1a1c05787ac8393 0x72e309861b0be6 0x2e40c5c2530315 0x94c05b83aa8173)) (q (w 0xc3c16980dd05ce 0x47c06286270616 0x19ac3b980550946 0x1afc2e4866f0b96) (w 0x2e205bc4890ba6 0x72c23187ad0016 0x2bc31386130be6 0x172c33581270c36)))))) (q (q (q (q (q (w 0xeac1a385c90cde 0x181a005c5d30d7e 0x2a05cc61b020a 0x122405b80b905a6) (w 0x186a005c77303da 0x47c05581b90f56 0x92c1e880b48157 0x1d2c0f384770012)) (q (w 0x15fc3d5861303b6 0x2ac30d8147015e 0x1dcc08e805503da 0x15435b400b8016) (w 0xcac30f400b8016 0x2d606187fa8157 0xd1c119819f09bd 0x4241d982790866))) (q (q (w 0x8a431482d304ae 0x2bc099849b0a22 0x186c313862f0c26 0x1b742ab86bf03da) (w 0xddc24485c90ba6 0x2de005838106fe 0x241368687007d 0x12d4288810d0496)) (q (w 0x76c108813308d6 0x51c057857f0936 0x7b430d862f0c26 0xddc18180b7007f) (w 0x9cc005838106fe 0x13dc05a81c8816f 0x9e411e82370f32 0x1b7433782570b9a)))) (q (q (q (w 0x2e62e985570b92 0x2e409985110c51 0x189c30d8489015e 0x184c24d83a906ee) (w 0x2c1c080b703da 0xc174880c816f 0x9fc008804b0a1a 0xe12b85cd04f2)) (q (w 0xddc181803f016d 0x2c139838106fe 0x2ac005837f0c5e 0xc141ec400b903a) (w 0x441e3403f88be 0x1014055400f801e 0xfec31440118bea 0x2c0f780108097))) (q (q (w 0x46202861e8017 0x1892055c3ff0c4d 0x7bc2fa83270016 0x2de0c5830e8017) (w 0xdfc31480710c3d 0x100411c87748173 0x88c0a981fe8187 0x4ce02a86228213)) (q (w 0x18840a9c00b0c45 0x67e11c87568317 0x1efa0e4c3fd0fc5 0x18920e5c44304d2) (w 0xa1a0e7c61f0f0e 0x7431141d58696 0x1c61bf807083c3 0x37a0f3c407079d))))) (q (q (q (q (w 0xdd206fc4950926 0x171c18741e984ae 0x1bd20fcc66f03f6 0x91421841fb8042) (w 0x23e047880083fb 0x9520ffc2d30fa5 0x14d40d9421b8dba 0x8843ad416b82d6)) (q (w 0x3462dd80d0844b 0xce1ed803307b1 0x12aa113c39d0625 0x107c253422b869e) (w 0x8be02481b2845b 0xeaa11fc45b038d 0xc32121c2d306f2 0x1c040e4424588b6))) (q (q (w 0x32123c2e105ea 0x129c006c45b08b2 0x117423085048497 0xbd20e9c50303a6) (w 0x93e357866b0d5a 0x12ba129c2ad07d1 0x79a12ac20b0842 0x168c0cf41e7877a)) (q (w 0x343f842598bbe 0x1dac24b82bc801b 0x97e2a485450a52 0xf341e7829f03f5) (w 0xfdc3ab41498292 0x36436d41fb8832 0xb841aa806a81b3 0xce12f803280d7)))) (q (q (q (w 0x92a12fc6dd0d06 0x10c27b425984b2 0x1b3c2284043808e 0x99624f8778808f) (w 0x13643e581ad0ddd 0x10c39942678936 0x19ac339875c8087 0x106427f827084d3)) (q (w 0x9b633586af0472 0x6260fb81830311 0x5fa0a6c14d0855 0x1284034417f83e2) (w 0x1ebc26f406988da 0x93a0f8c48f08b2 0x22c00441f78472 0x51c008804b049a))) (q (q (w 0x7440c80ab0afe 0x51c1da4011903a 0x1d7a00ec3bd0556 0x44311408b859e) (w 0x93e31580118c42 0xc2a13ec491038d 0x94e06087a304a6 0x1332116c2930459)) (q (w 0x16a140c2e10d4a 0x19ac2bb42858802 0x31c2a142898d5e 0x50412640c784ba) (w 0x93613080e10056 0x1d212ec4c109d5 0xbf417b82e305ca 0x81409c851280eb))))))) (q (q (q (q (q (q (w 0xa3e20c81d903b6 0xeca131c08d04c5 0x1c62091c2d70246 0x1abc33782f504ea) (w 0xb841d5858d0b16 0x214041847884eb 0x1c3c0bf84aa8107 0xb241d840858922)) (q (w 0x996145826482ff 0x114422a817702d5 0xe6160803882d7 0x7d20bbc26b07e5) (w 0x6fe24c81bf0442 0x7d63a382ff03b9 0x824388845b0df1 0xd541d9858d0d5e))) (q (q (w 0x36606c85928517 0xbda132c39904c9 0x19400e429186aa 0x19620383bd0556) (w 0x442149c2bb05b9 0xa1431341118736 0x12c2142c61f0c46 0x1c8c125429782b2)) (q (w 0x1064200800c8497 0xa4e14e8292801b 0x10641b1824b0b31 0x1994018810a8497) (w 0xc61bf850b0fa2 0x42e02a867f0c59 0xaac1c8802109f9 0xef423e848d003a)))) (q (q (q (w 0x19cc1c4401d880e 0x12aa010c4190cd6 0x6140ee429988b2 0x73438d82050b2e) (w 0x7360598360830b 0x79c124857b03e9 0x9120f3c3bd079a 0x61401081c704ee)) (q (w 0x19bc0f386270802 0x1c6c2c6858b0ce6 0xce40e6860706ba 0x35418183a304e6) (w 0x7ac30d862d0182 0x94a0c2c40b0dae 0x16343d185d7005e 0x159c017c6af0cde))) (q (q (w 0x181c048810b093a 0x1b6c1bb829b049a 0x1ac1aa82e10c26 0x1e840c286970c3e) (w 0x18b406083d5090e 0x102c36b81eb0c36 0xce4101824c830b 0x4a430981cd0be6)) (q (w 0xe8c0c281210622 0x186c20580d50606 0xbc397418583d6 0xc440488371093a) (w 0xde414d824d0c0e 0xd5430980d906ee 0x9cc3e2869700d6 0x7ac30d80c107aa))))) (q (q (q (q (w 0x944119809c805f 0xe2c14b83b70a96 0xd7430380b304c2 0x100436b862d068e) (w 0x4ac07041cd8816 0xc442c686130756 0x73407585950242 0x187c19c82d30802)) (q (w 0x189c0348419005e 0x61409c81470282 0x7ac36b861b0c5a 0xc0c1d1840b090e) (w 0x4c42f9402f81aa 0x3ae017862e80d3 0x102c1de814900c9 0xbd400c803080cb))) (q (q (w 0x19bc341856b032a 0x17d200cc5d90bbe 0x4ae3108031865a 0x32417083550031) (w 0x181a00cc07f06fe 0x45c08e80730516 0x20c1c086130d0e 0x16c03282750c36)) (q (w 0x52426984d10996 0x189c1de87930f2a 0x1fc31782d3001a 0x102c23e82e10c3e) (w 0xd54251833505e2 0x3631180ad0256 0x18b202dc4010ffd 0x4ac00680738266)))) (q (q (q (w 0xc8c2fa400d8bea 0x9a2006c00d0107 0x9f2056c4190472 0x2da00cc3550032) (w 0x133a05bc381018a 0x186a062c4450e0a 0x1ae42a040c983b2 0x4ae1aa84190ce6)) (q (w 0x4620a4c4e104cd 0x382036c06d0452 0x19e036810700ce 0x41e1b180910a59) (w 0x9e208cc26b07d9 0x16e42a882cb100a 0x4ce0998620830b 0xce43ca84e700c9))) (q (q (w 0x65630d800d01aa 0x6560ca832f0c49 0x186c0ca831f0039 0x73618d8624832b) (w 0x11f420582850919 0x8143a24203865e 0x19ac056826d021e 0x1892056c4010472)) (q (w 0x18840e681950406 0x6561928624821f 0x31404f410f821e 0x7743a5873d042a) (w 0x124c33b409f8e26 0x3aa062c3790696 0x11f4205848d04ba 0xc0c19c810501d7)))))) (q (q (w 0x43c1d1800d01aa 0x4620e6c61b04e6 0x466205800902b6 0x2cc01584850671) (w 0x85610c84ea8407 0xe8c30d809f03ba 0x3c4004409f821e 0x59c01a84eb04d6)) (w 0x111c222801f07de 0x80c13081590346 0x3f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,59489890207579535826670932936966209552),(2,954848893111279751),(3,57180443811892),(5,139102516093015),(6,16711999512),(7,13134568226422339477509),(8,14363033721),(12,4686036000207494897749),(14,75264155698215246334853301),(15,349851151803665495878223556260338991341720),(16,15385147564608570753092),(17,16040902799),(18,9187550532977523703905),(19,70126147164364328548991125),(20,29319661241973535297241117),(21,99516339626118),(23,9408961000899189858329),(24,16711852056),(25,4259929638372505559577604535821159394741682248),(28,126457260597391),(30,9076870068535266394247),(31,108202919607636519708975187),(33,27203708975718360653381641),(35,1616852746614145104),(37,15436030057),(42,16979255381),(45,126037453485803870320500809),(50,9298280536465791942837),(51,42373645526096368687957773918254825617),(52,1585346240181927961),(53,4612122915425703157785),(54,77077212143019243320066193),(56,572013784035156041),(57,14362312789),(58,102762089251001896586608646),(60,815247201072816281),(61,62870636653085369849487502),(63,4686035998007800537161),(64,981886983952621719),(65,16711868440),(66,940872817863762157630843633692),(67,968373436358566035),(69,12986944723789791436832),(70,1842018978516606982),(71,1787975784867209222),(73,1612345848116297775),(74,140200551743647),(75,13135149190774270754852),(77,139103053660317),(78,309516445619338758067348619332),(79,636376444385286143849920626740),(82,4706091006520444807941596649881622),(83,138554371514557),(85,15301812329),(86,15385399777732575535177),(90,218258896773124),(91,881516674855447006409453199364),(92,1035937873981612119),(93,9408979025202096079020),(94,6678387956155306254428),(95,1720444885033345118),(97,15385147562959034818633),(98,4612172460519565484112),(99,31435871780660140451348487),(100,103366039601204),(104,8620331123931000117064836800168012),(107,75564874335436931207626906),(108,240188780772717486580921737238),(109,4058770141607484588068),(110,1603336998251765833),(111,563017580701925422),(112,9408654724793481027741),(114,3579078225700204052500),(116,572017632392921147),(117,76171514154725011098361881),(119,31133418946815949248544841),(120,139100368904339),(122,12987070831177568526409),(125,1148557008704381135),(126,138544975421525),(130,139102516584605),(131,37783433354946641343520793),(132,38387896273771601955954735),(133,1531277205459083284),(134,9408965512752537133215),(135,136904700592180),(136,77077101530108795473338518),(137,57430950143215849929097358),(140,9187550532426693492868),(145,1585320401322631185),(149,1032496702118143964188857081941),(152,1585320401322582033),(153,16980295892),(154,1153060604975915181),(155,126457259958377),(157,64381867651527906635710611),(161,33249297399070480161701920),(164,9408979025203304317148),(165,99517413433477),(166,9335083949869669720237),(167,2924887),(168,1585388571379441696),(169,139102583955577),(174,1044961568394117254),(176,16711950360),(177,1153061709319733421),(181,111225234156660445778657296),(183,17047216286),(185,1657381842846064677),(187,631419243840523382536120090759),(191,12986944728737727979552),(192,4686036001307274739750),(194,15348177515266009800772),(195,4612235505416387600413),(196,12819341489),(197,139102583201876),(198,74659729681894429093699748),(199,14315123807345938309124),(201,1657381842846081063),(202,16711852128),(204,1315106069726666765),(205,5172633493308243056721180897829014),(207,107598382910852910686052425),(208,136904768757886),(210,13208364209916567248966),(211,140754200477925),(212,15436677225),(213,10268852361),(215,12986944719391476154397),(220,139100904914972),(221,13422567505),(222,13208337187768913027151),(223,1878070867628875802),(224,12618036865012607426579),(227,1711436586065633372),(228,12101528030949210136644),(229,9408884439714182652111),(230,9187518966538781138996),(231,1008916275814711328),(233,37782326446705681499455508),(234,15053106167432971141196),(240,117655865196629),(241,13208337187768711561239),(243,623997043992432376838815654052),(244,31133418946813199529541654),(248,7261734061884462672133291944763462),(249,940872212773663045762414903324),(250,8560320691626506100900),(251,126034354072506568654004260),(252,68626588210679803741823939762308300822),(253,1603350193733673028),(254,9298226492168872698028),(255,12987070831176158806045),(256,1108009767241474203),(257,4706091024657911234433777757520021),(262,2250764014361342476316),(264,77380661434346622715986068),(265,139100905914525),(266,9482770491350049005725),(269,1860043277530161225),(271,7674633752569565028488),(274,210015244632123),(275,77078097766906256881344662),(277,14020088513048997437500),(278,1711436586065436741),(279,91881055736048252333793289),(280,54708505568571484302647369),(287,1711436584656273491),(288,1245237),(289,12986944727639021772873),(290,1540298698364862486),(291,31133234447846166000902212),(293,37782769240634789804089369),(295,16644751572),(298,1711436584051908637),(300,309517654655861357337215934537),(303,562167573879146006244288158957336105943112),(304,99517480542356),(305,252565763055637102942576877574),(306,9445881518899636953303),(307,9445881522749001416924),(312,12544240880419607224340),(317,103915996954781),(318,1711437685778587740),(320,31133049971391631775154196),(323,224306412503116),(324,126034354072502719557697556),(327,54710461045053681996439644),(328,12544348973407935283220),(329,1076483470271250573),(330,14020088496555383365692),(332,1711436584522055740),(345,31133566511758590756855830),(346,224854020571180),(351,1139510222534189209),(374,4685909893919564873760),(381,63140865368410444705342629295335899156),(392,85768416796697),(415,14093884496543895789647),(440,12544348966810663755796),(441,8265136760400524206236),(455,38084668604606074516504606),(471,12581116359116990316576),(495,38387195193903562189226006),(497,619042261483807790925434208406),(499,66497856833787026402869393),(513,206716307021897),(531,1531277205727518788),(532,9335097462319832735908),(534,2140056525022651785220),(562,77380661294707545067479190),(578,1044962122311327879),(590,227806659927586938473215590408),(612,38387453493361538668937248),(614,12618036865013211799574),(619,9445881521099733713007),(632,3121509),(633,16711360596),(634,213858904293420),(637,213861052039244),(647,3350797),(650,9335092949921092132998),(654,3547421),(657,3252517),(659,3350821),(660,216060075294796),(661,220458121805900),(663,222105241501740),(664,9445872513898734067869),(667,103366240927878),(669,222657145061452),(678,945862663279975253389777682526),(681,3449161),(683,3514697),(689,1896082519909613618),(695,3481957),(701,138554371571901),(705,125357748330601),(714,126035128867289459990429732),(716,102762421323924269040902169),(717,12101532540045925842952),(718,3579051200253008257049),(720,126034501659974905484714052),(721,3449189),(724,1032498818955718821412696924228),(726,77380661294709194334920854),(729,12987079838376621506589),(733,3481969),(737,224306882363473),(738,1139540462862303411),(743,77380661434351023514378446),(747,1585320400853245984),(749,31133234447846165530722324),(755,38387896273767753061204000),(756,1711437685778587708),(763,65976335400984),(764,4686036011203080994878),(814,12618036870511105556559),(819,114860497212369227316109380),(821,3416421),(822,33249445004552116728627268),(823,3383639),(825,3416445),(826,37782916796576829731733536),(828,1720444885033345086),(829,1153061708313116883),(832,31435650392701960785756168),(833,3383679),(834,3137917),(835,87421443301508),(837,37783433363966486458892368),(838,1148557009912430812),(842,16711753812),(843,8053751880),(844,141304358969468),(845,141303955308668),(851,13577348634285194215472),(852,141295700902008),(853,2941271),(855,3416405),(859,10268344392),(862,29319919527919614859722784),(863,3514721),(866,29319845709414273399390228),(871,3023207),(873,103366240968851),(874,3514709),(875,140204713124072),(876,4464580493531446640672),(878,3383655),(879,1711436584052023325),(880,1720444884831576111),(884,1657385142991847469),(885,257520848090832965900827885576),(889,130307698565256),(891,139100905971886),(892,37783433305410893599178784),(894,114861087508177387602190381),(899,3514711),(907,125357748035653),(909,1585320401322975264),(912,12544240884268099321929),(915,114860497212360430753120276),(919,15200680126069894455316),(921,217709342736460),(923,267426484283635819374929559620),(924,1711436584052219964),(926,116010624778388),(929,77380661366797577248817318),(931,124807187701924),(933,124806717800596),(935,13135149190774271000644),(938,122609975935006),(939,13134568226422474448964),(944,1878069770868924493),(945,13909417055807135875151),(948,1824027674583752780),(950,1148557009912430780),(951,13577366645385034596400),(952,138000857333908),(955,29319919527918515347783700),(956,77380661420849021262217422),(958,4612140935321771122724),(961,4686036001307274756156),(962,25233924169),(964,15089778950056423038980),(969,1121527164602982497),(972,1783478785128718412),(973,12544240884268099248148),(974,1603340847884836900),(975,29319919527921814218211350),(979,13023838211936606199833),(987,25233924197),(988,126035018141776923609833493),(992,4685878361574743728172),(994,13489864787),(998,846776246755074181),(1007,1531332181376016404),(1011,13134550210374361653293),(1017,12101532538946816909380),(1019,13208422760010325221414),(1022,13577272056596035665965),(1028,1783494178157273166),(1029,13134550211474074664996),(1038,1245305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720985,get4 s2720985 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720985 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x9840ec84450429 0x28c08c8338806b 0x3406a80b30162 0x28e08783a30c36) (w 0x14dc0ec84750909 0x4e43be862d0432 0x186c246810f013e 0xc54310840b08fa)) (q (w 0x1e4a08cc1cd0c46 0x3406a83bd003e 0x1234139810f0746 0x68e205847d0c36) (w 0x40c0a0844701ad 0x86425f81d70136 0x19b420b84190c5a 0x11b423a83b70866))) (q (q (w 0x188410180a30e2e 0xc5416984010232 0x102c0d186230c4e 0x186c00680d5039a) (w 0x26e139810f0746 0x5bc16180d307c5 0xd4269844d0056 0x11cc23a846d035a)) (q (w 0x6e43be862c806b 0x28c04f81d90272 0x43c1d18475006a 0x11f4246809b01ee) (w 0x7431386210816 0x188c139861b062a 0x7c0124035839a 0xe8c00680d5006a)))) (q (q (q (w 0x186c2468273021e 0x1e7a00fc40b08fa 0x192012c379069a 0x102c30d814703ce) (w 0x1884200824a806b 0xbc3118627062a 0xe8c25184eb006a 0x123400f8607021e)) (q (w 0xbe006840b08fa 0x304052815b0a29 0x7c18883150c46 0x1aa4316810f05a6) (w 0x186c2468487005e 0xbe006840b08fa 0xd5c04887170d89 0xbc19c8621003a))) (q (q (w 0x9cc1d180d505a6 0x7c303810f0622 0x3200ec00d0c36 0x43c25183a301d6) (w 0xbe00e861e803f 0x7c017831f0c45 0xbe18f802e803f 0x1a5c017801f00e5)) (q (w 0x340f5801d090e 0x7627d818e801b 0x7e05f86850bd1 0x1a2c2ec82d104bd) (w 0x10d420c83f7038e 0xca017c4910772 0xbc1ac83a5008e 0xfdc1dc80bf067e))))) (q (q (q (q (w 0xbe21a84190922 0x114422b84390365 0xbc342827c8067 0xd622d85e6805f) (w 0x186a023c0b30c35 0x7040214065851e 0x26e054861a8087 0x115204fc1c50c35)) (q (w 0x1c9a051c43d0dc2 0x402052c5710bca 0x2a61b180a50a3a 0x186a059c1410c35) (w 0x76c30d40bf83ae 0x35e0a5861a81a7 0x186a057c0af0c35 0x2c430d40eb83ba))) (q (q (w 0x286050861a8163 0x186a080c1450c35 0x83c30d41038386 0x4660a3861a821f) (w 0x186a0a0c2190c35 0x14c430d4145842e 0x52e13d861a828f 0x186a09ac1350c35)) (q (w 0x1d1c30d415b8dee 0x63e3a5861a82df 0x186a043c0870c35 0x8c430d41a38b52) (w 0x2f605e861a835b 0x186a070c0e10c35 0x63430d407980f2 0x6ce108861a831b)))) (q (q (q (w 0x186a0e0c2bf0c35 0x3c430d4105820a 0xae015861a81e3 0x186a0a6c14d0c35) (w 0x1cf430d41c38ee2 0x71e3e6861a838b 0x186a0e6c1f50c35 0x16c30d41d78da6)) (q (w 0x4ae095861a80b7 0x186a033c0670c35 0x3431f40ad815a 0xf9c07041d98c82) (w 0x63c1e741db8296 0x19c036814a83bb 0x1d5c27882fa80cf 0x1b7c00d842c80db))) (q (q (w 0x106433985950042 0x8602a862c8037 0x2020f3c1ef0c55 0x2061008313019a) (w 0xd541fe841904b1 0xbe1aa802f03eb 0x8060a0809b0191 0xc2209dc09f0275)) (q (w 0x96c33786dd034a 0x5220d2c37d086e 0xb2c228414988f6 0x13406780e28407) (w 0x28c0c987f6809b 0x172434186dd086a 0x12fa067c5d10b76 0x64e24784590e9e)))))) (q (q (q (q (q (w 0x9942e783730291 0x83e23f800d09c2 0x1884108c3250c55 0x25e04b84be842b) (w 0x71a0e2c1c50601 0x1fc01041c78202 0x85e249822a80ff 0x199a0cfc3f9033d)) (q (w 0x1dda10cc6af0ce6 0x11d40644035806a 0x28404f80d28457 0x13604d804c8143) (w 0x11642c5821b01bd 0x37e37c83b30cea 0x762064c4710191 0xddc1d7407180e2))) (q (q (w 0x8241ae84ae83b3 0x120c06682268437 0x8c60068628844f 0x9920dec3f70379) (w 0x61c010424b8906 0x1ae0358020830f 0x42200cc0190041 0x55406341098882)) (q (w 0x276200809c818f 0x76a033c12f00cd 0x12943dc4155825e 0x1c1dc82b3033e) (w 0x15d4335880b0502 0x841fc82e1099a 0x4641e740078472 0x70c08680e083b7)))) (q (q (q (w 0x202058c0b101ae 0x45c236846f0072 0xe74088819b0236 0x20609680cd0906) (w 0xf3206bc4370405 0xc2a086c3bd0812 0xa32088c30d055a 0x45e133836b06ce)) (q (w 0x46e0e381d70011 0x6c403e829300ed 0x1de21980230d4e 0xd5c25f82130c0d) (w 0x784310407d868e 0x75e0ba87fc8363 0x20420b822900f9 0xd5c1c7860701ae))) (q (q (w 0x73c04586d90676 0x126c09b83030982 0x184c30f82d30c52 0x2060e184d480fb) (w 0x189a045c0b300f1 0x70420b8119033e 0xd5c0dc8607097e 0x13408d41c3868e)) (q (w 0x47c2f981b90c0e 0x70c36c8123023a 0x172c33582d30936 0x13624485d30d7e) (w 0x17403b809b0101 0x47c2f981190c0e 0x48c3138377023a 0xd540d680f50db2))))) (q (q (q (q (w 0x121c02684ef0c5a 0x1afc24182d30c52 0x12242e885bb0ba6 0x532026c1370c3e) (w 0x5bc31380890fbe 0x514059805b01d6 0x70c08e819b012a 0x120c314849b00fa)) (q (w 0x1afc2e5866b0d5e 0x12242e885bb0ba6 0x13043aa81370c3e 0x1760268613019a) (w 0x8c01c867b044d 0x2840b680f3022a 0x46423285ad00f2 0x6b436c8627023a))) (q (q (w 0x13bc316824b06aa 0x184c3aa80cd00ba 0x187c0d882d3009a 0x4dc26084870c42) (w 0x8e40e862503da 0x7bc01cc31d0be9 0x8c243824f009b 0x17604580e08047)) (q (w 0x72413f822d0085 0x19bc12b82d3034a 0x1de1cc828c8087 0x7bc03ec3210be9) (w 0x8e0d880230103 0x85c399841f095d 0x12c011408b9012 0x19cc39c82908047)))) (q (q (q (w 0x6c2066c3550d5e 0x22070c61f080a 0x40c059815f02ee 0x3c40e081c70456) (w 0x3ce0a0809b0402 0xf3401384b301d5 0xf207ac3bd0232 0x2cc0048171088a)) (q (w 0x7040e3822b0206 0x50404d820101e2 0x15ec075403d8902 0xf341e78027053e) (w 0x4561de84090232 0x9c21480770365 0x102408c80f50396 0x40c05f4077877a))) (q (q (w 0x37408f838e81eb 0xeac39083b30fe6 0x181c169842706ae 0x130430f86270e2e) (w 0x1afc2ab86af0606 0x12242e5866b0ba6 0x1de19080770b06 0x8c0f6862d01e6)) (q (w 0xf403b40dd8c4a 0x374312802303da 0x86201ec81d0c5a 0xf340ed84170466) (w 0x189c1de84090232 0xd543c285cb0186 0x1dc040861e80ef 0x189401e81ed0046))))))) (q (q (q (q (q (q (w 0x1bca03bc073007b 0x7bc21885f500c2 0x4641e683cf053e 0x10340d880ab077a) (w 0x8c03b84a301c2 0x45a01ec03d03da 0xe4c24084e301f6 0x8c01e862d00ef)) (q (w 0x2ae05685ca8103 0x1222056c1150045 0x160c313861f0156 0x1dc04080ad0632) (w 0xf40f680230632 0x17d2008c6210022 0x9a011c7550242 0x3b4033402782de))) (q (q (w 0xc5c008403d8736 0x6dc03d4067903a 0x135403782bb012a 0x22037c77909b2) (w 0x184a027c04f00ae 0x132202bc607023e 0x1de1c182c9087e 0x1ee31080fd0c49)) (q (w 0x20612083230c55 0x16441c1837b01a1 0xd601a8239046a 0x1b12055c22502d5) (w 0xd616983b3006a 0x184c2f9806f0621 0x47409081290046 0x126c260847f001a)))) (q (q (q (w 0x15bc0cf402389c2 0x3342c6406f8ada 0x30e1378742815b 0x18ba068c1ab01c5) (w 0x5440a440dd8172 0x7a40fc83770b16 0x95c24d84e108f6 0x15427940e187fa)) (q (w 0x90431580810c46 0x38e040862280ab 0x18ac169802909e5 0x16ac0f140ed8482) (w 0x61c06685db08b2 0xd7410482570132 0xff42fa862d09e6 0x38c07681250462))) (q (q (w 0x187c303862b00aa 0x9cc2fb40558c4a 0x15407181eb0042 0x4c0bd878881db) (w 0x74c16b82d10b86 0x26401480e50152 0x18ac34a835d0412 0x4e07180ed00aa)) (q (w 0x3fc000851901cd 0x107c0cc813f0a56 0x95436f85230832 0x197404582170436) (w 0x147436a85750bc6 0x29408580cd03a6 0x82434a82e10132 0x47c315823106ba))))) (q (q (q (q (w 0x3b407180550026 0x18aa000c6250c0e 0x600081eb02c2 0x4e00680dd0c49) (w 0x25426b40298c46 0x4842db861308a2 0xb4c23d80e103f2 0xc4060849b04ae)) (q (w 0xdb43468163082e 0x189430f862d0352 0x3411880290d32 0x20431586230002) (w 0x84310862b0652 0xa32000c0810c46 0x844000402985b2 0x20431180210c42))) (q (q (w 0x6f436780d68003 0xc4315405587fa 0x74414c408b83d6 0x23c2ba80c70ce6) (w 0x95c05a85db061a 0x8d411d879905c2 0xff4170824701de 0x188411882d306aa)) (q (w 0x20431286230c3e 0x604580010c56 0x7ac31583350be9 0x7ac31581610002) (w 0x2061a582428003 0x22e31780670c45 0x16cc3b4817f0a75 0xa5413c408f835e)))) (q (q (q (w 0xa204ac2cf06b2 0x44322402985b6 0x2961ac81d48133 0x187a000c1ed0001) (w 0x31e310807f80fe 0xa32066c127011d 0xdbc1b48075054e 0x18b203ac02d068e)) (q (w 0x18aa06bc31702a6 0x5aa06bc0d7065a 0x894374852f019a 0x17243418435019e) (w 0x17442dd85d30d7e 0x35c2fa40cd85a6 0x1892067c62b03de 0x1b5c00940b98172))) (q (q (w 0xc5420883290c46 0x4e067862d064a 0x4ea067c16f0799 0x29c1e740d78002) (w 0x4c2518409021a 0x17fa053c0010232 0x11400e40dd903a 0x724001809504fe)) (q (w 0x1b743378257034a 0x155c35f808105a6 0x172c2e485d30ce6 0x4dc35b86290912) (w 0x189410280a70c56 0xc9c31180eb031e 0x2bc1958119062e 0x400982f1077e)))))) (q (q (q (q (q (w 0x914021400381ba 0x163c339866f0aa6 0x940ff858d0b16 0x79c001401d84ae) (w 0xf34124857a8007 0x4c25181dd031e 0xc5431140438002 0xa040c003008b)) (q (w 0x65400140318062 0x181c060801c812b 0x187c0d486290622 0xca40e68043008e) (w 0x3400981190822 0x404080310006 0x1640ae4003812a 0x3d40b840138012))) (q (q (w 0x59409a815702b6 0xc6000805102d2 0x71c0b2815902b5 0xc4004801300b2) (w 0x19e2018c0010142 0x18a405180cd010a 0x18b403d81150922 0x172c33982d30746)) (q (w 0x17442dd85c90d06 0x187c00184050912 0x33431440438002 0xc40e084090c0e) (w 0x187c20284890086 0x13b400081190642 0xc008808b0746 0xc631585f50c46)))) (q (q (q (w 0x5a40c186f3019d 0x7f4021c0010232 0x46403081db079a 0xfd4063804b077a) (w 0xc0c09981b10c5e 0x17d400080030022 0x18ac0f7862b0062 0x408780f48063)) (q (w 0x9e01380ea8097 0x9a02cc0030c41 0x772013c0010006 0x46402982830056) (w 0x1bcc10e40538002 0x77408183cd0506 0x46406980eb031e 0x104401340618002))) (q (q (w 0x15a013c0010232 0xec03c81710226 0x5940c4819d006e 0x4c02881690086) (w 0x46420880270142 0x4018811d001a 0x21c0278168806f 0x9c0a58339036a)) (q (w 0x400181190822 0xddc36e81f08077 0x1af40c4858b0df2 0x95c03d81690766) (w 0x144275802105c2 0x12343118133040a 0x9c0c680a10026 0xc08c84110646))))) (q (q (q (q (w 0x16400681a90462 0xe8c19a861f05a6 0xcd401b80010062 0x5c2009c5f50062) (w 0x5a40218165033a 0x408c804b00a6 0x8cc3d34037881e 0x572021c3d30e36)) (q (w 0x244002849d0082 0x181c03087c50182 0xc01b86230622 0x46406a8487001a) (w 0x1cc1aa84a30822 0xc40098059063e 0x50427540058002 0x12cc02140378002))) (q (q (w 0x181c275861f06ae 0xe8c26080370622 0x6340d3802700b2 0x400184110232) (w 0x10616980de806f 0x4842f9803b0c25 0x187c0c880410252 0x81406a83a30296)) (q (w 0x2b201dc001004e 0x181c30f871b0122 0xd5401d83550622 0x16424380370d52) (w 0x6340d38027040a 0x400184110232 0x4c01880050462 0x4e00080be800b)))) (q (q (q (w 0x11a013c00101d5 0x404f40318002 0xee000813c806f 0x502020c0010205) (w 0x40a340438002 0x12e000815a808f 0x6b2028c0010345 0x405e40538002)) (q (w 0x166000820c80af 0x702030c0010319 0x407840798002 0x21600081f28103) (w 0x192043c0010209 0x409540658002 0x16e000805a8117 0x2ba04ac0010135))) (q (q (w 0x4015409b8002 0x6e000801a8057 0x46204fc00102a9 0x406440a18002) (w 0x29e00081008147 0x172056c0010165 0x40e2405d8002 0x2c600080b0815f)) (q (w 0x93a000c0010079 0x189201ec629001a 0x7bc01c8005800a 0xe6002831b0c56) (w 0x187a059c003049d 0xe400280b3065e 0x2ce01c80b2817b 0x77c38385ef0cf1)))))))) (q (q (q (q (q (q (w 0x30431483df099a 0x188431182e10bea 0xccc0d384e70c5a 0x2cc006841100c2) (w 0xe405e82730142 0x1902001c003000a 0x68400240398132 0xe00180b30822)) (q (w 0x188c0f383170be9 0xd1c04b40058c42 0x1e402880a30272 0x18b433580950086) (w 0x1c5c24480530b96 0x189403e85830c3e 0x18ac00185f50c4e 0x3e40df4061800a))) (q (q (w 0x148429284f5011e 0x814025803b0322 0x1afc3cd801702fa 0x1abc0fb85a100a2) (w 0x14c2e585d30c5a 0x160c30f87170912 0xd5c2fa86270642 0x18400186250c0e)) (q (w 0x188c0f380050c56 0x240538026800b 0x98c13840178056 0x82c10382b48057) (w 0x61421a802a8097 0x19ac33687370daa 0x12fc0c984170b4e 0x8e422d8459091e)))) (q (q (q (w 0x18a401786208057 0xc006862d0c4e 0x18940028623062a 0x1160228004805f) (w 0x17aa028c0030c4d 0x224029c1390512 0x1314029801280c3 0xd41a3802b0b8a)) (q (w 0x1dc1768287011a 0xae21a82d30946 0x1da40a1822f0dd5 0x88c27a852f0a66) (w 0x106c20b802b0442 0xb4c21a866d083a 0x184009402b8772 0x12fc2e2854d0146))) (q (q (w 0x2aa009c347074e 0x16ac2dc85eb0126 0xac094801300b6 0xb4c21a866d082e) (w 0x187c0d487170772 0xc8c31486210bea 0x2040218017005a 0x114028831f001a)) (q (w 0xc002802f0c46 0xb4c2ce80828027 0x188430f87170c0e 0x188c18f80450026) (w 0x163128003000a 0x188403d82e101b1 0x128c002837f0182 0x18ac005862c8027))))) (q (q (q (q (w 0xae05680268017 0x84310800b0009 0xcac0dd402d800a 0x16ec3e085e903ae) (w 0x1d8c1a583590ce6 0x17e402b85cb0ba2 0x12441bf87b707fe 0x14431584190136)) (q (w 0xb400281e70bea 0x188400c8050805b 0x2e200cc005005a 0x6400680050652) (w 0xc0c0398620805b 0x59a017c02d000a 0x1fc3184035836a 0x17d419a807f00e2))) (q (q (w 0x6424380050026 0x16312802f005a 0xc0c0028327049d 0x6602680048027) (w 0x1400c831b0c55 0x4c2fa40198c46 0x4e0f78019090e 0x852016c3250009)) (q (w 0x4c00c80050042 0x1b7401f85628043 0x6042ec85df03ca 0x7e2f48783003e) (w 0x62009c0130c55 0xfdc21a8491003e 0xb4009401f8772 0x160b08004805b)))) (q (q (q (w 0x1640ba817901b5 0x10d408480e9020e 0xfdc1dc801f05c2 0x189c310803d0832) (w 0xc24880190606 0x4c0168021000a 0x25406b80d0800b 0x1d842c64013825a)) (q (w 0xac05d40198bae 0x55c01a401f8006 0x2b405381710012 0x5c2004c041006e) (w 0x5940b481570306 0x104004802702ba 0x27a004c00d00ca 0x41a38029043e))) (q (q (w 0x4bc02f84150012 0x6f435581108003 0x9e002862e8043 0xa631586b71039) (w 0x29411e85270075 0x10640de81fb0f3a 0x29c05880c28057 0x1a1c065822902b2)) (q (w 0x4e240801300ba 0x101411e800f0b35 0x18a4009881c801f 0x9cc07b80850056) (w 0x1dbc37e81970dba 0x16ec22884330ce6 0x184c20282d30ba2 0x174c2ab800f016e)))))) (q (q (q (q (q (w 0x19ac2e4866f0832 0x188c31384030b96 0x6a007c00300ce 0x1bf4007860706ba) (w 0x16ec3b78451032e 0x172c2e8866b0ce6 0x62c27784030832 0xe8c31186270016)) (q (w 0xe4014840505a6 0x14001802700ce 0xc9c40e400b8c56 0x1400580390c4a) (w 0x8fc1b8400b8c56 0x1e72007c6af0ce6 0x542d1806302f6 0x12bc054806d0bbe))) (q (q (w 0x1b741dc80930096 0x4e28784190e5e 0x2c17880110c55 0x1f9c257400b804e) (w 0x24c2b785e3010a 0x42c36e856d0daa 0x10641fb83b90e5e 0x42c680688023)) (q (w 0x3dc00880890116 0x184c316862707ee 0x18a4194862100d6 0x188c20a86d7001a) (w 0x18bc19a85f5063e 0x600180050016 0x163414381310025 0x24400780250032)))) (q (q (q (w 0x8400086070622 0x18b43e285f50182 0x188c36b862100f6 0xc7c20a8329066a) (w 0x189c31783f7090e 0x2c00686290c4a 0x382000c0050006 0x188c2fa83110182)) (q (w 0x18b418a832d010e 0x2c317800d0c52 0x2a007c0050c3e 0xcb40054011862a) (w 0x13340a7879c8027 0xc0405782df0272 0x2c00686290c4e 0x12434040158006))) (q (q (w 0x5cc01940198252 0x7e42cf85b70f3a 0x17cc02780090916 0x19423880370032) (w 0x4c2fa8015068e 0x14a43998535016a 0x2741198237047a 0x188c12b8055018a)) (q (w 0xee423d80310022 0xb4c006862907ee 0x3c31384190c3e 0x2c31786250002) (w 0x72004c003000a 0x2d400985f50622 0x27411b823d0e66 0x188c12b8055018a))))) (q (q (q (w 0x106400486070022 0x189c1fb83b9001e 0x187c169800d0c52 0xc312800b0002) (w 0x22403780748013 0x1db400f8017082e 0x18a40218081008e 0x126c313800b001a)) (q (w 0x3e00180050c5e 0x83c1ab81d90b31 0x17d4011800f0c0e 0x1a6c039862d0646) (w 0xb4c004862103ea 0x18a431380010c3e 0x1894005862f001a 0x1a000c003000a))) (q (w 0x188c310861f0182 0xc6c192832f0bea 0x189c31480010666 0x1800b001a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h32 h44 h56 h58 h59 h64 h91 h96 h108 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u84 := (R (R (R Z4019 u20 20) u32 32) u96 96)
  have u27 := (R (R (R Z4050 u32 32) u91 91) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2720985 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1493 85),(R u56 Z2659 56),Z3938⟩,⟨(R u65 Z443 65),(R Z1844 u44 44),(R u121 Z3036 121),(R u65 Z443 65)⟩,⟨Z697,(R Z2168 u122 122),Z3331,Z697⟩,⟨(R u85 Z1103 85),Z2389,Z3737,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u27 Z1566 27),(R u56 Z2768 56),(R (R Z4068 u32 32) u96 96)⟩,⟨Z488,(R u101 Z1938 101),(R u121 Z3144 121),Z488⟩,⟨Z784,(R u108 Z2258 108),Z3488,Z784⟩,⟨(R u85 Z1158 85),Z2429,Z3776,(R u85 Z1158 85)⟩⟩,⟨⟨Z141,Z1732,Z2824,Z4121⟩,⟨(R u27 Z522 27),(R u101 Z1997 101),Z3211,(R u27 Z522 27)⟩,⟨(R u84 Z920 84),(R u101 Z2317 101),Z3598,(R u84 Z920 84)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2562 u58 58),Z3835,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u84 Z187 84),(R Z1788 u33 33),(R u57 Z2928 57),(R u84 Z187 84)⟩,⟨(R u108 Z606 108),(R u57 Z2067 57),Z3291,(R u108 Z606 108)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2347,Z3668,(R (R u84 Z1036 84) u92 92)⟩,⟨(R u28 (R u27 Z1347 27) 28),Z2630,Z3877,(R u28 (R u27 Z1347 27) 28)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1519,(R u84 Z2677 84),Z3950⟩,⟨Z459,(R u101 Z1889 101),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z459⟩,⟨Z719,(R (R Z2191 u44 44) u59 59),Z3339,Z719⟩,⟨(R u85 Z1109 85),Z2399,Z3756,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1599,Z2796,(R (R Z4072 u32 32) u96 96)⟩,⟨Z497,(R u37 Z1959 37),(R (R Z3180 u58 58) u64 64),Z497⟩,⟨Z795,(R u108 Z2263 108),Z3517,Z795⟩,⟨(R u85 Z1168 85),Z2444,Z3784,(R u85 Z1168 85)⟩⟩,⟨⟨Z159,Z1755,Z2852,Z4134⟩,⟨Z539,Z2016,(R (R Z3236 u59 59) u64 64),Z539⟩,⟨(R u84 Z925 84),Z2330,Z3644,(R u84 Z925 84)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2586,Z3858,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨Z288,Z1808,(R u121 Z2937 121),Z288⟩,⟨Z645,(R u57 Z2080 57),(R (R Z3312 u96 96) u120 120),Z645⟩,⟨(R (R u84 Z1041 84) u92 92),Z2365,Z3708,(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R u27 Z1367 27) u59 59),Z2641,Z3881,(R (R u27 Z1367 27) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1533,(R u84 Z2688 84),Z3960⟩,⟨Z472,(R u37 Z1907 37),(R u57 Z3106 57),Z472⟩,⟨Z724,(R u108 Z2198 108),Z3412,Z724⟩,⟨Z1129,Z2411,Z3761,Z1129⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1604 u91 91) u96 96),(R (R Z2803 u117 117) u120 120),Z4103⟩,⟨Z502,(R u37 Z1971 37),Z3188,Z502⟩,⟨Z808,(R u108 Z2267 108),Z3525,Z808⟩,⟨Z1182,(R (R Z2460 u44 44) u64 64),Z3791,Z1182⟩⟩,⟨⟨(R u84 Z175 84),Z1765,(R (R u56 Z2880 56) u64 64),Z4146⟩,⟨Z551,(R u56 Z2025 56),Z3245,Z551⟩,⟨Z936,Z2336,Z3653,Z936⟩,⟨(R u28 Z1300 28),(R Z2592 u122 122),Z3862,(R u28 Z1300 28)⟩⟩,⟨⟨Z343,(R Z1814 u97 97),(R u121 Z2941 121),Z343⟩,⟨(R Z665 u69 69),Z2117,Z3317,(R Z665 u69 69)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2376,Z3715,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1449 21),Z2645,Z3896,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1545,(R u56 Z2764 56),Z3979⟩,⟨Z478,(R u101 Z1932 101),(R u57 Z3118 57),Z478⟩,⟨Z774,(R u108 Z2254 108),Z3446,Z774⟩,⟨(R u21 Z1142 21),Z2420,Z3769,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1726,(R u56 Z2813 56),Z4111⟩,⟨Z512,(R u101 Z1986 101),(R Z3205 u122 122),Z512⟩,⟨Z883,(R u108 Z2271 108),Z3569,Z883⟩,⟨(R (R Z1232 u96 96) u120 120),(R u57 Z2490 57),Z3827,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u84 Z181 84),Z1774,(R u57 Z2923 57),Z4167⟩,⟨(R u28 Z577 28),Z2044,Z3260,(R u28 Z577 28)⟩,⟨(R u84 Z969 84),Z2343,Z3661,(R u84 Z969 84)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z2615 u59 59),Z3873,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z401,(R Z1839 u44 44),(R (R u121 Z2945 121) u122 122),Z401⟩,⟨Z672,(R (R Z2141 u44 44) u58 58),Z3322,Z672⟩,⟨(R u21 Z1081 21),Z2383,Z3721,(R u21 Z1081 21)⟩,⟨(R u85 Z1481 85),Z2650,Z3929,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1496,Z2661,Z3940⟩,⟨(R u65 Z449 65),(R u108 Z1859 108),(R u121 Z3037 121),(R u65 Z449 65)⟩,⟨Z704,Z2170,Z3333,Z704⟩,⟨(R u85 Z1104 85),Z2390,Z3739,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u27 Z1571 27),Z2770,(R (R Z4069 u32 32) u96 96)⟩,⟨Z491,(R u101 Z1939 101),Z3158,Z491⟩,⟨Z786,(R u108 Z2259 108),Z3491,Z786⟩,⟨(R u85 Z1159 85),Z2435,Z3778,(R u85 Z1159 85)⟩⟩,⟨⟨Z150,(R Z1737 u33 33),Z2849,Z4122⟩,⟨(R u27 Z528 27),(R u101 Z1998 101),(R (R Z3232 u59 59) u64 64),(R u27 Z528 27)⟩,⟨(R u84 Z922 84),(R u101 Z2320 101),Z3613,(R u84 Z922 84)⟩,⟨(R u121 Z1268 121),(R Z2563 u58 58),Z3837,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1791 u33 33),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z270 u5 5)⟩,⟨(R Z612 u92 92),(R u57 Z2070 57),Z3293,(R Z612 u92 92)⟩,⟨(R (R u84 Z1037 84) u92 92),Z2348,Z3670,(R (R u84 Z1037 84) u92 92)⟩,⟨(R u28 (R u27 Z1349 27) 28),Z2632,Z3878,(R u28 (R u27 Z1349 27) 28)⟩⟩⟩,⟨⟨⟨Z35,Z1520,(R u84 Z2682 84),Z3952⟩,⟨Z463,(R u101 Z1895 101),(R u108 Z3095 108),Z463⟩,⟨Z720,(R (R Z2193 u44 44) u59 59),Z3341,Z720⟩,⟨(R u85 Z1110 85),Z2401,Z3758,(R u85 Z1110 85)⟩⟩,⟨⟨Z87,(R (R Z1600 u91 91) u96 96),Z2797,(R (R Z4076 u32 32) u96 96)⟩,⟨Z498,(R u37 Z1960 37),(R (R Z3181 u58 58) u64 64),Z498⟩,⟨(R Z798 u32 32),(R u108 Z2264 108),Z3519,(R Z798 u32 32)⟩,⟨(R u85 Z1169 85),(R (R Z2456 u44 44) u64 64),Z3786,(R u85 Z1169 85)⟩⟩,⟨⟨(R Z162 u20 20),Z1758,(R (R Z2855 u117 117) u120 120),Z4139⟩,⟨Z543,(R u56 Z2017 56),Z3239,Z543⟩,⟨Z926,Z2332,Z3645,Z926⟩,⟨Z1288,(R Z2588 u122 122),Z3859,Z1288⟩⟩,⟨⟨(R Z298 u69 69),Z1811,(R u121 Z2938 121),(R Z298 u69 69)⟩,⟨Z647,(R u121 Z2100 121),(R (R Z3314 u96 96) u120 120),Z647⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2369,Z3710,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u28 (R u27 Z1397 27) 28),Z2642,Z3882,(R u28 (R u27 Z1397 27) 28)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1536,(R u84 Z2689 84),(R (R Z3966 u32 32) u96 96)⟩,⟨Z474,(R u37 Z1910 37),(R u57 Z3111 57),Z474⟩,⟨Z771,Z2222,Z3415,Z771⟩,⟨(R u21 Z1130 21),Z2414,Z3762,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1712,Z2806,Z4105⟩,⟨Z504,(R u37 Z1972 37),Z3199,Z504⟩,⟨Z810,(R u108 Z2268 108),Z3545,Z810⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z2461 u44 44) u64 64),Z3816,(R (R Z1203 u20 20) u32 32)⟩⟩,⟨⟨(R u84 Z177 84),Z1770,(R (R u56 Z2881 56) u64 64),Z4147⟩,⟨Z556,(R u56 Z2028 56),Z3246,Z556⟩,⟨(R u27 Z954 27),Z2340,Z3654,(R u27 Z954 27)⟩,⟨(R Z1313 u58 58),(R Z2593 u122 122),Z3863,(R Z1313 u58 58)⟩⟩,⟨⟨Z346,Z1818,(R u121 Z2942 121),Z346⟩,⟨(R Z669 u69 69),Z2135,Z3318,(R Z669 u69 69)⟩,⟨(R u21 Z1077 21),Z2377,Z3716,(R u21 Z1077 21)⟩,⟨(R u21 Z1456 21),Z2646,(R (R Z3903 u32 32) u96 96),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1546,(R u56 Z2765 56),(R (R Z4035 u32 32) u96 96)⟩,⟨Z479,(R u101 Z1934 101),(R u121 Z3132 121),Z479⟩,⟨Z775,(R u108 Z2255 108),Z3447,Z775⟩,⟨(R u21 Z1144 21),Z2424,Z3773,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1727,(R u56 Z2814 56),Z4112⟩,⟨Z516,(R u101 Z1987 101),(R Z3206 u122 122),Z516⟩,⟨Z903,(R u37 Z2278 37),Z3578,Z903⟩,⟨Z1235,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3829,Z1235⟩⟩,⟨⟨(R u84 Z183 84),Z1782,(R u57 Z2924 57),(R u84 Z183 84)⟩,⟨(R Z587 u44 44),Z2050,Z3261,(R Z587 u44 44)⟩,⟨(R u84 Z972 84),Z2344,Z3663,(R u84 Z972 84)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2616 u59 59),Z3874,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z403,(R Z1840 u44 44),(R u121 Z3026 121),Z403⟩,⟨Z677,(R Z2142 u58 58),Z3325,Z677⟩,⟨(R u21 Z1082 21),Z2385,Z3722,(R u21 Z1082 21)⟩,⟨(R u85 Z1482 85),(R u56 Z2652 56),Z3932,(R u85 Z1482 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1500,(R u56 Z2664 56),Z3944⟩,⟨(R u65 Z450 65),Z1867,(R u121 Z3039 121),(R u65 Z450 65)⟩,⟨Z705,Z2181,Z3335,Z705⟩,⟨(R u85 Z1106 85),Z2392,Z3746,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u27 Z1572 27),Z2771,(R (R Z4070 u32 32) u96 96)⟩,⟨Z495,(R u101 Z1941 101),Z3166,Z495⟩,⟨Z790,(R u108 Z2261 108),Z3495,Z790⟩,⟨(R u85 Z1166 85),Z2437,Z3780,(R u85 Z1166 85)⟩⟩,⟨⟨Z154,Z1750,Z2850,Z4123⟩,⟨(R u27 Z531 27),(R u101 Z2000 101),(R (R Z3233 u59 59) u64 64),(R u27 Z531 27)⟩,⟨(R u84 Z923 84),Z2325,Z3620,(R u84 Z923 84)⟩,⟨(R u121 Z1271 121),(R Z2565 u58 58),Z3840,(R u121 Z1271 121)⟩⟩,⟨⟨Z284,Z1799,(R u121 Z2935 121),Z284⟩,⟨(R Z639 u5 5),(R u57 Z2074 57),Z3296,(R Z639 u5 5)⟩,⟨(R (R u84 Z1039 84) u92 92),Z2354,Z3680,(R (R u84 Z1039 84) u92 92)⟩,⟨(R u27 Z1352 27),Z2636,Z3879,(R u27 Z1352 27)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1521 u32 32),(R u84 Z2683 84),Z3954⟩,⟨Z466,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3100 u92 92) u122 122),Z466⟩,⟨Z722,(R (R Z2194 u44 44) u59 59),Z3352,Z722⟩,⟨(R u85 Z1111 85),Z2406,Z3759,(R u85 Z1111 85)⟩⟩,⟨⟨Z88,(R (R Z1601 u91 91) u96 96),Z2798,(R (R Z4077 u32 32) u96 96)⟩,⟨Z499,(R u37 Z1969 37),(R Z3183 u58 58),Z499⟩,⟨Z804,(R u108 Z2265 108),Z3521,Z804⟩,⟨(R u85 Z1170 85),(R (R Z2458 u44 44) u64 64),Z3787,(R u85 Z1170 85)⟩⟩,⟨⟨Z172,(R Z1760 u97 97),(R (R Z2856 u117 117) u120 120),Z4140⟩,⟨Z545,(R u56 Z2019 56),Z3241,Z545⟩,⟨Z927,Z2333,Z3651,Z927⟩,⟨Z1294,(R Z2589 u122 122),Z3860,Z1294⟩⟩,⟨⟨Z334,(R Z1812 u97 97),(R u121 Z2939 121),Z334⟩,⟨Z648,(R u121 Z2106 121),(R (R Z3315 u96 96) u120 120),Z648⟩,⟨(R u85 Z1062 85),Z2374,Z3712,(R u85 Z1062 85)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z2643,Z3883,(R u28 (R u27 Z1398 27) 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1543,(R u84 Z2693 84),Z3969⟩,⟨Z475,(R u37 Z1911 37),(R u57 Z3112 57),Z475⟩,⟨Z772,(R u108 Z2252 108),Z3433,Z772⟩,⟨(R u21 Z1131 21),Z2416,Z3763,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1723,(R u56 Z2811 56),Z4106⟩,⟨Z505,(R u37 Z1974 37),Z3200,Z505⟩,⟨Z814,(R u108 Z2269 108),Z3546,Z814⟩,⟨(R u84 Z1214 84),Z2485,Z3823,(R u84 Z1214 84)⟩⟩,⟨⟨Z178,Z1771,(R (R u56 Z2884 56) u64 64),Z4152⟩,⟨Z565,(R u56 Z2030 56),Z3258,Z565⟩,⟨(R u27 Z956 27),Z2341,Z3656,(R u27 Z956 27)⟩,⟨Z1331,Z2594,Z3866,Z1331⟩⟩,⟨⟨(R Z349 u69 69),Z1821,(R u121 Z2943 121),(R Z349 u69 69)⟩,⟨(R Z670 u69 69),(R (R Z2138 u44 44) u58 58),Z3319,(R Z670 u69 69)⟩,⟨(R u21 Z1078 21),Z2379,Z3718,(R u21 Z1078 21)⟩,⟨Z1470,Z2647,(R (R Z3925 u32 32) u96 96),Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z1550 u96 96),(R u56 Z2766 56),Z4039⟩,⟨Z480,(R u101 Z1935 101),(R u121 Z3138 121),Z480⟩,⟨Z777,(R u108 Z2256 108),Z3458,Z777⟩,⟨(R u85 Z1156 85),Z2427,Z3774,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1728,(R u56 Z2815 56),Z4113⟩,⟨Z519,(R u101 Z1995 101),(R Z3207 u122 122),Z519⟩,⟨(R (R Z904 u17 17) u20 20),(R u37 Z2290 37),Z3579,(R (R Z904 u17 17) u20 20)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u121 Z2516 121),Z3830,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R u84 Z184 84),Z1785,(R u57 Z2925 57),(R u84 Z184 84)⟩,⟨(R u108 Z600 108),(R Z2058 u120 120),Z3262,(R u108 Z600 108)⟩,⟨(R (R Z988 u81 81) u91 91),Z2345,Z3665,(R (R Z988 u81 81) u91 91)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2618 u59 59),Z3875,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z404,(R Z1842 u44 44),(R u121 Z3027 121),Z404⟩,⟨Z683,(R (R Z2143 u44 44) u58 58),Z3327,Z683⟩,⟨(R u21 Z1083 21),Z2387,Z3724,(R u21 Z1083 21)⟩,⟨(R u85 Z1487 85),(R u56 Z2653 56),Z3933,(R u85 Z1487 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1510,Z2675,(R (R Z3946 u32 32) u96 96)⟩,⟨Z455,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3052,Z455⟩,⟨Z718,Z2188,Z3337,Z718⟩,⟨(R u85 Z1107 85),Z2394,Z3752,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1595,(R Z2778 u53 53),(R (R Z4071 u32 32) u96 96)⟩,⟨Z496,Z1958,(R (R Z3179 u58 58) u64 64),Z496⟩,⟨Z792,(R u108 Z2262 108),Z3496,Z792⟩,⟨(R u85 Z1167 85),Z2439,Z3782,(R u85 Z1167 85)⟩⟩,⟨⟨Z156,Z1754,Z2851,Z4131⟩,⟨(R u27 Z532 27),Z2011,(R (R Z3234 u59 59) u64 64),(R u27 Z532 27)⟩,⟨(R u84 Z924 84),Z2329,Z3632,(R u84 Z924 84)⟩,⟨(R u121 Z1280 121),(R Z2567 u58 58),Z3854,(R u121 Z1280 121)⟩⟩,⟨⟨Z287,Z1801,(R u121 Z2936 121),Z287⟩,⟨(R Z644 u5 5),(R u57 Z2076 57),Z3302,(R Z644 u5 5)⟩,⟨(R (R u84 Z1040 84) u92 92),Z2358,Z3707,(R (R u84 Z1040 84) u92 92)⟩,⟨(R u27 Z1353 27),Z2639,Z3880,(R u27 Z1353 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1532,Z2687,Z3959⟩,⟨Z469,(R u37 Z1906 37),Z3105,Z469⟩,⟨Z723,(R (R Z2195 u44 44) u59 59),Z3380,Z723⟩,⟨(R u85 Z1112 85),Z2408,Z3760,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1602 u91 91) u96 96),(R (R Z2802 u117 117) u120 120),(R (R Z4078 u32 32) u96 96)⟩,⟨Z501,(R u37 Z1970 37),(R (R Z3184 u58 58) u64 64),Z501⟩,⟨Z805,(R u108 Z2266 108),Z3524,Z805⟩,⟨(R u85 Z1171 85),(R Z2459 u64 64),Z3789,(R u85 Z1171 85)⟩⟩,⟨⟨(R u84 Z173 84),(R Z1763 u97 97),(R u56 Z2862 56),Z4141⟩,⟨Z547,Z2022,Z3242,Z547⟩,⟨Z929,Z2335,Z3652,Z929⟩,⟨Z1296,(R Z2591 u122 122),Z3861,Z1296⟩⟩,⟨⟨Z335,(R Z1813 u97 97),(R u121 Z2940 121),Z335⟩,⟨Z650,(R Z2112 u97 97),(R (R Z3316 u96 96) u120 120),Z650⟩,⟨(R u85 Z1066 85),Z2375,Z3713,(R u85 Z1066 85)⟩,⟨(R u28 (R u27 Z1404 27) 28),Z2644,Z3885,(R u28 (R u27 Z1404 27) 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1544,Z2753,Z3972⟩,⟨Z477,(R u37 Z1913 37),(R u57 Z3117 57),Z477⟩,⟨Z773,(R u108 Z2253 108),Z3439,Z773⟩,⟨(R u21 Z1133 21),Z2418,Z3764,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1724,(R u56 Z2812 56),Z4107⟩,⟨Z507,Z1983,Z3204,Z507⟩,⟨Z816,(R u108 Z2270 108),Z3566,Z816⟩,⟨(R u84 Z1220 84),Z2488,Z3826,(R u84 Z1220 84)⟩⟩,⟨⟨(R u84 Z179 84),Z1773,(R (R u56 Z2885 56) u64 64),Z4153⟩,⟨Z566,(R u56 Z2031 56),Z3259,Z566⟩,⟨(R u84 Z968 84),Z2342,Z3658,(R u84 Z968 84)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2606,Z3868,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z400,Z1822,(R u121 Z2944 121),Z400⟩,⟨Z671,(R (R Z2140 u44 44) u58 58),Z3321,Z671⟩,⟨(R u21 Z1080 21),Z2382,Z3719,(R u21 Z1080 21)⟩,⟨(R u85 Z1475 85),(R u56 Z2648 56),Z3928,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,(R u56 Z2767 56),(R (R Z4067 u32 32) u96 96)⟩,⟨Z486,(R u101 Z1937 101),(R u121 Z3143 121),Z486⟩,⟨Z781,(R u108 Z2257 108),Z3475,Z781⟩,⟨(R u85 Z1157 85),Z2428,Z3775,(R u85 Z1157 85)⟩⟩,⟨⟨Z139,Z1729,Z2823,Z4117⟩,⟨Z521,(R u101 Z1996 101),(R Z3209 u122 122),Z521⟩,⟨(R (R Z906 u17 17) u20 20),Z2299,Z3591,(R (R Z906 u17 17) u20 20)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2541,Z3833,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1787 u33 33),(R u57 Z2926 57),(R u84 Z186 84)⟩,⟨(R u108 Z604 108),Z2064,Z3263,(R u108 Z604 108)⟩,⟨(R u84 Z1019 84),Z2346,Z3666,(R u84 Z1019 84)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z2619 u59 59),Z3876,(R u28 (R u27 Z1346 27) 28)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1843 u44 44),(R u121 Z3028 121),(R u1 Z411 1)⟩,⟨Z696,(R u108 Z2158 108),Z3328,Z696⟩,⟨(R u21 Z1085 21),Z2388,Z3735,(R u21 Z1085 21)⟩,⟨(R u85 Z1490 85),(R u56 Z2658 56),Z3937,(R u85 Z1490 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

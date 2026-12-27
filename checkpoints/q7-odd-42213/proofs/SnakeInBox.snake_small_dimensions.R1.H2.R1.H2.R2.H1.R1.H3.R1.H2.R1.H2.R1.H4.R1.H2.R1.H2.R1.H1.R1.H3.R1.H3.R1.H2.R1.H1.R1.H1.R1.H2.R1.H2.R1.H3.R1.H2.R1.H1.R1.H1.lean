import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2610518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473779) (lf 57349) (lf 57349)) (lf 1433773) (lf 1679557) (lf 132507192058031)) (node (node (lf 1384585) (lf 10603888670) (lf 1384585) (lf 1384585)) (lf 97318390276241) (lf 6375989319) (lf 2039929)) (node (node (lf 1212552) (lf 105565330604086) (lf 1212552) (lf 1212552)) (lf 12416622761) (lf 16846119067) (lf 17249050817)) (node (node (lf 1351843) (lf 16643981419) (lf 1351843) (lf 1351843)) (lf 69823350956079) (lf 9076870068535266164902) (lf 3506487))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (lf 11879686309) (lf 118211393151111) (lf 13577312605488242360368)) (node (node (lf 96217938927759) (lf 548899) (lf 96217938927759) (lf 96217938927759)) (lf 3959873587) (lf 14027448465) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845856923) (lf 139103053652125) (lf 3449251)) (node (lf 12148056197) (lf 140200686117047) (lf 15638257833) (lf 3342663))) (node (node (node (lf 13221798021) (lf 13087408144) (lf 13221798021) (lf 13221798021)) (lf 3154436111) (lf 745551) (lf 2023669)) (node (node (lf 1543675923) (lf 16644333688) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 6107619411) (lf 9445872513900345131228)) (node (node (lf 121508719730843) (lf 1925315) (lf 121508719730843) (lf 121508719730843)) (lf 68723570810925) (lf 2097360) (lf 3391773)) (node (lf 100616656707719) (lf 35738356260897) (lf 1941739) (lf 3227993))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 5167947789) (lf 16980582645)) (node (node (lf 12147925139) (lf 136350717116456) (lf 12147925139) (lf 12147925139)) (lf 1107989974287311026) (lf 135254360342726) (lf 1153061709118554302)) (node (node (lf 86441664369572614550798350) (lf 17046683732) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905971869) (lf 61029808365639) (lf 3195179)) (node (lf 10920940892388331929608) (lf 1153027620231151800) (lf 16980484269) (lf 3457383)))) (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (lf 1433763) (lf 1630279) (lf 131407143362735)) (node (node (lf 9887797121270329483268) (lf 131951999451166) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030833297) (lf 16040730831) (lf 141303956185273)) (node (node (lf 12349243528) (lf 117659958689846) (lf 12349243528) (lf 12349243528)) (lf 136902151184553) (lf 68725718605853) (lf 9482770506747171700928)) (node (node (lf 1351717) (lf 17046683755) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 62129454243881) (lf 3522875))) (node (node (node (lf 4630618117) (lf 3441023) (lf 4630618117) (lf 4630618117)) (lf 12684992677) (lf 13356277897) (lf 9445818464107210014928)) (node (node (lf 113811198828687) (lf 688163) (lf 113811198828687) (lf 113811198828687)) (lf 12148170899) (lf 16174948557) (lf 17114816731)) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 69825364451359) (lf 3522823)) (node (lf 56628003282983) (lf 105015911309471) (lf 2040041) (lf 3260747))) (node (node (node (lf 4764803079) (lf 15771762704) (lf 4764803079) (lf 4764803079)) (lf 91277957943850287122137102) (lf 1925325) (lf 2007219)) (node (node (lf 12013756563) (lf 17046986878) (lf 12013756563) (lf 12013756563)) (lf 9002839869819446395028) (lf 14698569875) (lf 9335178535360133824700)) (node (node (lf 990895282651873428) (lf 16644595832) (lf 990895282651873428) (lf 990895282651873428)) (lf 106115557187741) (lf 1892579) (lf 3293473)) (node (lf 127005338427527) (lf 1441187619047702560) (lf 1941613) (lf 3293533))) (node (node (node (lf 9731907719) (lf 126454307012636) (lf 9731907719) (lf 9731907719)) (lf 62126769446957) (lf 15906513101) (lf 16980549813)) (node (node (lf 12147925125) (lf 105565196386356) (lf 12147925125) (lf 12147925125)) (lf 106115288719541) (lf 16510542022) (lf 141304359002353)) (node (node (lf 104464276209806) (lf 131955757547606) (lf 104464276209806) (lf 104464276209806)) (lf 9298023808194401697948) (lf 13208364209916567371846) (lf 3326251)) (node (lf 97318121824393) (lf 1597507) (lf 69826572574823) (lf 3342701)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 12027736546106338197510) (lf 9372022478413690945710)) (node (node (lf 112711552966797) (lf 11274616867) (lf 112711552966797) (lf 112711552966797)) (lf 7084346957107568115856) (lf 16040714383) (lf 1121531563521933496)) (node (node (lf 50029859676187) (lf 131953610063926) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 12839352759550854397980) (lf 3227907)) (node (node (lf 10773132750418740527108) (lf 139654083887216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 69823216607263) (lf 16712016103) (lf 3408193))) (node (node (node (lf 10000343173) (lf 86871082516496) (lf 10000343173) (lf 10000343173)) (lf 15906349229) (lf 15637979273) (lf 9445818464106941382832)) (node (node (lf 82208726765350394861289480) (lf 15435874339) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 6863008549520194945170) (lf 1974481) (lf 1711436586065690716)) (node (node (lf 33537319477269) (lf 1597524) (lf 33537319477269) (lf 33537319477269)) (lf 68723570860061) (lf 69825364353055) (lf 3457297)) (node (lf 56628540203047) (lf 140200551833775) (lf 136905372803241) (lf 3375445))) (node (node (node (lf 79187223900077411688054791) (lf 139647641436176) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16040468655) (lf 1794243) (lf 2023603)) (node (node (lf 29139004465171) (lf 11274838056) (lf 29139004465171) (lf 29139004465171)) (lf 34638307581975) (lf 12544200348022960848916) (lf 69826438225983)) (node (node (lf 52229017165851) (lf 17047249022) (lf 52229017165851) (lf 52229017165851)) (lf 139100906021021) (lf 1099008067021586596) (lf 3211559)) (node (lf 8486322024707295297670) (lf 106115691421873) (lf 13429788191944845393964) (lf 3514795))) (node (node (node (lf 11342520455) (lf 138548935098396) (lf 11342520455) (lf 11342520455)) (lf 62126769446929) (lf 13758931085) (lf 16712130775)) (node (node (lf 47830836371475) (lf 117659824472116) (lf 47830836371475) (lf 47830836371475)) (lf 106115288719529) (lf 23086432342) (lf 141304358969537)) (node (node (lf 35736342749201) (lf 15435915366) (lf 35736342749201) (lf 35736342749201)) (lf 1564735) (lf 13208364209366475784230) (lf 3424565)) (node (lf 8560118009301034123428) (lf 811075) (lf 69826572574767) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 15503909063) (lf 62129722695729)) (node (node (lf 25840603766799) (lf 12214255651) (lf 25840603766799) (lf 25840603766799)) (lf 1466419) (lf 62127843418129) (lf 8523849851)) (node (node (lf 120407194837147) (lf 12885450816) (lf 120407194837147) (lf 120407194837147)) (lf 12685107355) (lf 139103053766813) (lf 3318163)) (node (lf 99517145063557) (lf 106115691405471) (lf 16175145191) (lf 3547567))) (node (node (node (lf 11074117765) (lf 98965710602256) (lf 11074117765) (lf 11074117765)) (lf 3288719399) (lf 127557309087880) (lf 1007667)) (node (node (lf 936845489248256140) (lf 1925283) (lf 936845489248256140) (lf 936845489248256140)) (lf 1387141674136125460) (lf 1728595) (lf 1711436585126035516)) (node (node (lf 85837127663781805736280084) (lf 15436636262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221912093) (lf 17181671632) (lf 3227927)) (node (lf 88859811120685952352403462) (lf 9371810785588751548590) (lf 893035) (lf 3359063))) (node (node (node (lf 11208351879) (lf 92369446043676) (lf 11208351879) (lf 11208351879)) (lf 12819226767) (lf 6241787981) (lf 1859795)) (node (node (lf 46732801122309) (lf 126455112319016) (lf 46732801122309) (lf 46732801122309)) (lf 1396149973036613654) (lf 5839052823) (lf 1720444884026638398)) (node (node (lf 52231030448159) (lf 1925204) (lf 52231030448159) (lf 52231030448159)) (lf 139101174472877) (lf 1099008067021340836) (lf 3424553)) (node (lf 26940786647049) (lf 141300197728441) (lf 139104396091597) (lf 3342691))) (node (node (node (lf 1122437) (lf 98966650126366) (lf 1122437) (lf 1122437)) (lf 106114751783057) (lf 8707854109071898083468) (lf 17114783927)) (node (node (lf 47832446984199) (lf 131953475846196) (lf 47832446984199) (lf 47832446984199)) (lf 136901614297257) (lf 104576584825608357357961242) (lf 17249050873)) (node (node (lf 303139) (lf 138553901154406) (lf 303139) (lf 303139)) (lf 35738356211759) (lf 9076870068535266394310) (lf 3359031)) (node (lf 8560118009301034107016) (lf 1859779) (lf 110621361578709332567638062) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3252619) (lf 155653) (lf 155653)) (lf 1417379) (lf 13758931077) (lf 132507191861423)) (node (node (lf 15944059559941) (lf 117658348077086) (lf 15944059559941) (lf 15944059559941)) (lf 132503030833321) (lf 7449731143) (lf 25233924200)) (node (node (lf 1507476) (lf 12214362166) (lf 1507476) (lf 1507476)) (lf 136901614280873) (lf 1126020867820241050) (lf 17249018097)) (node (node (lf 1368227) (lf 16644923512) (lf 1368227) (lf 1368227)) (lf 69823350956063) (lf 9076870067985174806694) (lf 3522871))) (node (node (node (lf 873787397950718084) (lf 3359103) (lf 873787397950718084) (lf 873787397950718084)) (lf 12685025453) (lf 127008023044231) (lf 13577312604388730732592)) (node (node (lf 113810124972175) (lf 1597475) (lf 113810124972175) (lf 113810124972175)) (lf 3691405331) (lf 16174948559) (lf 17114833147)) (node (node (lf 981886983952629915) (lf 12885778496) (lf 981886983952629915) (lf 981886983952629915)) (lf 9224227824150620029082) (lf 1135028616763637916) (lf 3514795)) (node (lf 6641602578041397330052) (lf 106115691307167) (lf 16712081641) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 9664364560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 12175328519692063703106) (lf 2056437)) (node (node (lf 82814444134824463330082835) (lf 16912449571) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 6936804533563976614036) (lf 5839151123) (lf 9445872513900345131196)) (node (node (lf 121506572181645) (lf 16107044931) (lf 121506572181645) (lf 121506572181645)) (lf 68723570810909) (lf 17181671632) (lf 3440925)) (node (lf 127005875314855) (lf 35738221944865) (lf 1958123) (lf 3391835))) (node (node (node (lf 22541129293831) (lf 13087506460) (lf 22541129293831) (lf 22541129293831)) (lf 62125695688745) (lf 7315628109) (lf 2040053)) (node (node (lf 99516339626131) (lf 138549740404776) (lf 99516339626131) (lf 99516339626131)) (lf 1107986675685277862) (lf 14430126278) (lf 1153061708850118846)) (node (node (lf 104464276209806) (lf 126458199326806) (lf 104464276209806) (lf 104464276209806)) (lf 139100905906333) (lf 61029808365607) (lf 3244331)) (node (lf 10920940892388331913224) (lf 1153027620231151792) (lf 15906480301) (lf 3539303)))) (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (lf 1532079) (lf 56630687948871) (lf 9372026984762366017742)) (node (node (lf 9887797121271134789636) (lf 136350046027806) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132504104607913) (lf 14027448463) (lf 1153058410315284712)) (node (node (lf 1269787) (lf 126456051843126) (lf 1269787) (lf 1269787)) (lf 16711688377) (lf 68725718556749) (lf 3162371)) (node (node (lf 29140078370853) (lf 17047576702) (lf 29140078370853) (lf 29140078370853)) (lf 34638307647519) (lf 66527500754985) (lf 3211583))) (node (node (node (lf 2483200005) (lf 3473791) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 15638077639) (lf 9445818464107210014896)) (node (node (lf 927837190414786694) (lf 1335380) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 14027432081) (lf 17114816699)) (node (node (lf 18143888236565) (lf 138551351017536) (lf 18143888236565) (lf 18143888236565)) (lf 68723839311931) (lf 69825364418639) (lf 3178761)) (node (lf 30239321546759) (lf 140200551866551) (lf 16712016041) (lf 3293515))) (node (node (node (lf 2617434119) (lf 131951059927056) (lf 2617434119) (lf 2617434119)) (lf 11879702695) (lf 1695939) (lf 2056439)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 9002857884217955877012) (lf 981902380672499858) (lf 9445872510601273245884)) (node (node (lf 990895282651873420) (lf 16912449603) (lf 990895282651873420) (lf 990895282651873420)) (lf 139101174472891) (lf 15906709669) (lf 3178789)) (node (lf 127005875298439) (lf 11806208975238779502624) (lf 68727060930637) (lf 3211615))) (node (node (node (lf 9731907719) (lf 15771861020) (lf 9731907719) (lf 9731907719)) (lf 35737416572945) (lf 14027432077) (lf 2007221)) (node (node (lf 99516339626117) (lf 12080144436) (lf 99516339626117) (lf 99516339626117)) (lf 101717107974313) (lf 135254360342726) (lf 17249067261)) (node (node (lf 12751986830) (lf 136353804124246) (lf 12751986830) (lf 12751986830)) (lf 9298023808194401632412) (lf 13208364209916567371814) (lf 3457327)) (node (lf 128105521160359) (lf 565315) (lf 62129856897103) (lf 3162479)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 14430101703) (lf 1974385)) (node (node (lf 918828891648401540) (lf 11275624488) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855301943827497320616) (lf 1071971074416623758) (lf 1153058410315186360)) (node (node (lf 10404224882845128286226) (lf 136351656640566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4228341787) (lf 12839492372788972978204) (lf 3252619)) (node (node (lf 99517413531813) (lf 138555109113976) (lf 99517413531813) (lf 99517413531813)) (lf 96111964126363120197550110) (lf 1908967) (lf 3440961))) (node (node (node (lf 11074084997) (lf 9663963152) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 127557309087940) (lf 9445818463007429755056)) (node (node (lf 82209907429036952849055752) (lf 15436374118) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1482805) (lf 1712273) (lf 1711436586065690684)) (node (node (lf 51129505521685) (lf 14362001475) (lf 51129505521685) (lf 51129505521685)) (lf 35738221977645) (lf 12913148743045081579550) (lf 3358995)) (node (lf 56628540137479) (lf 140200551833759) (lf 16175145129) (lf 3391829))) (node (node (node (lf 9597689991) (lf 86871887822876) (lf 9597689991) (lf 9597689991)) (lf 12819226791) (lf 1925339) (lf 2056419)) (node (node (lf 46732801122323) (lf 13087604776) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973036711974) (lf 1761367) (lf 1720444884832075870)) (node (node (lf 34636831121431) (lf 14362001492) (lf 34636831121431) (lf 34636831121431)) (lf 106115557138605) (lf 1062977070576468132) (lf 3227943)) (node (lf 1384489) (lf 106115691389105) (lf 16980517101) (lf 3195235))) (node (node (node (lf 9731907717) (lf 139648446742556) (lf 9731907717) (lf 9731907717)) (lf 106114751783081) (lf 15906611405) (lf 16712130743)) (node (node (lf 47832446984211) (lf 126455917625396) (lf 47832446984211) (lf 47832446984211)) (lf 12953526455) (lf 1794139) (lf 17249067249)) (node (node (lf 35736342732817) (lf 15772467302) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244535) (lf 128108608413863) (lf 3473717)) (node (lf 8560081976655523119240) (lf 1614019) (lf 69826438291535) (lf 3375473)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 14430036103) (lf 13577312605488510992464)) (node (node (lf 43433863667727) (lf 12215148598) (lf 43433863667727) (lf 43433863667727)) (lf 3691421747) (lf 1513254010252525584) (lf 8389615707)) (node (node (lf 102814874558611) (lf 13087801408) (lf 102814874558611) (lf 102814874558611)) (lf 12819325083) (lf 16980353229) (lf 3326211)) (node (lf 12148088997) (lf 140200686117051) (lf 132506789404841) (lf 3178821))) (node (node (node (lf 13221601413) (lf 100065222246416) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 127557309071496) (lf 811059)) (node (node (lf 936845489248256136) (lf 16107044899) (lf 936845489248256136) (lf 936845489248256136)) (lf 1387137825643986964) (lf 5839167571) (lf 141304224768221)) (node (node (lf 85837127663781805736230924) (lf 876611) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311917) (lf 1802448) (lf 3277079)) (node (lf 100617059377319) (lf 9371810785588751483038) (lf 909419) (lf 3424599))) (node (node (node (lf 13355835527) (lf 98966515908636) (lf 13355835527) (lf 13355835527)) (lf 16040583343) (lf 7315529805) (lf 1859763)) (node (node (lf 10182836931262867980292) (lf 11275165736) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 105015777091751) (lf 52232641470487) (lf 1153061709118619886)) (node (node (lf 17044242358287) (lf 16107044948) (lf 17044242358287) (lf 17044242358287)) (lf 139101174472861) (lf 1892455) (lf 3457321)) (node (lf 10920688686960707141640) (lf 141300197695665) (lf 139104396091565) (lf 3359079))) (node (node (node (lf 11342520453) (lf 100066161770526) (lf 11342520453) (lf 11342520453)) (lf 132504104607919) (lf 1695823) (lf 16577781975)) (node (node (lf 10256777031044682629126) (lf 136351522422836) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711622839) (lf 16846135515) (lf 141304224751809)) (node (node (lf 319523) (lf 139653412798566) (lf 319523) (lf 319523)) (lf 35738356211743) (lf 9076870068535266394278) (lf 3408183)) (node (lf 385069) (lf 1613893) (lf 110621361574202983892762670) (lf 3539313))))) (node (node (node (node (node (lf 286725) (lf 3375481) (lf 286725) (lf 286725)) (lf 1532077) (lf 1613957) (lf 140203773452495)) (node (node (lf 24740957921293) (lf 126454441230366) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 7449862223) (lf 141303956299961)) (node (node (lf 12349243528) (lf 13087719478) (lf 12349243528) (lf 12349243528)) (lf 16711622837) (lf 1810525) (lf 17249018049)) (node (node (lf 1466531) (lf 16912449643) (lf 1466531) (lf 1466531)) (lf 34638576148511) (lf 1908841) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 11879686285) (lf 8486466157489704943750) (lf 141303419363565)) (node (node (lf 96217938911367) (lf 1335363) (lf 96217938911367) (lf 96217938911367)) (lf 12282405043) (lf 14027448465) (lf 16980599003)) (node (node (lf 981886983818403986) (lf 15772155968) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 69825364451415) (lf 3547567)) (node (lf 1368103) (lf 140200686117039) (lf 1974505) (lf 3195211))) (node (node (node (lf 1105927) (lf 117657408552976) (lf 1105927) (lf 1105927)) (lf 4228243471) (lf 1695949) (lf 2007267)) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (lf 9002857885867424759972) (lf 14698602707) (lf 9445872513900345000124)) (node (node (lf 846763051944411276) (lf 16107724912) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570745373) (lf 1859683) (lf 3490077)) (node (lf 127004935774343) (lf 11806208975238779502624) (lf 1925347) (lf 3178845))) (node (node (node (lf 22541129293829) (lf 10469670940) (lf 22541129293829) (lf 22541129293829)) (lf 62126769446959) (lf 14027432133) (lf 16712114357)) (node (node (lf 10537312389) (lf 139649252048936) (lf 10537312389) (lf 10537312389)) (lf 1107989974287311014) (lf 16510542034) (lf 1148555360443678910)) (node (node (lf 10671571086) (lf 14362173526) (lf 10671571086) (lf 10671571086)) (lf 7084401006900703232156) (lf 56631493189671) (lf 3260715)) (node (lf 128104447402149) (lf 1153027620231119024) (lf 9298240007368015970476) (lf 3178861)))) (node (node (node (node (lf 548883) (lf 3473785) (lf 548883) (lf 548883)) (lf 1925295) (lf 56630687883271) (lf 8855513644349823500462)) (node (node (lf 112710479126669) (lf 138549069316126) (lf 112710479126669) (lf 112710479126669)) (lf 132503030800529) (lf 16040714439) (lf 9445854497302812360888)) (node (node (lf 17044376608787) (lf 12214689846) (lf 17044376608787) (lf 17044376608787)) (lf 16711622825) (lf 68725718556701) (lf 3187075)) (node (node (lf 29139809902597) (lf 136355548954736) (lf 29139809902597) (lf 29139809902597)) (lf 69823216672815) (lf 66528037642281) (lf 3277119))) (node (node (node (lf 4630814725) (lf 3539327) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 14027382921) (lf 8892402629997261095088)) (node (node (lf 927837191354310790) (lf 14362001443) (lf 927837191354310790) (lf 927837191354310790)) (lf 12282388627) (lf 16174948557) (lf 9372081034554964132026)) (node (node (lf 51129505521691) (lf 139650862661696) (lf 51129505521691) (lf 51129505521691)) (lf 33539064504349) (lf 52232641437727) (lf 3178765)) (node (lf 56628540153895) (lf 140200551866527) (lf 1908905) (lf 3342667))) (node (node (node (lf 4764917767) (lf 136349106503696) (lf 4764917767) (lf 4764917767)) (lf 12819243183) (lf 1794255) (lf 2023651)) (node (node (lf 945853788618653843) (lf 100066832859176) (lf 945853788618653843) (lf 945853788618653843)) (lf 9002857885867424645268) (lf 6241820755) (lf 2089087)) (node (node (lf 990895282651824268) (lf 16913031292) (lf 990895282651824268) (lf 990895282651824268)) (lf 103916399665309) (lf 15906414757) (lf 3227941)) (node (lf 6715398561535624495238) (lf 1441187619047604256) (lf 68727060930605) (lf 3293535))) (node (node (node (lf 11342520455) (lf 131951865233436) (lf 11342520455) (lf 11342520455)) (lf 62126769446953) (lf 14832738501) (lf 17114800375)) (node (node (lf 810733704834072708) (lf 13087703092) (lf 810733704834072708) (lf 810733704834072708)) (lf 12416639157) (lf 8120885333) (lf 141304358969585)) (node (node (lf 18144022470673) (lf 138552827412566) (lf 18144022470673) (lf 18144022470673)) (lf 9298010295745849426076) (lf 13208337187768711561254) (lf 3375413)) (node (lf 101716705222821) (lf 581699) (lf 62129856897071) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 15503843527) (lf 62129856946225)) (node (node (lf 918828892453732493) (lf 12080021539) (lf 918828892453732493) (lf 918828892453732493)) (lf 8855234388183685070992) (lf 1712209) (lf 1153058410180968632)) (node (node (lf 87421711769747) (lf 138550679928886) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665754) (lf 16980353243) (lf 3260675)) (node (node (lf 95119098552453) (lf 139654620758136) (lf 95119098552453) (lf 95119098552453)) (lf 96114251522628260181950494) (lf 15638257833) (lf 3473729))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 114362498449544) (lf 1007715)) (node (node (lf 114908697059465) (lf 1925155) (lf 114908697059465) (lf 114908697059465)) (lf 33538661720085) (lf 16174948497) (lf 1711436586065559612)) (node (node (lf 51131384602653) (lf 14362894422) (lf 51131384602653) (lf 51131384602653)) (lf 35738221977629) (lf 12913288357382577569822) (lf 3178773)) (node (lf 88858040197222780681601030) (lf 140200551768223) (lf 16712016041) (lf 3490133))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 1053962173398220994) (lf 2056403)) (node (node (lf 29139004465157) (lf 11274977320) (lf 29139004465157) (lf 29139004465157)) (lf 1396149973036711958) (lf 6376054855) (lf 1720444884832075838)) (node (node (lf 52229017165847) (lf 15435874388) (lf 52229017165847) (lf 52229017165847)) (lf 139101174472885) (lf 1099005867595432100) (lf 3309863)) (node (lf 26940786663461) (lf 141300197744825) (lf 16175177933) (lf 3228003))) (node (node (node (lf 9731907717) (lf 10940039198) (lf 9731907717) (lf 9731907717)) (lf 97318524493969) (lf 14832738445) (lf 17114783975)) (node (node (lf 30238650327047) (lf 12080472116) (lf 30238650327047) (lf 30238650327047)) (lf 136902151184567) (lf 6376104027) (lf 17249067201)) (node (node (lf 1297054836638056464) (lf 131956831289446) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 35738356244511) (lf 127008828350631) (lf 3506485)) (node (lf 8560118005452542083208) (lf 1630403) (lf 69826438291503) (lf 3441009)))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 15503777927) (lf 13577312605488510992432)) (node (node (lf 87420906365063) (lf 12885426211) (lf 87420906365063) (lf 87420906365063)) (lf 3959857203) (lf 1712335) (lf 8389615675)) (node (node (lf 120407060603027) (lf 12885590080) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 14832738461) (lf 3350935)) (node (lf 11342749829) (lf 106115691372719) (lf 16712016103) (lf 3211591))) (node (node (node (lf 11074183301) (lf 105562780467216) (lf 11074183301) (lf 11074183301)) (lf 7449485359) (lf 647245) (lf 679987)) (node (node (lf 936845489248239752) (lf 16107462768) (lf 936845489248239752) (lf 936845489248239752)) (lf 1387141674136010772) (lf 6107603027) (lf 141304224653533)) (node (node (lf 121506572230805) (lf 1925187) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311901) (lf 2097372) (lf 3293463)) (node (lf 96218610196615) (lf 1581121) (lf 876643) (lf 3490135))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 16040452239) (lf 6241755205) (lf 1728691)) (node (node (lf 10182981046450943836164) (lf 15771959336) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 855785096552530086) (lf 52232641372183) (lf 9445881521099734106302)) (node (node (lf 52228882915351) (lf 16643981396) (lf 52228882915351) (lf 52228882915351)) (lf 103915996946589) (lf 57731273482279) (lf 3522857)) (node (lf 10920940892388331929636) (lf 869299194305118384) (lf 132507057627309) (lf 3408231))) (node (node (node (lf 11342585993) (lf 105563719991326) (lf 11342585993) (lf 11342585993)) (lf 132503030849681) (lf 5436465223) (lf 16577781943)) (node (node (lf 12416360585) (lf 138550545711156) (lf 12416360585) (lf 12416360585)) (lf 12953526453) (lf 14832853147) (lf 17249050865)) (node (node (lf 417827) (lf 16107044971) (lf 417827) (lf 417827)) (lf 69823350956087) (lf 8781695141208057757862) (lf 3424567)) (node (lf 385059) (lf 46734412128261) (lf 140203907735783) (lf 3359091))))) (node (node (node (node (node (lf 548869) (lf 3408249) (lf 548869) (lf 548869)) (lf 1925293) (lf 13758931077) (lf 140203773452463)) (node (node (lf 42333143965709) (lf 15771877406) (lf 42333143965709) (lf 42333143965709)) (lf 132504104607917) (lf 14027448519) (lf 141303956283577)) (node (node (lf 1507464) (lf 12214501430) (lf 1507464) (lf 1507464)) (lf 12953526441) (lf 68725718605909) (lf 17248952513)) (node (node (lf 1859747) (lf 16913358972) (lf 1859747) (lf 1859747)) (lf 69823216705591) (lf 66528037642343) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (lf 15906250925) (lf 14027382981) (lf 141303419347121)) (node (node (lf 113810124955783) (lf 1597603) (lf 113810124955783) (lf 113810124955783)) (lf 12550840499) (lf 1712333) (lf 16980598971)) (node (node (lf 981886983952621714) (lf 131954281152576) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026805) (lf 52232909938719) (lf 3383707)) (node (lf 30239724216359) (lf 140200686117023) (lf 16175145129) (lf 3244363))) (node (node (node (lf 1543577607) (lf 126453501706256) (lf 1543577607) (lf 1543577607)) (lf 7449600047) (lf 1679555) (lf 2007251)) (node (node (lf 14161191059) (lf 17046683683) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759956) (lf 14430134419) (lf 9445872513899808129212)) (node (node (lf 990878240020267148) (lf 16643981379) (lf 990878240020267148) (lf 990878240020267148)) (lf 106115557187765) (lf 13060772241828601151522) (lf 3359007)) (node (lf 127005875364007) (lf 1441187619047702576) (lf 2056427) (lf 3277149))) (node (node (node (lf 1188959098322862084) (lf 117658213859356) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 35737416605737) (lf 14832771277) (lf 2072821)) (node (node (lf 12147990677) (lf 100067638165556) (lf 12147990677) (lf 12147990677)) (lf 1107989974220161190) (lf 135254360342726) (lf 141304359002361)) (node (node (lf 12751986842) (lf 15772336214) (lf 12751986842) (lf 12751986842)) (lf 9298023808194401697964) (lf 61029808136231) (lf 3309867)) (node (lf 101716705222823) (lf 1153027620096901296) (lf 1957999) (lf 3309933)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532067) (lf 12027664488512300269574) (lf 9372026984762365821102)) (node (node (lf 112710479093893) (lf 139648580960286) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607889) (lf 13893165199) (lf 1153058410315284664)) (node (node (lf 32437673631771) (lf 15772074038) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405433594024) (lf 68725718491165) (lf 3195139)) (node (node (lf 10773096719422698307588) (lf 138554572243056) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 69823216672799) (lf 16175145191) (lf 3375425))) (node (node (node (lf 9463472261) (lf 85771570872336) (lf 9463472261) (lf 9463472261)) (lf 12684992653) (lf 15637995657) (lf 9445818464107209818288)) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (lf 12550824083) (lf 14027432081) (lf 2072701)) (node (node (lf 51129237069845) (lf 688195) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860085) (lf 69825364418591) (lf 3293453)) (node (lf 56627600613383) (lf 105015642808479) (lf 16712081641) (lf 3293521))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (lf 11879702671) (lf 1925327) (lf 2023635)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 6241820693) (lf 69827243663455)) (node (node (lf 1302559) (lf 17046683715) (lf 1302559) (lf 1302559)) (lf 139100906021045) (lf 1099008067021586628) (lf 3309861)) (node (lf 8486285992611741450374) (lf 1441187618913386528) (lf 13429734148749316948012) (lf 3318163))) (node (node (node (lf 1122439) (lf 136349911810076) (lf 1122439) (lf 1122439)) (lf 62125695639569) (lf 15906480325) (lf 16712130791)) (node (node (lf 30238650327059) (lf 12080283700) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297269) (lf 23086153812) (lf 17249067257)) (node (node (lf 35736342749213) (lf 139652339056726) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808193998979228) (lf 13208364209916567142438) (lf 3391797)) (node (lf 128104984289417) (lf 680003) (lf 69826572574799) (lf 3285391)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 13893165191) (lf 62129856913457)) (node (node (lf 918828892453707908) (lf 12080930868) (lf 918828892453707908) (lf 918828892453707908)) (lf 8855301943827497320592) (lf 62127843434513) (lf 2056315)) (node (node (lf 102815008792731) (lf 139650191573046) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 14832853149) (lf 3293443)) (node (node (lf 11611218085) (lf 139654889193596) (lf 11611218085) (lf 11611218085)) (lf 106115691405495) (lf 136905372803303) (lf 3522881))) (node (node (node (lf 10000375941) (lf 92368640737296) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 127556637982856) (lf 1007699)) (node (node (lf 936828446616682632) (lf 1335403) (lf 936828446616682632) (lf 936828446616682632)) (lf 1387141674136125476) (lf 16174948497) (lf 14020088513050138345532)) (node (node (lf 51131384569877) (lf 15435874371) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311925) (lf 17248788689) (lf 3227925)) (node (lf 88859811084653856798556166) (lf 7084410014100092207262) (lf 1925227) (lf 3539285))) (node (node (node (lf 13355786375) (lf 10940022812) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 1679437) (lf 2056371)) (node (node (lf 46732801187861) (lf 117659019165736) (lf 46732801187861) (lf 46732801187861)) (lf 1396146124410372118) (lf 6376054807) (lf 1720444884831944766)) (node (node (lf 52229017165839) (lf 876628) (lf 52229017165839) (lf 52229017165839)) (lf 106115557073053) (lf 1099008066618687652) (lf 3375401)) (node (lf 57727112241161) (lf 141300197744817) (lf 16175177901) (lf 3309923))) (node (node (node (lf 11342520453) (lf 92369580261406) (lf 11342520453) (lf 11342520453)) (lf 132503030849705) (lf 15906480269) (lf 17114783959)) (node (node (lf 47832447049751) (lf 15772057652) (lf 47832447049751) (lf 47832447049751)) (lf 12416639145) (lf 8255168603) (lf 141304224751857)) (node (node (lf 1335331) (lf 136354877866086) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 131407143297191) (lf 3522869)) (node (lf 8560118009301034123400) (lf 1728707) (lf 110620845065368920025317422) (lf 3457393)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 127008023109831) (lf 13577312605488510795824)) (node (node (lf 113809185431687) (lf 12886237248) (lf 113809185431687) (lf 113809185431687)) (lf 3557187603) (lf 16174948559) (lf 8523833435)) (node (node (lf 120407194820755) (lf 117660629778496) (lf 120407194820755) (lf 120407194820755)) (lf 12550824091) (lf 16980353181) (lf 3416479)) (node (lf 12148121765) (lf 106115691372703) (lf 136904835915945) (lf 3293511))) (node (node (node (lf 13221666949) (lf 9664225296) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 745549) (lf 1666398938913718322)) (node (node (lf 1204243) (lf 16643981347) (lf 1204243) (lf 1204243)) (lf 101716973740197) (lf 5704933395) (lf 141304224653501)) (node (node (lf 103914386186381) (lf 1597547) (lf 103914386186381) (lf 103914386186381)) (lf 33538661785629) (lf 17181671632) (lf 3293467)) (node (lf 127005338443943) (lf 35738356260913) (lf 1007723) (lf 3211609))) (node (node (node (lf 891803995215036551) (lf 105563585773596) (lf 891803995215036551) (lf 891803995215036551)) (lf 1450033) (lf 7315497029) (lf 9224480056518695862450)) (node (node (lf 10537312403) (lf 131952670539816) (lf 10537312403) (lf 10537312403)) (lf 9076653869361651925158) (lf 12617996332616565440534) (lf 1153061709118619838)) (node (node (lf 52228882882575) (lf 16912449620) (lf 52228882882575) (lf 52228882882575)) (lf 139100905971885) (lf 61029942616103) (lf 3162411)) (node (lf 10920940888539839889416) (lf 9445602264933595545776) (lf 16980484301) (lf 3424615))) (node (node (node (lf 1187977) (lf 10603749406) (lf 1187977) (lf 1187977)) (lf 106114751766697) (lf 6376005711) (lf 16577650871)) (node (node (lf 12349243528) (lf 139650057355316) (lf 12349243528) (lf 12349243528)) (lf 136902151184565) (lf 14698569883) (lf 141304224686273)) (node (node (lf 811043) (lf 16108052592) (lf 811043) (lf 811043)) (lf 35738356146207) (lf 9076843046387410583718) (lf 3473719)) (node (lf 10994736881380318609442) (lf 1459208065340948484) (lf 132507192058063) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26660b7837b0791 0x266e48585871221 0xb7616e865105c9 0xb0e16186490599) (w 0x1b5a172c2a505c1 0x267e1c7899d8d32 0x2686114822b0289 0xe6e1cd83a50425)) (q (w 0x24a1d2c6f50a85 0x190c36349a388e2 0x19dc27046c78d96 0x1ee641287b88d97) (w 0x205a4d2c8250ef1 0x19142ac49a79032 0x69c16945538aa6 0x1d8c0c781ff071a))) (q (q (w 0x1c4438687130e96 0x2aa2acc00f0e16 0x196c2bd49a984ba 0x17a436a49ab8ca2) (w 0x193c32a86da935b 0x53418c8126935f 0x18e416a49b1828e 0x1c8c41487810dae)) (q (w 0x1c863dd87bd0e42 0x3dc4d9c29b05a9 0x26de33b84e4936b 0x20544dcc8251045) (w 0x14bc4ddc6b50dae 0x38c0a249bd8d32 0x193c27449bf822a 0x270620984e389c6)))) (q (q (q (w 0x270e15682ab0249 0x2716494830d119d 0x271e47c85d311f9 0x272637c87051255) (w 0x41a4e5c64b0d81 0xbf446749cd860e 0xe8c10949cf8602 0x66c0fa49d18732)) (q (w 0x275640c874093a7 0x275e41188251009 0xc342da86610d29 0x23ec46588fd0df2) (w 0x1dc4405874293b3 0x276e40c87908e87 0xc2c4e247418e82 0x1a54320869293bb))) (q (q (w 0x1a4a34ac9dd0d27 0x204c3d249df8612 0x277418388e093c3 0x1a8c36249c5938a) (w 0x1c9c3fe863e93bb 0x278e330868a8ffb 0x23824f2c6f50a79 0x1a2a4f3c301060a)) (q (w 0x202c3b849e98dce 0x27ae2c386208ee3 0x1db24f6c41b00bd 0x27c616989ef934a) (w 0xb824f9c5b50d25 0x1eca4fac6790766 0x10642bf49f79032 0x27ee4ed876e93f3))))) (q (q (q (q (w 0x1a3a4fec41909cd 0xc3447d49ff8cc2 0x1b0a4f3c9e71196 0x106c2744a018d46) (w 0x106c27144e98cee 0x28161be86d69407 0x1e3a503c30313e5 0x1bac4ee4a09904a)) (q (w 0x282e258843893bb 0x1a4a506c9a50f1d 0x9fc1094a0f8b5e 0x91412082d284ff) (w 0x91625885428483 0x25ba508c29b0575 0x1fca509c66d0ce2 0x285e3ed8a15904a))) (q (q (w 0x1cf250cc5d30d8d 0x1c8c3a247198e32 0x23a418388ca8e47 0x17a44f5473d939e) (w 0x1d9c3e787aa8e8b 0x1a3a4e7c1ff0886 0x198447d4a1b8ce2 0x16d43484a1d8cd2)) (q (w 0x288620d8022943f 0x1da60ff871d0ed1 0x23524f8c9f11421 0x201a4e6c91d139a) (w 0x27c2511c76f1032 0x19e417049f18536 0xd8433486c4944b 0x1ce64018738944f)))) (q (q (q (w 0x28a646582f711cd 0x28a418082ed1199 0x10dc23284389453 0x28b611082129457) (w 0x8a517c8190edd 0x24324a4c8c11292 0x1b1a518c8db05ee 0x1f443ba4a338bb2)) (q (w 0xd841634a358f6a 0x28e60dd82dc946f 0x208a1d5c3ab0425 0x28ee1e68a099412) (w 0x1a323dac7d10f69 0xfd45104a3d8606 0x28fe32e84e69443 0x29060c0818303e9))) (q (q (w 0x1e4c521c80b1011 0xf34523c683148b 0x292e11382129493 0x1f6a1ccc3a30732) (w 0x174c3144a4d904a 0x193c32e82e2949f 0x294e352850294a3 0x7fa52ac0c502c5)) (q (w 0x19b434747678ece 0x296606f810094af 0x14f2411ca151045 0x147c5134a1589fa) (w 0x296e2468610944f 0x2976264811d0a05 0x1c9e39387db0ad1 0x19fc1714a5f8bd2)))))) (q (q (q (q (q (w 0x29860c181851136 0x28de1528669146d 0x298e2d9828b03ed 0xf22532c35b07cd) (w 0xf42aa4a67941a 0x1dc63b8881a94d3 0x1ad240dc80b1035 0x1fc0804a6b8ee2)) (q (w 0x29be03f810694db 0x1ad416989a51029 0x153a538c69906fa 0x11962328a7388d2) (w 0x239a53ac30511dd 0xb4a53bc2fb060a 0x198c3484a7986fa 0xdf453382d294f7))) (q (q (w 0x29f64ed881694cf 0x33c0824a7f8792 0x2a0e07281089503 0x1d663ac880b0f25) (w 0x2082542c46f0bc9 0xada543c6b50e4a 0x18f415c4a8994d6 0x110c4f087ec9517)) (q (w 0x6242a84a8d8bee 0x1eee40587ba951f 0x1df2548c6a30db5 0xb4c3bec8291016) (w 0x200c3884a938dae 0x179254ac00f0ec6 0x2a5e2a78555045a 0x2a661a7835f0425)))) (q (q (q (w 0x140a54dc29b056d 0x84a54ec1190a32 0x177c2a74a9f854e 0xabc353865e9543) (w 0x2a8e14d82d2855f 0xd461a883630425 0xee2552c19b0aa1 0x2a9e0b581650636)) (q (w 0x33238dc71d0e35 0x189c542471d8552 0x15440fc8555044e 0x197a313c3030336) (w 0x8a41094a858d52 0xb9416482c70752 0x1f443de4aa9854a 0x1f4603a843a8f7b))) (q (q (w 0xffe386879b07fd 0x2a8a3cdc6990d61 0x6242aa4aab86fa 0x2abe352865e955b) (w 0xf82558c6990d69 0x205435a4ab3872e 0x2ade331868a956b 0xae455cc9fb0791)) (q (w 0x18c411386289577 0x92c0f381cc957b 0x1aae3558212957f 0x1aca560ca7d0d65) (w 0x18543594ac38b9a 0xf941ab89d0958b 0x199451e4ac787ce 0x1c4c388800e947b))))) (q (q (q (q (w 0x1c4e331854e8e23 0x1ac2564c0410345 0x1f942e7445f88be 0x2b2e22187a30e1a) (w 0x1d72566c2a50589 0x1c943c1475d8e4a 0x84a567c2d30f07 0xdc436a41bf837e)) (q (w 0x1c96392877695a3 0x7fa3bbca9503fd 0x18ec16947638ec6 0x1e9e3d38442952b) (w 0x84a1a3c3470425 0x1ae2569c35d069a 0x1fe43fb4ad594fa 0xabe26382ae8fef))) (q (q (w 0xac256bc229058d 0xbbc17242b18192 0x2b6e2f0855095b3 0x3a56ec6390dad) (w 0x59a386c70d0e16 0x1fe43ad4adf822a 0x3c1ff870a8eb7 0x1aae2e386aa87ff)) (q (w 0xb62385c11908a9 0x60c55f4ae186f6 0x1ece4ed87b2957f 0x1e5a4edc29b05ad) (w 0xecc3724a87950e 0xae431c86b495c7 0x1c7c3b7881715cb 0x1dbe08a80cc8e3f)))) (q (q (q (w 0x2b9240bc6390571 0x2da40fc81f0eea 0x20943ab4ae780e6 0x2a8a3bcc7790eaf) (w 0x2ae415b4ae986f6 0xc8418f865e9573 0x17341a086b295d7 0x110c4f087ca95db)) (q (w 0x2bbe18c836693c3 0x422578c2550155 0x2bd61868af38102 0x2bde18286650d21) (w 0xb221a3c353068d 0x8141b743538342 0x27bc15c436986d2 0xf3450682d886df))) (q (q (w 0x19bc2b98ab695f3 0x59c247870a95f7 0x68a385c3f502d6 0x1c4c2aa80330bc6) (w 0x198c25384010876 0x2bf6348830d0566 0x179454b8ac90aa1 0xc340e6820115fa)) (q (w 0x1740c1869105f6 0xacc38186f91316 0x15d42b9866f0cc6 0x121c29d457595f6) (w 0x15d457b88fe9593 0x29ea2bac66f0ae6 0x1bbc2ba4afd85f6 0xe0c36b457595f6))))))) (q (q (q (q (q (q (w 0x9540564afb8a5e 0x2c062d4869295ff 0x152c1624b038e0a 0x1a3c32586510d86) (w 0xb122a5c6650d26 0x89c36186570442 0x28605080ba844f 0x273a582c5e90da5)) (q (w 0x1882088c10f0222 0x202c41448239046 0x16442a4857e960f 0x181c1094b098cde) (w 0x2c3626284e09617 0x2c3e33f84c709cd 0x19fc588c3a10dbd 0xd544c383469627))) (q (q (w 0xd241ab8212868f 0x2c5602e82e28693 0x273a58bc48d0c1d 0x15a258cc5f30bea) (w 0x15ea58dc61d142e 0x16743484b1d8a92 0x187440587f4963f 0x94c0e74b218fbe)) (q (w 0x197452882e11647 0xe3429289ce964b 0x11fc22d85cd070e 0x188430e86d50da6) (w 0x209440587f31052 0x6b42b787db0fbe 0x15aa593c5e90d32 0x1540834b219642)))) (q (q (q (w 0xb8458a8b229653 0xd4a591c4e705c6 0x14bc4cf435381d2 0x2cb631e84de9657) (w 0xd22597c67314f5 0x2cc61f283e7073a 0x9ec10983491565 0x15a2559cb31050e)) (q (w 0x143435a4b338c6a 0x2cde2538542966b 0x2c1c3ef4b398a36 0x1f863fc87e0960f) (w 0x1502591ca611645 0x145c29e4b3b8946 0x1d5e3ab87da967b 0x13423edc0791505))) (q (q (w 0xc40814a35946a 0x164453d4a83820e 0x92c1f24b3f8cde 0xe7414382129683) (w 0x2d0e1f083e7072e 0x1ad4404c81b1011 0x2d161cb82129037 0x10d208bc1170645)) (q (w 0x1bd4589432387f6 0x2d1e2e986c29627 0x2d264ad85e912a9 0x15fa516c24d1459) (w 0xa9c5164b4b80ae 0xb361f382c7059a 0x2d36322865b0589 0xe6c1f282510db9))))) (q (q (q (q (w 0x2d4623b8096969f 0x44238dc71b001d 0x5b409c813b010a 0x163c33d857e8223) (w 0x2d0416f4b538a92 0x13b44b34b41873a 0x2d5e0d082c296ab 0x18ca5acc3170775)) (q (w 0xe0c4de4b5b8b4a 0xeae1d883aa937b 0xb8a5aec20b06d5 0x2d7e15282e504a6) (w 0x2d625b0ca090db1 0x10e25acc2e516be 0x2b5c1644b63883a 0x2d962f4861c95af))) (q (q (w 0x2d9e136826b1095 0x26f619e850d1379 0xf2a3cbc7990f2d 0x9540b543cb8706) (w 0xb725b4c3af05ba 0x2aa45ac4b6b8496 0x2aa615282c716be 0x2d661d0867905c9)) (q (w 0x2db6427826f131d 0x2dbe421826f12b5 0x2dc625885990871 0x1f7a5b9c5a30d19) (w 0xb3c53047df9016 0xd641a582129017 0x804105836c96eb 0x2dde2a4857886db)))) (q (q (q (w 0x2dae1ce8b6b07c9 0x249a059c0870165 0x14f241ec83d04de 0x1a6436a4b798a0a) (w 0x2df620e8b7096f7 0x21725bfc69915f5 0x21a25c0c915067a 0x28ea5c1c979067a)) (q (w 0x27d251dcb7f0706 0x194c2ab49f5854a 0x84c1d686de970b 0x17043614b878d56) (w 0xf8416382cd0cae 0x192c37142cd86aa 0x14bc4ce46e18dc2 0x26a624889a88dc7))) (q (q (w 0x2bfa4d1c03b1345 0x1645784aff80b2 0x1ab62e386ac95e3 0x182a308c5c30c21) (w 0xfd4212460b8b86 0x18362e1860c884b 0x732265c3f70995 0x60c0e841cd8306)) (q (w 0x73e0c181ce83a3 0x1792307c5c30c1d 0x6040d145e58b82 0x296e2e18a5a8347) (w 0xac256cc67315b1 0xba45ac42b1863e 0x27d617689f496b3 0x2c5a516c1811459)))))) (q (q (q (q (q (w 0x1c0c5074b178b86 0x17462dc85d0941f 0x6d22e7c5b90b9d 0x5ec0dc41b582f6) (w 0x6de0bd81b68373 0x1042207c3ed081d 0x16ec2fc441187da 0x17ee2dd85fa8bf3)) (q (w 0x151a2fbc5bb0bed 0x5e40c745478b7a 0x6460bc8190831f 0x2c7a56dc66715b5) (w 0x1a0434a4b1f8cde 0x2b8607b8ae08d2b 0x2c92113c35f044d 0x16ec58c4b258c9e))) (q (q (w 0x189e33286269633 0x2c9a591c2cf1645 0x5e42ac4b278b12 0x1c5e38b800e8ab3) (w 0x3a387c70f001d 0x1ca4028400f8e2a 0x30e39980c280a3 0x7fa38ac75f03fd)) (q (w 0x1d940ff47298ec2 0x9263b5824883ff 0xc52399c7850629 0x1e2418a475f8f0e) (w 0x1d863d18442862b 0x110a3b2c7a50885 0x1eac221476b8f52 0x110e3d684428f0b)))) (q (q (q (w 0x151a27cc7c309f1 0x1f642a347878faa 0x1e8e3e985468f13 0x18fa2a3c7d70a8d) (w 0x200431f47a58ffe 0x1d1e41287468c7f 0x1cca061c8250185 0x20643af4733904a)) (q (w 0x13e640c84f88ebf 0x1cc23d2c8190f49 0x1fe412447318ff2 0x1463cc80508493) (w 0x1faa18ac7990629 0x204438a47999022 0x1d8640887608e2b 0x1ca2387c8130e1d))) (q (q (w 0x204c3b247299026 0x1e8e40987a28ecb 0x1d3239bc8030e6d 0x200c3a9474d9006) (w 0x1ea640187c08ea7 0x3a3c3c8030f0d 0x1fbc0ff400f8fde 0x1dae3f7876a83ff)) (q (w 0x1cfa397c7cf0e5d 0x1f3c3a4473f8f9e 0x1e7e3e7879e8e93 0x1f223d5c7cf0f5d) (w 0x1f3c3e647ad8f9e 0x1c5e3e787168f5f 0x8a3c2c7cf0f09 0x112c01147c19282))))) (q (q (q (q (w 0xfde1fb80228897 0x8a1f9c3f30045 0x24fc01147c39146 0xfa61f480228f93) (w 0x8a1fac3f50045 0x111c01143f987f2 0x11462288022888f 0x8a3e6c8d30045)) (q (w 0x246c01147cf9262 0x1f564a680228fa7 0x8a3ebc9510045 0x24d401147d9928a) (w 0x1fbe48280228fd7 0x8a3fcc9390045 0x210401147ff91da 0x8e43180229003))) (q (q (w 0x1152010c02108a9 0x5c22a4803914e 0x7600e8454802f 0x1f0222ac8b91005) (w 0x61415847c19172 0x1f0e0bb87c28563 0xfa23e4c8b70f91 0x61c1fc43e9914a)) (q (w 0x1e260bf878887f3 0x1e8a2a3c17f0a8d 0x5fc3c347a382fe 0x1f3644987cc8f0f) (w 0x1f4a3e7c8ab0f9d 0x23143ea47d3913e 0x1f5e46487d68fab 0x1faa3ecc8bd0fb1)))) (q (q (q (w 0x226c3f747eb915e 0x1fe645987f88fdf 0x20023ffc8970ffd 0x215c0114801906a) (w 0x89e33482268047 0x2c8a313c5ab0c4d 0x291c1e748038cfe 0x26d450683c49023)) (q (w 0xe0c52443c586f6 0x20660378b7c9027 0x209619a833710e1 0x20d614f829d0eed) (w 0x210615e82b9031a 0x5c00e80211291 0x101421d48639306 0x1e4244dc5a50962))) (q (q (w 0x14341e788a38e3e 0xb52453c0d7066a 0x15fa469c37b01ee 0x1e0c16a48ed8cfa) (w 0xa6c1c78b2b105a 0x12b4314490581ee 0xae2498c5d51237 0x24d614d86831446)) (q (w 0xf2249cc3ab1449 0xcd4408493f948a 0x24fe49f86829283 0x16cc21c49458706) (w 0x149c3c2494d8962 0x17a447945278a5a 0x9c4524495191f2 0x292652389989447)))))))) (q (q (q (q (q (q (q (w 0x19a415281990591 0xcdc19e885a8333 0x29440e083f69647 0xa7c08680c29657) (w 0x43619a83c48187 0xdbe14d836f1369 0xa145a243c586f6 0xa161f383e104f2)) (q (w 0x9e45a2c39d07c9 0xb1213cc28516ea 0x6bc3bb4b7d807a 0x1a8c36f47778352) (w 0x2e2e13683ce9713 0x2e362dc85bb0c39 0x2e3e0bd817903b9 0x2a7635284c51539))) (q (q (w 0x2e4615484c70199 0x1742071c0e3022a 0xb525c9c7850fce 0x19dc5c44b958546) (w 0x2e662f38620972f 0x15b25cdc471012d 0x843e94b9d835a 0xb4a5cfc017003a)) (q (w 0x6ac16b4ba18c72 0x5c00e87d69747 0x17a42b44ba59316 0x2ea61c486d6974f) (w 0x16e42df86b31309 0x2eae34e86b4930b 0x19dc37243318662 0x8ec11e86d4975b)))) (q (q (q (w 0x8ec11c8ba1175f 0x27f633d89fc9743 0x2a625d8c6e9172d 0x2ece0c185c304ae) (w 0xb4a5dac63b0ad9 0x5e40ef4bb78476 0xcac5d54bb982f6 0x12c026856c9777)) (q (w 0x2efe1b882d2977b 0x2b32318c5fd0c61 0x2b36174866906aa 0x2f061bb86a10dad) (w 0x1aca5e1c4190af1 0x1041f94bc58432 0x2f2601581de978f 0xd1e1aa88c5068d))) (q (q (w 0x2e7a5e3c181178d 0x19742724b9f924a 0x2f3620484e29797 0x20325e7c6a10da9) (w 0x179c5684bd18fc2 0x2f4e01083f495a3 0x1faa5eac7f10bed 0x259c0108017003a)) (q (w 0xe563c6839497af 0x1b923acc75903c1 0x1e5c1e4478d8ca6 0x2d865b083cc97b3) (w 0x28125edcb070db1 0x26944dc82d50c72 0x2f7e4dc86d697bb 0x2f862cc84190871))))) (q (q (q (q (w 0xdf453fca7f1561 0x2f9635386c297c7 0xf225e3c01d178d 0x845d24ac19582) (w 0x9ec1094ba59316 0x106c5e94287850e 0x743ec4bd38826 0xb525f3c97f0042)) (q (w 0x10ea5f4c78f134a 0x2b541e74beb8806 0x138a5f6c33b0b9a 0x1ac21c4bef8832) (w 0x614557845497e3 0x2f72557c3f907ea 0x1d421c4bdd86fa 0x95c0e64075896a))) (q (q (w 0x10e25f9c57f0af2 0x10ca035c06b096a 0x2be25fac439006a 0x29845924bf7835a) (w 0x2df41634a61859e 0x2fe60d681dc96fb 0xfda5fdc25b0c19 0x1a643694bfd898e)) (q (w 0x19b4376868a97ff 0x300e244860e9803 0x103a602c0a310c5 0x6c41694c07809e) (w 0x6cc16b4c0986f2 0x30362f3856a9817 0x15d62bc85750af5 0x1aca607c66d0d9a)))) (q (q (q (w 0x12742a04c11866e 0x59412c80aa9827 0x305e2268c1582ce 0x4224ffc6f913fd) (w 0x1bbc52b4c1980fe 0x11d40a1809694af 0x2dc05d8225006e 0x38403787cc844b)) (q (w 0x2c3a60dc103020e 0x3a40844c1d8832 0x306e60d8c1f80f2 0x232a166c6690599) (w 0x1bf43604c1b9836 0x19cc4ff4c218ba6 0x2dd41438b449847 0x4925a1cb430696))) (q (q (w 0x1545a54b458632 0x30963318a569697 0x17412b8577039d 0x2d0e37f8b42984f) (w 0x30a607280730211 0x30ae33086fb0d1d 0x1b0a616ca5109cd 0x2b1c1ad83e10732)) (q (w 0xd5c5a783488733 0x2b1e03783f686af 0x1b625a7c5a914f5 0x10242bc4c2f8bd2) (w 0x190432685549863 0x175c0cf85509867 0x30de2a48550986b 0x30e62c885490e25)))))) (q (q (q (q (q (w 0x174c4e586f716e5 0x12c431949cb8cc6 0x14341a189ba96e7 0x12c42a049bb8d32) (w 0x5ec0be82d29877 0x253c34c894a987b 0x30fe29e86f50e02 0x253a620c9a51009)) (q (w 0x13fc2724c4386fa 0x1c1429e4c458ce2 0x312637c853c988f 0x21fa625c30511d5) (w 0x2462626c8610232 0x14f462386ef1886 0x14bc39084de9887 0x31462d4868a989f))) (q (q (w 0x2b1436a4c538cc2 0x1e444138815078e 0xa6c19b87a50ffa 0xdf434c83f107de) (w 0x23ac1828c1e958b 0x253c4a1894b158a 0x1bbc38186f91232 0x240c27e8a15188e)) (q (w 0x21844de887e98ab 0x297408f894f1296 0x28541f486ef0df2 0x24bc499850118aa) (w 0x13f46228c471232 0xaa40d083e8988b 0xfa262ac2c70586 0x3140814c5781d2)))) (q (q (q (w 0xbf460f83e918b3 0x161c4fe893698b7 0xa6c3fe88050d06 0x13b44998c5b11d6) (w 0x250c49783f107de 0x13fc29e8c3f0e0e 0x240c622894709fa 0x13f42808c2098b7)) (q (w 0x3176259853a9843 0x253c1be8a23107e 0x30844a184fd13ba 0x1afc29e49dd9296) (w 0x27764a584fd13ba 0x24bc27689fd1265 0x277462fc587126e 0x13fc4a58c211286))) (q (q (w 0x290c62f868293bb 0x253c1be83c90f26 0x1b2436083250dd6 0x13f427f850113ba) (w 0x14064a58c211286 0x27760b881731899 0x277441f84fd18b9 0x240c4a586670a02)) (q (w 0x316c48c8c45128e 0x2776276892e8a03 0x13fc2728c219266 0x1c22626cc45128e) (w 0x19dc29e853b0962 0x13f449784ed1266 0x140462689470d5e 0xb2a280cc4518b6))))) (q (q (q (q (w 0x10542bc4c458342 0x316e33a8605189b 0xfa4092831f1889 0xc040cd82c2988b) (w 0x19d42fe86da98bf 0xcdc3fe8ab498c3 0x2ad61f883ef0536 0x5a631c4950a75)) (q (w 0x31964e0853b094e 0xfa2633c49d0a75 0x2f0a634c93d18ca 0x129c29d4c6b8cf6) (w 0x319c634802118db 0xfb46274c6f927a 0xc3a627c0f707de 0x31c608081030102))) (q (q (w 0x31ce2e986670d81 0x31be2808c6f1841 0x31d6010801707d1 0x24f42338c778946) (w 0x31ee379854098f3 0xae25a2cb451889 0x35c19a8a35946a 0x31161f583ef0536)) (q (w 0x3114475866b1689 0x104c5fa4b4590c2 0x1a0c27685851266 0x2dc42fa893698fb) (w 0x1cd420980790e2a 0x13b406d833b1266 0x13445dd86b50daa 0x20144fb89a71372)))) (q (q (q (w 0x1a6455a8c7d100e 0x147c28e894b002e 0x24f41f48b450252 0x1c49d88a107de) (w 0xdf428283eb001a 0x1e63c8c7b129e 0x252c430833d1561 0x2704010851b0a3a)) (q (w 0x24f44d384ed1266 0x5cc41f400d8a0a 0x10ec19e807f14fe 0x1474236894b10c2) (w 0x24cc4e080210a36 0x201c34184ed0b0a 0xdf44978007001a 0x24f463c8c7b129e))) (q (q (w 0x240c48c8c6f0a0a 0x20408040078a02 0x1a0c2c688d101b7 0x13b44db89329143) (w 0x2284403800d129e 0x101421a400d8196 0x24ee03c81009143 0x24bc0068b4587d2)) (q (w 0x250c280891918de 0x31144754007800e 0xfa4430892f01d2 0x141400380c5027a) (w 0x1e481891918de 0x1504006c48b02d5 0x252c28d8701002e 0x23ac14d82b90686))))))) (q (q (q (q (q (q (w 0x1edc074831b0e4a 0xfa4090812510c2 0x33c062813d09a2 0x14141f583ef127a) (w 0x24ca5a2cb4518df 0x27044994c7d89da 0x24f40108c7f89da 0x35c15c4c81925e)) (q (w 0x252c43083431907 0x1c94640851b0a3a 0x1ede14d892f0f6e 0x35c010851d10c1) (w 0x24f43db84d118fe 0x24bc28283eb07de 0x23ac17e81028f6f 0x24bc6378b450f6e))) (q (q (w 0x1ede4818501000e 0x19ec20c854917e5 0x16142c58937168b 0x201c3414c6f91a2) (w 0x32161ad86c69903 0x2e72643c30715e5 0x1e92644c3f107da 0xbf4475829b187e)) (q (w 0x1edc1f883ef0206 0x30fe00388071206 0xfa42768c651265 0x24f44978c3f018a) (w 0x1a0a61fc7b70a02 0x31a40628c8718de 0x30fc3db80070a02 0x1ede2568c76800f)))) (q (q (q (w 0x315a003c0071841 0x82c5c34c3f818a 0x22940928121040a 0x486373866d127a) (w 0xf22373c5df0d91 0x35c19a84d10f66 0x2df23d9c3eb07de 0x1ece3d988eb060a)) (q (w 0x24ea50fc30d143d 0x1cc080493b81ca 0x534017810080e7 0x1e5c1e74b7d81ca) (w 0x315e28f8c48970f 0x14f2632c319024a 0x5cc3d94c698a3e 0xdf42a084a5107e))) (q (q (w 0x1b1428d80170a0a 0x4940908321129e 0x1be46328c5710c2 0x1404481893d125e) (w 0xfa400389470cc2 0xc1462a41219232 0x49407583610cc2 0x140409082b1063e)) (q (w 0x3ae1f48007128e 0x49c1cc864b1855 0x24f445283e10636 0xc2c1ad86fb0cc2) (w 0x1c4a380eb0a02 0xc7e25285408243 0xf8c18485d3052a 0x11cc00b86fb07c2))))) (q (q (q (q (w 0xc8418d86c50d86 0x494102820b0632 0xfa407586fb0242 0x251c3308501127a) (w 0x104c27340eb800e 0xc6c18583e08243 0x934525435b8df6 0x24f445283e107ce)) (q (w 0x1bec361835b0616 0x1984373435b8cc2 0xc1416343998a36 0x1b9e2d78c0087c7) (w 0x1bee0b9831f107d 0x35c15c87430271 0xf8c475829b066a 0x147c430892f0df6))) (q (q (w 0x32408585050df2 0x1b1237dc661018a 0x8433086fb0df2 0x24f41ad89190732) (w 0x1ff43b682b886b7 0xfbc14d833501ae 0xf8c475439987e2 0x1bee330892f0732)) (q (w 0x218408a8c4f10fd 0xdf406280c90df6 0x32427289328193 0x30aa064c94f0196) (w 0x32448c864b0616 0x32632586970d46 0xd6a37dc30b1435 0xc2c08140c98192)))) (q (q (q (w 0x1674337868a86b7 0x1ece28284d08e87 0x1be43ba86c10f6a 0x35c1cc82b90d2e) (w 0x19841f583ef125e 0xc14475829b064a 0xfbc06b8a348733 0x8c41cc483f87d6)) (q (w 0x218462c830506ca 0xd9648c8319022a 0xd9409181411891 0x1be434541238632) (w 0x3141ad812286cb 0x140448180eb0192 0x2f2064c007128e 0x2fa41e440eb851a))) (q (q (w 0xe6633186fa8247 0xf3243fc0cf0201 0x19941f14a3584d6 0x1ede49e87b69497) (w 0xc86190831b0dbd 0x14ea615c6991409 0x2ad44a185050f6e 0xc144758c4f958a)) (q (w 0x1a646274c558d32 0x162457a88d0989f 0x30fc4a1866f126e 0x1a4c475870315ee) (w 0x16144a58c55189e 0xc2c382869295eb 0x19b43778ab698b3 0x316448c8af5129e)))))) (q (q (q (q (q (w 0x198c6284af58b0a 0x319633686ef18a3 0x309462acc55129e 0x1c4a380c91296) (w 0x14f2637c9030a02 0x2b5c18c836b0282 0x1994347865107c6 0xf8e58385688283)) (q (w 0xfc41f685e9135a 0x31dc59f893698ef 0x30fc0a087031286 0x1a641be8c4f11d6) (w 0xef457a8c6f129e 0x251c064894b18aa 0x5064818501000e 0x309257ac081020d))) (q (q (w 0xdc41f24c3f8616 0x188436a825f189f 0x29343f087f31056 0x19bc49b85e90ad2) (w 0x31e44a186630d1e 0xfb46238541092a 0x1614382830b07e2 0x253c4a5869918b2)) (q (w 0x14040a08919187e 0x1e0648007128e 0x32633785970d15 0x1f746448743126d) (w 0x2344475829b0f4a 0xfbc184870505fe 0x252c34c866307e2 0xc262c8868a8283)))) (q (q (q (w 0x1254280c5050a75 0x1bbc336868a98ab 0x108621084e298df 0x19c463cc30d0d21) (w 0x322e2c48c76990f 0x19c4646c7030d15 0x32462e98550991f 0x181436d86430611)) (q (w 0x49429e851d003a 0x1bbc1908019127a 0x1c3778a150cde 0x19bc33183088643) (w 0x15542f181a28613 0x132e27f84ca8bc7 0x15e40e48c030871 0x10742a48b091696))) (q (q (w 0x2cfa649c66f0b3a 0x2b144758c95860a 0x1c144a589431232 0xc244a786f90e06) (w 0x1542190c9030642 0x2fec36f42c18582 0x32663368c978db6 0xc0c348864d0c4d)) (q (w 0x1994468858500e2 0xdf44758c8b18ee 0x250c48c8699158a 0x1c0c382894f1296) (w 0x1c649e86ef0df2 0x322c4a18305141d 0xdf434c8a0711a2 0x326e258853a940f))))) (q (q (q (q (w 0x2ad44a18c9d8a0a 0x1a6450388eb158a 0x2ad62d78c58940f 0x6b42c289df11a1) (w 0x250c2f485710ad2 0xa6c31f87e1156a 0x1a641f883ef07da 0x23ac17f8b008c7f)) (q (w 0xbfe50389190c7e 0x18fe3f1878314f1 0x17a464585710c72 0xdf40d683f107da) (w 0x15c418688d08ae3 0x1c43498c3b1286 0x240c0038321126e 0x7427e8c4693bf))) (q (q (w 0x234227ecc131672 0x16bc2da89430ae2 0x252c27e891913be 0x24dc038893d05fe) (w 0xbfe48180070642 0x304c2a084b11931 0x19b42d4868b0c86 0x1c03882ff129e)) (q (w 0x1c619089371206 0xae217fc29b0571 0x106c5154321866a 0x16d620e843689fb) (w 0x1c44eec9dd128d 0x1a0c5e8856880e3 0x1c4501893293bf 0xa6c3d24007800e)))) (q (q (q (w 0x281e5018c2080e3 0x41c08082fd01d9 0x1ede00e87b6956b 0xfa4037841b0871) (w 0x2e460708b90988f 0x2f9263ac01d18e9 0x24f43db4be58ba6 0x24f463a47b78946)) (q (w 0x3266402868298eb 0x311c64fc0791135 0x24bc27689331722 0x311e00384b10b4a) (w 0x1a0a650c2330bc9 0x23446448ca397a2 0x16142c985ad126e 0x329665085531913))) (q (q (w 0x127421a841318f9 0x32a66448902994f 0x194c655c5150a05 0x6840218555194a) (w 0x2e4426283e901d2 0x329c63a866b000e 0x240c6238a07125e 0x311e4978c7d1952)) (q (w 0x311c2538c890875 0x2e4463e4c479206 0x24bc623840507d2 0x3082623ca07000e) (w 0x311c03c83e91722 0x1552503c007140e 0x1840804b918a92 0x2d1e3338b46988f))))))))) (q (q (q (q (q (q (q (q (w 0x1b8263ec37d078d 0xd0c41f4c898912 0x252c652c861107f 0x329e282851b0a3a) (w 0x218428b8c7f18e9 0x329c282894b107e 0x150263fc29b125e 0x218462289190e02)) (q (w 0x14144978c7f0a3e 0x31fe24e8c74988b 0x32b62338ca98a2a 0x218424e851718e9) (w 0x252c2338505107e 0xa6c622892f195a 0x140c32584e4988b 0x23ac6228007098a))) (q (q (w 0x13b44998903140e 0x319c63a4cad925e 0x281c4758c45195a 0x1e421a4cad9206) (w 0x31146368cac995f 0x281e4818a0711d6 0x10cc338806f0849 0x2c7c2d48af70876)) (q (w 0x329a622c665060a 0x24bc62288eb0536 0x20fa653c44508da 0x311241fc94b0536) (w 0x2462622c4450802 0x253c4a58943158a 0x1bbc37c87030e0a 0x31144758543195b)))) (q (q (q (w 0x16ac3454c45994e 0x2b0e19d8ac2994f 0x240a658c51d0a75 0x31165038947188a) (w 0x32ce14d837d05a9 0x329628285171949 0xb1465ac2310bc9 0x1a4432686510aa2)) (q (w 0x161446883030336 0x1a644a18c771916 0x24da63bc6651296 0x23ac1be8c77192a) (w 0x253c3828919195a 0x240c62287030dde 0x281c4a385410df2 0x1a3c41f8c4a988b))) (q (q (w 0x141428b853710c2 0x324c2138bf2907f 0x24642b88937152e 0x1a2c3778705129e) (w 0x24f425889430b52 0x311450389471206 0x24ba430c6af03a6 0x194c32c8503107e)) (q (w 0x31fc357800710c2 0x240c5038947188a 0x15c40a08918907f 0x16a44a186930b12) (w 0x253c49b85370962 0x193c336866f0a06 0x251c00389030c96 0x5063578c45140e))))) (q (q (q (q (w 0x24bc2b8c29b1949 0x191c332850311d6 0x31fc0a0883f0c86 0x281c4a380071206) (w 0x1be46294141988a 0x251c0a0894b107f 0x140c63f4861940e 0x192c3278ca9000e)) (q (w 0x31140a0894b10c2 0x24bc2b8894a8283 0x191c33088eb0a06 0x16c43458a3d0c86) (w 0x251c00389030e06 0x32944a54571940e 0x191c3308503125e 0x23ac14d8ca70c86))) (q (q (w 0x281c4a380070606 0x27cc0a088d11206 0x5044688a07128e 0x21862cf8690800f) (w 0x31dc3328303126e 0x32b44a78c4311d6 0xc0e37786f90a6e 0x251c4818571000e)) (q (w 0x5044688c45140e 0xc0c2d58ab6800f 0x251c48180070f6e 0x5044688c45140e) (w 0xc0e18689f2800f 0x281c4a3814111a2 0x310c63b88ea8283 0x1be43818537195a)))) (q (q (q (w 0x253c62289030282 0x1c33789370cda 0x31142538a07128e 0x5061368620800f) (w 0x59a2b8c337056d 0x131c4fe47b786e2 0x281e030887e9207 0x10e251ec56d126d)) (q (w 0x1bc2254c43882a 0x312e0378100988b 0x31d45878c45086d 0x1c49e88a517a6) (w 0x314e26284e4988b 0x3116003867f188a 0x311662284a70875 0x204a63bc1a503c1))) (q (q (w 0x131c2724c7f82e2 0x19fc622806f07d2 0x314c63a43e9800e 0x1c33f84a7188b) (w 0x1e421d8437090e 0xbec4ee43e987d2 0x27761f48933000e 0x41a63ac4b10875)) (q (w 0xfa46104c8b80de 0xfa4597894687d3 0x16a41f4c00713ba 0x201452f894e93bb) (w 0x280c5928683136e 0x1c1f888a507da 0x250c2d68585126e 0x251c1f485930b4a)))))) (q (q (q (q (q (w 0x27744a38c2113ba 0x297e33f84e493bb 0x15cc51e4b2f800e 0x16141f883ed034a) (w 0x9b42d289428ae7 0x15cc1738371078e 0x20143cb8a4d09c6 0x19fc2c28683101e)) (q (w 0xcdc597865d000e 0x28f63758a908ae7 0x15a42f385e9129e 0x16942c98943126e) (w 0xfb43418805149a 0x252c33f858507e2 0x23ac17989190ae6 0x251c17b88d105da))) (q (q (w 0x188a2b9c00705f6 0xfa248cc6c90b92 0x251c61089dd0ae6 0xfa600389dd05f6) (w 0x1b022b9c67f05cd 0x199c35185d30dd2 0x24de1d082dc8dd3 0x252e01a803f0209)) (q (w 0x19fc02a80571859 0x1c33f8c44929f 0x30841f489c10802 0x2774331894693bb) (w 0x10c62188106965f 0x19cc1f48b2f0d22 0x1c4ee894705f6 0x19cc2d48afc87d3)))) (q (q (q (w 0x2bf63398afc93bb 0x2cbe152866b0591 0x19ac0cd80e10591 0xfc41f68ba69843) (w 0x30b611581a2974f 0x1326264811d0199 0xb9a571c67915c5 0x2cba622c6790766)) (q (w 0x1f3a597c2eb0336 0x256400e80170042 0x38407487ce9927 0x13942118bfc994b) (w 0x1f3a5fec67b09c6 0x183a653c0df01ca 0xa9c1624ca984a2 0x9cc13f4cad8336))) (q (q (w 0x32de33e82de84ff 0x32e623184f50885 0x8a4020c0410345 0x194c65dc5510e26) (w 0x1bdc2e98a190d82 0x34c06c871a997b 0x14542628a52997f 0x330618d812494a7)) (q (w 0x330e24e84a70039 0x8c4662c3170425 0x2f9a663c6c50d82 0x32e25f3c97f002e) (w 0xae4359802b0e36 0xb72664c2b70d6a 0xae2665caf105e6 0x33040b24835906a))))) (q (q (q (q (w 0x333e07082cc999b 0x63a668c3410d69 0x1c5c3a680f91746 0x1ae2669c7670ec6) (w 0x12443064cd5843a 0x335415b4cd784ba 0x33564d38a2f0682 0xd241ab86571681)) (q (w 0xbcc1d086f507c2 0x82c1b343578cf2 0x11f4208420b8402 0x5e40be857088fb) (w 0x2d0617d81028ae3 0x1dfc3ad8c4703b5 0x224444c826d14f2 0x5f40bd830d05f6))) (q (q (w 0x40a0edc10302f2 0x76c4634cd9819e 0x227438186ef1176 0xf1a0edc0cf06b6) (w 0x1d5c2b5435b8f1e 0x19cc332868e8eaf 0x168c45d42ef85de 0x33765e6856c99b7)) (q (w 0x297c25c87a50fba 0x5fc0be817b1162 0x22a266fc5930b0a 0x338e4568ce189da) (w 0x1a644ee88bf19be 0x33962f4856a99bf 0x2b5c0f283ab05bd 0xa9445a81770592)))) (q (q (q (w 0x24fa0f2c2eb0cf2 0x1caa16fc33d02de 0x120c03385f90f32 0x77c2b5856d04d6) (w 0x20143ae8a4d171e 0x16644588683101e 0x2c002817b0c26 0x16140fe817f02f2)) (q (w 0x1d6c4068682800b 0x22ec1368b8f0017 0x22fc66f8585000a 0x16b4448400593ba) (w 0x2d6444e4005800a 0x1666f88c7000a 0x14461819b1599 0x1f0c0e082e283fb))) (q (q (w 0x19e40f280e101d2 0x144618669054a 0x9bc5c741e585d6 0x17e45a188ba8bf3) (w 0x5dc38082791066 0x7f4448800b116a 0x16144ee88bf05d2 0x1a0a0fec0051186)) (q (w 0x303431742798b0a 0x12dc2e9858f1162 0x2e3c12f826b1066 0x203c402875d149a) (w 0x5fc0bd86fd04f2 0x230c2c289dd117e 0xba60fe889d000a 0x20344ee8279117d))))))) (q (q (q (q (q (q (w 0x22ec1368b8f0eb6 0x7f444e858505d2 0x1a0c5e8856a83fb 0x2934402827885d3) (w 0x5ec45885e90ad6 0x231c45d858502fe 0x22fc0fe889103ca 0x3a40cc41e593ba)) (q (w 0x19f40f2419985d6 0x1f0c0e085a705c6 0x66417582a501c2 0x1446181fd1122) (w 0x160fe8891165e 0x1f0c0e0806d13a5 0xbac00280e101d2 0x3a43e14005965e))) (q (q (w 0x19fc671419981c2 0x7965af89dd117e 0x2c720fec4b10c59 0xbb40f24279838e) (w 0xbae37e8a4e83cb 0x73a2fcc4b70175 0x1bc17187c3183a 0x1415282ed00f2)) (q (w 0x662002c67f03ca 0x1417681051406 0x164ee88bf19c6 0x41a082c0170f85) (w 0x2d1c14a41e5929e 0x84c0368069063a 0x3a4113824d156a 0x333c1f0819901ce)))) (q (q (q (w 0xd5438082cd07ce 0x89e45a817705fa 0x93645f86f91435 0x26dc24684c70209) (w 0x146c28a88b509c6 0x2a445c4825b198e 0x5dc33b86eb0d46 0x127400b4105916a)) (q (w 0x150429e851b0a2a 0x9b45c742cd916a 0x2d14458431d8b1a 0x1a0c2c287998b16) (w 0x231c53c89a5100a 0xc0445f8891020a 0x22640be817b060a 0x89c44e8669000a))) (q (q (w 0x1e6444841059406 0x66457947998b0a 0x414501879913a7 0xdc45cb4799800a) (w 0x5ec53c8c3d118e 0x269464c4a1b82fa 0x1bf43cc8a1b149f 0x1444c8227113a)) (q (w 0xb1c1168a9e8f33 0x96c54c8a010586 0x5dc3758a911712 0x15e2163c669116a) (w 0x152462f857f1766 0x16142c388b10832 0x201418e86831122 0x29e43bf89a50eb6))))) (q (q (q (q (w 0x5f40bd82c7118e 0x15aa163c0051132 0x17a42c3877f0fc2 0x19ec46388b114f2) (w 0x1e6445d82c70cee 0x22640bf817d02f6 0x664113889d000a 0x41412681051406)) (q (w 0x17a466d41058cd2 0x16140bf817b0ad6 0xd5453c889c8333 0x6643f187830a96) (w 0x1a4c33788c71162 0x5ec37c89ff14ae 0x1444c866902fa 0x22fc0828ce2844f))) (q (q (w 0x338445f4227844e 0x22b41138305049b 0x67c56d4105820a 0xb1e26387c2844f) (w 0x15aa18ec5491785 0x293466e454b97b6 0x1b523ccc17f02f6 0x19542754a018efa)) (q (w 0x29342b54a1b8dca 0x295c53c88c6953f 0x1444c817d02f6 0x2ad6581889d0cca) (w 0x22c40cc8a57118d 0x1bbc34641998b22 0x19bc348468d8cda 0x1c0c45d85e91162)))) (q (q (q (w 0x1a641be86d50d26 0x20b40cc868d118e 0x2ad43bf87830fc2 0x1444c8b03113a) (w 0x1633281051186 0x5fc0be84bb0f49 0x161828004820b 0x6660bf817b19c9)) (q (w 0x22fa126c0050499 0x1e644024ab589da 0x22b400288bf0d06 0x280c4e94799849a) (w 0x2244180824d115a 0x1445f87990b16 0x9344568bef1162 0x18400581de800b))) (q (q (w 0x2252126c17902f6 0x7e23ccc0050ae2 0x1f0c1098077032a 0xaac0e081bb04fe) (w 0x5dc51282dd055a 0x1a0a0cac3a1116a 0x11a421d41c18b1a 0x231c0cc88b093a7)) (q (w 0x2272566c66d0cde 0x316444e4b1d9556 0x19b44638aab165f 0x2d0e002889502f6) (w 0x1ff434b86ef0dbd 0x15c446383710eda 0x5f40bd8aab1546 0x12ec002889502fe)))))) (q (q (q (q (q (w 0x2d0e5978b431152 0x2d0a5a2c5fd181d 0x2d0e4548ab50b52 0x22542b88c3f1139) (w 0x231c3bd8a2f000a 0x41427688bf0d32 0x4164548b430ef6 0x226467089dd117d)) (q (w 0xbe43484105820a 0x1bf463942f98ce6 0x97c19283de9687 0x30f45c782b706e2) (w 0x5f43c1875d0e4a 0x2d66002889502f2 0x1e94463877b1555 0x5f40bd86970d46))) (q (q (w 0x2d7e002889502fe 0x5e40be81db0575 0x308a0edc005112a 0x2d6458e4b9785f6) (w 0x224456687e30f06 0x27cc2c288bb118e 0x1a3c3498a0f14ae 0x27ce002889502f6)) (q (w 0x215452bc51f0d89 0xaec15b80d7064a 0x1444a817902fa 0xdc433686de959b) (w 0x26945558aa3118e 0x22745af8acd0eda 0x2e5c44c89f30616 0x225425d817b0df2)))) (q (q (q (w 0x230c55a8661000a 0x3202082c8a9020a 0x9d405049f3945e 0x2c761c183c8956b) (w 0x45a13cc67d04f1 0x165c5a241178556 0x19c42d1868a968b 0x2d663318105115a)) (q (w 0x2d7e34c88210d69 0x22c25acc70316b1 0x1db4526859119ca 0x2d6445d817f02f6) (w 0x2fbc4584bb38b0a 0x22b41368b8f0b12 0x1d6c5ac88bb020a 0x321c4564b598ee6))) (q (q (w 0x2d644488663020a 0x2d665ac88910b56 0x1bec4564b2f965e 0x198c5ac889d020a) (w 0x1bc45d988c68df7 0x2d6444e8b2f0df6 0x230a0edc1db0de3 0xe6445645718ae2)) (q (w 0x15c21ccc1db020a 0x22740ed868b0cc2 0x19c437885a90732 0x4144568005112a) (w 0x101403c843683b7 0x4145f788ac8733 0x41450188ac8ae3 0x161c65181988de3))))) (q (q (q (q (w 0x22fa0ccc1db117e 0x139a37dc1db1946 0x15b42048399058e 0x161c0bf817b0df6) (w 0x19dc37881db117e 0x15c44588199118e 0x2242163c105115a 0x5ec030808103be)) (q (w 0x1954272439982f2 0x22b44548acd0c96 0xb1c45d46f1820a 0x18cc2448610858f) (w 0x84c2ed86fb8c56 0x22d40bb839d072e 0xb740dd8b748bb7 0xa2c0ca85db07be))) (q (q (w 0x5de17988b502ee 0x2ee415d80611501 0x1a0c407875d0e4a 0x22c40bb88910b16) (w 0x1444a817902fa 0x76c45f82f3058e 0x1840ef41778ae2 0x6ee1268100832b)) (q (w 0x2bca126c9f30575 0x27c22edc307019e 0xc1c14585db189e 0x1444a817902f6) (w 0x5de0bb8899058e 0x22540bc817d0499 0x9360ed88bf000a 0x76c45f858b0375)))) (q (q (q (w 0x22fc2c5824d019e 0x22c40bb889103b6 0x12dc2a041778ae2 0xf240b988330377) (w 0x9360028895066a 0x21542edc51f0489 0x1bc45178791049a 0x199c1638177113a)) (q (w 0x17416687c2849b 0x139432e84c705ce 0x231c1be88990cfe 0x9341b88bb109c6) (w 0x4144568177113a 0x9362c98177858e 0x29342b585e70db5 0x16140bf817b100a))) (q (q (w 0x414456867702ee 0x5dc2c286830d46 0x66446381db117e 0x5fe45d824d1162) (w 0x230c0bf85a502ed 0x5fe2c3868282ef 0x21fc15d41999162 0x203c3ae87250732)) (q (w 0x5e40be858d0382 0x30ec45d8005112a 0x2bd2126c1db117e 0x93444882c7860e) (w 0xb362b888b0849b 0x28bc40385710331 0x22ec126889d0f32 0x76c45f81771876)))))))) (q (q (q (q (q (q (q (w 0x464356865e82ef 0x36a0cccaeb0562 0xbdc57a424d819e 0x269453c88990733) (w 0x5e412682bb0eda 0xb1c44e817b02fa 0x22c20bdc005112a 0x1a0c27185870832)) (q (w 0x22743cc8a2f100e 0x1bcc37a88c31176 0x5dc08288ad0dd6 0x76c45f817b118e) (w 0x22fc2c582cc820b 0x5de082889103b6 0x1c945dc8a070575 0x5dc341880f0eba))) (q (q (w 0x414448817902fa 0x1444a81db117e 0x4161f88546800b 0x1e220bbc3f10f0d) (w 0xfc43d1417987e2 0x5f623b8ca082f7 0x272a0edc66717c9 0x16e465c42cd8dee)) (q (w 0x15c63358cac8a8f 0x30a356c3011841 0x5bc08640c381a2 0x1bc62dc8b92821b) (w 0x2fb23c3c6631979 0x19342c0478984d2 0xaa4356457d8afa 0x1ab62d187868b03)))) (q (q (q (w 0xffa3c3c021178d 0x147c42f43ff800a 0x1e8e3d587e68f33 0x15aa3d5c4b30a85) (w 0x8f411d87c3952a 0x6400880ec8477 0x3cc15182d68fcf 0x215607081029067)) (q (w 0x2c2a448c6070dc9 0x147c36448958b86 0x8e412186209133 0x14fe24e853e8487) (w 0xf1a44ec3a70dbd 0xdf414d88a997d2 0x9641178cc4915b 0x59c0b281470292))) (q (q (w 0xb4c02580fa84b3 0x17427148b185aa 0x22ee02b84e2916b 0x267c45fc9d70d05) (w 0x208e41186d89187 0x231e33d84191619 0x267e1c780f705b1 0x272e34f85250da5)) (q (w 0x14292852b139d 0x12bc252801693af 0x19c437b89e293e3 0x446002811093c7) (w 0x2c624f9c005164d 0x144204a07800a 0x1dde00287769083 0x3a386c0050e19))))) (q (q (q (q (w 0x14387400f800a 0x1c6e002871a8e1f 0x1c5a388c0050e21 0x143b34717800a) (w 0x1da600287688ecf 0x1c523b1c0050ec5 0x143944715800a 0x7fe00281fe8e53)) (q (w 0x20d24e7c005139d 0x146644835800a 0x2b360028cbe9503 0xbe2002c00519a5) (w 0x3944a44aeb8b56 0x1d540db4af381be 0x164c18e47558e2e 0x2c2e38b8766863b))) (q (q (w 0x15240e185950af5 0x2c9e5ec882c9633 0x2cbe11682210c59 0x1d3e0c787170e9d) (w 0x6d63b187530369 0x2d66336866f12f5 0x110a2ecc5d91235 0x18ec2b5491b8e36)) (q (w 0xe345008aa2971f 0x297a5c9c1b10bea 0x60c0df4bb1898e 0x32c27f8124837f) (w 0x2ece45d810089ff 0x22d645a88bb13d9 0x197432782f305c1 0x1d843e2851093db)))) (q (q (q (w 0xae4015874e9773 0xbf460f474f856e 0x1b4c23f861a9787 0x1fdc40289b90bde) (w 0x108c2bf4bc7901a 0x2b925e8c67b038a 0x269c517850d01ae 0x2f661d586e495cb)) (q (w 0x11a623984690a75 0xdec16a8a0d1331 0x2f9619a8c8297b7 0x31aa5f4c3d3167d) (w 0x170c2768bd70b26 0x1714229844f0892 0x170c258862897db 0x2fb44c14c0d8b82))) (q (q (w 0x2c625f4cbe917db 0xd0c4354b198cfa 0x2fa65f48958981f 0x221a60ec0cf1421) (w 0x163c2bd4c218dc6 0x15ec02e85789847 0x1e9a61ec5c50b86 0x3a45ab4c3f82ee)) (q (w 0x171c33486c296af 0x13b44ac4c4f8b82 0x215464587c098bf 0xf461e883d316ae) (w 0x41a5abcc5f12cd 0x32660f08c8780c2 0x6b4169877f0eb6 0xf4c6454ca18536)))))) (q (q (q (q (q (w 0x32b61e98af49947 0xab4528880316ad 0x32e4650890e9973 0x32b446e81cf0b16) (w 0x83412f8ca30f82 0x2fa44b983d306e2 0x782650c3d111ee 0x23740d68aa30ef2)) (q (w 0x161412f806103de 0x2fa44b98371020e 0x260c34983d111ee 0xf461eb83d31942) (w 0xb8c02a81ef039d 0x19cc3478649020e 0x260c34983d1121e 0xf5c1e9820d1942))) (q (q (w 0x317c4c141ef97d2 0xf4c54181ee87a3 0xf5e0d68aa283df 0x1a0a3bcc6991359) (w 0x14a45034be99486 0x1a0a62fc6d5133a 0x78a40dc6991036 0x1694606400b8016)) (q (w 0x162464c4ca18e0e 0x243a64cc8dd12fe 0x32640d281ad05ba 0x237465081ef04be) (w 0x19c45a743db87b6 0x1a0c38289829933 0x16241ed875b101a 0xf6e46e8ca112fe)))) (q (q (q (w 0x171c36e867716a9 0x12542a04b558b86 0x262c2f486211947 0x20343fb858916aa) (w 0x256446e897f0382 0x32840f7825f1306 0x17344e741ef87b6 0xf6c1858b0096ab)) (q (w 0x6b40f041ef83de 0x328618381ee87b7 0x7be6508af503dd 0x2afa3facbe90fe9) (w 0x25ca17ac69305ea 0xbd255fc1ef0b22 0x2afc2bd8c3d0e0a 0x25cc33785c50b86))) (q (q (w 0xd1c62742f583de 0x153a55fc987041a 0x81c020c5510082 0x1e925f4c5c50b82) (w 0x3a43e04c3d8986 0x16c0b54ca181c2 0x32e61858b3e995b 0x2cd265eccad110d)) (q (w 0xc941a38cbf8d32 0x33161798102868f 0x25cc4ac82f517d9 0x168414941ef83de) (w 0x13b44b38c6b0b32 0x171410685c3040e 0xbd64c1895903de 0x167c2bd81e7167d))))) (q (q (q (q (w 0xbd433785c50b86 0x1c0c25b86288b3f 0x167c14882930b2e 0x8342e1820705ea) (w 0x2a9a17ac1ef0b82 0x37c1fa405b80b6 0x2a922cfc10101ca 0xb4a552c5c50b82)) (q (w 0x20143c189b915ba 0x22644354bed901e 0x294652884e49993 0x1b92667c6e51315) (w 0x2a92669c5c30b8e 0x137416c4aa58cd6 0xdc41be8cce99b7 0x262a667c5c30b8e))) (q (q (w 0x97c6678c7d0cee 0x1f02667c1ef124a 0xb7266ec06d10aa 0xdc4667890f05ee) (w 0x7bc492825f078e 0x337e3338898999f 0xcd419b886b130e 0x24942e085c7064a)) (q (w 0x29644354ce183de 0x262c4c38ab10a1a 0x226c37e841b07ea 0x25fc606894d0de6) (w 0x269c52186830b0e 0x338466787910f26 0x23dc5ab89590102 0xbd44b988b9154a)))) (q (q (q (w 0x171c33b86da94b3 0x19844f44c0d8b86 0xc3453d49e98cda 0x29ee52c89830cda) (w 0x333e19383330ed1 0x33860a580370291 0x151a4fdc9fb078d 0x6cc2f98ce3959a)) (q (w 0x281415c86b31562 0x28bc4d38aa30daa 0x1e3c3c889a51372 0x1a641be829b078e) (w 0x39c1b54ce5866e 0x261a673c2c50592 0x1a4c4ac8ce50df2 0x154417c81ed121e))) (q (q (w 0x262c55288f70cc6 0x170452c898314f6 0x249412f893d0b8a 0x7b617a897303de) (w 0xa4c17cc7030d25 0xc140f7820d040e 0x10e252cc66317d2 0xa7c3bb4a7b80fe)) (q (w 0x7b452c4ce9853a 0x6b45da8a7894b3 0x2014526880f0f06 0x103c38d87a0976b) (w 0x9c15184dd0906 0x77416c86d5008e 0x30ac1ed8a79176a 0x1e0c34c81ad06fa))))))) (q (q (q (q (q (q (w 0x20144dc880f0eba 0xfca38dc58b0d06 0x10cc03a8b0f00d6 0xa4c214889a80eb) (w 0x1f040f7820d040e 0x2ec43e087d10836 0x243c45c80750836 0x18a437e89870e36)) (q (w 0x170c2e08291096e 0x260c10682070526 0x25cc0f688dd14b2 0x97c0f7892505ea) (w 0x29644c18b57127a 0x1c6e2048a7a80eb 0x170c25b86f30c51 0x39c5364a598b82))) (q (q (w 0x1d452c898a96af 0x7bc0f682910526 0xa4a03ac20d040e 0x83410381d30b4a) (w 0x21aa0f6c07503de 0x16b446e4a5981ce 0xb1203ac07503da 0x7720f6c6410ca2)) (q (w 0x13b44c142c58eee 0x336e3c18cda99d7 0xdf44078bb517da 0x7a40834bed835a) (w 0xa4c03a81e783ce 0x7a60f7820d040e 0xa440f485a500d5 0x73c02e81ef040e)))) (q (q (q (w 0x79c03a82f5041a 0x1da43f8406b80ea 0x79e2f689ce80eb 0x7a64d2826d06b5) (w 0x7be186830517d1 0x7ba17ac6990d65 0x1c140f7c6930cc6 0x1fc637c81ee86b7)) (q (w 0x1d3a676c26d11b9 0xf5c15c82d50182 0x2aac56181b30536 0x1c943c18699066e) (w 0x1de441389a7105a 0x2a946764cef86fa 0x29645254aa5878e 0x23dc3288325067a))) (q (q (w 0x25cc339890f19de 0x25fc377898b0cde 0x24943f889870e06 0x2a9449e81ef06b6) (w 0x20b43cb8cef11ee 0x25cc487837d0ef2 0x249449e866f0ce6 0x262c381897f06b6)) (q (w 0x1fc44c381ef0dde 0x198c63c8be883df 0x7be2d481ef15ee 0x2ff21adc07d1091) (w 0x28241e347f19506 0xada52cc7791497 0x1c543f24aa5853a 0x2fa63bb856c8fcb))))) (q (q (q (q (w 0x226263cc377179d 0x17042e3866906c2 0x1d8c0d5871099db 0xc7633d831c99e3) (w 0x334a679c26d078d 0x13d43584cd38cee 0x337c4354cf58d36 0x33de3758c0c99bf)) (q (w 0x2c1210cc219139d 0x22fc4ce4cf98d32 0x33f613483c699f7 0xcd466f4cff8676) (w 0x1704333855699bf 0x1ca43a84d018b8a 0x340e22c86228ea3 0x172c35884590c35))) (q (q (w 0x20343fb8807134e 0x6de3a881b69a0b 0xddc3b347518be2 0x32840814d078702) (w 0x2ccc4d64ca19916 0xf460f783d09a13 0x131c1a98b290f81 0x259c33f865f05c6)) (q (w 0x19a42e285c707a2 0x2afa685c2a505da 0x2aa55fc9870e02 0x49402d80e114da) (w 0x113c553816709c6 0xee44c38ced08a6 0x16e55f820d0422 0x237403e8301020d)))) (q (q (q (w 0x260c511826d1092 0x1bf44bf444f83de 0xf341928c4f089e 0x16c443816f1332) (w 0x259c341880f0f2e 0x342c487837d07a2 0x21ac0f789830d9a 0x2afc492898719da)) (q (w 0x3fc073812480b7 0x6402c805502ca 0x114c108820d039e 0x1fc40838a8319ba) (w 0x19fc17282e30776 0xbb415283d112ce 0x1b34108820d1172 0x1de420c897281ff))) (q (q (w 0x49649284e306fa 0x19ec21181cd1845 0x170c0e98bb512e6 0x138c20485c5041a) (w 0x259c092897f124a 0x26e407f890f07a2 0x7bc4c18683100a 0x2a0c66e405b80b6)) (q (w 0x16c46e8301020e 0xdc41cf8c2080b7 0x2a0c45d87c081ff 0xbf46504125820e) (w 0x7bc675405b80b6 0x6340c58776841b 0x24f42db81e303c2 0xf401f8d008777)))))) (q (q (q (q (q (w 0xcc01a8d00889f 0x113e3e0844f0202 0x402229c32519bd 0x31f4067827106b6) (w 0x1a0c4078797126a 0x171c22981ef1306 0x32b4271435b8b82 0x114e1b88383110e)) (q (w 0x19fc443c64709c9 0xf1c19283351992 0x9b45d8844f08a6 0x17042e382f711ba) (w 0x23dc341880f0f2e 0x24940f7898300b6 0x1f0406384e4889f 0x41c5418103129e))) (q (q (w 0x18ba063c67f089e 0x113e4bf86fd0962 0x1ac2e085c3018e 0x114e3a886d8818f) (w 0xd6e02d835b11ed 0x25cc33d84190b05 0x170c1ad88dd07ae 0xdf455581a50b8a)) (q (w 0x2494341880f0f06 0x31c48781ef1306 0x259c227805b11ee 0x17042e1898707a2) (w 0x24c0a640c780d6 0x21ac572895886b7 0xb9a2c1c0df089f 0xeec0d289730cfa)))) (q (q (q (w 0xf1c1b8837703c2 0x1a0c407875d0f2e 0x21221ddc1ef1306 0x1841dd826b14da) (w 0x2fc15685830202 0x1a0c40383370f82 0x7bc4c1805b11ee 0x62c42043bb91ba)) (q (w 0x1d4649e85b7057a 0x404435806906b5 0xe043a880cf0266 0x112410383cf078e) (w 0x4021adc0450a0a 0x210442480cf00d2 0xd6c1338baf04d6 0x24f42db83bb008a))) (q (q (w 0x1a6440787250f2e 0x201c4d383371562 0x23dc34188051372 0x23740f7898300b6) (w 0x2df4227444985ee 0xcdc55885050892 0x23dc3418807134e 0x11260f7898300b6)) (q (w 0x1141ad8baf0ea1 0x2a0c08183bb019e 0x2ac434c872511ba 0x20144dc83370892) (w 0x203c3cb8807134e 0x7bc4c188f70d06 0x81c10886af06ce 0xd6e49280c700b6))))) (q (q (q (q (w 0x1b41ddc5830f81 0xd6c0838a830206 0x260c34188070892 0x23dc492833703de) (w 0x84406386af06ce 0x2ee2103c05b040e 0x151c0258133159a 0x1b541e4848509ea)) (q (w 0x2aac615893505aa 0x81c487829b06fa 0xcdc3598ab108c6 0x269c4dc80c70d32) (w 0x201c40287970f06 0x16dc4928683101e 0x260c02d88f7127a 0x199c32f40c783de))) (q (q (w 0x40c07684c7055a 0x8344b3867f1506 0x17142e382f314ca 0x1c044ac805b00d6) (w 0x1c0428f8c84840f 0x7bc49a89828423 0x221a1adc05b11ee 0xd6c19286c30c82)) (q (w 0x21ac06b820d12ce 0x2564103890f0422 0x23dc2e085c70e02 0x2ca41dd420780b6) (w 0xc9416e8a830206 0x201c03580ff07ba 0x261c34188051372 0x260c02d88f7040e)))) (q (q (q (w 0x303a07fc2f303de 0x253c3e0858301be 0x259c0838a830206 0x1a0c40382f301fe) (w 0x16c47b8207130e 0x78a07fc1ef1306 0x1c5c03087671742 0xad406980d90202)) (q (w 0x1e0c49e85b7019e 0x20144dc880f0eba 0x8360f789830d06 0x33c29d842d0201) (w 0x260c35a89350a0a 0x6521adc4e303de 0xad410681010356 0x1a0c407875d019e))) (w 0x32f20cac1ef1306 0x25cc1eb8371071e 0x39406f8bfd0f82 0x106c4e31172))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3456759799952514301659015063176339587286056964),(3,1491011),(5,4464580466589988847624),(6,114912858194079),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(32,73753182904654541010337960),(40,130868802688602808906743815),(45,129204764008552),(53,1925297),(56,15385134050509878386741),(57,9933299845),(58,1652879341253935148),(80,7674638264415529607304),(89,673463562728653939856134774792),(97,124824616379946375282081811),(99,129205502206056),(100,1153058410181042407),(109,1384596),(113,968373436358566035),(117,8892267485168961421448),(127,1058452027586109544),(130,27112816739),(134,26296534901074886576562205),(136,3166850113202627131669033295454382120826470417),(139,75564874335441879613825181),(144,135254360342735),(145,19647332235249081641074710),(146,129207046176914),(160,111225344864159681416273961),(187,26643054691),(188,27381252195),(189,26374619235),(190,138554573168781),(191,206716307120231),(199,1315075283132653572),(200,1315079681447600132),(202,319886528509696308219765536822955792998421),(204,345768760463617649278324521429855204778139),(209,810742502202318980),(218,262460819745340580137078677510),(219,262474118076930293647676858374),(220,10847144912193109417990),(221,17181843601),(223,8634116660276118233255),(224,206716307120169),(230,819750800968704134),(231,1035923583082487942),(232,1035927981531652230),(237,1153060609002537147),(242,118209849516167),(243,18777597050402363529304283675741339692),(244,11474383756343523115049),(246,1112492474403037348),(247,2040043),(254,1085498367919587504),(255,1806001728584532012),(259,1139539911294050408),(261,1135012671898681519),(262,6288128873936037713184480584704041),(264,139104060186781),(268,2150158270771006118243477641109550),(274,8154397711225463095432),(275,1139538264241643693),(285,886458763716739078921877053478),(288,1396146124410445839),(289,13577312602188096593959),(290,17181843676),(292,128452426897000134244352014),(294,1384469),(300,70730277744518800268804244),(316,1071984270166646959),(319,8633945523490613698722),(322,633896029395852146904256495761),(323,8892384591956164354210),(343,76473634987712128721838227),(344,100067639189659),(352,73753182904654541614424245),(353,846777897163456660),(354,3300654586388159899674493626128887334977028100),(355,1581225),(358,1139547611097432248),(366,104465954168998),(367,37783396443433098956496925),(370,1107989974287311029),(372,4464607518978239905830),(373,1139543212849692880),(375,140754199961781),(378,1711437685778645052),(380,136905372795064),(383,1387141674270367764),(385,17181909161),(388,17181909223),(394,130870721258093759498174490),(398,15973802199),(399,17181565073),(400,11363487112521276694548),(401,114362497957957),(408,1711436584052023325),(419,940892767501369921841813692445),(420,8633945525139679756445),(424,9335106447525364908189),(425,1098979476296319109),(427,9408893426019830349981),(429,7707897546190473929630236776259637),(434,1139547611433173224),(436,1135012671898681500),(438,1135011022027219100),(439,26296424243129542303277076),(458,120897230824728158263427102),(460,1499305),(461,9408893426020367302818),(466,140202498195649),(469,9408893424920318804130),(482,26296534923593984560586772),(485,96718751334932020552007711),(488,1925207),(491,11437445230550093045801),(493,89464348038150891925479432),(497,14130701413602044952646),(500,67),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(511,2804215883863232135172),(519,1468220762757849094),(520,1468229558850871302),(528,14430101639),(530,1035945575865442438),(536,15637979320),(545,15053020595190753755202),(547,923326993851793540),(549,932334193106534532),(552,986377388634980484),(553,4259615215139240485220865424843643496329175046),(554,119860593524899),(559,14020088513049064480837),(562,1099005867595538637),(564,1941709),(574,1468229559052197894),(612,986386185466314899),(613,117661905412242),(625,1761478),(628,17114521735),(636,126035018123768025208995866),(638,1044953324808372359),(639,116010960257179),(640,1704029),(659,122407650373614628820762655),(671,17181671631),(677,314470019275912684102266372134),(681,129757942939812),(684,3456788386828252150479121184780894575161032708),(696,846779546632364201),(697,968378385771675814),(698,75264709141079201391853694),(702,1071984270166769830),(704,12148088979),(719,896305396825784454),(730,1044962120297414791),(743,1639371844329504812),(744,1639378441399271468),(748,9445872508952140120269),(749,140754468872349),(753,4949494796995665243008928180404356),(754,1135039063399170220),(763,13503521126143398363182),(764,1085464276951482504),(765,13503584176538181550126),(773,1144046262788341966),(774,1080995317645164718),(775,1144046262788145326),(776,1144045712428351662),(787,636377351706853698213279768712),(792,77380661380308928101482672),(799,13245334237813953413158),(838,1148554810553598136),(841,140754200363192),(842,1153058409374285864),(853,1148555905367113890),(854,9335174030110164943016),(867,1153060608667254972),(869,140202162667718),(880,140754603065534),(881,14093884498192089202719),(883,140204444647665),(884,140204713058524),(888,37480722203628425615786028),(893,633902075796053850299794063534),(901,8633995070234212688029),(902,1751936540138848260),(903,1769950938648330244),(904,1787965337157812228),(905,1121526065158439108),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,127557308653639),(910,945855437886095507),(911,15385147558008749203476),(912,12655038443398636167190),(913,3514653),(914,3547445),(915,15237506058024618049606),(916,1769972931565568044),(919,3318029),(920,3481873),(921,124826092160020613624643610),(923,3252501),(924,3252503),(926,101709120962600),(927,3318043),(928,2629917),(929,140754200461543),(930,111225861422538290530746416),(931,3383583),(932,3318049),(934,3252517),(935,6247145584145743035067464222392326),(937,3252519),(938,252559716987521837668862312452),(939,10957861432924002074662),(940,11843278096073809510408),(941,3481897),(942,3547433),(943,126035017979635242799349786),(944,14352044320389790793794),(945,1783483730447679532),(946,14499618272979467206722),(947,1819512527466643500),(948,1842030525603495980),(949,14794766178158820032578),(951,7748434239113395339411),(952,3121461),(955,2150190453584585897409895756611588),(956,14093884498193834369086),(958,3137847),(961,3547447),(962,14942340130748496445506),(963,8634058124478226407589),(964,4612194975767178092576),(966,1148553160883462334),(971,3547457),(972,1139532214645030940),(973,1711437685778645084),(975,3318087),(977,2990417),(978,1878068121400131634),(979,14610298737421724516418),(980,3252569),(981,17181671569),(982,3318109),(983,3318111),(985,12544781312374891642900),(986,3514709),(987,10671571007),(988,3383639),(989,3449175),(990,3514711),(992,129202415255684),(993,886458763938104537795170590758),(996,80273342496875),(998,756685010740740136),(999,80273342496852),(1000,1044949475913769093),(1001,864771401797632064),(1002,1134987379439861884),(1003,1143994578694602878),(1004,1080944183911415920),(1005,12349317253),(1007,3449191),(1008,3481959),(1010,1643872141999194156),(1011,98966516703367),(1013,963850593599782998),(1015,819735405523927094),(1016,127008022921378),(1018,24764162152),(1019,3481969),(1020,1035908187637710950),(1022,1860053722890649650),(1023,810728206269186100),(1024,657604719426961424),(1025,69521167673649961752740008),(1028,3121529),(1029,118209849516195),(1032,4464580475937112850464),(1033,38387859353240412604334111),(1035,1387176309222187028),(1036,16175128711),(1037,4686036011203080978492),(1039,15790975927630359339028),(1041,314470926191642825358326612016),(1042,1134992872366907445),(1049,1396163716931960851),(1050,51177427936563469212387987540404125700),(1054,8855301925678172479529),(1055,16980582646),(1056,51177427936563469212387987541813526534),(1066,12349513875),(1072,9187586568371612090537),(1073,1117012568181407864),(1087,1114133),(1096,9408965512754147868847),(1098,9408915964908889538722),(1100,9335178535360133562525),(1101,16174350469),(1102,9445881521099733737631),(1104,114362497958021),(1105,11843372695856515293204),(1107,37782068102212808392048669),(1108,19647332235249081641205782),(1110,38385793119740276307787798),(1112,767606847874518221259964399634),(1114,14429569159),(1119,25703686248),(1121,38388007003775639509983263),(1123,15503941847),(1129,11437373174605322534943),(1142,8560329705973257527462),(1153,15503909011),(1154,4686035992508094652447),(1164,61149619874779626261293144548225712176),(1165,262470492037476332790507159556),(1176,1153054011731804365),(1178,4464580473187998277652),(1179,1148524020201087142),(1180,77077654905422054654574754),(1181,1286277),(1183,4464580475937247166496),(1184,36573843258872980180303901),(1186,38387859353240413409640479),(1188,1116972980930379896),(1189,13221953669),(1190,132504440086664),(1191,968375087236456583),(1192,8855473082259450224692),(1218,208924121587772),(1228,11806208974138932191261),(1229,8855473083358559150134),(1230,1720444885033271358),(1231,11437553330685045162015),(1232,779213455781740692),(1233,108313439240333),(1234,3383607),(1235,3416445),(1236,131401304367238),(1237,1071984270166614182),(1238,14093884496544566927422),(1239,140754603065555),(1240,66498963570875804693971084),(1241,1396149973036736534),(1242,11437373172956055117855),(1243,17114521810),(1244,3383679),(1245,38388006882168002063015965),(1246,38388006850642804872568861),(1247,6936791010669057171596),(1248,1761487),(1249,981885336094474395),(1250,101712879157288),(1251,1067452076055724084),(1252,141303955292224),(1253,1720444884026613847),(1254,74772428357672),(1255,262470492037476332793191841836),(1256,8633945526239057166495),(1257,1067480668794552456),(1258,3416349),(1259,2576128491667288936085707345477676),(1260,810716110701101096),(1261,1396146124611698710),(1262,2039991),(1263,4464607518978239905862),(1264,12950091770787864870978),(1265,1139547611097530583),(1266,17114562753),(1267,101712879058984),(1268,140204713124072),(1269,111225640025578959729721392),(1270,116011430297783),(1271,2548021),(1272,1053962173599064197),(1273,172884213875445638383925584918761343156265),(1274,140200014946463),(1275,3416405),(1276,9076843046387410722982),(1277,1391648023146627120),(1278,15503909074),(1279,139104933036216),(1280,1400689311288770622),(1281,1761415),(1282,14093884496543291547703),(1283,314470321470415540720478142508),(1284,3137857),(1285,132506722025608),(1286,2629943),(1287,16712081592),(1288,1387138925356941332),(1289,136905774579798),(1290,17181663387),(1291,3023207),(1292,1153060609002799292),(1293,9408947493956518199486),(1294,139104663568436),(1295,136905708437673),(1296,968383332164452484),(1297,36574175475913290428973073),(1298,1148522370933645490),(1299,1153060609606459549),(1300,101708449873960),(1301,127557107761288),(1302,1053947328648847525),(1303,3416373),(1304,101712006660136),(1305,9445872508950931939516),(1306,11806208975237504303121),(1307,9334881264245931221140),(1308,855785096552505513),(1309,38388006850631808615448607),(1310,140204713099502),(1311,135254360244403),(1312,1044936279962443912),(1313,3449209),(1314,3088705),(1315,21542936680),(1316,36573843258876828940754973),(1317,1724914395572043824),(1318,3383655),(1319,20871848040),(1320,1108003718182658214),(1321,139102919516314),(1322,855771350375227534),(1323,9445872513900344737949),(1324,314474553079777614144354091056),(1325,1144045712428294318),(1326,1126020867819806867),(1327,14430126263),(1328,69521167678153561380028550),(1329,8892199939422498898056),(1331,38385793119740276106379296),(1332,9003056067341779640453),(1333,1391681012522254396),(1334,1212561),(1335,1507473),(1336,314474552304843223513463930918),(1337,9003056067342652514500),(1338,136901613486132),(1339,136901613240372),(1340,11437553318590417354790),(1341,127557309087889),(1342,3121473),(1343,38388006873149807692054560),(1344,34714098371530974360876913147404806476809793323014),(1345,1507461),(1346,77078097897519443577815218),(1347,1445724208050700348),(1348,37783433282875301464260644),(1349,1387154318989631508),(1350,2271904730338006202848682145497134),(1351,1099008067021586469),(1352,1153061709319946478),(1353,38387896201690914952200230),(1354,1396170314471628838),(1355,623995533130319276180722254020),(1356,9335106447525834768546),(1357,1387141674270367780),(1358,1139531116677685405),(1359,15237506058024618049574),(1360,9335151507164628623556),(1361,1396149973036736550),(1362,1387141674538803236),(1363,9371810780640143728782),(1364,42207978943119045691711682398576197780),(1365,11437553318590417379366),(1366,1099005867595431973),(1367,42041825443638678169279933591151755396),(1368,1711437685778513980),(1369,633898146528692004547632316573),(1370,7674633757517367353480),(1371,140754200477928),(1372,19647332235247982129479712),(1373,19647332235247982129446932),(1374,9445818464106941382829),(1376,37783433354935644885319712),(1377,14020088513050473668653),(1378,38388006967726499579748405),(1379,950348591616041092),(1380,14765646023),(1381,277331515939624790701357154348),(1383,1950092727203282982),(1384,1720506462113882234),(1385,8633927506343123763357),(1386,1445724207111176252),(1387,9002839869819446468756),(1388,136901949841589),(1389,1139538264241578148),(1390,1720444882952634419),(1391,104464276234387),(1392,11437373174605322436639),(1393,1148555359906357407),(1394,15385147554160458506269),(1395,936828446616682629),(1396,11437274089915827929119),(1397,136905573720233),(1398,14020088513050473570349),(1399,9298023808193998979227),(1400,113260906021007),(1401,1116979029250982008),(1402,1507497),(1403,136905708339381),(1404,19647332212727234408218646),(1405,14093884496542821785631),(1406,16712007863),(1407,113260906135695),(1408,17181909176),(1409,16711688376),(1410,14093884496544566927454),(1411,3137895),(1412,136904701427878),(1413,262463237744553761983627837444),(1414,135254628819142),(1415,118210789040275),(1416,9445881521099733737655),(1417,1148555358362935479),(1418,9076694401758298259591),(1419,1144046262788087982),(1420,130857387352233),(1421,279807698323500495343442247728),(1422,11806488200064943783967),(1423,136905574113464),(1424,279807698323500495343442067494),(1425,810733703222796349),(1426,69521019982603231002116230),(1427,1724914395572043808),(1428,12349399175),(1429,63777626210742465494925444),(1430,12617996332615759978518),(1431,8892402627796626940069),(1432,633896029395834131955521437853),(1433,13208422760010325221446),(1434,14020088513048594579485),(1435,17181671629),(1436,17181941965),(1437,17181843663),(1438,17181663389),(1439,16711999672),(1440,16711606420),(1441,139105000104156),(1442,1148554810352263394),(1443,1153060609606951100),(1444,1080990362929848404),(1445,9076843046387410083975),(1446,1022420481855627428),(1447,16712122552),(1448,1067447680156934276),(1449,1085494518219325606),(1450,20771479616327491572077834781940203566),(1451,12147990673),(1452,136905774579814),(1453,1153054011597390000),(1454,9298023808193663434908),(1455,1945624866401779772),(1456,38387453479834795660148768),(1457,1044962121102721159),(1458,111225861386506744800010288),(1459,1080943079768596521),(1460,101167352111263),(1461,1153027619828457647),(1462,9298239956233342033961),(1463,1080943081043664937),(1464,132506654916744),(1465,1153054011597586608),(1466,9335106449725394895010),(1467,1108016365787996358),(1468,2097245),(1469,1720444885033402430),(1470,120958896808069),(1471,14093884498192089227295),(1472,9297978754048064987190),(1473,9298194926832661831741),(1474,1130537662727880868),(1475,1950094376806252576),(1476,1153061709319946430),(1477,11806425149670160670752),(1478,1657386792460812336),(1479,13208364209916566986790),(1480,1099005867930976420),(1481,4686022490505305563183),(1482,1396149973036482579),(1483,16980582583),(1484,13577880060690558484528),(1485,887303695062114436),(1486,108202698242201285109932073),(1487,981897982156210240),(1489,11437229051169969717255),(1490,1144034165945630846),(1491,13208440776058102145091),(1492,14093884496543291498527),(1493,1711436584052031547),(1494,1148555359906619582),(1495,1720444884831576111),(1496,14429905043),(1497,14429618311),(1498,933445176853336168330711982121),(1499,11437229051170506792998),(1500,262471399174598936929398964252),(1501,1711436584052072507),(1502,13208337187768711176199),(1503,1396220891536703526),(1504,1720444882952659003),(1505,12953493637),(1506,14020088513050137993261),(1507,113945944521174806136946767),(1508,89464347758918367367462917),(1509,16510542003),(1510,1761351),(1511,1720444884026376251),(1512,8560329705974398263431),(1513,70730204196258027511496836),(1514,15053047628335000698926),(1515,981902380337037398),(1516,631424986976139924153528844450),(1517,19647258425752038611853334),(1518,15237582613718174720022),(1519,1860056473280430142),(1520,1085494518219407496),(1521,38388006873149807557795872),(1522,11363577191111095369757),(1523,1080983771162443888),(1524,3991977687542609296293890848450006720660520964),(1525,1044949476517675141),(1526,933445176853336177676560818217),(1527,1892567),(1528,1044949476047986823),(1529,609136625549358428175966994566),(1530,127557309087877),(1531,255035295425001063863829135382),(1532,89464348038150891925479460),(1533,1080995317645164735),(1534,127008022741124),(1535,1720444885033402462),(1536,1148554810553671912),(1537,1144046262788169902),(1538,74961444515344891086233720),(1539,1468220762757849127),(1540,11437445232199360462895),(1541,11437445226701466550279),(1542,140754603040983),(1544,14020088513050138124341),(1545,2097359),(1546,927828944748675206),(1547,986375739904491654),(1548,12349243537),(1549,101166344470568),(1550,1387190602537803812),(1551,12349513861),(1554,17114800312),(1555,131404995559591),(1556,101165607035013),(1557,14093884498192558989367),(1558,810740302977540228),(1559,14093884491596093440062),(1560,9076870068535266394183),(1561,135805256892580),(1562,9003096603038974386349),(1563,1099008067021627556),(1564,136905037242564),(1565,2097393),(1566,15385134050510213890067),(1567,32040297801484556246286402),(1568,3088695),(1569,1044962121103302792),(1570,1148518522240155807),(1571,1212425),(1572,16980582620),(1573,1212551),(1574,9076870068535266394319),(1576,17181909238),(1577,16510574807),(1578,761937),(1579,16980582557),(1580,16712007873),(1581,1148545463832297679),(1582,1802385),(1583,519972560685230346670207241320874834755615),(1584,1153061709118578919),(1585,1802321),(1586,2089209),(1587,1802447),(1588,17181941917),(1589,1071984270166999255),(1590,1802445),(1591,140204444647656),(1592,1116998272919437460),(1593,1153060609606951132),(1594,132506722009224),(1595,10921224649951651635208),(1596,1720444884026400827),(1597,17114734800),(1598,11806488200064943972400),(1599,38387859353240412604325905),(1600,27918278760),(1601,11363577188362316300317),(1603,1507337),(1604,1153061706366836926),(1605,1507463),(1606,1121531563522007272),(1607,1121530463808979159),(1608,9335151512112833773732),(1609,119860593524820),(1610,16711999669),(1611,77380661420849021933371598),(1612,16711868600),(1613,1974492),(1614,1974365),(1615,1974405),(1617,2097233),(1618,99515802632276),(1619,86321663098964),(1620,1144046262788145329),(1621,1139548159376769178),(1623,114362498449541),(1624,13960323229),(1625,11437553318590417379350),(1626,1135039063399170237),(1627,8523251547150365376678),(1628,16711999681),(1629,616567892747024031441378246824),(1631,14020097521897116762141),(1632,981889732597473426),(1633,128657491894407),(1634,12953510036),(1635,5192923331761572821935160869372066),(1637,7600927857562304512143),(1638,8043640691087836856462),(1639,15089914069593136472110),(1640,14020088513049064284205),(1641,140203504885950),(1642,15385147558008279416877),(1643,131957436235919),(1644,1507349),(1645,130869725246509817381969958),(1648,990895282651873413),(1649,2211017883516157902312198535028742),(1650,2576175535806559587752570792615984),(1651,5111771392894694571468327621066916),(1652,2150190453584401461496005454520324),(1655,314474553079777614694311190581),(1656,17613609726801645310645872814238875652),(1657,11806425149670295044137),(1658,1711436585126060123),(1659,140204713009367),(1660,14093884498193834369118),(1661,4686036011203080994878),(1662,11806425149670295044141),(1663,11806479219254303899693),(1665,111225344855152483034046512),(1666,113945870734198511432958029),(1667,14905541226988472623148),(1668,7748766872050630666602952947974206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610518,get4 s2610518 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610518 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62421784290aa5 0x25621ddc4e30b82 0x4041dd8a11032a 0x203c3c18725041a) (w 0x260c02d88f70d06 0x37c092419583de 0x65446e83070206 0xd04197834310d6)) (q (w 0x243c1e8896706b6 0x1a0c40389a701fe 0x31c10389870d32 0x7bc4c1805b11ee) (w 0x31e0d2856e80b7 0x1bcc07fc4b70c5d 0x9b4135897f1092 0x65603585c10b86))) (q (q (w 0x335410b8c550c45 0xadc49e874f043a 0x201c55182d50096 0x1c9440687f70f06) (w 0xcdc14d8683101e 0x1f02103c1ef1306 0x2ecc08082cb0066 0xc9419e886b01ce)) (q (w 0xc0446e8195078e 0x131c40781250f2e 0x26dc34186470cba 0x33dc4c38cd306e2) (w 0x1bd449281ef1306 0x291c1e3420d981a 0xcdc0f78983032a 0x2ec417b8124832b)))) (q (q (q (w 0x83447b819511ba 0x334c1b886f5124a 0x49667b8987181a 0x243c49a80d3040d) (w 0x23dc19b8195024a 0x261c0f78983041a 0x2494669837119ee 0x1bd44ac86f312fe)) (q (w 0x262c1e88967181a 0x7f44bf405b80b6 0x1ac2e085c30b0e 0x16c2c281ef1306) (w 0xf44635896680d7 0x1ac4b985c50b86 0x250202dc05b0b0a 0x18d42b5406b84d6))) (q (q (w 0x6562f48b05024b 0x15aa0f7c0f90e21 0xada0fec23f048e 0x1c941e38aa303aa) (w 0x1cea103c7970f06 0x1dba106c8b1001e 0x199c2a84247855a 0xeee06c871086b7)) (q (w 0x18821e8c3af02cd 0xf1a217c48508fe 0x1bac5c441318262 0x1dac3e385128893) (w 0x11062208512889f 0x144e28b851d173d 0x10ca2a3c6fd0489 0x1f522c1c5990962))))) (q (q (q (q (w 0x174c5ad45b780de 0x39c1768a368b83 0x171617989368b87 0x171e17983a105c1) (w 0x84a3a8c1cb0afd 0xb8c1cb839d0306 0x2f223b5c05b05c2 0xac0f1476f804a)) (q (w 0xbb448a4025804a 0x16fc2de87fc83c7 0x62c19982bc8f83 0x21263508ba88f8f) (w 0x156614d818b0ab1 0x1ff2435c6790b8d 0x19e41734105820a 0x22c623185d0910f))) (q (q (w 0x22e628585070f4d 0xb1619983270589 0x1d8a45dc32f1549 0x110246ec37506fe) (w 0x118c6814441887a 0xe461648f7889e 0x23da487c5570073 0x171a47bc42f09ea)) (q (w 0x171e33c889d0cae 0x24960c5833f0579 0x2c4249bc29d0ff9 0x6b42b7493d8cf2) (w 0x259e37e88f892b3 0x41636785e90209 0x2442367c6530a9d 0x163c2a749738dfa)))) (q (q (q (w 0x260e0798b9492ff 0x188a4c3c5e10345 0x4cc1e4498b84da 0x15244bf4137826e) (w 0xe6e02d839a92ff 0x2742109c05b0425 0x16c31349d180b6 0xd4602d83508c4f)) (q (w 0x2a5a51bc05b15a5 0x16c1a44a4780b6 0x1c2e02d870a8693 0x28b2532c05b1661) (w 0x16c1d54a2d80b6 0x2a5e02d8b748757 0x2aa254cc05b1531 0x16c49c4aa580b6))) (q (q (w 0x5e02d80169273 0x72142c05b0509 0x16c010401d80b6 0xa1e02d82868043) (w 0x2f4a554c05b1565 0x16c1ab4ab380b6 0x2afe02d8cc686af 0x330a13fc05b04fd)) (q (w 0x16c4f84acd80b6 0x96602d825893e3 0x2f623c3c05b0f0d 0x16c0df4ad380b6) (w 0x1a7415087fc80b7 0x2c4600b87fe837f 0x782598c3790ecd 0x3843e94047808e)))))) (q (q (q (q (q (w 0x5c01087ee96b7 0x1f525cacacd16eb 0x2b3400b8ba18042 0x1fe25d4c4a7093a) (w 0x2f2600b8021003a 0x2f4e04085b318e9 0x2c46010801d1621 0x169c0cb85d70aa1)) (q (w 0x5c01087cc8b4f 0xf841cb827e97b3 0xed41094c0d87ce 0x29c666816a981f) (w 0x308e19b86b89843 0x2e825c8c5951721 0xf1a5d0c017003a 0x313e15b874f042e))) (q (q (w 0x31ae19383330ecd 0x2532642c33d10b1 0x604164494d8102 0x12dc0754ca1830a) (w 0x32b666b816a81d7 0x224633a83b51121 0x32f613b82830425 0xea61d783a90425)) (q (w 0x17a1d7c0df0205 0x8a661c1bd014a 0x331e00b8021003a 0x13e212cc11504b1) (w 0xc9c3b344f98d36 0x745ec4cc98e9e 0x2dd2666cb3917b3 0xe5c1094b75803a)))) (q (q (q (w 0x3356062816699a7 0x962669c39d19a5 0x17c436a4cdd8a3e 0x96600f825899bf) (w 0xf1a675c21d056d 0x2bb468386d50c2a 0x33b634c83370d66 0x24aa554c7071551)) (q (w 0xf1a67bc7070dfa 0x17c430e4d01975e 0x299413983489a07 0x2c5c2bd4273981a) (w 0x198c2d5868c8693 0x154c0be80428d1b 0x2b5c3b58aa494cb 0x335c0b4476b854a))) (q (q (w 0x295e37c8a56981b 0xf7e1ef8ad10c55 0x218a315c19715b5 0x94c0b54ad18a2e) (w 0x12bc4314d0b84aa 0x47c60b4d0d894a 0x180e301862e9a1f 0x3840748c211291)) (q (w 0x2cce2f48b328c5f 0x15c45a68adb0425 0x7d40fc824b1532 0x15c60cd80810b5a) (w 0x1792688c5b105f1 0x15542a88d1388de 0x39c51b82c29a2b 0x345e1fd843a8587))))) (q (q (q (q (w 0x14ea430c66f10c1 0x142c4eb4d19959a 0x15442008cb49a37 0x2d562e58b54996b) (w 0x347628b851d0041 0x74c27689e715e9 0x348607089489a3f 0x348e30286751479)) (q (w 0x154a568c51d15a1 0x2c42692c5d50802 0x3402693c5150a36 0x9946814d018702) (w 0x34ae66b86e49a53 0x4544a44d2d82d6 0x34c625388629a5f 0x34ce3cb8725189d))) (q (q (w 0x252269ac30d167d 0x39409e81191a32 0x2c541fa4d19818a 0x34e612581d09a6f) (w 0x273a69dc1f903ea 0x173a69ec50b0a0e 0x1d243b345cf8fca 0x303633a8c0c8fcb)) (q (w 0x9ca69fc4ad0a85 0x303444e427385e2 0x322443186a9142a 0x1b8429e854108ce) (w 0xc34688489d874e 0x344614d88d2981b 0x246e206840b1235 0x32dc15588951355)))) (q (q (q (w 0x26ae05180ba912b 0xae415d8333031d 0xa0413a8212996f 0x145428d886284eb) (w 0x304c28a88628503 0x2c2a6a0cb390a7a 0x2cc2585c37306f2 0xe0c6174b3186e6)) (q (w 0x2e1e5c387fa9a87 0x177c20086cf0d81 0x2e5c48546cf8cce 0x351e06b88729a8b) (w 0x2a9a2acc18d0ab1 0x242a304c6090922 0x1bc5ad4aa78e86 0x2d6e60f81070206))) (q (q (w 0x150460985151729 0x95c16e4b958a7a 0x249649288409a93 0x15f250aca151955) (w 0x32ec5a34cab8bfe 0xc142c489270ba6 0x1a0434289c5061a 0x193432585850cc2)) (q (w 0x252265dc66f1242 0x261c2aa41cb8396 0x25224c3c6670a9e 0x6842aa4d4b80de) (w 0x76c1434d4d880a 0x32463338c909a9f 0x9fe520827f03ed 0x232a520c0811481))))))) (q (q (q (q (q (q (w 0x29026a8c8f90b1a 0x16344ba4d53860e 0x6745c84d5591b2 0x16c13f4d57880a) (w 0x65213fc3070102 0x4426acca4d1372 0x15fa043c13b010e 0x12c42e041118692)) (q (w 0x32ae20a8caa8b83 0x356e28a851b173d 0x282550c4011541 0x1e46a540a184fa) (w 0x31362ff8c4c84fb 0x15b208bc1170425 0x8a42a84d5d881a 0x192c3268b470082))) (q (q (w 0x168c37b85d30cce 0x10411085509abf 0x88c0dd82909ac3 0x9446b08653168e) (w 0x199c2e084b10c52 0x1b220ddc5a50ba6 0x281a148c6a50a32 0x146636b86d306ee)) (q (w 0x30b2503c3ad181d 0x30da607c14d16fa 0xbec3474c2d8b1e 0x8cc0a2468f8ce6) (w 0x358e17d8106986f 0x45a6b2c71718d5 0x45e36485e10752 0x81604982050771)))) (q (q (q (w 0xea61eb877d185d 0xada1dccb391729 0x116c3784b958ab2 0xd401985549acf) (w 0x35a614d8be4806b 0x27ea6b5c8691a8a 0x35146b5833506fa 0x1be42a04d6b90d2)) (q (w 0x256450b81409adb 0x2e5c6b688e7092a 0x9e63038278942f 0xd8e35f83630081) (w 0x2b8a0f3c5eb03cd 0x11e2656c3b3195a 0x100429084ab011a 0x62c15b408d8bbe))) (q (q (w 0xad615a82c49adb 0x14ea162c9fb0579 0x15e42bf81c71806 0x2bcc08041c78cfa) (w 0x303a6b7c41d0852 0x2bcc2a785550d7e 0x199c0e3841d1ade 0x35c628f85930a92)) (q (w 0x1e42028a690201 0x261c213853a94d3 0x152433381c714d2 0x2b6c4d141c78b26) (w 0x5340808c0f00fe 0x303e18781029347 0x318c0a04d73877a 0xad43ae87fb1aeb))))) (q (q (q (q (w 0xad62f4858904da 0xae2065c0cb0995 0x1e444dc8a2f15ba 0xae2265c3c70f1e) (w 0x1fee14d837d13f6 0x27fa01dc03b1735 0x169469249fb8ce2 0x32ae2cc8caa9737)) (q (w 0x295a2edc6fd0bb5 0x1f40754a578cc2 0x34961868af481d7 0x35326bbc7031875) (w 0x1bf42e04d4d8cd6 0x31362cc8c4c8b83 0xffa6bcc58716c9 0x162c1ed43eb87d6))) (q (q (w 0xffe33c8ad287b7 0x343a528c67f14a1 0xc042b84ad38032 0x9fe2d0827e8ae3) (w 0x3372610c0191841 0x18143044cdd803e 0x2d562dc8b548c13 0x22721f6c3ed1235)) (q (w 0x16ec0f3489d8dea 0x246e6508aa483cf 0x18ba11dc1b10475 0x199c08b462f889a) (w 0x23de5c688f6822f 0x2b9250bc589142d 0x11346104aa58686 0x96606f825895cb)))) (q (q (q (w 0x18ba5c6c0df19b9 0xd4408b462f81ce 0x198437c8742822f 0x30863f0895886a3) (w 0x152c416863b159d 0x2e922a5c5e9185e 0x14f46098b390a2a 0x16a437c866118de)) (q (w 0x19cc17d8690959f 0x343e2978d4299bb 0x30cc36283fb0f65 0x1b16330868b0c96) (w 0x343a3d9cc131999 0x295a666c9b50efa 0x9b46b587fb064a 0x23645538d5f12ea))) (q (q (w 0x192c5cb86f90cc2 0x27be4f783d694af 0xee65cb86f90771 0xae40c483250d89) (w 0x1b1651789f70576 0xdf414d83d70ef6 0x1a2c52b84bb0772 0xee633086f906a2)) (q (w 0x192c1dc8a150f65 0x2b3c37c868b0c9e 0x135450b43b98cc2 0x254447c85890a96) (w 0x23cc1be81ad1abe 0x1a2c1dc88cb11ce 0xd4433086f9172e 0x135461043b9959e)))))) (q (q (q (q (q (w 0xee62d483b88f67 0x16a46378c591259 0x256250ac6610772 0x1dec3ee82d709b2) (w 0x17a43628a17835a 0x295e2d48c588d8b 0x1b144934aa79202 0x24844748d5f0536)) (q (w 0x1a4c62c86951976 0x2e5c55384bb0d16 0xd442d486610df2 0x2c021dcc3b9142a) (w 0x256234ac3050df2 0x1b1626a878f149a 0x33321dcc6950771 0x34941dc469586fa))) (q (q (w 0x192c32b82e68773 0x2b3e049814a942b 0x10e42be848b0c1d 0x10740e2805f1986) (w 0x308603784388917 0x2d1c1098653044d 0x18a41288a9903b6 0x32ee2e085d30b4a)) (q (w 0x40c5418c8b1a41 0x34bc0a44cc385da 0x147c1b08b7d1896 0x89462e4ccd81ce) (w 0x3a44a48d21813a 0x1fc53684b301c2 0x129c24e80169a4b 0x35ae2c481dc9a5f)))) (q (q (q (w 0x6ea03ac0750bf5 0x59a0ddc3bd0dfa 0x35ee1b885fb8232 0x129c24e882310c6) (w 0x17a42c4853b092a 0x23846b8851f12ee 0x197a6b8c98d132a 0x14540b380cb1386)) (q (w 0x152433e81c70d76 0x12c49246bb8cce 0x1e3c3c88d59145e 0x146c60249c38b12) (w 0x213462e816b0a2a 0x25dc4e183cf02e6 0x132c1b883810d76 0x35046b8886f066a))) (q (q (w 0x265447d89471302 0x244c470898d04da 0x35bc3a88af29387 0x152433e89871346) (w 0xaea5becb7d0b26 0x15bc31d8777031a 0x20a439287df0ad2 0x17a42c48d43105a)) (q (w 0x21bc28f8b7d12ee 0xc941938333066a 0x222c1c180f10996 0x260426989131386) (w 0x23ec26b84d9128e 0x26540dd898d04da 0x40a078c3b911c2 0x41c437806f15e6))))) (q (q (q (q (w 0xb3c3fd830f066a 0x6ec4c6826d01e2 0xee44ca88e111f6 0x1bf46a040f1877a) (w 0x2b4c4a444d98772 0x2a8420a841d10c6 0x164c2a48d4d0afa 0x26e456e82d3034a)) (q (w 0x17a43c78977134a 0x5cc5b083cd0bce 0x244c437884d06fa 0x135c6618ccd1a4a) (w 0x9b44ca80f10cd2 0xee447084d9131a 0x38407481ca8eef 0x25dc33e876b05c6))) (q (q (w 0x21bc0b78b610bd2 0x244c15282ed0b86 0x1ddc445838301ee 0x19a426c898d04da) (w 0x238446084d701e2 0x6ea078c3b9132a 0x230437e84b11976 0x12cc19141bb8772)) (q (w 0x4d442684d100fe 0x1d0409c41cb82e6 0x28c4268173079e 0xa040b3816b0216) (w 0x6bc492410b8a0a 0x1e3c3c88d59145e 0x317442643238b12 0xf3c3a0c17309b3)))) (q (q (q (w 0x1aec4bb810b0646 0xcd426583710702 0x26046a08d7110de 0x26341368995128e) (w 0x126a191c8fb11c2 0x102c22d85d10f46 0x1eec3fb84df0c3a 0x208c414882b02e2)) (q (w 0x17a42c48d4316c2 0x25da24dc38304da 0x21bc28f849b16fa 0x132c1928333066a) (w 0x134c191888b0706 0x265407884bb0d5e 0x23840dd898d04da 0x45a191c3b911f6))) (q (q (w 0x218c352811907a2 0x147c29d84a7093a 0x1af42a841179182 0x25dc2a48593038e) (w 0x28bc5f28639135a 0x6243c787911372 0x9b44ca82c5078e 0xcd433388e1131a)) (q (w 0x2e1c31041c791f6 0x1624426849502e6 0x42c4bb8c5d0a76 0x71c1b886d10d76) (w 0x350408b886f066a 0x134c191852f1116 0x6ec4c6826d132a 0x42e1dc88fb11c2)))))))) (q (q (q (q (q (q (q (w 0x261c5948af31345 0x179c2a485930afa 0x137c36c89770812 0x23ec4ca88e10752) (w 0x352c08341c78fb6 0x71c297888b171a 0x1ef4416851f0fb6 0xcd43c0878310de)) (q (w 0xdf43fd8cb3064a 0x23ec0858913061e 0x265407883bd0976 0x23840dd898d04da) (w 0x10240e5410b8772 0x1ec426f83c7079a 0xdf45ee87210f1e 0x330c666891310de))) (q (q (w 0x71e1dc89950976 0x15242c98c3109bd 0x1e3c4bb87b90cfa 0x2d841e685e70bd2) (w 0xe0c2e1886f02de 0x2d5c42641cb932a 0xf340b7817110de 0x72c4898bdd0f1e)) (q (w 0x12ec0e3888b0706 0x1c5a0e3c3b9132a 0x13444eb876707fa 0x27dc16c81ab034e) (w 0x2fc3c78791134a 0x1e40b98949079a 0x12ec6928101109a 0x263413689471302)))) (q (q (q (w 0x330c489837d11c2 0xca419c852f1116 0xa04572862f10de 0x14bc4458ccd0a0a) (w 0x2cc4eb41cb8772 0xb644c581a703ae 0x269439887f70b92 0x1a943c787950d92)) (q (w 0x12740b98863079a 0x14ec4268495094e 0xce419481cb18ba 0x9b44a38981064a) (w 0x21bc33388e1131a 0x330c489837d199a 0x2ce1dc852f1116 0x34944318ad308a1))) (q (q (w 0x2a842be8415083a 0x15242c985e71a9a 0x6b431c89770daa 0x26e416c82d5034a) (w 0x2cc1e3878f134a 0x222c661891306fa 0x199c08581c70a5e 0x3c40dd898d04da)) (q (w 0xee44ca88e11182 0x2b6c21885568167 0x28b42f086c30ca6 0xf9c1f0839719a6) (w 0x2a5a078c66705e6 0x3c617980f116d6 0x2cc49487011a81 0x1bac6a040b38772))))) (q (q (q (q (w 0x2ce1dc80b30217 0x20406d848b15e5 0x71452e84508377 0x179c24e857d10c6) (w 0x2bec36c84390d2e 0x1e0c26f882d0812 0x14bc07b88d30e42 0x152455081bb1116)) (q (w 0x199c04088c11aae 0xe64489837d0b5a 0x6ee28f86fd132a 0x1164038869f139d) (w 0x110430e861f0aba 0x1fa412f84d11162 0x6240f987ad005a 0x69466487170ed2))) (q (q (w 0x2aac4c18c090576 0x1e0c39289f70fee 0x12ec41688271056 0x17a41be829b03a6) (w 0x177c2f08ace838f 0x1a5c44c8c5d1a32 0x39402281c7135a 0x1a5444580db15e6)) (q (w 0x21bc28f81bb12ee 0xc941938333066a 0x251c4c084bb0d5e 0xdf414d85ad0102) (w 0x350437e898d132a 0x199c05983991226 0x7ca0ddc3b911f6 0x10042cf80970456)))) (q (q (q (w 0x2f404e81a5080a 0x2ec555843b0872 0x1db442689a50966 0xae4445825f04e2) (w 0x26340dd83c50ff6 0x2044608d410dfa 0x244c14d85ad132a 0xee447d80b30732)) (q (w 0x2744e28af4813b 0x23042b880b303a6 0xee408580b30772 0x10740e48b08813b) (w 0x10142d484368167 0x4c609883cc8377 0x71e47380d710b9 0x21a20e4cd4711fd))) (q (q (w 0x75e47981cb81ae 0xb1647480d710bd 0xc8e42c80d713b1 0x17a43d9837d0751) (w 0x2aac436877f0b12 0x152a194c1ad01ae 0x162413681310d8a 0xca442d88f912a2)) (q (w 0xc8c0eb81ad06fa 0x71c1858d5f058a 0x7245cb8b0118a2 0xc2404e86af18ae) (w 0x19b462841d78df2 0x75e37c81d7058b 0x1be40eb83051601 0x303a191cd4103af)))))) (q (q (q (q (q (w 0x2df208bc701022e 0x199c2a4859306c6 0x343c15a8a4a8653 0x35ca15ac38304da) (w 0x222c15a89770652 0x364437851f022e 0x33c47d80d701a6 0x26544a38981013a)) (q (w 0x238438089290dd6 0x75c19186fd131a 0x15f405481cc822f 0x127430484150926) (w 0x312c4a48ad30042 0x164c6a68aa114da 0xad666186670a92 0x6b4194c1251359))) (q (q (w 0xad44bb85e90b12 0x4c43c78a4d1372 0x33c661891306fa 0xad6470892904da) (w 0x21ba1b1c67d1235 0x213215acccd056a 0xf340b8839794da 0x244c07b8bdd0f1e)) (q (w 0x222c1c1852f0b86 0x244c17683628753 0x26e44bb8add11a6 0x2d843c785e9134a) (w 0xea4437816f0262 0xad4445852f0706 0x2634494826d022e 0x1bac37e8701132a)))) (q (q (q (w 0x75c47086670646 0x27208bc09d019e 0x237a04ec117049a 0x205a08bc5870b16) (w 0x29b404941318782 0x39c1b0851f029a 0x93628a853c83af 0x23ca04ec4ed0139)) (q (w 0x1d9a15ac8f90b0e 0x76415e43238e5e 0x6140c182e283b3 0xea6051816a86c7) (w 0x21920ffc1ff0729 0xcfc3b343958a3e 0xf0c48c433f865a 0xa7415c43b9864a))) (q (q (w 0xf0e259843a8783 0xf1619982690ff5 0x3e426b8bc108a5 0xf461be8cb31556) (w 0x1c14d818b0009 0x297401043fd859e 0x1c3439a80dc8863 0x69c551444187d2)) (q (w 0x9c441b4453871a 0x124402f445984da 0x126e17981068917 0x4122aec0f91745) (w 0x2f3c16a86d709b6 0x156438b83870d42 0x41614d855d1372 0x1c5a26dc76917a9))))) (q (q (q (q (w 0x21822b8c0d101aa 0x11442045c3861a 0xcfe2b8833e8bc3 0x14f22b8c6671859) (w 0x24b2304c335072a 0xc14474462f8616 0x354c44946958616 0xc1c0408a628d77)) (q (w 0x1b0e3298b468d7b 0xd2c54b82870c05 0x1ab432982c0850f 0x174c63982cd1432) (w 0x11541fb42c18b46 0xd641aa8040859b 0x174c6398a190ca6 0xdc462083d68697))) (q (q (w 0x9c0c843558d06 0x1d8c0ee874d004f 0x6462f681ad07b6 0xce619c8267079d) (w 0x1af21acc5930875 0x4cc49a46038306 0x17a44e54135826a 0x3ce07981ee8d5b)) (q (w 0x26aa0f7c4a11885 0x10242b744a18942 0x1b1600b83f68d7b 0x1b2649385871241) (w 0x1b52368cbed0d05 0x7f2386c3810bea 0x14fc5f341fd8c76 0x14bc07b8bdc8e5f)))) (q (q (q (w 0x1e065d389428eef 0x9a41998ceb1af1 0x1eb61c083c68f47 0x23323d9c0c10881) (w 0x18323ddc8e506fa 0x16842bf47bd891a 0xbec59f45a18832 0x208e3778308902f)) (q (w 0x19fc58a8a830f91 0x1f2632e84e31762 0x1a0a430c58b13bd 0x304449148999012) (w 0x162c174491991ea 0x25c2174c5bd0b76 0x138c204841910c2 0x26042de85bb1462))) (q (q (w 0x13922dec90d13ba 0x24342de867f0f92 0x1f262ff8b768b7b 0x2c6a2dec5bd12c9) (w 0x2cba430c26d0b12 0x80422284a90c22 0xa845aa86b29347 0x15242bd81a505a6)) (q (w 0x14c429488f30bce 0x30ac4d686d519be 0x1c0c47f88f90d32 0x26e44d3837b0dde) (w 0x26643c78791134a 0x342c0e649ab867a 0x15242bc857b00ba 0x1e3c4dc86d50bce))))))) (q (q (q (q (q (q (w 0x9b452c83c711e6 0x23fc47c869906fa 0x26ac43c86ef0e06 0x23f44658a77067a) (w 0x1a141f4885b11d2 0xbec344830d0616 0x69c67849ab860a 0x4bc39982d31387)) (q (w 0x1e3c4d283e90d6a 0xadc0c6818b134e 0x28bc14d82b901a2 0x276613683c70f22) (w 0x277e34e89c31545 0x26941f480d113b2 0x6340c582b90f1e 0x1e44517829b056e))) (q (q (w 0x30424ecc26d078e 0x21cc2a886990b92 0x276443486ef0a92 0x1a1c15b89850312) (w 0x269c517829b0d12 0x1e3c4d283d70f22 0x2766412826d078e 0x2c5c12d825d02d5)) (q (w 0x2aac0d28b090af6 0x25e42a486ef132e 0x1a2434289d9111a 0x1e3c4d283d70c26) (w 0x26ac412826d078e 0x21c45f2895e93b3 0xf1c3c88a2f0536 0x14c45404a19904a)))) (q (q (q (w 0x32cc61580f501de 0x1d8a518c29b0d32 0x1ccc24289c30492 0x634388818b1502) (w 0x57c0ae829b056e 0x63407789df01ea 0x269414d82b70316 0x22e4284844082bb)) (q (w 0x57e1f487110f4e 0x26c0ad87330ecd 0x56e37788728137 0x57c04d812f02c1) (w 0x304435a85cb02ba 0x3d4077871713be 0x26943a3879507d2 0x62c15c89a70f1e))) (q (q (w 0x28bc14d82b7031a 0x5bc13683c70f22 0x43e087875e8137 0x34416c89df1386) (w 0x634518815b0136 0xadc15c89850316 0x28bc4d389d91432 0x1e3c3c889a51372)) (q (w 0x20941f4826d078e 0x21b204dc9ab0536 0x1c0c4c7415d8e06 0x1ccc0c589c282c3) (w 0x4cc3c78ab914ce 0x34414d812f026e 0xc545ca412f81aa 0x4ac0d587830e4a))))) (q (q (q (q (w 0x2ac45f18a711042 0x1a6414d80d1025e 0x4b439989ce8257 0x304427a848508c6) (w 0x208461586d51562 0x1c9413082671372 0x2aec15c87fb0eda 0x25f44c886990256)) (q (w 0x58414d86ef0e06 0x20941f4809b02ba 0x1854608409b9356 0x1c944dc88210daa) (w 0xa6c15c87fb0eda 0x1524547412b8d32 0x304409985c91572 0x1d52096c6991562))) (q (q (w 0x32cc5558cdf0096 0x208440a87831372 0x4ac06880d5025a 0x237c34c8cef11b2) (w 0x2164377870311ca 0xc341f4809b11c6 0xa6c41286890d0e 0x31bc3dd409b9356)) (q (w 0x1c941fe82b6825b 0x1ae2097c29b0f06 0x1e442e683390266 0xadc38b8a2f1662) (w 0x208414d83fd0aba 0xdcc06880d5025e 0x1a24637412f86f2 0x13444b041378d0e)))) (q (q (q (w 0x5761fd881f0f6a 0x18dc0ae80d712c1 0x79c54f876c82bb 0x25ec15b81ad0b12) (w 0xa6c2a98c390312 0x1ad431a869b02ba 0x172c2e685c907d2 0x14344b0415d9322)) (q (w 0x25bc32c84e48673 0xae40c4812f0aa2 0x20843c18725056e 0xfa42e4833902ba) (w 0x26444c483730536 0x2f944b0412f86fa 0x5761be829b0e4a 0x57441083390d71))) (q (q (w 0x4dc4cb8703025e 0x26c1be815b025a 0x1a24343830d0d0a 0x26e4d5882505f6) (w 0x3572006c00d0a75 0x242c4848ce90b12 0x155432c854909ca 0x6240c684d107f6)) (q (w 0x24943e3863b0c7a 0x1c941c08be5057a 0x207c41083c70f6a 0x71c55887910fba) (w 0x24341f4850d154a 0x2094483826d10ba 0x245c46689151222 0x1a1404d86ef0e06)))))) (q (q (q (q (q (w 0xbec3448687061a 0x154204dc9ab060a 0x7742b581890a8a 0x84a096c75b0fc2) (w 0x5942fc831b0512 0x128c05083a90146 0x4be3318aea8143 0x15ec2bc805d0399)) (q (w 0xae43b886b6826f 0x56e1a180d70a1a 0x576320864d148d 0x28e20e3c3351289) (w 0x5cc035428985e2 0x226191808880d7 0xc8e0c281870cbd 0x93219cc05d05cd))) (q (q (w 0x27447844418e02 0x2743e745f991de 0x1a1e2c28c808d0b 0x280c5d88bf507ed) (w 0x19fc24e84130242 0x1ade1c88cde8d13 0x2f241f98ab30b05 0x74010801717ce)) (q (w 0x3c638080f08e67 0x274078880b115d 0x304c64940f185e6 0x3c43808b390882) (w 0x110633f84e681e3 0x1d1e5eb809d1925 0x1554619865909c1 0x19dc51e44e18cce)))) (q (q (q (w 0x138601984e08ebf 0x138a45cc0d71269 0x2ce400b84551566 0x25f63808c13049a) (w 0x275a3a7c5cd0e9d 0x22a24ecc33b0656 0x19dc22448a99662 0x277e1798aa88893)) (q (w 0x33250cc3411ad9 0xc22518c4c7055a 0x2744834a398e06 0x13b448f4a4b9212) (w 0x1da43f485d094bb 0xbbe38182ee8ba3 0x1552531cbdf0f1d 0x1a6c5aa4a8f8b22))) (q (q (w 0xcdc1e3469d8d3a 0x2aa6331868e953f 0x9b452c4acf8e0a 0x60c0c3857e95b7) (w 0x2b76457867b0832 0x1152572c7030191 0x17a43fc4aeb8a2e 0x80c301827f117a)) (q (w 0x83c00d8015003e 0x17a46bb87d884ff 0x180e00d8015003e 0x16bc6008647136d) (w 0x27a43318d148b5f 0x2c560c381810406 0x339a2d7c5af0b52 0x6040c282030cca))))) (q (q (q (q (w 0x180c3fc4b2f841e 0x6c00a801f17de 0xf5a2d7c5af1192 0x1fbc3fc837d1402) (w 0xbec3e68bef0ffe 0x1a6464c830d060a 0x6c00a801f0fa6 0x162409246038b5e)) (q (w 0x16a44f188bd135a 0x1dfc3c187e1105a 0xdf43fc81ad07ae 0xbec3ff87ef17de) (w 0x198450f87cd060a 0x7c00d80150ce2 0x232430188c51932 0x6c00a801f0fa6))) (q (q (w 0x300458a45af8b5e 0x16bc301c6630b52 0x34ec03e82968b5f 0x60400d820303e2) (w 0xa5e2d582090306 0x1abc33185911a29 0x26b60c381810406 0x12c060802b0ea9)) (q (w 0x19cc17d83628eab 0x6c00a801f0fde 0x2cbc04e8ca486c7 0x61433283050592) (w 0x16bc45781810036 0x15ec31287428ccb 0x168c2a881830cde 0x18960c386630302)))) (q (q (q (w 0x278e33185a31919 0x260c1eb81b3189d 0x1e5c3c187251556 0x1a6414d86b31042) (w 0x19b4464836306fa 0xcdc31287f913c6 0x15442e485d3118a 0x61c0c086630b46)) (q (w 0x16bc45787d3114a 0x6c46086650ffe 0xa5a2d7c01f002a 0xd8c167855b061a) (w 0xca214bc5af1182 0x1dfc3c187e1105a 0x1f340d683d70b12 0x17a41b1837d052e))) (q (q (w 0x6c33287ff0fa6 0x16bc45e801f002a 0x180c3eb42979182 0x5400f88c1052e) (w 0x27a41a442978036 0x26b446285911612 0x16bc14b88b30cde 0x8240c381831182)) (q (w 0xd262e98570852f 0x202a2b8c2ed1015 0x147457545af85ee 0x1a6445f86d48c07) (w 0x19962318bb88c4b 0x6c00a801f0f9d 0x27864f08532935b 0x150429e846708a9))))))))) (q (q (q (q (q (q (q (q (w 0x1f3a4f1c6eb049a 0x164c56e8a0189da 0x287e00d8015003e 0x138c3f54aeb9166) (w 0x2c5600d801f002a 0x2cbe14b84ed1155 0x5400f8413155d 0x2ed43414aaf8036)) (q (w 0x12344f14b478b16 0x10245a387d70ebe 0x2bac3f787d309c6 0xdac00a801f0036) (w 0xf1a101c20f0406 0x9b40a0819106e6 0x1bcc24a88bd1586 0x1ad4282853d0a76))) (q (q (w 0x203c3ae8797116e 0x20343fb8807134e 0x2c520c8c58b0d06 0x278e31a856d0812) (w 0x201452681ad0322 0x273a0c8c58b0d06 0x142c13082670542 0x29e4312848509ea)) (q (w 0xdf46158ab118fa 0x269c4dc81911192 0x201c40287970f06 0xd844628683101e) (w 0x1f342c581ad0406 0xb2c16483250602 0x22dc4528181030a 0x26b43e987eb15d6)))) (q (q (q (w 0x1fbc44b8297165e 0x64600f801b002a 0x269c52689e30d69 0xcf43418807100a) (w 0xdc454a42038a1a 0x2c5420481670ada 0xedc224436190ea 0x20145268361029e)) (q (w 0x23143f5820f0412 0x2bac4d687ef0406 0x6c00a801f0fa6 0x1a8c19184ff0d06) (w 0x23143f5820f0cee 0x2bac4d680230406 0x6c00a801f0fa6 0x83e5e68b468407))) (q (q (w 0x83c3eb8a4f0405 0x1f4c3f58aeb035a 0x7c00d80150fde 0x2bd2101c89701ce) (w 0x80c44983238602 0xc045204203912e 0xd862c2858b1126 0x225c1b0866b0405)) (q (w 0x19ac0c8420395d6 0xa5c44b8b2f0406 0x2cbc3f588970ae2 0x64600d801f002a) (w 0x7542d2871b0ad9 0x33c15c82bd0c76 0x20043ec8a6d096a 0x29341e3826b04da))))) (q (q (q (q (w 0x203c40287970e4a 0xb9c1b883370d06 0x162c0c281830cfe 0x6c00a85af0f9a) (w 0x177c2ab4185803e 0x61c0c084010407 0x131422a41878cce 0x61c3338413155e)) (q (w 0x1f4c0c288c509c6 0x543f5867f15d6 0x27820c2c01b003e 0xd543f741878be6) (w 0x6c00a801f0b16 0x5ac3748d2a86ab 0x1f5c43a86770d46 0x203c3c18aab15d2))) (q (q (w 0x7c00a87eb0ab6 0xd5434181ad0036 0xcd446288570a42 0x6143f787d3066e) (w 0x162c00f801b002a 0x336449a435595d6 0xc3c1aa858b076f 0xacc57586810f9a)) (q (w 0x6c00a81850fde 0x14746364355803e 0x7c06d80ed096b 0x83227fc2b3002a) (w 0x148614d80d301b2 0x2cbc0c884ff06a9 0x124450d4355852e 0x115227fc677091e)))) (q (q (q (w 0x19dc0b584ff18a6 0xdc41bd87d710ea 0x543f583c718fa 0x7ca27fc01b003e) (w 0x16142c588930102 0x60463880cf126a 0x97c15986810306 0x6143f7835509fe)) (q (w 0xa5c5758b2f0322 0x6c00a801f0fa6 0x4242d6830e8303 0x123c6338a7b0286) (w 0x1fc05e80bb015a 0x2004104801b0966 0x162c06d88928287 0x290c17f8683019e))) (q (q (w 0x6043c88793145e 0x2cbc0c287ef15d6 0x7c00d8015052e 0x9c40a141818322) (w 0x20343fb89eb04be 0x22f42f485870d06 0x1bac37e84951192 0x115454e824d0a76)) (q (w 0x543e98aeb0d02 0x319c28f801f0036 0xeea0a1c2b30a3e 0x50c42b43bb81a6) (w 0x60419b8335118a 0x1fac0c8818506aa 0x7c3e98297165e 0x3b20a1c01b002a)))))) (q (q (q (q (q (w 0x2ac5368c5d027a 0x5ac0b384e3091e 0x82400d8015003e 0x305424781648303) (w 0xf5c3e6418589c6 0xa5e2c586ba8323 0x50c1eb82c71125 0x1a144be87ea858f)) (q (w 0x50c00d8015003e 0x6041b882c686ab 0x203c3c188750566 0xa5e2c282968303) (w 0x6060a181810d06 0x64214bc2970285 0x1894407827f0f06 0x5400f82970d06))) (q (q (w 0x6041c781430036 0x1b6a0c0c355118a 0x304c306845509f6 0x14f42a084671876) (w 0x50c10481918dea 0x7c0c087d70cee 0x6062ad801b002a 0x60413fca01115d)) (q (w 0x60600d8015003e 0x230414bca570285 0x9fa0c0c181058f 0x1fbc0a182f31016) (w 0x7c00a83631292 0x30ea0c0c1810036 0x1c1c3ec427f8e0e 0xd1c12f826f07ce)))) (q (q (q (w 0x201c3ae89a707b6 0x1a0c0118801101e 0x39c030807f0f9a 0x824081810715ea) (w 0x1fac40587ef06c2 0x50c17e88ab09da 0x225c00d801f002a 0x1f5c33b81908047)) (q (w 0x1fac2ad82090046 0x6040a188ab09da 0x8e00d801f002a 0xbf40118b031181) (w 0x8e0a18181112e 0x2f3a0c0c6f50a81 0x301c2b44191870e 0x8c3fc42098ad6))) (q (q (w 0x7c00d80150047 0x15ec6378b16868f 0x19bc33185911612 0xd86233853c86ab) (w 0x5414b8a1f1291 0x6c011801b003e 0xb9a00ac01f002a 0x189200dc67f073e)) (q (w 0x1ad200fc5870bd2 0xcdc09140238a0e 0x22fc61742978536 0x541fa84e286c7) (w 0x15e412b860e87cf 0x20b40ca44fb8afe 0x6563bf87830fc2 0x2f5a27fc59d17e5))))) (q (q (q (q (w 0x111c22583e71402 0x291a2b6c01508a2 0x15b443185a90cc6 0xfcc22883f90c26) (w 0x1abc00a84470896 0x15c43a387d48ae3 0x1144223844b07ce 0x9bc3114571802a)) (q (w 0x13fe33784fe8b5f 0x932342c1711475 0x29cc52346bb8dd6 0x2ffa38dc4330dd3) (w 0x1faa3fcc42f0bde 0x1faa400c0e101d2 0x15c2405c06d00ee 0x8442bcbe7002e))) (q (q (w 0x14f243ac4a7159a 0x29f45c548a58dde 0x5c41e748b78d72 0x12bc5d248bd84d6) (w 0x107c3e448bf894a 0x23060d689da8f93 0x2ae2462c26d1ad5 0x9b454f48c9866e)) (q (w 0x278e24684e2935b 0x23b2307c25d0c1d 0x173435c48ed8a92 0x9b44084345868a) (w 0x286e03f80bc9403 0x51e0a38aef0299 0xf3e19e8173079d 0x2a3a0f2c2f303c9)))) (q (q (q (w 0x160a50fc6630a92 0x2d642ba45838832 0xd6421245758a92 0x1b521acc01100f2) (w 0x26e40af8c2b090a 0x1e3c01580d10096 0x232455d81230a1e 0xa6c5338be30792)) (q (w 0x109619e837d0d32 0x21c441280d70995 0x23260b88a348997 0x18c251dc07f18e9) (w 0x104c00b46318de6 0xabc02d4a419566 0x19ec31585a10ffe 0x199c2a48d5717a2))) (q (q (w 0x16e2c28d51056a 0x23ec50e867106c9 0x161430985f900b6 0x16861be8a58855f) (w 0x23f2315c77d133d 0x336c416477d8bf2 0x9b43bc854b13e6 0x23ac61d88f90b12)) (q (w 0xc0c46581ad11ea 0x19c4478830911e6 0x31bc47f837d0d16 0x23a4331868f11ce) (w 0x19c43be85a918b2 0xc0e33185a90d16 0x6b42c48b8f14f1 0x347c477454b8bd2))))))) (q (q (q (q (q (q (w 0x279c348867111e2 0x152c46585ab0d02 0x20b43c188290fbe 0x1be447e837d0ef2) (w 0x1bbc47f870511d2 0x198c181870311f2 0x152c4ee88e68a97 0x2d2c2148bf28a97)) (q (w 0x10e424484fa8d17 0x1ffc059841d026e 0x291c345810101be 0x170c33786ef0e06) (w 0x198c2c88cdd0a92 0x152c4798b3f1356 0x30e2345c3030df2 0x170c34584010bc6))) (q (q (w 0x23cc2a485910cc6 0xd408045c38a96 0x2cfc4d585c301ca 0x152c47985910a92) (w 0xd633183030df2 0xf3a181c25d0159 0xe0c53f454b95aa 0x178e2f78d3c8b87)) (q (w 0xb9a342c26b0d09 0x15a40d28409147e 0x19c441f468b8ad6 0x20fe47e85f90efb) (w 0x1f7e3c187df0f85 0x267e25184ad1621 0x32606486451689 0x23ba4d5cbf50ffd)))) (q (q (q (w 0x27ce01a88fb09da 0x23c450ecbcd12b1 0x7044028a4d0b16 0x2f2c00d4a479196) (w 0x19fc204856f034a 0x21e452388e709c6 0x29344a8858b11e2 0x23ec46581c1100a)) (q (w 0x6e47c88f3006a 0x2d544e78bc51af1 0xe441c485290a62 0x26e43fb8cf90036) (w 0x20144068d05134e 0x1a640e08625100e 0x162c4f988f511d6 0x23e44a888f31196))) (q (q (w 0x23f200dc03511f6 0x27cc478801b12fa 0x18a413d86108037 0x1ac42e484b116e6) (w 0x269c29e8b3b0a0a 0x1b3434c8683100e 0x6c38388cb0b16 0x184601a88fb11e6)) (q (w 0x128c1438d4f0c65 0x271c333834b1a4e 0x184c383861111fa 0x150200dc8970036) (w 0x198c37342879912 0x184601a88fa8697 0x1b5441687df1051 0x66606581988c53))))) (q (q (q (q (w 0x18ce47f84b10301 0x9ee13d8a971a9d 0x25fa373c67b0f91 0x22643cd47c98baa) (w 0xc0e24883028fbf 0x23c2475c49d1a4d 0x25fe47788f589da 0x271e24e88c71621)) (q (w 0x314a4f9cb231491 0x138c213842b02ba 0x23c461d849d1622 0x119c29b88ef09da) (w 0x26bc365415d91d6 0x5760ae861091d7 0x1226244848711d5 0x314a308c37d0da9))) (q (q (w 0x26e468448eb8ce2 0x28a24d7c5e9149a 0x16b45924a019402 0x129c201843b1402) (w 0x15c426280791482 0x27cc4738bb114be 0xcf4094889702de 0x27ce27688f10836)) (q (w 0xdc01e82750469 0x11a41878c150426 0xed466083ad18e2 0x34b46568a411506) (w 0x195426384c507ee 0x19dc4f98879136e 0xda43098681112e 0x104c1de86af0252)))) (q (q (q (w 0x8d627688f10836 0xcf411a881b11fd 0x13b447884e30a1a 0x8d627688f117de) (w 0x16a13acbbd1815 0x20fc47d85f90b82 0x152447943698d5e 0x16144658d610b16)) (q (w 0xed64b3824c875b 0x146c44b8a411299 0x1a9c15783b51686 0x199c2e983ad197a) (w 0x23ec2fc805b112e 0x16e1b486af107e 0x17e45a189c11a4d 0x225c65e86a7055f))) (q (q (w 0x9ee37f827a86d3 0xda46b08653055d 0x17042d285d30cce 0x179c18e8950855f) (w 0x23a44be85f886d3 0xda43af88fe875b 0xda615785f90bce 0x2fea1dac4090ad1)) (q (w 0x1d7c22486eb1826 0x17e64e085f88ba7 0x1a9e6938c5d1071 0x188237fcd270a75) (w 0x9c437f84950fea 0xeb402d85f90d4e 0x23ec1b482af11f2 0x2b1a02dc6af107e)))))) (q (q (q (q (q (w 0x23c23c436980f2 0x163c373408f8806 0x15040ae853c875b 0x19fc15682e282bb) (w 0xa3c38380fe8807 0x17e6591881a81ff 0x325a353c6f502b9 0x96c54846e78d52)) (q (w 0x96e35186df157e 0x11ae23584750a75 0x17a431486351641 0xc3447146ff86fa) (w 0x341c23187848feb 0x1b5435986b50a56 0x26e441089cb17fe 0x259e34c876d0e4a))) (q (q (w 0x18d413ac2750e9d 0x269c52686b50d72 0x201406887830e4a 0x1a0c49a880f100e) (w 0x1d3e1a1829b0b0e 0x1c9456186391431 0x272e40389a7101e 0xb9a487c90f08f1)) (q (w 0x138c32e8409018e 0xdd438a40c789ca 0x10743a849f386fe 0xcf44324a018cfa) (w 0x19ac61a4a29923a 0x15c62b887d8948f 0x1d4633e84230ea1 0x68400b84070405)))) (q (q (q (w 0xd7c16542038cd6 0x246a1afc66b033e 0x1f661528ad71272 0x246e46a809d11ad) (w 0x23ea41ecb671079 0x25aa47ac8ef11ea 0x30e249cc95d013a 0x13e2238c47708e2)) (q (w 0x24da23bc4bd0a0e 0x1d9439483ef07e2 0x118c10d85f70fda 0x121427a823d0c2e) (w 0x1a0c5588c11130a 0x208436b86d5078e 0x1c944dc8791100e 0x1a64357876d145e))) (q (q (w 0x13d454643ef866e 0x1b5411e8615090a 0x203c3cb83c70dae 0x1abc4c288051372) (w 0x2ac434c8c1108c6 0xfc640389a7066e 0xf3a27cc2ab1459 0x166421b461584d6)) (q (w 0x24de1fa83f30ae2 0x29e2516c4a90875 0x15d2527c639149e 0x541cd45758b22) (w 0x27c662989f08737 0xcec1e3821b0d65 0xf1c53e8ab094e7 0x355253dc37d067a))))) (q (q (q (q (w 0x19c457b4117822e 0x15d62ad857494ff 0xa22064c6ed0191 0x199c5504289873a) (w 0x1bb6354893c873b 0xb0249ecac519dd 0x16e42e842c18cc6 0x271e25389c68ba3)) (q (w 0x1daa26dc5bb09b5 0x15241aa476b9942 0x115622a873286ab 0x152a399cca10fb1) (w 0x5b4043454b867a 0x1a2e33f868a810f 0x2b2290c3e90a41 0x2de05e80b7049e))) (q (q (w 0x25bc4848c7d123d 0x1f66200843a849f 0x2a3e471858d131d 0x53254ac58712f1) (w 0xe601c81470452 0x24620a3ca95131d 0x10043e442298b72 0x1bcc3548c608f93)) (q (w 0x132615684c89233 0x2a562eb828316e5 0xe6e1cd81430755 0x194c355824b0af5) (w 0x128c249424b8cea 0x46408a88568927 0x1f0461f87a48ca7 0xbd410e8a9a8d57)))) (q (q (q (w 0x269c40787250682 0x100422a47a5900e 0x156c2c183ad118e 0x8045ae43ad8c26) (w 0xfdc22087ee8b07 0x13d435a444187ea 0x177423c47c18d36 0x297448e40918122)) (q (w 0x7723f7c9290bbb 0x10142aa4a5d976e 0x164c4fc4a978b26 0x14f24fcc67b0a92) (w 0x168c6474aa18dd6 0x28d60b98a34955f 0x25521b0c3610a81 0x147c62e4ab3813a))) (q (q (w 0x2ace5598962957f 0x36a562c51f0a85 0x45c501845101ca 0x315c4bb88b31026) (w 0x25ec37e897504e2 0x1c0449081710dd6 0x294c08e8abf108e 0x14ec24e8bc91566)) (q (w 0x138a06dcc690a3e 0x2a7429d8bc9090e 0x2acc28f80db110a 0x169c10940db896a) (w 0x3112155c65b0556 0x19742718ae3184e 0x24aa243ca5f0caa 0x31422d3c30b17ca)))))))) (q (q (q (q (q (q (q (w 0x25e2409c6ef0ce2 0x2bd447148b38612 0x2a7614d8aba94a7 0x18423fac7f514a5) (w 0x22ca529c57b0bce 0x169c3b689a507ae 0x2e842a1851d10e2 0x23f414d87f51752)) (q (w 0xbec48a837d060a 0xb144cb830b1256 0x2db406b87fa8b4f 0x35dc43888250966) (w 0x1fd42d38b3d0a82 0xbec48a82c5132e 0xc1447e830b1256 0xb16580895f1826))) (q (q (w 0x2ea205ac0b50155 0x1f522d3c67118a6 0x322c21888b39506 0x2bec48a869705f6) (w 0x23243c789b90eee 0x1fd425384b3109e 0x1bbc4cb85371392 0x132c24e896d058a)) (q (w 0x265c2d3896d0a5e 0x27240b0826d0dde 0x22ca265c7f5058a 0x8122d3c2fb1916) (w 0xc940b2814b014a 0x1f9c3fd81190bf6 0x265c3ea8c4b019e 0x29648a8ad30566)))) (q (q (q (w 0x2a0c60a81190135 0x2b4c2d380a50022 0x1bbc5d484a70966 0x27240b0826d0e0a) (w 0x127416285370fea 0x2d2052c4cb111a 0xb740b5800d1652 0x223417d8d6316d2)) (q (w 0xdc41be8383122a 0x14dc37789971392 0x3842db400d858a 0x2d608381031506) (w 0x81641f814b860a 0x4b2006c00d014a 0x6b413686ff0b92 0x1f52052c5890bd2))) (q (q (w 0x40421c80df083a 0x37c0a4412d9276 0x287c68e80388997 0x1f5427f8429082a) (w 0x29a4096806f01fa 0x198c5a785490136 0x1c143fa81d30cde 0x16a416782b3001a)) (q (w 0x292006c2c51392 0x25e41eb877f0cc6 0x1fd41be85a9001a 0x1bbc4cb81611392) (w 0x277448a400d858a 0x364af8205001a 0x2d92052c9c90611 0x12d4520412d8b12))))) (q (q (q (q (w 0x46428b850282c3 0x342768992840b 0x3a407087d4858b 0x169e03c85b68a07) (w 0x11e22dbc6a90dbd 0xcfc50846df8a0a 0xb144af433f9536 0x1bfc1d6896c8dff)) (q (w 0x238c547858b12f2 0x3a40708d368eef 0x2ed44bc47d5854a 0xb14501896c8feb) (w 0x10643fa483f92be 0xb144b684e30812 0xc8c47187770d06 0x2d2191c99712be))) (q (q (w 0x2d6191892b05fa 0x78c33f866b0ed5 0x20fc28180b5122a 0x2d64af82c512da) (w 0x4020f1c4c7136d 0x78c2d38a030a06 0x257c162896d016a 0x2d40a58992816b)) (q (w 0x1a0c52288c8816b 0x1924155414b86f6 0xc8e2588c7a8557 0x23a2281c6f302b9) (w 0x9c41e745a78d4e 0x192620e8bf0879f 0x17b62f681a90ad5 0x29ea3bbc663155d)))) (q (q (q (w 0x14345f147f58a1a 0x1ee03d8bea907f 0x213e20d807f0b3d 0x29043ff84a917d5) (w 0x314c26383690836 0x22ce44b84e509c6 0xac606582b10cbd 0x197e4e38b0f1355)) (q (w 0x1bb23ffc0df0ffd 0xd447a46ed8dea 0x10642c9865e9357 0x15dc372465f8022) (w 0x197c4d544eb89d6 0x197c44b8bfc8cbf 0x213c591465f9356 0x20e429d85051036))) (q (q (w 0x1a0c40787971192 0x23ec44b88cb0b16 0x2f4a427c383006a 0x213c17b8b2b1296) (w 0x23fc32f88f3112e 0x267c5d884e30a06 0x213e33f84e518a6 0x213c4e3c05b11f9)) (q (w 0x268c5e981a2909f 0x16945cd8401193e 0xd442788f4948b 0x138c6298160909f) (w 0x23e444b823510b6 0x213c15a88f50cfe 0x271c01a88fb0cbe 0x271e5e689ae909f)))))) (q (q (q (q (q (w 0x23cc01a817f11f5 0x2abe1b880c6951f 0x32b447f8951135e 0x139427186550812) (w 0xd447d85870c26 0x293433f865f11e6 0x197c47a8a8f100a 0x2a3e4278879006a)) (q (w 0x23fc24385b31165 0x2a3c47c884f10f2 0xaac17044878cfe 0x314c44b81608557) (w 0x14142fc884f89c6 0x267c37e853b11fa 0x23e447d8c5302ba 0x23d4243867f151e))) (q (q (w 0xe644654487806a 0xd447d84870b16 0xe66477865f11e6 0xaaa243c9ed14bd) (w 0x161454a8cd30512 0xe64474870705e2 0x197c479858b1196 0xa2644b803511f6)) (q (w 0xa26144867f1355 0x1ac419285c907bd 0x9cc42d850d0d6a 0x225c00d82f10516) (w 0x23f434c87070cbe 0x23bc1cc88e901e2 0x20144dc8807134e 0xd447d86830b4a)))) (q (q (q (w 0x18cc474401b8512 0x169a00dc01b0732 0x2abc3bc42738732 0x3c447e88f312a2) (w 0xad447c839911d2 0xd447d865f0036 0x20144dc8a4d0cfe 0xa2413988fe8513)) (q (w 0x6c15a868311ea 0x6e01a88fb0cbe 0x2d42139c3790e29 0x2c8c41f42338466) (w 0x23fc00d88e711de 0x18b2144c85b0a06 0xdc5f0823314b6 0x206c27185850202))) (q (q (w 0x23bc276850d11e2 0x3ac03e828d156a 0x5cc43c8839096e 0x23fc591828902de) (w 0x216c01a88fb0a06 0x40449d87fe81d7 0x3ac4a680810836 0x23ec4bf82af11fa)) (q (w 0x2ed2075c8e9006a 0x102420c88f30b16 0x239c01a88fb09c6 0xeb447942338036) (w 0x23c411986830b16 0x140c47f88ef09da 0x3ac465803511f6 0x1c1c0ae40eb91d2))))) (q (q (q (q (w 0x113437340eb81d6 0x26ac33b884e82bb 0x8d4474423391fe 0x106447e86a7056a) (w 0x23e401a88fb00b6 0x23fc4d588ef01d6 0x26ac271823310b6 0xd427188f48467)) (q (w 0x8d420c88f4846b 0x1cf457a4289806a 0x201452689591196 0x23f4312868306fa) (w 0x102400d88e700b6 0x8cc4a888f3046a 0x23ec0758289056a 0x1d7452e401b806a))) (q (q (w 0x170201ac1a70f06 0xd0c17f405b84f6 0x15a2119c0d701d7 0x146c5eb42358902) (w 0x117422f427b8a2a 0x6b452786288513 0x163c523428b86fa 0x19d42db42ab8a92)) (q (w 0x2c7c04d8742855f 0x193c1768732856b 0x2ccc58242f18c8e 0xf7e37f896c8733) (w 0x27441d185d70df5 0x1dc466843a387a6 0x94c0e843d39432 0x117604e895a83a3)))) (q (q (q (w 0x17d40d8823b0491 0x15c211dc38d0482 0x90649d810100de 0x2f9a124c67718a5) (w 0x19dc37a84a702ba 0xd0c535445f8302 0x145c4ad886d0466 0x143453545038a0a)) (q (w 0x16de11985a78686 0x24ec2ebc0df0ae1 0x16dc4ad45f98202 0x10b42fc886d0c67) (w 0x263c20d85030a76 0x1a64319441b92fa 0x10b425a886c885b 0x264434c841b1482))) (q (q (w 0x1064209898f08be 0x256a20dc01512fa 0x106c216c96909da 0x13b427189688837) (w 0x295c4c6895b0836 0x215464585708837 0x6c17e845f983e 0x200a20dc41b0a07)) (q (w 0x15c41568903098e 0x17e66458af51506 0x10b2319c29f1879 0x106c48882f30bf2) (w 0xbd220dca57131a 0x10645fa442d9132 0x148c29f465f8b32 0x10b2226c445089a))))))) (q (q (q (q (w 0x1f7c4b746a78686 0x13b44b046e792da 0x106a37fc96f0df7 0x13b4432474384fe) (w 0x13b464947ff90ce 0x15416e483997ae 0x841f98432907f 0x1a246298a41003a)) (q (w 0x166456e46898cfe 0x258c27689548b33 0x216e10e82bc909f 0x273a17ac34105ea) (w 0x30da43cc3890722 0x225e4d085510462 0x2c5c6018c210399 0x1524337813706aa))) (q (q (w 0xc2437787030b22 0x10423485e4826f 0x198c38181370402 0x34d418485910a92) (w 0xd541598a7686ab 0x29f46084355967e 0x2fbc5254899953e 0x1794020435586aa)) (q (w 0xd5640b83548bcb 0x3042203c407002d 0x12bc2a148178c72 0x232e28f86c69167) (w 0xae2473c33b0ed1 0x27c429d4817902e 0x219404e886691d3 0x147428b801691df)))) (q (q (w 0x2ac4282854291e3 0xcdc25887251042 0xcdc3178b3e91e7 0x18be1aa829b0572) (w 0xad412e819902c5 0x198c2a48575026e 0x35dc4c88cf306e2 0x24b419b8d11111e)) (q (w 0x28bc4d2879118b2 0x19bc2ce862f0eda 0x6c4b7809d058a 0xb3c69a88e5192a) (w 0x16386aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3456759799952514301659015063176339587286056964),(3,1491011),(5,4464580466589988847624),(6,16913473660),(7,1805979735667294212),(10,163),(11,119860593524869),(13,1474612),(14,119860593524871),(15,4686036011203685048382),(16,119860593524883),(17,14020088513048997437500),(18,10920940892388331790341),(19,1315079681447600137),(26,130870057143776410199203876),(28,623988277804270927761212940436),(29,108313439338637),(32,73753182904654541010337960),(35,89464347790445215167471623),(40,130868802688602808906743815),(45,139104395731106),(53,36573843258872979710517265),(56,15385134050509878386741),(57,9933299845),(58,311994441502579288907440308268),(61,1044949476517945477),(67,386578382959305066761281567924922548912145),(68,262466260059102798556430442500),(70,139101979517073),(71,8707854109071897763973),(72,72845898136035275568423069),(77,9482761497894420971585),(78,16979255381),(80,8892262977721982918792),(82,136904700821568),(89,136904701239431),(90,16912916604),(91,62871743390167550533894278),(97,124824616379946375282081811),(99,886439424999194312759021731943),(100,140204444623079),(101,14363025563),(109,139103657238630),(113,968373436358566035),(117,11363757329598631878676),(120,16980123831),(121,14647106643980540108804),(127,1085498367919267985),(130,37728467801991923714147593660138508100020136460292),(133,140204713115768),(134,26296534901074886576562205),(135,1032478867289171909012273487901),(136,628947897750361596845895303334),(139,1080990365681393769),(144,135254360342735),(145,19647332235249081641074710),(146,13208422760010325221414),(149,2576175538828136249009048058765332),(150,111225861386506744732450857),(151,16711606441),(152,93091826302137192954470420),(154,36573843384974869593858077),(155,1121523313023500456),(160,111225344864159681416273961),(161,1573027),(163,9298240003512342618217),(165,36573843258874079222161425),(173,37783433354946639397535773),(174,9445881518900308132059),(175,2535563671855190644012429787316228),(176,981902929622745245),(177,76775977064526830073716756),(187,26643054691),(188,27381252195),(189,26374619235),(190,138554573168781),(191,206716307120231),(192,17114464449),(194,968361341395009670),(195,21103746043025966491407435462085197854),(199,1315075283132653572),(200,1720444884026351671),(202,93998668456996079970009126),(204,345768760463617649278472095382444881191067),(209,810742502202318980),(218,262460819745340580137078677510),(219,262474118076930293647676858374),(220,10847144912193109417990),(221,136902486327429),(223,15237573608719084118071),(224,206716307120169),(227,314473343821745462803484106781),(228,9371756723147742289941),(229,8486204891529061244949),(230,819750800968704134),(231,1035923583082487942),(232,1035932929870848134),(235,9334971335138363023492),(236,93089501958333012635713545),(237,1153060609002537147),(241,17114521747),(242,118210453495943),(243,279808000370424893023302664236),(244,11474383756343523115049),(246,1112492474403037348),(247,1044962121035686024),(254,13208337187766362595375),(255,311992928758686608703401328670),(257,9335070434673412186245),(258,1126020317460029597),(259,1072075721353374567144484126761),(260,886463599641382996314285588558),(261,1135012671898681519),(262,51509329287318229683920250671667920900),(263,64984448822273224489754665),(264,139104060186781),(265,102266259734690),(268,2150158270771006118243477641109550),(274,8154397711225463095432),(275,1139538264241643693),(276,14020390286112150470763),(281,11363757346091440709661),(282,108202919607636519910367311),(285,8620910540316525224013882622099503),(288,131951932637330),(289,13577312602188096593959),(290,17181843676),(291,7748456757111532191891),(292,17114554583),(293,631425288912419899384035377314),(294,17181941979),(295,792358399828260159625506553904),(300,120956950651027),(301,77380661434359821083836578),(313,117571946960034927953240108),(314,17979519895102508852026263637488185383005169610031756013273106),(316,1148545463831945391),(317,1139532216122589270),(318,136349240860792),(319,1974465),(320,1139547059999326328),(322,77378373745326616365777041),(323,140754602811582),(324,1711436586065436741),(325,314473344043282059563471659049),(328,9335151509363181977757),(331,37781330218940160975044630),(341,132506654777517),(343,1153061707843330238),(344,619044377583625476289812922523),(352,9445872513350387859624),(353,6789217066326187851933),(354,138546787311701),(355,1335416),(358,65894242622850078675615876),(366,104465954168998),(367,37783396443433098956496925),(370,1107989974287311029),(372,544994385696464934),(373,1139543212849692880),(375,136905372393653),(376,950365086773846164),(378,114859316629765052390809620),(380,136905372795064),(383,1387141674270367764),(385,131402243891334),(388,17181909223),(394,130870721258093759498174490),(398,15973802199),(399,17181565073),(400,11363487112521276694548),(401,2089201),(404,7748766872050630666602952947908646),(408,1711436584052023325),(412,9076694405056833142919),(415,6247244621162348395399592877989894),(418,14020088508101261893661),(419,1884323),(420,139104396042404),(421,17114800369),(424,16980582631),(425,1098979476296319109),(426,16711999542),(427,1148524020133806237),(428,7896143325533235085445),(429,1139540463667921060),(431,1139510223473844372),(432,2097357),(433,38387859393794253418905662),(434,1139547611433173224),(436,116009349562505),(438,1135011022027219100),(439,26296424243129542303277076),(458,139103052660764),(459,136349374939152),(460,945894393560867997995703713862),(461,140200551833772),(462,139103792021709),(465,42540448193913860576672023174561677471),(466,140202498195649),(468,113812205461649),(469,1148522920622260386),(470,16175128791),(471,12349317267),(474,13208765033582005379170),(475,6788946811858658451509),(476,500937686014194698329746387982416809009185),(477,14647097636781151133702),(480,1387141674538803220),(481,127556503347336),(482,38387564029689350561570836),(485,96718751334932020552007711),(487,11806479219254303629329),(488,4259864304158117591572888042621919925507555368),(489,37783433282871452972195881),(491,11437445230550093045801),(493,89464975227449398050234376),(495,16913186940),(497,14130701413602044952646),(499,118207298977924),(500,67),(501,342311506039324676),(502,262474421489161483201370275844),(503,765085332285368784425711026229),(504,933445177628094913627862581301),(505,887298196832829572),(506,896305396087570564),(507,950348591616016516),(508,124804368744580),(510,421967749017621098016838501415330152333316),(511,9408965508352879984802),(513,968375087236694163),(515,119860593467525),(519,1468220762757849094),(520,1468229558850871302),(525,16107708528),(528,14430101639),(530,314474552821352054828417941533),(534,4686036011203349512252),(535,13577312602189103489072),(536,9224362942036186472595),(544,7932829615108083712054),(545,15053020595190753755202),(547,923326993851793540),(548,140204712845502),(549,932334193106534532),(550,140754401484956),(551,307041169708493860410606764060),(552,986377388634980484),(553,11437553313092724973609),(554,8043748803320637948006),(556,756683909819277361),(558,139104327958615),(559,16107634869),(562,1099005867595538637),(564,1941709),(565,1679501),(568,136904701485197),(571,15385147559110341468186),(574,1468229559052197894),(579,118210453553335),(580,1153061706769506511),(581,8818476021218823700615),(585,1085498365973151886),(589,12953510024),(592,932341890560434312),(602,1679517),(612,986388934245384339),(613,990895282651873427),(620,136354206777360),(621,33854018585804027250196524),(624,76473118348258281222381701),(625,1761478),(628,17114521735),(629,631424986976108388512588873895),(636,860288146155643045),(637,628947897750361596845895565510),(638,1044953324808372359),(639,75264155684695099590377606),(640,1704029),(641,16107708468),(649,995408780232728640),(652,63473212966837899587181743815665393708),(656,6287759928510736227634059071889414),(659,122407650373614628820762655),(671,17181671631),(675,16980517084),(677,37782916774043986040168465),(681,129757942939812),(684,421971238626495623837783361260723659489286),(686,11437373169107428777991),(694,80273342496889),(696,131951194325124),(697,968378385771675814),(702,1071984270166769830),(704,12148088979),(705,1135012671898640540),(716,132506654629974),(719,896305396825784454),(720,314474553079777614144219832368),(723,11400650854581838192669),(727,111225344855152482161336337),(730,1044962120297414791),(731,4612235504314862706717),(734,7181353014),(736,16980517040),(737,38388006873149807557607455),(738,140200686051494),(739,1153061705292898463),(743,33853944816841031409844268),(744,4575283464424686731308),(745,1148557009308401879),(747,1080950232232018052),(748,9445872508952140120269),(749,16980517021),(750,117660630065216),(752,51178016225478991900676069276831260692),(753,172884213875458018691234231915361341915180),(754,5111771407403501696462487863787688),(758,108203030288100962167283753),(763,13503521126143398363182),(764,131955825246391),(765,120409275228317),(769,121509860630685),(772,9445872422628866105397),(773,1144046262788341966),(774,1080995317645164718),(775,1144046262788145295),(776,14093884496544365289527),(778,11806479192864413949969),(786,4686036011203483729982),(787,77682782190773638266167432),(788,314473646274736963220564008998),(789,14130777965446639697951),(792,9408924972660920287408),(793,15385134050510213914643),(799,13245334237813953413158),(804,1044962121102794887),(809,72543150154257864512987270),(815,1085494518219407493),(818,269902968529932455462302138396),(834,38388006850631808145678353),(835,27919196281),(836,70125630574461072201498756),(837,886430054901723530367471509602),(838,140204444156073),(839,140754200461495),(841,140754200363192),(842,136901613322292),(846,37783470270965980770877486),(851,38388007003777839204311069),(853,69294386217543248529812264674453372978),(854,14093884491596093415511),(859,14093884496544566468639),(861,17114833115),(862,13208765033582005379110),(865,1153060609002856636),(866,65894242622850079749456006),(867,1153060608667254972),(868,8855473088856117289024),(869,140202162667718),(871,1153060608398819533),(872,314473343821916618283236646953),(879,8707800064226497757277),(880,140754603065534),(881,14093884498192089202719),(883,628949710179360359769969492054),(884,76171329727821077353734340),(886,140202430963895),(888,37480722203628425615786028),(893,139646433435735),(895,139652339056761),(901,918843738142531741),(902,14093884496543895527471),(903,1769950938648330244),(904,1787965337157812228),(905,1121526065158439108),(906,1751958533056086060),(907,1823994134176776196),(908,3318039),(909,76171329727821077353644228),(910,945855437886095507),(911,15385147558008749203476),(912,12655038443398636167190),(913,3514653),(914,3547445),(915,15237506058024618049606),(916,1769972931565568044),(919,9445813950610769805424),(920,3481873),(921,74357940782199960312914068),(923,3252501),(924,3252503),(926,101709120962600),(927,3318043),(928,9150575918453019123741),(929,1581168),(930,111225861422538290530746416),(931,1139530566855147724),(932,3318049),(934,3252517),(935,20771641885506934479092479140827562013),(936,8560329705974398378119),(937,3252519),(938,252559716987521837670137520149),(939,10957861432924002074662),(940,11843278096073809510408),(941,3481897),(942,3547433),(943,140204713033943),(944,14352044320389790793794),(945,1783483730447679532),(946,14499618272979467206722),(947,1819512527466643500),(948,1842030525603495980),(949,76775866442592694123798676),(951,10920940888539839766533),(952,3121461),(955,16712081623),(956,14093884498193834369086),(958,16980582615),(960,13208949690512576405571),(961,3547447),(962,14942340130748496445506),(963,981897982156251301),(964,4612194975767178092576),(966,1148553160883462334),(971,3547457),(972,1139532214645030940),(973,1711437685778645084),(975,3318087),(977,61150735102737399022023700040867266605),(978,13909417057452846129197),(979,14610298737421724516418),(980,3252569),(981,17181671569),(982,11806488200064943915055),(983,3318111),(985,3099179117818564100100),(986,3514709),(987,10671571007),(988,3383639),(989,9371765736939972976680),(990,1080995317645107374),(992,1711436584253612092),(993,886458763938104537795170590758),(995,11363487112520941248532),(996,134156593717453),(998,756685010740740136),(999,80273342496852),(1000,1044949475913769093),(1001,864771401797632064),(1002,74356280539203979544117397),(1003,1143994578694602878),(1004,127557309145224),(1005,12349317253),(1007,4686036011203349512284),(1008,3481959),(1010,1301598570319036460),(1011,98966516703367),(1013,963850593599782998),(1015,136353804714048),(1016,127008022921378),(1018,38388006841624609830600733),(1019,3481969),(1020,945897415875471082712038236208),(1021,38385793119740276307787796),(1022,1860053722890649650),(1023,117658214146076),(1024,963869836059918422),(1025,69521167673649961752740008),(1028,3121529),(1029,963863238788849750),(1032,4464580475937112850464),(1033,17114800343),(1035,940927521757171778295085572116),(1036,16175128711),(1037,4686036011203080978492),(1039,15790975927630359339028),(1041,17114800359),(1042,1134992872366907445),(1049,1396163716931960851),(1050,51177427936563469212387987540404125700),(1052,981902380337037433),(1054,1080969473349263401),(1055,855785096552194183),(1056,51177427936563469212387987541813526534),(1060,1720444882952609823),(1063,126458199482470),(1066,12349513875),(1067,8855419053362740609158),(1069,11363685274753373151252),(1072,279807698323495988993156718633),(1073,1117012568181407864),(1077,140200686051506),(1082,131956026777806),(1084,2576128490155799620174094440693791),(1087,1114133),(1091,1148522370866495654),(1096,1148555359436529823),(1098,5172588922931881048809895034667170),(1099,73753035303651214967914644),(1100,37783433354935644885262384),(1101,16174350469),(1102,9408956502253807853688),(1104,114362497958021),(1105,11843372695856515293204),(1106,17114800348),(1107,37782068102212808392048669),(1108,8194355942810861777645007886712854),(1110,38385793119740276307787798),(1112,1639378441399410732),(1113,140752253984913),(1114,14429569159),(1115,309519165960660268824102510624),(1116,36573843348948821488345117),(1117,1387177408666705956),(1118,11806208974137992667153),(1119,1144034166146474110),(1120,11437445226701668032534),(1121,38388007003775639509983263),(1122,89464680079549715785760804),(1123,15503941847),(1124,11806208975237504294929),(1125,1153060608666992797),(1129,11437373174605322534943),(1134,14610298723676822274079),(1139,123617277219031559224901678),(1140,1108006469041791109),(1141,16711901399),(1142,1044962120432017574),(1143,139102583488540),(1144,121509860581509),(1145,93398965383633180610273333),(1147,7464233777429549245094465548714012),(1153,15503909011),(1154,4686035992508094652447),(1159,4949492319301976595413297863753896),(1164,140203907670235),(1165,139102583586856),(1170,51177427936563469212387985891740778502),(1176,1153054011731804365),(1178,4464580473187998277652),(1179,8523125425466923597956),(1180,139104865665144),(1181,1286277),(1182,38388006967746290789048373),(1183,4464580475937247166496),(1184,36573843258872980180303901),(1186,38387859353240413409640479),(1188,1116972980930379896),(1189,13221953669),(1191,968375087236456583),(1196,108202919607636518030991401),(1203,51344007512730298545539453113579569196),(1209,1157564204669861942),(1214,16980304065),(1217,1396163717401862163),(1218,208924121587772),(1219,76473118397796776538341508),(1221,111225344855152482161532969),(1228,11806208974138932191261),(1229,8855473083358559150134),(1230,1720444885033271358),(1233,76775681921134051743604901),(1234,3383607),(1235,3416445),(1236,131401304367238),(1238,96718677764131257546350633),(1239,124826276857169123924820030),(1240,66498963570875804693971084),(1241,1396149973036736534),(1242,11437373172956055117855),(1243,17114521810),(1244,3383679),(1245,38388006882168002063015965),(1246,38388006850642804872568861),(1247,6936791010669057171596),(1248,1761487),(1249,2150098843603716459575852614696964),(1250,101712879157288),(1251,124829523547181439458795582),(1252,141303955292224),(1253,113945870693639722681868329),(1254,74772428357672),(1255,262470492037476332793191841836),(1257,1067480668794552456),(1258,3416349),(1259,2576128491667288936085707345477676),(1260,21104029996757999467943174895263260718),(1261,1396146124611698710),(1262,2039991),(1263,1085473625350619293),(1264,262472003637517751443241058334),(1265,16040779983),(1266,17114562753),(1267,101712879058984),(1268,140204713124072),(1269,111225640025578959729721392),(1270,116011430297783),(1271,11400551742402673942569),(1273,14352044306644888551455),(1274,140200014946463),(1275,3416405),(1276,15503909030),(1277,139104932782264),(1278,15503909074),(1279,139104933036216),(1280,1044962122311065735),(1281,1761415),(1282,14093884496543291547703),(1283,1148522919883980959),(1284,3137857),(1285,132506722025608),(1286,2629943),(1287,16712081592),(1288,1387138925356941332),(1289,136905774579798),(1290,138001461469350),(1291,1029999361982862476944028876841),(1292,11363757328498919055401),(1293,114361021636748),(1294,108206793450914146771460137),(1295,136904701411492),(1296,968383332164452484),(1297,36574175475913290428973073),(1298,1148522370933645490),(1299,1153060609606459549),(1300,864776898751397949),(1301,127557107761288),(1302,1085495067304034440),(1303,3416373),(1304,968374535534575763),(1305,9445872508950931939516),(1306,11806208975237504278545),(1307,851279847053607069),(1308,16712081639),(1309,132506722009233),(1310,140204713099502),(1311,135254360244403),(1312,981902929958592674),(1313,3449209),(1314,1144046811939971252),(1315,1085495068713197741),(1316,36573843258876828940754973),(1317,139102583701558),(1318,3383655),(1320,118209849516198),(1321,63475626845966233275256259222272745527),(1322,855771350375227534),(1323,2040001),(1324,314474553079777614144354091056),(1325,1144045712428294318),(1327,14430126263),(1328,69521167678153561380028550),(1329,1445725307562344510),(1330,623994323909180582197724250245),(1331,38385793119740276106379296),(1332,134155989696645),(1334,1212561),(1335,1507473),(1336,314474552304843223513463930918),(1337,114859759342613973703311405),(1338,136901613486132),(1339,136901613240372),(1340,11437553318590417354790),(1341,38388006873149807222194205),(1343,136904768676021),(1344,34714098371530974360876913147404806476809793323014),(1345,1507461),(1346,77078097897519443577815218),(1347,1445724208050700348),(1348,37783433282875301464260644),(1349,1387154318989631508),(1350,2271904730338006202848682145497134),(1352,1153061709319946478),(1353,38387896201690914952200230),(1355,1099005317839356037),(1356,1139514621721690274),(1357,1387141674270367780),(1358,19647332235249081842401300),(1359,11806479192865823432752),(1360,17114833116),(1361,1396149973036736550),(1362,1878069769794920477),(1363,136901411995702),(1364,17181909175),(1365,11437553318590417379366),(1366,1099005867595431973),(1368,1711437685778513980),(1369,139103657705574),(1371,140754200477928),(1372,19647332235247982129479712),(1373,19647332235247982129446932),(1374,9445818464106941382829),(1375,16979828881),(1376,37783433354935644885319712),(1377,14020088513050473668653),(1378,140754468602013),(1380,14765646023),(1381,277331515939624790701357154348),(1382,14631444615),(1383,16711688375),(1384,1117014217448464504),(1385,120407194755216),(1388,136901949841589),(1389,314474553079777614144354091049),(1391,104464276234387),(1392,11437373174605322436639),(1394,136905574195431),(1395,936828446616682629),(1396,11437274089915827929119),(1398,14020088513050473570349),(1400,113260906021007),(1401,1116979029250982008),(1402,1507497),(1403,136905708339381),(1404,19647332212727234408218646),(1406,16712007863),(1407,113260906135695),(1408,17181909176),(1410,14093884496544566927454),(1411,3137895),(1413,2150098845719631841347876782391300),(1414,135254628819142),(1415,118210789040275),(1417,1148555358362935479),(1420,130857387352233),(1421,279807698323500495343442247728),(1422,11806488200064943783967),(1427,1724914395572043808),(1428,12349399175),(1430,12617996332615759978518),(1432,14905446628856175190060),(1434,14020088513048594579485),(1435,17181671629),(1436,17181941965),(1437,17181843663),(1438,17181663389),(1439,16711999672),(1440,16711606420),(1444,1080990362929848404),(1445,9076843046387410083975),(1446,1022420481855627428),(1447,16712122552),(1449,1085494518219325606),(1450,309519165997544756919495245870),(1453,105565465780288),(1455,1945624866401779772),(1457,1044962121102721159),(1459,1080943079768596521),(1463,1080943081043664937),(1464,132506654916744),(1465,1153054011597586608),(1466,981897982156128310),(1468,2097245),(1469,1720444885033402430),(1471,14093884498192089227295),(1472,9297978754048064987190),(1473,9298194926832661831741),(1474,1130537662727880868),(1476,1153061709319946430),(1477,11806425149670160670752),(1480,1099005315826131108),(1481,4686022490505305563183),(1484,13577880060690558484528),(1485,16174915748),(1486,108202698242201285109932073),(1487,981897982156210240),(1493,1711436584052031547),(1494,1148555359906619582),(1495,1720444884831576111),(1496,14429905043),(1497,14429618311),(1498,933445176853336168330711982121),(1500,262471399174598936929398964252),(1501,1711436584052072507),(1503,1396220891536703526),(1504,1720444882952659003),(1505,12953493637),(1507,113945944521174806136946767),(1509,16510542003),(1511,1720444884026376251),(1515,981902380337037398),(1516,981897982156013608),(1517,19647258425752038611853334),(1521,38388006873149807557795872),(1522,11363577191111095369757),(1524,3991977687542609296293890848450006720660520964),(1526,933445176853336177676560818217),(1527,1892567),(1530,127557309087877),(1531,255035295425001063863829135382),(1532,89464348038150891925479460),(1534,127008022741124),(1535,1720444885033402462),(1540,11437445232199360462895),(1542,16712081577),(1544,14020088513050138124341),(1545,2097359),(1547,986375739904491654),(1548,12349243537),(1549,101166344470568),(1550,1387190602537803812),(1553,14020088505352482988085),(1554,17114800312),(1556,101165607035013),(1557,14093884498192558989367),(1561,135805256892580),(1564,136905037242564),(1565,2097393),(1571,1212425),(1572,16980582620),(1573,1212551),(1574,1108018014988288207),(1575,435612606275438937280907693534607654928390),(1576,17181909238),(1577,16510574807),(1578,761937),(1579,16980582557),(1580,16712007873),(1581,1148545463832297679),(1582,1802385),(1583,519972560685230346670207241320874834755615),(1584,1153061709118578919),(1585,1802321),(1586,2089209),(1587,1802447),(1588,17181941917),(1589,14905446628856040955950),(1591,140204444647656),(1592,1116998272919437460),(1594,132506722009224),(1595,10921224649951651635208),(1596,1720444884026400827),(1598,11806488200064943972400),(1599,38387859353240412604325905),(1601,11363577188362316300317),(1602,6198808639032118452264),(1603,1507337),(1605,1507463),(1608,1139543212446990500),(1610,16711999669),(1612,16711868600),(1613,1974492),(1614,1974365),(1615,1974405),(1617,2097233),(1618,99515802632276),(1619,86321663098964),(1620,1144046262788145329),(1621,132506654990502),(1622,9408965509455545819295),(1623,114362498449541),(1624,13960323229),(1625,11437553318590417379350),(1626,623995533130310265680986349732),(1627,762659318182941565120581632004),(1628,16711999681),(1631,14020097521897116762141),(1632,981889732597473426),(1634,12953510036),(1635,981897982155915292),(1637,7600927857562304512143),(1639,15089914069593136472110),(1641,869299743725289634),(1642,104464276168851),(1643,131957436235919),(1644,1507349),(1646,136905574121655),(1647,14093884496544566591535),(1648,990895282651873413),(1649,2211017883516157902312198535028742),(1650,2576175535806559587752570792615984),(1654,67133762608537995128238390456628027445),(1657,11806425149670295044137),(1658,1711436585126060123),(1659,141303418421312),(1660,14093884498193834369118),(1661,4686036011203080994878),(1662,11806425149670295044141),(1663,11806479219254303899693),(1664,115464222261428487545389103),(1665,111225861386506744799559727),(1666,113945870734198511432958029),(1667,14905541226988472623148),(1670,1117012568382251128),(1672,11437373174605322559519),(1673,1135039063399112876),(1675,127557308579909),(1676,9150301219222755385464),(1677,172884213733441533455185132102504478523436),(1678,121509860581523),(1680,7674561688927273549959),(1681,140204712976591),(1684,111225861386506744799698991),(1687,14631444613),(1688,1117012568382750840),(1689,71945804071843358302318007261224648710),(1690,16711999657),(1692,1035927981732978822),(1694,2535563671855448907461402672087084),(1695,140753663393997),(1697,115457101755155197461012511),(1698,1139547610358267958),(1700,1076464776895717551),(1702,127558516908165),(1708,124826276857169123925016614),(1709,1139532215585603648),(1711,9335174033410109112488),(1713,16711606408),(1714,2150098845719558045365482201071620),(1715,37480722203630075017445420),(1716,11363577191111229612061),(1722,111229292480905554287927337),(1723,2040049),(1724,111225861422538290866479152),(1725,120407194837055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610518 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287c2a882011a25 0x198c2a481371472 0xa6c16782b70312 0x51212ec59d06aa) (w 0x225c10585e508e2 0x19bc5728199026e 0x152462c8355059e 0x2694688888f0cc6)) (q (w 0x24b419b825d0eda 0x6c4b7859d18b2 0x58c06781c906aa 0x2741628d35192a) (w 0x325400d414592de 0x25845f7814482c7 0x66619b82fe828b 0x20540d289b914a5))) (q (q (w 0x72634c8ab114e2 0x1482105c37d0255 0xa6c16a82d30096 0x2a340fd8aca84bb) (w 0x13fc222835883f7 0x129c2008a1f0346 0x4dc10080b30bca 0x167457b86630a92)) (q (w 0x1c0c1aa82cf0cde 0x101c61c40b38612 0x107c3e98b9f08d2 0x23ac27189030846) (w 0x5141be83510166 0x181437040b386aa 0x34d441180b2856b 0xa6c10340b39972)))) (q (q (q (w 0x118c24281fa840f 0x7ee61586d509ea 0x1d1a203caf70035 0x5c00e802107ce) (w 0x7ec60843e78a36 0x20844168ab1130a 0xb3c0038699040e 0x208c0a241fb866e)) (q (w 0xd542ad81fb0847 0x11160598351001a 0x5143228b790391 0x165c38180c915ca) (w 0xa6c19b844511be 0xd4400683550cde 0x2a02064c1631a6a 0x184455585ef0356))) (q (q (w 0x16e44d28a2f1856 0x1e44410882d0182 0x81c45688990f1e 0xb3c003826d135a) (w 0xcdc095829b0d32 0x154401c809a8183 0x198c2a485910612 0x304435a85c90a0a)) (q (w 0xc1400d83370d32 0x337c3aa4145801a 0x26e46598aab056e 0x208440a87830e4a) (w 0x4ac06780c1028a 0xc1400d829b066e 0x1c2ad8699167e 0x340648355059e))))) (q (q (q (q (w 0x34d465c80b306a2 0xf401c40b38846 0x56c50f885f0346 0x17942e4846f08e6) (w 0xb3c09b82010082 0xd5414d82b30d5e 0x28e42c885490cc6 0x32e469a80b3123a)) (q (w 0xe434c84228073 0xe434a8b3e8073 0xe605980a50166 0x10648f809d1239) (w 0x2d8a052c37d03f5 0x10141ac40b39696 0x81c2ae8b0a8183 0xa6c16780070f06))) (q (q (w 0x29635780a48193 0x4ae4788d1d07e9 0x2e7a09bcd2f17e9 0x1b120a2c4a7093a) (w 0x56e253849d159a 0x238a0b1c0170599 0x219a0e4c8cf190a 0x215a0fdc91f067a)) (q (w 0x347428b82cd803a 0x8416643098a3a 0x22cc59e831f059b 0xd46257853a863f) (w 0x96a1aac5ef16a9 0xd6637c88af0cc2 0x6940db82370221 0xcbc35a41118ab6)))) (q (q (q (w 0x82e19b820a8847 0xc22222c37b052d 0x1bbc45284699826 0x11c6286891c88df) (w 0x109455881330571 0x296a27fc33d0536 0x9c41e5452184a2 0xa5e1be82968797)) (q (w 0x2aea1b2c66106c9 0x23122bac29b06fa 0x31bc4724591835a 0x9ce1b982728b2f) (w 0x12c441b83cf11bd 0x19c4586459d8966 0x181633b815c8bcb 0x1a041de89c51601))) (q (q (w 0x19b40ae462f8e0a 0x123454846458072 0x2392330c6770d96 0x13b446a466f8302) (w 0x231c0ae469591ae 0x1bd4233848917b2 0x235c33b866f0c26 0x239431788e109da)) (q (w 0x235447286f50a7a 0x237c258866e8d8b 0x2fbc08b466f8d8a 0x1b1613f862f11c2) (w 0x235a365c8c7026d 0x1f0429a470589da 0x7240b98be28a6b 0x224c282812b10b2)))))) (q (q (q (q (q (w 0x270429d86af119e 0x41c070830e8eab 0xbaa3e0c07f14da 0x1d5447185c10a42) (w 0x1f0441b84b10d9a 0x9fc64f8a030f9a 0x13b446b84e3059e 0x23543418585022e)) (q (w 0x724524452191c2 0x34fa3aac859119e 0x1f0659d8bd90a36 0x2944271805d14c1) (w 0x39c00d47d394be 0x208e56c801a81cf 0x224c6298a4109c5 0xaa6154801a90af))) (q (q (w 0x1882321c6431709 0x16a44bc5f1175e 0x6a02dc09d1156 0xe5462e42fd85fa) (w 0x1bd424443958252 0x56c04748998302 0x9241848571059a 0x544e08a03136e)) (q (w 0xd761ae801a9157 0x6a0c9c1930035 0xb2400d4305860a 0xb96172801a8593) (w 0x6a165c2cb0035 0x19ac00d48af937e 0x3b615980ec8cd7 0x6a070c0e10035)))) (q (q (q (w 0x19a400d40e981d2 0xc06180801a8cd3 0x6a176c2ed0035 0xafc00d42a5854a) (w 0xa9e153801a857f 0x6a1a6c34d0035 0x66c00d434f869e 0x67e0cf801a8337)) (q (w 0xc3a0d0c1a10035 0xacc0d1430f8566 0xd9e15983668347 0x6a313c6270035) (w 0x27d400d48b3946e 0x23c654c801a918b 0x6a1a9c3530035 0xacc1b648f5969a))) (q (q (w 0x38e071801a86db 0x6a47cca270035 0x1c7400d48fb994a 0x16062c0801a8e3b) (w 0x1f9a42ac8550035 0x2f0c00d47e78566 0x7b60f6801a91fb 0x6a3b5c76b0035)) (q (w 0x2d6c00d42c38586 0x2536159898691ff 0x357a113c2270035 0x353400d49518566) (w 0x75e0eb801a92ff 0x31c2177c2ef0035 0x29fc00d49858566 0x8a61598228930f))))) (q (q (q (q (w 0x6a399c7330035 0x291c00d42038406 0x243e159890e933f 0x29121afc35f0035) (w 0x2d400d49a18566 0xac615982b0816b 0x6a159c7d50035 0x200400d445f88be)) (q (w 0xbc6178801a8fab 0x255200dc2ab0035 0x1112155c95d0072 0xa6c641444581ee) (w 0x41c03787d49003 0x9bc00549ab8206 0xbf44d5400b8b1a 0x37c03787ea937f))) (q (q (w 0x27463ed8103020e 0x270a4f8c7e70205 0x3c45258935065a 0x1d7455281e112da) (w 0x6340c5880f100e 0x2c13780bf0d06 0x18442287eb0b1a 0x41c5378a8311ae)) (q (w 0x26fc06b89f115ea 0x254c499896512d2 0x62e13f89d10ffe 0x256416b804d081d) (w 0x1ff40bb85e9035a 0x1d8c4e7879f097a 0x172c35a832f0ece 0x1bfc373869908a6)))) (q (q (q (w 0xc2423d8c130dea 0x1e0c49989650a0a 0x20145268807134e 0x203c39283df1432) (w 0x9fc4b4858d0d06 0x235c17989090536 0x254c0c582fd060e 0x2d542668422881f)) (q (w 0x17bc2f485cb0d56 0x13cc13786210c46 0x31741668495108a 0x114c63384b50a76) (w 0x1e0c40289330d32 0x20343fb8807134e 0x25a42c68683101e 0x279437f44238536))) (q (q (w 0xbf41ef840f0846 0xbcc484830711ae 0x103e13f89530316 0x172442284950b5d) (w 0x147c10887ab0a86 0x20343fb840f0e02 0x9fc4b4858d0d06 0x8460c5830711ae)) (q (w 0x1c0429e8c1304f5 0x8443ff8aa512da 0x25a42c68683100e 0xc1c17e88d704fe) (w 0x2a5a0c5c9530316 0x164c4a682118a92 0x21e2207cb910a92 0x2782211c5310a52))))))) (q (q (q (q (q (q (w 0x1a6436a899d090a 0x20144dc87f8890b 0x1d9a25ec80d0fee 0x1cec07d83850716) (w 0x2782007c00f0e2e 0x77a1c5cd3d0712 0x13362c485e90eae 0xa1a2d7c0cf0571)) (q (w 0x862143c3a10dea 0x187467a8311175e 0x201c4d3842d178e 0x2ffc312880d0fee) (w 0x1a0c68288051372 0x2ca43f542198d32 0x62c567896a8d57 0x220404e88828dcf))) (q (q (w 0x1d5e4518b8a8e77 0xb2a3d5c49d10e9 0xdba153c2a7069a 0x18121a6c0d70686) (w 0x150461d87ab118e 0x2cf4698854286df 0x25723fccc1315a2 0xcac47348758a1a)) (q (w 0xc6409f836a90f3 0x281c3728cd702d2 0x193432d82cb045e 0x10c0be86430aae) (w 0x101433581a10422 0xc6619e86b482d3 0x205a172c2ed05c9 0x11021b5ca2f134e)))) (q (q (q (w 0x184c16644418286 0x1c7c403445588aa 0x1a6462f46438d06 0x1c3e38787be902f) (w 0x5a451c41b124d 0xcc5cd8c3318a6 0x290244dc89b080a 0x61a473c5150a36)) (q (w 0x206c3128cfb0a12 0x61c287881a830f 0x168c1b24187867a 0x18ec5ce494d92a2) (w 0x20143c18a4d05a6 0x304c1664951901e 0x16c4dfcb39049a 0x247202dc70112a6))) (q (q (w 0x1c064af890701e2 0xf7a162c09d0589 0x245433f89ed09ca 0x62a4e8c3df1256) (w 0x1c044e882c512fa 0x73c0f5807a8e03 0x106432e857305c2 0x13941fb814502c6)) (q (w 0x27045d88c5309c6 0x2404020867f1406 0xe344e88701113e 0x1ee1b882370702) (w 0x2cd20a2c2f114bd 0xa9440141638686 0x6b44a841eb85da 0xbc63ff886e846f))))) (q (q (q (q (w 0xb5a0afc5ef02bd 0x279207ac1ab01ea 0x153a233c18108ce 0x1c0620085d50b4a) (w 0x200e07280df088d 0x48e14d83350245 0xc2e48f830b1505 0x198c2d58c330d21)) (q (w 0x424186803d007e 0x232c4b6403d861a 0xc9419a833710ce 0x25bc5098b88807f) (w 0x26941eb8aab06e2 0x1be414d8be50eda 0x227e01c8963035a 0x2422465ca1318a1))) (q (q (w 0x25bc13687fb1ac6 0xcd45078c2512d2 0x19141b08bd692a3 0x1134538896f0696) (w 0x227c4b6809b0a1a 0xbec48481ad0536 0x33c01c896312a2 0x1f544a98867066a)) (q (w 0xf446b810101ca 0x4603c80110616 0x49201eca5712d5 0x18a4185c6390c7e) (w 0x1f84092444d86fa 0x17a431fc77f0c52 0x219a322c37d1556 0xd6428f8953113e)))) (q (q (q (w 0x1624322896f1426 0x235c0d6894d12d2 0x2ba21acc03912c6 0x29c23bfc999141a) (w 0x25b419b88cb16f2 0x2c04182829b06b2 0x258c3478909035a 0x247c46b86630072)) (q (w 0x6b41be862886b3 0x7ec073876a8c53 0x1aaa347c91f066e 0xdc417082dd055a) (w 0xbec339868f14b2 0x9b42f486291212 0x25bc4b486990b12 0x1be4377870312da))) (q (q (w 0x235c01e891f06b2 0x198c008803912c6 0x202c313401192d6 0x19344b6893d0b02) (w 0x1a44484891f0df2 0x25a44b78c590d26 0xc3434685ab025e 0x258c3318011181a)) (q (w 0x492008c96b0072 0x18fc1eb403d83ce 0x295c48f412f835a 0xd660c5891e83cf) (w 0xb6402682a301f5 0x6b42c5823714f2 0x1e0c3b184db0e72 0x1aca11bc37d101e)))))) (q (q (q (q (q (w 0xe3c09745818c72 0x16d62c985b48c4f 0x1b7231fc64d0f19 0x6a449243ab8756) (w 0x20842b78725035e 0x1a6438f86b50fba 0xb2a0d4c3430bd2 0x208457641af833e)) (q (w 0x1a3634c872512ce 0x48a29cc7ab0a71 0x2c9a091c37b01ee 0xb02347cb7f0706) (w 0x260c69942c18dee 0x2a4c41681b30f06 0x1aae19b829b1856 0x279c0738c1908b1))) (q (q (w 0x2774466893d0b42 0x2ac428688590d02 0x235467c8827134e 0x279c07381028b43) (w 0x16840e483370dbb 0x1abc467817f11c2 0x168667c88291486 0x1684317817f11c1)) (q (w 0x168667c88291486 0xa9237bc97d11ad 0x13c2b981b50f46 0x18e41b887bb06fa) (w 0x1b641cc81a5047e 0x35643fb8bc1160a 0x20343928a4d1372 0x161c0bf880f100a)))) (q (q (q (w 0x5fe2f486cd11b6 0x2c1431a8a4d0d15 0x17a436c87bb06e2 0x18720dac8d70d9a) (w 0xccc13482b7043a 0x1344458861c843b 0xae415d802d077e 0x2d02016c21d196e)) (q (w 0x1fa43a6802d019e 0x1fcc10e87690ec6 0x208c0da876d0f62 0x18dc1b883810f76) (w 0x2c1436c8c790c72 0x23842f486cd11b6 0x235416288d702fe 0x5fc4ee88e0805b))) (q (q (w 0x6d646a82c511ae 0x233a10ec3270781 0xb1447186f7036a 0xf1a0dac5a111aa) (w 0x8fe134861d043e 0x238c2e486f90d8d 0x1be42a14269864a 0x238c134861b092a)) (q (w 0xc7c6b4885884d3 0x23544ff86f9060a 0x9a41e384590ce2 0xb1446b88e30c26) (w 0x1eec3cb872511aa 0x20ac3fb81b5119a 0x17a4366802d105a 0x1bdc467817f11c2))))) (q (q (q (q (w 0x168416288d711c6 0x16141b2402d91aa 0x5fc4708671005a 0x238c46b86f7119e) (w 0xb646a85a1058a 0xc1446687bb0d55 0x1ddc5078cdd11ae 0x168c16088e30d32)) (q (w 0x237c36688d10cc6 0x2684344417f805a 0x148426388cd03d6 0x280c64f8a430f9a) (w 0x26742c288290962 0x235c366889319f6 0x6d647088d509da 0x139429d8bb102b5))) (q (q (w 0x6d43dd867f18a6 0x235444984ed11ae 0x1f020adc8e10d9a 0x56c47186fd049a) (w 0xb446f855b02fe 0x56c13f88ce82b7 0x96a016c02d11be 0x246c33386eb0cee)) (q (w 0x143418c415b9126 0x57429f8bd882ff 0x19dc2ad8b37048a 0xf3c62e883682bb) (w 0x6d647188cf10b2 0x1a0c4078797096a 0x238437988df022e 0x19bc0ad815d0dde)))) (q (q (q (w 0x215c2ad802d11ca 0x56e01688e50cee 0x13b40aecc6511c1 0xb4472815b11ae) (w 0x25f4471402d91aa 0x85c54d415b8d32 0xe438288e083d7 0x4dc3e6421791aa)) (q (w 0x164c5018903118e 0x236410b81378832 0x90c092402d805a 0x26e452685e9112e) (w 0x85e40687f7100a 0x12d45ec8653182d 0x11ec29888771406 0xe2a121c02d18ba))) (q (q (w 0x173412189e10d6e 0x237c2f482190ef2 0x13d428688591936 0xb446888db0a16) (w 0x1a0c40289b909a6 0x1a6409b88d911aa 0x31e33f80c68433 0x90e1b8838d119a)) (q (w 0x1cf43a785fb10b1 0x1eac310825f07ba 0x233c1c9853b092a 0x1a0c40687f711a2) (w 0x1ca43c583710c26 0x1eea134c87711b6 0x293413480c7818e 0x9a61b88683100a)))))))) (q (q (q (q (q (q (q (w 0xb0629485310885 0xc44121876904d2 0x236c2f48d050ef2 0x26e452686cd11a2) (w 0x1ad410f8325100a 0x201c4d3879b0d32 0x97c63f42438d06 0x179c62e862d106e)) (q (w 0x233c1c186250962 0x1f2c299426984fe 0x1ca421e8311887e 0x2eec26988db0b9e) (w 0x269c46f827f119e 0x233c134870d100e 0x90c46f85a504fe 0x1ad43cd821f0b92))) (q (q (w 0x269c01686990432 0x1a0c40289b9100e 0x82210cc13711b2 0x1b5439486350f3a) (w 0x8e40924209979e 0xc442e84125975e 0x121c466421f8e52 0x8e640289b90322)) (q (w 0x87c121cc630c35 0x20343fb88cf0472 0x26e42f4820906e2 0x134c3418805149a) (w 0x8241b880c711b6 0x293436684d311b6 0x17a434188051372 0x233c1b88238818f)))) (q (q (q (w 0x18d42e884590daa 0x10bc2b4861b18ba 0x31c21e848108fe 0x1fdc40289b9149a) (w 0x31e2f48683101a 0x17a410d8c6313d5 0x90c341880d0fee 0x17a4341880d0fee)) (q (w 0x13dc03d86d48437 0x11fc6bc845b0de2 0x86c0638217024a 0x26e452688d10bd2) (w 0x1a0c40687f7100a 0x1ec2a388de80f7 0x238c09b88d9005a 0x359c694407b8432))) (q (q (w 0xe0c11f8209042e 0x26e4526880f0f2e 0x17a440687f7100a 0x1b541c788cc818f) (w 0x31c467815b01e2 0x14c42a388df0bd2 0x864471807b0a52 0x236c34188051372)) (q (w 0x2364269802d11a2 0x326c08b402d826e 0x1392016c02d026e 0x238432c807b8ce2) (w 0x1ec47040c7805a 0x138438d407b805a 0x10142d486630376 0x290401989d281e3))))) (q (q (q (q (w 0x101438980f10aaa 0x131c2628a0307ee 0x1ddc2d480c700f6 0x224c01688e10cc6) (w 0x1ee2d48596805b 0x10dc21d84651481 0x196432385550066 0x80a063c405098a)) (q (w 0x6d2078c5df121e 0x104c52080f11962 0x1eac46f84050cb2 0x1614341880f0f2e) (w 0x238444980c70b4a 0x19bc262864700f6 0x16943d58caf005a 0x13144498405018e))) (q (q (w 0x1ec50183f680f7 0x23944db8893098e 0x1ee34a802d805a 0x24f436e40c782ba) (w 0x1c0c4ee88df119a 0x236446a82c50a7a 0x238431788cf0072 0x235c06388e500f6)) (q (w 0x167429d40f1805a 0x143435a88210f2e 0x1a6407888590392 0x18bc46780c711ca) (w 0x246c162807b11c2 0xb646a802d11ae 0x26ca03dc9bd0589 0x261a063caa30096)))) (q (q (q (w 0x279c60d40f18b52 0xb144ee88cd127a 0x18bc467803911b2 0x238433185a90b2e) (w 0x34ca092c8d509da 0x29c441080d30366 0xa6c4798ab105fe 0x23343dd89e7066e)) (q (w 0x283c3818c510ce6 0x31bc2cb812511be 0x198c2d488d9119e 0x13b447080390c5e) (w 0x141446a88d1058a 0x145c5ec4125805a 0x233a0adc02d0a3a 0x32643be8c510136))) (q (q (w 0x49446b862f0ce2 0x2ac4404852082bb 0x235c09b802d0a0a 0x5a443b41b5824a) (w 0x45c03c80e90eaa 0x23940f186f30f9a 0x224c466830f036a 0x49446b8a03026e)) (q (w 0x724471815d11c2 0x2a943438a6882d3 0xbb4323865907ee 0x224c0b48a5f1762) (w 0x238446a88591406 0x238c09288d702ba 0x226c11081a282d3 0x161408b855316e6)))))) (q (q (q (q (q (w 0x201c239846d0d06 0xbb46298aa50a46 0x238446a8859005a 0x304c471813702ba) (w 0x23920ddc12511ae 0x49446b81b506de 0x80e0e488e302ba 0x80c466867f0375)) (q (w 0x5a609288d702d2 0x49446b81370fa5 0x117c08b88b88377 0x6d410188e50de6) (w 0x7240b481bb119a 0x235c09b88d511c6 0x5744708859024a 0x14544e08bd8822f))) (q (q (w 0x49446b802d0a36 0x1a0c5528806805b 0x45c13f86c50a06 0x235442c815d11c2) (w 0xb4471812511ae 0xb44e0815a805b 0x2f92016c12511ae 0x134431e86370b4e)) (q (w 0x14e208bc81f0f6a 0xf9a092c6eb0d76 0x146c51941378a2a 0x25bc04e896082b7) (w 0x5a604e818a82bb 0x420dac97d02b9 0x25f402d809d02d2 0x5a6183802c80b7)))) (q (q (q (w 0xb3c003829b189d 0x48e0b781228377 0x275a0e4c3fb09a1 0x33e46828c790702) (w 0x20144dc85e90ef2 0x1a6440389a71586 0x29344dc83288407 0x58427142178bd2)) (q (w 0x86e58c802c8433 0xd9a011c69b0045 0xdf41f8421f862e 0x241c27689088473) (w 0x90e1e78842847f 0x9a6421809d1089 0x420cdc19b0059 0x1bac36043078d02))) (q (q (w 0x35c08b43118d46 0x128c37e8540822f 0x242218bc54704f6 0xb218cc9ab05da) (w 0x9fc2b841f983f2 0xc7e47e82fd10aa 0xbf618f82fd1915 0xb2607082a90591)) (q (w 0xc7e49b85990ae1 0x2562036c06d0059 0x17a42c48cf9160e 0x58e34c81628653) (w 0xb21b2c51d1a7d 0x7d401643678b56 0x134c481831e83eb 0xe2e01587b2863f))))) (q (q (q (q (w 0x211442684ed1085 0xe4e1768c8a871b 0xbbc3ea84ed10c5 0x15c4225844108a2) (w 0x3a407088fb088e 0xe4c0818143059e 0xbaa177c3bd05da 0x56a175c4b10b4a)) (q (w 0x109c2a0415b8dfa 0x50c1a3870716a6 0x50e1f981830ae2 0x1fac3e784ed058d) (w 0xb20a1c3f30286 0x12c43d541838b66 0xe4e01c8d44858f 0x8a21ccc651147d))) (q (q (w 0x180c09542298b7e 0xefe2c485ec8257 0x2ff2159c2ed0565 0x16ec03a43dd802a) (w 0xf9e61d89be80eb 0x173a1d5c6790755 0x199c20743f38b72 0x51617e814487ef)) (q (w 0x2b2a207c2fd11fd 0xd34162443f8b72 0x71e0b781c6869b 0xdaa1aac5f106a9) (w 0x5c41e5436b866e 0x110e33a84ea8797 0x3402145c58b0515 0x19fc47444478d32)))) (q (q (q (w 0xff60c683fc8897 0x45a007c3e9001d 0xa6c45441178686 0xc36186802c88b3) (w 0x16c4016445b8d26 0xa0e141802c88bf 0xb20c9c1930059 0x16b401644658b2a)) (q (w 0x11ce2cd802c88db 0xb2146c28d0059 0x1f4016427784ee 0x206040802c80fb) (w 0xb203bc0770059 0x6f401642f785ee 0x7160e2802c837b 0xb20e1c1c30059))) (q (q (w 0x6740164197832e 0xc06180802c833b 0xb20f8c1f10059 0x7cc01641f783ee) (w 0x7360e981cc805b 0x68a0e7c1d3039d 0x74c14a41a383a6 0xa4e0e9829283e7)) (q (w 0x6a20e9c1d3061d 0x16942b841a98b12 0xc3e1638432852b 0x1554116c22d0345) (w 0x153a219c6630e26 0x1a42116c555045a 0x11fe3318671061a 0xc3a240c9870866))))))) (q (q (q (q (q (q (w 0xa5422883f50286 0xc3e0408436852b 0x10de0408183086d 0x117e186845f05f1) (w 0xd1c0a183f5086d 0x15c42b689490072 0x50c2198304868f 0xd1c2b6894907f2)) (q (w 0x15b44a4857105f2 0x15c42b689490b46 0x541fa85788287 0x1f5c1fc85710bfa) (w 0x1c7a17cc57108e6 0x19d417c43478a0a 0x65c01642f98fae 0x100c0a142838506))) (q (q (w 0x7da1fac2f700ee 0x2040fa43f98102 0x47c0b3443385ee 0x21ac32b8442886f) (w 0x138a221c9ed0b8a 0x121e33e86e50aee 0x138601c8a571241 0x3ec3a58003031d)) (q (w 0xc9c19987190e2a 0x6cc15c82bb18d6 0xa6c169825d05aa 0x2992001c7250f06) (w 0x10e207dc19d080a 0x2e20c7c0810306 0x25ba029c0bd00a6 0x2d52275c96d085a)))) (q (q (q (w 0x20fc0a144f78a12 0x1b40a14503820e 0x50a28dc1070a2b 0x2a0c0f2852181be) (w 0x138a0f2c2f3198a 0xe3c36a8635076a 0x1a0c40289b9149a 0xccc67e43b58bd2)) (q (w 0x14ce03e81068a53 0x41c081894f0a41 0x14e662381e08a43 0x11fa29fc37b1539) (w 0x1dc28a447f86ce 0x1e1407984588a2b 0x1a6c2e584598f4e 0x15b619b86b50d72))) (q (q (w 0x2b821fec37307f9 0x7a60d6837b03d2 0x20cc60483fd0b21 0x1dcc4d2875b05a6) (w 0xb4e0d6829b0eda 0xcd406b850d0c85 0x31444f4809a87fb 0x15de33685a9169e)) (q (w 0x179c31d8bbf1759 0x26945268959173a 0x97c0164579835a 0x10740e2857c8b23) (w 0x165604081068afb 0x5a408345978602 0x5a60b485948b33 0x41a2cdc9a30345))))) (q (q (q (q (w 0x1694516459d85ee 0x74c07445a18802 0x35922d1c101020e 0x33c0cc45a781de) (w 0xd9c22d45ab8202 0x16b61b38afc88b7 0x16c60d281890059 0x73a1fac1c307e9)) (q (w 0xab420182e104a6 0x7e469c81f484a7 0xb8c27c81f68807 0x17a434642dd85ba) (w 0x16ce156886a89f3 0x34121e0c32f0781 0x55449f407580ea 0x70c23288ec8b8b))) (q (q (w 0xcac3f281748b9f 0xb740fa45d1867a 0xe042fa8b7a85bb 0x16240d686448bdb) (w 0x84c0c981f88c07 0x1f0a0c9c1bd00aa 0x29344078783035a 0x22840a141bd900a)) (q (w 0x131e26388b506d2 0x5c00e80210285 0x761598144802f 0x131a010c05b1239) (w 0x4dc24886610912 0x5409288e70ebe 0x5163618c90824b 0x327c159ca030285)))) (q (q (q (w 0x24c2248c1e30913 0x2af412544c78b1e 0xb32125c5fd0c62 0x119e44c860508ce) (w 0xabe15a82af0599 0xf5a0c9c19303e1 0x25e448a888d071e 0xd9400b41f1932e)) (q (w 0xb3215acb3b167a 0x50a1b2c6ed050e 0xab428a460580ee 0x186e0708732855b) (w 0xa9418083530a35 0xa3403e81f8854b 0x19ac30d82a486a7 0x7e2152c2f70cf2))) (q (q (w 0xa9c13b81930c0a 0xb240c180e70586 0x64e0cd83010cd6 0x2ba41bd81b30375) (w 0xa9e06d88688377 0x26aa161c6eb18d1 0x21fc49a451b8602 0x78c28a859d120e)) (q (w 0x78c28a859c8c0b 0x18be18b83de8c37 0x24fa12dc13704b5 0x1bd4233463182e6) (w 0x92440182cc88cf 0x544e084e9130a 0x496375812489d3 0x11b422080e501f5)))))) (q (q (q (q (q (w 0x13a441240fb9406 0x494167868105fe 0x13a634089848883 0xb1c29d4651859e) (w 0x319c62982cc8ca7 0x33c32842cd8cee 0x1c9430d89150882 0x11060928683101e)) (q (w 0x217207dc08101f5 0x3ee07d865187fa 0x21b2330c1e31155 0x172433081cb04ea) (w 0x293435a8c230c6a 0x20143c18725134e 0x34c267880f100e 0xa6c49a868307fa))) (q (q (w 0x110419b861b01f6 0x3ee09281e307d2 0x101421d8c53058d 0x3ec2c28a03052a) (w 0x19dc00a808103c6 0x72421a40fb8922 0x144c09084130972 0x19dc16685050a6e)) (q (w 0x72625a836f13ee 0x72413ac0cf1309 0x201c552885f0b3a 0x1b24092892b0d06) (w 0x1a0407d80810922 0x72619b895e81f7 0xa561e083f306d5 0x161c09281c90c09)))) (q (q (q (w 0x3ec48e895512b6 0x2042ce40fb8922 0xb362d781008393 0x1ffa1b5c23f0536) (w 0x72411f8d690586 0xb0e341880f0e4a 0xf7c19b81c906d5 0x203c39280810586)) (q (w 0xc8c4b442c38d06 0x213c27682c30b0e 0x3ee07d85dd01f6 0x1bac35d82c70a81) (w 0xae40fe81fe8587 0x9d40cc41fd8782 0x7244af890703ff 0x1a0c40787250586))) (q (q (w 0xdae07d891d0d02 0xdac2c3832312b5 0x146a07dc0fb12aa 0x74271436b89da) (w 0xfce28686b8803b 0x7600a86770039 0x1a0417881fb07e5 0x110635188f887e7)) (q (w 0x274559858712d1 0x9de13b81f88a6f 0x66c0fa8b290805 0x3ec180808108da) (w 0x100a07dc0fb054a 0x62a02ec1f500ba 0x5a407d42a589da 0xbdc1fa82dc81f7))))) (q (q (q (q (w 0x11942a487510386 0xc3c202831e87eb 0x71420c84650102 0x674108430f93f2) (w 0x8841cd88948423 0x20417b843303ee 0x20e21cdc1c308ca 0x16aa219c6bb073a)) (q (w 0xe6c11f859d8102 0x152462d843307be 0x5407d846517de 0x26642cf87fe8b57) (w 0x24ec17c459f802a 0x345a302c30904b2 0xe3431b84d10966 0x219c1e785b70a1a))) (q (q (w 0x1a042cf88830c0a 0x20427689690d9a 0xf7c19b839b047e 0x2fbc2a48c5b0866) (w 0x3ec20e801508ca 0x1e44219c08110fe 0x16ac3ba8a2f0f6a 0x11942a486750afe)) (q (w 0x12cc578459f81f6 0x220c219843902d6 0x1e445518ae906e2 0x1dd451789a50f6a) (w 0x167c0d285ab0eda 0x204276854918b6 0x11945f7839b047e 0x2fbc3f7801501f6)))) (q (q (q (w 0x1b6a219c0fb0d02 0x17f433a84b10496 0x3ec21984730de6 0x2fbc1524433802a) (w 0x96a219c0fb0866 0x348c12d459f8dd6 0x96e33a86eb0cd2 0xdaa2d5cbef01f5)) (q (w 0xe6a1b5c5ab0866 0x5a1cdc0fb002a 0x348c09b86bb0d9e 0x10ce07d84650dd6) (w 0x12cc0f783090a75 0x48c0b888651086 0x254c1cd8907088a 0x16ac04080fb08ca))) (q (q (w 0x48e1b5843312be 0x2a7a0f7c59d12bd 0x317442182711af6 0x256c25a83091072) (w 0x2a7a2cec88112be 0x20e430c843706e2 0x3042008c2305f2 0x192421c843b0a0a)) (q (w 0xf3c42184b318ba 0x152462d859d05e2 0x1e4440388210d06 0x22040f78a2f0e4a) (w 0x256c36686810246 0x3ec232839b120e 0x10cc4af85ab0102 0xdac04089cd06d6))))))))) (q (q (q (q (q (q (q (q (w 0xffa091c5970646 0x80610083b11a92 0x28945d687bd0731 0x10242bc42018402) (w 0x19dc27284e30caa 0xdae0b7894085f3 0x1b944438257039d 0xcd415342578672)) (q (w 0xdc44d68cf312f2 0x197458982571242 0x19dc2718a5f0caa 0x25e466c81988673) (w 0x74c6b4886901b6 0xce4233890b1242 0xfa06dc9750d02 0xdc430e8cf30b92))) (q (q (w 0x9b451e8b890bce 0x162c48f89690dd6 0xfe33c8123109e 0x24520e7c255039d) (w 0x5844124339824a 0x24aa1ccccf30ba6 0x95c1b88399024a 0x138c32a865d098a)) (q (w 0x48c00a833914be 0x1f6c0a143398cee 0x1a040e986511916 0xe6e32e82568733) (w 0xe6452f84e30caa 0x163433b89ad06e2 0x1314520439983c6 0xec625a8a5f09c6)))) (q (q (q (w 0x2a941cc890110be 0x201c09180150672 0x1634341880f0f2e 0x36a19cc4670246) (w 0x20143cb872505f2 0x163419c8683101e 0xec448840db8246 0x2014552886d05f2)) (q (w 0x494341898f100e 0x5406d89750b16 0x11ec5aa40db8246 0x317428283091846) (w 0xdfc1ba88bd071a 0xce64d683370d02 0x59c06781150481 0x259419c888303fa))) (q (q (w 0x293440389a70e4a 0xdc44e58337100a 0x1a0c4078797135a 0x1ffc01189690b16) (w 0xfc1ef8aa5066e 0x247c1f486cd047e 0x203c3cb84ed054a 0x20343fb8807134e)) (q (w 0x36c427858b0d06 0x74c643403f8246 0x1d7401f82cf07b6 0x162c1368683101e) (w 0xa944278969123e 0x48c34084ed01b6 0x36e1d08442807f 0x81a0fec3bb1069))))) (q (q (q (q (w 0xdec0d389b30b4e 0xa6c3c180f515d2 0xdbe37a836e8673 0xfa1bac4870ae5) (w 0x11c4ed439997de 0x15242c9839c808f 0x199c2ef83108763 0x348c09b86bb1072)) (q (w 0xc2462e838c8623 0xff440887ff02e2 0x1634340859318b6 0x247c1ef833704da) (w 0x13b415283110a92 0xffe01f83990246 0x31421c80c10285 0x2ac53684b300fe))) (q (q (w 0x164c13c8c5b1402 0x220c1d9816702d6 0xe64276854907fe 0x11c0fe40c1807e) (w 0xdcc1bc89c30ec6 0x1e0c3ae8725040e 0x34c06c880f1396 0x30411f89350382)) (q (w 0xfc18883df066e 0x9b44b289330b1a 0xe6427682a5123e 0x13b44b4403f8246) (w 0xfe1cc803f008f 0x138c51080790b45 0xbf409180150d02 0x30601f801d03c6)))) (q (q (q (w 0xb2c4d888911165 0x107c019802f0612 0x40432a86470cba 0x15c44db824909c6) (w 0x7f60f180e71766 0x6be335835d035d 0x110210cc2490431 0x195412b42498dd6)) (q (w 0x95e33b89b709c6 0x304276803f0631 0xa8c25f87fc8623 0x78401381dc8547) (w 0x316c2fd8838804f 0x12d444185490b26 0x1e5c679837106f6 0x247c2c68683101e))) (q (q (w 0xc6609184ed054a 0xafc2008a850f0d 0x5f406585510a9e 0x316c184814d0292) (w 0x19ac4d585490b26 0x32e33a80e70492 0x9b40a6cc4707b5 0x1634341880f0eba)) (q (w 0xc640a6884e8493 0x1634341880f0eba 0x13b4152891f04da 0x258a0a6c0e70246) (w 0x53419282490196 0x13b4152891f01ce 0xfc06083110246 0xf60d6803c8197)))))) (q (q (q (q (q (w 0x164c32487d514d9 0xe34259803d12c6 0x8c2e585cd0662 0xfcc286817f079e) (w 0xf7c065886703f6 0x24cc01f86810586 0x30427682a5123e 0x201c4d3880f0f2e)) (q (w 0xc443418805149a 0x50201fc1230b1a 0xfc02340cb8906 0xe6c271403f8182) (w 0x802023c67714be 0x195c17983a101b6 0x278c2cf40c190d6 0x95a06dc6770ebe))) (q (q (w 0x257c4d6837106ea 0x1954323865d01b6 0x740608a5f123a 0x70200ec95b002a) (w 0x256c00e87931486 0x76091803f120e 0x1c9414d8035067d 0x284201ac683101e)) (q (w 0x3bc007818d0ede 0x1d741eb88c1035a 0x1e0c14d80f50e4a 0xdbc0e987f0801f) (w 0x5434082f912aa 0x16343418805059e 0x74091803f12b6 0x25540de86828183)))) (q (q (q (w 0x112412d85e706e2 0x163400a895f0ebe 0x48c00e803f12b6 0x90c43240db8182) (w 0xf740fe80e900e6 0x256c00a82f912aa 0x3042c682fd123a 0x7044078797100a)) (q (w 0xfc4ad801d01b6 0x2a0c281401d8246 0xfc161895e80e7 0x285402c81ce8183) (w 0x50a06dc16b195a 0x152449d85931402 0x164c385857e829b 0x255433a88810a92))) (q (q (w 0x14d20dec1a5035a 0x1a7430e41cf885e 0x159420585670c66 0x2426181b909be) (w 0xae40278b2c8373 0x2102027c0dd0e22 0x13a0fdc001004a 0x137a027c7530372)) (q (w 0x2402480dd1516 0x7ec02781e100ce 0x2e2c45e815302b2 0x201c2c6833706d6) (w 0x203c392875d0f2e 0x20343fb88050f72 0x1cac46e837f0382 0x255c17289f30e6a))))) (q (q (q (q (w 0x261b88907125e 0x1e40f98475016d 0x50c111836d074a 0xf941f08c8b058e) (w 0xd5c1b2828705e6 0x1bd417e86ed0b66 0x540a78009123a 0x304357895b0246)) (q (w 0x241c33c801d12a6 0xd1a004c371007e 0x2ac5368c5d019e 0x164c500827918b6) (w 0x12646283370a92 0x12448e86f50b8d 0xbba024c0db02d6 0x1a5c576404f9396))) (q (q (w 0x247437a82fd0756 0x173430e85e7009e 0x201c4d38015042a 0x2202027c80d0fee) (w 0x201c1b880090092 0x3040e08907009e 0x48c01f895b0b1a 0x13e4d682ee8013)) (q (w 0x7cc57380490159 0xe94111836d08ea 0x140c4f883e507c2 0xd9414382f3058e) (w 0x1bb41d085b306ae 0x5448e86f505fa 0x2402740498d5e 0x201c483804904da)))) (q (q (q (w 0x3040e0880f0f2e 0x2601f812312b6 0x1261de82cf03fd 0xdc451484b50379) (w 0x1042033c37b077a 0x1442055c47d0196 0x14142e58c5d0486 0x18dc26086b50d66)) (q (w 0x19c0e780ab09be 0x1b340d681ab05a2 0x9cc3e2837b12b6 0x255c59887af0f3e) (w 0x255c139874b004e 0x188c62a86b8804f 0x12401385cd0676 0x1d743cb858d0d02))) (q (q (w 0x201c4d3880f0e4a 0x20343fb88050f72 0x48c4ad80c10382 0x2401f801d12a6) (w 0x1b8424a8b98804f 0x9c48e86f50a82 0x20343fb858d06e2 0xfc091895b0382)) (q (w 0x14b403a8526804f 0x1d9c3d080ab09be 0x69c0d681ab10f2 0x234c57086390c7a) (w 0x1ee4407878301ee 0xcac40687f7100a 0xb2c323871c8093 0x9040c482a9022a))))))) (q (q (q (q (q (q (w 0x270c2e880650016 0x256c4978957034e 0x28a4073832b064a 0x12429c8881077a) (w 0xf341e38a2901ce 0x255c1de8cff135a 0x1d743cb858d125e 0x70440787831306)) (q (w 0xd84157400b92b6 0x26d44aa8881074e 0x247437a82fd07ae 0x1e0c36680270016) (w 0x256c06081c1101e 0xfc00e89530246 0x12cc0c040098012 0x9b45b7891d0017))) (q (q (w 0x48c01f895b0012 0x7617e89008013 0x2862013c2210345 0xc8c004403f8536) (w 0x1261978baa8013 0x5a032c3371511 0xcdc1034067898e 0x1bcc48c806680eb)) (q (w 0x23c0d140678bfa 0x21b419a8a48811f 0xfc00740ab9112 0x37c07287d6801f) (w 0x16ec30885bc815b 0x45428a40c18b7e 0x4c436c40cb82ce 0x8f426d40e58da6)))) (q (q (q (w 0x4c618685948247 0x2e6c2ea8091011d 0x241a047c4a90802 0x256c301809193ba) (w 0x5660d68aaa82a7 0x271a0c0c7030489 0x118c22741b986fa 0xe400c8252837b)) (q (w 0x298c1e441cf8ce2 0x1294257801683c3 0x138c475816083fb 0x217210ac0150403) (w 0x5a110c86d0c06 0x6040a9423d9a7e 0x22944b0803912aa 0x90e22f895a82a7))) (q (q (w 0x2774483893d12c1 0x27ec00682430556 0x54e4528153061a 0x27ba0c0c5050301) (w 0x1ca121cd6906fa 0x2b6c17d8371039e 0x2094286886d0442 0x6042828c49001a)) (q (w 0x1fec1c9800c839f 0x72c136850d066a 0x6040e7897510d2 0x312400641818072) (w 0x22940c088730a1a 0x8540a9847f0a0a 0x23dc6a141538a0a 0x8120c0c26d0b12))))) (q (q (q (q (w 0x73e2628c530c96 0x292122c53b058e 0x1e3c48989a507ae 0xe0c26288c914be) (w 0x12dc4ca8863109a 0x14ec37984a3095a 0x184c122888b0a7a 0x338a124c5471326)) (q (w 0x2b040f0804b0a62 0xa6c2ba8a67052e 0x13140b88a5f1226 0x218c42686990706) (w 0x128c25684b7132a 0xcdc29e853b0de6 0x251c4ae85471326 0x54c28282451116))) (q (q (w 0x94e17b85208097 0x180c4bb8c2907b9 0x131452f81d31226 0x95e4c683bd1a1a) (w 0x60412dcbef12ed 0x1e3c3ca89b90fee 0x1abc12b884d1192 0xef436683830e12)) (q (w 0x9144458129128e 0x14f429d804b131a 0x8620c0c50502a6 0x6044ca8219802a) (w 0x2a0c129418182a6 0x14c40de425385ee 0x17a46a1861f09ea 0x1e544dc87f704b6)))) (q (q (q (w 0x5c413883cd0f1e 0x1c243578c5d109a 0x26041de86cd0706 0x9144458129128e) (w 0x125429e804b131a 0x12e0a985050a76 0x21340b8887f0a7d 0x14544c9833718ba)) (q (w 0x12c4ca81e31542 0x222c0c082531226 0x12e0a98505048a 0x25720c0c8751325) (w 0x314c32941bd81ae 0xcd42ba89130cfe 0x21bc28281bd0e82 0x6020dec1530096))) (q (q (w 0x21bc0de89951542 0x12e28281530096 0x12c494805b0301 0x6062f885e282a7) (w 0x15542e485451635 0x10ec20480330aa6 0x1c9a019c40517ea 0x17942a287f30812)) (q (w 0x125416386e90c42 0x198c2d484050066 0x6f64e285948067 0x94e02589c50205) (w 0x21bc579806d020d 0x2714129895d0a1a 0x12c494897d1326 0x95e38382b484a7)))))) (q (q (q (q (q (w 0x4bc1c782451115 0x1fe437a89950bd2 0x94c28289770b12 0x95c4c681e51226) (w 0x12c494815310de 0x1624313415397de 0x272429e42538bd2 0x217c52b850508e2)) (q (w 0x12c0a9820114ae 0xd043b1404b802a 0x314c00b4153865e 0x21e2f780868403) (w 0x9ce4e081cf10c5 0x84a100c9c10401 0x544594213802a 0xa1e00a88f084f3))) (q (q (w 0x1142142c0150509 0x545204297802a 0xad600a87f0855f 0x277a15fc01519a5) (w 0x5405042c3802a 0xb4600a8a068143 0x582172c01506d1 0x541d14161802a)) (q (w 0xbe600a88e685df 0x64a188c0151441 0x541254193802a 0x2e418180fe802b) (w 0xafc117823100a6 0x12dc14283e5073e 0x118404440538e0e 0x4e409d83130052)))) (q (q (q (w 0x9943c887230792 0x45c552881f04e2 0x26044c68789114e 0x1b2a014c993066a) (w 0xefc4bb40898832 0x8c2e5803c8173 0xd1402486b50d72 0x2a9439287dd1042)) (q (w 0xd0c4a389131002 0x1954023403d8b12 0xd82023c3b3136e 0xbcc2fc40ff8e12) (w 0x1c9411989128273 0x26540b188210272 0x24a44be899306de 0xa0426c423192ba))) (q (q (w 0x15d44c989c102e6 0x257406b898d127a 0x1d8a125c231066a 0x1241a284f10f52) (w 0x92c4ca81251326 0x260402584d31812 0x1db44d2829b131a 0x25746b487251042)) (q (w 0x12612d886f0462 0x1b3407f82810a75 0x5bc44540ff877a 0x264c30d80470eae) (w 0x12c07f8995024a 0xcd44ae80d7131a 0x80425389c10462 0x1244898bef0cfe))))) (q (q (q (q (w 0x20c4e1404790de 0x3541064049810a 0x664042c29b01a2 0x20840d987830e4a) (w 0x10945588a7102de 0x3fe14d833506fa 0x19644a5819d0aa9 0x4845d881430c8e)) (q (w 0x48617b867f0842 0x166a0cec2810a8d 0x16942d08b9b00f2 0x8c613f8046841b) (w 0x6764e0819d008d 0x244c33f89a10401 0x24a40ce899301fe 0x12c26989950462))) (q (q (w 0x21bc0238981128e 0x12e023849112ee 0x240c40c865f1291 0x11e02384b10096) (w 0x41c08180df0a29 0x11c0cec9c50097 0x127c209818e8463 0x96e57989848497)) (q (w 0x9ca140c7090a81 0x94c4c64273896a 0x79412b89951226 0x25dc494823106de) (w 0x79602382731116 0xef44c28a0315e5 0x8c60f280470392 0x1e3c464808d1099)))) (q (q (q (w 0x244c33f89c70402 0x265438486030706 0x11c139888b0ff2 0x26342c481e5077a) (w 0x11c10c823112ee 0x9244e08ad0811b 0x11c0f28231011a 0xd9c55b404797de)) (q (w 0x79623d869c811b 0x2d7a046c6ef0119 0x1d61be833700ea 0x58e0b187710465) (w 0x1f4203ec07d0785 0x1014019883d0966 0x20f2019c5a90b12 0x1840ee843b0956))) (q (q (w 0x6243f184cd0eba 0x177c2a285530ad6 0x10042f48589073a 0x139432c848083bb) (w 0x5c20081dd0066 0x24040d689c111d6 0x17a433889dd0b52 0x13844518a57125a)) (q (w 0x32019c81308fe 0x85404d41dd8efa 0x19c462881dd0d5e 0xce02380331932) (w 0x26e48580a512f1 0xce02387770065 0x11e01989391325 0x1a6455886650d65)))))))) (q (q (q (q (q (q (w 0x15fc20e89a883bb 0x152462d8af10af6 0x13a10ac6750b26 0xb72027c69914c6) (w 0x11cc0e182e3055a 0xb1210cc2f70cfa 0x25ac4ca895d02c6 0x21bc48982318066)) (q (w 0x2134236807c8493 0x45c01483fb02e6 0x264c4ae80d70a1a 0x6f443782490216) (w 0x1f606581008053 0x16454f81970b21 0x59c0b2837105a2 0x1e4410589951a32))) (q (q (w 0x33c5798199145e 0x26341de846d130a 0xa4040895d058a 0xcc4b58913037a) (w 0x308c0f286b480b3 0x99462e85050612 0x269c3c7884d153e 0x11143bd89a502e2)) (q (w 0x1644458d1106f6 0xa44ae82c5066e 0xcc4b58947131a 0x45a014c913037a) (w 0x2b4429d40598a1a 0x21bc57984170197 0x264c4ae8059130a 0x6f41de8c3b0dfa)))) (q (q (q (w 0x12c421d83fb031e 0xa601481830102 0xa208bc3231329 0x1ec4ae40298392) (w 0x4f4053816480f7 0x37c03940a795e6 0x4f61798cc5073e 0x14e179828f00a5)) (q (w 0x2dea0cbc16f0d1d 0x25720dec3c71412 0x8c443741e582c6 0x126c49c87088463) (w 0x14ec1638ad304fa 0x2ffa129c0330a7a 0x207c4138723010e 0x35c2868aa50722))) (q (q (w 0x264c4ae83431376 0x14bc4c0894700b6 0x21e019896b132a 0x222c043807b1251) (w 0x2654118891304a6 0x21344c6803312d6 0x2954039407b90de 0xbcc1cf8cc51996)) (q (w 0x40c66a80728463 0x21c44582f3073e 0x20843cb86151252 0x1a640f286b51226) (w 0x141449c89930686 0xa4019886f00f6 0x1ce4c6884d132a 0x2bcc64583d50bf5))))) (q (q (q (q (w 0x4241ec814880f7 0xb1c13e811900f6 0x1ee29e853b04b2 0x2a6c06980d90209) (w 0x20543c1872505fe 0x21e34c86b51042 0x40c12083d515bd 0x1ec1848c13014e)) (q (w 0x74c645825a80f7 0x222c014807b0213 0x26544898047120a 0x14f203dc03312d6) (w 0x2743848c130612 0x331208cc95d027a 0x24a41798c8b15e6 0x222c49c89930d0a))) (q (q (w 0x25ac039807b0232 0x21344ca80290066 0x1414543861480e7 0x12c413f853b1252) (w 0x24e44c983430d32 0x21344ca80290066 0x264a09ec86f00e6 0x9fc49c89290d0a)) (q (w 0xcc49c41e592d6 0x7960f2888a84a7 0xf1c13e837115bd 0x29c41087970202) (w 0x2b4413583371562 0x9fc29d89290a0a 0x176c4c984b10052 0x1cc09e884d132a)))) (q (q (q (w 0xa4426807303ca 0x25da039c033132a 0x10ec20485930352 0x1ed426883fb086a) (w 0x12ec06b850d103e 0x94c4c9834312ba 0xa44c0894710de 0x12cc019896b132a)) (q (w 0x29e4c6807300fe 0xcc4b5811900f5 0xe0c027407b814e 0x244c08382f31252) (w 0x1ec445852f120a 0x2654014898d008e 0x1cc03f803312d6 0xfec2d28a3a809f))) (q (q (w 0x14c494895d00b2 0x21bc02789391326 0x14e03982490066 0x1fc25980a10195) (w 0x1ee029804f00e6 0x222c49c89051325 0xcc4b5899500f6 0x33c2f08af28143)) (q (w 0xf1c53982610202 0x209c3cb8725134e 0xcdc5bf8383105a 0x28448982c31252) (w 0x1a64029807b1116 0x1fc02789391326 0x26044a3899500e6 0x13e014803312d6)))))) (q (q (q (q (q (w 0x5cc029c8a712b9 0x227408589291326 0xa44c6826f009e 0xb5c024813a80e7) (w 0xe144d280c30e46 0x8cc1a6876d0eea 0x257425d80d70a1a 0x24a402d89930686)) (q (w 0x244c14d80f7021a 0xcc4b58981128e 0x14a024c16d0052 0x222c49c899302da) (w 0xa44c6826f00e6 0x88c0f9407b8066 0xbcc1f283e106da 0x1ec49483a10dea))) (q (q (w 0x1cc44580491272 0xa4019884d04de 0x126437898d009e 0x164c4bb80db0079) (w 0xfec4d6843b06e2 0x257455280590f22 0x227462e89290a0a 0x12cc437898d0052)) (q (w 0x124085899300fe 0x5bc029403d809e 0x222c005892904da 0x1240858993007a) (w 0x2634027802910de 0xf608480288017 0xecc0b5821501b5 0x13c014889d007a)))) (q (q (q (w 0x11a44f2403d8016 0x2e442040498dea 0x1f1c022814d0c76 0x251c0678af30572) (w 0x1e3c526898d1302 0xcdc45e8791145e 0x21340b884451226 0xa4494804712d6)) (q (w 0x2c024803d1116 0x9f40808033009e 0xb1c24e86a90862 0x2c25a804f0a76) (w 0x22c03180b080a7 0x273c39687110132 0x3642e587610f4e 0x1e245dd847b01a6))) (q (q (w 0x14141848757116e 0x1cc40b8826f0252 0x1e444d380230f2a 0x222c0298337117a) (w 0x26044a3884d007a 0x13c024892912ba 0xa40058047131a 0x2bcc04f82248053)) (q (w 0x1fc25983090202 0xc8c005802918ba 0xcc008400b809e 0xf652b89228053) (w 0x340a023ca571259 0x2472024c6f104c6 0x14e005804f94ae 0x34183809d0041))))) (q (q (q (w 0x2a039c00b0066 0x14ac5aa407b94ae 0x1ab40c886b30117 0x1c944dc882119f2) (w 0xa6c5c982b90eda 0x249a04cc6990bd2 0x19b4046409f94ae 0x28637c845a811b)) (q (w 0x1d410581330849 0x286050800a814f 0x2acc301857702b9 0xe401980a11496) (w 0x2aa4039800b001a 0x256c005800d0df2 0xcc0068307013a 0xcc0f340738016))) (w 0xa18016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4828255632321009331477151394882273417061793822),(2,3456759799952514301659015063176339587286056964),(3,1491011),(4,2089081),(5,16643981365),(6,16913473660),(7,589420237320466813160330646854679151321119),(8,14362280022),(10,77380661425349872244809936),(11,14631420108),(13,132506654711860),(14,100059853537332),(15,4686036011203685048382),(16,16979230784),(17,1711436583985127484),(18,10920940892388331790341),(19,797227852612673577),(20,8053768245),(22,8560081975006121230376),(25,14429388853),(26,20106723629176317131498320186482860038),(28,2040039),(29,108313439338637),(30,16710983744),(31,11363757329598632009769),(32,139102583783488),(35,139654687866944),(36,4103510000577356599252152105569601021949607977),(37,12349317160),(39,16710795328),(40,130868802688602808906743815),(41,65976335335477),(44,4612068861783472250909),(45,2072769),(46,574473698805677192465142054952),(50,37783433282878050243330084),(51,140203907670222),(53,36573843258872979710517265),(54,9195020328),(56,15385134050509878386741),(57,1080949680798367797),(58,38388006873149807222235177),(59,9195003944),(61,12952993845),(62,855771350912106536),(64,1122344),(66,51509329287318229683933761471288352774),(67,1416267480067650642406438080778451835890868265),(68,127558852731013),(69,21104030014093391553518117065037660206),(70,17114800168),(71,8892321548156503760937),(72,16710795318),(76,21104030014091577869532688706720669716),(77,5111736727549102991680748317483049),(78,16979255381),(79,136905304703040),(80,65976469553205),(82,314474553042879622396837797929),(83,2576175538829648895531142210723869),(85,4868169541081386663410921189597237),(86,1144000627015204990),(89,9076843046387410665607),(90,16912449588),(91,62871743390167550533894278),(96,1720444883825246273),(99,1396149973036736519),(100,589386673542740154712599896617036934168580),(112,10000425012),(113,968361341596360756),(114,7748643078046591376031982907826196),(115,10537312308),(116,10000310324),(117,11363757329598631878676),(118,702643465285042229),(120,16711868468),(121,14647106643980540108804),(122,11437229051169969790983),(125,140203168571432),(127,172884213733461340193545264226155274608669),(130,37728467801991923714147593660138508100020136460292),(135,1032478867289171909012273487901),(136,2832529517943985306995213925517512490407485446),(139,136355616112760),(144,1044953324942975016),(145,33854018585804027250221100),(146,140204713050327),(149,995408780702490758),(150,111225861386506744732450857),(151,314470019275912664308439752745),(152,2039848),(154,36573843384974869593858077),(155,16980353230),(156,131955825320119),(160,111225344864159681416273961),(161,9798992004),(162,9445872508951737106596),(163,9298240003512342618217),(165,36573843258874079222161425),(166,127005875216530),(169,14610384314609596538926),(172,93696436957034982704324649),(173,139104395829436),(174,139654957023358),(175,172884213875458018691234191358222999273476),(176,119861197463709),(177,4686035991408583024669),(180,1581096),(187,26643054691),(188,27381252195),(189,26374619235),(190,138554573168781),(191,14020088513048594620445),(192,21104030014093996422269803700605632556),(193,16175145000),(194,968361341395009670),(195,1416267481396878667906750636703334907116765213),(197,117660697174102),(199,132505111412776),(200,1720444884026351671),(201,132501687664680),(202,93998668456996079970009126),(203,38388006850631809420746781),(204,11363757335096324431892),(205,11073388584),(206,86319716368424),(207,11611185204),(208,11074052148),(209,774709854475821097),(212,1416267480067650669642629548929010109623017492),(215,801735851965055028),(218,139654956851326),(219,262474118076930293647676858374),(220,1022603456898510352046453432375),(221,435612943490875091943260224702320272990226),(222,38388006954214600984723504),(223,15237573608719084118071),(224,206716307120169),(225,127005875298344),(226,127004801294376),(227,38387859353240412939870237),(228,1499176),(229,8486204891529061244949),(230,819750800901324841),(231,120410952949917),(232,1035932929870848134),(233,9150449853405432553513),(235,9334971330189553860660),(236,93089501958333012635713545),(237,1153060609002537147),(238,63140905975320217401431811583942033436),(240,38387896201692564689485856),(241,17114521747),(244,279805581928377254618731978783),(245,11363464595622852960301),(246,1112492474402897972),(247,93096585647677702584836136),(248,6288175926842787762340842975961129),(250,8560118003803140194344),(251,8560118009300832550952),(252,8560118009300698333224),(253,3434717672510530833112377367758066559683469317),(254,14631444625),(255,762646024684979804507180818485),(256,16510542028),(257,62642445476902990159663105633950384193),(258,1126020317460029597),(259,130868618329269356340879401),(260,4259929638372505564529667108835480893705797676),(261,38388006967725399397015572),(262,9372031483412243456041),(263,64984448822273224489754665),(264,134155921825832),(265,12483674284),(266,140203235868815),(267,124826276857169123924754470),(268,132506654793768),(269,130857387352104),(270,1387144423317872660),(271,9298023809294114586677),(272,4868228962203493682039162933682204),(274,8154397711225463095432),(275,1139538264241578036),(276,1711473419906539573),(278,73753035303663857673084969),(280,927847638392627344),(282,108202919607636519910367311),(283,2311098319362081328184796555477713460535403047150168645662),(284,933445177628094913627862523957),(285,8620910540316525224013882622099503),(286,1153054010523730126),(287,117659958976566),(288,131951932637330),(289,314467902954580923272155963421),(290,120960708763805),(291,7748456757111532191891),(293,132505581248552),(294,17181941979),(295,792358399828260159625506553904),(302,767548819398283230912360726549),(308,139102583390224),(314,1116998272918396949),(315,72846340749790158718566440),(316,103915527053364),(317,1139532216122589270),(318,136349240860792),(319,1974465),(320,9372081032906099261632),(321,8892375573760450822184),(323,139100905914420),(324,1711436586065436741),(325,38387859380282902230523945),(326,132503030603816),(328,9335151509363181977757),(329,8855301943827497320489),(330,69292256571965527138093659431958315028),(331,120406322233476),(337,15237560097920403300371),(338,117660697174101),(339,139103656787996),(340,12013690932),(341,8053899348),(343,119861197504711),(344,619044377583625476289812717621),(345,14429601924),(346,15503909048),(352,123315119551120690450546719),(354,8322211925),(355,1786065),(356,1098979475155214388),(357,9002857882567748780084),(358,1387183456047767602),(360,140200551743647),(361,6267544374017579297857590547357737),(367,37783396443433098956496925),(370,14161166473),(372,544994385696464934),(373,16980517102),(374,12416639028),(375,5192925804921125558675784078925983),(376,136353804419100),(378,114859316629765052390809620),(379,12416639016),(380,139103053734087),(382,1581108),(384,12415565864),(386,16711622708),(387,16711860310),(388,131956228079773),(389,314473948506191866878059012134),(390,16711622696),(391,15503908904),(392,118210855846020),(394,130870721258093759498174490),(395,139104395903062),(398,15973802199),(399,1040449720550473860),(400,11363487112521276694548),(404,314474553079777630087809523753),(412,8782545821619176142285521360773124),(415,6247244621162348395399592877989894),(420,139104396042404),(421,17114800369),(423,139100906020916),(424,14765629585),(425,8892375579807630630952),(426,314474553079813667132507963450),(428,117655865049152),(429,1139540463667921060),(431,1139508573870653492),(432,2097357),(433,38387859393794253418905662),(435,16712015912),(453,3099219652964123844614),(454,136353804320784),(458,139098758193236),(459,136349374939152),(468,113812205461649),(470,16175128791),(471,12349317267),(472,16980435149),(474,532352604752107312460042002463),(475,6788946811858658451509),(476,500937686014194698329746387982416809009185),(477,14647097636781151133702),(480,1387177408666705940),(482,38387564029689350561570836),(485,96718751551107552250159121),(487,11806479219254303629329),(488,4259864304158117591572888042621919925507555368),(489,37783433282871452972195881),(491,11437445230550093045801),(493,89464975227449398050234376),(495,16913186940),(497,14130701413602044952646),(499,2097405),(500,67),(501,342311506039324676),(502,262474421489161483201370275844),(503,765085332285368784425711026229),(504,933445177628094913627862581301),(506,1108012516356055080),(507,1139537712472424501),(508,1044936280432230440),(510,37783396443444094274281501),(513,574473698252265853157117050920),(515,136905708339252),(519,12348555316),(525,16107708528),(528,14430101639),(529,314468810017930061362114166815),(534,4686036011203349512252),(536,9224362942036186472595),(539,120409275228307),(543,33853944744784538091667500),(547,115464222261430136812830767),(549,990910127803605125),(550,38387453524891682856165414),(553,11437553313092724973609),(554,981902930092851302),(556,9683451999282390914212826949053867856548195565572),(558,139104327958615),(562,15638257704),(565,1679501),(566,1908776),(567,140204444614813),(571,15385147559110341468186),(578,63473212974266446369666769448755249182),(580,16174997650),(581,8818476021218823700615),(584,17114734807),(585,1085498365973151886),(592,932341890560434312),(602,1679517),(606,113945944534685604750417968),(612,986388934245384339),(613,990895282651873427),(624,16710942784),(625,1761478),(628,864791193946366005),(629,628949710179360359769969442876),(635,2535581007851997329148947311476765),(636,420610109544294033325885302574594197520437),(637,628947897750361596845895565510),(638,1044953324808372359),(639,7708078258839841491549495354630173),(640,1704029),(649,995408780232728640),(652,63473212966837899587181743815665393708),(653,117653515960360),(660,11806425149670294986797),(665,12349218856),(667,76473413563726246045360213),(675,16980517084),(677,37782916774043986040168465),(684,421971238626495623837783361260723659489286),(686,11437373169107428777991),(694,284361177800778518173198787046958210091618364102639620),(697,968378385771675814),(698,38385793119740276307656724),(699,140204443926593),(702,1071984270166253608),(704,1711436585125773363),(705,1135012671898640540),(716,12953124904),(720,16174915720),(721,9150449851753078759465),(726,16711606312),(727,1387190602873348146),(728,8560081958505124519973),(730,127006747459719),(731,4612235504314862706717),(734,7181353014),(736,16980517040),(737,38388006873149807557607455),(738,299612925083546148953611558935),(743,127006882062376),(747,1080950232232018052),(748,9445872508952140120269),(749,16980517021),(750,117660630065216),(758,14093884498193162969135),(763,13503521126143398363182),(772,9445872422628866105397),(773,1144046262788341966),(774,1080995317645164718),(775,1144046262788145295),(776,14093884496544365289527),(778,11806479192864413949969),(786,4686036011203483729982),(788,314473646274736963220765335593),(789,14130777965446639697951),(791,132505513459798),(792,36573843258877928787910673),(793,15385134050510213914643),(799,140203706310846),(801,37783396443447942229434388),(802,314470925970277376929588224038),(804,1044962121102794887),(809,1802458),(821,2007092),(834,38388006850631808145678353),(851,38388007003777839204311069),(854,14093884491596093415511),(862,13208765033582005379110),(868,8855473088856117289024),(872,314473343821916618283236646953),(879,8707800064226497757277),(881,14093884498192089202719),(883,117660697682006),(893,139646433435735),(895,139652339056761),(896,134156593676493),(903,1553778156534546436),(904,1787965337157812228),(907,1823994134176776196),(910,945840594076459060),(911,15385147558008749203476),(912,12655038443398636167190),(914,3547445),(919,9445813950610769805424),(923,3252501),(925,139102583504926),(927,3318043),(929,1581168),(930,111225861422538290530746416),(931,1139530566855147724),(932,3318049),(940,11843278096073809510408),(942,3547433),(945,1783483730447679532),(946,14499618272979467206722),(948,1842030525603495980),(951,10920940888539839766533),(955,16712081623),(958,16980582615),(959,19647258425753688349073437),(960,13208949690512576405571),(961,3547447),(963,981897982156251301),(971,3547457),(972,1139532214645030940),(973,1711437685778645084),(978,13909417057452846129197),(982,11806488200064943915055),(987,10671571007),(995,11363487112520941248532),(996,134156593717453),(1002,963852242866847796),(1004,127557309145224),(1005,12349317253),(1007,4686036011203349512284),(1011,85771907293237),(1015,136353804714048),(1018,38388006841624609830600733),(1019,3481969),(1020,140754132639864),(1021,38385793119740276307787796),(1022,1860053722890649650),(1023,117658214146076),(1024,11363577188362450542621),(1035,63473212974265539158703144723340951583),(1036,16175128711),(1037,4686036011203080978492),(1042,1134992872366907445),(1049,1396163716931960851),(1052,981902380337037433),(1056,51177427936563469212387987541813526534),(1060,1720444882952609823),(1063,126458199482470),(1069,11363685274753373151252),(1072,279807698323495988993156718633),(1087,1114133),(1105,16107044928),(1107,37782068102212808392048669),(1110,38385793119740276307787798),(1111,6936691930377072246836),(1117,1387177408666705956),(1119,1144034166146474110),(1120,11437445226701668032534),(1121,38388007003775639509983263),(1124,11806208975237504294929),(1143,139102583488540),(1146,1022420481855488052),(1149,81922609545268),(1153,15503909011),(1180,139104865665144),(1181,1286277),(1182,38388006967746290789048373),(1183,4464580475937247166496),(1184,36573843258872980180303901),(1186,38387859353240413409640479),(1209,1157564204669861942),(1214,16980304065),(1215,127558516514868),(1218,1116998272919175221),(1221,111225344855152482161532969),(1228,11806208974138932191261),(1229,8855473083358559150134),(1230,1720444885033271358),(1231,1085495068713132084),(1232,1144046811939971125),(1234,3383607),(1235,3416445),(1238,96718677764131257546350633),(1239,124826276857169123924820030),(1240,66498963570875804693971084),(1243,17114521810),(1244,3383679),(1248,1761487),(1251,124829523547181439458795582),(1255,262470492037476332793191841836),(1258,3416349),(1259,2576128491667288936085707345477676),(1260,21104029996757999467943174895263260718),(1262,2039991),(1275,3416405),(1278,15503909074),(1280,1044962122311065735),(1281,1761415),(1282,14093884496543291547703),(1285,132506722025608),(1287,16712081592),(1288,1387138925356941332),(1291,1029999361982862476944028876841),(1292,11363757328498919055401),(1293,114361021636748),(1294,108206793450914146771460137),(1297,36574175475913290428973073),(1300,864776898751397949),(1301,127557107761288),(1303,3416373),(1304,968374535534575763),(1306,11806208975237504278545),(1309,132506722009233),(1316,36573843258876828940754973),(1317,139102583701558),(1318,3383655),(1323,2040001),(1324,314474553079777614144354091056),(1327,14430126263),(1332,134155989696645),(1334,1212561),(1335,1507473),(1336,314474552304843223513463930918),(1337,114859759342613973703311405),(1338,136901613486132),(1339,136901613240372),(1340,11437553318590417354790),(1341,38388006873149807222194205),(1344,34714098371530974360876913147404806476809793323014),(1345,1507461),(1357,1387141674270367780),(1361,1396149973036736550),(1362,1878069769794920477),(1363,136901411995702),(1365,11437553318590417379366),(1366,1099005867595431973),(1368,1711437685778513980),(1369,139103657705574),(1372,19647332235247982129479712),(1375,16979828881),(1376,37783433354935644885319712),(1378,140754468602013),(1380,14765646023),(1385,120407194755216),(1395,936828446616682629),(1398,14020088513050473570349),(1400,113260906021007),(1404,19647332212727234408218646),(1407,113260906135695),(1410,14093884496544566927454),(1415,118210789040275),(1422,11806488200064943783967),(1436,17181941965),(1437,17181843663),(1438,17181663389),(1444,1080990362929848404),(1450,309519165997544756919495245870),(1459,1080943079768596521),(1463,1080943081043664937),(1464,132506654916744),(1466,981897982156128310),(1469,1720444885033402430),(1471,14093884498192089227295),(1472,9297978754048064987190),(1473,9298194926832661831741),(1477,11806425149670160670752),(1481,4686022490505305563183),(1485,16174915748),(1486,108202698242201285109932073),(1496,14429905043),(1498,933445176853336168330711982121),(1500,262471399174598936929398964252),(1509,16510542003),(1515,981902380337037398),(1517,19647258425752038611853334),(1524,3991977687542609296293890848450006720660520964),(1526,933445176853336177676560818217),(1527,1892567),(1530,127557309087877),(1531,255035295425001063863829135382),(1532,89464348038150891925479460),(1535,1720444885033402462),(1544,14020088513050138124341),(1545,2097359),(1550,1387190602537803812),(1557,14093884498192558989367),(1561,135805256892580),(1565,2097393),(1573,1212551),(1574,1108018014988288207),(1577,16510574807),(1579,16980582557),(1580,16712007873),(1581,1148545463832297679),(1582,1802385),(1584,1153061709118578919),(1586,2089209),(1587,1802447),(1589,14905446628856040955950),(1591,140204444647656),(1594,132506722009224),(1595,10921224649951651635208),(1598,11806488200064943972400),(1599,38387859353240412604325905),(1605,1507463),(1608,1139543212446990500),(1613,1974492),(1614,1974365),(1615,1974405),(1617,2097233),(1619,86321663098964),(1620,1144046262788145329),(1621,132506654990502),(1625,11437553318590417379350),(1626,623995533130310265680986349732),(1631,14020097521897116762141),(1632,981889732597473426),(1634,12953510036),(1635,981897982155915292),(1639,15089914069593136472110),(1647,14093884496544566591535),(1648,990895282651873413),(1650,2576175535806559587752570792615984),(1654,67133762608537995128238390456628027445),(1657,11806425149670295044137),(1659,141303418421312),(1660,14093884498193834369118),(1661,4686036011203080994878),(1663,11806479219254303899693),(1666,113945870734198511432958029),(1667,14905541226988472623148),(1677,172884213733441533455185132102504478523436),(1678,121509860581523),(1680,7674561688927273549959),(1694,2535563671855448907461402672087084),(1709,1139532215585603648),(1716,11363577191111229612061),(1722,111229292480905554287927337),(1723,2040049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610518 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a9c0b18c65008d 0x2c4ee800b009e 0x4c4005404f80e6 0x242c053897a8163) (w 0xb4c6b440a792e2 0x2e649e89611312 0x13e426a882701c9 0x2a9445385e90352)) (q (w 0x241c48b80d70a1a 0xd0c05380b9121a 0xa4632826d000e 0x2642014c00b0072) (w 0x24444ad82430aee 0x2c01c802912ea 0x2774058804f00e6 0x23443940298016))) (q (q (w 0x217401c8869127a 0x2c03d885f0b5a 0x13e014886d00e6 0x31bc43989dd0441) (w 0x217c02786630b52 0xe4014886900f6 0xc3402540298016 0x13e00580290097)) (q (w 0xa40058c570019 0x1ce0ce8028801b 0x23042688d1b0329 0x63455680f307f6) (w 0x27dc03882bb0a8a 0xd040a98a17145e 0x6b414d84bb0132 0x4bc1c386991726)))) (q (q (q (w 0xca203dc5890bd2 0xeec2e5840d13ae 0xf4c4d381530d62 0x1ec2678a17010e) (w 0x17a45c9812f070e 0x198c2d480470d32 0x295c480829b08de 0x13842c4803d07d2)) (q (w 0x14c03980a113ba 0xf600680290016 0x242023cc6512c1 0x14e01c8955127a) (w 0x3640de80f902bd 0xdf4456850b01a6 0x277448580750416 0x9b419b803912e2))) (q (q (w 0x6341f683e280e7 0x18ec14f89d70a32 0x13e415c87c7057a 0xe042f485890d32) (w 0xcdc1368a5906ee 0x1ec4eb847680f7 0x15a408985cb0fba 0x341c206873f10c2)) (q (w 0x1f1c31d829f1082 0xe0c2f485890572 0x9b452c83770702 0x4b203dc33709f2) (w 0x1fdc67c86ad0116 0x21e40a881d1372 0x2ac411484cf00f5 0x29641c08377010e))))) (q (q (q (q (w 0xcdc1de805300e6 0x15ba029c3e904da 0x1ce1f684590bd6 0x1cc21e850b0ad9) (w 0x3243f188210046 0xadc0cc818d01a6 0xa6c0d682d31432 0x27744c48589122e)) (q (w 0x14c023846f12f6 0x13c13683e90022 0xe4019803d066e 0x3401481290016) (w 0x1f6c1d781428047 0x2d9a019c2fb1916 0x1d4672850518ba 0xe44ba80331222))) (q (q (w 0x256c04f804b1286 0x2c014800d0046 0x342378990801b 0x3600580290046) (w 0x12c400587030a81 0x31c0db400b801a 0x8e5598978801b 0xa643283951085)) (q (w 0x273a019c05b123d 0x54418a403d8092 0xcbc14e88490712 0x1a6440289b9101e) (w 0x86010895e808f 0xae2019c03312d9 0x2448b40498b02 0x13e004897a8097)))) (q (q (q (w 0x223a029c009132d 0x2449640738012 0x1ee0c1814480eb 0x122043ca4b1229) (w 0x972024c34110b6 0xdf46598a050b8a 0x20144dc880f0f06 0x31f2045c00b0d06)) (q (w 0x1ea046c33303d6 0xe2a03dc189064a 0xe1c45d82d5018e 0x22c1c540918536) (w 0x13fc0cc8a9b018e 0xcdc34c837d1966 0x211418e88468117 0x27e15389788133))) (q (q (w 0x28602980090369 0x361be800d1555 0x29e232854906b5 0x2642058c6fd07cd) (w 0x173c48340b98012 0x326004896e8187 0x82065c00902b9 0x1d2019c03309da)) (q (w 0x18d411a40a18142 0x30430882090db2 0x244b040d986fa 0x396004887281b7) (w 0x269c40787250091 0x73c0b04049900e 0x1e042118b0481f3 0x269c52689b915da)))))) (q (q (q (q (q (w 0x1a0c40388051a0a 0x184c2f48587003e 0x80a00fc6990016 0x8a44028a4d0f02) (w 0x184c1de8807134e 0x2482084c00b0b0e 0x4362c5810b875a 0x1c9440380490529)) (q (w 0x18e45764049901e 0xbd421f41139432 0x133c2988a2f134e 0x7843c884630a0e) (w 0x1a6458e8ac10b86 0x23406c41198706 0x4be1c188c8825b 0x19f41fa821912d1))) (q (q (w 0x314c4d080168263 0x25d436681210cfe 0x2c098804f12c6 0x32a40fb41218b0a) (w 0x173c24680810012 0xbdc00581c30436 0x80416387d88263 0x258c33f808118a6)) (q (w 0x161409086130262 0xdf41f782cc8243 0x25bc1ac829b066e 0x244b489090c5e) (w 0x4ce0058081061e 0x64200ac01518c1 0x694088857b0bce 0x4ce09081328223)))) (q (q (q (w 0x170209ec12b0861 0x1643fd897904be 0x4f443481cb066a 0x24841fd82010c96) (w 0x16844aa8c750872 0x9fc50184890496 0x25d448580810962 0x2c099804f12c6)) (q (w 0x82a099c1210b0a 0x1bfc1ac808110fe 0x320a2c00b0012 0x26e413286170322) (w 0x1db41e287fb134a 0x366b480d7066a 0x2aac06385290221 0x28bc4d289b90f22))) (q (q (w 0x4461be86130eda 0x1a940a182b10995 0x2427d8017083a 0x127421c41518016) (w 0x1afc562415d882a 0x5241fb80a7084e 0xa6c54d85af0312 0x33840a8415f8a3e)) (q (w 0x13ec158815f064a 0x25942a486130222 0x2437f83591212 0x1a9428f86670016) (w 0x17a088c3b1002e 0x50c20e857d0c1e 0x69449d898501be 0x20400586811556))))) (q (q (q (q (w 0x12cc57f80ba80bf 0x62412f8269005a 0x242454d824f0796 0x1bfc1ac818b0102) (w 0x2ee39d800b0012 0x54606f811d0291 0x16d4654854d0059 0x50a016c1c50afa)) (q (w 0xa440a8802d0422 0x28bc3c780bb064a 0x81402f877b134a 0x5c35281110c9e) (w 0x34433851f02ba 0x5144b686670762 0x254c0c583590dfe 0x259448480810012))) (q (q (w 0x2c30981210b0a 0x82a05dc30f0266 0xef4006809f04ea 0x242c02789710d02) (w 0x2c09989550242 0x1664364400d8176 0x184c05d8081001a 0x322006c00b0266)) (q (w 0x72448486830472 0xfa4005827f123e 0x71c04283208177 0x31c14d872507d2) (w 0x1a0c407878306fa 0x25f448040858016 0x2f2c1704111922a 0x18c2090c67f06e2)))) (q (q (q (w 0x4841f8809f066a 0xfa417b8533108e 0x27a090c00b0d06 0x484485808b010a) (w 0x201c3c18725134e 0x25c40068683101e 0x17a090c00b009e 0xd64005405f82ba)) (q (w 0x5625180148267 0x344b480bb0c5d 0x48413f89208177 0x2ec18780bb12ea) (w 0x4c623281308177 0xef4366808100bd 0x1e0c232808510ce 0x340058683101e))) (q (q (w 0x184c4b181311212 0x2c09980c90176 0x248202fc30f001b 0x3402f812102d2) (w 0x1bcc00a8066801b 0x86465483f8802b 0xbdc0e1821b091a 0x24232823f0186)) (q (w 0xfbc0ff405f8016 0x1a0461d86fd07be 0x25841be83bd059e 0x2c276805f0012) (w 0x7ba033c00d09a6 0x25841be83df07de 0x2c276805f0012 0xf4205dc00d09a6))))))) (q (q (q (q (q (q (w 0xb2061c9a51372 0x7142be841d0916 0x1ffc0c48ca7014e 0x30c3b683211422) (w 0x1a044c280cf078a 0xb3c4ab896108ca 0x134c02f83bd0536 0x204276806712b6)) (q (w 0x3400580090176 0xb40b487ee805b 0x2c00684d30d02 0x34269800b109e) (w 0xadc1c582b8805b 0x19e2ad802c80bf 0x14ac29281351771 0x33ec49f85b908c6))) (q (q (w 0xfa4005842d1036 0x1bea053c37d066e 0x2ee005806701f6 0x26e453c855f0c21) (w 0x33c0cc876d134a 0x1fbc14d80a7130a 0x1a64016823f09da 0xb600580bb0d02)) (q (w 0x256c1b184dd135d 0x33c19088ef0bb6 0x1e0c3928cb3130a 0x1a04341880f100a) (w 0x104005837d0536 0x2c6058895a8083 0xb1404380410b0e 0x19c01683df0046)))) (q (q (q (w 0x7240b480bb0016 0x1942d88a70805b 0x10619b829b0d32 0x20425881830a02) (w 0x24f4672896904be 0x3ec4b7896307d2 0xb44a9800b00ce 0x196005802d06b2)) (q (w 0xb040238a730ed1 0x1a641f48383128a 0x203c3cb83370016 0x2422023c807134e) (w 0x19601680650392 0x1c9452689b90259 0x6c440788050f2e 0x14dc2f486450d06))) (q (q (w 0x3ec4b7831712d2 0x19c016896312a6 0x2ee005806507be 0x19405d81c9010d) (w 0xb6005802d06b2 0x118c1c1804719f5 0x1a6460883370d6a 0x11e40389a70016)) (q (w 0x24ec0c780df0621 0x21c44c784b1130a 0x196016800b0d02 0x21e43285db12b5) (w 0x2ee49d80df0565 0x30e0058681130a 0x60c12685d9198d 0x19406180ab0dfa))))) (q (q (q (q (w 0x26e44e080d90bce 0x1c943cb808d010a 0x2034526829b0476 0x6e44078783029e) (w 0x340058683100a 0x1822055c02d09a6 0x6e402f895b0dfa 0xc4af405f8536)) (q (w 0xb4341880f09a6 0xc02f40c38016 0x8ec06380ab0186 0xa6c1be80851966) (w 0x203c3928783101a 0x26e4060800d149a 0xb42698683100a 0x9c43a240038016))) (q (q (w 0x14ec41d8973092a 0x138c17c8c5d07ce 0x2c341880d0fee 0x245401684d3001a) (w 0x2cec11e40038006 0xcfa02fc24d0f32 0x33dc02f880100f6 0xe3c1da80c7124e)) (q (w 0x24ac491872507d2 0x134c006829b0476 0x203c3c18805149a 0x2c0168683101a) (w 0x19043268a6880bf 0x31462982970856 0x31740c286530a76 0x1a0450182f9130a)))) (q (q (q (w 0x17c43e84e30016 0xc48e89011256 0x280c0564003805a 0x2c0048681130a) (w 0x1d44b08d6901ca 0x24341880f0e4a 0x2c01680030096 0x21ec122885c8007)) (q (w 0x206c02383fd0a0a 0x22c19b85ed120e 0x269c40787250f06 0x1a0c40289b9100e) (w 0xb4269800d0016 0x6240c1855080bf 0x2844320864d0b92 0x34f41dd84e50f36))) (q (q (w 0x1c419781530972 0x249c07785631502 0x2a8c0638b7b0a62 0xe3c461801f05aa) (w 0x203c392878307d2 0x269c11488051372 0x1a0c3d2829b100e 0x1a640058b93005a)) (q (w 0x1ee07c84e280e3 0x2a9442f807110fa 0x3402f891d1202 0x269c001822909a6) (w 0x2c0168683100e 0xcdc3cb81ba80bf 0x1c940cc80d30f06 0x1c60058683101e)))))) (q (q (q (q (q (w 0x1cc12e837100f9 0x66407280cf00e2 0x258402580751ad2 0x1c94006800300be) (w 0x134c341880f0f06 0xe005802d0012 0xc006858700c9 0x17e01684d30016)) (q (w 0x1a0449d85d71309 0x176c50180658016 0xabc0c74071805a 0x1bf425885a1049a) (w 0x17c038886d00fb 0xc00685870102 0x1c601684d30016 0x35c015870f09dd))) (q (q (w 0x2ae40d980ef0aea 0xcd43bf8bdb02de 0xdf414d83e900e2 0xae01684d3001a) (w 0x147c2ed82451111 0x2ae17c8c9a80e3 0x1c443680ad89c6 0xc006858700be)) (q (w 0x17e01684d30016 0x74405e82830075 0x1fec21b8ad304be 0x92c63a80d7002e) (w 0x26842448a030962 0x19c0a3895f111a 0xb400585850012 0xee04083350252)))) (q (q (q (w 0x212c4e0813718b9 0x1fec0b9825f0b82 0xec05880d70aea 0xb4269800d0b0e) (w 0xac02f83350016 0x25cc126402b8006 0x2042d0824b16ea 0x242c48a899b0b0e)) (q (w 0xb4033800b0056 0x20403e402b8006 0x19c015892b0d92 0xae001800b005a) (w 0x138c4e0812b1935 0xee432895b1406 0xd843978b3d10d9 0x1042828c9b0e12))) (q (q (w 0x1a0401d8ce504be 0x1abc2c2800907d2 0x134c005800d0b0e 0x3fa01dc081005a) (w 0x256c4ab8c9b0a0a 0x1a641f4803b0b6e 0xb4269800d0b0e 0x3601580030016)) (q (w 0x164325813d10b9 0x31d40c783fb09ca 0x13142448a030962 0x1684125890716ea) (w 0xb4006899b0102 0xc2c2800b00ce 0x144c29d400d8056 0x24742db885f0962))))) (q (q (q (q (w 0x3448086c90496 0x19c005802b0d32 0x151a006c003005a 0x39402c8053026e) (w 0xfec272864b027a 0x280c2588c75031e 0x92c00b84c50912 0x20405c89610b42)) (q (w 0x344bd80750b0e 0x2403380030b0a 0xe0b4800b005a 0xa006c1c70015) (w 0x56443440038392 0xae001885d10be 0xb600182610f59 0xc3e383e91082))) (q (q (w 0x106274800a8077 0x10433f84b50401 0x138c20480508083 0x1b5c0ea815702aa) (w 0x1461c18945078e 0x2c340820d0e11 0x26e4028405f8006 0x1e5c01d82bd100a)) (q (w 0x18e426982cf0b7a 0x1a0c40787250572 0x1c22028c00b0006 0x14f429d8017095a) (w 0x2c00486811592 0x2ec020406789c6 0x3402388708083 0x203c3cb8825005a)))) (q (q (q (w 0x2202016c00b0d06 0xb4429888d154a 0x26e406088070082 0x2c2698683100a) (w 0x63460e8102805b 0xfa4006885d0672 0xc341880f0e4a 0x21443d40718016)) (q (w 0x1a040e9807110a6 0x1a0c40289b90182 0x21a2038c00b0006 0xdc436831f138e) (w 0x8043f380b702b6 0x2c34188051382 0x29b433f8c5303fa 0x1e5c1c188c9105e))) (q (q (w 0xc341800d101e 0x2ec40a1407d8016 0x1a601880690103 0xc941e381d900a1) (w 0x29b4067806900fa 0x341c188c9105e 0x1a0c40787250f2e 0x1c4016800b0006)) (q (w 0x2a028c4d30082 0xd42034c00300d6 0x20c44e08201026e 0x19fc028885300d2) (w 0x104269802d00e2 0x3941fe8960805b 0x2502028c00b0012 0x2ce437e899104da)))))))) (q (q (q (q (q (q (q (w 0x19fc0b780030402 0x1cc19a8a49122e 0x144029800b0012 0x104005802d01ca) (w 0x24541fe8906805b 0x74c15a802b010a 0x1e0c02084d30d02 0x2c0018683101e)) (q (w 0x1c2420c89a080a3 0x314c033852306c2 0x2434080510cfe 0x14600584e30082) (w 0x2fc000863b17d1 0x8743e383211216 0xcd404281430076 0x2a0c0158057019e))) (q (q (w 0x74c15a81070206 0x102402083e90d02 0x1c943c1879709c6 0x26e40608a4d101e) (w 0x134c0018683100a 0xb9408040018016 0x2bc2015ca5f1762 0x33040b58573091e)) (q (w 0x4da01dcbb1030a 0x112c0fe82250146 0x1f9c07680310076 0x297c629865d0056) (w 0x144000867f1762 0x601684e30082 0x1a040e983b70095 0x14a028c0030016)))) (q (q (q (w 0x141405181370c86 0xc422588bf044a 0x33c3f380ed0076 0x297c0158c530cba) (w 0xcd4028867f1762 0xb4271800101ca 0x600580090082 0xe3c1eb82b51241)) (q (w 0x1e0c34081d31202 0x44968683101e 0xb600580030012 0x1974093831b05cd) (w 0x15428984e70292 0x314c00c842100ae 0x150a018c1010cfe 0xb1c481812b00be))) (q (q (w 0x50c58789c10402 0x19fc629800b0012 0xc9401880790083 0x443e802d0202) (w 0x197410f857280a3 0xc44d884e7045e 0x314c00c805700aa 0x21f401681010cfe)) (q (w 0x1a6402886b50a0a 0x1a0c40389a71256 0x2c0048001125a 0x4c01789b08033) (w 0x141400c80410027 0x24ac34c80510d6a 0x24b43418807134e 0x404629800b0012))))) (q (q (q (q (w 0x443e802d0cfe 0x4c01880808033 0x314c08080190a3e 0x443e802d0cfe) (w 0x10a435f8478805f 0x4fc00b82c71672 0x50c5878a311592 0x147c009802f1896)) (q (w 0x19fc62981010032 0x2ec000887d005a 0xcb4087401380f6 0xd407785590d42) (w 0xa6c1c780f505aa 0x203c3c1880707d2 0x6600580030d06 0x1a0c4038aa51239))) (q (q (w 0x4009885f0016 0xb1c09b853a805b 0x24ac33f8c531382 0x644808001005a) (w 0x2c004892d10fa 0x4009885f1246 0xf5c06287b6805f 0x2a0c49080570286)) (q (w 0x240415a81070206 0x203c3c1868103a6 0x2c00180010d06 0x356a018c02f09c6) (w 0x112c0fe8ae70146 0x50c32e803b006e 0x297c62987e71256 0x19fc015802d1762)))) (q (q (q (w 0x4c01784e30062 0x26c4bd40018002 0xc005858b0b1a 0x1e448181428027) (w 0xac044831e8057 0x25d405580128057 0x163400484e3056a 0x1a040e980010b16)) (q (w 0x13f2009c0030016 0x25d2016c58500de 0x804016802b041a 0x162c2c685850012) (w 0x433f80030016 0x43449340138026 0x2c00180010b1a 0x293450e40018026))) (q (q (w 0xc009c683100a 0x2015c5e90016 0x192c09e402d84fe 0x27041008a030622) (w 0x21a425a84e31276 0xac44289710032 0x66000802d0836 0x243443d801f1215)) (q (w 0x7c4016841b0032 0x24341880f0f06 0x44be80030016 0x25ec007804a8033) (w 0x7c400c898900e6 0x203c392878309a6 0x2c00180090d06 0x3e5f7800112fa)))))) (q (q (q (q (q (w 0x43a186130271 0x16343a1400f801e 0x40058003001e 0x41c1ea82ee801f) (w 0x8b408f842902ce 0x29a450184e30286 0x80400b86410c9a 0x24001820d0b4a)) (q (w 0x3c4e080010016 0x255455288688033 0x16dc072401f92f2 0xac31a80a101b6) (w 0x293400083bd173a 0x2c0018683100a 0x44455289068057 0x3e400f802b10ba))) (q (q (w 0x9fc20484190836 0x1a0c403897d09c6 0x2c000800f077a 0x163400c841a803f) (w 0x66000800b0006 0x27f410082e51455 0x6433d89030832 0x29bc11840198b0a)) (q (w 0x6400f82f30057 0x6000800f1382 0x412007c0910781 0x3ac01a80d101aa) (w 0x1574392880507d2 0x1e0c001829b0016 0x18bc4b44019901e 0x13b4043401f8002)))) (q (q (q (w 0xdf41038335003e 0x1a0c40783df0066 0x2437f823f0006 0xd62016c0010016) (w 0x1c943c189650116 0x1a0c40389a7101e 0x2c00486ff047e 0x256a017c02d0002)) (q (w 0x13b405387ef04fe 0x2437f823f005e 0x2c3408001005a 0x126424b803c805b) (w 0x5d434b869f0772 0x5e419c86670546 0xeec508818d0ab2 0x31ac28f87630e92))) (q (q (w 0xf344778327199e 0x2141ef81ab040e 0x564555837d04da 0xd644a9808b011a) (w 0x1e5c40283e912ca 0x1fdc40389a70e4a 0x1bfc229802d101a 0x203c3c1823f0012)) (q (w 0x2c00180010d06 0xcd403288ee805f 0xdf40e982071916 0xc1ef802100b6) (w 0x400486ff0d02 0x23040bb40318016 0x14019c0f30c66 0xa6c00183e9031a))))) (q (q (q (q (w 0x29b45b740058ec6 0x13b4309875d004a 0x1a0c407802f005a 0x96067800b0006) (w 0x2844012803301b9 0x1a6440383e9000a 0xfc00787630e6e 0x255c39286130062)) (q (w 0x114c016802f09da 0x1e0c11f80090dfe 0xc0008683101e 0x6437f40058016) (w 0x13b401889570012 0x8fc0168613005e 0x2c0008683101e 0x2afc1344005800a))) (q (q (w 0x9b40658c7f001f 0x7c001800b06b2 0x66000896d11de 0x20343fb85e91ae9) (w 0x147c001800b0d06 0xec45698746804b 0x147c6338001029a 0xb4012884e805b)) (q (w 0x2c00080cb000a 0x1cec0078025815e 0x7c00583590032 0x3e000896d11de) (w 0x660008c5d04d1 0x9a41b883a904f6 0x340348cf30e76 0xd6400f800f066a)))) (q (q (q (w 0x32c341880f0f2e 0x4005800312da 0x111c2678048801f 0x206c285880f0f2e) (w 0x20144dc8953066e 0x1b9c48f800f0d06 0x2c00486ff000a 0x12f45aa402d8002)) (q (w 0x12141bb802d04da 0x1e5c4dc8447008e 0x141c285880f100a 0x1bfc275881b0d06) (w 0x247c19b800912a6 0x2c00183e90dce 0x1abc0008965000a 0xddc27b400f801e))) (q (q (w 0x1a9c40d8447097a 0xd0c40289b907d2 0x1a0c4078797135a 0xb6001826d0016) (w 0x2c00784ed0161 0x2c00784ed12be 0x9463f8880805f 0x13b44af800912c2)) (q (w 0xbc136800b001e 0x43ff80290006 0x2c00784ed12be 0xea409b8018804b) (w 0x9a4679873b06e2 0x940348335001a 0x1a0c40787970002 0x13b44af800912c2))))))) (q (q (q (q (q (q (w 0xc017800b001e 0x1a6464e86b4801b 0x3440389a7066e 0x13b4341800912c2) (w 0x13b44ad800b001e 0x31da00cc00b001e 0xa6438b82e700c6 0x13040bb87fd0c66)) (q (w 0x7740ba867d0ec6 0x1d24427837106ee 0x26b45c584bd03f6 0xb467681090226) (w 0x2dfc223801904da 0xfa40068699066e 0x1d743cb80050002 0x201c4d3880f0e4a))) (q (q (w 0xc34188051372 0x13b44ab800912c2 0x84006c00b001e 0x66005800f09da) (w 0x400687430bb9 0x329c66240258016 0x21241aa8bfe8053 0x20144dc83e90a5e)) (q (w 0x1ad428486a7004a 0x244b086990686 0x1a0c40389a709da 0x9600c800b001e) (w 0x944408c670055 0x1ffc1a186b50a0a 0x201c4d38c8b0052 0x142ee82f30d06)))) (q (q (q (w 0x244b080190d32 0x3c276800d0002 0x9c2e040058016 0x7c22e8c9f0692) (w 0x163400083df0046 0xc00580050b16 0x228c13f87ee801b 0x3411f86ff014a)) (q (w 0x162c2c680010d02 0x2c0048003000a 0xe3406f8a6c801f 0x4640b7817110ce) (w 0xcdc00486ff07d2 0x3434087430fde 0x25a464f814312a6 0x3c2a48a010b1a))) (q (q (w 0x2c2c58001109e 0x6600285850006 0x132432387c917ad 0x19f462680df048e) (w 0x16344b48c9f0286 0x213c00785491402 0x1614001800b0b16 0x400c8883000a)) (q (w 0x185451d838c8033 0x2a9402c879107f6 0x25a44a980190ffe 0x1d0c3f7800d0b0a) (w 0x400180050b1a 0x20e200cc00b0d02 0x329c68e84c9011e 0x327c0a1867d189a))))) (q (q (q (q (w 0x163400c84ed12b6 0x213c00785491402 0xc005858b0002 0x1b7a00fc0050b0a) (w 0x269c0d186b50456 0x1e442ea84011736 0xe3456986151072 0x19f462684b10d32)) (q (w 0x28044ad8c9f0286 0x16142c5884f0a92 0x7c3ff81971102 0x1fbc19b80090dfe) (w 0x142c6800f0e86 0x13b400686810006 0x8e000800b0032 0x1c7c2f3882716f5))) (q (q (w 0xdc416d85050af6 0x33c00b843718ba 0x1fc5378a6d0b42 0x1ffc0cb88810046) (w 0x327c6268143003e 0x280400c84ed12b6 0x1fbc2a4867d066e 0x3437f884f0e86)) (q (w 0x162c2c685850d02 0x2c0048003000a 0x76a000c00f0002 0x146a001c001069e) (w 0x17a431440058002 0x3600083008017 0x3e0a180770805 0x2a00cc58b17f1)))) (q (q (q (w 0x1624185400b8b12 0x25dc2f4800b035a 0xa1a00fc98d17de 0x3c47a806d04ee) (w 0xb240c183491922 0x8e000819b0cd6 0x44cf865b035d 0x9e00080f0804b)) (q (w 0xa61be81ad042d 0x254a015c2c5060d 0x162c3418bed041e 0xbf448e80db0326) (w 0x135c277402d8002 0x1d9457c81e10f7e 0x17cc284850f02e6 0x6940de8a7b1086))) (q (q (w 0x7e40fa825f051a 0x2d403686991452 0xc0401182c9001e 0x1c335819b0306) (w 0x36c1be855b12ae 0xb443282fd123a 0x1b440c3402f8002 0xc62c5837d05be)) (q (w 0x179c01882eb0169 0xb4432802f0516 0x24744ab800701b6 0x283a016c00105fa) (w 0x210a017c00114ea 0x1a64560817306a6 0x2d44328a290b92 0xc0401181930aa2)))))) (q (q (q (q (q (w 0xbf448e866b0336 0x4017895d01b6 0x84c30082ea8047 0x6c05a86fd0006) (w 0x326c4ad40318002 0x73412a84928067 0x17fc40c84151956 0x147428b8017006b)) (q (w 0xce4ad89550066 0x2b4c00b852318cd 0x50c0cb888114da 0x20643e4895311f6) (w 0x219451483ad193e 0x8c01886af0066 0xdf44aa85490b1e 0xbc4ae80db005a))) (q (q (w 0x19ac4ad82fd123a 0x416540238002 0xbe00088ae805b 0x3a2018c00101c1) (w 0x415440338002 0xee000866a806f 0x68201ec001033d 0x453b403f8002)) (q (w 0x11e00082788083 0x38a024c001080d 0x438e40518002 0x15600081ec80a7) (w 0x89a02bc001081d 0x44bf40598002 0x18e00081d680bf 0x2d2032c00106bd)))) (q (q (q (w 0x43ea40678002 0x6e000801a80d3 0xbb2035c00111f5 0x4182406f8002) (w 0x1de00080e680e3 0xbf203dc0010335 0x4164407d8002 0x76000801c8103)) (q (w 0x3a000c001035d 0x34040846d1406 0x14042c07b0076 0x8c16280878ab6) (w 0xc403282128113 0x12240018251006e 0x18ba001c5c105d6 0x8c032c2c5015a))) (q (q (w 0x1df44c6408b80ce 0x25a402d8927041e 0xb1403380890116 0x19403340898046) (w 0x2644632898c80cb 0x226044808b0172 0x3c036805d1415 0x156c01d800d0102)) (q (w 0x2142007c18300f6 0x14453680730296 0x29b4428405d8062 0x83c02e88730c2a) (w 0x1a0c40787970062 0x347429d405d8b16 0x10e42f386bc80db 0x77c12f80610c5a))))) (q (q (q (q (w 0xc9401681890032 0x14343ef86b50b92 0x1d434c806d10be 0x1d744d38a4d00ba) (w 0x1a0c4078807100a 0x12c403e81ad0b16 0x664e08031006e 0xe5a02ec9c100d9)) (q (w 0x17443787f504d6 0xc400c8929132a 0x12442d284b10912 0x663bb807d0076) (w 0x1c44144876f09a1 0x8dc69e8763102e 0xa8c31e82a1009a 0x158453c82d914e6))) (q (q (w 0x1d744fb89a71372 0x17d42f987970f06 0x203c4038805176a 0x1a0c34c837d0516) (w 0xba427686ff0fde 0x6b434080090b16 0x1ce31586e2809b 0xbc0b280a9008d)) (q (w 0x19643808093002e 0xdc5698115019a 0x946258a6d0286 0x327c2d2803b00ee) (w 0xb6426b8c2a802f 0x208440a87831372 0xbc4286833d1562 0x1cc6bb888b002e)))) (q (q (q (w 0x9600881ad06fa 0x59a017cd77022d 0x94017407385a2 0x64003807d009a) (w 0x960118089001e 0x640128d770fdd 0x3c044802300fa 0x15465a8c32801f)) (q (w 0xec1b380490c9a 0x21a00cc00d00f6 0x8c00c898d09da 0x6600780890d5e) (w 0x24026820f1321 0x40a012c07d124e 0x322c54181430062 0x2634024c071005f))) (q (q (w 0x2240078019004a 0x1222007c023000e 0xec03d800d0102 0x9ac53688468033) (w 0xc402e88690fea 0x641d684b10912 0x96011800f00ca 0x3c01283ad009d)) (q (w 0x9603e800f0216 0x14c08e80351071 0x20640a180690c9e 0xd4626806c806b) (w 0x12c401d87c90a92 0xd640c8c9f0286 0x97c1358a1b1089 0xd43ff80970fea))))))))) (q (q (q (q (q (q (w 0xec3e48c9f0962 0x1fbc00486ff00ca 0x6c002868100fa 0x8c276802512c6) (w 0xeb44bb4005801e 0x34017401b8eee 0x1fc2048b70801b 0x1a14390884d09be)) (q (w 0x5c445852f01ee 0x163c00a899506fa 0x25dc00684bb1aee 0x5ec0df40179aee) (w 0x14ac2fb81230fda 0x20544dc899d16f6 0x1fd4558826104ce 0x5c178850d067a))) (q (q (w 0x4425d837d001a 0x265401180650036 0x3c4bb858f002a 0x35dc49480051aee) (w 0x25a2002c07d000a 0xe44c684ed17de 0x8c007800512ea 0x145c1578bf4800b)) (q (w 0x280c64d84b50286 0x3e02885a50962 0x4600280191221 0x29b443d812f1075) (w 0x1e5c2448031001e 0x242c2c58683101e 0x1ddc4898011075a 0xa007c0051222)))) (q (q (q (w 0xe002891112e6 0xc0338b81197d 0x201c4d3800f10ba 0xeb4485858b0d06) (w 0x241c48887771226 0x1400e80050022 0x8fc6bb89128007 0xe00289110006)) (q (w 0x245c004834b1225 0xe00289110006 0xa2a002cbef0109 0x262007c9551692) (w 0xbe43058a3518ba 0x203c27189c10f2e 0xdf41078683013e 0x163426986cd0c26))) (q (q (w 0x4603380050006 0x4449085e90025 0x16c00280030b1a 0x1df400f401180ce) (w 0x19c00280030c26 0x4c3be89288027 0x46008806700b6 0x69c66f863914f1)) (q (w 0x4e4dc89a506fa 0x1152008cbef0021 0x2fbc5c18c13096a 0xc30983bd0e12) (w 0x328c4c5835509e6 0x1e5c3fb8cf30656 0x1894384880f101a 0x1c340858d0382))))) (q (q (q (q (w 0xef435786cd0c26 0x1a64002800b06fa 0x25da00ac0030022 0x1a640058015004e) (w 0x2fbc00280030022 0x5603e891c8023 0x6b42f486bd09c5 0x2014526807d1242)) (q (w 0x14008858d0382 0x24a200bcbef0006 0x4400b807d004e 0xf7c01589388023) (w 0x29b4324806a802f 0x5cc51140198966 0x18c3ff8019071a 0xec42c9805900be))) (q (q (w 0x841be800f0a92 0x1634340861307be 0x3e008800d0006 0x304c22b8b3d1071) (w 0x30ac38489d91452 0x4c1de837d19e6 0x201400a87971372 0x3c35781c1101e)) (q (w 0x184c003895712a6 0x3400886cd0006 0x1a4536400f8d02 0x28d413484b30c92) (w 0x1e5c1ac80630ffe 0xd641be8683101e 0xf7c02c83b100be 0xa44b185490b26)))) (q (q (q (w 0x342c68683100a 0x3c276800306b2 0x304c3c340158022 0x153c2a884f30802) (w 0x60435885c916aa 0x12f467f832b0e12 0x5435786990c4a 0x33cc4b185490b26)) (q (w 0x1e5c4d380290026 0x9b44078807100a 0x25941ac868306fa 0x163400784ed054a) (w 0x184c003803b0d02 0x3400886cd0006 0x3e2268020800f 0x1a640058c591239))) (q (q (w 0x6b42f48589001e 0x2e4ae82ab0b52 0x184c38487f905e1 0x1fd41de86af0d9a) (w 0x1c005801704da 0x1240018011001a 0x4403e87ee800f 0x1c402b400b800e)) (q (w 0x2572003c0070016 0x269c0bf400b81b6 0x25aa007c7910c72 0xc40a140118192) (w 0x1842d181010027 0x203c027875d07b6 0x16343418bef1406 0xc13683bd000e)))))) (q (q (q (q (q (w 0x19644db4015801a 0x1014021817d0aae 0x9f40a18033007e 0x26540f181251406) (w 0x1c309803b002a 0x1d449440158006 0x5c00a8010802f 0xe32008c00700fa)) (q (w 0xdec5fb817114da 0x1fbc136888b01ee 0x5603b807d09a6 0xdc08a800100e5) (w 0x5400bc0770482 0x1d641e740158c26 0x29b4080838d00c2 0x6603e87ef04da))) (q (q (w 0x4ec268808307d5 0x26944ea89f71066 0x152c3c787910b96 0x143425d83cf02e6) (w 0x348200dc2c5067a 0x11400d838d0966 0x33c01880fd0286 0x1fbc13682c50032)) (q (w 0x66017807d09a6 0xa4c31f84a10c19 0x8bc2c182d1012a 0x11ac2ab865b005a) (w 0x1e4202804302fa 0x222c00c8033007e 0x54178833d03d2 0xec2ad81ad0b12)))) (q (q (q (w 0x1fbc309809d058a 0x52200ac07d09a6 0x50c02382130236 0xa6420e86070002) (w 0x69416a857f0af6 0x5c43c78af9134a 0xdec62e838d1192 0x134c3f7888b01ee)) (q (w 0x164c02f867500fa 0xc2400b80770a92 0x62a4859318b6 0x3dc4cc800f17b5) (w 0x1542007c2c5067a 0x5ac2e482d1007a 0xec1c682150a96 0x4a00bc5930a92))) (q (q (w 0x5c2598a6d0166 0xbc4286800f1116 0x19d42c9805f0002 0xb1400a89770a92) (w 0x2c27689950c26 0x4426987ef04da 0x34001800700fa 0xbe414040018092)) (q (w 0x50424a84e30a76 0x242c40685e90fee 0x12c2c68bef0d06 0x184c01389130012) (w 0x1400e83bd0006 0x10401740038002 0x4001823f1226 0x4037802e8003))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h75 h76 h80 h100 h106 h111 h112 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3839,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1060 85),(R u114 (R u100 Z1750 100) 114),Z2839⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z3970 u106 106),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1220,(R u37 Z1969 37),Z3052⟩,⟨⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),Z4050,(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108)⟩,(R u76 Z1434 76),(R u101 Z2322 101),(R u112 Z3306 112)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4156,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1562,Z2645,Z3578⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1103 85),Z1809,(R Z2884 u64 64)⟩,⟨⟨Z334,Z3989,Z334,Z334⟩,(R u57 Z1248 57),(R u100 Z2044 100),(R u57 Z3118 57)⟩,⟨⟨(R Z666 u69 69),Z4072,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1493 85),Z2375,Z3333⟩,⟨(R u114 Z929 114),Z1586,(R u100 Z2683 100),Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3905,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1141 21),(R u37 Z1879 37),(R u121 Z2930 121)⟩,⟨⟨(R u1 Z408 1),Z4012,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1325,(R u57 Z2076 57),Z3205⟩,⟨⟨Z707,Z4094,Z707,Z707⟩,Z1518,(R u112 (R (R (R Z2486 u80 80) u108 108) u111 111) 112),Z3452⟩,⟨Z970,Z1609,(R u101 (R u85 Z2736 85) 101),Z3727⟩⟩,⟨⟨⟨Z141,Z3947,Z141,Z141⟩,Z1187,(R u37 Z1912 37),(R u121 Z2973 121)⟩,⟨⟨(R u76 Z488 76),Z4031,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1390 u75 75),(R (R Z2217 u108 108) u111 111),(R Z3261 u111 111)⟩,⟨⟨Z748,(R Z4123 u106 106),Z748,Z748⟩,Z1545,Z2606,Z3519⟩,⟨(R Z1014 u28 28),(R Z1655 u80 80),(R u114 Z2797 114),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1065 85),Z1765,Z2851⟩,⟨⟨(R Z270 u5 5),Z3977,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1224,(R u101 Z1987 101),Z3096⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4055,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,Z1438,Z2339,Z3312⟩,⟨⟨Z883,Z4160,Z883,Z883⟩,Z1569,Z2654,Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1107 85),(R u100 Z1848 100),Z2906⟩,⟨⟨Z346,(R Z3995 u106 106),Z346,Z346⟩,(R u121 Z1271 121),(R u100 Z2049 100),(R u121 Z3143 121)⟩,⟨⟨Z671,Z4076,Z671,Z671⟩,Z1503,Z2398,Z3349⟩,⟨Z943,Z1591,(R u114 (R u100 Z2687 100) 114),Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3913,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1154,(R u101 Z1892 101),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z449 65),Z4016,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1338,(R u121 Z2109 121),Z3209⟩,⟨⟨(R Z720 u80 80),Z4098,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1529,(R u121 (R u114 Z2516 114) 121),Z3473⟩,⟨Z981,(R (R Z1629 u28 28) u64 64),Z2753,Z3747⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3954,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1197,(R u101 Z1934 101),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z499 76),Z4035,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1421,(R (R (R Z2221 u75 75) u108 108) u111 111),Z3292⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4129,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1549,(R Z2615 u59 59),Z3525⟩,⟨Z1021,Z1659,Z2811,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),(R Z1788 u36 36),Z2858⟩,⟨⟨Z293,Z3981,Z293,Z293⟩,Z1229,(R u101 Z2000 101),(R Z3102 u108 108)⟩,⟨⟨Z622,Z4061,Z622,Z622⟩,(R u21 Z1449 21),(R Z2351 u48 48),Z3321⟩,⟨⟨(R Z908 u50 50),Z4164,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1573,(R u114 Z2675 114),Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3897,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1111 85),(R u100 Z1860 100),Z2910⟩,⟨⟨Z374,Z4003,Z374,Z374⟩,Z1282,(R u112 (R u100 Z2054 100) 112),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z683,(R Z4082 u106 106),Z683,Z683⟩,Z1510,Z2402,Z3395⟩,⟨Z954,Z1597,Z2691,Z3707⟩⟩,⟨⟨⟨Z113,Z3917,Z113,Z113⟩,(R u85 Z1159 85),(R u101 Z1898 101),(R u121 Z2938 121)⟩,⟨⟨Z465,Z4020,Z465,Z465⟩,Z1358,(R Z2142 u58 58),Z3231⟩,⟨⟨Z728,Z4102,Z728,Z728⟩,Z1536,(R u114 Z2589 114),Z3500⟩,⟨Z988,Z1634,(R Z2778 u50 50),Z3763⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3959,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1202,(R u101 Z1938 101),(R u121 Z3028 121)⟩,⟨⟨Z525,Z4040,Z525,Z525⟩,Z1425,(R (R u44 (R (R Z2248 u12 12) u36 36) 44) u48 48),Z3297⟩,⟨⟨Z785,Z4148,Z785,Z785⟩,Z1553,(R Z2620 u59 59),Z3566⟩,⟨Z1037,(R u37 (R u1 Z1678 1) 37),Z2815,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u100 Z1799 100),Z2872⟩,⟨⟨Z308,Z3985,Z308,Z308⟩,Z1235,Z2027,(R u57 Z3106 57)⟩,⟨⟨Z648,Z4065,Z648,Z648⟩,(R u85 Z1481 85),Z2365,Z3326⟩,⟨Z923,Z1582,(R u100 Z2679 100),Z3620⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3901,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1130 21),(R (R u100 Z1869 100) u108 108),(R u57 Z2925 57)⟩,⟨⟨(R Z403 u80 80),Z4008,(R Z403 u80 80),(R Z403 u80 80)⟩,(R (R Z1311 u28 28) u58 58),Z2064,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z694,Z4090,Z694,Z694⟩,Z1514,(R u112 (R (R Z2482 u108 108) u111 111) 112),Z3425⟩,⟨Z962,Z1601,(R u37 (R u21 Z2710 21) 37),Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3943,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1169 85),(R u37 Z1907 37),(R u121 Z2942 121)⟩,⟨⟨Z479,Z4027,Z479,Z479⟩,(R (R Z1366 u28 28) u59 59),(R u44 Z2179 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z734,(R Z4119 u106 106),Z734,Z734⟩,Z1541,(R u114 Z2593 114),Z3510⟩,⟨Z1001,Z1645,Z2793,Z3774⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3964,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1216,Z1957,(R u121 Z3038 121)⟩,⟨⟨Z532,Z4046,Z532,Z532⟩,Z1429,Z2299,(R u112 Z3302 112)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4152,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1558,Z2641,Z3572⟩,⟨Z1041,(R u101 (R u65 Z1704 65) 101),Z2830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3854,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1061 85),(R u100 Z1751 100),Z2842⟩,⟨⟨Z258,Z3971,Z258,Z258⟩,Z1221,(R u37 Z1970 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),Z4051,(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108)⟩,Z1435,(R Z2325 u111 111),(R u112 Z3307 112)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4157,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1563,Z2646,Z3579⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3880,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1104 85),Z1811,(R Z2885 u64 64)⟩,⟨⟨Z335,Z3990,Z335,Z335⟩,(R u57 Z1251 57),(R u112 Z2045 112),(R u121 Z3132 121)⟩,⟨⟨(R Z668 u69 69),Z4073,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1496,(R Z2380 u106 106),Z3337⟩,⟨Z930,Z1587,(R u114 Z2684 114),Z3661⟩⟩,⟨⟨⟨Z87,(R Z3907 u106 106),Z87,Z87⟩,(R u21 Z1142 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2931 121)⟩,⟨⟨Z429,Z4013,Z429,Z429⟩,Z1335,(R u57 Z2080 57),Z3206⟩,⟨⟨Z715,Z4095,Z715,Z715⟩,Z1519,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3454⟩,⟨Z971,Z1620,(R u101 (R u85 Z2742 85) 101),Z3735⟩⟩,⟨⟨⟨Z147,Z3948,Z147,Z147⟩,Z1189,(R u37 Z1913 37),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z491,Z4032,Z491,Z491⟩,(R Z1391 u75 75),(R (R (R Z2218 u75 75) u108 108) u111 111),(R Z3262 u111 111)⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4126,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,Z1546,Z2607,Z3521⟩,⟨(R Z1015 u28 28),(R Z1656 u80 80),(R u114 Z2798 114),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1066 85),Z1782,Z2853⟩,⟨⟨(R Z272 u5 5),Z3978,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1226,(R u101 Z1988 101),(R Z3099 u108 108)⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,(R u76 Z1439 76),Z2346,Z3317⟩,⟨⟨Z894,Z4161,Z894,Z894⟩,Z1570,Z2656,Z3608⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3884,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u100 Z1850 100),Z2907⟩,⟨⟨(R Z349 u69 69),(R Z3996 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),(R u100 Z2050 100),(R u121 Z3144 121)⟩,⟨⟨Z672,Z4077,Z672,Z672⟩,Z1504,Z2399,Z3351⟩,⟨Z944,Z1592,(R u114 Z2688 114),Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3914,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1156 85),(R u101 Z1894 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1339,(R Z2112 u106 106),Z3210⟩,⟨⟨(R Z721 u80 80),Z4099,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1530,(R u114 Z2580 114),Z3488⟩,⟨Z982,(R Z1630 u64 64),Z2767,Z3752⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3956,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1199,(R u101 Z1935 101),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z502,Z4036,Z502,Z502⟩,Z1422,(R (R Z2222 u75 75) u111 111),(R u112 Z3293 112)⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),Z4130,(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,Z1550,(R Z2616 u59 59),Z3540⟩,⟨Z1024,(R u37 (R u1 Z1666 1) 37),Z2812,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1796 100),Z2859⟩,⟨⟨(R Z296 u69 69),Z3982,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1230,(R Z2009 u111 111),(R Z3103 u108 108)⟩,⟨⟨(R Z639 u5 5),Z4062,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u21 Z1461 21),(R Z2353 u48 48),Z3322⟩,⟨⟨Z920,Z4165,Z920,Z920⟩,Z1574,(R u114 (R u100 Z2676 100) 114),Z3616⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R (R u100 Z1865 100) u108 108),Z2911⟩,⟨⟨Z379,Z4004,Z379,Z379⟩,Z1288,(R u112 (R u100 Z2055 100) 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z684,Z4083,Z684,Z684⟩,Z1511,(R Z2404 u48 48),Z3401⟩,⟨Z956,Z1598,(R u100 Z2692 100),Z3708⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3940,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1166 85),(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨⟨Z469,Z4021,Z469,Z469⟩,(R (R Z1363 u28 28) u59 59),Z2170,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z730,(R Z4114 u106 106),Z730,Z730⟩,Z1537,(R u114 Z2590 114),Z3501⟩,⟨Z989,Z1637,(R u114 Z2790 114),Z3767⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3960,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1213,(R u101 Z1939 101),(R u121 Z3029 121)⟩,⟨⟨Z528,Z4043,Z528,Z528⟩,(R u76 Z1426 76),Z2276,(R u112 Z3298 112)⟩,⟨⟨Z791,Z4149,Z791,Z791⟩,Z1554,Z2630,Z3568⟩,⟨Z1038,(R u101 (R u65 Z1692 65) 101),Z2823,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u100 Z1800 100),(R Z2880 u64 64)⟩,⟨⟨Z320,Z3986,Z320,Z320⟩,(R u57 Z1239 57),(R (R Z2033 u36 36) u48 48),(R u57 Z3111 57)⟩,⟨⟨Z650,Z4066,Z650,Z650⟩,(R u85 Z1487 85),(R u112 Z2369 112),Z3327⟩,⟨(R u114 Z924 114),Z1583,Z2680,Z3632⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3902,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1131 21),(R (R u100 Z1870 100) u108 108),(R u57 Z2927 57)⟩,⟨⟨(R Z404 u80 80),Z4009,(R Z404 u80 80),(R Z404 u80 80)⟩,(R (R Z1312 u28 28) u58 58),(R u57 Z2067 57),Z3187⟩,⟨⟨Z697,Z4091,Z697,Z697⟩,Z1515,(R u112 (R (R (R Z2483 u80 80) u108 108) u111 111) 112),Z3427⟩,⟨Z967,Z1603,(R u37 (R u21 Z2716 21) 37),Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3944,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1170 85),(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨⟨(R Z480 u12 12),Z4028,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1372,Z2183,(R Z3258 u111 111)⟩,⟨⟨Z735,(R Z4120 u106 106),Z735,Z735⟩,Z1542,Z2594,Z3512⟩,⟨(R Z1010 u28 28),Z1650,Z2794,Z3784⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3965,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1217,Z1958,(R u121 Z3039 121)⟩,⟨⟨(R Z534 u12 12),Z4047,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u76 Z1430 76),(R u101 Z2310 101),Z3303⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4153,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1559,Z2642,Z3574⟩,⟨(R u21 Z1044 21),Z1712,Z2832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3858,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1062 85),(R u114 (R u100 Z1754 100) 114),Z2849⟩,⟨⟨Z261,Z3974,Z261,Z261⟩,Z1222,(R u37 Z1972 37),Z3085⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4052,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,(R u76 Z1436 76),Z2329,(R u112 Z3309 112)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4158,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1565,Z2647,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1105 85),Z1817,Z2887⟩,⟨⟨Z343,Z3991,Z343,Z343⟩,(R u121 Z1265 121),(R u112 Z2046 112),(R u121 Z3137 121)⟩,⟨⟨(R Z669 u69 69),Z4074,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,Z2394,Z3339⟩,⟨Z936,Z1588,(R u114 (R u100 Z2685 100) 114),Z3663⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,(R u21 Z1143 21),(R u101 Z1889 101),(R u121 Z2932 121)⟩,⟨⟨(R u65 Z437 65),Z4014,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1336,(R u121 Z2102 121),Z3207⟩,⟨⟨(R Z718 u80 80),Z4096,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1520,Z2488,Z3456⟩,⟨Z972,(R Z1627 u28 28),(R u101 (R u85 Z2745 85) 101),Z3742⟩⟩,⟨⟨⟨Z153,(R Z3950 u106 106),Z153,Z153⟩,Z1191,(R u101 Z1932 101),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z496 76),Z4033,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1392 u75 75),(R (R (R Z2219 u75 75) u108 108) u111 111),(R Z3263 u111 111)⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),Z4127,(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,Z1547,Z2610,Z3522⟩,⟨Z1019,(R Z1657 u80 80),Z2803,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3862,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1068 85),Z1785,Z2855⟩,⟨⟨Z288,Z3979,Z288,Z288⟩,Z1227,(R u101 Z1996 101),Z3100⟩,⟨⟨Z619,Z4059,Z619,Z619⟩,(R u76 Z1440 76),Z2348,Z3318⟩,⟨⟨Z897,Z4162,Z897,Z897⟩,Z1571,Z2665,Z3610⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3886,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R u100 Z1851 100),Z2908⟩,⟨⟨(R Z352 u69 69),Z3997,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u121 Z1277 121),(R u112 Z2051 112),Z3155⟩,⟨⟨Z675,Z4078,Z675,Z675⟩,Z1506,Z2400,Z3372⟩,⟨Z945,Z1595,(R u114 (R u100 Z2689 100) 114),Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3915,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1157 85),(R u101 Z1895 101),(R u121 Z2936 121)⟩,⟨⟨(R Z455 u75 75),Z4018,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1340,(R u44 Z2118 44),Z3211⟩,⟨⟨(R Z723 u80 80),Z4100,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1532,(R u114 Z2586 114),Z3491⟩,⟨Z983,(R (R Z1631 u28 28) u64 64),Z2768,Z3755⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3957,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1200,(R u101 Z1936 101),(R u121 Z3026 121)⟩,⟨⟨(R Z510 u106 106),Z4037,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u76 Z1423 76),(R u44 Z2226 44),Z3295⟩,⟨⟨Z779,Z4131,Z779,Z779⟩,Z1551,(R Z2618 u59 59),Z3563⟩,⟨Z1026,(R u37 (R u1 Z1672 1) 37),Z2813,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R u100 Z1797 100),Z2863⟩,⟨⟨(R Z297 u69 69),Z3983,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1231,Z2011,(R Z3104 u108 108)⟩,⟨⟨Z645,Z4063,Z645,Z645⟩,Z1470,(R u112 Z2358 112),Z3323⟩,⟨⟨Z921,Z4166,Z921,Z921⟩,Z1579,(R u114 Z2677 114),Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,(R (R u100 Z1866 100) u108 108),(R u57 Z2923 57)⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,Z1305,(R u100 Z2056 100),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z687,Z4084,Z687,Z687⟩,Z1512,(R Z2406 u48 48),Z3412⟩,⟨Z957,Z1599,(R u100 Z2693 100),Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨⟨Z476,(R Z4023 u106 106),Z476,Z476⟩,(R (R Z1364 u28 28) u59 59),(R u44 Z2175 44),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z731,(R Z4117 u106 106),Z731,Z731⟩,Z1539,(R u114 Z2591 114),Z3505⟩,⟨Z990,Z1639,(R u114 Z2791 114),Z3769⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3962,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1214,(R u101 Z1940 101),(R u121 Z3036 121)⟩,⟨⟨Z529,Z4044,Z529,Z529⟩,Z1427,(R u37 Z2278 37),(R u112 Z3300 112)⟩,⟨⟨(R (R Z799 u12 12) u48 48),Z4150,(R (R Z799 u12 12) u48 48),(R (R Z799 u12 12) u48 48)⟩,Z1556,Z2636,Z3569⟩,⟨Z1039,(R u101 (R u65 Z1698 65) 101),Z2824,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1083 21),(R u100 Z1801 100),(R Z2881 u64 64)⟩,⟨⟨Z331,Z3987,Z331,Z331⟩,(R u57 Z1242 57),(R u112 (R u100 Z2042 100) 112),(R u57 Z3112 57)⟩,⟨⟨Z651,(R Z4068 u106 106),Z651,Z651⟩,(R u85 Z1488 85),(R u112 Z2370 112),Z3328⟩,⟨(R u114 Z925 114),Z1584,(R u100 Z2681 100),Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3903,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1133 21),(R u37 Z1873 37),(R u57 Z2928 57)⟩,⟨⟨(R Z405 u80 80),Z4010,(R Z405 u80 80),(R Z405 u80 80)⟩,(R (R Z1314 u28 28) u58 58),(R u57 Z2070 57),Z3198⟩,⟨⟨Z704,Z4092,Z704,Z704⟩,Z1516,(R u112 (R (R (R Z2484 u80 80) u108 108) u111 111) 112),Z3428⟩,⟨Z968,Z1606,(R u37 (R u21 Z2719 21) 37),Z3722⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1171 85),(R u37 Z1910 37),(R u121 Z2944 121)⟩,⟨⟨(R Z481 u12 12),Z4029,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1388 u75 75),Z2188,Z3259⟩,⟨⟨Z737,(R Z4121 u106 106),Z737,Z737⟩,Z1543,Z2598,Z3515⟩,⟨(R Z1011 u28 28),(R Z1653 u80 80),Z2795,Z3786⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3966,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1218,(R u37 Z1959 37),(R u121 Z3040 121)⟩,⟨⟨(R u76 Z605 76),Z4048,(R u76 Z605 76),(R u76 Z605 76)⟩,(R u76 Z1432 76),(R u101 Z2311 101),(R u112 Z3304 112)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4154,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1560,Z2643,Z3575⟩,⟨(R u21 Z1049 21),Z1730,Z2837,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3859,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1064 85),(R u114 Z1757 114),Z2850⟩,⟨⟨Z262,Z3976,Z262,Z262⟩,Z1223,(R u101 Z1985 101),Z3091⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R Z4054 u106 106),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108)⟩,(R u76 Z1437 76),Z2335,(R u112 Z3310 112)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4159,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1566,Z2652,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1106 85),(R u100 Z1845 100),Z2900⟩,⟨⟨Z344,Z3992,Z344,Z344⟩,(R u121 Z1268 121),(R u112 (R u100 Z2048 100) 112),(R u121 Z3138 121)⟩,⟨⟨(R Z670 u69 69),Z4075,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1501,Z2395,Z3341⟩,⟨Z941,Z1589,(R u114 Z2686 114),Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3911,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1144 21),(R u101 Z1890 101),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z441 65),Z4015,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1337,(R u121 Z2106 121),Z3208⟩,⟨⟨(R Z719 u80 80),Z4097,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1527,(R Z2511 u50 50),Z3460⟩,⟨Z980,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3746⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3951,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1193,(R u101 Z1933 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R u76 Z497 76),Z4034,(R u76 Z497 76),(R u76 Z497 76)⟩,(R Z1393 u75 75),(R (R Z2220 u75 75) u108 108),Z3291⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),Z4128,(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,Z1548,Z2613,Z3524⟩,⟨Z1020,(R Z1658 u80 80),Z2806,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3864,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1069 85),(R Z1787 u36 36),Z2856⟩,⟨⟨Z291,Z3980,Z291,Z291⟩,Z1228,(R u101 Z1997 101),(R Z3101 u108 108)⟩,⟨⟨Z621,Z4060,Z621,Z621⟩,Z1442,Z2349,Z3319⟩,⟨⟨(R Z906 u50 50),Z4163,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1572,(R u114 Z2674 114),Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3896,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1110 85),(R u100 Z1854 100),Z2909⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,(R u121 Z1280 121),(R u112 Z2052 112),Z3158⟩,⟨⟨Z678,(R Z4081 u106 106),Z678,Z678⟩,Z1507,Z2401,Z3378⟩,⟨Z946,Z1596,(R u100 Z2690 100),Z3694⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1158 85),(R u101 Z1896 101),(R u121 Z2937 121)⟩,⟨⟨Z459,Z4019,Z459,Z459⟩,Z1341,(R u44 Z2130 44),Z3225⟩,⟨⟨Z724,Z4101,Z724,Z724⟩,Z1533,(R u114 Z2588 114),Z3495⟩,⟨Z985,(R (R Z1632 u28 28) u64 64),(R Z2776 u50 50),Z3756⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3958,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1201,(R u101 Z1937 101),(R u121 Z3027 121)⟩,⟨⟨Z524,(R Z4039 u106 106),Z524,Z524⟩,Z1424,(R (R u44 (R (R Z2245 u12 12) u36 36) 44) u48 48),(R u112 Z3296 112)⟩,⟨⟨Z780,Z4132,Z780,Z780⟩,Z1552,(R Z2619 u59 59),Z3564⟩,⟨Z1034,(R u37 (R u1 Z1677 1) 37),Z2814,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u100 Z1798 100),Z2866⟩,⟨⟨(R Z298 u69 69),Z3984,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1232,Z2021,Z3105⟩,⟨⟨Z647,Z4064,Z647,Z647⟩,(R u85 Z1475 85),(R u112 Z2359 112),Z3325⟩,⟨⟨(R u114 Z922 114),Z4167,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1580,Z2678,Z3619⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3900,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1129,(R (R u100 Z1868 100) u108 108),(R u57 Z2924 57)⟩,⟨⟨(R Z401 u80 80),Z4007,(R Z401 u80 80),(R Z401 u80 80)⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2057 112),(R Z3183 u58 58)⟩,⟨⟨Z690,Z4089,Z690,Z690⟩,Z1513,(R u112 Z2475 112),Z3415⟩,⟨Z959,Z1600,Z2700,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3942,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),Z1905,(R u121 Z2941 121)⟩,⟨⟨Z478,Z4024,Z478,Z478⟩,(R (R Z1365 u28 28) u59 59),(R u44 Z2177 44),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z733,(R Z4118 u106 106),Z733,Z733⟩,Z1540,(R u114 Z2592 114),Z3508⟩,⟨Z999,Z1641,(R u114 Z2792 114),Z3773⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3963,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1215,(R u101 Z1941 101),(R u121 Z3037 121)⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,(R u76 Z1428 76),(R u37 Z2290 37),Z3301⟩,⟨⟨Z830,Z4151,Z830,Z830⟩,Z1557,Z2639,Z3570⟩,⟨Z1040,(R u101 (R u65 Z1703 65) 101),Z2829,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1085 21),Z1808,(R Z2883 u64 64)⟩,⟨⟨Z333,Z3988,Z333,Z333⟩,(R u57 Z1245 57),(R u100 Z2043 100),(R u57 Z3117 57)⟩,⟨⟨Z657,Z4069,Z657,Z657⟩,(R u85 Z1490 85),(R u112 Z2371 112),Z3331⟩,⟨(R u114 Z927 114),Z1585,Z2682,Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3904,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1140 21),(R u37 Z1875 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z406,Z4011,Z406,Z406⟩,Z1316,(R u57 Z2074 57),Z3199⟩,⟨⟨Z705,Z4093,Z705,Z705⟩,Z1517,(R u112 (R (R Z2485 u80 80) u111 111) 112),Z3447⟩,⟨Z969,Z1608,(R u37 (R u21 Z2720 21) 37),Z3726⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3946,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1182,(R u37 Z1911 37),(R u121 Z2945 121)⟩,⟨⟨(R u76 Z486 76),Z4030,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1389,(R Z2196 u59 59),(R Z3260 u111 111)⟩,⟨⟨Z742,(R Z4122 u106 106),Z742,Z742⟩,Z1544,Z2601,Z3517⟩,⟨(R Z1013 u28 28),Z1654,(R u114 Z2796 114),Z3787⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3967,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1219,(R u37 Z1960 37),(R u121 Z3041 121)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u80 80),Z4049,(R (R u76 (R Z612 u75 75) 76) u80 80),(R (R u76 (R Z612 u75 75) 76) u80 80)⟩,Z1433,(R u101 Z2320 101),Z3305⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4155,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1561,Z2644,Z3577⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z1735 u36 36) u50 50),Z2838,Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

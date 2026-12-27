import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2551299 : Store4 := (node (node (node (node (node (lf 57349) (lf 105565801365660) (lf 3326235) (lf 57349)) (node (lf 83417800140907063963435012) (lf 7969930299079227113608) (lf 3309923) (lf 83417800140907063963435012)) (node (lf 12953297049) (lf 6376104027) (lf 10469998620) (lf 12953297049)) (node (lf 15906218149) (lf 1941677) (lf 688195) (lf 15906218149))) (node (node (lf 2617319431) (lf 12819325111) (lf 3277107) (lf 2617319431)) (node (lf 84023517438318590189256710) (lf 5167947789) (lf 3219847) (lf 84023517438318590189256710)) (node (lf 11611218085) (lf 1826911) (lf 688163) (lf 11611218085)) (node (lf 35737416622097) (lf 1007667) (lf 15435874388) (lf 35737416622097))) (node (node (lf 22541666230281) (lf 1614019) (lf 3522881) (lf 22541666230281)) (node (lf 7895918115861830975622) (lf 1712335) (lf 9664659472) (lf 7895918115861830975622)) (node (lf 127005875314855) (lf 129757942939812) (lf 12214255668) (lf 127005875314855)) (node (lf 33538661834773) (lf 1949886) (lf 33538661834773) (lf 33538661834773))) (node (node (lf 1543675923) (lf 56630687883271) (lf 3490133) (lf 1543675923)) (node (lf 51129237069845) (lf 52232641372183) (lf 15771828248) (lf 51129237069845)) (node (lf 1044931881915941000) (lf 66527500509225) (lf 117659958689846) (lf 1044931881915941000)) (node (lf 12282282134) (lf 3547567) (lf 12282282134) (lf 12282282134)))) (node (node (node (lf 1597575) (lf 35738356211759) (lf 3227941) (lf 1597575)) (node (lf 47830433718291) (lf 647245) (lf 3195245) (lf 47830433718291)) (node (lf 1253521) (lf 14832853147) (lf 105563719991326) (lf 1253521)) (node (lf 4228259887) (lf 1648378493627121710) (lf 1597547) (lf 4228259887))) (node (node (lf 4765048839) (lf 12819226783) (lf 3506485) (lf 4765048839)) (node (lf 118208171548823) (lf 1695823) (lf 3416479) (lf 118208171548823)) (node (lf 1368103) (lf 14967070935) (lf 11274715176) (lf 1368103)) (node (lf 11879702697) (lf 1666398938913718322) (lf 126458199326806) (lf 11879702697))) (node (node (lf 79791760533807327459983364) (lf 46734143692805) (lf 3342661) (lf 79791760533807327459983364)) (node (lf 1261021641035644936) (lf 1712329) (lf 10200834072) (lf 1261021641035644936)) (node (lf 1384489) (lf 13208364209916567371846) (lf 13422362676) (lf 1384489)) (node (lf 1387141674136125460) (lf 25770819648) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 15944596496403) (lf 127008023060679) (lf 3490135) (lf 15944596496403)) (node (lf 10478164998020038606860) (lf 1540282755446259734) (lf 10469269532) (lf 10478164998020038606860)) (node (lf 10994736881380318609442) (lf 1908937) (lf 12214829110) (lf 10994736881380318609442)) (node (lf 1548349) (lf 3244301) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4630585349) (lf 34638307647519) (lf 3309863) (lf 4630585349)) (node (lf 47830433718279) (lf 1695949) (lf 3391859) (lf 47830433718279)) (node (lf 319523) (lf 51133398294557) (lf 117658348077086) (lf 319523)) (node (lf 7449600047) (lf 16040911055) (lf 1597564) (lf 7449600047))) (node (node (lf 13355901063) (lf 1441187619047702576) (lf 3506487) (lf 13355901063)) (node (lf 100615985488019) (lf 7449862223) (lf 3211649) (lf 100615985488019)) (node (lf 56628540153895) (lf 14967038111) (lf 13087604776) (lf 56628540153895)) (node (lf 12953460905) (lf 8255135803) (lf 15435915366) (lf 12953460905))) (node (node (lf 92919001325701) (lf 13490495621) (lf 3195211) (lf 92919001325701)) (node (lf 10268876937) (lf 5704933395) (lf 105563317338136) (lf 10268876937)) (node (lf 10920940888539839889416) (lf 130857454854342) (lf 876596) (lf 10920940888539839889416)) (node (lf 1396149973036711974) (lf 3195139) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 15944596496389) (lf 8486466157489704943750) (lf 3277149) (lf 15944596496389)) (node (lf 52231030431767) (lf 118761685827734) (lf 105563585773596) (lf 52231030431767)) (node (lf 3288703013) (lf 909419) (lf 12885590080) (lf 3288703013)) (node (lf 35738221977645) (lf 3178773) (lf 35738221977645) (lf 35738221977645)))) (node (node (node (lf 11074084997) (lf 106115691372719) (lf 3309867) (lf 11074084997)) (node (lf 47830836371463) (lf 5436448837) (lf 3449251) (lf 47830836371463)) (node (lf 29140078370853) (lf 12839492372788972978204) (lf 10604216350) (lf 29140078370853)) (node (lf 12819226791) (lf 130857454665904) (lf 15772221512) (lf 12819226791))) (node (node (lf 22541666164743) (lf 565315) (lf 3350935) (lf 22541666164743)) (node (lf 118208171532423) (lf 16040714439) (lf 105562780467216) (lf 118208171532423)) (node (lf 88858040197222780681601030) (lf 14967038111) (lf 126455112319016) (lf 88858040197222780681601030)) (node (lf 3557187603) (lf 68727731888189) (lf 1925240) (lf 3557187603))) (node (node (lf 9887797121270329483268) (lf 56630151028807) (lf 3342667) (lf 9887797121270329483268)) (node (lf 10404369013426501148690) (lf 1531270608053633044) (lf 10201235480) (lf 10404369013426501148690)) (node (lf 97318121808009) (lf 1908841) (lf 12214362166) (lf 97318121808009)) (node (lf 105015642742935) (lf 3293443) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 46732801155093) (lf 12101532526851584983048) (lf 3342687) (lf 46732801155093)) (node (lf 1302685) (lf 14564384921) (lf 117658213859356) (lf 1302685)) (node (lf 7315234853) (lf 1958123) (lf 15772155968) (lf 7315234853)) (node (lf 68723570810925) (lf 3408153) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 9518817198302440767492) (lf 105565801250972) (lf 3440925) (lf 9518817198302440767492)) (node (lf 1237015) (lf 8560226109437932765320) (lf 3342691) (lf 1237015)) (node (lf 1286297) (lf 8255152219) (lf 92369580261406) (lf 1286297)) (node (lf 15906349229) (lf 15906480301) (lf 1597524) (lf 15906349229))) (node (node (lf 4764803079) (lf 12819325087) (lf 3375413) (lf 4764803079)) (node (lf 100615582834835) (lf 14832738501) (lf 3309947) (lf 100615582834835)) (node (lf 11342749829) (lf 52232909938719) (lf 14362001443) (lf 11342749829)) (node (lf 35737416605737) (lf 811091) (lf 1925204) (lf 35737416605737))) (node (node (lf 40133852274697) (lf 1630403) (lf 3547567) (lf 40133852274697)) (node (lf 1253401) (lf 14027432137) (lf 9664692240) (lf 1253401)) (node (lf 819750800968704134) (lf 1892455) (lf 12885426228) (lf 819750800968704134)) (node (lf 29140480991253) (lf 1818814) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 82814444134824463330082835) (lf 98531217785703672605851654) (lf 3539285) (lf 82814444134824463330082835)) (node (lf 51131384569883) (lf 1540282755446358086) (lf 10201530392) (lf 51131384569883)) (node (lf 385069) (lf 1908967) (lf 126456051843126) (lf 385069)) (node (lf 104465886920854) (lf 3383707) (lf 104465886920854) (lf 104465886920854)))) (node (node (node (lf 1597587) (lf 35738356211743) (lf 3309861) (lf 1597587)) (node (lf 30238650343447) (lf 745549) (lf 3285391) (lf 30238650343447)) (node (lf 1581209) (lf 122060556427418) (lf 13087522846) (lf 1581209)) (node (lf 3154436111) (lf 1958119) (lf 983107) (lf 3154436111))) (node (node (lf 10134560903) (lf 1581121) (lf 3522869) (lf 10134560903)) (node (lf 100615582834823) (lf 6376005711) (lf 3441021) (lf 100615582834823)) (node (lf 30239724216359) (lf 1827035) (lf 100066832859176) (lf 30239724216359)) (node (lf 11879686313) (lf 25233924200) (lf 15772336214) (lf 11879686313))) (node (node (lf 92919001325703) (lf 11953832472922519257092) (lf 3342663) (lf 92919001325703)) (node (lf 153933305790472) (lf 1712273) (lf 92369177608216) (lf 153933305790472)) (node (lf 22542605918217) (lf 13208364209916567371814) (lf 688180) (lf 22542605918217)) (node (lf 1387137825643986964) (lf 25770786880) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 46730922074131) (lf 118210990497927) (lf 3539287) (lf 46730922074131)) (node (lf 1302559) (lf 122060287959238) (lf 92369446043676) (lf 1302559)) (node (lf 1532077) (lf 1908905) (lf 12885450816) (lf 1532077)) (node (lf 35738222026805) (lf 3244303) (lf 35738222026805) (lf 35738222026805)))) (node (node (node (lf 2483200005) (lf 11732417495893935570990) (lf 3522857) (lf 2483200005)) (node (lf 47832447000599) (lf 1679555) (lf 3252619) (lf 47832447000599)) (node (lf 417827) (lf 68725718556749) (lf 126454441230366) (lf 417827)) (node (lf 7449468943) (lf 130857723298000) (lf 13422461000) (lf 7449468943))) (node (node (lf 13356032135) (lf 12953575601) (lf 3522871) (lf 13356032135)) (node (lf 118208171532435) (lf 6375989263) (lf 3342721) (lf 118208171532435)) (node (lf 56627600613383) (lf 1827023) (lf 109962437656616) (lf 56627600613383)) (node (lf 12953460881) (lf 13946297033705294348346) (lf 15772467302) (lf 12953460881))) (node (node (lf 110511187370117) (lf 918844288368394372) (lf 3244363) (lf 110511187370117)) (node (lf 972861642219094152) (lf 51132995510293) (lf 10201096216) (lf 972861642219094152)) (node (lf 10920940892388331929608) (lf 130857454854310) (lf 983092) (lf 10920940892388331929608)) (node (lf 1396149973036711958) (lf 3227907) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 29139004497941) (lf 1646665) (lf 3342685) (lf 29139004497941)) (node (lf 10551960982613777399822) (lf 999917878962077846) (lf 13087506460) (lf 10551960982613777399822)) (node (lf 4094042157) (lf 876643) (lf 117660629778496) (lf 4094042157)) (node (lf 35738221977629) (lf 3211543) (lf 35738221977629) (lf 35738221977629)))) (node (node (node (lf 13221568645) (lf 12953575607) (lf 3391789) (lf 13221568645)) (node (lf 47832447049751) (lf 6241787981) (lf 3506553) (lf 47832447049751)) (node (lf 29139809902597) (lf 14832853149) (lf 426019) (lf 29139809902597)) (node (lf 1450033) (lf 129757943038128) (lf 13422755912) (lf 1450033))) (node (node (lf 40133852209159) (lf 581699) (lf 3375425) (lf 40133852209159)) (node (lf 118209782210711) (lf 1712209) (lf 9664364560) (lf 118209782210711)) (node (lf 88859811084653856798556166) (lf 1827033) (lf 11275165736) (lf 88859811084653856798556166)) (node (lf 3691405331) (lf 8389369917) (lf 1015915) (lf 3691405331))) (node (node (lf 9887797121271134789636) (lf 56630687899719) (lf 3375445) (lf 9887797121271134789636)) (node (lf 120409073885339) (lf 12544200348022960848916) (lf 117657945423896) (lf 120409073885339)) (node (lf 1044931881915957412) (lf 66527500755017) (lf 13087719478) (lf 1044931881915957412)) (node (lf 104465886920854) (lf 3326211) (lf 104465886920854) (lf 104465886920854))) (node (node (lf 46731190509573) (lf 12101532530700077023240) (lf 3514795) (lf 46731190509573)) (node (lf 1302681) (lf 119311441666201) (lf 126454307012636) (lf 1302681)) (node (lf 90673421238059478307602444) (lf 1941613) (lf 12885884992) (lf 90673421238059478307602444)) (node (lf 68723570810909) (lf 3490073) (lf 68723570810909) (lf 68723570810909))))) (node (node (node (node (lf 1106053) (lf 1564735) (lf 3522845) (lf 1106053)) (node (lf 17044108140563) (lf 8560262142083443769480) (lf 3359079) (lf 17044108140563)) (node (lf 1286289) (lf 6376087635) (lf 10603626526) (lf 1286289)) (node (lf 8707709976289488437388) (lf 1957999) (lf 14362894422) (lf 8707709976289488437388))) (node (node (lf 2617434119) (lf 12819292335) (lf 3391797) (lf 2617434119)) (node (lf 118207768879251) (lf 15906480325) (lf 3342715) (lf 118207768879251)) (node (lf 11611185285) (lf 52232641437727) (lf 983075) (lf 11611185285)) (node (lf 26941055115281) (lf 811059) (lf 983124) (lf 26941055115281))) (node (node (lf 40134926016521) (lf 1613893) (lf 3178821) (lf 40134926016521)) (node (lf 1261021641035644936) (lf 14027432137) (lf 85772107743256) (lf 1261021641035644936)) (node (lf 1035923583082487942) (lf 57731273252903) (lf 548916) (lf 1035923583082487942)) (node (lf 33538661720085) (lf 15973728446) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 84672462880915) (lf 118211393167559) (lf 3359063) (lf 84672462880915)) (node (lf 10478020865789331144716) (lf 1540282755446358038) (lf 10201563160) (lf 10478020865789331144716)) (node (lf 483373) (lf 15638257833) (lf 12214689846) (lf 483373)) (node (lf 8254890043) (lf 3178761) (lf 8254890043) (lf 8254890043)))) (node (node (node (lf 106662426886276) (lf 35738356146207) (lf 3211559) (lf 106662426886276)) (node (lf 47830836387863) (lf 745551) (lf 3342703) (lf 47830836387863)) (node (lf 1581201) (lf 1810525) (lf 109961766567966) (lf 1581201)) (node (lf 7449468967) (lf 1958095) (lf 1597560) (lf 7449468967))) (node (node (lf 13355786375) (lf 4362592317) (lf 3359031) (lf 13355786375)) (node (lf 118207768879239) (lf 6375989319) (lf 3539325) (lf 118207768879239)) (node (lf 56628003282983) (lf 14967038159) (lf 105564391079976) (lf 56628003282983)) (node (lf 12953460909) (lf 8389615707) (lf 14362280022) (lf 12953460909))) (node (node (lf 110511187370119) (lf 13758963909) (lf 3490121) (lf 110511187370119)) (node (lf 153933305774088) (lf 5839167571) (lf 10200973336) (lf 153933305774088)) (node (lf 26940786647049) (lf 13208337187768711561254) (lf 14362001460) (lf 26940786647049)) (node (lf 1387141674136010772) (lf 3162371) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 46731190509587) (lf 7896134315035445444742) (lf 3178845) (lf 46731190509587)) (node (lf 17044242358287) (lf 999917878962077846) (lf 10469408796) (lf 17044242358287)) (node (lf 128655344124076) (lf 15638012073) (lf 13087801408) (lf 128655344124076)) (node (lf 68723570860085) (lf 3522833) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 4630683653) (lf 106115691405495) (lf 3162411) (lf 4630683653)) (node (lf 47830836371475) (lf 1794255) (lf 3375481) (lf 47830836371475)) (node (lf 811043) (lf 51132995575837) (lf 10604077086) (lf 811043)) (node (lf 91277957943850287122137102) (lf 130857723297968) (lf 117661166649416) (lf 91277957943850287122137102))) (node (node (lf 1122313) (lf 106115624304816) (lf 3178813) (lf 1122313)) (node (lf 118209782145171) (lf 14027448519) (lf 92368640737296) (lf 118209782145171)) (node (lf 56628540203047) (lf 1826975) (lf 11274977320) (lf 56628540203047)) (node (lf 3691421747) (lf 8389615709) (lf 15436021862) (lf 3691421747))) (node (node (lf 110512261111941) (lf 1630279) (lf 3260747) (lf 110512261111941)) (node (lf 10404369013426501156891) (lf 1531274456545771588) (lf 13087473688) (lf 10404369013426501156891)) (node (lf 10920940892388331913224) (lf 127558852591782) (lf 1015860) (lf 10920940892388331913224)) (node (lf 1396146124410372118) (lf 3252619) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 46731190542357) (lf 40136939708425) (lf 3211615) (lf 46731190542357)) (node (lf 10671595673) (lf 122060220711062) (lf 109961632350236) (lf 10671595673)) (node (lf 4094009381) (lf 1007723) (lf 126456722931776) (lf 4094009381)) (node (lf 68723839311925) (lf 3277079) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 13221601413) (lf 12953575599) (lf 3522861) (lf 13221601413)) (node (lf 47832446984199) (lf 6241755205) (lf 3539321) (lf 47832446984199)) (node (lf 10773096719422698307588) (lf 14832738461) (lf 12214255651) (lf 10773096719422698307588)) (node (lf 35737416622121) (lf 1007715) (lf 13422788680) (lf 35737416622121))) (node (node (lf 22541666164741) (lf 680003) (lf 3408193) (lf 22541666164741)) (node (lf 118209782145159) (lf 14027448521) (lf 117657408552976) (lf 118209782145159)) (node (lf 88859811120685952352403462) (lf 122060556402896) (lf 11275272232) (lf 88859811120685952352403462)) (node (lf 92484965266054652776169490) (lf 14020088513050138345532) (lf 1925244) (lf 92484965266054652776169490))) (node (node (lf 9961593105863934074886) (lf 47833655336967) (lf 3391829) (lf 9961593105863934074886)) (node (lf 120409073868947) (lf 1531274456545656852) (lf 126454038577176) (lf 120409073868947)) (node (lf 1044928033423917192) (lf 66527500754985) (lf 109963377180726) (lf 1044928033423917192)) (node (lf 12752183462) (lf 3350935) (lf 12752183462) (lf 12752183462))) (node (node (lf 46732801187861) (lf 12101532530700077006856) (lf 3162467) (lf 46732801187861)) (node (lf 1302673) (lf 14564270233) (lf 10469859356) (lf 1302673)) (node (lf 11879686309) (lf 1639370194860736556) (lf 12885917760) (lf 11879686309)) (node (lf 68723570745373) (lf 3522841) (lf 68723570745373) (lf 68723570745373))))) (node (node (node (node (lf 1597573) (lf 35738356244535) (lf 3522847) (lf 1597573)) (node (lf 30238247673875) (lf 8560262142083443753096) (lf 3539303) (lf 30238247673875)) (node (lf 1581213) (lf 8255168603) (lf 100066161770526) (lf 1581213)) (node (lf 3288719399) (lf 1648378493627318350) (lf 15436636262) (lf 3288719399))) (node (node (lf 4764917767) (lf 12819292319) (lf 3424565) (lf 4764917767)) (node (lf 100615985504407) (lf 13758931085) (lf 3391869) (lf 100615985504407)) (node (lf 94569275629700) (lf 1576312102422429726) (lf 1015843) (lf 94569275629700)) (node (lf 35737416572945) (lf 679987) (lf 1015892) (lf 35737416572945))) (node (node (lf 40134926082057) (lf 46734412161093) (lf 3260741) (lf 40134926082057)) (node (lf 153933305790484) (lf 1712333) (lf 86871619387416) (lf 153933305790484)) (node (lf 1035927981531652230) (lf 56631493189671) (lf 1597492) (lf 1035927981531652230)) (node (lf 1387141674136125476) (lf 8389599297) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 1220629) (lf 127007486189767) (lf 3408215) (lf 1220629)) (node (lf 10478164998020038606868) (lf 1540278906820018198) (lf 86871887822876) (lf 10478164998020038606868)) (node (lf 876603) (lf 15638257865) (lf 12214796342) (lf 876603)) (node (lf 4228341787) (lf 3178765) (lf 4228341787) (lf 4228341787)))) (node (node (node (lf 2483101701) (lf 34638576148511) (lf 3227943) (lf 2483101701)) (node (lf 30238247673863) (lf 12175328519692063703106) (lf 3359091) (lf 30238247673863)) (node (lf 303139) (lf 68725718605909) (lf 10603888670) (lf 303139)) (node (lf 4228243471) (lf 1958063) (lf 1015875) (lf 4228243471))) (node (node (lf 11208417415) (lf 4362575921) (lf 3408183) (lf 11208417415)) (node (lf 118209782161559) (lf 5302181903) (lf 3383707) (lf 118209782161559)) (node (lf 30239321546759) (lf 1827031) (lf 11274838056) (lf 30239321546759)) (node (lf 11879686289) (lf 8389615675) (lf 14362312790) (lf 11879686289))) (node (node (lf 110512261111943) (lf 112713432342661) (lf 3162443) (lf 110512261111943)) (node (lf 10268893321) (lf 6107603027) (lf 100065759117336) (lf 10268893321)) (node (lf 10920940892388331929636) (lf 13208364209916567142438) (lf 15435874356) (lf 10920940892388331929636)) (node (lf 1499191) (lf 3187075) (lf 1499191) (lf 1499191))) (node (node (lf 46732801122323) (lf 8486430125394151096454) (lf 3244381) (lf 46732801122323)) (node (lf 52228882915351) (lf 122060287959190) (lf 100066027552796) (lf 52228882915351)) (node (lf 1417261) (lf 893035) (lf 109964048269376) (lf 1417261)) (node (lf 68723570860061) (lf 3490067) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 4630814725) (lf 12953575611) (lf 3244331) (lf 4630814725)) (node (lf 47832446984211) (lf 1053962173398220994) (lf 3408249) (lf 47832446984211)) (node (lf 1351717) (lf 68725718556701) (lf 10604183582) (lf 1351717)) (node (lf 11879702695) (lf 130857723101360) (lf 126457259802696) (lf 11879702695))) (node (node (lf 13745036271623) (lf 1597507) (lf 3244351) (lf 13745036271623)) (node (lf 100615985488007) (lf 14966972615) (lf 9664102416) (lf 100615985488007)) (node (lf 56628540137479) (lf 14967070935) (lf 117659019165736) (lf 56628540137479)) (node (lf 3959857203) (lf 8389615677) (lf 15436054630) (lf 3959857203))) (node (node (lf 110512261243017) (lf 47834058006599) (lf 3293515) (lf 110512261243017)) (node (lf 10404369013426366930962) (lf 1531274456545771540) (lf 109961363914776) (lf 10404369013426366930962)) (node (lf 97318121824421) (lf 130857387475110) (lf 105565330604086) (lf 97318121824421)) (node (lf 1396149973036613654) (lf 3260675) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 46730922074117) (lf 12101532530700077023300) (lf 3318163) (lf 46730922074117)) (node (lf 12953313437) (lf 14564384969) (lf 10469670940) (lf 12953313437)) (node (lf 3020201997) (lf 1941739) (lf 12885778496) (lf 3020201997)) (node (lf 33538661785629) (lf 3375385) (lf 33538661785629) (lf 33538661785629)))) (node (node (node (lf 13221798021) (lf 12953575583) (lf 3522863) (lf 13221798021)) (node (lf 84022336846697872777953286) (lf 7315497029) (lf 3187075) (lf 84022336846697872777953286)) (node (lf 10773132750418740527108) (lf 121510666272924) (lf 12885426211) (lf 10773132750418740527108)) (node (lf 26941189333009) (lf 1007699) (lf 14362001492) (lf 26941189333009))) (node (node (lf 40133852209157) (lf 811075) (lf 3506497) (lf 40133852209157)) (node (lf 6715326495144419672198) (lf 14027448521) (lf 15771762704) (lf 6715326495144419672198)) (node (lf 100616656707719) (lf 13060772241828601151522) (lf 11275305000) (lf 100616656707719)) (node (lf 33538661834789) (lf 1949918) (lf 1015928) (lf 33538661834789))) (node (node (lf 10035389090457605750796) (lf 56630687948871) (lf 3424597) (lf 10035389090457605750796)) (node (lf 981886983952629915) (lf 1761367) (lf 10201423896) (lf 981886983952629915)) (node (lf 1044931881915957384) (lf 57731273269289) (lf 12214501430) (lf 1044931881915957384)) (node (lf 12752183446) (lf 3416479) (lf 12752183446) (lf 12752183446))) (node (node (lf 46732801122309) (lf 8560262142083443769540) (lf 3228003) (lf 46732801122309)) (node (lf 1581215) (lf 119311374549144) (lf 10469965852) (lf 1581215)) (node (lf 15906250925) (lf 1941709) (lf 13423370312) (lf 15906250925)) (node (lf 95509714830349899919622172) (lf 3244315) (lf 95509714830349899919622172) (lf 95509714830349899919622172))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb921d9c3750765 0x8740b645c1859a 0x11941744217842e 0x170e06583f707c6) (w 0x6d42e2c0790391 0x172625784648b8f 0xfdc216c4af0859 0x1e40da80c703a6)) (q (w 0x129e25484a68b97 0xfda2e6c093018d 0xe9c17245cf8b92 0x17460da81d285cb) (w 0xb3416b45d38136 0xcb413282ec8bab 0x176603981c88baf 0x14622edc3a703e6))) (q (q (w 0x116a2eec57d01fe 0x15ea232c465095e 0x12a421e45df81fe 0xf8c24783a8887b) (w 0x109e24c842687c7 0x744247c42d0845 0x178e11381de8bc3 0x10922f2c4a908b9)) (q (w 0x155a21ec231087a 0x126422f45e78bc6 0x17ae17e856e8bd3 0xce4179c26b05e5) (w 0xfce1f9809e8bdb 0x74221dc42d0875 0x72a0c5c18f0316 0x11dc22b418f836a)))) (q (q (q (w 0x17be0b4828f0832 0x63a2f8c1b10469 0x12a424b45e18bc2 0x6d42f045f3884a) (w 0x17d625484248bc3 0x10a22c6c58d0019 0x17e623085f788f6 0x11822fdc22102d9)) (q (w 0x42c2a1446188f6 0x17fe08585728bfb 0x180616c85e5092d 0xbb2179c32905e5) (w 0x12bc24246038662 0x12be1d382d8890b 0x3220cc41902d1 0x6c40af450b8a16))) (q (q (w 0x109c255460586da 0x181e1d381c8884f 0xc20b849307a5 0x182e0da81d08c13) (w 0x11a21edc3dd07b5 0x11a621883dd88f6 0x18361e784450495 0xe4a307c28f089e)) (q (w 0x752308c39902fe 0xad41cc446988d2 0x113623d844c856b 0x13b21fec3e107f9) (w 0x17a4255461380ea 0xf541e980028957 0x6640cb823487a7 0x72c1d382d6832f))))) (q (q (q (q (w 0xf561f084128333 0xf84219441382a6 0x17a603c818e8867 0x5a21f0c3e10855) (w 0x105c0b4442b8c12 0x114e229828e882f 0x109621284a907f1 0x184a304c0790395)) (q (w 0x17941fc461380f2 0xa30bc2d90c2b 0xb5a1e7c3cf079a 0xf321efc3df08ba) (w 0xb9a1e6c0030c1a 0x24c2e685cf8b9e 0x11a4173460d859a 0x185630a80c688d3))) (q (q (w 0x44c304461985ae 0x234283461b821e 0xfe01f80cc8c3b 0x72230fc1b503a9) (w 0xb9a2fbc3fb0bee 0x5ac10146218106 0x123c0e442018402 0xb9c1d183488407)) (q (w 0x189603a84ee8c47 0x1d4313c3170ba9 0x18ae18b82d68c53 0xf0a316c32905d5) (w 0x18c610d862f865e 0xbc617a833b05e1 0x18ce2e0846505ad 0xf0a31ac08d0a1d)))) (q (q (q (w 0x179c2844637866a 0xa1a2f3c083011a 0x119417346398592 0xb3412d85d508cb) (w 0x12ae25583bc8bab 0xe6231dc08303c1 0x165a31ec2c906d2 0xe522cbc36106ba)) (q (w 0xe2c1ab463f86c6 0xf6e1ed800286af 0xe6a320c32f05d9 0x39a321c2c906d2) (w 0x119c20182e301de 0x117422f84a90932 0x3be11285fa81cf 0x1102112c32f05dd))) (q (q (w 0xd9c14244038886 0x1f431544418592 0x117e166863288bb 0x101a24cc25b05c5) (w 0xf1c28c44078886 0x18ce10283c28bf7 0x191628c809b0ad1 0x191e0b682230785)) (q (w 0x9ba138c24304e1 0x90c136426f8486 0x94e120825284db 0xdf22ebc2f70bad) (w 0x44409c436f86de 0x4f6088813c8273 0x6f209dc1110275 0x8e412541bd8226)))))) (q (q (q (q (q (w 0x98e11d82628497 0xe1a1bec3710711 0xdcc19f438786e2 0x476087811c867f) (w 0x17b208fc10f023d 0x24c2f340b98172 0xf661ec80028713 0xa1e8c3d10005)) (q (w 0xfbc031400387ae 0x5a620a816880c7 0x5ea1ebc41b02f5 0x107c0ca417b883a) (w 0x6f621081bc832b 0xa3a1f7c44f051d 0x1154147441588a2 0x107622b828e8837))) (q (q (w 0xcfa147c459051d 0x120c19f441f88fe 0x113e240833e8843 0xea219fc47d067d) (w 0x12941d943a98922 0xece25183b288a3 0xea21ebc4a907ad 0x11ec1fd43a98952)) (q (w 0x18e23d806287f7 0xfb2202c4430809 0x110c0bd43ed8886 0x656221819482f7) (w 0xfba0b4c49f02d1 0x127c19f43ef893e 0x110e2508488867f 0x10521e8c4a107a1)))) (q (q (q (w 0x124c20444158942 0x103e249840e8813 0x111a20fc493083d 0x122c00144478916) (w 0x106e245841a8007 0x10721ecc47707b1 0x10e4200441d88ee 0x906120800c8803)) (q (w 0x3221cc5890019 0x90c0064237846e 0xa4e149800c8487 0x3222ac5310019) (w 0x160c00644578afe 0x11de2b6800c88b3 0x3223dc5910019 0x156c006447d8b0a))) (q (q (w 0x12062c3800c88ff 0x32241c4d50019 0x13cc00644898a8e 0x2e0058296801b) (w 0xa5a003c007052d 0x45421040098012 0x108608a844e852f 0x107a19fc115067d)) (q (w 0x10ec118441f822a 0x140221dc20b0ba6 0x10aa227c1f303ea 0x1632245c1b9036e) (w 0x16e400380090016 0xb2412882868923 0x28c2c6449386d2 0x5041aa449f8156))))) (q (q (q (q (w 0x117407385d486ab 0x96c166807d03f6 0xb1c1c940e7862e 0xccc00444a186fe) (w 0x17cc0e444a38656 0x12a607781de894b 0x135603e86010755 0x13ce164836d0509)) (q (w 0x14c619982c10679 0x174a21dc1f30875 0x82c101c1b50406 0x179425781c88a8f) (w 0x4cc215455b8bea 0x21c1e94133825a 0x6ee0dd81d28adb 0x87c2834087810e))) (q (q (w 0x214063457f8436 0xe9c0e9408580d6 0x179421682d70b07 0x22c06383f907ee) (w 0x161e098834c8b0b 0x11da034c06907b1 0x162600380090016 0xb5a097c12f03a9)) (q (w 0x23c2b64591861a 0x15b604581d2811f 0x3322f3c0270699 0x179a01ec03d00ee) (w 0xff424e45e7804a 0x17ce1d580cb0bdb 0x3ca300c38b0731 0x86c11a464981ae)))) (q (q (q (w 0x192e1c583c4846b 0x332326c04704f5 0x113424d464f808e 0x16262bc85888ca3) (w 0x90a329c12903c5 0x68c20c46558016 0x2423e419d833a 0x68e2d5800b000e)) (q (w 0x9a432bc38b06a1 0x196e16782d48cb3 0xf0232ec2170785 0x196232fc1ad042e) (w 0x9a4142465986ce 0x10cc243426986ce 0x198611483c2890f 0xefa331c0750b09))) (q (q (w 0x9ac32a466586f2 0x2f4176465584ca 0x22c28842ed84d6 0x22c10581d28ccf) (w 0x82409a81d08cd3 0x23c09b81d48cd7 0x23e20c841707b2 0xef209bc2b704e1)) (q (w 0xe2c32f466d873e 0x19be1bf839a8cbf 0x14e6299835b0a71 0x512338c25b05d1) (w 0x10242294145805e 0x19d607783c28ce7 0x188e2e484850c45 0xcf233bc2c90735))))))) (q (q (q (q (q (q (w 0xb5a15ec32d057a 0xb9a182c301060a 0x10b424a46798126 0x19f608584d28cf7) (w 0xeaa33fc5f90391 0x1a0e2e48681892a 0x1a1616482f70679 0x99e1c8826706a1)) (q (w 0xf121a8c38b077d 0x1a261c686878666 0xeaa345c07d0391 0x6d42b646518ca2) (w 0xbac01882ee8d1b 0x8f403c82d88063 0x6d40e4468f8472 0x1a4e1b083aa8d23))) (q (q (w 0xa06161824d0501 0x22161c617018d 0xcf2179c5d705e6 0xe2c1c94617865e) (w 0x1a5e02984928d2b 0x2b4135828105e5 0x19fc16c40ad809a 0x19f2135c239047a)) (q (w 0xedc1f1428180f2 0xa0416c826b08b6 0x8f42c783c70ad6 0x15640da823f0472) (w 0xc2a135c5810a8a 0x9ac2c542818656 0xafe15f839884d7 0x42c2b583c70b1d)))) (q (q (q (w 0x1a0c17342f38b16 0x156624b83aa88b7 0x8f611e823b08b5 0x19da22dc1a70461) (w 0x78a2c0c3810356 0x2c22c41e3844e 0x162e2d18009000e 0x75410380610855)) (q (w 0x9c2215c1d10cd6 0x9fc14382b9005a 0xd340c68138805b 0x1fc1ed41398692) (w 0x2c241418d80de 0xa1e27080070012 0xd52245c48b0391 0x4bc08e435586ca))) (q (q (w 0x105c1ec8409013a 0xa4173412f8832 0x125421985c903aa 0xeaa014c09d093a) (w 0x1492204c0c70bda 0x17b406645a3878e 0x19ae085851e8bdb 0x17942ac467d878e)) (q (w 0x1a0234cc2d70ab3 0x19ec0ea4681885a 0xbec056469b8756 0x1cc08384e8815b) (w 0xafe1c682be85f7 0x1492091c12302c1 0xed416b44e98cfa 0x108c21483e308c2))))) (q (q (q (q (w 0x13a426480790c36 0x4540898521059a 0xb5a089c5270a36 0x168c29341158bf2) (w 0x148a290c66b09d3 0x1782089c1130c5e 0x81410d851d05f6 0x44c28d810f0222)) (q (w 0x13a428f85210992 0x44617984d2821f 0x107a089c23f0841 0x8fc14b42f3847e) (w 0x8fe11f833e852f 0x1a5a17dc68f0221 0xbdc15e433f85fa 0x43c0388068857b))) (q (q (w 0x1c62cb853880d3 0xe4420fc333077d 0xeac2ad84968843 0x129625283aa8993) (w 0xd221e6c10f0799 0x11d419344d384b6 0x96c17344e9882a 0xa3c18782d48a37)) (q (w 0xf3c1f880808a3b 0x5c408f4081821e 0xfc634185c082e3 0x28228fc21f0c6d) (w 0x2860e981d1004a 0x1712131c44b04c5 0x43c099444b836e 0xf3e08783ce8267)))) (q (q (q (w 0xf42001c10f0005 0x43c1ed43d1821e 0xf4e08783d287b7 0x10621ecc10f07b1) (w 0x43c20b4419821e 0x5a60878168882f 0x672290c10f0bdd 0x43c047419d821e)) (q (w 0x10ae087842a811f 0x632245c10f0915 0x43c097418d821e 0x17602e80f2821f) (w 0x10641ff81930c91 0xf92097c3d907a6 0xf642054193879e 0xf6c14743e5823a))) (q (q (w 0x149605a82ee8a47 0xd02293c07309ed 0x63414b4125824a 0xfca29cc25b04ba) (w 0x18404043f387a2 0x168e0f9868a8103 0x1b42e2c2470a45 0xb3431382d500f6)) (q (w 0x74a036c25d04ae 0x6622f0c1b50126 0x127424b83e10bca 0xd4e1b183528333) (w 0x182a179c2f308a5 0x1e406445ef8262 0x8cc1bc83c08bf3 0x7740a281de8c37)))))) (q (q (q (q (q (w 0x98e1ed8262828b 0x19260ea83a70cf1 0x19e2119c2330781 0x127421980930b06) (w 0x19922c1c4950b92 0xf1c2de4665865e 0x16e430d85798af2 0x1260c980488b7b)) (q (w 0xbd20c9c2270c6d 0x11c0aa40bb8176 0x186e099814e85eb 0x156a28dc5c90a35) (w 0xde431f463780f2 0x16aa31fc5bd06ee 0x10c332827b04b6 0x19442cc82bb097e))) (q (q (w 0x18fc2d982c90596 0xde41ca839706b2 0x13842dc85bd06ee 0xde60db81c686ef) (w 0xf6a1cac0790991 0x192225fc0890122 0x8604980230042 0x16e2011c1e701a9)) (q (w 0x15c27940d58af2 0xddc08580d483cf 0xf54329814e81ab 0x28400183f486ef) (w 0x13260c385208143 0xe601c80910191 0xb52270c08d0811 0xc0432d4579879a)))) (q (q (q (w 0x1666224828f0496 0xdd40b381bd07c5 0x1124125851c82cf 0x147618183e2837b) (w 0x106e20d84710631 0x12fc18284730631 0x12542e482e705c6 0xb5c16c829d0472)) (q (w 0x16ae24b85e5059a 0xf122d9c28d0631 0x89e1c58335044e 0x4f20b3c37302cd) (w 0x16e60a88155030e 0x16f618d831d0b11 0x16ac23682ad07dd 0xb6414e83050632))) (q (q (w 0x125c2f282cd05ae 0x54c0b1813c8b57 0x4f62dc8171023e 0x59c32682ab051d) (w 0x8e425f8003079a 0x5c617080890126 0xf8a170c1050985 0x102c09e43b38766)) (q (w 0x4f61e883d9081a 0x12fe00882750799 0x9d4307463f819a 0xb9c06482ad0022) (w 0xa742e083050c93 0x194616682d705b2 0x18fa329c5e30a09 0x22431fc49d07fa))))) (q (q (q (q (w 0xb8c11d83f10122 0xb6414e84950b92 0x125c2f282cd05ae 0xf1c2aa423b8756) (w 0x1e4332c5430cb7 0x141233ec23b0cd7 0x23411d80790a3e 0x192211dc67d07e2)) (q (w 0xe42e4855102e2 0x6e41f141718472 0x194425f837506e6 0xf3225fc2e70192) (w 0x8e401c80890c9e 0xe42e48171097e 0xb6414e8239060a 0x12741fe82cd05ae))) (q (q (w 0x113424a84970bca 0x5c611d83ab0936 0x5c211dc0790aa9 0x41c30944bf8cd6) (w 0xf40b884bf0a3f 0xf61d5849d07fa 0x20c04985e30a55 0xff427085030ca2)) (q (w 0x14bc24a85c9093a 0xf429480790a76 0x5c61d584970bca 0x9fa25fc0ff0a05) (w 0x3fc26345038592 0x14be07d84e6898f 0x148a324c3c70a85 0x13b2335c24904ae)))) (q (q (q (w 0x42c332467d820e 0x16ea332c171099a 0x4b4290468b878e 0x7941f1452184be) (w 0x1a5e10d81de8d1f 0x1ec18883150a45 0x148e07d851880f7 0x1a761ba837307c5)) (q (w 0x1392297c1030a5d 0x42c272469f8a46 0x67e0cf84168d43 0x1a8e08c81730399) (w 0xf8a352c10309e1 0x5409e46a78a72 0xb241b4827e827b 0x17f426646a985fa))) (q (q (w 0x9d412d85b88d57 0x1abe02f80488d5b 0x16e20ffc31103fd 0x54420b8521081e) (w 0x14861b18656881f 0x96c335830f0b6e 0x44412a829d079a 0x125c2f282d705b2)) (q (w 0x12542e482e3004e 0x195e1f882cd0756 0x2540e483bb0d3d 0x10d40ff469f8372) (w 0x61c1178169081e 0x5540db83bb0d46 0x440e581cd02a2 0xa7408886570236)))))))) (q (q (q (q (q (q (q (w 0x1724171869f004e 0x179416b82d9092a 0xf541f082cd092e 0x5a61f883ab093a) (w 0x159434b868b0aed 0x5a61f8808302d2 0xfbc22382570495 0xa7418c846d08e2)) (q (w 0x95c12d82f283ff 0x111412f823e85e7 0xf8c179824b0c1e 0x7fe14e81ff0772) (w 0x95c179841d0765 0x5c40b48664847f 0x105c106823082d3 0x4441ec83d3033a))) (q (q (w 0xece0818500841b 0xf1c1f7c07d09ca 0xf8c1da83c8881f 0x70c25982cd0a72) (w 0xf8c12f8112883b 0xb3418983b5037a 0x3be06a80ee876b 0x10741dac3b50791)) (q (w 0x125c2f284950386 0x1fc03783d90756 0x10d6088818d0966 0x1116189830f08a5) (w 0x12cc1e982570792 0x111e037807f031a 0x15d42b785eb0881 0xdde1bb821b09a2)))) (q (q (q (w 0x158a0cfc1a5033d 0x53c1bb812906ae 0x16e401a8049033e 0xf2418981bd04be) (w 0x125c2f282cd036e 0x63425983d304aa 0x1bc03f83d1081a 0x12741ea8435088e)) (q (w 0x111c1da81110756 0xeac24b85e5092a 0x12cc03f806f07b2 0x15da0dec111031a) (w 0x40626f84fd0202 0x20c03e840f037a 0xd5c2db41bd804e 0x6740a98129078e))) (q (q (w 0x91c22983e30762 0x95c12d82750a72 0x12741ea8495059a 0x97e0e182550756) (w 0x97c27286a90b39 0x1bc1ec83d304aa 0x914088802700fe 0x125c2f281bd05aa)) (q (w 0x97e1e382cd0756 0x7040ce83d70419 0x70608883d9036e 0x8bc0f881eb0c35) (w 0xa8413181c1038e 0x1ab41e68289053e 0xf841ea840304be 0xf4420683f3093a))))) (q (q (q (q (w 0x444037807f004e 0x125c2f281bd05aa 0xf1c2dd82cd0756 0xfc424a85c905c6) (w 0xf220e0c2cd0756 0x91c22983e3075a 0x70c16682570a72 0xd2c0c8812e8387)) (q (w 0xebc1ce84170266 0x127420383c9077a 0xf4c1f98485094e 0x98c14f828b0202) (w 0x179416a83cd0512 0x4441f88027092e 0xeac24a85c905c6 0x7140e1812f859a))) (q (q (w 0x1fc03783d30232 0x444013818d0966 0x172417181bd05aa 0x125c2f283f1092a) (w 0x70408082cd0756 0x7b4099420d80fa 0xa241318101025e 0x125c2f282d5079a)) (q (w 0xb8c08883f1004e 0xb341d584950b92 0x7e40bd425f8792 0xa8414f814f04be) (w 0xf4420686ad079a 0xb8c013849d07aa 0x4441f884950b92 0xeac24b85e505aa)))) (q (q (q (w 0x1220bdc3c9059a 0x97c0f68151033e 0x1ab408083d3025e 0xb5408883d1081a) (w 0xfc401384970bca 0xb3424a85c905c6 0xf241d5849d07aa 0x84c02e410182f6)) (q (w 0x5940b181a501ae 0xfcc203817b0202 0xf4c1ff83eb086e 0x1ab41e6828b0512) (w 0x12741ea83d1081a 0x12542e482e3004e 0x125c2f282d507e2 0x83408882cd0756))) (q (q (w 0x1fc013818d0966 0xb8c0de811100de 0xeac1f884950b92 0x17603e81c1059a) (w 0x67c0c3804902a1 0x35e08883d3082e 0x172080c1ed06f1 0x155402ec16902e2)) (q (w 0xabc079412f878e 0x76a03dc0e100f6 0x1aa42ae40e181de 0xd2c09480e1099e) (w 0xf34144826306fa 0xef41ce83ad00da 0x12cc24682550792 0xb54122811107b6)))))) (q (q (q (q (q (w 0x9d409e406d859a 0x1ec03640e184b6 0x58c0ba81790426 0x59c08f816f02ca) (w 0xf6400184370816 0x4c04083f307a6 0x101c03080830222 0x125c25385e5093a)) (q (w 0x17241718027090a 0xfc416683ab092a 0x1ee33e85428027 0x150c03d83170d41) (w 0xf6c25983c880f7 0x1ec16a801501e7 0x44401384970bca 0xeac24a85c905c6))) (q (q (w 0x47e1f88061059a 0x3a40fe81ef082d 0x124096805f01da 0x4441e98155029e) (w 0xebc0f783bc8093 0x5bc0fe806c80bf 0x17c08883d3082e 0x1b40b180d680db)) (q (w 0x98c08f804900be 0xa2414c829f0542 0xfcc00183cd02ce 0xb5400a80e10102) (w 0x20c088801300f6 0xfb420283d500c2 0x125c25385e5093a 0x17241718027090a)))) (q (q (q (w 0xfc416683ab092a 0x4bc02e816902e2 0x5614485b28027 0x53a024c6af02a5) (w 0x176088813301ae 0x1472024c1110091 0xb6414e866b0226 0xb340da869d05ae)) (q (w 0x52c13e405f84b6 0xc64103829b0c16 0x14e41f1830308a2 0xb4c23981b5059a) (w 0x53c095841680c3 0x71c11781f103d6 0x62c0ca406d836a 0x43c0ce82090256))) (q (q (w 0xf8c123866b0762 0x17c030853905aa 0x10cc12b825b070e 0x126c22684970bca) (w 0xf6416684950d3a 0xf842d183db091a 0x4640da83ab093a 0xb6414e83cc80c3)) (q (w 0x4c4215407b85ae 0xa2400a85788103 0x18403d808104c6 0xf1c2d1806d0232) (w 0x12741f083d50866 0x6d434e84970bca 0xf4c16683ab092a 0x1142030c3db08e6))))) (q (q (q (q (w 0x71c353830303ca 0x5c40888445083a 0x6d434e849d07c2 0x95c16683ab092a) (w 0x5cc0f2841680db 0x5540e383e30256 0x9d40e1811302a2 0x96c02f806d05aa)) (q (w 0x179424e83e107aa 0x12540da869d092e 0xf641e982cd0756 0x44403083db0966) (w 0x1a741da405f82e2 0x12cc1ec8495036a 0x179402f806107b6 0x5c408883ab092e))) (q (q (w 0x444079406d859a 0xd2c0c8810e8103 0x2041de839d075e 0xa7c13181310bde) (w 0x1b416a83cd0512 0x129c2198119038a 0x12540da869d090a 0x179402f807b00c2)) (q (w 0x2741d5849d092e 0xb340b88111012e 0xf8c02e811280db 0x3cc1db81ed03f2) (w 0x4441ec81b50d3a 0x18402f806d038e 0x27404b81710222 0x6d424e83e107aa)))) (q (q (q (w 0x17616683ab092a 0x17e03f811b031d 0xeac24e83e100ba 0x12542e482e30cca) (w 0xb3400983f10756 0x8fc34781c88027 0xb34179866b0372 0x130c078845a80bb)) (q (w 0x42407d85fb089e 0x172030c4e50206 0x1394354859d04ba 0x18417382550b76) (w 0x12741f084030222 0xa7418284950b92 0xb3416c824505ae 0x1761d584970bca))) (q (q (w 0x186123825d0cd5 0xa3c17380990319 0x1bc166824700c2 0x172036c3250646) (w 0x1760b8801307de 0x1312040c6a10af9 0x35e268809d820e 0x1760b8805d0101)) (q (w 0xf6a040c09905cd 0x25c03140e18372 0x754098826280c7 0x26c192806d05ce) (w 0x3a603781b5059a 0x17bc1a7819106f9 0xf8c29c81130262 0xa3414583070b32))))))) (q (q (q (q (q (q (w 0xb340da869d090a 0x25419340ed891a 0xa3c20a83db08ea 0xd3c0a5827a812b) (w 0x121422482970496 0x3c624d844d092a 0xd4a079c6a509a1 0x86c1e141138716)) (q (w 0x133c08184ee823f 0x117419080f3023e 0xeac1e384970bca 0x5c4009805d059a) (w 0xc9404f82e6825b 0xc14783f5055a 0x1fc08882cd031a 0xf6c078400380de))) (q (q (w 0x25404b82ab0562 0xee40ff83e305ce 0x63c18281c90626 0x11742e482d705b2) (w 0xf8402f84970bca 0xa424a869d093a 0x25616683ab036a 0x12204fc131069d)) (q (w 0x43c095860b0312 0xf9c0da811900b6 0x71a024c111079e 0xf8c1d780490772) (w 0xac413b809f052e 0x111415682ab0566 0xf5421982d30626 0x126c226848507da)))) (q (q (q (w 0x1a7424b85e508ba 0x1bc1e9818d092a 0xb340da8029012a 0x12741f0805f0222) (w 0x10cc07640498756 0x17c03783d90bca 0x2540c6849d07c2 0xb3424a81b50052)) (q (w 0xc9a02dc3ab092e 0x18cc0ca40ed88f2 0x4640a6814b021e 0x10cc1908111038e) (w 0xac415981b507c2 0x182c0c4814e81e3 0x7140fc84190256 0xa5c1f183af01e2))) (q (q (w 0xac4125827b013e 0x3b414482ad0556 0x12416a80e900b6 0x1bc0c683d90892) (w 0x4c0b88111012a 0x12142e483d50866 0x179402e849b089a 0x12741f0805f092e)) (q (w 0x6d401484950d3a 0x4e09682cd0756 0x20419340498aaa 0x1054307847504ba) (w 0x25c0dd40018002 0x176089854e80b7 0x15d202fc10b0af9 0x35410b40818216))))) (q (q (q (q (w 0x25e06a816c812b 0x12a2074c0d50c8d 0x35400340ed81aa 0x2606a8008800f) (w 0x128a005c0d50015 0x35432e40f181aa 0x46606a865e821f 0x19d2095c0d50ca9)) (q (w 0x354056412d81aa 0xf400986aa815b 0x42c26340138292 0x3560038488807b) (w 0x52402483c70025 0x1c005847e8027 0x4be005847a8093 0x1c00580090901))) (q (q (w 0x4c0b884ca8267 0x134403c8698827b 0x6d4014414b8a86 0x18e20a6c18d0053) (w 0x18820a7c05706da 0x15c27980d304aa 0x1f404e415385fa 0x2406a4155899a)) (q (w 0x147c0aa40d58016 0x55608582cd0d32 0x4840b1c3810681 0x10cc2e9416586d6) (w 0xb340a54167893a 0x29c2f1414b82aa 0x13c407a850882d3 0x150c2b7807d00da)))) (q (q (q (w 0x19c2b582cd02a6 0x12542f285c905aa 0x4c29682cd092e 0x1a641d581550296) (w 0x2c22a406d859a 0x1e426740f5800e 0x536166814c8297 0x4ba09cc5e70271)) (q (w 0x4ea097c0070012 0x88c04b413b868e 0x1e41f741538452 0x179416b83c70aaa) (w 0x1b416683ab092e 0x55617e81e680db 0x53a0b6c25d05cd 0x1f4266414f85fa))) (q (q (w 0xf120b8c613098a 0xdb433b4173870a 0xb34341867882eb 0x5ee083855682f3) (w 0x21403b802107b5 0x172404d85cd0196 0x127424a843307fa 0xf1c26840218756)) (q (w 0x61e1e38556810b 0x34a0c4c3c708ed 0x13a2069c05705fa 0xc04189828f0042) (w 0x860bc82ad00da 0xf6c1fe80370195 0xa3c03b806b093a 0xc9404684e10756)))))) (q (q (q (q (q (w 0x3e40828505096e 0xc4c18084cd0a8a 0x40c036831709da 0x1554036831709da) (w 0x5c00083d2806f 0xb640e481cd0372 0x16c01180628003 0x72c16c801707a6)) (q (w 0xb3401481b5029a 0x12741f084330936 0x8e20084970bca 0xb6202dc0930ca1) (w 0xc9c14e8479031a 0x11ba035c30109d2 0x1ac00a84730046 0x179416680290602))) (q (q (w 0x3fc2ab4015892e 0x41c28440238a0e 0x178c273406b81f2 0xb9c041802300d6) (w 0xab416684950b92 0x1b4180831309d2 0xe52011c3c70756 0x8c08882390776)) (q (w 0x332011c03700da 0xff42f282d90022 0xeac2d5849d092e 0xbec01b82cd00f2) (w 0x13941d584970bca 0x1942011c0370046 0x8f41fe85e50b92 0x23424e8497092a)))) (q (q (q (w 0x1ae01b80790756 0x954130835509b9 0xb34001809905ce 0x1724267813d0602) (w 0x418983ab092a 0xb34189844503ea 0x444192806d0602 0x125c2f2849d07c2)) (q (w 0x35c1d584950b92 0x139401b802300d6 0x141a000c02300d6 0xe2c2db402381fe) (w 0x6841188205078a 0x3940bb848b00b2 0xf4c1f483ff01b2 0x7341d280170692))) (q (q (w 0x17740f985a30896 0xac417380910112 0xbec16c84e9055a 0x10142f285c9090a) (w 0x125c24a840307c2 0xb3427283ab093a 0xdc03e83010642 0x1b40008315062e)) (q (w 0x16427084e480b3 0x1b4000807d062e 0x42c3524001806e 0x1402035c00100b3) (w 0x5b206cc103078e 0x92407040998132 0x26400182d90392 0x444192828f059a))))) (q (q (q (q (w 0x406c806a8007 0x1ac18b857c80d7 0x266000810b00da 0x148c19280030c1d) (w 0x17942e481cd002e 0x127424b849507c2 0x2640f984d50756 0x30c0888301059a)) (q (w 0xc5c01b807d0002 0x6036806b062a 0x9ac010805901ad 0xe1e38001039e) (w 0x1144206813b07c5 0x1fc037814d07a2 0x844107829d05b2 0x174c20d81d505ce))) (q (q (w 0xc00a83250136 0xa403683010026 0x73c13581b5059a 0x125c2f2849d0866) (w 0x41d584950b92 0x18c1f24003806e 0xb6400b80e303ee 0xc03e818f0392)) (q (w 0x125c24d83e10bca 0xa40da826b093a 0xdc00081cf0756 0x60368013059a) (w 0xefa001c09307e1 0x41c2a140158572 0xa631284ce8043 0x422f802102e1)))) (q (q (q (w 0x155c0468022806f 0x194a031c4cf0047 0x20c03184cd011a 0xc5c2aa4037806e) (w 0x8601b802109da 0x401080030999 0xe62010c65b0bfa 0x1ea01bc2c906da)) (q (w 0x13ba030c01700c2 0x15fc0ef406b82f6 0x1b604680830712 0x179422e80d700d6) (w 0x41f883ab092e 0x1392035c021059a 0xfc4035806300da 0x26c01e40638002))) (q (q (w 0x18c00184d107e2 0x1e427240038002 0xf60108003078e 0xe00183c709c9) (w 0xb8c01382fb0c7d 0xb5c14e84950b92 0x125c2f282cd05b2 0xc1f880890756)) (q (w 0xe0008021007a 0xb3402c855908b9 0xc02f80030042 0x96c1aa84fa807b) (w 0x40c27780d309ea 0x20c009853f04aa 0x16603e8067078e 0x1f402c809b0a5d))))))))) (q (q (q (q (q (q (q (q (w 0xeac24a85c905c6 0xf400083f1059a 0x73202cc0210006 0x7cc18881b900c2) (w 0x30c08883b30b46 0xf1c013849d07c2 0x179416682d905ae 0x3d2013c3ab092e)) (q (w 0x24024405f8012 0x172401382e28093 0xc00083f1092a 0xf41d582cd00b2) (w 0x7c41f240018042 0x85404b4003802e 0x9e12482788043 0x6c41b6802d006d))) (q (q (w 0x8610c8020806f 0x16c201ec2490b89 0xdc409481410696 0x1214172863b06e6) (w 0x125c24a83a90b92 0x202cc37306ea 0x20c0f140618aa2 0xeac34e849480c7)) (q (w 0x1a2c0004067836a 0x1ac08f857680d7 0x18403385650642 0xeaa035c001059a) (w 0x1594009853b00b2 0x4166806100ce 0x7ec255400180d6 0x18aa009c45d062e)))) (q (q (q (w 0xf7432840598c2a 0x10bc21885e507f6 0x19e33080e880c3 0xb52035c10b0af5) (w 0x6a431e406d88ca 0x9341a04089871e 0xccc248409986fe 0x40c27f40d38656)) (q (w 0x36615f827081af 0xc5c070c10709fd 0x396162839a81c7 0xa0a074c2050461) (w 0x172a07ac03504aa 0xe041cd413b8416 0x7240018608827b 0x234063400380f2))) (q (q (w 0xf611c803c829b 0x5160ee81970289 0x16320b6c4250191 0x6e403d404d809a) (w 0x2422b407b85f6 0x7320bbc00b000e 0x118402d4179884a 0x10a42e4869d07f6)) (q (w 0xb340da85c70846 0x16e03c81cf04d6 0xc2a026c0530099 0x6d42d1405381b6) (w 0x3a620180e881b7 0x99a04cc3690131 0x22c09d417b86ce 0x62e02180cc8277))))) (q (q (q (q (w 0xd320c6c02d0725 0x4242604191890e 0x132c03a84ea8213 0x137403a84fa832b) (w 0x6760db81c8832f 0x18720cfc1b50cd1 0x109434841a18126 0x4c434d41a5818e)) (q (w 0x9b20dbc1b506ba 0xb940e441bb856e 0xfe41fb85f50b92 0x59c1d541bd818e) (w 0x6de04981b682cf 0x70626080430b35 0x6420bcc1790199 0x64623481d50746))) (q (q (w 0x1a420e1c32b06a1 0x2340de41c580e6 0x12641d184d2838f 0x73619083850397) (w 0x160c311820502e5 0xba20e7c093092a 0x12540e785c90642 0xd6c2a441cf8126)) (q (w 0x12fc29641d58a9e 0xf44034803e83b7 0xbaa01fc40d0822 0xf02034c32f05ee) (w 0x8920f1c21b0716 0xeaa0f2c0af05f2 0x181c16b41e78bda 0x7be14f836e83d7)))) (q (q (q (w 0xc5c0e484270779 0x11720f8c1fb00fa 0x9ba0fbc07d0cfe 0x1040f340318062) (w 0x7fe195811e83fb 0x79a103c26505d5 0xbdc1034209808e 0x1040654207865a)) (q (w 0x83633d860a8197 0x83e05e80b50481 0xf120e2c1fb0389 0x44a108c5210376) (w 0xbaa019c5210066 0x1fc05041138486 0xb5a037c1b500de 0xd741d5407f85a2))) (q (q (w 0xbe405486028143 0x28c055847c8153 0x168c03e84ae8427 0x7da10ac5e50bea) (w 0x4c430f41f783f6 0x4c412d8190842f 0x86602385f28323 0x4a111c32905dd)) (q (w 0x7c2009c3a1074e 0x7c600981f7073e 0xe6a072c38301c9 0x1a114c37f06d6) (w 0x1222095c12b04ca 0x7f2117c0bd016a 0x41c26684b702e2 0x153a0fec10b021a)))))) (q (q (q (q (q (w 0x154c000835d03c6 0x50c10e83c0847b 0x8f402e80330716 0x154c000835d0a9e) (w 0xb14337405d8292 0x87611585fc8287 0x15320a1c3690285 0x7f211ec05d065e)) (q (w 0x7f62a9854f06ba 0x1504282808b0be5 0x8f41e2821b043e 0x19642a48361008e) (w 0x87426681fd0716 0x17602e854d0aa6 0x9b20fec0310c59 0x169a10ec5210066))) (q (q (w 0xa9c129423d878e 0x1cc27c401d803a 0x153211fc54d09b6 0x9262a585530002) (w 0x75a125c0730199 0x2bc1094257868a 0x8460198210815f 0xa0c8c35f0321)) (q (w 0x44403740038472 0x16741ad85b680df 0x15741ad85628223 0x8e611d84e48427) (w 0xb342fc80f505cd 0x119c1fc800106b2 0x8ee1c0867681eb 0x148209ec1ad0279)))) (q (q (q (w 0x2c00480070486 0x97e0da81f684bb 0x5ec12e837f0d29 0x5ee164800106b2) (w 0x5ea009c01303ed 0xd742db417b8386 0xeec30c42638a7e 0xb340b884ed00b6)) (q (w 0x18620b8c0930186 0xb340b8831700ea 0x65c02c41718126 0x41c0b8405989f6) (w 0xeec02d854282e3 0xf1c04982cd0c32 0x65c03c8542832f 0x150a0cbc3c702e2))) (q (q (w 0x1332079c0f304be 0x6c41cd837b0026 0x1374262835d0996 0xb241ac810b020e) (w 0x97c1e380f284bf 0x5ec1668001032e 0x1914186806c832f 0x3ec19e8255048a)) (q (w 0xb3417e8155029e 0x18cc0eb406d8592 0x75c1a2860c83af 0x1394049823900c2) (w 0x16dc1ae853f00da 0x5ec00081970b76 0xa020cbc32b04d6 0xfe406e85e50b22))))) (q (q (q (q (w 0x15402780c908fe 0x5941418097006a 0xb0a044c0890592 0x18a427740dd859a) (w 0x119c2ab85e5020e 0x15a416682e7078e 0x374122808883af 0xf1c2ab81070052)) (q (w 0xd6416681d704aa 0x158c1ae852b0ad2 0x30c0cb800102f6 0xa41e380228053) (w 0x61a011c1970ad2 0x65c2b4802304be 0x8e0bd82cd0002 0xa62ba835d0a59))) (q (q (w 0x6ac01483c704c5 0xf0c07783810cee 0xd6401181ff0656 0x4b2011c17b0002) (w 0xe34097824d02ca 0x3bc0ee4089877e 0x2640a1816502ae 0x224199812f049a)) (q (w 0x16dc1ae853f0046 0x3c2044c00102f6 0x53c0368137049a 0x1832036c2df02aa) (w 0xccc1e2820504ae 0x178206ec093071a 0x15542be805b045a 0x37409781430362)))) (q (q (q (w 0x139411c809300c2 0x14fc044856900da 0x16ec2c785b706ba 0x186011817b0002) (w 0xf1c1f085e90a85 0x214166867908d6 0x5641418255030e 0x93400083590362)) (q (w 0xa1a036c099022e 0xeec1ef4085857e 0x35402d807901ea 0x1c00480930482) (w 0xb3415f80490016 0x41ac81430046 0x50c04280610592 0x126011800106b2))) (q (q (w 0xf1c2c4838d083d 0x18403681b10046 0x14b2024c0490592 0x132c03083c702e2) (w 0x1372024c0490a56 0xf1c014810700b2 0xd7426e85630126 0x416680490292)) (q (w 0x15d2014c06102f6 0x18a427d83c7020e 0x2342e084670bca 0x18419083350a26) (w 0x4f42ba404982f6 0x137402483c7025a 0x5ec164800106b2 0x17a024c02900c2))))))) (q (q (q (q (q (q (w 0xe340d5817d0132 0xb241c086110cee 0xd741ac812d00b3 0x2c06081de80b7) (w 0x1b6199833501e2 0x2640a1815703b9 0xb2036c05b00da 0x9341bf83930676)) (q (w 0xccc077806d00be 0xd6416f805900b6 0xa4011817b0592 0xa6000804906ba) (w 0x42c079805b0aad 0xdfc0c6402d8186 0x17a02cc24d0093 0xadc2c4405b8666))) (q (q (w 0x16402d810b02aa 0xb7c1ae83c7005a 0xb240008359059a 0xbf4030802302f6) (w 0xf1c03040238052 0x5ec01480230102 0xa608c86008047 0x184416082c704b9)) (q (w 0xb61ac838b0386 0xb1c129801b02c1 0xe040b281210736 0xd6401680710356) (w 0x6c41e385748037 0x16dc09982c70452 0x84202cc071005b 0xf1c2b7405b8716)))) (q (q (q (w 0x5dc16382290362 0x16402fc35b0b3a 0xccc195805b00e2 0x6c16f812d01de) (w 0x202cc0010046 0x1c4016802300be 0xcac10e80230002 0xb601182df0666)) (q (w 0x4540c7405b877e 0x4cc1ad817680bf 0x13d41ad84fa80c3 0xf1c2a3851880db) (w 0x15f2040c07d089e 0x4036808103ee 0x14a040c1b5059a 0x2040ea40538636))) (q (q (w 0x16410980530103 0xb41a8838d00c2 0xe3c04b8153012a 0x4011801b00b6) (w 0x202029c02d0786 0xcf417f810301f6 0x6c402c821305be 0x1c402982c70452)) (q (w 0x8c000802d06a2 0x75403e805e80b7 0xa8c0368341022e 0xdfc02d830d063a) (w 0xb41a8821300a6 0x41ac82cd00b2 0xd7429a40018046 0x42b9402d8b42))))) (q (q (q (q (w 0x1762029c57b0ae2 0xb1c097405983f6 0x17e102858480b7 0x16fa018c03105d5) (w 0xb4401e40618002 0xf616e82d7059e 0x1b617c80a50449 0x154c2aa81e30c91)) (q (w 0x20632d855280e3 0x48a042c01d0309 0x42a5405580aa 0x1540ef822f0a9a) (w 0xd640ea85810042 0x14a404085430362 0x154c038854f06ba 0x8431882488043))) (q (q (w 0x150a010c0810a86 0x160400d40558102 0xcbc02a810f06b2 0x154c2a580010a9a) (w 0x1024045850480e3 0x1c4083861301fe 0x1542a5805d0a52 0x1aac01085410aa6)) (q (w 0x1a42010c0550456 0x6ea02ac07d03f6 0x1484019864b0c7a 0xce2d4838b0232) (w 0x198a02ec20d0755 0xa2038c59f062e 0x1582014c2c906ce 0x1444102821b00e2)))) (q (q (q (w 0x136c08384f901fe 0x1c62d7822b0bfe 0x41c27c80750b3d 0x20611585ff09b6) (w 0xfe42fa81c50041 0x22c08384f9018e 0x136c07f85110102 0x2062d7822b0bfe)) (q (w 0x79a01bc2c9006d 0x1041ae8089847e 0xda052c4db0a6e 0x68c09682a50676) (w 0xdb411a82bf0306 0x17fc05281b102ea 0x43425e81070456 0x2042b081ff0686))) (q (q (w 0xd6c0218088806f 0x136c08380370b2a 0x43425e822b0bfe 0x722019c0710066) (w 0x1f40da81f3087a 0x15cc1e385ae806f 0xccc0d140718066 0x22c20440818656)) (q (w 0x16bc03085a68113 0x3060f782dc814b 0xaf206ac32f0259 0x10412540dd863e) (w 0xa4414a80dc81df 0x84309852681bb 0x3ce000863481e3 0x9c2072c1ad01c9)))))) (q (q (q (q (q (w 0xa4416482830052 0x26412780050032 0x136a002c63106d2 0x12ea07ac4d90046) (w 0x407985350196 0x7fc344800681e7 0x1e40cc41158436 0x1600281148247)) (q (w 0x1a240d180010b15 0x9fa08ac21b03fe 0x2f405a820f0486 0x2c120827e816b) (w 0x2d4111812b0012 0xb241b482f7040e 0x26205ac005022a 0x2f61b480e5024e))) (q (q (w 0x4562d480010b41 0x32c25e41278052 0xca065c0f30a6e 0x126c1d5802d0046) (w 0x8e1a180cb07f6 0xac07a810d0c0a 0x20c05580b7005e 0x8c0d981428057)) (q (w 0x8c0d882288047 0xa4c05180b101ea 0x20c16481270056 0xdb407280ec8047) (w 0x2d43188023017a 0x18c42ca4005800a 0x1600285930002 0x74c0e8802500dd)))) (q (q (q (w 0xe443434023836a 0xb604986668057 0x3c427b81fb0349 0xbac00a8030805f) (w 0x2cc1774015865e 0xce31380608063 0x43a037c17f0249 0x1e40f340b18702)) (q (w 0x6c29980430042 0x429b832f021e 0x12d2059c53d0a6a 0x132a059c0b3021a) (w 0x4f2059c0b30216 0x224197810f06b2 0xb2400081950a6e 0x132c13980050a56))) (q (q (w 0x41c11581db0216 0x14b429a853d0166 0x2ce29e853f078e 0x7f2033c33900cd) (w 0x182205ac295066e 0x4400782d9074e 0x4617c80b4801f 0x80a05bc30901bd)) (q (w 0x166a05ec07d03f6 0x88c00340cb8c9e 0xbdc24980190132 0x7441d285868033) (w 0x127424a8433090a 0x5cc04f40998262 0x125404c8485040a 0x27e2fb80c68133))))) (q (q (q (q (w 0x37e2fa85e503d5 0x1184256866d05ad 0x512078c42907c2 0x7ec2b440f38be2) (w 0xb42b0412589de 0x24c0d2402d8342 0x49e03c818a8127 0x37a011c0790045)) (q (w 0x91c339412f80fa 0xb7400b811d059e 0x179403c812305ae 0x942e84017892e) (w 0x19c42d640258c16 0x42b0411d8b36 0x37c24b41318abe 0x11420984628267))) (q (q (w 0x12c05940338066 0x12e0ae80b2808b 0xe2c10e81190569 0x61208cc3630a42) (w 0x1a043464137835a 0x50e1b680b2827b 0x182040c32f0101 0x39c03041458c52)) (q (w 0x18605e806081cf 0x2ca007c077001d 0x6c405940778356 0x5261b580b2817b) (w 0x2ca0a7c3650165 0x15c05941538352 0x14602880b280af 0x2ca027c04f0165)))) (q (q (q (w 0x48405941418282 0x4fe09f80b28243 0x2ca0aac15b0165 0x20408940b382be) (w 0x120a089c2df0526 0x163404180af0432 0xb7c12182f108ae 0x2be1ac83690292)) (q (w 0xbe412180bf05e1 0x11ea057c113015e 0x320abc58d078e 0x116423d805501ee) (w 0x55c23b802108fe 0xeac24e83e1015e 0x2ea0abc58d06b2 0x2bc12181570662))) (q (q (w 0x55e17b8502815f 0x3dc23b415988ae 0x12940fd81f5001a 0x11fc22c81b500f2) (w 0xcc405480bb0906 0x142c121847b0042 0x2a62908480801b 0x9040ab845706b6)) (q (w 0x163400680af0486 0xbac17c80be801b 0xb7c06a808105e2 0x3ac14982430177) (w 0xc3c12c84c8817f 0xbd40a881230626 0x45c22c864d0202 0xe041cd83410576)))))))) (q (q (q (q (q (q (q (w 0x8dc21c816f035a 0x12741f083d5008e 0x1634050849b089a 0x3405f847b0482) (w 0x44a05fc0af0042 0x62405f848305f2 0x90c054858d08f6 0x2fe05e80b28153)) (q (w 0x90405d812102c5 0x3ac05782930486 0xd84054400d801a 0x90c1208159001a) (w 0x3ca006c58d015e 0x3423e40a98436 0x362c684590002 0x16fc10480750b4d))) (q (q (w 0x1ee1d3807a80eb 0x79c28082750429 0x125c0618239020a 0x12741fe81270986) (w 0xfc09c40af8756 0x79c1d281b90076 0x163c2be80c70b46 0xf841fe80c30472)) (q (w 0xeac24a8485093a 0x79c02182e0807f 0xfc28080c30472 0xf840078026807f) (w 0x113424b85e5093a 0x54c04b400f8936 0x7d4348402780ee 0x15c0a182848087)))) (q (q (q (w 0x2f40a4839a812f 0x67a05dc2c706fe 0x2ca061c423085a 0x672059c141029e) (w 0x4fc0f040eb83da 0x9842e7803881e7 0x4cc05040398122 0x3de09983aa8123)) (q (w 0x2c600483370161 0x13c0a1813f017d 0x2fe1d185e6809f 0xf2080c2c70b11) (w 0x121406482d7017e 0x125c24a83fd0bca 0xd6c02380a1093a 0x185c298805a808f))) (q (q (w 0xfa02dc2f90022 0x140405780db00ea 0x8e40c584c3020a 0xeac24e83fd07c2) (w 0xe6a01fc3c709ca 0x1d60a4838100ee 0x44402d803f0041 0xf1c11e85b70b3a)) (q (w 0x185c2988100807f 0x142202dc2f90022 0x35403385570116 0x286063820900ea) (w 0x284165818b0971 0x1e41d5849d07fa 0x15bc268802106b6 0xfc2b8857500b6))))) (q (q (q (q (w 0x1404227812e807f 0x841d584970206 0x16e1e38111061a 0x79c104803b0005) (w 0x48c16e807f037e 0x12741f0823901ee 0x13941d584970bca 0x44402d8021078e)) (q (w 0xc341e3823d0b3a 0xbe400a4003807e 0xaa40238016802b 0x7ec0fc84f10b7a) (w 0xc3403c83ab01ee 0x841ad85770ad6 0x15d400a857d09a2 0xfc00185710ade))) (q (q (w 0xcfc056800c8007 0x5e001801580da 0xc7418d812b0c81 0x3dc204844f0106) (w 0xcbc342830d05ee 0x15a409d85188077 0xd7403a80d500ce 0x139416482390076)) (q (w 0x1a201dc3c70b6e 0x1a1418e831b0256 0xec010403f865e 0xee00b8003047a) (w 0x20c27885d70b79 0xc3407b840903f6 0x17c284404780f2 0x35403383c30aae)))) (q (q (q (w 0x1e4023835d00ea 0xcbc342830d0592 0x134401085750afa 0xc00b803b0ae2) (w 0x2941e380528007 0xcbc05240038006 0xc1c583c7077e 0xee1b184a0802f)) (q (w 0x5c1df832f00a5 0x1772001c0030716 0x13942b482390112 0x5e001822b0b4e) (w 0x1e434883bb0079 0xc0858016807b 0x73c26c40178222 0x4c4000825b0756))) (q (q (w 0x42c3178071022a 0x404040478006 0x6c05d85a1021e 0x11e001804706b6) (w 0x164c000862f00e1 0x15404e4047808e 0x133c1d5849d07c2 0x25400d801709b2)) (q (w 0x14e001810b008e 0x742ad81e9026d 0xeac1a08497048a 0x52c0a481210702) (w 0x3c047401d8abe 0xf409a80eb04b2 0x145428785130046 0x1794012856d010e)))))) (q (q (q (q (q (w 0x127424b843307c2 0x740da805d0756 0x5c135810b00a6 0x6c0b7821f040a) (w 0xb7c0018047012a 0x40b3850e801f 0x135a00bc0710262 0x1574286810b027a)) (q (w 0x87c00d8017001e 0xc0238205012a 0x13bc18b8090801f 0x52c2b18107024a) (w 0x5e00185690abe 0x16dc26e81c509f5 0x76102862e8037 0xf84083801b0bde))) (q (q (w 0x5c1d5849d0866 0x3c2cb80030216 0x26c19a850e802f 0x164c12d81910132) (w 0x4c400083ab036a 0x165c00b8071022a 0x692007c021001e 0x1c006401780e6)) (q (w 0x872003c00b0012 0x3c325802b065e 0x2e19783508013 0x1c1638383072d) (w 0x2404a81ad0842 0x3c1c581c30006 0x1a2405d80068013 0xc00481ff0436)))) (q (q (q (w 0x6e190811e801f 0xdfc1cb83850396 0x1a4c24a85c9090a 0x165c3188071022a) (w 0x1c1638005001e 0x240ff821b0d12 0x12140e6400f8006 0x1254119812d0b92)) (q (w 0x35403881150d26 0x3c05e81ad0b2e 0x3e0018009000a 0x1c007838b0075) (w 0x2410d81ff0d12 0x6dc09840098006 0x7c4277400f822a 0x552011c5690abe))) (q (q (w 0x3940c080b1028e 0x19dc014832f021e 0x2f41cc838f057e 0xba012c1430592) (w 0x29407a802d0002 0xdec011802500e2 0x50c05e80050cee 0x3fc083800904e6)) (q (w 0x8ea000c0030216 0x43c0d6802386d2 0x960018009065e 0x94038800f01e9) (w 0x241398029000a 0x8400080030216 0x114028800c8003 0xc01380b28007))))) (q (q (q (q (w 0x7840ee80a30442 0x20c17740038282 0xec0034005842e 0x19ba004c38b0386) (w 0x2141a0400f8292 0x9603b83810242 0x16fc0fa801d0461 0x49c1fd843f034e)) (q (w 0xfc2cd81050982 0x9140a48162803b 0x7d40bc8637022e 0x4ec2b380d50b7e) (w 0x70409383f9003a 0xfc082859b0982 0x3e428b84e300f2 0x16fa00ec1030b4a))) (q (q (w 0x7427f85a5062e 0x1c0e180b4803b 0x185c29882c9058e 0x16fc07185a4800f) (w 0x1a4200ec01d0af6 0x22c0fd807302da 0x169406080f0804f 0x12c4087844302de)) (q (w 0x10a423083cb065e 0x7403981fb00b2 0x138c0da857b0b7e 0x159a015c57b01c2) (w 0xae2bd802b0c62 0xb606f83f90195 0x22c02a848f042d 0xd413485b4805f)))) (q (q (q (w 0x145a013c027005e 0x35403385670276 0x52410085a5004a 0x96015822b09c6) (w 0x49c017c1050981 0x169403c80df07f2 0xac00e85bf03ea 0x96012859b09c6)) (q (w 0x169403c802d0b49 0x7401285bf03ea 0x10a00ec4e30056 0x19c2b385170186) (w 0xb242df807501aa 0xac27185a500f2 0x20c00c4025803a 0x2e40188217001a))) (q (q (w 0x9c2118517085a 0x1e417b802b0086 0x13fc01284e30b4a 0x37419785bf0592) (w 0x6600e86590b6a 0x8c006825100dd 0x159c06a82ed0a4a 0x7417b83690032)) (q (w 0x3600e803f065e 0x66c007401980d6 0xc7c10282c7006e 0xcbc00880070786) (w 0xbe400c84ff0b4a 0xcbc0024007801a 0x169406d8423085a 0x13fc00682f9000e))))))) (q (q (q (q (q (w 0x159a002c5b50032 0x2c006800503ca 0x1400a800c800b 0x312002c00d0206) (w 0xe9c28d40078382 0x7d40a6809f07ee 0x2e00285ad011a 0x190c0d980ef0981)) (q (w 0x4c231837b07fa 0x16b416685bf028a 0x5a006c4e3000a 0x145c04680e103f6) (w 0x15ec2df84e30bbe 0x472007c0050b5a 0x1c1fb85c90036 0x41c08684ff00e6))) (q (q (w 0x2342da800f0ace 0x142d685df0a2e 0x462003c57b09c6 0x1e003857b000a) (w 0xa94087833b04fd 0x2a413884910306 0x13c33b81ff057e 0x15ec0028143017a)) (q (w 0x3c2b380070592 0x15ec00685a4801f 0x15ec070800f000e 0x1cc0fd81bc801b) (w 0xa4006400f811a 0x16d2003c57b000e 0x159a005c00b06a2 0x13fc03980930326)))) (q (q (q (w 0x16fc0fa80050b5a 0x3607c84e3000e 0x145c190800b0b35 0x16fc003800d09c6) (w 0x3603c85a48017 0x16d2005c4e30016 0x17242ed8499044e 0x159c1fc83f70bea)) (q (w 0x3c04980cd0a2e 0x166c2d684ff00e6 0x16fc0fa84e3000a 0x4607c800b000e) (w 0x95412d85210b69 0x4428b808d0b86 0x138c002859b0b5a 0x3f428b40118016))) (q (q (w 0x142d684ff001e 0x440e0800b0b7e 0x440e0810509c6 0x5142d2400b89c6) (w 0x16b406683f90bca 0x462718073000a 0x4e09682c900e9 0x10426081af0045)) (q (w 0x159c09680110026 0x2c00285ad0126 0x138c039800703e6 0x5619084ff0023) (w 0x16942da803900f5 0x954009811b0a42 0x72404683a705ce 0x17d42f285c90a2e))))) (q (q (q (w 0x159c1fc83f701f2 0x16b404980cd02f2 0x7d4190827309c6 0x1400580150b7e) (w 0x1040174017800e 0x24c00b85670026 0x1e400385bf03ea 0xc8400a85a509c6)) (q (w 0x2e00285ad0016 0x3c28b83350021 0x2c27180050b5a 0x145a007c5bf09fe) (w 0x142d680f9038e 0x7d4007800b09c6 0x138c00680070b7e 0x2e0a081e0800f))) (q (q (w 0x15ec006c10b000d 0x4607d8006801f 0x82c2d2806101ad 0x159c00780110a2e) (w 0x3e00380050b5a 0x145c008c0e701ad 0x3c00585b502d2 0x16b42cd85a5000e)) (q (w 0x442da4013800a 0x4c05385170006 0x166c2d28007001e 0x362001c0050b5a) (w 0x2c07680f300ee 0x25c0a1800f000a 0x1c00182fd0592 0x17))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,121),(1,109959216275496),(2,14429388853),(3,10201530421),(4,1892558),(5,82471425581096),(6,12952993845),(7,12214796341),(16,52),(25,17281728725311295388871088463302262801),(36,574473699433001613256491081924),(37,1044926384022028328),(38,905307647540011128),(43,110511187370024),(49,100616455315479),(53,10268639296),(75,7969930299079226761256),(91,995397782834741403),(105,14966947960),(115,31133049971391630768594973),(116,1950163646374445104),(132,10268639248),(150,14899667116),(160,127005875298344),(161,15638011944),(312,1035945575865442438),(528,1892559),(541,26296534901074886576562205),(591,824242854582845560),(746,31133234447846165530722324),(796,1044953874296242312),(836,1695934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2551299,get4 s2551299 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2551299 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x5040ec868904e1 0x127c055801f0096 0x50c31c80970016 0xc17e82c900ae) (w 0xe0038005001e 0x175428b812900c5 0x1f418b80e70066 0x142d685bf0b4a)) (q (w 0x166c1af84ff001e 0x342bd8003034e 0x2e00381090b6a 0x40c00580090842) (w 0x10ec035400b800e 0x1c00285ad0ace 0xf0c0748462801b 0xb3403e824505b6))) (q (q (w 0x16b41b485a50c72 0xc3427f81f3000a 0x2c17e82c9067a 0x42c2bd81a7000e) (w 0x192007c0070006 0x3c02680cf01a2 0x4b419e816b016e 0x69c00682c905fa)) (q (w 0x145c001810b0af6 0x13fc003800b01f6 0x93400480488007 0xc069833306d2) (w 0xb2400382fd000a 0x40c00381090016 0x108001000e 0x0)))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h58 h59 h64 h80 h81 h92 h112 h114 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2551299 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1549 u90 90) u126 126),Z3449,(R u1 Z3 1)⟩,⟨Z480,Z1866,Z3773,Z480⟩,⟨(R u80 Z815 80),(R u37 Z2278 37),(R Z3959 u126 126),(R u80 Z815 80)⟩,⟨(R u85 Z1109 85),(R u120 (R u114 Z2792 114) 120),(R Z4081 u106 106),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u127 Z1592 127),Z3559,(R u1 Z91 1)⟩,⟨Z534,(R u37 Z1912 37),Z3868,Z534⟩,⟨(R u114 Z922 114),Z2382,(R Z3995 u106 106),(R u114 Z922 114)⟩,⟨Z1190,(R u57 Z2925 57),(R Z4117 u106 106),Z1190⟩⟩,⟨⟨Z158,(R u101 (R u65 Z1692 65) 101),Z3619,Z158⟩,⟨Z560,(R u120 (R u112 Z2045 112) 120),(R Z3915 u124 124),Z560⟩,⟨Z971,(R u114 (R Z2590 u113 113) 114),(R Z4034 u90 90),Z971⟩,⟨Z1294,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z1294,Z1294⟩⟩,⟨⟨(R u1 Z408 1),Z1785,Z3713,(R u1 Z408 1)⟩,⟨Z678,Z2188,Z3935,Z678⟩,⟨(R Z1041 u92 92),Z2667,Z4055,(R Z1041 u92 92)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3339,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1558,Z3491,(R u65 Z27 65)⟩,⟨Z516,(R u37 Z1873 37),Z3811,Z516⟩,⟨(R u112 (R u80 Z821 80) 112),(R u101 Z2311 101),Z3966,(R u112 (R u80 Z821 80) 112)⟩,⟨(R u21 Z1131 21),(R (R Z2830 u56 56) u63 63),Z4093,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u127 Z1599 127),Z3569,(R u1 Z104 1)⟩,⟨Z545,Z1958,Z3875,Z545⟩,⟨Z936,(R u112 Z2409 112),(R Z4017 u90 90),Z936⟩,⟨(R u120 Z1215 120),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4126,(R u120 Z1215 120)⟩⟩,⟨⟨Z163,Z1727,Z3641,Z163⟩,⟨(R (R Z589 u28 28) u44 44),(R u120 (R u112 Z2054 112) 120),Z3920,(R (R Z589 u28 28) u44 44)⟩,⟨Z989,(R Z2615 u59 59),(R Z4038 u90 90),Z989⟩,⟨(R (R Z1311 u28 28) u58 58),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z460,Z1799,Z3722,Z460⟩,⟨(R Z695 u16 16),(R (R Z2195 u44 44) u59 59),Z3941,(R Z695 u16 16)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 (R u114 Z2685 114) 120),(R Z4063 u126 126),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1500,Z3375,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1570,Z3505,(R u1 Z39 1)⟩,⟨Z521,(R u101 Z1889 101),Z3835,Z521⟩,⟨(R u21 (R u1 Z842 1) 21),Z2336,Z3971,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1144 21),(R u127 Z2849 127),(R Z4100 u126 126),(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1627 u16 16) u28 28),Z3578,(R u65 Z129 65)⟩,⟨Z550,(R u37 Z1972 37),Z3888,Z550⟩,⟨Z945,(R u112 Z2415 112),Z4021,Z945⟩,⟨(R u120 Z1226 120),(R u57 Z3124 57),Z4148,(R u120 Z1226 120)⟩⟩,⟨⟨Z181,(R u114 Z1754 114),Z3663,Z181⟩,⟨(R u80 Z602 80),(R u57 Z2074 57),Z3925,(R u80 Z602 80)⟩,⟨(R Z1013 u28 28),(R (R Z2641 u113 113) u123 123),(R Z4044 u90 90),(R Z1013 u28 28)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3319,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z470,Z1817,Z3746,Z470⟩,⟨Z743,(R (R Z2220 u105 105) u123 123),Z3946,Z743⟩,⟨(R u21 Z1077 21),(R u37 (R u21 Z2716 21) 37),(R Z4068 u106 106),(R u21 Z1077 21)⟩,⟨Z1511,Z3412,Z1511,Z1511⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1584,Z3524,(R u65 Z64 65)⟩,⟨Z530,(R u37 Z1906 37),Z3861,Z530⟩,⟨Z894,(R Z2353 u48 48),(R Z3979 u126 126),Z894⟩,⟨(R u85 Z1166 85),(R (R u120 Z2910 120) u128 128),Z4109,(R u85 Z1166 85)⟩⟩,⟨⟨Z149,(R u37 (R u1 Z1666 1) 37),Z3613,Z149⟩,⟨Z556,(R u101 Z1996 101),Z3903,Z556⟩,⟨Z957,(R u127 Z2427 127),Z4027,Z957⟩,⟨(R u57 Z1245 57),Z3168,(R Z4157 u124 124),(R u57 Z1245 57)⟩⟩,⟨⟨(R Z270 u5 5),Z1771,Z3670,(R Z270 u5 5)⟩,⟨(R Z644 u5 5),(R (R Z2141 u44 44) u58 58),(R Z3929 u106 106),(R Z644 u5 5)⟩,⟨Z1027,Z2647,Z4051,Z1027⟩,⟨Z1384,Z3325,Z1384,Z1384⟩⟩,⟨⟨Z475,(R Z1842 u44 44),Z3757,Z475⟩,⟨(R u112 (R u80 Z807 80) 112),(R u112 Z2256 112),Z3951,(R u112 (R u80 Z807 80) 112)⟩,⟨(R u21 Z1083 21),(R u101 (R u85 Z2742 85) 101),Z4074,(R u21 Z1083 21)⟩,⟨Z1518,Z3433,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1552 u90 90) u126 126),Z3454,(R (R u1 Z18 1) u5 5)⟩,⟨Z512,Z1867,Z3774,Z512⟩,⟨(R u112 (R u80 Z816 80) 112),(R u37 Z2284 37),Z3963,(R u112 (R u80 Z816 80) 112)⟩,⟨(R u85 Z1111 85),(R u120 Z2795 120),(R Z4082 u106 106),(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u127 Z1595 127),Z3563,(R u1 Z92 1)⟩,⟨Z541,(R u101 Z1936 101),Z3871,Z541⟩,⟨(R u114 Z925 114),Z2395,Z3997,(R u114 Z925 114)⟩,⟨Z1193,(R u57 Z2926 57),(R Z4119 u106 106),Z1193⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1698 65) 101),Z3620,Z159⟩,⟨Z565,(R u112 Z2048 112),(R Z3916 u126 126),Z565⟩,⟨(R Z983 u81 81),Z2594,(R Z4035 u90 90),(R Z983 u81 81)⟩,⟨Z1296,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z1296,Z1296⟩⟩,⟨⟨Z429,Z1788,Z3715,Z429⟩,⟨Z681,(R (R Z2191 u44 44) u59 59),(R Z3937 u124 124),Z681⟩,⟨(R u21 Z1044 21),(R u120 (R u114 Z2674 114) 120),Z4058,(R u21 Z1044 21)⟩,⟨(R (R Z1393 u89 89) u123 123),Z3341,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1559,Z3495,(R u65 Z32 65)⟩,⟨Z518,(R u37 Z1875 37),Z3823,Z518⟩,⟨(R u112 (R u80 Z822 80) 112),(R (R Z2325 u105 105) u125 125),Z3968,(R u112 (R u80 Z822 80) 112)⟩,⟨(R u21 Z1141 21),(R u127 (R u120 Z2837 120) 127),(R Z4097 u124 124),(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1606,Z3570,(R u65 Z116 65)⟩,⟨Z546,(R u37 Z1960 37),Z3876,Z546⟩,⟨Z941,(R u127 (R u112 Z2411 112) 127),Z4018,Z941⟩,⟨(R u120 Z1221 120),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4128,(R u120 Z1221 120)⟩⟩,⟨⟨Z175,(R Z1735 u50 50),Z3651,Z175⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u120 (R u112 Z2057 112) 120),Z3922,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z992,(R Z2616 u59 59),(R (R Z4039 u90 90) u106 106),Z992⟩,⟨(R (R Z1312 u28 28) u58 58),(R u64 (R (R (R Z3289 u48 48) u56 56) u63 63) 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z463,Z1800,Z3724,Z463⟩,⟨Z724,(R (R Z2217 u105 105) u123 123),Z3943,Z724⟩,⟨(R u85 Z1062 85),(R u120 (R u114 Z2686 114) 120),Z4065,(R u85 Z1062 85)⟩,⟨Z1501,Z3385,Z1501,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1575 u63 63),Z3515,(R u1 Z43 1)⟩,⟨Z522,(R u101 Z1890 101),Z3854,Z522⟩,⟨(R u21 (R u1 Z847 1) 21),Z2346,Z3974,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1145 21),(R (R u120 Z2906 120) u128 128),(R Z4103 u106 106),(R u21 Z1145 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u80 Z1640 80),Z3579,(R u65 Z130 65)⟩,⟨Z551,(R u37 Z1973 37),Z3892,Z551⟩,⟨Z946,(R u127 (R u112 Z2416 112) 127),Z4022,Z946⟩,⟨(R u120 Z1228 120),(R Z3129 u63 63),Z4149,(R u120 Z1228 120)⟩⟩,⟨⟨Z182,(R Z1760 u106 106),Z3665,Z182⟩,⟨(R Z615 u92 92),Z2135,Z3926,(R Z615 u92 92)⟩,⟨(R Z1014 u28 28),(R (R Z2642 u113 113) u123 123),(R (R Z4047 u90 90) u124 124),(R Z1014 u28 28)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3321,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z471,Z1818,Z3749,Z471⟩,⟨(R Z748 u16 16),(R Z2221 u123 123),Z3948,(R Z748 u16 16)⟩,⟨(R u21 Z1078 21),(R u37 (R u21 Z2719 21) 37),Z4069,(R u21 Z1078 21)⟩,⟨Z1512,Z3424,Z1512,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z1586 127),Z3528,(R u65 Z65 65)⟩,⟨Z531,(R u37 Z1907 37),Z3863,Z531⟩,⟨Z897,(R u112 Z2359 112),(R Z3983 u90 90),Z897⟩,⟨Z1182,(R (R u120 Z2911 120) u128 128),(R Z4111 u124 124),Z1182⟩⟩,⟨⟨Z150,(R u37 (R u1 Z1672 1) 37),Z3614,Z150⟩,⟨Z557,Z2011,(R Z3907 u106 106),Z557⟩,⟨Z959,(R u112 (R u80 Z2468 80) 112),Z4028,Z959⟩,⟨(R u57 Z1251 57),(R u64 Z3174 64),(R Z4158 u126 126),(R u57 Z1251 57)⟩⟩,⟨⟨(R Z272 u5 5),Z1773,Z3707,(R Z272 u5 5)⟩,⟨Z654,(R Z2142 u58 58),Z3930,Z654⟩,⟨(R Z1037 u92 92),Z2655,Z4052,(R Z1037 u92 92)⟩,⟨(R (R Z1388 u89 89) u92 92),Z3327,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩⟩,⟨⟨Z477,(R Z1843 u44 44),Z3763,Z477⟩,⟨(R u112 (R u80 Z810 80) 112),Z2258,Z3954,(R u112 (R u80 Z810 80) 112)⟩,⟨Z1102,Z2753,(R Z4076 u124 124),Z1102⟩,⟨Z1519,Z3437,Z1519,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1553,Z3458,(R u65 Z19 65)⟩,⟨Z513,Z1869,Z3784,Z513⟩,⟨(R u112 (R u80 Z818 80) 112),(R u37 Z2287 37),(R Z3964 u90 90),(R u112 (R u80 Z818 80) 112)⟩,⟨Z1128,Z2806,Z4084,Z1128⟩⟩,⟨⟨(R u1 Z102 1),(R u127 Z1597 127),Z3564,(R u1 Z102 1)⟩,⟨Z542,(R u101 Z1937 101),Z3872,Z542⟩,⟨(R u114 Z928 114),Z2400,(R Z4011 u124 124),(R u114 Z928 114)⟩,⟨Z1194,(R u57 Z2927 57),(R (R Z4121 u106 106) u124 124),Z1194⟩⟩,⟨⟨Z160,Z1712,Z3632,Z160⟩,⟨(R (R Z587 u16 16) u44 44),(R u120 Z2049 120),Z3918,(R (R Z587 u16 16) u44 44)⟩,⟨(R Z985 u81 81),Z2604,(R Z4036 u90 90),(R Z985 u81 81)⟩,⟨Z1305,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z1305,Z1305⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1796,Z3716,(R (R Z455 u89 89) u105 105)⟩,⟨(R Z692 u16 16),(R (R Z2193 u44 44) u59 59),(R Z3938 u126 126),(R Z692 u16 16)⟩,⟨(R u21 Z1046 21),(R u114 Z2677 114),Z4059,(R u21 Z1046 21)⟩,⟨(R u21 Z1456 21),Z3351,(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1561,Z3500,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z519,(R u37 Z1879 37),Z3825,Z519⟩,⟨(R u112 (R u80 Z823 80) 112),Z2329,Z3969,(R u112 (R u80 Z823 80) 112)⟩,⟨(R u21 Z1142 21),(R u127 (R u120 Z2840 120) 127),(R Z4098 u124 124),(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u64 Z1610 64),Z3572,(R u65 Z118 65)⟩,⟨Z547,(R u37 Z1969 37),Z3879,Z547⟩,⟨Z943,(R u112 Z2413 112),Z4019,Z943⟩,⟨(R u120 Z1223 120),(R u57 Z3111 57),(R Z4130 u124 124),(R u120 Z1223 120)⟩⟩,⟨⟨Z176,(R u114 Z1750 114),Z3658,Z176⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u57 Z2067 57),(R Z3923 u90 90),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1001,(R Z2618 u59 59),(R Z4040 u90 90),Z1001⟩,⟨(R (R Z1314 u28 28) u58 58),Z3317,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z466,Z1813,Z3742,Z466⟩,⟨Z735,(R Z2218 u105 105),(R Z3944 u90 90),Z735⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u120 Z2692 120),Z4066,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1507,Z3399,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1580,Z3517,(R u1 Z44 1)⟩,⟨Z525,(R u101 Z1895 101),Z3858,Z525⟩,⟨(R u21 (R u1 Z849 1) 21),Z2347,Z3975,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1154,(R (R u120 Z2907 120) u128 128),Z4104,Z1154⟩⟩,⟨⟨Z141,(R (R Z1654 u92 92) u128 128),Z3598,Z141⟩,⟨Z554,(R u101 Z1985 101),Z3900,Z554⟩,⟨Z954,(R u127 (R u112 Z2418 112) 127),(R Z4023 u106 106),Z954⟩,⟨(R u57 Z1239 57),(R u64 Z3161 64),(R Z4151 u124 124),(R u57 Z1239 57)⟩⟩,⟨⟨Z183,Z1765,Z3666,Z183⟩,⟨(R Z642 u5 5),(R (R Z2138 u44 44) u58 58),Z3927,(R Z642 u5 5)⟩,⟨(R Z1015 u28 28),(R (R Z2644 u113 113) u123 123),(R (R Z4048 u90 90) u126 126),(R Z1015 u28 28)⟩,⟨(R (R Z1365 u28 28) u59 59),Z3322,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z472,Z1822,Z3752,Z472⟩,⟨(R u80 Z804 80),(R (R Z2222 u105 105) u123 123),Z3949,(R u80 Z804 80)⟩,⟨(R u21 Z1081 21),(R u37 (R u21 Z2720 21) 37),Z4072,(R u21 Z1081 21)⟩,⟨Z1513,Z3427,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z1588 127),Z3534,(R u65 Z68 65)⟩,⟨Z532,(R u37 Z1910 37),Z3864,Z532⟩,⟨(R Z906 u50 50),(R u112 Z2370 112),Z3985,(R Z906 u50 50)⟩,⟨Z1187,(R u57 Z2923 57),(R Z4112 u126 126),Z1187⟩⟩,⟨⟨Z155,(R u37 (R u1 Z1677 1) 37),Z3615,Z155⟩,⟨Z558,(R u112 Z2042 112),Z3908,Z558⟩,⟨Z962,(R (R u112 Z2482 112) u128 128),(R Z4031 u124 124),Z962⟩,⟨Z1256,(R Z3183 u58 58),(R Z4159 u126 126),Z1256⟩⟩,⟨⟨(R Z323 u5 5),Z1774,Z3708,(R Z323 u5 5)⟩,⟨Z663,(R (R Z2143 u44 44) u58 58),Z3933,Z663⟩,⟨(R Z1039 u92 92),Z2656,Z4053,(R Z1039 u92 92)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3328,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z478,(R Z1844 u44 44),Z3765,Z478⟩,⟨(R u112 (R u80 Z812 80) 112),(R u112 Z2267 112),Z3955,(R u112 (R u80 Z812 80) 112)⟩,⟨(R u85 Z1103 85),(R (R Z2776 u50 50) u56 56),(R Z4077 u126 126),(R u85 Z1103 85)⟩,⟨Z1520,Z3439,Z1520,Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1554,Z3467,(R u65 Z23 65)⟩,⟨Z515,Z1870,Z3792,Z515⟩,⟨(R u112 (R u80 Z819 80) 112),(R u37 Z2290 37),Z3965,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u21 Z1130 21),(R (R Z2827 u56 56) u63 63),Z4090,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u127 Z1598 127),Z3566,(R u1 Z103 1)⟩,⟨Z544,(R u101 Z1938 101),Z3874,Z544⟩,⟨(R (R Z930 u81 81) u90 90),(R (R Z2406 u48 48) u63 63),(R Z4013 u126 126),(R (R Z930 u81 81) u90 90)⟩,⟨Z1199,(R u57 Z2928 57),(R (R Z4122 u106 106) u126 126),Z1199⟩⟩,⟨⟨Z161,Z1723,Z3637,Z161⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u120 (R u112 Z2051 112) 120),Z3919,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R Z988 u81 81),Z2610,(R Z4037 u90 90),(R Z988 u81 81)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u64 Z3277 64),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z459,Z1797,Z3718,Z459⟩,⟨(R Z694 u16 16),(R (R Z2194 u44 44) u59 59),Z3940,(R Z694 u16 16)⟩,⟨(R u21 Z1057 21),(R u120 Z2679 120),(R Z4062 u124 124),(R u21 Z1057 21)⟩,⟨(R u21 Z1461 21),Z3372,(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1565,Z3501,(R u1 Z38 1)⟩,⟨Z520,(R u37 (R Z1888 u5 5) 37),Z3833,Z520⟩,⟨(R u21 (R u1 Z836 1) 21),Z2335,(R Z3970 u106 106),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1143 21),(R u127 (R u120 Z2841 120) 127),(R Z4099 u126 126),(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u64 Z1621 64),Z3574,(R u65 Z128 65)⟩,⟨Z548,(R u37 Z1971 37),Z3881,Z548⟩,⟨Z944,(R u127 (R u112 Z2414 112) 127),Z4020,Z944⟩,⟨(R u120 Z1224 120),(R u57 Z3112 57),(R Z4131 u126 126),(R u120 Z1224 120)⟩⟩,⟨⟨Z177,Z1751,Z3661,Z177⟩,⟨(R u80 Z596 80),(R u57 Z2070 57),Z3924,(R u80 Z596 80)⟩,⟨(R Z1011 u28 28),(R Z2619 u59 59),(R Z4043 u90 90),(R Z1011 u28 28)⟩,⟨Z1341,Z3318,Z1341,Z1341⟩⟩,⟨⟨Z469,Z1814,Z3745,Z469⟩,⟨Z737,(R (R Z2219 u105 105) u123 123),Z3945,Z737⟩,⟨Z1076,(R u37 (R u21 Z2710 21) 37),Z4067,Z1076⟩,⟨Z1510,Z3408,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z1583 127),Z3521,(R u1 Z45 1)⟩,⟨Z528,(R u101 (R Z1904 u69 69) 101),Z3859,Z528⟩,⟨Z883,Z2348,(R Z3978 u124 124),Z883⟩,⟨(R u85 Z1156 85),(R (R u120 Z2909 120) u128 128),Z4107,(R u85 Z1156 85)⟩⟩,⟨⟨Z146,Z1659,Z3609,Z146⟩,⟨Z555,(R u101 Z1995 101),(R Z3901 u90 90),Z555⟩,⟨Z956,(R u127 Z2420 127),Z4024,Z956⟩,⟨(R u57 Z1242 57),(R u64 Z3162 64),(R Z4152 u126 126),(R u57 Z1242 57)⟩⟩,⟨⟨Z187,Z1770,Z3668,Z187⟩,⟨(R Z643 u5 5),(R (R Z2140 u44 44) u58 58),Z3928,(R Z643 u5 5)⟩,⟨Z1016,(R (R Z2646 u113 113) u123 123),Z4050,Z1016⟩,⟨(R (R Z1366 u28 28) u59 59),Z3323,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z474,(R Z1839 u44 44),Z3756,Z474⟩,⟨(R u80 Z806 80),(R u112 Z2254 112),(R Z3950 u106 106),(R u80 Z806 80)⟩,⟨(R u21 Z1082 21),(R u101 (R u85 Z2736 85) 101),Z4073,(R u21 Z1082 21)⟩,⟨Z1517,Z3432,Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 Z1589 127),Z3543,(R u65 Z71 65)⟩,⟨Z533,(R u37 Z1911 37),Z3866,Z533⟩,⟨(R Z908 u50 50),(R (R Z2380 u106 106) u126 126),Z3987,(R Z908 u50 50)⟩,⟨Z1188,(R u57 Z2924 57),(R Z4114 u106 106),Z1188⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1678 1) 37),Z3618,Z156⟩,⟨Z559,(R u120 Z2043 120),Z3913,Z559⟩,⟨Z970,(R Z2511 u50 50),(R Z4032 u126 126),Z970⟩,⟨Z1293,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z4165 u124 124) u126 126),Z1293⟩⟩,⟨⟨(R Z377 u16 16),Z1782,Z3710,(R Z377 u16 16)⟩,⟨(R Z668 u69 69),Z2170,Z3934,(R Z668 u69 69)⟩,⟨(R Z1040 u92 92),Z2657,(R Z4054 u106 106),(R Z1040 u92 92)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3331,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩,⟨⟨Z479,Z1865,Z3769,Z479⟩,⟨(R u112 (R u80 Z813 80) 112),(R (R Z2273 u106 106) u124 124),(R Z3958 u124 124),(R u112 (R u80 Z813 80) 112)⟩,⟨(R u85 Z1106 85),(R u120 (R u114 Z2791 114) 120),Z4080,(R u85 Z1106 85)⟩,⟨Z1524,Z3445,Z1524,Z1524⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

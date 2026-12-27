import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2693879 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3391869) (lf 155655) (lf 155655)) (lf 88255274414894044227608610) (lf 1794243) (lf 1925227)) (node (node (lf 15944059559941) (lf 10603487262) (lf 15944059559941) (lf 15944059559941)) (lf 8707709976289488437388) (lf 14430150867) (lf 1126035161941164210)) (node (node (lf 99516071190675) (lf 138550545711156) (lf 99516071190675) (lf 99516071190675)) (lf 532533) (lf 68725987057755) (lf 3391763)) (node (lf 981871590655615122) (lf 1581121) (lf 12986944728738600452128) (lf 3375445))) (node (node (node (lf 4630683653) (lf 9663963152) (lf 4630683653) (lf 4630683653)) (lf 96218610196615) (lf 13758931085) (lf 68726792429613)) (node (node (lf 25840603766799) (lf 12080021539) (lf 25840603766799) (lf 25840603766799)) (lf 12819226767) (lf 990909030104334484) (lf 8389615675)) (node (node (lf 7822230220957683957892) (lf 15033172035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 94905178124558541550665754) (lf 105181121517887267174711324) (lf 3309861)) (node (lf 86322065875085) (lf 1614019) (lf 107598678076773038304280644) (lf 3211615))) (node (node (node (lf 4764803079) (lf 10200834072) (lf 4764803079) (lf 4764803079)) (lf 1044928033423917192) (lf 16040730831) (lf 131407344877742)) (node (node (lf 82209907429036952849072136) (lf 15436374118) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318390276241) (lf 53332287348821) (lf 1153060609606910140)) (node (node (lf 87421443301511) (lf 126458065109076) (lf 87421443301511) (lf 87421443301511)) (lf 68723570810925) (lf 8265136760400524181660) (lf 3522869)) (node (lf 999903581552427150) (lf 1026932878448541828) (lf 13208364209916567371814) (lf 3457381))) (node (node (node (lf 1122313) (lf 86871887822876) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 794705) (lf 1007699)) (node (node (lf 12013723795) (lf 126455112319016) (lf 12013723795) (lf 12013723795)) (lf 93091568025196665124454420) (lf 66526963769369) (lf 3227907)) (node (node (lf 84122707067016) (lf 15033368672) (lf 84122707067016) (lf 84122707067016)) (lf 103915996946589) (lf 6376054815) (lf 3211591)) (node (lf 53330676293649) (lf 1035941177349128326) (lf 8121032807) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (lf 99517145063557) (lf 5436448837) (lf 1007723)) (node (node (lf 86321394720901) (lf 105563719991326) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 14430134419) (lf 8121131061)) (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 532521) (lf 68725718605853) (lf 3227925)) (node (lf 18143888236565) (lf 141300197728433) (lf 141302345490641) (lf 3490133))) (node (node (node (lf 10000343173) (lf 105562780467216) (lf 10000343173) (lf 10000343173)) (lf 783718705347707014) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 1597475) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 12617996333166656897094) (lf 16980598971)) (node (node (lf 2080579607) (lf 15435874371) (lf 2080579607) (lf 2080579607)) (lf 16845889723) (lf 139103053766869) (lf 3375401)) (node (lf 990895282651873428) (lf 1613893) (lf 107598678076773038304034852) (lf 3440993))) (node (node (node (lf 4765048839) (lf 105563317338136) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 13893165199) (lf 7449976881)) (node (node (lf 936845489248256140) (lf 983075) (lf 936845489248256140) (lf 936845489248256140)) (lf 1466419) (lf 6510288983) (lf 7449862207)) (node (node (lf 118208171532423) (lf 138552693194836) (lf 118208171532423) (lf 118208171532423)) (lf 106115557187765) (lf 9298167940976408625308) (lf 3522871)) (node (lf 53328528793629) (lf 6912860231) (lf 9076870068535266394278) (lf 3424615))) (node (node (node (lf 1677795333) (lf 98966515908636) (lf 1677795333) (lf 1677795333)) (lf 7315234853) (lf 123709085573265) (lf 679987)) (node (node (lf 15944596496403) (lf 138549740404776) (lf 15944596496403) (lf 15944596496403)) (lf 103366241173652) (lf 6241869851) (lf 3350935)) (node (node (lf 32437673631771) (lf 138553766936676) (lf 32437673631771) (lf 32437673631771)) (lf 9298023808194401632412) (lf 123710025195679) (lf 3408201)) (node (lf 319523) (lf 12101532530699875680264) (lf 860261) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (lf 125906229502117) (lf 7315497029) (lf 2056427)) (node (node (lf 112711552966797) (lf 117658348077086) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 102762974726248130400632900) (lf 7852564565)) (node (node (lf 99516071190661) (lf 12885778496) (lf 99516071190661) (lf 99516071190661)) (lf 991273) (lf 68725987057741) (lf 3293467)) (node (lf 51131384569883) (lf 1153027620231151792) (lf 140752589668560) (lf 3424599))) (node (node (node (lf 11074117765) (lf 117657408552976) (lf 11074117765) (lf 11074117765)) (lf 97318121824421) (lf 6375989319) (lf 909415)) (node (node (lf 96217938911367) (lf 14228414548) (lf 96217938911367) (lf 96217938911367)) (lf 3288702993) (lf 12617996332616565440534) (lf 14020088513050675216444)) (node (node (lf 5838675991) (lf 1925315) (lf 5838675991) (lf 5838675991)) (lf 68723839311931) (lf 139103322218709) (lf 3260715)) (node (lf 86440483642843358226989070) (lf 5704818693) (lf 1062977070778040516) (lf 3539297))) (node (node (node (lf 13355786375) (lf 117657945423896) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 8781650092566125265038) (lf 1657385143260282928)) (node (node (lf 1543675923) (lf 98967321215016) (lf 1543675923) (lf 1543675923)) (lf 417811) (lf 5973401625) (lf 210014103650366)) (node (node (lf 1253401) (lf 14362173526) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 53332690001999) (lf 3178813)) (node (lf 53330676293663) (lf 56630687948871) (lf 9076870067985174806694) (lf 3342701))) (node (node (node (lf 84122371432583) (lf 116558702215196) (lf 84122371432583) (lf 84122371432583)) (lf 11879686285) (lf 123159329751184) (lf 2023635)) (node (node (lf 15944596496389) (lf 116560312827956) (lf 15944596496389) (lf 15944596496389)) (lf 516147) (lf 14832853147) (lf 3482023)) (node (node (lf 10404369013426501156891) (lf 138553901154406) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4362592287) (lf 122610245099679) (lf 3539273)) (node (lf 1368227) (lf 12175328519692063703106) (lf 991337) (lf 3424633)))) (node (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (lf 6912548903) (lf 15906513101) (lf 7315693613)) (node (node (lf 918828892453732493) (lf 10604183582) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040468655) (lf 102762974726248130400518164) (lf 1693419988130267224)) (node (node (lf 117108525670533) (lf 14227767363) (lf 117108525670533) (lf 117108525670533)) (lf 11511308769137906745368) (lf 51132995575837) (lf 3522847)) (node (lf 51131384569877) (lf 565315) (lf 106993846205060452603936802) (lf 3391835))) (node (node (node (lf 13221798021) (lf 9664659472) (lf 13221798021) (lf 13221798021)) (lf 128104984289445) (lf 7449731087) (lf 909359)) (node (node (lf 927837190414786694) (lf 15033720928) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783081) (lf 1108007568553951382) (lf 141304224653533)) (node (node (lf 5838725143) (lf 16913031292) (lf 5838725143) (lf 5838725143)) (lf 68723839311925) (lf 139103053717709) (lf 3211569)) (node (lf 855771350710796430) (lf 125908377247941) (lf 1062977070777794724) (lf 3342691))) (node (node (node (lf 11208417415) (lf 10201423896) (lf 11208417415) (lf 11208417415)) (lf 1532067) (lf 6510223439) (lf 958563)) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 8120901717) (lf 17249042624)) (node (node (lf 84122774184073) (lf 125359358771296) (lf 84122774184073) (lf 84122774184073)) (lf 139101174472885) (lf 6510338079) (lf 3522881)) (node (lf 35736342732817) (lf 118211393151111) (lf 7047274597) (lf 3441009))) (node (node (node (lf 92918464454789) (lf 126454307012636) (lf 92918464454789) (lf 92918464454789)) (lf 15906218149) (lf 6107603027) (lf 2056371)) (node (node (lf 46731190509573) (lf 126455917625396) (lf 46731190509573) (lf 46731190509573)) (lf 4228276263) (lf 16846119067) (lf 3178761)) (node (node (lf 120407194837147) (lf 16913358972) (lf 120407194837147) (lf 120407194837147)) (lf 516127) (lf 1004422578034032798) (lf 3293515)) (node (lf 55528357437477) (lf 1925325) (lf 128108608659625) (lf 3539321))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3416479) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274378863047984037892) (lf 1925339) (lf 893035)) (node (node (lf 24740957921293) (lf 10940039198) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 14698586323) (lf 8389599349)) (node (node (lf 117108257235091) (lf 12885450816) (lf 117108257235091) (lf 117108257235091)) (lf 434217) (lf 53332555816989) (lf 3490067)) (node (lf 981886983952629915) (lf 11806208975238779502624) (lf 12986944728738332016672) (lf 3391829))) (node (node (node (lf 4630814725) (lf 10939924496) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 15906611405) (lf 110016824868412175078228012)) (node (node (lf 9961593105864873598982) (lf 12080930868) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040583343) (lf 120960574849172) (lf 1007707)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 123709890978005) (lf 3211559)) (node (lf 121506572181645) (lf 1630403) (lf 107598678076773038304280612) (lf 3318163))) (node (node (node (lf 2617368583) (lf 10939990040) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957384) (lf 14027448463) (lf 131407344681134)) (node (node (lf 82209907429036952849055752) (lf 1925155) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766673) (lf 5973401685) (lf 1153060609606779068)) (node (node (lf 118208171548823) (lf 14227955796) (lf 118208171548823) (lf 118208171548823)) (lf 68723570810909) (lf 9298167940976811344028) (lf 3359031)) (node (lf 18144022470681) (lf 1026937276495052932) (lf 13208337187768711561254) (lf 3506533))) (node (node (node (lf 1140924423) (lf 10469269532) (lf 1140924423) (lf 1140924423)) (lf 4094042157) (lf 6510223377) (lf 1007667)) (node (node (lf 14161207443) (lf 11275165736) (lf 14161207443) (lf 14161207443)) (lf 103915996995749) (lf 8120901657) (lf 3252619)) (node (node (lf 10268885128) (lf 15301697636) (lf 10268885128) (lf 10268885128)) (lf 139100905971885) (lf 6375989279) (lf 3227975)) (node (lf 87046200935750735069642768) (lf 5436399685) (lf 66527500754985) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (lf 125906229469349) (lf 6241787981) (lf 1941739)) (node (node (lf 95118293082253) (lf 10603749406) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 1744981) (lf 8389566565)) (node (node (lf 86321931657349) (lf 123158187999296) (lf 86321931657349) (lf 86321931657349)) (lf 532505) (lf 53332555767885) (lf 3473689)) (node (lf 33537319477275) (lf 106115624304816) (lf 141302345474257) (lf 3539285))) (node (node (node (lf 11074084997) (lf 9664225296) (lf 11074084997) (lf 11074084997)) (lf 1035923583015338118) (lf 1695823) (lf 1067481769849749676)) (node (node (lf 96217938927759) (lf 1335363) (lf 96217938927759) (lf 96217938927759)) (lf 4362477615) (lf 12617996333166656897046) (lf 2072701)) (node (node (lf 47830836387863) (lf 15436636262) (lf 47830836387863) (lf 47830836387863)) (lf 9224227824150620029082) (lf 121510733455517) (lf 3162411)) (node (lf 990895282651873420) (lf 5704884293) (lf 125909316706469) (lf 3473761))) (node (node (node (lf 9597689991) (lf 10201096216) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 16040845519) (lf 1657385143260479568)) (node (node (lf 936845489248256136) (lf 1335416) (lf 936845489248256136) (lf 936845489248256136)) (lf 434227) (lf 66526963769431) (lf 210014909087838)) (node (node (lf 711652314142883974) (lf 123159664394326) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115557187741) (lf 1826911) (lf 3227961)) (node (lf 53328528793625) (lf 6912925767) (lf 8781695141208057757862) (lf 3457383))) (node (node (node (lf 1677860873) (lf 105563585773596) (lf 1677860873) (lf 1677860873)) (lf 7315365933) (lf 123709085556881) (lf 13651140117477859147826)) (node (node (lf 46730922074131) (lf 105565196386356) (lf 46730922074131) (lf 46730922074131)) (lf 99517749035156) (lf 6376087635) (lf 3391749)) (node (node (lf 50029859676187) (lf 15435915366) (lf 50029859676187) (lf 50029859676187)) (lf 1564735) (lf 123710025162959) (lf 3424585)) (node (lf 417827) (lf 12101532535097922191368) (lf 7047258153) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 7315628109) (lf 1941613)) (node (node (lf 774704907479523460) (lf 123155906297886) (lf 774704907479523460) (lf 774704907479523460)) (lf 7449468943) (lf 102762089264516544363790356) (lf 7852564533)) (node (node (lf 117108257235077) (lf 15772155968) (lf 117108257235077) (lf 117108257235077)) (lf 991257) (lf 53332555702301) (lf 3326235)) (node (lf 33537319477269) (lf 140750441922736) (lf 140752589652176) (lf 3473751))) (node (node (node (lf 13221601413) (lf 123154966773776) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 7449731143) (lf 7449927759)) (node (node (lf 113810124955783) (lf 14362001443) (lf 113810124955783) (lf 113810124955783)) (lf 3288670225) (lf 122609976533143) (lf 114852565098911132447113276)) (node (node (lf 2080563219) (lf 983107) (lf 2080563219) (lf 2080563219)) (lf 33539064504349) (lf 123709890928797) (lf 3309867)) (node (lf 86441664369572614550798358) (lf 6778560517) (lf 1062977070778040484) (lf 3195235))) (node (node (node (lf 10134610055) (lf 123155503644696) (lf 10134610055) (lf 10134610055)) (lf 1433763) (lf 1712209) (lf 1657385142991847472)) (node (node (lf 1812111379) (lf 105564391079976) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 6510288981) (lf 1720442135247568958)) (node (node (lf 18143619768341) (lf 15772336214) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021021) (lf 6510338135) (lf 3350935)) (node (lf 18143888220177) (lf 56630687883271) (lf 1908841) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 117658213859356) (lf 92918464454791) (lf 92918464454791)) (lf 15906250925) (lf 123159329734800) (lf 2023603)) (node (node (lf 46731190542357) (lf 117659824472116) (lf 46731190542357) (lf 46731190542357)) (lf 516135) (lf 14967070931) (lf 3514795)) (node (node (lf 10404369013426366930962) (lf 983147) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 516155) (lf 122609976598687) (lf 3195211)) (node (lf 1466531) (lf 1695949) (lf 8121032745) (lf 3449251)))) (node (node (node (node (lf 2483101701) (lf 83572547584016) (lf 2483101701) (lf 2483101701)) (lf 6912598055) (lf 14027432077) (lf 8389501005)) (node (node (lf 918828892453707908) (lf 138549069316126) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226791) (lf 120960574963908) (lf 2056315)) (node (node (lf 117110136348821) (lf 14228676692) (lf 117110136348821) (lf 117110136348821)) (lf 1531963) (lf 68725718556701) (lf 3326241)) (node (lf 51131384569869) (lf 581699) (lf 15504023779) (lf 3440987))) (node (node (node (lf 7231862348606289805445) (lf 138548129792016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447385737) (lf 100949364644900102929432590) (lf 7449927759)) (node (node (lf 1187857) (lf 15301640227) (lf 1187857) (lf 1187857)) (lf 97318524493969) (lf 1108003719927611542) (lf 141304224653501)) (node (node (lf 5838659591) (lf 117661971955796) (lf 5838659591) (lf 5838659591)) (lf 35738221912093) (lf 121510330736797) (lf 3375413)) (node (lf 999886538786652302) (lf 117111747289221) (lf 1892455) (lf 3375461))) (node (node (node (lf 13355901063) (lf 15771828248) (lf 13355901063) (lf 13355901063)) (lf 1925307) (lf 6510223437) (lf 958547)) (node (node (lf 12013707411) (lf 117659019165736) (lf 12013707411) (lf 12013707411)) (lf 33538661834773) (lf 5973385241) (lf 17248813248)) (node (node (lf 84122707067016) (lf 126458870415456) (lf 84122707067016) (lf 84122707067016)) (lf 106115557073053) (lf 6376087639) (lf 3547567)) (node (lf 53328528777233) (lf 127007486173319) (lf 8121032807) (lf 3457393))) (node (node (node (lf 92919001325701) (lf 15771861020) (lf 92919001325701) (lf 92919001325701)) (lf 12684992653) (lf 5704933395) (lf 1859795)) (node (node (lf 46732801187861) (lf 12080472116) (lf 46732801187861) (lf 46732801187861)) (lf 4228276247) (lf 9224371956933029675162) (lf 3326221)) (node (node (lf 120407060603027) (lf 16912449656) (lf 120407060603027) (lf 120407060603027)) (lf 106115691405471) (lf 1843297) (lf 3342667)) (node (lf 55528894341157) (lf 1695939) (lf 15638249700) (lf 3187075))))) (node (node (node (node (node (lf 1106053) (lf 3441021) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 1053962173398220994) (lf 909419)) (node (node (lf 42333143965709) (lf 92369580261406) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 14295916691) (lf 8121131109)) (node (node (lf 99516339626131) (lf 13087801408) (lf 99516339626131) (lf 99516339626131)) (lf 434201) (lf 68725718605909) (lf 3522835)) (node (lf 981886983818403986) (lf 106115691421873) (lf 12986944727638820388896) (lf 3424597))) (node (node (node (lf 78582687194285503361908741) (lf 92368640737296) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127004935774343) (lf 14832738445) (lf 139104127590605)) (node (node (lf 87420906365063) (lf 12885426211) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 1761367) (lf 1007675)) (node (node (lf 1677910035) (lf 15301640259) (lf 1677910035) (lf 1677910035)) (lf 12685107355) (lf 139103322218715) (lf 3227943)) (node (lf 846763051944411276) (lf 1728707) (lf 107598382910851810972958756) (lf 3375457))) (node (node (node (lf 4764852231) (lf 92369177608216) (lf 4764852231) (lf 4764852231)) (lf 1044931881915941000) (lf 14966972615) (lf 7449976937)) (node (node (lf 792713258540826760) (lf 1335403) (lf 792713258540826760) (lf 792713258540826760)) (lf 106114751733905) (lf 66526426882133) (lf 1139548160517701820)) (node (node (lf 118207768879239) (lf 15772319828) (lf 118207768879239) (lf 118207768879239)) (lf 68723570745373) (lf 9298167940976811278492) (lf 3408183)) (node (lf 18144022470673) (lf 1630279) (lf 13208364209916567142438) (lf 3539301))) (node (node (node (lf 1677795335) (lf 10940022812) (lf 1677795335) (lf 1677795335)) (lf 7315267629) (lf 663569) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 15771959336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996881045) (lf 6376104027) (lf 3293443)) (node (node (lf 10268868744) (lf 15772450916) (lf 10268868744) (lf 10268868744)) (lf 139100905971869) (lf 105784551419033653416149022) (lf 3342663)) (node (lf 1335331) (lf 4765294601) (lf 7047274537) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 7315529805) (lf 1958123)) (node (node (lf 112710479126669) (lf 13087522846) (lf 112710479126669) (lf 112710479126669)) (lf 3154436111) (lf 51132995625029) (lf 8389566549)) (node (node (lf 99516339658901) (lf 125357211287616) (lf 99516339658901) (lf 99516339658901)) (lf 991297) (lf 68725987057749) (lf 3522841)) (node (lf 51129505521691) (lf 1153027620231151792) (lf 123709958095056) (lf 3359063))) (node (node (node (lf 13221568645) (lf 13087408144) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 5436465223) (lf 1135037413930401964)) (node (node (lf 113810124972175) (lf 1597603) (lf 113810124972175) (lf 113810124972175)) (lf 3288719377) (lf 12617969311018801217558) (lf 14020088513050675347548)) (node (node (lf 1677910023) (lf 1925187) (lf 1677910023) (lf 1677910023)) (lf 1548349) (lf 139103053766813) (lf 3195179)) (node (lf 990895282651824268) (lf 6778626117) (lf 128108474179749) (lf 3490145))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 14966972559) (lf 1657385143260479536)) (node (node (lf 936845489248239752) (lf 16912449571) (lf 936845489248239752) (lf 936845489248239752)) (lf 3557187603) (lf 53332287348761) (lf 210014909087806)) (node (node (lf 963853893275631750) (lf 125358687682646) (lf 963853893275631750) (lf 963853893275631750)) (lf 139101174472891) (lf 53332690034775) (lf 3391803)) (node (lf 35736342749201) (lf 5839052807) (lf 9076843046387410583718) (lf 3506535))) (node (node (node (lf 2751602697) (lf 10469531676) (lf 2751602697) (lf 2751602697)) (lf 11879686309) (lf 123159329751244) (lf 2056439)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (lf 846776247694688404) (lf 104576584825608357357961242) (lf 3416479)) (node (node (lf 32437673615379) (lf 15772467302) (lf 32437673615379) (lf 32437673615379)) (lf 4362592287) (lf 123710025162911) (lf 3457353)) (node (lf 811043) (lf 12101532535098593296392) (lf 8121032805) (lf 3375481)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (lf 8412490009117514285188) (lf 14027432133) (lf 8389501029)) (node (node (lf 918820095555379332) (lf 125354929586206) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702695) (lf 102762974726248130400632852) (lf 7852433461)) (node (node (lf 117110136316053) (lf 12885884992) (lf 117110136316053) (lf 117110136316053)) (lf 8120606745) (lf 68725987057693) (lf 3522845)) (node (lf 51129505521685) (lf 140750441906352) (lf 1859683) (lf 3490135))) (node (node (node (lf 11074183301) (lf 125353990062096) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 5302181903) (lf 7449927727)) (node (node (lf 113811198828687) (lf 14362632278) (lf 113811198828687) (lf 113811198828687)) (lf 4362477585) (lf 1108007568553951430) (lf 14020088509751603462204)) (node (node (lf 5838659603) (lf 1597560) (lf 5838659603) (lf 5838659603)) (lf 68723570860061) (lf 139103322218701) (lf 3326251)) (node (lf 86441664369572614550765582) (lf 55531042086981) (lf 1044961022799544484) (lf 3228003))) (node (node (node (lf 11208351879) (lf 125354526933016) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 6510223439) (lf 1657384043480219696)) (node (node (lf 82814444134824463330082835) (lf 11274838056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170899) (lf 66526963769429) (lf 141304224555201)) (node (node (lf 2214797333) (lf 14362280022) (lf 2214797333) (lf 2214797333)) (lf 106115557138605) (lf 53332690001951) (lf 3375425)) (node (lf 35736342732825) (lf 98531217821735768159698950) (lf 7047274597) (lf 3375473))) (node (node (node (lf 92919001325703) (lf 123155772080156) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 1728595) (lf 2056419)) (node (node (lf 46730922074117) (lf 123157382692916) (lf 46730922074117) (lf 46730922074117)) (lf 516119) (lf 14967070875) (lf 3547567)) (node (node (lf 87421711769747) (lf 1925240) (lf 87421711769747) (lf 87421711769747)) (lf 4228341791) (lf 1008928926708973774) (lf 3244363)) (node (lf 1859747) (lf 1679555) (lf 860201) (lf 3473785)))) (node (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (lf 6912532487) (lf 14832738501) (lf 8389500973)) (node (node (lf 1171471) (lf 11274616867) (lf 1171471) (lf 1171471)) (lf 11745419407) (lf 120960574963860) (lf 1024123)) (node (node (lf 117110136283269) (lf 14362001475) (lf 117110136283269) (lf 117110136283269)) (lf 4228358203) (lf 68725718491165) (lf 3178789)) (node (lf 85837127663781805736280084) (lf 680003) (lf 1876069) (lf 3490139))) (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 792726454291169416) (lf 14027448519) (lf 7449927727)) (node (node (lf 26940249612297) (lf 15302156388) (lf 26940249612297) (lf 26940249612297)) (lf 106114751783057) (lf 1108007568553853078) (lf 139104127525053)) (node (node (lf 87421443301523) (lf 123159530176596) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311901) (lf 139103053717661) (lf 3424565)) (node (lf 999903581552459926) (lf 125908377182341) (lf 61029942616103) (lf 3391845))) (node (node (node (lf 13356032135) (lf 10201530392) (lf 13356032135) (lf 13356032135)) (lf 1053944579064430754) (lf 663629) (lf 958515)) (node (node (lf 14161191059) (lf 123156577386536) (lf 14161191059) (lf 14161191059)) (lf 3557072917) (lf 8120967257) (lf 3162371)) (node (node (lf 84122707067016) (lf 15033262176) (lf 84122707067016) (lf 84122707067016)) (lf 139101174472877) (lf 6376087583) (lf 3227973)) (node (lf 53330676293661) (lf 127008023044231) (lf 860263) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 10469965852) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 6107619411) (lf 1859763)) (node (node (lf 83417800140907063963435012) (lf 15772057652) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228177943) (lf 1810525) (lf 3326223)) (node (lf 120409073885339) (lf 106115691307167) (lf 12986944728738600517712) (lf 3359055)) (node (lf 55528894275589) (lf 1794255) (lf 15638249640) (lf 3219847))))) (node (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 1679437) (lf 876643)) (node (node (lf 9887797121271134814221) (lf 98966650126366) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 4228259887) (lf 14698602707) (lf 8121131093)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (lf 991285) (lf 51133398294557) (lf 3178773)) (node (lf 981886983952621714) (lf 141300197744817) (lf 141302345490653) (lf 3473749))) (node (node (node (lf 9463472261) (lf 98965710602256) (lf 9463472261) (lf 9463472261)) (lf 127005338427527) (lf 15906480269) (lf 139104127590573)) (node (node (lf 96216999387271) (lf 12886237248) (lf 96216999387271) (lf 96216999387271)) (lf 8781505959783715618958) (lf 52232641470535) (lf 16980599003)) (node (node (lf 47830433718291) (lf 15302418532) (lf 47830433718291) (lf 47830433718291)) (lf 12819325083) (lf 123709890977949) (lf 3326247)) (node (lf 990878240020267148) (lf 1859779) (lf 107598678058756990325784612) (lf 3408225))) (node (node (node (lf 4764917767) (lf 98966247473176) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 16040714439) (lf 7449976913)) (node (node (lf 936828446616682632) (lf 1925283) (lf 936828446616682632) (lf 936828446616682632)) (lf 797232803100295312) (lf 48934106603545) (lf 1153060608667254972)) (node (node (lf 118208171532435) (lf 14228062292) (lf 118208171532435) (lf 118208171532435)) (lf 95507501207548606221221916) (lf 9298154428528259072156) (lf 3473719)) (node (lf 35736342749213) (lf 5839118407) (lf 9076870068535266394310) (lf 3359079))) (node (node (node (lf 1140924421) (lf 92369446043676) (lf 1140924421) (lf 1140924421)) (lf 3020201997) (lf 6510223377) (lf 811059)) (node (node (lf 1220629) (lf 11275272232) (lf 1220629) (lf 1220629)) (lf 103366241173668) (lf 8255152219) (lf 3326211)) (node (node (lf 17044376608787) (lf 15301804132) (lf 17044376608787) (lf 17044376608787)) (lf 139100905906333) (lf 123710025195735) (lf 3375433)) (node (lf 303139) (lf 12101532535098593296452) (lf 8121032805) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (lf 99517413499013) (lf 6241755205) (lf 1925347)) (node (node (lf 95118293049477) (lf 116558836432926) (lf 95118293049477) (lf 95118293049477)) (lf 7449468967) (lf 51132995510293) (lf 8389566517)) (node (node (lf 117108525703317) (lf 126456722931776) (lf 117108525703317) (lf 117108525703317)) (lf 335897) (lf 53332555767837) (lf 3277083)) (node (lf 33537051025429) (lf 140750441922748) (lf 140752589668572) (lf 3408215))) (node (node (node (lf 10000375941) (lf 116557896908816) (lf 10000375941) (lf 10000375941)) (lf 89464347790445215167578120) (lf 6376005711) (lf 1957999)) (node (node (lf 113811198713999) (lf 14227767331) (lf 113811198713999) (lf 113811198713999)) (lf 4362477613) (lf 12617996333166656798742) (lf 14020088513050675347516)) (node (node (lf 47830433718279) (lf 1597547) (lf 47830433718279) (lf 47830433718279)) (lf 35738222026781) (lf 123709890928845) (lf 3244331)) (node (lf 1302559) (lf 6778691653) (lf 130307497435301) (lf 3514795))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 16040714383) (lf 13577299093589848621104)) (node (node (lf 1204243) (lf 16912769148) (lf 1204243) (lf 1204243)) (lf 483379) (lf 8120901719) (lf 210014908956734)) (node (node (lf 963857191810515078) (lf 126458199326806) (lf 963857191810515078) (lf 963857191810515078)) (lf 103916399665309) (lf 6510338139) (lf 3473723)) (node (lf 53328528793617) (lf 6912794631) (lf 9076870068535266164902) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 13087506460) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12685025453) (lf 114912791199888) (lf 2023651)) (node (node (lf 46731190509587) (lf 13087703092) (lf 46731190509587) (lf 46731190509587)) (lf 103366241058964) (lf 14967087323) (lf 3449251)) (node (node (lf 10404224882845128286226) (lf 15436021862) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 532543) (lf 123710025097375) (lf 3490121)) (node (lf 1351843) (lf 12101532535098593280008) (lf 7047258153) (lf 3408249)))) (node (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (lf 1368103) (lf 14832771277) (lf 7315693645)) (node (node (lf 918828891648401540) (lf 15771877406) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819243183) (lf 102762974708232082422267924) (lf 16577781975)) (node (node (lf 99516339626117) (lf 138551351017536) (lf 99516339626117) (lf 99516339626117)) (lf 8120508441) (lf 68725718556749) (lf 3408159)) (node (lf 51131384602653) (lf 1597507) (lf 6913040483) (lf 3539287))) (node (node (node (lf 13221666949) (lf 15771762704) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 7449862223) (lf 909391)) (node (node (lf 927828394321764486) (lf 15033172003) (lf 927828394321764486) (lf 927828394321764486)) (lf 91880723694654925561987088) (lf 999917328870719638) (lf 141304224768189)) (node (node (lf 2080563207) (lf 16912449603) (lf 2080563207) (lf 2080563207)) (lf 35738221977629) (lf 139103322218653) (lf 3178801)) (node (lf 86441664369572064459407374) (lf 97926681115943859833552900) (lf 1062975421309026468) (lf 3309923))) (node (node (node (lf 13355835527) (lf 126454038577176) (lf 13355835527) (lf 13355835527)) (lf 1925295) (lf 663631) (lf 1007733)) (node (node (lf 10134659219) (lf 13087604776) (lf 10134659219) (lf 10134659219)) (lf 12550824083) (lf 53332287332377) (lf 17249042656)) (node (node (lf 84628054144109948558278664) (lf 138552827412566) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 106115557138589) (lf 6510338127) (lf 3408193)) (node (lf 53328528777241) (lf 127008023109831) (lf 66527500755045) (lf 3408241))) (node (node (node (lf 84122371432581) (lf 125354795368476) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 5839167571) (lf 2056403)) (node (node (lf 29139004465157) (lf 125356405981236) (lf 29139004465157) (lf 29139004465157)) (lf 319511) (lf 14698569883) (lf 3383707)) (node (node (lf 102815008792731) (lf 16912449643) (lf 102815008792731) (lf 102815008792731)) (lf 516143) (lf 1008928926708908190) (lf 3260747)) (node (lf 1351717) (lf 1794253) (lf 8121032745) (lf 3506553)))) (node (node (node (node (lf 2483200005) (lf 86871082516496) (lf 2483200005) (lf 2483200005)) (lf 88859811084653856798556166) (lf 15906480325) (lf 68726792429645)) (node (node (lf 17043571204103) (lf 11275624488) (lf 17043571204103) (lf 17043571204103)) (lf 16040452263) (lf 117112082825364) (lf 8389615707)) (node (node (lf 7822122132367603810436) (lf 14362894422) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8254906427) (lf 105181121531399715726917660) (lf 3227941)) (node (lf 85837127663781805736230924) (lf 811075) (lf 59930162274341) (lf 3277149))) (node (node (node (lf 2617319431) (lf 86871619387416) (lf 2617319431) (lf 2617319431)) (lf 1044931881915957412) (lf 14966989007) (lf 131407143362735)) (node (node (lf 82209907429036952849072140) (lf 15435874339) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751766697) (lf 9076798001593970114710) (lf 1153060609606910172)) (node (node (lf 118207768879251) (lf 125358553464916) (lf 118207768879251) (lf 118207768879251)) (lf 33538661785629) (lf 139103053652125) (lf 3506485)) (node (lf 999903581552459918) (lf 954875284410613892) (lf 13208364209916567371846) (lf 3424613))) (node (node (node (lf 7305658333200028598407) (lf 138548666662936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 6510223437) (lf 1007715)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 7852171285) (lf 6510288921) (lf 3187075)) (node (node (lf 10268885140) (lf 15772418144) (lf 10268885140) (lf 10268885140)) (lf 139101174472861) (lf 6376054863) (lf 3162439)) (node (lf 53328528744465) (lf 963883583311200390) (lf 7047274537) (lf 3506545))) (node (node (node (lf 756683911430455428) (lf 138548935098396) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218125) (lf 5839151123) (lf 1728691)) (node (node (lf 86321931657363) (lf 12080578612) (lf 86321931657363) (lf 86321931657363)) (lf 1396149972701069334) (lf 53332555817045) (lf 3522833)) (node (lf 102815008776339) (lf 105015844126878) (lf 12986944728738600517664) (lf 3490127)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 15638233256) (lf 3375485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25f61e584c90951 0x25fe49d84cb1279 0x25fc26a84c51295 0x1c403b801692ff) (w 0x45c10482ee9303 0x261634e86ce9307 0x11dc255498786f2 0x1ab433084909313)) (q (w 0x263633086ce9317 0x1f5c4c7c8030f79 0x264e21080969323 0x1e324cac35705d1) (w 0x203c3a14997901e 0x26662ac89868e87 0x1e9c4cdc8031001 0x14442bf86ad133b))) (q (q (w 0xa9405c499f8c3e 0x19cc33e85c89343 0x269631886cc9347 0x12524d3c6690955) (w 0x5a4d4c4770986 0x20324d5c1010222 0x26be3ff89ad901e 0x1a742b086b10d9e)) (q (w 0x4f40a080169363 0x26d609c84ac9367 0x12f24dbc4770986 0x1f5a25bc4b70ce2) (w 0x192c35684bd9336 0x26ee32f86d29373 0x9724dec66d0d7d 0x16fa4dfc37b06fa)))) (q (q (q (w 0x203c3f649c18b2e 0x45424e49c3901a 0x271e4078780938b 0x26ec2df49c98f1a) (w 0x272e3fe87729377 0x20344e6c80f0f49 0x125a4e8c583139f 0x131425489d39392)) (q (w 0x19aa4eac4770d0e 0x194a3f1c6f70fc6 0x1f743c949d78bb6 0x19942d349d98f96) (w 0x2776401878293b7 0x27343c649df8f4e 0x1eb24f0c4a9139b 0x1a7436547ad8f5e))) (q (q (w 0x27963f9878493c7 0x1b2a4f3c56d0971 0x27ae25489e98cc2 0x16124f6c6f3102d) (w 0x27be3c186ed0f4e 0x1b324f8c2f50d9d 0x259412e49f38d3a 0x27d60f782050416)) (q (w 0x1ffa4fbc36f0d9d 0x45443849f9901e 0xafc12e49fb90d2 0x27fe21386c493fb) (w 0x2342500c6130d89 0x1f52501c8d9022a 0x281e3e38a05901e 0x282647f8115128d))))) (q (q (q (q (w 0x1b3a505c11502c1 0x200c3eb4a0d8cae 0x1ccc3d18778941f 0xba2508c24907e2) (w 0x28560848a1385aa 0x10d621a843913d5 0x1b0a4f5c20505dd 0x196c24c4a1786b2)) (q (w 0x1ba439a44938926 0x263424b47358492 0x286e240849c9433 0x97250ec3650d85) (w 0x273c4c34a1f8d52 0x43c4784a218b02 0x9724fdc9fb021a 0x24d400b4a2384da))) (q (q (w 0x1f743c34a259196 0x179c42a4a278f82 0x28ae1b282e89453 0x1e2224cc9ef0931) (w 0x143442f49ef8f5e 0x7bc0f88240945b 0x28c63f987f0945f 0x1012519c9dd0fdd)) (q (w 0x9cc12e4a358a46 0x28e62b684b6946f 0x1b3a51dc80f0f8d 0x198c3674a3d8d46) (w 0x1cce3998248947f 0x1b34502ca051019 0x1bc637887f49483 0x1a6250ec5371439)))) (q (q (q (w 0x8141224a439466 0x26342554a45857e 0x1bdc3c6880d148f 0x51409f80169493) (w 0x293608681649497 0x220e441888d002d 0x22360a18145027e 0x22d448f89b31121)) (q (w 0x26cc4474a4f911a 0xe52528c91b1162 0x1fcc4024a5386be 0x295e28a86b094ab) (w 0x1bbc34e88050d61 0x296e34e86b094b3 0x1aba52ec1db0b01 0x26bc3574a5f8d3a))) (q (q (w 0x1bdc406899894c3 0xa6c14a838a8def 0x2996085816494c7 0x11142bac4f50ae9) (w 0x12a2533c1c10372 0x1fcc3c84a698aa6 0x12a4535c8130f23 0x29be3f9876a94db)) (q (w 0x29ce1f68a718f52 0x1fac3704a758b06 0x29e6001872f14ef 0x16c42da82790c59) (w 0x9cc13c824494f7 0xd8c12e4a7d8c5a 0x29dc3ba4a7f86a2 0x1ac253bc3f10006)))))) (q (q (q (q (q (w 0x1ac2540c6ed1002 0x2a162c28a83933a 0x1da2543c7eb0ee9 0x13ea544c7831006) (w 0x972545c1790a5a 0x18942d94a8d85a6 0xd4c1b3825c951f 0xd9e4e786ce86a7)) (q (w 0x392373c6e90dcd 0x19942d046e985aa 0x1e0c3de84911523 0x7c411447bd8dda) (w 0x2a563d6857c9527 0x2a5e4cc8559102e 0x284a54cc7af0f29 0x1a743564a9b820a))) (q (q (w 0x2a7e3538680953b 0x1a5428780fb0929 0x2a8e30a86ac9543 0x24324f0c9e10afd) (w 0x11dc2544aa5875e 0x2aa62308584954f 0x15fa555ca830afd 0x1ebc3b74aad939a)) (q (w 0x1c3637a870c955f 0xe541c9835b137d 0x2ace23385829563 0x201255ac3af0921) (w 0x1ab42498ab793ca 0x16cc2da86130752 0x198424a4ab98d1a 0x1bcc40287890d62)))) (q (q (q (w 0x1bbe39e873f0dde 0x1b8637186e10005 0x2242371c68d0ddd 0x23da377c5530ab2) (w 0x104435646f3875e 0x1cfe07384928e7b 0x5a3a4c6f50e91 0x88c12e478985aa)) (q (w 0xe2c1b586cc9577 0x19261548649157b 0x1d020d5c1770355 0x29e412446f58dea) (w 0x29e653885848e83 0x92255fc46107cd 0x2adc24a472f8e5e 0x197c2d04ac18d5a))) (q (q (w 0x1dd63ba83f09587 0xbba562c34904b9 0x2b262d38ac783ee 0xd861b0834f04b9) (w 0x200424886610d61 0x1f6a376c6ed0f06 0x2b363d58acb8fba 0x2b3e1d785e907cd)) (q (w 0xba2568c98f0ed1 0x152c50c427584ea 0x1db63ee876c9433 0x2a2424b470b8e16) (w 0x2b5604481ac95a7 0x124256bc6270b65 0x1b740014ad98a16 0xcb41c546dd8dbe))))) (q (q (q (q (w 0x27b436546df8552 0x11dc53447958f2a 0x2b6e287857e93db 0x278256ec2310715) (w 0x156444749e18aa6 0x39c27e849c95bf 0x2b8e016801695c3 0x26c2572c3bd0b69)) (q (w 0xe400b4ae786f2 0x2bae0ba81a895d3 0x160a047c08f0359 0x128a576c4af139a) (w 0x154c46d4aef877a 0x32c046846c95e3 0x106c2364af3818a 0x127257ac0cb018a))) (q (q (w 0x13f43564af78a7a 0x18741a086ae95f3 0x2bee030815a8683 0x272e1f889cb0f41) (w 0xe0a05cc29d0171 0xd545624afd856a 0x16d420f85b2958b 0x2c06240849e95ff)) (q (w 0x1b3a581c80f0f75 0x1ac2582c56106e2 0x146c4d48b07956e 0x2c26347834301f6) (w 0x1932585c26d0429 0x19942df4b0d9482 0xaf45624b0f895a 0x26a2588c393071e)))) (q (q (q (w 0x2c560798b138a36 0x1b0433c826d05cd 0x11941f64b1784e6 0x2c1e58384949633) (w 0x1a3434e8b1b8a36 0x2c7e05580ca963b 0x1252590c6310d95 0x5ac5084b238a36)) (q (w 0x2c0c4064b2582d2 0x2ca65028652964f 0x1fcc4094b2b8d96 0x2cbe52a87be965b) (w 0x12d2598c5a90d5e 0x276c24b4b338ad6 0x1ab259ac691075e 0x272424a4b378cbe))) (q (q (w 0x1a3458a4b399312 0xd644bc8ac4962b 0xd2c1ad825c9677 0x2cf61d485b68697) (w 0x2a9459fc691092d 0x18c42e24b41921a 0x1abc4fc87c69687 0x27e62cb86150b82)) (q (w 0x2d162e289d90959 0xb9a4fcc68b13f1 0x2d1e12782d3042a 0x1c2e1f6870b02ad) (w 0x28425a4c4470c85 0x296a5a5c63b0c7a 0x1fcc3ec4b4d8a36 0x2d463e4864d169f))))))) (q (q (q (q (q (q (w 0xdcc1bb855b1421 0x1b2c217840d0c3a 0x204c329864d0d9a 0x1f2440787f30faa) (w 0x1a7410c85c50f8e 0x290432947c78c62 0x18545a885c09483 0x2d4e027816296a3)) (q (w 0x2d5634e863113f1 0x130c4d489c90959 0x2d425abc4770796 0xbaa5a8c5970c62) (w 0x2d6608881650056 0x26ca5adc561130d 0xf2c2e24b5d96b2 0x2d864c8864c96bf))) (q (q (w 0x19325b1c6310b7d 0x197c2df4b658c62 0x6e42b4818496cf 0x1fcc3df4b698382) (w 0x1acc59785a28f7f 0x7e6345862103f2 0x1f22310ca270b41 0x271c40646b3965a)) (q (w 0x289e34e8b2a938f 0x2da23e5c7dd0f95 0x43408089ab0096 0x2cb62b685909657) (w 0x7e25b4c54b130d 0x2843a041f9868a 0x6d40b48167013e 0x1aba04fc1c50366)))) (q (q (q (w 0x185459840a18c2a 0x158444d4741875e 0x283c32a4b3192ae 0x2dae32f86ce941f) (w 0x57a3e0c7dd0f81 0x283a3eec1630052 0xbba507c80108ca 0x4044c04b6d821a)) (q (w 0x1daa5b7c16302be 0xa541c9476b969e 0xd5456289bf16e3 0xe5416189be96e7) (w 0x2ac1534b75871e 0x2b145b989bf057a 0xba25b9cb7506aa 0x13f407386c30cf2))) (q (q (w 0x1fc25bbc491092e 0x295634c86b114aa 0x1fb25bcc6830d3a 0x1a642578b7b932e) (w 0x2de25bec4cf0796 0x2e062628b7f8a36 0x127425180e315d1 0x270e4e1869895d3)) (q (w 0x2e0e34c8b7b0955 0xcaa5c2c4c508ee 0x29ac4c44b8782ee 0x2e2e4e189849713) (w 0x2e36014802b05dd 0x21725c7c0e7158d 0x12525c8c30f0622 0x1252519c6991466))))) (q (q (q (q (w 0x146c23b8b5b138e 0x21f44aa88990d1a 0x271e073897b1412 0x298c114805916a5) (w 0x2d4c5124a63845a 0x2e4e08081110622 0x28925cac31112e9 0x4045c980590622)) (q (w 0x2b8c24f4b938222 0x1fa571c67f05aa 0x14bc2c5809b0192 0x2b8c1758b5915d2) (w 0x25522c5c165126a 0x2d74525889916b6 0x2e5e49a82e30056 0x184c30a85b712cd))) (q (q (w 0x20e42fa84650caa 0xb5400b8981005a 0x20445cb82eb0cfa 0x296c40088030fae) (w 0x162c4a3851b0d1a 0xd54196822d02ca 0x21f41ac897b126a 0xa5402c8b9986ae)) (q (w 0x57c4ba8ac5053a 0x25d456282950726 0x298e5318b930622 0x2e4e0ad804f0451) (w 0x8b45c98b531355 0x8a25a9c29b126a 0x2502114c29b00b2 0x18c42e04b938c62)))) (q (q (q (w 0x8a41888b529737 0x1e32114c22d14c6 0xebc25685a71606 0x28723c6c5970796) (w 0xa5c5114a1d8daa 0x15845c48b5a9447 0x2c8c43e4a638272 0x2c0e34680e7021a)) (q (w 0xbba5a9c0510b99 0x2e761aa839504da 0xba417782d31445 0x1fdc34c4b9f872a) (w 0x127a3b7c76f0f5e 0x1a1c5c24ba1822a 0xb1c23480c69747 0x26ac202809b00a6))) (q (q (w 0x149414b827302b2 0xe541c78b9f0a6a 0xd6450e86c30d82 0x2dbc1634ba58daa) (w 0x2c5c12e8329174a 0x2e7c1ca8111052e 0x24d44bd8359071e 0x2e965ca822d0622)) (q (w 0x1b545d3c31112f5 0x12f432a4ba5974a 0x130c4e34ba98d5a 0x17424e3ca0912aa) (w 0x1a5c31783c30b36 0x1014318842912de 0x15ac2c48587144e 0x271c25b854b0ace)))))) (q (q (q (q (q (w 0x24d435589bf0126 0x20e42328ba90c26 0x2824346887d0a36 0x10842db43c38d3a) (w 0xb9c140867d012a 0x1f741c383c30422 0x184c4d58051022a 0x11945d4861512ce)) (q (w 0x24d45b7883902c6 0x1a34086887d0a36 0x1a7416c815f1412 0x19fc25d89c6812b) (w 0x2541738b2b0ce6 0x1aac12783550422 0x58c4d5804f00a2 0x11945d4861512ce))) (q (q (w 0x146c49a8b6f1072 0x2824346810d10fa 0x25634e82d902be 0xa642d985d10bf9) (w 0xb9c16386730cfa 0x20443664bab8716 0x2264317880306f2 0x1ac459582a71002)) (q (w 0xcb41a48ac50712 0x13c346804b0d3a 0x21f428d89351356 0x200616c8a09021a) (w 0x25bc2d585ad0b95 0x289c20286310852 0x159c2b585890b0e 0x2cac4e384b70a96)))) (q (q (q (w 0x2eac16382550532 0x24c1e188010716 0x2ea430a8967012a 0x1a3402784650a36) (w 0x26ac028883910fa 0x2dbc08681151412 0xb640af81630fba 0x24e34e89350d56)) (q (w 0x4444d98a4b138d 0x24d435582d9012b 0x1341c48b9884ab 0x2e343c443c382ca) (w 0xb42da442985d2 0xb542e88a250bfa 0x161e17586730cfa 0x1a342d68ba1128d))) (q (q (w 0x25bc358859b0b96 0x6d40db8219031a 0x1ffc3948719045e 0x203c3ad83790ac2) (w 0x206444c895501c6 0x2d745258017101a 0x7dc1718213172e 0xf0c04e82a50b0e)) (q (w 0x134214832d158a 0x21f412a816500c2 0x48c34e8935045a 0x2934026842884ab) (w 0x2da171c357021a 0xf7c525814300ee 0x59421483c30892 0xb8c12a805b1356))))) (q (q (q (q (w 0x2de49a8b950452 0x255435689af16b5 0x26cc525851b1132 0x59443e81111412) (w 0x1a7449a82d9149a 0x2d6c1968a6084ab 0x8544aa889905de 0x20e450786ae8787)) (q (w 0x161e5c68077065a 0x161c4d98a4b0785 0x1854345869d126a 0xe2a1e1c15912ce) (w 0x2e3413689b306fe 0x92c127835505de 0x185412a81590786 0x8b405b89670d16))) (q (q (w 0x184c5d440b7926a 0x1a3428d84650126 0x434504883910fa 0x8b405b815f16de) (w 0x1a7449a8b9505b2 0x2de1c48b1e8127 0x2e12049c5f50125 0xc4404942558ac2)) (q (w 0x9b633e82e68127 0x58c526809502c9 0x25649a86ab05b2 0xfba2c3cb0b05dd) (w 0x19f4175458988ca 0x1e2634b85d08b57 0xf0a400c4811741 0x259c11683550bd6)))) (q (q (q (w 0xe545c685868787 0xf0e0ac822d0786 0x108c2c3c4190b25 0xb42d585b70c5a) (w 0x1b9c00145eb8056 0x67c0418b248dcf 0x2b9a0cec1c5033a 0x130c5314a0f8a36)) (q (w 0x101421e80c89617 0x16b4291809b0b96 0x251c5d0849d0772 0x8644b7859b1616) (w 0x20344078729045e 0xa841518561130a 0x17d458882bd06d6 0x38c17581f700fe))) (q (q (w 0x5c44c895505aa 0x2b142f589b31496 0x8a41718429173a 0x8b40ac804d0786) (w 0x24d404986ab172a 0x2ea203fc09500c2 0x17bc30a84650d3a 0x21f428d868d12ce)) (q (w 0x25bc2cd87888453 0x152c513862f0c62 0xcb458e422f896e 0x84413985b68787) (w 0xe3c1ca8297058e 0xf2c4b7859b0786 0x1da41f783ed0752 0x26a426187831006)))))))) (q (q (q (q (q (q (q (w 0x1194117895508ee 0x13c02882290bea 0x20e443e868d0a36 0x39c0868a091356) (w 0x8b403f815f16de 0x18449a809305b2 0x1b41f7407f812a 0x2e94188807e8127)) (q (w 0x26ac4c0816480ff 0x8a61598838812b 0x13409f8a2500ee 0x146c4d88898845f) (w 0x25544a389bf0d1a 0x8bc1b5897510fa 0xe54196835706aa 0x1fc0b282a90726))) (q (q (w 0x101423480c8845f 0x2ba429785230136 0xa845ac82eb1072 0x24d45628ae30566) (w 0xd541ab839312ea 0x59402682a9072a 0x2552117c07f045e 0x146c34688991362)) (q (w 0x21f44a389bf1496 0x4541b58975126a 0xd5c196822f0222 0xaa41c9839506aa) (w 0x2dbc114422f80fe 0x1fc1178229926a 0xaa41ca835912f6 0x2c2c44c422f80fe)))) (q (q (q (w 0x51409f80948787 0x2bc20e8a34812b 0x251c2c5849f093a 0xd5456288991616) (w 0x2604214813d01c6 0xb8c4ba8165009a 0x2544aa86d512f6 0x26cc4e340af926a)) (q (w 0xb8c04a80af0222 0x24d411482b31072 0xb64116822f0daa 0x32a03fc07f0552) (w 0xc4403f4095814a 0x2be10982ea80ff 0x1fe03f83091229 0x2c8a071c5970b81))) (q (q (w 0x1a1c23b84c51486 0x1f6c37886988453 0x9d613a82ea845f 0x1fa171cb4f0fe1) (w 0xcb4563407f8622 0xc2418889148853 0x17ae1e5890e8b17 0xe0a378c75b0eb1)) (q (w 0x119432a472986e2 0xf2c2cb85c28eb3 0xcf428d8a588f07 0x434581887d0f0a) (w 0xd5c5c0883c8f0b 0xf2c5a24789865a 0xc3c42e47db8c62 0x20364df83928fe3))))) (q (q (q (q (w 0x1d0203fc07f1721 0x1acc36847418d1a 0x26062618988926b 0x206a3e4c7f30f91) (w 0x11dc59149a988ca 0x232a4d5c683098a 0x127203fc07f0622 0xd3412e49b18a62)) (q (w 0x1a0c5c549b386ba 0x28d623b8b38938f 0x594525c02d093d 0x1c663ad871894b3) (w 0x23fa530ca611309 0x1fc563c3030622 0xfc4543875c80ff 0x19e430586c08ebb))) (q (q (w 0xd641c782e9173e 0x2c5c50f86c2950f 0x2ba61d7896895c7 0x852595c2d5029d) (w 0x268213bc03104ee 0xcc4c949a1889e 0x15602a80b89327 0x190205cc1ef04ed)) (q (w 0xe8c1f042778c1a 0xf7e1d183de87c3 0xf021dfc3a1077d 0x7c411543c18742) (w 0x190630686428457 0x18b2315c60b0c55 0x7bc10a462d8c16 0x190e0f78a22842b)))) (q (q (q (w 0x2652511c60d1691 0x180c3114995821a 0x2ce633982e88c47 0xeda10fc1e9043d) (w 0xe6c1ea43b78732 0x7fe0f381fe87ab 0x80a2ccc6070b31 0x79c100420383ce)) (q (w 0x27b626089ec8403 0x2c8a3c1c5d90f05 0xd8c58b4b238d1a 0x29f63058a7c962f) (w 0x2d4212cc259168d 0x17545aa4b458baa 0x9563438254968f 0x10d24cfc68b133d))) (q (q (w 0x1a3456044358abe 0x1d062f487409583 0x2d2a3edc5dd0fb5 0x17544fc4b498c0a) (w 0x1f1e2ef87c693f3 0x92001c6e50005 0x1c0406a40258dd6 0x1bae38180d48dcb)) (q (w 0x92206ac70501a9 0x1cb412447018e56 0x92639882488e07 0xc82382c74d0641) (w 0x1dcc1f843218e9e 0x1cb63bb83f08e57 0xfc2398c77907e1 0x1df421d43f18ef6)))))) (q (q (q (q (q (w 0x10ee3bf843a8e9b 0x13b23a7c79909d9 0x1e6c27647738f3a 0x1dde3da859889db) (w 0x16623bcc7b90b31 0x1edc2cc477b8f66 0x1df63f2866a8b33 0x19aa3bfc7e70cd5)) (q (w 0x203c3a6466b8fd2 0x9640180248e9b 0x1c12372c8030dc9 0x200c3a747059006) (w 0x1df6401877c8e9f 0x1baa3bfc7f30efd 0x1ebc21d46eb8f5e 0x1dce3d787728877))) (q (q (w 0x1bfa38ac75b0e29 0x1d6c06a46ff8eb6 0x1d6e3fd875e81ab 0x1c0a380c7fb0e01) (w 0x1ff439547038ffa 0x1d7e3fe877a8e57 0x1c7a384c7eb0e11 0x1fac392471f8fd6)) (q (w 0x1d2e3f5874a8e4b 0x1dda3b1c7eb0ec5 0x1f4c12447778fd6 0x1cb63e9872c8493) (w 0xa388c7a30e21 0x1e8c39840038f46 0x1bf63a986fc8e63 0x1c9a389c7530e25)))) (q (q (q (w 0x1d4c37d47278ea6 0x1c6e3a9871a8df7 0x5a3a9c931002d 0xe9400b43fb87f6) (w 0xe861d08016874b 0x5a3bdc8a9002d 0xe5c00b4799925e 0xe8e1d18016872f)) (q (w 0x5a1d3c3a7002d 0x100400b43f587ea 0x1e6e46b80168803 0x5a3cec927002d) (w 0x241400b47a39236 0x1ece49c80168f5f 0x5a3dac91f002d 0x213400b47b79256))) (q (q (w 0x1f4e49180168f73 0x5a3f2c8ef002d 0x21bc00b47e7905a 0x5600a8404802f) (w 0x10123f4c8ad0809 0x44202400b8016 0x101646387e88023 0x1dea3a9c8c70ea5)) (q (w 0x23143cc477b83ca 0xe5e45583968f33 0x1de21d3c1f5074d 0x7b42cc477983da) (w 0x1d7e0f6875e8b33 0x1e6a3bbc1ed0eed 0x22f43ce479b913e 0x1e8e45887a28f3b))))) (q (q (q (q (w 0x1eca3d7c8a70f5d 0x22d43da47b3919e 0x1ede46087b68f6b 0x1f4a3dcc8430f71) (w 0x228c3f247d39172 0x1f9e41187e68fcb 0x2df200bc865002d 0x17643c647e98bc2)) (q (w 0x9d401582148f1b 0x5451247eb85d6 0x1fce4ba800b0022 0x1b0a050c68b0141) (w 0x1ab23fdc62b04fa 0x266c0d980a10322 0x2d6c40c88110e32 0x185434e856106f2))) (q (q (w 0x82c16a82ea8ffb 0xad430a87589007 0x1a1c342893e8eb3 0x11fc1e686e0901f) (w 0x23e2411c4ab095e 0x824175482d8c62 0x21be2628988909b 0x1afa454c4c514c5)) (q (w 0x12141d047fb8ff6 0x1a1434488f6915b 0x1ff634587fc91af 0x119434c82e30ca9) (w 0x135c4a342e38be2 0x24161d484a091df 0x1a6c2e8862f0d99 0x137c554491b8cea)))) (q (q (q (w 0x28e37e80a2923f 0x1bf614b82a10189 0xb4c491c03505cd 0x2e40d6425984b2) (w 0x2cdc2d1492785de 0x24ae345898f1336 0x24be23d847914ed 0xfba498c0f30925)) (q (w 0x3cc24c493988c2 0x29e41f74a778a1e 0x2aa60fb85a694f3 0x124407386651591) (w 0x263c564c6910926 0x9cc50f4b3793ba 0xba250fc6c70d86 0x97212cc2d304b2))) (q (q (w 0x1b825a5c2c3057a 0xdac1c54125824a 0x18c410c85c0969f 0x153c51e42198b2e) (w 0x116422f83f096a3 0x2d5633c86c488b3 0x47a5aec6170c95 0x1a6c3614b6f806e)) (q (w 0x2df62be86cf09fa 0x2e1630186050c99 0x1a9c2b884871515 0x2e2e38687e09517) (w 0xb54244814701c9 0x188a5c8c10502ea 0x15fa3e7c7310f9e 0x153c5a88b97939e))))))) (q (q (q (q (q (q (w 0x13fc2484b9989fe 0x2e7e2a7857e973b 0x108c3154ba589fe 0x2eae4c684948847) (w 0x1e9c3d289dd135a 0x140c5cf4bad8afe 0xde42ac86d0973f 0x2ec608d849c975f)) (q (w 0x1dac1f74bb38a7a 0x2ed608e849c8ed7 0x2ede2b985710fe5 0x1eba5b1c59716c5) (w 0x2ee60058011002a 0x2eee052808b0189 0x22ea1bac3750d9d 0x2ef60f381ed0b46))) (q (q (w 0x2262092c12d0249 0x1c640d9412d8ab2 0x18542d04bbf9032 0xe7c49289371783) (w 0x1abc4bb4bc38732 0x2825e2c6030c12 0x1d441a34bc78d3a 0x108401983c0868f)) (q (w 0x1d4608d81ad0942 0x1ac25e4c6090d59 0x2f3619a8bcb8d42 0x2f3e34586151539) (w 0x28925e8c4ef0a89 0x1b325e9c1470292 0x12425eac2870512 0x1b425ebc39d0732)))) (q (q (q (w 0x168a143c2870512 0x180c5e442898c0e 0xcc61988bca9793 0x21fa5e5c7c10fe9) (w 0x16825ecc35906ae 0x104c2d44bdb8b2e 0x18143654bdd881e 0x1a943674bdf8c12)) (q (w 0x2f8e20985a097c3 0xa225f2c4810941 0x12045d842898c06 0x2fa656186ae97cf) (w 0x15fa5f5c0390741 0x443ce4bed8ab2 0x1fda5f7c00b002a 0x233c59d4bf1955e))) (q (q (w 0x7bc5f54b3b86b2 0x2ee64898bb897d7 0x15125f9c6a50d99 0x1fd25fac49f083a) (w 0x1d8c3ba4bf78f96 0x443da4bf987aa 0x2fee4a980150016 0x29c62c18a7107dd)) (q (w 0x1242539ca730b09 0x14b43f94bfd88f2 0x1aa43624bff8a7e 0x300e1eb85d09803) (w 0x1ab4597cb2f0b41 0x3016345861f0812 0x12da603c3770e65 0x10741e04c09878a))))) (q (q (q (q (w 0x424605c49d093e 0x2e5c4c24c0d800e 0x12d402d814a972f 0x1a74555414b8972) (w 0x107400583c0981f 0x1cc2608c49d093e 0x1dd2609c5570a9e 0x169260ac5570a9e)) (q (w 0x3cc5d645a58cb2 0x11e45ce4c178a1e 0x30661d48a70973b 0x2b1260dc43d08d9) (w 0x2dd45b98b110546 0x2dd62318a7096e7 0x30760f981ef05cd 0x219260fc67905d5))) (q (q (w 0xcb4376486586ae 0xd5c1774c21966e 0x223c5b9882e9847 0x124a612c8b1128a) (w 0x277c24a4c2793be 0x248e49182e89853 0x1b2a615c4890749 0x312616c57f139e)) (q (w 0x273c4c24c2f814a 0x30ce09488909863 0xf5261ac4410c81 0x187c2d04c378eca) (w 0xf0261cc68b075a 0xf141f34c3b883e 0x30863458c20987b 0x7fa61fc6130d69)))) (q (q (q (w 0x198452a4c4184d2 0x1ea4518869894ab 0x111425983de9887 0x37c0c344b380b6) (w 0x5045ac879a988b 0xfdc2a14c47827a 0x1eb43fb45438a92 0x312608a82e88a93)) (q (w 0x2aca625c30711a1 0x4345154c4d83be 0x135456d4a2b8ce6 0x313e08682e895b7) (w 0x26e6318869d1371 0x282628c77d1021 0x1ff2629c8111336 0x68c04d47fd8272))) (q (q (w 0x32c138802f084a 0x1a74586402f818e 0x11dc51941a38c2a 0x2c5c1634271898a) (w 0x28ce1ac8395052e 0x2a1a586c11102c9 0x178434c4c558daa 0x3166501815e98af)) (q (w 0xba62dc5310945 0x4403880a908d2 0x4441c7879b1466 0x239462a83590202) (w 0x14d429286d5113e 0x315618388e69467 0x2b8a519ca3311a2 0xd641c78395052e)))))) (q (q (q (q (q (w 0x28cc473830711a2 0x28ce36a889f11ca 0x239a62ecacb0c95 0x31864698c5f861a) (w 0x1fbc34c4a339466 0x319618688d298c7 0x1dae232876b0eb1 0x318a633c4d90d31)) (q (w 0x31545014c63931e 0x51446d4a0382ca 0x219c3cd89dd1356 0x1a6452681110fde) (w 0x23a4346830711a2 0x35c07384d91466 0x4346254c6982c6 0x219a635c22910ce))) (q (q (w 0x31b619683571702 0x280c4738c6902c9 0x31a62f888e69407 0x1645494a039406) (w 0x28cc63588e898df 0x31ae473815f01ce 0xc1c4688c6d1719 0x13409e879b11ce)) (q (w 0x234c51988e918d6 0xfaa635ca0318be 0x2c2c4424c6d875e 0x31ae51988e918d6) (w 0x12ec2b5805107c1 0x50c4f34c718972 0x37402583a493cf 0x279c0e0815f0fba)))) (q (q (q (w 0x22140a1856d18e7 0x18c4470869706f2 0x227c4e386cb06d6 0x1a643f689ad0d3a) (w 0x31ca63ac68d09b2 0x227c1bc88850286 0x50c6044c7386d6 0xde417988850b8a)) (q (w 0x1b24639869711c2 0x312a604c54b1406 0x4fc33f83a5015e 0x12dc25a804d02b2) (w 0xfb41d783c511be 0x280c030889f07de 0x2be42c6489f89b2 0x1a5c44f84530c8e))) (q (q (w 0x3024366863111c2 0x26b45578c750a96 0x1fb43fb899b1476 0x239c26c86990fde) (w 0x1a345018c6b11b6 0x227e51988e90d3a 0x227a46fc04f16a5 0xb45d0489f98d2)) (q (w 0x311c09e867f0f36 0x1fb44d68b5b110a 0x316402685f10d32 0x2364501830711a2) (w 0x28cc4748683113e 0x28ce47388db099e 0x13409f802d0f35 0xc1c4688c591002))))) (q (q (q (q (w 0x236450188e71466 0xbdc2e1489f913e 0x28ec25484af0cca 0x26742c04a03932e) (w 0x15fc4e684aa9467 0x2be630985a0939b 0x2d4e34c85490b05 0x261434e8a811021)) (q (w 0x30262f886989503 0x2d4e2f8846116a5 0x160a623c07702c9 0xad43944c4b88c2) (w 0x26b44f884aa8e53 0x119c32a49f1932e 0x1e6c16a899498b3 0xd5c0af804d171a))) (q (q (w 0x57a634c10d149a 0x31a46304c6b821a 0x1e6a639cc5511a2 0x59409e814100ee) (w 0x5040b14c7582be 0x16fa63cc07118ef 0x1b4263dc6330792 0x4043cd4c7d8c62)) (q (w 0x31fe63c8c750222 0x32063298acd0b09 0x76c4428c7f1049 0x5140b14c7f8392) (w 0x21ba642c0711907 0xcb461f486f8272 0x84c33e82ef0b66 0x4040af4c3f815e)))) (q (q (q (w 0x30fe0888c3e990f 0x322664387dd0f35 0xcb41ac8a5b11d1 0x284e0808a129917) (w 0x1784646c69711c1 0x236c0b180510976 0x125434c847508ee 0x1e9c3d489dd1462)) (q (w 0x39c34384d515b6 0x143c63f8c8902be 0x12dc0288162991f 0x3224647854b15e2) (w 0x2bc423b89cc9913 0x268c4704c8f91b6 0xbfc49182170b7a 0x1a6431786630ba6))) (q (q (w 0x28c46458baf0d9e 0x1ea43a4899b135a 0x2b6c3d887a70f4a 0x1e6c442855906f2) (w 0x323c0a2813f0286 0x13543438c890246 0x317c46988d90a1e 0x2344639886718fe)) (q (w 0x239c44f88dd18aa 0x2b6e1ac8c608b7b 0x196c46d8af113e1 0x58434c81450cae) (w 0x1e943d480611462 0x11842f8858514f2 0x219c63f88e709ba 0x2ecc1d48beb09fa))))))))) (q (q (q (q (q (q (q (q (w 0x19fc16a8ba1138a 0x227c46e82e905de 0x315446885bd022a 0x2b6e62a88d115b6) (w 0x16b601c85ad0429 0x15540af81411109 0xf2c1f387671406 0x45444f88dd0992)) (q (w 0x23442de8ba10752 0xb40b24a0398aa 0x317e0a281609767 0x17342aa87e911c1) (w 0x16c02c88db110a 0x1fa609181450282 0x20942f084631405 0x237c03888db11c2))) (q (q (w 0x16b43f481610972 0x2e8408a889f11ba 0x1a0c2de8c5511a2 0x23441088adb11d2) (w 0x1340b247e998aa 0x19844e648e182be 0x32345784a039556 0x1a745bc8aab0bc2)) (q (w 0x219c63f84dd0d06 0x239c18688d318d2 0x271417484fd065a 0x227c46e86710ce6) (w 0x315446885bd022a 0x219a630cadb11d2 0x7440e488d318d2 0x31ce34e85591556)))) (q (q (q (w 0x2bc463fc14302bd 0x31d441284630afa 0x20243d68c73110a 0x454196869d0d62) (w 0x137456d88e90d06 0x315446885bd11ce 0x1fa2412c89f11ba 0x227c20e83c117a2)) (q (w 0x2fac01c867d15b6 0xb54177867f1742 0xba418688d318d2 0x16f463088e7022a) (w 0x19fc4e28c5511a2 0x23442de811505d2 0x31a463247e998aa 0x227c46e851510ce))) (q (q (w 0x23444738adb11d2 0x20943f4486798aa 0x9d410a47e990ce 0x20964ee8aa084eb) (w 0x1a62433c6270d89 0x4e451a4885941a 0x234e3d2857c913f 0x169a506c0e715f5)) (q (w 0x27c2578c49705ba 0x2bc257dc7a50cae 0x2bc634889dd131e 0x27b255ac6911569) (w 0x166c2d94bd1878a 0x31864cb84aa98ab 0x3196085807702b5 0x2a4c05582950189))))) (q (q (q (q (w 0x24c61d789309527 0x239a1b3c3670afd 0x18dc3654c698626 0xf1c21a874c98e7) (w 0x10d64d689970c6e 0x312a3a6c9d90b7d 0x184c62e4c758f4a 0x1a2c5e04c5d8f56)) (q (w 0x28143254bc18b2e 0x3226240849a940b 0x15f2043c0870049 0x2d2c1c54c8b88c2) (w 0x1fa46348844991b 0x31a60358588908b 0x2c3e4cb8a3b161d 0x6ca647c76707d9))) (q (q (w 0x1acc3664c918322 0x24c626d89309927 0x125a64ac4770fb5 0xebc2494a919522) (w 0x17542d14c9789a6 0x11f44e64c998b2e 0x139427584949937 0x13ae09884ac89cb)) (q (w 0x24942f38c631785 0xe3c19386429787 0xdc24e4c63872a 0x1ec5324c9d8936) (w 0x32860eb8584993f 0x328e286868d17ad 0xbbc17482d517d5 0x329e06c8396994b)))) (q (q (q (w 0xe741cd84c709d5 0x143c0ee857e89d7 0x2f5a654c4c10aa6 0x329a655c68d0a36) (w 0x73c5594ca78226 0xe5c109862a995b 0xba417782d504f2 0x32be088839684f3)) (q (w 0xd6436282790202 0x13e41fb830711da 0x23b213cc93709e2 0x1aac5e14cb1860e) (w 0x200a659c2790d06 0x174c61f839701b2 0x1fa43f788090d32 0x14344ee89ef0622))) (q (q (w 0x273261fc6831946 0x328e09c85550392 0x30fc65ac9c51231 0x13dc27882791966) (w 0x32d213cc30711da 0xc1c476827909aa 0x127213cc4f109ee 0x30fe26c8919194e)) (q (w 0x163a659c3071265 0x1b3265ac4f109ea 0x1a6435682f10c8a 0x27744f787ef1012) (w 0x26544368cab0a36 0xe744d687e30592 0xbc634e8683073e 0x5ec1ab8983072d)))))) (q (q (q (q (q (w 0x32ac43683110fd2 0x271448c82f10f02 0x23b465a86d5126e 0x9e44908c3f1966) (w 0x5ee49984f109ee 0x212c13cc3131265 0x2afa0bdc17b05e3 0x13de1cc839b0be2)) (q (w 0x26d2322c3131095 0x240a4dac39d0736 0x24cc0bd8c3f861a 0x32ce10582ee82f7) (w 0x17225f8cbf107d5 0x27245eb4cb58462 0x272634384c5136a 0x2f5e19283570309))) (q (q (w 0x23525e5cbcb0b4d 0xbbc1048cb78622 0x32e6653839717ae 0x329c65c80df02bd) (w 0x32e634b84ba994f 0xbba06cc0d9195d 0x200c5eb4c6398c6 0x17b45214bd79966)) (q (w 0x13641ab886d1956 0x1a62655cbd7124a 0xbbc0fb85ed1796 0x13641cf83991956) (w 0x2f5c4928ca71232 0x8241cb4bcb81b2 0xd6417482ef05aa 0x23b406c8bcb126e)))) (q (q (q (w 0x5ec18887e9060e 0x329c47640d9987e 0x36434386891232 0x1b1206cc17b187e) (w 0x364322417b8a7a 0x1fa631286c481b3 0xe3a3e2c6f50f89 0x111425d4bcb864e)) (q (w 0xa5c51b44458972 0x24b4455838f072a 0xe741cd84ac946f 0x329e03e815a97af) (w 0x127a06cc0d91265 0x127220ec49d083a 0x1a744fb4bf597ea 0x32be29784a29957))) (q (q (w 0x32ee25a805b0971 0x52465ec3d9096d 0x14d40c08011197f 0x12fa660c00d0a6e) (w 0x26443254cc38292 0x1d40b149918b42 0x331e0a081c0998b 0x13da664c0750485)) (q (w 0x29a4665c7930eda 0x3336265839d0736 0xf6425f4ccf9266 0x1aa427c818499a3) (w 0x2bde0878af689f3 0xc344994cd38902 0x13dc2f8876e99ab 0x282a66bc68709ef))))) (q (q (q (q (w 0x2b6c66cc8ed00ea 0x335c48c8311060e 0x4540af4adb828a 0x33764df838a99b7) (w 0x15ec4998adb0dad 0xbc449984dd123a 0x32c256dc0d9199e 0x2462667c14519b6)) (q (w 0x36426e8ccf19ae 0x33142de4ccf9266 0x16f624581410622 0xd7c1838b7711d9) (w 0x2774481893710da 0x1e3c186850d0a1e 0x16f444589b51392 0x1a1c2658399073a))) (q (q (w 0x23522dec933123a 0x504188830719b2 0x332c4da49c99232 0x132c2de89c91116) (w 0x24cc06c8ccf123a 0x16f6499864515b6 0x240c36a8a171961 0x2484499853119aa)) (q (w 0x36400684f90b7a 0x3cc4e984ea89f3 0x163a275c399073a 0x2cc66349c98daa) (w 0x14d40c28011064e 0x26d444589c909e2 0x27543c0854b132e 0xe74496839b092e)))) (q (q (q (w 0x13ac425800d0732 0x13ae4368687098a 0x3ec476835918c5 0x24b436a84eb01ce) (w 0x248448c8c3f10da 0x16f449980d909f2 0x1b1c5e58a3689d7 0x335448186d506be)) (q (w 0x16f449084eb0a6e 0x13e636a8c3e89d7 0x60627a856d0301 0x13e44dac5870d8d) (w 0x61c0088537064a 0x13d42b6856b0302 0x275a0c0c00d125a 0x18c415a85bf140e))) (q (q (w 0x114c23589031056 0x442c7858d0daa 0xe7c496839b1982 0xf7449485e107b2) (w 0x30fa192c145096e 0x60419284f11392 0x364275891d05e2 0x6062de89211266)) (q (w 0x32da178c2cb0ef9 0x320c48e432580ea 0x2472275c325099e 0x13e6091814517ae) (w 0x125c48c81151961 0x13e4073878f13ba 0xc94275816302ca 0x19143418399073a))))))) (q (q (q (q (q (q (w 0x24cc06c8181126e 0x6061ab81a881b3 0x40416a848901c9 0xa6c1c940e5827e) (w 0x51465e4325847e 0x16f6073815c89d7 0x1912415c59b0b69 0x1840b24645822a)) (q (w 0x1a643fb8aaf07d6 0x1a1c2f883990736 0xc4c425891909b2 0x275636a8a1693a7) (w 0x14c44d88677187e 0xe6c5f88698940f 0xb41cb4a378732 0x133c48e80e51002))) (q (q (w 0x594030804d146e 0x281c49b868302be 0x364189884b13a6 0x45448c49d38be2) (w 0x281e27184d91096 0x13e41f5806102c5 0x4044cb876d072e 0x212c3c087870222)) (q (w 0x24643438313092e 0x274c0738a070c8a 0xe641ce839b0be2 0x126c33b86be89f3) (w 0x32c220ac4150832 0x17545b144f989f2 0xad423286528c8b 0x281e13e862c93a7)))) (q (q (q (w 0x24ca51bc4871975 0x274436844f989f2 0x51409f839695b7 0x2dde24286e896c7) (w 0x2f2e03a807b072d 0x24cc1838a0b11d9 0x2fc609182791096 0x48c5f88b771795)) (q (w 0x45418888d501b2 0x212c499830711da 0x15542bf4b7784f2 0x265c44587a50392) (w 0x132c5eb813d10da 0xb5448e86e9132a 0x248406c80e5090a 0x212c08a893309f2))) (q (q (w 0x4540b246e984f2 0x23b45bb86e91796 0x13f41868903060e 0x212c499831111aa) (w 0x2d8c0b146e984f2 0x240c4558a870222 0x24740728bcb061a 0x1e044cb839b14d2)) (q (w 0x235406c830711da 0xe7427e84910622 0x246426a86870732 0x24cc27c89210dd2) (w 0x315206cc2791096 0x176c49289290416 0x3642e986b90bce 0x23b418888d50d32))))) (q (q (q (q (w 0x12444ee87ef060e 0x1a1c1cc839d09fa 0x2484374891909aa 0x2f0a06cc93309f2) (w 0x150c1ab810d1966 0x235448188ed01b2 0x1354188830d060e 0x248437489190d0e)) (q (w 0x9e4425893309f2 0x150e08681a881b3 0x248235cc5e70d31 0x1ba649984f9199a) (w 0x2482436c1151435 0x222e49984f909ba 0x1a2448c886d11d9 0x9e442589330d0e))) (q (q (w 0x13dc374891d01b2 0x13e449089331116 0x9e6080880281b3 0x126a27bc68718cd) (w 0x45417544f98a62 0xb401b81608dd3 0xfde1fb85769097 0xcaa445c4fd0d89)) (q (w 0x543d1417f82fe 0xcae4a280110016 0x22ae08081110f45 0x12dc25c83dd1855) (w 0x42c3d144b98d2e 0xa6432048d581fe 0x82c16982e68533 0x248615c89fc923b)))) (q (q (q (w 0x24961b983771421 0x31ea494c36510d5 0xd4c60049fd8bba 0x14343764b6384ba) (w 0x4400a87b88ddb 0x6125bbc85b0016 0xc8c12e4bc3864e 0xc4013823c8647)) (q (w 0xd4014823c804f 0x5760a0815c8063 0x127a5e1cbc30375 0xd0c52b4bcb8206) (w 0x200c3bd4a578d3a 0x2c125ebc07500f6 0x1e325f8c755135a 0xcf4555478d88ee))) (q (q (w 0x2e844574aab8a2a 0x169c1d483af1803 0x2132615c1ed03ce 0xebc2d3484d823a) (w 0x31560f681e7187f 0x1dea5fbcbf70b81 0x1a62633c1010222 0x12aa5fbc63117ee)) (q (w 0x14c443649e993d2 0x7b40f48b9a98f7 0x32c633f82ea9737 0x232465bc3111139) (w 0x33060918162997b 0x57a663c30d1149 0x18ac3604ccb98ce 0xca448e8ccd8a6a)))))) (q (q (q (q (q (w 0x2c5c15c892115c6 0x22941ac8395071e 0x230c0f28cbd061a 0x1b546634ae39192) (w 0x2322571c8c915c6 0x331e4208cbd8626 0x26fa667c3131081 0x7941ca838f162e)) (q (w 0x32ca66ac3591186 0x1a1445788bb022a 0x227418988410d0e 0x17c44644cd78622) (w 0x336e3188bae99b3 0x232457184dd116d 0x15642308b7c99bf 0x26b466a888106f2))) (q (q (w 0x1a643fb87ad0fda 0x336457188b719be 0xc34452835919ae 0x8145464b7d9192) (w 0x230c0f282ef05d2 0x7a45fb88c8951b 0x319c5464bf783da 0x22ca546c223044a)) (q (w 0x319c45783dd13da 0x173c17483c5022a 0x27b657188b71346 0x154c36284fd0af9) (w 0x200417488b30cf2 0x184c1d488af022a 0x2ef423085a718aa 0x7b40f385f91176)))) (q (q (q (w 0x22ba62acae3116e 0x4542e588b317a2 0x27b4174866f0d2e 0x22745468c551346) (w 0x22dc18983111082 0x76c55949ed95c6 0x263c31789ec97a3 0x1eb43f689970fde)) (q (w 0xc3445283590fee 0x2fdc45f88c90d32 0x194c233882093db 0x208665b82a9058a) (w 0x2a3462a8205047d 0xc4c1888841113a 0x263c46181e5137e 0xd643fb87ad0fde))) (q (q (w 0x1fb44d68baf1102 0xc3445289ed1042 0x232434c87f51596 0x2b8c45b8bf7117e) (w 0xd644f688210716 0x1fd4565830d114a 0x2b8c45b88c90d32 0xd6466b88c89043)) (q (w 0x27c43d248219042 0x2b8c41086da93db 0x444177482196fa 0x2a3618688c893e3) (w 0x2322410ccd91041 0x13744104b7d8622 0x1702410cae3116e 0x20844644935926a))))) (q (q (q (q (w 0x2b8e20f83be9043 0x7ac34684770ef9 0x154c3654bf783da 0x1ec3bd4c558d3a) (w 0x57c66ac165027e 0x337e03d816499af 0x33561ee8c6719a9 0x3084670c7ef09ed)) (q (w 0x332a610c3af0bda 0x232465b83dd19aa 0x33562868c8a9997 0x1eb441088cd115e) (w 0xd5c6594ce38fee 0x30ac27785451176 0x338c08a886d083a 0x233446486830a96))) (q (q (w 0x227454688a51042 0x15ec3f7898f16fa 0x30ae34b8ccb096a 0x279c25a8b691101) (w 0x30aa440c821119a 0x232444088b709ba 0x1fb44d68ccb0d2e 0x4540a28cd693cf)) (q (w 0x279c27b88af0976 0x332c5be889d1192 0x319c5eb49e78d2e 0x23242f889e696d3) (w 0x2df4105889c93cf 0x277459180e705d6 0x308445d84f70fde 0x2654431851b09b2)))) (q (q (q (w 0x23344648a8d114a 0x120445785f11042 0x23244f3867f08ea 0x2df6231858493cf) (w 0x279e46489e7199d 0x43445789ab10c5 0x208446680e7022a 0x107c53e4c2b9192)) (q (w 0x82c2d985b517ae 0x2104410859b0bf2 0x2324188889d0626 0x22ec30a8bbc94fb) (w 0x27744c78c2b14fa 0x233434186990fde 0x133c18988411042 0x336446489e71166))) (q (q (w 0x29f61a4891c93cf 0x176c3f68a3b1735 0x2e6e4f388bf1192 0x13dc45783bd1741) (w 0xbac3bd867f1736 0x82c1108c671006 0x279c45f88c90bb6 0x2da603a8b688ef7)) (q (w 0x82c5b4877b0479 0x2a344528a7d1242 0x15f23bdc8c303ca 0x170c45b854b07c6) (w 0x1eb444084bf0926 0x22cc4ee8a3b135a 0x146c3f787ed0fee 0x218c27b822909b2)))))))) (q (q (q (q (q (q (q (w 0x434339867f115e 0x16402e80e7022a 0x2b141158cb305ce 0x7a45b4823d0ef6) (w 0x29f4490820b03da 0x230c0f28a8d114a 0x23242ed8821119a 0x32dc66389e7117e)) (q (w 0x133c34c41e59192 0x79445d85d703d3 0x232434189e7117e 0x319a3bdc821119a) (w 0x21040b18165028a 0x218e3bd88b3197a 0x218c03a8c6719ad 0xc4444e877b1166))) (q (q (w 0x1dee65e88411192 0x210440083af115d 0x263c2d383a9197a 0x233434181e70fde) (w 0x175c0f6877b1042 0x279c45f81e51176 0x1a7446648639192 0x11d460048819042)) (q (w 0x22cc440877d17ee 0x263c2d383a910c6 0x32f4420877b0fde 0x22fc0f288bb0bae) (w 0x2334464868313ce 0x7b40f381eb1042 0x79e03a815a83cb 0x7960f283071141)))) (q (q (q (w 0x7ae213827f0c55 0x15f20f2c1e51191 0x19dc25041ed8aa6 0x208615d8b1e8ef7) (w 0x18aa420c43f0b25 0x14d44da427384e6 0x22063598b2090c7 0x1dda2ccc39f0b31)) (q (w 0xe7c3bc4777873e 0xe7e1cf875e8ef3 0x10523afc1151155 0xd5c2a14415882e) (w 0x8662ef8218882f 0x31322a1c5e90eb1 0x1a3c52b45df89be 0x1e36261878c8eb3))) (q (q (w 0x1ef23e7c6030f9d 0x102c60247bd8d22 0x22863418a42913b 0x2eca452c65b14a9) (w 0xae419248ab806e 0x22be2618c94864b 0x246a459c1d714ed 0x1a2c5f448b78cda)) (q (w 0x22fe26e8b529177 0x10d23b5c5e90ed5 0x75c60b44358abe 0x232626c8c209187) (w 0x11c623983f308e1 0x11ce2e5866f0b9d 0x1e322e5c4851819 0x1a1c13845cf8d22))))) (q (q (q (q (w 0x1e3626b88b284e3 0x230a21ac4570869 0x142c1f844d789ae 0x7ac0d648b389fe) (w 0x1dda363c6c703d7 0xa4418e872f1692 0x1ab44c286cb04d6 0x1df43a788171792)) (q (w 0x26243c78a991336 0x364168813501a6 0x34e0f284770d1a 0x9ac148831d0e5d) (w 0x2f2435689850d96 0x1e3c54c899b102e 0x1b741e6813b095a 0x79406c87070e12))) (q (q (w 0x9ac18e8c068e13 0x205c5e486ad130a 0x7943c78a991336 0x1ab4135872e9187) (w 0x1f8c40887ff17be 0xbec18e83770efa 0x63c3b948cd83ca 0x2f2416d83f101fa)) (q (w 0x204440b899b0efa 0xf2c3bc88cd0d9e 0x1b9c46184a9078e 0x4ec09886e10006) (w 0xb6e0f2870901b2 0x1cc4276818f02dd 0x2614365831d0c6e 0x266c40b87111792)))) (q (q (q (w 0x1e3c54c87911186 0x36406982db1312 0x130c53184770d1a 0x34e1d583b1075e) (w 0xbec37387790fc5 0x26141e683cb026a 0x265c4d684a90956 0x12520b7c1e501b2)) (q (w 0x1ffc3c086b101a6 0x1a341d783b102de 0x1de2069c4770986 0x9ac33587350c2a) (w 0xf2c17d831d06ee 0x26145ef86ad0d62 0x26b440484a90956 0x12443c089ef132e))) (q (q (w 0x11dc261868d01a6 0x4c45ab40d383ca 0x1fac03a83a4831f 0xae0f7867f0056) (w 0x241216dc3cb0b7d 0x265c25483e708ea 0xbee3fb8aaf0fda 0x2fba335c5530955)) (q (w 0x15242c2470992ca 0xf2c25645498d32 0x1dce30b85a08e23 0x1de6332865b075a) (w 0x277428b873d0921 0x1c1c07e48c39336 0x311a07ec1e50dba 0x4fc64347078222)))))) (q (q (q (q (q (w 0x45413a86e8919b 0x241608a8cde84eb 0x246e28a84630a91 0x10041d085450941) (w 0x72445f454587ea 0x4540158544936b 0x76c41c402b83de 0x290e30a82e293cf)) (q (w 0x4e42b08379148d 0x265c52bc9ad14ab 0x15841bc89c694ef 0x2c7e110823c951b) (w 0x2d4e0a0813d0fa5 0xba45b4c67f1815 0x5925cdc1151966 0xaa5d9c1150476))) (q (q (w 0xd6448282431992 0x592015c20b06ae 0x172c0154bbd846e 0xae08a8bbd0416) (w 0x2ecc015823302c9 0xae4828b9b022a 0x1d44908b1f04b9 0xb545fa85450806)) (q (w 0xac17581f30cfe 0xd541ac834906ae 0xae48281151736 0x21822a2c4cb1705) (w 0x207240fc81f03b6 0x207640f81c9039e 0x4400580150fcd 0x21042c7481f906e)))) (q (q (q (w 0xa1414786529083 0x24163308c72850b 0x192c32982650f9d 0x27464e88b208f9f) (w 0x6a4150827b0645 0xc8e0de81bb034e 0x200e08488030b95 0x2c7e02c805d096d)) (q (w 0x2e0e0268051096d 0x2842594cb290da1 0x169c2d184110c32 0x157c508441183ca) (w 0x15fa5cdc1e50ab6 0x27a205c5830816 0x794592409f83ca 0x6760f2819c964b))) (q (q (w 0x2d223e3c1e50f8d 0x79436e4b4983ca 0x24be0f2892e8dbb 0x1b82373c1e50dcd) (w 0x79400146e183ca 0x1cce0f287328007 0x1cba39ac1e50e69 0x794380472f83ca)) (q (w 0x1c0e0f287028e03 0x208a124c1e50491 0x794508482383ca 0x4960f281249423) (w 0x28920f2c1e51249 0x1e7a492c0ff0216 0xc3994bb38e5a 0x2f5e03e823c9793))))) (q (q (q (q (w 0x165c31885d51269 0x2fa603e816297bf 0x2ca25f7c55f0da1 0x11843294bf588c2) (w 0x2c00887d297ef 0xfc2600c95f002a 0x11c2168c058dce 0x15f401083b501a2)) (q (w 0x125424884a91312 0x205c4ee87910f5a 0x1a4423b88111026 0x14b45bb4c078aa6) (w 0xb543dc452d8a7e 0x12a229fc2e7171a 0x136c4a34c0d899e 0x7c455d4c1789c6))) (q (q (w 0x308626389889577 0x30ae25c83e1096d 0x18dc365842f0c95 0x1fd456587ed135a) (w 0x157c1e38c0c988f 0x31361ee85cc981b 0x3f2633c697044a 0x136449d40d181a2)) (q (w 0xeac60240fd899e 0x22ae45583be98e7 0x12aa643c11d0941 0x257a095c5610256) (w 0xc1c4ba4c9580fe 0x32f604b81a4996f 0x331e30586110d81 0x30f2665c05107bd)))) (q (q (q (w 0x2e544724c3d8752 0x335e1898b76999f 0xbba66cc5f90b65 0x239442d8115177a) (w 0x2e825dec3110626 0x23841748ca50cfe 0x8e465a4ce3822a 0x171a65ac60f0c1a)) (q (w 0x16b4672c5c900ba 0xb5424f8beb196a 0xbbc17486730cfe 0x127e307860d04a2) (w 0x16b6307860d19c9 0x23f41c28bbd12e9 0x58c66b4bbd996e 0xffc1fc805100b6))) (q (q (w 0x8d46674ce78806 0x183467385d119d3 0x339e4ba85ad0c1e 0xba434080dd0ea5) (w 0x339c30786111246 0x37665b88fd070a 0x43443d85f10451 0x25e4073831310b6)) (q (w 0x1a5c36082e912a6 0xe1c305861101ba 0x32dc47e8975070a 0x21ea06ecbbd128a) (w 0x248e073810d0452 0x32d61288cb50429 0x32d4177892319ad 0x230c3ba87770b3a))))))) (q (q (q (q (q (q (w 0xfe423b855b0efa 0x24b4300840307fe 0x10dc3f780050b76 0x1a643f689ad0d9a) (w 0x174c4e3869d0d0e 0xf7466146018b5a 0x152c3008bfb125b 0x96c12b89c706fe)) (q (w 0xdac20183ff07f2 0x25144ba85ad0ba6 0x23f433f82c9177a 0xe143608979196e) (w 0x19cc30583870c22 0x25144ba84d901ba 0x2e3458645ad977a 0xffc1fc8cd70c03))) (q (q (w 0x16b43a983850806 0x32dc47e80dd05aa 0x50c1bf40dd92ea 0x175c4fa88e48b5b) (w 0x178e12d82570bc6 0x248e08a89231289 0x2c3634e855301a5 0xbbc0b282370429)) (q (w 0x94438485d71246 0x180420183ff07f2 0x25b41c38cc712f2 0x1d4a10ac38501ba) (w 0x23840af82e901c2 0x174c2f185b281c3 0x182c10a80e11246 0x331c4bc86010c1e)))) (q (q (q (w 0x3744b68385070e 0x58c03a8cce81bb 0x2fec4668753028a 0xfe4300897501ba) (w 0x3761c2840307fe 0x374070c30711f9 0x58c06b816481bb 0x37606e8974842b)) (q (w 0x335a2ebc69d1349 0xfe41ff840301ba 0xc5618a88fc81bb 0x1b0206ec0dd12e9) (w 0x1a244bc88fd06b2 0x178e30586110d06 0x135442d8ce31289 0x5143a94bbd89c2))) (q (q (w 0x79265ac21502c6 0x18745084cc38c36 0x5940898cb499af 0x25e459d8cc699cf) (w 0x44c0b24cc784ae 0x1b0459d831499d7 0x25e430582570c22 0x1eb44458584862b)) (q (w 0x13840ef89d70fbe 0xe2436a8c0108ce 0x207c30586110552 0xfe420183ff058a) (w 0x25e418a8ccf0c62 0x1b0459d80e0862b 0x25e430582570c22 0x1a6434389448fbf))))) (q (q (q (q (w 0xc1c47e8bbd0056 0x119c4eb87d91462 0x1f7c1c486d51802 0xaa42ed831510b6) (w 0x100c1ff82c5103e 0x25e4667863107f2 0xf2c1f3431592ea 0x13742c8895e8fbf)) (q (w 0x152c3ec8a311812 0x11bc2328a2713ae 0xaa44ba85db0d06 0x100c1ff82c5103e) (w 0x333c18a863107f2 0x251467180e08fb3 0x25d43ec838909b2 0x216e34189748fb3))) (q (q (w 0x1fd4565846513ad 0x207c4ba888b8d32 0x18c41fc840307fe 0xaa43ec85dd10b6) (w 0x1f6618a8ccf058a 0x17744ba86831115 0x138c4ba485b8c62 0xc543ec8b7710b6)) (q (w 0xaa466782c5103e 0xc5620183ff07f2 0x25d23ecc1f70b65 0xffc1fc8b770626) (w 0x1a1435c481f8806 0x1b540158cce8d73 0x1a1c4bc88fd128a 0x1a6434186890bc6)))) (q (q (q (w 0x27d407045e3903e 0x182c2d9825b04ae 0x174c66789650c1e 0x178e4ba86b90bc6) (w 0x12aa42dc10b02b5 0x4443a9488b826a 0x15c0e04a278202 0x4f40af4bbd80b6)) (q (w 0x33be03f884499db 0x163a1ffc3ff07bd 0xd5c1c484b30a8e 0xe8c30087dd06b2) (w 0x100c1fc88c7119a 0x207c65b88fd07fe 0x4fc080815a8713 0x25942db82130746))) (q (q (w 0xf9c03083a9075e 0xe244af846107da 0x183c30588c70916 0x207c65b88fd078a) (w 0x17c42f187f7155e 0x2cea1c4c3ff12ea 0x127c27e832d16f2 0xe244a2875f10da)) (q (w 0x32dc47e89750be2 0x25b41ff881f04ae 0x1dc1634389862a 0x95c128816500f6) (w 0x4fc1d14251903e 0x207c463815f04a2 0x40c1d1425187fe 0x231c1288ce70052)))))) (q (q (q (q (q (w 0x25d2014c3ff103e 0xe24014894509b2 0x152c5de88968053 0x1fb44cb8aa7136e) (w 0xf1406e84c30bc6 0x25b401483dd12a6 0x282c47e40dd862a 0x16c028881f196e)) (q (w 0xa606e89450052 0x31ba06ec4cf12e9 0x17442e384bb046a 0x3744a986970902) (w 0x25b430782570c1a 0x171a06ec029062a 0x1834128c5d119d2 0xa418a896d0c1e))) (q (q (w 0x1ac427e89c48713 0xcb459d869d0d06 0x19c433982e912ea 0x1fbc08a899b0712) (w 0x37465b85e311fa 0x2cea06ec81f04ae 0x25e21c4c32d169a 0x12544d584fd0d8a)) (q (w 0x11dc1c482e901ce 0x25d44a9887b0d0e 0x18443398697132a 0x1b121ffc60b04ae) (w 0x25e466386d50a82 0x182c20183f90c22 0x266c1ff825087f3 0x178c47e87ef13ba)))) (q (q (q (w 0x207c307860d196e 0x2514014831512da 0x13144a9425181ba 0x32521ffc69712ea) (w 0x174411a88e509a6 0x251412883ff0b8e 0x25b4014860d01ba 0x582014c60f062a)) (q (w 0x25d206ec13f0206 0x27d42d94235861a 0x182c12d825712ca 0x120427c42518c1e) (w 0xffe0a1815a862b 0x1cba201c2911421 0x1ab224fc1ff0e3e 0x12da259c69f0a0a))) (q (q (w 0x19cc17345478286 0x8d611a89128bc7 0x1741f040298052 0x1434260857e8c03) (w 0x18360fb82448c17 0x154c23084c91529 0x1d4c0388cb48c1f 0x21ea308c8cd0e0e)) (q (w 0x314c366487b86ae 0x175a463c6310d3a 0x13240f6496585e6 0x2b441f341ed88c2) (w 0x48c630496d8b42 0x26de30b8a109357 0x2adc55a49f58c32 0x2c8254ac6ad1417))))) (q (q (q (q (w 0x1f7425c4a6d94da 0x1f2416d4aa78286 0x2c8453688130cca 0x58a568c3cb0c62) (w 0x15c1f04b4d80e2 0x314e2ac8896977b 0x2322630c25111c9 0x31042d04c6f8a1a)) (q (w 0x18ec3654c418b4e 0x14145fe463b8aae 0x10bc31b865297fb 0x49c09786e6992b) (w 0x4be31c872e824f 0x192a65ac69d1641 0x1c8a673c65304ca 0x2692674c21f0e06))) (q (q (w 0x331a5b3c63116ce 0x230a4bcc9790daa 0x248c4ba48c388ee 0x57c40f4923903e) (w 0x1c8c10f4cc79246 0x33c601684a28e47 0x57c0b18075144d 0x337c3a94cf3903e)) (q (w 0x331c09e81410ea7 0x1fb44d68b5b112e 0x207c49184cf0d32 0x225e4bc89750d06) (w 0x23340a28a270ea5 0x8d444b895319e6 0x25d40708cef103e 0x17cc630475392be)))) (q (q (q (w 0x1d4c2e989750bce 0x225e65b88fc8ea7 0x197c2e047538ea6 0x257e3188b211247) (w 0x244c5d1802b1289 0x2e5418682f511ca 0x154c4ba857b103e 0x48c0af49798ea6)) (q (w 0xfe45d1810d144f 0x244c0158b3b128a 0x271c5ca830d11ca 0x95c65b88fd12f2) (w 0x25d4265857b103e 0x216a1fcc7530aa6 0x13f40d4485b80f6 0x244e09d86e091fb))) (w 0x25e614582910b81 0xe2a630c02d077d 0x1d4c01481db10f6 0x14c7531566))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(18,126033025614159698469126149),(19,792726454290980997),(20,871580819170109068886196027409),(21,8265100717857529208985),(23,8154397711225463095432),(24,792726454291046533),(42,113260906021007),(63,1843241),(67,567635518703615654761033194116099912826885),(71,8117414164280441471109),(73,99135754527527676150095889),(74,7674638255618496987271),(79,389300641935207681905832873525591345864708),(80,1711436586065633340),(81,15089787958356128948230),(87,1031423832416747653),(91,636364051456599911014633447560),(92,125355601207437),(104,163423802254450953630540414980),(105,4612235509265148338261),(106,130869245464505973024653331),(108,67),(110,968391028141875336),(112,15772057721),(113,13208364209916567396390),(114,968373436022988947),(126,117661972242521),(146,1787965337627713540),(147,15089828501747556081668),(149,12617969311018800898073),(150,86869472452703),(151,1783486482448072748),(165,74357129229057800495366290),(174,716156463324659847),(183,68623930885689170521635845706070245380),(189,9335178530960543547549),(191,75564874335441879278280851),(192,8117436686676624883860),(199,35062649212482430412464148),(206,3166850113202627131669033295454382120826470417),(209,4612181471567781806128),(213,8117414171977157157004),(242,32039854985043497655459884),(243,761192459732680839),(244,1693419988130267223),(245,8744783632612264747156),(246,193520556802135),(252,2535603289261842429467073706270749),(255,10773132750418941878276),(256,10773348927599370633253),(257,10773348923201055662084),(266,10268860552),(268,196819494412329),(271,10847144907794660253702),(276,37783396443445195127889940),(277,126455515504774),(279,1661894790738673752),(282,1925312),(292,1806001728584532012),(296,1058473467928977508),(298,4464580488033418338326),(300,1026924081684324520),(310,124807187701924),(312,4464580490782332067860),(313,130307430383793),(314,68916630846258663591714948),(315,16040902830),(316,1031423831812808851),(322,1657381842846081063),(323,210013029539887),(324,13134604256868827963428),(332,16040706225),(365,13208364209916567371863),(369,4464634542774020341777),(376,15385134060406556999733),(381,62644331958884154706329068578395521094),(394,1139534415213011140),(400,128150638163960843855085594),(401,4746633559128831128088861266329748),(402,9445777906967457898660),(405,981901280825409620),(408,14020088509750529499195),(416,14020088513050674896941),(419,117268165960611931365933084),(421,8633945525139679756445),(425,9335106447525364908189),(432,8633927506343123763357),(435,36875816589985437895344160),(442,1720442134173540383),(452,940892767501369921841075494941),(459,80273342496835),(463,216060880781411),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(475,11953940565911115702276),(479,116561924366468),(480,125358017388676),(481,711637468655050837),(490,12027736550504854511622),(495,117661570228358),(496,126457663250566),(504,15053020595190753755202),(506,923326993851793540),(507,1008928925903593630),(508,15771435095),(509,932334193106534532),(511,968361341327933576),(512,986377388634980484),(513,2251609936497372893390938420232236),(514,119860593524899),(517,12986944728738331992096),(520,3969690553971082799482829887041415022196932644),(522,1153060607123661005),(523,8117436686676624883865),(526,117112082899092),(529,130307430523052),(532,99515734925349),(538,227055057428559),(541,129661352860747545828704270),(546,1108003719927685270),(556,15053020599039849799746),(568,15034097808),(569,1071984270166769830),(585,12544200349672429617172),(588,2352999702199755993894608833871892),(591,262460819671553603842240454660),(601,14020088509751603454037),(603,122060220711062),(604,8523395679379461947524),(606,3121521),(619,35062427860559644097486873),(626,102762974739760578751537172),(629,999917328669024391),(630,126941712488478997090025498),(635,206716307046485),(636,1139534415078768836),(662,9335047910074916995096),(671,56826191981916165036359704),(673,1657393389127606289),(674,299616552193190518949981863958),(675,999917328065093785),(676,299616552193190517850537328672),(698,1008928926440472731),(707,1153051811836035277),(708,12101532535097787555848),(709,1572905),(716,222108194734179),(722,107598714970261185723138084),(725,124806717800596),(726,7932960241490194538647),(734,84122706968597),(741,125358621237395),(743,3800484190580992409622),(747,210015110357054),(751,1585320401456799761),(753,135802303979684),(757,1035933473250533440),(768,126457663250599),(773,106390084249006641502658592),(774,1044931881915711525),(775,235851754471511),(776,1058464122080010385),(784,103065206253218178899132484),(785,13429788191944442740780),(789,130307430383788),(790,138554371571884),(797,1720442134777831503),(800,16040706222),(801,1053947328648847525),(802,196819494412358),(804,14094181770404461125681),(821,12618009843965539008534),(857,3137895),(860,206716307021912),(867,77380587534779238151594132),(878,1751936540138848260),(879,106115623264305),(880,1787965337157812228),(881,93394131665628081068408852),(882,126033542186047456325828627),(883,1842008532686258180),(884,959366238378950809),(885,129660319644891343849947155),(886,1032479775975951629076266516540),(887,117658348167263),(888,3547457),(889,1026919676791791668),(890,3547445),(891,227057540538399),(893,3350797),(894,860283745827127432),(895,3547409),(896,1751958533056086060),(897,1769972931565568044),(898,126035017979635242799349786),(899,99516071157893),(900,1026940575633997924),(901,2109588500407787031610732658720776),(902,3547417),(904,12618036865563303231510),(905,3350811),(906,3547421),(908,3547423),(909,3350817),(911,3252517),(913,14462706746241732370438),(914,3252519),(915,3350823),(916,11806208974137388687377),(917,14499618272979467206722),(918,14794766178158820032578),(919,1783483730447679532),(920,14942340130748496445506),(921,1819512527466643500),(922,1842030525603495980),(926,114852565098911131373248581),(927,12544457057050414456900),(928,4612235513112969052196),(929,3383607),(932,3547447),(933,3252537),(934,12654961887705280823366),(935,126035018123768025208995866),(936,68916889244808477129744541),(937,1925216),(940,1711436584387518493),(941,3187015),(942,11990861078954968186946),(943,815235655193903188),(945,3252551),(949,37782658501614206005157896),(950,3481929),(951,1481750805643853912),(953,107598678058756990325858372),(954,14610298737421724516418),(955,218259904036963),(956,1603338648727216205),(957,1130524467044843668),(958,15385134060406556999730),(959,15532708012996233412658),(961,1612345298226176038),(962,30076886982246995396670821381222056001),(964,32071459221906423614198497944621719576),(966,35062427820024499074736153),(968,3449175),(970,188574432346206),(972,80273342496875),(973,756685010740740136),(974,1026900988382969956),(977,954843394345042004),(982,3514721),(983,864771401797632064),(985,1134987379439861884),(986,963850593599782998),(987,1035908187637710950),(988,684627416702812184),(990,1032474637598514425730978979908),(991,3449189),(992,3481957),(994,2924853),(995,309517050155985987236996186153),(996,3449191),(997,3481959),(999,61147003097275227364555517762478899266),(1001,1008886589873487968),(1004,1062977070778040357),(1005,3800425643785635282966),(1006,10268885125),(1007,99135754595086069882552388),(1009,15237560107816880586802),(1010,810728206269186100),(1011,657604719426961424),(1012,9335178527112722751676),(1013,8412530547011919970441),(1016,10201530409),(1017,119860593524856),(1021,9445872513899271258316),(1022,4612140929820655869981),(1024,968391031027835033),(1025,117110136447123),(1030,77379886400854259901153439),(1031,125358553636981),(1038,711654512695975969),(1039,1925272),(1040,7674633757517367353480),(1041,983027757818553239522131492868),(1042,126034095759538893072277533),(1045,1044962122512498852),(1046,126455917699124),(1056,140752589652175),(1058,1376296),(1061,108312164221061),(1062,959366238378991749),(1069,761194658957279365),(1073,1153060607928934588),(1074,869298644079370268),(1075,9335178527112722612397),(1078,990910129817165977),(1079,12618117933655130808351),(1088,197370525311070),(1089,711649014467035166),(1090,115466288269733251592683582),(1093,12617996333166656897043),(1094,968358042658701342),(1099,1925300),(1102,37783433336941040001228877),(1103,287230502265566441726428831764),(1104,1535796200531099736),(1106,37783396443447944108728380),(1108,563016479713959967),(1109,116561924366489),(1110,7859263343234412232836),(1111,463918596079534102),(1113,123314344747336099095494722),(1115,14094443002827449352254),(1117,940942028867007175288410374204),(1119,544999333096570912),(1121,1032479776197398126353835532365),(1123,563006585048645692),(1124,6678284371163511226453),(1126,118209647943827),(1129,15200554017583746711632),(1130,7822126636516986896468),(1131,125356406153333),(1135,9076843046387410083975),(1136,10268868743),(1143,954829098210500633),(1150,846763051944411229),(1154,210013029818447),(1161,14647106643978392584196),(1165,2535600817008651993509054166310929),(1166,1031427681311695017),(1167,1585320401322639385),(1168,8633945523490613698722),(1169,13208422760010325221414),(1170,707149264137011320),(1171,68916889132202542184505492),(1172,9334917296341484306460),(1173,126035128867289459990429732),(1174,74357461301979076927676551),(1175,262468981064678267941168398340),(1176,12544240884268098887705),(1178,33249297426094277888819238),(1180,12101532540046932475912),(1199,14094924818162213699622),(1202,210015110357031),(1206,2353026940507877405001654595010628),(1212,13208337187768711503919),(1214,12618036870511575359570),(1215,1008923978503233625),(1216,1540282755446382614),(1217,846776247090651269),(1218,210015110283326),(1219,210015110283295),(1220,12617996333166656921622),(1221,7708157486397560813708492415868996),(1222,210013029818430),(1223,3416421),(1224,287235338559212775893325447236),(1225,108313439240333),(1226,869294245831483545),(1227,3383639),(1228,210015110307871),(1229,3416445),(1230,3121505),(1231,309521885785522518650746675232),(1232,131401304367238),(1233,1071984270166614182),(1234,210014909030462),(1235,12617996333166656643094),(1236,83572548050968),(1237,15237690700110775378002),(1238,3383679),(1239,3137917),(1240,1139534415078768788),(1241,9335106449725394895010),(1242,4464634536727108902941),(1243,2211045120615058287348242096439340),(1244,37783211994028203599167568),(1245,945894392933638166542572634174),(1246,1153060609405583580),(1247,8633945526239057166495),(1248,13208364209916567396422),(1249,1724945185521860696),(1250,990909030104211609),(1251,4612231011163213332542),(1252,1139534415682830529),(1253,12950091770787864870978),(1254,240188780772721991280060792854),(1255,3137889),(1256,36876037964426220803850272),(1257,1657385142991724561),(1258,9335178524913699397813),(1259,13577348634285194215472),(1260,2941271),(1261,107598678058756989319151652),(1262,3416405),(1263,2892117),(1264,29319845722928921512034336),(1265,210015110414430),(1266,3449173),(1267,648584323548848157),(1268,115465033841591145481297942),(1269,846776247359185044),(1270,13023950806876435439698),(1271,3514709),(1272,846776246755074181),(1273,210015110414398),(1274,269902968825080357342314709038),(1275,210014908956737),(1276,37783433363963737478234150),(1277,689132662241525788),(1278,196819494387791),(1279,9335178522163913654413),(1280,1139548159443697773),(1281,20771540433842114880613154476613959702),(1282,1724939137671037008),(1283,138554371571901),(1284,689132664657707060),(1285,14056873898312483905618),(1286,84122706026505),(1287,37783211899442163177742365),(1288,262470492037476332793191841836),(1289,103366240968851),(1290,117110606307475),(1291,9445872513898734166197),(1292,7748722335223546645038959518269460),(1293,120960709206164),(1294,9335178524911887360157),(1295,633901773306272447823716139170),(1296,37782510954696409239257119),(1297,16040648878),(1298,80273342496888),(1299,10268868631),(1300,1026904286045216792),(1301,1139546507558756505),(1302,9297843613625530097688),(1303,127554691555464),(1304,3449209),(1305,14056855885013754445856),(1306,287230502265566441726428758036),(1307,1108007568822427783),(1308,1013428126947205270),(1309,3383655),(1310,210013029883966),(1311,210013029646387),(1312,4501501007124115210288),(1313,37783396497496087439212561),(1314,8560158544446727987336),(1315,115465033769530252841173014),(1316,15237433991633413062678),(1317,959382179284066437),(1318,99516339658888),(1319,689133764974657566),(1320,7822108621017824526366),(1321,1153060605781213341),(1322,1720563080050171935),(1323,1860174668498657311),(1324,959382179619700869),(1325,1711436585662906428),(1326,106389051217826614903808017),(1327,1711436585663037500),(1328,37783433390988083551780924),(1329,562998337772101663),(1330,86321931550853),(1331,67707742001203571594543246),(1332,12618009843965539008582),(1333,3137879),(1334,36876037950912123319763014),(1335,3449161),(1336,257520848090868998546137546760),(1337,257520848017082022251433558024),(1338,257520848090868998546271764488),(1339,227055057428511),(1340,257520848017082022251299340296),(1341,76170960756909156876255428),(1342,1031430430090764457),(1343,9335106447525834768546),(1344,4612208487667383910460),(1345,13023964333070359429180),(1346,2535603292888472287334577115463712),(1347,9445872482560035274900),(1348,2793801),(1349,1139531116677685405),(1350,4612231011162810671135),(1351,9335097462319832735908),(1352,59157542118928731860879054290394054676),(1353,50781046352487109069176966),(1354,2535603292888878156238794932265042),(1355,4612122918174683955231),(1356,3514711),(1357,103366241001619),(1358,1711436585663037532),(1359,9335160511064878760114),(1360,102762273731957281459183645),(1361,14020088513050675290204),(1362,1026926273861558336),(1363,8523395679379462021273),(1364,107600485893721058859302980),(1365,2535603292888472296341775363342365),(1366,12654903335411828588576),(1367,3514697),(1368,77379886400854259230040221),(1370,12544240884268300673106),(1371,3121493),(1372,38552257109160264874569080884609851412),(1373,8634116660276118233255),(1374,14094181770408085110894),(1375,12101532540046932492356),(1376,309521886043754414385807376404),(1377,107598936367221066481573956),(1378,8633945525140149616802),(1379,1474601),(1380,59157542297214160414181783057531052100),(1381,3481969),(1382,3023201),(1383,12101519024300046811206),(1384,4501473984977534910551),(1385,99438428704291852191825940),(1386,8117414155483744444549),(1387,9335097462319832473764),(1388,841834289141892124979080306756),(1389,33249039131139350811099168),(1390,7121298999746523095205),(1391,954849988931477588),(1392,117112081981461),(1393,130306356584580),(1394,8560320698775009263749),(1395,4612208486567536721951),(1396,1135032458745126981),(1397,8117414156583860076691),(1398,240188780625143531241661005846),(1399,1031445275242299525),(1400,8458022326779910829354518493823029),(1401,67707446749697457930748040),(1402,8265069183311872639112),(1403,1139527817807241369),(1404,107603142224867673034735684),(1405,13023928288878298587218),(1406,11806208975238779371537),(1407,1044961022799618212),(1408,118211795779732),(1409,6896467445782699544811040324362322),(1410,1720442133703827487),(1411,2535603292888287801877792377241620),(1412,4612235505416387600413),(1413,68725315903519),(1414,563003285909987413),(1415,1022571721747150195846537592854),(1416,77379886400861957086527633),(1417,102763306875727298473205780),(1418,12544348967910376710169),(1419,1153060604975915181),(1420,12101532535097921773576),(1421,2535603292888140214412753074626580),(1422,37782178872765186920652820),(1423,122060220457095),(1424,210014909030494),(1425,102763306749625409193877524),(1426,2150128559605231334346751075393563),(1427,3137893),(1428,4058752122259763609648),(1429,7896021713497137275014),(1430,1153045214095081631),(1431,115154464449364470646194244),(1432,1135024764445753439),(1433,9076811512392852299974),(1434,881516070503235678486193799188),(1435,8458230324885248585012813404741700),(1436,135802303979668),(1437,869298644079460476),(1438,1062975421308764229),(1439,102762421305909871135719444),(1440,841868142569722708600786780180),(1441,1612345848116068390),(1442,563006585048530982),(1443,563006585048629286),(1444,33551491928950896100589612),(1445,8633945523490613641361),(1446,84122707042439),(1447,106115489988671),(1448,210013231210558),(1449,8264857501485405077600),(1450,1139540462862303411),(1451,35062649212482430412439572),(1452,99517748945029),(1453,210015110225951),(1454,13577299091390624038989),(1455,13208364209916567281702),(1456,1607845547359404080),(1457,626468995135826796303411855517),(1458,1657384043480408112),(1459,14094924818162213503038),(1460,1026937825042530436),(1461,210013365452862),(1462,846776246755106969),(1463,7822306782151550607506),(1464,1153027620231045287),(1465,77379886400857008009109649),(1466,257520848090868991946651738120),(1467,981897982155882520),(1468,4612231011163079114812),(1469,3088727),(1470,12986944727638819995665),(1471,37783396443445744883957789),(1472,37783396443445195128143901),(1473,122060220211335),(1474,202317321011248),(1475,75564874335441879278280861),(1476,14130629347210840154134),(1477,3023129),(1478,103366240837765),(1479,103366240018453),(1480,968373436358566035),(1481,126458065182804),(1482,1925161),(1483,37782510954696409776373792),(1484,3579078226249960112160),(1485,262472003526792244406432153644),(1486,102762974748767778006278212),(1487,12986944727089064181789),(1488,959382182505652377),(1489,4464580491881843695638),(1490,12986944727089064615968),(1491,16912449577),(1492,309521886338974385955760898096),(1493,7748722302883969331624434792382484),(1494,2352999702804366491168060356165652),(1495,210014103674911),(1496,990909030104211613),(1497,12876304794493026664514),(1498,990909030104211589),(1499,1004420928095117432),(1500,981897982156210240),(1501,53199119352651849338519687),(1502,126457663250575),(1503,115758115495227372037423126),(1504,13134644787616139747396),(1505,549711270947250233615007760526),(1506,1711506404651393084),(1507,208915598712892),(1508,262463237744553761983627837444),(1509,959382182505422995),(1510,14020088509750529450013),(1511,208915598712924),(1512,12986944728738331598865),(1513,968361341193584760),(1514,210014908588079),(1515,6494015113553259995281),(1516,869298644079050780),(1517,107598678076773038438522948),(1518,107598678058756989990314020),(1519,463926293265104934),(1520,210013029646395),(1521,881448370657337264750505599044),(1522,990910129817288852),(1523,990910129817165981),(1524,92919001432209),(1525,108312969494662),(1526,12986944727638819995679),(1527,1720435536634175550),(1528,1445722556434227231),(1529,210014103388219),(1530,4058752123909970575408),(1531,1657385142991986736),(1532,2150187984959095415146879673450502),(1533,981902380337037398),(1534,102763306875729497698246724),(1535,1139532215585316984),(1536,1008926177124515936),(1537,74357719596934553157623974),(1538,262470492037476332790507159556),(1539,63638940483714042273713453620039163970),(1540,206716307144792),(1541,1026937827122905220),(1542,1540297598853333071),(1543,309520072249205632218914324512),(1544,70730573144655249125523604),(1545,14942340134597927993410),(1546,14610298741271156064322),(1547,14227808281),(1548,487779811128841545717303738376),(1549,123159329734855),(1550,12617949347),(1551,138000857333908),(1552,12617996332616766398486),(1553,869294244891959444),(1554,77379074744117759553290256),(1555,13023815695588877959188),(1556,106691983639995675218427924),(1557,67103316016394208050987140),(1558,36876296218843253006073888),(1559,6493970066010503446663),(1560,194072191680574),(1561,963857187447447575),(1562,16040730798),(1563,15053002578593220976646),(1564,13134644787616005505101),(1565,130307430326404),(1566,12101960436988187967568),(1567,107598678058756990325923876),(1568,59156568563266547544185103954687098884),(1569,1589837196700745816),(1570,981886983952621719),(1571,1697924136976580687),(1572,959370086871089305),(1573,1585320401457315872),(1574,74357498236005668642668679),(1575,846776247694631065),(1576,14130755463394307489842),(1577,129203220258911),(1578,1720443784515035223),(1579,1693419988130259032),(1580,13577290084191100600337),(1581,1139534415078654100),(1582,1589900967972503632),(1583,968358042457407623),(1584,116561924366473),(1585,77379886400860857574842516),(1586,707149264204210309),(1587,8560329705974398263431),(1588,12101532535097787621393),(1589,99516339658902),(1590,99135754586078870493511688),(1591,6678284371163511267413),(1592,74357424422001728390611081),(1593,2150158272886700103058918511525892),(1594,1855536379099545632),(1595,87421443178631),(1596,87421443252359),(1597,9335065929424987136153),(1598,210013633888318),(1599,118208171548820),(1600,272378244293176370685601513504),(1601,118207768756359),(1602,118207768830087),(1603,8117526774614708363397),(1604,120960709206212),(1605,1585320401457348696),(1606,70729281746455554384216209),(1607,15200585539481797967880),(1608,5801001907481576369783034735730710),(1609,197370525368382),(1610,1657381843852976176),(1611,12544240887017348177940),(1612,13134604257418516668452),(1613,240188780772735502629034262550),(1614,120960574963845),(1615,92919269892229),(1616,106389051208817216625811481),(1617,29319845722928921511714845),(1618,887312492832915590),(1619,761192459732680849),(1620,12986944724889839869981),(1621,210015110283329),(1622,12986944728738331615249),(1623,1013427027905642644),(1624,116010624778388),(1625,1031427680908943508),(1626,210015110357086),(1628,1040449725517054102),(1629,1108007568553951367),(1630,505136361888344150899965427844),(1631,999917328669073543),(1632,10268770327),(1633,309517956961044677848063270956),(1634,92919001432199),(1636,8560081976655523029127),(1637,117661570228361),(1638,633901773896604307323358773420),(1639,1925288),(1640,74357129229057803783684231),(1641,1139528917520195737),(1642,12987070831177568550997),(1643,2535571103424878000936832075251758),(1644,8707903660214080315556),(1645,210013633912863),(1646,70729281737441757120184479),(1647,92919001415813),(1648,228706539602005),(1649,117110606307481),(1650,9076870068535266394247),(1651,1657385142991847469),(1652,262474118076930293647676858374),(1653,117108257128581),(1654,87421443276947),(1655,1843368),(1656,990909025943101573),(1657,129204764352662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693879,get4 s2693879 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693879 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb40148611106d 0x1a1c26a86990fee 0x25d4667802b128a 0xfe44a987530af6) (w 0x33ca014c81f046a 0x95c0148ccf0b5a 0xfe44a9881f04b6 0x1952014c97501c2)) (q (w 0xebc59b40e184d6 0x95e1d789da846b 0x1d4a12dc051097d 0x333a014c02918a6) (w 0xa22d6c89719e6 0xfe44a985ad0286 0x179c1284029903e 0x239401485d312ea))) (q (q (w 0x342014c897172a 0x2f8c2484047808e 0x10cc4f140d1876a 0xfe62af84a904a3) (w 0x147e396879f0a3d 0x19522d6c3591251 0x230c1f8461184c6 0x1cb62ad855f0d3a)) (q (w 0x1d4e0868357124d 0x1e7e1d883c71809 0x207e1ac86d50729 0x3e428385191809) (w 0x10b4219864a906f 0x225e1d583f090f7 0xfc21bac6a506e9 0x1b4436784330d46)))) (q (q (q (w 0x249e1b98be091cb 0x1662494c0a500bd 0x25161e383cb0e62 0x254e28b85050ee9) (w 0x124235ec6bd0b6d 0x840234897912e 0x27744cb84910952 0x1a645d187ef0fda)) (q (w 0x36426284770d0e 0xeac1e6879e8043 0x1e7e3138b54808f 0x20da4bac1350959) (w 0xa412e483781de 0x26fe01489be84bb 0xd4a558c0291561 0xa41b043538052))) (q (q (w 0x29ee0148a7a86c3 0xd2a559c0291589 0xa4321434b8052 0x2036014880c8c87) (w 0x29fa4d9c0291365 0xa45884a7f8052 0x2e014800a958b 0x2d2a50fc029143d)) (q (w 0xa40084b118052 0x5601480148023 0x2dca5a5c0291821 0xa46464b738052) (w 0x2f860148c62972b 0x2d8a490c0291241 0xa41914b638052 0x2f8e0148cdc8647))))) (q (q (q (q (w 0x1f8a014c0291575 0xe2a350c6a1059e 0x2c3f24abb8552 0x24ac21486b49823) (w 0xd1e38083468853 0x10a206ac16701a9 0x185434c87ef1336 0x10a64ee8ab482cf)) (q (w 0x10be218842f07cd 0x1ad600a80111821 0x2aca031c06307d9 0xe2a608c20b064a) (w 0x318e4df8c539242 0x32365f182070489 0x287c53e86a91999 0x207c15c8b171242))) (q (q (w 0x2f0c0e04cb786b2 0x20aa5e1c1410166 0xf34256482b8bf2 0x7cc0f782ea998f) (w 0x169e2cb85a6999b 0x1b14045808d0c55 0x4ec6634ccf835a 0x337603e8164998f)) (q (w 0x7dc679c6150b51 0x33d665982ef121a 0x2a9467bc20b1055 0xf3441b4cf98752) (w 0x2774557849707ce 0x1a1c23b87ef0fee 0x82c6674cfb898a 0xd9417482ef0cf2)))) (q (q (q (w 0x1b14213809699fb 0xbbc33c8205199e 0x260c6278cb3035a 0x313e1b28427821a) (w 0x13143438c430c15 0x9c4073815e8c17 0x5a621cba30246 0x333e00580150022)) (q (w 0x17aa67fc1231745 0x12442f5c4a919f2 0x1fbc3f689dd132e 0x3406262868708ee) (w 0x1f9a681c1750645 0x1f403d883504f2 0x5d43f2483580ea 0x56c191807b00ea))) (q (q (w 0x17e42da43239146 0x82c1e585ab12e2 0x3524b8c3a915d2 0x189c04c40d5859a) (w 0x211201dc03b0c4a 0x10b41f840998622 0x160c5d2840b024e 0xe6c2a9815301ea)) (q (w 0x840c98b78824f 0x154c262850d0c16 0xb4c1028c628043 0x217c1ac82e905de) (w 0x2124437883f0042 0x39c0938843108e 0x1eb42a98ba30132 0x1fb44cb8a690fee)))))) (q (q (q (q (q (w 0x131423b86870d32 0x25c33c89fe8043 0x6b41748cfd040a 0x11a093c98305de) (w 0x125427f8047826a 0x29a41cd8021092e 0x1fbc3f689dd132e 0x11dc2a98ba30d32)) (q (w 0x33ca010c4c50d0e 0x21540fb8aa3091e 0x39c3438cb305de 0x266c4c7869d0f12) (w 0x131434386990fde 0xb3604c81538626 0xb34205c3131091 0x6fc02981bc859b))) (q (q (w 0xf6c665823c885b 0x182e31782250ba2 0x8143c4c17718c5 0x6061ab818105de) (w 0x10b63c489bf0859 0x175c366860b10ad 0xafc0f2826d0bc6 0x1ee4216825f040a)) (q (w 0xd5c4c18181020a 0xc4c421883f107a 0x15842a58099094a 0x1a74461855f0ab6) (w 0xe6411487ed135a 0xb3424a84fd092e 0x1a643f789dd08ee 0x60620584c50d0e)))) (q (q (q (w 0x211a166c7890351 0x6060c0860b8626 0xe2c21282c5012d 0x1e244df82cd034a) (w 0x69636a8cb6812f 0xc4c429884310be 0x2640108181084b 0x9520c0c60b0816)) (q (w 0x54c21242558272 0x11a0a9c0990042 0x265c24b84a90732 0x1fbc3f6850513ba) (w 0x11dc34c82711746 0x1094023c4c50d0e 0x604010809902a6 0x224a010c60b0816))) (q (q (w 0x1f9a0a9c15f16a6 0x4f40a0879d1486 0xaa4162823702b6 0x8241028cb317c6) (w 0xebc679418185de 0x32cc0fb8181112a 0x1a643f7898f05de 0x1a820c0c4c50d0e)) (q (w 0x7945cd85d70b32 0x1abc14186150c3a 0x11dc0c0832d1566 0x1cc43f689ad1336) (w 0x131434c87ef1186 0x157c2ad86870d3a 0x21920c0c56101b2 0x7bc12982ef0712))))) (q (q (q (q (w 0x1a643f7899b0302 0x2cda0c0c4c50d0e 0x20ec3f7846519f6 0x25c162887f0d32) (w 0x2cc4574896917c6 0x8141048153034a 0x12941778cb303de 0x157c06c84c50d0e)) (q (w 0x54e0c085530ac2 0x109641b86e7112d 0x1fb44ee8997198e 0x3e407786990fde) (w 0x39c0c0815317b2 0x364262868708ee 0x31da2ccc55f0ab6 0x5c430861d80ea))) (q (q (w 0x60408681010222 0x6062cc85610452 0xec44b889750dcd 0x265c1f88497198e) (w 0x1fbc3f6851913ba 0xd645ec869904e2 0x1314343847702a6 0x16642af855b01b2)) (q (w 0x18743e941538302 0x4042a985611126 0x1eca2ccc1530222 0x12940d28b310c3a) (w 0x54c08881010302 0x2cec60e41538b32 0x2640c0815304a6 0x2a9467a41538042)))) (q (q (q (w 0x1d40ae41819966 0x166609e8d0282bb 0x1664350ccdf0f5d 0x2de443584fd02ba) (w 0x152c0c0832d1702 0x1fbc4c78889114e 0x158426286870d32 0x434114886a8303)) (q (w 0x1eba0c0c18101ce 0xbbc174820905aa 0x3e407784248f13 0x2d0413c86a0884b) (w 0x27744cb8cc7084a 0x1a1c23b87ef0fda 0x1a64350c0d9098a 0x1a1c0ae87890b5a))) (q (q (w 0x22242af855b098a 0x6060c089170ac2 0x1b9c48781350e21 0xfc424b83b119f2) (w 0x1fb428c89dd132e 0x11dc34c82710fde 0x157c2ad84c50d0e 0x44443587af007a)) (q (w 0x604073810d0202 0x8406c809902a6 0x21a404782cc82a7 0x251455a84fd0a36) (w 0x6437382d10efa 0x48c09e84ad0fca 0x57445180d90d0e 0x11dc2628cc713ba))))))) (q (q (q (q (q (q (w 0x13f41918868811f 0xec424b849101f2 0x1ec3f280cf0dc2 0x11dc663808f02b6) (w 0x57406c84c50d0e 0x25143be408f93ba 0xf3437382d10c2a 0x48c3f284ad0032)) (q (w 0x21a427e83230b32 0xcb45c08b790d5e 0x230c4cb8775011e 0x1fbc3f6899b0e5a) (w 0x1a1c23b869d0d32 0x156c2a580d9098a 0x57447588a30abe 0x8404c8561110e))) (q (q (w 0xafc4df408f82a6 0x20320c0c38f072a 0x6041ae834d1242 0x1f92166c6d504e3) (w 0x21a408580ff0c3a 0x240404780e70452 0x23d44758887059a 0x154c2b081531146)) (q (w 0x2e8a047c0210132 0x331400b41538272 0x31ac0af81010222 0x310c5d1850f0246) (w 0x23c5138ba28453 0x33045d143238042 0x8a611487d300ea 0x16660918cc50f65)))) (q (q (q (w 0x2e8a396cc1d0349 0x8a6114872d0b32 0x166611080750479 0xb9446787b31242) (w 0x8a41ac83491676 0x39c0808111008e 0x23c01080990646 0x20ee2878c428453)) (q (w 0x1f41f784651051 0x2abc247815b00c2 0x2e8c3fb8d010246 0x131434380470d32) (w 0x8a404c8021011e 0x1d467f815a891f 0x303435047898f12 0x22244cb850702ba))) (q (q (w 0x1a640a987ed1a02 0x16b4262868708ee 0x8a424789170f12 0x54e04c8021011e) (w 0x27744cb85eb092d 0x11dc34c87ef0fda 0x54c07384c50d0e 0x54e04780990452)) (q (w 0x42c07f8cc50fc9 0x20ec5d188690246 0xc8c04c802111ea 0x221a010c153011e) (w 0x240401082cd04aa 0x23ac19180e7008e 0x26404781531146 0x11e147821e8043))))) (q (q (q (q (w 0x87a047c3b118e5 0x3d437341538e4e 0x18e4366422981d6 0xa3e2fc824084ab) (w 0xc340104323844a 0x123e31c864c8043 0x2e12010c3070041 0x6945e2832d1576)) (q (w 0xdac1b7895d1222 0x2b2c36586cd0aa6 0x1fb43fa899b135a 0x182446286990fde) (w 0x238c26286870c0a 0x8447d83110042 0x1a861d785a08bd7 0x11dc30482f10fdd))) (q (q (w 0x1a1c34c85eb0c0e 0x1e0a010c021098a 0x1722178c71113b2 0x3cc42e45eb9446) (w 0x2764388460790fa 0x1c9e56686528c13 0x1e0e55a8ab71545 0xa44135c26b068d)) (q (w 0x1ac4356831d0f13 0x1a74286898513c6 0x32a42878c289077 0xcf458d486588ee) (w 0x18dc208486f8d3a 0x225e32f86a30c72 0x18c42eb86b30b89 0x1e4c3e582da9187)))) (q (q (q (w 0x24d24b8c7110c62 0x81c56b49358c62 0x150c25e80a092eb 0x25ba25ec2bb1072) (w 0x8f410b822305e2 0x1ec1968361097a 0x50451282091306 0xbc609188cb027a)) (q (w 0xbc425ec30b10b9 0x146c5058a5a85e3 0xbc443e49d9867a 0x226434e847713b2) (w 0x2892178c02114c6 0x1e0a4ffc13d0282 0x20ea3c1c87d0a36 0x205c3588cab0326))) (q (q (w 0x27343c78a991336 0x154c2868a351312 0x25a0c9c69d08ee 0x20ee1ab898313d6) (w 0x10b415f80590479 0x2624679854b03ee 0x1e1c02689970f82 0x35c24b814d0f02)) (q (w 0x260c4ff883b01ce 0x84465847706ae 0xebc3c18123094a 0x298c44c869d08ee) (w 0x8417889150042 0x20e4030876a81af 0x12f40868ca702b6 0x35e06b8021075e)))))) (q (q (q (q (q (w 0x11dc06b89d910f9 0x30d42e840d78042 0x163411285e30496 0x25bc0fb8595085a) (w 0x16a42d083c50a96 0x1f0425689810e22 0x125c3c08787132e 0x28940738477075e)) (q (w 0x84465883b020a 0x2b0427e83571306 0x4c40c989610c2a 0x20ec073810d10ba) (w 0x226434e88cb08ee 0x8406b891514c6 0x8423b869d0f06 0x11a423587f281af))) (q (q (w 0x32c0558ab2829b 0x119c41c82c50716 0x22620c9c8cb08a6 0x313c25e42f19946) (w 0x843b5c97b085b 0x9c235809a8f07 0xaec11180cb018a 0x9e53f83630156)) (q (w 0x22dc17382050051 0x1b321b1c6790d52 0x199c32f82ff008e 0xd8c36286130b42) (w 0x1dd41b78725004e 0x1c4421783c512de 0x1f0466384ad1312 0x1d244cb89ad0eda)))) (q (q (q (w 0x125c3c587810f0e 0x232c1168477075e 0x1f4023c02112c2 0x7640ea883910ba) (w 0x21f40ca85190a0e 0x13f4010897b0f06 0x10be27e876a83ab 0x27746638425092d)) (q (w 0x1d543ab8997086a 0x18342e7476b88ee 0x232c013896f0bf6 0x20e403e85cf8b3a) (w 0xe0a306c2a9056a 0x18343b5c36f0ed6 0x18361d7887d065a 0x2fc508829313a5))) (q (q (w 0x1e1c37f84351596 0x66c24b878b0f02 0x1dac0cc833b065e 0x146423b8465056a) (w 0x8244ff40bf8a0e 0x66e653819985de 0x66c03e80e7008d 0xebc30680bf1072)) (q (w 0x13f443e85070a32 0x10bc25e802112c2 0x11e010897b03aa 0x2fa441c81d9017d) (w 0x2174627887d075e 0x13f402381230262 0x11e010897b01b2 0x66c53f82bb0b9d))))) (q (q (q (q (w 0x1f45f489ff0222 0x26da0eacc4f1196 0xcec197855b0c72 0xe0c4c489d30caa) (w 0x1bc44cb84351596 0x11943c587810f0e 0xad40ec8477156a 0x21f441c829386de)) (q (w 0x8406c8c4f03aa 0x2b4017819a83ab 0x20e403e802708d2 0x14d443e87f30526) (w 0x25bc0ea85370a4a 0x265c46580d90e22 0x11dc0108ab50f02 0x66e29b8c4e805f))) (q (q (w 0x4040888bc31449 0x25bc1b186c483ab 0x18c41968613078a 0x274c1c1865507ce) (w 0xdbc0ec82b508ca 0x66c43e8be91072 0x20e403085888527 0x15bc0ea8ca702b6)) (q (w 0xa4c29285350fe6 0x2b2c01781230336 0x1e1c37889ad0eda 0xebc55a878b0f02) (w 0x844b0897b08ee 0xbe01084bd008e 0xd94635898313fd 0x6660cc815e808f)))) (q (q (q (w 0x11dc0eac5531399 0x11c43e81dd0a1e 0x1d451242938042 0x263c06888e4865f) (w 0x1e9c32f86e713ba 0x301c4f086cf01f2 0x21946548b990aa6 0x774287847706de)) (q (w 0x21f414981350276 0xbc25e8021008e 0xbe010897b01b2 0xa4e2b08b891609) (w 0x1b4415784391649 0x205c1c181b50366 0x1e5c54c86f10e32 0x6ce0e385611312))) (q (q (w 0xdb409c80d90a32 0x232c53f8283065a 0xd8e44c836510fa 0xed430b87bd0f1d) (w 0xd8c2b081b31312 0x29fc1b2828310fa 0x4e446580d9065a 0xd8e010889906da)) (q (w 0x284428f833b0365 0x139c31b863901a2 0x2c141ba86d10cbe 0x2a644ee898f102e) (w 0x11dc2b089890f1e 0x1b440fb889681a3 0x205c1778b0506ea 0x1e3c54c80e7131e)))))))) (q (q (q (q (q (q (q (w 0x3442b08989146a 0x22641b6813901b2 0xbc4bd83630042 0x10b443e40d18042) (w 0x7444e684fd0a1e 0x226409c80d10aaa 0x844bd8477005e 0x232c0d28960805f)) (q (w 0xd6421340d1922a 0xbfc0a988b28677 0x28fc63e86370c72 0xebc24b41538da2) (w 0x232c41d80e706c7 0xbfa213c50f10fa 0x28fc0a981b50086 0x109c44c83790396))) (q (q (w 0x277440b833b10ba 0x1e3c54c87490e32 0x21f42a989890f2e 0x8b423b84fd0a1e) (w 0x14c06588388677 0x114c233892100ea 0x57c2be82d31656 0x39c3d282e90332)) (q (w 0x12944c48a35132e 0x109e1ac85531196 0x181c0e5883b1131 0x11dc51a89cd01ce) (w 0x154c216c85d1196 0x34448a833b084e 0xe1c04a433b92f6 0x76c22981931072)))) (q (q (q (w 0x1d43d3857f0afa 0x154c24a8a2513ba 0x39c08081110a1e 0x11c0cc818110fa) (w 0x4e4098889910ba 0x24541ac80d10676 0x11dc06b897b005e 0xbe01088cb01b2)) (q (w 0x87c3be874505fd 0x331c2568711128a 0x205c2eb8776808f 0x11c3c78a990efa) (w 0x32aa023c69d0e4a 0x254c2af898914d6 0x145c23b836f008e 0xaec11e40958a0a))) (q (q (w 0x259c1058839106a 0x3440e68afc81a3 0x1d241b682ff042e 0x25206bc7970de2) (w 0xbac1b082c90506 0x232c116810d05de 0x146c43e89670416 0x25601080d9097a)) (q (w 0x331c388839f0e45 0x1d244cb87e305fe 0xdbc52d880b0ffe 0xbac14182c90d3a) (w 0x8b423b810d06c2 0xcb44b3820b1196 0x6662ad84248327 0x10d40b789e5198e))))) (q (q (q (q (w 0x3e43ff8805132e 0x11dc34e886f14b6 0x364196819310fa 0xc8c5ab896e82df) (w 0x39c0888a2500ea 0x82c13c816f1966 0x8404a84bd12ce 0x56c03d8a24812b)) (q (w 0x9e43c2816f82ba 0x4e4098889910ba 0x259c23b80950246 0x20ea04ac02f0042) (w 0x331c2124193821a 0x1ffc402899713ca 0x32cc1968a5b163a 0x33620e6c51b08ee))) (q (q (w 0xcb4309896f04da 0x39c58e8ac116ae 0x34c2af855b039a 0x22640c9887d0a36) (w 0x232c23b869d14c6 0xab452041cd8416 0x1a7402384650c72 0xab60398bba808f)) (q (w 0xe7e21a83c7191d 0x145c282804712a5 0x17e44b7404788ee 0xe7c0238ab9031e) (w 0xab441c846500d6 0x28941b58899137e 0x298c07381050592 0xb9c4c1838b0d3a)))) (q (q (q (w 0x8b41ab82ef04da 0x259c53e89210416 0x2dba023c0211196 0x9b417385b705aa) (w 0x1ac4309832d05de 0x202434e848b1582 0x181c28d8b2313de 0x82c23b804710fa)) (q (w 0x734010885d12ce 0x2454017896701b2 0x2d0a023c021012a 0x8f44b782170796) (w 0x1e0403a83231476 0x5bc0888b03144a 0x4c444c885d04f2 0x248402381230272))) (q (q (w 0x11dc04a891514fa 0xbc4b3820b1196 0xc2c48a40478042 0x19e442e89d5012b) (w 0xd9417782e7021a 0x22bc4b741cd8a6e 0x20e40688027042e 0x16da013c8cb14fe)) (q (w 0x76405f83a90076 0x27fc03d80270176 0x9e40e6887d02de 0x259c10585ab05de) (w 0x6cc44c403b8042 0xcb453f82830076 0x14641b788cb05de 0x259c10581cd10fa)))))) (q (q (q (q (q (w 0x205c5b3403b8042 0xf2c3c98a990f96 0x1d4191896f0e22 0x11dc01d8111144a) (w 0x259c13c897b0416 0x125201dc36f0042 0x27744c48cc70332 0x1d543ab8997086a)) (q (w 0x9c0ec82b50706 0x11dc0b789ff00f6 0xdbc13c81cd10fa 0x259c10582ef065a) (w 0x158406b8988817f 0x29fc16480bf1132 0x232c17782eb065a 0x25ba05fc9670416))) (q (q (w 0x1d44cb83230e22 0x44424a8a250f02 0x11dc01d80bf01ce 0x259c13c897b0416) (w 0x207a01dc0d90042 0xec48a8a7d1242 0x844bd89671196 0xc414d825c8077)) (q (w 0xb54360811f0c4e 0xbbc173838d0cf2 0xd6453e86d51242 0x73401d84bd122a) (w 0x259c10588cb0916 0x2db201dc02112f6 0x7740ea40bf86ca 0x21f42878427122a)))) (q (q (q (w 0x3461058477017e 0x20e206bc0210979 0x8842ef823d00e6 0x189c4c1825d144a) (w 0x143c3d286c510fa 0x2624216899709fa 0x29f4465892110ba 0xd6417382d50cf2)) (q (w 0x35c48a85530416 0x259c01d896101a2 0x289201dc02112f6 0x5bc08880d1998a) (w 0x2b5c12e40d784f2 0x8409180d682df 0x4e4098889910ba 0xbc4b380470076))) (q (q (w 0x25ba017c4c30042 0xbfc3888217051e 0xe0c3aa8743132e 0xcb401381d9056a) (w 0x27fc088807b05de 0x21f423b80d70246 0xdbc4b3820b017e 0x9e46581a5122a)) (q (w 0x9c44c81390525 0x9e46581a5122a 0x29fc48e826d02dd 0xee1208245052a) (w 0x11e51289ff1989 0x11c06bc11119bd 0x258428782f104f2 0x11dc05f887d004e))))) (q (q (q (q (w 0x252013c9670416 0x252023c85d06b2 0x19e416a811f143a 0x122c02382ef05ce) (w 0x259c105868d12f6 0x25ba0b7c85d0d22 0xdc2da85f912e2 0x11dc02382ef04da)) (q (w 0x8442e81310416 0x1a344bd865902de 0x5be010869112ce 0x1b3c48a836b18a5) (w 0x247454c88170616 0x232c2a980471842 0x2584010885d0262 0x195c32e802702de))) (q (q (w 0x1a444b3868d12f6 0x9e01784c30042 0x2a8a017ca0b0d61 0x143458640479586) (w 0x1ec03a87b282df 0x9f420f862c8333 0x73657185b28367 0x756086836105dd)) (q (w 0x9f63fd85870d7d 0x7b2147c9df1569 0xab655a829393be 0xee1058a2f0075) (w 0x1cb2191cbd5091d 0xdc571438d86b2 0x2fca1cfc5b50b66 0x109635282cf18a2)))) (q (q (q (w 0xbbc169820504b9 0x86c2e0442785d2 0x186c66b442d8c6a 0x10e609e87e4885f) (w 0x1042247c6210921 0xd7c47544ad8cbe 0x8447f44e790d2 0x9b41cf4027804e)) (q (w 0xebc247451f9966 0x15be10585e2891f 0x30122c3c301004d 0x19bc2da45c1879a) (w 0x177e64980e28b9f 0x90414ac2950455 0xd0c58e460d848a 0x59464f80e710fa))) (q (q (w 0x9c23b89ff00f6 0x18860108a631132 0x216c0af80ff01a1 0x1884584887d01a3) (w 0x188601080270d3a 0x9c31ac30510b9 0x2842310c6210042 0x25ea32ec5170a0a)) (q (w 0x2d3a310c0210c42 0x191c560466f865a 0x143423b869d18aa 0x27744d687a70afa) (w 0x143423b84950f02 0x1c8e32f874c8de3 0x154c56883cb12fa 0x154c378472d8c62))))))) (q (q (q (q (q (q (w 0x1d0e0ef8b7c8de3 0x15f2310c4c30c41 0x24523a6c49513be 0x146c41e476b8602) (w 0x1df618280268eef 0xf4e1e983d11809 0x9c3c1c6d50ed5 0x1e1601089610c42)) (q (w 0x327c3c7882510f9 0x11dc09189ff1302 0x39c56989388fc7 0x1f8c0b1815f00c2) (w 0x209634a802108ee 0x2a64578881716d5 0x4e41bc89810f1e 0x11dc2a988251132))) (q (q (w 0x1e141d7802110ba 0x1e0c3104785804e 0x2f8a3c1c0270042 0x16d435d8627046e) (w 0x20940b183a90b62 0x8de01088cb0fc6 0x54c1e6803f07d9 0x1e9440b82ff03da)) (q (w 0x265c54c87490eda 0xde44c087970f26 0x17e411b88990272 0x1184396896f0b36) (w 0x25842a98587122a 0x24cc11684770f06 0x1e144b382cb10ba 0x8de01380210c42)))) (q (q (q (w 0xb0616082bb04b9 0x245436a855312c1 0x8de3be82368f07 0x245416685611131) (w 0x25842c3877d9196 0x1e162a980210c42 0x1b1a412c3df0ba1 0x3ec43e853706be)) (q (w 0x1e3c4ee836301ce 0x11dc2c389151312 0x8dc31080270d2a 0x844b087850b3a) (w 0x1b1e09c889886c7 0xd8c2c38915059a 0x84465862112c2 0x20e4656889886c7))) (q (q (w 0x294c1af82c50302 0x27743d28aa110fa 0x11dc4c4878f132e 0x161c48a88359196) (w 0x8411b8621004e 0x22621b1c3630f0a 0x161c48a813904e2 0x8dc465862106c6)) (q (w 0x3ec43e43638042 0xd7c15c8a1e8f0b 0x65c648485b94a6 0x18c41e989ba90cb) (w 0x7dc011882b12de 0x141c1d4886505c2 0x35451a8497081e 0x11dc42d887d01f6))))) (q (q (q (q (w 0xd8c4b389330d2a 0x1c641bc80270596 0x1e3c4ee87970dea 0x2a6440b87930f96) (w 0x226411b81391312 0x1df448a88cb059a 0x8431089610b0e 0x14dc3c28a3486c7)) (q (w 0x226409c836309fa 0x161c48a877d059a 0x1884013869512c2 0x20d21b1c0211196) (w 0x6042a988990272 0x227a1e9c8cb06be 0x143c13888990aaa 0x24541e9887d01f6))) (q (q (w 0x9c34a83630b0e 0x8dc01088cb0c42 0x4f40a087ae846f 0x1c4c0b981b686c7) (w 0x54c45980010086 0xde41ba863705fe 0x12a2000c4ff175e 0x18c41e58a6d0e46)) (q (w 0x192c56685828087 0x6de14b8a1e82a7 0x15f21e9c05707bd 0x118c049428f851e) (w 0x11dc14984948127 0xab623b82ac8527 0x207c1c78b17137d 0x3ec28782928b0f)))) (q (q (q (w 0xe6404746218d2a 0xe66058825c811f 0x8411b830311cd 0x1e1603f89608e47) (w 0xbc23e5c10d150d 0xe3c1ca8b17137e 0x1f2c43e83591196 0x1f2c43e850f1196)) (q (w 0x217423b872311fe 0x57a178c0211196 0x1f2e07387a51356 0x287c27e82930afa) (w 0xd7c529838f052e 0x1a54310846110fa 0x20d62a988cb08ee 0x8dc47382f10f09))) (q (q (w 0x18e450842f18042 0x18e431b84ac8f0b 0xdd61ba86d10d9e 0x13f4287875310f9) (w 0x7b43e58292895b 0x12b4156429388ee 0x2bec14942ad8b3a 0x2892256c47703da)) (q (w 0x2fc54d88e10426 0x12b4287887d021a 0xab44b383590042 0x1e0c4b0872311fe) (w 0x8dc42e82f10daa 0x33bc4b042ad8042 0x12b629b885a85e3 0xea417081f71055)))))) (q (q (q (q (q (w 0x3ec51a849710ca 0x1bd44ee84ad10fa 0x26243cb878f0e32 0x226409c83790596) (w 0x239c4b382710efa 0x20d44b085f50bd2 0x1a54465885d08ee 0x205c1658000895b)) (q (w 0x1e5c54c87490e32 0x48c3f189891132 0x239c43e829301a2 0x1e0c4b085f50c42) (w 0x217406c84ad0daa 0x17a44b340018d2a 0x25bc00082ac81a3 0x32cc105839e8003))) (q (q (w 0x17a447389670b36 0x23fc1ac85d30bea 0xab4245896f0002 0xa4e2f988448003) (w 0x25d44908029047d 0x12b62cd8a7d0416 0x2310c30711f1 0x23ea000c2ad0be2)) (q (w 0x179c4b184ad060e 0x25ac46285f311c6 0x44b980210ba6 0x28ec4d6895e8003) (w 0x67c042819c855b 0x239c2ee8236810b 0x6764b980010606 0x8b423b872d05e1)))) (q (q (q (w 0x177401342f18bca 0x40ce82f111ce 0x1784010419d92e6 0x6000819d05e3) (w 0x20cec5eb0b99 0xc3c00045e5860a 0x1aac098833a8bd7 0x18ae31586c48677)) (q (w 0x418985e511fd 0x147e105851e8bcb 0x1a4400089330675 0xd642e9851f12ce) (w 0x239c11b848b0bca 0x418989730bd6 0xcee2f880208003 0xc24000c001122a))) (q (q (w 0x2d8464c45e5908a 0x1afc20c87fa8bd7 0x1cb60858ad48e47 0x17323bec4f5030d) (w 0xa94412478387b6 0x235205ac0b50162 0x17a43bc47cb821e 0x1f8e3418a9c8ef3)) (q (w 0x2d923fdc39d125d 0x1a0c60448258bb6 0xd063478340906b 0x35242dc68b19e5) (w 0x1a2c55140d581da 0x21be2ac8cac81db 0x1bb2213cc1d084d 0x15b455346ed8d1a))))) (q (q (q (q (w 0x227e0068bc2912f 0x27d2217c603085d 0x17e425648b38c06 0x2d614e80b4895b) (w 0x2b42069c69d01a5 0xd94093429d8bba 0x10e2ee8042824f 0x17aa212c3730849)) (q (w 0x1a140b345eb8baa 0x1046144841082cf 0x127245bc3651535 0x46c29e82e90cfe) (w 0xff444f48c586ca 0x59e2f38166913f 0x246ac3af167d 0x149413e48e38602))) (q (q (w 0x9cc1ca427d8d4e 0x238c47f42738d82 0xec5478c6091c7 0x25bc2cd820b19ee) (w 0x174c2f485dd12ce 0x24763518a1091cb 0x9622f2c4c30bc9 0x2b2c3a3425986a2)) (q (w 0xabc15587348e8f 0x109e53f8426925f 0x8dc24588e511c5 0x8de26189730bca) (w 0x8dc262830d0001 0x13162f388bc8003 0x160a21cc1410871 0xd425145e58e4e)))) (q (q (q (w 0x100e21984028e4f 0x46604481190359 0xcae29285350655 0x2b40e0843f0195) (w 0x18941dc85b6815b 0x9a4130865491c7 0xe3c0db839491cb 0x251614b825c836f)) (q (w 0x258e2cd820d15c9 0x156c23e86a309d9 0xccc19f873289db 0x11f43bc877492d7) (w 0x2baa4b8c4ab1046 0xc1447f4107820e 0xc1c42e497d8626 0x25f64be88471303))) (q (q (w 0x15e24c1c5f10c95 0x541d049898906 0xef41dc84050022 0xfb41d685c09357) (w 0x1b540db45c187de 0x26ee18988fe936f 0x275629485390d69 0x12aa031c46500c5)) (q (w 0x27662ad847d88fa 0x1632445c47f1115 0x113c02f458d8896 0xcba1edc3db0ba2) (w 0x29c062432f80f6 0x17e42d7832493bf 0x120c13e86bf09f2 0x26cc2bc827d8d4e))))))))) (q (q (q (q (q (q (q (q (w 0xc964e489b71082 0x10544d9827d0fe5 0x1b542c989b71082 0xc1c4658301122a) (w 0x9f656388450a62 0x9f613e830712c1 0x23ac36a82cd0649 0x23d447f8531061a)) (q (w 0x2b1c422827d1146 0xf0427c427d894a 0xc963098b3c859b 0x9f44788307128d) (w 0xa6c4d945798002 0x7022d7c393072a 0x2ac05681b90aea 0x1a9e10282e68aeb))) (q (q (w 0xdfa4e4c06b1071 0x23d24f0c24b049e 0xd6417349e5860e 0xf024f5c1ef03e6) (w 0x45462d867f109a 0xb321e0c531138a 0x15ba166c531193a 0x1c44ef456f86b2)) (q (w 0x19e4173484d8802 0x277e1ac8a170416 0x1c8c20a86770599 0x10141d242cd8a62) (w 0x116c28985848e47 0x237618888dc88b7 0x27d641e81db1035 0x282e1cd839d0951)))) (q (q (q (w 0x10a273c5ad09cd 0x228a021c29d0cc2 0x19dc57b429d983a 0x16b608781eb02f6) (w 0x148250bc35f0a7a 0x1c40ad45219766 0x14f40f5817a943b 0x117c289857c82f7)) (q (w 0x16e42cd85fc83d7 0x44c3f245fd8b6e 0xe4c15089b2943f 0xb1403e80cb072a) (w 0xd8c08a8ca6945f 0xd8e44488eb1052 0x48c4b8c3c712e1 0x90c11189b2946b))) (q (q (w 0x295c3f64a3f991a 0x4e4255865b0d32 0xac4864a418996 0x22fc46bc8d70d0a) (w 0x290e04c857b061a 0x7bc0f88bd70fcd 0x7c60098009001e 0x1a643f689971481)) (q (w 0x15ec04c830d11ae 0x643f247e78996 0x329c1e6813d0dce 0x1b9e06c82fb02ba) (w 0x31402f841b1835 0x2940a082250196 0x1b9c08981030fca 0x10c21a88f907e2))))) (q (q (q (q (w 0x23ec413807d058a 0x1fb406c88eb110e 0x329c00c8a3480bf 0x2444414836305f6) (w 0x17c0158115121a 0x15ec0ed85130a06 0x265c3f7898f01b2 0x1eb42be84fd0fda)) (q (w 0x285c434405f8fee 0x231443542fb8056 0x17a17dc2fb11d6 0x222c3f382fb08c2) (w 0x235c34c87ed132e 0x132c2bd8307061a 0x160a02fca430132 0x118432b865b13da))) (q (q (w 0x2bca17dc4cb117e 0x1f940c3805307fa 0x56c1c580df064e 0x6a408c807d058a) (w 0x23ac43488270a7a 0x73c4fd84e71966 0x4662bd81af0392 0x17e403e82c5147d)) (q (w 0x139c04b8868830f 0x61c41381db13f6 0x166c2fc896312ea 0x23ac451804311f2) (w 0x25e0008119110e 0x1ebc1de86bd190d 0xbac2d5815d0cfe 0x45413c8cb31112)))) (q (q (q (w 0x46404b802b0416 0x15ec0008307061a 0x17c17d80990996 0x25e09a891280bf) (w 0x46630186050c95 0xfb41f3801d076d 0x17e2a9805e803b 0x132c3fb87ad1895)) (q (w 0x24d442b41878aa6 0x215417a82f7095a 0x196432d86850956 0x210c26581870d32) (w 0x61e18388470aa6 0x154c0c3899718e9 0x17c04c84cb1092 0x13f446941878626))) (q (q (w 0x9fc42b86c5055a 0x31410b822508a6 0x1cc052823d0196 0x47408486790f72) (w 0x26fc21382050d4e 0xb1441f838b06fa 0x231441e89f50392 0x154c183884706b2)) (q (w 0x26426588491086 0xc34189818700be 0x61e342869880bf 0x9fe33284a70b7d) (w 0x17a17bc6570d31 0x176c42b405f8be2 0xd8e2f6890c85f7 0x12721dbc05f11b9)))))) (q (q (q (q (q (w 0x33bc1db4427821e 0x242c01589e4876f 0xedc02f885300be 0x139e4f588a2894f) (w 0x1712302c11d0f71 0x18c451d8b0f05fa 0xb6a17ec4cf0796 0x26b431886cd0cbe)) (q (w 0x1af634c87ed1476 0xbcc17a86090b85 0x1fb434c86590cb6 0xbf61e585f105fa) (w 0x196436686b305b5 0x18c417e86bd0cae 0x277a17ec4cf0be2 0xc3442445c38daa))) (q (q (w 0x243c0d286208c13 0x230402f895b076e 0x129a0d2c30d05fa 0x25c425742fd8626) (w 0xbf618682fc894f 0x17e0d2805f04f9 0x33341dd88e107e9 0x4541e085cb18b6)) (q (w 0x9f61db805f05fa 0xbf413e838d1091 0x9f618983b700be 0x1c2a1ddc67702f5) (w 0xc3413e43c188ca 0x188603a87d284fb 0xe944d582250f05 0x316c33884850906)))) (q (q (q (w 0x17e44b1859b1362 0x102a32cc115199a 0x17c32c85310b86 0x69413e82fd076e) (w 0x13244b0405f861a 0x9f62a98042834b 0x9f217ec7010e6d 0x28f41ba427d8992)) (q (w 0x204033802486eb 0x960fe83b301ee 0x177a033c4610231 0x2e1a040c3770436) (w 0x25ea07bc66d0ce6 0x2dc211bc2370786 0x14942c743b78536 0x102e183860a8787))) (q (q (w 0x170e483805f1211 0x177e3798a9111ed 0x182e0f981f50d01 0x1966478800111e5) (w 0x19de02f80010f45 0x305a340c98f17b5 0xebc5ed46b38916 0x1b9e00a81208d7b)) (q (w 0x1a5c25a867b0ba1 0x173c33d84b48e17 0xc404d45cf8b6a 0x28bc2d786fd08d6) (w 0x294c0b2835d1366 0x1f41ca839303e2 0x7c636a80bb058a 0x164c29885250dcd))))) (q (q (q (q (w 0x294c0f8838d08de 0x16be36a8cef0572 0x1b9e41c8307104d 0x2c9409b83211791) (w 0x1b4c0fd8637013e 0x1bd401289ad05c2 0x1da43b3876d0e32 0x1a541d783e90ee2)) (q (w 0x25cc44c887d12ce 0xdac1658307128e 0x1dbc1f4409f88a6 0x23c4379880f09b2) (w 0x17e4373809f11fe 0x19d434d85c90ba6 0xedc141838d01b2 0xcb4529825304e2))) (q (q (w 0xae41c982a3072a 0xf1435f84530daa 0x1844de84bb18e2 0x33c09f82150912) (w 0x105420c854b0242 0x101c29a85930b1e 0x7c41c680e70b5e 0x33bc36a82b914a6)) (q (w 0x33e18387e4813f 0x57c470813f144a 0x27e677838d013e 0xedc04f803119bd) (w 0xc667786d50572 0x218a04fc5670785 0x1b54004800b1366 0x228c18388ca8243)))) (q (q (q (w 0x1b5443189b3042b 0x3ec5d54321871a 0x1fb466789dd135a 0x13f429b854b0fde) (w 0x164c2c885f10d32 0x13e43d1846f09b2 0xe9444183a106f2 0x1fcc00882710d12)) (q (w 0xc8420286b5002a 0x1b5404f80310242 0xc667781f1071a 0x25ac001847b01a9) (w 0x193c3f08715010a 0x86c10e86c10c26 0x85c385896f0c62 0x7144b984b70246))) (q (q (w 0x184c318864e813f 0x35641586c112de 0x27c06a874705fd 0x20e444c887d0596) (w 0x48c06c8307128e 0x173c2e9836b096e 0x136434382e2813f 0x27c47f882711e2)) (q (w 0x13f421581f1071a 0x210429888ab0a6e 0x12dc0a1844108a6 0x9cc1ca82a9071e) (w 0x1b0430983f319de 0xc42b58591087a 0x248407383290daa 0xe3c00c8cdf006a))))))) (q (q (q (q (q (q (w 0x33bc4d983fb072a 0x10f425b813f028a 0xc42b586d50b22 0xae41db823c813f) (w 0x27c03d8cdf006a 0x51409f821507f6 0x15ac2c8843d096e 0x1b54677838d0062)) (q (w 0x27e15c823c8063 0xc406ac3130f71 0x1a1c34488f08243 0x12ec279857683e3) (w 0x18dc3684215896e 0x17743ef42738aae 0xca626984988643 0x5fa1e1c4e111dd))) (q (q (w 0x12d20bfc6a9069a 0x12d21f4c6730cfe 0x31b2202c3a3074a 0x84484441989b2) (w 0x18dc45944418b86 0x1f4431144898c72 0x117c5ae44f38e6a 0xcf44fd82e888bf)) (q (w 0x29d227cc2d9065a 0xd2c1c7457788c6 0x16be03d86208b23 0x173e000805f1279) (w 0x9044908a7d0bf5 0x17c32c4621847a 0xc343d7462391e6 0x193e009800f0012)))) (q (q (q (w 0x1ba232cc9cb0ac9 0x232a344c1ef03e6 0x10c4508464f8c9e 0x8741e785c48d7f) (w 0xf3e1a18016843b 0xbc452783790bad 0x7cc0f786e91162 0x1e72369c0091086)) (q (w 0x28c427b46e781da 0x210c37488b11026 0xa72385c1f303de 0x13642868b79065a) (w 0x11d42f18c708e6f 0x43400b8b230712 0x22e40b1815f01ce 0x1fbc4ee899b0e6e))) (q (q (w 0x1c2c36984d909ee 0x178434385bb04a6 0x1ba445882f10f6a 0x193c45181f303de) (w 0x4c00780091086 0x125419688a484a7 0xe26452849485e3 0xbac14e80e705e1)) (q (w 0x1a1c45181ef03e6 0x139c12988ce853b 0x2451283070c9e 0x278a129c00f0026) (w 0x7bc57f42f19386 0x9342d9862d03ea 0xada0fac1f503de 0x309c2be424d85fa))))) (q (q (q (q (w 0x1b4e1898a2485fb 0x94a385c37317e5 0xddc21742538626 0xeac30d898a8e6f) (w 0x94e12987b68e8f 0x1e6a273c4e7114d 0x14cc2514317862e 0x139c1c0864e8947)) (q (w 0x7d426244e785b2 0x228414e44c58ba6 0x289416c84c509b2 0x3c00b88b10a36) (w 0x139c46780090026 0x7d42fc8316853b 0x1fbc4cd80a1117a 0x13f443687b90d32))) (q (q (w 0xcb4467868316f2 0x2451284e7098a 0x182c34d800f0026 0x7d614e84810d2e) (w 0x7d437484e30f71 0x289414e81ef03e6 0x94c00780130012 0x3c0098009144a)) (q (w 0x289434480d483e7 0x1e8c00780130012 0x289427384c50042 0x7d600780130012) (w 0x7d43da81f31839 0x7ce00780130012 0x1b4a0fac6870711 0x94e00780130012)))) (q (q (q (w 0x210c327810d1845 0x14cc5f3429d83de 0x7cc129829c862f 0x4c0048a25019e) (w 0x50c51c4009801e 0x7ce1868a248027 0x94e2eb86970f6d 0x168214ec5050d61)) (q (w 0x145c3a3438987c6 0x9944fe8a10898b 0x192c145865f063e 0x18c415689d71642) (w 0xc7e4d68a3b0be2 0x139e2528379149d 0x1fb43fa8acb063d 0x1e8c27b850b09fe))) (q (q (w 0xe5c3cc84fd0936 0x176c00483a50742 0xbcc156431f88c2 0x137418f857d0f4a) (w 0x4c60085db08c2 0x28943db83791106 0xe941d184bb0d2e 0x241fa840107f6)) (q (w 0x139c25b854b09ce 0xa156c0090746 0xf52075c0eb01ea 0xa7c32040f58eb6) (w 0x1ee214fc5cd0b8e 0xab6156831f8da6 0x152c3db86970809 0x1ffc4d689850bae)))))) (q (q (q (q (q (w 0x1a7415680090d62 0x1e8a273ca250d06 0x139c27e851b0936 0xd641ab87b3002e) (w 0x2ee41d283a1065a 0xfd420083fb03e6 0x13644e340178012 0x179c53d870889cf)) (q (w 0x265406a460b8ba6 0x182c273854b07d2 0x126c3d1851b199e 0xe8c1d083a709fa) (w 0xfec0f98bb9074a 0xab400483f50802 0x1b9a273c7b3144a 0x33bc4cd85e30416))) (q (q (w 0x1a5c3db85d71022 0x241d283a3096a 0x1ecc34e8017055a 0x82c67746d389ce) (w 0x3b430987090b6e 0x2614408899b0d5a 0xe9c27386d30a96 0xfd41fd83a10802)) (q (w 0x1a0c34e82ad0012 0x1e8a273ca250f66 0x138426a8b771002 0x12d44d682528da7) (w 0x271c34c854b0fda 0xe8c2738c010da6 0x1ecc34182ad074a 0xfec1fa8a250c16)))) (q (q (q (w 0xe9c00484010742 0x7cc0908bb884a7 0x241fa840107f6 0x1a82090c253144a) (w 0x33dc3d1879d1166 0x263c5bb879b1002 0x1a643f783130622 0x18e434b85c70ba6)) (q (w 0x197c35287b70c5e 0x1b3c63e86d10cae 0x1b4c1d18397074e 0xab45a882730742) (w 0xfec0908c01144a 0xab6004840107ea 0x19cc2a086a70c55 0x20040c9856f0cda))) (q (q (w 0xc445bb879b080a 0x152c2ac88830626 0x7cc5dc83a1055a 0x30041298017144a) (w 0x10041fa83fb0242 0x1a1c3af41938012 0xc4c2ed8b770d32 0x5c34b8b390f6e)) (q (w 0x28940908c010da6 0x10041d083fb07ea 0x64c4098a310012 0x176c14f87b6802f) (w 0xfec1d183a70ba6 0x200406a41f38012 0x7cc34c86870f46 0x48460086d3002e))))) (q (q (q (q (w 0xe841fd83f5144a 0x204c51880090802 0x5e51280cf0326 0xb6a067c68d1529) (w 0xc8c50840d58c62 0x14742848335068a 0x20d430787f68243 0x2fec26786770f66)) (q (w 0x10041fa83fb002e 0x12820c9ca250012 0x13f428a8ccf0f96 0x1e8c1d283a10326) (w 0x19dc3d985f10042 0xfd41fd801717f6 0xc7c51280090802 0x1e8c1d2849a8327))) (q (q (w 0x2fec51285f10042 0x10041fa83fb002e 0x1ac20f9c0090742 0x7cc27e8533079e) (w 0x64c6008ba10fca 0x1e8c34183a50742 0x1fbc4cd85f10042 0x133c33b87b3106a)) (q (w 0xfd41fd801717f6 0xc7c51280090802 0x289433b87b30d3a 0xfec1fa801717f6) (w 0x32ea00bc0090802 0x159c65d41938ad6 0x94e1a286ae83e7 0x198432f8657091d)))) (q (q (q (w 0x311c09080a0853f 0x266c30a869d0fc6 0x2b2c3f689ad0fde 0xa7c35640a18fea) (w 0x21ec0208bf88243 0x13fc2308acf1272 0x1ed2156c3af0a16 0x56a16dc1010222)) (q (w 0x1c43da431f821a 0x1ec3da439780ee 0x19a458343a780ea 0x1a3437182e10cc6) (w 0x19e435b82e8879f 0x263c12b849087eb 0x1c9a12bc69113ba 0x110c06240398072))) (q (q (w 0x11545764401819a 0xf5c599448f8aa2 0x1a0c48d44b58d2e 0x43c25144e783b6) (w 0x1214084849c8947 0x1506608851e8a3b 0xe8a2a8c359140d 0x30aa06dc03501b6)) (q (w 0x1d467743a38ada 0x22b2305c1630adf 0x23840b2849d005a 0x592251c5330946) (w 0x303a307c8030332 0x27ec24e462b8aa6 0x198e24584fd0a2a 0x33a1dcc3b9195d)))))))) (q (q (q (q (q (q (w 0x26bc07640cf853e 0x152c14fc69d130e 0x1a8659385d68cef 0x1972251c10f0945) (w 0x115c32546b78c6e 0x51409f87e48da7 0x1b9e0a181628dc7 0x12e40a481470809)) (q (w 0x101638f8c14828f 0x186441282611931 0xe244e046e98d0a 0x1ffc4028a3b0f7e) (w 0x2a0c2be43898b2e 0x1c7e346850d0e13 0x139a393c665165d 0x19437044e789ba))) (q (q (w 0x10e40af474780d2 0x151e2a388868eb7 0x7d23b7c5591441 0x15642a341f59142) (w 0x119c52e45478a96 0x23c418a88f48ee3 0x103c20483b50afa 0xea448088ff0c46)) (q (w 0xc5423088f48813 0x240447f862311e2 0x98432a86f30752 0x22cc2d084091422) (w 0x23b41ba86390c6e 0x197c368892711f6 0x263c1bc86cf0d46 0x2b2c3fb87ad0fde)))) (q (q (q (w 0x261c47f86990fea 0x15cc35a42618b3a 0x72c2c143158ae2 0xc5425b44098ab2) (w 0x26b413047838286 0xfda0c3c1870fda 0x15640c3426187e6 0xfde1d58ad8830f)) (q (w 0x1154365843307cd 0x1041ea44338aae 0x15f23ccc3e707de 0x278a3cdc55708aa) (w 0x266c4d686ad0f12 0x2de43f787ed063a 0x1e2634e8699138e 0x319a13dc27b0135))) (q (q (w 0x1fea3cec59b0bf2 0x30fc00dc01b0866 0x24e420986610cca 0x2abc2ef8c9711aa) (w 0x1fdc4ee898f135a 0x23ec27b87ef0fda 0x23dc47f85f10d0e 0x17c447f45df8de6)) (q (w 0x1ede2b0829e8f47 0x1f2e44384cf1519 0x188c48081630872 0x23fc3d18c8311e6) (w 0x284221cc075000a 0x1ba4216845f0e16 0x124222fc6310b2e 0xf7465c4491811e))))) (q (q (q (q (w 0x1f94081815e8fa3 0x1f7e0898a4a8fa7 0x33ba3f3c4810fa6 0x1f9e3f386e300f6) (w 0x1f9a412c11319e1 0xb4580456f8ade 0x1fb2016c6e302b2 0x17c434186990dee)) (q (w 0x26b4518888482b3 0xde42bf87a50f52 0x334c43481c90ab2 0x13f42f881591202) (w 0x15cc5c187d282b3 0x221c24089d50fbe 0x2f2c3f246f7805a 0xf141f587df0752))) (q (q (w 0x120418a87831706 0x191c2be431580c2 0x30ac2a5878393c6 0x139c413807100ee) (w 0xc541f9853b10d2 0x26b455787ad0fc6 0x1fbc3f687f71336 0x17c445184dd0d32)) (q (w 0x1a0c016888709fa 0x562016c6f71202 0x286c03bc02d09ba 0x126a0acc7e50206) (w 0x73c03b83159832 0x2e0c413854b08c6 0x17c4030848100e2 0x1f7c0ac407789ba)))) (q (q (q (w 0x23d203bc48100ee 0xc5203bc0770ade 0x209c2a3846303b6 0x40c3f28c7900a2) (w 0xb44128a1b13f6 0x221c2b788f509ba 0x120424585f100ee 0x1f5a016c8ff00c2)) (q (w 0x33ac37140778d02 0x10e43f24159805a 0x3740b088d10226 0xb60ac802d158e) (w 0x211a0acc5591369 0x1f3a016c02d1376 0x11842eb827308be 0x23e447d88ed105a))) (q (q (w 0x1a0c52f431596a2 0x2c441a581aa87e7 0xc9c4a241ab857a 0x263c4cd88ba88bf) (w 0x15be15186408a8f 0x18c42ea80770c99 0x166c2fc897480ef 0xcc21083be8d03)) (q (w 0xebc30a8a90877f 0x213a210c98f13ba 0x77455546f7982e 0x24dc02f89188fa7) (w 0x16d457283a08fcf 0x20941098016904b 0x20a62438a9e904b 0x210e26884e312a9)))))) (q (q (q (q (q (w 0x4160828117002d 0x21421dfc3bf0b6d 0x16c2431c84f0002 0x17d447348839356) (w 0x44aa42938526 0x44c1fd45f5928e 0x42430248858206 0x40c0898a248c0b)) (q (w 0x9ae18e826a9143 0x161e1ac86d50b0d 0x5a0a0c1411439 0xbbc10982e905aa) (w 0x3ac23d88d4914b 0x1a438e87210dba 0xa444f140eb80ca 0x14bc3f946dd930a))) (q (q (w 0x5dc0df48ab8a46 0xcae298832a915b 0x36a0d2c4cf0349 0x45430240db83de) (w 0x12b600484ac83df 0x5fa302c3550d4d 0x121c0f9417f86f6 0x121e34684b283e7)) (q (w 0x1af220cc5ed0831 0x180c27944b38d22 0x1a9e3488c3e89e7 0x3520a3c697028d) (w 0x134c1fb40d58bba 0x9ae301826a87ef 0x95a247c3c7091d 0x282c4114257875e)))) (q (q (q (w 0xe262ec83888c07 0x482050c5e70141 0x71404241218d22 0x71650584a6810b) (w 0x1cca144c28906e9 0x5a1bac73104aa 0x82c0e644a78016 0x2b6a0e6c59b19ee)) (q (w 0x24fa35ec55906f2 0xcec48448238002 0xe8a45cc915120e 0x4c3ee816300a2) (w 0xa8c13b43a38286 0x5241ec81c108a2 0x946218825084ef 0xf66474805f11b1))) (q (q (w 0xa2e14582910b89 0x6fe0e080df037d 0xa464ee898f1669 0x5e60bc852709f5) (w 0x82c53e8921047d 0x114619d897a8863 0x299a27dc31111d1 0x2d415183df00b6)) (q (w 0x2d6202dca23088e 0x1eca05ac7df0cfe 0x2712151c145027e 0x183a1efc4830a46) (w 0x2e9c4744447822a 0x180c3974447888e 0x59446681988a4f 0x111c4a4845112ae))))) (q (q (q (q (w 0x11e423d808e8c07 0xa8c0cc81628c1f 0x255c30181110202 0x666223894908a2) (w 0xa8e249860f0929 0x6664bd819909f5 0x1fea223c65b0cd5 0xebc24988d50826)) (q (w 0x13ee1148c368827 0xa8c4ee87ef1811 0x180e26c86870a36 0x1e22307c10f02c9) (w 0x13b42bf8b790316 0x1fdc3d68a310a02 0x1b720c5c5530996 0x198421944ed8aa6))) (q (q (w 0xebc47d88d50826 0x19ae56388d08827 0x1a0c3f1826b0d61 0x18e4217426b8d3a) (w 0x118428a8ca08dbb 0x115622a85828e5f 0x133c62b8b7b0e21 0x15f420686ac8e23)) (q (w 0x283449c440d8a22 0x30f42d847898926 0x20b434b859b0b8e 0x19841fb45b18c5e) (w 0x16742d887cf0d9a 0x7c447884dd11da 0x118447f8b51005a 0x24e405e82b687ef)))) (w 0x13cc38183ab0e72 0x2fdc4c182651166 0x16142be854f0d92 0x15bc79b08c2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1823994134176776196),(4,163),(5,119860593524869),(8,119860593524871),(9,1013428126947205273),(10,119860593524883),(11,9798992004),(13,285876298379782353979646716241839677559571091260776454),(14,6653432566578965880630885573296198),(16,66527433515093),(18,15385039450175134900229),(19,6235476935654773530676),(20,1040433780048076967),(21,8265100717857529208985),(22,118211795648564),(23,2535603292888619861287167127601212),(24,1139534415212847257),(28,120960574595205),(29,9335097462316812542088),(33,56631157784663),(35,7708197100478817945883887130083396),(42,113260906021007),(45,609138741169542768072821629087),(47,139102516093015),(49,12101532535097921773575),(51,202317321011297),(59,4280131070491999371312),(63,1843241),(64,4501501007125659033647),(66,386578382959305066761281567924922548912145),(67,567635518703615654761033194116099912826885),(71,32039855016569794759639046),(73,99135754568064470842941457),(74,12885884953),(75,1787976885251268612),(76,1376377),(79,7121231435306550722696),(80,113945870729691062910599197),(81,15089787958356128948230),(86,62568921720526025079791752),(87,1031423832416747653),(90,959366236701008005),(91,636364051456599911014633447560),(92,125355601207437),(95,1139510222534189209),(103,309517654655852345189890433106),(104,15301804137),(105,563001636642545749),(106,196819494387799),(107,99517144965253),(108,67),(109,896314743211597958),(110,968391028141875336),(112,13577272056596035665965),(113,13208364209916567396390),(114,968373436022988947),(117,841887784256984024908663300105),(118,1711436586065633372),(122,14352026303792258015238),(123,9113547359708362563741),(126,117661972242521),(130,99516339626118),(131,8117526762517597233299),(140,202317321011280),(144,940872212773717115899065598037),(146,1787965337627713540),(147,9335043392732199624852),(149,12617969311018800898073),(150,86869472452703),(151,1783486482448072748),(160,716156463324733575),(163,8523395679379462021252),(165,74357129229057800495366290),(166,1013429776952729720),(169,272379453477272923643918811168),(172,544999333096054813),(174,761195758468890759),(179,54709354136824268836274264),(183,68725987008597),(188,75566165760667020611018909),(189,76473782489599975722557588),(191,9334921798841399500947),(192,9445602263832808669343),(195,3651133345209493884845503057133599),(197,513166580958668138384620938968019535134772),(199,35062649212482430412464148),(201,9076811512392852299911),(204,138550613057660),(205,9335065910730336477337),(206,9076843046387410387110),(209,4612181471567781806128),(210,15033114711),(213,544751954487240799467821211788),(217,138554371514557),(219,9445872497404247769250),(223,999903581552402574),(226,7221384601927126756510564241031172),(230,70126220964851420994281604),(234,6678505071188846551193),(242,32039854985043497655459884),(243,761192459732680839),(244,1693419988130267223),(245,12986944728738331992093),(246,193520556802135),(247,959366236432547864),(248,116560313131125),(249,1108009218089869447),(250,309521583664725558138837106708),(252,2535603289261842429467073706270749),(255,10773132750418941878276),(256,10773348927599370633253),(257,10773348923201055662084),(266,74357203016031898994720918),(268,196819494412329),(270,1612349146718330887),(271,10847144907794660253702),(276,15089819494548301324294),(277,126455515504774),(279,1661894790738673752),(282,1032498818955718821412696948821),(283,86869472370773),(292,1806001728584532012),(294,262462633281657466569179332624),(296,210015110160455),(297,114852565098911132446728221),(298,210014908694575),(299,126034354072506568855429156),(300,1139536062601142440),(301,74357129229057799958372487),(302,102266259734690),(304,123160269267102),(309,7707625170970856638685789620125724),(310,124807187701924),(312,9445872482559229968543),(313,210013231112254),(314,68916630846258663591714948),(315,569519521387300352600518541447),(316,1031423831812808851),(317,918838238302544004),(318,6913007703),(319,108202919607636519708975187),(322,1657381842846081063),(323,210013029539887),(324,63477857623782157838011594027330469919),(325,13208337187766832455727),(327,250093207855174735694440054864),(328,126034354072504369630445588),(329,1376361),(330,126455716831366),(332,16040706225),(334,114852565098911131306205244),(335,563005485067501599),(337,6896306499370610969426579408715782),(342,33618195127842923031292698438509003806875509760066),(347,151404097602764753257073386292973051111652105340325878972364996648),(352,837766848812695697),(358,9445872501804441968849),(365,7896021699202881994838),(369,4464634542774020341777),(376,37783396497501036315656280),(379,1693421087977439320),(381,1035911485299957784),(382,240188780772721990180415242260),(394,4259943288053630560152249782352346076284436532),(395,1013428127954018461),(399,815237854485725320),(400,12101528031499435769924),(401,14094969864054427680815),(402,1031448570488528965),(404,287231408959917638049996210196),(405,1139534415615606868),(407,761192459464155256),(408,14020088509750529499195),(413,8120885333),(416,1711436586065240109),(419,262462633392378466706752110620),(421,869298643609600157),(425,1139514621251829917),(432,851279847053607069),(433,1026926276277772352),(435,36875816589985437895344160),(442,63473111515171870472424841486503723052),(452,115154464458373869058433105),(454,1139534413736353961),(459,7895895594564756512854),(460,6862963503626974257287),(463,8560320698774942154901),(464,887298196832829572),(465,8302003220349753483417),(466,950348591616016516),(467,7895967656007152246870),(475,140750441799847),(476,1031448024021835924),(477,76472970765305638580101268),(479,8707894651364618567821),(480,2109588497384070498497711002755080),(481,116554742833177),(487,309512818362206001125912772628),(489,117661570228367),(490,12027736550504854511622),(492,6198664521646495924264),(493,609136323133350497794323972231),(495,1013430326977274009),(496,126457663250566),(500,122060220711091),(504,15053020595190753755202),(505,1711436585998581820),(506,1157564209300938900),(507,2341928587796144951735143187438467985870817408608224395316),(508,115465033909141841289822287),(509,932334193106534532),(511,968361341327933576),(512,932341889620869256),(513,2251609936497299083896645445173292),(514,10810269462086988431426),(516,12986944725439259861017),(517,12080840825),(518,7708187196958725059795520710180941),(520,484581366410975945541715262899996965847076),(521,285877396803087832017007656791694321382959286560276484),(522,1153060607123661005),(523,8117436686676624883865),(524,12101609103439419719688),(526,117112082899092),(528,1032479775975983161420685156372),(529,130307430523052),(530,522478036491845691),(531,990909030104015001),(532,15385039471619571621970),(534,1612345848116297775),(535,37782953658532082238308398),(536,70126147015728496335175842),(537,945885326432712911293854113860),(538,227055057428559),(540,810740851927998516),(541,129661352860747545828704270),(544,9335016377178527694912),(546,1108003719927685270),(547,12618099920905955893270),(552,138546787311701),(554,12986944728738332008480),(556,15053020599039849799746),(557,12986944725439058542621),(559,860284847150874779),(568,15034097808),(569,1071984270166769830),(574,12617996334815991488534),(579,1711436585126027349),(580,4095668132254281383994),(583,3579064714900919287830),(584,462803294968578417748730097355751757594630),(585,12544200349672429617172),(588,2352999702199755993894608833871892),(591,262460819671553603842240454660),(593,1013427025019642009),(595,981897982155833478),(598,9335092958717990576297),(601,13134568226422474448981),(602,1040455223410835663),(603,122060220711062),(604,8523395679379461947524),(606,10201530433),(610,114860497212373625094185037),(619,35062427860559644097486873),(626,102762974739760578751537172),(627,4612231011163414175761),(629,999917328669024391),(630,1720443783642538031),(633,37480722248663321169739820),(635,206716307046485),(636,54710461067571678857928765),(637,2069018730951779147328130038013958),(654,120960574726291),(655,8560320691076750287017),(656,2515281262251981731506388558430236),(659,56826646987982467607380406654069817348),(662,9335047910074916995096),(671,56826191981916165036359704),(672,633895426261216004235481915554),(673,1657393389127606289),(674,299616552193190518949981863958),(675,126035128867289459990233148),(676,299616552193190517850537328672),(680,1067465274826399925),(695,16040706239),(698,4543789646985258791548028705710216),(699,257520848090868993046163365896),(700,1139537711398125655),(707,9335065917328211591327),(708,12101532535097787555848),(709,1572905),(710,1076484020765327567),(712,9445602264932655841437),(716,6494042136800291659911),(722,107598714970261185723138084),(723,107598678058758090038738980),(725,124806717800596),(726,76472970796831935483322521),(727,8264902537481343279200),(728,446489682332232988653782521890016988889140),(734,84122706968597),(736,29961965646353279914393993900064471592527015772164),(737,9335016377178527531072),(741,125358621237395),(743,1139533859148005463),(747,210015110357054),(751,564555063155080777466458046470),(753,135802303979684),(754,272378244293185377884856254496),(757,35062907538965853551067172),(762,139102583947384),(766,1062975419295531172),(768,126457663250599),(769,309521583738481003734967156742),(770,869294245831614633),(771,702645112807268373),(772,105563317805080),(773,123705327009927),(774,8560325171035266678918),(775,117108525703304),(776,13577290084189959856173),(782,92919404109959),(784,569510755420553886601632301192),(785,1139528365549494324),(789,309520072249196622820569219104),(790,138554371571884),(794,10201530421),(797,1720442134777831503),(800,16040706222),(801,105015844151461),(802,196819494412358),(804,14094181770404461125681),(807,1573027),(812,2150173131189928875084353894891550),(814,2535563671855448907461402672087084),(817,64383048216109430539526196),(821,12080971828),(823,106114683756605),(827,1004371443159105567),(832,1139537714687090857),(836,117110136397977),(848,196271215009854),(851,13134550210374361849892),(857,5973385241),(858,981897982156111924),(859,2535576055185145854442073225543724),(860,206716307021912),(862,4058720593763836887071),(863,2150170653798176453410861072367660),(867,86869472370711),(873,1657385143260479567),(878,37783027531083367871692858),(879,106115623264305),(880,1787965337157812228),(881,7932910683750807928884),(882,126033542186047456325828627),(883,118208171548808),(884,13578406986244940406829),(885,129660319644891343849947155),(886,126035128817741066922393660),(887,117658348167263),(888,37783211944479810531270676),(889,1026919676791791668),(890,3547445),(891,116558433820756),(893,3350797),(894,860283745827127432),(895,3547409),(896,1751958533056086060),(898,126035017979635242799349786),(899,99516071157893),(900,2535603292888472296343975930495036),(901,25636487227),(902,3547417),(904,4464634540025174442006),(905,3350811),(906,3547421),(908,3547423),(909,3350817),(911,309521885637935051963451965500),(913,65894242622850078675615876),(914,3252519),(915,115154464449364470646071364),(916,11806208974137388687377),(917,14499618272979467206722),(918,8117414155484079988869),(919,12987070831177165414425),(920,14942340130748496445506),(921,1819512527466643500),(922,1842030525603495980),(923,37782953658532082238349370),(926,114852565098911131373248581),(927,12544457057050414456900),(928,4612235513112969052196),(929,12986944727638819938321),(931,1787965337627672585),(932,3547447),(933,3252537),(934,2352999702804366491168061698736148),(935,126035018123768025208995866),(936,68916889244808477129744541),(937,68916889154720540321357977),(940,1711436584387518493),(941,6641544022998763208756),(942,11990861078954968186946),(943,815235655193903188),(945,3252551),(949,12885884981),(950,3481929),(951,4612122918174146691103),(952,12986944728738600034321),(953,107598678058756990325858372),(954,14610298737421724516418),(955,5756068766866458976280),(956,195719848419405),(957,1130524467044843668),(958,1004404982089474194),(959,15532708012996233412658),(961,945892580098333581509699272792),(962,274854728576339464525260996652),(964,56498842830063912923232434552402780228),(966,35062427820024499074736153),(968,3449175),(970,188574432346206),(972,6653437518339196809129379519643716),(973,1585320401323098191),(974,1040457422433755271),(975,9335083946570597949613),(977,12080455732),(982,3514721),(983,864771401797632064),(986,963850593599782998),(987,563005484933242911),(988,684627416702812184),(990,1032474637598514425730978979908),(991,3449189),(992,3481957),(994,2924853),(995,309517050155985987236996186153),(996,3449191),(997,54407491616802085934915636),(999,61147003097275227364555517762478899266),(1000,1040449725516660871),(1001,309521886338924840862033125405),(1004,1062977070778040357),(1005,3800425643785635282966),(1006,10268885125),(1009,1711436585998581852),(1010,810728206269186100),(1011,558512880086581315),(1012,9335178527112722751676),(1013,8412530547011919970441),(1016,10201530409),(1017,119860593524856),(1021,32039670540121858879045636),(1022,4612140929820655869981),(1024,968391031027835033),(1025,117110136447123),(1030,9445602257235940229279),(1031,125358553636981),(1038,711654512695975969),(1039,1139534413736353968),(1040,7674633757517367353480),(1041,1139536064278200407),(1042,574473397570477072627467960454),(1044,9335160511064878801074),(1045,1040457421158686884),(1046,126455917699124),(1050,206716575621208),(1051,262471398990104467994314973190),(1053,58337349278957948676317332),(1056,140752589652175),(1057,14362026009),(1058,1376296),(1061,108312164221061),(1062,4442283510990026319052137879928964),(1069,13134644787616005259300),(1073,1139528367697231896),(1074,708130115659372115451963482134),(1075,9335178527112722612397),(1078,990910129817165977),(1079,1585320401054195729),(1085,1657384043480211527),(1088,197370525311070),(1089,71335183677961896652873934),(1090,7859245309593845407878),(1093,1540282755513507859),(1094,968358042658701342),(1099,8523409190178344132761),(1102,37783433336941040001228877),(1103,8191286701271551254663),(1104,959350843269759096),(1106,1031427680908771462),(1108,563016479713959967),(1109,1013431426489106552),(1110,8191210155471250104462),(1111,463918596079534102),(1113,32946955232168386186657838),(1115,139100368904339),(1116,117661972824128),(1119,544999333096570912),(1121,4612154449418181394470),(1122,139102516584605),(1123,563006585048645692),(1124,6678284371163511226453),(1126,118209647943827),(1130,12544240882069076066324),(1135,9076843046387410083975),(1136,10268868743),(1137,9335083949870810767524),(1138,1657381842846064677),(1150,846763051944411229),(1154,210013029818447),(1166,304565289076457720656460890156),(1167,1585320401322639385),(1168,869296994543542434),(1169,13208422760010325221414),(1170,707149264137011320),(1171,25636356155),(1172,59847953106111429574983815),(1173,126035128867289459990429732),(1174,74357461301979076927676551),(1175,1842030526073356337),(1176,12544240884268098887705),(1180,12101532540046932475912),(1193,119688268305299409180672066),(1199,14094924818162213699622),(1202,210015110357031),(1205,14905446626656480772125),(1206,2353026940507877405001654595010628),(1212,13208337187768711503919),(1214,1474712),(1215,1008923978503233625),(1216,10200981528),(1217,1657391190708682832),(1218,210015110283326),(1219,210015110283295),(1220,8228211744306867323038),(1222,210013029818430),(1223,3416421),(1224,287235338559212775893325447236),(1225,108313439240333),(1226,869294245831483545),(1227,3383639),(1228,210015110307871),(1229,3416445),(1230,3121505),(1231,309521885785522518650746675232),(1232,131401304367238),(1233,1071984270166614182),(1234,210014909030462),(1235,12617996333166656643094),(1236,83572548050968),(1237,1031444175731146949),(1238,3383679),(1239,3137917),(1240,1139534415078768788),(1241,1139516821281816738),(1243,9335065932172424085666),(1244,37783211994028203599167568),(1247,869299742987010207),(1248,13208364209916567396422),(1250,990909030104211609),(1251,4612231011163213332542),(1252,79172890468361),(1254,240188780772721991280060792854),(1255,3137889),(1256,36876037964426220803850272),(1257,1657385142991724561),(1259,13577348634285194215472),(1260,1540281106246066198),(1261,107598678058756989319151652),(1262,3416405),(1264,12819210398),(1265,210015110414430),(1267,648584323548848157),(1268,115465033841591145481297942),(1271,3514709),(1272,846776246755074181),(1273,210015110414398),(1274,5756068777312087449624),(1275,210014908956737),(1276,37783433363963737478234150),(1277,689132662241525788),(1278,196819494387791),(1279,716156463525953656),(1280,1139548159443697773),(1281,20771540433842114880613154476613959702),(1282,1724939137671037008),(1283,138554371571901),(1284,689132664657707060),(1286,84122706026505),(1287,37783211899442163177742365),(1288,262470492037476332793191841836),(1289,103366240968851),(1290,117110606307475),(1292,7748722335223546645038959518269460),(1293,120960709206164),(1295,64381941411478205394632756),(1298,80273342496888),(1299,10268868631),(1300,1026904286045216792),(1301,1139546507558756505),(1302,9297843613625530097688),(1304,3449209),(1305,14056855885013754445856),(1307,1108007568822427783),(1309,3383655),(1314,8560158544446727987336),(1315,115465033769530252841173014),(1316,15237433991633413062678),(1318,99516339658888),(1319,689133764974657566),(1320,7822108621017824526366),(1322,1720563080050171935),(1324,959382179619700869),(1325,1711436585662906428),(1328,37783433390988083551780924),(1329,562998337772101663),(1330,86321931550853),(1331,67707742001203571594543246),(1334,36876037950912123319763014),(1335,3449161),(1336,257520848090868998546137546760),(1337,257520848017082022251433558024),(1339,227055057428511),(1340,257520848017082022251299340296),(1342,1031430430090764457),(1343,1139514621721690274),(1344,4612208487667383910460),(1346,2535603292888472287334577115463712),(1347,9445872482560035274900),(1348,2793801),(1349,1139531116677685405),(1350,4612231011162810671135),(1353,50781046352487109069176966),(1355,4612122918174683955231),(1356,3514711),(1357,103366241001619),(1360,102762273731957281459183645),(1362,1026926273861558336),(1364,107600485893721058859302980),(1366,12654903335411828588576),(1367,3514697),(1368,9445602257235269116061),(1369,869298644079460514),(1371,3121493),(1373,106115624304689),(1374,14094181770408085110894),(1375,12101532540046932492356),(1376,309521886043754414385807376404),(1377,107598936367221066481573956),(1378,9445602264933125603473),(1380,59157542297214160414181783057531052100),(1381,3481969),(1383,12101519024300046811206),(1387,9335097462319832473764),(1389,33249039131139350811099168),(1390,7121298999746523095205),(1391,954849988931477588),(1392,117112081981461),(1394,8560320698775009263749),(1395,4612208486567536721951),(1398,240188780625143531241661005846),(1399,1031445275242299525),(1402,8265069183311872639112),(1404,107603142224867673034735684),(1408,118211795779732),(1409,6896467445782699544811040324362322),(1413,68725315903519),(1416,869296994543485073),(1417,102763306875727298473205780),(1418,12544348967910376710169),(1419,1153060604975915181),(1420,12101532535097921773576),(1422,37782178872765186920652820),(1423,122060220457095),(1424,210014909030494),(1425,102763306749625409193877524),(1428,4058752122259763609648),(1429,7896021713497137275014),(1430,1153045214095081631),(1435,8458230324885248585012813404741700),(1436,135802303979668),(1440,841868142569722708600786780180),(1442,563006585048530982),(1443,563006585048629286),(1444,33551491928950896100589612),(1445,8412697199442405212308),(1446,84122707042439),(1448,210013231210558),(1450,1139540462862303411),(1453,210015110225951),(1455,13208364209916567281702),(1457,76473265944715673285705885),(1460,1026937825042530436),(1465,9445602259984048185489),(1466,257520848090868991946651738120),(1467,981897982155882520),(1468,4612231011163079114812),(1470,12986944727638819995665),(1471,37783396443445744883957789),(1473,122060220211335),(1475,75564874335441879278280861),(1477,3023129),(1478,103366240837765),(1479,103366240018453),(1480,968373436358566035),(1481,126458065182804),(1482,7121298999747663904913),(1483,37782510954696409776373792),(1484,3579078226249960112160),(1485,262472003526792244406432153644),(1486,102762974748767778006278212),(1487,12986944727089064181789),(1488,959382182505652377),(1492,309521886338974385955760898096),(1494,2352999702804366491168060356165652),(1495,210014103674911),(1496,990909030104211613),(1498,990909030104211589),(1499,1004420928095117432),(1500,981897982156210240),(1502,126457663250575),(1503,115758115495227372037423126),(1504,13134644787616139747396),(1507,208915598712892),(1510,14020088509750529450013),(1511,208915598712924),(1512,12986944728738331598865),(1513,968361341193584760),(1514,210014908588079),(1518,107598678058756989990314020),(1519,463926293265104934),(1520,9445602263833613918356),(1521,7121289985950399873183),(1522,990910129817288852),(1523,990910129817165981),(1525,108312969494662),(1526,12986944727638819995679),(1527,1720435536634175550),(1528,1445722556434227231),(1529,210014103388219),(1530,4058752123909970575408),(1531,1657385142991986736),(1533,981902380337037398),(1534,102763306875729497698246724),(1535,1139532215585316984),(1537,74357719596934553157623974),(1538,262470492037476332790507159556),(1540,206716307144792),(1541,1026937827122905220),(1545,14942340134597927993410),(1546,14610298741271156064322),(1547,14227808281),(1551,138000857333908),(1553,869294244891959444),(1554,77379074744117759553290256),(1558,36876296218843253006073888),(1559,6493970066010503446663),(1560,194072191680574),(1561,963857187447447575),(1562,16040730798),(1564,13134644787616005505101),(1565,130307430326404),(1568,59156568563266547544185103954687098884),(1570,981886983952621719),(1571,1697924136976580687),(1572,959370086871089305),(1574,74357498236005668642668679),(1580,13577290084191100600337),(1582,1589900967972503632),(1583,968358042457407623),(1586,707149264204210309),(1587,8560329705974398263431),(1588,12101532535097787621393),(1591,6678284371163511267413),(1596,87421443252359),(1597,9335065929424987136153),(1598,210013633888318),(1599,118208171548820),(1600,272378244293176370685601513504),(1601,118207768756359),(1602,118207768830087),(1604,120960709206212),(1605,1585320401457348696),(1610,1657381843852976176),(1611,12544240887017348177940),(1613,240188780772735502629034262550),(1614,120960574963845),(1618,887312492832915590),(1621,210015110283329),(1622,12986944728738331615249),(1624,116010624778388),(1625,1031427680908943508),(1626,210015110357086),(1629,1108007568553951367),(1630,505136361888344150899965427844),(1631,999917328669073543),(1633,309517956961044677848063270956),(1634,92919001432199),(1636,8560081976655523029127),(1640,74357129229057803783684231),(1641,1139528917520195737),(1642,12987070831177568550997),(1645,210013633912863),(1646,92919001415825),(1647,92919001415813),(1648,228706539602005),(1649,117110606307481),(1650,9076870068535266394247),(1651,1657385142991847469),(1652,262474118076930293647676858374),(1653,117108257128581),(1654,87421443276947),(1655,1843368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693879 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f43f1854f085d 0x2b2c3cd8461056e 0x1fd44cd8aaf0f5a 0x1e8c34c87ef0fee) (w 0x23b447d837306ee 0x23d4335822d09ba 0xc3401681f111e2 0xcb40c042b791fe)) (q (w 0x1c0e3558b790dae 0x20ac4df8add0b91 0x9c4340862f0d76 0x1c0c48087cf07ee) (w 0xc5434b859b0bf2 0xea41d583af0de6 0x156444381430f12 0x23b445184610afa))) (q (q (w 0x263c4ee88f10cd6 0x2b2c5578a3b0fde 0x1fb44d68b510fea 0x1fdc3d6879b056e) (w 0xb40f884dd0d32 0x23fc18688eb0816 0x9c647f85f111ea 0x104c32f843309f5)) (q (w 0x8b407580691882 0x26b43f7898f13ba 0x1fd456582ad0fda 0x10447d88ed094a) (w 0x2abc2308acf1272 0x9c43d186990fee 0x7c447a84dd0cd6 0x3ae01688f111fe)))) (q (q (q (w 0x61e47f84dd030d 0x23d426e85bd0bbd 0x221c116c14311fe 0x1040758847030e) (w 0x2b3c2dd893900c2 0x2abc47b85fb0de6 0x23c43d186990fee 0x23fc01681f109ba)) (q (w 0x13ca075c8f508c2 0x1c2c4c1837704ca 0xab6416831513ae 0x3ac2ce85f911f2) (w 0x28ec3f7898f0a16 0x1fd456587ed135a 0x23c428687a30d32 0x7c426e866b04e2))) (q (q (w 0x23d423088ff005a 0x23fc2dd82ac81d7 0x9945fb42ad88c2 0x2abc30984f30b62) (w 0x1a643fa8acb0fee 0x23fc01681f109ba 0xddc1b9859d08c2 0x18941eb86b4856f)) (q (w 0x260c31785b10b8e 0xde44438a8b056e 0x240423087f7155e 0xab447c859b0d2e) (w 0x26b43fa8acb0b3a 0x1fbc4c787ed1476 0xb40f884dd0d32 0x36c0d442b791fe))))) (q (q (q (q (w 0xea4414817d1056 0xa41f386b506a6 0x17241e283d70446 0x1f3c312862f0b8e) (w 0x1a0415b827307ee 0x23e434b879d0b36 0x23b4451859d055a 0x277448084ff0a16)) (q (w 0x26b451d87ef131e 0x2b2c3fb8aaf0fda 0x21a43d186990fea 0x13f4478850d0a1e) (w 0x7c426e866b04e2 0x23d423088ff005a 0x8b420540db81d6 0x24e444380610082))) (q (q (w 0x23dc3798acf030e 0x1fdc557846101b6 0x23c40f887a30d32 0x23d447f84dd005a) (w 0x79430883f281b7 0x1eb4565840d085e 0xdcc1bb899b086a 0x1fb43fb87f50316)) (q (w 0x118441a89c70fde 0x137447688fb0be2 0xc3434e86830aa6 0x23cc311890111fe) (w 0x36e47f88f501b6 0x1522075c103143d 0x1a41f7417d88c2 0x33bc21c80ea830f)))) (q (q (q (w 0x3ae47f840b01b6 0x102c6778cdf0eb5 0x3ac3e580db11fe 0xcec48088f10be2) (w 0x3ae47f88f30c46 0x33bc0af8cdf0dc5 0x62e47f840b01b6 0x8b650881e504a9)) (q (w 0x13141f6847904a2 0x266c4d68aaf1646 0x119419a834513ba 0x7d43f787ed0fee) (w 0x136434c88270a36 0x17c4030807d10d2 0x1b8c3f2816301fe 0x33bc21c88ed11f6))) (q (q (w 0x1a7401681f111e2 0x36c20580311202 0x39c47f830d11d6 0xdd20fac0eb0316) (w 0x27744cd89ad098a 0xcd41a285630aba 0x2de44e387ef0fda 0x23b447d85f1106a)) (q (w 0xde428d869d11fe 0x62c085886903e2 0xc4480802d11e2 0x7d403d86e7110e) (w 0x3ac20580db19de 0x136447f830d11d6 0x23fc075802d11e2 0x1abc131864c805b)))))) (q (q (q (q (q (w 0x194c132824c81b7 0x11245de40eb8c96 0x57c08087b48317 0x94618888da83eb) (w 0x7d205bc0b71565 0x22443838c79149e 0x724428883103eb 0x1eb42bf81d703b6)) (q (w 0x252c439850f09aa 0x7d60d781f484e3 0x106c236843f113d 0x29403880cb018a) (w 0x32c20d809a855b 0xade12582bd0dfa 0x1a1c18ac0fd0d31 0xf5e08a83539276))) (q (q (w 0x24ec4a886370c05 0x325430143ef807a 0x39c4a883ef0d96 0x40408887b5007a) (w 0x1fb44d682a90d3a 0x24ec1eb87f51596 0xf5e0868873022a 0x1ac41f7832d1579)) (q (w 0x146c34387ef1336 0xf5c1a9869d1276 0x40408887b501ce 0xd4e0868873022a) (w 0x253c4a682250861 0x17cc2ed85e711b6 0xc521ebc8b50ba6 0x1a1c1a988131462)))) (q (q (q (w 0x1ed41eb81151276 0x31a18ac1010222 0xb1c23480a9072e 0x149414b8bfb0136) (w 0xe341c78b170a6a 0xd6436a881f036e 0x43445a83150332 0x26e08081110f6a)) (q (w 0x31e0e4837906cd 0xb2163cab30059 0xd64016431594fa 0xf5e207873c86a7) (w 0x6641f7c31310bd 0x84417743f780be 0x102e1be89bf1566 0x64e0f981930021))) (q (q (w 0x1a9416783730e09 0x1036287894883e7 0xdd2207c05f1045 0xdd64c286cd086e) (w 0xa8a209c2ab1421 0xdf41a5441b8f36 0x263448281e48697 0xb0c4df88ac886f)) (q (w 0x17ec30644399622 0xfec5f5807b077a 0x2ee42b584b509d6 0xf7c5d088030a5e) (w 0x229c183802d10da 0x5a1efccef0902 0x5143e8443f8206 0x241c1ef890888db))))) (q (q (q (q (w 0x136426788491216 0x2a121efc4e309ba 0x1a341a18aa10cc2 0x14342c287a713ba) (w 0x149609e801689d7 0x14d64ab84511291 0x8aa2d8c69d14c1 0x15a40bc422b8536)) (q (w 0x15a6470801682f3 0x8240af815d0a49 0x3294580415d85de 0x6f422681b88a4b) (w 0x21cc19d8870889b 0x26b42ac87828b7b 0x1f8c3fb87ad0fda 0x1a1c34c87ef1336))) (q (q (w 0x14d22e3c50d09aa 0x217a1fbc95707ee 0x1e0c3f145df8332 0x1fdc4cd89ad0f5a) (w 0x132c34c87ef0fda 0x27c2301c5150d06 0x19bc5bc420f841e 0x1454438460d938e)) (q (w 0x135442746118a1a 0x173c4a544e189c2 0x103e207894c8b9f 0x12ba311ca890925) (w 0x2adc090466b955a 0x18542f480ce8243 0x3641b88288819f 0x1d5c4c78755135a)))) (q (q (q (w 0x24c426d812086e3 0x21ca090c6150a36 0xa3a26dc8710002 0x1a34378428f89a6) (w 0xb5408482ec8cdf 0x11f62a6847c8d03 0x1a2c4c7899b008d 0x46c61140478c2a)) (q (w 0xf3425746a5805a 0x1a7c38446b58276 0xaa432846e38a02 0x195c2d146518716) (w 0xba378c1f71166 0x17a411a402f8d1a 0xec13c83a6846b 0x1bce0a280168077))) (q (q (w 0x1c0e30a83af0a8d 0xb3629882cd0b25 0x12e2382cc85002d 0x149401646f38de6) (w 0x1bcc09f84b88a4b 0x24c12b87688973 0x1c26564802c8de7 0xd5c4668b8d0ad1)) (q (w 0x31a39cca4d021a 0xba401640c78ab2 0x2cdc19686ec85d3 0x3cc560473d8a1a) (w 0x4c461940f38a36 0x2e00587228eaf 0x2ed408e80391961 0x5400884a68073))))))) (q (q (q (q (q (q (w 0x2f3c39380ce802b 0xf9a067c6150d22 0x1f5c3b4845710f6 0x1c8e31b8ada894f) (w 0x1c9e48380011211 0x319c12085951551 0xcb45c7475b844a 0x263c381842110b6)) (q (w 0x10862f483af0d22 0x16e2e6805b0b91 0x482381c5091421 0x17a406741218bd2) (w 0x4400540cf875e 0x15342818c9a8017 0x1ab439b86cc8023 0x1a7406c8809102e))) (q (q (w 0x1e044d689ef0e16 0x14a429c80148a9b 0x14e631b81e48a53 0x1cde65a89af178d) (w 0x11423c1c12305fd 0xb23c4c0011626 0x26ac24d479d86ae 0x185430d801c8937)) (q (w 0xb4c1bd8b86803b 0x338c016435786ae 0x1e8e2ea8bc086f7 0x194a3d9c6310d79) (w 0xf623dac639050e 0xc5c01643d98042 0x46e08d802c862f 0xb2086c10d0059)))) (q (q (q (w 0x2f5432942d585aa 0x17c4a147cb8c72 0xc441ec47df92ee 0x7a40f8880f095a) (w 0x223a0f8c05f0d56 0x22c452a85790b0e 0x15e602f84a50b9e 0x1d7a2c3c3070059)) (q (w 0x35c0ae8a51198a 0x1de429040d7911e 0x4c40eb854508fa 0x7b445f80d710c6) (w 0x12b449f880f086a 0x29542a9858706b2 0x129418883d90af2 0x1aac3f387df099e))) (q (q (w 0x1fbc4c7802100be 0x1eb43f689ad132e 0x147a06bc1f10fee 0xd0c1bd415d8bf2) (w 0x816102802c83e3 0xb2173c2e70059 0xd2401642eb85d6 0xd561aa802c8693)) (q (w 0xb208ac1150059 0xbbc01642ed85da 0x45e08b802c85df 0xb2080c1010059) (w 0x44401641098212 0x47608e802c8223 0xb2104c2090059 0xd3c01642d385a6))))) (q (q (q (q (w 0xd461a8802c869f 0xb2105c20b0059 0x84c01642118422 0xb96172802c8427) (w 0xb21acc3650059 0x29140164365938a 0xd861b0802c86f7 0xb21eccb8d0059)) (q (w 0x2004016451f9742 0x151658b802c8a43 0xb22bcca7f0059 0x2bc01645879606) (w 0x1de6562802c815f 0xb2136c26d0059 0x2e4401645ab8b56 0x1f96543802c8fbf))) (q (q (w 0xb23f3cb370059 0x1fac01648019656 0x1d463a8802c8fd7 0xb22e5c5cb0059) (w 0x2dcc016481f984a 0x209e5f3802c9047 0xb2414ccb30059 0x2f84016482b994a)) (q (w 0x396072802c905b 0xb2423cc7b0059 0x105c016475f8ebe 0x216e436802c882f) (w 0xb213cc2790059 0xac01648639672 0x21a6466802c8057 0xb2383c7070059)))) (q (q (q (w 0x200c016486d9192 0x9d613a802c9007 0xb229fc53f0059 0x31bc01645e38bc6) (w 0x1d4e3a9802c90f7 0xb20b3c1670059 0x2a6c0164887932a 0xe361c6802c9147)) (q (w 0xb20cdc19b0059 0x20ec0164127824e 0x7560ea802c9077 0xb205fc0bf0059) (w 0x12b401648a7918a 0x22b6515802c895b 0xb245bc8b70059 0x3124016425984b2))) (q (q (w 0xb6616c897c9177 0xb2302c6050059 0x188401644f989f2 0x1a26344802c8c43) (w 0xb218fc31f0059 0x1504016451d8a3a 0x15462a8802c8a83 0xb21fac3f50059)) (q (w 0x209401648bd942a 0x7360e6802c904b 0xb20f7c1ef0059 0x22940164105820a) (w 0x10c6218802c914b 0xb20ccc1990059 0x32c401648bf983e 0x23164f8802c9183)))))) (q (q (q (q (q (w 0xb205ac0b50059 0x9c4016409b8136 0x177e2ef802c84e3 0xb216dc2db0059) (w 0xfdc01641f583ea 0x2de05b802c87ef 0xb2205c40b0059 0x83c01646818d02)) (q (w 0x2326509802c841f 0xb211ac2350059 0x1ce4016403b8076 0x1cf639e802c8e73) (w 0xb201cc0390059 0x2ec401644218842 0xd5e1ab802c919b 0x2552016c15d0059))) (q (q (w 0xc1c1c6415d846e 0xc4c428423799de 0x2de428d85bc919f 0x2534414832d0f3a) (w 0x17c441a87ef0842 0xc4c18388510136 0x14d407e893b19de 0x139432c48d1846e)) (q (w 0x14ac29d801489cb 0x17c000888e8a57 0x60e27881828a77 0x1d6224dc4810935) (w 0x1ac2278c5151466 0x2bba32cc33d0d1a 0x1a843d148d38226 0x235e186890c8d43)))) (q (q (q (w 0x213a46cc3130c11 0x8dc4a348dd8626 0x2f34011849e846f 0x18544cd892b008e) (w 0x11460008450893f 0xbaa473c3131229 0x130c02146738ce6 0x15641bc8bde91d3)) (q (w 0x16f62de887c91d7 0x2fb2476c75310f9 0x10f459648ef8392 0x23c6468897e887b) (w 0x122c28688d11295 0x9e41d3816491e7 0xaf41c543a7822a 0x236c1888954857b))) (q (q (w 0x45447043a7874e 0x23de088816491eb 0x26b44d28bf31239 0xaac157845708ba) (w 0x12cc03b89910f76 0x17642cb83af0d22 0x43409342ab8c62 0x1fac16a8396824f)) (q (w 0xd6408682e8855f 0x11760868164872f 0xb6a3f5c30d12a9 0x293a16dc15f169a) (w 0x24ec13885590e0e 0x23e64aa88d11296 0x236c01d86d70a81 0xee34c83110ba6))))) (q (q (q (q (w 0x234449d8687116a 0x24244aa83a711e2 0x20a412845418fd6 0x23e4414c10d0f3a) (w 0x242416d85410fee 0xb6e4aa83a70fd6 0x143c2a0c1db16f9 0x1fdc3d6894b10e6)) (q (w 0x23c4468893b1052 0xb6c4188955074e 0x22d401d87eb1212 0x23c4468893b0d0e) (w 0x25541d387eb1212 0xb6e18989548077 0x20e44bd82b30f8d 0xe9e4b9895512de))) (q (q (w 0x2e24284830015 0x27a2241c10905d5 0xbba3e3c997135a 0x154c4f44829940e) (w 0x180a46dc9ad132e 0xcb40f846038aa6 0xc493873283e3 0x23ee2308ada91f3)) (q (w 0x6b232cc51b0cb1 0x317a08bc089022e 0xa1449148ff80e2 0x26b451d86310f96) (w 0xa163fa8acb0fda 0xd5a176c73f05d9 0x7dc2d346a98d52 0x197c57c86c48b4f)))) (q (q (q (w 0x1184194473f8d36 0x2342194c50f03ba 0x44aa848b0002 0x1b5429888409203) (w 0x260401885f4920b 0x24161828905060e 0x26da37bc4d90ded 0xc4480832b0012)) (q (w 0x8da489c90505b2 0x8de16c80311202 0x2c444d881031099 0x11bc13d80150016) (w 0xb342c988d3082a 0xd341af89b3046e 0xc4480832b1226 0x1b54482800905b2))) (q (q (w 0x2c1c68cee8017 0x8de18989468017 0xb3626c86b310b9 0xb6616a835305d1) (w 0x17d2195c20905dd 0xd360058727061a 0xd921c6c7eb1211 0xe3220ac8bb0cfe)) (q (w 0x25442e446f8016 0x14c420a846f00be 0x23621a6c00b069a 0x245425e85938016) (w 0x9ea25ec00b0b26 0x314410846b0e0e 0x20bc03e82c10156 0xd641a8805f0a76)))))))) (q (q (q (q (q (q (q (w 0x3372062c0010af2 0x31413dc8391412 0x31600081c703b2 0x226428e861d0749) (w 0xb0629883650072 0x29dc3aa43518bea 0x17d21b6c36d0706 0xdb228ec8c11362)) (q (w 0xc341a8827b056a 0x11bc000832d018a 0xd3425e800b0c9e 0x136c02f887c818b) (w 0x3142e1891486a3 0xd64237800106a2 0x1daa062c00b069a 0x10621a6c0c50016))) (q (q (w 0x127201fc03f0092 0x14dc2d643518776 0x314183834c86db 0x31407e85f4818b) (w 0xcdc1b6887c869b 0xeee196891510ba 0x214419b836d10e5 0x210c1dd84cf0b86)) (q (w 0x133c4284337865a 0x210c19b841510ba 0x314005834d0a62 0x13644aa4337865a) (w 0xdc4394434d8002 0x71c13d81f70ac2 0x454160887d0a3a 0xc04160436d8336)))) (q (q (q (w 0x195c5f887288583 0x21f42f481d906da 0xb04180819b04f6 0x2c327834d066e) (w 0x31423784cf12ce 0x11bc267800b122a 0x133c1a68947018a 0x134442e80c508de)) (q (w 0x33bc062846f099e 0x2c18685c2818b 0x23841d2419b8002 0x134442e88d31196) (w 0x26c406284850a62 0x76625285f5034a 0x24540ec83011411 0x13440d2885d0016))) (q (q (w 0x220432240018002 0x1b0421186c283b3 0xb060b7845084f7 0x211403c80731449) (w 0x26b449189a4866f 0xa721a6c6311476 0x1764259429d8d3e 0xc54014843086db)) (q (w 0x17e41bd80298bf2 0x1844206887e86e3 0xeee0ed84ea874b 0x57c081832f19dd) (w 0x1994258812302c6 0x204c3c887c901aa 0x44a3897b196a 0x25bc02183cb11d2))))) (q (q (q (q (w 0x6e2000c95510ba 0x1b3202ac44d00aa 0x1241f540d5940a 0x10365df86ce8093) (w 0x23c420ac02b04a1 0x10664aa89090af6 0x57c0b280b5149d 0x179c4aa4423822a)) (q (w 0x2f3a218c03b129a 0x1a643f788f31336 0xe0420c86850862 0x113601d894d12aa) (w 0x113420ac4151275 0x2242226c57b12aa 0xec4a6868502b2 0xde4144446f92aa))) (q (q (w 0x11bc43980bf03ee 0x1fbc4c780d91122 0x106434c87ed135a 0x253434284310702) (w 0x11344ab89550076 0x119c0fa883088df 0x20ec3a984fd0afa 0x1fdc3d688b5021a)) (q (w 0x10c41c084190d32 0x255401d894d0d0a 0x16c4a7449d88de 0x19f42ff8a930432) (w 0xbbc43188450172 0xac45d8141055e 0x2f4449d8831022a 0x11bc24e887304e2)))) (q (q (q (w 0xd4c3f68a3b0af6 0x1fdc3d6844d12ae 0x253434284310d32 0xe0420c89550076) (w 0x16c0fa86ee80b7 0x1524287841483eb 0x7d4418846703b6 0x253434284310af6)) (q (w 0xe0420c89550076 0x43441d825083eb 0x16c37781f510e6 0x9d202dc955116a) (w 0x6bc400814f1006 0x108c0af88e1016a 0x252c04d88d102ca 0x16e4aa803b00b6))) (q (q (w 0x302a04dc31112c1 0x16c240811514b2 0xd240c180e4829f 0x1a2441583a10f3a) (w 0x45463f852110b6 0x3941de814e81cb 0x53e02d852111ea 0x21120c1c09912c1)) (q (w 0x17dc5bc41f5848a 0x146c4b0821989b2 0xd4c3ce819910ea 0xf64122c845065a) (w 0x24f400388f70b5e 0x337c6774007829e 0x5a003c111000e 0x1e74177425190d2)))))) (q (q (q (q (q (w 0x9d65bf887484e3 0x1e02d800704a1 0x9462b1855d1421 0x2562157c67b07b5) (w 0x17b44ad8845005a 0x2621d0c5e10bee 0xba220ac9590416 0x1d404c44198cfa)) (q (w 0x10c64b0815b0847 0xebc17382390eb5 0xb4490895905a6 0x1fbc4c784230306) (w 0x3c1d0838b0d32 0x24f44b084d90d0e 0x91403a809e889b 0x113416382e5044e))) (q (q (w 0x51449e800f0862 0x1e7413a8198813f 0x89e26c832d06a6 0x186430b85071691) (w 0xb8c43a82350ca6 0x20cc086895908ca 0xb140ad831b062a 0xc4442280751242)) (q (w 0x1a643f787f51596 0x1784113838b0552 0x3c06c809f12b6 0x258426c8687028a) (w 0xebc2d3409f927a 0xc54169895905ce 0x12fc2a5895e844f 0x188433f821700ba)))) (q (q (q (w 0x97410286050bc6 0x263c51d89ad044e 0x1d434c87ef0fda 0x13643438145001e) (w 0x258404c85bb12c2 0x17441ed829880bb 0x89e112826d047a 0x89c0fb829119c1)) (q (w 0xb40ad895901ce 0xf7404d884500ea 0x51402e895b0d2e 0x24f44b083a109b2) (w 0x89e105884480bb 0x56c07382910829 0x91626c81f70846 0x1fbc12285990131))) (q (q (w 0x51402e82970d32 0xe8404f84d90d0e 0x53c003893d12c2 0x3324422405d80b6) (w 0x146c5bc82190ba6 0xe140cc88750536 0xcb41a9879d058e 0x258426c809f00ba)) (q (w 0x3c0a7805b127a 0x1c0a2860b000e 0x434138400780b6 0x40416a82ea801f) (w 0x27e1aa820e80bb 0x29415683870381 0x22540e4817c814b 0x23fc452414f90ee))))) (q (q (q (q (w 0x83e08082d882fb 0x1c14109c2131189 0xada10cc20f06a6 0x1c4156837f014e) (w 0x23d42924071800a 0x28c460440a7822a 0x137423085850f52 0x1e744168416848b)) (q (w 0x15ec36b83a5021a 0x5140f3427189fa 0x83c1a9832b002e 0x203c2568b9283cf) (w 0x11840ac81c90d7a 0x21da13ac871111e 0x263443c88d5005a 0xde44ee89ad18fa))) (q (q (w 0x21843f787ed0ab2 0xd4c13a850f09ee 0x6a016c5f109ba 0xa4446a89390e7e) (w 0x6e4c789dd075e 0x2484173879f17c5 0xa461a983150416 0x21c443b850b0035)) (q (w 0x8942fd401b89fa 0x2f8c102837b047a 0x122214bc0750012 0x24845fb86550636) (w 0x24fc23082970552 0x19c00d850f0a06 0x1fd44d68aaf1596 0x1a643f787ed0fee)))) (q (q (q (w 0xb4148880f0be2 0x39c0888017007a 0x36426e812703ce 0x83c1a984fd0012) (w 0x6e2bd802b04e2 0x1374122868704e9 0x43440e857b0056 0x15f412b8ade805b)) (q (w 0x1fdc3d68461029e 0xb9c34c81f70fde 0xc54169880f0be2 0xb4162838b00e2) (w 0x15ec01584dd06a6 0x83c0888017021a 0x19e16282ac805b 0x189c13683bf0501))) (q (q (w 0x245f18297040a 0x2e4c5fb414f86a6 0x15c239841b048b 0x152c44f81c10c82) (w 0x1eb4565857d0232 0x1fbc3fb87f513ba 0xb9c34c82310472 0xc54169880f0be2)) (q (w 0xaa41c389210572 0xb40c08461029e 0x43400b803d028a 0x13740f380e70222) (w 0x15ec0158353041e 0x2252016c01b0012 0x15e122886d0b8e 0x106411882390339))))))) (q (q (q (q (q (q (w 0x152440e810d001e 0x664341801b0d2e 0xd240c082b9058a 0x15ec01686d71242) (w 0x8bc02b41198012 0x11840c085f10232 0xaa44908349062a 0x1a0c36b801b0012)) (q (w 0xac26e802d0332 0x13745bc40578af6 0x15c1ca832d0be2 0x6642bd86d70036) (w 0x1c02d8099005a 0x259c26980ce8037 0x6c2bd802b128e 0x1d400b402d800e))) (q (q (w 0x6041db82c680af 0xdc431080c71132 0xcbc43e84d30d3a 0x82c00789470dae) (w 0xac355802d04f2 0x1c00d80090af6 0x22640e487b2805b 0x3c00b887d029e)) (q (w 0x82c109896f1242 0xd4c00484ad062a 0xac4a384d3041e 0x279a04cc4610af6) (w 0x43400b887d00ce 0x15640f388990222 0x8d43d385850afa 0x134c230809912ce)))) (q (q (q (w 0x6641a9820f128e 0x6c2bd802b005a 0x21f2016c05b000e 0xac4a3850f024e) (w 0xe92033c4fd0af6 0x16c01680670e72 0x1c2bd802b0036 0x143c26980c6805b)) (q (w 0x2774077849080cf 0x19843d38637175a 0x23bc35e8b990cae 0x25cc28781c900ce) (w 0xde426984610ab2 0x9843be8cbc8133 0x19fc1698051097e 0xe5c0be815b0422))) (q (q (w 0x21f4086800f115a 0x51401e857b0132 0x251c109820f144a 0x13ca04cc899014e) (w 0x179406186390106 0xacc0ed806d18b2 0x86441c408388c2 0x26b456589270106)) (q (w 0x1ec43d287ab0dfe 0x152c5db857d080e 0x21f423086ab12ce 0x29605288228107) (w 0xf5406080a30ec9 0x18dc31886390dfe 0x16146408a730f62 0x20e415981db00da))))) (q (q (q (q (w 0x21f42878083014a 0x51401e88cb0af6 0x16c2698461035e 0x1fa2041c0070036) (w 0x7042b98bb717fe 0xffc3f283f50096 0xa4c041810d0816 0x83c51281450132)) (q (w 0x232c0168845000e 0x29c4a389670426 0x190a041c01b00b6 0x221c1ca838f05a6) (w 0xea42fe4099801e 0x39c10881db0932 0x208c20589bf1072 0x19c5d488990c26))) (q (q (w 0xa4c154846109a6 0x14344658395071e 0x1a7405389470d1a 0x15ec36b809910fa) (w 0x21a451240998332 0x16c04180988147 0x6c4b3802d000e 0x26647a80e48107)) (q (w 0x7040dc85710309 0x26fc051800d0162 0x251c0338899111a 0xb1c1a483550132) (w 0x6643ce887d0d3a 0x20e2006c8cb06a6 0x7243b784630e0e 0x44428a8c7f1132)))) (q (q (q (w 0x1e740cc887d001a 0x1c02d808306a6 0x266444c400d8036 0x1ac43ff89ad18fe) (w 0xcb43ce887d0a2a 0x2662033c69d0222 0x134c1d7873d1022 0xffc44c80838bde)) (q (w 0x19c05383d9128e 0x6c003805b0d16 0x1bf415e40678222 0x73c0368b748147) (w 0x134c1d780a31072 0xffc44c85590bde 0xf6412e89470172 0xd4c12c80a7118a))) (q (q (w 0x44404f80670332 0x232c422800700b6 0x1262033c59d0036 0x1a4426983af08c6) (w 0x21f4073850f03b6 0x251c003800f05de 0x3e00d805b0132 0x1b609f81451449)) (q (w 0x27e27e850f11d9 0x17bc26983af0de5 0x27c422800f03ee 0x16c0338099128e) (w 0x1c016800d0b3a 0x24a007c01b1072 0x29bc2f784d3075e 0x66434e86b1100a)))))) (q (q (q (q (q (w 0x20e4007832d06a6 0x251c04f8691108a 0x167402d80670132 0x1c00d802d001a) (w 0x28442a58926801f 0x10cc0fc8c390382 0x11e43df89bf0156 0x22643b488110cca)) (q (w 0x20c376802f100a 0x21f4141869d0d62 0x1e741aa82c70332 0x25cc06c832d06a6) (w 0x134c2f786911196 0x96436b402f875e 0x20e41189bf172a 0x232c2bd86d71045))) (q (q (w 0x24e00d8007001e 0x2894038810d11fd 0xb0c5ca8093041e 0x232c2bd8083049e) (w 0x167404f800f005e 0x19c04c894700da 0x6c0168845001a 0x322a038c05b000e)) (q (w 0x1e9c03888990ab2 0x134c1d7802f0fce 0x1b404f800f0bde 0x16740338099128e) (w 0x6c003805b001a 0x27f2003c02d108a 0x1b5c3bc400d9476 0x2732007c3531196)))) (q (q (q (w 0x694315865b144e 0x145419685530af6 0x1c504887d03b6 0x6e1a9897b0f3a) (w 0x6c34684c10c55 0x1454196800703b6 0xd4c4bd879d10fa 0x6c00788388037)) (q (w 0x15ec4658355137e 0x132c2a989c6801f 0xb667685688037 0xb601683d902c9) (w 0x223a017c67905d1 0xba202dc93d0aaa 0x1294470815f1002 0x31a016c02d000e))) (q (q (w 0x1a7444c887d0a2a 0x1bbc1d2836680cf 0xac49e40718d3a 0x258404d88a9108a) (w 0x572041c0071126 0x2a32049c4a50676 0x223c04cc4cf0be2 0x2d402b409b928e)) (q (w 0x26a02bc1651006 0x2e4c385409b8126 0x14241f98029085e 0x266c4d68435127e) (w 0x1fbc3f680a116f2 0x250c26788350be2 0x25ba04fc009128e 0x9c06885dd0052))))) (q (q (q (q (w 0x16f404f833b12e6 0x24163828300ae 0xcb400384a501b2 0xd4c0cc83550f3a) (w 0x22c2013ccef005a 0x1a0c4a340298d12 0x1dc43d3899b0d62 0x20bc308869d0aa6)) (q (w 0x17cc2a4405790e2 0x226204fc6830996 0x76c04f800f0ede 0x66428a800708ce) (w 0xc4441c400f86a6 0xc4443e400f801e 0x15c0158845001e 0x6643ce832d000e))) (q (q (w 0xac0c1400f86a6 0x82007c00f127a 0x248442289610be6 0x2b9c44989bf0726) (w 0xcb400388750a36 0x241a483550f3a 0x664013800f0d1a 0x3c0b7802d06a6)) (q (w 0x9c1a98199000e 0x1bbc540400f805a 0x15e34684a50a1a 0x15c43a8a0f1125) (w 0x271c03340578d1a 0xd4c0cc879d0526 0x208c377877906d6 0x27e00384a50012)))) (q (q (q (w 0x21c440f81c900e1 0x20c264809f0056 0x208c3bc836b00ae 0x1294004800f0176) (w 0x6643ce832d000e 0x3e013802d06a6 0xd4c00780270dad 0xbd4388400f805a)) (q (w 0x26b459085d704fe 0x176c34e86831476 0x1fb40f440278c62 0x1a0c2ed8027804e) (w 0xae003800b0332 0x3c5048093000d 0xf2c1d3402d8056 0x36430e8c79108a))) (q (q (w 0x5c01685bb094a 0xac2fa81110202 0x1c252800f022a 0x45413e893c8057) (w 0xb6003802b001e 0x28ec4d6828b06e9 0x1e042ad861b1736 0x17745608345066a)) (q (w 0x2c743c483cb11d2 0x19bc4ae88750a36 0x114434684770d3a 0x43407380d90986) (w 0x1c016802b001e 0xb603a88448057 0x174c06881cd0525 0x4542f8802b12de))))))))) (q (q (q (q (q (q (q (q (w 0x153202bc00f0222 0x2b04069855b0dba 0x146c23b8bcd07f2 0x1e044d689970986) (w 0x1a343c489ef1012 0x364038c4510d3a 0x3c086887d01ce 0x8600380570042)) (q (w 0x15f44178c7900b5 0x24f423084e7074a 0x20d43fb87ad0be2 0xdc202bc4a501fa) (w 0x28449f8cef00ea 0x35c0cc883500ae 0x129406c80fd0be2 0x250c01489fb021a))) (q (q (w 0xac4a08007128e 0x3c08a80210ebe 0x3e2ac84f0800f 0x1a3c3588ae105c1) (w 0xa618380068043 0x26e2015c2411089 0x25ba02bc61b0a22 0x218202dc5dd0be2)) (q (w 0x20ba03ac1dd03a2 0x20e41888390676 0x32fa04fc2d702fd 0x2c5422840a38ae6) (w 0x29e3468bfc814b 0x1142058c68d0539 0x2c2c22840b594c6 0x2ee264848e8173)))) (q (q (q (w 0xbc2060c0090971 0xce427c40c38d06 0x20631e808081a7 0x13ea06bc0091049) (w 0x134c66a40e58736 0x4062c38a0881df 0x1cfa08cc68d0989 0x2cc13b41278cae)) (q (w 0x53e13284128167 0x21120aec39d086d 0x814422416f857e 0x5fe15c884482fb) (w 0x21120c0c2c51089 0x8c442241838bf2 0x73615d8844830b 0x21120f3c2391089))) (q (q (w 0x1ec422407d80fa 0x1e603c884480f7 0x2112039c0731089 0x88442241f98412) (w 0x8261118844840b 0x2112105c2251089 0x8344224207840e 0x83e11d8844841b)) (q (w 0x2112108c2331089 0x8f44224213847e 0x88612188448433 0x16d2111c68b093d) (w 0x14cc3a84225844e 0x272458c422f8f3a 0x119441c42319072 0x8d631986d28467))))) (q (q (q (q (w 0x12e066804b0191 0x25544a380b51131 0x1a92064c313016b 0x33a2117c22f044e) (w 0x5a4146842f04a6 0x21f40e1840d036a 0x11d41e382ff045e 0x12bc4d386b50cb6)) (q (w 0x266c3c889d90256 0xc1402187490e32 0x206440888130fe2 0x1a745ad83790ac2) (w 0x25cc4aa897b1132 0x210c3ab80c90626 0x32606c86d502a2 0x166c0c187d90041))) (q (q (w 0x2f1c35789670c26 0x109a010c68f0d3a 0x840f8887d0a66 0x4ae00386d512f6) (w 0x17345e3818312cd 0x12c443e83c50686 0x19c423a867b0946 0xbfc03f82170256)) (q (w 0x1d2437a899b0f22 0x206440888130002 0x4e41bc85610596 0x2264003809b16b6) (w 0x1b544aa885d12f6 0x20fa04dc0c90012 0xfdc00388510132 0x26c06486d5060e)))) (q (q (q (w 0x26e03d8cea8133 0x32642f805f109d 0x2dda095c02d002d 0x320a0f8c5230a5e) (w 0x1f40b1422f805a 0x166c1068ae48473 0xef4580420d8306 0x8f61c489b88477)) (q (w 0x58a11fc31312c1 0x62c0e04241805a 0x2582121c4b70317 0x242c11f88530052) (w 0x93e1de85208053 0x11b41ee82af0429 0xc3401442158d2e 0x2be08880ae8053))) (q (q (w 0x94e08881f905dd 0x214a014c02912c1 0x89c1754259847e 0x592130c5cb05aa) (w 0xa54015426580f6 0x1774461427183ea 0x5dc1cc801684eb 0x6f60de81c102ea)) (q (w 0xc3418380071215 0x17400b427792c2 0x83e016807b041e 0x1afa13cc073185d) (w 0x1b344e089e312f2 0xa2e34e85971692 0x13c12e817d03e9 0x2c483404f840a)))))) (q (q (q (q (q (w 0x94c46487ae851b 0x13e02782128523 0x84e31382070b65 0xa4e016807b002d) (w 0xfc214ac0730431 0x98c0704297925e 0x88411385fa81c3 0x2a400a42638432)) (q (w 0x12e02580cb011a 0x12c23584690029 0x2a61da87728097 0x16cc1d4867d05d9) (w 0xe2a14dc6130b72 0xcb414d429d8302 0xe4c0bf85908537 0x59409e8292855f))) (q (q (w 0xe7c20f8828827b 0x60c11385b30b6a 0xb4c17342b38b36 0x107c2a882ee856f) (w 0x89c2d985b5073e 0x24a215cc59b0306 0xf7410580730292 0x18e1e680628577)) (q (w 0x27740538325090d 0x9b41cf40a79336 0x1e7408288a4857b 0x24340038854857f) (w 0xb160a48cd08587 0x1ce0398079002d 0xf84300805104c5 0x14c0268af480f3)))) (q (q (q (w 0x98e1058c4c80a7 0x594089c113002d 0x37640e807d01ba 0xb5e24081150839) (w 0x1d443581c91111 0xa06314828080eb 0x241af8be30122 0x6a40ba829285b3)) (q (w 0x2aec32942e387fe 0xbb61af838a85cb 0xb961b586c905c9 0x2b2c3f689ad0f69) (w 0x5dc02a42f18fea 0x6040bf819d04ba 0xd7c1098be3137e 0x1c8a02ac0090b36))) (q (q (w 0x2b6c3c283058aae 0xcae0c185b2862b 0x5060a08c65002d 0x5c197c2931905) (w 0x120450d8c9d0206 0x12c04480168673 0x52025c0730802 0x53402580cd011a)) (q (w 0x143448b404b80e6 0x352039c9071216 0x28b442740898c62 0xfb403580ea819b) (w 0x3565c5864a80d7 0xd044f185391309 0x1e9c3d2899b135a 0x27242bb414d8d3a))))) (q (q (q (q (w 0x1a5c49643419072 0x159c2b5849a8693 0x61e1d8818686e3 0x213a1bac6390d6d) (w 0xce44a3437b8eee 0x1a5c0a180548673 0x82c49240558306 0x604036822102b6)) (q (w 0x6f21bfc72d00fa 0x5416c816f070e 0x2454581430166 0x5bc0bf8b628167) (w 0xb66004862505b2 0x6ec21c81a104f1 0x1fcc059844308e2 0xd7c0db82d9176e))) (q (q (w 0x24940858a8b0286 0x18945db40b38012 0x26fc0bf81bd16c6 0x42c059820717c6) (w 0x21f41af814305c6 0x258427e83390a1e 0x2431a8301122a 0x10ec04e8af48167)) (q (w 0x1f43e7842b0792 0x205c15488391596 0x2ebc5fa81cf102a 0x118406c83790f66) (w 0x22644b085590c62 0x2ce4b7805b0166 0xaa441c807d0441 0x23ac5fa81cf042e)))) (q (q (q (w 0x18c42ac83790f66 0x13fc05941a188c2 0xce42ce84d30a16 0x258427e897b0c6a) (w 0x85c3c1815e8167 0x18bc67285c9124a 0x73c3d886bd0e92 0x226441c837910de)) (q (w 0x60c2cd805506fe 0xb2c1af80b30d2e 0x143c43e846109a6 0xc0448a897b0672) (w 0x1564b084fd0c6a 0x1b9c63f802d1249 0x25bc2fd81a08167 0x8520d0c0d112ce))) (q (q (w 0x2494036802d0416 0x1ec03641bb8216 0x6840dd815f02ca 0x134c02a80b31132) (w 0x13f419c850f10fa 0x15618189610c6a 0x2ce0af813f0525 0xc0c0d0c63502ca)) (q (w 0x14544a3887d021e 0x18d44b080550a1a 0x8bc04d843e80ab 0x249403682408377) (w 0x251c28d887d0216 0xc44bd81a10376 0xc0448a863500aa 0x68600488968217))))))) (q (q (q (q (q (q (w 0x15602a807f0215 0x61a04fc09f002d 0x972085c3b10c46 0x244df41878012) (w 0x8560048ab08377 0xb1a12ec00906c1 0x2440642798012 0xb6600489b2858f)) (q (w 0x2c42171c0090af1 0x241fd43618012 0xe160048be286ff 0x6da0eac00903a9) (w 0x240a341b78012 0x6ae00481aa828f 0x117a1c4c0091109 0x241d143978012))) (q (q (w 0x2de00480b68733 0x208a1a5c0090695 0x24251439b8012 0x6f600481bc873b) (w 0x13a157c009055d 0x26b466d40098012 0x160434b87a512de 0x8ec0368559088a)) (q (w 0x994605404f8902 0x31fc44c80dd009e 0x120411785290712 0x118402a89470672) (w 0x1014101404f8c6a 0xb840cf826702ba 0x155c116419f8596 0x67c19f833302ba)))) (q (q (q (w 0x26b424a866108f2 0x1e9437a871513ba 0xec41d587b10f4e 0x1a5423084990b0a) (w 0x8aa0aec4d301f6 0x8640fa819f8306 0x80e1c58385040e 0xdf405580ad15e9)) (q (w 0x50c156820305b2 0x20e444c807d0302 0x1540ae81db0392 0x21f431a893312e6) (w 0x2584027859d12c2 0x16ec07a40ad922a 0x7d403785fb0df2 0x10403081f703fa))) (q (q (w 0xccc3e588b28083 0x1a9c17085a90cbe 0x153c41c81810082 0x12942be85410f36) (w 0x1a5431a81511266 0x26b43c586f50596 0x1e9c56587c10f02 0x24e42308acf13ba)) (q (w 0x15464b87870eda 0x259c1d780d101f6 0x21f402780ad09a6 0x1061818961122a) (w 0x58c63f81030525 0x374007404f8286 0x18d4117804f1132 0x25844bd846110fa))))) (q (q (q (q (w 0x259c0cf8392801f 0x8640fa80cf0dae 0x1541a183cf03ee 0x60431a807d01f6) (w 0x118426983bb1072 0x2264156896112f6 0x13ac41c81c90302 0x3c4a384d30776)) (q (w 0x21f423089150c6a 0xc0c4b0804112f6 0x50c0c5400f8602 0x152c1bc88990026) (w 0x26b42eb8cb506d6 0x25bc34e86b10ffe 0xc44bd868f00aa 0x60410c40418c6a))) (q (q (w 0xbfc04282171072 0x59409180fb006a 0x26c03d87dd128e 0x9542a585630182) (w 0x25cc1658379130e 0x1d240d088991266 0x1ffc4d6880b0e2a 0xd0c02a869d0d62)) (q (w 0x18d4018897b0d1e 0xc44bd83430082 0xc0403f8635122a 0x4a007c87d001e) (w 0x6ec1c74031878a 0x57c07f8292806b 0xa4c532404182c6 0x13e020813f00da)))) (q (q (q (w 0x15631d89cf0f35 0xc0c31a804f001d 0x4dc09986e0801f 0x21661880ee80df) (w 0xb640dd817f0725 0xd2056c1b706ba 0xdfa01ac21502de 0x18c411e40dd8146)) (q (w 0x5207ac615179e 0x3fe2b583710a5e 0x4ce1bf81450889 0x153c609845900ad) (w 0xd41a582ae80af 0x27240e98156826f 0x157c536415d9072 0x157c0ec416587a2))) (q (q (w 0x7120c5c69d07a2 0x1ffc40289970f7e 0x20e40ef8340833f 0x6de0c082208343) (w 0x20e20ecc59b0655 0x12e15482b50096 0x824105809f030d 0x8342cd847315ae)) (q (w 0x7f40e2409f8306 0x25cc0fb809f12ce 0x77e00785f512aa 0x11cc4ff821102b5) (w 0x27e0c1820d013e 0x80e4b380d10821 0x77c17080e7013e 0x19941b98a551132)))))) (q (q (q (q (q (w 0x12ac523862f0c72 0x1f1c4d389d9088e 0x1bd44c78997135a 0xf143d887a70f4a) (w 0x154c4b78aed0b06 0x17d431a893304fa 0x2ec230857b034a 0xc0c4bd800f12aa)) (q (w 0x82c00b40bb922a 0x60c04f84730206 0x1aec328409f841a 0x1e5422342078c26) (w 0x16cc0fb82e10cae 0x7b427e80ad040e 0x236c39d87a50faa 0x84c0dd809f0c5e))) (q (q (w 0x11842fa81830b36 0x25bc31a897b0aa6 0x2b6007895504fa 0x81e0fd81fd0a4d) (w 0x81c17087c50821 0x12ac49386390cca 0x265c4d687c713b2 0x5c2103c6930596)) (q (w 0x11fc372818d09d2 0x924399870f0006 0xddc1438b2882e3 0x205c49381710c72) (w 0x7f40e2878f1532 0x1eec17081ed03f6 0x1a4c103873b0f4a 0x24cc056896701a2)))) (q (q (q (w 0x6bc2a9846112e6 0xf341e383c50596 0x21f20b8c00f12aa 0x20e40dc81db02ea) (w 0xa4c016807d1342 0x27fc109815b0376 0x60c106859b013e 0x63600785f50c6a)) (q (w 0x65415482ed10f9 0x1eb43eb81ed0caa 0xdac20887c3131e 0x249c31c88b30cca) (w 0x1f1c4ec84ab148e 0x11844998997135a 0x21f41af8350835f 0x1e940f684fd032a))) (q (q (w 0x6344b380d1035e 0x5c407382dd05be 0x15ec0d283c5078e 0x17d413e896f0aa6) (w 0x5c6007895512f6 0x6be533844907a5 0x6bc05680e70319 0x166c4ff82130376)) (q (w 0x15ec0d28183041a 0x25ec2fa827d12de 0x2b600789550c6a 0x195431c80bd0499) (w 0x2f60fd859f0c96 0x1dec43e835f02f5 0x2f417080e7032a 0x1a4c1f68abf0752))))) (q (q (q (q (w 0x13f4056896701a2 0x1e9440b81ed124e 0x2a6437a876d1596 0x12bc3cb8793132e) (w 0x6944b982cb02e2 0x25542a984610af6 0x25ec00785f50176 0xff402940ad922a)) (q (w 0xc9c06f8c45144a 0x1cb40c0829d02b6 0xd7c29e81a900fa 0x73c43e8839021e) (w 0x18d405688990392 0x25ec2fa89150af6 0x14e18180bb001e 0x8344b3819f178d))) (q (q (w 0x322a056c9730032 0x2ee28a8759133a 0x20e410b8183036d 0x185443782ff12ce) (w 0x20642d8814d0e92 0x2a5c4c383790a22 0x24cc0ad89ff1132 0x2b434786e312e6)) (q (w 0x21f4087827d12de 0x1a7438f89470176 0x694165855308c2 0x18d42bd800f12aa) (w 0x261c4e78cac815b 0x18d4056807d1072 0x25542a9857b034a 0x21f409b8899001e)))) (q (q (q (w 0x1aac2a986d70176 0x15ec0078955034a 0x2f60b78186815b 0x14e48a80ad00a5) (w 0x12840d3835b1325 0x2b60ba8485020e 0xb62029c30300a5 0x37e1c7839302fe)) (q (w 0x7040dc84f51105 0xb6435d82a50c7e 0x112c0e0414d8b36 0x5341c58299089e) (w 0x6ec0d7809f01be 0x17d42cd81830426 0x53603e857481bf 0x22cc2e083e50b41))) (q (q (w 0x2d4449384a90cbe 0x10d4537898d0d9e 0x263c0128997135a 0x1e9c3d287a905ea) (w 0xa0c0a6883917a2 0x25cc499838b05b2 0x154c2bd81a50246 0x226409a846112f6)) (q (w 0x18d400789550272 0x1864399414d8d26 0x2b2c31c80030caa 0x1e9c3d585e5004a) (w 0x61c5e881db0636 0x6040bf816f1072 0x6944b989330552 0x11842bd800f12aa)))))))) (q (q (q (q (q (q (w 0xab4450815a8007 0x18e447c417180fa 0x1e9456d8025135a 0x20e45e881db0f4e) (w 0xdac0dd825f02e2 0x24cc43e8003029a 0x154c2fa81a512e6 0x259c09d813508c2)) (q (w 0x4e444c80df01a2 0x25ec4aa827d12de 0x3c31a857b0246 0x4ee149815a826b) (w 0xd7c29e810f020e 0x255409c8899026a 0x25ec2fa81230c6a 0x4d60298915001e))) (q (q (w 0x154c05d813710f9 0x2554355857b0dae 0x1f405640bb801e 0x21f4087815b0526) (w 0x13f42868515128e 0xbd44c240ad8c6a 0x1a7435887ff135a 0x1a3c00789550aa6)) (q (w 0x14c0918135015a 0x3c4aa86c7122a 0x1e92029c30300a6 0x140c2c18731086a) (w 0x154c0cb896b0a26 0x6ec0de40ad88c2 0x140c1bb8314826b 0xcfc05681970a26)))) (q (q (q (w 0x2b623085530666 0x834019877b02f5 0x27fc09d4033835a 0x41e31a810f020e) (w 0x311415083fd15e9 0x22c0ad8327030e 0x22e03e8181053a 0x292441c87a510dd)) (q (w 0x22641bc808b0272 0x6b40d48033020e 0x13f4056887d021e 0x245431a89731266) (w 0x15ec0d28053065a 0x25bc16089470aa6 0x22e007895504fa 0xf140ef809f0405))) (q (q (w 0x12bc1bb862f0cca 0x236c223847d0956 0x251c31a89331492 0x10d413e896f0582) (w 0x295444c8553124e 0x25542bd81a5135a 0x4ba04fc997001e 0xdac01286d1012e)) (q (w 0xc0b8838b1072 0xcb44b9893310fa 0x1ad444582c1128e 0x3844b38553124e) (w 0x27c09180df01a2 0x295444c87a7131e 0x1e944cb81a5135a 0x15ec48a827d12de))))) (q (q (q (q (w 0x2b2c02984610c6a 0x255404581ed0f56 0xcc0834003801e 0x2264001853d021e) (w 0x1e944cb89ad14aa 0xcb431a808b03da 0x251c2bd81a500a6 0x255413e896f0582)) (q (w 0x23f454b4003801e 0x22644f08397021e 0x2ec1c7839510fa 0xc4bd86d70686) (w 0xcb448a863508c2 0x251c2bd81a500a6 0xc0c00789550582 0x40c08940038602))) (q (q (w 0x26c4ff824102be 0x21044c48020804b 0x13f437a899b0b1e 0x2b9c00088191022) (w 0x3c4aa856116b6 0x25ec34782cb02a2 0x18d400189610016 0x25ec1a180991132)) (q (w 0x944b089150016 0x600786350006 0x3c4aa893300e1 0x21f4000894701f6) (w 0x861ce89608003 0x60c10b87db12dd 0x2992012c1f50432 0x18d402089ff00f6)))) (q (q (q (w 0x24c4a340338002 0x4010803312aa 0xc0431a8003001e 0x6001896100fe) (w 0xe4bd800b1229 0x7d42d9816f0c59 0x8613e890e801f 0x28ec4d6896516bd)) (q (w 0x8448540338c62 0x741eb875c8043 0x18c434e83210c96 0x157c2ad85dd0796) (w 0x1f543b387ff0086 0x1062668028803b 0x32d2000c3070001 0x155c365405380ae))) (q (q (w 0x8c49c40578c6e 0x15cc162406980d2 0x22e005890880e3 0x255a04bc28d1291) (w 0x5fc05e408b8116 0x26e005885e8133 0x1cc204fc3611035 0x116c5cf8c1308aa)) (q (w 0x22e045894a815b 0x22c19d805f012d 0x1144064408b8b9e 0x2f62b380fe8177) (w 0x32618682c1120d 0x4ca06fc1db0159 0x45411382610ce6 0x3ee000824f0902)))))) (q (q (q (q (q (w 0x14a407d80070b15 0x40cc800110b6 0x66402f803a81ff 0x268a081c00101fe) (w 0x25bc31781830412 0x154c13e836f15b6 0xb8c0ee84610992 0x411380bf10fa)) (q (w 0x25842988364820f 0x230417582ef020e 0xc240008115044e 0x3fc081891512aa) (w 0x3fe00080070332 0x3c45e88df002d 0x834112841f140e 0x1a5c2cd818303b2))) (q (q (w 0xfba081c001044e 0x37c075410781fe 0xa143858ce70e66 0x1eb43f689ad0c62) (w 0x11843fa8acb0fee 0x3ae0c1826281bf 0xaa087c17f030d 0x14a2089c20b11be)) (q (w 0x42408e80170146 0x43c03c412f8002 0x52425f82c510ce 0x274441f854b025e) (w 0x7bc2f184810f66 0xb9c169867905de 0x215c113846106a6 0x219c0dd410f8002)))) (q (q (q (w 0x60441f838b025e 0x229c41e89f50392 0x89c173867905de 0xbda099c00106a6) (w 0x36442b810f01be 0xe04453883d10b2 0x409985f109ba 0x9b42f181ef01d6)) (q (w 0x41a9822705de 0x182404d88530622 0x96a075c10701fe 0x54c10c854b009a) (w 0x61c309817f040a 0x19e42f1886716aa 0x89c1a982e705a6 0xc4c075404d8002))) (q (q (w 0x3fc083805f119e 0x41e08e823a81d7 0x1ecc026812f1131 0x12044b7805b0c62) (w 0xbbc08e8a2508c2 0x411383530d02 0x137c185830f122a 0x25ec453887d03ae)) (q (w 0x407580ff10ba 0x24540058960809b 0x3fc42e830b009a 0x2552026c0eb12f6) (w 0x3ac2dd804d04fa 0x2560058094809b 0x3fc42e804d12c2 0x2892026c0eb12f6))))) (q (w 0x154445e85e30226 0x83418588e3122a 0x1fc4113818303b2 0x25ec07f885d0b36) (w 0x25ba07fc00101d6 0x13607580ff009a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,123703380607040),(3,12953264180),(4,70124560519167615516966952),(5,16980385985),(6,227056064151631),(7,5111741693517791383381535349604392),(8,29319808829440770737152022),(9,1013428126947205273),(10,14631420108),(11,9798992004),(13,4612231011163414650942),(14,68457777371357753362202712246344876098),(16,1035951072483139648),(18,38052721489518900346952661667364012054),(19,4612231017760954310743),(20,1835104),(21,1044926384022028328),(22,84121834545192),(23,138001326964788),(24,1013428124329910343),(25,1860055372560916567),(26,9445602263832137539624),(28,120960574332980),(29,1031441972680376372),(31,12101609103439419465735),(32,123151275712537),(33,56631157784663),(35,15385147564608570753092),(36,99135754527521077133901831),(37,557138909928525351660082831400),(38,15369674876),(39,968360241816076328),(41,67798843106744161670631409738343784514),(42,4501469478079238438991),(43,210014908981327),(45,1884265),(46,90170222338100),(47,139102516093015),(49,12101532535099062624263),(51,5829873757561618702424),(52,99135754568064468762435589),(53,33618195130565181966625537477259202240964444094489),(54,968358042658701432),(55,1787965338030366724),(56,9076766473647597805703),(57,9298167936027263213632),(58,864778000343506977),(59,4280131070491999371312),(60,8486430124842850615336),(61,84121834528808),(62,84122371432488),(63,1843241),(64,549496336056885295),(65,117661972430864),(66,563003286044188734),(67,567635518703615654761033194116099912826885),(68,4501491999926404120638),(69,9335016339795132284992),(71,32039855016569794759639046),(73,10603913301),(74,139103321391129),(75,1013426472713093184),(76,106115355779112),(77,1013416029232005144),(79,7121280979299557638160),(80,113945870729691062910599197),(81,118211392823431),(82,1531271707766267929),(83,1032511212105847067167311986773),(84,107598678058756990325923917),(86,1002837821204430751208885714973),(87,1031422181471461428),(88,1711436583985127484),(89,968358042457415720),(90,963886879094014040),(91,636364051456599902217600827444),(92,5839167519),(93,684615321202122776),(94,1031448024693006549),(95,1139500876215558196),(96,1040453574142926980),(97,4612231014462419353688),(98,139103523578070),(99,4501442453732426244125),(100,954868682239778903),(102,9298113859840010592280),(103,563005484933251157),(104,15301804137),(105,6567730009708702474301),(106,1265571975679246416),(107,70126147164364874680680500),(108,67),(109,7708226811039982191971465247391789),(110,968387730009636996),(111,62642019494304809177935723359654707229),(112,1657381842846195757),(113,13208364209916567396390),(114,252565763055637102942576877574),(118,1711436586065633372),(119,1585335794821480533),(121,309521886043736398337828691993),(122,4612208493165680566364),(123,9113547359708362563741),(125,8449577176790740443176),(126,117661972242521),(128,841845473624351596392808595508),(129,76170850062926218282934312),(130,86321663098932),(131,1031442526463107124),(132,117107988783156),(133,257519336712220040573386653701),(134,86321931657268),(136,84122639835188),(138,117108257234996),(139,8117414155483543019572),(140,14021056788617948209229),(141,117108525670452),(142,117107988668468),(144,563005484463005721),(146,1787965337627713540),(147,881489780646695517812570234948),(149,689131016531509288),(150,86869472452703),(151,9335047915026477473941),(154,67102504206530928702570628),(155,1153027618150522920),(157,689133216293077032),(158,716156463526084648),(160,48060594296453870786855057),(163,1040453574142976132),(165,74357129229057800495366290),(167,2211045117290069552543044051877937),(169,272379453477272923643918811168),(172,544999333096054813),(174,693289947756933990995896483860),(178,4501469473131100520527),(179,44734867556750793275801652),(183,106114751766568),(188,9224385467181551575197),(190,95118829191208),(191,106114751782952),(192,106114751537192),(193,128108608659496),(194,97317987590184),(195,12483674284),(197,563006585048850511),(199,35062649212482430412464148),(201,9076811512392852275335),(205,1139534415145148503),(206,9076843046387410387110),(208,356563002926137626224583295001),(209,4612181471567781806128),(213,66498041319241612252029068),(217,138554371514557),(221,106115691282591),(222,67102393526066486445260932),(223,999903581552402574),(226,7221384601927126756510564241031172),(230,97318524297256),(234,783716505653289012),(236,1062976521021718568),(242,32039854985043497655459884),(243,128104984256552),(244,1693419988130267223),(245,12986944728738331992093),(247,959348643239198744),(248,8302030245798761136152),(249,229252201406490),(250,1044931881580167208),(252,90718635196456),(255,10773132750418941878276),(256,10773348927599370633253),(258,96218475716648),(260,127005338427432),(261,127004801294376),(263,1049422835011190824),(268,792724804889280552),(270,1612349146718330887),(271,10847144907794660253702),(273,567611759361752436411442771608515473899549),(274,8560320698773867495464),(275,125905154768936),(276,15089819494548301324294),(280,99137230411181956472029209),(281,9664659537),(282,1657384043480408143),(283,14227767321),(284,84122707042344),(285,1031442526463230085),(287,15033171993),(289,8486502191233921966230),(290,111229661861640092584149040),(295,8449577176787116400692),(296,262472003120918834389696479263),(297,846760851511083048),(299,126034354072506568855429156),(300,15033630816),(302,103915527053364),(306,84122572726312),(309,7707625170970856638685789620125724),(310,124807187562548),(312,8560325168284608544808),(313,210013231112254),(314,563006582968270886),(315,15033639008),(316,106115557081140),(317,9445872513899270996140),(318,6913007703),(319,108202919607636519708975187),(320,76472122102469014796402828),(322,1697914241036189743),(324,63477857623782157838011594027330469919),(325,4259929638040117430992961071562445587168575532),(327,30528956037008634526974032),(328,58035376006398329739444264),(330,6494001601653591040040),(331,262470492037476332793661702193),(333,56496895906913079759063109142791561268),(334,869299194304798760),(335,563005485067501599),(337,6896306499370610969426579408715782),(341,267427088820346116531546497086),(345,9298199470571845484584),(347,103366643712052),(348,8523427202929665671208),(349,8523364123394603802664),(350,70126147101300737210228788),(351,1031430428077113396),(352,6510272597),(353,1026875694917255192),(354,74357129229057803783757959),(355,1153027619291496607),(358,10201276501),(361,12550823988),(362,12013690932),(363,968391031631585332),(365,14362001433),(369,139100905914420),(370,111228296694492246886187071),(371,103366039732276),(372,103366039601204),(373,97867541938228),(375,103365100077108),(376,1697914240432209967),(381,1035911485299957784),(382,240188780772721990180415242260),(386,3579064711052628836384),(395,1013428127953821748),(399,707149264204136500),(401,14094969864054427680815),(402,1031448570488528965),(404,35062427820017901803642900),(407,968358042323181608),(408,14020088509750529499195),(411,657605269384003624),(413,8120885333),(419,262462633392378466706752110620),(420,8523395679382683246727),(422,1860043827621380134),(423,103916399468596),(425,139101174472756),(426,106115557072948),(427,9224241334397867106356),(428,139100905775156),(433,1026926276277772352),(435,36875816589985437895344160),(438,1603340847884836949),(442,309518561423967999809823391788),(445,7822122132365992763416),(450,869298093988085919),(454,14362869846),(460,1013428127484076185),(461,1153027618150424628),(462,123709353599129),(476,1031448024021835924),(480,2109588497384070498497711002755080),(481,116554742833177),(490,12027736550504854511622),(495,105561237168192),(500,122060220711091),(504,15053020595190753755202),(507,1135024762164027444),(513,2251609936497299083896645445173292),(516,12986944725439259861017),(518,36875705765372818387845142),(519,1139536064412590180),(524,124807187431476),(528,15385147562958430838836),(530,522478036491845691),(532,15385039471619571621970),(534,1612345848116297775),(535,37782953658532082238308398),(537,945885326432712911293854113860),(542,9445746393866841940127),(544,9335016377178527694912),(547,12618099920905955893270),(552,8322211925),(558,86321931550772),(569,1071984270166769830),(577,959364588171845684),(585,12544200349672429617172),(595,15348177515266613829700),(602,1040455223410835663),(603,122060220711062),(619,35062427860559644097486873),(624,954846692007223385),(626,31058203380798878025444655054690843741434803372052),(627,4612231011163414175761),(630,1720443783642538031),(635,206716307046485),(655,959382182505422900),(656,968391031027605556),(660,139103053717710),(661,121510330744989),(662,9335047910074916995096),(666,138552828133500),(671,56825564738566216843952152),(673,1657393389127606289),(674,1153060604707446836),(675,126035128867289459990233148),(680,1067465274826399796),(695,16040706239),(708,12101532535097787555848),(709,1572905),(710,1076484020765327567),(722,107598714970261185723138084),(725,124805576818740),(728,4612208495364099522620),(734,117661972529180),(741,125358620958772),(747,210015110357054),(751,138546787024920),(753,135802303840308),(757,35062907538965853551067172),(762,139102583947384),(769,4612231011163414650909),(771,702645112807268373),(772,105563317805080),(774,477898052512450840957962387544),(775,117108525703304),(776,954848891298914397),(797,1720442134777831503),(802,196819494412358),(804,14094181770404461125681),(812,14020088513048594620445),(814,2535563671855448907461402672087084),(817,64383048216109430539526196),(821,240188780772721991279255486486),(823,4612122915975593631764),(825,135800693096500),(827,1004371443159105567),(848,563006585048694846),(850,959372834509135924),(852,9334921798840124416052),(857,5973385241),(860,206716307021912),(879,106115623264305),(884,13578406986244940406829),(885,129660319644891343849947155),(888,484589508317823339168043815720832721174574),(891,116558434082905),(893,3350797),(896,1751958533056086060),(897,20771337599837721755952508793843449885),(899,84122371399732),(900,59157542297190888481433202407789592628),(901,25636487227),(902,3547417),(905,3350811),(908,3547423),(909,3350817),(914,3252519),(917,14499618272979467206722),(919,12987070831177165414425),(920,14942340130748496445506),(921,1819512527466643500),(922,1842030525603495980),(923,563006585048907836),(928,4612235513112969052196),(929,12986944727638819938321),(931,1787965337627672585),(932,3547447),(933,3252537),(934,2352999702804366491168061698736148),(935,126035018123768025208995866),(936,68916889244808477129547828),(945,3252551),(954,14610298737421724516418),(959,15532708012996233412658),(966,35062427820024499074736153),(972,6653437518339196809129379519643716),(974,106115556941876),(977,1603350193733673028),(982,3514721),(985,3800466176731903164447),(987,563005484933242911),(988,684627416702812184),(990,1032474637598514425730978979908),(991,3449189),(992,3481957),(996,3449191),(997,14094969864054159048751),(1000,1040449725516660871),(1001,309521886338924840862033125405),(1006,10268885125),(1007,968361341596360756),(1009,1711436585998581852),(1011,8458230301613315836432163663282228),(1013,14362001473),(1016,10201530409),(1021,32039670540121858879045636),(1022,4612140929820655869981),(1043,990910129816969268),(1045,887312490618208308),(1050,206716575621208),(1051,262471398990104467994314973190),(1057,14362026009),(1059,9335065929424986906676),(1061,108312164221061),(1069,990910129816936500),(1073,135802303709236),(1074,708130115659372115451963482134),(1076,118207768846388),(1079,1585320401054195729),(1085,4612231009514147192884),(1102,37783433336941040001228877),(1105,103364630306868),(1107,139102516387892),(1109,1013431426489106552),(1111,463918596079534102),(1113,32946955232168386186657838),(1115,139098758209588),(1116,117661972824128),(1118,117110606028852),(1119,137999716352052),(1120,116009483796532),(1123,563006585048645692),(1124,103364361871412),(1126,990909030104014900),(1130,12544240882069076066324),(1131,125357211459684),(1132,12886147193),(1134,116558434082900),(1135,9076843046387410083975),(1136,10268868743),(1138,1657381842846064677),(1139,12885426201),(1149,4058720597062908887072),(1167,1585320401322639385),(1171,25636356155),(1193,119688268305299409180672066),(1206,2353026940507877405001654595010628),(1217,1657391190708682832),(1218,210015110283326),(1219,210015110283295),(1223,3416421),(1224,287235338559212775893325447236),(1227,3383639),(1229,3416445),(1231,309521885785522518650746675232),(1234,210014909030462),(1236,83572548050968),(1238,3383679),(1244,37783211994028203599167568),(1251,4612231011163213332542),(1252,79172890468361),(1255,3137889),(1256,36876037964426220803850272),(1257,1657385142991724561),(1259,13577348634285194215472),(1261,107598678058756989319151652),(1262,3416405),(1265,210015110414430),(1271,3514709),(1273,210015110414398),(1275,210014908956737),(1276,37783433363963737478234150),(1278,196819494387791),(1279,716156463525953656),(1280,1139548159443697773),(1281,20771540433842114880613154476613959702),(1286,84122706026505),(1288,262470492037476332793191841836),(1292,7748722335223546645038959518269460),(1298,80273342496888),(1300,1026904286045216792),(1307,1108007568822427783),(1309,3383655),(1325,1711436585662906428),(1335,3449161),(1336,257520848090868998546137546760),(1340,257520848017082022251299340296),(1346,2535603292888472287334577115463712),(1349,1139531116677685405),(1362,1026926273861558336),(1367,3514697),(1376,309521886043754414385807376404),(1377,107598936367221066481573956),(1381,3481969),(1423,122060220457095),(1425,102763306749625409193877524),(1440,841868142569722708600786780180),(1442,563006585048530982),(1443,563006585048629286),(1445,8412697199442405212308),(1448,210013231210558),(1450,1139540462862303411),(1453,210015110225951),(1460,1026937825042530436),(1468,4612231011163079114812),(1473,122060220211335),(1483,37782510954696409776373792),(1485,262472003526792244406432153644),(1486,102762974748767778006278212),(1495,210014103674911),(1499,1004420928095117432),(1507,208915598712892),(1511,208915598712924),(1512,12986944728738331598865),(1513,968361341193584760),(1518,107598678058756989990314020),(1522,990910129817288852),(1525,108312969494662),(1527,1720435536634175550),(1531,1657385142991986736),(1535,1139532215585316984),(1537,74357719596934553157623974),(1538,262470492037476332790507159556),(1541,1026937827122905220),(1546,14610298741271156064322),(1547,14227808281),(1558,36876296218843253006073888),(1562,16040730798),(1565,130307430326404),(1571,1697924136976580687),(1580,13577290084191100600337),(1582,1589900967972503632),(1588,12101532535097787621393),(1598,210013633888318),(1600,272378244293176370685601513504),(1604,120960709206212),(1611,12544240887017348177940),(1614,120960574963845),(1621,210015110283329),(1626,210015110357086),(1629,1108007568553951367),(1633,309517956961044677848063270956),(1641,1139528917520195737),(1648,228706539602005),(1651,1657385142991847469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693879 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5400b84ef146d 0x216c127867300ba 0x2142075c11501f6 0x3aa07dc0010076) (w 0x416b8001044e 0x3fe304885c81d7 0xb410c805902c1 0xda41de826f002e)) (q (w 0xe7402e851f05a6 0x45417788c105d6 0x4113804d0d56 0x178c46f853e80b3) (w 0x89420f8551001e 0x43e2cd818303b2 0xaa40bb8c59013d 0x14041c881a9085e))) (q (q (w 0x9ac08d879d09fa 0x1b5c493836b107a 0x6c30184ed00ae 0x364355857b0aa6) (w 0x20fc42e83810d3a 0x6e000800716b6 0x60c0ec81b30b69 0x4113804d0d56)) (q (w 0xc3413e896e80af 0xec13b80570042 0x3ac02c85ab05de 0x454003858b044e) (w 0x37c41a40218002 0x1ee201dc0d909ba 0x8ec1dc82d50326 0x4240867305d6)))) (q (q (q (w 0x8640bf827880b3 0x32ec5c18b1f0bc6 0x2f605e809f8002 0xec429805903de) (w 0x120408185f110ae 0x20f442c804d0d56 0xee00082270d4a 0x89c02686ab021d)) (q (w 0xcc3f640598002 0x215c17d802681d7 0x236401d885100b2 0x21743418311061a) (w 0x120a010c04d0042 0x4352402785aa 0x1660748c048077 0x330a074c001020d))) (q (q (w 0x18ec2eb864b0a9e 0x36434e863113a2 0x15b45e982428207 0x41e1b583791132) (w 0x3a013c001004d 0x35c20f85e311be 0x60c0ec8057044a 0x9c02686ab0b36)) (q (w 0x247a007c001044e 0x2f451240578a2a 0x137c12c80bd81d2 0xc4c185891502a2) (w 0x841878227004e 0x40a06bc0010902 0x20e415889ad1596 0xe6c64087a50f56))))) (q (q (q (q (w 0x1454033846100ae 0x1aac4b086d703ae 0x4318887d12e6 0x120406b80bd00af) (w 0x89c013803b009a 0x2454007896f00b6 0x84189830f0616 0x2dc1c540bd8002)) (q (w 0x7413a845306d6 0x9410c865b042e 0x22640c083370736 0x10c3b385610462) (w 0x210c09880330796 0x13424580bd12aa 0x89c013897301b2 0x2454007896f00b6))) (q (q (w 0x84189830f0616 0x1eb4397400f8002 0x1a0c27186990fee 0x1f7c06e852a803b) (w 0x860008481119a 0x251a012c29b0fc5 0x9c2013c4dd09a6 0x2172026c01700f6)) (q (w 0x3c01340bd861a 0xb8c15b8186804f 0x7d40158545040a 0xb8a06bc001005a) (w 0x1ec129802b0412 0x17406b8017009a 0x85c1a6407b8002 0x161415487a50432)))) (q (q (q (w 0x118428781dd1902 0x251c43e863106de 0x60c107830d12de 0x2fc013807b0ba6) (w 0x1b6c113800f0bbe 0x35e000857b0702 0x4341802514b5 0x27744cd8acb048a)) (q (w 0x17c434c87ef0fea 0x9600786110d06 0x118419e81dd1509 0x251c43e868d0d3a) (w 0x8140ea8611004a 0xb40fa802b0552 0xacc113805d009a 0x96000800f0d56))) (q (q (w 0x2b2c198814f17ed 0x204440a854f1336 0x15431889a5010a 0x1a7423089b90c36) (w 0x25bc346850d06de 0x174c186894712e6 0x1aac01382b3004a 0x406c800f01ae)) (q (w 0x961c0858b017a 0x442880071211 0x37c13585d6804f 0xacc34e890f0f96) (w 0x24442bd85df00e6 0x1fbc4cd846109aa 0x1fd456587ed135a 0x3c48385f109ee)))))) (q (q (q (q (q (w 0x37c48740558002 0x1ec05f818310d6 0x89c2f884f700aa 0x241c26a891101b2) (w 0xc44000800f000e 0x942bd80070db6 0x81401540558002 0x177c2968b548057)) (q (w 0xafc02982e70146 0x1ccc309883f0f3a 0x1c2c673883d0e6a 0x26b45658983175e) (w 0x1fd431880df050a 0x118427b88570fda 0x36411385f10572 0x2124013885909c2))) (q (q (w 0x1544278687004a 0x14e1888001001e 0x15642e80071229 0x14e000802500a6) (w 0x400780070191 0x1cc160884e80e7 0x9402a8053001e 0x14e18980258002)) (q (w 0x284202ac0010d51 0x8a4151407391ca 0x68404681aa810b 0x2edc5ff83c500f2) (w 0x32ec05184bb0a96 0x25541e182bf0292 0x16c2f1894708a2 0xb9c33f800f0572)))) (q (q (q (w 0x4113897b06a6 0x3260e587b2811b 0xdc48f8c5d0b6d 0x21f408f850f03ae) (w 0x18c40648899011a 0xb9c4b7805b05aa 0xd4c15c82ef04da 0x544113830b122a)) (q (w 0x25ec23080250786 0x4029800f128e 0x14c01281510fe2 0x199400687fa806f) (w 0xbf43a687a50756 0x255404f854b01de 0x19fc073818f0216 0xafc17382ef007a))) (q (q (w 0x1a3423083c30f3a 0x25cc18589150a1a 0x4113800f128e 0xacc4b7805b00ae) (w 0x1aac18589150fe2 0x5441e18053006e 0x42bd800f004a 0x23843838016801b)) (q (w 0xada012c001021a 0xbba01bc001069e 0x14e000800f057a 0xc6202bc30d128d) (w 0x4173408d8002 0x35e00082e8813f 0xbba06ec00106a9 0x408d40e98002))))) (q (q (q (q (w 0x40e000810881df 0x472084c0010221 0x40ff410b8002 0x44600082d2821f) (w 0xd4a089c0010401 0x41ac411b8002 0x47e000825c823b 0x1482099c00104f1)) (q (w 0x417141398002 0x4060008100829b 0x16aa0a7c00104d9 0x43ef415b8002) (w 0x5c6000870882c3 0x1d420bac0010fcd 0x42e541778002 0x61e000882682f7))) (q (q (w 0x216a0c6c0011055 0x4431418f8002 0x65600088688327 0x21ea0ccc0010bc5) (w 0x40b3419f8002 0x68600088a282cf 0x2fa0d2c001068d 0x445b40bf8002)) (q (w 0x6a60008316834f 0xc7a0d5c001114d 0x433141ad8002 0x6ce00088bc835f) (w 0x22fa0dbc00103dd 0x446041b98002 0x72600085de8383 0x2da0e7c00107ed)))) (q (q (q (w 0x446640b78002 0x76e000884683ab 0xe6a0efc00106ad 0x408641ed8002) (w 0x4560008114821b 0x1e7201cc0010071 0x408241ef8002 0x7d60008420820b)) (q (w 0x45a0fdc0010445 0x438341178002 0x7fe000867283fb 0x1a100c001044d) (w 0x446440078002 0x81600084188407 0x7e2017c001005d 0x40be41f98002))) (q (q (w 0x176000805c82fb 0x1172103c00104a5 0x4148420d8002 0x260008008841f) (w 0xaca057c001015d 0x416142118002 0x1e600080788427 0xaa000c001057d)) (q (w 0x14c026814d005a 0x2582015c20100ba 0x1aec029404d861a 0x8040ec818300f6) (w 0x226c005888880a7 0x41433f83488307 0x35a0ecc0e9013e 0x3413b421583de))))))) (q (q (q (q (q (q (w 0x8fa110c00d10a6 0x15a110c221001a 0x8840078097001e 0x51405780168447) (w 0x16fc1e284b707d2 0x31f4366854b0cbe 0xc40c140af8c62 0x2bc17983790b8a)) (q (w 0x1fb43188a3b135a 0x14c2f88699121e 0xc34304805d07be 0x72400582010d0e) (w 0x2ba018c2230442 0x8e2057ca3b135a 0x274c41c81fd00da 0x1742e980af0faa))) (q (q (w 0x25bc31882010056 0x24541b7805310ba 0x724005803110ba 0x10f41cc402b8442) (w 0x2bc1bc88890026 0xf7c48786990fda 0x1c36c805d061a 0x1a0c35582010442)) (q (w 0x26a417240138be2 0xdac0f78031853a 0x2de4196803080a7 0x175c1b5805306f6) (w 0x1fb43fa89ad1596 0xc3427b80c31092 0x213c42b86f70c62 0xac00785f10026)))) (q (q (q (w 0x21f401288388027 0x1ffc3ea865913a6 0xdbc318805b015e 0x1744a3891512de) (w 0x1a74100800f000e 0x844015801310ba 0x4e007802b0d56 0x2544bd40258626)) (q (w 0x29c196814e8057 0x4a018c99b0162 0xae11080250056 0x8d41f385950649) (w 0x29bc22b83c913fa 0x205456588130f92 0x5240b7813480a7 0x7bc000838b000a))) (q (q (w 0xb940c08232812b 0x2024358832d0716 0x1a743c389ef1596 0x1f5403540a786d6) (w 0x27f43e68a3b155e 0xeac27284570792 0x29c59184930cca 0x25443e86070a36)) (q (w 0xde41bb854b1132 0x1c2c3668cb506d6 0x25cc252800d01b2 0x2454346869d0c62) (w 0xb3402d802b0616 0x25bc0a8800f128e 0x36a035c0250026 0x29e346865d085e))))) (q (q (q (q (w 0x125c047816d0dd5 0x1d1c6348086811f 0x23c23d848d0ff6 0x86c05382470226) (w 0x1c843ba812905fe 0x146c11486fb0e62 0x266c08c83f1010a 0x1e2043c68d13ba)) (q (w 0x25416284bb070e 0x42b681370292 0x7bc04f867f0332 0xde4043408f8402) (w 0x27c164808f1132 0x21428d887d03de 0x2b2c08c821d07e2 0x266c0188a6f0f92))) (q (q (w 0x205c029874913ba 0x20644088813102a 0x1a34185891500d6 0x18c402d802b0d3a) (w 0x251c4b9896f059a 0x364007859d004a 0x4c0a882210402 0xac35582108027)) (q (w 0x7ca009c00f0026 0x2864060402582d2 0x6600c80f90762 0x141c23c816b0e9d) (w 0x4a015c6a30aba 0x3ea009c22100fe 0x66c2fa403185b6 0x3f4075883480a7)))) (q (q (q (w 0x1ae02d89471282 0x5e4196804b0705 0x6e407485bd03c6 0xdbc32c89d30382) (w 0x2174046805d0202 0x2d405c8201001a 0x1d2c3ea87550c62 0x4641f8871b0eea)) (q (w 0x16c01987ff0f02 0x59406c80430ab6 0x25bc261869d08ee 0x844035833b12e6) (w 0xc400780530a6a 0x36110801300fe 0x16f400082170529 0x29445c88af0302))) (q (q (w 0x3418581310462 0xf2c01987670f02 0x1ac19d84c312de 0x14c29a821100b6) (w 0x804009800f0062 0x862000c22100fe 0xa2006c07d039a 0x1c427400f89aa)) (q (w 0x15c4834013920e 0xce18588e68063 0x4e40a1884b1815 0x10e0008481022a) (w 0x5a025c5a50b51 0x300a029c1030216 0x14a42fd82090c7e 0x1ec0ff815b029a)))))) (q (q (q (q (q (w 0xa7c5f5818d0392 0x57c2ac8145027e 0x259c36d80431132 0x63c27e8139022a) (w 0xc2c184800110ba 0x1343f58057061a 0x16043238ac2809b 0x15645d783790d9e)) (q (w 0x4486888900ea 0x1eb40e48cd30086 0x1fdc4c78047135a 0x13f448687ef0fda) (w 0x212409c83a9031e 0xf7c35c40438002 0x1a141b1890b0086 0x239c0008915121a))) (q (q (w 0x10e02689071212 0x7dc27e8a010095 0x47405f8175005e 0x10a2023c98f021a) (w 0xd9c2bf87a70cc2 0x5840a0404b89a6 0x78444c88390286 0xbc0be827a809b)) (q (w 0x408e810d017e 0x744026402f8612 0x1b6c017404d821a 0x258442e850d0392) (w 0x50c0b0813a805f 0xbc02585591132 0x259c021810d009a 0xc3442e896106de)))) (q (q (q (w 0x29e2017c0010b16 0x11842f48329141a 0x12c2ac88990286 0x143c0ee84d3075e) (w 0xdbc42e802f10fa 0x258402189670d22 0x249a017c001061a 0xba025c583139e)) (q (w 0x11c0e4402f8616 0x2a9427b819f0fde 0x3c486890b06c6 0x10c48a80011092) (w 0x6240f94047805e 0x1c743908701015a 0xcb40a6810f0506 0x1eb464b801f04d2))) (q (q (w 0x277412b87bd02ea 0x67c3f787f70392 0x24341b18aa509ee 0x21ac287800f1222) (w 0x11c2c580011216 0x10c017891501b2 0x7e1c6802f11ce 0x32ec27e8677107d)) (q (w 0x72424081d50042 0x7bc1c240218356 0x64c0108016805f 0xec0f781f90366) (w 0xe04109800701de 0x5f410c40218002 0x56441f404382de 0x8441e82130d0a))))) (q (q (q (q (w 0x11e0008381000e 0x2d4412f82f11421 0x6ec23081eb04e6 0x206c0c0838b06d6) (w 0x216406c892717a2 0x1fb44d6811b000e 0x1a1434c87f70f5a 0x13600083810426)) (q (w 0x5c02bc1f901d1 0x1760d981b700b7 0x37c2a5834910ad 0x11c5148699009a) (w 0x72408d805d09ba 0x1a14240885901b2 0x8441e83810426 0xa2a023c001000e))) (q (q (w 0x183442b861f0a9e 0x1740c082bb0d5a 0x206c4cd8a3b135a 0x1fb41968345066a) (w 0x1a645bc84e70fde 0x1374063883f1452 0x20f4023869d0a2a 0x84c42c86850042)) (q (w 0x1c1c080d9109e 0x42c02b40218002 0xc4c0104047802e 0x41402d4021803e) (w 0x15e0778214809b 0x214a023c1b3008d 0x1c010805b8626 0x275a010c311003e)))) (q (q (q (w 0x1e641b686310c92 0x10cc395876108c2 0x5c427e850b024e 0x2abc565811b173a) (w 0x7244ee898f135a 0x1fbc3f687f70fea 0x28a427b83af033e 0x1c1c0821310b2)) (q (w 0x7c0108687001e 0x2352007c00101b2 0xc4c007402181ca 0x3e00f800700b6) (w 0x3c013c313004d 0x2172007c01f0702 0x258400f800709be 0x61c4a3405b801e))) (q (q (w 0xde45cb84fd0a1a 0x1c42e81cb0ab2 0x17409b889880bb 0x20243d6874280bb) (w 0x14540f680ed1072 0x1b5c02e887d00ce 0x1a74003885d12ce 0xc3c000896112f6)) (q (w 0x3c42e895500b6 0x8202ec01f000e 0x25b44f784a70c62 0x184c3e1898f1322) (w 0x1a6c34886c5024e 0x861d786610cbe 0x2ffc14780a30259 0x344230802109fa)))))))) (q (q (q (q (q (q (q (w 0x21744b089670cc2 0xf40d58947000e 0x3c4aa805b009a 0x7c02e811b034e) (w 0x60406540218002 0x21bc04e84531072 0x1c643d681b50812 0xde43678819102e)) (q (w 0x184003885d0252 0x1c42e81cb14e2 0x5f4140403d88c2 0x26400a802f0122) (w 0x226402a8a8b0146 0x259c1d780d1007a 0x1340d5894712c2 0x56000811b034e))) (q (q (w 0x5f400481d90bf5 0x1540a48099026a 0x542a585591132 0x258402680050042) (w 0x16c08d800f12aa 0x402e801f034e 0x1b3c5a886f08013 0x263c4d68595029e)) (q (w 0x1a5c1ee820b0ba2 0x18e44b787a70f4a 0x1024182804b0c5e 0x34423088fb0192) (w 0x259c499804706f2 0x217443e81d70236 0x258444c8559000e 0xde426b40158002)))) (q (q (q (w 0x156400a89470d22 0x21744b089671132 0x56000887d000e 0x4bc294819300e1) (w 0x18dc03940218902 0x184c0a985a30c72 0x1a8c09386c5075a 0x263c34d86570cbe)) (q (w 0x160c3d58acb0f4e 0x39c0ae403d88c2 0x82c2e8820505ea 0x18bc34b83dd0576) (w 0x1b3c4e886cb12de 0x1e9438689ad007a 0x24cc2c1804b0f62 0x11840eb896712e6))) (q (q (w 0xf600080470042 0x49432283e502ad 0x39c60a870d1476 0xeb41d987e10faa) (w 0x30ec4c8864b17ca 0x1a6c32b86c50c26 0x4318859708c2 0x1c403c84be809b)) (q (w 0x1b1418d866d0132 0x52408d86131166 0xbcc07140558692 0x192c04487d51476) (w 0x18c4026808100aa 0x153c2ab834912de 0x1184010803d0a96 0x1204023800501a2))))) (q (q (q (q (w 0x46c4b389731266 0x4003885d03ae 0x11841d7878c800b 0x5400289470d22) (w 0x21744aa896112ce 0x7c02d805d000e 0x4007800910fa 0x1c007885d061e)) (q (w 0x235c4b34005803e 0x17c48b40098002 0x2ec42e400f922a 0x7e0e7897a802b) (w 0x19ac18e83450805 0x280c4cf8b97185a 0x154c0eb85150022 0x2da2008c68b0d3a))) (q (q (w 0xec077805703f2 0x5f407440218002 0xee0f78105005e 0x19542d083ad052d) (w 0x2d4432b865f1166 0x263c4d68acb13ee 0x18e43d387a50f56 0x23ec18285830096)) (q (w 0x77426484610bd2 0x17c0d5897310fa 0x3642a981c90012 0xc2c002800f06de) (w 0x11440188005001e 0x103c4b4400f800a 0x6ba01ec00112ce 0x266c0698bcf0cfe)))) (q (q (q (w 0x32ac1b788110b62 0x122c2a984cb122a 0x382025c6150d16 0x2b2c0f28bc708c2) (w 0x311c28085111336 0x59c48887ef0fea 0xc3435c85e7138e 0x45406c869d0aa6)) (q (w 0xb4307404d8c2a 0x16c443e832d008e 0x13448a836f0fa6 0x2434586150096) (w 0xcc34e855301fe 0x262c5800f000a 0x1400482c10061 0x1a41d989da8013))) (q (q (w 0x29bc0e284ab088e 0x1e943d4898f132e 0x118406885830f4e 0x75c4b985530262) (w 0x402f81ab10fa 0x5401e801f0082 0x240038005094a 0x26b4565801a801f)) (q (w 0x1fbc3f687f51336 0x84c26586b90bce 0x4003838110ba 0x21dc2f8801c802b) (w 0x21f200dc00112ce 0x6c18989730022 0x5409880410042 0x3640028009001e)))))) (q (q (q (q (q (w 0x240078015061e 0x114446e400f800a 0x142288947000e 0x2172008c00f0012) (w 0x130433780e702ce 0xe04109884f019a 0x5600086ab000e 0x4400a82c1046d)) (q (w 0xa40028009001e 0x434059820c800b 0x3e09e815e8013 0x460d4839d10a1) (w 0x560b187dd0255 0x2d2a00dc143032a 0x12d40298c9d0a46 0x12042b68349028e))) (q (q (w 0x13c42e401d8002 0x2603f80088043 0x2403f86090041 0x3e08a800e8013) (w 0x7240078b5b1111 0x129400384411172 0x6b40d0812a8043 0x7a014c20713fe)) (q (w 0x7e252857b0116 0x2222016c67f02ed 0x21aa018c83f000e 0x2442019c83d000e) (w 0x217201ec859000e 0x15a020c915000e 0x40f78533005a 0x1b40848264805b)))) (q (q (q (w 0x1fc1868195002a 0xc2c3f580bd000a 0x83c101832e802b 0x360fb800c8097) (w 0x44b4800b1219 0x1c0438e810e8017 0x13e00a8040809b 0x2452029c00112cd)) (q (w 0x41c3504055802a 0x13f464480390752 0x17542dd868b01ea 0x29a02bc00500a6) (w 0x1f5c40888070e16 0x7d428287c1094e 0x1acc07a836d075e 0x17540408057128e))) (q (q (w 0x1854345869d0c62 0x15e4b9804f00a6 0xea440881910a8d 0x322414f8987081a) (w 0x152c0e183790252 0x52c43e88991156 0x6a40bd801d096a 0x185434e80050902)) (q (w 0x4068869702a2 0x2f4c12f81bc80b7 0x22641ba836b0ada 0x261c4f18985124e) (w 0x13202ec973000a 0x1c2c12840238046 0x2a41bc863118fa 0x76c2168183012e))))) (q (q (q (q (w 0x179c03f88d90036 0x245c48889030d0a 0x1fb44d68a3b0b2e 0x263c3fa8acb0dd2) (w 0x2c1ef86b90fde 0xbfa02fc005002a 0x1dd441b806f007e 0x199428c8c471682)) (q (w 0x16843de86670cbe 0xf7c48889030d0a 0x1fe43a483af06f2 0x1fbc015898f13ba) (w 0x179c27b87f7155e 0x158c144403f8002 0xfc30c88b3009a 0xac01289ad0032))) (q (q (w 0x1fbc3f689dd131e 0x5341bc84f70506 0x60c04b83df065a 0x6c0ed804b0066) (w 0x1fc18988d90012 0x1400586850bce 0x243c48b89111206 0x26a005c01500be)) (q (w 0x2c00280070626 0x2e00280150006 0xcc05083df0d31 0x1a0c00283130012) (w 0x2444481890d0016 0x26000801506c6 0x6600083130425 0xbcc4fc86df1689)))) (q (q (q (w 0x6e318869d06d6 0x1f243d183e30c89 0x175c4088813131e 0x2434e801b0112) (w 0x642ed800b0c2a 0x48c432401b802a 0x20443e887190a8e 0x261c1d480171032)) (q (w 0xde46448039053e 0x52c01881f10a96 0x5ec00e8033096a 0x1400a80110902) (w 0x434b800b0c2a 0x1bdc0fa8ce08023 0xc4c42b80110026 0x6c00480070016))) (q (q (w 0x1e00a80190bce 0x2610f80650091 0x1140d8815511a9 0x1f0c1f589ef07aa) (w 0xb442d081730e8e 0xbfc3338669059e 0x1742b281290012 0x45c38987a106d6)) (q (w 0x1c943b181ef053a 0xc8c41c83f10e56 0x145c282895310fa 0x20442538c6909fa) (w 0x1d1438b87690fae 0x7d41d780cf0242 0x16c0688c17128e 0x1544b9805712de))))))) (q (q (q (q (q (w 0x13c345861501b2 0x2c34e800700a6 0x4002807f0af6 0x255400a8027000f) (w 0xc3400f4007800e 0x2fba004c007000a 0x20f2005c0070c6e 0x840508849005a)) (q (w 0x1419d803d0026 0x179c06c8009000e 0x1eda008c7ed135a 0x4e00387fd032e) (w 0x1c189801103d1 0x1403f80090d06 0x2618680190bce 0x312008c00112ce))) (q (q (w 0x40028007094a 0x21f40e387fc802b 0x2174007839d1132 0x544bd8011000e) (w 0x1fc1858009000a 0x11444a3400f800a 0x20a008c009000e 0x150c3a08209001a)) (q (w 0x25bc3eb832d023e 0x130c15581f50052 0x36400384a50126 0x251c42e89730d3a) (w 0x244b3861506de 0x36000800f0022 0x16f428d84c3019d 0x12944b38947001a)))) (q (q (q (w 0x3c0088009000e 0x1403f830b0002 0x240018004801b 0x1dc01185ea8007) (w 0x1c0c0fd400f8c62 0x175c0448811113a 0x3c154838b06d6 0x3641968335068a)) (q (w 0x1854345891512e6 0x2042cb80070316 0xc34e89670baa 0x3e0008009001a) (w 0xbe451d827f0efd 0x1cdc5a387ff100a 0x165c0078bc7118e 0x1a7400386310baa))) (q (q (w 0xc00489670d16 0x352007c001001a 0x20e4232815d0c5e 0xcdc07384d10ba2) (w 0x3a40a7819900a2 0x24003817d0086 0x27241e040118416 0x1c23983c509a2)) (q (w 0x5600488390416 0x26b45ee8b9b0d95 0x1f5c3ea898f03f6 0x18bc0d1864d06ee) (w 0x39c0fb81e7002a 0x4440e980d7013e 0xaa40c080991072 0x1a7400881bb0716))))) (q (q (q (q (w 0x1a2c003813112e6 0x400489670c2a 0x11c0d988990bd2 0xcb40098335068a) (w 0x259c020800301b2 0xb443e800f12de 0x24002800d122a 0x440dd40138002)) (q (w 0x21f402381b30716 0x460048005005a 0x18c1d683b300b1 0x13444e4858902ba) (w 0x156c15380ab1072 0x27cc4c2800b0c5e 0x244b38973000e 0x572005c0010412))) (q (q (w 0xa9c0e280ab01e2 0x259c4b9862f0d92 0x400384d10012 0x2ac0df8336802b) (w 0x114c2328839016e 0x54365864b0a96 0x8241be82c70016 0x1a74008813301ba)) (q (w 0xb443e89670c2a 0x2e0008009000a 0xaa40c082330ca9 0x244b386150016) (w 0x2d6c44c85e90002 0x26b453787bf1596 0x2014403870d132e 0x4c5e3880b0ffe)))) (q (q (q (w 0xb443e800f12de 0x259c00180d9000a 0x245400380410262 0x2e000800d0012) (w 0x97c1b581a5118d 0x3e0f7802f0716 0x2642f581f7006d 0x204212800f0552)) (q (w 0x1a7431885d50b2e 0x3e00186150d16 0x13f42b78c350b19 0x39c0288ac10ba2) (w 0x3a40a781990086 0xe2c125817d0416 0x185434e802f0076 0x244a3847712ce))) (q (q (w 0x40f78005000e 0x79c0c2819c8023 0x77c07b80370cea 0x440bf8099070e) (w 0x7bc01a800f12de 0x131c05a80f30b7a 0x1854005894708ee 0x10448a897312ce)) (w 0x1a740048007094a 0x1fc000800d0006 0xa 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h36 h56 h63 h64 h80 h91 h100 h108 h120 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u27 Z3012 27) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693879 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3874,(R u1 Z9 1),(R u1 Z9 1)⟩,Z905,(R u101 Z1898 101),Z2700⟩,⟨⟨Z258,Z3961,Z258,Z258⟩,Z1128,(R u121 Z2093 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z488,Z4048,Z488,Z488⟩,(R u28 (R u27 Z1395 27) 28),Z2332,Z3403⟩,⟨(R Z666 u69 69),Z1606,(R Z2459 u64 64),Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,Z968,(R u101 Z1938 101),Z2771⟩,⟨⟨Z308,Z3983,Z308,Z308⟩,(R u85 Z1169 85),(R Z2168 u122 122),(R u57 Z3112 57)⟩,⟨⟨Z510,Z4085,Z510,Z510⟩,Z1470,Z2354,Z3495⟩,⟨Z702,(R u101 (R u65 Z1692 65) 101),Z2562,Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3920,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1039 u92 92),(R u101 Z1987 101),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨Z378,Z4004,Z378,Z378⟩,Z1220,Z2224,(R Z3206 u122 122)⟩,⟨⟨Z543,Z4117,Z543,Z543⟩,Z1518,Z2377,Z3570⟩,⟨(R Z775 u80 80),(R Z1761 u100 100),(R Z2616 u59 59),Z3780⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,(R u21 Z1077 21),(R u56 (R u36 Z2028 36) 56),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z446 65),Z4027,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1313,Z2242,Z3321⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4138 u124 124),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1543,(R u63 Z2401 63),Z3644⟩,⟨Z797,(R Z1814 u100 100),(R u36 Z2655 36),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,Z923,(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z284,Z3966,Z284,Z284⟩,(R u21 Z1133 21),(R u121 Z2106 121),(R u57 Z2950 57)⟩,⟨⟨Z495,Z4069,Z495,Z495⟩,(R u28 (R u27 Z1399 27) 28),Z2339,Z3415⟩,⟨Z672,Z1647,Z2469,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3903,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z983 u91 91),Z1957,Z2799⟩,⟨⟨Z333,Z3990,Z333,Z333⟩,Z1182,(R Z2191 u59 59),(R u121 Z3138 121)⟩,⟨⟨(R u27 Z518 27),Z4089,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u85 Z1488 85),Z2361,Z3508⟩,⟨(R Z720 u80 80),Z1712,Z2567,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3925,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u56 Z2863 56)⟩,⟨⟨(R Z403 u80 80),(R Z4011 u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1235,(R u36 Z2228 36),(R u63 Z3231 63)⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,Z1527,Z2381,Z3579⟩,⟨Z781,(R u36 Z1771 36),Z2642,Z3787⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3944,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1083 21),Z2046,(R u57 Z2928 57)⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2285 37),Z3328⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,Z1550,Z2412,Z3653⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1841 36),(R u56 (R u36 Z2659 36) 56),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,Z927,(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z293,Z3971,Z293,Z293⟩,(R u21 Z1144 21),Z2138,(R u57 Z2954 57)⟩,⟨⟨Z499,Z4073,Z499,Z499⟩,(R u28 (R u27 Z1403 27) 28),Z2343,Z3447⟩,⟨Z681,(R Z1656 u80 80),(R (R Z2486 u80 80) u108 108),Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3908,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1016,(R u37 Z1969 37),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z343,Z3996,Z343,Z343⟩,(R u56 Z1198 56),(R Z2196 u59 59),(R Z3181 u64 64)⟩,⟨⟨(R u27 Z522 27),Z4094,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1504,Z2367,Z3522⟩,⟨Z745,(R u36 Z1727 36),(R Z2588 u122 122),Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3930,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),Z2009,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4017,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 (R u27 Z1251 27) 57),(R u36 Z2232 36),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z565,Z4127,Z565,Z565⟩,Z1533,Z2387,Z3598⟩,⟨Z787,Z1782,Z2646,Z3817⟩⟩,⟨⟨⟨Z172,Z3950,Z172,Z172⟩,(R u85 Z1105 85),(R (R Z2062 u100 100) u120 120),(R u121 Z2937 121)⟩,⟨⟨Z470,Z4039,Z470,Z470⟩,(R u28 (R u27 Z1342 27) 28),(R u101 Z2311 101),Z3335⟩,⟨⟨(R Z642 u5 5),Z4152,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u63 Z1563 63),Z2421,Z3660⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R u56 (R u36 Z2664 36) 56),Z3860⟩⟩⟩,⟨⟨⟨⟨Z35,Z3886,Z35,Z35⟩,(R u27 Z945 27),(R u101 Z1934 101),(R u56 Z2766 56)⟩,⟨⟨(R Z297 u69 69),(R Z3978 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1159 85),Z2143,(R (R Z3073 u59 59) u64 64)⟩,⟨⟨Z503,Z4081,Z503,Z503⟩,(R u28 Z1420 28),Z2347,Z3467⟩,⟨Z690,(R u37 (R u1 Z1666 1) 37),Z2511,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3915 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,(R u37 Z1974 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R Z349 u69 69),Z4000,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1213,(R Z2219 u108 108),Z3198⟩,⟨⟨(R u27 Z531 27),Z4100,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1513,Z2372,Z3546⟩,⟨(R Z771 u80 80),Z1755,(R Z2593 u122 122),Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1069 85),(R u56 Z2019 56),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z437 65),Z4023,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1288,(R u36 Z2237 36),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,⟨⟨Z593,Z4133,Z593,Z593⟩,Z1539,(R u63 Z2392 63),Z3619⟩,⟨Z791,Z1809,(R u36 Z2650 36),Z3828⟩⟩,⟨⟨⟨Z179,Z3954,Z179,Z179⟩,(R u85 Z1109 85),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R u27 Z1352 27),(R u101 Z2322 101),Z3351⟩,⟨⟨Z648,Z4159,Z648,Z648⟩,(R u63 (R u27 Z1572 27) 63),(R Z2434 u127 127),Z3668⟩,⟨Z896,(R u101 Z1892 101),Z2677,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3875,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z261,Z3962,Z261,Z261⟩,Z1129,(R u121 Z2096 121),(R u57 Z2947 57)⟩,⟨⟨Z489,Z4065,Z489,Z489⟩,(R u28 (R u27 Z1396 27) 28),Z2333,Z3408⟩,⟨(R Z668 u69 69),(R Z1630 u64 64),(R Z2460 u64 64),Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3899,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R u101 Z1939 101),Z2778⟩,⟨⟨(R Z326 u5 5),Z3984,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1170 85),(R (R Z2169 u108 108) u122 122),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,(R u85 Z1475 85),Z2356,Z3500⟩,⟨Z715,(R u101 (R u65 Z1698 65) 101),Z2563,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3921,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1040 u92 92),(R u101 Z1988 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z379,Z4006,Z379,Z379⟩,Z1222,(R u36 Z2225 36),(R Z3207 u122 122)⟩,⟨⟨Z545,Z4118,Z545,Z545⟩,Z1519,Z2378,Z3572⟩,⟨Z778,(R Z1762 u100 100),(R Z2618 u59 59),Z3782⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3941,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1078 21),(R u36 Z2029 36),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z447 65),Z4028,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1319,(R u36 Z2243 36),Z3322⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4142,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,Z1544,(R u63 Z2402 63),Z3645⟩,⟨Z799,(R u36 Z1819 36),Z2656,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,Z924,(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z287,Z3967,Z287,Z287⟩,(R u21 Z1140 21),Z2117,(R u57 Z2951 57)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R u28 (R u27 Z1400 27) 28),Z2340,Z3436⟩,⟨Z674,(R (R Z1653 u80 80) u92 92),Z2475,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3904,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z988 u91 91),Z1958,(R Z2802 u120 120)⟩,⟨⟨Z334,Z3991,Z334,Z334⟩,(R u56 Z1191 56),(R Z2193 u59 59),Z3158⟩,⟨⟨Z519,Z4090,Z519,Z519⟩,Z1496,Z2362,Z3517⟩,⟨(R Z721 u80 80),(R u36 Z1723 36),Z2577,Z3761⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3926,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R Z404 u80 80),(R Z4012 u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u57 (R u27 Z1239 27) 57),Z2229,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R Z559 u91 91),Z4124,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1529,Z2382,Z3583⟩,⟨Z784,(R u36 Z1773 36),Z2643,Z3789⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3946,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1085 21),Z2052,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z463,Z4035,Z463,Z463⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2287 37),Z3330⟩,⟨⟨Z622,Z4148,Z622,Z622⟩,Z1553,Z2413,Z3654⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1842 36),(R u56 Z2660 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,Z929,(R u37 Z1913 37),Z2753⟩,⟨⟨(R Z294 u69 69),Z3972,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1145 21),Z2139,(R u57 Z2955 57)⟩,⟨⟨Z500,Z4074,Z500,Z500⟩,(R u28 (R u27 Z1404 27) 28),Z2344,Z3449⟩,⟨Z683,(R (R Z1657 u80 80) u92 92),(R (R Z2487 u80 80) u108 108),Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3909,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,(R u37 Z1970 37),(R u56 Z2812 56)⟩,⟨⟨Z344,Z3997,Z344,Z344⟩,(R u56 Z1201 56),Z2214,Z3183⟩,⟨⟨(R u27 Z524 27),(R Z4097 u124 124),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1506,Z2368,Z3524⟩,⟨Z747,(R u36 Z1728 36),(R Z2589 u122 122),Z3767⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3931,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1065 85),Z2011,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u1 Z411 1),Z4019,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1268 121),(R u36 Z2234 36),(R u63 (R Z3237 u59 59) 63)⟩,⟨⟨Z566,Z4128,Z566,Z566⟩,Z1536,(R u63 Z2388 63),Z3613⟩,⟨Z788,Z1785,Z2647,Z3823⟩⟩,⟨⟨⟨Z173,Z3951,Z173,Z173⟩,(R u85 Z1106 85),(R (R Z2063 u100 100) u120 120),(R u121 Z2938 121)⟩,⟨⟨Z472,Z4040,Z472,Z472⟩,(R u28 (R u27 Z1346 27) 28),(R u101 Z2313 101),Z3337⟩,⟨⟨(R Z643 u5 5),(R Z4156 u124 124),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u63 (R u27 Z1566 27) 63),Z2426,Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R u56 Z2665 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3895,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z954 27),(R u101 Z1935 101),(R u56 Z2767 56)⟩,⟨⟨(R Z298 u69 69),Z3979,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1166 85),(R (R Z2164 u108 108) u122 122),Z3105⟩,⟨⟨Z504,Z4082,Z504,Z504⟩,Z1447,Z2348,Z3475⟩,⟨Z691,(R u37 (R u1 Z1672 1) 37),(R u121 Z2516 121),Z3737⟩⟩,⟨⟨⟨Z87,Z3916,Z87,Z87⟩,Z1031,Z1983,(R u63 Z2823 63)⟩,⟨⟨Z353,Z4001,Z353,Z353⟩,Z1214,(R Z2220 u108 108),Z3199⟩,⟨⟨(R u27 Z532 27),Z4114,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1514,Z2373,Z3563⟩,⟨(R Z772 u80 80),Z1756,Z2594,Z3775⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3935,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1073 85),(R u36 Z2022 36),(R u57 Z2917 57)⟩,⟨⟨(R u65 Z440 65),Z4024,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1294,(R u36 Z2238 36),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4134,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1540,(R u63 Z2394 63),Z3620⟩,⟨Z792,Z1810,(R u56 Z2652 56),Z3829⟩⟩,⟨⟨⟨Z181,Z3956,Z181,Z181⟩,(R u85 Z1110 85),(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,(R u27 Z1353 27),Z2325,Z3380⟩,⟨⟨Z651,(R Z4165 u124 124),Z651,Z651⟩,Z1582,Z2435,Z3670⟩,⟨Z901,(R u101 Z1894 101),(R (R (R Z2694 u100 100) u120 120) u124 124),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3876,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z262,Z3963,Z262,Z262⟩,(R u21 Z1130 21),(R u121 Z2100 121),(R u57 Z2948 57)⟩,⟨⟨Z491,Z4066,Z491,Z491⟩,(R u28 (R u27 Z1397 27) 28),Z2335,Z3410⟩,⟨(R Z669 u69 69),Z1634,(R Z2461 u64 64),Z3710⟩⟩,⟨⟨⟨Z61,Z3900,Z61,Z61⟩,Z972,(R u101 Z1940 101),Z2796⟩,⟨⟨Z331,Z3987,Z331,Z331⟩,(R u85 Z1171 85),Z2170,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u27 Z515 27),Z4087,(R u27 Z515 27),(R u27 Z515 27)⟩,(R u85 Z1481 85),Z2358,Z3501⟩,⟨(R Z718 u80 80),(R u101 (R u65 Z1703 65) 101),Z2564,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3922,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1041 u92 92),(R u101 Z1995 101),(R u56 Z2860 56)⟩,⟨⟨(R Z400 u80 80),Z4007,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1225,Z2226,(R Z3209 u122 122)⟩,⟨⟨Z547,Z4119,Z547,Z547⟩,Z1520,Z2379,Z3574⟩,⟨Z779,Z1765,(R Z2619 u59 59),Z3783⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3942,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1080 21),(R u56 (R u36 Z2030 36) 56),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4029,Z455,Z455⟩,Z1331,(R u37 Z2278 37),Z3325⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4143,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,Z1545,Z2404,Z3651⟩,⟨Z830,(R u36 Z1822 36),(R u36 Z2657 36),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z288,Z3968,Z288,Z288⟩,(R u21 Z1141 21),Z2122,(R u57 Z2952 57)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,(R u28 (R u27 Z1401 27) 28),Z2341,Z3439⟩,⟨Z675,(R Z1654 u92 92),(R (R Z2483 u80 80) u108 108),Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u37 Z1959 37),(R Z2803 u120 120)⟩,⟨⟨Z335,Z3992,Z335,Z335⟩,(R u56 Z1192 56),(R Z2194 u59 59),(R Z3179 u64 64)⟩,⟨⟨(R u27 Z520 27),Z4092,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1500,Z2365,Z3519⟩,⟨(R Z723 u80 80),(R u36 Z1724 36),Z2583,Z3762⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3927,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1061 85),(R u101 Z1999 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R Z405 u80 80),Z4013,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u57 Z1245 57),Z2230,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z562 u91 91),Z4125,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1530,Z2383,Z3591⟩,⟨Z785,(R u36 Z1774 36),Z2644,Z3791⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3947,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1103 85),(R (R Z2058 u100 100) u120 120),(R u121 Z2935 121)⟩,⟨⟨Z465,Z4036,Z465,Z465⟩,(R Z1339 u122 122),Z2299,Z3331⟩,⟨⟨Z630,Z4149,Z630,Z630⟩,(R u27 Z1559 27),Z2415,Z3656⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1843 36),(R u36 Z2661 36),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,Z932,(R u101 Z1932 101),(R u56 Z2764 56)⟩,⟨⟨(R Z295 u69 69),Z3973,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1156 85),Z2140,(R u57 Z2956 57)⟩,⟨⟨Z501,(R Z4076 u124 124),Z501,Z501⟩,(R u28 Z1410 28),Z2345,Z3458⟩,⟨Z684,(R (R Z1658 u80 80) u92 92),Z2488,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3910,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,(R u37 Z1971 37),(R u56 Z2813 56)⟩,⟨⟨Z346,Z3998,Z346,Z346⟩,(R u56 Z1202 56),(R Z2217 u108 108),(R Z3184 u64 64)⟩,⟨⟨(R u27 Z528 27),(R Z4098 u124 124),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1510,Z2369,Z3525⟩,⟨Z749,Z1729,(R Z2591 u122 122),Z3769⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3932,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u36 Z2016 36),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z429,Z4020,Z429,Z429⟩,(R u121 Z1271 121),Z2235,Z3306⟩,⟨⟨(R u28 Z577 28),(R Z4130 u124 124),(R u28 Z577 28),(R u28 Z577 28)⟩,Z1537,Z2389,Z3614⟩,⟨Z789,Z1791,(R u56 Z2648 56),Z3826⟩⟩,⟨⟨⟨Z175,Z3952,Z175,Z175⟩,(R u85 Z1107 85),Z2064,(R u121 Z2939 121)⟩,⟨⟨Z474,Z4041,Z474,Z474⟩,(R u28 (R u27 Z1347 27) 28),(R u101 Z2317 101),Z3339⟩,⟨⟨Z645,(R Z4157 u124 124),Z645,Z645⟩,(R u63 Z1569 63),(R Z2429 u127 127),Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),(R u56 (R u36 Z2666 36) 56),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z956 27),(R u101 Z1936 101),(R u56 Z2768 56)⟩,⟨⟨Z300,Z3981,Z300,Z300⟩,(R u85 Z1167 85),(R (R Z2166 u108 108) u122 122),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z505,Z4083,Z505,Z505⟩,(R u21 Z1449 21),Z2349,Z3488⟩,⟨Z694,(R u37 (R u1 Z1677 1) 37),Z2541,Z3739⟩⟩,⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R Z1036 u92 92),(R u101 Z1985 101),(R u63 Z2824 63)⟩,⟨⟨Z370,Z4002,Z370,Z370⟩,Z1216,(R Z2221 u108 108),Z3204⟩,⟨⟨Z539,Z4115,Z539,Z539⟩,Z1516,Z2374,Z3566⟩,⟨(R Z773 u80 80),Z1758,Z2601,Z3776⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3937 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u56 (R u36 Z2023 36) 56),(R u57 Z2918 57)⟩,⟨⟨(R u65 Z441 65),Z4025,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u28 Z1302 28),(R u36 Z2240 36),Z3317⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4135,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,Z1541,(R u63 Z2398 63),Z3635⟩,⟨Z793,Z1811,(R u56 (R u36 Z2653 36) 56),Z3830⟩⟩,⟨⟨⟨Z184,(R Z3958 u124 124),Z184,Z184⟩,(R u85 Z1111 85),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,(R u27 Z1358 27),Z2329,Z3390⟩,⟨Z654,Z1587,(R Z2456 u64 64),Z3680⟩,⟨Z903,(R u101 Z1895 101),(R (R (R Z2698 u100 100) u120 120) u124 124),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,Z1905,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z271 u5 5),Z3964,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1131 21),(R u121 Z2102 121),(R u57 Z2949 57)⟩,⟨⟨Z492,Z4068,Z492,Z492⟩,(R u28 (R u27 Z1398 27) 28),Z2336,Z3412⟩,⟨(R Z670 u69 69),Z1641,Z2464,Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3901,(R u65 Z62 65),(R u65 Z62 65)⟩,Z981,(R u101 Z1941 101),Z2797⟩,⟨⟨Z332,Z3988,Z332,Z332⟩,Z1180,Z2181,(R u121 Z3137 121)⟩,⟨⟨Z516,Z4088,Z516,Z516⟩,(R u85 Z1487 85),Z2359,Z3506⟩,⟨(R Z719 u80 80),(R u101 (R u65 Z1704 65) 101),Z2565,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3923,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u101 Z1996 101),(R u56 Z2862 56)⟩,⟨⟨(R Z401 u80 80),Z4008,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1231 u120 120),Z2227,(R Z3210 u122 122)⟩,⟨⟨Z551,(R Z4121 u124 124),Z551,Z551⟩,Z1521,Z2380,Z3577⟩,⟨Z780,(R u36 Z1770 36),Z2641,Z3784⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3943,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1082 21),(R u56 Z2031 56),(R u57 Z2927 57)⟩,⟨⟨Z459,(R Z4031 u124 124),Z459,Z459⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2284 37),Z3327⟩,⟨⟨Z619,(R Z4145 u124 124),Z619,Z619⟩,Z1546,Z2409,Z3652⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1839 36),(R u56 Z2658 56),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,Z926,(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z290,Z3970,Z290,Z290⟩,(R u21 Z1142 21),Z2135,(R u57 Z2953 57)⟩,⟨⟨Z498,Z4072,Z498,Z498⟩,(R u28 (R u27 Z1402 27) 28),Z2342,Z3446⟩,⟨Z677,(R (R Z1655 u80 80) u92 92),(R (R Z2484 u80 80) u108 108),Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3907,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1012,(R u37 Z1960 37),Z2806⟩,⟨⟨Z336,Z3995,Z336,Z336⟩,(R u56 Z1197 56),(R Z2195 u59 59),(R Z3180 u64 64)⟩,⟨⟨Z521,Z4093,Z521,Z521⟩,Z1503,Z2366,Z3521⟩,⟨Z724,(R u36 Z1726 36),Z2586,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u56 Z2882 56)⟩,⟨⟨Z406,Z4014,Z406,Z406⟩,(R u57 (R u27 Z1248 27) 57),(R u36 Z2231 36),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z564 u91 91),Z4126,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1532,(R u63 Z2385 63),Z3594⟩,⟨Z786,(R u36 Z1775 36),Z2645,Z3816⟩⟩,⟨⟨⟨Z162,Z3948,Z162,Z162⟩,(R u85 Z1104 85),(R (R Z2060 u100 100) u120 120),(R u121 Z2936 121)⟩,⟨⟨Z466,Z4037,Z466,Z466⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2304 101),Z3333⟩,⟨⟨(R Z639 u5 5),(R Z4151 u124 124),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u63 (R u27 Z1560 27) 63),Z2417,Z3658⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1844 36),(R u36 Z2663 36),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z936,(R u101 Z1933 101),(R u56 Z2765 56)⟩,⟨⟨(R Z296 u69 69),Z3976,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1157 85),Z2141,(R u121 Z3039 121)⟩,⟨⟨Z502,Z4077,Z502,Z502⟩,(R u28 Z1414 28),Z2346,Z3462⟩,⟨Z687,Z1659,(R u57 Z2490 57),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3913,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1027,(R u37 Z1972 37),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨(R Z348 u69 69),Z3999,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1203,(R Z2218 u108 108),Z3188⟩,⟨⟨(R u27 Z529 27),Z4099,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1512,Z2371,Z3545⟩,⟨Z750,Z1737,(R Z2592 u122 122),Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3933,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1068 85),(R u56 (R u36 Z2017 36) 56),(R u57 Z2915 57)⟩,⟨⟨(R u65 Z434 65),Z4021,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1280 121),Z2236,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨⟨Z587,Z4131,Z587,Z587⟩,Z1538,(R u63 Z2390 63),Z3615⟩,⟨Z790,Z1808,Z2649,Z3827⟩⟩,⟨⟨⟨Z178,Z3953,Z178,Z178⟩,(R u85 Z1108 85),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨Z476,Z4042,Z476,Z476⟩,(R u28 (R u27 Z1349 27) 28),(R u101 Z2320 101),Z3341⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,(R u63 (R u27 Z1571 27) 63),(R Z2432 u127 127),Z3666⟩,⟨Z883,(R u101 Z1891 101),(R u36 Z2667 36),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3897,(R u1 Z43 1),(R u1 Z43 1)⟩,Z959,(R u101 Z1937 101),Z2770⟩,⟨⟨Z305,Z3982,Z305,Z305⟩,(R u85 Z1168 85),(R (R Z2167 u108 108) u122 122),(R u57 Z3111 57)⟩,⟨⟨Z507,Z4084,Z507,Z507⟩,(R u21 Z1462 21),Z2353,Z3491⟩,⟨Z697,(R u37 (R u1 Z1678 1) 37),Z2560,Z3746⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3919,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1037 u92 92),(R u101 Z1986 101),Z2851⟩,⟨⟨Z377,Z4003,Z377,Z377⟩,Z1219,Z2222,(R Z3205 u122 122)⟩,⟨⟨Z542,Z4116,Z542,Z542⟩,Z1517,Z2375,Z3569⟩,⟨(R Z774 u80 80),(R Z1760 u100 100),(R Z2615 u59 59),Z3778⟩⟩,⟨⟨⟨Z139,Z3938,Z139,Z139⟩,Z1076,(R u56 Z2025 56),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z443 65),Z4026,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u28 Z1304 28),(R u36 Z2241 36),Z3318⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4136,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,Z1542,(R u63 Z2399 63),Z3642⟩,⟨Z795,(R Z1813 u100 100),(R u56 Z2654 56),Z3831⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3959,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1112 85),(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨Z486,(R Z4047 u124 124),Z486,Z486⟩,(R (R u27 Z1367 27) u59 59),Z2330,Z3399⟩,⟨Z656,(R (R Z1605 u91 91) u127 127),(R Z2458 u64 64),Z3686⟩,⟨Z904,(R u101 Z1896 101),(R (R (R Z2699 u100 100) u120 120) u124 124),Z3873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

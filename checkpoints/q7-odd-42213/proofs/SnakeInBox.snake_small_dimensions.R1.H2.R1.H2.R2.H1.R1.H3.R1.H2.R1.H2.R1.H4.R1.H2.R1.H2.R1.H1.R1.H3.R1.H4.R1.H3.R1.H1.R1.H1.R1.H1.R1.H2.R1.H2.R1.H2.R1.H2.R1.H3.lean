import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2753262 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 117658213859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338053) (lf 1053962173398220994) (lf 110016382146554406048989228)) (node (node (lf 92919001391241) (lf 126455917625396) (lf 92919001391241) (lf 92919001391241)) (lf 12684992677) (lf 14698569875) (lf 2056379)) (node (lf 117110136316053) (lf 12819308711) (lf 123709890978005) (lf 3424553)) (node (lf 981886983952621714) (lf 12819226783) (lf 1013430876934635680) (lf 3178861))) (node (node (node (lf 2483200005) (lf 125354929586206) (lf 2483200005) (lf 2483200005)) (lf 8412526037914533249156) (lf 15906611405) (lf 1957999)) (node (node (lf 927837190414786694) (lf 16107044931) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 990910679573102740) (lf 16846282975)) (node (lf 10268893331) (lf 101716973658265) (lf 9298167940976811344076) (lf 3277119)) (node (lf 8117414157133615939724) (lf 5704884293) (lf 1062977070777794724) (lf 3449251))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 89464347790445215167578120) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 10403111059) (lf 15772336214) (lf 10403111059) (lf 10403111059)) (lf 7583703057) (lf 14564384981) (lf 3416479)) (node (lf 1261021641035644936) (lf 68723570860085) (lf 123710025162959) (lf 3244363)) (node (lf 122608365592731) (lf 5839118407) (lf 7047274597) (lf 116557896908816))) (node (node (node (lf 22541666164743) (lf 13087604776) (lf 22541666164743) (lf 22541666164743)) (lf 1925293) (lf 62128917192721) (lf 1859795)) (node (node (lf 46732801155093) (lf 131956831289446) (lf 46732801155093) (lf 46732801155093)) (lf 169328817643556) (lf 9224371956933029675162) (lf 3424537)) (node (lf 119309428072601) (lf 139100905906333) (lf 1585320401457348688) (lf 3277151)) (node (lf 123705863905425) (lf 12101532530699875680264) (lf 15638241449) (lf 117657945423896)))) (node (node (node (node (lf 1597573) (lf 10469859356) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 7315529805) (lf 132507057823949)) (node (node (lf 86321394720901) (lf 138550545711156) (lf 86321394720901) (lf 86321394720901)) (lf 15906349229) (lf 186923151433796) (lf 208915598770268)) (node (lf 117110136283269) (lf 12819161239) (lf 121510733455517) (lf 3162411)) (node (lf 10478164998020038557708) (lf 21475344444) (lf 59930162274341) (lf 3211631))) (node (node (node (lf 10000343173) (lf 131951999451166) (lf 10000343173) (lf 10000343173)) (lf 56627600613383) (lf 1695823) (lf 16175194343)) (node (node (lf 114910844559501) (lf 117661971955796) (lf 114910844559501) (lf 114910844559501)) (lf 12819226767) (lf 122610110882003) (lf 16779165918)) (node (lf 118208171548823) (lf 1531963) (lf 1826911) (lf 3506497)) (node (lf 52231030431771) (lf 6778560517) (lf 128108608643271) (lf 3416479))) (node (node (node (lf 9597689991) (lf 15302156388) (lf 9597689991) (lf 9597689991)) (lf 128104447402149) (lf 16040714383) (lf 132507192107241)) (node (node (lf 7748434236364146507923) (lf 126458870415456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 14564384921) (lf 3358983)) (node (lf 153933305790472) (lf 4094009373) (lf 123710025097375) (lf 3178833)) (node (lf 8191075032088930599054) (lf 6912794631) (lf 7047274537) (lf 126453501706256))) (node (node (node (lf 1677795333) (lf 125355600674856) (lf 1677795333) (lf 1677795333)) (lf 1532067) (lf 132505178595473) (lf 843863)) (node (node (lf 83418980840616371454885892) (lf 16912449643) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387141674136010772) (lf 53332555816989) (lf 3391773)) (node (lf 7969822186296669536392) (lf 1135011022429847708) (lf 193520556818512) (lf 3408225)) (node (lf 303139) (lf 876621) (lf 909419) (lf 10201423896)))) (node (node (node (node (lf 1335443) (lf 10603487262) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 7315496973) (lf 132507057627309)) (node (node (lf 112710479126669) (lf 14362894422) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 1531274456545656852) (lf 1711436585126035516)) (node (lf 1237015) (lf 104465954029718) (lf 123709890928797) (lf 3309867)) (node (lf 88521223348365) (lf 1597507) (lf 13134568226422339960868) (lf 3441009))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 11342766215) (lf 5436465167) (lf 16040911055)) (node (node (lf 7674638256168252850316) (lf 14227955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 119311441649815) (lf 137454927200446)) (node (lf 10671546515) (lf 16845873339) (lf 53332690001951) (lf 3342663)) (node (lf 10551960982613777367054) (lf 125908377247941) (lf 131407143297191) (lf 3539325))) (node (node (node (lf 11208351879) (lf 1335403) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 7583965263) (lf 1085498367919587536)) (node (node (lf 46730922074131) (lf 138553498501216) (lf 46730922074131) (lf 46730922074131)) (lf 1482931) (lf 1008925627905638552) (lf 3408145)) (node (lf 119307280507029) (lf 68723570810925) (lf 14967070879) (lf 3473749)) (node (lf 88521357631641) (lf 127007486173319) (lf 7584161833) (lf 86871619387416))) (node (node (node (lf 2751602697) (lf 131952670539816) (lf 2751602697) (lf 2751602697)) (lf 3288703013) (lf 132506252353681) (lf 1900728)) (node (lf 99516339626131) (lf 846777897163571364) (lf 68725987057749) (lf 3522847)) (node (lf 32437673631771) (lf 4228243487) (lf 123710025179297) (lf 3514795)) (node (lf 1466531) (lf 1695949) (lf 2056427) (lf 86871887822876)))) (node (node (node (node (lf 1409359877) (lf 13087522846) (lf 1409359877) (lf 1409359877)) (lf 125906229502117) (lf 14027432077) (lf 139104127393965)) (node (node (lf 87420906365063) (lf 15302418532) (lf 87420906365063) (lf 87420906365063)) (lf 7449468967) (lf 990910679573217476) (lf 139105000063164)) (node (lf 47830836387863) (lf 1515701) (lf 139103053717709) (lf 3424565)) (node (lf 121508719730829) (lf 1630403) (lf 1062977070778040516) (lf 3539313))) (node (node (node (lf 7231862348606289805445) (lf 1597603) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486285992611741450374) (lf 14966989007) (lf 1974385)) (node (node (lf 1812111379) (lf 123159664394326) (lf 1812111379) (lf 1812111379)) (lf 7583703085) (lf 972895731106496662) (lf 3260675)) (node (lf 14429642887) (lf 9224227824150620029082) (lf 12913148743045081579550) (lf 3490121)) (node (lf 122606352326799) (lf 954875284410613892) (lf 1071984270166769830) (lf 10939924496))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 62128917192781) (lf 1085497268139327664)) (node (node (lf 29139004497941) (lf 131956697071716) (lf 29139004497941) (lf 29139004497941)) (lf 1466515) (lf 14832853203) (lf 3277077)) (node (lf 119307280507017) (lf 139100906021021) (lf 14966972575) (lf 3408215)) (node (lf 123705863954577) (lf 5436399685) (lf 16175145191) (lf 98966247473176))) (node (node (node (lf 92919001325703) (lf 116560312827956) (lf 92919001325703) (lf 92919001325703)) (lf 7315234829) (lf 14698586323) (lf 2072827)) (node (lf 99516339658901) (lf 846777897163456660) (lf 68725987057693) (lf 3227943)) (node (lf 120407194837147) (lf 12819325087) (lf 1013431976714764496) (lf 3457381)) (node (lf 55528357437477) (lf 1794255) (lf 68727060930637) (lf 98966515908636))))) (node (node (node (node (node (lf 1106053) (lf 123155772080156) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 1679437) (lf 110016824881924623630434348)) (node (node (lf 756683911430455428) (lf 12080472116) (lf 756683911430455428) (lf 756683911430455428)) (lf 11611185293) (lf 8043744303020015894674) (lf 16846119099)) (node (lf 99516339626117) (lf 12819308695) (lf 139103322218715) (lf 3457321)) (node (lf 1286173) (lf 4228358193) (lf 15504023779) (lf 3244397))) (node (node (node (lf 4630683653) (lf 126454441230366) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 14832738445) (lf 62129856897103)) (node (node (lf 927837191354310790) (lf 16107724912) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819226791) (lf 1761367) (lf 16846282943)) (node (lf 118207768879251) (lf 12416622761) (lf 8265136760400524181660) (lf 3408193)) (node (lf 8117414155484147122316) (lf 6778626117) (lf 1892455) (lf 3187075))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 10920940888539839889416) (lf 13893165199) (lf 13577312605488510795824)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (lf 97318524493969) (lf 119311441764505) (lf 3449251)) (node (lf 1261021641035644936) (lf 4094074925) (lf 15101321431) (lf 3260747)) (node (lf 105014031999119) (lf 6912860231) (lf 57731273498665) (lf 117657408552976))) (node (node (node (lf 1677795335) (lf 116559507521576) (lf 1677795335) (lf 1677795335)) (lf 1433763) (lf 101553901350691461298487312) (lf 1859763)) (node (node (lf 29139004465157) (lf 138553901154406) (lf 29139004465157) (lf 29139004465157)) (lf 169328817643540) (lf 1810525) (lf 3473689)) (node (lf 6789122479188201341064) (lf 851282596235411612) (lf 1585320401457348688) (lf 3293535)) (node (lf 1008894837821505688) (lf 1477237857080344584) (lf 16175145129) (lf 123155503644696)))) (node (node (node (node (lf 1204359) (lf 15771861020) (lf 1204359) (lf 1204359)) (lf 88255274414894044026257412) (lf 6241755205) (lf 132507057823917)) (node (node (lf 95117487743109) (lf 14227767363) (lf 95117487743109) (lf 95117487743109)) (lf 15906218125) (lf 186923151433748) (lf 208915598770236)) (node (lf 6641530511650192507012) (lf 104465954128038) (lf 139103053766813) (lf 3195179)) (node (lf 86322065875085) (lf 175926021685296) (lf 1603340847951945796) (lf 3285391))) (node (node (node (lf 11074084997) (lf 138549069316126) (lf 11074084997) (lf 11074084997)) (lf 10847144907794593103878) (lf 5436465223) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 123159530176596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040583343) (lf 119311441748167) (lf 16779165886)) (node (lf 10268893319) (lf 12819341499) (lf 53332690034775) (lf 3522881)) (node (lf 52231030431767) (lf 55531042086981) (lf 131407277777095) (lf 3441021))) (node (node (node (lf 10134560903) (lf 15435874339) (lf 10134560903) (lf 10134560903)) (lf 6789194545579406164104) (lf 8781650092566125265038) (lf 132507192074449)) (node (node (lf 1220629) (lf 15033262176) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 15101272277) (lf 3383707)) (node (lf 153933305774088) (lf 8389107757) (lf 15101321375) (lf 3211601)) (node (lf 8191210140627843104918) (lf 98531217821735768159698950) (lf 7584161893) (lf 131951059927056))) (node (node (node (lf 2751537157) (lf 126455112319016) (lf 2751537157) (lf 2751537157)) (lf 1925307) (lf 132506252353741) (lf 25099550806)) (node (node (lf 86321931657363) (lf 16913358972) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447589) (lf 68725718605909) (lf 3490077)) (node (lf 7969822190145161576584) (lf 1135011022027194524) (lf 193520556802128) (lf 3440993)) (node (lf 319523) (lf 876623) (lf 1941739) (lf 15771828248)))) (node (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (lf 99517145063557) (lf 14027432133) (lf 139104127590605)) (node (node (lf 112711552868493) (lf 15033172035) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 119311307530389) (lf 139105067049149)) (node (lf 17044108140563) (lf 104465551376534) (lf 139103322218701) (lf 3326251)) (node (lf 103914654638229) (lf 565315) (lf 130307766132933) (lf 3457393))) (node (node (node (lf 11074183301) (lf 12080930868) (lf 11074183301) (lf 11074183301)) (lf 15503532199) (lf 6375989319) (lf 16040911023)) (node (node (lf 7674638256168252850312) (lf 15772319828) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288719401) (lf 118211661586583) (lf 3195139)) (node (lf 14429642899) (lf 12819325107) (lf 53332689936415) (lf 3408201)) (node (lf 88521357615255) (lf 117111747289221) (lf 1071984270166999238) (lf 3383707))) (node (node (node (lf 13355835527) (lf 1925283) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034107016) (lf 62128917192783) (lf 1085498367919587504)) (node (node (lf 29139004465171) (lf 126459138850916) (lf 29139004465171) (lf 29139004465171)) (lf 12550840499) (lf 6376104027) (lf 3457297)) (node (lf 88520954929289) (lf 68723570810909) (lf 14967038159) (lf 3490133)) (node (lf 88521357631633) (lf 127008023044231) (lf 132506789404901) (lf 10200834072))) (node (node (node (lf 2751668233) (lf 138549740404776) (lf 2751668233) (lf 2751668233)) (lf 4094042157) (lf 1080987069898670284) (lf 1769656)) (node (lf 117108525670547) (lf 846777897163571348) (lf 53332555767837) (lf 3227941)) (node (lf 50029859676187) (lf 1432179320012783646) (lf 123710025113761) (lf 3539297)) (node (lf 1859747) (lf 1679555) (lf 1941613) (lf 10469269532)))) (node (node (node (node (lf 2483101701) (lf 116558836432926) (lf 2483101701) (lf 2483101701)) (lf 125906229436549) (lf 14832738501) (lf 8855504637150434525356)) (node (node (lf 96217938927759) (lf 15435874371) (lf 96217938927759) (lf 96217938927759)) (lf 4228243471) (lf 990910679573217428) (lf 139104999932092)) (node (lf 47830433718279) (lf 12416524441) (lf 121510330736797) (lf 3473717)) (node (lf 6936696433977169445004) (lf 1728707) (lf 1062977070778040484) (lf 3252619))) (node (node (node (lf 1105927) (lf 14227767331) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 16040730831) (lf 62129722695729)) (node (node (lf 1234000593027235859) (lf 125358687682646) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 3288670225) (lf 999917878962077846) (lf 3293443)) (node (lf 7895918115861830975622) (lf 1548349) (lf 123710025195735) (lf 3539273)) (node (lf 122608365609119) (lf 1026932878448541828) (lf 1071983720075411622) (lf 92368640737296))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 7584096337) (lf 2056419)) (node (node (lf 46731190542357) (lf 138553766936676) (lf 46731190542357) (lf 46731190542357)) (lf 12550824083) (lf 16846135515) (lf 3277079)) (node (lf 101715631349909) (lf 103915996946589) (lf 8265145767599913156766) (lf 3178845)) (node (lf 88521223381137) (lf 7047012421) (lf 15638257833) (lf 10201096216))) (node (node (node (lf 84122371432581) (lf 117659824472116) (lf 84122371432581) (lf 84122371432581)) (lf 11879686309) (lf 14295916691) (lf 16980599003)) (node (lf 117108525703317) (lf 12819308723) (lf 68725718556749) (lf 3260711)) (node (lf 102814874558611) (lf 12819226783) (lf 1013431976714764448) (lf 3506533)) (node (lf 29139809902597) (lf 1925327) (lf 68727060930605) (lf 10469531676))))) (node (node (node (node (node (lf 1204357) (lf 125354795368476) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 5436448837) (lf 110016824868412175078228012)) (node (node (lf 756688309476966532) (lf 15772057652) (lf 756688309476966532) (lf 756688309476966532)) (lf 15906218149) (lf 1744981) (lf 2072701)) (node (lf 117108525670533) (lf 12416508055) (lf 123709890977949) (lf 3506473)) (node (lf 51131384569877) (lf 175926021685296) (lf 8634112179769926238370) (lf 3309933))) (node (node (node (lf 4630814725) (lf 10604077086) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 15906480269) (lf 62129856897071)) (node (node (lf 10035389090457605750792) (lf 16912449603) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 11745419407) (lf 52232641372183) (lf 16846151871)) (node (lf 87421443301511) (lf 12416622745) (lf 9298167940976811278492) (lf 3440961)) (node (lf 8117414157133615890572) (lf 6778691653) (lf 61029808136231) (lf 3219847))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 10920940892388331929608) (lf 16040845519) (lf 13577312605488242360368)) (node (node (lf 14161207443) (lf 138552827412566) (lf 14161207443) (lf 14161207443)) (lf 132503030849681) (lf 15101272279) (lf 3514795)) (node (lf 153933305790484) (lf 4094074909) (lf 123710025162911) (lf 3293515)) (node (lf 122606218043535) (lf 6912925767) (lf 7584161895) (lf 123154966773776))) (node (node (node (lf 2751537159) (lf 117659019165736) (lf 2751537159) (lf 2751537159)) (lf 1532079) (lf 132506252353743) (lf 1728691)) (node (node (lf 46732801187861) (lf 16107044971) (lf 46732801187861) (lf 46732801187861)) (lf 169328347742228) (lf 53332555817045) (lf 3490073)) (node (lf 7969714099905612644488) (lf 1135011022429913260) (lf 193520556818524) (lf 3318163)) (node (lf 1008894837821505680) (lf 1477237857751449608) (lf 1080992019110461608) (lf 125354526933016)))) (node (node (node (node (lf 1335431) (lf 131951865233436) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 7315497029) (lf 139104396091597)) (node (node (lf 112709673787525) (lf 14228676692) (lf 112709673787525) (lf 112709673787525)) (lf 8707709976289488437388) (lf 186922681532436) (lf 208915598639164)) (node (lf 7822122132367603810436) (lf 104465954128022) (lf 123709890928845) (lf 3244331)) (node (lf 103914386186381) (lf 21475344432) (lf 1603340847951945764) (lf 3309935))) (node (node (node (lf 13221568645) (lf 11274616867) (lf 13221568645) (lf 13221568645)) (lf 11745435815) (lf 6376005711) (lf 16175194319)) (node (node (lf 7674566190327676371080) (lf 125358553464916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452239) (lf 122610110881991) (lf 16779034814)) (node (lf 118207768879239) (lf 12685107379) (lf 53332690034719) (lf 3547567)) (node (lf 52231030431759) (lf 55531042021381) (lf 131407277777063) (lf 3473789))) (node (node (node (lf 11208302727) (lf 15436374118) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123428) (lf 1712209) (lf 132507192074417)) (node (node (lf 15944596496403) (lf 15772418144) (lf 15944596496403) (lf 15944596496403)) (lf 797232803100295312) (lf 14564368537) (lf 3178765)) (node (lf 88520954929301) (lf 8389107741) (lf 14967070935) (lf 3391829)) (node (lf 8191210140627843104910) (lf 127008023109831) (lf 62129454227497) (lf 138548129792016))) (node (node (node (lf 22541666230281) (lf 11275165736) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064430754) (lf 123709085556881) (lf 15638143161)) (node (node (lf 99516071190675) (lf 138554572243056) (lf 99516071190675) (lf 99516071190675)) (lf 103916265447573) (lf 51133398294557) (lf 3522845)) (node (lf 7969822190145161560200) (lf 1564735) (lf 123710025212121) (lf 3473761)) (node (lf 1351843) (lf 876635) (lf 1958123) (lf 131951596797976)))) (node (node (node (node (lf 873787397950718084) (lf 92369580261406) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229469349) (lf 14832771277) (lf 139104127590573)) (node (node (lf 918828891648401540) (lf 15033983072) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719375) (lf 121510330785989) (lf 139104127525053)) (node (lf 47830433718291) (lf 12416622761) (lf 123709890863261) (lf 3375413)) (node (lf 121508719763613) (lf 581699) (lf 130307766132901) (lf 3482023))) (node (node (node (lf 13221666949) (lf 1597475) (lf 13221666949) (lf 13221666949)) (lf 15503581351) (lf 7449862223) (lf 16040714415)) (node (node (lf 7674638256168252833928) (lf 131955623329876) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703087) (lf 999917878962176198) (lf 3227907)) (node (lf 10671546503) (lf 12819325083) (lf 52232909938719) (lf 3424585)) (node (lf 105014166282391) (lf 125907840311429) (lf 1071984270166999206) (lf 83572547584016))) (node (node (node (lf 11208417415) (lf 16107044899) (lf 11208417415) (lf 11208417415)) (lf 876589) (lf 6510223437) (lf 1085498367919390896)) (node (node (lf 46732801122323) (lf 15301697636) (lf 46732801122323) (lf 46732801122323)) (lf 12148170899) (lf 6241869851) (lf 3358995)) (node (lf 101715631349911) (lf 103916399665309) (lf 122609976598687) (lf 3539285)) (node (lf 123705863954589) (lf 963883583311200390) (lf 15638257893) (lf 10939990040))) (node (node (node (lf 84122371432583) (lf 12080144436) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 1080978823360118928) (lf 15571026104)) (node (lf 117110136283283) (lf 828761849185206420) (lf 68725987057741) (lf 3309861)) (node (lf 87421711769747) (lf 12819325087) (lf 123709890961617) (lf 3391845)) (node (lf 1351717) (lf 1794253) (lf 68727060930661) (lf 10940022812)))) (node (node (node (node (lf 4630585349) (lf 117658348077086) (lf 4630585349) (lf 4630585349)) (lf 6641602578041397330052) (lf 15906480325) (lf 9298240007368015970476)) (node (node (lf 113810124972175) (lf 15436636262) (lf 113810124972175) (lf 113810124972175)) (lf 12819243183) (lf 972894631594852500) (lf 1139548160517701820)) (node (lf 10256777031044682629126) (lf 1515689) (lf 139103053717661) (lf 3506485)) (node (lf 8117288054694580748428) (lf 1859779) (lf 1044961022799544484) (lf 3277175))) (node (node (node (lf 2617319431) (lf 14228414548) (lf 2617319431) (lf 2617319431)) (lf 10920688686960707141640) (lf 14027448463) (lf 62129722499121)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 7583703081) (lf 999917328870719638) (lf 3326211)) (node (lf 1253401) (lf 4094124085) (lf 15101321435) (lf 3162443)) (node (lf 105014032031895) (lf 1026937276495052932) (lf 1908841) (lf 98965710602256))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 6510223377) (lf 2056403)) (node (node (lf 29138736029701) (lf 15435915366) (lf 29138736029701) (lf 29138736029701)) (lf 1482805) (lf 14967070931) (lf 3375385)) (node (lf 119307817394325) (lf 139100905971885) (lf 1843297) (lf 3277149)) (node (lf 123705863938201) (lf 5436399625) (lf 16175145189) (lf 13087473688))) (node (node (node (lf 92918464454789) (lf 123157382692916) (lf 92918464454789) (lf 92918464454789)) (lf 12685025453) (lf 14698602707) (lf 16980598971)) (node (lf 99516071190661) (lf 12416606375) (lf 68725718556701) (lf 3309863)) (node (lf 120407060603027) (lf 1564847) (lf 1013431976714698912) (lf 3539301)) (node (lf 55528894308389) (lf 1794243) (lf 68726792429645) (lf 13087506460))))) (node (node (node (node (node (lf 1335429) (lf 126454307012636) (lf 1335429) (lf 1335429)) (lf 88253503491431971867082756) (lf 6241787981) (lf 139104396091621)) (node (node (lf 9887797121270329483268) (lf 131953475846196) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12684992653) (lf 51132995510293) (lf 68726792364093)) (node (lf 117110136348821) (lf 12013854871) (lf 139103053766869) (lf 3522857)) (node (lf 10478164998020038606868) (lf 175926021685296) (lf 1876069) (lf 3342701))) (node (node (node (lf 9463472261) (lf 15771877406) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 8707854109071898083468) (lf 13503516619794991923246)) (node (node (lf 114908697043081) (lf 16913031292) (lf 114908697043081) (lf 114908697043081)) (lf 16040452263) (lf 1540282755446259734) (lf 16040845503)) (node (lf 10671562903) (lf 12416524441) (lf 9298154428528259072156) (lf 3473729)) (node (lf 1302559) (lf 5704818693) (lf 13208364209916567142438) (lf 3391869))) (node (node (node (lf 79187223900077411688054791) (lf 15301640227) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10920940892388331913224) (lf 14966972559) (lf 13577312604388730732592)) (node (node (lf 14161240211) (lf 125359358771296) (lf 14161240211) (lf 14161240211)) (lf 97318390276241) (lf 123709622509721) (lf 3547567)) (node (lf 1261021641035644936) (lf 8389107765) (lf 15101321423) (lf 3342667)) (node (lf 7010483411371519295630) (lf 5839052807) (lf 62129454243881) (lf 125353990062096))) (node (node (node (lf 22541666164741) (lf 123156577386536) (lf 22541666164741) (lf 22541666164741)) (lf 1925295) (lf 123709085573265) (lf 137454121795762)) (node (node (lf 46732801122309) (lf 16108052592) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136010772) (lf 68725987057755) (lf 3522841)) (node (lf 7969822190145161576596) (lf 1135011022429913244) (lf 1585320401457348688) (lf 3375457)) (node (lf 1335331) (lf 1477237857751433224) (lf 893035) (lf 126454038577176)))) (node (node (node (node (lf 1597575) (lf 138548935098396) (lf 1597575) (lf 1597575)) (lf 95119098552453) (lf 7315628109) (lf 139104396091565)) (node (node (lf 95118293082253) (lf 14362001475) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 1531274456545656852) (lf 1711436585126035516)) (node (lf 7822230218758660702340) (lf 101167016493206) (lf 139103322218709) (lf 3260715)) (node (lf 121506572230797) (lf 21475328048) (lf 1603338648727093284) (lf 3408241))) (node (node (node (lf 11074117765) (lf 11275624488) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 7449747535) (lf 16175194287)) (node (node (lf 7674638247921714299016) (lf 126458065109076) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8781505959783715618958) (lf 122610110881943) (lf 15973728446)) (node (lf 14429659287) (lf 12685107355) (lf 53332690001999) (lf 3227973)) (node (lf 10551960982613777399830) (lf 97926681115943859833552900) (lf 128108608413863) (lf 3506557))) (node (node (node (lf 13355786375) (lf 1925155) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 6510223439) (lf 132507057856721)) (node (node (lf 29138736029715) (lf 131956428636256) (lf 29138736029715) (lf 29138736029715)) (lf 1080961229026328744) (lf 15101272217) (lf 3293453)) (node (lf 84122774184073) (lf 33538661785629) (lf 122610245099679) (lf 3424597)) (node (lf 8191210140627843072142) (lf 118211393151111) (lf 7047258153) (lf 85772107743256))) (node (node (node (lf 1677860873) (lf 15771959336) (lf 1677860873) (lf 1677860873)) (lf 1417261) (lf 132505178579089) (lf 1900760)) (node (lf 117108257235091) (lf 103915996881045) (lf 53332555767885) (lf 3359007)) (node (lf 17044376608787) (lf 4228341791) (lf 123710025179345) (lf 3490145)) (node (lf 1368227) (lf 12175328519692063703106) (lf 1925347) (lf 138548666662936)))) (node (node (node (node (lf 1089541) (lf 98966650126366) (lf 1089541) (lf 1089541)) (lf 125905424130181) (lf 15906513101) (lf 130307497500845)) (node (node (lf 918828892453707908) (lf 15301640259) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243495) (lf 121510599237829) (lf 139105000063196)) (node (lf 17044108140551) (lf 12416622745) (lf 139103322218653) (lf 3391797)) (node (lf 103914386137229) (lf 1614019) (lf 128108474179749) (lf 3506545))) (node (node (node (lf 13221798021) (lf 1335363) (lf 13221798021) (lf 13221798021)) (lf 15503515783) (lf 14027448519) (lf 8855513644349823500462)) (node (node (lf 1543675923) (lf 138552693194836) (lf 1543675923) (lf 1543675923)) (lf 3288703017) (lf 999917878962176150) (lf 3252619)) (node (lf 14429708439) (lf 16845856923) (lf 12913153249393756520526) (lf 3457353)) (node (lf 122606352326807) (lf 125908377182341) (lf 1044962122311188646) (lf 86871082516496))) (node (node (node (lf 13355901063) (lf 16107462768) (lf 13355901063) (lf 13355901063)) (lf 876591) (lf 7583965261) (lf 1085498367650955440)) (node (node (lf 15944596496389) (lf 15772450916) (lf 15944596496389) (lf 15944596496389)) (lf 1532083) (lf 14967087323) (lf 3391763)) (node (lf 119307817394327) (lf 139100906021045) (lf 14967038111) (lf 3359063)) (node (lf 88521357598865) (lf 1035941177349128326) (lf 128108608659625) (lf 92369177608216))) (node (node (node (lf 92918464454791) (lf 13087703092) (lf 92918464454791) (lf 92918464454791)) (lf 7315234853) (lf 14430150867) (lf 15571026104)) (node (lf 86321931657349) (lf 846776247694688404) (lf 53332555702301) (lf 3211559)) (node (lf 102815008792731) (lf 1564859) (lf 123709890961569) (lf 3424613)) (node (lf 29140078370853) (lf 1695939) (lf 62129722662989) (lf 92369446043676)))) (node (node (node (node (lf 2483134469) (lf 123155906297886) (lf 2483134469) (lf 2483134469)) (lf 8412490009117514285188) (lf 13758931085) (lf 9298226494919463764140)) (node (node (lf 113811198828687) (lf 1597547) (lf 113811198828687) (lf 113811198828687)) (lf 11879702671) (lf 990909030104334484) (lf 139104060407996)) (node (lf 87421443301523) (lf 1515673) (lf 139103053652125) (lf 3522869)) (node (lf 8117414157133615939732) (lf 1613893) (lf 1062975421309026468) (lf 3309943))) (node (node (node (lf 2617368583) (lf 14362001443) (lf 2617368583) (lf 2617368583)) (lf 10920940892388331929636) (lf 14966972615) (lf 13577312605488510992464)) (node (node (lf 14161191059) (lf 14362173526) (lf 14161191059) (lf 14161191059)) (lf 62125695639569) (lf 123709622509781) (lf 3350935)) (node (lf 13745439023113) (lf 8389107771) (lf 123710025195679) (lf 3195211)) (node (lf 122606218076311) (lf 1630279) (lf 62129454243941) (lf 13087408144))) (node (node (node (lf 13745036271623) (lf 11274838056) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 7583965201) (lf 2056371)) (node (node (lf 46730922074117) (lf 15772467302) (lf 46730922074117) (lf 46730922074117)) (lf 33538661720085) (lf 14698569883) (lf 3408153)) (node (lf 119307280490633) (lf 139100905971869) (lf 53332690051153) (lf 3211615)) (node (lf 123705863938193) (lf 1477237857751449668) (lf 132506789388457) (lf 116558433779736))) (node (node (node (lf 92919001325701) (lf 125356405981236) (lf 92919001325701) (lf 92919001325701)) (lf 15906250925) (lf 14430134419) (lf 2056411)) (node (lf 117108257235077) (lf 12416606359) (lf 105181121531399715726917660) (lf 3408169)) (node (lf 837756402579759250) (lf 1564831) (lf 1013431976446263456) (lf 3408231)) (node (lf 55528088969221) (lf 1925339) (lf 68726792429613) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b84477c7a10ed5 0xc32479c56511e3 0x1eac34448f585a2 0x16443bb88f78d86) (w 0x23e62fa83a50b96 0x1e3c3bac7a90ee9 0x1b2c3ab84a691f7 0x14c4365c1490dba)) (q (w 0x25620f809491fb 0xb8a47fc531094d 0x154c25a490181c2 0x24163d987569207) (w 0x1da4483c7a90f4d 0x242e2b286891213 0x602486c65d0d51 0x243e0ce81a5065e))) (q (q (w 0x244634b865d0935 0x66a489c6790d2d 0x1e3a48ac17501e2 0x18fc3448917920e) (w 0x23fe08c88fe9233 0x222237dc78b0df5 0x181c43f491b9226 0x1ba248ec8871112)) (q (w 0x1ea439146e98f52 0x24863d2873e923f 0x1d9a491c6790d35 0x1e8438c47678f66) (w 0x24961bf83108e33 0x1d32493c37f0619 0x24ae3b489298f52 0x1d5a496c6070b31)))) (q (q (q (w 0x8cc2db47578ece 0x24be3b8876e8ecf 0x24ce2b489318e52 0x247c38b49358716) (w 0x24e64978566926f 0x24ee360871705c9 0x1da249ec7a10e9d 0x1ca41c6493f8f52)) (q (w 0x250e33c86989283 0x9b24a2c1d1038d 0x4043ff4947841a 0x17cc34e49498ff2) (w 0x181c34f494b89c6 0x1bae36286ea929b 0xfbc38887650e89 0x8c4187494f84b2))) (q (q (w 0x254e16a82f292a3 0x83417c495581ea 0x96435f871292af 0x256611883108e27) (w 0xc324adc7690ad5 0xd7c34d495d85b2 0x25861b6838c92bf 0x21e24b1c1d102c9)) (q (w 0x25264a480f901f6 0xbca4b2c51d0935 0x24c41c6496785a2 0x9ec13649698ad2) (w 0x25b63d4871692d7 0x25be28f860d0d3d 0x1d4c4b8c7710e39 0x25d624682e512e7))))) (q (q (q (q (w 0x25de3bc87950ea1 0xbca4bcc92b0ad5 0x8b4188497b86be 0xdde1bb826c92fb) (w 0x25fe360874d0919 0x12424c0c937071d 0x1dc43a9498392f2 0x261e27887ee930b)) (q (w 0x26260f681ef049d 0x15e24c5c665061d 0x138c34d498d8a26 0x1c463888258931f) (w 0x257a4c8c32710cd 0x5f427049938a2e 0x206400a417d8902 0x7c418744819026))) (q (q (w 0xb444bd481983de 0x1c6638c87aa92f7 0x265e346899585c6 0x1e843d5499986a6) (w 0xba438c868c9337 0xaf44c082e88e33 0x13e4346499d83fa 0x268649b82e2933f)) (q (w 0x1f624d1c78f0c8d 0x1f7a4d2c31f0632 0x247c3d349a7863e 0x1bfa4d4c389123f) (w 0x8fc38b89ab8f52 0x7f415e85cd05c2 0x26be07b816c935b 0x26c638087a10e49)))) (q (q (q (w 0x26ce15e823f071e 0x67a4dac9a1071d 0x138c24c49b78302 0x26ee1a6838e9373) (w 0x1cd24dec3190ce9 0x27063b589bf8f42 0x27162b489c387ca 0x1ed24e3c6790d51)) (q (w 0x1e6c35a49c980e2 0x2736000870d1397 0x16642ce82850c39 0x9fc1428252939f) (w 0xd7413649d18c3a 0x27563d0870093a7 0xbcc1abc35713a5 0x44e5874093a7))) (q (q (w 0x24bc2b449cb87de 0x1b043d3868c93af 0x276e484868c93b3 0x251c17a49dd8ad6) (w 0x277e1db89ce928f 0xbd24f0c34705c1 0xd1c34649e385a2 0x1d3c36187ab13cb)) (q (w 0x9b24f3c3a50912 0x163a1acc35906c2 0x1afc35e49e983fa 0x1b343d1873c8d7b) (w 0x1d3424446bf87de 0x27ae39986cd8d82 0xbcc1ba828104d9 0x27b616888f505ea)))))) (q (q (q (q (q (w 0xbcc08180f10029 0x1f644d287cf05a2 0x27be19d8347069a 0x254a4f8c2d70ccd) (w 0x7f411f495381e2 0xb5c13649f38b9a 0x25ee081897a93eb 0x122a4fbc67b0ccd)) (q (w 0x1c5a4fcc4f301ca 0x24242b5493f927e 0x1b0c3a7848893f7 0x27f634686c38f56) (w 0x27fe0fe85cf0b1d 0x1abc21f84ad07a9 0x16c402c83990602 0x28062d786710cde))) (q (q (w 0x1594501c9310711 0x281e1a38900940b 0x281a504c92b0ac9 0x281e3a986c50e3a) (w 0x282e07084f10916 0x13c424584f11411 0x28361a382e29413 0x122c3a986c50e3a)) (q (w 0x24fc17146c581c2 0x26a64d4868c927f 0xb8c507c9370711 0x284e22d856a9423) (w 0x1e9c3608a158ed2 0x285e4ed85648f4f 0x9fc3284a19868e 0x12b4337427f8cae)))) (q (q (q (w 0x19ba50dc6a9095b 0x1a041364a1d8982 0x288648f868a943f 0x912511c347071e) (w 0x46447e4a25857a 0x1ce63b8873891fb 0x1b1c3734a278e0a 0x288a514c14b0dcf)) (q (w 0x522515c2bd0bea 0xe942444a2d8222 0x28c606d87f8945f 0x1a24248893d0f55) (w 0x1ebc4c2848a9467 0x251bc68d146b 0x265a35ac6b70d6a 0x26ac3a646b7868e))) (q (q (w 0x23ce479814a9357 0xf8a51cc0730295 0x1b7c0a54a3b8b9e 0x173c4f583e2947b) (w 0x1cc51d49eb80e6 0x28fe1d2887e9477 0x1a22520c1110289 0xac41c6440d881a)) (q (w 0x291616882f09487 0x1c1a380c8ef0e01 0x8bc13647078d8e 0x116c2e883e4845f) (w 0xb92523c07311df 0x1b1c38f4a4981c2 0x27364e682588e3f 0x278a525c2191489))))) (q (q (q (q (w 0x27042b54a4d8632 0x7d41cf859c949f 0x294e362885c94a3 0x1d36360874d0915) (w 0x295e2b58a558ed2 0x96252cc45b07bd 0x116c52b470d8e1a 0x1d3e47b874e94b7)) (q (w 0xf8a47bca350d11 0x173c46c4a3580e6 0x1d063a083ee94bb 0xd561ad835504d9) (w 0x251a52fc91f0d21 0x251e2f8865f0662 0x1db43c9c7950f25 0x298e2b5864714c3))) (q (q (w 0x15ac532c9c107bd 0xe942e583de94cf 0x29ae4bf873294d3 0x19fc2a8817909c1) (w 0x29ae0708a6a94db 0x260a537c3a50919 0x1ea436f4a7188b6 0x1dd43994a738e2e)) (q (w 0x29de15e89f294eb 0x24ee0a5893b0dbd 0x1e6253cc7750dfd 0x1b1e39586470d8e) (w 0x21253dc03305e5 0xa041794a7d8056 0x1cde3ca873694ff 0x3845184a818dc6)))) (q (q (q (w 0x2a0e540814a9463 0x2912542c0890349 0x1bc3dd4a878632 0x2a0c4774a8980e6) (w 0x23c42b54a8380e6 0x23d2546c14b1517 0x18542cd4a8f8632 0x16741cf848c9523)) (q (w 0x2a5649486de9527 0x13bc2444a97891a 0x24ee0fe893a9533 0x52c54dc74d0dbd) (w 0x2a7e0628666953b 0x1b8c381c7950e05 0x287e2f88a1e9543 0x512551c9d90e45))) (q (q (w 0x2922552c48b152a 0x1e843704aa783d2 0x514554c7250dc3 0x512556c38d1557) (w 0x2ac60888aaf8196 0x1aaa559c74d0e45 0x13443374ab58cf2 0xf561cc83d4956f)) (q (w 0x126a55cc0690295 0x12da55dc0cb09c6 0x1c5c1714abd88ee 0x24fc2b446c18d82) (w 0x7bc16889d28e2f 0x2afe554814893a7 0x2772560c9b10479 0xd1c3454ac388b6))))))) (q (q (q (q (q (q (w 0x2b1e06e814a958b 0x2b260fe85cf0485 0xb8a565c175033d 0x2b36372897192e2) (w 0x1cc3654acf828a 0x129c3ab856895a3 0x2a0654081488eaf 0x199a569c3b70941)) (q (w 0x32256ac47b05b2 0x1dca56bc0f302ea 0x2b660658a299452 0x15aa56dc71d05c5) (w 0x116c3ab4add9262 0x2b86279880e95bf 0x2b8e3b8877b0b21 0x19d2572c07b0159))) (q (q (w 0x5e40cf4ae7899a 0x13cc4bc89f895d3 0xd4c072899695d7 0x283e50782e095db) (w 0x2b9a577c5f50d11 0x1dbc2b54af1864e 0x1d4a579c77108ba 0xd1c561497192e2)) (q (w 0xfbc490875e95eb 0x224572475f8a72 0xcbe19783649243 0x2baa050c2a50141) (w 0x13c4561436588b6 0x1dc4394838e95ef 0xe3a57cc56b0ede 0x116c2b44afb8576)))) (q (q (q (w 0xe3c39487710ede 0x2b9a3b7c2bd0a62 0xd1c4d64afd863e 0x2c0618f867495ff) (w 0xc9433a4b038992 0x2c1e09e89a4960b 0xdaa584c28106d1 0x19c21b3c36704be)) (q (w 0x281c246436b863e 0xd1c4ca868a940f 0x2c362fa8b0b81c2 0x19c2503c0e1140d) (w 0x10742cd4b0f8632 0x1b0c3484b118b3a 0x2aac1c74b13874a 0x2c5623b849c9557))) (q (q (w 0x1222576c4fd15d9 0x17d43a7c3a50e9e 0x28ca58cc4fd162f 0x36c27e85f5074a) (w 0x2c6e2fa868a9467 0x2c763d087770b15 0x49c1864b1f8f56 0x13f451b4b21863e)) (q (w 0x195c20b8652946f 0x2c9626086749647 0x52a152c2a50145 0x1cc2e882451542) (w 0x2ca60398244964f 0x3409d4b2b8ba2 0x13f42454b2d8022 0x2cc62628672965f))))) (q (q (q (q (w 0x253a04fc09f0399 0x50a0b8c17102e6 0x132c3394b33952a 0x2cde2ec8670966b) (w 0x175459cc5830b6d 0x14001813a9677 0x87c1408966967b 0x259e59e8b2d0442)) (q (w 0x36c599cb330919 0x266e4cd8776967f 0xb4453dca7b150d 0x11f429d84b49683) (w 0x4cc23f84b89687 0x2d1e2a586ac968b 0x28da0a1ca9b0285 0x1641874b4981b6))) (q (q (w 0x7d417c4b4b80ae 0x2d3e53a83e2969b 0x1e425a8c5830b69 0xa8c11c4b538f42) (w 0x19944c5830d16ab 0xc345a58b5496af 0x2d5609784b9061e 0x3f40b6802b05e9)) (q (w 0x3941a982e696b3 0x1dde3d0877696b7 0x162a3d0c7710ef5 0x28fc2464b5d92ee) (w 0x2d86097881896bf 0x15042bf4b5596aa 0x14542c04b6388ca 0x15ea5b3c46b16cb)))) (q (q (q (w 0x1d4a5b4c53b0a0a 0x266c347475395c6 0x2b8e38d8b5a9337 0x2d6e25c85af061d) (w 0x1e543bc4b6b825e 0x5ac014816696db 0x2dc62ea867496df 0xbd4179832b1611)) (q (w 0x1cd65a987349613 0x1c422f83e70c8e 0x1e543bc89fe96a7 0x1de60fe83a515c6) (w 0xce2571c2350615 0x12fc55e433982ee 0x2d360658b4c957b 0x23aa5b9c6070d31))) (q (q (w 0xa744b54b758d32 0x2dde080849c92d7 0x245e34489170c8d 0xf9a5bcc65b0d55) (w 0x117c1f34b7b873e 0x2dfe20b858096fb 0x12ea35ec6bd0001 0x1c41f34b818a86)) (q (w 0x2e1611b830e9707 0xda21bbc37d06ed 0x86c17a4b8784ca 0x2e2e153830a9713) (w 0x2e3633c837d0d56 0xb4447a82a3061d 0x29fe53f82f4971f 0x1f2a5c8c543096d)))))) (q (q (q (q (q (w 0x28825c9c2bd0576 0x1cb43954a218bea 0x191a5cac38b0e57 0xddc47a4b9788be) (w 0x2e6e13d82ce9733 0x2e761688b8d06ad 0x1b925cfca1f0d55 0xc08647a18f42)) (q (w 0x1541854ba18016 0x2e9622f87b49747 0xe2a5d3c02d0939 0x1bc25d4c5f514be) (w 0x49c0b346f18e5a 0x1d4e3a984889757 0x287a5d6c5930d2d 0x2ebe35786ad0c5e))) (q (q (w 0x2ec6471834d100d 0x2ece1688127124d 0x287c13683790d59 0x2ed61d288da86f3) (w 0x2ede0178283043d 0xa9204ac0310129 0x14405042a580a2 0x2ede0f68bb68143)) (q (w 0xf5a31bc5ed0c6d 0xe742c243d78732 0x120e1cd84828b0b 0xeea1dcc3970771) (w 0xe5c1de43bb872e 0x8e60f78238877b 0x187230dc5eb0c35 0x17ac30f461d8bd6)))) (q (q (q (w 0x87e0f6821e8c3f 0x88210ec1ed0439 0x7b4111422183da 0x2ece18b8bb28447) (w 0x18124b5c1ed12d5 0x179c30146058bce 0x18062f386008c07 0xeba115c1eb0455)) (q (w 0xe541e543af8726 0x81e0f482068797 0x822313c5e90c4d 0x7a4105420983d2) (w 0x2d0618c8b408417 0x2742490c1db1241 0xafc5a949d18bd6 0x27b65c789ec857f))) (q (q (w 0x24f7c7dd13dd 0x1acc00046bb8d76 0x635c80008d67 0x2ea023c6c9008d) (w 0x1b5c05d46b98daa 0x1b2638482588177 0x96236ac70b04b1 0x1cf41f742598e1e)) (q (w 0x1c2639f83ee8daf 0xfba385c74307dd 0x1d1c1f7470f8e8a 0x1cf63ce866a87df) (w 0x1bba335c79f0cd5 0x1ecc02346ef8f66 0x1ae63d986b8808f 0x1b4a05dc7a90175))))) (q (q (q (q (w 0x1dc437246d38f2a 0x1bb639686ec8dcb 0x1b5a364c7a30d91 0x1e9435946d78f46) (w 0x1b563d286d48d67 0x1bca384c7a50e11 0x1e6c37c46f38f36 0x1cb63cd872e8df3)) (q (w 0x962000c78b0001 0x1e2c38542598f16 0x1b3e3b286ce8e17 0x1aea397c7650ec5) (w 0x1d9438746bb8eca 0xfde1fb80148e1f 0x521cdc39b0029 0x20d400a4397872e))) (q (q (w 0x1d0e44f80148e7f 0x521c8c3910029 0xe7400a43998732 0xfce1f98014873b) (w 0x521fec3fd0029 0x226400a474590c2 0x1d8e44680148e8f 0x523b2c8a70029)) (q (w 0x224400a47719146 0x1e5644e80148f17 0x523cdc7dd0029 0x21dc00a479d912a) (w 0x1e8e3df80148f3f 0x100200ac7fd0029 0x20e420040138026 0x2600484008f4b)))) (q (q (q (w 0x1e92007c00f0801 0x7cc2c2440190a6 0x1cfe0f3873e8b0b 0xe423a1c8510e85) (w 0x7cc1ce4391906e 0x1d164178744873b 0x1d8a3a3c8490e8d 0x216c3b24763907a)) (q (w 0x1dc642b87708ecb 0x1e523c5c8410f15 0x1f543cd4795909a 0x1e76422879c8f37) (w 0x1e8a3cfc8330f3d 0x1fd400a47a38f72 0xafe2e882be802b 0xb923d2c7d513dd))) (q (q (w 0x17cc2cf47a983fa 0x127427186610d22 0x7f42c847b38942 0x1efe0fe82e08f73) (w 0x1f761a28347101d 0xbd453f802b043d 0x20d64b687be8ffb 0xe5a41cc7750b19)) (q (w 0x3a429c12b0242 0x1a6a430c53d0a8e 0x223630d88778512 0x126c250841d0cba) (w 0xbca448c50f1222 0x197c3408a7f06d2 0x22661bb830c912b 0x227607780ff0e89)))))))) (q (q (q (q (q (q (q (w 0x227e16085f5172d 0xbd2451c3c51101 0x1fe2453c2d10426 0x1a5a4f7c347069a) (w 0x126420e888d911a 0x143c489867916a7 0x5be0b786b8972f 0x1d1235cc9071635)) (q (w 0x1e7a5dcc12b0242 0x16d25ddc12b0242 0x147434f4bbd8466 0x26064c082e0977f) (w 0xe3a5e0c1110971 0xaa40554bc38676 0x28841c742a9853a 0x2edc0d24a21857a))) (q (q (w 0x36c2484bc585f2 0x2f2622d83e6978f 0x2f2e27980db1305 0x2f360a58a950921) (w 0x2f462798bcf81b6 0x91a527ca4f07cd 0x298c3b985890e0e 0x1cc15e8a13149e)) (q (w 0x14a425e4bd388b6 0x2f5e260867297ab 0x89e11382291399 0x87a5ecc6790d59) (w 0xbc41798033050a 0x2f6e34f869b0cbe 0x2f760fa8225047d 0x1166229845907dd)))) (q (q (q (w 0x252e2b5894b0c8d 0xe3a5efc52d0ac9 0x17a43204be1857a 0x7a411f4be38bce) (w 0x436d4be583d6 0x344020811d823a 0x52c0a4824501be 0x1b6e3838be50dce)) (q (w 0x181638787850c09 0x2f9e49480cb0919 0x2f625f4c4e50911 0x13945ef4beb8aae) (w 0x344089814497db 0x295652a856497df 0x7d417b4bf189c6 0x12342c782d10196))) (q (q (w 0x1b625f9c393112e 0x41c24d40018002 0x1086210869a8db3 0x126a5fac73507cd) (w 0x33435d4bf78212 0x91c2c4864697f3 0x1cc22d83e70b13 0x2ff6395838e97f7)) (q (w 0x2ffe03983a507cd 0x30064a185f30c7d 0x300e03081170291 0x30162f385e90c7d) (w 0x301e0f4858d108d 0x2912604c0730291 0x17d42c54c0b83ea 0x30361c98897114a))))) (q (q (q (q (w 0x2f62607c4f10ad5 0x1e043014c1186fe 0xe943664c138dae 0x304e2f38c12982b) (w 0x164260bc1f50485 0x1b5c3a44c198046 0x306e0fa858c8e93 0x90a60ec5e70d11)) (q (w 0x1a4260fc1eb03d2 0xcfc346427384e6 0x308e0398c1e9843 0x3a2612c5fd0d11) (w 0x37c0a540018002 0x11c36e40e980ce 0xdfc2ab86ac808f 0x155c4154c278cf2))) (q (q (w 0x30660ff8c189853 0x30ae17b865f0d35 0xa5614982950361 0x3022616c37f1055) (w 0xcec1c44c2f8dce 0x30ce2f986969863 0x179c2c64c358cf2 0x30e622783e4986f)) (q (w 0xe5a61dc0b70001 0xdbc1c44c3d806e 0x11741f34c3f867e 0x310e0888c089883) (w 0x24009800f0e8d 0x9ce13a8272988b 0x91a13ac44f0ad1 0x91a623c1ff00ce)))) (q (q (q (w 0x10461d4c4980e6 0x2f9412281490296 0x313637281449897 0x313e0a58aa1048d) (w 0x127a628c6290b71 0x30f2629c477020e 0x311c6254c3d83da 0x1b32623c6e70e0e)) (q (w 0xdc41c64c4b880a 0x315e2f3858a98ab 0x250a62cc62d138d 0x2c262dc35d0c1e) (w 0x1a2262ec09d08d2 0x2fbc4e54c5f8812 0x272e0748bed1806 0x3a46018bef1399))) (q (q (w 0xacc39586e7187e 0x10b44a74c61856e 0x15945f68c2118be 0x31843b987b10ad6) (w 0x318627882b70566 0x2fbc1b8834b1399 0xe3c61f80e91806 0x1dcc39586e7071a)) (q (w 0x5224e6c4f10aca 0xdb43554c6391e2 0x319e31485b498cb 0x31a615982b70e21) (w 0x4c004800f0f15 0x28c0574c6b9182 0x15a44e083e698db 0x308448f8c3e9383)))))) (q (q (q (q (q (w 0xd2c1b8894f0ebe 0x1b84392838f071a 0xdca4e5c75f1396 0x26c412243738e42) (w 0xddc3564721871a 0x15aa637c67918b6 0x1c941c449c39386 0x2aa40a54c718dc2)) (q (w 0x31d637380e898e7 0x31de371873707cd 0xf8a63cc14908ba 0x29e41214c7b8752) (w 0xefc25d4c7d8b1e 0x31844e64c7f8222 0x32062ec8b0e939b 0x2eba641c31917ad))) (q (q (w 0x32161aa835b06fa 0x126c24e841b0775 0x271c1558378990f 0x8e2644cc5b17b2) (w 0x23d4185862f0272 0x52a645c2d10d5e 0x29fc39280cb0dc2 0x32361b68377071a)) (q (w 0x2f32647c6790ccd 0x7d42af8a4d0196 0x1c0c39b824317fe 0x44411281490dc6) (w 0xc6416888f50616 0x1c8a648c3a50b9e 0xbcc19d83890d9a 0x324e2788bcd0196)))) (q (q (q (w 0x32c2c787a10295 0x321452282f303ea 0xb44407885b11d6 0x250c1af87f48f43) (w 0x271c2f6864918de 0x87c52247a18f42 0x30c264ac97b06be 0x1d8c3708b410e4a)) (q (w 0x44409c81330292 0x32146058242992f 0xc371810d0e06 0x89411c814b0016) (w 0x325c53f830f0196 0x322c1b6837d06ee 0x22cc168823b027a 0x176418c8bd7107a))) (q (q (w 0x2d0410f4c0b961e 0x324a642c319148a 0xb4464587a106da 0xe9458785d917a2) (w 0xc6411d85cf1816 0x32c639838c8f43 0xdb446d8a7f18c2 0x8ec6458c6f06ee)) (q (w 0x235446b884905a2 0x2c3c2ec8897108e 0x1e844108c83115a 0xcec54347a18632) (w 0x90c1c48c0b83ea 0x1b8c37087030e4a 0x173c4f680cb0296 0x2a3c1b688ad1166))))) (q (q (q (q (w 0xb4418c830f044a 0x52c550824298df 0x27b452280cb03ea 0x2e3c40788eb06aa) (w 0x322e168830f044a 0x9b41ab860f0d31 0x98464a880a9933 0x2d2c25e865d1932)) (q (w 0x322c58785d90472 0x173c1d28bd11926 0xb4418c830f171e 0x31bc547837506da) (w 0x202e09b823b1906 0x28043a3847f0979 0x90c2e488d3046e 0xcec5228b4103ea))) (q (q (w 0x1b8438187250712 0x27b4065814b0dc6 0xdb4112880b11ae 0x4dc5478819061e) (w 0x1e8616883190f42 0x1154394892f1395 0x293c1c6852d0a66 0x202e2788c61139a)) (q (w 0x300c5f780e90d69 0x300e1cf83e29397 0x31860a48a950911 0x29323d0c0730f41) (w 0x199a60bc703182e 0x12bc2c28a8f0d4a 0x2c3c33985d90952 0x199a352c31905a2)))) (q (q (q (w 0x19cc2f885ef0952 0x1a9618c82d10d4a 0x106c637c0090775 0x1e82645c49b093a) (w 0x196c2da47a18d4a 0x324e2ec86290d52 0x2804354865b0b65 0x324e2ec8c930c52)) (q (w 0x26a264cc381175d 0xe1264dc4f9069a 0x155c40d4c9d9362 0x11dc260849a993f) (w 0x2f061df8bc09943 0x25ba651c9310ac9 0x4dc4934ca586be 0x29762e88a5c994f))) (q (q (w 0x914654caa10291 0x23d411281111957 0xc3a656c2d10616 0xdb464b8721044a) (w 0xaf41688319195a 0x320e52e8c83116a 0x8943708a2d061d 0x325e1c687210e4a)) (q (w 0x32be1688319194d 0xcec5f94cb19052 0x1b6c4948775071e 0x2ffc39d87330e56) (w 0x1b6c65788208db7 0x297465882bd08b6 0x2fce11287208db7 0x250c64a82851489))))))) (q (q (q (q (q (q (w 0x215c47388ed173a 0xdb46484c958632 0x203464a880b139a 0x239442a83a517a2) (w 0x297411d88d91142 0xe340d581489017 0x270439d872b0dce 0x116c15e83a517fe)) (q (w 0xc646468cac939b 0x273442488d705a2 0x1b6c52e880b057a 0x1b6e3d080731906) (w 0x1b323d0c1091499 0x202e33c869b09c6 0x27544df879317f5 0x11ca4e6c7250e4e))) (q (q (w 0x6d40564bfb886e 0x13c42b241b58386 0x320e27c85648387 0xbc2646c5f10d51) (w 0x3232648c1f103da 0x23c42b44c8d8bda 0x16da656c14b192b 0x12e2657c4bd0cc2)) (q (w 0x13c43664cb187a6 0x41c08480149967 0x28861a68a20996b 0xd2c2fd8a5f071d) (w 0x2a5654a8b2e94bf 0x100265ac0f51969 0x32de00a83990a12 0x18da2c2c5ef0b09)))) (q (q (q (w 0x2f644e38cb98556 0x108621089429977 0x329a65ec61b1285 0x14644894cbf85a2) (w 0x1bb40c34cc18c1a 0x326c06587b10352 0xd3444a868d142e 0x259c44c41a989f2)) (q (w 0xc641688a4d14fe 0x20040d4866692cf 0x20744b381070926 0xb4446288411182) (w 0x42460b41a98632 0x8940a4878b0dc6 0xc2c08881350262 0x13440d4837f124e))) (q (q (w 0x4f416883190ce6 0x173c039823b0aba 0x1aaa0d4c6db1176 0x6a2249c62f0702) (w 0x6a658785d90b0a 0x259e18c8b9d1909 0x230411d81a918b6 0x1e620d4c6db1082)) (q (w 0x28842788647188e 0xaf422d80730bea 0x2312510c5cf17a6 0xe3c19d8a211246) (w 0xaf45e989cd09c6 0x223c16e81a91186 0x6a636d88bb0b9e 0xbca36dc37b15c5))))) (q (q (q (q (w 0x2a1a4e6c10706aa 0x2e744b38699050a 0x23e24b3c3190cf2 0x1cc41e54a2189e2) (w 0x1cc60378c408797 0x113c1ef84330ad1 0xe8c2fe858a8867 0x2f4e1df84b48bfb)) (q (w 0x309260bc41d0775 0x14cc2b44c25920e 0x311e116830a9883 0x2cba62dc54d0969) (w 0x9dc1034b2f9252 0xeb406f84909987 0x16cc50085b4875b 0x331622083d68b67))) (q (q (w 0x13243394cc78b56 0x332e22e85689993 0x2c40598027012d 0x25e07c82f2804f) (w 0x199a666c6370d55 0x133c3394ccf8906 0x334e28784a099a3 0x18fa66ac6070d2d)) (q (w 0xe944fe4cd78f26 0x33663c9864493fb 0x2fd622f8bf5113d 0x1aa2247c985091d) (w 0x13c1eb4cdb998e 0xc3c026816899bb 0x33861a38b1a99bf 0x17d458fcb1f0d21)))) (q (q (q (w 0x1ec5dc4ce3868e 0x4bc4c584b899cb 0x33a635f808699cf 0x33ae160846114c5) (w 0x33b625b843f07ad 0x5aa677c47f0972 0x33c603a81d7024a 0x33ce3228a610ad5)) (q (w 0x5b267ac07b02d1 0x1a4267bc1670096 0x29fc10f49fb93f6 0x166a67dc2f519f3) (w 0x1d4a67ec60b0432 0x14c42b44753874a 0x34062c1859a99ff 0x58a681c5dd0ce1))) (q (q (w 0x1662682c0f700f6 0x2e2a683c5d50b06 0x4d440a4b8b8556 0x342e23b84b89a13) (w 0x343608480f50e89 0x2a3a687c2371675 0x1a6a5d1c2d11746 0x2f1a688c679173a)) (q (w 0x15411c4bc7874a 0x345622d86469a27 0x345e2ea85830b65 0x304a68cc5d50ce1) (w 0x1bcc3a04d1b84ee 0x287a103c2070de7 0xddc35786ad1716 0x347e0378b7c9a3b)))))) (q (q (q (q (q (w 0x1232690c50f0d3d 0xd6c5254d2396ba 0x34960818b889497 0x1242693c1391a15) (w 0x16fc2c64d29874a 0x6dc0df819c9a57 0x284c4848690837f 0xe3a484c4f50bf2)) (q (w 0x199a139c34b04e6 0x313438e4d2d8b06 0xd1406c8ace989b 0x2f460398bd09a5f) (w 0x34c624c80350935 0x5124d7c07f135d 0x123c56d4d3381b2 0x34d631786ae891f))) (q (q (w 0x1aa24d4c4fd1351 0x151c3574d378c52 0x3941714d398c5a 0x34f6142821c9a77) (w 0x34fe31685590d5d 0xb8a6a0c51d0d39 0xcec4914d438e3e 0x351e33c84929a8b)) (q (w 0x352633c8381168d 0x15fa6a5c5171245 0x1c7c3be4d4d88ce 0x12dc21f84b89a9f) (w 0x354e26084b69aa3 0x12726aac32505e5 0x1a326abc49b0836 0xf344814d598f62)))) (q (q (q (w 0x356e2a98d52879b 0xcd619b83350d59 0x1df219bc5d90cdd 0x17543374d5d8e56) (w 0x35860ec857e9abf 0x358e25a8057096d 0xe561c9839514b1 0x358a52cc3cf0975)) (q (w 0x19ba6b2c4770982 0x181c2cd4d67898a 0x162c2718c349ad3 0x24a43ba8a2f181a) (w 0x268a1cac3950e66 0x268e3ba82bd08b6 0x15ea606c6170439 0xbac2cd4d6b83aa))) (q (q (w 0x334c2c9866e85d7 0x1bc0a449119222 0x1aa465c86ac99a7 0x35be06582e29adb) (w 0x130c6b8c0fb12c9 0x18b43574d7388ee 0x35062f98d409aeb 0x5126bbc65d1ac5)) (q (w 0x15e254bc393152e 0x11ec24d4d798a86 0x35f614e86549af7 0x187252cc12d14b1) (w 0x160c2ce4d7f8516 0x25c64b8848c9b03 0x138629e867f09c1 0x360e21c843b0d5d))))) (q (q (q (q (w 0x12646c2c65d0d2d 0x19ca6c3c413082e 0x152c6b04d89864a 0xb0422f86449ac3) (w 0x363623e8d629b17 0x1c926c7c5db0ce9 0xc9c6644d91937e 0x365615e86449b27)) (q (w 0x2dca6cbc3470d21 0x15926ccc67906be 0xf5c25a4d9b8a62 0x367e23e84b69b3b) (w 0x368623e854d096d 0xc3a6d1c6090b31 0x34f42cc4da585a2 0x36a63308da78b3a))) (q (q (w 0x337a6d5c233049d 0xaf45fe4cdf8256 0x36be4b083129b5b 0x19ca6d8c36d070d) (w 0x346444d4db3863e 0xc7c264888f0cd2 0x19e466a4db59b66 0xe4c2e583949b6f)) (q (w 0x13343394393912e 0x36d41c9888b072b 0x30ce2718c328727 0x22843348b371135) (w 0xf5a1c9c31f0726 0xc7c664405980b2 0xe4e1c9888f1b6b 0xc7c1c98cd11125)))) (q (q (q (w 0x36e615d82468727 0x244a6ddc50f0931 0x8cc1874dbd8a1e 0x370608082f49b7f) (w 0x370e016803502d1 0x3716026804f19cd 0xe526e3c3471add 0x151c62c4dc9863e)) (q (w 0x1be637c822a9b97 0xbca6e6c37f0625 0x8544f14dcf862a 0xd7c17b4dd1862a) (w 0x37561a383889ba7 0x22ec6ebc66911a5 0x2400987629bb3 0x1d8a6edc8b3001e))) (q (q (w 0x19ba6eec0ed01fa 0xdc10e4ddf8996 0x166c2cc82811bc3 0x181c4a686970cb6) (w 0xc6408382f49bc7 0x39c35e4de585a2 0x4c3cd4de781aa 0x37a63f58009001e)) (q (w 0x9b26f5c3771569 0x1a6c34b82890656 0xcc014824a9bdb 0x316e23e8c5a9bdf) (w 0x18da6f8c0fd14fd 0x27826f9c2ad0892 0x289c1f349e183d2 0x37de2e88be49beb))))))))) (q (q (q (q (q (q (q (q (w 0x20b40d48b311085 0x4cc39f8b890426 0xb44526883f0272 0xaf45f24df98632) (w 0x13e41a68a169bf7 0xbcc05e873e9bfb 0xc2c11683571682 0x213c0f38a8f1746)) (q (w 0x212a6ffc31905a2 0x3f45c44e018cd2 0xb4409581210e7e 0xddc10689669c07) (w 0x213c1be835705e2 0x381618c82d103ce 0xbc4702821906ed 0x213c0f3837d06ae))) (q (q (w 0x2aaa10cc31905a2 0x1cfc5a0833b057a 0x4445d180cb017a 0x340c42a8dff105a) (w 0x8645478e030fa6 0x19a46fc4e058632 0x38144e982351096 0x1f4c168830b109e)) (q (w 0xc6410c8a8f1c06 0x37fc42781e712ce 0x19a441f42198432 0x37e64948a6e93a7) (w 0x211c0a28dff8dbe 0x1cfc5d183771496 0x79c08381031076 0x32c0888319109e)))) (q (q (q (w 0x31c40a24e03817a 0xd34065811118e3 0x86442c8e030fe6 0x381618c8ba306da) (w 0x21526f7c27d1bdd 0x17842f1884711f2 0x2a540a24e0783d2 0x381439f81091076)) (q (w 0x32c05e8e030fe6 0x2a56088821910b2 0x27c2701c3770615 0x1cfc13680c50662) (w 0xc2c10d8583046a 0xdb4423884b1746 0x90c1c485cf0b92 0x1b8c37287030e52))) (q (q (w 0x79c0f580730292 0xcec53f81e9109e 0xc6452682d105e6 0x380a10dc111152a) (w 0xc64168884f03ce 0x251c2c28a9e8663 0x15411682330e7e 0x20b46e882130662)) (q (w 0x29fc17981e70436 0xb4418c8a95149a 0xcc65508c1e8437 0x20ea54ac45b1385) (w 0xcec42c80f51692 0x2a3c1aa8b090fe6 0x8640f38b8f109e 0x2a7e18c82d10436))))) (q (q (q (q (w 0x20ec12984fd1c0d 0x2a7c39f81090052 0x1fcc18788590462 0x86416883551612) (w 0xcac136828104fa 0x86c5c781e7151e 0x2162129c84f0632 0x1fcc19d836d1352)) (q (w 0x213c10c8a8f06aa 0x79c18c821b171e 0x274e59289d29353 0xcc603983310295) (w 0x8dc42589d30b7a 0x20ec07a81090e7e 0x32c129882d1352 0x213c0f383551612))) (q (q (w 0xb441878b8f0432 0x79e10d8a8f0632 0x20b42de80cb0661 0x64405742498492) (w 0x92433841918166 0x79c17982f1061e 0x79e10d831905a2 0x380210dc5d91c01)) (q (w 0x215447c88470baa 0x20ec41f84f10436 0x7a458783951992 0x1f4c10c88590632) (w 0x3344421421983ce 0x79c3e983190432 0x8662668b7683cf 0x2d5210dc12f0971)))) (q (q (q (w 0x4e44a8424996d6 0xcc61d2858e84a7 0x301a39fc84703d2 0x2d42427c7750be6) (w 0xaf442a48f9846a 0x274e33282f49353 0x20b254fc6291569 0xc946644aa19bf6)) (q (w 0x2d563818b2a96a3 0x12f25b5c5e30ce1 0x2f525bbc6b10cba 0xc941ca4bd5877e) (w 0x37ee278848a983f 0x38062da844107a9 0x79c418896d13c1 0x301c2fa88549c07))) (q (q (w 0x16f42f085e3108e 0x79c4f08830980f 0x381e2ec8ae69c0b 0x19d2704c6290b65) (w 0xa2c30d4e0b863a 0x25dc5174e0d884a 0x384618f8cd09c1f 0x1fcc709c5170d35)) (q (w 0xb9417080e50676 0x38560f3883103d2 0x1fca4d4c9a917c9 0xcec1a2869b0a3a) (w 0x386624b8d069c2f 0x20c270dc51d0d35 0x160270bc1e71c2e 0x213c4a14e1d8872)))))) (q (q (q (q (q (w 0x29dc19d88590dfe 0x211c41689ad15fe 0x7ac2de85d50bb6 0x2cdc42a81e71062) (w 0x37da423c6691096 0xaf4702871b0e06 0x211c338484f905a 0x211c18e884e908f)) (q (w 0xb845aa871a909f 0x79c41881e903d6 0x20b415e831f0fa6 0x122a0f5c847063a) (w 0x38455389ad92e6 0x385c34d883b09c6 0x216433c81eb0676 0x1f4c0f38831109e))) (q (q (w 0x2b420f5c847063e 0x20446288119077e 0x1aa41bf83010a52 0x18a42d9865b0d56) (w 0x212c0f588550bb2 0x1f4c18e882d0cd2 0x38220f5c847063e 0xc7433848118bb2)) (q (w 0x28e2425c5e3108f 0x20fc26487d301c2 0x213e0f3883103d6 0x19bc2de85dd0e7d) (w 0x1c745b686e5109e 0x213e425882d0e36 0x213c5538db50fa5 0x79c41881eb107e)))) (q (q (q (w 0x308c18f87d2909f 0x1fca568c71b0e06 0x21641a280cb12ca 0x2b444f082e105ca) (w 0x7a45eb8a1d0b7a 0x130423b81e71062 0x7ac41f884f1076 0x2bfe2f1866e95a3)) (q (w 0x20ec2608ad1105a 0x213e0f5883f109e 0x308a568c0cb0939 0x210c22d80731bea) (w 0x126c3f9839f0a22 0x20c406580d9093a 0x11dc427885503ce 0x16f40f5883f0982))) (q (q (w 0x20fc0f48a1d05ca 0x2d560f3883103d6 0x1c6c381884f1351 0x213c42a85d116aa) (w 0x2d5618e8bd69353 0x20b4611c1eb107e 0x1c6c17049a99352 0xd145f28df58e06)) (q (w 0x1fcc611882d057a 0x79c41881e91ae2 0x130423b884f10aa 0x26a43e981eb107e) (w 0x381442c47f38b7a 0x301c55049a98fe6 0x1bfc4d4871b16da 0x16f442788551c06))))) (q (q (q (q (w 0x20fc50e87f310b2 0xaf46fb47f383d6 0x1c6c381884f10aa 0x16f42f0873e9353) (w 0x20b442387f31076 0x1cfe38d8b6d1352 0x20ec0f38aa71061 0x210a4d4c73f0fe6)) (q (w 0x38542f987991a2a 0xcec33c89430e0e 0x20b415e82e117ca 0x7ac41f81e91b26) (w 0x1fcc41d884f10aa 0x16f439f81e71062 0x21620f4c9a90fa6 0x79c41881e913c2))) (q (q (w 0x2c0c3e941e78e7e 0x7ac41f81e71352 0x1a6c271856a83cf 0x7ae01b83b883d3) (w 0x1a7a39fc63311f1 0xe4c3ed47d38c1e 0x1f6e2128d7e8727 0x354a3f9c3191745)) (q (w 0x4046ee482d88ee 0x20ee18a88a69063 0x361a41fc4771ab5 0x34c0b74843882a) (w 0x213e2e5889e82df 0x309242ac6791129 0x2c677485989f6 0x108633c8420912b)))) (q (q (q (w 0x181244fc5cf17fd 0xc6468846058bce 0x23e654b8392914f 0x2fd24d4c2b914bd) (w 0x101c62549e18b96 0x2a5e2ee8de294bf 0xfba550c4fb18bd 0x2fe2553c4e509de)) (q (w 0x272206bc1e701ae 0x81417249c980e6 0x8a40308242840b 0x2e8e16486588453) (w 0x122c5f2c97305d1 0x1a5c34c84e30676 0x6060ea818097eb 0x87c0d181a5000a))) (q (q (w 0x142c4af4bf9976e 0x107434f4bff8cf6 0x308e18c8672980f 0x166c612c41b03d5) (w 0x12346f38aa69897 0x163a677c1e7145e 0xeea688c2e51a9e 0x27ea68ac0370b2e)) (q (w 0x31124fdc45b0bea 0x140c2898c4591ae 0xa246f68bae9aa7 0x311429e89c70c5e) (w 0x354c49186970c1a 0x19e442488d71b96 0x1fbc5d9882a9ab7 0xc8404b4d719112))))))) (q (q (q (q (q (q (w 0x1e4118824e812f 0x17de2fb858a8643 0x12226bfc4eb0911 0x241c49484fb081a) (w 0x361e14c8626881b 0x33e60808cf91b81 0x15ea4cdc99b1a55 0x1a1c2454ddd9c3a)) (q (w 0x11ac28a857c9bc7 0xa4414c86449bef 0x381625f8dba9c07 0x1a326e7c2d11b9d) (w 0xe0404f4e098696 0x7260ec81c8813f 0x76644686150d2d 0x52270ac661093d))) (q (q (w 0x101c2b24e178232 0x79c0b844078ad2 0x89e0f3822682e3 0x1af2359c1e70d65) (w 0x79c35a46bd83ce 0x1aee0f386ba8d6b 0x1c4a388c1e70e21 0x79c386471383ce)) (q (w 0x1b260f386c88e1b 0x96236ac1e70da9 0x79c08e425983ce 0x253e0f3894e823b) (w 0x272a634c1e718d1 0x79c00049cb83ce 0x30ee0f38c3a8003 0x156a0f3c1e71bcd)))) (q (q (q (w 0x113c4a74de789ae 0x387e2f08e0a9c3b 0x388626084cd0fc1 0x388e03c823104a1) (w 0x38962ed85e111a5 0x389e45484c90fbd 0x22d2714c45b1269 0x6ba715c7ed099a)) (q (w 0x389a05cc0b70172 0x176c70541af9c42 0x22ec0fe88649c4f 0x82435d86f49c5b) (w 0x38be22d86448413 0x4c004800f0f39 0x1af41f74e31919a 0x147c2858de89c67))) (q (q (w 0x113c1e083de9c6b 0x11fc09984b69c6f 0x301e20d8c069c73 0xe943a88b6d13d1) (w 0x2e965d287ec9c77 0x38471ec0d90ffd 0x8be0f7822e9c7f 0x8225a7cb4f0b15)) (q (w 0x390617082e30042 0x10dc1eb862908e9 0x96c13283629c87 0x391e18a8a449c8b) (w 0x3926297852b0e81 0xc44186822d13e9 0x2e22725c31d13eb 0x1ac2726c0fd062e))))) (q (q (q (q (w 0xd1469d4e4f86ee 0x28860fe8a209a77 0x39462f585f10d31 0x16d2729c2250b75) (w 0x7f41234e558ba6 0x39662de86709caf 0x396e6b284771b39 0xc322fdc5fb129d)) (q (w 0xf7a689c30b1a26 0x37d41234e5d878a 0x1cc5bd4df583fa 0xd601a83b896f7) (w 0x397e2f585f10d2d 0x37862cd8de10b31 0x39862f785eb04c2 0x16ca731c4710ca1))) (q (q (w 0x398a732c5ef0bda 0x3992731c5eb0bda 0x99c13082cf0bb2 0x399e2a18c8c9ccb) (w 0x33e6168831719f1 0x2ef62f785ed1779 0x3812734c4c507a9 0x262c25b4e0588ee)) (q (w 0x39942ed8bbc9cd7 0x399633488de977b 0x1c4a736c2d10615 0x2302737c33d0686) (w 0x397c4754e718cd2 0xbd407c83689cbf 0x7f44c042f185e2 0x1c8603987209303)))) (q (q (q (w 0x397a739c34b129d 0x25a272fc4e309e2 0x19441b68529089a 0x398c46686ab0d52) (w 0x98442382cd059e 0x17ac13385ed0be2 0x33242ad4e638562 0xffc1fd831f06fe)) (q (w 0x17b42f886a90d56 0x1a944424e758aba 0xdfc123855b03fa 0xffc1fd872513aa) (w 0x8ec167855d0562 0x1cc46b826704c2 0x39de1b682b1071a 0x1aa473b8e750fd5))) (q (q (w 0x17b42f885dd0d56 0x8ec1678e630b7a 0x23aa133c26704c2 0x1e4c4a186470bea) (w 0x15a449a876d0676 0x239c1b6852908b6 0x178c46b86ab0d52 0x17c4133886f0bc2)) (q (w 0x16f415885eb0bda 0x13ac34442679cc6 0x23347338e70926b 0x2ef446f82671cc7) (w 0x2ef61bf8b4684cf 0x39d62f685f118c9 0x2f3273bc1190d95 0x6a4039888501c2)))))) (q (q (q (q (q (w 0x2dd273cc8d7074a 0x17ac2f8833b068e 0x12e466e816496eb 0x39f6312894e9cf7) (w 0xe3a73fce7111bd 0x12a42ad42df85be 0x1a5c647866f0ada 0xdfc17d8a2b11d6)) (q (w 0xfec2f88c8d0d56 0x99c32988e707fe 0x21bc58788850bd6 0xffe2f685ef063a) (w 0xc741ff8e6111ad 0x281446643ff961e 0x17be294856d06da 0x17b42f8854b0d51))) (q (q (w 0xffe1ff86709cc3 0x1da2740c3a51a45 0x19ca741ca131966 0x17b46b686ab0bde) (w 0xffc2f185db07f6 0x1a5c2718e510676 0x39c22f7c5f10bd6 0x162c1d288b317ae)) (q (w 0x116c2b487690eea 0x23ac2fa88df0b7a 0x239c2f088d70bde 0x178c2f88d6d0a52) (w 0x398c1fd83ff0bb6 0xfee1ff85db11be 0xf7a2f7c0e10d81 0x3a0a728c58b14ea)))) (q (q (q (w 0x1492731c3a509e2 0x39c624c849d01f6 0x21ba741ccb312b5 0x176473f43fb87f6) (w 0x1faa73fc3ff11ce 0x128c72f8e791992 0x39fc5eb88b307f6 0x22ce1ff88e70bba)) (q (w 0x39fc4598b311199 0x328e651838e9167 0x17b42f88c6512d1 0x22cc22d83fb057a) (w 0x31942948c8c98cb 0xe345548e1698cb 0xaf47308e75104e 0xfec63288cd1166))) (q (q (w 0x321619d8c849167 0xfee1fd80731165 0x23341fd8b311181 0x31cc1c743fb98ca) (w 0x2c761d28b1c9167 0x17ac2f885170d2d 0xfec66887ea9cbf 0xe221fdcc65119a)) (q (w 0x6a4395888516ea 0x27142b483c50ee6 0xdb464685290b7a 0x11342ec88df0bba) (w 0x1aac13385eb0caa 0x21bc03985ed0be2 0x99e1ff88e70bc6 0x230441383c51ced))))) (q (q (q (q (w 0x99c4668e671cc2 0x21bc646852900e6 0x239c2ec88df0bc6 0xc7c3f5426787fe) (w 0x2812133c3fb04ce 0x1aac1b68c8d0a52 0x138c4a1833b0bda 0x1fae2f885eb0d2e)) (q (w 0x233472f831906c5 0x9ac13089430fd6 0xfea130c3fb0bd6 0x116c4b4426b863a) (w 0x14a4135886f057a 0x17c4355836d191a 0x3992135c2670bda 0x21bc51588d70baa))) (q (q (w 0x230418c831d110a 0x23ac13588cd1cce 0x99c1ff83fb04c2 0xe3c4d8824684c3) (w 0x9ae5148a1284cf 0xb8a1fdc05307ad 0x330c2c543ff8676 0x8c61d45eb8b1e)) (q (w 0x17c61a387be8bdb 0x35fa103c5ff040d 0x1b243c045ff874a 0x1e06634838e8d93) (w 0x7e60fc82b7048d 0x2b5a3a4c74908c5 0x1fae23d82d90262 0x11541f3840b0ad5)))) (q (q (q (w 0x21be19d8b94904f 0x191a442c07307cd 0xaf41c348c1857a 0x15a42738458919b) (w 0x46c35e48d78aca 0xd0434548df822a 0xe1e15c838691cf 0x15aa475c3c70d69)) (q (w 0xdb41c4496989de 0x28a60828ad29363 0x27fa56bc089121d 0x13c460a4b75874a) (w 0x319638f8d3a9877 0x3236030811b028d 0x10d621a842d0c89 0x13fa661c54b1821))) (q (q (w 0x2a7a3aec70b0eba 0xa441154d7f86fe 0x2392148c243048e 0x89c53b4e5f8c7e) (w 0x2224661887c9cc3 0xf041f74e65902e 0xd0c10182e89ccf 0xc3c0f78b989ceb)) (q (w 0x39de130831705a2 0x29fc11b80ed0f39 0xb4473b830f1be2 0x2f1273bc8c9062e) (w 0xc5c187435b86b6 0x39e619f868a978b 0x39fe1d383c11c65 0x91a742c2370b6d)))))))) (q (q (q (q (q (q (q (w 0x1fba743c0190042 0xb445e24e89862e 0x3a2e37b8290978b 0x3a360fb834305d1) (w 0x3a3e4638cc31041 0x13fc3ad83c10dad 0x13ac3a044ff8816 0xd0417046d789f6)) (q (w 0xdbc1b8870c8683 0x1a5634a859e8eb7 0x39fe1d083c71cfd 0x36c2748cc111051) (w 0x7bc1854db18676 0xd3c1744e9383e2 0x18a472a434f83ee 0x1941f14e558b06))) (q (q (w 0x4ac3b24e95878e 0x7b45cc8e978242 0xb444f18b8914fe 0x22243f788db1d12) (w 0x18cc4e349e384c2 0x3a6e2e985989d33 0x3a6a74ec6150439 0x9841364e9b8b06)) (q (w 0x277e13089de84db 0xd624f6c26113d9 0x9841aa435984c2 0x273e13089ce86ab) (w 0xdda4b5c26112d5 0x9841ab437784c2 0xde6130837886af 0x2e625cec2611739)))) (q (q (q (w 0x98444c4b9984c2 0x2613080089133 0x4a007c261001d 0x984430401384c2) (w 0x32261308c8890c3 0x31ba645c2611915 0x9844e64c6f84c2 0x259e1308966939b)) (q (w 0x3472453c261114d 0x9846f64d1d84c2 0x37ae1308dea9bdb 0x393a725c2611c95) (w 0x9841174e4f84c2 0x98613089f4845f 0x212442b8e551099 0x243cf49f583de))) (q (q (w 0x3a7e15e88ec9cab 0x1e52750c0130ec9 0x3a8e0048013001e 0x3956009800f1ca9) (w 0x3a960f881ed05e9 0xdfc493865f0d59 0x4c3a24ea7824e 0xe0469a4ea98012)) (q (w 0x3ab604480389d57 0x3a826c0c5d71b01 0x1c42750c009001e 0x1fda757c33d0686) (w 0x38443e4eb1869a 0x144c6f44eb38fc6 0x2f6431986311bda 0x3ad633c87d5138e))))) (q (q (q (q (w 0x3ade3f680e1110d 0x28c43e780e50fb1 0x3aee07087e49d73 0xd0c4a74ebd90fe) (w 0x3b062fa85909d7f 0xd6a6c0c2151b01 0xddc623435b9496 0x7bc596830e988f)) (q (w 0xddc1aa89569d87 0x26c055495786fa 0x3b1e1ac89229d8b 0x37b202fc05f0291) (w 0x3b2633c86ad06fa 0x253a4acc12b12b1 0x330c40a4ecb86e2 0x8547234ecd90e6))) (q (q (w 0xdec1ba826c9d9f 0x2ad4222855a86eb 0xddc1304ed197b2 0x391e1068e4684c3) (w 0x24009800f0029 0x8cc2ac8ccc9da7 0x249c4928ea70cbe 0xa0434f4ccd86fe)) (q (w 0x15442ac8e309dab 0x13b62768e7e9daf 0x3aa273fc04b0495 0xd0c1044ea9801e) (w 0x18943224025804a 0x36fe1688dbe8413 0x3b6606880df0d79 0x3b6e0f68a4d1065)))) (q (q (q (w 0x16da76ec6691101 0x3b7e2ed8e019c02 0x3b72770c6690f29 0x373a771c6710bb6) (w 0x255c185822d06aa 0xdf4185495785a2 0x59a6e7c355045a 0x19c2772c1dd099e)) (q (w 0x178433a4ee78bc2 0x3bae53086449dd3 0x92c776c27d06ed 0x36c3f14eef8616) (w 0x3141cd4ef19006 0x8cc062c5850cce 0x2e641bb87f30616 0x293453f821310aa))) (q (q (w 0x32c1688dd112ae 0x3b8e0658edb1dc6 0x391a205c40b0eb9 0xdee1bd837506aa) (w 0x27823aec34d146d 0x373a723c3a500de 0xb4407c80971db6 0xa7473f813a812f)) (q (w 0xd54116830b06f6 0x19a4426437b85a2 0x255e76d89569b9f 0xdee07882ef06f5) (w 0xc2c333822d143d 0x4d41ba839d0736 0x3bce1bb87f29cff 0x2a1c1068e7f0276)))))) (q (q (q (q (q (w 0x3c416884a306f6 0xdfc749437b8206 0xdee251837b165a 0x39fe543820d1731) (w 0x2e3c18781ef06aa 0xb4404b895706f6 0x8cc4a380c4812f 0x37bc1ba40c5845a)) (q (w 0xddc185437b8612 0x374406282d114fe 0x293410982d105e6 0xb4476d8a7f1de6) (w 0xb440a78eee818b 0xdec09d414f85de 0x53e05e814f021a 0x53c543820d06ed))) (q (q (w 0x201a0a7c2d10616 0xbbe19d8669146e 0xbbc1bdc66911c5 0x8cc11682ef86ae) (w 0x25c77180c5029e 0x3b824a3c4850946 0x53c11989471682 0x31405e84a3090a)) (q (w 0x4ac086414f812e 0x19ca4a3c0bd0006 0x53c003810d02a2 0x121406280bd128e) (w 0xd5c58440c5812e 0x36fc177414f85e6 0xb445c7830f03de 0x31418781ef1cfe)))) (q (q (q (w 0x25e1688ee3012e 0x2204062c5db108d 0x19c204bc0970cd2 0x84454842ef8bb6) (w 0x25e18e8096928f 0x16020bdc17b04d9 0x116c4bc495788e2 0x11744bc4dbf945e)) (q (w 0x18541364979945e 0x19a42ed88e29ba3 0x1d1c08f88209bdf 0x166c20e861c9cff) (w 0x1ad47244ee38b3a 0x201c2798dbe9c93 0x1e62777c8c911c2 0x108465e4ef38e56))) (q (q (w 0x24ae4958a2e997b 0x238277ac5f51ca1 0x3b641f74ef78cd2 0x3bee2f186769df3) (w 0xbe4169820d04d9 0x2a92169c35505e6 0x17e42fd42f989e2 0x141428a80128bf7)) (q (w 0x17d45ae84889dfb 0x3bfe779838c96bb 0x3c06323842f0c81 0x1232781c6e71c2d) (w 0x18d43584f05803a 0x31de63b81489e0f 0xf92784c3b9139d 0x32641bc4f0b8e6e))))) (q (q (q (q (w 0x46449388289933 0x26145174f0d8222 0x3c4626b85229e1f 0x2042789ccd1119d) (w 0x144c72a4f158b06 0xe942c54f178a06 0x2c6c58e87aa9e33 0x3c6e08f8770963b)) (q (w 0x3b9467b81210e8d 0x201426781dd135e 0xb7406580e51d7a 0x73c6f986b0935f) (w 0x3c7e08c8ace9e3b 0x2322719c3c71c65 0x2d2c1cc4f218cd2 0x25ce4b98d3a9e47))) (q (q (w 0x17d469149f993f2 0x13ec275894e9a47 0x2d761d28b5c9e4b 0x1d6a364c6c90c01) (w 0x96c6664f278d6a 0x22ca666c31b04c2 0x1b7a794c06f0582 0x3cb60a28f2b8bde)) (q (w 0xe22797c46b0b01 0x4647964c7398e6 0x3cc607083471e5b 0x208a799c6690fcd) (w 0xe944b84f358cd2 0x3ae43ae87ce92e3 0x1784423475d85ba 0x3ce618e8cd09e6f)))) (q (q (q (w 0x3ce43f685f51639 0xd1c79b831d135e 0x2c761d28d22935f 0x348e2ed8e2511c2) (w 0x133c3f68b1d0fc9 0x19a44d78d230cee 0x212c79b831d012e 0x133c6f78676935f)) (q (w 0x26be4d787ef064e 0x212c3348d23108d 0x26be04b89af01c2 0xdea58ec54b1ad5) (w 0x26be4d78d23818a 0x2d726b5c37f1641 0x19a446488e109e2 0x375a6f7c84b018a))) (q (q (w 0x26bc79b8def018a 0x13f43e749af9a46 0x178c2ed88e09a47 0x29a41e38cee9baf) (w 0x1e4c3234a699c6e 0xb1c161826c99df 0xb8c0128a489bdf 0x138c6f6402581c2)) (q (w 0x79e0f38aa69c4b 0x3ce631983811569 0x34ea763c5171d8d 0xddc76849ad935a) (w 0x1a6c30a850b1e77 0x2ff43cc4f3d9286 0x1b7c205897e9e7f 0xf92205c145154a))))))) (q (q (q (q (q (q (w 0x38444644f4188ba 0x3d16267857e9e87 0x3d1e19382ef1e85 0x211a7a4c0c50fcd) (w 0x3d1c7a44f4b9bae 0x3d2618e86729e8f 0x102a7a3c6691e8d 0x208c08c85351a66)) (q (w 0x31444d88c91986 0x1d5437380e10d0a 0x19e46b6848d0852 0x3cdc06288d3074a) (w 0x14a40708f4b0c72 0x25c4d78f470cd2 0x10a608c81448817 0x232429accc31045))) (q (q (w 0x135405d4d33818a 0xe941e384ff004a 0x241469d848d094e 0x1b7c36e896d1252) (w 0x46421488f9154a 0x19a4699402581c2 0x8ec7a3840b004a 0x2ee4d78685012e)) (q (w 0x3cea205c1271999 0x202c446836107ea 0x33fc6df876909c6 0x116c33c840b1046) (w 0x1f9c4268807074a 0x211c06288d31bae 0x1574251884b1e6e 0x234c0c18eee8817)))) (q (q (q (w 0x212c79b80c50816 0x13447a4440b8aba 0x1214205813d09ab 0x102e334855d0946) (w 0x1a6a05dc9af0176 0x1f5476344ff86b2 0x37b2666ceb31d72 0x2f6475a8e990a06)) (q (w 0x15a2699c7d50cf2 0x25d26dfc63f14c2 0x91a75ac1fd074a 0x24ac2b047018e02) (w 0x2df60388b7c9257 0x234a5c1c45d1705 0x333a777c5d90bba 0x2f62667c01103e2))) (q (q (w 0x3d2e33c86ab088a 0x2cea7a6c7931c5d 0x1ea27a7c3bf044a 0xa9c1884f518e3e) (w 0x3d5630986969ea7 0x872740ce8111a9 0x3a742ce4f578502 0x18cc2da4e9d8b32)) (q (w 0x3d6e4b687a89eb3 0x1962539ca7305d1 0x3d627aec44d0596 0x1962117c26d045e) (w 0x142c34d4f598c1a 0x183c13e86529ebf 0xd843178dea9ec3 0x170c2c64f6386b2))))) (q (q (q (q (w 0x1c6c2f98f6596da 0x3da66ad88c69ecf 0x1b7a7b5c6491bd5 0x312c6834f6d9eb6) (w 0x166a625c5dd0b06 0x21aa13dcde104f6 0xc7c2684f6f8cd2 0x3daa7b8c6710cde)) (q (w 0x3ad46ec4f6b8c1e 0x3daa7b9c5d90946 0x3dc42ec89431b9e 0x3dd624284a30aba) (w 0x7c433384dd0905 0x19247b589c70022 0x19a440344dd8cf2 0x3d8c2858cce9eef))) (q (q (w 0x3dd426e86971eee 0x16147b980e50cf2 0x128c2ae8f710bb2 0x7f43a944dd890a) (w 0x176426e8edc8ea7 0x157425184851ee2 0x1d4e2e7875289bb 0x17cc667c3bf1ca1)) (q (w 0x195c3298c51089a 0xcac136829d0546 0x17643148a9f1ec2 0x38446a58eb898a3) (w 0x3dce7b589429ca3 0x356a7bac8451ee2 0x12147ba8e511d6a 0x3d0c3f34d5b8946)))) (q (q (q (w 0x1f547b18eb89ca3 0x21147b188029e87 0x3840728f431c22 0x356e6ad8f691d6a) (w 0x1a6c2f984e30ea5 0x356a3a9c6791286 0x31444914d5b89ba 0x20cc6e58f171dba)) (q (w 0x21fc2e78a3f10fa 0x7aa26ec4dd1ab6 0x196c2cc859b180e 0x7ae2ee860716e6) (w 0xb400484490159 0x7d42d083b90062 0x19645fa827d059a 0x15dc75c8e450ca2))) (q (q (w 0x144c28185170aea 0x181c2518f71063e 0x1a4c2ee86710cde 0xb3654b848503d6) (w 0x181c54b8c4b1dba 0x3dba26ec48509ba 0x12142ae8f710bb2 0x10a476645758946)) (q (w 0x123434287550dce 0x38443eb83a501c2 0x15d642e857510ce 0x21742ba82cd10d1) (w 0x174c68042cd89ba 0x37ac319835889bb 0x7040dd819c8aeb 0x6ee55a89c70ab6)))))) (q (q (q (q (q (w 0x37aa0e0c3010b71 0x215c2ba45d38c66 0xd842ba465186c2 0x1a4e31b8ab48aeb) (w 0x2dfe34b8b7f1119 0xb3a5facc111029 0x314605a80ad053e 0x1232036c06d189d)) (q (w 0xc7c5d549ab9356 0x14a42988e909757 0x356e33e8dd09a03 0x3cf26e8ced71821) (w 0x147c34b4e918cf2 0x1840a44ed78c26 0x12142ea8f709e7b 0x3da62ae8f438946))) (q (q (w 0x3dd675a88d91dee 0x122a7bcc0731959 0x1c7c49483ff131e 0x1c724c7c7990f1e) (w 0x1a5c1ff84e31272 0x263c32385f31286 0x116c15e85d10cf2 0x19443a943ff9eea)) (q (w 0x203477b8f6911b2 0x3ce41ac465181ca 0x250c6d88ab49273 0x19144c7c5f30c42) (w 0x1db439587930c8e 0x17446d8c5690ee6 0xffc32882bd08b6 0x250c30a88d887ff)))) (q (q (q (w 0xde440683610ea6 0x20a45ec838113f2 0x1946298852910ae 0x18841b68eff1b29) (w 0x174429489c717b2 0xffc328845b057a 0x205449c869a87ff 0x20bc2b08cff09c6)) (q (w 0xe9453446518cf2 0x1da4494845b0b96 0x3d7a49cc76b137e 0x18c43198ea906b2) (w 0x24e44348d171dae 0x217c417886d0ca2 0x116c57587f70cf2 0x14c45fa46519ede))) (q (q (w 0xffc43886510a52 0x10a41a28acc87ff 0x330c7638829101a 0x133c2d987ed0c66) (w 0x23646af85d50b06 0x2232328c8571d6a 0x357c5bf4939882e 0x2034267851703ba)) (q (w 0x19e432880e51d6e 0x52a328c3ff119e 0x29a61a289f99e56 0x96c2e94f2b80e6) (w 0x3dd64248f699d8e 0x2cfc365816f09d9 0x10a408c86dd154a 0x384474787e500e6))))) (q (q (q (q (w 0x3ad446a8897118e 0x3ad44638f75100a 0x34b41dc8da882df 0x13b62ea81f1000e) (w 0x3b1c1ac8f5f1c61 0x18c433c8ed709da 0x17542c185b30c66 0x2ccc5288c4e89db)) (q (w 0x1fc43e780730232 0x37a2599c2bd0ba2 0x34cc29e856d1eaa 0x133c6618b331e56) (w 0x16cc31884ed1e86 0x5bc6af85d50b06 0x1d4a0b7c679090a 0x1d4e46388450aea))) (q (q (w 0x38443ea85d31999 0x19e43a98e1306c2 0x3844401475381c2 0x2cfe07287531d72) (w 0x333675c84cf1005 0x39459f8d5f09da 0x19441ff848502de 0x21246a98dec82df)) (q (w 0x144c7694b3f918e 0x200c3fa8ded0a06 0x2cfc75a80e50ea6 0x138c4d647538cf2) (w 0x26b642288031bda 0x34cc6618f2b1665 0x2f6433c89ad099e 0x160c6af89c70c66)))) (q (q (q (w 0x26b62ea848509da 0x13b44d680e51999 0x18c431987531abe 0x5bc29489c717b2) (w 0x5be1ff84850ca2 0xd6434d8d5b0d3d 0x3ccc78f8f3489db 0xcec6e78ec71a92)) (q (w 0x3c8470886791c26 0xd1478f85348ca3 0x1a4a29ac7e7100e 0x19a429a46939e96) (w 0xd8a29acf211c22 0x194429a47538656 0x19460708f328a6b 0x19424d6c5e50cdd))) (q (q (w 0x5bc29a8f211c22 0x20bc7b4416f87fe 0x2f6474c8e248a6b 0x9408c8529154a) (w 0x20bc43686851d9a 0x21a2012c8670cf2 0x1f5c2678d5f12e2 0x14d43fb8345004a)) (q (w 0x5bc1ff8f6f10ce 0x194649c8696804b 0x940708e110fad 0x961ff816f10ce) (w 0x2a420b7c0731165 0x5ba1ffc6151daa 0xb5c59048b3868a 0x230249cc37504da)))))))))) (q (q (q (q (q (q (w 0xad475748fb91f6 0x36544c788c092e3 0x1d543a8872b0f26 0x161c5af498f857a) (w 0x134458386709667 0x15742518d5f0baa 0x12144c78b5f167f 0x2d7e76e845b0ba2)) (q (w 0x333634284291cc9 0x1f64699c9a519a1 0x1d543738ccd1a93 0xf52599c87d1666) (w 0x184c5ec8b3b10c2 0x2c9c48d8ded044a 0x1f6431886331e2e 0x17542c184cf0b66))) (q (q (w 0x3b74599887f1abe 0x1a142518b5f10fa 0x217444382bd1066 0x218616680250cf2) (w 0x10941ac86330375 0x22343fc83f107ea 0x138c279891b0d36 0x263c59f887f145e)) (q (w 0x20cc34284a3090a 0x116c2ae86790ba2 0x24920ddc8871dba 0xdfc0938ab50b5a) (w 0x20cc7b48eb8931f 0x2ccc09e8d329667 0x32c0dd887d1dba 0xb34012885d10c2)))) (q (q (q (w 0x6ee5138bc8804b 0x1d6a00cc0191d0e 0x39f2166c3710df2 0x16946ca46f98c46) (w 0xdfc0938f1c90c3 0xd0c01e82cc944f 0xe3c1c68a77048e 0x7f415e872b0e0e)) (q (w 0x24cc1c74b338b9a 0x2cfe0fb82e09267 0x2aaa542c0f71509 0xaf45418f79094a) (w 0x18c44864b5f88b6 0x31c26f8482999b 0x137e1688e4c818f 0xc824acc31b12b1))) (q (q (w 0x170c4f443218636 0x27e2ac809e93d3 0x3222699c31b1c45 0x130472d4c898aae) (w 0x356e0f88ec29aa7 0x2df2169cea505a5 0x330c6e84b7d8ba2 0x27b675289ec9b9f)) (q (w 0x1be22fdc5e70bf5 0x3a940a746f98bd2 0xd7c6488966829f 0x374618c8d190632) (w 0x259a711c073189d 0x5440864e2590ae 0x440038edb1032 0xb74242867312ce))))) (q (q (q (q (w 0xc6468c8dd10632 0x305436f4dd1804a 0x20640a88d5a9c9b 0x18544a14d5b9db6) (w 0x356c4b38b9d06ee 0x19cc5c68d1306fe 0x128c168831905ba 0x5b2012cdd1004a)) (q (w 0xcec0b74b8d83b6 0x17442e488e09ab7 0x16f462b80ba9ba3 0x29bc3a88b6d0ce2) (w 0x235405d4c57874a 0x315c3388ee70b7a 0x170405d4c57863a 0x315e62b80249cb7))) (q (q (w 0x1c6a732c06f0295 0x3d9c1744e7d9eca 0x352c28b833b0d2e 0x1fda747c67903fa) (w 0x3a6619d83451c26 0x36ba761c65f0625 0x20d437f4daf844a 0x3c1bc84809d8f)) (q (w 0x18bc20080090026 0x1fd2766c9c70c5a 0x91a76ac7d501b6 0xe0478341bb8376) (w 0x1ec0b24f078ab2 0x3cae42289669e2f 0x160c2ea86310b65 0x29e653c8a769e87)))) (q (q (q (w 0x30ac33e828517f1 0x1fda5fccbff0d3e 0x195a5ffc7d701b6 0x15b42b78ded053a) (w 0x2a7c31485d9066e 0x201a615c6791a6e 0x2fe44af4f5581ca 0x37ba4afc35f0a2e)) (q (w 0xc2c1288bf985ae 0x3d9e2de88469ecb 0x315c07080970049 0x1fa47b380ba98af) (w 0x3d1a62bcc57004a 0x9462b813d0816 0x102e15a8712804b 0x3d8434c4c578572))) (q (q (w 0x2a7c31483770c1e 0x7cc6334f478cf2 0x1cc49d4c6783de 0x21742e7887e9277) (w 0x3da62ec8f469ec3 0x20bc424893b1065 0x1f547b44f759ed2 0x31341724f759eea)) (q (w 0x7f462742e5822a 0x23627bdc073189b 0x17347114f7d9276 0x20827bfc2bd03fa) (w 0x3de429485311822 0x3e0e7bf8f8188b6 0x146461a4f859efa 0x15443108ea90c7e)))))) (q (q (q (q (q (w 0xdfc60886ab1e96 0x1b9c3c98429102a 0x9443187730eda 0x14a45fa4f878cf2) (w 0x2fd67c3856919fe 0x21a4438845b0b96 0x188466c4f859f0a 0x52c11285b90dc6)) (q (w 0x1cc22d8b27077e 0x21747b082bd1506 0x33667ba8f85110e 0x3d8645a8ddf119d) (w 0x3e164568ddf118d 0x947c28f7f1ec1 0x218c6ef88669eff 0x21e46ef887c9f0b))) (q (q (w 0x9466c8f851efe 0xaf47bd4cd99eea 0x16f47be8f811ef7 0x21c422d8bf49eff) (w 0x252a5fac5bd1efe 0x1b9c3c987730cf2 0x2d7c0a5833b0dc6 0x217415e807308b6)) (q (w 0x2d7e2de8bf5110e 0x3ce46e783590841 0x2fd6422881f1006 0x248a7bdcf7b1ef9) (w 0x52c37287291786 0x231c5e1c50f00e6 0x3df415e8f7b115a 0x3dee5af85bd004a)))) (q (q (q (w 0xc0148c6d0f75 0xfc44218425059e 0x3914144810b1e52 0x14d474c888d08f6) (w 0x330c6de8b971246 0x132c28788910cf2 0x3dec431886710e2 0x2f0a014cb5f004a)) (q (w 0x221c42e887d057a 0x33645af802910f2 0x8aa014cf75004a 0xa5c36a86f7007a) (w 0xe3429ac33d0686 0x223236ac2bd133a 0x1b541234b5f8cf6 0x3d6c39186ff14ee))) (q (q (w 0x1b562e681fd057a 0x1f5c3f287ed0fd2 0x3dd42d180290fb2 0x2a5c70c84d08053) (w 0x253a5cbc3370c0e 0x13a40b783290566 0xffc406833b04da 0x113c27184ed0d36)) (q (w 0x34047bc8565080e 0x1dcc74686790e7e 0x52c36f86e712da 0x2284472885700e6) (w 0x2c9a5e1c5d50b06 0x31b615e8a831e9e 0x128c2ae8b971786 0x2e5c6ef8c4a9787))))) (q (w 0x2e5e2ea8607152e 0x1674601c3bf1805 0x8940fa87371676 0x52c5938c4f0dc6) (w 0x174403985d50b06 0x2f0c5cb8f61057a 0xa42ea80250946 0x1787)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,207993875794555023565875363844),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,279805884528780543951089344517),(18,16979255381),(19,515044718053547161499015979150),(20,626467483757011201847456358420),(26,116561924366485),(35,84929621543246900267909127),(44,126457663250599),(47,1261021641035620359),(54,31433842382078812268691473),(74,108313439240333),(75,92914571714612),(79,932341340871843994),(80,113260906021007),(92,10551960982613777358867),(93,761166618121920597),(98,1892521),(99,117661972979867),(107,14942159953224739758086),(116,1261054627659587589),(142,25994340227052891329839108),(161,3394583729276255895560),(167,57732997103667068974366868),(183,270242368672964628),(184,2150128559605231334346751075393563),(189,6420241645857810899091),(190,9224371956933029240979),(192,68010120971497080356036754),(200,62870636581021727692275848),(212,8412530502476195242009),(215,119302783664152),(218,62871189992352237745176712),(221,279805884528780543951089467400),(223,67405731727066671241920652),(224,8781695141206178652345),(225,1585335794821480533),(228,68010268423848631332905102),(236,9335178533160036696237),(243,2150175606465360032561456377667590),(244,12987647376048819806288),(245,1139543212245549244),(252,10920940921525658525704),(258,1387164214124249093),(259,1393944955634461165888940487110925186152833028),(260,111225344837137533896097839),(261,10773348927599370608644),(268,959382182505652377),(269,972895731106496665),(270,810742502202318980),(271,1026915284316102788),(272,1026919682362613892),(273,1026919682631049348),(275,2150190453584585897409895756611588),(276,89464348038143194538647559),(277,1324114368627269638),(279,70126220951326327857029282),(284,1035923583082487942),(292,576945348234292206862297530521),(297,968375086901174407),(300,1806001728584532012),(304,828756900778885270),(307,3837193009700259790856),(309,4169401060401426366472),(310,102266259734690),(313,1711543788650594349),(314,193520556818511),(317,71335183677961894102442152),(319,1085498367650955437),(328,732949363142068955020605325318),(330,10551960975468025602070),(338,113260906135695),(340,7047444454062500708488),(351,508966136084504593),(358,32040297639329678275895302),(361,6789217066326523355284),(367,1441181021038223381),(370,3209972179398599802899),(373,71335183677961894706487477),(375,15503655081),(376,623978001639660807331530440857),(380,4612122914322164924436),(400,1044928033289609351),(407,1135011022027194523),(408,1603338648727232548),(410,14899699867),(411,16175128792),(412,75564874335441879278280861),(416,1387177408666705956),(423,11363433064927097757716),(426,851279847053607069),(427,1139514621721690274),(428,1139514621251829917),(429,544749234551770163685759361172),(434,508960089911500829),(435,138551150149788),(437,1900697),(441,1801474489457164318),(442,105014904504479),(443,12819202210),(444,999894786331918495),(445,138553901154391),(451,1441214007326769197),(456,80273342496835),(457,548888),(458,14295695513),(459,887298196832829572),(460,896305396087570564),(461,950348591616016516),(462,124804368744580),(470,12544240884268098854917),(471,11953940565911115702276),(476,116561924366468),(477,125358017388676),(478,125358554259588),(485,15053002578593220976646),(486,1040450275608510671),(490,117661570228358),(491,126457663250566),(503,15053020595190753755202),(505,923326993851793540),(507,932334193106534532),(509,126457663250575),(510,986377388634980484),(511,9335097462319832858797),(512,119860593524899),(515,193520556818509),(517,15089945617330315075628),(518,229256563695693),(528,16980222140),(532,1261055726500126740),(537,12987985065750416711748),(538,13577312602189103489072),(556,123314603042287727034376258),(576,711649014467035166),(577,981902380739747986),(583,3394583752918306299924),(585,137455128141983),(598,127558315860167),(618,1008923978503626904),(622,1085497268072390820),(623,125906229338245),(624,1013430877135978650),(630,9335083946569658286237),(639,9335178522161833066653),(666,32040297639339025064321033),(698,1139537712002646173),(706,15436906723),(708,61150491679154695724429164440912732168),(729,130857454854370),(745,1139537711063204002),(757,881501563393400291938766487556),(758,207994783005536658841307095046),(759,1878047777884643353),(760,1387177411485278249),(763,13134590744420476887108),(765,309519165997544756919495245870),(766,1603350193800781901),(767,1531292599561445461),(768,13429734148748914294828),(769,13429788193594314162220),(770,307042076661112988414421516332),(781,1080994217999302828),(782,1135039063399170220),(783,1135037413527748780),(787,1648378493358686254),(795,1080995317645164718),(808,9335178533160573698257),(821,27112816726),(841,1139542662556663982),(842,76473007717346079250292900),(850,1085492869488894133),(857,1769950938648330244),(858,1787965337157812228),(859,68725651185684),(860,1878069771674361916),(861,1823994134176776196),(862,1842008532686258180),(863,9924825742699498405954),(864,229252201357332),(865,209463139803204),(866,563000536660877337),(867,11843318661460032880688),(868,277331515939669825596911108140),(869,3468379737509561810952),(870,229254349103172),(871,3318029),(873,3481873),(874,34156065573279591496491028),(875,119688268305299409180672066),(876,8117540287063797440669),(877,1040432680939151519),(880,3449113),(882,3514649),(883,3547417),(884,3416349),(885,3514653),(886,3547421),(887,3383583),(888,3547423),(889,10810269458237556883522),(892,279808000370424893023302664236),(893,3285287),(896,13023869716791220797448),(897,3481897),(899,3547433),(900,14499618272979467206722),(901,14794766178158820032578),(902,1783483730447679532),(903,14942340130748496445506),(904,1819512527466643500),(905,1842030525603495980),(907,3579091732649117917204),(908,4612100382582011887636),(911,3547445),(912,3837202016899514548249),(917,3547457),(918,3252549),(919,3318111),(920,12101532540045589946385),(922,3023177),(923,3481929),(924,3514697),(926,26844381270),(927,127558852845743),(928,14610298737421724516418),(929,80273342496875),(930,756685010740740136),(931,1026900988382969956),(932,2271892347914856037619194541916176),(934,229254349103124),(935,563009333827960917),(937,860291444757594268),(939,3579091736498750930966),(941,1783483730783207455),(942,5756068766865921843224),(943,262472003637517751443241058334),(945,954843394345042004),(946,1134987379439861884),(947,1044962122311188649),(951,4169401057654996279327),(952,1080944183911415920),(954,3416421),(955,3449189),(956,4612140928722553610269),(960,14906410421716219543593),(965,963850593599782998),(969,3481969),(970,1035908187637710950),(973,684627416702812184),(974,1008886589873487968),(975,810728206269186100),(976,117110136406149),(977,657604719426961424),(978,684620819028484120),(979,209464549187676),(980,1387164214124421140),(985,7707882691215480920226931841933372),(988,107598382910851808959569961),(991,1387164214594281513),(1001,1139543211641372845),(1005,138554573168781),(1006,138548934582325),(1013,117108659953811),(1017,12752167047),(1022,68915560935102388437680265),(1029,1878140145451573316),(1032,16175128802),(1036,12349366422),(1043,12987985065750416695304),(1046,122060220833942),(1048,815235655193903188),(1050,1878056573977665577),(1052,1878060425221546020),(1053,99517144924293),(1055,118211795869846),(1057,1139529467276435661),(1059,1900713),(1061,1974441),(1063,1657393389933207569),(1065,887298197302730884),(1066,1130504673687732372),(1068,1878069770868924493),(1072,911158024905830677678376951847),(1079,238056951496752),(1083,1139548160584810669),(1090,12101532530699741241369),(1094,9335178533160573698252),(1096,76473413554725100480798868),(1098,1035946675980648595),(1100,828760199515095190),(1102,7859069664260307075112),(1103,12101519022650443505689),(1105,1035926876180766772),(1107,139102986346658),(1113,1955571067137260986388),(1120,13577312604388730732585),(1126,1441214007326769193),(1131,1010265462141191375150966882370),(1135,15089828501747556081668),(1139,1711436585125765173),(1141,14647106646730057334788),(1143,12101573072442370629640),(1144,2892057),(1145,3579091739243838603272),(1146,104465954152598),(1147,563009333223923732),(1148,46733740654612),(1149,13171484234767120597033),(1150,3579060201952221798408),(1151,12618009843414641926169),(1152,1387155418501259289),(1153,972895731106570438),(1154,3383639),(1155,3416445),(1156,563012082338471996),(1157,563009333559541852),(1158,15973728467),(1159,544759509646406076895413289100),(1160,76473007712841931209482388),(1161,16980476124),(1162,56826191963905616159858828),(1163,37783101313563760603562032),(1164,37783101322573159686963280),(1165,1062970470419103796),(1166,8744567407048492089396),(1167,3121473),(1168,7674552683927042113669),(1169,16980345020),(1170,101166211129494),(1171,101167016435862),(1172,3416405),(1173,3726679203736405581904),(1174,9335137996365948010692),(1175,3514721),(1176,2892097),(1177,436900846270644272),(1178,1711436585126027349),(1179,2629941),(1180,783720904035393689),(1181,454892702174224404),(1182,3449173),(1183,194067829268500),(1184,28723101744),(1185,16980476092),(1186,57429843203460139597349006),(1187,9335097462319832473769),(1188,689132662241525788),(1189,61151627840759840220177423281523654704),(1190,1139543212245614780),(1191,262470492037476332793191841836),(1192,828760199313670279),(1193,846777897163399315),(1194,959370087072440467),(1195,8892344074404938121361),(1196,104464947290247),(1197,228704928890960),(1198,104465953898643),(1199,76472970819332340091953300),(1200,21476401200),(1201,65287861030954679275782280),(1202,9335025395928627650708),(1203,1139536062198382754),(1204,1585320400853270605),(1205,105015844151461),(1206,3416373),(1207,1139543210634739869),(1208,14905478176593420918833),(1209,187472437223453),(1210,382843355278901268),(1211,2924885),(1212,454916894853079057),(1213,1139511872942481541),(1214,855785096015585430),(1215,229253879201812),(1216,454896551270416425),(1217,3579082728199984545812),(1218,3514709),(1219,9297843613625530097688),(1220,1044936279962443912),(1221,116010826121366),(1222,9335065933273479381197),(1223,9335101967016152785049),(1224,1008908031625003048),(1225,1139548159779184797),(1226,209460992057364),(1227,563000534983155732),(1228,563000534513197076),(1229,309519165960709828213360525348),(1230,4169419057209629024276),(1231,1711436584387575837),(1232,176475643224084),(1233,13171484234767120736297),(1234,12415565848),(1235,116560648372248),(1236,68727060791341),(1237,163283181535252),(1238,1080990369708703912),(1239,1135000021809946709),(1240,21476401212),(1241,4169432568007705804836),(1242,32988905996308),(1243,4462669911486872350414054800654482),(1244,972894631594852445),(1245,175930249445405),(1246,15571026101),(1247,3449161),(1248,3837359668177857445896),(1249,3837359667078345834504),(1250,3837359668177857462280),(1251,16980492510),(1252,83572547723273),(1253,119996218156275477900419097),(1254,64382089111547529435299997),(1255,76171182117838041390874820),(1256,623994324093810174514053849224),(1257,950360688592978068),(1258,3449129),(1259,235851754487888),(1260,229256563753020),(1261,194072191664188),(1262,563003285909930044),(1263,623994323909329235074650570885),(1264,4612194980715181514760),(1265,9297825614070897082392),(1266,208915598639157),(1267,563005484933226549),(1268,13134545706772720951337),(1269,30528771529023405016031257),(1270,828761847910023316),(1271,98966516506685),(1272,137454121795771),(1273,89464680070535919931039782),(1274,89617714692196),(1275,1139534965237235890),(1276,3136216737647002025992),(1277,4612194980717128286268),(1278,563005484933226556),(1279,1603336997244936233),(1280,15503777959),(1281,23689936956),(1282,436900847075967036),(1283,562996687229329433),(1284,563003286044188692),(1285,563003285439946777),(1286,169333179719700),(1287,34088887427108),(1288,34088887427092),(1289,193521630584924),(1290,228706002673756),(1291,563003286044246076),(1292,563003286044246069),(1293,1126030764297347271),(1294,15571017941),(1295,138000387637410),(1296,37783101282034714451288105),(1297,68726724927536),(1298,10920981455571303841800),(1299,75566719199019674828529817),(1300,8449599696438547423365),(1301,563012082606710825),(1302,153941761531912),(1303,186923755470933),(1304,810733700538114069),(1305,4612194980716322463769),(1306,12101532525202183102489),(1307,562996686692261908),(1308,153934379556884),(1309,12101519014403300991001),(1310,228700096462856),(1311,1026919676791791668),(1312,153941761531924),(1313,21476286526),(1314,103366442524836),(1315,12101573072442370629657),(1316,1387155418031357977),(1317,1031425481885720733),(1318,12148048020),(1319,3837359667078345818120),(1320,1044961022798503973),(1321,54407860551667615931891737),(1322,436900847076155412),(1323,436899747094724628),(1324,8191327264457945718919),(1325,508960090381525012),(1326,131956697014313),(1327,229253879308365),(1328,3023201),(1329,34156139369260889183748144),(1330,1589827848435712068),(1331,3837359667078345834564),(1332,3136185199255470899208),(1333,1481731011212910617),(1334,990912328638914717),(1335,186923755413524),(1336,4169401060405453291540),(1337,1265544484197007380),(1338,2924873),(1339,10920981453922841731110),(1340,13171484230915407028262),(1341,846777897163571333),(1342,756695457309204614),(1343,828761849185280148),(1344,180871340670984),(1345,4169401048307872243732),(1346,66497856775238581711151237),(1347,12617949348),(1348,92368640614409),(1349,154487894016080),(1350,3579082725447514095624),(1351,12752167062),(1352,9335097462319832473764),(1353,102767254987942251570307092),(1354,4169432588352093732872),(1355,9335137994716076212392),(1356,1531277205324800068),(1357,154487558414356),(1358,414377896640151560),(1359,139104396042430),(1360,1711436583582441549),(1361,176480005619772),(1362,414377896640167956),(1363,123314344747336099095494722),(1364,2629913),(1365,270242367599198228),(1366,279249566853939220),(1367,153941627314198),(1368,153941762547737),(1369,176477790969876),(1370,16980492478),(1371,1044958273215299736),(1372,153933305774085),(1373,972894631594008597),(1374,1013431976379195542),(1375,176473294159880),(1376,11843025890646184722440),(1377,563012082338594876),(1378,208915598770229),(1379,1261037034399662085),(1380,10920927384338228887560),(1381,66497856775239681491239059),(1382,154485410668564),(1383,270245116378267668),(1384,972894631594852373),(1385,8449599696438547349637),(1386,137454121820307),(1387,4462669903023358581927225664348293),(1388,194073801728008),(1389,235299515310100),(1390,176478126571600),(1391,4169401061505099153430),(1392,9297861642867715055701),(1393,1040435979876712623),(1394,62870046267194771252543621),(1395,127557644517529),(1396,66499000599473590939918484),(1397,436895898468261917),(1398,68725181423645),(1399,1711436585461653596),(1400,127557644394649),(1401,235851754471441),(1402,563012082338594869),(1403,563012082338537532),(1404,436899746759016496),(1405,175925887311889),(1406,15571001497),(1407,16175005865),(1408,15571026073),(1409,15571017881),(1410,127557845819545),(1411,12416393268),(1412,76169374120719644240347284),(1413,563009332753899545),(1414,4612194980716322660377),(1415,1900725),(1416,1044961022799618212),(1417,4612172462718655832124),(1418,972895731307806868),(1419,563012082607030357),(1420,563012082606972957),(1421,1711436585461653564),(1422,1013430876934234269),(1423,37782916828106975731023932),(1424,104465551319193),(1425,1085498367650930864),(1426,127557778972856),(1427,4169180355983011160084),(1428,10920940892388331929625),(1429,10920981424784978264089),(1430,963859941059395735),(1431,1878069769794723860),(1432,15101255864),(1433,1072090230086712597654138069023),(1434,15101239480),(1435,16175128760),(1436,1044962122512515238),(1437,127008962560166),(1438,963857191877664901),(1439,1387141674136084521),(1440,12617949317),(1441,1013430327178879174),(1442,118761685827731),(1443,137454054523039),(1444,562996686692261913),(1445,109413756452999),(1446,846777897162416149),(1447,3984965149812545060872),(1448,14429888665),(1449,5132068672287809267906468764098770),(1450,14430150825),(1451,69521019982594984262156422),(1452,65288783476258500376731781),(1453,576949881743031782161312530582),(1454,4612194982366664163413),(1455,9335133490566693347532),(1456,118209849352345),(1457,8892344072205848141984),(1458,8302007725051778171037),(1459,8892344072205176668317),(1460,8302021240249377882269),(1461,16174743721),(1462,3481957),(1463,7969822190145161576581),(1464,127008962707640),(1465,1139548160853319868),(1466,1603336998385786921),(1467,8781650096413811916950),(1468,15973769406),(1469,12101951378660031537177),(1470,1477242804748230673),(1471,626473226597592433227825086624),(1472,1013428677844189334),(1473,12101532540045590077457),(1474,1040432680938946695),(1475,1135011021691650204),(1476,8449437547608159715461),(1477,131403989008559),(1478,65288783368158364619120776),(1479,101167217893526),(1480,1013428677844287638),(1481,131951059410985),(1482,238048428654640),(1483,626470506182461404535038738584),(1484,828761848782536854),(1485,1080961229026295973),(1486,1139514621923074210),(1487,1071961176597168290),(1488,954848893111279751),(1489,8892393620597372199057),(1490,1080947483116970008),(1491,7969952822021810364549),(1492,37783101282031964128772144),(1493,972865491113812116),(1494,9335178529312350109893),(1495,1085489568739066018),(1496,1135033560404377661),(1497,12148007065),(1498,1135032458745126981),(1499,125355601207437),(1500,756688860172288040),(1501,810732055700734004),(1502,16779059359),(1503,1139540462392541341),(1504,972895731105456151),(1505,42041521049025602651813584200530075668),(1506,99516943638678),(1507,12544240884268098887705),(1508,12101573076292473487368),(1509,3579051200253008257049),(1510,3394583752915957219336),(1511,3394583752916225695752),(1512,3579051193654126551065),(1513,999917878962176071),(1514,968389378672681031),(1515,14430150840),(1516,16980361406),(1517,76472970796818191319736488),(1518,10921224683490514436137),(1519,1585320401323122719),(1520,175929444237353),(1521,1657386792460812336),(1522,1535760461839237140),(1523,229258174308420),(1524,1531277205727518788),(1525,139102650876063),(1526,1585320401255964703),(1527,1261054626988498963),(1528,995348850271756308),(1529,6161680929068318793736),(1530,9335092955962700709916),(1531,8117540287063797440645),(1532,806241651421102225),(1533,1080987069898653895),(1534,29058629680),(1535,6198808653876867432469),(1536,111230510303786040841535568),(1537,1477290092405784584),(1538,1657386792460812368),(1539,139101979844796),(1540,153934379556886),(1541,12147204133),(1542,71637304344289428509073540),(1543,1585335794821406800),(1544,16980361375),(1545,307042983687519092713074475052),(1546,229254953140309),(1547,130307430326404),(1548,107598382910851807147368453),(1549,1603372184301797477),(1550,208915598762076),(1551,14295670937),(1552,208915598639163),(1553,1769653),(1554,121510263562405),(1555,16980304031),(1556,1135029716073283614),(1557,1139543212379873442),(1558,138551283908638),(1559,238047019081750),(1560,21476384830),(1561,139104999022685),(1562,16980344941),(1563,1603340298196131876),(1564,12101532540046328512520),(1565,1878069770869022805),(1566,108312969494662),(1567,175930249535519),(1568,1585320400517718047),(1569,153941761663001),(1570,1026940575633997924),(1571,6789203556077598482594),(1572,10920940892388331913241),(1574,257522055503875433702671679496),(1575,31433842382078812268691464),(1576,594274089346039146732810502280),(1577,8117535783463230546077),(1578,175925082054687),(1579,1842034377115516977),(1580,139104395968719),(1581,120411020517574),(1582,72845418376549429549342860),(1583,1711436584052203597),(1584,3394583752915957235720),(1585,194065480204296),(1586,238049972101149),(1587,132506722295971),(1588,1819512527466668073),(1589,981902380337037398),(1590,69823915200490680772403220),(1591,1026940575633998021),(1592,279256163923705876),(1593,279256163923689480),(1594,1950105370647273477),(1595,3837283092686849622024),(1596,31435650284589178228449288),(1597,12101532542244747280389),(1598,31435797858550565071781896),(1599,999917878961037335),(1600,16175128757),(1601,1585335794821480477),(1602,1026920232386887741),(1603,8412688192243149996164),(1604,9335137987016877424799),(1605,68916815471344631917691028),(1606,10330568516986596392967),(1607,139103389237426),(1608,103366442524835),(1609,16175128798),(1610,154487894032464),(1611,455615735493194809060666581000),(1612,1085489567531024543),(1613,68725986803741),(1614,163281637965872),(1615,1004420928631373854),(1616,120960709206164),(1617,436900847075950640),(1618,1139543210634682525),(1619,118209849475231),(1620,163279154626568),(1621,31433842382079911780335624),(1622,3579091732646768836616),(1623,70126220933327874010955926),(1624,8523368657784918950023),(1625,1878069770600489028),(1626,959366236432547868),(1627,4482939947130961613721524744781852),(1628,1080995317645164735),(1629,1139542662556926158),(1630,1139542662422429868),(1631,118209849499807),(1632,139104395894989),(1634,131407076188294),(1635,131407277514886),(1636,14429913241),(1637,193520556818449),(1638,127008492904655),(1639,7342290587277540851780),(1640,15101001881),(1641,153933305790481),(1642,1139548160853319900),(1643,15680241429891399876688),(1645,1126028014847058054),(1646,126457663250569),(1647,7969822200040766210183),(1648,1711436585461653557),(1649,37783101295547712826540085),(1650,6198795142532256833576),(1651,7969961822626411495577),(1652,2150158270771006118234128973406212),(1653,4169450606599229636625),(1654,69521204589670402033369222),(1655,15680241428791619616816),(1656,7969822189595405721735),(1657,34156213156237184021954608),(1658,65288783350142316842197125),(1659,7969822190145161560199),(1660,8412674663849263308932),(1661,68915560935102388437680260),(1662,8892375604550803300525),(1663,1585320400987488287),(1665,16175112376),(1666,55616491367525793297211525),(1667,129757876101316),(1668,756687759586164766),(1669,972895731307823254),(1670,7859128219301800099880),(1671,127008962560135),(1672,3837377668280903565332),(1673,8486358059002610696360),(1674,128106796458149),(1675,15973802213),(1676,15504023736),(1677,307042983687519092713074475045),(1678,999900284292792482),(1679,12101573076290526978065),(1680,1139540463198052540),(1681,5756068766866458976280),(1682,8449437547608159789189),(1683,972895731307823239),(1684,1531279404817883156),(1685,13134590746619634556964),(1686,1126026915805282482),(1687,29139004497942),(1688,990910679573217413),(1689,1044931881915850887),(1690,132506050871471),(1691,137455128600798),(1692,132506252337342),(1693,169330495365149),(1694,1067452079008948356),(1695,132505044238495),(1696,9335178518314481852525),(1697,238048294379540),(1698,16980344893),(1699,139104395583647),(1700,123707138146328),(1701,139103321948317),(1702,8302034751047723122833),(1703,2924853),(1704,972895731106570390),(1705,1035949974516048078),(1706,846776247694598292),(1707,972894631594926228),(1708,237502900961340),(1709,851206720603758612),(1710,2924865),(1711,15504023768),(1712,1013428677374107793),(1713,999917878962176135),(1714,122060220833927),(1715,15571099863),(1716,9335137996365948010660),(1717,11946680473),(1718,1126031863674814670),(1719,169334790389813),(1720,1134975279308193816),(1721,1139528917520195737),(1722,132506051010750),(1723,1130525566757953671),(1724,1013430876934693072),(1725,990910679572709523),(1726,8892402629995650343087),(1727,139104396042399),(1728,1040457421158785193),(1729,14027448510),(1730,139104060408019),(1731,1648378493358686247),(1732,14496997529),(1733,1657386792662138897),(1734,999919528296767623),(1735,127008090030249),(1736,2695489),(1737,14429790361),(1738,13577312605488242360361),(1739,1711436585126035509),(1740,1139543212245295261),(1741,1585320401323089951),(1742,69521425955105635693084806),(1743,999919528296767638),(1744,120411020517526),(1745,8892375604550803497156),(1746,101167217819798),(1747,70126147164355531113824388),(1748,70126147096801536703266948),(1749,8560329682881567031432),(1750,238051851206697),(1751,1441249747360153639),(1752,76468727523213647528198192),(1753,1769625),(1754,1761433),(1755,139104396026076),(1756,10920940888539705516040),(1757,9335065929974743187652),(1758,139104060448981),(1759,34156213174255431157792848),(1760,7859141737249454194841),(1761,7969880750134456926341),(1762,7969961814927749488775),(1763,169334790922293),(1764,1745049),(1765,139104395993295),(1766,97867676246166),(1767,139101912424544),(1768,131956831232041),(1769,9334867750697129189524),(1770,175930249560117),(1771,128104446951526),(1772,126459139768420),(1773,981901280825409620),(1774,1013430876934627488),(1775,15571099861),(1776,71335183677961894102401192),(1777,12544348980005004877844),(1778,117110136406173),(1779,8265145769249180598430),(1780,981897982155882520),(1781,139104194232482),(1782,9335178522162974015650),(1783,837766848812695697),(1784,6789217068525815013509),(1785,131957436235919),(1786,31435797822528365793714184),(1787,8892344075503711551645),(1788,229254953082900),(1789,1531292599292960788),(1790,68725987065885),(1791,154488162394132),(1792,8560329705974331129990),(1793,13577312602188096593959),(1794,1139534415213011140),(1795,1085494518084993177),(1796,208915598639149),(1797,15571026089),(1798,131957302001805),(1799,196269604307029),(1800,1843353),(1801,1139548159779242141),(1802,1022438075987951764),(1803,1261055726500126728),(1805,1139548158973935773),(1806,2150175605558518084890695901233196),(1807,15369699497),(1808,119311306506264),(1809,3837138962656105013268),(1810,9335133490564075683952),(1811,15503917225),(1812,4169401061503421349936),(1813,1080983215097413656),(1814,8412679160296561352741),(1815,13577312605488242499632),(1816,1008926177124515936),(1817,2150158273491163044394182490865668),(1818,9335047910074916995096),(1819,12101532540046865457220),(1820,122060287959187),(1821,12581147888162202624041),(1822,7822122094977765023765),(1823,954848886466486293),(1824,6247229765882061438275931940732934),(1825,8818485031718827982982),(1826,103915929854108),(1827,4612194980716322430993),(1828,2150175607069896720337864199553028),(1829,855778498543108246),(1830,154488162451541),(1831,1126030763625906338),(1832,126450683084824),(1833,1071983720075411495),(1834,981897982156111924),(1835,89464348029142593159110664),(1836,1507433),(1837,6235476935105957257301),(1838,12101532543345400348740),(1839,111230030337156604477898832),(1840,3300664114626740771555920539435111211285495812),(1841,563012082607071317),(1842,153933305774097),(1843,123314344715807602564980802),(1844,1013429226996031622),(1845,8191327264456402321558),(1846,104465954152614),(1847,1842030525804879918),(1848,5111721883152247919017177722159257),(1849,2535563670948496279326199804018734),(1850,1387164214124453908),(1851,8264956580677139873888),(1852,208915598770235),(1853,4665489063924366846413394807013524),(1854,11400574282943886073892),(1855,68914417101837637952241694),(1856,8412201745202163654676),(1857,4612122918174482628676),(1858,1044962122311188615),(1859,10920940892388331790341),(1860,1135008823070654488),(1861,970634455147771775115824529414),(1862,1387137825308483604),(1863,626465667748497307425346756628),(1864,626466879146680575326311137437),(1865,12752191651),(1866,12101532534548031938567),(1867,1134991228871409788),(1869,1085497268072390852),(1870,626467786025566774630070681732),(1871,1135039055814598697),(1872,1135026966690889852),(1873,1035947774888738918),(1874,101167217795220),(1875,122058140016793),(1876,981897982156013608),(1877,132506050748575),(1878,59243416400319521383055493),(1879,1819512527668027438),(1880,756690507694317608),(1881,8264952076524132671509),(1882,454910295165706260),(1883,8855247886883912065045),(1884,810733705034899477),(1885,8412399899736201928725),(1886,8412526029114077519893),(1887,2150158270771006118243477641142318),(1888,107599010140684363212816420),(1889,138001461330070),(1890,53199193144132843315757192),(1891,1337624618693206057),(1892,139103120883874),(1893,2150158270771006118244577152696351),(1894,76473450421187801039339550),(1895,125906699329705),(1896,9335061427474694389918),(1897,981897982155915292),(1898,734172511369601045),(1899,1139548160047816861),(1900,15089819494548301324294),(1901,10939957300),(1902,126455917502516),(1903,8523413693228685508742),(1904,1035908187637710935),(1905,76171182117838041390612644),(1906,8301863581822666064020),(1907,15369437353),(1908,125908578402473),(1909,13023910283276955811888),(1910,105016045478050),(1911,132506788348004),(1912,8264843990133075779605),(1913,3023169),(1914,37783101295547712021250116),(1915,131956831289431),(1916,2150158272886700134584116373004294),(1917,132505648169129),(1918,1013431426018943123),(1919,24763678768),(1920,13577312604388730724400),(1921,1950106469487812616),(1922,1531270603892400133),(1923,137452846440607),(1924,623994323909329235074583462020),(1925,1914087021606387720),(1926,72542338380399187759144983),(1927,235852022906965),(1928,8265145769249046364316),(1929,1080965075907248224),(1930,16175128805),(1931,65287897906426778783719557),(1932,1603340847951945813),(1933,72541415930626955229036656),(1934,619042563678369192688057835670),(1935,3210003713942242926612),(1936,126458870366295),(1937,7342632901535245418628),(1938,2535563671855448907461402672087084),(1939,262463237929012188374643032068),(1940,508939744919584785),(1941,9335079445169523982432),(1942,26297272793355831954579476),(1943,8892344074404938490016),(1944,4612077878327770341401),(1945,126454038454296),(1946,126454441107486),(1947,1876137),(1948,139103724495007),(1949,76472823213872695234281630),(1950,1261030437330010119),(1951,24763662384),(1952,12101532540045724098568),(1953,15504023759),(1954,1013431975908999321),(1955,1139543212447031458),(1956,1769641),(1957,16980238526),(1958,15680241429891131383856),(1959,127008961519655),(1960,1950114167545733140),(1961,1076464776895651990),(1962,8486204891529061244949),(1963,851279296895164548),(1964,9335137996364538552496),(1965,1878056573507805204),(1966,8892393620594754723921),(1967,1139548159376588957),(1969,1139543209560785053),(1970,574461608994011161171470721160),(1971,1384553),(1972,139104396042402),(1973,1139543212782592162),(1974,1265567024185417748),(1975,126455112196136),(1976,127558382960852),(1977,1139543212513788066),(1979,126454306889756),(1980,3579091732647842619412),(1985,5132014164537520214969889805508628)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753262,get4 s2753262 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753262 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aa2625c47913e1 0x3aa2661c5070a32 0xffc309826d1896 0x1cfc7a18cc30d2e) (w 0x20bc43185d50cf2 0xa42c180251786 0x21f463688869787 0x21742ea8ddf172e)) (q (w 0x942518bc310f2 0x14a45ec4bc38052 0x24bc1c6856906da 0x19143cc87970e56) (w 0xaf42e8845b0c42 0x2e5c3f187ed1a2e 0x1f5c3ef85d51bbe 0x9425180291786))) (q (q (w 0x2e5e77585688053 0x2596079847b12c9 0x15a4478c8f10289 0x32b25e1c5310232) (w 0x1282625c07308b6 0x21dc4894cd98066 0x14743b148778cf2 0x44003800d0fea)) (q (w 0x386670d87ce9a03 0x37a270dc23504d9 0xe3274cc5070a32 0x25c41c64eeb98d2) (w 0xec42cf49718712 0xdb45f94f618c26 0x96612c837297e7 0x1c5a014c0c50051)))) (q (q (q (w 0x3c2c37143738a52 0x1c5e732806f08be 0x3c2e28385191da5 0x1d9e1ce83990ecd) (w 0x1e7a7bac4130775 0x3cc5654f7b81e6 0xba4138838e9597 0x116c4604f7d8686)) (q (w 0xcec1a28e189eff 0x18c474c8dec9c33 0x2f644e387d10702 0x1f7c3ea85290a62) (w 0x13fa1c0c679004a 0x4c1cb44ff8a3a 0xedc1d88401001e 0xf941d18e329d33))) (q (q (w 0x18c35d43a387ce 0xf1c3654e338292 0x1acc74546cb80c6 0x3cf608d8f3c9d17) (w 0x2242365c11b0d95 0x91a7c0c4cb1abe 0x1c0c39482df85be 0x3e160a486e30dca)) (q (w 0x3d7c6ed4f87857a 0x132c19b8f809ebf 0x3e262e888849f03 0x13fa7c5c425121d) (w 0x19e428e88770ba6 0x3e367b1896e8ba7 0x3e1e03985d11f0d 0xb7e395870705bd))))) (q (q (q (q (w 0x1dcc52384a50ad1 0xaf47c382df0e76 0x3e3e2e8807308b6 0x3e4606c880d0fee) (w 0x174c4178f8f10ad 0x35fc5fa8f911f27 0x32c7c080d9034e 0x21142e94bf5818a)) (q (w 0x32540a445d39006 0x464298807308b6 0x3e4c40687f10fee 0x319c7a34c9581b2) (w 0x2fd42e98c950bb2 0x32c7c080d9018a 0x18c42ac89c68ba7 0xfc41fa855a97eb))) (q (q (w 0x35fe0068ede992b 0x3d7a2e9c5d30051 0x3ce45fa83590842 0x22d27afc679107a) (w 0x20f44558c2b1f0e 0x2ccc30788b49857 0x366c768877306ee 0x3a44271850b115a)) (q (w 0x15742ba89430d36 0x128c06288631856 0x19e441e88b10b46 0x1ffc7af881b0232) (w 0x174c012802901b2 0x2cce28c8e548ba7 0x124c6f685510ab2 0x19e44198a9f1a6e)))) (q (q (q (w 0x21fc2e5863e8927 0x39543b686130f26 0x14a42a886210ad2 0x37b42f98379156a) (w 0x20cc342891b10ee 0x2cca615c45b0cf2 0x3ce44438c2b0a0e 0x2172249cbf50926)) (q (w 0x1dcc37380c51812 0x14c408c845b0ad2 0x3e0443e8493102e 0xa4065802510f2) (w 0x3da444344938ba6 0x124e2e988330926 0x662e880230031 0x8e22d82bd1265))) (q (q (w 0x38640118f690fd9 0x19e43ea80c50fae 0x3e043f187d90702 0x943ef80290196) (w 0xb043dd40298926 0xeec6dd4493857a 0x2fd61938d8e9667 0x30ae28384790931)) (q (w 0xf5270cc0ef0ee1 0x7bc0f985bb087e 0xcb46474e91801a 0x36dc43b858506c6) (w 0x199a79cc50708f2 0x7c40f9840108f2 0x2a7c79c8ed09ebf 0x120406c8f1e9e73)))))) (q (q (q (q (q (w 0x4c004800f1bd2 0x3ce46f685071e16 0x15742518f631c8a 0x19e46608f5f1b92) (w 0xcb43334f0b8676 0x183c2838f3a9e3f 0x3d7c78589430d36 0x330433c855d0946)) (q (w 0x183c13e86549e17 0x347488ee09e77 0xd8c7b18011000e 0x3d2c251832b1e76) (w 0x3c2c31689c70872 0x1a6c27f8f389d23 0x3b4455a85070c5e 0xe6c78f44ff8cf2))) (q (q (w 0x4c004800f04da 0x34fc2a885850802 0x351c33c8bd9153e 0xfe42ac8ecc9da3) (w 0x1a6c7688ded1ebe 0x69c33c8db710ee 0x3a8a6a3cd471982 0x330454f8d3f0cd2)) (q (w 0x2a7e1bf8d470a0e 0x3c1cd810b093d 0x3a6420080130012 0x305c24c4d478c26) (w 0x23f26dbc6971a62 0x29cc0a54ecd80e6 0x3b461a280d914e7 0x3bee26683271df5)))) (q (q (q (w 0x335278fca8107c9 0x18ac24b8e990cf6 0xcdc3038d171a0e 0x7cc408884c8c57) (w 0x127c1cf87b89e73 0x348434d865d0be6 0x3d6c06588350676 0x12623dcc7750a1e)) (q (w 0x353c1744f3b8cba 0x373c1bb84fe9a9f 0x128c43b8cc1108a 0x21de29e8d3689ff) (w 0x2cca6e7c0731c2d 0x42a599c50f1a62 0x175c1174f5f817a 0x211445384fe845f))) (q (q (w 0x21f40398df489ff 0xaf46e488a70fc6 0x233c463884510ce 0x3b426fac4210676) (w 0x196c1754f8783fa 0x3354681894d152e 0x2dfa175c5dd0c0e 0x2cd4287815b0cf2)) (q (w 0x2cca0adc4cb1122 0x19746dd494d8cba 0x348434d8c17152f 0x2dfe17681091667) (w 0x1f226decf6b1b79 0x208c15d81d512ae 0x1bfc4038e17048e 0x7f43dc8f870dbe))))) (q (q (q (q (w 0x143c334886b00e6 0x91a3dcc4cb066e 0x2dfa4abcb931392 0x210c4a64b7f8a1e) (w 0x24427c8c50f0ca2 0x30aa488c4cb0a1e 0x2a5a5d6c67b175a 0x143c690869b0b26)) (q (w 0x351c6c28dba8b27 0xe6a54bc50f1d32 0x197476b800f0802 0x2a5c6dd89651452) (w 0x377a54bc50f1d32 0x21aa615c4cb0b26 0x34866e888710b8a 0xdda253c529094d))) (q (q (w 0x183c6f54d4784fe 0xfba307c33b1286 0xe326c2c455089e 0x1c46dc4f938566) (w 0x2c414380269b73 0xb16162826c804f 0x20ca79dcf3b0d35 0x1d40b14c919922)) (q (w 0x3e5e03388de9f2b 0xe3a7ccc067158d 0x38621a4c349056e 0x214c0b44e1981fe) (w 0x17a472f41698942 0x741d748538bce 0x1af21d7c3e507be 0xd5a1f2c0dd019e)))) (q (q (q (w 0xb4418a835d188e 0x397e01487e6988f 0x11cc20b84130b31 0x28d61e28a349f37) (w 0x3e762be854b1045 0x31ea536c47914d9 0x311c4434c7b80d2 0x2c40248a7c988f)) (q (w 0x2ae435d4049816a 0xc5473640d781ae 0xac455542338466 0x283e1a28a0e862b) (w 0x23ee2e188fb1a55 0x28141a28d010c1d 0xdb44e384e30a52 0x3a447a5862d1246))) (q (q (w 0x183e0128a9f1e16 0x3e0a502cf8f1505 0x238443587e71f1e 0x183e6e4860f0cd2) (w 0x147427f8df51119 0x170c0398f871006 0x232446388670fc6 0x3b746e486790c1e)) (q (w 0x17943dc8e5089ff 0x234c43585cf1bbe 0x3b7427f855d0cd2 0x13fc426896689ff) (w 0x1c042b444ff8cd2 0x2584355460f80e2 0x2e5c3b986210e56 0x183a380c53119fe))))))) (q (q (q (q (q (q (w 0xa2307c2bb08ba 0x176457e85d9161e 0x16245e447b989fe 0x1cdc381845b057a) (w 0x138c5ed45898f26 0x1db41c78a130676 0x21244b34a7d8e4e 0x389415e8a7d0b12)) (q (w 0x29f652e80730632 0x116c15e83811b61 0xa452e8a7d0fda 0xe0441789668703) (w 0x3cac27f87b90052 0x1efa1c0c4ff0052 0xd144c047b9926e 0xe066e48380926f))) (q (q (w 0x5b40b3807b1e35 0x29f60eb8cf11c32 0xcdc5bf815b0051 0x13fc2658b351f02) (w 0x2dfc448415b8702 0x1ca46d78b2a8703 0xaf437186e50e06 0x2a7e220863689ff)) (q (w 0x3b0c25e82a70b62 0x16c635686af0cba 0x16dc33882fb095a 0x6c2256c6631022) (w 0x1b7408b803f0dde 0x2a0c0a5822b0a6e 0xaf41df8073164e 0x18a435388e5195e)))) (q (q (q (w 0x1cbc1f6825707d6 0x21b439e86fb0cd6 0x3734412836d018a 0xc3c18f87e90626) (w 0xfe45f88dd095a 0x16cc2dc865b1435 0x287445880e1007e 0x12b4187831f0fd2)) (q (w 0x322a01fc8bf11ba 0x20fc23b84c10a12 0x3644588ca11012 0x7f43d48a490196) (w 0x1fa212bc86d11aa 0x1df438f82571b6a 0x175446a81fd186e 0x2374062886d007e))) (q (q (w 0x29e461b403f917e 0x176446a88e503fa 0xfae112886d0baa 0x2924246858314a1) (w 0x3844b6892904ae 0x38451e84c11162 0x21b426088b100e6 0x2c0c3f4866f018a)) (q (w 0x31401f83eb04af 0x1ab201fc8dd117e 0x12c425785b70cb6 0x19c418183050cde) (w 0x1df43738148860b 0x21b403981fd186e 0xc142ea85db11aa 0xfc088812f0fd2))))) (q (q (q (q (w 0x6a201fc8dd117e 0x21b43f487431712 0x1fcc119812f0266 0x214453f83771732) (w 0xc6459888cb05a2 0x21c0c443eb917e 0x50c3aa806f0dda 0x202445884f30916)) (q (w 0x2d0408181090676 0x4e43f48743002e 0x954088812f0266 0x12ea0a1c0cb07d2) (w 0x2e5c3f485290992 0x89450082bd0e42 0x314187836d10da 0x116c1f58143151e))) (q (q (w 0x2cdc59888e51196 0xfc44182d10632 0x1b3c46e88bf0bd2 0xc1412b403f8cd6) (w 0xfc2de8b0f1106 0x32da01fc8dd117e 0x12e4004800f0026 0x130424d8d570a9a)) (q (w 0x22c4416883f08ee 0x50e06580e101b2 0x19ca12ac2bd0c81 0x95e32e86ad0606) (w 0x30dc5b687ad1589 0x1aba182c5e703fa 0x12d46b18303198a 0x2e221f4c5431722)))) (q (q (q (w 0x1e4c42943eb8212 0x1cc22d814b0dc6 0x3cdc681886d11ca 0x2f5c45880e11d02) (w 0x23a21f6ce590bce 0x214427184f1114e 0x340c69488d4895b 0x284c53f88e50196)) (q (w 0x14a449e892f1a3a 0x307448587ab0f5e 0x12b416888510bce 0xa147b5861a895b) (w 0x2a1c4a184210b2a 0x23a229bcb0f173a 0x13044588537095a 0x232c1f688830ce6))) (q (q (w 0xfb645f88511662 0x12b630a83611285 0x3c00480130e85 0xddc5ec8f4b0a9a) (w 0x34ec4048ed7095a 0x23540a586df12da 0x3844288eb500e6 0x12b650588e90cf2)) (q (w 0xbfc3be81431ea1 0x16140fe8c8f186e 0x220c18e886d11aa 0xb7c0a541438632) (w 0xaf460287990dce 0x1774472807308b6 0xc1447445b98b7a 0x16f42dc88d50286)))))) (q (q (q (q (q (w 0x12b44588477143a 0xc7418c886d1106 0xfb401f88bf0b46 0x243a141438fd2) (w 0x367c6f68513001e 0x2f6433c88511c72 0x131446543058a86 0x11041be8304895b)) (q (w 0x2e042a189c717b2 0xc645858882860b 0x22c4256830511d2 0x232c2a185e7157a) (w 0x12c425983e8860b 0x95c25a43e98b46 0xc14262854307d2 0x1fa41f681431196))) (q (q (w 0x22fc6da803f117e 0x50e0708144807f 0x24da12bc5d11c5d 0x241c3484305857a) (w 0xfb62788aa287d3 0x27ea043c411010d 0x19a4457441189f2 0x17d42e68640895b)) (q (w 0x12ce2e685908963 0x11d623a864f0cdd 0x11d22dccef30c85 0x140c34b83f507f2) (w 0x35b223ac4710cf6 0xa2423a861b1abe 0xfd41fc869b0d2e 0x11d628185790cf6)))) (q (q (q (w 0x17a60f881f30ccd 0x186e43c802510f5 0x94412585950445 0x16a62d485848b2b) (w 0xa0e2cd82831bc1 0x160c2dd81ef1c35 0x19ae012883c8c9f 0x946ed46cf9082)) (q (w 0x3c1eb46fb98d6 0x15046a64721886e 0x1cf629d84748e5f 0x12423d4c07318c5) (w 0x1b9c06f814b003a 0x763b489290ee6 0x3972404c50914d9 0x4cc1cb48258b8a))) (q (q (w 0xd2c13348538272 0x30843864267856e 0x2f8c47248a784e6 0x24de2a18bd89217) (w 0x128424e84d90a49 0xd461a88b3e9437 0x13e43b18c530029 0x22a251ec4e309e2)) (q (w 0x54453f4a499b6a 0xb44185830f06ee 0x29fc1bb8b9e94a3 0x8dc11a85ad1062) (w 0x29447b884ad05a2 0x128c708831f107a 0x22d2528cc231492 0xd144ce4a6d9456))))) (q (q (q (q (w 0x2ae62ea859c94f3 0x206a585ca2b116d 0x22dc33c898f0e02 0x22b44318a2b057a) (w 0x218c2e8836b0baa 0x6bc455845b018a 0x2cdc45a8db3099e 0x294443c831f027a)) (q (w 0x1c464e82468e03 0x1c04256498f8576 0x19a40d747019492 0x29461e28ade9493) (w 0x29b256fc62914d9 0x1aaa59fc65b1022 0xa445b8b3f15be 0x195a56fc70105ba))) (q (q (w 0x176431484710592 0x28ac4c788b50f82 0x20f41b68377068e 0x22dc56f81fd0b9e) (w 0x2b7e38082dd0052 0x152c53f80bd0275 0x16b435586af143e 0x2a3c3f9830b046a)) (q (w 0x2cfe587831905a2 0x2cfc1b682bd192d 0xb4418c8b37116a 0x20f42e78adf10f2) (w 0x1cc38087df0946 0x19a445780c510c6 0x2b7e45687010fbe 0x22dc7b885d914d9)))) (q (q (q (w 0x31443c802910c6 0x1c0425184d11846 0x2b7c4568669115e 0x44406589ec94db) (w 0x36aa56fc1490296 0x16da5bfc31d0bb6 0x39525cec1ef03e6 0x2f6e2a98b9f8a9a)) (q (w 0x1b3a5f1c5dd1b4d 0x20ca367cb351662 0x32c76a80e105a6 0xbc2169c13d04c6) (w 0x9a40f681f104ba 0x21242ea8ee285e3 0x7b412e86851456 0x2d82602c85703e6))) (q (q (w 0x944184b61863e 0x7c419282f505e2 0x2d8442081ed001a 0x2d84334884085e3) (w 0x1f52418cf39064b 0xaf43a24325864a 0x7cc0f78d7e986f 0x13346af815a98a7)) (q (w 0x301442d80250ec6 0xc944268c530e8a 0x2104178879f1062 0x1c00887d516c2) (w 0x181c26e42f1801a 0x137623b85e8864b 0x1f563a282bd0719 0x7cc0f7800d1c01)))))))) (q (q (q (q (q (q (q (w 0x17d431e83ae9063 0x137633c84dc875f 0xf7a31ec543138d 0x154c2004b618786) (w 0x19e45b94c538a9a 0x7b4303859e98c7 0x11245bb4c9783e6 0x2f4a5bbc1cf0886)) (q (w 0xf5c25e4bd38a52 0x1ab4357865d0c5a 0x32be2998560993b 0x32de19d83471921) (w 0x2c460f981ed1621 0x2dc25280450239 0x2ca47438a470356 0x26fc1c681490296))) (q (q (w 0x1e4439586e70e0e 0xaf46ca8b970f32 0x442f0874500e6 0x188441b800d000e) (w 0x215c22d82f10b7a 0x340677f8e2e99e3 0x35362cd8b110c39 0x1d1c39385f519dd)) (q (w 0x262415885e1071a 0x44478f805d0496 0x7bc0f6831d1032 0x44006800705e2) (w 0x291c6c8838c9033 0x30dc6804a47857a 0x14c46088812986f 0x211c61b48138a52)))) (q (q (q (w 0x211e00680070022 0xc7427182d31305 0x1d1c2f2888d074a 0x20f41f8884719e2) (w 0x271c26e8cbb0c42 0xbc422d86390cf2 0x1714409878b0a52 0x3400380110f2a)) (q (w 0xefc523874485a7 0x442da85bb0bb6 0x7cc0f7800d000e 0x176c61b484785e2) (w 0x3400380110b7a 0x19bc25585e8911b 0x2234255cb9d0cf2 0x1e2c16988470c42))) (q (q (w 0x3400380111026 0x2234255883085a7 0x28ba255c8470c42 0x167c34b874709c6) (w 0x18fc1f885f30772 0x7b431c86210c6e 0x1e542e2826303e6 0x20f400680070022)) (q (w 0x314c61884208bd3 0x1e2c26e85e9138e 0x12ac3ca86790cd2 0x1db439589290f26) (w 0xb4c2b487730ed2 0x116c00680070022 0x4419187d485a7 0xe22255c00d000e))))) (q (q (q (q (w 0x375441984ab196e 0xb4c42d87730e56 0x281440c882e8957 0xbc42e2845b078a) (w 0x32822f4c2d310b6 0x17a43c5882d1562 0x138c6ea87250dc2 0x1d8c22d85690a52)) (q (w 0xbc42558a1309e2 0x4400382d310b6 0x379441945e9801a 0x13e43fa81ed0bd2) (w 0x12ac50984f10ec6 0x4400382d310b6 0x287441845e9801a 0x21344238621111a))) (q (q (w 0x284c27887630bd2 0x44169885b0956 0x20ca169c00d000e 0x17543a28c050352) (w 0x3400380110bb6 0x137442d44ab85e2 0x18e450e84ab0bd3 0xb32255c4a3109a)) (q (w 0x313c3a380450406 0x17446368a83164e 0x12040708073057a 0xc7409b879f0e8a) (w 0x4474983130632 0x7bc006800703e2 0x21341b682f110a2 0x12ae16984ab107a)))) (q (q (q (w 0x46c2978aa70001 0x3e3c00c88df016e 0x5245098569030a 0x1b8c3b6838f0296) (w 0x1cc15e85890e4e 0x16f42ea87450e8e 0x12ac42088311dbe 0x340038011109a)) (q (w 0x214441b81f303de 0x2aaa000c2f108b6 0x1d1403982bd1f0a 0x3a4c189831d0222) (w 0x3400381f10022 0x17141a382f103de 0xb4c1b6869310b6 0x98c00085a30c72))) (q (q (w 0x20cc18c8e928003 0x6169836d0002 0x353200cc15b0cd5 0x46e0f981ed04ba) (w 0x6164198cb505ed 0x20ca169c0e11d69 0x32c0708ed51ba6 0x12ae09e81ed03e2)) (q (w 0x313a102c96d0409 0x2a1c419466b857a 0x1f560f6833b068e 0x2112409c5431579) (w 0x1e7a40cc0011ace 0x10542bd48379456 0x21362628c22908f 0x32d441e83a5169d)))))) (q (q (q (q (q (w 0x7c419d834d05ee 0xbc4039800d03da 0x28ac4268832911b 0x2ac60008845109b) (w 0x331c558863d10b5 0x1d1c40c85db0e8a 0x442284c51abe 0x2ac600680070022)) (q (w 0x1b3c49b83031701 0x213442d4abd898a 0x176c3a28ab1157a 0x13146af87471032) (w 0x1c0088001108a 0xc644194819801a 0x1d1c3a28a2b0ce6 0x3400380111abe))) (q (q (w 0x7bc0f988191dbe 0x3b7c00c484d801a 0x346af884d10b6 0x206442081f303de) (w 0x1e3c5f382f4909b 0x17d451586411066 0xaf43a3885b074a 0x16f42ea866d004a)) (q (w 0x3b7c418883d0e8a 0x7c4310884d0996 0x21140f981ef03da 0x3400380110002) (w 0x1e8a426c8191082 0xbd472383690322 0x132c336883d1922 0x211413481ed03e2)))) (q (q (q (w 0xf5421b84430002 0xbc409e80850b76 0x18e412e8263059e 0x6442d8a2b1066) (w 0x17543a388191082 0x21342da85db0e8a 0x3400381ef03e6 0x138c2bc4ab18022)) (q (w 0xda255ec85b1626 0x97464882f5020e 0x20cc13481ed03e2 0x2af43b183191627) (w 0x28ac419888d1562 0x1d1421f885b0bea 0xf5421b87470032 0x16f42ea85db077e))) (q (q (w 0x210442685b50b76 0x21140f981ef1032 0x3400380110002 0x2c4c19189ac8033) (w 0x442286390996 0x7be16e85870032 0x9741b4810d05ed 0x7b400381f10022)) (q (w 0xbde178813d04d2 0x19c442080970bc9 0xc6416e88451662 0x431c81ef107a) (w 0x20f20f7c0190b0e 0x2cc459a88410176 0x1e542df831d10a2 0x20bc00088450032))))) (q (q (q (q (w 0x4400680071456 0x4442d81ef0f3e 0x5ba0f7c00d000e 0x216c3cf834701c2) (w 0x34003883d057a 0x2d221fc2f10022 0x16d61dc841f0826 0x18743ed84170169)) (q (w 0x1f6e0ef85b50b3e 0xb7479480cb1db5 0x10fc17b87db0f46 0xbc409e80850e8a) (w 0x98c08d85e1059e 0x442281ef1092 0x18e412e81ed03e6 0x1f5400680070022))) (q (q (w 0xd340c242f790b6 0x340f8833b068e 0x3e140a3418583da 0x2cb4420811909fe) (w 0x144458e8ca10902 0x1d1403982bd03e2 0x16f418c879f0996 0x4f400680070022)) (q (w 0x18e408d85e105e2 0xbdc59a81ef1092 0x5ba0f8c001108a 0x1e7c0f8801501b2) (w 0x17843a282bd0632 0x61417886390236 0x4442d81ef1092 0xbdc59a800d000e)))) (q (q (q (w 0x42a0f8c001108a 0x4f400380111846 0x41c4da879e887f 0xbc40f880cb087e) (w 0x46c2f08745057a 0x442284cb0c72 0x7bc42482f7030a 0x34003801110b6)) (q (w 0xd8c0c98ddc8237 0x164c5d68911152e 0x132c18c8ddf0bca 0xbb461541ef8a1e) (w 0x7c626583811222 0x442284cb1c3d 0x16040c98b3285db 0x143c4488f910216))) (q (q (w 0xbdc17681ee85ef 0x4412e863903e2 0xbc409e8269000e 0x132c08d86cf0032) (w 0xd8a0f7c001108a 0x1e54134825d1d1e 0x12ac00088450032 0x7bc41e811b05e2)) (q (w 0x44003800d0f3e 0x46c12e8639197a 0x3400380110e8e 0x6418e882e8033) (w 0x46c00088450d9e 0x1e7c2558a688033 0x19bc2f0874500e6 0x20f4012878b098a))))))) (q (q (q (q (q (q (w 0x4422801903de 0x4400680070236 0x352c3fa41f185e2 0x46c000884503e2) (w 0x167c20b840084d3 0x77c2da8ddd0b02 0x7ce0f981ed000e 0x7cc3d18acd1cc9)) (q (w 0x1fd428b82690676 0x1784167808503e2 0x97431c879f0032 0xbc4255813d04c6) (w 0x1e2c262866f0e7a 0x1c0f7883d004a 0x4422800d0022 0x1e2c2628c230236))) (q (q (w 0x46c0f7883d004a 0x211400680070022 0x14042bd40018002 0xb041c740198a76) (w 0x7be26284b48237 0xe6c1cc81f18a86 0x3c643a341f38002 0x284c3b487751e6e)) (q (w 0x250c2f9869b09c6 0xfdc0f98e310cf2 0xcec00083fd07e6 0xe3415e87450712) (w 0x98e2718a1284bb 0x1d1412e8b550ec5 0x1d147b3838d057a 0x35b212ec38d057a)))) (q (q (q (w 0x14a434d8ed30aea 0x284c2b484e309e6 0xfdc0f98e3108b6 0x431c83fd07e6) (w 0x974394892f0cf2 0x2f5c17f84b884bb 0x9743b186670982 0x41cd8399073a)) (q (w 0x17843a2425d8cf2 0xe3462282bd139e 0x1dcc3b4872b1876 0xe7426087631426) (w 0x18e41fe83f307ee 0x1d940008397147a 0x9740f98e311846 0x41f983fd07ee))) (q (q (w 0xbb6505876284d3 0xbde26484c10f36 0x13c46388ad10ec5 0x44409785650f36) (w 0xbdc25a84b90a52 0xd1c1c48729125e 0xe641cb82690f3e 0x1d940f98e310736)) (q (w 0xfcc1fe83f704ba 0xb44647425d8002 0x1c445f78e3284d3 0x26a41b783710dce) (w 0x284c2408773003a 0x1d8c65381110f36 0x130418c8a8f0992 0x9741b683910e86))))) (q (q (q (q (w 0x9a43b28a3d05a2 0x38c41cb839d0736 0xff41f983f703e6 0x28621c0cc230002) (w 0x41cd83971372 0x4bc3cd8a0b0ec6 0xe6425a84b90a52 0xfdc0f98e310736)) (q (w 0x1e7c00083fd07e6 0x7cc71882f70702 0x41fe83f307ee 0x1d9217bc3810f3e) (w 0x9741b682f717b2 0x199c17f8672887f 0xe6c1ce843f095e 0xbdc3b286790002))) (q (q (w 0x3144be869285ff 0x3847bc8745063a 0x14a4260876308b6 0xe6417f84bd0972) (w 0xfdc0f98e310736 0x18e400083fd07e6 0xe043cf825d06da 0x36d43cd82f70eca)) (q (w 0x9762ed876683e7 0xbde06880df0d75 0x126217fc4c10939 0x19a463543818a22) (w 0xfcc1fb83fd03e6 0x32d424f443f8002 0x1d12255c4e309f2 0x17443ca8c451b02)))) (q (q (q (w 0xe5c1fe85c50b96 0x140600083f307ee 0x31ac770800104b9 0xff41f983f703e6) (w 0x17844e7425d8002 0x167e2658c228b27 0x9945c5864f043d 0x32d46f289cd14fe)) (q (w 0x16d616883191da6 0x14945098ad9093d 0x1d940c186850956 0xe641ce85b504d2) (w 0x1e6c12e874500e6 0x38c41cb839b0432 0xff41f983f70b3e 0x7cc6358ee10002))) (q (q (w 0x41fe83f307ee 0x34742a5813a8433 0x1e52255c2d11732 0x13fc21445b5887e) (w 0xdfc06584810276 0x1e6c2558b3f14fe 0x31ac12e874519a2 0xff41f983f703e6)) (q (w 0x16d416883190002 0x17d46838c448c9f 0x345c10f46cf8be6 0x32c3108a4d14fe) (w 0x13c422d88f71232 0x38c23b3c2d10632 0x16d436787670c9e 0x1d8c12e8501072e)))))) (q (q (q (q (q (w 0x7cc10c86fb0eca 0x41fb83f307fa 0x28ac05d87448433 0x31ac01287650e86) (w 0xff41f983f703e6 0x8643cf85cb0002 0x31142ea89ce8177 0x18e421f87950176)) (q (w 0x31ac0128397073a 0xff41f983f703e6 0x176c57840bb8002 0x26643b2443f8052) (w 0x36ec00a84e30196 0x132c1c08499093a 0x1e7c000839b072e 0x140605d87630432))) (q (q (w 0x9743a28219106d 0x193e2668e708b6b 0x193c367ca050f35 0x273c2ea8795078a) (w 0x18e434285b5188a 0x38c41cd8397073a 0x1d140f98c6b0a02 0x1e7c05d876304ba)) (q (w 0xff41fb83f30432 0x372436745b58002 0x3a742ea8795078a 0x38c42da876502b6) (w 0x1d8c12e87450a02 0xe7410c879f0176 0xfdc0f98c6b072e 0x2ee00083fd07e6)))) (q (q (q (w 0x52a10cc53b1ac5 0x1e2a12ec1490bda 0x1e2a280c0ed01fa 0x1aca2dac1210256) (w 0x247c5f045ed819e 0x1ace1a6864f8d22 0x1b3e6ab8d150939 0x1d9e26589111121)) (q (w 0x15aa3d1cca9048d 0x1f6e22a87d589ea 0x29ca3fac03719b1 0x10f40554819868e) (w 0x17746d1443d816a 0x117456e8afa906f 0x21366a78d2a908b 0x1d5a428c53114a1))) (q (q (w 0xbfa446c52f089e 0xcc17f489188ee 0x1dea019c477006e 0x2aec17442ff93ae) (w 0x110422284ba923f 0x18c0208148888b 0x146c28480088083 0x26662868f2e92fb)) (q (w 0x26a605e80c10335 0xcbe0ce832f0349 0x34424d6c5dd0ced 0x14ec6cf49b583fa) (w 0x275e23285789373 0x283250cc5831571 0x13245824a0d8e3e 0x2946284849a947b))))) (q (q (q (q (w 0x3ab2534c5dd0cdd 0x13340b34ab1876e 0x31943b94ab9863e 0x36c3728a389577) (w 0x2b4618e8b30957b 0x1aa418185ab1701 0x1aba56cc5430d5a 0x2c166638af18606)) (q (w 0x19746bb8b9103e2 0x150c2628ad91627 0x27bc3274ad99662 0x150c2628b128c9f) (w 0x3ae45e64b139662 0x28fc271851500e6 0x11ac2ee88790af2 0x18dc41689b91caa))) (q (q (w 0x1aa41be8303088a 0x269456c8b130d5a 0x150c2628b31063e 0x2b466b38ad110ba) (w 0x272c386875b1f25 0x1b9c4838c3f04e6 0x205c3b987690e56 0x21d429485570386)) (q (w 0x3152589c4f11106 0x113c387894f18d2 0x9cc2b58bed08aa 0x241c39487731842) (w 0x13c436f86e50dce 0x1a247048600965b 0x116c22787410bfe 0x24a43c184f108aa)))) (q (q (q (w 0x1d6c1c64689920e 0x15ac3b9872b04e6 0x241c6108c690d12 0x2fb46c2468989e2) (w 0x1af434487690ad6 0x3a460481170d76 0x13c459689cb17de 0xfc41fc85248d13)) (q (w 0x10e420a8e549397 0x1ea42b44b2d89ae 0xe7c4a4849c9667 0x1dd4497858b1906) (w 0x1214460878f0f2e 0x2cfe22d86610bea 0xfa64f783e90f1d 0x186a156c2ad0145))) (q (q (w 0x21ea5a7c87b02b6 0x25c43c4b558cd2 0x2f9e2ec8edc973b 0x1ef2602c34b1e49) (w 0x30c64908c1199d6 0xf5422184371396 0x21f427185bd0006 0x21fc44485f51c22)) (q (w 0x30de2ec88870baa 0xc2435884471861 0x111e708887d0b76 0x111c1848b2d0d59) (w 0x38444e586310b76 0x2b94608444789c6 0x1ac464a81c5036e 0x384443e85bb0612))))))))) (q (q (q (q (q (q (q (q (w 0x18841f4863e836f 0x146c2118415036e 0x17d461b84471caa 0x198423c815b1112) (w 0x224424e887b0cba 0x16f45dd84cd17ea 0x221c22d85d510fe 0x384443e8afd0bb2)) (q (w 0x17d448c41b789c6 0x16ec2988b3e838b 0x1ac40da8309102e 0x322c23984db09ae) (w 0x1254018802d0766 0x17d415f87bd1776 0x22240e2862110ba 0xe7c2668bf502b6))) (q (q (w 0x21f422d84e3036e 0x21fc2ec88871c22 0x6d657e85bd0baa 0x272c0ed831f02d9) (w 0x1ef45dd802d036a 0x222442e85f5057e 0x13345fa887b02b6 0x221c70881b7073e)) (q (w 0x2bf42ea887f0bb2 0x110c49089ca836b 0x1ef40da83d517f6 0x56c44485f5057e) (w 0x2fd442e8e1110f6 0x175443f8003099a 0xe7c57e85d9110e 0x4bc5dd81b70766)))) (q (q (q (w 0x33fc53088c0836b 0x6de3588559102e 0x6dc1848ccf0b75 0x222472a85f50c62) (w 0x11e443d839f0766 0x12845a7865d0cc2 0x116c0da849b1942 0x17542ec887f110e)) (q (w 0x21745dd8afd0b7a 0x1334708887d17ea 0x220421f815a836b 0x6de44485870cd2) (w 0x3b7401484cd1abd 0x6de44481b710fe 0x3a6472a85190931 0x22245ec8f4b0a9a))) (q (q (w 0x291a0e2c4770982 0x21f425c82bf877e 0x21743ec8ad10606 0x221c0e2831f06da) (w 0x11dc26085dd0bc2 0x12e20e2cbd7143a 0xbec18186670b52 0x22245eb8a1d0cf2)) (q (w 0xfa60e284770982 0x153472a85191b6d 0x7141f48bd91e96 0x222433c84c108ee) (w 0x7140db887a838b 0x2f647a58b9e836f 0x20cc309861506ee 0x26945188e22838b))))) (q (q (q (q (w 0x168415881f50b92 0x1a4c2ee8d030cb2 0x147c68388811c8a 0x15345968e550836) (w 0x3cdc42e8bd91e96 0x38a20e2c1c51286 0x221c6b682bd0a52 0x106c68385a10bba)) (q (w 0xe7c5e843e987e2 0x177468185a1134a 0x174415e8cf2887f 0x21e421f888708b6) (w 0x271a21fcf3710ba 0x10fc29186210a9a 0x3cdc1b6885d07d2 0x186c43c8679038a))) (q (q (w 0x250c19d84e30aba 0x22240db891b0306 0x154c31a89c687d3 0x3b5c1ac850b1caa) (w 0x246c4a183e90ff2 0x6dc30d86791066 0x171466b43e99112 0x3d0c2b588810eda)) (q (w 0x13b4271850b1caa 0x32e221fc45b1066 0x148c1fc84d91a5a 0x9b4199843f1bda) (w 0x2f644e386210556 0x2474309861517b6 0x19e441985f30c0e 0x6dc30d855d0b0e)))) (q (q (q (w 0xaac13643339112 0xcae5ec89c70656 0x147c43c87530389 0xfa4140832b17b6) (w 0x6dc30d88331286 0x716199891b1112 0x186c0e28ad110f9 0x186a0e2c889036e)) (q (w 0xcae44481b715a2 0xd64271880b1429 0x1fe2199c6791bda 0x221c22d83331796) (w 0x28fc6c987d91066 0x222430d81c510f2 0xcce195887d036e 0x142c5ed8c591ca9))) (q (q (w 0xdf419943e98a3e 0x116c67943339096 0x221c44489c70c42 0x10844378772887f) (w 0x10fc2948bdb0aca 0xdb444481b70c36 0xaf40e2887f0b9a 0x21f4199885d110e)) (q (w 0x19e46f684e30656 0x332221fc8891066 0x1fe45e887d9134a 0x37b421f83e9147e) (w 0x186c43c86791066 0x21f40e28889036e 0xdf4199885d0656 0x3c6468d83308657)))))) (q (q (q (q (q (w 0x284c2b18173089e 0x1bb45b68769030e 0x2f1c3aa87511252 0xd643fc8eb909e6) (w 0x1f6425785bd1ea6 0x20cc66486730ce2 0x21e40e2887f10ea 0xcec2018529156a)) (q (w 0x205c5ec8bdb0842 0xcac49b887d17d6 0xcce44481b70c36 0x2174509884b188d) (w 0x2f3449480730ed2 0x21fc41983a5178e 0x2f645ed8421038a 0xcac49b887d09e6))) (q (q (w 0x6dc43c88890c36 0x1fe443c87d91d72 0x2f645ed842106b2 0x6dc30d832b1066) (w 0xcce1998b071112 0x16fc22d82ff1e31 0x147c48d85f305ff 0x18cc72288871102)) (q (w 0x21f421083330c5e 0x2ad449b852917b6 0x71443f832b17b2 0x22240db88790c36) (w 0x7162378f58836f 0xcae22e8a8b1cc9 0x42a199c11118ed 0x116c6ca43e98006)))) (q (q (q (w 0x121c020825c887f 0x1cc442814b1652 0x116c2e888750fb2 0x1c1c373885d057a) (w 0x111e3c889bf0f32 0x1256232846b1ca9 0x7fe0ff80df189d 0x230226cc45f18ed)) (q (w 0x331c0f844db8e6a 0x150c262865d1aee 0x132c5ce887a89db 0x383c78c45a9898a) (w 0x18ce2e086590be6 0x1cd62fa85bf0b15 0x158627889db0ac1 0x3b72437cb790b65))) (q (q (w 0x23c42b54919966e 0x316c6c683d691e3 0xab622482ac9237 0x112603480630d69) (w 0x205a48ec90d1205 0x2472490c11906fe 0x35b248ec43b086e 0x24de6af866f0bba)) (q (w 0x12d24edc91910f5 0x221250ac4c108ee 0x9760398f3d04ba 0x217418e8d8f1db9) (w 0x10dc50a8520948f 0x34da290c41507f2 0xc1c25e4a8b97b6 0x154c4e343078cca))))) (q (q (q (q (w 0x842464ae58c5a 0x2a62010c20b074e 0x4cc187420b8742 0x3fc5d343a185b2) (w 0xefc29489c4874f 0x253a54cc4b9096e 0x25244b14b2d8a5a 0x4147bd49638ff2)) (q (w 0xa2e145861e967f 0x359441680bd0731 0x2c1f4461f942a 0x2d3e33f8d6c87d3) (w 0x81a218c431129d 0x163c51d8c7b0866 0x1dd439b87730b16 0x170436f86e30dce))) (q (q (w 0xb1c18e8260840f 0x1ef4039819110ba 0x32c4198e650296 0x14c0278881040e) (w 0x349c43f8cb1077e 0xe7c1d888530826 0x34c46508499167e 0x20cc44188750982)) (q (w 0x1f642718bdb0806 0x1fe427384771b92 0x81e2a1887d09f2 0xe341c783711ce5) (w 0x81c0db4b3f987e 0x34c430f8ca0840f 0x81c5bcc4770982 0x3102103c83309c6)))) (q (q (q (w 0x2c143394b9d889e 0x28546b2882d143a 0x388424d4b058982 0x15ec0ef8e42973f) (w 0x251a5d3c6a70af2 0xee22ebc5830bae 0x1fba4a3c031083e 0x17b25ddc873064e)) (q (w 0x337425c45ed81ba 0x18847294bd19aa2 0x2fae15e8d95048a 0x2fd63f080d91001) (w 0x2342134bfb90f6 0x45c793408d8766 0x45c35a44278226 0xd343ff4c118226))) (q (q (w 0xc4c35186669863 0x419288568d47 0x44fa4c3783da 0x1dc605d877093eb) (w 0x215a623c3d31d09 0x11f44fb40018002 0x27de15e816e90af 0x72255fcabf17c1)) (q (w 0x52a0e4c1790a7e 0x2aa46e744ff89fe 0x146434e4c5397c2 0x230c6e788708d3b) (w 0x219451288c298b3 0x1f5c12a87ec944b 0x316e0958b8484ab 0x31961688a7f1131))))))) (q (q (q (q (q (q (w 0x3c607881030ee1 0x1f82081c07309fd 0x219227fc7df004a 0x2c3a636c863004a) (w 0x3d5c34a4c918baa 0x1a9c76486990836 0x1a7234ac6130cf2 0xf4c2418f611eae)) (q (w 0xddc2eb86950b76 0x32442c18c8f0626 0x16ee3098679046e 0x184c2c185d50b35) (w 0x3d5c140822e8baf 0x32442c185d70842 0x8be00785bb05ae 0x8dc11780571675))) (q (q (w 0x21cc21f88d0845f 0x343c3b8443f91da 0x175e74c85988b77 0x21ec4628aed1001) (w 0x46426c46959152 0x1f7c40d87c11392 0x1ef234ec863116a 0x25d444387d90e2e)) (q (w 0x217234ec69d1d72 0x1fda353c8870ba2 0x1c5e431887315da 0x22d44768aed1019) (w 0x1a7435387170ba2 0x243c1cf81f50d2a 0x166c141827b0156 0x185c2b8856d0b32)))) (q (q (q (w 0xbec5a3826d0d5a 0x1cfc351865f05ae 0x16cc241810f1a32 0x160c26580c50baa) (w 0x8bc00782371922 0x13c1e983bf0002 0x1dc42dd805300ae 0x286469e8d0680a7)) (q (w 0x14c26880c51d32 0x1dc42dd83d31922 0x43e18f8d1880a7 0x2862117cd5f00a6) (w 0x160c74c85d7181a 0x107c68342fb8baa 0xb5c4b5441f884a 0xa4c204894e884b))) (q (q (w 0x30841c783890d22 0x3094192440984e6 0x3e52192c6071d36 0x139c70e45bb824a) (w 0x175e20385650ad2 0x82645382b50411 0x234acbe50919 0x325c000469d98ce)) (q (w 0x21e13c80868d4f 0x11d213cc12f0b69 0x76c54245b58a7a 0x86623e82188e2f) (w 0x33321c0c4cb0701 0x154c48e48a78a8e 0x25ae2838bac923b 0x2ac2542c55916ed))))) (q (q (q (q (w 0x172451a4ab1820a 0x10e621c8520946b 0x26d2290c3c11119 0x3a94632488d8b86) (w 0x26264c48f6496ef 0xb92036c2bb00d9 0x354473d42e5819e 0x136603784d8975b)) (q (w 0x16220ffc06703fd 0x18ec1d745898b9e 0x18ee070897e875f 0x28a204cc1d0811) (w 0xa7e05a80ad053e 0x25fe3f780e11111 0x2f961a3848713b1 0x21da04ac095065d))) (q (q (w 0xddc5d748778cfe 0x30360048770975f 0x86a5c3c25b170d 0x1a3210dc3990736) (w 0x11544b4439989a6 0x14005808489a7 0x14442658b1c810b 0x2c762a1857a92d3)) (q (w 0x35ea60ec5431ac5 0x17746b34c2581e6 0x37742da8ea298cb 0x9445784cb0a2e) (w 0x64c61545b5917a 0x3a8c2328f910ece 0x210c2da857308ea 0x22f401288af0996)))) (q (q (q (w 0x16d60c9892288cb 0x132c28b84650b02 0x119645e8025115e 0x18e40ad8dd71bbd) (w 0x22bc23287671222 0x16d2232c8bd004a 0x131428b8b1d0a2e 0x30444a45b588ca)) (q (w 0x15142b9890f033a 0xf5c0f74545898a 0x19742a281ef9aee 0x145c20b84190d2e) (w 0x105e1f884c50e7a 0x119426285171af1 0x105c48e8ea28833 0x1194262873d0832))) (q (q (w 0x35dc6ce44178b6a 0x1b7a20cc65d07e2 0x1ea450944658c76 0x97c13282ce8a8b) (w 0x15ce18f8ea6859f 0x7ba2dac91d0afd 0x357c49b81ef8cba 0x13140398bcd176a)) (q (w 0x2e9c0bf463b8a86 0x1ab40d983350182 0x363433f84e10d52 0x3a846cf8b4308fa) (w 0x13142a18579123a 0x197418186ac8183 0x131425d81f11662 0x36c407417f8a86)))))) (q (q (q (q (q (w 0x21cc27185150c76 0x22dc32585e30af2 0x331c2d58d651ada 0x1aa41f884c51ace) (w 0x2cc20d9c17f0a86 0x6cc0f8c7ef063e 0x359c56c83d68367 0xfc40bf81b31aee)) (q (w 0x39920bfc543098a 0x7c409e897f1536 0x77c3e684c51846 0x22dc750891d0afe) (w 0x150c26285110a0a 0x26e429341b389c6 0x1aba0f8c4c5105a 0xc0c19ac6ad09da))) (q (q (w 0x7c42a18d671662 0x15ea0d9c5430366 0x150c26281b30182 0x15ec20a857e8183) (w 0x3060bf80c08367 0x5fe47186691189 0xc74060887305de 0x173c72b41f190e6)) (q (w 0x136e26d889e85df 0x238a270ceb511b5 0x2ddc09d86690db6 0x203c002800306aa) (w 0x32c06d8cfb05e6 0xc6446287ef10b6 0x2ca209dc1b705a2 0xc3c59b82251d3e)))) (q (q (q (w 0x51c51a811111c6 0x1d4437387070e6e 0x173c09d8a6f0eaa 0x1cc11d88db176a) (w 0x231470887ef03e2 0xc6426588b7098a 0xdea09dc1b705a2 0x23140db813b1922)) (q (w 0x13140bf413b898a 0x7d44948a9282ff 0xaf40a58c4f0dbe 0x1cc40888ed0ba2) (w 0x175470887ef03e2 0x4ec070817f0b06 0x132c45b8e110fde 0x22dc09d80e109c2))) (q (q (w 0x38443f781f10996 0xb4c61181b68277 0x4ec70887ef03e2 0x4ec611417f91b6) (w 0x385c4b4882a89c3 0x14443728ca1118a 0x364177880f0e0a 0x1cc15e84e11112)) (q (w 0x7c446d8e110fde 0x1386065817f116e 0xe7c4ff8a751469 0x144465084a1118a) (w 0x238c44480d9101e 0x7c447683371846 0x236c09d8e110fde 0x1384065817f116e))))) (q (q (q (q (w 0x308c626888889c3 0x173c70887ef00e6 0x138409d81f111b6 0x13b60f882bd09c3) (w 0x77c23885110b01 0xaec7c387cd101e 0x23b461184e11112 0x1fbc0f8807309da)) (q (w 0x5fc45b88db1c22 0x1c1c177417f8276 0x5fc6af837a83e3 0x304462413b8276) (w 0xc645bb40c18276 0x5fe2ea837a8277 0x23b2270c2d91641 0x21cc68b86290ba2))) (q (q (w 0x13b42e788da89db 0x1d52276c37b10e6 0x3ad22d5c8df18ea 0x24aa0f3ca2f03ce) (w 0x17641bd463b88b6 0x1ea6314886e8c97 0x154633f85510d59 0x1c5a421cb3706f5)) (q (w 0x7ec35e471789c6 0x2adc18f884290b7 0x192c06084850946 0x1940f8873a8c97) (w 0xa6421f41f19d2a 0x20d43cb89f31d5e 0x1cec39987390e0e 0x1aec71d81e71c6e)))) (q (q (q (w 0x25d407380d503e2 0x13b445288e9074a 0x23b415e80c111a2 0x21cc46d81fd0c96) (w 0x14c42b9882a887f 0x210e06088d10a52 0x29520bfc17f087d 0x1fbc06580f915c2)) (q (w 0xc64088811916ee 0x3044688531036e 0x2e41b88626887f 0x1c3c35e8a6f0f1a) (w 0x19403586f11252 0x1da427284ef154e 0x27045cb85210ee6 0x14c421f8cff0c76))) (q (q (w 0xaf427688a511d2 0x238c64888db10e6 0x304468845b036e 0xcca035c64b11da) (w 0x20ac6b8892700e6 0x32445da845b00d6 0xc64168866911c6 0x304468817f036e)) (q (w 0x192c47684ed10e6 0x238c59c88da8173 0xefc1e282250b12 0x52c5418b270dc6) (w 0x2e432588ed057a 0x21cc03980c111a2 0x5fc4de897e82ff 0x121425187ef09a2)))))))) (q (q (q (q (q (q (w 0x1aa05cc0b90182 0x35c44f18669074a 0x5fe05c813d05ba 0x1e5c4f98e031d5d) (w 0x1ccc39c8707106a 0x79c35d8e370e76 0xaf41d28e3b03e2 0x18845cb41e788b6)) (q (w 0x79c0f8c8db1a2e 0xaf427688a511d2 0x304468845b10e6 0x2e4421864b11da) (w 0x5fc44480d501ce 0x29ba0bfc37b0196 0x13b442181f11c76 0x234422d8873057a))) (q (q (w 0x2e432588ed0182 0x5fe33488e302fe 0x35c46488bb500d5 0x19a4471817f036e) (w 0x26bc035c0b9027a 0x238c062806a8173 0x238a05cc0b90b8a 0x340c59b88db1cb6)) (q (w 0x1ac11d8bbb11d2 0x209205cc0b911da 0x23b44718bb508b6 0x23442f185db0bc2) (w 0x1cca0bfc06b0182 0x17840bf88db1bf2 0x1344705417f80d6 0x1ac06084850946)))) (q (q (q (w 0x2e4070817f027a 0x2dda035c06b012e 0x3a5a05cc15902be 0x19945ac41599076) (w 0x59c0b68e97074e 0x1ec03a876482bf 0x4b4091876482ff 0x7c606088d083cf)) (q (w 0x4f4744810102bd 0x4f47448b7682bf 0x381c16743338202 0x344c0518415015e) (w 0x2c245c383691436 0x1fd40ca89cb03ca 0x370453f8c3d176e 0x48409584df14f6))) (q (q (w 0x4040ac8e9705a2 0x54c0aa81f10aba 0x13345d9815f0666 0x1ac5a888c482a7) (w 0x266a0a9c153116e 0xbcc17a833b03ea 0xf744c141558bea 0x1cc6ff814a82b3)) (q (w 0x13ac27d874882bf 0xc2c1128c7c832b 0x29fc0fa8b3d06ea 0xb445268b7719f6) (w 0x161c11d88410632 0x2db43d68b1a83cb 0xe942e781e4859f 0xb4c43d8073027a))))) (q (q (q (q (w 0x1b9c039814b0196 0x6a44af88b883cb 0x38406d887b1002 0xcce2c3823b0196) (w 0xda60f2875514dd 0x28ba199c8c50666 0x10ac02186b50dae 0x1cec3aa889f1476)) (q (w 0x223c06880df03ca 0xe9e19983a5117e 0xf161e485fd1df1 0x32aa1e5ced90795) (w 0x162c2fa84630576 0x1142fe87090e96 0x17fc21583c50796 0x1d543be889f1476))) (q (q (w 0xe9c0f281a90e76 0xb4c43d833306d2 0x161c45f888f00e6 0x293a0f2c3a50b9e) (w 0x11741d280710b9e 0x1cc47943339176 0x2f6c6ab80cb06d3 0x81c41684c10a52)) (q (w 0xe9e088887908ee 0x237c03080471e79 0xbe2023c0df1db2 0xa6c023848b0b56) (w 0x253c634838d052e 0x14ac29783ef0e1e 0x1ebc62f8c0e808f 0x18649489850ed2)))) (q (q (q (w 0x1014607840d0ed1 0x186c03580610912 0x8f2030c87910f6 0xa5c0398a2f0042) (w 0x1bd43888c69071a 0x1c1c1398f3d05ee 0x21d4441872b0dce 0x21e40358c210916)) (q (w 0x221a010c87b0c36 0x237c4408c930a8a 0x14bc29583ef0cd2 0x843b981c30a52) (w 0x37c03088751106 0x21ec30d806b0916 0x39240e1402190f2 0x1ebc373892f1e7a))) (q (q (w 0x34406f80210f62 0x1ac43a88830916 0x18443c887b0c36 0xfbc76c81448043) (w 0x11c297852b094a 0x9cc79e81c31842 0x1cac37387690f5e 0x843aa8929130a)) (q (w 0x21e430d806b00c2 0x8643d88751106 0x11e0a28f970295 0x14ac1f784590fa9) (w 0x2f22030c8d70a5e 0x205c1cf896300ba 0x6d42668cff0942 0x111c4df892f1292)))))) (q (q (q (w 0x116c32387910f2e 0x17d42e6823b09f2 0x21ec27182bd036e 0x205a0dac879040e) (w 0x26ec70b87f912d2 0x38443ec872b0dce 0xa5e08c8abe847b 0x35840ef881713de)) (q (w 0x213c22687bd0b02 0x1cc11e87991182 0x21f470884cb0fb2 0x138c103887b036a) (w 0x6dc44085f50b9a 0x2bba0dac879057a 0x1cc43d823d0f62 0x132c15e866f15b2))) (q (q (w 0x21e40db8e110fb2 0x21f422d8916847b 0x17d42e681b5047a 0x6d644082bd036e) (w 0x26fc43e889f1a91 0x191c3c787911876 0x8f60db85f50b9a 0x23c147817b0f3d)) (q (w 0x694389803b0112 0xcfc1a586b5033e 0x138c36b83ef0676 0x1a2c0658c1901a2) (w 0x241c6fc86cd0bfe 0x220c41989290eea 0x6dc2fa85cd10ea 0x2f7)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966243),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,8302021240249378316448),(14,1589821251701121029),(16,529902416523847099283402989593),(17,508960090515537961),(18,16979255381),(19,515044718533180521813973803150),(20,1139537711398584407),(25,118211795525765),(26,116561924366485),(31,876630),(32,153934245339143),(35,123622995624126564679229460),(36,515036255277630428717780181132),(41,4868350302393597678182380359270532),(44,126457663250599),(47,1261021641035620359),(48,1010265462141191375150966825026),(53,138546787311701),(54,3837107434709196111889),(66,92369178484873),(67,1207024624592855044),(70,71334740884036637108084869),(74,5111711973283744732749792606847120),(75,92914571714612),(79,932341340871843994),(80,113260906021007),(92,977382286357110921),(93,80273342496881),(96,16913277052),(98,1892521),(99,117661972979867),(107,122414069709916001290829830),(116,1261054627659587589),(120,1080963426908545158),(129,6567716492309864587284),(135,15504023705),(141,175929444237329),(142,25994340227052891329839108),(157,12147933332),(161,1261054628464893974),(167,57732997103667068974366868),(169,138550613057660),(170,3732411555168788437774706762621020),(172,29319845709409325596966921),(173,1139536064345866327),(175,454910294360268820),(180,4462664967282427803512542579458180),(183,270242368672964628),(184,2150128559605231334346751075393563),(189,312052889254390406609415104632931131565349285629599769),(190,9224371956933029240979),(191,9297848144166682435708),(192,68010120971497080356036754),(194,117108928127037),(200,62870636581021727692275848),(202,20771459326487225480858085001590751248),(212,8412530502476195242009),(215,119302783664152),(217,1013431976446238880),(218,54405831306241664187007017),(219,12080611380),(221,279805884528780543951089467400),(223,67405731727066671241920652),(224,8781695141206178652345),(225,1585335794821480533),(226,9335137996364336988305),(228,68010157743385838343037070),(236,9335178533160036696237),(242,7895661374394757095449),(243,9298127371192272715900),(244,12987647376048819806288),(245,1139543212245549244),(247,75868581696523863552876750),(248,16912449632),(249,968354193227153521),(252,10920940921525658525704),(255,31435797935115607229014021),(258,1878056573507633157),(259,968391029953372212),(260,539070414997285363182006972952370163187792),(261,186923486978125),(268,1013430327178879111),(269,65289927088808932613865604),(270,810742502202318980),(271,1026915284316102788),(272,1026919682362613892),(273,1026919682631049348),(275,2150190453584585897409895756611588),(276,89464348038143194538647559),(277,1324114368627269638),(279,72544072604083979556110468),(281,127006345175209),(284,1035923583082487942),(286,445692570023766165079481253929),(292,576945348234292206862297530521),(297,968375086901174407),(298,911196410662007376466395594776),(299,13577312605487772336169),(300,3910993502291873857566),(302,446496990489709761856502486681107944407065),(304,828756900778885270),(305,193528878473313),(307,4612154417530397818888),(308,139103389237429),(309,4169401060401426366472),(310,102266259734690),(313,1711543788650594349),(314,193520556818511),(316,84122774044758),(317,71335183677961894102442152),(319,1085498367650955437),(321,71335183677961894102368397),(325,1135037413527748749),(328,732949363142068955020605325318),(330,10551960975468025602070),(331,34155364407820619358609416),(335,515045321926098099812703469702),(338,113260906135695),(340,7047444454062500708488),(342,131402243891334),(351,7342313101424769441817),(354,8892168410377017901201),(358,32040297639329678275895302),(359,1607853794032132156),(361,454910295165706265),(367,130870057134768111030018056),(370,391842307055493139),(373,1139543212245614760),(374,524930707393739126153064914969),(375,10920927384338698674184),(376,1335320),(380,4612122914322164924436),(381,4685803660875844981924644397580420),(383,34156139364759488915292245),(386,508962286787174429),(387,999917328065257639),(394,797170121071312916),(400,1044928033289609351),(402,9335137995816192155860),(405,436899743067701265),(407,623988277361513036796581281932),(408,1603338648727232548),(409,564565339024565516764923109393),(410,1049462423135379646),(411,16175128792),(412,75564874335441879278280861),(416,1387177408666705956),(420,175924880678941),(423,11363433064927097757716),(424,1387177408263987241),(426,851279847053607069),(427,1139514621721690274),(428,1139514621251829917),(429,544749234551770163685759361172),(434,508960089911500829),(435,138551150149788),(436,3579091739244912386068),(437,1900697),(441,8227684750022807035924),(442,105014904504479),(443,12819202210),(444,999894786331918495),(445,138553901154391),(448,1013427028241186973),(451,1441214007326769197),(456,80273342496835),(457,548888),(458,14295695513),(459,887298196832829572),(460,1711436584253612092),(461,950348591616016516),(462,124804368744580),(464,118209849376915),(465,3657466509564609364549745593785629328673931268),(467,532368622133642857777891319831),(470,12544240884268098854917),(471,6653432572926306143529197095141425),(476,116561924366468),(477,125358017388676),(478,125358554259588),(486,1040450275608510671),(490,117661570228358),(491,126457663250566),(498,15089733919008555704326),(500,810733705035423879),(501,8449568153646822473861),(502,1445724206372921404),(503,15053020595190753755202),(505,923326993851793540),(507,932334193106534532),(509,126457663250575),(510,986377388634980484),(511,9335097462319832858797),(512,119860593524899),(515,193520556818509),(516,7708107968795103873711117114556476),(517,15089945617330315075628),(520,4612194980717128024093),(523,1139537164662710374),(524,9261301474976778084557),(527,127008962617485),(528,16980222140),(530,105015374389413),(531,262463237929012188375112933380),(532,1261055726500126740),(536,2150158271677700482952799449350159),(537,12987985065750416711748),(538,13577312602189103489072),(540,9298167940976609992911),(542,7637744768020833730696),(546,1076479072627450006),(547,7484654852942101866308422898974748),(548,1787965337627672585),(556,123314603042287727034376258),(562,1265558229099126809),(570,1139534415682822360),(576,711649014467035166),(577,981902380739747986),(583,3394583752918306299924),(585,92368641335345),(586,8892344073304956895284),(595,1540353673946251286),(597,4564072054775706186481619810009222),(598,126458064986196),(600,111225787599531549271654441),(601,107598567396306944564469796),(617,193520556744781),(618,1008923978503626904),(620,4169432572404678443025),(621,279807093713003214743483523097),(622,139102651064483),(623,125906229338245),(624,104464276201619),(639,1139528367697231896),(640,7896021699202881994838),(656,53332153065494),(666,32040297639339025064321033),(667,139100570427554),(674,4169401060402500149270),(680,14698397855),(688,4612122919273994256444),(697,14899470489),(698,1139537712002646173),(706,15436906723),(708,15680241424942858838024),(713,76171182104325591764861097),(714,4807386692408058821700975837905028),(719,15101239477),(724,1013429225250955316),(728,1080985970789564566),(729,130857454854370),(730,8302034751048260378784),(732,11843318662559812943920),(733,55616491376532992417734791),(745,76473081297118850762317849),(747,7139717697535322645810782765695020),(756,118211795509372),(757,881501563393400291938766487556),(758,14499438108649850052614),(759,1878047777884643353),(760,1387177411485278249),(763,13134590744420476887108),(765,309519165997544756919495245870),(767,1531292599561445461),(768,13429734148748914294828),(769,13429788193594314162220),(770,307042076661112988414421516332),(775,3837359668175239938065),(782,1135039063399170220),(783,8191322759755786788996),(787,1648378493358686254),(789,1139543212379906261),(793,596757224307729165822729093205),(795,1080995317645164718),(798,139104194666711),(805,1135039605570723925),(807,54407417829821393318674473),(808,9335178533160573698257),(821,34155991511547983381561352),(836,309517049934616048952525709337),(841,1139542662556663982),(842,3136252770294190866452),(846,15571148963),(849,8818561596209619058838),(850,1085492869488894133),(851,139103590449315),(857,4612194984565083021341),(858,1787965337157812228),(859,68725651185684),(860,1878069771674361916),(861,1823994134176776196),(862,1842008532686258180),(863,9924825742699498405954),(864,229252201357332),(865,209463139803204),(866,563000536660877337),(867,11843318661460032880688),(868,277331515939669825596911108140),(869,51682885181447),(870,229254349103172),(871,8597155632980245651604),(873,3481873),(874,34156065573279591496491028),(876,8117540287063797440669),(877,1040432680939151519),(880,3449113),(882,3514649),(883,3547417),(884,3416349),(885,3514653),(886,3547421),(887,3383583),(889,10810269458237556883522),(892,279808000370424893023302664236),(893,9335034403677772824780),(896,14228332628),(897,3481897),(899,3547433),(900,14499618272979467206722),(901,14794766178158820032578),(902,1783483730447679532),(903,14942340130748496445506),(904,1819512527466643500),(907,6936682920978659975261),(908,4612100382582011887636),(911,3547445),(912,1035947775090065607),(917,3547457),(918,3252549),(919,8302007728900203085969),(920,12101532540045589946385),(922,13134644792563942072388),(923,3481929),(924,3514697),(926,1139534415481471191),(927,127558852845743),(928,14610298737421724516418),(929,80273342496875),(930,756685010740740136),(931,1026900988382969956),(934,229254349103124),(935,563009333827960917),(937,860291444757594268),(939,3579091736498750930966),(941,1783483730783207455),(942,5756068766865921843224),(943,262472003637517751443241058334),(945,954843394345042004),(946,1134987379439861884),(947,1139542662221308052),(951,4169401057654996279327),(952,131951194325124),(954,3416421),(955,3449189),(956,4612140928722553610269),(960,14906410421716219543593),(965,963850593599782998),(969,3481969),(970,1035908187637710950),(973,684627416702812184),(974,1008886589873487968),(976,117110136406149),(977,31433842382078812268707848),(978,684620819028484120),(979,209464549187676),(980,132506722295998),(985,7707882691215480920226931841933372),(988,1445711009750097961),(991,1387164214594281513),(1001,1139543211641372845),(1005,193522435891277),(1006,138548934582325),(1013,117108659953811),(1017,12752167047),(1018,990910679572848773),(1022,68915560935102388437680265),(1028,120410818732189),(1029,1878140145451573316),(1032,16175128802),(1033,123709488275606),(1036,4611924729000525725704),(1042,12101573075742046683204),(1043,12987985065750416695304),(1046,122060220833942),(1048,127558852722851),(1050,1878056573977665577),(1051,1085493419445952708),(1052,1878060425221546020),(1053,99517144924293),(1055,118211795869846),(1058,436899745416683537),(1059,8302034751047857709216),(1061,1974441),(1062,279807093676109712850357092372),(1063,1657393389933207569),(1064,4169428084752130498582),(1065,968382232652865668),(1066,1130504673687732372),(1067,1139534965237276850),(1068,1878069770868924493),(1069,123615100264526885496700934),(1072,911158024905830677678376951847),(1079,130857454854334),(1083,132506655138011),(1090,12101532530699741241369),(1094,3800484180133484503060),(1096,118211795779732),(1098,1035946675980648595),(1100,828760199515095190),(1102,7859069664260307075112),(1105,1035926876180766772),(1107,127008694231247),(1113,1955571067137260986388),(1120,13577312604388730732585),(1126,1441214007326769193),(1135,15089828501747556081668),(1139,1711436585125765173),(1141,14647106646730057334788),(1143,12101573072442370629640),(1144,3579082725447514112020),(1146,104465954152598),(1147,563009333223923732),(1148,46733740654612),(1149,34156139364759487774007332),(1150,3579060201952221798408),(1151,12618009843414641926169),(1152,1387155418501259289),(1153,972895731106570438),(1154,3383639),(1155,3416445),(1156,563012082338471996),(1157,1657456611449176112),(1158,15973728467),(1159,544759509646406076895413289100),(1161,16980476124),(1162,56826191963905616159858828),(1164,1085468677346353204),(1165,8486502193434690511054),(1166,118761685917903),(1167,762636354053312221766629105700),(1168,7047466931922221080599),(1169,16980345020),(1170,101166211129494),(1171,101167016435862),(1172,3416405),(1174,9335137996365948010692),(1175,3514721),(1176,2892097),(1177,436900846270644272),(1178,1711436585126027349),(1180,783720904035393689),(1181,454892702174224404),(1182,3449173),(1183,194067829268500),(1184,28723101744),(1185,16980476092),(1186,57429843203460139597349006),(1187,14228693133),(1188,689132662241525788),(1189,61151627840759840220177423281523654704),(1190,76473819383094722090934476),(1191,262470492037476332793191841836),(1192,828760199313670279),(1193,846777897163399315),(1194,959370087072440467),(1195,89469365773264254690205732),(1196,104464947290247),(1197,228704928890960),(1198,104465953898643),(1200,21476401200),(1202,1139529467276009619),(1203,1139536062198382754),(1204,123709353615517),(1205,9335101965918990434517),(1206,3416373),(1207,1139543210634739869),(1208,14906410425567597281333),(1209,187472437223453),(1210,382843355278901268),(1211,2924885),(1212,454916894853079057),(1213,1139511872942481541),(1214,995412629462950021),(1215,9297969744653746610197),(1216,454896551270416425),(1217,3579082728199984545812),(1218,3514709),(1219,9297843613625530097688),(1220,70124708129151753072550024),(1221,116010826121366),(1222,9335065933273479381197),(1223,3837202023496584298513),(1224,1008908031625003048),(1225,1139548159779184797),(1226,209460992057364),(1227,563000534983155732),(1228,8892344072205713907872),(1230,4169419057209629024276),(1231,1711436584387575837),(1232,176475643224084),(1233,13171484234767120736297),(1234,12415565848),(1235,116560648372248),(1236,6936696433976968110220),(1237,163283181535252),(1238,132506520846520),(1240,21476401212),(1241,4169432568007705804836),(1242,3837377668280903606292),(1243,4462669911486872350414054800654482),(1245,175930249445405),(1246,15571026101),(1247,3449161),(1249,3837359667078345834504),(1250,3837359668177857462280),(1251,16980492510),(1252,83572547723273),(1253,1135030266232430748),(1254,64382089111547529435299997),(1255,76171182117838041390874820),(1256,623994324093810174514053849224),(1257,950360688592978068),(1258,3449129),(1259,8892344075504718643407),(1260,229256563753020),(1261,1085485170289967156),(1262,563003285909930044),(1263,623994323909329235074650570885),(1264,4612194980715181514760),(1266,208915598639157),(1267,563005484933226549),(1268,13134545706772720951337),(1269,30528771529023405016031257),(1270,828761847910023316),(1272,137454121795771),(1274,10939580516),(1275,508939745993367572),(1276,3136216737647002025992),(1277,4612194980717128286268),(1278,563005484933226556),(1280,15503777959),(1281,23689936956),(1282,34155733464315227883773977),(1283,562996687229329433),(1284,563003286044188692),(1285,563003285439946777),(1286,238052656455700),(1287,34088417525789),(1288,34088887427092),(1289,193521630584924),(1290,122060220833990),(1291,563003286044246076),(1292,127008962543780),(1294,15571017941),(1295,138000387637410),(1296,37783101282034714451288105),(1297,68726724927536),(1298,732933046702085125956226564104),(1299,75566719199019674828529817),(1300,8449599696438547423365),(1301,563012082606710825),(1302,153941761531912),(1303,186923755470933),(1304,810733700538114069),(1305,4612194980716322463769),(1306,12101528030948404568089),(1307,562996686692261908),(1308,153934379556884),(1309,12101519014403300991001),(1310,127557778710681),(1311,1026919676791791668),(1312,153941761531924),(1313,21476286526),(1314,103366442524836),(1315,972876481397424168),(1316,119303924514840),(1317,1031425481885720733),(1318,12148048020),(1319,3837359667078345818120),(1320,8080646798916378140820),(1321,54407860551667615931891737),(1322,436900847076155412),(1323,436899747094724628),(1324,8191327264457945718919),(1325,508960090381525012),(1326,131956697014313),(1327,229253879308365),(1328,3023201),(1329,34156139369260889183748144),(1330,1589827848435712068),(1331,3837359667078345834564),(1332,16175112408),(1333,1481731011212910617),(1334,125358553358420),(1336,4169401060405453291540),(1337,2213847999418284015624),(1339,10920981453922841731110),(1340,4169419053360532922388),(1341,846777897163571333),(1342,594276508710383447080162173040),(1343,828761849185280148),(1344,180871340670984),(1345,4169401048307872243732),(1346,7933032301282316247190),(1347,12617949348),(1348,92368640614409),(1349,75566756097007576537268276),(1350,3579082725447514095624),(1351,12752167062),(1352,9335097462319832473764),(1354,4169432588352093732872),(1355,5132016674271986428058218142269592),(1356,534855084482396673157794234376),(1357,154487558414356),(1358,414377896640151560),(1359,1080995317645107374),(1360,1711436583582441549),(1361,176480005619772),(1362,414377896640167956),(1364,2629913),(1365,270242367599198228),(1366,279249566853939220),(1367,153941627314198),(1368,69218862224589580804358277),(1369,176477790969876),(1370,16980492478),(1372,959354691829022868),(1373,194069506990109),(1374,1932090972137824281),(1375,4169234399177667166216),(1376,11843025890646184722440),(1377,563012082338594876),(1378,208915598770229),(1379,1261037034399662085),(1380,10920927384338228887560),(1381,66498779238544706425299091),(1382,154485410668564),(1383,270245116378267668),(1384,123709488005172),(1385,8449599696438547349637),(1386,137454121820307),(1387,4462669903023358581927225664348293),(1388,128108608626903),(1389,235299515310100),(1390,176478126571600),(1391,10331005443125257904136),(1393,1040435979876712623),(1394,139104395911375),(1395,127557644517529),(1396,66499000599473590939918484),(1397,436895898468261917),(1398,68725181423645),(1400,130856783388823),(1401,235851754471441),(1402,563012082338594869),(1403,563012082338537532),(1404,436899746759016496),(1405,175925887311889),(1406,15571001497),(1407,16175005865),(1408,15571026073),(1409,15571017881),(1410,14899929301),(1411,12416393268),(1412,76169374120719644240347284),(1413,76170148564171179724021801),(1414,4612194980716322660377),(1415,1900725),(1416,127558718431395),(1417,4523509710237489223631080498995225),(1418,972895731307806868),(1419,563012082607030357),(1420,563012082606972957),(1421,1711436585461653564),(1423,37782916828106975731023932),(1425,1085498367650930864),(1426,127557778972856),(1427,4169180355983011160084),(1428,10920940892388331929625),(1429,10920981424784978264089),(1430,17614238573113873849913672600012554271),(1431,1878069769794723860),(1432,15101255864),(1433,3579091732647842619414),(1434,15101239480),(1435,16175128760),(1437,127008962560166),(1438,963857191877664901),(1439,6490680590218210865775342847918111),(1440,12617949317),(1441,1013430327178879174),(1442,118761685827731),(1443,137454054523039),(1444,562996686692261913),(1445,109413756452999),(1446,846777897162416149),(1447,1080990369306075342),(1448,14429888665),(1449,5132068672287809267906468764098770),(1450,117659824611380),(1451,69521019982594984262156422),(1452,65288783476258500376731781),(1453,576949881743031782161312530582),(1454,4612194982366664163413),(1455,9335133490566693347532),(1456,12101532543344930578500),(1457,8892344072205848141984),(1458,8302007725051778171037),(1459,8892344072205176668317),(1460,8302021240249377882269),(1461,16174743721),(1462,3481957),(1463,7969822190145161576581),(1464,127008962707640),(1465,1139548160853319868),(1466,1603336998385786921),(1467,101167217688724),(1468,999920077985456290),(1469,12101951378660031537177),(1470,1477242804748230673),(1471,127004935749768),(1472,1013428677844189334),(1473,12101532540045590077457),(1474,1040432680938946695),(1475,138551150108828),(1476,8449437547608159715461),(1477,131403989008559),(1478,65288783368158364619120776),(1479,101167217893526),(1480,1013428677844287638),(1481,131951059410985),(1482,238048428654640),(1483,34156213156237184156172336),(1484,828761848782536854),(1485,1080961229026295973),(1486,193520556695583),(1487,8117526774611486359576),(1488,954848893111279751),(1489,8892393620597372199057),(1490,1080947483116970008),(1492,37783101282031964128772144),(1493,972865491113812116),(1494,569517707998579912017085382804),(1495,132506050724002),(1496,1135033560404377661),(1497,12148007065),(1498,1135032458745126981),(1499,125355601207437),(1500,756688860172288040),(1502,16779059359),(1503,1139540462392541341),(1504,972895731105456151),(1505,3579060207449779937300),(1506,99516943638678),(1507,12544240884268098887705),(1508,12101573076292473487368),(1509,3579051200253008257049),(1510,3394583752915957219336),(1511,3394583752916225695752),(1512,8486475169637499846793),(1513,972895731105652807),(1514,968389378672681031),(1515,14430150840),(1516,16980361406),(1517,1004420928095289396),(1518,10921224683490514436137),(1519,1585320401323122719),(1520,175929444237353),(1521,72846230258488446756913284),(1522,15385147554161062486037),(1523,1085495615381233716),(1524,1531277205727518788),(1525,61150491971345420812094143837891797000),(1526,1585320401255964703),(1527,1261054626988498963),(1528,995348850271756308),(1529,7047408394472645795848),(1530,7895909108658213396501),(1531,8117540287063797440645),(1532,806241651421102225),(1533,7896017197252722999317),(1534,29058629680),(1535,6198808653876867432469),(1536,111230510303786040841535568),(1537,1477290092405784584),(1538,2535563671855448907461402873511982),(1539,139101979844796),(1540,153934379556886),(1541,12147204133),(1542,8855419053362740609158),(1543,1585335794821406800),(1544,14647012049144898576388),(1545,307042983687519092713074475052),(1546,229254953140309),(1547,130307430326404),(1549,1603372184301797477),(1550,1013428677844287623),(1551,14295670937),(1552,208915598639163),(1553,1769653),(1554,990910679572783251),(1555,16980304031),(1556,1135029716073283614),(1557,1139536614907355324),(1558,138551283908638),(1559,238047019081750),(1560,954848891298807869),(1561,139104999022685),(1562,16980344941),(1563,139103724937379),(1564,12101532540046328512520),(1565,1878069770869022805),(1566,108312969494662),(1567,175930249535519),(1568,1585320400517718047),(1569,153941761663001),(1570,1026940575633997924),(1571,1044962122311327879),(1572,10920940892388331913241),(1573,4169401061502011777044),(1575,31433842382078812268691464),(1576,594274089346039146732810502280),(1577,4169356006814040449049),(1578,175925082054687),(1579,1842034377115516977),(1580,84633662774042109564674073),(1581,1040432680938971271),(1582,72845418376549429549342860),(1584,3394583752915957235720),(1585,139104396026044),(1586,132506520920279),(1588,1819512527466668073),(1589,981902380337037398),(1590,1139528367697362984),(1591,1026940575633998021),(1592,279256163923705876),(1593,279256163923689480),(1595,3837283092686849622024),(1596,31435650284589178228449288),(1597,12101532542244747419653),(1599,999917878961037335),(1600,16175128757),(1601,1585335794821480477),(1602,1026920232386887741),(1603,8412688192243149996164),(1604,9335137987016877424799),(1605,68916815471344631917691028),(1606,10330568516986596392967),(1608,15504023733),(1609,16175128798),(1612,1085489567531024543),(1613,68725986803741),(1614,72846267133972641697939590),(1615,1004420928631373854),(1616,120960709206164),(1617,436900847075950640),(1618,1139543210634682525),(1619,118209849475231),(1621,31433842382079911780335624),(1622,3579091732646768836616),(1623,12986944727638283509791),(1624,8523368657784918950023),(1625,1878069770600489028),(1628,1080995317645164735),(1629,1139542662556926158),(1631,118209849499807),(1632,139104395894989),(1633,9335047913926496157736),(1634,131407076188294),(1636,14429913241),(1637,193520556818449),(1640,15101001881),(1641,153933305790481),(1642,1139548160853319900),(1645,1126028014847058054),(1647,7969822200040766210183),(1648,1711436585461653557),(1649,37783101295547712826540085),(1650,6198795142532256833576),(1651,7969961822626411495577),(1652,2150158270771006118234128973406212),(1653,4169450606599229636625),(1654,69521204589670402033369222),(1657,34156213156237184021954608),(1658,65288783350142316842197125),(1659,7969822190145161560199),(1660,8412674663849263308932),(1661,68915560935102388437680260),(1662,8892375604550803300525),(1663,1585320400987488287),(1664,4169459613798484131888),(1665,16175112376),(1666,55616491367525793297211525),(1667,129757876101316),(1668,756687759586164766),(1669,972895731307823254),(1670,7859128219301800099880),(1671,127008962560135),(1672,3837377668280903565332),(1675,15973802213),(1678,999900284292792482),(1679,12101573076290526978065),(1680,131956831748201),(1681,5756068766866458976280),(1682,8449437547608159789189),(1683,972895731307823239),(1684,1531279404817883156),(1685,13134590746619634556964),(1687,29139004497942),(1688,990910679573217413),(1689,1044931881915850887),(1690,132506050871471),(1692,132506252337342),(1693,169330495365149),(1695,132505044238495),(1696,9335178518314481852525),(1697,238048294379540),(1698,16980344893),(1699,8892402627796627087522),(1703,1607818055877165076),(1704,972895731106570390),(1705,1035949974516048078),(1706,846776247694598292),(1707,972894631594926228),(1708,237502900961340),(1709,851206720603758612),(1710,2924865),(1711,15504023768),(1713,999917878962176135),(1715,15571099863),(1716,9335137996365948010660),(1717,11946680473),(1718,1126031863674814670),(1719,169334790389813),(1721,1139528917520195737),(1722,132506051010750),(1723,1130525566757953671),(1724,1013430876934693072),(1726,8892402629995650343087),(1729,14027448510),(1731,1648378493358686247),(1732,14496997529),(1733,1657386792662138897),(1738,13577312605488242360361),(1739,1711436585126035509),(1740,1139543212245295261),(1741,1585320401323089951),(1742,69521425955105635693084806),(1744,120411020517526),(1746,101167217819798),(1748,70126147096801536703266948),(1750,238051851206697),(1753,1769625),(1754,1761433),(1756,1333122667058069521),(1758,9335137996915435282594),(1759,34156213174255431157792848),(1760,7859141737249454194841),(1761,7969880750134456926341),(1762,7969961814927749488775),(1763,169334790922293),(1764,1745049),(1765,139104395993295),(1767,1261055727171264537),(1768,131956831232041),(1770,175930249560117),(1772,126459139768420),(1773,981901280825409620),(1774,1013430876934627488),(1775,15571099861),(1777,12544348980005004877844),(1778,117110136406173),(1779,8265145769249180598430),(1780,981897982155882520),(1781,139104194232482),(1782,9335178522162974015650),(1783,837766848812695697),(1784,6789217068525815013509),(1785,131957436235919),(1787,8892344075503711551645),(1788,229254953082900),(1789,1531292599292960788),(1790,68725987065885),(1793,13577312602188096593959),(1794,1139534415213011140),(1797,15571026089),(1798,131957302001805),(1799,196269604307029),(1800,1843353),(1801,1139548159779242141),(1802,1022438075987951764),(1803,1261055726500126728),(1807,15369699497),(1808,119311306506264),(1811,15503917225),(1813,1080983215097413656),(1814,8412679160296561352741),(1816,1008926177124515936),(1818,9335047910074916995096),(1820,122060287959187),(1822,7822122094977765023765),(1823,954848886466486293),(1824,6247229765882061438275931940732934),(1826,103915929854108),(1827,4612194980716322430993),(1828,2150175607069896720337864199553028),(1829,855778498543108246),(1830,154488162451541),(1831,1126030763625906338),(1839,9334863232799689334808),(1840,3300664114626740771555920539435111211285495812),(1841,563012082607071317),(1842,153933305774097),(1843,123314344715807602564980802),(1844,1013429226996031622),(1845,8191327264456402321558),(1847,1842030525804879918),(1850,1387164214124453908),(1851,8264956580677139873888),(1852,208915598770235),(1854,11400574282943886073892),(1855,68914417101837637952241694),(1857,4612122918174482628676),(1861,49183545467200383874201322732220628996),(1862,1387137825308483604),(1866,12101532534548031938567),(1868,1031444175731146949),(1873,1035947774888738918),(1876,981897982156013608),(1877,132506050748575),(1878,59243416400319521383055493),(1879,1819512527668027438),(1880,756690507694317608),(1881,8264952076524132671509),(1882,454910295165706260),(1883,8855247886883912065045),(1884,810733705034899477),(1885,8412399899736201928725),(1886,8412526029114077519893),(1887,2150158270771006118243477641142318),(1888,107599010140684363212816420),(1889,138001461330070),(1890,53199193144132843315757192),(1891,1337624618693206057),(1892,139103120883874),(1893,2150158270771006118244577152696351),(1894,3579060201952892936217),(1895,125906699329705),(1896,238710573406298120),(1899,1139548160047816861),(1900,15089819494548301324294),(1902,126455917502516),(1904,1035908187637710935),(1906,8301863581822666064020),(1907,15369437353),(1908,125908578402473),(1909,14906410421716353761321),(1910,105016045478050),(1911,132506788348004),(1912,8264843990133075779605),(1914,37783101295547712021250116),(1915,131956831289431),(1917,132505446719641),(1918,1013431426018943123),(1920,13577312604388730724400),(1921,1950106469487812616),(1922,1531270603892400133),(1923,137452846440607),(1924,623994323909329235074583462020),(1926,72542338380399187759144983),(1927,235852022906965),(1928,8265145769249046364316),(1929,1080965075907248224),(1930,16175128805),(1931,65287897906426778783719557),(1932,1603340847951945813),(1934,619042563678369192688057835670),(1935,3837283093786361249800),(1936,126458870366295),(1937,7342632901535245418628),(1938,2535563671855448907461402672087084),(1939,262463237929012188374643032068),(1940,508939744919584785),(1942,26297272793355831954579476),(1944,4612077878327770341401),(1945,126454038454296),(1946,126454441107486),(1947,1876137),(1949,9335043411976606220476),(1950,1261055727171215367),(1951,24763662384),(1952,12101532540045724098568),(1953,15504023759),(1954,1013431975908999321),(1955,1139543212447031458),(1956,1769641),(1957,16980238526),(1958,15680241429891131383856),(1959,127008961519655),(1961,1076464776895651990),(1962,8486204891529061244949),(1965,1878056573507805204),(1966,8892393620594754723921),(1967,6641530511650326749316),(1969,1139543209560785053),(1972,139104396042402),(1974,1265567024185417748),(1975,126455112196136),(1977,1139543212513788066),(1978,125358352932996),(1979,126454306889756),(1980,3579091732647842619412),(1982,1441321209106374676),(1983,13577312604388730871849),(1987,3726481016211514793992),(1988,12101573063096387575833),(1989,4807475835576752512526777442271378),(1990,1139543210634526877),(1992,76473413554725100480798929),(1996,1261037035473543173),(1997,72544109497576526230200526),(1998,69521536653580624812883998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753262 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261419f8f250911 0xa642c5877b059e 0x1e3c59481f90962 0xaf42fa85cd0dfe) (w 0x77c0bd429b80e6 0x1f6414d8df91462 0x117c43e87bd1c22 0x8f422d845708a2)) (q (w 0x161c43a8883147e 0x820bdc2bd036e 0x6d2010c48509e2 0x17d47bf417b82f6) (w 0x384443e85cd036e 0x1fe427c864e836b 0x17945738878847b 0x18e411d8587074a))) (q (q (w 0x1e3c3ba858b0b46 0x6dc2fa817b036a 0x6d609e89a50b9a 0x111a167cd5d17c1) (w 0x8f44608a630306 0x8f622d823b057a 0x81e278820710f1 0x19a417bcad110f5)) (q (w 0x5ec0da823d10fa 0x8f62e681b70bea 0x196c24a8d470d55 0x20cc408862910ee) (w 0xf061e08c38867f 0x25412f8287136d 0x286204ac4a1121e 0x8940fa8b3b1806)))) (q (q (q (w 0x26fc4ea82451892 0x16a47a4424580e6 0xa0c0ef804884bf 0x1ef4226859b04f6) (w 0x19046c586450be6 0x174411e887f057a 0x188468b404990ba 0x1e444dd87f90092)) (q (w 0x160c2ea82450e4a 0x174411e887f057a 0x217470887d9036e 0xb12024cedd04be) (w 0x176419f425f8592 0x12676e8049110e 0xbda13dc1d516c9 0x2bcc39440498092))) (q (q (w 0xac4165838d0f7a 0x6da141c04910fa 0x81e024887d040e 0xb165098c3b0ed1) (w 0xbde23b861f190d 0x12443e8b13036d 0x11dc5578d56867f 0x1f6419f8879074e)) (q (w 0x1dcc3738f4910ba 0x12443e8bdb0aca 0xcfe6d982070a52 0x116c2a28c7f1385) (w 0x33cc310890c874f 0x12443e845b040e 0xaf409784b70b7a 0xcfc7a4885d110e))))) (q (q (q (q (w 0x1f6403983a6878b 0x21741038887078a 0x12443e833f1e92 0xefc4f543a78b7a) (w 0x44463043c58976 0x2c1443c8a3f078a 0x3d2442e820700e6 0xe9c2ee887f067e)) (q (w 0x26945a58b56878b 0x4bc25b84bb0cca 0xe9c2ec83c50fb2 0x19bc19f8f491066) (w 0x33406b8c68867f 0x9740a58c211376 0x1cac3738907137e 0x15ac3b987690ed6))) (q (q (w 0x220c1e383db07b2 0x12443e81b710ea 0x2f9c44340cd80e6 0x3344e1845b01af) (w 0x8443d866f0b7a 0x12443e81b7067e 0x2a0c06b40cd80e6 0x12443e833f10f6)) (q (w 0x17645f58886874f 0xe9c1df88a307b2 0x1c0c24c86610b7a 0x32c0a586e30f26) (w 0xe7c06684e30942 0x1cc0db802110f2 0x12443e833f10f6 0xcfc43d8a470cde)))) (q (q (q (w 0x228c2de8ef48043 0x387c7138e0b10fe 0x8419f887b036e 0x336024887d08b6) (w 0x230439d868717f9 0x111c15e85d1110a 0x6dc27c80cd10ba 0x21f422d8021027a)) (q (w 0x389c42e40cd8092 0x26fc41288811f12 0x21ec0668a130ed6 0x21f422d8021067e) (w 0x3b72010c8870092 0xcfc43d8021066e 0x33619f89da8043 0xe9e19f809710f5))) (q (q (w 0x21fc1e2cb711db9 0x221c1d3885d036a 0x843ec89a5019a 0x2d52066c33f10f6) (w 0x19bc2ec8881067e 0xf1e1a68410874f 0xf2e19f8a4710f5 0xf6e3fc89491719)) (q (w 0x13e42b58dad0ee5 0x1740db83db069a 0x12443e845b019a 0x221c1e580710f7a) (w 0x33601087d9074e 0xe9e1a684f915f1 0x33601089a50199 0x21e21e5c0211349)))))) (q (q (q (q (q (w 0xf2c01087d9072a 0x16f45e480d68043 0x28bc3a887370cea 0x6dc01084f1147e) (w 0xcfc43d83cb019a 0xf1443f804910fa 0x8619f887b0796 0x33ca066c44d04fd)) (q (w 0x21e42788d170c42 0x116c0db8021099a 0x3b74024887d110e 0x6d415e85d110fe) (w 0x4f44d28919110e 0x35e01084c910f6 0x21e406b809710b9 0x8426484cd10f6))) (q (q (w 0x36541228790812f 0xaf422d8d170c42 0x5ec43f40d78ba2 0x221c062885d01ae) (w 0x168c3ec887d1022 0x1da4269417b8092 0x81c1628878836b 0x21f401081b70982)) (q (w 0x31442e42c58092 0x5ec2c1887f047a 0x334599423d812e 0x1ea4294892106ee) (w 0x31442e8c930c52 0x12443e87d91066 0x33643d88870bb2 0xdb4591828310b9)))) (q (q (q (w 0x18a43d48a8b1626 0x12443e81b71926 0x130443c82070bb2 0x221c066865b0042) (w 0x25c3ec817b047a 0x5ee42c81b4819b 0x1cc46078f5d0f79 0x1d3c39b87690be6)) (q (w 0x21f42ff87511252 0x8433681b70092 0x113c1e18a66836b 0x2dc1e4811c847b) (w 0x3a46048a3b179a 0x1b9c39b80730d12 0x6d43aa875110ba 0x6dc43a88830bfe))) (q (q (w 0x1704024887d0fb2 0x3b640ac8bcc816f 0x1db40e140e98792 0x1a2451d85390e6e) (w 0x1d84074831d10ba 0x8f405b83ef0e16 0x21e44438a3f02f6 0x128c2608207058a)) (q (w 0x1f6401088751106 0x6dc024887d012e 0x334440887f0b82 0x1b2c2af8f1e816f) (w 0x56646f86bd0892 0x33444080b716a9 0x6d60668edc816f 0xa0e2f182cb0c65))))) (q (q (q (q (w 0x205a19fce4d1811 0xa0c42e8689194e 0x3a0c226845d0f7a 0xb1443c8887147e) (w 0x6d443d84c1040e 0x8443a8883016e 0x12443e80970fb2 0x334440887f036e)) (q (w 0x28ec5ea8564816f 0x1d4449487370ed2 0xa0e19f8111145e 0x2db42c585f30cb1) (w 0x178c16584890ea2 0x11743de828310ba 0x221c51f8e83089a 0x130410382c510f2))) (q (q (w 0x21f404b87d90042 0x21fc2e081b70092 0x2dc33280cd1102 0x2de066888116aa) (w 0x85c130813303e5 0x198c2d082530422 0x2dac2f0859313a2 0x287c3584253863a)) (q (w 0x12bc4c4822d0c6e 0x1682130c26106ee 0xfc413082110c2e 0x1ef41ef839f04a6) (w 0x1dac02e806f137e 0x116c2e28a131386 0x178418e8b6b110e 0x840db86851066)))) (q (q (q (w 0x12443e80970fb2 0x81c05b80cd1102 0x2e8a037c1b510f6 0x2c4c75583790c16) (w 0x21e4024887d1066 0x17740db80210982 0x116c22e88870f7a 0x172440b89c3089a)) (q (w 0x1bc42e80730d12 0x25c3ec88751106 0x334440804910fa 0x130443c8207016e) (w 0x6dc01081b510f6 0x24d4139860080df 0x1e1c1f7872b0f5e 0x12240748755130a))) (q (q (w 0x3a61e1845507b2 0x1e1c1f786011269 0x122c1398ed90416 0x1da43958929120e) (w 0xf240748c0f0ee6 0x81c26088790786 0x12443e80210b0e 0x3a64418875036e)) (q (w 0x37c06886b50411 0x24a448387930916 0x1dcc3b4876d0e56 0x3a422d85c51426) (w 0x81c43c806f0792 0x2dc0da887b0982 0x25c3ec80cd1102 0x12443e88751106))))))) (q (q (q (q (q (q (w 0x15aa010c021036e 0x287c4f8404989f2 0x45c76c406f84da 0x1d04224814b0292) (w 0x134c5ce8bef07de 0x3dc78b409797da 0x3361fc8b4e816f 0x23d2068c44307f5)) (q (w 0x31aa074c4df04f2 0x31aa0dac5030a26 0x22a20dbc53d0a8e 0x12fc00c420783ca) (w 0x82e33f86ac8033 0x22da108c5311665 0x49473f425389e6 0x15646224125834e))) (q (q (w 0x25140e7817904c3 0x496048812503a6 0x1d1c23c832d0191 0x26c04c8c4504da) (w 0x32642481c7013a 0x1fac139c1350e8d 0x98640482608507 0x2240cb82830191)) (q (w 0x2440c681d3011e 0x14fc2a48c448193 0x15542a78c44831b 0x21241ba80c8832f) (w 0x29c22540c9811e 0x63c04f8c44814f 0x2a4225409f8a12 0x15c02a8635055e)))) (q (q (q (w 0x2b2c3a3800f037a 0x3240e9809b013e 0x15e0bc80910112 0x2ca027c04f014d) (w 0xa74027805b086e 0x15c0e782a30556 0x67c3a38179001e 0x2440e9809f1596)) (q (w 0x13e04d80c90112 0x98202bc50915d1 0x732027c04f0122 0x9b40bb83750ab2) (w 0x2740478849009e 0x74c0648057188a 0x9840e6404f8122 0x2640c5809103a6))) (q (q (w 0x22402780f30e8e 0x13e047884906ea 0x376434682331909 0x70c0108769120e) (w 0x23c42483751416 0x9446d84f10a52 0x63446381971176 0x13e02788ad0122)) (q (w 0xdd449c809b0249 0x13c3f2808f1092 0x66419c404f8112 0x1d1c341817d05b6) (w 0x26c04c8c4504da 0x2440478849013a 0x9ca02bc04f0112 0x15c0e681cf02ea))))) (q (q (q (q (w 0xdd4027808903a6 0x236a027c849011e 0xa3202bc8c71416 0x13843f2405b83ea) (w 0x231c28d88ad1416 0x72c26b8efd188a 0x236c1aa8021013a 0x5d40e3809b06b2)) (q (w 0x231a047c84903a6 0x22b43f28a0b0a96 0x23c0ce80f301d6 0xd541ac802111b6) (w 0x4c40e581c70136 0x5d402781d31092 0x147c02b408f86fe 0x311445687e51dfa))) (q (q (w 0x8407980eb013a 0x66c0e581c709ae 0x23c4d481a1122a 0x13c0e9817506fe) (w 0x15e6588770809f 0x3702047c8550041 0x1dc204ec2d1062e 0x22da04fccfb01da)) (q (w 0x332053c8c500d6 0x33c11340a98a9a 0x4e409987708193 0x5d62a18bae824b) (w 0x5de0108a311c79 0x5e6026804b0621 0x1ffa0bec1530fdd 0x18720c5c4f109f2)))) (q (q (q (w 0x160c50c859b0762 0x1ca20c6c21d0baa 0xbaa0c7cbe1157a 0xe7c7414197864a) (w 0x66e2dc838e8333 0x24020cbc62b032d 0x1324053419f867a 0x1f7a0d0cb0115fa)) (q (w 0xaf40cd41bd8e02 0xedc43188b508b6 0x72e06b8864838f 0x17542c18c471186) (w 0xb8c0678e40839b 0x13e440487f6844f 0x24bc47f8a13102a 0x89c38a871d120a))) (q (q (w 0xd1c2c380d710be 0x7341df8a04844f 0x23b464880211a1e 0x21ca119c8731e2a) (w 0x2f94366426181ae 0xd1c12b89970f1e 0x9ce3ef84f1057a 0x1e441cf89bf07bd)) (q (w 0x17441fa8d95139e 0x38ac3eb805308b6 0x16cc3108485099a 0x357c78a85d50b06) (w 0x343c1df83d10016 0xa0c08784d08507 0x37a2141cd5f0aba 0x2b5433f8f4305f6)))))) (q (q (q (q (q (w 0xa0c3b8810f09a2 0x3c542c1855d1922 0x6843f742839abe 0xa0e0628282853b) (w 0x19fc7a182fb0025 0xa8e648858315aa 0x21c2157c37f0aa1 0x8cc11388291d9a)) (q (w 0x7341df8053055e 0x1dc401d8d0f07a2 0x13440c6826f0546 0x840628283027a) (w 0x357c78a855d1922 0x1a8450084bc80a7 0xb6423f86670d46 0x14c62381250ee2))) (q (q (w 0x3c542ea85830b66 0xddc25486ac80a7 0x160c39f806f143e 0x282c45a418d8baa) (w 0x288c13041cd91da 0x357c000818c844f 0xed468386171e2a 0xd1c0cd423380a6)) (q (w 0x124c113829d174a 0x85c2f985b30c42 0x133464880211432 0x341c30b806f0906) (w 0xf542db8235076a 0x160c2ea800307e2 0x8cc1fa8f150002 0x89e6af8053000a)))) (q (q (q (w 0x27245c98ac115f5 0x23b443887cb068e 0x286410b81f5044e 0x13341128c910042) (w 0x341c30b806f0906 0xf542db8235076a 0x160c2ea800307e2 0x8cc1fa8f150002)) (q (w 0x1be6af8053000a 0x2bc15281b90d59 0xddc5cd806f016a 0xf542db8235143e) (w 0x185c10b802b0466 0xed47cd8d071432 0x17542c183f1083e 0xc78a80010aba))) (q (q (w 0x7343f6402b80a6 0xa7413987d680df 0xd1c50581c68373 0x188403781b904c2) (w 0x166c2f989df0b66 0x273c61e802d16fe 0x3c542ea85830056 0x840298003000a)) (q (w 0x1b0c6cb41b99922 0x6e40d0870109e2 0xe7c61e859b0be6 0x8401589cf13be) (w 0x3c542ea85831922 0xae0298003000a 0x7a2029ced11001 0x1e5c497819b0676))))) (q (q (q (q (w 0x35c27f419b8c86 0xa044a140d798da 0x19bc0c68a910c2a 0x160c06280d70343) (w 0x35e0158c370baa 0x30dc2ea85830341 0x324401480d71186 0x35e2ea836b0056)) (q (w 0x1f8446180c50395 0x2874648802b0052 0x35e2ea80d715fa 0xac06b884b032d) (w 0x35e262873c8057 0x2864142818d1abd 0x2caa0c6c0011a0e 0xefc2db82251356))) (q (q (w 0x1cc2e88a6b07c6 0x1f8c45582bd01c2 0x13142608867119e 0xe7c6af85d50b06) (w 0x842ea8b03031a 0x20620c6c02b1922 0xe3a0cbc02102ee 0xd1c2e882450e4a)) (q (w 0x110473441a1857a 0x277c15187708373 0xe7c50388ab0762 0x324401085d50b06) (w 0x1e4432041c783e2 0x341c2f985d1048a 0xaf43108d0f038e 0xf520e3c8cf10ce)))) (q (q (q (w 0x2864142821d0006 0x72e7a18c911a0e 0xf8c40f8f030e75 0x3a6403985d1055e) (w 0xefc0e5839f09a2 0x219c46787e3038e 0x160c2d98f431abe 0xfd411741c78baa)) (q (w 0x6e400580031e12 0x17542c185b31e86 0x14f410541b98996 0x7360048f088397) (w 0x3840bb81df0f81 0x1b9439c814b16fa 0x1cc2e882430e0a 0xd1c34a41e98042))) (q (q (w 0x82e01088b51d6e 0x840f48a0710c5 0x1e942e889b283d3 0x15f410581e90fae) (w 0xe7c20d841303ea 0x287c30b85990b36 0x7a626580010d5a 0x65a105c75d0379)) (q (w 0x166c0fa820b1512 0x36a4056819d083a 0x120c0028085017e 0x152c33380a3018e) (w 0x15bc2b686a10ae2 0x72c0e6841f03d2 0x343c11282fd0602 0x132c33881b90b6e)))))))) (q (q (q (q (q (q (q (w 0x3d0c2d9873f038e 0x6346af85d50b06 0x3244010802b03e2 0x28947a783e2810b) (w 0x1cc2f786ff0e66 0x28e46188650ba2 0x230c43281a10fc1 0x6346488021010a)) (q (w 0x216087802b03e2 0x2bf438080251171 0x19f40c040ad899e 0x140d181a50cf6) (w 0xd41dc85171c26 0xcec1a28c071002 0x22a41cf89470146 0x28640fa8c4e806b))) (q (q (w 0x38403985d1006a 0x22e415e84cb1152 0xa446188650fc2 0x6346af8085015a) (w 0xac64880210baa 0xd60398ed08057 0xae0628f150055 0x562042c34713f5)) (q (w 0x28e06e80cf11d6 0x37410287331791 0x2b62e580690752 0x1b8c3c889bf04b9) (w 0x116c1e385891182 0x1cc2fa85cd0352 0x11b42c040bf85ba 0x2e0c16f873a818f)))) (q (q (q (w 0x173426d410f80e2 0x606515802082b3 0x11dc64380ef0435 0x370c07f889081df) (w 0x13340158cb101de 0x33940b640ef88ee 0x7846b7831f1572 0x1c7c3c9884f0f76)) (q (w 0x1f5c58d87b10f5a 0x308c0108a2b068e 0x265458d418d818a 0x27820cec347032f) (w 0x17403d87bb074a 0x774772816d1772 0x67406580e50fee 0x31451587d7063e))) (q (q (w 0x2ea0c6c18d037a 0x3f40768279170a 0x308c01041a185a2 0x1f920c6c18d0347) (w 0x636015818d1b66 0x133c0158b190fc9 0x6960c684cb037a 0xa3c0fa8355150d)) (q (w 0x1e246c38627047e 0x954323842f0e12 0xe4c00086ff0f1e 0x6e63eb82bd0fd2) (w 0x3b0406581f51499 0x71e1d287751bf2 0x2c5c27d84eb0372 0x6042fa87d70b9a))))) (q (q (q (q (w 0x1f940d287cf0fae 0x63426584cf037a 0x636062802b0b46 0x160426c81df0f75) (w 0x205463781190826 0x19bc4b488a70b7a 0xe7c23c85110996 0x328424d84a110ca)) (q (w 0x132c288819d0196 0x6765158b0d10c6 0x22ea0d2c4cb04f5 0x50408881191962) (w 0x20845f087250dc2 0x2ec0658413034a 0xe04698849b0776 0x1cc28884cb184a))) (q (q (w 0x25a441041a5868e 0x69423b88bb052e 0x27da0d2c34700e6 0x69445680e1068e) (w 0x314015819d10d2 0x1fd467d419d831a 0x132c6f28511020e 0x2e120d2c2d10632)) (q (w 0x32c07884291a12 0x138c1ad41b985a2 0x33ec00280030956 0x2cc44328b170372) (w 0x71c3dd86df03be 0x21a42e588631c8e 0xc6400082d1027a 0x77c15441a5834a)))) (q (q (q (w 0x233439289d512ae 0xcec1aa8ae306da 0xbcc3fe81f5176e 0x297400082d1149a) (w 0xaf455641b98632 0x3c43f9836d0196 0x6e40788b850222 0x8418c82d1034a)) (q (w 0x4f4062802b033a 0xe9476040f1831a 0x1c9c4dd88050ffe 0x8fc37f87030eea) (w 0x2c240fa830b044a 0xb4418c8685149a 0x356c5a0419d857a 0x29740ce80cb057a))) (q (q (w 0xac0c680f10b3e 0x6e65f9830e834b 0x69408680bd151e 0xaf42cf819d00e6) (w 0x63409e802b14ba 0x43618c82d101e2 0x1ebc2c88c0b0d1d 0x2f1c3a8898516da)) (q (w 0x167c43183a509fa 0x21a43fb85f50b96 0x634062802b021a 0x3646a1410d81e2) (w 0x1ec4670419d86a6 0x67643487f7033a 0xd4c15e89a11375 0x20120d2c02101b2)))))) (q (q (q (q (q (w 0x67401081a51456 0x3c40c680c50056 0x19ba078c10d0042 0x22a2086c4c515b2) (w 0x31b445d84ff05a6 0x84014810d031b 0x314000802b12ce 0x43607880c11c22)) (q (w 0x31220cecad91bbd 0x38b47ad82bd0dfe 0x67443288bb0fc2 0x308c2de80cb0042) (w 0x132c6ef876702b6 0x3c40608e11021a 0x22d2078c0c50056 0x1fb446182d3033a))) (q (q (w 0x8446c8e110052 0x67676382ee821b 0x1ec3e582bb068e 0x5b4090805d0ee2) (w 0x32c0ee8ee519ee 0x133c3bc8975101a 0xb4c1d287ed063e 0x30446c802103fa)) (q (w 0x69645a8871021a 0x72e2ae831f1e25 0x316440689691051 0x132c3378ad91f0e) (w 0x1fb436f887100e6 0x236401081a50396 0x4340608347106a 0x43643888d90042)))) (q (q (q (w 0x13f45e741a58b3e 0x736611810c8397 0x254c3b881351709 0x436d83551682) (w 0x399a0f0c2d10632 0x123474a8a3b1db2 0x21640f4c7370bfe 0x316436f86e31252)) (q (w 0x72c40681e11052 0x131446180250182 0x297447288a1039a 0x21c403988d9074a) (w 0x6960d288b5021a 0xc640d28cd10fd9 0x31401580f1021a 0xd546fe880c81e3))) (q (q (w 0x259c0a9837715c6 0x49c46188290a62 0x2d046f88b99025e 0x43f68c5b013e) (w 0x4361688319119e 0xbca0a9c37d15c5 0x32c17c41a586aa 0x27341aa88b505e6)) (q (w 0x30bc3d841cd8002 0x203427c834d0d1a 0x23b44678f0d039a 0x6a418c82d102a6) (w 0x21c4467800112ce 0x56c45a410d821a 0xacc2eb41cd804a 0x14c461f838f056e))))) (q (q (q (q (w 0x8162668a7c83c3 0x1d041f780a3008d 0x15a420384e7089e 0x209c5638e490aca) (w 0x1cc17280479e7a 0x78441482050fda 0x24bc3918afb0f96 0x1c744b687370dca)) (q (w 0x22841a382e10e36 0x2974476887111ca 0x73443888d903fa 0x1efc787871c8147) (w 0x22d4102c4f1068e 0x23640e688ed0146 0x4340108871119e 0x28e01580c501e2))) (q (q (w 0x1c744c284f1145d 0x1c7c3d889e4839b 0x3c4062810d0042 0x49402b420b8056) (w 0x3be09780ee80af 0x15c69884e30415 0x1efc0e688b50982 0x230c467866505b2)) (q (w 0x43401083470146 0x2364062887101e2 0x310c3f6420b8056 0x20d41248b5b0dbe) (w 0xd1c2608b2508ee 0x59a113c87111da 0x32c3e5880d03b6 0x4bc38c884515da)))) (q (q (q (w 0x22d403784f10992 0x23640fe820b044e 0x233c05188c310e2 0x43401088ed068e) (w 0x82e01580c501e2 0x183c0658cf50f95 0x8dc1cd852912ea 0x2d1467384b90976)) (q (w 0x4bc1d281fd0002 0x2032113c2d30fda 0x183c50787cb03b6 0x1dc4294836d16de) (w 0xf4c1d08e6b0622 0x4bc58182270b5e 0x7f416987ed0992 0x3be00080ee844f))) (q (q (w 0x14744b28d3100ad 0x1cc7c3880d045f 0x130423b80ef0fda 0x82c52e8227116a) (w 0x8443888cf11b2 0xac06280f1021a 0x2d6a051c0a31186 0x82e092805705b2)) (q (w 0x8446c82d31169 0x310a113c31f0fda 0xd1c41a8d510dbe 0x203428e897d11da) (w 0x236469880731f0e 0x2032119c4770982 0x321c03980f31f0e 0x130423b823300ae))))))) (q (q (q (q (q (q (w 0x1da4023423391b2 0x1cc41a86df0e66 0x11e0fe82e50b9e 0x11a11bc3471069) (w 0x233c43888e51142 0x21ba023c8ed068e 0x174c02341c18382 0x1fb411382331186)) (q (w 0x43401080a3063e 0x31401588d910e2 0x129455f404781e2 0x281449785690147) (w 0x22ec394845b00e6 0x436515834717c2 0x1e8c252876d0ad1 0x116c0398a050b12))) (q (q (w 0xaf446d88c503fa 0x19746a0410d821a 0x2f8424f86470676 0x1c9c1cf87990a3a) (w 0x6ec16f80cb17f6 0x116c039866b0b12 0xa4716818d1176 0x43601082bd021a)) (q (w 0xc6418f8047018a 0x1fba113c02b14ba 0x1f943f08a2b0052 0xc7c023802b044e) (w 0xe8a113c3190042 0x1ae439942338782 0x2b340a0423f868e 0x8fc1198115019e)))) (q (q (q (w 0x2b41a3845b0b96 0x1820a0c08509ce 0x1dcc47386470816 0x1b8c37389070f26) (w 0x14843a042338dbe 0x4fe067813f0892 0x51446f893f00c1 0x39d2030c0ad068e)) (q (w 0x18436f823312da 0x24242738141027e 0x1861a385f5010a 0x172c22d85d310e6) (w 0x217c43487d710ca 0x314015822710da 0xc64010831f008e 0x29dc29a8246815b))) (q (q (w 0x1c8c37f8be1071a 0x4fe15e85cd03fa 0x1f3c0de851d1941 0x32c06980d50283) (w 0x38c073814081a7 0x17cc4a140e38196 0x22441d281bc8283 0xcec4a14227873e)) (q (w 0x1f9451587ef0467 0x89e11387e4847f 0x1bfc53b803d048d 0x17340fe823f106a) (w 0x95a01ec2bd0fca 0x1e3c53b822b0532 0x163c3be87750e0e 0x89c01e86bb0dfa))))) (q (q (q (q (w 0x17340fe83930b46 0x38c06980cb057a 0xac3f28a2b0fde 0x2b406287d7008e) (w 0xf618f83190042 0x17cc11389a30965 0x7f405680cb007a 0x11c01587e50b9a)) (q (w 0xc6401080c50fae 0x3ad40de403d863e 0x29e43e740d38fca 0x388423b822e81c7) (w 0xf407180d30946 0x1f5c3f28a2b0fde 0xc7c02380c50056 0xf605683190042))) (q (q (w 0xc6401085a30da9 0x11c05684a3007e 0x154c31886a881a7 0x1a6c2858c4501c7) (w 0x34c33c85750842 0x34e05680010056 0x1a6c28580e31d51 0x89e33c85750842)) (q (w 0x2b4062800101a6 0x142c0718dda81a7 0x19e42ba84210d36 0x8400080d301c2) (w 0x34e01e80ad0632 0x22b44028345031d 0xd943fb40e38daa 0xac2d180e310c6)))) (q (q (q (w 0xfc0108047018a 0x34c0bb80ad0946 0x8ba069c319007a 0x2012071c4770982) (w 0x5de15e86d51166 0xe7c22d8073149d 0x32c650889109c6 0x16f4251803f02ee)) (q (w 0x305c4894177943a 0xf346618d310932 0x130423b80e302ee 0x31401585a301a6) (w 0x2b418c8021008e 0xf1c3fb40d3807a 0x34c402b80f302ef 0x15e23b84c11942))) (q (q (w 0x365a079c92f1425 0x218c02b84e30f4e 0x21a44398a0b0bea 0x15145e08a9480af) (w 0x14a4625418f80e6 0x138c6508b790196 0x130423b8a5d031e 0xf406980570002)) (q (w 0x11c18c8021015a 0x3c7a0c7c02b018a 0x2a640888b3317a6 0xdb415f422b80e6) (w 0x22b2117c5b1097a 0xb4c46d423f9616 0x8fe11f8a0b048b 0x3140158057031e)))))) (q (q (q (q (q (w 0x2b418c8021008e 0x8aa01ec0d3007a 0x54c4e640ad88b6 0x218a069c2d10002) (w 0x1fdc069818f9cc6 0x21a402b8021078e 0x2f2c3fb405790e6 0x218c1d2845b044e)) (q (w 0x21a4000805717ae 0x15c66487d680af 0xf402380c50056 0x34e01e867280af) (w 0x4fc4c0833b1015 0x168c15e89670042 0x15c01f80c50002 0x1f9425181af074a))) (q (q (w 0x11c06984c90056 0x89c73187ee844f 0x34c26481af0fca 0x34e25180470056) (w 0x82113ce630fc9 0x6845bb424992ce 0xd644a54255825e 0x1ffc3b682350f32)) (q (w 0x8fc32e898b0e0e 0x8ac1778f870b12 0xaf422d80730042 0x128c0008bd70352) (w 0x6a4010423594ba 0x22b423b80ac84af 0x40a11aca5d046a 0x116c75e822b0cca)))) (q (q (q (w 0x97609e84a30352 0x6a401080e10da9 0x168c11a825d04c3 0x34c251803f008e) (w 0x15c015803d14ba 0x168c01f8260846b 0xac06984a3008e 0x1994117425d80ae)) (q (w 0x3af465681030a52 0x9740d4845b00e6 0x15c25180470056 0x252a117c0d3027a) (w 0x1ffc33c87990aea 0x3e1c11f87070eda 0x1cc01082ef0b12 0x22b40d482bd08b6))) (q (q (w 0x297411a84c1045e 0x128c02380010056 0x1e8a117c0d300ae 0x7f411ac073057a) (w 0x1e8211fc5cd0222 0x128c0d440338066 0x8ae23b822a84bb 0x116c11f88ad0982)) (q (w 0x34c023825d0042 0x15c0158a5d045e 0x7dc02282cc847f 0x8d45418aad1956) (w 0x1cc1698821057a 0x168c11f825701c2 0x34c251803f008e 0x297411781370222))))) (q (q (q (q (w 0x84202bc0570056 0x4f408640d38232 0xb7402b8047018a 0x6f2086c02b14ba) (w 0x19ca108c02502b6 0x8be0de815b035e 0x1f3211aca2b1189 0x174038816d03b6)) (q (w 0x20ac3328d6a847f 0x1db41cf8cff093a 0x3ec11f85890376 0x8fe26682bd08b6) (w 0x1fbc11f8305101d 0x8bc11a81fd1456 0x31401e805714ba 0x4340de80470056))) (q (q (w 0x20843b68cfe845f 0x19941f38d6b0e6e 0x1334250849b073e 0x48403d80ba847f) (w 0x76c55c816d19ee 0x8fa03dc0fb099a 0x1f1c038884509c6 0xe9c40280fb00f6)) (q (w 0xaf40ad88db068e 0x6f411787e51176 0x15c086845b14ba 0x11c01580c5007a) (w 0x341402780ba845f 0x1dbc41081270b76 0x211406587c703b6 0x20141a384f1132e)))) (q (q (q (w 0x22ec0128aeb11b6 0x1c5a027c45b0fca 0x4fc4c08c150676 0x20040ed816304f2) (w 0x3ad43e180cb01ca 0xaf40dd805d00e2 0x29c01284ff007e 0x13c0fe8a21074a)) (q (w 0x29742d1822f090a 0x11c01e8057021a 0x56c636404f8056 0x3cfc42740a790ca) (w 0x1fdc03d87bb0926 0x18205dc3c7068e 0x2ec3eb845b0b96 0x21cc432885f10da))) (q (q (w 0x11c01e8057014e 0x314015804f10d2 0x2ee16e8a5280c3 0x29c4398061031d) (w 0x314015804f10d2 0xd52027c057008e 0x21cc1e387f702a6 0x316c04f82111682)) (q (w 0x21a41688001027a 0x32c0d28bfe80c3 0x29e16884f111ee 0x29c43189cd02ed) (w 0x259c0a988730bea 0x2194030886905a2 0x32c47b40618002 0x2932053c2d105e6))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc6fd80cb1836 0xcec34887ab127a 0x13c42e685f5014e 0x249c52087e4814f) (w 0x1da46cd88211766 0x37ec3aa89290dce 0x2bda086c4f105a2 0x43406582f30676)) (q (w 0x29e03582d1014e 0x43615e845b074d 0x13e4359413f900a 0x5dc3fd80be82ef) (w 0xf1c3e740bf8bea 0x1ac205fc13f017e 0xc2c4e58de70b5a 0x2bf40a788550fea))) (q (q (w 0x40467c8bb3099a 0x29b44e680bf013a 0x259c05382d102a6 0x2b7a053c0610002) (w 0x34c2c4882b0dc6 0x236c0be845b00e6 0x44b38061014e 0x230441c878e814f)) (q (w 0x68452681f508b6 0x6a42e685f50fc2 0x259c05388bb118a 0x15c027802100c2) (w 0x314000802b007a 0x1ac201ec04701e2 0x230431083dd094e 0x1d643c782410962)))) (q (q (q (w 0x7d411286b90dfe 0xddc50f8a4d0616 0x2d046f880fd0676 0x316c73b809f0222) (w 0x17d42e680010b46 0xaf41688153118e 0x2734401404f90ce 0x1ae40e3834d1156)) (q (w 0xb442e68c490dfe 0x32c0b74057857a 0x7d45228a4d0676 0x402787e300ae) (w 0xaf41688153118e 0x27a027c8b910ce 0x22aa02bc2d118b6 0x13c468802502b6))) (q (q (w 0xcc105404f9172 0xce2608477164a 0xdb43f18ef11559 0x2b8c15e8111025e) (w 0x2d044bd8357171e 0xcc45582d10002 0x32c08187e28003 0x40928cfb00ae)) (q (w 0x602782d110ce 0x5640e384510535 0x15e2fa83a50b9a 0x7c402b82550fc5) (w 0x128c01988ab0002 0x232c44988c7009e 0x231c0c0800190ce 0x33243f1403390ce))))) (q (q (q (q (w 0x234401288b905a6 0x8443388c70066 0x28ac0f8404f8002 0x219c07788b902b6) (w 0x22ac46380010042 0xac0628047009e 0x11a02bc03d01e2 0x3c401580c50066)) (q (w 0x3644ce4033807a 0x22e40718803068a 0x1f8c01988d10052 0x8402788ab00ae) (w 0xac46380470002 0x314078803d10ce 0xaf44c080208003 0x13e16988aa8067))) (q (q (w 0xcc1a2880301c6 0x28ac46880291172 0xc7c18c87e30042 0xf446388670002) (w 0xac06280f1008e 0xb4c58187e28003 0x287445540298bb2 0x176401588c70052)) (q (w 0xd1c57d40298002 0xce11d815b03e2 0x29b401282370c95 0x1bfc38187270066) (w 0x7f415d8071048e 0x2cda019c8c70b9e 0xf616987e3063e 0xa4437b85ed1a21)))) (q (q (q (w 0x7f403985a31d2a 0x45474540478b9e 0x16da02bc147191a 0x31741ea897d1c2a) (w 0x3a2c01d879d0112 0xea402b80cb019e 0x74c3f58047073e 0x90c40f82b1044a)) (q (w 0x1bfc3998e171892 0x7f444985a30dbe 0x20d403988b90b9e 0x2bf43f180330f8a) (w 0x56c0f883470bb2 0x4463803d1156 0x8ec01580291172 0x1f8c0398ed11006))) (q (q (w 0x176401e88ab15fa 0xac46381fd0002 0xa406288668053 0xa464080208053) (w 0x29b445440298002 0xf659b80008067 0x1aa4355856f1a8d 0xcdc40886290cb6)) (q (w 0x11e00080290bb2 0x20bc42482d31079 0xf418e804705e2 0x377c0158b0f0042) (w 0xa601480010bb2 0x21cc14e82d3116d 0x20bc7a3403d91b6 0x21247a3404785a6)))))) (q (q (q (q (q (w 0xbc47a34047808e 0x2c3c01080c5008e 0x11e01580010bb2 0x15e285851f1bb5) (w 0xf4023883d1e8d 0x8406283370982 0xac00085d9161e 0x11e7b48000807b)) (q (w 0xdfc1df88fd1055 0x1cc31487a90382 0x11c439829d118a 0x1764014803d1062) (w 0xf60008b37018a 0x11e1a388350dbd 0x173c56480411d15 0x109c12c404180e6))) (q (q (w 0xd046ea838f0526 0x1bfc381896d0e4e 0x3740238c090082 0x1cc1338a73019e) (w 0x38b41a380418b9e 0x168c43288bb111e 0x8401e80c50056 0xfc00085d9161e)) (q (w 0x218c0fe804080c3 0xd1c50588ad1116 0xac2d180610982 0xf419b80c50052) (w 0x42ec8b0f0042 0x8140d74041807e 0xac02087d70fca 0xc7c19b80c50052)))) (q (q (q (w 0x2c3c010803d166e 0x82020c0010bb2 0xf42ec8b0f0be2 0x3143eb802b0fca) (w 0x1860008b37063e 0x42ec837f0f51 0x1c8c0f087d1013f 0x18438e896d125e)) (q (w 0x3143eb83930082 0xd1c014831f0fd2 0x17645878021166e 0xd0201ec03d0002) (w 0x173c4e2406192da 0x20841df844d00e6 0x14a40e0827f102a 0x18a43d48377013e))) (q (q (w 0x1764015869d1926 0x459b80c50052 0x11343ab409f807a 0xddc0e0827f077e) (w 0x2cdc2ec86290f52 0x10408c85310002 0x1a74014803d013e 0x95a000c0010bb2)) (q (w 0x73417040299416 0x10615e84b0807b 0xe6a04fcaa1129d 0x1d60b280b700ea) (w 0x29e23b84c10931 0x24ca05bc353127d 0x89c3f640bf8582 0x133c4238f44818b))))) (q (q (q (q (w 0x143c7c8858081c7 0x4c0f986fa81df 0x144c2878009001e 0x40e23c8a5081e3) (w 0x218a08acd550041 0x3ad4454413f874a 0x53e28e8800828f 0x21ca0a9c34d1691)) (q (w 0x1fd44e9416f9d62 0x20020bbcbf70212 0x3c6064181869a 0x68606d815e831f) (w 0x22ea0d2c0731501 0x4c0c741a9840e 0x31e0ef80c6831f 0x37e4760833b1699))) (q (q (w 0x172c1d287750d72 0x70639589b08377 0x108434d84d7031d 0x184c0db41c78cf2) (w 0x7ce42089131d92 0x816285851f031d 0x63a103c33d1421 0x20b2105c5070a32)) (q (w 0x282c45442118a52 0x33c22442279172 0x1b7c732422f8292 0x11240a4423781c2) (w 0x377429e818e8293 0xcd211fc0c70af6 0xc8c01042418a86 0x9562df8ce2848f)))) (q (q (q (w 0x3dba12ec5111849 0x145406342618002 0x1cbc5b48ea9018f 0x49c6824273898a) (w 0x32fc529412783a6 0x1f5c43184f109a2 0x2a247a0427b90ce 0x2a2463c427f8f76)) (q (w 0x153475442838f76 0x1a1c34f8872851f 0x3c6419d84e30be6 0x24a43ba85ef0922) (w 0x2d7a148c0e10b82 0x14f4066429787ea 0x307c01042998002 0x82c74c80a68537))) (q (q (w 0x240c22089c6853b 0xab405542a38aa6 0xa9653d80208157 0xa3a154c3990811) (w 0x20bc5728ec91982 0x3741388f26855b 0x8417182e1019e 0xe0c1b6803b0fe6)) (q (w 0x2bc2ee828a84e3 0x97e12f86570caa 0x82145c00110d5 0x5bc1a382b7820e) (w 0x354475442bf8d0a 0x98443242c59b42 0xb3633488648597 0x275a139c1df04e5))))))) (q (q (q (q (q (q (w 0x11ac4c642db8a82 0x150c5728ea905c3 0x18bc6be86aa85c7 0x282c6da87d685df) (w 0xbf60d182fb90c6 0x17fc1d686f30bd5 0xcc2180c9290eea 0x27f45b6833b00b6)) (q (w 0x24c16486110ea2 0x1d7c755837917d2 0x25c0e188150a52 0x1eec18086df0ed2) (w 0x170411e8e8308ba 0x20bc436885f027e 0x13c4251800110d6 0xbec0108b510fae))) (q (q (w 0x326202dc40310c6 0xc6468140938aae 0xbec010805b10d2 0x70e49f856480b7) (w 0x1c7c6ea8271071d 0x304418a42718e56 0x31ec13f87410322 0x9c439d87730866)) (q (w 0x2f443a283bf01a2 0x214c1cf8c251a16 0x34c405387f71eea 0x70c27184e709f2) (w 0x1a946d980210fae 0x21a406582bf102a 0x17746ab85290aae 0x130423b8d530b7a)))) (q (q (q (w 0x21b442f805b143a 0x100c1f88001105e 0x2fbc0a4405b90e6 0x9ec0e1c8151822) (w 0x241c3c983190412 0x1db400e872b0dce 0x284c52987730ed2 0x13243eb8d2108b6)) (q (w 0x4435886d10be 0x218c27888710aba 0x82465f81c284e3 0x1b9c48387930632) (w 0x1da43b6801d0e56 0x116c2e28a130ee6 0x4435886d10be 0x21c400ec4f114a6))) (q (q (w 0x70e431887300b6 0x21cc02d82711b65 0x820e1c1c30fae 0x116c1b9415582aa) (w 0x32c1f880011aa6 0x130423b8d57057e 0xe241b687f28413 0x9ec079872884f7)) (q (w 0x41c68687f709f2 0x355c15f82090042 0x21c40e184c108ee 0x21ac166887300b6) (w 0x1124563405b8002 0x41e297827481e7 0x820e1c3471599 0x354414740f981f2))))) (q (q (q (q (w 0x11dc44e8d63025a 0x154c52c420990c6 0x1d140968da11d52 0x1adc01080fd01da) (w 0x2194264820909e2 0x32c02d887304c2 0x11144868d5081db 0x4b66d08ea90aa6)) (q (w 0x21cc096811105f1 0x3b43eb80cb00b6 0x272c2a68d528413 0x1d140828d310a4a) (w 0x157400080bd0272 0x824431805b08ee 0x8244318477058a 0x2a3c01040bd80b6))) (q (q (w 0x1cac52181908413 0x37ec754875508d2 0x282429484bd08fa 0x2e845a5804d00a2) (w 0xdb46d28b8f0472 0x4547831905a2 0x13c452982cb0196 0x1eec08887d710c6)) (q (w 0x32c43184f10656 0x1f5c16580bd0982 0x9c4439805b01da 0x21cc16580bd0982) (w 0x130443180cb05f2 0x3b43eb82cb017a 0x1d45d6404d90e6 0x4bc02d812c80eb)))) (q (q (q (w 0x29fc5d740bd8992 0x12bc076c31905a2 0x744388a53105e 0x294c17e813b09e2) (w 0x2f43eb886309e2 0x246a00ec04d10e6 0x299205ec3f90a9a 0x21c46908a1308b6)) (q (w 0xbdc534812d8002 0x1aa209dc4c1105e 0x4b4141825f0d02 0x4442ae8439105e) (w 0x170401684430882 0xefc09d83b710d2 0x20fc2a984771206 0x328427180bd1d52))) (q (q (w 0x1304448886b073e 0x402d804d003a 0x13409787d6809b 0x405e8ea9107e) (w 0x7600e84c100b6 0x33ea026c2d50041 0x5dc4e986750b2e 0x16e24d86650942)) (q (w 0x337a096c1c30295 0x139c50b413b863e 0x21ac00e82cc82ef 0x2d0401041918002) (w 0x83610680208387 0x8212fc2f50041 0xbcc010427191ea 0x9ee18c802084eb)))))) (q (q (q (q (q (w 0x42a080c1010041 0x3d4010410b85ba 0x3f607e802081eb 0x82084c1090041) (w 0xb4401042138426 0xa0e16e836284ff 0x87210ac2150041 0xb74110421d85ba)) (q (w 0x88e16e82228443 0x82147c2dd06cd 0xd7401042bf86be 0xb465228020858b) (w 0x8216aca870041 0xd5401042f393da 0xbde526802085eb 0x8217ccb0f0041))) (q (q (w 0x2c2401042fb94fe 0xc061ab802085fb 0x82182cb8f0041 0x2e24010431596b2) (w 0xc6641d8020862f 0x82191cc890041 0x1a940104325994a 0xcd64e68020865b)) (q (w 0x8219bc7f30041 0x292c0104339997e 0xd564c98020867f 0x821abcd250041) (w 0x3664010435b96a2 0xd7e6f2802086bb 0x39121b1c4df0041 0x2f14010436785ba)))) (q (q (q (w 0xdce16e8eb286d7 0x821bcc2dd1d71 0x3b3c010438192a6 0xe8e16e87528707) (w 0x2a5a1d4c2dd1cbd 0x14dc01043ad85ba 0xede16e8594876b 0x3d7a1e0c2dd17c5)) (q (w 0x28f401043c585ba 0xcbe16e832e8793 0x821e5c9550041 0xb744bf426984d2) (w 0xf465bb8020879b 0xfa21e9ccfd0041 0xfac01043d585ba 0xf6e6d2802087b3))) (q (q (w 0x8204ac2dd0129 0x3a401040b98172 0x27604e802081d3 0x8216ec9bd0041) (w 0x1404010417d82fa 0xf9e6c4802087bb 0x820ddc1bb0041 0x3b401043e98db2)) (q (w 0x8602d802081db 0x16e18d827902c5 0x1e2a0b1c001115d 0x22a218dc1350262) (w 0x25dc5e343eb8a3a 0x1a6c2f984e31e32 0x9445e43fb8d32 0x26845f0440582c6))))) (q (q (q (q (w 0x102e5c58636880f 0x2b4a206cb0704e1 0x7546fb40ff81fe 0x1ae012806a8823) (w 0x552209c5430b69 0x53c462441f89e2 0x26720a7c347068a 0x10ce0a7851d17ea)) (q (w 0x1a34562840f0c01 0x14b4387440f868e 0x10de2b5856508aa 0xe2a21fc1f50f65) (w 0x17145ae438b9546 0x81478383588887 0x111e33c86970d32 0x110a225c2c11a01))) (q (q (w 0xc9c339445789e2 0xd945b588c288c7 0x11a61938b6a86cb 0x16c10b81991d59) (w 0x66627881db0102 0x1c643c581f50641 0x66406580f701d6 0x13c422b88bb0bc2)) (q (w 0x200400088bd068e 0x118c09e81af06ca 0x11a4461845b064e 0x92a0ccce111172) (w 0x1e2c118830f17f2 0x210413c805b01d6 0x22ea190c1db0102 0x24a433885e1145e)))) (q (q (q (w 0x4f40d7856b0ed2 0x22e422d832708c6 0x11e623488c31c22 0xfe41fa8473053d) (w 0x3dc0938089121e 0x160ed80050006 0x1784111825b1bd9 0x197c16b8def1a66)) (q (w 0x1e2c1188959061e 0x9e402d832101d6 0x231423c84e3000a 0x20040ed84690332) (w 0x22e4420808106ca 0x118c0d783271c22 0x13c44ee4005827a 0x37aa02dc45d068e))) (q (q (w 0x17cc310894306c2 0xb044208ceb19e6 0x22ec29482fe8103 0x244c2f08ec90be6) (w 0x445e88410ce2 0x230c2e2808109c6 0x22f402d88c51096 0x118c0d783270002)) (q (w 0x143e1845d027a 0x2002002ce111172 0x118c0d7800506ca 0xc9c70888b9027a) (w 0xf7413c8950800b 0xf4202dc27f01fa 0x1402d831904f2 0x2db42c74005864e)))))))) (q (q (q (q (q (w 0x1854119802280b7 0x2064e38deb0a52 0x18846798c330335 0x19c42f2808101ef) (w 0x19e4420845b063e 0x22e400088bd0b8e 0x1443282bd1c22 0x66646281279186)) (q (w 0x1ce40ed8b830f85 0x2dd4072877b1002 0x22ec1d283b5028e 0x6bc71081611a06) (w 0x22e409e88411b66 0x23140cc85c91c22 0x445e800510ca 0xd1c1f68be0828f))) (q (q (w 0x199409d808282c3 0x138c5cf80ff02d2 0x200434681db01f6 0x58445481af133e) (w 0x2f8445d8723120e 0x4f44208235068e 0x51c3428e111172 0x9e2041c00510ca)) (q (w 0x5a608083d106c6 0x5a445d827f02a9 0x3884080802109c6 0x1400088bd027a) (w 0x6041b68ba882d3 0x5540a680f9061a 0xaf400088bd04fe 0x22a4278800510ca)))) (q (q (q (w 0x22e40a3808302d2 0x2e543b9414d9c22 0x116c19f856b0302 0x2104074836d06ee) (w 0x13c40028865057a 0x53445d8e111172 0x51c04181691152 0xbec44c4083863e)) (q (w 0xf9c13f815d02ae 0x10dc63440e9863e 0x26040e683410ed2 0x3a41a38e2d106a) (w 0x13c42e483a5047a 0x372468188a91176 0x22fc04188c3063e 0x445e888f1082))) (q (q (w 0x144328e111172 0xaec6514083828e 0x1443281d70f86 0x74440084f90302) (w 0x384445c8083103a 0x20c2b9881c81d3 0xcca041c0e90a52 0x51a074c1af09e6)) (q (w 0x3d8c7b940838106 0x22ec75a80e51002 0x51e33888411a06 0x49a0a6c8410101) (w 0xc7c33981af028e 0x51e0028865027a 0x55655a8eed0ca5 0x22e46e4803d1151))))) (q (q (q (q (w 0xd1c45d8e2d1c22 0xf60028147118a 0x13c435b8be51965 0x2eac612809482af) (w 0x6bc03d80fb0206 0x4f427184f11152 0x23140418e111172 0x5844544095863e)) (q (w 0x25442287c300f6 0x116c15e83a71002 0xf418f8d031186 0x22e40a388c5068e) (w 0xf600288651c22 0x21044628d030491 0x230c01e8b07000a 0x22a40d78020812b))) (q (q (w 0x138c27c84f11292 0x1470888b9027a 0xa6c4544021960e 0x2db43d6868c8207) (w 0x4540fa833b0b1e 0x22ec1d2827f04be 0x17240108b071a06 0x445e800510ca)) (q (w 0x3e404a88c30206 0xf413f4103807a 0x2cc028836a822b 0x3b4164815107ba) (w 0x14a422680b91a3a 0x1f0c3b48c830ad6 0x22ec45480e9182a 0x2104681829b07ce)))) (w 0x230c5838083027a 0x14432803d0042 0x22e40818801012a 0x28c1151c22)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,231),(2,117659086823510),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,1013430327111753888),(14,1135025314872434728),(16,7895895583016394342452),(17,508960090515537961),(18,16979255381),(19,515044718533180521813973803150),(20,68913383840948738905677849),(21,1892581),(25,125358688600148),(26,238713322655162393),(30,117658012532789),(31,876630),(32,13577366650333441073193),(35,1265580221546274857),(36,1585335794821365789),(38,12013690932),(39,67707667772822829113090073),(40,117658012745814),(41,64683287120872365655007240),(43,9335047913376740253780),(44,126457663250599),(45,1914087023015657508),(47,1261021641035620359),(48,1878069768050090020),(53,8322211925),(54,3837107434709196111889),(55,76171182027723709994508341),(58,313095671084268784835536397343108747116689),(61,7859141724053636784241),(64,76473339772217763740524585),(65,117658549952598),(66,4612194980717128286261),(67,1207024624592855044),(70,71334740884036637108084869),(71,1130504672009945140),(73,1085485719240327327),(75,871594416375427377095166386201),(78,117108995465268),(79,517249969057418876661654349337364661649452),(80,113260906021007),(81,279803164076765046957207134216),(83,120960709206212),(84,131956832166103),(85,591788537418144567137638875270),(86,534855084482230039971581206553),(91,1589839391495528468),(93,50779496524210751244927001),(94,126458535805143),(95,4169401061504629309457),(96,16913277052),(98,72543961576791231385215000),(99,1013428677172764817),(100,144296838723706290205792430200727596605444),(102,131956832190683),(104,15436669071),(105,3579060207450451075097),(107,139103322202327),(113,1013431975707672729),(119,76473413554725100480798880),(120,9335065932723857768561),(121,119996218070699937080950789),(122,117107988783156),(123,626473226560180964594549391408),(124,86321931657268),(126,84122639835188),(127,8449599696438547390597),(128,117108257234996),(131,193520556761167),(132,117107988668468),(133,5756068780064155664437),(134,563012082338177053),(135,257520847131480663132284821521),(141,175929444237329),(142,25994340227052891329839108),(146,131955824976004),(147,1139542661482618966),(150,562979092157333512),(157,972875386315767943),(159,954855486757838888),(160,16980082797),(161,1261054628464893974),(164,14647975838706609340434),(166,626469599414242107743001034793),(167,8154424768003639320629),(169,68725181227033),(170,76473450493255292561105058),(171,1878069770600489013),(172,34156139355743492426244121),(173,1139536064345866327),(175,454910294360268820),(177,14227914836),(183,1134999475543580712),(184,2150128559605231334346751075393563),(186,1085491219684229282),(187,563003286044237884),(188,104465953792135),(189,563005485268770893),(190,138546787024920),(191,9297848144166682435708),(192,963856090553565245),(194,117108928127037),(197,954848891298914397),(198,626466576546281771999783731253),(199,131956026753228),(200,138549740183592),(202,20771459326487225480858085001590751248),(203,4612194980714644938772),(206,3726512548007251353608),(207,1387155418434150425),(208,454910294360301593),(209,1769524),(210,180872414437398),(212,8412679184485817065497),(215,119302783664152),(217,1013431976446238880),(218,9335065932723589333078),(219,1013432526067826774),(220,472948712162434025316034093064),(221,126037305659656299185086516),(222,14227767320),(223,67405731727066671241920652),(224,29059702844),(225,12617556020),(226,9335137996364336988305),(227,1139542662087033020),(228,68010157743385838343037070),(229,4612068861781056102408),(236,9335178533160036696237),(240,58492522495126516876928229925802287135),(242,7895661374394757095449),(243,9298127371192272715900),(244,38824928538444656811753510273118133418217980633113),(245,1139543212245549244),(247,75868581696523863552876750),(248,16912449632),(249,9335083949321524789334),(252,10920940921525658525704),(255,31435797935115607229014021),(258,1139542661952815261),(259,34088820318228),(260,12751913012),(261,1139542661952872654),(262,95119098552372),(264,118211795402847),(265,92919806599220),(266,125905424130100),(268,1013430327178879111),(269,65289927088808932613865604),(270,774711505958502453),(271,1026915284316102788),(272,1026913085091250229),(275,67707742059714627722715161),(276,89464348038143194538647559),(277,534855084592869968167760633881),(279,119996218070699937080983573),(283,1873544177787281425),(284,1035923583082487942),(286,3837386691425694507076),(287,72543851202621595796611217),(288,128108205891774),(290,76170738909512336157253657),(291,12416524340),(297,9298113844446847803421),(298,37783101291044113199169589),(299,8412152194057900466201),(300,3910993502291873857566),(302,1013428677709635731),(303,828760198978109492),(304,11275001896),(305,193528878473313),(307,4612154417530397818888),(308,139103389237300),(309,4169401060401426366472),(310,102266259734690),(312,104465953898548),(313,8302003199458696896552),(314,846777896961998900),(316,84122774044758),(317,1515572),(319,1466420),(321,851282595698409525),(325,11275124776),(327,138551149953077),(328,8458180783709512934781315749052441),(330,10551960975468025602070),(331,1139542662422692059),(332,16107970779),(334,76473413559224851750363342),(337,1139529467410661583),(338,846777896961876020),(340,7708107968795214563182758626607164),(342,76473450412178953121103912),(343,1794207),(347,117108525670452),(351,139100905775156),(354,139100905906228),(357,14362673192),(358,117659019305000),(359,196270409351209),(360,103366442385460),(361,454910295165706265),(362,12617809972),(365,8892344074404938571983),(366,15571025972),(367,130870057134768111030018056),(368,9335137992517187469517),(369,626470505961050937156483481640),(370,391842307055493139),(373,1139543212245614760),(374,524930707393739126153064914969),(375,1126032413833167023),(376,1335320),(377,828749752678121524),(378,851275997957562420),(379,11007066164),(380,1900596),(381,828760199582089268),(382,76169374120717993496444980),(384,1139514621251829812),(386,101166815035444),(387,999917328065257639),(394,65288783462737805420044340),(395,8449437545956878884916),(397,963857741566214230),(401,9335137987015602331700),(402,1139543210634485812),(405,436899743067701265),(406,1085492869488894004),(407,623988277066311086771828523061),(408,1603338648727232548),(410,64382089098034530724585524),(411,12751790132),(412,118209849319476),(415,1031425481348718644),(416,1387177408666705956),(420,175924880678941),(423,11363433064927097757716),(424,1387177408263987241),(426,1139548159778988084),(427,8449437545957482864692),(428,1139514621251829917),(429,14429659188),(430,1139543212245098548),(431,117108995498036),(433,125904350126132),(435,103915594154037),(436,3579091739244912386068),(441,8264825944947502260245),(442,105014904504479),(443,12819202210),(444,702645110458195989),(445,138553901154391),(448,846777895552704564),(449,125906699231284),(451,1441214007326769197),(453,563000535117430832),(456,80273342496835),(457,548888),(458,14295695513),(459,887298196832829572),(460,1711436584253612092),(461,950348591616016516),(462,124804368744580),(464,118209849376915),(465,860291444220592181),(467,563003285104361501),(468,9334737104521325355032),(470,5132016674271986428058218142040117),(471,6653432572926306143529197095141425),(474,139100570271796),(475,4807386691198985414621306823934005),(476,116561924366468),(477,125358017388676),(478,125358554259588),(480,72846230258488445951311925),(482,5756068781163868618805),(483,563012082607071261),(484,127557778481204),(485,959370087072161844),(486,9297843628468399939605),(488,101165137297460),(489,8892375604550803234868),(490,702645114753835061),(491,126457663250566),(492,8449568153646620778548),(493,101166211055668),(498,15089733919008555704326),(499,14496768052),(500,8117540287063797243956),(501,9335047914472962965588),(503,15053020595190753755202),(505,923326993851793540),(507,932334193106534532),(509,626473224678572535029455626265),(510,986377388634980484),(511,9335097462319832858797),(512,119860593524899),(514,1139537163924963430),(515,508939746798805012),(516,7708107968795103873711117114556476),(517,8855513642149189451954),(518,104463873523764),(519,114861382656086964934451244),(520,8892344075503711543453),(521,1013428677844263072),(523,1139537164662710374),(524,9261301474976778084557),(527,30575854538430549803886630480852459572),(528,16980222140),(530,105015374389413),(531,262463237929012188375112933380),(532,1261055726500126740),(536,2150158271677700482952799449350159),(537,42041318309123089222102987980983935017),(538,13577312602189103489072),(540,9298167940976609992911),(542,7637744768020833730696),(543,7707882691215480920218134204874789),(545,4612194981816908349525),(546,1076479072627450006),(547,9335133494960847052957),(548,1787965337627672585),(549,4169459613798484131857),(555,4612194981816908390485),(556,123314603042287727034376258),(562,1265558229099126809),(570,1139534415682822360),(576,711649014467035166),(583,3394583752918306299924),(598,126458064986196),(617,193520556744781),(618,1008923978503626904),(620,4169432572404678443025),(622,139102651064483),(639,1139528367697231896),(656,53332153065494),(680,14698397855),(688,4612122919273994256444),(706,15436906723),(747,7139717697535322645810782765695020),(756,118211795509372),(759,1878047777884643353),(763,13134590744420476887108),(765,309519165997544756919495245870),(769,13429788193594314162220),(770,307042076661112988414421516332),(798,139104194666711),(808,9335178533160573698257),(836,309517049934616048952525709337),(841,1139542662556663982),(851,139103590449315),(860,1878069771674361916),(861,1823994134176776196),(863,9924825742699498405954),(864,229252201357332),(866,563000536660877337),(867,11843318661460032880688),(868,277331515939669825596911108140),(869,51682885181447),(870,229254349103172),(871,8597155632980245651604),(873,3481873),(880,3449113),(882,3514649),(883,3547417),(884,3416349),(885,3514653),(886,3547421),(887,3383583),(892,279808000370424893023302664236),(893,9335034403677772824780),(896,14228332628),(897,3481897),(899,3547433),(902,1783483730447679532),(903,14942340130748496445506),(904,1819512527466643500),(911,3547445),(912,1035947775090065607),(917,3547457),(918,3252549),(922,13134644792563942072388),(923,3481929),(928,14610298737421724516418),(929,80273342496875),(930,756685010740740136),(931,1026900988382969956),(934,229254349103124),(941,1783483730783207455),(943,262472003637517751443241058334),(945,954843394345042004),(946,1134987379439861884),(947,1139542662221308052),(952,131951194325124),(954,3416421),(956,4612140928722553610269),(960,14906410421716219543593),(965,963850593599782998),(969,3481969),(970,1035908187637710950),(973,684627416702812184),(974,1008886589873487968),(977,31433842382078812268707848),(988,1445711009750097961),(991,1387164214594281513),(1001,1139543211641372845),(1005,193522435891277),(1006,138548934582325),(1013,117108659953811),(1029,1878140145451573316),(1033,123709488275606),(1036,4611924729000525725704),(1050,1878056573977665577),(1051,1085493419445952708),(1055,118211795869846),(1058,436899745416683537),(1061,1974441),(1062,279807093676109712850357092372),(1063,1657393389933207569),(1064,4169428084752130498582),(1067,1139534965237276850),(1069,123615100264526885496700934),(1072,911158024905830677678376951847),(1090,12101532530699741241369),(1094,3800484180133484503060),(1096,118211795779732),(1098,1035946675980648595),(1100,828760199515095190),(1135,15089828501747556081668),(1143,12101573072442370629640),(1144,3579082725447514112020),(1148,46733740654612),(1149,34156139364759487774007332),(1153,972895731106570438),(1155,3416445),(1156,563012082338471996),(1157,1657456611449176112),(1158,15973728467),(1161,16980476124),(1166,118761685917903),(1167,762636354053312221766629105700),(1169,16980345020),(1170,101166211129494),(1171,101167016435862),(1172,3416405),(1174,9335137996365948010692),(1175,3514721),(1176,2892097),(1178,1711436585126027349),(1181,454892702174224404),(1184,28723101744),(1185,16980476092),(1190,76473819383094722090934476),(1191,262470492037476332793191841836),(1197,228704928890960),(1198,104465953898643),(1200,21476401200),(1205,9335101965918990434517),(1206,3416373),(1207,1139543210634739869),(1208,14906410425567597281333),(1209,187472437223453),(1212,454916894853079057),(1214,995412629462950021),(1216,454896551270416425),(1217,3579082728199984545812),(1218,3514709),(1219,9297843613625530097688),(1223,3837202023496584298513),(1224,1008908031625003048),(1228,8892344072205713907872),(1230,4169419057209629024276),(1235,116560648372248),(1238,132506520846520),(1240,21476401212),(1242,3837377668280903606292),(1247,3449161),(1251,16980492510),(1253,1135030266232430748),(1258,3449129),(1260,229256563753020),(1262,563003285909930044),(1267,563005484933226549),(1268,13134545706772720951337),(1274,10939580516),(1275,508939745993367572),(1276,3136216737647002025992),(1277,4612194980717128286268),(1278,563005484933226556),(1281,23689936956),(1282,34155733464315227883773977),(1285,563003285439946777),(1286,238052656455700),(1289,193521630584924),(1290,122060220833990),(1291,563003286044246076),(1294,15571017941),(1295,138000387637410),(1299,75566719199019674828529817),(1300,8449599696438547423365),(1301,563012082606710825),(1302,153941761531912),(1303,186923755470933),(1305,4612194980716322463769),(1306,12101528030948404568089),(1307,562996686692261908),(1308,153934379556884),(1316,119303924514840),(1322,436900847076155412),(1323,436899747094724628),(1325,508960090381525012),(1327,229253879308365),(1328,3023201),(1329,34156139369260889183748144),(1332,16175112408),(1336,4169401060405453291540),(1337,2213847999418284015624),(1345,4169401048307872243732),(1346,7933032301282316247190),(1350,3579082725447514095624),(1357,154487558414356),(1358,414377896640151560),(1359,1080995317645107374),(1362,414377896640167956),(1364,2629913),(1365,270242367599198228),(1366,279249566853939220),(1368,69218862224589580804358277),(1369,176477790969876),(1370,16980492478),(1373,194069506990109),(1375,4169234399177667166216),(1377,563012082338594876),(1380,10920927384338228887560),(1383,270245116378267668),(1386,137454121820307),(1387,4462669903023358581927225664348293),(1389,235299515310100),(1390,176478126571600),(1394,139104395911375),(1397,436895898468261917),(1398,68725181423645),(1400,130856783388823),(1402,563012082338594869),(1405,175925887311889),(1406,15571001497),(1407,16175005865),(1408,15571026073),(1411,12416393268),(1414,4612194980716322660377),(1416,127558718431395),(1418,972895731307806868),(1419,563012082607030357),(1423,37782916828106975731023932),(1426,127557778972856),(1427,4169180355983011160084),(1428,10920940892388331929625),(1429,10920981424784978264089),(1430,17614238573113873849913672600012554271),(1431,1878069769794723860),(1432,15101255864),(1433,3579091732647842619414),(1434,15101239480),(1438,963857191877664901),(1439,6490680590218210865775342847918111),(1441,1013430327178879174),(1443,137454054523039),(1449,5132068672287809267906468764098770),(1456,12101532543344930578500),(1457,8892344072205848141984),(1459,8892344072205176668317),(1462,3481957),(1463,7969822190145161576581),(1465,1139548160853319868),(1466,1603336998385786921),(1468,999920077985456290),(1469,12101951378660031537177),(1472,1013428677844189334),(1475,138551150108828),(1477,131403989008559),(1480,1013428677844287638),(1483,34156213156237184156172336),(1486,193520556695583),(1488,954848893111279751),(1493,972865491113812116),(1495,132506050724002),(1496,1135033560404377661),(1498,1135032458745126981),(1502,16779059359),(1503,1139540462392541341),(1505,3579060207449779937300),(1510,3394583752915957219336),(1515,14430150840),(1516,16980361406),(1518,10921224683490514436137),(1519,1585320401323122719),(1520,175929444237353),(1526,1585320401255964703),(1527,1261054626988498963),(1528,995348850271756308),(1530,7895909108658213396501),(1535,6198808653876867432469),(1536,111230510303786040841535568),(1538,2535563671855448907461402873511982),(1539,139101979844796),(1540,153934379556886),(1544,14647012049144898576388),(1545,307042983687519092713074475052),(1550,1013428677844287623),(1555,16980304031),(1556,1135029716073283614),(1557,1139536614907355324),(1558,138551283908638),(1560,954848891298807869),(1562,16980344941),(1566,108312969494662),(1567,175930249535519),(1568,1585320400517718047),(1576,594274089346039146732810502280),(1577,4169356006814040449049),(1578,175925082054687),(1579,1842034377115516977),(1585,139104396026044),(1586,132506520920279),(1588,1819512527466668073),(1590,1139528367697362984),(1592,279256163923705876),(1593,279256163923689480),(1595,3837283092686849622024),(1603,8412688192243149996164),(1605,68916815471344631917691028),(1613,68725986803741),(1614,72846267133972641697939590),(1615,1004420928631373854),(1616,120960709206164),(1619,118209849475231),(1622,3579091732646768836616),(1623,12986944727638283509791),(1625,1878069770600489028),(1628,1080995317645164735),(1629,1139542662556926158),(1632,139104395894989),(1633,9335047913926496157736),(1634,131407076188294),(1637,193520556818449),(1641,153933305790481),(1642,1139548160853319900),(1645,1126028014847058054),(1652,2150158270771006118234128973406212),(1654,69521204589670402033369222),(1657,34156213156237184021954608),(1663,1585320400987488287),(1665,16175112376),(1669,972895731307823254),(1679,12101573076290526978065),(1680,131956831748201),(1681,5756068766866458976280),(1683,972895731307823239),(1684,1531279404817883156),(1685,13134590746619634556964),(1687,29139004497942),(1688,990910679573217413),(1690,132506050871471),(1692,132506252337342),(1693,169330495365149),(1695,132505044238495),(1698,16980344893),(1703,1607818055877165076),(1704,972895731106570390),(1705,1035949974516048078),(1707,972894631594926228),(1708,237502900961340),(1715,15571099863),(1716,9335137996365948010660),(1717,11946680473),(1718,1126031863674814670),(1719,169334790389813),(1721,1139528917520195737),(1722,132506051010750),(1723,1130525566757953671),(1724,1013430876934693072),(1729,14027448510),(1738,13577312605488242360361),(1739,1711436585126035509),(1741,1585320401323089951),(1742,69521425955105635693084806),(1750,238051851206697),(1754,1761433),(1756,1333122667058069521),(1758,9335137996915435282594),(1759,34156213174255431157792848),(1762,7969961814927749488775),(1763,169334790922293),(1764,1745049),(1765,139104395993295),(1767,1261055727171264537),(1768,131956831232041),(1770,175930249560117),(1772,126459139768420),(1774,1013430876934627488),(1775,15571099861),(1777,12544348980005004877844),(1781,139104194232482),(1782,9335178522162974015650),(1785,131957436235919),(1793,13577312602188096593959),(1794,1139534415213011140),(1798,131957302001805),(1799,196269604307029),(1800,1843353),(1802,1022438075987951764),(1808,119311306506264),(1814,8412679160296561352741),(1816,1008926177124515936),(1818,9335047910074916995096),(1820,122060287959187),(1823,954848886466486293),(1829,855778498543108246),(1831,1126030763625906338),(1840,3300664114626740771555920539435111211285495812),(1842,153933305774097),(1847,1842030525804879918),(1852,208915598770235),(1854,11400574282943886073892),(1861,49183545467200383874201322732220628996),(1862,1387137825308483604),(1868,1031444175731146949),(1873,1035947774888738918),(1876,981897982156013608),(1879,1819512527668027438),(1882,454910295165706260),(1885,8412399899736201928725),(1887,2150158270771006118243477641142318),(1889,138001461330070),(1890,53199193144132843315757192),(1891,1337624618693206057),(1892,139103120883874),(1893,2150158270771006118244577152696351),(1899,1139548160047816861),(1904,1035908187637710935),(1907,15369437353),(1908,125908578402473),(1909,14906410421716353761321),(1910,105016045478050),(1911,132506788348004),(1915,131956831289431),(1917,132505446719641),(1920,13577312604388730724400),(1922,1531270603892400133),(1928,8265145769249046364316),(1932,1603340847951945813),(1934,619042563678369192688057835670),(1936,126458870366295),(1937,7342632901535245418628),(1940,508939744919584785),(1942,26297272793355831954579476),(1944,4612077878327770341401),(1945,126454038454296),(1946,126454441107486),(1947,1876137),(1949,9335043411976606220476),(1950,1261055727171215367),(1956,1769641),(1957,16980238526),(1958,15680241429891131383856),(1961,1076464776895651990),(1962,8486204891529061244949),(1969,1139543209560785053),(1974,1265567024185417748),(1978,125358352932996),(1979,126454306889756),(1980,3579091732647842619412),(1982,1441321209106374676),(1987,3726481016211514793992),(1989,4807475835576752512526777442271378),(1990,1139543210634526877),(1996,1261037035473543173),(1998,69521536653580624812883998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753262 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c0d7841f1175 0x22f409e831501fa 0x14458380830002 0xf413f8e111172) (w 0x3e40c0838a8107 0x9e413883d106da 0xf458380210106 0x144328051057a)) (q (w 0x8642083b4800b 0x23140288639024d 0xd4c3604005800a 0x20e1bb86aa80a3) (w 0x14204ac6050c8d 0x9ec1da40b381b2 0xab45728cc28173 0x3b6151829c81d3))) (q (q (w 0x3a405e8a1d0bca 0x3a626084770002 0x19cc40983030481 0x7443384c10cde) (w 0x443582cd01d2 0x19bc2ee815a803b 0x15343098ea881d3 0x3b2463689130aa6)) (q (w 0x3e600e882f0322 0x24746b684191d51 0x319426280a90af2 0x3e443385a30a86) (w 0x3f60708e6481f3 0xf5a081c4510c7d 0x4562628b430432 0x12d42bc84190e41)))) (q (q (q (w 0x3e443541278cba 0x1aa07cc2cb0002 0x2194583814795da 0x744318c65135a) (w 0x104c4324151899e 0x38c06682611d52 0x43fb84cf02a2 0x38e2098ea8819b)) (q (w 0x131400080a90366 0x41fc811482bb 0x21940a9806a822b 0x7443187f702ba) (w 0x1ac57682f882a7 0x54c63285dd10ca 0x7443180cd0fae 0x2bb40d140cd8fee))) (q (q (w 0x74431886500d6 0x3e42b685430fee 0x35b400081ee82a7 0x74342852707e2) (w 0x11120aec1150002 0x3c4120863d0606 0x2cc4337815d10e6 0xb344388577022a)) (q (w 0x28da078c00110d6 0x31b45ff806b02de 0x3c4632815110ca 0x744318153019a) (w 0x38a066c7f701f2 0x131c07c85150a0a 0x334130886503ba 0xf3c09c84ba81c7))))) (q (q (q (q (w 0x3aa41658541098a 0x3c607c85150a0a 0x9ec71c83570e89 0xb2c2a084c504fe) (w 0x38c3eb80bb01e2 0x21cc271801d10c6 0x14542828ea90a2e 0x64205dc0f9019a)) (q (w 0x33605d88670d0a 0x188431f8a611425 0x250c4e38d210be6 0x21c42a9845b0002) (w 0x147c1ae82bf1d52 0x219c07c84e30a16 0x1ac43288730176 0x38e00e8863019a))) (q (q (w 0x1742ab81e318a1 0x10840a58cbb058a 0x1b9c1f88423082a 0x284c05487730a46) (w 0xcac3dd80010c72 0x138c00e886317fe 0x3c6433835b0fae 0x181c180862f02a9)) (q (w 0x3c443885dd16e6 0x19e405d80f9105e 0x334035886510e6 0x38e071801d10c6) (w 0x14a41c4836d17b1 0x2aec3a685650e46 0x7443180e5068a 0x18fc1ac814081e3)))) (q (q (q (w 0x271c69086210556 0x1db43c9800117b2 0x2b94438845b04c6 0x142c28f8ea90aa6) (w 0x20bc07180f10fee 0x2ec43380f909c6 0x334035886510e6 0xaa205dc01d10c6)) (q (w 0x256a066c42d068e 0xafc491880b09c6 0x21a409f845b0322 0x38e00e88630176) (w 0x38c07ccd6710cd 0x2ec31c80010bca 0x42f28d6681c7 0x25a0a0c0bb0c72))) (q (q (w 0x205414886df0ed2 0x19bc2648c270fae 0x38c0a088670322 0x18e4000886b0bca) (w 0x4fc431885f10da 0x38e05d8869003a 0x248c4b7850b1d51 0x20bc0c88ae51ec6)) (q (w 0xa2a0a0c0e310e2 0x54605d88690b82 0x21c45b18b671d51 0x219c262811501c6) (w 0xa4411b40e38282 0x21a400e813f10c6 0x7743eb81a30176 0x131413987bb01c6)))))) (q (q (q (q (q (w 0x38e145814110ce 0xb2a0a0c6870921 0x3941e440e381c6 0x1fdc00e886317fe) (w 0x54e130886501c6 0x3e40aec4f314e1 0x21c409f85e502a6 0x7443180bb10d2)) (q (w 0x98443280e30fee 0x123c0d140f98002 0x4fc071886302de 0x131405d8869003a) (w 0x1314171826110ca 0x3e41308865022a 0x13f4171887282a7 0x1fdc00e886302a6))) (q (q (w 0x45426280f901c6 0xd6a0a9c26110ca 0x54c072cbff01ca 0x38c3fb801d10c6) (w 0x218a0a9c26110ca 0x38c3fb801d01ca 0xc8a072c26110ca 0x304c5f6881501e2)) (q (w 0x1da478c833104ee 0x1d44494845516da 0x8f40728d291306 0x219c0c884f30d0a) (w 0x20bc09f815102a6 0x1fdc00e886310be 0x21ac130886501c6 0x18e405d88690002)))) (q (q (q (w 0x4751401d81f2 0x38fc1bc87de8177 0x1a6c603894c81c7 0x1a6a072c50f1e76) (w 0x3c633c869306ce 0xddc31a86310d25 0x16c3a840f99bd6 0x16e69483a50b82)) (q (w 0x1fb43f7834717c1 0x5461c1801c827f 0x54e2eb8b9d1659 0x150c181890d096d) (w 0x32e20b0c4c51662 0x2cc40b08303088a 0x3c620b0c001098a 0x94c40741698b82))) (q (q (w 0x9ec010416f8316 0x1cc2718a9c8043 0x22a4070818d05d6 0x143f082f91bbe) (w 0x6a20c0c84b003a 0x740c085dd1b7a 0x143f088411096 0x20044208f628303)) (q (w 0x95c03988bb1f0e 0x22e400287e10bba 0x200428e89230302 0x8ec039818d1f0e) (w 0x22ec0c088b904ae 0x60600287e10bba 0x1c1c0a580c91591 0x17cc2c6877d0dce))))) (q (q (q (q (w 0x22fc0d48073177e 0x161c00287e1111e 0x7f400088bd0b86 0xcf41a183451002) (w 0x3db47cc40c98676 0x318c45d80c901ba 0x32600287e10676 0x19e06e806714e5)) (q (w 0x143f0807314e5 0x318c716818b8192 0xfac5fa41918476 0x143f0819101c2) (w 0x3d8c5fa41919246 0x6460c880051082 0x123c454418b8316 0x1684271839f092e))) (q (q (w 0x7d4716860705d6 0x19bc06481910316 0x60417c81810476 0x606425801c8193) (w 0x179433840c98192 0x3b220c5c0c90002 0x2e5c679852909c6 0x2104040845b0c42)) (q (w 0xaf400088bd0b8e 0x62c06488c3003a 0x10cc61a88fa8103 0x445e88bb1c5a) (w 0x7406488c3000a 0x62c07b814c8317 0x22f42e388a908b6 0x230c00e82bd0002)))) (q (q (q (w 0x20413d86790192 0x16947a686e281ef 0x1cc5418b270296 0x8120a6c2bd0b8e) (w 0xdb440089231e96 0x2f841c68d3b0676 0xaf43cc872b0e3e 0x62e06488c3003a)) (q (w 0xcec2718ab317c1 0x2fc20c8c9431226 0x271c30c81d90a52 0x17cc32086210106) (w 0x3dc070818b0322 0x2104040827b0cf2 0xaf400088bd0b8e 0x143f080c91186))) (q (q (w 0x185407c4081803a 0x6340f98191036a 0x7406488c31082 0x38424280811172) (w 0x7ca041c0050fc2 0x179404088b90a1e 0x20c4548ddf0002 0x8404088b90192)) (q (w 0x36fc2f984468043 0x2d1c45c845b0506 0x230c45e85c51082 0x1aac310826504b6) (w 0x14a400086930cf2 0x3d2c0648bd9038e 0x1dc40bc83b68103 0xc745c58b3d0186))))))) (q (q (q (q (q (q (w 0xa0c10289131c96 0xa8415381c70102 0x1aac5ec825b04ca 0x21041b686931e96) (w 0x8406480050002 0x44426c40838cf2 0x22a472587c3074a 0x156c2b88b350162)) (q (w 0x22ec14b86511c1a 0x1f8442086731dce 0x22f42e28021000a 0x96c5ec8f4b1186) (w 0x19e435582a11be6 0x244c06480010d26 0x71c1418205063a 0x3d2c5ec825b04ca))) (q (q (w 0x8406480010d26 0x347c01387c28163 0x17bc1d2827d0e66 0x2004454834507f6) (w 0x171428b8b350aee 0x143f088c3117a 0x3cdc45d8377063a 0xdf46f680211e92)) (q (w 0x10ec6f980b11082 0x3246b683f10d52 0x280a013c6790002 0x22e426a8a13029e) (w 0x9a061c4e3000a 0xdf46f680c30ada 0x230c42080b11e92 0x20c33c80210192)))) (q (q (q (w 0x9c1bf8080804f 0x210412383b4804f 0xf8a010c021004e 0x85400e4027808a) (w 0x206774801c808b 0x72041c4fd0885 0x48c44a407980f2 0x1a5a058c4c90002)) (q (w 0x247c34640c396a6 0x3de127801c8193 0x6fa07cc0011179 0x2cd2091c55912fa) (w 0x3c8445c414f84f6 0x15342a9818e8317 0x253c22c8c40831b 0x15a0c7c3431cde))) (q (q (w 0x177c49640578a3a 0x666261821a8323 0x66e29d85410801 0x35e20d4cc650ee1) (w 0xeec7ba84bf0a1a 0x56a0d4c1a9077a 0x20d439941b59096 0x68c00e8a35030a)) (q (w 0x132c57f82f10f2a 0x1d943a3839f0002 0x6a43c583b1036a 0x6d61dd8771072e) (w 0x27d20dfc5dd1bbd 0x6d40e3c5870cd2 0x6d60d4878b072e 0xe5c0d481c70f15))))) (q (q (q (q (w 0x5da0d4c1b5077a 0x2bfc3b841b58732 0x61406441c78982 0x1df45b6871f0f5a) (w 0x7412b89e903fa 0x6a43ce839f038e 0x43ca84c10e8e 0xe5c3c583bd08ee)) (q (w 0x1e2c1de83970bd2 0x3b82064c39705e2 0x32606481858002 0x1e2a0d4c6690f15) (w 0x177450e81c7830a 0x2c441dc87710192 0x3241cb87710bba 0x1a9c0ad878a8193))) (q (q (w 0x49a0adc4dd0192 0x145c1aa83250336 0x131406b81a1002a 0xb4c12b879d0002) (w 0x32435387470ee2 0x1d8c035878b05e2 0x563b2801d02b6 0x5600a884b0ee1)) (q (w 0x133407440d78332 0x1dc406b878b1df6 0x19a405d40d78eca 0x541f983f707fa) (w 0x126428e810a8177 0x95c00e40e9893a 0x13042ee85e301d2 0x1e2c702879d143a)))) (q (q (q (w 0xe6c06b879b0176 0x1dc40648765002a 0x1bec264821a8177 0xfcc3b283fd0176) (w 0x50a06bc01507ee 0x602074c3a508ca 0x2ec3b1877105a6 0xf0205dc0d70f36)) (q (w 0x2ec3a340d78322 0x3241ce877101ae 0x95c3ce40bb8eca 0x56008801481af) (w 0xc6a085c543036d 0x46a9415b826e 0x66600086928323 0x1ea0cdc0011ad9))) (q (q (w 0x179c364407b863e 0x6de0ef823e8343 0x652091c1050245 0x118405f419589e2) (w 0x7362fc83ae817f 0x43a06fc0df1e09 0xc9c00e410f8576 0x7662f1801c83af)) (q (w 0x720f7c2c70039 0x83400e41f3841e 0x8362f0801c840b 0x72107c31d0039) (w 0x1fc00e42158586 0x1f603e801c80ff 0x7203bc0770039 0x91c00e42138426)))))) (q (q (q (q (q (w 0x88e116801c8433 0x7210bc2170039 0x93400e422d8462 0x8ce125801c8463) (w 0x8e200ec2510039 0x8ec10f42358476 0x87611d821c843f 0x1792110c23b0441)) (q (w 0xe7413442378476 0x1d9405d80150736 0x2ee2738bde802b 0x167211cc5dd0ee1) (w 0x24c3b8423b808a 0x12042cc859d050a 0x24e11c80c9073a 0x1e6a11fc2391439))) (q (q (w 0x8fc3b186890792 0x24c00a83910e86 0x5d43ce40938472 0xe743b883d30126) (w 0xa1410e40938472 0x24c11fc5990b3a 0x24e1ce80c90472 0xbb2123c1130891)) (q (w 0x19bc3cd80150982 0xe7406482390476 0x9260eb86748477 0x24c11d424b8992) (w 0xfdc1fe8c651c62 0x92a049c77107e6 0xe7404983c9047e 0x6a2049c2390192)))) (q (q (q (w 0x6a600087950992 0x86c01e423987ce 0xbc40d48239030a 0xb4c3cd403d827a) (w 0x177411f41a9807a 0x1dc40d487470437 0x17ba0d4c39d0192 0x3841d281690282)) (q (w 0x520a0c7751252 0x8e601e879b1416 0x131411dc20f0ced 0x6a40ec82390f3a) (w 0x76450e41a98ee2 0x8e63b881a90ec6 0x1d1c0fe80731031 0x224406582390436))) (q (q (w 0xe740648771002a 0x6a43b1803d0f36 0xd60fe8034802b 0x19c200ac015038d) (w 0x543b881d90432 0x17740f6859c8353 0xe7406487710126 0x35a049c1850f16)) (q (w 0xf43cd827b1662 0x6a40c2878b002a 0x1f405a403d8126 0x2372049c08b03de) (w 0x9c12140b58002 0x9e39986ff00ca 0x19627e83a5163d 0x2ab42b482950861))))) (q (q (q (q (w 0x3b2a064c1b117da 0x1bbc2b480c908a6 0x1b9c3b98bed0dba 0x2401e40c9828a) (w 0x454004c013001e 0x4e26281b316c6 0x168206bc4c505b5 0x8d20c2c6090762)) (q (w 0x188c08141a98132 0x6c6075803c8207 0x4e611681390621 0x6c20d9c343070d) (w 0x4bc0b581671b8a 0x48401e41b196de 0xdf411a41218256 0x75a095c3a1061a))) (q (q (w 0x4339866f046e 0x1cd4506877c838f 0x232411d81d9119e 0x23440f6c88d0002) (w 0x3a6420e88c71226 0x32c15b8499073e 0x20fc7188d570a36 0x11dc00080bd1192)) (q (w 0x3a640f688c68437 0x146c0658499073e 0x23242a98e311aae 0x19ca0f6c4770002) (w 0x28540c8844115e2 0x86c00080bd03da 0x4cc61e835e83db 0x2c547188903079e)))) (q (q (q (w 0x7b41f482b70a36 0x86c23b8001017a 0x36e41cf843e83db 0x1c44df89d507c2) (w 0x8e60008f208437 0xf211dc6691171 0x4ee332847b0276 0xc2a076c47701d9)) (q (w 0x92211fcb87046a 0x26441ca4243841a 0x92e6768d0a8493 0x40404e813b0d9d) (w 0x349c01e409d85ba 0x11dc12541019e46 0xb64099812a8497 0x2761b1809c8257))) (q (q (w 0xc4418784250039 0xc44111826c803b 0x4ce44c837705ae 0x249416c822d0079) (w 0x216c1f7424d924e 0x93e2fd85f90682 0x81401e8377066d 0x7407b42518426)) (q (w 0x94e0ec8670803b 0x1a5c180841505dd 0x98633c860d0842 0x98e2a6850b1d91) (w 0x872132c7d3175d 0x1afc0434037806e 0x61c0c48173003e 0x150c60e8d9c803f)))))))) (q (q (q (q (q (q (q (w 0x22dc12287ee810f 0x9164cc8008843b 0x91204dc09b0351 0x6625f8b630032) (w 0x520d4c5470011 0x3c7203cc07900fe 0x25c203fc55706fe 0x22e2122c4270d76)) (q (w 0x315c1f742698472 0x35dc66284b484e3 0x9ce35686af0cba 0x32ba13bc28f0519) (w 0x1a42134279889e 0x7543db42858572 0xb84004428b83be 0xa3e3068008851b))) (q (q (w 0x1544004426384c6 0x142c13242919a72 0x3e347b180090a9a 0xeac2fb426595ca) (w 0x3c0404f8646852b 0x3401e409f926a 0x8ca003c011000e 0x1e2006c3091dda)) (q (w 0x393a008c16d023e 0x47e12d837d1ea6 0xc343588a9f060d 0x47e32f811f0622) (w 0x73c761809b0141 0xdfc09b807f150a 0x26e309891280ff 0x1c3a03fc1d300fd)))) (q (q (q (w 0x2865f684d3173a 0xa320e7c12f0819 0x8ce2a18dcb08ea 0xa361b780a10e21) (w 0xa5e46d82651009 0x77c2bf80c70215 0x42e1b78152818f 0x1de03b807d0ee1)) (q (w 0x12f203ec1130489 0xc3202ac05900aa 0x2ac202cc007023e 0x27ec3f2411f842e) (w 0x54e3f187ed0fde 0x1d7a10bc13700b1 0x257400a4245886a 0x35cc4014015824a))) (q (q (w 0xa6e1a3834511a2 0x3b2414ec4af0ce5 0xd84491429f800e 0x32214fc29f0266) (w 0x1c342998cad048e 0x13bc27282b504e2 0x138c14f424788b6 0x24bc04b429f800e)) (q (w 0x25e39287290dc2 0x25c1c681b3048d 0x91e107829e8367 0x38404b8f7d0519) (w 0x1dcc36f896d06e2 0x50c47c80978dce 0x81c0d9414381c2 0x85c41541b381c2))))) (q (q (q (q (w 0x109a146cc2d1852 0x44400b813304de 0xdb40a18139002a 0x1fba00ac0070366) (w 0x83c14680151b6a 0x91c45288ed0002 0x56251803f09e2 0x24a437080df0295)) (q (w 0x2ab439187251822 0x1c3c3a0827112e2 0xb9a00bc0e1040e 0x1c8c608896d0402) (w 0x253c737838f1556 0x114c22c874104e2 0x98c48940df81c2 0x3df209cc00715ca))) (q (q (w 0x520a1c72b0e3e 0x19c20d9c00704ca 0x4e2100c5bd041e 0x70455a413989c6) (w 0x36fc2b486210ee6 0x14a419d88b508b6 0x244c76489230be6 0x4e427181c1800e)) (q (w 0x107448942078366 0x1c5bc80a7031a 0x81e2718139040e 0x28740b185c51169) (w 0x6cc09c82070b7a 0x1c2ab8ec88273 0x3b242a6828e8367 0x81e0038ae51226)))) (q (q (q (w 0x18641d1424789c6 0x3b24491818d01e2 0x98e00380011226 0x4e609c84e3048e) (w 0x92a131c20704c5 0x3752125c3c507aa 0x8bc638426f9262 0x44c0798c10845f)) (q (w 0x24bc5ce8741045e 0x375439287290dc2 0x1cb40e640f3868e 0x9c43ad83c30206) (w 0x26fc3c9838f0572 0x1dcc3b5876d0e56 0x83c5eb410386de 0x3cc0818568839b))) (q (q (w 0x40e2e2845b068e 0x13d42948c9f037a 0x222c458816309ce 0x1b1c59f422f89e2) (w 0xdc41b782710bf6 0x116c08180f30a66 0x13d40de81038b8a 0x222c458816309ce)) (q (w 0xdfc10b427189e2 0x206c1178001041e 0x73427888b504e2 0x8be1068670842f) (w 0x85c45b801502dd 0x560c08139039a 0xf7c22483c30e81 0x1b7c3998bef0296)))))) (q (q (q (q (q (w 0x380c067824e8273 0x52c32384350086 0x1b843c988ef1652 0x1c9c4b689bf13aa) (w 0x2f8401187230e4a 0x174415e845b157e 0x109a021c073068e 0x14cc3738b331f32)) (q (w 0x42c4a78773089e 0x42e079836f06e2 0x27a20fbc1f704cd 0x4b210bc1fd1a9e) (w 0x3284065812d80e6 0x1cc0fb810a849f 0x22c4445881b0b92 0x2de2127c24f02c6))) (q (q (w 0x3b0a133c0070aae 0x1ab464e865d00aa 0x41bf81371a7e 0x1bc0d38c9f00ab) (w 0x13c4458888b0086 0x139c133813d0d0a 0x13d4273824f09c6 0x93e271801509e2)) (q (w 0x99e40380fb0fcd 0x9c63f280fb1009 0xa3e1d88a690319 0x32c133821704e2) (w 0x2de40538ca1073e 0x9c60038001068e 0x13e412781af037a 0x5427184a309e2)))) (q (q (q (w 0xa7e16f8772849f 0xdc40d58eaf1555 0x384299870f002e 0x2e5c22980168543) (w 0xcf406486f9084e 0x3844ce81ff0686 0x1812064c5c7057a 0xd3c3238d950c46)) (q (w 0x1c8c393896d0f26 0xd1415e845b17c2 0x3a3404a41ff8b92 0x1c8c393896d0f26) (w 0x1c1c7304095857a 0x26043be8343067a 0x3652153c2bd13d2 0x1c9c04a87930c46))) (q (q (w 0x35cc13140958b8e 0x14a40658f790fce 0x116c0008b791942 0x3e2c0c642a9800e) (w 0x69c4898ec90a9a 0x4a403a42ab800e 0x1f240ed82ab1046 0x1f9c08784c90162)) (q (w 0x138c06580e1090e 0x427988071ba2 0x3b5c0c64075800e 0xaae00386791d92) (w 0x6c6264831f0361 0x1d475a82ab11a5 0xaa40b184f3100e 0x93c471801509c6))))) (q (q (q (q (w 0x166203ac00111c2 0x335432d8d69006e 0x91c03a40378c0e 0x1d6000824f11c6) (w 0x22b40fe82cf1a55 0x248c15585f30676 0x32840b1c8b51226 0x328445b82630196)) (q (w 0x93c00a84e30196 0x5343f742a980ea 0x22dc65080fb055b 0xaac06142b591da) (w 0xafe26084770cf2 0x58e27182b502c6 0x13dc274899d03fd 0x2294476880f0fba))) (q (q (w 0xaa40b1826302c6 0x1d4127801509c6 0x4a456b81e682c7 0x1f340ed817f02ca) (w 0x405880bd021e 0x138c058c4c90196 0x121c1e688ed0b8e 0x1e3c48582a6821f)) (q (w 0x39c06a89e90eea 0xaf40708393090e 0x36d475d41298b8e 0x4be09781b082cb) (w 0x138c09482ab02c9 0x36d43f6410f821e 0x43e070810f0253 0x43c0b2c26302dd)))) (q (q (q (w 0x322087c48509c6 0x1fa064c2bd0542 0x1f34064882b1852 0xfc0fe85c700da) (w 0x63a036c8a50946 0x112c3cb8371125e 0xcf423086f91b2a 0x76c4ce87cd0686)) (q (w 0x1fbc18f812f051a 0x139400088a500da 0x43c01f85c709de 0x35144ce406d8946) (w 0x1b608784e300da 0x5c1b8836f01bd 0xdbc75f401788a6 0xe345f086250c46))) (q (q (w 0xa8400b8095172e 0xab200bc5c7057a 0x208203fc10f1b6a 0xaac3f240958366) (w 0x37e15588968193 0xaac46a80170129 0x1fc6da80df0192 0x1394277810f00da)) (q (w 0x39f4174401789c6 0x17cc19d88d903fa 0x23b448989230556 0x59408784e3002e) (w 0x542718163090a 0x22da00bc075049e 0x223414b406d840e 0x28741cf80cb0bba))))))) (q (q (q (q (q (q (w 0x60c03680a71942 0x5c271806d800e 0x1fe00a824f00ea 0x13046508d310495) (w 0x326000809588ee 0x196c33e83ff04d9 0x7ac2ee8cd506ce 0x37e00380c9115a)) (q (w 0x406f8095116d 0x177418f8b24812b 0x25413188b711b6 0x1f7c01a87fe812b) (w 0x138c04a84e30192 0xe7c06589b4806b 0x269c2e180a71942 0xd4264813d0ce6))) (q (q (w 0x54271807f012a 0xd600b8075049e 0x15201bc5dd006d 0x25c77540558aae) (w 0x1dcc37287290142 0x1b7c4b6819f0dce 0x52c02a807f9056 0x23a41e687ef00e6)) (q (w 0x29a204ac247114a 0x223204bc0950992 0x170c2718bb50162 0x254123809711b6) (w 0x5c01a848502ca 0x138c00a824f00ea 0x5e342806c802b 0x22aa01ac4171191)))) (q (q (q (w 0x1b60ec8a1d1ace 0x5e0008035002e 0x22ac03ac5431d91 0x138c00b8007057e) (w 0x29a44634017802a 0x1f2204ac4c10a86 0x1c0c2de81df1b72 0x232438d8d670032)) (q (w 0x2540fe821705d2 0x29c650839f0196 0x1c1a3800116f2 0x242358d788033) (w 0x25626280d7022a 0x6603680191156 0x150c26081ed03e1 0x66a036c00716f2))) (q (q (w 0x150c2bc891d024e 0x22ac26280978532 0x7c400c800100da 0x5e00a84e3002e) (w 0xcec46381fd1099 0x244c49182ab0be6 0x81c4678001006a 0x4ca00cc37309c6)) (q (w 0x248c144820f053a 0x138c00c89131d92 0xaac0e34019800e 0x5c10380190992) (w 0x1d200cc4e3002a 0x662718019000e 0x1b607e8aa915f5 0x2e000800b0255))))) (q (q (q (q (w 0x1f8c1b9812d03e1 0x7411285a680eb 0x10ac02e8111085e 0x52c0a28e65032a) (w 0xe9436f877f0272 0x340c46381410b82 0x76402a881f041e 0x13ec27588cf00ea)) (q (w 0x232444988cb03e2 0x763f183730002 0x7c41b98347080d 0x2c6107822e80eb) (w 0x7403a8b0d118e 0x5c00c81f10fc6 0x2200bcdb5002a 0x25a00cc46708da))) (q (q (w 0x7604a84c50002 0x22aa00bc4e3002e 0x7c203ac0c9003a 0x138c40184fd04c6) (w 0x138c03a8095803a 0x231a03ac017002a 0x23242648217051e 0x9241cf829b0002)) (q (w 0x2de40538ca10196 0x25400e80071156 0x54271801700ea 0x514142814a802b) (w 0x1c8c36f8389071e 0x1d610a8ec4802f 0x25647184f1115d 0x1f7a04bc9870fbd)))) (q (q (q (w 0x142400440a79a46 0x6b42b140d78a36 0x3342b540a5814a 0x241c39487730aca) (w 0x33636f86e50dce 0x3cc3a081ab0291 0x15943ed82790176 0x30fc3c040bb819a)) (q (w 0x3ce54d8a3881bf 0x5cc67440fd81c2 0x29cc0c3818903f6 0x1b7c4b6834f0dd2) (w 0x35d2087c0d90296 0x1c13641278aa6 0x4be0038a1e8257 0xbd209cc00706b1))) (q (q (w 0x1c1bb4141800e 0x58e00383348293 0x393a0b2c0071bd9 0x1c1ba4173800e) (w 0x6260038f6282ff 0x3bb205cc0070171 0x1c5d7418f800e 0x5d60038174832b)) (q (w 0x3b220aac00702a9 0x1c130419b800e 0x6ae0038264833f 0x942080c0070201) (w 0x1c00641ad800e 0x1e0038132801b 0x30e06182a30415 0x1662ab837f00b1)))))) (q (q (q (q (q (w 0x159c1a4844f02e1 0x24bc3918371030e 0x2b6c0288c9b0dd6 0x113c5b04051868a) (w 0x1c405283848267 0x1e2038c2bb08ba 0x1e60b5816701d6 0xd1c4ec872301bd)) (q (w 0x55c3b480a0814b 0x2bd445b40a1814a 0x37e36288d0814b 0x50c02c807d1035) (w 0x44403180690e56 0x284c4788a8d0ee6 0x116c458888b0002 0x296c02cc20f116a))) (q (q (w 0x148a034c01500c7 0x5944a184030272 0x96c2f986030332 0x2db4003878302d2) (w 0x6c10181111822 0x16c0748bcd0ea2 0x20a446c83a51a52 0x1641078c27045e)) (q (w 0x238405486790d0a 0x6e03488a10002 0x16626284c1002a 0x1bc00a84c100c5) (w 0x300202cc4c100b2 0x271c1c486210676 0x1e4c7a5855306da 0x1dcc3b680570e56)))) (q (q (q (w 0x22bc2e28a130382 0x15e45a845b0002 0x38fc07088b5014a 0x166260801500b2) (w 0x24a451780b10fc9 0x116c00a856b0ed2 0x1640d780698fda 0xe9424740598946)) (q (w 0x5a42f989430676 0xe94248875116da 0x446480b1118e 0x131426088ab06e6) (w 0x1643f188ab01be 0x16626284c1002a 0x284c0a682bd053d 0x1cc45788b500fb))) (q (q (w 0x37e13588e08153 0x46e880fd0151 0x1cac4b08ab48153 0x15ac67987730c42) (w 0x1fb422d80e9857a 0x46e884c10152 0x1cc03e88ae81d7 0x3840a680de80fb)) (q (w 0x1f6037807300fa 0x1f406fcadd027d 0x1304075806f08b6 0x22aa075c0011ba2) (w 0x3ac3f1813981fa 0x5426084c500b2 0x3ae106866e80b3 0x30e33c84770185))))) (q (q (q (q (w 0x6c71f80e100ad 0x16400a80eb0186 0x164075401b8aba 0x18c07080a480af) (w 0x18e00d8015039a 0x1da408882110ac9 0x5ca052c6c1028a 0x2bc0f78215025e)) (q (w 0x11040888cd30f96 0x240c6a8843901a2 0x322c0168031031a 0x12746508d57190e) (w 0xd1c06680a50196 0x23b4075806f08ee 0x5400d80631142 0x402c80bd0aba))) (q (q (w 0x30c03487de8037 0xc600d805901d6 0x1ec424e871f1b8d 0x11dc12a8d97073e) (w 0x1f9406285f50fbe 0x1fb401887ef00ae 0x400a801b0fce 0x3b4054401b80b2)) (q (w 0x19ba018c001017a 0xc60008031046e 0x15e00080bd01d9 0xc40008dd100f9) (w 0x46e8845b0456 0x1a6066814a80c7 0x1f647688a100e6 0xefc08881a507c5)))) (q (q (q (w 0xe7c74c8903107e 0x2f403e80cb093a 0x11dc03980011ba2 0x334516883e814b) (w 0x2f403e80cb1916 0x1cc0008477014a 0x18c03788ed1142 0x374407440318062)) (q (w 0xc43f6845b0002 0xc43f6845b01be 0x6e02c80150036 0x164018c20f0ce5) (w 0x155c00b881e80c7 0x272c06c81910d82 0x7b41a388030192 0x22ba00bc1f11126))) (q (q (w 0x1b14455406f8d8a 0x150c0b0827280fb 0x2a60708a9c814b 0x19bc11b80ed0271) (w 0x2be3f18001017a 0x1f8c46788cb002d 0x5402c8063015e 0x2bc0f8807d0036)) (q (w 0x6c02c80150fc6 0x4052401780c6 0x295a00bc059002e 0x1bb400f401b8196) (w 0x5e6da8016803f 0x22027c04f118d 0x22b202ccae51982 0xc0c41f40639276))))))))) (q (q (q (q (q (q (q (q (w 0x201a03ecbd7024e 0xd646980351f0e 0x32c1b4893b118d 0x6440438c8b0a52) (w 0x29a405e81d900fa 0x423b84c1143a 0x22bc50588e2814b 0x30e1078d02815f)) (q (w 0x5143b481130175 0x31606683470d82 0x22140998455021d 0x1dcc2d08071073e) (w 0x7d436987370e52 0x29cc37186e50dce 0x1ffc03985c90296 0x3cc457888b1036))) (q (q (w 0x181c0d5833b01c6 0x1774052800103d6 0x128c0c0803f00aa 0xb7c61f8c688193) (w 0x45c3b986bb0e56 0x3740678c090176 0x22dc40d80c5019a 0x1fa062c0731116)) (q (w 0x384505814b114a 0x2bc03985c9018a 0x128c02a803f0192 0x1fe0c080a50002) (w 0x6ac07180fd00c5 0x5c03f8181014a 0x22c40624063802a 0x8742e4802900aa)))) (q (q (q (w 0x60403f8063015e 0x5c05280010946 0x3cc0614029802a 0x29463288ab06e6) (w 0x1454211827680c7 0x1934001800f0442 0x243466d86490c5a 0xc0c5c88b810cba)) (q (w 0x9cc339823302ea 0x45400e85431ace 0x18c0c0804f098a 0x400a80a50052) (w 0x146c138400f802e 0x32c20180510f9e 0x322c00485290fc6 0x1fbc3e88191010e))) (q (q (w 0x76402c805500fa 0x130450e8a69017a 0x1fa41c9800108ee 0x1f3c4b98d28803b) (w 0x2b941038e3501c6 0x279c3f740298fbe 0x1f7c06187e50052 0x2f742d04029803a)) (q (w 0x71420d83130562 0xa0c2578f1105ae 0x6ac30381950292 0xc01680aa809f) (w 0xa1c0e285a10772 0x1ed4027827d0502 0x1c8c36886ff00e2 0x1f3c0f1874d1576))))) (q (q (q (q (w 0x6ac19d815501c6 0x1f7c10381eb0c0e 0x1f9c2e4801d0aba 0x1f442ee8a690002) (w 0x1fba001c02900aa 0x1543e880030142 0x743ef87e90726 0x383c5ba40038052)) (q (w 0x1f7c01480030fca 0x77c3da4003803a 0xd1c3bc898f0f9e 0x7643f7836d03fa) (w 0x90400987e50b7a 0x150c6328d670466 0x1f7c00187e3098a 0x5c00a800f003a))) (q (q (w 0x13e456140039b6a 0xfbc1f28ace801f 0x1e8a009c6cb0a42 0x62449140158222) (w 0x36427c8068802f 0xa605986de803b 0xb61bf84110521 0xb2014c0290295)) (q (w 0x197c513402d8a96 0x332c4988afa809f 0xe41d9847280a3 0x24c04581f3087a) (w 0x1d4095403983de 0x5a02ac0390112 0xacc0d040178a3a 0xe3c3df83510d16)))) (q (q (q (w 0x1cac38f8907187e 0x1661a387730ed2 0x1e143df8351081d 0x1c8c387896d120e) (w 0x13d402c81e1020e 0xd1c2988177142e 0x160429e801880b3 0xc13440638af6)) (q (w 0x3e1a9800e80d3 0xdfc0788f4b0415 0xea406c8bc31046 0xc0108001080a) (w 0xc010845b0cd2 0xc01080011dee 0x1d60008f7680e3 0x1c603880030042))) (q (q (w 0x1c0203ec5290045 0x94038807f9b92 0xc13480030042 0x116c05b804880e3) (w 0x230c00788c48093 0x364024400f8006 0x19a400087e711c6 0x36403980288093)) (q (w 0x21e0008ef68053 0x126038800f0092 0x1dcc57e8dad0419 0xf1c2b5870111a6) (w 0x238c1a984f915d6 0x124334845b0002 0x3c77b8071001e 0x2002007c0710002)))))) (q (q (q (q (q (w 0x2002024c00300ea 0xc00780719eee 0x19a007c0690002 0x143f0406783f6) (w 0x22e33488c280eb 0x2bb4454409391c2 0xc01081f10996 0x2c3445440a18aba)) (q (w 0x83c0758b351176 0x1574001802103e2 0x3641a280a1080e 0x8bc59a80328143) (w 0xc03589f7041e 0x29605080d9068a 0x132c075819711a5 0x51c3348001115e))) (q (q (w 0x28406c834513ee 0x40018093014a 0x35bc10d40a1801e 0x241c4b6872508be) (w 0x38443f340a58e46 0x1d433480ab8002 0x124050800f0006 0x12601088c4801f)) (q (w 0x2ad431082011b7d 0x1dcc395838906da 0xcec29485f30ad2 0x116c491819b1226) (w 0x446488e30a3a 0xc024800f0cd2 0x74400880788143 0x66c19d807c8023)))) (q (q (q (w 0x2aaa03cc51d1246 0x3a03ec33b0196 0xdea03cc0a100f2 0xc050c0490002) (w 0x1240008f2100f2 0x7445d540798006 0x433484048167 0xc024806b116e)) (q (w 0x21c024407980f2 0x8da03cc0790006 0x4580813b01fe 0x64c07740b781f6) (w 0x1d9c26580eb01ca 0x64c6ee83ac817b 0x132c28b8c2b12d6 0x4061cddf046e))) (q (q (w 0x30405e8767027a 0x6a2062c00f00f2 0xcc14c819b0136 0x1e4060800f0a2e) (w 0xc024806b018a 0x2f407d80c28137 0x2f606080010ece 0x26c05e870109fd)) (q (w 0x12403580790182 0xe203cc00f0006 0x6d4122409b820a 0x1c8c39389070f26) (w 0x93205ec2c10236 0x138c04240c182b6 0xe445d8085865e 0x3040828089023e))))) (q (q (q (q (w 0x2f43e181d300ee 0x223c342881d0fd6 0xd1c48485c5117e 0x1e400088bd041e) (w 0x40a05ec003001e 0x223c24280bd0a5a 0x242400088bd117e 0x2f603c83470006)) (q (w 0x1dc194810500a9 0x83c3f582590182 0x37541c782930572 0x1dcc40e872b03a6) (w 0x5dc2b487c30206 0x116c48480bd017e 0x444788bf117a 0x1e41a38485001e))) (q (q (w 0x1b8402f40558006 0x3741f2872511be 0xf202fcf290236 0x234a05ec24d026a) (w 0x22408f8039010a 0x74c03b80bd020a 0x83c3f5805f0f92 0x2374411890907de)) (q (w 0x1a1400780011136 0x14bc2958079068e 0x15433480550a62 0x74c03b809a8073) (w 0x83c3f58007049a 0x4c08881191046 0x444d88dd0f92 0x2fc4848055001e)))) (q (q (q (w 0x1e41a3803902ee 0xc0c580550cd2 0x400180930002 0xb7c3d881b4800f) (w 0xd1c15e814d0086 0x22fc447807900e6 0xc00088bd0b8e 0x281405180228027)) (q (w 0x4c03c8073068e 0x230a003c069000e 0x8e0018013810e 0x75c0084007800e) (w 0x1f9c1338823099a 0x3cca008c1830002 0xe600180750002 0x234a021c007099a))) (q (q (w 0x33fc3b480810d72 0x43f3801103ae 0x3c22d8669068e 0x1c134807900ea) (w 0x208a008c0430006 0x43f385310166 0x14403d87c880ab 0x43f3826700aa)) (q (w 0x1d2028c3470306 0x14400180558cd2 0xc134807900ea 0x3c0088043000e) (w 0x10e05b849a8023 0x1c03a80111ded 0xc2003c0010006 0x2caa008c0070996))))))) (q (q (q (q (q (q (w 0x2944ea879310c2 0x117c08d87250e4e 0x22f445d81b70f86 0x3c26585110006) (w 0xd1c0008dd1000e 0x4403c8a2b057a 0x26fc5bd84a08063 0x46c79487250196)) (q (w 0x642c0405188be 0x1443e480990392 0xf441181d5026a 0x14444698a2918a6) (w 0x1c00784cb04ba 0x28ac1a380011ba2 0x19a4018801100f2 0x99c02140318062))) (q (q (w 0x19a40c180010fce 0xc008803100ea 0x3c00385110996 0x1e00080030126) (w 0x2322008c04f1ad5 0x43428669015e 0xc03c8007044e 0x208c0e880108063)) (q (w 0x158400085290a62 0x445787e708b6 0x1e41a38007001e 0xc018807504d2) (w 0xc01880548023 0x102a008c0230022 0x15f4357865f1b06 0x42a58bbd06fe)))) (q (q (q (w 0x2c3405888ba8047 0x22a400287e100f2 0xca018c003000e 0x10e00380030162) (w 0x208c145820f0045 0xd1c0008f311e52 0x19a436284e301c2 0x1e4008800f0086)) (q (w 0x18c3e440238062 0x2c5c3c784e3109e 0x77412188d30d72 0xd1c00087e7099e) (w 0xc401180430cd2 0x8e00780790022 0xc45480e1080d 0x8c03c8347000e))) (q (q (w 0x641458f9c8063 0x138c14c8c530f92 0x4457806f00da 0x3c0188669068e) (w 0x8c03c8011000e 0x1c0558010800f 0x1c00180750cd2 0x604003c0030026)) (q (w 0x3a6470a8836801f 0xabc1bf8d3f0012 0x47476382288023 0x22ec0fe80471812) (w 0x139c085881d0022 0xd1c03384e309ea 0x22fc09680cf0196 0x172403981f7111e))))) (q (q (q (q (w 0x445e80071152 0x460018049001e 0x1e2c0468611065d 0x35c01d846f0122) (w 0x34fc0e9811d0012 0x69c157837f0fd6 0xc0038021111e 0x2ec213826e8027)) (q (w 0x30243e18013103a 0x7dc00880cd108a 0x200409680cb019e 0x172403980670052) (w 0x445e88bf111e 0x1241a3800f1152 0x11c406340118006 0xd1c0ce82bb0f86))) (q (q (w 0xc26580070092 0x22ec0fe807300a6 0x4445c8ddf0bba 0x3c00180071152) (w 0x38403989f88023 0x1240088347001e 0x3cb441140118006 0x3a6441b401381c2)) (q (w 0xd8401b40198012 0x1c303851d177e 0x32c06b8e148043 0x7d400e8819100e) (w 0x3a64660818511c6 0x34fc15780090032 0x1c777889b06fe 0x238a00cc00111a6)))) (q (q (q (w 0x34bc403802100b2 0x234c00c88230232 0x1cc00880070c72 0x446e889b001e) (w 0x1bfc0308c688033 0x3cf4745838f0d76 0xd1c02380670f72 0xb94403801711c6)) (q (w 0x640fe85cf1f0e 0x444d88dd115e 0x3c0398011000e 0x373a00bc0110cd2) (w 0xb441188350dbe 0x7c47c38347100e 0x23240df803511a6 0x440038001115e))) (q (q (w 0x19a400b800f00e6 0x13f405440178022 0x201c01680128033 0xd1c00380011192) (w 0x4403580191416 0x19a40078073002e 0x1fc3f340118022 0x1d433480110002)) (q (w 0xe2009c0030022 0xc7c68140178022 0x1c00087e711a6 0x1ac278834713fa) (w 0x4c001801100ea 0xc00880750cd2 0x5b402e8e8a8033 0x20d401381dd0dfe)))))) (q (q (q (q (q (w 0x32c06a80e71eaa 0x3bbc75a83a503fa 0x418f86770b7a 0xd1c00780070726) (w 0x133c03a801300d6 0x4400c8269002e 0x4403a86690006 0x88c18540038006)) (q (w 0xc266809c800f 0x29a405688ec801f 0x7c46e487ef08ee 0x3ac00088e30b92) (w 0x2c08040118982 0x130453480568017 0xc05c80a10022 0x13407a825e8023))) (q (q (w 0x63c0bc40138006 0x8b410c823101ee 0x4343e740178006 0x5c01e40198fda) (w 0xf6402281510026 0x4e001827b04fe 0x5e001827b1a05 0x6bc03a800b01d5)) (q (w 0x9ec13f83d9090a 0x834009401d8006 0x8619b803c8027 0xcfc367814908f6) (w 0x9fc1ec835f056e 0x8e00182dd04f6 0xc13d827f0015 0x230c0868800804f)))) (q (q (q (w 0x5c0088023004e 0x9ec13f83d90026 0x7d400a40238006 0x32c17b801587a2) (w 0x22f446182bd029a 0x46e880230982 0x4c13d801700e6 0x8200ec003003a)) (q (w 0x9fc1bf89270262 0x1f42010c00304f6 0xf44010811110a2 0x1fb43f38019056e) (w 0x4c13f83d90002 0x3c13d8017003a 0x52007c0030022 0xc13d835f056e))) (q (q (w 0x5401087f0802b 0xaf422d80d3074e 0x440078073010e 0x4c6e8827f07b2) (w 0x9ec00b801d0002 0x1304005400f8006 0x2e001827b04fe 0x2c007814f04d1)) (q (w 0x9ec13f83d90026 0x1ac024400b8006 0x46001825e801f 0xada009c00304e9) (w 0xc07a40158006 0x7600181088033 0xb42011c00304fd 0xc16a40278006))))) (q (q (q (q (w 0xc600182088053 0x50201ac00305e5 0xc17b40378006 0xee00181c28073) (w 0xbea021c00305f1 0xc17e40458006 0x1260018304808f 0x23a026c003062d)) (q (w 0xc196404f8006 0x14e001825680a3 0xcda02bc00302c5 0xc15240598006) (w 0x17e001833880bb 0xd5a030c003067d 0xc1af40638006 0x1a6001836280cf))) (q (q (w 0x2e2036c0030701 0xc0d1406f8006 0x1e600183ca80ef 0xf6a03dc00307a1) (w 0xc0be407f8006 0x216001827a8103 0x84a044c0030375 0xc0a7408d8006)) (q (w 0x2460018204811f 0x6b2049c003033d 0xc0e740998006 0x134092807a8007) (w 0x2cc4455409b8046 0x22d404d80cb029a 0x22bc04281bd002e 0x276058802b0016)))) (q (q (q (w 0x23b2050c0170251 0x233a051c01700de 0x28c00b88a10d12 0x274251803f0162) (w 0x1845d040178142 0x126024817f046a 0x4dc01a803100fe 0x214058802b0016)) (q (w 0x184681882880c3 0x214050813d002e 0x1860428b30802f 0x24a46f14017802e) (w 0x298c2b5876913ba 0x36d43f184f108b6 0xaf404e806f0102 0x32c01580b11ba2))) (q (q (w 0x21400b86390136 0x1b941b6894080ff 0x1cc112814b0616 0xaf4011807f164e) (w 0x18e404d80cb0162 0x2145988085002e 0x4c19d8a16802f 0x1ac2788a550196)) (q (w 0x9a42988085037a 0x5c03a80230016 0x1fc7088f3280ff 0x1fe00b802b00ea) (w 0xd2c4838793013d 0x1b8c1b8836f0d0e 0x2ab45528aab0dbe 0x230a04dc1190852)))))))) (q (q (q (q (q (q (w 0x5c33480851a06 0x27468188e0813b 0x12b204ec0850056 0x2c00b88a90056) (w 0xcec0fa8028813f 0x6e401840a18f46 0x22f42e382bd0046 0x21404e80730056)) (q (w 0x28e03f80b1002e 0x28c08880a1157d 0xac45e85c700e6 0x2c404e82bd00fe) (w 0x28e33480a1802e 0x314c065833b0025 0x226c46e8dd10136 0x27c00780a10146))) (q (q (w 0x21404e8639057a 0x2c4015802300fe 0x12401a4013802e 0x8c0058031061e) (w 0x2e04280b10056 0x8fa018cb870469 0x13201ac03b00c6 0x56c01dc03b00fa)) (q (w 0x2074002800b0222 0x4c00b802300ea 0x214058809d057a 0x4c401d803c800b) (w 0x2e0058111026a 0x1ec278845b0035 0x1a470881210472 0x27404280130fa2)))) (q (q (q (w 0x5e04f800500d6 0x841bf81350069 0x2c40158023124e 0x1404f8025010a) (w 0xac79a4017802e 0x4f400580050026 0x27415e8085002e 0xf2002c0b10046)) (q (w 0xf2005c07900ba 0x42009c019003a 0x25e200bc01d011a 0x36c0ae401989e6) (w 0x22dc5da880f11da 0x87a00dc0050102 0x460028011008a 0x16418580310015))) (q (q (w 0x2e04280230002 0x24c004802310ad 0x13c56a400995ca 0xdf4003401d807a) (w 0x72003c20f0046 0x3401340138026 0xc2c02581490122 0x15c009822d061e)) (q (w 0x1c1078023002e 0x13c4597895a801b 0x2364463880508b6 0x94c46c4013800a) (w 0x22a00bc005041e 0x94c47088cf1662 0x26200ec20f0002 0x83c01b802900da))))) (q (q (q (q (w 0x5bc4fd4007800e 0x22dc45a88ad1862 0x1bc129800d000e 0x140008585041e) (w 0x54c4d880028043 0x1c8c406834d0aba 0xe9436686691186 0x1214003801b02de)) (q (w 0x5c00088e100de 0x14010820f04a6 0x19400f8d588007 0x20a400180db00b6) (w 0x8f433488c300be 0x5ec2e0834d0032 0x2394450880d074a 0x5bc000801711c2))) (q (q (w 0x8424280070036 0xe037820f04a6 0x1ec0a9808d0241 0x32c06d834d0072) (w 0x1da40448013100a 0x6c001845b0ad6 0x1bc129800702de 0x83c2ae8021090a)) (q (w 0x2cc40194003800a 0x1614107800d1156 0x3600280030002 0x200a009c0030039) (w 0x1446488c70106 0x1f9c0538442802f 0x6600284850fca 0x1c200dc0051bb1)))) (q (q (q (w 0x2cc400c801b1466 0x7c400980171c22 0xc006806f000e 0x2cf2001c001041e) (w 0xdf469a802f0246 0x5402b801100f6 0xc042802300ce 0x1f9c5248076800f)) (q (w 0x2ec2006cdc90002 0x1cc0298c730cd2 0x11c0658003000a 0x214003800b06da) (w 0x128c011813d0002 0x1e002800300a6 0x2144648bd70475 0x3403780070002))) (q (q (w 0xcc2518052800f 0x1400388ab037a 0x411b40078006 0x143f68e211602) (w 0x14a005c0870006 0x233c45a800b010e 0x1e0028003000e 0x184019400b811e)) (q (w 0x1e00280070016 0x17342e3800111a5 0x19c2005c0050006 0x18e40008085046e) (w 0x1e0018005000e 0x1be4020400d890a 0xa5473c893503f2 0x1dd448389d50f26)))))) (q (q (q (w 0x2c39187250e4e 0x2e00380030bea 0x315461f8c0517c1 0x1cc15e800b0886) (w 0x1c2fa815908a2 0x24a40f4400b8006 0x31dc36f86e314be 0x2fb419d84088023)) (q (w 0x1c8c3b487af0052 0x1b344c1898503ea 0xe94694805b047a 0x1f9c04087d1012e) (w 0x41c987e30fca 0x4e002800d000e 0x4c029815f118d 0x8c04280450196))) (q (q (w 0x16f40028003000e 0x329c0288043032a 0x246da8023010a 0x1425180010b0a) (w 0x1fb422b87e68013 0x402980810fca 0xc6da806f0946 0x207a009c005000e)) (q (w 0x1f8c46481f10016 0x4c4638893119e 0x214653806f0002 0x36d4251803f0046) (w 0x260308009000a 0xb80aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,231),(1,40),(2,229),(3,84),(4,215),(5,843800),(6,213),(7,14362312789),(8,25669016446495896252060470499627434349671166951432),(17,179),(22,132506251944093),(58,14362001432),(59,216),(66,185),(74,9298194957618987671645),(90,876646),(124,14362132566),(229,4612068861781056102408),(242,7895661374394757095449),(283,1080992019110461481),(1625,1878069770600489028),(1717,11946680473),(1741,1585320401323089951),(1767,1261055727171264537),(1800,1843353)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753262 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (w 0x2c09e84d100ed 0x208a005c00d0012 0x32cc6b587691b36 0x8c03b83a509a2) (w 0x232407c88d3012a 0x3c34280010016 0x1400680070012 0x1d40f288ba8017)) (q (w 0x1400380030012 0x373a009c669001b 0xb441181190022 0xe9403981cb100e) (w 0x1f9c33885bd046e 0x2d44698e11010a 0x400680131136 0x1c0058009001e))) (q (w 0x50006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h64 h91 h100 h122 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753262 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3951,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z900,(R u101 (R Z1904 u69 69) 101),Z2776⟩,⟨⟨Z184,Z4043,Z184,Z184⟩,(R u85 Z1107 85),(R u121 Z2109 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨Z501,(R u91 Z1372 91),Z2356,Z3510⟩,⟨(R Z670 u69 69),(R u127 Z1599 127),(R Z2487 u128 128),Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3973,(R u1 Z43 1),(R u1 Z43 1)⟩,Z933,(R u101 Z1939 101),Z2806⟩,⟨⟨(R Z349 u69 69),Z4095,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R Z2169 u122 122),(R u127 Z3251 127)⟩,⟨(R u91 Z541 91),Z1434,Z2376,Z3610⟩,⟨Z721,(R u36 Z1723 36),(R Z2593 u122 122),Z3861⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1012,(R u101 Z1996 101),(R Z2881 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1202 32),(R u124 Z2252 124),Z3331⟩,⟨(R (R Z586 u16 16) u28 28),Z1507,Z2413,Z3665⟩,⟨Z766,(R u36 Z1770 36),(R u36 Z2650 36),Z3907⟩⟩,⟨⟨⟨Z149,Z4021,Z149,Z149⟩,(R u85 Z1064 85),Z2031,(R u121 Z2942 121)⟩,⟨⟨Z475,Z4150,Z475,Z475⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2325,Z3434⟩,⟨Z610,Z1546,(R (R Z2456 u44 44) u64 64),Z3754⟩,⟨Z821,(R u36 Z1841 36),(R u124 Z2688 124),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3955,(R u65 Z23 65),(R u65 Z23 65)⟩,Z906,(R u37 Z1908 37),Z2791⟩,⟨⟨Z284,Z4048,Z284,Z284⟩,(R u85 Z1111 85),(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z505,(R u91 Z1384 91),Z2362,Z3517⟩,⟨(R Z697 u16 16),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2560,Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3977,(R u65 Z63 65),(R u65 Z63 65)⟩,Z946,Z1958,(R u127 Z2837 127)⟩,⟨⟨Z395,Z4114,Z395,Z395⟩,(R u85 Z1169 85),Z2197,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨Z545,Z1447,Z2382,Z3618⟩,⟨Z740,(R u36 Z1728 36),Z2623,Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4002,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1019,(R u101 Z2000 101),Z2886⟩,⟨⟨Z455,Z4134,Z455,Z455⟩,Z1224,(R u124 Z2259 124),Z3340⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1514 32),Z2417,Z3689⟩,⟨Z772,(R u36 Z1775 36),(R u36 Z2657 36),Z3911⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4026,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1069 85),Z2047,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z484,Z4158,Z484,Z484⟩,(R (R Z1314 u28 28) u58 58),Z2333,Z3452⟩,⟨Z615,(R Z1550 u96 96),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3759⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1876 37),(R u37 (R u21 Z2716 21) 37),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,Z922,(R u37 Z1915 37),Z2795⟩,⟨⟨Z288,Z4084,Z288,Z288⟩,(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨Z512,(R (R u91 Z1392 91) u123 123),Z2368,Z3524⟩,⟨Z708,Z1659,(R Z2567 u58 58),Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z970 91),(R u37 Z1962 37),(R u127 Z2849 127)⟩,⟨⟨Z403,Z4118,Z403,Z403⟩,Z1182,Z2205,(R u127 (R Z3263 u123 123) 127)⟩,⟨(R u91 Z550 91),(R u85 Z1482 85),Z2389,Z3651⟩,⟨(R Z749 u16 16),Z1755,Z2639,Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4007,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1040,(R u36 Z2017 36),(R Z2906 u128 128)⟩,⟨⟨Z463,Z4139,Z463,Z463⟩,(R u121 (R u91 Z1265 91) 121),(R Z2271 u100 100),Z3393⟩,⟨Z595,Z1518,(R u127 Z2424 127),Z3712⟩,⟨Z804,Z1810,(R u36 Z2666 36),Z3919⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4030,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 Z1077 21),Z2057,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨Z491,(R Z1336 u122 122),Z2341,Z3467⟩,⟨Z621,(R u32 Z1561 32),Z2468,Z3763⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),(R u101 (R u85 Z2746 85) 101),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3968,(R u1 Z37 1),(R u1 Z37 1)⟩,Z927,(R u101 Z1935 101),Z2799⟩,⟨⟨Z331,Z4088,Z331,Z331⟩,(R u21 Z1142 21),(R Z2164 u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨Z519,(R u124 (R u91 Z1424 91) 124),Z2372,Z3566⟩,⟨Z717,(R u101 (R u65 Z1698 65) 101),(R Z2588 u122 122),Z3832⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,Z985,(R u101 Z1986 101),Z2859⟩,⟨⟨(R u1 Z411 1),Z4124,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1197 32),(R Z2220 u123 123),Z3323⟩,⟨(R u91 Z558 91),Z1496,(R Z2408 u63 63),Z3658⟩,⟨Z759,(R Z1760 u100 100),(R Z2645 u123 123),Z3899⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R Z2911 u128 128)⟩,⟨⟨Z471,Z4144,Z471,Z471⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2307 101),Z3417⟩,⟨Z600,Z1536,(R u127 Z2428 127),Z3718⟩,⟨Z812,(R u36 Z1819 36),(R u124 Z2678 124),Z3923⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,(R u21 Z1086 21),(R u121 Z2096 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨Z497,(R Z1340 u122 122),Z2345,Z3501⟩,⟨Z648,(R u127 Z1595 127),(R Z2482 u128 128),Z3780⟩,⟨Z896,(R u101 Z1895 101),Z2767,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3952,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1905,Z2777⟩,⟨⟨(R Z190 u100 100),Z4044,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1108 85),Z2112,(R u121 Z3150 121)⟩,⟨Z502,(R u91 Z1373 91),Z2358,Z3512⟩,⟨Z671,(R u32 Z1608 32),(R u121 Z2516 121),Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,Z934,(R u101 Z1940 101),Z2812⟩,⟨⟨(R Z352 u69 69),Z4096,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1166 85),Z2170,(R u127 Z3252 127)⟩,⟨Z542,(R u124 Z1435 124),Z2377,Z3615⟩,⟨Z722,(R u36 Z1724 36),Z2594,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1013 u28 28),(R u101 Z1997 101),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z446 65),Z4129,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1214,Z2253,Z3333⟩,⟨(R (R Z587 u16 16) u44 44),(R u32 Z1511 32),(R u127 Z2414 127),Z3666⟩,⟨Z767,(R u36 Z1771 36),Z2651,Z3908⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4023,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1065 85),Z2035,(R u121 Z2943 121)⟩,⟨⟨Z476,Z4152,Z476,Z476⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2329,Z3436⟩,⟨Z612,(R Z1547 u96 96),(R (R Z2457 u16 16) u44 44),Z3755⟩,⟨(R Z826 u96 96),(R (R u36 Z1842 36) u44 44),(R u124 Z2691 124),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3956,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,(R u37 Z1910 37),Z2792⟩,⟨⟨Z285,Z4081,Z285,Z285⟩,(R u85 Z1112 85),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z506,(R (R u91 Z1389 91) u123 123),Z2365,Z3519⟩,⟨Z702,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z2562 u49 49) u58 58),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3979,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z962 u27 27),(R u37 Z1959 37),Z2838⟩,⟨⟨Z400,Z4115,Z400,Z400⟩,(R u85 Z1170 85),Z2198,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨(R u91 Z546 91),(R u85 Z1475 85),Z2383,Z3619⟩,⟨Z743,Z1729,Z2626,Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4003,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1036,Z2009,Z2891⟩,⟨⟨Z459,Z4135,Z459,Z459⟩,Z1227,(R u124 Z2261 124),Z3341⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1515 32),(R u127 Z2418 127),Z3690⟩,⟨Z773,Z1791,(R u36 Z2659 36),Z3914⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4027,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1073 85),Z2051,(R (R (R u59 (R Z3024 u27 27) 59) u60 60) u63 63)⟩,⟨⟨Z486,Z4159,Z486,Z486⟩,Z1325,Z2335,Z3456⟩,⟨Z616,(R Z1552 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3760⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1880 37),(R u101 (R u85 Z2736 85) 101),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,Z923,(R u101 Z1932 101),Z2796⟩,⟨⟨Z289,Z4085,Z289,Z289⟩,(R u21 Z1131 21),Z2147,Z3194⟩,⟨Z513,(R (R u91 Z1393 91) u123 123),Z2369,Z3525⟩,⟨Z709,(R u37 (R u1 Z1666 1) 37),Z2579,Z3829⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z971 91),(R u37 Z1969 37),(R u127 Z2850 127)⟩,⟨⟨Z404,Z4119,Z404,Z404⟩,(R u32 Z1187 32),Z2211,Z3319⟩,⟨(R u91 Z554 91),(R u85 Z1484 85),Z2391,Z3653⟩,⟨Z751,Z1756,(R Z2641 u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4008,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1041,Z2019,(R Z2907 u128 128)⟩,⟨⟨Z465,Z4141,Z465,Z465⟩,(R u121 Z1268 121),(R u37 Z2278 37),Z3395⟩,⟨Z596,Z1519,(R u127 Z2425 127),Z3713⟩,⟨Z805,Z1811,Z2674,Z3920⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4032,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u21 Z1078 21),(R Z2058 u100 100),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z492,(R Z1337 u122 122),Z2342,Z3491⟩,⟨Z622,(R (R Z1579 u27 27) u63 63),Z2470,Z3764⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),Z2753,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3970,(R u1 Z38 1),(R u1 Z38 1)⟩,Z929,(R u101 Z1936 101),Z2802⟩,⟨⟨Z334,Z4089,Z334,Z334⟩,(R u21 Z1143 21),(R Z2166 u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨Z521,(R u91 Z1428 91),Z2373,Z3568⟩,⟨Z718,(R u101 (R u65 Z1703 65) 101),(R Z2589 u122 122),Z3854⟩⟩,⟨⟨⟨Z88,Z3995,Z88,Z88⟩,Z989,(R u101 Z1987 101),Z2872⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4125,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R u32 Z1199 32),(R Z2221 u123 123),Z3325⟩,⟨Z560,Z1500,Z2409,Z3660⟩,⟨Z760,(R Z1761 u100 100),(R Z2646 u123 123),Z3900⟩⟩,⟨⟨⟨Z139,Z4014,Z139,Z139⟩,(R u85 Z1060 85),(R u36 Z2028 36),(R u121 Z2939 121)⟩,⟨⟨Z472,Z4146,Z472,Z472⟩,(R u121 Z1280 121),(R u101 Z2310 101),Z3427⟩,⟨Z603,Z1543,Z2430,Z3742⟩,⟨Z814,(R u36 Z1821 36),(R u124 Z2682 124),Z3926⟩⟩,⟨⟨⟨Z178,Z4040,Z178,Z178⟩,(R u85 Z1103 85),(R u121 Z2100 121),(R u121 Z3137 121)⟩,⟨Z498,(R u91 Z1368 91),Z2346,Z3503⟩,⟨Z650,(R u91 Z1596 91),(R Z2484 u128 128),Z3782⟩,⟨Z897,(R u101 Z1896 101),Z2768,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3953,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,(R u37 Z1906 37),Z2778⟩,⟨⟨(R Z191 u100 100),Z4045,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1109 85),Z2117,Z3158⟩,⟨Z503,(R u91 Z1375 91),Z2359,Z3514⟩,⟨Z690,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2537,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,Z936,(R u101 Z1941 101),Z2813⟩,⟨⟨(R Z378 u16 16),Z4099,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1167 85),Z2188,(R u127 Z3253 127)⟩,⟨Z543,(R u124 Z1436 124),Z2379,Z3616⟩,⟨Z723,(R u36 Z1726 36),Z2613,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1014 u28 28),(R u101 Z1998 101),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z447 65),Z4131,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1218,(R u124 Z2255 124),Z3337⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u32 Z1512 32),Z2415,Z3668⟩,⟨Z768,(R u36 Z1773 36),(R u36 Z2653 36),Z3909⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4024,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u85 Z1066 85),Z2045,(R u121 Z2944 121)⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2330,Z3437⟩,⟨Z613,(R Z1548 u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3756⟩,⟨(R Z827 u96 96),(R (R u36 Z1843 36) u44 44),(R Z2696 u100 100),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3957,(R u65 Z26 65),(R u65 Z26 65)⟩,Z920,(R u37 Z1911 37),Z2793⟩,⟨⟨Z286,Z4082,Z286,Z286⟩,Z1128,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z507,(R (R u91 Z1390 91) u123 123),Z2366,Z3521⟩,⟨Z705,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R Z2563 u49 49) u58 58),Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3981,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z967 91),(R u37 Z1960 37),(R u127 Z2840 127)⟩,⟨⟨Z401,Z4116,Z401,Z401⟩,(R u85 Z1171 85),Z2201,(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨Z547,(R u85 Z1478 85),Z2386,Z3620⟩,⟨Z744,Z1732,Z2627,Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,Z2011,Z2892⟩,⟨⟨Z460,Z4136,Z460,Z460⟩,(R Z1229 u96 96),(R u124 Z2265 124),Z3372⟩,⟨Z592,(R u32 Z1516 32),(R u127 Z2420 127),Z3708⟩,⟨Z774,Z1808,Z2660,Z3916⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,(R u85 (R Z1075 u69 69) 85),Z2052,(R u124 Z3098 124)⟩,⟨⟨Z488,Z4163,Z488,Z488⟩,Z1326,Z2336,Z3458⟩,⟨Z617,Z1553,Z2462,Z3761⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1885 37),(R u101 (R u85 Z2742 85) 101),Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3963,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z924,(R u101 Z1933 101),Z2797⟩,⟨⟨(R Z296 u69 69),Z4086,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1132 21),Z2148,Z3204⟩,⟨Z516,(R u91 Z1422 91),Z2370,Z3563⟩,⟨Z713,(R u37 (R u1 Z1672 1) 37),Z2580,Z3830⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3990,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z980 91),(R u37 Z1972 37),(R u127 Z2852 127)⟩,⟨⟨Z405,Z4120,Z405,Z405⟩,(R u32 Z1191 32),(R Z2217 u123 123),Z3321⟩,⟨(R u91 Z555 91),(R u85 Z1487 85),Z2395,Z3654⟩,⟨Z756,Z1757,(R Z2642 u123 123),Z3895⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4009,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1048 21),(R u36 Z2022 36),(R Z2909 u128 128)⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,(R u121 Z1271 121),(R u37 Z2285 37),Z3401⟩,⟨Z597,Z1532,Z2426,Z3715⟩,⟨Z807,(R Z1813 u100 100),(R u124 Z2675 124),Z3921⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,(R u21 Z1080 21),(R Z2060 u100 100),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨Z495,(R Z1338 u122 122),Z2343,Z3495⟩,⟨Z645,(R u91 Z1591 91),Z2472,Z3776⟩,⟨Z883,(R u101 Z1891 101),Z2764,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,Z930,(R u101 Z1937 101),Z2803⟩,⟨⟨Z335,Z4090,Z335,Z335⟩,(R u85 Z1157 85),(R Z2167 u122 122),(R Z3209 u122 122)⟩,⟨(R Z538 u27 27),(R u124 (R u91 Z1429 91) 124),Z2374,Z3569⟩,⟨Z719,(R u101 (R u65 Z1704 65) 101),(R Z2591 u122 122),Z3855⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3996,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1010 u28 28),(R u101 Z1988 101),Z2875⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1200 32),(R Z2222 u123 123),Z3327⟩,⟨Z565,(R u32 Z1501 32),(R u127 Z2411 127),Z3661⟩,⟨Z762,(R Z1762 u100 100),Z2647,Z3901⟩⟩,⟨⟨⟨Z141,Z4017,Z141,Z141⟩,(R u85 Z1061 85),(R u36 Z2029 36),(R u121 Z2940 121)⟩,⟨⟨Z473,Z4148,Z473,Z473⟩,Z1288,(R u101 Z2313 101),Z3432⟩,⟨Z604,Z1544,Z2435,Z3746⟩,⟨Z816,(R u36 Z1825 36),(R u124 Z2684 124),Z3927⟩⟩,⟨⟨⟨Z179,Z4041,Z179,Z179⟩,(R u85 Z1104 85),(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨Z499,(R u91 Z1369 91),Z2348,Z3505⟩,⟨Z651,(R u127 (R u91 Z1597 91) 127),(R Z2485 u128 128),Z3783⟩,⟨Z898,(R u101 Z1898 101),Z2770,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,Z904,(R u37 Z1907 37),Z2790⟩,⟨⟨(R Z270 u5 5),Z4046,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1110 85),Z2135,Z3178⟩,⟨Z504,(R u91 Z1381 91),Z2361,Z3515⟩,⟨(R Z694 u16 16),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2541,Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3976,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,Z1957,(R Z2832 u63 63)⟩,⟨⟨Z392,Z4100,Z392,Z392⟩,(R u85 Z1168 85),(R (R Z2192 u41 41) u44 44),(R u127 Z3257 127)⟩,⟨(R u91 Z544 91),(R u124 Z1440 124),Z2380,Z3617⟩,⟨Z724,(R u36 Z1727 36),(R Z2617 u49 49),Z3874⟩⟩,⟨⟨⟨Z113,Z4001,Z113,Z113⟩,(R Z1015 u28 28),(R u101 Z1999 101),(R Z2885 u64 64)⟩,⟨⟨(R u65 Z450 65),Z4133,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1220,Z2256,Z3339⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1513 32),(R u127 Z2416 127),Z3670⟩,⟨Z771,(R u36 Z1774 36),Z2654,Z3910⟩⟩,⟨⟨⟨Z155,Z4025,Z155,Z155⟩,(R u85 Z1068 85),Z2046,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z479,Z4155,Z479,Z479⟩,(R (R Z1313 u25 25) u58 58),Z2332,Z3439⟩,⟨Z614,(R Z1549 u96 96),(R (R Z2459 u16 16) u64 64),Z3758⟩,⟨Z830,(R (R u36 Z1844 36) u44 44),(R u37 (R u21 Z2710 21) 37),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3959,(R u65 Z27 65),(R u65 Z27 65)⟩,Z921,(R u37 Z1913 37),Z2794⟩,⟨⟨Z287,Z4083,Z287,Z287⟩,Z1129,(R (R Z2142 u41 41) u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨Z509,(R (R u91 Z1391 91) u123 123),Z2367,Z3522⟩,⟨Z706,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R Z2565 u49 49) u58 58),Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,(R u37 Z1961 37),(R u127 Z2841 127)⟩,⟨⟨Z402,Z4117,Z402,Z402⟩,Z1180,Z2203,(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨(R u91 Z548 91),(R u85 Z1481 85),Z2387,Z3635⟩,⟨(R Z747 u16 16),Z1737,Z2630,Z3878⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4006,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R u36 Z2016 36),Z2897⟩,⟨⟨Z462,Z4137,Z462,Z462⟩,(R Z1230 u96 96),(R u124 Z2268 124),Z3378⟩,⟨Z593,Z1517,Z2421,Z3710⟩,⟨Z775,Z1809,(R u36 Z2663 36),Z3918⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4029,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1076,Z2053,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨Z489,Z1331,Z2340,Z3460⟩,⟨Z619,(R u32 Z1556 32),Z2466,Z3762⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2745 85) 101),Z3938⟩⟩⟩,⟨⟨⟨⟨Z35,Z3964,Z35,Z35⟩,Z925,(R u101 Z1934 101),Z2798⟩,⟨⟨(R Z298 u69 69),Z4087,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1140 21),Z2154,(R (R Z3205 u122 122) u128 128)⟩,⟨Z517,(R u91 Z1423 91),Z2371,Z3564⟩,⟨Z714,(R u101 (R u65 Z1692 65) 101),Z2583,Z3831⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3991,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z982 91),(R u101 Z1985 101),Z2855⟩,⟨⟨(R u1 Z408 1),Z4122,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1193 32),(R Z2219 u123 123),Z3322⟩,⟨(R u91 Z557 91),(R u85 Z1493 85),(R Z2403 u63 63),Z3656⟩,⟨Z757,Z1758,(R Z2644 u123 123),Z3897⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4010,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1052 21),(R u36 Z2023 36),(R Z2910 u128 128)⟩,⟨⟨Z470,Z4143,Z470,Z470⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2304 101),Z3403⟩,⟨Z598,Z1533,(R u127 Z2427 127),Z3716⟩,⟨Z808,(R Z1814 u100 100),Z2677,Z3922⟩⟩,⟨⟨⟨Z173,Z4037,Z173,Z173⟩,(R u21 Z1083 21),(R u121 Z2093 121),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z496,(R Z1339 u122 122),Z2344,Z3500⟩,⟨Z647,(R u127 (R u91 Z1592 91) 127),Z2474,Z3778⟩,⟨Z894,(R u101 Z1894 101),Z2765,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3972,(R u1 Z41 1),(R u1 Z41 1)⟩,Z932,(R u101 Z1938 101),Z2804⟩,⟨⟨Z346,Z4093,Z346,Z346⟩,(R u85 Z1158 85),(R Z2168 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨Z539,(R u124 (R u91 Z1430 91) 124),Z2375,Z3570⟩,⟨Z720,Z1712,(R Z2592 u122 122),Z3856⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3997,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1011 u28 28),(R u101 Z1995 101),(R Z2880 u64 64)⟩,⟨⟨(R u65 Z441 65),Z4127,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1201,Z2250,Z3328⟩,⟨Z567,(R u32 Z1504 32),Z2412,Z3663⟩,⟨Z763,Z1765,Z2648,Z3905⟩⟩,⟨⟨⟨Z146,Z4020,Z146,Z146⟩,(R u85 Z1062 85),(R u36 Z2030 36),(R u121 Z2941 121)⟩,⟨⟨Z474,Z4149,Z474,Z474⟩,Z1305,(R u101 Z2320 101),Z3433⟩,⟨Z606,Z1545,Z2437,Z3752⟩,⟨Z818,(R (R u36 Z1839 36) u44 44),Z2686,Z3929⟩⟩,⟨⟨⟨Z181,Z4042,Z181,Z181⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z500,(R u91 Z1370 91),Z2353,Z3509⟩,⟨(R Z665 u69 69),(R u127 (R u91 Z1598 91) 127),(R Z2486 u128 128),Z3786⟩,⟨Z899,(R u101 Z1901 101),Z2771,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

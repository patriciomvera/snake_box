import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2613854 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106114751783081) (lf 129757943185604) (lf 136349643374616)) (node (lf 7674638256168252850312) (lf 139100905906333) (lf 16040960177) (lf 14362894422)) (node (lf 972861642219094152) (lf 7047094341) (lf 17249067233) (lf 972861642219094152)) (node (lf 11611218085) (lf 972895731106496662) (lf 3424585) (lf 11611218085))) (node (node (lf 9463472261) (lf 12282388627) (lf 1071984270166999206) (lf 12886237248)) (node (lf 46732801155093) (lf 140200686117039) (lf 1728691) (lf 17046683732)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 3227907) (lf 8117414155484147122316)) (node (lf 127005875314855) (lf 53332555767885) (lf 3408225) (lf 127005875314855))) (node (node (lf 13355901063) (lf 100617260679318) (lf 1908905) (lf 11275165736)) (node (lf 47832446984199) (lf 141300197744829) (lf 16980599003) (lf 16643981419)) (node (lf 35736342732825) (lf 14027448463) (lf 3473689) (lf 35736342732825)) (node (lf 1044931881915957412) (lf 69825498701915) (lf 3252619) (lf 1044931881915957412))) (node (node (lf 92919001391241) (lf 68723839311917) (lf 16980484269) (lf 136351656640566)) (node (lf 118209782145159) (lf 5704884293) (lf 210015244632126) (lf 118209782145159)) (node (lf 12953329809) (lf 15101206673) (lf 3309867) (lf 12953329809)) (node (lf 1433647) (lf 14967038159) (lf 10939924496) (lf 1433647)))) (node (node (node (lf 1597573) (lf 11879702673) (lf 129757942939812) (lf 92369446043676)) (node (lf 10403094675) (lf 69823350956091) (lf 17248886961) (lf 16643981379)) (node (lf 12550643867) (lf 12175328519692063703106) (lf 141304224751809) (lf 12550643867)) (node (lf 12148121765) (lf 123709622509721) (lf 3293515) (lf 12148121765))) (node (node (lf 13221601413) (lf 103366241173652) (lf 1908841) (lf 14362632278)) (node (lf 99516339626131) (lf 12819292335) (lf 991285) (lf 15772336214)) (node (lf 14966595735) (lf 14832771277) (lf 3350935) (lf 14966595735)) (node (lf 127005338427527) (lf 53332555702301) (lf 3539297) (lf 127005338427527))) (node (node (lf 22541666164743) (lf 12819341499) (lf 909419) (lf 12080144436)) (node (lf 118207768879251) (lf 1153027620231151792) (lf 9372081034554964132026) (lf 17046683755)) (node (lf 53330676293661) (lf 16040845519) (lf 3178789) (lf 53330676293661)) (node (lf 1433773) (lf 69825364451415) (lf 3506553) (lf 1433773))) (node (node (lf 95118293082253) (lf 139101174472891) (lf 13503516619794991923246) (lf 12885590080)) (node (lf 13745439023113) (lf 112163408068740) (lf 1153061709118554334) (lf 13745439023113)) (node (lf 123705863938193) (lf 14698569875) (lf 3506487) (lf 123705863938193)) (node (lf 12819243183) (lf 1843297) (lf 123154966773776) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 12953460909) (lf 1612349146718330950) (lf 10469670940)) (node (lf 7748434236364146507923) (lf 69823216705591) (lf 1153052362329948336) (lf 17046683715)) (node (lf 1286173) (lf 1925325) (lf 17249018081) (lf 1286173)) (node (lf 30239724216359) (lf 123159866687640) (lf 3391829) (lf 30239724216359))) (node (node (lf 1105927) (lf 1499191) (lf 8121032745) (lf 16643981347)) (node (lf 702645114753925252) (lf 9371810785588751548590) (lf 2039929) (lf 126458870415456)) (node (lf 12819030159) (lf 13758931085) (lf 3514795) (lf 12819030159)) (node (lf 8486322024707295297670) (lf 139103053766813) (lf 3457383) (lf 8486322024707295297670))) (node (node (lf 2751537157) (lf 16845889723) (lf 2056427) (lf 12080472116)) (node (lf 100615582834823) (lf 1153027620096835744) (lf 139104127525053) (lf 100615582834823)) (node (lf 10625756950164750401552) (lf 6510223437) (lf 3424553) (lf 10625756950164750401552)) (node (lf 1053944579064430754) (lf 15101321431) (lf 3416479) (lf 1053944579064430754))) (node (node (lf 13892722831) (lf 106115557138605) (lf 17114718415) (lf 12885778496)) (node (lf 1261025489527668744) (lf 5839052807) (lf 1148555359906676926) (lf 1261025489527668744)) (node (lf 303139) (lf 1761367) (lf 3375425) (lf 303139)) (node (lf 16040452263) (lf 1585320401323032608) (lf 10939990040) (lf 16040452263)))) (node (node (node (lf 1409359877) (lf 12282405043) (lf 128108608413863) (lf 136349911810076)) (node (lf 46731190509587) (lf 106115691372719) (lf 2056403) (lf 876628)) (node (lf 103914386137229) (lf 1794243) (lf 3162371) (lf 103914386137229)) (node (lf 100617059377319) (lf 14698569883) (lf 3490135) (lf 100617059377319))) (node (node (lf 13355786375) (lf 1396149973036613654) (lf 16712016103) (lf 17046986878)) (node (lf 30238247673863) (lf 1441187619047702560) (lf 17181909208) (lf 139653010145376)) (node (lf 999903581619568782) (lf 6375989319) (lf 3211543) (lf 999903581619568782)) (node (lf 10920940888539839889416) (lf 139103053652125) (lf 3211631) (lf 10920940888539839889416))) (node (node (lf 84122371432583) (lf 1548349) (lf 1941677) (lf 12214501430)) (node (lf 14429642899) (lf 1630403) (lf 1139548160517701820) (lf 14429642899)) (node (lf 15100813469) (lf 14027448465) (lf 3162411) (lf 15100813469)) (node (lf 15906250925) (lf 140202699612375) (lf 3506559) (lf 15906250925))) (node (node (lf 114908697059469) (lf 139101174472861) (lf 140203773452463) (lf 139650862661696)) (node (lf 119307817394325) (lf 127008023044231) (lf 141304359002305) (lf 119307817394325)) (node (lf 1859747) (lf 119311441748167) (lf 3547567) (lf 1859747)) (node (lf 1450033) (lf 9445746397716005126304) (lf 10201235480) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 11879702697) (lf 129757943185572) (lf 138548666662936)) (node (lf 7674638256168252833928) (lf 9298023808194401632412) (lf 17248936145) (lf 15033172035)) (node (lf 972865490711134344) (lf 1477237857080344584) (lf 17249067201) (lf 972865490711134344)) (node (lf 99517145063557) (lf 999917878962077846) (lf 3457353) (lf 99517145063557))) (node (node (lf 10000343173) (lf 1482805) (lf 1044962122311188646) (lf 1597603)) (node (lf 46731190509573) (lf 12819325111) (lf 137454121795762) (lf 123159664394326)) (node (lf 8117414157133615890572) (lf 6241755205) (lf 3252619) (lf 8117414157133615890572)) (node (lf 127004935774343) (lf 68725987057749) (lf 3440993) (lf 127004935774343))) (node (node (lf 13356032135) (lf 104465886920854) (lf 16712016041) (lf 136350717116456)) (node (lf 10256632912558071889926) (lf 141300197728433) (lf 16980598971) (lf 16644923512)) (node (lf 53328528777241) (lf 14966972615) (lf 3490073) (lf 53328528777241)) (node (lf 1044928033423917192) (lf 53332690001999) (lf 3375481) (lf 1044928033423917192))) (node (node (lf 756688309476966532) (lf 68723839311901) (lf 1957999) (lf 138550679928886)) (node (lf 7896026202252887867526) (lf 5704818693) (lf 210015244501054) (lf 7896026202252887867526)) (node (lf 15100813457) (lf 1008921229322190992) (lf 3359031) (lf 15100813457)) (node (lf 4228259887) (lf 17114587351) (lf 92368640737296) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 106114751766697) (lf 1892455) (lf 105563585773596)) (node (lf 14161191059) (lf 35738356211759) (lf 1153052362330144976) (lf 16644595832)) (node (lf 14698127515) (lf 1695949) (lf 17249050849) (lf 14698127515)) (node (lf 12148056197) (lf 136903762043033) (lf 3342667) (lf 12148056197))) (node (node (lf 11074183301) (lf 99517749035156) (lf 8121032807) (lf 15033720928)) (node (lf 99516339658901) (lf 140200551833775) (lf 1024085) (lf 136353804124246)) (node (lf 14966841505) (lf 15906513101) (lf 3416479) (lf 14966841505)) (node (lf 127005875298439) (lf 68725987057693) (lf 3359079) (lf 127005875298439))) (node (node (lf 1677795335) (lf 12685107355) (lf 1941739) (lf 13087703092)) (node (lf 10268893319) (lf 1153027620231151776) (lf 2072701) (lf 138555109113976)) (node (lf 35736342700049) (lf 16040714383) (lf 3309861) (lf 35736342700049)) (node (lf 1417379) (lf 69825364418639) (lf 3539321) (lf 1417379))) (node (node (lf 112710479126669) (lf 103916399665309) (lf 17114718439) (lf 117660629778496)) (node (lf 1261025489527685140) (lf 1630279) (lf 1153061709118554302) (lf 1261025489527685140)) (node (lf 106113677861009) (lf 981902380672499858) (lf 3522871) (lf 106113677861009)) (node (lf 16040468655) (lf 1585320401457348688) (lf 136349106503696) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 11879686289) (lf 1612349146718330918) (lf 117658213859356)) (node (lf 1220629) (lf 106115691405495) (lf 1153052362061512880) (lf 14362001492)) (node (lf 33537319477269) (lf 1695939) (lf 17249018049) (lf 33537319477269)) (node (lf 56628003282983) (lf 136354006220952) (lf 3359063) (lf 56628003282983))) (node (node (lf 4764917767) (lf 34638307581975) (lf 1908967) (lf 16644333688)) (node (lf 1237015) (lf 1581121) (lf 25233924200) (lf 15033262176)) (node (lf 855771900466610318) (lf 15906611405) (lf 3547567) (lf 855771900466610318)) (node (lf 1384489) (lf 139103322218701) (lf 3506535) (lf 1384489))) (node (node (lf 1677860873) (lf 12550824091) (lf 1639378441399517228) (lf 136351522422836)) (node (lf 118207768879239) (lf 565315) (lf 1153060609606910172) (lf 118207768879239)) (node (lf 10805813401) (lf 6510223377) (lf 3457321) (lf 10805813401)) (node (lf 3288703013) (lf 140202833862863) (lf 3359103) (lf 3288703013))) (node (node (lf 11745222791) (lf 106115557138589) (lf 17114718383) (lf 15772155968)) (node (lf 119307280507029) (lf 6912794631) (lf 141304359002361) (lf 119307280507029)) (node (lf 1351843) (lf 188022797295686) (lf 3440961) (lf 1351843)) (node (lf 16040583343) (lf 123710025212121) (lf 105563317338136) (lf 16040583343)))) (node (node (node (lf 4630585349) (lf 12550840499) (lf 127008828350631) (lf 138548935098396)) (node (lf 15944596496389) (lf 12953575607) (lf 2056371) (lf 1925204)) (node (lf 6936696433977169445004) (lf 1053962173398220994) (lf 3187075) (lf 6936696433977169445004)) (node (lf 96218610196615) (lf 1810525) (lf 3539287) (lf 96218610196615))) (node (node (lf 11208351879) (lf 105015642841255) (lf 15638257833) (lf 105564391079976)) (node (lf 47830433718279) (lf 1441187619047604256) (lf 16712007896) (lf 15435915366)) (node (lf 999903581619536014) (lf 7449862223) (lf 3375385) (lf 999903581619536014)) (node (lf 10920940892388331929608) (lf 1008927827197264028) (lf 3285391) (lf 10920940892388331929608))) (node (node (lf 92919001325703) (lf 35738222026781) (lf 16980484301) (lf 117659958689846)) (node (lf 118209782145171) (lf 1728707) (lf 1153060608667254972) (lf 118209782145171)) (node (lf 10805780625) (lf 15101206733) (lf 3195179) (lf 10805780625)) (node (lf 12684992677) (lf 14967070935) (lf 3539327) (lf 12684992677))) (node (node (lf 6493974569610265067656) (lf 103915996946589) (lf 131407143362735) (lf 688195)) (node (lf 119307280490633) (lf 1035945575865442498) (lf 17249067257) (lf 119307280490633)) (node (lf 1351717) (lf 119311441649815) (lf 3293509) (lf 1351717)) (node (lf 35737416622121) (lf 9445746397715736690848) (lf 117657945423896) (lf 35737416622121))))) (node (node (node (node (lf 1204357) (lf 106114751783057) (lf 127558517031076) (lf 139648178307096)) (node (lf 1543675923) (lf 1564735) (lf 17248919729) (lf 15033983072)) (node (lf 972865490711117960) (lf 1477237857751449608) (lf 17249050873) (lf 972865490711117960)) (node (lf 12148088997) (lf 999917328870719638) (lf 3490121) (lf 12148088997))) (node (node (lf 11074084997) (lf 103915996881045) (lf 1071984270166769830) (lf 688163)) (node (lf 83417800140907063963435012) (lf 140200551866551) (lf 1024121) (lf 126458199326806)) (node (lf 14966595739) (lf 100344827939109294114897932) (lf 3293443) (lf 14966595739)) (node (lf 100617059360903) (lf 53332555767837) (lf 3490145) (lf 100617059360903))) (node (node (lf 7305658333200028598407) (lf 855784546461073558) (lf 16712016041) (lf 138549740404776)) (node (lf 10268893331) (lf 141300197728417) (lf 17114816699) (lf 16912449643)) (node (lf 35736342732817) (lf 16040714439) (lf 3522841) (lf 35736342732817)) (node (lf 1044931881915941000) (lf 69825498701911) (lf 3424633) (lf 1044931881915941000))) (node (node (lf 86321394720901) (lf 95509714816837451367415836) (lf 69826438291535) (lf 12885450816)) (node (lf 1253401) (lf 11953868503918561476612) (lf 1720444884026638398) (lf 1253401)) (node (lf 15101075617) (lf 14698602707) (lf 3424567) (lf 15101075617)) (node (lf 7449485359) (lf 17114587343) (lf 13087408144) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 11879686313) (lf 61029942616103) (lf 10469531676)) (node (lf 14161207443) (lf 69823350956087) (lf 1153052362330144944) (lf 16912449603)) (node (lf 14698373275) (lf 1679555) (lf 17249050817) (lf 14698373275)) (node (lf 6641602578041397330052) (lf 136904298930329) (lf 3391821) (lf 6641602578041397330052))) (node (node (lf 13221666949) (lf 846776247694688404) (lf 66527500754985) (lf 15436374118)) (node (lf 99516071190661) (lf 17114325175) (lf 1024053) (lf 138552827412566)) (node (lf 10403111055) (lf 14832738501) (lf 3449251) (lf 10403111055)) (node (lf 6715398561535624495238) (lf 139103322218715) (lf 3408231) (lf 6715398561535624495238))) (node (node (lf 2751537159) (lf 16845873339) (lf 1958123) (lf 12080283700)) (node (lf 12282175639) (lf 9445602264933595480224) (lf 141304224768189) (lf 139654620758136)) (node (lf 53330676293657) (lf 1712209) (lf 3326245) (lf 53330676293657)) (node (lf 1532079) (lf 15101321435) (lf 3187075) (lf 1532079))) (node (node (lf 9731956871) (lf 139100906021045) (lf 16040911055) (lf 123158187999296)) (node (lf 1261021641035644936) (lf 5839118407) (lf 1153061709118423230) (lf 1261021641035644936)) (node (lf 123705863905425) (lf 51132995510293) (lf 3277117) (lf 123705863905425)) (node (lf 12819226791) (lf 1585320401457348640) (lf 138548129792016) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 12953460905) (lf 1612345848116068390) (lf 123155772080156)) (node (lf 15944596496403) (lf 12953575611) (lf 1153051262549885104) (lf 15033172052)) (node (lf 33537050976269) (lf 1794255) (lf 141303956119745) (lf 33537050976269)) (node (lf 56628540153895) (lf 136354476007576) (lf 3424599) (lf 56628540153895))) (node (node (lf 10134560903) (lf 170428463505446) (lf 16712016103) (lf 16912449571)) (node (lf 30238247673875) (lf 35738356162593) (lf 140754200363224) (lf 136354475212896)) (node (lf 999887088542466190) (lf 5436465223) (lf 3383707) (lf 999887088542466190)) (node (lf 57727649128487) (lf 123709890863261) (lf 3539303) (lf 57727649128487))) (node (node (lf 2751602697) (lf 16845856923) (lf 2072813) (lf 138550545711156)) (node (lf 118209782161559) (lf 581699) (lf 1153060609606910140) (lf 118209782161559)) (node (lf 10805813393) (lf 15101206735) (lf 3506473) (lf 10805813393)) (node (lf 11879686309) (lf 15101321423) (lf 3383707) (lf 11879686309))) (node (node (lf 13892706439) (lf 139101174472885) (lf 16040714415) (lf 136352327729216)) (node (lf 119307817394327) (lf 127008023109831) (lf 17249067261) (lf 119307817394327)) (node (lf 1368227) (lf 188022797295638) (lf 3506497) (lf 1368227)) (node (lf 16040452239) (lf 141302345490649) (lf 10201096216) (lf 16040452239)))) (node (node (node (lf 2483200005) (lf 12148170899) (lf 131407143297191) (lf 139648446742556)) (node (lf 46731190542357) (lf 140200686117047) (lf 1859795) (lf 16643981396)) (node (lf 8117288054694580748428) (lf 1679437) (lf 3195139) (lf 8117288054694580748428)) (node (lf 127005338443943) (lf 53332555817045) (lf 3318163) (lf 127005338443943))) (node (node (lf 13355835527) (lf 104465887019174) (lf 136904835915945) (lf 11274838056)) (node (lf 47832447000599) (lf 1441187618913386528) (lf 140754200363224) (lf 136354877866086)) (node (lf 999903581216882830) (lf 14027448519) (lf 3408153) (lf 999903581216882830)) (node (lf 10920940892388331913224) (lf 1826911) (lf 3309935) (lf 10920940892388331913224))) (node (node (lf 84122371432581) (lf 68723839311931) (lf 16980484269) (lf 123157516910646)) (node (lf 12282159239) (lf 1859779) (lf 2089087) (lf 12282159239)) (node (lf 12953329817) (lf 123709085556881) (lf 3244331) (lf 12953329817)) (node (lf 15906349229) (lf 17114587355) (lf 83572547584016) (lf 15906349229))) (node (node (lf 7674566190327676371080) (lf 139100905971885) (lf 9372022478413690945710) (lf 1597524)) (node (lf 720660063086346376) (lf 963883583311200390) (lf 141304358969569) (lf 720660063086346376)) (node (lf 10773132750418740527108) (lf 999917878962176198) (lf 3342661) (lf 10773132750418740527108)) (node (lf 35737416605737) (lf 9445746396616225063072) (lf 123155503644696) (lf 35737416605737))))) (node (node (node (node (lf 1335429) (lf 12953460911) (lf 129757540286628) (lf 10940022812)) (node (lf 10134659219) (lf 35738356244535) (lf 17248886993) (lf 15435874371)) (node (lf 10537361555) (lf 1477237857751433224) (lf 141304224751841) (lf 10537361555)) (node (lf 99517413499013) (lf 136904298930391) (lf 3244363) (lf 99517413499013))) (node (node (lf 13221568645) (lf 103366241173668) (lf 1071983720075411622) (lf 1335380)) (node (lf 99516071190675) (lf 17114325179) (lf 991317) (lf 14362173526)) (node (lf 12819112087) (lf 14027432133) (lf 3326211) (lf 12819112087)) (node (lf 127005875364007) (lf 68725987057741) (lf 3514795) (lf 127005875364007))) (node (node (lf 1122313) (lf 4228358203) (lf 893035) (lf 139649252048936)) (node (lf 100615582834835) (lf 869299194305052832) (lf 16846119099) (lf 16913358972)) (node (lf 53328528777233) (lf 13893165199) (lf 3244321) (lf 53328528777233)) (node (lf 10994736881380318609442) (lf 69825498701903) (lf 3449251) (lf 10994736881380318609442))) (node (node (lf 95117487743109) (lf 106115557187765) (lf 69826438291503) (lf 13087801408)) (node (lf 18143619768341) (lf 13758931077) (lf 141304358985967) (lf 18143619768341)) (node (lf 88521223381137) (lf 14430134419) (lf 3473719) (lf 88521223381137)) (node (lf 11879702695) (lf 9371954918371161194702) (lf 9664364560) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 106114751766673) (lf 61029808136231) (lf 13087506460)) (node (lf 14161240211) (lf 69823350956079) (lf 1071986469257216176) (lf 16913031292)) (node (lf 981886983818403986) (lf 1794253) (lf 141304224555201) (lf 981886983818403986)) (node (lf 1368103) (lf 136354476007638) (lf 3375445) (lf 1368103))) (node (node (lf 13221798021) (lf 103366241058964) (lf 7047274537) (lf 1925283)) (node (lf 99516339626117) (lf 17114325167) (lf 696373) (lf 139652339056726)) (node (lf 14966546575) (lf 15906480325) (lf 3482023) (lf 14966546575)) (node (lf 8486285992611741450374) (lf 123709890977949) (lf 3424615) (lf 8486285992611741450374))) (node (node (lf 1677795333) (lf 12819325083) (lf 1925347) (lf 117659824472116)) (node (lf 14429659287) (lf 1153027620231053472) (lf 141304224522429) (lf 139654889193596)) (node (lf 53330676293649) (lf 6510223439) (lf 3375401) (lf 53330676293649)) (node (lf 1532067) (lf 123710025162959) (lf 3219847) (lf 1532067))) (node (node (lf 11745239183) (lf 139100906021021) (lf 16040911023) (lf 126456722931776)) (node (lf 1261025489527685128) (lf 6912925767) (lf 1153061708313116862) (lf 1261025489527685128)) (node (lf 123708011454617) (lf 1531274456545656852) (lf 3350935) (lf 123708011454617)) (node (lf 11745419407) (lf 1585320401457250336) (lf 85772107743256) (lf 11745419407)))) (node (node (node (lf 1089541) (lf 11879653521) (lf 13208364209916567142438) (lf 10469859356)) (node (lf 46730922074131) (lf 140200686117051) (lf 2056419) (lf 15435874388)) (node (lf 121506840682645) (lf 1925327) (lf 17248821441) (lf 121506840682645)) (node (lf 56627600613383) (lf 14967087323) (lf 3473751) (lf 56627600613383))) (node (node (lf 11208302727) (lf 170428463505430) (lf 15638257833) (lf 16912769148)) (node (lf 47830433718291) (lf 1441187619047702576) (lf 17181909224) (lf 138553498501216)) (node (lf 999903581619568790) (lf 7449747535) (lf 3178773) (lf 999903581619568790)) (node (lf 10920940892388331929636) (lf 139103322218653) (lf 3178861) (lf 10920940892388331929636))) (node (node (lf 2751668233) (lf 9224227824150620029082) (lf 1941709) (lf 12214362166)) (node (lf 12282159251) (lf 1614019) (lf 1153060609606779068) (lf 12282159251)) (node (lf 12953329821) (lf 123709085573265) (lf 3522857) (lf 12953329821)) (node (lf 12685025453) (lf 17114603743) (lf 3441023) (lf 12685025453))) (node (node (lf 13892968591) (lf 139101174472877) (lf 140203773452495) (lf 138551351017536)) (node (lf 119307280507017) (lf 127007486173319) (lf 141304359002337) (lf 119307280507017)) (node (lf 1466531) (lf 188022327394326) (lf 3522881) (lf 1466531)) (node (lf 8781505959783715618958) (lf 9445746397716005191840) (lf 13087473688) (lf 8781505959783715618958)))) (node (node (node (lf 4630683653) (lf 12550856883) (lf 1071984270166999238) (lf 12080930868)) (node (lf 46730922074117) (lf 12953575599) (lf 1859763) (lf 16912449620)) (node (lf 8117414157133615939724) (lf 5436448837) (lf 3219847) (lf 8117414157133615939724)) (node (lf 100616656707719) (lf 53332555816989) (lf 3375457) (lf 100616656707719))) (node (node (lf 11208417415) (lf 104465887019158) (lf 2040041) (lf 11274977320)) (node (lf 47832446984211) (lf 106115691421873) (lf 17114833147) (lf 138553901154406)) (node (lf 1318945) (lf 14966989007) (lf 3424537) (lf 1318945)) (node (lf 792726454291169416) (lf 53332690034775) (lf 3482023) (lf 792726454291169416))) (node (node (lf 92919001325701) (lf 35738221912093) (lf 16980484301) (lf 12214689846)) (node (lf 14429905047) (lf 1613893) (lf 210015244632158) (lf 14429905047)) (node (lf 15100813465) (lf 14027432081) (lf 3260715) (lf 15100813465)) (node (lf 8707709976289488437388) (lf 140202699579599) (lf 85771570872336) (lf 8707709976289488437388))) (node (node (lf 7674638256168252850316) (lf 139100905971869) (lf 17248936173) (lf 14362001475)) (node (lf 972865490711134356) (lf 1035941177349128326) (lf 141304358969537) (lf 972865490711134356)) (node (lf 99517413531813) (lf 999917878962176150) (lf 3375433) (lf 99517413531813)) (node (lf 35737416572945) (lf 1892579) (lf 10201423896) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x168a368c2ef06e5 0x9ec11746d38b8e 0x8fa0c3c0af030e 0x60c11746d58432) (w 0xa840e846d7815e 0x17542c94297852e 0x14bc2d884148db3 0x17542b1452f8b2e)) (q (w 0x8dc36dc53b0b63 0xcc419681208dbb 0x1b8605e80ea8dbf 0x14ea371c45509a5) (w 0x1b9e1ba86e58db2 0x165429685d709c5 0x29c05680148dd3 0x1bb62ea85d28dd7))) (q (q (w 0x1bbe08380a90235 0x1bc606280cb0029 0x1a7a379c6e906e9 0x141c33646f588aa) (w 0x145433b466d8a12 0x40a336c66d0d6e 0xa7c0e846f782be 0x5740814295852a)) (q (w 0x12fc27c84d68df3 0x1ad40b286748df7 0x13fc27986768dfb 0x1b3c284867889e7) (w 0x9d437d44f389e6 0x1bfe2ea859e8cf3 0x1c061f785d38ba6 0x1b2c36684f90ce9)))) (q (q (q (w 0xab411f44f389e6 0x1c162e885908e07 0xdcc37fc6ff0b25 0x16962d385a48e0f) (w 0xf441bf47098aea 0x1c3625f84d48e17 0x30a387c28d09c5 0x16c42b840c38a72)) (q (w 0x1c4610581d08a73 0x1352389c45509b5 0x16742c447158936 0x1c5e0e383090ac2) (w 0xb2238cc21d0451 0x67c022471b842a 0x1c7e13f84d68e3b 0x1c8630880ab0c99))) (q (q (w 0x742391c2190451 0x1a2c00a472583aa 0x116c26d468b8c66 0x8a2394c3b90e4f) (w 0x664121472b84fe 0xa9615281d08e5b 0x1cbe0b981750385 0x15cc2e2c5c70b89)) (q (w 0x1cce1e883828e63 0x9022d5c5d50b55 0x15840e347358942 0x1cde1db871e8ac3) (w 0x167c29a859306e9 0x18a434086f08b27 0x189c3784739819e 0x86439546f18cfa))))) (q (q (q (q (w 0x14e629c82b88e57 0xb1a39dc28d0469 0x8d239ec1ed03ce 0x15ca29cc28d0a72) (w 0x128a39fc5510b8e 0x16641b944c7898e 0xf1411a85690a62 0x171c2ca4531851a)) (q (w 0x16062e385808b2b 0x1592274c4bf09d1 0x8d42eb87418b8e 0x1704290474389c6) (w 0x1d1613e81d08b83 0x1d123a3c5c70aa1 0x17042c3474584da 0x13222e0c3090002))) (q (q (w 0x884251823f04a2 0x1d2e10c822a8e93 0x180a3a6c3c506e5 0x12ea3a7c5f90956) (w 0x117c20147518722 0x1d560c482268ea7 0x9be137828103a1 0xac2140c5d309c5)) (q (w 0x1d5e09d8135049e 0x712293c5290a4d 0x12160c28403090a 0x8a415181db03a1) (w 0x14a610c86d50456 0x128a3acc0a90029 0x11a4270475b843e 0xf1c2b2852d0bae)))) (q (q (q (w 0x1d3a296c743046a 0x169c2cc45658a0a 0x1c6605487188b33 0x74236bc6d7002a) (w 0x12ac2fc475d843e 0x1d8620c84b68ebf 0x1c2415c45658aca 0x1c1c1f6470987da)) (q (w 0x1bfe37f83ec8e0f 0x7423b1c4ad0c99 0x169c2c244c5898a 0x151629985448b0b) (w 0x148629185210001 0x123c017832705d1 0xd9426345238806 0x115c0e8831b0ecb))) (q (q (w 0x8fa3b3c44b08b2 0x1d760ba81a70eba 0x69c3ae823b0ecd 0x8ee225845902ea) (w 0x1d22291c5230801 0x54174830f0622 0x8ec2008403005e 0x1d2610c82268477)) (q (w 0x155a2a8c6d30aa1 0x14cc2b545578a66 0x522b5c2350a67 0x6740e846d3843a) (w 0x8a40c586d28ebb 0x6243a44767845e 0x9c19782e88ed3 0x6142428403080a)))))) (q (q (q (q (q (w 0x15762ae81c68ed7 0xc223b6c0570605 0x99c0e845878b0e 0x9ec13581d08edf) (w 0x8a40c186d28ee3 0x141436746d3845e 0x106425b877389f6 0x15cc3a0873a8eeb)) (q (w 0x1dde0ed82288e83 0x12da3bcc5050ec1 0x158c39d477b8a0a 0x160a3bfc5350efb) (w 0x1a40ef45838b7e 0xfbc3bf859e8f03 0x96429c4783829a 0x14ac2c8836e8f0b))) (q (q (w 0x15c02985e28a57 0x178e23084028b23 0x1e1e0a681430c15 0x27c05c839d0b81) (w 0x3c407783ed012e 0x1df429a853b0b3e 0x5343c18351069e 0x8e436d80ee8b83)) (q (w 0x14f6382853c8473 0x1df6331818f0ef9 0x146628d85190001 0x3c4180836d07e1) (w 0x1dac32280570372 0x10140bd84af0caa 0x42c09e430185be 0x170407783bd0166)))) (q (q (q (w 0xc6c02b81ef03da 0x1dac22b8645035a 0x1b140c781750a46 0x53434686350d8e) (w 0xb6404e861b0cc6 0x1b5c30d436d8086 0xdbc02b83a50c8a 0x5d416c836d01e2)) (q (w 0x19521b6c14d0086 0xc041b6851b895e 0x9640a6818f05b2 0x167c15d82b903f2) (w 0x14ec2a785710b1e 0x107420c877d0a6a 0xa340a682f50836 0x4d2180c7750cc6))) (q (q (w 0x47c03c84b506f6 0xe9430d81550216 0xd8c18d83bd0736 0xd34195878307e2) (w 0x7e412c848d0926 0x15c42cf82bb0572 0x53436383e905b2 0x198c180877f051a)) (q (w 0xbd420e8419031e 0x5d411d40798eea 0x8ee25d837b06f2 0x106402182d900f2) (w 0x1dd426e82f50836 0x19dc289876080f3 0x1594255877900f2 0x8a4015875880f3))))) (q (q (q (q (w 0xc0610c87710e92 0x1e420c83e90ea1 0xd8e2df855280f3 0x1b941bb436d8a82) (w 0xfb220ec0bd0dc2 0xa1436a4493874a 0x131622884c4896b 0xc060ba81a70601)) (q (w 0x14fa291c0b901dd 0x14fe2b985358b8e 0x154e1e286ff0e99 0x193a2c7c4bf09d5) (w 0xbac3a645bf895e 0x193e02b80ee8b83 0x1b1e27d85530d41 0x8ea372c3ab029a))) (q (q (w 0x106c20c804305b2 0x14e432c423b85ea 0x1a4c27d86a10476 0x1d840c782eb0dca) (w 0x1a7c1318565029a 0x1b5a11dc77900f2 0x1b5e0ba819d0ee2 0x156c28f85b90a59)) (q (w 0x14e4130825d038e 0x102c27d86a1051a 0x1d8434c8625031e 0x5343bc80790d3e) (w 0x5d40d681e10aca 0x184418086590dae 0xb64021869b0476 0x144c334423b80f2)))) (q (q (q (w 0x1d8c03c87610476 0x1e603c87790d3e 0x1fa11dc2d905f9 0x141432a43018426) (w 0x144c29886768817 0xbac0c786630ee6 0x128c063836a8a3f 0x744124824d0daa)) (q (w 0x69c3a5822903b6 0x1414356851f0432 0xc5c18a840b0dd6 0x5d425d838b05fa) (w 0x106c20c804305b2 0x102e20c84b700f2 0x186a20dc4af0d3d 0xe2c25d451f874a))) (q (q (w 0x106603c84190a5b 0x14e62b185d50a9d 0x102e3bc841b0815 0x94e12a82530945) (w 0x102a12ac4ad0815 0x12ac326455b8956 0x4e4062810e8ac7 0x158c20541398276)) (q (w 0x9c43b7425584aa 0x76e0ed82828acb 0x1cf22dcc18b0455 0x8a410c81ad02ba) (w 0x10c0ba86eb0da6 0xb0409c45d585b2 0x17541398267058a 0xd0c18a855b0cd2))))))) (q (q (q (q (q (q (w 0x1e412a82fd068e 0x4e6021841905b2 0x196429884fb0d41 0x1b1a160c18f034e) (w 0x1dc430883ab0292 0x102c17581750582 0x10c16c82fd062e 0x95420c86930272)) (q (w 0xb060ba87668273 0x1bac16084ab0271 0x10c12a807902ea 0x1e63b0840b05b2) (w 0x4e6202832f0805 0x1b3a12ac38d0975 0x144435c42c18956 0x1d8427d876100f2))) (q (q (w 0xc5e066823e85fb 0x6ea205c36d01e1 0x8142b2441980ae 0x12e22adc2cf0596) (w 0x75411345d5870e 0x7560ec84d50936 0x12da0ecc5c70bad 0x108a363c4390a22)) (q (w 0x742369c43507fe 0x14542ea46d788f2 0x1bae21a84b68dcb 0x90237fc3d709d9) (w 0x1a2a39ec0410086 0x8a43a480870056 0xffc21047598432 0x8fc0f681ae8ec3)))) (q (q (q (w 0x40a39ac4a10e6a 0x81c1674767806e 0x7660ec85ae8ed7 0xb2c16882110529) (w 0x1dd61aa83fa8edf 0xf3e1aa83cf07f5 0x1de6081802301fd 0x12f23bec4350975)) (q (w 0x1e0e288877f8872 0x8ac114824903b5 0x1e26055822e83b7 0xb3a3c5c38d0ef9) (w 0x9c42b2829503ce 0xb4410782948f1b 0x1bc0fb420f8596 0x1e3414a820503ef))) (q (q (w 0x81610782710aca 0x7423c6c49b0451 0xb4414982990422 0x1b642e1478f8596) (w 0x1e4e08482568f23 0x1e560118025045d 0x12943cbc4a70d3d 0x1e6e22a84d48f33)) (q (w 0x1c923cec50f0e6d 0x8bc10d872583d2 0x13aa3cfc2d10452 0x127c11347a1892e) (w 0x1e9624f822a8f47 0x2195c32b07f9 0x10cc21145278a4e 0x15418347a787fe))))) (q (q (q (q (w 0x1eae10385648f53 0x9023d6c0370481 0xa642b247af8356 0x12f23d8c2d1059e) (w 0xaac15244bd887e 0x7360e68282854b 0x902155c1f10479 0x1ece10c86d503da)) (q (w 0x8aa3dac4c303a2 0x93425147778eee 0x1ee605685b88f6f 0x4ea2bbc5790aed) (w 0x15e6154824303de 0x1b52294c7b30a51 0xec03d47bb853a 0xa5416747bd806e))) (q (q (w 0x10fc25b47bf82ca 0x2c00180b08f83 0x16be2e385ae8f87 0x171e13b826903a1) (w 0x1f162e381eb0b1d 0x13123e3c3ff083d 0x1f2627784ed08e6 0x8643e5c0cd0e05)) (q (w 0x1ec43d5878e8f9b 0x9c410882d08f57 0x1f3e24b84068f63 0x13140e882a709d9) (w 0x126c22584d48fa3 0x9d416582290f3e 0x114622884c88f3f 0xbea23ec44d08f9)))) (q (q (q (w 0xb6417f42fb85b2 0xdae16d836a85ff 0x6b2174c2d705d1 0x5d40d841ad82ea) (w 0x6be0ba81ae8363 0x1c920c6c1730319 0x111c22944c982e6 0xb9616982e488a7)) (q (w 0x5f2234c44908d1 0x9f40ea417182e2 0x7560b0820e82fb 0x812107c2c30f89) (w 0x1494000420582c2 0x628e80008587 0x71a28ec559038d 0x162418441c78abe))) (q (q (w 0xc262c583088a4b 0xc962e8858d0649 0x14722a1c5a70a85 0x173c000451d8b9a) (w 0x71e2dd81c68003 0xb0a2acc59d0af5 0x167429242c38b3a 0x15362b7854c8a4b)) (q (w 0x52189c3130029 0xb5c00a42db85b6 0xb6616c801485af 0x5216ec2dd0029) (w 0xc6400a430d861a 0x157e33e80148633 0x522b7c6670029 0x1a0400a457b8d1e)))))) (q (q (q (q (q (w 0x162e2fb80148b13 0x522c6c6850029 0x179400a459d8c96 0x5630780148b4f) (w 0xc6a009c0130635 0x2418d45bb8c46 0x3e007831a8013 0xb7218dc62f0b75)) (q (w 0x189c2af42dd82f2 0x15be310856e8abf 0x16222bdc6370af5 0x17c42c545898c52) (w 0x1636315858c8b17 0x169a2cec61f0b39 0x181c00a45a78bc2 0x83e15f820e802b))) (q (q (w 0x1a2a15fc4430909 0x1b0c004800f0026 0x344063868a890b 0x176c29982368b77) (w 0x86c22c82828b9b 0x1e94117822b0806 0xae22e7c441030a 0x60c11545d18e62)) (q (w 0xa8416745e18432 0xb3a107c5c7041e 0x83c16542a18532 0xae0158226841f) (w 0x14f6078853d06dd 0x13b22f2c3a5013a 0x2d429045f7897e 0x188e1e084e28c1f)))) (q (q (q (w 0x1362317c0a90abd 0x12641c0464b8936 0x19f610d87928ccf 0x8741b380d90121) (w 0xfb206cc0a9020e 0xf0431181078ba6 0x2d411b4681873a 0x37c14d823e8d0b)) (q (w 0xf041f6429b8432 0x135a392c39d0d1f 0x71c2b647c58986 0xe7c34741c784ca) (w 0x15b60ca841484cb 0x2400780130add 0x183e05c860e8adf 0x1382347c6ed0a75))) (q (q (w 0x1c320f1c1e303ca 0xaa40fb47d389f2 0x1f5627a84e883ef 0x1d123ebc2ad0bed) (w 0x1f660ba844d03e2 0xce619c833b0821 0x9ce13a82730c35 0x172a19dc2750e45)) (q (w 0xf8c36747db8a8a 0x1f7e02b81b88fbb 0x1d223f0c34f0b0d 0xa2427147e384ea) (w 0x1f6e3ed84b28fcb 0xf1c1f7833709bd 0x1fa602b80f08fcf 0x6e2024c0490a45))))) (q (q (q (q (w 0xdb40de401d803a 0x16142e4436d81e2 0xaf439884b28a47 0x1fae06f82448e63) (w 0x13a22b7c6730add 0x1174386467388e2 0x130c3c947ed84fa 0x7ec0fe85608fdf)) (q (w 0x11bc0d384208fe3 0x1fd627a87ec8fe7 0x4c004800f0b11 0x1cfc0dd46a98d52) (w 0x15dc15c473f8576 0x1f963f287168fef 0x14d629a85730571 0x12123fcc53f01e1))) (q (q (w 0x13623fdc3b90762 0x16c411b47fd8986 0x20060ca81b88fff 0x1352401c7290909) (w 0x41c27148058986 0x13a40f987d0820f 0x1352274c7ed0bee 0x201e0e8874508ba)) (q (w 0x1f22404c5330b69 0x9ec3b887c9855e 0xf1c1e085249017 0xf1c1e08586901b) (w 0x203e1f186a08783 0x2046282827f0e51 0x1f2409c0df0e05 0x1592098c131024e)))) (q (q (q (w 0x754102855b03e6 0xeac1f6416182c2 0x84410381d083ab 0x5dc0b98226840b) (w 0x156e3f682968423 0x179a08bc1170161 0x586313869b02c2 0x6b23f6c7ff0ae1)) (q (w 0x7c6211841f03e2 0x8a22a8c5510375 0xd9c16d402b8056 0xfb42e984de86cf) (w 0x1ffe10c88128ba7 0x204e104806f00fd 0x205623982af09d5 0x104219cc33907dd))) (q (q (w 0xcde19c8337066a 0x86040802100fd 0xdf219cc1990479 0xbf4210441187b2) (w 0x205e26e82fd883e 0x12e2228c25108a1 0x16942e448198716 0x124e0a484929037)) (q (w 0x1e7a40ec5070971 0x142c269481f8a1e 0xe3440e482188aa 0x83e14e820e9047) (w 0x9a42e382050541 0x13fc25c429d8f1e 0x90401b81008543 0x164e2c983ec89ff)))))))) (q (q (q (q (q (q (q (w 0x83a3c7c2ef0e0d 0x13e42c7420f89f2 0xa76286829c904b 0x1b42413c43f0975) (w 0x32c08148298db2 0xb2a415c05902b6 0x100a416c7b1052e 0x1082417c4590312)) (q (w 0xc5a03cc41f00f2 0xbbc2a948318552 0x20d61ff84029067 0x100241bc4fb0f81) (w 0x1ea41cc43507fe 0xaaa41dc06f03ce 0x76420942ab83e6 0x20f628287c083b3))) (q (q (w 0x1e241fc03f035d 0x16e2420c43507fe 0x9c43aa4843815e 0x211636c83768eab) (w 0xdda423c27b0ed1 0xffc2514849817a 0x2136255867a9097 0x12ac346484f8d1a)) (q (w 0x17960a185e490a3 0x214e33d881d10a1 0x107242ac14d01d5 0xa343744857813a) (w 0x118c42046e9878a 0xf14249485989ca 0x216e23984ee8927 0x217627781f50275)))) (q (q (q (w 0x12ca42fc4a70cf5 0x8b23c8c8490f22 0x1dc09d48618316 0x218e0c2822e80ef) (w 0x15b2291c5230605 0xf5403b456d85aa 0x21961eb84ee80ef 0x219e23883e509dd)) (q (w 0x21a62e186d91091 0x118425f827709a9 0x9fc057886090d7 0x21b625f881490c3) (w 0x1c2a393c3b30e4d 0x1fb415c470b870e 0x21be0ff82ba8fdb 0x1444438c38d0971))) (q (q (w 0x145628a887090e7 0x1a1a43ac76d0c79 0x1041bf4687886a 0x15b4343487786fa) (w 0x15b6181857f0b56 0x21422bfc3871039 0x1dec34646878ef6 0x100a40ec43f109a)) (q (w 0xba4202484d88aa 0x10923a9c75310f3 0x1c3c332487b88c6 0x1d342cc85d90a26) (w 0x1a42332c2d5078a 0x12da332c66509f6 0x21f628886918886 0x14c2029c05301dd))))) (q (q (q (q (w 0xf143874531832a 0x2206253868890ff 0xb1a40ec67b103a 0x126443b4883852a) (w 0xcae19584da910b 0x1012402c4551009 0xa3411b488787fe 0x217c42986889113)) (q (w 0x21de1b2887690a7 0x12dc214844310e9 0x165c2c1884f0a0e 0xe3433f85f51092) (w 0x217c3448853070e 0x165e32b82d305aa 0x1382429c5ab0829 0x1c04272485f851a))) (q (q (w 0x19fc33284b68e03 0x209c2cb86830716 0x20a332c43f0cae 0x1c4a33fc35f00d6) (w 0x9fc428487584fe 0x100443082e890a3 0x20443cd84970936 0x2144255868d08aa)) (q (w 0x179430684af0c92 0x165c34182d30cf6 0x165e33285f500ae 0x183625f827f0f35) (w 0x165e2cb8505109d 0x15c2cb84290ad9 0x17d432b82d305aa 0x1114343456d8cca)))) (q (q (q (w 0x22042b6863d0cf6 0x13d4436456d8cf6 0x13a627a84e88b2f 0xdfa2fac1490571) (w 0x34427f463d86ca 0x1926285871289ff 0x12fc22a84f509a5 0x19960d082408caf)) (q (w 0x1dea341c1f9056d 0xe2c41346878872 0x204623f84028d1b 0x209e0c280a70455) (w 0x9021e9c3d30ce5 0x6143a546738432 0x24009855e909f 0x19f2428c69b001e))) (q (q (w 0x2b42af467d854e 0xbe41b34861814e 0x4721b3c38306fe 0x89a08ec3b500d6) (w 0x1c421bfc1850436 0xe8c2e942018402 0x74413787fc8ba7 0x43e127810e8e23)) (q (w 0x163a37fc4f70dfd 0x2f411b486d854a 0x9240e848818b62 0x222e26b84d303ba) (w 0x4d2208c3650821 0xf141ba410f821e 0x22362558624826b 0x3aa447c15f01fd)))))) (q (q (q (q (q (w 0x223431a45358a6a 0xa6419c4635907a 0xc5e14283168673 0x189431a84a70c61) (w 0x60c01181c28c4b 0x18c60d387608307 0x12d637684b509c5 0x178a31ac5390e75)) (q (w 0x11ac2c747618312 0x22461c5877c911b 0x12da449c4430975 0x225e222889589f6) (w 0x9c44cc32f05d1 0x227628885d49137 0x12da44fc4fd096d 0xd4c1f848a18a26))) (q (q (w 0x220e0ae88829147 0x1daa452c26706fd 0x20b43d88565052e 0x229e1a2823a905b) (w 0x1e6a40bc46b102d 0x1ba409a48a989ea 0x1baa455c0bd0dd3 0xb7c41c48ad89f6)) (q (w 0x205e21c8816915f 0xba2458c0470371 0xecc19548b3805e 0x21ae27c886a8657) (w 0x1832446c4f51119 0x5a408e460d89ea 0x5a6281882c823b 0x209a281c5030ab5)))) (q (q (q (w 0xcc408f455b843a 0x2c08b411f865a 0xe8418441178006 0xedc43a439d873a) (w 0x20b6222877a904f 0x11543cd84970805 0x22d619784da90eb 0xdda45bc32d1165)) (q (w 0xfda45cc2ef016e 0x1b9c07548bb8726 0x22f605e80ec8dcf 0x22fe22e827d09b5) (w 0x292460c2ef06ed 0x29631285190a6e 0x3fa0e9c1d302e1 0x128a07fc0c9014e))) (q (q (w 0x11e427844e789ce 0x109c22686d68a6f 0x11361db84d8884f 0x1b5e01f80430705) (w 0x230e01a80390705 0xd5e1ae83570011 0xfb2462c4f70fad 0x1462190c3ef0642)) (q (w 0x189400045198c4a 0x149e31285268003 0xb0a290c6250a41 0x18942b042c38c4a) (w 0x1576312855c8ac3 0x1f9228ec6250a39 0x189438b47e58c4a 0x1fc631287f08e2f))))) (q (q (q (q (w 0x183a0e3c625038d 0xd3424a460f8c4a 0xe2c2fc434d83f2 0x141434f46258d26) (w 0x11f623e848e918f 0x1b9a3fbc7f70bb5 0xc22464c09d017a 0xa1c3f848cb8a4e)) (q (w 0x752466c2b9057a 0x129c2fc41d58292 0x170c2d58412919f 0x49409148d1832a) (w 0xcb445a41218242 0x1d760ba875c824b 0xd9e1b382ff0705 0x292000c0010185))) (q (q (w 0xefc2c340a5810a 0x79423440c38786 0xe0e17088ca83cb 0xc4420088b30805) (w 0x1082188c44f0896 0x15ac2e5444b8866 0x1a6a234c4b3089f 0x14e40dd456b894e)) (q (w 0x65411a4539846a 0x1a6e17484088b0f 0x3b2188c43f0621 0x6540dd48b58a8a) (w 0x8f441f823e91a7 0x235601682e8907f 0x1b0a3b3c03f0ecd 0x2ac141456b8ad6)))) (q (q (q (w 0x1cfa361c2270456 0x1cea46bc14d00ae 0x23662e58533032a 0x97612e82610e2d) (w 0x15aa130c14d0575 0x65422743118622 0x236e02b81bc8ad7 0x170a46ec8d90965)) (q (w 0x1734387485390a6 0xbfa2e6c28d017a 0x2d4075403d807a 0xf1c23284de91bf) (w 0xc1c19183f091c3 0xa24270432386a2 0xc1e02b830691c7 0x2de05b80bb0a4d))) (q (q (w 0x1582472c3a107e1 0x12ca473c28f0512 0x9c17445d18ba2 0x21be0a7886e91d3) (w 0xada462c3d71189 0x142c39b41138226 0x246054809091d7 0x6ea413c50b104d)) (q (w 0x1caa0e9c1b903a6 0x5c40db472b8156 0xb8c17688ca82e3 0x9d428782d0836f) (w 0x1ed618887b485db 0x742465c1ab0845 0x904149829902ea 0x72476c311047e))))))) (q (q (q (q (q (q (w 0x5bc17640198032 0x23be14884e2803b 0x138a478c06d0089 0x11ac3e34247848e) (w 0xbc40db48f38866 0x5d411e41b785c2 0x11c0dd42f182ee 0xffc235844a808f)) (q (w 0x105e0ca84168897 0x100247ac0d10af5 0x2fc11b48f78866 0x23de1ff88f691f3) (w 0x74214bc311052d 0xc4414a41d18622 0x14a61888528852b 0x1dc2137c31104dd))) (q (q (w 0xc442b247718622 0x1dbe188876e8acb 0x13223d5c3110f55 0xc4415244c98622) (w 0x1efe18887be854b 0x1d122e3c3110b8d 0xc443e847458622 0x2618880088fa3)) (q (w 0x4a007c311001d 0xc4427440138622 0x201e188880689d3 0x812405c3111015) (w 0xc440b442058622 0x140e188850282d3 0x83a14ec3110539 0xc44445420f8622)))) (q (q (q (w 0x21b6188886c9117 0x1c42100c3110401 0xc441ab47118622 0x220e188888286af) (w 0x1582188c3110eb9 0x4c2bd475d8516 0x5dc0b9822a91f7 0x13e4281871a91fb)) (q (w 0x1f42281c2750422 0xabc42d471b902a 0x1c6a42dc745102b 0x240625f88ff8fea) (w 0x7ae0f587d9037d 0x4ea3ecc2af03a1 0x1d60658075021e 0x23ea087c437110d))) (q (q (w 0x182247dc009001e 0x11cc3a2490384c6 0x241e0a585de920b 0x2172484c27f10c5) (w 0xabc29b485d855e 0x242e23184ee8a6f 0x24360a9815b0bbd 0x43a487c1850e91)) (q (w 0x8340e8410f830a 0x13d43eb49118406 0xaa415181d08faf 0x244423984909227) (w 0x1354194826d0e8a 0xca625f845b09a6 0x112239c17f0e91 0x2402022c19b00e6))))) (q (q (q (q (w 0x2bc2c544d387ae 0x198a26ac5ef0152 0x13dc26948f591ea 0x125c21344d391fa) (w 0x109e0e883110a6e 0x1992149c29303a1 0xcd418446658432 0xfbc3928321016e)) (q (w 0xb541e280e7013e 0x5cc3f1863681cf 0x1d14489872c85ab 0x32c07e433584fa) (w 0x82c14a490180b6 0x9a410087be8417 0xa64149426984ee 0x17c2ad857a84ef))) (q (q (w 0xb8c1c1429380b6 0x35c06e858c8707 0x25c04f85269223 0x1afc3a2890e922b) (w 0x7a40df462d8c5a 0x10dc0e149178e8a 0x61444341a38346 0x24660a680f0910f)) (q (w 0x246e285835507f1 0x187a447c0cd111d 0x1a2a48ec1730e96 0x180248fc0dd01ae) (w 0x227a490c619013a 0x27430249238886 0x35c00a49258c3a 0x186c24986b6924f)))) (q (q (q (w 0xdd407383729253 0x1592073c5990b4a 0x1dc423943398672 0x245a239c2a91226) (w 0x11cc11e4225844a 0x11ce10c87710332 0x21c00180d10161 0x8a43a281da922f)) (q (w 0x110c491875083b7 0x159413b872c8ea3 0x86419c472d84e2 0x2c422081828673) (w 0x66442780cd010e 0x243c3a2827f066a 0x18da19ac6cb0c66 0x11ce487847304fe))) (q (q (w 0xe42495c43d096d 0x110c42784bb01e6 0xcd41b8887d125b 0x24a2497c4a70956) (w 0x1694222877b10fa 0x63c17784150b66 0x19943d982410c5a 0xcd410c8473125e)) (q (w 0x19da316c4a70956 0xce40cc86658e8a 0x11cc05880070306 0x243c25d808701e6) (w 0x1992079c443109e 0x9040ba890f0e5a 0x86431680f30f66 0x3ce25384ab066a)))))) (q (q (q (q (q (w 0x248c25b85070d9d 0x1d420c1c92d0886 0x1b3c0eb81c501f6 0x9243a287710506) (w 0x213c0c2890f0976 0x1ecc12081750886 0x60e10c81830daa 0x60c16a8339121d)) (q (w 0x129c1b8833501e6 0x6042f140f38956 0x194c41686548307 0x3ce25384ab01e6) (w 0x31606280cb0d15 0x19f2065c46f0841 0x228a19ac1d1098a 0x80c0e24339829e))) (q (q (w 0x1316297884888e7 0x130626083d51005 0x22ea316c3d50909 0x9fc475850b0982) (w 0x246a260c1590d96 0x11d4248466587aa 0x19f63a284d10406 0x29c05680750d15)) (q (w 0xf761ee84848e5b 0x240407e805f0d15 0x115422084028ea3 0x200e46086bc8ef7) (w 0x4ea3c4c27f0f11 0x11411282fb0686 0x1163a2819b00e6 0x1cc0df81e90275)))) (q (q (q (w 0x11841fa81d10336 0x1212039c4d909ae 0xeb41d983f30e5a 0xdfc113849b00e6) (w 0x16c0d186f7008a 0x57c3a880ad0d16 0x6143c4855b0c66 0x1ce2f181d0808b)) (q (w 0x1dea0dfc32d05d1 0x11406280ad0f4a 0x1ca022c18506e2 0x79c3a2837f0f46) (w 0x20ca039c1c3038a 0x68c08186bd027e 0x89634580c500b6 0x414059813f0b25))) (q (q (w 0x894056805f0202 0x8962ad8185078a 0xdbc1bb80bf0705 0x16842cf87050db2) (w 0x1c1c1f883bf0786 0x24c09f82ef06a6 0x40408186bd0bd6 0xc402d81a31056)) (q (w 0x13c2062c68b018a 0x1d14093812903d6 0x17c1178101020a 0x1b3425f80c5015a) (w 0xe94319855b044a 0xe3c0c287890c32 0x19842b680450d6a 0xa3429a404586e2))))) (q (q (q (q (w 0x19d430c89210282 0x180412c827504fe 0x10dc2cc8802818b 0xba411b84050ad2) (w 0x113433a845f051a 0x126c10e80b10f3a 0x31411787a3044e 0x2f40c284ab0d96)) (q (w 0x216c11741018c02 0x13bc0fa813c824f 0x2241138745055e 0x49c058821d010e) (w 0x12fc27b83d70e6e 0x1b2c31981010d9a 0x1dea044c1850956 0x61406280b18f46))) (q (q (w 0x3162538601017a 0x1af409f82ef0839 0x18cc3a2853710ba 0x11843ec4101897e) (w 0x4041bf870d0bee 0x13dc1eb87371242 0x38c06286cd097e 0x198404480050006)) (q (w 0x12ac36583710c66 0x1af2044c4a70c02 0xef417582ef084e 0x1e1c30c88c910ae) (w 0x9d413f827d04da 0x31436680b10c66 0x1ad42538601030a 0x1b2c33080450112)))) (q (q (q (w 0x11607984a70956 0x15ea044c44508e5 0xa0a058c05f00b6 0x86c0ee84b70a26) (w 0x218c3d2822b0806 0x100a062c1850886 0x40620280e39132 0x49e0558771045d)) (q (w 0x30a094c44304a9 0xb8417180bf0a42 0x16641b788c106e6 0x10542d685b30e0a) (w 0xc40d186bf05de 0xe9404980ad0af6 0x1adc093861b018a 0x70c094818f03ce))) (q (q (w 0x6142ad80b1038a 0x12ac33186370886 0xc602280f30ada 0x1ce0c2872f00e5) (w 0x17c02d82dd0ea5 0x6142ad807380e6 0xc601880450886 0x100a058c8b50b35)) (q (w 0x221c49582bf1136 0x2fe0c2844307fe 0x1014201802d1131 0x31625586628187) (w 0x110c25d887d0721 0xc6018804506e2 0x8bc10d817f03a1 0x1ada022c7710452))))))))) (q (q (q (q (q (q (q (q (w 0x12ac32a40f38956 0x20f432941298062 0xc60188129094e 0x1bfa094c3b70981) (w 0x1f243e8413d897e 0x7ae3d987448347 0x1ca0fac3550cf9 0x1ce0c2855b0882)) (q (w 0x1af41ff84370185 0xffc3bd422585de 0xa0e10d81d084ab 0xeea15fc3e507b9) (w 0x1e8c0614343872e 0xc44065437f90c6 0xeee24b84c303a2 0xc21e1c3cb0705))) (q (q (w 0x1cf416c43cb895e 0x6c60f381b087bb 0x9121fac3550909 0x1fe415c441d8552) (w 0x1116175887a884f 0x11361d683b30909 0x163a143c2870eb9 0x1dea239c479055e)) (q (w 0xb2a260c821092e 0x59413482d10416 0xd241a587568417 0xd4c3d4426988f6) (w 0x13be43582968697 0x12fc27583490bed 0x5f60be829489d7 0x7c2176c2ed0596)))) (q (q (q (w 0x2c41ba44f1914e 0x2c605888c08a6b 0x1212169c2d30705 0x1bec1998383872e) (w 0x13ac23c85c70e1a 0x21ac14b85f7104a 0x12bc32942978c66 0x14de1d28618872f)) (q (w 0x18cc165817d05a1 0x194c0bec15d04ea 0x20f42538601095e 0x6c1b7455b8a1a) (w 0xfe01f84228037 0x10040c5812505d1 0x10a41ff84550806 0x194c286817c86df))) (q (q (w 0x163e402820482fb 0x70212ac18504a9 0x6140c182010622 0xe5a100c3ff114a) (w 0xf1437945ad907a 0x24840ab879e8b67 0x8f22f1c6330126 0x2f42d9467d84ee)) (q (w 0x1bde22f870c8b67 0x171a306c60d1241 0x16b2246c48d08de 0x3942f146fb894e) (w 0x14d605e80570a6a 0xfdc1fd83ad07e9 0xf1435a86fd0656 0xdc41c98535077a))))) (q (q (q (q (w 0x20f437d827501ca 0xdbc35e432b8ab6 0x4fc1b6436f885e 0x9dc16482cb03f2) (w 0x15c31982750312 0x19842f187e302f6 0x156c072836f0656 0xcae41e86fb04ea)) (q (w 0x10a41b6c18506fd 0x9d419586430796 0x143441e86c10df6 0x1834058432b894e) (w 0x39405e82970d7a 0x1d62058c39700ae 0xcec3dd820f022e 0x45e33c82750c66))) (q (q (w 0x198405885030c85 0x13cc3668397022e 0x156c072883d0996 0x19d2058c4a70656) (w 0x20f40588117894e 0x130c1d884d68163 0x11bc23681d1090a 0x742107c7290c66)) (q (w 0x11bc3884297854e 0x11d4245432b88fe 0xdfe45880fc8677 0xa94238838309d9) (w 0x135c22e845b10da 0x13d425f86330e1a 0xe0e0a08614854b 0x1f621c9c18f0889)))) (q (q (q (w 0xbbc29843f5854e 0x11163f981d087f7 0xf0a22dc4970986 0x6dc1bb83730176) (w 0x100c09288b28177 0x14143cd84970802 0x4ea0dbc43f08aa 0x10cc41a43779226)) (q (w 0x117606681028787 0xdaa23ac1a70839 0x95c047c08f0732 0x1a2a1ccc21f0eb6) (w 0x8643dc44c380b2 0xf4e27b83d289e7 0x234a274c3e309d1 0x20740004503885a))) (q (q (w 0x29640e80a48003 0xca219ac7710669 0x23f4022432989ea 0x14c647e8528808b) (w 0x9a203ac00b00e9 0x10dc100426988ee 0x76e47e81da8403 0x1c620fac50b03e9)) (q (w 0xc5403a447784fe 0x82e287820a80eb 0x22f229ac4730e89 0xa9c403455b80ae) (w 0x178e36e86e0854f 0x18b2306c4290795 0xe640e8462d879a 0x1d843a2845b1226)))))) (q (q (q (q (q (w 0xe6610c83ff08ea 0x1b4423ac6bd0866 0x15c078853b0db2 0x19842d6863306e2) (w 0x20f4058814d078a 0x18040a686e70166 0x20f436686b5078a 0x2cc25a46dd8162)) (q (w 0x52424985930b3e 0x16b43958619074a 0x2c441e86cd078a 0x9fc29b8552896b) (w 0x614427890f044a 0x12d4300814d0d9a 0x190c2d680b1107a 0x198435a84b50dba))) (q (q (w 0x132c0944225907a 0x4a630081410c32 0x180409487e90c85 0x1b440598474896b) (w 0xdd6319837106ea 0x10bc45c80bb0605 0xe6205dc05705de 0xf0c0c58433123e)) (q (w 0xdd41e480bb0d7a 0x14ec2a086d90b06 0x1b041b88643096a 0x16b405886330d12) (w 0x115411286610d9a 0x113205dc83d0c02 0x61448784c103ea 0x6243da41f58c66)))) (q (q (q (w 0x7ac10c879b044e 0x7d405d84f30b76 0x19842d686330a16 0x1b3205dc225107a) (w 0x2ec05886010b9a 0x4a42f141eb907a 0x1ad414685ad06e2 0x180436680bd0dd2)) (q (w 0x4a641e80bb0162 0x9a410787fb0655 0xffc13f84250ec2 0xbac35e86190866) (w 0xdcc3688493121a 0x16542d2864310de 0x17640c780730aee 0x1c3c3a185db0bae))) (q (q (w 0xacc31986e90166 0x2ec14682310b5a 0x1ad41e281eb0162 0x1d120f5c83d0d9a) (w 0xd6c092848b08de 0xf0c200818b05d2 0x1154285843307fe 0x7d64048414824b)) (q (w 0xbbc2178195046a 0x1cc09286430d7a 0xa342d686330252 0x20f436680b10176) (w 0x241443640bb83d6 0x1fd427a8633054a 0x7ae15f871a8253 0x10bc1b785350d79))))) (q (q (q (q (w 0xa9c446420f8c66 0x89627a84bf08e6 0x654134c52f0da1 0x83c11286bd05de) (w 0x4a433084f50c66 0x4a641e85ad0176 0x18cc09483bd11fd 0x16b405d84f5097e)) (q (w 0x12fc0f54129907a 0x18cc19487f509ea 0x16b441e81290c86 0x5342f740bb8176) (w 0x141425c41298292 0x83e066853083d7 0x71a089c1130575 0x7ec0fe81c7848e))) (q (q (w 0x91e0a682610572 0xfb405b834f0739 0x15142cf80ef07de 0x15c1ba859b0db2) (w 0x1764123828d0cc2 0x27407386530aea 0x180404f80a1029a 0x1a2436080bb0996)) (q (w 0x39e05883c50c86 0x154c2c980330001 0x28c04c8149074a 0x2ec118872b0c32) (w 0x607280b1078a 0x15dc12d87f10225 0xe9416185a90e12 0xf1405184930292)))) (q (q (q (w 0xee419881228067 0x10cc1ff840105d2 0x24c22a83fb0d7a 0x5c30c815304fe) (w 0x1a240428033014a 0x30411180e50d82 0x198414686f30176 0x16b40588001078a)) (q (w 0x190c35a86cd01ce 0x5e41b8001907a 0x13d43cd85970e89 0x16b400b8633097e) (w 0x5641fc40018002 0x65417784c4802f 0x113431687748067 0xd6c31640858766))) (q (q (w 0x57c04283fd07ee 0x9fc3c6871e810b 0x248405083b70ca6 0x405d80930c02) (w 0xfcc2bc4099907a 0x8a43da87451042 0x86427985bb0eee 0x1cea050c15f0c66)) (q (w 0x284330819503ea 0x10bc17784d30d9a 0x16b409280850d7a 0x190c31980bb0126) (w 0x26441e80010162 0x1a44000c0010a16 0x2661cb80858a0a 0x2422050c47b0475))))))) (q (q (q (q (q (q (w 0x26400080bb0126 0x248403980008147 0x21404c80bb0146 0x113c1c984e48003) (w 0x1bb436c83c50e9a 0xc9c17440858b86 0x625380008133 0x28e3a287c503a1)) (q (w 0x3c2052c0010d39 0x2c602b84310fb6 0x44003800d0abd 0x306254864c8177) (w 0x5d412040e78002 0x10c4259411382ee 0x4b41ab807c8247 0xecc428410b8216))) (q (q (w 0x7a40e8412d875a 0x7a61db861082a7 0x42e03281590215 0x56612d825f0ac1) (w 0x29607386870149 0x39e14683c510b1 0x175c2ca85c10da5 0x176c299873b031e)) (q (w 0x12a434e40e781ce 0x91e0a685d083eb 0x108a152c00103e9 0x52c02940a18142) (w 0xa9634382a480a7 0xc841f782650fc1 0x1f6036807c854f 0x124215fc4ef09d5)))) (q (q (q (w 0xabc4454329867e 0xd2424842af897e 0xcfe1f288148657 0x5cc0bb8275044d) (w 0x11e0fc804686af 0x28a18dc31b05b5 0x10bc01940a3917e 0x219c19f82968067)) (q (w 0xcfe0ac88cc852f 0xd6e1a883a907e1 0xa2c0fdc1fb0575 0xa3c0fd428b867e) (w 0xfb4142828083f7 0x82610481d08503 0x13b2108c2110c3d 0x1bb43f342af855e))) (q (q (w 0x97c0fe82bc867f 0xdbe1e28828857b 0xdce1df839f07d9 0x12ca1a6c34d0e61) (w 0xbbc3b643759036 0x2de05b857c8727 0x1e421abc3570c3d 0x504058439985de)) (q (w 0xea619784d8873f 0x177a144c2890e2d 0x1a621dbc149029e 0x1a621dfc6c50956) (w 0x12a432843c9894e 0xfce257869887cb 0xfcc32887ff0d4d 0xf921fbc6c90cbe))))) (q (q (q (q (w 0x104a1fcc0d50daa 0xf92209c4490856 0x63c1f2c2410432 0x1902209c0d50826) (w 0x1aec1f281a10246 0x175c2e285af0826 0x11241fc828509c2 0x1a34360865f01aa)) (q (w 0xf9623687c68343 0xefc1e4857f0d81 0x37c11f43c98d4e 0xefa1fcc4e1050a) (w 0x11241fc43bf905a 0x19c4049891887f3 0x151406f829b0a62 0x190402b83f90bb6))) (q (q (w 0xa6e10c86a7077e 0x10ac32082550d75 0x1bb41fc42558862 0x1b1412a84b30b86) (w 0x1a9c14d86c1094a 0x9562ff86b30432 0xf2412a83f30ca1 0x197c35383f70342)) (q (w 0x95628886b68343 0x108420f80430359 0x99e13382048537 0xefe3d8876f0f7e) (w 0xa72158c1f30561 0xa760b280010c4e 0x62413b858f0591 0xb543f182750a1e)))) (q (q (q (w 0x175434e42c98996 0xb2428786930182 0x129c345429d853a 0xd161a2849085ab) (w 0x1aaa1e4c4a70c01 0xb242df43f3894e 0xe5a1fbc29d0002 0xa7428785d50592)) (q (w 0xa7614e84a707ee 0xb2631480010c4d 0xe5e354800110a1 0xfce411800107e5) (w 0x194a1fbc4a70cc1 0x15429c43f9894e 0x193440c81f48827 0xfe425781f58a1e))) (q (q (w 0x7d6287881903ea 0x7413a82110b1d 0x7628781f50446 0x7d632984a70c99) (w 0x3c2060c4a70181 0x16a42a2809f0036 0x112a00dc5a10e0a 0xeea108c8f30086)) (q (w 0x432c43bb8876 0x1d9c43043f98cb6 0x1bc40af888f0482 0x10561c6821909e6) (w 0x218436b812b0ecd 0x86406a82410daa 0x1a4c31280d50a52 0x157a095c0e50c4e)))))) (q (q (q (q (q (w 0x13fc29480c709e6 0x1e3a212c2190c4e 0x113e1e288c70756 0x4fc22787cb0d41) (w 0x9040d587670d2e 0x1c840558861122e 0x86411184b9084a 0x109609584150d2a)) (q (w 0x3d607a80f90a51 0x1a7a227c5130f55 0x231c0514473907a 0xfb40ea839b0d3e) (w 0x1c8441481490b3e 0x19a406688310a62 0x8641118697089e 0x105434a86a1078a))) (q (q (w 0x10943e680f50256 0x6ac43040f58c4e 0x86406682410a62 0x10d420240f581ea) (w 0x3d607a87628257 0x11ca0eac8370d41 0x24c29840f581ea 0x88e07780f10166)) (q (w 0x1056185832708f9 0x108a212c0010d29 0xb22227c17502f2 0x72c36142c98afe) (w 0x72e0e7817302ee 0x21820e7c4ad0c6d 0x5dc11581cb0002 0x1a343148173001a)))) (q (q (q (w 0x100c22a81ce82ef 0x16740bc8173087e 0x1c006863302ee 0xf0a0bbc5f10022) (w 0x12fc45441cb88aa 0x5cc22a8406839f 0x129c05d447582f2 0x12bc31340bb82ee)) (q (w 0x11ee19e82fe82ef 0x18da23ec5130f81 0x5dc31383570956 0x5cc09c41778176) (w 0x1294345413982f2 0xa4614884e082f3 0x122e1c480cf0e65 0x12d62bd84ab0abd))) (q (q (w 0xb0a260c0df0709 0x15ea04bc097013e 0x57c03a409f8956 0x12ac365407587aa) (w 0x1a74269c001098b 0x1416252860289ff 0xea624b832d0751 0x34606380d10b11)) (q (w 0x133624d84cd0451 0xe9e1a883a707e1 0x1ea294c2f507c9 0x100203dc0830682) (w 0x18f21a0c43f08ae 0x15c40043db87b6 0xfe01f81f08a5f 0x4aa172c31f05c9))))) (q (q (q (q (w 0x8540e0412b87fe 0xbf61ff82fc863f 0x9521b3c3d106cd 0x12e61c684b907d2) (w 0x14d60fd880d0ac1 0x195229bc0570bc9 0xe1c3bf4539907a 0x15e604980b08aa7)) (q (w 0x94a03cc7a100f1 0x158c29c408f811e 0x7660ec84e08ac7 0x163a2cac5130d21) (w 0x23da103c2070b8e 0x21dc17f458f88ae 0x12c29042ff8822 0xdd41f84411809e))) (q (q (w 0x136423f84d686eb 0x81e286820689af 0x1f5215fc4f9057d 0x14a21efc47107be) (w 0x16403e44718866 0xf1c1a783ea8a53 0xd4e1a9837487d7 0xa9a2cbc28d048d)) (q (w 0xb9418142a78782 0x12fc15742e5860a 0xc0e146886e855f 0x60a182c28d0575) (w 0xba20c1c3ff086e 0x54a014c0290662 0x114a0a9c24903ae 0x1b2a0ebc51d0b6e)))) (q (q (q (w 0xda42634331894e 0xffc0c4810086d3 0x18c40f982448203 0x92439141f3834e) (w 0x114c04686d488a7 0x21c36a408b8116 0x128c12682510e46 0x22e10c83ff0116)) (q (w 0x23633482630c21 0x140d3810103a1 0x902002c08b0022 0x21e0028219010e) (w 0x62420181dd0459 0x776255869c8203 0xaac0e84453894a 0x1421080870202))) (q (q (w 0x8641ff80110116 0x62c06185b8800b 0x7441b587b6810f 0x30c22c8315045a) (w 0xc0c584030476 0x135c0df84008117 0x7cc3a2845508b6 0x6ac21184210082)) (q (w 0x1061ff87610432 0x1042af80010b11 0x5cc0e54041800a 0x7ce25386cc837f) (w 0x6fc31b423b8d42 0x69c050863088b7 0x62c061822d0e8a 0x8641ff80410006)))))))) (q (q (q (q (q (q (q (w 0x6ac04582d88083 0x108420f863102ea 0x22e002821907fe 0xffc0c480c30201) (w 0x1cf421140a18432 0x12d410c83ff0356 0xffc0438041000a 0x129431940418432)) (q (w 0x116c201847f096e 0xffc045804102e6 0x10c429181228083 0xbe4465408780ae) (w 0xb9c23680088117 0x115404f410185ae 0x1014200818b0abe 0x2840e887650202))) (q (q (w 0x108c20f844f034e 0x10404580050432 0x1d94222409f87fe 0x62c20282e70012) (w 0x1410c80a105b2 0x27c17a83ff0116 0x4e443c40058082 0xffc002800702e6)) (q (w 0x106252869e800b 0x22e0c4827d0459 0x27e13b85650ed1 0x19a2050c4a70c7d) (w 0x42fd4101894e 0x10cc00241758bf2 0x69e26986aa800b 0x435541ab8d3a)))) (q (q (q (w 0x131434e42778d3a 0x107e257869c85eb 0x29400086270249 0x9d428782ec824b) (w 0xc3c1f342ed82ca 0x22dc0e5430b8616 0x1dc21f3c45511ee 0x218c2e78421033a)) (q (w 0x10ec1ff81850186 0xbf621a82fc8847 0x10ee0af838d08b9 0x2062222c4a709a5) (w 0x354068444f8a12 0x6fe0df820081a3 0x27a100c43307c9 0x10bc1c9409f8532))) (q (q (w 0x75e22381d68533 0x10521c9c517077d 0x10bc297432f865e 0x11602285ce877f) (w 0x6144528311063d 0xa6a188c3ff105e 0xa6e247842103ce 0x5e1d783cd002d)) (q (w 0xffc087818501c5 0x9c24081c481c7 0x61407184230806 0x38e18883ff021e) (w 0x43e34b842d0c7d 0x24520e6c1c90399 0xc4607880ef0172 0xf1c1e083090822))))) (q (q (q (q (w 0xebe1a888e4863f 0x12c293891511bd 0x19d2025c311009e 0x1f3c3cd43118202) (w 0x8021f2c50d08aa 0xffc1a0800f05ee 0xa343fb885e8403 0x26414d42f78282)) (q (w 0xf0c1ff818b030a 0xd9a04cc43311ee 0x57c3bc81030072 0xe6067848b0712) (w 0x1af2067c0010d2d 0x954348429b894e 0x1fa1b3c64507d2 0x48409782590d06))) (q (q (w 0xd74035811d076a 0x50447d85ed0c36 0xf54049813f0296 0x14ec2ad80ef079a) (w 0x2f402b88810ae2 0x1b3c14688730c06 0x1afa03fc36707ae 0x4761b380330f06)) (q (w 0x47608e88730c05 0x1b4c03681a90ead 0xbac2f681f1007e 0x3bc424813f0296) (w 0xacc11885430b32 0x48621a83ff017a 0x13740908569046d 0x15c35f80bd051a)))) (q (q (q (w 0x4741c686030066 0x1fe03f83670366 0xcc08ec6eb0d7d 0x1fc36784fd06ce) (w 0x48443886028243 0x1fe03f86cf09fa 0x1fe03f889d0d59 0x180c01986e50d59)) (q (w 0xd9c03f86770972 0xfa403f866d023a 0x244c42387c280ff 0x1ecc12081af0a62) (w 0x86431b80b30daa 0x7dc2f6411d800a 0xaac0fc81ff031e 0x1dc40de81b90cee))) (q (q (w 0x8a430d817b04e6 0x3b4049809d0e96 0x230436c853b0a9e 0x1435f842f023a) (w 0x6cc31b85390432 0xd9c02b807f0cc6 0xe1c35684b90c06 0x1fe34f84af0d3e)) (q (w 0xfa403f82550979 0x146a076c33100ff 0x12dc222411d800a 0x10a422284dd0ee6) (w 0x4be21786448243 0x198c097811d0d7d 0x1dc4084811e823b 0xc0c249890d0c36)))))) (q (q (q (q (q (w 0xbc2bb85a505d2 0x20e41e185db0bb2 0x20bc23f84e503a2 0xffc375846308de) (w 0xa341e286371082 0x3b435b88ab0c06 0x10bc35f402f888a 0x4be214802f0213)) (q (w 0x19dc28986eb0211 0x1914222851b025e 0x42608e81210d9e 0x1b3c289802f0ced) (w 0x146c32288ad0dd6 0xbe35f84450872 0x2ac30d8149020d 0x1cfa08ec0ed0d6e))) (q (q (w 0x147c08e412183fe 0xbbc134412f8156 0x191401781950212 0x1b3c41b8444805f) (w 0x3b435b802f078a 0x19dc23e8444805f 0x6a63e084448213 0x83a0fbc43f0889)) (q (w 0x1adc1d2861b0156 0x8de017866301da 0xc5c11b811d041d 0xdc40fb84bb0722) (w 0x198c29c82190212 0x6a43b983c5005e 0xbe07686b7088a 0x1e627d846b00f1)))) (q (q (q (w 0x1654017c4af005d 0xa4c301411d888a 0x1b3c08e86771156 0x12bc0178539112e) (w 0x6a607686b7088a 0xe4407b80fb0a61 0xdc40d486630976 0x14e436280310852)) (q (w 0x3b422284af005e 0xdc4072839081ef 0xc421484bb01da 0xbc22284af0d8a) (w 0x178406388f48063 0xc5c09782310a62 0x19dc10c80310c06 0x225c36783c5023a))) (q (q (w 0x1114257802f0a72 0x4ba018c0ed0d6e 0x22ac301828d078a 0x225c36780310cc6) (w 0x1114257802f0a72 0x47433b80ed0d6e 0x1140c280888063 0x14e408e80f70062)) (q (w 0xbe222802f095e 0x1ab43cb868d0d95 0x1afa018c69f005e 0x1160c781950896) (w 0x762044c4ab005d 0xaac41f40ed832a 0x3ee109820881ef 0x21fc2ed85770605))))) (q (q (q (q (w 0x4be14685f4823b 0x7d20d4c0690601 0xd3c1f741d98ac6 0xd44170830683eb) (w 0x826342831e83ef 0x1a4a01ec3470079 0x29c114420f894e 0x99c1674213843a)) (q (w 0x76211bc5130596 0x15940ec416982d2 0x99e13a81d884ab 0x3b2134c4ad03b1) (w 0xc8c15340ed851a 0x12cc2e485850b4a 0xffc219882e84e7 0x1514307864e8527))) (q (q (w 0x48c05885cb0136 0x9ce02b814304e6 0x762155c3a50d3d 0x404442cb800a) (w 0x1ab4017869e8113 0x9d410382d0859f 0xc0623582fc85a3 0x1962181c4ab0d29)) (q (w 0x12ac16743078956 0xc8e25386a0862f 0x90a198c4a70c21 0x76201ac037006a) (w 0xc43014243900e 0xe8c1d58610868f 0xd9e253869486bb 0x1a921c6c4a50d6d)))) (q (q (q (w 0x109435143b5819e 0xeec1f386e2879b 0x1a1c06241838306 0x106c0ec43bb8cb2) (w 0x1413443d5800a 0xda61b48012800b 0xf5220ac0f50bf1 0x161dd883d000a)) (q (w 0x18fa173c2e70011 0x12ac33443bb8956 0x106e03f86b687ab 0x108630880010c25) (w 0x108e1d883b910a1 0x109630880af0c5d 0x1aba223c4391141 0xe1c3c1445b8112))) (q (q (w 0x224422d445d88b6 0x1dc40db82c088d7 0x76417e863908de 0x11fc17e41b7895e) (w 0x15c2f288af096e 0x76421a80bf0c8e 0x1ae40db861d095e 0x1a84235860508ba)) (q (w 0x2042160c301036f 0xbf61ff8841030a 0x132c15980bb01c5 0x38e25681d9087a) (w 0x38e07186870d3d 0x12bc07185950cd1 0x154a05fc0bf03b2 0x17f43a781750a0e))))))) (q (q (q (q (q (q (w 0x4255841a81c7 0x1df41c586a30d2a 0x38e071878b01c6 0x19ac00084ab0211) (w 0x1df4334838b0213 0x111c2f94301888e 0x39c0db43018602 0x142fd83ff102e)) (q (w 0x14a2073c30101c6 0x47401485e702b6 0x11fc24181b71072 0x210437584f1115a) (w 0x12ac31f83ff086a 0x38c05f80050462 0x139a08ec0e70602 0x8a2141c4790506))) (q (q (w 0x944126813701f2 0x74410d808f1096 0xdac141830b08de 0x2fc0c684bb0dd6) (w 0xc0415980bb07d2 0x38c420843507fe 0x8a40ec408f861e 0x100c04782e8826f)) (q (w 0x1bac149847f1072 0x2fc27880030016 0xffc21a80e31082 0xc39c80050462) (w 0x2fc073823109e2 0x210421a83ff000a 0x224413480e3023a 0x1a1c301400b8ebe)))) (q (q (q (w 0x23e21a852d0016 0x23c0058687059d 0x23e004831a8017 0x2fe31d89030c89) (w 0x38e0c582e70255 0xc7c184834f0e01 0x1a04118856d0096 0x9840fe853481cf)) (q (w 0x1bb42ba829109ca 0x8c42b6853b0a86 0x39a08ec14d051a 0xa3408e864f016a) (w 0x1b1c1c840e7829a 0x4763be800b01ca 0x106c3be83870605 0x28a0c6c11d107a))) (q (q (w 0x28e236846f025a 0x1644078868f09bd 0xef409f809302aa 0x94c1c2811f0dbe) (w 0x3c100877108c6 0x74410d876508e2 0x210423781d90526 0x3941c882f9007e)) (q (w 0x6341f4877d0016 0xffc21c80050462 0xfc24c8792807f 0xa4c0e8821b0ee2) (w 0x634420846f03b2 0xb641298090807f 0xfc0f8837906f6 0x74410d876501c6))))) (q (q (q (q (w 0xffc21c80050462 0xe4423881d90526 0xfa43be800b01ca 0xfe0c6884108de) (w 0x5cc09c82e90255 0xfe21c803f000e 0xfc0db843900f1 0xbf40c6403f831a)) (q (w 0x1e621e81d9096e 0x47c1a0403f807e 0x86c12787650ade 0x11c423782b10ee2) (w 0x16cc33583ff1082 0x76409f814d0c42 0x8c40058285031a 0x822048c1b7000a))) (q (q (w 0x15bc2998545063a 0x138410d87650bb6 0x118c15886810ba6 0x11c41ff88410cd2) (w 0x19c441e866b0cee 0xa140c681d90ada 0x140db82310016 0x111c01f88ad0122)) (q (w 0x7c636f834081c7 0x23a100c3650721 0x3c2047c369001e 0x47c04981550b22) (w 0x804047834103e2 0x1df407283ff1096 0x244005818d07d2 0x86c2238079115a)))) (q (q (q (w 0x93c128824903b2 0x217c2ed8545007e 0x8c4231846d0562 0x38c223803f000a) (w 0x63442088ad036e 0xa1445681b70b66 0x6340058005007e 0xd4430b80e6807f)) (q (w 0xae41f88263011a 0x176c2ec85770b4a 0xa343c3835d10be 0x179417080e6811f) (w 0x23c30d86c50d3e 0xfc00282c100ae 0x2104231800b088e 0x1d92047c83d031a))) (q (q (w 0x163c2b781d10436 0x4ac0c4846d08de 0x182c33485e505be 0xffc420808f0c42) (w 0x111c01f81d900ae 0x23e08e818d0016 0x118c05f82f7036d 0xffc420883d102e)) (q (w 0x182431d800b000a 0x23c0c6803f088e 0x1a7c257800580f2 0x1600284ad107a) (w 0x762005c141120d 0x284321402b8056 0x2040108062807f 0x1e61f181a28043)))))) (q (q (q (q (q (w 0x762040c0ab03b1 0xf6417f408f8daa 0x8740ec4091862a 0xf3417680a48157) (w 0x11c16340a586e2 0x2cc11982850df2 0xf1409a838f09c6 0x12c40ae80a505da)) (q (w 0x30413a862706e2 0x4941e64047894e 0x11c0ba80bd026a 0x1b642e5855706e2) (w 0x11e25985c30dda 0x117c211812d0685 0x13e43e984eb0bee 0x11c35084ef0cf2))) (q (q (w 0x129c31380c104ea 0x2840df80c0808f 0x204c1374047808e 0x5c428872900d6) (w 0x189c1b0850b0cca 0x5e08881e902c6 0x762050c27b03b1 0x89c0ec40a582fe)) (q (w 0x30611581d8817f 0x762071c18703b1 0x8b40ec40e784e2 0x47e11781d8823b) (w 0x762092c6ef03b1 0x2a40ec40af815e 0x29e05381d88153 0x762056c0ad03b1)))) (q (q (q (w 0x86c0ec412b8432 0x5fe13581d8826b 0x7620c3c26d03b1 0x6240ec4185830a) (w 0x62e0c581d88313 0x7620c6c27f03b1 0x1d240ec41a384fa 0x6fe29881d8836f)) (q (w 0x7620f4c77103b1 0x1e540ec41f18e96 0x8263e681d88403 0x76210cc77703b1) (w 0x1d640ec421b8e8a 0x89e3d981d8843b 0x762114c5b903b1 0x1e940ec422b8f46))) (q (q (w 0x36606c81d8845b 0x762117c7e303b1 0x13a40ec42338fea 0x93e33c81d8849b) (w 0x762128c80b03b1 0x211c0ec416182c2 0x98642181d884a7 0x762131c86103b1)) (q (w 0x3fc0ec4269904e 0x9ae27981d881ff 0x762136c7b503b1 0x19cc0ec426f8e56) (w 0x9d626a81d884e3 0x76213dc33503b1 0x243c0ec41db83b6 0x9fe40f81d884fb))))) (q (q (q (q (w 0x762093c12703b1 0x1cc0ec42838f12 0xac61b681d880e7 0x762160c47703b1) (w 0x88c0ec4225844a 0xb1e1c981d88447 0x76216cc4cd03b1 0xbb40ec409f813e)) (q (w 0xbb641781d885cf 0x762045c08b03b1 0xb440ec40998132 0x8de11b81d885a3) (w 0x76217cc42503b1 0xa4c0ec42138426 0x28e05181d88527 0x1a5a0ecc75503b1))) (q (q (w 0xb9217ec69d000a 0xc9c20442ff881e 0x1ab2180c457092a 0xc2e2568303907a) (w 0xc3e09a817f0239 0x1f9218ac22d0809 0x208c34e431b8642 0x6542168468863b)) (q (w 0xa3409e86a0863f 0x11c334413d850a 0x235408e4047827a 0x1e6c1f2832d0936) (w 0x4f6133850d0e26 0xba190c42b0965 0x1408b402f8002 0x242c20b43278cd2)))) (q (q (q (w 0x170c2b585ab050a 0xcd61988618865b 0xff2010c3610041 0x6fa1a0c3cf089a) (w 0x12ac31243438102 0x1ab441e86aa86cb 0xdae2d8858686d3 0x17d40fd82bd0511)) (q (w 0xd9425d42898292 0xda435580e5087e 0x634040813686cb 0xd96107836486d3) (w 0xb1a1b6c4a90595 0x83c355416582ca 0x9ce2188272841f 0x1022163c3cd0719))) (q (q (w 0x86a1bcc4590312 0x6da19dc4cf0676 0xa4041437b8312 0x16406980fc871b) (w 0x191441e803e80b3 0x15fc300403f8776 0xc721c9c4a902ea 0x12a41c9801d07e6)) (q (w 0xcc105803e863b 0x9dc18e82c90616 0x82c2bf841e8417 0x82c25782fc8417) (w 0xd5c173420b8952 0x10a4158420b8416 0x1082158c431007e 0x3bc2f38141002e)))))))))) (q (q (q (q (q (w 0x151405e805700a6 0x433481230b96 0x28c1da40178416 0xc7c28583610922) (w 0x132c0fc82b50dea 0x82c00086690c4e 0x514134842080a7 0x5ec0e583b48147)) (q (w 0x155c21881bd0a06 0x14a05ec1230b96 0x28a029c0bd0952 0x19a402985e70952) (w 0x105a029c20b0002 0x118c21983b505de 0x142c1b08491092a 0x7e40ff86f50bce))) (q (q (w 0x170c2d584310996 0x82c00086690246 0xf5c177832c8147 0x11c19183b509ee) (w 0x19a40918431051a 0x5c2023c20b0002 0x5440ac825f0322 0x1484152854b0a8e)) (q (w 0x154028804d0586 0xadc18f8053076a 0x28c02388f90576 0x15dc2998557002e) (w 0x15b421881230b96 0x19a434c83e90462 0x60a00bc20b0002 0x189c21583b50a16)))) (q (q (q (w 0x189c0c140478002 0x12a4039404d8002 0xed4177886902ea 0xfc02384b3009a) (w 0x141200bc50b002e 0x1361b8804782ea 0x14607081a50839 0xfa029c4a50c01)) (q (w 0x154090407384fa 0x2d405c85188147 0x48625582fc817b 0x5461ae82ab0c35) (w 0x1a720b8c4a70cb1 0x1a4401f41838082 0x15c20583be8323 0x13c30782a6834b))) (q (q (w 0x169407880eb06b6 0x61401f40eb8a86 0x6f641e820e830b 0x1ad20e2c1c5007d) (w 0xb140188819094a 0x4140c5811f04ce 0x12ac0184105815a 0x414100826704fb)) (q (w 0x129c35a41058d2a 0x47a153c38b054b 0xaae05682670316 0xaac15ac4a50061) (w 0xd94082838b0d6a 0x9fc2298030820b 0x2b408286e502de 0xc2082c365000e))))) (q (q (q (q (w 0x741c480ff02f2 0xd9c00ec6e502de 0x3fa0bcc10506ca 0xe2c40c8213058a) (w 0x742c681790d6a 0x206200ec365020a 0xccc3e940ff8a26 0xa92082c267049e)) (q (w 0x5e634a836501fe 0x230a109c2670569 0xe24069810307a2 0xd9400e817902de) (w 0x29c05580c0803b 0x5e628682d082df 0x5ac09f83530bcd 0x14340bc87130736))) (q (q (w 0x99c1ab801d0562 0x7625384a50062 0x5f20b5c15d02f1 0x7740184179803a) (w 0x7600e817902fb 0x1a2a06ac0d5044d 0x72064c0c901a6 0xbd200ec36501fe)) (q (w 0x4d410240ff84ce 0x5cc0c481371106 0x224c01f4179823e 0x84e1098178840b) (w 0x1daa127c0890039 0x93c3138255052a 0x144c0bc80e702ba 0x84c07f8178849f)))) (q (w 0x105434e40ff849e 0x84e14e82b482f3 0x84c32c820b0569 0x9dc0be4213894e) (w 0x145400e83710426 0x12940b5803082fb 0xc607281770d3a 0x16b907a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(2,2040039),(4,119860593524869),(5,702640711069343769),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,9335065928869056536631),(12,10920940888539839766533),(13,13023815693936053395461),(14,106113140441140),(16,557126216613310835667697254534),(20,1613965),(21,103366039478324),(23,8322211925),(24,1116998820728307764),(25,463918594066292761),(26,104465886683271),(28,1013428127484100761),(30,15436669071),(31,1376296),(32,16912425044),(34,9408974452871380934695),(35,117657945710616),(36,10330424401798990340103),(37,123622995615119366364069913),(38,83571004596248),(40,968374537145409671),(41,136349643415576),(44,7932820611758059298951),(57,103366374359080),(58,1013423726082072711),(59,8301967182757513920662),(60,1153061706769203362),(61,7637744768020833730696),(62,7674566190327542120583),(63,138555177050236),(64,86321931657268),(66,933476915841682148304714448951),(67,544974042382540825),(68,712789),(69,1139508573870653492),(70,864776898751397949),(71,104465886789684),(72,1148544363515281623),(75,14942245541958624911366),(76,1071986469189894196),(79,869299743725207604),(80,103915459944500),(81,31434469665955660219809809),(82,95119098552372),(83,84122639949876),(84,86321663205428),(85,12013690932),(86,84122639835188),(87,86321663090740),(88,544958097047887892),(91,11990775497364351410180),(93,12886237208),(94,14351864157159685283844),(95,103366039732276),(96,97867541938228),(97,127558516768917),(98,138550679609398),(100,9150553418602596302968),(101,1044962122311000230),(103,139103656788055),(104,824242854582845526),(106,968374536943902772),(108,118208037281844),(113,95118292983860),(115,106115557072948),(117,71282427402458384661454701247846359060),(118,38387453524891682856165417),(121,138553498271829),(122,136901479833684),(123,8818579599613347905704),(125,102266460979345),(127,106113140949044),(128,12885893184),(130,1148557006959288372),(131,4685909895569302077472),(132,117660629770304),(133,68007870329103000978653317),(135,1035920281392980052),(137,12282257558),(139,136352327442496),(142,846774597487591476),(143,103365100077108),(144,8389591142),(145,25233924137),(146,6936696433976699617332),(147,6420205617060791918644),(148,702645111263600673),(149,12282388532),(150,1139534415615606868),(151,96718751479049958212427805),(152,7674705805214861066376),(154,12550823988),(155,103366039601204),(156,15570935971),(158,139101174267956),(168,138548934877277),(169,105016045478050),(172,14905446628856040898589),(176,1153027613116497936),(178,123708011462708),(180,1148524018724503604),(181,1139516818865160244),(183,90170222338100),(184,12214804534),(186,139102583455768),(187,1335320),(188,100613367693336),(190,123708011388980),(191,103916399468596),(193,16913465428),(194,11073388584),(195,139100906020916),(196,11611185204),(197,11074052148),(198,139100905775156),(200,17181909032),(208,7181353014),(209,139100905906228),(210,31131869181592187378540564),(211,136353804124245),(212,7674624745370176069774),(213,16644751480),(214,819750800968704134),(215,1035923583082487942),(216,1035927981732978822),(219,103366375276596),(222,16980295766),(223,100615381483572),(226,1044931881580167208),(227,63473212971790566438557358302467293212),(229,16980435108),(230,1135012671898640540),(231,17114833084),(232,102266259734690),(233,732948758678933967724783665156),(234,16711139412),(235,558506281070346284),(236,106114818875444),(237,58035486799474759088373812),(238,16644022392),(241,210015244132399),(242,1648378493358686257),(244,851275997957562420),(245,16980582616),(248,100616321007668),(249,139654620758101),(250,1585320401457242144),(251,99135754568062822179479577),(253,11806488200064071442464),(256,103363288014900),(258,16711876648),(259,139101174374562),(260,140200014716980),(261,139103321989175),(263,16644751446),(264,17114652807),(268,97868145918004),(269,1139514621251829812),(270,74960337616120477553459252),(273,10331000868598607716360),(274,1148557008703864884),(275,100617059221556),(276,97866468073524),(277,124807187562548),(278,124805576818740),(279,1139516820879081524),(281,140204712501300),(283,9187347847899916795956),(284,18740379517029239962648584),(285,17047683198),(289,77380587633839737316589620),(291,36573843402994766265679897),(294,1148557007630123060),(296,77380661294716891050516532),(297,100616925061172),(298,869298643609600052),(302,2535563670948496279326200072478766),(304,97867072053300),(305,689132665597231156),(306,12987079838376621506589),(307,139101174472756),(308,139103321694260),(309,100615582687284),(310,76473819180403598176731188),(311,1139511321576022068),(312,100616455241780),(313,2576165633193382391273614012031001),(314,5608481308422950846488),(315,139104865665144),(317,9408623198495906701364),(318,16912687189),(320,7047228246642347704352),(321,1139500876215558196),(323,14905446628856175190060),(324,3568292112821534100119627774984186879459794973),(325,1000352269719158940293994381341),(328,1720444884026351671),(329,15503564852),(331,1153061706232332450),(332,12101528030948404568089),(333,136354877718613),(334,139103321989303),(336,140204444418241),(338,136354475016277),(339,8265118744348786950229),(343,9445881522747390787746),(350,11806208965891655467037),(351,1148557007093506210),(352,139098758209588),(353,1823994134176776196),(355,123159664599136),(357,15503646772),(359,16913186940),(361,32039855016569794759639046),(362,1116972980930379861),(363,887298196832829572),(364,1157564209300668468),(365,950348591616016516),(366,124804368744580),(370,99143871166979901547937796),(372,13691822212),(374,127558516842548),(376,12752183459),(378,16913465464),(379,38387453349227657217417241),(380,671110017394835484),(381,126458200178887),(382,8053899348),(383,6653432568694733706463067963981828),(384,1153049061714428068),(385,136903559970902),(386,11806488200064608370720),(387,12214837302),(388,15053020595190753755202),(390,923326993851793540),(391,842263300809064500),(392,16644571200),(393,932334193106534532),(394,1044942876696543284),(395,16913186901),(396,986377388634980484),(397,34897276695311305196193266727534132517329560764448),(400,25233924199),(402,126034501605920164077404172),(403,15503720512),(404,9445804952207943655600),(405,9445795937860856701104),(407,76775349870719781284741294),(408,10469974044),(410,16644276252),(411,108211847831768195266109472),(412,1585320401322909713),(413,5132034007548267252140013348208692),(415,15238595941778422620192),(416,5192923331156408854785504388055160),(417,824245053740466228),(418,9445795929614452318384),(419,16912449560),(421,12101532540045590077457),(422,5192881236355532446153474390327328),(429,1585320400316006429),(430,85770296369245),(433,3481897),(434,14362550358),(435,15033376864),(436,1139508572796952628),(437,1860043275114045481),(438,15503646841),(439,1860056472005386327),(441,12986944727088997072925),(442,4464580493531446640672),(443,67102135271651103980306574),(444,127556503576628),(445,103366375350324),(447,6003989429740413057247955105660964),(449,8264843959344669401113),(454,7674732840557527310472),(459,1139530566855147724),(460,4464580496829645774873),(462,123314344747336099095494722),(463,4464404822355425304596),(467,1585335794821341216),(468,1139535514053419196),(471,1585320400853245984),(475,702640713217089569),(480,119688342092277903713206338),(481,15839584420),(484,136349643087896),(485,761166618121920597),(486,139103255052384),(489,140204712927439),(490,12885925952),(493,120411020517526),(494,7342628397935618048132),(495,140204712845519),(499,16980435165),(501,1585336894333091919),(506,140200551743650),(507,136351656353846),(508,139102583701558),(509,38387195238940657437827113),(520,1787965337627672585),(521,31434358953969869062979601),(522,136901479268376),(524,10920940892388331929625),(527,16643981365),(528,139102583488540),(529,1139532215585316948),(531,19647332235236435579535368),(541,1121520014555553928),(546,16643711061),(549,17114652838),(551,1139547609352380569),(552,1144052860663316671),(553,2031741),(557,139652339056725),(568,15503909071),(569,16711123028),(570,16980148387),(573,126457864577158),(574,2040001),(578,1117012568181407864),(582,5192923327529889717900547305373858),(608,999917328870719671),(609,74959046177398833338679416),(610,138555109081173),(612,105015844151461),(639,16643981399),(656,1787965337157812228),(658,14942340130748496445506),(659,1842008532686258180),(661,1878051627853185044),(662,136904768675993),(665,3547447),(667,3579051193654126551065),(670,27808430103891370167140360),(671,2629913),(673,3514649),(674,3547417),(678,3350821),(680,13023869716791220813832),(683,3547433),(684,3318085),(686,1783483730447679532),(687,80273342496852),(688,1819512527466643500),(694,1491011),(699,3547457),(700,671102867683409945),(701,1134987379439861884),(704,3449161),(705,3481929),(706,3514697),(709,684627416702812184),(710,1008886589873487968),(713,3579091739247999451158),(715,314473343821889584590508974105),(722,3514721),(723,657604719426961424),(728,3383607),(754,3579051193653321211912),(774,1049431629024125013),(775,14647012062339038109700),(785,1720444883154198590),(794,1337638912679927846),(804,139103322210492),(805,1139540462862303411),(807,1261030437799796758),(811,17114833116),(819,1130522268155822230),(830,7121267469051774681250),(831,7563957791726800871560),(832,4685909893919564873760),(834,1396149973036507155),(838,16711868569),(840,17181909161),(845,1062977069099810948),(877,2547993),(881,140754468946140),(886,3383679),(890,15905816660),(891,1153061709319610556),(896,38387453493361538668937248),(897,140200014921878),(899,3579091739247999762464),(900,29319919527907518889558048),(901,1121520016703504534),(904,76473265944715673285705885),(905,140754468700348),(906,1153060608666992819),(910,59848580340445931772117127),(912,689132662241525788),(914,12987079838376621940768),(915,1153060607928934588),(922,69521019978091384634785926),(925,1396185707835744294),(927,257511175503540295367743766536),(928,1445725303736819750),(931,3449129),(943,10201571352),(953,141303955308668),(960,71333560125763489279221905),(962,6973441252752705765408),(972,2064505),(973,140754468946108),(979,15503769766),(982,824256598411124871),(983,1040432131183132807),(990,6494006103054195196039),(992,2097401),(993,85772108734599),(999,138004548583588),(1002,140204713033950),(1003,140204712902839),(1006,1135029716073300092),(1007,10920940888539839889433),(1011,14094897809208430420000),(1012,1261030437799796756),(1013,968378385771675814),(1014,2398355985748178763798),(1015,9334908288592877338781),(1016,14905446628855839596585),(1021,9335169515514481582200),(1022,1139540462862303419),(1026,140754468438203),(1030,122408425186410819356295234),(1031,122609975935060),(1033,936844940499099788),(1034,140754602934447),(1038,67),(1040,139104999973084),(1044,227056064118871),(1045,118757524643975),(1051,2089209),(1053,6457112614906776092808),(1054,2072825),(1055,8486358058452854882472),(1058,227054990180374),(1062,139103792021668),(1065,1697914241036107814),(1066,10330613566177009647636),(1071,1720444884026400823),(1074,1153061708313141438),(1081,16711950489),(1082,1153060608398557348),(1086,16711950505),(1090,1130525566757953671),(1092,1396185707835744278),(1094,140204712976574),(1097,16711876777),(1098,17114800360),(1102,16711950551),(1103,140204444549345),(1104,16712007873),(1109,4685909891719199383577),(1122,140204712927415),(1123,141303955292244),(1127,10201538584),(1128,13909340484717529980969),(1130,13691822229),(1131,257520847020840731086673985561),(1132,13909417045358889328681),(1133,10920940892388331913241),(1134,38387859353261304466300969),(1136,1720444883556900943),(1137,1720444884026400827),(1139,14905541226988472623148),(1140,13691822217),(1142,869295345343234198),(1143,1720444882952609847),(1144,7305658333200229924999),(1147,15839584452),(1160,1008906931979452512),(1161,105015642783906),(1166,100616253898804),(1167,1116993323036344440),(1168,9150287705672744869909),(1170,9371648634557662142485),(1171,6752210975541687255068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613854,get4 s2613854 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613854 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5740a38281046d 0x144c0b5815102c2 0x3940bb8081078a 0x740be86950e42) (w 0x5a20a3c0ff0062 0x51c35082a101f2 0x3940bb80ff0062 0xfa00ec01d0112)) (q (w 0x12bc00e403180b6 0x3fe256801c80b7 0xb3c227805b0d3d 0xfa02dc0ff107a) (w 0x70c01f40ff8886 0x8f40cc81e8828f 0x162a0a8c12b05e2 0x1c0c06e80d704c2))) (q (q (w 0x57610481290256 0x219421483cb01ed 0x129c30084fd113e 0x58615685ff0256) (w 0x4ac01581cd107d 0x17ec0b085f882d3 0x23c0ae85fd01be 0x6fa0aec209055a)) (q (w 0x23a063c0c7014e 0x4ac1304161855a 0x6da0b5c6151222 0x8f40cc827b014a) (w 0xab4095815105e2 0x140407b886482a3 0x3de0a882ad0256 0x5462f584a70bcd)))) (q (q (q (w 0x5040b080f702d5 0x5a207bc15d029a 0x184419a889f0c1a 0x5430986170566) (w 0x231406f80dd01ae 0x5840b580f7055a 0x3de0ae814d0282 0x562c681490029)) (q (w 0x4a609483830bf9 0x1eb207bc2cb01ed 0x69a0aec0cd0256 0xbbc4294161894e) (w 0x1a7434b810f0966 0x1c740c781610d26 0x5140a8806d11e2 0xbec0ae843b066a))) (q (q (w 0x4ac03a87af0072 0x33415980e50176 0x21cc25384848073 0x98c18683130632) (w 0x39405d80ad014e 0xacc0668039037e 0x1b606681be8073 0x185201cc0390102)) (q (w 0x49c1db85e9028a 0x3f402e8025044e 0x39405d813f015a 0x1d606680390566) (w 0xa9c34a83cd04f9 0x29c34a80151056 0x18540a285e900da 0x1d406680390686))))) (q (q (q (q (w 0x2b6253872080db 0x18641c580890c25 0xedc00a882b015a 0xe404080a70e42) (w 0x1b40df814900ea 0x8a42c54015819a 0x1b612989128073 0x157c06e87ad00f9)) (q (w 0x38c0508069024a 0x42c08d40758256 0x157a03ec0650402 0x37406b82f90452) (w 0x189c03a8913011e 0xd8425381110256 0x52c258813f02a2 0x23a03ac015008e))) (q (q (w 0x286089806d80da 0x1d603a80ad81be 0x38e2ee814d0bd1 0x3f60a5814f0bf9) (w 0x2b4023814d058d 0x1ef203ac075002a 0x1a42c681b70992 0xa8c05780a903d2)) (q (w 0x6fc12082271226 0x1a6095862b011e 0x1a40a680bb00d9 0x3f4071813f0566) (w 0x20ec11e4069802a 0x19448981e9004a 0x9610c81370182 0x4ac05d82750b16)))) (q (q (q (w 0x2bc01240658222 0x1940a6862b1222 0x38c03480dd01ae 0x4fc159812b01fa) (w 0x79c0104025802a 0x8f403780dd0332 0x1f2010c12b0552 0x114441f4065815e)) (q (w 0x1443e84a3072e 0xb6c186831305ba 0x7a4032891f0632 0x35c06e80df0256) (w 0x20fc031813080cb 0x140db81190d22 0x18cc48e83610a22 0x84032800702e6))) (q (q (w 0x3dc09f812b01ba 0x860128075002a 0x37406b82750071 0x9608880150256) (w 0x37406b82610b4d 0x4ac01080250296 0x50430040218142 0x1f0c0df40258c32)) (q (w 0xe600a802101ba 0x18e01081410661 0x12941a3821b06f5 0x37c113808f1226) (w 0xacc03180bb008e 0x224c39a4047802a 0x2ec06f870b070e 0x1052031c0050566)))))) (q (q (q (q (q (w 0x18c0ba807f0956 0x11c01280390252 0x20a031c0150042 0x54c033802306c2) (w 0x5a40e6891303b6 0x181c159812b0056 0x90411381ae8047 0x14011402b8256)) (q (w 0x21f4002802b124e 0x224c01540238842 0x2c01180df070e 0x9400280630282) (w 0x840948039008e 0x1c9a005c015027e 0x4e417440158a16 0x157c2538633087e))) (q (q (w 0x15ec23a802185ae 0x4ac33e40238022 0xe6268833a8057 0xfa023c20d007d) (w 0x85401f4063814a 0x19e220803e80cb 0xfa034c437007d 0x80c01f406d842e)) (q (w 0x186030803e80df 0xfa02fc05f007d 0x66c01f40758332 0x1fe0ce803e80fb) (w 0xfa041c181007d 0x70401f40a1833e 0x2960d981ac807f 0xb52054c1b3035d)))) (q (q (q (w 0xb7422a8401087e 0x12ac2bd855f0042 0x7b405240218abe 0x11c03781d0814b) (w 0x2ee1a48328815b 0x38e0e281b1028d 0x8d207bc18503e1 0x225207ec1fd050e)) (q (w 0x54c01f410b81fe 0x119c270410f847a 0xcf41a24113851e 0x46e19583848233) (w 0x39c12a80750055 0xf641d882ae8057 0x1c006802281cf 0x74403181c48047))) (q (q (w 0x1c4a01bc07d006e 0x10cc22a848d07ce 0x125c4264063840e 0x46e08c811a80fb) (w 0x1fe034807f0195 0x2400780130041 0x3e1d983ad0013 0x1962009c3df0cae)) (q (w 0x32e334820b053a 0x19c0c2803910e9 0x262011c4cb0046 0x1022092c4550596) (w 0xfa094c067030a 0xac0394037806e 0x4c633f80088057 0xe6c12c834d06e9))))) (q (q (q (q (w 0x19c32b8455039e 0x184098413789ea 0x4da036c0e700da 0x1b430840e78856) (w 0x4fc0a781490bce 0x189c27a83df01ce 0x82036c4a70d2e 0x1bc01b81c500be)) (q (w 0x19c0408127061e 0x1e62093c18502de 0x1842f3406d80da 0x39c09f814f0206) (w 0x1a4c17788450166 0x1e6421584b30b86 0x1a5c258806d071e 0x39c34b4061894e))) (q (q (w 0x1842fc8799029a 0x1861b38101094e 0x44003800d0041 0xf4c0968656800f) (w 0x3603084a70f32 0x4608282bf0011 0x1e62030c4590d35 0x741ca80910022)) (q (w 0x189c00684b10952 0x32c3cc4011894e 0x3415984a70022 0xae313802a8023) (w 0x10ac01583990cb1 0x129c34b86930bf2 0x34254801d0022 0x4603781c4801b)))) (q (q (q (w 0x38a015c14906e5 0x195a021c1470086 0x4d4060406d87ce 0x61403f80c303a2) (w 0x1a400383ff0526 0x1fe09a80be80d3 0x363cc806d0019 0x30a036c1ef0151)) (q (w 0x11843c040918456 0x74a073c18d0312 0x6405e80e90a92 0x1b601d806c8033) (w 0x29622582110149 0xb0c04b80b510a9 0x1e6204bc2310ada 0x203c25386590fae))) (q (q (w 0x234205ec4a709ba 0x12cc3cc87d508c6 0x129c26e880f001a 0x2f62538697017a) (w 0x95c37b810d0011 0x86c1fa8297026a 0x205425482330486 0x1e6400384bf09ea)) (q (w 0x40c1de88288207 0x2f434984b30b86 0x1e6205ec4a70d2e 0x2f400384a9044a) (w 0x10b41b68696817b 0x40e253800d017a 0x40c052888d0f31 0x3405e842d0d2e))))))) (q (q (q (q (q (q (w 0x217c0d0400d894e 0xf841bb40a58892 0x37c1ac80710352 0x1c02038c00702aa) (w 0x2f61e3834f08ca 0x40e2d485b5066d 0xfbc2cf86ed11c1 0x15d2082c34f078e)) (q (w 0x4360a4812f01d6 0x244c0e8821f047d 0x11cc20f4131800e 0xe2c0f54137895a) (w 0x4de25781368273 0x4fe15d853f0fd1 0x5060ab829f0599 0x13e171804f0bc9))) (q (q (w 0xf042d2835107e1 0xae4384860f0aea 0x516146814d0fda 0x2603883db0011) (w 0x126408c80bb06f9 0x81c389879b0ff6 0x1c6003827908aa 0x1304250806d0489)) (q (w 0x1c0e8403d807a 0x2ee003825480db 0x90a08cc0070435 0x1c128414b800e) (w 0x5460038710829f 0x244a0abc00704d9 0x1c04f415d800e 0x5860038206813f)))) (q (q (q (w 0xf720a9c00702a5 0x1c07d4169800e 0x1e6003807881f7 0xe20b2c00702c9) (w 0x1c0934039800e 0x2b600380ac824f 0x18a01bc007006d 0x1c0874063800e)) (q (w 0x1e003824c821f 0xf606f803d0275 0x4ee0c981e30375 0x23a207ac0f50cb1) (w 0x20c0e28409065e 0x11e0e4804708b2 0x130a03bc2a900ed 0xeac383405d80ba))) (q (q (w 0xc0403040838292 0x17e402d866880c3 0x5ae07a85f880b7 0x5aa03ec07d0dc5) (w 0x5ae002869707f6 0x1a7a09bc4a9026d 0xbcc17240cb8196 0x3a405b82e482e7)) (q (w 0x3a60de86ac816f 0x1e9a0bbc00d0d9d 0x6e4043818f05d6 0x72c47b817b05be) (w 0x155c02b843108aa 0x21d2043c1230b96 0x10440b9417d80ce 0x15842ae85590586))))) (q (q (q (q (w 0xc842e485850856 0xf61e8803c82e7 0x99440681f50a49 0x23b20c0c14906b6) (w 0x1a5206dc0db0442 0x5743f540cb8196 0x666006861c8327 0x19a20cdc00d0d41)) (q (w 0x116c35041098212 0x564144419d801a 0x10c446e419f8302 0x3bc00f80b6834f) (w 0x15c14c80b105de 0x17242c285cb0a8a 0x64327401f8966 0x155c2a2881d0162))) (q (q (w 0x4dc21884b30b96 0x5644738246816f 0x169440e8181057a 0x15dc0a681fb0b92) (w 0x3be21884b30b96 0x4ec132835b033d 0xd8c2ba85a90206 0x15042a185450dda)) (q (w 0x1f2081c42f0a76 0x4dc0c2850b00ce 0x4dc0c3880480fb 0x5661b285fa8277) (w 0x188c15c83a704b9 0x1bb42ba85a90226 0x41429d85430a8a 0x43404d8144820b)))) (q (q (q (w 0x3c431a80188227 0x65421781050472 0x53402b82310ada 0xd2078c137051a) (w 0x28401f814702a6 0x28609b8164806b 0x10bc078844901d9 0x3c6467860081db)) (q (w 0x1bc01b8021014e 0x8b408c8187005a 0x115442681290456 0xb609b8067030a) (w 0x12741c080f90265 0x3040a9824b0186 0x2b401d8135017e 0x34c0e281470086))) (q (q (w 0x19c0c280690062 0x17c071403b826e 0x1a401d80438042 0x4dc033818502de) (w 0x564016834700a6 0x1a742558346805b 0x1a840d386968077 0x5240c0828a80a7)) (q (w 0x1a63fe806c80bf 0x9c2f5816700f5 0xa417485830696 0xee43fd856705be) (w 0x1cec42684070912 0x47424f87150c96 0x4dc22a8081031a 0x3ec243838c80df)))))) (q (q (q (q (q (w 0x1c54426840700ba 0x115424f80ab026a 0xb84295405d826e 0xa2c02f85250b42) (w 0xa340a48681074a 0x29e049874100f7 0x1e1409b805d0239 0x28c2f5815b014e)) (q (w 0x1bc30c8149017a 0x65434e828d0d82 0xd44192405d885e 0x75c2d0811505c2) (w 0x7ec03d825b0a4a 0x4bc14582bd00be 0xa340a48681074a 0x7fc2a8833880bf))) (q (q (w 0x129c029405580aa 0x3422a83c300a7 0x14e006805280df 0x1a6237811900d1) (w 0x62402983e7024a 0x4dc3cc845500de 0xb401d805382e2 0x17ac0b380588077)) (q (w 0x1af40ca842f00aa 0x192c010839b07ce 0x6341b482c10316 0x4dc22a80810506) (w 0x56c3a3837e80b3 0x29c2f580c90ae6 0x1540bd818b00be 0x654217805d017a)))) (q (q (q (w 0x1b3414684cb0d82 0x52434e83a5000e 0x15609b80590c32 0xf9c092829300d1) (w 0xec22a80550d7a 0xb42b680530cc2 0xb6078820f026e 0x4dc01dc01d0201)) (q (w 0xb401d4053919e 0x19d201dc8cf026e 0xec02ac601003a 0x462016c137005a) (w 0x10c11580310022 0x5bc03381cb109a 0x1e64008c137030a 0x236404280ce8063))) (q (q (w 0x33c219828d0966 0x129416783fb0862 0xc40ce817106e2 0xb4026802d06e2) (w 0x14c016c02d09fe 0xb609b802d00aa 0x16c411a840d05ed 0x165c15c86110ae2)) (q (w 0xa340a68259031a 0x3435084a50d3e 0xea446a403b826e 0x127c01d8043823a) (w 0x72c42681290d2e 0x614252869f0dea 0x5c4253813700ce 0x22ac350403b805a))))) (q (q (q (q (w 0x1360b884a7001a 0x136c26c857905b1 0x1842029c137031a 0x534029805584e6) (w 0x129437a869f0d32 0x2da029c00d0d42 0x1a4c2388697032a 0xb40a6804d0076)) (q (w 0x1342118054809b 0x1a64252869f00a6 0xec006856d0d42 0x1f9c0f2403b805a) (w 0x1fc407e8291032a 0x16f40a680a5060a 0x5c4253803a809b 0x61409e80408077))) (q (q (w 0x50402a4053826e 0x143409d818900da 0x1a64133813d02c2 0x4dc029800d0d42) (w 0x15b425386690082 0xee0b8803b005a 0x106392804b0611 0x10a029c091023d)) (q (w 0x6344268129093e 0x19c0ee86cb08aa 0x71a021c137030a 0x7f421383bd0dda) (w 0x4fc02b88850a76 0x5440f083950fd2 0x98404981890042 0x192c14682d9017e)))) (q (q (q (w 0xb0436684db09b2 0x1aac0038455031a 0xe6c1d1802f0d96 0x1b0434e80e507d2) (w 0x15609b814d0222 0x13202cc03b03b9 0x150c2d886ed0aea 0xebc020880d0a76)) (q (w 0x1060a683ed07d6 0x6d447781f70781 0x25c07e87f10a42 0x160418286850092) (w 0x15dc29985450dda 0x16a42cf85a30036 0x1c366828d0082 0x16401786cb0d56))) (q (q (w 0x1b0434e814d00aa 0xb42b686610086 0xbd200dc1370076 0xe5403840438076) (w 0x19d402182770a1a 0xb407283e90036 0x183c444401b8076 0x96c18281e30aba)) (q (w 0x15d42b485d904be 0x1b0402780eb021a 0x1aaa021c1430d3a 0x1a7401786cb000e) (w 0x1b342558049826e 0x1af2021c69d0086 0x18c0bd8185034a 0x131409b813d0a1a)))))))) (q (q (q (q (q (q (q (w 0x248402186750286 0x6c30c80e50d3a 0xec2b6802d0cc2 0x6c41e83468037) (w 0x49c0418610805b 0x1a840b582ef078a 0xd9425882fd00b6 0x4dc41b843f0a5a)) (q (w 0x1d7c00d802d0956 0x5fc03f402d805a 0x9c18a403b826e 0xdc0e28021015e) (w 0x61406c803b015a 0x9640294027826e 0x9c30d809d021a 0x64441e87730d8a))) (q (q (w 0xbc181843f030a 0x3f201bc13708e6 0xe74292804b0db6 0x6201dc14d0742) (w 0x10429e85a90aae 0x2d405c82d30076 0x10bc05e823911ae 0xbc35f86c5032a)) (q (w 0xa340a6868100ae 0x66002883d026e 0x77a01dc83d0d9d 0xa140a788d703f2) (w 0x125c29b84ed0c36 0xde417682df0052 0x1f7403c818908b2 0x1c35f8045085e)))) (q (q (q (w 0x1400c87730076 0x11cc0178303087e 0x19da00cc137006e 0x10fc4508019107a) (w 0x6441e86628033 0x6600d802d0ada 0x44a014c02706b9 0xa40138611011a)) (q (w 0x42c35082050722 0xacc21f80e507d2 0xc23d40278d32 0x2cc0308495070a) (w 0xa1446b823903f2 0xbb424b849d09da 0x13ec03c818908b2 0x3b434986a1101e))) (q (q (w 0xcc2178057032a 0x12c400282fd004e 0x12ac09b814d087e 0x10fc45083d48007) (w 0x642b680030036 0x64183801b005a 0x6625583028007 0x17e200dc02f0605)) (q (w 0x19a40cd81a70062 0x9e09b85f9003a 0x492014c8730bf1 0x142c09d806d08de) (w 0x129409b8293068e 0xa434e80270d2e 0x8a013c0030d2a 0x142c03e800f06aa))))) (q (q (q (q (w 0x4dc00180110bfa 0xa609b811c8023 0x622016c1370255 0x4dc0c54031826e) (w 0xee09b8266806f 0x68a020c1370319 0x4dc0db4043826e 0x12e09b808e808b)) (q (w 0x2ea026c137037d 0x4dc08c404f826e 0x15609b821c80a7 0x36202cc137044d) (w 0x4dc117405b826e 0x17e09b814a80bb 0x982030c13704a5 0x4dc1344063826e))) (q (q (w 0x1be09b826a80d3 0x9ba038c13702ad 0x4dc0e94079826e 0x1fe09b822280f7) (w 0x22a040c137013d 0x4dc1654083826e 0x22e09b8098810b 0xbe2046c13704e1)) (q (w 0x4dc149408f826e 0x25e09b81d88123 0x61201cc1370071 0x4dc00e4099826e) (w 0x2e09b800a803b 0x1ca04ec13701a9 0x4dc07b4073826e 0x28e09b80c6813f)))) (q (q (q (w 0x1a011c1370045 0x4dc0734007826e 0x460088346814b 0x4e40b683610681) (w 0x104a053c3890a16 0x10bc05385eb03fe 0x65414682a5094e 0x9c01780e90272)) (q (w 0x45c00883470006 0xd1c00e80e90272 0xf22008c027005e 0x442fe8175113a) (w 0x4601383470006 0x3a409c800703e5 0x4c302401d805e 0xc00e85fd02ea))) (q (q (w 0x12ac0088027068e 0x141524011804e 0x4401380030d62 0x22c237806c800b) (w 0x227414d80138122 0x115428581bd0276 0x9c2558347005e 0xd9a002c0050022)) (q (w 0x20f407940118006 0x4435a80030d2a 0xd5401140118006 0x1a7c285807d025a) (w 0x3c1aa8038803b 0x264285807d02fa 0x1e64365402380ce 0x8e008889d0046)))))) (q (q (q (q (q (w 0x8c008889d08a5 0x1fa41b5853a8047 0x1b2c0348921004a 0x39444e81a70d3a) (w 0x21c34b4025851a 0x9e01284a70d3e 0x1154285813b0025 0x9401386bd0d96)) (q (w 0xe7c0cc4013913a 0x5dc0cd8069124a 0x1b32012c0e5001a 0x227400980250092) (w 0x4401184a50027 0x4c44e81dd000a 0x4e00280110046 0x5e3cc80170379))) (q (q (w 0xbf2011c0130022 0x6f4000801d0066 0x14440c84001859e 0x8c00081dd003b) (w 0x9600280110026 0x1425580330d25 0x8c00080250242 0x600280110026)) (q (w 0x129400184a70195 0x82c26240138002 0x4c34e80010cea 0x6aa009c011113a) (w 0xcc3554023803a 0x5c084802308fa 0x1400880010026 0x8e193866e800b)))) (q (q (q (w 0xbf4011820b062d 0x40098017000a 0x65c03d40018022 0xfda002c54d0a4e) (w 0x432e8659113a 0xfe406240038006 0x600086590006 0xe167801b04ed)) (q (w 0x43a008c19b0d39 0x4e033805300ea 0x1cc04c802d0d3e 0x4c36540178002) (w 0x40398099005a 0x92406f804a8027 0x13ec03a804700da 0x4c07f84b7021e))) (q (q (w 0x264042802d094e 0x4e00b800100e6 0x5c00984a70005 0x11c06f81308007) (w 0x214252869d106e 0xd40478111039a 0x1cc04f809900ce 0x4e26582b30002)) (q (w 0xa142c980b30095 0x1a841ae83c5020e 0x1a7400e88370d2a 0x4440098693094a) (w 0x2640338035011e 0x40058073013e 0x4e00184ab0006 0x1940278075007d))))) (q (q (q (q (w 0x1cc04c866900ce 0xa009c0130002 0x4c2001c0130956 0x27402980450062) (w 0x41b8806f01a2 0xb42bc80288027 0x5e2fc80010006 0xc40c9818f0fbd)) (q (w 0xc216802d02f6 0x6e00080850d2e 0x5c02080ef0c21 0x12cc2e585570036) (w 0x2c34a80130bf2 0x1a8411883710342 0x1a5c001842d000e 0x17a00bc001010a))) (q (q (w 0xe2404e81690cce 0xb403780d10146 0x142c09d800106e2 0x6e417f88e28037) (w 0x140bd81730afa 0x161401481fb057a 0x2542bb85570dda 0x170c2e480930136)) (q (w 0x15c09180b10b96 0xdc40d0800b005a 0x1c350867b0462 0x21434b8003085a) (w 0x17e403486110002 0x162002c0170036 0x4002805301be 0x20f434e40058d3e)))) (q (q (q (w 0x60a002c69f000a 0x41200bc0050996 0x37c03f804b050a 0x20dc44e86a10d2a) (w 0x8c41b881a10016 0x1404286970cf6 0x5c20a800300ae 0x5e25380058002)) (q (w 0x8402887ef00d9 0x54200ec02d00b6 0xd7c1dc806b1026 0x11540048155014a) (w 0x1fa2004c00101be 0x1a2449086190206 0x17aa011c60100ae 0xc0fc81ff0012))) (q (q (w 0x24c04181928013 0xb439f813f031e 0x1af421780570016 0x960018001010a) (w 0x20c01480370039 0x15542a187e90126 0xa143f5818f0832 0x8c0208009004a)) (q (w 0xc0168395085e 0x8c41b881a10016 0x1ad400080850d7a 0x1436580130c02) (w 0x1c3664009802e 0x1e00480170d96 0x46a004c15d0079 0x1e6c007849906aa))))))) (q (q (q (q (q (w 0x3e22a850b0c92 0x22009c8d50f9d 0x3c2f5804302c6 0xc04281f903fe) (w 0x4a004c00101be 0x10c041805f002a 0x63c0bd81930392 0xd8c004841911b6)) (q (w 0x18043f4842f0a82 0x115400d89210276 0x1af436580690a16 0x2c042802d002e) (w 0xc00380050002 0x572002c0050956 0x1a3400087c300c2 0x13404680590152))) (q (q (w 0xc04280df0096 0x1f0a002c001000a 0x1640ae80a900c2 0x1e026804b011a) (w 0x4001808501be 0x3e002820e8013 0x40018085000d 0x1a4c00c800e800f)) (q (w 0xac18d4005800a 0x3e37683c5067e 0x208402f80770259 0x4e285813b0002) (w 0x1c401880430089 0x3c34a815f0026 0x15dc2d281fb057a 0x12cc2e585c30b92)))) (q (q (q (w 0x1400580790c22 0x1a5c001842d0d32 0x1e6400080cd010a 0x40bc85f90022) (w 0x3e0028445103a 0x1a5c216867b003d 0x2c002869d010a 0x1114001800f0002)) (q (w 0xd742c9400f800a 0x1a5401083c500c6 0x144405980dd01ae 0x7543e08007118e) (w 0x2c016823101ea 0x224000800f000a 0x1743cc4005800a 0x12c0708021006e))) (q (q (w 0x1a74040809701b6 0x401686690d26 0xec2624007800a 0x20402580e100aa) (w 0x425386750d56 0xc42003c007000a 0xdbc34a400b800a 0x3411d800b0142)) (q (w 0x1a5c21684b30b86 0x1c0018001010a 0x600384ff094e 0x19ac000868d0011) (w 0x143348089000a 0xc23e80008007 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h58 h59 h64 h79 h92 h100 h106 h114 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613854 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1213,(R (R u114 Z2588 114) u122 122),Z3937⟩,⟨Z404,Z1546,(R u120 Z2889 120),Z4084⟩,⟨(R Z615 u92 92),(R u36 Z1830 36),(R u120 Z3298 120),(R Z615 u92 92)⟩,⟨(R u114 Z922 114),(R Z2220 u123 123),Z3654,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1277 121),(R Z2642 u123 123),Z3988⟩,⟨Z475,Z1588,(R u121 Z2944 121),(R Z4123 u106 106)⟩,⟨Z722,(R u37 Z1907 37),Z3321,Z722⟩,⟨Z971,Z2340,Z3759,Z971⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1391 u92 92) u123 123),(R u120 (R u114 Z2686 114) 120),Z4028⟩,⟨Z532,Z1636,(R u121 Z3137 121),Z4156⟩,⟨Z789,(R u101 Z1988 101),Z3436,Z789⟩,⟨(R Z1037 u92 92),Z2385,Z3854,(R Z1037 u92 92)⟩⟩,⟨⟨Z184,Z1515,(R u114 Z2797 114),Z4062⟩,⟨Z558,(R u36 Z1723 36),(R (R (R Z3233 u59 59) u61 61) u64 64),Z558⟩,⟨(R u79 Z811 79),(R u120 Z2057 120),Z3524,(R u79 Z811 79)⟩,⟨Z1129,(R u79 Z2426 79),Z3899,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u120 Z1218 120),(R (R u114 Z2593 114) u122 122),Z3943⟩,⟨(R u65 Z437 65),Z1557,(R u120 Z2903 120),Z4097⟩,⟨(R u79 Z647 79),(R u37 (R Z1888 u5 5) 37),Z3303,(R u79 Z647 79)⟩,⟨(R u114 Z927 114),Z2256,Z3668,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1337 u92 92) u122 122),Z2647,Z3998⟩,⟨Z491,(R u79 Z1596 79),(R u58 (R u57 Z2950 57) 58),Z4128⟩,⟨(R u79 Z757 79),(R u101 Z1933 101),Z3328,(R u79 Z757 79)⟩,⟨Z981,Z2344,Z3764,Z981⟩⟩,⟨⟨Z149,(R u85 Z1475 85),(R u37 (R u21 Z2716 21) 37),Z4036⟩,⟨Z542,(R Z1654 u92 92),Z3155,Z4160⟩,⟨Z793,(R u101 Z1998 101),Z3488,Z793⟩,⟨(R u85 Z1060 85),Z2394,Z3863,(R u85 Z1060 85)⟩⟩,⟨⟨Z287,Z1530,(R Z2829 u56 56),(R Z4068 u106 106)⟩,⟨Z567,(R (R Z1760 u100 100) u106 106),(R Z3258 u123 123),Z567⟩,⟨Z818,(R u121 Z2109 121),Z3578,Z818⟩,⟨(R u85 Z1157 85),Z2435,Z3909,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1223 120),(R (R Z2615 u49 49) u59 59),(R Z3950 u106 106)⟩,⟨Z455,Z1566,(R u120 Z2909 120),Z4101⟩,⟨Z671,(R u101 Z1892 101),(R u120 Z3307 120),Z671⟩,⟨Z941,(R (R Z2271 u100 100) u106 106),Z3708,Z941⟩⟩,⟨⟨Z88,Z1341,(R u36 Z2667 36),Z4011⟩,⟨(R Z507 u106 106),Z1601,Z3052,Z4134⟩,⟨(R u79 Z767 79),(R u101 Z1938 101),Z3337,(R u79 Z767 79)⟩,⟨Z988,Z2365,Z3789,Z988⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1488 85),(R u101 (R u85 Z2746 85) 101),Z4044⟩,⟨Z546,(R Z1658 u92 92),Z3204,Z546⟩,⟨(R Z799 u15 15),(R u36 Z2022 36),Z3510,(R Z799 u15 15)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u79 Z2415 79),Z3875,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u79 Z335 79),Z1537,(R u120 Z2840 120),Z4073⟩,⟨(R (R Z591 u28 28) u44 44),(R u36 Z1774 36),(R Z3263 u123 123),(R (R Z591 u28 28) u44 44)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2170,Z3614,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1168 85),(R (R Z2461 u44 44) u64 64),Z3921,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1265 121),Z2630,Z3958⟩,⟨Z466,Z1584,(R u121 Z2940 121),(R Z4118 u106 106)⟩,⟨Z714,(R u101 Z1898 101),Z3317,Z714⟩,⟨Z967,(R u101 Z2320 101),Z3722,Z967⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1366 u28 28) u59 59),(R u120 Z2678 120),Z4016⟩,⟨Z520,(R (R Z1629 u28 28) u64 64),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4140⟩,⟨(R u79 Z774 79),(R u37 Z1969 37),Z3424,(R u79 Z774 79)⟩,⟨(R Z1013 u28 28),Z2375,Z3820,(R Z1013 u28 28)⟩⟩,⟨⟨Z172,Z1500,(R u120 (R u114 Z2792 114) 120),(R Z4054 u106 106)⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1698 65) 101),(R Z3209 u122 122),(R u79 Z551 79)⟩,⟨(R u79 Z807 79),(R u120 Z2047 120),Z3517,(R u79 Z807 79)⟩,⟨(R u85 Z1106 85),Z2420,Z3885,(R u85 Z1106 85)⟩⟩,⟨⟨Z383,Z1542,Z2850,Z4078⟩,⟨Z604,Z1811,Z3294,Z604⟩,⟨(R u85 (R u65 Z875 65) 85),Z2198,Z3620,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1182,Z2485,(R Z3929 u106 106),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u120 Z1215 120),(R (R u114 Z2589 114) u122 122),Z3938⟩,⟨Z405,Z1550,(R u120 Z2893 120),Z4085⟩,⟨(R Z616 u92 92),(R (R u36 Z1842 36) u44 44),(R u120 Z3299 120),(R Z616 u92 92)⟩,⟨Z923,(R Z2221 u123 123),Z3656,Z923⟩⟩,⟨⟨(R u65 Z63 65),Z1288,(R Z2644 u123 123),Z3992⟩,⟨Z477,(R u79 Z1591 79),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4124⟩,⟨Z723,(R u37 Z1910 37),Z3322,Z723⟩,⟨Z972,Z2341,Z3760,Z972⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u92 92) u123 123),(R u114 Z2688 114),Z4031⟩,⟨(R Z533 u15 15),Z1647,(R u121 Z3138 121),Z4157⟩,⟨Z790,(R u101 Z1995 101),Z3437,Z790⟩,⟨(R Z1039 u92 92),Z2387,Z3858,(R Z1039 u92 92)⟩⟩,⟨⟨(R Z191 u100 100),Z1516,Z2806,Z4063⟩,⟨Z562,(R u36 Z1727 36),(R (R (R Z3234 u59 59) u61 61) u64 64),Z562⟩,⟨(R u79 Z812 79),(R Z2059 u100 100),Z3572,(R u79 Z812 79)⟩,⟨(R u21 Z1131 21),(R u79 Z2427 79),Z3900,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1219,Z2594,Z3946⟩,⟨(R u65 Z441 65),Z1558,(R u120 Z2906 120),Z4098⟩,⟨(R u79 Z648 79),(R u101 Z1889 101),(R u120 Z3304 120),(R u79 Z648 79)⟩,⟨(R u114 Z929 114),Z2259,Z3670,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1338 u92 92) u122 122),(R u36 Z2655 36),Z4000⟩,⟨Z497,Z1597,(R u58 (R u57 Z2952 57) 58),Z4130⟩,⟨(R u79 Z760 79),(R u101 Z1934 101),Z3331,(R u79 Z760 79)⟩,⟨Z982,Z2345,Z3784,Z982⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),Z4037⟩,⟨(R u79 Z543 79),(R Z1655 u92 92),Z3158,Z4165⟩,⟨Z794,(R u101 Z2000 101),Z3495,Z794⟩,⟨(R u85 Z1061 85),Z2399,Z3864,(R u85 Z1061 85)⟩⟩,⟨⟨Z288,Z1532,(R u120 Z2837 120),Z4069⟩,⟨(R (R Z588 u28 28) u44 44),Z1765,(R Z3259 u123 123),(R (R Z588 u28 28) u44 44)⟩,⟨Z820,(R Z2112 u106 106),Z3579,Z820⟩,⟨(R u85 Z1159 85),(R (R Z2456 u44 44) u64 64),Z3915,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1224 120),(R (R Z2616 u49 49) u59 59),Z3951⟩,⟨Z459,Z1580,(R u120 Z2910 120),(R Z4114 u106 106)⟩,⟨Z683,(R u101 Z1894 101),(R u120 Z3308 120),Z683⟩,⟨Z943,(R (R Z2273 u100 100) u106 106),Z3716,Z943⟩⟩,⟨⟨(R u1 Z103 1),Z1358,(R u120 (R u114 Z2674 114) 120),Z4012⟩,⟨Z512,Z1606,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4135⟩,⟨(R u79 Z771 79),(R u101 Z1939 101),Z3339,(R u79 Z771 79)⟩,⟨Z989,Z2369,Z3791,Z989⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1490 85),(R (R Z2775 u50 50) u56 56),Z4047⟩,⟨Z547,(R u37 (R u1 Z1666 1) 37),(R Z3205 u122 122),Z547⟩,⟨(R u79 Z804 79),(R u36 Z2029 36),Z3512,(R u79 Z804 79)⟩,⟨(R u21 Z1077 21),Z2416,Z3880,(R u21 Z1077 21)⟩⟩,⟨⟨(R u79 Z343 79),Z1538,(R u120 Z2841 120),Z4074⟩,⟨Z595,(R u36 Z1775 36),Z3291,Z595⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3616,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1170 85),Z2462,Z3925,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1268 121),Z2636,Z3959⟩,⟨Z470,(R u79 Z1585 79),(R u121 Z2941 121),(R Z4119 u106 106)⟩,⟨Z718,(R u101 (R Z1904 u69 69) 101),Z3318,Z718⟩,⟨Z968,Z2329,Z3724,Z968⟩⟩,⟨⟨(R u65 Z126 65),Z1378,(R u120 Z2680 120),Z4019⟩,⟨Z521,(R (R Z1631 u28 28) u64 64),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4148⟩,⟨(R u79 Z775 79),(R u37 Z1972 37),Z3432,(R u79 Z775 79)⟩,⟨(R Z1014 u28 28),(R Z2377 u106 106),Z3823,(R Z1014 u28 28)⟩⟩,⟨⟨Z175,Z1503,(R u120 Z2793 120),Z4055⟩,⟨Z554,(R u101 (R u65 Z1703 65) 101),(R Z3210 u122 122),Z554⟩,⟨(R u79 Z808 79),(R u120 Z2051 120),Z3519,(R u79 Z808 79)⟩,⟨(R u85 Z1107 85),(R u79 Z2421 79),Z3886,(R u85 Z1107 85)⟩⟩,⟨⟨Z400,Z1543,Z2851,(R Z4081 u106 106)⟩,⟨Z606,(R Z1812 u100 100),(R u120 Z3295 120),Z606⟩,⟨Z883,Z2205,Z3639,Z883⟩,⟨Z1187,Z2486,Z3930,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1216,(R (R u114 Z2591 114) u122 122),Z3939⟩,⟨(R u1 Z408 1),Z1553,(R u120 Z2900 120),Z4086⟩,⟨(R Z617 u92 92),(R (R u36 Z1843 36) u44 44),(R u120 Z3301 120),(R Z617 u92 92)⟩,⟨(R u114 Z924 114),(R Z2222 u123 123),Z3658,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z64 65),Z1331,(R Z2645 u123 123),(R Z3995 u106 106)⟩,⟨Z480,Z1592,(R u58 (R u57 Z2947 57) 58),Z4126⟩,⟨(R u79 Z754 79),Z1931,Z3325,(R u79 Z754 79)⟩,⟨Z979,Z2342,Z3762,Z979⟩⟩,⟨⟨Z139,(R Z1393 u123 123),(R u120 Z2691 120),Z4032⟩,⟨(R u79 Z539 79),Z1648,(R u121 Z3144 121),Z4158⟩,⟨Z791,(R u101 Z1996 101),Z3439,Z791⟩,⟨(R Z1041 u92 92),Z2388,Z3860,(R Z1041 u92 92)⟩⟩,⟨⟨Z284,Z1525,Z2823,Z4065⟩,⟨Z565,(R Z1737 u50 50),(R (R Z3236 u59 59) u64 64),Z565⟩,⟨(R u79 Z813 79),(R u121 Z2102 121),Z3575,(R u79 Z813 79)⟩,⟨(R u21 Z1133 21),(R u79 Z2428 79),Z3905,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1221 120),Z2601,Z3947⟩,⟨(R u65 Z447 65),Z1560,(R u120 Z2907 120),Z4099⟩,⟨(R u79 Z660 79),(R u101 Z1890 101),(R u120 Z3305 120),(R u79 Z660 79)⟩,⟨Z930,Z2268,Z3672,Z930⟩⟩,⟨⟨(R u65 Z70 65),(R Z1339 u122 122),Z2656,Z4004⟩,⟨Z499,(R u79 Z1598 79),(R u58 (R u57 Z2953 57) 58),Z4131⟩,⟨(R u79 Z761 79),(R u101 Z1936 101),Z3333,(R u79 Z761 79)⟩,⟨Z983,Z2358,Z3786,Z983⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1482 85),(R u101 (R u85 Z2742 85) 101),(R Z4039 u106 106)⟩,⟨(R u79 Z544 79),Z1656,Z3188,Z4166⟩,⟨Z796,Z2011,Z3496,Z796⟩,⟨(R u85 Z1066 85),(R u79 Z2412 79),Z3866,(R u85 Z1066 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1533,(R u120 Z2838 120),Z4070⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1770 36),(R Z3260 u123 123),(R (R Z589 u28 28) u44 44)⟩,⟨Z821,Z2135,Z3602,Z821⟩,⟨(R u85 Z1166 85),(R (R Z2458 u44 44) u64 64),Z3916,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z1226 120),(R (R Z2618 u49 49) u59 59),Z3952⟩,⟨Z460,(R u79 Z1582 79),(R u120 Z2911 120),(R Z4115 u106 106)⟩,⟨Z688,(R u101 Z1895 101),Z3309,Z688⟩,⟨Z945,(R (R Z2275 u100 100) u106 106),Z3719,Z945⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u114 Z2675 114),Z4013⟩,⟨Z515,Z1614,(R (R Z3099 u122 122) u123 123),Z4138⟩,⟨(R u79 Z772 79),(R u37 Z1959 37),Z3341,(R u79 Z772 79)⟩,⟨Z996,Z2370,Z3792,Z996⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1493 85),(R u120 (R u114 Z2790 114) 120),Z4048⟩,⟨Z548,(R u37 (R u1 Z1672 1) 37),(R Z3206 u122 122),Z548⟩,⟨(R u79 Z805 79),(R u120 Z2045 120),Z3514,(R u79 Z805 79)⟩,⟨(R u85 Z1103 85),(R u79 Z2417 79),Z3881,(R u85 Z1103 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1539,(R u120 Z2842 120),Z4076⟩,⟨Z598,Z1808,(R u120 Z3292 120),Z598⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3618,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1171 85),Z2467,Z3926,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1271 121),Z2639,Z3960⟩,⟨Z472,Z1586,(R u121 Z2942 121),(R Z4121 u106 106)⟩,⟨Z719,Z1905,Z3319,Z719⟩,⟨Z969,Z2330,Z3756,Z969⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1389 u92 92) u123 123),Z2682,Z4020⟩,⟨Z522,(R (R Z1632 u28 28) u64 64),(R (R Z3104 u92 92) u122 122),Z4151⟩,⟨(R u79 Z776 79),(R u101 Z1985 101),Z3433,(R u79 Z776 79)⟩,⟨(R Z1015 u28 28),Z2382,Z3824,(R Z1015 u28 28)⟩⟩,⟨⟨Z178,Z1504,(R u120 Z2794 120),Z4056⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1704 65) 101),Z3211,(R u79 Z555 79)⟩,⟨(R u79 Z809 79),Z2052,Z3521,(R u79 Z809 79)⟩,⟨(R u85 Z1111 85),(R u79 Z2424 79),Z3895,(R u85 Z1111 85)⟩⟩,⟨⟨Z401,Z1544,Z2858,(R Z4082 u106 106)⟩,⟨(R Z612 u92 92),(R Z1813 u100 100),Z3296,(R Z612 u92 92)⟩,⟨(R Z908 u50 50),(R Z2217 u123 123),Z3641,(R Z908 u50 50)⟩,⟨Z1193,Z2487,Z3931,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z1217 120),(R (R u114 Z2592 114) u122 122),Z3942⟩,⟨(R u65 Z434 65),Z1554,(R u120 Z2902 120),Z4089⟩,⟨(R u79 Z645 79),(R (R u36 Z1844 36) u44 44),Z3302,(R u79 Z645 79)⟩,⟨Z926,Z2255,Z3665,Z926⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1336 u92 92) u122 122),(R Z2646 u123 123),(R Z3996 u106 106)⟩,⟨Z488,(R u79 Z1595 79),(R u58 (R u57 Z2949 57) 58),Z4127⟩,⟨(R u79 Z756 79),(R u101 Z1932 101),Z3327,(R u79 Z756 79)⟩,⟨Z980,Z2343,Z3763,Z980⟩⟩,⟨⟨Z141,(R u21 Z1449 21),(R u37 (R u21 Z2710 21) 37),Z4033⟩,⟨Z541,(R Z1653 u92 92),(R u121 Z3150 121),Z4159⟩,⟨Z792,(R u101 Z1997 101),Z3471,Z792⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2390,Z3861,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z285,Z1527,Z2824,Z4066⟩,⟨Z566,(R u114 Z1757 114),Z3239,Z566⟩,⟨Z814,(R u121 Z2106 121),Z3577,Z814⟩,⟨(R u85 Z1156 85),Z2429,(R Z3907 u106 106),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1222,Z2613,Z3948⟩,⟨(R u65 Z450 65),Z1562,(R u120 Z2908 120),Z4100⟩,⟨(R Z669 u69 69),(R u101 Z1891 101),Z3306,(R Z669 u69 69)⟩,⟨Z936,(R (R Z2270 u100 100) u106 106),Z3707,Z936⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1340 u92 92) u122 122),(R u36 Z2657 36),Z4008⟩,⟨Z502,(R u79 Z1599 79),(R u58 (R u57 Z2956 57) 58),Z4132⟩,⟨(R u79 Z765 79),(R u101 Z1937 101),Z3335,(R u79 Z765 79)⟩,⟨Z985,Z2359,Z3787,Z985⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1487 85),(R u101 (R u85 Z2745 85) 101),Z4040⟩,⟨(R u79 Z545 79),(R Z1657 u92 92),Z3200,Z4167⟩,⟨Z797,(R u36 Z2016 36),Z3508,Z797⟩,⟨(R u85 Z1069 85),Z2413,Z3868,(R u85 Z1069 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1536,(R u120 Z2839 120),Z4072⟩,⟨(R (R Z590 u28 28) u44 44),(R u36 Z1773 36),(R Z3262 u123 123),(R (R Z590 u28 28) u44 44)⟩,⟨Z822,(R (R Z2139 u41 41) u44 44),Z3613,Z822⟩,⟨(R u85 Z1167 85),(R (R Z2460 u44 44) u64 64),Z3918,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1227 120),(R Z2619 u59 59),Z3955⟩,⟨Z463,Z1583,(R u121 Z2939 121),(R Z4117 u106 106)⟩,⟨Z710,(R u101 Z1896 101),(R u120 Z3310 120),Z710⟩,⟨Z946,(R u101 Z2304 101),Z3721,Z946⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u114 Z2677 114),Z4014⟩,⟨Z516,(R (R Z1628 u28 28) u64 64),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4139⟩,⟨(R u79 Z773 79),(R u37 Z1961 37),Z3412,(R u79 Z773 79)⟩,⟨(R Z1011 u28 28),Z2371,Z3810,(R Z1011 u28 28)⟩⟩,⟨⟨(R u36 Z161 36),Z1496,(R u120 (R u114 Z2791 114) 120),Z4051⟩,⟨(R u79 Z550 79),(R u101 (R u65 Z1692 65) 101),(R Z3207 u122 122),(R u79 Z550 79)⟩,⟨(R u79 Z806 79),Z2046,Z3515,(R u79 Z806 79)⟩,⟨(R u85 Z1104 85),(R u79 Z2418 79),Z3883,(R u85 Z1104 85)⟩⟩,⟨⟨(R u79 Z346 79),Z1541,Z2849,Z4077⟩,⟨Z600,Z1810,Z3293,Z600⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3619,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1180,Z2484,Z3927,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1274 121),(R Z2641 u123 123),Z3984⟩,⟨Z474,(R u79 Z1587 79),(R u121 Z2943 121),(R Z4122 u106 106)⟩,⟨Z721,(R u37 Z1906 37),Z3320,Z721⟩,⟨Z970,Z2333,Z3758,Z970⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1390 u92 92) u123 123),(R u120 (R u114 Z2684 114) 120),(R Z4023 u106 106)⟩,⟨Z528,Z1634,(R u121 Z3132 121),Z4152⟩,⟨Z777,(R u101 Z1986 101),Z3434,Z777⟩,⟨(R Z1036 u92 92),Z2383,Z3830,(R Z1036 u92 92)⟩⟩,⟨⟨Z181,Z1514,(R u114 Z2796 114),Z4059⟩,⟨(R u79 Z557 79),Z1712,(R (R (R Z3232 u59 59) u61 61) u64 64),(R u79 Z557 79)⟩,⟨(R u79 Z810 79),(R u120 Z2053 120),Z3522,(R u79 Z810 79)⟩,⟨Z1128,Z2425,Z3896,Z1128⟩⟩,⟨⟨Z403,Z1545,(R u120 Z2887 120),Z4083⟩,⟨(R Z614 u92 92),(R Z1814 u100 100),Z3297,(R Z614 u92 92)⟩,⟨Z920,(R Z2219 u123 123),Z3652,Z920⟩,⟨Z1199,(R u121 (R u114 Z2516 114) 121),Z3934,Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

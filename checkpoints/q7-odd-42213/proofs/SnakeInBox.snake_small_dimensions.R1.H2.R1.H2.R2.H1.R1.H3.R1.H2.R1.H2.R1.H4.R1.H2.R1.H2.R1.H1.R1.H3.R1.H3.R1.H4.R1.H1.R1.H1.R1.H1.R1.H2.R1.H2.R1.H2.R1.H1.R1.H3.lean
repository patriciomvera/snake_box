import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2712816 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (lf 8265006124671624773784) (lf 9371810785588483047582) (lf 136904835899561)) (node (node (lf 92919001325701) (lf 10604077086) (lf 92919001325701) (lf 92919001325701)) (lf 8560118005452542083208) (lf 1053962173398220994) (lf 2039993)) (node (node (lf 86321931657349) (lf 12885778496) (lf 86321931657349) (lf 86321931657349)) (lf 11879686289) (lf 1540282755446259734) (lf 3522833)) (node (lf 87421711769747) (lf 12819325083) (lf 140202699612319) (lf 3342661))) (node (node (node (lf 4630683653) (lf 136349106503696) (lf 4630683653) (lf 4630683653)) (lf 125905424130181) (lf 1630403) (lf 16980484269)) (node (node (lf 1171471) (lf 16643981347) (lf 1171471) (lf 1171471)) (lf 4094009381) (lf 1695823) (lf 2089087)) (node (node (lf 30238650343447) (lf 1925315) (lf 30238650343447) (lf 30238650343447)) (lf 99517816152213) (lf 6241869851) (lf 3522845)) (node (lf 10478164998020038606868) (lf 106115557187765) (lf 15504023779) (lf 3473751))) (node (node (node (lf 1543626759) (lf 10201423896) (lf 1543626759) (lf 1543626759)) (lf 56628540137479) (lf 5839052807) (lf 140203773452495)) (node (node (lf 6493974569610265067656) (lf 139649252048936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468967) (lf 16040845519) (lf 2089153)) (node (node (lf 118208171548823) (lf 126458870415456) (lf 118208171548823) (lf 118208171548823)) (lf 101717107859607) (lf 12839492372788972978204) (lf 3522857)) (node (lf 8117414157133615890572) (lf 9298023808194401632412) (lf 1612349146718330950) (lf 3359079))) (node (node (node (lf 22541666164743) (lf 126454307012636) (lf 22541666164743) (lf 22541666164743)) (lf 1035927981531652230) (lf 1477224662940811272) (lf 2056403)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (lf 35737416605737) (lf 14698602707) (lf 3252619)) (node (node (lf 1261021641035644936) (lf 139653412798566) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288703145) (lf 53332690034719) (lf 3359031)) (node (lf 8191210140627843072142) (lf 106115691405495) (lf 8121032807) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 92368640737296) (lf 1597573) (lf 1597573)) (lf 1351717) (lf 175926223028284) (lf 893035)) (node (node (lf 756688309476966532) (lf 139648580960286) (lf 756688309476966532) (lf 756688309476966532)) (lf 10994736881380318609442) (lf 7315529805) (lf 17114816731)) (node (node (lf 10268876933) (lf 139650862661696) (lf 10268876933) (lf 10268876933)) (lf 12953460881) (lf 999917328870719638) (lf 3277079)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 140202699514015) (lf 3457353))) (node (node (node (lf 11074084997) (lf 86871619387416) (lf 11074084997) (lf 11074084997)) (lf 125906229436549) (lf 6778626117) (lf 1957999)) (node (node (lf 96216999387271) (lf 100066832859176) (lf 96216999387271) (lf 96216999387271)) (lf 11611185293) (lf 5436465167) (lf 210015244501054)) (node (node (lf 47832447000599) (lf 16913031292) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571364) (lf 14967070875) (lf 3178789)) (node (lf 103914654638235) (lf 139100906021021) (lf 125909316706469) (lf 3178845))) (node (node (node (lf 9597689991) (lf 139648178307096) (lf 9597689991) (lf 9597689991)) (lf 100617059377319) (lf 127008023109831) (lf 9372022478413690945710)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819243183) (lf 6510223439) (lf 2072769)) (node (node (lf 100615985488019) (lf 138553498501216) (lf 100615985488019) (lf 100615985488019)) (lf 855785096552530070) (lf 139103053766813) (lf 3260715)) (node (lf 10551960982613777399830) (lf 69823350956091) (lf 128108608413863) (lf 3342697))) (node (node (node (lf 22541666164741) (lf 139648446742556) (lf 22541666164741) (lf 22541666164741)) (lf 10920688686960707141640) (lf 647245) (lf 1728691)) (node (node (lf 29138736029715) (lf 126456051843126) (lf 29138736029715) (lf 29138736029715)) (lf 11215908654132681342992) (lf 1728661) (lf 3326211)) (node (node (lf 153933305774088) (lf 16913358972) (lf 153933305774088) (lf 153933305774088)) (lf 136901614280873) (lf 69825498701903) (lf 3277117)) (node (lf 106113677910173) (lf 140200686117047) (lf 66527500738601) (lf 3506553)))) (node (node (node (node (lf 106662426886276) (lf 9664225296) (lf 106662426886276) (lf 106662426886276)) (lf 55528894308389) (lf 106115691421857) (lf 1925347)) (node (node (lf 86321394720901) (lf 12885426211) (lf 86321394720901) (lf 86321394720901)) (lf 1925295) (lf 14027432133) (lf 2072701)) (node (node (lf 12147990677) (lf 15033983072) (lf 12147990677) (lf 12147990677)) (lf 12550856883) (lf 16711950551) (lf 3424537)) (node (lf 981886983952621714) (lf 68723839311931) (lf 53332690051153) (lf 3195211))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 1026919682631049348) (lf 15369609413) (lf 13503516619794991923246)) (node (node (lf 96217938911367) (lf 117659019165736) (lf 96217938911367) (lf 96217938911367)) (lf 15906218125) (lf 7449862223) (lf 1148555359906676926)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 846777897163456660) (lf 1810525) (lf 3227943)) (node (lf 88521223348365) (lf 106115557073053) (lf 1062977070778040484) (lf 3211615))) (node (node (node (lf 10134610055) (lf 98966515908636) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 1035945575865442498) (lf 1958065)) (node (node (lf 1812111379) (lf 126455917625396) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 14027448465) (lf 16711950529)) (node (node (lf 118208171532423) (lf 15772450916) (lf 118208171532423) (lf 118208171532423)) (lf 106115288719541) (lf 16980353229) (lf 3211569)) (node (lf 105014032031887) (lf 35738356146207) (lf 1071984270166999206) (lf 3211631))) (node (node (node (lf 1677860873) (lf 100066161770526) (lf 1677860873) (lf 1677860873)) (lf 10920940892388331913224) (lf 1679555) (lf 991285)) (node (node (lf 10182728842672787832836) (lf 138550679928886) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 106114751783057) (lf 14832672917) (lf 3514795)) (node (node (lf 12416393367) (lf 139654620758136) (lf 12416393367) (lf 12416393367)) (lf 9150449853405299277976) (lf 69825364418639) (lf 3440961)) (node (lf 123705863954585) (lf 140200551866527) (lf 15638257893) (lf 3375485)))) (node (node (node (node (lf 2483101701) (lf 125353990062096) (lf 2483101701) (lf 2483101701)) (lf 95119098552453) (lf 1597507) (lf 16980484325)) (node (node (lf 112711552868493) (lf 15033172003) (lf 112711552868493) (lf 112711552868493)) (lf 3288703013) (lf 13758931085) (lf 16980484285)) (node (node (lf 17044108140563) (lf 15436636262) (lf 17044108140563) (lf 17044108140563)) (lf 33538661720085) (lf 2039961) (lf 3326235)) (node (lf 51131384569877) (lf 35738221912093) (lf 193520556802128) (lf 3342667))) (node (node (node (lf 1006706695) (lf 117657945423896) (lf 1006706695) (lf 1006706695)) (lf 30239321546759) (lf 1630279) (lf 16040911023)) (node (node (lf 44533509398537) (lf 11275165736) (lf 44533509398537) (lf 44533509398537)) (lf 4228259887) (lf 14027448463) (lf 17114833089)) (node (node (lf 100615582834835) (lf 136353804124246) (lf 100615582834835) (lf 100615582834835)) (lf 170428463505430) (lf 68725987057741) (lf 3408169)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 1892455) (lf 3440993))) (node (node (node (lf 13355901063) (lf 13087506460) (lf 13355901063) (lf 13355901063)) (lf 127005338427527) (lf 7047094343) (lf 1908945)) (node (node (lf 14161191059) (lf 138550545711156) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715618958) (lf 15101206673) (lf 3187075)) (node (node (lf 7896026202252887867526) (lf 15435915366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115288719529) (lf 9298167940976811278492) (lf 3375413)) (node (lf 7010483411371519295630) (lf 69823216705567) (lf 1908841) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 117658348077086) (lf 92918464454791) (lf 92918464454791)) (lf 128104984289445) (lf 1794255) (lf 1675407239156629556)) (node (node (lf 10268876947) (lf 117660629778496) (lf 10268876947) (lf 10268876947)) (lf 97318390276241) (lf 188022797295686) (lf 3293455)) (node (lf 6789122479188201341064) (lf 12819341499) (lf 140202833862871) (lf 3547567)) (node (lf 106113677893785) (lf 140200551768223) (lf 15638257833) (lf 3359103))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 85771570872336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671490523280) (lf 9371806279240076607646) (lf 16712016041)) (node (node (lf 92919001391241) (lf 15771877406) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 1679437) (lf 17114833147)) (node (node (lf 99516339658901) (lf 15772155968) (lf 99516339658901) (lf 99516339658901)) (lf 106114751733905) (lf 14967038151) (lf 3178773)) (node (lf 102815008792731) (lf 16845889723) (lf 140202699579599) (lf 3227975))) (node (node (node (lf 4630814725) (lf 138548129792016) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 1728707) (lf 139104127590573)) (node (node (lf 9961593105863934074886) (lf 16912449571) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686309) (lf 5436465223) (lf 69826438225983)) (node (node (lf 47830836387863) (lf 16643981379) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 1558297154291458074) (lf 3359007)) (node (lf 10478164998020038606860) (lf 106115557187741) (lf 1053968771944571074) (lf 3490135))) (node (node (node (lf 2617434119) (lf 15771828248) (lf 2617434119) (lf 2617434119)) (lf 88858040197222780681601030) (lf 6912794631) (lf 140203773452463)) (node (node (lf 7674566190327676371080) (lf 100067638165556) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243471) (lf 16040714383) (lf 2072825)) (node (node (lf 100615582834823) (lf 15033262176) (lf 100615582834823) (lf 100615582834823)) (lf 105015642841255) (lf 15101305051) (lf 3162411)) (node (lf 1302559) (lf 1564735) (lf 1612349146718330918) (lf 3424615))) (node (node (node (lf 1677795335) (lf 15771861020) (lf 1677795335) (lf 1677795335)) (lf 1384489) (lf 1477237857080344584) (lf 2056371)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 14430134419) (lf 3260675)) (node (node (lf 153933305790484) (lf 16643981419) (lf 153933305790484) (lf 153933305790484)) (lf 106115288703129) (lf 53332690001999) (lf 3424567)) (node (lf 8191210140077751713934) (lf 106115691405471) (lf 66527500754985) (lf 3424633)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (lf 29140078370853) (lf 1441187619047702576) (lf 909419)) (node (node (lf 756688309946753158) (lf 11274616867) (lf 756688309946753158) (lf 756688309946753158)) (lf 1433773) (lf 5436448781) (lf 17114816699)) (node (node (lf 12147957909) (lf 14362001475) (lf 12147957909) (lf 12147957909)) (lf 12282405043) (lf 1843415) (lf 3293463)) (node (lf 120407194820755) (lf 1548349) (lf 9371954918371161194702) (lf 3490121))) (node (node (node (lf 13221568645) (lf 10200834072) (lf 13221568645) (lf 13221568645)) (lf 810742502202318980) (lf 5167947781) (lf 69826438291535)) (node (node (lf 96217938927759) (lf 105564391079976) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 6375989319) (lf 1720444884026638398)) (node (node (lf 47830836371475) (lf 17046683715) (lf 47830836371475) (lf 47830836371475)) (lf 846777897163571348) (lf 14698569883) (lf 3309861)) (node (lf 121506840682651) (lf 106115557138605) (lf 128108474179749) (lf 3277149))) (node (node (node (lf 10134560903) (lf 86871887822876) (lf 10134560903) (lf 10134560903)) (lf 96218610196615) (lf 118211393151111) (lf 1958125)) (node (node (lf 7674638256168252833928) (lf 117659824472116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 6510223437) (lf 16980385985)) (node (node (lf 118208171532435) (lf 139653010145376) (lf 118208171532435) (lf 118208171532435)) (lf 828762948696850582) (lf 15101305037) (lf 3309867)) (node (lf 10551960982613777399822) (lf 35738356211759) (lf 127008828350631) (lf 3178861))) (node (node (node (lf 1677795333) (lf 10603487262) (lf 1677795333) (lf 1677795333)) (lf 10920940892388331929636) (lf 745551) (lf 137454121795762)) (node (node (lf 15944596496389) (lf 12214689846) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783081) (lf 1810629) (lf 3350935)) (node (node (lf 10268893333) (lf 17046683755) (lf 10268893333) (lf 10268893333)) (lf 136901614182553) (lf 53332689936415) (lf 3350935)) (node (lf 123705863954589) (lf 106115691307167) (lf 7047258153) (lf 3539321)))) (node (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (lf 55528088969221) (lf 106115557105825) (lf 2056427)) (node (node (lf 112709673787525) (lf 548899) (lf 112709673787525) (lf 112709673787525)) (lf 1925307) (lf 14832771277) (lf 1711436585126035516)) (node (node (lf 12147925125) (lf 15301640259) (lf 12147925125) (lf 12147925125)) (lf 12282388627) (lf 16711868569) (lf 3473689)) (node (lf 1286173) (lf 35738221977645) (lf 1585320401457348688) (lf 3244363))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (lf 1368103) (lf 13758931077) (lf 13503584176538449985582)) (node (node (lf 113811198828687) (lf 123156577386536) (lf 113811198828687) (lf 113811198828687)) (lf 8707709976289488437388) (lf 14027448519) (lf 17114833145)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 68725987057755) (lf 3309863)) (node (lf 121508719763613) (lf 139101174472861) (lf 1044961022799544484) (lf 3318163))) (node (node (node (lf 11208351879) (lf 100066027552796) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 963883583311200390) (lf 1941737)) (node (node (lf 1812127763) (lf 12080472116) (lf 1812127763) (lf 1812127763)) (lf 12819226767) (lf 15101206733) (lf 1843393)) (node (node (lf 118209782210711) (lf 136354743648356) (lf 118209782210711) (lf 118209782210711)) (lf 101717107974313) (lf 14832738461) (lf 3244337)) (node (lf 122606218076303) (lf 69823350956079) (lf 1044962122311188646) (lf 3244399))) (node (node (node (lf 2751602697) (lf 105563719991326) (lf 2751602697) (lf 2751602697)) (lf 97318121824421) (lf 1794253) (lf 1024101)) (node (node (lf 10182836931262867980292) (lf 139650191573046) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12953460911) (lf 120960373522580) (lf 3547567)) (node (node (lf 10805780617) (lf 139654889193596) (lf 10805780617) (lf 10805780617)) (lf 1531963) (lf 69825364418591) (lf 3473729)) (node (lf 106113677910161) (lf 105015642808479) (lf 136904835916005) (lf 3391869)))) (node (node (node (node (lf 4630585349) (lf 126453501706256) (lf 4630585349) (lf 4630585349)) (lf 125905692598437) (lf 565315) (lf 15906676941)) (node (node (lf 112710479093893) (lf 15301640227) (lf 112710479093893) (lf 112710479093893)) (lf 4094042157) (lf 14832738445) (lf 16980353213)) (node (node (lf 30238247673875) (lf 876611) (lf 30238247673875) (lf 30238247673875)) (lf 1387141674136010772) (lf 136354475983000) (lf 3375389)) (node (lf 51131384569869) (lf 68723839311917) (lf 1843423) (lf 3178833))) (node (node (node (lf 1543577607) (lf 123155503644696) (lf 1543577607) (lf 1543577607)) (lf 56628540153895) (lf 5839118407) (lf 17114718415)) (node (node (lf 10035244958226898321416) (lf 15771959336) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3288719375) (lf 14966972615) (lf 2089209)) (node (node (lf 118207768879251) (lf 138552827412566) (lf 118207768879251) (lf 118207768879251)) (lf 170427993604118) (lf 53332555702301) (lf 3424553)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 61029942616103) (lf 3490145))) (node (node (node (lf 13356032135) (lf 117658213859356) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 5436399625) (lf 1908913)) (node (node (lf 10403111059) (lf 139650057355316) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1761491) (lf 3195139)) (node (node (lf 7896026205551422750854) (lf 15772467302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107875993) (lf 1826911) (lf 3391797)) (node (lf 8191075032088930599054) (lf 69823216672815) (lf 66527500755045) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 123155906297886) (lf 92919001325703) (lf 92919001325703)) (lf 6789194545579406164104) (lf 1925327) (lf 2039929)) (node (node (lf 99516339626131) (lf 123158187999296) (lf 99516339626131) (lf 99516339626131)) (lf 11879686313) (lf 188022797295638) (lf 3326223)) (node (lf 1269787) (lf 12685107379) (lf 123710025097375) (lf 3178821)) (node (lf 123705863938201) (lf 9371810785588751548590) (lf 136904835915945) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 86871082516496) (lf 1106053) (lf 1106053)) (lf 303139) (lf 1581121) (lf 1117020816129425576)) (node (node (lf 684626317392527492) (lf 136350046027806) (lf 684626317392527492) (lf 684626317392527492)) (lf 8560118009301034107016) (lf 5436448837) (lf 16980599003)) (node (node (lf 10537345173) (lf 136352327729216) (lf 10537345173) (lf 10537345173)) (lf 12953460905) (lf 14967038103) (lf 3227925)) (node (lf 120407194837147) (lf 12550824091) (lf 122609976598687) (lf 3375433))) (node (node (node (lf 9463472261) (lf 139647641436176) (lf 9463472261) (lf 9463472261)) (lf 125906229502117) (lf 1859779) (lf 130307497500845)) (node (node (lf 9961593105864873598982) (lf 17046683683) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12685025453) (lf 6376005711) (lf 210015244632158)) (node (node (lf 30238247673863) (lf 16644595832) (lf 30238247673863) (lf 30238247673863)) (lf 101716973625493) (lf 16846135515) (lf 3490079)) (node (lf 10478164998020038557708) (lf 103916399665309) (lf 1876069) (lf 3539287))) (node (node (node (lf 4764917767) (lf 136349643374616) (lf 4764917767) (lf 4764917767)) (lf 88859811084653856798556166) (lf 56630687883271) (lf 131407143362735)) (node (node (lf 7674638247921714299016) (lf 105565196386356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449600047) (lf 8781650092566125265038) (lf 16980582593)) (node (node (lf 118207768879239) (lf 15772418144) (lf 118207768879239) (lf 118207768879239)) (lf 105015642742935) (lf 16980353243) (lf 3195179)) (node (lf 52228882882575) (lf 35738356244535) (lf 1612345848116068390) (lf 3457383))) (node (node (node (lf 2751537159) (lf 136349911810076) (lf 2751537159) (lf 2751537159)) (lf 26940786663433) (lf 1477237857751449608) (lf 1859795)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 14698569875) (lf 3293443)) (node (node (lf 1261021641035644936) (lf 16644923512) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136902151184565) (lf 69825498701911) (lf 3506487)) (node (lf 88521357631641) (lf 106115691372719) (lf 7047274537) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (lf 24741763391493) (lf 175926223028272) (lf 1941739)) (node (node (lf 756688309946753156) (lf 12080021539) (lf 756688309946753156) (lf 756688309946753156)) (lf 1532077) (lf 6241755205) (lf 16846119099)) (node (node (lf 99516339626117) (lf 14362894422) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 2040023) (lf 3375385)) (node (lf 120409073901723) (lf 35738222026805) (lf 9371954918371161129118) (lf 3539273))) (node (node (node (lf 11074117765) (lf 92369177608216) (lf 11074117765) (lf 11074117765)) (lf 1026915284316102788) (lf 6778560517) (lf 69826438291503)) (node (node (lf 113810124972175) (lf 11274838056) (lf 113810124972175) (lf 113810124972175)) (lf 12684992653) (lf 7449731143) (lf 17114816703)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 828761849185206420) (lf 16846119067) (lf 3326245)) (node (lf 103914386186381) (lf 106115557138589) (lf 130307497435301) (lf 3293533))) (node (node (node (lf 11208302727) (lf 10469269532) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 127007486173319) (lf 1958121)) (node (node (lf 1204243) (lf 123157382692916) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 6510223377) (lf 2040033)) (node (node (lf 118209782145171) (lf 126459138850916) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552431766) (lf 16980386013) (lf 3326251)) (node (lf 10551960982613777367054) (lf 35738356211743) (lf 131407143297191) (lf 3309933))) (node (node (node (lf 2751537157) (lf 92369580261406) (lf 2751537157) (lf 2751537157)) (lf 10920940888539839889416) (lf 12175328519692063703106) (lf 1024121)) (node (node (lf 29139004497941) (lf 15772074038) (lf 29139004497941) (lf 29139004497941)) (lf 97318524493969) (lf 1810581) (lf 3449251)) (node (node (lf 10805780631) (lf 17047576702) (lf 10805780631) (lf 10805780631)) (lf 9150449853405433594024) (lf 69825498701855) (lf 3375425)) (node (lf 88521357598865) (lf 105015911309471) (lf 8121032745) (lf 3187075)))) (node (node (node (node (lf 872488965) (lf 117657408552976) (lf 872488965) (lf 872488965)) (lf 88255274414894044026257412) (lf 12953559201) (lf 1941613)) (node (node (lf 95118293082253) (lf 1597475) (lf 95118293082253) (lf 95118293082253)) (lf 128655344124076) (lf 14832738501) (lf 16980598973)) (node (node (lf 6641530511650192507012) (lf 15302418532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550824083) (lf 2040033) (lf 3490073)) (node (lf 33537051025429) (lf 35738221977629) (lf 193520556818524) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 10201096216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 30239724216359) (lf 15369543813) (lf 17114718439)) (node (node (lf 927837190414786694) (lf 125355600674856) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433647) (lf 14966989007) (lf 2089213)) (node (node (lf 84023517546408279781031942) (lf 14362173526) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 34638307581975) (lf 53332555816989) (lf 3326247)) (node (lf 121508719730829) (lf 103915996946589) (lf 1062975421309026468) (lf 3375457))) (node (node (node (lf 13355835527) (lf 105563585773596) (lf 13355835527) (lf 13355835527)) (lf 100617059360903) (lf 1035941177349128326) (lf 1941713)) (node (node (lf 10134659219) (lf 15772057652) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 123709085556881) (lf 1144052860462039232)) (node (node (lf 118209782145159) (lf 138553766936676) (lf 118209782145159) (lf 118209782145159)) (lf 101717107974297) (lf 16980353181) (lf 3309873)) (node (lf 122608365592731) (lf 69823350956063) (lf 1071984270166769830) (lf 3285391))) (node (node (node (lf 2751668233) (lf 10603749406) (lf 2751668233) (lf 2751668233)) (lf 101716168335525) (lf 1925325) (lf 1024053)) (node (node (lf 86321931657363) (lf 12885450816) (lf 86321931657363) (lf 86321931657363)) (lf 11879702673) (lf 1761367) (lf 3383707)) (node (lf 12416458905) (lf 4228358203) (lf 105785658223678075989245982) (lf 3506497)) (node (lf 123705863954577) (lf 140200551833775) (lf 128108608659625) (lf 3416479)))) (node (node (node (node (lf 1409392645) (lf 9664552976) (lf 1409392645) (lf 1409392645)) (lf 99517145063557) (lf 581699) (lf 15906676909)) (node (node (lf 918828892453732493) (lf 15435874339) (lf 918828892453732493) (lf 918828892453732493)) (lf 3288702989) (lf 15906480269) (lf 139104127525053)) (node (node (lf 47830433718291) (lf 1925187) (lf 47830433718291) (lf 47830433718291)) (lf 103916265447603) (lf 1794139) (lf 3391773)) (node (lf 10478020865789331144716) (lf 68723839311901) (lf 15101305041) (lf 3359063))) (node (node (node (lf 2617319431) (lf 125354526933016) (lf 2617319431) (lf 2617319431)) (lf 56627600613383) (lf 6912860231) (lf 17114718383)) (node (node (lf 10035389073414974177288) (lf 136350717116456) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 7449485359) (lf 16040714439) (lf 17114800321)) (node (node (lf 87421443301511) (lf 139652339056726) (lf 87421443301511) (lf 87421443301511)) (lf 1396149973036613654) (lf 68725987057693) (lf 3457321)) (node (lf 8117414157133615939724) (lf 7084401006900703232156) (lf 57731273252903) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 819750800968704134) (lf 7047094281) (lf 1071986469257216176)) (node (node (lf 12013723795) (lf 105565330604086) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 1794259) (lf 3219847)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 53332690034775) (lf 3424565)) (node (lf 8191210140627843104918) (lf 69823216672799) (lf 7047274597) (lf 3309941))) (node (node (node (lf 84122371432581) (lf 125354929586206) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123428) (lf 1794243) (lf 25233924200)) (node (node (lf 10537312403) (lf 125357211287616) (lf 10537312403) (lf 10537312403)) (lf 106114751766673) (lf 188022327394326) (lf 3440913)) (node (lf 10404369013426366930962) (lf 12685107355) (lf 140202699612375) (lf 3227973)) (node (lf 106113677893777) (lf 9371810785588751548574) (lf 16712016101) (lf 3441023))))) (node (node (node (node (node (lf 1204357) (lf 9663963152) (lf 1204357) (lf 1204357)) (lf 319523) (lf 1441187619047702576) (lf 1925227)) (node (node (lf 756683911430455428) (lf 138549069316126) (lf 756683911430455428) (lf 756683911430455428)) (lf 385069) (lf 6241787981) (lf 16980598971)) (node (node (lf 99516071190661) (lf 138551351017536) (lf 99516071190661) (lf 99516071190661)) (lf 11879653521) (lf 14430036119) (lf 3277077)) (node (lf 102814874558611) (lf 16845856923) (lf 140202699579551) (lf 3424585))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 125905692565637) (lf 1613893) (lf 9298226494919463764140)) (node (node (lf 87420906365063) (lf 98967321215016) (lf 87420906365063) (lf 87420906365063)) (lf 12684992677) (lf 7449747535) (lf 210015244632126)) (node (node (lf 47830433718279) (lf 16912449603) (lf 47830433718279) (lf 47830433718279)) (lf 103915996881045) (lf 14832853147) (lf 3522847)) (node (lf 88521223397525) (lf 139100906021045) (lf 59930162274341) (lf 3359067))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 88859811120685952352403462) (lf 98531217821735768159698950) (lf 140203773255855)) (node (node (lf 7674638256168252850316) (lf 12080144436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702695) (lf 1712209) (lf 2072801)) (node (node (lf 118209782161559) (lf 136354475212896) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552530086) (lf 14832853149) (lf 3244331)) (node (lf 10551960965571011592206) (lf 35738356244511) (lf 13208364209916567142438) (lf 3539303))) (node (node (node (lf 13745036271621) (lf 138548935098396) (lf 13745036271621) (lf 13745036271621)) (lf 57727649128457) (lf 1477237857751433224) (lf 1859763)) (node (node (lf 15944596496403) (lf 125356540198966) (lf 15944596496403) (lf 15944596496403)) (lf 11215841098488869093392) (lf 1728709) (lf 3318163)) (node (node (lf 153933305790472) (lf 16912449643) (lf 153933305790472) (lf 153933305790472)) (lf 101716973658265) (lf 53332690001951) (lf 3522871)) (node (lf 88521357631633) (lf 106115691372703) (lf 8121032805) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 105562780467216) (lf 1597587) (lf 1597587)) (lf 55528357437477) (lf 175926223011888) (lf 1958123)) (node (node (lf 1155085) (lf 12214255651) (lf 1155085) (lf 1155085)) (lf 1532079) (lf 7315497029) (lf 9372081034554964132026)) (node (node (lf 10537312389) (lf 15033172035) (lf 10537312389) (lf 10537312389)) (lf 12148170899) (lf 1761433) (lf 3408153)) (node (lf 981886983818403986) (lf 35738222026781) (lf 1843297) (lf 3162443))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (lf 1026919682362613892) (lf 11953940561512599404548) (lf 69826438094895)) (node (node (lf 113811198713999) (lf 13087604776) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 5302181903) (lf 17114718399)) (node (node (lf 47830836371463) (lf 123159664394326) (lf 47830836371463) (lf 47830836371463)) (lf 846776247694688404) (lf 9224371956933029675162) (lf 3211559)) (node (lf 121506572230797) (lf 139101174472885) (lf 1062977070778040516) (lf 3342685))) (node (node (node (lf 13355786375) (lf 92369446043676) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 127008023044231) (lf 1958097)) (node (node (lf 1543675923) (lf 125356405981236) (lf 1543675923) (lf 1543675923)) (lf 11745419407) (lf 12396644407632502292496) (lf 2040001)) (node (node (lf 100615985488007) (lf 15301697636) (lf 100615985488007) (lf 100615985488007)) (lf 855784546461073558) (lf 15101304989) (lf 3178801)) (node (lf 122606352326811) (lf 69823350956087) (lf 1071984270166999238) (lf 3162479))) (node (node (node (lf 22541666230281) (lf 98966650126366) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 1695949) (lf 991333)) (node (node (lf 29138736029701) (lf 136351656640566) (lf 29138736029701) (lf 29138736029701)) (lf 11879702697) (lf 1613973) (lf 3482023)) (node (node (lf 10268893321) (lf 138555109113976) (lf 10268893321) (lf 10268893321)) (lf 9150449853405433495704) (lf 69825364451415) (lf 3408193)) (node (lf 106113677910169) (lf 140200551866551) (lf 13282196222757368004648) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 123154966773776) (lf 1409359877) (lf 1409359877)) (lf 99517413531813) (lf 7121298999747529801888) (lf 13429720636300764741676)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 15906480325) (lf 16980484317)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1843353) (lf 3522841)) (node (lf 51131384569883) (lf 68723839311925) (lf 193520556818512) (lf 3293515))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 56628003282983) (lf 1026932878448541828) (lf 16040911055)) (node (node (lf 1187857) (lf 126455112319016) (lf 1187857) (lf 1187857)) (lf 3288719399) (lf 16040730831) (lf 17114833121)) (node (node (lf 87421443301523) (lf 15772336214) (lf 87421443301523) (lf 87421443301523)) (lf 170428463505446) (lf 68725718605853) (lf 3375401)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 1062977070777794724) (lf 3408225))) (node (node (node (lf 11208417415) (lf 10469531676) (lf 11208417415) (lf 11208417415)) (lf 127005875364007) (lf 4765294601) (lf 1941681)) (node (node (lf 10403094675) (lf 136351522422836) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 14027432081) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 139653278580836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614297269) (lf 139103053652125) (lf 3326257)) (node (lf 122606218043535) (lf 69823216705591) (lf 1071983720075411622) (lf 3309935))) (node (node (node (lf 84122371432583) (lf 13087522846) (lf 84122371432583) (lf 84122371432583)) (lf 128104984289447) (lf 1695939) (lf 827445)) (node (node (lf 99516071190675) (lf 13087801408) (lf 99516071190675) (lf 99516071190675)) (lf 106114751766697) (lf 52232641372183) (lf 3211535)) (node (lf 12416393353) (lf 4094124059) (lf 123710025195679) (lf 3522881)) (node (lf 88521223381137) (lf 140200551833759) (lf 16712016103) (lf 3539325)))) (node (node (node (node (lf 2483200005) (lf 15771762704) (lf 2483200005) (lf 2483200005)) (lf 125906229469349) (lf 1614019) (lf 16980484301)) (node (node (lf 918828892453707908) (lf 1925155) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315267629) (lf 8707854109071898083468) (lf 1139548160517701820)) (node (node (lf 17044108140551) (lf 1597547) (lf 17044108140551) (lf 17044108140551)) (lf 103915996995749) (lf 6376104027) (lf 3440925)) (node (lf 10478164980977407000588) (lf 95509714816837451367415836) (lf 1843409) (lf 3424599))) (node (node (node (lf 4764803079) (lf 126454038577176) (lf 4764803079) (lf 4764803079)) (lf 56628540203047) (lf 6912925767) (lf 16040714415)) (node (node (lf 10035389090457605734408) (lf 138549740404776) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4228243495) (lf 13893165199) (lf 2089185)) (node (node (lf 100615985504407) (lf 125359358771296) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091735) (lf 68725718491165) (lf 3506473)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 61029808136231) (lf 3539297))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 1035923583082487942) (lf 1477237857751449668) (lf 2056419)) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (lf 35737416622097) (lf 1728659) (lf 3227907)) (node (node (lf 13745439023113) (lf 138553901154406) (lf 13745439023113) (lf 13745439023113)) (lf 136901614297241) (lf 69825498701915) (lf 3506485)) (node (lf 8191210140627843104910) (lf 69823216607263) (lf 57731273498665) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 126454441230366) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 1925339) (lf 2040041)) (node (node (lf 12147925139) (lf 126456722931776) (lf 12147925139) (lf 12147925139)) (lf 12953460909) (lf 1540282755446259734) (lf 3457297)) (node (lf 10404369013426501148690) (lf 16845873339) (lf 122610245099679) (lf 3293509)) (node (lf 106113677861009) (lf 9371810785588751483038) (lf 15638241449) (lf 3506559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e24bac3cd0811 0x15544324977887e 0x25e61c583950d3e 0x1c444bdc7e50f71) (w 0xd224bfc59512fb 0x87419849818616 0xf743544983821a 0x1bd43ce84fe930b)) (q (w 0x159c4c3c1670e1a 0x262e2b384fe9313 0xeb44c6c3630655 0x26463fd879c931f) (w 0x1f142e249938f0a 0x1d82377c7a10dde 0x265e38689958ff6 0x266e0b189998672))) (q (q (w 0x1fca4cec56d1309 0x12540df47f38fea 0x1a4001499f8932 0x199c2e849a180c2) (w 0x26964c8870c9347 0x26a60b389a789f6 0x1e7c37687fd0d51 0x26b609883389357)) (q (w 0x6da4d7c7fb0ff1 0x424d8c18101f6 0x13ea4d9c137027a 0xc440c749b59356) (w 0x48c4c549b78626 0x236430c88ce9317 0xd9c1b188aa9373 0xf8c1f582949377)))) (q (q (q (w 0x1c763fa871c87c7 0x26f635e86b3120d 0x26f44b986c51211 0x26fe3f78790937b) (w 0x1fe44e0c7fb0f69 0x1d724e2c5971387 0x16ec33e475d8fca 0x1ae448245bb8d4e)) (q (w 0x1ae64de896f12e2 0x26f63e287db0f41 0x16ba4e3c3f70691 0x27043ce49c98c32) (w 0x174a4e5c4f91383 0x1ef43dd49cd84a2 0x165c4e7c7750f77 0x1ffa4e9c40b13a3))) (q (q (w 0xd8441949d58de2 0x271a4ddc9bb105a 0x254414a49d78616 0x1aa24ecc217043e) (w 0x1fec3b649db879e 0x277e4ca876c93bb 0x7624f0c40d066e 0x85c14a49e383ca)) (q (w 0x279e085885093cb 0x76a17bc2f70529 0x42c45349e983ca 0x27b608588d693d7) (w 0x236a373c6e70e15 0x1ecc3cb470b8216 0x27be144846d0e96 0xcaa4f8c24f0695))))) (q (q (q (q (w 0x27d607f89f3861e 0x1d324fbc0ff0021 0x279a3a6c2890dd6 0xd6c46149e7820a) (w 0xd5445449f9914e 0xa524fcc9f906ce 0x1fd43ad49fb8546 0x2496492801093fb)) (q (w 0x17524ffc1810021 0xee41954a0184a2 0x2816124834c9407 0xa52501c30b1405) (w 0x27743fc43ef87de 0x21ea503c40d0ff3 0x1f8a0fdc1fb03ca 0x28263b887e38fca))) (q (q (w 0x14ba505c7fb0f81 0x1d2c1444a0d8d0a 0x283e25e86488e97 0x284637a879d09f5) (w 0x21dc0084a138f6a 0x5040a2813b10ef 0x24344d988788277 0x4e4008413b8276)) (q (w 0x51649688f30286 0xcea4d9c9df0811 0x27da50ac6f50ec2 0x189c32e49f78226) (w 0x2866339883c942f 0xcda4f0c3cf13c1 0x1db42044a1b879e 0xb341638416943b)))) (q (q (q (w 0x26ce4d98336943f 0x1f943b84a21879e 0x14a42c54a238e76 0x7840ec84bb144b) (w 0x28a6346866a944f 0x18c423689bf0fa1 0x1bc43d184f89457 0xf3c2b283370eca)) (q (w 0x28be3f2879e945b 0xf542064a318ffa 0x28d63ce84f89467 0x1f943c34a378dea) (w 0x119451cc7b90f0f 0x1cc51ec5971477 0x1ff43f28762947f 0x290635483370ec7))) (q (q (w 0xa5251ac5651469 0x1a6c2794a43876e 0x291e3f2873a948b 0x1e12521c3a71485) (w 0x1652524c45f146e 0x1b743c8846d0a66 0x1a941e986310fa2 0x21043dc87fd0d52)) (q (w 0x13e236ec565106a 0x1b74525c6ed0f3e 0x79c4db4a4d8996 0x293e1a481e103c6) (w 0x1ee436e85390b25 0x159421c8a4b0aca 0x128421c8a4d108e 0x159402d842108a6)))))) (q (q (q (q (q (w 0x1b0c41988471072 0x1b7628685b90d9e 0xcb24f2c9e50659 0x1aec4244a4b8616) (w 0x13e236ec6dd149b 0x1fc1424a518aca 0x6142a4852e94a7 0x295e186829494ab)) (q (w 0x19aa52cc3cf0819 0xcaa52dc3150d0e 0xeec14a4a5d8716 0x270c35443a98752) (w 0x297e2b685970777 0xe041fd4a6187aa 0x1ba2531c1e103b6 0xc3c07146e98dd6))) (q (q (w 0xfb415382948dd7 0xc2c4c0832d0656 0x299e07d801094cb 0x164a534c3110cd5) (w 0x15b4535c7ff0f76 0x89c2d94a6d933a 0x29c63de87a294df 0x3ec4f94a738eca)) (q (w 0x29d6188829493e7 0x102253bc3cf1481 0x29ee2ca8a79939e 0x16524e5c9cb0b29) (w 0x79c0644a7d9382 0x2a06345829494ff 0x2622539ca730675 0x21bc03a89898246)))) (q (q (q (w 0x1ef43c54a83914e 0x9bc232873f0f17 0x1c5e3798716950b 0xa543c11702cd) (w 0x5a2544c6e10dbe 0x17ac231497f92fe 0x2a360c181dc9517 0x28a2547c06f02cd)) (q (w 0x1d45454a9189c2 0x2a4e3a687d89517 0x197254ac11702c5 0x29d41a44a97898e) (w 0xc2c1944a9984ae 0x1cee4bd873a9537 0x1d9a3a0c6f30e81 0x28e423046f38de6))) (q (q (w 0xc3c00847678b32 0x2a76195898312f7 0x2a6a54fc24d0529 0xd5c5254aa1844a) (w 0x2a9651c85989547 0x16ca3b3c4cd0ecd 0x19aa553c209084e 0xa2218ac68b062a)) (q (w 0x1d423147478e8e 0x2aae3c9846c9553 0xa52556c3a10529 0x2a74557c3b5074a) (w 0x8744bd4a9d86d2 0x27924bdc3310656 0x2796309866306fe 0x25ca558c4cd1049))))) (q (q (q (q (w 0x2ad635d8ab38d86 0x160455bc1850a5d 0x1fd43874ab98d12 0xc4195475b8eb6) (w 0x2aee01480888feb 0x1e2255ec2a70655 0x2afe38987898fb6 0x2b0637a87611435)) (q (w 0x2a6a561c0910381 0x1dc42064ac586ae 0x1d40388808958f 0x2b2e4be85989593) (w 0xd5c4c04acd82d2 0x2b4631185b0959f 0x59a569c1210679 0x1b5c0014ad5932e))) (q (q (w 0xf7456946d78db2 0xcac0188a668db3 0xc2c1ab8aaf158a 0x2b5e06f866a94cf) (w 0x1c4c39ec7db0e79 0x29ce53984fc95b3 0x184c5404adb8252 0x299e12b8a669503)) (q (w 0x59a54eca9d04b9 0x26840018add824a 0x1c42370c6e10dbe 0x26863b887118fca) (w 0xcf256fc05f150d 0x29f45284ae1879a 0x10842294ae38aca 0x2a4a573c50d15cb)))) (q (q (q (w 0x1aa416286310792 0x1ac0b44a938d4a 0x103c4ee879c95d3 0x13cc015801093bb) (w 0xcb41428669061e 0x27dc4bd8217054a 0x87426f801095d7 0x295c4fb832d0cd6)) (q (w 0x11ec54e855915d6 0x1434229846f08f2 0x9341b4897b13ca 0x27dc2e585c904a2) (w 0x23024bdc42100b6 0xdfc1bc86b115c6 0x213c153853d052a 0xc2c5338aa30656))) (q (q (w 0x16c21c842104ba 0x22d252bc8bb0b9a 0x137c00882290ce6 0x2022533c4210cd6) (w 0x2b84038886d14fe 0x1bc4386876502ce 0x4a43ce87a30dea 0x1af41e088ab09fa)) (q (w 0xcb455d8a670d1e 0x22fc21089f70872 0x1bc645481291176 0x21b4455841503c1) (w 0x1bb43fe899d13b6 0x23042b284ff0f3e 0x198c18786b102b2 0x12fc23c84390de2))))))) (q (q (q (q (q (q (w 0x108422984bb0966 0x56645888a90252 0x29f2376c7b50b29 0x159427984ff0a62) (w 0x1ac400888c10066 0xcc43318669061e 0x22a409481590656 0xa3c16682c704ae)) (q (w 0x114c25d8a570516 0x8cc21c850d1162 0x27dc36e85cb0b9a 0x25ec45f842100b6) (w 0x56634086c30b1e 0x285c378c4350b65 0x27dc196830f0022 0x108422984b308de))) (q (q (w 0x441148a168f3f 0x11bc33584df0f47 0xc7c21084530966 0xa4416386810f3e) (w 0x17342e586c30516 0x59a3cfc05b0b92 0x295e3868a1780ea 0x1aec3474a678dea)) (q (w 0x11e414786c30f3e 0x16c148842108a6 0xc3c3d1479f8a1a 0x1724340832b0662) (w 0xa2c36189f70b9a 0x12cc237879f058e 0xa44210850d08a6 0x26840b3479f80b6)))) (q (q (q (w 0x29fe03a87a3881e 0x288c1344a9d91f2 0x2bae484840f00ea 0x2a745758a671469) (w 0x8a4313865d05b6 0x2b3c26f81170022 0xdfc1bc86b10cd6 0x12cc25d82950742)) (q (w 0xe2c229846f08f6 0xcac10482a70a1a 0x9741ab830b1546 0x27dc4bd81590f3e) (w 0x8cc2c784390842 0x172c2e685c900b6 0x1bb20acc6c30dba 0x3bc0b4479f8a7a))) (q (q (w 0x8442f5826c92f7 0x299e33a88f0946b 0x31a54ec1810375 0x1b0c5334aeb812a) (w 0x143456d893a95db 0x1b7411984390cea 0x27fa56dcaed0d86 0x13ac0e081bb0122)) (q (w 0x27042cb49ff89de 0x2afc0b349c189fe 0x2bb60748162957f 0x782577c301018d) (w 0x1b3c4834af187ce 0x2bd6361867515e7 0x13cc2f5843512a9 0x6ac0d384cd147e))))) (q (q (q (q (w 0xc4c4db88230022 0x289c0f18a4f0cd2 0x163c21c84210692 0x28d453789548357) (w 0x443ce86f50e6e 0x19ac26f84e714a2 0xd0c1f6868f052a 0x8cc21c84210356)) (q (w 0x24ec2b2896900b6 0x221c4c381170d02 0x1aec55a89890aca 0x11e425f84bb00ea) (w 0x95c2e585c90872 0x2b6c12888bf0dba 0x108422986c31276 0x6ae33a850d00b6))) (q (q (w 0x28d21a1c56d0d51 0x1594460445380ea 0xc4c33545c99162 0x14cc57145cb89be) (w 0x1e760c080e28deb 0x137c18989b781fa 0xc0098011146b 0x11b43c987df0dbe)) (q (w 0x2b8c29e853910a2 0x45c08e81270dea 0x28b42b288c3130e 0x2a0c03a86bb11b6) (w 0x223446388d3114e 0x8cc0d588cb11b2 0x1b7402d84210872 0x112425081590d86)))) (q (q (q (w 0x2bd436788c48357 0x1ac20d5c1590356 0x1aec46d46dd87e2 0x1b3c4628a2d0dbf) (w 0x94456d88cb1186 0x56421c82330356 0x56602d8ae70892 0x5620d5c673119d)) (q (w 0x273c2cc41598a32 0x1e4e3fd87368deb 0x20c06447618ec2 0x293e0c281ba947f) (w 0xe1e1c383850cd5 0x15d423689bf0f61 0xefe1be83be8aeb 0x103a36ec68b0db9))) (q (q (w 0xeac55647b185ca 0x29be15383c0937f 0x233251fc307147d 0x2522541c5150cea) (w 0x2a0e5418aad8a2a 0x25ca56dc5151295 0x56456d4ae78cea 0xe742074af58d76)) (q (w 0x15cc1ea86a895ef 0x48456a8ad295f3 0x2bee56c816895a7 0x32257ec07504dd) (w 0x1f943fe4aff8156 0x1c544ea86a89603 0xa2c14683fe93ab 0x17cc2d085d29607)))))) (q (q (q (q (q (w 0x1c0028156960b 0x2c263218294960f 0x2b12585c3790781 0x24923fac30b0fea) (w 0x25a44df4b0d829a 0xec414a4b0f875e 0x16c1a543a38746 0x18b44f743b180b2)) (q (w 0x10844fb4b118c56 0x2c4e2d085d093ef 0xcb24c2c5731309 0x2c043e14b158216) (w 0x1f163ed87c49603 0x175a3c9c7930f81 0x45c1a547c18872 0xde45374b178466))) (q (q (w 0xcaa537c32d0656 0x2ac16c4b198216 0x8cc21c85d29637 0x2c7e12b8346963b) (w 0x1712590c9910fc1 0x2c8427d4b238872 0x2c9e0c18388964b 0xcc2594c3e9068d)) (q (w 0x6ea595c0270052 0xb244fd4b2d8306 0x2cbe02785d293f7 0xcb2598c6670651) (w 0x1ba40014b338cce 0x16842f885d28dd3 0x2cde0398466966b 0x78259cc25b0695)))) (q (q (q (w 0xde41ff4b3b8156 0xfbe1fa83ee967b 0xcb21fac28f0781 0xb441a34b3f8452) (w 0x2604166834a9683 0x1fe43554b438616 0x26045a18b3c968b 0x2af655e832c967b)) (q (w 0x2d1e003800502b5 0x2d263ff8a710a01 0x26023bbc7790eed 0xb40e04b4b87de) (w 0x2d3e21f85c4969b 0x15cc57c8a3109f5 0x2d0c5328b3c96a3 0x260259ec30b0656))) (q (q (w 0x36433543e987d2 0x2d4e02b834681b3 0x173a3e1c7e50f85 0xf9c1a647e58b42) (w 0x1c9e3bc872696ab 0x281e57c83d5140d 0x2d5e185813f138d 0x2d66443813111e1)) (q (w 0x2d6e43f813111d1 0x56e185830f02b5 0xaa601682a90459 0x1922347c6130d1d) (w 0x108422846498c1e 0x1156210845488a3 0x10da2d1c4250b45 0x18343134437883e))))) (q (q (q (q (w 0x283e3078a0e8c4f 0x2d5a1f4c35107d1 0x40c4c74b5786aa 0x185e3048616931f) (w 0x91a121c2070485 0x81c1224247840e 0x10be20d842e848b 0x18ca223c41d088d)) (q (w 0x182c31846338c16 0x85610282148c63 0x2d3a3fac3570fe9 0x4c45704b4f8bba) (w 0x2c463058b1096bb 0x27fa532cb4314c9 0x1b9400149ff883e 0x1b6e36d80028dcb))) (q (q (w 0xa22001c6e30005 0x1d1414446e38e86 0xa263a482888e87 0x11b23a2c78f08d9) (w 0x1e5423647498f22 0x1e463cb846c8f1f 0x148a236c79908d9 0x1f7433c45238f4e)) (q (w 0x1c8e3fd87228cf3 0x1bfa291c7fb0a45 0x1ef438a46ff8fb6 0x1c963de87248e2b) (w 0x1c02390c7790e41 0x1fb43e747018ef2 0x1b8e3f686e28ef3 0x1b6a3a2c7ed0e89)))) (q (q (q (w 0x1fbc3a146db8fde 0x1d263f787488e87 0x1cc2382c7df0e09 0x1f7c3be47318fbe) (w 0x1e0e3ef87828efb 0xa22001c7d50005 0x1f543c742898faa 0x1be63d986f88f1f)) (q (w 0x1eb23bfc7b30efd 0x1ecc37247958f66 0x1e463d987908dcb 0x1cb237dc76b0df5) (w 0x1dac38c472d8ed6 0x1cd63b587348e33 0x423abc76b0ead 0x11dc008476b9242))) (q (q (w 0x108e211801088ef 0x4220fc41f0021 0x247c0084797912a 0x106620c80108f33) (w 0x42210c4210021 0x11c40084425884a 0x11f623e801088e3 0x423d3c8af0021)) (q (w 0x23dc00847ad922a 0x1ef649480108f67 0x423e7c92d0021 0x238400847d5921a) (w 0x1f7648c80108fb7 0x423efc8370021 0x232400847ed9222 0x1fee40980108fdf)))))))) (q (q (q (q (q (q (q (w 0x1202008c8590021 0x24240400f801e 0x3600684808013 0x27fa240ca990699) (w 0x4e43d9481383ce 0xa411648378286 0x249242cc32d157a 0x2594004800d001e)) (q (w 0x50c09c841e912b 0x50c09c8924915f 0x23861e689ac9193 0x200447bc6f30671) (w 0x4c41ee8985121b 0xc3430e83c09223 0x2ccc198832d0b62 0xcaa48ac5ff043e))) (q (q (w 0x198c3458abd0782 0x87c187832c9233 0x24861f78348923f 0x2342494ca090811) (w 0xf34479492d887e 0x874196498587aa 0x255a4ffc30b135b 0x179c4734a998bce)) (q (w 0x2d86337895496bf 0x19c44674b638cda 0x233a5b3c66f16cb 0x4844424b698bce) (w 0x109c2794b6b8672 0x2dbe1c5840e96db 0x2dc616482d30181 0x7025b9c0310651)))) (q (q (q (w 0x2a942334b758552 0x2dde2ad8508954b 0x2de617e82f10529 0x1aa25bdc11b1511) (w 0x198c34f4b7d8abe 0x2e06075816896ff 0x2c9a5c1c5610b29 0xcd41374b27861a)) (q (w 0x8141354b8582ce 0x138452a4b87840e 0x38a52ac6850afe 0x2e2e2718b898296) (w 0x2e3607d8181061e 0x2de64b28b791041 0x2e163a087171709 0x2e3e09a80030e11))) (q (q (w 0x4943744b918086 0x1a403086e89727 0x2e5e4e18594972b 0x1ba45ccc11b0671) (w 0x9c413782130472 0xd2211ccb99172a 0xc2c1a8815307ce 0x2e6e39e87e6972b)) (q (w 0x2a6a5cec55f0b29 0x15f444a4b9f86a2 0x394104832e9743 0xe7c14487689747) (w 0x5a45d182708513 0xcba1cfca470e22 0x155408881c10552 0xe00187068ed3))))) (q (q (q (q (w 0x27a383c5351739 0x19bc4ab4b9d8932 0x39c0758b90974b 0x1c5c0b4816704de) (w 0x19bc4734b918e82 0x2ea633788fc974f 0x58a5d5c033086d 0x17125d6c11b01ce)) (q (w 0x15b43554baf8476 0x44c20c4bb187ba 0x19bc4894bb381fe 0x2ede11c846c976b) (w 0x22525dcc66f1261 0x1b925ddc5850afe 0x2440654bbd81ce 0x2400687ce977f))) (q (q (w 0x2540604bc192da 0xd441a44bc3814e 0x23f45ca88e6978b 0xf661ec86a8972b) (w 0x2f1e030811f02cd 0x20125bdc12516f5 0xce25e4c1fd03d2 0x3ac5c94bcb8242)) (q (w 0x2e4e0b48bad02ce 0x1aa25d6c7270391 0xbc21b4bcd935e 0x4440e084f30932) (w 0x2f463398952979f 0x5444924bd392de 0x5545864bd58296 0xae415e86a6961b)))) (q (q (q (w 0xae415e86aa97af 0x2f6e072816897b3 0xcc4197830b06dd 0x59c021826c97bb) (w 0x2f7e3a0871700c2 0xba45f0c6e30e9d 0x1e6e3a2879a97c7 0xcaa5f2c3d7066d)) (q (w 0x2c6a5f3c30b06a2 0x99419d4b1b87e6 0x99638b86f302ce 0x1d2a5f4c02102d1) (w 0x5343de4beb878a 0x1d5c2364bed82aa 0xae415b833c8eaf 0x81c102826c97df))) (q (q (w 0xe00180f297e3 0x17125f9c20917b9 0xadc2e14bf5808a 0x12c42e04bf7857a) (w 0x1a45f44bf98956 0xebc1d6886697d3 0x2ff61d78be697f7 0x1faa5fac04317e9)) (q (w 0x2a243a94bff8e2e 0x25cc2c388868ea7 0x300e03a826c9803 0x2a6a602c4c91555) (w 0x2372603c351075e 0x302e4788c098d92 0x2a243d580e70a81 0x23d2606caab0f1e)))))) (q (q (q (q (q (w 0x1a92607c9270d92 0xf243544c118c16 0x305636489089827 0x1b044b94c178d6a) (w 0x305e60b89071833 0x306e15c82bb0399 0x59c5ffcbff0cf9 0x1cf43f3867c983b)) (q (w 0x13ca610c26d183f 0xddc0e54c2389b6 0x2a243a383c70812 0x30965c78bc7978e) (w 0x1a92613c07508c9 0x15a4614c597094e 0x30b61e484089857 0xa5e2c30b1789))) (q (q (w 0x12a42cb4c2f819e 0x2e3c236856b178e 0xcc20f4bc78dd2 0xe441e384089863) (w 0x30d626684669867 0x70c28486af0b19 0x4d432e830b069e 0x8cc11d860511ce)) (q (w 0x16e42378473092e 0x7c223843704da 0x30bc38487830026 0x2aac08b8045019e) (w 0x10e40b381690f1e 0x119c23184c70992 0x1e2c611842700ea 0x136c08887170e82)))) (q (q (q (w 0x19f442f87eb0fd2 0x163c29c85330a7a 0x253c16d8263062e 0x14c433789131136) (w 0x13245be89ee8c0b 0x15b460983d50906 0x255c21b807508ce 0x1ad4019842710fa)) (q (w 0x1da41978c2303ce 0x253c13183b90222 0x2f1a357c9131136 0x1d40b480cf01d6) (w 0x1c26489889b129e 0x119439484c90e89 0x1840228bdf042a 0x14ec50b87090002))) (q (q (w 0x1eec357885f0a6a 0x1c5c39389af0f16 0x1fac3f087e90eee 0xb74170867d1032) (w 0x244c4a7831705ca 0x1abe473830b0a62 0x1abc384c6c911f9 0xee40f38bce8d5f)) (q (w 0x2fac204476989b6 0x5a407581990dca 0x21f43b4885f00ea 0x285c090811b024a) (w 0x20643f587770e2e 0xb9416e82e10cfa 0x14c4489889b129e 0x5a2357c6af0e12))))) (q (q (q (q (w 0x1c5c0308bdf1746 0x2b760308adc8e13 0x19bc30286af12a9 0x118c5f4842e8c0b) (w 0x142421c80750996 0x45c50b46af89b6 0x8545ef86e89747 0x59c0b48be9019e)) (q (w 0x1e0403a84630e5a 0x2e8c28486af0872 0x1c5c489889b062e 0x7c1364bc789b6) (w 0x2fa62aa876897bf 0x1e2c3f582e1178d 0x16642ad867d0fd2 0x19f43f487bb0b2a))) (q (q (w 0xfa42b68956978f 0x1c5c3dd8ba30b2a 0x21f433e87eb0fd2 0x2e5647e88e7172a) (w 0x1eb44a6844f0a11 0x217c1368b8d0476 0x1a40b48b93003e 0x244c44d86e90026)) (q (w 0x21f408d811715ba 0x1e043574ba38242 0x156c26d81171746 0x1eec2ca859904ca) (w 0x1fa438b87410f16 0x2f1c5ca867d0fd6 0x1ac2132c66f0c0a 0x109c61146058c6a)))) (q (q (q (w 0x84c03482708d5f 0x5a40218c2e972b 0x2e1e5c3826f02ce 0x58a5d1c1130f79) (w 0x2e6c1384bc797fe 0x1e2c3f44b9b8cfa 0x30de07286ae97d7 0x5a413880e517e5)) (q (w 0x136c08884f297e7 0x2dd65ba8bdc9873 0x28262078a090cf9 0x2fca61dc153069d) (w 0x98c0ae87170e82 0x30f62b486a897e7 0x31a61fc4950069 0x161426881db035e))) (q (q (w 0x31060a880a7001a 0x310e05684d1018d 0x134431b84490989 0x2fca622c585015a) (w 0x1fac504838b00ea 0x19bc47e82650cfa 0x1e443e6861684cb 0x31263ec8630988f)) (q (w 0x99433686c912a9 0x59a132c5ed0cde 0x1c1c2364c4b92fa 0x31360678c2f0dd2) (w 0x1d2a616c3911859 0x1742627c2dd05c2 0x1f52628c63904ae 0x24dc0078009001a))))))) (q (q (q (q (q (q (w 0x9961328bb898a7 0x28e62cb8a3908cd 0x9ba62acbcd0ed9 0x2e1a62bc40d1446) (w 0x10b438b87411722 0x1d42cc8aa50f7e 0x2e465cb89da970f 0x219262cc65f0d61)) (q (w 0x9945e84c5b873a 0x317e3bb840898bb 0x27bc3c683c9071e 0x219421c853b08ca) (w 0x228426d87690a12 0x2084298892312c6 0x241417282dd05c2 0x1da603a89530bd6))) (q (q (w 0x2dbe3bb8b6f17e5 0x10e45f9c4db0a11 0x1da45b7878d08ca 0x1d44a985eb0b22) (w 0x157c2b489050ab6 0x16623b4c56d110a 0x8f42e24a3b9476 0x11244ae80eb0dd2)) (q (w 0x308c2a88545112a 0x118c07280cf084e 0x1c443c3816702d2 0x10243b687711416) (w 0xf245f48865071e 0x28ec265846d13de 0x228426d85090872 0x254c2f5892312c6)))) (q (q (q (w 0x208417082dd00ea 0xe643a54c6185ca 0x103420783c907a6 0x9bc0218c4c98c7) (w 0x1c44523816702d2 0x10b44328c630ee2 0x20843c8846317d2 0x1334265878d0f7e)) (q (w 0x14245c38b6f0872 0x54c3b484db18c2 0x15a42af856d110a 0xc5c2ad86b512e2) (w 0x241449189631142 0x254c2f58c5d12de 0x99449c88ef00ea 0x2e1e35a896e8ed3))) (q (q (w 0xe3c626cc550811 0x27bc3d483c90a82 0x8cc1364c618e8a 0x2c0c3a0834f18cb) (w 0xcc231822d0f1a 0x30e419784270412 0x21945f483b90222 0x121c2648c610a6a)) (q (w 0x98c2848439147a 0x25bc49189631142 0x25c418589530bd6 0xb8416e8531170e) (w 0x136c48282e51042 0x65c1bb828898cf 0x1c8c3b881c90812 0x2214386871107aa))))) (q (q (q (q (w 0x228408b815302ce 0x2f6c611419792c6 0x28e43df84270e2e 0x11bc5d543778b2e) (w 0x44461c858d065e 0x14d44328be90772 0x121c2648c610a3a 0x22842c78c6706ee)) (q (w 0x17ac4b7892312c6 0x2084298830b12a6 0xb74170819705ca 0x241403a8b8712e2) (w 0x10c6064197862e 0x59c0b48b9504de 0x318c3b88711148e 0x1d143c887a90a82))) (q (q (w 0x2b1a2c6c0750bd6 0xee4442839f07aa 0x163429a886517d2 0x25bc49189631142) (w 0x208403a89530bd6 0x165c24384cd0992 0x17ac0cb8b6f0f7e 0x25c4185807512a6)) (q (w 0x28a0cbc905170e 0x1b6c61286f7095e 0x2a9451d842d008a 0x33c39387770bd6) (w 0x1efc38b816702d2 0x27ba1cfc0750b2a 0x5ec29144af9826 0x155419782a9037e)))) (q (q (q (w 0x17144ae46f78772 0x1c240228a4304ae 0xf541a78b8f0466 0x248c4b288a10786) (w 0x45c477830b0bd6 0x1c5c0b38169019e 0x654291470980ea 0x1ddc07587090812)) (q (w 0x1d438b81691416 0x65437b8864832b 0xe7c26484cb095e 0xb9416e82e101ca) (w 0x1c5c5b789af02d2 0x65c2ca87bf0f6a 0xc2c3b48b8712e2 0x258c450826311de))) (q (q (w 0x25bc48289391246 0x1d44a985eb18ba 0x1dc4204419584ca 0x2e4c1c781978e22) (w 0x14ec23689ef073f 0x1bde5f488648a47 0xb7417088210a46 0x248c4b188a105ca)) (q (w 0x1632291c075120a 0x2dbc3c68467091a 0x258c45085910a46 0x254c2f5896f1246) (w 0x15a448283cf00ea 0x148e2b688850abe 0x1c5c5558b990dc1 0x1efc21684290de6)))))) (q (q (q (q (q (w 0x1d42f58599154a 0x27bc1cf86f68853 0xb9416e82e11042 0x258c23680751142) (w 0x291c11c439f9246 0x10343b68771132a 0x10a4265846d073e 0x157c2b688850a46)) (q (w 0x248c4b188a10ad2 0xf3c4a985eb12de 0xb746304239920a 0x1bcc5b5439f85c2) (w 0x2df4432880117d2 0xb94410839f0a6a 0x25bc49189631142 0xe7e5c38971079e))) (q (q (w 0x2df44ca8a47176d 0x1034400876d0ee2 0x121c264839f16de 0x258c450853106ee) (w 0x1d44a985eb1246 0x25c411c8905079e 0x26bc4ed439f970e 0x8e41cf8b908853)) (q (w 0x24e40ca8b8712e2 0x6561328c5d120a 0x1aaa11cc9a102d1 0x2d14206439f935e) (w 0x155c2a488948a47 0x1636343869e8aaf 0x119a370c9950671 0x25c237bc7130f12)))) (q (q (q (w 0x10b423147098d82 0xeb40888be6885b 0x1da63c9826c8e47 0xf7409089d502cd) (w 0x1ea611d826c8f27 0x99462e86c912dd 0x2b5419e4195832a 0x1da63b485c484cb)) (q (w 0x27560e686fb0145 0x4840b389970db1 0x2b563b1899c932f 0x79c06146d98db2) (w 0x11e405684d10ab2 0x2dae5cb86a8968b 0x25ca5b7c50d0329 0x8b25c8c8870ada))) (q (q (w 0x2e4e1ab8a9b0fea 0x141c5cac6390ba9 0x8e42064b978bee 0x2ede56c826c9757) (w 0x10da5edc42708c5 0xf3c19c4be98012 0x15a42af8790984b 0x15a42af8aaa98bb)) (q (w 0x318e379833698c3 0x2f064b6800f1781 0x1ed2633cbb702cd 0x2004355439f873e) (w 0x2b4e1e68ad298d3 0x59a635c9cf0b29 0x31b61378ad995b2 0x1652637c4bd0d61))))) (q (q (q (q (w 0xbcc14a4c718a7a 0x10e428442ff85fe 0x165a63ac11718e7 0x4263bc16912fa) (w 0x1db263cc1110226 0x19cc55a4c7b8dc2 0x31fe33987ac98fb 0x1b8263cc0ff18f1)) (q (w 0xb4412e4c81879e 0x2b1a641c5d30b9e 0x18442d14ac78e22 0x32043b6840c8b47) (w 0x31542064c85879e 0x321e11d8c5698ab 0x255a5b9cb730655 0x14943474c898ce6))) (q (q (w 0x16544e186a48a4b 0x323633989729917 0x25c0e04c8f92ae 0x24c4339893a9923) (w 0xbd405580c69927 0x325e1f98b1e992b 0x32660888aaf0655 0x326e5b786731261)) (q (w 0x326c64ec6c31275 0x31920cacb6f032a 0x3025b7c3470e7a 0xf542914c9b814e) (w 0x1f0c3b84c9f8ada 0xaa4334832e9943 0x30d60388c348553 0x132422f84ab0b2d)))) (q (q (q (w 0x2fde5fb840c8957 0xce2651c7310489 0x10da652c121079a 0x2fe42cb4ca7892e) (w 0x4841e681cc97f3 0x2f865f082e69953 0x32ae1e5823f066d 0x1b945bd82410675)) (q (w 0x1702656c74b0e8e 0x2fe4657c4a70946 0x32c63e8863297f3 0x32ce0648025018d) (w 0x165a65ac2e3081d 0x9241a34cb78ad6 0x2b860908ae09973 0x173c57acaf50ba1))) (q (q (w 0x36c0c84cbb8d42 0x1ab41c1868e81b7 0x1ab63dd87e88323 0x165a65ec7cb0c2d) (w 0x9404f4cbf899a 0xd32012c0c70192 0xa3c2004cc1822e 0x13459743fd87fa)) (q (w 0x2cbe21f8a3c8803 0x165a509ca130b29 0x178445b4cc38d5a 0xcc2d5822c998b) (w 0x332659985b2998f 0xcb4665cabd0459 0x333e04a80ca999b 0x229a668c4dd09e5))))))))) (q (q (q (q (q (q (q (q (w 0x8942d84cd38ce2 0x5642e84cd58c3a 0x159c2cb4cd78b9e 0x336e2d085b099b3) (w 0x3376080807d02f1 0x337e2f985a10b5d 0x97405582c70181 0x2d0616a8b4099c3)) (q (w 0x338e0a4814f0f4d 0x339608980ff0f4d 0x2d4e1858b53159d 0xd32673c43f09fd) (w 0x168466b4ce98466 0x49c3744ceb8be6 0x33b623684fb023a 0x33be27f89bd0b81))) (q (q (w 0x27ea678c99109f9 0xb1c12f4cf387c2 0x33ce6798a9a99eb 0x2a8267bcb010d4d) (w 0x15745094aa1876a 0x4a427e4cf98a66 0x33f62d0866a99f7 0x72267fc3cf1255)) (q (w 0x15b4400872707ba 0xc0c4084d01933a 0x340e02f80710506 0xcc4195830f1861) (w 0x1c48f84369a0b 0x30c43018284923f 0x341452182ed123e 0x21d2683c473123a)))) (q (q (q (w 0x3b44708857030a 0x231c1b48d069a13 0x22b440884f31a12 0x17c03a807101ca) (w 0x149c295816702c6 0x1e9438b86f30252 0x23d2683c41d19f6 0x13ca683cd070d8a)) (q (w 0x1d44564d059a0a 0x244a684c36902ce 0x247c20c84350ce6 0x2ecc0b38075115a) (w 0x33ec3d287171a12 0x2ecc2798129083a 0x341c4938675118e 0x242c293852b08e6))) (q (q (w 0x247e67f88f48a57 0x1062683c515121d 0xf3c4d54d0b81ae 0x2ebc4564d0d8aca) (w 0x17642fb8603122e 0x20d2687c7c5083a 0x237c2958d118a32 0x23dc3d2452b8a1a)) (q (w 0x342a689c12919f6 0x159c5094d0b8212 0x303a68bc1311a2b 0x346e2028d198cda) (w 0x248a68ec671118d 0x102268dc52b1a36 0x1a7c1c586b519fe 0x347e30c8bb499ff))))) (q (q (q (q (w 0x244c48b86391625 0x176411985bb1486 0x19f419b88c70cde 0x26bc3f183cf0ce2) (w 0x1db43b8892b132a 0x247434f8cff0d6a 0x14b4690cd1f0b77 0x19f2691c9270a4e)) (q (w 0x349667d8b219642 0x14ac4918d2311bd 0x248c3368d1b11ea 0x8a4489452b8a56) (w 0x19c4463866f065e 0x348e35a892a9a37 0x19b44938d27879e 0x34ae05981e09a53))) (q (q (w 0x34b6186830f031d 0x34be1b3821f0661 0x34c61be83b9031d 0x26aa699c7ff0d51) (w 0x34d620e8a510aca 0x237c47a8d291a46 0x34e633689269a6f 0x2eb43d24d379a6e)) (q (w 0x34ee287890a975b 0x140269bc90f1a6e 0x118a5d6c41d175a 0x145c69b4d3d97d6) (w 0xdf41d6818e9a6f 0xcc41148bb49a7f 0xd8c68584191a7e 0x350610f89129a7f)))) (q (q (q (w 0x38419583af1a71 0x342e68583631a7e 0x106c20e85ed08c5 0x350e2f688ac9a7f) (w 0x231a6a2c41d175d 0x14ac69b86711a16 0x87c1b083309a17 0x34fc5f5867c9a6f)) (q (w 0x22b469fc0750bda 0xebc5d98d371a8f 0x19bc489866d124e 0x352e21a84f29a93) (w 0x320a695c57b1a55 0x352441a4d4d8892 0x155434f4d499a16 0x1f844c88cfa9a9f))) (q (q (w 0x35c08784189aa3 0x35266a48d1c9aa7 0xcbc1b7821f1769 0x142c4854d558656) (w 0x10241c58d549aaf 0x245a6aac8f50cf6 0x18642d885a10bc2 0x19f42ec8d43043e)) (q (w 0x349c6aa87710fc6 0x237c685866f1226 0x35c69c8d4911ea 0x2ed2070cd1d01c2) (w 0x34c44634d55886a 0xdba68dc6711a36 0x34c6195832f043a 0x155469086631a35)))))) (q (q (q (q (q (w 0x346e20c88571aa6 0x3474690cbb31a61 0x64c0c7838506fa 0x38420c867b0a56) (w 0x38468d8d0b1a92 0x237c6a488f51a72 0x143448540e18a56 0x1acc49583cf1a6a)) (q (w 0x1ace33b88c6870b 0x237c28a8385121d 0xe1647a80e11246 0x106c20e80710ecd) (w 0x26964d281628ecf 0x38449186c50709 0x1b161e68b6a870b 0xcaa280c9a50a01))) (q (q (w 0x20c0bc436586ca 0x103c47a49a583da 0x22b41418d0305b6 0x17c6878d0900ea) (w 0x1ddc3d0823302ce 0x33ec3d281290e2e 0x231c286890b083a 0x4a453989270cea)) (q (w 0x340e286890b083a 0xe7447a8d2d06c9 0x231c5d98d030716 0x340e42b89270cea) (w 0x231a685c6390cb9 0x340c6884d1b8cea 0x344628c89229a07 0xb1c5574d2d81c2)))) (q (q (q (w 0x8744c18281050a 0x22b468d891d1a12 0x343c0b3805f00ea 0x33ec3d287a10e2e) (w 0x20d4286890b0252 0x249c20e84191a5a 0x38449183851a06 0x23d24c1c8df0a56)) (q (w 0x34041e6892b0d7a 0x20d40948567175a 0x243c28685191216 0x340c4c1818110ea) (w 0x248c295817b11be 0x10221c2c38501c2 0xb94206452b98f6 0x2eb628a89229307))) (q (q (w 0x1bc2070c38501c2 0xf745e543858452 0x31ee39287649797 0x48465283cd0392) (w 0x340e0a885089a03 0x23d2684c6190b61 0x29c43ff86cf13b6 0x343e20e856514a2)) (q (w 0x343e68786bb1255 0x34d268dc07102cd 0x107467d4d2d879e 0x35262b289da9a63) (w 0x14344858d0f1a0d 0x1ad469c4d0791be 0x24ac6968d189a1f 0x237c68389231a1e))))) (q (q (q (q (w 0x343e687892a9a5b 0x237c3798d290671 0x245a694cd071246 0x87c2f0827f04a6) (w 0x17c16d8267115a 0x1c543b68167081a 0x176419c8765132a 0x249c693866f1226)) (q (w 0x19c433e866d118e 0x237c0708d290fd6 0x99e6838923106a 0x1c960e487251a65) (w 0x341c49182671a31 0x349e225850884cf 0x30e42188d29801a 0x19bc3388913118e))) (q (q (w 0x247442b8555030a 0x63a699c4db022e 0x34a2296c6870a5a 0x18642dd85270aa2) (w 0x14b426d8117123a 0x48443a8d330326 0x10142c786a10daa 0x242c41a82671a32)) (q (w 0x237c68389231a5a 0x248c5da80e10016 0x341c4918d0f1a0e 0x231c2188c388a4f) (w 0x14b433786711226 0x187c00585510b76 0x16142c3800d0daa 0x346420285270a52)))) (q (q (q (w 0x20d4133812110ea 0x341c49180e1123a 0x34b4485858f11be 0x99e1f1841681c3) (w 0x3866968d3b01c1 0x248a293c7e10cf9 0x1074689452d9a72 0x344e28b890e8b77)) (q (w 0xf3c2dd883501c2 0x243c46f86b71256 0x1b2c47a4d2981c2 0x34a6070890f1a52) (w 0x1b2c35b891f0b75 0x243c6948d568b77 0x94c59a40e181c2 0x178448b86b7889e))) (q (q (w 0x341c070852c923f 0x19b42dd892681c3 0x14b646f850b1216 0x14b629685171069) (w 0x101a2ddc5a10b65 0x26546524d29879e 0x17441198a209a5b 0x354e07c84189a67)) (q (w 0x1712296c52d1759 0x1bcc6344bad9416 0x355e1e786a698d3 0x354a4e2c9c50d55) (w 0x15944bb4d538212 0x28b611d8a2c9ab3 0x32a6adc4ef0659 0x351a6aec4d7012e))))))) (q (q (q (q (q (q (w 0x34644914d5f8bfe 0x10d42db4d199a0e 0x358e33689229ac3 0x35844894d659a0e) (w 0x347c33e866f0bb2 0xf3c20487710fc6 0x359449386b51256 0x10140ae8d210716)) (q (w 0x346469f88ad043a 0x3486683892311be 0x9f43f185d90cf9 0x290c20482ef0ee2) (w 0xc7648e838b063a 0x19bc2ec86f11225 0x359668389230cfa 0x224e48d889317c1))) (q (q (w 0x353c42b838f17ae 0xc74204840d0536 0x237c1e78a1b0466 0x22b468c8d071246) (w 0x14c43b38d230cc6 0x346469f8d1f19fe 0x248c46f852d121e 0x1ddc69c86631a0e)) (q (w 0x34843338d650fd6 0x22b410e89af132a 0xc7668389231a7e 0x244c10e8d1f1ac1) (w 0x19bc2ec8d43124e 0xc743f0867d0cda 0xcba18ecd071246 0xe2c3378d431a82)))) (q (q (q (w 0x1db43f089750cfa 0x34b4683892311be 0x10641878b8910ea 0x237c0708bb3063a) (w 0x248a070c4db1a32 0xcba18ecd071a7e 0x199c67f84f10d36 0x87c2d885b70cbe)) (q (w 0x18646af831d115a 0x19b433789271226 0x248c46f87eb0eee 0x351a18ecd191a0e) (w 0x19f43378913123e 0x3846838923063a 0x34c46868d0e81c3 0x248c46f80e11216))) (q (q (w 0x14b44878d191a0e 0x38668389231a3a 0x341c18ec66f1245 0x38428788348ecf) (w 0x1f845058d4481c3 0x17c433e88ad122e 0x248c46f85d90bfe 0x341c4918bb51a0e)) (q (w 0x26445288d2290af 0x243c20e867d0fc2 0x14b668389230a5a 0x16842d8821f1a39) (w 0x17b42f088ad122e 0x1d9c48986190a5a 0x242c42b8d071246 0x341c4918d3901c2))))) (q (q (q (q (w 0x14b62b3859481c3 0x21d23b3c3551a39 0x15942b3892b16ae 0xc2c59f485781c2) (w 0x38433888c70212 0x50c09c841902e2 0x120246fcd1101c2 0x246e070891d07de)) (q (w 0x19b42d78619124d 0x16ca48fc5f10b42 0x17cc66f891b0556 0x38448f892306be) (w 0x34ea1afc5a111be 0x344c1af892b1a6a 0x237c48e84810786 0x16bc2d982ab01c2))) (q (q (w 0x248c07087670b42 0x34721afc5f10a32 0x107459084f910ae 0x143c487890b0bc2) (w 0x34441af89170a2e 0x244c28c831c86bf 0x9441a5431d86be 0x1d9e28c8d6286bf)) (q (w 0x42c55e8b4b1679 0x19c4463830b06aa 0x215e20280e1123a 0x347446fc10b17f9) (w 0x1d9c493885711ea 0x22ba3b3cd1101c2 0xc7407087671aaa 0x248c55186b290af)))) (q (q (q (w 0x354c21a891310ae 0x50c09c88af1862 0xc7618e80e10ece 0x1ace10f80f70659) (w 0x20d23b3c3f7069d 0xcaa42bc31d1a7e 0x87c52548f586a6 0x13bc2d9491786a6)) (q (w 0x247e1f88b269237 0xbd414a8a81155e 0xc341944b218602 0xbac17b4b27843e) (w 0x934177828285ef 0xf5c1ed89ee9713 0x2ed6019822a9767 0x21525f0c5af054e))) (q (q (w 0xb041214cff8772 0x2732121c5c10b8a 0x4441964d078b42 0x1632687c30b06ae) (w 0x1baa2c6c2950752 0xce2688c4df01fe 0x34664ca8d138252 0x9ea68ec3790529)) (q (w 0x9fa68fc031004e 0x348603f821905f2 0x341a312c6250b69 0x159427d4d078bea) (w 0x34b644f8b3c9a47 0x226a698c6751119 0x26bc57c4d358ce6 0x2be269dc76d1a73)))))) (q (q (q (q (q (w 0x226269fca710ffe 0x87444581950a22 0x5540a68797167e 0xd5c1858aa3112e) (w 0x2d3c4de84fe9a83 0x45c69649bd887e 0xd5c0b4816701ca 0xcac06a87969a5b)) (q (w 0x26f444e4d438fea 0x18042fd85731136 0x12c0aa8283112e 0x2cfa6a2c117040e) (w 0x50c09c8797020e 0xe0c06c4d478616 0x94414a87970b46 0xc2c44f8217049e))) (q (q (w 0x354e28a889881b3 0x3546aac1130f2d 0x65e0cb81629abf 0x9e41f78d451149) (w 0xd5c5a9889f042e 0x9e60a7886b00ae 0xe740728117032d 0x1b0c4518111109a)) (q (w 0x35541ab8b530786 0x2b645f8419781aa 0x1764301888b00ea 0x37c1bf8a6897e3) (w 0x168412b8797052a 0x22745a983470452 0x17ac2f283c31136 0x1cf43ba826d0812)))) (q (q (q (w 0x1d40b387130e2a 0x2af4102889f040e 0x2a8c185832b0716 0x29a608b819706ae) (w 0xa0c388805f1a59 0xfbc20489fb0ee2 0x227c1a383c306f2 0xe2c20283570616)) (q (w 0x27942d18ad69a5b 0x15c12482510f2e 0x222c48b821d1a5a 0x2af41958bf114d2) (w 0xd5c08b81971546 0x34d445141978616 0x10fc4c449e58d86 0x1b4444c8a6980ea))) (q (q (w 0x8a43cb814910d6 0x227402b8d4113ca 0x224444f89bf04ae 0x15c6af8aa3032e) (w 0xd5c18580571a86 0x21343dd8c708da3 0x15cc35481110ffe 0x1e5c0aa88971aa6)) (q (w 0x21ac3fa832b01aa 0xf941f388a5137e 0x1b441a38b290786 0x228c1ab830b113e) (w 0x1b460cb88910d86 0x15c13c8cf30505 0x3543cb8b530096 0x227c3fa832b0652))))) (q (q (q (q (w 0x32e213cc3570616 0x222c13c89bf07ca 0x227c0cb88910da2 0x29ba0cbc3570616) (w 0x26fc5678aaf01fe 0x65c3618b43113e 0x93c6aa83570616 0xc2c5578a6f0696)) (q (w 0x2d0c56786c3137e 0x9e644f8357032e 0x179421f8bad0ed9 0x81c28688970812) (w 0x44c3cb825b113a 0x29bc13c888b01fe 0xe2c4df8aaf1122 0xd2c5a186c3113e))) (q (q (w 0x2b3c1e183570616 0x87c06c4279832e 0x167c530889881b3 0xb945d5459f898e) (w 0x6c406246d180de 0x26bc1a141b18192 0x1034366876d1132 0x14c2cf81b105b6)) (q (w 0x201c07d8797009a 0xd2c06c888b0da2 0xcac07287f50652 0x22941e1830b04f2) (w 0xa541f6886b1696 0x2b3c44f83571686 0x15b42ca40d9832e 0x22643dd853d0b3f)))) (q (q (q (w 0xe7420486cd0eea 0xfb443580d9109a 0x8945a58295114a 0x1b0c45183c3113e) (w 0x2d0c18582790652 0x34d40cb8acf06ae 0x34d206cc6c31146 0x22441f08295044a)) (q (w 0x65c5a18acf01b2 0xc2c13c8329113e 0x36636188a306ae 0x20aa0cbc50d112d) (w 0x300a06cc0d90a32 0x26b213cc205040e 0x5544f8484d8226 0x279633688a0935b))) (q (q (w 0x19bc44d49f181b2 0x36445085ff15af 0x21ac09f8b3c9757 0x1fac3bb840907aa) (w 0x2244195838b0cfa 0x227c35088df0216 0x176406c88a10616 0x20ac1aa89f11146)) (q (w 0x237c35a88a491bf 0x9e246fc9f11146 0x9e633e87eb0e82 0x237c5d5888b0bb2) (w 0x27fa46fc0d91142 0x2b5a4f8c353020e 0x21343cb4bab922e 0xd2c12780ff17e3)))))))) (q (q (q (q (q (q (q (w 0xa02601c3530616 0x2292696c21d004e 0x33cc1f7889116a2 0xa0c4358327042e) (w 0x12c0a788970502 0xd14696879702aa 0x45c1a988df113e 0x15c5f8434581aa)) (q (w 0x300c06a8345068e 0x2d421a2c3530616 0xd145d547978246 0x21321a2c0d91142) (w 0x2b5a435c3530616 0x95c589489f9a8e 0x2b5e2f6888a91bf 0x2c4e06c88a1068a))) (q (q (w 0x7fc4488a5d0811 0x2974039880694bb 0x26041e1810b02f2 0x9b402f87770616) (w 0x228433e87eb0e82 0x2c4c102820701b2 0x227c1aa83451116 0x81606c88a106aa)) (q (w 0x20aa403c5650d49 0x364450820504f2 0x36658983451116 0x286a102c06f02d1) (w 0x186466d42798ec2 0x178444d889d043e 0xcb21a2c5d90bce 0xd1456b47618cd2)))) (q (q (q (w 0x4a419d43458cfa 0x226e1128ad09117 0x65a1a2c3451141 0x223c1038a410aca) (w 0xf3c363889901b2 0x1f841a280d9111e 0x223c1038a1b132a 0x224435a88a501b2)) (q (w 0x1d8c35341978d92 0x19842844345879e 0x10e45bb47638d62 0x81e103888a9123) (w 0x29c469186bb1149 0x20ac09482070eca 0x225c28a88990a32 0x36606c888f0a1a))) (q (q (w 0x1662103c3671349 0x9345ca482b899a 0x223e08b85089117 0x2c9a133c1ef04cd) (w 0x279244bc3610742 0x3660cb88a301b2 0x12f457241979a62 0x228244ec5d11133)) (q (w 0x18d465d489f8ce2 0x229621c8a509143 0x65e0cb86c31145 0x4a4451cd0d1a45) (w 0x27961768afe934b 0x150252ec3d50811 0x65c44f4ad7890e 0x228206cc0d9111a))))) (q (q (q (q (w 0x17c23341978bee 0xc7618e8834911b 0x27fa41ac35716a5 0x176c2e2489f86a6) (w 0x27fe2ed8bf49143 0x1aca589c5f91711 0x17e444546b386ce 0x246634189189117)) (q (w 0x31025a2c46f1689 0x140464b5183ce 0xc3c359408b8116 0x125424c81bc811b) (w 0x3640758bbc8933 0x2d4e2f68cc48d67 0x2dde11e806104d9 0x13f25c4c50d11f1))) (q (q (w 0x2eae21f8b95823a 0x36417388930ea5 0x224e1ba83368ea7 0x17025dec2bd0b85) (w 0x28dc3f04bf1887e 0x300e0948164946f 0x23c44b98b57110d 0x13ea620c8d9108e)) (q (w 0x10fc27e4cc5823a 0x34c6270850899e7 0x85269ac12d0675 0x332c58a4d418532) (w 0x45c4de4ccb8216 0x35165b1896e9a87 0x35143398b6312a5 0x19b44b24d47875e)))) (q (q (q (w 0x8746a383309aa7 0x35542ff86f09aab 0x42c10e8b330a32 0x15642794d5586c6) (w 0x357e238847d083e 0x25a26b0c43709e5 0x159c49e4d638ce6 0x15944444d658ada)) (q (w 0x351a6b2cd6510f2 0x354c5874d478a32 0x9ec17582f71acf 0xcb43348d5f00ae) (w 0x5bc6a3808d043e 0x14646aa83630216 0x35a61d683a1075e 0x9ec1258d67137d))) (q (q (w 0x357c03d81790826 0x23410f832d0cd2 0x14646aa83630216 0x357e6b483ad075e) (w 0x172536c4cd14d9 0x359e16b863f08a2 0x284a6a3cd5f1a8d 0x239c498887d0262)) (q (w 0x19bc4b24d5f8cde 0x34dc6b5c9511ad3 0x35b628c810b1a8e 0x20c51f86590505) (w 0x35163368d449adf 0x23bc4108a6d12e1 0x14c46af8a6d910a 0x19a469b843709e6)))))) (q (q (q (q (q (w 0x14640858be70656 0xd8c28786c11aca 0x10fc26689c09abf 0x351449c895d1042) (w 0x1ec5898179022e 0xb4c6b78d5f08e2 0xc3c69b8417143e 0x146408583630656)) (q (w 0x1b046b286c9060a 0x14f44324d458a1e 0x7fc5b1896f14da 0x1b243608d4503f2) (w 0x14645f38d371aaa 0x99c195830d052a 0xcc410b83051ada 0x29b61b18d470216))) (q (q (w 0x13ea6a2c66f127d 0x251a6a3c1310ae6 0x42c69b8d559a8a 0x25226afc51914da) (w 0x357c1d78d6d8cda 0x29b628c8a6d128e 0x2c226afc66d1275 0x23d2584c5d70c1e)) (q (w 0xab468e48f58616 0x27a40dc81bb05a6 0x15bc35249e983ba 0x26164c289aa9a3b) (w 0x59a332c66509e5 0x121c2ca4d6f8246 0x3645494d718b2e 0x2c4606c8b109527)))) (q (q (q (w 0x1b6a36bc0d90dad 0x36437446db81b2 0x2a2606c8a888dd3 0x1d2a372c0d90dc9) (w 0x3643a6474b81b2 0x1d1e06c87468e9b 0x1d0a371c0d90dc5 0x3645c7474381b2)) (q (w 0x12be06c84ae971f 0x313a4f7c0d913dd 0x3645f14c4f81b2 0xa2606c828897c7) (w 0xa606c0d91819 0x364617400381b2 0x2dee06c8b7a985f 0x33b2656c0d91959))) (q (q (w 0x3645d94ced81b2 0x2ece26489ee81b3 0x35ce422850f1271 0x35d628685191071) (w 0xf541a14d739ae6 0x35de6b8846c8687 0x35e637287330489 0x2b5c3c7c78f0f55)) (q (w 0x72402081ca8f57 0x33c06881c88083 0x18c454487d28393 0x25dc52884ad0882) (w 0x35ee17189ee95af 0x168412885f50ba1 0x2a5e16d8a969afb 0x20026bfc4cd1045))))) (q (q (q (q (w 0xf541a18c5f98be 0xaac151865c8687 0x36062b286aa8557 0x3c004800d0fd9) (w 0xf146274d83928a 0x7026c2c409081e 0x9f20dfc1bf039e 0x17520e7c2830052)) (q (w 0xd545a14d87953e 0x89e11385b69b13 0x362e2b8843b09f1 0x3636145828f0779) (w 0x174a6c7c3531535 0x2aaa6c8c253089e 0x18c26c9c5630aba 0x92453a4d95857a))) (q (q (w 0x29d61ae834d0692 0x365e0838355167d 0x2726ccc3ef0d61 0x277c4ba409d8562) (w 0x277e1a9884c8563 0x25926cdc11309e5 0x13c5724d9d8ce2 0x36862f885d09b3f)) (q (w 0x25a2274c4e90cd5 0x16c2e74da38cda 0x18443078da58ba2 0x96c1d885d69b4f) (w 0x340a6d4c6110c1e 0x19c446a4d03889e 0x4e40a1876a9b57 0x314e2868c529b5b)))) (q (q (q (w 0x25946d7c6c91b45 0xf7419e4db18d9e 0x51c44188ed0476 0x9ba6d9c1170282) (w 0x11fc6294db58476 0x25a223ac47508f6 0x4a450a4c538cea 0x36e61858daa9b6f)) (q (w 0x25a4431cd4f10c5 0x36f621c85ce9b77 0x36fe2d88bb50b5d 0xd26e0c10102f1) (w 0x16d26e1c091086a 0x4b427d4dc5886a 0x3dc083876a9b8f 0x40c07b818e8ed7))) (q (q (w 0x372e36689449b93 0x3736308860f19ae 0x210a6e7c6c71b45 0x1d0413780750a1e) (w 0x37462f6867d0fd6 0xb6c6e8847b15c9 0x8cc6e689651176 0x183c30885d11b4e)) (q (w 0x374635a8da29b9b 0x173a69fcd3f09fd 0x32126e9c6110c1e 0x343427f4c858252) (w 0x37346e94dd58aca 0xc2c1aa8b149b9b 0xc2c1aa8cca9ba7 0x375e33789509997))))))) (q (q (q (q (q (q (w 0x37662fb85f11ad5 0x17d46b54dcd9b9a 0x16c26b5cdcd0bf6 0xa4c148895113b2) (w 0x1faa4ecc6110c1a 0x276446a4ddb98c6 0x37346eec6710cde 0x35ac66b89651bbf)) (q (w 0x35ae30889450c1e 0x184c1cb83951b75 0x375a6ddc38b0c1a 0x375e6e68ddf0bea) (w 0x369c2e7851115c9 0x183c6eb89650bf6 0x35ac6e6861108f6 0x35ae21f8cf08a23))) (q (q (w 0x369e4b685870d61 0x220a6e6c30b068d 0xf0c1e683cf1b4e 0x25926d3c60f0c26) (w 0x377e6ee8dd78d76 0x37866ee851512c9 0x378e1c683930e99 0x235427f8dbb13b9)) (q (w 0xd1c1a6830b022e 0x27766d8890305b6 0x1db46f2c99112ed 0xd744ee83c3081a) (w 0x159421f8c8511da 0x143428c89371086 0x240c16d8de1128a 0x2594288895b1b62)))) (q (q (q (w 0x37766ef896d1bba 0x315a6efca8918c1 0xf0c62a4c5780ea 0x159421f88ed13ba) (w 0x256c16d8475190a 0x146442186810a22 0x27766e58db11206 0x1bcc6e5c23b1435)) (q (w 0xe6c4f74de18fd6 0x25126f4c3911bcf 0x373e4ee89651b9e 0x8f4067801f171d) (w 0x9bc138816702d2 0x37ae2f180751b6a 0xc2c6f6cdbb11a9 0xf0c6dc834e9bdf))) (q (q (w 0x36c46f789029b73 0xd2c1aa8dec9bdf 0x36cc6dc84071bde 0x28cc27a8deb1086) (w 0xb6c38b87410eee 0x19f43f586f3123a 0x25946ee88bb0bc6 0x256c6d8890313ba)) (q (w 0x372c4764db38a22 0x19f43f586f31b66 0x14444ad88bb0bc6 0x240c4ee89651bba) (w 0x356449b4db39b62 0x19f43f089911b66 0x27744b285e31b9e 0x377445d851112b6))))) (q (q (q (q (w 0x27746e8896c93bb 0x111409984fc9b67 0x25b46d98dd689fb 0x261a32dc65b13ba) (w 0x1d413849dd8246 0x36e604880c29b67 0x19f2660c3c31981 0xc2c4764dcb9bc2)) (q (w 0x23542068da70cd6 0x28243f58dbb0eee 0x184430984db0cfa 0x17846d8890305b6) (w 0x16c26d3c51112b6 0x1844306827704e6 0x8cc5d642778cb6 0x256c21f85e10cb6))) (q (q (w 0x369c49b85270a22 0x149e288895b0bc2 0x11525d6c74d0fb1 0x13a45514da780b6) (w 0xa4430982610616 0x259413985110c22 0x25b2139c65b0a4e 0x240c16d89e10d76)) (q (w 0x93c47682331b62 0x149c4b2865b04e6 0x13a66508b4e84e7 0x259218cc319081d) (w 0x103a4f0c5270a1a 0x256c16d8dbb09d2 0x240c32d82330a22 0x254413988d51b62)))) (q (q (q (w 0x9ce4f0893704ee 0x15941378de50e6d 0xb6c23a85e500ea 0x25b436689450466) (w 0x1464421895b0d76 0x149c4b285110cb6 0x1aaa139c2731176 0x159409483cf121a)) (q (w 0x23543618c5284ef 0x13a63618d6288eb 0x144612186e50e65 0x256c26385e51471) (w 0x335c32e856500ea 0x14542868945126e 0x9cc308860d0c1e 0x109c4b685191086))) (q (q (w 0x25444ec85af1176 0x1aec308860d09d2 0x16fc520447588ea 0xf3c13b85651baa) (w 0x28bc4bb45278252 0x196e2b288070ffa 0x25424f0c5650b25 0x11d623a85fd09d2)) (q (w 0x103a274cc6b081d 0x24344ed4c538472 0x321a635c3cf0252 0x288c1384c87879e) (w 0x15422a4ca1881e 0x367623a8d9c9ac7 0x22ea6a9c4751aa5 0x36bc4814db193b2)))))) (q (q (q (q (q (w 0x2df26d7c47512ca 0x18ac3524dbb8786 0x846174dcf8ad2 0x1ba43c0842e9ba3) (w 0x377621c8c269baf 0x37b621f856f09f1 0x9c23e5c6e30f95 0x133a6f7c20f05c2)) (q (w 0x5244db44cf8f36 0x218a3cdc4df0626 0xf24204838b071e 0x1662431c60d0c26) (w 0x26de2658467091a 0x15b462e8c4f1bd5 0x11d44b2891d0c0e 0x110c37381349bd7))) (q (q (w 0x10242318c4f079e 0xe2c2138a5d081e 0x1654298869f09e6 0x24dc26d88631bd6) (w 0x183430386131ab2 0x1d043bb86b512da 0x33c07287e11322 0x1fac38b816702d2)) (q (w 0x1fa43c587bb136e 0x22ec03a85ed0cfa 0x210c6d7847512ca 0x354c4b486c7128a) (w 0x4d46ec895a826b 0x1140108dde826b 0x131c61384670b2e 0x33c4db81350cba)))) (q (q (q (w 0x1e2c3dd816702d2 0x19f43f587e90e2e 0x25b44a280750bda 0x181c30786b50d8e) (w 0x210c139891d0c1a 0x354c4b4847512ca 0x11d46b441359176 0x17fc4ec8daa84e7)) (q (w 0x183623a896512a2 0x1ac03186db0ea1 0x9cc306461385ce 0xf243534135826a) (w 0x183603a846684e7 0x1ba2373cd9d11a9 0x1f823a8c11d024e 0x1645724843979a))) (q (q (w 0x2356592867c90c7 0x1cba421c8430cf9 0xf0c20449518e86 0x25464a8824492d3) (w 0x27661e983c90e95 0x2a22592c5170269 0x9ac13781330032 0x3654160833d1a6a)) (q (w 0x2aac3a487d10c62 0x1d04379891d0c0e 0x5e403d80b48033 0xd9c23d8291040e) (w 0x298c0ee8dc9026a 0xa4c1fd813508fe 0x2c944a240b58522 0x4d44ef8dac840f))))) (q (q (q (q (w 0x179c6d842918616 0x176423a89650bda 0x251642c81788527 0x173c6d485f10ed6) (w 0x29444bb843912b6 0x1594308860f027e 0xd544c8820712da 0x2eca307c30b026a)) (q (w 0x2df417082dd1ae2 0x181c1ea8a3319b2 0x81c2b28c13123a 0x165c266881e8c23) (w 0x1844441860f03da 0x1fac3bb8565026a 0x1fa43dd87e1135e 0x2594103896d0cfa))) (q (q (w 0x62307c8bb08ea 0x2df452884ad1ae2 0x23b46f083cf0d56 0x26443f585650c1e) (w 0x1fa43dd87e1135e 0x2594103896d0cfa 0x666d788bb08ea 0x256c33e8de50fc1)) (q (w 0x4d41b3830b06be 0x25b42b280190522 0xa4623a8965040e 0x35c462a8d7b103d) (w 0xb0452881ed095a 0x376c3558b7d016a 0x351c1e781171106 0x304c14888ed1902)))) (q (w 0x4d448e8607080a 0x11fc23d858f0b16 0x26bc4c8856509ea 0x19f43f487bb0fc2) (w 0x11d44b2820712da 0xb58032 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,1053962173398220933),(6,1053962173398220935),(7,1053962173398220947),(8,702641815212294172),(12,9372004434873961742423),(18,515044718053547161499015979150),(32,10551960982613777399815),(69,92369178460297),(70,1031423831812808851),(78,1067465272343003277),(90,9372004434869666635841),(108,2576128490155799620174094440783916),(109,981886983952621719),(112,1491011),(154,1925272),(157,689133764974657566),(162,9371635123209427206198),(172,1121523314164293729),(173,7896021713497137275014),(200,138555311210687),(202,8412530502476195242009),(203,140204444541154),(213,125356406186036),(216,62870636581021727692275848),(223,67405731857672160349945996),(228,10551960982613777358867),(231,8560118009301034123397),(253,725165861937872926),(258,1261030437329993745),(259,1925216),(266,10773348927599370608644),(275,8707908163811694452869),(284,176473294143496),(289,886453928013460628651850924038),(290,10847144907794660253702),(291,10847144912193109417990),(306,2287643984011888607240),(307,579414275993158905325264560281),(313,1720444884026400827),(315,38387453493357689371549721),(316,1337638912679927846),(324,307041168527758110209454997532),(329,15772065897),(340,68916557090809215412502669),(341,1071984268623061157),(344,1400655222267109407),(379,1053948428160475305),(383,128655813984433),(394,1148542163887808659),(396,11806208970290171781141),(398,548888),(417,572010483352567839),(418,1400689310483095607),(431,8523224525002509721750),(434,9187347846801680384148),(443,544758600885731275451612209160),(450,1044961022799421573),(451,124258908332187),(463,1589840494832894014),(465,1053948428361777309),(468,1139539361270186141),(472,896317493198864519),(477,194072325898302),(479,9298023808193998979227),(492,1720444882952609823),(497,1053948428495978655),(500,1148524020133961878),(503,1148546560659218604),(506,9298023808193663434908),(510,1144019871287656606),(512,1044962122310688903),(524,80273342496835),(527,108311694327940),(528,109411205955716),(529,116008275722372),(530,124804368744580),(532,1860056471401144375),(534,12101532542244747280389),(535,1459221259950268420),(539,125358017388676),(547,12027736550504854511622),(552,126458200178887),(553,10920927384338228887577),(554,126457663250566),(566,15053020595190753755202),(568,112709740839044),(570,2040043),(571,113809252466820),(574,120406322233476),(576,70730683699002957085638806),(588,7564052382712339865754),(597,12987985065750416711748),(599,519972560299795235629690440237428496515116),(615,262472305868950137102397882384),(628,3579091739246523285552),(638,1540287703248461831),(640,3468379737509561810964),(648,59485062437010571816014483202435497988),(657,4685968442362645954608),(658,1144052860663341242),(659,38387195238940657437827097),(661,292768064666525718),(662,1585320401323089951),(683,9335169515514481582200),(698,2555846082063747991168796903096350),(710,76473266007791356970631325),(719,1585336894333091871),(721,15436906723),(733,1044962122512498852),(740,9371909852130196578344),(741,137454121574547),(770,1148555359436914878),(774,12101532530699741241369),(777,1338760365869130634451910846971913),(779,1639370194458083372),(786,8449626711987856973988),(787,1135037413527748780),(792,1648378493358686254),(793,1648386740299874350),(804,1144045712428351662),(813,572017632728588375),(818,124809335308436),(828,1819522427232485428),(839,1144052860663316666),(854,3088737),(855,120960708673605),(857,14942159953224739758086),(859,1040457422433755271),(860,69277555032128),(866,38386973864503722820165663),(872,2398355975300804935697),(875,1751936540138848260),(876,4685909874125201203225),(877,1769950938648330244),(878,1148548761762881695),(879,136901278285876),(880,227053312335894),(881,1751958533056086060),(882,1823994134176776196),(883,1925300),(884,1842008532686258180),(885,7748447747163028619411),(886,226505905651804),(887,1544791853705510950),(888,1044961022799282309),(889,3547447),(890,176478126571600),(891,1265568675265019912),(892,3318031),(893,3350799),(895,3481873),(896,3547409),(898,3252501),(899,1585336894333083677),(900,136352394887288),(901,1143998427991883828),(904,3449113),(906,3514649),(907,3547417),(908,3350811),(910,3416349),(912,3547421),(913,106115154485405),(914,4685896367174139985942),(915,3547423),(918,3350821),(920,3252519),(922,3350823),(925,2892073),(926,3481897),(928,3547433),(929,1769972931565568044),(930,14352044320389790793794),(931,1783483730447679532),(932,14499618272979467206722),(933,1819512527466643500),(934,1842030525603495980),(936,15089828501747556081668),(937,1176501089039917271056484411686916),(939,11252991316006586122306),(941,2531609),(942,3449141),(944,950360688592978068),(945,77077802650529023699435670),(947,9408663734191356371094),(948,31435871654534059164729352),(955,3547457),(956,3187055),(958,3252549),(959,3318085),(961,3252551),(963,3449161),(964,3481929),(965,3514697),(967,12876304794493026664514),(968,14942340130748496445506),(969,4685896363325849280520),(970,3318109),(971,572004985794191385),(972,80273342496875),(973,100615985537171),(974,63475173286816934754680979),(975,1855551772463710237),(977,2398346971949840908296),(979,756685010740740136),(980,89464348038150891455676424),(981,2515281262251981717995589676318748),(982,1026900988382969956),(984,1441187618913329169),(985,864771401797632064),(989,3514721),(990,1134987379439861884),(992,1071983720075149383),(993,3449191),(994,3481959),(997,1643872141999194156),(999,1143994578694602878),(1002,963850593599782998),(1005,819735405523927094),(1006,1035908187637710950),(1007,684627416702812184),(1009,3449209),(1010,1071984270167023814),(1014,1008886589873487968),(1015,810728206269186100),(1017,3416445),(1018,1121499673590669445),(1020,3137857),(1021,657604719426961424),(1027,1720444884026662999),(1033,7268863929193220677766),(1045,193520556802065),(1050,1121500773102297223),(1051,7084373967159050666048),(1057,572023680109625406),(1062,828761849185247365),(1067,8120721449),(1068,68915560935102388437680265),(1073,117661570228375),(1077,100617462030469),(1083,711649014467035166),(1093,127006881996969),(1094,1477256001304002628),(1095,999917328870719511),(1096,968389378672681031),(1097,1396149423549374502),(1098,1117012568181407864),(1099,1031430430090764457),(1100,131406002446470),(1101,9335097462319832539309),(1102,70126220951341722831732870),(1103,824258248953725061),(1104,13208413748962578186278),(1105,4685909891719199383574),(1106,1540340482491293783),(1111,887309742174822532),(1124,9150409303414520447096),(1130,544992735825420310),(1135,8781695141208258961583),(1136,1396163717603188767),(1146,846777347407683732),(1147,238048428613654),(1158,210560637919254),(1160,69824827285535),(1162,623990997887383082222459519124),(1163,1031424932129874068),(1164,77078282130749907755303060),(1165,1044961022799282325),(1167,77078245219249011094184093),(1168,77077654905422054654574742),(1170,1116972980930379896),(1172,207262304419900),(1174,1035926876180766772),(1186,4624845006277499011746055524106388),(1192,262474118076930293647676858374),(1204,175934678769724),(1210,1441187618913443871),(1211,188023401332823),(1212,626473226892776309469433274421),(1213,1261037034399662085),(1214,2892057),(1215,3579091739243838603272),(1216,855785096552554646),(1217,1441187619047546897),(1218,103674760797668853661835295),(1219,3468379737509561810952),(1220,3579060201952221798408),(1221,12618009843414641926169),(1222,7121289988699581522068),(1223,869294245831483545),(1224,3383639),(1225,2810185),(1226,3383607),(1227,4685720713594532995080),(1228,154485544902678),(1229,279253415144636436),(1230,1720444883153903647),(1231,7564052382712138514580),(1232,2629913),(1233,1071984270166614182),(1234,4685909891719199383577),(1235,154487692648470),(1236,423386195406536712),(1237,188574767759422),(1238,7932928714643804070023),(1239,3383679),(1240,56826191963905616159858828),(1241,292768064666525734),(1242,572008835561537558),(1243,12987985065750416695304),(1244,1067452076055625780),(1245,833265441161150488),(1246,3800484194429417340950),(1247,1053948428361834670),(1248,3579091736498750930966),(1249,3137889),(1250,4685968444013859700798),(1251,9408668240540568117398),(1252,1139538264443338948),(1253,436900847076171846),(1254,8560329705973257527465),(1255,2892097),(1256,176478126587984),(1257,29319919473864323361112112),(1258,67962582286406772106685809587392741382),(1259,9408668240540769443990),(1260,14905541226988472623148),(1261,1720444882952658999),(1262,3468379737509964488712),(1264,12987079838376689066064),(1265,57429843203460139597349006),(1266,62870599741582824055120008),(1267,84122639171612),(1268,38884422116382780138394144179387285652),(1269,756688860037414952),(1270,1116976830227611700),(1271,262470492037476332793191841836),(1272,824258248953766021),(1273,846777897163399315),(1274,103366442524819),(1275,109413554888838),(1276,833250047327371304),(1277,1053947328648847525),(1278,3416373),(1279,13208413748962577801223),(1280,8781695141206178586793),(1281,9334881264245931221140),(1282,7010591510958125162646),(1283,572004985794330655),(1284,544992733879042096),(1285,3383655),(1286,9335052421375286984858),(1287,1144045712428294318),(1288,227055460081686),(1289,436900847076171798),(1290,227052842434582),(1291,153934379556886),(1292,125354527137816),(1293,1396185707835744294),(1294,226503757905980),(1295,7121289990348647751840),(1296,571992890830938150),(1297,2629929),(1298,9371954918370892693659),(1299,5152286701149998147341654684778638),(1300,1017933926403367090),(1301,274854729019115366590001463342),(1302,314467903397401868480129982505),(1303,3449175),(1304,3137879),(1305,1441221704109391903),(1306,824246153520529555),(1307,207264250781766),(1308,3837359668177857445896),(1309,3837359667078345834504),(1310,3837359668177857462280),(1311,7674606730971398152334),(1312,572008833883758630),(1313,1139539361270243502),(1314,1139526167600537748),(1315,3449129),(1316,3837346153530684653636),(1317,828762948898160788),(1318,136899399237656),(1319,66499000599473590939918484),(1320,1540300898059345990),(1321,70124486732194071404748933),(1322,1139531116677685405),(1323,226502146990102),(1324,1441221704109449264),(1325,1139534964633067667),(1326,1441221704109490207),(1327,572010484359217183),(1328,572010484359241759),(1330,70728949673533180117958804),(1331,138550679355445),(1332,3800466176179530096665),(1333,1724931989905834064),(1334,1008912431551160473),(1335,623979815286658158755778363540),(1336,3514711),(1337,391851654179504150),(1338,75264266203021708254060694),(1339,572008834085085222),(1340,194068164886588),(1341,3579091739246523301948),(1342,188572754493532),(1343,2398346971950914674710),(1344,140204578291884),(1345,138555176681568),(1346,31435023104310517017395208),(1347,153941761531912),(1348,1787965337157812228),(1349,12101519014403300991001),(1350,67102393593621030745907350),(1351,1261030437330010129),(1352,1017933926738911410),(1353,945824577319972456969926090796),(1354,153941761531924),(1355,1071986469256175665),(1356,1144039658134380649),(1357,846777897297813668),(1358,66497856775239681491239059),(1359,8634116660276118233255),(1360,8449437548707872874653),(1361,1121496924677243028),(1362,3837359667078345818120),(1363,1044961022798503973),(1364,12101532525202183102489),(1365,14610298737421724516418),(1366,138555176222816),(1367,1053946228801650845),(1368,1143993478645817425),(1369,139654687867004),(1370,16711139452),(1371,75566055071195379098968221),(1372,9408830389920510238877),(1373,756695457309204614),(1374,828761849185280148),(1375,180871340670984),(1376,1860056469454905382),(1377,66497856775238581375606917),(1378,1121499673590669476),(1379,154485746286640),(1380,92368640614409),(1381,154487894016080),(1382,3579082725447514095624),(1383,1121500773102297238),(1384,9335097462319832473764),(1385,2398324448454548594696),(1386,1400689309610598431),(1387,56827072960676825969641404224938065924),(1388,163279154626568),(1389,139654687866976),(1390,1261038134985170951),(1391,153941762449433),(1392,11437274089914821238809),(1393,572010485164728390),(1394,117661570228358),(1395,139654889193525),(1396,153933305774085),(1397,62870636653085369849487502),(1398,1261037034399776787),(1399,7674624745369370738828),(1400,67102504256071074493677710),(1401,138555176222784),(1402,75264413966151874183225470),(1403,1441220604597764125),(1404,1720444882482896927),(1405,163279154610184),(1406,10920940892388331929625),(1407,62870636662092569238446216),(1408,3137895),(1409,1144019871287582878),(1410,1121523316177813670),(1411,963857191877664901),(1412,77077544414117043620905126),(1413,9298023809294114586780),(1414,9150553435095270719608),(1415,869298644079460476),(1416,314470321470415540720478142508),(1417,1040432680737775752),(1418,828761849185206425),(1419,828762948695810071),(1420,846777897163571353),(1421,71937838568131166416920721),(1422,1044962122310148135),(1423,8523251547150365376687),(1424,77077654891907955962388625),(1425,1612398074985766950),(1427,8449455565305607004329),(1428,9408708773487305965734),(1429,846777897163235461),(1430,66497856896837421320347796),(1431,31435871776160389450563592),(1432,1022420481855627428),(1433,1022418282630906004),(1434,127008962560166),(1435,12101532530699741241361),(1436,8523224525002509566087),(1437,67102393539577835217404049),(1438,628944269201799122708841283732),(1439,8449437547608159715461),(1440,1076461478293684399),(1441,828762948898250902),(1442,623989487800123290906336002184),(1443,963870386419851397),(1444,1724930340168450070),(1445,77077654905422054855901334),(1446,66497856797758229383905413),(1447,1612345298226176038),(1448,38884401829038040719894438059518861447),(1449,126455112474729),(1450,7121271975399778410646),(1451,1148518522441425049),(1452,9297978755151536250903),(1453,8486322015906839584791),(1454,11437373174605322436639),(1455,1026920778719633462),(1456,138553766936697),(1457,16913301625),(1458,125356406153316),(1459,15302295673),(1460,1026919679208005684),(1461,572010485298987070),(1462,120960373129285),(1463,8620494554384228386983874224488456),(1464,7047444454062500708488),(1465,846777897163571333),(1466,337597995446056364462690448302451536887956),(1467,89464348038143194538647559),(1468,9150454357554480742416),(1469,14647012062339038109700),(1470,1720444883154198590),(1471,1139540462862303411),(1472,1261023840260128773),(1473,1585320401323122719),(1474,1072087508416986776079123554312),(1475,140204376555640),(1476,136902083264576),(1477,7932901679850289528979),(1478,968373436358566035),(1479,212945636025492529259076435972),(1480,9372080983420290474079),(1481,75264044833085625088704680),(1482,1540278906014343187),(1483,9187518998430524686487),(1484,1396149973036507155),(1485,4464580466589988847624),(1486,887303695062114436),(1487,869298094457921700),(1488,77078171589914098054824056),(1489,9297974246605583335548),(1490,139653278580857),(1491,125356540370998),(1492,125357211459648),(1493,1540287703248216083),(1494,1652879341253935148),(1495,13208337187766832390185),(1496,14093884489946423025695),(1497,2150175605558518084890695901233196),(1498,887308094182588581),(1499,10367538566328553340936),(1500,125358687854678),(1501,9150589481488032718968),(1502,13208337187765423038502),(1503,62870636594536924620849285),(1504,1144034165945630846),(1505,435807185773826451725500874887),(1506,869299193969549462),(1507,544992731194376212),(1508,869283249304879120),(1509,1396185707164459033),(1511,68916889231285583149793437),(1512,136354743689336),(1513,138555109965944),(1514,9150553421901131186296),(1515,210015244132399),(1516,1720444882952527919),(1517,1477288986652753928),(1518,614076294861681134167680811156),(1519,89464347758918367367462917),(1520,584377824689863841435209760933),(1521,32038895664264827462058000),(1522,1396185707433091110),(1523,869298094457921684),(1524,8634103167071704154309),(1525,3088713),(1526,9298127387684947132540),(1527,1396146124343336982),(1528,1612349146718330967),(1529,122060220711062),(1530,1612345848115683335),(1531,108210667240147475707183151),(1532,13209454081026391023695),(1533,869298644079050780),(1534,1139516820879220884),(1535,18858582120),(1536,9298163434072474353694),(1537,10330568524683177787400),(1538,119687567288490562035482690),(1539,1139516820879220900),(1540,139100435251254),(1541,100063880151094),(1542,168797668150216573936684183442075429158916),(1543,8322048064),(1544,210015244607582),(1545,1720444882952659003),(1546,139654956302400),(1547,8456732736),(1548,138551418142844),(1549,10551960975468025602070),(1550,544992731194376200),(1551,19932323944),(1552,4464580462741496823816),(1553,120960709066900),(1554,1396185707835744278),(1555,12101532530699875459097),(1556,14094897809208430542927),(1557,1720568580225638479),(1558,1441221708136063035),(1559,19949194611138482535448580),(1560,108312969494662),(1561,1441220604597854239),(1562,12101532540045589946385),(1563,120960708026389),(1564,990910128676315293),(1565,7932955736241568268447),(1566,1720444883154100286),(1567,66800715437450194964250757),(1568,76166975773704256911294488),(1569,7637744768021773295756),(1570,1040449725315408017),(1571,269902968788186869195566759980),(1572,1837529677708247086),(1573,194065480204296),(1574,572008834085142588),(1575,14905446628855839596585),(1576,1044962122311065775),(1577,2398346971949840891912),(1578,572008834085142576),(1579,31434469665959508711882777),(1580,1148548762098712766),(1581,9150287690829337731133),(1582,122408425186410819356295234),(1583,210560839303228),(1584,119688342092277903713206338),(1585,238048428613670),(1586,10921224649951181832200),(1587,31433584114150981452873736),(1588,1400689310483333182),(1589,4685896380920317272089),(1590,31433842382079911780335624),(1591,9408965499558397796542),(1592,1585335794821480477),(1593,999917328870326343),(1594,999917328869679127),(1595,3579091732646768836616),(1596,99515802632220),(1597,2547999),(1598,16711139429),(1599,1026900988382969981),(1600,1860056469454905366),(1601,70126220951332925597876358),(1602,4685864843627626627097),(1603,314468205850118613582657953800),(1604,139653278580861),(1605,572017632325910620),(1606,139654889193573),(1607,139654890029182),(1608,66498484090639526938181777),(1609,138553767673942),(1610,7674633752569565028492),(1611,8523224525002509770911),(1612,8633904988345255444637),(1613,53198639737299335484866695),(1614,136903559970902),(1615,4685968444011913281567),(1616,31434469656952309457125384),(1617,14647174186978827886598),(1618,1396151622303997977),(1619,130307430326404),(1620,86441664383096057816621070),(1621,1396172513696210991),(1622,421967749342159459622661945971799740268548),(1623,1612345848116158543),(1624,1765480330611507246),(1625,7674638256168252850309),(1626,1441187618913361937),(1627,1585320400517718047),(1628,7010591510958326538409),(1629,9408961004756541432034),(1630,1747456585514975276),(1631,193520556818449),(1632,828762947890700311),(1633,207264452165712),(1634,1540282755445891091),(1635,1049447026616762533),(1636,70126147029240945290018964),(1637,8412539555860442194052),(1638,68915560935102388437680260),(1639,62870636653085369849487496),(1640,120960977502356),(1641,98967321780264),(1642,1044961022799421613),(1643,9187550532977523703905),(1644,1585320400987488287),(1645,1062977070912282788),(1646,55616491367525793297211525),(1647,1121526065091354820),(1648,3691814546196360548097185681571974),(1649,6752265023136403062824),(1650,815243901531111464),(1651,1540287703718486038),(1652,855785096552300583),(1653,1121527164602982497),(1654,56826646987983072070380302455355416580),(1655,33249297426092078395867158),(1656,227054990180374),(1657,188023401275414),(1658,1035925232349929606),(1659,197370860912702),(1660,563003285842878486),(1661,1540278906014588953),(1662,1126026915805282482),(1663,9334917296341484306460),(1664,3468280650071825137689),(1665,8523395679382683246727),(1666,66498668558093459783843974),(1667,1040457421293019305),(1668,1139538264443338916),(1669,8707908164912011411631),(1670,12655038445049581412407),(1671,1121496924677243037),(1672,99516138307731),(1673,1396163717401862169),(1674,436899747228540950),(1675,436899747228737567),(1676,1860034479021023257),(1677,153933305790481),(1678,1720444884026613847),(1679,6789194545579406041221),(1680,8560068465856640852101),(1681,1540300898059345942),(1682,4464580488032411901977),(1683,8191322758109539254407),(1684,11806488200064943972400),(1685,68009715161149554038136982),(1686,70124486754712069675851909),(1687,8449455562006065258644),(1688,999919528229519510),(1689,589329584920792304737065599031),(1690,1396163716931960851),(1691,8449478083853298245780),(1692,1860056470931382303),(1693,1445725305213296671),(1694,1697914238821498888),(1695,38386863152501988543160342),(1696,10773348927599706152964),(1697,5571380636553549897766),(1698,125359358943328),(1699,1540300897387995167),(1700,14093884482798926438455),(1701,1031445275040972933),(1702,574474002033395901436303573126),(1703,1139548160517439645),(1704,1697904892972556313),(1706,136354744500320),(1707,1720444884026400823),(1709,887310293809905828),(1710,7563957791726800871560),(1711,138552827387990),(1712,8412706204991989383300),(1713,126457663250575),(1714,1144031963700273247),(1715,591804859909034297331337461895),(1717,227056064061462),(1718,138553498476640),(1719,1261055726500126728),(1720,193520556818509),(1721,8053768216),(1722,16710811672),(1723,1010265461440143036158426333250),(1724,252559716987521837668862312452),(1726,1071983720276615337),(1727,1134986279256858705),(1728,14093884489946423287870),(1729,1008926177124515936),(1730,122113314174702019414515753),(1731,589330189420618157237992784041),(1732,824258249356419222),(1733,188025011888207),(1734,864795044384989340),(1735,846777347407683748),(1736,8560329705974398263431),(1737,119687567288493311217205314),(1738,1648378493358686257),(1739,8449433044008532385925),(1740,77078245444454833737621676),(1741,990907379897245829),(1743,117661570228361),(1744,1071983720276967590),(1745,16913358969),(1746,1071984270166999175),(1747,126457663250599),(1749,15772057721),(1753,10920940892388331913241),(1754,89464348038150891925479432),(1755,1860034478551121945),(1756,62870046285209169761992837),(1757,1720480069539602523),(1758,1071984270166999111),(1759,71335183677961894102401192),(1760,55616491367525793297137797),(1761,69217054412140212074381445),(1762,1062975421308764293),(1763,1540282755446136851),(1765,38387859353261304466300969),(1766,855785096552554662),(1767,1720444883556900943),(1768,20856405592772658254225414),(1769,100617461989529),(1770,38386973832966430800666646),(1771,30225949706249592599789572),(1773,207262103035942),(1774,12101960385859286278169),(1776,13909417045358889328681),(1777,15089914069593136472110),(1778,227056064118871),(1779,20771337592410081520240230993746149422),(1780,2535563670948496279326200072478766),(1782,1540300898462031959),(1783,89464348029149190027550728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712816,get4 s2712816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6405a8a6d1205 0x36ac103858f026a 0x27ba00cc47512ca 0x2046e040b5894e) (w 0x368c35a8018840f 0x27ba00cc47512ca 0x2a22148c5630aba 0x1c0c07844758266)) (q (w 0xb142e140f18dae 0x24a433e42bf857e 0x24dc287813488f7 0xa4c37340198032) (w 0x4cc37440198032 0xa4e1d78cfe826b 0x9b413882b7048d 0x12b6037827088ff))) (q (q (w 0x23c4443835116a9 0x9b46a0826e8c0f 0xa8615082708c1f 0x184635385bf0679) (w 0x1b9e08183551405 0x23ca381c3550695 0x23c23b5c8690dce 0x174a40fc97307d2)) (q (w 0xf9414a488384b6 0x22ee00c834907c2 0x23c2476c01717bd 0x3192481c84706aa) (w 0x1c0a48ec017003e 0x1dac42447038616 0x82c1c9831a8ed7 0x24a6053805c8417)))) (q (q (q (w 0x24de2f886350fc9 0x1d1a1f7c01907dd 0x10224adc3c707a2 0x1ad446c4965871e) (w 0xcc24efc8db12db 0x7c44254a0386c6 0x1b1c36488fa83e3 0x168431a8da094c7)) (q (w 0x11040328462964b 0x23ec60388cc96ab 0x1ef25e6c94911ca 0x2d2c09c8bdf8286) (w 0x240c1858b3f157a 0x211c4aa88f112e6 0x16ba603c01911b2 0x4b419c4c658be2))) (q (q (w 0x236c59288d099ff 0x188c1154d53919e 0x35a60cc84089ab3 0x26e4632c5a118c9) (w 0xa526bdc8cf11a2 0x641f142958032 0x120600c848087c7 0xea2532c01914c9)) (q (w 0x6455743a98032 0x26fe00c89be955f 0x27ea1d1c0190745 0x6452149fb8032) (w 0x2cf600c8b3c9487 0x24825a5c0191695 0x6400449218032 0x3600c800c8013))))) (q (q (q (q (w 0x2d42007c019001d 0x645f44b518032 0x326600c8c9897d3 0xbda17fc01905fd) (w 0x6459042f78032 0x163600c858c9643 0x99a4f4c01913d1 0x6453a42678032)) (q (w 0x366600c8d9894eb 0x2a7a6c3c0191b0d 0x4dc3de40198032 0x33a6674826c953f) (w 0xd326cec0090fdd 0xd541954da1829e 0x1d2a6d1c8e50616 0x2d046cc4da98796))) (q (q (w 0xbd431c8b1a9b33 0x3c3de4dab84ae 0x87c2ff8cc89b5b 0x3c0068d9c9993) (w 0x36be30e85b09b3b 0x37062ff8db18436 0x17fc10d861d0b6d 0x2400787a69b93)) (q (w 0x377e1fc82949bb3 0x36b22ddc5f50b75 0x1d2a6d6c009001a 0x213a6f5c38d0726) (w 0x1a0c6cc4df1873a 0x7ec0f8885c8d07 0x7940f6880283e3 0x212c0fb880483f7)))) (q (q (q (w 0x87c2dd41fb83f6 0x20161f78cb89007 0xa5265cc0ab0181 0xa526ccc2ef05f6) (w 0x6ec04a8df38306 0x363a6fac3a90382 0xfb414a4df7843e 0x207c46c43ed87e6)) (q (w 0x213c37388a6903f 0x2c402e4df99152 0x6044f44dfb8496 0x206404687fa9bfb) (w 0x1fee03d80830102 0xd7a5efcbdf11e1 0x346ec4dff8626 0xf861f082949bb3))) (q (q (w 0xa52700c30b06bd 0x2732596c3a9165a 0x3682701c35f0cce 0x17c13d4da1849e) (w 0x37f609b8dfc9c0b 0x9ea1f0c3e507c1 0x8c2703c24b00f6 0x8c613d82830bfe)) (q (w 0x38260a4814f0fd9 0x363e6c7821707d9 0xa02705c3f31409 0x363a706c2530bea) (w 0x2a3414a4d8f9486 0x1b1c4834a8d87da 0x17e47014e0f8da6 0x3846243845e9c07)))))) (q (q (q (q (q (w 0x384e0a781491249 0x22762fd889d0ba5 0x2cf25a5c8c91695 0x38561858abd1176) (w 0x385e1958a4314dd 0xbec70ccd9f0505 0x273416a84bd052a 0x199c1a685fb1346)) (q (w 0x249270dc34b0622 0x174270ec137027a 0x2a0448f4e1f8c72 0x1bbc67d491f852a) (w 0x2a0609481628ddf 0x2492710c57b1129 0x1344924e2380f6 0x2f0e03c8bc29c4b))) (q (q (w 0x389e30c85ff0b61 0x2c9c5988ad10529 0xa0414282c71486 0x2c9e09b87da95a3) (w 0x38a6040807b0f79 0x38ae0818aaf0661 0x38b635386290ba1 0xa52568c21f15a1)) (q (w 0xcac198830d042e 0x2f0a718caaf1c5f 0xecc4624bc385f2 0x2b1c0b343b390a2) (w 0x191e32386b0958f 0x119237bc6f702cd 0x35ac3864e338f12 0x20403d84249ad7)))) (q (q (q (w 0x2342ff8ad11c4e 0x16847134ad1843e 0xa5400c8e1e9c6b 0x12f46cc8e189c6f) (w 0xd7c70183111346 0x4f454f4e0384a2 0x386631485d4953f 0x227270dc2511c35)) (q (w 0xfb453a489d84a2 0x2c9e09e8b2694eb 0x38e62cc89cf081d 0x108267bccf70b85) (w 0x7941034e3b8762 0x38f6119833a840f 0x38fe0a4814f0f79 0x256a3e5c7cb0c2d))) (q (q (w 0x8e4204495b9512 0x39060c281b88473 0xa5270cc4391c31 0x175a17cc2f905da) (w 0xf146d44e4395ca 0x39161c581c09b53 0x199c1888e1f0529 0x1192723c3ed069e)) (q (w 0xd7470d4e49899a 0x392e09181629c37 0x9c2726c1e70181 0x133459b473b8e76) (w 0x226644c8c82966f 0x393e21c82331609 0x16ca728c0b10529 0x174a6acc5af1ab2))))) (q (q (q (q (w 0x190c2e84e5380ae 0x38d610f8e348c87 0x190a3adc75b0635 0x1eca321c2950032) (w 0xcac1a580f704b6 0x20de1858355106e 0x395631a86371781 0x314257fc2f515fd)) (q (w 0x395e34f858d0cbe 0xa8e6df82a30b61 0x152634285490d3d 0x377a72cc2331c31) (w 0x10fc51643f187e2 0x1a1c62882949bbf 0xfb40f04e5b8cbe 0x336e2f88cda9cbb))) (q (q (w 0x27ba240c3ed0901 0x39862508e5f856a 0x31da731c06102cd 0x1d46294e6580ea) (w 0x399e68c870c98a7 0x9ba080c1011585 0x1dc4924ac380ca 0x2c416b8e429cd3)) (q (w 0xbc5ce4e438166 0x27624e809c805f 0x365a24ec57d1a61 0xd4c7004b9d8616) (w 0x2c9e09f8b269a63 0x35ea6cbc5e31b69 0x2abc48f4d7b8d22 0x2b461b38ad0923f)))) (q (q (q (w 0x390a341c28b0d05 0x7944f44db5859e 0x359e31c8d6693d3 0x380a5dec23f1779) (w 0xccc4c24e018bf2 0x2a4e6088a92930b 0x16b46828005194d 0x198c34f866909e6)) (q (w 0x44419885550656 0x17745f84ca78772 0x2f0e0f38bc29a0b 0x359a07ac0f51bf9) (w 0x48c68a42d185a2 0x261635089849a2b 0x5a26b3c21f1c4d 0x198c1a74dfd80e2))) (q (q (w 0x15de2bb8e209c07 0x341c70084bd10c5 0x2cec54648639afa 0x28543864a8d87da) (w 0x1be0378ac69a0f 0x191a134cc4f04d1 0x2d2a323c58907f2 0xd541858b9d157a)) (q (w 0x17cc3208cba958f 0x4fc4a246418b42 0x32aa4a2c3550616 0x2d2e1e7862d18d2) (w 0x21f2634ca431c5d 0x25022f4c86d0bd2 0x22d265dc8b30bc6 0x1aaa6bec5ed0bce))))))) (q (q (q (q (q (q (w 0x15945288ddb1cb2 0x38063f089af1322 0x199c1a44e21879e 0x16845f08cda9c4f) (w 0x390e0c6852e97c3 0x18a41a783c30d55 0x45c2e985d50cce 0x26bc52884fb0872)) (q (w 0x218a72cc5651322 0xb046bc4e6b86b6 0x39be0a787ce9cdb 0x51619989f10289) (w 0x27c62f385e11299 0x18e45898d9f1b0d 0x242124d87851e 0xd3a6cfc00d001e))) (q (q (w 0x19dc4a94e7187da 0x392c09189a69ce7 0x229c2f588ce9ceb 0x39e64d78a929cef) (w 0x251a73dc677127d 0x269c0b14e7d8d8e 0x137c3ce49a7823a 0x39fe4ec84088f3b)) (q (w 0x3762740c5151165 0x22f2741c5450aa2 0x1b0c46b4e858d86 0x165c4be81629d0f) (w 0x146a744c5670246 0x2ffc0b44e8b89ea 0x3a3e03a85ed1d1b 0x1eb2748c6711189)))) (q (q (q (w 0x19c446d4e938cee 0x3a5e2f6867c9d2b 0x252a74cc41d14a1 0x334a74dc6c70d6a) (w 0x43c0e04cd39d2e 0x2b40f04e9d8122 0x3222bdc57b1d3f 0x3a8605681e1096a)) (q (w 0x2732751c6711199 0x22762fd889d00b2 0xa52752c5651425 0x34ec52e42c98592) (w 0x38ce71987129a77 0x233a73ac5731ce9 0x8843784ea78cde 0x10844e64ea98b42))) (q (q (w 0x6b40604eab884a 0xe3c1cc874a9d5b 0x3ac64c88d229d5f 0x1fba759c6b511b5) (w 0x3f454e4eb581fa 0x3ade0948a10953b 0x103a75cc6b512e1 0x3aee1c9831b0532)) (q (w 0x1aa275bc5651d6d 0x344e68986f31002 0x13fa710c5f91c41 0x11e099833b008e) (w 0x38b2452c8a51609 0xc641384e2d8cbe 0x34007841e8633 0x13ca75ec4350862))))) (q (q (q (q (w 0x245f4800f0846 0x94472c4be9801a 0x3afe03a8d6e9cb3 0x13e2760c5f91cb1) (w 0x11044c3441d883a 0x163c28d444180c6 0x2df41e98ad69d87 0x15942648ced1a3a)) (q (w 0x2fc38087be95af 0x398e0938e629d8b 0x3a2a763c1270881 0x137455b4ec98d8e) (w 0x33ea765c5550d0a 0x32043f04ecd8872 0x3b4650b88a69d9f 0x3b22376c5650dd9))) (q (q (w 0x2b5c2cb4ec98d86 0x30443c587bb136e 0xf246274ad78aca 0x118a769c40f0812) (w 0x1db44ba4b6d96da 0x1d0418c4ed58716 0x15446ce43198eee 0x15bc27d4ed78a8a)) (q (w 0x3c618e80f09db3 0x4be544812f09f5 0x37d2078c01701e1 0x1c1c6024df583ce) (w 0x2942602cd710b2e 0x286c35582331c32 0x15944ca8991135e 0x4e46ff4e19879e)))) (q (q (q (w 0x130c02e4dff86b6 0x30a76dc44d0bae 0x2047114edd814e 0xf7409889b49c47) (w 0x4c44c284fa936b 0x1d3462449858ae6 0x285611d8a149893 0x13342328de50f09)) (q (w 0x3b7e21f85e500e6 0x1c32770cde50f69 0x3b960b48ee39bca 0x3b9e30c85f117c1) (w 0x3a840ec8a2503c1 0x19bc4a64a258156 0x3ba6337887c9d43 0x2082775c99511c1))) (q (q (w 0x346452b4eed80e2 0xa2c146840294af 0x3bc60688d009ddf 0xd1c1a482331a85) (w 0x38ce71981689a87 0x3bce4448a691091 0x3b43adc75b02d1 0x2afc2324ef5872a)) (q (w 0x38f671e85d2957f 0x29ca77bc0711049 0x2632539c43f0476 0x134440b498d8216) (w 0x3bee33788b49df3 0x295e1e7812914ad 0x282c27f8b17169d 0x360a58bc43f1322)))))) (q (q (q (q (q (w 0x1f4a6c1c5450aa2 0x8ec37747d38e62 0x8ec21f86ee9dfb 0x96422685d69dff) (w 0x35408a46458c8a 0x34643868d6e9e03 0x3bd61088ef49e07 0x392a782c5191065)) (q (w 0x3c0a733c3cd1cce 0x26447664f03879e 0x59c119870d0baa 0x2772766c12904ca) (w 0xc1c14149dd8ae6 0x3bfe2f28efe9e0f 0x92784c791189d 0x328a785c28b05ea))) (q (q (w 0x376c60289770582 0x32041e781330d56 0x22e446085c9109e 0x1f844d7899109ea) (w 0x3612651c7e90f76 0x14ec2cc4f0d9d5e 0xb742064f0f8996 0x3c3678683cb1e23)) (q (w 0x251608581ed1289 0x3c424b2c3c912c9 0xab40124f1187a6 0xf0c1dd4f13818e) (w 0xbd414a4f158b2a 0xa4e14983b29e2f 0x35c43838c2b0f21 0x1f843f489af0f76)))) (q (q (q (w 0x11ec33e82e113b2 0x13ca1d9c5651412 0x4fc70a4f198216 0x368a78dc10b06aa) (w 0x2f642064da38216 0x5a400a819c9e3b 0x56390871701d6 0x4ae27d812b025d)) (q (w 0x4be5e782a90381 0x3a2a154c78f0a81 0x2ea23c7c58f0cf6 0x1dc0bc4f1f8d92) (w 0x3c8e03487509e43 0x4d620e8dc70269 0x1fac37980470dd1 0x1f844c88dc7083a))) (q (q (w 0x10760348b80808f 0x30aa4bdc06912f5 0x1eec3f08b81935e 0x30444b54c2b8fd2) (w 0x3c9e0558f0a9e4b 0x12b2794c2f51a15 0xee45ba44ad85ca 0x12ba5bac5550222)) (q (w 0x26bc3dd8f110e0e 0x1fa461583990eee 0x19f41d987eb0fc2 0x3bec2f683b38aca) (w 0x255c489894f1e3e 0x2d92795c66f0d6a 0x3c7c4ed88e70dce 0x217c35a89570aca))))) (q (q (q (q (w 0x1f844d7866f1e56 0xeca373cd7d0cfa 0x12b440c4b659afa 0x2dd45ee81e70412) (w 0x19c446781110772 0x19ec33e87eb0e82 0x217c3cb887d080a 0x255c373883d16ca)) (q (w 0x3c7c4a789130d6a 0x12b66be866f1df6 0x1b9e1cc82e1081d 0x1ee43f18d7d0cf9) (w 0x255c2b284ad1ae2 0x22aa256c66f0d6a 0x18a432e487d8d92 0x17c42d082a30d4a))) (q (q (w 0x1b2474842a38c32 0x2d962b28de49227 0xcd427d4e91982e 0x3804023806d04da) (w 0x1f844c887eb0e82 0x290a023c5650cfa 0x11c605883718a2 0x168466d82090452)) (q (w 0x244c74888ff0be2 0x1f8443e870708da 0x240460784ad0c32 0x1a4460b8c2b0d92) (w 0x11e33e87e90f76 0x197415582f50b19 0x203c47f85f119b6 0x347431484cd12ee)))) (q (q (q (w 0x264402388550f56 0x12b430c87e1135e 0x30ac3648901181e 0x165c26385950a62) (w 0x1eec3488c170aca 0x11e3c7867d0fd2 0x203e35282c50c61 0x1a446b88565182d)) (q (w 0x19f43f487bb008e 0x1dea023c87d0bda 0x19c446848378dae 0x281c6ca86aa9817) (w 0x2644460897707aa 0x82466d4a07935e 0x1b44b0847f181f 0x450383b31bca))) (q (q (w 0x2aac39987d70256 0x1ad479286190f22 0x14b466c85350992 0x1fac3a085671dd6) (w 0xc743f089af1322 0x1fa43dd8f0f02ba 0x3c6c15147d78cfa 0x21b44548977116e)) (q (w 0x26bc4c88ca31182 0x281e0ae831d0fc2 0xaac34f86851ca9 0x3c6c5da843117c2) (w 0x17c42d08cdb0b5e 0x3794479888912c2 0x1e4450383b31e1a 0x132435a8f250c32)))))))) (q (q (q (q (q (q (q (w 0x16542cb8535098e 0x1fac3bb8047095a 0x57418e87e1135e 0x1fa43dd8f0f0326) (w 0x19c44ef43b38cfa 0x1e4478688f31e36 0x1ad42e48d6512d6 0xecc2b285630aba)) (q (w 0x1ddc02384f50d22 0x3c3c0ae831d0fd6 0xece33e87e90f76 0x11ec20682dd1d5d) (w 0x23cc09f81e10786 0x1e4405681ed1e1a 0x35944b58bc1104a 0x15942ae86b50b92))) (q (q (w 0x165426684c90ab6 0x14c42a285510b32 0x13d478787d70766 0x1fac3bb8047095a) (w 0xc7433e87e90f76 0x14d42ca43b382ba 0xc5c6fc47d78aba 0x230445b89db0546)) (q (w 0x70404a8e568547 0x3b9c08281f70be2 0x1dac434882512c2 0x26bc7758af911e6) (w 0x3ca23b5c61902ba 0x25840828df50be2 0x18644348889104a 0xb841508a0893bf)))) (q (q (q (w 0xa8c3b589df1526 0x132427c897708b6 0x1fac3a084ad099a 0x1f844d783b31322) (w 0x131c02385950a62 0x19f43f487bb0b2e 0x1dc3e742a18d6a 0xbd40558cb30192)) (q (w 0x131c26688251bea 0x13444ef476b83ca 0x1cc22f8825087e 0x120c4db848d1782) (w 0x3d43b585990552 0x7947658555020a 0x17246b2886912d6 0x15942b1855d0ace))) (q (q (w 0x1a4435a82a10ab6 0x1eec3c584ad09ea 0x57418e867d0fd2 0x96c2ea40f58766) (w 0x3d607a878e8543 0x290a1d9c2f51449 0xc2c19588af1b12 0x229c4f589f91152)) (q (w 0x1dae4368671130a 0x325c31c8d331151 0x2f84191831f1486 0x18642d08cdb0716) (w 0x3c2c1558294915f 0x3af405684d10c6e 0x22bc34f86870d0a 0x16bc2188cdb03da))))) (q (q (q (q (w 0x1202457c6190b42 0x38644548b2713f2 0x1f8c3388cd31136 0x277e2d087b50f72) (w 0x14c426688af1011 0x1dac4ef85950b2e 0x2d4c2d085af086a 0x12b430c80f50bb2)) (q (w 0x17b402386b51182 0x19c46fc476b81ea 0xa8a457c193130a 0x131c22c84f91462) (w 0x22bc43689df0b2e 0x64c35a80471182 0x16842d784350b72 0x176430c876b16a6))) (q (q (w 0x3d42f684ad01ea 0x14d429d8c0c808f 0x11e023878e8547 0x11c35a85ed0b91) (w 0x2d9a023c4f501ea 0x3d6023858f14da 0x12b64738ec11299 0x31a227cc3df0d55)) (q (w 0x1ad45d2476b86ce 0x9143e98630915f 0x4cc16089771b16 0xf3c6408ddb0d56) (w 0x264402382631752 0x3d433e87e1135e 0x3d45d44631915e 0xe2c4b48a0481eb)))) (q (q (q (w 0x1c2c47a814518d2 0x27e435a88f311b6 0x11c07a867104c6 0x18c433e87eb0eee) (w 0x1f4e5ec8eae828b 0x1f846f2866f0959 0x18c402381450cfa 0x3bac4da8c16828b)) (q (w 0x2b4448944ad8d22 0x1922318c145008e 0x20c51f89e5015a 0xc1c710865d03da) (w 0x19c4437880b11b6 0x17fc30c8ad10d6a 0x133425686310cfa 0x1f840238597098e))) (q (q (w 0x51433e87e90f76 0x230c43188d0895b 0x25dc338826313f2 0x19f43f0899109ea) (w 0x12b40a2804715a2 0x12b653688fc828b 0x11d2318c6c91189 0x34144ac4475825a)) (q (w 0x42c3b548638c16 0xb04658476b90de 0x218c6828b4f0e92 0x2c4c041882490c7) (w 0x34146d4896105c6 0x3abc3198a090812 0x3c3c3a487910fa2 0x329c6348869056a)))))) (q (q (q (q (q (w 0x236c385895706ce 0xc7402386b512d6 0x15742b1856502ba 0x282c3f58777028a) (w 0x19f43f487bb0fc2 0x10ba07ac67101ea 0x6e232845f0036 0x3aca356c6ad0cf9)) (q (w 0x11c07a867115a2 0x1a0a07ac1450aca 0x21c4437876b0616 0x2e9a341c26313f2) (w 0x19c43418b6716ae 0x5142ad856701ea 0x5142b28ba5008e 0x236c38589168d07))) (q (q (w 0x1a0c35a88f30ce2 0x5142b2804701ea 0x10e427b8e3c81eb 0x3bc07486e8828b) (w 0x3d607a878e89ef 0x290a341c66f1079 0xc2c1a983b7100a 0x20162778df48ed7)) (q (w 0x3d2438c1491cdd 0x25a660588af8bc2 0x165c517845914a1 0x38644ed87b50ffa) (w 0x230c46d88d10aca 0x244c07a85d90ce2 0x20f2489c8af0d6a 0xebc59844ad895a)))) (q (q (q (w 0x2b4410f8d671066 0x179c13189bb095a 0x244c07a80470b1e 0x59c22e8596895b) (w 0x159475b870d0f6a 0x302460a812901ea 0x1f82256c6b5095a 0x2b4475049859dd6)) (q (w 0x13343fd49b5907e 0x1ed411985970506 0x20f470c8a4106ce 0xf3c62a82db0cde) (w 0x11c2ec8a990aca 0x1ad44da8e3501ea 0x12b44578913008e 0x20c45688b5e8ff7))) (q (q (w 0x244c07a80470ff6 0x1ad445189608ff7 0x38d44ab49b58252 0x26d435a89a50cde) (w 0x38d447349b5808e 0x1fec4da88e90cde 0x244c02388af095a 0x1fee2f3885e895b)) (q (w 0x23fa457c9f101e9 0x39ac76449138bc2 0x26ee2f08960936b 0x20fa4efc5e111a1) (w 0x9d41a749e58bc2 0x9f24fcc6671c4e 0xe9c5218d990492 0x25a41a9821f1bee))))) (q (q (q (q (w 0x3d42ec8047115e 0x19c45b443a7895a 0x50c75548af81ea 0x34c428d85d91bfe) (w 0x19ec27a88af10d6 0x12b41d380f50b1e 0x13d41d389b5008e 0x298c023c4ad008e)) (q (w 0xe9e6e58e9a81eb 0x3512256c3cf08f5 0xe9c53148af808e 0x25044598cbb11ca) (w 0x10fc55443a7808e 0xe9e36383a692d3 0x3c6a4dac0471d45 0x34e443d851b0d6a))) (q (q (w 0x19ec27a867d0fc2 0x26d40238a631d36 0x28fe0f38b74940f 0x281a549c6e51d5d) (w 0x1b1c1d380471976 0x281e747883a874f 0x3aba54cc7510f01 0x12fc0644aa98d66)) (q (w 0x2ae626e8ab89627 0x3542593c1130fbd 0x1bcc09483cf0c22 0x18463f089af0fd6) (w 0x1fb450280ff18d1 0xd4c4358da11c12 0x2d7c1f98d8e96bf 0x10b6035842c96bf)))) (q (q (q (w 0x22ba5bac02108c5 0x2eac28848af8d8e 0xcd42e34511887e 0x233219aca0b19e2) (w 0x22bc338883b15a2 0x2fc2568c047074e 0x1b1c5684b019602 0x300c1198e0495a3)) (q (w 0x1fac21f87170dde 0xbdc69b80e50cfa 0x225c1d78361179a 0x23ec33888cd043e) (w 0x3492377c0470d22 0x1dac6fb4ba9887e 0x1dac5d488e48ed7 0x1dae0238671119a))) (q (q (w 0x184443d8b5f11c9 0x23343b5894b0f2e 0x11c377867d0ce2 0x1acc57446118bc2) (w 0x1bbe39787330db6 0x22bc56886c70c21 0x1b1c4a043a7874e 0x320a1d3c047074e)) (q (w 0x16c57246118cce 0x290a3b5c5cf0ba2 0x346234cc6991a16 0x2ba43724ad1879e) (w 0x19bc42f4ae98d66 0x125e24b869e96bf 0x37325d4c66f0f59 0x281a5dac25106a6))))))) (q (q (q (q (q (q (w 0x302503c0e50216 0x1a6405584c7111a 0x5dc67046999486 0x38b4195829504b2) (w 0x1a6434f86630d0e 0xb6c172881703da 0x2a4a34cce9b1166 0x101c11ac23500da)) (q (w 0x2d5434c826b04e2 0x33fc1048427005e 0x226c2d885af10f6 0x17c430c8d47079e) (w 0xe9c45785a11d36 0x1ddc4da8943121e 0x26443f587410de6 0x1fa43c587e1135e))) (q (q (w 0x11c45985ed0cfa 0x1a6607a83330326 0x172c5a181430845 0xd5434a8a430cd6) (w 0x23946d18b9d0616 0x9643f6488d8b42 0x2cb41148e2d153a 0x16c46a7887b03e2)) (q (w 0x18646a383cf1136 0x22342d08e9b0be2 0x21741dc83a7115e 0x26bc4c88699008e) (w 0x17b407a867d0fc2 0x22bc4da888d1166 0x9c20f8c047074e 0x17b4694826b046a)))) (q (q (q (w 0xb9477c865c846b 0x109c5aa823505b6 0xf3c2d7820919fe 0x3a6c2f8863719b6) (w 0x1ddc4a1890f0b42 0x1e2c3f587410de6 0x21742f6867d0fd2 0x7c42aa8d830d2e)) (q (w 0x26d41d388af111a 0x146c02388b301ea 0x26d4503867b09ea 0x26d2023c0471166) (w 0xe9c45780471c6a 0x1d40948c1c808f 0x11e363804681eb 0x9fa0f8c2291b89))) (q (q (w 0xa5420089a30596 0x2b4450e42358032 0x8d420f426b879e 0x241211ac30f061a) (w 0x39ca165c6c30d92 0x282c28843a7808e 0x1ac3da85119322 0x10fc51e859700c6)) (q (w 0xb9c371874e8d2f 0x11c3618e728d33 0x1842228986911b 0x14d44e54061824e) (w 0x226e075875108da 0x11c74348af9dca 0xf0c50e488d911a 0xcac1c58d43162e))))) (q (q (q (q (w 0x11c4a9810b06aa 0x22bc432490f8616 0x132c2668821147e 0x22144c38a3d0992) (w 0x243c4228a6900ea 0x177c2b28a2d11de 0x258c4a988bd12e2 0x1b0c35a89471246)) (q (w 0xb2c202843f111a 0x45c4d445df808e 0x22be26484ae911b 0x11c2ef86c312b9) (w 0x243e1e489ee8bbf 0x177a4d4c5651351 0x1cec2cb45df8d8e 0x284450e473b80e6))) (q (q (w 0x22141c5811707aa 0xd5478d832b1c2a 0x26d618589710216 0x1cea503cdab1be9) (w 0x26a239dc2e5099a 0x211444280750246 0x2f72516c1f703ce 0x208439d820902ea)) (q (w 0x329c1dc812f145a 0x254c2f585550222 0x4be2b28047117a 0x28b63da843b1cf1) (w 0x1cec2cb8a3d041e 0x15942f584cd00e6 0x165c5168a3c8e77 0x1ed2516c5650bd6)))) (q (q (q (w 0x3abc2044a3f9cf2 0x25144774a939e22 0x28440958135110a 0x2764549876d1322) (w 0x3014383879108da 0x28b426484cb147e 0x20842b28213041e 0x258c4a988bd0e76)) (q (w 0xb74457412b9246 0x37bc78785970e0e 0x26bc52387bb04e2 0x17ac3b687710eea) (w 0x1e444ec8a92826b 0x13242658a3f0e0e 0x83e3738565145a 0x258c491812b026a))) (q (q (w 0x4ae2b288bd12a6 0xf544778f1b1109 0x371a39dc971079e 0x159454986e51a1a) (w 0x1eec23a8c04915f 0x22bc3b687751422 0x19439d89b511de 0x248c2dc812b00da)) (q (w 0x25c42b288bd12c6 0x26bc1098ad680cb 0x1db43ba81351322 0x83c03a85650bd6) (w 0x211403a89a9023a 0x16e4097886500ca 0x254c4b189230bbe 0x1960238971117a)))))) (q (q (q (q (q (w 0x4ae2668b711041 0xb2c1d3806511ad 0x11c4a386c90d6a 0x4be03a89a880cb) (w 0x22a2032c6c300c9 0x19209ac8c1079e 0xf5c354420f8d8e 0xe9e28689348427)) (q (w 0x2cfa23ac66d12cd 0x142c49a45df8226 0x22be33888d28e77 0x258a4a2c50d12c5) (w 0x1ad449a850d08ea 0x2604457447592d6 0x17842e149a9828e 0xc2c45745c38c16))) (q (q (w 0x170c11989b58696 0x3a5c45c45c3828e 0x170c4ac89b504a2 0x1a9c3fe87e30f86) (w 0x51c30589a90786 0x170c1aa88ae8b87 0x144e289896311d6 0xd222e1c6370fc9)) (q (w 0x15b41e1888102a6 0x1a843058f250d4e 0x22e471a89588fc7 0x25624d4c5ed0bc2) (w 0x8cc2e0826d181e 0x1d4284834f0872 0x186444088b902a6 0x156c2b683c306a6)))) (q (q (q (w 0x26bc79286a70fc6 0x1fac3f087411416 0x253c26d89a90cfa 0x258c336866f12ce) (w 0x1a8449a860b074e 0x22bc42089430616 0x24d423a85130e76 0xe9e49a894511d6)) (q (w 0x24ea23ac50d1195 0x19d445f45138a1a 0x1f8e18082948e77 0x18dc28383b115c9) (w 0xec62e885d30696 0x17442e7805b04b9 0x22be02388f89103 0x59c4a2cc7508c9))) (q (q (w 0x1fac3f487170f16 0x28b61ac8a04936b 0xd3a1fdc2d507f5 0x3b8c0b04a3f80b6) (w 0x66e0cd80be82c3 0x2a4e259800d08a9 0x107a55cc5471571 0x58a56bc155029a)) (q (w 0x328200bc167002e 0x14aa58bc2e10736 0x31ec5ae4b2d879e 0xc01c803d1952) (w 0x1c34778801702ce 0x4a42b38eeb1cce 0x16842f985ce8073 0x24dc02d8b24967f))))) (q (q (q (q (w 0x8a459986f096ab 0x2f061be83c096bb 0x17125e6c53308d9 0x27fc0b3803d007e) (w 0xc4c0a680e2807b 0xadc19b403f89c6 0x2f861ca834293ff 0x5e25f8c5f30b65)) (q (w 0xe5c1a14087810e 0x30262b38d3e9807 0x45c605cd6b02cd 0x45c0728a64981f) (w 0xfb2532c16702d2 0x58a0e7c1cf05f6 0x38ba60ac0ed1ad6 0x1972615c361137e))) (q (q (w 0xde44fd86278c4e 0x232c195832d0d36 0x16543da899109fe 0x1aec2988b031aca) (w 0x33ac340867f068e 0x32860ca88b098f7 0x12cc08b843918f5 0x10dc279815901ba)) (q (w 0x11bc00384bd19d6 0x37c06a805915ca 0x21ba06ec149080a 0x230c46d882f132e) (w 0x56602388ca81bf 0x336a4cbc0751839 0x12347084c7b8c32 0x32a614d84ae9947)))) (q (q (q (w 0x32c6657843d08bd 0x78425f84c30ec5 0x1d8e25984548987 0x1f5265dcc5d13b1) (w 0xf5c3534cd38a1a 0x1d9e0a9876699c3 0x3092678c1531519 0x26fc1b24cff8de6)) (q (w 0x24343544d0b8616 0x34360238924921b 0x14e4299856313dd 0x14f463c84f29a33) (w 0x153c2794c798a62 0x35c421d8bcc9a3b 0x14b62b3898b0a5a 0x34ce0b38dd102d1))) (q (q (w 0x34de1a9824f04f5 0x34fe023866d108d 0xe6c6278da90819 0x1c543ba8d850722) (w 0x125a6a2c12902ce 0x2ca224ac65f092a 0xc2c1a883e900ae 0x4e40a187d4892f)) (q (w 0x1ec04087d49a8f 0xafe15f8bf69aa3 0x165c15c83c51a31 0x2fde20784090b32) (w 0x1c342ae8a0b10c5 0x59c4c384c90996 0x10fc2ee85b9157e 0x35ae3018f069a33))))))))) (q (q (q (q (q (q (q (q (w 0x144603580630a21 0x25c26c1c53d10d1 0x236c10f895718fa 0x1ae41d68d8298fb) (w 0x2fdc55a46b99212 0x166435c87a305c2 0xe2c4b8892b12d6 0x1c5c3df87150eea)) (q (w 0x361235cc12902ce 0x1b3c67c89090f22 0x1ae426484cb156a 0x4a40b387150eea) (w 0x14344a5893d00ea 0x25c4495896b0a2a 0x19464646b98716 0x255c2868515127a))) (q (q (w 0x1ae635c88c097ef 0x2dba032c065191d 0x13d40ab871307da 0x654003800502ce) (w 0x8242d285eb045a 0x1d418f8323054e 0x2dbe42481171182 0xdfc41a85cb0f9d)) (q (w 0x342c64c82951c2e 0x8a42d08ceb1682 0xc7c1538b6f12ae 0x23cc19183271c2a) (w 0x2b6c4b888490d72 0x3bcc49e46b992e2 0x2d7468c895695b7 0x385408b8adb10e2)))) (q (q (q (w 0x179421f8efd11e6 0x143433f893d00ea 0x14544a588c11256 0xc9c35c89611092) (w 0x582193c9710646 0x24f44448d650246 0xfb4112806482c3 0x3943e7883502c2)) (q (w 0xd5c3fa832b13ea 0x10fc77e88f30616 0x24f428a894b0bca 0x58646080750a1a) (w 0x96c4798bb71501 0x21c41a546b98466 0x10e4582806495b7 0x2a04386899119f6))) (q (q (w 0x1d435c8adb11e6 0x192c66f40659182 0x1942f5895719d6 0x13bc19283210f9e) (w 0x82407280ff0226 0x24f428a894b1182 0x158c3c840658a1a 0x1ae656c82708643)) (q (w 0x2b662b1843b130d 0x2b6e26585390b31 0x1e243df85eb136d 0x1c4c38b879112ae) (w 0x59c56c8cf9044a 0x18e40948d45052a 0x1b3c66b88f31212 0x199c186830b12e6))))) (q (q (q (q (w 0x17dc340832b0d86 0x252c495896b00ca 0x1d4286893d0a2a 0x21240b089611182) (w 0x1cd422c847e80cb 0x1cf43df852d0b2e 0x1c4c38b89911dd6 0x35bc4c484410e1a)) (q (w 0x1b0c4b986cf1212 0x230403a892b12d6 0x22246b281231296 0x252c49e816100ca) (w 0x212410485150a1a 0x58622485c280cb 0x146463e832700c9 0x302032c97111b6))) (q (q (w 0xc9e0fe80cb0972 0x17f4220c61b0b5d 0x12e633a8ab488b3 0x14b626686f50f61) (w 0x1bd62b184c91381 0x9044c4cd0702cd 0x5443e74b0580c6 0x12e40324b418296)) (q (w 0xe0c1a7406592e2 0xc4c2e58251052a 0x3a522e5c14d18a2 0x2ede4608b6f843e) (w 0x19433e8c7d8bda 0x23047478064991b 0x212474a80e5043e 0x19c43854c8f80ca)))) (q (q (q (w 0x25ca385c065191e 0x1d43d44c8f8cda 0x1ac0668a888f53 0x31cc2314cdf80c6) (w 0x341e26d842718e7 0x21246838075176d 0x3232683c0650a1e 0xc7c74a4d0b8fd2)) (q (w 0x3c5a34ac6950cd6 0x130425a865d0556 0x1a7c34386851d7a 0x16a403284db0d2a) (w 0x341c64784eb0b5a 0x143c4248c35104a 0x109c285894b00ca 0x38e33180e28557))) (q (q (w 0x1fa43c58c7d0555 0x323a155c065191a 0x59a25ac0650c32 0x283a260c0630086) (w 0x131c284865d05aa 0x1eec2ca85990ab6 0x23cc1a78c8d0fd2 0x36cc119823b05b6)) (q (w 0x14c426d820904da 0x2dbc46080750cce 0x12d42d78c6512c2 0x252c1558c2318fa) (w 0x2124032870b0a16 0x1f9c64642ab8a1e 0x375a155c2ab0e7a 0x118c0b38021019e)))))) (q (q (q (q (q (w 0x10e403a8e8f16ee 0x156c2ff85091182 0x1eec2cc85950996 0x1fa438b87410f16) (w 0x8244958c8d0fd6 0x143c42485a509b6 0x1764285894b00ca 0xaac2d58c230a62)) (q (w 0x1d44da44b58e16 0x17c425a89608b5b 0x1c5468542ab8556 0xaac08b807502ce) (w 0x1945db850f1092 0x12d67298c828557 0x1a562a985470011 0xaae03282ab1749))) (q (q (w 0x3c32385c35907fd 0x17b46d947e78d66 0x24ae3598c4e904b 0xaac49e8047191d) (w 0xefc0e0406580ca 0xc3417f42ab8372 0xeb44c783bf882e 0x12142174a0f86c6)) (q (w 0x2dbe2d08bf0890b 0x24a25d2c57f1d79 0x29c5138a25058e 0x168457a8b3e944f) (w 0x11bc23c855895eb 0x2ede2b28c8a967f 0x26446db8b1d09fd 0x10a43b64b1d8252)))) (q (q (q (w 0x2fc636188d88853 0x2b2e2668acb1bf9 0x288263ec0050229 0x143c4174c8d8476) (w 0x6ae0d58bf0991f 0x20ba683c66d11b1 0x1b3c46b4d0b8a32 0x35160c28d9c9a33)) (q (w 0x1272689c5651a25 0x564683449d8872 0x279e0c989e682b3 0x360e75e861b18c9) (w 0xf7406f845d1389 0x8cc46d86290ada 0x24dc2e7886f1186 0x141c0a5814d166a))) (q (q (w 0x1c2a06fc5a10bb2 0x172c1af834f051a 0x230c1288c510626 0xd7e35081c30f26) (w 0x15fc0c580e30a5d 0x136c27784eb1d7a 0x1c2e6bd8d0681c7 0x5841af886f01c6)) (q (w 0x16846c88ea90fde 0x18c21afc50f105e 0x26bc33688d913b6 0xd7c22e85970f6a) (w 0x230c06f85e10bce 0x3aa43f78db10b96 0x17b445385d91b22 0x143c5b489df0b42))))) (q (q (q (q (w 0x1c2c071886f0ada 0x37c0b085e10bce 0x17646c88ea90fde 0x277c2d085ed114e) (w 0x190a06fc50f16d2 0x37c46d4315862a 0x3aa43f78db1062a 0x17b42d088a71b22)) (q (w 0x176426d89df16d2 0x37c28588cc81bf 0x38e0a580e281bf 0x1c2c071899d10dd) (w 0x16e42d2850b119a 0x136c18a88db02c2 0x230c33e87e1135e 0x364475487ef0b96))) (q (q (w 0x37c2d085f11b62 0x36fc33689b8862b 0xc542f885a10b4a 0x11765ec89ee86bf) (w 0x12ac4db827107b2 0x1d044d7878b0f76 0x1fac3f087e90ada 0x38c33e88cd10de)) (q (w 0x82428e80750a16 0x16bc66d84271d7a 0x231c1af82970c3a 0x5842d080df11a6) (w 0x38e18a88a70be2 0x1e2c1368aa708c5 0x19f43f587e90e82 0x24dc119843900ea)))) (q (q (q (w 0x16e42d288db1aa6 0x1c2a1afc5f10b42 0x1d1a2e5c5b90b4a 0x33843c1829917ae) (w 0x111c137826d1186 0x128c119825b0c52 0x118c3068b350b9e 0x1fbc01b844f00ea)) (q (w 0x1e2c2e58427086a 0x1f843f48741135e 0x13d4469867d0fd6 0x38c2f885a10b72) (w 0x37c18a88a706be 0x16fc35240e3991e 0x54c284431591da 0x111e0318a8886bf))) (q (q (w 0x172e4da84a380d6 0x14c4321c6ad0b31 0x277c3f28b688e17 0x190c46647838bb2) (w 0x12dc25987830a9a 0x12de76b8531098e 0x153649b8b5515c9 0x233225bc4b71a0d)) (q (w 0x1794613459d8b3a 0x2f400e81688f07 0x342c46b401d80ce 0x34cc30640bd896e) (w 0x31923c9c0751cc6 0x35023f2ce770c3a 0x1a4c23f872b0b4e 0x2bdc37786b3083a))))))) (q (q (q (q (q (q (w 0x1f943c9860d073a 0x230c46385b90902 0x35bc43781691cc6 0x1e0a240c8a700ea) (w 0x33c24088d1125a 0x1d450b8169022e 0x1d0438b8777114e 0x1e1c3db87f30f7e)) (q (w 0x28ea240c5990f72 0x14462cc87b50a22 0x36840a482210849 0xfb453a85af0b6e) (w 0x17744678dc90caa 0x24b44c5886f0a22 0x264446188c711a2 0x98c33f85990f6a))) (q (q (w 0x167434084eb0902 0x235c5f88d19118a 0x14462638531096e 0x12042888e590dbd) (w 0x16643da88c309d6 0x2fc42ce84c70a62 0x19fc3408d19118a 0x2f605e84b711ae)) (q (w 0x236c2b28a6b1a91 0x167429884c70d76 0x12dc68c88c511ae 0x12dc46b8475017a) (w 0x12063be801a817b 0x1a7a071c0e31d4d 0xf5435544b78c96 0x16146ce45118ada)))) (q (q (q (w 0x52c3f7459d8afe 0x7cc0558f128b4f 0x15b42cb465585e2 0x5862f881608dbf) (w 0x33c2377c80f0d51 0x13242c9478383ce 0x1fc5df47938ad2 0x17b435b88a68fcb)) (q (w 0x301235bc9df16d2 0x2df422e480f9512 0x1f8414d89af07b2 0xf5462a867d08f6) (w 0x19b43d5445d8ada 0x59c06786e901d6 0x8c2467c46d02d2 0x1d4453824f06b2))) (q (q (w 0x230c14b88cf00be 0x210c1ef83dd13de 0xdc00288d3118e 0x26bc1ec87eb0e2e) (w 0x2362118c67d0fc2 0x8c429988438d92 0x117446283090ada 0x1adc46388d30992)) (q (w 0x32fc4058d710b2a 0xd2a118c6df0ada 0x308a35bc313029a 0x1fc68f827b1862) (w 0x233e29886b70fde 0x27ba421c53d1085 0x43c75a45618ac2 0x26762b68b6a9317))))) (q (q (q (q (w 0x2d9a2d3c1510b4d 0x151c55b49b98862 0x29ae0058c7c93bf 0x76a553cb7b1555) (w 0x29c5e18dfb1be6 0x78255bc1e702a2 0x23141d180ab07d6 0x308c409838b095a)) (q (w 0x230c28688d701be 0x262c0f384db06be 0x143c4178a951027 0x37c33e87eb0e2e) (w 0x2a5655b850d11ae 0x1eec36f886f0e16 0x119c02f8c351016 0x1834453845f0872))) (q (q (w 0x233433e87e90f16 0x143446b80df0a16 0x2a9a385c50f105e 0x1c1c5e38f0f0956) (w 0xd7c461870b10a2 0x119c22f806b0872 0x1e2c26d88d3118e 0x1fa43dd86df10de)) (q (w 0x143c41780df0cfa 0x142c466850d11ae 0x17e4128827e8e17 0x28340c682f9154f) (w 0x90c46884491b3a 0xd7c61181150062 0x2dec46c80cd1186 0x14f43988a891016)))) (q (q (q (w 0x1c403584570a62 0x229c01d8c6100be 0x3c3c0b486430b2e 0x231c0c98e8f178e) (w 0x1fac38b84db11a6 0x1b7c43787e11416 0x37c33e87e90f76 0x143446b850f105e)) (q (w 0x1c2c213850b119a 0x1fbc10c80348063 0x28d45e180951316 0x390217cc78302a6) (w 0x12cc54a44578a8e 0x367405680c3017a 0x202c0f3805f08ae 0x1eec36f886f00e2))) (q (q (w 0x20bc06f867d0fd2 0x233428688d70a1e 0x2f601888510a16 0x6bc3f7844b1529) (w 0x17c05681db0302 0x202c04885a703ce 0x6be287882f00e2 0x6bc6ce85471845)) (q (w 0x1eec36f886f017a 0x235c06f867d0fd2 0x109c28588cd0a1a 0x2f601888510e16) (w 0x29c2258d4503b5 0x13b44c58a9502a2 0x1c440581e7017a 0x1eec36f886f00be)))))) (q (q (q (q (q (w 0x20bc06f867d0fd2 0x233428688d70a1e 0xc601888510a16 0x136c018894502c9) (w 0x1fa43c587eb0e2e 0x143c41780df0cfa 0x592018c50d11ae 0x229c03a8c2718ea)) (q (w 0x143c41784db0062 0x1fa43c587eb0e2e 0x143446b80df0cfa 0x24402f80c28063) (w 0x79c08b85a702ca 0x59664a87e2817b 0x112c3f780911966 0x76c28481810306))) (q (q (w 0x20bc26d80ad017a 0x19f43f587170a1e 0x79c28688d701be 0x79c05e81da835f) (w 0xa5404a8456817b 0x2f405380ab1316 0x36740c289df0d1a 0x20bc26d81e7035e)) (q (w 0x19f43f587170a1e 0x131c28688d701be 0x233401884cd1016 0xb455340bd8a16) (w 0x29c05687ef08aa 0x6be18380cb0192 0x9442fc8d211c8d 0x2b43f784550e17)))) (q (q (q (w 0x276478e47e3814e 0x6742c883991d5e 0x1f8c062808f033e 0xd7c0d781f3118a) (w 0x2dec06680d31186 0x17c03583071512 0x1e4445381170076 0x3a3c5e381691556)) (q (w 0x231c05e88510e0e 0x143c41784db11a6 0x1fac39087170eee 0x1fa43dd87e1135e) (w 0x143446b80df0cfa 0x202c26484cb098e 0x142c4668031099a 0x369c0fe8b12817b))) (q (q (w 0x1424467885104a2 0x230c5448359180a 0x46402f806b0606 0x229c08b81210076) (w 0x3a3c5e38169118a 0x15b4118845d0b3e 0x132440580bd10de 0xc426384cb099a)) (q (w 0x1fac3f487170f76 0x136c46988c70cfa 0x233406f850f105e 0xc628688d70a16) (w 0x210c42881fd0fc9 0x2f6183814d0fde 0x2f446183dd0671 0x117440588a7118a))))) (q (q (q (q (w 0x32fc50b84c70992 0x8c436f859f1ae2 0x1bcc46988c70ada 0x1fa43dd87eb0e2e) (w 0x2aaa05ec1170cfa 0x39c3838167088e 0x132c26487e510a2 0x4c46988c7098e)) (q (w 0x165c2e58c60833b 0x1fa43dd80e71e1e 0x115c1938d9c833f 0x6740cf88510122) (w 0x234c463830303e6 0x1fac38b80e509b6 0x45c33e87e90f76 0x2f443785a700fe))) (q (q (w 0x142c46680df0062 0x143c417850d11ae 0x67e14d840c833b 0x3b420d7cecf0cf9) (w 0x231468d880b033a 0x21bc1af88c3035e 0x136c08b8507017a 0x1fac38b850f105e)) (q (w 0x37c28588cd0cfa 0x35120cec50d11ae 0xc0e0f081dd015a 0x13ac04a8e4508f5) (w 0xf9c17c8783118a 0xc0c1e18b991186 0x17c50b88a70de6 0x18c463800310a2)))) (q (q (q (w 0x346c405801702ce 0x1fac38b80e5033a 0x143446b80df0cfa 0xbe6018850f105e) (w 0x1fbc26380a11b71 0x15b411886df038e 0x1eec39382f910de 0x334428805f0fd2)) (q (w 0x18c463800301a2 0x346c405801702ce 0x233433e87eb0e2e 0x143446b80df0a16) (w 0xbe6018850f105e 0x23142b683d50391 0xbe40f381fd10de 0x1c9c46388510006))) (q (q (w 0x202c0b38063002e 0x19f43f587171a36 0x37c28588cd0062 0x143c417850d11ae) (w 0xbe66308c048393 0x7240738f0f1512 0x231c00b816700c6 0x1c5c287882f11a6)) (q (w 0x19f43f487bb0fd6 0x37c28588cd0062 0x2e2a0e4c50d11ae 0x3b5c61143278316) (w 0x2344224866d11b2 0xd7c21384851142 0x114461846508c6 0x1df45448b7b0982)))))))) (q (q (q (q (q (q (q (w 0x231c2b68c6110de 0x1c5c07284db11a6 0x33c3f08a0b0fd6 0x20bc0e4815f136e) (w 0x1fa43c587bb0a1e 0x142c46680310cfa 0xf9e28688d701be 0x2a240228bdb1845)) (q (w 0x231c2ca8c050a62 0x142c46680df11a6 0x3ac1f3850d11ae 0x7240af80cf01ca) (w 0x1e2c3dd850f105e 0x37c018867d0fd2 0x34ca1f3c50d11ae 0x133461a8465008a))) (q (q (w 0xf0c5be8aaa888f 0x1c140f383030992 0x114079886f08ca 0x234c4638001023e) (w 0xc0e42880cf02be 0x202c1818d3318e5 0x57c4db83e7088e 0x1e2c3dd819d0392)) (q (w 0x1f843f48717135e 0x231c018867d0fd6 0x37c287882f09b6 0x143446b850b119a) (w 0x3944dc8c228063 0x21442a9850d11ae 0x19bc217419d8062 0x18c0b3804508c6)))) (q (q (q (w 0x3ac17c877d1512 0x1e2c3dd819d01ce 0x19f43f587e90e2e 0x143c41788d3118e) (w 0x235c28588cd01be 0x67601884830a1a 0x37c2878e8d105d 0x128c0e4c50d11ae)) (q (w 0x20bc46988c718c2 0x120c28588cd0a1e 0x37c35643038062 0xbe21f3c50d11ae) (w 0x1fa408c87bb0946 0x231c437867d178e 0x143446b80df11a6 0x23340e480310906))) (q (q (w 0x674287882f0a16 0x128c1f38c04888f 0x72446988c70606 0x143c417850b119a) (w 0xf9c17c4303833a 0xc424188d3118e 0x23422d3c50b119a 0x143446b80df0486)) (q (w 0x1c2c3f742438872 0x230c1af8243089e 0x1f8408b811b1416 0x169c398867d178e) (w 0x18c2238303019a 0x136c74788a70392 0x235c06f850f105e 0x235a121c19d0a1a))))) (q (q (q (q (w 0x8c2071c50d01c6 0x143c417886f0d5a 0x235c28588cd01be 0x135c76e42318a1a) (w 0x1154027823103ce 0x214404b846f01c6 0x31a071c0310486 0x76c0c184d702ca)) (q (w 0x79c04b8151014e 0x1d454a88a682cb 0x204c08b8c1d00be 0x37c287882f02ca) (w 0x154c0ce850d11ae 0x38c018824310a2 0x21bc05e85088063 0x37c287882f09b6))) (q (q (w 0x143446b850b119a 0x30d2018c03101c6 0x1fa4298878b0d5e 0x724072867d0c86) (w 0xc44058071099a 0x233406f850f105e 0xc628688d70a16 0x231c469845d0c61)) (q (w 0x341c36f8d710992 0x37c018855b07ce 0x143428588cd11ae 0x6fc64a83a2817b) (w 0x38e0f9898b012e 0x25c07180a7018d 0xc240f9884310a2 0xb0465440e38a62)))) (q (q (q (w 0x2b042068b7d0d56 0x38c46283cf095a 0x156c46988c71186 0x1f844d787eb0eee) (w 0x38e24188d70cfa 0x11ec3d587910fa5 0x26bc5be8c550cda 0x1eaa0b2c67d0fc2)) (q (w 0x6763c8839b1d5e 0x3af42db89f90b5d 0x236430f8b670bfe 0x103c62788a70cda) (w 0x1ddc3c884af033a 0x38c2c2857f0fd6 0x304c65f880b098e 0xf0c33e87e1135e))) (q (q (w 0x120c264816507a6 0xf9c05e886f0b3a 0x37c018855b0a0a 0x143446b850b119a) (w 0x37e46288c711a6 0x187c64a8805093d 0x214446c81e7012e 0x38e29887070a66)) (q (w 0x38c06f86c91a0d 0x156c1f38cbf1016 0x21bc2ce850d11ae 0x23342638031017a) (w 0x142c46685950a16 0x165c01883e70ab6 0x2334018855b07ce 0x10d461140318a16)))))) (q (q (q (q (q (w 0x19f447b87ea817b 0x103c1e88de681bf 0x32da071cc33081a 0xf3c4c141658992) (w 0x6fe1c082c8833b 0x27a0e4c5030d61 0x8c606280c903ee 0x90e1bc82a50591)) (q (w 0x34b4551427b84f6 0x87412883530bf6 0xc0e69f88448593 0x189a1f3c5b910c5) (w 0x222c6c3846f0966 0x335c3338c9905de 0x111e1b486030a1a 0x301c47885a51995))) (q (q (w 0xc5c0ae83d5079a 0x2be4603445d8216 0x26544d7866f11c2 0x12ec63744af8eda) (w 0x24c24f450395ca 0x47c4ad40938866 0x103c0b382e10232 0x11ec3f587770e2e)) (q (w 0x2a222cec5ed1d2e 0x28a22d3c119023e 0xd0437545cb89ca 0xd3a1a0c30b0656) (w 0x189e12b88df05aa 0x12f4318c14d15c9 0x2c2e985d1069e 0xc2c26f866b0706)))) (q (q (q (w 0x3fc1a046ad8b42 0x19ac1c3837f0d5a 0xd0618585a109be 0xabc356c0ff065d) (w 0x95c14a82250b62 0x1b7e1a0830b0b42 0xd2c14a83251b5d 0xd0418580d50c4e)) (q (w 0xcba192c5a10dbe 0xabe11285b1055e 0xabc14a86310c4d 0x174c2e884bd064a) (w 0x168400583410dbe 0x1104006400b8616 0xe0c33584dd1d7a 0x17345728059069e))) (q (q (w 0x314466a82950616 0x107a157c6370b42 0x16ba192c5b30de2 0x96c1928c310c96) (w 0x2c2d082af0ba6 0x10841148324855f 0x16842e885cf04b6 0x173a157c2af0016)) (q (w 0x30c421085af0c96 0x168400583250452 0x17b469e8e968017 0x113c441432580ea) (w 0x17c42d082af0016 0xabe33688be8017 0xedc1974341808e 0xd0445843b7844a))))) (q (q (q (q (w 0x173611286248883 0xf844df8225173d 0x18960aa8b388ba7 0xc2c55e89211679) (w 0x18c633a896e8c4f 0xdc236fcebd0b5d 0xdc61a7834d0616 0x2c9a385c31113f5)) (q (w 0xb9457b473181fe 0x1f4e5ab8f1a8efb 0x1f8e23784730b15 0x1f9620e8e631511) (w 0x3c82402c5f315e9 0x14cc5d94813827a 0x210e6b885950b2e 0xf3c6ca89ff1759))) (q (q (w 0x1aa416286a490c7 0x150c2a58894858b 0x77e0c181de8a87 0x28b2441c1471a8d) (w 0x42c39848cf87ca 0x4060fb81008e63 0x2d722bdc1f50af5 0x17c42e148df8226)) (q (w 0x174e1f285d28b87 0x370a261c5890985 0x17944b448e1821e 0x25163058c4891ef) (w 0x1bd24adc1e71519 0x17943d446f58876 0x1be172806e8f53 0x27fa243c4870f55)))) (q (q (q (w 0x49458247ab87b6 0x167603a859c92d3 0x257a01ec5db0079 0x178447445db8bc2) (w 0x26e656889729317 0x38c24efc39b1969 0x2182445c88b06a6 0x17b445f49f98bc2)) (q (w 0x11b42b786ee93f7 0xa2c1fa49ff8fb2 0x2dec606816287eb 0x28a633a895e941b) (w 0x1164006844d0b85 0x2540de45c38b42 0x6f61f583e30746 0xe8e1e78c5f1aad))) (q (q (w 0xa52516c67311cd 0x389c5028a359b82 0x199c1888a34940b 0x2a361d48d4e946b) (w 0x28161a483111409 0x118a54ac047117d 0xaa2242c465090a 0x2362553c55d0ac6)) (q (w 0x19c44b74ab78ce2 0x5e41b388d906d6 0x4140ee81811c52 0x20de41b848486d7) (w 0x9f2560c3570c4d 0xd8410f889705ee 0x2d8c10f88d895a3 0x8a45b14af58ce2))))))) (q (q (q (q (w 0xab406048d991b2 0x181458481d7054a 0x8cc1e1895f0a06 0xc3419d833914e6) (w 0x348c4b98b150cc6 0x5e408b81411276 0xe2c3d8882303da 0x22fc46c8b330662)) (q (w 0x26443f586f30eee 0x41c18b80050fc2 0x208c1c587b0820f 0x22fc083807d1656) (w 0x1baa083c7eb0eee 0x1ef40c184e5026e 0x2b405382951b5a 0x25c04a81030156))) (q (q (w 0x37846c588628283 0x13446d6857f1276 0x26443f586f312ce 0x1f844d7821305c2) (w 0x25cc3558aff0ab6 0xf0c1fc855b080e 0x6d404b89e313d2 0x26bc3f58777035a)) (q (w 0x2ac1c581ed0fc2 0x24a421c8a36835b 0x156c60087bd1276 0x7640f08d290302) (w 0x3045b882db058e 0xe2c55780ab035a 0x40c54f87eb0eee 0xd2081c88703da)))) (q (w 0x12440e081030646 0x6b644381ed0926 0x278a0dac4d11b59 0x6d40c281b70486) (w 0x19ec0bc836d035a 0x3041998405117e 0x19f444381ed0186 0x1ad820a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949194611137382822494212),(4,119860593524869),(5,127008962437301),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(10,15975150599754777567237),(11,153933305790469),(12,1040433780048076967),(13,99143871166988698312605766),(14,84634842762101855451463685),(18,515044718053547161499015979150),(23,108313439338637),(24,118209580621876),(28,1967609153070722035388248335024153),(30,108209191577182775023968263),(31,968374535534575763),(32,10551960982613777399815),(35,16979533911),(48,3800452665380647936007),(50,17047003262),(55,2398355975300804952081),(67,3732379363287785409671700084211844),(69,92369178460297),(70,1031423831812808851),(73,8707854109071897665669),(78,130302598054029),(90,2251609936497483573855380341899308),(94,1031445275376517253),(108,2576128490155799620174094440783916),(109,981886983952621719),(110,41376907135322437705855967366583164980),(111,544992733677674518),(112,1491011),(113,53171655395067583412431608611286155295),(120,1033125766064871907334),(122,4464580488031405154329),(128,8117414155484079988869),(129,282127912802614978388307400501068407462849217682546718),(131,34439442473982314113744024794341306895322478813239),(149,5030510527697029477226265910714449),(151,4685909891717588525078),(154,9371765736939972976680),(157,689133764974657566),(160,41874353377075499425344245589978677372),(162,767592950577887046731829927991),(172,117659824758836),(173,7896021713497137275014),(176,127008962699471),(178,193520556695583),(200,138555311210687),(202,8412530502476195242009),(203,140204444541154),(205,673467491848306707434458718216),(206,11806488200064608313361),(207,1441187619047710765),(213,136904499953716),(214,1544881232060343651681313779501575200175749549799466524702),(215,4686017987456105111574),(216,62870636581021727692275848),(222,544751955003740626332433989777),(223,105015240130715),(228,9408965508355027689662),(231,574461911225529116873083576453),(239,67102393593621030745907342),(248,1062975421308903557),(253,725163654659670032),(258,1261030437329993745),(259,55616823417928518548504709),(261,11363487112520941248532),(263,139103523110999),(265,1720444882952609847),(266,10773348927599370608644),(275,8707908163811694452869),(280,4219246330294658315468693994274948),(282,38552297673989447882213834889935224964),(284,2398355985746165399560),(289,12819341489),(290,10847144907794660253702),(291,10847144912193109417990),(306,2287643984011888607240),(307,58337607600936672474423449),(308,8194826372417464354146006098804744),(309,4685864843627962228761),(313,1720444884026400827),(315,38387453493357689371549721),(316,1337638912679927846),(317,57733181584613656612864136),(324,307041168527758110209454997532),(328,2150175607069896720337866884235308),(329,1139514613868953628),(330,12483674284),(336,8781695141206178586759),(337,168797668231353639991157475904853425307652),(340,307041169708493860410606764060),(341,5111711971772587458231506138464396),(343,138549740380200),(344,1400655222267109407),(351,13209309965838314905647),(354,210015244501039),(356,9187518980838741319813),(357,16979525696),(360,8818507533770757832839),(379,106115355779241),(380,980554901272097694701622673437),(383,12953534641),(385,136349643104280),(394,63476640706440619675851502282241908741),(396,1072087508490764745174706987016),(398,548888),(400,1002763471934474052089535889474),(402,544974042382540825),(403,8080642276071874658451),(410,1022571721747150195295640870967),(416,92367097618472),(417,572010483352567839),(418,1400689310483095607),(431,8191322758108935544991),(434,9187347846801680384148),(437,41875185032625158615301523482654982268),(440,614076294935477117661907976342),(443,544758600885731275451612209160),(450,1044961022799421573),(451,124258908332187),(463,1589840494832894014),(465,572017630178148407),(467,7181353014),(468,139100905914525),(472,70126220951325229083672742),(473,42207532655818064186526380050776989832),(475,9335083925129450070164),(477,194072325898302),(479,58337681405931764472766624),(492,1720444882952609823),(496,106115691372716),(497,106115691282591),(499,7261414630130764430353781572075586),(500,1148524020133961878),(502,105015642783903),(503,140200551833772),(504,140200551743647),(506,1135012671898640540),(509,9372022455321329352886),(510,1144019871287656606),(512,1044962122310688903),(524,80273342496835),(526,1261030437598470149),(527,108311694327940),(528,109411205955716),(529,116008275722372),(530,124804368744580),(532,1445725305683058743),(534,12101532542244747419653),(535,1459221259950268420),(539,125358017388676),(544,117659019452456),(547,41875732776545441840859784664675754081),(552,126458200178887),(553,10920927384338228887577),(554,126457663250566),(555,8080394567646874599564),(556,1121522216464916676),(558,5111615405194971976538526163918879),(566,15053020595190753755202),(568,112709740839044),(570,136901277958196),(571,113809252466820),(573,544992733879058492),(574,120406322233476),(575,6004321182859828938078344638955526),(576,119997989129293641252700230),(578,99143871166988697640960004),(579,307041169708493862060008423452),(586,1139535514053419196),(587,1148524020133961863),(588,7564052382712339865754),(590,1148538315932352583),(593,1787965337627672585),(597,12987985065750416711748),(598,4686017987456105152567),(599,53340384864557602414596622618540105752),(602,70126220951332925597876375),(603,1139548160719028412),(604,16711139381),(608,153934245339143),(609,77076954032733892203765910),(615,262472305868950137102397882384),(628,3579091739246523285552),(635,15089733919008555704326),(636,14093884489946221633567),(638,1540287703248461831),(640,3468379737509561810964),(641,9408965495159814340742),(648,14093884489946423107615),(649,138555176222806),(657,4685968442362645954608),(658,1144052860663341242),(659,38387195238940657437827097),(661,292768064666525718),(662,3579082717203525869585),(673,1117016417478754424),(676,1139540462795194525),(678,1148544913942167758),(683,9335169515514481582200),(688,17614238573113873849913672600012554271),(698,2555846082063747991168796903096350),(699,9150598493085333971064),(701,8301967182756440096913),(710,9335115471767049961629),(718,2454434025279854992525379355484164),(719,1585336894333091871),(721,15436906723),(723,14647012049144898576388),(726,933473892937211103989964546073),(733,1040457421158686884),(737,9187519006129992007815),(740,9371909852130196578344),(741,1017933924859789459),(742,8449626711987857039533),(745,1031430430359216309),(749,1135033558257049705),(751,1031425481885761669),(756,8412471989218493407262),(770,1148555359436914878),(771,623980117149097099099533393950),(774,12101532530699741241369),(775,6004316231099598000573751083728900),(776,70126220825223339737153670),(777,1338760365869130634451910846971913),(779,1639370194458083372),(786,8523364137141049639047),(787,7084378487253365866644),(792,138555109081141),(793,1648386740299874350),(800,1148554809681158351),(801,544992736026787920),(802,1040455772629491847),(803,1148555357825917087),(804,1144045712428351662),(810,515044718680813029445344657553),(813,572017632728588375),(818,124809335308436),(828,1819522427232485428),(833,125354527105048),(839,1144052860663316666),(842,121509860581509),(843,17282053273581863058021668549722177561),(844,32038674262801896899411984),(854,846776247694688403),(855,120960708673605),(857,14942159953224739758086),(859,968375087236694163),(860,31433842382078812268707848),(866,38386973864503722820165663),(872,2398355975300804935697),(875,1751936540138848260),(876,4685909874125201203225),(877,1769950938648330244),(878,1148548761762881695),(879,8707908163813708087502),(880,227053312335894),(881,1751958533056086060),(882,1823994134176776196),(883,1441187617906696221),(884,1842008532686258180),(885,7748447747163028619411),(886,1855552871975321687),(887,14094960859603549274190),(888,1044961022799282309),(889,3547447),(890,53332153065494),(891,3837283092686849622024),(892,3318031),(893,3350799),(895,3481873),(896,3547409),(897,824258248752439446),(898,3252501),(899,1585336894333083677),(900,136352394887288),(901,860288146155643045),(904,3449113),(906,3514649),(907,3547417),(908,3350811),(910,3416349),(912,3547421),(913,106115154485405),(914,4685896367174139985942),(915,3547423),(918,3350821),(920,99515802632216),(922,3350823),(925,138549739823144),(926,3481897),(928,3547433),(929,1769972931565568044),(930,14352044320389790793794),(931,1783483730447679532),(932,14499618272979467206722),(933,1819512527466643500),(934,1842030525603495980),(936,15089828501747556081668),(937,1176501089039917271056484411686916),(939,11252991316006586122306),(941,2213847999418284015624),(942,3449141),(944,950360688592978068),(945,126457864577158),(947,9408807852129016660127),(948,31435871654534059164729352),(949,8781695141208057888974),(955,3547457),(956,3187055),(958,11806479192864413949969),(959,3318085),(961,67103315912816914783772817),(963,3449161),(964,3481929),(965,3514697),(967,83571004678231),(968,14942340130748496445506),(969,1585336894333091919),(970,3318109),(971,572004985794191385),(972,80273342496875),(973,100615985537171),(974,6567757048903082606739),(975,1855551772463710237),(977,2398346971949840908296),(979,756685010740740136),(980,10920936392636995239961),(981,1396185707164606511),(982,1026900988382969956),(984,1441187618913329169),(985,864771401797632064),(989,3514721),(990,1134987379439861884),(992,1071983720075149383),(993,3449191),(994,3481959),(997,32947139744644019507281964),(999,1143994578694602878),(1001,100617461948569),(1002,963850593599782998),(1003,1585320401255981085),(1005,819735405523927094),(1006,1035908187637710950),(1007,684627416702812184),(1009,1144037465621446861),(1010,983009019209995691254937231378),(1011,53171269930242354252782666467992838150),(1014,1008886589873487968),(1015,810728206269186100),(1017,3416445),(1018,1121499673590669445),(1020,3137857),(1021,1026906485068472348),(1025,1040457421158785193),(1026,1121527164602982526),(1027,1720444884026662999),(1031,58488607943028570417822764366278213636),(1033,55616491376532992417734791),(1039,76169447754543311553478708),(1042,10921017453581997211673),(1045,193520556802065),(1050,1121500773102297223),(1051,6652887871751647589935397692555268),(1057,7139717697535322645810782765695020),(1062,828761849185247365),(1067,8120721449),(1068,68915560935102388437680265),(1077,100617462030469),(1080,9371770235597569949822),(1083,711649014467035166),(1086,139099495727144),(1088,71939646596776408078729384),(1089,824242854582845526),(1093,69822771817656272775520404),(1094,680095226618126344),(1095,999917328870719511),(1096,968389378672681031),(1097,1396149423549374502),(1098,1117012568181407864),(1099,1031430430090764457),(1100,591805464999363113123472277638),(1101,1182071540700682063875114361678087732961927189),(1102,75264155684703895750516887),(1103,824258248953725061),(1104,13208413748962578186278),(1105,4685909891719199383574),(1106,846826251026898296333595844695),(1111,1139528366354800704),(1117,7121271975400583823510),(1124,9150409303414520447096),(1127,869295345141883030),(1130,544992735825420310),(1135,1044961019980849285),(1136,8449347462419258081413),(1142,10920940888539839766533),(1146,846777347407683732),(1147,12101528030948404568089),(1153,9297992278594801811480),(1158,572008833883758614),(1159,21103644591356310488466182758950354988),(1160,69824827285535),(1161,1035933475532513344),(1162,623990997887383082222459519124),(1163,1031424932129874068),(1164,77078282130749907755303060),(1165,1044961022799282325),(1166,10921224649951181709317),(1167,9408654724793481027741),(1168,9408668240540568223894),(1170,1116972980930379896),(1172,59847953106111429574983815),(1173,17613609744133712665672854680073576454),(1174,1035926876180766772),(1179,140203236565190),(1186,4095636594410358423596),(1192,262474118076930293647676858374),(1197,67102135271649454511538321),(1202,1441221704109482013),(1204,56628540022791),(1206,140199813152820),(1210,1441187618913443871),(1211,188023401332823),(1212,626473226892776309469433274421),(1213,1261037035473543173),(1214,2892057),(1215,3579091739243838603272),(1216,855785096552554646),(1217,1441187619047546897),(1218,1697904892637011999),(1219,3468379737509561810952),(1220,247718871904206856),(1221,1035927977974374454),(1222,869298094323679385),(1223,869294245831483545),(1224,3383639),(1225,2810185),(1226,3383607),(1227,544992732268142614),(1228,154485544902678),(1229,279253415144636436),(1230,572010485164523551),(1231,7564052382712138514580),(1232,2629913),(1233,1071984270166614182),(1234,4685909891719199383577),(1235,423386195406520339),(1236,9335083925125624324201),(1237,188574767759422),(1238,7932928714643804070023),(1239,3383679),(1240,56826191963905616159858828),(1241,292768064666525734),(1242,933473892937211103989964414984),(1243,12987985065750416695304),(1244,1022615248536987143355796742169),(1245,1144040757646008425),(1246,3800484194429417340950),(1247,106115557138606),(1248,3579091736498750930966),(1249,3137889),(1250,4685968444013859700798),(1251,9408668240540568117398),(1252,1139538264443338948),(1253,436900847076171846),(1254,8560329705973257527465),(1255,2892097),(1256,176478126587984),(1257,29319919473864323361112112),(1258,67962582286406772106685809587392741382),(1259,9408668240540769443990),(1260,14905541226988472623148),(1261,1720444882952658999),(1262,4685864846374794895368),(1263,1441220604597739537),(1264,12987079838376689066064),(1265,57429843203460139597349006),(1266,1035911485299957784),(1267,86321931657268),(1269,756688860037414952),(1270,1116976830227611700),(1271,262470492037476332793191841836),(1272,126459139006569),(1273,846777897163399315),(1274,103366442524819),(1275,109413554888838),(1276,1035913684323213340),(1277,1134999473396588649),(1278,3416373),(1279,8276168942867201505423600160178242),(1280,8781695141206178586793),(1281,7121289988698641997972),(1282,8449464570855527096470),(1283,626467483461876802519519363217),(1284,544992733879042096),(1285,3383655),(1286,36266631649398491095385318849015126654392035491844),(1287,7121298995897628336281),(1288,227055460081686),(1289,436900847076171798),(1290,1860043274644168726),(1291,153934379556886),(1292,125354527137816),(1293,1396185707835744294),(1294,226503757905980),(1295,7121289990348647751840),(1296,571992890830938150),(1297,2629929),(1298,345764107516461582118808967110381446242440),(1299,345764107516461581816024105375965100703879),(1300,138553900974133),(1301,274854729019115366590001463342),(1302,125356540403766),(1303,3449175),(1304,3137879),(1305,1441221704109391903),(1306,1031424931995697321),(1308,3837359668177857445896),(1309,3837359667078345834504),(1310,3837359668177857462280),(1311,7342659925882862485639),(1312,572008833883758630),(1313,139100905971886),(1314,1139526167600537748),(1315,3449129),(1316,3837346153530684653636),(1317,828762948898160788),(1318,136899399237656),(1319,66499000599473590939918484),(1320,1540300898059345990),(1321,70124486732194071404748933),(1322,1139531116677685405),(1323,4685864843627626569753),(1324,1441221704109449264),(1325,1139534964633067667),(1326,1441221704109490207),(1327,572010484359217183),(1328,572010484359241759),(1329,16979329088),(1330,84631596599101415626055688),(1331,138550679355445),(1332,3800466176179530096665),(1333,810733705035423879),(1334,1008912431551160473),(1335,623979815286658158755778363540),(1336,3514711),(1337,463918594066292758),(1338,9187302802008508194966),(1339,572008834085085222),(1340,194068164886588),(1341,3579091739246523301948),(1342,188572754493532),(1343,2398346971950914674710),(1344,1261055728110739476),(1345,138555176681568),(1346,31435023104310517017395208),(1347,153941761531912),(1348,1787965337157812228),(1349,12101519014403300991001),(1350,1139548160517324957),(1351,1261030437330010129),(1352,1017933926738911410),(1353,1035947775090065607),(1354,756672915240050728),(1355,1071986469256175665),(1356,11990775497364351410180),(1357,846777897297813668),(1358,8117414157133750182035),(1359,9297875169613139968124),(1360,8449437548707872874653),(1361,1121496924677243028),(1362,3837359667078345818120),(1363,2515281263461092059099099277312028),(1364,2150098845719558013830939430526982),(1365,14610298737421724516418),(1366,138555176222816),(1367,103915996954781),(1368,1143993478645817425),(1369,139654687867004),(1370,16711139452),(1371,138550545711225),(1372,140202430685341),(1373,756695457309204614),(1374,828761849185280148),(1375,3837283093786361249800),(1376,9187343340453273714836),(1377,10920940892388331929607),(1378,1121499673590669476),(1379,631424381885793091214239760504),(1380,92368640614409),(1381,436899743067701265),(1382,3579082725447514095624),(1383,1121500773102297238),(1384,8560320680630919962790),(1385,2398324448454548594696),(1386,1400689309610598431),(1387,968382234062151812),(1388,3579060206899621445640),(1389,193522435891277),(1390,1261038134985170951),(1391,153941762449433),(1392,11437274089914821238809),(1393,572010485164728390),(1394,117661570228358),(1395,139654889193525),(1396,122414069709916001290829830),(1397,62870636653085369849487502),(1398,1261037034399776787),(1399,7674624745369370738828),(1400,67102504256071074493677710),(1401,138555176222784),(1402,1135000025903890553),(1403,1441220604597764125),(1404,1720444882482896927),(1405,163279154610184),(1406,10920940892388331929625),(1407,7674633752569565028488),(1408,1724939137402593367),(1409,1144019871287582878),(1411,963857191877664901),(1413,9298023809294114586780),(1414,9150553435095270719608),(1415,869298644079460476),(1416,314470321470415540720478142508),(1418,828761849185206425),(1419,37782769078483210838769672),(1420,846777897163571353),(1421,71937838568131166416920721),(1422,1022608598670675382811293573145),(1423,8523251547150365376687),(1424,9408654726441876037777),(1425,1612398074985766950),(1426,140203236565158),(1428,9408708773487305965734),(1430,571992890830938134),(1431,31435871776160389450563592),(1432,1022420481855627428),(1433,1022418282630906004),(1434,127008962560166),(1435,12101532540045590077457),(1436,8523224525002509566087),(1437,67102393539577835217404049),(1439,1135030266232430748),(1440,9371914350785645805694),(1441,828762948898250902),(1442,623989487800123290906336002184),(1443,963870386419851397),(1444,1724930340168450070),(1445,4685936917165254303791),(1446,66497856797758229383905413),(1447,1612345298226176038),(1448,4482952329251437458081546318782599),(1449,126455112474729),(1450,140203236565127),(1452,9297978755151536250903),(1453,8486322015906839584791),(1455,125354795540508),(1456,138553766936697),(1457,16913301625),(1458,1860056472005386327),(1461,572010485298987070),(1462,99140034721629317116772360),(1463,1121523316177797284),(1465,846777897163571333),(1466,12101532525199028715525),(1467,89464348038143194538647559),(1468,9150454357554480742416),(1469,14647012062339038109700),(1470,1720444883154198590),(1471,1139540462862303411),(1472,1860180168674123855),(1473,1585320401323122719),(1474,1072087508416986776079123554312),(1475,140204376555640),(1476,136902083264576),(1478,968373436358566035),(1479,212945636025492529259076435972),(1480,9372080983420290474079),(1481,75264044833085625088704680),(1482,1540278906014343187),(1483,9187518998430524686487),(1484,1396149973036507155),(1485,4464580466589988847624),(1486,1031424932129742981),(1487,869298094457921700),(1488,77078171589914098054824056),(1489,9297974246605583335548),(1490,8449613206687204286623),(1491,125356540370998),(1492,1026900988382969977),(1493,1540287703248216083),(1495,13208337187766832390185),(1496,14093884489946423025695),(1498,1040435979809628329),(1499,572017632325894231),(1500,125358687854678),(1501,9150589481488032718968),(1502,13208337187765825708079),(1504,9298023808193461977243),(1506,869299193969549462),(1507,544992731194376212),(1508,869283249304879120),(1509,1396185707164459033),(1510,1010196854899879905402200621122),(1511,68916889231285583149793437),(1512,136354743689336),(1513,138555109965944),(1514,9150553421901131186296),(1515,210015244132399),(1516,1720444882952527919),(1517,1477288986652753928),(1518,614076294861681134167680811156),(1519,76167972019532010070442038),(1520,4685909879623765975069),(1521,32038895664264827462058000),(1522,1396185707433091110),(1523,869298094457921684),(1524,8412706209390170570900),(1525,3088713),(1526,9298127387684947132540),(1527,1396146124343336982),(1528,136901278269492),(1529,122060220711062),(1530,1612345848115683335),(1531,1144051209851961470),(1532,13209454081026391023695),(1533,869298644079050780),(1534,1139516820879220884),(1535,18858582120),(1536,9298163434072474353694),(1537,4686035998006323879967),(1538,980554901272097694702830632989),(1539,623966514704295407736429379608),(1540,38386973832966430800470038),(1541,463918592052871176),(1542,168797668150216573936684183442075429158916),(1543,680100174420451336),(1544,210015244607582),(1546,3800421121490753363990),(1547,8456732736),(1548,138551418142844),(1549,10551960975468025602070),(1550,544992731194376200),(1551,19932323944),(1552,4464580462741496823816),(1553,120960709066900),(1554,1396185707835744278),(1555,12101532530699875459097),(1556,14094897809208430542927),(1557,869294245563146388),(1558,1441221708136063035),(1559,19949194611138482535448580),(1560,108312969494662),(1561,1441220604597854239),(1562,12101532540045589946385),(1563,120960708026389),(1564,990910128676315293),(1565,7932955736241568268447),(1566,1720444883154100286),(1567,66800715437450194964250757),(1568,76166975773704256911294488),(1569,7637744768021773295756),(1570,1040449725315408017),(1571,269902968788186869195566759980),(1573,194065480204296),(1574,572008834085142588),(1575,14905446628855839596585),(1576,1044962122311065775),(1577,2398346971950914674708),(1578,572008834085142576),(1579,31434469665959508711882777),(1580,1148548762098712766),(1581,9150287690829337731133),(1582,122408425186410819356295234),(1584,119688342092277903713206338),(1585,238048428613670),(1586,129757876101316),(1587,31433584114150981452873736),(1588,9334881263145949929620),(1589,4685896380920317272089),(1590,31433842382079911780335624),(1592,1585335794821480477),(1595,3579091732646768836616),(1596,63475837468670134038831197),(1597,139103724937380),(1599,1026900988382969981),(1600,1860056469454905366),(1601,70126220951332925597876358),(1602,4685864843627626627097),(1603,314468205850118613582657953800),(1604,139653278580861),(1605,572017632325910620),(1606,4685936901222000156713),(1608,66498484090639526938181777),(1609,138553767673942),(1610,7674633752569565028492),(1611,8523224525002509770911),(1612,828761849185288349),(1613,53198639737299335484866695),(1614,136903559970902),(1615,4685968444011913281567),(1616,68916667739741308687400985),(1617,1477237858623922246),(1618,1396151622303997977),(1619,139100570427549),(1621,1396172513696210991),(1622,421967749342159459622661945971799740268548),(1623,1612345848116158543),(1624,13209345994635333984324),(1625,7674638256168252850309),(1628,53199193144132843315757192),(1629,2576128492272046993798201755557932),(1630,1747456585514975276),(1631,193520556818449),(1632,828762947890700311),(1633,207264452165712),(1634,1540282755445891091),(1635,1049447026616762533),(1636,8449491592453157101716),(1638,68915560935102388437680260),(1639,62870636653085369849487496),(1640,120960977502356),(1641,1121476580557750358),(1642,1044961022799421613),(1643,9187550532977523703905),(1644,1585320400987488287),(1645,129757876101284),(1646,55616491367525793297211525),(1647,1788009870600118281),(1648,1720444884026351671),(1649,6752265023136403062824),(1650,815243901531111464),(1651,1540287703718486038),(1652,6004063715513162776193889242218504),(1653,1121527164602982497),(1654,56826646987983072070380302455355416580),(1655,33249297426092078395867158),(1657,188023401275414),(1658,1035925232349929606),(1659,4685968447862754230310),(1660,563003285842878486),(1661,1540278906014588953),(1662,1126026915805282482),(1663,1950128462002315286),(1664,3468280650071825137689),(1665,8523395679382683246727),(1666,1612349146651205719),(1668,1139538264443338916),(1670,9335169474277963497559),(1671,1121496924677243037),(1672,99516138307731),(1673,4685909891718998056985),(1674,436899747228540953),(1675,436899747228737567),(1676,106114952658996),(1677,153933305790481),(1678,1013425378033901716),(1681,1540300898059345942),(1682,4464580488032411901977),(1683,8191322758109539254407),(1685,68009715161149554038136982),(1687,8449455562006065258644),(1688,1040432131384615062),(1690,1396163716931960851),(1691,55315034761450421757214855),(1692,1860056470931382303),(1693,572004985794428959),(1696,10773348927599706152964),(1697,470472832268456805746699124823),(1700,14093884482798926438455),(1701,1031445275040972933),(1702,574474002033395901436303573126),(1703,1139548160517439645),(1704,7895967656007152246870),(1706,136354744500320),(1707,1720444884026400823),(1708,626467786025566774630070681732),(1709,887310293809905828),(1710,7563957791726800871560),(1711,138552827387990),(1712,8412706204991989383300),(1713,126457663250575),(1714,1144031963700273247),(1715,1139536614974202025),(1716,11806335077677747380245),(1717,9187307303958666682504),(1718,138553498476640),(1720,193520556818509),(1721,8053768216),(1722,16710811672),(1723,1010265461440143036158426333250),(1724,252559716987521837668862312452),(1726,125355600846953),(1727,1134986279256858705),(1728,14093884489946423287870),(1729,1040457422635385037),(1730,122113314174702019414515753),(1732,824258249356419222),(1734,864795044384989340),(1736,8560329705974398263431),(1737,119687567288493311217205314),(1739,89464975227449398050234376),(1740,12483698857),(1741,990907379897245829),(1743,124809201172684),(1746,1071984270166999175),(1747,126457663250599),(1748,14905446628856175190060),(1750,1135026966690889852),(1754,8523413693229088104591),(1757,1720480069539602523),(1758,1071984270166999111),(1764,125907236135081),(1765,38387859353261304466300969),(1767,1720444883556900943),(1769,100617461989529),(1770,38386973832966430800666646),(1772,981897982156013608),(1773,207262103035942),(1774,12101960385859286278169),(1775,38387195238940657437827113),(1777,15089914069593136472110),(1778,227056064118871),(1779,20771337592410081520240230993746149422),(1780,2535563670948496279326200072478766),(1781,14905446628856040955950),(1782,1540300898462031959),(1784,6198808639032118452264),(1786,76472675441731484377055377),(1787,1031427681043259561),(1790,153933305774097),(1793,1130507972356915350),(1795,55617081744409742328144007),(1796,8264965591174996852832),(1797,6789226074075533926550),(1798,69823915520285844989608071),(1799,15100510272),(1801,9150409306713055330424),(1802,9371774752393350267028),(1805,9187518997881305768086),(1806,9150301217023463555192),(1807,1044962122311000230),(1809,9150346253019401756792),(1810,9150337241971252297848),(1812,9297920205609078169724),(1813,6789217066326187810969),(1814,115461677083684206663426110),(1816,6789217066326523355284),(1817,3837283093786361233416),(1819,8560329705972452130985),(1820,3579082725450198777904),(1821,7342632904285098229892),(1823,9297983259302731743356),(1825,75566055071195379099197599),(1827,70126220757663846895968406),(1828,12101532540045724098568),(1829,1261055726500126740),(1830,53198602834803988945272968),(1831,1121523316176773159),(1832,837764099362381959),(1837,9335183032362355581100),(1838,67102135271650004401569934),(1839,433311053604868139712348897324),(1840,512560070679870683213390626860),(1841,1261055727171215367),(1842,3579091732647842619412),(1844,74959046177398833338679416),(1846,274853518764904977228000968708),(1848,6752310066280509202582),(1849,136354743648309),(1850,572004983512440852),(1853,125359358738485),(1854,139104864895072),(1855,122113314269300151913250860),(1856,136900472733736),(1857,1139532215585407016),(1858,139099496185896),(1860,3579060207449779937300),(1861,136354475475031),(1862,544992731194359816),(1863,66523205148692),(1865,1026900988382969909),(1867,25233924137),(1868,1540300898059345987),(1870,8117414157133615865989),(1871,67103020796430335752716433),(1874,572010485164728342),(1877,70126220757662196286144644),(1878,467994533489602041545992814728),(1879,14905446628856040898589),(1880,1860056471602651158),(1883,15237582615368918556697),(1884,139104864944248),(1885,11807303351597028188180),(1886,125908712800453),(1887,1261055727171264537),(1888,124830114095224165166227543),(1889,136353804386401),(1890,13023761630398553096200),(1891,51682885181447),(1892,16979787863),(1894,589329584920166268654061821960),(1897,122113314269300151913250857),(1898,1855586954687995935),(1900,1540300897656692758),(1901,69823804943402543954854023),(1903,3800466180030907883537),(1904,194070715285591),(1905,154488296685655),(1908,125354929758238),(1909,1860034479222349855),(1910,1116971880478351369),(1911,1144019320927789214),(1912,28412155085388391460806675),(1914,30527775260712291088408584),(1915,1143993478645227529),(1917,125355600846888),(1919,463918594066292761),(1920,6641530511650326749316),(1921,38386604798997516188327944),(1922,136902083084312),(1924,2150158270771006118245676664365097),(1925,62871669679760696772010126),(1926,122113314174702019078856733),(1927,193520556679197),(1928,1441221704109383721),(1929,515044718533180521813973803150),(1930,860257354326458460),(1931,102266461061265),(1932,990907379897245849),(1937,123615875086324775648419849),(1939,62871669679760696973426833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa546d68223187d 0x7043de8183030a 0x6d655789b1036e 0x74e0e881d306d5) (w 0x221c0f685530371 0x6e422b8dac8373 0x5e40da836d03a6 0x29c05680ab03da)) (q (w 0xccc202867b110e 0x6dc5578ab6836b 0x6d403e87bd0302 0x221c05380ab03da) (w 0x6de12883b0836b 0x1c3438b87bf1701 0x74e5728c828373 0x2d8a0ebc13917bd))) (q (q (w 0x14644b78367122a 0x76428b8a6c83b3 0x27d455e8bc083b3 0x88e26f830f0dd6) (w 0x109c59b8a110f09 0x2d6432185311e32 0x221c2b386690616 0x175402a82d886d7)) (q (w 0xb4402ac5f104b2 0x104c2088b2f12be 0xdac1958ccd161e 0x5cc4fd84f50f7a) (w 0x7fc41180731afe 0x7bc4438567117e 0x16d2168c5171292 0x8a42d08035013a)))) (q (q (q (w 0x7fc0b98b61086a 0xb4420a89f4806b 0x159c597895f006a 0x208c6bf888700e6) (w 0x252445f81ff03de 0xd60ec89fb0a2e 0x216204eccc30cf9 0x30620b9c00b0616)) (q (w 0x27ec6bf809d0aca 0x3c2c24d80c6813b 0x119421384c71e32 0xb3c6f2878508c6) (w 0x15944af834d087e 0x23c440f81730ba6 0x137c02f89fb062e 0x2c3c178830f10b2))) (q (q (w 0x1dc03e87bd13ea 0x252401a8179013a 0x7820b9c1d90a2e 0x19541f180ab0fc6) (w 0x1b044b98911110e 0x7fe58784f5098e 0x164c21385311e31 0x1fa43c587bb08ce)) (q (w 0xf8c59d42d18cfa 0xb442ad8567110e 0x2af4587817303fe 0x1ef426f830f13ea) (w 0x17c04e807d00ee 0x25244fd803502f2 0x25ba01ac1d90a2e 0xd601a809d8a32))))) (q (q (q (q (w 0xcec119864d0bad 0x184433e87eb0de6 0x27ec27a8b3f15ca 0x29cc4af8667000a) (w 0x5ce18588f1117e 0x5cc279843516c1 0x2d8a0b9c1170cd2 0x7640b981ff8bbe)) (q (w 0x23c20b9c517006a 0x24444b941d783ae 0x2a7c44381d70d82 0xd604e803502e6) (w 0xb943d8819b0c85 0x208c6bf87770e02 0x1ef433e80770fd6 0x76411188bf13f6))) (q (q (w 0x276483805f10ce 0x165c32189b7154d 0x1e2c49389671afe 0x27ec33e87e90f76) (w 0x221c22e847a82e7 0x27cc375838b0302 0x5cc03b87bd09be 0x64c483805f13f6)) (q (w 0x2345b1409d813a 0x2e7a04ec09d1c52 0x261433e419b961e 0x145c4a441d793f6) (w 0xb461e6847a8447 0x165c28f853b0641 0x19f43f487bb0c86 0x13243eb89ee85e3)))) (q (q (q (w 0x10341c782f105ba 0x10243738f0d1e1e 0x1fa43dd87eb0eee 0x6d40d643219d2e) (w 0xb846cb41ad93f6 0x1f4436d874300da 0x379469a84b10c66 0x10fc11d84fd066a)) (q (w 0x26443f587410de6 0xf2c1e78e970fc2 0x17c45b041b5878a 0x257c4b986351102) (w 0x257c302865f12de 0x241c1e789730786 0x257c302865f1b6a 0xf3c0f08973036a))) (q (q (w 0x27ec49389670786 0x24ec48381d7110e 0x24a20dac96f117e 0x1ef411882cd0966) (w 0x6040df82951b5a 0x76c0f08381030a 0x25c04880950282 0xc844118867035a)) (q (w 0x249c4b381b51306 0x5dc0b883550216 0x75c44389fb02ea 0x24ec0ae8903120e) (w 0x3a5c3f587770a1e 0xd9c45f822306c6 0x24a20c2c51912de 0x376c6d682330976)))))) (q (q (q (q (q (w 0x34440dd87bd0a8e 0x162451341b583aa 0x60c6d687bd052a 0x6d44f185290302) (w 0x24404a81410206 0x208c43381ad012e 0x249c4b389830642 0x5dc0b8858f0216)) (q (w 0x75c44389fb02ea 0x24ec0ae8903120e 0x3a5c3f587770a1e 0xd9c45f822306c6) (w 0x40e0c2851912de 0x27ba0a0c0970359 0x1b9c2ca84c90a6a 0x5ca0d6cf0d05e2))) (q (q (w 0x219c0a0882300e6 0x16046d68483035a 0xf2c1e289730b12 0x6142ad8103079e) (w 0x1fa444387770f76 0x27ec74b81d70fd6 0x5c40bb8907117e 0x259c481836306ce)) (q (w 0x88c085815d124e 0x143c49d851912de 0x50604e81788207 0x221c08381e5153e) (w 0x42c45f81d71d2e 0x1014081850f1276 0x5c628c896f0446 0x88c08582070281)))) (q (q (q (w 0x143c49d851912de 0x3c620a0c1e50206 0x5ce42684330cd2 0x221c0dd8eeb1da9) (w 0x36e0b68a9f01b6 0x7dc3da8cbf1045 0x221c0bc8eeb0ace 0x5cc06d8141013a)) (q (w 0x154c0b88e31051e 0x40c287893b0216 0x14644b78223080a 0x1b9c14840db88e6) (w 0xf143bb87bb035a 0xc843f587e90796 0x76445f89fb1d2e 0x259c24180db10ce))) (q (q (w 0x143c49d810b124e 0x36e28c896f0446 0x5e417881ed1afd 0x2a7c3bb809d1e1a) (w 0x3a5c44387eb020e 0x76445f89fb03ae 0x42c493896710ce 0x1014081850f1276)) (q (w 0x27628c896f0446 0x198c55c86471b59 0x2a7c691884d12e6 0x3bac4438141022e) (w 0x143c49d82231322 0x5c471880db080a 0x36e081809d0216 0x16ec19688df0469))))) (q (q (q (q (w 0x2bd42ec85db0b42 0x36c3f0867d16c6 0x2740b88e310516 0x40c28c896f0216) (w 0x2743608906813b 0x29443e0895e81b7 0x36046f282330c52 0x283c2b283c3066e)) (q (w 0x26444d780db12e6 0x3a5c3f587e10de6 0x22fc4c781f90cce 0x2744838a6d006a) (w 0x25bc111858f0216 0x40c287893b0a32 0x221c2578a5c813b 0x42c18b815d0fa6))) (q (q (w 0x2c641c5850f1276 0x40c04e88f10616 0x25cc28c896f120e 0x1a843378c0681b7) (w 0xc5c0ae898f01b6 0x23c4185851912de 0x2842083c10b013a 0x310408b87e10ace)) (q (w 0x27ec35089210cfa 0x41c01a81d901b6 0x274478830b157a 0x143c4b7893b0206) (w 0x57408582230a32 0x1ddc4c14035862e 0x36e0f68812813b 0x34da081c30b0695)))) (q (q (q (w 0x41e46787bd0096 0x8cc11d8b2512bd 0x1acc08d8bc68283 0x10743bb8f0d0dca) (w 0x5c633e87eb0e2e 0x1d3c746806705cd 0x3abc37186e50d66 0x1ddc3798a590f56)) (q (w 0xe3c1cc81250236 0x19f425681af0fd6 0x19e0d7812502e2 0x30e20b8c33301c2) (w 0x35942ca41738aaa 0x61603a897e82ef 0x6b60b18f2302d1 0x33da0d7c5650589))) (q (q (w 0xe4429541b58476 0x7561808f16837f 0x1efa0ebc3d51339 0x1f946c9409d813a) (w 0x285c617889b023a 0x231c4698e6302d2 0x76603a8515119a 0x76e78887f9035d)) (q (w 0x1db43ba87bb1701 0x88e1068b16840f 0x8c61ce853d1c71 0x153211ac3cf0811) (w 0x91c13442918c82 0x6b40ed8c2d003e 0x6b60008735134a 0x229c0edc89d1c35))))))) (q (q (q (q (q (q (w 0x2aac67684a3035a 0x165c264846d0f22 0x1d0451787bb198a 0x14cc29c87770e2e) (w 0x322c40087fd0ffe 0x17dc66b8629100e 0x236c4d285651186 0x231c46988cb032e)) (q (w 0x1454466882f17e2 0x16e433d8d19118a 0x10ec51e42478a1a 0x16840d542698992) (w 0x272a123c519048e 0x8447b42c58aba 0x1c343c281d902d2 0x132c2648de500ea))) (q (q (w 0x229c03a85e5147a 0x14544668565105e 0x1fbc3cd885083b3 0x10d45b5824f0a7a) (w 0x28d46e483c30696 0x23347058a75140a 0xbc61ae8bf10a2a 0x884405830714a5)) (q (w 0x5244e087ef099a 0x15941788117029e 0xd742fe8515119a 0x21bc0918c0885e3) (w 0x149c46181d905e2 0x20bc49686bb11b6 0x231428a88cd0a32 0x91c468867b1a32)))) (q (q (q (w 0x309a0d5c4750356 0x25457741d98bda 0x6ac0ac88d6848f 0xbc6264859682b3) (w 0x56210ac21516ed 0x19b44b640318062 0x6ac46b803111b6 0xadc15e85c68063)) (q (w 0x28c06881c682b3 0x3461e586e28147 0x358a0d5c04d04c1 0x1a341c441c7897e) (w 0x2e7444189808643 0x165c14d80b4866b 0x2f645be83d91ae2 0x26bc3dd8a5d0a22))) (q (q (w 0x1fac3f087e90eee 0x220205ac3d518aa 0xcee31a85a10be2 0xc21b5c9bf0061) (w 0x19d40184389875e 0x6d61e781b4875f 0x41a1d8c6770061 0x245c435819b01fe)) (q (w 0x2e8a083c89705ee 0xd844df8c2b13ea 0x41c69288f085ef 0xd44238b6315ea) (w 0x11c4af843f0bb6 0x41c2fa8ad0820f 0x94c12682f687b3 0xfe60238b6285ef))))) (q (q (q (q (w 0x11c17b83d916c5 0x10fc3b44107820e 0x211c45f89fb00ea 0x8cc0cd8209006a) (w 0x2dcc3de825b12be 0xd444df89f50616 0x221c71f86068337 0x66c73a82f791e2)) (q (w 0x3943de849712e6 0x26fc4fa8be716e6 0x211c478830b06a2 0x15cc46a419b806a) (w 0x45c5b185df05ee 0xd44594834d12e6 0x22fa17bc8f10616 0xf6601a884700ea))) (q (q (w 0x8241ec82331841 0x2e8a1ecc9fb117e 0xf64196440781fe 0xd441858255080e) (w 0x27ec0cd83e505ee 0x1b3c4b7419b91e2 0x25220cdc19b05ef 0x10460ca83d98a16)) (q (w 0xd44238bed0bbe 0x1042209c93b0616 0x24ec2098bc50ba6 0x22fc47883510336) (w 0x211a0cdc035108e 0x394209c0351d1e 0xcc41128410882b 0x211c1f583e3137e)))) (q (q (q (w 0x285a208c4f5006a 0x221a22ec1211332 0x211c20a845d0822 0xcc2208c3c3006a) (w 0xfac1f189bf044a 0x24ec09480de88bb 0xf0c01a88470822 0x37e0cd89fb117e)) (q (w 0x2d8c46f865303e1 0x1046333830f0f7a 0x307c3d441ff83fe 0x14940a08c2088eb) (w 0x82419583a119fa 0xd44238075065a 0x333426f847512be 0xd442381ff0f7a))) (q (q (w 0x27ec208832d0412 0x50620388bf0336 0x221c0c58d4d1d79 0x4a40908d111276) (w 0x11d44af8c1d022e 0x137c27985ab0b52 0x211c19985df0f7a 0x10441968209006a)) (q (w 0x101c45f819b13f6 0x211c03a8b630282 0xbe20a0c8bf006a 0x1fa43c587bb136e) (w 0x1d0430741ff8cfa 0x12144af878d0476 0x30042848439089e 0x1ba4395878103fe)))))) (q (q (q (q (q (w 0x104c07586b316f6 0xdc4938967062e 0x65403a85a509b6 0x48408b84f51292) (w 0x104601a88470236 0x219c19581e9077d 0x484443841117f6 0x265c01a8847082a)) (q (w 0xd442388bf0a16 0x50406f819b13f6 0x27ec07a88be81bf 0x24ec01a884701eb) (w 0x2a3a06fc19b01be 0x208c090814197fe 0xefe0f481fd110e 0x113c3a0891d1669))) (q (q (w 0x11d459b895f0f1a 0x4c00f80210f7a 0x221c5c68413185e 0x4a409281211276) (w 0x211c4338927062e 0x211c0a08949006a 0x7e4118b63006a 0x14c026864f0191)) (q (w 0x168459a8c830b9e 0x8474741418be2 0x27ec0a0843908c6 0xd442388bf00d2) (w 0x104e5ec8be28823 0x257c23a8d97041a 0xccc4b380690822 0x1e2c3f58741016e)))) (q (q (q (w 0x1f844d782130fd2 0x211c60b89fb0cfa 0x104a034c8bf006a 0x259c23a8d970532) (w 0x1bba106c0750426 0x7643bd84c90ef2 0x257c0a08439090a 0xccc0348075041a)) (q (w 0x1fac3a08c17016e 0x1fa43c587e1135e 0x211c45f89fb0cfa 0x1ef2034c5a5006a) (w 0x17c40a0844f070a 0x2f945f141418b42 0x365c14c8bbd03b3 0x5044af823b08ea))) (q (q (w 0x2e4449d8b8d00ea 0x282c5b180690aca 0x1fac3f086f30e82 0xc243608c170cfa) (w 0x259c202801f016e 0x219c4a483bf0666 0xd4423819b13f6 0x17c466a401f917e)) (q (w 0x101470740698b42 0x142c49d401f803e 0x66c07a893a8283 0x285a07ac035108e) (w 0x1fac075871716f6 0x1d40ff8e971d1e 0x259c4a48c1903ff 0x142c01a8847124e))))) (q (q (q (q (w 0x66c4fd88bf01ea 0xcc200fc2f7003e 0x293a07acb311236 0x187c24f419b8a8e) (w 0x160c5d0420d89ae 0xe1648c803085ef 0x20121dfc67311f9 0x2dec63044118c6a)) (q (w 0x105656a8bca8827 0x32e223ac6710061 0xd7a248c25f19ea 0xd4401844938b0a) (w 0x134025834c86a3 0x126e3918030892f 0x2a612a80a905b1 0x37e49d810701bd))) (q (q (w 0x1fb2083c035108d 0x11c49944ad81fe 0x12c6023892e895f 0xeba272c0471261) (w 0x299c01844fd843e 0x149628a88e48a3f 0x23c432584fd0b61 0x16842928cd70d86)) (q (w 0x1b0c28f44fd8be6 0x65c5db88f28a3f 0x16842928cd70c52 0x14a628688e30be6) (w 0x11b2208c6a10821 0x13240018791035a 0xd9446e859702d2 0x2abc14a8037061a)))) (q (q (q (w 0x18dc31c8cd503a6 0x1d0451787bb198a 0x1ff43ff87770e2e 0x23cc40385651002) (w 0x20c447180750822 0x214c28c850d0222 0x14a429e85330a72 0x23c447580e10b72)) (q (w 0x149466b86290d86 0x13f445485f30b42 0x1d320d6c51f062e 0x27fc10582731e22) (w 0x132c4fe89af0eea 0x1c3c38687150372 0x159403a81691cca 0x3c446f58ed283a7))) (q (q (w 0x1eec6b889fe8417 0x1db43ba8207135e 0x3a437286e90416 0x159476381d301de) (w 0x259c493850d1276 0x65c4b986290b72 0xc42f985a119ae 0x6da0e9c8bf0016)) (q (w 0x211c0e9835d146a 0x16842f98c510a32 0x9ce2e5800e83a7 0x74e00583af03a5) (w 0x74a1b2c519108d 0x241a0e9c1ad0d86 0x74c00586c3075e 0x2a0a0e9c1ad0d9e)))))))) (q (q (q (q (q (q (q (w 0x6b60d681d30016 0x14647648515125d 0x6b60e9850d035a 0x76a0e9c6751559) (w 0xd3433389cd0a0e 0x17ec128835d068e 0x104653e84fe83b7 0x1f9227ec1ad1459)) (q (w 0xc643c6451f998a 0x1d3218cc073166e 0x2c2c5c945298736 0x20d459c814f1606) (w 0x2c7a2c0c30b06ae 0xd5c1d843e587ca 0x11242c285088b13 0x15b44e88a328b53))) (q (q (w 0x171e0ca80308b77 0x24fa2e5c6751275 0x6b473d45d78ce6 0x23d406a8e3a8be7) (w 0xc2c32882431402 0x2d222facd31176a 0x222c57c85730872 0x3540a68a6f125e)) (q (w 0x17d4141804b084a 0x382408b887b036e 0x9445da82c91a62 0x1aec4a586c30616) (w 0x17dc36788fb06ae 0x193c0d888168ae7 0x12c02885d50da2 0x20ec1ea825b0b02)))) (q (q (q (w 0x5ac43d87ed1c76 0x333470480e501aa 0x252c361830b035a 0x1b3c47d83570d76) (w 0xc42b988b30bee 0x319a028c8e50be6 0x5ae08b85eb00ea 0x5ac0d8c5191075)) (q (w 0x1b3c53783470466 0xd5c2b988b30d86 0x5ae55182090616 0x325c5cb851902ad) (w 0x44c0b58aaf04ae 0x14400380050fea 0xd5c0d6893f0616 0x1e47285f30062))) (q (q (w 0x189c59c81130959 0xa82028c30b06ae 0x333406a87ed1c76 0x2abc0b540d58616) (w 0x1fd41218113163e 0x144003865101aa 0xd5c18586cf0ae6 0x239449f85f30062)) (q (w 0x1e28a85f7035a 0x23c2028c639088d 0x31da06ac4fd0d86 0x11242ea415780e2) (w 0x325c583416b8c6e 0x44464c8627199a 0x6b41df42a18616 0x111e36786c3120e))))) (q (q (q (q (w 0xb243128425036d 0x94435b85f70616 0xeba0dbc0d506ba 0x143441c88b1032a) (w 0x29ba0cac007035a 0x3aac07f80dd1116 0x6dc2fa82830096 0xc2c1648bb51a62)) (q (w 0x1b0c00385f70062 0x354128835d0d9e 0x76c0e78eaa81bb 0x386c43c8149029e) (w 0x354128835d0bee 0x1c06e8c030a1a 0x14640ca40dd888e 0x376361851301ba))) (q (q (w 0x32fc4118adf1ad5 0x3b0470d870d0f6a 0xd942b2835d04a2 0x1b0c06a80dd09ea) (w 0x22343134195800e 0x6b41508581080e 0x14642b286bb0d9e 0x65445f8075000e)) (q (w 0x35406e84f506ca 0x6b44aa83b10d86 0x6b44aa85890d86 0xebc0cac6c301aa) (w 0x85c02841b7862e 0x6b41508d0f1932 0xc2c36786c3000e 0x217a0e7c0d506ae)))) (q (q (q (w 0x45c56741db8ce6 0x14f45b583c31426 0xc428c81cf03b6 0x13d42b28195036e) (w 0x35400381ad01ba 0x35620087ce800f 0x1c55a81ad1911 0xebc4b940078d76)) (q (w 0xc3c35640dd9d92 0xc1c77b87a2832b 0x8cc4c441ad85b6 0x6de142827d00be) (w 0x3b244b98397035a 0x73e42481291212 0x62015c02b01a9 0xac1408285054a))) (q (q (w 0xcb4198830d061e 0x1a040e780311666 0x17ec28c8065000e 0x13bc286893d1182) (w 0x24f428c80dc8033 0x514545402b8a1a 0x26542138ebd12ae 0x1c3458e87130f12)) (q (w 0x18dc094807502ce 0xc343468cfc81ab 0x11cc6b08069052a 0x226431c800501aa) (w 0x2124131833319ae 0x143449e80070a32 0x1e42002c4e70bee 0xe2c2f58d85136e)))))) (q (q (q (q (q (w 0x199c2d0832f12ae 0x25ac19980e1000a 0x1dd4389878915b2 0x59c38b87bf0e2a) (w 0x1464424812900ea 0x1c286893d00ca 0x3562ae84fa800b 0x59c3868991000a)) (q (w 0x146442480750252 0x143449e80190056 0x2424003894b09de 0x16c2002c6cf0a2a) (w 0x13ac00240198c96 0x145b78bf6800b 0x36640db400580ca 0x94c13e402b861a))) (q (q (w 0xe2c07f87cf035a 0xac194832d109a 0x19420281cf0062 0x212409486810cfe) (w 0x1c286893d0a32 0x1b3c4844005800a 0xae35d8005800a 0x1dd4349829f081d)) (q (w 0xe6c38787150fe6 0x5161e281be81bb 0x620d6c21f01e9 0x662d08ceb043e) (w 0x7820dbc9af1aad 0x14540d841bf83e6 0x24fc3398aac8363 0x15b41ee8b6a839f)))) (q (q (q (w 0x94e367883283b7 0x8cc452429f8a32 0x15943fe8a2f1482 0x65c00283cf1a92) (w 0x20e4339883d0b42 0x146414f81b1000e 0x68e0bd81a2832f 0x35d2085c10b0061)) (q (w 0x1a7a0cbc19709ea 0x151426e8cfd063e 0x1b0c42341b18d0a 0xe8a0cbc519032e) (w 0x24211429f873a 0xa966f888be8543 0x170a164ceb70dd9 0x23e218fc6371d7a))) (q (q (w 0x22aa14fc85b053e 0xe7442d439b854a 0x328449743a391f2 0xec60908166875f) (w 0x28bc19e8e4f19f5 0x355c40087fd0de6 0x1c0cb8129079e 0x111e4478264867b)) (q (w 0x3b3219ec33d0bad 0x141e7833d0c52 0x23ec45980750d76 0x1c0cb850d125e) (w 0x356a19ec5150bee 0x200c10f8e3706f6 0x6b62d08069035a 0x6b428a8691039d))))) (q (q (q (q (w 0xcf401885f706d2 0x73c3618aac839f 0x269401541cf8d9e 0xae3868a171156) (w 0x1c35d8eb70009 0x1b3c01581cf032e 0x73c0cb80070252 0xcf63408ca68057)) (q (w 0x38c414581ad00a1 0xcf408885fb06d2 0xac0d6c031039e 0xc341c38320867b) (w 0xc7c557829509ba 0x1a467588990c72 0xccc2868ca10b42 0x73c0188197000e))) (q (q (w 0x2e2218fc33d0bee 0xa2c02843218d9e 0x73c18f80310d86 0x1440888e3080a3) (w 0x14618f803106d2 0x17ec0188019039d 0x14618f80510033 0x116218fc1110061)) (q (w 0x34150433d933e 0x5a2139c2730543 0x126407281e71592 0x13741398459067a) (w 0xff40cb85a119fa 0x6b435d80070666 0xde4018830d0d9e 0x9ce02883810706)))) (q (q (q (w 0x9cc19ec50d075d 0xfec6ab88010e2e 0x163c01886290c6e 0x6b40038333032e) (w 0x73c19086cf00a2 0xcf2139c6bb000a 0x163c018827319d6 0x344c0e781ad032e)) (q (w 0x1441e186bb000a 0x1460e78197000e 0x6b62ae85351425 0x1b0c002829f1275) (w 0x328467586290522 0xc40cb80070056 0x143402886cf039e 0x215429e89068057))) (q (q (w 0x59c2cb845b1baa 0x1594164870d0f6a 0x143464981291d6e 0x6435d86c3000a) (w 0x65c3678051000e 0x165200cc02b039e 0x18bc4e2402b873e 0x20043798bca80a3)) (q (w 0x6633a8018839f 0x9ce28686c31276 0x1aec00288a315e5 0x9cc09486c3155a) (w 0x1600c8007032e 0x1eca003c3690061 0x34200cc14b02a2 0x19d44f540d1878a))))))) (q (q (q (q (q (q (w 0x24424883468297 0x53c67183ed1576 0x145518627157a 0x9ce0ea8cb2832f) (w 0xa464048ac91c91 0xa7e270857f1c85 0x1a3a190c3ad0061 0xeac194433d86fe)) (q (w 0x73c5d84369844a 0x27ac540882c839f 0x19b445e437981ca 0x10cc611437b8d9e) (w 0x31e4018437f821e 0x1ba42d38aec8703 0xe0e2b5846d1556 0x11021c3cb730061))) (q (q (w 0x5846be439f8a16 0x329c23a43ad96a6 0xa3413943af86de 0x1e6c0f387830f4e) (w 0x10340ac8eae851b 0x337c0c741598812 0x54450828f090a 0x3abc119825f02f6)) (q (w 0xf0c1e9837103c6 0x1e44555877b02b2 0x22ac78787070e8a 0x19ec0ae88b9115a) (w 0x1fac3bb84a108f2 0x1eec3c587e11416 0x213c45b867d0fd2 0x63c0f98af0831f)))) (q (q (q (w 0x12cc25f8291051a 0xd7c21c84490896 0x19f43f4878b02a6 0x2220c7c4db0b0a) (w 0x22fa0f9c0c91966 0x13c3b1428d8d92 0x71c04a8aeb0182 0xff643e88be8183)) (q (w 0x28aa1bdc40506f6 0x6be40381af1852 0x116674e8a9d0f4d 0x28a05ac56d0169) (w 0x128c2d381631836 0x22fa051c06b00c6 0xc223cc5330d6a 0x109c0318c390706))) (q (q (w 0x6c22f8465085a 0x14c43f587170b22 0x6e3f4878b1946 0x5a40b380210b4d) (w 0x1dec00d80a308c6 0x1d1455580e30df6 0x1c5c3bb82a908da 0x1e2c65187eb0e4e)) (q (w 0x230423c81930fd2 0x22e44568165016a 0x1e2c14880b70f76 0xdec455867d0fd2) (w 0xea4157401b8872 0x165c26381f30156 0x28e16d886d03ce 0x117c2138c3908e9))))) (q (q (q (q (w 0xe2c50480a30b22 0x6c43681e708b2 0x14c414887bb02ba 0x19f43f4878b0872) (w 0x1445e837b1156 0x27dc23a401b889e 0x1f4437788c08147 0x12ac2c887490d6a)) (q (w 0x28c611842708be 0x26bc2dc88b9115a 0x328c29887bb0fc2 0x19f43f4878b0872) (w 0x14d42278005117a 0x6c427853d117e 0x140ae858f0a36 0x5a401080f28037))) (q (q (w 0x364c38284a308c6 0x115c5f440f3972a 0x366c0f9c0bd0866 0x136c3d386950122) (w 0x22c4224844f171a 0x22e4456811101e6 0x1f844c887eb0e2e 0x6c2cc84cb0b2a)) (q (w 0xa440f381930f76 0x22f433e87e90f16 0x3ce0188439000a 0x1a5404881f31845) (w 0x19c407941f383ce 0x118a079c005117a 0x31842138c3119be 0x1ad474188c11846)))) (q (q (q (w 0x22b41c582a517ba 0x16543c584391172 0x3cc22784490996 0x1fa43dd801b0b32) (w 0x22ac00288bd0cfa 0x4d2079c15d06f6 0x22fc45a86b50016 0x3cc23d866d0cde)) (q (w 0x113c33880310146 0x22ac00288bd10da 0x1445e844106f6 0x3ce35a82ae8147) (w 0x28c2cf82a59182 0x19f43f487bb0036 0xa9200dc005117a 0xdec455867d016a))) (q (q (w 0x562051c8ad1172 0x3c3c3c885750d46 0xdbc145895a854b 0x44465385071bea) (w 0x22c4152884f0aaa 0x17045fc8031152a 0x10e445c88ad0ce2 0x282c3f587770cf6)) (q (w 0x19f43f487bb0fc2 0x156c45f886d1156 0x57435a88c10abe 0x1e2c148801b116e) (w 0x10e41bd867d0fd2 0x369a152c8bf0146 0x4d408b8371031e 0x5645e388c10786)))))) (q (q (q (q (q (w 0x14d43c88c0d0d6a 0x10e40ae88b9115a 0x1ddc00d88b70cf6 0x21b43f08a0b0fd6) (w 0x2a5445888bf0146 0x165c26485951ae2 0x19f43f487bb054a 0x18c035837b1156)) (q (w 0xf0c25d81de826b 0x75404b840d1bb2 0x295406480c305b6 0x17c09a884f03ce) (w 0x1fac3bb801b038e 0x21b421c878b0522 0x2a5445888bf0146 0x1eec1528597098e))) (q (q (w 0xdec455867d0fd2 0x118c61b81688037 0xa942ca85310036 0x1c5c21c8a951162) (w 0x1fa43dd878b0fd6 0x230200dc66d0cfa 0xe5c18f40a38d76 0x30e45586910736)) (q (w 0x45c2e4835713ad 0x58c638886d1152 0x1c443dd8e4b1502 0x4d645887710eea) (w 0x27bc3df856318e1 0xde40d6871701ba 0x20d44548129078a 0x102420783c30572)))) (q (q (q (w 0x20b4427853d026a 0x30c4f5811119ca 0x22ac45c88ad01ca 0x4d601888b10d9e) (w 0x45c0948ac11151 0x1aec2e441ad8d9e 0xa4629982c483bf 0x22fa152c56305e1)) (q (w 0x2b3c018414b8296 0x78c0d381e0855f 0x16642458134834f 0x30c29e8675034a) (w 0x1c3c38e86cf01ca 0x44442787170f7e 0x3c52061c6750062 0xc409a8acf0a72))) (q (q (w 0x22a446085c90cea 0x58c08b81290d76 0x143407288b10186 0x30e45f814b105a) (w 0xc2088c5851bb1 0x34ec0514135861e 0xd5c185832b0716 0x345429e80391152)) (q (w 0x22b40188519105a 0x21b433a86cf1156 0x28e6f28a1c8073 0xd5c18581e7032d) (w 0x31ac4c388a91592 0x1b3c45588c10b92 0x22c400288b7087e 0x20b40d686bb105a))))) (q (q (q (q (w 0xe433a80310a32 0x213c061850d1162 0x284a01cc8bf0a7a 0xc40d688b103be) (w 0x22c428c882d0e76 0xe601c80c30a1a 0x3492061c04712cd 0xc20a5c43f0bc2)) (q (w 0x3b475d419786c6 0x2bac0e881bc835b 0xc20dec3e305fa 0x85c01841d1876a) (w 0x85e194803083bf 0xc215cc32d0061 0xd5c01842c58656 0xc3e1d0803085fb))) (q (q (w 0xc2194c3ab0061 0xcc4018432b865e 0x45618b8114865b 0xc2086c10d0061) (w 0x3dc01840fb81f6 0x3fe07f803081ef 0xc2089c1130061 0xd9c018432f86c2)) (q (w 0x87610e80308663 0xc21a9c3530061 0xc2c018435586aa 0xd5e18b83bc8617) (w 0xc2186c30d0061 0x87c0184361874a 0x8961128030843f 0xdb2114c2290061)))) (q (q (q (w 0xc5c1154363862e 0x8be18b822e8457 0xc2191c3230061 0x2a6c01843678772) (w 0xdc6562803086db 0xc21bccaaf0061 0xfa4018437b9546 0xe6e55e80308707)) (q (w 0xc21d0ca6f0061 0x2d0c01843a59486 0xed659980308757 0xc21dccb8d0061) (w 0x56c01843bd913e 0xfa648a803082b7 0xc2216cbc50061 0x2f74018443397fa))) (q (q (w 0x11665e780308883 0xc223acbe70061 0x3264018447997f6 0x124641a80308917) (w 0xc224ccaa10061 0x2c5401844ab9a5e 0x13ee3758030895b 0xc227ec9170061)) (q (w 0x23401845079496 0x144e6878030811b 0xc22aecb210061 0x27dc018457394da) (w 0x16266cd80308b03 0xc22e1cd890061 0xc5c6c645c9973a 0x17ce38180308baf))))))))) (q (q (q (q (q (q (q (q (w 0xc22face150061 0x332401845f79a62 0x181648f80308bf7 0xc2303cdf70061) (w 0x329c01846119c56 0x18ce18b8d588c4b 0xc2320cac70061 0x263401846479ace)) (q (w 0x194663480308c9f 0xc20f8c1f10061 0x237c018465394ca 0x19fe4d480308cc7) (w 0xc2340c3171e01 0x2c6401846959406 0xaae18b82aa8d47 0xc2356c9f50061))) (q (q (w 0x174c018400b8016 0x189e31380308ba7 0xc22e6c5cd0061 0xedc01846b799aa) (w 0x1b463988030876f 0xc218bc31714d5 0x40c01845df8bbe 0xd601a80308207)) (q (w 0xc20b9c1730061 0xcd401846db8ec2 0x1b8e6e98030866b 0xc2083c1070061) (w 0x117401840df81be 0x3d607a803088bb 0xc20cac1950061 0x7c0184407880e)))) (q (q (q (w 0x1a60348030803f 0xc20d8c1b10061 0x135c065403186d2 0x53c0a487d486d3) (w 0x1a2c186866a8293 0xc341b0832a8d17 0x195632a836a8dd7 0x21a376ca0b175d)) (q (w 0x225417981ef1886 0x62c14a809f0782 0x387427d837d0302 0x10c42738087924a) (w 0x336c63280550452 0x1a9430a895d0c52 0x26444d7869312ee 0x27843db87b50fe6))) (q (q (w 0x1b0417989710aca 0x15cc22e832906d6 0x19cc4a98691032e 0x19d44f68d730b1e) (w 0x25c202ac38b108a 0x2c477833b1a92 0x45c2f988ee85e7 0x17146798baf0466)) (q (w 0xbcc4ae843f0bca 0x19cc4a98675117a 0xbcc19883e885e7 0x1ed44c88a0b135e) (w 0x15448283f50b32 0x254c34888650a7a 0x21144f68d730ce6 0x2c6c47740558cea))))) (q (q (q (q (w 0x276c32882ef110a 0x83c119862915f2 0x16945a78d0507ce 0x1e4426686791042) (w 0xa942cb8f0f0a6a 0x258c63880351396 0x1e843e2843f1246 0x29c43ff89910f6a)) (q (w 0x254c2e488c885e7 0x25bc1f08673069a 0x8cc18584330736 0x17945d785c511de) (w 0xbcc4828573117a 0x1e843e2843f128e 0xcee1c8852885e7 0x1dc44c887110a3d))) (q (q (w 0x1b9c4ec43e18eda 0x1e4455583e10812 0xf8629d85350aca 0x398c54486b3134d) (w 0x10741e489d90e8e 0x6e420486e71e22 0x81e2b283e1040e 0x21121f0c0e7134d)) (q (w 0x159c4de43e78d06 0x178433e43e98262 0x2a246b88aaa8867 0x5044a4445d81de) (w 0x1b2c28588ae8283 0x54c338842c89cf 0x24bc47d887b11ca 0x7a273c14109ce)))) (q (q (q (w 0x19c406f401f8ce2 0x241c00f84f506b2 0xf6c273804711e2 0x7e1e183d307be) (w 0x35ca1acc00b0b8d 0x5746b943db8cda 0x139e3648d5e87bf 0xf6a28fc3df11f2)) (q (w 0x146449c43db82ba 0x17166ba89388a53 0x102478886e7121d 0x19b435a893a8be7) (w 0x10d42c446518a52 0x1a9609a879c8cf3 0x1ace29486251abd 0x11ec47183c30669))) (q (q (w 0xcd62f6852905a2 0x17b417280731735 0x8a43ea80db102a 0x42c19686ad0412) (w 0x162a37dc5290a3e 0xb640f086510c7e 0x8cc1e182950156 0x10241be818b05b6)) (q (w 0x137c27d827104da 0x204c0bc87d500be 0x1d043d8881503da 0x17b474b87eb0eee) (w 0xa9c114813b0a2e 0x14a428f810b0412 0x62e43c86fb0716 0xb94153ca090a51)))))) (q (q (q (q (q (w 0x21e43ea80db102a 0x357a16cc5290bda 0x10d40f885890d3a 0x1b6c15c813505b2) (w 0x1bec1c5818b076a 0x21e428f810b0a52 0xb6621a85fa8317 0x24ec16d8e070749)) (q (w 0x24cc2f0866d054e 0x354416c87d51c1a 0x87c255808d0716 0x42c294818b1162) (w 0x178423d418b8a3e 0xf343ea8e0d1266 0x238c1c582d91aa2 0x13f410f84ab011a))) (q (q (w 0x62c294851f0216 0x14a419a851e854f 0xb6615388b10316 0x2d419ac6b51279) (w 0x24ec28b8e97125e 0x22c416c86b30746 0x147c202818b054e 0x62e294890b126a)) (q (w 0x7fa153cbb91271 0x186436f41ff8bda 0x15542a285591b3e 0x137c26e82a085b3) (w 0xdf62588d6c8543 0x16da255c059147d 0x387a258c61d044a 0x192c358425984b2)))) (q (q (q (w 0x13f650a870c89f7 0x35f41d68d831bb1 0xb044a243ad96a6 0x1566112832a8a3f) (w 0x310a2c4ccad12a1 0x4422c5c55d0122 0x154c64841118afe 0x19f45f58c348bf7)) (q (w 0xd041d688b08c97 0x43c05e8efa875b 0x22c433688bf0aaa 0xc042c646518682) (w 0x131c0638c950c3e 0x156c0888597012e 0xeb4053801b06be 0x1e6c52a81e70f4e))) (q (q (w 0x1fa405a87bb10da 0x155426d88ad1172 0x20b432880f31182 0x22c433688bf0a1e) (w 0x19461cf88b30682 0x19f445b800b1af9 0x194434ec4330ce2 0x143c33d83ae8ca3)) (q (w 0xd04458866d117e 0x156c1d689b4875f 0x1eec4368cbf14aa 0x22b445c87e9016a) (w 0x2b2407988c109b6 0x19b445f850f105a 0x202426683411162 0x22cc20283af0ca2))))) (q (q (q (q (w 0x10141d7869d073e 0xebc33683fc875f 0xa36336828c875f 0xd7c251855b1809) (w 0x1c5c3dd886d02ce 0x1fac3f480b51152 0x22e433e81710036 0x6c463d43fd915a)) (q (w 0x35f45a983ad0c32 0xeb6338866d117e 0x57c5c7804516d9 0x39407580e707fa) (w 0x63c74187e90f16 0xebc42781711152 0x21b41a088b109b6 0x22ac1d6867d016a))) (q (q (w 0x22e407988c1051a 0x22fc456839f1166 0xa5c14a43fd8cda 0x56434f89d90d0e) (w 0x96c12a88b7074a 0x24c3c887a71252 0x187c06684c908b6 0x4445c7859709ae)) (q (w 0x1ac56480630ab6 0xd7c0a98bc700be 0x3a0c1fe81691e1e 0x1eec436818f0e0e) (w 0x22a43bb87171416 0x1fac3f087e9016a 0xeb433e81710036 0x22ac33880f31182)))) (q (q (q (w 0x136c45688b9051a 0x19b445f83411162 0xebc427839f1166 0x6c287882c8037) (w 0x3a1400dc3411162 0x3cc01c8e8081e7 0x11ea00dc01b117a 0x17b45614039833e)) (q (w 0x446673893881e7 0x11bc01280af0529 0x566041820e804b 0x17642f58d910035) (w 0x4841ee899a831f 0x25ec372820a833f 0x7ce08781f28417 0x1202107c27b068d))) (q (q (w 0x39fa13dcaab099e 0x19b4422428d9d5e 0xe7e303801a8683 0xeb642181650ac1) (w 0xebe08d81250dad 0x82a022c045171d 0x1ddc38b874116ee 0x1d457d87a887bb)) (q (w 0x1ac5bd82f887fb 0x1eec0b481631e1e 0x7b474f44818e2a 0x143c27385288ac3) (w 0x1946142801a89cf 0xb1234ec3210659 0x82410b46b18cce 0x1ace10f801a842f))))))) (q (q (q (q (q (q (w 0x3dc36dc1350571 0x10b62e9842c81ef 0x87c2ff8e230509 0x333c302408d811a) (w 0x78210fcaff0aba 0x195413987e31c3a 0xc3c19084e709ea 0xa160f7836b0156)) (q (w 0x19641508663010d 0x204c14284d109ae 0x20845bc808d13da 0xf8c0cb81ef0b1e) (w 0x152043c389061e 0x25bc190815d099a 0x21c5e840558712 0xe24194896f00aa))) (q (q (w 0x99c1128bd080ab 0x1a54327830d05fe 0x21e364896f032e 0x139c02380350cda) (w 0x19b401a4087810e 0x21e3678086811b 0x13fc21f890d11d1 0x99c4bb8b5a84cf)) (q (w 0x359435487fd145e 0x2444472426789ea 0x17c470f428590f6 0x8b450f828504ce) (w 0x105c1e18eef0806 0x17d4032830d05fe 0x1ac40b785730c9e 0xa404381970d82)))) (q (q (q (w 0x12d20b7c4e70d2a 0x3bbc133822d0be2 0xbfc02c84170786 0xc340ad8b47050a) (w 0x15cc327806508ea 0x13d4043816f02f2 0x1a540cb86b109ce 0x14f40ed40598d82)) (q (w 0x21e477888510ca 0x7e403282850cda 0x139c360805903de 0xd202cc6950616) (w 0x65c35180590d92 0x23202cc6d30a32 0x345a046c0590712 0x23bc43288850a7a))) (q (q (w 0xe2401a8321128e 0xd428c866d09ce 0x56e02c85170712 0x1b0402ac055128d) (w 0x23402c851702b6 0xbcc528415b8a32 0x190403280551aca 0xd427a867312a6)) (q (w 0xc8443286e30712 0xf9428c895d087e 0xc2c0cb805906d6 0x251c273808d02b6) (w 0x15628b808d0a32 0x15202cc07b0035 0x8ec54240558216 0x236140801a80f7))))) (q (q (q (q (w 0x1d320adc5810655 0x102420783c905c2 0x83a0b7cf111bc6 0xe1c01383a50492) (w 0x8741a9830b077a 0x65e3368106804f 0xe6c10483ed19d1 0x17d20edc30b0a0e)) (q (w 0xc0415941ef86aa 0x60407d81ba83f3 0x17a4005887e81f7 0x1632107c01b0bc6) (w 0x131c16d865d0c7e 0x3af4663860d104a 0x8242aa8173084e 0x6c1b385490882))) (q (q (w 0x1fac3a0861901ca 0x21e433e87e90f16 0x99e442815d008e 0x39c50b8bf5171d) (w 0x282c133884b083a 0x21fc3f587e10e2e 0x171c1ac83b70cfa 0xccc072850b10f6)) (q (w 0x21e443a84050616 0x2214107801b008e 0x221400d8e8f0d86 0xa52107c8870d86) (w 0x181c0ef85a314b6 0xeac2fb83a506da 0x9c43b814d09c6 0x21e41078353135a)))) (q (q (q (w 0x221c3618885008e 0x191c5d440278616 0x3a3c075859c841f 0xa0602388e284cf) (w 0x1fb2142c5ff1391 0x1b243de42b38a2a 0x146468687d485c3 0x2252179c7bd0a1e)) (q (w 0x11dc23e80470d86 0x142217fc7bd08e2 0x6a194c4230842 0x24942128e8f041e) (w 0x1ef417987df0a1a 0x1f3a107c2ff0faa 0x59c2518c610d6a 0x16542ad8329022e))) (q (q (w 0x1fa426587170f76 0x1e6433e86430fd6 0x1fb428689250832 0xbcc3ef80e70a16) (w 0xbfc3ea81730022 0x83c07284f30a62 0x4620f84230f7a 0x17642f382d90f59)) (q (w 0x83c07284f30022 0x1434492847108ee 0x108c17f87d50a16 0x1f3a008c41f0f7a) (w 0x1ad407487eb07ba 0x17647478e970fba 0x18cc00d8c650412 0x1e6414286190b6a)))))) (q (q (q (q (q (w 0x3a4c20f8419084a 0xbfc3ea850d124a 0x1f7c00882e10f66 0xa7a008c7bd05e6) (w 0x54c0a4420f8d1a 0xa160fb8cdc8293 0x1f2a14fc46f1b05 0x182462342d98c12)) (q (w 0x9a62b1826885c3 0x6a179c2e50631 0xbec00d42ff8c06 0x86610c801a85f7) (w 0x6a0efc1df0035 0xc1400d42eb85d6 0xc66300801a860b 0x6a194c5ff0035))) (q (q (w 0xd7400d436d8bf2 0xcbe197801a86bb 0x6a183c3070035 0xbb400d42ef85de) (w 0x20e041801a85db 0x6a040c0810035 0x1e400d407f80fe 0x87610e801a80f3)) (q (w 0x6a1adc35b0035 0x92400d435386a6 0x92e125801a8493 0x6a126c24d0035) (w 0x86c00d425184a2 0x886110801a8437 0x6a13ac2750035 0xcc400d424f849e)))) (q (q (q (w 0x1e003801a8663 0x6a13ec27d0035 0x9fc00d42838506 0x976131825c8037) (w 0x8b212fc26304bd 0x98c115422d84c6 0x8be131822e8457 0xdba045c2630115)) (q (w 0x98c044427f84c6 0x98e13183628113 0x2fca1b1c5331705 0x19b4008436f8b0e) (w 0xf7635985b2877b 0x24921f2c6750021 0x31fa201c3bd0a32 0x4433a80110d66))) (q (q (w 0x1066166825c882f 0x107e18583550d45 0x1eca210c32907b9 0x1aec3e785270d9e) (w 0x100c3ef80050fba 0x97c20b42b38566 0xcf41a3828f06e2 0x11f433581910d1e)) (q (w 0xc2c17e86bb0846 0x1a4421282b30fb6 0xf9449280050022 0xef4008c92519a6) (w 0xace5eb86988323 0x37a19ec4df1a39 0x86c00d43bd865e 0x187466d441785f6))))) (q (q (q (q (w 0x11061278190884b 0x19721b4c30706d1 0x144ac44718652 0x15b4362447592c6) (w 0x11f631585c088ef 0x12d60028519107d 0x138e17d82ef0529 0xdfe237855706fd)) (q (w 0x139e30d84310b6d 0x176427386710d65 0x11cc14f45578bda 0xb5c16a81e28ae7) (w 0x197432480d70b36 0xc1c35f81150d02 0x37f44428821012e 0xc6c3af87151c96))) (q (q (w 0x21142378905072e 0x1b4c06bc0e509a6 0x1b7c33286c712de 0x127c10482210d66) (w 0x179426984e70c36 0x155c49c857312ba 0x142c239846f0bb2 0x145428b854b0862)) (q (w 0x14dc657827a822b 0x1e241ce81a508ca 0x1c4c4b7871d1416 0x5a4363870f0e1a) (w 0x258c2c7848301ca 0xb5603a843f1246 0x119429b84a504f5 0x26443c481a512ee)))) (q (q (q (w 0x1c3c38687130e3a 0x39c20d2c43f02d2 0x9b444281170466 0x1c5c3a08ebf02ce) (w 0x1ba43c084850f1a 0xe740d280eb01ce 0x137c211896f006e 0xc2c16a84f30d8e)) (q (w 0x163c24182090456 0x248c4b181150b4a 0x1d43698905087e 0x145c4228eff11de) (w 0x10c4285893912ba 0x69216ac5150a96 0x1b1c072896f073a 0x219416a85b50cca))) (q (q (w 0x127c04780970132 0x16942c784830126 0x25744918963022a 0x152c218850b1272) (w 0x211403a86d3120a 0x135405b85150a2e 0x8f401188368127 0x291c5d58afd04e2)) (q (w 0x23dc03a843f145e 0x186c04940998f0e 0x1ae409180a48127 0xcac0088209006e) (w 0xc7c04d86f9067a 0xe5c432874b0616 0x1b1c4b7877d13be 0x10341c583750586)))))))) (q (q (q (q (q (q (w 0x12a417289630f62 0x127c04780bb017e 0x1dc437e84d30c36 0x24c41082e50132) (w 0x169403a8eff11de 0x145c4228923022a 0x10c4285893912ba 0x145436989050a96)) (q (w 0x1b1c06b896e8127 0x199410482210d66 0xca424f86df0b6e 0x11cc23784d30c36) (w 0x10c428589390a2e 0x24c36985150a96 0x31a049c473053e 0x1a72024c0cb0092))) (q (q (w 0x61c0c8409b863e 0x29612b825b052a 0x2ee09e81370321 0xa0a05fc21d0dc5) (w 0x31e1a6834b0e16 0x194206bc2490529 0x3944008411585f6 0x7740f081810306)) (q (w 0x50c09c8010826f 0x4f635985068273 0x14644a384f506f9 0x60607f81908287) (w 0x2320c3c0791935 0x90c13e41a5818e 0x18b43534257868e 0x17844a0425b87a6)))) (q (q (q (w 0x5840d886de84e3 0x186463d85a10be2 0xb0e22a8bf28363 0x13414a81df0ca1) (w 0x154c61142d58496 0x93470f42d79d7a 0x3c0c8433d86da 0x16da004c009001a)) (q (w 0x186c006c3290d66 0x3bfc478400f9d7a 0xb5413e437592be 0xf4e10d842486fb) (w 0x1096311821b0b61 0xf9602c808107c9 0x31e06382190881 0xae210cc31307c9))) (q (q (w 0x5540814313843a 0x24ba081c353049e 0x378c23644418286 0x11ce06083f088cb) (w 0x13ea24fcd5d0011 0x34258865f07e2 0xf76194858707ba 0xdf432880810321)) (q (w 0x279c30886eb05de 0x1acc19880f70652 0x3de198818a8103 0x452252c0ad0011) (w 0x110441d411583be 0xbbc126828283bf 0x15546fa44a986da 0x3ce11e80f289a7))))) (q (q (q (q (w 0xa5211ec2cf04bd 0x2d3419544d58d16 0x7442ac410d821a 0x13ee1868a9083a3) (w 0x183a1d6cadb0759 0x23b41d7815f0e52 0x14e029823c875f 0x8f65928b550831)) (q (w 0x10662c5807d093d 0x2aaa24fc1511a4d 0x2a1c5f94507941a 0x184a22dc43908b6) (w 0x2ef4757453780e2 0x69e0d383168a97 0x65a2a2c5450011 0x25c0c345578d6a))) (q (q (w 0x61e0f980090322 0xf722abc6710aad 0x542834559886a 0x1e440bd85951d5e) (w 0x13ac787852f0aea 0x14743448ab910ce 0x259c26d84f50d42 0xf020bdc8870e2e)) (q (w 0x64430e81950772 0x127c26886dd08e2 0xc1c0bd80090c76 0x139c2138c351046) (w 0x1acc19483dd086a 0x2d8c655896917f2 0x1e2c3dd8ca5110e 0x1f843f486f31416)))) (q (q (q (w 0x257c478867d0fd6 0x19c407084db0bb6 0x14220bdc5570d6a 0x6a283cda700ae) (w 0x12c297c6b30652 0x12e225850900ae 0x26d4617845b16e9 0x1c5c26d81671d1a)) (q (w 0x15e3f4878b0fd6 0x5ea0c3c1e7030d 0x1ad46b6417b8cda 0x65a0bdc17b0897) (w 0x88447041978ce2 0xda604b83688443 0x19b435a817b120d 0x93426a417b8d82))) (q (q (w 0x2d8c59285a100d2 0x1ad426d817b0ce2 0xae410e8bec82f7 0xd4c18584070c4e) (w 0x160428445738206 0xc4a2bac4db0c4e 0x15d40a681910226 0x1b0418583530206)) (q (w 0x5ee285817b0ce2 0x15a060c0c106bd 0x17b47478add0fce 0x3a5c3f587170eee) (w 0x241c478817b00ea 0x19c435a810712ce 0x35045bb405781c2 0x1e0436b872d01e6)))))) (q (q (q (q (q (w 0xc94010842f0ef6 0x1d040b3845b019e 0x16b43f584cb0e2e 0x3a5c2d2895f1d1e) (w 0x249c2e3807506b2 0x13d42f686b5020e 0x19c402b817b09b6 0x173426a40578d82)) (q (w 0x2ac75e80090b42 0x14240f084c3038e 0x162c0f940ab89b6 0x11cc05540f383ce) (w 0x64468181510a12 0x136c2ae81e701e6 0x15a055cab90772 0x15e285844b0cda))) (q (q (w 0x308a079c1090805 0x3c5b141099d7a 0x160c2be80090d6a 0x3572007c67100ae) (w 0x4242e3415183ee 0x165433880e50a62 0x19f43f487bb1d1e 0x160c2ad84f50aae)) (q (w 0x3c2f680570afa 0x3e02b85790896 0x7340e580d302f9 0x357425280c880af) (w 0x1344004417b83ce 0xc1c6ae817b02fb 0x182c6ab83a68397 0x91c2c28e5c839b)))) (q (q (q (w 0x79c0a984d1015a 0x132c0b7846c8627 0x13e44f743598abe 0xc4406b44039622) (w 0x35e1a4834d052e 0x17c0e5c1e70395 0x200415b8c62885f 0x15a431786ab0a46)) (q (w 0x10bc410444b879e 0x15a217cdfd02d2 0x148c40082bb0e4e 0x15e143862d0806) (w 0x15a4264862b1389 0x1efc3e38bf8850f 0x163432f84248577 0xea44a986190d3e))) (q (q (w 0x109607787528807 0x32fc2178393071a 0x1eec4428409081a 0x340408d87770e2e) (w 0x2d2c48688010ffe 0x14742af8b7d0a42 0x14da22dc969079e 0x16ec51c83931de2)) (q (w 0x67e2b68343033e 0x11ce776888f0ded 0x18fc23884d11526 0x221452a8bbb112a) (w 0x100c15a82ef033e 0x19dc4a983290c32 0xaa42438483091a 0x1a444ae828708b6))))) (w 0x136c49189630326 0x25c41e7850f108a 0x22dc5310d6a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,19949194611137382822494212),(2,2040039),(3,136901613223976),(4,14631420108),(5,127008962437172),(6,1062975419294580776),(7,17114521721),(8,80273342496888),(10,15975150599754777567237),(11,153933305790469),(12,7932964730244871258176),(13,8560081975006121230376),(14,84634842762101855451463685),(15,4686031507602916499503),(18,515045625116864774940935815313),(19,55314185976978668372869145),(21,4685968444013859799102),(23,108313439338637),(24,8449478081654073696308),(26,138548733771828),(28,11806461199907992092717),(30,108209191577182775023968263),(31,968374535534575763),(32,10551960982613777399815),(34,212947147625596995554257289220),(35,16979533911),(36,7674638256168252833927),(37,4645221509601186605065140856848424),(40,38386973864497126689980463),(41,126455045546025),(42,12953264180),(43,1728750012462785400515650242660890895220494952491670298652),(44,84121834545192),(48,3800452665380647936007),(50,17047003262),(51,2576165633193640645696144443416601),(52,127008962355252),(55,2398355975300804952081),(60,79723788034088),(61,257522660963008507887502041096),(63,79723788017704),(64,1031410636598706216),(65,84122371432488),(67,614073271440214840638880809057),(68,684622468900487209),(69,83572548509737),(70,8560118003803140194344),(73,125909182554232),(76,8539151965799054203319869654769689),(77,869295894159401012),(78,1589806406750773265),(81,3800452665382258851900),(82,69822218365786768201179268),(84,71938096854073946101915783),(85,631418639230039607787442544692),(90,113945944449108413187104799),(93,87421443301508),(94,1031445275376517253),(95,824242853374230568),(96,313096668005384472718237000841203834658961),(97,68177841971287),(99,4705974645296384122292125110960168),(104,14352044306644888641580),(106,1540284404982276118),(107,7010591510956446425128),(108,2576128490155799620174094440783916),(109,6789117975588439728263),(110,1265580220942393389),(111,76170222711481077169332276),(112,1491011),(113,53171655395067583412431608611286155295),(120,1033125766064871907334),(121,84122639941766),(122,8560320677882342178868),(123,8449572640197643239464),(125,66497856775239681491230772),(127,10000425012),(128,8117414155484079988869),(129,968374534258720808),(131,138546787024920),(132,8449599697538193670292),(133,10268876852),(134,66497856856305024539598900),(136,103372308125947652242915350),(137,10000310324),(138,8560118007649551155240),(149,5030510527697029477226265910714449),(151,4685909891717588525078),(154,12013690932),(155,4503165401215313196312055503683704),(156,824242854582845560),(157,689133764974657566),(158,8449437548705657290792),(160,138546787385430),(161,123155570753623),(162,562985691509088278),(164,824246153117728854),(165,544992185599582233),(168,7563957790077264994440),(171,3579091732646768836625),(172,9335079406134445023319),(173,7342650915933889019956),(176,127008962699471),(178,193520556695583),(181,1044962121573064870),(183,123624471543818438381576233),(184,314473343895708086082403016729),(185,1139528916379344948),(187,12987651859855224610908),(189,65894131807252909323853960),(190,119860794851473),(192,81922609938484),(194,3579091739244912386068),(195,4422097670079130546164717877076008),(197,8449572657244570042420),(199,8523413693776159121509),(200,9798992004),(202,103365100068916),(203,16912424984),(205,8080520668986331078804),(206,11806488200064608313361),(207,11601829017107217530294361980127268264049759215641),(209,10478448742390829391884),(210,70124486763717618589302824),(211,4503165397286009094122536103370805),(213,1035927981531652233),(214,96725429056282854917644313),(215,520009945263137002253722304037166133116994),(216,1139537714687434804),(218,38387453524891682856165417),(219,1860056472474886199),(220,154489907322959),(222,544756488549490769625015885969),(223,67102504287595721525436558),(227,15436669071),(228,9408965508355027689662),(229,8043496574799511093288),(230,1720444883825246273),(231,4685968444011242053657),(232,8449410521610939695156),(233,138555175993397),(234,12483698833),(235,572010485164548127),(236,51510160965147787008143367013698682896),(237,49185168260543073919267541683194372104),(239,123159664394264),(247,9371770232298968088628),(248,1062975421308510260),(249,7933027780640057204869),(252,8707709974639616860300),(253,725163654659670032),(255,2576165633193382391273614012031001),(258,1261030437329993745),(259,172881056634404904272801227475779668123673),(261,435607955214782188190436114303638191620102),(262,9335043405928150999180),(263,990912328974688415),(265,1720444882952609847),(266,402942841365862934822927186514377579749380),(267,846777896961212453),(268,6752314559432829083688),(269,125905692565544),(270,90718635196456),(271,631412290081838163164841181236),(272,8449315930624192716840),(273,37782769078483210838540293),(274,125905692565556),(275,8707908163811694452869),(276,125905155432500),(277,774709854475821097),(278,1026915284114505769),(279,1026911433608568873),(280,4612122911576070422557),(282,1441221704109490231),(284,2398355985746165399560),(286,9408879935012694573097),(289,12819341489),(290,10847144907794660253702),(291,7674624745370176069774),(292,100617059360808),(293,96218475716648),(294,127005338427432),(295,100616522227752),(296,127005875298344),(297,136899398729752),(299,574461306762619314506298589224),(300,1044962122311000199),(301,1720444883556638767),(302,819750800901324841),(303,1035923583015108649),(305,9150449853405432553513),(306,2287643984011888607240),(307,2454434025279854992525379355516953),(308,468427693399597064),(309,4685864843627962228761),(312,1035951067718557792),(313,7674683292164526555269),(314,101716034101288),(315,38387453493357689371549721),(316,1337638912679927846),(317,446468079780833630004434696546447553740816),(318,8560118009300832780328),(319,9150449853405433364521),(320,1139528365683712054),(321,8560118009300832550952),(322,6789108968389319204997),(323,572013784035090494),(324,307041168527758110209454997532),(326,1000352270494106844472411521053),(328,563003285842878534),(329,1139514613868953628),(330,12483674284),(335,127008962724045),(336,14161658060),(337,168797668231353639991157475904853425307652),(338,193520556761167),(339,136354744418390),(340,307041169708493860410606764060),(341,5111711971772292256281481385705525),(343,1121500773102043188),(344,1400655222267109407),(345,945824577319774273845028257808),(348,828760198978109492),(349,1945612220541706319),(351,13209309965838314905647),(353,8486502191234995634310),(354,846777896961998900),(356,4685909894469454848025),(357,16979525696),(360,4464580475937112907807),(362,574460400068223072287630721064),(363,69219046921740840957354132),(364,4021840609816753848364),(368,32946918338680239438708780),(373,106114751782952),(374,97318524297256),(375,11879702568),(376,193520556818511),(377,257520847131534709076592336913),(379,9408956492909435781240),(380,980554901272097694701622673437),(381,11879686184),(382,136901614297140),(383,16712015912),(385,136349643104280),(386,12953460776),(387,11879456808),(389,12282388532),(390,12550823988),(391,106115557187636),(393,7933032297433958424721),(394,63476640706440619675851502282241908741),(395,702645114753835061),(396,136904835899432),(398,548888),(399,10537312308),(400,106115556941876),(401,103916265316404),(402,544974042382540825),(403,8080642276071874658451),(404,15638241320),(405,846774597487591476),(406,846777896022474804),(407,106115287646248),(408,101715093651496),(410,139102583242838),(413,15089999660526313381934),(414,127008761045032),(416,136349643415576),(417,572010483352567839),(418,1400689310483095607),(424,106115288719412),(425,101717106917416),(426,101717107744820),(427,7084401006900166230069),(428,435582533303409925842277213865927355310121),(429,101717107744808),(430,136901614297128),(431,8191322758108935544991),(432,103916399468596),(433,1585335794821455903),(434,138555176222744),(435,139100905775156),(436,7563885732482690121768),(437,106115557081140),(438,15638257704),(439,1148536115768320150),(440,1121499673590530100),(442,76170812957718852141391897),(443,544758600885731275451612209160),(444,103915527053364),(445,1121496923536261172),(446,574460400068223070638363279400),(447,76473708644072485601452152),(448,63475837256996001871011892),(449,1148524020133707828),(450,77078282130749906077515828),(451,846777896961876020),(452,139101174472756),(461,828760199582089268),(463,1031427681042202664),(464,623979815286658157105034461236),(465,7896071240446439505981),(466,139100905914420),(467,7181353014),(468,139100905914525),(469,828762948495392820),(470,7139717697535322519705594347487263),(471,402911604426740729721984663035303086448661),(472,1261038134314082312),(473,42207532655818064186526380050776989832),(474,1022418281489924148),(475,9335083923479846879284),(476,968361341596360756),(477,194072325898302),(478,76170222711448091618607144),(479,125357211492416),(489,127008962355240),(492,138552894521440),(493,10268680278),(494,77077470577600051557072936),(495,10268639318),(496,423386195674996755),(497,106115691282591),(498,689131016530862120),(499,136354743910424),(500,31133566534276586880155679),(502,105015642783903),(503,140200551833772),(504,140200551743647),(506,1135012671898640540),(508,15301812311),(509,9372022455321329352886),(510,3800276999706077503508),(512,1044962122310688903),(513,5132063718109173054628583755776040),(515,1134989028707237940),(520,3579091739247999762454),(521,21103644608692608973194863281422131204),(522,572010482681241625),(523,8560320669634796781608),(524,42373564366741046240971477182202290228),(526,1261030437598470149),(527,103366375186484),(528,1031448572635545640),(529,116008275722372),(530,78954316255081772953366870293005065125894),(532,1445725305683058743),(534,1031430429822074932),(535,5679688773174277208065424863993876),(537,25233924199),(539,125358017388676),(544,123159664861280),(547,4503227309703474267309133080502280),(549,4685909887321152872495),(552,126458200178887),(553,10920927384338228887577),(554,126457663250566),(555,8080394567646874599564),(556,68916889231285581740482612),(557,23112760245795023945650867665172107323963565580328),(558,3925075450783760369066426662858031348259635206),(562,2150158270771006118245676865724462),(566,15053020595190753755202),(568,8781713154505847472168),(569,337596998423692046619890965788861261185049),(570,8053940326),(571,4685909894467978453023),(572,869298640253255708),(573,544992733879058492),(574,13208440771110232514630),(575,6004321182859828938078344638955526),(576,8701468188776658283868981884559380),(578,99143871166988697640960004),(579,307041169708493862060008423452),(581,828760199649271860),(584,1121500773101920308),(585,7933045821429597528223),(586,1139535514053419196),(587,855785096552194183),(588,8449437548707335872564),(589,106115154288692),(590,1148538315932352583),(591,8191322758109539328135),(593,1787965337627672585),(596,1040432680737505320),(597,896320791733747847),(598,828760198978150452),(599,1139537163924217958),(600,1044961020786090036),(602,16710942744),(603,1139548160719028412),(604,16711139381),(608,153934245339143),(615,262472305868950137102397882384),(617,9334836215053907296401),(625,12483698728),(626,1139536064412590180),(627,127558718431396),(628,3579091739246523285552),(635,15089733919008555704326),(637,1017933926738911284),(638,1265568123831263254),(640,3468379737509561810964),(641,9408965495159814340742),(643,69521425950599287017889927),(648,14093884489946423107615),(649,1121496923536334900),(655,4095636594410358407207),(658,136901412257846),(659,38387195238940657437827097),(660,117658012811350),(661,292768064666525718),(662,3579082717203525869585),(663,8449401510561984184360),(667,163422896224259110650868023305),(673,1117016417478754424),(674,139103053660364),(676,1139540462795194525),(677,67133275152251083079786674996017242141),(678,1148544913942167758),(684,77077470577579708847128616),(686,9408636702147627589684),(688,67103020796429785594249361),(697,76170259600465075204685864),(699,9150598493085333971064),(701,8301967182756440096913),(704,109411407282228),(708,28317776252625949048966522005471942075505147166724),(710,9335115471767049961629),(719,1585336894333091871),(723,14647012049144898576388),(724,8523364151436311257238),(733,4685909887870908629023),(737,824254949345116212),(738,117655797940248),(739,8412152194057900466201),(740,1031424930250530868),(741,138552827101237),(747,864795044049289269),(749,1135033558257049705),(751,1031425481684066356),(761,435582533303392589543607963695422059651101),(762,9371774752391269875764),(765,7564011834922329342097),(774,12101532530699741241369),(779,1639370194458083372),(786,139100570230836),(787,7084378487251285475380),(792,138555109081141),(800,631424381885793075820741197876),(802,1040455772629491847),(804,1144045712428351662),(805,4464580493529835577361),(808,8560118009300698333224),(809,84631596599089313817501704),(813,572017632728588375),(817,1044961019980455988),(818,124809335308436),(828,1031445275040849972),(831,9335083892139335950388),(833,125354527105048),(843,17282053273581863058021668549722177561),(844,32038674262801896899411984),(849,846777896962039860),(850,5866771763054439981108),(854,103366442246196),(855,120960708673605),(856,1022420481855356980),(857,125905154768936),(859,1044961022799355956),(872,81922609283096),(876,4685909874125201203225),(877,828752501322965044),(879,8707908163813708087502),(880,227053312335894),(881,100616321048628),(882,1823994134176776196),(883,1441187617906696221),(884,1842008532686258180),(885,842263300809064500),(886,15237479035874883067945),(887,14094960859603549274190),(888,1044961022799282309),(889,3547447),(890,53332153065494),(891,3837283092686849622024),(895,3481873),(896,3547409),(899,1585336894333083677),(900,136352394887288),(904,3449113),(906,3514649),(907,3547417),(908,3350811),(910,3416349),(912,3547421),(914,4685896367174139985942),(915,3547423),(922,3350823),(926,3481897),(928,3547433),(929,1769972931565568044),(930,14352044320389790793794),(931,1783483730447679532),(933,1819512527466643500),(936,15089828501747556081668),(939,11252991316006586122306),(941,2213847999418284015624),(942,3449141),(945,126457864577158),(947,9408807852129016660127),(949,8781695141208057888974),(955,3547457),(958,11806479192864413949969),(959,3318085),(961,67103315912816914783772817),(963,3449161),(964,3481929),(965,3514697),(967,83571004678231),(968,14942340130748496445506),(969,1585336894333091919),(970,3318109),(971,572004985794191385),(973,100615985537171),(975,1855551772463710237),(980,10920936392636995239961),(981,1396185707164606511),(984,1441187618913329169),(989,3514721),(993,3449191),(994,3481959),(1017,3416445),(1021,1026906485068472348),(1031,58488607943028570417822764366278213636),(1042,10921017453581997211673),(1045,193520556802065),(1057,7139717697535322645810782765695020),(1067,8120721449),(1080,9371770235597569949822),(1096,968389378672681031),(1097,1396149423549374502),(1098,1117012568181407864),(1105,4685909891719199383574),(1111,1139528366354800704),(1117,7121271975400583823510),(1124,9150409303414520447096),(1147,12101528030948404568089),(1158,572008833883758614),(1160,69824827285535),(1161,1035933475532513344),(1170,1116972980930379896),(1173,17613609744133712665672854680073576454),(1179,140203236565190),(1186,4095636594410358423596),(1192,262474118076930293647676858374),(1197,67102135271649454511538321),(1202,1441221704109482013),(1210,1441187618913443871),(1212,626473226892776309469433274421),(1213,1261037035473543173),(1214,2892057),(1219,3468379737509561810952),(1221,1035927977974374454),(1224,3383639),(1225,2810185),(1226,3383607),(1232,2629913),(1233,1071984270166614182),(1234,4685909891719199383577),(1237,188574767759422),(1239,3383679),(1241,292768064666525734),(1242,933473892937211103989964414984),(1243,12987985065750416695304),(1244,1022615248536987143355796742169),(1245,1144040757646008425),(1248,3579091736498750930966),(1249,3137889),(1250,4685968444013859700798),(1251,9408668240540568117398),(1253,436900847076171846),(1255,2892097),(1257,29319919473864323361112112),(1258,67962582286406772106685809587392741382),(1260,14905541226988472623148),(1261,1720444882952658999),(1262,4685864846374794895368),(1265,57429843203460139597349006),(1266,1035911485299957784),(1270,1116976830227611700),(1271,262470492037476332793191841836),(1272,126459139006569),(1276,1035913684323213340),(1278,3416373),(1283,626467483461876802519519363217),(1285,3383655),(1291,153934379556886),(1292,125354527137816),(1293,1396185707835744294),(1296,571992890830938150),(1297,2629929),(1298,345764107516461582118808967110381446242440),(1300,138553900974133),(1304,3137879),(1305,1441221704109391903),(1308,3837359668177857445896),(1309,3837359667078345834504),(1310,3837359668177857462280),(1312,572008833883758630),(1314,1139526167600537748),(1315,3449129),(1316,3837346153530684653636),(1318,136899399237656),(1320,1540300898059345990),(1322,1139531116677685405),(1323,4685864843627626569753),(1324,1441221704109449264),(1327,572010484359217183),(1328,572010484359241759),(1329,16979329088),(1332,3800466176179530096665),(1336,3514711),(1337,463918594066292758),(1339,572008834085085222),(1340,194068164886588),(1341,3579091739246523301948),(1343,2398346971950914674710),(1350,1139548160517324957),(1351,1261030437330010129),(1353,1035947775090065607),(1355,1071986469256175665),(1356,11990775497364351410180),(1358,8117414157133750182035),(1362,3837359667078345818120),(1364,2150098845719558013830939430526982),(1365,14610298737421724516418),(1366,138555176222816),(1368,1143993478645817425),(1369,139654687867004),(1372,140202430685341),(1375,3837283093786361249800),(1381,436899743067701265),(1382,3579082725447514095624),(1385,2398324448454548594696),(1387,968382234062151812),(1389,193522435891277),(1390,1261038134985170951),(1392,11437274089914821238809),(1393,572010485164728390),(1394,117661570228358),(1395,139654889193525),(1396,122414069709916001290829830),(1401,138555176222784),(1403,1441220604597764125),(1407,7674633752569565028488),(1408,1724939137402593367),(1409,1144019871287582878),(1411,963857191877664901),(1414,9150553435095270719608),(1419,37782769078483210838769672),(1423,8523251547150365376687),(1425,1612398074985766950),(1430,571992890830938134),(1434,127008962560166),(1435,12101532540045590077457),(1439,1135030266232430748),(1440,9371914350785645805694),(1442,623989487800123290906336002184),(1448,4482952329251437458081546318782599),(1450,140203236565127),(1455,125354795540508),(1457,16913301625),(1458,1860056472005386327),(1461,572010485298987070),(1469,14647012062339038109700),(1470,1720444883154198590),(1471,1139540462862303411),(1474,1072087508416986776079123554312),(1475,140204376555640),(1479,212945636025492529259076435972),(1484,1396149973036507155),(1490,8449613206687204286623),(1491,125356540370998),(1495,13208337187766832390185),(1500,125358687854678),(1501,9150589481488032718968),(1504,9298023808193461977243),(1507,544992731194376212),(1508,869283249304879120),(1510,1010196854899879905402200621122),(1512,136354743689336),(1513,138555109965944),(1514,9150553421901131186296),(1515,210015244132399),(1516,1720444882952527919),(1517,1477288986652753928),(1520,4685909879623765975069),(1526,9298127387684947132540),(1527,1396146124343336982),(1529,122060220711062),(1537,4686035998006323879967),(1538,980554901272097694702830632989),(1541,463918592052871176),(1543,680100174420451336),(1544,210015244607582),(1546,3800421121490753363990),(1553,120960709066900),(1554,1396185707835744278),(1559,19949194611138482535448580),(1560,108312969494662),(1561,1441220604597854239),(1562,12101532540045589946385),(1565,7932955736241568268447),(1566,1720444883154100286),(1569,7637744768021773295756),(1570,1040449725315408017),(1573,194065480204296),(1574,572008834085142588),(1575,14905446628855839596585),(1577,2398346971950914674708),(1579,31434469665959508711882777),(1580,1148548762098712766),(1581,9150287690829337731133),(1582,122408425186410819356295234),(1584,119688342092277903713206338),(1586,129757876101316),(1590,31433842382079911780335624),(1592,1585335794821480477),(1597,139103724937380),(1600,1860056469454905366),(1602,4685864843627626627097),(1603,314468205850118613582657953800),(1606,4685936901222000156713),(1610,7674633752569565028492),(1611,8523224525002509770911),(1614,136903559970902),(1615,4685968444011913281567),(1623,1612345848116158543),(1624,13209345994635333984324),(1625,7674638256168252850309),(1628,53199193144132843315757192),(1629,2576128492272046993798201755557932),(1630,1747456585514975276),(1631,193520556818449),(1632,828762947890700311),(1640,120960977502356),(1644,1585320400987488287),(1645,129757876101284),(1648,1720444884026351671),(1655,33249297426092078395867158),(1660,563003285842878486),(1661,1540278906014588953),(1663,1950128462002315286),(1664,3468280650071825137689),(1665,8523395679382683246727),(1668,1139538264443338916),(1673,4685909891718998056985),(1677,153933305790481),(1685,68009715161149554038136982),(1692,1860056470931382303),(1697,470472832268456805746699124823),(1701,1031445275040972933),(1703,1139548160517439645),(1706,136354744500320),(1707,1720444884026400823),(1710,7563957791726800871560),(1716,11806335077677747380245),(1720,193520556818509),(1721,8053768216),(1722,16710811672),(1723,1010265461440143036158426333250),(1724,252559716987521837668862312452),(1727,1134986279256858705),(1739,89464975227449398050234376),(1746,1071984270166999175),(1748,14905446628856175190060),(1757,1720480069539602523),(1758,1071984270166999111),(1765,38387859353261304466300969),(1767,1720444883556900943),(1774,12101960385859286278169),(1775,38387195238940657437827113),(1777,15089914069593136472110),(1778,227056064118871),(1779,20771337592410081520240230993746149422),(1780,2535563670948496279326200072478766),(1781,14905446628856040955950),(1782,1540300898462031959),(1786,76472675441731484377055377),(1793,1130507972356915350),(1796,8264965591174996852832),(1799,15100510272),(1801,9150409306713055330424),(1806,9150301217023463555192),(1810,9150337241971252297848),(1814,115461677083684206663426110),(1817,3837283093786361233416),(1823,9297983259302731743356),(1827,70126220757663846895968406),(1829,1261055726500126740),(1830,53198602834803988945272968),(1837,9335183032362355581100),(1838,67102135271650004401569934),(1839,433311053604868139712348897324),(1840,512560070679870683213390626860),(1842,3579091732647842619412),(1844,74959046177398833338679416),(1846,274853518764904977228000968708),(1849,136354743648309),(1854,139104864895072),(1860,3579060207449779937300),(1861,136354475475031),(1863,66523205148692),(1867,25233924137),(1868,1540300898059345987),(1871,67103020796430335752716433),(1874,572010485164728342),(1878,467994533489602041545992814728),(1879,14905446628856040898589),(1880,1860056471602651158),(1883,15237582615368918556697),(1884,139104864944248),(1886,125908712800453),(1889,136353804386401),(1890,13023761630398553096200),(1891,51682885181447),(1894,589329584920166268654061821960),(1900,1540300897656692758),(1901,69823804943402543954854023),(1903,3800466180030907883537),(1904,194070715285591),(1905,154488296685655),(1908,125354929758238),(1909,1860034479222349855),(1910,1116971880478351369),(1912,28412155085388391460806675),(1914,30527775260712291088408584),(1919,463918594066292761),(1921,38386604798997516188327944),(1922,136902083084312),(1924,2150158270771006118245676664365097),(1926,122113314174702019078856733),(1927,193520556679197),(1928,1441221704109383721),(1929,515044718533180521813973803150),(1939,62871669679760696973426833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2712816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ebc2cb8de314f1 0x15042b484c90896 0x1092225c3cf0552 0x32fc1c9838d056e) (w 0x2214204840d085e 0x4943bb87170f76 0x20043ff8d010236 0x2df4290890d1482)) (q (w 0x10961e7851d0abe 0x2254622844908e5 0x67a239ca551776 0x22140e785bb057a) (w 0x120c24684cb08e6 0x1a4422d84250896 0x136c49189630326 0x143c42286b512e2))) (q (q (w 0x10f621e847c833f 0x27640a982971c8d 0x258c1a18409110a 0x378c4ec805088b7) (w 0x146128845b0726 0x282c21e895d06da 0x165c3df87b50eee 0x15a426487af0f2a)) (q (w 0x248c4b182a90a82 0xe4c1c68698887b 0x1eec204840d197e 0x2df440087ff0eee) (w 0xc4c0c3445b8abe 0xdda0c3c79b060e 0xdde4108eed099a 0x1ff43bb87c3057d)))) (q (q (q (w 0x258c5be845b1002 0x18e41ff8e02857f 0x25e432e8b0d0d0e 0x225430f84d706fe) (w 0x25741b6825102d6 0x22141ea8343057e 0x157c1bb8307030e 0x101435a89710a3a)) (q (w 0x1a6215fc50f108a 0xe4c1c680b70c5a 0xd0c2dd8377138a 0x39ca05bc9630ada) (w 0x127c008810f017a 0x29543cd8bbb112a 0xf5405b43ff89b6 0x143c42283ff110a))) (q (q (w 0x251205bc6b512e2 0xe4c1c683ff857a 0xf541a185bb138a 0x11cc23ec8850ada) (w 0x123426580b712ba 0xafc21e84690906 0x64c348819f11de 0x25c4287884509b6)) (q (w 0x373a05bc5310d6a 0x15a42cb87b5135e 0x1444ae419f8992 0x165c3df8777033e) (w 0x15a426487af0f2a 0x112c154854111de 0x1182028c92312c6 0x10242de87710f0e))))) (q (q (q (q (w 0x2f5215fc3cf1442 0x142468485af0066 0x3bb415f89790cbe 0x18fc32e84d11526) (w 0x254c201861905de 0x211426d895d0bba 0x176435a89710a1e 0xafe52a88951776)) (q (w 0x5ac7768233088d 0x225415f8c450892 0x297c4428a551776 0x1ad44b884db079e) (w 0xafe2ec850f108a 0x142431f84b30cb9 0x29540a98bbb112a 0x18641778a61110a))) (q (q (w 0x136c2ee89530806 0x10f62ec86b512e2 0x5ac44a8a5508f9 0x23bc21e895d04a2) (w 0x120c24684cb057e 0x2dc2ec897108d2 0x10f215fc5310d6a 0x199c26686df08de)) (q (w 0x22140c38c3b1042 0x92422d83c307aa 0x254c2018619056a 0x1ad44b889630bba) (w 0x380a201c51d0bb2 0xd0c4bc8e5b1606 0x10f64b884050386 0xa2c0c7865f1519)))) (q (q (q (w 0x22143cd8e470322 0xa7c5868953087a 0x5ac44a861f06fe 0x23bc201895d04a2) (w 0xafc028851d084a 0x1ad44b880b70bb2 0x21140c986910a62 0x1dd2028c50d0a1e)) (q (w 0x12da05bc2350902 0x11c432f86490bae 0x101473983290dbe 0x5ac14f8e7282d7) (w 0xddc30f84d7060e 0x156c5dd857f0b0a 0x13d46b98be1110a 0x5ae43286b512e2))) (q (q (w 0xc1c17d82031cb9 0xbee30c8470857f 0x11543b184bd1ce6 0x2f8444288ef06be) (w 0xd5c34f437f90ca 0x42420b8685041e 0x13c73983290c32 0xdfc18b849f049e)) (q (w 0x54c2c781c7057e 0x3b405b88ef06be 0x258c4918395080a 0x25c45f0888509b6) (w 0x39ca107c8650d6a 0xafe1288e4707a6 0x5ac0a9820f06da 0x143c07680b711de)))))) (q (q (q (q (q (w 0x248c4b184f51ae6 0x25c45f08885072a 0xd220b5c8650d6a 0x199c1f68c3b04ea) (w 0x254c27386df0436 0x15fc2c2861f0cee 0x86e0a985d91776 0x54c10d82bf041d)) (q (w 0x143c07680b711de 0x248c4b184f51ae6 0x2f8444285d9072a 0x5ac43286b512e2) (w 0x8d2028c0510a62 0x1420b5c3950852 0x14628686310a1a 0x35e1e180d713b1))) (q (q (w 0xfb414a83110691 0x58414f8894841f 0x114c05e89528437 0x2e3c01b84c10022) (w 0x285c0b480e501d2 0x13d4523871112f6 0x2e92008c0751246 0x313c2dd42758b0a)) (q (w 0xaa42a084c90f2a 0x27141ff85ba853f 0xafe1ea84690996 0xf5464f851f18ad) (w 0x1c9c020847e8623 0x10639788010e82 0x1e6c2cb80110f71 0x112c15488ef0992)))) (q (q (q (w 0x25c4432892312c6 0x14433a896f0d6a 0x37d218bc8850a62 0x25c26b80e5192a) (w 0x8441bb875b03ce 0x1d410d89530bd6 0x13bc106434994aa 0xd5e0f380970bf6)) (q (w 0xdfe2f5821b12a5 0x1021e9c675170d 0x1d0c28881cf0422 0x86c16e83ff12a6) (w 0x1474290837f0622 0xe3415f829f08d6 0x15b41a183d50726 0x258c33a83d312e2))) (q (q (w 0x1444ae80751246 0xd241c583568083 0xdfc1bb8c450012 0x123423941cf94aa) (w 0x16442b482a90906 0x1ad44b881cf0abe 0x1044428a5506fe 0x258c028853112ba)) (q (w 0x19d44b784db1246 0x123451c404190ca 0x82a0e7c29f090e 0x464108c7770e2e) (w 0x2df43928801023e 0xe3414381cf0a42 0x179403a834307aa 0x163411781f8839f))))) (q (q (q (q (w 0x83464a82750752 0x7cc04b861f09ae 0x22142c28bbb03ce 0x1ad44b88377039e) (w 0x248c4b185310ab6 0x1794432867512de 0x73a04bc04100a2 0x13c04441cf8ada)) (q (w 0x134431f817b098a 0x42405e82f50166 0x36ea027ca551bea 0x1c3405381a7135e) (w 0x3f40b48bd50322 0x2ce0ae80e5021e 0xc5a027c04f1ce5 0x3940598e650996))) (q (q (w 0x5742988377009e 0x179403a886512de 0xf4c4b881cf110a 0x258c4918041012e) (w 0x2082059c0510cea 0x5a407282f3009e 0x1234306878d0e2e 0x157c2c885690552)) (q (w 0x25c40e788850166 0x1d42f2809707a6 0x248c4b180510a62 0x21940ae867512de) (w 0x31ec4a940418082 0x1d43ad8ef50412 0x17ca027c0ed072a 0x1ad43ba89710576)))) (q (q (q (w 0x17940b487150e2e 0x2574491896300ea 0x14d41ca80ed009e 0x25bc02880410a76) (w 0x13d46b940418cea 0x1ec2020c50d0082 0x1e0a027c2051342 0x79c270857f0182)) (q (w 0x25e03c819080a3 0x251a059c08306d1 0x143402080c18a16 0x3f626681568083) (w 0xb2a087c2ed1971 0x10628686310082 0x55e2518b7b02cd 0x18c40bdc4050595))) (q (q (w 0x154c2a38008834f 0x3bb42668acc839f 0x310c44a41f39042 0x8161e9897083f3) (w 0xe544918963016e 0x211443280ed120a 0x16547878cba841b 0x1dd43df81ad0812)) (q (w 0x1c3c38a871713fa 0xf24159422f872a 0x1dbc0d68409081e 0x1c7c38e89af0eba) (w 0x2e3c06981a10e36 0x58c0b4803b00d6 0x2b2c1ca8be1045e 0x10427a820501da))))))) (q (q (q (q (q (q (w 0x834482892312c6 0x251c42281a710ca 0xadc26584648077 0x102452c85990f26) (w 0x1dd43df8a1b16fa 0x1c5438b8995135e 0x1662035c3cf0e1a 0x1dd463087bb0996)) (q (w 0x14ac2048a7b16f6 0x397c6fa40d3879e 0x1e4c410855f0996 0x258c41585950b32) (w 0x4942c441a19246 0x29646128a1b17ae 0x1ed43bb86f3135e 0xe4c1c681a10f7e))) (q (q (w 0x39407780e901a6 0x25bc2aa8a55085e 0x11dc442806b0cea 0x81449189630082) (w 0x61a0d6c947120a 0x46429b418794aa 0x10340b18169057a 0xac3df87770e2e)) (q (w 0xf542b6859f0726 0x61c31841198686 0x1040f98119110a 0x11423041199246) (w 0x1ee438b87871a36 0x3bb441584cd0f7e 0x13d40e181871042 0x59a0c3c8ef1246)))) (q (q (q (w 0xaf429b87470b4e 0x1efc3bb87171466 0x167c1c9838d0056 0x7ce1a183d50ada) (w 0x18c42aa86af030d 0x3bc07481f3110a 0x258c020811901ca 0x23bc4a389051246)) (q (w 0x69c01d8205035a 0x8bc165403b908a 0xf4c33a897112de 0x258c020807502d2) (w 0x3b44a3803b1246 0x241208cc865108a 0xd644b84187834e 0x25bc2cc86b50992))) (q (q (w 0x1c5c33a87750f7e 0x1d40c281690e2a 0x61c49189630082 0x69e01d8947108a) (w 0x6820d6cc4b0b3d 0xe4c1c687750f76 0x1ac0698add0416 0xd62035c92312c6)) (q (w 0x1ee42ca85990f26 0x23bc3cd80110ee2 0x1ad42aa897100d6 0x70c49189630082) (w 0x1ae16b80088023 0x842008c0110c61 0x167c0d687bf023e 0x1d40088885040a))))) (q (q (q (q (w 0x61c49189630082 0x69c07280ef01d2 0xec4a388450232 0x19a4029834e8023) (w 0x4201dc1c706be 0x4627a83df0a16 0x2542020c03b03c1 0x54c02040538086)) (q (w 0x8dc5eb826e8083 0x4664d0835881a7 0x21ca008c50d0021 0x6ac32841a1882a) (w 0x4640b441a784fa 0x2b342648075030a 0xc044ad411980ea 0x32fa028c57f00a2))) (q (q (w 0x30120d5cd1b12fa 0x3b8c0b484a31dc2 0x305408e80ed0aca 0x17c0e58eec83e7) (w 0x82e008851a840b 0x121c23684f70309 0x8443d2420d8996 0x28f408e820d1bda)) (q (w 0x10fc2b28ec7130e 0x83603a85e504d2 0x19d410586c712dd 0x8461f98d2a8417) (w 0x6e424389911db1 0x3a247258ea50e1a 0x3546bb422f8246 0x11144c887bf09ee)))) (q (q (q (w 0x261c38687170372 0x268454740d582ce 0x23240bc41b98f62 0x5e211bc0830202) (w 0x28946fa426987ca 0xace1f18136853f 0x32fa0b5c56502d5 0x3c423042b794f2)) (q (w 0x37943ac87850636 0x17bc52440f1887e 0x29dc12287350f92 0x3c44ae85d50872) (w 0x1694194801b0412 0x13742798427086e 0xfec1668091098e 0xad40878aff0396))) (q (q (w 0x2cc041829f051e 0xadc41083071bea 0xf3c199856502ba 0x228c099812d022e) (w 0x7944b781050aaa 0x2444442816b10ca 0x101400889390b1e 0x6e1058971030e)) (q (w 0x103450d82df12a1 0x1ed43bb86f31bca 0x72c4108cbf0f7e 0xe3454e819b07ca) (w 0x159400d838b0726 0x15544518133079e 0x21940f2896f020a 0x2444442896302d6)))))) (q (q (q (q (q (w 0x25c40c380111272 0x8ac63d401b8416 0x37d414281590516 0x79408281790aaa) (w 0x208404e8cbe8167 0x377c131895d0166 0x22140b588650036 0x82c4518911022e)) (q (w 0xccc49c8565080a 0x25bc4b88187079e 0x28a00dc6750022 0x8640d2409d8aca) (w 0xd6c1b682510696 0x3c607c80f28167 0x20c0648179014e 0xb6c41084c703da))) (q (q (w 0x1ed42058cbf0b2e 0x25c42b28de50eda 0x20c07881788193 0x1ed465f882103da) (w 0xf0c1a6824f1bca 0x4fc059895d0192 0x61c1ca8be1110a 0x4449c89710aca)) (q (w 0x82c00d88ef06b6 0x7943cd82688107 0x2ce082835b027e 0x32fc41081f7046d) (w 0x25bc1c587b50aaa 0x221460183431a72 0x15940c381050166 0xd6c008893912e2)))) (q (q (q (w 0x2194105801b11de 0x2d9449c40838106 0x11b2059c9710022 0x5bc7878707054a) (w 0x1ec2064c76d0f6a 0x6ba078ccbf139e 0x26bc2b28f0f0e0e 0x10ec52840f38192)) (q (w 0x5bc3ec85650dde 0x1efc3bb8991135e 0x258c06480b301e6 0x25c40c380831246) (w 0x39a2059c0111272 0x2d140e7407d80fa 0xc046ae81f88193 0x82c08284570556))) (q (q (w 0x3e61f983b281e7 0x10142c780c901e5 0x60c4f140c9830e 0x24941f68295014e) (w 0x134c0648091012a 0x4143cd807d01f2 0x221441081fb027e 0x1594105834301e2)) (q (w 0x24e400d88ef12e2 0x61c041858f0022 0x3b12048c0b310ca 0x1cc2668cbf05ca) (w 0x281c0e08821011e 0xb942dd408f83ca 0x3b6c21140c9899a 0x13cc33284df0542))))) (q (q (q (q (w 0x29463d8159086e 0x70446480950456 0x7dc2fd81010376 0x23c44280c91042) (w 0x6c47789710aca 0x155449c838b0106 0x2441cb896f020a 0x2cc4328011030e)) (q (w 0xfcc512408f8416 0x60c269807d03aa 0x4fc0f28a9d0376 0x2df203ec1050aaa) (w 0x33642438ded1462 0x34e414387b502ee 0x208403e888507aa 0x25bc047895d1dbe))) (q (q (w 0x2194048838b072e 0x258c49180830166 0x15940c3858f0416 0x23bc008893912e2) (w 0x272a00dc3d30036 0x145c105407d8a7a 0x1ea00dc01b128e 0x172a03dc5e5087e)) (q (w 0x20e00d80110d86 0x2102047c5191091 0x53c0c840918a32 0x14e42658a3a812b) (w 0x2ce77f8960814b 0x1dc2079c7c5175d 0x1b0c57940998132 0x83a080c6750036)))) (q (q (q (w 0xc1c32880f9018e 0x31c03f8096818f 0x1c40e5882280ff 0x2694556409780be) (w 0x404361867511e2 0x6c25c801b0106 0x79c3cd807e818f 0x8bc08b8823110e)) (q (w 0x249c4b3850101fa 0x121a03fc8670aca 0x10444e080970a3a 0x249c4b386f501aa) (w 0x25e433843f0aca 0x11745ec8a311bd9 0x1db43da8deb081a 0x35c6f282870146))) (q (q (w 0x3a407786e5022e 0x221a051c5651d8e 0x1fc05180970f2e 0x259c493843f03e6) (w 0x140088aad12be 0x1b0c35d810105fe 0x31c1ae80830d9a 0x6c25c86750036)) (q (w 0x1fe361801a8023 0x23ca04bc5151281 0x81c08c40a38d76 0x28a2063c0ed072a) (w 0x35600d800500fe 0x23da063c0c70419 0x35e20d8e991326 0x3a63058b011821)))))))) (q (q (q (q (q (q (q (w 0x35c0748675018d 0x22063c5e50aca 0x1fc0e940ed89ae 0x35408080c70036) (w 0x302a008c0830022 0x1fc57340838246 0x1aec00d40118022 0x6c36183650022)) (q (w 0xf0c4d540118cea 0x1fe28a81de8037 0x31e19980e10901 0x35665f855b1369) (w 0x2402077c4af12bd 0x25ac4b38d570d96 0x121207cc60b074e 0x35207ec15f1532))) (q (q (w 0x3c47940d5899a 0x114231410191c6 0x3c49d404582ce 0x10e459a410592e6) (w 0x109c13683250466 0x186463d8c650412 0x1fac3a080750bda 0x3c444410f9d2e)) (q (w 0x3c47c411990f2 0x1c406a413f9212 0x121206ac7e90f76 0x1b942518443007a) (w 0x17843a587470efe 0x1f8450587eb0e2e 0xf621987e90f16 0x23c20afc0471291)))) (q (q (q (w 0x22bc483416b8502 0x3174178879082df 0x1a4a0bbcf0f0e0e 0x132c29c845f091e) (w 0x6962a88544830f 0x6be4ab800f1261 0x3a7a0e0c3ed1875 0x30c1d341cb8b0a)) (q (w 0x9d424f819083a7 0x7ce26d8ebd017a 0x250a061c0c31269 0x7c35340f981f2) (w 0x3c42d401f8c5a 0x14e45e641f790d2 0x46338801083f3 0x7ee22086c71275))) (q (q (w 0x81e0cd85fb0011 0x82e4ab8cdb12c1 0xca419883b51a11 0x17ca106c0110d66) (w 0x7ba10cc1771d5e 0x17b46e54147828e 0x156c166856083df 0x38b44ed86df052a)) (q (w 0x13ac34f86850d0e 0x31940f883230276 0x17c42d0806918f6 0x21e440a81ef01de) (w 0xc741e780b5033a 0x7ec0b580c302ba 0x26bc3f587770c32 0x62c1aa867d0fc2))))) (q (q (q (q (w 0x3dc2f68055115e 0x442878035008e 0x143c01a8047066a 0xd9c6a740c38022) (w 0x145c22040f78022 0x44085820c8277 0x18e46d28c308317 0xd9c2c681e501f6)) (q (w 0x3c4207dc0110aaa 0xe3c3df89450eee 0xac2ca84a10732 0x7ee29881a514f6) (w 0xf3c2b2838b1899 0xe641c78e60841b 0x225414a853b0a6a 0x1a143438b6b189a))) (q (q (w 0x21940fd820d0d3e 0x31ec632843101f6 0x22142f885a100d2 0x15940ae831d12ba) (w 0x11d448883cf0c32 0x3ee008818b1bbe 0x5e439b805f03b5 0xf5444281ed1bca)) (q (w 0x17244648355013a 0x257476f88210bca 0x5e600885650016 0x3ec477841f0716) (w 0x440c5810b0a32 0x3ec28c8eb881f7 0x241207dc13b0a52 0x143c06180fb0a32)))) (q (q (q (w 0xd60088055006a 0x14dc67085bf17b5 0x2f5c1448a1b0842 0x296401c8b990cce) (w 0x1bcc4d7878b0656 0x1f843f4838b0eee 0x10cc0b8847b0fd6 0x211c4b389270bc2)) (q (w 0x1acc08283cf006a 0x4427d40398022 0x108475e82950187 0x16840348161067a) (w 0xc7c43340fb8022 0x176c4af81710072 0x259c01a884701f6 0xe600881051276))) (q (q (w 0x79c103864512bd 0x208c3d48191052a 0x8241128229061a 0xcb416286b1033a) (w 0xe2c1dc87770e82 0x39423d88670fd6 0x9fc2f681ff1d2e 0xf3c44380391d1e)) (q (w 0x249c33d8333082a 0xd4423840512ce 0xe600881051276 0x2c189805100d5) (w 0x852028c01102a6 0x1b9c0bb8b8f0e56 0x33c0288867083a 0x1eec013882302ce)))))) (q (q (q (q (q (w 0x3943bb87170e82 0x1fac3f480b501aa 0x15cc33e80751d1e 0x23c400585db12be) (w 0x259c49385a50072 0x41401a8847080a 0xe6008893b09b6 0xc2c4e385df1c7d)) (q (w 0x1e3c01c406b8022 0x17b407d4039806a 0xe40a0413b8bb6 0x18a46de8cfa8283) (w 0xce43b2834514e2 0xca40a580ef0b42 0x50409483cf09ea 0x25220a5c035108e))) (q (q (w 0x52c4b980390d7e 0x1afc4dc87e08297 0x50401c89491d2e 0xe60a58035108e) (w 0x10245e3824f1981 0x4f41c580e5080e 0x1fac3bb8353073e 0x5ac00585db0cfa)) (q (w 0x211c0a084f50072 0x3f20a5c011006a 0x3a3c21f81670042 0x1fac38b807511ee) (w 0x52c33e87e90f16 0x5ac00580ef0bb6 0x16940a084f50072 0x444938035108e)))) (q (q (q (w 0x101c36d81908073 0x198c13e8651009a 0xcbc3598329060a 0xe4077c9070022) (w 0x259c06a81d881fb 0x34c11d86f309b6 0x1ea414c87e1135e 0x1fac3a080751b2e)) (q (w 0x81a0a0c3d91d2e 0x11e44118bc9063e 0x7fc06a888710ce 0x136c4b38927082a) (w 0x5841ec80111d2e 0x211c09d814112be 0x41449d8039120e 0x2fb207ec0fd006a))) (q (q (w 0xc2c21683510bbe 0x241c49d80fd11e2 0x252207ec0110072 0x1f844b98eb71c1e) (w 0x23c41de8e970d82 0x241c27a80df06a2 0xd442380fd0072 0x152c20640398022)) (q (w 0x37e1e78177046a 0x37c07ec6c91065 0x209c3bb8a0b0f76 0x3dc3f587e10fd2) (w 0x279441f865f0cfa 0xca407d8d091076 0xc74359850b0c32 0x20e400788491082))))) (q (q (q (q (w 0xd401c8011008e 0x40c368813c81bf 0x20e406f883106a6 0x4401c8047006a) (w 0x1a7c278832a81bf 0x130412241058022 0x1eec0bb83370e66 0x178433f89950e22)) (q (w 0x1dc43ba89f904e2 0xf3c204847b0eda 0x4ee008833301c2 0x10e43bd84a30909) (w 0x39c28487451556 0x32c43838f0f01d6 0x1eec06382750032 0x1fa44398a0b0f16))) (q (q (w 0x23ec33e84150fc2 0xa4c480891311fe 0x38426d85a50276 0x109c07d850b0666) (w 0xad41c580f7086a 0x199c0828389074a 0x341948d090cbe 0x6600886b30c32)) (q (w 0x1704263862905f5 0x1e2c284843908be 0x1fa413a8b411416 0xb4421981190fc2) (w 0x6409f820b1376 0xe2c1d282ef0712 0x199c2138435020a 0x3ec684800d0cbe)))) (q (q (q (w 0x11c2d286190652 0x4400784db0d66 0xeaa00cc0df0072 0x466008835315ae) (w 0xbbc12580790a5d 0x54022413b8022 0x2aac38c84a302fe 0xf24787870708da)) (q (w 0x1fac38b80b508f6 0x23743f487bb0f16 0x32c409d8191019a 0x1fa44068a0b0f16) (w 0x262c21980d50fc2 0x23a4080885311ca 0xe241d2811901c2 0x10d407b81050716))) (q (q (w 0x3432f8667084e 0x186419480fb1a12 0x136c35980470a16 0x177c0c040158022) (w 0xc2c1a98103027a 0x74c00a40458022 0x5606f80390032 0x5401a86c70a35)) (q (w 0x6c200ac0390cf6 0x31410140198022 0x97c1dc82c7005e 0x12ac3b181910112) (w 0x9d41af80410076 0xfb40a984db086a 0xbe008830b0382 0x308c0d28b230925))))))) (q (q (q (q (q (q (w 0xedc0e08233005e 0x1f84505830b09b6 0x35600885ed0cfa 0x6441f81ef01f9) (w 0xa3206fc00f1092 0xc7c41381770dce 0x2d4788882901aa 0x210418e86c91066)) (q (w 0x1ddc2c7800f1092 0x19f43f487bb0fd6 0x20c4005883f0bda 0x5401c801101be) (w 0x142c41d40df806a 0x218206fc03501be 0x7fc31283af0476 0x73413f8e8f142e))) (q (q (w 0x215c023867b080a 0x26bc3f587410e2e 0xccc2f6867d0fc2 0x7fc42a40fd8022) (w 0x19ec13f89010c4a 0x3f436480110666 0x285a07ec8570b4a 0x1c5c42b8e8f075e)) (q (w 0x17b433e87eb0e82 0x3f44b0823b0022 0x35401340fd8b4a 0xe4087858f006a) (w 0x37c74780e5080a 0x11ea080c011002a 0x5dc3738eaf13b2 0x3c443f487bb10ae)))) (q (q (q (w 0x17b433e87eb0eee 0x9fc31288528233 0xbc0b9413b8022 0x9c08083b710c2) (w 0x39408c813b0616 0x19ec20280b51d1e 0x163c2f6867d10ae 0x37c08780fd03a6)) (q (w 0xd401c8015001e 0xc5400140b58022 0x203a08cc0110326 0xc9408c8855083a) (w 0x33c08f8c23084e 0x3a3c50b853101ca 0x1c5c42b856d0b3e 0x1f844d787eb0e82))) (q (q (w 0x17b433e87e90f76 0x3a3c07280d48233 0x237447f811910e6 0x3c08780fd0b1e) (w 0x3f436481d3016a 0x37c01a800f021e 0x7da05ac039002a 0xcac1c5836704ce)) (q (w 0xc2c0808e8f01ca 0x1944798961027e 0x3f40e986c9016a 0xe40238035021e) (w 0x5406f8857001e 0x189442e40b58022 0x19ec202806704fe 0x4419988570bda))))) (q (q (q (q (w 0x2a5c412406794c6 0x18fc10485ab0c1a 0x163419584271d7a 0x15541b381730a92) (w 0x441db86190bda 0x1b9c4b2803c81ab 0x33c06a885d083a 0x1d4747816701ca)) (q (w 0x1d0438b877710ae 0x19f43f4878b0fd6 0x2504007894b0bda 0x44185850b021e) (w 0x7c03388e514c6 0x142c087894b1282 0x26bc05a80f9006a 0x17b406f867d0fc2))) (q (q (w 0xe4023800f002a 0xd433d851b001f 0x1b1c49740158b1e 0xe4023800f002a) (w 0x3c286896e801f 0x13d40078d72802b 0x3c3c0ab8aaa803f 0x26bc38887bb16fa)) (q (w 0x1dc43ba80e701d6 0xe2c20480b70eda 0xa1c07b810510ca 0x34244ae865f0cce) (w 0x186419480fb001a 0x1acc4b18905079e 0x25c4008804501c2 0x11428688ef0d6a)))) (q (q (q (w 0x1b240078015003e 0x3c28680c1002a 0xff45548a20801b 0x321c16e832d0412) (w 0x8ec13281250bca 0xe60088075079e 0x13b41fe8b7f042d 0xe6008803901ca)) (q (w 0x2dc11a8a23075d 0x189443280390716 0x8ec1e7827f04ca 0x258c01a85a50666) (w 0x7c48280751246 0x179435a89710c32 0x3c00a801912ba 0x197201cc011001a))) (q (q (w 0x29841bb84c703aa 0x163431f88850ada 0x16ac3438895005e 0x15240e8832b0862) (w 0xc7c1b3817301ee 0x24142c780350aaa 0x1ad44b88619003e 0x5400c895d0bca)) (q (w 0xe4477830b001a 0x9201ec011001e 0x298444a81d5098e 0x308c34286870862) (w 0x1ad44b886190d3e 0x18b408f8aa8804b 0xac53d81ad030a 0x32441080250a62)))))) (q (q (q (q (q (w 0x2214100856d07aa 0x1d44918963006a 0x7c482858f001a 0x644ae86b512e2) (w 0xc2c1db803d10ca 0x54007803911de 0xbd406240258022 0x1d8c044825f0406)) (q (w 0x124c24f80410076 0x15440d28bbb013e 0xbc0e083ed09e6 0xedc1148b0d004a) (w 0x3426d80350656 0xc2c00a80190b1e 0xf4007803911de 0x3c3c10c40258022))) (q (q (w 0x1efc15d80d30e0e 0x1c5c4d7873d0eea 0x179438687130e2a 0x29ec14382a28057) (w 0xee2b683d5023e 0xec442802f1489 0x3941db80250716 0xac20e8169142e)) (q (w 0x23bc185803d10ca 0x644b8895d0072 0x5426d80350d6a 0x3403a892312c6) (w 0x3c00f89050b1e 0x143400780c10022 0x36007801502f6 0x39f400680351d85)))) (q (q (q (w 0x101a007c00f12de 0xe7c09e8257049e 0xc6400386b30616 0x1aec4b940158022) (w 0x2ab4002895f0a4e 0x327400a88f101de 0x3c01a8847001a 0x6627784b0802b)) (q (w 0xeac313801f841e 0x29a44c38887022e 0x542fe843f00ea 0x149c47882fd0aca) (w 0x144af800d193a 0x241c01a8847155a 0x221a012c011001e 0xdd453482fd00d6))) (q (q (w 0xd4423800d193a 0x3c002895f155a 0x92006c011002a 0x3c00689730d9e) (w 0x34361800e801b 0x20435b83c0801b 0xd02007c0110652 0xe74646401580aa)) (q (w 0xd6336800c804b 0x1a9201cc3db0019 0x163c36a403b8022 0xf600686910d42) (w 0xe401e85170285 0xc9a01cc00d0682 0xc84103403d826a 0x5401c40418022))))) (q (q (q (q (w 0x3a00ac011001a 0x12b41da832d061a 0x3434886b30662 0x3e00880550216) (w 0x1dc10f815102f9 0x106405d803b0322 0x2ae40f2810b0aba 0x3c2420640398022)) (q (w 0x1ed46b88c33054a 0x3bac2b38cf90eda 0x13d419980e10882 0x241428b83cd0262) (w 0x44006896300aa 0x1cc172807a808b 0x8ec4d94067899a 0x10fc2f286ec80d7))) (q (q (w 0x1b9c0c389ee80e7 0x1cc3b687f10f0a 0x158c03583cb078a 0x21941ce807d0522) (w 0x10fc03388210072 0x258c19980e10bca 0x4402a890512e2 0x4411486f08073)) (q (w 0xec0ba838480cf 0x19c70e892503c2 0x17c425d84bf0a06 0x24dc5aa823d0a9a) (w 0x3401c895d0b42 0x25c402a810b0666 0x13d42208045110a 0xd46b985170022)))) (q (q (q (w 0x341a08015001e 0x11b407586e8801f 0x4d407f82b8802b 0x44197809a8073) (w 0x102456d8de88077 0x1dd43df825b16fa 0x1c3438a8717135e 0x101436a4045833e)) (q (w 0x34035c6a10d22 0x2eec0df808480e7 0xfac16a82cf17aa 0x198c3288087051e) (w 0xec18281a704fa 0x340398905065e 0x3c4a3815d0666 0x1acc19484e7006a))) (q (q (w 0x7ca01dc01101f6 0xee41ee8ab909d6 0xc7c0078121110a 0x12c28340738022) (w 0x88429780cd124a 0x17c0318eed0006 0x3840b38163002e 0x3ec26d800f0666)) (q (w 0x219418f86eb09c6 0x1de00886b3006a 0xd8c0b2823f1bcd 0xccc0708ae112ea) (w 0x12c44a407b95b6 0xee42ac8ab9124a 0x1dd43df807b110a 0x1c3438a8717132a))))))))) (q (q (q (q (q (q (q (q (w 0x138c039814500ee 0x258c432831f0dd6 0xbdc07d895d09b6 0xd4359832909ce) (w 0x12e008800f001a 0x36a40f1829d0345 0x1c842048af70786 0x1ce1ce853d0eee)) (q (w 0xfc41958bc103c5 0x185c2d882970cce 0x1fdc56d86930c2a 0x1f3427780730f7e) (w 0x221457481c707ba 0x46c09081250a12 0x38434885a5022e 0x3ec26d89630666))) (q (q (w 0x1acc19484e705ee 0x14f40c9800f080a 0x3401a804b073a 0xac457040738022) (w 0x9841fa819480ef 0x2f54284805b124a 0x8cc03b88850ab2 0x136c00783330d22)) (q (w 0xca427382f701f6 0x64c20280350d66 0x16e008800d073a 0x17c77683070a5d) (w 0x1cc0b3405f8022 0xd4025805b00be 0xf2c16c405b801e 0x1a4c2048adb078a)))) (q (q (q (w 0x3743f987750f7e 0x16c38787150e2e 0x1694025853d073a 0x1b04482404b801a) (w 0x251c01d89710096 0xd449c850b006a 0x12e0ae8e8a8077 0xe202dc00f0076)) (q (w 0x389413e40398022 0xca418286630ca2 0x44359832f0072 0xe2c0cd820480bf) (w 0x1db4386840902ce 0xf3c44286e103d6 0x4418f81291222 0x1de35f897080e7))) (q (q (w 0xf3c03b407380e6 0x1cc62d852a80f7 0x3c01d800d0252 0xee01a805b00f6) (w 0xd401d805f1209 0xa5412c81908077 0x4240dd80c30312 0x1a418f8321039e)) (q (w 0x5842d085f100ce 0x9e41d7405b8022 0x1794022826502d2 0x1d419980e10476) (w 0x1b52022c011079e 0x142c00686910d42 0x3774284405f880a 0x315c5c281170f1a))))) (q (q (q (q (w 0x208426682e518da 0x2b4c44285870156 0xec03a823b0bca 0x3c285894709b6) (w 0x4401a805f12e2 0x8f434481c880d3 0x1ce10d89370c6a 0x17c4b8806912ba)) (q (w 0x17e01a803b0666 0x1045a881bd0395 0x208426383090bf6 0x1e2c0c88b3708ce) (w 0x30bc39f80130042 0x1d419980e1075e 0x179411d850b128e 0x7a418f819b0772))) (q (q (w 0x49408b88650642 0x157c42140218022 0xcdc14c83d701b2 0x1efc069826f15b6) (w 0x1c5c4ca89af0e7a 0xff40b4870d0e26 0x1d419980e1033e 0x258c01085e50476)) (q (w 0x251c11d86d9110a 0x2f5415940218a16 0x2b426882471966 0xc242fd80411776) (w 0x8427e8d1b1042 0xc7c36c888503d2 0x2194190850b128e 0x8638480110476)))) (q (q (q (w 0x25c4090856d0355 0x7f436088851042 0x844ae805b03d2 0x342d2805f120a) (w 0x219428589470076 0x3c32010c035001e 0x3843b6870d15d2 0x1bb4092811b0666)) (q (w 0x179408b836f0872 0x1a4c56d8cbc8083 0x3743f987bf01a2 0x59c132870f0e2e) (w 0x2b4c4b888850082 0x1d44b1839d004a 0x31c2012c23b0a7a 0x1cfc3dd8adb18c2))) (q (q (w 0x5a420e83af16f6 0x8ec03a833301c2 0xba2020c0110bca 0x5dc14c84cd0eaa) (w 0x34c3d4826f0b32 0x1c5c4d7873d0f7e 0xccc070870d0e26 0x16e2f2823b00ea)) (q (w 0x1d402d804102cd 0x9448287090a7a 0x844b1800d0b4a 0x9601d8035001e) (w 0x14242c0803d0321 0x19c2bf8bd51a06 0x168426d85f10436 0x64c19980870022)))))) (q (q (q (q (q (w 0x944ae8021001a 0x25c2010c0351272 0x944ae802100e6 0xd449c803b0666) (w 0x8601a89390182 0x224026844d0ba9 0x13d40ae8ec2804b 0x1060078021007b)) (q (w 0x3b343868629036d 0x16e1e7812902ce 0x942e88aff04b9 0x81a012c76b1b4a) (w 0x9431c863706f2 0x1bc0f5882109b2 0xccc78183cf110a 0xc7c094807502ba))) (q (q (w 0x25c42d085f100ce 0x1044a384f50d7e 0x3c0108eff12ba 0x9600880350076) (w 0x251c01286d31209 0xb22012c0350082 0x1b4c4a340418a7a 0x16c482804100bf)) (q (w 0x257401288650be2 0xec03a80211dfe 0x10601a800d001e 0x9fc2c083850a05) (w 0x1b045aa8937047a 0x574199804112e2 0x8477f895d09ea 0x9401a803b001e)))) (q (q (q (w 0x42c0a3400f8022 0x1340c840218022 0x96328827d0cc6 0x9f40468243092d) (w 0xee008824f06a6 0x1144103808b00b9 0xa5410882550162 0x153c18f81bb0306)) (q (w 0x106008814f03d6 0xe419483050049 0x4f2012c0110d66 0xe2c4b8835502f2) (w 0x19040108939083e 0x23bc02a89050216 0x1360088035001e 0x84026851703bd))) (q (q (w 0x3c477810b0c82 0x1360088035108a 0x177c49283290075 0x1acc1a9839f0072) (w 0xd400788ef0616 0x15c19d405b8022 0x14cc0fc83910e32 0xf540eb83430a72)) (q (w 0x142c03540578ada 0x19e00680351272 0x1c4437f801d0dd1 0x7e4067811f038a) (w 0x13c3b887730ad6 0x1ec4078852d0372 0x2bc139404f899a 0x2f40e781b309a2))))) (q (q (q (q (w 0x3ab2034c011063e 0xd3c01f82cf0352 0x1a458689250112 0x13c41081d50152) (w 0xcac14a838b0c7a 0x248c4b1800d0dd6 0x142c4a3805b02ba 0xc2c0e883ef009a)) (q (w 0x3c01a88ef063e 0x3c24071403f8022 0x26dc1b181651866 0x1cf43c587bb0ee6) (w 0xd3c119826d0e7e 0xfc1048229161a 0x179403a892312c6 0x134005895d00b6))) (q (q (w 0xfbc006850b128e 0x23bc18f830b03a2 0xfe008800f006a 0x12ac1c084cd1475) (w 0xdbc01788210872 0xfc442815300a2 0xc2c18f81d107de 0x16c2f2807502ba)) (q (w 0x13426d800b12ba 0x23bc2858947080a 0x440068035001e 0x61449584e8807f) (w 0x12ac1b98bf30ab6 0x101418583ef0782 0xde0088155006e 0x135c51d849d1129)))) (q (q (q (w 0xab402484c709a2 0x258c0aa80370602 0x208443280751246 0x1efc1d640378a5a) (w 0x1c5c06e82dd0093 0xdcc08b8a1714fe 0x1a441f783c1069e 0x13e00884050616)) (q (w 0x71c3b1846f1e25 0x29ec2ad85090586 0x44185834f0786 0x14143268c5880a3) (w 0xcfc21a822703e2 0x18741808051161a 0xfd401b825f009e 0x179449189630d22))) (q (q (w 0x208426d800b12ba 0x21941ce853d0a5a 0x8044a3805b001a 0x23bc285803f0386) (w 0x1340ae800f006a 0x12201bc011080a 0x1c5c06e83d1078e 0x14f41ce81690472)) (q (w 0xc2c01b832a8093 0xfc432804901ca 0x3c477850b128e 0x248c026805b00ea) (w 0x44006803512c6 0xd8c0b282e0806f 0x1e2c3dd8693136e 0x9b439c873f0fe6))))))) (q (q (q (q (q (q (w 0xfbc586834f0466 0x8241128229162e 0xc2c49185a5006e 0x257402d85e500ea) (w 0x14f41ce804d0016 0x251c006803f10ca 0xd400788ef0a16 0xbc61140378022)) (q (w 0x160412f8b3f0516 0x1d9c1b784ab08aa 0x34348815307ee 0x1340ae830b0016) (w 0x3c01a88ef0a16 0x2c34313402f8022 0x12401b80e50bbe 0xfc432802f110a))) (q (q (w 0x258c006806712e2 0x16c03a830b1246 0x13449c850b128e 0x3c01a88ef080a) (w 0x177c586402f8022 0x24141a880311176 0x23bc1858939005e 0xbe008800f006a)) (q (w 0xc6017803d0099 0xc2c020810d1249 0x440f5879b0a9e 0x4dc1508678806f) (w 0x24c0f5854f1a56 0xdc1bc8c0f0022 0x74404983ed0aee 0x2c4ae830b063e)))) (q (q (q (w 0x13d402d807502ba 0x3c477804d005e 0x4401a8031128e 0xf60c68894806f) (w 0x179417280990ef9 0x7742bd803c807f 0x1a4a01ec57703ea 0x133c3f9853f0912)) (q (w 0x2afc38785710ade 0xa52020c167130e 0x22201ec3ed007a 0x32c2a182a11a96) (w 0x3c4c15680a7015a 0xf411283010656 0x23bc18580931e4e 0x1340ae800f006a))) (q (q (w 0xf600881f509b2 0x32bc13d842b11ed 0x282c3c486e51bda 0x1c4c1e48c4f1322) (w 0x8e46298e330e1a 0x49c01e80e502d2 0x20840208117023a 0xdc432839d007e)) (q (w 0x342d289dd110a 0x179403a892312c6 0xbc21f804d00b6 0x3c477800b12ba) (w 0x4401a8031128e 0xd4018894700ee 0xf8400a81848063 0x67c14880a500c2))))) (q (q (q (q (w 0x179403a853d0aca 0x258c006805f087e 0xbc026805b1246 0x126c432800b12ba) (w 0xd44778031120a 0x221200ac011001e 0x25c41c18e130106 0x24141a885df002a)) (q (w 0x16c03a802f0062 0x23bc005895d0616 0x440268035001e 0x14f421f8ae28017) (w 0x566ba800a801f 0x1794022860b0369 0xc6286800a805f 0x16c4186865706f9))) (q (q (w 0x8e407283b50572 0x2e6456d8c610946 0x1db43ba89950f76 0x24f41e78c4d0812) (w 0x64400689350d76 0x1c01c83190cc6 0xe2c00886b30016 0x1acc003831901ea)) (q (w 0x145449788e301c2 0x4400a80310016 0xde35d800a806b 0x24bc01a802f127a) (w 0xc447189330a2a 0x2c002800d0b4a 0x1b3c47c4015802a 0x5600a800b0062)))) (q (q (q (w 0xc3c1b582eb06f9 0xe2c1e7809c805f 0x1c18c86b301ea 0x77c28c8005107e) (w 0x44005851509ea 0x146400a8831149a 0xbbc1be40318016 0xd6008837906c2)) (q (w 0xb6c1838ab10461 0xd443483f5034e 0x3434886bb1296 0x101428a80f5000a) (w 0x198c35980390322 0x4400580070632 0xe2c00a826b007b 0xc6435980f50062))) (q (q (w 0xc6008800b000e 0x159403e803510a5 0x23a4472803d087e 0x198c28a81910062) (w 0x1c18c803901ea 0x1400a800d0d66 0x77a018c0110016 0xf627a883f1bbe)) (q (w 0xf201fceff1281 0x2c00285190a2a 0xfa01ec031002a 0xf3c01e8d130a2a) (w 0xc400a800b000a 0x2c28c8a4d007b 0x1401b80b2807f 0xfc01e80310016)))))) (q (q (q (q (q (w 0x14644184037802a 0x276201ec00b006e 0x1d4419d8c4d0446 0x261c316879108da) (w 0x196c0cf8291014a 0x179421f80750aca 0x23ac0708525007f 0x34051800511d2)) (q (w 0x2c01b8031002a 0x944194031807a 0x440058519000e 0x9b40118462806f) (w 0x8e3c2873700da 0x11b46f680f30f41 0x1ba40fc85930996 0x379431587b50046))) (q (q (w 0x8ec21f85650cb6 0x8e09681330bca 0x8c04786bd1e09 0x384006803714e6) (w 0xc425a8091002a 0x1e7c42a40238016 0x3d42b280351d62 0xe433189090322)) (q (w 0x1acc00380250d76 0x8c0948031001a 0x4400585fd002a 0x3bfc36788fe804b) (w 0xc40058005004a 0x2a011c0150046 0x23ea012c4f500fe 0x198c28a8191005e)))) (q (q (q (w 0x1c18c803901ea 0xbe008800b0d66 0xbc00a8eff0049 0x8c04b80310046) (w 0x237200ac00b000a 0xc400a800b0d9e 0x1e6c04a8626802b 0x15c4138829063e)) (q (w 0x10fc2b2819f00fa 0x35d4420883f1092 0x1464002800d063a 0x1aec367830b0bbe) (w 0x4400a800b05fa 0xe401d81908047 0xc2c2ef86b3073e 0x96008800b05fa))) (q (q (w 0x15c313814910f1 0xe9c4858193063e 0x21e2017c0110666 0xe8c01583430ca6) (w 0x1d40cf802f10b6 0x242c1d3893d1266 0xfa015c0110666 0x17942b280d701d2)) (q (w 0x21c41fa801e805f 0x22241b8837b0a26 0x1a44534802f00ca 0x143401280230056) (w 0x177c36786bb0bfa 0x1400a82fd0616 0xbe008800d0016 0xeac313801f10fd))))) (q (q (q (q (w 0x258409781170246 0x34011802b005e 0x1b3c18585df000a 0x9417e850d0d76) (w 0x4400a800b0bfa 0x6441f68490803f 0x21cc42a879b0932 0x23fc4848a69001e)) (q (w 0x9400f88f904a6 0x17f436786bb0a1a 0x177c28c8005001a 0x2c00a82fd0616) (w 0xc64012400d8022 0x641f6400f8016 0x21ec70482af0c4e 0x250403a843f13ba))) (q (q (w 0x14344a5892f03be 0x17f436786bb0a2a 0xbf418585df000a 0x3400a800f0016) (w 0x5dc786400b8022 0xae2006c7770f76 0x44162400f8022 0x66008832a802b)) (q (w 0xc7a00fc0110659 0x4407f40238022 0xae0088112804b 0xc32017c0110615) (w 0x441b340318022 0xde00889ec806b 0xe8201cc0110735 0x441d2403b8022)))) (q (q (q (w 0x10600883b8807b 0xa22022c01108b1 0x4400140498022 0x1360088c2e8007) (w 0x122a027c0110b8d 0x441c340518022 0x16e008851280af 0x170a02fc0110be9)) (q (w 0x4432940618022 0x19e00886a280cb 0x189a034c0110d59 0x44368406b8022) (w 0x1be008817280db 0x41a039c0110dc5 0x4431240778022 0x1fe008810a80f7))) (q (q (w 0xbf2040c01106a9 0x4400340838022 0x1560088054800f 0x9a042c0110661) (w 0x440ad40278022 0x226008821c810f 0x107a045c01106a5 0x4408a408d8022)) (q (w 0x2460088102811f 0x432049c011017d 0x2ab44b740118022 0x31426880ec812b) (w 0x2665dc85c4812f 0x26e47e866f1209 0x264005850f07cd 0x19b45e840998016)))))))) (q (q (w 0x10545d3409d8016 0x27e0058ee90016 0x66477880630005 0x11dc1d8801702c6) (w 0x32043b6870d12ea 0x23bc44281210ada 0x2372001c0e1013e 0x355404c80030342)) (w 0x38016 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,74961665822243225328410710),(2,2040039),(3,16711622696),(4,14631420108),(5,229),(6,71953166740047348279202431618861309981),(7,101167016476820),(8,8117414167029421940869),(10,103366442500244),(12,103366039732372),(13,188579062997086),(14,84634842762101855451463685),(15,103366442385556),(16,139652406632601),(17,1286293),(18,1220755),(19,6752219967892903673881),(21,1220741),(23,1499315),(24,1532083),(26,16980091037),(27,136349710721144),(28,101167016550548),(29,76169411045734638318485652),(30,16980091054),(31,21104029996760417688566825223704616985),(32,118208171581587),(34,8412706204990915739805),(35,16979533911),(36,37480611392548597035008028),(37,136354474942489),(38,2435096331165020241924),(39,1026874047126118425),(40,101167016558749),(41,262474118076930293647676858391),(42,1581209),(43,103366442500229),(44,84121834545192),(45,136901479923869),(47,1144015472704012436),(48,100617059246230),(50,10331005444224769531912),(51,103366442500249),(52,12617973907),(53,864792295807041684),(54,10000318488),(55,139102650925213),(57,12282265753),(59,16912449560),(60,79723788034088),(61,16980050077),(62,4612122919274128392221),(63,1253525),(64,12416639129),(65,16711622839),(66,12416393256),(67,896319691886461062),(68,11074052136),(69,12416639016),(70,12617965721),(71,1044936280230658088),(72,118209782013992),(73,100615582687272),(74,138546787582048),(75,8043573129395905331336),(76,16643702808),(77,136354744238144),(78,2031741),(99,1062190941012775663368541511700),(109,6789117975588439728263),(112,1491011),(123,139105000063133),(136,103372308125947652242915350),(149,5030510527697029477226265910714449),(156,824242854582845560),(171,119996218070701036592578564),(172,9335079406134445023319),(175,1008874494372872279),(183,963875881696043072),(184,314473343895708086082403016729),(187,122416726315824528765763613),(199,8523413693776159121509),(200,9798992004),(203,16912424984),(215,1026889992394014806),(220,2398346968101550211089),(230,1720444883825246273),(258,614084151809489360194503909385),(265,1720444882952609847),(278,1026915284114505769),(292,100617059360808),(294,127005338427432),(295,100616522227752),(315,38387453493357689371549721),(321,8560118009300832550952),(323,572013784035090494),(330,12483674284),(339,136354744418390),(340,307041169708493860410606764060),(380,980554901272097694701622673437),(383,16712015912),(385,136349643104280),(387,11879456808),(398,548888),(417,572010483352567839),(418,1400689310483095607),(438,15638257704),(443,5030582340307975839528556824346649),(477,194072325898302),(479,125357211492416),(500,31133566534276586880155679),(508,15301812311),(511,4095636594410358448172),(512,1044962122310688903),(521,21103644608692608973194863281422131204),(537,25233924199),(539,125358017388676),(566,15053020595190753755202),(586,1139535514053419196),(596,1040432680737505320),(626,1139536064412590180),(659,38387195238940657437827097),(667,163422896224259110650868023305),(724,8523364151436311257238),(805,4464580493529835577361),(833,125354527105048),(843,17282053273581863058021668549722177561),(889,3547447),(891,3837283092686849622024),(896,3547409),(904,3449113),(907,3547417),(915,3547423),(931,1783483730447679532),(939,11252991316006586122306),(955,3547457),(963,3449161),(971,572004985794191385),(981,1396185707164606511),(989,3514721),(1021,1026906485068472348),(1096,968389378672681031),(1097,1396149423549374502),(1160,69824827285535),(1186,4095636594410358423596),(1226,3383607),(1233,1071984270166614182),(1234,4685909891719199383577),(1237,188574767759422),(1239,3383679),(1249,3137889),(1250,4685968444013859700798),(1257,29319919473864323361112112),(1258,67962582286406772106685809587392741382),(1261,1720444882952658999),(1272,126459139006569),(1292,125354527137816),(1322,1139531116677685405),(1323,4685864843627626569753),(1324,1441221704109449264),(1328,572010484359241759),(1332,3800466176179530096665),(1362,3837359667078345818120),(1369,139654687867004),(1394,117661570228358),(1396,122414069709916001290829830),(1407,7674633752569565028488),(1411,963857191877664901),(1414,9150553435095270719608),(1423,8523251547150365376687),(1430,571992890830938134),(1455,125354795540508),(1457,16913301625),(1469,14647012062339038109700),(1475,140204376555640),(1484,1396149973036507155),(1491,125356540370998),(1512,136354743689336),(1513,138555109965944),(1515,210015244132399),(1527,1396146124343336982),(1560,108312969494662),(1562,12101532540045589946385),(1566,1720444883154100286),(1574,572008834085142588),(1600,1860056469454905366),(1602,4685864843627626627097),(1611,8523224525002509770911),(1614,136903559970902),(1631,193520556818449),(1640,120960977502356),(1648,1720444884026351671),(1655,33249297426092078395867158),(1663,1950128462002315286),(1665,8523395679382683246727),(1697,470472832268456805746699124823),(1706,136354744500320),(1707,1720444884026400823),(1716,11806335077677747380245),(1720,193520556818509),(1724,252559716987521837668862312452),(1727,1134986279256858705),(1778,227056064118871),(1830,53198602834803988945272968),(1846,274853518764904977228000968708),(1861,136354475475031),(1874,572010485164728342),(1879,14905446628856040898589),(1900,1540300897656692758),(1903,3800466180030907883537),(1905,154488296685655),(1908,125354929758238),(1927,193520556679197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2712816 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x206200bc00b16c5 0x18e337800b0c96 0x17546818c31010d 0x18c2ec89f11346) (w 0x3384119855b0c52 0xa6c02488930426 0x29642048bd7039a 0x1f843bb86f3135e)) (q (w 0x109c1e784db0fd6 0x100402e40638016 0x6440508495089e 0x16a4009801d0012) (w 0x45c09282331af2 0x1c0467f8b99066e 0x17641e786f30e2e 0x6200ec2df0cfa))) (q (q (w 0x173c68186671862 0x355c21c855b0c52 0x1efc4008461197e 0x133421384db0f1a) (w 0x1ddc00e8a5880bb 0x10cc266807100ba 0x19f440c85d913e2 0x1140f380630cde)) (q (w 0x155401a8a5500de 0x13c0c980230082 0x76005869109b6 0x26bc0e6817116bd) (w 0x18e005867d0fc2 0x1eac19b80530671 0x30f41ff4053879e 0x14c37983451002)))) (q (q (q (w 0x2964204829b071e 0x2c337894f079e 0x3ac0218e6c80a7 0x2e6419b83391aae) (w 0x1dd44ca89af018e 0x19bc4a780530eda 0x18c4f887fb0b72 0x13c1e78017003a)) (q (w 0x2c0708ba70016 0x10e0058bd0803b 0x5a421b80130099 0xaa409287170906) (w 0x15a455286f70f1a 0xddc2668c350abe 0x81421381e71042 0x155452a806f008a))) (q (q (w 0x25bc4b184db0326 0x45bd404d8016 0x14dc3a38ae902ce 0x1c5c5cc8bd71d5e) (w 0xe3c52c829b0de6 0x3aba000c3cf0812 0x1efc029c17717ae 0xf3c2048a590002)) (q (w 0x16542098bee80c7 0x3c3c0758d691d5e 0x1c63dd80c702ee 0x18c40087ff0de6) (w 0x10c4b1804d10ca 0xf3c204838b14b2 0x64424a818e809b 0x35e42d480130012))))) (q (q (q (q (w 0x2e644498117024a 0x12402e86f319fe 0x8140f3882105be 0x155452a806f008a) (w 0x136c0c980230082 0xe2c14d896f12c6 0x254c2ee895d0bb2 0x1ffa004c00b079e)) (q (w 0x2964379800100e2 0x14a000c3cf0812 0x219400087bf1002 0x2964204804d0012) (w 0x602183cf12c6 0x3c3c075815705f1 0x1182004c7bb018e 0x45c2668cbf1122))) (q (q (w 0x109c0f381671042 0x29540378045040a 0x244328555006a 0x1e1c38887bb1732) (w 0x1db43b88775132a 0xf3c021896f0002 0x136c00e88ef12c6 0xc04c804f01c2)) (q (w 0x600582a70016 0x26a001c5550089 0xa000c00b0002 0x3552001c00b006a) (w 0x1a0a000c00b0002 0x2600586a10042 0x4e03480570321 0x4c1c583431dd1)))) (q (q (q (w 0x24027808b0122 0x642009c00b005e 0x1ac00ec0250056 0x24027808b0122) (w 0x26009800b02a6 0x3e0158089001d 0x2c340c8802500d5 0x13c0458091001e)) (q (w 0xbc0048021108a 0xa9c00586a10002 0x53403540098016 0x2440078191004a) (w 0x3552007c02f0116 0x20ca004c00b0012 0x23e4010800f009e 0x1a84000800911f6))) (q (q (w 0x2c1df40018016 0x103405c81668013 0xeec3b6870d0b2e 0x84a007c3cf1902) (w 0x7a009c5971386 0x1a403681910112 0x43648016803f 0x5c0058bd2802f)) (q (w 0x1434000c0010d92 0x24c43398c9c802f 0x600080170016 0x2c4a98047032d) (w 0x860428302802f 0x904236872713a9 0x13343d28cef0582 0x10fc2ee83e9050e)))))) (q (q (q (q (q (w 0x14d429d8a610222 0xccc070856509ea 0x24141e7886512c6 0x3a9400088850262) (w 0x1ec00b88850262 0x9600080470042 0x36c57f803d003d 0x131c410815903da)) (q (w 0x37943da8597197e 0x159403f8047004a 0x211400580010042 0x19cc0008077008e) (w 0x5ba012c001002e 0x149c47e89050ce6 0x2c00084f5004a 0xa540188066804b))) (q (q (w 0xdb4254808f007a 0x25142508ae48057 0x93431c82e30baa 0x4c4e289d3056a) (w 0x7c266838b007a 0xac0ac80591042 0x24144ae83cf06da 0x942b284f5008e)) (q (w 0x211400580010042 0x19cc0008077008e 0x5ba009c001002e 0x1d5a00bc4f5134a) (w 0xb9c6b88ed9094e 0xaf41dd89ab0b2e 0xf3c596800f0536 0x258c4828c8504ee)))) (q (q (q (w 0x4a419980e10aca 0x3c3368016801f 0x1da007c0010026 0x18401e4013808e) (w 0x23bc049808d0272 0x403b8013108a 0x4025809d001e 0x4e3618076801f)) (q (w 0x149c4af4017801e 0x400b86c3120e 0x9a00bc00f000a 0xbc02883f30f2e) (w 0x93c03c8282803f 0xc1c00f803b003a 0x17746a186971afe 0x23c4493895f005e))) (q (q (w 0x142b2890712aa 0x1b0c00582ff000e 0x3c00b80130002 0x7628c8a18802f) (w 0x7e00b800f0016 0x400f89a5077d 0xd1a00fc00b002e 0x45c12484ff0036)) (q (w 0xbc02f843f00a2 0x8c350894d11ce 0x142b286730016 0x10fc03e4007800e) (w 0x19cc005894d10be 0x142b280070037 0x7c00b800f0002 0x44310822c800f))))) (q (q (q (q (w 0x198433480f70032 0x2c01a85550006 0x343ff400383ca 0xc43289db1002) (w 0x258c2b28911110a 0xe0008047006e 0x334404b82d31a85 0x1a6c17a8081005e)) (q (w 0xf44a98edf1042 0x360058047011a 0x22140b6812b14c1 0x257464b8061163e) (w 0xcc0168029001a 0x1cc01c803d045a 0x23bc0178081011a 0x241442280370006))) (q (q (w 0x159418e8077008e 0xe0058001000e 0x274001804b0001 0x2006c0130007) (w 0x3b8c032400f94ae 0x29a40418075004e 0x142b2895f11e2 0x4006800f0d86)) (q (w 0x241a006c003000e 0x36001800d0d86 0x2c006801d0005 0x23ac01f88e8801f) (w 0x6a008c9a501c2 0x204401f40138aca 0xb3c726881d1036 0x6e41e18347058e)))) (q (q (q (w 0x3134583802d0052 0x17c1c5822d022e 0x16c02880150072 0xbc04180130046) (w 0x1a84007815d0022 0x1c000856509ea 0x2c0068003000a 0x3a2a001c00d0012)) (q (w 0x1b3c000800300aa 0x13944aa40038006 0x251a002c00b12a6 0x2524000815f0d86) (w 0xc49f86730006 0x24c428580018016 0x145400240038016 0x19b4000800309ea))) (q (q (w 0x254c28a80008007 0x19bc001c00b0006 0xe3398002800b 0x42c786c70129) (w 0x6ba000c0050006 0x4005895307f2 0x25c2002c66f0007 0x19cc0008005170e)) (w 0x455980038006 0x2c00089570ce6 0x30d76 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h16 h28 h36 h44 h56 h58 h59 h64 h81 h106 h108 h120 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2712816 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,Z826,Z1604,Z2688⟩,⟨⟨Z181,Z3975,Z181,Z181⟩,Z1039,(R u101 (R Z1904 u69 69) 101),(R u128 (R u108 Z3097 108) 128)⟩,⟨⟨Z496,Z4073,Z496,Z496⟩,(R u120 Z1224 120),(R (R Z2196 u41 41) u59 59),Z3399⟩,⟨Z645,(R u85 Z1487 85),Z2424,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3915,(R u1 Z44 1),(R u1 Z44 1)⟩,Z925,(R u101 (R u65 Z1698 65) 101),(R u120 Z2794 120)⟩,⟨⟨Z300,Z4011,Z300,Z300⟩,(R u21 Z1081 21),Z1958,Z3211⟩,⟨⟨Z518,Z4094,Z518,Z518⟩,Z1322,(R u37 Z2285 37),Z3458⟩,⟨(R Z694 u16 16),Z1527,(R u121 Z2516 121),Z3721⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3934,(R u1 Z99 1),(R u1 Z99 1)⟩,Z956,(R u36 Z1774 36),Z2849⟩,⟨⟨Z400,Z4033,Z400,Z400⟩,(R u21 Z1142 21),(R u101 Z1998 101),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z545,Z4134,Z545,Z545⟩,Z1375,(R Z2354 u42 42),Z3515⟩,⟨Z723,Z1550,(R (R Z2615 u49 49) u59 59),Z3784⟩⟩,⟨⟨⟨Z149,Z3954,Z149,Z149⟩,(R Z988 u81 81),(R (R u36 Z1840 36) u44 44),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z449 65),Z4052,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1193,(R u121 Z2102 121),Z3322⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4153,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1431,Z2386,Z3572⟩,⟨Z775,Z1580,(R u36 Z2655 36),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z191 u100 100),Z3980,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1908 37),(R u121 Z3143 121)⟩,⟨⟨(R u106 Z500 106),Z4078,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u120 Z1228 120),(R Z2222 u123 123),Z3427⟩,⟨Z651,Z1496,Z2428,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3919,(R u65 Z64 65),(R u65 Z64 65)⟩,Z929,(R u36 Z1724 36),Z2806⟩,⟨⟨Z332,Z4018,Z332,Z332⟩,(R u85 Z1108 85),(R u37 Z1962 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z522,Z4100,Z522,Z522⟩,(R Z1336 u122 122),(R u101 Z2317 101),Z3488⟩,⟨Z700,Z1536,Z2577,Z3742⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3939,(R u65 Z115 65),(R u65 Z115 65)⟩,Z967,Z1808,Z2858⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,(R u85 Z1157 85),(R u36 Z2016 36),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z550,Z4139,Z550,Z550⟩,(R Z1390 u123 123),Z2365,Z3522⟩,⟨(R Z747 u16 16),Z1557,Z2630,Z3800⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,(R Z1010 u28 28),(R u37 Z1873 37),(R u121 Z2944 121)⟩,⟨⟨Z462,Z4058,Z462,Z462⟩,(R Z1206 u56 56),(R u108 (R u106 Z2147 106) 108),Z3327⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4159,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1435,Z2390,Z3602⟩,⟨Z806,Z1586,Z2662,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3904,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z898,Z1635,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z284,Z3987,Z284,Z284⟩,(R u85 Z1068 85),(R u101 Z1932 101),Z3158⟩,⟨⟨(R u106 Z504 106),Z4086,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u121 Z1274 121),(R u108 Z2255 108),Z3434⟩,⟨(R Z670 u69 69),Z1504,Z2437,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3924,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z934 u81 81),(R u106 Z1755 106),(R Z2829 u56 56)⟩,⟨⟨Z343,Z4024,Z343,Z343⟩,(R u85 Z1112 85),(R u37 Z1972 37),(R Z3263 u123 123)⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,(R Z1340 u122 122),Z2329,Z3501⟩,⟨Z708,Z1540,(R Z2589 u122 122),Z3752⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3944,(R u65 Z125 65),(R u65 Z125 65)⟩,Z971,(R Z1812 u100 100),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u1 Z411 1),Z4043,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1168 85),(R u120 Z2047 120),(R u128 Z3309 128)⟩,⟨⟨Z556,Z4143,Z556,Z556⟩,Z1421,(R u106 Z2372 106),Z3546⟩,⟨Z764,Z1561,(R Z2642 u123 123),Z3820⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3965,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1015 u28 28),(R u101 Z1890 101),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨(R Z481 u42 42),Z4063,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1216,(R u106 Z2161 106),Z3337⟩,⟨⟨(R u108 Z601 108),Z4166,(R u108 Z601 108),(R u108 Z601 108)⟩,Z1446,Z2399,Z3616⟩,⟨Z810,Z1595,(R u120 Z2674 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,Z1659,(R u120 Z2790 120)⟩,⟨⟨Z289,Z3999,Z289,Z289⟩,(R u21 Z1077 21),(R u101 Z1938 101),(R u128 Z3199 128)⟩,⟨⟨Z513,Z4090,Z513,Z513⟩,Z1305,(R u108 (R u106 Z2265 106) 108),Z3449⟩,⟨Z690,Z1514,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3670⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3930,(R u1 Z89 1),(R u1 Z89 1)⟩,Z944,Z1765,(R u120 Z2839 120)⟩,⟨⟨Z372,Z4028,Z372,Z372⟩,(R u21 Z1131 21),(R u101 Z1988 101),(R u128 Z3294 128)⟩,⟨⟨Z541,Z4130,Z541,Z541⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2343,Z3509⟩,⟨Z719,Z1545,Z2594,Z3760⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3948,(R u65 Z129 65),(R u65 Z129 65)⟩,Z981,(R u36 Z1824 36),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u65 Z441 65),Z4048,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1180,(R u120 Z2057 120),Z3318⟩,⟨⟨Z562,Z4148,Z562,Z562⟩,Z1425,Z2379,Z3563⟩,⟨Z771,Z1569,Z2647,Z3825⟩⟩,⟨⟨⟨Z173,Z3971,Z173,Z173⟩,Z1028,(R u101 Z1895 101),(R u58 (R Z2972 u42 42) 58)⟩,⟨⟨(R u106 Z489 106),Z4069,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1220,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3388⟩,⟨Z612,(R u85 Z1475 85),Z2414,Z3620⟩,⟨Z815,Z1599,(R u120 Z2680 120),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3896,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z829,Z1605,(R u120 Z2691 120)⟩,⟨⟨Z184,Z3976,Z184,Z184⟩,Z1040,Z1905,(R u121 Z3132 121)⟩,⟨⟨Z497,Z4074,Z497,Z497⟩,Z1225,(R u108 Z2201 108),Z3412⟩,⟨Z647,(R u85 Z1488 85),Z2425,Z3645⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3916,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,(R u101 (R u65 Z1703 65) 101),Z2797⟩,⟨⟨(R Z323 u5 5),Z4013,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1103 85),(R u37 Z1959 37),Z3231⟩,⟨⟨Z519,Z4097,Z519,Z519⟩,Z1325,(R (R Z2299 u41 41) u61 61),Z3460⟩,⟨(R Z695 u16 16),Z1529,(R Z2537 u81 81),Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3935,(R u1 Z102 1),(R u1 Z102 1)⟩,Z957,(R u36 Z1775 36),Z2850⟩,⟨⟨Z401,Z4034,Z401,Z401⟩,(R u21 Z1143 21),(R u101 Z2000 101),(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,Z1378,(R u106 Z2356 106),Z3517⟩,⟨Z724,Z1553,(R (R Z2616 u49 49) u59 59),Z3787⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3956,(R u36 Z150 36),(R u36 Z150 36)⟩,Z989,(R (R u36 Z1842 36) u44 44),(R u121 Z2941 121)⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,Z1196,(R u121 Z2106 121),Z3323⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4156,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1432,Z2387,Z3575⟩,⟨Z776,Z1582,Z2656,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z894,(R (R Z1630 u16 16) u64 64),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z192 u100 100),Z3981,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1060 85),(R u37 Z1909 37),(R u121 Z3144 121)⟩,⟨⟨(R u106 Z501 106),Z4083,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u121 Z1265 121),(R u108 (R u106 Z2250 106) 108),Z3428⟩,⟨Z657,Z1500,Z2429,Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3920,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z930 u81 81),(R u36 Z1725 36),Z2823⟩,⟨⟨Z334,Z4019,Z334,Z334⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z525,Z4101,Z525,Z525⟩,(R Z1337 u122 122),(R u101 Z2320 101),Z3495⟩,⟨Z701,Z1537,Z2583,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3940,(R u65 Z116 65),(R u65 Z116 65)⟩,Z968,Z1809,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z405,Z4040,Z405,Z405⟩,(R u85 Z1159 85),(R u36 Z2022 36),(R u128 Z3306 128)⟩,⟨⟨Z551,Z4140,Z551,Z551⟩,(R Z1391 u123 123),(R u106 Z2366 106),Z3524⟩,⟨(R Z748 u16 16),Z1558,Z2636,Z3810⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3961,(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1011 u28 28),(R u37 Z1879 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z470,Z4059,Z470,Z470⟩,Z1213,(R u108 (R u106 Z2154 106) 108),Z3328⟩,⟨⟨(R u108 Z595 108),Z4160,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1440,Z2391,Z3613⟩,⟨Z807,Z1587,(R u36 Z2663 36),Z3864⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,Z899,Z1646,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z286,Z3989,Z286,Z286⟩,(R u85 Z1073 85),(R u101 Z1933 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u106 Z505 106),Z4087,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u121 Z1277 121),(R u108 Z2259 108),Z3436⟩,⟨Z671,Z1511,(R (R Z2456 u44 44) u64 64),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3925,(R u65 Z71 65),(R u65 Z71 65)⟩,Z936,(R u106 Z1756 106),(R Z2830 u56 56)⟩,⟨⟨Z346,Z4025,Z346,Z346⟩,Z1128,(R u101 Z1985 101),(R u128 Z3291 128)⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,Z1341,Z2332,Z3505⟩,⟨Z713,Z1542,(R Z2591 u122 122),Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3945,(R u65 Z126 65),(R u65 Z126 65)⟩,Z972,(R Z1813 u100 100),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u1 Z417 1),Z4044,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1169 85),(R u120 Z2051 120),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z557,Z4145,Z557,Z557⟩,Z1422,(R u106 Z2373 106),Z3547⟩,⟨Z765,Z1562,(R Z2644 u123 123),Z3821⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3966,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1016,(R u101 Z1891 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨(R Z484 u42 42),Z4064,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u120 Z1217 120),(R (R u106 Z2168 106) u122 122),Z3339⟩,⟨⟨(R u108 Z609 108),Z4167,(R u108 Z609 108),(R u108 Z609 108)⟩,Z1447,Z2401,Z3617⟩,⟨Z811,Z1596,Z2675,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3911,(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120)⟩,⟨⟨Z291,Z4001,Z291,Z291⟩,(R u21 Z1078 21),(R u101 Z1940 101),(R u128 Z3200 128)⟩,⟨⟨Z515,Z4091,Z515,Z515⟩,(R (R Z1309 u25 25) u28 28),(R u108 (R Z2274 u100 100) 108),Z3451⟩,⟨Z691,Z1515,(R u128 (R u108 Z2467 108) 128),Z3689⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3931,(R u1 Z90 1),(R u1 Z90 1)⟩,Z945,(R u36 Z1770 36),(R u120 Z2840 120)⟩,⟨⟨(R Z374 u16 16),Z4029,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u21 Z1132 21),(R u101 Z1995 101),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z542,Z4131,Z542,Z542⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2344,Z3510⟩,⟨Z720,Z1546,Z2601,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3951,(R u65 Z130 65),(R u65 Z130 65)⟩,Z982,(R u36 Z1825 36),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u65 Z443 65),Z4049,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u121 (R u106 Z2093 106) 121),Z3319⟩,⟨⟨Z564,Z4149,Z564,Z564⟩,Z1428,Z2382,Z3564⟩,⟨Z772,Z1571,Z2649,Z3830⟩⟩,⟨⟨⟨Z175,Z3972,Z175,Z175⟩,Z1036,(R u101 Z1896 101),Z3052⟩,⟨⟨Z491,Z4070,Z491,Z491⟩,(R u120 Z1221 120),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3390⟩,⟨Z618,(R u85 Z1478 85),Z2417,Z3632⟩,⟨Z816,Z1601,Z2682,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3897,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),Z1606,(R Z2697 u100 100)⟩,⟨⟨(R Z189 u100 100),Z3978,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1041,(R u37 Z1906 37),(R u121 Z3137 121)⟩,⟨⟨(R u106 Z498 106),Z4076,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u120 Z1226 120),(R u108 Z2203 108),Z3415⟩,⟨Z648,(R u85 Z1490 85),Z2426,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3917,(R u65 Z62 65),(R u65 Z62 65)⟩,Z927,(R u101 (R u65 Z1704 65) 101),Z2798⟩,⟨⟨(R Z326 u5 5),Z4015,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z520,Z4098,Z520,Z520⟩,Z1328,(R u101 Z2310 101),Z3465⟩,⟨(R Z697 u16 16),Z1532,Z2541,Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3937,(R u1 Z103 1),(R u1 Z103 1)⟩,Z959,Z1785,Z2851⟩,⟨⟨Z402,Z4035,Z402,Z402⟩,(R u21 Z1144 21),Z2009,(R u128 Z3303 128)⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,Z1384,(R u106 Z2361 106),Z3519⟩,⟨Z742,Z1554,(R (R Z2618 u49 49) u59 59),Z3789⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3958,(R u36 Z151 36),(R u36 Z151 36)⟩,Z995,(R (R u36 Z1843 36) u44 44),(R u121 Z2942 121)⟩,⟨⟨Z459,Z4056,Z459,Z459⟩,Z1199,(R u121 Z2109 121),Z3325⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4157,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1433,Z2388,Z3578⟩,⟨Z804,Z1584,(R u36 Z2657 36),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z895,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z193 u100 100),Z3983,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R u121 Z3150 121)⟩,⟨⟨Z502,Z4084,Z502,Z502⟩,(R u121 Z1268 121),(R u108 (R u106 Z2252 106) 108),Z3432⟩,⟨Z660,Z1501,Z2432,Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3922,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z932 u81 81),(R u36 Z1728 36),Z2824⟩,⟨⟨Z335,Z4020,Z335,Z335⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u128 Z3241 128)⟩,⟨⟨Z528,Z4102,Z528,Z528⟩,(R Z1338 u122 122),(R u101 Z2322 101),Z3496⟩,⟨Z705,Z1538,Z2586,Z3747⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3941,(R u65 Z117 65),(R u65 Z117 65)⟩,Z969,Z1810,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z406,Z4041,Z406,Z406⟩,(R u85 Z1166 85),(R u36 Z2029 36),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z554,Z4141,Z554,Z554⟩,(R Z1392 u123 123),(R u106 Z2367 106),Z3525⟩,⟨(R Z749 u16 16),Z1559,Z2639,Z3816⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3963,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1013 u28 28),(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z471,Z4060,Z471,Z471⟩,Z1214,(R u108 (R u106 Z2156 106) 108),Z3333⟩,⟨⟨(R u108 Z598 108),Z4161,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1442,Z2392,Z3614⟩,⟨Z808,Z1591,(R u36 Z2667 36),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3908,(R u1 Z36 1),(R u1 Z36 1)⟩,Z908,(R u128 Z1648 128),Z2753⟩,⟨⟨Z287,Z3990,Z287,Z287⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1936 101),(R u128 Z3188 128)⟩,⟨⟨Z506,Z4088,Z506,Z506⟩,(R u121 Z1280 121),(R u108 (R u106 Z2261 106) 108),Z3437⟩,⟨Z677,Z1512,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3666⟩⟩,⟨⟨⟨Z87,Z3926,Z87,Z87⟩,Z941,(R u106 Z1758 106),(R u120 Z2837 120)⟩,⟨⟨(R Z349 u69 69),Z4026,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1129,(R u101 Z1986 101),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z538,Z4127,Z538,Z538⟩,Z1358,Z2333,Z3506⟩,⟨Z717,Z1543,(R Z2592 u122 122),Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,(R u65 Z127 65),(R u65 Z127 65)⟩,Z979,(R Z1814 u100 100),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u65 Z434 65),Z4045,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),Z2052,(R u128 Z3313 128)⟩,⟨⟨Z558,Z4146,Z558,Z558⟩,Z1423,(R u106 Z2374 106),Z3550⟩,⟨Z766,Z1563,(R Z2645 u123 123),Z3823⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3967,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1017,(R u101 Z1892 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z486,Z4065,Z486,Z486⟩,(R u120 Z1218 120),Z2170,Z3341⟩,⟨(R u108 Z610 108),(R u21 Z1449 21),Z2408,Z3618⟩,⟨Z812,Z1597,Z2677,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3912,(R u1 Z40 1),(R u1 Z40 1)⟩,Z923,(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120)⟩,⟨⟨(R Z297 u69 69),Z4003,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1079 21),(R u101 Z1941 101),Z3204⟩,⟨⟨Z516,Z4092,Z516,Z516⟩,Z1315,Z2276,Z3452⟩,⟨(R Z692 u16 16),Z1516,(R u108 Z2472 108),Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3932,(R u1 Z91 1),(R u1 Z91 1)⟩,Z946,(R u36 Z1771 36),(R u120 Z2841 120)⟩,⟨⟨(R Z375 u16 16),Z4031,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R u128 Z3297 128)⟩,⟨⟨Z543,Z4132,Z543,Z543⟩,(R (R Z1366 u28 28) u59 59),Z2345,Z3512⟩,⟨Z721,Z1547,Z2604,Z3763⟩⟩,⟨⟨⟨Z139,Z3952,Z139,Z139⟩,(R Z983 u81 81),(R u36 Z1837 36),(R u120 Z2908 120)⟩,⟨⟨(R u65 Z446 65),Z4050,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1187,(R u121 (R u106 Z2096 106) 121),Z3320⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,Z1429,Z2383,Z3566⟩,⟨Z773,Z1572,(R u36 Z2650 36),Z3848⟩⟩,⟨⟨⟨Z178,Z3973,Z178,Z178⟩,Z1037,(R u101 Z1898 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u106 Z492 106),Z4071,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1222,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3394⟩,⟨(R Z643 u5 5),(R u85 Z1481 85),Z2420,Z3635⟩,⟨Z817,Z1602,(R u120 Z2684 120),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),(R (R Z1628 u28 28) u64 64),Z2700⟩,⟨⟨(R Z190 u100 100),Z3979,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1044 21),(R u37 Z1907 37),(R u121 Z3138 121)⟩,⟨⟨Z499,Z4077,Z499,Z499⟩,(R u120 Z1227 120),(R u108 Z2205 108),Z3417⟩,⟨Z650,(R u85 Z1493 85),Z2427,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3918,(R u65 Z63 65),(R u65 Z63 65)⟩,Z928,Z1712,Z2804⟩,⟨⟨Z331,Z4017,Z331,Z331⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z521,Z4099,Z521,Z521⟩,Z1331,(R u101 Z2311 101),Z3467⟩,⟨Z698,Z1533,Z2560,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3938,(R u1 Z104 1),(R u1 Z104 1)⟩,Z962,Z1791,Z2852⟩,⟨⟨Z403,Z4036,Z403,Z403⟩,(R u85 Z1156 85),Z2011,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z548,Z4138,Z548,Z548⟩,(R Z1389 u123 123),(R u106 Z2362 106),Z3521⟩,⟨(R Z746 u16 16),Z1556,(R Z2619 u59 59),Z3792⟩⟩,⟨⟨⟨Z152,Z3959,Z152,Z152⟩,Z1008,(R (R u36 Z1844 36) u44 44),(R u121 Z2943 121)⟩,⟨⟨Z460,Z4057,Z460,Z460⟩,(R Z1205 u56 56),(R u108 (R u106 Z2145 106) 108),Z3326⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4158,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1434,Z2389,Z3579⟩,⟨Z805,Z1585,(R u36 Z2661 36),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3903,(R u65 Z32 65),(R u65 Z32 65)⟩,Z896,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z247,Z3985,Z247,Z247⟩,(R u85 Z1066 85),(R u37 Z1911 37),Z3155⟩,⟨⟨(R u106 Z503 106),Z4085,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1271 121),(R u108 (R u106 Z2253 106) 108),Z3433⟩,⟨(R Z669 u69 69),Z1503,Z2435,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3923,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z933 u81 81),(R Z1737 u42 42),Z2826⟩,⟨⟨Z336,Z4021,Z336,Z336⟩,(R u85 Z1111 85),(R u37 Z1971 37),(R u128 Z3246 128)⟩,⟨⟨Z530,Z4124,Z530,Z530⟩,(R Z1339 u122 122),Z2325,Z3500⟩,⟨Z706,Z1539,(R Z2588 u122 122),Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,Z1811,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u1 Z408 1),Z4042,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1167 85),(R Z2035 u56 56),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z555,Z4142,Z555,Z555⟩,(R Z1393 u123 123),(R u106 Z2368 106),Z3545⟩,⟨Z754,Z1560,(R Z2641 u123 123),Z3818⟩⟩,⟨⟨⟨Z158,Z3964,Z158,Z158⟩,(R Z1014 u28 28),(R u101 Z1889 101),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z473,Z4062,Z473,Z473⟩,(R u120 Z1215 120),(R u108 (R u106 Z2158 106) 108),Z3335⟩,⟨⟨(R u108 Z600 108),Z4165,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1445,Z2394,Z3615⟩,⟨Z809,Z1592,(R Z2669 u56 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3909,(R u1 Z37 1),(R u1 Z37 1)⟩,Z920,Z1653,(R Z2776 u56 56)⟩,⟨⟨Z288,Z3997,Z288,Z288⟩,Z1076,(R u101 Z1937 101),(R u128 Z3198 128)⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,Z1288,(R u108 (R u106 Z2262 106) 108),Z3439⟩,⟨Z681,Z1513,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3668⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,Z943,(R Z1761 u100 100),(R u120 Z2838 120)⟩,⟨⟨Z353,Z4027,Z353,Z353⟩,(R u21 Z1130 21),(R u101 Z1987 101),(R u128 Z3293 128)⟩,⟨⟨Z539,Z4128,Z539,Z539⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2339,Z3508⟩,⟨Z718,Z1544,(R Z2593 u122 122),Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3947,(R u65 Z128 65),(R u65 Z128 65)⟩,Z980,(R u36 Z1822 36),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u65 Z437 65),Z4047,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u120 Z2053 120),Z3317⟩,⟨⟨Z560,Z4147,Z560,Z560⟩,Z1424,Z2375,Z3551⟩,⟨Z768,Z1566,(R Z2646 u123 123),Z3824⟩⟩,⟨⟨⟨Z172,Z3968,Z172,Z172⟩,Z1022,(R u101 Z1894 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z488,Z4066,Z488,Z488⟩,Z1219,Z2188,Z3384⟩,⟨(R u108 Z611 108),(R u21 Z1455 21),Z2412,Z3619⟩,⟨Z814,Z1598,(R u120 Z2678 120),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3913,(R u1 Z43 1),(R u1 Z43 1)⟩,Z924,(R u101 (R u65 Z1692 65) 101),(R u120 Z2793 120)⟩,⟨⟨(R Z298 u69 69),Z4006,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1080 21),Z1957,(R Z3209 u122 122)⟩,⟨⟨Z517,Z4093,Z517,Z517⟩,Z1319,(R u37 Z2278 37),Z3454⟩,⟨(R Z693 u16 16),Z1525,(R u128 (R u108 Z2478 108) 128),Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3933,(R u1 Z92 1),(R u1 Z92 1)⟩,Z954,(R u36 Z1773 36),(R u120 Z2842 120)⟩,⟨⟨(R Z379 u16 16),Z4032,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u21 Z1140 21),(R u101 Z1997 101),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z544,Z4133,Z544,Z544⟩,Z1373,Z2349,Z3514⟩,⟨Z722,Z1548,Z2613,Z3764⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R Z985 u81 81),(R (R u36 Z1839 36) u44 44),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z447 65),Z4051,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1190,(R u121 (R u106 Z2100 106) 121),Z3321⟩,⟨⟨Z567,Z4152,Z567,Z567⟩,Z1430,Z2385,Z3569⟩,⟨Z774,Z1573,Z2651,Z3854⟩⟩,⟨⟨⟨Z179,Z3974,Z179,Z179⟩,Z1038,(R u101 Z1901 101),(R u128 (R u108 Z3095 108) 128)⟩,⟨⟨(R u106 Z495 106),Z4072,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u120 Z1223 120),(R (R Z2195 u44 44) u59 59),Z3395⟩,⟨(R Z644 u5 5),(R u85 Z1482 85),Z2421,Z3639⟩,⟨Z820,Z1603,(R u120 Z2686 120),Z3885⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

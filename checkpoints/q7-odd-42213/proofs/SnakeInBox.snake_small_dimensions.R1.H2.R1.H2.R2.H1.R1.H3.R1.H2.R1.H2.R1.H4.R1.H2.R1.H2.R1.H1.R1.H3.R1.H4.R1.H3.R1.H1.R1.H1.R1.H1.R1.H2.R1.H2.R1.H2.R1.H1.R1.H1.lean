import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s1556087 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 6510223439) (lf 141838207991812) (lf 141838207991812)) (node (lf 117108257235077) (lf 14967070879) (lf 117108257235077) (lf 117108257235077)) (node (lf 125906229502117) (lf 9445818464106941382832) (lf 125906229502117) (lf 125906229502117)) (node (lf 12416524441) (lf 3522881) (lf 12416524441) (lf 12416524441))) (node (node (lf 13355901063) (lf 1531274456545656852) (lf 13355901063) (lf 13355901063)) (node (lf 1253401) (lf 1876069) (lf 1253401) (lf 1253401)) (node (lf 8560118009301034107016) (lf 2056379) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 516127) (lf 3539285) (lf 516127) (lf 516127))) (node (node (lf 927837191354310790) (lf 1777877) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 120407194837147) (lf 1908841) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226791) (lf 3326211) (lf 12819226791) (lf 12819226791)) (node (lf 116561924366468) (lf 3252619) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 46731190542357) (lf 123709890977949) (lf 46731190542357) (lf 46731190542357)) (node (lf 88521357631633) (lf 132507057627309) (lf 88521357631633) (lf 88521357631633)) (node (lf 1482805) (lf 3457321) (lf 1482805) (lf 1482805)) (node (lf 14631420108) (lf 116559507521576) (lf 14631420108) (lf 14631420108)))) (node (node (node (lf 9798992004) (lf 6510223377) (lf 9798992004) (lf 9798992004)) (node (lf 117110136283269) (lf 1843297) (lf 117110136283269) (lf 117110136283269)) (node (lf 3154452519) (lf 1859795) (lf 3154452519) (lf 3154452519)) (node (lf 12685107355) (lf 3408201) (lf 12685107355) (lf 12685107355))) (node (node (lf 2751537159) (lf 972894631594852500) (lf 2751537159) (lf 2751537159)) (node (lf 153933305790472) (lf 1062977070778040484) (lf 153933305790472) (lf 153933305790472)) (node (lf 1532079) (lf 16040845503) (lf 1532079) (lf 1532079)) (node (lf 175926021685296) (lf 3440993) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 7674638256168252850312) (lf 14564368537) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 121506840682645) (lf 16175145189) (lf 121506840682645) (lf 121506840682645)) (node (lf 1450033) (lf 3482023) (lf 1450033) (lf 1450033)) (node (lf 1695943) (lf 92368640737296) (lf 1695943) (lf 1695943))) (node (node (lf 46732801187861) (lf 123709890863261) (lf 46732801187861) (lf 46732801187861)) (node (lf 123705863938201) (lf 1957999) (lf 123705863938201) (lf 123705863938201)) (node (lf 169328817643540) (lf 3309867) (lf 169328817643540) (lf 169328817643540)) (node (lf 14027432077) (lf 1376296) (lf 14027432077) (lf 14027432077)))) (node (node (node (lf 13221568645) (lf 1080987069898670284) (lf 13221568645) (lf 13221568645)) (node (lf 2080579607) (lf 193520556802128) (lf 2080579607) (lf 2080579607)) (node (lf 95668787273862) (lf 17248886969) (lf 95668787273862) (lf 95668787273862)) (node (lf 4094124085) (lf 3539273) (lf 4094124085) (lf 4094124085))) (node (node (lf 2751602697) (lf 14161600663) (lf 2751602697) (lf 2751602697)) (node (lf 88520954912905) (lf 16040878279) (lf 88520954912905) (lf 88520954912905)) (node (lf 15906250925) (lf 140753462083774) (lf 15906250925) (lf 15906250925)) (node (lf 21475344432) (lf 3539297) (lf 21475344432) (lf 21475344432))) (node (node (lf 10403111059) (lf 16846151899) (lf 10403111059) (lf 10403111059)) (node (lf 8117414157133615890572) (lf 1908905) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 62125695639569) (lf 3408153) (lf 62125695639569) (lf 62125695639569)) (node (lf 1477237857751449668) (lf 1245208) (lf 1477237857751449668) (lf 1477237857751449668))) (node (node (lf 117108257235091) (lf 1826911) (lf 117108257235091) (lf 117108257235091)) (node (lf 1351717) (lf 1958063) (lf 1351717) (lf 1351717)) (node (lf 846777897163571348) (lf 3506485) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 15906611405) (lf 125359358771296) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 13221798021) (lf 1794259) (lf 13221798021) (lf 13221798021)) (node (lf 10268893319) (lf 9445746397716005191840) (lf 10268893319) (lf 10268893319)) (node (lf 101716705222823) (lf 17181638840) (lf 101716705222823) (lf 101716705222823)) (node (lf 103915996946589) (lf 3342667) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 92918464454789) (lf 118761350283414) (lf 92918464454789) (lf 92918464454789)) (node (lf 7969822190145161576584) (lf 130857454813382) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 15906218125) (lf 17248952545) (lf 15906218125) (lf 15906218125)) (node (lf 125908377247941) (lf 3457393) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 15944596496403) (lf 53332555767885) (lf 15944596496403) (lf 15944596496403)) (node (lf 105014166282391) (lf 1941613) (lf 105014166282391) (lf 105014166282391)) (node (lf 12550840499) (lf 3522841) (lf 12550840499) (lf 12550840499)) (node (lf 1477237857751433224) (lf 92369580261406) (lf 1477237857751433224) (lf 1477237857751433224))) (node (node (lf 86321931657349) (lf 15101321423) (lf 86321931657349) (lf 86321931657349)) (node (lf 125905692598437) (lf 13577312604388730732592) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228177943) (lf 3408193) (lf 4228177943) (lf 4228177943)) (node (lf 14966989007) (lf 1867876) (lf 14966989007) (lf 14966989007))))) (node (node (node (node (lf 1106053) (lf 7583965263) (lf 1106053) (lf 1106053)) (node (lf 117110136316053) (lf 1827023) (lf 117110136316053) (lf 117110136316053)) (node (lf 125906229436549) (lf 2056419) (lf 125906229436549) (lf 125906229436549)) (node (lf 101716906541208) (lf 3547567) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 13356032135) (lf 119311307415701) (lf 13356032135) (lf 13356032135)) (node (lf 13745439023113) (lf 59930162274341) (lf 13745439023113) (lf 13745439023113)) (node (lf 163831125229612) (lf 17249034479) (lf 163831125229612) (lf 163831125229612)) (node (lf 12819325087) (lf 3277149) (lf 12819325087) (lf 12819325087))) (node (node (lf 6493974569610265067656) (lf 14564368537) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 837756402579759250) (lf 7584161893) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11745419407) (lf 3350935) (lf 11745419407) (lf 11745419407)) (node (lf 125358017388676) (lf 3449251) (lf 125358017388676) (lf 125358017388676))) (node (node (lf 29138736029701) (lf 121510733455517) (lf 29138736029701) (lf 29138736029701)) (node (lf 123705863954589) (lf 130307497500845) (lf 123705863954589) (lf 123705863954589)) (node (lf 33538661720085) (lf 3506473) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432133) (lf 123156577386536) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 1089541) (lf 7583965201) (lf 1089541) (lf 1089541)) (node (lf 7822122132367603810436) (lf 1585320401457348688) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2751782919) (lf 1859763) (lf 2751782919) (lf 2751782919)) (node (lf 12819325083) (lf 3424585) (lf 12819325083) (lf 12819325083))) (node (node (lf 1677795333) (lf 990910679573102740) (lf 1677795333) (lf 1677795333)) (node (lf 153933305774088) (lf 1044961022799544484) (lf 153933305774088) (lf 153933305774088)) (node (lf 12483674284) (lf 140754267521246) (lf 12483674284) (lf 12483674284)) (node (lf 175926021685296) (lf 3473761) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 7674638256168252833928) (lf 15101272217) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 121508719763613) (lf 1908965) (lf 121508719763613) (lf 121508719763613)) (node (lf 7583703087) (lf 3514795) (lf 7583703087) (lf 7583703087)) (node (lf 1630343) (lf 123154966773776) (lf 1630343) (lf 1630343))) (node (node (lf 46732801122309) (lf 121510330736797) (lf 46732801122309) (lf 46732801122309)) (node (lf 123705863938193) (lf 1974511) (lf 123705863938193) (lf 123705863938193)) (node (lf 169328347742228) (lf 3375413) (lf 169328347742228) (lf 169328347742228)) (node (lf 14832738501) (lf 1474612) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 13221601413) (lf 1080978823360118928) (lf 13221601413) (lf 13221601413)) (node (lf 1677910023) (lf 123710025212113) (lf 1677910023) (lf 1677910023)) (node (lf 10920940892388331929608) (lf 17248755897) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 4094074925) (lf 3244363) (lf 4094074925) (lf 4094074925))) (node (node (lf 2751668233) (lf 14966907031) (lf 2751668233) (lf 2751668233)) (node (lf 7969714099905612644488) (lf 16040878247) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12684992677) (lf 137454927200446) (lf 12684992677) (lf 12684992677)) (node (lf 21475328048) (lf 3309933) (lf 21475328048) (lf 21475328048))) (node (node (lf 12013723795) (lf 9224371956933029675162) (lf 12013723795) (lf 12013723795)) (node (lf 1302559) (lf 16175145189) (lf 1302559) (lf 1302559)) (node (lf 7583703057) (lf 3424537) (lf 7583703057) (lf 7583703057)) (node (lf 1477224662940811272) (lf 92369446043676) (lf 1477224662940811272) (lf 1477224662940811272))) (node (node (lf 99516339626131) (lf 53332689936415) (lf 99516339626131) (lf 99516339626131)) (node (lf 55528894308389) (lf 13577312605488510992464) (lf 55528894308389) (lf 55528894308389)) (node (lf 828761849185206420) (lf 3522869) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15906480269) (lf 131956428636256) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 10134560903) (lf 1728659) (lf 10134560903) (lf 10134560903)) (node (lf 10671546515) (lf 9445746397715736690848) (lf 10671546515) (lf 10671546515)) (node (lf 101716168335497) (lf 15571026104) (lf 101716168335497) (lf 101716168335497)) (node (lf 103916332482716) (lf 3391829) (lf 103916332482716) (lf 103916332482716))) (node (node (lf 86321394720901) (lf 122060287819926) (lf 86321394720901) (lf 86321394720901)) (node (lf 7969822190145161560200) (lf 130857454813350) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11879702695) (lf 3227907) (lf 11879702695) (lf 11879702695)) (node (lf 117111747289221) (lf 3482023) (lf 117111747289221) (lf 117111747289221))) (node (node (lf 46730922074131) (lf 53332555767837) (lf 46730922074131) (lf 46730922074131)) (node (lf 105014032031887) (lf 62129722662957) (lf 105014032031887) (lf 105014032031887)) (node (lf 12148170899) (lf 3440925) (lf 12148170899) (lf 12148170899)) (node (lf 181425459019852) (lf 123155906297886) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 99516339658901) (lf 1843423) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517145063557) (lf 141303419363565) (lf 99517145063557) (lf 99517145063557)) (node (lf 170428463366166) (lf 3440961) (lf 170428463366166) (lf 170428463366166)) (node (lf 16040730831) (lf 1966192) (lf 16040730831) (lf 16040730831))))) (node (node (node (node (lf 1204357) (lf 62128917192781) (lf 1204357) (lf 1204357)) (node (lf 99516339626117) (lf 14966972575) (lf 99516339626117) (lf 99516339626117)) (node (lf 1026915284316102788) (lf 2056403) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1531963) (lf 3227975) (lf 1531963) (lf 1531963))) (node (node (lf 1122313) (lf 990910679573217476) (lf 1122313) (lf 1122313)) (node (lf 153933305790484) (lf 128108474179749) (lf 153933305790484) (lf 153933305790484)) (node (lf 1433773) (lf 17248936159) (lf 1433773) (lf 1433773)) (node (lf 12819226783) (lf 3318163) (lf 12819226783) (lf 12819226783))) (node (node (lf 7674566190327676371080) (lf 1843417) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 10478164998020038606868) (lf 7047258153) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16040452263) (lf 3416479) (lf 16040452263) (lf 16040452263)) (node (lf 1630279) (lf 3416479) (lf 1630279) (lf 1630279))) (node (node (lf 46730922074117) (lf 123709890928845) (lf 46730922074117) (lf 46730922074117)) (node (lf 123705863954585) (lf 131957301805228) (lf 123705863954585) (lf 123705863954585)) (node (lf 1387141674136010772) (lf 3522857) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 14832771277) (lf 125355600674856) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 10000343173) (lf 132506252353741) (lf 10000343173) (lf 10000343173)) (node (lf 1237015) (lf 193520556818524) (lf 1237015) (lf 1237015)) (node (lf 11745435815) (lf 1728691) (lf 11745435815) (lf 11745435815)) (node (lf 16845856923) (lf 3457353) (lf 16845856923) (lf 16845856923))) (node (node (lf 22541666230281) (lf 14564352199) (lf 22541666230281) (lf 22541666230281)) (node (lf 88520954929289) (lf 16040927431) (lf 88520954929289) (lf 88520954929289)) (node (lf 3288702989) (lf 140754267521214) (lf 3288702989) (lf 3288702989)) (node (lf 21475344444) (lf 3490145) (lf 21475344444) (lf 21475344444))) (node (node (lf 10134659219) (lf 14967087323) (lf 10134659219) (lf 10134659219)) (node (lf 8117414157133615939724) (lf 15638241449) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 3288670225) (lf 3547567) (lf 3288670225) (lf 3288670225)) (node (lf 5436383241) (lf 131951059927056) (lf 5436383241) (lf 5436383241))) (node (node (lf 86321931657363) (lf 1008927827197264028) (lf 86321931657363) (lf 86321931657363)) (node (lf 123705863905425) (lf 16175194319) (lf 123705863905425) (lf 123705863905425)) (node (lf 103916265447589) (lf 3391797) (lf 103916265447589) (lf 103916265447589)) (node (lf 15906480325) (lf 123159530176596) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 11074183301) (lf 1745107) (lf 11074183301) (lf 11074183301)) (node (lf 10268893331) (lf 123710025113761) (lf 10268893331) (lf 10268893331)) (node (lf 10920940892388331913224) (lf 17181769944) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 4094074909) (lf 3260747) (lf 4094074909) (lf 4094074909))) (node (node (lf 84122371432583) (lf 122060287918278) (lf 84122371432583) (lf 84122371432583)) (node (lf 7969822190145161576596) (lf 15235342503) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 15906218149) (lf 2105585) (lf 15906218149) (lf 15906218149)) (node (lf 1613893) (lf 3285391) (lf 1613893) (lf 1613893))) (node (node (lf 7748434236364146507923) (lf 1810525) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 88521357615255) (lf 132506789388457) (lf 88521357615255) (lf 88521357615255)) (node (lf 97318524493969) (lf 3473689) (lf 97318524493969) (lf 97318524493969)) (node (lf 1477237857080344584) (lf 123155772080156) (lf 1477237857080344584) (lf 1477237857080344584))) (node (node (lf 117108525670547) (lf 15101321435) (lf 117108525670547) (lf 117108525670547)) (node (lf 55528894275589) (lf 13577312605488510795824) (lf 55528894275589) (lf 55528894275589)) (node (lf 846776247694688404) (lf 3359031) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6375989319) (lf 1835104) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 13355786375) (lf 1744981) (lf 13355786375) (lf 13355786375)) (node (lf 10671546503) (lf 9445746396616225063072) (lf 10671546503) (lf 10671546503)) (node (lf 8560081976655523119240) (lf 140753059381432) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1564735) (lf 3473749) (lf 1564735) (lf 1564735))) (node (node (lf 95118293082253) (lf 122059885166742) (lf 95118293082253) (lf 95118293082253)) (node (lf 17044376608787) (lf 127558517047462) (lf 17044376608787) (lf 17044376608787)) (node (lf 12819243183) (lf 3252619) (lf 12819243183) (lf 12819243183)) (node (lf 125907840311429) (lf 3506545) (lf 125907840311429) (lf 125907840311429))) (node (node (lf 46732801122323) (lf 12839352759550854397980) (lf 46732801122323) (lf 46732801122323)) (node (lf 8191210140627843104918) (lf 1639370194458083372) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12550824083) (lf 3490077) (lf 12550824083) (lf 12550824083)) (node (lf 1695949) (lf 131951999451166) (lf 1695949) (lf 1695949))) (node (node (lf 117108525703317) (lf 1827035) (lf 117108525703317) (lf 117108525703317)) (node (lf 125906229469349) (lf 141303419347121) (lf 125906229469349) (lf 125906229469349)) (node (lf 12416622761) (lf 3473729) (lf 12416622761) (lf 12416622761)) (lf 14966972615)))) (node (node (node (node (lf 1204359) (lf 7584096337) (lf 1204359) (lf 1204359)) (node (lf 117110136348821) (lf 1826975) (lf 117110136348821) (lf 117110136348821)) (node (lf 1368103) (lf 2056371) (lf 1368103) (lf 1368103)) (node (lf 12819341499) (lf 3342663) (lf 12819341499) (lf 12819341499))) (node (node (lf 1677795335) (lf 990910679573217428) (lf 1677795335) (lf 1677795335)) (node (lf 1261021641035644936) (lf 1062977070778040516) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1532077) (lf 17248936127) (lf 1532077) (lf 1532077)) (node (lf 105015844126878) (lf 3408225) (lf 105015844126878) (lf 105015844126878))) (node (node (lf 7674638247921714299016) (lf 1777817) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 10478164998020038557708) (lf 7584161833) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 16040583343) (lf 3449251) (lf 16040583343) (lf 16040583343)) (node (lf 179225630400518) (lf 3383707) (lf 179225630400518) (lf 179225630400518))) (node (node (lf 46732801155093) (lf 123709890928797) (lf 46732801155093) (lf 46732801155093)) (node (lf 88521223381137) (lf 130307430383788) (lf 88521223381137) (lf 88521223381137)) (node (lf 169328817643556) (lf 3244331) (lf 169328817643556) (lf 169328817643556)) (node (lf 15906513101) (lf 131952670539816) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 11074084997) (lf 123709085556881) (lf 11074084997) (lf 11074084997)) (node (lf 1677910035) (lf 193520556818512) (lf 1677910035) (lf 1677910035)) (node (lf 11342766215) (lf 137454121795762) (lf 11342766215) (lf 11342766215)) (node (lf 1548349) (lf 3490121) (lf 1548349) (lf 1548349))) (node (node (lf 1677860873) (lf 14967054535) (lf 1677860873) (lf 1677860873)) (node (lf 101715631349911) (lf 15637995687) (lf 101715631349911) (lf 101715631349911)) (node (lf 12685025453) (lf 140754267390142) (lf 12685025453) (lf 12685025453)) (node (lf 175926021685296) (lf 3514795) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 12013707411) (lf 16846135515) (lf 12013707411) (lf 12013707411)) (node (lf 8117414155484147122316) (lf 1974505) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7583703081) (lf 3375385) (lf 7583703081) (lf 7583703081)) (node (lf 7046995977) (lf 1179664) (lf 7046995977) (lf 7046995977))) (node (node (lf 99516071190675) (lf 995415378645057692) (lf 99516071190675) (lf 99516071190675)) (node (lf 1008894837821505680) (lf 1958095) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 846777897163571364) (lf 3424565) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 13758931085) (lf 1736788) (lf 13758931085) (lf 13758931085)))) (node (node (node (lf 13221666949) (lf 14295916691) (lf 13221666949) (lf 13221666949)) (node (lf 10671562903) (lf 9445746397716005191888) (lf 10671562903) (lf 10671562903)) (node (lf 101716168335525) (lf 17181769912) (lf 101716168335525) (lf 101716168335525)) (node (lf 103916399665309) (lf 3293515) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 84122371432581) (lf 122060287918230) (lf 84122371432581) (lf 84122371432581)) (node (lf 7969822186296669536392) (lf 16040648871) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 15906349229) (lf 2105569) (lf 15906349229) (lf 15906349229)) (node (lf 6778691653) (lf 3441009) (lf 6778691653) (lf 6778691653))) (node (node (lf 1220629) (lf 53332555817045) (lf 1220629) (lf 1220629)) (node (lf 88521357582479) (lf 16175145129) (lf 88521357582479) (lf 88521357582479)) (node (lf 97318390276241) (lf 3490073) (lf 97318390276241) (lf 97318390276241)) (node (lf 1477237857751449608) (lf 1277980) (lf 1477237857751449608) (lf 1477237857751449608))) (node (node (lf 117110136283283) (lf 15101321435) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517413531813) (lf 13577312605488242360368) (lf 99517413531813) (lf 99517413531813)) (node (lf 846777897163456660) (lf 3375425) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14027448519) (lf 131956697071716) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 11208417415) (lf 186922681532436) (lf 11208417415) (lf 11208417415)) (node (lf 711652314142883974) (lf 1876195) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8560118009301034123400) (lf 2056411) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 516143) (lf 3490133) (lf 516143) (lf 516143))) (node (node (lf 112710479126669) (lf 15101272277) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815008792731) (lf 130857454583974) (lf 102815008792731) (lf 102815008792731)) (node (lf 11879702671) (lf 3293443) (lf 11879702671) (lf 11879702671)) (node (lf 125908377182341) (lf 3539313) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 29139004497941) (lf 123709890978005) (lf 29139004497941) (lf 29139004497941)) (node (lf 88521357631641) (lf 132507057823917) (lf 88521357631641) (lf 88521357631641)) (node (lf 102266662445202) (lf 3424553) (lf 102266662445202) (lf 102266662445202)) (node (lf 1794255) (lf 1294366) (lf 1794255) (lf 1794255))) (node (node (lf 99516071190661) (lf 14967070879) (lf 99516071190661) (lf 99516071190661)) (node (lf 125905424130181) (lf 9445818464107210014896) (lf 125905424130181) (lf 125905424130181)) (node (lf 12416622745) (lf 3506497) (lf 12416622745) (lf 12416622745)) (lf 1712209)))))
set_option maxRecDepth 65536 in
private def p1556087 : Prog := (q (q (q (q (q (q (q (q (w 0x3ee04280fb02ed 0x8d21fec06702d1 0xf1c1ba43ff8506 0xcaa1a7c34f06eb) (w 0x1d400443c7860a 0x10061128227002e 0x31c1b783c306b5 0xf141bc40c782ca)) (q (w 0xdbe1e2839a86b7 0xebc1d64403874e 0xa3c1bfc37f075b 0xd6c1b641af835e) (w 0x5960b281a906b7 0x10161a2836d02d5 0xdda203c3c5074d 0x3dc095437786ea))) (q (q (w 0xd761a5835c81ef 0x76c1b483a5072d 0x56c0b844098246 0x1dc004440b80ee) (w 0x103e10a8226881b 0x98e131826b03c1 0xdc2135c3c506d9 0x104e1cf8411875e)) (q (w 0xa4220ac21f02d6 0xe6c10f44178806 0xd6c0d94419868a 0x105e20b82208837) (w 0xc5a1cfc3af073d 0xda4091441d82fa 0x9340f581e086d3 0x10061318400883f)))) (q (q (q (w 0x22206c0890819 0x5a2038c08100e2 0x93c136435b86b6 0x8a411384010376) (w 0x8a420f82268377 0xcca038c071083f 0x26c00480890376 0x5ea0ddc2150466)) (q (w 0x1c411b423386ee 0xf0c1bd4071842a 0x7b4172437786be 0x8c10a84008843) (w 0x108e1e1838a8803 0xa3c0eb84258752 0xaac09a82e4884f 0x4d40904429854e))) (q (q (w 0xd7a09ac2e50262 0x6fc214435f8786 0xd061a183408857 0x108202ac15b00a9) (w 0x484155813105fa 0xbf60be80fd0552 0x49c0af831f061d 0x8640e0800505ca)) (q (w 0x57e17e81e10852 0xbf60ae8321061d 0xd0e0b4840706d9 0x782203c2070521) (w 0xc0417f81f705c2 0x1086117831485c3 0x90418a442d8662 0x4ec08c8110885f))))) (q (q (q (q (w 0x10c6190812a8277 0xd2c1b1814f0225 0xb1c10381d7071e 0xe3a219c0330697) (w 0xd621b1c363075e 0xcec0004359869a 0x79c173433b867a 0x752173c2ff0602)) (q (w 0x7fc180433d858a 0x2fe05f80dc871f 0xd9206ec0330679 0x56c004433d869a) (w 0x4aa07dc17101f6 0x6640cb8365821a 0x81c16381d6886b 0x5aa21cc033086f))) (q (q (w 0xd341b9443b80ce 0x48e1b38122869b 0x76a1b3c2c507ed 0x65c09543738726) (w 0x3ee07d81978332 0x7420ccc3bb0771 0x6dc1618291084a 0x19c20b4393840e)) (q (w 0xee61fc83eb036e 0xfde0db82c303a1 0xe4c21ec33507f5 0xe3c1fd443f87f2) (w 0x4641fc83930772 0x10b40a08111083a 0x10fc01181c5062e 0x10641c4438f838a)))) (q (q (q (w 0xa0406082528727 0xb840d38219063e 0xfda140c2e7024e 0xe4c14083fb040e) (w 0x107408c83eb00ce 0xfe41eb8111036e 0x71418b842d0282 0x95415b82af0046)) (q (w 0x19c1c9411984b6 0x504088817d07d6 0xfac0be83e88503 0x29405480670066) (w 0xc14140833285c3 0xc4c170808d046e 0xa061c6834906aa 0x15c02180250155))) (q (q (w 0xf406680d101b6 0x54c0c783cf01c2 0x6c40d6812b0292 0xdec0ce81410346) (w 0xd241aa838b068e 0x6dc10f403d871a 0x5c421a83e8819b 0x19c05183eb0696)) (q (w 0xccc18380cd00ae 0x41c04883df007a 0x9c41c483450736 0xe2c1a383a9051e) (w 0xfaa01ec20707ee 0x29402b806701f6 0xa041f4810d007a 0x6dc15b802307ae)))))) (q (q (q (q (q (w 0x9c41c6834906aa 0xe2c1a383a9051e 0x10f4219820707ee 0x4641fc81c5020e) (w 0xabc1c7825504b6 0xb8c154403d856e 0xc8408b81e10256 0x5041958111063e)) (q (w 0xc5418b842d045e 0x7b40af40a38046 0x45c08d82a90556 0x704008815e81a3) (w 0x36e15482ab03da 0x3e400482fd0255 0xc6c11680db01fe 0x10cc1f4810d01a2))) (q (q (w 0x714051843d066a 0xadc1578023020e 0xd42051c1c9056a 0xf2068c36d078a) (w 0xd4201ec21d0146 0x5c2051c0ab080a 0xeec1c640db8266 0xf2208bc35501f7)) (q (w 0xf4208cc033005e 0xdbc1a8403d807a 0x28e07980a28237 0x4ce1aa83bb06c1) (w 0xd4a0afc2710519 0x2941bd822d8786 0xd0c14742818362 0xa3602f8195040e)))) (q (q (q (w 0x5f4170c2410635 0x6fc15542e7855e 0x56c0dd809e85fb 0x7ac0f0824f061e) (w 0x107c1138229046e 0xa240e48241042a 0x8c20682b5056e 0x8c17381110282)) (q (w 0xfba0a0c03d07de 0x18c055403d807a 0xad612084008377 0x2941ab841102d1) (w 0x9c411b808d05cf 0xf5c0ca805f051a 0x7241208215056a 0xa3621e83d1007a))) (q (q (w 0xcca08bc1170151 0xa341f542b58346 0xabc01e842f0282 0x5060bf83ea807b) (w 0x10c024803f0421 0xdfc148403f81ce 0xf21a1c1b1051b 0x91c18d41418282)) (q (w 0x50601e82af0282 0xd2a1a2c2070879 0x92418d43478062 0x10c0f482108693) (w 0xfc1e740438092 0x50c1a580250062 0x60409d811107d2 0x41c12381c90636))))) (q (q (q (q (w 0x10f41448023038a 0xfe157803d066a 0xfbc0d9806906b5 0x2bc1f48071029e) (w 0x91c0e4831b0302 0xf5c0ca843d0046 0xabc01e8141007e 0x9402183ce807f)) (q (w 0xfa40a1834b068e 0xc6c0c0813b0222 0x71408382470392 0xcd421e82890046) (w 0x8e01f82af007a 0xabc01182470629 0xc8415a4023807a 0xfe0a681b2807b))) (q (q (w 0x6c2021c17f0635 0x9141fa40498466 0x1c601182af062a 0xfd209dc1ed0551) (w 0x1c603883370046 0x50618081e705fd 0xaf20a1c0330225 0x8d20f4c2cb053e)) (q (w 0x9d411a423384f2 0xf0c1db42798432 0x2ec0078172855f 0xb2c18d42b580fe) (w 0xbe4157838a85ff 0xabe018820b03b2 0x36006800f02ed 0xcb2180c0830451)))) (q (q (q (w 0xc2c0b7432d8606 0xc0610a830082df 0x7621a0c3410001 0x4a40cd43478062) (w 0x36e06d81728697 0xe021a9c27b046d 0x5441fd435b8706 0xa7c15c4361879e)) (q (w 0xdfe008822886db 0xcba1c0c1310551 0xe0e218812b0346 0xc021c4c1b707f1) (w 0x54415743018486 0x619f800082a3 0x76a157c39503b5 0xe640ed433f872e))) (q (q (w 0xd5e1d7835683b7 0xaba1c2c3c10709 0xe9400042af876a 0xcfe1d2833e8003) (w 0x59a0a8c2c702a1 0x6541eb438b81e6 0xe2e135838a871b 0x8820b3c41b02cd)) (q (w 0x81c0ec438f80c2 0x96c03084168727 0x2ac08d8220872b 0xe5e12083188237) (w 0x44a1ccc08f0675 0xcf41ac80a902f2 0xcfc1d982dc82f3 0x16c049834085bb))))))) (q (q (q (q (q (q (w 0xcfe05580a900ca 0x76408a82a305f1 0x12a151c033040e 0x6dc0ec42f98076) (w 0xb64179439b8066 0x8161028290874b 0xf7a049c0930731 0x16412e4399850e)) (q (w 0xabc19d83a300b6 0x64004405986e6 0xabe019811484bb 0x9b21d1c2eb057d) (w 0x7621d4c22903d6 0x44a1d7c28f084a 0x7621bbc1b106ee 0x11a0ecc35501f6))) (q (q (w 0x70a06bc04b01ae 0xece113822903d6 0x27a1dac00500ee 0xed411b82350042) (w 0x7521dcc2150482 0x3ec11481d5836a 0x2a400483550112 0x8d4046809d038a)) (q (w 0x85412083b5046e 0xcac18182ba876b 0xeee167833505d6 0x8c19583030571) (w 0xcd416783bb05d6 0x2a41a7817a8777 0xf060d08398869f 0xf0e10a8241044d)))) (q (q (q (w 0xf041a780910731 0xb3c21083a2869f 0xcc1a78107066a 0xed41ee434f8776) (w 0x2a41aa80fb0872 0x8d411b81c5011a 0xd9a1dac2150482 0x2841dc4367858e)) (q (w 0x4ce09980a88773 0x34c1dc43c18226 0xa8a069c367076a 0xdf41af84230332) (w 0x5e40d842a386f6 0xe6c151839102f3 0xfbc1fc8207029e 0xcc069836707f6))) (q (q (w 0xd3c1fd40d3869e 0xec41ad81788547 0xa8c103814f051e 0xcc1b380d304e2) (w 0x7dc10840d3869e 0xa8e064808a82f3 0x4421a7c1cb0471 0x44615e82b9028a)) (q (w 0x220a2c4030441 0xe1c0e343678436 0x7440fa828e86fb 0x9cc14741d18402) (w 0xed613e823483eb 0x1c615c80710575 0xc621dcc2470631 0xab419543c5866e))))) (q (q (q (q (w 0xf7612583c48793 0x4121fbc0370175 0xaea200c17301b6 0xa9a011c2b90046) (w 0xe3a15cc2cb053e 0xa7c01142bb836e 0x8fc207438f8596 0x100e0db8220847f)) (q (w 0xb9e0ca805f05cd 0x10161128017044d 0x5dc0b8815b04b9 0x5a603481688823) (w 0x106611b81fd0471 0x8a220dc241046d 0x89a20fc22703d6 0x7241ff43a98752))) (q (q (w 0x6340c5832e8843 0x63619b83148317 0xc52212c2cf0629 0x8411b442d8596) (w 0x8541208021846a 0x636122818c885f 0xb92218c0e90531 0xa7c15541398272)) (q (w 0x9dc18f82528867 0x9de0bf831884a7 0x8209bc13705c9 0xb4418d40218432) (w 0x10d60a782f68633 0x90e0418243081d 0x8da207c219046d 0xc5a21cc21904fa)))) (q (q (q (w 0xaaa18bc2cf066a 0x72c1b342238446 0xed21b3c23b046e 0x9141e243b58432) (w 0xd441b780cc887f 0x5ca221c0a50883 0xac411e4445861a 0x5fc1dc423d861e)) (q (w 0xee60f681c08563 0x1c21a4c2cf0691 0x964102444785d6 0x7e60fc829c840b) (w 0x4e214ec2cf088d 0x85420d413983e6 0xe6e162839a83e7 0x1e00180070545))) (q (q (w 0x70a07ac0f502d5 0xfda0b5c019054a 0xc8c18741c380fe 0x81c10483cc8547) (w 0xc8e1788332854b 0x8ea0fcc1f90531 0xf3a00ec01b003a 0x81c17b43cd8412)) (q (w 0xd961b282be87ef 0x84e0fb82eb0425 0x106e08781cb0579 0x220b4c19502d1) (w 0x39c059807900da 0x1e6079816680db 0x4520b1c1630365 0x42c19d416781e2)))))) (q (q (q (q (q (w 0xb7c15444478246 0x10ca16ac2d501f2 0x64c1b442df859a 0x69419143698322) (w 0xb7e07e82de8647 0x16e02d80650681 0x19616b83390639 0xb5e16882f100e1)) (q (w 0xefa19cc3b90551 0x5c1dc434186b6 0x3da00bc2ab0552 0x65c0b8817702b2) (w 0x98413481e081ef 0xee61a081b084d3 0xe3c15c82e90749 0x7660ec80a8874b))) (q (q (w 0x192214c1c10851 0x56409540658496 0xa7614f829c8867 0xe0607c83810239) (w 0x19205fc1a3017d 0x55409540658302 0x92c14d415582ae 0x3cc0db841482af)) (q (w 0xd1e10483468347 0xaf2224c031086d 0xde40d5401f803e 0x2840c141ab8716) (w 0xd8e1b18392857b 0x4521c5c02f0155 0xbbc038436386c6 0x28a1c9c29f0596)))) (q (q (q (w 0x7140ea40a38066 0xbf400a822a83ab 0x3fc17e4015837e 0x6e40f0422b853e) (w 0xcf40b1811485fb 0x60418c416386b6 0x49409381a68897 0x79c0f182a6824f)) (q (w 0x5b408f41e78422 0x65403c411d823a 0x5b6176836c80f3 0x1e20cac109088d) (w 0xd0417a4079829e 0xbb620980cc8423 0x8d2043c087047d 0xb2c155423f861a))) (q (q (w 0xdb61ee83ec8683 0xfda09ac0110269 0x51414543b98772 0xa2e03381a2828b) (w 0x8d2043c267010d 0x9041144267848a 0x99e13d826687bb 0x5ae20f816b0451)) (q (w 0x4cc08a441382ee 0x4ce0e4816c822b 0xee20b6c27f081d 0xfa1dcc14f058e) (w 0xf72104c209051a 0x7f417e428d842a 0x8541b38239049a 0x7e00f811083fb))))) (q (q (q (q (w 0xd02119c1c90465 0x91c0214341853e 0x85c03b82268087 0x9241e283f480ef) (w 0x87610e828906da 0x77e0ee81df04d9 0x9b604c80950011 0xe921b6c08d03b1)) (q (w 0x91c22541cf839e 0x27404d8008874b 0x82c0ec409b86ce 0xaac0f6813483b3) (w 0x8a09ac0ff0552 0x94418741ed865a 0x13e026804f046e 0x93c0fe8053061d))) (q (q (w 0x85402782270452 0x9c19d404f853e 0xf1c1ff41fd8056 0xc520fdc1fb03ee) (w 0x25c207420b855a 0x85411a4227848e 0xb2409942298482 0xe601c82f88267)) (q (w 0x8d614f82cd0835 0x22040c08106fd 0x13621781f3009a 0x85412084050786) (w 0x7d610081f4849f 0x84a100c22f0665 0xc9c14b829901d6 0x7bc0e042138652)))) (q (q (q (w 0x6041e841c18026 0x214004418187d2 0xbf415341ef80e6 0xe1c02d821e84a3) (w 0x8ae166822a843f 0x89a153c3350849 0xa0c0fd422784fe 0x76601781d883f7)) (q (w 0x12c022813f0081 0x12e06081e0808b 0xa7c16f80fd0671 0x496092834a8183) (w 0x9c04980590149 0xdcc0ed833f0056 0x10a013c25904ae 0x22414640598596))) (q (q (w 0x9842184089837e 0x76e0be8318827f 0xfaa0fec1fd0245 0x7dc114427784ee) (w 0xa4c0f2825f03c2 0x78c10a822483ef 0x7e413a81e083c7 0x7ca0fcc24b0532)) (q (w 0x78c0fc80af052a 0x78e10e824b03ee 0x6320fbc2ed07f9 0x58421f818305a2) (w 0x78c0ab41f98142 0xcdc0f98397015e 0x4b40ca41e384f6 0x31c0b2817b017a)))))))) (q (q (q (q (q (q (q (w 0x6141ba835d018a 0x69c1b58371071a 0xf7c0c0816901e6 0x1a60ce83d700d2) (w 0x2c03482ad0639 0x10b4004814707f2 0x23404a832b065e 0x103c13c8021063e)) (q (w 0x7ec0f08227027e 0xa640ab825503ca 0xfbc122827b066e 0xfea005c3d103c6) (w 0x5340a983e900ca 0x5a413583790352 0xf7c1e7838d0342 0x3a407280ed07ae))) (q (q (w 0xf440f183ef0016 0x364093819a8017 0xc1c190829b02ea 0xcac198816b03f6) (w 0x97c156840d03c2 0x7cc217808704ca 0x91410a824f0452 0x6341f5827b066e)) (q (w 0x46c21683888043 0xfa419b82450066 0xfbc1f5843f02fa 0x18412a80658042) (w 0x1a601083ef07ae 0x62c02882130185 0x94c195832f01aa 0x103c13c8219063e)))) (q (q (q (w 0x9ec14b81fb03c2 0xcaa028c337048a 0xe240ec40878416 0xd4c21682c1011a) (w 0x8341fd8305031a 0x93c1f7820f079e 0xcdc13d8245052e 0x8ec161836c817b)) (q (w 0x10b404383f90712 0x3a41e8802f017a 0xfec0ff824f07de 0x14410783cf041a) (w 0xcdc13d8245052e 0x4140ba808b000e 0xc0c383eb02fa 0x27c09381a703f2))) (q (q (w 0x10b41e8814701b2 0x86c1e380af065e 0x99c11f843f060a 0xcdc12282290476) (w 0xab40c6400784f6 0x1c19b827b0656 0xf440058276800f 0x1a2005c337048a)) (q (w 0x2f4134800b03f2 0x1e00581dd000e 0x3c40ba830d0465 0xfa4016814d022a) (w 0x63421f82c102fa 0x2c04881f907d6 0xf3c1ef824503c2 0x3ac07180c90196))))) (q (q (q (q (w 0x9840f081fb0536 0xb613d8337048a 0x2c13781f90041 0x7e40324021805a) (w 0x8412f83ef00c2 0x2c12a802d07ae 0x2c02882988017 0x2e13d8337048a)) (q (w 0x1c14c81e50535 0x91419b827b0016 0x2e10f81c6800f 0x8603f806f0011) (w 0xb619a82eb03d9 0x36c0c481250255 0x85c0ad80550816 0x20418682b4805f))) (q (q (w 0xdc01a800880a3 0x19600383f480ab 0x2d405d805104d9 0xba028c17f0106) (w 0xbe03b840b0196 0xb8410a80cb0825 0xbc02a80ef0486 0x2dc02880650512)) (q (w 0x5e2017c08302fe 0x4bc11f80470692 0xea40cd8041049a 0x564077812503be) (w 0x4c20881730196 0x26413681eb0032 0x20c1218301042a 0x2b405780650512)))) (q (q (q (w 0x25c009c051005e 0x8540b683a88033 0x14400980df0032 0x92403282890106) (w 0xe140e381d68027 0x3c004401986e6 0x51417f8388801f 0x741e6825b04e2)) (q (w 0x1ec010803507ae 0xfd405a80b900ae 0xfbc123817f000e 0x9cc00c402f8026) (w 0x95c12c810b0846 0x8241bb837b035e 0x63c0a6803f0342 0xf3c1e68025001a))) (q (q (w 0xf7c01081c30176 0xbc04b809904da 0x10c12383f50582 0x4c1f7800702fe) (w 0x1112006c3a507d2 0x8dc00e821b001e 0x11141b08166801f 0x714169833d0472)) (q (w 0xa3c21383890762 0xe941f483cd075e 0x10c160800707ea 0x2c40078271004a) (w 0x5fc123800d015a 0x1002007c01307de 0x15401b815b00b2 0x341d280b1001e)))))) (q (q (q (q (q (w 0xd1420b400f82fe 0xbfc00383f50712 0x1c1fa825b048e 0x2dc02b807b07ae) (w 0xfbc158824702fe 0xe241a340198026 0x6c41bd842305fe 0xfd41e7814d0342)) (q (w 0x81c1a1401d800e 0x68412d843d029e 0xf7c00e80e707ae 0xfa40078019012e) (w 0x91c0bf800d074a 0x10c160800707ea 0x3600983ef0562 0x3e01984410155))) (q (q (w 0xd02009c05b06f9 0x41c07881e903aa 0x108c1af8113055e 0xc441e440198066) (w 0x85402683b2803b 0x10d400c83b68043 0x53c103838f05d2 0x7440134019858e)) (q (w 0x5bc1118176804f 0x72c00f834e805f 0xde16580c0806b 0xae201fc2110365) (w 0x5421581bf03e2 0xfa200ac2cb053e 0x6f40f040418032 0x1360a883ca808f)))) (q (q (q (w 0xc41a381630721 0x1460cb81708063 0x9a02ac2630809 0xef41ac8423075a) (w 0x7f202cc3bf076e 0x294055819f011e 0x64c1ad83590362 0xbd401f83bf0322)) (q (w 0x164179403f840e 0x81c0db82c3082e 0x6e409b802e80b7 0xbe14f82a90682) (w 0xda034c0550765 0xde168829f026a 0xf42037c2870135 0x2640044077874a))) (q (q (w 0x2541b3407b86ce 0xa14114407b80f6 0x10cc151407f8392 0x4ec1a0408185e2) (w 0xe9c0af83ba8107 0x39c04b8044810f 0xf3c1eb803b00da 0x10dc2248169004a)) (q (w 0xedc0e2834d0846 0xbdc08883ef077e 0xb1c0a78003002a 0x10f41f5807b040e) (w 0xba419281e70302 0xe4c17f842d0086 0xfe414f82cb071e 0xa2403b8247054e))))) (q (q (q (q (w 0xfba01dc3d100ca 0x10e02b807d0346 0xa8410a842100d1 0xfec03c83d70086) (w 0xfa400683eb054e 0xda2022c0770076 0x6840d580490212 0x2cc046809707be)) (q (w 0xa400083cf01ce 0x1740358031004a 0xfbc0db81a306c6 0x1e41eb8043008a) (w 0x3cc15383fb029e 0xfa400683eb058a 0x91c01d807700ca 0x34c1f4400187a2))) (q (q (w 0x4014c065001b 0x72c15f403183b6 0x56c15180708077 0x76c10a80350012) (w 0x10b4165829f0112 0x6400040318062 0xc601883ea8033 0xf92007c061001d)) (q (w 0x4a01ac3f101a6 0xe6c06e810b0406 0xcf407d80a70286 0x6dc1d0839d06b2) (w 0x45a009c14f0066 0x2a021c0010066 0x37410183c10216 0x6dc16080430736)))) (q (q (q (w 0xb2c01a814f0066 0x142005c00103b6 0xc141868323003a 0xa1c042823b046e) (w 0x23404883db00de 0x4c005401d8002 0xfcc00783d5003a 0xd416080d307da)) (q (w 0x2e00081db0596 0xc4005800d07c5 0xb2c1f581db0002 0x7c11d4007800e) (w 0x40c02383408017 0x3e1c9843906ce 0xd5407d82a503a5 0x1341f940138152))) (q (q (w 0x35c08c801307c6 0x4e409881b50022 0xd04004809f05b2 0xa8c080815b0552) (w 0x72c04682310102 0xc94005800f038a 0xcdc1c9807103ce 0xc540ed80010142)) (q (w 0x76c0008029053e 0x1e15383eb000e 0x20a005c0910151 0xc5a007c2cb053e) (w 0xfea009c3eb02fa 0xfac1f480d30032 0xb200ec00100ca 0x76032801d059e))))))) (q (q (q (q (q (q (w 0xb44004810f0075 0xa620d81ee803f 0xa4016c2f101ed 0xa040d083de8053) (w 0x27400d811f0292 0x7bc192823d011a 0xc24159802d00ae 0x5f401483030616)) (q (w 0x7416883eb083a 0x1cc00f401b8002 0xd92014c3eb010a 0x3dc06d81290402) (w 0x8c181830b0052 0x5f403280070036 0x6e00e82d107d6 0x694116800b07bd))) (q (q (w 0x4740d6802506f6 0x5c4086813d031e 0x8c014830b01ee 0xb440be841d064e) (w 0x67403283eb0002 0x341f5400b8036 0xe3c000800b00ca 0xee41fd400d80ca)) (q (w 0xba4005819d07d2 0x36032800d0036 0x50404881490091 0xe8c0f083d9020e) (w 0x8bc13e8283050e 0x2c00d819d000e 0xbac19a82cf0002 0x34c00680650776)))) (q (q (q (w 0x403283eb053a 0xa741fd400b801a 0x406980650032 0x21a006c06507d6) (w 0xa7401a82bb06de 0x96c000828907d6 0xf84032800b07a6 0x660038241001a)) (q (w 0x88401a81b5039d 0xdbc0cc80ab0806 0xec41d383ab06b2 0x641f38207080e) (w 0x19412d828907d6 0x400583d300c2 0x1c120800d07c2 0xda009c013001b))) (q (q (w 0x5f400380fd005e 0xe5200cc2d107d6 0x10f410383ef0712 0x400c8241083a) (w 0x4c1f5800d05a2 0x2c1eb800700ca 0x2e1898120800f 0xac0dd80d101e9)) (q (w 0x19c0c881f6801b 0x36031800c8027 0x2ac11081cd0521 0x41ab839f075a) (w 0x641b881688033 0x402f83ef04b6 0x2200cc065000e 0xc9421781f300a6))))) (q (q (q (q (w 0x541c7842d0546 0x5610a8241053e 0x234048839903e5 0x64000800705ce) (w 0xbec02782508033 0xe3c09982350012 0x60c212829f0456 0xb3c18d800702c2)) (q (w 0x6e00080a10482 0x9041d98075003d 0x1fc04f401d842a 0x1400180550832) (w 0x85412080010142 0x7419283148007 0x15c05183e905a2 0x1c1fc83b30042))) (q (q (w 0xc10a82410002 0xc00d80148007 0x58415e80008007 0x5741514005800e) (w 0x10a200ac38f053e 0x4ac16a80f9001e 0x106c00482f1002a 0xe3c165829f000a)) (q (w 0x1200dc2ff085a 0x6c10d8009046a 0x1417f400985fe 0xed41778046800b) (w 0xbec1728381056e 0xd0400782a90022 0x10b4004800501fe 0x1614f82cb071e)))) (q (q (q (w 0x4c09180930885 0xb6c02c83f70296 0x81c161805b082e 0xe9c013400987f6) (w 0xe741b7835901f6 0xb0c20b80cd0742 0xb4418a843d040e 0xfe41c4828b07d2)) (q (w 0xfbc0008067000a 0x5540054005800e 0xf7c1cc803d0656 0xe2c0128091079e) (w 0x3c41ac80ab014a 0x19c06684150742 0xa2c1f482d10712 0xc0c000800707f2))) (q (q (w 0xa2c1f482d10046 0x2e000800707f2 0x2c17482eb0011 0x1c0008067001a) (w 0x141f7838907f2 0x52c01f40058006 0x64c0c8840905ba 0xe0c00a812a8013)) (q (w 0xaa412e80f90436 0xb5c11a82cb0572 0xb8c214400b853e 0x38405f80390256) (w 0xfc0a48153079e 0xf7c1cc800b05b2 0xb5c033808d0122 0x1c1c981e70082)))))) (q (q (w 0xe3c17483fb0002 0xc14e829f07de 0x2e14480050596 0x7d4067804b07bd) (w 0xd0400780090382 0x63c12a8257002e 0xff4203820501e2 0xd6413583b10876)) (q (w 0xe4c00580a506a2 0xe3c174829d07f6 0x14150829f0596 0xf5c00183ef00ce) (w 0x19400c8001000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1556087 : (runProg 5 (evenMask 217) (s1556087,get4 s1556087 0) p1556087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h59 h62 h64 h91 h100 h122 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u27 := (R (R (R Z4063 u62 62) u91 91) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u60 := (R u59 (R u57 (R u27 Z3003 27) 57) 59)
  have u51 := (R u59 (R u57 (R u27 Z3014 27) 57) 59)
  have u43 := (R u59 (R u57 (R u27 Z3015 27) 57) 59)
  have u107 := (R (R (R Z4131 u43 43) u62 62) u126 126)
  have u115 := (R (R (R Z4152 u51 51) u62 62) u126 126)
  have u124 := (R (R (R Z4165 u60 60) u62 62) u126 126)
  have good : Claims4 f s1556087 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u36 Z2016 36),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z500,(R u127 Z2424 127),Z500,Z500⟩,⟨Z927,Z2910,Z927,Z927⟩,⟨(R u124 Z1440 124),Z3619,(R u124 Z1440 124),(R u124 Z1440 124)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z2143 u44 44) u58 58),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z565,Z2541,Z565,Z565⟩,⟨Z1041,(R u127 (R u121 Z3144 121) 127),Z1041,Z1041⟩,⟨(R u32 (R u27 Z1559 27) 32),Z3715,(R u32 (R u27 Z1559 27) 32),(R u32 (R u27 Z1559 27) 32)⟩⟩,⟨⟨(R Z352 u69 69),(R u124 (R u107 Z2252 107) 124),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z648,Z2647,Z648,Z648⟩,⟨(R u85 Z1166 85),Z3327,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R (R Z1760 u97 97) u100 100),Z3854,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨Z472,Z2359,Z472,Z472⟩,⟨Z805,Z2795,Z805,Z805⟩,⟨Z1288,Z3512,Z1288,Z1288⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4023,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u36 Z2029 36),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z505,Z2435,Z505,Z505⟩,⟨(R u27 Z941 27),(R u121 Z2942 121),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u85 Z1481 85),Z3653,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u36 Z151 36),(R Z2167 u122 122),(R u36 Z151 36),(R u36 Z151 36)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z2589 u122 122),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1066 85),(R u127 Z3257 127),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u32 (R (R Z1627 u16 16) u28 28) 32),Z3760,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u32 (R (R Z1627 u16 16) u28 28) 32)⟩⟩,⟨⟨Z404,(R u124 Z2265 124),Z404,Z404⟩,⟨Z710,(R u115 Z2674 115),Z710,Z710⟩,⟨Z1182,Z3335,Z1182,Z1182⟩,⟨(R u115 (R u107 Z1808 107) 115),Z3900,(R u115 (R u107 Z1808 107) 115),(R u115 (R u107 Z1808 107) 115)⟩⟩,⟨⟨Z478,Z2370,Z478,Z478⟩,⟨Z816,Z2806,Z816,Z816⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z3524,(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R (R Z1311 u25 25) u28 28) u58 58)⟩,⟨(R u101 Z1935 101),(R (R Z4032 u62 62) u126 126),(R u101 Z1935 101),(R u101 Z1935 101)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z2058 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u27 Z518 27),(R (R (R Z2461 u16 16) u44 44) u64 64),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z983 u81 81) u91 91),(R u124 Z3096 124),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u32 Z1501 32),Z3660,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u36 Z160 36),(R u107 Z2211 107),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z602,(R u115 Z2632 115),Z602,Z602⟩,⟨(R u85 Z1106 85),(R u127 (R Z3262 u123 123) 127),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3764,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z2316 101),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z723,(R u124 (R u115 Z2682 115) 124),Z723,Z723⟩,⟨Z1201,Z3433,Z1201,Z1201⟩,⟨(R (R u36 Z1839 36) u44 44),(R (R Z3938 u62 62) u126 126),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩⟩,⟨⟨Z489,Z2382,Z489,Z489⟩,⟨Z883,(R u127 (R u115 Z2850 115) 127),Z883,Z883⟩,⟨(R Z1337 u122 122),Z3569,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u101 Z1939 101),Z4133,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 (R u107 Z2102 107) 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u107 Z547 107),Z2484,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1020,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z1020,Z1020⟩,⟨Z1543,Z3670,Z1543,Z1543⟩⟩,⟨⟨Z179,(R (R u107 Z2220 107) u123 123),Z179,Z179⟩,⟨Z616,(R (R u115 Z2641 115) u123 123),Z616,Z616⟩,⟨(R u85 Z1112 85),(R u124 Z3307 124),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1755,Z3829,Z1755,Z1755⟩⟩,⟨⟨Z460,Z2340,Z460,Z460⟩,⟨Z756,Z2753,Z756,Z756⟩,⟨(R u121 Z1268 121),Z3439,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R u36 Z1844 36) u44 44),Z3963,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩⟩,⟨⟨Z496,(R u107 Z2413 107),Z496,Z496⟩,⟨Z922,(R Z2885 u64 64),Z922,Z922⟩,⟨(R u27 Z1358 27),Z3615,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u101 Z1986 101),(R (R Z4146 u62 62) u126 126),(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z2017 36),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z501,(R u127 (R u107 Z2425 107) 127),Z501,Z501⟩,⟨Z929,(R u121 Z2939 121),Z929,Z929⟩,⟨(R (R Z1441 u91 91) u96 96),Z3620,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R u65 Z130 65),Z2158,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z567,Z2560,Z567,Z567⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u127 Z3239 127),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u127 Z1595 127),Z3746,(R u127 Z1595 127),(R u127 Z1595 127)⟩⟩,⟨⟨Z400,(R u107 Z2253 107),Z400,Z400⟩,⟨(R Z665 u69 69),(R u36 Z2659 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1167 85),Z3328,(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R (R Z1761 u97 97) u100 100),Z3861,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩,⟨⟨Z473,Z2362,Z473,Z473⟩,⟨Z807,Z2798,Z807,Z807⟩,⟨Z1305,Z3514,Z1305,Z1305⟩,⟨(R u101 Z1932 101),Z4025,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨Z35,(R u36 Z2030 36),Z35,Z35⟩,⟨Z507,(R (R Z2456 u44 44) u64 64),Z507,Z507⟩,⟨(R u27 Z944 27),(R u121 Z2943 121),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u85 Z1487 85),Z3654,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u36 Z156 36),(R Z2169 u122 122),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z2591 u122 122),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u127 (R Z3258 u123 123) 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3761,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨Z405,(R u124 Z2268 124),Z405,Z405⟩,⟨Z713,(R u124 (R u115 Z2675 115) 124),Z713,Z713⟩,⟨(R u32 Z1191 32),Z3337,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u115 (R u107 Z1811 107) 115),Z3909,(R u115 (R u107 Z1811 107) 115),(R u115 (R u107 Z1811 107) 115)⟩⟩,⟨⟨Z479,Z2373,Z479,Z479⟩,⟨Z818,(R u127 (R u115 Z2837 115) 127),Z818,Z818⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z3563,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u101 Z1936 101),(R (R Z4048 u62 62) u126 126),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z2060 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z520 27),Z2463,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R Z1014 u28 28),(R u124 Z3097 124),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u32 Z1511 32),Z3665,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨(R u36 Z161 36),(R u107 Z2214 107),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z613,(R u115 Z2633 115),Z613,Z613⟩,⟨(R u85 Z1107 85),(R u127 (R Z3263 u123 123) 127),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3816,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z2325,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z724,(R u124 Z2684 124),Z724,Z724⟩,⟨(R u32 Z1202 32),Z3434,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R u36 Z1840 36) u44 44),Z3943,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩⟩,⟨⟨Z491,Z2391,Z491,Z491⟩,⟨Z898,(R Z2880 u64 64),Z898,Z898⟩,⟨(R Z1338 u122 122),Z3570,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u101 Z1941 101),Z4137,(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u121 (R u107 Z2106 107) 121),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u107 Z551 107),Z2486,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1023,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1023,Z1023⟩,⟨(R (R Z1550 u96 96) u126 126),Z3708,(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩⟩,⟨⟨Z284,(R (R u107 Z2221 107) u123 123),Z284,Z284⟩,⟨Z617,(R (R u115 Z2642 115) u123 123),Z617,Z617⟩,⟨(R u85 Z1156 85),Z3321,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1756,Z3830,Z1756,Z1756⟩⟩,⟨⟨Z463,Z2342,Z463,Z463⟩,⟨Z764,Z2766,Z764,Z764⟩,⟨(R u121 Z1271 121),Z3454,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3972,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨Z497,(R u127 (R u107 Z2414 107) 127),Z497,Z497⟩,⟨Z923,Z2887,Z923,Z923⟩,⟨(R (R u27 (R Z1362 u25 25) 27) u28 28),Z3616,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R (R u27 (R Z1362 u25 25) 27) u28 28)⟩,⟨(R u101 Z1987 101),(R (R Z4163 u62 62) u126 126),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2025,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z502,(R u107 Z2426 107),Z502,Z502⟩,⟨(R Z932 u81 81),(R u121 Z2940 121),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1447,Z3645,Z1447,Z1447⟩⟩,⟨⟨Z141,(R Z2164 u122 122),Z141,Z141⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z2583,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R u127 Z3245 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u127 Z1599 127),Z3756,(R u127 Z1599 127),(R u127 Z1599 127)⟩⟩,⟨⟨Z401,(R u124 (R u107 Z2255 107) 124),Z401,Z401⟩,⟨(R Z694 u16 16),(R u36 Z2663 36),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u85 Z1168 85),Z3331,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1765,Z3875,Z1765,Z1765⟩⟩,⟨⟨Z474,Z2366,Z474,Z474⟩,⟨Z810,(R (R Z2803 u117 117) u126 126),Z810,Z810⟩,⟨(R (R Z1309 u25 25) u28 28),Z3515,(R (R Z1309 u25 25) u28 28),(R (R Z1309 u25 25) u28 28)⟩,⟨(R u101 Z1933 101),Z4026,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2051,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z512,(R (R (R Z2458 u16 16) u44 44) u64 64),Z512,Z512⟩,⟨(R u115 Z969 115),(R u121 Z2944 121),(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u85 Z1493 85),Z3656,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z158,(R u107 Z2198 107),Z158,Z158⟩,⟨Z596,(R u115 Z2626 115),Z596,Z596⟩,⟨(R u21 Z1079 21),(R u127 (R Z3259 u123 123) 127),(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3762,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z2304 101),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z721,(R u115 Z2677 115),Z721,Z721⟩,⟨(R u32 Z1199 32),Z3339,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R u36 Z1831 36),Z3914,(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨Z486,(R Z2379 u126 126),Z486,Z486⟩,⟨Z821,(R u115 Z2838 115),Z821,Z821⟩,⟨Z1325,Z3564,Z1325,Z1325⟩,⟨(R u101 Z1937 101),Z4115,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 (R u107 Z2093 107) 121),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u107 Z542 107),Z2470,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1015 u28 28),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R u32 Z1512 32),Z3666,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨Z172,(R (R u107 Z2217 107) u123 123),Z172,Z172⟩,⟨Z614,(R u115 Z2636 115),Z614,Z614⟩,⟨(R u85 Z1109 85),(R u127 (R u124 Z3295 124) 127),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1712,Z3823,Z1712,Z1712⟩⟩,⟨⟨Z455,Z2329,Z455,Z455⟩,⟨Z751,Z2686,Z751,Z751⟩,⟨Z1214,Z3436,Z1214,Z1214⟩,⟨(R (R u36 Z1842 36) u44 44),Z3952,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩⟩,⟨⟨Z492,(R u107 Z2409 107),Z492,Z492⟩,⟨Z903,(R Z2883 u64 64),Z903,Z903⟩,⟨(R Z1339 u122 122),Z3572,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u37 Z1969 37),(R (R Z4139 u62 62) u126 126),(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2117,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u107 Z556 107),Z2487,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1038,(R u124 (R Z3103 u123 123) 124),Z1038,Z1038⟩,⟨Z1553,Z3712,Z1553,Z1553⟩⟩,⟨⟨Z287,(R (R u107 Z2222 107) u123 123),Z287,Z287⟩,⟨Z619,(R (R u115 Z2644 115) u123 123),Z619,Z619⟩,⟨(R u85 Z1157 85),Z3322,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1757,Z3831,Z1757,Z1757⟩⟩,⟨⟨Z469,(R Z2354 u62 62),Z469,Z469⟩,⟨Z773,(R (R Z2778 u53 53) u62 62),Z773,Z773⟩,⟨(R u121 Z1280 121),Z3456,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u101 Z1889 101),Z3977,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z498,(R u127 (R u107 Z2420 107) 127),Z498,Z498⟩,⟨Z924,Z2900,Z924,Z924⟩,⟨(R u124 Z1435 124),Z3617,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R u101 Z1995 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u36 Z2028 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z504,(R u127 (R u107 Z2427 107) 127),Z504,Z504⟩,⟨Z936,(R u121 Z2941 121),Z936,Z936⟩,⟨(R u85 Z1475 85),Z3651,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u36 Z150 36),(R Z2166 u122 122),(R u36 Z150 36),(R u36 Z150 36)⟩,⟨(R (R Z589 u28 28) u44 44),(R Z2588 u122 122),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u85 Z1062 85),(R u127 Z3246 127),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z1600 u91 91) u96 96),Z3759,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩⟩,⟨⟨Z402,(R u124 (R u107 Z2259 107) 124),Z402,Z402⟩,⟨(R Z697 u16 16),(R u36 Z2666 36),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u85 Z1170 85),Z3333,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨(R (R (R Z1791 u33 33) u43 43) u51 51),Z3881,(R (R (R Z1791 u33 33) u43 43) u51 51),(R (R (R Z1791 u33 33) u43 43) u51 51)⟩⟩,⟨⟨Z475,Z2368,Z475,Z475⟩,⟨Z814,(R (R Z2804 u117 117) u126 126),Z814,Z814⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z3521,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R (R Z1310 u25 25) u28 28) u58 58)⟩,⟨(R u101 Z1934 101),Z4030,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2052,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z515 27),(R (R (R Z2460 u16 16) u44 44) u64 64),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u115 Z972 115),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u115 Z972 115),(R u115 Z972 115)⟩,⟨Z1500,Z3658,Z1500,Z1500⟩⟩,⟨⟨(R u36 Z159 36),(R u107 Z2201 107),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z597,(R u115 Z2630 115),Z597,Z597⟩,⟨(R u85 Z1104 85),(R u127 (R Z3260 u123 123) 127),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z3763,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z2310 101),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z722,(R u124 (R u115 Z2678 115) 124),Z722,Z722⟩,⟨(R u32 Z1200 32),Z3432,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u36 Z1834 36),(R (R Z3916 u62 62) u126 126),(R u36 Z1834 36),(R u36 Z1834 36)⟩⟩,⟨⟨Z488,(R Z2380 u126 126),Z488,Z488⟩,⟨(R Z827 u96 96),(R u127 (R u115 Z2849 115) 127),(R Z827 u96 96),(R Z827 u96 96)⟩,⟨(R Z1336 u122 122),Z3566,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u101 Z1938 101),(R (R Z4122 u62 62) u126 126),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u121 Z2100 121),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u107 Z545 107),Z2482,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1017,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z1017,Z1017⟩,⟨Z1532,Z3668,Z1532,Z1532⟩⟩,⟨⟨Z178,(R (R u107 Z2219 107) u123 123),Z178,Z178⟩,⟨Z615,(R u115 Z2639 115),Z615,Z615⟩,⟨(R u85 Z1111 85),(R u127 (R u124 Z3296 124) 127),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u36 Z1726 36),Z3828,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨Z459,Z2330,Z459,Z459⟩,⟨Z755,(R u124 Z2691 124),Z755,Z755⟩,⟨Z1220,Z3437,Z1220,Z1220⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z3959 u62 62) u126 126),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩⟩,⟨⟨Z495,(R u127 Z2411 127),Z495,Z495⟩,⟨Z920,(R Z2884 u64 64),Z920,Z920⟩,⟨(R Z1340 u122 122),Z3614,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u101 Z1985 101),Z4144,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z559 u91 91),(R u121 (R u115 Z2516 115) 121),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1040,(R u127 (R u121 Z3143 121) 127),Z1040,Z1040⟩,⟨(R u32 (R u27 Z1558 27) 32),Z3713,(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩⟩,⟨⟨Z288,(R u107 Z2250 107),Z288,Z288⟩,⟨Z647,(R (R u115 Z2645 115) u123 123),Z647,Z647⟩,⟨(R u85 Z1158 85),Z3325,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1758,Z3832,Z1758,Z1758⟩⟩,⟨⟨Z471,Z2356,Z471,Z471⟩,⟨Z804,Z2792,Z804,Z804⟩,⟨(R (R Z1282 u81 81) u91 91),Z3510,(R (R Z1282 u81 81) u91 91),(R (R Z1282 u81 81) u91 91)⟩,⟨(R u101 Z1895 101),(R (R Z3979 u62 62) u126 126),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z499,(R u107 Z2421 107),Z499,Z499⟩,⟨Z925,Z2907,Z925,Z925⟩,⟨(R u124 Z1436 124),Z3618,(R u124 Z1436 124),(R u124 Z1436 124)⟩,Z2011⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1556087 ok1556087)

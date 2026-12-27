import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 12685058213) (lf 139103322218715) (lf 3260743)) (node (lf 7674638256168252850316) (lf 35738356211759) (lf 9003056068993060733092) (lf 126456051843126)) (node (lf 6241296397) (lf 1044953874766020744) (lf 2023651) (lf 6241296397)) (node (lf 483373) (lf 14698602707) (lf 572022031244836926) (lf 483373))) (node (node (lf 10000375941) (lf 9076653868811560468630) (lf 12913288357932669026382) (lf 3228003)) (node (lf 46732801122323) (lf 12819292335) (lf 9076870067985174806694) (lf 138552693194836)) (node (lf 1581217) (lf 7315628109) (lf 974935) (lf 1581217)) (node (lf 11611185293) (lf 9003002018649834291348) (lf 3195139) (lf 11611185293))) (node (node (lf 13355835527) (lf 8254873627) (lf 17114587343) (lf 3342715)) (node (lf 1252030384766599174) (lf 55531042086981) (lf 139104127590605) (lf 1884262)) (node (lf 125906229502117) (lf 5302181903) (lf 8389615707) (lf 125906229502117)) (node (lf 11745419407) (lf 14564384981) (lf 3277083) (lf 11745419407))) (node (node (lf 1384585) (lf 4362575917) (lf 6913040483) (lf 1376296)) (node (lf 1777815) (lf 14430101703) (lf 139654017433774) (lf 1777815)) (node (lf 127005875364007) (lf 15101206735) (lf 68726725247036) (lf 127005875364007)) (node (lf 106114751766673) (lf 14698569883) (lf 3178801) (lf 106114751766673)))) (node (node (node (lf 1106053) (lf 34638307680295) (lf 139103322218701) (lf 3195211)) (node (lf 3422740499) (lf 69823216672815) (lf 61029808365639) (lf 116561118134336)) (node (lf 12819112087) (lf 745551) (lf 2056371) (lf 12819112087)) (node (lf 1532079) (lf 51132995510293) (lf 9445881521099733975230) (lf 1532079))) (node (node (lf 13221666949) (lf 1499305) (lf 123710025162959) (lf 3309933)) (node (lf 46732801122309) (lf 1581121) (lf 7047274537) (lf 126458199326806)) (node (lf 15101075617) (lf 14832738501) (lf 8523800631) (lf 15101075617)) (node (lf 1433647) (lf 423386199232135190) (lf 3293443) (lf 1433647))) (node (node (lf 7305658333200028598407) (lf 12550824091) (lf 436900847076114464) (lf 105562780467216)) (node (lf 1237127) (lf 14295867589) (lf 138554371571884) (lf 139654889193596)) (node (lf 1368103) (lf 14966989007) (lf 13946306041455445753914) (lf 1368103)) (node (lf 16040452239) (lf 15101272277) (lf 3227941) (lf 16040452239))) (node (node (lf 11745239183) (lf 68723570810925) (lf 59930162520133) (lf 105565196386356)) (node (lf 972865490509791368) (lf 14430036103) (lf 1007715) (lf 972865490509791368)) (node (lf 1035923583082487942) (lf 123709085556881) (lf 9445872513900345131196) (lf 1035923583082487942)) (node (lf 3557187603) (lf 6510321755) (lf 3162431) (lf 3557187603)))) (node (node (node (lf 1409359877) (lf 279253416822489110) (lf 53332690034775) (lf 3178833)) (node (lf 14161191059) (lf 140200686117051) (lf 4353927054535982596134) (lf 126456722931776)) (node (lf 999903581619536014) (lf 14631420108) (lf 16980549861) (lf 999903581619536014)) (node (lf 7315267629) (lf 50583239688212) (lf 141304359002337) (lf 7315267629))) (node (node (lf 4764803079) (lf 1581225) (lf 15101321423) (lf 3309935)) (node (lf 12147925125) (lf 292768064666468384) (lf 15638257833) (lf 125359358771296)) (node (lf 29139809902597) (lf 14832738445) (lf 17114783975) (lf 29139809902597)) (node (lf 4228243495) (lf 9076798002144061571270) (lf 3178761) (lf 4228243495))) (node (node (lf 11342520455) (lf 35738222026805) (lf 53332488618016) (lf 138548129792016)) (node (lf 14429642887) (lf 14295801989) (lf 1648378493358686254) (lf 14429642887)) (node (lf 56628540153895) (lf 16040714439) (lf 17114816731) (lf 56628540153895)) (node (lf 35737416622097) (lf 1794139) (lf 3211559) (lf 35737416622097))) (node (node (lf 13892968591) (lf 139100906021045) (lf 59930162274341) (lf 1474612)) (node (lf 119859250946194) (lf 1035945575865442438) (lf 811059) (lf 119859250946194)) (node (lf 26940786663433) (lf 5839167571) (lf 9445872510601273245884) (lf 26940786663433)) (node (lf 12282405043) (lf 68725987057749) (lf 3350935) (lf 12282405043)))) (node (node (node (lf 4630814725) (lf 531458844581478422) (lf 69825498701903) (lf 3277151)) (node (lf 7748434236364146507923) (lf 17114341567) (lf 9076870068535266394278) (lf 117661971955796)) (node (lf 6510092321) (lf 7315529805) (lf 16443547829) (lf 6510092321)) (node (lf 3984766962290204639244) (lf 8117540287063797563540) (lf 141304291885248) (lf 3984766962290204639244))) (node (node (lf 10134560903) (lf 8254890043) (lf 17114587355) (lf 3187075)) (node (lf 954862087049461892) (lf 35738154827808) (lf 68726792429645) (lf 139653010145376)) (node (lf 55528894275589) (lf 6376005711) (lf 16577781943) (lf 55528894275589)) (node (lf 7449600047) (lf 9076798002144061472918) (lf 3211543) (lf 7449600047))) (node (node (lf 1122437) (lf 8389107771) (lf 9445746397716005191840) (lf 117659019165736)) (node (lf 118209782145171) (lf 1630279) (lf 131407143362735) (lf 118209782145171)) (node (lf 10847144907794660253702) (lf 8781650092566125265038) (lf 68727664902236) (lf 10847144907794660253702)) (node (lf 35737416572945) (lf 8255135771) (lf 3195179) (lf 35737416572945))) (node (node (lf 2951695233922430500872) (lf 864795044787683500) (lf 486445941139210276) (lf 116560447045686)) (node (lf 4093911061) (lf 1044953874766020804) (lf 2056437) (lf 4093911061)) (node (lf 468400752277356552) (lf 5839151123) (lf 572024230805094494) (lf 468400752277356552)) (node (lf 32988906012708) (lf 68725718556749) (lf 3342661) (lf 32988906012708))))) (node (node (node (node (lf 155653) (lf 12148056213) (lf 139103053766869) (lf 3293511)) (node (lf 7674638256168252850312) (lf 69823350956087) (lf 9003074083391570215076) (lf 1490998)) (node (lf 6241624085) (lf 1044953874766004360) (lf 2023635) (lf 6241624085)) (node (lf 483375) (lf 14430134419) (lf 140204578824383) (lf 483375))) (node (node (lf 11074117765) (lf 12953510069) (lf 123710025195735) (lf 3309923)) (node (lf 3556941829) (lf 140200551833775) (lf 1908841) (lf 139652204838996)) (node (lf 1843361) (lf 14027432133) (lf 974903) (lf 1843361)) (node (lf 15906218149) (lf 1761367) (lf 3227907) (lf 15906218149))) (node (node (lf 11208417415) (lf 4501284810151336230938) (lf 1843297) (lf 92368640737296)) (node (lf 1252047976952643590) (lf 55531042021381) (lf 139104127590573) (lf 138553901154406)) (node (lf 125905692565637) (lf 7449862223) (lf 8389615675) (lf 125905692565637)) (node (lf 16040452263) (lf 15101272279) (lf 3211553) (lf 16040452263))) (node (node (lf 112161729912964) (lf 68723839311917) (lf 194620404039779) (lf 138549740404776)) (node (lf 1319061) (lf 15503843527) (lf 1007735) (lf 1319061)) (node (lf 127005338427527) (lf 14027448465) (lf 141304224653533) (lf 127005338427527)) (node (lf 1466419) (lf 9224371956933029675162) (lf 3211569) (lf 1466419)))) (node (node (node (lf 1204357) (lf 34638307680279) (lf 139103053717709) (lf 3244363)) (node (lf 3025491222364862709779) (lf 11732696719620923932718) (lf 56631493189671) (lf 117660629778496)) (node (lf 999887088542466190) (lf 181425459019852) (lf 1859795) (lf 999887088542466190)) (node (lf 12483674284) (lf 50583239802948) (lf 9445881521099197104318) (lf 12483674284))) (node (node (lf 7231862348606289805445) (lf 12953493673) (lf 140202833862871) (lf 3342701)) (node (lf 12147925139) (lf 35738356260913) (lf 7047258153) (lf 1753174)) (node (lf 1351717) (lf 15906480325) (lf 7986798679) (lf 1351717)) (node (lf 3288719399) (lf 531476438915366934) (lf 3318163) (lf 3288719399))) (node (node (lf 1122313) (lf 16845856923) (lf 53332622934048) (lf 123154966773776)) (node (lf 1499287) (lf 15369609413) (lf 1957999) (lf 1499287)) (node (lf 30239724216359) (lf 16040730831) (lf 17114833147) (lf 30239724216359)) (node (lf 1450033) (lf 15101272277) (lf 3309861) (lf 1450033))) (node (node (lf 13892722831) (lf 8389107765) (lf 55531981545509) (lf 123157382692916)) (node (lf 1270064576834265106) (lf 15503777927) (lf 1007699) (lf 1270064576834265106)) (node (lf 1384489) (lf 15101206673) (lf 9445872513900345000124) (lf 1384489)) (node (lf 3959873587) (lf 68725718605909) (lf 3211583) (lf 3959873587)))) (node (node (node (lf 4630585349) (lf 531458844581576742) (lf 69825498701915) (lf 3293521)) (node (lf 10403111059) (lf 140200686117047) (lf 4353900032388126785574) (lf 1572928)) (node (lf 1318945) (lf 1679437) (lf 16980549845) (lf 1318945)) (node (lf 4094009381) (lf 121510330785941) (lf 141304359002305) (lf 4094009381))) (node (node (lf 2617434119) (lf 105565331554472) (lf 17114603743) (lf 3342703)) (node (lf 14295408773) (lf 35738289143856) (lf 15638241449) (lf 126458870415456)) (node (lf 55528894308389) (lf 8707854109071898083468) (lf 17114783959) (lf 55528894308389)) (node (lf 3154436111) (lf 8191327264458147414166) (lf 3326217) (lf 3154436111))) (node (node (lf 1122439) (lf 4362575931) (lf 141302345474257) (lf 98967321215016)) (node (lf 14429905047) (lf 15369543813) (lf 1648386740299874350) (lf 14429905047)) (node (lf 56627600613383) (lf 13893165199) (lf 17114816699) (lf 56627600613383)) (node (lf 35737416605737) (lf 6376104027) (lf 3227943) (lf 35737416605737))) (node (node (lf 927837190414786694) (lf 139101174472885) (lf 486445941139456068) (lf 138550545711156)) (node (lf 2214813717) (lf 14027382981) (lf 679987) (lf 2214813717)) (node (lf 468400752277372964) (lf 6107603027) (lf 2089087) (lf 468400752277372964)) (node (lf 12148170899) (lf 6510321749) (lf 3178821) (lf 12148170899)))) (node (node (node (lf 9463472261) (lf 12819292327) (lf 69825364451415) (lf 3318163)) (node (lf 1220629) (lf 12819325111) (lf 8781695141208057757862) (lf 123159530176596)) (node (lf 53330676293649) (lf 6241755205) (lf 16443416757) (lf 53330676293649)) (node (lf 11879686285) (lf 9003002018649834406036) (lf 141304291655872) (lf 11879686285))) (node (node (lf 11208302727) (lf 4228341811) (lf 140202699579599) (lf 3195259)) (node (lf 1237015) (lf 17248559281) (lf 68726792429613) (lf 1867876)) (node (lf 10773348923201055662084) (lf 7449747535) (lf 16577650871) (lf 10773348923201055662084)) (node (lf 4058562945784431820814) (lf 9076798001593970114710) (lf 3277079) (lf 4058562945784431820814))) (node (node (lf 11342520453) (lf 35738221977645) (lf 9445746397716005126304) (lf 123156577386536)) (node (lf 14429905047) (lf 56630687948871) (lf 140203773255855) (lf 14429905047)) (node (lf 10847144912193109417990) (lf 1712209) (lf 68727664902204) (lf 10847144912193109417990)) (node (lf 11215841098488869093392) (lf 4501428942933745877018) (lf 3244331) (lf 11215841098488869093392))) (node (node (lf 2951695242168969052172) (lf 1564735) (lf 9003074085041039229124) (lf 117659958689846)) (node (lf 6241394709) (lf 972891882010476680) (lf 2007267) (lf 6241394709)) (node (lf 15637749927) (lf 14430150867) (lf 572024230805094462) (lf 15637749927)) (node (lf 32988906012692) (lf 6241820749) (lf 3162439) (lf 32988906012692))))) (node (node (node (node (lf 155655) (lf 9002857884217955877012) (lf 123709890928845) (lf 3342663)) (node (lf 1543675923) (lf 69823350956079) (lf 9003074085041038983332) (lf 138550679928886)) (node (lf 414364153214615564) (lf 647245) (lf 2056419) (lf 414364153214615564)) (node (lf 163831125229612) (lf 981902380739747986) (lf 9445881521099734106334) (lf 163831125229612))) (node (node (lf 13221601413) (lf 1499317) (lf 140202833862875) (lf 3342691)) (node (lf 5704425477) (lf 17114325175) (lf 7047274597) (lf 123159664394326)) (node (lf 15101075617) (lf 14832771277) (lf 8523800679) (lf 15101075617)) (node (lf 15906349229) (lf 52232641372183) (lf 3252619) (lf 15906349229))) (node (node (lf 13355901063) (lf 12819341499) (lf 53332690051105) (lf 98965710602256)) (node (lf 1237139) (lf 1459212463857246212) (lf 130307497500845) (lf 2064508)) (node (lf 125906229436549) (lf 6375989263) (lf 8523833435) (lf 125906229436549)) (node (lf 12819226767) (lf 15101272279) (lf 3178789) (lf 12819226767))) (node (node (lf 1216014783430647814) (lf 8389140541) (lf 15504023779) (lf 139649252048936)) (node (lf 1220745) (lf 13893165191) (lf 974931) (lf 1220745)) (node (lf 127005875298439) (lf 123709085573265) (lf 139104127525053) (lf 127005875298439)) (node (lf 3691421747) (lf 1810525) (lf 3227955) (lf 3691421747)))) (node (node (node (lf 1204359) (lf 30239992635415) (lf 1135030266232520908) (lf 3293515)) (node (lf 10134659219) (lf 11732696719070832541742) (lf 61029808136231) (lf 123158187999296)) (node (lf 999903581619568790) (lf 1695949) (lf 1728691) (lf 999903581619568790)) (node (lf 3288703013) (lf 50583239802900) (lf 9445881518900173848766) (lf 3288703013))) (node (node (lf 1105927) (lf 1581237) (lf 15101321431) (lf 3211631)) (node (lf 14295408787) (lf 35738356162593) (lf 15638257893) (lf 138552827412566)) (node (lf 29140078370853) (lf 13758931085) (lf 7986798647) (lf 29140078370853)) (node (lf 4228259887) (lf 531472590289027094) (lf 3326211) (lf 4228259887))) (node (node (lf 1188959098322862084) (lf 9224227824150620029082) (lf 436900847076114464) (lf 125353990062096)) (node (lf 1761431) (lf 13758931077) (lf 69826438291535) (lf 1761431)) (node (lf 56628003282983) (lf 14027448463) (lf 16980599003) (lf 56628003282983)) (node (lf 35737416622121) (lf 1777877) (lf 3326245) (lf 35737416622121))) (node (node (lf 113811198713999) (lf 8389107757) (lf 59930430971973) (lf 125356405981236)) (node (lf 14698111123) (lf 127007486173319) (lf 1007667) (lf 14698111123)) (node (lf 26940786663461) (lf 1008921229322190992) (lf 9445872513899808129212) (lf 26940786663461)) (node (lf 3691405331) (lf 6241869909) (lf 3244351) (lf 3691405331)))) (node (node (node (lf 2483200005) (lf 531458844581576726) (lf 53332690001999) (lf 3342673)) (node (lf 14161207443) (lf 12953575599) (lf 4353927054535982366758) (lf 138551351017536)) (node (lf 4362346513) (lf 5436448837) (lf 16980549813) (lf 4362346513)) (node (lf 7315234853) (lf 121510330671253) (lf 141304358772929) (lf 7315234853))) (node (node (lf 4764917767) (lf 4228358203) (lf 140202699612375) (lf 3252619)) (node (lf 14295670933) (lf 35738289143840) (lf 128108541542568) (lf 1835104)) (node (lf 55528088969221) (lf 1695823) (lf 17114783927) (lf 55528088969221)) (node (lf 7449468967) (lf 9076798002144061571222) (lf 3211535) (lf 7449468967))) (node (node (lf 9731907717) (lf 68723839311931) (lf 9445746397716005191888) (lf 100066832859176)) (node (lf 12282159251) (lf 125908377247941) (lf 140203773452495) (lf 12282159251)) (node (lf 56628540203047) (lf 16040845519) (lf 2072701) (lf 56628540203047)) (node (lf 26941055115281) (lf 8255152219) (lf 3309863) (lf 26941055115281))) (node (node (lf 26940249612297) (lf 139101174472877) (lf 486445941139456036) (lf 139650057355316)) (node (lf 4093911067) (lf 15638077639) (lf 549504032302579762) (lf 4093911067)) (node (lf 468396903785332744) (lf 5704933395) (lf 69827243532351) (lf 468396903785332744)) (node (lf 12550856883) (lf 6510321741) (lf 3227973) (lf 12550856883)))) (node (node (node (lf 10000343173) (lf 12282290327) (lf 69825364418639) (lf 3342687)) (node (lf 3556941843) (lf 140200551866551) (lf 9076843046387410583718) (lf 126458065109076)) (node (lf 1297089473536073744) (lf 7315497029) (lf 1040503) (lf 1297089473536073744)) (node (lf 15906250925) (lf 9002984002601856041108) (lf 3162371) (lf 15906250925))) (node (node (lf 13355786375) (lf 4228341787) (lf 14967038159) (lf 3219847)) (node (lf 47832446984211) (lf 9445602264933595480224) (lf 1639370194458083372) (lf 138553766936676)) (node (lf 10773348927599370608644) (lf 6375989319) (lf 2056315) (lf 10773348927599370608644)) (node (lf 16040468655) (lf 123709622509781) (lf 3293463) (lf 16040468655))) (node (node (lf 11342585993) (lf 4362575925) (lf 9445746397715736690848) (lf 125355600674856)) (node (lf 118209782145159) (lf 56630687883271) (lf 139654017630414) (lf 118209782145159)) (node (lf 96218610196615) (lf 53331750395921) (lf 68727664771132) (lf 96218610196615)) (node (lf 11215908654132681342992) (lf 14967087323) (lf 3309867) (lf 11215908654132681342992))) (node (node (lf 7674566190327676371080) (lf 35738356244535) (lf 9003074085041039229092) (lf 123157516910646)) (node (lf 6241624097) (lf 1044949476048404616) (lf 2007251) (lf 6241624097)) (node (lf 8560081976655523119240) (lf 14698586323) (lf 572024230804963390) (lf 8560081976655523119240)) (node (lf 29140413874196) (lf 8389369941) (lf 3211591) (lf 29140413874196))))) (node (node (node (node (lf 141838207991812) (lf 1499191) (lf 139103322218709) (lf 3162443)) (node (lf 3422724115) (lf 69823216705591) (lf 1892455) (lf 139650191573046)) (node (lf 10805797015) (lf 745549) (lf 2056403) (lf 10805797015)) (node (lf 1532077) (lf 1744981) (lf 9445881521099734106302) (lf 1532077))) (node (node (lf 11074183301) (lf 1581239) (lf 15101321435) (lf 3178861)) (node (lf 5704687637) (lf 17114325167) (lf 57731273498665) (lf 125358687682646)) (node (lf 15100813457) (lf 15906513101) (lf 8523800663) (lf 15100813457)) (node (lf 15906218125) (lf 531476438915366982) (lf 3260675) (lf 15906218125))) (node (node (lf 13356032135) (lf 12819325083) (lf 53332622934096) (lf 100065222246416)) (node (lf 14429642899) (lf 1459221259950268420) (lf 130307430383788) (lf 2080894)) (node (lf 810742502202318980) (lf 14027448519) (lf 8523833403) (lf 810742502202318980)) (node (lf 16040583343) (lf 1777879) (lf 3195173) (lf 16040583343))) (node (node (lf 9731956871) (lf 4094074925) (lf 1876069) (lf 100067638165556)) (node (lf 1777813) (lf 15503909063) (lf 974899) (lf 1777813)) (node (lf 819750800968704134) (lf 15101206733) (lf 9445872513900345131228) (lf 819750800968704134)) (node (lf 3959857203) (lf 53332555817045) (lf 3309875) (lf 3959857203)))) (node (node (node (lf 9798992004) (lf 34638307581975) (lf 1826911) (lf 3342667)) (node (lf 10403094675) (lf 12953575611) (lf 4353927054535982596166) (lf 125357211287616)) (node (lf 999903581619568782) (lf 1794255) (lf 9224480056518695862450) (lf 999903581619568782)) (node (lf 4094042157) (lf 46734747664404) (lf 9408965512754617893054) (lf 4094042157))) (node (node (lf 1543577607) (lf 1482921) (lf 140202833862863) (lf 3285391)) (node (lf 117110136283283) (lf 35738221944865) (lf 128108608659625) (lf 139652339056726)) (node (lf 55528357437477) (lf 15906611405) (lf 7986667575) (lf 55528357437477)) (node (lf 7449485359) (lf 531476438915268630) (lf 3350935) (lf 7449485359))) (node (node (lf 9731907719) (lf 1548349) (lf 53332622835744) (lf 1179664)) (node (lf 12282159239) (lf 15369674949) (lf 69826438291503) (lf 12282159239)) (node (lf 30239321546759) (lf 14966972615) (lf 16980598971) (lf 30239321546759)) (node (lf 26941189333009) (lf 1843417) (lf 3162407) (lf 26941189333009))) (node (node (lf 11745222791) (lf 139101174472891) (lf 57731139018789) (lf 126455917625396)) (node (lf 14698373275) (lf 127008023044231) (lf 811091) (lf 14698373275)) (node (lf 22542605918217) (lf 1728595) (lf 9335178535360133824700) (lf 22542605918217)) (node (lf 11289668611578937106450) (lf 53332555767885) (lf 3326271) (lf 11289668611578937106450)))) (node (node (node (lf 4630683653) (lf 531454995955236886) (lf 69825498701911) (lf 3211615)) (node (lf 14161240211) (lf 140200686117039) (lf 9076870068535266394310) (lf 139650862661696)) (node (lf 6509830161) (lf 6241787981) (lf 16443547861) (lf 6509830161)) (node (lf 7315365933) (lf 9003002018649834406084) (lf 141304224555201) (lf 7315365933))) (node (node (lf 4765048839) (lf 4094124083) (lf 14967070935) (lf 3162491)) (node (lf 117110136283269) (lf 35738289045536) (lf 1941613) (lf 138553498501216)) (node (lf 55528894341157) (lf 5436465223) (lf 16577781975) (lf 55528894341157)) (node (lf 4228243471) (lf 9076770979996205891734) (lf 3244303) (lf 4228243471))) (node (node (lf 11342520453) (lf 4094124085) (lf 8302034753247350751392) (lf 105564391079976)) (node (lf 14429642899) (lf 125908377182341) (lf 140203773452463) (lf 14429642899)) (node (lf 56628540137479) (lf 16040714383) (lf 68726792364093) (lf 56628540137479)) (node (lf 35737416605713) (lf 6376087635) (lf 3162411) (lf 35737416605713))) (node (node (lf 44532435656713) (lf 139100905971885) (lf 468429893160960036) (lf 105565330604086)) (node (lf 6241624091) (lf 14027366537) (lf 2023669) (lf 6241624091)) (node (lf 468400752277372936) (lf 6107619411) (lf 69826438225983) (lf 468400752277372936)) (node (lf 1482805) (lf 8389402717) (lf 3293509) (lf 1482805)))) (node (node (node (lf 13221568645) (lf 105015642742935) (lf 12913153249393756520526) (lf 3195235)) (node (lf 5704425491) (lf 17114325179) (lf 9076870068535266164902) (lf 1736788)) (node (lf 1319057) (lf 5167947789) (lf 974951) (lf 1319057)) (node (lf 12684992677) (lf 9003002017000365523092) (lf 3187075) (lf 12684992677))) (node (node (lf 11208351879) (lf 8254906427) (lf 17114587351) (lf 3309947)) (node (lf 47832446984199) (lf 1613893) (lf 1639378441399271468) (lf 139653278580836)) (node (lf 125905424130181) (lf 7449731143) (lf 8523849851) (lf 125905424130181)) (node (lf 12819226791) (lf 14564384981) (lf 3244315) (lf 12819226791))) (node (node (lf 1187977) (lf 68723839311925) (lf 9445746396616225063072) (lf 126455112319016)) (node (lf 1237129) (lf 1468229558850871302) (lf 131407076245678) (lf 1237129)) (node (lf 127004935774343) (lf 1513254010252525584) (lf 563017030879117372) (lf 127004935774343)) (node (lf 106114751783057) (lf 14832853147) (lf 3326251) (lf 106114751783057))) (node (node (lf 7674638247921714299016) (lf 69823350956091) (lf 8707908163813707907236) (lf 125356540198966)) (node (lf 4093812749) (lf 1044953874094915720) (lf 2056439) (lf 4093812749)) (node (lf 385069) (lf 14295916691) (lf 572024230268092478) (lf 385069)) (node (lf 32988905898004) (lf 123709890978005) (lf 3227975) (lf 32988905898004))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeaa365c53f0af9 0xa5c0c546cd86e2 0x13ac2be42918522 0x12c417e46cf89ca) (w 0xebc27283a885fb 0x15c427c856c8753 0x124c2788216875f 0x11fc27d848489cb)) (q (w 0xa240a5821288ff 0x17142ed813b030a 0x16742d1859f0b4a 0xc42242c529000e) (w 0xeaa2b6c431084e 0xe622b8c4e709e6 0xe6a1ccc3a109fa 0xe8628985670a0e))) (q (q (w 0x159a368c1e50429 0xe32369c5130a96 0x14cc1da46d586e2 0x157236cc0cd0daf) (w 0x140c1dc46db8a7e 0x10a417083b38766 0x1b76168839c8773 0x8b432b40b7816e)) (q (w 0xa540c546df845e 0x8c4334428f851e 0x164c2b542958ca6 0x2d41cd46e18a96) (w 0x1b9631e86088dc7 0x1b9e13985150dc1 0x10cc374c59508b1 0x152c13b856a8dd7)))) (q (q (q (w 0xf3434d46ed8b22 0xf1c35246ef879e 0xf3434446f1879e 0x195c11486768de7) (w 0x89c11886548deb 0x90407546f58dea 0xb9c1db424187b2 0x1bde29f857887b3)) (q (w 0xed237cc1e503f9 0xb241cb46fb885a 0x1bfe1e7868c8dfb 0x15a2380c53f0af5) (w 0x146c37147038a96 0x1c1617483b28dc7 0x15ea383c2830af9 0x6cc10947098a3a))) (q (q (w 0xb241cc41b3836e 0x1136207844c836f 0xa522d5c5ab0b79 0x14742be42958dbe) (w 0x19c405a869e8b7b 0x177430d860c8dbf 0x3a385c1850616 0x16bc2ef470d85d2)) (q (w 0xdc41c745df830a 0x1c4627884768e1f 0x199a36cc43f0db1 0x1952389c6530452) (w 0x1c4e389822f044a 0x1c5617f83230601 0x19a214ec29d0315 0xeba38bc66b0252))))) (q (q (q (q (w 0x10b41d94719896e 0x1c762a2857c8e37 0xe3a38fc54d07c5 0x17740c2472189e6) (w 0x48c219845c8bbb 0x1c96135855c8e47 0x17c074472787ee 0x1cae1f2855c8e53)) (q (w 0x1cb629482830425 0x7ea397c2cf0901 0x1b94316473189e6 0x1cd626887338616) (w 0x168a39bc54b0b09 0x1c2ed87398c6a 0x12040d184c88e77 0x9dc0c5473d88f6))) (q (q (w 0x1ce4305473f84e2 0x157239cc30b000e 0x7940fc474184ca 0x1d1631a860a8e87) (w 0x1d1e2938417074d 0x84a3a4c4c108f5 0x1d36294874b83ca 0x2622d6c5af0b59)) (q (w 0x13bc239409983e6 0x7d428741f38716 0xe2c15f847a8b5f 0x1d4629f85588e9f) (w 0xe323a6c2830e99 0x1d561f98753814e 0x1d5e1b8852f074d 0x1a2a9c5530315)))) (q (q (q (w 0xe322d1c5a50b46 0x15722d2c1fd09e6 0xc742ac475984be 0x1cee39d81848eb7) (w 0x1d6412f84ed03f5 0x176e2ed81848eb3 0x1572305c60b0615 0x11f23aec38b09d6)) (q (w 0x13b42be475f8986 0x167c2ce80068ec3 0x167e1f9838c8b3b 0x161a3b1c3f30895) (w 0x139c10847658a96 0xb5c24042118432 0x1d9e276855c8433 0x105c332476983f6))) (q (q (w 0xfcc36a476b8cb2 0x1c1a3b7c0a70edb 0x29c0fd47078a52 0xdec1da477184d6) (w 0x92c124850e8ee7 0xc2c37286168493 0x7060e080728497 0xe9a372c1d90571)) (q (w 0x314078477589d6 0xe62087c111021e 0xdec1ce4777857e 0x1dee27884748ef3) (w 0xff436a477d83fa 0xe323c0c0a70eff 0x108c1d8478387fa 0x10cc2c447858702)))))) (q (q (q (q (q (w 0x1e2623084908f0f 0x124a3c5c35109c1 0x119424c478d89de 0x1e461b3845e8f1f) (w 0xdbc1d647938812 0x1e363c683ac8f2b 0x1b2a3cbc2bf05f5 0x10c0b347998a3a)) (q (w 0x12720b3c1bf043e 0x148436641bf807a 0x1b3605a839c843f 0xeca2d6c5ad000d) (w 0x10ac1d9479b8846 0x1e7e25586ba8f3b 0xe9a14ec2a30539 0xbac18042a385b2))) (q (q (w 0x1b5e21586d68f43 0x124a3d1c1d90c9d 0x1ac1ac47a588c2 0x1e9e203839a86b3) (w 0x1ea613a826f0315 0x17d23d5c0a70f05 0x1d16163830b0e8a 0x1622282c5050905)) (q (w 0x1eb62a9818b053e 0x162e2c584ff0b19 0x7022c6c7830d89 0xf0c1dc403f807e) (w 0xee628a86ec8383 0x1d7a376c5170e5d 0x145c10c472f8a22 0x1b3628d86cc8433)))) (q (q (q (w 0x1a2d4c5a9000d 0x169c00345a18b42 0x169e2eb8184800f 0x7ba0c2c5d90309) (w 0x179c0f745d78bca 0x1766303830a83df 0xc2a2f2c6090615 0x183c18545e78c1a)) (q (w 0x181e31084628617 0x118a304c62508c5 0x188c231460d8c3e 0x183e320854888c7) (w 0x152230fc63b0a91 0x18dc2a446218c7e 0x17a631c85e88a93 0x17ea2e7c6390b9d))) (q (q (w 0x18e42d345fb8c72 0x176631c85d88b4f 0x171a2a4c6390a91 0x18f42d045c78c7a) (w 0x61631e81848b43 0x18322f2c63d0bc9 0x18f430f460d8c7a 0x172631a85c88c3f)) (q (w 0x17d22e9c6350ba5 0x18d42ff45f58c6a 0x175e31a85d68bff 0x1802303c6350c0d) (w 0x18bc00346018c5e 0x17de30d85f6800f 0x184a301c61b0c05 0x186c2d446138c36))))) (q (q (q (q (w 0x179e30d85e68b53 0x17322f7c5f10bdd 0x17c42d945cd8be2 0x17c6099877c8b67) (w 0x142c2b084b70905 0x145c1cc839d07ca 0x188e09984788c37 0x1896099871103f1)) (q (w 0xdfc317c2d1001d 0x144c203839b0732 0x7a40f3873a8c6b 0x18de0ff81fb0262) (w 0x127231cc25d0571 0x6942b5463b8a72 0x141c31fc4c70c7b 0x144c1cd83990656))) (q (q (w 0x7ea1d0c4070742 0x29c1c7464183ca 0x2b4059800e8e23 0x64418e870a8ebf) (w 0x159a3bec47508ee 0x4cc0fc463f8c7e 0x1ec615f839e8f5f 0x7ea0d1c1a3098d)) (q (w 0x152c2c447218e42 0x7840ef818a8f67 0x786209871c83bf 0xeda1edc54507b5) (w 0x5443c4471d8a0e 0x191e0ef86468f6b 0xe2a3dbc1ed0429 0x104c22547b987ce)))) (q (q (q (w 0x1eee0ad81728827 0x10fc14c85330f65 0xfa420947bd8b26 0xcb619680628827) (w 0xbea3dfc1510925 0x102c37e47c185ca 0x1f1627682128f87 0xed23e3c14f042d)) (q (w 0x13d23e4c37b077e 0x10f41d947cb83d6 0x1f3e2a1855c8f9b 0x14cc2c747d184b2) (w 0x2de28d80b68fa7 0x1f560d681af0af5 0x12fa3ebc5930e05 0x644313c5d90c4e))) (q (q (w 0x6ac3e287d48fb3 0x169c2f047c5835a 0x176430845e183ba 0xa1c109461186be) (w 0x14dc17383b08fb7 0x1f6e0f587da8fbb 0x5c16285ad0bf1 0x1f8615287b28fbf)) (q (w 0x8423f1c4f10925 0x15823f2c1ad0356 0xb040f947e7831e 0x184c1af47e98972) (w 0x1f3e12a87ce8c27 0x1e223f5c0350925 0x8123f6c1af0356 0x118423a47ef84e6))))))) (q (q (q (q (q (q (w 0x1fae01987ea8fe3 0x84a162c3150589 0x8fc14547f384f6 0x1fde23084728feb) (w 0x1fe629d80db0441 0x1fee10285090ad5 0x1ff613f85470b79 0x1b1c3ffc5930d25)) (q (w 0x14543fd48018d8a 0x200e17384968ff7 0x201628f84610fd5 0xad23d2c51f0f49) (w 0xcec2bc480784a6 0x202e20c844f1013 0x1f9a406c01502e9 0xefc1ec47e78322))) (q (q (w 0x147c3c4480f86f6 0x11e609584789023 0x7ca409c1510f49 0x15ea0f9c3150632) (w 0x18cc26848158a8e 0x20662a0855c902f 0x206e0e681d30bb9 0xeda3dac5230f69)) (q (w 0x37629d82e901ba 0x15fa40ec3730715 0x11d22bfc58109c6 0xc3c20645818322) (w 0x20861fb844a903f 0x1ee23a0c3f70e81 0x132c2bf47b986e6 0x10dc21e83109047)))) (q (q (q (w 0x1efe29687be904b 0x112a413c4a71025 0xb84188482987ca 0x20b616683029057) (w 0x10f6170843d0761 0x20be180801f05f1 0xbea418c1c709bd 0x2ec10848338072)) (q (w 0xe0c00748358766 0xb1c2fb8628906f 0x65c00b8839897a 0x554109483b871a) (w 0x85a41ec52d0502 0x10d41d8483f82ae 0x210e12f855a9083 0x211600385bb0181))) (q (q (w 0x204041801b00c5 0x20608c87628037 0x1172423c2830569 0x212e218884986c2) (w 0x43408581c500e5 0x84198806280e7 0x8603e80830336 0x314031c0c9001d)) (q (w 0x7162038398821b 0xcc61e280cd0df5 0xed20dfc03b037d 0x2ec1d546fb81a6) (w 0x213e2c98764909b 0xeaa428c053001d 0x17cc16348538a42 0xcfc16f48558b3a))))) (q (q (q (q (w 0x21662a3857c90af 0xeda42dc3f10db5 0xb3c1cb485d86f6 0x1f9c15c485f8792) (w 0x14fc384486184c6 0xf4c1eb838c8e13 0x218e1fe838a87af 0x21960f285230429)) (q (w 0x219e2c581c90221 0x1c3a434c3cd0dc5 0xf3c22c486b814e 0x1b8e1e586e290db) (w 0x7ea437c26b0c81 0x21ce0f2887184ba 0x125a43ac36b08ad 0x21de29884d505c6))) (q (q (w 0x1f2a43cc1190569 0xf0436c487b8472 0x29c43846d986f6 0xe7243fc1e510fb) (w 0x14dc1db4881859e 0x220628b88809107 0xf6230dc2cf0c35 0x11042c543d98a6e)) (q (w 0x152c13a8568910b 0x1e9a443c4c30a22 0xd3c1db47a78a26 0x47c394434f876a) (w 0xe6c194839c8e53 0x76e2f181da8653 0x1c1a444c1d9056d 0x1141da47078a7e)))) (q (q (q (w 0x20c42c4488b8762 0x105c38345858b0a 0x1f0e28987c29063 0x1c52446c37b077e) (w 0x14fc3a0488f85d2 0x224608a82b68e83 0x224e2cb812908b1 0x1c1244ac09b10e5)) (q (w 0x1c161e280d1085a 0x2d444bc2cf0731 0x226e091845e9133 0x3a244ec1150571) (w 0xdfc440489f8136 0x228e21884569143 0xaca38fc4230e3d 0x141c2b348a58506))) (q (q (w 0x144c1918327072e 0x21be04d886e914f 0x852454c05905f5 0xf62455c1e50506) (w 0x4ac23f48ad8706 0x14c1a482fa915f 0x3a2458c0d10766 0x14c07448b3819a)) (q (w 0x22661e68898916b 0x88245bc3f10715 0xe041da48b984f6 0xe0421b83b49177) (w 0x22fe12e8560917b 0x2282460c25d0569 0x14ec11048a1815a 0x23160ec86389187)))))) (q (q (q (q (q (w 0xaca3b9c53b0ee5 0x6840a348c7847e 0x232611f82b48343 0x20da465c25f0569) (w 0x14dc1d983b505de 0x6f60de84e0906f 0x203a466c3710759 0x14e42d7480f8a6e)) (q (w 0xa1c144870a8b5f 0xd661b18358919f 0x234605080a90b59 0x1c7a469c3f10eb9) (w 0x3c238fc4010702 0xd9c18840f1848e 0x9140c5424786c2 0x23562b58567034a))) (q (q (w 0x210629983811081 0x1572393c53f0e4d 0x6442248d784d2 0x7ec0ff81e503d2) (w 0x101437e48d98712 0x2fc3e3813a8dfb 0x17742ed85a90b92 0x6560ca856091b7)) (q (w 0x7260e4835709bd 0x656134819503f1 0x2fc10b80370759 0x137e19b82de84d3) (w 0x1e3a46ec1191041 0x504397478f82c2 0xdec1df88808e5f 0x12dc127856e91bf)))) (q (q (q (w 0x200e232880291c3 0xeee2c785070775 0x11ea471c5310b11 0x93c38c48e5864e) (w 0x1dde04d87768e33 0x239e091843308b1 0x117a474c06101d1 0x13ac3a348eb8692)) (q (w 0x1e3a405c80b066e 0xb6417f478f8a72 0x1e9625287a491db 0x1b72456c0c71159) (w 0x29c37c46dd86f6 0x221e2c9888691df 0x22b2450c3cd1141 0x129440848ad878e))) (q (q (w 0x201625288049023 0x229a42fc51710bd 0xf2431a48a7864a 0x23c625287f08c6b) (w 0x23323e2c5290f89 0x14bc13448cd8a42 0x207e186881e84d3 0x126e24d8501093d)) (q (w 0x1fa224fc4a70f69 0xc5c0f947b587f2 0x1fa609986f883e7 0x23ce1f383ef0615) (w 0x1294230813308ed 0x4e609c81fc88ef 0x85a47ac5910e6d 0x14d43f048f782a2))))) (q (q (q (q (w 0x8d411b82128fc3 0x152c2c988e2846f 0x344063800e91c7 0x3400480b891f3) (w 0x179430b8420801b 0xc2c1f5838a8bcb 0x85a47dc5ad10aa 0xe2a47ec0bd03da)) (q (w 0x4f23adc3f90eb6 0x45c22848ff831a 0x147429186869203 0x23ae47584589207) (w 0x30a3c3c2990f0d 0x30e10a82130066 0xf601c803d0765 0x2c21680d7106d))) (q (q (w 0x14dc17387848017 0x151420d85788f0b 0x241e30282de920b 0x242620d841d0e15) (w 0xd961b483650621 0x112a1b4c5910fc1 0x1d8218bc44f062e 0x129434044e789ce)) (q (w 0x8a434247618cfe 0x200e25688029217 0x75e30881d70e15 0x172a2d8c59d0b61) (w 0x15fa486c13b0b52 0x105c2bf490f883a 0xae413e881a9223 0x13c42484913856a)))) (q (q (q (w 0x3641da4915842e 0x7f206cc3830a76 0x34c3b949178266 0x7ec00a890c8ee7) (w 0x67415e491983f2 0x4dc0fc491b834a 0x1054208860a923b 0x13460d784d0923f)) (q (w 0x24861fe80a70ed1 0x2cc491c3cd0731 0x17fc16f492585a2 0x5440bb49278c16) (w 0x24ae05f87389253 0x13d2483c5ad120d 0x26c320492d8aea 0x24c605e83aa925f))) (q (q (w 0x3a427c531109d 0x182a014c029011e 0x23e2d183ed07f6 0x1c82499c4e70425) (w 0x96c48e493584ba 0x24de1d28210923b 0x65c23a49398f4a 0x1f8c396493b8326)) (q (w 0xcc23f1c52502a2 0x1812198c37b0a76 0x16c4026493d8b5a 0xb7405f878c8b63) (w 0x15041f585588f1b 0xe3405d889e927f 0xeca44fc371043e 0xf1c1d94941819a)))))))) (q (q (q (q (q (q (q (w 0x251605088449287 0x14943f189371265 0x156a49bc1510506 0x4ac0ff49478a7e) (w 0x106426685789293 0x252e40285a8899b 0x253609781d302f1 0x253e0a982dd0f49)) (q (w 0x1562401c5371005 0x162a4a8c54107a6 0x6142e8495384f6 0x255e13d82b492ab) (w 0x17724aac95502b1 0x233213fc28504fe 0xdc43ad4805900a 0x256e07d82b492b3))) (q (q (w 0x15824aec33f0615 0x13a4248495f84ca 0x258e07d864092c3 0x168a4b2c11908a1) (w 0x55c3c64967817e 0x6c40dc849092d3 0x30c00385ba8923 0x222608d88888b77)) (q (w 0x25ae43e84f30ea9 0x5da4b6c3c711d1 0x25be16f8031006e 0x25c615c826104fd) (w 0xaca1b4c43306d1 0x137a4b9c2b701f2 0x2fc2d6493d927a 0x25de2c887b292eb)))) (q (q (q (w 0xc2c16383d31039 0xcfc37b49798bf2 0x20124bdc41d074e 0x137c1d342dd85ba) (w 0x10742688814900b 0x176c40ac52104fe 0x20661f5881892fb 0x25fe0a888fd0e71)) (q (w 0x56a0f7c23b03dd 0x8ee0ba81790356 0x238a4c0c03702e9 0x5fc0ad48e38532) (w 0x8ec47f813d02ee 0x64c14682b09307 0x23fc09e818102fe 0x261618a8450851b))) (q (q (w 0x24dc108814f120d 0x14841d6833d0506 0x23fc0ba498786e2 0x241c2e581511252) (w 0x23fc0bb49898b52 0x6e4145498b82ea 0x263600988548517 0x25c640d8971056d)) (q (w 0x9740ff498f8ffa 0xb6c38549918266 0x14fc4ac830a9327 0x21524cac41b083a) (w 0x4dc0ff4997862a 0xf544ae413784b6 0x16a413f85bd0afe 0xacc4a6827e92bb))))) (q (q (q (q (w 0x263c08a80fd009a 0xc2c2f385b31036 0x89433b49998ffa 0x5ca4cec0bd1337) (w 0xa242ee812f0b02 0x243c2748547041e 0xc2c19f899b0af2 0xd44ce85a90b5a)) (q (w 0xb0c1b88521074e 0x267e09781728b03 0xa0c4d0c2250d05 0x16044cc833f121e) (w 0x14841d380350636 0x19c4161821f06e2 0xdc41c7838d07da 0x135c15387648b03))) (q (q (w 0x5b43c447658a62 0x1e263ec84d311e2 0x1bfc34b859111cd 0x18fc19387228fb3) (w 0x16442a58567079e 0x239e23385150d8e 0x16041c683e50b1a 0x160633886b506e2)) (q (w 0x1baa2c6c22d0ce1 0x16342c046eb879e 0xb7c24484f48b03 0x122618483d5120a) (w 0x263c4c181150099 0x16cc244874505b6 0x17dc2e785fb0b9a 0xb1c04485f30bf2)))) (q (q (q (w 0xe9c01a831b10aa 0x2f442a49058a42 0x267442a4905920a 0x263e01a831b0cd2) (w 0xe9c01a831b1209 0xe9c10f898f0a42 0x126a482c3710a42 0x54434884ad1046)) (q (w 0x1a3c1128677041e 0x14841d382d90cd2 0x264a411c14906e2 0x176c2eb815b0912) (w 0x15fa0adc1850ba2 0x56c141893710ae 0x1ff40e9881b0c06 0x5e40ba81ab1046))) (q (q (w 0x241400180130032 0x14841d380350636 0x1d120adc21f06e2 0x122618d82db07da) (w 0x152414681830f75 0x13427a81d9022a 0xb7c4c184630612 0x17dc04483710912)) (q (w 0x17a401a8855017a 0x17342f985fb0b9e 0xc6c16385f90b66 0x1f6434a404d931e) (w 0x16ac06040898d1a 0x13d430184628183 0x60e18483d505be 0x1e8c1e7836b0e45)))))) (q (q (q (q (q (w 0x1ad436386c50b22 0x4c00c81790112 0xe9c1f2821f009a 0x1360ad83710a42) (w 0x5d20adc13d02e5 0x26340a888550032 0xc261e78728851b 0xe341c7877f0099)) (q (w 0x199a026c58106e2 0x243a1b5c22d044e 0x8340c18927067e 0x215400c8175041e) (w 0x2f4146898d0a42 0xe9c1b5831b006a 0x60e10f83710a42 0x12262e585f7058d))) (q (q (w 0x19d41e784331125 0x60c116866b0ce6 0xe3c026877f07ca 0x1362c08371071a) (w 0x1c2a0c1c5ad12b9 0x176a2c0c2db029a 0x18c43c445ab933e 0x16ce0e685e7124e)) (q (w 0x173e3108239118d 0x84c274816d08e9 0xab415781eb0486 0x8e427a42439036) (w 0x83423585dd0566 0x5dc0bc814b041e 0x90e4a684bf0486 0xdc41c683f30099)))) (q (q (q (w 0xabe0b2849c809b 0xebc3fd84b708f1 0x23e052808e88f3 0x1a522e8c0111019) (w 0x29442245e987fa 0xe9c01a8789810a 0x13410f83710f77 0x14843dd47fb8a42)) (q (w 0x5e23ddc21f06e2 0x23a406c011002a 0x214141857f067e 0x87c1b883a7006a) (w 0x1a4c3fd88238a42 0x30440d47fb809a 0x211401a8085101a 0x1a341f287d88183))) (q (q (w 0x3ec48945e98bd2 0x1f6605285a90206 0x176c09782db0c11 0x18840b984f5011e) (w 0x9f4140820b041e 0x40c07d83710562 0x168c2d683fd07da 0xd404280a50b52)) (q (w 0xd404287d88417 0x148410f8371074e 0x1343fd85e90f76 0x1f660fb822d0563) (w 0x14841d380351089 0x12c37f889e8ff7 0xa0c40d897290af 0x54448348c78ffa))))) (q (q (q (q (w 0x1fec4638692920b 0xe2c00b80850b52 0xdc41d380350fb2 0x14840fb804d043e) (w 0x87c1b887fa8fb3 0x73e0e785da8ff7 0x7fa3ecc22d0fb1 0x139a463c12d04b6)) (q (w 0x7f40ff81790556 0x2512155c0130032 0xaac0c149458152 0x60e1c788c70636) (w 0x1ff404280350181 0xaae00b89068183 0x208c2bf838b067e 0x2140608283126e))) (q (q (w 0xd43ec804d0cd2 0x87c1b88521074e 0x4b40c781fe8183 0xcfc2a2830a8fb3) (w 0x1a4a2a2c57f0afa 0x1fee3fd81e910fa 0x1be4411c13310a9 0x14841d38035017a)) (q (w 0xe341c7831b043e 0x1fee3fd894d86e2 0x1fec00181830d25 0xdc41d38035071a) (w 0x3020c1c521043e 0x3060608183014e 0x212c0c1c4010621 0x163406047fb8f26)))) (q (q (q (w 0x7fc0cb84be92bb 0x25320cbc1330be2 0x1a0a4a6c6f90262 0x25364a68983844e) (w 0x5e403dc07b0b61 0x7940968484931b 0x304053894c931f 0x89c33e40c192ba)) (q (w 0x2576099898e929b 0x16024c7c2270d09 0x176c2e9823b07da 0x12211dc1ab0fb2) (w 0xc541af458180ce 0xe2c2238117066e 0x16b41f987630c2a 0xdc429083a7006a))) (q (q (w 0x13421afc21f010a 0x15fc19f85e70c62 0x1ee4107815107de 0x5440681750716) (w 0x1eec1af8011002e 0xdc41d3821f009a 0x15f2008c0c10a42 0x4211ac547046a)) (q (w 0x4606083710eaa 0x19fc35883690d7d 0xc6c09888228183 0x24ec2ab84be86bf) (w 0x16b431588550be2 0xd41c6838f0636 0x87c1b88521074e 0x12fe0fe84f103fe))))))) (q (q (q (q (q (q (w 0x4c0ba823b02f1 0xd7c0fe81e7097e 0xd41c6838f0636 0x87c1b88521074e) (w 0x152423184f48477 0x1d142f985f705b6 0x1eac1f68257058e 0x7a40fe81fb0266)) (q (w 0xe3c18d823b0006 0xdc429083a7071a 0x182a001c011009a 0x73a11dc3f907d6) (w 0x16c40ba41cf83aa 0x168c2ed81cf0356 0x150c12c855e83ab 0x1ee03d817684b3))) (q (q (w 0xa1afc0851089 0x52c2ed40038f76 0xc6c42a43f982e6 0x183a25fc38d071e) (w 0x1be21eac3d50472 0x12fa2a4c0a90262 0x155e2a483710fd2 0x23ec1c5831d0ac1)) (q (w 0x155a11dc5a30476 0x155e05f80bd014e 0x3ac2d881150209 0x215418283071312) (w 0xdc4290820b0716 0x2fc05e85a30b7e 0x8b41e7866a81d7 0x1ec0898857113e)))) (q (q (q (w 0x12c1c58855062a 0x2624032808f02a2 0xdc429083a7120e 0x2fc05e85a30b6e) (w 0x14c43c3404b843e 0x16fe335866f0b6f 0x18cc48384d3093d 0x8fc27a45d38b5a)) (q (w 0x1024188423f8426 0x8b433545f78802 0x163434946158d1a 0x241c3f685d28c67) (w 0x1e1e08e81048ba7 0x176c18f819301d5 0xa0413e885502e6 0x82c4b9838b041e))) (q (q (w 0x2f42d183710a42 0x5fc0ad40eb817e 0xc7c483804b02a2 0x14841d38855060a) (w 0x2f42d485cb06e2 0x183a025c21f017e 0x83409e84f50302 0xb6c03d898d08c6)) (q (w 0x3ec04783370682 0x12c1c5810107da 0xdc429083a701d6 0x2f42d485cb0b5a) (w 0x2152025c21f017e 0xac44c4838b060a 0x2f415481d90b62 0x155c026804b017e))))) (q (q (q (q (w 0x87c1b88521074e 0x412075c0110006 0x7ac11b8213047a 0x5442d88075039e) (w 0xc1418f89071312 0x1d62d1838910aa 0x19cc2a585950b6d 0x8b416d86750cde)) (q (w 0x1d41c585e9011e 0x2f402580eb0c2a 0xe9c2ab804d017e 0x4410f83710a42) (w 0x9b40ad404b8006 0xc144b7823b02a2 0xff41c5885500ea 0xe9c2ab804d0096))) (q (q (w 0x16b430283710a42 0x2fc05e85a90b96 0x16aa025c003043e 0x25cc107828104fa) (w 0x12c03ac5a30c66 0x2f405f8557009a 0x90a075c003043e 0x9f412982b501e6)) (q (w 0x16a40ec881b0b62 0xb0431985ad0c56 0x14842ab804d0096 0x87c05e80bf06e2) (w 0x19d2075c0eb0006 0x185411681210dd6 0x40c07d89130bd2 0x16a4075838b07ca)))) (q (q (q (w 0xdc40088557009a 0xc10f80bd017e 0x2f405f807481d7 0x13b42ac4075843e) (w 0x11c4080c21301e7 0x17840ea814b035a 0x1d43f381cf1036 0x3ac1fe838b0fa2)) (q (w 0x2f42d185a90096 0x14842ab804d017e 0x294001821f06e2 0xc10f8557009a) (w 0xa025c76f0007 0x5c1af407587e6 0x45c2d840eb806a 0xc1418a89890892))) (q (q (w 0x5c01a80eb10aa 0x87c042838b074e 0x13400183710a42 0x24a2075c0750096) (w 0xcdc26f85b10ba6 0x1eec2258447022e 0xe2c16185ad0c0a 0x3ac001801100ea)) (q (w 0xd4025804d010a 0x87c1b88521074e 0x14d414e87b28007 0x152c2b386830986) (w 0x164435a40118a22 0x103c06080110097 0x206a008c6c507ca 0x441c6404d83ce)))))) (q (q (q (q (q (w 0x1b1c1b8875506e2 0x2602008c003014e 0xbc0ba40758062 0x1d603a83ad0066) (w 0x4600880a71321 0x97443e804d0565 0x231c18d85e704fe 0xdc4053838d071e)) (q (w 0x44001841d0836 0x444c186928023 0x120c01181a08023 0x1364c786948047) (w 0x1a32060c5970d71 0x1a5a075c5930b22 0x19da060c0eb0182 0xf3c44940eb8fc2))) (q (q (w 0x22e05e808a82b7 0x9a42a480f7097e 0xdc41c681e503f6 0xe94482821682ff) (w 0x44053817e8343 0x5fc09988ee82ff 0x461b887ab0022 0x262a0bfc1510929)) (q (w 0xeb401780330912 0x1d14105c001067a 0xdac34940018002 0x8de116899a841f) (w 0x23a11dc0170e89 0x2684338423d813e 0x2592158c0110487 0xd0611d82db862a)))) (q (q (q (w 0x19a21b5c3f30715 0x135c47a43ed82b6 0x15ac360873f0a62 0x12c35a85150a96) (w 0x12e1a1817f0d8e 0x11262f2840f067a 0x206a244c0bd0f6d 0x4c0bc81d3102a)) (q (w 0xc2c31885ad0032 0x107429080010bce 0x112414189370912 0x56c34b44498a42) (w 0x7b4496848889bf 0x64009817483db 0x1a4a009c8fd0b5a 0x19c42248175845a))) (q (q (w 0xe3c18d83e507ae 0x1a521ebc371071a 0xf5c3624449845a 0x1526116869687af) (w 0x53c018c0311315 0x53c01883ac8aaf 0xc62e385a1017e 0x8ca2d5c4c3028d)) (q (w 0x16de15882070552 0x17ec2e5c15105bd 0x17342f985570026 0x17361838979058e) (w 0x162a2e9c0170a42 0x124c26584f10fe6 0x21522f4c15102fe 0x174c1d68085017e))))) (q (q (q (q (w 0xc1b88521060e 0xeb22e9c0170022 0x1405e88fd0b96 0x185c30c80310c02) (w 0xdc429085d30842 0x172e00b80110006 0x82c1d6808510a9 0x172e2e58305067a)) (q (w 0xf5c1b88521002e 0x174e00180110562 0xf4c19e83fb0bc9 0x185c05280308bf7) (w 0xeb404283d30842 0xdc4290838b0bf6 0xf942fd804b07ae 0xdc429085d30716))) (q (q (w 0xc00882b1081e 0x12244c3404b8b6e 0x25f22dbc5210506 0x16a44b981cd03a6) (w 0x18b42db80bf0b46 0x12241b880170062 0x174e49b85210506 0xe2c2fdc10312b5)) (q (w 0xf5c1b882830ba6 0x18562e684208ba7 0xac42e9804b0d89 0xc42025c0030022) (w 0x152433a45d389aa 0x14c42e988f48a93 0x5c1b885ca8ba7 0x73c0c685e08b97)))) (q (q (q (w 0x25bc0f585c90fca 0xaac13480750aae 0x5c1b880310bfa 0x118c30182de8aaf) (w 0xdc42ab800503da 0xf5c2e583a5083a 0x1b9c2df41ed8a42 0x15242a580c10112)) (q (w 0x12c2e5838b07ca 0x1484001801107ae 0xdc40b585550562 0x1e3419e808e8b7f) (w 0x16fc0a885e911fa 0x3042a485cb0716 0x12c207852106e2 0x442aa82b107ae))) (q (q (w 0x5d2047c16b0006 0x5d60b585550096 0xf940ba83ed0cd5 0x4420783710716) (w 0x5ac00185550096 0x5c43ed81ce82eb 0x1e1a0b8c5a30b62 0x9040ea81cf031e)) (q (w 0x262c10684f50a8e 0x17042d188ff02e2 0x63e2ce85c5000e 0x17744c680f90331) (w 0x84c0a5816f00ca 0x16a427a85470aea 0x4ac3f7869282df 0x14540f1820d02e6))))))))) (q (q (q (q (q (q (q (q (w 0x41403c811c8333 0x12140a5819300ca 0x151c120817902ee 0x63c0cc84f502de) (w 0xc2c18a831d063e 0x17042d683890136 0x19c400b8085000e 0x16b42da85c30c12)) (q (w 0xeb404280bf0062 0xdc40ba801703da 0x4415883d70a42 0x107420d85550096) (w 0x1960b58003011e 0x684109857702fd 0x1a4c139820503c6 0x14540b881730256))) (q (q (w 0x23c20e809b0096 0x1e342ce85c51316 0x1940a8852111fa 0xc00883d7002e) (w 0x19c40b585550562 0x8f41c540798022 0x1940a8878d00f2 0xdc41eb808f083a)) (q (w 0xac400880030a42 0x7ac11f40658aaa 0x73c0cc84f480f3 0x262c2d880790c1e) (w 0x17142d185ad0aaa 0x7740bc408f8b3a 0x4f408281170b62 0x183c12081810472)))) (q (q (q (w 0x23c0a5820d09ea 0x1c2e085ad0aaa 0xeb418f859d0b8a 0x16b415586090616) (w 0x1942088417082a 0x178c1c4809b0006 0x4415880170062 0xeb2003c52106e2)) (q (w 0xdc400380bf0aae 0x105415880110a42 0x19ba003c00300ca 0x23e334867511c6) (w 0x17bc082c7f509e9 0xb7c2fe86050c1a 0x23f424483ad0296 0x1c00280bd010e))) (q (q (w 0x442908371011e 0x105c20a82b1081e 0x84a003c00300ca 0x124c26984f10372) (w 0x16c208ec15102fe 0x105418583151202 0xe2400180650822 0x16742e2898b0026)) (q (w 0x4429088fd0f1a 0x1c158801702a2 0x167c032837106d6 0xc2a003c06506e2) (w 0x5c2d68119130a 0x1144156896e827b 0x41d68211062a 0x17f409e80bf029e))))) (q (q (q (q (w 0x4429083710062 0xc20884150562 0x5c1c48065000e 0x183430f84f482df) (w 0x5c42fe82de82e3 0x21c24483ad04fa 0xdc40b78005017a 0x10542aa82b10a42)) (q (w 0xc0328411082e 0x82427a416f800e 0x21ec40d8621056e 0xdc40b7836a82e3) (w 0x5c4009416f80ca 0x179c00084631226 0xe3c22283ef11e6 0x14841b8816f071a))) (q (q (w 0x10542aa82b10022 0x1c0018411082e 0x265c228416f80ca 0x17441f981190716) (w 0xe3c1f7828c82e3 0x23f43c68171071a 0x194003816f02a2 0x1e29083710562)) (q (w 0xafc18984ad0e79 0x1222032c4650a32 0x16b40a58087020a 0x4162f780170026) (w 0xc2c48f86070002 0x5be2088417082a 0x19cc35e80650d85 0x158407c845080cb)))) (q (q (q (w 0xc5418e806502e3 0x5bc1c480070022 0x44001852106e2 0xc5418e817080cb) (w 0xdac03282b082df 0xbc4c5406586e2 0x23fc4b783ad0066 0xb7c1d6402f80ea)) (q (w 0x42e683ac82e3 0xc2908371017e 0x21520bac8550022 0xdc404f81750416) (w 0xac400180110a42 0x11243394175802e 0x1804017810482ef 0x186430e85c70c1a))) (q (q (w 0xbe00b84210c2e 0xc74017875102ed 0xdc40ba8305060e 0x1c00880030a42) (w 0x218c1c482b100ca 0xbe00386c506e2 0x1d12032c5430f95 0xc208841502de)) (q (w 0xdc445b801707e2 0x416003801102ee 0x5be2c581c90221 0x19d406582a50b2a) (w 0x19ac33386690e2e 0xc2078011046e 0x5d6082802f090e 0x107429f89590475)))))) (q (q (q (q (q (w 0xff41c581750836 0x4720bac00306e2 0x185208ec17f0686 0x185c082811d067a) (w 0x16b44ca80310c5a 0x17441fe838b0006 0x54447e878d0022 0xdc42908175005e)) (q (w 0x1e003801102ee 0x167c1eb402f8efe 0xc1b8802f0562 0x2152003c0070022) (w 0x20642b0831d0002 0x2941fe82650716 0xc2908371013e 0x1772017c0070022))) (q (q (w 0xbc3bf40318502 0x27c000813c805f 0x11441c6838b062a 0x14841b8811907e6) (w 0xc20884150022 0x1c0b5802f0096 0x1e008820e8003 0x25cc0b981b10bb5)) (q (w 0x12ec03a81d50b46 0x158404f80a508e2 0x9943e8877f0716 0x4290837107fa) (w 0x13b42ad402f800e 0x4160ea83f88097 0x168c23484bb00ca 0x4162d18104823b)))) (q (q (q (w 0x414274826d0abd 0x1d408e825908ea 0x254430541058a42 0x168c00187b508e2) (w 0x1e0c04f80a5020a 0x41b883fd0716 0xff42b0411d805e 0x1ec0d6810082eb)) (q (w 0xd140ba80f901fe 0x176c0a5811d0672 0x19409780030b46 0x414238852108d6) (w 0xe2c3c1809f014a 0x401783fd06e2 0x194079826880cb 0x27c052810508e2))) (q (q (w 0xdc41fe87830716 0x5c2017c001005e 0x19600280bd12fe 0x4bc4b781ad0bb9) (w 0x253c1d681eb0422 0x2fc134814f00ea 0x179c2ff80650b46 0x148420a8411123e)) (q (w 0x1ee047867280cb 0x54403c828b1271 0x1e62908461093e 0xc4203dc22d00f5) (w 0x1024047c1231096 0x1a3437f80c10802 0x1e403d86950112 0x17b403cc40f06e2))))) (q (q (q (q (w 0x6142f5807880f7 0x4bc19e896f035a 0x253c1d681eb0422 0x2fc134814f00ea) (w 0x148403d85ff0b46 0xb041618065013e 0x41b8838d0716 0xc008802f000e)) (q (w 0x4bc144890880f3 0x53c03a81eb0422 0x182c2d180bf04d2 0x27c03c841b083a) (w 0xe341c582c30582 0xc2908371000e 0x56c33940078002 0x1a03cc22d0cd6))) (q (q (w 0x4403c407b87e6 0x1c1f2802f081e 0x1e349800300f6 0x249c23085cf09e9) (w 0x4f41d680870b66 0x1e62f3852106be 0x1ee31082531191 0x13d42eb81ef100d)) (q (w 0x1d4235811900f6 0x247c2f38079000a 0xe341c582c30582 0x4008852106e2) (w 0x104420b8415005e 0x161f980070006 0xe2c16182c100c9 0x14000800306e2)))) (q (q (q (w 0xf3c047400587e6 0x1b12032c4010812 0x1435a402f805e 0xbc473800080f3) (w 0x1e401785f700f2 0xe2c16085e5066a 0xc002800106e2 0x24e203dc0110ce2)) (q (w 0x127c0a884cb12a6 0x16444364087881e 0x10242e986c08113 0x164404381230112) (w 0x103c03d83d10d8e 0x401782b10006 0xc9c31f407980f2 0x159c091845b00f7))) (q (q (w 0x1b1c2a585150b22 0xf9423380050d6a 0x103c000802f00f2 0x1600886710006) (w 0xb0c160892b0b6d 0xc20e841b0002 0x1c00282830912 0xe3a000c5210562)) (q (w 0xa0c000838b0bf6 0xdc400382b1000a 0xe2ca86b48003 0x9a2002c2d90759) (w 0x46468800783ca 0xa52017c0a70ce9 0xa742c440798eaa 0x1d4c14a40878a6a))))))) (q (q (q (q (q (q (w 0x42047c00106e2 0x2fc3f2401186e2 0xa0424482b70b46 0x21842ee40c18a42) (w 0x195406080f38f9e 0x11c409d40ff8cc6 0x247c0fc81950b92 0x15842ae831d09da)) (q (w 0x406331865304be 0x3cc15c81ad0569 0x199c342825f020b 0x3040798672823b) (w 0xe2c00b811d0022 0x1a12060c6d506e2 0x3fa079c667117e 0x105448f85e70232))) (q (q (w 0x89416d80170822 0x3fe1b8838b045e 0xc2c2f381190181 0x8a42088415123e) (w 0x1b5400b80ff0202 0x404783710716 0x13b40fc40c185b6 0xdc4060838a81ff)) (q (w 0x99440c40c1811e 0xc744af41018bca 0x190a08ec3710716 0x16a408281150612) (w 0x2ec04280bf04ca 0x26c000833d075a 0xdc4290838b002e 0x8bc32d81010daa)))) (q (q (q (w 0x7dc06080010e26 0x4be047811d011e 0x4097822f0cc5 0x123c2578680825f) (w 0x19fc19e834308fe 0x7e409584710bca 0x157440c84ed09d2 0x199c079825f096e)) (q (w 0xafc06080010caa 0x1484047812f0716 0x11c448c40f386e2 0x22fc12f819503f2) (w 0xe34050800703ca 0x3a20a7c3710716 0x454322805d079e 0x48c13285a9020a))) (q (q (w 0xeb405d8085017e 0x26c2908371067a 0x19ac08080010ca6 0x30400080f3029e) (w 0xdc41c6838b002e 0x23c08e808f025e 0x3ce1e788e880bb 0x19ca080c48b02b1)) (q (w 0x4bc1c6805d014e 0x3fc2ae405d86e2 0x97c082c47101ff 0x197a08ec671117e) (w 0x4ac247847f095a 0x17940fc833d0686 0x157440c84ed09d2 0x22fc12f84b7063a))))) (q (q (q (q (w 0x47415f86530cba 0x14841b8838b025e 0x8a4000808f0182 0x1d4c339405d80ba) (w 0x1761b8805d025e 0x62c298829f02dd 0xa9c43340c18f5a 0x4be153858a823b)) (q (w 0x53e11780010cc1 0x2ec07088ed0759 0x5664b5866681c3 0xeb433782d905f9) (w 0x18405f82dd06b6 0x27c329813d08a2 0xb0418580110232 0xe2c15f80010a42))) (q (q (w 0x10541b8814f071a 0x19b2008c08f0822 0x53c0ac801112d6 0x119c1a04011811e) (w 0xe2c20a84110022 0x461b8808f071a 0x212c22c87930305 0x19ac2c883cf0246)) (q (w 0xe3402e80a7081e 0x460088371029e 0xba02ec11d0181 0x53c1b8838d0022) (w 0x29c10387128023 0x4600880010daa 0x8bc32d408f87e6 0xee402e409f8002)))) (q (q (q (w 0x8bc060c6630b22 0x27c09183ad0176 0xff41fd85e5067a 0x103c000852106e2) (w 0x23c00883d307ca 0x4f61fe8010823b 0x47400883f30cd5 0x56e091886c82b3)) (q (w 0x103c09e86730b22 0x4740ac801107ca 0x196c114867c823b 0x1a320acc08f0002) (w 0x79443e816f8462 0x4047865b02b2 0x171409d4159823a 0x5de1e7887482eb))) (q (q (w 0x19520c0c12302b1 0x1bd20c1c66306d2 0x40c1418f8002 0x8a404486848307) (w 0x103c1fe81810306 0x2260ac801107ca 0x4ea080c10109e9 0x183c2e284f508d6)) (q (w 0x99c04585ad0b3a 0xe3c00c825701ee 0x29c1fe86f903f6 0x474044800703ca) (w 0xf4c000852106e2 0xa6c0c540898022 0x8a4343408b8542 0x47600080f78cca)))))) (q (q (q (q (q (w 0x8bc332413b8112 0x60604481598002 0x19d40f2887d09bd 0x4ec04786b90302) (w 0xf94044813d0d92 0x1e2008c40f0022 0x13d203cc00106e2 0x2262d6846b07aa)) (q (w 0x23e21c84410621 0x7f40fd81390111 0x1bc0244089871e 0x20403c406f82ba) (w 0x414a40798022 0xdc43c4838c8277 0x25cc0d58212827b 0x12ec2ed813d0502))) (q (q (w 0x157418e84ed10aa 0x29413285a30ac2 0xe341c587cf010a 0xdc429083a7006a) (w 0x30209ec3fd043e 0x1644219812300ca 0x87c05d822f0cc6 0x4ec09e8001013e)) (q (w 0x3ca04fc01100f2 0x2ec1c681230136 0x27c329866b043e 0x4403c800106e2) (w 0x1644219815a8183 0xf9404f866b0ce6 0x4409d813d0182 0x6425f407980f2)))) (q (q (q (w 0xe3c1c681fd0112 0x3063c08078813f 0x243209dc0a700f1 0xe3c00c81930112) (w 0x2f437c81fb071a 0x63c0f28007043e 0x14841b8813b0182 0x22603c80110002)) (q (w 0xd4060c25d11b1 0x4f61b8838f071a 0xe9a0adc7930621 0x4410f8521027a) (w 0x1e404483710276 0x1994118869680f3 0x562044c0790002 0x1e4017813b80f2))) (q (q (w 0x47603c811c805f 0x2f40fd825f013d 0xe9c01a811d03ca 0x19d410f83710a42) (w 0x4404480790276 0xa240804011805e 0xbe10a82170aea 0xae203cc3cf1169)) (q (w 0x53c3384089831a 0xaca080c86b013f 0xaca08ec57b09a2 0x4dc13f89090faa) (w 0x13b40f38019058e 0x148412e887d03fe 0x17cc2f38389013e 0x106c20e831b0bb2))))) (q (q (q (q (w 0x40437a87530022 0x40604f800106e2 0x27c0608945071d 0xdc429083a7006a) (w 0x437a8101043e 0x3044a2838c8183 0x14841d38035013e 0x306080821f06e2)) (q (w 0x180c27a848b05bd 0x85c10a85d50aea 0xbe20e83a5005e 0x7f418d80190e71) (w 0xeb405e80a7071e 0x148420d841d005e 0xdc400381e50002 0x6060809f0022))) (q (q (w 0x168c2ed82890a89 0x8d400c81930b5a 0xe2418d88d903fa 0x1d5c10f80bd0e22) (w 0x1c0f285210002 0x30404f801106e2 0x604f83710ea6 0x226a008c78b0931)) (q (w 0xbe31f8567064e 0x23d204fc1bd092d 0xc42060c4d50a62 0xd1c178410185ca) (w 0x126a09bc2ff0606 0x7242c7413b8996 0x64390413d8222 0x13dc2808480829f)))) (q (q (q (w 0x576402844682b3 0x4ea0abc1570e75 0x641c7413b85b2 0xc20c0c1fd097e) (w 0x130c381403184fa 0x63e098895c8307 0x1eca0ccc8870521 0x6862a5858706aa)) (q (w 0x6ae0ff87190be1 0xa9c39f81830f59 0x67c0a341838f66 0x11ec2d58480828f) (w 0x514240419f8a22 0x234430241bd85a6 0x14841b8838d02ba 0x13dc27d809e82bb))) (q (q (w 0x14f4089856b057a 0x243c2bc844f04f6 0x249c19a833f066e 0x5741f283ef07ce) (w 0x1d1c10f82d9006a 0x15cc2908371082e 0x5763cf8660813f 0xc442a684010ad5)) (q (w 0x1ad41e787931096 0x27c090815d0a22 0x120204fc0010946 0x72638782bf1292) (w 0x119404f824f014e 0x4251815d0a22 0xc4204fc6c10462 0x6643d981a107ba)))))))) (q (q (q (q (q (q (q (w 0x14c43708703065e 0x73e0ae85110d8e 0x1ea40eac4d7109d 0x73c0ae86c70332) (w 0x404f86c10462 0xd449e409f8b1a 0x87c2238085014a 0x105c1b8838d0e8e)) (q (w 0x1b1c2cb86b507e6 0x1982042c09f0b26 0x4254809f8462 0xa440ea4085810a) (w 0x1c3a0e7c7a904ea 0x75600086f908de 0x1d22042c0850d25 0x129c3f841dd8596))) (q (q (w 0x4ee0a4813a83db 0x11520f7c0cb01d1 0x1f82104c3610862 0x23c3f0420b881e) (w 0x83e1428636841b 0x159a10fc18f03f1 0xf841c2407b80f6 0x7d42d7824d012e)) (q (w 0x96012832c812f 0x1dca0fac3c30f09 0x14bc47e42378782 0x8ee28e86f68473) (w 0x22aa0bbc12702ed 0x14640de423d8a52 0x5fe296817e837b 0x24ca11fc5250999)))) (q (q (q (w 0x14bc4b442418a52 0x37e06f80e0849b 0x2482070c52f11b5 0x10cc0c1425984d6) (w 0xa2e091884a84db 0x56a146c347092d 0x100401742959096 0x48c14a402f8a9a)) (q (w 0x13fc2848220852b 0x126c1a684e08537 0x57c024806f0602 0x13541ac404985d6) (w 0x154074406f8882 0x57e254866080ab 0x1d1c120813b0afd 0x9740e4413b882e))) (q (q (w 0x19c400084a3014e 0x11942888085044a 0x40ae815f0d82 0xc5420887448393) (w 0x11443b180170672 0xfcc08c838b071a 0x574233808506e2 0x1644136429f8002)) (q (w 0x1b1c298829f0d6a 0x574288815f0d82 0x72404282a90466 0x109c22c426d8002) (w 0x48c14a829f8802 0x158c3a74295879e 0x2242150c51107ca 0x5da155c64f0f46))))) (q (q (q (q (w 0x228a0bbc2ab0ada 0x5dc33042b186c2 0x4ec35a82950542 0x724341826d0506) (w 0x1444360846503ba 0x128c1b8815d02be 0x3a042c0850002 0x8a4042417785d6)) (q (w 0xbfc05e80048393 0x75400382bf0302 0x128c29083710e1e 0x1ad41e781e50002) (w 0x21403086710ede 0x21411781c90d06 0x140538670800b 0x882002c085045e))) (q (q (w 0x109418840078116 0x22e09981aa810b 0xf240cf80270389 0x119425682cf0dda) (w 0x100c2058310804f 0x13e02785808303 0x1b1a0d5c2930341 0x18f436941c98416)) (q (w 0x19d20eac5130a96 0x9ec15286971182 0x594175804e8417 0x9b603a8844809f) (w 0x16a2149c4ab0be1 0xb5424142958262 0x862150c5130982 0x177209fc465027e)))) (q (q (q (w 0xf6a10cc25304c2 0x1772161c41b06ee 0x7ea165c25704ce 0x2240ff42d383ce) (w 0x1b3c09d408984b6 0xdc1d4413b882e 0xde29780bf042e 0xc4216dc3c9112d)) (q (w 0x4b407042d585aa 0x1e52070c1e50266 0x24c2096c0bb05b2 0x52c3a542dd86f2) (w 0x83c15942df8512 0x13c327420f918e 0x88413d82b5022a 0x78c00780cf02ca))) (q (q (w 0x2cc12e853903f6 0x1982027c09b015a 0x44c09386390f46 0x59600f80e9019f) (w 0x594007812300f1 0xdfc0e280cb0452 0x14377804f0f4e 0x89c349404f8d6a)) (q (w 0x2494007404f809e 0x13e027867080f3 0x1a0a024c4b10091 0xf2c024416590e6) (w 0x2b405980e5001e 0xc44013802e8093 0x165c22f88eb114e 0x144c07180490466)))))) (q (q (q (q (q (w 0x9e02783cb080e 0x714074801f001d 0x14c1e587a706fe 0x9c09183cb01d2) (w 0xc8c1a58310803f 0x3140648078804f 0x1f1a00fc01f080e 0x7c35a4049817e)) (q (w 0x4cc3bd87ae803f 0x1e604d87b0809f 0x316289808b0c4a 0x4cc312877703fd) (w 0x3962ef881681c7 0xb2c04e80a30b51 0x1eba184c04905fb 0x14d40d5431b83ca))) (q (q (w 0x4e605181388357 0xc7e0ff81e90fbd 0xc743eb824f03f2 0x4cc478894f096e) (w 0xe5a191c00508ee 0xc9e289840306fa 0xc4420584c10da5 0x85c05d805d0882)) (q (w 0x89c34181e502a2 0x221c16783270242 0x148428983230d76 0xcb6056800e8647) (w 0x188a19ac1e511ed 0xb14226407980f2 0x4c26585f90b16 0x4d4239824d093e)))) (q (q (q (w 0x1294290815111e2 0x44c330801388c2 0x119c263891b0456 0x12dc37383e5000a) (w 0x17209ac5310d82 0x54448a80bb0242 0x221c115866102be 0x132c36081350d76)) (q (w 0x684341858b0a62 0x102c188820d0882 0x9cc37387d70806 0x148428982990ce2) (w 0x152c15388d4826b 0xb7c18486f88457 0x11e2126c52703ca 0xf343e142a78f62))) (q (q (w 0x198402786ba85bf 0xc261be885e809f 0x117c01788a70621 0x101c28983cb0252) (w 0x229c1848310805f 0xf2c203812908be 0xf2c09488ea8613 0xa3c038810e8683)) (q (w 0x9bc3d481250862 0x1282038c30f04ea 0x43e26c816305da 0x1c42b5850710bd) (w 0x1c8a038c4070a26 0x144c2a5807b0796 0xd040174163880e 0x10bc060402f880e))))) (q (q (q (q (w 0x206c03a85a88183 0x13cc0f381e9002e 0x4cc3d7862503fe 0x18e4147c5210956) (w 0x244a176c11904ba 0x73415b43418432 0x25c21a2c3410502 0x21421a6c4130bce)) (q (w 0x24941cd80e906fe 0x24940868355879a 0x7b40b6881086b3 0xae4248821882db) (w 0x179c30881d91112 0xc6423942198232 0x12ac2308219062a 0xd7e290880a8433))) (q (q (w 0x12416e8287043d 0x21640c7421f83ca 0xb7410f81f90092 0x17c03f421f83ca) (w 0x574127804e80ff 0xc42027c671096e 0x31435d428785be 0xa1a062c15d049e)) (q (w 0x13c2b385070a9a 0x1bcc1cc404f8a26 0x131c1958287816a 0x9de1398277000a) (w 0x153418882c9050d 0x13c13982770ace 0x19c2027c513000a 0x18fc2838661018a)))) (q (q (q (w 0x1a4a062c513061a 0x13e02780c504e6 0x31614b84db1109 0x190c0ef806d0035) (w 0x111c089811706b6 0x1ea4062876b0896 0x195c0c0826f04ea 0x1b620583e50746)) (q (w 0xa44062c4db0b15 0x1b1c0efc2750f52 0x794075426f8622 0x1a3c33486970f5e) (w 0x93c207841704de 0x77e22081de81d7 0x7a42b880a304d9 0x1ebc0ff84f303ca))) (q (q (w 0x1afc33a826f8266 0x93c290831103be 0x1a3c137866883bf 0x15c400b826c84df) (w 0x1ebc0ff84f303d2 0x7a610f86250266 0x9bc0ef86710d76 0x3ae127852101d6)) (q (w 0x23e26d808f025d 0x434429836f016d 0x2d437987290176 0x105c22581170c92) (w 0xc4439f808f0d2e 0x102c03680eb04e6 0x1402783e50806 0x1e4045404f82ba))))))) (q (q (q (q (q (q (w 0x8b433a406d8a26 0x1afc25b850700da 0x144c37083af0ad6 0xa6409082bc80f3) (w 0x1b1c38184c7033a 0x198403c840b0a26 0x1ac03f407982ba 0x1e603c869280ff)) (q (w 0x12dc35d806d0ce1 0x15ac0ae8507075e 0x39c1cb408f8a26 0x8b404740b7873e) (w 0x131a047c04f0cc2 0x93432340e79236 0x7a4099817900ee 0x1aec0e58521082e))) (q (q (w 0x39c2b4854f0ce2 0x1de08982bd044e 0x1aec23a81330ce1 0x14f42748569096e) (w 0x1da073c4170afa 0x112c22380e704f6 0x102c11684170a42 0x574289808f07ca)) (q (w 0x1de02780790cc2 0x1b433480b5054d 0xebc2b584b70a0e 0x15a2036c68f0a26) (w 0x94263839d0a0e 0x1f404180210336 0x19241e6805f00d6 0xc44089811706b6)))) (q (q (q (w 0x100c205844b088e 0x105c03b806d07ca 0x144c027866100f2 0xa8c17d402582ba) (w 0xf3402f836f009f 0xa3c338406d85be 0xae433080778d76 0x1e8c1ad806c80f3)) (q (w 0x1b4c31f832b0572 0x113c33086c70a96 0x9412785210a26 0x132c0b686c080db) (w 0x1b4c2c58765096e 0x198435d86c70e7e 0x9ec03c806d081e 0x93c01282b9056a))) (q (q (w 0x1cfa036c0250232 0x1dc3638311018a 0x112c13d840f0cc2 0x46412782b9056a) (w 0x1b41f284030816 0xd34330406d804a 0x1ff4227831706be 0x1b408c8077882e)) (q (w 0x14c4360406d804a 0xaaa009c5890026 0x1a0c009827b00fe 0x69c20781c906b6) (w 0xc442258451033a 0xcbc1f28403098e 0x152c381856b096e 0x144c00286bb0d8e))))) (q (q (q (q (w 0x46403b81190cc2 0xc8a009c02500da 0x73c33886c1079a 0x198434986c704e6) (w 0x54405d8914804b 0x1b04090811102be 0x162c29884cb06ae 0xc4434181990342)) (q (w 0x6a036c5210d26 0x21c036401b823e 0x1b62a5844b081e 0x79436080bb11ed) (w 0x1a0c298844100ba 0xc440cc81ab0342 0x148403681130d26 0x1c0c26084c30cc2))) (q (q (w 0x15ac20183e50026 0x9601285130a96 0x1b1c01281350d25 0x1b61b7884c804b) (w 0x93203cc2cf016d 0xdc16e8235031e 0x148420b821f03ca 0x1a0c2c6866100fb)) (q (w 0x43c188407f844e 0x1a4c03f8024810f 0xdc14a81f8804b 0x148401882dd03ca) (w 0x1fc106868280ff 0x130415c81d3056a 0x2264338407f8da6 0x94009807f011f)))) (q (q (q (w 0x1fe4148661049e 0x1e8c05d811f00b9 0x57c0a882b9122a 0x162c29884cb0d82) (w 0x144c0ea822b0b12 0x38202ec54b0cc2 0x7e413e809d0146 0xae40e682b502ca)) (q (w 0x4ba05bc68303ca 0x2dc338873f09b6 0x174201840b0622 0x1fc20781c90d06) (w 0x198412780250a42 0x17601281190d8e 0xc5c13f835f0c25 0x74c0ec82b5089e))) (q (q (w 0x198412784170572 0x176012805d0232 0x72c3d1806b0035 0x140c1e688808037) (w 0x18e433886df0306 0x46428980050036 0x1144225840f06b6 0xc441f284c30cc2)) (q (w 0x46438184c10806 0x144c363854b0ad6 0x94009805d00ee 0x4e35a80250232) (w 0xb1200dc2bb0105 0x960cb86250146 0x13b418c88090c4d 0x17613389170526)))))) (q (q (w 0x1436f812106b1 0x40c01240778a26 0x18a42fa8077032e 0x20041af85e70c16) (w 0xf9400285550d76 0x1b41aa402587d2 0x4a036c3cd0736 0xc5c3308443004a)) (q (w 0x1a4c0ae844f0896 0x111c161805c804b 0x7a407e80f901ea 0x1a4c400858d0a42) (w 0x110c00985550d76 0x96012815d0cc2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6980034645),(1,141304358510688),(2,16979255381),(3,9076622340864987152534),(5,1040455223477985427),(6,116560313360519),(8,628947897455209185316324098214),(9,9445872499604613038167),(13,77681158625057286393020552),(15,76776124638478873618284631),(16,66800826099900788803485832),(17,604186074244249544311061151885),(18,626466576509190086432205234240),(19,131406270963909),(20,108312298430598),(23,9445872501804441968833),(24,1819489987813892140),(27,423386197420032007),(30,999917878961578119),(31,113260906021007),(36,4353823444802960957447),(37,68726724984883),(38,138546787123254),(39,534852968345640470794467991634),(42,7969714098256210960517),(49,10134634628),(50,140754468741341),(54,604181237950378011467809800279),(55,1148544912465641617),(56,77380587539285588236165313),(57,67102983767830900373586054),(58,35667148993257142550298631),(60,1099004217925476562),(61,77380587633871626778149073),(62,4685909891718528278569),(64,53332622876737),(66,1148541615004565708),(67,74357461319995124302078087),(68,292763115857379348),(69,633901772789241148365995319316),(71,125908847075380),(75,41543324348218522390642658449754120375),(76,7748447747163028619411),(79,1581096),(96,1148557008704381135),(97,84024698282161779601981458),(103,1013402285940154421),(108,999917878961954963),(110,972895731106373767),(111,8560172038749244022866),(112,1764713253186938012756388855562244),(113,544758907138607916221928480809),(114,4095636594410358423596),(120,119859586490514),(121,1013402835629555860),(123,139646432886824),(127,563000534983155748),(128,119860459266183),(130,37782953708079374922121269),(134,1237124),(142,7423676388583081251012150938812476),(150,950368932916543575),(155,70126184012817578937352326),(156,55528894382085),(157,70126220505421030774784055),(158,631424986976103888759909777558),(159,8560329707623531487365),(163,851279296895164548),(167,3136216737647807332357),(171,255033179546521786635035754500),(172,1112516666678870180),(173,77380587521267341637304480),(174,15302197353),(175,11275149415),(177,9445881522747793481941),(179,105014636109975),(183,123156644495424),(184,807172572689274220084423999494),(186,14315123785353289572356),(187,127006948868228),(191,4058752127206894788649),(192,139103053717710),(194,216057927548972),(202,563000534513369133),(207,626467786025566774630070681732),(209,130307430383781),(217,531454995955310607),(219,990910679573176468),(222,1044961022799421573),(223,9076843046387410083975),(224,123709488226454),(226,9335065929974743072916),(235,222853690697250030531020988462),(237,14462468055461750177808),(238,9335151507164830122189),(240,572022030372397118),(246,486445391383175204),(247,972878135564599432),(249,468429892288651341),(250,127008694296791),(260,1153045214430691535),(261,7084410012450690154528),(263,314456417236903333564894052358),(264,34088551759894),(268,2393579379407945917350593104977961),(283,122060220833975),(284,47832447107091),(285,69827377872990),(286,571992890495377430),(287,572024229798355023),(288,572008833883758630),(289,442420),(291,15101280465),(292,9076897086833086128283),(293,192970331111500),(300,8389304373),(308,391858251249369095),(325,140752589619407),(326,74357719601440902302277839),(333,1130507972356915350),(334,140200551833772),(335,9445872500154771898528),(336,9335083949870810767524),(343,74357498236005667501957255),(344,1013430876934627488),(357,222105442885678),(361,32989308690452),(362,1031444175731146949),(365,1031448024491663508),(366,531476438915145747),(367,139102516822221),(374,3726679199886302683177),(382,274748717414916102),(388,77380587539285588236157121),(389,224306412503116),(395,53332622811168),(397,454896551404675113),(399,207996898736437491427413622790),(403,1139531116745236676),(404,9002984002601856114836),(406,117107988676740),(408,123709488275639),(410,4353895502397200211990),(416,14905261975772753895456),(418,1819489987276906528),(423,9076770979996205965462),(428,1098999269652955284),(434,123709689569425),(460,990910679573102740),(464,77380587534781988810170516),(473,999917878962077846),(477,631423777755100336306609701014),(492,1040450275608510614),(542,1108004270019068111),(571,463926291520200745),(589,1071984270166769830),(626,35667149065308140458000406),(627,69825297104947),(642,9261364533069014925476),(681,140204578291884),(703,69826371108926),(706,77380661420849021262217422),(710,1581108),(719,53332018872340),(720,216055242866692),(721,218254266122244),(722,414377898519330836),(723,213858904293420),(724,222652312633348),(733,292179843464115450011937980420),(734,69827176415294),(749,217707194990636),(751,224854020571180),(755,222657145061452),(762,3252549),(763,139103322218702),(769,3318087),(773,217709342736460),(776,405368501919383568),(781,69218973125734253294755900),(786,3837377668281373466665),(791,117111210000518),(794,1139534415078260870),(795,18135842856281025699545094),(796,35737685065760),(797,8560329705973257527462),(800,32989040254996),(869,572025880072405054),(870,972894631594852533),(871,69825297276990),(872,531458844581601302),(875,9408852906269715611798),(876,17114521813),(877,69827377725500),(878,9002984003701568602245),(879,9999908916),(881,1013430876733325493),(882,292766963879641105),(884,77077323035185857238147232),(887,14563410004),(888,14563410006),(890,4295409704),(892,30240126828564),(893,9076798002144061571255),(894,9003024536647971258573),(896,572025880072536126),(898,15101255815),(899,572025878461554743),(900,69827377872958),(901,3320765255823988736044),(902,118210855846020),(906,1044953874564694152),(909,1013428677844189334),(910,9261373529272213880982),(911,1139534415481462938),(914,68727664771125),(915,69827377766453),(916,118757323341969),(917,121504424476732),(918,571992890495352870),(919,9335097462319832539309),(920,45633759518740),(921,201766424133708),(922,4095636601008770613294),(923,9445881522749001547998),(925,2140029502323630850052),(926,76171329691790631067287748),(927,139100905971886),(928,69827377766465),(929,32989040255012),(930,3689754181594427990020),(931,572010484829143110),(933,531458844581601318),(934,571992890495377446),(938,53332018872373),(940,563000535318700052),(941,563017029335531597),(942,563000536661000252),(943,14295408774),(944,1035953270835454006),(945,53332622876704),(947,68725651243059),(948,563000534983155732),(950,53332153114644),(951,53332153114677),(952,68725181423666),(954,554007631661555782),(956,9002984003701568995476),(958,2109620692289712716710386317246500),(959,68725315903508),(961,68725181661204),(967,8781695141208258961583),(968,9445746396616225038496),(969,9445872500154570481824),(971,972891882009985093),(972,69827377741886),(973,8302021240249378193558),(974,9408852906269715513494),(975,15301681193),(976,8560329700476370092167),(978,56631627399206),(981,68725181661237),(983,454896551270432809),(990,140204712845505),(991,3837386691973973729321),(992,7969930302377627287687),(994,69822679752751),(996,1108007568553975958),(998,972895730905170070),(999,68725651284027),(1001,9408965508355497582782),(1006,1040453574210543826),(1009,38387232159441056772317225),(1013,4353900032388126400519),(1017,860252403705200678),(1019,486445941273698372),(1020,968378385771675814),(1021,9445872500154906116256),(1023,141304359002176),(1024,141295700901952),(1025,130857387729111),(1031,127008023158934),(1033,3837386693623241170985),(1036,68725584339004),(1038,50583642480708),(1039,138553499295951),(1040,68725987065888),(1042,14967038156),(1043,463926291654434857),(1045,119861197504711),(1046,8560262142083711697029),(1047,1044953874766020741),(1048,4686035998007800373303),(1049,7969930297429825085575),(1050,67103352950434537419497510),(1051,8523395679932774531204),(1052,4021840609817492029444),(1053,269901155104287026273338302525),(1054,463906499438460975),(1055,4353895502396998729735),(1056,1148538315999994054),(1057,563017030878896181),(1059,571992890830938144),(1060,9445746397715736682656),(1064,9799016580),(1066,3689691126247949647876),(1069,572025878663045180),(1070,9076770979996407218326),(1071,1031448024491663570),(1072,563000535318634528),(1073,68725181661252),(1074,34088551882774),(1076,120960574963893),(1079,81922005327925),(1080,35737685082132),(1083,1148545463832297679),(1084,53330676531260),(1087,46733606707253),(1088,1031443076219551892),(1089,8523368657784919343254),(1092,436884902143926289),(1093,9076798002144061571207),(1094,139102651064525),(1095,8560262145932002394247),(1096,35738289045521),(1097,9335065933273747882177),(1098,81917978796085),(1100,125908847075509),(1102,35738154827793),(1104,15369674899),(1106,571992890830938160),(1108,972891882010476677),(1110,15503909011),(1111,1062977070777794597),(1112,7969961827575153590407),(1113,972895727750643848),(1116,9076622340864584368191),(1117,9076798003793396162710),(1118,1108005919353659542),(1119,563009333223759925),(1121,7932955736241568268438),(1122,292763115588943889),(1123,292763115857453076),(1125,562985691710398496),(1126,47834460635158),(1127,38386715538020300621275180),(1129,563003285440069692),(1130,77380587633871626241040558),(1131,563017029805056045),(1134,68725987065921),(1135,125908511531156),(1136,9335178535359059173437),(1138,73753035317191154398240964),(1148,14429642884),(1153,17047142519),(1157,138549807513654),(1160,572017632325853246),(1162,35667370430758766541848598),(1164,247606143699950350403966746630),(1166,454899300049502253),(1169,120960574849172),(1170,14765695109),(1171,3763541157889266212870),(1175,81917643251765),(1177,4686004471159463534630),(1178,382843356084346900),(1179,38387232159450402621153321),(1183,68726725238869),(1184,122060287959238),(1185,122060220711062),(1187,69827377856572),(1189,14942326625993236824068),(1190,123158255108150),(1191,463926292795170823),(1194,30829748429675369062522886),(1195,105007723020320),(1196,563017029469773901),(1200,4538430527368699109414),(1201,418867754385711137),(1203,14647106637931078631428),(1205,53332018733109),(1206,968366839355850900),(1210,15089828495700107870212),(1211,9408979023552627589310),(1213,4686036009552672604239),(1217,1581110),(1224,454899300049428500),(1232,1482806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc3d7831f0c49 0x6e035801a80bb 0x155403bc4171001 0x962218013004a) (w 0x21a203fc2dd12e9 0x20e19b83a706de 0x222434182810681 0xc5c2f38611044a)) (q (w 0x46422583e9089e 0x19c404182ed0ce2 0xf94227866105da 0x148401281190896) (w 0x179c1a282428107 0x2de08c845107ea 0x1ca402480bb02e1 0x86427884ef079a))) (q (q (w 0xc6418a864f08e6 0xd1430185e706ba 0xbb408c86df0486 0xbb405b85210956) (w 0x10543308025000a 0x9635d80830822 0xb3c44c8925033d 0xdbc029804e8093)) (q (w 0x22841cb804f801e 0x144c16783cd124a 0xd6c22583e50a42 0x40417d4083889e) (w 0xeac01a8926816f 0x1dc0414035874e 0x9422180130aaa 0x1b7c03e898280ef)))) (q (q (q (w 0x1484400841700da 0xc441ad801a80db 0x1b41f2840b088e 0x1408b864f00be) (w 0x200420b81130a26 0xf3416783270aaa 0x110c00986610d26 0x44200dc077004a)) (q (w 0x2684341820b0196 0x179c035811f068a 0xaa433083110c9e 0x10441f4844a80db) (w 0x1f642882fa80ef 0xd6c492804f00f1 0x1484225844f07ca 0x13e45083cd059e))) (q (q (w 0x18e404481cd0c6d 0x26c016825d0107 0x22641cc800f0ce2 0x22841e682cf124a) (w 0xd1431c82428113 0x198403685e703b2 0x1ca4096839c80db 0x47c035802105f6)) (q (w 0x1b41ae864f00be 0x102c228831106b6 0x1484330808907ca 0xb3c1e6832700ee) (w 0x13c20a8417081e 0x9628980250036 0x92027c2cf1245 0x258a00dc01b0232))))) (q (q (q (q (w 0x8c400d402581fa 0x63413e873a80db 0xae415a8015035a 0x9740f2864103f2) (w 0x32e1178670818b 0x312073c06d0d25 0x148416e81e5006e 0x32c00d403781ce)) (q (w 0x1a0a01bc037018b 0x6c01b80eb8452 0x1b408c8692806f 0x12cc1814037806e) (w 0x1b603082cf079a 0x77207ac0bd12cd 0x6342ef40f98a16 0x7e4185828104fa))) (q (q (w 0x18e412e83f5056a 0xdc208841503ca 0x76a07ec45101ce 0x4060eb818506ba) (w 0x7e4140827d031a 0x79431c825d056a 0x105400d816b01fa 0x46407380370822)) (q (w 0x6c07580c501ce 0xb3c0bb82fe8037 0x4fc1e680611142 0xc4407c82de806f) (w 0x1b419382ff068e 0xb3c28983cd00c2 0xc7412e805c818b 0x39e099847703da)))) (q (q (q (w 0xba07cc01b0d69 0x1b7a017c6930b2e 0x26c00286bb0116 0xf24203815f0742) (w 0x19c2045c66101f2 0x1a0c4a7822501ce 0x1435d86c7126e 0x22c2c8802f02be)) (q (w 0xc42045c0f90cc2 0x1c418440e78412 0x39a038c6930b2e 0xc9c28985670982) (w 0x217c28383c9059e 0x39e07c808b080e 0x7ec10782ad09cd 0x33c22b840f0112))) (q (q (w 0x3c016824704ba 0xf2436f86c7124a 0xb6c04d885f06fe 0xa840a3856e8113) (w 0xbec17283110982 0x22640078053048e 0xb3c1938513124a 0xdfc28585070792)) (q (w 0x222067c40710be 0xf241678327000a 0x39c2c88071080e 0x1b0433080f90116) (w 0x1c400d816e80e3 0x3d441f402f805e 0x9f401885db0b52 0x144c44a83588113)))))) (q (q (q (q (q (w 0x1c406584070246 0x1c407580f9005e 0x1c425980c4805f 0x10bc042402f805e) (w 0x7c2c8816280e3 0x6e07c802f0036 0x7e2b781a30409 0x7c31a80870e7d)) (q (w 0x1434285837d0592 0x1b8c0e285030a0e 0xbc28983cb016a 0x6e07c801b080e) (w 0x7e0a282d70905 0x33c02485630025 0x119428982cf08f6 0x6c01784ad006e))) (q (q (w 0x10ac1e183b08027 0xbe1f8855c8037 0xec201bc11b0dc9 0x1cc41c6404989fa) (w 0x109c1ff8456810b 0x14009869e810f 0x5640a2800e8117 0xecc17982f51176)) (q (w 0x22c03d86ab0e0a 0x9e408380ed08aa 0x69422c812501de 0x1534200856b0ace) (w 0x1ec38f86aa80f7 0xed4355407b8116 0x13dc27e83e3020e 0x11642a6808b00f6)))) (q (q (q (w 0x29c49a407b8802 0x1a24009868a818b 0x39e08a88c4819f 0x15ea075c2e10761) (w 0x147435740ed92c2 0x10a41e180ea81df 0xf0c214884881d7 0xec428584a081eb)) (q (w 0x108c03d40f98a6e 0x12627b804881fb 0x56a00dc5330035 0x4a407a83c501fa) (w 0x13fc38e40f58b2e 0x14cc215897681fb 0x41e0e886108207 0x43e33d80050cf1))) (q (q (w 0x45600280130d35 0x211a08dc24b083d 0x97c42d412d8232 0x28405485ba825f) (w 0xd5c1dd413583ca 0x4fe088853306a6 0x42a0a3c3750719 0x1ce1d9807306a6)) (q (w 0x16920acc4050f21 0xffc22c415b87e6 0xf14066871a82c7 0x125c0e184e082cb) (w 0x7943b8416d893a 0x5c61f2872482df 0x222a0bbc4291115 0x4a437441798846))))) (q (q (q (q (w 0x1ee2c8807a8307 0x61617c88e50e79 0x1eba059c0b30739 0x9ac07f418f8ece) (w 0x764132889c832f 0x66e21188ba8333 0x211a059c2d10165 0x20ac1db419d84ca)) (q (w 0xdec44687c9086e 0x23e441b419f81b6 0x15fc22282b68343 0x6ae17b83988347) (w 0x10320e2c53b0df5 0x19c08541c9864a 0x73e20789408217 0x1ca20e8c7eb107d))) (q (q (w 0x70c24e41d3819a 0x14dc1738465095a 0x250a0e1c4dd09c2 0x16442841d585ce) (w 0x77e06683d883b7 0xed20f4c2ef1105 0x101418841ed8a6e 0xe5c01483e28413)) (q (w 0x82e2a885848053 0x162446a81c70e6d 0x71c270420d8a96 0x8e0118332841f) (w 0xaba077c52101dd 0x126210cc53905d6 0x25c10d829d041e 0x87404c421f8a72)))) (q (q (q (w 0x1e3c0e382208133 0x87a0e3c53902c2 0x18ec1108351048a 0x14640f884650a72) (w 0xe0c1bf8507030e 0xcac2644095812a 0x80410ec48108fa 0x1464232809704e2)) (q (w 0xe0c1bf8507030e 0x86c04a8498812f 0x2562328539012e 0x143c2a980110c75) (w 0x14e423281f1012a 0x460c381890a32 0x4404c82030439 0x25428782490a9e))) (q (q (w 0x7c42328539030e 0x99434440118a32 0x14f42ad855907fa 0x2bc04886c50a1e) (w 0x12dc0d282050446 0x62c0a0872f08fa 0x7c4232853902c2 0x83a04ac0110a32)) (q (w 0x244110850f0b06 0xd4428c81f1011a 0x119404a84990c76 0x694102408d8a72) (w 0x24628c814108fa 0x2440c580d5038d 0x7c42328011011a 0x3c23282188023))))))) (q (q (q (q (q (q (w 0x12b423281bd0022 0x23612c86948023 0x6bc1a183d30e69 0x147415985bd0af6) (w 0x1b6c29f88430642 0x8a4330409184be 0x6b418c870a812b 0x1f3c15c82b50ac2)) (q (w 0xc84399409790c2 0x147436d855b023a 0x14fc2ae83d30a7e 0x26638487990686) (w 0x156a057c19b06c9 0x35613182b30322 0x1ea08ec15f0d81 0xf3c145407b884a))) (q (q (w 0x57e28881dc8283 0x7a03cc51700f1 0xf2437e401f8a32 0x5e61c0817882c3) (w 0x1fa09fc441027d 0x14b448a407f8a5e 0x62629681d0830f 0x222083c10703ad)) (q (w 0x1eac36240898a56 0x8b41b880050ce2 0x61415f88628317 0xdc400288cd05b2) (w 0x21520c2c0010946 0xff41c58561063a 0x2f405f8265014a 0x143628371030a)))) (q (q (q (w 0x62c1e7869308ce 0x4434184650a32 0x408e815d0ce2 0x1436283710f06) (w 0x3fc25b88ae814b 0x97c15f8389117e 0x1b143d580a4817b 0x37a052c00506e2)) (q (w 0x26c1c580f3057e 0x128c1b8877f07fa 0x2fe05285210002 0x1405f822f0ce5) (w 0x190448540bf814a 0x96434a825d014e 0x294002818b017e 0x76444840a58246))) (q (q (w 0x24fc41d881c817f 0xdc418383eb1032 0x37c236881c81bf 0x37e00083eb127e) (w 0x3ce2a083d30ab9 0x47634480a50d15 0x57600280130d39 0x1aa20c2c53b0d01)) (q (w 0xcfc11d415d82ba 0x6e424a418b867a 0x109c0b141918362 0x12a40a884e482c7) (w 0xffc42f41a58a3e 0x3340ea41ad86fa 0x6f61e381d28373 0x1b8a044c83d0111))))) (q (q (q (q (w 0x20d20e3c37d07fe 0x1b5a0e8c7e305b2 0x74e1e280c70706 0x20b20ebc4a50fed) (w 0x12f449f405b80b6 0x23720ecc62b0616 0x25c22841dd882e 0x76204bc3f704ca)) (q (w 0xa042d341d98bbe 0x80608c809683e3 0x742101c5f5058d 0x74614181510952) (w 0x22ca105c30f0415 0xcec467420f8246 0x1904367857904ce 0xe442758373062a))) (q (q (w 0x111c28e80a70eaa 0xa7c188421987e6 0x5dc188421b8f26 0x5440c3417782f2) (w 0x61e06881e882f3 0xd620b897b0069 0x7a603888490621 0x3a10ec4350415)) (q (w 0x1f140dd421f8e0a 0xa240d984cf02aa 0x198418d86ba82ab 0x63a0d9c96d11be) (w 0x1aec33081bb87ca 0x3c46f8231124a 0x88e06380d10ebe 0x11c4114c31d1071)))) (q (q (q (w 0xe2c0ca80ff0ac2 0xbc3b484eb0152 0x27a017c1e507e2 0x1aec1fb86c5031e) (w 0x7ec095809b0c36 0xbc34f83cd0e86 0x1b1413586c503ca 0x22b4173807c805f)) (q (w 0xf1c0ef407d878e 0x55a0c7c75506de 0x148c36882170362 0x864363415783ca) (w 0xedc1d98533081e 0x1c2a0d8c75506de 0x1b1a0efc155047e 0x63c36081df0f7a))) (q (q (w 0x95c3aa84eb06e6 0x29c37c86410326 0x22c35581e50626 0x1ffc10e42178a46) (w 0x128c240421d8a66 0x1aec0c484f70a02 0x103c16085a91176 0x55410c81df0596)) (q (w 0x6c4415821d0d8e 0x6436081570176 0x64c12b818f057e 0x13bc1ba83730256) (w 0x1be4320839109d6 0x79405383f30eaa 0x148c04586ab078e 0x3a0aac2a9042e)))))) (q (q (q (q (q (w 0x344063875f0dba 0x11dc04f40c7878e 0x237c3bc86bb057e 0x31c40786c1078e) (w 0x75c47086408313 0xafc16783950d76 0x63e04d86c10a26 0xc9c17d83490621)) (q (w 0xba41d980fd031e 0x203c0c4875f00a6 0x1a7c289888d018e 0x22c35583c702aa) (w 0x5bc34f402f805e 0x88c0d940c787fe 0x9ac0b7869f0ebe 0x4a407a82e90d8a))) (q (q (w 0x24bc1cc40f58d6a 0x31c04382f301fb 0xac2043c26b079e 0x31e09483cf0e56) (w 0xc4420282c901f9 0x14fc1358087018e 0x1a7c1e781290d8e 0x21e04586c5014a)) (q (w 0x1c40f483ff0305 0x1a7c043800302b2 0x4a407a86ab014a 0x18a038c6b5079e) (w 0x13e407483e30126 0xdf443783590356 0x224c22b86c5124a 0x109c1e783ff0252)))) (q (q (q (w 0x2940b286aa80c7 0x18e031869f010f 0x21e35a8071010d 0x1ad4001815903d1) (w 0x4a40b882b08007 0x1b1429f86c5079e 0x1d7a063c1410b2e 0xb2417d839900a6)) (q (w 0x31c1888367080a 0x21c34f80030d8e 0x4a41e7807100c6 0x6da001c02f0d6a) (w 0xf3c05a802f880a 0x1c606b81c080c7 0x67a001c0030b19 0x22c3624087877e))) (q (q (w 0xe0018982818f 0xee023803b05f5 0x11e290851f0d51 0xba06bc2590d31) (w 0x894338402f8792 0x3f600e800e81eb 0x21a08ac1150d49 0x2bc22b40878a76)) (q (w 0x38a057c42d01b6 0x3cc04b40e38376 0x126c0138300812f 0xcc09a402785fe) (w 0x8f43a681fd026b 0x5060f282830a52 0x79410a81350425 0x55606687cc826b))))) (q (q (q (q (w 0x1e82037c2e300dd 0x91c417416f837e 0x60e132866282e3 0x9e01c8043004d) (w 0x1a2a01cc1830cad 0x7ea021c689000a 0x7940ce86db01f6 0x9f40f840fb84ca)) (q (w 0x4de16881368307 0xe6a0c4c5330415 0x153420185130052 0x63e16a83968053) (w 0x168c48c84b90c15 0x150404e80a304d2 0x1574320856109d6 0x64e0f2826b032a))) (q (q (w 0x64c2ae83370ee9 0x5520cec52304d6 0x22c20aac2e1078e 0x47c02a419f85c2) (w 0x6ae27c850480ab 0x2444367848d0e8d 0x6ce068880e8363 0x19c205ac0b50ce1)) (q (w 0x7dc05c41b7840a 0x2ae05586708173 0x19c2058c0b10ce1 0x146c33841bb8a2a) (w 0x75e28c8670837f 0x8ca0a2c1450ce1 0x1b3433841df83ee 0x360fb800c83d3)))) (q (q (q (w 0x8a00fc01f0ce1 0x44338402383ee 0x71e0e386708023 0x1fea031c0630ce1) (w 0x110c37841f18b2e 0x10c422d41f183e2 0xf3c10d41f786c2 0x4942cb81f103ee)) (q (w 0x1b2c1a1811a824b 0x7fa08dc53f0af6 0x64a0a7c0a9029e 0x674223419387ee) (w 0x64e1fb8193082a 0x117412381f50311 0x145c0c741898856 0x25820c7c3bd06f6))) (q (q (w 0x22a403e419d89c6 0x59c2c7407d85ce 0x21dc26a84b101f2 0xec428585070766) (w 0x217207cc2e70a6e 0xcb20b3c2e91066 0x58427b8167124a 0xf0c1b382c906f6)) (q (w 0x1e6c188402f805e 0x34417483c30382 0xbc49280ad001e 0x5dc3178398815b) (w 0xdec056839b09ee 0xf8a0b0c3c3005e 0xc4421188bb0126 0x13dc27c80eb02c2)))))))) (q (q (q (q (q (q (q (w 0xf0c01780ad0736 0x1c4188402f86f6 0x1c6017840507fe 0xe5417d803d01f9) (w 0x24e0018692807b 0xf41ce82d1043d 0x91c41584290092 0xffc1bd83c30622)) (q (w 0xbe038802f080a 0xf620084091055 0x12610984f10f7d 0x4c0878227019d) (w 0xcc434240718746 0x2b635086b70d5a 0x89c3448331019d 0x19e4017867a819f))) (q (q (w 0x21c33e40cf819e 0x2b406786a50d36 0x1c40018694819f 0x143624071819e) (w 0x33c092894c819f 0x16a075c071009a 0x1434461816902f6 0x3c123831105ce)) (q (w 0x36445d83b3076a 0x36c1e187050382 0x10c346842d0a76 0xe1c02680eb0cee) (w 0x6a4142828900e2 0x14b4024404d84f6 0x60c0ba404982a2 0x97c05e88d280b7)))) (q (q (q (w 0x1322038c3f10eb2 0x69c01540bd8aca 0x77a015c1430906 0x1b12075c06d0006) (w 0x1324241812b01fe 0x3f635585170026 0x1a5207fc25d0d15 0x4ac12e8125832e)) (q (w 0x3fc00984c90906 0xc341f2851701fa 0x145c285802b009e 0xbec172875f001e) (w 0xdec45081db059e 0x3ae0758227079a 0x51400f80bd036d 0x3c027802b01d6))) (q (q (w 0x145c18682e50ebe 0xf3417d850b0a1a 0x7e16788a103b6 0xe42258415012d) (w 0x179a015c6590cb6 0xd14132841501e6 0x1aac34186b50896 0x44c2c686930056)) (q (w 0xf9420580e90d8a 0x3d404780b500c6 0xdf4188831300da 0xdec00f82f1008a) (w 0xb3c17d8303095a 0xae45081db079a 0xe4c074812103bd 0x89c0924039879a))))) (q (q (q (q (w 0xe609583e50072 0x9740ef89570441 0x120c08980390552 0xe4c205832f01d2) (w 0x11401d850d0a06 0xc0c256837b05e2 0x76c1e682cf05f6 0x7c18885170056)) (q (w 0x1b428588a106fa 0x7ec02586848073 0x9ac342404b8c82 0x8e40c880e0812f) (w 0x1b0c0a8804904ae 0x1be443781310d5a 0x11c04d80970cc2 0x140c003804b06f6))) (q (q (w 0x1314260809b0a1a 0xe40278023096e 0xbc401d80450056 0x12b416c801f0622) (w 0x1b418182fb0946 0x142c1e682cf0a2e 0x22840ed837b06fa 0x1c12381c8800f)) (q (w 0xfdc3b4401f86fa 0x8e36286b504d6 0x91c00f804f0136 0x1aaa00fc37d000e) (w 0x7c1bd802b8026 0x1aac00981c8803f 0x1c123801f011e 0x207a003c37d06f6)))) (q (q (q (w 0x7e192836d0056 0xbec17281810045 0x91c05b401f803e 0x1e416781ad080a) (w 0x2cc450800f00a6 0x8e28b83cd000e 0x8201cc3630f81 0x42a01dc2fb0082)) (q (w 0x7241ee83df0192 0xe40c0811f0076 0x14c04d83cd003e 0x6041ee81c8803f) (w 0xba40cf83b305f6 0x7c02983cd01a2 0x3c011888103d2 0x145c1e680b31142))) (q (q (w 0x1e167800700f2 0x1144100833911b9 0x7e1fb855d0a82 0x1d0a011c24708a9) (w 0xf140e24039831a 0x10605380848077 0xce3a580330da1 0x212022c4ed0329)) (q (w 0x402024c0a704ba 0x414469404b8f8a 0x13e1f8825f117e 0x10ac2c8807b0045) (w 0xa7c12340238786 0x4a41e7859708be 0xa32032c59700ca 0x26c438406d8696)))))) (q (q (q (q (q (w 0x1ee141809080f3 0x23e35180050d5d 0x19f433c80a50cf5 0x25e173801a8123) (w 0x762059c0f50cf5 0x14433040b78eb6 0x2f6456800e80a3 0x20aa064c25f125d)) (q (w 0xba41bd888d0052 0x19ec009810e8053 0x38629d88b881a3 0x3e2075c3c902b1) (w 0xf0c0c440f38876 0x3f64ac80ce81f3 0x1f2019c5230065 0x37c067407d878e))) (q (q (w 0x2be29d80ae81bf 0x198207fc4b10cc1 0x15c330406180c2 0x32e065866080af) (w 0x5a2080c17d0cc1 0x5ac25a410582d6 0x47e0b581de8217 0xbfa01ac5270069)) (q (w 0x1a22090c3c700c2 0x1d2092c68f000e 0x1760fc805d09e6 0x22fa03ac1bf036d) (w 0x47c030412987e2 0xf3409b413181d2 0x80c2ed40098012 0x41209bc8c71322)))) (q (q (q (w 0x20bc007406780ce 0x11940e1834b02de 0xb9c29b8803095a 0x12ac12f80e2820b) (w 0x13c43f987d28287 0x14b40bf87bf0996 0x22b4082414582a2 0x744207824082b3)) (q (w 0x5c37c416182a2 0xcf41d540198032 0x133c3804167875a 0x29c0ad4169850a) (w 0x4243ce415b8266 0x40c011803d0786 0x1a4033402381f2 0x58c2188310807b))) (q (q (w 0x11641ff824680cf 0x3a034c3c908ba 0x4f2028c05100ae 0x15e29a843f054a) (w 0xc402d894b02ad 0x254342403184fa 0x190404d820e80b7 0xf1402880950cf2)) (q (w 0x17dc106405183a6 0x40e26587d281f3 0x25433b896b0cf9 0x42443f86928213) (w 0x4f605d81568213 0x16a011c5910045 0x42443f802304b2 0x424011808c80b7))))) (q (q (q (q (w 0x97c350405b80b6 0x42612e8688811b 0x21e404e818d0061 0x1d0c00a81190c72) (w 0x25433c81090c82 0x16c34e869b0d12 0x8c04680508063 0xc602d86890062)) (q (w 0x1b12028c96b0d69 0x294355405b84b2 0x4260188051011b 0xc4084804300b5) (w 0x46403b40318d3e 0x27c01880ca80ef 0x3cc38a83108063 0x3fc03083c71082))) (q (q (w 0x19da084c03105ce 0x1a2c34a80950326 0x424028868d0086 0xe0c013800e8213) (w 0xb9c04b879d02e2 0x242013c3c303ea 0x9c221809510fe 0x47401880ff0212)) (q (w 0xc407f8109004e 0x3e2013c0cb013e 0x14c42c881bb0182 0x9c34f40978856) (w 0x1aac3de8692804f 0xfa028c051000a 0x4fc088829b007a 0x51201ec0db00ae)))) (q (q (q (w 0xed41d9850705b2 0x2840a340578a66 0x146028805a8143 0x1a1409182a50079) (w 0x14401380230856 0xf0c02b402384b2 0x10ac01183350176 0x9c254851f00a2)) (q (w 0x6e4028808d0d82 0x12b40af4023887e 0x1c4049403d88ca 0x33c35a84a30f3e) (w 0x8c35580a50002 0x9ec0814023804e 0x1460a8821102f2 0x16e06683c700ad))) (q (q (w 0x14416c85070035 0x15c05d842b034a 0x8c121401b8856 0x204207805a80a3) (w 0x1a4c35a86c10952 0x2104166831080af 0xb9c079807d0342 0x1144207835b078e)) (q (w 0x15c1f981190102 0x9c34980510d6a 0x3d2028c0230b1a 0xf0c00d40578046) (w 0x15200dc6c10952 0x6643278055819a 0x10ac1e281a10162 0x8c00d80970d8a))))))) (q (q (q (q (q (q (w 0x9c02880570d06 0x17e200dc0030d26 0xb1c20a816700fe 0x1cf400b83130e8a) (w 0x37c1c582bf0eda 0x75c23280110d06 0x12ac3cf83f10d82 0x1435a84a30952)) (q (w 0x29400080cf06e2 0x8c00d86ab0a42 0x4a2002c69f004e 0x19da008c1950452) (w 0x4cc02e40178b1a 0x8e36c80048037 0x7e08c8265003d 0xdec1e080b50651))) (q (q (w 0x38c3474027837e 0x15e1f986a280a3 0x16e41c880190b41 0x79401980c3026a) (w 0x38427340198142 0x6bc072405b83c6 0x108c214818e80bb 0x1f645e831080e3)) (q (w 0x16ea03fc4530605 0x2360f2809d0146 0x8dc214820900e1 0x25e12e812c80e3) (w 0x42050c3310d61 0x2a412f875d009e 0x7f2008c3f10eb2 0x1af2027c1f905fa)))) (q (q (q (w 0x22443c40a3800e 0xcc4aa40a9813a 0x30e0ae86c28183 0x1ab206dc5370309) (w 0x1a2a070c6c90046 0xb4a079c6970046 0x34434240f984a2 0x96c01c88a481a3)) (q (w 0xa0c060874c8073 0x1aac01186c68183 0xbe017869e8207 0x133c0a6804d01d9) (w 0x15e2026c4a90a3e 0x3b6267814d033a 0xf2403480eb00cd 0x1a600286a280cf))) (q (q (w 0x412022c04511ad 0x1b40b6400b8016 0x1f740d0850b105e 0x2a036c2e70a6e) (w 0x27c349400b8786 0x794046887081d7 0x1a0c019c2830066 0x3ac081851d012a)) (q (w 0x41604f868a811b 0x1a0a084c0950cf5 0x1ec0494129812a 0x4a404680130d8a) (w 0x23435a80a50d3e 0x4c06486c4827f 0x2494168807e8193 0x324074407f8796))))) (q (q (q (q (w 0x48c033807f021a 0x1ad405280690796 0x4a407f8061011a 0x1fe36080eb027e) (w 0x6cc09082d10179 0x32608480ff05ce 0x3241d1801f01a1 0x32604a848700fe)) (q (w 0x7b2090c19300fd 0x1fa094c3c106f6 0x25e0648487012e 0x121c09fc1210d89) (w 0x25c08180130192 0x25c04f80f2812f 0x48404f86948193 0x121c06481218026))) (q (q (w 0x32604b86f5012e 0x48624380970241 0x121c03f87270191 0x25c09086f48193) (w 0xe6c21e81808243 0xdec29b81870ebe 0x1a5434585130782 0x27c0648121012e)) (q (w 0x1a8c0088696812f 0xd2008c1e5000a 0x1a2c1b880df01fa 0x4429f807b0d12) (w 0x72c0da81a28023 0x4ac07c81010182 0x1a640a081350032 0xe4396813b0292)))) (q (q (q (w 0x1b14021808f0506 0x1fc03080ff0022 0x79404b8005090e 0x209403640118a46) (w 0xb9c38a83c7000a 0x441e3806101fe 0x19e2008c09f012e 0x4404a8677025e)) (q (w 0x66243807f012e 0x25c008800501ed 0xd400c86c4806b 0x6404a810e8033) (w 0x6604f80970022 0xf1c066815500f9 0xb9c01cc715006b 0x36c1e3806101fe))) (q (q (w 0x4624380110032 0x4c402287cf0279 0x2741038113004a 0x22200cc25f0c82) (w 0x6415c88cb031a 0x19043a18015013a 0x97c1e681e5112a 0x56009813f0d26)) (q (w 0x97443881390151 0x6634a81e5123a 0x4e404e808910c9 0x97409886410176) (w 0x247400c86b50246 0x5434a80a3112a 0xf340f28207027e 0x1a0c081809f0026)))))) (q (q (q (q (q (w 0x2540684015812a 0x48c2cc8066804b 0x1c9c35a80130ae6 0x4c2022c09f002a) (w 0x6405d86b50246 0xf3434a8895047a 0x27c00980d10146 0x5400880450186)) (q (w 0x111408d4019812a 0x1b6c3cc832107a6 0xa0c12f82b5128e 0x4402380150212) (w 0x11600c81050032 0x6400a80470065 0x9400c81050022 0xc43634015808a))) (q (q (w 0x1c9c00cc011002a 0x24407d811c8063 0x6400a80310d6a 0x105c0d882408063) (w 0x1e409840338506 0x1bbc0f2823d0176 0x10c01981150246 0x1b1406180cf01a2)) (q (w 0x6400a80110062 0x35a008c095013e 0x1a6200cc011002a 0x9400a801110fe) (w 0x27c02140118032 0x5400880190d8a 0x209401483b28023 0xdec1e080cd05be)))) (q (q (q (w 0x441d1808c802b 0x7141b7859e8023 0x4200cc763081e 0x50c3284025823e) (w 0x6f412e80370c9a 0x1c06e875f010e 0xa6012837b0022 0x5240a9805b009d)) (q (w 0x1a4409987a501da 0x4428e880f024a 0xb6411b840f070e 0x94069853b10ba) (w 0x25ac34f40298052 0x29c00c40318052 0x34c3948649022e 0x6ac2cd85688033))) (q (q (w 0xafc12785110982 0xe44042868f0256 0xfcc0ad86950b4a 0xd400c809b0e4e) (w 0x14ec01180310d12 0x660148011004a 0x21c05081430159 0xe8c0088387000e)) (q (w 0x39c3254029840e 0xc606980110e52 0x4dc01e804d0d65 0x264435b814f0d62) (w 0x3e412c825d018a 0xa434d80310136 0x9429d80350626 0x6600c868d0022))))) (q (q (q (q (w 0xa6289882101c1 0xc635180570081 0xce35180570109 0x103c18880290651) (w 0xe8c1bd8237069e 0x97401880d30a76 0x22f401186b90232 0x34c00c83a301e6)) (q (w 0x20a014c0250a76 0x26c008875f005a 0x46412e803304ba 0x3cc35c80290136) (w 0xf1c01183a30032 0x8c2cc84588033 0x42014c42d078a 0x124350402d81ce))) (q (q (w 0xcc401483e50db6 0x64091825d004a 0x48c0ed80e88053 0x10b41e280cd01b2) (w 0x1fe41a9803e8063 0x36403980f10222 0x8403585f68067 0x7401980af06ca)) (q (w 0xc400680b9006f 0x36401d819b0a1a 0xa4012853b0662 0x48c0668165078a) (w 0x382014c019085a 0xf9403585f70ed2 0x7405783650042 0x26c00680b90066)))) (q (q (q (w 0xec018819b0a1a 0x9429d833101b2 0x48c216802904ba 0xf141d18165019a) (w 0x1c4028401d8032 0x4413582590d12 0x34c29d819b003a 0xda010c019078a)) (q (w 0x3434a800f0a1a 0x8406c803b0336 0x9429d83310062 0x5940668123085a) (w 0x3600c83c5003a 0x223a007c0590179 0x1b0200cc4a300a6 0x1c5200ec0110952))) (q (q (w 0x6400e800f05ce 0x3429d84a3006a 0x3600183c7004a 0x1aaa007c0030049) (w 0x79c3be4019801a 0x6c3d7830509e2 0x18e405181cd0266 0x1dc12e8119003e)) (q (w 0x4c00885210002 0x6e35a80930032 0x26c093805f03dd 0x28c01689910ca2) (w 0x6400980110d2a 0x6c00780030796 0x38c00386ba801f 0xf2c008800f04d6))))))))) (q (q (q (q (q (w 0x64000869f0036 0x44003879e8003 0x22c00c40018002 0x406b400f8d8a) (w 0x1c9c007400d801a 0x443b786a28023 0x3c0008005001a 0x64052869e801b)) (q (w 0x6000800d0d6a 0x32a006c28302c1 0x4ac03a400f8002 0x52c396817303c6) (w 0x93c12a805d01ca 0x1c2449b809901aa 0x4600082830a7e 0x2ca00cc02f0d55))) (q (q (w 0x407a401b8002 0xb640e78932803b 0xa0c25481510fc6 0xf1c0ac86c10043) (w 0x143638007000a 0x14481800f000e 0x24c34186ab000e 0x1b1c41880c6804b)) (q (w 0x1c00280250d06 0x1c34f40258126 0xb600080aa8053 0x18a017c0010161) (w 0x40e340318002 0xd600080b48067 0x9a00bc001002d 0x3434940018002)))) (q (q (q (w 0x1ad43558065078a 0x33c3628025001e 0xa406781030052 0x13cc0f580b6801b) (w 0x1cb40b4818b01aa 0x14fc0a887e30506 0x1436384a90a5a 0xc349800708ce)) (q (w 0x36014800d001e 0x1aaa012c0250d69 0x1b0400280a50016 0x1c014800d004a) (w 0xbc02a40078d06 0x74003400b8342 0x543a086c4800f 0x1a42006c6ab0d3e))) (q (q (w 0x3c09482d9104e 0xf0406688250766 0x5c344868b0002 0x36003800d0d1e) (w 0xb6425587e30d65 0x20941d9800f0252 0x1ac400083c1019a 0x1a6c352868d000e)) (q (w 0x1b12000c00d0cfa 0x74000400d803e 0x10640f981068003 0x94c0408451056e) (w 0x7841f98119025a 0x147435d80178506 0x9634180070002 0x98412984190095))))) (q (q (q (q (w 0x4b40408451056e 0xa0c0f083f30232 0x943cf80010a3a 0x18401c4027800e) (w 0x12ac29b82e7078e 0x128c013867f0ec2 0x9635a8007004a 0xbc1c8870d0f2d)) (q (w 0x6f402f809b005a 0x111c08b835b0c92 0x9e1e383f30896 0x75416c88130d21) (w 0xf1c013840f0766 0x12ac00380cd0d1e 0x1a3433b868f01d6 0x740038001004a))) (q (q (w 0x3c2558016804b 0x15cc077868b0d4e 0x1c01286a50002 0x600180250036) (w 0x7743494017818e 0x1ad40018001002e 0x5e00386ba8003 0x2fc327842d0015)) (q (w 0x41e280210d82 0x1aac007851d0506 0x6e00e86828017 0x42005c0930016) (w 0x5c2558707083a 0xd4063800f0016 0x2c00080a50d3e 0x1aba000c0930036)))) (q (q (q (w 0x340008013002a 0x1ae435180030d2e 0x8c015400b8002 0x1a2005c00b0d8a) (w 0x7c349400d8002 0xc006800b0d6a 0x600086c68017 0x22008c0190015)) (q (w 0x1ca4037810d0216 0x1a4c0cc864f00be 0xc4400880130d8a 0xcc01a80030062) (w 0x8c00584430dde 0x34003800f0002 0x140004003870e 0x6))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h56 h58 h60 h64 h76 h79 h92 h100 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 Z1325 92),Z2358,Z3647⟩,⟨Z403,Z1558,Z2591,Z4058⟩,⟨(R u14 Z689 14),(R u100 Z1869 100),(R u121 Z2936 121),(R u14 Z689 14)⟩,⟨(R u21 Z1046 21),(R u121 Z2102 121),(R (R Z3236 u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1393,(R Z2406 u15 15),Z3769⟩,⟨Z469,(R u79 Z1596 79),Z2646,Z4122⟩,⟨(R u79 (R u76 Z809 76) 79),(R u37 Z1913 37),(R u60 (R u57 Z3002 57) 60),(R u79 (R u76 Z809 76) 79)⟩,⟨(R u85 Z1108 85),Z2169,Z3319,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1467 21),(R u79 Z2428 79),Z3872⟩,⟨(R (R Z533 u12 12) u15 15),Z1729,Z2796,(R (R Z4150 u56 56) u120 120)⟩,⟨Z927,(R u37 Z1971 37),(R u57 Z3111 57),Z927⟩,⟨(R u85 Z1167 85),(R u76 Z2253 76),Z3446,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u14 Z1514 14),(R u57 Z2490 57),(R (R Z4030 u56 56) u120 120)⟩,⟨(R u92 (R u76 Z601 76) 92),(R u100 Z1796 100),(R (R Z2856 u117 117) u120 120),(R u92 (R u76 Z601 76) 92)⟩,⟨Z980,(R u100 Z2042 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z980⟩,⟨Z1222,(R u101 Z2320 101),Z3545,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1352,Z2369,Z3663⟩,⟨(R u1 Z420 1),Z1571,Z2606,Z4068⟩,⟨(R u79 Z756 79),(R u37 Z1879 37),(R u121 Z2941 121),(R u79 Z756 79)⟩,⟨(R u85 Z1066 85),Z2135,Z3260,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u92 (R u76 Z1428 76) 92),Z2413,Z3816⟩,⟨Z479,Z1606,(R u60 Z2656 60),Z4126⟩,⟨(R u76 Z822 76),(R u101 Z1936 101),(R u57 Z3012 57),(R u76 Z822 76)⟩,⟨Z1129,(R (R Z2192 u44 44) u171 171),Z3325,Z1129⟩⟩,⟨⟨Z139,(R u85 Z1490 85),(R (R Z2457 u44 44) u176 176),Z3903⟩,⟨(R u79 (R u76 Z543 76) 79),(R u100 Z1749 100),(R (R Z2803 u117 117) u120 120),Z4167⟩,⟨Z936,(R u101 Z1986 101),(R Z3129 u53 53),Z936⟩,⟨(R u85 Z1171 85),(R u100 Z2260 100),Z3491,(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z334 79),Z1518,Z2547,Z4035⟩,⟨(R u76 Z613 76),(R u100 Z1800 100),(R u57 Z2923 57),(R u76 Z613 76)⟩,⟨(R Z985 u81 81),Z2052,Z3206,(R Z985 u81 81)⟩,⟨(R u57 Z1245 57),(R u14 Z2333 14),Z3606,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1362 u28 28) u155 155),Z2383,Z3689⟩,⟨(R u65 Z441 65),Z1583,(R Z2616 u179 179),Z4072⟩,⟨(R u79 Z775 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2977 121),(R u79 Z775 79)⟩,⟨(R u21 Z1080 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3293,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u92 (R u76 Z1437 76) 92),(R u79 Z2417 79),Z3824⟩,⟨(R u76 Z499 76),(R (R Z1627 u28 28) u160 160),(R u100 Z2683 100),Z4133⟩,⟨Z897,(R u101 Z1940 101),(R u121 Z3036 121),Z897⟩,⟨(R u21 Z1140 21),Z2217,Z3351,(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z175 76),Z1501,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3916⟩,⟨(R u76 Z547 76),(R u100 Z1753 100),(R (R Z2829 u53 53) u56 56),(R u76 Z547 76)⟩,⟨Z945,(R u101 Z1996 101),(R u121 Z3143 121),Z945⟩,⟨Z1190,Z2276,Z3500,Z1190⟩⟩,⟨⟨(R u79 Z346 79),Z1533,Z2560,(R (R Z4046 u56 56) u120 120)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1817 u97 97),(R u57 Z2927 57),(R (R Z669 u69 69) u78 78)⟩,⟨Z995,(R u57 Z2067 57),Z3210,Z995⟩,⟨(R u121 Z1265 121),Z2341,Z3613,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1366 u28 28) u155 155),Z2390,Z3754⟩,⟨Z455,(R u79 Z1589 79),Z2642,Z4114⟩,⟨(R u14 Z793 14),(R u37 Z1908 37),(R u121 Z2981 121),(R u14 Z793 14)⟩,⟨(R Z1102 u150 150),Z2165,(R (R Z3312 u120 120) u124 124),(R Z1102 u150 150)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1456 21),(R u79 Z2424 79),Z3866⟩,⟨(R Z510 u78 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2770,Z4140⟩,⟨Z903,(R u37 Z1960 37),(R u121 Z3040 121),Z903⟩,⟨(R u21 Z1144 21),Z2221,Z3424,(R u21 Z1144 21)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u14 Z1510 14),Z2484,Z4024⟩,⟨Z554,Z1765,Z2851,Z554⟩,⟨(R Z959 u17 17),Z2009,(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z959 u17 17)⟩,⟨Z1199,(R u37 Z2296 37),Z3519,Z1199⟩⟩,⟨⟨(R Z376 u136 136),(R Z1547 u78 78),(R (R Z2567 u58 58) u178 178),Z4054⟩,⟨(R u14 Z683 14),(R u100 Z1865 100),(R u121 Z2931 121),(R u14 Z683 14)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2080 57),(R (R Z3232 u64 64) u191 191),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2346,Z3641,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u92 Z1328 92),Z2361,Z3649⟩,⟨Z404,Z1560,Z2592,(R (R Z4061 u56 56) u120 120)⟩,⟨(R u14 Z690 14),(R u100 Z1870 100),(R u121 Z2937 121),(R u14 Z690 14)⟩,⟨(R u21 Z1050 21),(R u121 Z2106 121),Z3252,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1421 92),Z2409,Z3773⟩,⟨(R u14 Z476 14),Z1597,Z2647,Z4123⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1932 101),(R u60 (R u57 Z3003 57) 60),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1109 85),Z2170,Z3321,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1470 u157 157),Z2435,Z3900⟩,⟨(R (R Z534 u12 12) u15 15),Z1732,Z2797,Z4152⟩,⟨Z928,(R u37 Z1972 37),(R u57 Z3112 57),Z928⟩,⟨(R u85 Z1168 85),(R u100 Z2254 100),Z3470,(R u85 Z1168 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1515,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4032⟩,⟨(R u92 (R u76 Z603 76) 92),(R u100 Z1797 100),(R u57 Z2919 57),(R u92 (R u76 Z603 76) 92)⟩,⟨Z981,(R u100 Z2044 100),Z3198,Z981⟩,⟨Z1235,Z2325,Z3546,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1353,Z2372,Z3665⟩,⟨(R Z429 u137 137),(R Z1577 u15 15),Z2610,Z4069⟩,⟨(R u79 Z772 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2942 121),(R u79 Z772 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3261,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z87,(R u92 Z1431 92),Z2414,Z3817⟩,⟨(R u76 Z488 76),Z1608,(R u60 Z2662 60),(R (R Z4129 u56 56) u120 120)⟩,⟨Z883,(R u101 Z1937 101),(R u57 Z3013 57),Z883⟩,⟨(R u21 Z1130 21),(R (R Z2193 u44 44) u171 171),Z3326,(R u21 Z1130 21)⟩⟩,⟨⟨Z141,(R u85 Z1493 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩,⟨(R u79 (R u76 Z544 76) 79),(R u100 Z1750 100),Z2806,(R u79 (R u76 Z544 76) 79)⟩,⟨Z941,(R u101 Z1987 101),(R u121 Z3132 121),Z941⟩,⟨Z1182,(R u76 Z2262 76),Z3495,Z1182⟩⟩,⟨⟨(R u79 Z335 79),(R u14 Z1519 14),Z2551,Z4041⟩,⟨(R (R Z644 u5 5) u15 15),(R u100 Z1801 100),(R u57 Z2924 57),(R (R Z644 u5 5) u15 15)⟩,⟨Z989,(R u100 Z2055 100),Z3207,Z989⟩,⟨(R u57 Z1248 57),Z2335,Z3608,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1363 u28 28) u155 155),Z2385,Z3694⟩,⟨(R u65 Z443 65),Z1586,(R Z2618 u179 179),(R (R Z4075 u56 56) u120 120)⟩,⟨Z777,Z1905,(R u121 Z2978 121),Z777⟩,⟨(R u21 Z1081 21),Z2150,Z3294,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u92 Z1442 92) u124 124),(R u79 Z2418 79),Z3825⟩,⟨(R u76 Z500 76),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2689 100),Z4134⟩,⟨Z898,Z1957,(R u121 Z3037 121),Z898⟩,⟨(R u21 Z1141 21),Z2218,Z3359,(R u21 Z1141 21)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u14 Z1503 14),Z2475,Z4017⟩,⟨(R u76 Z548 76),(R u100 Z1754 100),(R (R Z2830 u53 53) u56 56),(R u76 Z548 76)⟩,⟨Z946,(R u101 Z1997 101),(R u121 Z3144 121),Z946⟩,⟨Z1193,(R u37 Z2278 37),Z3501,Z1193⟩⟩,⟨⟨(R Z349 u69 69),Z1539,(R (R Z2562 u58 58) u178 178),Z4048⟩,⟨(R u14 Z672 14),(R u100 Z1845 100),(R u57 Z2928 57),(R u14 Z672 14)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z2070 57),Z3211,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 Z1271 121),(R u14 Z2342 14),Z3632,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u92 Z1372 92),Z2394,Z3756⟩,⟨Z459,(R u79 Z1591 79),Z2643,Z4115⟩,⟨Z797,(R u37 Z1910 37),(R u121 Z2982 121),Z797⟩,⟨(R u85 Z1105 85),Z2166,(R (R Z3315 u120 120) u124 124),(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1458 21),Z2425,Z3867⟩,⟨Z512,(R u92 Z1650 92),Z2771,(R (R Z4144 u56 56) u120 120)⟩,⟨(R Z906 u17 17),(R u37 Z1961 37),(R u121 Z3041 121),(R Z906 u17 17)⟩,⟨(R Z1154 u151 151),Z2222,Z3427,(R Z1154 u151 151)⟩⟩,⟨⟨(R u100 Z183 100),Z1511,Z2485,Z4025⟩,⟨(R u79 Z557 79),Z1782,Z2852,(R u79 Z557 79)⟩,⟨(R Z962 u17 17),Z2011,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z962 u17 17)⟩,⟨(R Z1205 u56 56),(R Z2299 u173 173),Z3521,(R Z1205 u56 56)⟩⟩,⟨⟨(R Z377 u136 136),Z1553,Z2588,Z4055⟩,⟨(R u14 Z684 14),(R u100 Z1866 100),(R u121 Z2932 121),(R u14 Z684 14)⟩,⟨(R u92 Z1024 92),(R u121 Z2093 121),(R (R Z3233 u64 64) u191 191),(R u92 Z1024 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u14 Z2347 14),Z3642,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1339,Z2366,Z3651⟩,⟨(R u1 Z408 1),Z1562,Z2593,Z4063⟩,⟨(R (R u14 Z695 14) u142 142),(R u37 Z1873 37),(R u121 Z2939 121),(R (R u14 Z695 14) u142 142)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2112 u97 97),Z3258,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z68 65),(R u92 (R u76 Z1423 76) 92),Z2411,Z3774⟩,⟨(R u14 Z477 14),(R u79 Z1598 79),(R u60 Z2649 60),Z4124⟩,⟨(R u79 Z813 79),(R u101 Z1933 101),(R u57 Z3010 57),(R u79 Z813 79)⟩,⟨(R u85 Z1111 85),Z2188,Z3322,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1475 85),Z2439,Z3901⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1734 u33 33) u36 36),Z2798,(R (R Z4163 u56 56) u120 120)⟩,⟨Z929,(R u37 Z1973 37),(R u57 Z3117 57),Z929⟩,⟨(R u85 Z1169 85),(R u76 Z2256 76),Z3488,(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u14 Z1516 14),(R u121 Z2516 121),Z4033⟩,⟨(R u92 (R u76 Z605 76) 92),(R u100 Z1798 100),(R u57 Z2921 57),(R u92 (R u76 Z605 76) 92)⟩,⟨Z982,Z2046,Z3204,Z982⟩,⟨(R u57 Z1239 57),Z2329,Z3557,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1355,(R Z2379 u78 78),Z3668⟩,⟨(R u65 Z434 65),(R Z1579 u15 15),Z2613,Z4070⟩,⟨(R u79 Z773 79),(R u101 Z1889 101),(R u121 Z2944 121),(R u79 Z773 79)⟩,⟨(R u21 Z1077 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3262,(R u21 Z1077 21)⟩⟩,⟨⟨Z88,(R u92 (R u76 Z1432 76) 92),(R u79 Z2415 79),Z3820⟩,⟨(R u76 Z489 76),Z1614,(R u100 Z2676 100),Z4131⟩,⟨Z894,(R u101 Z1938 101),(R u57 Z3014 57),Z894⟩,⟨(R u21 Z1131 21),(R (R Z2194 u44 44) u171 171),Z3327,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1496,(R (R Z2459 u64 64) u176 176),Z3910⟩,⟨(R u79 (R u76 Z545 76) 79),(R u100 Z1751 100),Z2823,(R u79 (R u76 Z545 76) 79)⟩,⟨Z943,(R u101 Z1988 101),(R u121 Z3137 121),Z943⟩,⟨Z1187,(R u100 (R u76 Z2264 76) 100),Z3496,Z1187⟩⟩,⟨⟨Z336,(R u14 Z1520 14),Z2553,Z4042⟩,⟨(R u79 Z657 79),Z1810,(R u57 Z2925 57),(R u79 Z657 79)⟩,⟨Z990,(R Z2061 u120 120),Z3208,Z990⟩,⟨(R u57 Z1251 57),(R u14 Z2336 14),Z3609,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1364 u28 28) u155 155),Z2387,Z3696⟩,⟨(R u65 Z447 65),(R u79 Z1587 79),(R Z2619 u179 179),Z4077⟩,⟨(R u14 Z791 14),(R u37 Z1906 37),(R u121 Z2979 121),(R u14 Z791 14)⟩,⟨(R u21 Z1083 21),Z2161,Z3300,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1449 21),Z2420,Z3854⟩,⟨(R u76 Z501 76),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2695 u120 120) u124 124),(R (R Z4137 u56 56) u120 120)⟩,⟨Z899,Z1958,(R u121 Z3038 121),Z899⟩,⟨(R u21 Z1142 21),Z2219,Z3384,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1504,Z2482,Z4018⟩,⟨(R u79 Z550 79),Z1755,Z2849,(R u79 Z550 79)⟩,⟨Z954,(R u101 Z1998 101),Z3158,Z954⟩,⟨Z1194,(R u37 Z2284 37),Z3505,Z1194⟩⟩,⟨⟨Z370,Z1541,(R (R Z2563 u58 58) u178 178),Z4049⟩,⟨(R u14 Z674 14),(R u100 Z1850 100),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u14 Z674 14)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2074 57),Z3227,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 Z1274 121),(R u14 Z2344 14),Z3635,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u92 Z1375 92),Z2399,Z3757⟩,⟨(R u14 Z465 14),Z1592,Z2644,Z4117⟩,⟨(R (R Z802 u12 12) u15 15),(R u37 Z1911 37),(R u60 (R u57 Z3000 57) 60),(R (R Z802 u12 12) u15 15)⟩,⟨(R u85 Z1106 85),Z2167,Z3317,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1461 21),(R u79 Z2426 79),Z3868⟩,⟨Z528,Z1656,(R (R Z2776 u53 53) u56 56),Z4146⟩,⟨(R Z908 u17 17),(R u37 Z1969 37),Z3105,(R Z908 u17 17)⟩,⟨(R u85 Z1159 85),Z2250,Z3428,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u14 Z1512 14),Z2486,Z4026⟩,⟨Z558,Z1785,(R (R Z2853 u117 117) u120 120),Z558⟩,⟨Z968,Z2026,(R (R (R Z3181 u58 58) u64 64) u190 190),Z968⟩,⟨(R Z1206 u56 56),(R u101 Z2304 101),Z3524,(R Z1206 u56 56)⟩⟩,⟨⟨Z401,Z1554,Z2589,Z4056⟩,⟨(R u14 Z687 14),(R u100 Z1867 100),(R u121 Z2933 121),(R u14 Z687 14)⟩,⟨Z1038,(R u121 Z2096 121),(R (R Z3234 u64 64) u191 191),Z1038⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2348 14),Z3644,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1341,Z2367,Z3661⟩,⟨(R u1 Z414 1),Z1566,Z2594,Z4064⟩,⟨(R u79 Z751 79),(R u37 Z1875 37),(R u121 Z2940 121),(R u79 Z751 79)⟩,⟨(R u85 Z1062 85),Z2117,Z3259,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u92 (R u76 Z1426 76) 92),(R u79 Z2412 79),Z3810⟩,⟨(R u14 Z478 14),(R u79 Z1599 79),Z2651,Z4125⟩,⟨(R u76 Z821 76),(R u101 Z1934 101),(R u57 Z3011 57),(R u76 Z821 76)⟩,⟨(R u85 Z1112 85),(R (R Z2191 u44 44) u171 171),Z3323,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1487 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3902⟩,⟨(R u76 Z542 76),(R (R Z1735 u33 33) u36 36),(R (R Z2802 u117 117) u120 120),(R (R Z4164 u56 56) u120 120)⟩,⟨(R Z930 u81 81),(R u101 Z1985 101),(R u57 Z3118 57),(R Z930 u81 81)⟩,⟨(R u85 Z1170 85),(R u100 (R u76 Z2258 76) 100),Z3489,(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u14 Z1517 14),Z2541,Z4034⟩,⟨(R u92 (R u76 Z607 76) 92),(R u100 Z1799 100),(R u57 Z2922 57),(R u92 (R u76 Z607 76) 92)⟩,⟨(R Z983 u81 81),(R u100 Z2048 100),Z3205,(R Z983 u81 81)⟩,⟨(R u57 Z1242 57),Z2330,Z3560,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1358,Z2382,Z3670⟩,⟨(R u65 Z437 65),(R u79 Z1582 79),(R Z2615 u179 179),Z4071⟩,⟨(R u79 Z774 79),(R u101 Z1895 101),(R u121 Z2945 121),(R u79 Z774 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3263,(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u92 (R u76 Z1434 76) 92),Z2416,Z3823⟩,⟨Z495,Z1620,Z2677,Z4132⟩,⟨Z896,(R u101 Z1939 101),(R u57 Z3015 57),Z896⟩,⟨(R u21 Z1133 21),(R (R Z2195 u44 44) u171 171),Z3328,(R u21 Z1133 21)⟩⟩,⟨⟨(R u100 Z174 100),Z1500,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u76 Z546 76),(R u100 Z1752 100),Z2824,(R u76 Z546 76)⟩,⟨Z944,(R u101 Z1995 101),(R u121 Z3138 121),Z944⟩,⟨Z1188,(R u100 (R u76 Z2267 76) 100),Z3498,Z1188⟩⟩,⟨⟨(R u79 Z343 79),Z1530,Z2557,Z4043⟩,⟨(R u79 Z660 79),Z1811,(R u57 Z2926 57),(R u79 Z660 79)⟩,⟨Z992,Z2064,Z3209,Z992⟩,⟨(R Z1256 u17 17),Z2340,Z3612,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1365 u28 28) u155 155),Z2388,Z3752⟩,⟨(R u65 Z450 65),Z1588,Z2641,Z4078⟩,⟨(R u14 Z792 14),(R u37 Z1907 37),(R u121 Z2980 121),(R u14 Z792 14)⟩,⟨(R u21 Z1085 21),Z2164,Z3306,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1452 21),(R u79 Z2421 79),Z3865⟩,⟨Z505,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z4139⟩,⟨Z901,(R u37 Z1959 37),(R u121 Z3039 121),Z901⟩,⟨(R u21 Z1143 21),Z2220,Z3385,(R u21 Z1143 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u14 Z1506 14),Z2483,Z4019⟩,⟨(R u79 Z551 79),Z1758,Z2850,(R u79 Z551 79)⟩,⟨Z956,(R u101 Z2000 101),Z3178,Z956⟩,⟨Z1196,(R u37 Z2287 37),Z3517,Z1196⟩⟩,⟨⟨Z371,Z1544,(R (R Z2565 u58 58) u178 178),Z4050⟩,⟨(R u14 Z681 14),(R u100 Z1857 100),(R u121 Z2930 121),(R u14 Z681 14)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2076 57),Z3231,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1288,(R u14 Z2345 14),Z3639,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1384,(R Z2404 u15 15),Z3767⟩,⟨(R u14 Z466 14),(R u79 Z1595 79),Z2645,(R (R Z4120 u56 56) u120 120)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u37 Z1912 37),(R u60 (R u57 Z3001 57) 60),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1107 85),Z2168,Z3318,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1462 21),(R u79 Z2427 79),Z3871⟩,⟨Z532,Z1712,(R (R Z2777 u53 53) u56 56),Z4147⟩,⟨Z925,(R u37 Z1970 37),(R u57 Z3106 57),Z925⟩,⟨(R u85 Z1166 85),(R u100 Z2251 100),Z3445,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1513,Z2487,Z4027⟩,⟨(R u92 (R u76 Z599 76) 92),(R (R Z1788 u33 33) u36 36),(R (R Z2855 u117 117) u120 120),(R u92 (R u76 Z599 76) 92)⟩,⟨Z972,(R (R Z2034 u36 36) u56 56),(R (R Z3183 u58 58) u190 190),Z972⟩,⟨Z1216,(R u101 Z2311 101),Z3525,Z1216⟩⟩,⟨⟨Z402,Z1557,Z2590,Z4057⟩,⟨(R u14 Z688 14),(R u100 Z1868 100),(R u121 Z2935 121),(R u14 Z688 14)⟩,⟨(R u21 Z1044 21),(R u121 Z2100 121),(R (R Z3235 u64 64) u191 191),(R u21 Z1044 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2356,Z3645,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

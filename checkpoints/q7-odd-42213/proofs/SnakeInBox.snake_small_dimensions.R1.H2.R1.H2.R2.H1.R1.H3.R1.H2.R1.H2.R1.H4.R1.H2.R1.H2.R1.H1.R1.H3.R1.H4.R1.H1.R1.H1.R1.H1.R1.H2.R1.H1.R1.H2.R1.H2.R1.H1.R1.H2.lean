import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2696219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15302656096) (lf 57349) (lf 57349)) (lf 1384489) (lf 1053962173398220994) (lf 3293443)) (node (lf 110510650499205) (lf 11879702673) (lf 1540282755446259734) (lf 3244363)) (node (lf 30238247673875) (lf 103916399665309) (lf 9371950412022486253726) (lf 109961363914776)) (node (lf 846764701413179532) (lf 1859779) (lf 139104127590605) (lf 12215287862))) (node (node (node (lf 1409392645) (lf 17047576702) (lf 1409392645) (lf 1409392645)) (lf 385059) (lf 7449731143) (lf 3473689)) (node (lf 113809185431687) (lf 12550824083) (lf 15101272217) (lf 3514795)) (node (lf 118208171548823) (lf 35738356244535) (lf 130307497435301) (lf 109961632350236)) (node (lf 123705863954589) (lf 47833655336967) (lf 9372022478413690945710) (lf 117659958689846))) (node (node (lf 9597689991) (lf 12684992653) (lf 53331750395977) (lf 3162411)) (node (lf 7674638256168252833928) (lf 12953510069) (lf 69825498701915) (lf 3506553)) (node (lf 153933305774088) (lf 140200686117051) (lf 1071984270166999238) (lf 123155906297886)) (node (lf 8265006124671490523280) (lf 8486430125394151096454) (lf 1859763) (lf 16913006656))) (node (node (lf 40133852209157) (lf 16040583343) (lf 1761491) (lf 3375425)) (node (lf 99516071190675) (lf 4094124059) (lf 123710025162911) (lf 9664225296)) (node (lf 120409073868947) (lf 9371810785588483047582) (lf 15638241481) (lf 1925155)) (node (lf 56628540153895) (lf 119311039013061) (lf 69826438225983) (lf 17046683715)))) (node (node (node (node (lf 548871) (lf 139653010145376) (lf 548871) (lf 548871)) (lf 10920688686960707141640) (lf 6241755205) (lf 3482023)) (node (lf 110512261243017) (lf 106114751766673) (lf 119311441649815) (lf 3178833)) (node (lf 47830836387863) (lf 106115557138589) (lf 193520556818512) (lf 126454038577176)) (node (lf 10551960982613777399822) (lf 125907840344261) (lf 69826438291503) (lf 13423247432))) (node (node (lf 11074084997) (lf 1925293) (lf 16040730831) (lf 3522845)) (node (lf 113811198828687) (lf 12685058197) (lf 1794139) (lf 3506535)) (node (lf 118208171532435) (lf 35738356211743) (lf 1062975421309026468) (lf 126454307012636)) (node (lf 106113677910161) (lf 98531217821735768159698950) (lf 15906709681) (lf 12214689846))) (node (node (lf 11208351879) (lf 3288719399) (lf 123709085573321) (lf 3309867)) (node (lf 1812127763) (lf 12953510041) (lf 69825498701903) (lf 3359103)) (node (lf 10805780629) (lf 106115691307167) (lf 1071983720075411622) (lf 16912728094)) (node (lf 1315075282931302404) (lf 40136939708425) (lf 17114833147) (lf 14362001475))) (node (node (lf 40134926016521) (lf 35737416622121) (lf 14430134419) (lf 3547567)) (node (lf 12147925139) (lf 12819325083) (lf 140202699612375) (lf 15302000656)) (node (lf 981886983952621714) (lf 175926223028272) (lf 1049465172316979368) (lf 100066832859176)) (node (lf 88858040197222780681601030) (lf 8560226109437932765320) (lf 1720444884026638398) (lf 15302459464)))) (node (node (node (node (lf 1597573) (lf 2064612) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 13758931085) (lf 3211529)) (node (lf 112709673787525) (lf 12953460905) (lf 999917878962077846) (lf 3490135)) (node (lf 47832446984211) (lf 139101174472861) (lf 123709958062240) (lf 139648178307096)) (node (lf 8191075032088930599054) (lf 15369609413) (lf 16040911055) (lf 15436513382))) (node (node (lf 13221666949) (lf 3288703013) (lf 13893165199) (lf 3309861)) (node (lf 44533509398537) (lf 1499191) (lf 14698569883) (lf 3309935)) (node (lf 118209782210711) (lf 69823350956063) (lf 57731273252903) (lf 92369580261406)) (node (lf 123705863938201) (lf 127008023060679) (lf 1071986469257216176) (lf 13087801408))) (node (node (lf 13356032135) (lf 7449468967) (lf 123709085556937) (lf 3309873)) (node (lf 10403111059) (lf 12148088985) (lf 69825364418639) (lf 83572547584016)) (node (lf 1269787) (lf 140200551866551) (lf 57731273269289) (lf 12214255651)) (node (lf 125906229469349) (lf 12101532530700077023300) (lf 17114816699) (lf 1867843))) (node (node (lf 84122371432583) (lf 35737416572945) (lf 14497235092) (lf 3227975)) (node (lf 10268876933) (lf 9224227824150620029082) (lf 122609976598687) (lf 86871619387416)) (node (lf 10478020865789331144716) (lf 106115557105825) (lf 1925347) (lf 109962437656616)) (node (lf 127005875314855) (lf 647235) (lf 140203706269886) (lf 139651399532616)))) (node (node (node (node (lf 106662426886276) (lf 139653412798566) (lf 106662426886276) (lf 106662426886276)) (lf 15637749925) (lf 5436465223) (lf 3277077)) (node (lf 918828892453707908) (lf 12550840499) (lf 14564384921) (lf 3318163)) (node (lf 87421443301523) (lf 139100905906333) (lf 15504023779) (lf 100066027552796)) (node (lf 8191210140077751713934) (lf 1630279) (lf 16040714415) (lf 105565330604086))) (node (node (lf 1543577607) (lf 12685025453) (lf 8781650092566125265038) (lf 3309863)) (node (lf 7674566190327676371080) (lf 170427993604118) (lf 53332555702301) (lf 3375481)) (node (lf 13745439023113) (lf 69823216672799) (lf 1612345848116068390) (lf 10603749406)) (node (lf 123708011454617) (lf 118211393151111) (lf 2056419) (lf 15302393920))) (node (node (lf 40133852209159) (lf 12819226791) (lf 15101206729) (lf 3506487)) (node (lf 1220629) (lf 100067639099544) (lf 140202833862875) (lf 92368640737296)) (node (lf 120407194837147) (lf 140200551833759) (lf 128108608659625) (lf 14362001443)) (node (lf 810742502202318980) (lf 12101532530700077006856) (lf 16980590780) (lf 1925187))) (node (node (lf 110511187370119) (lf 97318524493969) (lf 1761367) (lf 3490121)) (node (lf 12147925125) (lf 1423171021246398492) (lf 8265145767599913156766) (lf 100065759117336)) (node (lf 103914654638229) (lf 581699) (lf 15906676909) (lf 126455112319016)) (node (lf 127005338427527) (lf 1794253) (lf 3195139) (lf 14362173526))))) (node (node (node (node (node (lf 286725) (lf 126458870415456) (lf 286725) (lf 286725)) (lf 26940786663433) (lf 1679437) (lf 3326211)) (node (lf 110511187370117) (lf 106114751766697) (lf 1540282755446259734) (lf 3260747)) (node (lf 47830433718291) (lf 139100906021045) (lf 1843297) (lf 117657945423896)) (node (lf 1302559) (lf 1613893) (lf 139104127590573) (lf 12886376512))) (node (node (node (lf 2483200005) (lf 17047715966) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 7449862223) (lf 3490073)) (node (lf 96217938927759) (lf 837769598330101906) (lf 14564270233) (lf 3539297)) (node (lf 100615582834823) (lf 35738356244511) (lf 1062977070778040516) (lf 117658213859356)) (node (lf 88521357598865) (lf 56629748359175) (lf 16040960233) (lf 123157516910646))) (node (node (lf 10134560903) (lf 15906349229) (lf 53331750395921) (lf 3195179)) (node (lf 1204243) (lf 12282405033) (lf 53332690001999) (lf 3539321)) (node (lf 10268893321) (lf 106115691372719) (lf 1071984270166999206) (lf 15302115358)) (node (lf 303139) (lf 8486466154191170060422) (lf 1728691) (lf 139650862661696))) (node (node (lf 40134925950981) (lf 16040452239) (lf 1794259) (lf 3440961)) (node (lf 10268876947) (lf 12819341499) (lf 140202833862863) (lf 109960827043856)) (node (lf 837756402579759250) (lf 1581121) (lf 15638241449) (lf 2064419)) (node (lf 56627600613383) (lf 119311039013001) (lf 210015244632158) (lf 17047249022)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436906598) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920940892388331929636) (lf 14027432133) (lf 3547567)) (node (lf 7379454317793297612932) (lf 12953460909) (lf 999917878962176198) (lf 3359063)) (node (lf 30238247673863) (lf 139101174472885) (lf 193520556802128) (lf 10201423896)) (node (lf 88521357582479) (lf 15369576645) (lf 13503516619794991923246) (lf 14362771542))) (node (node (lf 11074117765) (lf 1532079) (lf 14027448463) (lf 3490079)) (node (lf 783713206245908614) (lf 12148056213) (lf 6376104027) (lf 3162479)) (node (lf 118209782145171) (lf 69823350956087) (lf 1062977070777794724) (lf 16912711708)) (node (lf 123705863954577) (lf 118211393167559) (lf 15906513073) (lf 16912924726))) (node (node (lf 13355835527) (lf 4228259887) (lf 14027448521) (lf 3326251)) (node (lf 10134659219) (lf 12282306713) (lf 53332689936415) (lf 3383707)) (node (lf 14563942553) (lf 140200686117039) (lf 1908841) (lf 139648580960286)) (node (lf 95119098552453) (lf 57729796874311) (lf 16980599003) (lf 14362894422))) (node (node (lf 40134926082057) (lf 35737416622097) (lf 14698569875) (lf 3178821)) (node (lf 99516339658901) (lf 16845889723) (lf 122610245099679) (lf 16912613392)) (node (lf 1286173) (lf 175926223011888) (lf 909419) (lf 105564391079976)) (node (lf 88859811084653856798556166) (lf 8560262138234951729288) (lf 140204511707358) (lf 126457259802696)))) (node (node (node (node (lf 1204359) (lf 17047519358) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 15906480269) (lf 3293455)) (node (lf 95118293082253) (lf 11879653521) (lf 999917328870719638) (lf 3539287)) (node (lf 47832447049751) (lf 103915996946589) (lf 123709957996704) (lf 86871887822876)) (node (lf 8191210140627843104918) (lf 13758931077) (lf 16040911023) (lf 1474667))) (node (node (lf 13221798021) (lf 4094042157) (lf 16040845519) (lf 3326245)) (node (lf 10035389073414974177288) (lf 34638307581975) (lf 16846119067) (lf 3342703)) (node (lf 118209782145159) (lf 69823216705591) (lf 61029808136231) (lf 12080889886)) (node (lf 106113677893777) (lf 118210990497927) (lf 130857723101360) (lf 109964048269376))) (node (node (lf 7305658333200028598407) (lf 7449600047) (lf 14027432137) (lf 3359031)) (node (lf 12013756563) (lf 12953395353) (lf 69825364418591) (lf 85771570872336)) (node (lf 10404369013426501148690) (lf 140200551866527) (lf 7047028777) (lf 12885426211)) (node (lf 125905424130181) (lf 12101424440460528091144) (lf 16846119099) (lf 1867971))) (node (node (lf 92918464454791) (lf 11215841098488869093392) (lf 118761350267028) (lf 3293511)) (node (lf 12147957909) (lf 1548349) (lf 140202699579551) (lf 10200834072)) (node (lf 10478164980977407000588) (lf 869299194305052832) (lf 2056427) (lf 117659019165736)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 1148555359906676926) (lf 123159664394326)))) (node (node (node (node (lf 1089541) (lf 2064491) (lf 1089541) (lf 1089541)) (lf 11879653513) (lf 7449747535) (lf 3277079)) (node (lf 1171471) (lf 12148170899) (lf 123709622509769) (lf 3375457)) (node (lf 100615582834835) (lf 7084401006900703232156) (lf 1053968771944571074) (lf 105563585773596)) (node (lf 88521357631641) (lf 47834058006599) (lf 140203773452495) (lf 12214362166))) (node (node (lf 2617319431) (lf 15906250925) (lf 1712209) (lf 3375401)) (node (lf 7674638247921714299016) (lf 1396149973036613654) (lf 1567303803656044572) (lf 3424633)) (node (lf 153933305790484) (lf 69823216607263) (lf 13208364209916567142438) (lf 13087522846)) (node (lf 123708011454609) (lf 127007486173319) (lf 2056403) (lf 126456722931776))) (node (node (lf 40134925950983) (lf 11745419407) (lf 123709085524113) (lf 3522871)) (node (lf 15944596496403) (lf 105565331456152) (lf 123710025195679) (lf 12080775184)) (node (lf 120409073885339) (lf 140200551768223) (lf 15638257865) (lf 15033172003)) (node (lf 1026915284316102788) (lf 114912455614661) (lf 139105000063164) (lf 1597547))) (node (node (lf 110512261111943) (lf 11879702697) (lf 188022797295686) (lf 3539273)) (node (lf 6641530511650192507012) (lf 106115557187765) (lf 9371954918371161194654) (lf 105563317338136)) (node (lf 6936696433977169445004) (lf 1614019) (lf 16980484301) (lf 11275165736)) (node (lf 127005875298439) (lf 1695939) (lf 3227907) (lf 15772336214))))) (node (node (node (node (node (lf 155655) (lf 15033262176) (lf 155655) (lf 155655)) (lf 57727649128487) (lf 5436448837) (lf 3350935)) (node (lf 92919001391241) (lf 97318390276241) (lf 122610110881991) (lf 3293515)) (node (lf 17044108140551) (lf 139100906021021) (lf 53332690051153) (lf 123155503644696)) (node (lf 10551960965571011592206) (lf 1459208065340948484) (lf 130307497500845) (lf 1474627))) (node (node (lf 4630683653) (lf 1433773) (lf 14027448519) (lf 3522841)) (node (lf 113810124972175) (lf 103915996995749) (lf 123709622395033) (lf 3359079)) (node (lf 118207768879239) (lf 69823350956091) (lf 1062977070778040484) (lf 123155772080156)) (node (lf 106113677910169) (lf 56630687883271) (lf 16040960209) (lf 15302311990))) (node (node (lf 11208302727) (lf 15906218125) (lf 53331750363153) (lf 3244331)) (node (lf 1543675923) (lf 12282405017) (lf 69825498701911) (lf 3187075)) (node (lf 14563877015) (lf 106115691372703) (lf 1044962122311188646) (lf 126454441230366)) (node (lf 319523) (lf 8486466157489704943750) (lf 137454121795762) (lf 13422362691))) (node (node (lf 22541666230281) (lf 8781505959783715618958) (lf 1728659) (lf 3506497)) (node (lf 99516339626131) (lf 12685107379) (lf 123710025097375) (lf 117657408552976)) (node (lf 981871590655615122) (lf 1441187619047702576) (lf 128108474212521) (lf 17046683683)) (node (lf 56628540203047) (lf 8560262142083443769540) (lf 210015244632126) (lf 117661166649416)))) (node (node (node (node (lf 1106053) (lf 1867883) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 15906513101) (lf 3383707)) (node (lf 1155085) (lf 11879686289) (lf 999917878962176150) (lf 3424599)) (node (lf 47830433718279) (lf 106115557073053) (lf 123709622460577) (lf 15771828248)) (node (lf 122608365592731) (lf 13490495621) (lf 13503584176538449985582) (lf 15033860192))) (node (node (lf 13221601413) (lf 128655344124076) (lf 14966972615) (lf 3522847)) (node (lf 927837190414786694) (lf 103915996881045) (lf 16846151899) (lf 3211631)) (node (lf 100615985488007) (lf 35738356146207) (lf 1892455) (lf 139648446742556)) (node (lf 123708011454623) (lf 127007486189767) (lf 130857723298000) (lf 139650191573046))) (node (node (lf 11208417415) (lf 7449485359) (lf 15101206735) (lf 3178801)) (node (lf 10403094675) (lf 12953493673) (lf 69825498701855) (lf 3441023)) (node (lf 14563877001) (lf 140200686117023) (lf 7047274569) (lf 11274616867)) (node (lf 125905692598437) (lf 44535120453641) (lf 16980598971) (lf 15033172035))) (node (node (lf 79791760533807327459983364) (lf 35737416605737) (lf 14564237461) (lf 3293509)) (node (lf 10537345173) (lf 12550824091) (lf 140202699612319) (lf 139647641436176)) (node (lf 51131384569877) (lf 12953575585) (lf 1941739) (lf 11274838056)) (node (lf 96218610196615) (lf 8560262142083443769480) (lf 140204511707326) (lf 13422649416)))) (node (node (node (node (lf 1597575) (lf 15435915366) (lf 1597575) (lf 1597575)) (lf 11342766245) (lf 1062963875027648652) (lf 3522833)) (node (lf 112710479126669) (lf 12953460881) (lf 15101272279) (lf 3277149)) (node (lf 47832446984199) (lf 139100905971885) (lf 1013431976446263456) (lf 92369446043676)) (node (lf 8191210140627843104910) (lf 15369543813) (lf 17114718415) (lf 2064564))) (node (node (lf 7231862348606289805445) (lf 4094009381) (lf 14966972559) (lf 3211559)) (node (lf 10035389090457605734408) (lf 170428463505446) (lf 1126021967331868826) (lf 3482023)) (node (lf 6715326495144419672198) (lf 69823216705567) (lf 1612349146718330950) (lf 100066161770526)) (node (lf 123708011454621) (lf 127007083520135) (lf 130857454665904) (lf 117660629778496))) (node (node (lf 1122313) (lf 11879702695) (lf 15101206733) (lf 3424567)) (node (lf 14161240211) (lf 105565331554472) (lf 105785658223678075989245982) (lf 86871082516496)) (node (lf 87421711769747) (lf 105015642808479) (lf 15638257893) (lf 1597475)) (node (lf 125906229502117) (lf 12101532526851584983048) (lf 16980590828) (lf 15435874371))) (node (node (lf 110510650499207) (lf 11215908654132681342992) (lf 14094467220) (lf 3375433)) (node (lf 10537312389) (lf 35738222026781) (lf 140202699514015) (lf 92369177608216)) (node (lf 103914654638235) (lf 1597507) (lf 16980484325) (lf 123156577386536)) (node (lf 100617059360903) (lf 1695949) (lf 3162371) (lf 15302574166)))) (node (node (node (node (lf 872488965) (lf 2064619) (lf 872488965) (lf 872488965)) (lf 15637749897) (lf 5436465167) (lf 3375385)) (node (lf 9961593105863934074886) (lf 12550856883) (lf 123709622509721) (lf 3440993)) (node (lf 118207768879251) (lf 9298023808194401632412) (lf 130307497681093) (lf 10469531676)) (node (lf 88521357631633) (lf 56630151028807) (lf 140203773452463) (lf 13087719478))) (node (node (lf 2617434119) (lf 12684992677) (lf 53331750412361) (lf 3457321)) (node (lf 7674638256168252850316) (lf 12282290327) (lf 1826911) (lf 3449251)) (node (lf 1261021641035644936) (lf 106115691405495) (lf 131407277777063) (lf 109961766567966)) (node (lf 7084274890716363292816) (lf 127008023044231) (lf 2056371) (lf 12885778496))) (node (node (lf 13745036271621) (lf 16040452263) (lf 14027399313) (lf 3277117)) (node (lf 15944596496389) (lf 105565197238424) (lf 123710025162959) (lf 100065222246416)) (node (lf 120407194820755) (lf 7084410014100092207262) (lf 15638257833) (lf 1867811)) (node (lf 1368103) (lf 119310502125765) (lf 16980476092) (lf 2064451))) (node (node (lf 84122371432581) (lf 106114751783057) (lf 188022797295638) (lf 3162443)) (node (lf 1237015) (lf 106115557187741) (lf 9371954918371161129118) (lf 10201096216)) (node (lf 720662262378037388) (lf 1630403) (lf 16980484269) (lf 16912810024)) (node (lf 819750800968704134) (lf 1794255) (lf 3252619) (lf 16913186902))))) (node (node (node (node (node (lf 286727) (lf 16913268832) (lf 286727) (lf 286727)) (lf 57727112241161) (lf 6241787981) (lf 3449251)) (node (lf 110512261177481) (lf 11879686313) (lf 122610110881943) (lf 3342667)) (node (lf 30238650343447) (lf 106115557138605) (lf 193520556818524) (lf 15302066200)) (node (lf 10551960982613777399830) (lf 13758963909) (lf 1957999) (lf 1597620))) (node (node (lf 9463472261) (lf 1532077) (lf 14966989007) (lf 3326235)) (node (lf 96217938911367) (lf 12685058213) (lf 1008925627905540248) (lf 3457383)) (node (lf 100615985488019) (lf 35738356211759) (lf 1044961022799544484) (lf 15302098972)) (node (lf 123705863954585) (lf 98531217785703672605851654) (lf 15906709713) (lf 126456051843126))) (node (node (lf 13355786375) (lf 1433647) (lf 12396576851988690042896) (lf 3260715)) (node (lf 1812111379) (lf 12953510057) (lf 53332690001951) (lf 3219847)) (node (lf 88520954912905) (lf 140200686117047) (lf 1071984270166769830) (lf 10604077086)) (node (lf 1351717) (lf 1646665) (lf 3080296) (lf 13423370312))) (node (node (lf 40133852274697) (lf 1450033) (lf 14698602707) (lf 3522881)) (node (lf 10537312403) (lf 12685107355) (lf 140202833862815) (lf 123154966773776)) (node (lf 981886983818403986) (lf 175926223028284) (lf 15638012073) (lf 12080971816)) (node (lf 56628540137479) (lf 7969930299079227113608) (lf 210015244501054) (lf 123158724870216)))) (node (node (node (node (lf 1204357) (lf 1925348) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 15906480325) (lf 3178761)) (node (lf 86321394720901) (lf 106114751733905) (lf 972895731106496662) (lf 3473751)) (node (lf 47832447000599) (lf 139101174472877) (lf 123709958062288) (lf 16912678936)) (node (lf 7010483411371519295630) (lf 125907571875973) (lf 17114718439) (lf 1867956))) (node (node (lf 11074183301) (lf 1417261) (lf 16040714439) (lf 3178789)) (node (lf 44533509398543) (lf 846776247694688404) (lf 14967070875) (lf 3285391)) (node (lf 118208171532423) (lf 69823350956079) (lf 61029942616103) (lf 10603487262)) (node (lf 88521223381137) (lf 113812943986823) (lf 130857723297968) (lf 12885450816))) (node (node (lf 13355901063) (lf 4228243495) (lf 14027448465) (lf 3211569)) (node (lf 12013707411) (lf 12953493657) (lf 69825364451415) (lf 3539327)) (node (lf 7969714099905612644488) (lf 105015911309471) (lf 7047274537) (lf 1474595)) (node (lf 99517145063557) (lf 57729796874249) (lf 17114816731) (lf 15033983072))) (node (node (lf 79791760605864921497911300) (lf 35737416605713) (lf 14497235140) (lf 3342661)) (node (lf 99516071190661) (lf 16845856923) (lf 140202699579599) (lf 85772107743256)) (node (lf 51131384569869) (lf 12953559201) (lf 1958123) (lf 13087604776)) (node (lf 127005338443943) (lf 8560262142083443753096) (lf 140204511576254) (lf 16913072200)))) (node (node (node (node (lf 1597587) (lf 16913317990) (lf 1597587) (lf 1597587)) (lf 11879653541) (lf 1695823) (lf 3227925)) (node (lf 918828891648401540) (lf 12282405043) (lf 14564384969) (lf 3211615)) (node (lf 84023517546408279781031942) (lf 139100905971869) (lf 123709555343520) (lf 12080873500)) (node (lf 8191210140627843072142) (lf 8412634141899923931268) (lf 17114718383) (lf 17047126142))) (node (node (lf 1105927) (lf 11879686309) (lf 16040714383) (lf 3227943)) (node (lf 6493974569610265067656) (lf 170428463505430) (lf 53332555816989) (lf 3252619)) (node (lf 1253401) (lf 69823216672815) (lf 1612349146718330918) (lf 105563719991326)) (node (lf 123705863905425) (lf 127008023109831) (lf 129757943038128) (lf 123158187999296))) (node (node (lf 22541666164743) (lf 12819243183) (lf 14027432081) (lf 3473719)) (node (lf 7748434236364146507923) (lf 105565331554456) (lf 123710025195735) (lf 9663963152)) (node (lf 102815008792731) (lf 140200551833775) (lf 128108608659657) (lf 13422362659)) (node (lf 125906229436549) (lf 12101532530700077023240) (lf 139105000063164) (lf 15436636262))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 14497120404) (lf 3457353)) (node (lf 12147990677) (lf 35738221912093) (lf 9371954918371161194702) (lf 12080840728)) (node (lf 103914386186381) (lf 565315) (lf 15906676941) (lf 15302197288)) (node (lf 127005875364007) (lf 1679555) (lf 3187075) (lf 126458199326806)))) (node (node (node (node (lf 1409359877) (lf 17046683755) (lf 1409359877) (lf 1409359877)) (lf 8560081976655523119240) (lf 6375989319) (lf 3424537)) (node (lf 87420906365063) (lf 12282388627) (lf 15101272265) (lf 3490145)) (node (lf 87421443301511) (lf 1564735) (lf 128108474179749) (lf 13087506460)) (node (lf 106113677910173) (lf 56630687899719) (lf 131407143362735) (lf 109963377180726))) (node (node (lf 4764917767) (lf 15906218149) (lf 53331750412305) (lf 3522857)) (node (lf 7674638256168252850312) (lf 855784546461073558) (lf 53332690034775) (lf 3473785)) (node (lf 153933305790472) (lf 106115691405471) (lf 131407143297191) (lf 117658348077086)) (node (lf 8265006124671624741008) (lf 7896134315035445444742) (lf 1859795) (lf 15772155968))) (node (node (lf 22541666164741) (lf 12819226767) (lf 15101206673) (lf 3350935)) (node (lf 1243008891726479364) (lf 4228358203) (lf 140202833862871) (lf 105562780467216)) (node (lf 120409073901723) (lf 9371810785588751548574) (lf 128108608430249) (lf 15435874339)) (node (lf 56628003282983) (lf 119310502125705) (lf 2089087) (lf 2064579))) (node (node (lf 92918464454789) (lf 12953460911) (lf 188022327394326) (lf 3195211)) (node (lf 17044108140563) (lf 139101174472891) (lf 9371954918370892693662) (lf 13087473688)) (node (lf 846764701413228692) (lf 1728707) (lf 15906480301) (lf 139649252048936)) (node (lf 1035923583082487942) (lf 1794243) (lf 3260675) (lf 139652339056726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ea412c32906cd 0xce42f34827873e 0xd041a5822c9053 0x183434584808683) (w 0x131c1a5c13f0c3a 0x20b626384809057 0x19d4417c6cb0d15 0x182435385388ceb)) (q (w 0x78424086098d1e 0x194a353c39f0aa2 0x20ce30e88318d96 0x13344144835856e) (w 0x20e613180ac906f 0x2ea41dc5c10a85 0x28620080990142 0xe5a41ec5bb0bd5))) (q (q (w 0x11bc23885750062 0x20fe23185cb0baa 0x5f40c082e702d1 0x11f4417861c9083) (w 0x179a422c13f1087 0x181e34686070d9a 0x1754423c5bb08e1 0x212e08982b69093)) (q (w 0x1b22426c5c90ba9 0x47c00c484f8d96 0x44c23f48518232 0x2156303847c90a7) (w 0x124242bc11309a6 0x11ca42cc4dd0756 0x59a42dc0f9071a 0x20b242ec29f053a)))) (q (q (q (w 0x15d43c7482d8212 0x6b43a4485f8f2a 0x1daa430c8070f82 0x8b2431c2d1059e) (w 0x14aa19fc33f0692 0x1762432c38b03a2 0x3cc23848678b92 0x21ae2ba884c90d3)) (q (w 0x1f043e1886d8f72 0x1df4435877690df 0x19fa439c77f10e3 0xc2c43348758d8e) (w 0x172418a85d890ef 0x21ee1a685ee90f3 0xe2c43ec5750a45 0x220625187b290ff))) (q (q (w 0x123a34fc6a10d3d 0xb3437d48838762 0x11ba442c8630dea 0x17242eb4387870e) (w 0x22261d98490910f 0x1982445c32b0bcd 0x20c4330488d8d96 0x22460cd818e911f)) (q (w 0x642141c2830459 0x116428b48938336 0x225e2ba85dc912b 0x218c3c182d30ecd) (w 0x192434c868485a7 0x1762431c22307e6 0xbcc2ec48998616 0x88c302864a9137))))) (q (q (q (q (w 0x227623084708c97 0x8b244fc3170bb1 0xb2c3c048a18b9a 0xb143b448a38ece) (w 0xfb2451c8a305a2 0x1772452c3eb0816 0xecc24748a78af6 0x22ae0aa80189153)) (q (w 0x8b2456c5c9113d 0x2234364435186a2 0x170c23a46c986d2 0x22360e8838b055e) (w 0x22be3c681b90f05 0x198c35dc6bd0d75 0x22ce0d385109163 0x16b2352c6cb0d49))) (q (q (w 0x172c25a48b58aea 0x19263248222916f 0x22e60d384e70a29 0x16da45dc1d1043d) (w 0x11f245ec57d050e 0x6245fc60d0d16 0x49408e873b8e76 0x214439f48c18242)) (q (w 0xd9a428c8c10f96 0x99c1b5488f911e 0x230e19582b49183 0x2316195888f0569) (w 0x10b427bc4af09ed 0x149a463c197031e 0x174c2e248c98716 0x233635e868c9197)))) (q (q (q (w 0xcc41b448cf8d9a 0x1834345847a91a3 0x234e2e485ea8d17 0x195636686bd0ca9) (w 0x1bc246ac5e7056a 0x1a436848d78226 0xc0c18a822c8da3 0x236e262847a91b3)) (q (w 0x148a46ec1590969 0xcac1b448df8b02 0xc1418c822c91c3 0x180e3028602860b) (w 0x1712302c29b01ad 0x1a42471c5d3053a 0x239632c86918d42 0x239e266833911a9))) (q (q (w 0x1002474c5770a45 0x16d42d784250afe 0x8ec2d6457f86fa 0x174411648eb8b6a) (w 0x239647282b891db 0x20aa477c4250b69 0x23042da482b8212 0x19e635086789183)) (q (w 0x4fa312c60b0c49 0x17ec00548f181fa 0x9541b945fb8bfa 0x55c0c945fd84b2) (w 0x23d6032813e91e7 0x16c247bc4671195 0x182c31f48f98876 0x182e305865a8c7f)))))) (q (q (q (q (q (w 0x7bc116465b856a 0x71c1c1852691f7 0x174415085c491fb 0x191632282228543) (w 0xfca47fc06b07a9 0xbec11646818d02 0xc4c180822c85f7 0x173c27688dc8603)) (q (w 0x24062ba85248627 0x230a33bc6b50ced 0x1b62481c60d0ca6 0x1492482c06b00ce) (w 0x41c15d49078b06 0x242e419813e9213 0x17d62fb85f50015 0x11fa2fbc3391211))) (q (q (w 0x1ad431e490d91ca 0x1ad607e84808c7b 0x4fa476c57311d9 0x1af430f490f8216) (w 0xaea488c6630c3f 0x17242f649138652 0x245e0308140922b 0x149a48cc6c50c5d)) (q (w 0x1ac09f491b872a 0x247e1ac85f2923b 0x183630686530571 0x5540bf4921820e) (w 0x249604980bc9247 0x6040bf808f1155 0xa3405e48ab88da 0x24a61a28196924f)))) (q (q (q (w 0x11d2495c39508ed 0xa7c2e2492d81b2 0x55406b492f88ca 0xd4c2f9493181ce) (w 0x194c365863a9267 0x1b2e04280be8ca7 0x5fa42bc33910ad 0x1184246493582b2)) (q (w 0xbbc17685c4926f 0x1af434688da9273 0x21d434b468d8d9a 0x24ca26ac4d507e6) (w 0x96c05646978ba2 0x1af6138836a815b 0x1b2a17dc30705f5 0x118423946cb8526))) (q (q (w 0x134c19885e690eb 0x24ee05180be9267 0x122a49ec59d0459 0x125443a493f89ba) (w 0x72448c864090eb 0x11a424749198446 0x14f42db49418256 0x194371453d8b66)) (q (w 0x207417d494380d6 0xc3411642fb8616 0x19d41ea42fd85fa 0x251628c85428ceb) (w 0x14524a3c4510a2d 0x179a4a4c44d09ba 0x134c3a4494b863e 0x9924a6c7fd1046))))) (q (q (q (q (w 0x20bc35c494f8146 0xbc60ab82f092a3 0x24da467c8cf08f9 0x153c3f54953892a) (w 0x15d42eb49558aa6 0x2566023854492af 0x11ca4adc0a7032d 0x16e42f6495d81e6)) (q (w 0x25862c785ea92bf 0x16d24aec46112b9 0x2624b1c56108b2 0x180c00544138826) (w 0x259626b84908c07 0x15124b3c4df0921 0xf624b4c5190aaa 0x28c0cb496b80d2))) (q (q (w 0xd461ab835092db 0x14e21abc6690ccd 0x233c4994667873e 0x23b42f648cf89a6) (w 0x25c61c581da92df 0x25ce22c855b07d9 0x25d62bb83890a45 0x25de18782ff0459)) (q (w 0x18b24bcc5190a81 0xed44b9462d8cd2 0x17bc2cb88ec92f7 0xcc4364497d8be2) (w 0x16e429446c99266 0x17ba4c0c5d512ff 0x260e476822d06a6 0x2b221bc4371071)))) (q (q (q (w 0x15bc2d040ad8092 0xf161be83c48b43 0x146a1e0c37d0781 0xdf41df451b8702) (w 0xe5e1bd8396877f 0xf0a41cc49b10b1 0x12644ae43c386fa 0x7a60e281e890b3)) (q (w 0xe120f5c1c503d5 0xde41d4438586ee 0xe9e1bc83a68753 0x162a2c6c56b0b19) (w 0x70c0e4458b8ad6 0x244e08989128393 0x20fa114c2290afd 0xdec455457f87fe))) (q (q (w 0x28600a80a0907f 0x2a300c6010015 0x17fc00545f98bf2 0x17fe32082228017) (w 0x88a320c6430445 0x19f41f942238c8e 0x191e33f83f28c87 0xfca33ec68307e5)) (q (w 0x1a1c1f9467f8d0a 0x188e350862287e7 0x18a2315c6a10c55 0x19a430a46298cd2) (w 0x19a636286aa8c2b 0x190a2ffc6c50bfd 0x1b1c2fc46438d8a 0x190636386408bf3))))))) (q (q (q (q (q (q (w 0x185a323c6c70c8d 0x1adc31b46178d6e 0x19c635b86708c6f 0x88a005c6af0015) (w 0x1abc33e42238d5e 0x184e34c86128cfb 0x19ca336c6990cd9 0x1a6430046738d32)) (q (w 0x19fe34c867e8c03 0x189a319c65f0c65 0xfec00c46278cbe 0xdfe1bf801887f7) (w 0x621bdc37b0031 0x1f6c00c465f8eaa 0xdd61ba80188d07 0x621bec37d0031))) (q (q (w 0xfdc00c43818702 0xffe1ff801887ef 0x62342c76f0031 0x1f1c00c46878fa6) (w 0x1a863d880188d33 0x62355c7df0031 0x1f2c00c46af8fc6 0x1b163ce80188d6f)) (q (w 0x62363c7d70031 0x1f3c00c46ff8dfe 0x1dbe3c380188eab 0x100200cc71f0031) (w 0x442004017802e 0x5600a84008023 0x20fa1fcc3f90afd 0x340504401833a)))) (q (q (q (w 0x54008837e8143 0x119441e85950aff 0x1c7c271857e8e3f 0x1194231856d0af6) (w 0x25ea2bfc4711092 0xe341bf471f80f2 0x1e1e238847708ca 0xfba3cec5530fd1)) (q (w 0x1ec622c85610716 0x15123e3c3291095 0x182c15b47cb83e2 0xc6a3e9c6cf0f9f) (w 0x17542db85cd050e 0x1f5e2b185750bba 0x1f6e2bb84550b59 0x1f7e26c84e30029))) (q (q (w 0xfb23f1c8b106cd 0x1e4241fc4590ace 0x16ba425c789073e 0xd72455c55d0b1e) (w 0x172446985ef04c2 0x2576226850e86bb 0x11941bd498589c6 0x11d24c3c47710d2)) (q (w 0x125c23949898706 0x95c12f80b69317 0x176411d88a0931b 0x17242f7423b8bba) (w 0xa2413e822c9143 0xa2608085fa84fb 0x5024c7c4c10bcd 0xa64178499181ba))))) (q (q (q (q (w 0x4fc159820e9327 0x7140e1820a932b 0x13ac23388dc932f 0x4a406b49998b96) (w 0x55414d84691337 0x18944ca40e581ca 0x2c30d49958c7e 0x42c3014117822e)) (q (w 0x267608082b68c37 0x141a4cfc63d0d7d 0x13cc45049a18982 0x26962e685d89347) (w 0x88e17c82230cb9 0x42c005c00b0c31 0x8444ce802301be 0x182c4ca8141027e))) (q (q (w 0x268217cc63f0c4a 0x104404c4619896e 0x2686083813e8cbb 0x103c1578033072d) (w 0x11c423a85bd092e 0x118407b85d90bba 0x40406d813a934f 0x26ae0f085389353)) (q (w 0x26b607480f906e9 0x18024d7c0f708e1 0x5c35049b181b6 0x3024d9c011002a) (w 0x5435749b5811e 0x2da4dbc8210022 0x1e924dcc09f0126 0x26f63dc89bb8582)))) (q (q (q (w 0x4fa19ac3350bcd 0xa224dfc057020a 0x67c36a42898216 0x4bc44449c18366) (w 0x4fc06e861a9113 0x179a30dc1411352 0xb41cb49c3909e 0x3dc0c084750822)) (q (w 0x271624b84708823 0x1792454c12f1151 0x17a24e3c24b049a 0xb6a125c24b049a) (w 0x8324e4c2af052e 0x189402b813f007a 0xee400a49cb8c7e 0x9d42ff864c939b))) (q (q (w 0x111c321868884eb 0x1a2619982b4888f 0x12324e7c3b10915 0x253a4e8c461092e) (w 0xd64450494f86aa 0x4fc10182b893a7 0x5024eac6250c16 0x11143d949d7804a)) (q (w 0x276e190864893b3 0x2722005c00b01bd 0xfc29c49dd838e 0x107c211853493bf) (w 0x275e02f89d693c3 0xc2618583090e55 0x1b0a4efc03d13bd 0x279609f89e38c4a)))))) (q (q (q (q (q (w 0x279e41184f30e91 0x8324f4c58f0b69 0x236415749eb80d6 0x27be21e868093db) (w 0x17ec34a80db0975 0x27124f8c6810cfa 0x16f42ec49f388c2 0x27de18589f5855e)) (q (w 0x179a4fcc56b0bc5 0x278c2e349fb864a 0x27fe2c785f093fb 0x1502500c8770fc1) (w 0x280e2c7855b0762 0x622502c46108e9 0x1914191836705c2 0xf5a170c9bf0bf6))) (q (q (w 0x106c2f149bf80d6 0x2a503c4c90a12 0x10742844a09818a 0x45c1f984cb05c2) (w 0xcc1bd42e18c06 0x282e22283d8883b 0xafa506c317134d 0x3a43434a0f83ee)) (q (w 0x123c42d84710766 0xb82508c461092e 0x1ac0a080c501ba 0x203407e8a110fd2) (w 0x1fa2170c7d10eba 0x4ec03580d9138a 0x190a4e2c461027e 0x7241eb862f087a)))) (q (q (q (w 0x15c01f89cb0fd2 0x3f41708a110002 0x1c9c25b84b9138a 0x18b433c869f141a) (w 0x1b0c36083570c4a 0x2034134826d0b8e 0xb043dc42e18fa2 0xb863d282e10c5f)) (q (w 0x26bc0ce84970821 0x2842506c461062e 0xd9a509c9c501fa 0x3740b6860113b6) (w 0x284c3f4806b0282 0x42c3a18a0d0e4e 0x18944e281070202 0x171c37486c306ae))) (q (q (w 0x2034138826904da 0x186a4edc7d10eba 0x1a041f985fb00be 0x27144d48a070216) (w 0x1b04312884f0d3e 0x12e42e386c30d72 0x269c4098727096e 0x276c3dc830b10ce)) (q (w 0x1f443ae880d05c2 0x243e02b890e85c3 0xe12170c2e11021 0x1ac22083d513ae) (w 0x274424987e90732 0x125c42d49a988c2 0x4fc343806b0fd2 0x118407e81330256))))) (q (q (q (q (w 0x7244e58602938b 0x4fc0a089d7018a 0x19bc03583d50c66 0x124c4d487e90732) (w 0x1f443ae89c513a2 0x8324e2c4610c4a 0x3f44d449cb8046 0x2034325866f13aa)) (q (w 0x1d0a4e8c6250eba 0x41c4088727141a 0xc841b389d505ea 0x9a44e287a513a2) (w 0xd5c13886e904da 0x171c36086790d86 0x1a7c283850b097a 0x124a4e2c5c70d82))) (q (q (w 0x784343880b077a 0x8c393820d01ca 0x6c02f81410c36 0x243c3e8875d0c06) (w 0x41c3a1810101fa 0x274433789a893a3 0x275425e846101fa 0x19e434f85070a16)) (q (w 0x1b0c36086250c7e 0x26a64e289bd0b8e 0x4400b80150d0d 0xb8617089a8938b) (w 0x28124d4c58f0be5 0x125c44149d18706 0x3e435549d588c2 0x18f435f85c693af)))) (q (q (q (w 0x276e33c86c08d7f 0x2772506c58f0a8d 0x27760a0821101b2 0x285623080f708e9) (w 0xdac458c8b10b8d 0x286609882be942f 0x286e07e84bd0921 0x4dc312863f13b9)) (q (w 0x1efc4d949dd8402 0x1d244f3887a8f7f 0x13242f3487b9046 0x287608382b89367) (w 0x204250fc59511a5 0x288650b82f310ce 0x2882511c01706f9 0x2462510c7b905c2))) (q (q (w 0x17c0ee820b046a 0xa5c09889dd057e 0xcc419787a50e86 0xb7c51088130656) (w 0xd5c31f8369063e 0x285c2e382f30d86 0x1d7440682e10f72 0x25f414583728417)) (q (w 0x204211ac34d033e 0x1ac3f4491990ee 0x11c43d2849705f2 0x1d7439380f70582) (w 0x162a17cc4610fa2 0x17940f089dd8d66 0x1ac4ca820f0c36 0x1d7417c8a130fd2)))))))) (q (q (q (q (q (q (q (w 0x91c31f86250fa2 0x15f42e68a07045a 0x1e9440785dd0bb2 0x204c408830b0582) (w 0x1ae442786c31232 0x82c2e386c10d3e 0x10ec1f6420b85c2 0x1a7425e80430a12)) (q (w 0x11c424580cb06f6 0x2844237861f10b6 0x152c2308a13092e 0x1e742a7880b0762) (w 0x9b4324420b8416 0x7dc2a142e184d2 0xa2c4be42f98b26 0x4400a86b68c37))) (q (q (w 0x1fd234ec7fb002e 0x270c330420b8416 0x17ce2dc85f28ff7 0x24661d98133091d) (w 0x17ba4cac0e908e1 0x28462e4887906a2 0x2742509c4610925 0x28860a083d501b2)) (q (w 0x218a512c1dd0419 0x24440a04a2793f6 0x28a642785e89223 0xada515c5cd0bb5) (w 0xd044be4a2d9062 0x9fc1a0896e945f 0x172c2ec496f8516 0x28ce2be85dc9463)))) (q (q (q (w 0x162a51ac1e10419 0x242c15d46b18d62 0x28de0d483729217 0x273a490c9210c39) (w 0x178a4e7c49708c2 0x9741164a398b0e 0x16e42e685450a82 0x28ee2ee85d90afa)) (q (w 0x118451ec497070d 0x234c1308982947f 0x208a520c8791142 0x151a521c749099a) (w 0x24441b44a458b26 0x23642be85d69223 0xe0c1ea4a47845a 0x292e00a841c9493))) (q (q (w 0xada526c011072d 0xd6c4be4a4f8656 0x1324260867e94a3 0x1324260868094a7) (w 0x208400b89b68993 0x26de514869a9043 0x8b2514c2a90bb1 0x124a145c28b04fe)) (q (w 0x295e07e8a558732 0x288a52cc3bd091d 0xdf2511c3ab0766 0x118442d4a5b81d2) (w 0x28b61958a2c94bb 0x15142a0825d03f9 0x146e2b8851a94bf 0x6022b8c0e908e5))))) (q (q (q (q (w 0x15ec4264a61812a 0xa0405180bc94c7 0x165c1ad85ec94cb 0x29a631288f094cf) (w 0x282a535c1070e7d 0x107c2844a0b80ce 0xada536c43d07a2 0xe5a537c1070652)) (q (w 0x27842844a71881e 0xc9c0f282b493c3 0x106c20c853494e7 0x1f124f0c9e114eb) (w 0x29de1bc837707a2 0x9e05f80270179 0x1422137c26f06d5 0x1a7c36044cb8996))) (q (q (w 0x29ee222850894f3 0xd7e1af822b06c1 0x17521b0c42d0789 0x10941df4a7d8aea) (w 0x25be2c7896e94ff 0xdfa4acc04512b1 0x15343bc4a8180f2 0x147c0ed4a838ee2)) (q (w 0xe344b84a858066 0x2a1e231847492e3 0x2a262bc81d50a49 0x148a545c5190a49) (w 0x4b43424a8d8a32 0x25c423b4a8f824e 0x2a46188886692e3 0x11f4081810d0c05)))) (q (q (q (w 0x11842374a9387e6 0x1dfc2668730952b 0x11ba54bc347068a 0x25c254cc49f0716) (w 0x125444e4971893e 0x2a76417847e9537 0x11fa54fc1c50569 0x19c3704aa1821e)) (q (w 0x10ec22f83d31547 0x4fa552c37706f2 0x14642e24aa39546 0x11bc0188470954f) (w 0x2aa64d684708063 0x2a82555c0cd06e9 0x1f3c3494aad86f2 0x2ac62cb85f0955f))) (q (q (w 0x21a2555c0f11555 0x2a8437e4ab38942 0xde424b84a30f92 0x2ade2ba87d0956b) (w 0x2aee2598ab98baa 0x2aa43c24abd8fba 0x2afe22f85129553 0x214a560c4590f89)) (q (w 0x227c3c2485386f2 0x2b0e19587e10b92 0x1e1415781d70fa1 0x1f645588a46958b) (w 0xeb42a04ac78b92 0x2ae2565c59b1593 0x2b3e3ee8acd8b92 0x1f52568c32b0fc2)))))) (q (q (q (q (q (w 0x2b4e2e4854f12c2 0x2b56173831702cd 0xde446d84c50c0d 0x2b3656687e095af) (w 0x1e6c3d78ad115ae 0x184c3284ad18fba 0x2bc102809d04e6 0x14242e382330492)) (q (w 0xd9c1b482b50312 0x182c316869b0d72 0xfc4349882f06ae 0x2aa2004c3290012) (w 0x2b443e484610932 0x69c0b2409d8f9a 0x276c1ea40af8362 0x261c1ca87d08313))) (q (q (w 0x2aac25084770f0a 0x138c2f8409d813a 0xdd2309c59507e3 0x1134328c0170022) (w 0x2aa60e887d0930f 0xddc1bc855307a9 0xec428c8a5e9557 0x1f143ea87d115a3)) (q (w 0x1db42a585530a9e 0x2b6e11f81d895b3 0x26aa56ec3110bb9 0xc442ec49ab86f2) (w 0x261e22a898695bf 0x27604e82cf0f09 0x1f7423a85210bb9 0x276c2e34ae18fa2)))) (q (q (q (w 0x2b8e03585531556 0x11d2572c2070b8d 0x3545704ae78a42 0xc2c4d681d706ea) (w 0x11d206ac7d10fba 0x170c14d8375072a 0xc2c4d680d5055e 0x11ca06ac7dd0fa2)) (q (w 0x139c2f84ae18716 0x165427a85f095d3 0x172418785d695d7 0xb9c2ec4aed8b06) (w 0x33407a837495df 0x35606a878495e3 0xb6a552caa51581 0x2b1a560c2af1552))) (q (q (w 0x17243ec8a4706b6 0xd9c1798ac0958f 0xcac5664ac18f5e 0x1f141c5852a959b) (w 0x1f142a687d495e7 0x14ac292838b0a32 0x152c56c81d10aea 0x1aec55085c70f92)) (q (w 0x2b043308663105e 0x1bf41bc87d1159a 0x3543d7879b013a 0x1e1406980cd0fba) (w 0x2b1456a8784819b 0xabc0e782da9583 0x2ae42de8ac0959b 0x1c761ba871d15e2))))) (q (q (q (q (w 0x1e14560c9ad1599 0x5ac0b382ed05ce 0x3540668375157a 0x1f74066871d013a) (w 0x2bbc0b3409d957a 0x3562308030819b 0x2ab2176c5c914cd 0x123a38ec10f155e)) (q (w 0x26aa533c48d085a 0xba42f749ab8aa2 0x9c41b442ef85de 0x261e3ec8986955f) (w 0xf5255ec6611049 0x43c2414acd8cee 0x122c027848c95ab 0x61c315865895e3))) (q (q (w 0x18ae0838a6f0652 0x124a57ac4270029 0x115428b4af7825e 0x2bee2c3854695f3) (w 0xe5a57ec4bd0a1d 0x5257fc5750af6 0x145c257842708aa 0x19c09f4b018a22)) (q (w 0x2a8e0d58aa29607 0x2b5a582c4af0a21 0xa4c2da4b078656 0x10ec22285870dc2) (w 0xddc1bc83d10a6a 0xe2c230898a9613 0xcfc4ad822c9317 0xee4249495b8fb2)))) (q (q (q (w 0x173425981669617 0x2c3e0768470961b 0x1264434c8690f09 0x16ec2ec4b1188c2) (w 0x4c25780cc9627 0x12c423840cd8b92 0x175c1738ac6962b 0x17244568575019a)) (q (w 0x1eba066cb070fc2 0x1e140668ac7859e 0x280258bc7dd0fa2 0xadc3ee87850672) (w 0x1a4c004860b0f5e 0x1ce408984c710a6 0x54458887c9162e 0x171a004c79b013a))) (q (q (w 0xb343b64a018d72 0x243258ccae3162f 0xd2c41786b915ca 0xd2e1bc810f155a) (w 0x1f24230849708dd 0x1f441c5834b8696 0x2c643e282cd0eda 0x58a572c6fd0f0a)) (q (w 0x2a4445082ef069a 0x4c586889885df 0x17742c1895a9523 0x2a440cf8157134e) (w 0x1f842668739025e 0x12f4009830b05de 0x2c5a177c7850fba 0x1f743c285c715a6))))))) (q (q (q (q (q (q (w 0x131441787e10d72 0x12f417787c9155a 0x1e12177c6fd15ca 0xee400a88a7062e) (w 0x2c342dd87d90926 0x4c2e68169025e 0xbcc45349a78966 0x54367835706ce)) (q (w 0x269c25e84f11116 0x12cc0b487e10656 0x4c3ec85cd0b92 0x1f7455c82ef0f5e) (w 0x229e04e879b0012 0x1e143e380cd0e71 0x2ab4349860b0fa2 0x1ebc3ee88a70f92))) (q (q (w 0x27400486fd05de 0x2aec0b340098f36 0x4c58685d905ce 0x2bd2177c09d019b) (w 0x175428b8511081e 0x2c5423884770b76 0x1f640d884a101da 0x243e682ef013a)) (q (w 0x1c76561871c914f 0x1ebc18888970fa1 0xbbc45386fd0e3a 0x10344e642ef8f36) (w 0x138409785130926 0x16ec2e684b302d2 0xc442ee85d90026 0x5920b4c7d9036a)))) (q (q (q (w 0xdca206c4af09c2 0xba428985dd0b56 0x5940b381ad05ce 0x256c18785d882cb) (w 0x12ce09781ad02be 0x12cc38ecaef02c5 0x4c2068b0d02ca 0x12543e4416582d2)) (q (w 0x5a600487cd05de 0x1762206c5bb15e1 0x5a4206851102ea 0x1f3417787c9019a) (w 0x1ce2066c09d0012 0x33425e84e10c56 0x54437e81650f5e 0x243e6879b013a))) (q (q (w 0x2c02066c2ef0f92 0x127400987d9015e 0x2bc2588868815f 0xbbc3e480cd093a) (w 0x2600487cd013a 0x2761de81f312d1 0x1f72057c54d0faa 0x139c28940098012)) (q (w 0x1ce41958aa30fc2 0x182c0878a6f056e 0xde455086930c4a 0x2a843478677154a) (w 0x1f141bc84950f92 0x16da066c49f0f36 0xc2c44b41658522 0x1f743e8878502d3))))) (q (q (q (q (w 0x33606681758f5e 0x33606684a10df9 0x214c2a980690ce9 0x11841c587c90f8a) (w 0x1db40798ab308ee 0x6dc39c86e105a2 0x1e6c1bb8379034e 0x36442442ef819a)) (q (w 0x1f7431285750282 0x154c03583d50cf6 0xdfa24ec37706f2 0xa41f28465008e) (w 0x1ec41c58a991192 0xa624e87c508b2 0x74429285750fb9 0xbbc37e80290eda))) (q (q (w 0x544c34029819a 0x1f742ba85d50b96 0x1f6428b8455089a 0x12761c5847685df) (w 0xa417744b181e6 0x17543ee4029819a 0x16e42df846f0a3a 0x145a014c0cd0052)) (q (w 0x10ec37e86e1036e 0x2aac53b806b00d2 0x26ac35486790f8a 0x158c3ea87c50eda) (w 0xa42a585550ac2 0x11c2014c0cd0f36 0xa43e840cd88ca 0xbbe00a86508053)))) (q (q (q (w 0x120a259c5751455 0x1f6417744838226 0x14762328ae085df 0x22da315c5190a4d) (w 0xcac1b2465189ae 0x13642e784b48ceb 0x109c21485f08cef 0xa601487848d1f)) (q (w 0xf92354caf106f9 0x102c28b46e1875a 0x214e2dd85d48f5f 0xce415b486988de) (w 0x256e0d38500914f 0x181a4c3c46715e1 0x16d2303c4c50656 0x2b8c3e249a78896))) (q (q (w 0x26ae2b185610eda 0x27363cd8ab514b9 0x1f4453bc3950a55 0x1aec55b85c70a96) (w 0x1f8419583670cc6 0xbcc3ee88d905da 0xd8c09b87d91582 0x5d4571876d039e)) (q (w 0x20bc4e687c50f36 0x1f742de8ab8939b 0x29bc39c49cd939a 0x5d43cd8831139a) (w 0x73c55b8a76939b 0x152c56c87dd0fa2 0x73e4e686b90b8e 0xbcc56c8aa9055d)))))) (q (q (q (q (q (w 0x198435c88250b8e 0x20c453748258f36 0xa6c4cd8739104a 0x244d681cf06ea) (w 0x73e23081750f36 0x1f143ea8ab51105 0x12f420684b4904b 0x10ec225850905de)) (q (w 0x159c03d88a507da 0x1f340048ab50766 0x26230879b0052 0xe2c44484bd0695) (w 0x1e6c57187c5156a 0x2bc58487d48697 0x2429287c50a32 0x26ac1a5876d03a2))) (q (q (w 0x1f743e887390aea 0x1b0433c869f14de 0xa43e681750f36 0x1a944178831039e) (w 0x7440578af28013 0x153c41240af8a96 0x4bc057876d15c6 0x1f743e887390aea)) (q (w 0x20bc00485c714de 0x11840ba879b1062 0xe2c5464009839e 0x2b8c2a787c50faa) (w 0x1f442ba80af0eda 0x1ae42e3854b0fba 0x22ea004c1cf0012 0x81c46c876d04f6)))) (q (q (q (w 0x4fc2e3895700aa 0x1ae42e481dd1356 0x24343ee87d10c4a 0x181c349882f0fc2) (w 0x243e48aad021e 0x5d43cd87d906f2 0x263c280290f9a 0x122a057c5990b5d)) (q (w 0x128c25841758782 0x1f845838ac6839f 0x1bf43cd8785159e 0xa601487cd0012) (w 0x3cc1a5c4991139 0x1a4e1c58a948963 0x1f240048b110df9 0x119c24640098052))) (q (q (w 0x149c56d85228053 0xb143c2479b8b7e 0x1476071851c904b 0x22441c5790a55) (w 0x138c50f4825904a 0x22ee2bc8524914b 0x1f143b6857510c9 0x21962a5854d0a9e)) (q (w 0x22d21acc359057d 0x13143e68aa51356 0x77439c83590fc2 0x14e407e81090b0e) (w 0x19e423f847b0a6a 0x1ae4360882f0d4a 0x1f743e888650b8e 0x1f2441286fd06f2))))) (q (q (q (q (w 0x21960048785052e 0x2b8c3e6849f0f89 0xb0c18f876d15ae 0x1f2441286fd057e) (w 0x3f40048785052e 0x1f7428c887e916b 0x1ae42e3854b0fa2 0x127c3e688db105e)) (q (w 0x7c43b68ae30f8a 0x1bf40048379116a 0x21943ea87c9104a 0x2b144978374916b) (w 0x1f4446c85c90a32 0x2414b87d90fba 0xd640fb81fb135a 0xa5c07e88b50fc2))) (q (q (w 0x21943ea80090f0a 0x2b8c43f87c486b3 0xdd62a588250dfa 0x14641ba82c30ed9) (w 0x1ae42e387dd0fa2 0xd641bac47f105e 0x1f543c287c906f2 0xdd21acc00910ca)) (q (w 0x1f541ac87390212 0xde43e4878510ca 0xd6641286fd0012 0x8b417785d3125d) (w 0x148c0e68391083a 0xdd600487d90a4a 0x15dc11688e305dd 0xef42c983750af2)))) (q (q (q (w 0x14644b48543076e 0x7c42ae84610fb2 0x2b8c3b687d10012 0x2c22177c8250dfa) (w 0x1a9433c87d11356 0x15342e386b90d82 0x2b8c3b682ef0faa 0x125424b87cd0f8a)) (q (w 0xbbe1ac88250dfa 0xd664128ae30df9 0xa0a1bac3531325 0x11c1e2427784ee) (w 0xa0e1f283ef085e 0x8f43e6c03303b1 0xc5c38d47d98a46 0x14e412881e88fc3))) (q (q (w 0x14643e541e98a6a 0x8b41828a2a8f97 0x5400b86fe90cb 0x1942386c70d0022) (w 0x114400a465188ce 0xd4448a48b58892 0x264e08782b691c7 0xb8c116499b9062)) (q (w 0x17642ea82431357 0x72c142821e935b 0x161429441cb80fe 0x1f2e2ac87ca8b0b) (w 0x24424e6c4c508f9 0x199a488c06504e2 0x7144f54667838a 0x158c3a649eb8386))))))))) (q (q (q (q (q (q (q (q (w 0x152c2b0875713d6 0x297250fc6c30c7e 0x19a43074a2b892e 0x9c4210806d0b1a) (w 0x1d72036c5370a72 0x152c2e34669943e 0x19a616286f30cd2 0x38607080ef0cbd)) (q (w 0x216a077c109119d 0x199c0364a1f8946 0x2512036c997041a 0x3a432f466783ee) (w 0x251635f89ea8cbf 0x29763ae85750ec5 0x19a453bc87f0ec5 0x153c3af875d0a32))) (q (q (w 0xb0c3a685530eae 0x19a422e85b6951b 0x25143ab899704ce 0xb1437980650dae) (w 0x171c361863f041a 0x1d3454681c3038a 0x502334ca5d0586 0x194c4614a8d80ca)) (q (w 0x259c13887650412 0x1c4023874d0dae 0x70c0e2805500ee 0x15ec4434077824a) (w 0x261c2178303002a 0x137c4b3835d11a6 0x1b5a104c6690ec2 0xc0e0db836904e2)))) (q (q (q (w 0x198418180f3029d 0x71419588c31062 0x19a43a88077024a 0x137c520820880ef) (w 0xb443a680770eca 0xb3c3a98761024a 0x82652e884880ef 0x1d5c3af8ad10eb9)) (q (w 0x822181c5530a9e 0x1d3203bc07701c2 0x2a2a070c54b0606 0x1d743af81d10aea) (w 0x2282104c54b0a9a 0x2a7c3b2831f09be 0x22ca181c1c51186 0x244c3b2872f09ce))) (q (q (w 0x71431d88311186 0x6dc22f851686bb 0xd744cb82710dae 0x164c259822c86bb) (w 0x14942d682a703aa 0x1d7422c85190aea 0x154c2a787570ebe 0x1d343a9835d0a96)) (q (w 0x1dc3ac82d1059e 0x128433487510ec2 0xae4087875880ef 0x1d72181c1c50606) (w 0x11f21aec49f0d26 0x43c22c850f097a 0x1a4424f835d0eb2 0x1dc37983030cb2))))) (q (q (q (q (w 0x1d321aec6690ea2 0x1d5c104c2090aa6 0x20c435c85c706ba 0x1d4403b86f30606) (w 0x225c3ae40778cd2 0x1de03b87530616 0x241a181c8e508f9 0x2514379435d83aa)) (q (w 0xc7c4d187648ca7 0x287454f88c30e5e 0x1d4c2e386c30c16 0x1d64329874d059a) (w 0x1bcc3348751038a 0x1d7c2ac874c8ca7 0x1d7431e839f13d6 0x43c15c8657121a))) (q (q (w 0x19a43a881c50ca6 0x1d7231ec54b0de6 0x18f631e87570ac2 0x1941338a370dad) (w 0x1b0c31f820d132e 0x194e0e181c50b8e 0x14f429183e11151 0x25a428c85bb0516)) (q (w 0xecc3af85d70966 0x3842a785750eae 0x1d3410586530412 0xcac3a9830b059a) (w 0x19a43a88761063e 0x1d6c3ac863d0de6 0x222432f40e180ee 0x118424b8a2b15c2)))) (q (q (q (w 0x1d5c2f3875d097a 0x1ae436785c70412 0x38454f88310c16 0x3863ac86690ea2) (w 0x71407088e70e5d 0x1dc3ad86690ea2 0x1d5c4c5875c81c3 0x268a29ec5c70412)) (q (w 0x287454f872f063e 0x28a429e45d7838a 0x17242eb88310d72 0x1d443ac80e10eca) (w 0x2322070c6f30cd2 0x176423a82a70b7e 0x1d741c5813b01b2 0x18f42e382090eae))) (q (q (w 0x20c435c86590c46 0x1bcc070810f0572 0x17240e286690ea2 0x14f44e687648a7b) (w 0x43c15c86590d22 0x1d6c0e286f301c2 0x1de334875100ee 0x1d7c3ae851914ed)) (q (w 0x152c104854f0eae 0x20c435c80e18b8e 0x14f62c789148413 0x14f43af854f00d9) (w 0x1b0c35c863f0d4a 0x1cbc4d1875901c2 0x230c18f83290eca 0x1d343a98209153e)))))) (q (q (q (q (q (w 0x1dc09b82d1059e 0x70c0038003038a 0xe33487510442 0x1e19586550bc9) (w 0x2912036c99f0419 0xc3b1407783de 0x3861c584748007 0x22520e1c595134d)) (q (w 0x16ec23a41c5894a 0x88613c893a8413 0x2c4c23845d7810a 0x109c28b463d8942) (w 0x195619883668ca7 0x145a32bc4070975 0xbc232fc459093e 0x10ec28442f1853a))) (q (q (w 0x15ec22a85b68cd3 0xe001874e8daf 0x1a4a379c8250df9 0x128c28e4693892e) (w 0x1bf624f87b08a3b 0x1bca38fc4a50e3d 0x157403b472f954a 0x1d3624f878680ef)) (q (w 0x13ee27d83fd09fd 0x202a27fc4651329 0x3744d8474f8a9e 0x16ec57347518006) (w 0x1d4e2ec85dd13ea 0x16643abc0171495 0x86410b83e10b6a 0xcc20781db072e)))) (q (q (q (w 0x8fc2388475045a 0x15cc2dd85cd0b96 0xc5c44f89f50bba 0x2554541403381ee) (w 0x250c368870083b7 0x78c02b820c842f 0xf860f082b88433 0xce18b88970065)) (q (w 0x1b464ab85b90a49 0xf5a3acc40f0bb9 0x116c28b475b8876 0xe7c081847e8ebb) (w 0x1d86421813a8ebf 0x14da16fc2df0569 0x1a2c35c4537849a 0x1d8e087813c8d17))) (q (q (w 0x27123b2c5c91351 0x17242e24787901e 0x15f418a85dc8f63 0x90c4d6897c904b) (w 0x1e1c26c88d30b2e 0x229443385d50af6 0x143a407c5c9101e 0x11f2421c459093e)) (q (w 0x3e452d48878206 0x11d41ee8470912b 0x44415c489f912a 0x22a611881c8914b) (w 0x1ffa459c39708e9 0x1d2a472c4cd098e 0x2396472873f098a 0x239e08984d308f9))))) (q (q (q (q (w 0x15be2a4856f1279 0x11ba329c6530a21 0x9044d5490d892a 0x224c0be817f04be) (w 0x133c2f142418326 0x224e2df8474899f 0x141a489c109027d 0x17d249ec509080e)) (q (w 0xc2fc45f58006 0x180e00186028bf3 0x18022fdc0030bf5 0xc32446018006) (w 0x192e001864a8c93 0x17fa322c0030c89 0xc32045ff8006 0x45e00181168c83))) (q (q (w 0x218a4a1c003144d 0xc17048638006 0x9d6001827485c3 0x27c2111c0030445) (w 0xc00549458006 0x259e0018a088017 0x2a4a144c0030511 0x10ec2db40038006)) (q (w 0x18e40f5498784ce 0x19f434a49958c02 0x232232bc6570cfb 0x192234ac5bf0ac2) (w 0x31c0c349978c02 0x99c47c4187818a 0x1fbc22286ea91f3 0x8fc11b85b0933f)))) (q (q (q (w 0x1bc2fa860e847f 0xdac19082e08c1f 0x4ac24649a386ce 0x16f42ea446988d2) (w 0x13441cd847a934f 0x7cc1de85448737 0x130c25f868083e7 0x26ae126858a89a3)) (q (w 0xe3407884a308ed 0x271602383be9363 0x2bda4f5c5550a85 0x196c36149f1877a) (w 0x28260f082b48cb7 0x83a484c1e11211 0x43c3064a2783c2 0x277632589dc9453))) (q (q (w 0x152415f83990d69 0x15b42b985d48d6b 0x14943e685228adb 0x28de088847c8ae7) (w 0x1202522c39908f5 0xda2525c4c50c0e 0x20bc55047fb8ff6 0x11844864a5b8d72)) (q (w 0x209e4178826921b 0x230a2b6c56d1039 0x2076361860b03c2 0xe961d2811508fd) (w 0x171a52ec06b0421 0x23c05c46bb8d76 0x2a0e40e85c694ef 0xf02325c64b0d65))))))) (q (q (q (q (q (q (w 0x223c4c946b380a2 0xcac3e985e8911f 0x2352548c4c5021e 0x2a442628a4b0a66) (w 0x11ba525c10f0656 0x12c1e04a91872e 0x2a5601781d89527 0x259a54fc4c515a9)) (q (w 0x49c4984aa3804a 0x142a498c465053e 0x2a9622083d90812 0x18402c85f90c9d) (w 0x1ac1ec464f84e6 0x40c08686029553 0x43c01d82b89557 0x7ac32086348077))) (q (q (w 0xcbc1928648955b 0x24ae07a892a956b 0x218a41fc089107d 0x1f8c2e3441b8836) (w 0x2ade21d83e68fc7 0x204a55cc2f71569 0x203e4008811101e 0x2aee23d84210bc5)) (q (w 0x1d923f0c30b0fc1 0x14cc15d4765869a 0x8d4186897c9583 0xe9c33986b0846b) (w 0x156c22c83e4861b 0x19ce03c86aa874f 0x1e5c358c86b0f1d 0x21dc388497d8f2a)))) (q (q (q (w 0x1512561c6f70e1e 0x7c4e54ac583f6 0x2b1e16287aa9397 0x8c5124acf8e1e) (w 0x15841f24a25803e 0x2b4e04f805295a3 0x2b5637b82c10df1 0x2b5e2aa858f12f1)) (q (w 0xd42471c56d11c5 0x158429543518ada 0xcb43224ad98aea 0x26ec3c743238646) (w 0x2b6e17a8366865b 0x1f02436c86d0f81 0x27b62b6878313da 0x27ae28c858f13d5))) (q (q (w 0xe861d0805b07a9 0x1e52091c1230d55 0x16e42914ae3959e 0x1e044e9873295cb) (w 0x155429149d38f2e 0x44608882b695cf 0x1e3c3cb89eb0f21 0x7844f5881695df)) (q (w 0x14645734af383ba 0x1e3c3c8885f15cf 0xd062b6834095eb 0x282116c56d0459) (w 0x15b419f40a18ada 0xc162b68304867f 0xbf2180c56d0601 0x15b44bb42fd8ada))))) (q (q (q (q (w 0x23662b688d892ef 0x424c1c56d1305 0x15b411d40118ada 0x9f62b6827c8477) (w 0x5a00ac56d0029 0x15b43ef40178ada 0x28462b68a108fbf 0x28ea520c56d1481)) (q (w 0x15b45234a3b8ada 0x28be2b68a2e948f 0xa2a526c56d1499 0x15b44b7428b8ada) (w 0x288e2b68a2292df 0x9da4d6c56d1359 0x15b445a42778ada 0x21962b68864916b))) (q (q (w 0x1d5a120c56d0481 0x15b447d47578ada 0x1e5c3b287908adb 0x1be23b2c7330f06) (w 0xbea47dc2c1059e 0x46435542fb8b3a 0x2c06008876e95ef 0x1b1600880170d89)) (q (w 0x1aaa55fc1ab157d 0x22d40088b07802e 0x1b1a228c4510892 0x22d60088017002a) (w 0x2c02584c55d1419 0x22ea580c017002a 0x7344414b0d839a 0x5c34248838ac6)))) (q (q (q (w 0xd6c5584b118022 0x2c561ad822c9627 0x2c1a315c5590c55 0x20fa583c011002a) (w 0x15d429544a5894a 0x68c369483f8ac6 0x6bc36a46d38336 0x18aa369c6d30e26)) (q (w 0xa1c116462b83a2 0x159c10f86d584f6 0x2c660ab822c962f 0xc140c0817f0126) (w 0x2c760d687349637 0xd3e1aa834f0459 0x2ada58fcac30df5 0x2ade0a0850900aa))) (q (q (w 0xf14216842f0bd5 0x245421984f88bd7 0x15f442644f99142 0x7b405380529643) (w 0x5c00a80189647 0x290427684f50022 0x159c2da401994c6 0x48c3d54b2588b2)) (q (w 0x2c9e2738a408247 0x15742c782870b5d 0x2c4600a8b10850f 0x8b2362c0150d89) (w 0x93c0f5433d867a 0x1bea088c8a50222 0x2c743d1424f95aa 0xcf61a1833c95ab)))))) (q (q (q (q (q (w 0x1e3c42f85630b5d 0x94e129858a963b 0x162e26d84e51601 0x8b2594c44d0a25) (w 0x2b92479c34f11e6 0x2b9653e85630aea 0xdca203c40707a1 0x7344834b2b8516)) (q (w 0x241e2c98542839b 0xdd611688ed06e9 0x2ca2304c6091541 0x16642d94b2d89ca) (w 0x1314303847c965f 0x26e603989b88c0f 0x2cc62ba85630a49 0x150a467c113119d))) (q (q (w 0x26e2599c5e50b0e 0x43c30349b9850a 0x1c5c1888782966b 0x2ce622f86da966f) (w 0x228446982611359 0x260e52889829677 0x29462bb83890a55 0x2cc259ec5191661)) (q (w 0x15b44834b3f83a2 0x2d062dc85cd045a 0x14aa57bc11f15ed 0x2d0e2b281d3071e) (w 0x2b325a2c1dd0571 0x17ec1914acd873e 0x2d1e1aa82be8647 0x2d2602a839907d1)))) (q (q (q (w 0x2bea0bec15902f9 0x9e41164afb8732 0x10ec1e84279850a 0x2d2e1df8548850b) (w 0x17745a6c57d0459 0x16741ad8914969f 0x29f42dc8b3096a3 0x2d56179818096a7)) (q (w 0xa745abc9070459 0x2d661a782bf0b82 0x172c22684550ead 0x29f45a987d715ca) (w 0x2d6e22283d696a7 0x1de03b83051475 0x4ea51dc60b149d 0xc142ec4b5d8212))) (q (q (w 0x25ae222896a96bf 0x2bb62f78aed0681 0x17242f684331141 0x251c2c5851096c3) (w 0x251e2c885468b17 0x8825b1c1f716b1 0xc2c3e64b65810e 0x1f362918525061e)) (q (w 0x149a5b3c2550a8d 0x15121c7c38f03ae 0x25dc1b9404d809a 0x1d5c22585b696d3) (w 0x148c2e5828b0712 0x255c25985b90a4a 0x167448a4b6b8aea 0x16762ce854296db))))) (q (q (q (q (w 0x217259ec1d11679 0x21760cb818f09b6 0x25dc187834116d9 0x2dae2b08b6a96db) (w 0x1a625b7c33f1655 0x2dc600b8011002a 0x2b56087810915a9 0x2dce4098b6b0fe1)) (q (w 0x1efa5bac4b30515 0x255c2d785cb0b22 0x148c11e82370eb2 0x15d428c85250ae6) (w 0x8042a787b90f76 0xeb44a342378a96 0xa1e2be8286928f 0x1676116856d0b39))) (q (q (w 0x16da46fc38911bd 0x112c2d645b78af6 0x172c11687bf0b26 0x2dde2ba89570966) (w 0x16b42d783db16cd 0xe245bb88d90b26 0x1eec28c835d0a46 0x152c2a9854f0f66)) (q (w 0x9ec2d843db8aea 0x2dde2c9822c96cf 0x20862c785911041 0x16e42e682f9169d) (w 0xa0449d4b4f8bb2 0x2b262c88ac89277 0x241c5bcc2550b5d 0xbc6178822c96f7)))) (q (q (q (w 0x176a5bcc25d16f1 0x77457d4b7d8b96 0x2c561a98b1495f7 0x230c2c381dd0a8d) (w 0x213c46d85e90732 0xbe41164b7f905e 0x65a5c0c5b90b9a 0x15545454b83869e)) (q (w 0x1396272850e9517 0xd3c17844498892 0x1752178c5db0b06 0x13d45b84b858b02) (w 0x19fc55a4b8789da 0x17542dc85729713 0x15e02b813e9717 0xc6a5c6c4ed1169))) (q (q (w 0x7dc5a34b8f85c6 0x8f611e85289723 0x2d2a02dc05b041d 0x29e05480a704c6) (w 0x352016c02d0cb9 0x158452840a9892a 0x98e2ad894681ab 0x290232ec55b1591)) (q (w 0x153c513494789e6 0xdd61808374944f 0x902053c25b014d 0x79429b42418336) (w 0x8d61a6823483cb 0x8da002c0050221 0x157403b411187b6 0x8de0ce89b880ef)))))))) (q (q (q (q (q (q (q (w 0x1d8a178c30505e1 0x183430e43db80d6 0x1d8e276870c8a6f 0xd6c1a9c353148d) (w 0x143a4dcc5c90e86 0x17345a644db89b6 0xc14523c5d90bba 0x112c2cc85b494a3)) (q (w 0x17340e6822c9593 0xfa2178c2f10b72 0x19c0a04b4b875e 0x282618f8a08969b) (w 0xafa141c2830b59 0x3f45ac4b938b7a 0x2e5e2dc85da972b 0xfb243ec56110f9))) (q (q (w 0x25b4479407980f2 0xd4c29e48f3869e 0x2d924b6c5c916a2 0x1d3c3bb4b6588ba) (w 0x1e763ce87768e9f 0x17a25ccc5530eed 0x131446d865b15f6 0x2bee35c884f105e)) (q (w 0x2bea26dc4db0f0d 0x1f645454afb8656 0xa1c1a847d98a32 0xc7c2f442878a7a) (w 0x151c2e08587057e 0x11f41cc80fd0a8a 0x1314417884f11b6 0x27ac10988aa9737)))) (q (q (q (w 0x2652109c5751516 0x278c09d48ab84a2 0x25b64b6873493c7 0x269646c89a50459) (w 0x2e763f4854d1015 0x5400b80110701 0x2e862dc85d8973f 0x142430c8419088d)) (q (w 0x40c3b04ba3927a 0x4b4093876e8207 0x14642ab887e824f 0x15d43ec88968ec3) (w 0x39c066487f8aaa 0x13142638764974b 0x2db44334765897a 0x2e9e2c985b496db))) (q (q (w 0x156c5a7897706e2 0x2d3a1b8c4590cbe 0x27f40a04ba98ab6 0x2eb603585531757) (w 0x1e3c57a838b0f11 0x2ec65d6852d175f 0x2ea41878b6312ed 0xf3446d4b638ab6)) (q (w 0x2ec65d887669753 0xc44528827f06e5 0x171c2a98bae9767 0x2ec65d886f6976b) (w 0x1d725dacbb50ecd 0x3d40c0475d893e 0x2940cb4bb7811e 0x14642ab88c89773))))) (q (q (q (q (w 0x65c21380be9777 0x7dc5c94bbd814a 0x2efe1b985d90476 0x2174053849f0b15) (w 0xc444bb8b910b82 0x4243998345177e 0x8b22c5c47901fa 0x26b429e485d84ae)) (q (w 0x2d6422c88bc935b 0x2e6c34d4bbf83e2 0x2e0453e878e9783 0x2f04284843b117a) (w 0x7c43c68797098a 0x74c48d4287850e 0xa1c5d84bc18a32 0x22f45a68b38850f))) (q (q (w 0x7c45df8b590f12 0x2d3607e813a917b 0x2e5423f48bd917a 0xe6445e861d105e) (w 0x1e3c28c87cb039a 0xe6423f48bd83e2 0x18743c7882f0f96 0x22f4399810916ba)) (q (w 0x52143c2871762 0xbdc32447cb8776 0x157414348bd85ea 0x214c1c342879762) (w 0xa1c3c048538af6 0x187409d42878dee 0x43c3c1832b1336 0x2e56087813a96bb)))) (q (q (q (w 0x2d743cb82130f1d 0x25dc5184213850e 0x2c742c885930eae 0x146459883910522) (w 0x1d5e296878f15ea 0x39c3b742138426 0xac410982d89463 0x39c4914213850e)) (q (w 0xa1e08788be81cf 0x2c7630e8923898a 0x1bda57dc55d15f5 0x2d444d642138426) (w 0x2cc62dc8b32935b 0x29fa24ec49f0939 0x16d4096847107ba 0x164c5ac85bf1126))) (q (q (w 0x294418c82f904f6 0x7c42ae8b4f00ee 0x16f451c86b480ef 0x20bc427894b0b72) (w 0x172c52684748633 0x169c41d43dd8b76 0x5c1bd46b5934e 0x252e1ca8391002a)) (q (w 0x293400b837f08e9 0x29424d3c0150022 0x7c45cd4a3983ee 0xde423d4a4d8aba) (w 0xb745a9878e86f3 0x1de03b82dc94a3 0x84c06c847914a2 0x1e0c07787330f02)))))) (q (q (q (q (q (w 0x10ec3eb878e94a3 0x1314526869b0a12 0x29443c6878105ba 0x84c06c847900ee) (w 0x1e0c07787330f02 0x15e086805680ef 0x1ccc0d6858b027d 0x1cca269c06b09a6)) (q (w 0x162e084858b035a 0x11f23ebc69b0cd1 0xdc43c484d30b16 0x20bc36186250ece) (w 0x14b41638bb50d72 0x2d8c21e878886e3 0x4240868733128a 0x142430c847d01fa))) (q (q (w 0x1e4c06e8507127a 0x14b41b187650f0a 0x176451c831889a7 0x1d9426987170622) (w 0x20bc34f83710f1a 0xb1c5da86b90d82 0x14b43c0807706c6 0x118c46e40778426)) (q (w 0x43c4e642138b96 0xdc651686b88633 0xb5e03b82b105ad 0xac416b875705b1) (w 0x11941be407780ee 0x134e17988c085af 0xb822c5c61d027d 0x26241ea4757864a)))) (q (q (q (w 0x26262e489ac8ecb 0x238c179888f0f01 0x2db459085d90f06 0x14f418f858f0b92) (w 0xc6a03bc0770f2e 0x67458d42e785ce 0x142430c89ee911f 0x1dc37b49ad927a)) (q (w 0x13144188b7e93df 0x27c05c4a2d8656 0xdfc1bd846e9473 0x115400a8011002e) (w 0x71428b865307f2 0x2e4411641c58942 0x17342be8b6e949b 0x1d9a528c5d90bba))) (q (q (w 0x1b243c082710596 0x1ccc0db86db119e 0x22bc4f781c5034e 0x27bc3cb878d038a) (w 0x16f42e68a4c8d93 0x233e2ee85d90b06 0xefa526c46308dd 0x15543ec4a7f885a)) (q (w 0x113c2d947d98aea 0x13dc0cb4b338dda 0x13de0518bbd031e 0x146c18d82e50f61) (w 0xc6e231886b1642 0x1ac6433830b0d61 0x1a9e08986a716e5 0xc2c35382cd0efd))))) (q (q (q (q (w 0x16bc1ae8b768d4f 0x14642aa8b750966 0x1a9c40c88130aea 0x2c4a1aec7970616) (w 0xbfc580822d09da 0xd34575830b061e 0x23d2259ca6310ce 0x225c40946a7821e)) (q (w 0x12ce25987970616 0x2823d8c8310f8d 0xc6c27c40a1808e 0x165c2ec8b5f0a7a) (w 0x11d218dc5c9122a 0x4400a837f01f6 0x13e62c0894b002e 0x24560cf831114a1))) (q (q (w 0x29f457285cb1295 0x2d4600b80fa95cb 0x2d420dcc1b90389 0x11544d38b518022) (w 0x197c28b865307f2 0x145e0dc831106de 0x11d25a9c5bb08dd 0x2cba54ac529152a)) (q (w 0xbfe17f89770516 0x2582597c14908e1 0x21ac3cb4b5d89b2 0x2db627a8b1296c7) (w 0x9c42d9844f0dcd 0x6b452846e784ce 0x5400880170e76 0x27dc54284748e77)))) (q (q (q (w 0x204a4fbc8990b76 0xb6c07984a10afe 0xa9c01a4a518562 0x2e4c534867a806b) (w 0x20641cf82db07aa 0x16b412a82570aaa 0x252c22685990b66 0x2acc38884750706)) (q (w 0x95e2dd8a990fe2 0x188440c83831599 0xab40a08a8b1302 0x154c035825701b2) (w 0x21cc38887f1134a 0x172c2ba886b104a 0x2a6455988970616 0x291a12bca7d0b76))) (q (q (w 0xd34575462192ee 0x1b54057822c948f 0x15d42dc85cd039a 0x15ec4d340af8ac6) (w 0x143a0e6c3f91092 0x5e45a849a788aa 0x298c433857f09b2 0x3c07488b282f3)) (q (w 0x1e1c231867702c6 0x8ac0198a63164e 0x7320b1c825134a 0x204a0e6c4a101e6) (w 0x165c409416382c6 0x269413d8163164a 0x118c5974163904a 0x136624f81a70a02))))))) (q (q (q (q (q (q (w 0x97c21c80a10785 0x2c9c2f88b29037a 0x11341fe83f509c6 0x204c41289a50b32) (w 0x9ec2cc85b50aba 0x20942268479134a 0x2863c7803305a2 0xa4c11d83050379)) (q (w 0x10b459284a504f6 0x197c42184490866 0x2a42050c0a1093e 0x2bc57241bd8062) (w 0x128c1c340af94fa 0xf0e1bf846e8477 0x19dc5598b0f05cd 0xb9e250886708c6))) (q (q (w 0x18260f0839f0c11 0x1a3c41e8ab3171d 0x194c28781b10852 0x15220d8c4e30942) (w 0x7e62cf81f90776 0x6f21ddc3991541 0x17742ec857b0b76 0x113427245178a2e)) (q (w 0x252c27c886889cb 0x167e00a837e89f3 0x2e9449585bb170a 0x13e64a584f908de) (w 0x18742a3882f0775 0x43c485813f03ba 0x19de41289a48777 0x1ee2347c5510c11)))) (q (q (q (w 0x13d45c6483d8d62 0x21a653187911482 0x22ce3c384ed1481 0x1ec43a189b915d6) (w 0x1e3c5cc85c70d72 0x1e1a485ca630fd2 0x129c1a883f916c2 0x1e943c782c510f2)) (q (w 0x11e4531883d1216 0x23941ae874a8f0f 0x4fa1aec4790966 0x268a259c06b021e) (w 0x12e4285483d917a 0xda2495c4411217 0x20f419389a384d2 0x26e61928ada907b))) (q (q (w 0x189416784b30e0d 0x2e643bb85c70d86 0x285a196c78f065a 0x19dc1708247117a) (w 0x142430c843d0cfe 0x213c34f89fb127a 0x1ee42e386b90d82 0xcc2628727065a)) (q (w 0x1ddc3c788131732 0x200440687d10fd2 0x1194540432d8f0e 0x11f2259c471029e) (w 0x21dc4364787821e 0x128c4d884b290db 0x47c08c837a8967 0x26c425184b308ee))))) (q (q (q (q (w 0x1ee43588812823f 0xce408988548967 0x23d45d18a9e8227 0x1b04312882f0d3e) (w 0x43c26286c30d72 0x248c103858a90ab 0x43c42a85c70606 0x1f4440682cf0e0e)) (q (w 0x1c9c4dd84c50eee 0x1ee4259878f0066 0x81e400832d078e 0x17245758b6d06a5) (w 0x1e625180788607 0x14cc12884210619 0x4542f482b511b6 0x45626289cd0656))) (q (q (w 0x111c43182f704dd 0xc0c459430d940e 0x1d0c3d88abc86a7 0x165c47187a506a6) (w 0x21e4433867705e6 0x81c531878f0843 0x20bc4278114888f 0x81446a44b39062)) (q (w 0x1fec25986b90b8e 0xc32102c4c50656 0x1a7c284893d0c32 0x27ec36186c106ae) (w 0x2e6a186c4c5109e 0x171c2a5874f03ee 0x151a2c5c247061a 0x7dc2df812d113e)))) (q (q (q (w 0x1d3c17c8b910b26 0x162c35c85c70a96 0xb1438380ef0e86 0x1c9c3e8880d0cee) (w 0x8143d282970066 0x204c3c783c70eee 0x4b6103832d088e 0x2002102c32f1345)) (q (w 0xc2c3b3412d825a 0x4b4103c76b112e 0x111e1858796865b 0x162e437886b112e) (w 0x16cc3c4884b0509 0x2a5414585610706 0xc2c18787d91716 0x16ec2dc88970aea))) (q (q (w 0x1b7a142ca7d0b9a 0x16b4140856113b2 0x19dc284843b0b66 0x178c2c382850f06) (w 0x213c2c584c50aea 0x1b0434f86790d72 0xbfc58042858b8e 0x16e43e642ff8616)) (q (w 0x4442ba8a7d112e 0x4b419682850a96 0x260415684748223 0x99c1388b32850b) (w 0x1fc42cc8553142e 0x19dc142838b1296 0x21ac2ba88730f2e 0xbcc53e85cb0b76)))))) (q (q (q (q (q (w 0x19a42d9432d912e 0x285c36082670d3e 0x2dec0ed458b8b8e 0x252c2cc858b0a96) (w 0x1d9c33b82850716 0x172c2dd85b90aea 0x131444b82f314fa 0x161c2c545ad865a)) (q (w 0x171c35c884f0bc6 0x1f643c8854f0b17 0x131444b82f30aea 0x162a2d6c5ad065a) (w 0x16445bd458b898a 0x162c2a581db0cee 0x16b4142838b1296 0x16ec2e582f3065a))) (q (q (w 0x15d453e88970b72 0x1e32088c12d0222 0xcb6088812d02d2 0xdaa140c2810459) (w 0x171c36183570dce 0x252c3f385990aa6 0x1e3446c82850716 0x15d453e85bb0b96)) (q (w 0xcb43db8775025a 0x4b444b82f30222 0x4b63f08b368223 0xda2196cb530bb1) (w 0xa2c5ca171572 0x5c2001cba91322 0x189406e8141003a 0x19f425d401d8c52)))) (q (q (q (w 0x17e02f89908977 0x1ae42d6c84f140d 0x207a334c6c10d3e 0x1064346467d93f2) (w 0x1a362628509140e 0x1a6c417884f1575 0xdaa346c4c50d1a 0x209a373c2f704da)) (q (w 0x94c2f147cd898a 0x1f462fa866a84a7 0x141a3ecc1c71515 0x4423f0c4bf096e) (w 0x1ac41ae484b8a06 0x2156167878e86bb 0x21a2439c7b110dd 0x68c11048699312))) (q (q (w 0x1e5c3768677010a 0x209c439874310d2 0x215435c884b088a 0x1b0434f85090876) (w 0xb4439948698b8e 0x1e245c38a4090f3 0x159c52283ec9167 0x22cc25183ed8112)) (q (w 0x22ce35c882f14c6 0x22cc46ac2d10f2d 0x212c434887310f2 0x142421d88550d72) (w 0x21a62e386c10d3e 0x1b7c07685d71635 0x1b4c44587370e36 0xb4e10082d281db))))) (q (q (q (q (w 0x196c2f482511179 0x19fc169832b0fc6 0x212c22280ed0c32 0x27e442a81370de6) (w 0x19a408986b9109e 0x1a7c284843b127a 0xfb2076c5c70d82 0x3b425987b31102)) (q (w 0x20bc42585090876 0x21a442a86c10d3e 0x228a076c5c70d72 0xfb642582d38402) (w 0x92c45e40ed81da 0x19a6165879e8baf 0x1ec4089835d10dd 0xb440b287828227))) (q (q (w 0x142421d85630aea 0x3b442586c10d3e 0x2942d046d38b8e 0x68c04286cb0442) (w 0x1e5c1498afb0b62 0xb4443587330db6 0x1b4c2e385630aea 0x142421d84450226)) (q (w 0x1b0434f86b91096 0x2161f680ed0b8e 0x128c044856507dd 0x4543f841138716) (w 0x10ec08986d310d6 0x1b0c305884b0a12 0x1a7c35c884f105e 0x21407685c70d82)))) (q (q (q (w 0x10ec0898668822b 0x1b0434f884b0a12 0x45404280ed0b8e 0x16bc2148ae4810b) (w 0x15d42b1829102ca 0x21e41a9878e81db 0x131442588d514c6 0x171a08ac085098e)) (q (w 0xb445b1416594f2 0x214262884b022a 0x4562df88de810b 0x88628483cd0901) (w 0xa463de82cd0f25 0xd4e49584d10441 0x120420c84b71289 0xfb62848507127a))) (q (q (w 0xfb426884431215 0x17e4308835300de 0x1be00f80db0bf6 0xa44037812d10cd) (w 0x80409d813f0076 0x1a7c08782b10012 0x1b043058625105e 0x2c7c2e386c30d72)) (q (w 0xa462ef80851096 0x298c52083030ec5 0x171c35c87b10de2 0xc0e04286f70522) (w 0x183c0b680b1142d 0x142428382210016 0x20bc1588009146e 0x171c360869f0d72)))))))))) (q (q (q (q (w 0x21ac40640b1803e 0x212c100806f0443 0x1b0434f86b9105e 0x171c3618625027e) (w 0x1ccc456871287db 0x13465af87168853 0x2c4c26880330031 0x241f684290b92)) (q (w 0xec05884bd0f62 0x4ec09f86b90c16 0x43c2e386c30c4a 0x80414882b10606) (w 0xb3437b40199096 0x2c604286fb1096 0x264c13b831f06e5 0xc440cf817f02ae))) (q (q (w 0x207c3e1806f0e5a 0xec23e84c511ca 0x1a7c09d813f01b2 0x1b043058625105e) (w 0x43c2e386c30d72 0x212c10084790162 0x2c600c82b10012 0x9de2e382870d71)) (q (w 0x11ec2998afb0e11 0x1314195865b0bd2 0x20bc00c884b0e22 0x2c42e386b9109e) (w 0x22344094287810a 0xa46417875f0fe2 0x151c32384031041 0x2064002855d0c6a)))) (q (q (q (w 0x2a840ee83990522 0x1e5c0058317114a 0x12f426184bf0426 0x7c037847d0e5a) (w 0x36440f874b0076 0x43c09d8319027e 0x20bc3d8869f050e 0x1ae4360860b0c4a)) (q (w 0x6405885c70d86 0x212c10082b10012 0x15941c583e8800b 0x1be4161884a8033) (w 0x1be04286f7000a 0x1e3a058c46d111d 0x3b63c1884b01da 0x1714109c0110b3d))) (q (w 0x8b418d82e509da 0x22842f68b610b2e 0x146c3f1892f063e 0x219c4358b2105e6) (w 0x27bc281847914c6 0x1e042e48363010a 0x143c0ed000a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2096663432381115034331315069574377886685923150332495634457),(2,1139467886839652407),(3,1400689310483095607),(4,1491011),(5,2435096330065307287556),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,8449545644995675234440),(14,15975150599754777567237),(19,7674638256168252850309),(20,999919528296767638),(22,108313439338637),(24,14497235077),(25,16980025501),(26,59244338845609597581983877),(29,11437373169105750794247),(38,8560329705973257265287),(43,1261055727171215367),(45,89464347903039054343880711),(47,1261030437598470149),(54,13909313428480787251208),(55,1139467886839652376),(59,9335092931777203462169),(60,8560226109437932413063),(66,1139494825344376919),(78,1040457422433755271),(80,626466576952087636818537726039),(83,69823804974946434722029711),(84,15101255813),(86,113260906021007),(87,16980418729),(88,76472564864858080020766865),(102,14496727187),(106,125907840344228),(112,125908175888532),(114,968373436358566035),(115,846764701547470995),(118,1139509668281507904),(119,572004985794191385),(129,423386195406520339),(136,139103254675543),(137,1031438677367398553),(138,9335097462318826102985),(139,212945636025492529259076435972),(143,905311496703254676),(145,9297848146915528572982),(147,824257698526847108),(150,139100905013276),(177,76472970819346084859814014),(178,2891880),(180,139103590424757),(186,569519521424225367597751271558),(188,5172640914601359934596194862637208),(190,8080394567646874599564),(195,10551960982613777358867),(196,13909313446075121041416),(216,77077322967616467852689561),(220,139103321989273),(222,1026939476390805704),(225,1148545462221480112),(226,139103321718937),(228,160531650748420),(229,8560068465856640852101),(230,76472970819346086134980761),(231,125907571744921),(237,126457260343401),(242,13208337187765825708079),(244,886453928013460628651850924038),(245,10847144907794660253702),(249,8560329705974398263431),(252,1040455772629491847),(258,1441221704109383721),(259,1139536611080929320),(260,16845930644),(261,8412530502476195242009),(265,981900731069595794),(267,900803498021822473),(268,89464348038143194538647559),(272,17114833003),(273,3910984495092619116572),(276,8781695134059420057773),(278,12483674284),(282,1148539963723473053),(283,6383334645262242160775),(285,115462479880345),(286,8707894651363545030829),(287,1071984268623061157),(288,67101249760377172994998420),(293,1720444882952527919),(295,83567179120664),(297,115465919361872275654164543),(299,76473007712820487510802519),(305,127007486189734),(311,1441187618913361937),(314,32038895664264827462058000),(315,468426044131958809),(316,102266461036689),(318,106115355779217),(320,102266461061265),(321,584377824726712307332129824964),(322,76473265985267862752174261),(323,9408978987260622676055),(324,14647012062339038109700),(325,12953534641),(336,1148542163887808659),(361,11342651446),(363,116011832492164),(367,1396149423549374502),(368,14905446628855839596585),(371,77078356066364232488550553),(374,140204712517791),(375,1777731),(376,626467786025373107750727573661),(380,1044962122311065775),(381,9408915964909359440053),(382,106115557081245),(383,76473265935727167876374717),(384,103915996954781),(386,139100905914525),(388,106115557138460),(390,562209112598820198073757271263620689674269),(393,1148538315596882077),(401,2150098845719631791801134055735300),(406,139102718034108),(410,1720444882952609823),(414,106115691372716),(415,106115691282591),(416,140200686117036),(421,14429659284),(423,105015642783903),(424,140200551833772),(425,539065762171427619481254119213453312966665),(427,3547457),(428,4899495977),(430,9334921765300858445879),(431,1144019871287656606),(432,1035950524204638342),(440,1697926882869567510),(442,9408654724793481027741),(444,188022797295683),(445,108311694327940),(446,109411205955716),(447,116008275722372),(448,124804368744580),(450,178125984538628),(451,118761350340809),(455,8560320698774204096645),(459,1026932878649892996),(461,1540300897388191817),(464,99135754523020228232028167),(466,1540287703248461831),(467,8523409190730717511876),(468,12027736550504854511622),(477,589329584920166268654061821960),(479,963883583378350214),(480,1035941177416278150),(481,972885281450541188),(482,1035945575865442438),(493,84628017435285879810891796),(494,76473819383084275925057684),(496,1396172513025007638),(504,1148548761964372158),(505,15053020595190753755202),(507,112709740839044),(508,139102919524552),(509,113809252466820),(511,120406322233476),(512,65591494578022825948487814),(515,99135754550044025355288644),(518,1130525566757953671),(520,68916520251368112685056157),(521,1067447680156934276),(525,2251609936497483573855380341899308),(526,108312969494662),(528,77078356079866784294559809),(539,131401304367238),(547,1144053406526578814),(548,1013428677307343007),(552,1135030815786934473),(564,999917878961954963),(577,12617996332615760011295),(590,125909182521492),(594,1013420430365892761),(600,14429888665),(601,124826276785102181957640247),(605,32039965719552235623956508),(612,119688342092277903713206338),(613,1585320400517718047),(615,1720444884026613847),(617,11806988191442736226369),(618,2555846082063747991168796903096350),(620,628941550262538242997737496729),(621,68917073725758914803892383),(626,123709555335327),(635,345764107516461582118808967110381446242440),(636,76473007681314534123274392),(637,1144037465621446814),(639,14496997523),(651,76472970819351583693217972),(654,125907571515539),(667,154485075001366),(670,140204712976574),(694,1040433780048076967),(695,77077544414117043620905126),(696,972892981387763859),(697,71335183677961894102401192),(703,1148557008301654164),(706,8449626711987856973988),(709,1000352270494106865914163363869),(710,1648386740299874350),(718,77077581330138582339649705),(726,1860180168674123855),(731,1139538263033880752),(747,8195039304452594787686918367092765),(757,9408965503956914069638),(761,1148548762098712766),(762,1751936540138848260),(763,11437553313091718209561),(764,1769950938648330244),(765,1787965337157812228),(766,869298093920936096),(767,1751958533056086060),(768,1823994134176776196),(769,1842008532686258180),(770,7748447747163028619411),(771,4685909891719199383574),(772,31435871731112846156963865),(773,3547447),(774,227052842434582),(775,178283314408939000453610389508),(777,140202833731774),(778,3547409),(779,3252501),(780,1585336894333083677),(781,1148539963723727025),(783,3449113),(784,16980123822),(785,3514649),(786,3547417),(787,3350811),(788,3547421),(789,1040457421158785193),(790,3547423),(791,125356607971392),(793,3350821),(795,3252519),(798,1139534413400580244),(799,3547433),(800,1769972931565568044),(801,14352044320389790793794),(802,1783483730447679532),(803,14499618272979467206722),(804,1819512527466643500),(805,1652879341253935148),(807,12130544221903226470881691335905116169),(808,1139534415481462938),(809,123709555335328),(810,1441221704109490207),(811,262471399174585426130516852764),(813,207262103035942),(814,127008761307337),(815,15101141152),(819,8781695141208258961583),(822,3318085),(824,3252551),(825,9298064320797154025604),(826,11806488200064943972400),(827,16980025518),(828,3514697),(830,210023767433310),(831,14942340130748496445506),(832,14610298737421724516418),(833,80273342496875),(834,756685010740740136),(835,125354124558468),(836,1396185707433091110),(837,207264250781766),(838,69825498636367),(839,3800421132487614603289),(840,3514711),(841,15369691337),(842,125908242997412),(843,1148548761762881695),(844,900800198816596040),(846,981902380337037398),(847,3514721),(848,864771401797632064),(850,3383655),(851,10330568524684251570193),(852,67103352950441143683924100),(853,138548264091780),(855,1143994578694602878),(856,17114833089),(857,1035941177416278183),(858,9335124485015967522982),(859,963850593599782998),(861,3448936),(862,1441187618913329169),(863,2433128),(866,981897982156128310),(867,1035908187637710950),(868,9372085527155850346583),(872,9335115478367810846884),(874,12483698857),(875,1139538264174731440),(880,70126220906302428560302276),(883,1441187617906696221),(889,548888),(894,125909182521480),(895,684627416702812184),(902,981897982155882520),(910,9335178488075764588690),(911,1040455222470844551),(919,180335008161859),(925,626465669999464011813776490526),(934,123708548219014),(935,126459139391593),(936,14942159953224739758086),(937,1139536612424065172),(938,1008886589873487968),(939,122106193731489567728869417),(940,139101979844796),(941,12102005421855090458632),(942,123708548317329),(943,12618036865012607426579),(944,139103724937417),(946,99139665507500474692583432),(951,98965845491844),(963,1540282755446136857),(973,70126147096801536703266948),(974,125357748715625),(983,1013428677173092512),(984,1860034479222349855),(991,981897982156210240),(995,1396163717603188767),(997,1040451374381850759),(998,15237582618668124790857),(999,238048428613654),(1000,1463706163987136516),(1001,210560637919254),(1003,226513421869150),(1004,129757876101157),(1005,1071984270032773325),(1007,1148541615004549255),(1008,1585320401255981085),(1009,57178967228476),(1021,572008834085142576),(1031,15301853280),(1038,13909417045358889328681),(1042,16980025517),(1043,1860043277261791305),(1044,1720444882952577055),(1045,3579060201952221798408),(1046,12618009843414641926169),(1047,3383639),(1048,3383607),(1049,2547993),(1050,154485544902678),(1051,1720444883153903647),(1052,1013428127551529110),(1053,1071984270166614182),(1054,122113314174702019078856733),(1055,1139536612960837796),(1056,65892360838755939798630540),(1057,15101313225),(1058,423386195406536712),(1059,16846094484),(1060,139104060375188),(1061,139099495997527),(1062,17114833132),(1063,3383679),(1064,689133764974657566),(1065,139102718107849),(1067,69824827285535),(1068,118210654806169),(1069,972892981723308165),(1070,105015844151468),(1071,1941684),(1072,1134995623226376222),(1073,262470492037476332793191841836),(1074,1139540459775164573),(1075,17114833084),(1077,17114833125),(1078,140204712566848),(1080,17114136616),(1082,123709488136340),(1083,140204712665269),(1084,92919337000990),(1085,9298285031266909667358),(1086,1139536614974365892),(1087,1139537714687148200),(1089,125907236135081),(1090,99510097608728),(1091,1540282755445891091),(1092,8191327264457543114887),(1093,1720444882952658999),(1094,8449514112650317209748),(1095,9334836215053907296401),(1096,57429843203460139597349006),(1097,15235317908),(1098,109413554888838),(1099,16980418748),(1100,139104999710901),(1101,16980590653),(1102,14497276052),(1103,945866436022542470),(1106,1396163716931960851),(1107,1396185707164459030),(1108,160531986292740),(1109,274853518764904977228000968708),(1111,810736453881167936),(1112,2629736),(1114,1035947774888738918),(1115,1139532766213980314),(1116,9408852906269245431961),(1117,1044961022799356068),(1118,14905446628856040898589),(1119,227055460081686),(1120,11806988191442735210556),(1121,1396185707835744294),(1122,571992890830938150),(1123,5152286701149998147341654684778638),(1124,1044961022799585444),(1125,1017933926403367090),(1126,3449175),(1127,76473081517815030156091542),(1128,1441221704109391903),(1129,140204713033950),(1131,5829855722268025618455),(1132,139100905971886),(1133,1540300898059345990),(1134,9224371956382669463709),(1136,1441221704109449264),(1138,1144031963700273247),(1139,1540300897387995167),(1140,1044961022799618244),(1141,130857454665901),(1142,140204578291884),(1143,1071984268556165296),(1144,153941761531912),(1145,549700692145356836058130727057),(1146,1261030437330010129),(1147,1017933926738911410),(1148,1071986469256175665),(1149,106115019227160),(1150,1044961022798503973),(1151,99135754459968184181399577),(1152,1139538264443338916),(1153,1860056469454905382),(1154,756683907134595081),(1155,1044962122311000230),(1156,93695551328666361425813529),(1158,15101255876),(1159,1261038134985170951),(1160,2398355975300804935697),(1161,1261055726500126728),(1162,139101174227101),(1163,1261048029516038149),(1164,7969961829224622252167),(1165,1044961022799282309),(1166,1261048030589820950),(1167,9408965508355497320607),(1168,1265541734411264025),(1169,15237582615368918556697),(1170,62870636653085369849487502),(1171,7674624745369370738828),(1172,67102504256071074493677710),(1173,1585320400316342301),(1174,14094467093),(1175,137454121574547),(1176,100615985537171),(1177,1720444882482896927),(1178,8080520668986331078804),(1179,122060287959190),(1180,124258908332187),(1181,7674633752569565028488),(1182,193520556818509),(1183,8302007728900404797638),(1184,972895730301067411),(1185,519972560299795235629690440237428496515116),(1186,17614157431096058850378155918396276740),(1187,1148557007630278815),(1188,1013428677844263072),(1189,125908712800453),(1190,1144052858179797087),(1191,71937838568131166416920721),(1192,3088727),(1193,123709958054038),(1194,126457259827241),(1195,139105000005820),(1196,1044962122310688903),(1197,628941550262556261794629034137),(1198,123709958062287),(1199,140203706310846),(1200,140204511650014),(1201,1071982620496699568),(1202,8302021240249378193558),(1203,2435096331165020241924),(1204,127008962560166),(1205,99135754568056224505733137),(1206,77078356093365488548495390),(1207,140203236270257),(1208,8301940151263675326612),(1209,8523409190730717511816),(1210,1044961022799618249),(1211,139101174472878),(1212,1071984270167023814),(1213,8523409190730717003911),(1214,1474686),(1215,1130533264211607716),(1217,140202632118431),(1218,140202833805519),(1219,129757941997617),(1221,125908511432852),(1222,7047444454062500708488),(1223,1720444883154198590),(1226,252559716987521837668862312452),(1227,262463237744553761983627837444),(1228,1139531116677685405),(1229,1860034479021023257),(1230,1396149973036507155),(1231,1135017066924613713),(1232,1261038134314082312),(1234,139100369043628),(1235,123709958062285),(1236,1148555359436914878),(1237,1648378493358686257),(1238,8032705751221024315005589015511069),(1239,118761350144157),(1240,13490135173),(1241,1720444883154100286),(1242,62870636594536924620849285),(1243,1589840494832894014),(1244,1441221704109482013),(1246,125356472795190),(1247,99135754491495030974652441),(1248,869283249304879120),(1249,227057674731582),(1250,963883583378350217),(1251,210015244132399),(1252,58035376132517817715196052),(1253,10920940888539839766533),(1254,1540300898059345942),(1255,127008492937417),(1256,14429618245),(1257,9335052399378812026910),(1258,127008023060630),(1259,1135006621900095622),(1261,3088713),(1262,33551602663459632861003820),(1263,1612345848115683335),(1264,13209454081026391023695),(1265,207259619737620),(1266,207259619737608),(1267,1135029716073299998),(1268,1148545463832150192),(1269,140203236565158),(1270,7084351460706658451520),(1271,1139537711398584407),(1272,8523395679382683246727),(1273,14430052500),(1274,1139514071965794452),(1275,76473155142657889380139156),(1277,1720444882952659003),(1278,2302056),(1279,140203236507838),(1280,3375208),(1281,1148544913740849353),(1282,14430011540),(1284,1396220894757969961),(1285,99135754568056224505602065),(1286,1148545463832068262),(1287,8523251546600273993878),(1288,1148557008100057269),(1289,122060220711062),(1290,118210654806173),(1291,57178967212080),(1292,7932955736241568268447),(1293,972895730300346391),(1294,1396146123605008409),(1295,945866434814353541),(1296,812173298511150850569280888840),(1297,8043748802220925706372),(1298,10921224649951181709317),(1299,10920936392637465042952),(1300,1860034478551121945),(1301,118210990350469),(1302,1022608598670229528097451417655),(1303,140202632290476),(1304,810734254589788292),(1305,16980082861),(1306,89464348038150891455676424),(1307,1540282755446136851),(1308,62870046294216368882516103),(1309,1950128462002315286),(1310,118211594526921),(1311,14430085321),(1313,1144052854421200991),(1315,140201625657503),(1316,12101951378659562012680),(1317,38387195238940657437827097),(1318,14698610884),(1319,1396185707835744278),(1320,626466576952020076776746106935),(1321,122408425186410819356295234),(1322,999917328870326343),(1323,999917328869679127),(1324,8523368657784918950023),(1325,1697904892972556313),(1326,89464347903039054343864345),(1327,70126220951332925597876358),(1328,7564011834922329342097),(1329,17114833101),(1330,7674633752569565028492),(1331,972895731106570390),(1333,7895918079571503816727),(1334,106397573658627413702680644),(1335,1396151622303997977),(1336,1067478469435760772),(1337,1396172513696210991),(1338,1612345848116158543),(1339,62870046285209169761992837),(1341,1585320401457192977),(1342,16980590821),(1343,1004420378071195782),(1345,4685941425712683999273),(1346,1049447026616762533),(1347,14698446996),(1348,1044961022799421613),(1349,129757876101284),(1350,1261030437329993745),(1351,6752265023136403062824),(1353,1035941177416278159),(1354,584376917884746612275324223656),(1355,58337718276893112024162344),(1356,125909182595273),(1357,15101255828),(1358,227054990180374),(1360,1540278906014588953),(1361,2545947935142031040518),(1362,106397573658627413568462856),(1363,1126026915805282482),(1364,99135754491495030840434713),(1365,15089828501747556081668),(1366,262474118076930293647676858374),(1367,1441187619047546897),(1368,140202632265903),(1369,123709152469145),(1370,14905541226988472623148),(1371,58491711424076173674999541803715338260),(1375,123709957595281),(1376,93695846661227923003334678),(1377,106113073659928),(1378,8560329705973257527431),(1379,138550613057590),(1380,1044948926493753519),(1381,9408884439714182586569),(1383,138550612246552),(1384,8449581677641186459844),(1385,59847953106111429574983815),(1386,58337386136381010359820311),(1387,140203236565190),(1388,1139536613296603300),(1390,139104060186781),(1391,139104999710877),(1392,1031443076018151572),(1393,16911876120),(1395,129757876101316),(1396,1148548761964232863),(1397,140201625632927),(1398,9408979025751919280321),(1399,98967187603558),(1400,999917878962176135),(1401,9408974510595741392935),(1402,13154812006),(1403,1134994527540666500),(1404,123709555318944),(1406,123709555343455),(1407,1139541011276013700),(1408,119860593524916),(1409,1261048029516054545),(1410,1013430327178428571),(1411,138553096519884),(1412,1148544911861424294),(1413,8191322758109539254407),(1414,1044961022799356073),(1416,981897982156013608),(1418,140200551743647),(1419,7416428880081804624008),(1420,783720903834050715),(1422,10367642179909596930073),(1425,59848285192545700758487175),(1428,123709957988512),(1429,869299194305134752),(1430,123708950970527),(1432,115461677083684206663426110),(1434,4685909891719199383577),(1436,123709085351952),(1437,140204713132254),(1438,1139537714687156393),(1439,1139536614974202025),(1440,9335183032362355490985),(1441,1062975419631083653),(1442,170435509936150),(1443,6752310067929776644246),(1444,8560226109437797523465),(1445,70125372315538792245166215),(1446,153941761531924),(1447,1139538264577245367),(1450,720662261975318589),(1451,8560329705972452130982),(1452,70126220757663846895968406),(1453,99135754568056224639754248),(1454,1148555359436939483),(1457,139103590318206),(1458,7416379340485500854417),(1459,8781713156155114905769),(1460,9334921800490532847776),(1461,1139536613296578748),(1464,981897982156275784),(1466,1139536612759666865),(1468,129757942767783),(1470,139104060399804),(1472,9335183032362355581100),(1473,67102135271650004401569934),(1476,2576128490155799620174094575067180),(1480,8523220018653901873302),(1481,1130507972356915350),(1482,1261055728110739476),(1483,139104060465340),(1486,126459139653737),(1487,124809201172684),(1488,16980402364),(1491,1044962121103048879),(1493,57176282529800),(1494,40134926082068),(1495,12080431176),(1497,1139516821348810909),(1499,846764701413154949),(1500,67103020796430335752716433),(1501,127008962584740),(1504,1044962122512277637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696219,get4 s2696219 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696219 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3433f824b0b15 0x213c36183570fc2 0x24f435c882f06f2 0x1a342e386c10d3e) (w 0x217c5b382f08523 0x195c26785870f1e 0x10ec2b382910e2e 0x1a343c085070a12)) (q (w 0x1e240778733109e 0x1b0434f893d104e 0x171c35c882f06f2 0x212c143867d0f2e) (w 0x171c35c884f000a 0x27bc3c8806f01da 0x144e94085810a 0x21426384c5097a))) (q (q (w 0xa1e1668798810b 0x21ac21042e58586 0x21417282f194c6 0x212a172c84b000a) (w 0xc0e0428005050e 0xc3642582c30109 0x22343d243038606 0x1e7c38c80f7062e)) (q (w 0x143d688270522 0x171c35c884f0cfa 0x212c04282e50606 0xc0e042884b0586) (w 0x232218cc2c30f59 0xb9418c431b8aca 0x144258303098a 0x4244b642e5810a)))) (q (q (q (w 0x171c35c882f08fa 0x143d3808500de 0xb34425410985ca 0xc1484303810a) (w 0x1b0c312868d0fc2 0x24f428486b9105e 0xe2e386c10d3e 0x21400180330e31)) (q (w 0x1eb418187990f52 0xe03780050212 0x1314263896d0f59 0x21400287a70006) (w 0x22001c30d05ca 0x212c04280030586 0x162ef897c8007 0x131425987d70225))) (q (q (w 0x1e043c787970f12 0xc2a680ed1096 0x236a037c0050dee 0x1b3428488cd0796) (w 0x2ebc516888b0d36 0x1e043cb8791098a 0x1407680030a96 0x292c3cb406f80de)) (q (w 0x1bc07680050f02 0x1bc09b80770f22 0x1be1008884800b 0x744380838b15b1) (w 0xb44383407785a2 0x15344258077010b 0xb343dc40778006 0xe2c16687b281db))))) (q (q (q (q (w 0x212c07681d1107e 0xa46001854d0213 0x181c40942e585e2 0x292c3f842f1821e) (w 0xbc40e8883f0716 0xa44001854d1096 0x1de00282e500ee 0x1e7c0e8838b107d)) (q (w 0x212c2a680770f4a 0x212a03bc0050006 0x422037c00500de 0x1a6c09f8509079e) (w 0xc26289230c3a 0xd743e14109821e 0x21b403782870212 0x1ae2037c0051096))) (q (q (w 0x226c1b341098f62 0xb4438442878cc2 0x2cf4042884a8523 0x1dc002884b0522) (w 0xa46435880a810b 0x43c14886071031 0xc7c4cd82868523 0x204a143c5c90a7a)) (q (w 0xa441438b35167a 0x2cf43d242879096 0x1bc04282870f4e 0x16002884b00ee) (w 0x20bc30685310901 0x5408a823a80df 0x29341f58425078a 0xe2c25180890226)))) (q (q (q (w 0x1eec2a687b280ef 0xb0c1638782810b 0x2e9a044c0051096 0x27ba089c67704f6) (w 0xb0c3c741158596 0xa1e002884b0477 0xa4640c854d0fe1 0xb2e3c8854d0f11)) (q (w 0xb96384854d0e01 0xafa178c2cb0005 0x49c10ac5c1042a 0x1bdc0778733069e) (w 0x2b64291886b0f2e 0xe2c03b8b431106 0xc2a5847905e2 0xa1c2ba8089000a))) (q (q (w 0x1442582c31096 0xb0c4258005022a 0x1ee2001c84b000a 0x44438380058372) (w 0x3642cc83dc80ef 0x2b54286813b0b6a 0x9fc36b85bb037a 0x1b1448488b48113)) (q (w 0x16d4226873b1622 0x2241b9831f04c2 0x226413f85cb0dae 0x18243d941158616) (w 0x4543b587990f76 0x182c312878f0cee 0x44403b85c70d86 0x18f203bc74f0006)))))) (q (q (q (q (q (w 0x3cc226859909a6 0x1b0c1ab82db039a 0x1d3c08883630b8e 0x1dc3c786770f1e) (w 0x172c564850080ef 0x226443b827f035a 0x1e3c33b87b9022b 0x11e4088865f1086)) (q (w 0xc400412780ee 0x1e41d785008373 0x69c3a6857f08c6 0x116424f80f31566) (w 0x136a03cc8430cbe 0x1e416d41bd89ca 0x49c1b1878f0372 0x6e203bc47900ee))) (q (q (w 0x12f43c34005800a 0x171c4a880799086 0x1d3c00287070f4a 0x49e0dc80770ad2) (w 0x1e941b188c514a1 0x140421a826503ba 0xd7c17985a30b52 0x18f4424857f08c6)) (q (w 0x11e40798ab3034e 0xb6c143c67706c6 0xd8c421865f093e 0x1dc2b481270f1e) (w 0x22bc0e240778372 0x49e37b81110006 0xbc639e86090e89 0x2a54181cb2d1295)))) (q (q (q (w 0xbc43c1830f035a 0x20bc4738127040e 0x16e42ee85c70d72 0x16ec54c81db0b96) (w 0x1dc5b185750baa 0x1bea093c7810222 0x1e643dd87b30c12 0x49c1858ab30ed6)) (q (w 0x16ec54c81db0bba 0x44403b85750baa 0xbc619587e2824f 0xc362ba85dd05e6) (w 0x1e0218cc38311fd 0x2a640ed8b63061a 0x1dc2ba85d50b76 0x23fa186c1270222))) (q (q (w 0x1e7c37c835d873e 0x19e417887690f4e 0xa141c185c70d82 0x49c18682571566) (w 0xbcc2dd8a9903b6 0x15d408885dd0baa 0xc3c6407780ee 0xdac3a88756824f)) (q (w 0x18941ab81410fc6 0x2122186c5c70d86 0x7143c785750292 0x113417f41498942) (w 0xc3c54a83911296 0x16ec2dc88970aea 0x1e0c17fca7d0b96 0x18bc1afc1110f1e))))) (q (q (q (q (w 0xe7c18c43c580ee 0x16ec3d986fb050a 0x225c53e82070616 0x1b0433c83c50aea) (w 0x1dc1af82c50b8e 0xbfc3c7420783b6 0xb0408882070f76 0x81e03b82070f76)) (q (w 0xcb42bd80f1072d 0xbfe17985dd0c7a 0x1b8a10bc1ab042d 0x2cb40d5836b04e2) (w 0xe0c4a5835d0e7a 0x29f42e5889705e6 0x8f611e8a948633 0x2cb418681a10e51))) (q (q (w 0x1fac3a2806b0742 0x252c18c87d5102a 0x1d9c37b823d0706 0x16e42dd85cb1266) (w 0x225c53e8b6305e6 0x213c33c878f0aea 0x1b0c35c86c106ae 0x76c08881490b8e)) (q (w 0xb143834149840e 0x1f420d0c0770292 0x17c09f8385021a 0xd744df84050e4e) (w 0xd641cf806b0ebe 0x1ae441786c30c4a 0x1fa42e386c10cf2 0xcc3bb81a11016)))) (q (q (q (w 0x16ca0d0c1db0292 0xd3c5c9859904aa 0x20943988a8f0cee 0x2cb410b83d4847b) (w 0x1c0438486f1073e 0x1ac1d0830c842f 0x1f5440a87eb0e52 0x113411e82170632)) (q (w 0x24cc1c183951296 0xbcc2dd85cb050a 0x15d444b8a7d04ae 0xd5c42786790342) (w 0x171c36186b90d82 0x81c0a48033058a 0x526088807703b6 0x15d41c585610505))) (q (q (w 0x127c22c83c50343 0x81e23c81110292 0x1d0a10bc49f10a5 0x1c1c40781bd01de) (w 0x81c3c782c5042e 0x52424f84590342 0xc23c80770222 0x526555866e80ef)) (q (w 0x68602f813f070a 0xc4a0dec0f10f35 0x11c1f2420788c6 0x3b43c7423d87de) (w 0x73439940ed80ee 0xd8c19583290142 0xd9a12bc1c5034e 0x95e250825705fe))))))) (q (q (q (q (q (q (w 0x21e41cc84bd0905 0x69c12b84a51086 0x20bc3618357038a 0x3b403b85c70d72) (w 0x2840b142578372 0x95e12b870682c7 0x1292141c1630f1d 0x1da142c84306c2)) (q (w 0xebc26c42d385a6 0x71442184a5050a 0x95c169870685ff 0xbfc3ef828484af) (w 0x2e7438382171086 0x1dc23c81b904ae 0x296c56085e484af 0x1b0c305810f0656))) (q (q (w 0x42142c6b9109e 0xa0a169c44b08a6 0x1dc07681b906c6 0xbbc57e83788507) (w 0x941ea42ff8e5e 0x116422484da8627 0x1e9210bc49f042e 0x171c14182850476)) (q (w 0x8ee076825700ee 0x204c050816302f1 0x197c10b874301de 0x20045ce849f1086) (w 0xd8c03b80030476 0x28612b813701da 0x6c4173894b08ed 0x21342c188670942)))) (q (q (q (w 0x544a583c281db 0x6c417380e301e2 0x160443384a101da 0x14ea076c84d0b06) (w 0x3c63528a9d0566 0x28605080af00ed 0x202a0b1ca5b0b8d 0x1de03b80af0142)) (q (w 0x297a050c32b1335 0x143c006842d050e 0x7342ea844d14e2 0x11dc1628077038a) (w 0x16fc2dd84a101e6 0x140dc878f1566 0x19742bf895a800b 0x1425081c51086))) (q (q (w 0x3cc55985bf08c6 0x6e43c7807708f2 0x1dac48e87b2800b 0x9fc044837282f3) (w 0xc7c0bc830b1132 0x189435c80031336 0xac433b85c70d86 0x6e40028707021e)) (q (w 0x27dc0bc40898f1e 0x1b0c312810f0112 0x1438388250b8e 0x2263c789bd0f1e) (w 0x4fa0d8c003101d 0xb6a086c30d021a 0x1438341cd86c6 0xefc22688c0842f))))) (q (q (q (q (w 0x224c1798a71001a 0xbe45a785470baa 0x7dc2c984791702 0x3f458186d88477) (w 0x1dc43988b91129e 0x1ac39e425783ee 0x99407e818b027e 0x18943f1831f057e)) (q (w 0x4320c5c5c70d86 0x19f43f4872700d6 0x95c0c58513097a 0x17642d385a905e6) (w 0x213c36186250baa 0x164c2ef85c70d72 0x992086c0ef03ee 0xd54053836b04ce))) (q (q (w 0x1ddc47f81f70e7a 0xe0c54289c905e6 0x16ec2a484750732 0x3bc11d810d0b72) (w 0x19dc2c981f7042e 0x19e4361835708f2 0x1dc41285c70d82 0xd8c0d881cd052e)) (q (w 0x6e400280330112 0x2e544de40898f1e 0x171c36186250e0e 0x1c32086c78f000a) (w 0x1f2c1be418b83f2 0x2e842e5857b0a92 0x7dc15485d90bba 0x4340e686770b26)))) (q (q (q (w 0x22406c80e901f2 0x226002878f00ee 0x4363a889170c01 0x1ae441782ff0111) (w 0x6e42e386c10cf2 0x6c620785da8113 0x1ae441780791379 0x1404487070b8e)) (q (w 0x236203cc1b90f1e 0x16fc16d89f505f2 0x156c24f847112e2 0x25ec34341cd904a) (w 0x3a407c814100aa 0x1b0c31281cd01b2 0x1e3c03b82170b8e 0x6e4044849f000a))) (q (q (w 0x19da002c07906c6 0x116408940798456 0xa9c10f40898abe 0x164c2268547138a) (w 0x176433b81130daa 0x209403c856d0aba 0x16e448389a48227 0x1e42b6855d0226)) (q (w 0x6e403b8479104a 0x22400281138f1e 0x6e403b878f000a 0x14089879c800b) (w 0x51c1be89728227 0x197c38f874d01c6 0x27bc0a3c9b1093e 0x85e03b81b90226)))))) (q (q (q (q (q (w 0x9542a383b51129 0x4542c981cd0b6a 0x197c42184590cee 0x85c044854b028e) (w 0x6e40898479000a 0x2cf4093400580ee 0x22603b80050222 0x446002887f00ed)) (q (w 0x23644f685210bb5 0xe5435087bf03f2 0x170c23284630722 0x2acc16784770b76) (w 0x44e28c84a101e6 0x171c361862502f1 0x1dac37d8553021e 0x44408987530616))) (q (q (w 0x45603b80050112 0x1bec2a989fd07b5 0x62c37f41278ed6 0x3640b48126828f) (w 0x2240888113022a 0x2e4208ac077000a 0x1894489873711e2 0x1ac14b85c70d86)) (q (w 0x23643b587990aa6 0x44c12787530616 0x44408a8077000a 0xe5429441278112) (w 0x1dac160876882d3 0x8b45d6814682f3 0x17342e585810b06 0x146418588990bba)))) (q (q (q (w 0x2e4446c88ce828f 0x244c09e873701fa 0x1bec3cc806b052e 0x171c3618625028e) (w 0x3e406c81790aa6 0x444089812701d2 0x45403b80050112 0x2dc40fc89a48227)) (q (w 0x3e42c085830d32 0x1d4c2ee85cb01d2 0x44c3d9830b1132 0x1dc00285190222) (w 0x27bc07686c88223 0xe00280770006 0x15542ba8b79120d 0x1403b88d90a32))) (q (q (w 0x22408883630006 0x2260eb81688007 0x2bc0028003112d 0x1403b8761000a) (w 0x1dfc19587688007 0x1de19985e6800b 0xbe42a082290459 0x17b42dc85cf0ba2)) (q (w 0x3b61a3858f12de 0x44640f82211035 0x44e23084950915 0x4563d482c50f25) (w 0x1a0a093c59112f1 0x254c099812b0152 0x24320a3c7a90ff2 0x135c40681699296))))) (q (q (q (q (w 0x51e3fc814709ba 0x15343bd8b3d1029 0x1f6440a41798aa6 0xe640ee8535041a) (w 0x4c40358493057e 0xb0c2ba87470ef6 0x179425e84cd063e 0x18fc352884f0cfa)) (q (w 0x5e42e386c30d72 0x203423086930fda 0x177c3fc856b1036 0x1e4c3858805052e) (w 0x1ea40888115028e 0x11dc0de846e8223 0x51e146822c822b 0x150c2a0805103f9))) (q (q (w 0x143c22c83f88317 0x6f600187b48373 0x4fc0e6ca5707ad 0x1b0c36086250cf2) (w 0x85e02882be83f3 0x8b2110c5cb0e39 0x28ca114c33d141e 0x124c1e08229061e)) (q (w 0x4c068816101a6 0x6b40da80d18442 0x126c233865107fa 0x342069c4d70372) (w 0x126c328846707fa 0x2da2068c4d70372 0xafa0b0c0a304fa 0x58405684370d6a)))) (q (q (q (w 0x65c249804b0782 0xff40af83450262 0xcf41b940ad88ce 0x2b740ad828b0afa) (w 0x194405680d10622 0x135c28981b90936 0x22643c540ad81a6 0x2b600180ad0b96)) (q (w 0x2464511894106f5 0x24340548517147e 0x1e2c0568461092a 0x1aa2068c0030582) (w 0x13e426e811308d2 0x1e2c23084950152 0xc16080d1015a 0x541e040ad8592))) (q (q (w 0xdec48640d1884a 0x56e26b81b881a7 0x5862cd83b70a81 0x6e6099812b06f5) (w 0x7e09f801f0275 0x14656b805113d5 0x2d02110c94b08dd 0x3dc54d42298aba)) (q (w 0x93e12482b48477 0x95e1be837f0915 0x1aac3638b3d0d09 0x171c3b7854d0aa6) (w 0xa0e105877284fb 0x2a2a142c0030f15 0x252c1cb42878aea 0xb2620484068567)))))))) (q (q (q (q (q (q (q (w 0x1792173c2331285 0xe741e842ff8656 0x10941e0430d94ea 0xc4619985e4861f) (w 0x144218cc9e30b8d 0x4c4479432d89ae 0xcf626e8af08667 0x5021a3c4d715e1)) (q (w 0x6c21aac13f1546 0x130c33f41b18b72 0x49e1db812686bf 0x6cc060842b016d) (w 0x79c29b813e86f3 0x4bc35741e780b2 0xbac15f43978252 0xa7c49781f1045a))) (q (q (w 0x1e5a14fc12b05f2 0x154c1cec77f03a2 0x171c34987f10743 0x2adc50d813a878b) (w 0xf3e15587968797 0xf3c44e434b8696 0xf760358a3487b7 0x16403080c30bf5)) (q (w 0x101e52a83d487db 0x118434987f10706 0x1024035839c8813 0x1a4c3f8834b0e22) (w 0x285c4c385088813 0x103e17984470f86 0x109c2d8823f0501 0x17342e5894b0866)))) (q (q (q (w 0x1b0434f840f0bb6 0x148424a8809078a 0x102441183db097a 0x1a4c3f88a0b0dda) (w 0x1254404834b0e22 0x35a11fc3db0706 0xe8411f40d78b7a 0x1fc41e286c10cf2)) (q (w 0xf409f423f8d26 0x8fc50243a180b2 0x1ac0fc423f879e 0x8fc28f8a0487b7) (w 0x1b041e2423f879e 0x3f4035813f0c46 0x1c4434987f1047e 0x297a11fc39d0696))) (q (q (w 0xedc49f404d809a 0x8fe11f88128697 0xfa21cec4650ae1 0xf1622e83b500ea) (w 0x29721e7c7511079 0xc41144098aa6 0xe1211fc23f0ffe 0x135c0144405880a)) (q (w 0x103e275894a8053 0x231c27b825515a5 0xeac0084421813e 0x4743b743ab9446) (w 0xeac2474427824a 0x10ae22b85b68853 0x2eb2219c13112a5 0x13cc11a443581b2))))) (q (q (q (q (w 0x10de3e985e6846b 0x1e52223c1591601 0x25dc5ba4449850a 0x126408a446984fe) (w 0x123425685c4822b 0x118423880cb019e 0x15dc57340cf8a32 0x2c0423dc94b08eb)) (q (w 0x2f043b780cf024e 0x154c28c876703e6 0x1a4c2a587890596 0x35c25a44818f1e) (w 0x11b44a584eb02ba 0x8a42ea40d788c2 0x152c586879510be 0x14643c485530ece))) (q (q (w 0x120424b878f0596 0x8a6150859c82bb 0x1cca06bc12901ad 0x1e3457a80d7106e) (w 0x1e5c093852d092a 0x1ae442784610452 0x1dbc14f87810b8e 0x155458681f31782)) (q (w 0x2bd2114c15d0a32 0x14b411480cf1296 0x7cc5e0876f024e 0x1e520f9c5190aaa) (w 0x252c2394229815e 0x118424c80e3019e 0x146442f8572853f 0x218a150c1f30aaa)))) (q (q (q (w 0x84419a84738496 0x19e434f8a6d154a 0x1b04266863f109e 0x1e3439986c30d72) (w 0x1ac24a80d70b8e 0x71c3c484a9019e 0x2a2c1c1838b1296 0xa8411785790a46)) (q (w 0x14640ae87930f0a 0x7cc3b38555024e 0x83447e83d4819f 0x1b0c360863f0cf2) (w 0x1e241cc806b0b8e 0x2bbc5018ad703ba 0x155428c852d0f2e 0x8462968af481af))) (q (q (w 0x19c411889c70c89 0x83c10687810622 0x7740fd85870752 0x2aa44b485410832) (w 0xdc1de806b07aa 0xe541c5876f0f12 0x213c33c82110706 0x1b0c35c86c10c7e)) (q (w 0x14b423c87930b8e 0x35c06785550a32 0x33e0ae81f30ece 0x109c14f8a5907fd) (w 0x35e23083951296 0x35a08ac5550229 0x33c37b81150932 0x35e2aa812703e6)))))) (q (q (q (q (q (w 0xe2c24c83f90f29 0x10d423841159296 0x1bdc3b381f388c2 0x8461c58789022a) (w 0x178a14fc0fd1425 0x17ec4e582a18a66 0xa7c5d680c5097a 0xe641d18681027e)) (q (w 0x2aa41ea84190882 0x189431f884f0cf2 0x171c36186b90d82 0x1e1410884950f1a) (w 0x35c3c8815d0f26 0x1ac4a584a90706 0x1e243b381150dee 0x1e0208ac97d0716))) (q (q (w 0x84607e81b907c2 0x272c118824b132d 0xa8414fc20d041e 0xcd45d6813f018a) (w 0x284c25e84f10e66 0xf541cc83a30422 0x189431f884f0cf2 0x1b0c35c86c10c16)) (q (w 0x126437b806b0b8e 0x1e440ae87930f0a 0x1e241ca838301ae 0x4544be87670716) (w 0x84606c847081af 0x1d9c1c581f30f11 0x109c53341f381ae 0x45406b81f30dee)))) (q (q (q (w 0x35e114839508c2 0x17ea08ac1310925 0x8a603081f380b2 0x59428542a183f2) (w 0x2b5c02883be8753 0x2cc010814087c3 0x15e4573402180ba 0x133419885e88167)) (q (w 0x13ac2788b0087f3 0x109e094876e8833 0x1422142c6930509 0x13bc4694435899a) (w 0xa143c744818b2a 0x49e2aa8126850b 0xcca129c2530bcd 0x1fc4da4333833a))) (q (q (w 0x123619c87808907 0x1e3c2a9809d0ecd 0x26b204ec3c70596 0x263c23942cb8bf6) (w 0x1ae4119884f066a 0xcc43fd85c70fc6 0x270c35c4473899a 0x37432b448f8b8e)) (q (w 0x50409f80c50c06 0xb1c3b344a587e6 0xce43c084a500d6 0xdc3c98785091e) (w 0xde2e386c30c4a 0x1e5418f81b31765 0xdc25b898f0e2e 0x13342e386b9109e))))) (q (q (q (q (w 0x1e4c21e84730f06 0x24f4283809d0f0a 0x10d42668a7b0db6 0x2763108794806f) (w 0x12b63c482850f29 0x118423780d70f1d 0x3d451840d78932 0x109e097842681eb)) (q (w 0x1e3a259c4cd0a0d 0x118423784cf8722 0xee446e8b0089a3 0x10640978491081a) (w 0x3d425680370e66 0x1a7c268889d08c2 0x35c37b85c70d82 0xa24340440d82ba))) (q (q (w 0xc6407e89368923 0x227406c815d0dee 0x18416544d381ae 0x1e5407f82850f12) (w 0x134c25e84190e66 0x1c5c18c81410072 0x1b04312869f081a 0x1e4c3c285c70d86)) (q (w 0x3640ae80d70dee 0x2c02142c4d1113a 0x2ce2206c4d709ba 0x1b0433c83d900ce) (w 0xe0c287843b0b8e 0x1e3420684ad08de 0x11840ae84d1050a 0x642142c0d70dee)))) (q (q (q (w 0x27c11b8b231632 0x65a11bc19d025e 0x1e0c17e80a30692 0x281420082f305e2) (w 0x4543c0828502ba 0xbf607a819d08c2 0x189406b86f7169a 0x8dc0ae85c70d86)) (q (w 0x1a7c21a8733046f 0xf6402a8a0b0db6 0x2aa43b383d10732 0x1e342e386c10cf2) (w 0x35c37b815d092a 0x100614284970f12 0xc644958a6d0921 0x1e0420087170c32))) (q (q (w 0xf440308399022a 0x11843c9878507b2 0x1ccc33c84970f12 0x171c360869f086a) (w 0x1e3406b86f702ba 0x87a1ecc285092a 0x9e4200c55d03e2 0xedc58088b702be)) (q (w 0x3ec01781e90f22 0x30c3c08115140a 0x17ec36d82890f2a 0x19c03083c90c6e) (w 0x1d9c01c84c900aa 0xc6449581410a12 0x1e4c3c2816b175a 0x189424b878908c2))))))) (q (q (q (q (q (q (w 0x1ccc35c86a50d86 0x171c360869f086a 0x1e3406b86f702ba 0xf641c18285092a) (w 0x9e64e883d881f7 0x27c1dc84470321 0x9e407a8237025e 0x15403386db033a)) (q (w 0x10d439984970f12 0x5742e386c10d3e 0x12543c680d70dee 0x3ee07d8717050a) (w 0x118407d81cd0279 0x1b0c31284970f12 0x5742e386c10cf2 0x3ee14280d70dee))) (q (q (w 0x1ac4df8a570279 0x1bdc23080fb0ece 0x189424b878901ae 0x171c36086790d86) (w 0x2e207dc28502ba 0x109c09e808f00aa 0x51a09ec19d01fa 0x23c013814794ca)) (q (w 0x5540ab83b90ede 0x29409e81910926 0x189406b86f708c2 0x6740ae85c70d86) (w 0x67409e8190839b 0x8b4049817c827b 0x4f404f80a301ea 0x2c040ac88dd0ba6)))) (q (q (q (w 0x1bdc230819d039a 0x171c361862501ae 0x111436d843b02ba 0x1e2424a878d01f6) (w 0x100207ac285092e 0x2943b783c10056 0xa4c06080bf013e 0x15740e58b588057)) (q (w 0x1dbc1e080c183e2 0xda209ec09f014a 0xbdc45e8ab50496 0x2340b981710a0a) (w 0x6a43c1813d0176 0x3243c081150056 0xa4c2fd82890186 0x3f401c805500c2))) (q (q (w 0x504340867f0ece 0x1c5c30c8bad0632 0x11843c9878501ea 0x18941ab80d70dee) (w 0x1ae442786c30c52 0x5742e386c10d3e 0x1b6c21e84410876 0x12543c680fb088a)) (q (w 0xae14284970f12 0x1d9c08382c70f01 0x11cc5d683190f06 0x110421e802b0e66) (w 0x1bdc3c9878501f6 0x57424b878901ae 0xae14284950f1a 0x1e0c16388a70f01))))) (q (q (q (q (w 0x247421e84730ece 0x1e142668435127a 0x1b0c312860b0f26 0x3f42e386c10d3e) (w 0x4fc0f986808073 0x120c38b80db0c32 0x1e1421d8441087a 0x1322046c01b0f26)) (q (w 0x36c49585090542 0x2c02064c6c10d3e 0x1c5c047817d06f2 0xa3c0d4808d0192) (w 0x36423087930f0a 0x1b0434f86c30c4a 0x109c03f80fd0b8e 0x57401580390e66))) (q (q (w 0x125c3c484950f1a 0x1fe06b86f7050a 0x171a046c23306d1 0x24743b340c986e2) (w 0x1e0c58186db00fe 0x1ccc08a87810192 0x118407e84890072 0x125c3c480d70dee)) (q (w 0x1e342e386c30c4a 0x1fe142815d092a 0x65c0c980a5088d 0x24c5aa87e281eb) (w 0x1e041a283330f06 0x182c07a831f133a 0x1643c2800b0e2e 0x2c0c36d801f027e)))) (q (q (q (w 0x36403f84970f12 0x5742e386c30c4a 0xac06b86f7050a 0x10ec04d8a7681f7) (w 0xdc21a81850ede 0x18b407d8733099a 0x1c5c02a86c10d3e 0x1e1400580c70186)) (q (w 0x1b6c00f813f00b2 0x189424b87891606 0x12543c685c70d86 0x35c37b828502ba) (w 0xcc40c340c78056 0x6cc3998783099a 0x1c5c00580c7033a 0x16400f862d0f0a))) (q (q (w 0x189458186db027e 0x1e3401585c70d86 0x125c3c4815d092a 0x31e06b86f7050a) (w 0x17ec07dc4c91359 0x16406380db1256 0x1e4c3c2801f027e 0x125c3c480d70dee)) (q (w 0x1b0434f86c30c4a 0x12543c6802b0b8e 0xf52063c28502ba 0x4f62fd803f13a2) (w 0x3643c987850992 0x31c09c8aa5018a 0x19e434f80d70dee 0x1e3401585c70d82)))))) (q (q (q (q (q (w 0x125c3c4815d092a 0x4f44d64171850a 0x125c3c487930f0a 0xa1424a878d02ba) (w 0x31406c80dd02e2 0x35c37b80c70272 0x171c36086790d3e 0xd5209ec15d0056)) (q (w 0x111450583d7007e 0xc7c4c7868082e3 0x185c0ce80f5087a 0xfc06f873307ae) (w 0x1e4c3c28001020a 0x638b80c50272 0x1b6c0008355080d 0x4e4552813d02e2))) (q (q (w 0x19e434f807f018e 0x1ae43608625109e 0x1e1401585c70d86 0x1e2406b86f708c2) (w 0x12543c6815d092e 0x133c5024001850a 0x171a015c00101b2 0x2eac37b407f93ca)) (q (w 0x8a4063c15d01ae 0x1bdc3c987850992 0x1e3424b878901ae 0x42018285092a) (w 0x3d60ae816481bf 0x3fc34f822901f5 0x1ccc2e383190d82 0x125c3c487930f0a)))) (q (q (q (w 0x31c000840302ba 0x1bdc14284950f1a 0x26b209ec02b01ae 0x1e1406f822901ea) (w 0x31c24b87890f26 0x1bdc14284950f1a 0x3ea06fc02b01ae 0x1e243c9878501ea)) (q (w 0x1e340008403092e 0x1e420b8c285092a 0x5ce1cc815d03d2 0x5cc1de80c10edd) (w 0x4043528781022a 0x171c18c86b901fa 0x37c06181710c6e 0x1d9c0638059027a))) (q (q (w 0x35c37b8461175a 0xa140ae84970f12 0x33c3c740c18056 0xda067c0d70dee) (w 0x35c37b873302ca 0x1e340ae84970f12 0x28e201bc285092a 0x11c01b819d08ae)) (q (w 0xa1424b80cf0782 0x30438b809507ea 0x51c05e40378002 0x27c0c8815708ae) (w 0x2f60ce8095025e 0x15403582370ecd 0x2f417e80fd00fe 0x125c3c480d70dee))))) (q (q (q (q (w 0x1c5c015828502ba 0x601b80010182 0x118439980390925 0x125c3c480d70dee) (w 0xa1424a878d02ba 0x282a000c001006e 0x171c360867913a2 0x1b6c03380c701b2)) (q (w 0x1e2406b86f70002 0x12543c6815d092e 0xd0c04e4001850a 0x1c5c5c98ade8057) (w 0x129414f861903ba 0x2eb448e8105018a 0x1894163876700d6 0xac19a86c30c7e))) (q (q (w 0x1e143c984730f06 0x10d4259893d087a 0x1e542e386b9109e 0x3d437b848f091a) (w 0x57400084bd090e 0x125c3c484950f1a 0x10aa01bc0d7050a 0x1e5449d82d9043a)) (q (w 0xe60d48295013a 0x263c2f4825105cd 0xcac178890306d2 0x1e143c080390f06) (w 0x1b0c1ab84bd0f26 0x100c2e386b9109e 0x195c33f85d68073 0x213c4c787fb0fc6)))) (q (q (q (w 0x195a04ec5c70d72 0x148a05ec67f117a 0x158c4a5852b042a 0x1d9c3ca857b0f1e) (w 0x19fc05e836b05c2 0x13c427586c306ae 0x29ec36d843b0072 0x171c35c884f13f6)) (q (w 0x10f404e832f063e 0xdc39984190806 0x125c3c4848701ea 0x1e340ae8001097a) (w 0x1e4c06b8285092a 0x105204ec7830f0a 0x2542bd8a650162 0x186438b8795033a))) (q (q (w 0x175412e8b928163 0x1e542bd86210b66 0x2c404e82950056 0x3d453d86db0072) (w 0x57406b84bd090e 0x401b87330832 0x12543c6843d0876 0x141c14284970f12)) (q (w 0x12f414284950f1a 0x3d4284800101ea 0x12543c68001097a 0x1f3c3614001850a) (w 0x172459d402b8b8e 0xe621e84ca806f 0x217204ec32b155d 0x6bc04c40b185d2))))))))) (q (q (q (q (q (q (q (q (w 0x217204cc0bb017e 0x171a05ec2e30472 0x1f1c57140c18aa6 0x1052063c6611062) (w 0xc8a048c3930122 0x4fc13680ff020a 0x1b0c1ab862506d6 0x33e2a980c10fc6)) (q (w 0x2a2206bc3b51589 0x232a06fc5570a32 0xbe4583822d08d6 0xaf430240f58cba) (w 0xa5c2bb80f481ff 0x146406b838f0d56 0xafa06fc0df0aae 0x3d60fb866704c2))) (q (q (w 0x4ac00b8975077d 0x15142a182bf085e 0x171417585d30026 0x4f628c829708ca) (w 0x24e409e80e901fd 0x8b207fc51908ca 0x3fc28c81f71512 0x8b415588ba827b)) (q (w 0x3fc14b80cb01ea 0x90c15740f58a32 0x3d45ab81d50a4a 0xa5c28c80ff027a) (w 0x252c474801481eb 0xafc17585c508c6 0xa5c29f83bf009e 0x146417c8a89045a)))) (q (q (q (w 0x75c35540ff8b22 0x246c1bd413d83f6 0x15d409e41478a4e 0x3fc2a281fb028e) (w 0x1074291851901ea 0x3fc2a281fb028e 0x51a07fc0f50a32 0x15040fd837d03ae)) (q (w 0x4f607a85190a86 0xe2c291857501bd 0x37e28c813d01fe 0x2b5c09883a709f9) (w 0x125c4e783ff07f6 0xe3c1d8838b13aa 0x37c07a851901ae 0x154c036827c81af))) (q (q (w 0x25a437f81dd00d6 0x1a141be869910b2 0x71c0e881d7083a 0x146406f80f5028e) (w 0x624060406d81ae 0x2b1206bc06b0aa6 0x146406f806d077a 0xc54157406d8aaa)) (q (w 0x17442b740df83aa 0x3fe0ea858481eb 0xb7209ec94b0a45 0x2ca0a3c2bf052e) (w 0x15c2fd40b38716 0x93c325415d80be 0x6520b2c32b1356 0x1384219417182ae))))) (q (q (q (q (w 0x5f624f838682e7 0xf120c2c467068d 0x15441ae41878ab6 0x3d62dc80f48313) (w 0x23ca0cac56b13b9 0x15441ee41af833a 0x73619b824e8397 0x33a0f3c10b03cd)) (q (w 0xddc0d040cf80d6 0x1fbc2a688168343 0x1e7c2a687a683d3 0x286050882283e3) (w 0x2d720f9c38908e9 0x9542a142158b9e 0x1ca210ec5b911da 0x1df211bc7210a9a))) (q (q (w 0x1e2211cc7ef0aa6 0x4ea121c79f00da 0x255a127c289128a 0x137c578425192fe) (w 0x9e6270851084bb 0x1df213ec4dd12b9 0x10141ea42858006 0x2c14583428f87ae)) (q (w 0x12840c98aeb15f2 0x2c1a0c9c4e7034e 0x12ea14fc5cf03e6 0x21d2150c4bf0986) (w 0x262c40842bd872a 0x216c0eb869485bb 0x75e1c5839d0d56 0x1e52170c4631531)))) (q (q (q (w 0x127c37e804703ae 0x114456841d79022 0x75c408838b05c2 0x20c450041d7893e) (w 0x17bc41142e38572 0x11f418f84bd098a 0x1ae4305882f056e 0xc6c2dc85c70d86)) (q (w 0xb8c0f0877d03a2 0xb8e40388110f2a 0x1fbc3be81d1162d 0x20bc3af81e11022) (w 0x182c45281dd0d72 0x26a2173c5c70d86 0xe64173881701ea 0x8ac23f81dd097a))) (q (q (w 0x2c1ba88a5146e 0x8bc17b87950e56 0x182c3e0810f0fba 0x171c35c882f0d86) (w 0x19243a8822281eb 0xc7c3ee881b01ea 0xca43a48321064e 0xb8c3f740f58f82)) (q (w 0x229410181eb0ebe 0x192432286010c6e 0x3d41b58321064e 0x1ae4417860b0076) (w 0x189400f813f00aa 0xac18c80c91046 0x140c40d87dd021e 0x1f042e386c306ae)))))) (q (q (q (q (q (w 0x2d943af87ee8407 0x2c241ba819d102e 0x77439587950732 0x43c45280db08fe) (w 0x183c1a9800a85cf 0x1df437582e70bf6 0x80c117826d04de 0x15401d80f506d6)) (q (w 0x1a7c3a4813f003e 0xd5c3058625105e 0x1b0c35c86c10652 0x171c01583191046) (w 0x1f7440d87c10192 0x464302400b821e 0x2c1c355815708d6 0x28c052809f045a))) (q (q (w 0x7e04a809301d6 0x1ff440e839b02c9 0x113c3f78b0709d6 0x1b0c305881b08ba) (w 0x213c03b826d105e 0x17a449d84bd0d72 0xd6c25e83651046 0x2544488241063e)) (q (w 0x213c361835702ee 0x28c17981a30d72 0x2b4c1cc868a8057 0x12f44f386ab0ffa) (w 0x63c0cb867502aa 0x2dc4c6826704aa 0xbcc18080a30056 0x3ac57b86c306ae)))) (q (q (q (w 0xd4015c7490346 0x1d240d1840b0302 0xee2278b06806b 0x5640bd80bd1121) (w 0x1df416a80350076 0x2e405b82b106c6 0x1e5201ac7490346 0xd42e3403b81d6)) (q (w 0xc040c040358076 0x1d2405181a30f2a 0x189435185ac8077 0x20c339409f8c3a) (w 0x173c27685ee8107 0x1eac08d8122817b 0xea455282a081d7 0x1f7440d899f0a12))) (q (q (w 0x1b0434f86790fde 0x1aaa07ac2390b8e 0x382038c07d00e2 0x1aac0ec846501d2) (w 0x61c0598bbb0102 0x205c11c88110716 0x2a1a03ec77d0a9e 0x382040c38b112a)) (q (w 0x2040ec8119805e 0xfa41d68b0708c6 0x2cc0f9818700fa 0x20442a58bbb0716) (w 0x8e422e854f102e 0xbc570407d8efa 0xed458386ab08c6 0x20c1f783eb0896))))) (q (q (q (q (w 0xe2c5dd84a30a3a 0x4645dd402f83e6 0x7cc2258b0708c6 0x208c14f85ec8233) (w 0xeec30e831f1246 0x76403687ab0d4e 0x112c2d288070232 0x2b9c0598bbb08b2)) (q (w 0x1f437580650716 0x153c40b802f0e1e 0x152c40882390efa 0x1a5c48f82a28233) (w 0x2a9c3a4800f09da 0x204231882b03b2 0x163c14f8b070732 0x1464565805115ae))) (q (q (w 0x1940f980b31776 0xbc387807d0dd6 0x8e43be854f102e 0x1a9a007c54b1022) (w 0x118c553411b963a 0x8b4583829d0ba6 0x2cc28c82f90cba 0x46c41140b383e6)) (q (w 0x1c3c03e86eb001e 0x205c05987ab005e 0x204411c877d0a9e 0x1b84583400f8a96) (w 0x3c40382e1093e 0x152c1c581f30232 0x153c40b82391022 0x2cc026400f8efa)))) (q (q (q (w 0x1361d8851913aa 0x204400787fd0a96 0x8e43be854f102e 0x183431d820c801f) (w 0x112c0ee83e900aa 0x248c500407d84c6 0x1f458382e1100e 0x7cc0e3870f021e)) (q (w 0x1ff45dd838b005e 0x208c05987ab009a 0xbe007877d15ae 0x7cc58380810f29) (w 0xbe01783ad076a 0x136092811d0d55 0x1f600781090b8d 0x1d2402687fd05a2))) (q (q (w 0x1c2026c0eb15ee 0x6dc040c14f09fe 0xca40638aaf0dd6 0x1f0409b8acf0efa) (w 0x69c04040b3859e 0xcac0c988228103 0x128404040c7863e 0x198c557408181e6)) (q (w 0x31c04086eb0d76 0xb3c3e08137159e 0x206168800f0efa 0xcac411858f15d1) (w 0x289c40b8aaf063e 0x4dc567806904e2 0xd5c3be82cf0f82 0x1fbc2e386c30c7e))))))) (q (q (q (q (q (q (w 0x208a063c2d1001e 0x1bac22f88b9149e 0x171c361860b018e 0xb3c3e0808101fa) (w 0xb440078137159e 0x69c08f40818942 0x2ca040c0f30102 0x1ff425080f3009a)) (q (w 0xb4416787c10962 0x13640380810e92 0x134040c3951021 0x201c25080f308ee) (w 0x2ce19487e2809b 0x31e03e84b10ff9 0x1f041688137159e 0x20423b40eb859e))) (q (q (w 0x3ac3a480f315ee 0x12ac0b784ba8103 0x142c05a8aa5083e 0x9c435e850907ae) (w 0x33403886eb133e 0x1a7c040814f00aa 0x1b041ab86150cf2 0x206c3f780c10d86)) (q (w 0x1f043be80f30fba 0xb44007804d059e 0x53c066808280e3 0xf9a040c07101e6) (w 0x20bc23f839905a6 0x1ff42e384630d72 0x2bdc090838d143e 0x3c04080fd0286)))) (q (q (q (w 0x1ff2040c07105a2 0x2043a4807d05ba 0x2b3c16787c100e2 0x1c6079813705a2) (w 0x1d2416780c70f81 0x20609b82d1159e 0x142425584b906bd 0x171c360869f0752)) (q (w 0x2d63f088628107 0xc9c0418443087e 0xd5c34f8aaf107a 0xbdc17a86c30d82) (w 0x206c0078a170b8e 0x9c4395804d0fba 0x1f040cd82d10efa 0x2040d186eb034a))) (q (q (w 0x1ff2038cac700e2 0x1c60798071113a 0x20c134843d0169 0x20f4495836905ea) (w 0x1b0c1ab83670dce 0x20606086c10d3e 0xd6007803b0069 0x1904031826d144d)) (q (w 0x108c2c686ad0bf2 0xe940788827114a 0x18fc305839f03c2 0x30435c882f0d86) (w 0xee19083270656 0x163c0c585551021 0x26a42dc88171046 0xcac411831f102e))))) (q (q (q (q (w 0x26a42dc80a70f82 0x65c411803b102e 0x1f7440d831f0656 0x1f0403e8749001e) (w 0xee3be87ef0ffa 0x26412c842515a5 0x2c41168b070d56 0x65c174815902aa)) (q (w 0x23c049801f0322 0x1bac3958035012a 0x206c01d8aaf0102 0x51416280f30fba) (w 0x1d24007814b029a 0x4dc56787c100fa 0x1b0c1ab84990ffa 0x1fbc02682cf0182))) (q (q (w 0x1c4168877d0946 0x18e0c6817e8077 0x1aac11684f50841 0x12bc0aa8157160e) (w 0x7c01580631122 0xd404a808f0126 0x2abc04086eb0e56 0x140c07987dd1036)) (q (w 0x3c0a5814d028a 0x2b3c3e0807d0e92 0xd5c24c87fd026e 0x13416780c10d86) (w 0xb443be84a30fde 0xd200fc03b00e2 0x12dc431402b812a 0x20c3738507087a)))) (q (q (q (w 0x1a407a4035907a 0xd4395802b0dd6 0x13d42768b070806 0xcac19383211046) (w 0x1a7c01d84bd003e 0x1b0c360874906ae 0x1df400780c100fa 0xb440a2814d0f82)) (q (w 0x1f7440d8acf059e 0x1fbc02680f3026e 0x1c424c87fd0946 0x1d245218828803f) (w 0xe4407f402b9046 0x2f42dc8a2f160e 0x1d2443d89e7148e 0x248448e40359046))) (q (q (w 0x1fbc01a803b820e 0x1df423c820b15e6 0x40418c404d9046 0xd5c41e86010ea2) (w 0x171c361862500be 0x2eac02e827280c7 0x17fc30087510c9a 0x182c47081cd117a)) (q (w 0xbdc085810106ae 0xbc406486c305ea 0x32408580630b8e 0xa0202ec2b10012) (w 0x1a7c2d64063851a 0xd9a034c6610cca 0x24c49340718656 0x2062aa80ec80fb)))))) (q (q (q (q (q (w 0x862041c43d0a11 0x4224408f8392 0x924126853a8003 0x117404380188133) (w 0x21e12284128033 0x1ae2000c00112f9 0x10c454940a79452 0x1424119841a8163)) (q (w 0x92c4c78335127a 0x213c34f865507f2 0x1b0c35c86c106ae 0x29fa05ac3310ff6) (w 0x2b5c02889ff12c6 0x2063c58f12de 0x15242b440c98582 0x113459485b5085a))) (q (q (w 0x17f4595869d04c2 0x1e42bd85cb04fe 0x226444b8ba10cee 0xb3418585dd0cbe) (w 0x336166800080f3 0x2042075c30b0001 0x3a44eb40ed8006 0x3ce16087aa81e3)) (q (w 0xba07ac4e112a5 0x1afc0e540ff8aae 0x61419e80148203 0x46657982b88213) (w 0x1a7c1e5411b9046 0xecc24b838b0c4a 0x171c3f786c30d82 0x201c10580d9175a)))) (q (q (q (w 0x47600f870f08f2 0x47e00f8bad0e1d 0x19e434f8aa501f5 0x208a090c5c70d82) (w 0xae44e681dd13d6 0x18744088831105e 0x43c347891d102e 0x1fbc08782e28247)) (q (w 0x20420a1c8070246 0xce408d414581fe 0x187441a88111062 0x1d24375810711ea) (w 0x23d20a5c19f0366 0x28944b4414d93fa 0x205c33d83bd0c7e 0x94355810112d6))) (q (q (w 0x47c4b3801b0046 0x1d24072898b0fde 0x43c08581070ffa 0x1c3c39580f70fba) (w 0x1c3c0a68807003e 0x8e3758811003e 0xdca080c68904e9 0x52c1848023052a)) (q (w 0x1c3c079800f0e56 0xaa011c77d003e 0x2a22015c341067e 0x82a08fc5190aaa) (w 0x205c015811f1336 0x1ae4305884f1412 0x7c38785c70d86 0x3cc4038023063e))))) (q (q (q (q (w 0x1baa011c00f0efa 0xae1a0809311ea 0x253440b811f067d 0x1a44015868f08fa) (w 0xadc24e86590fde 0x60418f88351022 0x1ff408781b501ee 0xae00f870f0476)) (q (w 0x1baa0a5c1570515 0x6d41b988f5052a 0x1ff40878835029b 0xac00f870f0476) (w 0x3cc184872b0046 0x46c408414f8efa 0x52c41887490672 0x53c0a683730c3a))) (q (q (w 0x1ff40bf810f0056 0x3dc011823b036a 0x1c3c3be83090e56 0x1baa011c0f3003e) (w 0x1ac03287ef0eba 0x12f426f87fd108a 0x46e083861b0057 0xcb20a5c8571045)) (q (w 0x1ebc237414d892a 0x53c4a48b06829f 0x5562308495029a 0x55e23c898b0415) (w 0x5340a7834b160d 0x1320a7c461092a 0x1fbc48e88350672 0x53c403820b01fe)))) (q (q (q (w 0x1c3c3a4810708f2 0x1363be80f3003e 0x1df409181450fdd 0xdcc17d85f0829f) (w 0x53c403811b0056 0x41c02687fd0296 0x3cc00f870f0e92 0x75c0a1404d8efa)) (q (w 0x46e3fe868f0fde 0x1fbc0ab811d01e1 0x554403803b023b 0x13440b81e10236) (w 0x3c00f870f0e92 0x55a01dc77d01e6 0x247409d87ef01b2 0x13600f870f106a))) (q (q (w 0x41c0268155100d 0x50e00f870f0e92 0x1fbc22d849f0a29 0x201c03586eb0056) (w 0x20d40a7891311ea 0x1ff408d814b102e 0x41c01d831f0286 0x7c387877d0e92)) (q (w 0x1fa015c0f3001e 0x43c0a287ef00d6 0x3c08d88170ffa 0x1df400f870f01e6) (w 0x201c349820a8077 0x1fe00f870f08f2 0x37431282891239 0x4840608bad0d86)))))))) (q (q (q (q (q (w 0x20c408c412180d6 0x2c208cc91d0c3a 0x3f40cb849313fe 0x208c1a689e70232) (w 0x82c03f87ef0242 0x1c3c3ee881b100e 0x118423c8183003e 0x1aac07882bc8287)) (q (w 0x204407a8129025e 0x1df4015803b0286 0xae01180f3001e 0x1944f2800f0b8d) (w 0xee3be801f0e1e 0xce441181190239 0x6a44038749009a 0x1c3c01d86eb0376))) (q (q (w 0x3c0158811003e 0xd201dc77d01e6 0x6b403f87ef0242 0xec083874910c2) (w 0x1c3c3ee881b06c6 0xac408836d003e 0x1df4079800f0046 0x2184063814a8047)) (q (w 0x3fc3f78123100e 0x8c3fe811b102e 0x3c015836d1022 0x1c3c3be80f306c6) (w 0x1945d54023803e 0xd61d783e48057 0x41c19c84cd086d 0x13607980008077)))) (q (q (q (w 0x4ac4a080290755 0x7c387407f8936 0x3ce00187f6818f 0x1fd207ac0030fe5) (w 0x221c0ae40ff8006 0xedc27884928233 0x47610580008237 0xaba091c91d0fdd)) (q (w 0xfc2095c29b01d2 0xa942ed41438b36 0x5162e58463154e 0x1fca0a5c10f14d5) (w 0x774506414f8506 0x41e083812282ab 0x43645e810b0219 0x27fa091c9b70a0d))) (q (q (w 0x4bc3504157869a 0x18c01341298252 0x1b644828b5a82bb 0x5be2748b1082cb) (w 0x5de3bf86b10ef9 0x1dda0bdc2850ee5 0x1e720bfc17b0d26 0x5720c0c1db024e)) (q (w 0x6741998685044e 0x26445e415d9262 0x59a04cc36706d2 0x74115828f07da) (w 0x66445e81ff02a2 0x26418f832f028e 0x190c33f86810cd6 0x1db43b5892b0c32))))) (q (q (q (w 0x105c1fe81370ef6 0x1ae435286c306ae 0x171c360869f0cf2 0x24a20c3c7150ef2) (w 0x5940ae81870352 0xedc1dc84250862 0x19e409881150732 0x118427885c70d82)) (q (w 0x2fc013808a82bb 0x16d42ba8568804f 0x10bc212877d0b66 0x17520c3c29502fe) (w 0x2e4c3be80bb010e 0xec21a87690876 0x115c068400d801a 0x6a40cb80bf09d6))) (q (q (w 0x11c027800d0e62 0xa540c386b30782 0x5fc3b880b102ca 0x1b0434f86790732) (w 0x8a43ad400d8b8e 0x1da40d4899d017e 0x13342648a970e62 0xc7c1e08047091e)) (q (w 0x5ec495800d030e 0x182c3bd876d0e2a 0xa54058869f0d86 0x19e40bf877102ca) (w 0xe640bb85c70d82 0x1b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,180),(1,2072663),(2,9371765736939972976680),(3,1400689310483095607),(4,1491011),(5,76169410653873635873710105),(6,4665446967312389383890624720470041),(7,16912810089),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,1031434828875374737),(14,15975150599754777567237),(15,16912916633),(16,84634842762101855451463685),(17,138551418593448),(19,4219236426774196490002951008534662),(20,1013430327178879126),(21,468396902912786449),(22,108313439338637),(23,9298203975272126554280),(24,14497235077),(25,16980025501),(26,70125667467950870096281735),(27,17114833118),(28,1585320400450560031),(29,572010482681241625),(38,16913014838),(40,140203236565127),(43,1261055727171215367),(45,89464347903039054343880711),(46,38387305950918201787523097),(47,1261030437598470149),(49,12483698833),(52,176480139878479),(54,127008962437301),(55,124825465155388385798840342),(56,1441221704109490231),(59,1720444882952609847),(60,76472860089334899875774550),(62,7674624745370176069774),(63,8302003219252859297939),(64,1148544913941995703),(65,1585320401457242185),(66,1035937878343753792),(68,1062975421308903557),(70,1441187619047710765),(71,6004316231099708645009395449651204),(72,1062963875027230853),(76,67133275682090024393903869849162465309),(78,11806488200064608313361),(79,154489907322959),(80,124830962956154845956333593),(83,1697904891965784089),(84,15101255813),(86,139103321989303),(87,16980418729),(88,126457260597391),(89,468410099401416735),(90,933445176927096136221992689695),(94,140202430939295),(96,25233530921),(99,16912916504),(100,1581239),(102,1581225),(103,2150116177182487101068027243995140),(104,8486484173537817460935),(105,1013428123457339524),(106,125907840344228),(107,328801260268757017),(111,9335083925129450070164),(112,125908175888532),(114,968373436358566035),(115,846764701547470995),(117,16980123837),(118,1867863),(119,572004985794191385),(120,138550613024902),(121,139103657705574),(122,139103255052384),(125,8032705751221024314995693410861085),(127,16980410582),(128,51510160965147787008143367013698682896),(129,423386195406520339),(131,84634105432787356639027225),(132,8302007728900404772999),(134,3122248619648405979245350634697130091508588562),(136,7181353014),(137,123709958054086),(138,8191322758108935544991),(139,212945636025492529259076435972),(140,8052963448264860111174443603304473),(141,8523364151436311257238),(142,1026874047126118425),(143,127008962420909),(144,21103644626024373875419530003413704729),(145,4685968444013859799102),(147,127008962699471),(148,7932964730244871258176),(149,103366241058963),(150,139100905013276),(158,8707908163813708087502),(161,1148544913673674942),(162,76473265994285508910817445),(163,58035449928501311942361238),(164,11990775497364351410180),(165,963857185367072791),(166,123709756727456),(167,68917036823248722171969561),(170,1148545463832068135),(171,1148544913472233631),(173,1139534415481471191),(174,292677233038494966657656394857642887282713),(176,9408884439714182652111),(177,468422194700410905),(178,6653046341376114652610347131011097),(180,1031448024357462222),(183,77077249216676667621441576),(184,67102393593621030745907342),(185,123709488029855),(186,569519521424225367597751271558),(187,106114147401768),(188,9335083925124684783689),(189,14362673192),(190,123709152665801),(191,13490257960),(192,968387732761280617),(194,1013430327178879111),(196,99135717629532080812924953),(202,4095636594410358423596),(208,693272718940605442248134565896),(215,67102135271649454511538321),(216,1139535514053419196),(220,968382234062151812),(222,139102583783488),(225,1148545462221480112),(226,139103321718937),(229,89464311009554755215458329),(230,1396185707164606511),(231,125907571744921),(237,126457260343401),(242,13208337187765825708079),(243,463910897484767239),(244,138553901777001),(245,10847144907794660253702),(248,1035937877672665142),(252,7647018130941633363885791708913672),(258,1441221704109383721),(259,140202430685341),(260,16845930644),(264,14497234965),(265,981900731069595794),(266,140203236532443),(267,7342659925882862485639),(268,89464348038143194538647559),(270,77078282337941882249027756),(272,1031444175932506318),(273,3910984495092619116572),(276,14647043593583743614985),(278,12483674284),(282,1148536115432775837),(283,1035937875927834652),(285,123709488013469),(286,8560262142083443753095),(287,17047003262),(289,1040457421426327606),(295,4427079055773437575769977907059195750673072132),(296,9335115476716328812708),(297,14094960859603549274190),(299,8191327264453851922564),(302,9408852906269715611783),(315,468426044131958809),(316,1013428677843878047),(318,123709555400911),(322,11275001896),(323,139103724937380),(324,14647012062339038109700),(327,99143871166973854233985028),(328,1144040762612105321),(345,8043708269824212246660),(356,12101532537847171063878),(357,479138676269290048863062506744817391812612),(363,116011832492164),(367,1396149423549374502),(370,1035937875659399192),(374,140204712517791),(375,1777731),(383,1720444884026400823),(385,8449622215535122186399),(386,139100905914525),(388,106115557138460),(390,108210962388052655999623236),(391,1035942826683719814),(392,1720444884026351671),(393,99135754459968181027012613),(396,57176282546196),(409,67103315912816914783772817),(415,106115691282591),(423,105015642783903),(424,140200551833772),(427,3547457),(428,4899495977),(432,1035950524204638342),(445,108311694327940),(447,116008275722372),(448,124804368744580),(450,178125984538628),(455,8560320698774204096645),(459,9371914350785645805694),(462,118760410620051),(464,1261048030455603207),(481,972885281450541188),(487,53171269930242354252782666467992838150),(493,7647018130941633363885791709044761),(496,9408879935014238273736),(502,14647376863807211249673),(505,15053020595190753755202),(507,112709740839044),(509,113809252466820),(511,120406322233476),(516,10920801280799883427865),(519,8449613206687204286623),(520,68916520251368112685056157),(526,108312969494662),(532,65894427130826514845212822),(538,1585336894332993567),(564,139103590424753),(573,1040457422635385037),(576,140204712845519),(600,14429888665),(601,1585336894333091871),(605,32039965719552235623956508),(612,119688342092277903713206338),(618,2555846082063747991168796903096350),(637,1144037465621446814),(757,9408965503956914069638),(761,1148548762098712766),(762,1751936540138848260),(763,11437553313091718209561),(765,1787965337157812228),(768,1823994134176776196),(773,3547447),(777,140202833731774),(778,3547409),(780,1585336894333083677),(783,3449113),(784,16980123822),(785,3514649),(786,3547417),(787,3350811),(789,1040457421158785193),(793,3350821),(799,3547433),(801,14352044320389790793794),(802,1783483730447679532),(803,14499618272979467206722),(804,1819512527466643500),(807,12130544221903226470881691335905116169),(809,123709555335328),(810,1441221704109490207),(813,207262103035942),(822,3318085),(828,3514697),(831,14942340130748496445506),(832,14610298737421724516418),(834,756685010740740136),(835,125354124558468),(839,3800421132487614603289),(840,3514711),(843,1148548761762881695),(847,3514721),(850,3383655),(853,138548264091780),(857,1035941177416278183),(859,963850593599782998),(862,1441187618913329169),(872,9335115478367810846884),(883,1441187617906696221),(889,548888),(895,684627416702812184),(936,14942159953224739758086),(938,1008886589873487968),(940,139101979844796),(946,99139665507500474692583432),(974,125357748715625),(998,15237582618668124790857),(1005,1071984270032773325),(1009,57178967228476),(1046,12618009843414641926169),(1047,3383639),(1048,3383607),(1049,2547993),(1050,154485544902678),(1052,1013428127551529110),(1053,1071984270166614182),(1056,65892360838755939798630540),(1057,15101313225),(1059,16846094484),(1063,3383679),(1064,689133764974657566),(1067,69824827285535),(1068,118210654806169),(1069,972892981723308165),(1072,1134995623226376222),(1074,1139540459775164573),(1075,17114833084),(1077,17114833125),(1080,17114136616),(1085,9298285031266909667358),(1086,1139536614974365892),(1089,125907236135081),(1092,8191327264457543114887),(1093,1720444882952658999),(1095,9334836215053907296401),(1097,15235317908),(1098,109413554888838),(1099,16980418748),(1103,945866436022542470),(1108,160531986292740),(1109,274853518764904977228000968708),(1112,2629736),(1118,14905446628856040898589),(1119,227055460081686),(1121,1396185707835744294),(1124,1044961022799585444),(1128,1441221704109391903),(1129,140204713033950),(1131,5829855722268025618455),(1132,139100905971886),(1136,1441221704109449264),(1138,1144031963700273247),(1141,130857454665901),(1143,1071984268556165296),(1144,153941761531912),(1146,1261030437330010129),(1147,1017933926738911410),(1148,1071986469256175665),(1149,106115019227160),(1152,1139538264443338916),(1154,756683907134595081),(1155,1044962122311000230),(1158,15101255876),(1159,1261038134985170951),(1160,2398355975300804935697),(1162,139101174227101),(1164,7969961829224622252167),(1165,1044961022799282309),(1166,1261048030589820950),(1169,15237582615368918556697),(1170,62870636653085369849487502),(1173,1585320400316342301),(1174,14094467093),(1178,8080520668986331078804),(1182,193520556818509),(1186,17614157431096058850378155918396276740),(1187,1148557007630278815),(1188,1013428677844263072),(1189,125908712800453),(1193,123709958054038),(1194,126457259827241),(1196,1044962122310688903),(1199,140203706310846),(1200,140204511650014),(1202,8302021240249378193558),(1203,2435096331165020241924),(1204,127008962560166),(1207,140203236270257),(1211,139101174472878),(1217,140202632118431),(1218,140202833805519),(1226,252559716987521837668862312452),(1228,1139531116677685405),(1230,1396149973036507155),(1232,1261038134314082312),(1235,123709958062285),(1238,8032705751221024315005589015511069),(1239,118761350144157),(1240,13490135173),(1241,1720444883154100286),(1244,1441221704109482013),(1248,869283249304879120),(1251,210015244132399),(1252,58035376132517817715196052),(1261,3088713),(1263,1612345848115683335),(1264,13209454081026391023695),(1267,1135029716073299998),(1268,1148545463832150192),(1269,140203236565158),(1272,8523395679382683246727),(1273,14430052500),(1282,14430011540),(1285,99135754568056224505602065),(1288,1148557008100057269),(1289,122060220711062),(1290,118210654806173),(1291,57178967212080),(1292,7932955736241568268447),(1294,1396146123605008409),(1296,812173298511150850569280888840),(1299,10920936392637465042952),(1301,118210990350469),(1309,1950128462002315286),(1310,118211594526921),(1311,14430085321),(1316,12101951378659562012680),(1317,38387195238940657437827097),(1318,14698610884),(1321,122408425186410819356295234),(1325,1697904892972556313),(1328,7564011834922329342097),(1329,17114833101),(1331,972895731106570390),(1334,106397573658627413702680644),(1335,1396151622303997977),(1337,1396172513696210991),(1341,1585320401457192977),(1342,16980590821),(1345,4685941425712683999273),(1346,1049447026616762533),(1347,14698446996),(1349,129757876101284),(1350,1261030437329993745),(1357,15101255828),(1360,1540278906014588953),(1361,2545947935142031040518),(1362,106397573658627413568462856),(1364,99135754491495030840434713),(1366,262474118076930293647676858374),(1368,140202632265903),(1370,14905541226988472623148),(1375,123709957595281),(1377,106113073659928),(1385,59847953106111429574983815),(1387,140203236565190),(1388,1139536613296603300),(1395,129757876101316),(1398,9408979025751919280321),(1400,999917878962176135),(1401,9408974510595741392935),(1404,123709555318944),(1407,1139541011276013700),(1409,1261048029516054545),(1411,138553096519884),(1413,8191322758109539254407),(1416,981897982156013608),(1418,140200551743647),(1429,869299194305134752),(1432,115461677083684206663426110),(1434,4685909891719199383577),(1439,1139536614974202025),(1442,170435509936150),(1443,6752310067929776644246),(1444,8560226109437797523465),(1445,70125372315538792245166215),(1461,1139536613296578748),(1464,981897982156275784),(1470,139104060399804),(1473,67102135271650004401569934),(1476,2576128490155799620174094575067180),(1483,139104060465340),(1486,126459139653737),(1487,124809201172684),(1493,57176282529800),(1494,40134926082068),(1499,846764701413154949),(1500,67103020796430335752716433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696219 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x249405b8047061d 0x9a043c0b10126 0x63a049c0b1061e 0x10d4398833f02b2) (w 0x2fc21d845701a2 0x21c0498047009e 0x59414a800d0366 0x4dc0bf87710162)) (q (w 0x1b0434f86790732 0xb62006c1770b8e 0x2cac132830b03ee 0xa540d483490146) (w 0x1da2023c5930456 0x11c398803b0192 0x19e40b281370c42 0x1df40bb85c70d82))) (q (q (w 0xe64006817f0ee2 0x2edc0738684801b 0x24e26680b4808f 0x12a45888a630ef9) (w 0x19e416484ba816b 0x1dfc05a816b0d82 0x1dec3b680390126 0x1dac2e386c10d3e)) (q (w 0x1df201cc399001a 0x10ec01380a3060a 0x1cc40ce83c70a12 0x2854000402784ce) (w 0x14141e883830147 0x11c1798a17004e 0x4dc01c8731033a 0x19e41cc81650d3e)))) (q (q (q (w 0x343b585c70d82 0x2013c3bd076e 0x94c3bf4039912a 0x141432380370d5a) (w 0xe0c24283d114da 0x1db401c8a0508e2 0x1ae4427852d0ef6 0x19e41cc82c90d3e)) (q (w 0x11841de85c70d82 0x9c38a877d096e 0xfb41ea402782f6 0x28142648383083a) (w 0x1df44e489470efe 0xe643bd876d05e6 0xef422085070cf2 0x1b0434f80270a16))) (q (q (w 0x11e09b800d0b8e 0x1ddc4a3806d0009 0xe402387e30efa 0x1dac39883bd0002) (w 0x1df2023c17b001a 0x12cc3bf858f11a6 0x9c28384bd008e 0x9e2e386c10d3e)) (q (w 0x120401b8a6302dd 0x20b43b9877d008f 0x1dfc35c882f0732 0x343b585c70126) (w 0x26205ac76d0ef6 0x24ac33f84d50bc2 0xb6c11281ae816f 0x26bc07b8489111e))))) (q (q (q (q (w 0x1dcc23080b70e2a 0x14d44f08001050a 0xd5c1cc877b0eda 0x1a7c35c86a50d86) (w 0x1cc43b585c70d82 0x1dfc26084bd0efa 0x1de409b8001128e 0x1b0433c8165004e)) (q (w 0x1cc41cc800d0b8e 0xa143b9877d016a 0x51c0ae86b2816f 0x1dfc18f800501fa) (w 0x251402380990632 0x1dec3b684b70cfe 0x1de41e38399026e 0x1a943618357004e))) (q (q (w 0x1df405a87310d72 0x141c49e82850ee6 0x1a7c05b8509087a 0x343b585c70d82) (w 0x5c2002c05900c2 0xda4588831f085a 0x2e41338063012a 0x1c540ce8999017e)) (q (w 0x9c0588055000a 0x5943618357078e 0x2d439883990cf2 0x10ec14287730efa) (w 0x1b0434f80b70a12 0x2884006876b0b8e 0x18941cc82850ee6 0x171c36086790d86)))) (q (q (q (w 0x3611d8000800b 0x2b9a013c0f70001 0x260a023c5751296 0x13c4588406389e6) (w 0x2d6001881a812b 0x29e0f080a70b8d 0x2de1cf854d02c5 0x205cc2cf0001)) (q (w 0xabc00040bf860e 0x39e074800081a3 0x2074c2a90001 0xaac00040f781f2) (w 0x51e168800081f3 0x20acc2c30001 0xa5c000415d858a 0x59614c800082c7))) (q (q (w 0x20b7c1d10001 0xa9c000417183aa 0x61e156800082ef 0x20c5c3170001) (w 0x2364000418d90b2 0x6464d78000831f 0x2072c0e50001 0x272400041939422)) (q (w 0x69620880008337 0x20d3c85b0001 0x73c00041a98612 0x6d625880008367) (w 0x20dbca2b0001 0xcc00041c9913e 0x73e47d80008067 0x20e8c62b0001)))))) (q (q (q (q (q (w 0x2cfc00041d5871e 0x226044800083af 0x20bcc1790001 0x1b400041d9873a) (w 0x37e06f800080db 0x200fc01f0001 0x4ac00040c7818e 0x3c607880008257)) (q (w 0x2011c0230001 0x47c000407980f2 0x5160a28000823f 0x1ff2000c14f0001) (w 0x5942e2407980f2 0x27c5c4414f8ba2 0xbdc0b68a8d1222 0x4620b6c4b9096e))) (q (q (w 0x1984331882f0c3e 0xd9c3738ab48233 0x131433f86810232 0x40a08cc4b9096e) (w 0x191402b85fb0ea2 0x81402f8325156a 0x1a404f83670dce 0x5f2034c4c50232)) (q (w 0x1fe03f809f88c2 0x34c230849b0061 0x1fc24d84611232 0x4d4014842880ff) (w 0x52069c49b0212 0xecc24d883912ca 0x1fc23080d28207 0xa400b407f813e)))) (q (q (q (w 0x27c24d80cb1072 0x1fc270884281a7 0x494081407f81a6 0x26c4071846f06f6) (w 0x1fc04f84610936 0x1fe230849b08e2 0x243204fc54d0b8d 0x1fc2ee80a915fe)) (q (w 0x1ff40b987aa81a7 0x6f2071c8070e92 0x40e056873702e6 0x56c32987590565) (w 0x1fc05481ad12ee 0x1cd43cc8495121a 0x1e8a081c1030f42 0x38c08187b70192))) (q (q (w 0x1f0416380228207 0xcdc08180030f56 0x40e123832f0676 0x243453380291295) (w 0x472084c461092a 0x1584291411980da 0x14aa092c3890aee 0x1ff209ac56502de)) (q (w 0x196c2e3417381d6 0x47c3fb854f03c2 0x401d873f067e 0xc7c3b987ff0fe6) (w 0x5f63d0836d00f2 0x1b9419c883511e9 0x6b40dd873f0296 0x48203cc7a100f2))))) (q (q (q (q (w 0x2dac3fe41218aa6 0xdbc39181210fca 0x1cfc3e487f9033e 0x11a43fe419f8076) (w 0x40cf817306e6 0x1dcc0be80790fe6 0xd2000c7ff0f42 0xf0a01ac0150896)) (q (w 0x8f203cc38b03b2 0x69a01ac03508a6 0x1e20b9c1d50b7e 0x15840b9838b006a) (w 0x2c1a01ac38b149a 0x1df203cc44b08a6 0x1bac063800f0056 0xe2c03c8a8701b2))) (q (q (w 0x3645d5402b88ba 0x153c2df806501c2 0x148c38187730dca 0xac2ba800301e6) (w 0x125c2b081b30716 0xba015c45d006a 0xe2c0158ae70aea 0x15d409a402b8ac2)) (q (w 0x2ac4116402f8716 0x173c58a84b502be 0x131426388230e92 0x12f401787fd160e) (w 0x112c229843b0a12 0x125c1c5802b1106 0x43c5a2402f806a 0x1eac3fe870f043e)))) (q (q (q (w 0x4d40ac8ad90b56 0xbc351860b02de 0xf8c2b081b30716 0xae01a84970056) (w 0x84a017c06f0c39 0x201a032c46508c6 0x1e624b806f81ea 0x114c22580650056)) (q (w 0x1e2015c035093e 0x2d2a03cc035093e 0x10c15f407b80f6 0x85a021c3e9008a) (w 0x5c42954045809e 0x3c13b404f8af2 0x1e438784c50aea 0x1ff207ac1b30aea))) (q (q (w 0x57e01a84970aea 0xd424b80f50ff9 0x3343e040f58aea 0x1c3c0e888171496) (w 0xe2c2ba80f502be 0x4d407ac0790366 0x2d2429c41358716 0x1ae431f86a5041a)) (q (w 0x153c0f085c70d86 0x29a0afc7730fee 0xc0bf88170a9e 0x4d40af80030e1e) (w 0x3d4573852b038e 0x125c2b081b30716 0x2a053c02b006a 0x6cc387800f0046))))))) (q (q (q (q (q (q (w 0x1ff2005c00300f2 0x125c05387ff10d6 0x2e005800f806a 0xfa2011c59512bd) (w 0x125c1b081c30436 0x1584015807b006a 0x2aa07ac38b0016 0x1ec00c843904be)) (q (w 0xf7c07a838b0ac2 0x2c542ca802b006a 0x661c5800b1106 0x8c00c85eb07d1) (w 0xac01a849700f6 0xe2c28c85b90016 0x52c46b40198ac2 0x1ee06c88928047))) (q (q (w 0x8c41a870f0276 0x2ae001831f162a 0x3c00181b30e1d 0x4ec017831881eb) (w 0xc07a881700f6 0x2ac05e80230a32 0x2e7c1c5800b1106 0xd424b80d50032)) (q (w 0x1e400784c70366 0x645cf80bd0e92 0x3c055800301aa 0xd424b800b1106) (w 0x2c0b7838b0366 0x3c00180a71046 0x15840b788c8801f 0x1eaa005c00f0016)))) (q (q (q (w 0x125c007c7a10006 0x10a005c0350016 0x5b40344019808a 0x1df43e086eb0e56) (w 0x48c38787fd1036 0x6fc21c88410b0e 0x13ec03a8041012e 0xd3c1f4823f11ca)) (q (w 0xebc177831f06a2 0x1942ba837f0032 0x148c09281d508ca 0x38454381591192) (w 0xac24f81b31126 0xe2c2b0804f00f2 0x125c00581630192 0xd3c00c4023806a))) (q (q (w 0xe2c2b0804f0056 0x62017c00b02c6 0x1d24077882306a2 0x1ff407887c1005e) (w 0xd424b81b30e1e 0xe2c2b0804f0056 0x8c00581630192 0x148c0c38b968017)) (q (w 0x15841c5857515b2 0x2c42005c00b0046 0x76c3ce818108f6 0x11c406582568033) (w 0xa40c284d70062 0x1254230807f0032 0x3f4108813a8047 0x8c2e386c30c4a))))) (q (q (q (q (w 0x125423081b50dea 0x8843bb402392a6 0x118401184dd09ae 0x252011c17b092a) (w 0x276c505402989d6 0x643b9402b8b8e 0xcc3be4019850a 0xc60758896805f)) (q (w 0x26b2019c7770efa 0x4fc08a8229097a 0x1da4312869f0e62 0x1436186c10126) (w 0x1db43bd85c700ba 0x1060a28286806b 0x1e740ed80190aea 0xfc3b240198efa))) (q (q (w 0x36c01a8139022e 0x1b0433c80d901ba 0x1184017871500ba 0x171c04982850ee6) (w 0x1dfc019876b0032 0x1dd43b8877b10e2 0x8b201ac76d0046 0x176c55a85cd045e)) (q (w 0x7d43bc818f0132 0x19fc3428ad303f6 0x30c21e83cd0122 0x45c28484570af6) (w 0x241402c84bd0052 0x4c418c805500c2 0xd40a0892b022a 0x1a9434f87310c32)))) (q (q (q (w 0x24c3b483570c4a 0x1436186b90d82 0x1dfc00c85c700ba 0x1dec019876b10e2) (w 0xa143b984610eda 0x8c3ba87710efa 0x1bd2002c02f0e2a 0xa143b98005036a)) (q (w 0x2343f1400582fe 0xad401e82b68033 0xa655a83668047 0x16a017c18b0bb9) (w 0x438140338aa6 0xac406980cd0006 0x607588670172 0x2d1a014c8bd0051))) (q (q (w 0x45a01ac13303ea 0xa2407d403f807e 0x50409d892b00c2 0x1e82021c6230d3e) (w 0x1f8a02ac001015a 0x22c435e40598662 0x16439f81ab0dca 0x1ffc17987e50aa6)) (q (w 0x140c435889700f2 0x18643580fe80b7 0xbcc3f285530fc5 0x2bc44b8079000a) (w 0x1843ff832b0fea 0x1543da85030f42 0x1cfc181820880c3 0x154c5d6805901b2)))))) (q (q (q (q (q (w 0x143f287030b96 0x2bc03c81c514fa 0x1ffc02a87b50a06 0x1202cc2f310d6) (w 0x1543da80af00b6 0x1562ba85dd00b2 0x68c5dc40598fea 0x1960b7800480b7)) (q (w 0x163c1f0896f11dd 0x150a034c55515ae 0x55203ac10f168a 0xc7c52d82bb0732) (w 0x163c08780750be6 0x34203ac6c30c16 0x1b43a240798072 0x1ee002854f0e86))) (q (q (w 0x1cf2046c0d91535 0x2192048cbad0016 0x10ec13385b10b32 0x2a1439e8aa90812) (w 0x28c00583831296 0x62c5be819b038e 0x18fc2ba80d9000a 0x171c36086790d86)) (q (w 0x25609b80030e7e 0x1cf448e89df022d 0x1c4c02f80db0016 0x1ae431286a5012a) (w 0x37c2e387450d86 0x2343a0811d0232 0xd8c0b182b101b2 0x14001873f0e72)))) (q (q (q (w 0x24408e407b80f6 0x3a454d408d8006 0x2343a0809181a6 0xc39f800500f6) (w 0x1a1a03dc1590e92 0x374067408d83ae 0xd643e24095975a 0x63400186b6812f)) (q (w 0x1aaa04cc6ab06f6 0x21f45b840a78006 0x12055c11d175a 0xfec1c080ab011a) (w 0x26437f83f707fe 0x1aac1bd890d0eaa 0xdfc49680a70d6e 0x2e4561408d86f6))) (q (q (w 0x29e2e48aec8133 0x12055c5630009 0x157400240ad8ab2 0x32e0668004815f) (w 0x12066c2930009 0x1cc00240cf84f6 0x34e0ac800480e7 0x1206ac1ed0009)) (q (w 0x74c00240e183de 0x3be0a3800481d3 0x7f2002c21f0009 0x8040ff40f58402) (w 0x3fe10082da81f7 0x149a045c2010115 0x96407a412380ca 0x48e055812281eb))))) (q (q (q (q (w 0x15c5d68aa3027d 0x204202bc06b0342 0x4ce3f781258016 0x16c209ac00b0fdd) (w 0xe44295413b8156 0x3a448d41418aee 0x1f9a056c0ad0a32 0x200c400854d0016)) (q (w 0x59c025819881d3 0x2f409785d11426 0x21ec4f3834d046a 0x2812009c0130e92) (w 0x2fc068404b9296 0x18c43d81710b7a 0x20cc08340bd8306 0x3c405e8749143a))) (q (q (w 0x205c1e381e11022 0x204205ec04d0132 0x2bcc50e40818102 0x41c30e88311022) (w 0x1d244f38156817f 0x2641e380be81e3 0x2f404087ab01e2 0x2c0f440818266)) (q (w 0x38448340bd9022 0x19429540bf815e 0x9740ba40f18156 0x3c2099c98509be) (w 0x1f6a0a2c94b0aee 0x23ac10e41478aaa 0x1eaa0a5c58f13d2 0x2320aac8170d1e)))) (q (q (q (w 0x4600b80150022 0x6b413c401595f2 0x53400a4017892a 0x18a00ac4951292) (w 0x42027c0ab009e 0x1154008406389d2 0x25842dc814b02c2 0xca0a6c21509be)) (q (w 0x96c07d403383c6 0x53e0a7822c82af 0x55a0acc16511ed 0x298c03140498092) (w 0x14407a40638902 0x2e438340f593d6 0x51c00841578f72 0x2c2a0a3c58f042a))) (q (q (w 0x93c340412f825e 0xf344788a1282bf 0x19c32741618732 0x59e0f288bc82cb) (w 0x57a0b6c037018d 0x54428388bd003a 0x24ac25a84d50cfe 0x12a42e782070e56)) (q (w 0x1fbc23084790bbe 0x5463a486251036 0x15e409580e50639 0x113c34b813b011a) (w 0x5440088595025e 0xe0c50586eb019a 0x2ac02783950282 0x29cc0f389e100ca)))))))) (q (q (q (q (q (q (q (w 0x1a7c53787491022 0x1b0430586a50cf2 0x1fbc2e386c30d72 0x118405e88170f56) (w 0x13e0b680370012 0x1603280ab0009 0x7e44b381610625 0x1894230813f1756)) (q (w 0x33636086790d86 0x13c095c037100d 0x13e01b87c1024a 0x125c57881c90915) (w 0x32c027412588c2 0x47c070814e809f 0x2044070c9eb0a32 0x34c01b8461009e))) (q (q (w 0x4cc057814c809f 0x1184027807f092a 0x21e0438114809f 0x2eb448783cf0199) (w 0x1b0c31283570aa6 0x1eac027806b0182 0xdc063881b0f82 0xdc3f740af8012)) (q (w 0x22a410c40af815e 0x19bc2fa86330066 0x35c01283850cd6 0x18fc09f8161018a) (w 0xf6c36184410c4a 0x4640608817175a 0xdc06387dd00d6 0x13c23084790aa6)))) (q (q (q (w 0xcc0c987ee8067 0x4c0404033815e 0x3043618625020e 0x11e408e80a70fde) (w 0xcc02785df0132 0x26408e80a7009a 0x13c2ef84790066 0x2a6a009c12b024a)) (q (w 0x1254230825d0072 0x18c009c0130226 0xcc0a288108067 0x4c27784e90022) (w 0x4453180c68067 0xde00984ef09d2 0x2eb406c804b0239 0x13a42778479006e))) (q (q (w 0x201a019c0330026 0x13bc274801114c6 0xce00984df0066 0xcc0088a630fdd) (w 0x28f400984ef09d2 0x13bc274801108c2 0xbfc08840138026 0x15d436840338ad6)) (q (w 0xde2a58b9d03d2 0x29403e84f11705 0xe60ce8131089e 0x4ea027c24d0329) (w 0x13ac00840638aea 0x206278840e80fb 0x119c27580870665 0x9f40084087833a))))) (q (q (q (q (w 0x5a204cc9a702b6 0xafa052c4d709ba 0x2c408a85c30092 0x125405280988093) (w 0x4c402481968133 0x77c4e3820e814b 0x21c14681ae814f 0x23ac1a8408789d6)) (q (w 0x1eaa057c6130b2a 0x1c1a058c74910ae 0x10a063c7010016 0x2ab2021c2b10012) (w 0x12f40fc40238046 0x3cc40b40cd94f6 0xbfc00087bc81e7 0x15ac088881f1036))) (q (q (w 0x4e40a4828e8003 0x2a40dc8108820f 0x111406640a9921a 0x1e8400987ac819b) (w 0x4fc01f83d48213 0x208c00987fc807f 0x7741cc89688227 0x71c1c1820d01ae)) (q (w 0x154c2ba828715ce 0x304361863f00d6 0x1cfc009874a8233 0x1f0c00987b4824b) (w 0x1a7c03380cc8257 0xe8c14740cd8d82 0x191433686010452 0x1b0433c854d0c92)))) (q (q (q (w 0x20c33f412f813e 0x20e495861914a6 0x3d2023c127008d 0x15542268143015e) (w 0x4c3fa40af87c2 0xd3c50c40f59026 0x1ecc064879e8267 0x44605a81108273)) (q (w 0x201205ac0b50ff1 0x40c2f240018002 0x2a43f441038b12 0xc3f240a98f3e) (w 0x1f6278807c8277 0x5063f280130fe1 0x50e39680130e45 0x16603780590ff9))) (q (q (w 0x1134271814b12c1 0x14bc17f406f828e 0x24d45308010828b 0x204c5458818828f) (w 0x52e2a98a828293 0x8b425e825900b5 0x1734598888b027a 0x5dc42885db0b96)) (q (w 0x146408f82870112 0x1b940a580f30aaa 0xcac049809d0e7e 0x3c05a81370de6) (w 0x1b0c1ab857500b2 0x5742e386b9109e 0x4ec2a980b9037a 0x7c00180ef0366)))))) (q (q (q (q (q (w 0x21ac3ff4059836a 0x7c001805900b7 0x62c2ed401f836a 0xc442998a4880b3) (w 0x88c461812302ca 0x644ce85c1138e 0x213c33c80d111c2 0x1b0417983570c16)) (q (w 0x1743f186c30d72 0x206c3ee854d013e 0x2c3f7801f0e1e 0x22603281130656) (w 0x48c4a581590459 0x146408f8127017e 0x224013872a813b 0x2740f4881700ba))) (q (q (w 0x1ff440d801f0e1e 0xac407f800b0226 0x12a044c01f06c6 0x4c40368039010e) (w 0x45c318808e8073 0x1cac02f86e70106 0x1bac09f80c50072 0x189431f869f00f6)) (q (w 0x24c06680d906ae 0x1ac5d686c30d82 0x7a440b80d30b8e 0x1f7404487ab00da) (w 0x44c00f870f1036 0x2c3f787fd08c2 0x27c3e686b88073 0x2c23c80f30fde)))) (q (q (q (w 0x1c3c59a800f00da 0x12e01c8479003e 0x2b5c05682d701c1 0x1d4060405180a2) (w 0x2b5c21680510aaa 0x1c3c05b80f307c2 0x208c01c8479003e 0x12e00587ef0096)) (q (w 0x1ac06b8aa500ad 0x189433c869f01a6 0xe7c04f86c30d82 0x3c03680f303d2) (w 0x1f7400587ef0096 0xe423c801f0e1e 0xadc4ce810c8073 0x182c31288e1039a))) (q (q (w 0x171c3f186c306ae 0x154c04e404b8656 0x4ba028c7ef017a 0xbd402f8bad01b6) (w 0x6440b80d3138e 0x1b419888d10caa 0x38c1ab8625109e 0x12c36186b90f56)) (q (w 0x1cac3f780510b8e 0x1ff4089800d00fe 0x7c40d87dd0e1e 0x1502006c039100e) (w 0x1a442c38aa10732 0x146415b8659000e 0x2ac3f780b701e6 0x43c19584790016))))) (q (q (q (q (w 0x6600f870f001a 0x1fbc03780b701e5 0xe4403800b0156 0x7c387800d08f2) (w 0x1ae200cc0191046 0x55406080af0142 0xe4403800b0fde 0x7c387800d08f2)) (q (w 0x3a00cc0190562 0x11e400c803981a6 0x94083404b801a 0x6245d6839f027e) (w 0x19e4361862500d6 0x12c09a85c70d82 0x3c03680f3017a 0x1c3c00684790032))) (q (q (w 0x1f02006c7dd003e 0x40200cc00d0196 0x182c230881b019a 0x1ae442780a703c2) (w 0x1ac51381cb0462 0x9606086c30c7e 0x1d240128017100d 0x182c3e081e10bee)) (q (w 0x51a00bc0c10d86 0x6a437589c1004e 0x48406687490e56 0x118440d87dd0076) (w 0x268443040258182 0x49c0128807002a 0x1b0c3128017102e 0x1fbc028806b0182)))) (q (q (q (w 0x343e0870f0016 0x6400f81130ffa 0x5600687c1009a 0x12f45818abf0dd5) (w 0x2c449188bf100e 0x1b0c35c88230c4a 0x1fbc0aa80c100d2 0x1eac08780cb0016)) (q (w 0x343e084790192 0x3600f870f002a 0x20c038816706d1 0x32c37d40158656) (w 0xd5c352869f002a 0x1b0c35c86c10dde 0x1c242dc85c700b2 0x274480870505ca))) (q (q (w 0x19404c85750156 0x4c388870b0de6 0xc381800b0e02 0x1be200bc01f001a) (w 0x5e00f801701a6 0x20c442781450569 0xdc17980710cc2 0x1eca00cc32b00ba)) (q (w 0x16439080190196 0x27448087eb0b72 0x5c03285750156 0x1fb400680030282) (w 0xe840f540198016 0x1a7c04182b50c72 0x15340bc88310c3e 0x198c332823701d2))))))) (q (q (q (q (q (q (w 0xcac1b387e30cc2 0xa3a012c2b10012 0x1a041cc866b0452 0x37406d84930c86) (w 0x4a418686191256 0x19e434f80430102 0x1ae436087370d4a 0x1eec3db85c70076)) (q (w 0x9409687bd010a 0xac4004800b08c2 0xe541c1809d0132 0x63c12382f300b2) (w 0x24042dc85db01d6 0x1942ba80f10156 0x10ec2c38062804b 0x124c1cc83d10a6a))) (q (q (w 0x2041cb86a50cf2 0x27c09286b90d82 0x4ac0a482910166 0x63c06780eb004a) (w 0xe0c1ca85db05e6 0x27448080f10b72 0x19400185750156 0x64005801308c2)) (q (w 0x1200cc017001a 0x1606780d500e6 0x8a40a9801d007d 0x18641f986810c4e) (w 0x24c3f183251256 0x1a7c33c86c30c4a 0x23406187990d82 0x1a9433c830d000a)))) (q (q (q (w 0x33435c86c10dba 0x1c643d181f1013e 0x243cf87a70212 0xbcc075818f01a6) (w 0xe0c1ca80590bb6 0x27448080f10b72 0xc04c85750156 0x444005846100ca)) (q (w 0x1600b800d0032 0x34002800b0275 0x1cfc17687fe8033 0x1a7c0de8a6f002a) (w 0x63c1ab860b0d4a 0x1b0c35c86c101d6 0x153404f85db0e46 0x3cc2dc85bf0322))) (q (q (w 0xa1c48087f3094e 0x7c03085750156 0x143e480b500ca 0xf1c158800d0006) (w 0x1401c80170032 0x15d40208046800b 0xac41b180fe802b 0x5c01887b2802f)) (q (w 0x14006801f0016 0xb405d81c08033 0x22c07d80e504aa 0x124022830f011a) (w 0xe540408115014a 0x4cc1a7813108c2 0x58c06f8a0502c6 0x11b40408af0803b))))) (q (q (q (q (w 0x39c07b808d08c2 0x9407c8250804b 0x3dc0468035031e 0x24c03d801d01ce) (w 0x4442ba81390192 0x1f9c00181410f8a 0x2a42e3879f02c6 0x31c005824312aa)) (q (w 0x340028019003e 0x52c01886fa8033 0x4c38880150e12 0x20c3738028802b) (w 0x1bc400e80270dde 0x73c37d8093040a 0x1c4438586f3078e 0x1b0c1ab85030026))) (q (q (w 0x154c2e386c10d3e 0x3400a86f900da 0x5600f80050032 0x7c00a80990e09) (w 0xac407f4015801a 0x7403d40258062 0x46428183c7003e 0x2eb406c8363001a)) (q (w 0xa60028019002a 0x1b9c45e8ab50fc5 0x1a7c1e380970106 0x1b0c1ab82050d82) (w 0x3fa016c5530b8e 0x25c1b180930052 0x4442a985c7078e 0x340028019004a)))) (q (q (q (w 0x17c1654035803e 0x314082802f0e36 0x25c2668bad123a 0x1a7c3618625078e) (w 0xbe2a985c70d82 0x1cdc5d680d90039 0x140c1e38799005e 0xd408c80250aea)) (q (w 0x7c01280310222 0x3400c8005002a 0x62c04a8142803b 0x2eb406c80d105e6) (w 0x1eb409581630052 0x444018801d047e 0x34001801f004a 0x541e380970026))) (q (q (w 0x1eda00ec0050032 0x102200bc0170062 0x71c28f8aa911f2 0x3441c1894b0b32) (w 0x62c0518b7d10ca 0x9606f85750aa6 0x17c37389b9025d 0x36406280250e4a)) (q (w 0x25c0358bad027e 0x18fc3128357078e 0x171c36086790d86 0x200c00988090aa6) (w 0x960b180990232 0x1e8c01280c90f6d 0x20244018103002e 0x400f80990232)))))) (q (q (q (q (q (w 0x171c35c884f003a 0x1400c8553002a 0x600680030026 0x1cfc391891501fd) (w 0x1c0c158803b0242 0x162009c0030f92 0x2eb439180d9108e 0x6f200ac003005a)) (q (w 0x4c00780150192 0x2d40018703000a 0x129c006813b0aea 0x140c00f80010016) (w 0x34001800100b6 0x1402a87f2800b 0x600680030002 0x1fd400081b50e0d))) (q (q (w 0xec3d240038002 0xc00087430002 0x232002c0011002 0x2e0db84971112) (w 0x2a006c0011021 0x27cc51f80e700fa 0x1fa401586e88017 0x107403c400f8002)) (q (w 0x2e7441d854713e2 0x12f42c3800f0a96 0xb7c03b831103ba 0x271c01982330446) (w 0x182c42788e106ce 0x118436186b906ae 0x41c1800b0656 0xef44ac8052801f)))) (q (q (q (w 0x44046809b0362 0x265408d801b0042 0xad407e810b03ba 0x189430a8a3b133a) (w 0x171c2a5832b0c16 0x1074068401184d6 0x161c2a089f10b82 0x29ec17f8399097a)) (q (w 0x19ec35186cf07a6 0x4e222838308c2 0x4c1ab801111c1 0x2e7404f844500ce) (w 0x171c3f486e90a96 0x28c0d2819d001e 0x9c072818b1332 0x2c230811d02d6))) (q (q (w 0x174393400f8002 0x171c35c884f0066 0x8c15a40118002 0x13a009c32b039a) (w 0x182c00386cf1366 0xd9c11982f50026 0x4406832b11c2 0x37401e88aa800f)) (q (w 0x267415a82b705fe 0x1994418884f0086 0x20343f480070cc2 0x445ce87270a5a) (w 0xcac005800d001e 0x243d28001023a 0x1fd400280030002 0x200400087b90002))))) (q (q (w 0x57438340038002 0x47406940058002 0x20040018001000a 0x1606580038002) (w 0xc1b1811d02ad 0x44008001000a 0x1600080ec8007 0x2443fa40038006)) (w 0x440880010006 0x3b407a4003800a 0x30002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h60 h64 h81 h92 h106 h110 h120 h123 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4133 u50 50),(R u1 Z3 1),(R u1 Z3 1)⟩,Z989,(R u101 (R Z1904 u69 69) 101),Z3325⟩,⟨Z180,(R u120 Z1218 120),(R (R Z2195 u44 44) u59 59),Z3665⟩,⟨Z515,Z1532,Z2434,Z3928⟩,⟨(R Z723 u110 110),(R u101 (R u65 Z1704 65) 101),Z2796,(R Z4034 u26 26)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4161,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1049 21),(R u37 Z1970 37),Z3436⟩,⟨Z333,(R u121 Z1280 121),(R u106 Z2262 106),Z3763⟩,⟨Z545,Z1554,Z2586,Z3949⟩,⟨Z807,Z1774,Z2858,Z4055⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1110 85),Z2022,Z3517⟩,⟨Z405,(R u92 Z1421 92),Z2385,Z3863⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1583,(R Z2641 u123 123),Z3972⟩,⟨Z829,Z1814,(R u121 Z2943 121),(R Z4077 u62 62)⟩⟩,⟨⟨Z156,(R u85 Z1170 85),(R u121 (R u106 Z2093 106) 121),Z3614⟩,⟨Z488,(R u21 Z1455 21),Z2415,Z3904⟩,⟨Z663,Z1604,(R u120 Z2685 120),Z4006⟩,⟨Z945,Z1855,Z3231,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4140,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1010 u28 28),(R u37 Z1910 37),Z3335⟩,⟨Z187,Z1222,Z2205,Z3689⟩,⟨Z519,Z1538,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3933⟩,⟨(R Z748 u16 16),Z1750,Z2824,(R Z4038 u26 26)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1064 85),(R u101 Z1987 101),Z3458⟩,⟨Z346,(R u92 Z1326 92),Z2276,Z3791⟩,⟨Z551,Z1559,(R Z2592 u122 122),Z3954⟩,⟨Z811,Z1791,(R u120 Z2898 120),Z4059⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1130 21),Z2042,Z3524⟩,⟨(R u1 Z417 1),(R u92 Z1426 92),Z2390,Z3880⟩,⟨(R u92 Z603 92),Z1587,(R Z2646 u123 123),(R Z3979 u62 62)⟩,⟨(R (R Z908 u26 26) u50 50),Z1822,(R u121 Z3132 121),Z4083⟩⟩,⟨⟨Z160,Z1187,(R u121 Z2106 121),Z3620⟩,⟨(R u106 Z495 106),(R u85 Z1487 85),Z2420,(R Z3910 u50 50)⟩,⟨(R Z670 u69 69),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2697 u124 124),Z4018⟩,⟨Z957,Z1867,(R (R Z3236 u59 59) u64 64),(R Z4106 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4146 u50 50) u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1015 u28 28),(R u101 Z1938 101),Z3352⟩,⟨Z286,(R u120 Z1226 120),(R Z2221 u123 123),Z3722⟩,⟨Z528,Z1542,(R (R Z2484 u110 110) u128 128),Z3939⟩,⟨Z772,(R u106 Z1755 106),(R u120 Z2838 120),(R Z4043 u26 26)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1077 21),(R u101 Z1997 101),Z3495⟩,⟨Z372,Z1341,(R u101 Z2320 101),Z3824⟩,⟨Z557,Z1563,Z2604,Z3963⟩,⟨Z816,Z1799,(R u120 Z2908 120),Z4066⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1142 21),Z2048,Z3550⟩,⟨(R u65 Z443 65),(R u92 Z1434 92),Z2399,Z3895⟩,⟨Z618,Z1592,Z2657,Z3985⟩,⟨Z924,(R Z1839 u44 44),(R u121 Z3144 121),(R Z4087 u50 50)⟩⟩,⟨⟨Z172,Z1199,(R (R (R u106 Z2166 106) u110 110) u122 122),Z3645⟩,⟨(R u106 Z500 106),Z1496,Z2426,Z3919⟩,⟨(R Z692 u16 16),Z1646,(R u101 (R u85 Z2745 85) 101),Z4022⟩,⟨Z971,(R u37 Z1878 37),(R (R Z3262 u123 123) u128 128),Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4153,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u92 Z1030 92),(R u37 Z1959 37),Z3417⟩,⟨(R Z298 u69 69),(R u121 Z1268 121),(R u106 Z2253 106),Z3756⟩,⟨Z539,Z1546,(R u121 Z2516 121),Z3945⟩,⟨Z776,Z1765,(R u120 Z2842 120),Z4050⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1104 85),Z2009,Z3505⟩,⟨Z401,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2344,Z3858⟩,⟨Z567,Z1572,(R (R Z2618 u49 49) u59 59),Z3967⟩,⟨Z822,Z1809,(R u121 Z2939 121),(R Z4071 u50 50)⟩⟩,⟨⟨Z150,(R u85 Z1166 85),(R u120 Z2054 120),Z3578⟩,⟨Z459,(R (R u92 Z1444 92) u124 124),Z2411,Z3900⟩,⟨Z648,Z1598,Z2677,Z3997⟩,⟨(R Z930 u81 81),(R Z1844 u44 44),(R (R (R Z3207 u110 110) u122 122) u128 128),Z4092⟩⟩,⟨⟨Z176,Z1214,Z2170,Z3658⟩,⟨(R u106 Z505 106),(R (R Z1525 u26 26) u62 62),Z2430,Z3924⟩,⟨Z709,(R u37 (R u1 Z1672 1) 37),(R u120 Z2792 120),Z4027⟩,⟨Z981,(R u101 Z1891 101),Z3319,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4134,(R u1 Z6 1),(R u1 Z6 1)⟩,Z995,Z1905,Z3327⟩,⟨Z182,Z1219,(R (R Z2196 u41 41) u59 59),Z3666⟩,⟨Z516,Z1533,Z2435,Z3930⟩,⟨Z724,Z1712,Z2797,(R Z4035 u26 26)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4167 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z3437⟩,⟨Z334,(R Z1282 u81 81),(R u106 Z2264 106),Z3764⟩,⟨Z546,Z1556,(R Z2588 u122 122),Z3951⟩,⟨Z808,Z1775,(R u120 Z2886 120),Z4056⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1111 85),Z2026,Z3519⟩,⟨Z406,(R u92 Z1422 92),Z2387,Z3864⟩,⟨(R u92 Z599 92),Z1584,(R Z2642 u123 123),(R Z3973 u50 50)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1815,(R u121 Z2944 121),Z4078⟩⟩,⟨⟨Z157,(R u85 Z1171 85),(R u121 (R u106 Z2096 106) 121),Z3616⟩,⟨(R u106 Z489 106),(R u85 Z1475 85),Z2416,Z3906⟩,⟨(R Z665 u69 69),Z1606,(R u120 Z2686 120),(R Z4013 u62 62)⟩,⟨Z946,Z1862,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4141 u50 50),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1011 u28 28),(R u101 Z1932 101),Z3339⟩,⟨Z191,(R u120 Z1223 120),(R Z2217 u123 123),Z3716⟩,⟨Z520,Z1539,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3934⟩,⟨Z755,(R u106 Z1752 106),(R Z2829 u56 56),(R Z4040 u26 26)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1066 85),(R u101 Z1988 101),Z3465⟩,⟨(R Z347 u69 69),(R u92 Z1328 92),(R u37 Z2278 37),Z3818⟩,⟨Z554,Z1560,(R Z2593 u122 122),(R Z3959 u62 62)⟩,⟨Z812,Z1796,(R u120 Z2901 120),(R Z4063 u62 62)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1131 21),(R u120 Z2043 120),Z3525⟩,⟨(R u65 Z434 65),(R u92 Z1428 92),Z2391,Z3881⟩,⟨(R u92 Z610 92),Z1588,Z2647,Z3980⟩,⟨Z921,Z1824,(R u121 Z3137 121),Z4084⟩⟩,⟨⟨Z161,Z1190,(R u121 Z2109 121),Z3632⟩,⟨Z497,(R u85 Z1488 85),Z2421,(R Z3916 u62 62)⟩,⟨Z671,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z4019⟩,⟨Z959,Z1868,(R (R Z3258 u123 123) u128 128),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4147 u50 50),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,(R u101 Z1941 101),Z3388⟩,⟨Z287,(R u120 Z1227 120),(R Z2222 u123 123),Z3724⟩,⟨Z531,Z1543,(R (R Z2485 u110 110) u128 128),Z3940⟩,⟨Z773,(R u106 Z1756 106),(R u120 Z2839 120),(R Z4044 u26 26)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1078 21),(R u101 Z1998 101),Z3496⟩,⟨(R Z375 u16 16),Z1358,(R u101 Z2322 101),Z3825⟩,⟨Z558,Z1566,Z2613,(R Z3964 u26 26)⟩,⟨Z817,Z1800,(R (R u120 Z2909 120) u128 128),Z4067⟩⟩,⟨⟨Z139,(R u21 Z1144 21),(R u120 Z2049 120),Z3572⟩,⟨(R u65 Z449 65),(R u92 Z1437 92),Z2401,Z3896⟩,⟨(R Z644 u5 5),Z1595,(R u60 Z2667 60),Z3987⟩,⟨Z925,(R Z1840 u44 44),(R u121 Z3150 121),(R Z4088 u50 50)⟩⟩,⟨⟨Z173,(R Z1205 u56 56),(R (R u106 Z2167 106) u122 122),Z3649⟩,⟨(R u106 Z501 106),Z1500,Z2427,Z3920⟩,⟨(R Z693 u16 16),(R Z1656 u128 128),(R u101 (R u85 Z2746 85) 101),Z4024⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R Z3263 u123 123),Z4124⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4158 u62 62),Z35,Z35⟩,(R u92 Z1032 92),(R u37 Z1961 37),Z3427⟩,⟨Z300,(R u121 Z1271 121),Z2254,Z3758⟩,⟨Z541,Z1547,(R Z2537 u81 81),Z3946⟩,⟨Z804,Z1770,Z2849,Z4051⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1106 85),Z2011,Z3508⟩,⟨Z402,(R (R Z1366 u28 28) u59 59),(R (R Z2354 u42 42) u62 62),Z3860⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1573,(R Z2619 u59 59),Z3968⟩,⟨Z823,Z1810,(R u121 Z2940 121),Z4072⟩⟩,⟨⟨Z151,(R u85 Z1167 85),Z2055,Z3579⟩,⟨Z460,(R (R u92 Z1445 92) u124 124),Z2412,(R Z3901 u26 26)⟩,⟨Z654,Z1599,(R u120 Z2679 120),Z3999⟩,⟨(R Z932 u81 81),Z1845,(R (R Z3209 u110 110) u122 122),Z4093⟩⟩,⟨⟨Z177,(R u120 Z1215 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3660⟩,⟨Z506,Z1527,Z2431,Z3925⟩,⟨Z718,(R u101 (R u65 Z1692 65) 101),(R u120 Z2793 120),Z4028⟩,⟨Z982,(R u101 Z1894 101),Z3321,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4135,(R u1 Z9 1),(R u1 Z9 1)⟩,Z996,(R u37 Z1906 37),Z3328⟩,⟨Z184,Z1220,Z2201,Z3668⟩,⟨Z517,Z1536,Z2437,Z3931⟩,⟨(R Z746 u16 16),(R (R Z1737 u42 42) u50 50),Z2798,(R Z4036 u26 26)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1060 85),(R u101 Z1985 101),Z3439⟩,⟨Z335,Z1319,Z2267,Z3784⟩,⟨Z547,Z1557,(R Z2589 u122 122),Z3952⟩,⟨Z809,Z1785,(R u120 Z2888 120),(R Z4057 u50 50)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1112 85),Z2029,Z3521⟩,⟨(R u1 Z408 1),(R u92 Z1423 92),Z2388,Z3866⟩,⟨(R u92 Z601 92),Z1585,(R Z2644 u123 123),Z3974⟩,⟨(R u21 (R u1 Z842 1) 21),Z1817,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4079⟩⟩,⟨⟨Z158,Z1180,(R u121 (R u106 Z2100 106) 121),Z3618⟩,⟨Z491,(R u85 Z1478 85),Z2417,Z3908⟩,⟨(R Z666 u69 69),(R (R Z1628 u28 28) u64 64),Z2689,Z4015⟩,⟨Z954,Z1865,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1013 u28 28),(R u101 Z1934 101),Z3341⟩,⟨Z247,(R u120 Z1224 120),(R Z2219 u123 123),Z3719⟩,⟨Z521,Z1540,Z2479,Z3935⟩,⟨Z766,(R u106 Z1753 106),(R Z2830 u56 56),(R Z4041 u26 26)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1995 101),Z3467⟩,⟨(R Z349 u69 69),Z1331,(R u101 Z2316 101),Z3820⟩,⟨Z555,Z1561,Z2594,Z3960⟩,⟨Z813,Z1797,(R (R u120 Z2906 120) u128 128),Z4064⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1133 21),(R u120 Z2045 120),Z3545⟩,⟨(R u65 Z437 65),(R u92 Z1431 92),Z2392,Z3883⟩,⟨(R u92 Z611 92),Z1589,(R u60 Z2655 60),Z3981⟩,⟨Z922,Z1825,(R u121 Z3138 121),Z4085⟩⟩,⟨⟨Z163,Z1193,(R u106 Z2158 106),Z3639⟩,⟨(R u106 Z498 106),(R u85 Z1490 85),Z2424,Z3917⟩,⟨Z690,(R u92 Z1638 92),(R u101 (R u85 Z2736 85) 101),Z4020⟩,⟨Z968,Z1869,(R (R Z3259 u123 123) u128 128),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4148,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1017 92),(R Z1957 u110 110),Z3399⟩,⟨Z288,(R u120 Z1228 120),(R u106 Z2250 106),Z3746⟩,⟨Z532,Z1544,(R Z2486 u128 128),Z3943⟩,⟨Z774,(R u106 Z1758 106),(R u120 Z2840 120),(R (R Z4048 u26 26) u62 62)⟩⟩,⟨⟨Z87,(R u21 Z1081 21),(R u101 Z1999 101),Z3500⟩,⟨(R Z379 u16 16),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2325 u110 110),Z3830⟩,⟨Z559,Z1569,(R (R Z2615 u49 49) u59 59),Z3965⟩,⟨Z819,Z1801,(R (R u120 Z2910 120) u128 128),Z4069⟩⟩,⟨⟨Z141,(R u85 Z1156 85),(R u120 Z2051 120),Z3575⟩,⟨(R u65 Z450 65),(R (R u92 Z1442 92) u124 124),Z2408,Z3897⟩,⟨Z645,Z1596,(R u120 Z2674 120),Z3990⟩,⟨Z927,(R Z1842 u44 44),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4089⟩⟩,⟨⟨Z174,(R Z1206 u56 56),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3652⟩,⟨(R u106 Z503 106),Z1503,Z2428,Z3922⟩,⟨Z700,Z1659,(R u120 Z2790 120),Z4025⟩,⟨Z979,(R u101 Z1889 101),Z3317,(R Z4125 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4159 u62 62),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 Z1035 92),(R u37 Z1962 37),Z3432⟩,⟨(R Z323 u5 5),(R u121 Z1274 121),Z2256,Z3760⟩,⟨Z542,Z1550,Z2573,Z3947⟩,⟨Z805,Z1771,Z2850,Z4052⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1107 85),Z2016,Z3512⟩,⟨Z403,(R u92 Z1375 92),Z2382,Z3861⟩,⟨(R (R Z589 u28 28) u44 44),Z1580,Z2627,Z3969⟩,⟨Z824,Z1811,(R u121 Z2941 121),Z4073⟩⟩,⟨⟨Z152,(R u85 Z1168 85),(R u120 Z2056 120),Z3602⟩,⟨Z470,(R (R u92 Z1446 92) u124 124),Z2413,Z3902⟩,⟨Z657,Z1600,(R u120 Z2680 120),(R Z4001 u50 50)⟩,⟨Z936,Z1846,(R (R (R Z3210 u110 110) u122 122) u128 128),(R Z4099 u62 62)⟩⟩,⟨⟨Z178,Z1216,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3661⟩,⟨Z512,Z1529,Z2432,Z3926⟩,⟨(R Z719 u110 110),(R u101 (R u65 Z1698 65) 101),(R u120 Z2794 120),(R Z4032 u62 62)⟩,⟨(R Z983 u81 81),(R u101 Z1895 101),Z3322,(R Z4131 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4139 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,Z999,(R u37 Z1907 37),Z3333⟩,⟨Z186,(R u120 Z1221 120),Z2203,Z3670⟩,⟨Z518,Z1537,(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z3932 u50 50)⟩,⟨(R Z747 u16 16),(R u106 Z1749 106),Z2806,(R Z4037 u26 26)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1062 85),(R u101 Z1986 101),Z3449⟩,⟨Z343,(R u92 Z1325 92),(R Z2274 u124 124),Z3789⟩,⟨Z550,Z1558,(R Z2591 u122 122),(R Z3953 u50 50)⟩,⟨Z810,Z1788,(R u120 Z2897 120),Z4058⟩⟩,⟨⟨(R u65 Z118 65),Z1129,(R Z2034 u56 56),Z3522⟩,⟨(R u1 Z411 1),(R u92 Z1425 92),Z2389,Z3868⟩,⟨Z602,Z1586,(R Z2645 u123 123),Z3975⟩,⟨Z883,Z1818,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64),Z4080⟩⟩,⟨⟨Z159,Z1182,(R u121 Z2102 121),Z3619⟩,⟨(R u106 Z492 106),(R u85 Z1481 85),Z2418,Z3909⟩,⟨(R Z669 u69 69),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 Z2692 120),(R Z4017 u26 26)⟩,⟨Z956,Z1866,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4143 u50 50),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1014 u28 28),(R u101 Z1937 101),Z3351⟩,⟨Z284,Z1225,(R Z2220 u123 123),Z3721⟩,⟨Z522,Z1541,(R (R Z2482 u110 110) u128 128),(R Z3938 u62 62)⟩,⟨Z771,Z1754,(R u120 Z2837 120),(R (R Z4042 u26 26) u50 50)⟩⟩,⟨⟨(R u65 Z69 65),Z1076,(R u101 Z1996 101),Z3488⟩,⟨Z363,(R Z1339 u122 122),(R u101 Z2317 101),Z3823⟩,⟨Z556,Z1562,Z2601,Z3961⟩,⟨Z814,Z1798,(R (R u120 Z2907 120) u128 128),Z4065⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1140 21),(R u120 Z2047 120),Z3546⟩,⟨(R u65 Z440 65),(R u92 Z1432 92),Z2394,Z3886⟩,⟨Z613,Z1591,(R u60 Z2656 60),(R Z3983 u26 26)⟩,⟨Z923,Z1837,(R u121 Z3143 121),Z4086⟩⟩,⟨⟨Z164,Z1196,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3641⟩,⟨Z499,(R u85 Z1493 85),Z2425,Z3918⟩,⟨Z691,(R u92 Z1644 92),(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨Z969,Z1870,(R (R Z3260 u123 123) u128 128),(R Z4112 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4152 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1026 92),Z1958,Z3415⟩,⟨(R Z296 u69 69),(R u121 Z1265 121),(R u106 Z2251 106),Z3752⟩,⟨Z538,Z1545,(R (R Z2487 u110 110) u128 128),(R Z3944 u26 26)⟩,⟨Z775,Z1761,(R u120 Z2841 120),(R Z4049 u26 26)⟩⟩,⟨⟨Z88,(R u85 Z1103 85),(R u101 Z2000 101),Z3501⟩,⟨Z400,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2333,Z3854⟩,⟨Z565,Z1571,(R (R Z2616 u49 49) u59 59),Z3966⟩,⟨Z821,Z1808,(R (R u120 Z2911 120) u128 128),Z4070⟩⟩,⟨⟨Z149,(R u85 Z1157 85),(R u120 Z2053 120),Z3577⟩,⟨Z455,(R (R u92 Z1443 92) u124 124),Z2409,Z3898⟩,⟨Z647,Z1597,Z2676,Z3993⟩,⟨Z929,(R Z1843 u44 44),(R (R Z3206 u122 122) u128 128),Z4090⟩⟩,⟨⟨Z175,Z1213,(R (R (R u106 Z2169 106) u110 110) u122 122),Z3656⟩,⟨(R u106 Z504 106),Z1514,Z2429,(R Z3923 u26 26)⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),(R u120 Z2791 120),(R Z4026 u50 50)⟩,⟨Z980,(R u101 Z1890 101),Z3318,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4160,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1038,(R u37 Z1969 37),Z3434⟩,⟨Z331,(R u121 Z1277 121),(R u106 Z2260 106),Z3762⟩,⟨Z543,Z1553,Z2583,Z3948⟩,⟨Z806,Z1773,Z2851,Z4053⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1109 85),Z2020,Z3515⟩,⟨Z404,(R Z1393 u123 123),Z2383,Z3862⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1582,Z2639,Z3971⟩,⟨Z828,Z1813,(R u121 Z2942 121),Z4074⟩⟩,⟨⟨Z155,(R u85 Z1169 85),(R u120 Z2057 120),Z3613⟩,⟨(R (R Z484 u26 26) u42 42),(R u21 Z1449 21),Z2414,Z3903⟩,⟨Z660,Z1602,Z2683,Z4003⟩,⟨Z943,Z1853,Z3211,(R Z4100 u62 62)⟩⟩,⟨⟨Z179,(R u120 Z1217 120),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3663⟩,⟨Z513,Z1530,Z2433,Z3927⟩,⟨(R Z720 u110 110),(R u101 (R u65 Z1703 65) 101),(R u120 Z2795 120),Z4033⟩,⟨(R Z985 u81 81),(R u101 Z1898 101),Z3323,Z4132⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
